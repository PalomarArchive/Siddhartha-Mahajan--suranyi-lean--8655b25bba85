/-
  Chunked CRT-packed Euler sieve: `stagedEulerAt` runs the staged Euler sieve of
  `SieveDefs.stagedEuler` on a window `[a, a + steps)` instead of `[2, 2 + steps)`, with
  each stage carrying its starting value `(a - 1)! % M`. This keeps every
  `decide +kernel` certificate small (the `k = 2` sieve over `A ≤ 45000` is split into
  windows of 5000).
-/

module

public import SuranyiProof.SieveCore

@[expose] public section

namespace SuranyiSieve

/-! ## 1. Definitions -/

/-- `facModTR M n a acc` multiplies `acc` by `a, a + 1, …, a + n - 1` modulo `M`. -/
def facModTR (M : Nat) : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | n + 1, a, acc => facModTR M n (a + 1) ((acc * a) % M)

/-- The staged Euler sieve on the window `a ≤ A < a + steps`. Each stage is `(M, ps, fac)`:
    a CRT modulus `M`, its primes `ps`, and the starting residue `fac = (a - 1)! % M`. The first
    stage scans the whole window and later stages filter its survivors; the result is the sorted
    list of `A` passing every stage. -/
def stagedEulerAt (c a steps : Nat) : List (Nat × List Nat × Nat) → List Nat
  | [] => []
  | (M, ps, f) :: rest =>
    rest.foldl (fun t st => filterSortedTR c st.1 st.2.1 steps a st.2.2 t [])
      (eulerPassTR c M ps steps a f [])

/-- Advance every stage's starting factorial residue by `n` steps from `a`. -/
def advanceFacs (n a : Nat) (stages : List (Nat × List Nat × Nat)) :
    List (Nat × List Nat × Nat) :=
  stages.map fun st => (st.1, st.2.1, facModTR st.1 n a st.2.2)

/-- Validity of a window's stage data at start `a`. -/
def StagesOK (a : ℕ) (stages : List (ℕ × List ℕ × ℕ)) : Prop :=
  ∀ st ∈ stages, 1 < st.1 ∧ (∀ p ∈ st.2.1, p ∣ st.1 ∧ Nat.Prime p ∧ p ≠ 2 ∧ p < 2 ^ 20) ∧
    st.2.2 = (a - 1).factorial % st.1

/-! ## 2. Factorial residues -/

lemma facModTR_eq (M : ℕ) : ∀ (n a acc : ℕ), 1 ≤ a → acc = (a - 1).factorial % M →
    facModTR M n a acc = (a - 1 + n).factorial % M
  | 0, a, acc, _, h => by simpa [facModTR] using h
  | n + 1, a, acc, ha, h => by
    have hstep : (acc * a) % M = a.factorial % M := by
      rw [h, Nat.mod_mul_mod, mul_comm, Nat.mul_factorial_pred (by omega : a ≠ 0)]
    have ih := facModTR_eq M n (a + 1) ((acc * a) % M) (by omega)
      (by rw [hstep, Nat.add_sub_cancel])
    simp only [facModTR]
    rw [ih, show a + 1 - 1 + n = a - 1 + (n + 1) by omega]

lemma StagesOK.advance {a n : ℕ} {stages : List (ℕ × List ℕ × ℕ)} (ha : 1 ≤ a)
    (h : StagesOK a stages) : StagesOK (a + n) (advanceFacs n a stages) := by
  intro st hst
  simp only [advanceFacs, List.mem_map] at hst
  obtain ⟨s, hs, rfl⟩ := hst
  obtain ⟨h1, h2, h3⟩ := h s hs
  refine ⟨h1, h2, ?_⟩
  rw [facModTR_eq s.1 n a s.2.2 ha h3, show a - 1 + n = a + n - 1 by omega]

/-! ## 3. Lower bounds on sieve outputs -/

lemma eulerPass_ge_of (c M : ℕ) (ps : List ℕ) (b : ℕ) :
    ∀ (steps a fac : ℕ) (acc : List ℕ) (x : ℕ),
      b ≤ a → (∀ y ∈ acc, b ≤ y) →
      x ∈ eulerPass c M ps steps a fac acc → b ≤ x
  | 0, _, _, acc, x, _, hacc, hx => by
    simp only [eulerPass, List.mem_reverse] at hx; exact hacc x hx
  | steps + 1, a, fac, acc, x, ha, hacc, hx => by
    simp only [eulerPass] at hx
    split_ifs at hx
    · exact eulerPass_ge_of c M ps b steps (a + 1) _ (a :: acc) x (by omega)
        (fun y hy => by rcases List.mem_cons.mp hy with rfl | hy' <;> [exact ha; exact hacc y hy']) hx
    · exact eulerPass_ge_of c M ps b steps (a + 1) _ acc x (by omega) hacc hx

lemma filterSorted_ge_of (c M : ℕ) (ps : List ℕ) (b : ℕ) :
    ∀ (steps a fac : ℕ) (targets acc : List ℕ) (x : ℕ),
      b ≤ a → (∀ y ∈ targets, b ≤ y) → (∀ y ∈ acc, b ≤ y) →
      x ∈ filterSorted c M ps steps a fac targets acc → b ≤ x
  | 0, _, _, _, acc, x, _, _, hacc, hx => by
    simp only [filterSorted, List.mem_reverse] at hx; exact hacc x hx
  | _ + 1, _, _, [], acc, x, _, _, hacc, hx => by
    simp only [filterSorted, List.mem_reverse] at hx; exact hacc x hx
  | steps + 1, a, fac, t :: ts, acc, x, ha, hts, hacc, hx => by
    simp only [filterSorted] at hx
    split_ifs at hx
    · exact filterSorted_ge_of c M ps b steps (a + 1) _ ts (a :: acc) x (by omega)
        (fun y hy => hts y (by simp [hy]))
        (fun y hy => by rcases List.mem_cons.mp hy with rfl | hy' <;> [exact ha; exact hacc y hy']) hx
    · exact filterSorted_ge_of c M ps b steps (a + 1) _ ts acc x (by omega)
        (fun y hy => hts y (by simp [hy])) hacc hx
    · exact filterSorted_ge_of c M ps b steps (a + 1) _ (t :: ts) acc x (by omega) hts hacc hx

/-! ## 4. Soundness of `stagedEulerAt` -/

lemma stagedEulerAt_mem (c a steps : ℕ) (stages : List (ℕ × List ℕ × ℕ)) (A x : ℕ)
    (ha : 2 ≤ a) (hAa : a ≤ A) (hAlt : A < a + steps) (hsq : c * A.factorial + 1 = x * x)
    (hne : stages ≠ []) (hok : StagesOK a stages) :
    A ∈ stagedEulerAt c a steps stages := by
  cases stages with
  | nil => exact absurd rfl hne
  | cons st0 rest =>
    obtain ⟨M0, ps0, f0⟩ := st0
    obtain ⟨h0M, h0ps, h0f⟩ := hok (M0, ps0, f0) (by simp)
    have h0_pr : ∀ p ∈ ps0, 1 < p ∧ p < 2 ^ 20 :=
      fun p hp => ⟨(h0ps p hp).2.1.one_lt, (h0ps p hp).2.2.2⟩
    have h0_div : ∀ p ∈ ps0, p ∣ M0 := fun p hp => (h0ps p hp).1
    have h0_prm : ∀ p ∈ ps0, Nat.Prime p ∧ p ≠ 2 ∧ p < 2 ^ 20 := fun p hp => (h0ps p hp).2
    have hfold : ∀ (rs : List (ℕ × List ℕ × ℕ)) (targets : List ℕ),
        (∀ st ∈ rs, st ∈ rest) →
        targets.Pairwise (· < ·) → (∀ y ∈ targets, a ≤ y) → A ∈ targets →
        A ∈ rs.foldl (fun t (st : ℕ × List ℕ × ℕ) =>
          filterSortedTR c st.1 st.2.1 steps a st.2.2 t []) targets := by
      intro rs
      induction rs with
      | nil => intro targets _ _ _ hmem; exact hmem
      | cons r rs' ih =>
        intro targets hrs hpw hge hmem
        obtain ⟨Mi, psi, fi⟩ := r
        obtain ⟨hiM, hips, hif⟩ := hok (Mi, psi, fi) (by simp [hrs (Mi, psi, fi) (by simp)])
        have hi_pr : ∀ p ∈ psi, 1 < p ∧ p < 2 ^ 20 :=
          fun p hp => ⟨(hips p hp).2.1.one_lt, (hips p hp).2.2.2⟩
        have hi_div : ∀ p ∈ psi, p ∣ Mi := fun p hp => (hips p hp).1
        have hi_prm : ∀ p ∈ psi, Nat.Prime p ∧ p ≠ 2 ∧ p < 2 ^ 20 := fun p hp => (hips p hp).2
        simp only [List.foldl_cons, filterSortedTR_eq c Mi psi hi_pr]
        refine ih _ (fun s hs => hrs s (by simp [hs])) ?_ ?_ ?_
        · exact filterSorted_pairwise c Mi psi steps a fi targets [] hpw List.Pairwise.nil
            (fun _ h => by simp at h) hge
        · intro y hy
          exact filterSorted_ge_of c Mi psi a steps a fi targets [] y le_rfl hge
            (fun _ h => by simp at h) hy
        · exact filterSorted_mem c Mi psi hiM hi_div hi_prm steps a fi targets [] A x ha
            hif hpw hge hmem hAlt hsq
    simp only [stagedEulerAt, eulerPassTR_eq c M0 ps0 h0_pr]
    refine hfold rest _ (fun s hs => hs) ?_ ?_ ?_
    · exact eulerPass_pairwise c M0 ps0 steps a f0 [] List.Pairwise.nil (fun _ h => by simp at h)
    · intro y hy
      exact eulerPass_ge_of c M0 ps0 a steps a f0 [] y le_rfl (fun _ h => by simp at h) hy
    · exact eulerPass_mem c M0 ps0 h0M h0_div h0_prm steps a f0 [] A x ha h0f hAa hAlt hsq

end SuranyiSieve
