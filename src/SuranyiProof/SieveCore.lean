/-
  Shared pure-kernel sieve definitions and soundness proofs for Surányi's Conjecture.
  Zero `native_decide`, zero external computational axioms.
-/


module

public import SuranyiProof.SieveDefs
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic.NormNum.Prime

@[expose] public section

namespace SuranyiSieve

/-! ## 1. CRT-Packed Euler Sieve Definitions (for `k = 2, 4`) -/

def modPowAux : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _ => 1
  | f + 1, b, e, m =>
    if e == 0 then 1
    else
      let h := modPowAux f ((b * b) % m) (e / 2) m
      if e % 2 == 1 then (b * h) % m else h

lemma modPowAux_eq : ∀ (f b e m : ℕ), 1 < m → e < 2 ^ f →
    modPowAux f b e m = (b ^ e) % m
  | 0, b, e, m, hm, he => by
    have he0 : e = 0 := by simpa using he
    subst he0; simp [modPowAux, Nat.mod_eq_of_lt hm]
  | f + 1, b, e, m, hm, he => by
    unfold modPowAux
    by_cases he0 : e = 0
    · subst he0; simp [Nat.mod_eq_of_lt hm]
    · simp only [beq_iff_eq, he0, ↓reduceIte]
      have he_half : e / 2 < 2 ^ f := by
        rw [Nat.div_lt_iff_lt_mul (by norm_num)]
        simpa [pow_succ] using he
      have ih := modPowAux_eq f ((b * b) % m) (e / 2) m hm he_half
      rw [ih]
      have hsq : ((b * b) % m) ^ (e / 2) % m = (b ^ (2 * (e / 2))) % m := by
        rw [← Nat.pow_mod, ← sq, ← pow_mul, mul_comm]
      split_ifs with hodd
      · have hmod : e % 2 = 1 := by simpa using hodd
        have hdecomp : e = 2 * (e / 2) + 1 := by omega
        rw [Nat.mul_mod, hsq, Nat.mod_mod, ← Nat.mul_mod, ← pow_succ', ← hdecomp]
      · have hmod : e % 2 = 0 := by
          have : e % 2 ≠ 1 := by simpa using hodd
          omega
        have hdecomp : e = 2 * (e / 2) := by omega
        rw [hsq, ← hdecomp]

lemma euler_non_square {p r x : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2)
    (hmod : modPowAux 19 (r % p) ((p - 1) / 2) p = p - 1) (hp_lt : p < 2 ^ 20) :
    r % p ≠ (x * x) % p := by
  intro heq
  have hm : 1 < p := hp.one_lt
  have hexp : (p - 1) / 2 < 2 ^ 19 := by omega
  rw [modPowAux_eq 19 (r % p) ((p - 1) / 2) p hm hexp, Nat.pow_mod, heq, ← Nat.pow_mod] at hmod
  rw [← Nat.pow_mod] at hmod
  let _ : Fact (Nat.Prime p) := ⟨hp⟩
  have hcast : (((x * x) ^ ((p - 1) / 2) : ℕ) : ZMod p) = ((p - 1 : ℕ) : ZMod p) := by
    rw [← ZMod.natCast_mod, hmod]
  have h2 : 2 * ((p - 1) / 2) = p - 1 := by
    have hodd := hp.eq_two_or_odd.resolve_left hp2
    omega
  have hpow : (x : ZMod p) ^ (p - 1) = (-1 : ZMod p) := by
    calc (x : ZMod p) ^ (p - 1)
        = (x : ZMod p) ^ (2 * ((p - 1) / 2)) := by rw [h2]
      _ = ((x * x : ℕ) : ZMod p) ^ ((p - 1) / 2) := by push_cast; ring
      _ = (((x * x) ^ ((p - 1) / 2) : ℕ) : ZMod p) := by push_cast; rfl
      _ = ((p - 1 : ℕ) : ZMod p) := hcast
      _ = -1 := by
          rw [Nat.cast_sub hp.pos, Nat.cast_one, ZMod.natCast_self, zero_sub]
  have hx0 : (x : ZMod p) ≠ 0 := by
    intro hx
    rw [hx, zero_pow (by omega)] at hpow
    have h10 : (1 : ZMod p) = 0 := by linear_combination hpow
    exact one_ne_zero h10
  have hflt : (x : ZMod p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hx0
  rw [hflt] at hpow
  have h20 : (2 : ZMod p) = 0 := by linear_combination hpow
  have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h20)
  have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
  omega

def eulerPass (c M : ℕ) (ps : List ℕ) : ℕ → ℕ → ℕ → List ℕ → List ℕ
  | 0, _, _, acc => acc.reverse
  | steps + 1, a, fac, acc =>
    let fac' := (fac * a) % M
    let ok := ps.all fun p =>
      modPowAux 19 ((c * (fac' % p) + 1) % p) ((p - 1) / 2) p != p - 1
    let acc' := if ok then a :: acc else acc
    eulerPass c M ps steps (a + 1) fac' acc'

def filterSorted (c M : ℕ) (ps : List ℕ) : ℕ → ℕ → ℕ → List ℕ → List ℕ → List ℕ
  | 0, _, _, _, acc => acc.reverse
  | _, _, _, [], acc => acc.reverse
  | steps + 1, a, fac, t :: ts, acc =>
    let fac' := (fac * a) % M
    if a == t then
      let ok := ps.all fun p =>
        modPowAux 19 ((c * (fac' % p) + 1) % p) ((p - 1) / 2) p != p - 1
      let acc' := if ok then a :: acc else acc
      filterSorted c M ps steps (a + 1) fac' ts acc'
    else
      filterSorted c M ps steps (a + 1) fac' (t :: ts) acc

lemma mem_eulerPass_acc (c M : ℕ) (ps : List ℕ) :
    ∀ (steps a fac : ℕ) (acc : List ℕ) (A : ℕ),
      A ∈ acc → A ∈ eulerPass c M ps steps a fac acc
  | 0, _, _, acc, A, h => by simpa [eulerPass] using h
  | steps + 1, a, fac, acc, A, h => by
    simp only [eulerPass]
    split_ifs
    · exact mem_eulerPass_acc c M ps steps (a + 1) _ (a :: acc) A (List.mem_cons_of_mem _ h)
    · exact mem_eulerPass_acc c M ps steps (a + 1) _ acc A h

lemma eulerPass_pairwise (c M : ℕ) (ps : List ℕ) :
    ∀ (steps a fac : ℕ) (acc : List ℕ),
      acc.Pairwise (· > ·) → (∀ x ∈ acc, x < a) →
      (eulerPass c M ps steps a fac acc).Pairwise (· < ·)
  | 0, _, _, acc, hacc, _ => by simpa [eulerPass, List.pairwise_reverse] using hacc
  | steps + 1, a, fac, acc, hacc, hlt => by
    simp only [eulerPass]
    split_ifs
    · refine eulerPass_pairwise c M ps steps (a + 1) _ (a :: acc) ?_ ?_
      · exact List.pairwise_cons.mpr ⟨fun x hx => hlt x hx, hacc⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · omega
        · exact lt_trans (hlt x hx') (by omega)
    · exact eulerPass_pairwise c M ps steps (a + 1) _ acc hacc (fun x hx => lt_trans (hlt x hx) (by omega))

lemma eulerPass_ge (c M : ℕ) (ps : List ℕ) :
    ∀ (steps a fac : ℕ) (acc : List ℕ) (x : ℕ),
      2 ≤ a → (∀ y ∈ acc, 2 ≤ y) →
      x ∈ eulerPass c M ps steps a fac acc → 2 ≤ x
  | 0, _, _, acc, x, _, hacc, hx => by
    simp only [eulerPass, List.mem_reverse] at hx; exact hacc x hx
  | steps + 1, a, fac, acc, x, ha, hacc, hx => by
    simp only [eulerPass] at hx
    split_ifs at hx
    · exact eulerPass_ge c M ps steps (a + 1) _ (a :: acc) x (by omega)
        (fun y hy => by rcases List.mem_cons.mp hy with rfl | hy' <;> [exact ha; exact hacc y hy']) hx
    · exact eulerPass_ge c M ps steps (a + 1) _ acc x (by omega) hacc hx

lemma eulerPass_mem (c M : ℕ) (ps : List ℕ) (hM : 1 < M)
    (hdiv : ∀ p ∈ ps, p ∣ M) (hprime : ∀ p ∈ ps, Nat.Prime p ∧ p ≠ 2 ∧ p < 2 ^ 20) :
    ∀ (steps a fac : ℕ) (acc : List ℕ) (A x : ℕ),
      2 ≤ a → fac = (a - 1).factorial % M →
      a ≤ A → A < a + steps → c * A.factorial + 1 = x * x →
      A ∈ eulerPass c M ps steps a fac acc
  | 0, a, _, _, A, _, _, _, hge, hlt, _ => by omega
  | steps + 1, a, fac, acc, A, x, ha, hfac, hge, hlt, hsq => by
    simp only [eulerPass]
    have hfac' : (fac * a) % M = a.factorial % M := by
      rw [hfac, Nat.mod_mul_mod, mul_comm, Nat.mul_factorial_pred (by omega : a ≠ 0)]
    by_cases hAa : A = a
    · subst hAa
      have hok : (ps.all fun p =>
          modPowAux 19 ((c * ((fac * A % M) % p) + 1) % p) ((p - 1) / 2) p != p - 1) = true := by
        rw [List.all_eq_true]
        intro p hp
        obtain ⟨hpr, hp2, hplt⟩ := hprime p hp
        have hmodp : (fac * A % M) % p = A.factorial % p := by
          rw [hfac', Nat.mod_mod_of_dvd _ (hdiv p hp)]
        have hcr : (c * (A.factorial % p) + 1) % p = (c * A.factorial + 1) % p := by
          simp [Nat.add_mod, Nat.mul_mod]
        rw [hmodp, hcr]
        simp only [bne_iff_ne, ne_eq]
        intro heq
        have hns := euler_non_square hpr hp2 heq hplt (x := x)
        rw [hsq] at hns
        exact hns rfl
      rw [hok]
      simp only [ite_true]
      exact mem_eulerPass_acc c M ps steps (A + 1) _ (A :: acc) A (by simp)
    · split_ifs
      · exact eulerPass_mem c M ps hM hdiv hprime steps (a + 1) (fac * a % M) (a :: acc) A x
          (by omega) (by simpa [Nat.add_sub_cancel] using hfac') (by omega) (by omega) hsq
      · exact eulerPass_mem c M ps hM hdiv hprime steps (a + 1) (fac * a % M) acc A x
          (by omega) (by simpa [Nat.add_sub_cancel] using hfac') (by omega) (by omega) hsq

lemma mem_filterSorted_acc (c M : ℕ) (ps : List ℕ) :
    ∀ (steps a fac : ℕ) (targets acc : List ℕ) (A : ℕ),
      A ∈ acc → A ∈ filterSorted c M ps steps a fac targets acc
  | 0, _, _, _, acc, A, h => by simpa [filterSorted] using h
  | _ + 1, _, _, [], acc, A, h => by simpa [filterSorted] using h
  | steps + 1, a, fac, t :: ts, acc, A, h => by
    simp only [filterSorted]
    split_ifs
    · exact mem_filterSorted_acc c M ps steps (a + 1) _ ts (a :: acc) A (List.mem_cons_of_mem _ h)
    · exact mem_filterSorted_acc c M ps steps (a + 1) _ ts acc A h
    · exact mem_filterSorted_acc c M ps steps (a + 1) _ (t :: ts) acc A h

lemma filterSorted_mem (c M : ℕ) (ps : List ℕ) (hM : 1 < M)
    (hdiv : ∀ p ∈ ps, p ∣ M) (hprime : ∀ p ∈ ps, Nat.Prime p ∧ p ≠ 2 ∧ p < 2 ^ 20) :
    ∀ (steps a fac : ℕ) (targets acc : List ℕ) (A x : ℕ),
      2 ≤ a → fac = (a - 1).factorial % M →
      targets.Pairwise (· < ·) → (∀ y ∈ targets, a ≤ y) →
      A ∈ targets → A < a + steps → c * A.factorial + 1 = x * x →
      A ∈ filterSorted c M ps steps a fac targets acc
  | 0, a, _, targets, acc, A, _, _, _, _, hge, hmem, hlt, _ => by
    have := hge A hmem; omega
  | steps + 1, a, fac, [], acc, A, _, _, _, _, _, hmem, _, _ => by simp at hmem
  | steps + 1, a, fac, t :: ts, acc, A, x, ha, hfac, ht, hge, hmem, hlt, hsq => by
    simp only [filterSorted]
    have hts : ts.Pairwise (· < ·) := (List.pairwise_cons.mp ht).2
    have ht_lt : ∀ y ∈ ts, t < y := (List.pairwise_cons.mp ht).1
    have hfac' : (fac * a) % M = a.factorial % M := by
      rw [hfac, Nat.mod_mul_mod, mul_comm, Nat.mul_factorial_pred (by omega : a ≠ 0)]
    by_cases hat : a = t
    · have hbeq : (a == t) = true := by simpa using hat
      simp only [hbeq, ↓reduceIte]
      rcases List.mem_cons.mp hmem with rfl | hmem'
      · have hok : (ps.all fun p =>
            modPowAux 19 ((c * ((fac * a % M) % p) + 1) % p) ((p - 1) / 2) p != p - 1) = true := by
          rw [List.all_eq_true]
          intro p hp
          obtain ⟨hpr, hp2, hplt⟩ := hprime p hp
          have hmodp : (fac * a % M) % p = a.factorial % p := by
            rw [hfac', Nat.mod_mod_of_dvd _ (hdiv p hp)]
          have hcr : (c * (a.factorial % p) + 1) % p = (c * a.factorial + 1) % p := by
            simp [Nat.add_mod, Nat.mul_mod]
          rw [hmodp, hcr]
          simp only [bne_iff_ne, ne_eq]
          intro heq
          have hns := euler_non_square hpr hp2 heq hplt (x := x)
          rw [hat, hsq] at hns
          exact hns rfl
        rw [hok, ← hat]
        simp only [ite_true]
        exact mem_filterSorted_acc c M ps steps (a + 1) _ ts (a :: acc) a (by simp)
      · split_ifs
        · exact filterSorted_mem c M ps hM hdiv hprime steps (a + 1) (fac * a % M) ts (a :: acc) A x
            (by omega) (by simpa [Nat.add_sub_cancel] using hfac') hts
            (fun y hy => by have := ht_lt y hy; omega) hmem' (by omega) hsq
        · exact filterSorted_mem c M ps hM hdiv hprime steps (a + 1) (fac * a % M) ts acc A x
            (by omega) (by simpa [Nat.add_sub_cancel] using hfac') hts
            (fun y hy => by have := ht_lt y hy; omega) hmem' (by omega) hsq
    · have hbeq : (a == t) = false := beq_false_of_ne hat
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
      have hge' : ∀ y ∈ t :: ts, a + 1 ≤ y := by
        intro y hy
        have hta : t ≥ a := hge t (by simp)
        rcases List.mem_cons.mp hy with rfl | hy'
        · omega
        · have := ht_lt y hy'; omega
      exact filterSorted_mem c M ps hM hdiv hprime steps (a + 1) (fac * a % M) (t :: ts) acc A x
        (by omega) (by simpa [Nat.add_sub_cancel] using hfac') ht hge' hmem (by omega) hsq

lemma filterSorted_pairwise (c M : ℕ) (ps : List ℕ) :
    ∀ (steps a fac : ℕ) (targets acc : List ℕ),
      targets.Pairwise (· < ·) → acc.Pairwise (· > ·) →
      (∀ x ∈ acc, ∀ y ∈ targets, x < y) →
      (∀ y ∈ targets, a ≤ y) →
      (filterSorted c M ps steps a fac targets acc).Pairwise (· < ·)
  | 0, _, _, _, acc, _, hacc, _, _ => by
    simpa [filterSorted, List.pairwise_reverse] using hacc
  | _ + 1, _, _, [], acc, _, hacc, _, _ => by
    simpa [filterSorted, List.pairwise_reverse] using hacc
  | steps + 1, a, fac, t :: ts, acc, ht, hacc, hlt, hge => by
    simp only [filterSorted]
    have hts : ts.Pairwise (· < ·) := (List.pairwise_cons.mp ht).2
    have ht_lt : ∀ y ∈ ts, t < y := (List.pairwise_cons.mp ht).1
    split_ifs with ha hok
    · have ha_eq : a = t := by simpa using ha
      subst ha_eq
      refine filterSorted_pairwise c M ps steps (a + 1) _ ts (a :: acc) hts ?_ ?_ ?_
      · exact List.pairwise_cons.mpr ⟨fun x hx => hlt x hx a (by simp), hacc⟩
      · intro x hx y hy
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact ht_lt y hy
        · exact hlt x hx' y (List.mem_cons_of_mem _ hy)
      · intro y hy; have := ht_lt y hy; omega
    · have ha_eq : a = t := by simpa using ha
      exact filterSorted_pairwise c M ps steps (a + 1) _ ts acc hts hacc
        (fun x hx y hy => hlt x hx y (List.mem_cons_of_mem _ hy))
        (fun y hy => by have := ht_lt y hy; omega)
    · have hne : a ≠ t := by simpa using ha
      have hta : a < t := by have := hge t (by simp); omega
      exact filterSorted_pairwise c M ps steps (a + 1) _ (t :: ts) acc ht hacc hlt
        (fun y hy => by
          rcases List.mem_cons.mp hy with rfl | hy'
          · omega
          · have := ht_lt y hy'; omega)

lemma filterSorted_ge (c M : ℕ) (ps : List ℕ) :
    ∀ (steps a fac : ℕ) (targets acc : List ℕ) (x : ℕ),
      2 ≤ a → (∀ y ∈ targets, 2 ≤ y) → (∀ y ∈ acc, 2 ≤ y) →
      x ∈ filterSorted c M ps steps a fac targets acc → 2 ≤ x
  | 0, _, _, _, acc, x, _, _, hacc, hx => by
    simp only [filterSorted, List.mem_reverse] at hx; exact hacc x hx
  | _ + 1, _, _, [], acc, x, _, _, hacc, hx => by
    simp only [filterSorted, List.mem_reverse] at hx; exact hacc x hx
  | steps + 1, a, fac, t :: ts, acc, x, ha, hts, hacc, hx => by
    simp only [filterSorted] at hx
    split_ifs at hx
    · exact filterSorted_ge c M ps steps (a + 1) _ ts (a :: acc) x (by omega)
        (fun y hy => hts y (by simp [hy]))
        (fun y hy => by rcases List.mem_cons.mp hy with rfl | hy' <;> [exact ha; exact hacc y hy']) hx
    · exact filterSorted_ge c M ps steps (a + 1) _ ts acc x (by omega)
        (fun y hy => hts y (by simp [hy])) hacc hx
    · exact filterSorted_ge c M ps steps (a + 1) _ (t :: ts) acc x (by omega) hts hacc hx

/-! ## 2. Soundness for `SieveDefs` (`stagedEuler` and `Word32Tree`) -/

lemma modPowTR_eq : ∀ (f b e m acc : ℕ), 1 < m → acc < m → e < 2 ^ f →
    modPowTR f b e m acc = (acc * b ^ e) % m
  | 0, b, e, m, acc, hm, hacc, he => by
    have he0 : e = 0 := by simpa using he
    subst he0; simp [modPowTR, Nat.mod_eq_of_lt hacc]
  | f + 1, b, e, m, acc, hm, hacc, he => by
    unfold modPowTR
    by_cases he0 : e = 0
    · subst he0; simp [Nat.mod_eq_of_lt hacc]
    · simp only [beq_iff_eq, he0, ↓reduceIte]
      have he_half : e / 2 < 2 ^ f := by
        rw [Nat.div_lt_iff_lt_mul (by norm_num)]; simpa [pow_succ] using he
      have hsq : ((b * b) % m) ^ (e / 2) % m = (b ^ (2 * (e / 2))) % m := by
        rw [← Nat.pow_mod, ← sq, ← pow_mul, mul_comm]
      by_cases hodd : e % 2 = 1
      · have hacc_lt : (acc * b) % m < m := Nat.mod_lt _ (by omega)
        have ih := modPowTR_eq f ((b * b) % m) (e / 2) m ((acc * b) % m) hm hacc_lt he_half
        have hdecomp : e = 2 * (e / 2) + 1 := by omega
        simp only [hodd, ↓reduceIte]
        rw [ih, Nat.mul_mod, Nat.mod_mod, hsq, ← Nat.mul_mod, mul_assoc, ← pow_succ', ← hdecomp]
      · have ih := modPowTR_eq f ((b * b) % m) (e / 2) m acc hm hacc he_half
        have hdecomp : e = 2 * (e / 2) := by omega
        simp only [hodd, ↓reduceIte]
        rw [ih, Nat.mul_mod, hsq, ← Nat.mul_mod, ← hdecomp]

lemma checkPrimesTR_eq (c fac : ℕ) (ps : List ℕ) (hprime : ∀ p ∈ ps, 1 < p ∧ p < 2 ^ 20) :
    checkPrimesTR c fac ps =
      ps.all (fun p => modPowAux 19 ((c * (fac % p) + 1) % p) ((p - 1) / 2) p != p - 1) := by
  induction ps with
  | nil => simp [checkPrimesTR]
  | cons p ps ih =>
    have hp1 : 1 < p := (hprime p (by simp)).1
    have hp20 : p < 2 ^ 20 := (hprime p (by simp)).2
    have hexp19 : (p - 1) / 2 < 2 ^ 19 := by omega
    have hexp20 : (p - 1) / 2 < 2 ^ 20 := by omega
    have hpow : modPowTR 20 ((c * (fac % p) + 1) % p) ((p - 1) / 2) p 1 =
        modPowAux 19 ((c * (fac % p) + 1) % p) ((p - 1) / 2) p := by
      rw [modPowTR_eq 20 _ _ p 1 hp1 hp1 hexp20, one_mul, modPowAux_eq 19 _ _ p hp1 hexp19]
    simp only [checkPrimesTR, List.all_cons, hpow]
    by_cases h : modPowAux 19 ((c * (fac % p) + 1) % p) ((p - 1) / 2) p = p - 1
    · simp [h]
    · simp [h, ih (fun q hq => hprime q (by simp [hq]))]

lemma eulerPassTR_eq (c M : ℕ) (ps : List ℕ) (hprime : ∀ p ∈ ps, 1 < p ∧ p < 2 ^ 20) :
    ∀ (steps a fac : ℕ) (acc : List ℕ),
      eulerPassTR c M ps steps a fac acc = eulerPass c M ps steps a fac acc
  | 0, _, _, _ => rfl
  | steps + 1, a, fac, acc => by
    simp only [eulerPassTR, eulerPass, checkPrimesTR_eq c _ ps hprime]
    split_ifs <;> exact eulerPassTR_eq c M ps hprime steps (a + 1) ((fac * a) % M) _

lemma filterSortedTR_eq (c M : ℕ) (ps : List ℕ) (hprime : ∀ p ∈ ps, 1 < p ∧ p < 2 ^ 20) :
    ∀ (steps a fac : ℕ) (targets acc : List ℕ),
      filterSortedTR c M ps steps a fac targets acc = filterSorted c M ps steps a fac targets acc
  | 0, _, _, _, _ => rfl
  | _ + 1, _, _, [], _ => rfl
  | steps + 1, a, fac, t :: ts, acc => by
    simp only [filterSortedTR, filterSorted, checkPrimesTR_eq c _ ps hprime]
    split_ifs <;> exact filterSortedTR_eq c M ps hprime steps (a + 1) ((fac * a) % M) _ _

lemma stagedEuler_mem (c : ℕ) (stages : List (ℕ × List ℕ)) (steps A x : ℕ)
    (hA2 : 2 ≤ A) (hAlt : A < 2 + steps) (hsq : c * A.factorial + 1 = x * x)
    (hne : stages ≠ [])
    (hstages : ∀ st ∈ stages, 1 < st.1 ∧ ∀ p ∈ st.2, p ∣ st.1 ∧ Nat.Prime p ∧ p ≠ 2 ∧ p < 2 ^ 20) :
    A ∈ stagedEuler c stages steps := by
  cases stages with
  | nil => exact absurd rfl hne
  | cons st0 rest =>
    obtain ⟨M0, ps0⟩ := st0
    have h0 := hstages (M0, ps0) (by simp)
    have h0_pr : ∀ p ∈ ps0, 1 < p ∧ p < 2 ^ 20 := fun p hp => ⟨(h0.2 p hp).2.1.one_lt, (h0.2 p hp).2.2.2⟩
    have h0_div : ∀ p ∈ ps0, p ∣ M0 := fun p hp => (h0.2 p hp).1
    have h0_prm : ∀ p ∈ ps0, Nat.Prime p ∧ p ≠ 2 ∧ p < 2 ^ 20 := fun p hp => (h0.2 p hp).2
    have hfold : ∀ (rs : List (ℕ × List ℕ)) (targets : List ℕ),
        (∀ st ∈ rs, 1 < st.1 ∧ ∀ p ∈ st.2, p ∣ st.1 ∧ Nat.Prime p ∧ p ≠ 2 ∧ p < 2 ^ 20) →
        targets.Pairwise (· < ·) → (∀ y ∈ targets, 2 ≤ y) → A ∈ targets →
        A ∈ rs.foldl (fun t (Mi : ℕ × List ℕ) => filterSortedTR c Mi.1 Mi.2 steps 2 1 t []) targets := by
      intro rs
      induction rs with
      | nil => intro targets _ _ _ hmem; exact hmem
      | cons r rs' ih =>
        intro targets hrs hpw hge hmem
        obtain ⟨Mi, psi⟩ := r
        have hi := hrs (Mi, psi) (by simp)
        have hi_pr : ∀ p ∈ psi, 1 < p ∧ p < 2 ^ 20 := fun p hp => ⟨(hi.2 p hp).2.1.one_lt, (hi.2 p hp).2.2.2⟩
        have hi_div : ∀ p ∈ psi, p ∣ Mi := fun p hp => (hi.2 p hp).1
        have hi_prm : ∀ p ∈ psi, Nat.Prime p ∧ p ≠ 2 ∧ p < 2 ^ 20 := fun p hp => (hi.2 p hp).2
        simp only [List.foldl_cons, filterSortedTR_eq c Mi psi hi_pr]
        refine ih _ (fun s hs => hrs s (by simp [hs])) ?_ ?_ ?_
        · exact filterSorted_pairwise c Mi psi steps 2 1 targets [] hpw List.Pairwise.nil
            (fun _ h => by simp at h) hge
        · intro y hy
          exact filterSorted_ge c Mi psi steps 2 1 targets [] y le_rfl hge (fun _ h => by simp at h) hy
        · exact filterSorted_mem c Mi psi hi.1 hi_div hi_prm steps 2 1 targets [] A x le_rfl
            (by simp [Nat.mod_eq_of_lt hi.1]) hpw hge hmem hAlt hsq
    simp only [stagedEuler, eulerPassTR_eq c M0 ps0 h0_pr]
    refine hfold rest _ (fun s hs => hstages s (by simp [hs])) ?_ ?_ ?_
    · exact eulerPass_pairwise c M0 ps0 steps 2 1 [] List.Pairwise.nil (fun _ h => by simp at h)
    · intro y hy
      exact eulerPass_ge c M0 ps0 steps 2 1 [] y le_rfl (fun _ h => by simp at h) hy
    · exact eulerPass_mem c M0 ps0 h0.1 h0_div h0_prm steps 2 1 [] A x le_rfl
        (by simp [Nat.mod_eq_of_lt h0.1]) hA2 hAlt hsq

lemma prodMod_eq (B k p : ℕ) (hp : 1 < p) :
    prodMod B k p = (∏ i ∈ Finset.range k, (B + 1 + i)) % p := by
  induction k with
  | zero => simp [prodMod, Nat.mod_eq_of_lt hp]
  | succ k ih =>
    rw [prodMod, ih, Finset.prod_range_succ, Nat.mod_mul_mod, Nat.mul_mod_mod]

lemma prodMod_mod (B k p : ℕ) : prodMod (B % p) k p = prodMod B k p := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [prodMod, ih]
    congr 1
    simp [Nat.add_mod]

lemma allCover_spec (t : Word32Tree) (k p : ℕ) :
    ∀ (n lo b : ℕ), allCover t k p n lo = true → lo ≤ b → b < lo + n →
      t.getBit (prodMod b k p) = true
  | 0, _, _, _, hlo, hlt => by omega
  | n + 1, lo, b, hcov, hlo, hlt => by
    simp only [allCover] at hcov
    split_ifs at hcov with hhead
    by_cases hbe : b = lo
    · subst hbe; exact hhead
    · exact allCover_spec t k p n (lo + 1) b hcov (by omega) (by omega)

lemma checkTreeList_eq_true {fac M k B : ℕ}
    (hfac : fac = (∏ i ∈ Finset.range k, (B + 1 + i)) % M) :
    ∀ (ps : List (ℕ × Word32Tree)),
      (∀ x ∈ ps, 1 < x.1 ∧ x.1 ∣ M ∧ allCover x.2 k x.1 x.1 0 = true) →
      checkTreeList fac ps = true
  | [], _ => rfl
  | (p, t) :: ps, hps => by
    have hp1 : 1 < p := (hps (p, t) (by simp)).1
    have hpdvd : p ∣ M := (hps (p, t) (by simp)).2.1
    have hcov : allCover t k p p 0 = true := (hps (p, t) (by simp)).2.2
    have hmod : fac % p = prodMod (B % p) k p := by
      rw [hfac, Nat.mod_mod_of_dvd _ hpdvd, ← prodMod_eq B k p hp1, prodMod_mod B k p]
    have hhit : t.getBit (fac % p) = true := by
      rw [hmod]
      exact allCover_spec t k p p 0 (B % p) hcov (Nat.zero_le _)
        (by simpa using Nat.mod_lt B (Nat.zero_lt_of_lt hp1))
    simp only [checkTreeList, hhit, ↓reduceIte]
    exact checkTreeList_eq_true hfac ps (fun x hx => hps x (by simp [hx]))

lemma mem_filterTreePassMulti_acc (M : ℕ) (ps : List (ℕ × Word32Tree)) :
    ∀ (steps a fac : ℕ) (acc : List ℕ) (A : ℕ),
      A ∈ acc → A ∈ filterTreePassMulti M ps steps a fac acc
  | 0, _, _, _, A, h => by simpa [filterTreePassMulti] using h
  | steps + 1, a, fac, acc, A, h => by
    simp only [filterTreePassMulti]
    split_ifs
    · exact mem_filterTreePassMulti_acc M ps steps (a + 1) _ (a :: acc) A (List.mem_cons_of_mem _ h)
    · exact mem_filterTreePassMulti_acc M ps steps (a + 1) _ acc A h

lemma filterTreePassMulti_pairwise (M : ℕ) (ps : List (ℕ × Word32Tree)) :
    ∀ (steps a fac : ℕ) (acc : List ℕ),
      acc.Pairwise (· > ·) → (∀ x ∈ acc, x < a) →
      (filterTreePassMulti M ps steps a fac acc).Pairwise (· < ·)
  | 0, _, _, acc, hacc, _ => by simpa [filterTreePassMulti, List.pairwise_reverse] using hacc
  | steps + 1, a, fac, acc, hacc, hlt => by
    simp only [filterTreePassMulti]
    split_ifs
    · refine filterTreePassMulti_pairwise M ps steps (a + 1) _ (a :: acc)
        (List.pairwise_cons.mpr ⟨fun x hx => hlt x hx, hacc⟩) fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hx'
          · omega
          · exact lt_trans (hlt x hx') (by omega)
    · exact filterTreePassMulti_pairwise M ps steps (a + 1) _ acc hacc fun x hx => lt_trans (hlt x hx) (by omega)

lemma filterTreePassMulti_ge (M : ℕ) (ps : List (ℕ × Word32Tree)) :
    ∀ (steps a fac : ℕ) (acc : List ℕ) (x : ℕ),
      2 ≤ a → (∀ y ∈ acc, 2 ≤ y) → x ∈ filterTreePassMulti M ps steps a fac acc → 2 ≤ x
  | 0, _, _, acc, x, _, hacc, hx => by simp only [filterTreePassMulti, List.mem_reverse] at hx; exact hacc x hx
  | steps + 1, a, fac, acc, x, ha, hacc, hx => by
    simp only [filterTreePassMulti] at hx
    split_ifs at hx
    · exact filterTreePassMulti_ge M ps steps (a + 1) _ (a :: acc) x (by omega)
        (fun y hy => by rcases List.mem_cons.mp hy with rfl | hy' <;> [exact ha; exact hacc y hy']) hx
    · exact filterTreePassMulti_ge M ps steps (a + 1) _ acc x (by omega) hacc hx

lemma filterTreePassMulti_mem (M : ℕ) (hM : 1 < M) (ps : List (ℕ × Word32Tree)) (k : ℕ)
    (hps : ∀ x ∈ ps, 1 < x.1 ∧ x.1 ∣ M ∧ allCover x.2 k x.1 x.1 0 = true) :
    ∀ (steps a fac : ℕ) (acc : List ℕ) (A B : ℕ),
      1 ≤ a → fac = (a - 1).factorial % M →
      a ≤ A → A < a + steps →
      A.factorial = ∏ i ∈ Finset.range k, (B + 1 + i) →
      A ∈ filterTreePassMulti M ps steps a fac acc
  | 0, a, _, _, A, _, _, _, hge, hlt, _ => by omega
  | steps + 1, a, fac, acc, A, B, ha, hfac, hge, hlt, hEq => by
    simp only [filterTreePassMulti]
    have hfac' : (fac * a) % M = a.factorial % M := by
      rw [hfac, Nat.mod_mul_mod, mul_comm, Nat.mul_factorial_pred (by omega : a ≠ 0)]
    by_cases hAa : A = a
    · subst hAa
      have hhit : checkTreeList (fac * A % M) ps = true :=
        checkTreeList_eq_true (by rw [hfac', hEq]) ps hps
      rw [hhit]; simp only [ite_true]
      exact mem_filterTreePassMulti_acc M ps steps (A + 1) _ (A :: acc) A (by simp)
    · split_ifs
      · exact filterTreePassMulti_mem M hM ps k hps steps (a + 1) (fac * a % M) (a :: acc) A B
          (by omega) (by simpa [Nat.add_sub_cancel] using hfac') (by omega) (by omega) hEq
      · exact filterTreePassMulti_mem M hM ps k hps steps (a + 1) (fac * a % M) acc A B
          (by omega) (by simpa [Nat.add_sub_cancel] using hfac') (by omega) (by omega) hEq

lemma mem_filterTreeSortedMulti_acc (M : ℕ) (ps : List (ℕ × Word32Tree)) :
    ∀ (steps a fac : ℕ) (targets acc : List ℕ) (A : ℕ),
      A ∈ acc → A ∈ filterTreeSortedMulti M ps steps a fac targets acc
  | 0, _, _, _, acc, A, h => by simpa [filterTreeSortedMulti] using h
  | _ + 1, _, _, [], acc, A, h => by simpa [filterTreeSortedMulti] using h
  | steps + 1, a, fac, t :: ts, acc, A, h => by
    simp only [filterTreeSortedMulti]
    split_ifs
    · exact mem_filterTreeSortedMulti_acc M ps steps (a + 1) _ ts (a :: acc) A (List.mem_cons_of_mem _ h)
    · exact mem_filterTreeSortedMulti_acc M ps steps (a + 1) _ ts acc A h
    · exact mem_filterTreeSortedMulti_acc M ps steps (a + 1) _ (t :: ts) acc A h

lemma filterTreeSortedMulti_pairwise (M : ℕ) (ps : List (ℕ × Word32Tree)) :
    ∀ (steps a fac : ℕ) (targets acc : List ℕ),
      targets.Pairwise (· < ·) → acc.Pairwise (· > ·) →
      (∀ x ∈ acc, ∀ y ∈ targets, x < y) → (∀ y ∈ targets, a ≤ y) →
      (filterTreeSortedMulti M ps steps a fac targets acc).Pairwise (· < ·)
  | 0, _, _, _, acc, _, hacc, _, _ => by simpa [filterTreeSortedMulti, List.pairwise_reverse] using hacc
  | _ + 1, _, _, [], acc, _, hacc, _, _ => by simpa [filterTreeSortedMulti, List.pairwise_reverse] using hacc
  | steps + 1, a, fac, t :: ts, acc, ht, hacc, hlt, hge => by
    simp only [filterTreeSortedMulti]
    have hts : ts.Pairwise (· < ·) := (List.pairwise_cons.mp ht).2
    have ht_lt : ∀ y ∈ ts, t < y := (List.pairwise_cons.mp ht).1
    split_ifs with ha hok
    · have ha_eq : a = t := by simpa using ha
      subst ha_eq
      refine filterTreeSortedMulti_pairwise M ps steps (a + 1) _ ts (a :: acc) hts ?_ ?_ ?_
      · exact List.pairwise_cons.mpr ⟨fun x hx => hlt x hx a (by simp), hacc⟩
      · intro x hx y hy
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact ht_lt y hy
        · exact hlt x hx' y (List.mem_cons_of_mem _ hy)
      · intro y hy; have := ht_lt y hy; omega
    · have ha_eq : a = t := by simpa using ha
      exact filterTreeSortedMulti_pairwise M ps steps (a + 1) _ ts acc hts hacc
        (fun x hx y hy => hlt x hx y (List.mem_cons_of_mem _ hy))
        (fun y hy => by have := ht_lt y hy; omega)
    · have hne : a ≠ t := by simpa using ha
      have hta : a < t := by have := hge t (by simp); omega
      exact filterTreeSortedMulti_pairwise M ps steps (a + 1) _ (t :: ts) acc ht hacc hlt
        (fun y hy => by
          rcases List.mem_cons.mp hy with rfl | hy'
          · omega
          · have := ht_lt y hy'; omega)

lemma filterTreeSortedMulti_ge (M : ℕ) (ps : List (ℕ × Word32Tree)) :
    ∀ (steps a fac : ℕ) (targets acc : List ℕ) (x : ℕ),
      2 ≤ a → (∀ y ∈ targets, 2 ≤ y) → (∀ y ∈ acc, 2 ≤ y) →
      x ∈ filterTreeSortedMulti M ps steps a fac targets acc → 2 ≤ x
  | 0, _, _, _, acc, x, _, _, hacc, hx => by simp only [filterTreeSortedMulti, List.mem_reverse] at hx; exact hacc x hx
  | _ + 1, _, _, [], acc, x, _, _, hacc, hx => by simp only [filterTreeSortedMulti, List.mem_reverse] at hx; exact hacc x hx
  | steps + 1, a, fac, t :: ts, acc, x, ha, hts, hacc, hx => by
    simp only [filterTreeSortedMulti] at hx
    split_ifs at hx
    · exact filterTreeSortedMulti_ge M ps steps (a + 1) _ ts (a :: acc) x (by omega)
        (fun y hy => hts y (by simp [hy]))
        (fun y hy => by rcases List.mem_cons.mp hy with rfl | hy' <;> [exact ha; exact hacc y hy']) hx
    · exact filterTreeSortedMulti_ge M ps steps (a + 1) _ ts acc x (by omega)
        (fun y hy => hts y (by simp [hy])) hacc hx
    · exact filterTreeSortedMulti_ge M ps steps (a + 1) _ (t :: ts) acc x (by omega) hts hacc hx

lemma filterTreeSortedMulti_mem (M : ℕ) (hM : 1 < M) (ps : List (ℕ × Word32Tree)) (k : ℕ)
    (hps : ∀ x ∈ ps, 1 < x.1 ∧ x.1 ∣ M ∧ allCover x.2 k x.1 x.1 0 = true) :
    ∀ (steps a fac : ℕ) (targets acc : List ℕ) (A B : ℕ),
      1 ≤ a → fac = (a - 1).factorial % M →
      targets.Pairwise (· < ·) → (∀ y ∈ targets, a ≤ y) →
      A ∈ targets → A < a + steps →
      A.factorial = ∏ i ∈ Finset.range k, (B + 1 + i) →
      A ∈ filterTreeSortedMulti M ps steps a fac targets acc
  | 0, a, _, targets, acc, A, _, _, _, _, hge, hmem, hlt, _ => by have := hge A hmem; omega
  | _ + 1, _, _, [], _, _, _, _, _, _, _, hmem, _, _ => by simp at hmem
  | steps + 1, a, fac, t :: ts, acc, A, B, ha, hfac, ht, hge, hmem, hlt, hEq => by
    simp only [filterTreeSortedMulti]
    have hts : ts.Pairwise (· < ·) := (List.pairwise_cons.mp ht).2
    have ht_lt : ∀ y ∈ ts, t < y := (List.pairwise_cons.mp ht).1
    have hfac' : (fac * a) % M = a.factorial % M := by
      rw [hfac, Nat.mod_mul_mod, mul_comm, Nat.mul_factorial_pred (by omega : a ≠ 0)]
    by_cases hat : a = t
    · have hbeq : (a == t) = true := by simpa using hat
      simp only [hbeq, ↓reduceIte]
      rcases List.mem_cons.mp hmem with rfl | hmem'
      · have hhit : checkTreeList (fac * a % M) ps = true := by
          rw [← hat] at hEq
          exact checkTreeList_eq_true (by rw [hfac', hEq]) ps hps
        rw [hhit, ← hat]; simp only [ite_true]
        exact mem_filterTreeSortedMulti_acc M ps steps (a + 1) _ ts (a :: acc) a (by simp)
      · split_ifs
        · exact filterTreeSortedMulti_mem M hM ps k hps steps (a + 1) (fac * a % M) ts (a :: acc) A B
            (by omega) (by simpa [Nat.add_sub_cancel] using hfac') hts
            (fun y hy => by have := ht_lt y hy; omega) hmem' (by omega) hEq
        · exact filterTreeSortedMulti_mem M hM ps k hps steps (a + 1) (fac * a % M) ts acc A B
            (by omega) (by simpa [Nat.add_sub_cancel] using hfac') hts
            (fun y hy => by have := ht_lt y hy; omega) hmem' (by omega) hEq
    · have hbeq : (a == t) = false := beq_false_of_ne hat
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
      have hge' : ∀ y ∈ t :: ts, a + 1 ≤ y := by
        intro y hy
        have hta : t ≥ a := hge t (by simp)
        rcases List.mem_cons.mp hy with rfl | hy'
        · omega
        · have := ht_lt y hy'; omega
      exact filterTreeSortedMulti_mem M hM ps k hps steps (a + 1) (fac * a % M) (t :: ts) acc A B
        (by omega) (by simpa [Nat.add_sub_cancel] using hfac') ht hge' hmem (by omega) hEq

lemma stagedTreeSieve_mem (k : ℕ) (stages : List (ℕ × List (ℕ × Word32Tree))) (steps A B : ℕ)
    (hA2 : 2 ≤ A) (hAlt : A < 2 + steps)
    (hEq : A.factorial = ∏ i ∈ Finset.range k, (B + 1 + i))
    (hne : stages ≠ [])
    (hstages : ∀ st ∈ stages, 1 < st.1 ∧ ∀ x ∈ st.2, 1 < x.1 ∧ x.1 ∣ st.1 ∧ allCover x.2 k x.1 x.1 0 = true) :
    A ∈ stagedTreeSieve stages steps := by
  cases stages with
  | nil => exact absurd rfl hne
  | cons st0 rest =>
    obtain ⟨M0, ps0⟩ := st0
    have h0 := hstages (M0, ps0) (by simp)
    have hfold : ∀ (rs : List (ℕ × List (ℕ × Word32Tree))) (targets : List ℕ),
        (∀ st ∈ rs, 1 < st.1 ∧ ∀ x ∈ st.2, 1 < x.1 ∧ x.1 ∣ st.1 ∧ allCover x.2 k x.1 x.1 0 = true) →
        targets.Pairwise (· < ·) → (∀ y ∈ targets, 2 ≤ y) → A ∈ targets →
        A ∈ rs.foldl (fun t st => filterTreeSortedMulti st.1 st.2 steps 2 1 t []) targets := by
      intro rs
      induction rs with
      | nil => intro targets _ _ _ hmem; exact hmem
      | cons r rs' ih =>
        intro targets hrs hpw hge hmem
        obtain ⟨Mi, psi⟩ := r
        have hi := hrs (Mi, psi) (by simp)
        simp only [List.foldl_cons]
        refine ih _ (fun s hs => hrs s (by simp [hs])) ?_ ?_ ?_
        · exact filterTreeSortedMulti_pairwise Mi psi steps 2 1 targets [] hpw List.Pairwise.nil
            (fun _ h => by simp at h) hge
        · intro y hy
          exact filterTreeSortedMulti_ge Mi psi steps 2 1 targets [] y le_rfl hge (fun _ h => by simp at h) hy
        · exact filterTreeSortedMulti_mem Mi hi.1 psi k hi.2 steps 2 1 targets [] A B (by omega)
            (by simp [Nat.mod_eq_of_lt hi.1]) hpw hge hmem hAlt hEq
    simp only [stagedTreeSieve]
    refine hfold rest _ (fun s hs => hstages s (by simp [hs])) ?_ ?_ ?_
    · exact filterTreePassMulti_pairwise M0 ps0 steps 2 1 [] List.Pairwise.nil (fun _ h => by simp at h)
    · intro y hy
      exact filterTreePassMulti_ge M0 ps0 steps 2 1 [] y le_rfl (fun _ h => by simp at h) hy
    · exact filterTreePassMulti_mem M0 h0.1 ps0 k h0.2 steps 2 1 [] A B (by omega)
        (by simp [Nat.mod_eq_of_lt h0.1]) hA2 hAlt hEq

private lemma nat_eq_of_int_emod_eq {a b p : ℕ} (ha : a < p) (hb : b < p)
    (h : ((a : ℤ) % (p : ℤ)) = ((b : ℤ) % (p : ℤ))) : a = b := by
  have ha' : (a : ℤ) % (p : ℤ) = a := Int.emod_eq_of_lt (by omega) (by omega)
  have hb' : (b : ℤ) % (p : ℤ) = b := Int.emod_eq_of_lt (by omega) (by omega)
  omega

private lemma sq_sub_const_modEq (x c p : ℕ) (hc : c ≤ p) :
    ((x * x % p + p - c : ℕ) : ℤ) ≡ ((x : ℤ) * (x : ℤ) - (c : ℤ)) [ZMOD (p : ℤ)] := by
  have hle : c ≤ x * x % p + p := by omega
  rw [Int.ModEq, Nat.cast_sub hle, Nat.cast_add]
  have hmod : ((x * x % p : ℕ) : ℤ) = ((x : ℤ) * (x : ℤ)) % (p : ℤ) := by push_cast; rfl
  rw [hmod, sub_eq_add_neg, Int.add_emod, Int.add_emod (((x : ℤ) * (x : ℤ)) % (p : ℤ)),
    Int.emod_self, add_zero, Int.emod_emod, ← Int.add_emod, ← sub_eq_add_neg,
    Int.sub_emod, Int.emod_emod, ← Int.sub_emod]

private lemma odd_prod_step {a r c p : ℕ} {P : ℤ} (hc : c ≤ p)
    (ha : (a : ℤ) ≡ P [ZMOD (p : ℤ)]) :
    (((a * ((r * r) % p + p - c) : ℕ) : ℤ) % (p : ℤ)) =
      ((P * ((r : ℤ) * (r : ℤ) - (c : ℤ))) % (p : ℤ)) := by
  push_cast
  exact Int.ModEq.mul ha (sq_sub_const_modEq r c p hc)

private lemma odd_prod_step_mod (a r c p : ℕ) {P : ℤ} (hc : c ≤ p)
    (ha : (a : ℤ) ≡ P [ZMOD (p : ℤ)]) :
    ((a * ((r * r) % p + p - c) % p : ℕ) : ℤ) ≡
      P * ((r : ℤ) * (r : ℤ) - (c : ℤ)) [ZMOD (p : ℤ)] := by
  have hmod : ((a * ((r * r) % p + p - c) % p : ℕ) : ℤ) ≡
      ((a * ((r * r) % p + p - c) : ℕ) : ℤ) [ZMOD (p : ℤ)] := by
    rw [Int.ModEq]; push_cast; rw [Int.emod_emod]
  exact hmod.trans (odd_prod_step hc ha)

lemma prodMid_eq (k b p : ℕ) (hp : 49 < p)
    (hk : k ∈ [3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]) :
    prodMid k b p = prodMod b k p := by
  rw [prodMod_eq b k p (by omega)]
  have hlt1 : prodMid k b p < p := by
    rcases (by simpa using hk : k = 3 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨
        k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact Nat.mod_lt _ (by omega)
  have hlt2 : (∏ i ∈ Finset.range k, (b + 1 + i)) % p < p := Nat.mod_lt _ (by omega)
  rcases (by simpa using hk : k = 3 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨
      k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply nat_eq_of_int_emod_eq hlt1 hlt2
    have hm : prodMid 3 b p = (b + 2) * ((b + 2) * (b + 2) % p + p - 1) % p := rfl
    have h1 := odd_prod_step_mod (b + 2) (b + 2) 1 p (P := (b + 2 : ℤ)) (by omega) (by push_cast; rfl)
    rw [Int.ModEq] at h1
    rw [hm, h1]
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul]; push_cast; rw [Int.emod_emod]; congr 1; ring
  · apply nat_eq_of_int_emod_eq hlt1 hlt2
    have hm : prodMid 5 b p = ((b + 3) * ((b + 3) * (b + 3) % p + p - 1) % p) * ((b + 3) * (b + 3) % p + p - 4) % p := rfl
    have h1 := odd_prod_step_mod (b + 3) (b + 3) 1 p (P := (b + 3 : ℤ)) (by omega) (by push_cast; rfl)
    have h2 := odd_prod_step_mod _ (b + 3) 4 p (by omega) h1
    rw [Int.ModEq] at h2
    rw [hm, h2]
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul]; push_cast; rw [Int.emod_emod]; congr 1; ring
  · simp only [prodMid]
    have hu : ((b + 1) * (b + 6)) % p ≡ (b + 1) * (b + 6) [MOD p] := Nat.mod_modEq _ _
    have h1 := (Nat.mod_modEq _ p).trans (hu.mul (hu.add_right 4))
    have hm := h1.mul (hu.add_right 6)
    rw [Nat.ModEq] at hm
    rw [hm]; congr 1; simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul]; ring
  · apply nat_eq_of_int_emod_eq hlt1 hlt2
    have h1 := odd_prod_step_mod (b + 4) (b + 4) 1 p (P := (b + 4 : ℤ)) (by omega) (by push_cast; rfl)
    have h2 := odd_prod_step_mod _ (b + 4) 4 p (by omega) h1
    have h3 := odd_prod_step_mod _ (b + 4) 9 p (by omega) h2
    rw [Int.ModEq] at h3
    simp only [prodMid]; rw [h3]
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul]; push_cast; rw [Int.emod_emod]; congr 1; ring
  · simp only [prodMid]
    have hu : ((b + 1) * (b + 8)) % p ≡ (b + 1) * (b + 8) [MOD p] := Nat.mod_modEq _ _
    have h1 := (Nat.mod_modEq _ p).trans (hu.mul (hu.add_right 6))
    have h2 := (Nat.mod_modEq _ p).trans (h1.mul (hu.add_right 10))
    have hm := h2.mul (hu.add_right 12)
    rw [Nat.ModEq] at hm
    rw [hm]; congr 1; simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul]; ring
  · apply nat_eq_of_int_emod_eq hlt1 hlt2
    have h1 := odd_prod_step_mod (b + 5) (b + 5) 1 p (P := (b + 5 : ℤ)) (by omega) (by push_cast; rfl)
    have h2 := odd_prod_step_mod _ (b + 5) 4 p (by omega) h1
    have h3 := odd_prod_step_mod _ (b + 5) 9 p (by omega) h2
    have h4 := odd_prod_step_mod _ (b + 5) 16 p (by omega) h3
    rw [Int.ModEq] at h4
    simp only [prodMid]; rw [h4]
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul]; push_cast; rw [Int.emod_emod]; congr 1; ring
  · simp only [prodMid]
    have hu : ((b + 1) * (b + 10)) % p ≡ (b + 1) * (b + 10) [MOD p] := Nat.mod_modEq _ _
    have h1 := (Nat.mod_modEq _ p).trans (hu.mul (hu.add_right 8))
    have h2 := (Nat.mod_modEq _ p).trans (h1.mul (hu.add_right 14))
    have h3 := (Nat.mod_modEq _ p).trans (h2.mul (hu.add_right 18))
    have hm := h3.mul (hu.add_right 20)
    rw [Nat.ModEq] at hm
    rw [hm]; congr 1; simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul]; ring
  · apply nat_eq_of_int_emod_eq hlt1 hlt2
    have h1 := odd_prod_step_mod (b + 6) (b + 6) 1 p (P := (b + 6 : ℤ)) (by omega) (by push_cast; rfl)
    have h2 := odd_prod_step_mod _ (b + 6) 4 p (by omega) h1
    have h3 := odd_prod_step_mod _ (b + 6) 9 p (by omega) h2
    have h4 := odd_prod_step_mod _ (b + 6) 16 p (by omega) h3
    have h5 := odd_prod_step_mod _ (b + 6) 25 p (by omega) h4
    rw [Int.ModEq] at h5
    simp only [prodMid]; rw [h5]
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul]; push_cast; rw [Int.emod_emod]; congr 1; ring
  · simp only [prodMid]
    have hu : ((b + 1) * (b + 12)) % p ≡ (b + 1) * (b + 12) [MOD p] := Nat.mod_modEq _ _
    have h1 := (Nat.mod_modEq _ p).trans (hu.mul (hu.add_right 10))
    have h2 := (Nat.mod_modEq _ p).trans (h1.mul (hu.add_right 18))
    have h3 := (Nat.mod_modEq _ p).trans (h2.mul (hu.add_right 24))
    have h4 := (Nat.mod_modEq _ p).trans (h3.mul (hu.add_right 28))
    have hm := h4.mul (hu.add_right 30)
    rw [Nat.ModEq] at hm
    rw [hm]; congr 1; simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul]; ring
  · apply nat_eq_of_int_emod_eq hlt1 hlt2
    have h1 := odd_prod_step_mod (b + 7) (b + 7) 1 p (P := (b + 7 : ℤ)) (by omega) (by push_cast; rfl)
    have h2 := odd_prod_step_mod _ (b + 7) 4 p (by omega) h1
    have h3 := odd_prod_step_mod _ (b + 7) 9 p (by omega) h2
    have h4 := odd_prod_step_mod _ (b + 7) 16 p (by omega) h3
    have h5 := odd_prod_step_mod _ (b + 7) 25 p (by omega) h4
    have h6 := odd_prod_step_mod _ (b + 7) 36 p (by omega) h5
    rw [Int.ModEq] at h6
    simp only [prodMid]; rw [h6]
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul]; push_cast; rw [Int.emod_emod]; congr 1; ring
  · simp only [prodMid]
    have hu : ((b + 1) * (b + 14)) % p ≡ (b + 1) * (b + 14) [MOD p] := Nat.mod_modEq _ _
    have h1 := (Nat.mod_modEq _ p).trans (hu.mul (hu.add_right 12))
    have h2 := (Nat.mod_modEq _ p).trans (h1.mul (hu.add_right 22))
    have h3 := (Nat.mod_modEq _ p).trans (h2.mul (hu.add_right 30))
    have h4 := (Nat.mod_modEq _ p).trans (h3.mul (hu.add_right 36))
    have h5 := (Nat.mod_modEq _ p).trans (h4.mul (hu.add_right 40))
    have hm := h5.mul (hu.add_right 42)
    rw [Nat.ModEq] at hm
    rw [hm]; congr 1; simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul]; ring
  · apply nat_eq_of_int_emod_eq hlt1 hlt2
    have h1 := odd_prod_step_mod (b + 8) (b + 8) 1 p (P := (b + 8 : ℤ)) (by omega) (by push_cast; rfl)
    have h2 := odd_prod_step_mod _ (b + 8) 4 p (by omega) h1
    have h3 := odd_prod_step_mod _ (b + 8) 9 p (by omega) h2
    have h4 := odd_prod_step_mod _ (b + 8) 16 p (by omega) h3
    have h5 := odd_prod_step_mod _ (b + 8) 25 p (by omega) h4
    have h6 := odd_prod_step_mod _ (b + 8) 36 p (by omega) h5
    have h7 := odd_prod_step_mod _ (b + 8) 49 p (by omega) h6
    rw [Int.ModEq] at h7
    simp only [prodMid]; rw [h7]
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul]; push_cast; rw [Int.emod_emod]; congr 1; ring

private lemma prod_consec_ge_sub_emod (k p b : ℕ) (hp1 : 1 < p) (hb : p - k ≤ b) (hbp : b < p) :
    prodMod b k p = 0 := by
  rw [prodMod_eq b k p hp1]
  apply Nat.dvd_iff_mod_eq_zero.mp
  have hi : p - b - 1 < k := by omega
  have hdvd : p ∣ (b + 1 + (p - b - 1)) := ⟨1, by omega⟩
  exact dvd_trans hdvd (Finset.dvd_prod_of_mem (fun i => b + 1 + i) (Finset.mem_range.mpr hi))

private lemma prod_emod_congr {ι : Type*} [DecidableEq ι] (s : Finset ι) (f g : ι → ℤ) (m : ℤ)
    (h : ∀ i ∈ s, f i % m = g i % m) : (∏ i ∈ s, f i) % m = (∏ i ∈ s, g i) % m := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Int.mul_emod,
      h a (Finset.mem_insert_self a s), ih (fun i hi => h i (Finset.mem_insert_of_mem hi)),
      ← Int.mul_emod]

private lemma sub_emod_neg (p a : ℕ) (ha : a ≤ p) :
    ((p - a : ℕ) : ℤ) % (p : ℤ) = (-a : ℤ) % (p : ℤ) := by
  rw [Nat.cast_sub ha, ← Int.ModEq]
  exact ((Int.modEq_zero_iff_dvd.mpr (dvd_refl (p : ℤ))).sub (Int.ModEq.refl (a : ℤ))).trans (by simp [Int.ModEq])

private lemma prod_consec_symm (k p b : ℕ) (hk : k ≤ p) (hb : b + k ≤ p) :
    ((∏ i ∈ Finset.range k, (p - k - b + i) : ℕ) : ℤ) % (p : ℤ) =
      ((-1 : ℤ) ^ k * (∏ i ∈ Finset.range k, (b + 1 + i) : ℕ)) % (p : ℤ) := by
  have h1 : (∏ i ∈ Finset.range k, (p - k - b + i) : ℕ) =
      ∏ i ∈ Finset.range k, (p - (b + 1 + (k - 1 - i))) := by
    refine Finset.prod_congr rfl fun i hi => ?_
    have hi' := Finset.mem_range.mp hi
    have hle1 : b + 1 + (k - 1 - i) ≤ p := by omega
    have hpkb : b ≤ p - k := by omega
    have hk1 : 1 ≤ k := by omega
    zify [hle1, hk, hpkb, hk1, (by omega : i ≤ k - 1)]
    ring
  rw [h1, Nat.cast_prod]
  have h2 : (∏ i ∈ Finset.range k, ((p - (b + 1 + (k - 1 - i)) : ℕ) : ℤ)) % (p : ℤ) =
      (∏ i ∈ Finset.range k, (-((b + 1 + (k - 1 - i) : ℕ) : ℤ))) % (p : ℤ) := by
    refine prod_emod_congr _ _ _ _ fun i hi => ?_
    have hi' := Finset.mem_range.mp hi
    exact sub_emod_neg p _ (by omega)
  rw [h2, Finset.prod_neg, Finset.card_range, ← Nat.cast_prod,
    Finset.prod_range_reflect (fun i => b + 1 + i) k]

private lemma allCover_of_forall (t : Word32Tree) (k p : ℕ)
    (h : ∀ b < p, t.getBit (prodMod b k p) = true) :
    ∀ n lo, lo + n ≤ p → allCover t k p n lo = true
  | 0, _, _ => rfl
  | n + 1, lo, hle => by
    simp only [allCover, h lo (by omega), ↓reduceIte]
    exact allCover_of_forall t k p h n (lo + 1) (by omega)

private lemma allCoverEven_spec (t : Word32Tree) (k p : ℕ) :
    ∀ (n lo b : ℕ), allCoverEven t k p n lo = true → lo ≤ b → b < lo + n →
      t.getBit (prodMid k b p) = true
  | 0, _, _, _, hlo, hlt => by omega
  | n + 1, lo, b, hcov, hlo, hlt => by
    simp only [allCoverEven] at hcov
    split_ifs at hcov with hhead
    by_cases hbe : b = lo
    · subst hbe; exact hhead
    · exact allCoverEven_spec t k p n (lo + 1) b hcov (by omega) (by omega)

private lemma allCoverOdd_spec (t : Word32Tree) (k p : ℕ) :
    ∀ (n lo b : ℕ), allCoverOdd t k p n lo = true → lo ≤ b → b < lo + n →
      t.getBit (prodMid k b p) = true ∧ t.getBit ((p - prodMid k b p) % p) = true
  | 0, _, _, _, hlo, hlt => by omega
  | n + 1, lo, b, hcov, hlo, hlt => by
    simp only [allCoverOdd, Bool.and_eq_true] at hcov
    split_ifs at hcov with hhead
    by_cases hbe : b = lo
    · subst hbe; exact hhead
    · exact allCoverOdd_spec t k p n (lo + 1) b hcov (by omega) (by omega)

lemma allCoverEven_add (t : Word32Tree) (k p : ℕ) :
    ∀ n1 n2 lo, allCoverEven t k p (n1 + n2) lo =
      (allCoverEven t k p n1 lo && allCoverEven t k p n2 (lo + n1))
  | 0, n2, lo => by simp [allCoverEven]
  | n1 + 1, n2, lo => by
    have : n1 + 1 + n2 = (n1 + n2) + 1 := by omega
    rw [this, allCoverEven, allCoverEven]
    split_ifs with h
    · rw [allCoverEven_add t k p n1 n2 (lo + 1), show lo + 1 + n1 = lo + (n1 + 1) by omega]
    · rfl

lemma allCoverOdd_add (t : Word32Tree) (k p : ℕ) :
    ∀ n1 n2 lo, allCoverOdd t k p (n1 + n2) lo =
      (allCoverOdd t k p n1 lo && allCoverOdd t k p n2 (lo + n1))
  | 0, n2, lo => by simp [allCoverOdd]
  | n1 + 1, n2, lo => by
    have : n1 + 1 + n2 = (n1 + n2) + 1 := by omega
    rw [this, allCoverOdd, allCoverOdd]
    split_ifs with h
    · rw [allCoverOdd_add t k p n1 n2 (lo + 1), show lo + 1 + n1 = lo + (n1 + 1) by omega]
    · rfl

lemma allCover_of_even (t : Word32Tree) (k p : ℕ) (hp : 49 < p)
    (hk : k ∈ [6, 8, 10, 12, 14])
    (h0 : t.getBit 0 = true)
    (hcov : allCoverEven t k p ((p - k) / 2 + 1) 0 = true) :
    allCover t k p p 0 = true := by
  have hk' : k ∈ [3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] := by
    rcases (by simpa using hk : k = 6 ∨ k = 8 ∨ k = 10 ∨ k = 12 ∨ k = 14) with
      rfl | rfl | rfl | rfl | rfl <;> simp
  have hkeven : k % 2 = 0 := by
    rcases (by simpa using hk : k = 6 ∨ k = 8 ∨ k = 10 ∨ k = 12 ∨ k = 14) with
      rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hk_lt_p : k < p := by
    rcases (by simpa using hk : k = 6 ∨ k = 8 ∨ k = 10 ∨ k = 12 ∨ k = 14) with
      rfl | rfl | rfl | rfl | rfl <;> omega
  refine allCover_of_forall t k p (fun b hb => ?_) p 0 (by omega)
  by_cases hb1 : b ≤ (p - k) / 2
  · rw [← prodMid_eq k b p hp hk']
    exact allCoverEven_spec t k p ((p - k) / 2 + 1) 0 b hcov (Nat.zero_le _) (by omega)
  · by_cases hb2 : b < p - k
    · let b' := p - k - 1 - b
      have hb'_le : b' ≤ (p - k) / 2 := by omega
      have hsymm : prodMod b k p = prodMod b' k p := by
        rw [prodMod_eq b k p (by omega), prodMod_eq b' k p (by omega)]
        apply nat_eq_of_int_emod_eq (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))
        have hb'eq : p - k - b' = b + 1 := by dsimp only [b']; omega
        have hcongr : (∏ i ∈ Finset.range k, (b + 1 + i) : ℕ) =
            ∏ i ∈ Finset.range k, (p - k - b' + i) := by
          refine Finset.prod_congr rfl fun i _ => by rw [hb'eq]
        have h1 : ((∏ i ∈ Finset.range k, (b + 1 + i) : ℕ) : ℤ) % (p : ℤ) =
            ((∏ i ∈ Finset.range k, (b' + 1 + i) : ℕ) : ℤ) % (p : ℤ) := by
          rw [hcongr, prod_consec_symm k p b' hk_lt_p.le (by omega)]
          obtain ⟨j, hj⟩ := Nat.dvd_of_mod_eq_zero hkeven
          rw [hj, pow_mul, neg_one_sq, one_pow, one_mul]
        have hl : (((∏ i ∈ Finset.range k, (b + 1 + i)) % p : ℕ) : ℤ) =
            ((∏ i ∈ Finset.range k, (b + 1 + i) : ℕ) : ℤ) % (p : ℤ) := by push_cast; rfl
        have hr : (((∏ i ∈ Finset.range k, (b' + 1 + i)) % p : ℕ) : ℤ) =
            ((∏ i ∈ Finset.range k, (b' + 1 + i) : ℕ) : ℤ) % (p : ℤ) := by push_cast; rfl
        rw [hl, hr, Int.emod_emod, Int.emod_emod, h1]
      rw [hsymm, ← prodMid_eq k b' p hp hk']
      exact allCoverEven_spec t k p ((p - k) / 2 + 1) 0 b' hcov (Nat.zero_le _) (by omega)
    · rw [prod_consec_ge_sub_emod k p b (by omega) (by omega) hb]
      exact h0

lemma allCover_of_odd (t : Word32Tree) (k p : ℕ) (hp : 49 < p)
    (hk : k ∈ [3, 5, 7, 9, 11, 13, 15])
    (h0 : t.getBit 0 = true)
    (hcov : allCoverOdd t k p ((p - k) / 2 + 1) 0 = true) :
    allCover t k p p 0 = true := by
  have hk' : k ∈ [3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] := by
    rcases (by simpa using hk : k = 3 ∨ k = 5 ∨ k = 7 ∨ k = 9 ∨ k = 11 ∨ k = 13 ∨ k = 15) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  have hkodd : k % 2 = 1 := by
    rcases (by simpa using hk : k = 3 ∨ k = 5 ∨ k = 7 ∨ k = 9 ∨ k = 11 ∨ k = 13 ∨ k = 15) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hk_lt_p : k < p := by
    rcases (by simpa using hk : k = 3 ∨ k = 5 ∨ k = 7 ∨ k = 9 ∨ k = 11 ∨ k = 13 ∨ k = 15) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  refine allCover_of_forall t k p (fun b hb => ?_) p 0 (by omega)
  by_cases hb1 : b ≤ (p - k) / 2
  · rw [← prodMid_eq k b p hp hk']
    exact (allCoverOdd_spec t k p ((p - k) / 2 + 1) 0 b hcov (Nat.zero_le _) (by omega)).1
  · by_cases hb2 : b < p - k
    · let b' := p - k - 1 - b
      have hb'_le : b' ≤ (p - k) / 2 := by omega
      have hsymm : prodMod b k p = (p - prodMid k b' p) % p := by
        rw [prodMid_eq k b' p hp hk', prodMod_eq b k p (by omega), prodMod_eq b' k p (by omega)]
        apply nat_eq_of_int_emod_eq (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))
        have hb'eq : p - k - b' = b + 1 := by dsimp only [b']; omega
        have hcongr : (∏ i ∈ Finset.range k, (b + 1 + i) : ℕ) =
            ∏ i ∈ Finset.range k, (p - k - b' + i) := by
          refine Finset.prod_congr rfl fun i _ => by rw [hb'eq]
        have hmod_symm : ((∏ i ∈ Finset.range k, (b + 1 + i) : ℕ) : ℤ) % (p : ℤ) =
            (-((∏ i ∈ Finset.range k, (b' + 1 + i) : ℕ) : ℤ)) % (p : ℤ) := by
          rw [hcongr, prod_consec_symm k p b' hk_lt_p.le (by omega)]
          have hneg1 : (-1 : ℤ) ^ k = -1 := by
            rw [← Nat.div_add_mod k 2, hkodd, pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one]
          rw [hneg1, neg_one_mul]
        have hlt_b' : (∏ i ∈ Finset.range k, (b' + 1 + i)) % p < p := Nat.mod_lt _ (by omega)
        have hsub := sub_emod_neg p ((∏ i ∈ Finset.range k, (b' + 1 + i)) % p) hlt_b'.le
        have hneg : (-((∏ i ∈ Finset.range k, (b' + 1 + i) : ℕ) : ℤ)) % (p : ℤ) =
            (-(((∏ i ∈ Finset.range k, (b' + 1 + i)) % p : ℕ) : ℤ)) % (p : ℤ) := by
          change (-((∏ i ∈ Finset.range k, (b' + 1 + i) : ℕ) : ℤ)) ≡
            (-(((∏ i ∈ Finset.range k, (b' + 1 + i)) % p : ℕ) : ℤ)) [ZMOD (p : ℤ)]
          exact Int.ModEq.neg (by rw [Int.ModEq]; push_cast; rw [Int.emod_emod])
        have hl : (((∏ i ∈ Finset.range k, (b + 1 + i)) % p : ℕ) : ℤ) =
            ((∏ i ∈ Finset.range k, (b + 1 + i) : ℕ) : ℤ) % (p : ℤ) := by push_cast; rfl
        have hr : (((p - (∏ i ∈ Finset.range k, (b' + 1 + i)) % p) % p : ℕ) : ℤ) =
            ((p - (∏ i ∈ Finset.range k, (b' + 1 + i)) % p : ℕ) : ℤ) % (p : ℤ) := by push_cast; rfl
        rw [hl, hr, Int.emod_emod, hmod_symm, hneg, ← hsub, Int.emod_emod]
      rw [hsymm]
      exact (allCoverOdd_spec t k p ((p - k) / 2 + 1) 0 b' hcov (Nat.zero_le _) (by omega)).2
    · rw [prod_consec_ge_sub_emod k p b (by omega) (by omega) hb]
      exact h0

end SuranyiSieve
