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

/-! ## 1. Sparse Bool `BitTree` & Image-Set Sieve (for `k ≥ 3`) -/

inductive BitTree where
  | empty
  | leaf (b : Bool)
  | node (l r : BitTree)

def BitTree.get : ℕ → BitTree → ℕ → Bool
  | _, .empty, _ => false
  | 0, .leaf b, _ => b
  | d + 1, .node l r, i =>
    if i % 2 == 1 then r.get d (i / 2) else l.get d (i / 2)
  | _, _, _ => false

def BitTree.singleton : ℕ → ℕ → BitTree
  | 0, _ => .leaf true
  | d + 1, i =>
    if i % 2 == 1 then .node .empty (singleton d (i / 2))
    else .node (singleton d (i / 2)) .empty

def BitTree.merge : BitTree → BitTree → BitTree
  | .empty, t => t
  | t, .empty => t
  | .leaf a, .leaf b => .leaf (a || b)
  | .node l1 r1, .node l2 r2 => .node (merge l1 l2) (merge r1 r2)
  | t, _ => t

def BitTree.buildRange (d_tree : ℕ) (f : ℕ → ℕ) : ℕ → ℕ → BitTree
  | 0, lo => BitTree.singleton d_tree (f lo)
  | d + 1, lo =>
    BitTree.merge
      (buildRange d_tree f d lo)
      (buildRange d_tree f d (lo + 2 ^ d))

def BitTree.WF : ℕ → BitTree → Prop
  | _, .empty => True
  | 0, .leaf _ => True
  | d + 1, .node l r => l.WF d ∧ r.WF d
  | _, _ => False

lemma BitTree.singleton_wf : ∀ (d i : ℕ), (BitTree.singleton d i).WF d
  | 0, _ => trivial
  | d + 1, i => by
    simp only [BitTree.singleton]
    split_ifs
    · exact ⟨by simp [BitTree.WF], singleton_wf d _⟩
    · exact ⟨singleton_wf d _, by simp [BitTree.WF]⟩

lemma BitTree.merge_wf : ∀ {d : ℕ} {t1 t2 : BitTree}, t1.WF d → t2.WF d → (BitTree.merge t1 t2).WF d
  | _, .empty, _, _, h2 => by simpa [BitTree.merge] using h2
  | _, t1, .empty, h1, _ => by cases t1 <;> simpa [BitTree.merge] using h1
  | 0, .leaf _, .leaf _, _, _ => trivial
  | d + 1, .node _ _, .node _ _, h1, h2 => ⟨merge_wf h1.1 h2.1, merge_wf h1.2 h2.2⟩
  | 0, .node _ _, _, h1, _ => False.elim h1
  | 0, .leaf _, .node _ _, _, h2 => False.elim h2
  | d + 1, .leaf _, _, h1, _ => False.elim h1
  | d + 1, .node _ _, .leaf _, _, h2 => False.elim h2

lemma BitTree.buildRange_wf (d_tree : ℕ) (f : ℕ → ℕ) :
    ∀ (d lo : ℕ), (BitTree.buildRange d_tree f d lo).WF d_tree
  | 0, lo => BitTree.singleton_wf d_tree (f lo)
  | d + 1, lo => BitTree.merge_wf (buildRange_wf d_tree f d lo) (buildRange_wf d_tree f d _)

lemma BitTree.get_empty (d i : ℕ) : BitTree.get d .empty i = false := by
  cases d <;> rfl

lemma BitTree.get_singleton_self : ∀ (d i : ℕ), (BitTree.singleton d i).get d i = true
  | 0, _ => rfl
  | d + 1, i => by
    by_cases h : (i % 2 == 1) = true
    · simp only [BitTree.singleton, BitTree.get, h, ↓reduceIte]
      exact get_singleton_self d (i / 2)
    · simp only [BitTree.singleton, BitTree.get, h, Bool.false_eq_true, ↓reduceIte]
      exact get_singleton_self d (i / 2)

lemma BitTree.get_merge : ∀ {d : ℕ} {t1 t2 : BitTree} (i : ℕ),
    t1.WF d → t2.WF d → (BitTree.merge t1 t2).get d i = (t1.get d i || t2.get d i)
  | d, .empty, t2, i, _, _ => by simp [BitTree.merge, BitTree.get_empty]
  | d, t1, .empty, i, _, _ => by cases t1 <;> simp [BitTree.merge, BitTree.get_empty]
  | 0, .leaf a, .leaf b, i, _, _ => by simp [BitTree.merge, BitTree.get]
  | d + 1, .node l1 r1, .node l2 r2, i, h1, h2 => by
    simp only [BitTree.merge, BitTree.get]
    split_ifs <;> exact get_merge (i / 2) (by first | exact h1.1 | exact h1.2)
      (by first | exact h2.1 | exact h2.2)
  | 0, .node _ _, _, _, h1, _ => False.elim h1
  | 0, .leaf _, .node _ _, _, _, h2 => False.elim h2
  | d + 1, .leaf _, _, _, h1, _ => False.elim h1
  | d + 1, .node _ _, .leaf _, _, _, h2 => False.elim h2

lemma BitTree.buildRange_sound (d_tree : ℕ) (f : ℕ → ℕ) :
    ∀ (d lo x : ℕ), lo ≤ x → x < lo + 2 ^ d →
      (BitTree.buildRange d_tree f d lo).get d_tree (f x) = true
  | 0, lo, x, hlo, hhi => by
    have hx : x = lo := by omega
    subst hx
    exact BitTree.get_singleton_self d_tree (f x)
  | d + 1, lo, x, hlo, hhi => by
    simp only [BitTree.buildRange]
    rw [BitTree.get_merge _ (BitTree.buildRange_wf d_tree f d lo)
      (BitTree.buildRange_wf d_tree f d _)]
    by_cases h : x < lo + 2 ^ d
    · rw [buildRange_sound d_tree f d lo x hlo h, Bool.true_or]
    · have h1 : lo + 2 ^ d ≤ x := by omega
      have h2 : x < lo + 2 ^ d + 2 ^ d := by rw [pow_succ'] at hhi; omega
      rw [buildRange_sound d_tree f d (lo + 2 ^ d) x h1 h2, Bool.or_true]

/-- Product `(x + 1) * (x + 2) * ... * (x + k) % m`. -/
def prodConsecMod (m x : ℕ) : ℕ → ℕ
  | 0 => 1 % m
  | k + 1 => (prodConsecMod m x k * (x + 1 + k)) % m

lemma prodConsecMod_eq (m x : ℕ) (hm : 1 < m) :
    ∀ k, prodConsecMod m x k = (∏ i ∈ Finset.range k, (x + 1 + i)) % m
  | 0 => by simp [prodConsecMod, Nat.mod_eq_of_lt hm]
  | k + 1 => by
    simp only [prodConsecMod, Finset.prod_range_succ, prodConsecMod_eq m x hm k]
    rw [Nat.mod_mul_mod]

def buildImageTree (d_tree k m : ℕ) : BitTree :=
  BitTree.buildRange d_tree (fun x => prodConsecMod m x k) d_tree 0

lemma buildImageTree_sound (d_tree k m x : ℕ) (hm : 1 < m) (hx : x < 2 ^ d_tree) :
    (buildImageTree d_tree k m).get d_tree ((∏ i ∈ Finset.range k, (x + 1 + i)) % m) = true := by
  rw [← prodConsecMod_eq m x hm k]
  exact BitTree.buildRange_sound d_tree _ d_tree 0 x (Nat.zero_le x) (by simpa using hx)

/-- Filter `targets` (ascending list in `[2, limit]`) by keeping `a` only if
    `a! % m` is in `tree`. Returns filtered list in ascending order. -/
def filterTreePass (m d_tree : ℕ) (tree : BitTree) :
    ℕ → ℕ → ℕ → List ℕ → List ℕ → List ℕ
  | 0, _, _, _, acc => acc.reverse
  | _, _, _, [], acc => acc.reverse
  | steps + 1, a, fac, t :: ts, acc =>
    let fac' := (fac * a) % m
    if a == t then
      let acc' := if tree.get d_tree fac' then a :: acc else acc
      filterTreePass m d_tree tree steps (a + 1) fac' ts acc'
    else
      filterTreePass m d_tree tree steps (a + 1) fac' (t :: ts) acc

def sieveTreeList (k d_tree : ℕ) (ps : List ℕ) (init : List ℕ) (steps : ℕ) : List ℕ :=
  ps.foldl (fun targets p =>
    let tree := buildImageTree d_tree k p
    filterTreePass p d_tree tree steps 2 1 targets []) init

lemma mem_filterTreePass_acc (m d_tree : ℕ) (tree : BitTree) :
    ∀ (steps a fac : ℕ) (targets acc : List ℕ) (A : ℕ),
      A ∈ acc → A ∈ filterTreePass m d_tree tree steps a fac targets acc
  | 0, _, _, _, acc, A, h => by simpa [filterTreePass] using h
  | _ + 1, _, _, [], acc, A, h => by simpa [filterTreePass] using h
  | steps + 1, a, fac, t :: ts, acc, A, h => by
    simp only [filterTreePass]
    split_ifs with ha hget
    · exact mem_filterTreePass_acc m d_tree tree steps (a + 1) _ ts (a :: acc) A (List.mem_cons_of_mem _ h)
    · exact mem_filterTreePass_acc m d_tree tree steps (a + 1) _ ts acc A h
    · exact mem_filterTreePass_acc m d_tree tree steps (a + 1) _ (t :: ts) acc A h

lemma filterTreePass_pairwise (m d_tree : ℕ) (tree : BitTree) :
    ∀ (steps a fac : ℕ) (targets acc : List ℕ),
      targets.Pairwise (· < ·) → acc.Pairwise (· > ·) →
      (∀ x ∈ acc, ∀ y ∈ targets, x < y) →
      (filterTreePass m d_tree tree steps a fac targets acc).Pairwise (· < ·)
  | 0, _, _, _, acc, _, hacc, _ => by
    simpa [filterTreePass, List.pairwise_reverse] using hacc
  | _ + 1, _, _, [], acc, _, hacc, _ => by
    simpa [filterTreePass, List.pairwise_reverse] using hacc
  | steps + 1, a, fac, t :: ts, acc, ht, hacc, hlt => by
    simp only [filterTreePass]
    have hts : ts.Pairwise (· < ·) := (List.pairwise_cons.mp ht).2
    have ht_lt : ∀ y ∈ ts, t < y := (List.pairwise_cons.mp ht).1
    split_ifs with ha hget
    · have ha_eq : a = t := by simpa using ha
      subst ha_eq
      refine filterTreePass_pairwise m d_tree tree steps (a + 1) _ ts (a :: acc) hts ?_ ?_
      · exact List.pairwise_cons.mpr ⟨fun x hx => hlt x hx a (by simp), hacc⟩
      · intro x hx y hy
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact ht_lt y hy
        · exact hlt x hx' y (List.mem_cons_of_mem _ hy)
    · exact filterTreePass_pairwise m d_tree tree steps (a + 1) _ ts acc hts hacc
        fun x hx y hy => hlt x hx y (List.mem_cons_of_mem _ hy)
    · exact filterTreePass_pairwise m d_tree tree steps (a + 1) _ (t :: ts) acc ht hacc hlt

lemma filterTreePass_mem (m d_tree : ℕ) (tree : BitTree) (hm : 1 < m) :
    ∀ (steps a fac : ℕ) (targets acc : List ℕ),
      2 ≤ a → fac = (a - 1).factorial % m →
      targets.Pairwise (· < ·) → (∀ x ∈ targets, a ≤ x) →
      ∀ A ∈ targets, A < a + steps →
        tree.get d_tree (A.factorial % m) = true →
        A ∈ filterTreePass m d_tree tree steps a fac targets acc
  | 0, a, _, targets, acc, _, _, _, hge, A, hmem, hlt, _ => by
    have := hge A hmem; omega
  | steps + 1, a, fac, [], acc, _, _, _, _, A, hmem, _, _ => by simp at hmem
  | steps + 1, a, fac, t :: ts, acc, ha, hfac, ht, hge, A, hmem, hlt, htree => by
    simp only [filterTreePass]
    have hts : ts.Pairwise (· < ·) := (List.pairwise_cons.mp ht).2
    have ht_lt : ∀ y ∈ ts, t < y := (List.pairwise_cons.mp ht).1
    have hfac' : (fac * a) % m = a.factorial % m := by
      rw [hfac, Nat.mod_mul_mod, mul_comm, Nat.mul_factorial_pred (by omega : a ≠ 0)]
    by_cases hat : a = t
    · have hbeq : (a == t) = true := by simpa using hat
      simp only [hbeq, ↓reduceIte]
      rcases List.mem_cons.mp hmem with rfl | hmem'
      · rw [← hat] at htree
        rw [hfac', htree]
        simp only [ite_true]
        rw [← hat]
        exact mem_filterTreePass_acc m d_tree tree steps (a + 1) _ ts (a :: acc) a (by simp)
      · have hA_ge : a + 1 ≤ A := by have := ht_lt A hmem'; omega
        split_ifs with hget
        · exact filterTreePass_mem m d_tree tree hm steps (a + 1) ((fac * a) % m) ts (a :: acc)
            (by omega) (by simpa [Nat.add_sub_cancel] using hfac') hts
            (fun x hx => by have := ht_lt x hx; omega) A hmem' (by omega) htree
        · exact filterTreePass_mem m d_tree tree hm steps (a + 1) ((fac * a) % m) ts acc
            (by omega) (by simpa [Nat.add_sub_cancel] using hfac') hts
            (fun x hx => by have := ht_lt x hx; omega) A hmem' (by omega) htree
    · have hbeq : (a == t) = false := beq_false_of_ne hat
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
      have hge' : ∀ x ∈ t :: ts, a + 1 ≤ x := by
        intro x hx
        have hta : t ≥ a := hge t (by simp)
        rcases List.mem_cons.mp hx with rfl | hx'
        · omega
        · have := ht_lt x hx'; omega
      exact filterTreePass_mem m d_tree tree hm steps (a + 1) ((fac * a) % m) (t :: ts) acc
        (by omega) (by simpa [Nat.add_sub_cancel] using hfac') ht hge' A hmem (by omega) htree

/-! ## 2. CRT-Packed Euler Sieve (for `k = 2, 4`) -/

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

lemma sieveTreeList_mem (k d_tree steps : ℕ) (ps : List ℕ) (A B : ℕ)
    (hA2 : 2 ≤ A) (hA_lt : A < 2 + steps)
    (hEq : A.factorial = ∏ i ∈ Finset.range k, (B + 1 + i))
    (hp_bounds : ∀ p ∈ ps, 1 < p ∧ p < 2 ^ d_tree) :
    A ∈ sieveTreeList k d_tree ps (List.range' 2 steps) steps := by
  have hfold : ∀ (qs : List ℕ) (init : List ℕ),
      (∀ p ∈ qs, 1 < p ∧ p < 2 ^ d_tree) →
      init.Pairwise (· < ·) → (∀ x ∈ init, 2 ≤ x) → A ∈ init →
      A ∈ qs.foldl (fun targets p =>
        let tree := buildImageTree d_tree k p
        filterTreePass p d_tree tree steps 2 1 targets []) init := by
    intro qs
    induction qs with
    | nil => intro init _ _ _ hA; exact hA
    | cons p qs ih =>
      intro init hq hp_pw hge hA
      have hp1 : 1 < p := (hq p (by simp)).1
      have hp_dt : p < 2 ^ d_tree := (hq p (by simp)).2
      have htree : (buildImageTree d_tree k p).get d_tree (A.factorial % p) = true := by
        have hprod_mod : A.factorial % p = (∏ i ∈ Finset.range k, (B % p + 1 + i)) % p := by
          rw [hEq, Finset.prod_nat_mod]
          symm
          rw [Finset.prod_nat_mod]
          congr 1
          refine Finset.prod_congr rfl fun i _ => ?_
          simp [Nat.add_mod]
        rw [hprod_mod]
        exact buildImageTree_sound d_tree k p (B % p) hp1 ((Nat.mod_lt B (by omega)).trans hp_dt)
      refine ih _ (fun q hqm => hq q (by simp [hqm])) ?_ ?_ ?_
      · exact filterTreePass_pairwise p d_tree _ steps 2 1 init [] hp_pw
          List.Pairwise.nil (fun _ h => by simp at h)
      · intro x hx
        have hge_aux : ∀ (st a fac : ℕ) (ts acc : List ℕ),
            (∀ y ∈ ts, 2 ≤ y) → (∀ y ∈ acc, 2 ≤ y) → 2 ≤ a →
            x ∈ filterTreePass p d_tree (buildImageTree d_tree k p) st a fac ts acc → 2 ≤ x := by
          intro st
          induction st with
          | zero =>
            intro a fac ts acc _ hacc _ hx'
            simp only [filterTreePass, List.mem_reverse] at hx'
            exact hacc x hx'
          | succ st ih_st =>
            intro a fac ts acc hts hacc ha hx'
            cases ts with
            | nil =>
              simp only [filterTreePass, List.mem_reverse] at hx'
              exact hacc x hx'
            | cons t ts' =>
              simp only [filterTreePass] at hx'
              split_ifs at hx'
              · exact ih_st (a + 1) _ ts' (a :: acc)
                  (fun y hy => hts y (by simp [hy]))
                  (fun y hy => by rcases List.mem_cons.mp hy with rfl | hy' <;> [exact ha; exact hacc y hy'])
                  (by omega) hx'
              · exact ih_st (a + 1) _ ts' acc (fun y hy => hts y (by simp [hy])) hacc (by omega) hx'
              · exact ih_st (a + 1) _ (t :: ts') acc hts hacc (by omega) hx'
        exact hge_aux steps 2 1 init [] hge (fun _ h => by simp at h) le_rfl hx
      · exact filterTreePass_mem p d_tree _ hp1 steps 2 1 init [] le_rfl
          (by simp [Nat.mod_eq_of_lt hp1]) hp_pw hge A hA hA_lt htree
  have hpw : ∀ (s n : ℕ), (List.range' s n).Pairwise (· < ·) := by
    intro s n
    induction n generalizing s with
    | zero => exact List.Pairwise.nil
    | succ n ih =>
      rw [List.range'_succ, List.pairwise_cons]
      exact ⟨fun y hy => by rw [List.mem_range'] at hy; omega, ih (s + 1)⟩
  refine hfold ps (List.range' 2 steps) hp_bounds (hpw 2 steps) ?_ ?_
  · intro x hx
    rw [List.mem_range'] at hx
    omega
  · rw [List.mem_range']
    exact ⟨A - 2, by omega, by omega⟩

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

def facModAux (M : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, acc => acc
  | steps + 1, i, acc => facModAux M steps (i + 1) ((acc * i) % M)

lemma facModAux_eq (M : ℕ) (hM : 1 < M) : ∀ (steps i acc : ℕ),
    1 ≤ i → acc = (i - 1).factorial % M →
    facModAux M steps i acc = (i - 1 + steps).factorial % M
  | 0, i, acc, _, hacc => by simpa [facModAux] using hacc
  | steps + 1, i, acc, hi, hacc => by
    simp only [facModAux]
    have hacc' : (acc * i) % M = i.factorial % M := by
      rw [hacc, Nat.mod_mul_mod, mul_comm, Nat.mul_factorial_pred (by omega : i ≠ 0)]
    have ih := facModAux_eq M hM steps (i + 1) ((acc * i) % M) (by omega)
      (by simpa [Nat.add_sub_cancel] using hacc')
    have hidx : i - 1 + (steps + 1) = i + 1 - 1 + steps := by omega
    rw [hidx]
    exact ih

/-! ## 3. Soundness for `SieveDefs` (`eulerPassTR` and `Leaf4096`) -/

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

lemma allCover_spec (t : Leaf4096) (k p d : ℕ) :
    ∀ (n lo b : ℕ), allCover t k p d n lo = true → lo ≤ b → b < lo + n →
      t.get (prodMod b k p) d = true
  | 0, _, _, _, hlo, hlt => by omega
  | n + 1, lo, b, hcov, hlo, hlt => by
    simp only [allCover] at hcov
    split_ifs at hcov with hhead
    by_cases hbe : b = lo
    · subst hbe; exact hhead
    · exact allCover_spec t k p d n (lo + 1) b hcov (by omega) (by omega)

lemma mem_filterLeafPass_acc (p d : ℕ) (t : Leaf4096) :
    ∀ (steps a fac : ℕ) (acc : List ℕ) (A : ℕ),
      A ∈ acc → A ∈ filterLeafPass p d t steps a fac acc
  | 0, _, _, _, A, h => by simpa [filterLeafPass] using h
  | steps + 1, a, fac, acc, A, h => by
    simp only [filterLeafPass]
    split_ifs
    · exact mem_filterLeafPass_acc p d t steps (a + 1) _ (a :: acc) A (List.mem_cons_of_mem _ h)
    · exact mem_filterLeafPass_acc p d t steps (a + 1) _ acc A h

lemma filterLeafPass_mem (p d : ℕ) (t : Leaf4096) (hp : 1 < p) (k : ℕ)
    (hcov : allCover t k p d p 0 = true) :
    ∀ (steps a fac : ℕ) (acc : List ℕ) (A B : ℕ),
      1 ≤ a → fac = (a - 1).factorial % p →
      a ≤ A → A < a + steps →
      A.factorial = ∏ i ∈ Finset.range k, (B + 1 + i) →
      A ∈ filterLeafPass p d t steps a fac acc
  | 0, a, _, _, A, _, _, _, hge, hlt, _ => by omega
  | steps + 1, a, fac, acc, A, B, ha, hfac, hge, hlt, hEq => by
    simp only [filterLeafPass]
    have hfac' : (fac * a) % p = a.factorial % p := by
      rw [hfac, Nat.mod_mul_mod, mul_comm, Nat.mul_factorial_pred (by omega : a ≠ 0)]
    by_cases hAa : A = a
    · subst hAa
      have hhit : t.get (fac * A % p) d = true := by
        rw [hfac', hEq, ← prodMod_eq B k p hp, ← prodMod_mod B k p]
        exact allCover_spec t k p d p 0 (B % p) hcov (Nat.zero_le _) (by simpa using Nat.mod_lt B (Nat.zero_lt_of_lt hp))
      rw [hhit]; simp only [ite_true]
      exact mem_filterLeafPass_acc p d t steps (A + 1) _ (A :: acc) A (by simp)
    · split_ifs
      · exact filterLeafPass_mem p d t hp k hcov steps (a + 1) (fac * a % p) (a :: acc) A B
          (by omega) (by simpa [Nat.add_sub_cancel] using hfac') (by omega) (by omega) hEq
      · exact filterLeafPass_mem p d t hp k hcov steps (a + 1) (fac * a % p) acc A B
          (by omega) (by simpa [Nat.add_sub_cancel] using hfac') (by omega) (by omega) hEq

lemma filterLeafPass_pairwise (p d : ℕ) (t : Leaf4096) :
    ∀ (steps a fac : ℕ) (acc : List ℕ),
      acc.Pairwise (· > ·) → (∀ x ∈ acc, x < a) →
      (filterLeafPass p d t steps a fac acc).Pairwise (· < ·)
  | 0, _, _, acc, hacc, _ => by simpa [filterLeafPass, List.pairwise_reverse] using hacc
  | steps + 1, a, fac, acc, hacc, hlt => by
    simp only [filterLeafPass]
    split_ifs
    · refine filterLeafPass_pairwise p d t steps (a + 1) _ (a :: acc) ?_ ?_
      · exact List.pairwise_cons.mpr ⟨fun x hx => hlt x hx, hacc⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · omega
        · exact lt_trans (hlt x hx') (by omega)
    · exact filterLeafPass_pairwise p d t steps (a + 1) _ acc hacc (fun x hx => lt_trans (hlt x hx) (by omega))

lemma filterLeafPass_ge (p d : ℕ) (t : Leaf4096) :
    ∀ (steps a fac : ℕ) (acc : List ℕ) (x : ℕ),
      2 ≤ a → (∀ y ∈ acc, 2 ≤ y) →
      x ∈ filterLeafPass p d t steps a fac acc → 2 ≤ x
  | 0, _, _, acc, x, _, hacc, hx => by
    simp only [filterLeafPass, List.mem_reverse] at hx; exact hacc x hx
  | steps + 1, a, fac, acc, x, ha, hacc, hx => by
    simp only [filterLeafPass] at hx
    split_ifs at hx
    · exact filterLeafPass_ge p d t steps (a + 1) _ (a :: acc) x (by omega)
        (fun y hy => by rcases List.mem_cons.mp hy with rfl | hy'; exact ha; exact hacc y hy') hx
    · exact filterLeafPass_ge p d t steps (a + 1) _ acc x (by omega) hacc hx

lemma mem_filterLeafTargets_acc (p d : ℕ) (t : Leaf4096) :
    ∀ (steps a fac : ℕ) (targets acc : List ℕ) (A : ℕ),
      A ∈ acc → A ∈ filterLeafTargets p d t steps a fac targets acc
  | 0, _, _, _, acc, A, h => by simpa [filterLeafTargets] using h
  | _ + 1, _, _, [], acc, A, h => by simpa [filterLeafTargets] using h
  | steps + 1, a, fac, target :: ts, acc, A, h => by
    simp only [filterLeafTargets]
    split_ifs
    · exact mem_filterLeafTargets_acc p d t steps (a + 1) _ ts (a :: acc) A (List.mem_cons_of_mem _ h)
    · exact mem_filterLeafTargets_acc p d t steps (a + 1) _ ts acc A h
    · exact mem_filterLeafTargets_acc p d t steps (a + 1) _ (target :: ts) acc A h

lemma filterLeafTargets_mem (p d : ℕ) (t : Leaf4096) (hp : 1 < p) (k : ℕ)
    (hcov : allCover t k p d p 0 = true) :
    ∀ (steps a fac : ℕ) (targets acc : List ℕ) (A B : ℕ),
      1 ≤ a → fac = (a - 1).factorial % p →
      targets.Pairwise (· < ·) → (∀ y ∈ targets, a ≤ y) →
      A ∈ targets → A < a + steps →
      A.factorial = ∏ i ∈ Finset.range k, (B + 1 + i) →
      A ∈ filterLeafTargets p d t steps a fac targets acc
  | 0, a, _, targets, acc, A, _, _, _, _, hge, hmem, hlt, _ => by
    have := hge A hmem; omega
  | steps + 1, a, fac, [], acc, A, _, _, _, _, _, hmem, _, _ => by simp at hmem
  | steps + 1, a, fac, target :: ts, acc, A, B, ha, hfac, ht, hge, hmem, hlt, hEq => by
    simp only [filterLeafTargets]
    have hts : ts.Pairwise (· < ·) := (List.pairwise_cons.mp ht).2
    have ht_lt : ∀ y ∈ ts, target < y := (List.pairwise_cons.mp ht).1
    have hfac' : (fac * a) % p = a.factorial % p := by
      rw [hfac, Nat.mod_mul_mod, mul_comm, Nat.mul_factorial_pred (by omega : a ≠ 0)]
    by_cases hat : a = target
    · have hbeq : (a == target) = true := by simpa using hat
      simp only [hbeq, ↓reduceIte]
      rcases List.mem_cons.mp hmem with rfl | hmem'
      · subst hat
        have hhit : t.get (fac * a % p) d = true := by
          rw [hfac', hEq, ← prodMod_eq B k p hp, ← prodMod_mod B k p]
          exact allCover_spec t k p d p 0 (B % p) hcov (Nat.zero_le _) (by simpa using Nat.mod_lt B (Nat.zero_lt_of_lt hp))
        rw [hhit]; simp only [ite_true]
        exact mem_filterLeafTargets_acc p d t steps (a + 1) _ ts (a :: acc) a (by simp)
      · split_ifs
        · exact filterLeafTargets_mem p d t hp k hcov steps (a + 1) (fac * a % p) ts (a :: acc) A B
            (by omega) (by simpa [Nat.add_sub_cancel] using hfac') hts
            (fun y hy => by have := ht_lt y hy; omega) hmem' (by omega) hEq
        · exact filterLeafTargets_mem p d t hp k hcov steps (a + 1) (fac * a % p) ts acc A B
            (by omega) (by simpa [Nat.add_sub_cancel] using hfac') hts
            (fun y hy => by have := ht_lt y hy; omega) hmem' (by omega) hEq
    · have hbeq : (a == target) = false := beq_false_of_ne hat
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
      have hge' : ∀ y ∈ target :: ts, a + 1 ≤ y := by
        intro y hy
        have hta : target ≥ a := hge target (by simp)
        rcases List.mem_cons.mp hy with rfl | hy'
        · omega
        · have := ht_lt y hy'; omega
      exact filterLeafTargets_mem p d t hp k hcov steps (a + 1) (fac * a % p) (target :: ts) acc A B
        (by omega) (by simpa [Nat.add_sub_cancel] using hfac') ht hge' hmem (by omega) hEq

lemma checkLeafList_eq_true {fac M k B : ℕ}
    (hfac : fac = (∏ i ∈ Finset.range k, (B + 1 + i)) % M) :
    ∀ (ps : List (ℕ × ℕ × Leaf4096)),
      (∀ x ∈ ps, 1 < x.1 ∧ x.1 ∣ M ∧ allCover x.2.2 k x.1 x.2.1 x.1 0 = true) →
      checkLeafList fac ps = true
  | [], _ => rfl
  | (p, d, t) :: ps, hps => by
    have hp1 : 1 < p := (hps (p, d, t) (by simp)).1
    have hpdvd : p ∣ M := (hps (p, d, t) (by simp)).2.1
    have hcov : allCover t k p d p 0 = true := (hps (p, d, t) (by simp)).2.2
    have hmod : fac % p = prodMod (B % p) k p := by
      rw [hfac, Nat.mod_mod_of_dvd _ hpdvd, ← prodMod_eq B k p hp1, prodMod_mod B k p]
    have hhit : t.get (fac % p) d = true := by
      rw [hmod]
      exact allCover_spec t k p d p 0 (B % p) hcov (Nat.zero_le _)
        (by simpa using Nat.mod_lt B (Nat.zero_lt_of_lt hp1))
    simp only [checkLeafList, hhit, ↓reduceIte]
    exact checkLeafList_eq_true hfac ps (fun x hx => hps x (by simp [hx]))

lemma mem_filterLeafPassMulti_acc (M : ℕ) (ps : List (ℕ × ℕ × Leaf4096)) :
    ∀ (steps a fac : ℕ) (acc : List ℕ) (A : ℕ),
      A ∈ acc → A ∈ filterLeafPassMulti M ps steps a fac acc
  | 0, _, _, _, A, h => by simpa [filterLeafPassMulti] using h
  | steps + 1, a, fac, acc, A, h => by
    simp only [filterLeafPassMulti]
    split_ifs
    · exact mem_filterLeafPassMulti_acc M ps steps (a + 1) _ (a :: acc) A (List.mem_cons_of_mem _ h)
    · exact mem_filterLeafPassMulti_acc M ps steps (a + 1) _ acc A h

lemma filterLeafPassMulti_mem (M : ℕ) (hM : 1 < M) (ps : List (ℕ × ℕ × Leaf4096)) (k : ℕ)
    (hps : ∀ x ∈ ps, 1 < x.1 ∧ x.1 ∣ M ∧ allCover x.2.2 k x.1 x.2.1 x.1 0 = true) :
    ∀ (steps a fac : ℕ) (acc : List ℕ) (A B : ℕ),
      1 ≤ a → fac = (a - 1).factorial % M →
      a ≤ A → A < a + steps →
      A.factorial = ∏ i ∈ Finset.range k, (B + 1 + i) →
      A ∈ filterLeafPassMulti M ps steps a fac acc
  | 0, a, _, _, A, _, _, _, hge, hlt, _ => by omega
  | steps + 1, a, fac, acc, A, B, ha, hfac, hge, hlt, hEq => by
    simp only [filterLeafPassMulti]
    have hfac' : (fac * a) % M = a.factorial % M := by
      rw [hfac, Nat.mod_mul_mod, mul_comm, Nat.mul_factorial_pred (by omega : a ≠ 0)]
    by_cases hAa : A = a
    · subst hAa
      have hhit : checkLeafList (fac * A % M) ps = true :=
        checkLeafList_eq_true (by rw [hfac', hEq]) ps hps
      rw [hhit]; simp only [ite_true]
      exact mem_filterLeafPassMulti_acc M ps steps (A + 1) _ (A :: acc) A (by simp)
    · split_ifs
      · exact filterLeafPassMulti_mem M hM ps k hps steps (a + 1) (fac * a % M) (a :: acc) A B
          (by omega) (by simpa [Nat.add_sub_cancel] using hfac') (by omega) (by omega) hEq
      · exact filterLeafPassMulti_mem M hM ps k hps steps (a + 1) (fac * a % M) acc A B
          (by omega) (by simpa [Nat.add_sub_cancel] using hfac') (by omega) (by omega) hEq

lemma eulerPassState_eq (c M : ℕ) (ps : List ℕ) :
    ∀ (steps a fac : ℕ) (acc : List ℕ),
      eulerPassState c M ps steps a fac acc =
        (eulerPassTR c M ps steps a fac acc, facModAux M steps a fac)
  | 0, _, _, _ => rfl
  | steps + 1, a, fac, acc => by
    simp only [eulerPassState, eulerPassTR, facModAux]
    split_ifs <;> exact eulerPassState_eq c M ps steps (a + 1) ((fac * a) % M) _

lemma filterLeafPassMultiState_eq (M : ℕ) (ps : List (ℕ × ℕ × Leaf4096)) :
    ∀ (steps a fac : ℕ) (acc : List ℕ),
      filterLeafPassMultiState M ps steps a fac acc =
        (filterLeafPassMulti M ps steps a fac acc, facModAux M steps a fac)
  | 0, _, _, _ => rfl
  | steps + 1, a, fac, acc => by
    simp only [filterLeafPassMultiState, filterLeafPassMulti, facModAux]
    split_ifs <;> exact filterLeafPassMultiState_eq M ps steps (a + 1) ((fac * a) % M) _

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

private lemma allCover_of_forall (t : Leaf4096) (k p d : ℕ)
    (h : ∀ b < p, t.get (prodMod b k p) d = true) :
    ∀ n lo, lo + n ≤ p → allCover t k p d n lo = true
  | 0, _, _ => rfl
  | n + 1, lo, hle => by
    simp only [allCover, h lo (by omega), ↓reduceIte]
    exact allCover_of_forall t k p d h n (lo + 1) (by omega)

private lemma allCoverEven_spec (t : Leaf4096) (k p d : ℕ) :
    ∀ (n lo b : ℕ), allCoverEven t k p d n lo = true → lo ≤ b → b < lo + n →
      t.get (prodMid k b p) d = true
  | 0, _, _, _, hlo, hlt => by omega
  | n + 1, lo, b, hcov, hlo, hlt => by
    simp only [allCoverEven] at hcov
    split_ifs at hcov with hhead
    by_cases hbe : b = lo
    · subst hbe; exact hhead
    · exact allCoverEven_spec t k p d n (lo + 1) b hcov (by omega) (by omega)

private lemma allCoverOdd_spec (t : Leaf4096) (k p d : ℕ) :
    ∀ (n lo b : ℕ), allCoverOdd t k p d n lo = true → lo ≤ b → b < lo + n →
      t.get (prodMid k b p) d = true ∧ t.get ((p - prodMid k b p) % p) d = true
  | 0, _, _, _, hlo, hlt => by omega
  | n + 1, lo, b, hcov, hlo, hlt => by
    simp only [allCoverOdd, Bool.and_eq_true] at hcov
    split_ifs at hcov with hhead
    by_cases hbe : b = lo
    · subst hbe; exact hhead
    · exact allCoverOdd_spec t k p d n (lo + 1) b hcov (by omega) (by omega)

lemma allCoverEven_add (t : Leaf4096) (k p d : ℕ) :
    ∀ n1 n2 lo, allCoverEven t k p d (n1 + n2) lo =
      (allCoverEven t k p d n1 lo && allCoverEven t k p d n2 (lo + n1))
  | 0, n2, lo => by simp [allCoverEven]
  | n1 + 1, n2, lo => by
    have : n1 + 1 + n2 = (n1 + n2) + 1 := by omega
    rw [this, allCoverEven, allCoverEven]
    split_ifs with h
    · rw [allCoverEven_add t k p d n1 n2 (lo + 1), show lo + 1 + n1 = lo + (n1 + 1) by omega]
    · rfl

lemma allCoverOdd_add (t : Leaf4096) (k p d : ℕ) :
    ∀ n1 n2 lo, allCoverOdd t k p d (n1 + n2) lo =
      (allCoverOdd t k p d n1 lo && allCoverOdd t k p d n2 (lo + n1))
  | 0, n2, lo => by simp [allCoverOdd]
  | n1 + 1, n2, lo => by
    have : n1 + 1 + n2 = (n1 + n2) + 1 := by omega
    rw [this, allCoverOdd, allCoverOdd]
    split_ifs with h
    · rw [allCoverOdd_add t k p d n1 n2 (lo + 1), show lo + 1 + n1 = lo + (n1 + 1) by omega]
    · rfl

lemma allCover_of_even (t : Leaf4096) (k p d : ℕ) (hp : 49 < p)
    (hk : k ∈ [6, 8, 10, 12, 14])
    (h0 : t.get 0 d = true)
    (hcov : allCoverEven t k p d ((p - k) / 2 + 1) 0 = true) :
    allCover t k p d p 0 = true := by
  have hk' : k ∈ [3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] := by
    rcases (by simpa using hk : k = 6 ∨ k = 8 ∨ k = 10 ∨ k = 12 ∨ k = 14) with
      rfl | rfl | rfl | rfl | rfl <;> simp
  have hkeven : k % 2 = 0 := by
    rcases (by simpa using hk : k = 6 ∨ k = 8 ∨ k = 10 ∨ k = 12 ∨ k = 14) with
      rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hk_lt_p : k < p := by
    rcases (by simpa using hk : k = 6 ∨ k = 8 ∨ k = 10 ∨ k = 12 ∨ k = 14) with
      rfl | rfl | rfl | rfl | rfl <;> omega
  refine allCover_of_forall t k p d (fun b hb => ?_) p 0 (by omega)
  by_cases hb1 : b ≤ (p - k) / 2
  · rw [← prodMid_eq k b p hp hk']
    exact allCoverEven_spec t k p d ((p - k) / 2 + 1) 0 b hcov (Nat.zero_le _) (by omega)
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
          obtain ⟨m, hm⟩ := Nat.dvd_of_mod_eq_zero hkeven
          rw [hm, pow_mul, neg_one_sq, one_pow, one_mul]
        have hl : (((∏ i ∈ Finset.range k, (b + 1 + i)) % p : ℕ) : ℤ) =
            ((∏ i ∈ Finset.range k, (b + 1 + i) : ℕ) : ℤ) % (p : ℤ) := by push_cast; rfl
        have hr : (((∏ i ∈ Finset.range k, (b' + 1 + i)) % p : ℕ) : ℤ) =
            ((∏ i ∈ Finset.range k, (b' + 1 + i) : ℕ) : ℤ) % (p : ℤ) := by push_cast; rfl
        rw [hl, hr, Int.emod_emod, Int.emod_emod, h1]
      rw [hsymm, ← prodMid_eq k b' p hp hk']
      exact allCoverEven_spec t k p d ((p - k) / 2 + 1) 0 b' hcov (Nat.zero_le _) (by omega)
    · rw [prod_consec_ge_sub_emod k p b (by omega) (by omega) hb]
      exact h0

lemma allCover_of_odd (t : Leaf4096) (k p d : ℕ) (hp : 49 < p)
    (hk : k ∈ [3, 5, 7, 9, 11, 13, 15])
    (h0 : t.get 0 d = true)
    (hcov : allCoverOdd t k p d ((p - k) / 2 + 1) 0 = true) :
    allCover t k p d p 0 = true := by
  have hk' : k ∈ [3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] := by
    rcases (by simpa using hk : k = 3 ∨ k = 5 ∨ k = 7 ∨ k = 9 ∨ k = 11 ∨ k = 13 ∨ k = 15) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  have hkodd : k % 2 = 1 := by
    rcases (by simpa using hk : k = 3 ∨ k = 5 ∨ k = 7 ∨ k = 9 ∨ k = 11 ∨ k = 13 ∨ k = 15) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hk_lt_p : k < p := by
    rcases (by simpa using hk : k = 3 ∨ k = 5 ∨ k = 7 ∨ k = 9 ∨ k = 11 ∨ k = 13 ∨ k = 15) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  refine allCover_of_forall t k p d (fun b hb => ?_) p 0 (by omega)
  by_cases hb1 : b ≤ (p - k) / 2
  · rw [← prodMid_eq k b p hp hk']
    exact (allCoverOdd_spec t k p d ((p - k) / 2 + 1) 0 b hcov (Nat.zero_le _) (by omega)).1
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
      exact (allCoverOdd_spec t k p d ((p - k) / 2 + 1) 0 b' hcov (Nat.zero_le _) (by omega)).2
    · rw [prod_consec_ge_sub_emod k p b (by omega) (by omega) hb]
      exact h0

end SuranyiSieve
