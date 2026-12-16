/-
  Asymptotic closure (`suranyi_gt_cutoff`) using `ChebyshevBound.theta_le_chebyshev`
  and disjoint `2`/`3`-blocks for all `A > cutoff(k mod 3)`.
-/


module

public import SuranyiProof.ChebyshevBound
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Data.Nat.Prime.Factorial

@[expose] public section

namespace SuranyiAsymptotic

open Real Chebyshev

def lowDeficit (v : ℕ) : ℝ :=
  match v with
  | 1 => 0.80
  | 2 => 0.60
  | 3 => 0.46
  | 4 => 0.31
  | 5 => 0.22
  | 6 => 0.16
  | 7 => 0.12
  | 8 => 0.08
  | 9 => 0.05
  | 10 => 0.03
  | _ => 0

lemma lowDeficit_nonneg (v : ℕ) : 0 ≤ lowDeficit v := by
  rcases v with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;> simp [lowDeficit] <;> norm_num

lemma lowDeficit_le (v : ℕ) : lowDeficit v ≤ 0.80 := by
  rcases v with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;> norm_num [lowDeficit]

lemma lowDeficit_antitone {u v : ℕ} (hu : 1 ≤ u) (huv : u ≤ v) :
    lowDeficit v ≤ lowDeficit u := by
  rcases u with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | u'
  · omega
  all_goals
    rcases v with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | v' <;>
      first | omega | norm_num [lowDeficit]

lemma log_factorial_ge (A : ℕ) : (A : ℝ) * Real.log A - A ≤ Real.log (A.factorial) := by
  have hT : Real.log (A.factorial) = ChebyshevBound.T A := by
    induction A with
    | zero => simp [ChebyshevBound.T]
    | succ n ih =>
      rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul (by positivity) (by positivity),
        ChebyshevBound.T_succ, ih, add_comm]
      push_cast; rfl
  rw [hT]
  exact ChebyshevBound.T_bound_lo A

/-- Disjoint `2`- and `3`-blocks `(Q, L)` with `1 + Q = L` from `[B + 1, B + k]`. -/
def blocks (B : ℕ) : ℕ → List (ℕ × ℕ)
  | 0 => []
  | 1 => []
  | 2 => [(B + 1, B + 2)]
  | 3 => [((B + 1) * (B + 3), (B + 2) ^ 2)]
  | 4 => [(B + 1, B + 2), (B + 3, B + 4)]
  | k + 3 => ((B + 1) * (B + 3), (B + 2) ^ 2) :: blocks (B + 3) k

lemma blocks_valid (B k : ℕ) : ∀ p ∈ blocks B k, 1 + p.1 = p.2 ∧ 0 < p.1 ∧ 0 < p.2 := by
  induction k using Nat.strong_induction_on generalizing B with
  | h k ih =>
    match k with
    | 0 | 1 => simp [blocks]
    | 2 =>
      intro p hp
      simp only [blocks, List.mem_singleton] at hp
      subst hp; exact ⟨by omega, by omega, by omega⟩
    | 3 =>
      intro p hp
      simp only [blocks, List.mem_singleton] at hp
      subst hp
      refine ⟨by ring, by positivity, by positivity⟩
    | 4 =>
      intro p hp
      simp only [blocks, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> exact ⟨by omega, by omega, by omega⟩
    | k' + 5 =>
      intro p hp
      simp only [blocks, List.mem_cons] at hp
      rcases hp with rfl | hp'
      · refine ⟨by ring, by positivity, by positivity⟩
      · exact ih (k' + 2) (by omega) (B + 3) p hp'

lemma blocks_length_le (B k : ℕ) : (blocks B k).length ≤ k := by
  induction k using Nat.strong_induction_on generalizing B with
  | h k ih =>
    match k with
    | 0 | 1 => simp [blocks]
    | 2 | 3 => simp [blocks]; try omega
    | 4 => simp [blocks]
    | k' + 5 =>
      simp only [blocks, List.length_cons]
      have := ih (k' + 2) (by omega) (B + 3)
      omega

/-- Weight `w(k)` = number of `log B` units in `∑_{(Q, L) ∈ blocks B k} log Q`. -/
def blockWeight : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | 2 => 1
  | 3 => 2
  | 4 => 2
  | k + 3 => 2 + blockWeight k

lemma blocks_log_sum_ge (B k : ℕ) (hB : 1 ≤ B) :
    (blockWeight k : ℝ) * Real.log (B + 1) ≤ (blocks B k).foldl (fun acc p => acc + Real.log p.1) 0 := by
  have hfold_add (l : List (ℕ × ℕ)) (init : ℝ) :
      l.foldl (fun acc p => acc + Real.log p.1) init =
        init + l.foldl (fun acc p => acc + Real.log p.1) 0 := by
    induction l generalizing init with
    | nil => simp
    | cons x xs ih =>
      simp only [List.foldl_cons, zero_add]
      rw [ih (init + Real.log x.1), ih (Real.log x.1)]
      ring
  induction k using Nat.strong_induction_on generalizing B with
  | h k ih =>
    match k with
    | 0 | 1 => simp [blocks, blockWeight]
    | 2 =>
      simp only [blocks, blockWeight, List.foldl_cons, List.foldl_nil, zero_add, Nat.cast_one, one_mul]
      push_cast; rfl
    | 3 =>
      simp only [blocks, blockWeight, List.foldl_cons, List.foldl_nil, zero_add, Nat.cast_ofNat]
      have hB1 : (0 : ℝ) < B + 1 := by positivity
      have hB3 : (0 : ℝ) < B + 3 := by positivity
      have hle : Real.log (B + 1) ≤ Real.log (B + 3) := Real.log_le_log hB1 (by linarith)
      have hmul : Real.log (((B + 1) * (B + 3) : ℕ) : ℝ) = Real.log (B + 1) + Real.log (B + 3) := by
        push_cast; exact Real.log_mul hB1.ne' hB3.ne'
      rw [hmul]; linarith
    | 4 =>
      simp only [blocks, blockWeight, List.foldl_cons, List.foldl_nil, zero_add, Nat.cast_ofNat]
      have hB1 : (0 : ℝ) < B + 1 := by positivity
      have hle : Real.log (B + 1) ≤ Real.log (B + 3) := Real.log_le_log hB1 (by linarith)
      push_cast; linarith
    | k' + 5 =>
      simp only [blocks, blockWeight, List.foldl_cons, zero_add]
      rw [hfold_add]
      have ih' := ih (k' + 2) (by omega) (B + 3) (by omega)
      have hB1 : (0 : ℝ) < B + 1 := by positivity
      have hB3 : (0 : ℝ) < B + 3 := by positivity
      have hB4 : (0 : ℝ) < B + 4 := by positivity
      have hle1 : Real.log (B + 1) ≤ Real.log (B + 3) := Real.log_le_log hB1 (by linarith)
      have hle4 : Real.log (B + 1) ≤ Real.log ((B + 3 : ℕ) + 1) := by
        apply Real.log_le_log hB1; push_cast; linarith
      have hmul : Real.log (((B + 1) * (B + 3) : ℕ) : ℝ) = Real.log (B + 1) + Real.log (B + 3) := by
        push_cast; exact Real.log_mul hB1.ne' hB3.ne'
      have hmul_w : (blockWeight (k' + 2) : ℝ) * Real.log (B + 1) ≤
          (blockWeight (k' + 2) : ℝ) * Real.log ((B + 3 : ℕ) + 1) := by
        gcongr
      rw [hmul]
      push_cast
      linarith

noncomputable def blockPrimeSum (B k : ℕ) : ℝ :=
  (blocks B k).foldl (fun acc p =>
    acc + ∑ q ∈ ((p.1 * p.2).primeFactors : Finset ℕ), lowDeficit ((p.1 * p.2).factorization q) * Real.log (q : ℝ)) 0

private lemma foldl_add_const {α : Type*} (l : List α) (f : α → ℝ) (init : ℝ) :
    l.foldl (fun acc x => acc + f x) init = init + l.foldl (fun acc x => acc + f x) 0 := by
  induction l generalizing init with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, zero_add]
    rw [ih (init + f x), ih (f x)]
    ring

private lemma blocks_dvd_prod_sq (B k : ℕ) :
    ∀ q ∈ blocks B k, q.1 * q.2 ∣ (∏ i ∈ Finset.range k, (B + 1 + i)) ^ 2 := by
  induction k using Nat.strong_induction_on generalizing B with
  | h k ih =>
    match k with
    | 0 | 1 => simp [blocks]
    | 2 =>
      intro q hq
      simp only [blocks, List.mem_singleton] at hq
      subst hq
      simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul]
      exact dvd_pow_self _ (by norm_num)
    | 3 =>
      intro q hq
      simp only [blocks, List.mem_singleton] at hq
      subst hq
      simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul]
      refine ⟨(B + 1) * (B + 3), ?_⟩
      ring
    | 4 =>
      intro q hq
      simp only [blocks, List.mem_cons, List.not_mem_nil, or_false] at hq
      simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul]
      rcases hq with rfl | rfl
      · refine dvd_trans ⟨(B + 3) * (B + 4), by ring⟩ (dvd_pow_self _ (by norm_num))
      · refine dvd_trans ⟨(B + 1) * (B + 2), by ring⟩ (dvd_pow_self _ (by norm_num))
    | k' + 5 =>
      intro q hq
      have hsplit : ∏ i ∈ Finset.range (k' + 5), (B + 1 + i) =
          (∏ i ∈ Finset.range 3, (B + 1 + i)) * (∏ i ∈ Finset.range (k' + 2), (B + 3 + 1 + i)) := by
        rw [show k' + 5 = 3 + (k' + 2) by omega, Finset.prod_range_add]
        congr 1
        refine Finset.prod_congr rfl fun i _ => by omega
      rw [hsplit, mul_pow]
      simp only [blocks, List.mem_cons] at hq
      rcases hq with rfl | hq'
      · refine dvd_mul_of_dvd_left ?_ _
        simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul]
        exact ⟨(B + 1) * (B + 3), by ring⟩
      · exact dvd_mul_of_dvd_right (ih (k' + 2) (by omega) (B + 3) q hq') _

private lemma prod_consec_prime_unique {B k p i j : ℕ} (hp : Nat.Prime p) (hpk : k < p)
    (hi : i < k) (hj : j < k) (hpi : p ∣ B + 1 + i) (hpj : p ∣ B + 1 + j) : i = j := by
  by_contra hne
  wlog hij : i < j with H
  · exact H hp hpk hj hi hpj hpi (Ne.symm hne) (by omega)
  have hdvd : p ∣ (j - i) := by
    have h1 : (B + 1 + j) - (B + 1 + i) = j - i := by omega
    rw [← h1]
    exact Nat.dvd_sub hpj hpi
  have hle := Nat.le_of_dvd (by omega) hdvd
  omega

private lemma blocks_prime_sum_le (B k p : ℕ) (hp : Nat.Prime p) (hpk : k < p) :
    (blocks B k).foldl (fun acc q => acc + lowDeficit ((q.1 * q.2).factorization p)) 0 ≤
      lowDeficit ((∏ i ∈ Finset.range k, (B + 1 + i)).factorization p) := by
  have hmem_dvd : ∀ q ∈ blocks B k, q.1 * q.2 ∣ ∏ i ∈ Finset.range k, (B + 1 + i) ^ 2 := by
    intro q hq
    rw [Finset.prod_pow]
    exact blocks_dvd_prod_sq B k q hq
  -- At most one block in `blocks B k` is divisible by `p`, and if one is, its valuation ≥ prod's valuation
  have haux : ∀ (B₀ k₀ : ℕ), k₀ ≤ k →
      (blocks B₀ k₀).foldl (fun acc q => acc + lowDeficit ((q.1 * q.2).factorization p)) 0 ≤
        lowDeficit ((∏ i ∈ Finset.range k₀, (B₀ + 1 + i)).factorization p) := by
    intro B₀ k₀ hk₀
    induction k₀ using Nat.strong_induction_on generalizing B₀ with
    | h k₀ ih =>
      match k₀ with
      | 0 | 1 => simp [blocks, lowDeficit_nonneg]
      | 2 =>
        simp only [blocks, List.foldl_cons, List.foldl_nil, zero_add,
          Finset.prod_range_succ, Finset.prod_range_zero, one_mul]
        exact le_rfl
      | 3 =>
        simp only [blocks, List.foldl_cons, List.foldl_nil, zero_add,
          Finset.prod_range_succ, Finset.prod_range_zero, one_mul]
        by_cases hp13 : p ∣ (B₀ + 1) * (B₀ + 3) * (B₀ + 2) ^ 2
        · have hpos1 : (0 : ℕ) < ((B₀ + 1) * (B₀ + 2) * (B₀ + 3)).factorization p := by
            apply Nat.Prime.factorization_pos_of_dvd hp (by positivity)
            rcases hp.dvd_mul.mp hp13 with h12 | h2sq
            · rcases hp.dvd_mul.mp h12 with h1 | h3
              · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h1 _) _
              · exact dvd_mul_of_dvd_right h3 _
            · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hp.dvd_of_dvd_pow h2sq) _) _
          have hle_val : ((B₀ + 1) * (B₀ + 2) * (B₀ + 3)).factorization p ≤
              ((B₀ + 1) * (B₀ + 3) * (B₀ + 2) ^ 2).factorization p := by
            rw [Nat.factorization_mul (by positivity) (by positivity),
              Nat.factorization_mul (by positivity) (by positivity),
              Nat.factorization_mul (by positivity) (by positivity),
              Nat.factorization_mul (by positivity) (by positivity),
              Nat.factorization_pow]
            simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            omega
          exact lowDeficit_antitone hpos1 hle_val
        · have hz1 : ((B₀ + 1) * (B₀ + 3) * (B₀ + 2) ^ 2).factorization p = 0 :=
            Nat.factorization_eq_zero_of_not_dvd hp13
          rw [hz1]
          exact lowDeficit_nonneg _
      | 4 =>
        have h4p : 4 < p := lt_of_le_of_lt hk₀ hpk
        simp only [blocks, List.foldl_cons, List.foldl_nil, zero_add,
          Finset.prod_range_succ, Finset.prod_range_zero, one_mul]
        by_cases hp12 : p ∣ (B₀ + 1) * (B₀ + 2)
        · have hp34 : ¬ p ∣ (B₀ + 3) * (B₀ + 4) := by
            intro hp34
            rcases hp.dvd_mul.mp hp12 with h1 | h2 <;> rcases hp.dvd_mul.mp hp34 with h3 | h4
            · exact absurd (prod_consec_prime_unique hp h4p (by omega : 0 < 4) (by omega : 2 < 4) h1 h3) (by omega)
            · exact absurd (prod_consec_prime_unique hp h4p (by omega : 0 < 4) (by omega : 3 < 4) h1 h4) (by omega)
            · exact absurd (prod_consec_prime_unique hp h4p (by omega : 1 < 4) (by omega : 2 < 4) h2 h3) (by omega)
            · exact absurd (prod_consec_prime_unique hp h4p (by omega : 1 < 4) (by omega : 3 < 4) h2 h4) (by omega)
          rw [Nat.factorization_eq_zero_of_not_dvd hp34]
          simp only [lowDeficit, add_zero]
          have h34z : ((B₀ + 3) * (B₀ + 4)).factorization p = 0 :=
            Nat.factorization_eq_zero_of_not_dvd hp34
          have h_eq : ((B₀ + 1) * (B₀ + 2) * (B₀ + 3) * (B₀ + 4)).factorization p =
              ((B₀ + 1) * (B₀ + 2)).factorization p := by
            rw [mul_assoc ((B₀ + 1) * (B₀ + 2)) (B₀ + 3) (B₀ + 4),
              Nat.factorization_mul (by positivity) (by positivity)]
            simp only [Finsupp.coe_add, Pi.add_apply, h34z, add_zero]
          rw [h_eq]
        · rw [Nat.factorization_eq_zero_of_not_dvd hp12]
          simp only [lowDeficit, zero_add]
          by_cases hp34 : p ∣ (B₀ + 3) * (B₀ + 4)
          · have h12z : ((B₀ + 1) * (B₀ + 2)).factorization p = 0 :=
              Nat.factorization_eq_zero_of_not_dvd hp12
            have h_eq : ((B₀ + 1) * (B₀ + 2) * (B₀ + 3) * (B₀ + 4)).factorization p =
                ((B₀ + 3) * (B₀ + 4)).factorization p := by
              rw [mul_assoc ((B₀ + 1) * (B₀ + 2)) (B₀ + 3) (B₀ + 4),
                Nat.factorization_mul (by positivity) (by positivity)]
              simp only [Finsupp.coe_add, Pi.add_apply, h12z, zero_add]
            rw [h_eq]
          · rw [Nat.factorization_eq_zero_of_not_dvd hp34]
            exact lowDeficit_nonneg _
      | k' + 5 =>
        have hk₀p : k' + 5 < p := lt_of_le_of_lt hk₀ hpk
        simp only [blocks, List.foldl_cons, zero_add]
        rw [foldl_add_const]
        have hsplit : ∏ i ∈ Finset.range (k' + 5), (B₀ + 1 + i) =
            (∏ i ∈ Finset.range 3, (B₀ + 1 + i)) * (∏ i ∈ Finset.range (k' + 2), (B₀ + 3 + 1 + i)) := by
          rw [show k' + 5 = 3 + (k' + 2) by omega, Finset.prod_range_add]
          congr 1; refine Finset.prod_congr rfl fun i _ => by omega
        rw [hsplit]
        by_cases hhead : p ∣ (B₀ + 1) * (B₀ + 3) * (B₀ + 2) ^ 2
        · have htail_ndvd : ∀ i ∈ Finset.range (k' + 2), ¬ p ∣ (B₀ + 3 + 1 + i) := by
            intro i hi hpi
            have hi' : i < k' + 2 := Finset.mem_range.mp hi
            have hpi' : p ∣ B₀ + 1 + (i + 3) := by convert hpi using 1; omega
            rcases hp.dvd_mul.mp hhead with h13 | h2sq
            · rcases hp.dvd_mul.mp h13 with h1 | h3
              · exact absurd (prod_consec_prime_unique hp hk₀p (by omega : 0 < k' + 5) (by omega : i + 3 < k' + 5) h1 hpi') (by omega)
              · exact absurd (prod_consec_prime_unique hp hk₀p (by omega : 2 < k' + 5) (by omega : i + 3 < k' + 5) h3 hpi') (by omega)
            · exact absurd (prod_consec_prime_unique hp hk₀p (by omega : 1 < k' + 5) (by omega : i + 3 < k' + 5) (hp.dvd_of_dvd_pow h2sq) hpi') (by omega)
          have htail_zero : ∀ q ∈ blocks (B₀ + 3) (k' + 2), (q.1 * q.2).factorization p = 0 := by
            intro q hq
            have hdvd := blocks_dvd_prod_sq (B₀ + 3) (k' + 2) q hq
            apply Nat.factorization_eq_zero_of_not_dvd
            intro hqp
            have hprod_dvd : p ∣ ∏ i ∈ Finset.range (k' + 2), (B₀ + 3 + 1 + i) :=
              hp.dvd_of_dvd_pow (dvd_trans hqp hdvd)
            obtain ⟨i, hi, hpi⟩ := (hp.prime.dvd_finsetProd_iff _).mp hprod_dvd
            exact htail_ndvd i hi hpi
          have hfold_zero : (blocks (B₀ + 3) (k' + 2)).foldl
              (fun acc q => acc + lowDeficit ((q.1 * q.2).factorization p)) 0 = 0 := by
            have : ∀ l : List (ℕ × ℕ), (∀ q ∈ l, (q.1 * q.2).factorization p = 0) →
                l.foldl (fun acc q => acc + lowDeficit ((q.1 * q.2).factorization p)) 0 = 0 := by
              intro l hl
              induction l with
              | nil => rfl
              | cons x xs ihl =>
                simp only [List.foldl_cons, zero_add]
                rw [foldl_add_const, hl x (by simp), ihl (fun q hq => hl q (by simp [hq]))]
                simp [lowDeficit]
            exact this _ htail_zero
          rw [hfold_zero, add_zero]
          have hprod_tail_ndvd : ¬ p ∣ ∏ i ∈ Finset.range (k' + 2), (B₀ + 3 + 1 + i) := by
            intro h
            obtain ⟨i, hi, hpi⟩ := (hp.prime.dvd_finsetProd_iff _).mp h
            exact htail_ndvd i hi hpi
          rw [Nat.factorization_mul (Finset.prod_ne_zero_iff.mpr fun i _ => by omega)
            (Finset.prod_ne_zero_iff.mpr fun i _ => by omega)]
          simp only [Finsupp.coe_add, Pi.add_apply,
            Nat.factorization_eq_zero_of_not_dvd hprod_tail_ndvd, add_zero]
          simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul]
          have hpos1 : 1 ≤ ((B₀ + 1) * (B₀ + 2) * (B₀ + 3)).factorization p := by
            apply Nat.Prime.factorization_pos_of_dvd hp (by positivity)
            rcases hp.dvd_mul.mp hhead with h13 | h2sq
            · rcases hp.dvd_mul.mp h13 with h1 | h3
              · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h1 _) _
              · exact dvd_mul_of_dvd_right h3 _
            · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hp.dvd_of_dvd_pow h2sq) _) _
          have hle_val : ((B₀ + 1) * (B₀ + 2) * (B₀ + 3)).factorization p ≤
              ((B₀ + 1) * (B₀ + 3) * (B₀ + 2) ^ 2).factorization p := by
            rw [Nat.factorization_mul (by positivity) (by positivity),
              Nat.factorization_mul (by positivity) (by positivity),
              Nat.factorization_mul (by positivity) (by positivity),
              Nat.factorization_mul (by positivity) (by positivity),
              Nat.factorization_pow]
            simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            omega
          exact lowDeficit_antitone hpos1 hle_val
        · rw [Nat.factorization_eq_zero_of_not_dvd hhead]
          simp only [lowDeficit, zero_add]
          have hhead_prod_ndvd : ¬ p ∣ ∏ i ∈ Finset.range 3, (B₀ + 1 + i) := by
            intro h
            simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul] at h
            apply hhead
            rcases hp.dvd_mul.mp h with h12 | h3
            · rcases hp.dvd_mul.mp h12 with h1 | h2
              · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h1 _) _
              · exact dvd_mul_of_dvd_right (dvd_pow h2 (by norm_num)) _
            · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h3 _) _
          rw [Nat.factorization_mul (Finset.prod_ne_zero_iff.mpr fun i _ => by omega)
            (Finset.prod_ne_zero_iff.mpr fun i _ => by omega)]
          simp only [Finsupp.coe_add, Pi.add_apply,
            Nat.factorization_eq_zero_of_not_dvd hhead_prod_ndvd, zero_add]
          exact ih (k' + 2) (by omega) (B₀ + 3) (by omega)
  exact haux B k le_rfl

lemma sum_lowDeficit_blocks_le {A B k : ℕ} (hk : 2 ≤ k) (_hA : 1 ≤ A)
    (hEq : A.factorial = ∏ i ∈ Finset.range k, (B + 1 + i)) :
    blockPrimeSum B k ≤
      (∑ q ∈ A.factorial.primeFactors, lowDeficit (A.factorial.factorization q) * Real.log q) +
        0.80 * (k : ℝ) * (Real.log 4 * k) := by
  let P := A.factorial.primeFactors
  have hsub_pf : ∀ q ∈ blocks B k, (q.1 * q.2).primeFactors ⊆ P := by
    intro q hq p hp
    have hdvd := blocks_dvd_prod_sq B k q hq
    rw [← hEq] at hdvd
    have hp_prime := Nat.prime_of_mem_primeFactors hp
    have hp_dvd : p ∣ A.factorial ^ 2 := (Nat.dvd_of_mem_primeFactors hp).trans hdvd
    exact Nat.mem_primeFactors.mpr ⟨hp_prime, hp_prime.dvd_of_dvd_pow hp_dvd, (Nat.factorial_pos A).ne'⟩
  have hterm : ∀ q ∈ blocks B k,
      ∑ p ∈ (q.1 * q.2).primeFactors, lowDeficit ((q.1 * q.2).factorization p) * Real.log p ≤
      ∑ p ∈ P, lowDeficit ((q.1 * q.2).factorization p) * Real.log p := by
    intro q hq
    refine Finset.sum_le_sum_of_subset_of_nonneg (hsub_pf q hq) ?_
    intro p _ _
    exact mul_nonneg (lowDeficit_nonneg _) (Real.log_nonneg (by norm_cast; exact (Nat.prime_of_mem_primeFactors ‹_›).one_lt.le))
  have hfold_le : ∀ (l : List (ℕ × ℕ)), (∀ q ∈ l, q ∈ blocks B k) →
      l.foldl (fun acc q => acc + ∑ p ∈ ((q.1 * q.2).primeFactors : Finset ℕ), lowDeficit ((q.1 * q.2).factorization p) * Real.log (p : ℝ)) 0 ≤
      ∑ p ∈ P, l.foldl (fun acc q => acc + lowDeficit ((q.1 * q.2).factorization p)) 0 * Real.log (p : ℝ) := by
    intro l hl
    induction l with
    | nil => simp
    | cons x xs ih =>
      simp only [List.foldl_cons, zero_add]
      rw [foldl_add_const]
      have hx := hterm x (hl x (by simp))
      have hxs := ih (fun q hq => hl q (by simp [hq]))
      have hswap : ∑ p ∈ P, lowDeficit ((x.1 * x.2).factorization p) * Real.log (p : ℝ) +
          ∑ p ∈ P, xs.foldl (fun acc q => acc + lowDeficit ((q.1 * q.2).factorization p)) 0 * Real.log (p : ℝ) =
          ∑ p ∈ P, xs.foldl (fun acc q => acc + lowDeficit ((q.1 * q.2).factorization p))
            (lowDeficit ((x.1 * x.2).factorization p)) * Real.log (p : ℝ) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [foldl_add_const (init := lowDeficit ((x.1 * x.2).factorization p))]; ring
      linarith
  have h1 := hfold_le (blocks B k) (fun _ h => h)
  change blockPrimeSum B k ≤ _ at h1
  refine h1.trans ?_
  rw [← Finset.sum_filter_add_sum_filter_not P (fun p => p ≤ k)]
  have hhi : ∑ p ∈ P.filter (fun p => ¬ p ≤ k),
      (blocks B k).foldl (fun acc q => acc + lowDeficit ((q.1 * q.2).factorization p)) 0 * Real.log p ≤
      ∑ p ∈ P, lowDeficit (A.factorial.factorization p) * Real.log p := by
    refine le_trans (Finset.sum_le_sum fun p hp => ?_) (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset _ _) fun p hp _ =>
        mul_nonneg (lowDeficit_nonneg _) (Real.log_nonneg (by norm_cast; exact (Nat.prime_of_mem_primeFactors hp).one_lt.le)))
    have hp_mem : p ∈ P := (Finset.mem_filter.mp hp).1
    have hp_gt : k < p := Nat.lt_of_not_le (Finset.mem_filter.mp hp).2
    have hp_pr := Nat.prime_of_mem_primeFactors hp_mem
    have hlog_nn : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hp_pr.one_lt.le)
    rw [hEq]
    exact mul_le_mul_of_nonneg_right (blocks_prime_sum_le B k p hp_pr hp_gt) hlog_nn
  have hlo : ∑ p ∈ P.filter (fun p => p ≤ k),
      (blocks B k).foldl (fun acc q => acc + lowDeficit ((q.1 * q.2).factorization p)) 0 * Real.log p ≤
      0.80 * (k : ℝ) * (Real.log 4 * k) := by
    have hfold_bound : ∀ (l : List (ℕ × ℕ)) (p : ℕ),
        l.foldl (fun acc q => acc + lowDeficit ((q.1 * q.2).factorization p)) 0 ≤ 0.80 * l.length := by
      intro l p
      induction l with
      | nil => simp
      | cons x xs ih =>
        simp only [List.foldl_cons, zero_add, List.length_cons, Nat.cast_add, Nat.cast_one]
        rw [foldl_add_const]
        linarith [lowDeficit_le ((x.1 * x.2).factorization p)]
    calc ∑ p ∈ P.filter (fun p => p ≤ k),
          (blocks B k).foldl (fun acc q => acc + lowDeficit ((q.1 * q.2).factorization p)) 0 * Real.log p
        ≤ ∑ p ∈ P.filter (fun p => p ≤ k), (0.80 * (k : ℝ)) * Real.log p := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hp_pr := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
          have hlog_nn : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hp_pr.one_lt.le)
          have hlen : ((blocks B k).length : ℝ) ≤ k := by exact_mod_cast blocks_length_le B k
          exact mul_le_mul_of_nonneg_right ((hfold_bound (blocks B k) p).trans (by gcongr)) hlog_nn
      _ = 0.80 * (k : ℝ) * ∑ p ∈ P.filter (fun p => p ≤ k), Real.log p := by
          rw [← Finset.mul_sum]
      _ ≤ 0.80 * (k : ℝ) * Chebyshev.theta k := by
          gcongr
          rw [Chebyshev.theta_eq_sum_primesLE_log]
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun p hp _ =>
            Real.log_nonneg (by
              exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_lt.le)
          intro p hp
          simp only [Finset.mem_filter] at hp
          exact Nat.mem_primesLE.mpr ⟨hp.2, Nat.prime_of_mem_primeFactors hp.1⟩
      _ ≤ 0.80 * (k : ℝ) * (Real.log 4 * k) := by
          gcongr
          exact Chebyshev.theta_le_log4_mul_x (by positivity)
  linarith

private lemma factorial_factorization_of_lt_sq {p : ℕ} (hp : Nat.Prime p) :
    ∀ n : ℕ, n < p ^ 2 → n.factorial.factorization p = n / p
  | 0, _ => by simp
  | n + 1, hn => by
    rw [Nat.factorial_succ, Nat.factorization_mul (by positivity) (Nat.factorial_ne_zero n),
      Finsupp.coe_add, Pi.add_apply, factorial_factorization_of_lt_sq hp n (by omega)]
    by_cases hdvd : p ∣ n + 1
    · have hndvd2 : ¬ p ^ 2 ∣ n + 1 := fun h => by
        have := Nat.le_of_dvd (by positivity) h; omega
      have hval1 : (n + 1).factorization p = 1 := by
        have hpos : 0 < (n + 1).factorization p := hp.factorization_pos_of_dvd (by positivity) hdvd
        have hlt2 : (n + 1).factorization p < 2 := by
          by_contra hge
          push Not at hge
          exact hndvd2 ((hp.pow_dvd_iff_le_factorization (by positivity)).mpr hge)
        omega
      rw [hval1]
      obtain ⟨q, hq⟩ := hdvd
      have hdiv : (n + 1) / p = n / p + 1 := by
        rw [hq]
        have hq0 : 0 < q := by
          rcases Nat.eq_zero_or_pos q with rfl | hqpos
          · simp at hq
          · exact hqpos
        have hn_eq : n = p * (q - 1) + (p - 1) := by
          have := hp.pos; zify [hq0, this] at hq ⊢; linarith
        have hdiv_lhs : (p * q) / p = q := Nat.mul_div_cancel_left q hp.pos
        have hlt_p : p - 1 < p := Nat.sub_lt hp.pos Nat.zero_lt_one
        have hdiv_rhs : n / p = q - 1 := by
          rw [hn_eq, Nat.mul_add_div hp.pos, Nat.div_eq_of_lt hlt_p, add_zero]
        rw [hdiv_lhs, hdiv_rhs]
        exact (Nat.sub_add_cancel hq0).symm
      omega
    · have hval0 : (n + 1).factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hdvd
      rw [hval0, zero_add]
      symm
      exact Nat.succ_div_of_not_dvd hdvd

private lemma theta_sub_theta_eq {a b : ℕ} (hab : b ≤ a) :
    Chebyshev.theta a - Chebyshev.theta b =
      ∑ p ∈ a.primesLE.filter (fun p => b < p), Real.log p := by
  have hsplit : a.primesLE = a.primesLE.filter (fun p => p ≤ b) ∪ a.primesLE.filter (fun p => b < p) := by
    ext p
    simp only [Finset.mem_union, Finset.mem_filter, Nat.mem_primesLE]
    exact ⟨fun h => if hpb : p ≤ b then Or.inl ⟨h, hpb⟩ else Or.inr ⟨h, by omega⟩,
      fun h => h.elim And.left And.left⟩
  have hdisj : Disjoint (a.primesLE.filter (fun p => p ≤ b)) (a.primesLE.filter (fun p => b < p)) := by
    rw [Finset.disjoint_left]; intro p h1 h2
    simp only [Finset.mem_filter] at h1 h2; omega
  have heq_b : a.primesLE.filter (fun p => p ≤ b) = b.primesLE := by
    ext p
    simp only [Finset.mem_filter, Nat.mem_primesLE]
    exact ⟨fun ⟨⟨_, hp⟩, hpb⟩ => ⟨hpb, hp⟩, fun ⟨hpb, hp⟩ => ⟨⟨hpb.trans hab, hp⟩, hpb⟩⟩
  rw [Chebyshev.theta_eq_sum_primesLE_log, Chebyshev.theta_eq_sum_primesLE_log]
  nth_rw 1 [hsplit]
  rw [Finset.sum_union hdisj, heq_b]
  ring

private lemma sqrt_mul_log_mono {x y : ℝ} (hx : 1 ≤ x) (hxy : x ≤ y) :
    Real.sqrt x * Real.log x ≤ Real.sqrt y * Real.log y :=
  mul_le_mul (Real.sqrt_le_sqrt hxy) (Real.log_le_log (by linarith) hxy)
    (Real.log_nonneg hx) (Real.sqrt_nonneg y)

private lemma theta_ge_div {A m : ℕ} (hAm : 22 ≤ A) (hm1 : 2 ≤ m) (hm2 : m ≤ 11) :
    0.9212 * ((A : ℝ) / m) - 2 * Real.sqrt ((A : ℝ) / m) * Real.log ((A : ℝ) / m) -
      5 * Real.log ((A : ℝ) / m) - 12.9212 ≤ Chebyshev.theta (A / m : ℕ) := by
  have hdiv_ge : 2 ≤ A / m := (Nat.le_div_iff_mul_le (by omega)).mpr (by nlinarith)
  have hx2 : (2 : ℝ) ≤ ((A / m : ℕ) : ℝ) := by exact_mod_cast hdiv_ge
  have h1 := ChebyshevBound.theta_ge_chebyshev ((A / m : ℕ) : ℝ) hx2
  have hle_real : ((A / m : ℕ) : ℝ) ≤ (A : ℝ) / m := by
    rw [le_div_iff₀ (by positivity)]
    exact_mod_cast Nat.div_mul_le_self A m
  have hge_real : (A : ℝ) / m - 1 ≤ ((A / m : ℕ) : ℝ) := by
    have hlt : A < (A / m + 1) * m := by linarith [@Nat.lt_div_mul_add A m (by omega : 0 < m)]
    have hlt' : (A : ℝ) < ((A / m : ℕ) + 1 : ℝ) * m := by exact_mod_cast hlt
    rw [sub_le_iff_le_add, div_le_iff₀ (by positivity)]
    linarith
  have hsq : Real.sqrt ((A / m : ℕ) : ℝ) * Real.log ((A / m : ℕ) : ℝ) ≤
      Real.sqrt ((A : ℝ) / m) * Real.log ((A : ℝ) / m) :=
    sqrt_mul_log_mono (by linarith) hle_real
  have hlog : Real.log ((A / m : ℕ) : ℝ) ≤ Real.log ((A : ℝ) / m) :=
    Real.log_le_log (by linarith) hle_real
  linarith

lemma sum_lowDeficit_factorial_le {A : ℕ} (hA : 121 ≤ A) :
    (∑ p ∈ A.factorial.primeFactors, lowDeficit (A.factorial.factorization p) * Real.log p) ≤
      0.67174 * (A : ℝ) + 0.84 * Real.sqrt A * Real.log A + 0.89 * Real.sqrt A +
        6 * (Real.log A) ^ 2 + 4 * Real.log A + 67 := by
  let P := A.factorial.primeFactors
  have hP_le : ∀ p ∈ P, p ≤ A := fun p hp =>
    (Nat.Prime.dvd_factorial (Nat.prime_of_mem_primeFactors hp)).mp (Nat.dvd_of_mem_primeFactors hp)
  rw [← Finset.sum_filter_add_sum_filter_not P (fun p => p ≤ Nat.sqrt A)]
  have hsqrt_part : ∑ p ∈ P.filter (fun p => p ≤ Nat.sqrt A),
      lowDeficit (A.factorial.factorization p) * Real.log p ≤
      0.80 * (1.1056 * Real.sqrt A + 6 * (Real.log A) ^ 2 / 4 + 35) := by
    have h1 : ∑ p ∈ P.filter (fun p => p ≤ Nat.sqrt A),
        lowDeficit (A.factorial.factorization p) * Real.log p ≤
        ∑ p ∈ P.filter (fun p => p ≤ Nat.sqrt A), 0.80 * Real.log p := by
      refine Finset.sum_le_sum fun p hp => ?_
      have hp_pr := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
      have hlog_nn : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hp_pr.one_lt.le)
      exact mul_le_mul_of_nonneg_right (lowDeficit_le _) hlog_nn
    rw [← Finset.mul_sum] at h1
    have h2 : ∑ p ∈ P.filter (fun p => p ≤ Nat.sqrt A), Real.log p ≤ Chebyshev.theta (Nat.sqrt A) := by
      rw [Chebyshev.theta_eq_sum_primesLE_log]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun p hp _ =>
        Real.log_nonneg (by exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_lt.le)
      intro p hp
      simp only [Finset.mem_filter, Nat.mem_primesLE] at hp ⊢
      exact ⟨hp.2, Nat.prime_of_mem_primeFactors hp.1⟩
    have hsqrt_ge : 11 ≤ Nat.sqrt A := (Nat.le_sqrt).mpr (by omega)
    have h3 := ChebyshevBound.theta_le_chebyshev (Nat.sqrt A : ℝ) (by exact_mod_cast (by omega : 2 ≤ Nat.sqrt A))
    have hsqrt_le : (Nat.sqrt A : ℝ) ≤ Real.sqrt A := by
      rw [Real.le_sqrt' (by positivity)]
      exact_mod_cast (by rw [sq]; exact Nat.sqrt_le A : (Nat.sqrt A) ^ 2 ≤ A)
    have hlog_sqrt : Real.log (Nat.sqrt A : ℝ) ≤ Real.log A / 2 := by
      rw [← Real.log_sqrt (by positivity)]
      exact Real.log_le_log (by exact_mod_cast (by omega : 0 < Nat.sqrt A)) hsqrt_le
    have hlog_sq : (Real.log (Nat.sqrt A : ℝ)) ^ 2 ≤ (Real.log A) ^ 2 / 4 := by
      have hnn : 0 ≤ Real.log (Nat.sqrt A : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ Nat.sqrt A))
      nlinarith
    have h4 : Chebyshev.theta (Nat.sqrt A) ≤ 1.1056 * Real.sqrt A + 6 * (Real.log A) ^ 2 / 4 + 35 := by
      have hfl : Nat.floor (Nat.sqrt A : ℝ) = Nat.sqrt A := Nat.floor_natCast (Nat.sqrt A)
      have h3' : Chebyshev.theta (Nat.sqrt A) ≤ 1.1056 * (Nat.sqrt A : ℝ) + 6 * (Real.log (Nat.sqrt A : ℝ)) ^ 2 + 35 := by
        simpa [Chebyshev.theta, hfl] using h3
      linarith
    linarith
  have hgt_part : ∑ p ∈ P.filter (fun p => ¬ p ≤ Nat.sqrt A),
      lowDeficit (A.factorial.factorization p) * Real.log p ≤
      ∑ m ∈ Finset.Icc 1 10, lowDeficit m * (Chebyshev.theta (A / m : ℕ) - Chebyshev.theta (A / (m + 1) : ℕ)) := by
    have hgt_eq : ∑ p ∈ P.filter (fun p => ¬ p ≤ Nat.sqrt A),
        lowDeficit (A.factorial.factorization p) * Real.log p =
        ∑ p ∈ (P.filter (fun p => ¬ p ≤ Nat.sqrt A)).filter (fun p => A / p ∈ Finset.Icc 1 10),
          lowDeficit (A / p) * Real.log p := by
      rw [← Finset.sum_filter_add_sum_filter_not (P.filter (fun p => ¬ p ≤ Nat.sqrt A)) (fun p => A / p ∈ Finset.Icc 1 10)]
      have hzero : ∑ p ∈ (P.filter (fun p => ¬ p ≤ Nat.sqrt A)).filter (fun p => ¬ A / p ∈ Finset.Icc 1 10),
          lowDeficit (A.factorial.factorization p) * Real.log p = 0 := by
        refine Finset.sum_eq_zero fun p hp => ?_
        simp only [Finset.mem_filter, Finset.mem_Icc, not_and, not_le] at hp
        have hp_lt_sq : A < p ^ 2 := by
          have : Nat.sqrt A < p := by omega
          exact (Nat.sqrt_lt').mp this
        have hp_pr := Nat.prime_of_mem_primeFactors hp.1.1
        have hp_le := hP_le p hp.1.1
        have hdiv1 : 1 ≤ A / p := Nat.div_pos hp_le hp_pr.pos
        have hdiv11 : 11 ≤ A / p := by omega
        rw [factorial_factorization_of_lt_sq hp_pr A hp_lt_sq]
        rcases hdiv_eq : A / p with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | n <;>
          first | omega | simp [lowDeficit]
      rw [hzero, add_zero]
      refine Finset.sum_congr rfl fun p hp => ?_
      simp only [Finset.mem_filter] at hp
      have hp_lt_sq : A < p ^ 2 := (Nat.sqrt_lt').mp (by omega : Nat.sqrt A < p)
      rw [factorial_factorization_of_lt_sq (Nat.prime_of_mem_primeFactors hp.1.1) A hp_lt_sq]
    rw [hgt_eq, ← Finset.sum_fiberwise_of_maps_to (g := fun p => A / p) (t := Finset.Icc 1 10)
      (fun p hp => (Finset.mem_filter.mp hp).2)]
    refine Finset.sum_le_sum fun m hm => ?_
    rw [Finset.mem_Icc] at hm
    have hcongr : ∑ x ∈ ((P.filter (fun p => ¬ p ≤ Nat.sqrt A)).filter (fun p => A / p ∈ Finset.Icc 1 10)).filter
        (fun p => A / p = m), lowDeficit (A / x) * Real.log x =
        lowDeficit m * ∑ x ∈ ((P.filter (fun p => ¬ p ≤ Nat.sqrt A)).filter (fun p => A / p ∈ Finset.Icc 1 10)).filter
        (fun p => A / p = m), Real.log x := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [(Finset.mem_filter.mp hx).2]
    rw [hcongr]
    refine mul_le_mul_of_nonneg_left ?_ (lowDeficit_nonneg m)
    rw [theta_sub_theta_eq (Nat.div_le_div_left (by omega) (by omega))]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun p hp _ =>
      Real.log_nonneg (by exact_mod_cast (Nat.mem_primesLE.mp (Finset.mem_filter.mp hp).1).2.one_lt.le)
    intro p hp
    simp only [Finset.mem_filter, Nat.mem_primesLE] at hp ⊢
    have hp_pr := Nat.prime_of_mem_primeFactors hp.1.1.1
    have hdiv_eq : A / p = m := hp.2
    have hm_le : p ≤ A / m := (Nat.le_div_iff_mul_le (by omega)).mpr (by
      rw [mul_comm, ← hdiv_eq]; exact Nat.div_mul_le_self A p)
    have hm_gt : A / (m + 1) < p := by
      rw [Nat.div_lt_iff_lt_mul (by omega)]
      have hlt : A < (A / p + 1) * p := by linarith [@Nat.lt_div_mul_add A p hp_pr.pos]
      rw [hdiv_eq] at hlt
      linarith
    exact ⟨⟨hm_le, hp_pr⟩, hm_gt⟩
  have habel : ∑ m ∈ Finset.Icc 1 10,
      lowDeficit m * (Chebyshev.theta (A / m : ℕ) - Chebyshev.theta (A / (m + 1) : ℕ)) =
      0.80 * Chebyshev.theta A
      - 0.20 * Chebyshev.theta (A / 2 : ℕ) - 0.14 * Chebyshev.theta (A / 3 : ℕ)
      - 0.15 * Chebyshev.theta (A / 4 : ℕ) - 0.09 * Chebyshev.theta (A / 5 : ℕ)
      - 0.06 * Chebyshev.theta (A / 6 : ℕ) - 0.04 * Chebyshev.theta (A / 7 : ℕ)
      - 0.04 * Chebyshev.theta (A / 8 : ℕ) - 0.03 * Chebyshev.theta (A / 9 : ℕ)
      - 0.02 * Chebyshev.theta (A / 10 : ℕ) - 0.03 * Chebyshev.theta (A / 11 : ℕ) := by
    have hIcc : Finset.Icc 1 10 = {1, 2, 3, 4, 5, 6, 7, 8, 9, 10} := by decide
    rw [hIcc]
    simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton,
      OfNat.one_ne_ofNat, Nat.reduceEqDiff, false_or, or_self, not_false_eq_true,
      lowDeficit, Nat.div_one]
    ring
  have hθA := ChebyshevBound.theta_le_chebyshev A (by exact_mod_cast (by omega : 2 ≤ A))
  have hθA' : Chebyshev.theta A ≤ 1.1056 * A + 6 * (Real.log A) ^ 2 + 35 := by
    have : (Nat.floor (A : ℝ) : ℕ) = A := Nat.floor_natCast A
    simpa [Chebyshev.theta] using hθA
  have hθ2 := theta_ge_div (by omega : 22 ≤ A) (by norm_num : 2 ≤ 2) (by norm_num : 2 ≤ 11)
  have hθ3 := theta_ge_div (by omega : 22 ≤ A) (by norm_num : 2 ≤ 3) (by norm_num : 3 ≤ 11)
  have hθ4 := theta_ge_div (by omega : 22 ≤ A) (by norm_num : 2 ≤ 4) (by norm_num : 4 ≤ 11)
  have hθ5 := theta_ge_div (by omega : 22 ≤ A) (by norm_num : 2 ≤ 5) (by norm_num : 5 ≤ 11)
  have hθ6 := theta_ge_div (by omega : 22 ≤ A) (by norm_num : 2 ≤ 6) (by norm_num : 6 ≤ 11)
  have hθ7 := theta_ge_div (by omega : 22 ≤ A) (by norm_num : 2 ≤ 7) (by norm_num : 7 ≤ 11)
  have hθ8 := theta_ge_div (by omega : 22 ≤ A) (by norm_num : 2 ≤ 8) (by norm_num : 8 ≤ 11)
  have hθ9 := theta_ge_div (by omega : 22 ≤ A) (by norm_num : 2 ≤ 9) (by norm_num : 9 ≤ 11)
  have hθ10 := theta_ge_div (by omega : 22 ≤ A) (by norm_num : 2 ≤ 10) (by norm_num : 10 ≤ 11)
  have hθ11 := theta_ge_div (by omega : 22 ≤ A) (by norm_num : 2 ≤ 11) (by norm_num : 11 ≤ 11)
  have hA_pos : (0 : ℝ) < A := by positivity
  have hlog_ge : ∀ m : ℕ, 2 ≤ m → m ≤ 11 →
      Real.sqrt ((A : ℝ) / m) * Real.log ((A : ℝ) / m) ≤
        Real.sqrt A / Real.sqrt m * Real.log A ∧
      Real.log ((A : ℝ) / m) ≤ Real.log A := by
    intro m hm1 hm2
    have hdiv_ge1 : 1 ≤ (A : ℝ) / m := by rw [le_div_iff₀ (by positivity)]; exact_mod_cast (by omega : 1 * m ≤ A)
    have hleA : (A : ℝ) / m ≤ A := div_le_self (by positivity) (by exact_mod_cast (by omega : 1 ≤ m))
    have hlog_le : Real.log ((A : ℝ) / m) ≤ Real.log A := Real.log_le_log (by linarith) hleA
    have hlog_nn : 0 ≤ Real.log ((A : ℝ) / m) := Real.log_nonneg hdiv_ge1
    have hsqrt_div : Real.sqrt ((A : ℝ) / m) = Real.sqrt A / Real.sqrt m := Real.sqrt_div (by positivity) m
    refine ⟨?_, hlog_le⟩
    rw [hsqrt_div]
    exact mul_le_mul_of_nonneg_left hlog_le (by positivity)
  have h2_b := hlog_ge 2 (by norm_num) (by norm_num)
  have h3_b := hlog_ge 3 (by norm_num) (by norm_num)
  have h4_b := hlog_ge 4 (by norm_num) (by norm_num)
  have h5_b := hlog_ge 5 (by norm_num) (by norm_num)
  have h6_b := hlog_ge 6 (by norm_num) (by norm_num)
  have h7_b := hlog_ge 7 (by norm_num) (by norm_num)
  have h8_b := hlog_ge 8 (by norm_num) (by norm_num)
  have h9_b := hlog_ge 9 (by norm_num) (by norm_num)
  have h10_b := hlog_ge 10 (by norm_num) (by norm_num)
  have h11_b := hlog_ge 11 (by norm_num) (by norm_num)
  have hs2 : 1.414 ≤ Real.sqrt 2 := by rw [Real.le_sqrt' (by norm_num)]; norm_num
  have hs3 : 1.732 ≤ Real.sqrt 3 := by rw [Real.le_sqrt' (by norm_num)]; norm_num
  have hs4 : 2 ≤ Real.sqrt 4 := by rw [Real.le_sqrt' (by norm_num)]; norm_num
  have hs5 : 2.236 ≤ Real.sqrt 5 := by rw [Real.le_sqrt' (by norm_num)]; norm_num
  have hs6 : 2.449 ≤ Real.sqrt 6 := by rw [Real.le_sqrt' (by norm_num)]; norm_num
  have hs7 : 2.645 ≤ Real.sqrt 7 := by rw [Real.le_sqrt' (by norm_num)]; norm_num
  have hs8 : 2.828 ≤ Real.sqrt 8 := by rw [Real.le_sqrt' (by norm_num)]; norm_num
  have hs9 : 3 ≤ Real.sqrt 9 := by rw [Real.le_sqrt' (by norm_num)]; norm_num
  have hs10 : 3.162 ≤ Real.sqrt 10 := by rw [Real.le_sqrt' (by norm_num)]; norm_num
  have hs11 : 3.316 ≤ Real.sqrt 11 := by rw [Real.le_sqrt' (by norm_num)]; norm_num
  have hinv : ∀ m : ℕ, ∀ c : ℝ, 0 < c → c ≤ Real.sqrt m →
      Real.sqrt A / Real.sqrt m * Real.log A ≤ (1 / c) * (Real.sqrt A * Real.log A) := by
    intro m c hc hcm
    have hnn : 0 ≤ Real.sqrt A * Real.log A :=
      mul_nonneg (Real.sqrt_nonneg _) (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ A)))
    have hdiv : 1 / Real.sqrt m ≤ 1 / c := one_div_le_one_div_of_le hc hcm
    calc Real.sqrt A / Real.sqrt m * Real.log A
        = (1 / Real.sqrt m) * (Real.sqrt A * Real.log A) := by ring
      _ ≤ (1 / c) * (Real.sqrt A * Real.log A) := mul_le_mul_of_nonneg_right hdiv hnn
  have hs2' := (h2_b.1).trans (hinv 2 1.414 (by norm_num) hs2)
  have hs3' := (h3_b.1).trans (hinv 3 1.732 (by norm_num) hs3)
  have hs4' := (h4_b.1).trans (hinv 4 2 (by norm_num) hs4)
  have hs5' := (h5_b.1).trans (hinv 5 2.236 (by norm_num) hs5)
  have hs6' := (h6_b.1).trans (hinv 6 2.449 (by norm_num) hs6)
  have hs7' := (h7_b.1).trans (hinv 7 2.645 (by norm_num) hs7)
  have hs8' := (h8_b.1).trans (hinv 8 2.828 (by norm_num) hs8)
  have hs9' := (h9_b.1).trans (hinv 9 3 (by norm_num) hs9)
  have hs10' := (h10_b.1).trans (hinv 10 3.162 (by norm_num) hs10)
  have hs11' := (h11_b.1).trans (hinv 11 3.316 (by norm_num) hs11)
  push_cast at hθ2 hθ3 hθ4 hθ5 hθ6 hθ7 hθ8 hθ9 hθ10 hθ11 hs2' hs3' hs4' hs5' hs6' hs7' hs8' hs9' hs10' hs11' h2_b h3_b h4_b h5_b h6_b h7_b h8_b h9_b h10_b h11_b
  simp only [mul_assoc] at hθ2 hθ3 hθ4 hθ5 hθ6 hθ7 hθ8 hθ9 hθ10 hθ11
  have hθ2' : 0.9212 * ((A : ℝ) / 2) - 2 * (1 / 1.414 * (Real.sqrt A * Real.log A)) - 5 * Real.log A - 12.9212 ≤ Chebyshev.theta (A / 2 : ℕ) := by linarith only [hθ2, hs2', h2_b.2]
  have hθ3' : 0.9212 * ((A : ℝ) / 3) - 2 * (1 / 1.732 * (Real.sqrt A * Real.log A)) - 5 * Real.log A - 12.9212 ≤ Chebyshev.theta (A / 3 : ℕ) := by linarith only [hθ3, hs3', h3_b.2]
  have hθ4' : 0.9212 * ((A : ℝ) / 4) - 2 * (1 / 2 * (Real.sqrt A * Real.log A)) - 5 * Real.log A - 12.9212 ≤ Chebyshev.theta (A / 4 : ℕ) := by linarith only [hθ4, hs4', h4_b.2]
  have hθ5' : 0.9212 * ((A : ℝ) / 5) - 2 * (1 / 2.236 * (Real.sqrt A * Real.log A)) - 5 * Real.log A - 12.9212 ≤ Chebyshev.theta (A / 5 : ℕ) := by linarith only [hθ5, hs5', h5_b.2]
  have hθ6' : 0.9212 * ((A : ℝ) / 6) - 2 * (1 / 2.449 * (Real.sqrt A * Real.log A)) - 5 * Real.log A - 12.9212 ≤ Chebyshev.theta (A / 6 : ℕ) := by linarith only [hθ6, hs6', h6_b.2]
  have hθ7' : 0.9212 * ((A : ℝ) / 7) - 2 * (1 / 2.645 * (Real.sqrt A * Real.log A)) - 5 * Real.log A - 12.9212 ≤ Chebyshev.theta (A / 7 : ℕ) := by linarith only [hθ7, hs7', h7_b.2]
  have hθ8' : 0.9212 * ((A : ℝ) / 8) - 2 * (1 / 2.828 * (Real.sqrt A * Real.log A)) - 5 * Real.log A - 12.9212 ≤ Chebyshev.theta (A / 8 : ℕ) := by linarith only [hθ8, hs8', h8_b.2]
  have hθ9' : 0.9212 * ((A : ℝ) / 9) - 2 * (1 / 3 * (Real.sqrt A * Real.log A)) - 5 * Real.log A - 12.9212 ≤ Chebyshev.theta (A / 9 : ℕ) := by linarith only [hθ9, hs9', h9_b.2]
  have hθ10' : 0.9212 * ((A : ℝ) / 10) - 2 * (1 / 3.162 * (Real.sqrt A * Real.log A)) - 5 * Real.log A - 12.9212 ≤ Chebyshev.theta (A / 10 : ℕ) := by linarith only [hθ10, hs10', h10_b.2]
  have hθ11' : 0.9212 * ((A : ℝ) / 11) - 2 * (1 / 3.316 * (Real.sqrt A * Real.log A)) - 5 * Real.log A - 12.9212 ≤ Chebyshev.theta (A / 11 : ℕ) := by linarith only [hθ11, hs11', h11_b.2]
  have hsqrt_nn : 0 ≤ Real.sqrt A := Real.sqrt_nonneg _
  have hsl_nn : 0 ≤ Real.sqrt A * Real.log A :=
    mul_nonneg hsqrt_nn (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ A)))
  rw [habel] at hgt_part
  simp only [mul_assoc]
  linarith only [hsqrt_part, hgt_part, hθA', hθ2', hθ3', hθ4', hθ5', hθ6', hθ7', hθ8', hθ9', hθ10', hθ11',
    hA_pos, hsqrt_nn, hsl_nn]

private lemma blockWeight_ratio_k2 : (blockWeight 2 : ℝ) / 2 ≥ 1 / 2 := by
  norm_num [blockWeight]

private lemma blockWeight_ratio_k4 : (blockWeight 4 : ℝ) / 4 ≥ 1 / 2 := by
  norm_num [blockWeight]

private lemma blockWeight_eq_mod (k : ℕ) :
    (k % 3 = 0 → 3 * blockWeight k = 2 * k) ∧
    (k % 3 = 2 → 3 * blockWeight k = 2 * k - 1) ∧
    (k % 3 = 1 → 4 ≤ k → 3 * blockWeight k = 2 * k - 2) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    match k with
    | 0 => refine ⟨fun _ => by simp [blockWeight], fun h => by omega, fun h _ => by omega⟩
    | 1 => refine ⟨fun h => by omega, fun h => by omega, fun _ h => by omega⟩
    | 2 => refine ⟨fun h => by omega, fun _ => by simp [blockWeight], fun h _ => by omega⟩
    | 3 => refine ⟨fun _ => by simp [blockWeight], fun h => by omega, fun h _ => by omega⟩
    | 4 => refine ⟨fun h => by omega, fun h => by omega, fun _ _ => by simp [blockWeight]⟩
    | k' + 5 =>
      have ⟨h0, h2, h1⟩ := ih (k' + 2) (by omega)
      refine ⟨fun hm => ?_, fun hm => ?_, fun hm h4 => ?_⟩
      · have := h0 (by omega); simp only [blockWeight]; omega
      · have := h2 (by omega); simp only [blockWeight]; omega
      · have := h1 (by omega) (by omega); simp only [blockWeight]; omega

private lemma blocks_ineq_sum (l : List (ℕ × ℕ))
    (hvalid : ∀ q ∈ l, 1 + q.1 = q.2 ∧ 0 < q.1 ∧ 0 < q.2)
    (hblocks : ∀ q ∈ l,
      0.29906 * Real.log q.1 + 0.14718 * Real.log q.2
        - ∑ p ∈ ((q.1 * q.2).primeFactors : Finset ℕ), lowDeficit ((q.1 * q.2).factorization p) * Real.log (p : ℝ)
        ≤ max (Real.log q.2 / 3) 10 + 8) :
    0.112906 * l.foldl (fun acc q => acc + Real.log q.1) 0 ≤
      l.foldl (fun acc q => acc + ∑ p ∈ ((q.1 * q.2).primeFactors : Finset ℕ),
        lowDeficit ((q.1 * q.2).factorization p) * Real.log (p : ℝ)) 0 + 18.1862 * (l.length : ℝ) := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have hx_v := hvalid x (by simp)
    have hx_b := hblocks x (by simp)
    have hxs := ih (fun q hq => hvalid q (by simp [hq])) (fun q hq => hblocks q (by simp [hq]))
    have fold_add_log (init : ℝ) :
        xs.foldl (fun acc q => acc + Real.log q.1) init =
          init + xs.foldl (fun acc q => acc + Real.log q.1) 0 :=
      foldl_add_const xs (fun q => Real.log q.1) init
    have fold_add_ps (init : ℝ) :
        xs.foldl (fun acc q => acc + ∑ p ∈ ((q.1 * q.2).primeFactors : Finset ℕ),
          lowDeficit ((q.1 * q.2).factorization p) * Real.log (p : ℝ)) init =
          init + xs.foldl (fun acc q => acc + ∑ p ∈ ((q.1 * q.2).primeFactors : Finset ℕ),
            lowDeficit ((q.1 * q.2).factorization p) * Real.log (p : ℝ)) 0 :=
      foldl_add_const xs _ init
    simp only [List.foldl_cons, zero_add, List.length_cons, Nat.cast_add, Nat.cast_one]
    rw [fold_add_log, fold_add_ps]
    have hx1_pos : (0 : ℝ) < x.1 := by exact_mod_cast hx_v.2.1
    have hx1_ge1 : (1 : ℝ) ≤ x.1 := by exact_mod_cast hx_v.2.1
    have hx2_pos : (0 : ℝ) < x.2 := by exact_mod_cast hx_v.2.2
    have hx2_ge1 : (1 : ℝ) ≤ x.2 := by exact_mod_cast hx_v.2.2
    have hlog_x2_nn : 0 ≤ Real.log x.2 := Real.log_nonneg hx2_ge1
    have hlog_diff : Real.log x.2 - Real.log x.1 ≤ 1 := by
      have hdiv_pos : (0 : ℝ) < (x.2 : ℝ) / x.1 := div_pos hx2_pos hx1_pos
      rw [← Real.log_div hx2_pos.ne' hx1_pos.ne']
      have hle : (x.2 : ℝ) / x.1 ≤ 2 := by
        rw [div_le_iff₀ hx1_pos]
        have hx2_eq : (x.2 : ℝ) = (x.1 : ℝ) + 1 := by exact_mod_cast (by omega : x.2 = x.1 + 1)
        linarith only [hx1_ge1, hx2_eq]
      linarith [Real.log_le_sub_one_of_pos hdiv_pos]
    have hmax : max (Real.log x.2 / 3) 10 ≤ Real.log x.2 / 3 + 10 := by
      apply max_le <;> linarith
    have hx_single : 0.112906 * Real.log x.1 ≤
        (∑ p ∈ ((x.1 * x.2).primeFactors : Finset ℕ), lowDeficit ((x.1 * x.2).factorization p) * Real.log (p : ℝ)) + 18.1862 := by
      linarith
    linarith

private lemma log_le_sqrt_quarter (A : ℕ) (hA : 1 ≤ A) :
    Real.log A ≤ 4 * Real.sqrt (Real.sqrt A) / 15 + 7.1 := by
  set y := Real.sqrt (Real.sqrt A)
  have hA1 : (1 : ℝ) ≤ A := by exact_mod_cast hA
  have hy_pos : 0 < y := by dsimp [y]; positivity
  have hlogA : Real.log A = 4 * Real.log y := by
    have hs1 : 0 < Real.sqrt A := Real.sqrt_pos.mpr (by linarith)
    calc Real.log A = Real.log (Real.sqrt A * Real.sqrt A) := by rw [Real.mul_self_sqrt (by linarith)]
      _ = 2 * Real.log (Real.sqrt A) := by rw [Real.log_mul hs1.ne' hs1.ne']; ring
      _ = 2 * Real.log (y * y) := by rw [Real.mul_self_sqrt (by positivity)]
      _ = 4 * Real.log y := by rw [Real.log_mul hy_pos.ne' hy_pos.ne']; ring
  have hy15 : Real.log (y / 15) ≤ y / 15 - 1 := Real.log_le_sub_one_of_pos (by positivity)
  rw [Real.log_div hy_pos.ne' (by norm_num)] at hy15
  have hlog15 : Real.log 15 < 4 * Real.log 2 := by
    have hlt : (15 : ℝ) < 2 ^ (4 : ℕ) := by norm_num
    have := Real.log_lt_log (by norm_num) hlt
    simpa [Real.log_pow] using this
  have hlog2 : Real.log 2 < 0.6932 := by linarith [Real.log_two_lt_d9]
  linarith

set_option maxHeartbeats 400000 in
theorem suranyi_gt_cutoff {A B k : ℕ}
    (hA : 50000 < A) (hAB : A ≤ B) (hk2 : 2 ≤ k) (hk_lt_A : k ≤ A)
    (hEq : A.factorial = ∏ i ∈ Finset.range k, (B + 1 + i))
    (hk_regime :
      (k = 2 ∧ 580000 < A) ∨
      (k = 4 ∧ 580000 < A) ∨
      (3 ≤ k ∧ k ≤ 15 ∧ k % 3 = 0 ∧ 55000 < A) ∨
      (5 ≤ k ∧ k ≤ 14 ∧ k % 3 = 2 ∧ 112000 < A) ∨
      (7 ≤ k ∧ k ≤ 13 ∧ k % 3 = 1 ∧ 165000 < A) ∨
      (16 ≤ k ∧ 100000 < A ∧ (k : ℝ) < 1.004 * (Real.log A / Real.log 2)))
    (hblocks : ∀ q ∈ blocks B k,
      0.29906 * Real.log q.1 + 0.14718 * Real.log q.2
        - ∑ p ∈ (q.1 * q.2).primeFactors, lowDeficit ((q.1 * q.2).factorization p) * Real.log (p : ℝ)
        ≤ max (Real.log q.2 / 3) 10 + 8) :
    False := by
  have hB1 : 1 ≤ B := by omega
  have hA121 : 121 ≤ A := by omega
  have hsum_b := blocks_ineq_sum (blocks B k) (blocks_valid B k) hblocks
  change 0.112906 * (blocks B k).foldl (fun acc q => acc + Real.log q.1) 0 ≤
    blockPrimeSum B k + 18.1862 * ((blocks B k).length : ℝ) at hsum_b
  have hlen : ((blocks B k).length : ℝ) ≤ k := by exact_mod_cast blocks_length_le B k
  have hlog_sum := blocks_log_sum_ge B k hB1
  have hfac_prod : A.factorial ≤ (B + k) ^ k := by
    rw [hEq]
    calc ∏ i ∈ Finset.range k, (B + 1 + i)
        ≤ ∏ _i ∈ Finset.range k, (B + k) := Finset.prod_le_prod' fun i hi => by
          have := Finset.mem_range.mp hi; omega
      _ = (B + k) ^ k := by simp
  have hlog_fac : Real.log (A.factorial) ≤ (k : ℝ) * Real.log (B + 1) + k := by
    have hfac_r : (A.factorial : ℝ) ≤ ((B + k : ℕ) : ℝ) ^ k := by exact_mod_cast hfac_prod
    have h1 : Real.log (A.factorial) ≤ Real.log (((B + k : ℕ) : ℝ) ^ k) :=
      Real.log_le_log (by exact_mod_cast Nat.factorial_pos A) hfac_r
    rw [Real.log_pow] at h1
    have hB1_pos : (0 : ℝ) < B + 1 := by positivity
    have hBk_pos : (0 : ℝ) < ((B + k : ℕ) : ℝ) := by positivity
    have hdiff : Real.log ((B + k : ℕ) : ℝ) - Real.log (B + 1) ≤ 1 := by
      rw [← Real.log_div hBk_pos.ne' hB1_pos.ne']
      have hdiv_pos : (0 : ℝ) < ((B + k : ℕ) : ℝ) / (B + 1) := div_pos hBk_pos hB1_pos
      have hle : ((B + k : ℕ) : ℝ) / (B + 1) ≤ 2 := by
        rw [div_le_iff₀ hB1_pos]
        exact_mod_cast (by omega : B + k ≤ 2 * (B + 1))
      linarith [Real.log_le_sub_one_of_pos hdiv_pos]
    have hk_nn : (0 : ℝ) ≤ k := by positivity
    nlinarith
  have hlog_fac_lo := log_factorial_ge A
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hw_le_k : (blockWeight k : ℝ) ≤ k := by
    rcases hk_regime with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨h3, _, hm, _⟩ | ⟨h5, _, hm, _⟩ | ⟨h7, _, hm, _⟩ | ⟨h16, _, _⟩
    · norm_num [blockWeight]
    · norm_num [blockWeight]
    · have := (blockWeight_eq_mod k).1 hm; exact_mod_cast (by omega : blockWeight k ≤ k)
    · have := (blockWeight_eq_mod k).2.1 hm; exact_mod_cast (by omega : blockWeight k ≤ k)
    · have := (blockWeight_eq_mod k).2.2 hm (by omega); exact_mod_cast (by omega : blockWeight k ≤ k)
    · have hm' : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
      rcases hm' with hm | hm | hm
      · have := (blockWeight_eq_mod k).1 hm; exact_mod_cast (by omega : blockWeight k ≤ k)
      · have := (blockWeight_eq_mod k).2.2 hm (by omega); exact_mod_cast (by omega : blockWeight k ≤ k)
      · have := (blockWeight_eq_mod k).2.1 hm; exact_mod_cast (by omega : blockWeight k ≤ k)
  have h_lhs_main : 0.112906 * ((blockWeight k : ℝ) / k) * ((A : ℝ) * Real.log A - A) ≤
      blockPrimeSum B k + 18.3 * (k : ℝ) := by
    have hw_nn : (0 : ℝ) ≤ blockWeight k := by positivity
    have hmul : (blockWeight k : ℝ) / k * ((A : ℝ) * Real.log A - A) ≤
        (blockWeight k : ℝ) * Real.log (B + 1) + (blockWeight k : ℝ) := by
      have hdiv : ((A : ℝ) * Real.log A - A) / k ≤ Real.log (B + 1) + 1 := by
        rw [div_le_iff₀ hk_pos]; linarith
      calc (blockWeight k : ℝ) / k * ((A : ℝ) * Real.log A - A)
          = (blockWeight k : ℝ) * (((A : ℝ) * Real.log A - A) / k) := by ring
        _ ≤ (blockWeight k : ℝ) * (Real.log (B + 1) + 1) := mul_le_mul_of_nonneg_left hdiv hw_nn
        _ = (blockWeight k : ℝ) * Real.log (B + 1) + (blockWeight k : ℝ) := by ring
    nlinarith
  have hps_le := sum_lowDeficit_blocks_le hk2 (by omega) hEq
  have hfac_sum := sum_lowDeficit_factorial_le hA121
  have hlog4 : Real.log 4 < 1.387 := by
    have h4 : (4 : ℝ) = 2 ^ (2 : ℕ) := by norm_num
    rw [h4, Real.log_pow]
    linarith [Real.log_two_lt_d9]
  have hk_sq_nn : (0 : ℝ) ≤ (k : ℝ) * (k : ℝ) := by positivity
  have hcomb : 0.112906 * ((blockWeight k : ℝ) / k) * ((A : ℝ) * Real.log A - A) ≤
      0.67174 * (A : ℝ) + 0.84 * Real.sqrt A * Real.log A + 0.89 * Real.sqrt A +
        6 * (Real.log A) ^ 2 + 4 * Real.log A + 67 +
        1.11 * (k : ℝ) * (k : ℝ) + 18.3 * (k : ℝ) := by
    have h080 : 0.80 * (k : ℝ) * (Real.log 4 * k) ≤ 1.11 * (k : ℝ) * (k : ℝ) := by
      calc 0.80 * (k : ℝ) * (Real.log 4 * k)
          = (0.80 * Real.log 4) * ((k : ℝ) * (k : ℝ)) := by ring
        _ ≤ 1.11 * ((k : ℝ) * (k : ℝ)) := by gcongr; linarith
        _ = 1.11 * (k : ℝ) * (k : ℝ) := by ring
    linarith
  -- Common elementary bounds on `sqrt A`, `sqrt(sqrt A)`, `log A`
  have hA_pos : (0 : ℝ) < A := by positivity
  have hlogA_bound := log_le_sqrt_quarter A (by omega)
  set s := Real.sqrt A
  set q := Real.sqrt s
  have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
  have hq_nn : 0 ≤ q := Real.sqrt_nonneg _
  have hq_sq : q * q = s := Real.mul_self_sqrt hs_nn
  have hs_sq : s * s = A := Real.mul_self_sqrt (by positivity)
  have hlogA_nn : 0 ≤ Real.log A := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ A))
  have hlog_sq_le : (Real.log A) ^ 2 ≤ 0.072 * s + 3.8 * q + 51 := by
    have h1 : (Real.log A) ^ 2 ≤ (4 * q / 15 + 7.1) ^ 2 := by nlinarith
    have h2 : (4 * q / 15 + 7.1) ^ 2 = (16 / 225) * (q * q) + (56.8 / 15) * q + 50.41 := by ring
    rw [hq_sq] at h2
    linarith
  have hlogA_gt_of : ∀ M : ℕ, 1 ≤ M → M ≤ A → Real.log M ≤ Real.log A := fun M hM hMA =>
    Real.log_le_log (by exact_mod_cast hM) (by exact_mod_cast hMA)
  have hALogA_ge : ∀ c : ℝ, 0 ≤ c → c ≤ Real.log A → c * A ≤ A * Real.log A := fun c _ hc => by
    nlinarith
  -- Helper for `Real.log 2 > 0.69314`
  have hlog2_lo : 0.69314 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog_pow_mul : ∀ (p : ℕ) (r : ℝ), 0 < r → (2 : ℝ) ^ p * r ≤ A →
      (p : ℝ) * Real.log 2 + (1 - 1 / r) ≤ Real.log A := by
    intro p r hr hpr
    have h1 : Real.log ((2 : ℝ) ^ p * r) ≤ Real.log A :=
      Real.log_le_log (by positivity) hpr
    rw [Real.log_mul (by positivity) hr.ne', Real.log_pow] at h1
    have h2 : Real.log (1 / r) ≤ 1 / r - 1 := Real.log_le_sub_one_of_pos (by positivity)
    rw [Real.log_div (by norm_num) hr.ne', Real.log_one, zero_sub] at h2
    linarith
  -- Helper: from `s₀ ≤ s`, get `s * Real.log A ≤ A * Real.log A / s₀` and `s ≤ A / s₀`
  have hs_le_div : ∀ s₀ : ℝ, 0 < s₀ → s₀ ≤ s →
      s ≤ (A : ℝ) / s₀ ∧ s * Real.log A ≤ (A : ℝ) * Real.log A / s₀ := by
    intro s₀ hs₀ hss₀
    have h1 : s * s₀ ≤ s * s := mul_le_mul_of_nonneg_left hss₀ hs_nn
    rw [hs_sq] at h1
    have hdiv : s ≤ (A : ℝ) / s₀ := (le_div_iff₀ hs₀).mpr h1
    refine ⟨hdiv, ?_⟩
    calc s * Real.log A ≤ ((A : ℝ) / s₀) * Real.log A :=
          mul_le_mul_of_nonneg_right hdiv hlogA_nn
      _ = (A : ℝ) * Real.log A / s₀ := by ring
  rcases hk_regime with ⟨rfl, hA580⟩ | ⟨rfl, hA580⟩ | ⟨h3, h15, hm, hA55⟩ | ⟨h5, h14, hm, hA112⟩ |
      ⟨h7, h13, hm, hA165⟩ | ⟨h16, hA100, hk_log⟩
  · -- k = 2, A > 580000
    have hw_r : (blockWeight 2 : ℝ) / ((2 : ℕ) : ℝ) = 0.5 := by norm_num [blockWeight]
    rw [hw_r] at hcomb
    have hs_ge : 761 ≤ s := by rw [Real.le_sqrt' (by norm_num)]; exact_mod_cast (by omega : 761 ^ 2 ≤ A)
    have hq_ge : 27 ≤ q := by rw [Real.le_sqrt' (by norm_num)]; linarith only [hs_ge]
    have ⟨hs_A, hsl_A⟩ := hs_le_div 761 (by norm_num) hs_ge
    have hq_s : q ≤ s / 27 := (le_div_iff₀ (by norm_num)).mpr (by rw [← hq_sq]; exact mul_le_mul_of_nonneg_left hq_ge hq_nn)
    have hlog_gt : 13.26 < Real.log A := by
      have hpr : (2 : ℝ) ^ (19 : ℕ) * (11 / 10 : ℝ) ≤ A := by
        calc (2 : ℝ) ^ (19 : ℕ) * (11 / 10 : ℝ) ≤ ((576717 : ℕ) : ℝ) := by norm_num
          _ ≤ A := by exact_mod_cast (by omega : 576717 ≤ A)
      have h := hlog_pow_mul 19 (11 / 10 : ℝ) (by norm_num) hpr
      linarith only [h, hlog2_lo]
    have hA_gt : (580000 : ℝ) < A := by exact_mod_cast hA580
    have h1 : 0.84 * s * Real.log A ≤ (0.84 / 761) * ((A : ℝ) * Real.log A) := by nlinarith only [hsl_A]
    have h2 : 0.89 * s ≤ (0.89 / 761) * (A : ℝ) := by nlinarith only [hs_A]
    have h3 : 6 * (Real.log A) ^ 2 + 4 * Real.log A ≤ 6 * (0.072 * s + 3.8 * q + 51) + 4 * (4 * q / 15 + 7.1) := by
      nlinarith only [hlog_sq_le, hlogA_bound]
    have h5 : q ≤ (A : ℝ) / (27 * 761) := by linarith only [hs_A, hq_s]
    have hnet : 0.055349 * ((A : ℝ) * Real.log A) ≤ 0.732 * (A : ℝ) + 500 := by
      linarith only [hcomb, h1, h2, h3, hs_A, h5]
    have hmul : 0.055349 * 13.26 * (A : ℝ) < 0.055349 * ((A : ℝ) * Real.log A) := by
      nlinarith only [hlog_gt, hA_pos]
    linarith only [hmul, hnet, hA_gt]
  · -- k = 4, A > 580000
    have hw_r : (blockWeight 4 : ℝ) / ((4 : ℕ) : ℝ) = 0.5 := by norm_num [blockWeight]
    rw [hw_r] at hcomb
    have hs_ge : 761 ≤ s := by rw [Real.le_sqrt' (by norm_num)]; exact_mod_cast (by omega : 761 ^ 2 ≤ A)
    have hq_ge : 27 ≤ q := by rw [Real.le_sqrt' (by norm_num)]; linarith only [hs_ge]
    have ⟨hs_A, hsl_A⟩ := hs_le_div 761 (by norm_num) hs_ge
    have hq_s : q ≤ s / 27 := (le_div_iff₀ (by norm_num)).mpr (by rw [← hq_sq]; exact mul_le_mul_of_nonneg_left hq_ge hq_nn)
    have hlog_gt : 13.26 < Real.log A := by
      have hpr : (2 : ℝ) ^ (19 : ℕ) * (11 / 10 : ℝ) ≤ A := by
        calc (2 : ℝ) ^ (19 : ℕ) * (11 / 10 : ℝ) ≤ ((576717 : ℕ) : ℝ) := by norm_num
          _ ≤ A := by exact_mod_cast (by omega : 576717 ≤ A)
      have h := hlog_pow_mul 19 (11 / 10 : ℝ) (by norm_num) hpr
      linarith only [h, hlog2_lo]
    have hA_gt : (580000 : ℝ) < A := by exact_mod_cast hA580
    have h1 : 0.84 * s * Real.log A ≤ (0.84 / 761) * ((A : ℝ) * Real.log A) := by nlinarith only [hsl_A]
    have h2 : 0.89 * s ≤ (0.89 / 761) * (A : ℝ) := by nlinarith only [hs_A]
    have h3 : 6 * (Real.log A) ^ 2 + 4 * Real.log A ≤ 6 * (0.072 * s + 3.8 * q + 51) + 4 * (4 * q / 15 + 7.1) := by
      nlinarith only [hlog_sq_le, hlogA_bound]
    have h5 : q ≤ (A : ℝ) / (27 * 761) := by linarith only [hs_A, hq_s]
    have hnet : 0.055349 * ((A : ℝ) * Real.log A) ≤ 0.732 * (A : ℝ) + 500 := by
      linarith only [hcomb, h1, h2, h3, hs_A, h5]
    have hmul : 0.055349 * 13.26 * (A : ℝ) < 0.055349 * ((A : ℝ) * Real.log A) := by
      nlinarith only [hlog_gt, hA_pos]
    linarith only [hmul, hnet, hA_gt]
  · -- k % 3 = 0, 3 ≤ k ≤ 15, A > 55000
    have hw_eq := (blockWeight_eq_mod k).1 hm
    have hw_r : (blockWeight k : ℝ) / k = 2 / 3 := by
      have : 3 * (blockWeight k : ℝ) = 2 * k := by exact_mod_cast hw_eq
      rw [div_eq_iff hk_pos.ne']; linarith only [this]
    rw [hw_r] at hcomb
    have hk_r : (k : ℝ) ≤ 15 := by exact_mod_cast h15
    have hs_ge : 234 ≤ s := by rw [Real.le_sqrt' (by norm_num)]; exact_mod_cast (by omega : 234 ^ 2 ≤ A)
    have hq_ge : 15 ≤ q := by rw [Real.le_sqrt' (by norm_num)]; linarith only [hs_ge]
    have ⟨hs_A, hsl_A⟩ := hs_le_div 234 (by norm_num) hs_ge
    have hq_s : q ≤ s / 15 := (le_div_iff₀ (by norm_num)).mpr (by rw [← hq_sq]; exact mul_le_mul_of_nonneg_left hq_ge hq_nn)
    have hlog_gt : 10.89 < Real.log A := by
      have hpr : (2 : ℝ) ^ (16 : ℕ) * (5 / 6 : ℝ) ≤ A := by
        calc (2 : ℝ) ^ (16 : ℕ) * (5 / 6 : ℝ) ≤ ((54614 : ℕ) : ℝ) := by norm_num
          _ ≤ A := by exact_mod_cast (by omega : 54614 ≤ A)
      have h := hlog_pow_mul 16 (5 / 6 : ℝ) (by norm_num) hpr
      linarith only [h, hlog2_lo]
    have hA_gt : (55000 : ℝ) < A := by exact_mod_cast hA55
    have h1 : 0.84 * s * Real.log A ≤ (0.84 / 234) * ((A : ℝ) * Real.log A) := by nlinarith only [hsl_A]
    have h2 : 0.89 * s ≤ (0.89 / 234) * (A : ℝ) := by nlinarith only [hs_A]
    have h3 : 6 * (Real.log A) ^ 2 + 4 * Real.log A ≤ 6 * (0.072 * s + 3.8 * q + 51) + 4 * (4 * q / 15 + 7.1) := by
      nlinarith only [hlog_sq_le, hlogA_bound]
    have h5 : q ≤ (A : ℝ) / (15 * 234) := by linarith only [hs_A, hq_s]
    have hk_b : 1.11 * (k : ℝ) * k + 18.3 * k ≤ 1.11 * 15 * 15 + 18.3 * 15 := by nlinarith only [hk_r, hk_pos]
    have hnet : 0.07168 * ((A : ℝ) * Real.log A) ≤ 0.760 * (A : ℝ) + 950 := by
      linarith only [hcomb, h1, h2, h3, hs_A, h5, hk_b]
    have hmul : 0.07168 * 10.89 * (A : ℝ) < 0.07168 * ((A : ℝ) * Real.log A) := by
      nlinarith only [hlog_gt, hA_pos]
    linarith only [hmul, hnet, hA_gt]
  · -- k % 3 = 2, 5 ≤ k ≤ 14, A > 112000
    have hw_eq := (blockWeight_eq_mod k).2.1 hm
    have hw_r : (blockWeight k : ℝ) / k ≥ 3 / 5 := by
      rw [ge_iff_le, le_div_iff₀ hk_pos]
      have h_eq : 3 * blockWeight k + 1 = 2 * k := by omega
      have : 3 * (blockWeight k : ℝ) + 1 = 2 * k := by exact_mod_cast h_eq
      have hk5 : (5 : ℝ) ≤ k := by exact_mod_cast h5
      linarith only [this, hk5]
    have h_lhs_ge : 0.067743 * ((A : ℝ) * Real.log A - A) ≤
        0.112906 * ((blockWeight k : ℝ) / k) * ((A : ℝ) * Real.log A - A) := by
      have hA3 : (3 : ℝ) ≤ A := by exact_mod_cast (by omega : 3 ≤ A)
      have h1_lt : (1 : ℝ) < Real.log A := (Real.exp_lt_exp.mp (by linarith [Real.exp_one_lt_d9, Real.exp_log (by positivity : (0 : ℝ) < A)]))
      have hnn : 0 ≤ (A : ℝ) * Real.log A - A := by nlinarith only [h1_lt, hA_pos]
      nlinarith only [hw_r, hnn]
    have hk_r : (k : ℝ) ≤ 14 := by exact_mod_cast h14
    have hs_ge : 334 ≤ s := by rw [Real.le_sqrt' (by norm_num)]; exact_mod_cast (by omega : 334 ^ 2 ≤ A)
    have hq_ge : 18 ≤ q := by rw [Real.le_sqrt' (by norm_num)]; linarith only [hs_ge]
    have ⟨hs_A, hsl_A⟩ := hs_le_div 334 (by norm_num) hs_ge
    have hq_s : q ≤ s / 18 := (le_div_iff₀ (by norm_num)).mpr (by rw [← hq_sq]; exact mul_le_mul_of_nonneg_left hq_ge hq_nn)
    have hlog_gt : 11.60 < Real.log A := by
      have hpr : (2 : ℝ) ^ (17 : ℕ) * (85 / 100 : ℝ) ≤ A := by
        calc (2 : ℝ) ^ (17 : ℕ) * (85 / 100 : ℝ) ≤ ((111412 : ℕ) : ℝ) := by norm_num
          _ ≤ A := by exact_mod_cast (by omega : 111412 ≤ A)
      have h := hlog_pow_mul 17 (85 / 100 : ℝ) (by norm_num) hpr
      linarith only [h, hlog2_lo]
    have hA_gt : (112000 : ℝ) < A := by exact_mod_cast hA112
    have h1 : 0.84 * s * Real.log A ≤ (0.84 / 334) * ((A : ℝ) * Real.log A) := by nlinarith only [hsl_A]
    have h2 : 0.89 * s ≤ (0.89 / 334) * (A : ℝ) := by nlinarith only [hs_A]
    have h3 : 6 * (Real.log A) ^ 2 + 4 * Real.log A ≤ 6 * (0.072 * s + 3.8 * q + 51) + 4 * (4 * q / 15 + 7.1) := by
      nlinarith only [hlog_sq_le, hlogA_bound]
    have h5 : q ≤ (A : ℝ) / (18 * 334) := by linarith only [hs_A, hq_s]
    have hk_b : 1.11 * (k : ℝ) * k + 18.3 * k ≤ 1.11 * 14 * 14 + 18.3 * 14 := by nlinarith only [hk_r, hk_pos]
    have hnet : 0.06522 * ((A : ℝ) * Real.log A) ≤ 0.748 * (A : ℝ) + 900 := by
      linarith only [hcomb, h_lhs_ge, h1, h2, h3, hs_A, h5, hk_b]
    nlinarith only [hnet, hlog_gt, hA_gt]
  · -- k % 3 = 1, 7 ≤ k ≤ 13, A > 165000
    have hw_eq := (blockWeight_eq_mod k).2.2 hm (by omega)
    have hw_r : (blockWeight k : ℝ) / k ≥ 4 / 7 := by
      rw [ge_iff_le, le_div_iff₀ hk_pos]
      have h_eq : 3 * blockWeight k + 2 = 2 * k := by omega
      have : 3 * (blockWeight k : ℝ) + 2 = 2 * k := by exact_mod_cast h_eq
      have hk7 : (7 : ℝ) ≤ k := by exact_mod_cast h7
      linarith only [this, hk7]
    have h_lhs_ge : 0.064517 * ((A : ℝ) * Real.log A - A) ≤
        0.112906 * ((blockWeight k : ℝ) / k) * ((A : ℝ) * Real.log A - A) := by
      have hA3 : (3 : ℝ) ≤ A := by exact_mod_cast (by omega : 3 ≤ A)
      have h1_lt : (1 : ℝ) < Real.log A := (Real.exp_lt_exp.mp (by linarith [Real.exp_one_lt_d9, Real.exp_log (by positivity : (0 : ℝ) < A)]))
      have hnn : 0 ≤ (A : ℝ) * Real.log A - A := by nlinarith only [h1_lt, hA_pos]
      nlinarith only [hw_r, hnn]
    have hk_r : (k : ℝ) ≤ 13 := by exact_mod_cast h13
    have hs_ge : 406 ≤ s := by rw [Real.le_sqrt' (by norm_num)]; exact_mod_cast (by omega : 406 ^ 2 ≤ A)
    have hq_ge : 20 ≤ q := by rw [Real.le_sqrt' (by norm_num)]; linarith only [hs_ge]
    have ⟨hs_A, hsl_A⟩ := hs_le_div 406 (by norm_num) hs_ge
    have hq_s : q ≤ s / 20 := (le_div_iff₀ (by norm_num)).mpr (by rw [← hq_sq]; exact mul_le_mul_of_nonneg_left hq_ge hq_nn)
    have hlog_gt : 11.98 < Real.log A := by
      have hpr : (2 : ℝ) ^ (17 : ℕ) * (5 / 4 : ℝ) ≤ A := by
        calc (2 : ℝ) ^ (17 : ℕ) * (5 / 4 : ℝ) ≤ ((163840 : ℕ) : ℝ) := by norm_num
          _ ≤ A := by exact_mod_cast (by omega : 163840 ≤ A)
      have h := hlog_pow_mul 17 (5 / 4 : ℝ) (by norm_num) hpr
      linarith only [h, hlog2_lo]
    have hA_gt : (165000 : ℝ) < A := by exact_mod_cast hA165
    have h1 : 0.84 * s * Real.log A ≤ (0.84 / 406) * ((A : ℝ) * Real.log A) := by nlinarith only [hsl_A]
    have h2 : 0.89 * s ≤ (0.89 / 406) * (A : ℝ) := by nlinarith only [hs_A]
    have h3 : 6 * (Real.log A) ^ 2 + 4 * Real.log A ≤ 6 * (0.072 * s + 3.8 * q + 51) + 4 * (4 * q / 15 + 7.1) := by
      nlinarith only [hlog_sq_le, hlogA_bound]
    have h5 : q ≤ (A : ℝ) / (20 * 406) := by linarith only [hs_A, hq_s]
    have hk_b : 1.11 * (k : ℝ) * k + 18.3 * k ≤ 1.11 * 13 * 13 + 18.3 * 13 := by nlinarith only [hk_r, hk_pos]
    have hnet : 0.06244 * ((A : ℝ) * Real.log A) ≤ 0.743 * (A : ℝ) + 830 := by
      linarith only [hcomb, h_lhs_ge, h1, h2, h3, hs_A, h5, hk_b]
    nlinarith only [hnet, hlog_gt, hA_gt]
  · -- k ≥ 16, A > 100000, k < 1.004 * log A / log 2
    have hw_r : (blockWeight k : ℝ) / k ≥ 5 / 8 := by
      rw [ge_iff_le, le_div_iff₀ hk_pos]
      have hk16 : (16 : ℝ) ≤ k := by exact_mod_cast h16
      have hm' : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
      rcases hm' with hm | hm | hm
      · have : 3 * (blockWeight k : ℝ) = 2 * k := by exact_mod_cast (blockWeight_eq_mod k).1 hm
        linarith only [this, hk16]
      · have h_eq : 3 * blockWeight k + 2 = 2 * k := by
          have := (blockWeight_eq_mod k).2.2 hm (by omega); omega
        have : 3 * (blockWeight k : ℝ) + 2 = 2 * k := by exact_mod_cast h_eq
        linarith only [this, hk16]
      · have h_eq : 3 * blockWeight k + 1 = 2 * k := by
          have := (blockWeight_eq_mod k).2.1 hm; omega
        have : 3 * (blockWeight k : ℝ) + 1 = 2 * k := by exact_mod_cast h_eq
        linarith only [this, hk16]
    have h_lhs_ge : 0.070566 * ((A : ℝ) * Real.log A - A) ≤
        0.112906 * ((blockWeight k : ℝ) / k) * ((A : ℝ) * Real.log A - A) := by
      have hA3 : (3 : ℝ) ≤ A := by exact_mod_cast (by omega : 3 ≤ A)
      have h1_lt : (1 : ℝ) < Real.log A := (Real.exp_lt_exp.mp (by linarith [Real.exp_one_lt_d9, Real.exp_log (by positivity : (0 : ℝ) < A)]))
      have hnn : 0 ≤ (A : ℝ) * Real.log A - A := by nlinarith only [h1_lt, hA_pos]
      nlinarith only [hw_r, hnn]
    have hk_le_145 : (k : ℝ) ≤ 1.45 * Real.log A := by
      have h1004 : 1.004 / Real.log 2 ≤ 1.45 := by rw [div_le_iff₀ (by linarith only [hlog2_lo])]; linarith only [hlog2_lo]
      calc (k : ℝ) ≤ 1.004 * (Real.log A / Real.log 2) := hk_log.le
        _ = (1.004 / Real.log 2) * Real.log A := by ring
        _ ≤ 1.45 * Real.log A := mul_le_mul_of_nonneg_right h1004 hlogA_nn
    have hk_sq_le : 1.11 * (k : ℝ) * k + 18.3 * k ≤ 2.4 * (Real.log A) ^ 2 + 27 * Real.log A := by
      nlinarith only [hk_le_145, hk_pos, hlogA_nn]
    have hs_ge : 316 ≤ s := by rw [Real.le_sqrt' (by norm_num)]; exact_mod_cast (by omega : 316 ^ 2 ≤ A)
    have hq_ge : 17 ≤ q := by rw [Real.le_sqrt' (by norm_num)]; linarith only [hs_ge]
    have ⟨hs_A, hsl_A⟩ := hs_le_div 316 (by norm_num) hs_ge
    have hq_s : q ≤ s / 17 := (le_div_iff₀ (by norm_num)).mpr (by rw [← hq_sq]; exact mul_le_mul_of_nonneg_left hq_ge hq_nn)
    have hlog_gt : 11.42 < Real.log A := by
      have hpr : (2 : ℝ) ^ (16 : ℕ) * (3 / 2 : ℝ) ≤ A := by
        calc (2 : ℝ) ^ (16 : ℕ) * (3 / 2 : ℝ) ≤ ((98304 : ℕ) : ℝ) := by norm_num
          _ ≤ A := by exact_mod_cast (by omega : 98304 ≤ A)
      have h := hlog_pow_mul 16 (3 / 2 : ℝ) (by norm_num) hpr
      linarith only [h, hlog2_lo]
    have hA_gt : (100000 : ℝ) < A := by exact_mod_cast hA100
    have h1 : 0.84 * s * Real.log A ≤ (0.84 / 316) * ((A : ℝ) * Real.log A) := by nlinarith only [hsl_A]
    have h2 : 0.89 * s ≤ (0.89 / 316) * (A : ℝ) := by nlinarith only [hs_A]
    have h3 : 8.4 * (Real.log A) ^ 2 + 31 * Real.log A ≤ 8.4 * (0.072 * s + 3.8 * q + 51) + 31 * (4 * q / 15 + 7.1) := by
      linarith only [hlog_sq_le, hlogA_bound]
    have h5 : q ≤ (A : ℝ) / (17 * 316) := by linarith only [hs_A, hq_s]
    have hnet : 0.06790 * ((A : ℝ) * Real.log A) ≤ 0.756 * (A : ℝ) + 1250 := by
      linarith only [hcomb, h_lhs_ge, hk_sq_le, h1, h2, h3, hs_A, h5]
    have hmul : 0.06790 * 11.42 * (A : ℝ) < 0.06790 * ((A : ℝ) * Real.log A) := by
      nlinarith only [hlog_gt, hA_pos]
    linarith only [hmul, hnet, hA_gt]

end SuranyiAsymptotic
