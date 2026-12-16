/-
  Surányi's conjecture (the two-factorial case of Erdős #373), in the normalised form
  `suranyi_complete`: ∀ A B C : ℕ, 2 ≤ A → A ≤ B → B + 2 ≤ C → A! * B! = C! → (A, B, C) = (6, 7, 10).
  Imports results from `OAI.NumberTheory.Beal` (openai/math, vendored under `OAI/`).
-/


module

public import OAI.NumberTheory.Beal.SpectralBound.Inequality
public import OAI.NumberTheory.Beal.Cyclic.DegreeSix
public import OAI.NumberTheory.Beal.Cyclic.DegreeSixBound
public import OAI.NumberTheory.Beal.Cyclic.Local
public import OAI.NumberTheory.Beal.Cyclic.Score
public import OAI.NumberTheory.Beal.Cyclic.Bridge
public import OAI.NumberTheory.Beal.Cyclic.LocalEstimate
public import OAI.NumberTheory.Beal.Cyclic.PrimeSum
public import OAI.NumberTheory.Beal.Jets.Peel
public import OAI.NumberTheory.Beal.Numerics
public import SuranyiProof.SuranyiAsymptotic
public import SuranyiProof.SieveK2
public import SuranyiProof.SieveK4
public import SuranyiProof.SieveMod0
public import SuranyiProof.SieveMod1
public import SuranyiProof.SieveMod2
public import Mathlib.Analysis.Convex.SpecificFunctions.Pow

@[expose] public section

namespace Suranyi

open Real OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic

/-! ## 1. Legendre `v₂` bounds on `k = C - B` -/

/-- AM-GM in `ℕ`: `2^n * n! ≤ (n + 1)^n` for all `n`. -/
private lemma two_pow_mul_factorial_le (n : ℕ) : 2 ^ n * n.factorial ≤ (n + 1) ^ n := by
  have hsq : (2 ^ n * n.factorial) ^ 2 ≤ ((n + 1) ^ n) ^ 2 := by
    calc (2 ^ n * n.factorial) ^ 2
        = 4 ^ n * (n.factorial * n.factorial) := by
          rw [mul_pow, ← pow_mul, mul_comm n 2, pow_mul 2 2 n, show 2 ^ 2 = 4 by norm_num, sq]
      _ = ∏ i ∈ Finset.range n, 4 * ((i + 1) * (n - i)) := by
          have h1 : n.factorial = ∏ i ∈ Finset.range n, (i + 1) := by
            induction n with
            | zero => simp
            | succ m ih => rw [Nat.factorial_succ, Finset.prod_range_succ, ih]; ring
          have h2 : n.factorial = ∏ i ∈ Finset.range n, (n - i) := by
            rw [h1, ← Finset.prod_range_reflect (fun i => i + 1) n]
            refine Finset.prod_congr rfl fun i hi => ?_
            have hi' : i < n := Finset.mem_range.mp hi
            omega
          conv_lhs => rhs; arg 1; rw [h1]
          conv_lhs => rhs; arg 2; rw [h2]
          have h4 : 4 ^ n = ∏ _i ∈ Finset.range n, 4 := by simp
          rw [h4, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      _ ≤ ∏ _i ∈ Finset.range n, (n + 1) ^ 2 := by
          refine Finset.prod_le_prod fun i hi => ?_
          have hi' : i < n := Finset.mem_range.mp hi
          have : (i + 1) + (n - i) = n + 1 := by omega
          nlinarith [sq_nonneg ((i + 1 : ℤ) - (n - i : ℤ))]
      _ = ((n + 1) ^ n) ^ 2 := by
          rw [Finset.prod_const, Finset.card_range, ← pow_mul, ← pow_mul, mul_comm 2 n]
  exact (Nat.pow_le_pow_iff_left (by norm_num : 2 ≠ 0)).mp hsq

/-- `v₂(A!)` vs `v₂(C!/B!)` gives `A ≤ (C - B) + Nat.log 2 B + (Nat.digits 2 A).sum`. -/
private lemma v2_suranyi_ineq {A B C : ℕ} (hA : 1 ≤ A) (hAB : A ≤ B) (hBC : B + 2 ≤ C)
    (hEq : A.factorial * B.factorial = C.factorial) :
    A ≤ (C - B) + Nat.log 2 B + (Nat.digits 2 A).sum := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hval : padicValNat 2 A.factorial + padicValNat 2 B.factorial = padicValNat 2 C.factorial := by
    rw [← padicValNat.mul (Nat.factorial_ne_zero A) (Nat.factorial_ne_zero B), hEq]
  have hleg : ∀ m : ℕ, padicValNat 2 m.factorial = m - (Nat.digits 2 m).sum := fun m => by
    have h := sub_one_mul_padicValNat_factorial (p := 2) m
    simpa only [Nat.reduceSub, one_mul] using h
  rw [hleg A, hleg B, hleg C] at hval
  have hC0 : C ≠ 0 := by omega
  have hnil : (Nat.digits 2 C) ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hC0
  have hsC : 1 ≤ (Nat.digits 2 C).sum := by
    exact List.sum_pos_iff_exists_pos_nat.mpr
      ⟨_, List.getLast_mem hnil, Nat.pos_of_ne_zero (Nat.getLast_digit_ne_zero 2 hC0)⟩
  have hsB : (Nat.digits 2 B).sum ≤ Nat.log 2 B + 1 := by
    have hle : ∀ d ∈ Nat.digits 2 B, d ≤ 1 := fun d hd =>
      Nat.lt_succ_iff.mp (Nat.digits_lt_base (by norm_num) hd)
    have hsum : (Nat.digits 2 B).sum ≤ (Nat.digits 2 B).length := by
      simpa using List.sum_le_sum (fun d hd => hle d hd)
    by_cases hB0 : B = 0
    · subst hB0; simp
    · rw [Nat.length_digits 2 B (by norm_num) hB0] at hsum; exact hsum
  have hsA : (Nat.digits 2 A).sum ≤ A := Nat.digit_sum_le 2 A
  have hsB_le : (Nat.digits 2 B).sum ≤ B := Nat.digit_sum_le 2 B
  have hsC_le : (Nat.digits 2 C).sum ≤ C := Nat.digit_sum_le 2 C
  omega

/-- `(B + k)! = B! * (B + 1) * ⋯ * (B + k)`. -/
private lemma factorial_add (B k : ℕ) :
    (B + k).factorial = B.factorial * ∏ i ∈ Finset.range k, (B + 1 + i) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← add_assoc, Nat.factorial_succ, Finset.prod_range_succ, ih]
    ring

private lemma succ_pow_le_factorial_of_mul {A B C : ℕ} (hBC : B ≤ C)
    (hEq : A.factorial * B.factorial = C.factorial) :
    (B + 1) ^ (C - B) ≤ A.factorial := by
  have hprod : C.factorial = B.factorial * ∏ i ∈ Finset.range (C - B), (B + 1 + i) := by
    nth_rw 1 [← Nat.add_sub_of_le hBC]
    exact factorial_add B (C - B)
  have hB0 : 0 < B.factorial := Nat.factorial_pos B
  have hAeq : A.factorial = ∏ i ∈ Finset.range (C - B), (B + 1 + i) := by
    rw [hprod, mul_comm A.factorial B.factorial] at hEq
    exact Nat.eq_of_mul_eq_mul_left hB0 hEq
  rw [hAeq]
  calc (B + 1) ^ (C - B)
      = ∏ _i ∈ Finset.range (C - B), (B + 1) := by rw [Finset.prod_const, Finset.card_range]
    _ ≤ ∏ i ∈ Finset.range (C - B), (B + 1 + i) := by
      refine Finset.prod_le_prod fun i _ => Nat.le_add_right _ _

/-- For a solution `A! * B! = C!` with `2 ≤ A ≤ B ≤ C - 2` and `700 ≤ A ≤ 100000`,
    `k = C - B ≤ 15`. (For `A > 100000`, `k_bound_of_v2_gt_100000` gives `k < 1.004 * log₂ A`.) -/
lemma k_bound_of_v2_le_100000 {A B C : ℕ} (hA : 700 ≤ A) (hA_le : A ≤ 100000)
    (hAB : A ≤ B) (hBC : B + 2 ≤ C) (hEq : A.factorial * B.factorial = C.factorial) :
    C - B ≤ 15 := by
  by_contra hk16
  push Not at hk16
  set k := C - B
  have hk_ge : 16 ≤ k := hk16
  have hv2 := v2_suranyi_ineq (by omega) hAB hBC hEq
  have hsA : (Nat.digits 2 A).sum ≤ 17 := by
    have hle : ∀ d ∈ Nat.digits 2 A, d ≤ 1 := fun d hd =>
      Nat.lt_succ_iff.mp (Nat.digits_lt_base (by norm_num) hd)
    have hsum : (Nat.digits 2 A).sum ≤ (Nat.digits 2 A).length := by
      simpa using List.sum_le_sum (fun d hd => hle d hd)
    rw [Nat.length_digits 2 A (by norm_num) (by omega)] at hsum
    have hlogA : Nat.log 2 A < 17 := by
      rw [Nat.log_lt_iff_lt_pow (by norm_num) (by omega)]
      omega
    omega
  have hlogB_lo : A ≤ k + Nat.log 2 B + 17 := by omega
  have hpow : (B + 1) ^ k ≤ A.factorial := succ_pow_le_factorial_of_mul (by omega) hEq
  have h2pow : 2 ^ A * (B + 1) ^ k ≤ (A + 1) ^ A :=
    (Nat.mul_le_mul_left (2 ^ A) hpow).trans (two_pow_mul_factorial_le A)
  -- Upper bound `(A + 1)^8 < 2^133` (since `A ≤ 100000`)
  have hA8 : (A + 1) ^ 8 < 2 ^ 133 := by
    have : A + 1 ≤ 100001 := by omega
    calc (A + 1) ^ 8 ≤ 100001 ^ 8 := Nat.pow_le_pow_left this 8
      _ < 2 ^ 133 := by norm_num
  -- First bound `k` from above: `2^A * (A + 1)^k ≤ (A + 1)^A` => `8*A < 133*(A - k)` => `133*k < 125*A`
  have hk_lt_A : k < A := by
    by_contra hkA
    push Not at hkA
    have h1 : (A + 1) ^ A ≤ (A + 1) ^ k := Nat.pow_le_pow_right (by omega) hkA
    have h2 : (A + 1) ^ k ≤ (B + 1) ^ k := Nat.pow_le_pow_left (by omega) k
    have h3 : 2 ^ A * (A + 1) ^ A ≤ 1 * (A + 1) ^ A := by
      rw [one_mul]
      exact (Nat.mul_le_mul_left (2 ^ A) (h1.trans h2)).trans h2pow
    have h2A : 2 ^ A ≤ 1 := Nat.le_of_mul_le_mul_right h3 (by positivity)
    have : 2 ≤ 2 ^ A := Nat.le_self_pow (by omega) 2
    omega
  have hk_hi : 133 * k < 125 * A := by
    have h1 : 2 ^ A * (A + 1) ^ k ≤ (A + 1) ^ A :=
      (Nat.mul_le_mul_left (2 ^ A) (Nat.pow_le_pow_left (by omega) k)).trans h2pow
    have h2 : 2 ^ A ≤ (A + 1) ^ (A - k) := by
      have hmul : 2 ^ A * (A + 1) ^ k ≤ (A + 1) ^ (A - k) * (A + 1) ^ k := by
        rwa [← pow_add, Nat.sub_add_cancel hk_lt_A.le]
      exact Nat.le_of_mul_le_mul_right hmul (by positivity)
    have h3 : (2 ^ 8) ^ A < (2 ^ 133) ^ (A - k) := by
      calc (2 ^ 8) ^ A = (2 ^ A) ^ 8 := by rw [← pow_mul, ← pow_mul, mul_comm]
        _ ≤ ((A + 1) ^ (A - k)) ^ 8 := Nat.pow_le_pow_left h2 8
        _ = ((A + 1) ^ 8) ^ (A - k) := by rw [← pow_mul, ← pow_mul, mul_comm]
        _ < (2 ^ 133) ^ (A - k) := Nat.pow_lt_pow_left hA8 (by omega)
    rw [← pow_mul, ← pow_mul] at h3
    have hlt : 8 * A < 133 * (A - k) := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp h3
    omega
  have hk0 : k ≠ 0 := by omega
  have hmain : 8 * k * (A - k - 17) < 125 * A := by
    have h2B : 2 ^ (Nat.log 2 B) ≤ B := Nat.pow_log_le_self 2 (by omega)
    have h1 : 2 ^ (A + k * Nat.log 2 B) < 2 ^ A * (B + 1) ^ k := by
      rw [pow_add, mul_comm k (Nat.log 2 B), pow_mul]
      exact Nat.mul_lt_mul_of_pos_left
        (Nat.pow_lt_pow_left (Nat.lt_succ_of_le h2B) hk0) (by positivity)
    have h2 : (2 ^ 8) ^ (A + k * Nat.log 2 B) < (2 ^ 133) ^ A := by
      calc (2 ^ 8) ^ (A + k * Nat.log 2 B)
          = (2 ^ (A + k * Nat.log 2 B)) ^ 8 := by rw [← pow_mul, ← pow_mul, mul_comm]
        _ < (2 ^ A * (B + 1) ^ k) ^ 8 := Nat.pow_lt_pow_left h1 (by norm_num)
        _ ≤ ((A + 1) ^ A) ^ 8 := Nat.pow_le_pow_left h2pow 8
        _ = ((A + 1) ^ 8) ^ A := by rw [← pow_mul, ← pow_mul, mul_comm]
        _ < (2 ^ 133) ^ A := Nat.pow_lt_pow_left hA8 (by omega)
    rw [← pow_mul, ← pow_mul] at h2
    have hlt : 8 * (A + k * Nat.log 2 B) < 133 * A :=
      (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp h2
    have hlogB_ge : A - k - 17 ≤ Nat.log 2 B := by omega
    have hmul : 8 * k * (A - k - 17) ≤ 8 * (k * Nat.log 2 B) := by
      rw [mul_assoc]
      exact Nat.mul_le_mul_left 8 (Nat.mul_le_mul_left k hlogB_ge)
    linarith
  by_cases hA_small : A < 1410
  · have hA_lt11 : (A + 1) ^ 8 < 2 ^ 84 :=
      (Nat.pow_le_pow_left (by omega : A + 1 ≤ 1410) 8).trans_lt (by norm_num)
    have h2B : 2 ^ (Nat.log 2 B) ≤ B := Nat.pow_log_le_self 2 (by omega)
    have h1 : 2 ^ (A + k * Nat.log 2 B) < 2 ^ A * (B + 1) ^ k := by
      rw [pow_add, mul_comm k (Nat.log 2 B), pow_mul]
      exact Nat.mul_lt_mul_of_pos_left
        (Nat.pow_lt_pow_left (Nat.lt_succ_of_le h2B) hk0) (by positivity)
    have h2 : (2 ^ 8) ^ (A + k * Nat.log 2 B) < (2 ^ 84) ^ A := by
      calc (2 ^ 8) ^ (A + k * Nat.log 2 B)
          = (2 ^ (A + k * Nat.log 2 B)) ^ 8 := by rw [← pow_mul, ← pow_mul, mul_comm]
        _ < (2 ^ A * (B + 1) ^ k) ^ 8 := Nat.pow_lt_pow_left h1 (by norm_num)
        _ ≤ ((A + 1) ^ A) ^ 8 := Nat.pow_le_pow_left h2pow 8
        _ = ((A + 1) ^ 8) ^ A := by rw [← pow_mul, ← pow_mul, mul_comm]
        _ < (2 ^ 84) ^ A := Nat.pow_lt_pow_left hA_lt11 (by omega)
    rw [← pow_mul, ← pow_mul] at h2
    have hlt : 8 * (A + k * Nat.log 2 B) < 84 * A :=
      (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp h2
    have hlogB_ge : A - k - 17 ≤ Nat.log 2 B := by omega
    have hmul : 8 * k * (A - k - 17) ≤ 8 * (k * Nat.log 2 B) := by
      rw [mul_assoc]
      exact Nat.mul_le_mul_left 8 (Nat.mul_le_mul_left k hlogB_ge)
    have hmain2 : 8 * k * (A - k - 17) < 76 * A := by linarith
    have hk_hi2 : 84 * k < 76 * A := by
      have h1' : 2 ^ A * (A + 1) ^ k ≤ (A + 1) ^ A :=
        (Nat.mul_le_mul_left (2 ^ A) (Nat.pow_le_pow_left (by omega) k)).trans h2pow
      have h2' : 2 ^ A ≤ (A + 1) ^ (A - k) := by
        have hmul' : 2 ^ A * (A + 1) ^ k ≤ (A + 1) ^ (A - k) * (A + 1) ^ k := by
          rwa [← pow_add, Nat.sub_add_cancel hk_lt_A.le]
        exact Nat.le_of_mul_le_mul_right hmul' (by positivity)
      have h3' : (2 ^ 8) ^ A < (2 ^ 84) ^ (A - k) := by
        calc (2 ^ 8) ^ A = (2 ^ A) ^ 8 := by rw [← pow_mul, ← pow_mul, mul_comm]
          _ ≤ ((A + 1) ^ (A - k)) ^ 8 := Nat.pow_le_pow_left h2' 8
          _ = ((A + 1) ^ 8) ^ (A - k) := by rw [← pow_mul, ← pow_mul, mul_comm]
          _ < (2 ^ 84) ^ (A - k) := Nat.pow_lt_pow_left hA_lt11 (by omega)
      rw [← pow_mul, ← pow_mul] at h3'
      have hlt' : 8 * A < 84 * (A - k) := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp h3'
      omega
    have hk_bound1 : k ≤ A := hk_lt_A.le
    have hk_bound2 : 17 ≤ A - k := by omega
    zify at hk_ge hA hk_hi2 hmain2
    rw [Nat.cast_sub hk_bound2, Nat.cast_sub hk_bound1] at hmain2
    have hconv : (0 : ℤ) ≤ ((k : ℤ) - 16) * (76 * (A : ℤ) - 84 * (k : ℤ)) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith [hconv]
  · have hk_bound1 : k ≤ A := hk_lt_A.le
    have hk_bound2 : 17 ≤ A - k := by omega
    zify at hk_ge hA_small hk_hi hmain
    rw [Nat.cast_sub hk_bound2, Nat.cast_sub hk_bound1] at hmain
    have hconv : (0 : ℤ) ≤ ((k : ℤ) - 16) * (125 * (A : ℤ) - 133 * (k : ℤ)) :=
      mul_nonneg (by linarith) (by linarith)
    have hlin : (0 : ℤ) ≤ (64 * (A : ℤ) - 35112) * ((k : ℤ) - 16) :=
      mul_nonneg (by linarith) (by linarith)
    ring_nf at hconv hlin hmain
    linarith [hconv, hlin]

private lemma pow_four_lt_two_pow {m : ℕ} (hm : 17 ≤ m) : m ^ 4 < 2 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have h1 : (k + 1) ^ 4 < 2 * k ^ 4 := by
      have : (k : ℤ) ≥ 17 := by omega
      zify
      nlinarith [sq_nonneg ((k : ℤ) - 17)]
    calc (k + 1) ^ 4 < 2 * k ^ 4 := h1
      _ < 2 * 2 ^ k := by omega
      _ = 2 ^ (k + 1) := by rw [pow_succ']

lemma k_bound_of_v2_gt_100000 {A B C : ℕ} (hA : 100000 < A)
    (hAB : A ≤ B) (hBC : B + 2 ≤ C) (hEq : A.factorial * B.factorial = C.factorial) :
    ((C - B : ℕ) : ℝ) < 1.004 * (Real.log A / Real.log 2) := by
  by_contra hk_ge
  push Not at hk_ge
  set k := C - B
  have hk_pos : 0 < k := by omega
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  set L₀ : ℝ := Real.log A / Real.log 2
  set L : ℝ := Real.log ((A : ℝ) + 1) / Real.log 2
  have hL₀_gt : 16.6 < L₀ := by
    have h2 : (2 : ℝ) ^ (16.6 : ℝ) < A := by
      have h1 : (2 : ℝ) ^ (16.6 : ℝ) < (2 : ℝ) ^ (16.61 : ℝ) := by
        apply Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
      have h2' : (2 : ℝ) ^ (16.6 : ℝ) < 100000 := by
        have h10 : ((2 : ℝ) ^ (16.6 : ℝ)) ^ (5 : ℕ) = (2 : ℝ) ^ (83 : ℕ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
          norm_num
        have hlt : ((2 : ℝ) ^ (16.6 : ℝ)) ^ (5 : ℕ) < (100000 : ℝ) ^ (5 : ℕ) := by
          rw [h10]; norm_num
        exact lt_of_pow_lt_pow_left₀ 5 (by norm_num) hlt
      exact h2'.trans (by exact_mod_cast hA)
    rw [lt_div_iff₀ hlog2_pos]
    have hlog := Real.log_lt_log (by positivity) h2
    rwa [Real.log_rpow (by norm_num)] at hlog
  have hL_lt : L < L₀ + 0.00002 := by
    have h1 : Real.log ((A : ℝ) + 1) - Real.log A = Real.log (1 + 1 / (A : ℝ)) := by
      rw [← Real.log_div (by positivity) (by positivity)]
      congr 1; field_simp
    have h2 : Real.log (1 + 1 / (A : ℝ)) ≤ 1 / (A : ℝ) := by
      linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + 1 / (A : ℝ) by positivity)]
    have h3 : 1 / (A : ℝ) < 0.00001 := by
      rw [div_lt_iff₀ (by positivity)]
      have : (100000 : ℝ) < A := by exact_mod_cast hA
      linarith
    have h4 : 0.00001 < 0.00002 * Real.log 2 := by
      have : 0.69 < Real.log 2 := by linarith [Real.log_two_gt_d9]
      linarith
    have hsub : L - L₀ = Real.log (1 + 1 / (A : ℝ)) / Real.log 2 := by
      dsimp [L, L₀]; rw [← sub_div, h1]
    rw [← sub_lt_iff_lt_add', hsub, div_lt_iff₀ hlog2_pos]
    linarith
  have hL_gt : 16.6 < L := by
    have : L₀ < L := by
      dsimp [L, L₀]
      gcongr; linarith
    linarith
  have hpow : (B + 1) ^ k ≤ A.factorial := succ_pow_le_factorial_of_mul (by omega) hEq
  have h2pow : 2 ^ A * (B + 1) ^ k ≤ (A + 1) ^ A :=
    (Nat.mul_le_mul_left (2 ^ A) hpow).trans (two_pow_mul_factorial_le A)
  have hk_lt_A : k < A := by
    by_contra hkA
    push Not at hkA
    have h1 : (A + 1) ^ A ≤ (A + 1) ^ k := Nat.pow_le_pow_right (by omega) hkA
    have h2 : (A + 1) ^ k ≤ (B + 1) ^ k := Nat.pow_le_pow_left (by omega) k
    have h3 : 2 ^ A * (A + 1) ^ A ≤ 1 * (A + 1) ^ A := by
      rw [one_mul]
      exact (Nat.mul_le_mul_left (2 ^ A) (h1.trans h2)).trans h2pow
    have h2A : 2 ^ A ≤ 1 := Nat.le_of_mul_le_mul_right h3 (by positivity)
    have : 2 ≤ 2 ^ A := Nat.le_self_pow (by omega) 2
    omega
  -- `k ≤ A - A / L`
  have hk_upper : (k : ℝ) ≤ (A : ℝ) - (A : ℝ) / L := by
    have h1 : 2 ^ A * (A + 1) ^ k ≤ (A + 1) ^ A :=
      (Nat.mul_le_mul_left (2 ^ A) (Nat.pow_le_pow_left (by omega) k)).trans h2pow
    have h1r : ((2 : ℝ) ^ A) * ((A : ℝ) + 1) ^ k ≤ ((A : ℝ) + 1) ^ A := by exact_mod_cast h1
    have hlog := Real.log_le_log (by positivity) h1r
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow] at hlog
    have hdiv : (A : ℝ) + (k : ℝ) * L ≤ (A : ℝ) * L := by
      have h' := div_le_div_of_nonneg_right hlog hlog2_pos.le
      simp only [L, add_div, mul_div_assoc, div_self hlog2_pos.ne', mul_one] at h' ⊢
      exact h'
    have hdiv2 : (A : ℝ) / L ≤ (A : ℝ) - (k : ℝ) := (div_le_iff₀ (by linarith)).mpr (by linarith)
    linarith
  -- `k * (A - k - L₀ - 1) < A * (L - 1)`
  have hmain : (k : ℝ) * ((A : ℝ) - (k : ℝ) - L₀ - 1) < (A : ℝ) * (L - 1) := by
    have hv2 := v2_suranyi_ineq (by omega) hAB hBC hEq
    have hsA : ((Nat.digits 2 A).sum : ℝ) ≤ L₀ + 1 := by
      have hle : ∀ d ∈ Nat.digits 2 A, d ≤ 1 := fun d hd =>
        Nat.lt_succ_iff.mp (Nat.digits_lt_base (by norm_num) hd)
      have hsum : (Nat.digits 2 A).sum ≤ (Nat.digits 2 A).length := by
        simpa using List.sum_le_sum (fun d hd => hle d hd)
      rw [Nat.length_digits 2 A (by norm_num) (by omega)] at hsum
      have h2m : (2 : ℝ) ^ (Nat.log 2 A) ≤ A := by
        exact_mod_cast Nat.pow_log_le_self 2 (by omega)
      have hlog_le : (Nat.log 2 A : ℝ) ≤ L₀ := by
        rw [le_div_iff₀ hlog2_pos]
        have := Real.log_le_log (by positivity) h2m
        rwa [Real.log_pow] at this
      have hsumr : ((Nat.digits 2 A).sum : ℝ) ≤ (Nat.log 2 A : ℝ) + 1 := by exact_mod_cast hsum
      linarith
    have h2B : 2 ^ (Nat.log 2 B) ≤ B := Nat.pow_log_le_self 2 (by omega)
    have h1 : 2 ^ (A + k * Nat.log 2 B) < 2 ^ A * (B + 1) ^ k := by
      rw [pow_add, mul_comm k (Nat.log 2 B), pow_mul]
      exact Nat.mul_lt_mul_of_pos_left
        (Nat.pow_lt_pow_left (Nat.lt_succ_of_le h2B) hk_pos.ne') (by positivity)
    have hlt_nat : 2 ^ (A + k * Nat.log 2 B) < (A + 1) ^ A := h1.trans_le h2pow
    have hlt_r : ((2 : ℝ) ^ (A + k * Nat.log 2 B)) < ((A : ℝ) + 1) ^ A := by exact_mod_cast hlt_nat
    have hlog := Real.log_lt_log (by positivity) hlt_r
    rw [Real.log_pow, Real.log_pow] at hlog
    have hdiv : (A : ℝ) + (k : ℝ) * (Nat.log 2 B : ℝ) < (A : ℝ) * L := by
      have h' := div_lt_div_of_pos_right hlog hlog2_pos
      simp only [mul_div_assoc, div_self hlog2_pos.ne', mul_one] at h'
      push_cast at h'
      exact h'
    have hv2r : (A : ℝ) ≤ (k : ℝ) + (Nat.log 2 B : ℝ) + ((Nat.digits 2 A).sum : ℝ) := by
      exact_mod_cast hv2
    have hlogB_ge : (A : ℝ) - (k : ℝ) - L₀ - 1 ≤ (Nat.log 2 B : ℝ) := by linarith
    have hmul : (k : ℝ) * ((A : ℝ) - (k : ℝ) - L₀ - 1) ≤ (k : ℝ) * (Nat.log 2 B : ℝ) :=
      mul_le_mul_of_nonneg_left hlogB_ge (by positivity)
    linarith
  -- Bound `L₀^2 < 0.007 * A`
  have hL₀_sq : L₀ ^ 2 < 0.007 * (A : ℝ) := by
    by_cases hm : Nat.log 2 A < 26
    · have hL₀_lt : L₀ < 26 := by
        have hlt : A < 2 ^ 26 := (Nat.log_lt_iff_lt_pow (by norm_num) (by omega)).mp hm
        have hltr : (A : ℝ) < (2 : ℝ) ^ (26 : ℕ) := by exact_mod_cast hlt
        rw [div_lt_iff₀ hlog2_pos]
        have := Real.log_lt_log (by positivity) hltr
        rwa [Real.log_pow] at this
      have hAr : (100000 : ℝ) < A := by exact_mod_cast hA
      nlinarith
    · push Not at hm
      set m := Nat.log 2 A
      have hm4 : (m + 1) ^ 4 < 2 ^ (m + 1) := pow_four_lt_two_pow (by omega)
      have h2m : 2 ^ m ≤ A := Nat.pow_log_le_self 2 (by omega)
      have hm4A : ((m + 1 : ℝ)) ^ 4 < 2 * (A : ℝ) := by
        have : (m + 1) ^ 4 < 2 * A := hm4.trans_le (by rw [pow_succ']; omega)
        exact_mod_cast this
      have hL₀_lt : L₀ < (m : ℝ) + 1 := by
        have hlt : A < 2 ^ (m + 1) := Nat.lt_pow_succ_log_self (by norm_num) A
        have hltr : (A : ℝ) < (2 : ℝ) ^ (m + 1) := by exact_mod_cast hlt
        rw [div_lt_iff₀ hlog2_pos]
        have := Real.log_lt_log (by positivity) hltr
        simpa [Real.log_pow] using this
      have hpow4 : L₀ ^ 4 < 2 * (A : ℝ) := by
        calc L₀ ^ 4 < ((m : ℝ) + 1) ^ 4 := by gcongr
          _ < 2 * (A : ℝ) := hm4A
      have hL₀_ge26 : (26 : ℝ) ≤ L₀ := by
        have h2m' : (2 : ℝ) ^ (26 : ℕ) ≤ A := by
          exact_mod_cast (Nat.pow_le_pow_right (by norm_num : 0 < 2) hm).trans h2m
        rw [le_div_iff₀ hlog2_pos]
        have := Real.log_le_log (by positivity) h2m'
        rwa [Real.log_pow] at this
      nlinarith [sq_nonneg L₀, show (26 : ℝ) ^ 2 ≤ L₀ ^ 2 by nlinarith]
  -- Combine `hconv : 0 ≤ (k - 1.004 * L₀) * (A - A / L - k)` with `hmain`!
  have hL_pos : 0 < L := by linarith
  have hconv : (0 : ℝ) ≤ ((k : ℝ) - 1.004 * L₀) * ((A : ℝ) - (A : ℝ) / L - (k : ℝ)) :=
    mul_nonneg (by linarith) (by linarith)
  have hA_gt : (100000 : ℝ) < A := by exact_mod_cast hA
  have hdiff1 : (0 : ℝ) ≤ ((A : ℝ) / L - 2.004 * L₀ - 1) * ((k : ℝ) - 1.004 * L₀) := by
    refine mul_nonneg ?_ (by linarith)
    have hdiv_lt : (2.004 * L₀ + 1) * L < (A : ℝ) := by
      have : 16.6 * L₀ < 0.007 * (A : ℝ) := by nlinarith
      nlinarith [hL_lt, hL₀_sq]
    have : 2.004 * L₀ + 1 ≤ (A : ℝ) / L := (le_div_iff₀ hL_pos).mpr hdiv_lt.le
    linarith
  have hmul_L := mul_nonneg hL_pos.le hconv
  have hmain_L := mul_lt_mul_of_pos_left hmain hL_pos
  have hdiff_L := mul_nonneg hL_pos.le hdiff1
  field_simp [hL_pos.ne'] at hmul_L hdiff_L
  ring_nf at hmul_L hmain_L hdiff_L
  nlinarith [hL_lt, hL₀_gt, hL₀_sq]

/-! ## 2. Degree-six block bound for coprime `1 + B = C` (from `OAI.NumberTheory.Beal`) -/

open Shape Real

private noncomputable def w_two (p : Nat.Primes) : ℝ := if p.val = 2 then 1 else 0
private noncomputable def cap_two (p : Nat.Primes) : ℝ := 2 / 3 * w_two p

private lemma v_two (p : Nat.Primes) : VExact p.val ((2 : ℕ) : PadicAlgCl p.val) (w_two p) :=
  VExact.prime Nat.prime_two

private lemma w_two_bounds (p : Nat.Primes) : 0 ≤ w_two p ∧ w_two p ≤ 1 := by
  unfold w_two; split <;> norm_num

set_option maxHeartbeats 800000 in
private lemma score_low_short (m : ℕ) (hm3 : 3 ≤ m) (hm26 : m ≤ 26) :
    0.31718 * (m : ℝ) - SuranyiAsymptotic.lowDeficitT m ≤
      Shape.score (361 / 100) (Shape.hex.weightLog true) ((m : ℝ) / 2) ((m : ℝ) / 2 - 1) := by
  interval_cases m <;>
    simp only [SuranyiAsymptotic.lowDeficitT, SuranyiAsymptotic.lowDeficitTQ,
      Shape.score, Shape.weightLog] <;>
    norm_num <;> beal_num

set_option maxHeartbeats 800000 in
private lemma score_low_long (m : ℕ) (hm3 : 3 ≤ m) (hm26 : m ≤ 26) :
    0.14899 * (m : ℝ) - SuranyiAsymptotic.lowDeficitF m ≤
      Shape.score (361 / 100) (Shape.hex.weightLog false) ((m : ℝ) / 2) ((m : ℝ) / 2 - 1) := by
  interval_cases m <;>
    simp only [SuranyiAsymptotic.lowDeficitF, SuranyiAsymptotic.lowDeficitFQ,
      Shape.score, Shape.weightLog] <;>
    norm_num <;> beal_num

private lemma score_27_short :
    2 * (0.31718 : ℝ) ≤ Shape.score (361 / 100) (Shape.hex.weightLog true) 1 (1 - 2 / 27) := by
  simp only [Shape.score, Shape.weightLog]; norm_num; beal_num

private lemma score_27_long :
    2 * (0.14899 : ℝ) ≤ Shape.score (361 / 100) (Shape.hex.weightLog false) 1 (1 - 2 / 27) := by
  simp only [Shape.score, Shape.weightLog]; norm_num; beal_num

private lemma score_p3_mid_short :
    (0.614 : ℝ) ≤ Shape.score (361 / 100) (Shape.hex.weightLog true) 1 (9 / 11) := by
  simp only [Shape.score, Shape.weightLog]; norm_num; beal_num

private lemma score_p3_mid_long :
    (0.283 : ℝ) ≤ Shape.score (361 / 100) (Shape.hex.weightLog false) 1 (9 / 11) := by
  simp only [Shape.score, Shape.weightLog]; norm_num; beal_num

private lemma local_piecewise_active {p : Nat.Primes} {s : Bool} {m : ℕ} {r t : PadicAlgCl p.val}
    (hp3 : p.val ≠ 3) (hm : 1 ≤ m)
    (h : JBound (r / t - Shape.ε s) ((m : ℝ) / 2) ((m : ℝ) / 2 - 1))
    (hr : VExact p.val r 0) (ht : VExact p.val t 0) :
    Shape.Local Shape.hex p (361 / 100) (r / t)
      ((if s then (0.31718 : ℝ) else 0.14899) * m -
        (if s then SuranyiAsymptotic.lowDeficitT m else SuranyiAsymptotic.lowDeficitF m)) ∧
    Shape.hex.padMin r t ≤ cap_two p := by
  rw [Shape.padMin, hr.padVal, ht.padVal, min_self, mul_zero]
  refine ⟨?_, mul_nonneg (by norm_num) (w_two_bounds p).1⟩
  have hwild : Shape.hex.wild p.val = 0 := by simp [Shape.wild, Shape.n, hp3]
  have hvd : Shape.hex.vd p.val = 0 := by simp [Shape.vd, hwild]
  have hvf : Shape.hex.vf p.val s = 0 := by cases s <;> simp [Shape.vf, hvd]
  have hdepth : Shape.hex.depth p.val s ((m : ℝ) / 2) = (m : ℝ) / 2 := by
    simp [Shape.depth, hwild, hvd, hvf]
  have ha : Shape.hex.vd p.val < (m : ℝ) / 2 - Shape.hex.wild p.val := by
    rw [hvd, hwild, sub_zero]; positivity
  by_cases hm2 : m ≤ 2
  · refine .light s h ha ?_
    rw [hvf, hdepth, mul_zero, zero_add]
    interval_cases m <;> cases s <;>
      simp [SuranyiAsymptotic.lowDeficitT, SuranyiAsymptotic.lowDeficitTQ,
        SuranyiAsymptotic.lowDeficitF, SuranyiAsymptotic.lowDeficitFQ] <;> norm_num
  · push Not at hm2
    by_cases hm26 : m ≤ 26
    · have hd1 : (m : ℝ) / 2 - 1 ≤ Shape.hex.depth p.val s ((m : ℝ) / 2) - 1 := by rw [hdepth]
      have hd0 : (0 : ℝ) ≤ (m : ℝ) / 2 - 1 := by
        have h3 : (3 : ℝ) ≤ m := by exact_mod_cast hm2
        linarith
      refine .active s ((m : ℝ) / 2) ((m : ℝ) / 2 - 1) h ha hdepth.symm.le hd1 hd0 (by linarith) ?_
      rw [hvf, mul_zero, zero_add]
      cases s
      · simpa using score_low_long m (by omega) hm26
      · simpa using score_low_short m (by omega) hm26
    · push Not at hm26
      have hm27 : 27 ≤ m := by omega
      let d : ℝ := 1 - 2 / 27
      have hd0 : 0 ≤ d := by norm_num [d]
      have hd1 : d ≤ 1 := by norm_num [d]
      have hsc : 2 * (if s then (0.31718 : ℝ) else 0.14899) ≤
          Shape.score (361 / 100) (Shape.hex.weightLog s) 1 d := by
        cases s
        · simpa [d] using score_27_long
        · simpa [d] using score_27_short
      have hsc' : (if s then (0.31718 : ℝ) else 0.14899) * m ≤
          Shape.score (361 / 100) (Shape.hex.weightLog s) ((m : ℝ) / 2) (((m : ℝ) / 2) * d) := by
        rw [Shape.score_scale_one _ _ _ (by positivity)]
        calc (if s then (0.31718 : ℝ) else 0.14899) * m
            = ((m : ℝ) / 2) * (2 * (if s then (0.31718 : ℝ) else 0.14899)) := by ring
          _ ≤ ((m : ℝ) / 2) * Shape.score (361 / 100) (Shape.hex.weightLog s) 1 d := by
            gcongr
      have hld : (if s then SuranyiAsymptotic.lowDeficitT m else SuranyiAsymptotic.lowDeficitF m) = 0 := by
        cases s
        · exact SuranyiAsymptotic.lowDeficitF_of_ge hm27
        · exact SuranyiAsymptotic.lowDeficitT_of_ge hm27
      rw [hld, sub_zero]
      refine .active s ((m : ℝ) / 2) (((m : ℝ) / 2) * d) h ha hdepth.symm.le ?_
        (by positivity) (mul_le_of_le_one_right (by positivity) hd1) ?_
      · rw [hdepth]
        have : (27 : ℝ) ≤ m := by exact_mod_cast hm27
        dsimp [d]; linarith
      · rw [hvf, mul_zero, zero_add]; exact hsc'

private lemma local_piecewise_p3_mid {p : Nat.Primes} {s : Bool} {m : ℕ} {r t : PadicAlgCl p.val}
    (hp3 : p.val = 3) (hm1 : 11 ≤ m) (hm2 : m ≤ 26)
    (h : JBound (r / t - Shape.ε s) ((m : ℝ) / 2) ((m : ℝ) / 2 - 1))
    (hr : VExact p.val r 0) (ht : VExact p.val t 0) :
    Shape.Local Shape.hex p (361 / 100) (r / t)
      ((if s then (0.31718 : ℝ) else 0.14899) * m - Shape.hex.vd p.val - 1.5) ∧
    Shape.hex.padMin r t ≤ cap_two p := by
  rw [Shape.padMin, hr.padVal, ht.padVal, min_self, mul_zero]
  refine ⟨?_, mul_nonneg (by norm_num) (w_two_bounds p).1⟩
  have hwild : Shape.hex.wild p.val = 1 := by simp [Shape.wild, Shape.n, hp3]
  have hvd : Shape.hex.vd p.val = 1 / 2 := by simp [Shape.vd, hwild]
  have hvf : Shape.hex.vf p.val s = if s then 1 / 2 else 0 := by
    cases s <;> simp [Shape.vf, hvd]
  let δ : ℝ := 1 / 2 + 2 * Shape.hex.vf p.val s
  have hdepth : Shape.hex.depth p.val s ((m : ℝ) / 2) = (m : ℝ) / 2 - δ := by
    rw [Shape.depth, hwild, hvd]; dsimp [δ]; ring
  have ha : Shape.hex.vd p.val < (m : ℝ) / 2 - Shape.hex.wild p.val := by
    rw [hvd, hwild]
    have : (11 : ℝ) ≤ m := by exact_mod_cast hm1
    linarith
  let d : ℝ := 9 / 11
  let j : ℝ := if s then 0.614 else 0.283
  let t' : ℝ := (m : ℝ) / 2 - δ / d
  have hm11 : (11 : ℝ) ≤ m := by exact_mod_cast hm1
  have hm26 : (m : ℝ) ≤ 26 := by exact_mod_cast hm2
  have hd_eq : d = 9 / 11 := rfl
  have ht0 : 0 ≤ t' := by dsimp [t', δ]; rw [hd_eq, hvf]; cases s <;> norm_num <;> linarith
  have hc : t' ≤ Shape.hex.depth p.val s ((m : ℝ) / 2) := by
    rw [hdepth]; dsimp [t', δ]; rw [hd_eq, hvf]; cases s <;> norm_num <;> linarith
  have hd : t' * d ≤ Shape.hex.depth p.val s ((m : ℝ) / 2) - 1 := by
    rw [hdepth]; dsimp [t']; rw [hd_eq]; linarith
  have hj : j ≤ Shape.score (361 / 100) (Shape.hex.weightLog s) 1 d := by
    cases s
    · simpa [j, d] using score_p3_mid_long
    · simpa [j, d] using score_p3_mid_short
  have hg : (if s then (0.31718 : ℝ) else 0.14899) * m - Shape.hex.vd p.val - 1.5 ≤
      2 * Shape.hex.vf p.val s + t' * j := by
    rw [hvd]; dsimp [t', δ, j]; rw [hvf, hd_eq]
    cases s <;> simp only [ite_true, Bool.false_eq_true, ite_false] <;> norm_num <;> linarith
  exact Shape.Local.scaled s t' d j h ha ht0 (by norm_num [d]) (by norm_num [d]) hc hd hj hg

private lemma local_piecewise_p3_large {p : Nat.Primes} {s : Bool} {m : ℕ} {r t : PadicAlgCl p.val}
    (hp3 : p.val = 3) (hm : 27 ≤ m)
    (h : JBound (r / t - Shape.ε s) ((m : ℝ) / 2) ((m : ℝ) / 2 - 1))
    (hr : VExact p.val r 0) (ht : VExact p.val t 0) :
    Shape.Local Shape.hex p (361 / 100) (r / t)
      ((if s then (0.31718 : ℝ) else 0.14899) * m - Shape.hex.vd p.val - 1.5) ∧
    Shape.hex.padMin r t ≤ cap_two p := by
  rw [Shape.padMin, hr.padVal, ht.padVal, min_self, mul_zero]
  refine ⟨?_, mul_nonneg (by norm_num) (w_two_bounds p).1⟩
  have hwild : Shape.hex.wild p.val = 1 := by simp [Shape.wild, Shape.n, hp3]
  have hvd : Shape.hex.vd p.val = 1 / 2 := by simp [Shape.vd, hwild]
  have hvf : Shape.hex.vf p.val s = if s then 1 / 2 else 0 := by
    cases s <;> simp [Shape.vf, hvd]
  let δ : ℝ := 1 / 2 + 2 * Shape.hex.vf p.val s
  have hdepth : Shape.hex.depth p.val s ((m : ℝ) / 2) = (m : ℝ) / 2 - δ := by
    rw [Shape.depth, hwild, hvd]; dsimp [δ]; ring
  have ha : Shape.hex.vd p.val < (m : ℝ) / 2 - Shape.hex.wild p.val := by
    rw [hvd, hwild]
    have : (27 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  let d : ℝ := 1 - 2 / 27
  let j : ℝ := 2 * (if s then (0.31718 : ℝ) else 0.14899)
  let t' : ℝ := (m : ℝ) / 2 - δ / d
  have hm27 : (27 : ℝ) ≤ m := by exact_mod_cast hm
  have hd_eq : d = 25 / 27 := by norm_num [d]
  have ht0 : 0 ≤ t' := by dsimp [t', δ]; rw [hd_eq, hvf]; cases s <;> norm_num <;> linarith
  have hc : t' ≤ Shape.hex.depth p.val s ((m : ℝ) / 2) := by
    rw [hdepth]; dsimp [t', δ]; rw [hd_eq, hvf]; cases s <;> norm_num <;> linarith
  have hd : t' * d ≤ Shape.hex.depth p.val s ((m : ℝ) / 2) - 1 := by
    rw [hdepth]; dsimp [t']; rw [hd_eq]; linarith
  have hj : j ≤ Shape.score (361 / 100) (Shape.hex.weightLog s) 1 d := by
    cases s
    · simpa [j, d] using score_27_long
    · simpa [j, d] using score_27_short
  have hg : (if s then (0.31718 : ℝ) else 0.14899) * m - Shape.hex.vd p.val - 1.5 ≤
      2 * Shape.hex.vf p.val s + t' * j := by
    rw [hvd]; dsimp [t', δ, j]; rw [hvf, hd_eq]
    cases s <;> simp only [ite_true, Bool.false_eq_true, ite_false] <;> norm_num <;> linarith
  exact Shape.Local.scaled s t' d j h ha ht0 (by norm_num [d]) (by norm_num [d]) hc hd hj hg

private lemma deg6_unit_factors {p : Nat.Primes} {x y : PadicAlgCl p.val}
    (h : VExact p.val (x * y) 0) (hx : VBound p.val x 0) (hy : VBound p.val y 0) :
    VExact p.val x 0 ∧ VExact p.val y 0 := by
  simp [VExact, VBound] at *
  exact ⟨hx.antisymm (h ▸ mul_le_of_le_one_right (norm_nonneg _) hy),
    hy.antisymm (h ▸ mul_le_of_le_one_left (norm_nonneg _) hx)⟩

private lemma deg6_int_exact (p : Nat.Primes) {N : ℕ} (hN : 0 < N) :
    JExact (N : PadicAlgCl p.val) (N.factorization p.val) ((N.factorization p.val : ℝ) - 1) := by
  rw [Nat.factorization_def _ p.property]
  simpa using JExact.intCast (p := p.val) (n := (N : ℤ)) (Int.ofNat_ne_zero.mpr hN.ne')

private lemma deg6_input_val {p : Nat.Primes} {N : ℕ} {x : PadicAlgCl p.val}
    (hN : 0 < N) (hx : x ^ 2 = (N : PadicAlgCl p.val)) :
    JExact x ((N.factorization p.val : ℝ) / 2)
      ((N.factorization p.val : ℝ) / 2 - 1 - w_two p) ∧ VBound p.val x 0 := by
  have hh := deg6_int_exact p hN
  rw [← hx] at hh
  have hpow := hh.of_pow (v_two p)
  simp only [Nat.cast_ofNat] at hpow
  refine ⟨hpow, hpow.val.bound.mono (by positivity)⟩

private lemma deg6_input_zero {p : Nat.Primes} {N : ℕ} {x : PadicAlgCl p.val}
    (hN : 0 < N) (hp : ¬ p.val ∣ N) (hx : x ^ 2 = (N : PadicAlgCl p.val)) :
    JExact x 0 (-w_two p) := by
  have hh := deg6_int_exact p hN
  rw [← hx, Nat.factorization_eq_zero_of_not_dvd hp, Nat.cast_zero] at hh
  have hpow := hh.of_pow (v_two p)
  have hu : JExact (x ^ 2) 0 (0 - 0) := by
    rw [hx] at hh ⊢
    rw [sub_zero]
    have hxv : VExact p.val (x ^ 2) 0 := by simpa [zero_div] using hpow.val.pow 2
    rw [hx] at hxv
    exact (JBound.intCast (p := p.val) (N : ℤ)).exact hxv
  have hpow0 := hu.of_pow (v_two p)
  simpa only [Nat.cast_ofNat, zero_div, zero_sub, sub_zero] using hpow0

private lemma deg6_two_div {p : Nat.Primes} {N : ℕ} {x y : PadicAlgCl p.val}
    (hx_ex : JExact x ((N.factorization p.val : ℝ) / 2)
      ((N.factorization p.val : ℝ) / 2 - 1 - w_two p))
    (hy : JExact y 0 (-1 / 2 - w_two p)) :
    JBound (2 * x / y) ((N.factorization p.val : ℝ) / 2)
      ((N.factorization p.val : ℝ) / 2 - 1) := by
  have h₂ := (JBound.natCast (p := p.val) 2).exact (v_two p)
  rw [Nat.cast_ofNat] at h₂
  have hw := w_two_bounds p
  apply ((h₂.mul hx_ex).div hy).bound.mono (by linarith)
  simp only [neg_zero, zero_add]
  exact le_min (by linarith) (le_min (by linarith) (by linarith))

private lemma deg6_arch {B C : ℕ} (hB : 0 < B) (hC : 0 < C) (hBC : 1 + B = C)
    {x y : ℂ} (hx : x ^ 2 = (B : ℂ)) (hy : y ^ 2 = (C : ℂ)) :
    Real.log (‖y + x‖ ^ ((2 : ℝ) / Shape.hex.n) + ‖y - x‖ ^ ((2 : ℝ) / Shape.hex.n)) ≤
      Real.log 2 + Real.log C / 3 := by
  have hBr : (0 : ℝ) < B := by exact_mod_cast hB
  have hCr : (0 : ℝ) < C := by exact_mod_cast hC
  have hpx : ‖x‖ ^ 2 = B := by
    have : ‖x ^ 2‖ = ‖(B : ℂ)‖ := congrArg norm hx
    simpa [norm_pow, Real.norm_natCast] using this
  have hpy : ‖y‖ ^ 2 = C := by
    have : ‖y ^ 2‖ = ‖(C : ℂ)‖ := congrArg norm hy
    simpa [norm_pow, Real.norm_natCast] using this
  have hprod : ‖y + x‖ * ‖y - x‖ = 1 := by
    rw [← norm_mul, ← sq_sub_sq, hy, hx]
    have : (C : ℂ) - (B : ℂ) = 1 := by exact_mod_cast (by omega : (C : ℤ) - B = 1)
    rw [this]; simp
  have hs : (1 / 2 * ‖y + x‖ + 1 / 2 * ‖y - x‖) ^ 2 = (C : ℝ) := by
    have he : (B : ℝ) + (C : ℝ) + 1 = 2 * (C : ℝ) := by exact_mod_cast (by omega : B + C + 1 = 2 * C)
    have hp := parallelogram_law_with_norm ℂ y x
    rw [hpx, hpy] at hp
    linear_combination hp / 4 + hprod / 2 + he / 2
  have hpos1 : 0 < ‖y + x‖ := pos_of_mul_pos_left (hprod ▸ one_pos) (norm_nonneg _)
  have hpos2 : 0 < ‖y - x‖ := pos_of_mul_pos_right (hprod ▸ one_pos) (norm_nonneg _)
  have hh := (concaveOn_rpow (p := (2 : ℝ) / 3) (by norm_num) (by norm_num)).2
    (Set.mem_Ici.mpr (norm_nonneg (y + x))) (Set.mem_Ici.mpr (norm_nonneg (y - x)))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hh
  rw [show (Shape.hex.n : ℝ) = 3 by norm_num [Shape.n]]
  calc Real.log (‖y + x‖ ^ ((2 : ℝ) / 3) + ‖y - x‖ ^ ((2 : ℝ) / 3))
      ≤ Real.log (2 * ((1 / 2 * ‖y + x‖ + 1 / 2 * ‖y - x‖) ^ ((2 : ℝ) / 3))) :=
        Real.log_le_log (by positivity) (by linear_combination 2 * hh)
    _ = Real.log 2 + Real.log C / 3 := by
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_rpow (by positivity),
        ← hs, Real.log_pow, Nat.cast_ofNat]
      ring

private lemma deg6_envelope (swap : Bool) {B C : ℕ} {x y : Qbar}
    (hx : x ^ 2 = (B : Qbar)) (hy : y ^ 2 = (C : Qbar))
    (hB0 : (B : ℤ) ≠ 0) (hC0 : (C : ℤ) ≠ 0) (hd : (C : ℤ) ≠ B) (ω : Qbar) :
    ∃ R : Finset Qbar, R.card = 2 ∧
      (if swap then -(y + x) else (y + x)) / (y - x) ∈ R ∧ inverseStable ω R ∧
      (∀ t ∈ R, t ≠ 0 ∧ t ≠ 1 ∧ t ≠ -1) := by
  classical
  let a : Qbar := if swap then -(y + x) else (y + x)
  let t : Qbar := a / (y - x)
  have hne : t ≠ t⁻¹ := by
    have hx0 : x ≠ 0 := by rintro rfl; exact hB0 (by simpa using hx.symm)
    have hy0 : y ≠ 0 := by rintro rfl; exact hC0 (by simpa using hy.symm)
    have hr : (y + x) * (y - x) ≠ 0 := by
      rw [← sq_sub_sq, hy, hx, sub_ne_zero]
      exact_mod_cast hd
    obtain ⟨ha0, hb0⟩ := mul_ne_zero_iff.mp hr
    have ha : a ≠ 0 := by
      cases swap
      · exact ha0
      · exact neg_ne_zero.mpr ha0
    unfold t
    rw [Ne, inv_div, div_eq_div_iff hb0 ha]
    intro he
    cases swap <;> simp only [a, Bool.false_eq_true, ↓reduceIte] at he
    · exact mul_ne_zero hx0 hy0 (by linear_combination he / 4)
    · exact mul_ne_zero hx0 hy0 (by linear_combination he / 4)
  refine ⟨{t, t⁻¹}, Finset.card_pair hne, Finset.mem_insert_self .., ?_, ?_⟩
  · intro z hz σ
    have fixed {u : Qbar} {U : ℤ} (h : u ^ 2 = U) : σ u = u ∨ σ u = -u := by
      rw [← sq_eq_sq_iff_eq_or_eq_neg, ← map_pow, h, map_intCast]
    let t₀ := (y + x) / (y - x)
    have ht₀ : σ t₀ = t₀ ∨ σ t₀ = t₀⁻¹ := by
      unfold t₀
      rw [map_div₀, map_add, map_sub, inv_div]
      rcases fixed (U := (B : ℤ)) (by simpa using hx) with ex | ex <;>
        rcases fixed (U := (C : ℤ)) (by simpa using hy) with ey | ey <;> rw [ex, ey]
      · exact Or.inl rfl
      · right; rw [show (-y + x) = -(y - x) by ring, show (-y - x) = -(y + x) by ring, neg_div_neg_eq]
      · right; rw [show (y + -x) = (y - x) by ring, show (y - -x) = (y + x) by ring]
      · left; rw [show (-y + -x) = -(y + x) by ring, show (-y - -x) = -(y - x) by ring, neg_div_neg_eq]
    have ht : σ t = t ∨ σ t = t⁻¹ := by
      cases swap
      · exact ht₀
      · have hteq : t = -t₀ := neg_div _ _
        rw [hteq, map_neg, ← neg_inv]
        rcases ht₀ with h | h
        · exact Or.inl (by rw [h])
        · exact Or.inr (by rw [h])
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢
    rcases hz with rfl | rfl <;> rcases ht with ht | ht <;> simp [ht]
  · intro z hz
    have : z⁻¹ ≠ z := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with hz | hz <;> rw [hz]
      · exact hne.symm
      · rwa [inv_inv]
    simpa [Ne, inv_eq_self₀, and_comm, and_left_comm, and_assoc] using this

set_option maxHeartbeats 500000 in
lemma degreeSix_piecewise (swap : Bool)
    (hg : Global Shape.Local)
    {B C : ℕ} (hBC : 1 + B = C) (hB : 0 < B) :
    (if swap then (0.14899 : ℝ) else 0.31718) * Real.log B
      + (if swap then (0.31718 : ℝ) else 0.14899) * Real.log C
      - ∑ p ∈ (B * C).primeFactors, SuranyiAsymptotic.blockDeficit B C swap p * Real.log p
      ≤ max (Real.log C / 3) 8.8 + 7 := by
  have hC : 0 < C := by omega
  have hcop : Nat.Coprime B C := by
    simpa [hBC.symm] using (Nat.coprime_add_self_right (n := B) (m := 1)).mpr (by simp)
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq (B : Qbar) (show 0 < 2 by decide)
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (C : Qbar) (show 0 < 2 by decide)
  obtain ⟨ω, hω⟩ := Shape.hex.exists_root Qbar
  obtain ⟨R, card, mem, stable, avoid⟩ :=
    deg6_envelope swap hx hy (by omega) (by omega) (by omega) ω
  let cB : ℝ := if swap then 0.14899 else 0.31718
  let cC : ℝ := if swap then 0.31718 else 0.14899
  let p3Corr : Nat.Primes → ℝ := fun p =>
    if p.val = 3 then
      if (B * C).factorization p.val ≤ 10 then
        cB * B.factorization p.val + cC * C.factorization p.val
          - SuranyiAsymptotic.blockDeficit B C swap p.val + 1
      else 1.5
    else 0
  let g : Nat.Primes → ℝ := fun p =>
    cB * B.factorization p.val + cC * C.factorization p.val
      - SuranyiAsymptotic.blockDeficit B C swap p.val - Shape.hex.vd p.val - p3Corr p
  let p3 : Nat.Primes := ⟨3, Nat.prime_three⟩
  let S : Finset Nat.Primes := (B * C).primeFactors.attach.map
    ⟨fun ⟨p, hp⟩ => ⟨p, Nat.prime_of_mem_primeFactors hp⟩, fun a b h => Subtype.ext (by simpa using congrArg Subtype.val h)⟩
  have hdef_supp : ∀ p : Nat.Primes, SuranyiAsymptotic.blockDeficit B C swap p.val ≠ 0 →
      p.val ∈ (B * C).primeFactors := by
    intro p hp
    by_contra hnot
    have hbc0 : (B * C).factorization p.val = 0 :=
      Nat.factorization_eq_zero_of_not_dvd fun h => hnot (Nat.mem_primeFactors.mpr ⟨p.property, h, by positivity⟩)
    rw [Nat.factorization_mul hB.ne' hC.ne', Finsupp.coe_add, Pi.add_apply] at hbc0
    exact hp (SuranyiAsymptotic.blockDeficit_zero swap (by omega) (by omega))
  have hlow : HasPrimeSum (fun p : Nat.Primes => SuranyiAsymptotic.blockDeficit B C swap p.val)
      (∑ p ∈ (B * C).primeFactors, SuranyiAsymptotic.blockDeficit B C swap p * Real.log p) := by
    have hfin : (fun p : Nat.Primes => SuranyiAsymptotic.blockDeficit B C swap p.val).HasFiniteSupport := by
      refine S.finite_toSet.subset ?_
      intro p hp
      simp only [Function.mem_support, ne_eq] at hp
      simp only [Finset.mem_coe, Finset.mem_map, Finset.mem_attach,
        true_and, Subtype.exists, S]
      exact ⟨p.val, hdef_supp p hp, Subtype.ext rfl⟩
    refine ⟨hfin, ?_⟩
    unfold primeSum
    rw [finsum_eq_sum_of_support_subset
      (fun p : Nat.Primes => SuranyiAsymptotic.blockDeficit B C swap p.val * Real.log p.val) (s := S)]
    · rw [Finset.sum_map]
      dsimp
      exact Finset.sum_attach (B * C).primeFactors
        (fun p => SuranyiAsymptotic.blockDeficit B C swap p * Real.log p)
    · intro p hp
      simp only [Function.mem_support, ne_eq] at hp
      simp only [Finset.mem_coe, Finset.mem_map, Finset.mem_attach,
        true_and, Subtype.exists, S]
      exact ⟨p.val, hdef_supp p (left_ne_zero_of_mul hp), Subtype.ext rfl⟩
  have hp3fin : p3Corr.HasFiniteSupport := by
    refine (Set.finite_singleton p3).subset ?_
    intro p hp
    simp only [Function.mem_support, ne_eq, p3Corr] at hp
    split_ifs at hp with h
    · exact Set.mem_singleton_iff.mpr (Subtype.ext h)
    · exact Set.mem_singleton_iff.mpr (Subtype.ext h)
    · exact False.elim (hp rfl)
  have hp3_bound : primeSum p3Corr ≤ 4.65 := by
    unfold primeSum
    rw [finsum_eq_sum_of_support_subset _ (s := {p3})]
    · rw [Finset.sum_singleton]
      dsimp only [p3Corr, p3]
      simp only [ite_true]
      have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
      have hlog3 : Real.log 3 < 1.11 := by beal_num
      split_ifs with h
      · have hle : cB * (B.factorization 3 : ℝ) + cC * (C.factorization 3 : ℝ) ≤ 0.31718 * 10 := by
          have hBC3 : B.factorization 3 + C.factorization 3 = (B * C).factorization 3 := by
            rw [Nat.factorization_mul (by omega) (by omega), Finsupp.coe_add, Pi.add_apply]
          have : (B.factorization 3 : ℝ) + C.factorization 3 ≤ 10 := by
            exact_mod_cast (by omega : B.factorization 3 + C.factorization 3 ≤ 10)
          have hb_nn : (0 : ℝ) ≤ B.factorization 3 := by positivity
          have hc_nn : (0 : ℝ) ≤ C.factorization 3 := by positivity
          cases swap <;> simp only [cB, cC, ite_true, Bool.false_eq_true, ite_false] <;> nlinarith
        have hld : 0 ≤ SuranyiAsymptotic.blockDeficit B C swap 3 :=
          SuranyiAsymptotic.blockDeficit_nonneg B C swap 3
        nlinarith
      · nlinarith
    · intro p hp
      simp only [Finset.coe_singleton, Set.mem_singleton_iff]
      by_contra hne
      apply hp
      have hp3 : p.val ≠ 3 := fun h => hne (Subtype.ext h)
      simp [p3Corr, hp3]
  have hs : HasPrimeSum g
      (cB * Real.log B + cC * Real.log C
        - ∑ p ∈ (B * C).primeFactors, SuranyiAsymptotic.blockDeficit B C swap p * Real.log p
        - Real.log 3 / 2 - primeSum p3Corr) :=
    (((((HasPrimeSum.factorization B).const_mul cB).add
      ((HasPrimeSum.factorization C).const_mul cC)).sub hlow).sub
      (HasPrimeSum.three.div_const 2)).sub ⟨hp3fin, rfl⟩
  have hc : HasPrimeSum cap_two (2 / 3 * Real.log 2) := HasPrimeSum.two.const_mul _
  let L := max (Real.log C / 3) 8.8
  have hb : primeSum g ≤
      Real.log 2 + L + Shape.hex.delta + max 0 (Real.log ((Shape.hex.n : ℝ) * R.card / 2) + budget (361 / 100)) := by
    apply hg Shape.hex ω R (fun _ : Unit ↦ if swap then -(y + x) else (y + x)) (fun _ ↦ y - x)
      (361 / 100) _ g cap_two hω stable avoid (fun _ ↦ mem) (by norm_num) hs.fin hc.fin
    · intro _ σ
      cases swap
      · simp only [Bool.false_eq_true, ↓reduceIte, map_add, map_sub]
        exact (deg6_arch hB hC hBC (by rw [← map_pow, hx, map_natCast])
          (by rw [← map_pow, hy, map_natCast])).trans (add_le_add le_rfl (le_max_left ..))
      · simp only [↓reduceIte, map_neg, map_add, map_sub, norm_neg]
        exact (deg6_arch hB hC hBC (by rw [← map_pow, hx, map_natCast])
          (by rw [← map_pow, hy, map_natCast])).trans (add_le_add le_rfl (le_max_left ..))
    · intro p σ
      let num : PadicAlgCl p.val := if swap then -(σ y + σ x) else σ y + σ x
      have hnum_eq : σ (if swap then -(y + x) else y + x) = num := by
        cases swap <;> simp [num]
      refine ⟨fun _ ↦ g p - Shape.hex.padMin num (σ y - σ x), fun _ ↦ ?_, by cases swap <;> simp [num]⟩
      rw [hnum_eq, map_sub]
      have hx' : (σ x) ^ 2 = (B : PadicAlgCl p.val) := by rw [← map_pow, hx, map_natCast]
      have hy' : (σ y) ^ 2 = (C : PadicAlgCl p.val) := by rw [← map_pow, hy, map_natCast]
      have hxa := deg6_input_val hB hx'
      have hya := deg6_input_val hC hy'
      have hc := deg6_int_exact p (N := 1) one_pos
      rw [Nat.cast_one, Nat.factorization_one, Finsupp.coe_zero, Pi.zero_apply, Nat.cast_zero,
        zero_sub] at hc
      have hdiff : (σ y) ^ 2 - (σ x) ^ 2 = (1 : PadicAlgCl p.val) := by
        rw [hy', hx']
        exact_mod_cast (by omega : (C : ℤ) - B = 1)
      rw [← hdiff, sq_sub_sq] at hc
      obtain ⟨hr0, ht⟩ := deg6_unit_factors hc.val (hya.2.add hxa.2) (hya.2.sub hxa.2)
      have hr : VExact p.val num 0 := by
        cases swap
        · exact hr0
        · exact hr0.neg
      rw [Shape.padMin, hr.padVal, ht.padVal, min_self, mul_zero, sub_zero]
      have hne_sub : σ y - σ x ≠ 0 := ht.ne
      by_cases hp3 : p.val = 3 ∧ (B * C).factorization p.val ≤ 10
      · have hg_eq : g p = -1 - Shape.hex.vd p.val := by
          dsimp only [g, p3Corr]
          rw [if_pos hp3.1, if_pos hp3.2]
          ring
        rw [hg_eq]
        have hw0 : w_two p = 0 := by simp [w_two, hp3.1]
        have hxa_b : JBound (σ x) 0 (-1 / 2) := by
          by_cases hpb : p.val ∣ B
          · have hm : (1 : ℝ) ≤ B.factorization p.val := by
              exact_mod_cast Nat.Prime.factorization_pos_of_dvd p.property hB.ne' hpb
            exact hxa.1.bound.mono (by positivity) (by rw [hw0]; linarith)
          · exact (deg6_input_zero hB hpb hx').bound.mono le_rfl (by rw [hw0]; norm_num)
        have hya_b : JBound (σ y) 0 (-1 / 2) := by
          by_cases hpc : p.val ∣ C
          · have hm : (1 : ℝ) ≤ C.factorization p.val := by
              exact_mod_cast Nat.Prime.factorization_pos_of_dvd p.property hC.ne' hpc
            exact hya.1.bound.mono (by positivity) (by rw [hw0]; linarith)
          · exact (deg6_input_zero hC hpc hy').bound.mono le_rfl (by rw [hw0]; norm_num)
        have hnum_b : JBound num 0 (-1 / 2) := by
          cases swap <;> simp only [num, Bool.false_eq_true, ↓reduceIte]
          · exact hya_b.add hxa_b
          · exact (hya_b.add hxa_b).neg
        have hden : JExact (σ y - σ x) 0 (-1 / 2) := (hya_b.sub hxa_b).exact ht
        have hdiv : JExact (num / (σ y - σ x)) 0 (0 - 1 / 2) :=
          ((hnum_b.div hden).mono le_rfl (by norm_num)).exact (by simpa using hr.div ht)
        refine ⟨.inactive (m := 0) (D := 1 / 2) hdiv (by norm_num) ?_,
          mul_nonneg (by norm_num) (w_two_bounds p).1⟩
        have hvd3 : Shape.hex.vd p.val = 1 / 2 := by simp [Shape.vd, Shape.wild, Shape.n, hp3.1]
        have hw3 : Shape.hex.wild p.val = 1 := by simp [Shape.wild, Shape.n, hp3.1]
        rw [hvd3, hw3, show (Shape.hex.n : ℝ) = 3 by norm_num [Shape.n]]
        norm_num
      · by_cases hpb : p.val ∣ B
        · have hpc_ndvd : ¬ p.val ∣ C := fun h =>
            p.property.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpb h)
          have hpc : C.factorization p.val = 0 := Nat.factorization_eq_zero_of_not_dvd hpc_ndvd
          have hbc : (B * C).factorization p.val = B.factorization p.val := by
            rw [Nat.factorization_mul hB.ne' hC.ne', Finsupp.coe_add, Pi.add_apply, hpc, add_zero]
          have hy0 := deg6_input_zero hC hpc_ndvd hy'
          have hxb : JBound (σ x) 0 (-1 / 2 - w_two p) := by
            have hm : (1 : ℝ) ≤ B.factorization p.val :=
              by exact_mod_cast Nat.Prime.factorization_pos_of_dvd p.property hB.ne' hpb
            exact hxa.1.bound.mono (by positivity) (by linarith)
          have hy0' : JBound (σ y) 0 (-1 / 2 - w_two p) := hy0.bound.mono le_rfl (by linarith)
          have ht' : JExact (σ y - σ x) 0 (-1 / 2 - w_two p) := (hy0'.sub hxb).exact ht
          have near := deg6_two_div hxa.1 ht'
          have near_s : JBound (num / (σ y - σ x) - Shape.ε (!swap))
              ((B.factorization p.val : ℝ) / 2) ((B.factorization p.val : ℝ) / 2 - 1) := by
            cases swap <;> simp only [num, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
            · have heq : 2 * σ x / (σ y - σ x) = (σ y + σ x) / (σ y - σ x) - Shape.ε true := by
                simp only [Shape.ε, ite_true]; rw [div_sub_one hne_sub]; congr 1; ring
              rwa [← heq]
            · have heq : -(2 * σ x / (σ y - σ x)) = -(σ y + σ x) / (σ y - σ x) - Shape.ε false := by
                simp only [Shape.ε, Bool.false_eq_true, ite_false, sub_neg_eq_add]
                rw [div_add_one hne_sub]; congr 1; ring
              rw [← heq]; exact near.neg
          by_cases hp3' : p.val = 3
          · have hm11 : 11 ≤ B.factorization p.val := by omega
            have hld0 : 0 ≤ SuranyiAsymptotic.blockDeficit B C swap p.val :=
              SuranyiAsymptotic.blockDeficit_nonneg B C swap p.val
            have hg_le : g p ≤ (if !swap then (0.31718 : ℝ) else 0.14899) * B.factorization p.val -
                Shape.hex.vd p.val - 1.5 := by
              dsimp only [g, p3Corr, cB, cC]
              rw [if_pos hp3', if_neg (show ¬ (B * C).factorization p.val ≤ 10 by omega), hpc]
              cases swap <;> simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_true, ite_false,
                Nat.cast_zero, mul_zero, add_zero] <;> linarith
            by_cases hm26 : B.factorization p.val ≤ 26
            · have hloc := local_piecewise_p3_mid (s := !swap) hp3' hm11 hm26 near_s hr ht
              exact ⟨hloc.1.mono hg_le, mul_nonneg (by norm_num) (w_two_bounds p).1⟩
            · have hm27 : 27 ≤ B.factorization p.val := by omega
              have hloc := local_piecewise_p3_large (s := !swap) hp3' hm27 near_s hr ht
              exact ⟨hloc.1.mono hg_le, mul_nonneg (by norm_num) (w_two_bounds p).1⟩
          · have hg_eq : g p = (if !swap then (0.31718 : ℝ) else 0.14899) * B.factorization p.val -
                (if !swap then SuranyiAsymptotic.lowDeficitT (B.factorization p.val)
                  else SuranyiAsymptotic.lowDeficitF (B.factorization p.val)) - Shape.hex.vd p.val := by
              dsimp only [g, p3Corr, cB, cC]
              unfold SuranyiAsymptotic.blockDeficit
              rw [if_neg hp3', hpc]
              cases swap <;> simp [SuranyiAsymptotic.lowDeficitT_of_ge,
                SuranyiAsymptotic.lowDeficitF_of_ge, SuranyiAsymptotic.lowDeficitT,
                SuranyiAsymptotic.lowDeficitF, SuranyiAsymptotic.lowDeficitTQ,
                SuranyiAsymptotic.lowDeficitFQ]
            have hm : 1 ≤ B.factorization p.val := Nat.Prime.factorization_pos_of_dvd p.property hB.ne' hpb
            have hloc := local_piecewise_active (s := !swap) hp3' hm near_s hr ht
            rw [hg_eq]
            exact ⟨hloc.1.mono (by linarith [Shape.hex.vd_nonneg p.val]),
              mul_nonneg (by norm_num) (w_two_bounds p).1⟩
        · by_cases hpc : p.val ∣ C
          · have hpb0 : B.factorization p.val = 0 := Nat.factorization_eq_zero_of_not_dvd hpb
            have hbc : (B * C).factorization p.val = C.factorization p.val := by
              rw [Nat.factorization_mul hB.ne' hC.ne', Finsupp.coe_add, Pi.add_apply, hpb0, zero_add]
            have hx0 := deg6_input_zero hB hpb hx'
            have hyb : JBound (σ y) 0 (-1 / 2 - w_two p) := by
              have hm : (1 : ℝ) ≤ C.factorization p.val :=
                by exact_mod_cast Nat.Prime.factorization_pos_of_dvd p.property hC.ne' hpc
              exact hya.1.bound.mono (by positivity) (by linarith)
            have hx0' : JBound (σ x) 0 (-1 / 2 - w_two p) := hx0.bound.mono le_rfl (by linarith)
            have ht' : JExact (σ y - σ x) 0 (-1 / 2 - w_two p) := (hyb.sub hx0').exact ht
            have near := deg6_two_div hya.1 ht'
            have near_s : JBound (num / (σ y - σ x) - Shape.ε swap)
                ((C.factorization p.val : ℝ) / 2) ((C.factorization p.val : ℝ) / 2 - 1) := by
              cases swap <;> simp only [num, Bool.false_eq_true, ↓reduceIte]
              · have heq : 2 * σ y / (σ y - σ x) = (σ y + σ x) / (σ y - σ x) - Shape.ε false := by
                  simp only [Shape.ε, Bool.false_eq_true, ite_false, sub_neg_eq_add]
                  rw [div_add_one hne_sub]; congr 1; ring
                rwa [← heq]
              · have heq : -(2 * σ y / (σ y - σ x)) = -(σ y + σ x) / (σ y - σ x) - Shape.ε true := by
                  simp only [Shape.ε, ite_true]
                  rw [div_sub_one hne_sub]; congr 1; ring
                rw [← heq]; exact near.neg
            by_cases hp3' : p.val = 3
            · have hm11 : 11 ≤ C.factorization p.val := by omega
              have hld0 : 0 ≤ SuranyiAsymptotic.blockDeficit B C swap p.val :=
                SuranyiAsymptotic.blockDeficit_nonneg B C swap p.val
              have hg_le : g p ≤ (if swap then (0.31718 : ℝ) else 0.14899) * C.factorization p.val -
                  Shape.hex.vd p.val - 1.5 := by
                dsimp only [g, p3Corr, cB, cC]
                rw [if_pos hp3', if_neg (show ¬ (B * C).factorization p.val ≤ 10 by omega), hpb0]
                cases swap <;> simp only [Bool.false_eq_true, ite_true, ite_false,
                  Nat.cast_zero, mul_zero, zero_add] <;> linarith
              by_cases hm26 : C.factorization p.val ≤ 26
              · have hloc := local_piecewise_p3_mid (s := swap) hp3' hm11 hm26 near_s hr ht
                exact ⟨hloc.1.mono hg_le, mul_nonneg (by norm_num) (w_two_bounds p).1⟩
              · have hm27 : 27 ≤ C.factorization p.val := by omega
                have hloc := local_piecewise_p3_large (s := swap) hp3' hm27 near_s hr ht
                exact ⟨hloc.1.mono hg_le, mul_nonneg (by norm_num) (w_two_bounds p).1⟩
            · have hg_eq : g p = (if swap then (0.31718 : ℝ) else 0.14899) * C.factorization p.val -
                  (if swap then SuranyiAsymptotic.lowDeficitT (C.factorization p.val)
                    else SuranyiAsymptotic.lowDeficitF (C.factorization p.val)) - Shape.hex.vd p.val := by
                dsimp only [g, p3Corr, cB, cC]
                unfold SuranyiAsymptotic.blockDeficit
                rw [if_neg hp3', hpb0]
                cases swap <;> simp [SuranyiAsymptotic.lowDeficitT,
                  SuranyiAsymptotic.lowDeficitF, SuranyiAsymptotic.lowDeficitTQ,
                  SuranyiAsymptotic.lowDeficitFQ]
              have hm : 1 ≤ C.factorization p.val := Nat.Prime.factorization_pos_of_dvd p.property hC.ne' hpc
              have hloc := local_piecewise_active (s := swap) hp3' hm near_s hr ht
              rw [hg_eq]
              exact ⟨hloc.1.mono (by linarith [Shape.hex.vd_nonneg p.val]),
                mul_nonneg (by norm_num) (w_two_bounds p).1⟩
          · have hpb0 : B.factorization p.val = 0 := Nat.factorization_eq_zero_of_not_dvd hpb
            have hpc0 : C.factorization p.val = 0 := Nat.factorization_eq_zero_of_not_dvd hpc
            have hbc0 : (B * C).factorization p.val = 0 := by
              rw [Nat.factorization_mul hB.ne' hC.ne', Finsupp.coe_add, Pi.add_apply, hpb0, hpc0]
            have hp3_ne : p.val ≠ 3 := by
              intro h3; apply hp3; exact ⟨h3, by rw [hbc0]; norm_num⟩
            have hg_eq : g p = -Shape.hex.vd p.val := by
              dsimp only [g, p3Corr]
              rw [if_neg hp3_ne, hpb0, hpc0, SuranyiAsymptotic.blockDeficit_zero swap hpb0 hpc0]
              ring
            rw [hg_eq]
            have hp2_ne : p.val ≠ 2 := by
              intro h2
              rw [h2] at hpb hpc
              omega
            have hw0 : w_two p = 0 := by simp [w_two, hp2_ne]
            have hx0 : JExact (σ x) 0 0 := by simpa [hw0] using deg6_input_zero hB hpb hx'
            have hy0 : JExact (σ y) 0 0 := by simpa [hw0] using deg6_input_zero hC hpc hy'
            have hnum_b : JBound num 0 0 := by
              cases swap <;> simp only [num, Bool.false_eq_true, ↓reduceIte]
              · exact hy0.bound.add hx0.bound
              · exact (hy0.bound.add hx0.bound).neg
            have hden : JExact (σ y - σ x) 0 0 := (hy0.bound.sub hx0.bound).exact ht
            have hdiv : JExact (num / (σ y - σ x)) 0 (0 - 0) :=
              ((hnum_b.div hden).mono le_rfl (by norm_num)).exact (by simpa using hr.div ht)
            refine ⟨.inactive (m := 0) (D := 0) hdiv (by norm_num) (le_min le_rfl ?_),
              mul_nonneg (by norm_num) (w_two_bounds p).1⟩
            have hvd0 : Shape.hex.vd p.val = 0 := by simp [Shape.vd, Shape.wild, Shape.n, hp3_ne]
            have hw3 : Shape.hex.wild p.val = 0 := by simp [Shape.wild, Shape.n, hp3_ne]
            rw [hvd0, hw3, show (Shape.hex.n : ℝ) = 3 by norm_num [Shape.n]]
            norm_num
    · have hL88 : 8.8 ≤ L := le_max_right ..
      have hlog2_gt : 0.65 < Real.log 2 := by beal_num
      rw [hc.eq]
      linarith
  rw [hs.eq, card, show (Shape.hex.n : ℝ) * ((2 : ℕ) : ℝ) / 2 = 3 by norm_num [Shape.n]] at hb
  have hov : Real.log 2 + Shape.hex.delta + max 0 (Real.log 3 + budget (361 / 100)) + Real.log 3 / 2 ≤ 2.27 := by
    simp only [Shape.delta, Shape.e, budget]; beal_num
  change cB * Real.log B + cC * Real.log C
      - ∑ p ∈ (B * C).primeFactors, SuranyiAsymptotic.blockDeficit B C swap p * Real.log p ≤ L + 7
  linarith [hb, hov, hp3_bound]

/-! ## 3. `k ≤ 15` for `2 ≤ A < 700` -/

private lemma factTR_eq (n acc : ℕ) :
    SuranyiSieve.factTR n acc = acc * n.factorial := by
  induction n generalizing acc with
  | zero => simp [SuranyiSieve.factTR]
  | succ n ih =>
    rw [SuranyiSieve.factTR, ih, Nat.factorial_succ]
    ring

private lemma prodConsecTR_eq (B k acc : ℕ) :
    SuranyiSieve.prodConsecTR B k acc = acc * ∏ j ∈ Finset.range k, (B + 1 + j) := by
  induction k generalizing B acc with
  | zero => simp [SuranyiSieve.prodConsecTR]
  | succ k ih =>
    rw [SuranyiSieve.prodConsecTR, ih, Finset.prod_range_succ']
    have hprod : (∏ x ∈ Finset.range k, (B + 1 + 1 + x)) = ∏ x ∈ Finset.range k, (B + 1 + (x + 1)) :=
      Finset.prod_congr rfl fun x _ => by omega
    rw [hprod]
    ring

private lemma sum_digits_two_eq_popcount7 : ∀ n : ℕ, n < 128 →
    (Nat.digits 2 n).sum = SuranyiSieve.popcount7 n := by
  have hstep : ∀ m, (Nat.digits 2 m).sum = m % 2 + (Nat.digits 2 (m / 2)).sum := by
    intro m
    by_cases hm : m = 0
    · subst hm; simp
    · rw [Nat.digits_def' (by norm_num) (Nat.pos_of_ne_zero hm), List.sum_cons]
  intro n hn
  have h1 : (Nat.digits 2 n).sum = n % 2 + (Nat.digits 2 (n / 2)).sum := hstep n
  have h2 : (Nat.digits 2 (n / 2)).sum = (n / 2) % 2 + (Nat.digits 2 (n / 4)).sum := by
    rw [hstep (n / 2), show n / 2 / 2 = n / 4 by omega]
  have h3 : (Nat.digits 2 (n / 4)).sum = (n / 4) % 2 + (Nat.digits 2 (n / 8)).sum := by
    rw [hstep (n / 4), show n / 4 / 2 = n / 8 by omega]
  have h4 : (Nat.digits 2 (n / 8)).sum = (n / 8) % 2 + (Nat.digits 2 (n / 16)).sum := by
    rw [hstep (n / 8), show n / 8 / 2 = n / 16 by omega]
  have h5 : (Nat.digits 2 (n / 16)).sum = (n / 16) % 2 + (Nat.digits 2 (n / 32)).sum := by
    rw [hstep (n / 16), show n / 16 / 2 = n / 32 by omega]
  have h6 : (Nat.digits 2 (n / 32)).sum = (n / 32) % 2 + (Nat.digits 2 (n / 64)).sum := by
    rw [hstep (n / 32), show n / 32 / 2 = n / 64 by omega]
  have h7 : (Nat.digits 2 (n / 64)).sum = (n / 64) % 2 := by
    rw [hstep (n / 64), show n / 64 / 2 = 0 by omega, Nat.digits_zero, List.sum_nil, add_zero]
  rw [h1, h2, h3, h4, h5, h6, h7, SuranyiSieve.popcount7]
  ring

private lemma log2_128_eq {n : ℕ} (hn : 2 ≤ n) (hn128 : n < 128) :
    SuranyiSieve.log2_128 n = Nat.log 2 n := by
  symm
  rw [Nat.log_eq_iff (by omega)]
  unfold SuranyiSieve.log2_128
  split_ifs <;> omega

private lemma k_bound_lt_128 {A B C : ℕ} (hA : 2 ≤ A) (hA_lt : A < 128)
    (hAB : A ≤ B) (hBC : B + 2 ≤ C) (hEq : A.factorial * B.factorial = C.factorial) :
    C - B ≤ 15 := by
  by_contra hk16
  push Not at hk16
  set k := C - B
  have hk_ge : 16 ≤ k := hk16
  have hv2 := v2_suranyi_ineq (by omega) hAB hBC hEq
  have hpow : (B + 1) ^ k ≤ A.factorial := succ_pow_le_factorial_of_mul (by omega) hEq
  have hk_le_A : k ≤ A := by
    by_contra hkA
    push Not at hkA
    have h1 : (A + 1) ^ (A + 1) ≤ (A + 1) ^ k := Nat.pow_le_pow_right (by omega) hkA
    have h2 : (A + 1) ^ k ≤ (B + 1) ^ k := Nat.pow_le_pow_left (by omega) k
    have h3 : A.factorial ≤ A ^ A := Nat.factorial_le_pow A
    have h4 : A ^ A < (A + 1) ^ (A + 1) := by
      calc A ^ A < (A + 1) ^ A := Nat.pow_lt_pow_left (by omega) (by omega)
        _ ≤ (A + 1) ^ (A + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hApow : (A + 1) ^ k ≤ A.factorial :=
    (Nat.pow_le_pow_left (by omega) k).trans hpow
  set L := Nat.log 2 B
  have hL_lo : Nat.log 2 A ≤ L := Nat.log_mono_right hAB
  have hL_pow : 2 ^ (k * L) < A.factorial := by
    have h2B : 2 ^ L ≤ B := Nat.pow_log_le_self 2 (by omega)
    calc 2 ^ (k * L) = (2 ^ L) ^ k := by rw [mul_comm, pow_mul]
      _ < (B + 1) ^ k := Nat.pow_lt_pow_left (Nat.lt_succ_of_le h2B) (by omega)
      _ ≤ A.factorial := hpow
  have hprod : A.factorial = ∏ j ∈ Finset.range k, (B + 1 + j) := by
    have h1 : C.factorial = B.factorial * ∏ j ∈ Finset.range k, (B + 1 + j) := by
      nth_rw 1 [← Nat.add_sub_of_le (by omega : B ≤ C)]
      exact factorial_add B k
    rw [h1, mul_comm A.factorial B.factorial] at hEq
    exact Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos B) hEq
  have hs2 : (Nat.digits 2 A).sum = SuranyiSieve.popcount7 A := sum_digits_two_eq_popcount7 A hA_lt
  have hlmin : Nat.log 2 A = SuranyiSieve.log2_128 A := (log2_128_eq hA hA_lt).symm
  have hfact : SuranyiSieve.factTR A 1 = A.factorial := by simp [factTR_eq]
  by_cases hA32 : A < 32
  · have hL_hi : L ≤ 7 := by
      by_contra hL8
      push Not at hL8
      have h1 : 2 ^ (16 * 8) ≤ 2 ^ (k * L) :=
        Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul hk_ge (by omega))
      have h2 : A.factorial ≤ (31 : ℕ).factorial := Nat.factorial_le (by omega)
      have h3 : (31 : ℕ).factorial < 2 ^ (16 * 8) := by decide
      exact absurd (h1.trans_lt (hL_pow.trans (h2.trans_lt h3))) (lt_irrefl _)
    have hchk := SuranyiSieve.smallALCheck_lo_ok
    simp only [SuranyiSieve.smallALCheckRange, List.all_eq_true, List.mem_range] at hchk
    have hA_chk := hchk (A - 2) (by omega)
    simp only [show A - 2 + 2 = A by omega, hfact] at hA_chk
    have hk_chk := hA_chk k (by omega)
    rw [if_neg (by omega), if_neg (by omega)] at hk_chk
    have hL_chk := (List.all_eq_true.mp hk_chk) L (List.mem_range.mpr (by omega))
    rw [if_neg (by rw [← hlmin]; omega),
        if_neg (by simp only [← hs2, Bool.not_eq_true', decide_eq_false_iff_not, not_not]; omega),
        if_neg (by simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_not]; exact hL_pow)] at hL_chk
    simp only [Bool.true_and, Bool.and_eq_true, decide_eq_true_eq] at hL_chk
    have hB_lt : B < 64 := by
      have : B < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by norm_num) B
      have : 2 ^ (L + 1) ≤ 2 ^ 6 := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    have hB_chk := (List.all_eq_true.mp hL_chk.2) B (List.mem_range.mpr hB_lt)
    rw [if_neg (by omega)] at hB_chk
    simp only [bne_iff_ne, ne_eq, prodConsecTR_eq, one_mul] at hB_chk
    exact hB_chk hprod
  · push Not at hA32
    have hL_hi : L ≤ 13 := by
      have h2pow : 2 ^ A * (B + 1) ^ k ≤ (A + 1) ^ A :=
        (Nat.mul_le_mul_left (2 ^ A) hpow).trans (two_pow_mul_factorial_le A)
      have h2B : 2 ^ L ≤ B := Nat.pow_log_le_self 2 (by omega)
      have h1 : 2 ^ (A + k * L) < (2 ^ 7) ^ A := by
        calc 2 ^ (A + k * L) = 2 ^ A * (2 ^ L) ^ k := by rw [pow_add, mul_comm k L, pow_mul]
          _ < 2 ^ A * (B + 1) ^ k := Nat.mul_lt_mul_of_pos_left
              (Nat.pow_lt_pow_left (Nat.lt_succ_of_le h2B) (by omega)) (by positivity)
          _ ≤ (A + 1) ^ A := h2pow
          _ ≤ (2 ^ 7) ^ A := Nat.pow_le_pow_left (by omega) A
      rw [← pow_mul] at h1
      have hLk : A + k * L < 7 * A := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp h1
      have hsA7 : (Nat.digits 2 A).sum ≤ 7 := by
        have hpop : SuranyiSieve.popcount7 A ≤ 7 := by
          unfold SuranyiSieve.popcount7
          omega
        omega
      by_contra hL14
      push Not at hL14
      have h1z : (k : ℤ) * (L : ℤ) < 6 * (A : ℤ) := by exact_mod_cast (by omega : k * L < 6 * A)
      have h2z : (A : ℤ) ≤ (k : ℤ) + (L : ℤ) + 7 := by exact_mod_cast (by omega : A ≤ k + L + 7)
      have hLz : (14 : ℤ) ≤ (L : ℤ) := by exact_mod_cast hL14
      have hkz : (16 : ℤ) ≤ (k : ℤ) := by exact_mod_cast hk_ge
      nlinarith only [h1z, h2z, hLz, hkz]
    by_cases hA80 : A < 80
    · have hchk := SuranyiSieve.smallALCheck_mid_ok
      simp only [SuranyiSieve.smallALCheckRange, List.all_eq_true, List.mem_range] at hchk
      have hA_chk := hchk (A - 32) (by omega)
      simp only [show A - 32 + 32 = A by omega, hfact] at hA_chk
      have hk_chk := hA_chk k (by omega)
      rw [if_neg (by omega), if_neg (by omega)] at hk_chk
      have hL_chk := (List.all_eq_true.mp hk_chk) L (List.mem_range.mpr (by omega))
      rw [if_neg (by rw [← hlmin]; omega),
          if_neg (by simp only [← hs2, Bool.not_eq_true', decide_eq_false_iff_not, not_not]; omega),
          if_neg (by simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_not]; exact hL_pow)] at hL_chk
      simp only [Bool.false_and] at hL_chk
      exact Bool.false_ne_true hL_chk
    · push Not at hA80
      have hchk := SuranyiSieve.smallALCheck_hi_ok
      simp only [SuranyiSieve.smallALCheckRange, List.all_eq_true, List.mem_range] at hchk
      have hA_chk := hchk (A - 80) (by omega)
      simp only [show A - 80 + 80 = A by omega, hfact] at hA_chk
      have hk_chk := hA_chk k (by omega)
      rw [if_neg (by omega), if_neg (by omega)] at hk_chk
      have hL_chk := (List.all_eq_true.mp hk_chk) L (List.mem_range.mpr (by omega))
      rw [if_neg (by rw [← hlmin]; omega),
          if_neg (by simp only [← hs2, Bool.not_eq_true', decide_eq_false_iff_not, not_not]; omega),
          if_neg (by simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_not]; exact hL_pow)] at hL_chk
      simp only [Bool.false_and] at hL_chk
      exact Bool.false_ne_true hL_chk

private lemma k_bound_of_v2_lt_700 {A B C : ℕ} (hA : 2 ≤ A) (hA_lt : A < 700)
    (hAB : A ≤ B) (hBC : B + 2 ≤ C) (hEq : A.factorial * B.factorial = C.factorial) :
    C - B ≤ 15 := by
  by_cases h128 : A < 128
  · exact k_bound_lt_128 hA h128 hAB hBC hEq
  · push Not at h128
    by_contra hk16
    push Not at hk16
    set k := C - B
    have hk_ge : 16 ≤ k := hk16
    have hv2 := v2_suranyi_ineq (by omega) hAB hBC hEq
    have hpow : (B + 1) ^ k ≤ A.factorial := succ_pow_le_factorial_of_mul (by omega) hEq
    have h2pow : 2 ^ A * (B + 1) ^ k ≤ (A + 1) ^ A :=
      (Nat.mul_le_mul_left (2 ^ A) hpow).trans (two_pow_mul_factorial_le A)
    have hk_lt_A : k < A := by
      by_contra hkA
      push Not at hkA
      have h1 : (A + 1) ^ A ≤ (A + 1) ^ k := Nat.pow_le_pow_right (by omega) hkA
      have h2 : (A + 1) ^ k ≤ (B + 1) ^ k := Nat.pow_le_pow_left (by omega) k
      have h3 : 2 ^ A * (A + 1) ^ A ≤ 1 * (A + 1) ^ A := by
        rw [one_mul]; exact (Nat.mul_le_mul_left (2 ^ A) (h1.trans h2)).trans h2pow
      have h2A : 2 ^ A ≤ 1 := Nat.le_of_mul_le_mul_right h3 (by positivity)
      have : 2 ≤ 2 ^ A := Nat.le_self_pow (by omega) 2
      omega
    set L := Nat.log 2 B
    have h2B : 2 ^ L ≤ B := Nat.pow_log_le_self 2 (by omega)
    have h1 : 2 ^ (A + k * L) < 2 ^ A * (B + 1) ^ k := by
      rw [pow_add, mul_comm k L, pow_mul]
      exact Nat.mul_lt_mul_of_pos_left
        (Nat.pow_lt_pow_left (Nat.lt_succ_of_le h2B) (by omega)) (by positivity)
    have hsA : (Nat.digits 2 A).sum ≤ 10 := by
      have hle : ∀ x ∈ Nat.digits 2 A, x ≤ 1 := fun x hx =>
        Nat.lt_succ_iff.mp (Nat.digits_lt_base (by norm_num) hx)
      have hsum : (Nat.digits 2 A).sum ≤ (Nat.digits 2 A).length := by
        simpa using List.sum_le_sum (fun x hx => hle x hx)
      rw [Nat.length_digits 2 A (by norm_num) (by omega)] at hsum
      have hlogA : Nat.log 2 A < 10 := by
        rw [Nat.log_lt_iff_lt_pow (by norm_num) (by omega)]; omega
      omega
    have hA8 : (A + 1) ^ 8 < 2 ^ 76 :=
      (Nat.pow_le_pow_left (by omega : A + 1 ≤ 700) 8).trans_lt (by norm_num)
    have h2_76 : (2 ^ 8) ^ (A + k * L) < (2 ^ 76) ^ A := by
      calc (2 ^ 8) ^ (A + k * L)
          = (2 ^ (A + k * L)) ^ 8 := by rw [← pow_mul, ← pow_mul, mul_comm]
        _ < (2 ^ A * (B + 1) ^ k) ^ 8 := Nat.pow_lt_pow_left h1 (by norm_num)
        _ ≤ ((A + 1) ^ A) ^ 8 := Nat.pow_le_pow_left h2pow 8
        _ = ((A + 1) ^ 8) ^ A := by rw [← pow_mul, ← pow_mul, mul_comm]
        _ < (2 ^ 76) ^ A := Nat.pow_lt_pow_left hA8 (by omega)
    rw [← pow_mul, ← pow_mul] at h2_76
    have hLk76 : 8 * (A + k * L) < 76 * A :=
      (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp h2_76
    have hL_ge7 : 7 ≤ L := by
      have hlog128 : Nat.log 2 (2 ^ 7) = 7 := Nat.log_pow (by norm_num) 7
      have : Nat.log 2 (2 ^ 7) ≤ L := Nat.log_mono_right (by omega)
      omega
    have hLk_bound : 2 * (k * L) < 17 * A := by omega
    by_cases h512 : 512 ≤ A
    · have hL_ge9 : 9 ≤ L := by
        have hlog512 : Nat.log 2 (2 ^ 9) = 9 := Nat.log_pow (by norm_num) 9
        have : Nat.log 2 (2 ^ 9) ≤ L := Nat.log_mono_right (by omega)
        omega
      have h1z : 2 * ((k : ℤ) * (L : ℤ)) < 17 * (A : ℤ) := by exact_mod_cast hLk_bound
      have h2z : (A : ℤ) ≤ (k : ℤ) + (L : ℤ) + 10 := by exact_mod_cast (by omega : A ≤ k + L + 10)
      have hLz : 9 ≤ (L : ℤ) := by exact_mod_cast hL_ge9
      have hkz : 16 ≤ (k : ℤ) := by exact_mod_cast hk_ge
      have hAz : 512 ≤ (A : ℤ) := by exact_mod_cast h512
      nlinarith only [h1z, h2z, hLz, hkz, hAz]
    · push Not at h512
      -- 128 ≤ A < 512: `(A + 1) ≤ 512 = 2^9`, so `A + k * L < 9 * A`, i.e., `k * L < 8 * A`!
      have h2_9 : 2 ^ (A + k * L) < (2 ^ 9) ^ A := by
        calc 2 ^ (A + k * L) < 2 ^ A * (B + 1) ^ k := h1
          _ ≤ (A + 1) ^ A := h2pow
          _ ≤ (2 ^ 9) ^ A := Nat.pow_le_pow_left (by omega) A
      rw [← pow_mul] at h2_9
      have hLk9 : A + k * L < 9 * A :=
        (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp h2_9
      by_cases h256 : 256 ≤ A
      · have hL_ge8 : 8 ≤ L := by
          have hlog256 : Nat.log 2 (2 ^ 8) = 8 := Nat.log_pow (by norm_num) 8
          have : Nat.log 2 (2 ^ 8) ≤ L := Nat.log_mono_right (by omega)
          omega
        have hk_hi : 9 * k ≤ 8 * A := by
          have h1' : 2 ^ A * (A + 1) ^ k ≤ (A + 1) ^ A :=
            (Nat.mul_le_mul_left (2 ^ A) (Nat.pow_le_pow_left (by omega) k)).trans h2pow
          have h2' : 2 ^ A ≤ (A + 1) ^ (A - k) := by
            have hmul' : 2 ^ A * (A + 1) ^ k ≤ (A + 1) ^ (A - k) * (A + 1) ^ k := by
              rwa [← pow_add, Nat.sub_add_cancel hk_lt_A.le]
            exact Nat.le_of_mul_le_mul_right hmul' (by positivity)
          have h3' : 2 ^ A ≤ (2 ^ 9) ^ (A - k) := h2'.trans (Nat.pow_le_pow_left (by omega) (A - k))
          rw [← pow_mul] at h3'
          have hle := (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp h3'
          omega
        have h1z : (k : ℤ) * (L : ℤ) < 8 * (A : ℤ) := by exact_mod_cast (by omega : k * L < 8 * A)
        have h2z : (A : ℤ) ≤ (k : ℤ) + (L : ℤ) + 10 := by exact_mod_cast (by omega : A ≤ k + L + 10)
        have hLz : 8 ≤ (L : ℤ) := by exact_mod_cast hL_ge8
        have hkz : 16 ≤ (k : ℤ) := by exact_mod_cast hk_ge
        have hAz : 256 ≤ (A : ℤ) := by exact_mod_cast h256
        have hkhiz : 9 * (k : ℤ) ≤ 8 * (A : ℤ) := by exact_mod_cast hk_hi
        nlinarith only [h1z, h2z, hLz, hkz, hAz, hkhiz]
      · -- 128 ≤ A < 256: `A + 1 ≤ 256 = 2^8`, so `k * L < 7 * A` and `8 * k ≤ 7 * A`
        push Not at h256
        have h2_8 : 2 ^ (A + k * L) < (2 ^ 8) ^ A := by
          calc 2 ^ (A + k * L) < 2 ^ A * (B + 1) ^ k := h1
            _ ≤ (A + 1) ^ A := h2pow
            _ ≤ (2 ^ 8) ^ A := Nat.pow_le_pow_left (by omega) A
        rw [← pow_mul] at h2_8
        have hLk8 : A + k * L < 8 * A :=
          (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp h2_8
        have hk_hi : 8 * k ≤ 7 * A := by
          have h1' : 2 ^ A * (A + 1) ^ k ≤ (A + 1) ^ A :=
            (Nat.mul_le_mul_left (2 ^ A) (Nat.pow_le_pow_left (by omega) k)).trans h2pow
          have h2' : 2 ^ A ≤ (A + 1) ^ (A - k) := by
            have hmul' : 2 ^ A * (A + 1) ^ k ≤ (A + 1) ^ (A - k) * (A + 1) ^ k := by
              rwa [← pow_add, Nat.sub_add_cancel hk_lt_A.le]
            exact Nat.le_of_mul_le_mul_right hmul' (by positivity)
          have h3' : 2 ^ A ≤ (2 ^ 8) ^ (A - k) := h2'.trans (Nat.pow_le_pow_left (by omega) (A - k))
          rw [← pow_mul] at h3'
          have hle := (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp h3'
          omega
        have hsA8 : (Nat.digits 2 A).sum ≤ 8 := by
          have hle : ∀ x ∈ Nat.digits 2 A, x ≤ 1 := fun x hx =>
            Nat.lt_succ_iff.mp (Nat.digits_lt_base (by norm_num) hx)
          have hsum : (Nat.digits 2 A).sum ≤ (Nat.digits 2 A).length := by
            simpa using List.sum_le_sum (fun x hx => hle x hx)
          rw [Nat.length_digits 2 A (by norm_num) (by omega)] at hsum
          have hlogA : Nat.log 2 A < 8 := by
            rw [Nat.log_lt_iff_lt_pow (by norm_num) (by omega)]; omega
          omega
        have h1z : (k : ℤ) * (L : ℤ) < 7 * (A : ℤ) := by exact_mod_cast (by omega : k * L < 7 * A)
        have h2z : (A : ℤ) ≤ (k : ℤ) + (L : ℤ) + 8 := by exact_mod_cast (by omega : A ≤ k + L + 8)
        have hLz : 7 ≤ (L : ℤ) := by exact_mod_cast hL_ge7
        have hkz : 16 ≤ (k : ℤ) := by exact_mod_cast hk_ge
        have hAz : 128 ≤ (A : ℤ) := by exact_mod_cast h128
        have hkhiz : 8 * (k : ℤ) ≤ 7 * (A : ℤ) := by exact_mod_cast hk_hi
        nlinarith only [h1z, h2z, hLz, hkz, hAz, hkhiz]

private lemma suranyi_prod_of_eq {A B C : ℕ} (hA : 2 ≤ A) (hAB : A ≤ B) (hBC : B + 2 ≤ C)
    (hEq : A.factorial * B.factorial = C.factorial) :
    A.factorial = ∏ i ∈ Finset.range (C - B), (B + 1 + i) ∧ C - B ≤ A := by
  have h1 : C.factorial = B.factorial * ∏ i ∈ Finset.range (C - B), (B + 1 + i) := by
    nth_rw 1 [← Nat.add_sub_of_le (by omega : B ≤ C)]
    exact factorial_add B (C - B)
  rw [h1, mul_comm A.factorial B.factorial] at hEq
  have hprod := Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos B) hEq
  have hk_le_A : C - B ≤ A := by
    by_contra hkA
    push Not at hkA
    have hpow : (B + 1) ^ (C - B) ≤ A.factorial := by
      rw [hprod]
      calc (B + 1) ^ (C - B) = ∏ _i ∈ Finset.range (C - B), (B + 1) := by
            rw [Finset.prod_const, Finset.card_range]
        _ ≤ ∏ i ∈ Finset.range (C - B), (B + 1 + i) :=
            Finset.prod_le_prod' fun i _ => by omega
    have h2 : (A + 1) ^ (C - B) ≤ (B + 1) ^ (C - B) := Nat.pow_le_pow_left (by omega) _
    have h3 : A.factorial ≤ A ^ A := Nat.factorial_le_pow A
    have h4 : A ^ A < (A + 1) ^ (A + 1) := by
      calc A ^ A < (A + 1) ^ A := Nat.pow_lt_pow_left (by omega) (by omega)
        _ ≤ (A + 1) ^ (A + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have h5 : (A + 1) ^ (A + 1) ≤ (A + 1) ^ (C - B) := Nat.pow_le_pow_right (by omega) hkA
    omega
  exact ⟨hprod, hk_le_A⟩

/-! ## 4. The range `A > 100000` (all `k ≥ 2`, via `SuranyiAsymptotic.suranyi_gt_cutoff`) -/

theorem suranyi_gt_100000
    (hg : Global Shape.Local)
    {A B C : ℕ} (hA : 100000 < A) (hAB : A ≤ B) (hBC : B + 2 ≤ C)
    (hEq : A.factorial * B.factorial = C.factorial) : False := by
  obtain ⟨hprod, hk_le_A⟩ := suranyi_prod_of_eq (by omega) hAB hBC hEq
  set k := C - B
  have hk2 : 2 ≤ k := by omega
  have hk_bd : (k : ℝ) < 1.004 * (Real.log A / Real.log 2) :=
    k_bound_of_v2_gt_100000 hA hAB hBC hEq
  have hblocks : ∀ e ∈ SuranyiAsymptotic.blocks B k,
      (if e.swap then (0.14899 : ℝ) else 0.31718) * Real.log e.Q
        + (if e.swap then (0.31718 : ℝ) else 0.14899) * Real.log e.L
        - ∑ p ∈ (e.Q * e.L).primeFactors,
            SuranyiAsymptotic.blockDeficit e.Q e.L e.swap p * Real.log (p : ℝ)
        ≤ max (Real.log e.L / 3) 8.8 + 7 := by
    intro e he
    have hv := SuranyiAsymptotic.blocks_valid B k e he
    exact degreeSix_piecewise e.swap hg hv.1 hv.2.1
  by_cases hk16 : 16 ≤ k
  · exact SuranyiAsymptotic.suranyi_gt_cutoff (by omega) hAB hk2 hk_le_A hprod
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hk16, hA, hk_bd⟩))))) hblocks
  · push Not at hk16
    interval_cases k
    · exact SuranyiAsymptotic.suranyi_gt_cutoff (by omega) hAB hk2 hk_le_A hprod
        (Or.inl ⟨rfl, by omega⟩) hblocks
    · exact SuranyiAsymptotic.suranyi_gt_cutoff (by omega) hAB hk2 hk_le_A hprod
        (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega, by omega⟩))) hblocks
    · exact SuranyiAsymptotic.suranyi_gt_cutoff (by omega) hAB hk2 hk_le_A hprod
        (Or.inr (Or.inl ⟨rfl, by omega⟩)) hblocks
    · exact SuranyiAsymptotic.suranyi_gt_cutoff (by omega) hAB hk2 hk_le_A hprod
        (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega, by omega⟩)))) hblocks
    · exact SuranyiAsymptotic.suranyi_gt_cutoff (by omega) hAB hk2 hk_le_A hprod
        (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega, by omega⟩))) hblocks
    · exact SuranyiAsymptotic.suranyi_gt_cutoff (by omega) hAB hk2 hk_le_A hprod
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega, by omega⟩))))) hblocks
    · exact SuranyiAsymptotic.suranyi_gt_cutoff (by omega) hAB hk2 hk_le_A hprod
        (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega, by omega⟩)))) hblocks
    · exact SuranyiAsymptotic.suranyi_gt_cutoff (by omega) hAB hk2 hk_le_A hprod
        (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega, by omega⟩))) hblocks
    · exact SuranyiAsymptotic.suranyi_gt_cutoff (by omega) hAB hk2 hk_le_A hprod
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega, by omega⟩))))) hblocks
    · exact SuranyiAsymptotic.suranyi_gt_cutoff (by omega) hAB hk2 hk_le_A hprod
        (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega, by omega⟩)))) hblocks
    · exact SuranyiAsymptotic.suranyi_gt_cutoff (by omega) hAB hk2 hk_le_A hprod
        (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega, by omega⟩))) hblocks
    · exact SuranyiAsymptotic.suranyi_gt_cutoff (by omega) hAB hk2 hk_le_A hprod
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega, by omega⟩))))) hblocks
    · exact SuranyiAsymptotic.suranyi_gt_cutoff (by omega) hAB hk2 hk_le_A hprod
        (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega, by omega⟩)))) hblocks
    · exact SuranyiAsymptotic.suranyi_gt_cutoff (by omega) hAB hk2 hk_le_A hprod
        (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega, by omega⟩))) hblocks

/-! ## 5. The range `A ≤ 100000` (`suranyi_gt_cutoff` above each cutoff, kernel-checked sieves below) -/

theorem suranyi_le_100000
    (hg : Global Shape.Local)
    {A B C : ℕ} (hA : 2 ≤ A) (hA_le : A ≤ 100000) (hAB : A ≤ B) (hBC : B + 2 ≤ C)
    (hEq : A.factorial * B.factorial = C.factorial) :
    (A, B, C) = (6, 7, 10) := by
  obtain ⟨hprod, hk_le_A⟩ := suranyi_prod_of_eq hA hAB hBC hEq
  set k := C - B
  have hk_def : C - B = k := rfl
  have hk2 : 2 ≤ k := by omega
  have hk_le_15 : k ≤ 15 := by
    by_cases h700 : 700 ≤ A
    · exact k_bound_of_v2_le_100000 h700 hA_le hAB hBC hEq
    · exact k_bound_of_v2_lt_700 hA (by omega) hAB hBC hEq
  have hblocks : ∀ e ∈ SuranyiAsymptotic.blocks B k,
      (if e.swap then (0.14899 : ℝ) else 0.31718) * Real.log e.Q
        + (if e.swap then (0.31718 : ℝ) else 0.14899) * Real.log e.L
        - ∑ p ∈ (e.Q * e.L).primeFactors,
            SuranyiAsymptotic.blockDeficit e.Q e.L e.swap p * Real.log (p : ℝ)
        ≤ max (Real.log e.L / 3) 8.8 + 7 := by
    intro e he
    have hv := SuranyiAsymptotic.blocks_valid B k e he
    exact degreeSix_piecewise e.swap hg hv.1 hv.2.1
  interval_cases k
  · by_cases h45 : 45000 < A
    · exact False.elim (SuranyiAsymptotic.suranyi_gt_cutoff (by omega) hAB hk2 hk_le_A hprod
        (Or.inl ⟨rfl, h45⟩) hblocks)
    · have hEq2 : A.factorial = (B + 1) * (B + 2) := by
        simpa [Finset.prod_range_succ, mul_assoc] using hprod
      exact False.elim (SuranyiSieve.suranyi_k2_le_45000 hA (by omega) hAB hEq2)
  · by_cases h6 : 6000 < A
    · exact False.elim (SuranyiAsymptotic.suranyi_gt_cutoff (by omega) hAB hk2 hk_le_A hprod
        (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega, h6⟩))) hblocks)
    · have hsol := SuranyiSieve.suranyi_mod0_le_6000 (by simp) hA (by omega) hAB hprod
      rcases hsol with ⟨rfl, rfl, hk3⟩
      have hC10 : C = 10 := by omega
      subst hC10
      rfl
  · by_cases h15 : 15000 < A
    · exact False.elim (SuranyiAsymptotic.suranyi_gt_cutoff (by omega) hAB hk2 hk_le_A hprod
        (Or.inr (Or.inl ⟨rfl, h15⟩)) hblocks)
    · have hEq4 : A.factorial = (B + 1) * (B + 2) * (B + 3) * (B + 4) := by
        simpa [Finset.prod_range_succ, mul_assoc] using hprod
      exact False.elim (SuranyiSieve.suranyi_k4_le_15000 hA (by omega) hAB hEq4)
  · by_cases h11 : 11000 < A
    · exact False.elim (SuranyiAsymptotic.suranyi_gt_cutoff (by omega) hAB hk2 hk_le_A hprod
        (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega, h11⟩)))) hblocks)
    · exact False.elim (SuranyiSieve.suranyi_mod2_le_11000 (by simp) hA (by omega) hAB hprod)
  · by_cases h6 : 6000 < A
    · exact False.elim (SuranyiAsymptotic.suranyi_gt_cutoff (by omega) hAB hk2 hk_le_A hprod
        (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega, h6⟩))) hblocks)
    · have hsol := SuranyiSieve.suranyi_mod0_le_6000 (by simp) hA (by omega) hAB hprod
      rcases hsol with ⟨_, _, hk3⟩
      omega
  · by_cases h10 : 10000 < A
    · exact False.elim (SuranyiAsymptotic.suranyi_gt_cutoff (by omega) hAB hk2 hk_le_A hprod
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega, h10⟩))))) hblocks)
    · exact False.elim (SuranyiSieve.suranyi_mod1_le_10000 (by simp) hA (by omega) hAB hprod)
  · by_cases h11 : 11000 < A
    · exact False.elim (SuranyiAsymptotic.suranyi_gt_cutoff (by omega) hAB hk2 hk_le_A hprod
        (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega, h11⟩)))) hblocks)
    · exact False.elim (SuranyiSieve.suranyi_mod2_le_11000 (by simp) hA (by omega) hAB hprod)
  · by_cases h6 : 6000 < A
    · exact False.elim (SuranyiAsymptotic.suranyi_gt_cutoff (by omega) hAB hk2 hk_le_A hprod
        (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega, h6⟩))) hblocks)
    · have hsol := SuranyiSieve.suranyi_mod0_le_6000 (by simp) hA (by omega) hAB hprod
      rcases hsol with ⟨_, _, hk3⟩
      omega
  · by_cases h10 : 10000 < A
    · exact False.elim (SuranyiAsymptotic.suranyi_gt_cutoff (by omega) hAB hk2 hk_le_A hprod
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega, h10⟩))))) hblocks)
    · exact False.elim (SuranyiSieve.suranyi_mod1_le_10000 (by simp) hA (by omega) hAB hprod)
  · by_cases h11 : 11000 < A
    · exact False.elim (SuranyiAsymptotic.suranyi_gt_cutoff (by omega) hAB hk2 hk_le_A hprod
        (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega, h11⟩)))) hblocks)
    · exact False.elim (SuranyiSieve.suranyi_mod2_le_11000 (by simp) hA (by omega) hAB hprod)
  · by_cases h6 : 6000 < A
    · exact False.elim (SuranyiAsymptotic.suranyi_gt_cutoff (by omega) hAB hk2 hk_le_A hprod
        (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega, h6⟩))) hblocks)
    · have hsol := SuranyiSieve.suranyi_mod0_le_6000 (by simp) hA (by omega) hAB hprod
      rcases hsol with ⟨_, _, hk3⟩
      omega
  · by_cases h10 : 10000 < A
    · exact False.elim (SuranyiAsymptotic.suranyi_gt_cutoff (by omega) hAB hk2 hk_le_A hprod
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega, h10⟩))))) hblocks)
    · exact False.elim (SuranyiSieve.suranyi_mod1_le_10000 (by simp) hA (by omega) hAB hprod)
  · by_cases h11 : 11000 < A
    · exact False.elim (SuranyiAsymptotic.suranyi_gt_cutoff (by omega) hAB hk2 hk_le_A hprod
        (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega, h11⟩)))) hblocks)
    · exact False.elim (SuranyiSieve.suranyi_mod2_le_11000 (by simp) hA (by omega) hAB hprod)
  · by_cases h6 : 6000 < A
    · exact False.elim (SuranyiAsymptotic.suranyi_gt_cutoff (by omega) hAB hk2 hk_le_A hprod
        (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega, h6⟩))) hblocks)
    · have hsol := SuranyiSieve.suranyi_mod0_le_6000 (by simp) hA (by omega) hAB hprod
      rcases hsol with ⟨_, _, hk3⟩
      omega

/-! ## 6. Surányi's conjecture -/

theorem suranyi_complete
    {A B C : ℕ} (hA : 2 ≤ A) (hAB : A ≤ B) (hBC : B + 2 ≤ C)
    (hEq : A.factorial * B.factorial = C.factorial) :
    (A, B, C) = (6, 7, 10) := by
  by_cases h100k : A ≤ 100000
  · exact suranyi_le_100000 (global_of_spectral @Spectral.inequality Cyclic.localBridge) hA h100k hAB hBC hEq
  · push Not at h100k
    exact False.elim (suranyi_gt_100000 (global_of_spectral @Spectral.inequality Cyclic.localBridge) h100k hAB hBC hEq)

end Suranyi
