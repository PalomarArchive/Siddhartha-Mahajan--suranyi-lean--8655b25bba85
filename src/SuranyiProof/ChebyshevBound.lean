/-
  Elementary explicit Chebyshev bounds, from the weights `[1, 2, 3, 5, 30]` and
  `ArithmeticFunction.vonMangoldt_sum`:
  `θ(x) ≤ ψ(x) ≤ 1.1056 x + 2 (log x)² + 10 log x + 35` (`theta_le_chebyshev`) and
  `θ(x) ≥ 0.9212 x - 1.1056 √x - 2.2112 x^(1/3) - 0.81 (log x)² - 14.4 log x - 115`
  (`theta_ge_chebyshev`), for `x ≥ 2`.
-/


module

public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import OAI.NumberTheory.Beal.Numerics

@[expose] public section

namespace ChebyshevBound

open Real Chebyshev ArithmeticFunction

noncomputable def T (n : ℕ) : ℝ := ∑ k ∈ Finset.Icc 1 n, Real.log k

lemma T_succ (n : ℕ) : T (n + 1) = T n + Real.log (n + 1) := by
  simp only [T, Finset.sum_Icc_succ_top (Nat.succ_pos n)]
  push_cast; rfl

lemma T_bound_lo : ∀ (n : ℕ), (n : ℝ) * Real.log n - n ≤ T n
  | 0 => by simp [T]
  | 1 => by simp [T]
  | n + 2 => by
    have ih := T_bound_lo (n + 1)
    rw [T_succ]
    set m : ℝ := ((n + 1 : ℕ) : ℝ)
    have hm_pos : (0 : ℝ) < m := by dsimp [m]; positivity
    have hlog : Real.log (m + 1) - Real.log m ≤ 1 / m := by
      rw [← Real.log_div (by positivity) hm_pos.ne', show (m + 1) / m = 1 + 1 / m by field_simp]
      linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + 1 / m by positivity)]
    have hmul : m * (Real.log (m + 1) - Real.log m) ≤ 1 := by
      calc m * (Real.log (m + 1) - Real.log m) ≤ m * (1 / m) := by gcongr
        _ = 1 := mul_one_div_cancel hm_pos.ne'
    have hm1 : ((n + 2 : ℕ) : ℝ) = m + 1 := by dsimp [m]; push_cast; ring
    have hm_eq : ((n + 1 : ℕ) : ℝ) = m := rfl
    rw [hm1]
    have halg : (m + 1) * Real.log (m + 1) - (m + 1) =
        (m * Real.log m - m) + m * (Real.log (m + 1) - Real.log m) + Real.log (m + 1) - 1 := by ring
    linarith

lemma T_bound_hi : ∀ (n : ℕ), 1 ≤ n → T n ≤ (n : ℝ) * Real.log n - n + Real.log n + 1
  | 0, hn => by omega
  | 1, _ => by simp [T]
  | n + 2, _ => by
    have ih := T_bound_hi (n + 1) (by omega)
    rw [T_succ]
    set m : ℝ := ((n + 1 : ℕ) : ℝ)
    have hm_pos : (0 : ℝ) < m := by dsimp [m]; positivity
    have hlog : 1 / (m + 1) ≤ Real.log (m + 1) - Real.log m := by
      have h1 : Real.log (m / (m + 1)) ≤ m / (m + 1) - 1 :=
        Real.log_le_sub_one_of_pos (by positivity)
      rw [Real.log_div hm_pos.ne' (by positivity)] at h1
      have h2 : m / (m + 1) - 1 = -(1 / (m + 1)) := by field_simp; ring
      linarith
    have hmul : 1 ≤ (m + 1) * (Real.log (m + 1) - Real.log m) := by
      calc 1 = (m + 1) * (1 / (m + 1)) := (mul_one_div_cancel (by positivity)).symm
        _ ≤ (m + 1) * (Real.log (m + 1) - Real.log m) := by gcongr
    have hm1 : ((n + 2 : ℕ) : ℝ) = m + 1 := by dsimp [m]; push_cast; ring
    have hm_eq : ((n + 1 : ℕ) : ℝ) = m := rfl
    rw [hm1]
    have halg : (m + 1) * Real.log (m + 1) - (m + 1) + Real.log (m + 1) + 1 =
        (m * Real.log m - m + Real.log m + 1) + (m + 1) * (Real.log (m + 1) - Real.log m) +
        Real.log (m + 1) - 1 := by ring
    have hlog_nn : 0 ≤ Real.log (m + 1) - Real.log m := by
      have : 0 < 1 / (m + 1) := by positivity
      linarith
    linarith

lemma T_eq_sum_vonMangoldt (n : ℕ) :
    T n = ∑ d ∈ Finset.Icc 1 n, Λ d * ((n / d : ℕ) : ℝ) := by
  unfold T
  have h1 : ∑ k ∈ Finset.Icc 1 n, Real.log k =
      ∑ k ∈ Finset.Icc 1 n, ∑ d ∈ k.divisors, Λ d := by
    refine Finset.sum_congr rfl fun k _ => (vonMangoldt_sum (n := k)).symm
  rw [h1]
  have h2 : ∑ k ∈ Finset.Icc 1 n, ∑ d ∈ k.divisors, Λ d =
      ∑ k ∈ Finset.Icc 1 n, ∑ d ∈ Finset.Icc 1 n, if d ∣ k then Λ d else 0 := by
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext d
    simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hkn : k ≤ n := (Finset.mem_Icc.mp hk).2
    constructor
    · rintro ⟨hd, hk0⟩
      exact ⟨⟨Nat.pos_of_ne_zero (fun h => by simp [h] at hd; omega),
        (Nat.le_of_dvd (by omega) hd).trans hkn⟩, hd⟩
    · rintro ⟨⟨hd1, _⟩, hd⟩
      exact ⟨hd, by omega⟩
  rw [h2, Finset.sum_comm]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_comm]
  congr 1
  have hcard : (Finset.filter (fun k => d ∣ k) (Finset.Icc 1 n)).card = n / d := by
    have : Finset.filter (fun k => d ∣ k) (Finset.Icc 1 n) =
        (Finset.Icc 1 (n / d)).image (fun q => d * q) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
      constructor
      · rintro ⟨⟨hk1, hkn⟩, q, rfl⟩
        exact ⟨q, ⟨by nlinarith, (Nat.le_div_iff_mul_le hd1).mpr (by linarith)⟩, rfl⟩
      · rintro ⟨q, ⟨hq1, hqn⟩, rfl⟩
        exact ⟨⟨by nlinarith, mul_comm d q ▸ (Nat.le_div_iff_mul_le hd1).mp hqn⟩, ⟨q, rfl⟩⟩
    have hinj : Function.Injective (fun q => d * q) :=
      fun a b h => Nat.eq_of_mul_eq_mul_left hd1 h
    rw [this, Finset.card_image_of_injective _ hinj, Nat.card_Icc]
    simp
  rw [hcard]

private lemma cheb_coeff_nonneg (x : ℕ) :
    (0 : ℤ) ≤ (x : ℤ) - (x / 2 : ℕ) - (x / 3 : ℕ) - (x / 5 : ℕ) + (x / 30 : ℕ) := by omega

private lemma cheb_coeff_pos {x : ℕ} (hx1 : 1 ≤ x) (hx5 : x ≤ 5) :
    (1 : ℤ) ≤ (x : ℤ) - (x / 2 : ℕ) - (x / 3 : ℕ) - (x / 5 : ℕ) + (x / 30 : ℕ) := by omega

lemma psi_sub_psi_div6_le (n : ℕ) :
    ψ n - ψ (n / 6 : ℕ) ≤ T n - T (n / 2) - T (n / 3) - T (n / 5) + T (n / 30) := by
  have hsub : ψ n - ψ (n / 6 : ℕ) =
      ∑ d ∈ Finset.Icc (n / 6 + 1) n, Λ d := by
    rw [Chebyshev.psi_eq_sum_Icc, Chebyshev.psi_eq_sum_Icc]
    rw [Nat.floor_natCast n, Nat.floor_natCast (n / 6)]
    have hsplit (m : ℕ) : ∑ d ∈ Finset.Icc 0 m, Λ d = ∑ d ∈ Finset.Icc 1 m, Λ d := by
      have h0 : Finset.Icc 0 m = insert 0 (Finset.Icc 1 m) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [h0, Finset.sum_insert (by simp), ArithmeticFunction.map_zero, zero_add]
    rw [hsplit n, hsplit (n / 6)]
    rw [← Finset.Ico_succ_right_eq_Icc, ← Finset.Ico_succ_right_eq_Icc,
      ← Finset.Ico_succ_right_eq_Icc]
    have hle : n / 6 ≤ n := Nat.div_le_self n 6
    have h1 := Finset.sum_Ico_consecutive (fun d => Λ d) (show 1 ≤ Order.succ (n / 6) by
      rw [Order.succ_eq_add_one]; omega)
      (show Order.succ (n / 6) ≤ Order.succ n by rw [Order.succ_eq_add_one, Order.succ_eq_add_one]; omega)
    simp only [Order.succ_eq_add_one] at h1 ⊢
    linarith
  have hT : T n - T (n / 2) - T (n / 3) - T (n / 5) + T (n / 30) =
      ∑ d ∈ Finset.Icc 1 n, Λ d *
        ((((n / d : ℕ) : ℤ) - ((n / 2 / d : ℕ) : ℤ) - ((n / 3 / d : ℕ) : ℤ) -
          ((n / 5 / d : ℕ) : ℤ) + ((n / 30 / d : ℕ) : ℤ) : ℤ) : ℝ) := by
    have hexpand (m : ℕ) (hm : m ≤ n) :
        T m = ∑ d ∈ Finset.Icc 1 n, Λ d * ((m / d : ℕ) : ℝ) := by
      rw [T_eq_sum_vonMangoldt]
      refine Finset.sum_subset (Finset.Icc_subset_Icc_right hm) fun d hd hnd => ?_
      simp only [Finset.mem_Icc, not_and, not_le] at hnd hd
      rw [Nat.div_eq_of_lt (hnd hd.1), Nat.cast_zero, mul_zero]
    rw [hexpand n le_rfl, hexpand (n / 2) (Nat.div_le_self n 2),
      hexpand (n / 3) (Nat.div_le_self n 3), hexpand (n / 5) (Nat.div_le_self n 5),
      hexpand (n / 30) (Nat.div_le_self n 30)]
    simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    simp only [Int.cast_add, Int.cast_sub, Int.cast_natCast]
    ring
  rw [hsub, hT]
  have hdiv_eq (k d : ℕ) : n / k / d = n / d / k := by
    rw [Nat.div_div_eq_div_mul, mul_comm, ← Nat.div_div_eq_div_mul]
  calc ∑ d ∈ Finset.Icc (n / 6 + 1) n, Λ d
      ≤ ∑ d ∈ Finset.Icc (n / 6 + 1) n, Λ d *
          ((((n / d : ℕ) : ℤ) - ((n / 2 / d : ℕ) : ℤ) - ((n / 3 / d : ℕ) : ℤ) -
            ((n / 5 / d : ℕ) : ℤ) + ((n / 30 / d : ℕ) : ℤ) : ℤ) : ℝ) := by
        refine Finset.sum_le_sum fun d hd => ?_
        have hd1 : n / 6 + 1 ≤ d := (Finset.mem_Icc.mp hd).1
        have hdn : d ≤ n := (Finset.mem_Icc.mp hd).2
        have hx1 : 1 ≤ n / d := Nat.div_pos hdn (by omega)
        have hx5 : n / d ≤ 5 := by
          by_contra h5
          push Not at h5
          have : 6 * d ≤ n := by nlinarith [Nat.div_mul_le_self n d]
          have : d ≤ n / 6 := (Nat.le_div_iff_mul_le (by norm_num)).mpr (by linarith)
          omega
        rw [hdiv_eq 2 d, hdiv_eq 3 d, hdiv_eq 5 d, hdiv_eq 30 d]
        have hcr : (1 : ℝ) ≤ ((((n / d : ℕ) : ℤ) - ((n / d / 2 : ℕ) : ℤ) -
            ((n / d / 3 : ℕ) : ℤ) - ((n / d / 5 : ℕ) : ℤ) + ((n / d / 30 : ℕ) : ℤ) : ℤ) : ℝ) := by
          exact_mod_cast cheb_coeff_pos hx1 hx5
        exact le_mul_of_one_le_right vonMangoldt_nonneg hcr
    _ ≤ ∑ d ∈ Finset.Icc 1 n, Λ d *
          ((((n / d : ℕ) : ℤ) - ((n / 2 / d : ℕ) : ℤ) - ((n / 3 / d : ℕ) : ℤ) -
            ((n / 5 / d : ℕ) : ℤ) + ((n / 30 / d : ℕ) : ℤ) : ℤ) : ℝ) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_left (by omega)) ?_
        intro d _ _
        rw [hdiv_eq 2 d, hdiv_eq 3 d, hdiv_eq 5 d, hdiv_eq 30 d]
        have hc : (0 : ℝ) ≤ ((((n / d : ℕ) : ℤ) - ((n / d / 2 : ℕ) : ℤ) -
            ((n / d / 3 : ℕ) : ℤ) - ((n / d / 5 : ℕ) : ℤ) + ((n / d / 30 : ℕ) : ℤ) : ℤ) : ℝ) := by
          exact_mod_cast cheb_coeff_nonneg (n / d)
        exact mul_nonneg vonMangoldt_nonneg hc

private lemma T_div_lo (n k : ℕ) (hk : 1 ≤ k) (hn : k ≤ n) :
    ((n : ℝ) / k) * Real.log ((n : ℝ) / k) - (n : ℝ) / k - Real.log n - 1 ≤ T (n / k) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hnk_pos : (0 : ℝ) < (n : ℝ) / k := div_pos hn_pos hk_pos
  have hm_ge1 : 1 ≤ n / k := Nat.div_pos hn hk
  have hm_le : ((n / k : ℕ) : ℝ) ≤ (n : ℝ) / k := Nat.cast_div_le
  have hm_gt : (n : ℝ) / k - 1 < ((n / k : ℕ) : ℝ) := by
    have : n < k * (n / k + 1) := by linarith [Nat.lt_div_mul_add hk (a := n)]
    rw [sub_lt_iff_lt_add, div_lt_iff₀ hk_pos]
    exact_mod_cast (by linarith : n < (n / k + 1) * k)
  have hm_pos : (0 : ℝ) < ((n / k : ℕ) : ℝ) := by exact_mod_cast hm_ge1
  have hlog : ((n / k : ℕ) : ℝ) * (Real.log ((n : ℝ) / k) - Real.log ((n / k : ℕ) : ℝ)) ≤ 1 := by
    rw [← Real.log_div hnk_pos.ne' hm_pos.ne']
    have h1 : Real.log (((n : ℝ) / k) / ((n / k : ℕ) : ℝ)) ≤ ((n : ℝ) / k) / ((n / k : ℕ) : ℝ) - 1 :=
      Real.log_le_sub_one_of_pos (div_pos hnk_pos hm_pos)
    calc ((n / k : ℕ) : ℝ) * Real.log (((n : ℝ) / k) / ((n / k : ℕ) : ℝ))
        ≤ ((n / k : ℕ) : ℝ) * (((n : ℝ) / k) / ((n / k : ℕ) : ℝ) - 1) := by gcongr
      _ = (n : ℝ) / k - ((n / k : ℕ) : ℝ) := by field_simp
      _ ≤ 1 := by linarith
  have hlog_nk_nn : 0 ≤ Real.log ((n : ℝ) / k) := by
    apply Real.log_nonneg
    rw [one_le_div hk_pos]
    exact_mod_cast hn
  have hlog_le : Real.log ((n : ℝ) / k) ≤ Real.log n := by
    apply Real.log_le_log hnk_pos
    exact div_le_self hn_pos.le (by exact_mod_cast hk)
  have hprod : ((n : ℝ) / k) * Real.log ((n : ℝ) / k) - Real.log n ≤
      ((n / k : ℕ) : ℝ) * Real.log ((n : ℝ) / k) := by
    have h1 : ((n : ℝ) / k - ((n / k : ℕ) : ℝ)) * Real.log ((n : ℝ) / k) ≤ 1 * Real.log n :=
      mul_le_mul (by linarith) hlog_le hlog_nk_nn (by norm_num)
    linarith
  linarith [T_bound_lo (n / k)]

private lemma T_div_hi (n : ℕ) (hn : 1 ≤ n) :
    T (n / 30) ≤ ((n : ℝ) / 30) * Real.log ((n : ℝ) / 30) - (n : ℝ) / 30 + Real.log n + 5 := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  by_cases h30 : n < 30
  · rw [Nat.div_eq_of_lt h30]
    simp only [T, Finset.Icc_eq_empty_of_lt (by omega : 1 > 0), Finset.sum_empty]
    have hlog30 : Real.log 30 ≤ 3.5 := by beal_num
    have hlog_ge : -Real.log 30 ≤ Real.log ((n : ℝ) / 30) := by
      rw [Real.log_div hn_pos.ne' (by norm_num)]
      linarith [Real.log_nonneg (by exact_mod_cast hn : (1 : ℝ) ≤ n)]
    have h1 : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
    have h2 : (n : ℝ) / 30 ≤ 1 := by
      rw [div_le_one (by norm_num)]; exact_mod_cast h30.le
    nlinarith [show (0 : ℝ) ≤ (n : ℝ) / 30 by positivity]
  · push Not at h30
    have hm_ge1 : 1 ≤ n / 30 := Nat.div_pos h30 (by norm_num)
    have hhi := T_bound_hi (n / 30) hm_ge1
    have hm_le : ((n / 30 : ℕ) : ℝ) ≤ (n : ℝ) / 30 := Nat.cast_div_le
    have hm_pos : (0 : ℝ) < ((n / 30 : ℕ) : ℝ) := by exact_mod_cast hm_ge1
    have hlog_m : Real.log ((n / 30 : ℕ) : ℝ) ≤ Real.log ((n : ℝ) / 30) :=
      Real.log_le_log hm_pos hm_le
    have hlog_n : Real.log ((n : ℝ) / 30) ≤ Real.log n :=
      Real.log_le_log (by positivity) (div_le_self hn_pos.le (by norm_num))
    have hlog_m_n : Real.log ((n / 30 : ℕ) : ℝ) ≤ Real.log n := hlog_m.trans hlog_n
    have h0 : 0 ≤ Real.log ((n : ℝ) / 30) := by
      apply Real.log_nonneg; rw [one_le_div (by norm_num)]; exact_mod_cast h30
    have h1 : ((n / 30 : ℕ) : ℝ) * Real.log ((n / 30 : ℕ) : ℝ) ≤
        ((n : ℝ) / 30) * Real.log ((n : ℝ) / 30) := by
      calc ((n / 30 : ℕ) : ℝ) * Real.log ((n / 30 : ℕ) : ℝ)
          ≤ ((n / 30 : ℕ) : ℝ) * Real.log ((n : ℝ) / 30) := by gcongr
        _ ≤ ((n : ℝ) / 30) * Real.log ((n : ℝ) / 30) := by gcongr
    have h2 : (n : ℝ) / 30 - 1 < ((n / 30 : ℕ) : ℝ) := by
      have : n < 30 * (n / 30 + 1) := by linarith [Nat.lt_div_mul_add (by norm_num : 0 < 30) (a := n)]
      rw [sub_lt_iff_lt_add, div_lt_iff₀ (by norm_num)]
      exact_mod_cast (by linarith : n < (n / 30 + 1) * 30)
    linarith

lemma psi_le_chebyshev : ∀ (n : ℕ), 1 ≤ n →
    ψ n ≤ 1.1056 * (n : ℝ) + 2 * (Real.log n) ^ 2 + 10 * Real.log n + 35 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h N ih_all =>
    intro hN1
    by_cases hN5 : N < 6
    · have hpsi : ψ (N : ℕ) ≤ 5 * Real.log 5 := by
        calc ψ (N : ℕ) ≤ ψ 5 := Chebyshev.psi_mono (by exact_mod_cast (by omega : N ≤ 5))
          _ ≤ (Nat.primeCounting 5 : ℝ) * Real.log 5 := Chebyshev.psi_le_primeCounting_mul_log 5
          _ ≤ 5 * Real.log 5 := by
              gcongr
              exact_mod_cast (by decide : Nat.primeCounting 5 ≤ 5)
      have hlog5 : Real.log 5 ≤ 2 := by beal_num
      have hsq_nn : 0 ≤ (Real.log (N : ℝ)) ^ 2 := sq_nonneg _
      have hlog_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN1)
      have hn_nn : (0 : ℝ) ≤ (N : ℝ) := by positivity
      linarith
    · push Not at hN5
      have hN6 : 6 ≤ N := hN5
      have hdiv6_ge1 : 1 ≤ N / 6 := Nat.div_pos hN6 (by norm_num)
      have hdiv6_lt : N / 6 < N := Nat.div_lt_self (by omega) (by norm_num)
      have ih := ih_all (N / 6) hdiv6_lt hdiv6_ge1
      have hsub := psi_sub_psi_div6_le N
      have hTn := T_bound_hi N hN1
      have hT2 := T_div_lo N 2 (by norm_num) (by omega)
      have hT3 := T_div_lo N 3 (by norm_num) (by omega)
      have hT5 := T_div_lo N 5 (by norm_num) (by omega)
      have hT30 := T_div_hi N hN1
      push_cast at hT2 hT3 hT5
      have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN1
      have hlog_sub (k : ℝ) (hk : 0 < k) :
          Real.log ((N : ℝ) / k) = Real.log N - Real.log k :=
        Real.log_div hN_pos.ne' hk.ne'
      rw [hlog_sub 2 (by norm_num)] at hT2
      rw [hlog_sub 3 (by norm_num)] at hT3
      rw [hlog_sub 5 (by norm_num)] at hT5
      rw [hlog_sub 30 (by norm_num)] at hT30
      have hcomb : T N - T (N / 2) - T (N / 3) - T (N / 5) + T (N / 30) ≤
          (1 / 2 * Real.log 2 + 1 / 3 * Real.log 3 + 1 / 5 * Real.log 5 -
            1 / 30 * Real.log 30) * (N : ℝ) + 5 * Real.log N + 9 := by
        linarith
      have hconst : 1 / 2 * Real.log 2 + 1 / 3 * Real.log 3 + 1 / 5 * Real.log 5 -
          1 / 30 * Real.log 30 ≤ 0.92130 := by beal_num
      have hmul : (1 / 2 * Real.log 2 + 1 / 3 * Real.log 3 + 1 / 5 * Real.log 5 -
          1 / 30 * Real.log 30) * (N : ℝ) ≤ 0.92130 * (N : ℝ) := by gcongr
      have hdiv6_le : ((N / 6 : ℕ) : ℝ) ≤ (N : ℝ) / 6 := Nat.cast_div_le
      have h11 : 1.1056 * ((N / 6 : ℕ) : ℝ) ≤ 1.1056 * ((N : ℝ) / 6) := by gcongr
      have hlog_div6_le : Real.log ((N / 6 : ℕ) : ℝ) ≤ Real.log ((N : ℝ) / 6) :=
        Real.log_le_log (by exact_mod_cast hdiv6_ge1) hdiv6_le
      have hlog_div6_nn : 0 ≤ Real.log ((N / 6 : ℕ) : ℝ) :=
        Real.log_nonneg (by exact_mod_cast hdiv6_ge1)
      have hsq_le : (Real.log ((N / 6 : ℕ) : ℝ)) ^ 2 ≤ (Real.log N - Real.log 6) ^ 2 := by
        rw [← hlog_sub 6 (by norm_num)]
        exact pow_le_pow_left₀ hlog_div6_nn hlog_div6_le 2
      have hlin_le : Real.log ((N / 6 : ℕ) : ℝ) ≤ Real.log N - Real.log 6 := by
        rw [← hlog_sub 6 (by norm_num)]; exact hlog_div6_le
      have hlog6_lo : 1.79 ≤ Real.log 6 := by beal_num
      have hlog6_hi : Real.log 6 ≤ 1.80 := by beal_num
      have hlogN_ge : 1.79 ≤ Real.log N := by
        have : Real.log 6 ≤ Real.log N := Real.log_le_log (by norm_num) (by exact_mod_cast hN6)
        linarith
      have hsq_expand : 2 * (Real.log N - Real.log 6) ^ 2 + 10 * (Real.log N - Real.log 6) +
          5 * Real.log N + 9 ≤ 2 * (Real.log N) ^ 2 + 10 * Real.log N := by
        nlinarith
      linarith

theorem theta_le_chebyshev (x : ℝ) (hx : 2 ≤ x) :
    θ x ≤ 1.1056 * x + 2 * (Real.log x) ^ 2 + 10 * Real.log x + 35 := by
  have hx0 : 0 ≤ x := by linarith
  have hfl1 : 1 ≤ ⌊x⌋₊ := Nat.floor_pos.mpr (by linarith)
  have hfl_le : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx0
  have hfl_pos : (0 : ℝ) < ⌊x⌋₊ := by exact_mod_cast hfl1
  have hfl_nn : 0 ≤ Real.log (⌊x⌋₊ : ℝ) := Real.log_nonneg (by exact_mod_cast hfl1)
  have hlog : Real.log (⌊x⌋₊ : ℝ) ≤ Real.log x := Real.log_le_log hfl_pos hfl_le
  have hsq : (Real.log (⌊x⌋₊ : ℝ)) ^ 2 ≤ (Real.log x) ^ 2 := pow_le_pow_left₀ hfl_nn hlog 2
  calc θ x = θ (⌊x⌋₊ : ℝ) := Chebyshev.theta_eq_theta_coe_floor x
    _ ≤ ψ (⌊x⌋₊ : ℝ) := Chebyshev.theta_le_psi _
    _ ≤ 1.1056 * (⌊x⌋₊ : ℝ) + 2 * (Real.log (⌊x⌋₊ : ℝ)) ^ 2 + 10 * Real.log (⌊x⌋₊ : ℝ) + 35 :=
        psi_le_chebyshev ⌊x⌋₊ hfl1
    _ ≤ 1.1056 * x + 2 * (Real.log x) ^ 2 + 10 * Real.log x + 35 := by gcongr

private lemma psi_rpow_le {x : ℝ} (hx : 2 ≤ x) {k : ℕ} (hk : 2 ≤ k) :
    ψ (x ^ ((k : ℝ)⁻¹)) ≤
      1.1056 * (x ^ ((k : ℝ)⁻¹)) + 2 * (Real.log x / k) ^ 2 + 10 * (Real.log x / k) + 35 := by
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  set y := x ^ ((k : ℝ)⁻¹)
  by_cases hy2 : y < 2
  · rw [Chebyshev.psi_eq_zero_of_lt_two hy2]
    have h1 : 0 ≤ y := Real.rpow_nonneg (by linarith) _
    have h2 : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
    positivity
  · push Not at hy2
    have hy0 : 0 ≤ y := by linarith
    have hfl1 : 1 ≤ ⌊y⌋₊ := Nat.floor_pos.mpr (by linarith)
    have hfl_le : (⌊y⌋₊ : ℝ) ≤ y := Nat.floor_le hy0
    have hfl_pos : (0 : ℝ) < ⌊y⌋₊ := by exact_mod_cast hfl1
    have hfl_nn : 0 ≤ Real.log (⌊y⌋₊ : ℝ) := Real.log_nonneg (by exact_mod_cast hfl1)
    have hlog_y : Real.log y = Real.log x / k := by
      rw [show y = x ^ ((k : ℝ)⁻¹) from rfl, Real.log_rpow (by linarith), inv_mul_eq_div]
    have hlog_le : Real.log (⌊y⌋₊ : ℝ) ≤ Real.log x / k :=
      (Real.log_le_log hfl_pos hfl_le).trans_eq hlog_y
    have hsq : (Real.log (⌊y⌋₊ : ℝ)) ^ 2 ≤ (Real.log x / k) ^ 2 :=
      pow_le_pow_left₀ hfl_nn hlog_le 2
    calc ψ y = ψ (⌊y⌋₊ : ℝ) := Chebyshev.psi_eq_psi_coe_floor y
      _ ≤ 1.1056 * (⌊y⌋₊ : ℝ) + 2 * (Real.log (⌊y⌋₊ : ℝ)) ^ 2 + 10 * Real.log (⌊y⌋₊ : ℝ) + 35 :=
          psi_le_chebyshev ⌊y⌋₊ hfl1
      _ ≤ 1.1056 * y + 2 * (Real.log x / k) ^ 2 + 10 * (Real.log x / k) + 35 := by gcongr

private lemma cheb_coeff_le_one (x : ℕ) :
    (x : ℤ) - (x / 2 : ℕ) - (x / 3 : ℕ) - (x / 5 : ℕ) + (x / 30 : ℕ) ≤ 1 := by omega

theorem theta_ge_chebyshev (x : ℝ) (hx : 2 ≤ x) :
    0.9212 * x - 1.1056 * √x - 2.2112 * (x ^ ((1 : ℝ) / 3)) -
      0.81 * (Real.log x) ^ 2 - 14.4 * Real.log x - 115 ≤ θ x := by
  have hx0 : 0 ≤ x := by linarith
  set N := ⌊x⌋₊
  have hN2 : 2 ≤ N := Nat.le_floor (by norm_num; linarith)
  have hN1 : 1 ≤ N := by omega
  have hT_le : T N - T (N / 2) - T (N / 3) - T (N / 5) + T (N / 30) ≤ ψ N := by
    have hexpand (m : ℕ) (hm : m ≤ N) :
        T m = ∑ d ∈ Finset.Icc 1 N, Λ d * ((m / d : ℕ) : ℝ) := by
      rw [T_eq_sum_vonMangoldt]
      refine Finset.sum_subset (Finset.Icc_subset_Icc_right hm) fun d hd hnd => ?_
      simp only [Finset.mem_Icc, not_and, not_le] at hnd hd
      rw [Nat.div_eq_of_lt (hnd hd.1), Nat.cast_zero, mul_zero]
    rw [hexpand N le_rfl, hexpand (N / 2) (Nat.div_le_self N 2),
      hexpand (N / 3) (Nat.div_le_self N 3), hexpand (N / 5) (Nat.div_le_self N 5),
      hexpand (N / 30) (Nat.div_le_self N 30)]
    simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    have hdiv_eq (k d : ℕ) : N / k / d = N / d / k := by
      rw [Nat.div_div_eq_div_mul, mul_comm, ← Nat.div_div_eq_div_mul]
    calc ∑ d ∈ Finset.Icc 1 N, (Λ d * ((N / d : ℕ) : ℝ) - Λ d * ((N / 2 / d : ℕ) : ℝ) -
            Λ d * ((N / 3 / d : ℕ) : ℝ) - Λ d * ((N / 5 / d : ℕ) : ℝ) + Λ d * ((N / 30 / d : ℕ) : ℝ))
        = ∑ d ∈ Finset.Icc 1 N, Λ d *
            ((((N / d : ℕ) : ℤ) - ((N / d / 2 : ℕ) : ℤ) - ((N / d / 3 : ℕ) : ℤ) -
              ((N / d / 5 : ℕ) : ℤ) + ((N / d / 30 : ℕ) : ℤ) : ℤ) : ℝ) := by
          refine Finset.sum_congr rfl fun d _ => ?_
          rw [hdiv_eq 2 d, hdiv_eq 3 d, hdiv_eq 5 d, hdiv_eq 30 d]
          simp only [Int.cast_add, Int.cast_sub, Int.cast_natCast]; ring
      _ ≤ ∑ d ∈ Finset.Icc 1 N, Λ d := by
          refine Finset.sum_le_sum fun d _ => ?_
          have h1 : ((((N / d : ℕ) : ℤ) - ((N / d / 2 : ℕ) : ℤ) - ((N / d / 3 : ℕ) : ℤ) -
              ((N / d / 5 : ℕ) : ℤ) + ((N / d / 30 : ℕ) : ℤ) : ℤ) : ℝ) ≤ 1 := by
            exact_mod_cast cheb_coeff_le_one (N / d)
          exact mul_le_of_le_one_right vonMangoldt_nonneg h1
      _ = ψ N := by
          rw [Chebyshev.psi_eq_sum_Icc, Nat.floor_natCast N]
          have h0 : Finset.Icc 0 N = insert 0 (Finset.Icc 1 N) := by
            ext d; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [h0, Finset.sum_insert (by simp), ArithmeticFunction.map_zero, zero_add]
  have hTn := T_bound_lo N
  have hT2 := T_bound_hi (N / 2) (Nat.div_pos hN2 (by norm_num))
  have hT3 : T (N / 3) ≤ ((N : ℝ) / 3) * Real.log ((N : ℝ) / 3) - (N : ℝ) / 3 + Real.log N + 3 := by
    by_cases h3 : N < 3
    · rw [Nat.div_eq_of_lt h3]
      simp only [T, Finset.Icc_eq_empty_of_lt (by omega : 1 > 0), Finset.sum_empty]
      have hlog3 : Real.log 3 ≤ 1.11 := by beal_num
      have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN1
      have : -Real.log 3 ≤ Real.log ((N : ℝ) / 3) := by
        rw [Real.log_div hN_pos.ne' (by norm_num)]; linarith [Real.log_nonneg (by exact_mod_cast hN1 : (1 : ℝ) ≤ N)]
      have : (N : ℝ) / 3 ≤ 1 := by rw [div_le_one (by norm_num)]; exact_mod_cast h3.le
      have : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN1)
      nlinarith [show (0 : ℝ) ≤ (N : ℝ) / 3 by positivity]
    · push Not at h3
      have hm1 : 1 ≤ N / 3 := Nat.div_pos h3 (by norm_num)
      have hhi := T_bound_hi (N / 3) hm1
      have hm_le : ((N / 3 : ℕ) : ℝ) ≤ (N : ℝ) / 3 := Nat.cast_div_le
      have hm_pos : (0 : ℝ) < ((N / 3 : ℕ) : ℝ) := by exact_mod_cast hm1
      have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN1
      have h0 : 0 ≤ Real.log ((N : ℝ) / 3) := by
        apply Real.log_nonneg; rw [one_le_div (by norm_num)]; exact_mod_cast h3
      have hlog_m : Real.log ((N / 3 : ℕ) : ℝ) ≤ Real.log ((N : ℝ) / 3) := Real.log_le_log hm_pos hm_le
      have hlog_n : Real.log ((N : ℝ) / 3) ≤ Real.log N :=
        Real.log_le_log (by positivity) (div_le_self hN_pos.le (by norm_num))
      have h1 : ((N / 3 : ℕ) : ℝ) * Real.log ((N / 3 : ℕ) : ℝ) ≤
          ((N : ℝ) / 3) * Real.log ((N : ℝ) / 3) := by
        calc ((N / 3 : ℕ) : ℝ) * Real.log ((N / 3 : ℕ) : ℝ)
            ≤ ((N / 3 : ℕ) : ℝ) * Real.log ((N : ℝ) / 3) := by gcongr
          _ ≤ ((N : ℝ) / 3) * Real.log ((N : ℝ) / 3) := by gcongr
      have h2 : (N : ℝ) / 3 - 1 < ((N / 3 : ℕ) : ℝ) := by
        have : N < 3 * (N / 3 + 1) := by linarith [Nat.lt_div_mul_add (by norm_num : 0 < 3) (a := N)]
        rw [sub_lt_iff_lt_add, div_lt_iff₀ (by norm_num)]; exact_mod_cast (by linarith : N < (N / 3 + 1) * 3)
      linarith
  have hT5 : T (N / 5) ≤ ((N : ℝ) / 5) * Real.log ((N : ℝ) / 5) - (N : ℝ) / 5 + Real.log N + 3 := by
    by_cases h5 : N < 5
    · rw [Nat.div_eq_of_lt h5]
      simp only [T, Finset.Icc_eq_empty_of_lt (by omega : 1 > 0), Finset.sum_empty]
      have hlog5 : Real.log 5 ≤ 1.62 := by beal_num
      have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN1
      have : -Real.log 5 ≤ Real.log ((N : ℝ) / 5) := by
        rw [Real.log_div hN_pos.ne' (by norm_num)]; linarith [Real.log_nonneg (by exact_mod_cast hN1 : (1 : ℝ) ≤ N)]
      have : (N : ℝ) / 5 ≤ 1 := by rw [div_le_one (by norm_num)]; exact_mod_cast h5.le
      have : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN1)
      nlinarith [show (0 : ℝ) ≤ (N : ℝ) / 5 by positivity]
    · push Not at h5
      have hm1 : 1 ≤ N / 5 := Nat.div_pos h5 (by norm_num)
      have hhi := T_bound_hi (N / 5) hm1
      have hm_le : ((N / 5 : ℕ) : ℝ) ≤ (N : ℝ) / 5 := Nat.cast_div_le
      have hm_pos : (0 : ℝ) < ((N / 5 : ℕ) : ℝ) := by exact_mod_cast hm1
      have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN1
      have h0 : 0 ≤ Real.log ((N : ℝ) / 5) := by
        apply Real.log_nonneg; rw [one_le_div (by norm_num)]; exact_mod_cast h5
      have hlog_m : Real.log ((N / 5 : ℕ) : ℝ) ≤ Real.log ((N : ℝ) / 5) := Real.log_le_log hm_pos hm_le
      have hlog_n : Real.log ((N : ℝ) / 5) ≤ Real.log N :=
        Real.log_le_log (by positivity) (div_le_self hN_pos.le (by norm_num))
      have h1 : ((N / 5 : ℕ) : ℝ) * Real.log ((N / 5 : ℕ) : ℝ) ≤
          ((N : ℝ) / 5) * Real.log ((N : ℝ) / 5) := by
        calc ((N / 5 : ℕ) : ℝ) * Real.log ((N / 5 : ℕ) : ℝ)
            ≤ ((N / 5 : ℕ) : ℝ) * Real.log ((N : ℝ) / 5) := by gcongr
          _ ≤ ((N : ℝ) / 5) * Real.log ((N : ℝ) / 5) := by gcongr
      have h2 : (N : ℝ) / 5 - 1 < ((N / 5 : ℕ) : ℝ) := by
        have : N < 5 * (N / 5 + 1) := by linarith [Nat.lt_div_mul_add (by norm_num : 0 < 5) (a := N)]
        rw [sub_lt_iff_lt_add, div_lt_iff₀ (by norm_num)]; exact_mod_cast (by linarith : N < (N / 5 + 1) * 5)
      linarith
  have hT30 : ((N : ℝ) / 30) * Real.log ((N : ℝ) / 30) - (N : ℝ) / 30 - Real.log N - 1 ≤ T (N / 30) := by
    by_cases h30 : N < 30
    · have : T (N / 30) = 0 := by
        rw [Nat.div_eq_of_lt h30]
        simp [T]
      rw [this]
      have hlog_neg : Real.log ((N : ℝ) / 30) ≤ 0 := by
        apply Real.log_nonpos (by positivity)
        rw [div_le_one (by norm_num)]; exact_mod_cast h30.le
      have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN1
      have h1 : ((N : ℝ) / 30) * Real.log ((N : ℝ) / 30) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) hlog_neg
      have h2 : (N : ℝ) / 30 ≤ 1 := by rw [div_le_one (by norm_num)]; exact_mod_cast h30.le
      have h3 : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN1)
      linarith
    · exact T_div_lo N 30 (by norm_num) (by omega)
  have hT2' : T (N / 2) ≤ ((N : ℝ) / 2) * Real.log ((N : ℝ) / 2) - (N : ℝ) / 2 + Real.log N + 2 := by
    have hm1 : 1 ≤ N / 2 := Nat.div_pos hN2 (by norm_num)
    have hm_le : ((N / 2 : ℕ) : ℝ) ≤ (N : ℝ) / 2 := Nat.cast_div_le
    have hm_pos : (0 : ℝ) < ((N / 2 : ℕ) : ℝ) := by exact_mod_cast hm1
    have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN1
    have h0 : 0 ≤ Real.log ((N : ℝ) / 2) := by
      apply Real.log_nonneg; rw [one_le_div (by norm_num)]; exact_mod_cast hN2
    have hlog_m : Real.log ((N / 2 : ℕ) : ℝ) ≤ Real.log ((N : ℝ) / 2) := Real.log_le_log hm_pos hm_le
    have hlog_n : Real.log ((N : ℝ) / 2) ≤ Real.log N :=
      Real.log_le_log (by positivity) (div_le_self hN_pos.le (by norm_num))
    have h1 : ((N / 2 : ℕ) : ℝ) * Real.log ((N / 2 : ℕ) : ℝ) ≤
        ((N : ℝ) / 2) * Real.log ((N : ℝ) / 2) := by
      calc ((N / 2 : ℕ) : ℝ) * Real.log ((N / 2 : ℕ) : ℝ)
          ≤ ((N / 2 : ℕ) : ℝ) * Real.log ((N : ℝ) / 2) := by gcongr
        _ ≤ ((N : ℝ) / 2) * Real.log ((N : ℝ) / 2) := by gcongr
    have h2 : (N : ℝ) / 2 - 1 < ((N / 2 : ℕ) : ℝ) := by
      have : N < 2 * (N / 2 + 1) := by linarith [Nat.lt_div_mul_add (by norm_num : 0 < 2) (a := N)]
      rw [sub_lt_iff_lt_add, div_lt_iff₀ (by norm_num)]; exact_mod_cast (by linarith : N < (N / 2 + 1) * 2)
    linarith
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN1
  have hlog_sub (k : ℝ) (hk : 0 < k) : Real.log ((N : ℝ) / k) = Real.log N - Real.log k :=
    Real.log_div hN_pos.ne' hk.ne'
  rw [hlog_sub 2 (by norm_num)] at hT2'
  rw [hlog_sub 3 (by norm_num)] at hT3
  rw [hlog_sub 5 (by norm_num)] at hT5
  rw [hlog_sub 30 (by norm_num)] at hT30
  have hconst : 0.9212 ≤ 1 / 2 * Real.log 2 + 1 / 3 * Real.log 3 + 1 / 5 * Real.log 5 -
      1 / 30 * Real.log 30 := by beal_num
  have hmul : 0.9212 * (N : ℝ) ≤ (1 / 2 * Real.log 2 + 1 / 3 * Real.log 3 + 1 / 5 * Real.log 5 -
      1 / 30 * Real.log 30) * (N : ℝ) := by gcongr
  have hpsi_ge : 0.9212 * (N : ℝ) - 4 * Real.log N - 9 ≤ ψ N := by linarith
  have hcp := Chebyshev.psi_sub_theta_le_psi_add_psi_add_psi x
  have h2 := psi_rpow_le hx (k := 2) (by norm_num)
  have h3 := psi_rpow_le hx (k := 3) (by norm_num)
  have h5 := psi_rpow_le hx (k := 5) (by norm_num)
  have h5_le_3 : x ^ ((5 : ℝ)⁻¹) ≤ x ^ ((3 : ℝ)⁻¹) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  norm_num at hcp h2 h3 h5 h5_le_3
  have h2_sqrt : x ^ (1 / 2 : ℝ) = √x := (Real.sqrt_eq_rpow x).symm
  rw [h2_sqrt] at h2 hcp
  have hNx : (N : ℝ) ≤ x := Nat.floor_le hx0
  have hxN : x - 1 < (N : ℝ) := Nat.lt_floor_add_one x |> fun h => by linarith
  have hlogN : Real.log N ≤ Real.log x := Real.log_le_log hN_pos hNx
  have hpsi_eq : ψ x = ψ (N : ℝ) := Chebyshev.psi_eq_psi_coe_floor x
  have htheta_eq : θ x = θ (N : ℝ) := Chebyshev.theta_eq_theta_coe_floor x
  have hlogx_nn : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have hsq_nn : 0 ≤ (Real.log x) ^ 2 := sq_nonneg _
  linarith

end ChebyshevBound
