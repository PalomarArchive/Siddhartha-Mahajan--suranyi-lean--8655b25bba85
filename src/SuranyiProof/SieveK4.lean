module

public import SuranyiProof.SieveCore
import SuranyiProof.SieveK2_C8

@[expose] public section

namespace SuranyiSieve

def stages_k4 : List (ℕ × List ℕ) :=
  [
    (3415879239251, [15073, 15077, 15031]),
    (3403645767029, [15053, 15061, 15013]),
    (3424927835731, [15017, 15083, 15121]),
    (3557956914619, [15451, 15259, 15091])
  ]

theorem k4_sieve_ok : stagedEuler 1 stages_k4 14999 = [4, 5, 7] := by decide +kernel

private lemma stages_k4_ok : ∀ st ∈ stages_k4,
    1 < st.1 ∧ ∀ p ∈ st.2, p ∣ st.1 ∧ Nat.Prime p ∧ p ≠ 2 ∧ p < 2 ^ 20 := by
  intro st hst
  simp only [stages_k4, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl
  · refine ⟨by decide, fun p hp => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> refine ⟨by decide, by norm_num, by omega, by decide⟩
  · refine ⟨by decide, fun p hp => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> refine ⟨by decide, by norm_num, by omega, by decide⟩
  · refine ⟨by decide, fun p hp => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> refine ⟨by decide, by norm_num, by omega, by decide⟩
  · refine ⟨by decide, fun p hp => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> refine ⟨by decide, by norm_num, by omega, by decide⟩

lemma suranyi_k4_le_15000 {A B : ℕ} (hA2 : 2 ≤ A) (hA_le : A ≤ 15000) (hAB : A ≤ B)
    (hEq : A.factorial = (B + 1) * (B + 2) * (B + 3) * (B + 4)) : False := by
  have hsq : 1 * A.factorial + 1 = (B ^ 2 + 5 * B + 5) * (B ^ 2 + 5 * B + 5) := by rw [hEq]; ring
  have hm := stagedEuler_mem 1 stages_k4 14999 A (B ^ 2 + 5 * B + 5) hA2 (by omega) hsq (by decide) stages_k4_ok
  rw [k4_sieve_ok] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  have hlt : A.factorial < (A + 1) * (A + 2) * (A + 3) * (A + 4) := by rcases hm with rfl | rfl | rfl <;> decide
  have hge : (A + 1) * (A + 2) * (A + 3) * (A + 4) ≤ A.factorial := by
    rw [hEq]; exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)) (by omega)
  omega

end SuranyiSieve
