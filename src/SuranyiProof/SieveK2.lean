module

public import SuranyiProof.SieveStaged
public import SuranyiProof.SieveK2_C0
public import SuranyiProof.SieveK2_C1
public import SuranyiProof.SieveK2_C2
public import SuranyiProof.SieveK2_C3
public import SuranyiProof.SieveK2_C4
public import SuranyiProof.SieveK2_C5
public import SuranyiProof.SieveK2_C6
public import SuranyiProof.SieveK2_C7
public import SuranyiProof.SieveK2_C8

@[expose] public section

namespace SuranyiSieve

private lemma k2_ok_0 : StagesOK 2 k2_stages_0 := by
  intro st hst
  simp only [k2_stages_0, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨by decide, fun p hp => ?_, by decide⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> refine ⟨by decide, by norm_num, by omega, by decide⟩
  · refine ⟨by decide, fun p hp => ?_, by decide⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> refine ⟨by decide, by norm_num, by omega, by decide⟩
  · refine ⟨by decide, fun p hp => ?_, by decide⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> refine ⟨by decide, by norm_num, by omega, by decide⟩
  · refine ⟨by decide, fun p hp => ?_, by decide⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> refine ⟨by decide, by norm_num, by omega, by decide⟩
  · refine ⟨by decide, fun p hp => ?_, by decide⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> refine ⟨by decide, by norm_num, by omega, by decide⟩
  · refine ⟨by decide, fun p hp => ?_, by decide⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> refine ⟨by decide, by norm_num, by omega, by decide⟩
  · refine ⟨by decide, fun p hp => ?_, by decide⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl <;> refine ⟨by decide, by norm_num, by omega, by decide⟩

theorem k2_adv_0 : advanceFacs 5000 2 k2_stages_0 = k2_stages_1 := by decide +kernel

private lemma k2_ok_1 : StagesOK 5002 k2_stages_1 := by
  rw [← k2_adv_0]; exact StagesOK.advance (by norm_num) k2_ok_0

theorem k2_adv_1 : advanceFacs 5000 5002 k2_stages_1 = k2_stages_2 := by decide +kernel

private lemma k2_ok_2 : StagesOK 10002 k2_stages_2 := by
  rw [← k2_adv_1]; exact StagesOK.advance (by norm_num) k2_ok_1

theorem k2_adv_2 : advanceFacs 5000 10002 k2_stages_2 = k2_stages_3 := by decide +kernel

private lemma k2_ok_3 : StagesOK 15002 k2_stages_3 := by
  rw [← k2_adv_2]; exact StagesOK.advance (by norm_num) k2_ok_2

theorem k2_adv_3 : advanceFacs 5000 15002 k2_stages_3 = k2_stages_4 := by decide +kernel

private lemma k2_ok_4 : StagesOK 20002 k2_stages_4 := by
  rw [← k2_adv_3]; exact StagesOK.advance (by norm_num) k2_ok_3

theorem k2_adv_4 : advanceFacs 5000 20002 k2_stages_4 = k2_stages_5 := by decide +kernel

private lemma k2_ok_5 : StagesOK 25002 k2_stages_5 := by
  rw [← k2_adv_4]; exact StagesOK.advance (by norm_num) k2_ok_4

theorem k2_adv_5 : advanceFacs 5000 25002 k2_stages_5 = k2_stages_6 := by decide +kernel

private lemma k2_ok_6 : StagesOK 30002 k2_stages_6 := by
  rw [← k2_adv_5]; exact StagesOK.advance (by norm_num) k2_ok_5

theorem k2_adv_6 : advanceFacs 5000 30002 k2_stages_6 = k2_stages_7 := by decide +kernel

private lemma k2_ok_7 : StagesOK 35002 k2_stages_7 := by
  rw [← k2_adv_6]; exact StagesOK.advance (by norm_num) k2_ok_6

theorem k2_adv_7 : advanceFacs 5000 35002 k2_stages_7 = k2_stages_8 := by decide +kernel

private lemma k2_ok_8 : StagesOK 40002 k2_stages_8 := by
  rw [← k2_adv_7]; exact StagesOK.advance (by norm_num) k2_ok_7

lemma suranyi_k2_le_45000 {A B : ℕ} (hA2 : 2 ≤ A) (hA_le : A ≤ 45000) (hAB : A ≤ B)
    (hEq : A.factorial = (B + 1) * (B + 2)) : False := by
  have hsq : 4 * A.factorial + 1 = (2 * B + 3) * (2 * B + 3) := by rw [hEq]; ring
  have hm : A ∈ [2, 3] := by
    by_cases h0 : A < 5002
    · have h := stagedEulerAt_mem 4 2 5000 k2_stages_0 A (2 * B + 3) (by norm_num) (by omega) (by omega) hsq (by simp [k2_stages_0]) k2_ok_0
      rw [k2_sieve_0] at h
      exact h
    by_cases h1 : A < 10002
    · have h := stagedEulerAt_mem 4 5002 5000 k2_stages_1 A (2 * B + 3) (by norm_num) (by omega) (by omega) hsq (by simp [k2_stages_1]) k2_ok_1
      rw [k2_sieve_1] at h
      simp at h
    by_cases h2 : A < 15002
    · have h := stagedEulerAt_mem 4 10002 5000 k2_stages_2 A (2 * B + 3) (by norm_num) (by omega) (by omega) hsq (by simp [k2_stages_2]) k2_ok_2
      rw [k2_sieve_2] at h
      simp at h
    by_cases h3 : A < 20002
    · have h := stagedEulerAt_mem 4 15002 5000 k2_stages_3 A (2 * B + 3) (by norm_num) (by omega) (by omega) hsq (by simp [k2_stages_3]) k2_ok_3
      rw [k2_sieve_3] at h
      simp at h
    by_cases h4 : A < 25002
    · have h := stagedEulerAt_mem 4 20002 5000 k2_stages_4 A (2 * B + 3) (by norm_num) (by omega) (by omega) hsq (by simp [k2_stages_4]) k2_ok_4
      rw [k2_sieve_4] at h
      simp at h
    by_cases h5 : A < 30002
    · have h := stagedEulerAt_mem 4 25002 5000 k2_stages_5 A (2 * B + 3) (by norm_num) (by omega) (by omega) hsq (by simp [k2_stages_5]) k2_ok_5
      rw [k2_sieve_5] at h
      simp at h
    by_cases h6 : A < 35002
    · have h := stagedEulerAt_mem 4 30002 5000 k2_stages_6 A (2 * B + 3) (by norm_num) (by omega) (by omega) hsq (by simp [k2_stages_6]) k2_ok_6
      rw [k2_sieve_6] at h
      simp at h
    by_cases h7 : A < 40002
    · have h := stagedEulerAt_mem 4 35002 5000 k2_stages_7 A (2 * B + 3) (by norm_num) (by omega) (by omega) hsq (by simp [k2_stages_7]) k2_ok_7
      rw [k2_sieve_7] at h
      simp at h
    have h := stagedEulerAt_mem 4 40002 4999 k2_stages_8 A (2 * B + 3) (by norm_num) (by omega) (by omega) hsq (by simp [k2_stages_8]) k2_ok_8
    rw [k2_sieve_8] at h
    simp at h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  have hlt : A.factorial < (A + 1) * (A + 2) := by rcases hm with rfl | rfl <;> decide
  have hge : (A + 1) * (A + 2) ≤ A.factorial := by rw [hEq]; exact Nat.mul_le_mul (by omega) (by omega)
  omega

end SuranyiSieve
