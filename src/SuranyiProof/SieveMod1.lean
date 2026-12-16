module

public import SuranyiProof.SieveCore
public import SuranyiProof.SieveTrees_7
public import SuranyiProof.SieveTrees_10
public import SuranyiProof.SieveTrees_13

@[expose] public section



namespace SuranyiSieve



private lemma stages_7_ok : ∀ st ∈ stages_7,
    1 < st.1 ∧ ∀ x ∈ st.2, 1 < x.1 ∧ x.1 ∣ st.1 ∧ allCover x.2 7 x.1 x.1 0 = true := by
  intro st hst
  simp only [stages_7, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨by decide, fun x hx => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨by decide, by decide, allCover_of_odd tree_7_00 7 10067 (by decide) (by decide) tree_7_00_zero tree_7_00_cov⟩
    · exact ⟨by decide, by decide, allCover_of_odd tree_7_01 7 10093 (by decide) (by decide) tree_7_01_zero tree_7_01_cov⟩
    · exact ⟨by decide, by decide, allCover_of_odd tree_7_02 7 10037 (by decide) (by decide) tree_7_02_zero tree_7_02_cov⟩
  · refine ⟨by decide, fun x hx => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨by decide, by decide, allCover_of_odd tree_7_03 7 10091 (by decide) (by decide) tree_7_03_zero tree_7_03_cov⟩
    · exact ⟨by decide, by decide, allCover_of_odd tree_7_04 7 10007 (by decide) (by decide) tree_7_04_zero tree_7_04_cov⟩
    · exact ⟨by decide, by decide, allCover_of_odd tree_7_05 7 10069 (by decide) (by decide) tree_7_05_zero tree_7_05_cov⟩
  · refine ⟨by decide, fun x hx => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨by decide, by decide, allCover_of_odd tree_7_06 7 10009 (by decide) (by decide) tree_7_06_zero tree_7_06_cov⟩
    · exact ⟨by decide, by decide, allCover_of_odd tree_7_07 7 10103 (by decide) (by decide) tree_7_07_zero tree_7_07_cov⟩
    · exact ⟨by decide, by decide, allCover_of_odd tree_7_08 7 10079 (by decide) (by decide) tree_7_08_zero tree_7_08_cov⟩
  · refine ⟨by decide, fun x hx => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨by decide, by decide, allCover_of_odd tree_7_09 7 10039 (by decide) (by decide) tree_7_09_zero tree_7_09_cov⟩
    · exact ⟨by decide, by decide, allCover_of_odd tree_7_10 7 10099 (by decide) (by decide) tree_7_10_zero tree_7_10_cov⟩
    · exact ⟨by decide, by decide, allCover_of_odd tree_7_11 7 10061 (by decide) (by decide) tree_7_11_zero tree_7_11_cov⟩
  · refine ⟨by decide, fun x hx => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨by decide, by decide, allCover_of_odd tree_7_12 7 10111 (by decide) (by decide) tree_7_12_zero tree_7_12_cov⟩
    · exact ⟨by decide, by decide, allCover_of_odd tree_7_13 7 10459 (by decide) (by decide) tree_7_13_zero tree_7_13_cov⟩
    · exact ⟨by decide, by decide, allCover_of_odd tree_7_14 7 10313 (by decide) (by decide) tree_7_14_zero tree_7_14_cov⟩
  · refine ⟨by decide, fun x hx => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl
    · exact ⟨by decide, by decide, allCover_of_odd tree_7_15 7 10457 (by decide) (by decide) tree_7_15_zero tree_7_15_cov⟩

private lemma solve_k7 {A B : ℕ} (hA2 : 2 ≤ A) (hA_le : A ≤ 10000) (hAB : A ≤ B)
    (hEq : A.factorial = ∏ i ∈ Finset.range 7, (B + 1 + i)) : False := by
  have hmem := stagedTreeSieve_mem 7 stages_7 9999 A B hA2 (by omega) hEq (by decide) stages_7_ok
  rw [pass_7_ok] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  have hlt : A.factorial < ∏ i ∈ Finset.range 7, (A + 1 + i) := by rcases hmem with rfl | rfl <;> decide
  have hge : ∏ i ∈ Finset.range 7, (A + 1 + i) ≤ A.factorial := by
    rw [hEq]
    exact Finset.prod_le_prod' fun i _ => by omega
  omega

private lemma stages_10_ok : ∀ st ∈ stages_10,
    1 < st.1 ∧ ∀ x ∈ st.2, 1 < x.1 ∧ x.1 ∣ st.1 ∧ allCover x.2 10 x.1 x.1 0 = true := by
  intro st hst
  simp only [stages_10, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl
  · refine ⟨by decide, fun x hx => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨by decide, by decide, allCover_of_even tree_10_00 10 10037 (by decide) (by decide) tree_10_00_zero tree_10_00_cov⟩
    · exact ⟨by decide, by decide, allCover_of_even tree_10_01 10 10099 (by decide) (by decide) tree_10_01_zero tree_10_01_cov⟩
    · exact ⟨by decide, by decide, allCover_of_even tree_10_02 10 10093 (by decide) (by decide) tree_10_02_zero tree_10_02_cov⟩
  · refine ⟨by decide, fun x hx => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨by decide, by decide, allCover_of_even tree_10_03 10 10079 (by decide) (by decide) tree_10_03_zero tree_10_03_cov⟩
    · exact ⟨by decide, by decide, allCover_of_even tree_10_04 10 10091 (by decide) (by decide) tree_10_04_zero tree_10_04_cov⟩
    · exact ⟨by decide, by decide, allCover_of_even tree_10_05 10 10061 (by decide) (by decide) tree_10_05_zero tree_10_05_cov⟩
  · refine ⟨by decide, fun x hx => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact ⟨by decide, by decide, allCover_of_even tree_10_06 10 10631 (by decide) (by decide) tree_10_06_zero tree_10_06_cov⟩
    · exact ⟨by decide, by decide, allCover_of_even tree_10_07 10 10009 (by decide) (by decide) tree_10_07_zero tree_10_07_cov⟩

private lemma solve_k10 {A B : ℕ} (hA2 : 2 ≤ A) (hA_le : A ≤ 10000) (hAB : A ≤ B)
    (hEq : A.factorial = ∏ i ∈ Finset.range 10, (B + 1 + i)) : False := by
  have hmem := stagedTreeSieve_mem 10 stages_10 9999 A B hA2 (by omega) hEq (by decide) stages_10_ok
  rw [pass_10_ok] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  have hlt : A.factorial < ∏ i ∈ Finset.range 10, (A + 1 + i) := by rcases hmem with rfl | rfl <;> decide
  have hge : ∏ i ∈ Finset.range 10, (A + 1 + i) ≤ A.factorial := by
    rw [hEq]
    exact Finset.prod_le_prod' fun i _ => by omega
  omega

private lemma stages_13_ok : ∀ st ∈ stages_13,
    1 < st.1 ∧ ∀ x ∈ st.2, 1 < x.1 ∧ x.1 ∣ st.1 ∧ allCover x.2 13 x.1 x.1 0 = true := by
  intro st hst
  simp only [stages_13, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨by decide, fun x hx => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨by decide, by decide, allCover_of_odd tree_13_00 13 10079 (by decide) (by decide) tree_13_00_zero tree_13_00_cov⟩
    · exact ⟨by decide, by decide, allCover_of_odd tree_13_01 13 10037 (by decide) (by decide) tree_13_01_zero tree_13_01_cov⟩
    · exact ⟨by decide, by decide, allCover_of_odd tree_13_02 13 10091 (by decide) (by decide) tree_13_02_zero tree_13_02_cov⟩
  · refine ⟨by decide, fun x hx => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨by decide, by decide, allCover_of_odd tree_13_03 13 10061 (by decide) (by decide) tree_13_03_zero tree_13_03_cov⟩
    · exact ⟨by decide, by decide, allCover_of_odd tree_13_04 13 10039 (by decide) (by decide) tree_13_04_zero tree_13_04_cov⟩
    · exact ⟨by decide, by decide, allCover_of_odd tree_13_05 13 10103 (by decide) (by decide) tree_13_05_zero tree_13_05_cov⟩
  · refine ⟨by decide, fun x hx => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨by decide, by decide, allCover_of_odd tree_13_06 13 10007 (by decide) (by decide) tree_13_06_zero tree_13_06_cov⟩
    · exact ⟨by decide, by decide, allCover_of_odd tree_13_07 13 10069 (by decide) (by decide) tree_13_07_zero tree_13_07_cov⟩
    · exact ⟨by decide, by decide, allCover_of_odd tree_13_08 13 10099 (by decide) (by decide) tree_13_08_zero tree_13_08_cov⟩
  · refine ⟨by decide, fun x hx => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨by decide, by decide, allCover_of_odd tree_13_09 13 10067 (by decide) (by decide) tree_13_09_zero tree_13_09_cov⟩
    · exact ⟨by decide, by decide, allCover_of_odd tree_13_10 13 10009 (by decide) (by decide) tree_13_10_zero tree_13_10_cov⟩
    · exact ⟨by decide, by decide, allCover_of_odd tree_13_11 13 10093 (by decide) (by decide) tree_13_11_zero tree_13_11_cov⟩
  · refine ⟨by decide, fun x hx => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨by decide, by decide, allCover_of_odd tree_13_12 13 10111 (by decide) (by decide) tree_13_12_zero tree_13_12_cov⟩
    · exact ⟨by decide, by decide, allCover_of_odd tree_13_13 13 10529 (by decide) (by decide) tree_13_13_zero tree_13_13_cov⟩
    · exact ⟨by decide, by decide, allCover_of_odd tree_13_14 13 10627 (by decide) (by decide) tree_13_14_zero tree_13_14_cov⟩
  · refine ⟨by decide, fun x hx => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl
    · exact ⟨by decide, by decide, allCover_of_odd tree_13_15 13 10139 (by decide) (by decide) tree_13_15_zero tree_13_15_cov⟩

private lemma solve_k13 {A B : ℕ} (hA2 : 2 ≤ A) (hA_le : A ≤ 10000) (hAB : A ≤ B)
    (hEq : A.factorial = ∏ i ∈ Finset.range 13, (B + 1 + i)) : False := by
  have hmem := stagedTreeSieve_mem 13 stages_13 9999 A B hA2 (by omega) hEq (by decide) stages_13_ok
  rw [pass_13_ok] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  have hlt : A.factorial < ∏ i ∈ Finset.range 13, (A + 1 + i) := by rcases hmem with rfl | rfl <;> decide
  have hge : ∏ i ∈ Finset.range 13, (A + 1 + i) ≤ A.factorial := by
    rw [hEq]
    exact Finset.prod_le_prod' fun i _ => by omega
  omega

lemma suranyi_mod1_le_10000 {A B k : ℕ} (hk : k ∈ [7, 10, 13])
    (hA2 : 2 ≤ A) (hA_le : A ≤ 10000) (hAB : A ≤ B)
    (hEq : A.factorial = ∏ i ∈ Finset.range k, (B + 1 + i)) : False := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl
  · exact solve_k7 hA2 hA_le hAB hEq
  · exact solve_k10 hA2 hA_le hAB hEq
  · exact solve_k13 hA2 hA_le hAB hEq

end SuranyiSieve
