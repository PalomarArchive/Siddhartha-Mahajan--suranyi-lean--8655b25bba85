module

public import SuranyiProof.SieveCore
public import SuranyiProof.SieveTrees_5
public import SuranyiProof.SieveTrees_8
public import SuranyiProof.SieveTrees_11
public import SuranyiProof.SieveTrees_14

@[expose] public section



namespace SuranyiSieve



private lemma stages_5_ok : ∀ st ∈ stages_5,
    1 < st.1 ∧ ∀ x ∈ st.2, 1 < x.1 ∧ x.1 ∣ st.1 ∧ allCover x.2 5 x.1 x.1 0 = true := by
  intro st hst
  simp only [stages_5, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨by decide, fun x hx => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨by decide, by decide, allCover_of_odd tree_5_00 5 11093 (by decide) (by decide) tree_5_00_zero tree_5_00_cov⟩
    · exact ⟨by decide, by decide, allCover_of_odd tree_5_01 5 11113 (by decide) (by decide) tree_5_01_zero tree_5_01_cov⟩
    · exact ⟨by decide, by decide, allCover_of_odd tree_5_02 5 11047 (by decide) (by decide) tree_5_02_zero tree_5_02_cov⟩
  · refine ⟨by decide, fun x hx => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨by decide, by decide, allCover_of_odd tree_5_03 5 11117 (by decide) (by decide) tree_5_03_zero tree_5_03_cov⟩
    · exact ⟨by decide, by decide, allCover_of_odd tree_5_04 5 11003 (by decide) (by decide) tree_5_04_zero tree_5_04_cov⟩
    · exact ⟨by decide, by decide, allCover_of_odd tree_5_05 5 11087 (by decide) (by decide) tree_5_05_zero tree_5_05_cov⟩
  · refine ⟨by decide, fun x hx => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨by decide, by decide, allCover_of_odd tree_5_06 5 11083 (by decide) (by decide) tree_5_06_zero tree_5_06_cov⟩
    · exact ⟨by decide, by decide, allCover_of_odd tree_5_07 5 11059 (by decide) (by decide) tree_5_07_zero tree_5_07_cov⟩
    · exact ⟨by decide, by decide, allCover_of_odd tree_5_08 5 11071 (by decide) (by decide) tree_5_08_zero tree_5_08_cov⟩
  · refine ⟨by decide, fun x hx => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨by decide, by decide, allCover_of_odd tree_5_09 5 11057 (by decide) (by decide) tree_5_09_zero tree_5_09_cov⟩
    · exact ⟨by decide, by decide, allCover_of_odd tree_5_10 5 11027 (by decide) (by decide) tree_5_10_zero tree_5_10_cov⟩
    · exact ⟨by decide, by decide, allCover_of_odd tree_5_11 5 11069 (by decide) (by decide) tree_5_11_zero tree_5_11_cov⟩
  · refine ⟨by decide, fun x hx => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨by decide, by decide, allCover_of_odd tree_5_12 5 11171 (by decide) (by decide) tree_5_12_zero tree_5_12_cov⟩
    · exact ⟨by decide, by decide, allCover_of_odd tree_5_13 5 11677 (by decide) (by decide) tree_5_13_zero tree_5_13_cov⟩
    · exact ⟨by decide, by decide, allCover_of_odd tree_5_14 5 11897 (by decide) (by decide) tree_5_14_zero tree_5_14_cov⟩
  · refine ⟨by decide, fun x hx => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl
    · exact ⟨by decide, by decide, allCover_of_odd tree_5_15 5 11177 (by decide) (by decide) tree_5_15_zero tree_5_15_cov⟩

private lemma solve_k5 {A B : ℕ} (hA2 : 2 ≤ A) (hA_le : A ≤ 11000) (hAB : A ≤ B)
    (hEq : A.factorial = ∏ i ∈ Finset.range 5, (B + 1 + i)) : False := by
  have hmem := stagedTreeSieve_mem 5 stages_5 10999 A B hA2 (by omega) hEq (by decide) stages_5_ok
  rw [pass_5_ok] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  have hlt : A.factorial < ∏ i ∈ Finset.range 5, (A + 1 + i) := by rcases hmem with rfl | rfl <;> decide
  have hge : ∏ i ∈ Finset.range 5, (A + 1 + i) ≤ A.factorial := by
    rw [hEq]
    exact Finset.prod_le_prod' fun i _ => by omega
  omega

private lemma stages_8_ok : ∀ st ∈ stages_8,
    1 < st.1 ∧ ∀ x ∈ st.2, 1 < x.1 ∧ x.1 ∣ st.1 ∧ allCover x.2 8 x.1 x.1 0 = true := by
  intro st hst
  simp only [stages_8, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl
  · refine ⟨by decide, fun x hx => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨by decide, by decide, allCover_of_even tree_8_00 8 11003 (by decide) (by decide) tree_8_00_zero tree_8_00_cov⟩
    · exact ⟨by decide, by decide, allCover_of_even tree_8_01 8 11113 (by decide) (by decide) tree_8_01_zero tree_8_01_cov⟩
    · exact ⟨by decide, by decide, allCover_of_even tree_8_02 8 11117 (by decide) (by decide) tree_8_02_zero tree_8_02_cov⟩
  · refine ⟨by decide, fun x hx => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨by decide, by decide, allCover_of_even tree_8_03 8 11057 (by decide) (by decide) tree_8_03_zero tree_8_03_cov⟩
    · exact ⟨by decide, by decide, allCover_of_even tree_8_04 8 11027 (by decide) (by decide) tree_8_04_zero tree_8_04_cov⟩
    · exact ⟨by decide, by decide, allCover_of_even tree_8_05 8 11047 (by decide) (by decide) tree_8_05_zero tree_8_05_cov⟩
  · refine ⟨by decide, fun x hx => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact ⟨by decide, by decide, allCover_of_even tree_8_06 8 11083 (by decide) (by decide) tree_8_06_zero tree_8_06_cov⟩
    · exact ⟨by decide, by decide, allCover_of_even tree_8_07 8 11279 (by decide) (by decide) tree_8_07_zero tree_8_07_cov⟩

private lemma solve_k8 {A B : ℕ} (hA2 : 2 ≤ A) (hA_le : A ≤ 11000) (hAB : A ≤ B)
    (hEq : A.factorial = ∏ i ∈ Finset.range 8, (B + 1 + i)) : False := by
  have hmem := stagedTreeSieve_mem 8 stages_8 10999 A B hA2 (by omega) hEq (by decide) stages_8_ok
  rw [pass_8_ok] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  have hlt : A.factorial < ∏ i ∈ Finset.range 8, (A + 1 + i) := by rcases hmem with rfl | rfl <;> decide
  have hge : ∏ i ∈ Finset.range 8, (A + 1 + i) ≤ A.factorial := by
    rw [hEq]
    exact Finset.prod_le_prod' fun i _ => by omega
  omega

private lemma stages_11_ok : ∀ st ∈ stages_11,
    1 < st.1 ∧ ∀ x ∈ st.2, 1 < x.1 ∧ x.1 ∣ st.1 ∧ allCover x.2 11 x.1 x.1 0 = true := by
  intro st hst
  simp only [stages_11, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨by decide, fun x hx => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨by decide, by decide, allCover_of_odd tree_11_00 11 11057 (by decide) (by decide) tree_11_00_zero tree_11_00_cov⟩
    · exact ⟨by decide, by decide, allCover_of_odd tree_11_01 11 11047 (by decide) (by decide) tree_11_01_zero tree_11_01_cov⟩
    · exact ⟨by decide, by decide, allCover_of_odd tree_11_02 11 11093 (by decide) (by decide) tree_11_02_zero tree_11_02_cov⟩
  · refine ⟨by decide, fun x hx => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨by decide, by decide, allCover_of_odd tree_11_03 11 11087 (by decide) (by decide) tree_11_03_zero tree_11_03_cov⟩
    · exact ⟨by decide, by decide, allCover_of_odd tree_11_04 11 11113 (by decide) (by decide) tree_11_04_zero tree_11_04_cov⟩
    · exact ⟨by decide, by decide, allCover_of_odd tree_11_05 11 11069 (by decide) (by decide) tree_11_05_zero tree_11_05_cov⟩
  · refine ⟨by decide, fun x hx => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨by decide, by decide, allCover_of_odd tree_11_06 11 11117 (by decide) (by decide) tree_11_06_zero tree_11_06_cov⟩
    · exact ⟨by decide, by decide, allCover_of_odd tree_11_07 11 11071 (by decide) (by decide) tree_11_07_zero tree_11_07_cov⟩
    · exact ⟨by decide, by decide, allCover_of_odd tree_11_08 11 11003 (by decide) (by decide) tree_11_08_zero tree_11_08_cov⟩
  · refine ⟨by decide, fun x hx => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨by decide, by decide, allCover_of_odd tree_11_09 11 11059 (by decide) (by decide) tree_11_09_zero tree_11_09_cov⟩
    · exact ⟨by decide, by decide, allCover_of_odd tree_11_10 11 11027 (by decide) (by decide) tree_11_10_zero tree_11_10_cov⟩
    · exact ⟨by decide, by decide, allCover_of_odd tree_11_11 11 11083 (by decide) (by decide) tree_11_11_zero tree_11_11_cov⟩
  · refine ⟨by decide, fun x hx => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨by decide, by decide, allCover_of_odd tree_11_12 11 11119 (by decide) (by decide) tree_11_12_zero tree_11_12_cov⟩
    · exact ⟨by decide, by decide, allCover_of_odd tree_11_13 11 11279 (by decide) (by decide) tree_11_13_zero tree_11_13_cov⟩
    · exact ⟨by decide, by decide, allCover_of_odd tree_11_14 11 11321 (by decide) (by decide) tree_11_14_zero tree_11_14_cov⟩
  · refine ⟨by decide, fun x hx => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl
    · exact ⟨by decide, by decide, allCover_of_odd tree_11_15 11 11239 (by decide) (by decide) tree_11_15_zero tree_11_15_cov⟩

private lemma solve_k11 {A B : ℕ} (hA2 : 2 ≤ A) (hA_le : A ≤ 11000) (hAB : A ≤ B)
    (hEq : A.factorial = ∏ i ∈ Finset.range 11, (B + 1 + i)) : False := by
  have hmem := stagedTreeSieve_mem 11 stages_11 10999 A B hA2 (by omega) hEq (by decide) stages_11_ok
  rw [pass_11_ok] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  have hlt : A.factorial < ∏ i ∈ Finset.range 11, (A + 1 + i) := by rcases hmem with rfl | rfl <;> decide
  have hge : ∏ i ∈ Finset.range 11, (A + 1 + i) ≤ A.factorial := by
    rw [hEq]
    exact Finset.prod_le_prod' fun i _ => by omega
  omega

private lemma stages_14_ok : ∀ st ∈ stages_14,
    1 < st.1 ∧ ∀ x ∈ st.2, 1 < x.1 ∧ x.1 ∣ st.1 ∧ allCover x.2 14 x.1 x.1 0 = true := by
  intro st hst
  simp only [stages_14, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl
  · refine ⟨by decide, fun x hx => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨by decide, by decide, allCover_of_even tree_14_00 14 11069 (by decide) (by decide) tree_14_00_zero tree_14_00_cov⟩
    · exact ⟨by decide, by decide, allCover_of_even tree_14_01 14 11093 (by decide) (by decide) tree_14_01_zero tree_14_01_cov⟩
    · exact ⟨by decide, by decide, allCover_of_even tree_14_02 14 11071 (by decide) (by decide) tree_14_02_zero tree_14_02_cov⟩
  · refine ⟨by decide, fun x hx => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨by decide, by decide, allCover_of_even tree_14_03 14 11003 (by decide) (by decide) tree_14_03_zero tree_14_03_cov⟩
    · exact ⟨by decide, by decide, allCover_of_even tree_14_04 14 11087 (by decide) (by decide) tree_14_04_zero tree_14_04_cov⟩
    · exact ⟨by decide, by decide, allCover_of_even tree_14_05 14 11047 (by decide) (by decide) tree_14_05_zero tree_14_05_cov⟩
  · refine ⟨by decide, fun x hx => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact ⟨by decide, by decide, allCover_of_even tree_14_06 14 11059 (by decide) (by decide) tree_14_06_zero tree_14_06_cov⟩
    · exact ⟨by decide, by decide, allCover_of_even tree_14_07 14 11197 (by decide) (by decide) tree_14_07_zero tree_14_07_cov⟩

private lemma solve_k14 {A B : ℕ} (hA2 : 2 ≤ A) (hA_le : A ≤ 11000) (hAB : A ≤ B)
    (hEq : A.factorial = ∏ i ∈ Finset.range 14, (B + 1 + i)) : False := by
  have hmem := stagedTreeSieve_mem 14 stages_14 10999 A B hA2 (by omega) hEq (by decide) stages_14_ok
  rw [pass_14_ok] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  have hlt : A.factorial < ∏ i ∈ Finset.range 14, (A + 1 + i) := by rcases hmem with rfl | rfl <;> decide
  have hge : ∏ i ∈ Finset.range 14, (A + 1 + i) ≤ A.factorial := by
    rw [hEq]
    exact Finset.prod_le_prod' fun i _ => by omega
  omega

lemma suranyi_mod2_le_11000 {A B k : ℕ} (hk : k ∈ [5, 8, 11, 14])
    (hA2 : 2 ≤ A) (hA_le : A ≤ 11000) (hAB : A ≤ B)
    (hEq : A.factorial = ∏ i ∈ Finset.range k, (B + 1 + i)) : False := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact solve_k5 hA2 hA_le hAB hEq
  · exact solve_k8 hA2 hA_le hAB hEq
  · exact solve_k11 hA2 hA_le hAB hEq
  · exact solve_k14 hA2 hA_le hAB hEq

end SuranyiSieve
