module

public import SuranyiProof.SieveCore
public import SuranyiProof.SieveTrees_3
public import SuranyiProof.SieveTrees_6
public import SuranyiProof.SieveTrees_9
public import SuranyiProof.SieveTrees_12
public import SuranyiProof.SieveTrees_15

@[expose] public section



namespace SuranyiSieve



private lemma stages_3_ok : ∀ st ∈ stages_3,
    1 < st.1 ∧ ∀ x ∈ st.2, 1 < x.1 ∧ x.1 ∣ st.1 ∧ allCover x.2 3 x.1 x.1 0 = true := by
  intro st hst
  simp only [stages_3, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨by decide, fun x hx => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨by decide, by decide, allCover_of_odd tree_3_00 3 6047 (by decide) (by decide) tree_3_00_zero tree_3_00_cov⟩
    · exact ⟨by decide, by decide, allCover_of_odd tree_3_01 3 6011 (by decide) (by decide) tree_3_01_zero tree_3_01_cov⟩
    · exact ⟨by decide, by decide, allCover_of_odd tree_3_02 3 6053 (by decide) (by decide) tree_3_02_zero tree_3_02_cov⟩
  · refine ⟨by decide, fun x hx => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨by decide, by decide, allCover_of_odd tree_3_03 3 6091 (by decide) (by decide) tree_3_03_zero tree_3_03_cov⟩
    · exact ⟨by decide, by decide, allCover_of_odd tree_3_04 3 6073 (by decide) (by decide) tree_3_04_zero tree_3_04_cov⟩
    · exact ⟨by decide, by decide, allCover_of_odd tree_3_05 3 6089 (by decide) (by decide) tree_3_05_zero tree_3_05_cov⟩
  · refine ⟨by decide, fun x hx => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨by decide, by decide, allCover_of_odd tree_3_06 3 6043 (by decide) (by decide) tree_3_06_zero tree_3_06_cov⟩
    · exact ⟨by decide, by decide, allCover_of_odd tree_3_07 3 6007 (by decide) (by decide) tree_3_07_zero tree_3_07_cov⟩
    · exact ⟨by decide, by decide, allCover_of_odd tree_3_08 3 6079 (by decide) (by decide) tree_3_08_zero tree_3_08_cov⟩
  · refine ⟨by decide, fun x hx => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨by decide, by decide, allCover_of_odd tree_3_09 3 6037 (by decide) (by decide) tree_3_09_zero tree_3_09_cov⟩
    · exact ⟨by decide, by decide, allCover_of_odd tree_3_10 3 6067 (by decide) (by decide) tree_3_10_zero tree_3_10_cov⟩
    · exact ⟨by decide, by decide, allCover_of_odd tree_3_11 3 6029 (by decide) (by decide) tree_3_11_zero tree_3_11_cov⟩
  · refine ⟨by decide, fun x hx => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨by decide, by decide, allCover_of_odd tree_3_12 3 6173 (by decide) (by decide) tree_3_12_zero tree_3_12_cov⟩
    · exact ⟨by decide, by decide, allCover_of_odd tree_3_13 3 6101 (by decide) (by decide) tree_3_13_zero tree_3_13_cov⟩
    · exact ⟨by decide, by decide, allCover_of_odd tree_3_14 3 6229 (by decide) (by decide) tree_3_14_zero tree_3_14_cov⟩
  · refine ⟨by decide, fun x hx => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact ⟨by decide, by decide, allCover_of_odd tree_3_15 3 6421 (by decide) (by decide) tree_3_15_zero tree_3_15_cov⟩
    · exact ⟨by decide, by decide, allCover_of_odd tree_3_16 3 6199 (by decide) (by decide) tree_3_16_zero tree_3_16_cov⟩

private lemma solve_k3 {A B : ℕ} (hA2 : 2 ≤ A) (hA_le : A ≤ 6000) (hAB : A ≤ B)
    (hEq : A.factorial = ∏ i ∈ Finset.range 3, (B + 1 + i)) : A = 6 ∧ B = 7 := by
  have hmem := stagedTreeSieve_mem 3 stages_3 5999 A B hA2 (by omega) hEq (by decide) stages_3_ok
  rw [pass_3_ok] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  have hprod_eq : A.factorial = (B + 1) * (B + 2) * (B + 3) := by simpa [Finset.prod_range_succ, mul_assoc] using hEq
  rcases hmem with rfl | rfl | rfl | rfl
  · have hlt : (3 : ℕ).factorial < (3 + 1) * (3 + 2) * (3 + 3) := by decide
    have hge : (3 + 1) * (3 + 2) * (3 + 3) ≤ (3 : ℕ).factorial := by rw [hprod_eq]; exact Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
    omega
  · have hlt : (4 : ℕ).factorial < (4 + 1) * (4 + 2) * (4 + 3) := by decide
    have hge : (4 + 1) * (4 + 2) * (4 + 3) ≤ (4 : ℕ).factorial := by rw [hprod_eq]; exact Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
    omega
  · have hlt : (5 : ℕ).factorial < (5 + 1) * (5 + 2) * (5 + 3) := by decide
    have hge : (5 + 1) * (5 + 2) * (5 + 3) ≤ (5 : ℕ).factorial := by rw [hprod_eq]; exact Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
    omega
  · refine ⟨rfl, ?_⟩
    have h720 : (B + 1) * (B + 2) * (B + 3) = 720 := hprod_eq.symm.trans (by decide)
    by_contra hB7
    rcases lt_or_gt_of_ne hB7 with hlt | hgt
    · have : (B + 1) * (B + 2) * (B + 3) ≤ 7 * 8 * 9 := Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
      omega
    · have : 9 * 10 * 11 ≤ (B + 1) * (B + 2) * (B + 3) := Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
      omega

private lemma stages_6_ok : ∀ st ∈ stages_6,
    1 < st.1 ∧ ∀ x ∈ st.2, 1 < x.1 ∧ x.1 ∣ st.1 ∧ allCover x.2 6 x.1 x.1 0 = true := by
  intro st hst
  simp only [stages_6, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl
  · refine ⟨by decide, fun x hx => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨by decide, by decide, allCover_of_even tree_6_00 6 6089 (by decide) (by decide) tree_6_00_zero tree_6_00_cov⟩
    · exact ⟨by decide, by decide, allCover_of_even tree_6_01 6 6079 (by decide) (by decide) tree_6_01_zero tree_6_01_cov⟩
    · exact ⟨by decide, by decide, allCover_of_even tree_6_02 6 6029 (by decide) (by decide) tree_6_02_zero tree_6_02_cov⟩
  · refine ⟨by decide, fun x hx => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨by decide, by decide, allCover_of_even tree_6_03 6 6007 (by decide) (by decide) tree_6_03_zero tree_6_03_cov⟩
    · exact ⟨by decide, by decide, allCover_of_even tree_6_04 6 6047 (by decide) (by decide) tree_6_04_zero tree_6_04_cov⟩
    · exact ⟨by decide, by decide, allCover_of_even tree_6_05 6 6011 (by decide) (by decide) tree_6_05_zero tree_6_05_cov⟩
  · refine ⟨by decide, fun x hx => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact ⟨by decide, by decide, allCover_of_even tree_6_06 6 6101 (by decide) (by decide) tree_6_06_zero tree_6_06_cov⟩
    · exact ⟨by decide, by decide, allCover_of_even tree_6_07 6 6043 (by decide) (by decide) tree_6_07_zero tree_6_07_cov⟩

private lemma solve_k6 {A B : ℕ} (hA2 : 2 ≤ A) (hA_le : A ≤ 6000) (hAB : A ≤ B)
    (hEq : A.factorial = ∏ i ∈ Finset.range 6, (B + 1 + i)) : False := by
  have hmem := stagedTreeSieve_mem 6 stages_6 5999 A B hA2 (by omega) hEq (by decide) stages_6_ok
  rw [pass_6_ok] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  have hlt : A.factorial < ∏ i ∈ Finset.range 6, (A + 1 + i) := by rcases hmem with rfl | rfl <;> decide
  have hge : ∏ i ∈ Finset.range 6, (A + 1 + i) ≤ A.factorial := by
    rw [hEq]
    exact Finset.prod_le_prod' fun i _ => by omega
  omega

private lemma stages_9_ok : ∀ st ∈ stages_9,
    1 < st.1 ∧ ∀ x ∈ st.2, 1 < x.1 ∧ x.1 ∣ st.1 ∧ allCover x.2 9 x.1 x.1 0 = true := by
  intro st hst
  simp only [stages_9, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨by decide, fun x hx => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨by decide, by decide, allCover_of_odd tree_9_00 9 6029 (by decide) (by decide) tree_9_00_zero tree_9_00_cov⟩
    · exact ⟨by decide, by decide, allCover_of_odd tree_9_01 9 6011 (by decide) (by decide) tree_9_01_zero tree_9_01_cov⟩
    · exact ⟨by decide, by decide, allCover_of_odd tree_9_02 9 6089 (by decide) (by decide) tree_9_02_zero tree_9_02_cov⟩
  · refine ⟨by decide, fun x hx => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨by decide, by decide, allCover_of_odd tree_9_03 9 6067 (by decide) (by decide) tree_9_03_zero tree_9_03_cov⟩
    · exact ⟨by decide, by decide, allCover_of_odd tree_9_04 9 6079 (by decide) (by decide) tree_9_04_zero tree_9_04_cov⟩
    · exact ⟨by decide, by decide, allCover_of_odd tree_9_05 9 6043 (by decide) (by decide) tree_9_05_zero tree_9_05_cov⟩
  · refine ⟨by decide, fun x hx => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨by decide, by decide, allCover_of_odd tree_9_06 9 6091 (by decide) (by decide) tree_9_06_zero tree_9_06_cov⟩
    · exact ⟨by decide, by decide, allCover_of_odd tree_9_07 9 6053 (by decide) (by decide) tree_9_07_zero tree_9_07_cov⟩
    · exact ⟨by decide, by decide, allCover_of_odd tree_9_08 9 6047 (by decide) (by decide) tree_9_08_zero tree_9_08_cov⟩
  · refine ⟨by decide, fun x hx => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨by decide, by decide, allCover_of_odd tree_9_09 9 6073 (by decide) (by decide) tree_9_09_zero tree_9_09_cov⟩
    · exact ⟨by decide, by decide, allCover_of_odd tree_9_10 9 6007 (by decide) (by decide) tree_9_10_zero tree_9_10_cov⟩
    · exact ⟨by decide, by decide, allCover_of_odd tree_9_11 9 6037 (by decide) (by decide) tree_9_11_zero tree_9_11_cov⟩
  · refine ⟨by decide, fun x hx => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨by decide, by decide, allCover_of_odd tree_9_12 9 6221 (by decide) (by decide) tree_9_12_zero tree_9_12_cov⟩
    · exact ⟨by decide, by decide, allCover_of_odd tree_9_13 9 6151 (by decide) (by decide) tree_9_13_zero tree_9_13_cov⟩
    · exact ⟨by decide, by decide, allCover_of_odd tree_9_14 9 6163 (by decide) (by decide) tree_9_14_zero tree_9_14_cov⟩
  · refine ⟨by decide, fun x hx => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl
    · exact ⟨by decide, by decide, allCover_of_odd tree_9_15 9 6121 (by decide) (by decide) tree_9_15_zero tree_9_15_cov⟩

private lemma solve_k9 {A B : ℕ} (hA2 : 2 ≤ A) (hA_le : A ≤ 6000) (hAB : A ≤ B)
    (hEq : A.factorial = ∏ i ∈ Finset.range 9, (B + 1 + i)) : False := by
  have hmem := stagedTreeSieve_mem 9 stages_9 5999 A B hA2 (by omega) hEq (by decide) stages_9_ok
  rw [pass_9_ok] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  have hlt : A.factorial < ∏ i ∈ Finset.range 9, (A + 1 + i) := by rcases hmem with rfl | rfl <;> decide
  have hge : ∏ i ∈ Finset.range 9, (A + 1 + i) ≤ A.factorial := by
    rw [hEq]
    exact Finset.prod_le_prod' fun i _ => by omega
  omega

private lemma stages_12_ok : ∀ st ∈ stages_12,
    1 < st.1 ∧ ∀ x ∈ st.2, 1 < x.1 ∧ x.1 ∣ st.1 ∧ allCover x.2 12 x.1 x.1 0 = true := by
  intro st hst
  simp only [stages_12, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl
  · refine ⟨by decide, fun x hx => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨by decide, by decide, allCover_of_even tree_12_00 12 6007 (by decide) (by decide) tree_12_00_zero tree_12_00_cov⟩
    · exact ⟨by decide, by decide, allCover_of_even tree_12_01 12 6073 (by decide) (by decide) tree_12_01_zero tree_12_01_cov⟩
    · exact ⟨by decide, by decide, allCover_of_even tree_12_02 12 6029 (by decide) (by decide) tree_12_02_zero tree_12_02_cov⟩
  · refine ⟨by decide, fun x hx => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨by decide, by decide, allCover_of_even tree_12_03 12 6067 (by decide) (by decide) tree_12_03_zero tree_12_03_cov⟩
    · exact ⟨by decide, by decide, allCover_of_even tree_12_04 12 6089 (by decide) (by decide) tree_12_04_zero tree_12_04_cov⟩
    · exact ⟨by decide, by decide, allCover_of_even tree_12_05 12 6053 (by decide) (by decide) tree_12_05_zero tree_12_05_cov⟩
  · refine ⟨by decide, fun x hx => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact ⟨by decide, by decide, allCover_of_even tree_12_06 12 6217 (by decide) (by decide) tree_12_06_zero tree_12_06_cov⟩
    · exact ⟨by decide, by decide, allCover_of_even tree_12_07 12 6043 (by decide) (by decide) tree_12_07_zero tree_12_07_cov⟩

private lemma solve_k12 {A B : ℕ} (hA2 : 2 ≤ A) (hA_le : A ≤ 6000) (hAB : A ≤ B)
    (hEq : A.factorial = ∏ i ∈ Finset.range 12, (B + 1 + i)) : False := by
  have hmem := stagedTreeSieve_mem 12 stages_12 5999 A B hA2 (by omega) hEq (by decide) stages_12_ok
  rw [pass_12_ok] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  have hlt : A.factorial < ∏ i ∈ Finset.range 12, (A + 1 + i) := by rcases hmem with rfl | rfl <;> decide
  have hge : ∏ i ∈ Finset.range 12, (A + 1 + i) ≤ A.factorial := by
    rw [hEq]
    exact Finset.prod_le_prod' fun i _ => by omega
  omega

private lemma stages_15_ok : ∀ st ∈ stages_15,
    1 < st.1 ∧ ∀ x ∈ st.2, 1 < x.1 ∧ x.1 ∣ st.1 ∧ allCover x.2 15 x.1 x.1 0 = true := by
  intro st hst
  simp only [stages_15, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl | rfl
  · refine ⟨by decide, fun x hx => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨by decide, by decide, allCover_of_odd tree_15_00 15 6091 (by decide) (by decide) tree_15_00_zero tree_15_00_cov⟩
    · exact ⟨by decide, by decide, allCover_of_odd tree_15_01 15 6053 (by decide) (by decide) tree_15_01_zero tree_15_01_cov⟩
    · exact ⟨by decide, by decide, allCover_of_odd tree_15_02 15 6067 (by decide) (by decide) tree_15_02_zero tree_15_02_cov⟩
  · refine ⟨by decide, fun x hx => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨by decide, by decide, allCover_of_odd tree_15_03 15 6043 (by decide) (by decide) tree_15_03_zero tree_15_03_cov⟩
    · exact ⟨by decide, by decide, allCover_of_odd tree_15_04 15 6011 (by decide) (by decide) tree_15_04_zero tree_15_04_cov⟩
    · exact ⟨by decide, by decide, allCover_of_odd tree_15_05 15 6073 (by decide) (by decide) tree_15_05_zero tree_15_05_cov⟩
  · refine ⟨by decide, fun x hx => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨by decide, by decide, allCover_of_odd tree_15_06 15 6007 (by decide) (by decide) tree_15_06_zero tree_15_06_cov⟩
    · exact ⟨by decide, by decide, allCover_of_odd tree_15_07 15 6079 (by decide) (by decide) tree_15_07_zero tree_15_07_cov⟩
    · exact ⟨by decide, by decide, allCover_of_odd tree_15_08 15 6037 (by decide) (by decide) tree_15_08_zero tree_15_08_cov⟩
  · refine ⟨by decide, fun x hx => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨by decide, by decide, allCover_of_odd tree_15_09 15 6089 (by decide) (by decide) tree_15_09_zero tree_15_09_cov⟩
    · exact ⟨by decide, by decide, allCover_of_odd tree_15_10 15 6047 (by decide) (by decide) tree_15_10_zero tree_15_10_cov⟩
    · exact ⟨by decide, by decide, allCover_of_odd tree_15_11 15 6029 (by decide) (by decide) tree_15_11_zero tree_15_11_cov⟩
  · refine ⟨by decide, fun x hx => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨by decide, by decide, allCover_of_odd tree_15_12 15 6581 (by decide) (by decide) tree_15_12_zero tree_15_12_cov⟩
    · exact ⟨by decide, by decide, allCover_of_odd tree_15_13 15 6599 (by decide) (by decide) tree_15_13_zero tree_15_13_cov⟩
    · exact ⟨by decide, by decide, allCover_of_odd tree_15_14 15 6101 (by decide) (by decide) tree_15_14_zero tree_15_14_cov⟩

private lemma solve_k15 {A B : ℕ} (hA2 : 2 ≤ A) (hA_le : A ≤ 6000) (hAB : A ≤ B)
    (hEq : A.factorial = ∏ i ∈ Finset.range 15, (B + 1 + i)) : False := by
  have hmem := stagedTreeSieve_mem 15 stages_15 5999 A B hA2 (by omega) hEq (by decide) stages_15_ok
  rw [pass_15_ok] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  have hlt : A.factorial < ∏ i ∈ Finset.range 15, (A + 1 + i) := by rcases hmem with rfl | rfl <;> decide
  have hge : ∏ i ∈ Finset.range 15, (A + 1 + i) ≤ A.factorial := by
    rw [hEq]
    exact Finset.prod_le_prod' fun i _ => by omega
  omega

lemma suranyi_mod0_le_6000 {A B k : ℕ} (hk : k ∈ [3, 6, 9, 12, 15])
    (hA2 : 2 ≤ A) (hA_le : A ≤ 6000) (hAB : A ≤ B)
    (hEq : A.factorial = ∏ i ∈ Finset.range k, (B + 1 + i)) : A = 6 ∧ B = 7 ∧ k = 3 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact ⟨(solve_k3 hA2 hA_le hAB hEq).1, (solve_k3 hA2 hA_le hAB hEq).2, rfl⟩
  · exact False.elim (solve_k6 hA2 hA_le hAB hEq)
  · exact False.elim (solve_k9 hA2 hA_le hAB hEq)
  · exact False.elim (solve_k12 hA2 hA_le hAB hEq)
  · exact False.elim (solve_k15 hA2 hA_le hAB hEq)

end SuranyiSieve
