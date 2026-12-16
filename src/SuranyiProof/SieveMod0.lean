module

public import SuranyiProof.SieveCore
public import SuranyiProof.SieveLeaf_3_00
public import SuranyiProof.SieveLeaf_3_01
public import SuranyiProof.SieveLeaf_3_02
public import SuranyiProof.SieveLeaf_3_03
public import SuranyiProof.SieveLeaf_3_04
public import SuranyiProof.SieveLeaf_3_05
public import SuranyiProof.SieveLeaf_3_06
public import SuranyiProof.SieveLeaf_3_07
public import SuranyiProof.SieveLeaf_3_08
public import SuranyiProof.SieveLeaf_3_09
public import SuranyiProof.SieveLeaf_3_10
public import SuranyiProof.SieveLeaf_3_11
public import SuranyiProof.SieveLeaf_3_12
public import SuranyiProof.SieveLeaf_3_13
public import SuranyiProof.SieveLeaf_3_14
public import SuranyiProof.SieveLeaf_3_15
public import SuranyiProof.SieveLeaf_3_16
public import SuranyiProof.SieveLeaf_3_17
public import SuranyiProof.SieveLeaf_3_18
public import SuranyiProof.SieveLeaf_3_19
public import SuranyiProof.SieveLeaf_3_20
public import SuranyiProof.SievePass_3
public import SuranyiProof.SieveLeaf_6_00
public import SuranyiProof.SieveLeaf_6_01
public import SuranyiProof.SieveLeaf_6_02
public import SuranyiProof.SieveLeaf_6_03
public import SuranyiProof.SieveLeaf_6_04
public import SuranyiProof.SieveLeaf_6_05
public import SuranyiProof.SieveLeaf_6_06
public import SuranyiProof.SieveLeaf_6_07
public import SuranyiProof.SieveLeaf_6_08
public import SuranyiProof.SieveLeaf_6_09
public import SuranyiProof.SievePass_6
public import SuranyiProof.SieveLeaf_9_00
public import SuranyiProof.SieveLeaf_9_01
public import SuranyiProof.SieveLeaf_9_02
public import SuranyiProof.SieveLeaf_9_03
public import SuranyiProof.SieveLeaf_9_04
public import SuranyiProof.SieveLeaf_9_05
public import SuranyiProof.SieveLeaf_9_06
public import SuranyiProof.SieveLeaf_9_07
public import SuranyiProof.SieveLeaf_9_08
public import SuranyiProof.SieveLeaf_9_09
public import SuranyiProof.SieveLeaf_9_10
public import SuranyiProof.SieveLeaf_9_11
public import SuranyiProof.SieveLeaf_9_12
public import SuranyiProof.SieveLeaf_9_13
public import SuranyiProof.SieveLeaf_9_14
public import SuranyiProof.SieveLeaf_9_15
public import SuranyiProof.SieveLeaf_9_16
public import SuranyiProof.SieveLeaf_9_17
public import SuranyiProof.SievePass_9
public import SuranyiProof.SieveLeaf_12_00
public import SuranyiProof.SieveLeaf_12_01
public import SuranyiProof.SieveLeaf_12_02
public import SuranyiProof.SieveLeaf_12_03
public import SuranyiProof.SieveLeaf_12_04
public import SuranyiProof.SieveLeaf_12_05
public import SuranyiProof.SieveLeaf_12_06
public import SuranyiProof.SieveLeaf_12_07
public import SuranyiProof.SieveLeaf_12_08
public import SuranyiProof.SievePass_12
public import SuranyiProof.SieveLeaf_15_00
public import SuranyiProof.SieveLeaf_15_01
public import SuranyiProof.SieveLeaf_15_02
public import SuranyiProof.SieveLeaf_15_03
public import SuranyiProof.SieveLeaf_15_04
public import SuranyiProof.SieveLeaf_15_05
public import SuranyiProof.SieveLeaf_15_06
public import SuranyiProof.SieveLeaf_15_07
public import SuranyiProof.SieveLeaf_15_08
public import SuranyiProof.SieveLeaf_15_09
public import SuranyiProof.SieveLeaf_15_10
public import SuranyiProof.SieveLeaf_15_11
public import SuranyiProof.SieveLeaf_15_12
public import SuranyiProof.SieveLeaf_15_13
public import SuranyiProof.SieveLeaf_15_14
public import SuranyiProof.SieveLeaf_15_15
public import SuranyiProof.SieveLeaf_15_16
public import SuranyiProof.SieveLeaf_15_17
public import SuranyiProof.SieveLeaf_15_18
public import SuranyiProof.SievePass_15

@[expose] public section



namespace SuranyiSieve



private lemma cov_3_00 : allCover leaf_3_00 3 55609 4 55609 0 = true := by
  have hcov : allCoverOdd leaf_3_00 3 55609 4 27804 0 = true := by
    have h0 := leaf_3_00_c0
    have h1 : allCoverOdd leaf_3_00 3 55609 4 8000 0 = true := by rw [show 8000 = 4000 + 4000 by rfl, allCoverOdd_add]; simp [h0, leaf_3_00_c1]
    have h2 : allCoverOdd leaf_3_00 3 55609 4 12000 0 = true := by rw [show 12000 = 8000 + 4000 by rfl, allCoverOdd_add]; simp [h1, leaf_3_00_c2]
    have h3 : allCoverOdd leaf_3_00 3 55609 4 16000 0 = true := by rw [show 16000 = 12000 + 4000 by rfl, allCoverOdd_add]; simp [h2, leaf_3_00_c3]
    have h4 : allCoverOdd leaf_3_00 3 55609 4 20000 0 = true := by rw [show 20000 = 16000 + 4000 by rfl, allCoverOdd_add]; simp [h3, leaf_3_00_c4]
    have h5 : allCoverOdd leaf_3_00 3 55609 4 24000 0 = true := by rw [show 24000 = 20000 + 4000 by rfl, allCoverOdd_add]; simp [h4, leaf_3_00_c5]
    have h6 : allCoverOdd leaf_3_00 3 55609 4 27804 0 = true := by rw [show 27804 = 24000 + 3804 by rfl, allCoverOdd_add]; simp [h5, leaf_3_00_c6]
    exact h6
  exact allCover_of_odd leaf_3_00 3 55609 4 (by decide) (by simp) leaf_3_00_zero hcov

private lemma cov_3_01 : allCover leaf_3_01 3 55373 4 55373 0 = true := by
  have hcov : allCoverOdd leaf_3_01 3 55373 4 27686 0 = true := by
    have h0 := leaf_3_01_c0
    have h1 : allCoverOdd leaf_3_01 3 55373 4 8000 0 = true := by rw [show 8000 = 4000 + 4000 by rfl, allCoverOdd_add]; simp [h0, leaf_3_01_c1]
    have h2 : allCoverOdd leaf_3_01 3 55373 4 12000 0 = true := by rw [show 12000 = 8000 + 4000 by rfl, allCoverOdd_add]; simp [h1, leaf_3_01_c2]
    have h3 : allCoverOdd leaf_3_01 3 55373 4 16000 0 = true := by rw [show 16000 = 12000 + 4000 by rfl, allCoverOdd_add]; simp [h2, leaf_3_01_c3]
    have h4 : allCoverOdd leaf_3_01 3 55373 4 20000 0 = true := by rw [show 20000 = 16000 + 4000 by rfl, allCoverOdd_add]; simp [h3, leaf_3_01_c4]
    have h5 : allCoverOdd leaf_3_01 3 55373 4 24000 0 = true := by rw [show 24000 = 20000 + 4000 by rfl, allCoverOdd_add]; simp [h4, leaf_3_01_c5]
    have h6 : allCoverOdd leaf_3_01 3 55373 4 27686 0 = true := by rw [show 27686 = 24000 + 3686 by rfl, allCoverOdd_add]; simp [h5, leaf_3_01_c6]
    exact h6
  exact allCover_of_odd leaf_3_01 3 55373 4 (by decide) (by simp) leaf_3_01_zero hcov

private lemma cov_3_02 : allCover leaf_3_02 3 55291 4 55291 0 = true := by
  have hcov : allCoverOdd leaf_3_02 3 55291 4 27645 0 = true := by
    have h0 := leaf_3_02_c0
    have h1 : allCoverOdd leaf_3_02 3 55291 4 8000 0 = true := by rw [show 8000 = 4000 + 4000 by rfl, allCoverOdd_add]; simp [h0, leaf_3_02_c1]
    have h2 : allCoverOdd leaf_3_02 3 55291 4 12000 0 = true := by rw [show 12000 = 8000 + 4000 by rfl, allCoverOdd_add]; simp [h1, leaf_3_02_c2]
    have h3 : allCoverOdd leaf_3_02 3 55291 4 16000 0 = true := by rw [show 16000 = 12000 + 4000 by rfl, allCoverOdd_add]; simp [h2, leaf_3_02_c3]
    have h4 : allCoverOdd leaf_3_02 3 55291 4 20000 0 = true := by rw [show 20000 = 16000 + 4000 by rfl, allCoverOdd_add]; simp [h3, leaf_3_02_c4]
    have h5 : allCoverOdd leaf_3_02 3 55291 4 24000 0 = true := by rw [show 24000 = 20000 + 4000 by rfl, allCoverOdd_add]; simp [h4, leaf_3_02_c5]
    have h6 : allCoverOdd leaf_3_02 3 55291 4 27645 0 = true := by rw [show 27645 = 24000 + 3645 by rfl, allCoverOdd_add]; simp [h5, leaf_3_02_c6]
    exact h6
  exact allCover_of_odd leaf_3_02 3 55291 4 (by decide) (by simp) leaf_3_02_zero hcov

private lemma cov_3_03 : allCover leaf_3_03 3 55219 4 55219 0 = true := by
  have hcov : allCoverOdd leaf_3_03 3 55219 4 27609 0 = true := by
    have h0 := leaf_3_03_c0
    have h1 : allCoverOdd leaf_3_03 3 55219 4 8000 0 = true := by rw [show 8000 = 4000 + 4000 by rfl, allCoverOdd_add]; simp [h0, leaf_3_03_c1]
    have h2 : allCoverOdd leaf_3_03 3 55219 4 12000 0 = true := by rw [show 12000 = 8000 + 4000 by rfl, allCoverOdd_add]; simp [h1, leaf_3_03_c2]
    have h3 : allCoverOdd leaf_3_03 3 55219 4 16000 0 = true := by rw [show 16000 = 12000 + 4000 by rfl, allCoverOdd_add]; simp [h2, leaf_3_03_c3]
    have h4 : allCoverOdd leaf_3_03 3 55219 4 20000 0 = true := by rw [show 20000 = 16000 + 4000 by rfl, allCoverOdd_add]; simp [h3, leaf_3_03_c4]
    have h5 : allCoverOdd leaf_3_03 3 55219 4 24000 0 = true := by rw [show 24000 = 20000 + 4000 by rfl, allCoverOdd_add]; simp [h4, leaf_3_03_c5]
    have h6 : allCoverOdd leaf_3_03 3 55219 4 27609 0 = true := by rw [show 27609 = 24000 + 3609 by rfl, allCoverOdd_add]; simp [h5, leaf_3_03_c6]
    exact h6
  exact allCover_of_odd leaf_3_03 3 55219 4 (by decide) (by simp) leaf_3_03_zero hcov

private lemma cov_3_04 : allCover leaf_3_04 3 55673 4 55673 0 = true := by
  have hcov : allCoverOdd leaf_3_04 3 55673 4 27836 0 = true := by
    have h0 := leaf_3_04_c0
    have h1 : allCoverOdd leaf_3_04 3 55673 4 8000 0 = true := by rw [show 8000 = 4000 + 4000 by rfl, allCoverOdd_add]; simp [h0, leaf_3_04_c1]
    have h2 : allCoverOdd leaf_3_04 3 55673 4 12000 0 = true := by rw [show 12000 = 8000 + 4000 by rfl, allCoverOdd_add]; simp [h1, leaf_3_04_c2]
    have h3 : allCoverOdd leaf_3_04 3 55673 4 16000 0 = true := by rw [show 16000 = 12000 + 4000 by rfl, allCoverOdd_add]; simp [h2, leaf_3_04_c3]
    have h4 : allCoverOdd leaf_3_04 3 55673 4 20000 0 = true := by rw [show 20000 = 16000 + 4000 by rfl, allCoverOdd_add]; simp [h3, leaf_3_04_c4]
    have h5 : allCoverOdd leaf_3_04 3 55673 4 24000 0 = true := by rw [show 24000 = 20000 + 4000 by rfl, allCoverOdd_add]; simp [h4, leaf_3_04_c5]
    have h6 : allCoverOdd leaf_3_04 3 55673 4 27836 0 = true := by rw [show 27836 = 24000 + 3836 by rfl, allCoverOdd_add]; simp [h5, leaf_3_04_c6]
    exact h6
  exact allCover_of_odd leaf_3_04 3 55673 4 (by decide) (by simp) leaf_3_04_zero hcov

private lemma cov_3_05 : allCover leaf_3_05 3 55589 4 55589 0 = true := by
  have hcov : allCoverOdd leaf_3_05 3 55589 4 27794 0 = true := by
    have h0 := leaf_3_05_c0
    have h1 : allCoverOdd leaf_3_05 3 55589 4 8000 0 = true := by rw [show 8000 = 4000 + 4000 by rfl, allCoverOdd_add]; simp [h0, leaf_3_05_c1]
    have h2 : allCoverOdd leaf_3_05 3 55589 4 12000 0 = true := by rw [show 12000 = 8000 + 4000 by rfl, allCoverOdd_add]; simp [h1, leaf_3_05_c2]
    have h3 : allCoverOdd leaf_3_05 3 55589 4 16000 0 = true := by rw [show 16000 = 12000 + 4000 by rfl, allCoverOdd_add]; simp [h2, leaf_3_05_c3]
    have h4 : allCoverOdd leaf_3_05 3 55589 4 20000 0 = true := by rw [show 20000 = 16000 + 4000 by rfl, allCoverOdd_add]; simp [h3, leaf_3_05_c4]
    have h5 : allCoverOdd leaf_3_05 3 55589 4 24000 0 = true := by rw [show 24000 = 20000 + 4000 by rfl, allCoverOdd_add]; simp [h4, leaf_3_05_c5]
    have h6 : allCoverOdd leaf_3_05 3 55589 4 27794 0 = true := by rw [show 27794 = 24000 + 3794 by rfl, allCoverOdd_add]; simp [h5, leaf_3_05_c6]
    exact h6
  exact allCover_of_odd leaf_3_05 3 55589 4 (by decide) (by simp) leaf_3_05_zero hcov

private lemma cov_3_06 : allCover leaf_3_06 3 55163 4 55163 0 = true := by
  have hcov : allCoverOdd leaf_3_06 3 55163 4 27581 0 = true := by
    have h0 := leaf_3_06_c0
    have h1 : allCoverOdd leaf_3_06 3 55163 4 8000 0 = true := by rw [show 8000 = 4000 + 4000 by rfl, allCoverOdd_add]; simp [h0, leaf_3_06_c1]
    have h2 : allCoverOdd leaf_3_06 3 55163 4 12000 0 = true := by rw [show 12000 = 8000 + 4000 by rfl, allCoverOdd_add]; simp [h1, leaf_3_06_c2]
    have h3 : allCoverOdd leaf_3_06 3 55163 4 16000 0 = true := by rw [show 16000 = 12000 + 4000 by rfl, allCoverOdd_add]; simp [h2, leaf_3_06_c3]
    have h4 : allCoverOdd leaf_3_06 3 55163 4 20000 0 = true := by rw [show 20000 = 16000 + 4000 by rfl, allCoverOdd_add]; simp [h3, leaf_3_06_c4]
    have h5 : allCoverOdd leaf_3_06 3 55163 4 24000 0 = true := by rw [show 24000 = 20000 + 4000 by rfl, allCoverOdd_add]; simp [h4, leaf_3_06_c5]
    have h6 : allCoverOdd leaf_3_06 3 55163 4 27581 0 = true := by rw [show 27581 = 24000 + 3581 by rfl, allCoverOdd_add]; simp [h5, leaf_3_06_c6]
    exact h6
  exact allCover_of_odd leaf_3_06 3 55163 4 (by decide) (by simp) leaf_3_06_zero hcov

private lemma cov_3_07 : allCover leaf_3_07 3 55441 4 55441 0 = true := by
  have hcov : allCoverOdd leaf_3_07 3 55441 4 27720 0 = true := by
    have h0 := leaf_3_07_c0
    have h1 : allCoverOdd leaf_3_07 3 55441 4 8000 0 = true := by rw [show 8000 = 4000 + 4000 by rfl, allCoverOdd_add]; simp [h0, leaf_3_07_c1]
    have h2 : allCoverOdd leaf_3_07 3 55441 4 12000 0 = true := by rw [show 12000 = 8000 + 4000 by rfl, allCoverOdd_add]; simp [h1, leaf_3_07_c2]
    have h3 : allCoverOdd leaf_3_07 3 55441 4 16000 0 = true := by rw [show 16000 = 12000 + 4000 by rfl, allCoverOdd_add]; simp [h2, leaf_3_07_c3]
    have h4 : allCoverOdd leaf_3_07 3 55441 4 20000 0 = true := by rw [show 20000 = 16000 + 4000 by rfl, allCoverOdd_add]; simp [h3, leaf_3_07_c4]
    have h5 : allCoverOdd leaf_3_07 3 55441 4 24000 0 = true := by rw [show 24000 = 20000 + 4000 by rfl, allCoverOdd_add]; simp [h4, leaf_3_07_c5]
    have h6 : allCoverOdd leaf_3_07 3 55441 4 27720 0 = true := by rw [show 27720 = 24000 + 3720 by rfl, allCoverOdd_add]; simp [h5, leaf_3_07_c6]
    exact h6
  exact allCover_of_odd leaf_3_07 3 55441 4 (by decide) (by simp) leaf_3_07_zero hcov

private lemma cov_3_08 : allCover leaf_3_08 3 55009 4 55009 0 = true := by
  have hcov : allCoverOdd leaf_3_08 3 55009 4 27504 0 = true := by
    have h0 := leaf_3_08_c0
    have h1 : allCoverOdd leaf_3_08 3 55009 4 8000 0 = true := by rw [show 8000 = 4000 + 4000 by rfl, allCoverOdd_add]; simp [h0, leaf_3_08_c1]
    have h2 : allCoverOdd leaf_3_08 3 55009 4 12000 0 = true := by rw [show 12000 = 8000 + 4000 by rfl, allCoverOdd_add]; simp [h1, leaf_3_08_c2]
    have h3 : allCoverOdd leaf_3_08 3 55009 4 16000 0 = true := by rw [show 16000 = 12000 + 4000 by rfl, allCoverOdd_add]; simp [h2, leaf_3_08_c3]
    have h4 : allCoverOdd leaf_3_08 3 55009 4 20000 0 = true := by rw [show 20000 = 16000 + 4000 by rfl, allCoverOdd_add]; simp [h3, leaf_3_08_c4]
    have h5 : allCoverOdd leaf_3_08 3 55009 4 24000 0 = true := by rw [show 24000 = 20000 + 4000 by rfl, allCoverOdd_add]; simp [h4, leaf_3_08_c5]
    have h6 : allCoverOdd leaf_3_08 3 55009 4 27504 0 = true := by rw [show 27504 = 24000 + 3504 by rfl, allCoverOdd_add]; simp [h5, leaf_3_08_c6]
    exact h6
  exact allCover_of_odd leaf_3_08 3 55009 4 (by decide) (by simp) leaf_3_08_zero hcov

private lemma cov_3_09 : allCover leaf_3_09 3 55259 4 55259 0 = true := by
  have hcov : allCoverOdd leaf_3_09 3 55259 4 27629 0 = true := by
    have h0 := leaf_3_09_c0
    have h1 : allCoverOdd leaf_3_09 3 55259 4 8000 0 = true := by rw [show 8000 = 4000 + 4000 by rfl, allCoverOdd_add]; simp [h0, leaf_3_09_c1]
    have h2 : allCoverOdd leaf_3_09 3 55259 4 12000 0 = true := by rw [show 12000 = 8000 + 4000 by rfl, allCoverOdd_add]; simp [h1, leaf_3_09_c2]
    have h3 : allCoverOdd leaf_3_09 3 55259 4 16000 0 = true := by rw [show 16000 = 12000 + 4000 by rfl, allCoverOdd_add]; simp [h2, leaf_3_09_c3]
    have h4 : allCoverOdd leaf_3_09 3 55259 4 20000 0 = true := by rw [show 20000 = 16000 + 4000 by rfl, allCoverOdd_add]; simp [h3, leaf_3_09_c4]
    have h5 : allCoverOdd leaf_3_09 3 55259 4 24000 0 = true := by rw [show 24000 = 20000 + 4000 by rfl, allCoverOdd_add]; simp [h4, leaf_3_09_c5]
    have h6 : allCoverOdd leaf_3_09 3 55259 4 27629 0 = true := by rw [show 27629 = 24000 + 3629 by rfl, allCoverOdd_add]; simp [h5, leaf_3_09_c6]
    exact h6
  exact allCover_of_odd leaf_3_09 3 55259 4 (by decide) (by simp) leaf_3_09_zero hcov

private lemma cov_3_10 : allCover leaf_3_10 3 55201 4 55201 0 = true := by
  have hcov : allCoverOdd leaf_3_10 3 55201 4 27600 0 = true := by
    have h0 := leaf_3_10_c0
    have h1 : allCoverOdd leaf_3_10 3 55201 4 8000 0 = true := by rw [show 8000 = 4000 + 4000 by rfl, allCoverOdd_add]; simp [h0, leaf_3_10_c1]
    have h2 : allCoverOdd leaf_3_10 3 55201 4 12000 0 = true := by rw [show 12000 = 8000 + 4000 by rfl, allCoverOdd_add]; simp [h1, leaf_3_10_c2]
    have h3 : allCoverOdd leaf_3_10 3 55201 4 16000 0 = true := by rw [show 16000 = 12000 + 4000 by rfl, allCoverOdd_add]; simp [h2, leaf_3_10_c3]
    have h4 : allCoverOdd leaf_3_10 3 55201 4 20000 0 = true := by rw [show 20000 = 16000 + 4000 by rfl, allCoverOdd_add]; simp [h3, leaf_3_10_c4]
    have h5 : allCoverOdd leaf_3_10 3 55201 4 24000 0 = true := by rw [show 24000 = 20000 + 4000 by rfl, allCoverOdd_add]; simp [h4, leaf_3_10_c5]
    have h6 : allCoverOdd leaf_3_10 3 55201 4 27600 0 = true := by rw [show 27600 = 24000 + 3600 by rfl, allCoverOdd_add]; simp [h5, leaf_3_10_c6]
    exact h6
  exact allCover_of_odd leaf_3_10 3 55201 4 (by decide) (by simp) leaf_3_10_zero hcov

private lemma cov_3_11 : allCover leaf_3_11 3 55021 4 55021 0 = true := by
  have hcov : allCoverOdd leaf_3_11 3 55021 4 27510 0 = true := by
    have h0 := leaf_3_11_c0
    have h1 : allCoverOdd leaf_3_11 3 55021 4 8000 0 = true := by rw [show 8000 = 4000 + 4000 by rfl, allCoverOdd_add]; simp [h0, leaf_3_11_c1]
    have h2 : allCoverOdd leaf_3_11 3 55021 4 12000 0 = true := by rw [show 12000 = 8000 + 4000 by rfl, allCoverOdd_add]; simp [h1, leaf_3_11_c2]
    have h3 : allCoverOdd leaf_3_11 3 55021 4 16000 0 = true := by rw [show 16000 = 12000 + 4000 by rfl, allCoverOdd_add]; simp [h2, leaf_3_11_c3]
    have h4 : allCoverOdd leaf_3_11 3 55021 4 20000 0 = true := by rw [show 20000 = 16000 + 4000 by rfl, allCoverOdd_add]; simp [h3, leaf_3_11_c4]
    have h5 : allCoverOdd leaf_3_11 3 55021 4 24000 0 = true := by rw [show 24000 = 20000 + 4000 by rfl, allCoverOdd_add]; simp [h4, leaf_3_11_c5]
    have h6 : allCoverOdd leaf_3_11 3 55021 4 27510 0 = true := by rw [show 27510 = 24000 + 3510 by rfl, allCoverOdd_add]; simp [h5, leaf_3_11_c6]
    exact h6
  exact allCover_of_odd leaf_3_11 3 55021 4 (by decide) (by simp) leaf_3_11_zero hcov

private lemma cov_3_12 : allCover leaf_3_12 3 55049 4 55049 0 = true := by
  have hcov : allCoverOdd leaf_3_12 3 55049 4 27524 0 = true := by
    have h0 := leaf_3_12_c0
    have h1 : allCoverOdd leaf_3_12 3 55049 4 8000 0 = true := by rw [show 8000 = 4000 + 4000 by rfl, allCoverOdd_add]; simp [h0, leaf_3_12_c1]
    have h2 : allCoverOdd leaf_3_12 3 55049 4 12000 0 = true := by rw [show 12000 = 8000 + 4000 by rfl, allCoverOdd_add]; simp [h1, leaf_3_12_c2]
    have h3 : allCoverOdd leaf_3_12 3 55049 4 16000 0 = true := by rw [show 16000 = 12000 + 4000 by rfl, allCoverOdd_add]; simp [h2, leaf_3_12_c3]
    have h4 : allCoverOdd leaf_3_12 3 55049 4 20000 0 = true := by rw [show 20000 = 16000 + 4000 by rfl, allCoverOdd_add]; simp [h3, leaf_3_12_c4]
    have h5 : allCoverOdd leaf_3_12 3 55049 4 24000 0 = true := by rw [show 24000 = 20000 + 4000 by rfl, allCoverOdd_add]; simp [h4, leaf_3_12_c5]
    have h6 : allCoverOdd leaf_3_12 3 55049 4 27524 0 = true := by rw [show 27524 = 24000 + 3524 by rfl, allCoverOdd_add]; simp [h5, leaf_3_12_c6]
    exact h6
  exact allCover_of_odd leaf_3_12 3 55049 4 (by decide) (by simp) leaf_3_12_zero hcov

private lemma cov_3_13 : allCover leaf_3_13 3 55579 4 55579 0 = true := by
  have hcov : allCoverOdd leaf_3_13 3 55579 4 27789 0 = true := by
    have h0 := leaf_3_13_c0
    have h1 : allCoverOdd leaf_3_13 3 55579 4 8000 0 = true := by rw [show 8000 = 4000 + 4000 by rfl, allCoverOdd_add]; simp [h0, leaf_3_13_c1]
    have h2 : allCoverOdd leaf_3_13 3 55579 4 12000 0 = true := by rw [show 12000 = 8000 + 4000 by rfl, allCoverOdd_add]; simp [h1, leaf_3_13_c2]
    have h3 : allCoverOdd leaf_3_13 3 55579 4 16000 0 = true := by rw [show 16000 = 12000 + 4000 by rfl, allCoverOdd_add]; simp [h2, leaf_3_13_c3]
    have h4 : allCoverOdd leaf_3_13 3 55579 4 20000 0 = true := by rw [show 20000 = 16000 + 4000 by rfl, allCoverOdd_add]; simp [h3, leaf_3_13_c4]
    have h5 : allCoverOdd leaf_3_13 3 55579 4 24000 0 = true := by rw [show 24000 = 20000 + 4000 by rfl, allCoverOdd_add]; simp [h4, leaf_3_13_c5]
    have h6 : allCoverOdd leaf_3_13 3 55579 4 27789 0 = true := by rw [show 27789 = 24000 + 3789 by rfl, allCoverOdd_add]; simp [h5, leaf_3_13_c6]
    exact h6
  exact allCover_of_odd leaf_3_13 3 55579 4 (by decide) (by simp) leaf_3_13_zero hcov

private lemma cov_3_14 : allCover leaf_3_14 3 55633 4 55633 0 = true := by
  have hcov : allCoverOdd leaf_3_14 3 55633 4 27816 0 = true := by
    have h0 := leaf_3_14_c0
    have h1 : allCoverOdd leaf_3_14 3 55633 4 8000 0 = true := by rw [show 8000 = 4000 + 4000 by rfl, allCoverOdd_add]; simp [h0, leaf_3_14_c1]
    have h2 : allCoverOdd leaf_3_14 3 55633 4 12000 0 = true := by rw [show 12000 = 8000 + 4000 by rfl, allCoverOdd_add]; simp [h1, leaf_3_14_c2]
    have h3 : allCoverOdd leaf_3_14 3 55633 4 16000 0 = true := by rw [show 16000 = 12000 + 4000 by rfl, allCoverOdd_add]; simp [h2, leaf_3_14_c3]
    have h4 : allCoverOdd leaf_3_14 3 55633 4 20000 0 = true := by rw [show 20000 = 16000 + 4000 by rfl, allCoverOdd_add]; simp [h3, leaf_3_14_c4]
    have h5 : allCoverOdd leaf_3_14 3 55633 4 24000 0 = true := by rw [show 24000 = 20000 + 4000 by rfl, allCoverOdd_add]; simp [h4, leaf_3_14_c5]
    have h6 : allCoverOdd leaf_3_14 3 55633 4 27816 0 = true := by rw [show 27816 = 24000 + 3816 by rfl, allCoverOdd_add]; simp [h5, leaf_3_14_c6]
    exact h6
  exact allCover_of_odd leaf_3_14 3 55633 4 (by decide) (by simp) leaf_3_14_zero hcov

private lemma cov_3_15 : allCover leaf_3_15 3 55631 4 55631 0 = true := by
  have hcov : allCoverOdd leaf_3_15 3 55631 4 27815 0 = true := by
    have h0 := leaf_3_15_c0
    have h1 : allCoverOdd leaf_3_15 3 55631 4 8000 0 = true := by rw [show 8000 = 4000 + 4000 by rfl, allCoverOdd_add]; simp [h0, leaf_3_15_c1]
    have h2 : allCoverOdd leaf_3_15 3 55631 4 12000 0 = true := by rw [show 12000 = 8000 + 4000 by rfl, allCoverOdd_add]; simp [h1, leaf_3_15_c2]
    have h3 : allCoverOdd leaf_3_15 3 55631 4 16000 0 = true := by rw [show 16000 = 12000 + 4000 by rfl, allCoverOdd_add]; simp [h2, leaf_3_15_c3]
    have h4 : allCoverOdd leaf_3_15 3 55631 4 20000 0 = true := by rw [show 20000 = 16000 + 4000 by rfl, allCoverOdd_add]; simp [h3, leaf_3_15_c4]
    have h5 : allCoverOdd leaf_3_15 3 55631 4 24000 0 = true := by rw [show 24000 = 20000 + 4000 by rfl, allCoverOdd_add]; simp [h4, leaf_3_15_c5]
    have h6 : allCoverOdd leaf_3_15 3 55631 4 27815 0 = true := by rw [show 27815 = 24000 + 3815 by rfl, allCoverOdd_add]; simp [h5, leaf_3_15_c6]
    exact h6
  exact allCover_of_odd leaf_3_15 3 55631 4 (by decide) (by simp) leaf_3_15_zero hcov

private lemma cov_3_16 : allCover leaf_3_16 3 55061 4 55061 0 = true := by
  have hcov : allCoverOdd leaf_3_16 3 55061 4 27530 0 = true := by
    have h0 := leaf_3_16_c0
    have h1 : allCoverOdd leaf_3_16 3 55061 4 8000 0 = true := by rw [show 8000 = 4000 + 4000 by rfl, allCoverOdd_add]; simp [h0, leaf_3_16_c1]
    have h2 : allCoverOdd leaf_3_16 3 55061 4 12000 0 = true := by rw [show 12000 = 8000 + 4000 by rfl, allCoverOdd_add]; simp [h1, leaf_3_16_c2]
    have h3 : allCoverOdd leaf_3_16 3 55061 4 16000 0 = true := by rw [show 16000 = 12000 + 4000 by rfl, allCoverOdd_add]; simp [h2, leaf_3_16_c3]
    have h4 : allCoverOdd leaf_3_16 3 55061 4 20000 0 = true := by rw [show 20000 = 16000 + 4000 by rfl, allCoverOdd_add]; simp [h3, leaf_3_16_c4]
    have h5 : allCoverOdd leaf_3_16 3 55061 4 24000 0 = true := by rw [show 24000 = 20000 + 4000 by rfl, allCoverOdd_add]; simp [h4, leaf_3_16_c5]
    have h6 : allCoverOdd leaf_3_16 3 55061 4 27530 0 = true := by rw [show 27530 = 24000 + 3530 by rfl, allCoverOdd_add]; simp [h5, leaf_3_16_c6]
    exact h6
  exact allCover_of_odd leaf_3_16 3 55061 4 (by decide) (by simp) leaf_3_16_zero hcov

private lemma cov_3_17 : allCover leaf_3_17 3 55529 4 55529 0 = true := by
  have hcov : allCoverOdd leaf_3_17 3 55529 4 27764 0 = true := by
    have h0 := leaf_3_17_c0
    have h1 : allCoverOdd leaf_3_17 3 55529 4 8000 0 = true := by rw [show 8000 = 4000 + 4000 by rfl, allCoverOdd_add]; simp [h0, leaf_3_17_c1]
    have h2 : allCoverOdd leaf_3_17 3 55529 4 12000 0 = true := by rw [show 12000 = 8000 + 4000 by rfl, allCoverOdd_add]; simp [h1, leaf_3_17_c2]
    have h3 : allCoverOdd leaf_3_17 3 55529 4 16000 0 = true := by rw [show 16000 = 12000 + 4000 by rfl, allCoverOdd_add]; simp [h2, leaf_3_17_c3]
    have h4 : allCoverOdd leaf_3_17 3 55529 4 20000 0 = true := by rw [show 20000 = 16000 + 4000 by rfl, allCoverOdd_add]; simp [h3, leaf_3_17_c4]
    have h5 : allCoverOdd leaf_3_17 3 55529 4 24000 0 = true := by rw [show 24000 = 20000 + 4000 by rfl, allCoverOdd_add]; simp [h4, leaf_3_17_c5]
    have h6 : allCoverOdd leaf_3_17 3 55529 4 27764 0 = true := by rw [show 27764 = 24000 + 3764 by rfl, allCoverOdd_add]; simp [h5, leaf_3_17_c6]
    exact h6
  exact allCover_of_odd leaf_3_17 3 55529 4 (by decide) (by simp) leaf_3_17_zero hcov

private lemma cov_3_18 : allCover leaf_3_18 3 55109 4 55109 0 = true := by
  have hcov : allCoverOdd leaf_3_18 3 55109 4 27554 0 = true := by
    have h0 := leaf_3_18_c0
    have h1 : allCoverOdd leaf_3_18 3 55109 4 8000 0 = true := by rw [show 8000 = 4000 + 4000 by rfl, allCoverOdd_add]; simp [h0, leaf_3_18_c1]
    have h2 : allCoverOdd leaf_3_18 3 55109 4 12000 0 = true := by rw [show 12000 = 8000 + 4000 by rfl, allCoverOdd_add]; simp [h1, leaf_3_18_c2]
    have h3 : allCoverOdd leaf_3_18 3 55109 4 16000 0 = true := by rw [show 16000 = 12000 + 4000 by rfl, allCoverOdd_add]; simp [h2, leaf_3_18_c3]
    have h4 : allCoverOdd leaf_3_18 3 55109 4 20000 0 = true := by rw [show 20000 = 16000 + 4000 by rfl, allCoverOdd_add]; simp [h3, leaf_3_18_c4]
    have h5 : allCoverOdd leaf_3_18 3 55109 4 24000 0 = true := by rw [show 24000 = 20000 + 4000 by rfl, allCoverOdd_add]; simp [h4, leaf_3_18_c5]
    have h6 : allCoverOdd leaf_3_18 3 55109 4 27554 0 = true := by rw [show 27554 = 24000 + 3554 by rfl, allCoverOdd_add]; simp [h5, leaf_3_18_c6]
    exact h6
  exact allCover_of_odd leaf_3_18 3 55109 4 (by decide) (by simp) leaf_3_18_zero hcov

private lemma cov_3_19 : allCover leaf_3_19 3 55073 4 55073 0 = true := by
  have hcov : allCoverOdd leaf_3_19 3 55073 4 27536 0 = true := by
    have h0 := leaf_3_19_c0
    have h1 : allCoverOdd leaf_3_19 3 55073 4 8000 0 = true := by rw [show 8000 = 4000 + 4000 by rfl, allCoverOdd_add]; simp [h0, leaf_3_19_c1]
    have h2 : allCoverOdd leaf_3_19 3 55073 4 12000 0 = true := by rw [show 12000 = 8000 + 4000 by rfl, allCoverOdd_add]; simp [h1, leaf_3_19_c2]
    have h3 : allCoverOdd leaf_3_19 3 55073 4 16000 0 = true := by rw [show 16000 = 12000 + 4000 by rfl, allCoverOdd_add]; simp [h2, leaf_3_19_c3]
    have h4 : allCoverOdd leaf_3_19 3 55073 4 20000 0 = true := by rw [show 20000 = 16000 + 4000 by rfl, allCoverOdd_add]; simp [h3, leaf_3_19_c4]
    have h5 : allCoverOdd leaf_3_19 3 55073 4 24000 0 = true := by rw [show 24000 = 20000 + 4000 by rfl, allCoverOdd_add]; simp [h4, leaf_3_19_c5]
    have h6 : allCoverOdd leaf_3_19 3 55073 4 27536 0 = true := by rw [show 27536 = 24000 + 3536 by rfl, allCoverOdd_add]; simp [h5, leaf_3_19_c6]
    exact h6
  exact allCover_of_odd leaf_3_19 3 55073 4 (by decide) (by simp) leaf_3_19_zero hcov

private lemma cov_3_20 : allCover leaf_3_20 3 55001 4 55001 0 = true := by
  have hcov : allCoverOdd leaf_3_20 3 55001 4 27500 0 = true := by
    have h0 := leaf_3_20_c0
    have h1 : allCoverOdd leaf_3_20 3 55001 4 8000 0 = true := by rw [show 8000 = 4000 + 4000 by rfl, allCoverOdd_add]; simp [h0, leaf_3_20_c1]
    have h2 : allCoverOdd leaf_3_20 3 55001 4 12000 0 = true := by rw [show 12000 = 8000 + 4000 by rfl, allCoverOdd_add]; simp [h1, leaf_3_20_c2]
    have h3 : allCoverOdd leaf_3_20 3 55001 4 16000 0 = true := by rw [show 16000 = 12000 + 4000 by rfl, allCoverOdd_add]; simp [h2, leaf_3_20_c3]
    have h4 : allCoverOdd leaf_3_20 3 55001 4 20000 0 = true := by rw [show 20000 = 16000 + 4000 by rfl, allCoverOdd_add]; simp [h3, leaf_3_20_c4]
    have h5 : allCoverOdd leaf_3_20 3 55001 4 24000 0 = true := by rw [show 24000 = 20000 + 4000 by rfl, allCoverOdd_add]; simp [h4, leaf_3_20_c5]
    have h6 : allCoverOdd leaf_3_20 3 55001 4 27500 0 = true := by rw [show 27500 = 24000 + 3500 by rfl, allCoverOdd_add]; simp [h5, leaf_3_20_c6]
    exact h6
  exact allCover_of_odd leaf_3_20 3 55001 4 (by decide) (by simp) leaf_3_20_zero hcov

private lemma M_3_gt : 1 < M_3 := by decide +kernel

private lemma ps_3_dvd : ∀ x ∈ ps_3, 1 < x.1 ∧ x.1 ∣ M_3 := by decide +kernel

private lemma ps_3_cov : ∀ x ∈ ps_3, 1 < x.1 ∧ x.1 ∣ M_3 ∧ allCover x.2.2 3 x.1 x.2.1 x.1 0 = true := by
  intro x hx
  have hd := ps_3_dvd x hx
  simp only [ps_3, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨hd.1, hd.2, cov_3_00⟩
  · exact ⟨hd.1, hd.2, cov_3_01⟩
  · exact ⟨hd.1, hd.2, cov_3_02⟩
  · exact ⟨hd.1, hd.2, cov_3_03⟩
  · exact ⟨hd.1, hd.2, cov_3_04⟩
  · exact ⟨hd.1, hd.2, cov_3_05⟩
  · exact ⟨hd.1, hd.2, cov_3_06⟩
  · exact ⟨hd.1, hd.2, cov_3_07⟩
  · exact ⟨hd.1, hd.2, cov_3_08⟩
  · exact ⟨hd.1, hd.2, cov_3_09⟩
  · exact ⟨hd.1, hd.2, cov_3_10⟩
  · exact ⟨hd.1, hd.2, cov_3_11⟩
  · exact ⟨hd.1, hd.2, cov_3_12⟩
  · exact ⟨hd.1, hd.2, cov_3_13⟩
  · exact ⟨hd.1, hd.2, cov_3_14⟩
  · exact ⟨hd.1, hd.2, cov_3_15⟩
  · exact ⟨hd.1, hd.2, cov_3_16⟩
  · exact ⟨hd.1, hd.2, cov_3_17⟩
  · exact ⟨hd.1, hd.2, cov_3_18⟩
  · exact ⟨hd.1, hd.2, cov_3_19⟩
  · exact ⟨hd.1, hd.2, cov_3_20⟩

private lemma fac_3_0 : (2 - 1).factorial % M_3 = 1 := by simp [Nat.mod_eq_of_lt M_3_gt]

private lemma fac_3_1 : (2501).factorial % M_3 = 3265899871334967906406604528123072463197663864893675586115440997039174876661792562658090549419757010 := by
  have h := congrArg Prod.snd pass_3_c0
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_3 M_3_gt 2500 2 1 (by omega)
    (by rw [show 2 - 1 = 1 by rfl]; exact fac_3_0.symm)
  rw [show 2 - 1 + 2500 = 2501 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_3_2 : (5001).factorial % M_3 = 2571724026239659348406992985915150849036126052685506481557607399673672137485167372950914307442944739 := by
  have h := congrArg Prod.snd pass_3_c1
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_3 M_3_gt 2500 2502 3265899871334967906406604528123072463197663864893675586115440997039174876661792562658090549419757010 (by omega)
    (by rw [show 2502 - 1 = 2501 by rfl]; exact fac_3_1.symm)
  rw [show 2502 - 1 + 2500 = 5001 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_3_3 : (7501).factorial % M_3 = 2074888536517798449778391556181003426471173480410089012146951237325927270147477957658467003888845338 := by
  have h := congrArg Prod.snd pass_3_c2
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_3 M_3_gt 2500 5002 2571724026239659348406992985915150849036126052685506481557607399673672137485167372950914307442944739 (by omega)
    (by rw [show 5002 - 1 = 5001 by rfl]; exact fac_3_2.symm)
  rw [show 5002 - 1 + 2500 = 7501 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_3_4 : (10001).factorial % M_3 = 1518671198314886737866370839541314358051522922802612357570828313455248910742904330086061547999252220 := by
  have h := congrArg Prod.snd pass_3_c3
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_3 M_3_gt 2500 7502 2074888536517798449778391556181003426471173480410089012146951237325927270147477957658467003888845338 (by omega)
    (by rw [show 7502 - 1 = 7501 by rfl]; exact fac_3_3.symm)
  rw [show 7502 - 1 + 2500 = 10001 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_3_5 : (12501).factorial % M_3 = 10780584802787707211651248323140152229057912761693828252163001339497266263972084459293140674760276 := by
  have h := congrArg Prod.snd pass_3_c4
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_3 M_3_gt 2500 10002 1518671198314886737866370839541314358051522922802612357570828313455248910742904330086061547999252220 (by omega)
    (by rw [show 10002 - 1 = 10001 by rfl]; exact fac_3_4.symm)
  rw [show 10002 - 1 + 2500 = 12501 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_3_6 : (15001).factorial % M_3 = 83828238102961040835424064498569433929270553129750153106672006673066523247776040882719948031605905 := by
  have h := congrArg Prod.snd pass_3_c5
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_3 M_3_gt 2500 12502 10780584802787707211651248323140152229057912761693828252163001339497266263972084459293140674760276 (by omega)
    (by rw [show 12502 - 1 = 12501 by rfl]; exact fac_3_5.symm)
  rw [show 12502 - 1 + 2500 = 15001 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_3_7 : (17501).factorial % M_3 = 408587978130789458122304616946952735183208686442672873161928545428970228885059281787703857980161945 := by
  have h := congrArg Prod.snd pass_3_c6
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_3 M_3_gt 2500 15002 83828238102961040835424064498569433929270553129750153106672006673066523247776040882719948031605905 (by omega)
    (by rw [show 15002 - 1 = 15001 by rfl]; exact fac_3_6.symm)
  rw [show 15002 - 1 + 2500 = 17501 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_3_8 : (20001).factorial % M_3 = 235355563689875424715752751816007361373894253198858742059661594213715344465495263715233224630364207 := by
  have h := congrArg Prod.snd pass_3_c7
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_3 M_3_gt 2500 17502 408587978130789458122304616946952735183208686442672873161928545428970228885059281787703857980161945 (by omega)
    (by rw [show 17502 - 1 = 17501 by rfl]; exact fac_3_7.symm)
  rw [show 17502 - 1 + 2500 = 20001 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_3_9 : (22501).factorial % M_3 = 2688146576862128782404842355695322904810190505672735230160590034641787863534818960710914815858074514 := by
  have h := congrArg Prod.snd pass_3_c8
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_3 M_3_gt 2500 20002 235355563689875424715752751816007361373894253198858742059661594213715344465495263715233224630364207 (by omega)
    (by rw [show 20002 - 1 = 20001 by rfl]; exact fac_3_8.symm)
  rw [show 20002 - 1 + 2500 = 22501 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_3_10 : (25001).factorial % M_3 = 3421849105464488310637509577954637192786711509379373846576709147476355632982488710513938372984280910 := by
  have h := congrArg Prod.snd pass_3_c9
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_3 M_3_gt 2500 22502 2688146576862128782404842355695322904810190505672735230160590034641787863534818960710914815858074514 (by omega)
    (by rw [show 22502 - 1 = 22501 by rfl]; exact fac_3_9.symm)
  rw [show 22502 - 1 + 2500 = 25001 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_3_11 : (27501).factorial % M_3 = 3708486338392480038125470995313528328311481356467248979781081490528544101592150195104382744291104042 := by
  have h := congrArg Prod.snd pass_3_c10
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_3 M_3_gt 2500 25002 3421849105464488310637509577954637192786711509379373846576709147476355632982488710513938372984280910 (by omega)
    (by rw [show 25002 - 1 = 25001 by rfl]; exact fac_3_10.symm)
  rw [show 25002 - 1 + 2500 = 27501 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_3_12 : (30001).factorial % M_3 = 1364413649979223828355160708427318949947989598880734156294054313343206952771691879626962065854603010 := by
  have h := congrArg Prod.snd pass_3_c11
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_3 M_3_gt 2500 27502 3708486338392480038125470995313528328311481356467248979781081490528544101592150195104382744291104042 (by omega)
    (by rw [show 27502 - 1 = 27501 by rfl]; exact fac_3_11.symm)
  rw [show 27502 - 1 + 2500 = 30001 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_3_13 : (32501).factorial % M_3 = 2807274047258744265637364187607393840151174896985857070398062396891178600912808312954959903627469720 := by
  have h := congrArg Prod.snd pass_3_c12
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_3 M_3_gt 2500 30002 1364413649979223828355160708427318949947989598880734156294054313343206952771691879626962065854603010 (by omega)
    (by rw [show 30002 - 1 = 30001 by rfl]; exact fac_3_12.symm)
  rw [show 30002 - 1 + 2500 = 32501 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_3_14 : (35001).factorial % M_3 = 403301477584280090360651950385971151864211931825224700066587990695211999952201930513472869666639765 := by
  have h := congrArg Prod.snd pass_3_c13
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_3 M_3_gt 2500 32502 2807274047258744265637364187607393840151174896985857070398062396891178600912808312954959903627469720 (by omega)
    (by rw [show 32502 - 1 = 32501 by rfl]; exact fac_3_13.symm)
  rw [show 32502 - 1 + 2500 = 35001 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_3_15 : (37501).factorial % M_3 = 3180521353337654234167788444105030195830560719884671236821069435504540967105350205151423066122753830 := by
  have h := congrArg Prod.snd pass_3_c14
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_3 M_3_gt 2500 35002 403301477584280090360651950385971151864211931825224700066587990695211999952201930513472869666639765 (by omega)
    (by rw [show 35002 - 1 = 35001 by rfl]; exact fac_3_14.symm)
  rw [show 35002 - 1 + 2500 = 37501 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_3_16 : (40001).factorial % M_3 = 3143480796637305554442424913344474699480588279383553503255982283549958455551695209225968151157377073 := by
  have h := congrArg Prod.snd pass_3_c15
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_3 M_3_gt 2500 37502 3180521353337654234167788444105030195830560719884671236821069435504540967105350205151423066122753830 (by omega)
    (by rw [show 37502 - 1 = 37501 by rfl]; exact fac_3_15.symm)
  rw [show 37502 - 1 + 2500 = 40001 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_3_17 : (42501).factorial % M_3 = 1628417915031913347634187306359655840563853089758330643484234609982474210877912736163687019570764876 := by
  have h := congrArg Prod.snd pass_3_c16
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_3 M_3_gt 2500 40002 3143480796637305554442424913344474699480588279383553503255982283549958455551695209225968151157377073 (by omega)
    (by rw [show 40002 - 1 = 40001 by rfl]; exact fac_3_16.symm)
  rw [show 40002 - 1 + 2500 = 42501 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_3_18 : (45001).factorial % M_3 = 2778174433163057348998821644398927920388925818329330503413547633760187431371633168531206288743645073 := by
  have h := congrArg Prod.snd pass_3_c17
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_3 M_3_gt 2500 42502 1628417915031913347634187306359655840563853089758330643484234609982474210877912736163687019570764876 (by omega)
    (by rw [show 42502 - 1 = 42501 by rfl]; exact fac_3_17.symm)
  rw [show 42502 - 1 + 2500 = 45001 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_3_19 : (47501).factorial % M_3 = 3771277879920505855829976083964779296178185956953977790981681811303803145056814682775046316784258300 := by
  have h := congrArg Prod.snd pass_3_c18
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_3 M_3_gt 2500 45002 2778174433163057348998821644398927920388925818329330503413547633760187431371633168531206288743645073 (by omega)
    (by rw [show 45002 - 1 = 45001 by rfl]; exact fac_3_18.symm)
  rw [show 45002 - 1 + 2500 = 47501 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_3_20 : (50001).factorial % M_3 = 787186644630944769502932711729178644529832124507165771132932399392584009168270941300744987154764035 := by
  have h := congrArg Prod.snd pass_3_c19
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_3 M_3_gt 2500 47502 3771277879920505855829976083964779296178185956953977790981681811303803145056814682775046316784258300 (by omega)
    (by rw [show 47502 - 1 = 47501 by rfl]; exact fac_3_19.symm)
  rw [show 47502 - 1 + 2500 = 50001 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_3_21 : (52501).factorial % M_3 = 1198940073005202814944078400915226569453225744734087395758793115696968206540825872985954971203077226 := by
  have h := congrArg Prod.snd pass_3_c20
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_3 M_3_gt 2500 50002 787186644630944769502932711729178644529832124507165771132932399392584009168270941300744987154764035 (by omega)
    (by rw [show 50002 - 1 = 50001 by rfl]; exact fac_3_20.symm)
  rw [show 50002 - 1 + 2500 = 52501 by rfl] at hf
  exact hf.symm.trans h

private lemma solve_k3 {A B : ℕ} (hA2 : 2 ≤ A) (hA_le : A ≤ 55000) (hAB : A ≤ B)
    (hEq : A.factorial = ∏ i ∈ Finset.range 3, (B + 1 + i)) : A = 6 ∧ B = 7 := by
  have hmem : A ∈ ([3, 4, 5, 6] : List ℕ) := by
    by_cases h0 : A < 2502
    · have hc := congrArg Prod.fst pass_3_c0
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_3 M_3_gt ps_3 3 ps_3_cov 2500 2 1 [] A B (by omega) (by rw [show 2 - 1 = 1 by rfl]; exact fac_3_0.symm) (by omega) h0 hEq
      simpa [hc] using hm
    by_cases h1 : A < 5002
    · have hc := congrArg Prod.fst pass_3_c1
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_3 M_3_gt ps_3 3 ps_3_cov 2500 2502 3265899871334967906406604528123072463197663864893675586115440997039174876661792562658090549419757010 [] A B (by omega) (by rw [show 2502 - 1 = 2501 by rfl]; exact fac_3_1.symm) (by omega) h1 hEq
      simp [hc] at hm
    by_cases h2 : A < 7502
    · have hc := congrArg Prod.fst pass_3_c2
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_3 M_3_gt ps_3 3 ps_3_cov 2500 5002 2571724026239659348406992985915150849036126052685506481557607399673672137485167372950914307442944739 [] A B (by omega) (by rw [show 5002 - 1 = 5001 by rfl]; exact fac_3_2.symm) (by omega) h2 hEq
      simp [hc] at hm
    by_cases h3 : A < 10002
    · have hc := congrArg Prod.fst pass_3_c3
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_3 M_3_gt ps_3 3 ps_3_cov 2500 7502 2074888536517798449778391556181003426471173480410089012146951237325927270147477957658467003888845338 [] A B (by omega) (by rw [show 7502 - 1 = 7501 by rfl]; exact fac_3_3.symm) (by omega) h3 hEq
      simp [hc] at hm
    by_cases h4 : A < 12502
    · have hc := congrArg Prod.fst pass_3_c4
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_3 M_3_gt ps_3 3 ps_3_cov 2500 10002 1518671198314886737866370839541314358051522922802612357570828313455248910742904330086061547999252220 [] A B (by omega) (by rw [show 10002 - 1 = 10001 by rfl]; exact fac_3_4.symm) (by omega) h4 hEq
      simp [hc] at hm
    by_cases h5 : A < 15002
    · have hc := congrArg Prod.fst pass_3_c5
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_3 M_3_gt ps_3 3 ps_3_cov 2500 12502 10780584802787707211651248323140152229057912761693828252163001339497266263972084459293140674760276 [] A B (by omega) (by rw [show 12502 - 1 = 12501 by rfl]; exact fac_3_5.symm) (by omega) h5 hEq
      simp [hc] at hm
    by_cases h6 : A < 17502
    · have hc := congrArg Prod.fst pass_3_c6
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_3 M_3_gt ps_3 3 ps_3_cov 2500 15002 83828238102961040835424064498569433929270553129750153106672006673066523247776040882719948031605905 [] A B (by omega) (by rw [show 15002 - 1 = 15001 by rfl]; exact fac_3_6.symm) (by omega) h6 hEq
      simp [hc] at hm
    by_cases h7 : A < 20002
    · have hc := congrArg Prod.fst pass_3_c7
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_3 M_3_gt ps_3 3 ps_3_cov 2500 17502 408587978130789458122304616946952735183208686442672873161928545428970228885059281787703857980161945 [] A B (by omega) (by rw [show 17502 - 1 = 17501 by rfl]; exact fac_3_7.symm) (by omega) h7 hEq
      simp [hc] at hm
    by_cases h8 : A < 22502
    · have hc := congrArg Prod.fst pass_3_c8
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_3 M_3_gt ps_3 3 ps_3_cov 2500 20002 235355563689875424715752751816007361373894253198858742059661594213715344465495263715233224630364207 [] A B (by omega) (by rw [show 20002 - 1 = 20001 by rfl]; exact fac_3_8.symm) (by omega) h8 hEq
      simp [hc] at hm
    by_cases h9 : A < 25002
    · have hc := congrArg Prod.fst pass_3_c9
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_3 M_3_gt ps_3 3 ps_3_cov 2500 22502 2688146576862128782404842355695322904810190505672735230160590034641787863534818960710914815858074514 [] A B (by omega) (by rw [show 22502 - 1 = 22501 by rfl]; exact fac_3_9.symm) (by omega) h9 hEq
      simp [hc] at hm
    by_cases h10 : A < 27502
    · have hc := congrArg Prod.fst pass_3_c10
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_3 M_3_gt ps_3 3 ps_3_cov 2500 25002 3421849105464488310637509577954637192786711509379373846576709147476355632982488710513938372984280910 [] A B (by omega) (by rw [show 25002 - 1 = 25001 by rfl]; exact fac_3_10.symm) (by omega) h10 hEq
      simp [hc] at hm
    by_cases h11 : A < 30002
    · have hc := congrArg Prod.fst pass_3_c11
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_3 M_3_gt ps_3 3 ps_3_cov 2500 27502 3708486338392480038125470995313528328311481356467248979781081490528544101592150195104382744291104042 [] A B (by omega) (by rw [show 27502 - 1 = 27501 by rfl]; exact fac_3_11.symm) (by omega) h11 hEq
      simp [hc] at hm
    by_cases h12 : A < 32502
    · have hc := congrArg Prod.fst pass_3_c12
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_3 M_3_gt ps_3 3 ps_3_cov 2500 30002 1364413649979223828355160708427318949947989598880734156294054313343206952771691879626962065854603010 [] A B (by omega) (by rw [show 30002 - 1 = 30001 by rfl]; exact fac_3_12.symm) (by omega) h12 hEq
      simp [hc] at hm
    by_cases h13 : A < 35002
    · have hc := congrArg Prod.fst pass_3_c13
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_3 M_3_gt ps_3 3 ps_3_cov 2500 32502 2807274047258744265637364187607393840151174896985857070398062396891178600912808312954959903627469720 [] A B (by omega) (by rw [show 32502 - 1 = 32501 by rfl]; exact fac_3_13.symm) (by omega) h13 hEq
      simp [hc] at hm
    by_cases h14 : A < 37502
    · have hc := congrArg Prod.fst pass_3_c14
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_3 M_3_gt ps_3 3 ps_3_cov 2500 35002 403301477584280090360651950385971151864211931825224700066587990695211999952201930513472869666639765 [] A B (by omega) (by rw [show 35002 - 1 = 35001 by rfl]; exact fac_3_14.symm) (by omega) h14 hEq
      simp [hc] at hm
    by_cases h15 : A < 40002
    · have hc := congrArg Prod.fst pass_3_c15
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_3 M_3_gt ps_3 3 ps_3_cov 2500 37502 3180521353337654234167788444105030195830560719884671236821069435504540967105350205151423066122753830 [] A B (by omega) (by rw [show 37502 - 1 = 37501 by rfl]; exact fac_3_15.symm) (by omega) h15 hEq
      simp [hc] at hm
    by_cases h16 : A < 42502
    · have hc := congrArg Prod.fst pass_3_c16
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_3 M_3_gt ps_3 3 ps_3_cov 2500 40002 3143480796637305554442424913344474699480588279383553503255982283549958455551695209225968151157377073 [] A B (by omega) (by rw [show 40002 - 1 = 40001 by rfl]; exact fac_3_16.symm) (by omega) h16 hEq
      simp [hc] at hm
    by_cases h17 : A < 45002
    · have hc := congrArg Prod.fst pass_3_c17
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_3 M_3_gt ps_3 3 ps_3_cov 2500 42502 1628417915031913347634187306359655840563853089758330643484234609982474210877912736163687019570764876 [] A B (by omega) (by rw [show 42502 - 1 = 42501 by rfl]; exact fac_3_17.symm) (by omega) h17 hEq
      simp [hc] at hm
    by_cases h18 : A < 47502
    · have hc := congrArg Prod.fst pass_3_c18
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_3 M_3_gt ps_3 3 ps_3_cov 2500 45002 2778174433163057348998821644398927920388925818329330503413547633760187431371633168531206288743645073 [] A B (by omega) (by rw [show 45002 - 1 = 45001 by rfl]; exact fac_3_18.symm) (by omega) h18 hEq
      simp [hc] at hm
    by_cases h19 : A < 50002
    · have hc := congrArg Prod.fst pass_3_c19
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_3 M_3_gt ps_3 3 ps_3_cov 2500 47502 3771277879920505855829976083964779296178185956953977790981681811303803145056814682775046316784258300 [] A B (by omega) (by rw [show 47502 - 1 = 47501 by rfl]; exact fac_3_19.symm) (by omega) h19 hEq
      simp [hc] at hm
    by_cases h20 : A < 52502
    · have hc := congrArg Prod.fst pass_3_c20
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_3 M_3_gt ps_3 3 ps_3_cov 2500 50002 787186644630944769502932711729178644529832124507165771132932399392584009168270941300744987154764035 [] A B (by omega) (by rw [show 50002 - 1 = 50001 by rfl]; exact fac_3_20.symm) (by omega) h20 hEq
      simp [hc] at hm
    have hc := congrArg Prod.fst pass_3_c21
    rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
    have hm := filterLeafPassMulti_mem M_3 M_3_gt ps_3 3 ps_3_cov 2499 52502 1198940073005202814944078400915226569453225744734087395758793115696968206540825872985954971203077226 [] A B (by omega) (by rw [show 52502 - 1 = 52501 by rfl]; exact fac_3_21.symm) (by omega) (by omega) hEq
    simp [hc] at hm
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

private lemma cov_6_00 : allCover leaf_6_00 6 55331 4 55331 0 = true := by
  have hcov : allCoverEven leaf_6_00 6 55331 4 27663 0 = true := by
    have h0 := leaf_6_00_c0
    have h1 : allCoverEven leaf_6_00 6 55331 4 12000 0 = true := by rw [show 12000 = 6000 + 6000 by rfl, allCoverEven_add]; simp [h0, leaf_6_00_c1]
    have h2 : allCoverEven leaf_6_00 6 55331 4 18000 0 = true := by rw [show 18000 = 12000 + 6000 by rfl, allCoverEven_add]; simp [h1, leaf_6_00_c2]
    have h3 : allCoverEven leaf_6_00 6 55331 4 24000 0 = true := by rw [show 24000 = 18000 + 6000 by rfl, allCoverEven_add]; simp [h2, leaf_6_00_c3]
    have h4 : allCoverEven leaf_6_00 6 55331 4 27663 0 = true := by rw [show 27663 = 24000 + 3663 by rfl, allCoverEven_add]; simp [h3, leaf_6_00_c4]
    exact h4
  exact allCover_of_even leaf_6_00 6 55331 4 (by decide) (by simp) leaf_6_00_zero hcov

private lemma cov_6_01 : allCover leaf_6_01 6 55373 4 55373 0 = true := by
  have hcov : allCoverEven leaf_6_01 6 55373 4 27684 0 = true := by
    have h0 := leaf_6_01_c0
    have h1 : allCoverEven leaf_6_01 6 55373 4 12000 0 = true := by rw [show 12000 = 6000 + 6000 by rfl, allCoverEven_add]; simp [h0, leaf_6_01_c1]
    have h2 : allCoverEven leaf_6_01 6 55373 4 18000 0 = true := by rw [show 18000 = 12000 + 6000 by rfl, allCoverEven_add]; simp [h1, leaf_6_01_c2]
    have h3 : allCoverEven leaf_6_01 6 55373 4 24000 0 = true := by rw [show 24000 = 18000 + 6000 by rfl, allCoverEven_add]; simp [h2, leaf_6_01_c3]
    have h4 : allCoverEven leaf_6_01 6 55373 4 27684 0 = true := by rw [show 27684 = 24000 + 3684 by rfl, allCoverEven_add]; simp [h3, leaf_6_01_c4]
    exact h4
  exact allCover_of_even leaf_6_01 6 55373 4 (by decide) (by simp) leaf_6_01_zero hcov

private lemma cov_6_02 : allCover leaf_6_02 6 55339 4 55339 0 = true := by
  have hcov : allCoverEven leaf_6_02 6 55339 4 27667 0 = true := by
    have h0 := leaf_6_02_c0
    have h1 : allCoverEven leaf_6_02 6 55339 4 12000 0 = true := by rw [show 12000 = 6000 + 6000 by rfl, allCoverEven_add]; simp [h0, leaf_6_02_c1]
    have h2 : allCoverEven leaf_6_02 6 55339 4 18000 0 = true := by rw [show 18000 = 12000 + 6000 by rfl, allCoverEven_add]; simp [h1, leaf_6_02_c2]
    have h3 : allCoverEven leaf_6_02 6 55339 4 24000 0 = true := by rw [show 24000 = 18000 + 6000 by rfl, allCoverEven_add]; simp [h2, leaf_6_02_c3]
    have h4 : allCoverEven leaf_6_02 6 55339 4 27667 0 = true := by rw [show 27667 = 24000 + 3667 by rfl, allCoverEven_add]; simp [h3, leaf_6_02_c4]
    exact h4
  exact allCover_of_even leaf_6_02 6 55339 4 (by decide) (by simp) leaf_6_02_zero hcov

private lemma cov_6_03 : allCover leaf_6_03 6 55663 4 55663 0 = true := by
  have hcov : allCoverEven leaf_6_03 6 55663 4 27829 0 = true := by
    have h0 := leaf_6_03_c0
    have h1 : allCoverEven leaf_6_03 6 55663 4 12000 0 = true := by rw [show 12000 = 6000 + 6000 by rfl, allCoverEven_add]; simp [h0, leaf_6_03_c1]
    have h2 : allCoverEven leaf_6_03 6 55663 4 18000 0 = true := by rw [show 18000 = 12000 + 6000 by rfl, allCoverEven_add]; simp [h1, leaf_6_03_c2]
    have h3 : allCoverEven leaf_6_03 6 55663 4 24000 0 = true := by rw [show 24000 = 18000 + 6000 by rfl, allCoverEven_add]; simp [h2, leaf_6_03_c3]
    have h4 : allCoverEven leaf_6_03 6 55663 4 27829 0 = true := by rw [show 27829 = 24000 + 3829 by rfl, allCoverEven_add]; simp [h3, leaf_6_03_c4]
    exact h4
  exact allCover_of_even leaf_6_03 6 55663 4 (by decide) (by simp) leaf_6_03_zero hcov

private lemma cov_6_04 : allCover leaf_6_04 6 55259 4 55259 0 = true := by
  have hcov : allCoverEven leaf_6_04 6 55259 4 27627 0 = true := by
    have h0 := leaf_6_04_c0
    have h1 : allCoverEven leaf_6_04 6 55259 4 12000 0 = true := by rw [show 12000 = 6000 + 6000 by rfl, allCoverEven_add]; simp [h0, leaf_6_04_c1]
    have h2 : allCoverEven leaf_6_04 6 55259 4 18000 0 = true := by rw [show 18000 = 12000 + 6000 by rfl, allCoverEven_add]; simp [h1, leaf_6_04_c2]
    have h3 : allCoverEven leaf_6_04 6 55259 4 24000 0 = true := by rw [show 24000 = 18000 + 6000 by rfl, allCoverEven_add]; simp [h2, leaf_6_04_c3]
    have h4 : allCoverEven leaf_6_04 6 55259 4 27627 0 = true := by rw [show 27627 = 24000 + 3627 by rfl, allCoverEven_add]; simp [h3, leaf_6_04_c4]
    exact h4
  exact allCover_of_even leaf_6_04 6 55259 4 (by decide) (by simp) leaf_6_04_zero hcov

private lemma cov_6_05 : allCover leaf_6_05 6 55487 4 55487 0 = true := by
  have hcov : allCoverEven leaf_6_05 6 55487 4 27741 0 = true := by
    have h0 := leaf_6_05_c0
    have h1 : allCoverEven leaf_6_05 6 55487 4 12000 0 = true := by rw [show 12000 = 6000 + 6000 by rfl, allCoverEven_add]; simp [h0, leaf_6_05_c1]
    have h2 : allCoverEven leaf_6_05 6 55487 4 18000 0 = true := by rw [show 18000 = 12000 + 6000 by rfl, allCoverEven_add]; simp [h1, leaf_6_05_c2]
    have h3 : allCoverEven leaf_6_05 6 55487 4 24000 0 = true := by rw [show 24000 = 18000 + 6000 by rfl, allCoverEven_add]; simp [h2, leaf_6_05_c3]
    have h4 : allCoverEven leaf_6_05 6 55487 4 27741 0 = true := by rw [show 27741 = 24000 + 3741 by rfl, allCoverEven_add]; simp [h3, leaf_6_05_c4]
    exact h4
  exact allCover_of_even leaf_6_05 6 55487 4 (by decide) (by simp) leaf_6_05_zero hcov

private lemma cov_6_06 : allCover leaf_6_06 6 55201 4 55201 0 = true := by
  have hcov : allCoverEven leaf_6_06 6 55201 4 27598 0 = true := by
    have h0 := leaf_6_06_c0
    have h1 : allCoverEven leaf_6_06 6 55201 4 12000 0 = true := by rw [show 12000 = 6000 + 6000 by rfl, allCoverEven_add]; simp [h0, leaf_6_06_c1]
    have h2 : allCoverEven leaf_6_06 6 55201 4 18000 0 = true := by rw [show 18000 = 12000 + 6000 by rfl, allCoverEven_add]; simp [h1, leaf_6_06_c2]
    have h3 : allCoverEven leaf_6_06 6 55201 4 24000 0 = true := by rw [show 24000 = 18000 + 6000 by rfl, allCoverEven_add]; simp [h2, leaf_6_06_c3]
    have h4 : allCoverEven leaf_6_06 6 55201 4 27598 0 = true := by rw [show 27598 = 24000 + 3598 by rfl, allCoverEven_add]; simp [h3, leaf_6_06_c4]
    exact h4
  exact allCover_of_even leaf_6_06 6 55201 4 (by decide) (by simp) leaf_6_06_zero hcov

private lemma cov_6_07 : allCover leaf_6_07 6 55051 4 55051 0 = true := by
  have hcov : allCoverEven leaf_6_07 6 55051 4 27523 0 = true := by
    have h0 := leaf_6_07_c0
    have h1 : allCoverEven leaf_6_07 6 55051 4 12000 0 = true := by rw [show 12000 = 6000 + 6000 by rfl, allCoverEven_add]; simp [h0, leaf_6_07_c1]
    have h2 : allCoverEven leaf_6_07 6 55051 4 18000 0 = true := by rw [show 18000 = 12000 + 6000 by rfl, allCoverEven_add]; simp [h1, leaf_6_07_c2]
    have h3 : allCoverEven leaf_6_07 6 55051 4 24000 0 = true := by rw [show 24000 = 18000 + 6000 by rfl, allCoverEven_add]; simp [h2, leaf_6_07_c3]
    have h4 : allCoverEven leaf_6_07 6 55051 4 27523 0 = true := by rw [show 27523 = 24000 + 3523 by rfl, allCoverEven_add]; simp [h3, leaf_6_07_c4]
    exact h4
  exact allCover_of_even leaf_6_07 6 55051 4 (by decide) (by simp) leaf_6_07_zero hcov

private lemma cov_6_08 : allCover leaf_6_08 6 55229 4 55229 0 = true := by
  have hcov : allCoverEven leaf_6_08 6 55229 4 27612 0 = true := by
    have h0 := leaf_6_08_c0
    have h1 : allCoverEven leaf_6_08 6 55229 4 12000 0 = true := by rw [show 12000 = 6000 + 6000 by rfl, allCoverEven_add]; simp [h0, leaf_6_08_c1]
    have h2 : allCoverEven leaf_6_08 6 55229 4 18000 0 = true := by rw [show 18000 = 12000 + 6000 by rfl, allCoverEven_add]; simp [h1, leaf_6_08_c2]
    have h3 : allCoverEven leaf_6_08 6 55229 4 24000 0 = true := by rw [show 24000 = 18000 + 6000 by rfl, allCoverEven_add]; simp [h2, leaf_6_08_c3]
    have h4 : allCoverEven leaf_6_08 6 55229 4 27612 0 = true := by rw [show 27612 = 24000 + 3612 by rfl, allCoverEven_add]; simp [h3, leaf_6_08_c4]
    exact h4
  exact allCover_of_even leaf_6_08 6 55229 4 (by decide) (by simp) leaf_6_08_zero hcov

private lemma cov_6_09 : allCover leaf_6_09 6 55001 4 55001 0 = true := by
  have hcov : allCoverEven leaf_6_09 6 55001 4 27498 0 = true := by
    have h0 := leaf_6_09_c0
    have h1 : allCoverEven leaf_6_09 6 55001 4 12000 0 = true := by rw [show 12000 = 6000 + 6000 by rfl, allCoverEven_add]; simp [h0, leaf_6_09_c1]
    have h2 : allCoverEven leaf_6_09 6 55001 4 18000 0 = true := by rw [show 18000 = 12000 + 6000 by rfl, allCoverEven_add]; simp [h1, leaf_6_09_c2]
    have h3 : allCoverEven leaf_6_09 6 55001 4 24000 0 = true := by rw [show 24000 = 18000 + 6000 by rfl, allCoverEven_add]; simp [h2, leaf_6_09_c3]
    have h4 : allCoverEven leaf_6_09 6 55001 4 27498 0 = true := by rw [show 27498 = 24000 + 3498 by rfl, allCoverEven_add]; simp [h3, leaf_6_09_c4]
    exact h4
  exact allCover_of_even leaf_6_09 6 55001 4 (by decide) (by simp) leaf_6_09_zero hcov

private lemma M_6_gt : 1 < M_6 := by decide +kernel

private lemma ps_6_dvd : ∀ x ∈ ps_6, 1 < x.1 ∧ x.1 ∣ M_6 := by decide +kernel

private lemma ps_6_cov : ∀ x ∈ ps_6, 1 < x.1 ∧ x.1 ∣ M_6 ∧ allCover x.2.2 6 x.1 x.2.1 x.1 0 = true := by
  intro x hx
  have hd := ps_6_dvd x hx
  simp only [ps_6, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨hd.1, hd.2, cov_6_00⟩
  · exact ⟨hd.1, hd.2, cov_6_01⟩
  · exact ⟨hd.1, hd.2, cov_6_02⟩
  · exact ⟨hd.1, hd.2, cov_6_03⟩
  · exact ⟨hd.1, hd.2, cov_6_04⟩
  · exact ⟨hd.1, hd.2, cov_6_05⟩
  · exact ⟨hd.1, hd.2, cov_6_06⟩
  · exact ⟨hd.1, hd.2, cov_6_07⟩
  · exact ⟨hd.1, hd.2, cov_6_08⟩
  · exact ⟨hd.1, hd.2, cov_6_09⟩

private lemma fac_6_0 : (2 - 1).factorial % M_6 = 1 := by simp [Nat.mod_eq_of_lt M_6_gt]

private lemma fac_6_1 : (2501).factorial % M_6 = 70403391548208819230551410692636473360405135991 := by
  have h := congrArg Prod.snd pass_6_c0
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_6 M_6_gt 2500 2 1 (by omega)
    (by rw [show 2 - 1 = 1 by rfl]; exact fac_6_0.symm)
  rw [show 2 - 1 + 2500 = 2501 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_6_2 : (5001).factorial % M_6 = 162062537737733640787531565541445458075523792628 := by
  have h := congrArg Prod.snd pass_6_c1
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_6 M_6_gt 2500 2502 70403391548208819230551410692636473360405135991 (by omega)
    (by rw [show 2502 - 1 = 2501 by rfl]; exact fac_6_1.symm)
  rw [show 2502 - 1 + 2500 = 5001 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_6_3 : (7501).factorial % M_6 = 222448084989068064417557083996483694844834408413 := by
  have h := congrArg Prod.snd pass_6_c2
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_6 M_6_gt 2500 5002 162062537737733640787531565541445458075523792628 (by omega)
    (by rw [show 5002 - 1 = 5001 by rfl]; exact fac_6_2.symm)
  rw [show 5002 - 1 + 2500 = 7501 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_6_4 : (10001).factorial % M_6 = 216922946199680896049877237482230360443127362228 := by
  have h := congrArg Prod.snd pass_6_c3
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_6 M_6_gt 2500 7502 222448084989068064417557083996483694844834408413 (by omega)
    (by rw [show 7502 - 1 = 7501 by rfl]; exact fac_6_3.symm)
  rw [show 7502 - 1 + 2500 = 10001 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_6_5 : (12501).factorial % M_6 = 186707111869878716900275926856748725915967550112 := by
  have h := congrArg Prod.snd pass_6_c4
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_6 M_6_gt 2500 10002 216922946199680896049877237482230360443127362228 (by omega)
    (by rw [show 10002 - 1 = 10001 by rfl]; exact fac_6_4.symm)
  rw [show 10002 - 1 + 2500 = 12501 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_6_6 : (15001).factorial % M_6 = 20936763749447641815506689164580962400989903033 := by
  have h := congrArg Prod.snd pass_6_c5
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_6 M_6_gt 2500 12502 186707111869878716900275926856748725915967550112 (by omega)
    (by rw [show 12502 - 1 = 12501 by rfl]; exact fac_6_5.symm)
  rw [show 12502 - 1 + 2500 = 15001 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_6_7 : (17501).factorial % M_6 = 43147490876502349430360116341897666234622430245 := by
  have h := congrArg Prod.snd pass_6_c6
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_6 M_6_gt 2500 15002 20936763749447641815506689164580962400989903033 (by omega)
    (by rw [show 15002 - 1 = 15001 by rfl]; exact fac_6_6.symm)
  rw [show 15002 - 1 + 2500 = 17501 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_6_8 : (20001).factorial % M_6 = 84750827780654609462622234167640383805125098789 := by
  have h := congrArg Prod.snd pass_6_c7
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_6 M_6_gt 2500 17502 43147490876502349430360116341897666234622430245 (by omega)
    (by rw [show 17502 - 1 = 17501 by rfl]; exact fac_6_7.symm)
  rw [show 17502 - 1 + 2500 = 20001 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_6_9 : (22501).factorial % M_6 = 126912128228771783186287426585579012413559395527 := by
  have h := congrArg Prod.snd pass_6_c8
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_6 M_6_gt 2500 20002 84750827780654609462622234167640383805125098789 (by omega)
    (by rw [show 20002 - 1 = 20001 by rfl]; exact fac_6_8.symm)
  rw [show 20002 - 1 + 2500 = 22501 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_6_10 : (25001).factorial % M_6 = 225070189060445094807828380177212056416155299034 := by
  have h := congrArg Prod.snd pass_6_c9
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_6 M_6_gt 2500 22502 126912128228771783186287426585579012413559395527 (by omega)
    (by rw [show 22502 - 1 = 22501 by rfl]; exact fac_6_9.symm)
  rw [show 22502 - 1 + 2500 = 25001 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_6_11 : (27501).factorial % M_6 = 258716445779710995912931368054374716053301900366 := by
  have h := congrArg Prod.snd pass_6_c10
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_6 M_6_gt 2500 25002 225070189060445094807828380177212056416155299034 (by omega)
    (by rw [show 25002 - 1 = 25001 by rfl]; exact fac_6_10.symm)
  rw [show 25002 - 1 + 2500 = 27501 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_6_12 : (30001).factorial % M_6 = 119753074650511783553133497971925517073547949982 := by
  have h := congrArg Prod.snd pass_6_c11
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_6 M_6_gt 2500 27502 258716445779710995912931368054374716053301900366 (by omega)
    (by rw [show 27502 - 1 = 27501 by rfl]; exact fac_6_11.symm)
  rw [show 27502 - 1 + 2500 = 30001 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_6_13 : (32501).factorial % M_6 = 131259696657960958861036496289976388136224566498 := by
  have h := congrArg Prod.snd pass_6_c12
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_6 M_6_gt 2500 30002 119753074650511783553133497971925517073547949982 (by omega)
    (by rw [show 30002 - 1 = 30001 by rfl]; exact fac_6_12.symm)
  rw [show 30002 - 1 + 2500 = 32501 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_6_14 : (35001).factorial % M_6 = 246371165591507028509910527627573233488817765800 := by
  have h := congrArg Prod.snd pass_6_c13
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_6 M_6_gt 2500 32502 131259696657960958861036496289976388136224566498 (by omega)
    (by rw [show 32502 - 1 = 32501 by rfl]; exact fac_6_13.symm)
  rw [show 32502 - 1 + 2500 = 35001 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_6_15 : (37501).factorial % M_6 = 132427036741748733439571366936566862107231829085 := by
  have h := congrArg Prod.snd pass_6_c14
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_6 M_6_gt 2500 35002 246371165591507028509910527627573233488817765800 (by omega)
    (by rw [show 35002 - 1 = 35001 by rfl]; exact fac_6_14.symm)
  rw [show 35002 - 1 + 2500 = 37501 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_6_16 : (40001).factorial % M_6 = 127085757895043755816363318509133206238312780425 := by
  have h := congrArg Prod.snd pass_6_c15
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_6 M_6_gt 2500 37502 132427036741748733439571366936566862107231829085 (by omega)
    (by rw [show 37502 - 1 = 37501 by rfl]; exact fac_6_15.symm)
  rw [show 37502 - 1 + 2500 = 40001 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_6_17 : (42501).factorial % M_6 = 6367895307720410947757584904666149720379948246 := by
  have h := congrArg Prod.snd pass_6_c16
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_6 M_6_gt 2500 40002 127085757895043755816363318509133206238312780425 (by omega)
    (by rw [show 40002 - 1 = 40001 by rfl]; exact fac_6_16.symm)
  rw [show 40002 - 1 + 2500 = 42501 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_6_18 : (45001).factorial % M_6 = 87048236163276033734452046080043662732523459909 := by
  have h := congrArg Prod.snd pass_6_c17
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_6 M_6_gt 2500 42502 6367895307720410947757584904666149720379948246 (by omega)
    (by rw [show 42502 - 1 = 42501 by rfl]; exact fac_6_17.symm)
  rw [show 42502 - 1 + 2500 = 45001 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_6_19 : (47501).factorial % M_6 = 78263777438843403723240792323434020999603156880 := by
  have h := congrArg Prod.snd pass_6_c18
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_6 M_6_gt 2500 45002 87048236163276033734452046080043662732523459909 (by omega)
    (by rw [show 45002 - 1 = 45001 by rfl]; exact fac_6_18.symm)
  rw [show 45002 - 1 + 2500 = 47501 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_6_20 : (50001).factorial % M_6 = 42847032548314853761837481971718815593776089272 := by
  have h := congrArg Prod.snd pass_6_c19
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_6 M_6_gt 2500 47502 78263777438843403723240792323434020999603156880 (by omega)
    (by rw [show 47502 - 1 = 47501 by rfl]; exact fac_6_19.symm)
  rw [show 47502 - 1 + 2500 = 50001 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_6_21 : (52501).factorial % M_6 = 201193189705232503445474930775520420600424656489 := by
  have h := congrArg Prod.snd pass_6_c20
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_6 M_6_gt 2500 50002 42847032548314853761837481971718815593776089272 (by omega)
    (by rw [show 50002 - 1 = 50001 by rfl]; exact fac_6_20.symm)
  rw [show 50002 - 1 + 2500 = 52501 by rfl] at hf
  exact hf.symm.trans h

private lemma solve_k6 {A B : ℕ} (hA2 : 2 ≤ A) (hA_le : A ≤ 55000) (hAB : A ≤ B)
    (hEq : A.factorial = ∏ i ∈ Finset.range 6, (B + 1 + i)) : False := by
  have hmem : A ∈ ([6, 7] : List ℕ) := by
    by_cases h0 : A < 2502
    · have hc := congrArg Prod.fst pass_6_c0
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_6 M_6_gt ps_6 6 ps_6_cov 2500 2 1 [] A B (by omega) (by rw [show 2 - 1 = 1 by rfl]; exact fac_6_0.symm) (by omega) h0 hEq
      simpa [hc] using hm
    by_cases h1 : A < 5002
    · have hc := congrArg Prod.fst pass_6_c1
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_6 M_6_gt ps_6 6 ps_6_cov 2500 2502 70403391548208819230551410692636473360405135991 [] A B (by omega) (by rw [show 2502 - 1 = 2501 by rfl]; exact fac_6_1.symm) (by omega) h1 hEq
      simp [hc] at hm
    by_cases h2 : A < 7502
    · have hc := congrArg Prod.fst pass_6_c2
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_6 M_6_gt ps_6 6 ps_6_cov 2500 5002 162062537737733640787531565541445458075523792628 [] A B (by omega) (by rw [show 5002 - 1 = 5001 by rfl]; exact fac_6_2.symm) (by omega) h2 hEq
      simp [hc] at hm
    by_cases h3 : A < 10002
    · have hc := congrArg Prod.fst pass_6_c3
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_6 M_6_gt ps_6 6 ps_6_cov 2500 7502 222448084989068064417557083996483694844834408413 [] A B (by omega) (by rw [show 7502 - 1 = 7501 by rfl]; exact fac_6_3.symm) (by omega) h3 hEq
      simp [hc] at hm
    by_cases h4 : A < 12502
    · have hc := congrArg Prod.fst pass_6_c4
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_6 M_6_gt ps_6 6 ps_6_cov 2500 10002 216922946199680896049877237482230360443127362228 [] A B (by omega) (by rw [show 10002 - 1 = 10001 by rfl]; exact fac_6_4.symm) (by omega) h4 hEq
      simp [hc] at hm
    by_cases h5 : A < 15002
    · have hc := congrArg Prod.fst pass_6_c5
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_6 M_6_gt ps_6 6 ps_6_cov 2500 12502 186707111869878716900275926856748725915967550112 [] A B (by omega) (by rw [show 12502 - 1 = 12501 by rfl]; exact fac_6_5.symm) (by omega) h5 hEq
      simp [hc] at hm
    by_cases h6 : A < 17502
    · have hc := congrArg Prod.fst pass_6_c6
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_6 M_6_gt ps_6 6 ps_6_cov 2500 15002 20936763749447641815506689164580962400989903033 [] A B (by omega) (by rw [show 15002 - 1 = 15001 by rfl]; exact fac_6_6.symm) (by omega) h6 hEq
      simp [hc] at hm
    by_cases h7 : A < 20002
    · have hc := congrArg Prod.fst pass_6_c7
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_6 M_6_gt ps_6 6 ps_6_cov 2500 17502 43147490876502349430360116341897666234622430245 [] A B (by omega) (by rw [show 17502 - 1 = 17501 by rfl]; exact fac_6_7.symm) (by omega) h7 hEq
      simp [hc] at hm
    by_cases h8 : A < 22502
    · have hc := congrArg Prod.fst pass_6_c8
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_6 M_6_gt ps_6 6 ps_6_cov 2500 20002 84750827780654609462622234167640383805125098789 [] A B (by omega) (by rw [show 20002 - 1 = 20001 by rfl]; exact fac_6_8.symm) (by omega) h8 hEq
      simp [hc] at hm
    by_cases h9 : A < 25002
    · have hc := congrArg Prod.fst pass_6_c9
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_6 M_6_gt ps_6 6 ps_6_cov 2500 22502 126912128228771783186287426585579012413559395527 [] A B (by omega) (by rw [show 22502 - 1 = 22501 by rfl]; exact fac_6_9.symm) (by omega) h9 hEq
      simp [hc] at hm
    by_cases h10 : A < 27502
    · have hc := congrArg Prod.fst pass_6_c10
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_6 M_6_gt ps_6 6 ps_6_cov 2500 25002 225070189060445094807828380177212056416155299034 [] A B (by omega) (by rw [show 25002 - 1 = 25001 by rfl]; exact fac_6_10.symm) (by omega) h10 hEq
      simp [hc] at hm
    by_cases h11 : A < 30002
    · have hc := congrArg Prod.fst pass_6_c11
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_6 M_6_gt ps_6 6 ps_6_cov 2500 27502 258716445779710995912931368054374716053301900366 [] A B (by omega) (by rw [show 27502 - 1 = 27501 by rfl]; exact fac_6_11.symm) (by omega) h11 hEq
      simp [hc] at hm
    by_cases h12 : A < 32502
    · have hc := congrArg Prod.fst pass_6_c12
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_6 M_6_gt ps_6 6 ps_6_cov 2500 30002 119753074650511783553133497971925517073547949982 [] A B (by omega) (by rw [show 30002 - 1 = 30001 by rfl]; exact fac_6_12.symm) (by omega) h12 hEq
      simp [hc] at hm
    by_cases h13 : A < 35002
    · have hc := congrArg Prod.fst pass_6_c13
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_6 M_6_gt ps_6 6 ps_6_cov 2500 32502 131259696657960958861036496289976388136224566498 [] A B (by omega) (by rw [show 32502 - 1 = 32501 by rfl]; exact fac_6_13.symm) (by omega) h13 hEq
      simp [hc] at hm
    by_cases h14 : A < 37502
    · have hc := congrArg Prod.fst pass_6_c14
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_6 M_6_gt ps_6 6 ps_6_cov 2500 35002 246371165591507028509910527627573233488817765800 [] A B (by omega) (by rw [show 35002 - 1 = 35001 by rfl]; exact fac_6_14.symm) (by omega) h14 hEq
      simp [hc] at hm
    by_cases h15 : A < 40002
    · have hc := congrArg Prod.fst pass_6_c15
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_6 M_6_gt ps_6 6 ps_6_cov 2500 37502 132427036741748733439571366936566862107231829085 [] A B (by omega) (by rw [show 37502 - 1 = 37501 by rfl]; exact fac_6_15.symm) (by omega) h15 hEq
      simp [hc] at hm
    by_cases h16 : A < 42502
    · have hc := congrArg Prod.fst pass_6_c16
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_6 M_6_gt ps_6 6 ps_6_cov 2500 40002 127085757895043755816363318509133206238312780425 [] A B (by omega) (by rw [show 40002 - 1 = 40001 by rfl]; exact fac_6_16.symm) (by omega) h16 hEq
      simp [hc] at hm
    by_cases h17 : A < 45002
    · have hc := congrArg Prod.fst pass_6_c17
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_6 M_6_gt ps_6 6 ps_6_cov 2500 42502 6367895307720410947757584904666149720379948246 [] A B (by omega) (by rw [show 42502 - 1 = 42501 by rfl]; exact fac_6_17.symm) (by omega) h17 hEq
      simp [hc] at hm
    by_cases h18 : A < 47502
    · have hc := congrArg Prod.fst pass_6_c18
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_6 M_6_gt ps_6 6 ps_6_cov 2500 45002 87048236163276033734452046080043662732523459909 [] A B (by omega) (by rw [show 45002 - 1 = 45001 by rfl]; exact fac_6_18.symm) (by omega) h18 hEq
      simp [hc] at hm
    by_cases h19 : A < 50002
    · have hc := congrArg Prod.fst pass_6_c19
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_6 M_6_gt ps_6 6 ps_6_cov 2500 47502 78263777438843403723240792323434020999603156880 [] A B (by omega) (by rw [show 47502 - 1 = 47501 by rfl]; exact fac_6_19.symm) (by omega) h19 hEq
      simp [hc] at hm
    by_cases h20 : A < 52502
    · have hc := congrArg Prod.fst pass_6_c20
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_6 M_6_gt ps_6 6 ps_6_cov 2500 50002 42847032548314853761837481971718815593776089272 [] A B (by omega) (by rw [show 50002 - 1 = 50001 by rfl]; exact fac_6_20.symm) (by omega) h20 hEq
      simp [hc] at hm
    have hc := congrArg Prod.fst pass_6_c21
    rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
    have hm := filterLeafPassMulti_mem M_6 M_6_gt ps_6 6 ps_6_cov 2499 52502 201193189705232503445474930775520420600424656489 [] A B (by omega) (by rw [show 52502 - 1 = 52501 by rfl]; exact fac_6_21.symm) (by omega) (by omega) hEq
    simp [hc] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  have hlt : A.factorial < ∏ i ∈ Finset.range 6, (A + 1 + i) := by rcases hmem with rfl | rfl <;> decide
  have hge : ∏ i ∈ Finset.range 6, (A + 1 + i) ≤ A.factorial := by
    rw [hEq]
    exact Finset.prod_le_prod' fun i _ => by omega
  omega

private lemma cov_9_00 : allCover leaf_9_00 9 55109 4 55109 0 = true := by
  have hcov : allCoverOdd leaf_9_00 9 55109 4 27551 0 = true := by
    have h0 := leaf_9_00_c0
    have h1 : allCoverOdd leaf_9_00 9 55109 4 8000 0 = true := by rw [show 8000 = 4000 + 4000 by rfl, allCoverOdd_add]; simp [h0, leaf_9_00_c1]
    have h2 : allCoverOdd leaf_9_00 9 55109 4 12000 0 = true := by rw [show 12000 = 8000 + 4000 by rfl, allCoverOdd_add]; simp [h1, leaf_9_00_c2]
    have h3 : allCoverOdd leaf_9_00 9 55109 4 16000 0 = true := by rw [show 16000 = 12000 + 4000 by rfl, allCoverOdd_add]; simp [h2, leaf_9_00_c3]
    have h4 : allCoverOdd leaf_9_00 9 55109 4 20000 0 = true := by rw [show 20000 = 16000 + 4000 by rfl, allCoverOdd_add]; simp [h3, leaf_9_00_c4]
    have h5 : allCoverOdd leaf_9_00 9 55109 4 24000 0 = true := by rw [show 24000 = 20000 + 4000 by rfl, allCoverOdd_add]; simp [h4, leaf_9_00_c5]
    have h6 : allCoverOdd leaf_9_00 9 55109 4 27551 0 = true := by rw [show 27551 = 24000 + 3551 by rfl, allCoverOdd_add]; simp [h5, leaf_9_00_c6]
    exact h6
  exact allCover_of_odd leaf_9_00 9 55109 4 (by decide) (by simp) leaf_9_00_zero hcov

private lemma cov_9_01 : allCover leaf_9_01 9 55579 4 55579 0 = true := by
  have hcov : allCoverOdd leaf_9_01 9 55579 4 27786 0 = true := by
    have h0 := leaf_9_01_c0
    have h1 : allCoverOdd leaf_9_01 9 55579 4 8000 0 = true := by rw [show 8000 = 4000 + 4000 by rfl, allCoverOdd_add]; simp [h0, leaf_9_01_c1]
    have h2 : allCoverOdd leaf_9_01 9 55579 4 12000 0 = true := by rw [show 12000 = 8000 + 4000 by rfl, allCoverOdd_add]; simp [h1, leaf_9_01_c2]
    have h3 : allCoverOdd leaf_9_01 9 55579 4 16000 0 = true := by rw [show 16000 = 12000 + 4000 by rfl, allCoverOdd_add]; simp [h2, leaf_9_01_c3]
    have h4 : allCoverOdd leaf_9_01 9 55579 4 20000 0 = true := by rw [show 20000 = 16000 + 4000 by rfl, allCoverOdd_add]; simp [h3, leaf_9_01_c4]
    have h5 : allCoverOdd leaf_9_01 9 55579 4 24000 0 = true := by rw [show 24000 = 20000 + 4000 by rfl, allCoverOdd_add]; simp [h4, leaf_9_01_c5]
    have h6 : allCoverOdd leaf_9_01 9 55579 4 27786 0 = true := by rw [show 27786 = 24000 + 3786 by rfl, allCoverOdd_add]; simp [h5, leaf_9_01_c6]
    exact h6
  exact allCover_of_odd leaf_9_01 9 55579 4 (by decide) (by simp) leaf_9_01_zero hcov

private lemma cov_9_02 : allCover leaf_9_02 9 55603 4 55603 0 = true := by
  have hcov : allCoverOdd leaf_9_02 9 55603 4 27798 0 = true := by
    have h0 := leaf_9_02_c0
    have h1 : allCoverOdd leaf_9_02 9 55603 4 8000 0 = true := by rw [show 8000 = 4000 + 4000 by rfl, allCoverOdd_add]; simp [h0, leaf_9_02_c1]
    have h2 : allCoverOdd leaf_9_02 9 55603 4 12000 0 = true := by rw [show 12000 = 8000 + 4000 by rfl, allCoverOdd_add]; simp [h1, leaf_9_02_c2]
    have h3 : allCoverOdd leaf_9_02 9 55603 4 16000 0 = true := by rw [show 16000 = 12000 + 4000 by rfl, allCoverOdd_add]; simp [h2, leaf_9_02_c3]
    have h4 : allCoverOdd leaf_9_02 9 55603 4 20000 0 = true := by rw [show 20000 = 16000 + 4000 by rfl, allCoverOdd_add]; simp [h3, leaf_9_02_c4]
    have h5 : allCoverOdd leaf_9_02 9 55603 4 24000 0 = true := by rw [show 24000 = 20000 + 4000 by rfl, allCoverOdd_add]; simp [h4, leaf_9_02_c5]
    have h6 : allCoverOdd leaf_9_02 9 55603 4 27798 0 = true := by rw [show 27798 = 24000 + 3798 by rfl, allCoverOdd_add]; simp [h5, leaf_9_02_c6]
    exact h6
  exact allCover_of_odd leaf_9_02 9 55603 4 (by decide) (by simp) leaf_9_02_zero hcov

private lemma cov_9_03 : allCover leaf_9_03 9 55213 4 55213 0 = true := by
  have hcov : allCoverOdd leaf_9_03 9 55213 4 27603 0 = true := by
    have h0 := leaf_9_03_c0
    have h1 : allCoverOdd leaf_9_03 9 55213 4 8000 0 = true := by rw [show 8000 = 4000 + 4000 by rfl, allCoverOdd_add]; simp [h0, leaf_9_03_c1]
    have h2 : allCoverOdd leaf_9_03 9 55213 4 12000 0 = true := by rw [show 12000 = 8000 + 4000 by rfl, allCoverOdd_add]; simp [h1, leaf_9_03_c2]
    have h3 : allCoverOdd leaf_9_03 9 55213 4 16000 0 = true := by rw [show 16000 = 12000 + 4000 by rfl, allCoverOdd_add]; simp [h2, leaf_9_03_c3]
    have h4 : allCoverOdd leaf_9_03 9 55213 4 20000 0 = true := by rw [show 20000 = 16000 + 4000 by rfl, allCoverOdd_add]; simp [h3, leaf_9_03_c4]
    have h5 : allCoverOdd leaf_9_03 9 55213 4 24000 0 = true := by rw [show 24000 = 20000 + 4000 by rfl, allCoverOdd_add]; simp [h4, leaf_9_03_c5]
    have h6 : allCoverOdd leaf_9_03 9 55213 4 27603 0 = true := by rw [show 27603 = 24000 + 3603 by rfl, allCoverOdd_add]; simp [h5, leaf_9_03_c6]
    exact h6
  exact allCover_of_odd leaf_9_03 9 55213 4 (by decide) (by simp) leaf_9_03_zero hcov

private lemma cov_9_04 : allCover leaf_9_04 9 55207 4 55207 0 = true := by
  have hcov : allCoverOdd leaf_9_04 9 55207 4 27600 0 = true := by
    have h0 := leaf_9_04_c0
    have h1 : allCoverOdd leaf_9_04 9 55207 4 8000 0 = true := by rw [show 8000 = 4000 + 4000 by rfl, allCoverOdd_add]; simp [h0, leaf_9_04_c1]
    have h2 : allCoverOdd leaf_9_04 9 55207 4 12000 0 = true := by rw [show 12000 = 8000 + 4000 by rfl, allCoverOdd_add]; simp [h1, leaf_9_04_c2]
    have h3 : allCoverOdd leaf_9_04 9 55207 4 16000 0 = true := by rw [show 16000 = 12000 + 4000 by rfl, allCoverOdd_add]; simp [h2, leaf_9_04_c3]
    have h4 : allCoverOdd leaf_9_04 9 55207 4 20000 0 = true := by rw [show 20000 = 16000 + 4000 by rfl, allCoverOdd_add]; simp [h3, leaf_9_04_c4]
    have h5 : allCoverOdd leaf_9_04 9 55207 4 24000 0 = true := by rw [show 24000 = 20000 + 4000 by rfl, allCoverOdd_add]; simp [h4, leaf_9_04_c5]
    have h6 : allCoverOdd leaf_9_04 9 55207 4 27600 0 = true := by rw [show 27600 = 24000 + 3600 by rfl, allCoverOdd_add]; simp [h5, leaf_9_04_c6]
    exact h6
  exact allCover_of_odd leaf_9_04 9 55207 4 (by decide) (by simp) leaf_9_04_zero hcov

private lemma cov_9_05 : allCover leaf_9_05 9 55663 4 55663 0 = true := by
  have hcov : allCoverOdd leaf_9_05 9 55663 4 27828 0 = true := by
    have h0 := leaf_9_05_c0
    have h1 : allCoverOdd leaf_9_05 9 55663 4 8000 0 = true := by rw [show 8000 = 4000 + 4000 by rfl, allCoverOdd_add]; simp [h0, leaf_9_05_c1]
    have h2 : allCoverOdd leaf_9_05 9 55663 4 12000 0 = true := by rw [show 12000 = 8000 + 4000 by rfl, allCoverOdd_add]; simp [h1, leaf_9_05_c2]
    have h3 : allCoverOdd leaf_9_05 9 55663 4 16000 0 = true := by rw [show 16000 = 12000 + 4000 by rfl, allCoverOdd_add]; simp [h2, leaf_9_05_c3]
    have h4 : allCoverOdd leaf_9_05 9 55663 4 20000 0 = true := by rw [show 20000 = 16000 + 4000 by rfl, allCoverOdd_add]; simp [h3, leaf_9_05_c4]
    have h5 : allCoverOdd leaf_9_05 9 55663 4 24000 0 = true := by rw [show 24000 = 20000 + 4000 by rfl, allCoverOdd_add]; simp [h4, leaf_9_05_c5]
    have h6 : allCoverOdd leaf_9_05 9 55663 4 27828 0 = true := by rw [show 27828 = 24000 + 3828 by rfl, allCoverOdd_add]; simp [h5, leaf_9_05_c6]
    exact h6
  exact allCover_of_odd leaf_9_05 9 55663 4 (by decide) (by simp) leaf_9_05_zero hcov

private lemma cov_9_06 : allCover leaf_9_06 9 55117 4 55117 0 = true := by
  have hcov : allCoverOdd leaf_9_06 9 55117 4 27555 0 = true := by
    have h0 := leaf_9_06_c0
    have h1 : allCoverOdd leaf_9_06 9 55117 4 8000 0 = true := by rw [show 8000 = 4000 + 4000 by rfl, allCoverOdd_add]; simp [h0, leaf_9_06_c1]
    have h2 : allCoverOdd leaf_9_06 9 55117 4 12000 0 = true := by rw [show 12000 = 8000 + 4000 by rfl, allCoverOdd_add]; simp [h1, leaf_9_06_c2]
    have h3 : allCoverOdd leaf_9_06 9 55117 4 16000 0 = true := by rw [show 16000 = 12000 + 4000 by rfl, allCoverOdd_add]; simp [h2, leaf_9_06_c3]
    have h4 : allCoverOdd leaf_9_06 9 55117 4 20000 0 = true := by rw [show 20000 = 16000 + 4000 by rfl, allCoverOdd_add]; simp [h3, leaf_9_06_c4]
    have h5 : allCoverOdd leaf_9_06 9 55117 4 24000 0 = true := by rw [show 24000 = 20000 + 4000 by rfl, allCoverOdd_add]; simp [h4, leaf_9_06_c5]
    have h6 : allCoverOdd leaf_9_06 9 55117 4 27555 0 = true := by rw [show 27555 = 24000 + 3555 by rfl, allCoverOdd_add]; simp [h5, leaf_9_06_c6]
    exact h6
  exact allCover_of_odd leaf_9_06 9 55117 4 (by decide) (by simp) leaf_9_06_zero hcov

private lemma cov_9_07 : allCover leaf_9_07 9 55343 4 55343 0 = true := by
  have hcov : allCoverOdd leaf_9_07 9 55343 4 27668 0 = true := by
    have h0 := leaf_9_07_c0
    have h1 : allCoverOdd leaf_9_07 9 55343 4 8000 0 = true := by rw [show 8000 = 4000 + 4000 by rfl, allCoverOdd_add]; simp [h0, leaf_9_07_c1]
    have h2 : allCoverOdd leaf_9_07 9 55343 4 12000 0 = true := by rw [show 12000 = 8000 + 4000 by rfl, allCoverOdd_add]; simp [h1, leaf_9_07_c2]
    have h3 : allCoverOdd leaf_9_07 9 55343 4 16000 0 = true := by rw [show 16000 = 12000 + 4000 by rfl, allCoverOdd_add]; simp [h2, leaf_9_07_c3]
    have h4 : allCoverOdd leaf_9_07 9 55343 4 20000 0 = true := by rw [show 20000 = 16000 + 4000 by rfl, allCoverOdd_add]; simp [h3, leaf_9_07_c4]
    have h5 : allCoverOdd leaf_9_07 9 55343 4 24000 0 = true := by rw [show 24000 = 20000 + 4000 by rfl, allCoverOdd_add]; simp [h4, leaf_9_07_c5]
    have h6 : allCoverOdd leaf_9_07 9 55343 4 27668 0 = true := by rw [show 27668 = 24000 + 3668 by rfl, allCoverOdd_add]; simp [h5, leaf_9_07_c6]
    exact h6
  exact allCover_of_odd leaf_9_07 9 55343 4 (by decide) (by simp) leaf_9_07_zero hcov

private lemma cov_9_08 : allCover leaf_9_08 9 55229 4 55229 0 = true := by
  have hcov : allCoverOdd leaf_9_08 9 55229 4 27611 0 = true := by
    have h0 := leaf_9_08_c0
    have h1 : allCoverOdd leaf_9_08 9 55229 4 8000 0 = true := by rw [show 8000 = 4000 + 4000 by rfl, allCoverOdd_add]; simp [h0, leaf_9_08_c1]
    have h2 : allCoverOdd leaf_9_08 9 55229 4 12000 0 = true := by rw [show 12000 = 8000 + 4000 by rfl, allCoverOdd_add]; simp [h1, leaf_9_08_c2]
    have h3 : allCoverOdd leaf_9_08 9 55229 4 16000 0 = true := by rw [show 16000 = 12000 + 4000 by rfl, allCoverOdd_add]; simp [h2, leaf_9_08_c3]
    have h4 : allCoverOdd leaf_9_08 9 55229 4 20000 0 = true := by rw [show 20000 = 16000 + 4000 by rfl, allCoverOdd_add]; simp [h3, leaf_9_08_c4]
    have h5 : allCoverOdd leaf_9_08 9 55229 4 24000 0 = true := by rw [show 24000 = 20000 + 4000 by rfl, allCoverOdd_add]; simp [h4, leaf_9_08_c5]
    have h6 : allCoverOdd leaf_9_08 9 55229 4 27611 0 = true := by rw [show 27611 = 24000 + 3611 by rfl, allCoverOdd_add]; simp [h5, leaf_9_08_c6]
    exact h6
  exact allCover_of_odd leaf_9_08 9 55229 4 (by decide) (by simp) leaf_9_08_zero hcov

private lemma cov_9_09 : allCover leaf_9_09 9 55529 4 55529 0 = true := by
  have hcov : allCoverOdd leaf_9_09 9 55529 4 27761 0 = true := by
    have h0 := leaf_9_09_c0
    have h1 : allCoverOdd leaf_9_09 9 55529 4 8000 0 = true := by rw [show 8000 = 4000 + 4000 by rfl, allCoverOdd_add]; simp [h0, leaf_9_09_c1]
    have h2 : allCoverOdd leaf_9_09 9 55529 4 12000 0 = true := by rw [show 12000 = 8000 + 4000 by rfl, allCoverOdd_add]; simp [h1, leaf_9_09_c2]
    have h3 : allCoverOdd leaf_9_09 9 55529 4 16000 0 = true := by rw [show 16000 = 12000 + 4000 by rfl, allCoverOdd_add]; simp [h2, leaf_9_09_c3]
    have h4 : allCoverOdd leaf_9_09 9 55529 4 20000 0 = true := by rw [show 20000 = 16000 + 4000 by rfl, allCoverOdd_add]; simp [h3, leaf_9_09_c4]
    have h5 : allCoverOdd leaf_9_09 9 55529 4 24000 0 = true := by rw [show 24000 = 20000 + 4000 by rfl, allCoverOdd_add]; simp [h4, leaf_9_09_c5]
    have h6 : allCoverOdd leaf_9_09 9 55529 4 27761 0 = true := by rw [show 27761 = 24000 + 3761 by rfl, allCoverOdd_add]; simp [h5, leaf_9_09_c6]
    exact h6
  exact allCover_of_odd leaf_9_09 9 55529 4 (by decide) (by simp) leaf_9_09_zero hcov

private lemma cov_9_10 : allCover leaf_9_10 9 55339 4 55339 0 = true := by
  have hcov : allCoverOdd leaf_9_10 9 55339 4 27666 0 = true := by
    have h0 := leaf_9_10_c0
    have h1 : allCoverOdd leaf_9_10 9 55339 4 8000 0 = true := by rw [show 8000 = 4000 + 4000 by rfl, allCoverOdd_add]; simp [h0, leaf_9_10_c1]
    have h2 : allCoverOdd leaf_9_10 9 55339 4 12000 0 = true := by rw [show 12000 = 8000 + 4000 by rfl, allCoverOdd_add]; simp [h1, leaf_9_10_c2]
    have h3 : allCoverOdd leaf_9_10 9 55339 4 16000 0 = true := by rw [show 16000 = 12000 + 4000 by rfl, allCoverOdd_add]; simp [h2, leaf_9_10_c3]
    have h4 : allCoverOdd leaf_9_10 9 55339 4 20000 0 = true := by rw [show 20000 = 16000 + 4000 by rfl, allCoverOdd_add]; simp [h3, leaf_9_10_c4]
    have h5 : allCoverOdd leaf_9_10 9 55339 4 24000 0 = true := by rw [show 24000 = 20000 + 4000 by rfl, allCoverOdd_add]; simp [h4, leaf_9_10_c5]
    have h6 : allCoverOdd leaf_9_10 9 55339 4 27666 0 = true := by rw [show 27666 = 24000 + 3666 by rfl, allCoverOdd_add]; simp [h5, leaf_9_10_c6]
    exact h6
  exact allCover_of_odd leaf_9_10 9 55339 4 (by decide) (by simp) leaf_9_10_zero hcov

private lemma cov_9_11 : allCover leaf_9_11 9 55333 4 55333 0 = true := by
  have hcov : allCoverOdd leaf_9_11 9 55333 4 27663 0 = true := by
    have h0 := leaf_9_11_c0
    have h1 : allCoverOdd leaf_9_11 9 55333 4 8000 0 = true := by rw [show 8000 = 4000 + 4000 by rfl, allCoverOdd_add]; simp [h0, leaf_9_11_c1]
    have h2 : allCoverOdd leaf_9_11 9 55333 4 12000 0 = true := by rw [show 12000 = 8000 + 4000 by rfl, allCoverOdd_add]; simp [h1, leaf_9_11_c2]
    have h3 : allCoverOdd leaf_9_11 9 55333 4 16000 0 = true := by rw [show 16000 = 12000 + 4000 by rfl, allCoverOdd_add]; simp [h2, leaf_9_11_c3]
    have h4 : allCoverOdd leaf_9_11 9 55333 4 20000 0 = true := by rw [show 20000 = 16000 + 4000 by rfl, allCoverOdd_add]; simp [h3, leaf_9_11_c4]
    have h5 : allCoverOdd leaf_9_11 9 55333 4 24000 0 = true := by rw [show 24000 = 20000 + 4000 by rfl, allCoverOdd_add]; simp [h4, leaf_9_11_c5]
    have h6 : allCoverOdd leaf_9_11 9 55333 4 27663 0 = true := by rw [show 27663 = 24000 + 3663 by rfl, allCoverOdd_add]; simp [h5, leaf_9_11_c6]
    exact h6
  exact allCover_of_odd leaf_9_11 9 55333 4 (by decide) (by simp) leaf_9_11_zero hcov

private lemma cov_9_12 : allCover leaf_9_12 9 55373 4 55373 0 = true := by
  have hcov : allCoverOdd leaf_9_12 9 55373 4 27683 0 = true := by
    have h0 := leaf_9_12_c0
    have h1 : allCoverOdd leaf_9_12 9 55373 4 8000 0 = true := by rw [show 8000 = 4000 + 4000 by rfl, allCoverOdd_add]; simp [h0, leaf_9_12_c1]
    have h2 : allCoverOdd leaf_9_12 9 55373 4 12000 0 = true := by rw [show 12000 = 8000 + 4000 by rfl, allCoverOdd_add]; simp [h1, leaf_9_12_c2]
    have h3 : allCoverOdd leaf_9_12 9 55373 4 16000 0 = true := by rw [show 16000 = 12000 + 4000 by rfl, allCoverOdd_add]; simp [h2, leaf_9_12_c3]
    have h4 : allCoverOdd leaf_9_12 9 55373 4 20000 0 = true := by rw [show 20000 = 16000 + 4000 by rfl, allCoverOdd_add]; simp [h3, leaf_9_12_c4]
    have h5 : allCoverOdd leaf_9_12 9 55373 4 24000 0 = true := by rw [show 24000 = 20000 + 4000 by rfl, allCoverOdd_add]; simp [h4, leaf_9_12_c5]
    have h6 : allCoverOdd leaf_9_12 9 55373 4 27683 0 = true := by rw [show 27683 = 24000 + 3683 by rfl, allCoverOdd_add]; simp [h5, leaf_9_12_c6]
    exact h6
  exact allCover_of_odd leaf_9_12 9 55373 4 (by decide) (by simp) leaf_9_12_zero hcov

private lemma cov_9_13 : allCover leaf_9_13 9 55079 4 55079 0 = true := by
  have hcov : allCoverOdd leaf_9_13 9 55079 4 27536 0 = true := by
    have h0 := leaf_9_13_c0
    have h1 : allCoverOdd leaf_9_13 9 55079 4 8000 0 = true := by rw [show 8000 = 4000 + 4000 by rfl, allCoverOdd_add]; simp [h0, leaf_9_13_c1]
    have h2 : allCoverOdd leaf_9_13 9 55079 4 12000 0 = true := by rw [show 12000 = 8000 + 4000 by rfl, allCoverOdd_add]; simp [h1, leaf_9_13_c2]
    have h3 : allCoverOdd leaf_9_13 9 55079 4 16000 0 = true := by rw [show 16000 = 12000 + 4000 by rfl, allCoverOdd_add]; simp [h2, leaf_9_13_c3]
    have h4 : allCoverOdd leaf_9_13 9 55079 4 20000 0 = true := by rw [show 20000 = 16000 + 4000 by rfl, allCoverOdd_add]; simp [h3, leaf_9_13_c4]
    have h5 : allCoverOdd leaf_9_13 9 55079 4 24000 0 = true := by rw [show 24000 = 20000 + 4000 by rfl, allCoverOdd_add]; simp [h4, leaf_9_13_c5]
    have h6 : allCoverOdd leaf_9_13 9 55079 4 27536 0 = true := by rw [show 27536 = 24000 + 3536 by rfl, allCoverOdd_add]; simp [h5, leaf_9_13_c6]
    exact h6
  exact allCover_of_odd leaf_9_13 9 55079 4 (by decide) (by simp) leaf_9_13_zero hcov

private lemma cov_9_14 : allCover leaf_9_14 9 55009 4 55009 0 = true := by
  have hcov : allCoverOdd leaf_9_14 9 55009 4 27501 0 = true := by
    have h0 := leaf_9_14_c0
    have h1 : allCoverOdd leaf_9_14 9 55009 4 8000 0 = true := by rw [show 8000 = 4000 + 4000 by rfl, allCoverOdd_add]; simp [h0, leaf_9_14_c1]
    have h2 : allCoverOdd leaf_9_14 9 55009 4 12000 0 = true := by rw [show 12000 = 8000 + 4000 by rfl, allCoverOdd_add]; simp [h1, leaf_9_14_c2]
    have h3 : allCoverOdd leaf_9_14 9 55009 4 16000 0 = true := by rw [show 16000 = 12000 + 4000 by rfl, allCoverOdd_add]; simp [h2, leaf_9_14_c3]
    have h4 : allCoverOdd leaf_9_14 9 55009 4 20000 0 = true := by rw [show 20000 = 16000 + 4000 by rfl, allCoverOdd_add]; simp [h3, leaf_9_14_c4]
    have h5 : allCoverOdd leaf_9_14 9 55009 4 24000 0 = true := by rw [show 24000 = 20000 + 4000 by rfl, allCoverOdd_add]; simp [h4, leaf_9_14_c5]
    have h6 : allCoverOdd leaf_9_14 9 55009 4 27501 0 = true := by rw [show 27501 = 24000 + 3501 by rfl, allCoverOdd_add]; simp [h5, leaf_9_14_c6]
    exact h6
  exact allCover_of_odd leaf_9_14 9 55009 4 (by decide) (by simp) leaf_9_14_zero hcov

private lemma cov_9_15 : allCover leaf_9_15 9 55331 4 55331 0 = true := by
  have hcov : allCoverOdd leaf_9_15 9 55331 4 27662 0 = true := by
    have h0 := leaf_9_15_c0
    have h1 : allCoverOdd leaf_9_15 9 55331 4 8000 0 = true := by rw [show 8000 = 4000 + 4000 by rfl, allCoverOdd_add]; simp [h0, leaf_9_15_c1]
    have h2 : allCoverOdd leaf_9_15 9 55331 4 12000 0 = true := by rw [show 12000 = 8000 + 4000 by rfl, allCoverOdd_add]; simp [h1, leaf_9_15_c2]
    have h3 : allCoverOdd leaf_9_15 9 55331 4 16000 0 = true := by rw [show 16000 = 12000 + 4000 by rfl, allCoverOdd_add]; simp [h2, leaf_9_15_c3]
    have h4 : allCoverOdd leaf_9_15 9 55331 4 20000 0 = true := by rw [show 20000 = 16000 + 4000 by rfl, allCoverOdd_add]; simp [h3, leaf_9_15_c4]
    have h5 : allCoverOdd leaf_9_15 9 55331 4 24000 0 = true := by rw [show 24000 = 20000 + 4000 by rfl, allCoverOdd_add]; simp [h4, leaf_9_15_c5]
    have h6 : allCoverOdd leaf_9_15 9 55331 4 27662 0 = true := by rw [show 27662 = 24000 + 3662 by rfl, allCoverOdd_add]; simp [h5, leaf_9_15_c6]
    exact h6
  exact allCover_of_odd leaf_9_15 9 55331 4 (by decide) (by simp) leaf_9_15_zero hcov

private lemma cov_9_16 : allCover leaf_9_16 9 55049 4 55049 0 = true := by
  have hcov : allCoverOdd leaf_9_16 9 55049 4 27521 0 = true := by
    have h0 := leaf_9_16_c0
    have h1 : allCoverOdd leaf_9_16 9 55049 4 8000 0 = true := by rw [show 8000 = 4000 + 4000 by rfl, allCoverOdd_add]; simp [h0, leaf_9_16_c1]
    have h2 : allCoverOdd leaf_9_16 9 55049 4 12000 0 = true := by rw [show 12000 = 8000 + 4000 by rfl, allCoverOdd_add]; simp [h1, leaf_9_16_c2]
    have h3 : allCoverOdd leaf_9_16 9 55049 4 16000 0 = true := by rw [show 16000 = 12000 + 4000 by rfl, allCoverOdd_add]; simp [h2, leaf_9_16_c3]
    have h4 : allCoverOdd leaf_9_16 9 55049 4 20000 0 = true := by rw [show 20000 = 16000 + 4000 by rfl, allCoverOdd_add]; simp [h3, leaf_9_16_c4]
    have h5 : allCoverOdd leaf_9_16 9 55049 4 24000 0 = true := by rw [show 24000 = 20000 + 4000 by rfl, allCoverOdd_add]; simp [h4, leaf_9_16_c5]
    have h6 : allCoverOdd leaf_9_16 9 55049 4 27521 0 = true := by rw [show 27521 = 24000 + 3521 by rfl, allCoverOdd_add]; simp [h5, leaf_9_16_c6]
    exact h6
  exact allCover_of_odd leaf_9_16 9 55049 4 (by decide) (by simp) leaf_9_16_zero hcov

private lemma cov_9_17 : allCover leaf_9_17 9 55073 4 55073 0 = true := by
  have hcov : allCoverOdd leaf_9_17 9 55073 4 27533 0 = true := by
    have h0 := leaf_9_17_c0
    have h1 : allCoverOdd leaf_9_17 9 55073 4 8000 0 = true := by rw [show 8000 = 4000 + 4000 by rfl, allCoverOdd_add]; simp [h0, leaf_9_17_c1]
    have h2 : allCoverOdd leaf_9_17 9 55073 4 12000 0 = true := by rw [show 12000 = 8000 + 4000 by rfl, allCoverOdd_add]; simp [h1, leaf_9_17_c2]
    have h3 : allCoverOdd leaf_9_17 9 55073 4 16000 0 = true := by rw [show 16000 = 12000 + 4000 by rfl, allCoverOdd_add]; simp [h2, leaf_9_17_c3]
    have h4 : allCoverOdd leaf_9_17 9 55073 4 20000 0 = true := by rw [show 20000 = 16000 + 4000 by rfl, allCoverOdd_add]; simp [h3, leaf_9_17_c4]
    have h5 : allCoverOdd leaf_9_17 9 55073 4 24000 0 = true := by rw [show 24000 = 20000 + 4000 by rfl, allCoverOdd_add]; simp [h4, leaf_9_17_c5]
    have h6 : allCoverOdd leaf_9_17 9 55073 4 27533 0 = true := by rw [show 27533 = 24000 + 3533 by rfl, allCoverOdd_add]; simp [h5, leaf_9_17_c6]
    exact h6
  exact allCover_of_odd leaf_9_17 9 55073 4 (by decide) (by simp) leaf_9_17_zero hcov

private lemma M_9_gt : 1 < M_9 := by decide +kernel

private lemma ps_9_dvd : ∀ x ∈ ps_9, 1 < x.1 ∧ x.1 ∣ M_9 := by decide +kernel

private lemma ps_9_cov : ∀ x ∈ ps_9, 1 < x.1 ∧ x.1 ∣ M_9 ∧ allCover x.2.2 9 x.1 x.2.1 x.1 0 = true := by
  intro x hx
  have hd := ps_9_dvd x hx
  simp only [ps_9, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨hd.1, hd.2, cov_9_00⟩
  · exact ⟨hd.1, hd.2, cov_9_01⟩
  · exact ⟨hd.1, hd.2, cov_9_02⟩
  · exact ⟨hd.1, hd.2, cov_9_03⟩
  · exact ⟨hd.1, hd.2, cov_9_04⟩
  · exact ⟨hd.1, hd.2, cov_9_05⟩
  · exact ⟨hd.1, hd.2, cov_9_06⟩
  · exact ⟨hd.1, hd.2, cov_9_07⟩
  · exact ⟨hd.1, hd.2, cov_9_08⟩
  · exact ⟨hd.1, hd.2, cov_9_09⟩
  · exact ⟨hd.1, hd.2, cov_9_10⟩
  · exact ⟨hd.1, hd.2, cov_9_11⟩
  · exact ⟨hd.1, hd.2, cov_9_12⟩
  · exact ⟨hd.1, hd.2, cov_9_13⟩
  · exact ⟨hd.1, hd.2, cov_9_14⟩
  · exact ⟨hd.1, hd.2, cov_9_15⟩
  · exact ⟨hd.1, hd.2, cov_9_16⟩
  · exact ⟨hd.1, hd.2, cov_9_17⟩

private lemma fac_9_0 : (2 - 1).factorial % M_9 = 1 := by simp [Nat.mod_eq_of_lt M_9_gt]

private lemma fac_9_1 : (2501).factorial % M_9 = 2075080120165317801384901850863303921619106529643764513711446346165022374925694453362 := by
  have h := congrArg Prod.snd pass_9_c0
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_9 M_9_gt 2500 2 1 (by omega)
    (by rw [show 2 - 1 = 1 by rfl]; exact fac_9_0.symm)
  rw [show 2 - 1 + 2500 = 2501 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_9_2 : (5001).factorial % M_9 = 22342418587389343156777228197957715525112833751638015527694379736802801060197919664715 := by
  have h := congrArg Prod.snd pass_9_c1
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_9 M_9_gt 2500 2502 2075080120165317801384901850863303921619106529643764513711446346165022374925694453362 (by omega)
    (by rw [show 2502 - 1 = 2501 by rfl]; exact fac_9_1.symm)
  rw [show 2502 - 1 + 2500 = 5001 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_9_3 : (7501).factorial % M_9 = 12541480443504917320252931355905904349548164061719840390630361759125924105251729632830 := by
  have h := congrArg Prod.snd pass_9_c2
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_9 M_9_gt 2500 5002 22342418587389343156777228197957715525112833751638015527694379736802801060197919664715 (by omega)
    (by rw [show 5002 - 1 = 5001 by rfl]; exact fac_9_2.symm)
  rw [show 5002 - 1 + 2500 = 7501 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_9_4 : (10001).factorial % M_9 = 3947504879185783554090846530032074527155158767901311611461330636988037360689779056158 := by
  have h := congrArg Prod.snd pass_9_c3
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_9 M_9_gt 2500 7502 12541480443504917320252931355905904349548164061719840390630361759125924105251729632830 (by omega)
    (by rw [show 7502 - 1 = 7501 by rfl]; exact fac_9_3.symm)
  rw [show 7502 - 1 + 2500 = 10001 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_9_5 : (12501).factorial % M_9 = 19268360970017796513354646884546515590205656456794572863657934524933440010299385596839 := by
  have h := congrArg Prod.snd pass_9_c4
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_9 M_9_gt 2500 10002 3947504879185783554090846530032074527155158767901311611461330636988037360689779056158 (by omega)
    (by rw [show 10002 - 1 = 10001 by rfl]; exact fac_9_4.symm)
  rw [show 10002 - 1 + 2500 = 12501 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_9_6 : (15001).factorial % M_9 = 16858057005766299502166678764510724490276964547571473697121856447489441458490973828531 := by
  have h := congrArg Prod.snd pass_9_c5
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_9 M_9_gt 2500 12502 19268360970017796513354646884546515590205656456794572863657934524933440010299385596839 (by omega)
    (by rw [show 12502 - 1 = 12501 by rfl]; exact fac_9_5.symm)
  rw [show 12502 - 1 + 2500 = 15001 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_9_7 : (17501).factorial % M_9 = 20145536428009853932669247881871598742532983110335384126287773703368579271541279302151 := by
  have h := congrArg Prod.snd pass_9_c6
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_9 M_9_gt 2500 15002 16858057005766299502166678764510724490276964547571473697121856447489441458490973828531 (by omega)
    (by rw [show 15002 - 1 = 15001 by rfl]; exact fac_9_6.symm)
  rw [show 15002 - 1 + 2500 = 17501 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_9_8 : (20001).factorial % M_9 = 20926619027200730140806338128041184687957094440916275400245334135076069463662043272091 := by
  have h := congrArg Prod.snd pass_9_c7
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_9 M_9_gt 2500 17502 20145536428009853932669247881871598742532983110335384126287773703368579271541279302151 (by omega)
    (by rw [show 17502 - 1 = 17501 by rfl]; exact fac_9_7.symm)
  rw [show 17502 - 1 + 2500 = 20001 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_9_9 : (22501).factorial % M_9 = 7004498822746020215503728680235040716083086542967382870284545085090597462148456687041 := by
  have h := congrArg Prod.snd pass_9_c8
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_9 M_9_gt 2500 20002 20926619027200730140806338128041184687957094440916275400245334135076069463662043272091 (by omega)
    (by rw [show 20002 - 1 = 20001 by rfl]; exact fac_9_8.symm)
  rw [show 20002 - 1 + 2500 = 22501 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_9_10 : (25001).factorial % M_9 = 4339027903878655635999699352960096262584107741127701087693143639571294055075637240637 := by
  have h := congrArg Prod.snd pass_9_c9
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_9 M_9_gt 2500 22502 7004498822746020215503728680235040716083086542967382870284545085090597462148456687041 (by omega)
    (by rw [show 22502 - 1 = 22501 by rfl]; exact fac_9_9.symm)
  rw [show 22502 - 1 + 2500 = 25001 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_9_11 : (27501).factorial % M_9 = 15790444425918608273956554585437858670792425279674140118644342233806970600218784670219 := by
  have h := congrArg Prod.snd pass_9_c10
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_9 M_9_gt 2500 25002 4339027903878655635999699352960096262584107741127701087693143639571294055075637240637 (by omega)
    (by rw [show 25002 - 1 = 25001 by rfl]; exact fac_9_10.symm)
  rw [show 25002 - 1 + 2500 = 27501 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_9_12 : (30001).factorial % M_9 = 8007830023590370665794563791948274577434212562267573854809050285904117287930006785082 := by
  have h := congrArg Prod.snd pass_9_c11
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_9 M_9_gt 2500 27502 15790444425918608273956554585437858670792425279674140118644342233806970600218784670219 (by omega)
    (by rw [show 27502 - 1 = 27501 by rfl]; exact fac_9_11.symm)
  rw [show 27502 - 1 + 2500 = 30001 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_9_13 : (32501).factorial % M_9 = 1911003895273555980550484980641170798406004518348472146595829063832946303784314492824 := by
  have h := congrArg Prod.snd pass_9_c12
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_9 M_9_gt 2500 30002 8007830023590370665794563791948274577434212562267573854809050285904117287930006785082 (by omega)
    (by rw [show 30002 - 1 = 30001 by rfl]; exact fac_9_12.symm)
  rw [show 30002 - 1 + 2500 = 32501 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_9_14 : (35001).factorial % M_9 = 15955883061289658875436897130727254674997874318397316977099484501988875685548646648751 := by
  have h := congrArg Prod.snd pass_9_c13
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_9 M_9_gt 2500 32502 1911003895273555980550484980641170798406004518348472146595829063832946303784314492824 (by omega)
    (by rw [show 32502 - 1 = 32501 by rfl]; exact fac_9_13.symm)
  rw [show 32502 - 1 + 2500 = 35001 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_9_15 : (37501).factorial % M_9 = 5171497398143818990702004329663190561269648438605717682182510681192888533330134532866 := by
  have h := congrArg Prod.snd pass_9_c14
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_9 M_9_gt 2500 35002 15955883061289658875436897130727254674997874318397316977099484501988875685548646648751 (by omega)
    (by rw [show 35002 - 1 = 35001 by rfl]; exact fac_9_14.symm)
  rw [show 35002 - 1 + 2500 = 37501 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_9_16 : (40001).factorial % M_9 = 20136455620744096362514954752315372748796190001739516964454338058860064526484887050475 := by
  have h := congrArg Prod.snd pass_9_c15
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_9 M_9_gt 2500 37502 5171497398143818990702004329663190561269648438605717682182510681192888533330134532866 (by omega)
    (by rw [show 37502 - 1 = 37501 by rfl]; exact fac_9_15.symm)
  rw [show 37502 - 1 + 2500 = 40001 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_9_17 : (42501).factorial % M_9 = 18418128630210876604464176098385867634412984873064499070667620559299995552278597762956 := by
  have h := congrArg Prod.snd pass_9_c16
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_9 M_9_gt 2500 40002 20136455620744096362514954752315372748796190001739516964454338058860064526484887050475 (by omega)
    (by rw [show 40002 - 1 = 40001 by rfl]; exact fac_9_16.symm)
  rw [show 40002 - 1 + 2500 = 42501 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_9_18 : (45001).factorial % M_9 = 14346679405091035562205073364195266363201674281169542280261393436830914830396865059605 := by
  have h := congrArg Prod.snd pass_9_c17
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_9 M_9_gt 2500 42502 18418128630210876604464176098385867634412984873064499070667620559299995552278597762956 (by omega)
    (by rw [show 42502 - 1 = 42501 by rfl]; exact fac_9_17.symm)
  rw [show 42502 - 1 + 2500 = 45001 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_9_19 : (47501).factorial % M_9 = 15393662737781214576075525831419938923199575983340695935354203035420370239012115038784 := by
  have h := congrArg Prod.snd pass_9_c18
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_9 M_9_gt 2500 45002 14346679405091035562205073364195266363201674281169542280261393436830914830396865059605 (by omega)
    (by rw [show 45002 - 1 = 45001 by rfl]; exact fac_9_18.symm)
  rw [show 45002 - 1 + 2500 = 47501 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_9_20 : (50001).factorial % M_9 = 20875495406912250844865358529610386316699713761058560941333393397932481326776417877505 := by
  have h := congrArg Prod.snd pass_9_c19
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_9 M_9_gt 2500 47502 15393662737781214576075525831419938923199575983340695935354203035420370239012115038784 (by omega)
    (by rw [show 47502 - 1 = 47501 by rfl]; exact fac_9_19.symm)
  rw [show 47502 - 1 + 2500 = 50001 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_9_21 : (52501).factorial % M_9 = 2059441664171345182307907520638701501160761148165416734032329977114667657435893595479 := by
  have h := congrArg Prod.snd pass_9_c20
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_9 M_9_gt 2500 50002 20875495406912250844865358529610386316699713761058560941333393397932481326776417877505 (by omega)
    (by rw [show 50002 - 1 = 50001 by rfl]; exact fac_9_20.symm)
  rw [show 50002 - 1 + 2500 = 52501 by rfl] at hf
  exact hf.symm.trans h

private lemma solve_k9 {A B : ℕ} (hA2 : 2 ≤ A) (hA_le : A ≤ 55000) (hAB : A ≤ B)
    (hEq : A.factorial = ∏ i ∈ Finset.range 9, (B + 1 + i)) : False := by
  have hmem : A ∈ ([9, 10] : List ℕ) := by
    by_cases h0 : A < 2502
    · have hc := congrArg Prod.fst pass_9_c0
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_9 M_9_gt ps_9 9 ps_9_cov 2500 2 1 [] A B (by omega) (by rw [show 2 - 1 = 1 by rfl]; exact fac_9_0.symm) (by omega) h0 hEq
      simpa [hc] using hm
    by_cases h1 : A < 5002
    · have hc := congrArg Prod.fst pass_9_c1
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_9 M_9_gt ps_9 9 ps_9_cov 2500 2502 2075080120165317801384901850863303921619106529643764513711446346165022374925694453362 [] A B (by omega) (by rw [show 2502 - 1 = 2501 by rfl]; exact fac_9_1.symm) (by omega) h1 hEq
      simp [hc] at hm
    by_cases h2 : A < 7502
    · have hc := congrArg Prod.fst pass_9_c2
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_9 M_9_gt ps_9 9 ps_9_cov 2500 5002 22342418587389343156777228197957715525112833751638015527694379736802801060197919664715 [] A B (by omega) (by rw [show 5002 - 1 = 5001 by rfl]; exact fac_9_2.symm) (by omega) h2 hEq
      simp [hc] at hm
    by_cases h3 : A < 10002
    · have hc := congrArg Prod.fst pass_9_c3
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_9 M_9_gt ps_9 9 ps_9_cov 2500 7502 12541480443504917320252931355905904349548164061719840390630361759125924105251729632830 [] A B (by omega) (by rw [show 7502 - 1 = 7501 by rfl]; exact fac_9_3.symm) (by omega) h3 hEq
      simp [hc] at hm
    by_cases h4 : A < 12502
    · have hc := congrArg Prod.fst pass_9_c4
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_9 M_9_gt ps_9 9 ps_9_cov 2500 10002 3947504879185783554090846530032074527155158767901311611461330636988037360689779056158 [] A B (by omega) (by rw [show 10002 - 1 = 10001 by rfl]; exact fac_9_4.symm) (by omega) h4 hEq
      simp [hc] at hm
    by_cases h5 : A < 15002
    · have hc := congrArg Prod.fst pass_9_c5
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_9 M_9_gt ps_9 9 ps_9_cov 2500 12502 19268360970017796513354646884546515590205656456794572863657934524933440010299385596839 [] A B (by omega) (by rw [show 12502 - 1 = 12501 by rfl]; exact fac_9_5.symm) (by omega) h5 hEq
      simp [hc] at hm
    by_cases h6 : A < 17502
    · have hc := congrArg Prod.fst pass_9_c6
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_9 M_9_gt ps_9 9 ps_9_cov 2500 15002 16858057005766299502166678764510724490276964547571473697121856447489441458490973828531 [] A B (by omega) (by rw [show 15002 - 1 = 15001 by rfl]; exact fac_9_6.symm) (by omega) h6 hEq
      simp [hc] at hm
    by_cases h7 : A < 20002
    · have hc := congrArg Prod.fst pass_9_c7
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_9 M_9_gt ps_9 9 ps_9_cov 2500 17502 20145536428009853932669247881871598742532983110335384126287773703368579271541279302151 [] A B (by omega) (by rw [show 17502 - 1 = 17501 by rfl]; exact fac_9_7.symm) (by omega) h7 hEq
      simp [hc] at hm
    by_cases h8 : A < 22502
    · have hc := congrArg Prod.fst pass_9_c8
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_9 M_9_gt ps_9 9 ps_9_cov 2500 20002 20926619027200730140806338128041184687957094440916275400245334135076069463662043272091 [] A B (by omega) (by rw [show 20002 - 1 = 20001 by rfl]; exact fac_9_8.symm) (by omega) h8 hEq
      simp [hc] at hm
    by_cases h9 : A < 25002
    · have hc := congrArg Prod.fst pass_9_c9
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_9 M_9_gt ps_9 9 ps_9_cov 2500 22502 7004498822746020215503728680235040716083086542967382870284545085090597462148456687041 [] A B (by omega) (by rw [show 22502 - 1 = 22501 by rfl]; exact fac_9_9.symm) (by omega) h9 hEq
      simp [hc] at hm
    by_cases h10 : A < 27502
    · have hc := congrArg Prod.fst pass_9_c10
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_9 M_9_gt ps_9 9 ps_9_cov 2500 25002 4339027903878655635999699352960096262584107741127701087693143639571294055075637240637 [] A B (by omega) (by rw [show 25002 - 1 = 25001 by rfl]; exact fac_9_10.symm) (by omega) h10 hEq
      simp [hc] at hm
    by_cases h11 : A < 30002
    · have hc := congrArg Prod.fst pass_9_c11
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_9 M_9_gt ps_9 9 ps_9_cov 2500 27502 15790444425918608273956554585437858670792425279674140118644342233806970600218784670219 [] A B (by omega) (by rw [show 27502 - 1 = 27501 by rfl]; exact fac_9_11.symm) (by omega) h11 hEq
      simp [hc] at hm
    by_cases h12 : A < 32502
    · have hc := congrArg Prod.fst pass_9_c12
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_9 M_9_gt ps_9 9 ps_9_cov 2500 30002 8007830023590370665794563791948274577434212562267573854809050285904117287930006785082 [] A B (by omega) (by rw [show 30002 - 1 = 30001 by rfl]; exact fac_9_12.symm) (by omega) h12 hEq
      simp [hc] at hm
    by_cases h13 : A < 35002
    · have hc := congrArg Prod.fst pass_9_c13
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_9 M_9_gt ps_9 9 ps_9_cov 2500 32502 1911003895273555980550484980641170798406004518348472146595829063832946303784314492824 [] A B (by omega) (by rw [show 32502 - 1 = 32501 by rfl]; exact fac_9_13.symm) (by omega) h13 hEq
      simp [hc] at hm
    by_cases h14 : A < 37502
    · have hc := congrArg Prod.fst pass_9_c14
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_9 M_9_gt ps_9 9 ps_9_cov 2500 35002 15955883061289658875436897130727254674997874318397316977099484501988875685548646648751 [] A B (by omega) (by rw [show 35002 - 1 = 35001 by rfl]; exact fac_9_14.symm) (by omega) h14 hEq
      simp [hc] at hm
    by_cases h15 : A < 40002
    · have hc := congrArg Prod.fst pass_9_c15
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_9 M_9_gt ps_9 9 ps_9_cov 2500 37502 5171497398143818990702004329663190561269648438605717682182510681192888533330134532866 [] A B (by omega) (by rw [show 37502 - 1 = 37501 by rfl]; exact fac_9_15.symm) (by omega) h15 hEq
      simp [hc] at hm
    by_cases h16 : A < 42502
    · have hc := congrArg Prod.fst pass_9_c16
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_9 M_9_gt ps_9 9 ps_9_cov 2500 40002 20136455620744096362514954752315372748796190001739516964454338058860064526484887050475 [] A B (by omega) (by rw [show 40002 - 1 = 40001 by rfl]; exact fac_9_16.symm) (by omega) h16 hEq
      simp [hc] at hm
    by_cases h17 : A < 45002
    · have hc := congrArg Prod.fst pass_9_c17
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_9 M_9_gt ps_9 9 ps_9_cov 2500 42502 18418128630210876604464176098385867634412984873064499070667620559299995552278597762956 [] A B (by omega) (by rw [show 42502 - 1 = 42501 by rfl]; exact fac_9_17.symm) (by omega) h17 hEq
      simp [hc] at hm
    by_cases h18 : A < 47502
    · have hc := congrArg Prod.fst pass_9_c18
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_9 M_9_gt ps_9 9 ps_9_cov 2500 45002 14346679405091035562205073364195266363201674281169542280261393436830914830396865059605 [] A B (by omega) (by rw [show 45002 - 1 = 45001 by rfl]; exact fac_9_18.symm) (by omega) h18 hEq
      simp [hc] at hm
    by_cases h19 : A < 50002
    · have hc := congrArg Prod.fst pass_9_c19
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_9 M_9_gt ps_9 9 ps_9_cov 2500 47502 15393662737781214576075525831419938923199575983340695935354203035420370239012115038784 [] A B (by omega) (by rw [show 47502 - 1 = 47501 by rfl]; exact fac_9_19.symm) (by omega) h19 hEq
      simp [hc] at hm
    by_cases h20 : A < 52502
    · have hc := congrArg Prod.fst pass_9_c20
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_9 M_9_gt ps_9 9 ps_9_cov 2500 50002 20875495406912250844865358529610386316699713761058560941333393397932481326776417877505 [] A B (by omega) (by rw [show 50002 - 1 = 50001 by rfl]; exact fac_9_20.symm) (by omega) h20 hEq
      simp [hc] at hm
    have hc := congrArg Prod.fst pass_9_c21
    rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
    have hm := filterLeafPassMulti_mem M_9 M_9_gt ps_9 9 ps_9_cov 2499 52502 2059441664171345182307907520638701501160761148165416734032329977114667657435893595479 [] A B (by omega) (by rw [show 52502 - 1 = 52501 by rfl]; exact fac_9_21.symm) (by omega) (by omega) hEq
    simp [hc] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  have hlt : A.factorial < ∏ i ∈ Finset.range 9, (A + 1 + i) := by rcases hmem with rfl | rfl <;> decide
  have hge : ∏ i ∈ Finset.range 9, (A + 1 + i) ≤ A.factorial := by
    rw [hEq]
    exact Finset.prod_le_prod' fun i _ => by omega
  omega

private lemma cov_12_00 : allCover leaf_12_00 12 55079 4 55079 0 = true := by
  have hcov : allCoverEven leaf_12_00 12 55079 4 27534 0 = true := by
    have h0 := leaf_12_00_c0
    have h1 : allCoverEven leaf_12_00 12 55079 4 12000 0 = true := by rw [show 12000 = 6000 + 6000 by rfl, allCoverEven_add]; simp [h0, leaf_12_00_c1]
    have h2 : allCoverEven leaf_12_00 12 55079 4 18000 0 = true := by rw [show 18000 = 12000 + 6000 by rfl, allCoverEven_add]; simp [h1, leaf_12_00_c2]
    have h3 : allCoverEven leaf_12_00 12 55079 4 24000 0 = true := by rw [show 24000 = 18000 + 6000 by rfl, allCoverEven_add]; simp [h2, leaf_12_00_c3]
    have h4 : allCoverEven leaf_12_00 12 55079 4 27534 0 = true := by rw [show 27534 = 24000 + 3534 by rfl, allCoverEven_add]; simp [h3, leaf_12_00_c4]
    exact h4
  exact allCover_of_even leaf_12_00 12 55079 4 (by decide) (by simp) leaf_12_00_zero hcov

private lemma cov_12_01 : allCover leaf_12_01 12 55343 4 55343 0 = true := by
  have hcov : allCoverEven leaf_12_01 12 55343 4 27666 0 = true := by
    have h0 := leaf_12_01_c0
    have h1 : allCoverEven leaf_12_01 12 55343 4 12000 0 = true := by rw [show 12000 = 6000 + 6000 by rfl, allCoverEven_add]; simp [h0, leaf_12_01_c1]
    have h2 : allCoverEven leaf_12_01 12 55343 4 18000 0 = true := by rw [show 18000 = 12000 + 6000 by rfl, allCoverEven_add]; simp [h1, leaf_12_01_c2]
    have h3 : allCoverEven leaf_12_01 12 55343 4 24000 0 = true := by rw [show 24000 = 18000 + 6000 by rfl, allCoverEven_add]; simp [h2, leaf_12_01_c3]
    have h4 : allCoverEven leaf_12_01 12 55343 4 27666 0 = true := by rw [show 27666 = 24000 + 3666 by rfl, allCoverEven_add]; simp [h3, leaf_12_01_c4]
    exact h4
  exact allCover_of_even leaf_12_01 12 55343 4 (by decide) (by simp) leaf_12_01_zero hcov

private lemma cov_12_02 : allCover leaf_12_02 12 55049 4 55049 0 = true := by
  have hcov : allCoverEven leaf_12_02 12 55049 4 27519 0 = true := by
    have h0 := leaf_12_02_c0
    have h1 : allCoverEven leaf_12_02 12 55049 4 12000 0 = true := by rw [show 12000 = 6000 + 6000 by rfl, allCoverEven_add]; simp [h0, leaf_12_02_c1]
    have h2 : allCoverEven leaf_12_02 12 55049 4 18000 0 = true := by rw [show 18000 = 12000 + 6000 by rfl, allCoverEven_add]; simp [h1, leaf_12_02_c2]
    have h3 : allCoverEven leaf_12_02 12 55049 4 24000 0 = true := by rw [show 24000 = 18000 + 6000 by rfl, allCoverEven_add]; simp [h2, leaf_12_02_c3]
    have h4 : allCoverEven leaf_12_02 12 55049 4 27519 0 = true := by rw [show 27519 = 24000 + 3519 by rfl, allCoverEven_add]; simp [h3, leaf_12_02_c4]
    exact h4
  exact allCover_of_even leaf_12_02 12 55049 4 (by decide) (by simp) leaf_12_02_zero hcov

private lemma cov_12_03 : allCover leaf_12_03 12 55249 4 55249 0 = true := by
  have hcov : allCoverEven leaf_12_03 12 55249 4 27619 0 = true := by
    have h0 := leaf_12_03_c0
    have h1 : allCoverEven leaf_12_03 12 55249 4 12000 0 = true := by rw [show 12000 = 6000 + 6000 by rfl, allCoverEven_add]; simp [h0, leaf_12_03_c1]
    have h2 : allCoverEven leaf_12_03 12 55249 4 18000 0 = true := by rw [show 18000 = 12000 + 6000 by rfl, allCoverEven_add]; simp [h1, leaf_12_03_c2]
    have h3 : allCoverEven leaf_12_03 12 55249 4 24000 0 = true := by rw [show 24000 = 18000 + 6000 by rfl, allCoverEven_add]; simp [h2, leaf_12_03_c3]
    have h4 : allCoverEven leaf_12_03 12 55249 4 27619 0 = true := by rw [show 27619 = 24000 + 3619 by rfl, allCoverEven_add]; simp [h3, leaf_12_03_c4]
    exact h4
  exact allCover_of_even leaf_12_03 12 55249 4 (by decide) (by simp) leaf_12_03_zero hcov

private lemma cov_12_04 : allCover leaf_12_04 12 55021 4 55021 0 = true := by
  have hcov : allCoverEven leaf_12_04 12 55021 4 27505 0 = true := by
    have h0 := leaf_12_04_c0
    have h1 : allCoverEven leaf_12_04 12 55021 4 12000 0 = true := by rw [show 12000 = 6000 + 6000 by rfl, allCoverEven_add]; simp [h0, leaf_12_04_c1]
    have h2 : allCoverEven leaf_12_04 12 55021 4 18000 0 = true := by rw [show 18000 = 12000 + 6000 by rfl, allCoverEven_add]; simp [h1, leaf_12_04_c2]
    have h3 : allCoverEven leaf_12_04 12 55021 4 24000 0 = true := by rw [show 24000 = 18000 + 6000 by rfl, allCoverEven_add]; simp [h2, leaf_12_04_c3]
    have h4 : allCoverEven leaf_12_04 12 55021 4 27505 0 = true := by rw [show 27505 = 24000 + 3505 by rfl, allCoverEven_add]; simp [h3, leaf_12_04_c4]
    exact h4
  exact allCover_of_even leaf_12_04 12 55021 4 (by decide) (by simp) leaf_12_04_zero hcov

private lemma cov_12_05 : allCover leaf_12_05 12 55457 4 55457 0 = true := by
  have hcov : allCoverEven leaf_12_05 12 55457 4 27723 0 = true := by
    have h0 := leaf_12_05_c0
    have h1 : allCoverEven leaf_12_05 12 55457 4 12000 0 = true := by rw [show 12000 = 6000 + 6000 by rfl, allCoverEven_add]; simp [h0, leaf_12_05_c1]
    have h2 : allCoverEven leaf_12_05 12 55457 4 18000 0 = true := by rw [show 18000 = 12000 + 6000 by rfl, allCoverEven_add]; simp [h1, leaf_12_05_c2]
    have h3 : allCoverEven leaf_12_05 12 55457 4 24000 0 = true := by rw [show 24000 = 18000 + 6000 by rfl, allCoverEven_add]; simp [h2, leaf_12_05_c3]
    have h4 : allCoverEven leaf_12_05 12 55457 4 27723 0 = true := by rw [show 27723 = 24000 + 3723 by rfl, allCoverEven_add]; simp [h3, leaf_12_05_c4]
    exact h4
  exact allCover_of_even leaf_12_05 12 55457 4 (by decide) (by simp) leaf_12_05_zero hcov

private lemma cov_12_06 : allCover leaf_12_06 12 55109 4 55109 0 = true := by
  have hcov : allCoverEven leaf_12_06 12 55109 4 27549 0 = true := by
    have h0 := leaf_12_06_c0
    have h1 : allCoverEven leaf_12_06 12 55109 4 12000 0 = true := by rw [show 12000 = 6000 + 6000 by rfl, allCoverEven_add]; simp [h0, leaf_12_06_c1]
    have h2 : allCoverEven leaf_12_06 12 55109 4 18000 0 = true := by rw [show 18000 = 12000 + 6000 by rfl, allCoverEven_add]; simp [h1, leaf_12_06_c2]
    have h3 : allCoverEven leaf_12_06 12 55109 4 24000 0 = true := by rw [show 24000 = 18000 + 6000 by rfl, allCoverEven_add]; simp [h2, leaf_12_06_c3]
    have h4 : allCoverEven leaf_12_06 12 55109 4 27549 0 = true := by rw [show 27549 = 24000 + 3549 by rfl, allCoverEven_add]; simp [h3, leaf_12_06_c4]
    exact h4
  exact allCover_of_even leaf_12_06 12 55109 4 (by decide) (by simp) leaf_12_06_zero hcov

private lemma cov_12_07 : allCover leaf_12_07 12 55213 4 55213 0 = true := by
  have hcov : allCoverEven leaf_12_07 12 55213 4 27601 0 = true := by
    have h0 := leaf_12_07_c0
    have h1 : allCoverEven leaf_12_07 12 55213 4 12000 0 = true := by rw [show 12000 = 6000 + 6000 by rfl, allCoverEven_add]; simp [h0, leaf_12_07_c1]
    have h2 : allCoverEven leaf_12_07 12 55213 4 18000 0 = true := by rw [show 18000 = 12000 + 6000 by rfl, allCoverEven_add]; simp [h1, leaf_12_07_c2]
    have h3 : allCoverEven leaf_12_07 12 55213 4 24000 0 = true := by rw [show 24000 = 18000 + 6000 by rfl, allCoverEven_add]; simp [h2, leaf_12_07_c3]
    have h4 : allCoverEven leaf_12_07 12 55213 4 27601 0 = true := by rw [show 27601 = 24000 + 3601 by rfl, allCoverEven_add]; simp [h3, leaf_12_07_c4]
    exact h4
  exact allCover_of_even leaf_12_07 12 55213 4 (by decide) (by simp) leaf_12_07_zero hcov

private lemma cov_12_08 : allCover leaf_12_08 12 55103 4 55103 0 = true := by
  have hcov : allCoverEven leaf_12_08 12 55103 4 27546 0 = true := by
    have h0 := leaf_12_08_c0
    have h1 : allCoverEven leaf_12_08 12 55103 4 12000 0 = true := by rw [show 12000 = 6000 + 6000 by rfl, allCoverEven_add]; simp [h0, leaf_12_08_c1]
    have h2 : allCoverEven leaf_12_08 12 55103 4 18000 0 = true := by rw [show 18000 = 12000 + 6000 by rfl, allCoverEven_add]; simp [h1, leaf_12_08_c2]
    have h3 : allCoverEven leaf_12_08 12 55103 4 24000 0 = true := by rw [show 24000 = 18000 + 6000 by rfl, allCoverEven_add]; simp [h2, leaf_12_08_c3]
    have h4 : allCoverEven leaf_12_08 12 55103 4 27546 0 = true := by rw [show 27546 = 24000 + 3546 by rfl, allCoverEven_add]; simp [h3, leaf_12_08_c4]
    exact h4
  exact allCover_of_even leaf_12_08 12 55103 4 (by decide) (by simp) leaf_12_08_zero hcov

private lemma M_12_gt : 1 < M_12 := by decide +kernel

private lemma ps_12_dvd : ∀ x ∈ ps_12, 1 < x.1 ∧ x.1 ∣ M_12 := by decide +kernel

private lemma ps_12_cov : ∀ x ∈ ps_12, 1 < x.1 ∧ x.1 ∣ M_12 ∧ allCover x.2.2 12 x.1 x.2.1 x.1 0 = true := by
  intro x hx
  have hd := ps_12_dvd x hx
  simp only [ps_12, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨hd.1, hd.2, cov_12_00⟩
  · exact ⟨hd.1, hd.2, cov_12_01⟩
  · exact ⟨hd.1, hd.2, cov_12_02⟩
  · exact ⟨hd.1, hd.2, cov_12_03⟩
  · exact ⟨hd.1, hd.2, cov_12_04⟩
  · exact ⟨hd.1, hd.2, cov_12_05⟩
  · exact ⟨hd.1, hd.2, cov_12_06⟩
  · exact ⟨hd.1, hd.2, cov_12_07⟩
  · exact ⟨hd.1, hd.2, cov_12_08⟩

private lemma fac_12_0 : (2 - 1).factorial % M_12 = 1 := by simp [Nat.mod_eq_of_lt M_12_gt]

private lemma fac_12_1 : (2501).factorial % M_12 = 2352116854840860654548957955421038785893112 := by
  have h := congrArg Prod.snd pass_12_c0
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_12 M_12_gt 2500 2 1 (by omega)
    (by rw [show 2 - 1 = 1 by rfl]; exact fac_12_0.symm)
  rw [show 2 - 1 + 2500 = 2501 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_12_2 : (5001).factorial % M_12 = 2855373354223291858559003502551574752487157 := by
  have h := congrArg Prod.snd pass_12_c1
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_12 M_12_gt 2500 2502 2352116854840860654548957955421038785893112 (by omega)
    (by rw [show 2502 - 1 = 2501 by rfl]; exact fac_12_1.symm)
  rw [show 2502 - 1 + 2500 = 5001 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_12_3 : (7501).factorial % M_12 = 13352408705736692634422436029749788661321 := by
  have h := congrArg Prod.snd pass_12_c2
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_12 M_12_gt 2500 5002 2855373354223291858559003502551574752487157 (by omega)
    (by rw [show 5002 - 1 = 5001 by rfl]; exact fac_12_2.symm)
  rw [show 5002 - 1 + 2500 = 7501 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_12_4 : (10001).factorial % M_12 = 1676922767478123042315602530410945675804457 := by
  have h := congrArg Prod.snd pass_12_c3
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_12 M_12_gt 2500 7502 13352408705736692634422436029749788661321 (by omega)
    (by rw [show 7502 - 1 = 7501 by rfl]; exact fac_12_3.symm)
  rw [show 7502 - 1 + 2500 = 10001 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_12_5 : (12501).factorial % M_12 = 301327050532084988839674929376319934301427 := by
  have h := congrArg Prod.snd pass_12_c4
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_12 M_12_gt 2500 10002 1676922767478123042315602530410945675804457 (by omega)
    (by rw [show 10002 - 1 = 10001 by rfl]; exact fac_12_4.symm)
  rw [show 10002 - 1 + 2500 = 12501 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_12_6 : (15001).factorial % M_12 = 1174406428001890379067072374276875235410968 := by
  have h := congrArg Prod.snd pass_12_c5
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_12 M_12_gt 2500 12502 301327050532084988839674929376319934301427 (by omega)
    (by rw [show 12502 - 1 = 12501 by rfl]; exact fac_12_5.symm)
  rw [show 12502 - 1 + 2500 = 15001 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_12_7 : (17501).factorial % M_12 = 3358153665578729911776145710487734629631410 := by
  have h := congrArg Prod.snd pass_12_c6
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_12 M_12_gt 2500 15002 1174406428001890379067072374276875235410968 (by omega)
    (by rw [show 15002 - 1 = 15001 by rfl]; exact fac_12_6.symm)
  rw [show 15002 - 1 + 2500 = 17501 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_12_8 : (20001).factorial % M_12 = 4403719004213475486399150691341418164568595 := by
  have h := congrArg Prod.snd pass_12_c7
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_12 M_12_gt 2500 17502 3358153665578729911776145710487734629631410 (by omega)
    (by rw [show 17502 - 1 = 17501 by rfl]; exact fac_12_7.symm)
  rw [show 17502 - 1 + 2500 = 20001 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_12_9 : (22501).factorial % M_12 = 4201462718011155141731780466660773486628854 := by
  have h := congrArg Prod.snd pass_12_c8
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_12 M_12_gt 2500 20002 4403719004213475486399150691341418164568595 (by omega)
    (by rw [show 20002 - 1 = 20001 by rfl]; exact fac_12_8.symm)
  rw [show 20002 - 1 + 2500 = 22501 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_12_10 : (25001).factorial % M_12 = 4022267622899222837411994034432175735423416 := by
  have h := congrArg Prod.snd pass_12_c9
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_12 M_12_gt 2500 22502 4201462718011155141731780466660773486628854 (by omega)
    (by rw [show 22502 - 1 = 22501 by rfl]; exact fac_12_9.symm)
  rw [show 22502 - 1 + 2500 = 25001 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_12_11 : (27501).factorial % M_12 = 3627858514215078270376353766916447774312585 := by
  have h := congrArg Prod.snd pass_12_c10
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_12 M_12_gt 2500 25002 4022267622899222837411994034432175735423416 (by omega)
    (by rw [show 25002 - 1 = 25001 by rfl]; exact fac_12_10.symm)
  rw [show 25002 - 1 + 2500 = 27501 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_12_12 : (30001).factorial % M_12 = 3665106261086154282634948360254809208435209 := by
  have h := congrArg Prod.snd pass_12_c11
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_12 M_12_gt 2500 27502 3627858514215078270376353766916447774312585 (by omega)
    (by rw [show 27502 - 1 = 27501 by rfl]; exact fac_12_11.symm)
  rw [show 27502 - 1 + 2500 = 30001 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_12_13 : (32501).factorial % M_12 = 1117819173745358175169187814161543089712107 := by
  have h := congrArg Prod.snd pass_12_c12
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_12 M_12_gt 2500 30002 3665106261086154282634948360254809208435209 (by omega)
    (by rw [show 30002 - 1 = 30001 by rfl]; exact fac_12_12.symm)
  rw [show 30002 - 1 + 2500 = 32501 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_12_14 : (35001).factorial % M_12 = 2980084458396311286281006839733884587052116 := by
  have h := congrArg Prod.snd pass_12_c13
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_12 M_12_gt 2500 32502 1117819173745358175169187814161543089712107 (by omega)
    (by rw [show 32502 - 1 = 32501 by rfl]; exact fac_12_13.symm)
  rw [show 32502 - 1 + 2500 = 35001 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_12_15 : (37501).factorial % M_12 = 3067731299738190360425988172596020846582843 := by
  have h := congrArg Prod.snd pass_12_c14
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_12 M_12_gt 2500 35002 2980084458396311286281006839733884587052116 (by omega)
    (by rw [show 35002 - 1 = 35001 by rfl]; exact fac_12_14.symm)
  rw [show 35002 - 1 + 2500 = 37501 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_12_16 : (40001).factorial % M_12 = 910471714082304959480071486076282556298845 := by
  have h := congrArg Prod.snd pass_12_c15
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_12 M_12_gt 2500 37502 3067731299738190360425988172596020846582843 (by omega)
    (by rw [show 37502 - 1 = 37501 by rfl]; exact fac_12_15.symm)
  rw [show 37502 - 1 + 2500 = 40001 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_12_17 : (42501).factorial % M_12 = 2105495263632964788502393674486488057388175 := by
  have h := congrArg Prod.snd pass_12_c16
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_12 M_12_gt 2500 40002 910471714082304959480071486076282556298845 (by omega)
    (by rw [show 40002 - 1 = 40001 by rfl]; exact fac_12_16.symm)
  rw [show 40002 - 1 + 2500 = 42501 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_12_18 : (45001).factorial % M_12 = 1211006431033605552862913397771634428478601 := by
  have h := congrArg Prod.snd pass_12_c17
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_12 M_12_gt 2500 42502 2105495263632964788502393674486488057388175 (by omega)
    (by rw [show 42502 - 1 = 42501 by rfl]; exact fac_12_17.symm)
  rw [show 42502 - 1 + 2500 = 45001 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_12_19 : (47501).factorial % M_12 = 1492928986369644361216522763047491496177842 := by
  have h := congrArg Prod.snd pass_12_c18
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_12 M_12_gt 2500 45002 1211006431033605552862913397771634428478601 (by omega)
    (by rw [show 45002 - 1 = 45001 by rfl]; exact fac_12_18.symm)
  rw [show 45002 - 1 + 2500 = 47501 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_12_20 : (50001).factorial % M_12 = 4228898829332558439788102791212650757551702 := by
  have h := congrArg Prod.snd pass_12_c19
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_12 M_12_gt 2500 47502 1492928986369644361216522763047491496177842 (by omega)
    (by rw [show 47502 - 1 = 47501 by rfl]; exact fac_12_19.symm)
  rw [show 47502 - 1 + 2500 = 50001 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_12_21 : (52501).factorial % M_12 = 1342695054335322094304829429094657177778215 := by
  have h := congrArg Prod.snd pass_12_c20
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_12 M_12_gt 2500 50002 4228898829332558439788102791212650757551702 (by omega)
    (by rw [show 50002 - 1 = 50001 by rfl]; exact fac_12_20.symm)
  rw [show 50002 - 1 + 2500 = 52501 by rfl] at hf
  exact hf.symm.trans h

private lemma solve_k12 {A B : ℕ} (hA2 : 2 ≤ A) (hA_le : A ≤ 55000) (hAB : A ≤ B)
    (hEq : A.factorial = ∏ i ∈ Finset.range 12, (B + 1 + i)) : False := by
  have hmem : A ∈ ([12, 13] : List ℕ) := by
    by_cases h0 : A < 2502
    · have hc := congrArg Prod.fst pass_12_c0
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_12 M_12_gt ps_12 12 ps_12_cov 2500 2 1 [] A B (by omega) (by rw [show 2 - 1 = 1 by rfl]; exact fac_12_0.symm) (by omega) h0 hEq
      simpa [hc] using hm
    by_cases h1 : A < 5002
    · have hc := congrArg Prod.fst pass_12_c1
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_12 M_12_gt ps_12 12 ps_12_cov 2500 2502 2352116854840860654548957955421038785893112 [] A B (by omega) (by rw [show 2502 - 1 = 2501 by rfl]; exact fac_12_1.symm) (by omega) h1 hEq
      simp [hc] at hm
    by_cases h2 : A < 7502
    · have hc := congrArg Prod.fst pass_12_c2
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_12 M_12_gt ps_12 12 ps_12_cov 2500 5002 2855373354223291858559003502551574752487157 [] A B (by omega) (by rw [show 5002 - 1 = 5001 by rfl]; exact fac_12_2.symm) (by omega) h2 hEq
      simp [hc] at hm
    by_cases h3 : A < 10002
    · have hc := congrArg Prod.fst pass_12_c3
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_12 M_12_gt ps_12 12 ps_12_cov 2500 7502 13352408705736692634422436029749788661321 [] A B (by omega) (by rw [show 7502 - 1 = 7501 by rfl]; exact fac_12_3.symm) (by omega) h3 hEq
      simp [hc] at hm
    by_cases h4 : A < 12502
    · have hc := congrArg Prod.fst pass_12_c4
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_12 M_12_gt ps_12 12 ps_12_cov 2500 10002 1676922767478123042315602530410945675804457 [] A B (by omega) (by rw [show 10002 - 1 = 10001 by rfl]; exact fac_12_4.symm) (by omega) h4 hEq
      simp [hc] at hm
    by_cases h5 : A < 15002
    · have hc := congrArg Prod.fst pass_12_c5
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_12 M_12_gt ps_12 12 ps_12_cov 2500 12502 301327050532084988839674929376319934301427 [] A B (by omega) (by rw [show 12502 - 1 = 12501 by rfl]; exact fac_12_5.symm) (by omega) h5 hEq
      simp [hc] at hm
    by_cases h6 : A < 17502
    · have hc := congrArg Prod.fst pass_12_c6
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_12 M_12_gt ps_12 12 ps_12_cov 2500 15002 1174406428001890379067072374276875235410968 [] A B (by omega) (by rw [show 15002 - 1 = 15001 by rfl]; exact fac_12_6.symm) (by omega) h6 hEq
      simp [hc] at hm
    by_cases h7 : A < 20002
    · have hc := congrArg Prod.fst pass_12_c7
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_12 M_12_gt ps_12 12 ps_12_cov 2500 17502 3358153665578729911776145710487734629631410 [] A B (by omega) (by rw [show 17502 - 1 = 17501 by rfl]; exact fac_12_7.symm) (by omega) h7 hEq
      simp [hc] at hm
    by_cases h8 : A < 22502
    · have hc := congrArg Prod.fst pass_12_c8
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_12 M_12_gt ps_12 12 ps_12_cov 2500 20002 4403719004213475486399150691341418164568595 [] A B (by omega) (by rw [show 20002 - 1 = 20001 by rfl]; exact fac_12_8.symm) (by omega) h8 hEq
      simp [hc] at hm
    by_cases h9 : A < 25002
    · have hc := congrArg Prod.fst pass_12_c9
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_12 M_12_gt ps_12 12 ps_12_cov 2500 22502 4201462718011155141731780466660773486628854 [] A B (by omega) (by rw [show 22502 - 1 = 22501 by rfl]; exact fac_12_9.symm) (by omega) h9 hEq
      simp [hc] at hm
    by_cases h10 : A < 27502
    · have hc := congrArg Prod.fst pass_12_c10
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_12 M_12_gt ps_12 12 ps_12_cov 2500 25002 4022267622899222837411994034432175735423416 [] A B (by omega) (by rw [show 25002 - 1 = 25001 by rfl]; exact fac_12_10.symm) (by omega) h10 hEq
      simp [hc] at hm
    by_cases h11 : A < 30002
    · have hc := congrArg Prod.fst pass_12_c11
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_12 M_12_gt ps_12 12 ps_12_cov 2500 27502 3627858514215078270376353766916447774312585 [] A B (by omega) (by rw [show 27502 - 1 = 27501 by rfl]; exact fac_12_11.symm) (by omega) h11 hEq
      simp [hc] at hm
    by_cases h12 : A < 32502
    · have hc := congrArg Prod.fst pass_12_c12
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_12 M_12_gt ps_12 12 ps_12_cov 2500 30002 3665106261086154282634948360254809208435209 [] A B (by omega) (by rw [show 30002 - 1 = 30001 by rfl]; exact fac_12_12.symm) (by omega) h12 hEq
      simp [hc] at hm
    by_cases h13 : A < 35002
    · have hc := congrArg Prod.fst pass_12_c13
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_12 M_12_gt ps_12 12 ps_12_cov 2500 32502 1117819173745358175169187814161543089712107 [] A B (by omega) (by rw [show 32502 - 1 = 32501 by rfl]; exact fac_12_13.symm) (by omega) h13 hEq
      simp [hc] at hm
    by_cases h14 : A < 37502
    · have hc := congrArg Prod.fst pass_12_c14
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_12 M_12_gt ps_12 12 ps_12_cov 2500 35002 2980084458396311286281006839733884587052116 [] A B (by omega) (by rw [show 35002 - 1 = 35001 by rfl]; exact fac_12_14.symm) (by omega) h14 hEq
      simp [hc] at hm
    by_cases h15 : A < 40002
    · have hc := congrArg Prod.fst pass_12_c15
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_12 M_12_gt ps_12 12 ps_12_cov 2500 37502 3067731299738190360425988172596020846582843 [] A B (by omega) (by rw [show 37502 - 1 = 37501 by rfl]; exact fac_12_15.symm) (by omega) h15 hEq
      simp [hc] at hm
    by_cases h16 : A < 42502
    · have hc := congrArg Prod.fst pass_12_c16
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_12 M_12_gt ps_12 12 ps_12_cov 2500 40002 910471714082304959480071486076282556298845 [] A B (by omega) (by rw [show 40002 - 1 = 40001 by rfl]; exact fac_12_16.symm) (by omega) h16 hEq
      simp [hc] at hm
    by_cases h17 : A < 45002
    · have hc := congrArg Prod.fst pass_12_c17
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_12 M_12_gt ps_12 12 ps_12_cov 2500 42502 2105495263632964788502393674486488057388175 [] A B (by omega) (by rw [show 42502 - 1 = 42501 by rfl]; exact fac_12_17.symm) (by omega) h17 hEq
      simp [hc] at hm
    by_cases h18 : A < 47502
    · have hc := congrArg Prod.fst pass_12_c18
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_12 M_12_gt ps_12 12 ps_12_cov 2500 45002 1211006431033605552862913397771634428478601 [] A B (by omega) (by rw [show 45002 - 1 = 45001 by rfl]; exact fac_12_18.symm) (by omega) h18 hEq
      simp [hc] at hm
    by_cases h19 : A < 50002
    · have hc := congrArg Prod.fst pass_12_c19
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_12 M_12_gt ps_12 12 ps_12_cov 2500 47502 1492928986369644361216522763047491496177842 [] A B (by omega) (by rw [show 47502 - 1 = 47501 by rfl]; exact fac_12_19.symm) (by omega) h19 hEq
      simp [hc] at hm
    by_cases h20 : A < 52502
    · have hc := congrArg Prod.fst pass_12_c20
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_12 M_12_gt ps_12 12 ps_12_cov 2500 50002 4228898829332558439788102791212650757551702 [] A B (by omega) (by rw [show 50002 - 1 = 50001 by rfl]; exact fac_12_20.symm) (by omega) h20 hEq
      simp [hc] at hm
    have hc := congrArg Prod.fst pass_12_c21
    rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
    have hm := filterLeafPassMulti_mem M_12 M_12_gt ps_12 12 ps_12_cov 2499 52502 1342695054335322094304829429094657177778215 [] A B (by omega) (by rw [show 52502 - 1 = 52501 by rfl]; exact fac_12_21.symm) (by omega) (by omega) hEq
    simp [hc] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  have hlt : A.factorial < ∏ i ∈ Finset.range 12, (A + 1 + i) := by rcases hmem with rfl | rfl <;> decide
  have hge : ∏ i ∈ Finset.range 12, (A + 1 + i) ≤ A.factorial := by
    rw [hEq]
    exact Finset.prod_le_prod' fun i _ => by omega
  omega

private lemma cov_15_00 : allCover leaf_15_00 15 55021 4 55021 0 = true := by
  have hcov : allCoverOdd leaf_15_00 15 55021 4 27504 0 = true := by
    have h0 := leaf_15_00_c0
    have h1 : allCoverOdd leaf_15_00 15 55021 4 8000 0 = true := by rw [show 8000 = 4000 + 4000 by rfl, allCoverOdd_add]; simp [h0, leaf_15_00_c1]
    have h2 : allCoverOdd leaf_15_00 15 55021 4 12000 0 = true := by rw [show 12000 = 8000 + 4000 by rfl, allCoverOdd_add]; simp [h1, leaf_15_00_c2]
    have h3 : allCoverOdd leaf_15_00 15 55021 4 16000 0 = true := by rw [show 16000 = 12000 + 4000 by rfl, allCoverOdd_add]; simp [h2, leaf_15_00_c3]
    have h4 : allCoverOdd leaf_15_00 15 55021 4 20000 0 = true := by rw [show 20000 = 16000 + 4000 by rfl, allCoverOdd_add]; simp [h3, leaf_15_00_c4]
    have h5 : allCoverOdd leaf_15_00 15 55021 4 24000 0 = true := by rw [show 24000 = 20000 + 4000 by rfl, allCoverOdd_add]; simp [h4, leaf_15_00_c5]
    have h6 : allCoverOdd leaf_15_00 15 55021 4 27504 0 = true := by rw [show 27504 = 24000 + 3504 by rfl, allCoverOdd_add]; simp [h5, leaf_15_00_c6]
    exact h6
  exact allCover_of_odd leaf_15_00 15 55021 4 (by decide) (by simp) leaf_15_00_zero hcov

private lemma cov_15_01 : allCover leaf_15_01 15 55333 4 55333 0 = true := by
  have hcov : allCoverOdd leaf_15_01 15 55333 4 27660 0 = true := by
    have h0 := leaf_15_01_c0
    have h1 : allCoverOdd leaf_15_01 15 55333 4 8000 0 = true := by rw [show 8000 = 4000 + 4000 by rfl, allCoverOdd_add]; simp [h0, leaf_15_01_c1]
    have h2 : allCoverOdd leaf_15_01 15 55333 4 12000 0 = true := by rw [show 12000 = 8000 + 4000 by rfl, allCoverOdd_add]; simp [h1, leaf_15_01_c2]
    have h3 : allCoverOdd leaf_15_01 15 55333 4 16000 0 = true := by rw [show 16000 = 12000 + 4000 by rfl, allCoverOdd_add]; simp [h2, leaf_15_01_c3]
    have h4 : allCoverOdd leaf_15_01 15 55333 4 20000 0 = true := by rw [show 20000 = 16000 + 4000 by rfl, allCoverOdd_add]; simp [h3, leaf_15_01_c4]
    have h5 : allCoverOdd leaf_15_01 15 55333 4 24000 0 = true := by rw [show 24000 = 20000 + 4000 by rfl, allCoverOdd_add]; simp [h4, leaf_15_01_c5]
    have h6 : allCoverOdd leaf_15_01 15 55333 4 27660 0 = true := by rw [show 27660 = 24000 + 3660 by rfl, allCoverOdd_add]; simp [h5, leaf_15_01_c6]
    exact h6
  exact allCover_of_odd leaf_15_01 15 55333 4 (by decide) (by simp) leaf_15_01_zero hcov

private lemma cov_15_02 : allCover leaf_15_02 15 55061 4 55061 0 = true := by
  have hcov : allCoverOdd leaf_15_02 15 55061 4 27524 0 = true := by
    have h0 := leaf_15_02_c0
    have h1 : allCoverOdd leaf_15_02 15 55061 4 8000 0 = true := by rw [show 8000 = 4000 + 4000 by rfl, allCoverOdd_add]; simp [h0, leaf_15_02_c1]
    have h2 : allCoverOdd leaf_15_02 15 55061 4 12000 0 = true := by rw [show 12000 = 8000 + 4000 by rfl, allCoverOdd_add]; simp [h1, leaf_15_02_c2]
    have h3 : allCoverOdd leaf_15_02 15 55061 4 16000 0 = true := by rw [show 16000 = 12000 + 4000 by rfl, allCoverOdd_add]; simp [h2, leaf_15_02_c3]
    have h4 : allCoverOdd leaf_15_02 15 55061 4 20000 0 = true := by rw [show 20000 = 16000 + 4000 by rfl, allCoverOdd_add]; simp [h3, leaf_15_02_c4]
    have h5 : allCoverOdd leaf_15_02 15 55061 4 24000 0 = true := by rw [show 24000 = 20000 + 4000 by rfl, allCoverOdd_add]; simp [h4, leaf_15_02_c5]
    have h6 : allCoverOdd leaf_15_02 15 55061 4 27524 0 = true := by rw [show 27524 = 24000 + 3524 by rfl, allCoverOdd_add]; simp [h5, leaf_15_02_c6]
    exact h6
  exact allCover_of_odd leaf_15_02 15 55061 4 (by decide) (by simp) leaf_15_02_zero hcov

private lemma cov_15_03 : allCover leaf_15_03 15 55331 4 55331 0 = true := by
  have hcov : allCoverOdd leaf_15_03 15 55331 4 27659 0 = true := by
    have h0 := leaf_15_03_c0
    have h1 : allCoverOdd leaf_15_03 15 55331 4 8000 0 = true := by rw [show 8000 = 4000 + 4000 by rfl, allCoverOdd_add]; simp [h0, leaf_15_03_c1]
    have h2 : allCoverOdd leaf_15_03 15 55331 4 12000 0 = true := by rw [show 12000 = 8000 + 4000 by rfl, allCoverOdd_add]; simp [h1, leaf_15_03_c2]
    have h3 : allCoverOdd leaf_15_03 15 55331 4 16000 0 = true := by rw [show 16000 = 12000 + 4000 by rfl, allCoverOdd_add]; simp [h2, leaf_15_03_c3]
    have h4 : allCoverOdd leaf_15_03 15 55331 4 20000 0 = true := by rw [show 20000 = 16000 + 4000 by rfl, allCoverOdd_add]; simp [h3, leaf_15_03_c4]
    have h5 : allCoverOdd leaf_15_03 15 55331 4 24000 0 = true := by rw [show 24000 = 20000 + 4000 by rfl, allCoverOdd_add]; simp [h4, leaf_15_03_c5]
    have h6 : allCoverOdd leaf_15_03 15 55331 4 27659 0 = true := by rw [show 27659 = 24000 + 3659 by rfl, allCoverOdd_add]; simp [h5, leaf_15_03_c6]
    exact h6
  exact allCover_of_odd leaf_15_03 15 55331 4 (by decide) (by simp) leaf_15_03_zero hcov

private lemma cov_15_04 : allCover leaf_15_04 15 55343 4 55343 0 = true := by
  have hcov : allCoverOdd leaf_15_04 15 55343 4 27665 0 = true := by
    have h0 := leaf_15_04_c0
    have h1 : allCoverOdd leaf_15_04 15 55343 4 8000 0 = true := by rw [show 8000 = 4000 + 4000 by rfl, allCoverOdd_add]; simp [h0, leaf_15_04_c1]
    have h2 : allCoverOdd leaf_15_04 15 55343 4 12000 0 = true := by rw [show 12000 = 8000 + 4000 by rfl, allCoverOdd_add]; simp [h1, leaf_15_04_c2]
    have h3 : allCoverOdd leaf_15_04 15 55343 4 16000 0 = true := by rw [show 16000 = 12000 + 4000 by rfl, allCoverOdd_add]; simp [h2, leaf_15_04_c3]
    have h4 : allCoverOdd leaf_15_04 15 55343 4 20000 0 = true := by rw [show 20000 = 16000 + 4000 by rfl, allCoverOdd_add]; simp [h3, leaf_15_04_c4]
    have h5 : allCoverOdd leaf_15_04 15 55343 4 24000 0 = true := by rw [show 24000 = 20000 + 4000 by rfl, allCoverOdd_add]; simp [h4, leaf_15_04_c5]
    have h6 : allCoverOdd leaf_15_04 15 55343 4 27665 0 = true := by rw [show 27665 = 24000 + 3665 by rfl, allCoverOdd_add]; simp [h5, leaf_15_04_c6]
    exact h6
  exact allCover_of_odd leaf_15_04 15 55343 4 (by decide) (by simp) leaf_15_04_zero hcov

private lemma cov_15_05 : allCover leaf_15_05 15 55411 4 55411 0 = true := by
  have hcov : allCoverOdd leaf_15_05 15 55411 4 27699 0 = true := by
    have h0 := leaf_15_05_c0
    have h1 : allCoverOdd leaf_15_05 15 55411 4 8000 0 = true := by rw [show 8000 = 4000 + 4000 by rfl, allCoverOdd_add]; simp [h0, leaf_15_05_c1]
    have h2 : allCoverOdd leaf_15_05 15 55411 4 12000 0 = true := by rw [show 12000 = 8000 + 4000 by rfl, allCoverOdd_add]; simp [h1, leaf_15_05_c2]
    have h3 : allCoverOdd leaf_15_05 15 55411 4 16000 0 = true := by rw [show 16000 = 12000 + 4000 by rfl, allCoverOdd_add]; simp [h2, leaf_15_05_c3]
    have h4 : allCoverOdd leaf_15_05 15 55411 4 20000 0 = true := by rw [show 20000 = 16000 + 4000 by rfl, allCoverOdd_add]; simp [h3, leaf_15_05_c4]
    have h5 : allCoverOdd leaf_15_05 15 55411 4 24000 0 = true := by rw [show 24000 = 20000 + 4000 by rfl, allCoverOdd_add]; simp [h4, leaf_15_05_c5]
    have h6 : allCoverOdd leaf_15_05 15 55411 4 27699 0 = true := by rw [show 27699 = 24000 + 3699 by rfl, allCoverOdd_add]; simp [h5, leaf_15_05_c6]
    exact h6
  exact allCover_of_odd leaf_15_05 15 55411 4 (by decide) (by simp) leaf_15_05_zero hcov

private lemma cov_15_06 : allCover leaf_15_06 15 55441 4 55441 0 = true := by
  have hcov : allCoverOdd leaf_15_06 15 55441 4 27714 0 = true := by
    have h0 := leaf_15_06_c0
    have h1 : allCoverOdd leaf_15_06 15 55441 4 8000 0 = true := by rw [show 8000 = 4000 + 4000 by rfl, allCoverOdd_add]; simp [h0, leaf_15_06_c1]
    have h2 : allCoverOdd leaf_15_06 15 55441 4 12000 0 = true := by rw [show 12000 = 8000 + 4000 by rfl, allCoverOdd_add]; simp [h1, leaf_15_06_c2]
    have h3 : allCoverOdd leaf_15_06 15 55441 4 16000 0 = true := by rw [show 16000 = 12000 + 4000 by rfl, allCoverOdd_add]; simp [h2, leaf_15_06_c3]
    have h4 : allCoverOdd leaf_15_06 15 55441 4 20000 0 = true := by rw [show 20000 = 16000 + 4000 by rfl, allCoverOdd_add]; simp [h3, leaf_15_06_c4]
    have h5 : allCoverOdd leaf_15_06 15 55441 4 24000 0 = true := by rw [show 24000 = 20000 + 4000 by rfl, allCoverOdd_add]; simp [h4, leaf_15_06_c5]
    have h6 : allCoverOdd leaf_15_06 15 55441 4 27714 0 = true := by rw [show 27714 = 24000 + 3714 by rfl, allCoverOdd_add]; simp [h5, leaf_15_06_c6]
    exact h6
  exact allCover_of_odd leaf_15_06 15 55441 4 (by decide) (by simp) leaf_15_06_zero hcov

private lemma cov_15_07 : allCover leaf_15_07 15 55439 4 55439 0 = true := by
  have hcov : allCoverOdd leaf_15_07 15 55439 4 27713 0 = true := by
    have h0 := leaf_15_07_c0
    have h1 : allCoverOdd leaf_15_07 15 55439 4 8000 0 = true := by rw [show 8000 = 4000 + 4000 by rfl, allCoverOdd_add]; simp [h0, leaf_15_07_c1]
    have h2 : allCoverOdd leaf_15_07 15 55439 4 12000 0 = true := by rw [show 12000 = 8000 + 4000 by rfl, allCoverOdd_add]; simp [h1, leaf_15_07_c2]
    have h3 : allCoverOdd leaf_15_07 15 55439 4 16000 0 = true := by rw [show 16000 = 12000 + 4000 by rfl, allCoverOdd_add]; simp [h2, leaf_15_07_c3]
    have h4 : allCoverOdd leaf_15_07 15 55439 4 20000 0 = true := by rw [show 20000 = 16000 + 4000 by rfl, allCoverOdd_add]; simp [h3, leaf_15_07_c4]
    have h5 : allCoverOdd leaf_15_07 15 55439 4 24000 0 = true := by rw [show 24000 = 20000 + 4000 by rfl, allCoverOdd_add]; simp [h4, leaf_15_07_c5]
    have h6 : allCoverOdd leaf_15_07 15 55439 4 27713 0 = true := by rw [show 27713 = 24000 + 3713 by rfl, allCoverOdd_add]; simp [h5, leaf_15_07_c6]
    exact h6
  exact allCover_of_odd leaf_15_07 15 55439 4 (by decide) (by simp) leaf_15_07_zero hcov

private lemma cov_15_08 : allCover leaf_15_08 15 55049 4 55049 0 = true := by
  have hcov : allCoverOdd leaf_15_08 15 55049 4 27518 0 = true := by
    have h0 := leaf_15_08_c0
    have h1 : allCoverOdd leaf_15_08 15 55049 4 8000 0 = true := by rw [show 8000 = 4000 + 4000 by rfl, allCoverOdd_add]; simp [h0, leaf_15_08_c1]
    have h2 : allCoverOdd leaf_15_08 15 55049 4 12000 0 = true := by rw [show 12000 = 8000 + 4000 by rfl, allCoverOdd_add]; simp [h1, leaf_15_08_c2]
    have h3 : allCoverOdd leaf_15_08 15 55049 4 16000 0 = true := by rw [show 16000 = 12000 + 4000 by rfl, allCoverOdd_add]; simp [h2, leaf_15_08_c3]
    have h4 : allCoverOdd leaf_15_08 15 55049 4 20000 0 = true := by rw [show 20000 = 16000 + 4000 by rfl, allCoverOdd_add]; simp [h3, leaf_15_08_c4]
    have h5 : allCoverOdd leaf_15_08 15 55049 4 24000 0 = true := by rw [show 24000 = 20000 + 4000 by rfl, allCoverOdd_add]; simp [h4, leaf_15_08_c5]
    have h6 : allCoverOdd leaf_15_08 15 55049 4 27518 0 = true := by rw [show 27518 = 24000 + 3518 by rfl, allCoverOdd_add]; simp [h5, leaf_15_08_c6]
    exact h6
  exact allCover_of_odd leaf_15_08 15 55049 4 (by decide) (by simp) leaf_15_08_zero hcov

private lemma cov_15_09 : allCover leaf_15_09 15 55213 4 55213 0 = true := by
  have hcov : allCoverOdd leaf_15_09 15 55213 4 27600 0 = true := by
    have h0 := leaf_15_09_c0
    have h1 : allCoverOdd leaf_15_09 15 55213 4 8000 0 = true := by rw [show 8000 = 4000 + 4000 by rfl, allCoverOdd_add]; simp [h0, leaf_15_09_c1]
    have h2 : allCoverOdd leaf_15_09 15 55213 4 12000 0 = true := by rw [show 12000 = 8000 + 4000 by rfl, allCoverOdd_add]; simp [h1, leaf_15_09_c2]
    have h3 : allCoverOdd leaf_15_09 15 55213 4 16000 0 = true := by rw [show 16000 = 12000 + 4000 by rfl, allCoverOdd_add]; simp [h2, leaf_15_09_c3]
    have h4 : allCoverOdd leaf_15_09 15 55213 4 20000 0 = true := by rw [show 20000 = 16000 + 4000 by rfl, allCoverOdd_add]; simp [h3, leaf_15_09_c4]
    have h5 : allCoverOdd leaf_15_09 15 55213 4 24000 0 = true := by rw [show 24000 = 20000 + 4000 by rfl, allCoverOdd_add]; simp [h4, leaf_15_09_c5]
    have h6 : allCoverOdd leaf_15_09 15 55213 4 27600 0 = true := by rw [show 27600 = 24000 + 3600 by rfl, allCoverOdd_add]; simp [h5, leaf_15_09_c6]
    exact h6
  exact allCover_of_odd leaf_15_09 15 55213 4 (by decide) (by simp) leaf_15_09_zero hcov

private lemma cov_15_10 : allCover leaf_15_10 15 55009 4 55009 0 = true := by
  have hcov : allCoverOdd leaf_15_10 15 55009 4 27498 0 = true := by
    have h0 := leaf_15_10_c0
    have h1 : allCoverOdd leaf_15_10 15 55009 4 8000 0 = true := by rw [show 8000 = 4000 + 4000 by rfl, allCoverOdd_add]; simp [h0, leaf_15_10_c1]
    have h2 : allCoverOdd leaf_15_10 15 55009 4 12000 0 = true := by rw [show 12000 = 8000 + 4000 by rfl, allCoverOdd_add]; simp [h1, leaf_15_10_c2]
    have h3 : allCoverOdd leaf_15_10 15 55009 4 16000 0 = true := by rw [show 16000 = 12000 + 4000 by rfl, allCoverOdd_add]; simp [h2, leaf_15_10_c3]
    have h4 : allCoverOdd leaf_15_10 15 55009 4 20000 0 = true := by rw [show 20000 = 16000 + 4000 by rfl, allCoverOdd_add]; simp [h3, leaf_15_10_c4]
    have h5 : allCoverOdd leaf_15_10 15 55009 4 24000 0 = true := by rw [show 24000 = 20000 + 4000 by rfl, allCoverOdd_add]; simp [h4, leaf_15_10_c5]
    have h6 : allCoverOdd leaf_15_10 15 55009 4 27498 0 = true := by rw [show 27498 = 24000 + 3498 by rfl, allCoverOdd_add]; simp [h5, leaf_15_10_c6]
    exact h6
  exact allCover_of_odd leaf_15_10 15 55009 4 (by decide) (by simp) leaf_15_10_zero hcov

private lemma cov_15_11 : allCover leaf_15_11 15 55663 4 55663 0 = true := by
  have hcov : allCoverOdd leaf_15_11 15 55663 4 27825 0 = true := by
    have h0 := leaf_15_11_c0
    have h1 : allCoverOdd leaf_15_11 15 55663 4 8000 0 = true := by rw [show 8000 = 4000 + 4000 by rfl, allCoverOdd_add]; simp [h0, leaf_15_11_c1]
    have h2 : allCoverOdd leaf_15_11 15 55663 4 12000 0 = true := by rw [show 12000 = 8000 + 4000 by rfl, allCoverOdd_add]; simp [h1, leaf_15_11_c2]
    have h3 : allCoverOdd leaf_15_11 15 55663 4 16000 0 = true := by rw [show 16000 = 12000 + 4000 by rfl, allCoverOdd_add]; simp [h2, leaf_15_11_c3]
    have h4 : allCoverOdd leaf_15_11 15 55663 4 20000 0 = true := by rw [show 20000 = 16000 + 4000 by rfl, allCoverOdd_add]; simp [h3, leaf_15_11_c4]
    have h5 : allCoverOdd leaf_15_11 15 55663 4 24000 0 = true := by rw [show 24000 = 20000 + 4000 by rfl, allCoverOdd_add]; simp [h4, leaf_15_11_c5]
    have h6 : allCoverOdd leaf_15_11 15 55663 4 27825 0 = true := by rw [show 27825 = 24000 + 3825 by rfl, allCoverOdd_add]; simp [h5, leaf_15_11_c6]
    exact h6
  exact allCover_of_odd leaf_15_11 15 55663 4 (by decide) (by simp) leaf_15_11_zero hcov

private lemma cov_15_12 : allCover leaf_15_12 15 55603 4 55603 0 = true := by
  have hcov : allCoverOdd leaf_15_12 15 55603 4 27795 0 = true := by
    have h0 := leaf_15_12_c0
    have h1 : allCoverOdd leaf_15_12 15 55603 4 8000 0 = true := by rw [show 8000 = 4000 + 4000 by rfl, allCoverOdd_add]; simp [h0, leaf_15_12_c1]
    have h2 : allCoverOdd leaf_15_12 15 55603 4 12000 0 = true := by rw [show 12000 = 8000 + 4000 by rfl, allCoverOdd_add]; simp [h1, leaf_15_12_c2]
    have h3 : allCoverOdd leaf_15_12 15 55603 4 16000 0 = true := by rw [show 16000 = 12000 + 4000 by rfl, allCoverOdd_add]; simp [h2, leaf_15_12_c3]
    have h4 : allCoverOdd leaf_15_12 15 55603 4 20000 0 = true := by rw [show 20000 = 16000 + 4000 by rfl, allCoverOdd_add]; simp [h3, leaf_15_12_c4]
    have h5 : allCoverOdd leaf_15_12 15 55603 4 24000 0 = true := by rw [show 24000 = 20000 + 4000 by rfl, allCoverOdd_add]; simp [h4, leaf_15_12_c5]
    have h6 : allCoverOdd leaf_15_12 15 55603 4 27795 0 = true := by rw [show 27795 = 24000 + 3795 by rfl, allCoverOdd_add]; simp [h5, leaf_15_12_c6]
    exact h6
  exact allCover_of_odd leaf_15_12 15 55603 4 (by decide) (by simp) leaf_15_12_zero hcov

private lemma cov_15_13 : allCover leaf_15_13 15 55259 4 55259 0 = true := by
  have hcov : allCoverOdd leaf_15_13 15 55259 4 27623 0 = true := by
    have h0 := leaf_15_13_c0
    have h1 : allCoverOdd leaf_15_13 15 55259 4 8000 0 = true := by rw [show 8000 = 4000 + 4000 by rfl, allCoverOdd_add]; simp [h0, leaf_15_13_c1]
    have h2 : allCoverOdd leaf_15_13 15 55259 4 12000 0 = true := by rw [show 12000 = 8000 + 4000 by rfl, allCoverOdd_add]; simp [h1, leaf_15_13_c2]
    have h3 : allCoverOdd leaf_15_13 15 55259 4 16000 0 = true := by rw [show 16000 = 12000 + 4000 by rfl, allCoverOdd_add]; simp [h2, leaf_15_13_c3]
    have h4 : allCoverOdd leaf_15_13 15 55259 4 20000 0 = true := by rw [show 20000 = 16000 + 4000 by rfl, allCoverOdd_add]; simp [h3, leaf_15_13_c4]
    have h5 : allCoverOdd leaf_15_13 15 55259 4 24000 0 = true := by rw [show 24000 = 20000 + 4000 by rfl, allCoverOdd_add]; simp [h4, leaf_15_13_c5]
    have h6 : allCoverOdd leaf_15_13 15 55259 4 27623 0 = true := by rw [show 27623 = 24000 + 3623 by rfl, allCoverOdd_add]; simp [h5, leaf_15_13_c6]
    exact h6
  exact allCover_of_odd leaf_15_13 15 55259 4 (by decide) (by simp) leaf_15_13_zero hcov

private lemma cov_15_14 : allCover leaf_15_14 15 55057 4 55057 0 = true := by
  have hcov : allCoverOdd leaf_15_14 15 55057 4 27522 0 = true := by
    have h0 := leaf_15_14_c0
    have h1 : allCoverOdd leaf_15_14 15 55057 4 8000 0 = true := by rw [show 8000 = 4000 + 4000 by rfl, allCoverOdd_add]; simp [h0, leaf_15_14_c1]
    have h2 : allCoverOdd leaf_15_14 15 55057 4 12000 0 = true := by rw [show 12000 = 8000 + 4000 by rfl, allCoverOdd_add]; simp [h1, leaf_15_14_c2]
    have h3 : allCoverOdd leaf_15_14 15 55057 4 16000 0 = true := by rw [show 16000 = 12000 + 4000 by rfl, allCoverOdd_add]; simp [h2, leaf_15_14_c3]
    have h4 : allCoverOdd leaf_15_14 15 55057 4 20000 0 = true := by rw [show 20000 = 16000 + 4000 by rfl, allCoverOdd_add]; simp [h3, leaf_15_14_c4]
    have h5 : allCoverOdd leaf_15_14 15 55057 4 24000 0 = true := by rw [show 24000 = 20000 + 4000 by rfl, allCoverOdd_add]; simp [h4, leaf_15_14_c5]
    have h6 : allCoverOdd leaf_15_14 15 55057 4 27522 0 = true := by rw [show 27522 = 24000 + 3522 by rfl, allCoverOdd_add]; simp [h5, leaf_15_14_c6]
    exact h6
  exact allCover_of_odd leaf_15_14 15 55057 4 (by decide) (by simp) leaf_15_14_zero hcov

private lemma cov_15_15 : allCover leaf_15_15 15 55633 4 55633 0 = true := by
  have hcov : allCoverOdd leaf_15_15 15 55633 4 27810 0 = true := by
    have h0 := leaf_15_15_c0
    have h1 : allCoverOdd leaf_15_15 15 55633 4 8000 0 = true := by rw [show 8000 = 4000 + 4000 by rfl, allCoverOdd_add]; simp [h0, leaf_15_15_c1]
    have h2 : allCoverOdd leaf_15_15 15 55633 4 12000 0 = true := by rw [show 12000 = 8000 + 4000 by rfl, allCoverOdd_add]; simp [h1, leaf_15_15_c2]
    have h3 : allCoverOdd leaf_15_15 15 55633 4 16000 0 = true := by rw [show 16000 = 12000 + 4000 by rfl, allCoverOdd_add]; simp [h2, leaf_15_15_c3]
    have h4 : allCoverOdd leaf_15_15 15 55633 4 20000 0 = true := by rw [show 20000 = 16000 + 4000 by rfl, allCoverOdd_add]; simp [h3, leaf_15_15_c4]
    have h5 : allCoverOdd leaf_15_15 15 55633 4 24000 0 = true := by rw [show 24000 = 20000 + 4000 by rfl, allCoverOdd_add]; simp [h4, leaf_15_15_c5]
    have h6 : allCoverOdd leaf_15_15 15 55633 4 27810 0 = true := by rw [show 27810 = 24000 + 3810 by rfl, allCoverOdd_add]; simp [h5, leaf_15_15_c6]
    exact h6
  exact allCover_of_odd leaf_15_15 15 55633 4 (by decide) (by simp) leaf_15_15_zero hcov

private lemma cov_15_16 : allCover leaf_15_16 15 55381 4 55381 0 = true := by
  have hcov : allCoverOdd leaf_15_16 15 55381 4 27684 0 = true := by
    have h0 := leaf_15_16_c0
    have h1 : allCoverOdd leaf_15_16 15 55381 4 8000 0 = true := by rw [show 8000 = 4000 + 4000 by rfl, allCoverOdd_add]; simp [h0, leaf_15_16_c1]
    have h2 : allCoverOdd leaf_15_16 15 55381 4 12000 0 = true := by rw [show 12000 = 8000 + 4000 by rfl, allCoverOdd_add]; simp [h1, leaf_15_16_c2]
    have h3 : allCoverOdd leaf_15_16 15 55381 4 16000 0 = true := by rw [show 16000 = 12000 + 4000 by rfl, allCoverOdd_add]; simp [h2, leaf_15_16_c3]
    have h4 : allCoverOdd leaf_15_16 15 55381 4 20000 0 = true := by rw [show 20000 = 16000 + 4000 by rfl, allCoverOdd_add]; simp [h3, leaf_15_16_c4]
    have h5 : allCoverOdd leaf_15_16 15 55381 4 24000 0 = true := by rw [show 24000 = 20000 + 4000 by rfl, allCoverOdd_add]; simp [h4, leaf_15_16_c5]
    have h6 : allCoverOdd leaf_15_16 15 55381 4 27684 0 = true := by rw [show 27684 = 24000 + 3684 by rfl, allCoverOdd_add]; simp [h5, leaf_15_16_c6]
    exact h6
  exact allCover_of_odd leaf_15_16 15 55381 4 (by decide) (by simp) leaf_15_16_zero hcov

private lemma cov_15_17 : allCover leaf_15_17 15 55399 4 55399 0 = true := by
  have hcov : allCoverOdd leaf_15_17 15 55399 4 27693 0 = true := by
    have h0 := leaf_15_17_c0
    have h1 : allCoverOdd leaf_15_17 15 55399 4 8000 0 = true := by rw [show 8000 = 4000 + 4000 by rfl, allCoverOdd_add]; simp [h0, leaf_15_17_c1]
    have h2 : allCoverOdd leaf_15_17 15 55399 4 12000 0 = true := by rw [show 12000 = 8000 + 4000 by rfl, allCoverOdd_add]; simp [h1, leaf_15_17_c2]
    have h3 : allCoverOdd leaf_15_17 15 55399 4 16000 0 = true := by rw [show 16000 = 12000 + 4000 by rfl, allCoverOdd_add]; simp [h2, leaf_15_17_c3]
    have h4 : allCoverOdd leaf_15_17 15 55399 4 20000 0 = true := by rw [show 20000 = 16000 + 4000 by rfl, allCoverOdd_add]; simp [h3, leaf_15_17_c4]
    have h5 : allCoverOdd leaf_15_17 15 55399 4 24000 0 = true := by rw [show 24000 = 20000 + 4000 by rfl, allCoverOdd_add]; simp [h4, leaf_15_17_c5]
    have h6 : allCoverOdd leaf_15_17 15 55399 4 27693 0 = true := by rw [show 27693 = 24000 + 3693 by rfl, allCoverOdd_add]; simp [h5, leaf_15_17_c6]
    exact h6
  exact allCover_of_odd leaf_15_17 15 55399 4 (by decide) (by simp) leaf_15_17_zero hcov

private lemma cov_15_18 : allCover leaf_15_18 15 55073 4 55073 0 = true := by
  have hcov : allCoverOdd leaf_15_18 15 55073 4 27530 0 = true := by
    have h0 := leaf_15_18_c0
    have h1 : allCoverOdd leaf_15_18 15 55073 4 8000 0 = true := by rw [show 8000 = 4000 + 4000 by rfl, allCoverOdd_add]; simp [h0, leaf_15_18_c1]
    have h2 : allCoverOdd leaf_15_18 15 55073 4 12000 0 = true := by rw [show 12000 = 8000 + 4000 by rfl, allCoverOdd_add]; simp [h1, leaf_15_18_c2]
    have h3 : allCoverOdd leaf_15_18 15 55073 4 16000 0 = true := by rw [show 16000 = 12000 + 4000 by rfl, allCoverOdd_add]; simp [h2, leaf_15_18_c3]
    have h4 : allCoverOdd leaf_15_18 15 55073 4 20000 0 = true := by rw [show 20000 = 16000 + 4000 by rfl, allCoverOdd_add]; simp [h3, leaf_15_18_c4]
    have h5 : allCoverOdd leaf_15_18 15 55073 4 24000 0 = true := by rw [show 24000 = 20000 + 4000 by rfl, allCoverOdd_add]; simp [h4, leaf_15_18_c5]
    have h6 : allCoverOdd leaf_15_18 15 55073 4 27530 0 = true := by rw [show 27530 = 24000 + 3530 by rfl, allCoverOdd_add]; simp [h5, leaf_15_18_c6]
    exact h6
  exact allCover_of_odd leaf_15_18 15 55073 4 (by decide) (by simp) leaf_15_18_zero hcov

private lemma M_15_gt : 1 < M_15 := by decide +kernel

private lemma ps_15_dvd : ∀ x ∈ ps_15, 1 < x.1 ∧ x.1 ∣ M_15 := by decide +kernel

private lemma ps_15_cov : ∀ x ∈ ps_15, 1 < x.1 ∧ x.1 ∣ M_15 ∧ allCover x.2.2 15 x.1 x.2.1 x.1 0 = true := by
  intro x hx
  have hd := ps_15_dvd x hx
  simp only [ps_15, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨hd.1, hd.2, cov_15_00⟩
  · exact ⟨hd.1, hd.2, cov_15_01⟩
  · exact ⟨hd.1, hd.2, cov_15_02⟩
  · exact ⟨hd.1, hd.2, cov_15_03⟩
  · exact ⟨hd.1, hd.2, cov_15_04⟩
  · exact ⟨hd.1, hd.2, cov_15_05⟩
  · exact ⟨hd.1, hd.2, cov_15_06⟩
  · exact ⟨hd.1, hd.2, cov_15_07⟩
  · exact ⟨hd.1, hd.2, cov_15_08⟩
  · exact ⟨hd.1, hd.2, cov_15_09⟩
  · exact ⟨hd.1, hd.2, cov_15_10⟩
  · exact ⟨hd.1, hd.2, cov_15_11⟩
  · exact ⟨hd.1, hd.2, cov_15_12⟩
  · exact ⟨hd.1, hd.2, cov_15_13⟩
  · exact ⟨hd.1, hd.2, cov_15_14⟩
  · exact ⟨hd.1, hd.2, cov_15_15⟩
  · exact ⟨hd.1, hd.2, cov_15_16⟩
  · exact ⟨hd.1, hd.2, cov_15_17⟩
  · exact ⟨hd.1, hd.2, cov_15_18⟩

private lemma fac_15_0 : (2 - 1).factorial % M_15 = 1 := by simp [Nat.mod_eq_of_lt M_15_gt]

private lemma fac_15_1 : (2501).factorial % M_15 = 579687007646595328528155262275060825480334508993016408408474203230756180665940164706569525 := by
  have h := congrArg Prod.snd pass_15_c0
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_15 M_15_gt 2500 2 1 (by omega)
    (by rw [show 2 - 1 = 1 by rfl]; exact fac_15_0.symm)
  rw [show 2 - 1 + 2500 = 2501 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_15_2 : (5001).factorial % M_15 = 700135145800597012278102093228346623673560373155593089911488389632470381770201940580128780 := by
  have h := congrArg Prod.snd pass_15_c1
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_15 M_15_gt 2500 2502 579687007646595328528155262275060825480334508993016408408474203230756180665940164706569525 (by omega)
    (by rw [show 2502 - 1 = 2501 by rfl]; exact fac_15_1.symm)
  rw [show 2502 - 1 + 2500 = 5001 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_15_3 : (7501).factorial % M_15 = 938803366718297364954604051238371556989332626090537873840221917463801292909560731826471145 := by
  have h := congrArg Prod.snd pass_15_c2
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_15 M_15_gt 2500 5002 700135145800597012278102093228346623673560373155593089911488389632470381770201940580128780 (by omega)
    (by rw [show 5002 - 1 = 5001 by rfl]; exact fac_15_2.symm)
  rw [show 5002 - 1 + 2500 = 7501 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_15_4 : (10001).factorial % M_15 = 845468521164244064926030897618370528840848598082365472810550247631440538423510772680020722 := by
  have h := congrArg Prod.snd pass_15_c3
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_15 M_15_gt 2500 7502 938803366718297364954604051238371556989332626090537873840221917463801292909560731826471145 (by omega)
    (by rw [show 7502 - 1 = 7501 by rfl]; exact fac_15_3.symm)
  rw [show 7502 - 1 + 2500 = 10001 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_15_5 : (12501).factorial % M_15 = 1099951319507805298523747797963863785140196000931216798432295362863260700289388591561376854 := by
  have h := congrArg Prod.snd pass_15_c4
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_15 M_15_gt 2500 10002 845468521164244064926030897618370528840848598082365472810550247631440538423510772680020722 (by omega)
    (by rw [show 10002 - 1 = 10001 by rfl]; exact fac_15_4.symm)
  rw [show 10002 - 1 + 2500 = 12501 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_15_6 : (15001).factorial % M_15 = 954589360189552268342227397009788000204165622207213835548777014690601509145805917123177706 := by
  have h := congrArg Prod.snd pass_15_c5
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_15 M_15_gt 2500 12502 1099951319507805298523747797963863785140196000931216798432295362863260700289388591561376854 (by omega)
    (by rw [show 12502 - 1 = 12501 by rfl]; exact fac_15_5.symm)
  rw [show 12502 - 1 + 2500 = 15001 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_15_7 : (17501).factorial % M_15 = 615015771860890306966142722220587937776058573303026946624368134906002630360562629694247682 := by
  have h := congrArg Prod.snd pass_15_c6
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_15 M_15_gt 2500 15002 954589360189552268342227397009788000204165622207213835548777014690601509145805917123177706 (by omega)
    (by rw [show 15002 - 1 = 15001 by rfl]; exact fac_15_6.symm)
  rw [show 15002 - 1 + 2500 = 17501 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_15_8 : (20001).factorial % M_15 = 568876794955919326291675851611627759346186920067142665529262868497365443315384391965580535 := by
  have h := congrArg Prod.snd pass_15_c7
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_15 M_15_gt 2500 17502 615015771860890306966142722220587937776058573303026946624368134906002630360562629694247682 (by omega)
    (by rw [show 17502 - 1 = 17501 by rfl]; exact fac_15_7.symm)
  rw [show 17502 - 1 + 2500 = 20001 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_15_9 : (22501).factorial % M_15 = 1137890276488147185778887152014461534172324646482627074283625472773466839388670713148936239 := by
  have h := congrArg Prod.snd pass_15_c8
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_15 M_15_gt 2500 20002 568876794955919326291675851611627759346186920067142665529262868497365443315384391965580535 (by omega)
    (by rw [show 20002 - 1 = 20001 by rfl]; exact fac_15_8.symm)
  rw [show 20002 - 1 + 2500 = 22501 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_15_10 : (25001).factorial % M_15 = 836687288044972172896555726545541307083222322098969931473386184493537247424182355254286616 := by
  have h := congrArg Prod.snd pass_15_c9
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_15 M_15_gt 2500 22502 1137890276488147185778887152014461534172324646482627074283625472773466839388670713148936239 (by omega)
    (by rw [show 22502 - 1 = 22501 by rfl]; exact fac_15_9.symm)
  rw [show 22502 - 1 + 2500 = 25001 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_15_11 : (27501).factorial % M_15 = 569040162666565058664059071493459029066473401661184977138042107151365364779844278347915211 := by
  have h := congrArg Prod.snd pass_15_c10
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_15 M_15_gt 2500 25002 836687288044972172896555726545541307083222322098969931473386184493537247424182355254286616 (by omega)
    (by rw [show 25002 - 1 = 25001 by rfl]; exact fac_15_10.symm)
  rw [show 25002 - 1 + 2500 = 27501 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_15_12 : (30001).factorial % M_15 = 196961550933539352719042869394217360713885733542481271153180075267317116046311158738523753 := by
  have h := congrArg Prod.snd pass_15_c11
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_15 M_15_gt 2500 27502 569040162666565058664059071493459029066473401661184977138042107151365364779844278347915211 (by omega)
    (by rw [show 27502 - 1 = 27501 by rfl]; exact fac_15_11.symm)
  rw [show 27502 - 1 + 2500 = 30001 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_15_13 : (32501).factorial % M_15 = 96500621245072425352023041264913807132626344798370351826786340767090743975759814601541638 := by
  have h := congrArg Prod.snd pass_15_c12
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_15 M_15_gt 2500 30002 196961550933539352719042869394217360713885733542481271153180075267317116046311158738523753 (by omega)
    (by rw [show 30002 - 1 = 30001 by rfl]; exact fac_15_12.symm)
  rw [show 30002 - 1 + 2500 = 32501 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_15_14 : (35001).factorial % M_15 = 207577952372097442209416463784933141595361706889178387547682465817454734779529859750822415 := by
  have h := congrArg Prod.snd pass_15_c13
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_15 M_15_gt 2500 32502 96500621245072425352023041264913807132626344798370351826786340767090743975759814601541638 (by omega)
    (by rw [show 32502 - 1 = 32501 by rfl]; exact fac_15_13.symm)
  rw [show 32502 - 1 + 2500 = 35001 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_15_15 : (37501).factorial % M_15 = 1232167102953231922772222754609335385131501208161972985260358294470616048164979382307916481 := by
  have h := congrArg Prod.snd pass_15_c14
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_15 M_15_gt 2500 35002 207577952372097442209416463784933141595361706889178387547682465817454734779529859750822415 (by omega)
    (by rw [show 35002 - 1 = 35001 by rfl]; exact fac_15_14.symm)
  rw [show 35002 - 1 + 2500 = 37501 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_15_16 : (40001).factorial % M_15 = 504889571273481100366380831717054236288163445386302599760771820014685749090233046118858154 := by
  have h := congrArg Prod.snd pass_15_c15
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_15 M_15_gt 2500 37502 1232167102953231922772222754609335385131501208161972985260358294470616048164979382307916481 (by omega)
    (by rw [show 37502 - 1 = 37501 by rfl]; exact fac_15_15.symm)
  rw [show 37502 - 1 + 2500 = 40001 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_15_17 : (42501).factorial % M_15 = 423055327710464880252187429187509584536969496764619470809507093180265414058584492611940305 := by
  have h := congrArg Prod.snd pass_15_c16
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_15 M_15_gt 2500 40002 504889571273481100366380831717054236288163445386302599760771820014685749090233046118858154 (by omega)
    (by rw [show 40002 - 1 = 40001 by rfl]; exact fac_15_16.symm)
  rw [show 40002 - 1 + 2500 = 42501 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_15_18 : (45001).factorial % M_15 = 787179446640647265623770086459967162053277722530600684135515992781342928813885682130932630 := by
  have h := congrArg Prod.snd pass_15_c17
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_15 M_15_gt 2500 42502 423055327710464880252187429187509584536969496764619470809507093180265414058584492611940305 (by omega)
    (by rw [show 42502 - 1 = 42501 by rfl]; exact fac_15_17.symm)
  rw [show 42502 - 1 + 2500 = 45001 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_15_19 : (47501).factorial % M_15 = 849927875165803642064287925343186771527843308781862808906930703769399856957240542544453264 := by
  have h := congrArg Prod.snd pass_15_c18
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_15 M_15_gt 2500 45002 787179446640647265623770086459967162053277722530600684135515992781342928813885682130932630 (by omega)
    (by rw [show 45002 - 1 = 45001 by rfl]; exact fac_15_18.symm)
  rw [show 45002 - 1 + 2500 = 47501 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_15_20 : (50001).factorial % M_15 = 577278724821524905230150754405839311726224628116102604003186479381576191548559459348681763 := by
  have h := congrArg Prod.snd pass_15_c19
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_15 M_15_gt 2500 47502 849927875165803642064287925343186771527843308781862808906930703769399856957240542544453264 (by omega)
    (by rw [show 47502 - 1 = 47501 by rfl]; exact fac_15_19.symm)
  rw [show 47502 - 1 + 2500 = 50001 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_15_21 : (52501).factorial % M_15 = 336551135641524815127833625580259352109812326972050224643343733031132664450513508908185316 := by
  have h := congrArg Prod.snd pass_15_c20
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_15 M_15_gt 2500 50002 577278724821524905230150754405839311726224628116102604003186479381576191548559459348681763 (by omega)
    (by rw [show 50002 - 1 = 50001 by rfl]; exact fac_15_20.symm)
  rw [show 50002 - 1 + 2500 = 52501 by rfl] at hf
  exact hf.symm.trans h

private lemma solve_k15 {A B : ℕ} (hA2 : 2 ≤ A) (hA_le : A ≤ 55000) (hAB : A ≤ B)
    (hEq : A.factorial = ∏ i ∈ Finset.range 15, (B + 1 + i)) : False := by
  have hmem : A ∈ ([15, 16] : List ℕ) := by
    by_cases h0 : A < 2502
    · have hc := congrArg Prod.fst pass_15_c0
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_15 M_15_gt ps_15 15 ps_15_cov 2500 2 1 [] A B (by omega) (by rw [show 2 - 1 = 1 by rfl]; exact fac_15_0.symm) (by omega) h0 hEq
      simpa [hc] using hm
    by_cases h1 : A < 5002
    · have hc := congrArg Prod.fst pass_15_c1
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_15 M_15_gt ps_15 15 ps_15_cov 2500 2502 579687007646595328528155262275060825480334508993016408408474203230756180665940164706569525 [] A B (by omega) (by rw [show 2502 - 1 = 2501 by rfl]; exact fac_15_1.symm) (by omega) h1 hEq
      simp [hc] at hm
    by_cases h2 : A < 7502
    · have hc := congrArg Prod.fst pass_15_c2
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_15 M_15_gt ps_15 15 ps_15_cov 2500 5002 700135145800597012278102093228346623673560373155593089911488389632470381770201940580128780 [] A B (by omega) (by rw [show 5002 - 1 = 5001 by rfl]; exact fac_15_2.symm) (by omega) h2 hEq
      simp [hc] at hm
    by_cases h3 : A < 10002
    · have hc := congrArg Prod.fst pass_15_c3
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_15 M_15_gt ps_15 15 ps_15_cov 2500 7502 938803366718297364954604051238371556989332626090537873840221917463801292909560731826471145 [] A B (by omega) (by rw [show 7502 - 1 = 7501 by rfl]; exact fac_15_3.symm) (by omega) h3 hEq
      simp [hc] at hm
    by_cases h4 : A < 12502
    · have hc := congrArg Prod.fst pass_15_c4
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_15 M_15_gt ps_15 15 ps_15_cov 2500 10002 845468521164244064926030897618370528840848598082365472810550247631440538423510772680020722 [] A B (by omega) (by rw [show 10002 - 1 = 10001 by rfl]; exact fac_15_4.symm) (by omega) h4 hEq
      simp [hc] at hm
    by_cases h5 : A < 15002
    · have hc := congrArg Prod.fst pass_15_c5
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_15 M_15_gt ps_15 15 ps_15_cov 2500 12502 1099951319507805298523747797963863785140196000931216798432295362863260700289388591561376854 [] A B (by omega) (by rw [show 12502 - 1 = 12501 by rfl]; exact fac_15_5.symm) (by omega) h5 hEq
      simp [hc] at hm
    by_cases h6 : A < 17502
    · have hc := congrArg Prod.fst pass_15_c6
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_15 M_15_gt ps_15 15 ps_15_cov 2500 15002 954589360189552268342227397009788000204165622207213835548777014690601509145805917123177706 [] A B (by omega) (by rw [show 15002 - 1 = 15001 by rfl]; exact fac_15_6.symm) (by omega) h6 hEq
      simp [hc] at hm
    by_cases h7 : A < 20002
    · have hc := congrArg Prod.fst pass_15_c7
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_15 M_15_gt ps_15 15 ps_15_cov 2500 17502 615015771860890306966142722220587937776058573303026946624368134906002630360562629694247682 [] A B (by omega) (by rw [show 17502 - 1 = 17501 by rfl]; exact fac_15_7.symm) (by omega) h7 hEq
      simp [hc] at hm
    by_cases h8 : A < 22502
    · have hc := congrArg Prod.fst pass_15_c8
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_15 M_15_gt ps_15 15 ps_15_cov 2500 20002 568876794955919326291675851611627759346186920067142665529262868497365443315384391965580535 [] A B (by omega) (by rw [show 20002 - 1 = 20001 by rfl]; exact fac_15_8.symm) (by omega) h8 hEq
      simp [hc] at hm
    by_cases h9 : A < 25002
    · have hc := congrArg Prod.fst pass_15_c9
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_15 M_15_gt ps_15 15 ps_15_cov 2500 22502 1137890276488147185778887152014461534172324646482627074283625472773466839388670713148936239 [] A B (by omega) (by rw [show 22502 - 1 = 22501 by rfl]; exact fac_15_9.symm) (by omega) h9 hEq
      simp [hc] at hm
    by_cases h10 : A < 27502
    · have hc := congrArg Prod.fst pass_15_c10
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_15 M_15_gt ps_15 15 ps_15_cov 2500 25002 836687288044972172896555726545541307083222322098969931473386184493537247424182355254286616 [] A B (by omega) (by rw [show 25002 - 1 = 25001 by rfl]; exact fac_15_10.symm) (by omega) h10 hEq
      simp [hc] at hm
    by_cases h11 : A < 30002
    · have hc := congrArg Prod.fst pass_15_c11
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_15 M_15_gt ps_15 15 ps_15_cov 2500 27502 569040162666565058664059071493459029066473401661184977138042107151365364779844278347915211 [] A B (by omega) (by rw [show 27502 - 1 = 27501 by rfl]; exact fac_15_11.symm) (by omega) h11 hEq
      simp [hc] at hm
    by_cases h12 : A < 32502
    · have hc := congrArg Prod.fst pass_15_c12
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_15 M_15_gt ps_15 15 ps_15_cov 2500 30002 196961550933539352719042869394217360713885733542481271153180075267317116046311158738523753 [] A B (by omega) (by rw [show 30002 - 1 = 30001 by rfl]; exact fac_15_12.symm) (by omega) h12 hEq
      simp [hc] at hm
    by_cases h13 : A < 35002
    · have hc := congrArg Prod.fst pass_15_c13
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_15 M_15_gt ps_15 15 ps_15_cov 2500 32502 96500621245072425352023041264913807132626344798370351826786340767090743975759814601541638 [] A B (by omega) (by rw [show 32502 - 1 = 32501 by rfl]; exact fac_15_13.symm) (by omega) h13 hEq
      simp [hc] at hm
    by_cases h14 : A < 37502
    · have hc := congrArg Prod.fst pass_15_c14
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_15 M_15_gt ps_15 15 ps_15_cov 2500 35002 207577952372097442209416463784933141595361706889178387547682465817454734779529859750822415 [] A B (by omega) (by rw [show 35002 - 1 = 35001 by rfl]; exact fac_15_14.symm) (by omega) h14 hEq
      simp [hc] at hm
    by_cases h15 : A < 40002
    · have hc := congrArg Prod.fst pass_15_c15
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_15 M_15_gt ps_15 15 ps_15_cov 2500 37502 1232167102953231922772222754609335385131501208161972985260358294470616048164979382307916481 [] A B (by omega) (by rw [show 37502 - 1 = 37501 by rfl]; exact fac_15_15.symm) (by omega) h15 hEq
      simp [hc] at hm
    by_cases h16 : A < 42502
    · have hc := congrArg Prod.fst pass_15_c16
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_15 M_15_gt ps_15 15 ps_15_cov 2500 40002 504889571273481100366380831717054236288163445386302599760771820014685749090233046118858154 [] A B (by omega) (by rw [show 40002 - 1 = 40001 by rfl]; exact fac_15_16.symm) (by omega) h16 hEq
      simp [hc] at hm
    by_cases h17 : A < 45002
    · have hc := congrArg Prod.fst pass_15_c17
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_15 M_15_gt ps_15 15 ps_15_cov 2500 42502 423055327710464880252187429187509584536969496764619470809507093180265414058584492611940305 [] A B (by omega) (by rw [show 42502 - 1 = 42501 by rfl]; exact fac_15_17.symm) (by omega) h17 hEq
      simp [hc] at hm
    by_cases h18 : A < 47502
    · have hc := congrArg Prod.fst pass_15_c18
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_15 M_15_gt ps_15 15 ps_15_cov 2500 45002 787179446640647265623770086459967162053277722530600684135515992781342928813885682130932630 [] A B (by omega) (by rw [show 45002 - 1 = 45001 by rfl]; exact fac_15_18.symm) (by omega) h18 hEq
      simp [hc] at hm
    by_cases h19 : A < 50002
    · have hc := congrArg Prod.fst pass_15_c19
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_15 M_15_gt ps_15 15 ps_15_cov 2500 47502 849927875165803642064287925343186771527843308781862808906930703769399856957240542544453264 [] A B (by omega) (by rw [show 47502 - 1 = 47501 by rfl]; exact fac_15_19.symm) (by omega) h19 hEq
      simp [hc] at hm
    by_cases h20 : A < 52502
    · have hc := congrArg Prod.fst pass_15_c20
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_15 M_15_gt ps_15 15 ps_15_cov 2500 50002 577278724821524905230150754405839311726224628116102604003186479381576191548559459348681763 [] A B (by omega) (by rw [show 50002 - 1 = 50001 by rfl]; exact fac_15_20.symm) (by omega) h20 hEq
      simp [hc] at hm
    have hc := congrArg Prod.fst pass_15_c21
    rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
    have hm := filterLeafPassMulti_mem M_15 M_15_gt ps_15 15 ps_15_cov 2499 52502 336551135641524815127833625580259352109812326972050224643343733031132664450513508908185316 [] A B (by omega) (by rw [show 52502 - 1 = 52501 by rfl]; exact fac_15_21.symm) (by omega) (by omega) hEq
    simp [hc] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  have hlt : A.factorial < ∏ i ∈ Finset.range 15, (A + 1 + i) := by rcases hmem with rfl | rfl <;> decide
  have hge : ∏ i ∈ Finset.range 15, (A + 1 + i) ≤ A.factorial := by
    rw [hEq]
    exact Finset.prod_le_prod' fun i _ => by omega
  omega

lemma suranyi_mod0_le_55000 {A B k : ℕ} (hk : k ∈ [3, 6, 9, 12, 15])
    (hA2 : 2 ≤ A) (hA_le : A ≤ 55000) (hAB : A ≤ B)
    (hEq : A.factorial = ∏ i ∈ Finset.range k, (B + 1 + i)) : A = 6 ∧ B = 7 ∧ k = 3 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact ⟨(solve_k3 hA2 hA_le hAB hEq).1, (solve_k3 hA2 hA_le hAB hEq).2, rfl⟩
  · exact False.elim (solve_k6 hA2 hA_le hAB hEq)
  · exact False.elim (solve_k9 hA2 hA_le hAB hEq)
  · exact False.elim (solve_k12 hA2 hA_le hAB hEq)
  · exact False.elim (solve_k15 hA2 hA_le hAB hEq)

end SuranyiSieve
