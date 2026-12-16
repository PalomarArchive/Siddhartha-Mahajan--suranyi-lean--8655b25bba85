module

public import SuranyiProof.SieveCore
public import SuranyiProof.SieveLeaf_5_00
public import SuranyiProof.SieveLeaf_5_01
public import SuranyiProof.SieveLeaf_5_02
public import SuranyiProof.SieveLeaf_5_03
public import SuranyiProof.SieveLeaf_5_04
public import SuranyiProof.SieveLeaf_5_05
public import SuranyiProof.SieveLeaf_5_06
public import SuranyiProof.SieveLeaf_5_07
public import SuranyiProof.SieveLeaf_5_08
public import SuranyiProof.SieveLeaf_5_09
public import SuranyiProof.SieveLeaf_5_10
public import SuranyiProof.SieveLeaf_5_11
public import SuranyiProof.SieveLeaf_5_12
public import SuranyiProof.SieveLeaf_5_13
public import SuranyiProof.SieveLeaf_5_14
public import SuranyiProof.SieveLeaf_5_15
public import SuranyiProof.SieveLeaf_5_16
public import SuranyiProof.SieveLeaf_5_17
public import SuranyiProof.SieveLeaf_5_18
public import SuranyiProof.SieveLeaf_5_19
public import SuranyiProof.SievePass_5
public import SuranyiProof.SieveLeaf_8_00
public import SuranyiProof.SieveLeaf_8_01
public import SuranyiProof.SieveLeaf_8_02
public import SuranyiProof.SieveLeaf_8_03
public import SuranyiProof.SieveLeaf_8_04
public import SuranyiProof.SieveLeaf_8_05
public import SuranyiProof.SieveLeaf_8_06
public import SuranyiProof.SieveLeaf_8_07
public import SuranyiProof.SieveLeaf_8_08
public import SuranyiProof.SieveLeaf_8_09
public import SuranyiProof.SieveLeaf_8_10
public import SuranyiProof.SievePass_8
public import SuranyiProof.SieveLeaf_11_00
public import SuranyiProof.SieveLeaf_11_01
public import SuranyiProof.SieveLeaf_11_02
public import SuranyiProof.SieveLeaf_11_03
public import SuranyiProof.SieveLeaf_11_04
public import SuranyiProof.SieveLeaf_11_05
public import SuranyiProof.SieveLeaf_11_06
public import SuranyiProof.SieveLeaf_11_07
public import SuranyiProof.SieveLeaf_11_08
public import SuranyiProof.SieveLeaf_11_09
public import SuranyiProof.SieveLeaf_11_10
public import SuranyiProof.SieveLeaf_11_11
public import SuranyiProof.SieveLeaf_11_12
public import SuranyiProof.SieveLeaf_11_13
public import SuranyiProof.SieveLeaf_11_14
public import SuranyiProof.SieveLeaf_11_15
public import SuranyiProof.SieveLeaf_11_16
public import SuranyiProof.SieveLeaf_11_17
public import SuranyiProof.SieveLeaf_11_18
public import SuranyiProof.SieveLeaf_11_19
public import SuranyiProof.SievePass_11
public import SuranyiProof.SieveLeaf_14_00
public import SuranyiProof.SieveLeaf_14_01
public import SuranyiProof.SieveLeaf_14_02
public import SuranyiProof.SieveLeaf_14_03
public import SuranyiProof.SieveLeaf_14_04
public import SuranyiProof.SieveLeaf_14_05
public import SuranyiProof.SieveLeaf_14_06
public import SuranyiProof.SieveLeaf_14_07
public import SuranyiProof.SieveLeaf_14_08
public import SuranyiProof.SieveLeaf_14_09
public import SuranyiProof.SievePass_14

@[expose] public section



namespace SuranyiSieve



private lemma cov_5_00 : allCover leaf_5_00 5 112067 5 112067 0 = true := by
  have hcov : allCoverOdd leaf_5_00 5 112067 5 56032 0 = true := by
    have h0 := leaf_5_00_c0
    have h1 : allCoverOdd leaf_5_00 5 112067 5 8000 0 = true := by rw [show 8000 = 4000 + 4000 by rfl, allCoverOdd_add]; simp [h0, leaf_5_00_c1]
    have h2 : allCoverOdd leaf_5_00 5 112067 5 12000 0 = true := by rw [show 12000 = 8000 + 4000 by rfl, allCoverOdd_add]; simp [h1, leaf_5_00_c2]
    have h3 : allCoverOdd leaf_5_00 5 112067 5 16000 0 = true := by rw [show 16000 = 12000 + 4000 by rfl, allCoverOdd_add]; simp [h2, leaf_5_00_c3]
    have h4 : allCoverOdd leaf_5_00 5 112067 5 20000 0 = true := by rw [show 20000 = 16000 + 4000 by rfl, allCoverOdd_add]; simp [h3, leaf_5_00_c4]
    have h5 : allCoverOdd leaf_5_00 5 112067 5 24000 0 = true := by rw [show 24000 = 20000 + 4000 by rfl, allCoverOdd_add]; simp [h4, leaf_5_00_c5]
    have h6 : allCoverOdd leaf_5_00 5 112067 5 28000 0 = true := by rw [show 28000 = 24000 + 4000 by rfl, allCoverOdd_add]; simp [h5, leaf_5_00_c6]
    have h7 : allCoverOdd leaf_5_00 5 112067 5 32000 0 = true := by rw [show 32000 = 28000 + 4000 by rfl, allCoverOdd_add]; simp [h6, leaf_5_00_c7]
    have h8 : allCoverOdd leaf_5_00 5 112067 5 36000 0 = true := by rw [show 36000 = 32000 + 4000 by rfl, allCoverOdd_add]; simp [h7, leaf_5_00_c8]
    have h9 : allCoverOdd leaf_5_00 5 112067 5 40000 0 = true := by rw [show 40000 = 36000 + 4000 by rfl, allCoverOdd_add]; simp [h8, leaf_5_00_c9]
    have h10 : allCoverOdd leaf_5_00 5 112067 5 44000 0 = true := by rw [show 44000 = 40000 + 4000 by rfl, allCoverOdd_add]; simp [h9, leaf_5_00_c10]
    have h11 : allCoverOdd leaf_5_00 5 112067 5 48000 0 = true := by rw [show 48000 = 44000 + 4000 by rfl, allCoverOdd_add]; simp [h10, leaf_5_00_c11]
    have h12 : allCoverOdd leaf_5_00 5 112067 5 52000 0 = true := by rw [show 52000 = 48000 + 4000 by rfl, allCoverOdd_add]; simp [h11, leaf_5_00_c12]
    have h13 : allCoverOdd leaf_5_00 5 112067 5 56000 0 = true := by rw [show 56000 = 52000 + 4000 by rfl, allCoverOdd_add]; simp [h12, leaf_5_00_c13]
    have h14 : allCoverOdd leaf_5_00 5 112067 5 56032 0 = true := by rw [show 56032 = 56000 + 32 by rfl, allCoverOdd_add]; simp [h13, leaf_5_00_c14]
    exact h14
  exact allCover_of_odd leaf_5_00 5 112067 5 (by decide) (by simp) leaf_5_00_zero hcov

private lemma cov_5_01 : allCover leaf_5_01 5 112687 5 112687 0 = true := by
  have hcov : allCoverOdd leaf_5_01 5 112687 5 56342 0 = true := by
    have h0 := leaf_5_01_c0
    have h1 : allCoverOdd leaf_5_01 5 112687 5 8000 0 = true := by rw [show 8000 = 4000 + 4000 by rfl, allCoverOdd_add]; simp [h0, leaf_5_01_c1]
    have h2 : allCoverOdd leaf_5_01 5 112687 5 12000 0 = true := by rw [show 12000 = 8000 + 4000 by rfl, allCoverOdd_add]; simp [h1, leaf_5_01_c2]
    have h3 : allCoverOdd leaf_5_01 5 112687 5 16000 0 = true := by rw [show 16000 = 12000 + 4000 by rfl, allCoverOdd_add]; simp [h2, leaf_5_01_c3]
    have h4 : allCoverOdd leaf_5_01 5 112687 5 20000 0 = true := by rw [show 20000 = 16000 + 4000 by rfl, allCoverOdd_add]; simp [h3, leaf_5_01_c4]
    have h5 : allCoverOdd leaf_5_01 5 112687 5 24000 0 = true := by rw [show 24000 = 20000 + 4000 by rfl, allCoverOdd_add]; simp [h4, leaf_5_01_c5]
    have h6 : allCoverOdd leaf_5_01 5 112687 5 28000 0 = true := by rw [show 28000 = 24000 + 4000 by rfl, allCoverOdd_add]; simp [h5, leaf_5_01_c6]
    have h7 : allCoverOdd leaf_5_01 5 112687 5 32000 0 = true := by rw [show 32000 = 28000 + 4000 by rfl, allCoverOdd_add]; simp [h6, leaf_5_01_c7]
    have h8 : allCoverOdd leaf_5_01 5 112687 5 36000 0 = true := by rw [show 36000 = 32000 + 4000 by rfl, allCoverOdd_add]; simp [h7, leaf_5_01_c8]
    have h9 : allCoverOdd leaf_5_01 5 112687 5 40000 0 = true := by rw [show 40000 = 36000 + 4000 by rfl, allCoverOdd_add]; simp [h8, leaf_5_01_c9]
    have h10 : allCoverOdd leaf_5_01 5 112687 5 44000 0 = true := by rw [show 44000 = 40000 + 4000 by rfl, allCoverOdd_add]; simp [h9, leaf_5_01_c10]
    have h11 : allCoverOdd leaf_5_01 5 112687 5 48000 0 = true := by rw [show 48000 = 44000 + 4000 by rfl, allCoverOdd_add]; simp [h10, leaf_5_01_c11]
    have h12 : allCoverOdd leaf_5_01 5 112687 5 52000 0 = true := by rw [show 52000 = 48000 + 4000 by rfl, allCoverOdd_add]; simp [h11, leaf_5_01_c12]
    have h13 : allCoverOdd leaf_5_01 5 112687 5 56000 0 = true := by rw [show 56000 = 52000 + 4000 by rfl, allCoverOdd_add]; simp [h12, leaf_5_01_c13]
    have h14 : allCoverOdd leaf_5_01 5 112687 5 56342 0 = true := by rw [show 56342 = 56000 + 342 by rfl, allCoverOdd_add]; simp [h13, leaf_5_01_c14]
    exact h14
  exact allCover_of_odd leaf_5_01 5 112687 5 (by decide) (by simp) leaf_5_01_zero hcov

private lemma cov_5_02 : allCover leaf_5_02 5 112213 5 112213 0 = true := by
  have hcov : allCoverOdd leaf_5_02 5 112213 5 56105 0 = true := by
    have h0 := leaf_5_02_c0
    have h1 : allCoverOdd leaf_5_02 5 112213 5 8000 0 = true := by rw [show 8000 = 4000 + 4000 by rfl, allCoverOdd_add]; simp [h0, leaf_5_02_c1]
    have h2 : allCoverOdd leaf_5_02 5 112213 5 12000 0 = true := by rw [show 12000 = 8000 + 4000 by rfl, allCoverOdd_add]; simp [h1, leaf_5_02_c2]
    have h3 : allCoverOdd leaf_5_02 5 112213 5 16000 0 = true := by rw [show 16000 = 12000 + 4000 by rfl, allCoverOdd_add]; simp [h2, leaf_5_02_c3]
    have h4 : allCoverOdd leaf_5_02 5 112213 5 20000 0 = true := by rw [show 20000 = 16000 + 4000 by rfl, allCoverOdd_add]; simp [h3, leaf_5_02_c4]
    have h5 : allCoverOdd leaf_5_02 5 112213 5 24000 0 = true := by rw [show 24000 = 20000 + 4000 by rfl, allCoverOdd_add]; simp [h4, leaf_5_02_c5]
    have h6 : allCoverOdd leaf_5_02 5 112213 5 28000 0 = true := by rw [show 28000 = 24000 + 4000 by rfl, allCoverOdd_add]; simp [h5, leaf_5_02_c6]
    have h7 : allCoverOdd leaf_5_02 5 112213 5 32000 0 = true := by rw [show 32000 = 28000 + 4000 by rfl, allCoverOdd_add]; simp [h6, leaf_5_02_c7]
    have h8 : allCoverOdd leaf_5_02 5 112213 5 36000 0 = true := by rw [show 36000 = 32000 + 4000 by rfl, allCoverOdd_add]; simp [h7, leaf_5_02_c8]
    have h9 : allCoverOdd leaf_5_02 5 112213 5 40000 0 = true := by rw [show 40000 = 36000 + 4000 by rfl, allCoverOdd_add]; simp [h8, leaf_5_02_c9]
    have h10 : allCoverOdd leaf_5_02 5 112213 5 44000 0 = true := by rw [show 44000 = 40000 + 4000 by rfl, allCoverOdd_add]; simp [h9, leaf_5_02_c10]
    have h11 : allCoverOdd leaf_5_02 5 112213 5 48000 0 = true := by rw [show 48000 = 44000 + 4000 by rfl, allCoverOdd_add]; simp [h10, leaf_5_02_c11]
    have h12 : allCoverOdd leaf_5_02 5 112213 5 52000 0 = true := by rw [show 52000 = 48000 + 4000 by rfl, allCoverOdd_add]; simp [h11, leaf_5_02_c12]
    have h13 : allCoverOdd leaf_5_02 5 112213 5 56000 0 = true := by rw [show 56000 = 52000 + 4000 by rfl, allCoverOdd_add]; simp [h12, leaf_5_02_c13]
    have h14 : allCoverOdd leaf_5_02 5 112213 5 56105 0 = true := by rw [show 56105 = 56000 + 105 by rfl, allCoverOdd_add]; simp [h13, leaf_5_02_c14]
    exact h14
  exact allCover_of_odd leaf_5_02 5 112213 5 (by decide) (by simp) leaf_5_02_zero hcov

private lemma cov_5_03 : allCover leaf_5_03 5 112097 5 112097 0 = true := by
  have hcov : allCoverOdd leaf_5_03 5 112097 5 56047 0 = true := by
    have h0 := leaf_5_03_c0
    have h1 : allCoverOdd leaf_5_03 5 112097 5 8000 0 = true := by rw [show 8000 = 4000 + 4000 by rfl, allCoverOdd_add]; simp [h0, leaf_5_03_c1]
    have h2 : allCoverOdd leaf_5_03 5 112097 5 12000 0 = true := by rw [show 12000 = 8000 + 4000 by rfl, allCoverOdd_add]; simp [h1, leaf_5_03_c2]
    have h3 : allCoverOdd leaf_5_03 5 112097 5 16000 0 = true := by rw [show 16000 = 12000 + 4000 by rfl, allCoverOdd_add]; simp [h2, leaf_5_03_c3]
    have h4 : allCoverOdd leaf_5_03 5 112097 5 20000 0 = true := by rw [show 20000 = 16000 + 4000 by rfl, allCoverOdd_add]; simp [h3, leaf_5_03_c4]
    have h5 : allCoverOdd leaf_5_03 5 112097 5 24000 0 = true := by rw [show 24000 = 20000 + 4000 by rfl, allCoverOdd_add]; simp [h4, leaf_5_03_c5]
    have h6 : allCoverOdd leaf_5_03 5 112097 5 28000 0 = true := by rw [show 28000 = 24000 + 4000 by rfl, allCoverOdd_add]; simp [h5, leaf_5_03_c6]
    have h7 : allCoverOdd leaf_5_03 5 112097 5 32000 0 = true := by rw [show 32000 = 28000 + 4000 by rfl, allCoverOdd_add]; simp [h6, leaf_5_03_c7]
    have h8 : allCoverOdd leaf_5_03 5 112097 5 36000 0 = true := by rw [show 36000 = 32000 + 4000 by rfl, allCoverOdd_add]; simp [h7, leaf_5_03_c8]
    have h9 : allCoverOdd leaf_5_03 5 112097 5 40000 0 = true := by rw [show 40000 = 36000 + 4000 by rfl, allCoverOdd_add]; simp [h8, leaf_5_03_c9]
    have h10 : allCoverOdd leaf_5_03 5 112097 5 44000 0 = true := by rw [show 44000 = 40000 + 4000 by rfl, allCoverOdd_add]; simp [h9, leaf_5_03_c10]
    have h11 : allCoverOdd leaf_5_03 5 112097 5 48000 0 = true := by rw [show 48000 = 44000 + 4000 by rfl, allCoverOdd_add]; simp [h10, leaf_5_03_c11]
    have h12 : allCoverOdd leaf_5_03 5 112097 5 52000 0 = true := by rw [show 52000 = 48000 + 4000 by rfl, allCoverOdd_add]; simp [h11, leaf_5_03_c12]
    have h13 : allCoverOdd leaf_5_03 5 112097 5 56000 0 = true := by rw [show 56000 = 52000 + 4000 by rfl, allCoverOdd_add]; simp [h12, leaf_5_03_c13]
    have h14 : allCoverOdd leaf_5_03 5 112097 5 56047 0 = true := by rw [show 56047 = 56000 + 47 by rfl, allCoverOdd_add]; simp [h13, leaf_5_03_c14]
    exact h14
  exact allCover_of_odd leaf_5_03 5 112097 5 (by decide) (by simp) leaf_5_03_zero hcov

private lemma cov_5_04 : allCover leaf_5_04 5 112663 5 112663 0 = true := by
  have hcov : allCoverOdd leaf_5_04 5 112663 5 56330 0 = true := by
    have h0 := leaf_5_04_c0
    have h1 : allCoverOdd leaf_5_04 5 112663 5 8000 0 = true := by rw [show 8000 = 4000 + 4000 by rfl, allCoverOdd_add]; simp [h0, leaf_5_04_c1]
    have h2 : allCoverOdd leaf_5_04 5 112663 5 12000 0 = true := by rw [show 12000 = 8000 + 4000 by rfl, allCoverOdd_add]; simp [h1, leaf_5_04_c2]
    have h3 : allCoverOdd leaf_5_04 5 112663 5 16000 0 = true := by rw [show 16000 = 12000 + 4000 by rfl, allCoverOdd_add]; simp [h2, leaf_5_04_c3]
    have h4 : allCoverOdd leaf_5_04 5 112663 5 20000 0 = true := by rw [show 20000 = 16000 + 4000 by rfl, allCoverOdd_add]; simp [h3, leaf_5_04_c4]
    have h5 : allCoverOdd leaf_5_04 5 112663 5 24000 0 = true := by rw [show 24000 = 20000 + 4000 by rfl, allCoverOdd_add]; simp [h4, leaf_5_04_c5]
    have h6 : allCoverOdd leaf_5_04 5 112663 5 28000 0 = true := by rw [show 28000 = 24000 + 4000 by rfl, allCoverOdd_add]; simp [h5, leaf_5_04_c6]
    have h7 : allCoverOdd leaf_5_04 5 112663 5 32000 0 = true := by rw [show 32000 = 28000 + 4000 by rfl, allCoverOdd_add]; simp [h6, leaf_5_04_c7]
    have h8 : allCoverOdd leaf_5_04 5 112663 5 36000 0 = true := by rw [show 36000 = 32000 + 4000 by rfl, allCoverOdd_add]; simp [h7, leaf_5_04_c8]
    have h9 : allCoverOdd leaf_5_04 5 112663 5 40000 0 = true := by rw [show 40000 = 36000 + 4000 by rfl, allCoverOdd_add]; simp [h8, leaf_5_04_c9]
    have h10 : allCoverOdd leaf_5_04 5 112663 5 44000 0 = true := by rw [show 44000 = 40000 + 4000 by rfl, allCoverOdd_add]; simp [h9, leaf_5_04_c10]
    have h11 : allCoverOdd leaf_5_04 5 112663 5 48000 0 = true := by rw [show 48000 = 44000 + 4000 by rfl, allCoverOdd_add]; simp [h10, leaf_5_04_c11]
    have h12 : allCoverOdd leaf_5_04 5 112663 5 52000 0 = true := by rw [show 52000 = 48000 + 4000 by rfl, allCoverOdd_add]; simp [h11, leaf_5_04_c12]
    have h13 : allCoverOdd leaf_5_04 5 112663 5 56000 0 = true := by rw [show 56000 = 52000 + 4000 by rfl, allCoverOdd_add]; simp [h12, leaf_5_04_c13]
    have h14 : allCoverOdd leaf_5_04 5 112663 5 56330 0 = true := by rw [show 56330 = 56000 + 330 by rfl, allCoverOdd_add]; simp [h13, leaf_5_04_c14]
    exact h14
  exact allCover_of_odd leaf_5_04 5 112663 5 (by decide) (by simp) leaf_5_04_zero hcov

private lemma cov_5_05 : allCover leaf_5_05 5 112657 5 112657 0 = true := by
  have hcov : allCoverOdd leaf_5_05 5 112657 5 56327 0 = true := by
    have h0 := leaf_5_05_c0
    have h1 : allCoverOdd leaf_5_05 5 112657 5 8000 0 = true := by rw [show 8000 = 4000 + 4000 by rfl, allCoverOdd_add]; simp [h0, leaf_5_05_c1]
    have h2 : allCoverOdd leaf_5_05 5 112657 5 12000 0 = true := by rw [show 12000 = 8000 + 4000 by rfl, allCoverOdd_add]; simp [h1, leaf_5_05_c2]
    have h3 : allCoverOdd leaf_5_05 5 112657 5 16000 0 = true := by rw [show 16000 = 12000 + 4000 by rfl, allCoverOdd_add]; simp [h2, leaf_5_05_c3]
    have h4 : allCoverOdd leaf_5_05 5 112657 5 20000 0 = true := by rw [show 20000 = 16000 + 4000 by rfl, allCoverOdd_add]; simp [h3, leaf_5_05_c4]
    have h5 : allCoverOdd leaf_5_05 5 112657 5 24000 0 = true := by rw [show 24000 = 20000 + 4000 by rfl, allCoverOdd_add]; simp [h4, leaf_5_05_c5]
    have h6 : allCoverOdd leaf_5_05 5 112657 5 28000 0 = true := by rw [show 28000 = 24000 + 4000 by rfl, allCoverOdd_add]; simp [h5, leaf_5_05_c6]
    have h7 : allCoverOdd leaf_5_05 5 112657 5 32000 0 = true := by rw [show 32000 = 28000 + 4000 by rfl, allCoverOdd_add]; simp [h6, leaf_5_05_c7]
    have h8 : allCoverOdd leaf_5_05 5 112657 5 36000 0 = true := by rw [show 36000 = 32000 + 4000 by rfl, allCoverOdd_add]; simp [h7, leaf_5_05_c8]
    have h9 : allCoverOdd leaf_5_05 5 112657 5 40000 0 = true := by rw [show 40000 = 36000 + 4000 by rfl, allCoverOdd_add]; simp [h8, leaf_5_05_c9]
    have h10 : allCoverOdd leaf_5_05 5 112657 5 44000 0 = true := by rw [show 44000 = 40000 + 4000 by rfl, allCoverOdd_add]; simp [h9, leaf_5_05_c10]
    have h11 : allCoverOdd leaf_5_05 5 112657 5 48000 0 = true := by rw [show 48000 = 44000 + 4000 by rfl, allCoverOdd_add]; simp [h10, leaf_5_05_c11]
    have h12 : allCoverOdd leaf_5_05 5 112657 5 52000 0 = true := by rw [show 52000 = 48000 + 4000 by rfl, allCoverOdd_add]; simp [h11, leaf_5_05_c12]
    have h13 : allCoverOdd leaf_5_05 5 112657 5 56000 0 = true := by rw [show 56000 = 52000 + 4000 by rfl, allCoverOdd_add]; simp [h12, leaf_5_05_c13]
    have h14 : allCoverOdd leaf_5_05 5 112657 5 56327 0 = true := by rw [show 56327 = 56000 + 327 by rfl, allCoverOdd_add]; simp [h13, leaf_5_05_c14]
    exact h14
  exact allCover_of_odd leaf_5_05 5 112657 5 (by decide) (by simp) leaf_5_05_zero hcov

private lemma cov_5_06 : allCover leaf_5_06 5 112397 5 112397 0 = true := by
  have hcov : allCoverOdd leaf_5_06 5 112397 5 56197 0 = true := by
    have h0 := leaf_5_06_c0
    have h1 : allCoverOdd leaf_5_06 5 112397 5 8000 0 = true := by rw [show 8000 = 4000 + 4000 by rfl, allCoverOdd_add]; simp [h0, leaf_5_06_c1]
    have h2 : allCoverOdd leaf_5_06 5 112397 5 12000 0 = true := by rw [show 12000 = 8000 + 4000 by rfl, allCoverOdd_add]; simp [h1, leaf_5_06_c2]
    have h3 : allCoverOdd leaf_5_06 5 112397 5 16000 0 = true := by rw [show 16000 = 12000 + 4000 by rfl, allCoverOdd_add]; simp [h2, leaf_5_06_c3]
    have h4 : allCoverOdd leaf_5_06 5 112397 5 20000 0 = true := by rw [show 20000 = 16000 + 4000 by rfl, allCoverOdd_add]; simp [h3, leaf_5_06_c4]
    have h5 : allCoverOdd leaf_5_06 5 112397 5 24000 0 = true := by rw [show 24000 = 20000 + 4000 by rfl, allCoverOdd_add]; simp [h4, leaf_5_06_c5]
    have h6 : allCoverOdd leaf_5_06 5 112397 5 28000 0 = true := by rw [show 28000 = 24000 + 4000 by rfl, allCoverOdd_add]; simp [h5, leaf_5_06_c6]
    have h7 : allCoverOdd leaf_5_06 5 112397 5 32000 0 = true := by rw [show 32000 = 28000 + 4000 by rfl, allCoverOdd_add]; simp [h6, leaf_5_06_c7]
    have h8 : allCoverOdd leaf_5_06 5 112397 5 36000 0 = true := by rw [show 36000 = 32000 + 4000 by rfl, allCoverOdd_add]; simp [h7, leaf_5_06_c8]
    have h9 : allCoverOdd leaf_5_06 5 112397 5 40000 0 = true := by rw [show 40000 = 36000 + 4000 by rfl, allCoverOdd_add]; simp [h8, leaf_5_06_c9]
    have h10 : allCoverOdd leaf_5_06 5 112397 5 44000 0 = true := by rw [show 44000 = 40000 + 4000 by rfl, allCoverOdd_add]; simp [h9, leaf_5_06_c10]
    have h11 : allCoverOdd leaf_5_06 5 112397 5 48000 0 = true := by rw [show 48000 = 44000 + 4000 by rfl, allCoverOdd_add]; simp [h10, leaf_5_06_c11]
    have h12 : allCoverOdd leaf_5_06 5 112397 5 52000 0 = true := by rw [show 52000 = 48000 + 4000 by rfl, allCoverOdd_add]; simp [h11, leaf_5_06_c12]
    have h13 : allCoverOdd leaf_5_06 5 112397 5 56000 0 = true := by rw [show 56000 = 52000 + 4000 by rfl, allCoverOdd_add]; simp [h12, leaf_5_06_c13]
    have h14 : allCoverOdd leaf_5_06 5 112397 5 56197 0 = true := by rw [show 56197 = 56000 + 197 by rfl, allCoverOdd_add]; simp [h13, leaf_5_06_c14]
    exact h14
  exact allCover_of_odd leaf_5_06 5 112397 5 (by decide) (by simp) leaf_5_06_zero hcov

private lemma cov_5_07 : allCover leaf_5_07 5 112601 5 112601 0 = true := by
  have hcov : allCoverOdd leaf_5_07 5 112601 5 56299 0 = true := by
    have h0 := leaf_5_07_c0
    have h1 : allCoverOdd leaf_5_07 5 112601 5 8000 0 = true := by rw [show 8000 = 4000 + 4000 by rfl, allCoverOdd_add]; simp [h0, leaf_5_07_c1]
    have h2 : allCoverOdd leaf_5_07 5 112601 5 12000 0 = true := by rw [show 12000 = 8000 + 4000 by rfl, allCoverOdd_add]; simp [h1, leaf_5_07_c2]
    have h3 : allCoverOdd leaf_5_07 5 112601 5 16000 0 = true := by rw [show 16000 = 12000 + 4000 by rfl, allCoverOdd_add]; simp [h2, leaf_5_07_c3]
    have h4 : allCoverOdd leaf_5_07 5 112601 5 20000 0 = true := by rw [show 20000 = 16000 + 4000 by rfl, allCoverOdd_add]; simp [h3, leaf_5_07_c4]
    have h5 : allCoverOdd leaf_5_07 5 112601 5 24000 0 = true := by rw [show 24000 = 20000 + 4000 by rfl, allCoverOdd_add]; simp [h4, leaf_5_07_c5]
    have h6 : allCoverOdd leaf_5_07 5 112601 5 28000 0 = true := by rw [show 28000 = 24000 + 4000 by rfl, allCoverOdd_add]; simp [h5, leaf_5_07_c6]
    have h7 : allCoverOdd leaf_5_07 5 112601 5 32000 0 = true := by rw [show 32000 = 28000 + 4000 by rfl, allCoverOdd_add]; simp [h6, leaf_5_07_c7]
    have h8 : allCoverOdd leaf_5_07 5 112601 5 36000 0 = true := by rw [show 36000 = 32000 + 4000 by rfl, allCoverOdd_add]; simp [h7, leaf_5_07_c8]
    have h9 : allCoverOdd leaf_5_07 5 112601 5 40000 0 = true := by rw [show 40000 = 36000 + 4000 by rfl, allCoverOdd_add]; simp [h8, leaf_5_07_c9]
    have h10 : allCoverOdd leaf_5_07 5 112601 5 44000 0 = true := by rw [show 44000 = 40000 + 4000 by rfl, allCoverOdd_add]; simp [h9, leaf_5_07_c10]
    have h11 : allCoverOdd leaf_5_07 5 112601 5 48000 0 = true := by rw [show 48000 = 44000 + 4000 by rfl, allCoverOdd_add]; simp [h10, leaf_5_07_c11]
    have h12 : allCoverOdd leaf_5_07 5 112601 5 52000 0 = true := by rw [show 52000 = 48000 + 4000 by rfl, allCoverOdd_add]; simp [h11, leaf_5_07_c12]
    have h13 : allCoverOdd leaf_5_07 5 112601 5 56000 0 = true := by rw [show 56000 = 52000 + 4000 by rfl, allCoverOdd_add]; simp [h12, leaf_5_07_c13]
    have h14 : allCoverOdd leaf_5_07 5 112601 5 56299 0 = true := by rw [show 56299 = 56000 + 299 by rfl, allCoverOdd_add]; simp [h13, leaf_5_07_c14]
    exact h14
  exact allCover_of_odd leaf_5_07 5 112601 5 (by decide) (by simp) leaf_5_07_zero hcov

private lemma cov_5_08 : allCover leaf_5_08 5 112289 5 112289 0 = true := by
  have hcov : allCoverOdd leaf_5_08 5 112289 5 56143 0 = true := by
    have h0 := leaf_5_08_c0
    have h1 : allCoverOdd leaf_5_08 5 112289 5 8000 0 = true := by rw [show 8000 = 4000 + 4000 by rfl, allCoverOdd_add]; simp [h0, leaf_5_08_c1]
    have h2 : allCoverOdd leaf_5_08 5 112289 5 12000 0 = true := by rw [show 12000 = 8000 + 4000 by rfl, allCoverOdd_add]; simp [h1, leaf_5_08_c2]
    have h3 : allCoverOdd leaf_5_08 5 112289 5 16000 0 = true := by rw [show 16000 = 12000 + 4000 by rfl, allCoverOdd_add]; simp [h2, leaf_5_08_c3]
    have h4 : allCoverOdd leaf_5_08 5 112289 5 20000 0 = true := by rw [show 20000 = 16000 + 4000 by rfl, allCoverOdd_add]; simp [h3, leaf_5_08_c4]
    have h5 : allCoverOdd leaf_5_08 5 112289 5 24000 0 = true := by rw [show 24000 = 20000 + 4000 by rfl, allCoverOdd_add]; simp [h4, leaf_5_08_c5]
    have h6 : allCoverOdd leaf_5_08 5 112289 5 28000 0 = true := by rw [show 28000 = 24000 + 4000 by rfl, allCoverOdd_add]; simp [h5, leaf_5_08_c6]
    have h7 : allCoverOdd leaf_5_08 5 112289 5 32000 0 = true := by rw [show 32000 = 28000 + 4000 by rfl, allCoverOdd_add]; simp [h6, leaf_5_08_c7]
    have h8 : allCoverOdd leaf_5_08 5 112289 5 36000 0 = true := by rw [show 36000 = 32000 + 4000 by rfl, allCoverOdd_add]; simp [h7, leaf_5_08_c8]
    have h9 : allCoverOdd leaf_5_08 5 112289 5 40000 0 = true := by rw [show 40000 = 36000 + 4000 by rfl, allCoverOdd_add]; simp [h8, leaf_5_08_c9]
    have h10 : allCoverOdd leaf_5_08 5 112289 5 44000 0 = true := by rw [show 44000 = 40000 + 4000 by rfl, allCoverOdd_add]; simp [h9, leaf_5_08_c10]
    have h11 : allCoverOdd leaf_5_08 5 112289 5 48000 0 = true := by rw [show 48000 = 44000 + 4000 by rfl, allCoverOdd_add]; simp [h10, leaf_5_08_c11]
    have h12 : allCoverOdd leaf_5_08 5 112289 5 52000 0 = true := by rw [show 52000 = 48000 + 4000 by rfl, allCoverOdd_add]; simp [h11, leaf_5_08_c12]
    have h13 : allCoverOdd leaf_5_08 5 112289 5 56000 0 = true := by rw [show 56000 = 52000 + 4000 by rfl, allCoverOdd_add]; simp [h12, leaf_5_08_c13]
    have h14 : allCoverOdd leaf_5_08 5 112289 5 56143 0 = true := by rw [show 56143 = 56000 + 143 by rfl, allCoverOdd_add]; simp [h13, leaf_5_08_c14]
    exact h14
  exact allCover_of_odd leaf_5_08 5 112289 5 (by decide) (by simp) leaf_5_08_zero hcov

private lemma cov_5_09 : allCover leaf_5_09 5 112337 5 112337 0 = true := by
  have hcov : allCoverOdd leaf_5_09 5 112337 5 56167 0 = true := by
    have h0 := leaf_5_09_c0
    have h1 : allCoverOdd leaf_5_09 5 112337 5 8000 0 = true := by rw [show 8000 = 4000 + 4000 by rfl, allCoverOdd_add]; simp [h0, leaf_5_09_c1]
    have h2 : allCoverOdd leaf_5_09 5 112337 5 12000 0 = true := by rw [show 12000 = 8000 + 4000 by rfl, allCoverOdd_add]; simp [h1, leaf_5_09_c2]
    have h3 : allCoverOdd leaf_5_09 5 112337 5 16000 0 = true := by rw [show 16000 = 12000 + 4000 by rfl, allCoverOdd_add]; simp [h2, leaf_5_09_c3]
    have h4 : allCoverOdd leaf_5_09 5 112337 5 20000 0 = true := by rw [show 20000 = 16000 + 4000 by rfl, allCoverOdd_add]; simp [h3, leaf_5_09_c4]
    have h5 : allCoverOdd leaf_5_09 5 112337 5 24000 0 = true := by rw [show 24000 = 20000 + 4000 by rfl, allCoverOdd_add]; simp [h4, leaf_5_09_c5]
    have h6 : allCoverOdd leaf_5_09 5 112337 5 28000 0 = true := by rw [show 28000 = 24000 + 4000 by rfl, allCoverOdd_add]; simp [h5, leaf_5_09_c6]
    have h7 : allCoverOdd leaf_5_09 5 112337 5 32000 0 = true := by rw [show 32000 = 28000 + 4000 by rfl, allCoverOdd_add]; simp [h6, leaf_5_09_c7]
    have h8 : allCoverOdd leaf_5_09 5 112337 5 36000 0 = true := by rw [show 36000 = 32000 + 4000 by rfl, allCoverOdd_add]; simp [h7, leaf_5_09_c8]
    have h9 : allCoverOdd leaf_5_09 5 112337 5 40000 0 = true := by rw [show 40000 = 36000 + 4000 by rfl, allCoverOdd_add]; simp [h8, leaf_5_09_c9]
    have h10 : allCoverOdd leaf_5_09 5 112337 5 44000 0 = true := by rw [show 44000 = 40000 + 4000 by rfl, allCoverOdd_add]; simp [h9, leaf_5_09_c10]
    have h11 : allCoverOdd leaf_5_09 5 112337 5 48000 0 = true := by rw [show 48000 = 44000 + 4000 by rfl, allCoverOdd_add]; simp [h10, leaf_5_09_c11]
    have h12 : allCoverOdd leaf_5_09 5 112337 5 52000 0 = true := by rw [show 52000 = 48000 + 4000 by rfl, allCoverOdd_add]; simp [h11, leaf_5_09_c12]
    have h13 : allCoverOdd leaf_5_09 5 112337 5 56000 0 = true := by rw [show 56000 = 52000 + 4000 by rfl, allCoverOdd_add]; simp [h12, leaf_5_09_c13]
    have h14 : allCoverOdd leaf_5_09 5 112337 5 56167 0 = true := by rw [show 56167 = 56000 + 167 by rfl, allCoverOdd_add]; simp [h13, leaf_5_09_c14]
    exact h14
  exact allCover_of_odd leaf_5_09 5 112337 5 (by decide) (by simp) leaf_5_09_zero hcov

private lemma cov_5_10 : allCover leaf_5_10 5 112121 5 112121 0 = true := by
  have hcov : allCoverOdd leaf_5_10 5 112121 5 56059 0 = true := by
    have h0 := leaf_5_10_c0
    have h1 : allCoverOdd leaf_5_10 5 112121 5 8000 0 = true := by rw [show 8000 = 4000 + 4000 by rfl, allCoverOdd_add]; simp [h0, leaf_5_10_c1]
    have h2 : allCoverOdd leaf_5_10 5 112121 5 12000 0 = true := by rw [show 12000 = 8000 + 4000 by rfl, allCoverOdd_add]; simp [h1, leaf_5_10_c2]
    have h3 : allCoverOdd leaf_5_10 5 112121 5 16000 0 = true := by rw [show 16000 = 12000 + 4000 by rfl, allCoverOdd_add]; simp [h2, leaf_5_10_c3]
    have h4 : allCoverOdd leaf_5_10 5 112121 5 20000 0 = true := by rw [show 20000 = 16000 + 4000 by rfl, allCoverOdd_add]; simp [h3, leaf_5_10_c4]
    have h5 : allCoverOdd leaf_5_10 5 112121 5 24000 0 = true := by rw [show 24000 = 20000 + 4000 by rfl, allCoverOdd_add]; simp [h4, leaf_5_10_c5]
    have h6 : allCoverOdd leaf_5_10 5 112121 5 28000 0 = true := by rw [show 28000 = 24000 + 4000 by rfl, allCoverOdd_add]; simp [h5, leaf_5_10_c6]
    have h7 : allCoverOdd leaf_5_10 5 112121 5 32000 0 = true := by rw [show 32000 = 28000 + 4000 by rfl, allCoverOdd_add]; simp [h6, leaf_5_10_c7]
    have h8 : allCoverOdd leaf_5_10 5 112121 5 36000 0 = true := by rw [show 36000 = 32000 + 4000 by rfl, allCoverOdd_add]; simp [h7, leaf_5_10_c8]
    have h9 : allCoverOdd leaf_5_10 5 112121 5 40000 0 = true := by rw [show 40000 = 36000 + 4000 by rfl, allCoverOdd_add]; simp [h8, leaf_5_10_c9]
    have h10 : allCoverOdd leaf_5_10 5 112121 5 44000 0 = true := by rw [show 44000 = 40000 + 4000 by rfl, allCoverOdd_add]; simp [h9, leaf_5_10_c10]
    have h11 : allCoverOdd leaf_5_10 5 112121 5 48000 0 = true := by rw [show 48000 = 44000 + 4000 by rfl, allCoverOdd_add]; simp [h10, leaf_5_10_c11]
    have h12 : allCoverOdd leaf_5_10 5 112121 5 52000 0 = true := by rw [show 52000 = 48000 + 4000 by rfl, allCoverOdd_add]; simp [h11, leaf_5_10_c12]
    have h13 : allCoverOdd leaf_5_10 5 112121 5 56000 0 = true := by rw [show 56000 = 52000 + 4000 by rfl, allCoverOdd_add]; simp [h12, leaf_5_10_c13]
    have h14 : allCoverOdd leaf_5_10 5 112121 5 56059 0 = true := by rw [show 56059 = 56000 + 59 by rfl, allCoverOdd_add]; simp [h13, leaf_5_10_c14]
    exact h14
  exact allCover_of_odd leaf_5_10 5 112121 5 (by decide) (by simp) leaf_5_10_zero hcov

private lemma cov_5_11 : allCover leaf_5_11 5 112603 5 112603 0 = true := by
  have hcov : allCoverOdd leaf_5_11 5 112603 5 56300 0 = true := by
    have h0 := leaf_5_11_c0
    have h1 : allCoverOdd leaf_5_11 5 112603 5 8000 0 = true := by rw [show 8000 = 4000 + 4000 by rfl, allCoverOdd_add]; simp [h0, leaf_5_11_c1]
    have h2 : allCoverOdd leaf_5_11 5 112603 5 12000 0 = true := by rw [show 12000 = 8000 + 4000 by rfl, allCoverOdd_add]; simp [h1, leaf_5_11_c2]
    have h3 : allCoverOdd leaf_5_11 5 112603 5 16000 0 = true := by rw [show 16000 = 12000 + 4000 by rfl, allCoverOdd_add]; simp [h2, leaf_5_11_c3]
    have h4 : allCoverOdd leaf_5_11 5 112603 5 20000 0 = true := by rw [show 20000 = 16000 + 4000 by rfl, allCoverOdd_add]; simp [h3, leaf_5_11_c4]
    have h5 : allCoverOdd leaf_5_11 5 112603 5 24000 0 = true := by rw [show 24000 = 20000 + 4000 by rfl, allCoverOdd_add]; simp [h4, leaf_5_11_c5]
    have h6 : allCoverOdd leaf_5_11 5 112603 5 28000 0 = true := by rw [show 28000 = 24000 + 4000 by rfl, allCoverOdd_add]; simp [h5, leaf_5_11_c6]
    have h7 : allCoverOdd leaf_5_11 5 112603 5 32000 0 = true := by rw [show 32000 = 28000 + 4000 by rfl, allCoverOdd_add]; simp [h6, leaf_5_11_c7]
    have h8 : allCoverOdd leaf_5_11 5 112603 5 36000 0 = true := by rw [show 36000 = 32000 + 4000 by rfl, allCoverOdd_add]; simp [h7, leaf_5_11_c8]
    have h9 : allCoverOdd leaf_5_11 5 112603 5 40000 0 = true := by rw [show 40000 = 36000 + 4000 by rfl, allCoverOdd_add]; simp [h8, leaf_5_11_c9]
    have h10 : allCoverOdd leaf_5_11 5 112603 5 44000 0 = true := by rw [show 44000 = 40000 + 4000 by rfl, allCoverOdd_add]; simp [h9, leaf_5_11_c10]
    have h11 : allCoverOdd leaf_5_11 5 112603 5 48000 0 = true := by rw [show 48000 = 44000 + 4000 by rfl, allCoverOdd_add]; simp [h10, leaf_5_11_c11]
    have h12 : allCoverOdd leaf_5_11 5 112603 5 52000 0 = true := by rw [show 52000 = 48000 + 4000 by rfl, allCoverOdd_add]; simp [h11, leaf_5_11_c12]
    have h13 : allCoverOdd leaf_5_11 5 112603 5 56000 0 = true := by rw [show 56000 = 52000 + 4000 by rfl, allCoverOdd_add]; simp [h12, leaf_5_11_c13]
    have h14 : allCoverOdd leaf_5_11 5 112603 5 56300 0 = true := by rw [show 56300 = 56000 + 300 by rfl, allCoverOdd_add]; simp [h13, leaf_5_11_c14]
    exact h14
  exact allCover_of_odd leaf_5_11 5 112603 5 (by decide) (by simp) leaf_5_11_zero hcov

private lemma cov_5_12 : allCover leaf_5_12 5 112139 5 112139 0 = true := by
  have hcov : allCoverOdd leaf_5_12 5 112139 5 56068 0 = true := by
    have h0 := leaf_5_12_c0
    have h1 : allCoverOdd leaf_5_12 5 112139 5 8000 0 = true := by rw [show 8000 = 4000 + 4000 by rfl, allCoverOdd_add]; simp [h0, leaf_5_12_c1]
    have h2 : allCoverOdd leaf_5_12 5 112139 5 12000 0 = true := by rw [show 12000 = 8000 + 4000 by rfl, allCoverOdd_add]; simp [h1, leaf_5_12_c2]
    have h3 : allCoverOdd leaf_5_12 5 112139 5 16000 0 = true := by rw [show 16000 = 12000 + 4000 by rfl, allCoverOdd_add]; simp [h2, leaf_5_12_c3]
    have h4 : allCoverOdd leaf_5_12 5 112139 5 20000 0 = true := by rw [show 20000 = 16000 + 4000 by rfl, allCoverOdd_add]; simp [h3, leaf_5_12_c4]
    have h5 : allCoverOdd leaf_5_12 5 112139 5 24000 0 = true := by rw [show 24000 = 20000 + 4000 by rfl, allCoverOdd_add]; simp [h4, leaf_5_12_c5]
    have h6 : allCoverOdd leaf_5_12 5 112139 5 28000 0 = true := by rw [show 28000 = 24000 + 4000 by rfl, allCoverOdd_add]; simp [h5, leaf_5_12_c6]
    have h7 : allCoverOdd leaf_5_12 5 112139 5 32000 0 = true := by rw [show 32000 = 28000 + 4000 by rfl, allCoverOdd_add]; simp [h6, leaf_5_12_c7]
    have h8 : allCoverOdd leaf_5_12 5 112139 5 36000 0 = true := by rw [show 36000 = 32000 + 4000 by rfl, allCoverOdd_add]; simp [h7, leaf_5_12_c8]
    have h9 : allCoverOdd leaf_5_12 5 112139 5 40000 0 = true := by rw [show 40000 = 36000 + 4000 by rfl, allCoverOdd_add]; simp [h8, leaf_5_12_c9]
    have h10 : allCoverOdd leaf_5_12 5 112139 5 44000 0 = true := by rw [show 44000 = 40000 + 4000 by rfl, allCoverOdd_add]; simp [h9, leaf_5_12_c10]
    have h11 : allCoverOdd leaf_5_12 5 112139 5 48000 0 = true := by rw [show 48000 = 44000 + 4000 by rfl, allCoverOdd_add]; simp [h10, leaf_5_12_c11]
    have h12 : allCoverOdd leaf_5_12 5 112139 5 52000 0 = true := by rw [show 52000 = 48000 + 4000 by rfl, allCoverOdd_add]; simp [h11, leaf_5_12_c12]
    have h13 : allCoverOdd leaf_5_12 5 112139 5 56000 0 = true := by rw [show 56000 = 52000 + 4000 by rfl, allCoverOdd_add]; simp [h12, leaf_5_12_c13]
    have h14 : allCoverOdd leaf_5_12 5 112139 5 56068 0 = true := by rw [show 56068 = 56000 + 68 by rfl, allCoverOdd_add]; simp [h13, leaf_5_12_c14]
    exact h14
  exact allCover_of_odd leaf_5_12 5 112139 5 (by decide) (by simp) leaf_5_12_zero hcov

private lemma cov_5_13 : allCover leaf_5_13 5 112061 5 112061 0 = true := by
  have hcov : allCoverOdd leaf_5_13 5 112061 5 56029 0 = true := by
    have h0 := leaf_5_13_c0
    have h1 : allCoverOdd leaf_5_13 5 112061 5 8000 0 = true := by rw [show 8000 = 4000 + 4000 by rfl, allCoverOdd_add]; simp [h0, leaf_5_13_c1]
    have h2 : allCoverOdd leaf_5_13 5 112061 5 12000 0 = true := by rw [show 12000 = 8000 + 4000 by rfl, allCoverOdd_add]; simp [h1, leaf_5_13_c2]
    have h3 : allCoverOdd leaf_5_13 5 112061 5 16000 0 = true := by rw [show 16000 = 12000 + 4000 by rfl, allCoverOdd_add]; simp [h2, leaf_5_13_c3]
    have h4 : allCoverOdd leaf_5_13 5 112061 5 20000 0 = true := by rw [show 20000 = 16000 + 4000 by rfl, allCoverOdd_add]; simp [h3, leaf_5_13_c4]
    have h5 : allCoverOdd leaf_5_13 5 112061 5 24000 0 = true := by rw [show 24000 = 20000 + 4000 by rfl, allCoverOdd_add]; simp [h4, leaf_5_13_c5]
    have h6 : allCoverOdd leaf_5_13 5 112061 5 28000 0 = true := by rw [show 28000 = 24000 + 4000 by rfl, allCoverOdd_add]; simp [h5, leaf_5_13_c6]
    have h7 : allCoverOdd leaf_5_13 5 112061 5 32000 0 = true := by rw [show 32000 = 28000 + 4000 by rfl, allCoverOdd_add]; simp [h6, leaf_5_13_c7]
    have h8 : allCoverOdd leaf_5_13 5 112061 5 36000 0 = true := by rw [show 36000 = 32000 + 4000 by rfl, allCoverOdd_add]; simp [h7, leaf_5_13_c8]
    have h9 : allCoverOdd leaf_5_13 5 112061 5 40000 0 = true := by rw [show 40000 = 36000 + 4000 by rfl, allCoverOdd_add]; simp [h8, leaf_5_13_c9]
    have h10 : allCoverOdd leaf_5_13 5 112061 5 44000 0 = true := by rw [show 44000 = 40000 + 4000 by rfl, allCoverOdd_add]; simp [h9, leaf_5_13_c10]
    have h11 : allCoverOdd leaf_5_13 5 112061 5 48000 0 = true := by rw [show 48000 = 44000 + 4000 by rfl, allCoverOdd_add]; simp [h10, leaf_5_13_c11]
    have h12 : allCoverOdd leaf_5_13 5 112061 5 52000 0 = true := by rw [show 52000 = 48000 + 4000 by rfl, allCoverOdd_add]; simp [h11, leaf_5_13_c12]
    have h13 : allCoverOdd leaf_5_13 5 112061 5 56000 0 = true := by rw [show 56000 = 52000 + 4000 by rfl, allCoverOdd_add]; simp [h12, leaf_5_13_c13]
    have h14 : allCoverOdd leaf_5_13 5 112061 5 56029 0 = true := by rw [show 56029 = 56000 + 29 by rfl, allCoverOdd_add]; simp [h13, leaf_5_13_c14]
    exact h14
  exact allCover_of_odd leaf_5_13 5 112061 5 (by decide) (by simp) leaf_5_13_zero hcov

private lemma cov_5_14 : allCover leaf_5_14 5 112291 5 112291 0 = true := by
  have hcov : allCoverOdd leaf_5_14 5 112291 5 56144 0 = true := by
    have h0 := leaf_5_14_c0
    have h1 : allCoverOdd leaf_5_14 5 112291 5 8000 0 = true := by rw [show 8000 = 4000 + 4000 by rfl, allCoverOdd_add]; simp [h0, leaf_5_14_c1]
    have h2 : allCoverOdd leaf_5_14 5 112291 5 12000 0 = true := by rw [show 12000 = 8000 + 4000 by rfl, allCoverOdd_add]; simp [h1, leaf_5_14_c2]
    have h3 : allCoverOdd leaf_5_14 5 112291 5 16000 0 = true := by rw [show 16000 = 12000 + 4000 by rfl, allCoverOdd_add]; simp [h2, leaf_5_14_c3]
    have h4 : allCoverOdd leaf_5_14 5 112291 5 20000 0 = true := by rw [show 20000 = 16000 + 4000 by rfl, allCoverOdd_add]; simp [h3, leaf_5_14_c4]
    have h5 : allCoverOdd leaf_5_14 5 112291 5 24000 0 = true := by rw [show 24000 = 20000 + 4000 by rfl, allCoverOdd_add]; simp [h4, leaf_5_14_c5]
    have h6 : allCoverOdd leaf_5_14 5 112291 5 28000 0 = true := by rw [show 28000 = 24000 + 4000 by rfl, allCoverOdd_add]; simp [h5, leaf_5_14_c6]
    have h7 : allCoverOdd leaf_5_14 5 112291 5 32000 0 = true := by rw [show 32000 = 28000 + 4000 by rfl, allCoverOdd_add]; simp [h6, leaf_5_14_c7]
    have h8 : allCoverOdd leaf_5_14 5 112291 5 36000 0 = true := by rw [show 36000 = 32000 + 4000 by rfl, allCoverOdd_add]; simp [h7, leaf_5_14_c8]
    have h9 : allCoverOdd leaf_5_14 5 112291 5 40000 0 = true := by rw [show 40000 = 36000 + 4000 by rfl, allCoverOdd_add]; simp [h8, leaf_5_14_c9]
    have h10 : allCoverOdd leaf_5_14 5 112291 5 44000 0 = true := by rw [show 44000 = 40000 + 4000 by rfl, allCoverOdd_add]; simp [h9, leaf_5_14_c10]
    have h11 : allCoverOdd leaf_5_14 5 112291 5 48000 0 = true := by rw [show 48000 = 44000 + 4000 by rfl, allCoverOdd_add]; simp [h10, leaf_5_14_c11]
    have h12 : allCoverOdd leaf_5_14 5 112291 5 52000 0 = true := by rw [show 52000 = 48000 + 4000 by rfl, allCoverOdd_add]; simp [h11, leaf_5_14_c12]
    have h13 : allCoverOdd leaf_5_14 5 112291 5 56000 0 = true := by rw [show 56000 = 52000 + 4000 by rfl, allCoverOdd_add]; simp [h12, leaf_5_14_c13]
    have h14 : allCoverOdd leaf_5_14 5 112291 5 56144 0 = true := by rw [show 56144 = 56000 + 144 by rfl, allCoverOdd_add]; simp [h13, leaf_5_14_c14]
    exact h14
  exact allCover_of_odd leaf_5_14 5 112291 5 (by decide) (by simp) leaf_5_14_zero hcov

private lemma cov_5_15 : allCover leaf_5_15 5 112253 5 112253 0 = true := by
  have hcov : allCoverOdd leaf_5_15 5 112253 5 56125 0 = true := by
    have h0 := leaf_5_15_c0
    have h1 : allCoverOdd leaf_5_15 5 112253 5 8000 0 = true := by rw [show 8000 = 4000 + 4000 by rfl, allCoverOdd_add]; simp [h0, leaf_5_15_c1]
    have h2 : allCoverOdd leaf_5_15 5 112253 5 12000 0 = true := by rw [show 12000 = 8000 + 4000 by rfl, allCoverOdd_add]; simp [h1, leaf_5_15_c2]
    have h3 : allCoverOdd leaf_5_15 5 112253 5 16000 0 = true := by rw [show 16000 = 12000 + 4000 by rfl, allCoverOdd_add]; simp [h2, leaf_5_15_c3]
    have h4 : allCoverOdd leaf_5_15 5 112253 5 20000 0 = true := by rw [show 20000 = 16000 + 4000 by rfl, allCoverOdd_add]; simp [h3, leaf_5_15_c4]
    have h5 : allCoverOdd leaf_5_15 5 112253 5 24000 0 = true := by rw [show 24000 = 20000 + 4000 by rfl, allCoverOdd_add]; simp [h4, leaf_5_15_c5]
    have h6 : allCoverOdd leaf_5_15 5 112253 5 28000 0 = true := by rw [show 28000 = 24000 + 4000 by rfl, allCoverOdd_add]; simp [h5, leaf_5_15_c6]
    have h7 : allCoverOdd leaf_5_15 5 112253 5 32000 0 = true := by rw [show 32000 = 28000 + 4000 by rfl, allCoverOdd_add]; simp [h6, leaf_5_15_c7]
    have h8 : allCoverOdd leaf_5_15 5 112253 5 36000 0 = true := by rw [show 36000 = 32000 + 4000 by rfl, allCoverOdd_add]; simp [h7, leaf_5_15_c8]
    have h9 : allCoverOdd leaf_5_15 5 112253 5 40000 0 = true := by rw [show 40000 = 36000 + 4000 by rfl, allCoverOdd_add]; simp [h8, leaf_5_15_c9]
    have h10 : allCoverOdd leaf_5_15 5 112253 5 44000 0 = true := by rw [show 44000 = 40000 + 4000 by rfl, allCoverOdd_add]; simp [h9, leaf_5_15_c10]
    have h11 : allCoverOdd leaf_5_15 5 112253 5 48000 0 = true := by rw [show 48000 = 44000 + 4000 by rfl, allCoverOdd_add]; simp [h10, leaf_5_15_c11]
    have h12 : allCoverOdd leaf_5_15 5 112253 5 52000 0 = true := by rw [show 52000 = 48000 + 4000 by rfl, allCoverOdd_add]; simp [h11, leaf_5_15_c12]
    have h13 : allCoverOdd leaf_5_15 5 112253 5 56000 0 = true := by rw [show 56000 = 52000 + 4000 by rfl, allCoverOdd_add]; simp [h12, leaf_5_15_c13]
    have h14 : allCoverOdd leaf_5_15 5 112253 5 56125 0 = true := by rw [show 56125 = 56000 + 125 by rfl, allCoverOdd_add]; simp [h13, leaf_5_15_c14]
    exact h14
  exact allCover_of_odd leaf_5_15 5 112253 5 (by decide) (by simp) leaf_5_15_zero hcov

private lemma cov_5_16 : allCover leaf_5_16 5 112103 5 112103 0 = true := by
  have hcov : allCoverOdd leaf_5_16 5 112103 5 56050 0 = true := by
    have h0 := leaf_5_16_c0
    have h1 : allCoverOdd leaf_5_16 5 112103 5 8000 0 = true := by rw [show 8000 = 4000 + 4000 by rfl, allCoverOdd_add]; simp [h0, leaf_5_16_c1]
    have h2 : allCoverOdd leaf_5_16 5 112103 5 12000 0 = true := by rw [show 12000 = 8000 + 4000 by rfl, allCoverOdd_add]; simp [h1, leaf_5_16_c2]
    have h3 : allCoverOdd leaf_5_16 5 112103 5 16000 0 = true := by rw [show 16000 = 12000 + 4000 by rfl, allCoverOdd_add]; simp [h2, leaf_5_16_c3]
    have h4 : allCoverOdd leaf_5_16 5 112103 5 20000 0 = true := by rw [show 20000 = 16000 + 4000 by rfl, allCoverOdd_add]; simp [h3, leaf_5_16_c4]
    have h5 : allCoverOdd leaf_5_16 5 112103 5 24000 0 = true := by rw [show 24000 = 20000 + 4000 by rfl, allCoverOdd_add]; simp [h4, leaf_5_16_c5]
    have h6 : allCoverOdd leaf_5_16 5 112103 5 28000 0 = true := by rw [show 28000 = 24000 + 4000 by rfl, allCoverOdd_add]; simp [h5, leaf_5_16_c6]
    have h7 : allCoverOdd leaf_5_16 5 112103 5 32000 0 = true := by rw [show 32000 = 28000 + 4000 by rfl, allCoverOdd_add]; simp [h6, leaf_5_16_c7]
    have h8 : allCoverOdd leaf_5_16 5 112103 5 36000 0 = true := by rw [show 36000 = 32000 + 4000 by rfl, allCoverOdd_add]; simp [h7, leaf_5_16_c8]
    have h9 : allCoverOdd leaf_5_16 5 112103 5 40000 0 = true := by rw [show 40000 = 36000 + 4000 by rfl, allCoverOdd_add]; simp [h8, leaf_5_16_c9]
    have h10 : allCoverOdd leaf_5_16 5 112103 5 44000 0 = true := by rw [show 44000 = 40000 + 4000 by rfl, allCoverOdd_add]; simp [h9, leaf_5_16_c10]
    have h11 : allCoverOdd leaf_5_16 5 112103 5 48000 0 = true := by rw [show 48000 = 44000 + 4000 by rfl, allCoverOdd_add]; simp [h10, leaf_5_16_c11]
    have h12 : allCoverOdd leaf_5_16 5 112103 5 52000 0 = true := by rw [show 52000 = 48000 + 4000 by rfl, allCoverOdd_add]; simp [h11, leaf_5_16_c12]
    have h13 : allCoverOdd leaf_5_16 5 112103 5 56000 0 = true := by rw [show 56000 = 52000 + 4000 by rfl, allCoverOdd_add]; simp [h12, leaf_5_16_c13]
    have h14 : allCoverOdd leaf_5_16 5 112103 5 56050 0 = true := by rw [show 56050 = 56000 + 50 by rfl, allCoverOdd_add]; simp [h13, leaf_5_16_c14]
    exact h14
  exact allCover_of_odd leaf_5_16 5 112103 5 (by decide) (by simp) leaf_5_16_zero hcov

private lemma cov_5_17 : allCover leaf_5_17 5 112363 5 112363 0 = true := by
  have hcov : allCoverOdd leaf_5_17 5 112363 5 56180 0 = true := by
    have h0 := leaf_5_17_c0
    have h1 : allCoverOdd leaf_5_17 5 112363 5 8000 0 = true := by rw [show 8000 = 4000 + 4000 by rfl, allCoverOdd_add]; simp [h0, leaf_5_17_c1]
    have h2 : allCoverOdd leaf_5_17 5 112363 5 12000 0 = true := by rw [show 12000 = 8000 + 4000 by rfl, allCoverOdd_add]; simp [h1, leaf_5_17_c2]
    have h3 : allCoverOdd leaf_5_17 5 112363 5 16000 0 = true := by rw [show 16000 = 12000 + 4000 by rfl, allCoverOdd_add]; simp [h2, leaf_5_17_c3]
    have h4 : allCoverOdd leaf_5_17 5 112363 5 20000 0 = true := by rw [show 20000 = 16000 + 4000 by rfl, allCoverOdd_add]; simp [h3, leaf_5_17_c4]
    have h5 : allCoverOdd leaf_5_17 5 112363 5 24000 0 = true := by rw [show 24000 = 20000 + 4000 by rfl, allCoverOdd_add]; simp [h4, leaf_5_17_c5]
    have h6 : allCoverOdd leaf_5_17 5 112363 5 28000 0 = true := by rw [show 28000 = 24000 + 4000 by rfl, allCoverOdd_add]; simp [h5, leaf_5_17_c6]
    have h7 : allCoverOdd leaf_5_17 5 112363 5 32000 0 = true := by rw [show 32000 = 28000 + 4000 by rfl, allCoverOdd_add]; simp [h6, leaf_5_17_c7]
    have h8 : allCoverOdd leaf_5_17 5 112363 5 36000 0 = true := by rw [show 36000 = 32000 + 4000 by rfl, allCoverOdd_add]; simp [h7, leaf_5_17_c8]
    have h9 : allCoverOdd leaf_5_17 5 112363 5 40000 0 = true := by rw [show 40000 = 36000 + 4000 by rfl, allCoverOdd_add]; simp [h8, leaf_5_17_c9]
    have h10 : allCoverOdd leaf_5_17 5 112363 5 44000 0 = true := by rw [show 44000 = 40000 + 4000 by rfl, allCoverOdd_add]; simp [h9, leaf_5_17_c10]
    have h11 : allCoverOdd leaf_5_17 5 112363 5 48000 0 = true := by rw [show 48000 = 44000 + 4000 by rfl, allCoverOdd_add]; simp [h10, leaf_5_17_c11]
    have h12 : allCoverOdd leaf_5_17 5 112363 5 52000 0 = true := by rw [show 52000 = 48000 + 4000 by rfl, allCoverOdd_add]; simp [h11, leaf_5_17_c12]
    have h13 : allCoverOdd leaf_5_17 5 112363 5 56000 0 = true := by rw [show 56000 = 52000 + 4000 by rfl, allCoverOdd_add]; simp [h12, leaf_5_17_c13]
    have h14 : allCoverOdd leaf_5_17 5 112363 5 56180 0 = true := by rw [show 56180 = 56000 + 180 by rfl, allCoverOdd_add]; simp [h13, leaf_5_17_c14]
    exact h14
  exact allCover_of_odd leaf_5_17 5 112363 5 (by decide) (by simp) leaf_5_17_zero hcov

private lemma cov_5_18 : allCover leaf_5_18 5 112031 5 112031 0 = true := by
  have hcov : allCoverOdd leaf_5_18 5 112031 5 56014 0 = true := by
    have h0 := leaf_5_18_c0
    have h1 : allCoverOdd leaf_5_18 5 112031 5 8000 0 = true := by rw [show 8000 = 4000 + 4000 by rfl, allCoverOdd_add]; simp [h0, leaf_5_18_c1]
    have h2 : allCoverOdd leaf_5_18 5 112031 5 12000 0 = true := by rw [show 12000 = 8000 + 4000 by rfl, allCoverOdd_add]; simp [h1, leaf_5_18_c2]
    have h3 : allCoverOdd leaf_5_18 5 112031 5 16000 0 = true := by rw [show 16000 = 12000 + 4000 by rfl, allCoverOdd_add]; simp [h2, leaf_5_18_c3]
    have h4 : allCoverOdd leaf_5_18 5 112031 5 20000 0 = true := by rw [show 20000 = 16000 + 4000 by rfl, allCoverOdd_add]; simp [h3, leaf_5_18_c4]
    have h5 : allCoverOdd leaf_5_18 5 112031 5 24000 0 = true := by rw [show 24000 = 20000 + 4000 by rfl, allCoverOdd_add]; simp [h4, leaf_5_18_c5]
    have h6 : allCoverOdd leaf_5_18 5 112031 5 28000 0 = true := by rw [show 28000 = 24000 + 4000 by rfl, allCoverOdd_add]; simp [h5, leaf_5_18_c6]
    have h7 : allCoverOdd leaf_5_18 5 112031 5 32000 0 = true := by rw [show 32000 = 28000 + 4000 by rfl, allCoverOdd_add]; simp [h6, leaf_5_18_c7]
    have h8 : allCoverOdd leaf_5_18 5 112031 5 36000 0 = true := by rw [show 36000 = 32000 + 4000 by rfl, allCoverOdd_add]; simp [h7, leaf_5_18_c8]
    have h9 : allCoverOdd leaf_5_18 5 112031 5 40000 0 = true := by rw [show 40000 = 36000 + 4000 by rfl, allCoverOdd_add]; simp [h8, leaf_5_18_c9]
    have h10 : allCoverOdd leaf_5_18 5 112031 5 44000 0 = true := by rw [show 44000 = 40000 + 4000 by rfl, allCoverOdd_add]; simp [h9, leaf_5_18_c10]
    have h11 : allCoverOdd leaf_5_18 5 112031 5 48000 0 = true := by rw [show 48000 = 44000 + 4000 by rfl, allCoverOdd_add]; simp [h10, leaf_5_18_c11]
    have h12 : allCoverOdd leaf_5_18 5 112031 5 52000 0 = true := by rw [show 52000 = 48000 + 4000 by rfl, allCoverOdd_add]; simp [h11, leaf_5_18_c12]
    have h13 : allCoverOdd leaf_5_18 5 112031 5 56000 0 = true := by rw [show 56000 = 52000 + 4000 by rfl, allCoverOdd_add]; simp [h12, leaf_5_18_c13]
    have h14 : allCoverOdd leaf_5_18 5 112031 5 56014 0 = true := by rw [show 56014 = 56000 + 14 by rfl, allCoverOdd_add]; simp [h13, leaf_5_18_c14]
    exact h14
  exact allCover_of_odd leaf_5_18 5 112031 5 (by decide) (by simp) leaf_5_18_zero hcov

private lemma cov_5_19 : allCover leaf_5_19 5 112111 5 112111 0 = true := by
  have hcov : allCoverOdd leaf_5_19 5 112111 5 56054 0 = true := by
    have h0 := leaf_5_19_c0
    have h1 : allCoverOdd leaf_5_19 5 112111 5 8000 0 = true := by rw [show 8000 = 4000 + 4000 by rfl, allCoverOdd_add]; simp [h0, leaf_5_19_c1]
    have h2 : allCoverOdd leaf_5_19 5 112111 5 12000 0 = true := by rw [show 12000 = 8000 + 4000 by rfl, allCoverOdd_add]; simp [h1, leaf_5_19_c2]
    have h3 : allCoverOdd leaf_5_19 5 112111 5 16000 0 = true := by rw [show 16000 = 12000 + 4000 by rfl, allCoverOdd_add]; simp [h2, leaf_5_19_c3]
    have h4 : allCoverOdd leaf_5_19 5 112111 5 20000 0 = true := by rw [show 20000 = 16000 + 4000 by rfl, allCoverOdd_add]; simp [h3, leaf_5_19_c4]
    have h5 : allCoverOdd leaf_5_19 5 112111 5 24000 0 = true := by rw [show 24000 = 20000 + 4000 by rfl, allCoverOdd_add]; simp [h4, leaf_5_19_c5]
    have h6 : allCoverOdd leaf_5_19 5 112111 5 28000 0 = true := by rw [show 28000 = 24000 + 4000 by rfl, allCoverOdd_add]; simp [h5, leaf_5_19_c6]
    have h7 : allCoverOdd leaf_5_19 5 112111 5 32000 0 = true := by rw [show 32000 = 28000 + 4000 by rfl, allCoverOdd_add]; simp [h6, leaf_5_19_c7]
    have h8 : allCoverOdd leaf_5_19 5 112111 5 36000 0 = true := by rw [show 36000 = 32000 + 4000 by rfl, allCoverOdd_add]; simp [h7, leaf_5_19_c8]
    have h9 : allCoverOdd leaf_5_19 5 112111 5 40000 0 = true := by rw [show 40000 = 36000 + 4000 by rfl, allCoverOdd_add]; simp [h8, leaf_5_19_c9]
    have h10 : allCoverOdd leaf_5_19 5 112111 5 44000 0 = true := by rw [show 44000 = 40000 + 4000 by rfl, allCoverOdd_add]; simp [h9, leaf_5_19_c10]
    have h11 : allCoverOdd leaf_5_19 5 112111 5 48000 0 = true := by rw [show 48000 = 44000 + 4000 by rfl, allCoverOdd_add]; simp [h10, leaf_5_19_c11]
    have h12 : allCoverOdd leaf_5_19 5 112111 5 52000 0 = true := by rw [show 52000 = 48000 + 4000 by rfl, allCoverOdd_add]; simp [h11, leaf_5_19_c12]
    have h13 : allCoverOdd leaf_5_19 5 112111 5 56000 0 = true := by rw [show 56000 = 52000 + 4000 by rfl, allCoverOdd_add]; simp [h12, leaf_5_19_c13]
    have h14 : allCoverOdd leaf_5_19 5 112111 5 56054 0 = true := by rw [show 56054 = 56000 + 54 by rfl, allCoverOdd_add]; simp [h13, leaf_5_19_c14]
    exact h14
  exact allCover_of_odd leaf_5_19 5 112111 5 (by decide) (by simp) leaf_5_19_zero hcov

private lemma M_5_gt : 1 < M_5 := by decide +kernel

private lemma ps_5_dvd : ∀ x ∈ ps_5, 1 < x.1 ∧ x.1 ∣ M_5 := by decide +kernel

private lemma ps_5_cov : ∀ x ∈ ps_5, 1 < x.1 ∧ x.1 ∣ M_5 ∧ allCover x.2.2 5 x.1 x.2.1 x.1 0 = true := by
  intro x hx
  have hd := ps_5_dvd x hx
  simp only [ps_5, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨hd.1, hd.2, cov_5_00⟩
  · exact ⟨hd.1, hd.2, cov_5_01⟩
  · exact ⟨hd.1, hd.2, cov_5_02⟩
  · exact ⟨hd.1, hd.2, cov_5_03⟩
  · exact ⟨hd.1, hd.2, cov_5_04⟩
  · exact ⟨hd.1, hd.2, cov_5_05⟩
  · exact ⟨hd.1, hd.2, cov_5_06⟩
  · exact ⟨hd.1, hd.2, cov_5_07⟩
  · exact ⟨hd.1, hd.2, cov_5_08⟩
  · exact ⟨hd.1, hd.2, cov_5_09⟩
  · exact ⟨hd.1, hd.2, cov_5_10⟩
  · exact ⟨hd.1, hd.2, cov_5_11⟩
  · exact ⟨hd.1, hd.2, cov_5_12⟩
  · exact ⟨hd.1, hd.2, cov_5_13⟩
  · exact ⟨hd.1, hd.2, cov_5_14⟩
  · exact ⟨hd.1, hd.2, cov_5_15⟩
  · exact ⟨hd.1, hd.2, cov_5_16⟩
  · exact ⟨hd.1, hd.2, cov_5_17⟩
  · exact ⟨hd.1, hd.2, cov_5_18⟩
  · exact ⟨hd.1, hd.2, cov_5_19⟩

private lemma fac_5_0 : (2 - 1).factorial % M_5 = 1 := by simp [Nat.mod_eq_of_lt M_5_gt]

private lemma fac_5_1 : (2501).factorial % M_5 = 56506500577691027243743520029785789808632513000549310359413816143215899499025549898223492740430879426 := by
  have h := congrArg Prod.snd pass_5_c0
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_5 M_5_gt 2500 2 1 (by omega)
    (by rw [show 2 - 1 = 1 by rfl]; exact fac_5_0.symm)
  rw [show 2 - 1 + 2500 = 2501 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_5_2 : (5001).factorial % M_5 = 31598121372274960178153026944807320363492375530150140688534501435077234487236294806383537195938748519 := by
  have h := congrArg Prod.snd pass_5_c1
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_5 M_5_gt 2500 2502 56506500577691027243743520029785789808632513000549310359413816143215899499025549898223492740430879426 (by omega)
    (by rw [show 2502 - 1 = 2501 by rfl]; exact fac_5_1.symm)
  rw [show 2502 - 1 + 2500 = 5001 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_5_3 : (7501).factorial % M_5 = 41804488197614696306027544949328885574595121045004676082792194211650720495994128650586252738420993129 := by
  have h := congrArg Prod.snd pass_5_c2
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_5 M_5_gt 2500 5002 31598121372274960178153026944807320363492375530150140688534501435077234487236294806383537195938748519 (by omega)
    (by rw [show 5002 - 1 = 5001 by rfl]; exact fac_5_2.symm)
  rw [show 5002 - 1 + 2500 = 7501 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_5_4 : (10001).factorial % M_5 = 76205798533504794301443035023950059959837104449239121540709305614460931473384050060552017609780408619 := by
  have h := congrArg Prod.snd pass_5_c3
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_5 M_5_gt 2500 7502 41804488197614696306027544949328885574595121045004676082792194211650720495994128650586252738420993129 (by omega)
    (by rw [show 7502 - 1 = 7501 by rfl]; exact fac_5_3.symm)
  rw [show 7502 - 1 + 2500 = 10001 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_5_5 : (12501).factorial % M_5 = 96967796445981962466800325120826915115097891682495914315072804947646484288897626313627674293254796521 := by
  have h := congrArg Prod.snd pass_5_c4
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_5 M_5_gt 2500 10002 76205798533504794301443035023950059959837104449239121540709305614460931473384050060552017609780408619 (by omega)
    (by rw [show 10002 - 1 = 10001 by rfl]; exact fac_5_4.symm)
  rw [show 10002 - 1 + 2500 = 12501 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_5_6 : (15001).factorial % M_5 = 62963035127605672360299576417456361170605471093723090077499638797496087269779050815578743891728605491 := by
  have h := congrArg Prod.snd pass_5_c5
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_5 M_5_gt 2500 12502 96967796445981962466800325120826915115097891682495914315072804947646484288897626313627674293254796521 (by omega)
    (by rw [show 12502 - 1 = 12501 by rfl]; exact fac_5_5.symm)
  rw [show 12502 - 1 + 2500 = 15001 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_5_7 : (17501).factorial % M_5 = 85623276325232635301767016452075796611364455563969932706532829143206585861637807250937160457597918378 := by
  have h := congrArg Prod.snd pass_5_c6
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_5 M_5_gt 2500 15002 62963035127605672360299576417456361170605471093723090077499638797496087269779050815578743891728605491 (by omega)
    (by rw [show 15002 - 1 = 15001 by rfl]; exact fac_5_6.symm)
  rw [show 15002 - 1 + 2500 = 17501 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_5_8 : (20001).factorial % M_5 = 50136932557288130933134225571001363813297790886172387295327047928437970273563500916708758751765392247 := by
  have h := congrArg Prod.snd pass_5_c7
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_5 M_5_gt 2500 17502 85623276325232635301767016452075796611364455563969932706532829143206585861637807250937160457597918378 (by omega)
    (by rw [show 17502 - 1 = 17501 by rfl]; exact fac_5_7.symm)
  rw [show 17502 - 1 + 2500 = 20001 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_5_9 : (22501).factorial % M_5 = 92370201770957038207959626581555156053970174102332361507572843578432263568713709289821393604361967726 := by
  have h := congrArg Prod.snd pass_5_c8
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_5 M_5_gt 2500 20002 50136932557288130933134225571001363813297790886172387295327047928437970273563500916708758751765392247 (by omega)
    (by rw [show 20002 - 1 = 20001 by rfl]; exact fac_5_8.symm)
  rw [show 20002 - 1 + 2500 = 22501 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_5_10 : (25001).factorial % M_5 = 64673723125413366398474010548582198721374660723206564147869225597981965994397949472910947022884948539 := by
  have h := congrArg Prod.snd pass_5_c9
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_5 M_5_gt 2500 22502 92370201770957038207959626581555156053970174102332361507572843578432263568713709289821393604361967726 (by omega)
    (by rw [show 22502 - 1 = 22501 by rfl]; exact fac_5_9.symm)
  rw [show 22502 - 1 + 2500 = 25001 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_5_11 : (27501).factorial % M_5 = 73108448170929366485671640453647769985961181280822222998093465543334863362418362705386609580633821316 := by
  have h := congrArg Prod.snd pass_5_c10
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_5 M_5_gt 2500 25002 64673723125413366398474010548582198721374660723206564147869225597981965994397949472910947022884948539 (by omega)
    (by rw [show 25002 - 1 = 25001 by rfl]; exact fac_5_10.symm)
  rw [show 25002 - 1 + 2500 = 27501 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_5_12 : (30001).factorial % M_5 = 50354683800490395040263875543256237550014410185039230352327825943249357521766582022551665003630188144 := by
  have h := congrArg Prod.snd pass_5_c11
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_5 M_5_gt 2500 27502 73108448170929366485671640453647769985961181280822222998093465543334863362418362705386609580633821316 (by omega)
    (by rw [show 27502 - 1 = 27501 by rfl]; exact fac_5_11.symm)
  rw [show 27502 - 1 + 2500 = 30001 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_5_13 : (32501).factorial % M_5 = 22060931455834492624911997566940018803959529254218027547798400796216780556290323335614495246897181177 := by
  have h := congrArg Prod.snd pass_5_c12
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_5 M_5_gt 2500 30002 50354683800490395040263875543256237550014410185039230352327825943249357521766582022551665003630188144 (by omega)
    (by rw [show 30002 - 1 = 30001 by rfl]; exact fac_5_12.symm)
  rw [show 30002 - 1 + 2500 = 32501 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_5_14 : (35001).factorial % M_5 = 68685276589500005612139494494324940955921451459907293963817837797944873559740212208057727408649222114 := by
  have h := congrArg Prod.snd pass_5_c13
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_5 M_5_gt 2500 32502 22060931455834492624911997566940018803959529254218027547798400796216780556290323335614495246897181177 (by omega)
    (by rw [show 32502 - 1 = 32501 by rfl]; exact fac_5_13.symm)
  rw [show 32502 - 1 + 2500 = 35001 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_5_15 : (37501).factorial % M_5 = 76020435513056065348966254937220926325856868500630596945693519398816173438747041060253922302591890348 := by
  have h := congrArg Prod.snd pass_5_c14
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_5 M_5_gt 2500 35002 68685276589500005612139494494324940955921451459907293963817837797944873559740212208057727408649222114 (by omega)
    (by rw [show 35002 - 1 = 35001 by rfl]; exact fac_5_14.symm)
  rw [show 35002 - 1 + 2500 = 37501 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_5_16 : (40001).factorial % M_5 = 38421778751854020205632002869625865288737810977684880788676623595006727438365784811293110650972043640 := by
  have h := congrArg Prod.snd pass_5_c15
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_5 M_5_gt 2500 37502 76020435513056065348966254937220926325856868500630596945693519398816173438747041060253922302591890348 (by omega)
    (by rw [show 37502 - 1 = 37501 by rfl]; exact fac_5_15.symm)
  rw [show 37502 - 1 + 2500 = 40001 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_5_17 : (42501).factorial % M_5 = 54250769418942439728294827639090577099796803017403576606095266449464708011916905407568563164057032860 := by
  have h := congrArg Prod.snd pass_5_c16
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_5 M_5_gt 2500 40002 38421778751854020205632002869625865288737810977684880788676623595006727438365784811293110650972043640 (by omega)
    (by rw [show 40002 - 1 = 40001 by rfl]; exact fac_5_16.symm)
  rw [show 40002 - 1 + 2500 = 42501 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_5_18 : (45001).factorial % M_5 = 74781388839066458433731024584643815193886407904313928828129270683335168470271028907214320368630903447 := by
  have h := congrArg Prod.snd pass_5_c17
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_5 M_5_gt 2500 42502 54250769418942439728294827639090577099796803017403576606095266449464708011916905407568563164057032860 (by omega)
    (by rw [show 42502 - 1 = 42501 by rfl]; exact fac_5_17.symm)
  rw [show 42502 - 1 + 2500 = 45001 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_5_19 : (47501).factorial % M_5 = 10987449553418480836707457207037448293071105011127477562061262696043996647358546453785617741762377646 := by
  have h := congrArg Prod.snd pass_5_c18
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_5 M_5_gt 2500 45002 74781388839066458433731024584643815193886407904313928828129270683335168470271028907214320368630903447 (by omega)
    (by rw [show 45002 - 1 = 45001 by rfl]; exact fac_5_18.symm)
  rw [show 45002 - 1 + 2500 = 47501 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_5_20 : (50001).factorial % M_5 = 67986562722705182492689434844939965415128647023467377568841379513411858282200237761073454764688078038 := by
  have h := congrArg Prod.snd pass_5_c19
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_5 M_5_gt 2500 47502 10987449553418480836707457207037448293071105011127477562061262696043996647358546453785617741762377646 (by omega)
    (by rw [show 47502 - 1 = 47501 by rfl]; exact fac_5_19.symm)
  rw [show 47502 - 1 + 2500 = 50001 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_5_21 : (52501).factorial % M_5 = 18535459979967705754442544911375849729783614018445322505105474236521171607784965223365731746846774851 := by
  have h := congrArg Prod.snd pass_5_c20
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_5 M_5_gt 2500 50002 67986562722705182492689434844939965415128647023467377568841379513411858282200237761073454764688078038 (by omega)
    (by rw [show 50002 - 1 = 50001 by rfl]; exact fac_5_20.symm)
  rw [show 50002 - 1 + 2500 = 52501 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_5_22 : (55001).factorial % M_5 = 7061399988684157089884972630220191084864794516992176069712290074411850946173458071272893792181599411 := by
  have h := congrArg Prod.snd pass_5_c21
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_5 M_5_gt 2500 52502 18535459979967705754442544911375849729783614018445322505105474236521171607784965223365731746846774851 (by omega)
    (by rw [show 52502 - 1 = 52501 by rfl]; exact fac_5_21.symm)
  rw [show 52502 - 1 + 2500 = 55001 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_5_23 : (57501).factorial % M_5 = 29725648641671880175842604159824828966222983672735744864134043982835258913482922711924677296189905370 := by
  have h := congrArg Prod.snd pass_5_c22
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_5 M_5_gt 2500 55002 7061399988684157089884972630220191084864794516992176069712290074411850946173458071272893792181599411 (by omega)
    (by rw [show 55002 - 1 = 55001 by rfl]; exact fac_5_22.symm)
  rw [show 55002 - 1 + 2500 = 57501 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_5_24 : (60001).factorial % M_5 = 59709900535413196164596242411429864909738398837694608420986643743519755328026089973543853404534578141 := by
  have h := congrArg Prod.snd pass_5_c23
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_5 M_5_gt 2500 57502 29725648641671880175842604159824828966222983672735744864134043982835258913482922711924677296189905370 (by omega)
    (by rw [show 57502 - 1 = 57501 by rfl]; exact fac_5_23.symm)
  rw [show 57502 - 1 + 2500 = 60001 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_5_25 : (62501).factorial % M_5 = 19084456555200784405100170517884505891926222636487587831487664877687079001007222057939027057686642285 := by
  have h := congrArg Prod.snd pass_5_c24
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_5 M_5_gt 2500 60002 59709900535413196164596242411429864909738398837694608420986643743519755328026089973543853404534578141 (by omega)
    (by rw [show 60002 - 1 = 60001 by rfl]; exact fac_5_24.symm)
  rw [show 60002 - 1 + 2500 = 62501 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_5_26 : (65001).factorial % M_5 = 7324087409934063532239040210598079799388609835349394167782726344088973404399462644365535545318316098 := by
  have h := congrArg Prod.snd pass_5_c25
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_5 M_5_gt 2500 62502 19084456555200784405100170517884505891926222636487587831487664877687079001007222057939027057686642285 (by omega)
    (by rw [show 62502 - 1 = 62501 by rfl]; exact fac_5_25.symm)
  rw [show 62502 - 1 + 2500 = 65001 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_5_27 : (67501).factorial % M_5 = 17910542207865236660327982833202504562270523552111972106978629781751993797887445058159840784822691956 := by
  have h := congrArg Prod.snd pass_5_c26
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_5 M_5_gt 2500 65002 7324087409934063532239040210598079799388609835349394167782726344088973404399462644365535545318316098 (by omega)
    (by rw [show 65002 - 1 = 65001 by rfl]; exact fac_5_26.symm)
  rw [show 65002 - 1 + 2500 = 67501 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_5_28 : (70001).factorial % M_5 = 13718916058885768062610987126545907951567767571220794936156948422488217848298000563869430680143954301 := by
  have h := congrArg Prod.snd pass_5_c27
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_5 M_5_gt 2500 67502 17910542207865236660327982833202504562270523552111972106978629781751993797887445058159840784822691956 (by omega)
    (by rw [show 67502 - 1 = 67501 by rfl]; exact fac_5_27.symm)
  rw [show 67502 - 1 + 2500 = 70001 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_5_29 : (72501).factorial % M_5 = 51867448974998367153434505043017956085498664675205398524413687691400229863119096496103456873260638620 := by
  have h := congrArg Prod.snd pass_5_c28
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_5 M_5_gt 2500 70002 13718916058885768062610987126545907951567767571220794936156948422488217848298000563869430680143954301 (by omega)
    (by rw [show 70002 - 1 = 70001 by rfl]; exact fac_5_28.symm)
  rw [show 70002 - 1 + 2500 = 72501 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_5_30 : (75001).factorial % M_5 = 30827430932453691431181873503135219238859099580544376062102735202927309194338540360557749046188299123 := by
  have h := congrArg Prod.snd pass_5_c29
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_5 M_5_gt 2500 72502 51867448974998367153434505043017956085498664675205398524413687691400229863119096496103456873260638620 (by omega)
    (by rw [show 72502 - 1 = 72501 by rfl]; exact fac_5_29.symm)
  rw [show 72502 - 1 + 2500 = 75001 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_5_31 : (77501).factorial % M_5 = 57759224202818717651986177714236008059333466469128283702434528387694384994989012162571320154304382279 := by
  have h := congrArg Prod.snd pass_5_c30
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_5 M_5_gt 2500 75002 30827430932453691431181873503135219238859099580544376062102735202927309194338540360557749046188299123 (by omega)
    (by rw [show 75002 - 1 = 75001 by rfl]; exact fac_5_30.symm)
  rw [show 75002 - 1 + 2500 = 77501 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_5_32 : (80001).factorial % M_5 = 76268808572370968582372429818875990551227584353548727148924688978147090099462815885797563349811511001 := by
  have h := congrArg Prod.snd pass_5_c31
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_5 M_5_gt 2500 77502 57759224202818717651986177714236008059333466469128283702434528387694384994989012162571320154304382279 (by omega)
    (by rw [show 77502 - 1 = 77501 by rfl]; exact fac_5_31.symm)
  rw [show 77502 - 1 + 2500 = 80001 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_5_33 : (82501).factorial % M_5 = 37211446252497856278681951833973383374761762352991198773639523879645578023479333606658898704196566059 := by
  have h := congrArg Prod.snd pass_5_c32
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_5 M_5_gt 2500 80002 76268808572370968582372429818875990551227584353548727148924688978147090099462815885797563349811511001 (by omega)
    (by rw [show 80002 - 1 = 80001 by rfl]; exact fac_5_32.symm)
  rw [show 80002 - 1 + 2500 = 82501 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_5_34 : (85001).factorial % M_5 = 4131145627970761899448338941804795633573508759691371281354354185484147412551265096168839755317935691 := by
  have h := congrArg Prod.snd pass_5_c33
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_5 M_5_gt 2500 82502 37211446252497856278681951833973383374761762352991198773639523879645578023479333606658898704196566059 (by omega)
    (by rw [show 82502 - 1 = 82501 by rfl]; exact fac_5_33.symm)
  rw [show 82502 - 1 + 2500 = 85001 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_5_35 : (87501).factorial % M_5 = 22379549172431189885347629689089239251631742085711678824148439964340331327326225771650730667179869799 := by
  have h := congrArg Prod.snd pass_5_c34
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_5 M_5_gt 2500 85002 4131145627970761899448338941804795633573508759691371281354354185484147412551265096168839755317935691 (by omega)
    (by rw [show 85002 - 1 = 85001 by rfl]; exact fac_5_34.symm)
  rw [show 85002 - 1 + 2500 = 87501 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_5_36 : (90001).factorial % M_5 = 72249071446981869964274793573017994314266269515873094194414378797342344985484502144714108489205503742 := by
  have h := congrArg Prod.snd pass_5_c35
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_5 M_5_gt 2500 87502 22379549172431189885347629689089239251631742085711678824148439964340331327326225771650730667179869799 (by omega)
    (by rw [show 87502 - 1 = 87501 by rfl]; exact fac_5_35.symm)
  rw [show 87502 - 1 + 2500 = 90001 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_5_37 : (92501).factorial % M_5 = 76554257819883626542636417961641771797331353400079153442234860802272325571255143846327381283158263421 := by
  have h := congrArg Prod.snd pass_5_c36
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_5 M_5_gt 2500 90002 72249071446981869964274793573017994314266269515873094194414378797342344985484502144714108489205503742 (by omega)
    (by rw [show 90002 - 1 = 90001 by rfl]; exact fac_5_36.symm)
  rw [show 90002 - 1 + 2500 = 92501 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_5_38 : (95001).factorial % M_5 = 32382271366215080392888559791075892900891593297825683697490359853387636667644678094759500901998230523 := by
  have h := congrArg Prod.snd pass_5_c37
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_5 M_5_gt 2500 92502 76554257819883626542636417961641771797331353400079153442234860802272325571255143846327381283158263421 (by omega)
    (by rw [show 92502 - 1 = 92501 by rfl]; exact fac_5_37.symm)
  rw [show 92502 - 1 + 2500 = 95001 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_5_39 : (97501).factorial % M_5 = 33327283473467005325591279816786484825258361290414505146533055418609477764647704546209768836390865785 := by
  have h := congrArg Prod.snd pass_5_c38
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_5 M_5_gt 2500 95002 32382271366215080392888559791075892900891593297825683697490359853387636667644678094759500901998230523 (by omega)
    (by rw [show 95002 - 1 = 95001 by rfl]; exact fac_5_38.symm)
  rw [show 95002 - 1 + 2500 = 97501 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_5_40 : (100001).factorial % M_5 = 83617465245076165470956245519444741794076390401546167642559630798676113399632689600856261479091800732 := by
  have h := congrArg Prod.snd pass_5_c39
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_5 M_5_gt 2500 97502 33327283473467005325591279816786484825258361290414505146533055418609477764647704546209768836390865785 (by omega)
    (by rw [show 97502 - 1 = 97501 by rfl]; exact fac_5_39.symm)
  rw [show 97502 - 1 + 2500 = 100001 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_5_41 : (102501).factorial % M_5 = 84625176157662009605761533401846921023351030503577898202691243377632636036755093563873606028827062433 := by
  have h := congrArg Prod.snd pass_5_c40
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_5 M_5_gt 2500 100002 83617465245076165470956245519444741794076390401546167642559630798676113399632689600856261479091800732 (by omega)
    (by rw [show 100002 - 1 = 100001 by rfl]; exact fac_5_40.symm)
  rw [show 100002 - 1 + 2500 = 102501 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_5_42 : (105001).factorial % M_5 = 20552408451815560900707300109819059209511350877049843996295562143845640382671408429836009492882231723 := by
  have h := congrArg Prod.snd pass_5_c41
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_5 M_5_gt 2500 102502 84625176157662009605761533401846921023351030503577898202691243377632636036755093563873606028827062433 (by omega)
    (by rw [show 102502 - 1 = 102501 by rfl]; exact fac_5_41.symm)
  rw [show 102502 - 1 + 2500 = 105001 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_5_43 : (107501).factorial % M_5 = 5376191495129832577858123071365655625559319249320126546148271695386194548460508446195869914269035231 := by
  have h := congrArg Prod.snd pass_5_c42
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_5 M_5_gt 2500 105002 20552408451815560900707300109819059209511350877049843996295562143845640382671408429836009492882231723 (by omega)
    (by rw [show 105002 - 1 = 105001 by rfl]; exact fac_5_42.symm)
  rw [show 105002 - 1 + 2500 = 107501 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_5_44 : (110001).factorial % M_5 = 40236281188762083538629642968910256504027205357335634626675037687802845981053970301658248728758547124 := by
  have h := congrArg Prod.snd pass_5_c43
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_5 M_5_gt 2500 107502 5376191495129832577858123071365655625559319249320126546148271695386194548460508446195869914269035231 (by omega)
    (by rw [show 107502 - 1 = 107501 by rfl]; exact fac_5_43.symm)
  rw [show 107502 - 1 + 2500 = 110001 by rfl] at hf
  exact hf.symm.trans h

private lemma solve_k5 {A B : ℕ} (hA2 : 2 ≤ A) (hA_le : A ≤ 112000) (hAB : A ≤ B)
    (hEq : A.factorial = ∏ i ∈ Finset.range 5, (B + 1 + i)) : False := by
  have hmem : A ∈ ([5, 6] : List ℕ) := by
    by_cases h0 : A < 2502
    · have hc := congrArg Prod.fst pass_5_c0
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_5 M_5_gt ps_5 5 ps_5_cov 2500 2 1 [] A B (by omega) (by rw [show 2 - 1 = 1 by rfl]; exact fac_5_0.symm) (by omega) h0 hEq
      simpa [hc] using hm
    by_cases h1 : A < 5002
    · have hc := congrArg Prod.fst pass_5_c1
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_5 M_5_gt ps_5 5 ps_5_cov 2500 2502 56506500577691027243743520029785789808632513000549310359413816143215899499025549898223492740430879426 [] A B (by omega) (by rw [show 2502 - 1 = 2501 by rfl]; exact fac_5_1.symm) (by omega) h1 hEq
      simp [hc] at hm
    by_cases h2 : A < 7502
    · have hc := congrArg Prod.fst pass_5_c2
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_5 M_5_gt ps_5 5 ps_5_cov 2500 5002 31598121372274960178153026944807320363492375530150140688534501435077234487236294806383537195938748519 [] A B (by omega) (by rw [show 5002 - 1 = 5001 by rfl]; exact fac_5_2.symm) (by omega) h2 hEq
      simp [hc] at hm
    by_cases h3 : A < 10002
    · have hc := congrArg Prod.fst pass_5_c3
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_5 M_5_gt ps_5 5 ps_5_cov 2500 7502 41804488197614696306027544949328885574595121045004676082792194211650720495994128650586252738420993129 [] A B (by omega) (by rw [show 7502 - 1 = 7501 by rfl]; exact fac_5_3.symm) (by omega) h3 hEq
      simp [hc] at hm
    by_cases h4 : A < 12502
    · have hc := congrArg Prod.fst pass_5_c4
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_5 M_5_gt ps_5 5 ps_5_cov 2500 10002 76205798533504794301443035023950059959837104449239121540709305614460931473384050060552017609780408619 [] A B (by omega) (by rw [show 10002 - 1 = 10001 by rfl]; exact fac_5_4.symm) (by omega) h4 hEq
      simp [hc] at hm
    by_cases h5 : A < 15002
    · have hc := congrArg Prod.fst pass_5_c5
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_5 M_5_gt ps_5 5 ps_5_cov 2500 12502 96967796445981962466800325120826915115097891682495914315072804947646484288897626313627674293254796521 [] A B (by omega) (by rw [show 12502 - 1 = 12501 by rfl]; exact fac_5_5.symm) (by omega) h5 hEq
      simp [hc] at hm
    by_cases h6 : A < 17502
    · have hc := congrArg Prod.fst pass_5_c6
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_5 M_5_gt ps_5 5 ps_5_cov 2500 15002 62963035127605672360299576417456361170605471093723090077499638797496087269779050815578743891728605491 [] A B (by omega) (by rw [show 15002 - 1 = 15001 by rfl]; exact fac_5_6.symm) (by omega) h6 hEq
      simp [hc] at hm
    by_cases h7 : A < 20002
    · have hc := congrArg Prod.fst pass_5_c7
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_5 M_5_gt ps_5 5 ps_5_cov 2500 17502 85623276325232635301767016452075796611364455563969932706532829143206585861637807250937160457597918378 [] A B (by omega) (by rw [show 17502 - 1 = 17501 by rfl]; exact fac_5_7.symm) (by omega) h7 hEq
      simp [hc] at hm
    by_cases h8 : A < 22502
    · have hc := congrArg Prod.fst pass_5_c8
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_5 M_5_gt ps_5 5 ps_5_cov 2500 20002 50136932557288130933134225571001363813297790886172387295327047928437970273563500916708758751765392247 [] A B (by omega) (by rw [show 20002 - 1 = 20001 by rfl]; exact fac_5_8.symm) (by omega) h8 hEq
      simp [hc] at hm
    by_cases h9 : A < 25002
    · have hc := congrArg Prod.fst pass_5_c9
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_5 M_5_gt ps_5 5 ps_5_cov 2500 22502 92370201770957038207959626581555156053970174102332361507572843578432263568713709289821393604361967726 [] A B (by omega) (by rw [show 22502 - 1 = 22501 by rfl]; exact fac_5_9.symm) (by omega) h9 hEq
      simp [hc] at hm
    by_cases h10 : A < 27502
    · have hc := congrArg Prod.fst pass_5_c10
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_5 M_5_gt ps_5 5 ps_5_cov 2500 25002 64673723125413366398474010548582198721374660723206564147869225597981965994397949472910947022884948539 [] A B (by omega) (by rw [show 25002 - 1 = 25001 by rfl]; exact fac_5_10.symm) (by omega) h10 hEq
      simp [hc] at hm
    by_cases h11 : A < 30002
    · have hc := congrArg Prod.fst pass_5_c11
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_5 M_5_gt ps_5 5 ps_5_cov 2500 27502 73108448170929366485671640453647769985961181280822222998093465543334863362418362705386609580633821316 [] A B (by omega) (by rw [show 27502 - 1 = 27501 by rfl]; exact fac_5_11.symm) (by omega) h11 hEq
      simp [hc] at hm
    by_cases h12 : A < 32502
    · have hc := congrArg Prod.fst pass_5_c12
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_5 M_5_gt ps_5 5 ps_5_cov 2500 30002 50354683800490395040263875543256237550014410185039230352327825943249357521766582022551665003630188144 [] A B (by omega) (by rw [show 30002 - 1 = 30001 by rfl]; exact fac_5_12.symm) (by omega) h12 hEq
      simp [hc] at hm
    by_cases h13 : A < 35002
    · have hc := congrArg Prod.fst pass_5_c13
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_5 M_5_gt ps_5 5 ps_5_cov 2500 32502 22060931455834492624911997566940018803959529254218027547798400796216780556290323335614495246897181177 [] A B (by omega) (by rw [show 32502 - 1 = 32501 by rfl]; exact fac_5_13.symm) (by omega) h13 hEq
      simp [hc] at hm
    by_cases h14 : A < 37502
    · have hc := congrArg Prod.fst pass_5_c14
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_5 M_5_gt ps_5 5 ps_5_cov 2500 35002 68685276589500005612139494494324940955921451459907293963817837797944873559740212208057727408649222114 [] A B (by omega) (by rw [show 35002 - 1 = 35001 by rfl]; exact fac_5_14.symm) (by omega) h14 hEq
      simp [hc] at hm
    by_cases h15 : A < 40002
    · have hc := congrArg Prod.fst pass_5_c15
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_5 M_5_gt ps_5 5 ps_5_cov 2500 37502 76020435513056065348966254937220926325856868500630596945693519398816173438747041060253922302591890348 [] A B (by omega) (by rw [show 37502 - 1 = 37501 by rfl]; exact fac_5_15.symm) (by omega) h15 hEq
      simp [hc] at hm
    by_cases h16 : A < 42502
    · have hc := congrArg Prod.fst pass_5_c16
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_5 M_5_gt ps_5 5 ps_5_cov 2500 40002 38421778751854020205632002869625865288737810977684880788676623595006727438365784811293110650972043640 [] A B (by omega) (by rw [show 40002 - 1 = 40001 by rfl]; exact fac_5_16.symm) (by omega) h16 hEq
      simp [hc] at hm
    by_cases h17 : A < 45002
    · have hc := congrArg Prod.fst pass_5_c17
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_5 M_5_gt ps_5 5 ps_5_cov 2500 42502 54250769418942439728294827639090577099796803017403576606095266449464708011916905407568563164057032860 [] A B (by omega) (by rw [show 42502 - 1 = 42501 by rfl]; exact fac_5_17.symm) (by omega) h17 hEq
      simp [hc] at hm
    by_cases h18 : A < 47502
    · have hc := congrArg Prod.fst pass_5_c18
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_5 M_5_gt ps_5 5 ps_5_cov 2500 45002 74781388839066458433731024584643815193886407904313928828129270683335168470271028907214320368630903447 [] A B (by omega) (by rw [show 45002 - 1 = 45001 by rfl]; exact fac_5_18.symm) (by omega) h18 hEq
      simp [hc] at hm
    by_cases h19 : A < 50002
    · have hc := congrArg Prod.fst pass_5_c19
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_5 M_5_gt ps_5 5 ps_5_cov 2500 47502 10987449553418480836707457207037448293071105011127477562061262696043996647358546453785617741762377646 [] A B (by omega) (by rw [show 47502 - 1 = 47501 by rfl]; exact fac_5_19.symm) (by omega) h19 hEq
      simp [hc] at hm
    by_cases h20 : A < 52502
    · have hc := congrArg Prod.fst pass_5_c20
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_5 M_5_gt ps_5 5 ps_5_cov 2500 50002 67986562722705182492689434844939965415128647023467377568841379513411858282200237761073454764688078038 [] A B (by omega) (by rw [show 50002 - 1 = 50001 by rfl]; exact fac_5_20.symm) (by omega) h20 hEq
      simp [hc] at hm
    by_cases h21 : A < 55002
    · have hc := congrArg Prod.fst pass_5_c21
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_5 M_5_gt ps_5 5 ps_5_cov 2500 52502 18535459979967705754442544911375849729783614018445322505105474236521171607784965223365731746846774851 [] A B (by omega) (by rw [show 52502 - 1 = 52501 by rfl]; exact fac_5_21.symm) (by omega) h21 hEq
      simp [hc] at hm
    by_cases h22 : A < 57502
    · have hc := congrArg Prod.fst pass_5_c22
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_5 M_5_gt ps_5 5 ps_5_cov 2500 55002 7061399988684157089884972630220191084864794516992176069712290074411850946173458071272893792181599411 [] A B (by omega) (by rw [show 55002 - 1 = 55001 by rfl]; exact fac_5_22.symm) (by omega) h22 hEq
      simp [hc] at hm
    by_cases h23 : A < 60002
    · have hc := congrArg Prod.fst pass_5_c23
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_5 M_5_gt ps_5 5 ps_5_cov 2500 57502 29725648641671880175842604159824828966222983672735744864134043982835258913482922711924677296189905370 [] A B (by omega) (by rw [show 57502 - 1 = 57501 by rfl]; exact fac_5_23.symm) (by omega) h23 hEq
      simp [hc] at hm
    by_cases h24 : A < 62502
    · have hc := congrArg Prod.fst pass_5_c24
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_5 M_5_gt ps_5 5 ps_5_cov 2500 60002 59709900535413196164596242411429864909738398837694608420986643743519755328026089973543853404534578141 [] A B (by omega) (by rw [show 60002 - 1 = 60001 by rfl]; exact fac_5_24.symm) (by omega) h24 hEq
      simp [hc] at hm
    by_cases h25 : A < 65002
    · have hc := congrArg Prod.fst pass_5_c25
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_5 M_5_gt ps_5 5 ps_5_cov 2500 62502 19084456555200784405100170517884505891926222636487587831487664877687079001007222057939027057686642285 [] A B (by omega) (by rw [show 62502 - 1 = 62501 by rfl]; exact fac_5_25.symm) (by omega) h25 hEq
      simp [hc] at hm
    by_cases h26 : A < 67502
    · have hc := congrArg Prod.fst pass_5_c26
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_5 M_5_gt ps_5 5 ps_5_cov 2500 65002 7324087409934063532239040210598079799388609835349394167782726344088973404399462644365535545318316098 [] A B (by omega) (by rw [show 65002 - 1 = 65001 by rfl]; exact fac_5_26.symm) (by omega) h26 hEq
      simp [hc] at hm
    by_cases h27 : A < 70002
    · have hc := congrArg Prod.fst pass_5_c27
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_5 M_5_gt ps_5 5 ps_5_cov 2500 67502 17910542207865236660327982833202504562270523552111972106978629781751993797887445058159840784822691956 [] A B (by omega) (by rw [show 67502 - 1 = 67501 by rfl]; exact fac_5_27.symm) (by omega) h27 hEq
      simp [hc] at hm
    by_cases h28 : A < 72502
    · have hc := congrArg Prod.fst pass_5_c28
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_5 M_5_gt ps_5 5 ps_5_cov 2500 70002 13718916058885768062610987126545907951567767571220794936156948422488217848298000563869430680143954301 [] A B (by omega) (by rw [show 70002 - 1 = 70001 by rfl]; exact fac_5_28.symm) (by omega) h28 hEq
      simp [hc] at hm
    by_cases h29 : A < 75002
    · have hc := congrArg Prod.fst pass_5_c29
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_5 M_5_gt ps_5 5 ps_5_cov 2500 72502 51867448974998367153434505043017956085498664675205398524413687691400229863119096496103456873260638620 [] A B (by omega) (by rw [show 72502 - 1 = 72501 by rfl]; exact fac_5_29.symm) (by omega) h29 hEq
      simp [hc] at hm
    by_cases h30 : A < 77502
    · have hc := congrArg Prod.fst pass_5_c30
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_5 M_5_gt ps_5 5 ps_5_cov 2500 75002 30827430932453691431181873503135219238859099580544376062102735202927309194338540360557749046188299123 [] A B (by omega) (by rw [show 75002 - 1 = 75001 by rfl]; exact fac_5_30.symm) (by omega) h30 hEq
      simp [hc] at hm
    by_cases h31 : A < 80002
    · have hc := congrArg Prod.fst pass_5_c31
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_5 M_5_gt ps_5 5 ps_5_cov 2500 77502 57759224202818717651986177714236008059333466469128283702434528387694384994989012162571320154304382279 [] A B (by omega) (by rw [show 77502 - 1 = 77501 by rfl]; exact fac_5_31.symm) (by omega) h31 hEq
      simp [hc] at hm
    by_cases h32 : A < 82502
    · have hc := congrArg Prod.fst pass_5_c32
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_5 M_5_gt ps_5 5 ps_5_cov 2500 80002 76268808572370968582372429818875990551227584353548727148924688978147090099462815885797563349811511001 [] A B (by omega) (by rw [show 80002 - 1 = 80001 by rfl]; exact fac_5_32.symm) (by omega) h32 hEq
      simp [hc] at hm
    by_cases h33 : A < 85002
    · have hc := congrArg Prod.fst pass_5_c33
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_5 M_5_gt ps_5 5 ps_5_cov 2500 82502 37211446252497856278681951833973383374761762352991198773639523879645578023479333606658898704196566059 [] A B (by omega) (by rw [show 82502 - 1 = 82501 by rfl]; exact fac_5_33.symm) (by omega) h33 hEq
      simp [hc] at hm
    by_cases h34 : A < 87502
    · have hc := congrArg Prod.fst pass_5_c34
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_5 M_5_gt ps_5 5 ps_5_cov 2500 85002 4131145627970761899448338941804795633573508759691371281354354185484147412551265096168839755317935691 [] A B (by omega) (by rw [show 85002 - 1 = 85001 by rfl]; exact fac_5_34.symm) (by omega) h34 hEq
      simp [hc] at hm
    by_cases h35 : A < 90002
    · have hc := congrArg Prod.fst pass_5_c35
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_5 M_5_gt ps_5 5 ps_5_cov 2500 87502 22379549172431189885347629689089239251631742085711678824148439964340331327326225771650730667179869799 [] A B (by omega) (by rw [show 87502 - 1 = 87501 by rfl]; exact fac_5_35.symm) (by omega) h35 hEq
      simp [hc] at hm
    by_cases h36 : A < 92502
    · have hc := congrArg Prod.fst pass_5_c36
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_5 M_5_gt ps_5 5 ps_5_cov 2500 90002 72249071446981869964274793573017994314266269515873094194414378797342344985484502144714108489205503742 [] A B (by omega) (by rw [show 90002 - 1 = 90001 by rfl]; exact fac_5_36.symm) (by omega) h36 hEq
      simp [hc] at hm
    by_cases h37 : A < 95002
    · have hc := congrArg Prod.fst pass_5_c37
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_5 M_5_gt ps_5 5 ps_5_cov 2500 92502 76554257819883626542636417961641771797331353400079153442234860802272325571255143846327381283158263421 [] A B (by omega) (by rw [show 92502 - 1 = 92501 by rfl]; exact fac_5_37.symm) (by omega) h37 hEq
      simp [hc] at hm
    by_cases h38 : A < 97502
    · have hc := congrArg Prod.fst pass_5_c38
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_5 M_5_gt ps_5 5 ps_5_cov 2500 95002 32382271366215080392888559791075892900891593297825683697490359853387636667644678094759500901998230523 [] A B (by omega) (by rw [show 95002 - 1 = 95001 by rfl]; exact fac_5_38.symm) (by omega) h38 hEq
      simp [hc] at hm
    by_cases h39 : A < 100002
    · have hc := congrArg Prod.fst pass_5_c39
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_5 M_5_gt ps_5 5 ps_5_cov 2500 97502 33327283473467005325591279816786484825258361290414505146533055418609477764647704546209768836390865785 [] A B (by omega) (by rw [show 97502 - 1 = 97501 by rfl]; exact fac_5_39.symm) (by omega) h39 hEq
      simp [hc] at hm
    by_cases h40 : A < 102502
    · have hc := congrArg Prod.fst pass_5_c40
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_5 M_5_gt ps_5 5 ps_5_cov 2500 100002 83617465245076165470956245519444741794076390401546167642559630798676113399632689600856261479091800732 [] A B (by omega) (by rw [show 100002 - 1 = 100001 by rfl]; exact fac_5_40.symm) (by omega) h40 hEq
      simp [hc] at hm
    by_cases h41 : A < 105002
    · have hc := congrArg Prod.fst pass_5_c41
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_5 M_5_gt ps_5 5 ps_5_cov 2500 102502 84625176157662009605761533401846921023351030503577898202691243377632636036755093563873606028827062433 [] A B (by omega) (by rw [show 102502 - 1 = 102501 by rfl]; exact fac_5_41.symm) (by omega) h41 hEq
      simp [hc] at hm
    by_cases h42 : A < 107502
    · have hc := congrArg Prod.fst pass_5_c42
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_5 M_5_gt ps_5 5 ps_5_cov 2500 105002 20552408451815560900707300109819059209511350877049843996295562143845640382671408429836009492882231723 [] A B (by omega) (by rw [show 105002 - 1 = 105001 by rfl]; exact fac_5_42.symm) (by omega) h42 hEq
      simp [hc] at hm
    by_cases h43 : A < 110002
    · have hc := congrArg Prod.fst pass_5_c43
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_5 M_5_gt ps_5 5 ps_5_cov 2500 107502 5376191495129832577858123071365655625559319249320126546148271695386194548460508446195869914269035231 [] A B (by omega) (by rw [show 107502 - 1 = 107501 by rfl]; exact fac_5_43.symm) (by omega) h43 hEq
      simp [hc] at hm
    have hc := congrArg Prod.fst pass_5_c44
    rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
    have hm := filterLeafPassMulti_mem M_5 M_5_gt ps_5 5 ps_5_cov 1999 110002 40236281188762083538629642968910256504027205357335634626675037687802845981053970301658248728758547124 [] A B (by omega) (by rw [show 110002 - 1 = 110001 by rfl]; exact fac_5_44.symm) (by omega) (by omega) hEq
    simp [hc] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  have hlt : A.factorial < ∏ i ∈ Finset.range 5, (A + 1 + i) := by rcases hmem with rfl | rfl <;> decide
  have hge : ∏ i ∈ Finset.range 5, (A + 1 + i) ≤ A.factorial := by
    rw [hEq]
    exact Finset.prod_le_prod' fun i _ => by omega
  omega

private lemma cov_8_00 : allCover leaf_8_00 8 112181 5 112181 0 = true := by
  have hcov : allCoverEven leaf_8_00 8 112181 5 56087 0 = true := by
    have h0 := leaf_8_00_c0
    have h1 : allCoverEven leaf_8_00 8 112181 5 12000 0 = true := by rw [show 12000 = 6000 + 6000 by rfl, allCoverEven_add]; simp [h0, leaf_8_00_c1]
    have h2 : allCoverEven leaf_8_00 8 112181 5 18000 0 = true := by rw [show 18000 = 12000 + 6000 by rfl, allCoverEven_add]; simp [h1, leaf_8_00_c2]
    have h3 : allCoverEven leaf_8_00 8 112181 5 24000 0 = true := by rw [show 24000 = 18000 + 6000 by rfl, allCoverEven_add]; simp [h2, leaf_8_00_c3]
    have h4 : allCoverEven leaf_8_00 8 112181 5 30000 0 = true := by rw [show 30000 = 24000 + 6000 by rfl, allCoverEven_add]; simp [h3, leaf_8_00_c4]
    have h5 : allCoverEven leaf_8_00 8 112181 5 36000 0 = true := by rw [show 36000 = 30000 + 6000 by rfl, allCoverEven_add]; simp [h4, leaf_8_00_c5]
    have h6 : allCoverEven leaf_8_00 8 112181 5 42000 0 = true := by rw [show 42000 = 36000 + 6000 by rfl, allCoverEven_add]; simp [h5, leaf_8_00_c6]
    have h7 : allCoverEven leaf_8_00 8 112181 5 48000 0 = true := by rw [show 48000 = 42000 + 6000 by rfl, allCoverEven_add]; simp [h6, leaf_8_00_c7]
    have h8 : allCoverEven leaf_8_00 8 112181 5 54000 0 = true := by rw [show 54000 = 48000 + 6000 by rfl, allCoverEven_add]; simp [h7, leaf_8_00_c8]
    have h9 : allCoverEven leaf_8_00 8 112181 5 56087 0 = true := by rw [show 56087 = 54000 + 2087 by rfl, allCoverEven_add]; simp [h8, leaf_8_00_c9]
    exact h9
  exact allCover_of_even leaf_8_00 8 112181 5 (by decide) (by simp) leaf_8_00_zero hcov

private lemma cov_8_01 : allCover leaf_8_01 8 112247 5 112247 0 = true := by
  have hcov : allCoverEven leaf_8_01 8 112247 5 56120 0 = true := by
    have h0 := leaf_8_01_c0
    have h1 : allCoverEven leaf_8_01 8 112247 5 12000 0 = true := by rw [show 12000 = 6000 + 6000 by rfl, allCoverEven_add]; simp [h0, leaf_8_01_c1]
    have h2 : allCoverEven leaf_8_01 8 112247 5 18000 0 = true := by rw [show 18000 = 12000 + 6000 by rfl, allCoverEven_add]; simp [h1, leaf_8_01_c2]
    have h3 : allCoverEven leaf_8_01 8 112247 5 24000 0 = true := by rw [show 24000 = 18000 + 6000 by rfl, allCoverEven_add]; simp [h2, leaf_8_01_c3]
    have h4 : allCoverEven leaf_8_01 8 112247 5 30000 0 = true := by rw [show 30000 = 24000 + 6000 by rfl, allCoverEven_add]; simp [h3, leaf_8_01_c4]
    have h5 : allCoverEven leaf_8_01 8 112247 5 36000 0 = true := by rw [show 36000 = 30000 + 6000 by rfl, allCoverEven_add]; simp [h4, leaf_8_01_c5]
    have h6 : allCoverEven leaf_8_01 8 112247 5 42000 0 = true := by rw [show 42000 = 36000 + 6000 by rfl, allCoverEven_add]; simp [h5, leaf_8_01_c6]
    have h7 : allCoverEven leaf_8_01 8 112247 5 48000 0 = true := by rw [show 48000 = 42000 + 6000 by rfl, allCoverEven_add]; simp [h6, leaf_8_01_c7]
    have h8 : allCoverEven leaf_8_01 8 112247 5 54000 0 = true := by rw [show 54000 = 48000 + 6000 by rfl, allCoverEven_add]; simp [h7, leaf_8_01_c8]
    have h9 : allCoverEven leaf_8_01 8 112247 5 56120 0 = true := by rw [show 56120 = 54000 + 2120 by rfl, allCoverEven_add]; simp [h8, leaf_8_01_c9]
    exact h9
  exact allCover_of_even leaf_8_01 8 112247 5 (by decide) (by simp) leaf_8_01_zero hcov

private lemma cov_8_02 : allCover leaf_8_02 8 112601 5 112601 0 = true := by
  have hcov : allCoverEven leaf_8_02 8 112601 5 56297 0 = true := by
    have h0 := leaf_8_02_c0
    have h1 : allCoverEven leaf_8_02 8 112601 5 12000 0 = true := by rw [show 12000 = 6000 + 6000 by rfl, allCoverEven_add]; simp [h0, leaf_8_02_c1]
    have h2 : allCoverEven leaf_8_02 8 112601 5 18000 0 = true := by rw [show 18000 = 12000 + 6000 by rfl, allCoverEven_add]; simp [h1, leaf_8_02_c2]
    have h3 : allCoverEven leaf_8_02 8 112601 5 24000 0 = true := by rw [show 24000 = 18000 + 6000 by rfl, allCoverEven_add]; simp [h2, leaf_8_02_c3]
    have h4 : allCoverEven leaf_8_02 8 112601 5 30000 0 = true := by rw [show 30000 = 24000 + 6000 by rfl, allCoverEven_add]; simp [h3, leaf_8_02_c4]
    have h5 : allCoverEven leaf_8_02 8 112601 5 36000 0 = true := by rw [show 36000 = 30000 + 6000 by rfl, allCoverEven_add]; simp [h4, leaf_8_02_c5]
    have h6 : allCoverEven leaf_8_02 8 112601 5 42000 0 = true := by rw [show 42000 = 36000 + 6000 by rfl, allCoverEven_add]; simp [h5, leaf_8_02_c6]
    have h7 : allCoverEven leaf_8_02 8 112601 5 48000 0 = true := by rw [show 48000 = 42000 + 6000 by rfl, allCoverEven_add]; simp [h6, leaf_8_02_c7]
    have h8 : allCoverEven leaf_8_02 8 112601 5 54000 0 = true := by rw [show 54000 = 48000 + 6000 by rfl, allCoverEven_add]; simp [h7, leaf_8_02_c8]
    have h9 : allCoverEven leaf_8_02 8 112601 5 56297 0 = true := by rw [show 56297 = 54000 + 2297 by rfl, allCoverEven_add]; simp [h8, leaf_8_02_c9]
    exact h9
  exact allCover_of_even leaf_8_02 8 112601 5 (by decide) (by simp) leaf_8_02_zero hcov

private lemma cov_8_03 : allCover leaf_8_03 8 112241 5 112241 0 = true := by
  have hcov : allCoverEven leaf_8_03 8 112241 5 56117 0 = true := by
    have h0 := leaf_8_03_c0
    have h1 : allCoverEven leaf_8_03 8 112241 5 12000 0 = true := by rw [show 12000 = 6000 + 6000 by rfl, allCoverEven_add]; simp [h0, leaf_8_03_c1]
    have h2 : allCoverEven leaf_8_03 8 112241 5 18000 0 = true := by rw [show 18000 = 12000 + 6000 by rfl, allCoverEven_add]; simp [h1, leaf_8_03_c2]
    have h3 : allCoverEven leaf_8_03 8 112241 5 24000 0 = true := by rw [show 24000 = 18000 + 6000 by rfl, allCoverEven_add]; simp [h2, leaf_8_03_c3]
    have h4 : allCoverEven leaf_8_03 8 112241 5 30000 0 = true := by rw [show 30000 = 24000 + 6000 by rfl, allCoverEven_add]; simp [h3, leaf_8_03_c4]
    have h5 : allCoverEven leaf_8_03 8 112241 5 36000 0 = true := by rw [show 36000 = 30000 + 6000 by rfl, allCoverEven_add]; simp [h4, leaf_8_03_c5]
    have h6 : allCoverEven leaf_8_03 8 112241 5 42000 0 = true := by rw [show 42000 = 36000 + 6000 by rfl, allCoverEven_add]; simp [h5, leaf_8_03_c6]
    have h7 : allCoverEven leaf_8_03 8 112241 5 48000 0 = true := by rw [show 48000 = 42000 + 6000 by rfl, allCoverEven_add]; simp [h6, leaf_8_03_c7]
    have h8 : allCoverEven leaf_8_03 8 112241 5 54000 0 = true := by rw [show 54000 = 48000 + 6000 by rfl, allCoverEven_add]; simp [h7, leaf_8_03_c8]
    have h9 : allCoverEven leaf_8_03 8 112241 5 56117 0 = true := by rw [show 56117 = 54000 + 2117 by rfl, allCoverEven_add]; simp [h8, leaf_8_03_c9]
    exact h9
  exact allCover_of_even leaf_8_03 8 112241 5 (by decide) (by simp) leaf_8_03_zero hcov

private lemma cov_8_04 : allCover leaf_8_04 8 112429 5 112429 0 = true := by
  have hcov : allCoverEven leaf_8_04 8 112429 5 56211 0 = true := by
    have h0 := leaf_8_04_c0
    have h1 : allCoverEven leaf_8_04 8 112429 5 12000 0 = true := by rw [show 12000 = 6000 + 6000 by rfl, allCoverEven_add]; simp [h0, leaf_8_04_c1]
    have h2 : allCoverEven leaf_8_04 8 112429 5 18000 0 = true := by rw [show 18000 = 12000 + 6000 by rfl, allCoverEven_add]; simp [h1, leaf_8_04_c2]
    have h3 : allCoverEven leaf_8_04 8 112429 5 24000 0 = true := by rw [show 24000 = 18000 + 6000 by rfl, allCoverEven_add]; simp [h2, leaf_8_04_c3]
    have h4 : allCoverEven leaf_8_04 8 112429 5 30000 0 = true := by rw [show 30000 = 24000 + 6000 by rfl, allCoverEven_add]; simp [h3, leaf_8_04_c4]
    have h5 : allCoverEven leaf_8_04 8 112429 5 36000 0 = true := by rw [show 36000 = 30000 + 6000 by rfl, allCoverEven_add]; simp [h4, leaf_8_04_c5]
    have h6 : allCoverEven leaf_8_04 8 112429 5 42000 0 = true := by rw [show 42000 = 36000 + 6000 by rfl, allCoverEven_add]; simp [h5, leaf_8_04_c6]
    have h7 : allCoverEven leaf_8_04 8 112429 5 48000 0 = true := by rw [show 48000 = 42000 + 6000 by rfl, allCoverEven_add]; simp [h6, leaf_8_04_c7]
    have h8 : allCoverEven leaf_8_04 8 112429 5 54000 0 = true := by rw [show 54000 = 48000 + 6000 by rfl, allCoverEven_add]; simp [h7, leaf_8_04_c8]
    have h9 : allCoverEven leaf_8_04 8 112429 5 56211 0 = true := by rw [show 56211 = 54000 + 2211 by rfl, allCoverEven_add]; simp [h8, leaf_8_04_c9]
    exact h9
  exact allCover_of_even leaf_8_04 8 112429 5 (by decide) (by simp) leaf_8_04_zero hcov

private lemma cov_8_05 : allCover leaf_8_05 8 112139 5 112139 0 = true := by
  have hcov : allCoverEven leaf_8_05 8 112139 5 56066 0 = true := by
    have h0 := leaf_8_05_c0
    have h1 : allCoverEven leaf_8_05 8 112139 5 12000 0 = true := by rw [show 12000 = 6000 + 6000 by rfl, allCoverEven_add]; simp [h0, leaf_8_05_c1]
    have h2 : allCoverEven leaf_8_05 8 112139 5 18000 0 = true := by rw [show 18000 = 12000 + 6000 by rfl, allCoverEven_add]; simp [h1, leaf_8_05_c2]
    have h3 : allCoverEven leaf_8_05 8 112139 5 24000 0 = true := by rw [show 24000 = 18000 + 6000 by rfl, allCoverEven_add]; simp [h2, leaf_8_05_c3]
    have h4 : allCoverEven leaf_8_05 8 112139 5 30000 0 = true := by rw [show 30000 = 24000 + 6000 by rfl, allCoverEven_add]; simp [h3, leaf_8_05_c4]
    have h5 : allCoverEven leaf_8_05 8 112139 5 36000 0 = true := by rw [show 36000 = 30000 + 6000 by rfl, allCoverEven_add]; simp [h4, leaf_8_05_c5]
    have h6 : allCoverEven leaf_8_05 8 112139 5 42000 0 = true := by rw [show 42000 = 36000 + 6000 by rfl, allCoverEven_add]; simp [h5, leaf_8_05_c6]
    have h7 : allCoverEven leaf_8_05 8 112139 5 48000 0 = true := by rw [show 48000 = 42000 + 6000 by rfl, allCoverEven_add]; simp [h6, leaf_8_05_c7]
    have h8 : allCoverEven leaf_8_05 8 112139 5 54000 0 = true := by rw [show 54000 = 48000 + 6000 by rfl, allCoverEven_add]; simp [h7, leaf_8_05_c8]
    have h9 : allCoverEven leaf_8_05 8 112139 5 56066 0 = true := by rw [show 56066 = 54000 + 2066 by rfl, allCoverEven_add]; simp [h8, leaf_8_05_c9]
    exact h9
  exact allCover_of_even leaf_8_05 8 112139 5 (by decide) (by simp) leaf_8_05_zero hcov

private lemma cov_8_06 : allCover leaf_8_06 8 112291 5 112291 0 = true := by
  have hcov : allCoverEven leaf_8_06 8 112291 5 56142 0 = true := by
    have h0 := leaf_8_06_c0
    have h1 : allCoverEven leaf_8_06 8 112291 5 12000 0 = true := by rw [show 12000 = 6000 + 6000 by rfl, allCoverEven_add]; simp [h0, leaf_8_06_c1]
    have h2 : allCoverEven leaf_8_06 8 112291 5 18000 0 = true := by rw [show 18000 = 12000 + 6000 by rfl, allCoverEven_add]; simp [h1, leaf_8_06_c2]
    have h3 : allCoverEven leaf_8_06 8 112291 5 24000 0 = true := by rw [show 24000 = 18000 + 6000 by rfl, allCoverEven_add]; simp [h2, leaf_8_06_c3]
    have h4 : allCoverEven leaf_8_06 8 112291 5 30000 0 = true := by rw [show 30000 = 24000 + 6000 by rfl, allCoverEven_add]; simp [h3, leaf_8_06_c4]
    have h5 : allCoverEven leaf_8_06 8 112291 5 36000 0 = true := by rw [show 36000 = 30000 + 6000 by rfl, allCoverEven_add]; simp [h4, leaf_8_06_c5]
    have h6 : allCoverEven leaf_8_06 8 112291 5 42000 0 = true := by rw [show 42000 = 36000 + 6000 by rfl, allCoverEven_add]; simp [h5, leaf_8_06_c6]
    have h7 : allCoverEven leaf_8_06 8 112291 5 48000 0 = true := by rw [show 48000 = 42000 + 6000 by rfl, allCoverEven_add]; simp [h6, leaf_8_06_c7]
    have h8 : allCoverEven leaf_8_06 8 112291 5 54000 0 = true := by rw [show 54000 = 48000 + 6000 by rfl, allCoverEven_add]; simp [h7, leaf_8_06_c8]
    have h9 : allCoverEven leaf_8_06 8 112291 5 56142 0 = true := by rw [show 56142 = 54000 + 2142 by rfl, allCoverEven_add]; simp [h8, leaf_8_06_c9]
    exact h9
  exact allCover_of_even leaf_8_06 8 112291 5 (by decide) (by simp) leaf_8_06_zero hcov

private lemma cov_8_07 : allCover leaf_8_07 8 112559 5 112559 0 = true := by
  have hcov : allCoverEven leaf_8_07 8 112559 5 56276 0 = true := by
    have h0 := leaf_8_07_c0
    have h1 : allCoverEven leaf_8_07 8 112559 5 12000 0 = true := by rw [show 12000 = 6000 + 6000 by rfl, allCoverEven_add]; simp [h0, leaf_8_07_c1]
    have h2 : allCoverEven leaf_8_07 8 112559 5 18000 0 = true := by rw [show 18000 = 12000 + 6000 by rfl, allCoverEven_add]; simp [h1, leaf_8_07_c2]
    have h3 : allCoverEven leaf_8_07 8 112559 5 24000 0 = true := by rw [show 24000 = 18000 + 6000 by rfl, allCoverEven_add]; simp [h2, leaf_8_07_c3]
    have h4 : allCoverEven leaf_8_07 8 112559 5 30000 0 = true := by rw [show 30000 = 24000 + 6000 by rfl, allCoverEven_add]; simp [h3, leaf_8_07_c4]
    have h5 : allCoverEven leaf_8_07 8 112559 5 36000 0 = true := by rw [show 36000 = 30000 + 6000 by rfl, allCoverEven_add]; simp [h4, leaf_8_07_c5]
    have h6 : allCoverEven leaf_8_07 8 112559 5 42000 0 = true := by rw [show 42000 = 36000 + 6000 by rfl, allCoverEven_add]; simp [h5, leaf_8_07_c6]
    have h7 : allCoverEven leaf_8_07 8 112559 5 48000 0 = true := by rw [show 48000 = 42000 + 6000 by rfl, allCoverEven_add]; simp [h6, leaf_8_07_c7]
    have h8 : allCoverEven leaf_8_07 8 112559 5 54000 0 = true := by rw [show 54000 = 48000 + 6000 by rfl, allCoverEven_add]; simp [h7, leaf_8_07_c8]
    have h9 : allCoverEven leaf_8_07 8 112559 5 56276 0 = true := by rw [show 56276 = 54000 + 2276 by rfl, allCoverEven_add]; simp [h8, leaf_8_07_c9]
    exact h9
  exact allCover_of_even leaf_8_07 8 112559 5 (by decide) (by simp) leaf_8_07_zero hcov

private lemma cov_8_08 : allCover leaf_8_08 8 112481 5 112481 0 = true := by
  have hcov : allCoverEven leaf_8_08 8 112481 5 56237 0 = true := by
    have h0 := leaf_8_08_c0
    have h1 : allCoverEven leaf_8_08 8 112481 5 12000 0 = true := by rw [show 12000 = 6000 + 6000 by rfl, allCoverEven_add]; simp [h0, leaf_8_08_c1]
    have h2 : allCoverEven leaf_8_08 8 112481 5 18000 0 = true := by rw [show 18000 = 12000 + 6000 by rfl, allCoverEven_add]; simp [h1, leaf_8_08_c2]
    have h3 : allCoverEven leaf_8_08 8 112481 5 24000 0 = true := by rw [show 24000 = 18000 + 6000 by rfl, allCoverEven_add]; simp [h2, leaf_8_08_c3]
    have h4 : allCoverEven leaf_8_08 8 112481 5 30000 0 = true := by rw [show 30000 = 24000 + 6000 by rfl, allCoverEven_add]; simp [h3, leaf_8_08_c4]
    have h5 : allCoverEven leaf_8_08 8 112481 5 36000 0 = true := by rw [show 36000 = 30000 + 6000 by rfl, allCoverEven_add]; simp [h4, leaf_8_08_c5]
    have h6 : allCoverEven leaf_8_08 8 112481 5 42000 0 = true := by rw [show 42000 = 36000 + 6000 by rfl, allCoverEven_add]; simp [h5, leaf_8_08_c6]
    have h7 : allCoverEven leaf_8_08 8 112481 5 48000 0 = true := by rw [show 48000 = 42000 + 6000 by rfl, allCoverEven_add]; simp [h6, leaf_8_08_c7]
    have h8 : allCoverEven leaf_8_08 8 112481 5 54000 0 = true := by rw [show 54000 = 48000 + 6000 by rfl, allCoverEven_add]; simp [h7, leaf_8_08_c8]
    have h9 : allCoverEven leaf_8_08 8 112481 5 56237 0 = true := by rw [show 56237 = 54000 + 2237 by rfl, allCoverEven_add]; simp [h8, leaf_8_08_c9]
    exact h9
  exact allCover_of_even leaf_8_08 8 112481 5 (by decide) (by simp) leaf_8_08_zero hcov

private lemma cov_8_09 : allCover leaf_8_09 8 112031 5 112031 0 = true := by
  have hcov : allCoverEven leaf_8_09 8 112031 5 56012 0 = true := by
    have h0 := leaf_8_09_c0
    have h1 : allCoverEven leaf_8_09 8 112031 5 12000 0 = true := by rw [show 12000 = 6000 + 6000 by rfl, allCoverEven_add]; simp [h0, leaf_8_09_c1]
    have h2 : allCoverEven leaf_8_09 8 112031 5 18000 0 = true := by rw [show 18000 = 12000 + 6000 by rfl, allCoverEven_add]; simp [h1, leaf_8_09_c2]
    have h3 : allCoverEven leaf_8_09 8 112031 5 24000 0 = true := by rw [show 24000 = 18000 + 6000 by rfl, allCoverEven_add]; simp [h2, leaf_8_09_c3]
    have h4 : allCoverEven leaf_8_09 8 112031 5 30000 0 = true := by rw [show 30000 = 24000 + 6000 by rfl, allCoverEven_add]; simp [h3, leaf_8_09_c4]
    have h5 : allCoverEven leaf_8_09 8 112031 5 36000 0 = true := by rw [show 36000 = 30000 + 6000 by rfl, allCoverEven_add]; simp [h4, leaf_8_09_c5]
    have h6 : allCoverEven leaf_8_09 8 112031 5 42000 0 = true := by rw [show 42000 = 36000 + 6000 by rfl, allCoverEven_add]; simp [h5, leaf_8_09_c6]
    have h7 : allCoverEven leaf_8_09 8 112031 5 48000 0 = true := by rw [show 48000 = 42000 + 6000 by rfl, allCoverEven_add]; simp [h6, leaf_8_09_c7]
    have h8 : allCoverEven leaf_8_09 8 112031 5 54000 0 = true := by rw [show 54000 = 48000 + 6000 by rfl, allCoverEven_add]; simp [h7, leaf_8_09_c8]
    have h9 : allCoverEven leaf_8_09 8 112031 5 56012 0 = true := by rw [show 56012 = 54000 + 2012 by rfl, allCoverEven_add]; simp [h8, leaf_8_09_c9]
    exact h9
  exact allCover_of_even leaf_8_09 8 112031 5 (by decide) (by simp) leaf_8_09_zero hcov

private lemma cov_8_10 : allCover leaf_8_10 8 112067 5 112067 0 = true := by
  have hcov : allCoverEven leaf_8_10 8 112067 5 56030 0 = true := by
    have h0 := leaf_8_10_c0
    have h1 : allCoverEven leaf_8_10 8 112067 5 12000 0 = true := by rw [show 12000 = 6000 + 6000 by rfl, allCoverEven_add]; simp [h0, leaf_8_10_c1]
    have h2 : allCoverEven leaf_8_10 8 112067 5 18000 0 = true := by rw [show 18000 = 12000 + 6000 by rfl, allCoverEven_add]; simp [h1, leaf_8_10_c2]
    have h3 : allCoverEven leaf_8_10 8 112067 5 24000 0 = true := by rw [show 24000 = 18000 + 6000 by rfl, allCoverEven_add]; simp [h2, leaf_8_10_c3]
    have h4 : allCoverEven leaf_8_10 8 112067 5 30000 0 = true := by rw [show 30000 = 24000 + 6000 by rfl, allCoverEven_add]; simp [h3, leaf_8_10_c4]
    have h5 : allCoverEven leaf_8_10 8 112067 5 36000 0 = true := by rw [show 36000 = 30000 + 6000 by rfl, allCoverEven_add]; simp [h4, leaf_8_10_c5]
    have h6 : allCoverEven leaf_8_10 8 112067 5 42000 0 = true := by rw [show 42000 = 36000 + 6000 by rfl, allCoverEven_add]; simp [h5, leaf_8_10_c6]
    have h7 : allCoverEven leaf_8_10 8 112067 5 48000 0 = true := by rw [show 48000 = 42000 + 6000 by rfl, allCoverEven_add]; simp [h6, leaf_8_10_c7]
    have h8 : allCoverEven leaf_8_10 8 112067 5 54000 0 = true := by rw [show 54000 = 48000 + 6000 by rfl, allCoverEven_add]; simp [h7, leaf_8_10_c8]
    have h9 : allCoverEven leaf_8_10 8 112067 5 56030 0 = true := by rw [show 56030 = 54000 + 2030 by rfl, allCoverEven_add]; simp [h8, leaf_8_10_c9]
    exact h9
  exact allCover_of_even leaf_8_10 8 112067 5 (by decide) (by simp) leaf_8_10_zero hcov

private lemma M_8_gt : 1 < M_8 := by decide +kernel

private lemma ps_8_dvd : ∀ x ∈ ps_8, 1 < x.1 ∧ x.1 ∣ M_8 := by decide +kernel

private lemma ps_8_cov : ∀ x ∈ ps_8, 1 < x.1 ∧ x.1 ∣ M_8 ∧ allCover x.2.2 8 x.1 x.2.1 x.1 0 = true := by
  intro x hx
  have hd := ps_8_dvd x hx
  simp only [ps_8, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨hd.1, hd.2, cov_8_00⟩
  · exact ⟨hd.1, hd.2, cov_8_01⟩
  · exact ⟨hd.1, hd.2, cov_8_02⟩
  · exact ⟨hd.1, hd.2, cov_8_03⟩
  · exact ⟨hd.1, hd.2, cov_8_04⟩
  · exact ⟨hd.1, hd.2, cov_8_05⟩
  · exact ⟨hd.1, hd.2, cov_8_06⟩
  · exact ⟨hd.1, hd.2, cov_8_07⟩
  · exact ⟨hd.1, hd.2, cov_8_08⟩
  · exact ⟨hd.1, hd.2, cov_8_09⟩
  · exact ⟨hd.1, hd.2, cov_8_10⟩

private lemma fac_8_0 : (2 - 1).factorial % M_8 = 1 := by simp [Nat.mod_eq_of_lt M_8_gt]

private lemma fac_8_1 : (2501).factorial % M_8 = 7469332490306454842318903180697806690678117871704561364 := by
  have h := congrArg Prod.snd pass_8_c0
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_8 M_8_gt 2500 2 1 (by omega)
    (by rw [show 2 - 1 = 1 by rfl]; exact fac_8_0.symm)
  rw [show 2 - 1 + 2500 = 2501 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_8_2 : (5001).factorial % M_8 = 4591380957816637149056155172199048930699292750065919340 := by
  have h := congrArg Prod.snd pass_8_c1
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_8 M_8_gt 2500 2502 7469332490306454842318903180697806690678117871704561364 (by omega)
    (by rw [show 2502 - 1 = 2501 by rfl]; exact fac_8_1.symm)
  rw [show 2502 - 1 + 2500 = 5001 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_8_3 : (7501).factorial % M_8 = 23280101036846925216858108955956971074698466738033519656 := by
  have h := congrArg Prod.snd pass_8_c2
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_8 M_8_gt 2500 5002 4591380957816637149056155172199048930699292750065919340 (by omega)
    (by rw [show 5002 - 1 = 5001 by rfl]; exact fac_8_2.symm)
  rw [show 5002 - 1 + 2500 = 7501 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_8_4 : (10001).factorial % M_8 = 12597065953496046710385248040776761190855713073457561576 := by
  have h := congrArg Prod.snd pass_8_c3
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_8 M_8_gt 2500 7502 23280101036846925216858108955956971074698466738033519656 (by omega)
    (by rw [show 7502 - 1 = 7501 by rfl]; exact fac_8_3.symm)
  rw [show 7502 - 1 + 2500 = 10001 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_8_5 : (12501).factorial % M_8 = 10836576852614644114167279050045555767800972061603587394 := by
  have h := congrArg Prod.snd pass_8_c4
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_8 M_8_gt 2500 10002 12597065953496046710385248040776761190855713073457561576 (by omega)
    (by rw [show 10002 - 1 = 10001 by rfl]; exact fac_8_4.symm)
  rw [show 10002 - 1 + 2500 = 12501 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_8_6 : (15001).factorial % M_8 = 19543382030220320490380332432959379018052519874053773920 := by
  have h := congrArg Prod.snd pass_8_c5
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_8 M_8_gt 2500 12502 10836576852614644114167279050045555767800972061603587394 (by omega)
    (by rw [show 12502 - 1 = 12501 by rfl]; exact fac_8_5.symm)
  rw [show 12502 - 1 + 2500 = 15001 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_8_7 : (17501).factorial % M_8 = 17461978837127497474165771914880338192643331918292596154 := by
  have h := congrArg Prod.snd pass_8_c6
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_8 M_8_gt 2500 15002 19543382030220320490380332432959379018052519874053773920 (by omega)
    (by rw [show 15002 - 1 = 15001 by rfl]; exact fac_8_6.symm)
  rw [show 15002 - 1 + 2500 = 17501 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_8_8 : (20001).factorial % M_8 = 33103794699535746538551899071491452838103624528023592397 := by
  have h := congrArg Prod.snd pass_8_c7
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_8 M_8_gt 2500 17502 17461978837127497474165771914880338192643331918292596154 (by omega)
    (by rw [show 17502 - 1 = 17501 by rfl]; exact fac_8_7.symm)
  rw [show 17502 - 1 + 2500 = 20001 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_8_9 : (22501).factorial % M_8 = 33757748142894040020153629543448613018004370800848558801 := by
  have h := congrArg Prod.snd pass_8_c8
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_8 M_8_gt 2500 20002 33103794699535746538551899071491452838103624528023592397 (by omega)
    (by rw [show 20002 - 1 = 20001 by rfl]; exact fac_8_8.symm)
  rw [show 20002 - 1 + 2500 = 22501 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_8_10 : (25001).factorial % M_8 = 11192221222360798159174275017785791081740443768922060732 := by
  have h := congrArg Prod.snd pass_8_c9
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_8 M_8_gt 2500 22502 33757748142894040020153629543448613018004370800848558801 (by omega)
    (by rw [show 22502 - 1 = 22501 by rfl]; exact fac_8_9.symm)
  rw [show 22502 - 1 + 2500 = 25001 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_8_11 : (27501).factorial % M_8 = 2422615758694967206523078147902668372824019836463457587 := by
  have h := congrArg Prod.snd pass_8_c10
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_8 M_8_gt 2500 25002 11192221222360798159174275017785791081740443768922060732 (by omega)
    (by rw [show 25002 - 1 = 25001 by rfl]; exact fac_8_10.symm)
  rw [show 25002 - 1 + 2500 = 27501 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_8_12 : (30001).factorial % M_8 = 35120029795315708644355385052852971835217262673212911259 := by
  have h := congrArg Prod.snd pass_8_c11
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_8 M_8_gt 2500 27502 2422615758694967206523078147902668372824019836463457587 (by omega)
    (by rw [show 27502 - 1 = 27501 by rfl]; exact fac_8_11.symm)
  rw [show 27502 - 1 + 2500 = 30001 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_8_13 : (32501).factorial % M_8 = 25076245952002298390043694470131693518872753797508625123 := by
  have h := congrArg Prod.snd pass_8_c12
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_8 M_8_gt 2500 30002 35120029795315708644355385052852971835217262673212911259 (by omega)
    (by rw [show 30002 - 1 = 30001 by rfl]; exact fac_8_12.symm)
  rw [show 30002 - 1 + 2500 = 32501 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_8_14 : (35001).factorial % M_8 = 22655646566248008861798103012135939165689678830390117645 := by
  have h := congrArg Prod.snd pass_8_c13
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_8 M_8_gt 2500 32502 25076245952002298390043694470131693518872753797508625123 (by omega)
    (by rw [show 32502 - 1 = 32501 by rfl]; exact fac_8_13.symm)
  rw [show 32502 - 1 + 2500 = 35001 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_8_15 : (37501).factorial % M_8 = 32153870292000982200592518453923936937887308122152701755 := by
  have h := congrArg Prod.snd pass_8_c14
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_8 M_8_gt 2500 35002 22655646566248008861798103012135939165689678830390117645 (by omega)
    (by rw [show 35002 - 1 = 35001 by rfl]; exact fac_8_14.symm)
  rw [show 35002 - 1 + 2500 = 37501 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_8_16 : (40001).factorial % M_8 = 31852900101613762887855114158168193876393738258680247497 := by
  have h := congrArg Prod.snd pass_8_c15
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_8 M_8_gt 2500 37502 32153870292000982200592518453923936937887308122152701755 (by omega)
    (by rw [show 37502 - 1 = 37501 by rfl]; exact fac_8_15.symm)
  rw [show 37502 - 1 + 2500 = 40001 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_8_17 : (42501).factorial % M_8 = 32712016636825024735165263138250169814818052935873205410 := by
  have h := congrArg Prod.snd pass_8_c16
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_8 M_8_gt 2500 40002 31852900101613762887855114158168193876393738258680247497 (by omega)
    (by rw [show 40002 - 1 = 40001 by rfl]; exact fac_8_16.symm)
  rw [show 40002 - 1 + 2500 = 42501 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_8_18 : (45001).factorial % M_8 = 9366194618483305771335955843675825823797762895473056690 := by
  have h := congrArg Prod.snd pass_8_c17
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_8 M_8_gt 2500 42502 32712016636825024735165263138250169814818052935873205410 (by omega)
    (by rw [show 42502 - 1 = 42501 by rfl]; exact fac_8_17.symm)
  rw [show 42502 - 1 + 2500 = 45001 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_8_19 : (47501).factorial % M_8 = 26320337546582038492943470411841189302334032139892485305 := by
  have h := congrArg Prod.snd pass_8_c18
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_8 M_8_gt 2500 45002 9366194618483305771335955843675825823797762895473056690 (by omega)
    (by rw [show 45002 - 1 = 45001 by rfl]; exact fac_8_18.symm)
  rw [show 45002 - 1 + 2500 = 47501 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_8_20 : (50001).factorial % M_8 = 24861625896181979235052761662282267347642184354197886778 := by
  have h := congrArg Prod.snd pass_8_c19
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_8 M_8_gt 2500 47502 26320337546582038492943470411841189302334032139892485305 (by omega)
    (by rw [show 47502 - 1 = 47501 by rfl]; exact fac_8_19.symm)
  rw [show 47502 - 1 + 2500 = 50001 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_8_21 : (52501).factorial % M_8 = 28889649967455350048546281691734417733260285297462755422 := by
  have h := congrArg Prod.snd pass_8_c20
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_8 M_8_gt 2500 50002 24861625896181979235052761662282267347642184354197886778 (by omega)
    (by rw [show 50002 - 1 = 50001 by rfl]; exact fac_8_20.symm)
  rw [show 50002 - 1 + 2500 = 52501 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_8_22 : (55001).factorial % M_8 = 14586146633137989547893048800282334935135579189081198935 := by
  have h := congrArg Prod.snd pass_8_c21
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_8 M_8_gt 2500 52502 28889649967455350048546281691734417733260285297462755422 (by omega)
    (by rw [show 52502 - 1 = 52501 by rfl]; exact fac_8_21.symm)
  rw [show 52502 - 1 + 2500 = 55001 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_8_23 : (57501).factorial % M_8 = 7067079349782156625171463069982905980017017645676603891 := by
  have h := congrArg Prod.snd pass_8_c22
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_8 M_8_gt 2500 55002 14586146633137989547893048800282334935135579189081198935 (by omega)
    (by rw [show 55002 - 1 = 55001 by rfl]; exact fac_8_22.symm)
  rw [show 55002 - 1 + 2500 = 57501 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_8_24 : (60001).factorial % M_8 = 3468109063470654614510271597509071399662383211311246719 := by
  have h := congrArg Prod.snd pass_8_c23
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_8 M_8_gt 2500 57502 7067079349782156625171463069982905980017017645676603891 (by omega)
    (by rw [show 57502 - 1 = 57501 by rfl]; exact fac_8_23.symm)
  rw [show 57502 - 1 + 2500 = 60001 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_8_25 : (62501).factorial % M_8 = 28219761488465989404809973653485467202498846060260142044 := by
  have h := congrArg Prod.snd pass_8_c24
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_8 M_8_gt 2500 60002 3468109063470654614510271597509071399662383211311246719 (by omega)
    (by rw [show 60002 - 1 = 60001 by rfl]; exact fac_8_24.symm)
  rw [show 60002 - 1 + 2500 = 62501 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_8_26 : (65001).factorial % M_8 = 18742153669351573609438232116870016119196559483560192642 := by
  have h := congrArg Prod.snd pass_8_c25
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_8 M_8_gt 2500 62502 28219761488465989404809973653485467202498846060260142044 (by omega)
    (by rw [show 62502 - 1 = 62501 by rfl]; exact fac_8_25.symm)
  rw [show 62502 - 1 + 2500 = 65001 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_8_27 : (67501).factorial % M_8 = 28540971180407373788042159235281948972855201319527672586 := by
  have h := congrArg Prod.snd pass_8_c26
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_8 M_8_gt 2500 65002 18742153669351573609438232116870016119196559483560192642 (by omega)
    (by rw [show 65002 - 1 = 65001 by rfl]; exact fac_8_26.symm)
  rw [show 65002 - 1 + 2500 = 67501 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_8_28 : (70001).factorial % M_8 = 23670620729554097853083205383783631188843521474472819879 := by
  have h := congrArg Prod.snd pass_8_c27
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_8 M_8_gt 2500 67502 28540971180407373788042159235281948972855201319527672586 (by omega)
    (by rw [show 67502 - 1 = 67501 by rfl]; exact fac_8_27.symm)
  rw [show 67502 - 1 + 2500 = 70001 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_8_29 : (72501).factorial % M_8 = 12767518818197101910399593374143359747098265976282908224 := by
  have h := congrArg Prod.snd pass_8_c28
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_8 M_8_gt 2500 70002 23670620729554097853083205383783631188843521474472819879 (by omega)
    (by rw [show 70002 - 1 = 70001 by rfl]; exact fac_8_28.symm)
  rw [show 70002 - 1 + 2500 = 72501 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_8_30 : (75001).factorial % M_8 = 31896465018067562533988070704553408355523398266602202567 := by
  have h := congrArg Prod.snd pass_8_c29
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_8 M_8_gt 2500 72502 12767518818197101910399593374143359747098265976282908224 (by omega)
    (by rw [show 72502 - 1 = 72501 by rfl]; exact fac_8_29.symm)
  rw [show 72502 - 1 + 2500 = 75001 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_8_31 : (77501).factorial % M_8 = 9335280054865760891044679121770980741427286168636743253 := by
  have h := congrArg Prod.snd pass_8_c30
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_8 M_8_gt 2500 75002 31896465018067562533988070704553408355523398266602202567 (by omega)
    (by rw [show 75002 - 1 = 75001 by rfl]; exact fac_8_30.symm)
  rw [show 75002 - 1 + 2500 = 77501 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_8_32 : (80001).factorial % M_8 = 25819290235424507200949736027257187076034256574739504816 := by
  have h := congrArg Prod.snd pass_8_c31
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_8 M_8_gt 2500 77502 9335280054865760891044679121770980741427286168636743253 (by omega)
    (by rw [show 77502 - 1 = 77501 by rfl]; exact fac_8_31.symm)
  rw [show 77502 - 1 + 2500 = 80001 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_8_33 : (82501).factorial % M_8 = 12519175417942183296748586046306046368872763787689394932 := by
  have h := congrArg Prod.snd pass_8_c32
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_8 M_8_gt 2500 80002 25819290235424507200949736027257187076034256574739504816 (by omega)
    (by rw [show 80002 - 1 = 80001 by rfl]; exact fac_8_32.symm)
  rw [show 80002 - 1 + 2500 = 82501 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_8_34 : (85001).factorial % M_8 = 10074734227783869223179630575500255075301835594862873166 := by
  have h := congrArg Prod.snd pass_8_c33
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_8 M_8_gt 2500 82502 12519175417942183296748586046306046368872763787689394932 (by omega)
    (by rw [show 82502 - 1 = 82501 by rfl]; exact fac_8_33.symm)
  rw [show 82502 - 1 + 2500 = 85001 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_8_35 : (87501).factorial % M_8 = 6775101855975443637099563154842764557783234639626104152 := by
  have h := congrArg Prod.snd pass_8_c34
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_8 M_8_gt 2500 85002 10074734227783869223179630575500255075301835594862873166 (by omega)
    (by rw [show 85002 - 1 = 85001 by rfl]; exact fac_8_34.symm)
  rw [show 85002 - 1 + 2500 = 87501 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_8_36 : (90001).factorial % M_8 = 35097724292320579745533895088373056433821437084872055736 := by
  have h := congrArg Prod.snd pass_8_c35
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_8 M_8_gt 2500 87502 6775101855975443637099563154842764557783234639626104152 (by omega)
    (by rw [show 87502 - 1 = 87501 by rfl]; exact fac_8_35.symm)
  rw [show 87502 - 1 + 2500 = 90001 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_8_37 : (92501).factorial % M_8 = 27420516843457995410233644425851121391980888074539418738 := by
  have h := congrArg Prod.snd pass_8_c36
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_8 M_8_gt 2500 90002 35097724292320579745533895088373056433821437084872055736 (by omega)
    (by rw [show 90002 - 1 = 90001 by rfl]; exact fac_8_36.symm)
  rw [show 90002 - 1 + 2500 = 92501 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_8_38 : (95001).factorial % M_8 = 34869890138229116469869931233610464455955282394800820827 := by
  have h := congrArg Prod.snd pass_8_c37
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_8 M_8_gt 2500 92502 27420516843457995410233644425851121391980888074539418738 (by omega)
    (by rw [show 92502 - 1 = 92501 by rfl]; exact fac_8_37.symm)
  rw [show 92502 - 1 + 2500 = 95001 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_8_39 : (97501).factorial % M_8 = 26836041646700449514739238579233185512975668000397815191 := by
  have h := congrArg Prod.snd pass_8_c38
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_8 M_8_gt 2500 95002 34869890138229116469869931233610464455955282394800820827 (by omega)
    (by rw [show 95002 - 1 = 95001 by rfl]; exact fac_8_38.symm)
  rw [show 95002 - 1 + 2500 = 97501 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_8_40 : (100001).factorial % M_8 = 8417338513407288933970394675813831656461722848956183873 := by
  have h := congrArg Prod.snd pass_8_c39
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_8 M_8_gt 2500 97502 26836041646700449514739238579233185512975668000397815191 (by omega)
    (by rw [show 97502 - 1 = 97501 by rfl]; exact fac_8_39.symm)
  rw [show 97502 - 1 + 2500 = 100001 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_8_41 : (102501).factorial % M_8 = 11846285444822339077385470832982491093126988927961241101 := by
  have h := congrArg Prod.snd pass_8_c40
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_8 M_8_gt 2500 100002 8417338513407288933970394675813831656461722848956183873 (by omega)
    (by rw [show 100002 - 1 = 100001 by rfl]; exact fac_8_40.symm)
  rw [show 100002 - 1 + 2500 = 102501 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_8_42 : (105001).factorial % M_8 = 4953636176525771342359223467882693622512861675078774621 := by
  have h := congrArg Prod.snd pass_8_c41
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_8 M_8_gt 2500 102502 11846285444822339077385470832982491093126988927961241101 (by omega)
    (by rw [show 102502 - 1 = 102501 by rfl]; exact fac_8_41.symm)
  rw [show 102502 - 1 + 2500 = 105001 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_8_43 : (107501).factorial % M_8 = 6524369260247326674418467871430784074127278979835617562 := by
  have h := congrArg Prod.snd pass_8_c42
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_8 M_8_gt 2500 105002 4953636176525771342359223467882693622512861675078774621 (by omega)
    (by rw [show 105002 - 1 = 105001 by rfl]; exact fac_8_42.symm)
  rw [show 105002 - 1 + 2500 = 107501 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_8_44 : (110001).factorial % M_8 = 33407315968790508485490564480278562743101415291580746204 := by
  have h := congrArg Prod.snd pass_8_c43
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_8 M_8_gt 2500 107502 6524369260247326674418467871430784074127278979835617562 (by omega)
    (by rw [show 107502 - 1 = 107501 by rfl]; exact fac_8_43.symm)
  rw [show 107502 - 1 + 2500 = 110001 by rfl] at hf
  exact hf.symm.trans h

private lemma solve_k8 {A B : ℕ} (hA2 : 2 ≤ A) (hA_le : A ≤ 112000) (hAB : A ≤ B)
    (hEq : A.factorial = ∏ i ∈ Finset.range 8, (B + 1 + i)) : False := by
  have hmem : A ∈ ([8, 9] : List ℕ) := by
    by_cases h0 : A < 2502
    · have hc := congrArg Prod.fst pass_8_c0
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_8 M_8_gt ps_8 8 ps_8_cov 2500 2 1 [] A B (by omega) (by rw [show 2 - 1 = 1 by rfl]; exact fac_8_0.symm) (by omega) h0 hEq
      simpa [hc] using hm
    by_cases h1 : A < 5002
    · have hc := congrArg Prod.fst pass_8_c1
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_8 M_8_gt ps_8 8 ps_8_cov 2500 2502 7469332490306454842318903180697806690678117871704561364 [] A B (by omega) (by rw [show 2502 - 1 = 2501 by rfl]; exact fac_8_1.symm) (by omega) h1 hEq
      simp [hc] at hm
    by_cases h2 : A < 7502
    · have hc := congrArg Prod.fst pass_8_c2
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_8 M_8_gt ps_8 8 ps_8_cov 2500 5002 4591380957816637149056155172199048930699292750065919340 [] A B (by omega) (by rw [show 5002 - 1 = 5001 by rfl]; exact fac_8_2.symm) (by omega) h2 hEq
      simp [hc] at hm
    by_cases h3 : A < 10002
    · have hc := congrArg Prod.fst pass_8_c3
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_8 M_8_gt ps_8 8 ps_8_cov 2500 7502 23280101036846925216858108955956971074698466738033519656 [] A B (by omega) (by rw [show 7502 - 1 = 7501 by rfl]; exact fac_8_3.symm) (by omega) h3 hEq
      simp [hc] at hm
    by_cases h4 : A < 12502
    · have hc := congrArg Prod.fst pass_8_c4
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_8 M_8_gt ps_8 8 ps_8_cov 2500 10002 12597065953496046710385248040776761190855713073457561576 [] A B (by omega) (by rw [show 10002 - 1 = 10001 by rfl]; exact fac_8_4.symm) (by omega) h4 hEq
      simp [hc] at hm
    by_cases h5 : A < 15002
    · have hc := congrArg Prod.fst pass_8_c5
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_8 M_8_gt ps_8 8 ps_8_cov 2500 12502 10836576852614644114167279050045555767800972061603587394 [] A B (by omega) (by rw [show 12502 - 1 = 12501 by rfl]; exact fac_8_5.symm) (by omega) h5 hEq
      simp [hc] at hm
    by_cases h6 : A < 17502
    · have hc := congrArg Prod.fst pass_8_c6
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_8 M_8_gt ps_8 8 ps_8_cov 2500 15002 19543382030220320490380332432959379018052519874053773920 [] A B (by omega) (by rw [show 15002 - 1 = 15001 by rfl]; exact fac_8_6.symm) (by omega) h6 hEq
      simp [hc] at hm
    by_cases h7 : A < 20002
    · have hc := congrArg Prod.fst pass_8_c7
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_8 M_8_gt ps_8 8 ps_8_cov 2500 17502 17461978837127497474165771914880338192643331918292596154 [] A B (by omega) (by rw [show 17502 - 1 = 17501 by rfl]; exact fac_8_7.symm) (by omega) h7 hEq
      simp [hc] at hm
    by_cases h8 : A < 22502
    · have hc := congrArg Prod.fst pass_8_c8
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_8 M_8_gt ps_8 8 ps_8_cov 2500 20002 33103794699535746538551899071491452838103624528023592397 [] A B (by omega) (by rw [show 20002 - 1 = 20001 by rfl]; exact fac_8_8.symm) (by omega) h8 hEq
      simp [hc] at hm
    by_cases h9 : A < 25002
    · have hc := congrArg Prod.fst pass_8_c9
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_8 M_8_gt ps_8 8 ps_8_cov 2500 22502 33757748142894040020153629543448613018004370800848558801 [] A B (by omega) (by rw [show 22502 - 1 = 22501 by rfl]; exact fac_8_9.symm) (by omega) h9 hEq
      simp [hc] at hm
    by_cases h10 : A < 27502
    · have hc := congrArg Prod.fst pass_8_c10
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_8 M_8_gt ps_8 8 ps_8_cov 2500 25002 11192221222360798159174275017785791081740443768922060732 [] A B (by omega) (by rw [show 25002 - 1 = 25001 by rfl]; exact fac_8_10.symm) (by omega) h10 hEq
      simp [hc] at hm
    by_cases h11 : A < 30002
    · have hc := congrArg Prod.fst pass_8_c11
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_8 M_8_gt ps_8 8 ps_8_cov 2500 27502 2422615758694967206523078147902668372824019836463457587 [] A B (by omega) (by rw [show 27502 - 1 = 27501 by rfl]; exact fac_8_11.symm) (by omega) h11 hEq
      simp [hc] at hm
    by_cases h12 : A < 32502
    · have hc := congrArg Prod.fst pass_8_c12
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_8 M_8_gt ps_8 8 ps_8_cov 2500 30002 35120029795315708644355385052852971835217262673212911259 [] A B (by omega) (by rw [show 30002 - 1 = 30001 by rfl]; exact fac_8_12.symm) (by omega) h12 hEq
      simp [hc] at hm
    by_cases h13 : A < 35002
    · have hc := congrArg Prod.fst pass_8_c13
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_8 M_8_gt ps_8 8 ps_8_cov 2500 32502 25076245952002298390043694470131693518872753797508625123 [] A B (by omega) (by rw [show 32502 - 1 = 32501 by rfl]; exact fac_8_13.symm) (by omega) h13 hEq
      simp [hc] at hm
    by_cases h14 : A < 37502
    · have hc := congrArg Prod.fst pass_8_c14
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_8 M_8_gt ps_8 8 ps_8_cov 2500 35002 22655646566248008861798103012135939165689678830390117645 [] A B (by omega) (by rw [show 35002 - 1 = 35001 by rfl]; exact fac_8_14.symm) (by omega) h14 hEq
      simp [hc] at hm
    by_cases h15 : A < 40002
    · have hc := congrArg Prod.fst pass_8_c15
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_8 M_8_gt ps_8 8 ps_8_cov 2500 37502 32153870292000982200592518453923936937887308122152701755 [] A B (by omega) (by rw [show 37502 - 1 = 37501 by rfl]; exact fac_8_15.symm) (by omega) h15 hEq
      simp [hc] at hm
    by_cases h16 : A < 42502
    · have hc := congrArg Prod.fst pass_8_c16
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_8 M_8_gt ps_8 8 ps_8_cov 2500 40002 31852900101613762887855114158168193876393738258680247497 [] A B (by omega) (by rw [show 40002 - 1 = 40001 by rfl]; exact fac_8_16.symm) (by omega) h16 hEq
      simp [hc] at hm
    by_cases h17 : A < 45002
    · have hc := congrArg Prod.fst pass_8_c17
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_8 M_8_gt ps_8 8 ps_8_cov 2500 42502 32712016636825024735165263138250169814818052935873205410 [] A B (by omega) (by rw [show 42502 - 1 = 42501 by rfl]; exact fac_8_17.symm) (by omega) h17 hEq
      simp [hc] at hm
    by_cases h18 : A < 47502
    · have hc := congrArg Prod.fst pass_8_c18
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_8 M_8_gt ps_8 8 ps_8_cov 2500 45002 9366194618483305771335955843675825823797762895473056690 [] A B (by omega) (by rw [show 45002 - 1 = 45001 by rfl]; exact fac_8_18.symm) (by omega) h18 hEq
      simp [hc] at hm
    by_cases h19 : A < 50002
    · have hc := congrArg Prod.fst pass_8_c19
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_8 M_8_gt ps_8 8 ps_8_cov 2500 47502 26320337546582038492943470411841189302334032139892485305 [] A B (by omega) (by rw [show 47502 - 1 = 47501 by rfl]; exact fac_8_19.symm) (by omega) h19 hEq
      simp [hc] at hm
    by_cases h20 : A < 52502
    · have hc := congrArg Prod.fst pass_8_c20
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_8 M_8_gt ps_8 8 ps_8_cov 2500 50002 24861625896181979235052761662282267347642184354197886778 [] A B (by omega) (by rw [show 50002 - 1 = 50001 by rfl]; exact fac_8_20.symm) (by omega) h20 hEq
      simp [hc] at hm
    by_cases h21 : A < 55002
    · have hc := congrArg Prod.fst pass_8_c21
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_8 M_8_gt ps_8 8 ps_8_cov 2500 52502 28889649967455350048546281691734417733260285297462755422 [] A B (by omega) (by rw [show 52502 - 1 = 52501 by rfl]; exact fac_8_21.symm) (by omega) h21 hEq
      simp [hc] at hm
    by_cases h22 : A < 57502
    · have hc := congrArg Prod.fst pass_8_c22
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_8 M_8_gt ps_8 8 ps_8_cov 2500 55002 14586146633137989547893048800282334935135579189081198935 [] A B (by omega) (by rw [show 55002 - 1 = 55001 by rfl]; exact fac_8_22.symm) (by omega) h22 hEq
      simp [hc] at hm
    by_cases h23 : A < 60002
    · have hc := congrArg Prod.fst pass_8_c23
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_8 M_8_gt ps_8 8 ps_8_cov 2500 57502 7067079349782156625171463069982905980017017645676603891 [] A B (by omega) (by rw [show 57502 - 1 = 57501 by rfl]; exact fac_8_23.symm) (by omega) h23 hEq
      simp [hc] at hm
    by_cases h24 : A < 62502
    · have hc := congrArg Prod.fst pass_8_c24
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_8 M_8_gt ps_8 8 ps_8_cov 2500 60002 3468109063470654614510271597509071399662383211311246719 [] A B (by omega) (by rw [show 60002 - 1 = 60001 by rfl]; exact fac_8_24.symm) (by omega) h24 hEq
      simp [hc] at hm
    by_cases h25 : A < 65002
    · have hc := congrArg Prod.fst pass_8_c25
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_8 M_8_gt ps_8 8 ps_8_cov 2500 62502 28219761488465989404809973653485467202498846060260142044 [] A B (by omega) (by rw [show 62502 - 1 = 62501 by rfl]; exact fac_8_25.symm) (by omega) h25 hEq
      simp [hc] at hm
    by_cases h26 : A < 67502
    · have hc := congrArg Prod.fst pass_8_c26
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_8 M_8_gt ps_8 8 ps_8_cov 2500 65002 18742153669351573609438232116870016119196559483560192642 [] A B (by omega) (by rw [show 65002 - 1 = 65001 by rfl]; exact fac_8_26.symm) (by omega) h26 hEq
      simp [hc] at hm
    by_cases h27 : A < 70002
    · have hc := congrArg Prod.fst pass_8_c27
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_8 M_8_gt ps_8 8 ps_8_cov 2500 67502 28540971180407373788042159235281948972855201319527672586 [] A B (by omega) (by rw [show 67502 - 1 = 67501 by rfl]; exact fac_8_27.symm) (by omega) h27 hEq
      simp [hc] at hm
    by_cases h28 : A < 72502
    · have hc := congrArg Prod.fst pass_8_c28
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_8 M_8_gt ps_8 8 ps_8_cov 2500 70002 23670620729554097853083205383783631188843521474472819879 [] A B (by omega) (by rw [show 70002 - 1 = 70001 by rfl]; exact fac_8_28.symm) (by omega) h28 hEq
      simp [hc] at hm
    by_cases h29 : A < 75002
    · have hc := congrArg Prod.fst pass_8_c29
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_8 M_8_gt ps_8 8 ps_8_cov 2500 72502 12767518818197101910399593374143359747098265976282908224 [] A B (by omega) (by rw [show 72502 - 1 = 72501 by rfl]; exact fac_8_29.symm) (by omega) h29 hEq
      simp [hc] at hm
    by_cases h30 : A < 77502
    · have hc := congrArg Prod.fst pass_8_c30
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_8 M_8_gt ps_8 8 ps_8_cov 2500 75002 31896465018067562533988070704553408355523398266602202567 [] A B (by omega) (by rw [show 75002 - 1 = 75001 by rfl]; exact fac_8_30.symm) (by omega) h30 hEq
      simp [hc] at hm
    by_cases h31 : A < 80002
    · have hc := congrArg Prod.fst pass_8_c31
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_8 M_8_gt ps_8 8 ps_8_cov 2500 77502 9335280054865760891044679121770980741427286168636743253 [] A B (by omega) (by rw [show 77502 - 1 = 77501 by rfl]; exact fac_8_31.symm) (by omega) h31 hEq
      simp [hc] at hm
    by_cases h32 : A < 82502
    · have hc := congrArg Prod.fst pass_8_c32
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_8 M_8_gt ps_8 8 ps_8_cov 2500 80002 25819290235424507200949736027257187076034256574739504816 [] A B (by omega) (by rw [show 80002 - 1 = 80001 by rfl]; exact fac_8_32.symm) (by omega) h32 hEq
      simp [hc] at hm
    by_cases h33 : A < 85002
    · have hc := congrArg Prod.fst pass_8_c33
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_8 M_8_gt ps_8 8 ps_8_cov 2500 82502 12519175417942183296748586046306046368872763787689394932 [] A B (by omega) (by rw [show 82502 - 1 = 82501 by rfl]; exact fac_8_33.symm) (by omega) h33 hEq
      simp [hc] at hm
    by_cases h34 : A < 87502
    · have hc := congrArg Prod.fst pass_8_c34
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_8 M_8_gt ps_8 8 ps_8_cov 2500 85002 10074734227783869223179630575500255075301835594862873166 [] A B (by omega) (by rw [show 85002 - 1 = 85001 by rfl]; exact fac_8_34.symm) (by omega) h34 hEq
      simp [hc] at hm
    by_cases h35 : A < 90002
    · have hc := congrArg Prod.fst pass_8_c35
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_8 M_8_gt ps_8 8 ps_8_cov 2500 87502 6775101855975443637099563154842764557783234639626104152 [] A B (by omega) (by rw [show 87502 - 1 = 87501 by rfl]; exact fac_8_35.symm) (by omega) h35 hEq
      simp [hc] at hm
    by_cases h36 : A < 92502
    · have hc := congrArg Prod.fst pass_8_c36
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_8 M_8_gt ps_8 8 ps_8_cov 2500 90002 35097724292320579745533895088373056433821437084872055736 [] A B (by omega) (by rw [show 90002 - 1 = 90001 by rfl]; exact fac_8_36.symm) (by omega) h36 hEq
      simp [hc] at hm
    by_cases h37 : A < 95002
    · have hc := congrArg Prod.fst pass_8_c37
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_8 M_8_gt ps_8 8 ps_8_cov 2500 92502 27420516843457995410233644425851121391980888074539418738 [] A B (by omega) (by rw [show 92502 - 1 = 92501 by rfl]; exact fac_8_37.symm) (by omega) h37 hEq
      simp [hc] at hm
    by_cases h38 : A < 97502
    · have hc := congrArg Prod.fst pass_8_c38
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_8 M_8_gt ps_8 8 ps_8_cov 2500 95002 34869890138229116469869931233610464455955282394800820827 [] A B (by omega) (by rw [show 95002 - 1 = 95001 by rfl]; exact fac_8_38.symm) (by omega) h38 hEq
      simp [hc] at hm
    by_cases h39 : A < 100002
    · have hc := congrArg Prod.fst pass_8_c39
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_8 M_8_gt ps_8 8 ps_8_cov 2500 97502 26836041646700449514739238579233185512975668000397815191 [] A B (by omega) (by rw [show 97502 - 1 = 97501 by rfl]; exact fac_8_39.symm) (by omega) h39 hEq
      simp [hc] at hm
    by_cases h40 : A < 102502
    · have hc := congrArg Prod.fst pass_8_c40
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_8 M_8_gt ps_8 8 ps_8_cov 2500 100002 8417338513407288933970394675813831656461722848956183873 [] A B (by omega) (by rw [show 100002 - 1 = 100001 by rfl]; exact fac_8_40.symm) (by omega) h40 hEq
      simp [hc] at hm
    by_cases h41 : A < 105002
    · have hc := congrArg Prod.fst pass_8_c41
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_8 M_8_gt ps_8 8 ps_8_cov 2500 102502 11846285444822339077385470832982491093126988927961241101 [] A B (by omega) (by rw [show 102502 - 1 = 102501 by rfl]; exact fac_8_41.symm) (by omega) h41 hEq
      simp [hc] at hm
    by_cases h42 : A < 107502
    · have hc := congrArg Prod.fst pass_8_c42
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_8 M_8_gt ps_8 8 ps_8_cov 2500 105002 4953636176525771342359223467882693622512861675078774621 [] A B (by omega) (by rw [show 105002 - 1 = 105001 by rfl]; exact fac_8_42.symm) (by omega) h42 hEq
      simp [hc] at hm
    by_cases h43 : A < 110002
    · have hc := congrArg Prod.fst pass_8_c43
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_8 M_8_gt ps_8 8 ps_8_cov 2500 107502 6524369260247326674418467871430784074127278979835617562 [] A B (by omega) (by rw [show 107502 - 1 = 107501 by rfl]; exact fac_8_43.symm) (by omega) h43 hEq
      simp [hc] at hm
    have hc := congrArg Prod.fst pass_8_c44
    rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
    have hm := filterLeafPassMulti_mem M_8 M_8_gt ps_8 8 ps_8_cov 1999 110002 33407315968790508485490564480278562743101415291580746204 [] A B (by omega) (by rw [show 110002 - 1 = 110001 by rfl]; exact fac_8_44.symm) (by omega) (by omega) hEq
    simp [hc] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  have hlt : A.factorial < ∏ i ∈ Finset.range 8, (A + 1 + i) := by rcases hmem with rfl | rfl <;> decide
  have hge : ∏ i ∈ Finset.range 8, (A + 1 + i) ≤ A.factorial := by
    rw [hEq]
    exact Finset.prod_le_prod' fun i _ => by omega
  omega

private lemma cov_11_00 : allCover leaf_11_00 11 112621 5 112621 0 = true := by
  have hcov : allCoverOdd leaf_11_00 11 112621 5 56306 0 = true := by
    have h0 := leaf_11_00_c0
    have h1 : allCoverOdd leaf_11_00 11 112621 5 8000 0 = true := by rw [show 8000 = 4000 + 4000 by rfl, allCoverOdd_add]; simp [h0, leaf_11_00_c1]
    have h2 : allCoverOdd leaf_11_00 11 112621 5 12000 0 = true := by rw [show 12000 = 8000 + 4000 by rfl, allCoverOdd_add]; simp [h1, leaf_11_00_c2]
    have h3 : allCoverOdd leaf_11_00 11 112621 5 16000 0 = true := by rw [show 16000 = 12000 + 4000 by rfl, allCoverOdd_add]; simp [h2, leaf_11_00_c3]
    have h4 : allCoverOdd leaf_11_00 11 112621 5 20000 0 = true := by rw [show 20000 = 16000 + 4000 by rfl, allCoverOdd_add]; simp [h3, leaf_11_00_c4]
    have h5 : allCoverOdd leaf_11_00 11 112621 5 24000 0 = true := by rw [show 24000 = 20000 + 4000 by rfl, allCoverOdd_add]; simp [h4, leaf_11_00_c5]
    have h6 : allCoverOdd leaf_11_00 11 112621 5 28000 0 = true := by rw [show 28000 = 24000 + 4000 by rfl, allCoverOdd_add]; simp [h5, leaf_11_00_c6]
    have h7 : allCoverOdd leaf_11_00 11 112621 5 32000 0 = true := by rw [show 32000 = 28000 + 4000 by rfl, allCoverOdd_add]; simp [h6, leaf_11_00_c7]
    have h8 : allCoverOdd leaf_11_00 11 112621 5 36000 0 = true := by rw [show 36000 = 32000 + 4000 by rfl, allCoverOdd_add]; simp [h7, leaf_11_00_c8]
    have h9 : allCoverOdd leaf_11_00 11 112621 5 40000 0 = true := by rw [show 40000 = 36000 + 4000 by rfl, allCoverOdd_add]; simp [h8, leaf_11_00_c9]
    have h10 : allCoverOdd leaf_11_00 11 112621 5 44000 0 = true := by rw [show 44000 = 40000 + 4000 by rfl, allCoverOdd_add]; simp [h9, leaf_11_00_c10]
    have h11 : allCoverOdd leaf_11_00 11 112621 5 48000 0 = true := by rw [show 48000 = 44000 + 4000 by rfl, allCoverOdd_add]; simp [h10, leaf_11_00_c11]
    have h12 : allCoverOdd leaf_11_00 11 112621 5 52000 0 = true := by rw [show 52000 = 48000 + 4000 by rfl, allCoverOdd_add]; simp [h11, leaf_11_00_c12]
    have h13 : allCoverOdd leaf_11_00 11 112621 5 56000 0 = true := by rw [show 56000 = 52000 + 4000 by rfl, allCoverOdd_add]; simp [h12, leaf_11_00_c13]
    have h14 : allCoverOdd leaf_11_00 11 112621 5 56306 0 = true := by rw [show 56306 = 56000 + 306 by rfl, allCoverOdd_add]; simp [h13, leaf_11_00_c14]
    exact h14
  exact allCover_of_odd leaf_11_00 11 112621 5 (by decide) (by simp) leaf_11_00_zero hcov

private lemma cov_11_01 : allCover leaf_11_01 11 112129 5 112129 0 = true := by
  have hcov : allCoverOdd leaf_11_01 11 112129 5 56060 0 = true := by
    have h0 := leaf_11_01_c0
    have h1 : allCoverOdd leaf_11_01 11 112129 5 8000 0 = true := by rw [show 8000 = 4000 + 4000 by rfl, allCoverOdd_add]; simp [h0, leaf_11_01_c1]
    have h2 : allCoverOdd leaf_11_01 11 112129 5 12000 0 = true := by rw [show 12000 = 8000 + 4000 by rfl, allCoverOdd_add]; simp [h1, leaf_11_01_c2]
    have h3 : allCoverOdd leaf_11_01 11 112129 5 16000 0 = true := by rw [show 16000 = 12000 + 4000 by rfl, allCoverOdd_add]; simp [h2, leaf_11_01_c3]
    have h4 : allCoverOdd leaf_11_01 11 112129 5 20000 0 = true := by rw [show 20000 = 16000 + 4000 by rfl, allCoverOdd_add]; simp [h3, leaf_11_01_c4]
    have h5 : allCoverOdd leaf_11_01 11 112129 5 24000 0 = true := by rw [show 24000 = 20000 + 4000 by rfl, allCoverOdd_add]; simp [h4, leaf_11_01_c5]
    have h6 : allCoverOdd leaf_11_01 11 112129 5 28000 0 = true := by rw [show 28000 = 24000 + 4000 by rfl, allCoverOdd_add]; simp [h5, leaf_11_01_c6]
    have h7 : allCoverOdd leaf_11_01 11 112129 5 32000 0 = true := by rw [show 32000 = 28000 + 4000 by rfl, allCoverOdd_add]; simp [h6, leaf_11_01_c7]
    have h8 : allCoverOdd leaf_11_01 11 112129 5 36000 0 = true := by rw [show 36000 = 32000 + 4000 by rfl, allCoverOdd_add]; simp [h7, leaf_11_01_c8]
    have h9 : allCoverOdd leaf_11_01 11 112129 5 40000 0 = true := by rw [show 40000 = 36000 + 4000 by rfl, allCoverOdd_add]; simp [h8, leaf_11_01_c9]
    have h10 : allCoverOdd leaf_11_01 11 112129 5 44000 0 = true := by rw [show 44000 = 40000 + 4000 by rfl, allCoverOdd_add]; simp [h9, leaf_11_01_c10]
    have h11 : allCoverOdd leaf_11_01 11 112129 5 48000 0 = true := by rw [show 48000 = 44000 + 4000 by rfl, allCoverOdd_add]; simp [h10, leaf_11_01_c11]
    have h12 : allCoverOdd leaf_11_01 11 112129 5 52000 0 = true := by rw [show 52000 = 48000 + 4000 by rfl, allCoverOdd_add]; simp [h11, leaf_11_01_c12]
    have h13 : allCoverOdd leaf_11_01 11 112129 5 56000 0 = true := by rw [show 56000 = 52000 + 4000 by rfl, allCoverOdd_add]; simp [h12, leaf_11_01_c13]
    have h14 : allCoverOdd leaf_11_01 11 112129 5 56060 0 = true := by rw [show 56060 = 56000 + 60 by rfl, allCoverOdd_add]; simp [h13, leaf_11_01_c14]
    exact h14
  exact allCover_of_odd leaf_11_01 11 112129 5 (by decide) (by simp) leaf_11_01_zero hcov

private lemma cov_11_02 : allCover leaf_11_02 11 112559 5 112559 0 = true := by
  have hcov : allCoverOdd leaf_11_02 11 112559 5 56275 0 = true := by
    have h0 := leaf_11_02_c0
    have h1 : allCoverOdd leaf_11_02 11 112559 5 8000 0 = true := by rw [show 8000 = 4000 + 4000 by rfl, allCoverOdd_add]; simp [h0, leaf_11_02_c1]
    have h2 : allCoverOdd leaf_11_02 11 112559 5 12000 0 = true := by rw [show 12000 = 8000 + 4000 by rfl, allCoverOdd_add]; simp [h1, leaf_11_02_c2]
    have h3 : allCoverOdd leaf_11_02 11 112559 5 16000 0 = true := by rw [show 16000 = 12000 + 4000 by rfl, allCoverOdd_add]; simp [h2, leaf_11_02_c3]
    have h4 : allCoverOdd leaf_11_02 11 112559 5 20000 0 = true := by rw [show 20000 = 16000 + 4000 by rfl, allCoverOdd_add]; simp [h3, leaf_11_02_c4]
    have h5 : allCoverOdd leaf_11_02 11 112559 5 24000 0 = true := by rw [show 24000 = 20000 + 4000 by rfl, allCoverOdd_add]; simp [h4, leaf_11_02_c5]
    have h6 : allCoverOdd leaf_11_02 11 112559 5 28000 0 = true := by rw [show 28000 = 24000 + 4000 by rfl, allCoverOdd_add]; simp [h5, leaf_11_02_c6]
    have h7 : allCoverOdd leaf_11_02 11 112559 5 32000 0 = true := by rw [show 32000 = 28000 + 4000 by rfl, allCoverOdd_add]; simp [h6, leaf_11_02_c7]
    have h8 : allCoverOdd leaf_11_02 11 112559 5 36000 0 = true := by rw [show 36000 = 32000 + 4000 by rfl, allCoverOdd_add]; simp [h7, leaf_11_02_c8]
    have h9 : allCoverOdd leaf_11_02 11 112559 5 40000 0 = true := by rw [show 40000 = 36000 + 4000 by rfl, allCoverOdd_add]; simp [h8, leaf_11_02_c9]
    have h10 : allCoverOdd leaf_11_02 11 112559 5 44000 0 = true := by rw [show 44000 = 40000 + 4000 by rfl, allCoverOdd_add]; simp [h9, leaf_11_02_c10]
    have h11 : allCoverOdd leaf_11_02 11 112559 5 48000 0 = true := by rw [show 48000 = 44000 + 4000 by rfl, allCoverOdd_add]; simp [h10, leaf_11_02_c11]
    have h12 : allCoverOdd leaf_11_02 11 112559 5 52000 0 = true := by rw [show 52000 = 48000 + 4000 by rfl, allCoverOdd_add]; simp [h11, leaf_11_02_c12]
    have h13 : allCoverOdd leaf_11_02 11 112559 5 56000 0 = true := by rw [show 56000 = 52000 + 4000 by rfl, allCoverOdd_add]; simp [h12, leaf_11_02_c13]
    have h14 : allCoverOdd leaf_11_02 11 112559 5 56275 0 = true := by rw [show 56275 = 56000 + 275 by rfl, allCoverOdd_add]; simp [h13, leaf_11_02_c14]
    exact h14
  exact allCover_of_odd leaf_11_02 11 112559 5 (by decide) (by simp) leaf_11_02_zero hcov

private lemma cov_11_03 : allCover leaf_11_03 11 112459 5 112459 0 = true := by
  have hcov : allCoverOdd leaf_11_03 11 112459 5 56225 0 = true := by
    have h0 := leaf_11_03_c0
    have h1 : allCoverOdd leaf_11_03 11 112459 5 8000 0 = true := by rw [show 8000 = 4000 + 4000 by rfl, allCoverOdd_add]; simp [h0, leaf_11_03_c1]
    have h2 : allCoverOdd leaf_11_03 11 112459 5 12000 0 = true := by rw [show 12000 = 8000 + 4000 by rfl, allCoverOdd_add]; simp [h1, leaf_11_03_c2]
    have h3 : allCoverOdd leaf_11_03 11 112459 5 16000 0 = true := by rw [show 16000 = 12000 + 4000 by rfl, allCoverOdd_add]; simp [h2, leaf_11_03_c3]
    have h4 : allCoverOdd leaf_11_03 11 112459 5 20000 0 = true := by rw [show 20000 = 16000 + 4000 by rfl, allCoverOdd_add]; simp [h3, leaf_11_03_c4]
    have h5 : allCoverOdd leaf_11_03 11 112459 5 24000 0 = true := by rw [show 24000 = 20000 + 4000 by rfl, allCoverOdd_add]; simp [h4, leaf_11_03_c5]
    have h6 : allCoverOdd leaf_11_03 11 112459 5 28000 0 = true := by rw [show 28000 = 24000 + 4000 by rfl, allCoverOdd_add]; simp [h5, leaf_11_03_c6]
    have h7 : allCoverOdd leaf_11_03 11 112459 5 32000 0 = true := by rw [show 32000 = 28000 + 4000 by rfl, allCoverOdd_add]; simp [h6, leaf_11_03_c7]
    have h8 : allCoverOdd leaf_11_03 11 112459 5 36000 0 = true := by rw [show 36000 = 32000 + 4000 by rfl, allCoverOdd_add]; simp [h7, leaf_11_03_c8]
    have h9 : allCoverOdd leaf_11_03 11 112459 5 40000 0 = true := by rw [show 40000 = 36000 + 4000 by rfl, allCoverOdd_add]; simp [h8, leaf_11_03_c9]
    have h10 : allCoverOdd leaf_11_03 11 112459 5 44000 0 = true := by rw [show 44000 = 40000 + 4000 by rfl, allCoverOdd_add]; simp [h9, leaf_11_03_c10]
    have h11 : allCoverOdd leaf_11_03 11 112459 5 48000 0 = true := by rw [show 48000 = 44000 + 4000 by rfl, allCoverOdd_add]; simp [h10, leaf_11_03_c11]
    have h12 : allCoverOdd leaf_11_03 11 112459 5 52000 0 = true := by rw [show 52000 = 48000 + 4000 by rfl, allCoverOdd_add]; simp [h11, leaf_11_03_c12]
    have h13 : allCoverOdd leaf_11_03 11 112459 5 56000 0 = true := by rw [show 56000 = 52000 + 4000 by rfl, allCoverOdd_add]; simp [h12, leaf_11_03_c13]
    have h14 : allCoverOdd leaf_11_03 11 112459 5 56225 0 = true := by rw [show 56225 = 56000 + 225 by rfl, allCoverOdd_add]; simp [h13, leaf_11_03_c14]
    exact h14
  exact allCover_of_odd leaf_11_03 11 112459 5 (by decide) (by simp) leaf_11_03_zero hcov

private lemma cov_11_04 : allCover leaf_11_04 11 112241 5 112241 0 = true := by
  have hcov : allCoverOdd leaf_11_04 11 112241 5 56116 0 = true := by
    have h0 := leaf_11_04_c0
    have h1 : allCoverOdd leaf_11_04 11 112241 5 8000 0 = true := by rw [show 8000 = 4000 + 4000 by rfl, allCoverOdd_add]; simp [h0, leaf_11_04_c1]
    have h2 : allCoverOdd leaf_11_04 11 112241 5 12000 0 = true := by rw [show 12000 = 8000 + 4000 by rfl, allCoverOdd_add]; simp [h1, leaf_11_04_c2]
    have h3 : allCoverOdd leaf_11_04 11 112241 5 16000 0 = true := by rw [show 16000 = 12000 + 4000 by rfl, allCoverOdd_add]; simp [h2, leaf_11_04_c3]
    have h4 : allCoverOdd leaf_11_04 11 112241 5 20000 0 = true := by rw [show 20000 = 16000 + 4000 by rfl, allCoverOdd_add]; simp [h3, leaf_11_04_c4]
    have h5 : allCoverOdd leaf_11_04 11 112241 5 24000 0 = true := by rw [show 24000 = 20000 + 4000 by rfl, allCoverOdd_add]; simp [h4, leaf_11_04_c5]
    have h6 : allCoverOdd leaf_11_04 11 112241 5 28000 0 = true := by rw [show 28000 = 24000 + 4000 by rfl, allCoverOdd_add]; simp [h5, leaf_11_04_c6]
    have h7 : allCoverOdd leaf_11_04 11 112241 5 32000 0 = true := by rw [show 32000 = 28000 + 4000 by rfl, allCoverOdd_add]; simp [h6, leaf_11_04_c7]
    have h8 : allCoverOdd leaf_11_04 11 112241 5 36000 0 = true := by rw [show 36000 = 32000 + 4000 by rfl, allCoverOdd_add]; simp [h7, leaf_11_04_c8]
    have h9 : allCoverOdd leaf_11_04 11 112241 5 40000 0 = true := by rw [show 40000 = 36000 + 4000 by rfl, allCoverOdd_add]; simp [h8, leaf_11_04_c9]
    have h10 : allCoverOdd leaf_11_04 11 112241 5 44000 0 = true := by rw [show 44000 = 40000 + 4000 by rfl, allCoverOdd_add]; simp [h9, leaf_11_04_c10]
    have h11 : allCoverOdd leaf_11_04 11 112241 5 48000 0 = true := by rw [show 48000 = 44000 + 4000 by rfl, allCoverOdd_add]; simp [h10, leaf_11_04_c11]
    have h12 : allCoverOdd leaf_11_04 11 112241 5 52000 0 = true := by rw [show 52000 = 48000 + 4000 by rfl, allCoverOdd_add]; simp [h11, leaf_11_04_c12]
    have h13 : allCoverOdd leaf_11_04 11 112241 5 56000 0 = true := by rw [show 56000 = 52000 + 4000 by rfl, allCoverOdd_add]; simp [h12, leaf_11_04_c13]
    have h14 : allCoverOdd leaf_11_04 11 112241 5 56116 0 = true := by rw [show 56116 = 56000 + 116 by rfl, allCoverOdd_add]; simp [h13, leaf_11_04_c14]
    exact h14
  exact allCover_of_odd leaf_11_04 11 112241 5 (by decide) (by simp) leaf_11_04_zero hcov

private lemma cov_11_05 : allCover leaf_11_05 11 112403 5 112403 0 = true := by
  have hcov : allCoverOdd leaf_11_05 11 112403 5 56197 0 = true := by
    have h0 := leaf_11_05_c0
    have h1 : allCoverOdd leaf_11_05 11 112403 5 8000 0 = true := by rw [show 8000 = 4000 + 4000 by rfl, allCoverOdd_add]; simp [h0, leaf_11_05_c1]
    have h2 : allCoverOdd leaf_11_05 11 112403 5 12000 0 = true := by rw [show 12000 = 8000 + 4000 by rfl, allCoverOdd_add]; simp [h1, leaf_11_05_c2]
    have h3 : allCoverOdd leaf_11_05 11 112403 5 16000 0 = true := by rw [show 16000 = 12000 + 4000 by rfl, allCoverOdd_add]; simp [h2, leaf_11_05_c3]
    have h4 : allCoverOdd leaf_11_05 11 112403 5 20000 0 = true := by rw [show 20000 = 16000 + 4000 by rfl, allCoverOdd_add]; simp [h3, leaf_11_05_c4]
    have h5 : allCoverOdd leaf_11_05 11 112403 5 24000 0 = true := by rw [show 24000 = 20000 + 4000 by rfl, allCoverOdd_add]; simp [h4, leaf_11_05_c5]
    have h6 : allCoverOdd leaf_11_05 11 112403 5 28000 0 = true := by rw [show 28000 = 24000 + 4000 by rfl, allCoverOdd_add]; simp [h5, leaf_11_05_c6]
    have h7 : allCoverOdd leaf_11_05 11 112403 5 32000 0 = true := by rw [show 32000 = 28000 + 4000 by rfl, allCoverOdd_add]; simp [h6, leaf_11_05_c7]
    have h8 : allCoverOdd leaf_11_05 11 112403 5 36000 0 = true := by rw [show 36000 = 32000 + 4000 by rfl, allCoverOdd_add]; simp [h7, leaf_11_05_c8]
    have h9 : allCoverOdd leaf_11_05 11 112403 5 40000 0 = true := by rw [show 40000 = 36000 + 4000 by rfl, allCoverOdd_add]; simp [h8, leaf_11_05_c9]
    have h10 : allCoverOdd leaf_11_05 11 112403 5 44000 0 = true := by rw [show 44000 = 40000 + 4000 by rfl, allCoverOdd_add]; simp [h9, leaf_11_05_c10]
    have h11 : allCoverOdd leaf_11_05 11 112403 5 48000 0 = true := by rw [show 48000 = 44000 + 4000 by rfl, allCoverOdd_add]; simp [h10, leaf_11_05_c11]
    have h12 : allCoverOdd leaf_11_05 11 112403 5 52000 0 = true := by rw [show 52000 = 48000 + 4000 by rfl, allCoverOdd_add]; simp [h11, leaf_11_05_c12]
    have h13 : allCoverOdd leaf_11_05 11 112403 5 56000 0 = true := by rw [show 56000 = 52000 + 4000 by rfl, allCoverOdd_add]; simp [h12, leaf_11_05_c13]
    have h14 : allCoverOdd leaf_11_05 11 112403 5 56197 0 = true := by rw [show 56197 = 56000 + 197 by rfl, allCoverOdd_add]; simp [h13, leaf_11_05_c14]
    exact h14
  exact allCover_of_odd leaf_11_05 11 112403 5 (by decide) (by simp) leaf_11_05_zero hcov

private lemma cov_11_06 : allCover leaf_11_06 11 112181 5 112181 0 = true := by
  have hcov : allCoverOdd leaf_11_06 11 112181 5 56086 0 = true := by
    have h0 := leaf_11_06_c0
    have h1 : allCoverOdd leaf_11_06 11 112181 5 8000 0 = true := by rw [show 8000 = 4000 + 4000 by rfl, allCoverOdd_add]; simp [h0, leaf_11_06_c1]
    have h2 : allCoverOdd leaf_11_06 11 112181 5 12000 0 = true := by rw [show 12000 = 8000 + 4000 by rfl, allCoverOdd_add]; simp [h1, leaf_11_06_c2]
    have h3 : allCoverOdd leaf_11_06 11 112181 5 16000 0 = true := by rw [show 16000 = 12000 + 4000 by rfl, allCoverOdd_add]; simp [h2, leaf_11_06_c3]
    have h4 : allCoverOdd leaf_11_06 11 112181 5 20000 0 = true := by rw [show 20000 = 16000 + 4000 by rfl, allCoverOdd_add]; simp [h3, leaf_11_06_c4]
    have h5 : allCoverOdd leaf_11_06 11 112181 5 24000 0 = true := by rw [show 24000 = 20000 + 4000 by rfl, allCoverOdd_add]; simp [h4, leaf_11_06_c5]
    have h6 : allCoverOdd leaf_11_06 11 112181 5 28000 0 = true := by rw [show 28000 = 24000 + 4000 by rfl, allCoverOdd_add]; simp [h5, leaf_11_06_c6]
    have h7 : allCoverOdd leaf_11_06 11 112181 5 32000 0 = true := by rw [show 32000 = 28000 + 4000 by rfl, allCoverOdd_add]; simp [h6, leaf_11_06_c7]
    have h8 : allCoverOdd leaf_11_06 11 112181 5 36000 0 = true := by rw [show 36000 = 32000 + 4000 by rfl, allCoverOdd_add]; simp [h7, leaf_11_06_c8]
    have h9 : allCoverOdd leaf_11_06 11 112181 5 40000 0 = true := by rw [show 40000 = 36000 + 4000 by rfl, allCoverOdd_add]; simp [h8, leaf_11_06_c9]
    have h10 : allCoverOdd leaf_11_06 11 112181 5 44000 0 = true := by rw [show 44000 = 40000 + 4000 by rfl, allCoverOdd_add]; simp [h9, leaf_11_06_c10]
    have h11 : allCoverOdd leaf_11_06 11 112181 5 48000 0 = true := by rw [show 48000 = 44000 + 4000 by rfl, allCoverOdd_add]; simp [h10, leaf_11_06_c11]
    have h12 : allCoverOdd leaf_11_06 11 112181 5 52000 0 = true := by rw [show 52000 = 48000 + 4000 by rfl, allCoverOdd_add]; simp [h11, leaf_11_06_c12]
    have h13 : allCoverOdd leaf_11_06 11 112181 5 56000 0 = true := by rw [show 56000 = 52000 + 4000 by rfl, allCoverOdd_add]; simp [h12, leaf_11_06_c13]
    have h14 : allCoverOdd leaf_11_06 11 112181 5 56086 0 = true := by rw [show 56086 = 56000 + 86 by rfl, allCoverOdd_add]; simp [h13, leaf_11_06_c14]
    exact h14
  exact allCover_of_odd leaf_11_06 11 112181 5 (by decide) (by simp) leaf_11_06_zero hcov

private lemma cov_11_07 : allCover leaf_11_07 11 112153 5 112153 0 = true := by
  have hcov : allCoverOdd leaf_11_07 11 112153 5 56072 0 = true := by
    have h0 := leaf_11_07_c0
    have h1 : allCoverOdd leaf_11_07 11 112153 5 8000 0 = true := by rw [show 8000 = 4000 + 4000 by rfl, allCoverOdd_add]; simp [h0, leaf_11_07_c1]
    have h2 : allCoverOdd leaf_11_07 11 112153 5 12000 0 = true := by rw [show 12000 = 8000 + 4000 by rfl, allCoverOdd_add]; simp [h1, leaf_11_07_c2]
    have h3 : allCoverOdd leaf_11_07 11 112153 5 16000 0 = true := by rw [show 16000 = 12000 + 4000 by rfl, allCoverOdd_add]; simp [h2, leaf_11_07_c3]
    have h4 : allCoverOdd leaf_11_07 11 112153 5 20000 0 = true := by rw [show 20000 = 16000 + 4000 by rfl, allCoverOdd_add]; simp [h3, leaf_11_07_c4]
    have h5 : allCoverOdd leaf_11_07 11 112153 5 24000 0 = true := by rw [show 24000 = 20000 + 4000 by rfl, allCoverOdd_add]; simp [h4, leaf_11_07_c5]
    have h6 : allCoverOdd leaf_11_07 11 112153 5 28000 0 = true := by rw [show 28000 = 24000 + 4000 by rfl, allCoverOdd_add]; simp [h5, leaf_11_07_c6]
    have h7 : allCoverOdd leaf_11_07 11 112153 5 32000 0 = true := by rw [show 32000 = 28000 + 4000 by rfl, allCoverOdd_add]; simp [h6, leaf_11_07_c7]
    have h8 : allCoverOdd leaf_11_07 11 112153 5 36000 0 = true := by rw [show 36000 = 32000 + 4000 by rfl, allCoverOdd_add]; simp [h7, leaf_11_07_c8]
    have h9 : allCoverOdd leaf_11_07 11 112153 5 40000 0 = true := by rw [show 40000 = 36000 + 4000 by rfl, allCoverOdd_add]; simp [h8, leaf_11_07_c9]
    have h10 : allCoverOdd leaf_11_07 11 112153 5 44000 0 = true := by rw [show 44000 = 40000 + 4000 by rfl, allCoverOdd_add]; simp [h9, leaf_11_07_c10]
    have h11 : allCoverOdd leaf_11_07 11 112153 5 48000 0 = true := by rw [show 48000 = 44000 + 4000 by rfl, allCoverOdd_add]; simp [h10, leaf_11_07_c11]
    have h12 : allCoverOdd leaf_11_07 11 112153 5 52000 0 = true := by rw [show 52000 = 48000 + 4000 by rfl, allCoverOdd_add]; simp [h11, leaf_11_07_c12]
    have h13 : allCoverOdd leaf_11_07 11 112153 5 56000 0 = true := by rw [show 56000 = 52000 + 4000 by rfl, allCoverOdd_add]; simp [h12, leaf_11_07_c13]
    have h14 : allCoverOdd leaf_11_07 11 112153 5 56072 0 = true := by rw [show 56072 = 56000 + 72 by rfl, allCoverOdd_add]; simp [h13, leaf_11_07_c14]
    exact h14
  exact allCover_of_odd leaf_11_07 11 112153 5 (by decide) (by simp) leaf_11_07_zero hcov

private lemma cov_11_08 : allCover leaf_11_08 11 112349 5 112349 0 = true := by
  have hcov : allCoverOdd leaf_11_08 11 112349 5 56170 0 = true := by
    have h0 := leaf_11_08_c0
    have h1 : allCoverOdd leaf_11_08 11 112349 5 8000 0 = true := by rw [show 8000 = 4000 + 4000 by rfl, allCoverOdd_add]; simp [h0, leaf_11_08_c1]
    have h2 : allCoverOdd leaf_11_08 11 112349 5 12000 0 = true := by rw [show 12000 = 8000 + 4000 by rfl, allCoverOdd_add]; simp [h1, leaf_11_08_c2]
    have h3 : allCoverOdd leaf_11_08 11 112349 5 16000 0 = true := by rw [show 16000 = 12000 + 4000 by rfl, allCoverOdd_add]; simp [h2, leaf_11_08_c3]
    have h4 : allCoverOdd leaf_11_08 11 112349 5 20000 0 = true := by rw [show 20000 = 16000 + 4000 by rfl, allCoverOdd_add]; simp [h3, leaf_11_08_c4]
    have h5 : allCoverOdd leaf_11_08 11 112349 5 24000 0 = true := by rw [show 24000 = 20000 + 4000 by rfl, allCoverOdd_add]; simp [h4, leaf_11_08_c5]
    have h6 : allCoverOdd leaf_11_08 11 112349 5 28000 0 = true := by rw [show 28000 = 24000 + 4000 by rfl, allCoverOdd_add]; simp [h5, leaf_11_08_c6]
    have h7 : allCoverOdd leaf_11_08 11 112349 5 32000 0 = true := by rw [show 32000 = 28000 + 4000 by rfl, allCoverOdd_add]; simp [h6, leaf_11_08_c7]
    have h8 : allCoverOdd leaf_11_08 11 112349 5 36000 0 = true := by rw [show 36000 = 32000 + 4000 by rfl, allCoverOdd_add]; simp [h7, leaf_11_08_c8]
    have h9 : allCoverOdd leaf_11_08 11 112349 5 40000 0 = true := by rw [show 40000 = 36000 + 4000 by rfl, allCoverOdd_add]; simp [h8, leaf_11_08_c9]
    have h10 : allCoverOdd leaf_11_08 11 112349 5 44000 0 = true := by rw [show 44000 = 40000 + 4000 by rfl, allCoverOdd_add]; simp [h9, leaf_11_08_c10]
    have h11 : allCoverOdd leaf_11_08 11 112349 5 48000 0 = true := by rw [show 48000 = 44000 + 4000 by rfl, allCoverOdd_add]; simp [h10, leaf_11_08_c11]
    have h12 : allCoverOdd leaf_11_08 11 112349 5 52000 0 = true := by rw [show 52000 = 48000 + 4000 by rfl, allCoverOdd_add]; simp [h11, leaf_11_08_c12]
    have h13 : allCoverOdd leaf_11_08 11 112349 5 56000 0 = true := by rw [show 56000 = 52000 + 4000 by rfl, allCoverOdd_add]; simp [h12, leaf_11_08_c13]
    have h14 : allCoverOdd leaf_11_08 11 112349 5 56170 0 = true := by rw [show 56170 = 56000 + 170 by rfl, allCoverOdd_add]; simp [h13, leaf_11_08_c14]
    exact h14
  exact allCover_of_odd leaf_11_08 11 112349 5 (by decide) (by simp) leaf_11_08_zero hcov

private lemma cov_11_09 : allCover leaf_11_09 11 112261 5 112261 0 = true := by
  have hcov : allCoverOdd leaf_11_09 11 112261 5 56126 0 = true := by
    have h0 := leaf_11_09_c0
    have h1 : allCoverOdd leaf_11_09 11 112261 5 8000 0 = true := by rw [show 8000 = 4000 + 4000 by rfl, allCoverOdd_add]; simp [h0, leaf_11_09_c1]
    have h2 : allCoverOdd leaf_11_09 11 112261 5 12000 0 = true := by rw [show 12000 = 8000 + 4000 by rfl, allCoverOdd_add]; simp [h1, leaf_11_09_c2]
    have h3 : allCoverOdd leaf_11_09 11 112261 5 16000 0 = true := by rw [show 16000 = 12000 + 4000 by rfl, allCoverOdd_add]; simp [h2, leaf_11_09_c3]
    have h4 : allCoverOdd leaf_11_09 11 112261 5 20000 0 = true := by rw [show 20000 = 16000 + 4000 by rfl, allCoverOdd_add]; simp [h3, leaf_11_09_c4]
    have h5 : allCoverOdd leaf_11_09 11 112261 5 24000 0 = true := by rw [show 24000 = 20000 + 4000 by rfl, allCoverOdd_add]; simp [h4, leaf_11_09_c5]
    have h6 : allCoverOdd leaf_11_09 11 112261 5 28000 0 = true := by rw [show 28000 = 24000 + 4000 by rfl, allCoverOdd_add]; simp [h5, leaf_11_09_c6]
    have h7 : allCoverOdd leaf_11_09 11 112261 5 32000 0 = true := by rw [show 32000 = 28000 + 4000 by rfl, allCoverOdd_add]; simp [h6, leaf_11_09_c7]
    have h8 : allCoverOdd leaf_11_09 11 112261 5 36000 0 = true := by rw [show 36000 = 32000 + 4000 by rfl, allCoverOdd_add]; simp [h7, leaf_11_09_c8]
    have h9 : allCoverOdd leaf_11_09 11 112261 5 40000 0 = true := by rw [show 40000 = 36000 + 4000 by rfl, allCoverOdd_add]; simp [h8, leaf_11_09_c9]
    have h10 : allCoverOdd leaf_11_09 11 112261 5 44000 0 = true := by rw [show 44000 = 40000 + 4000 by rfl, allCoverOdd_add]; simp [h9, leaf_11_09_c10]
    have h11 : allCoverOdd leaf_11_09 11 112261 5 48000 0 = true := by rw [show 48000 = 44000 + 4000 by rfl, allCoverOdd_add]; simp [h10, leaf_11_09_c11]
    have h12 : allCoverOdd leaf_11_09 11 112261 5 52000 0 = true := by rw [show 52000 = 48000 + 4000 by rfl, allCoverOdd_add]; simp [h11, leaf_11_09_c12]
    have h13 : allCoverOdd leaf_11_09 11 112261 5 56000 0 = true := by rw [show 56000 = 52000 + 4000 by rfl, allCoverOdd_add]; simp [h12, leaf_11_09_c13]
    have h14 : allCoverOdd leaf_11_09 11 112261 5 56126 0 = true := by rw [show 56126 = 56000 + 126 by rfl, allCoverOdd_add]; simp [h13, leaf_11_09_c14]
    exact h14
  exact allCover_of_odd leaf_11_09 11 112261 5 (by decide) (by simp) leaf_11_09_zero hcov

private lemma cov_11_10 : allCover leaf_11_10 11 112361 5 112361 0 = true := by
  have hcov : allCoverOdd leaf_11_10 11 112361 5 56176 0 = true := by
    have h0 := leaf_11_10_c0
    have h1 : allCoverOdd leaf_11_10 11 112361 5 8000 0 = true := by rw [show 8000 = 4000 + 4000 by rfl, allCoverOdd_add]; simp [h0, leaf_11_10_c1]
    have h2 : allCoverOdd leaf_11_10 11 112361 5 12000 0 = true := by rw [show 12000 = 8000 + 4000 by rfl, allCoverOdd_add]; simp [h1, leaf_11_10_c2]
    have h3 : allCoverOdd leaf_11_10 11 112361 5 16000 0 = true := by rw [show 16000 = 12000 + 4000 by rfl, allCoverOdd_add]; simp [h2, leaf_11_10_c3]
    have h4 : allCoverOdd leaf_11_10 11 112361 5 20000 0 = true := by rw [show 20000 = 16000 + 4000 by rfl, allCoverOdd_add]; simp [h3, leaf_11_10_c4]
    have h5 : allCoverOdd leaf_11_10 11 112361 5 24000 0 = true := by rw [show 24000 = 20000 + 4000 by rfl, allCoverOdd_add]; simp [h4, leaf_11_10_c5]
    have h6 : allCoverOdd leaf_11_10 11 112361 5 28000 0 = true := by rw [show 28000 = 24000 + 4000 by rfl, allCoverOdd_add]; simp [h5, leaf_11_10_c6]
    have h7 : allCoverOdd leaf_11_10 11 112361 5 32000 0 = true := by rw [show 32000 = 28000 + 4000 by rfl, allCoverOdd_add]; simp [h6, leaf_11_10_c7]
    have h8 : allCoverOdd leaf_11_10 11 112361 5 36000 0 = true := by rw [show 36000 = 32000 + 4000 by rfl, allCoverOdd_add]; simp [h7, leaf_11_10_c8]
    have h9 : allCoverOdd leaf_11_10 11 112361 5 40000 0 = true := by rw [show 40000 = 36000 + 4000 by rfl, allCoverOdd_add]; simp [h8, leaf_11_10_c9]
    have h10 : allCoverOdd leaf_11_10 11 112361 5 44000 0 = true := by rw [show 44000 = 40000 + 4000 by rfl, allCoverOdd_add]; simp [h9, leaf_11_10_c10]
    have h11 : allCoverOdd leaf_11_10 11 112361 5 48000 0 = true := by rw [show 48000 = 44000 + 4000 by rfl, allCoverOdd_add]; simp [h10, leaf_11_10_c11]
    have h12 : allCoverOdd leaf_11_10 11 112361 5 52000 0 = true := by rw [show 52000 = 48000 + 4000 by rfl, allCoverOdd_add]; simp [h11, leaf_11_10_c12]
    have h13 : allCoverOdd leaf_11_10 11 112361 5 56000 0 = true := by rw [show 56000 = 52000 + 4000 by rfl, allCoverOdd_add]; simp [h12, leaf_11_10_c13]
    have h14 : allCoverOdd leaf_11_10 11 112361 5 56176 0 = true := by rw [show 56176 = 56000 + 176 by rfl, allCoverOdd_add]; simp [h13, leaf_11_10_c14]
    exact h14
  exact allCover_of_odd leaf_11_10 11 112361 5 (by decide) (by simp) leaf_11_10_zero hcov

private lemma cov_11_11 : allCover leaf_11_11 11 112663 5 112663 0 = true := by
  have hcov : allCoverOdd leaf_11_11 11 112663 5 56327 0 = true := by
    have h0 := leaf_11_11_c0
    have h1 : allCoverOdd leaf_11_11 11 112663 5 8000 0 = true := by rw [show 8000 = 4000 + 4000 by rfl, allCoverOdd_add]; simp [h0, leaf_11_11_c1]
    have h2 : allCoverOdd leaf_11_11 11 112663 5 12000 0 = true := by rw [show 12000 = 8000 + 4000 by rfl, allCoverOdd_add]; simp [h1, leaf_11_11_c2]
    have h3 : allCoverOdd leaf_11_11 11 112663 5 16000 0 = true := by rw [show 16000 = 12000 + 4000 by rfl, allCoverOdd_add]; simp [h2, leaf_11_11_c3]
    have h4 : allCoverOdd leaf_11_11 11 112663 5 20000 0 = true := by rw [show 20000 = 16000 + 4000 by rfl, allCoverOdd_add]; simp [h3, leaf_11_11_c4]
    have h5 : allCoverOdd leaf_11_11 11 112663 5 24000 0 = true := by rw [show 24000 = 20000 + 4000 by rfl, allCoverOdd_add]; simp [h4, leaf_11_11_c5]
    have h6 : allCoverOdd leaf_11_11 11 112663 5 28000 0 = true := by rw [show 28000 = 24000 + 4000 by rfl, allCoverOdd_add]; simp [h5, leaf_11_11_c6]
    have h7 : allCoverOdd leaf_11_11 11 112663 5 32000 0 = true := by rw [show 32000 = 28000 + 4000 by rfl, allCoverOdd_add]; simp [h6, leaf_11_11_c7]
    have h8 : allCoverOdd leaf_11_11 11 112663 5 36000 0 = true := by rw [show 36000 = 32000 + 4000 by rfl, allCoverOdd_add]; simp [h7, leaf_11_11_c8]
    have h9 : allCoverOdd leaf_11_11 11 112663 5 40000 0 = true := by rw [show 40000 = 36000 + 4000 by rfl, allCoverOdd_add]; simp [h8, leaf_11_11_c9]
    have h10 : allCoverOdd leaf_11_11 11 112663 5 44000 0 = true := by rw [show 44000 = 40000 + 4000 by rfl, allCoverOdd_add]; simp [h9, leaf_11_11_c10]
    have h11 : allCoverOdd leaf_11_11 11 112663 5 48000 0 = true := by rw [show 48000 = 44000 + 4000 by rfl, allCoverOdd_add]; simp [h10, leaf_11_11_c11]
    have h12 : allCoverOdd leaf_11_11 11 112663 5 52000 0 = true := by rw [show 52000 = 48000 + 4000 by rfl, allCoverOdd_add]; simp [h11, leaf_11_11_c12]
    have h13 : allCoverOdd leaf_11_11 11 112663 5 56000 0 = true := by rw [show 56000 = 52000 + 4000 by rfl, allCoverOdd_add]; simp [h12, leaf_11_11_c13]
    have h14 : allCoverOdd leaf_11_11 11 112663 5 56327 0 = true := by rw [show 56327 = 56000 + 327 by rfl, allCoverOdd_add]; simp [h13, leaf_11_11_c14]
    exact h14
  exact allCover_of_odd leaf_11_11 11 112663 5 (by decide) (by simp) leaf_11_11_zero hcov

private lemma cov_11_12 : allCover leaf_11_12 11 112279 5 112279 0 = true := by
  have hcov : allCoverOdd leaf_11_12 11 112279 5 56135 0 = true := by
    have h0 := leaf_11_12_c0
    have h1 : allCoverOdd leaf_11_12 11 112279 5 8000 0 = true := by rw [show 8000 = 4000 + 4000 by rfl, allCoverOdd_add]; simp [h0, leaf_11_12_c1]
    have h2 : allCoverOdd leaf_11_12 11 112279 5 12000 0 = true := by rw [show 12000 = 8000 + 4000 by rfl, allCoverOdd_add]; simp [h1, leaf_11_12_c2]
    have h3 : allCoverOdd leaf_11_12 11 112279 5 16000 0 = true := by rw [show 16000 = 12000 + 4000 by rfl, allCoverOdd_add]; simp [h2, leaf_11_12_c3]
    have h4 : allCoverOdd leaf_11_12 11 112279 5 20000 0 = true := by rw [show 20000 = 16000 + 4000 by rfl, allCoverOdd_add]; simp [h3, leaf_11_12_c4]
    have h5 : allCoverOdd leaf_11_12 11 112279 5 24000 0 = true := by rw [show 24000 = 20000 + 4000 by rfl, allCoverOdd_add]; simp [h4, leaf_11_12_c5]
    have h6 : allCoverOdd leaf_11_12 11 112279 5 28000 0 = true := by rw [show 28000 = 24000 + 4000 by rfl, allCoverOdd_add]; simp [h5, leaf_11_12_c6]
    have h7 : allCoverOdd leaf_11_12 11 112279 5 32000 0 = true := by rw [show 32000 = 28000 + 4000 by rfl, allCoverOdd_add]; simp [h6, leaf_11_12_c7]
    have h8 : allCoverOdd leaf_11_12 11 112279 5 36000 0 = true := by rw [show 36000 = 32000 + 4000 by rfl, allCoverOdd_add]; simp [h7, leaf_11_12_c8]
    have h9 : allCoverOdd leaf_11_12 11 112279 5 40000 0 = true := by rw [show 40000 = 36000 + 4000 by rfl, allCoverOdd_add]; simp [h8, leaf_11_12_c9]
    have h10 : allCoverOdd leaf_11_12 11 112279 5 44000 0 = true := by rw [show 44000 = 40000 + 4000 by rfl, allCoverOdd_add]; simp [h9, leaf_11_12_c10]
    have h11 : allCoverOdd leaf_11_12 11 112279 5 48000 0 = true := by rw [show 48000 = 44000 + 4000 by rfl, allCoverOdd_add]; simp [h10, leaf_11_12_c11]
    have h12 : allCoverOdd leaf_11_12 11 112279 5 52000 0 = true := by rw [show 52000 = 48000 + 4000 by rfl, allCoverOdd_add]; simp [h11, leaf_11_12_c12]
    have h13 : allCoverOdd leaf_11_12 11 112279 5 56000 0 = true := by rw [show 56000 = 52000 + 4000 by rfl, allCoverOdd_add]; simp [h12, leaf_11_12_c13]
    have h14 : allCoverOdd leaf_11_12 11 112279 5 56135 0 = true := by rw [show 56135 = 56000 + 135 by rfl, allCoverOdd_add]; simp [h13, leaf_11_12_c14]
    exact h14
  exact allCover_of_odd leaf_11_12 11 112279 5 (by decide) (by simp) leaf_11_12_zero hcov

private lemma cov_11_13 : allCover leaf_11_13 11 112363 5 112363 0 = true := by
  have hcov : allCoverOdd leaf_11_13 11 112363 5 56177 0 = true := by
    have h0 := leaf_11_13_c0
    have h1 : allCoverOdd leaf_11_13 11 112363 5 8000 0 = true := by rw [show 8000 = 4000 + 4000 by rfl, allCoverOdd_add]; simp [h0, leaf_11_13_c1]
    have h2 : allCoverOdd leaf_11_13 11 112363 5 12000 0 = true := by rw [show 12000 = 8000 + 4000 by rfl, allCoverOdd_add]; simp [h1, leaf_11_13_c2]
    have h3 : allCoverOdd leaf_11_13 11 112363 5 16000 0 = true := by rw [show 16000 = 12000 + 4000 by rfl, allCoverOdd_add]; simp [h2, leaf_11_13_c3]
    have h4 : allCoverOdd leaf_11_13 11 112363 5 20000 0 = true := by rw [show 20000 = 16000 + 4000 by rfl, allCoverOdd_add]; simp [h3, leaf_11_13_c4]
    have h5 : allCoverOdd leaf_11_13 11 112363 5 24000 0 = true := by rw [show 24000 = 20000 + 4000 by rfl, allCoverOdd_add]; simp [h4, leaf_11_13_c5]
    have h6 : allCoverOdd leaf_11_13 11 112363 5 28000 0 = true := by rw [show 28000 = 24000 + 4000 by rfl, allCoverOdd_add]; simp [h5, leaf_11_13_c6]
    have h7 : allCoverOdd leaf_11_13 11 112363 5 32000 0 = true := by rw [show 32000 = 28000 + 4000 by rfl, allCoverOdd_add]; simp [h6, leaf_11_13_c7]
    have h8 : allCoverOdd leaf_11_13 11 112363 5 36000 0 = true := by rw [show 36000 = 32000 + 4000 by rfl, allCoverOdd_add]; simp [h7, leaf_11_13_c8]
    have h9 : allCoverOdd leaf_11_13 11 112363 5 40000 0 = true := by rw [show 40000 = 36000 + 4000 by rfl, allCoverOdd_add]; simp [h8, leaf_11_13_c9]
    have h10 : allCoverOdd leaf_11_13 11 112363 5 44000 0 = true := by rw [show 44000 = 40000 + 4000 by rfl, allCoverOdd_add]; simp [h9, leaf_11_13_c10]
    have h11 : allCoverOdd leaf_11_13 11 112363 5 48000 0 = true := by rw [show 48000 = 44000 + 4000 by rfl, allCoverOdd_add]; simp [h10, leaf_11_13_c11]
    have h12 : allCoverOdd leaf_11_13 11 112363 5 52000 0 = true := by rw [show 52000 = 48000 + 4000 by rfl, allCoverOdd_add]; simp [h11, leaf_11_13_c12]
    have h13 : allCoverOdd leaf_11_13 11 112363 5 56000 0 = true := by rw [show 56000 = 52000 + 4000 by rfl, allCoverOdd_add]; simp [h12, leaf_11_13_c13]
    have h14 : allCoverOdd leaf_11_13 11 112363 5 56177 0 = true := by rw [show 56177 = 56000 + 177 by rfl, allCoverOdd_add]; simp [h13, leaf_11_13_c14]
    exact h14
  exact allCover_of_odd leaf_11_13 11 112363 5 (by decide) (by simp) leaf_11_13_zero hcov

private lemma cov_11_14 : allCover leaf_11_14 11 112139 5 112139 0 = true := by
  have hcov : allCoverOdd leaf_11_14 11 112139 5 56065 0 = true := by
    have h0 := leaf_11_14_c0
    have h1 : allCoverOdd leaf_11_14 11 112139 5 8000 0 = true := by rw [show 8000 = 4000 + 4000 by rfl, allCoverOdd_add]; simp [h0, leaf_11_14_c1]
    have h2 : allCoverOdd leaf_11_14 11 112139 5 12000 0 = true := by rw [show 12000 = 8000 + 4000 by rfl, allCoverOdd_add]; simp [h1, leaf_11_14_c2]
    have h3 : allCoverOdd leaf_11_14 11 112139 5 16000 0 = true := by rw [show 16000 = 12000 + 4000 by rfl, allCoverOdd_add]; simp [h2, leaf_11_14_c3]
    have h4 : allCoverOdd leaf_11_14 11 112139 5 20000 0 = true := by rw [show 20000 = 16000 + 4000 by rfl, allCoverOdd_add]; simp [h3, leaf_11_14_c4]
    have h5 : allCoverOdd leaf_11_14 11 112139 5 24000 0 = true := by rw [show 24000 = 20000 + 4000 by rfl, allCoverOdd_add]; simp [h4, leaf_11_14_c5]
    have h6 : allCoverOdd leaf_11_14 11 112139 5 28000 0 = true := by rw [show 28000 = 24000 + 4000 by rfl, allCoverOdd_add]; simp [h5, leaf_11_14_c6]
    have h7 : allCoverOdd leaf_11_14 11 112139 5 32000 0 = true := by rw [show 32000 = 28000 + 4000 by rfl, allCoverOdd_add]; simp [h6, leaf_11_14_c7]
    have h8 : allCoverOdd leaf_11_14 11 112139 5 36000 0 = true := by rw [show 36000 = 32000 + 4000 by rfl, allCoverOdd_add]; simp [h7, leaf_11_14_c8]
    have h9 : allCoverOdd leaf_11_14 11 112139 5 40000 0 = true := by rw [show 40000 = 36000 + 4000 by rfl, allCoverOdd_add]; simp [h8, leaf_11_14_c9]
    have h10 : allCoverOdd leaf_11_14 11 112139 5 44000 0 = true := by rw [show 44000 = 40000 + 4000 by rfl, allCoverOdd_add]; simp [h9, leaf_11_14_c10]
    have h11 : allCoverOdd leaf_11_14 11 112139 5 48000 0 = true := by rw [show 48000 = 44000 + 4000 by rfl, allCoverOdd_add]; simp [h10, leaf_11_14_c11]
    have h12 : allCoverOdd leaf_11_14 11 112139 5 52000 0 = true := by rw [show 52000 = 48000 + 4000 by rfl, allCoverOdd_add]; simp [h11, leaf_11_14_c12]
    have h13 : allCoverOdd leaf_11_14 11 112139 5 56000 0 = true := by rw [show 56000 = 52000 + 4000 by rfl, allCoverOdd_add]; simp [h12, leaf_11_14_c13]
    have h14 : allCoverOdd leaf_11_14 11 112139 5 56065 0 = true := by rw [show 56065 = 56000 + 65 by rfl, allCoverOdd_add]; simp [h13, leaf_11_14_c14]
    exact h14
  exact allCover_of_odd leaf_11_14 11 112139 5 (by decide) (by simp) leaf_11_14_zero hcov

private lemma cov_11_15 : allCover leaf_11_15 11 112019 5 112019 0 = true := by
  have hcov : allCoverOdd leaf_11_15 11 112019 5 56005 0 = true := by
    have h0 := leaf_11_15_c0
    have h1 : allCoverOdd leaf_11_15 11 112019 5 8000 0 = true := by rw [show 8000 = 4000 + 4000 by rfl, allCoverOdd_add]; simp [h0, leaf_11_15_c1]
    have h2 : allCoverOdd leaf_11_15 11 112019 5 12000 0 = true := by rw [show 12000 = 8000 + 4000 by rfl, allCoverOdd_add]; simp [h1, leaf_11_15_c2]
    have h3 : allCoverOdd leaf_11_15 11 112019 5 16000 0 = true := by rw [show 16000 = 12000 + 4000 by rfl, allCoverOdd_add]; simp [h2, leaf_11_15_c3]
    have h4 : allCoverOdd leaf_11_15 11 112019 5 20000 0 = true := by rw [show 20000 = 16000 + 4000 by rfl, allCoverOdd_add]; simp [h3, leaf_11_15_c4]
    have h5 : allCoverOdd leaf_11_15 11 112019 5 24000 0 = true := by rw [show 24000 = 20000 + 4000 by rfl, allCoverOdd_add]; simp [h4, leaf_11_15_c5]
    have h6 : allCoverOdd leaf_11_15 11 112019 5 28000 0 = true := by rw [show 28000 = 24000 + 4000 by rfl, allCoverOdd_add]; simp [h5, leaf_11_15_c6]
    have h7 : allCoverOdd leaf_11_15 11 112019 5 32000 0 = true := by rw [show 32000 = 28000 + 4000 by rfl, allCoverOdd_add]; simp [h6, leaf_11_15_c7]
    have h8 : allCoverOdd leaf_11_15 11 112019 5 36000 0 = true := by rw [show 36000 = 32000 + 4000 by rfl, allCoverOdd_add]; simp [h7, leaf_11_15_c8]
    have h9 : allCoverOdd leaf_11_15 11 112019 5 40000 0 = true := by rw [show 40000 = 36000 + 4000 by rfl, allCoverOdd_add]; simp [h8, leaf_11_15_c9]
    have h10 : allCoverOdd leaf_11_15 11 112019 5 44000 0 = true := by rw [show 44000 = 40000 + 4000 by rfl, allCoverOdd_add]; simp [h9, leaf_11_15_c10]
    have h11 : allCoverOdd leaf_11_15 11 112019 5 48000 0 = true := by rw [show 48000 = 44000 + 4000 by rfl, allCoverOdd_add]; simp [h10, leaf_11_15_c11]
    have h12 : allCoverOdd leaf_11_15 11 112019 5 52000 0 = true := by rw [show 52000 = 48000 + 4000 by rfl, allCoverOdd_add]; simp [h11, leaf_11_15_c12]
    have h13 : allCoverOdd leaf_11_15 11 112019 5 56000 0 = true := by rw [show 56000 = 52000 + 4000 by rfl, allCoverOdd_add]; simp [h12, leaf_11_15_c13]
    have h14 : allCoverOdd leaf_11_15 11 112019 5 56005 0 = true := by rw [show 56005 = 56000 + 5 by rfl, allCoverOdd_add]; simp [h13, leaf_11_15_c14]
    exact h14
  exact allCover_of_odd leaf_11_15 11 112019 5 (by decide) (by simp) leaf_11_15_zero hcov

private lemma cov_11_16 : allCover leaf_11_16 11 112253 5 112253 0 = true := by
  have hcov : allCoverOdd leaf_11_16 11 112253 5 56122 0 = true := by
    have h0 := leaf_11_16_c0
    have h1 : allCoverOdd leaf_11_16 11 112253 5 8000 0 = true := by rw [show 8000 = 4000 + 4000 by rfl, allCoverOdd_add]; simp [h0, leaf_11_16_c1]
    have h2 : allCoverOdd leaf_11_16 11 112253 5 12000 0 = true := by rw [show 12000 = 8000 + 4000 by rfl, allCoverOdd_add]; simp [h1, leaf_11_16_c2]
    have h3 : allCoverOdd leaf_11_16 11 112253 5 16000 0 = true := by rw [show 16000 = 12000 + 4000 by rfl, allCoverOdd_add]; simp [h2, leaf_11_16_c3]
    have h4 : allCoverOdd leaf_11_16 11 112253 5 20000 0 = true := by rw [show 20000 = 16000 + 4000 by rfl, allCoverOdd_add]; simp [h3, leaf_11_16_c4]
    have h5 : allCoverOdd leaf_11_16 11 112253 5 24000 0 = true := by rw [show 24000 = 20000 + 4000 by rfl, allCoverOdd_add]; simp [h4, leaf_11_16_c5]
    have h6 : allCoverOdd leaf_11_16 11 112253 5 28000 0 = true := by rw [show 28000 = 24000 + 4000 by rfl, allCoverOdd_add]; simp [h5, leaf_11_16_c6]
    have h7 : allCoverOdd leaf_11_16 11 112253 5 32000 0 = true := by rw [show 32000 = 28000 + 4000 by rfl, allCoverOdd_add]; simp [h6, leaf_11_16_c7]
    have h8 : allCoverOdd leaf_11_16 11 112253 5 36000 0 = true := by rw [show 36000 = 32000 + 4000 by rfl, allCoverOdd_add]; simp [h7, leaf_11_16_c8]
    have h9 : allCoverOdd leaf_11_16 11 112253 5 40000 0 = true := by rw [show 40000 = 36000 + 4000 by rfl, allCoverOdd_add]; simp [h8, leaf_11_16_c9]
    have h10 : allCoverOdd leaf_11_16 11 112253 5 44000 0 = true := by rw [show 44000 = 40000 + 4000 by rfl, allCoverOdd_add]; simp [h9, leaf_11_16_c10]
    have h11 : allCoverOdd leaf_11_16 11 112253 5 48000 0 = true := by rw [show 48000 = 44000 + 4000 by rfl, allCoverOdd_add]; simp [h10, leaf_11_16_c11]
    have h12 : allCoverOdd leaf_11_16 11 112253 5 52000 0 = true := by rw [show 52000 = 48000 + 4000 by rfl, allCoverOdd_add]; simp [h11, leaf_11_16_c12]
    have h13 : allCoverOdd leaf_11_16 11 112253 5 56000 0 = true := by rw [show 56000 = 52000 + 4000 by rfl, allCoverOdd_add]; simp [h12, leaf_11_16_c13]
    have h14 : allCoverOdd leaf_11_16 11 112253 5 56122 0 = true := by rw [show 56122 = 56000 + 122 by rfl, allCoverOdd_add]; simp [h13, leaf_11_16_c14]
    exact h14
  exact allCover_of_odd leaf_11_16 11 112253 5 (by decide) (by simp) leaf_11_16_zero hcov

private lemma cov_11_17 : allCover leaf_11_17 11 112741 5 112741 0 = true := by
  have hcov : allCoverOdd leaf_11_17 11 112741 5 56366 0 = true := by
    have h0 := leaf_11_17_c0
    have h1 : allCoverOdd leaf_11_17 11 112741 5 8000 0 = true := by rw [show 8000 = 4000 + 4000 by rfl, allCoverOdd_add]; simp [h0, leaf_11_17_c1]
    have h2 : allCoverOdd leaf_11_17 11 112741 5 12000 0 = true := by rw [show 12000 = 8000 + 4000 by rfl, allCoverOdd_add]; simp [h1, leaf_11_17_c2]
    have h3 : allCoverOdd leaf_11_17 11 112741 5 16000 0 = true := by rw [show 16000 = 12000 + 4000 by rfl, allCoverOdd_add]; simp [h2, leaf_11_17_c3]
    have h4 : allCoverOdd leaf_11_17 11 112741 5 20000 0 = true := by rw [show 20000 = 16000 + 4000 by rfl, allCoverOdd_add]; simp [h3, leaf_11_17_c4]
    have h5 : allCoverOdd leaf_11_17 11 112741 5 24000 0 = true := by rw [show 24000 = 20000 + 4000 by rfl, allCoverOdd_add]; simp [h4, leaf_11_17_c5]
    have h6 : allCoverOdd leaf_11_17 11 112741 5 28000 0 = true := by rw [show 28000 = 24000 + 4000 by rfl, allCoverOdd_add]; simp [h5, leaf_11_17_c6]
    have h7 : allCoverOdd leaf_11_17 11 112741 5 32000 0 = true := by rw [show 32000 = 28000 + 4000 by rfl, allCoverOdd_add]; simp [h6, leaf_11_17_c7]
    have h8 : allCoverOdd leaf_11_17 11 112741 5 36000 0 = true := by rw [show 36000 = 32000 + 4000 by rfl, allCoverOdd_add]; simp [h7, leaf_11_17_c8]
    have h9 : allCoverOdd leaf_11_17 11 112741 5 40000 0 = true := by rw [show 40000 = 36000 + 4000 by rfl, allCoverOdd_add]; simp [h8, leaf_11_17_c9]
    have h10 : allCoverOdd leaf_11_17 11 112741 5 44000 0 = true := by rw [show 44000 = 40000 + 4000 by rfl, allCoverOdd_add]; simp [h9, leaf_11_17_c10]
    have h11 : allCoverOdd leaf_11_17 11 112741 5 48000 0 = true := by rw [show 48000 = 44000 + 4000 by rfl, allCoverOdd_add]; simp [h10, leaf_11_17_c11]
    have h12 : allCoverOdd leaf_11_17 11 112741 5 52000 0 = true := by rw [show 52000 = 48000 + 4000 by rfl, allCoverOdd_add]; simp [h11, leaf_11_17_c12]
    have h13 : allCoverOdd leaf_11_17 11 112741 5 56000 0 = true := by rw [show 56000 = 52000 + 4000 by rfl, allCoverOdd_add]; simp [h12, leaf_11_17_c13]
    have h14 : allCoverOdd leaf_11_17 11 112741 5 56366 0 = true := by rw [show 56366 = 56000 + 366 by rfl, allCoverOdd_add]; simp [h13, leaf_11_17_c14]
    exact h14
  exact allCover_of_odd leaf_11_17 11 112741 5 (by decide) (by simp) leaf_11_17_zero hcov

private lemma cov_11_18 : allCover leaf_11_18 11 112061 5 112061 0 = true := by
  have hcov : allCoverOdd leaf_11_18 11 112061 5 56026 0 = true := by
    have h0 := leaf_11_18_c0
    have h1 : allCoverOdd leaf_11_18 11 112061 5 8000 0 = true := by rw [show 8000 = 4000 + 4000 by rfl, allCoverOdd_add]; simp [h0, leaf_11_18_c1]
    have h2 : allCoverOdd leaf_11_18 11 112061 5 12000 0 = true := by rw [show 12000 = 8000 + 4000 by rfl, allCoverOdd_add]; simp [h1, leaf_11_18_c2]
    have h3 : allCoverOdd leaf_11_18 11 112061 5 16000 0 = true := by rw [show 16000 = 12000 + 4000 by rfl, allCoverOdd_add]; simp [h2, leaf_11_18_c3]
    have h4 : allCoverOdd leaf_11_18 11 112061 5 20000 0 = true := by rw [show 20000 = 16000 + 4000 by rfl, allCoverOdd_add]; simp [h3, leaf_11_18_c4]
    have h5 : allCoverOdd leaf_11_18 11 112061 5 24000 0 = true := by rw [show 24000 = 20000 + 4000 by rfl, allCoverOdd_add]; simp [h4, leaf_11_18_c5]
    have h6 : allCoverOdd leaf_11_18 11 112061 5 28000 0 = true := by rw [show 28000 = 24000 + 4000 by rfl, allCoverOdd_add]; simp [h5, leaf_11_18_c6]
    have h7 : allCoverOdd leaf_11_18 11 112061 5 32000 0 = true := by rw [show 32000 = 28000 + 4000 by rfl, allCoverOdd_add]; simp [h6, leaf_11_18_c7]
    have h8 : allCoverOdd leaf_11_18 11 112061 5 36000 0 = true := by rw [show 36000 = 32000 + 4000 by rfl, allCoverOdd_add]; simp [h7, leaf_11_18_c8]
    have h9 : allCoverOdd leaf_11_18 11 112061 5 40000 0 = true := by rw [show 40000 = 36000 + 4000 by rfl, allCoverOdd_add]; simp [h8, leaf_11_18_c9]
    have h10 : allCoverOdd leaf_11_18 11 112061 5 44000 0 = true := by rw [show 44000 = 40000 + 4000 by rfl, allCoverOdd_add]; simp [h9, leaf_11_18_c10]
    have h11 : allCoverOdd leaf_11_18 11 112061 5 48000 0 = true := by rw [show 48000 = 44000 + 4000 by rfl, allCoverOdd_add]; simp [h10, leaf_11_18_c11]
    have h12 : allCoverOdd leaf_11_18 11 112061 5 52000 0 = true := by rw [show 52000 = 48000 + 4000 by rfl, allCoverOdd_add]; simp [h11, leaf_11_18_c12]
    have h13 : allCoverOdd leaf_11_18 11 112061 5 56000 0 = true := by rw [show 56000 = 52000 + 4000 by rfl, allCoverOdd_add]; simp [h12, leaf_11_18_c13]
    have h14 : allCoverOdd leaf_11_18 11 112061 5 56026 0 = true := by rw [show 56026 = 56000 + 26 by rfl, allCoverOdd_add]; simp [h13, leaf_11_18_c14]
    exact h14
  exact allCover_of_odd leaf_11_18 11 112061 5 (by decide) (by simp) leaf_11_18_zero hcov

private lemma cov_11_19 : allCover leaf_11_19 11 112103 5 112103 0 = true := by
  have hcov : allCoverOdd leaf_11_19 11 112103 5 56047 0 = true := by
    have h0 := leaf_11_19_c0
    have h1 : allCoverOdd leaf_11_19 11 112103 5 8000 0 = true := by rw [show 8000 = 4000 + 4000 by rfl, allCoverOdd_add]; simp [h0, leaf_11_19_c1]
    have h2 : allCoverOdd leaf_11_19 11 112103 5 12000 0 = true := by rw [show 12000 = 8000 + 4000 by rfl, allCoverOdd_add]; simp [h1, leaf_11_19_c2]
    have h3 : allCoverOdd leaf_11_19 11 112103 5 16000 0 = true := by rw [show 16000 = 12000 + 4000 by rfl, allCoverOdd_add]; simp [h2, leaf_11_19_c3]
    have h4 : allCoverOdd leaf_11_19 11 112103 5 20000 0 = true := by rw [show 20000 = 16000 + 4000 by rfl, allCoverOdd_add]; simp [h3, leaf_11_19_c4]
    have h5 : allCoverOdd leaf_11_19 11 112103 5 24000 0 = true := by rw [show 24000 = 20000 + 4000 by rfl, allCoverOdd_add]; simp [h4, leaf_11_19_c5]
    have h6 : allCoverOdd leaf_11_19 11 112103 5 28000 0 = true := by rw [show 28000 = 24000 + 4000 by rfl, allCoverOdd_add]; simp [h5, leaf_11_19_c6]
    have h7 : allCoverOdd leaf_11_19 11 112103 5 32000 0 = true := by rw [show 32000 = 28000 + 4000 by rfl, allCoverOdd_add]; simp [h6, leaf_11_19_c7]
    have h8 : allCoverOdd leaf_11_19 11 112103 5 36000 0 = true := by rw [show 36000 = 32000 + 4000 by rfl, allCoverOdd_add]; simp [h7, leaf_11_19_c8]
    have h9 : allCoverOdd leaf_11_19 11 112103 5 40000 0 = true := by rw [show 40000 = 36000 + 4000 by rfl, allCoverOdd_add]; simp [h8, leaf_11_19_c9]
    have h10 : allCoverOdd leaf_11_19 11 112103 5 44000 0 = true := by rw [show 44000 = 40000 + 4000 by rfl, allCoverOdd_add]; simp [h9, leaf_11_19_c10]
    have h11 : allCoverOdd leaf_11_19 11 112103 5 48000 0 = true := by rw [show 48000 = 44000 + 4000 by rfl, allCoverOdd_add]; simp [h10, leaf_11_19_c11]
    have h12 : allCoverOdd leaf_11_19 11 112103 5 52000 0 = true := by rw [show 52000 = 48000 + 4000 by rfl, allCoverOdd_add]; simp [h11, leaf_11_19_c12]
    have h13 : allCoverOdd leaf_11_19 11 112103 5 56000 0 = true := by rw [show 56000 = 52000 + 4000 by rfl, allCoverOdd_add]; simp [h12, leaf_11_19_c13]
    have h14 : allCoverOdd leaf_11_19 11 112103 5 56047 0 = true := by rw [show 56047 = 56000 + 47 by rfl, allCoverOdd_add]; simp [h13, leaf_11_19_c14]
    exact h14
  exact allCover_of_odd leaf_11_19 11 112103 5 (by decide) (by simp) leaf_11_19_zero hcov

private lemma M_11_gt : 1 < M_11 := by decide +kernel

private lemma ps_11_dvd : ∀ x ∈ ps_11, 1 < x.1 ∧ x.1 ∣ M_11 := by decide +kernel

private lemma ps_11_cov : ∀ x ∈ ps_11, 1 < x.1 ∧ x.1 ∣ M_11 ∧ allCover x.2.2 11 x.1 x.2.1 x.1 0 = true := by
  intro x hx
  have hd := ps_11_dvd x hx
  simp only [ps_11, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨hd.1, hd.2, cov_11_00⟩
  · exact ⟨hd.1, hd.2, cov_11_01⟩
  · exact ⟨hd.1, hd.2, cov_11_02⟩
  · exact ⟨hd.1, hd.2, cov_11_03⟩
  · exact ⟨hd.1, hd.2, cov_11_04⟩
  · exact ⟨hd.1, hd.2, cov_11_05⟩
  · exact ⟨hd.1, hd.2, cov_11_06⟩
  · exact ⟨hd.1, hd.2, cov_11_07⟩
  · exact ⟨hd.1, hd.2, cov_11_08⟩
  · exact ⟨hd.1, hd.2, cov_11_09⟩
  · exact ⟨hd.1, hd.2, cov_11_10⟩
  · exact ⟨hd.1, hd.2, cov_11_11⟩
  · exact ⟨hd.1, hd.2, cov_11_12⟩
  · exact ⟨hd.1, hd.2, cov_11_13⟩
  · exact ⟨hd.1, hd.2, cov_11_14⟩
  · exact ⟨hd.1, hd.2, cov_11_15⟩
  · exact ⟨hd.1, hd.2, cov_11_16⟩
  · exact ⟨hd.1, hd.2, cov_11_17⟩
  · exact ⟨hd.1, hd.2, cov_11_18⟩
  · exact ⟨hd.1, hd.2, cov_11_19⟩

private lemma fac_11_0 : (2 - 1).factorial % M_11 = 1 := by simp [Nat.mod_eq_of_lt M_11_gt]

private lemma fac_11_1 : (2501).factorial % M_11 = 20316149914714761426960491306418790496184969032644251157597054994382430083164398328986339553227174802 := by
  have h := congrArg Prod.snd pass_11_c0
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_11 M_11_gt 2500 2 1 (by omega)
    (by rw [show 2 - 1 = 1 by rfl]; exact fac_11_0.symm)
  rw [show 2 - 1 + 2500 = 2501 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_11_2 : (5001).factorial % M_11 = 34342204713951846824801952162020689344898473575906756139416402823265160844006015480382720966099900518 := by
  have h := congrArg Prod.snd pass_11_c1
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_11 M_11_gt 2500 2502 20316149914714761426960491306418790496184969032644251157597054994382430083164398328986339553227174802 (by omega)
    (by rw [show 2502 - 1 = 2501 by rfl]; exact fac_11_1.symm)
  rw [show 2502 - 1 + 2500 = 5001 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_11_3 : (7501).factorial % M_11 = 82971159589347880211413627627421481205156255069186281827013764937289494300197789789141760382481765624 := by
  have h := congrArg Prod.snd pass_11_c2
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_11 M_11_gt 2500 5002 34342204713951846824801952162020689344898473575906756139416402823265160844006015480382720966099900518 (by omega)
    (by rw [show 5002 - 1 = 5001 by rfl]; exact fac_11_2.symm)
  rw [show 5002 - 1 + 2500 = 7501 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_11_4 : (10001).factorial % M_11 = 58611531578060463255051226412072123909661451402844952376573484994121846658793309915389955099827441142 := by
  have h := congrArg Prod.snd pass_11_c3
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_11 M_11_gt 2500 7502 82971159589347880211413627627421481205156255069186281827013764937289494300197789789141760382481765624 (by omega)
    (by rw [show 7502 - 1 = 7501 by rfl]; exact fac_11_3.symm)
  rw [show 7502 - 1 + 2500 = 10001 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_11_5 : (12501).factorial % M_11 = 99503849208586674166633190522147676619296876604319039390848000985386995120878440994142517423681161369 := by
  have h := congrArg Prod.snd pass_11_c4
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_11 M_11_gt 2500 10002 58611531578060463255051226412072123909661451402844952376573484994121846658793309915389955099827441142 (by omega)
    (by rw [show 10002 - 1 = 10001 by rfl]; exact fac_11_4.symm)
  rw [show 10002 - 1 + 2500 = 12501 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_11_6 : (15001).factorial % M_11 = 40905510858916889963399406979919439426924910823465655107884121737649090323777020247887237515582932408 := by
  have h := congrArg Prod.snd pass_11_c5
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_11 M_11_gt 2500 12502 99503849208586674166633190522147676619296876604319039390848000985386995120878440994142517423681161369 (by omega)
    (by rw [show 12502 - 1 = 12501 by rfl]; exact fac_11_5.symm)
  rw [show 12502 - 1 + 2500 = 15001 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_11_7 : (17501).factorial % M_11 = 63127459171811275462936245205976745665833562955802306906300072964214122247630268311620999851560321571 := by
  have h := congrArg Prod.snd pass_11_c6
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_11 M_11_gt 2500 15002 40905510858916889963399406979919439426924910823465655107884121737649090323777020247887237515582932408 (by omega)
    (by rw [show 15002 - 1 = 15001 by rfl]; exact fac_11_6.symm)
  rw [show 15002 - 1 + 2500 = 17501 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_11_8 : (20001).factorial % M_11 = 96479059170388948212969504735812588699571287729165279236646393191055935957500788389184420403222604127 := by
  have h := congrArg Prod.snd pass_11_c7
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_11 M_11_gt 2500 17502 63127459171811275462936245205976745665833562955802306906300072964214122247630268311620999851560321571 (by omega)
    (by rw [show 17502 - 1 = 17501 by rfl]; exact fac_11_7.symm)
  rw [show 17502 - 1 + 2500 = 20001 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_11_9 : (22501).factorial % M_11 = 11319414020213877181328994671825141270946250206492468854355024426745503862199896127245523178541155398 := by
  have h := congrArg Prod.snd pass_11_c8
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_11 M_11_gt 2500 20002 96479059170388948212969504735812588699571287729165279236646393191055935957500788389184420403222604127 (by omega)
    (by rw [show 20002 - 1 = 20001 by rfl]; exact fac_11_8.symm)
  rw [show 20002 - 1 + 2500 = 22501 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_11_10 : (25001).factorial % M_11 = 96054536652366102914750626727827145962477907583658119049361744328710823551440535274195622915165168559 := by
  have h := congrArg Prod.snd pass_11_c9
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_11 M_11_gt 2500 22502 11319414020213877181328994671825141270946250206492468854355024426745503862199896127245523178541155398 (by omega)
    (by rw [show 22502 - 1 = 22501 by rfl]; exact fac_11_9.symm)
  rw [show 22502 - 1 + 2500 = 25001 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_11_11 : (27501).factorial % M_11 = 35544108772505187601866280745578857920581814688684787561264275284081432730965046952423058976693429067 := by
  have h := congrArg Prod.snd pass_11_c10
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_11 M_11_gt 2500 25002 96054536652366102914750626727827145962477907583658119049361744328710823551440535274195622915165168559 (by omega)
    (by rw [show 25002 - 1 = 25001 by rfl]; exact fac_11_10.symm)
  rw [show 25002 - 1 + 2500 = 27501 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_11_12 : (30001).factorial % M_11 = 27071167965273235698091341506552685778432220020785070557686849381145819621821563791887034476095639869 := by
  have h := congrArg Prod.snd pass_11_c11
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_11 M_11_gt 2500 27502 35544108772505187601866280745578857920581814688684787561264275284081432730965046952423058976693429067 (by omega)
    (by rw [show 27502 - 1 = 27501 by rfl]; exact fac_11_11.symm)
  rw [show 27502 - 1 + 2500 = 30001 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_11_13 : (32501).factorial % M_11 = 24257187801332711219913124546933826337054024896503433804825626305047942878750797566971835438951299857 := by
  have h := congrArg Prod.snd pass_11_c12
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_11 M_11_gt 2500 30002 27071167965273235698091341506552685778432220020785070557686849381145819621821563791887034476095639869 (by omega)
    (by rw [show 30002 - 1 = 30001 by rfl]; exact fac_11_12.symm)
  rw [show 30002 - 1 + 2500 = 32501 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_11_14 : (35001).factorial % M_11 = 56130425709236248269676768091581481695942188381618677713317073324154256173372561357573269031192421322 := by
  have h := congrArg Prod.snd pass_11_c13
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_11 M_11_gt 2500 32502 24257187801332711219913124546933826337054024896503433804825626305047942878750797566971835438951299857 (by omega)
    (by rw [show 32502 - 1 = 32501 by rfl]; exact fac_11_13.symm)
  rw [show 32502 - 1 + 2500 = 35001 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_11_15 : (37501).factorial % M_11 = 22889484762573875019346349377705389149400275470860509082859155582263729014336237811842794371655009937 := by
  have h := congrArg Prod.snd pass_11_c14
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_11 M_11_gt 2500 35002 56130425709236248269676768091581481695942188381618677713317073324154256173372561357573269031192421322 (by omega)
    (by rw [show 35002 - 1 = 35001 by rfl]; exact fac_11_14.symm)
  rw [show 35002 - 1 + 2500 = 37501 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_11_16 : (40001).factorial % M_11 = 30513191866347078578108949844964680881138310739720250988815950121819584156660575672977604855131815483 := by
  have h := congrArg Prod.snd pass_11_c15
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_11 M_11_gt 2500 37502 22889484762573875019346349377705389149400275470860509082859155582263729014336237811842794371655009937 (by omega)
    (by rw [show 37502 - 1 = 37501 by rfl]; exact fac_11_15.symm)
  rw [show 37502 - 1 + 2500 = 40001 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_11_17 : (42501).factorial % M_11 = 77043042331332905576528556335733082334359581652186704568409253487820384639340534184621306853865126470 := by
  have h := congrArg Prod.snd pass_11_c16
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_11 M_11_gt 2500 40002 30513191866347078578108949844964680881138310739720250988815950121819584156660575672977604855131815483 (by omega)
    (by rw [show 40002 - 1 = 40001 by rfl]; exact fac_11_16.symm)
  rw [show 40002 - 1 + 2500 = 42501 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_11_18 : (45001).factorial % M_11 = 24417507882974591252101837496504045346617604651737992882102215737288458387505122936027714668245335946 := by
  have h := congrArg Prod.snd pass_11_c17
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_11 M_11_gt 2500 42502 77043042331332905576528556335733082334359581652186704568409253487820384639340534184621306853865126470 (by omega)
    (by rw [show 42502 - 1 = 42501 by rfl]; exact fac_11_17.symm)
  rw [show 42502 - 1 + 2500 = 45001 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_11_19 : (47501).factorial % M_11 = 86484435970227278559296007157389888394799318035182602124326597315074367237103275006719605612688620392 := by
  have h := congrArg Prod.snd pass_11_c18
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_11 M_11_gt 2500 45002 24417507882974591252101837496504045346617604651737992882102215737288458387505122936027714668245335946 (by omega)
    (by rw [show 45002 - 1 = 45001 by rfl]; exact fac_11_18.symm)
  rw [show 45002 - 1 + 2500 = 47501 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_11_20 : (50001).factorial % M_11 = 2338583584670137957420463523842169857245482144755884306149379971016255317775985831229990959423730884 := by
  have h := congrArg Prod.snd pass_11_c19
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_11 M_11_gt 2500 47502 86484435970227278559296007157389888394799318035182602124326597315074367237103275006719605612688620392 (by omega)
    (by rw [show 47502 - 1 = 47501 by rfl]; exact fac_11_19.symm)
  rw [show 47502 - 1 + 2500 = 50001 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_11_21 : (52501).factorial % M_11 = 71436920781017516327295514786258677780570344019560851032182851349168601844844787755792762019951993487 := by
  have h := congrArg Prod.snd pass_11_c20
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_11 M_11_gt 2500 50002 2338583584670137957420463523842169857245482144755884306149379971016255317775985831229990959423730884 (by omega)
    (by rw [show 50002 - 1 = 50001 by rfl]; exact fac_11_20.symm)
  rw [show 50002 - 1 + 2500 = 52501 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_11_22 : (55001).factorial % M_11 = 19238199544912020908727101332167292340174977549212650437830462409928543452851860229712823999731136239 := by
  have h := congrArg Prod.snd pass_11_c21
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_11 M_11_gt 2500 52502 71436920781017516327295514786258677780570344019560851032182851349168601844844787755792762019951993487 (by omega)
    (by rw [show 52502 - 1 = 52501 by rfl]; exact fac_11_21.symm)
  rw [show 52502 - 1 + 2500 = 55001 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_11_23 : (57501).factorial % M_11 = 37240847945731059021053379506926488605705764106435972481004095295789774460506912112439712520679542921 := by
  have h := congrArg Prod.snd pass_11_c22
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_11 M_11_gt 2500 55002 19238199544912020908727101332167292340174977549212650437830462409928543452851860229712823999731136239 (by omega)
    (by rw [show 55002 - 1 = 55001 by rfl]; exact fac_11_22.symm)
  rw [show 55002 - 1 + 2500 = 57501 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_11_24 : (60001).factorial % M_11 = 42792666138206738875595080893363873794221889922715816721947943433574893553810215502925284126079572794 := by
  have h := congrArg Prod.snd pass_11_c23
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_11 M_11_gt 2500 57502 37240847945731059021053379506926488605705764106435972481004095295789774460506912112439712520679542921 (by omega)
    (by rw [show 57502 - 1 = 57501 by rfl]; exact fac_11_23.symm)
  rw [show 57502 - 1 + 2500 = 60001 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_11_25 : (62501).factorial % M_11 = 94536310286452242400121914282473390498932182192850538536077210950345504920951980172536696689974151583 := by
  have h := congrArg Prod.snd pass_11_c24
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_11 M_11_gt 2500 60002 42792666138206738875595080893363873794221889922715816721947943433574893553810215502925284126079572794 (by omega)
    (by rw [show 60002 - 1 = 60001 by rfl]; exact fac_11_24.symm)
  rw [show 60002 - 1 + 2500 = 62501 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_11_26 : (65001).factorial % M_11 = 7329459119333734339840098771125312287591301521788783856181703356967531834678226764888661187261961405 := by
  have h := congrArg Prod.snd pass_11_c25
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_11 M_11_gt 2500 62502 94536310286452242400121914282473390498932182192850538536077210950345504920951980172536696689974151583 (by omega)
    (by rw [show 62502 - 1 = 62501 by rfl]; exact fac_11_25.symm)
  rw [show 62502 - 1 + 2500 = 65001 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_11_27 : (67501).factorial % M_11 = 32454740182386403052479005101259810373171139555140443635551264749586296116992693041233275717964413497 := by
  have h := congrArg Prod.snd pass_11_c26
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_11 M_11_gt 2500 65002 7329459119333734339840098771125312287591301521788783856181703356967531834678226764888661187261961405 (by omega)
    (by rw [show 65002 - 1 = 65001 by rfl]; exact fac_11_26.symm)
  rw [show 65002 - 1 + 2500 = 67501 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_11_28 : (70001).factorial % M_11 = 31514231218848819915167373160028481251272006905639557976385916496719473122002507714116014832903463392 := by
  have h := congrArg Prod.snd pass_11_c27
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_11 M_11_gt 2500 67502 32454740182386403052479005101259810373171139555140443635551264749586296116992693041233275717964413497 (by omega)
    (by rw [show 67502 - 1 = 67501 by rfl]; exact fac_11_27.symm)
  rw [show 67502 - 1 + 2500 = 70001 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_11_29 : (72501).factorial % M_11 = 50456199639172887238398623710183992363257368798255780242609563930169739492010248364176522954249489878 := by
  have h := congrArg Prod.snd pass_11_c28
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_11 M_11_gt 2500 70002 31514231218848819915167373160028481251272006905639557976385916496719473122002507714116014832903463392 (by omega)
    (by rw [show 70002 - 1 = 70001 by rfl]; exact fac_11_28.symm)
  rw [show 70002 - 1 + 2500 = 72501 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_11_30 : (75001).factorial % M_11 = 89616059052526903524739832617858234371892113681916282955265386906602207292890923002211292350483473225 := by
  have h := congrArg Prod.snd pass_11_c29
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_11 M_11_gt 2500 72502 50456199639172887238398623710183992363257368798255780242609563930169739492010248364176522954249489878 (by omega)
    (by rw [show 72502 - 1 = 72501 by rfl]; exact fac_11_29.symm)
  rw [show 72502 - 1 + 2500 = 75001 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_11_31 : (77501).factorial % M_11 = 97391316658159720021020803137698271384244318235042456379191023286360844304162558649179484109057087647 := by
  have h := congrArg Prod.snd pass_11_c30
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_11 M_11_gt 2500 75002 89616059052526903524739832617858234371892113681916282955265386906602207292890923002211292350483473225 (by omega)
    (by rw [show 75002 - 1 = 75001 by rfl]; exact fac_11_30.symm)
  rw [show 75002 - 1 + 2500 = 77501 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_11_32 : (80001).factorial % M_11 = 62266183027604532758564026068937012636693161246223566950240340386177132374451458653676617212244933918 := by
  have h := congrArg Prod.snd pass_11_c31
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_11 M_11_gt 2500 77502 97391316658159720021020803137698271384244318235042456379191023286360844304162558649179484109057087647 (by omega)
    (by rw [show 77502 - 1 = 77501 by rfl]; exact fac_11_31.symm)
  rw [show 77502 - 1 + 2500 = 80001 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_11_33 : (82501).factorial % M_11 = 89451667602186323332070493219421563693933881044174877879624627606354752556698692585447281318776878947 := by
  have h := congrArg Prod.snd pass_11_c32
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_11 M_11_gt 2500 80002 62266183027604532758564026068937012636693161246223566950240340386177132374451458653676617212244933918 (by omega)
    (by rw [show 80002 - 1 = 80001 by rfl]; exact fac_11_32.symm)
  rw [show 80002 - 1 + 2500 = 82501 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_11_34 : (85001).factorial % M_11 = 19318107389162071716179333589466676069477141064432340599586046672056618228624844053592128112340657754 := by
  have h := congrArg Prod.snd pass_11_c33
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_11 M_11_gt 2500 82502 89451667602186323332070493219421563693933881044174877879624627606354752556698692585447281318776878947 (by omega)
    (by rw [show 82502 - 1 = 82501 by rfl]; exact fac_11_33.symm)
  rw [show 82502 - 1 + 2500 = 85001 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_11_35 : (87501).factorial % M_11 = 20374680287072639373529277496732523760127948128179574398921959349236582158993655183261970641466056492 := by
  have h := congrArg Prod.snd pass_11_c34
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_11 M_11_gt 2500 85002 19318107389162071716179333589466676069477141064432340599586046672056618228624844053592128112340657754 (by omega)
    (by rw [show 85002 - 1 = 85001 by rfl]; exact fac_11_34.symm)
  rw [show 85002 - 1 + 2500 = 87501 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_11_36 : (90001).factorial % M_11 = 30334063803285951792422499629751182345008206718038117991391446455251148218250032237967983391121811347 := by
  have h := congrArg Prod.snd pass_11_c35
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_11 M_11_gt 2500 87502 20374680287072639373529277496732523760127948128179574398921959349236582158993655183261970641466056492 (by omega)
    (by rw [show 87502 - 1 = 87501 by rfl]; exact fac_11_35.symm)
  rw [show 87502 - 1 + 2500 = 90001 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_11_37 : (92501).factorial % M_11 = 92418664219155518323748371586066760609461015343668075925061589201602052952418683732848267646456971734 := by
  have h := congrArg Prod.snd pass_11_c36
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_11 M_11_gt 2500 90002 30334063803285951792422499629751182345008206718038117991391446455251148218250032237967983391121811347 (by omega)
    (by rw [show 90002 - 1 = 90001 by rfl]; exact fac_11_36.symm)
  rw [show 90002 - 1 + 2500 = 92501 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_11_38 : (95001).factorial % M_11 = 47588167354902172157715271638636159412005897008388057177084044426395041975440835393440778772929178641 := by
  have h := congrArg Prod.snd pass_11_c37
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_11 M_11_gt 2500 92502 92418664219155518323748371586066760609461015343668075925061589201602052952418683732848267646456971734 (by omega)
    (by rw [show 92502 - 1 = 92501 by rfl]; exact fac_11_37.symm)
  rw [show 92502 - 1 + 2500 = 95001 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_11_39 : (97501).factorial % M_11 = 62109530229861611418458813639809755567597742072423922085173501988778415837873746212591401481820765972 := by
  have h := congrArg Prod.snd pass_11_c38
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_11 M_11_gt 2500 95002 47588167354902172157715271638636159412005897008388057177084044426395041975440835393440778772929178641 (by omega)
    (by rw [show 95002 - 1 = 95001 by rfl]; exact fac_11_38.symm)
  rw [show 95002 - 1 + 2500 = 97501 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_11_40 : (100001).factorial % M_11 = 65918101002735234358086855145631658674724838501311088592710517078410988355540420363190143823927329760 := by
  have h := congrArg Prod.snd pass_11_c39
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_11 M_11_gt 2500 97502 62109530229861611418458813639809755567597742072423922085173501988778415837873746212591401481820765972 (by omega)
    (by rw [show 97502 - 1 = 97501 by rfl]; exact fac_11_39.symm)
  rw [show 97502 - 1 + 2500 = 100001 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_11_41 : (102501).factorial % M_11 = 47521756532025316811584645979178676181136543374988288265193260938743252341702794732300699672333751570 := by
  have h := congrArg Prod.snd pass_11_c40
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_11 M_11_gt 2500 100002 65918101002735234358086855145631658674724838501311088592710517078410988355540420363190143823927329760 (by omega)
    (by rw [show 100002 - 1 = 100001 by rfl]; exact fac_11_40.symm)
  rw [show 100002 - 1 + 2500 = 102501 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_11_42 : (105001).factorial % M_11 = 82098590443440224315479698656125482520681237345989190088702686566850980557205548797722862251500831349 := by
  have h := congrArg Prod.snd pass_11_c41
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_11 M_11_gt 2500 102502 47521756532025316811584645979178676181136543374988288265193260938743252341702794732300699672333751570 (by omega)
    (by rw [show 102502 - 1 = 102501 by rfl]; exact fac_11_41.symm)
  rw [show 102502 - 1 + 2500 = 105001 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_11_43 : (107501).factorial % M_11 = 21290980902937882027678053548321407183799492894533491195953738594320478946047610284672738439319742480 := by
  have h := congrArg Prod.snd pass_11_c42
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_11 M_11_gt 2500 105002 82098590443440224315479698656125482520681237345989190088702686566850980557205548797722862251500831349 (by omega)
    (by rw [show 105002 - 1 = 105001 by rfl]; exact fac_11_42.symm)
  rw [show 105002 - 1 + 2500 = 107501 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_11_44 : (110001).factorial % M_11 = 37065311932296742450101854173749583512201335181351547655107105292361586220973922618525216331475918250 := by
  have h := congrArg Prod.snd pass_11_c43
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_11 M_11_gt 2500 107502 21290980902937882027678053548321407183799492894533491195953738594320478946047610284672738439319742480 (by omega)
    (by rw [show 107502 - 1 = 107501 by rfl]; exact fac_11_43.symm)
  rw [show 107502 - 1 + 2500 = 110001 by rfl] at hf
  exact hf.symm.trans h

private lemma solve_k11 {A B : ℕ} (hA2 : 2 ≤ A) (hA_le : A ≤ 112000) (hAB : A ≤ B)
    (hEq : A.factorial = ∏ i ∈ Finset.range 11, (B + 1 + i)) : False := by
  have hmem : A ∈ ([11, 12] : List ℕ) := by
    by_cases h0 : A < 2502
    · have hc := congrArg Prod.fst pass_11_c0
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_11 M_11_gt ps_11 11 ps_11_cov 2500 2 1 [] A B (by omega) (by rw [show 2 - 1 = 1 by rfl]; exact fac_11_0.symm) (by omega) h0 hEq
      simpa [hc] using hm
    by_cases h1 : A < 5002
    · have hc := congrArg Prod.fst pass_11_c1
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_11 M_11_gt ps_11 11 ps_11_cov 2500 2502 20316149914714761426960491306418790496184969032644251157597054994382430083164398328986339553227174802 [] A B (by omega) (by rw [show 2502 - 1 = 2501 by rfl]; exact fac_11_1.symm) (by omega) h1 hEq
      simp [hc] at hm
    by_cases h2 : A < 7502
    · have hc := congrArg Prod.fst pass_11_c2
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_11 M_11_gt ps_11 11 ps_11_cov 2500 5002 34342204713951846824801952162020689344898473575906756139416402823265160844006015480382720966099900518 [] A B (by omega) (by rw [show 5002 - 1 = 5001 by rfl]; exact fac_11_2.symm) (by omega) h2 hEq
      simp [hc] at hm
    by_cases h3 : A < 10002
    · have hc := congrArg Prod.fst pass_11_c3
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_11 M_11_gt ps_11 11 ps_11_cov 2500 7502 82971159589347880211413627627421481205156255069186281827013764937289494300197789789141760382481765624 [] A B (by omega) (by rw [show 7502 - 1 = 7501 by rfl]; exact fac_11_3.symm) (by omega) h3 hEq
      simp [hc] at hm
    by_cases h4 : A < 12502
    · have hc := congrArg Prod.fst pass_11_c4
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_11 M_11_gt ps_11 11 ps_11_cov 2500 10002 58611531578060463255051226412072123909661451402844952376573484994121846658793309915389955099827441142 [] A B (by omega) (by rw [show 10002 - 1 = 10001 by rfl]; exact fac_11_4.symm) (by omega) h4 hEq
      simp [hc] at hm
    by_cases h5 : A < 15002
    · have hc := congrArg Prod.fst pass_11_c5
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_11 M_11_gt ps_11 11 ps_11_cov 2500 12502 99503849208586674166633190522147676619296876604319039390848000985386995120878440994142517423681161369 [] A B (by omega) (by rw [show 12502 - 1 = 12501 by rfl]; exact fac_11_5.symm) (by omega) h5 hEq
      simp [hc] at hm
    by_cases h6 : A < 17502
    · have hc := congrArg Prod.fst pass_11_c6
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_11 M_11_gt ps_11 11 ps_11_cov 2500 15002 40905510858916889963399406979919439426924910823465655107884121737649090323777020247887237515582932408 [] A B (by omega) (by rw [show 15002 - 1 = 15001 by rfl]; exact fac_11_6.symm) (by omega) h6 hEq
      simp [hc] at hm
    by_cases h7 : A < 20002
    · have hc := congrArg Prod.fst pass_11_c7
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_11 M_11_gt ps_11 11 ps_11_cov 2500 17502 63127459171811275462936245205976745665833562955802306906300072964214122247630268311620999851560321571 [] A B (by omega) (by rw [show 17502 - 1 = 17501 by rfl]; exact fac_11_7.symm) (by omega) h7 hEq
      simp [hc] at hm
    by_cases h8 : A < 22502
    · have hc := congrArg Prod.fst pass_11_c8
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_11 M_11_gt ps_11 11 ps_11_cov 2500 20002 96479059170388948212969504735812588699571287729165279236646393191055935957500788389184420403222604127 [] A B (by omega) (by rw [show 20002 - 1 = 20001 by rfl]; exact fac_11_8.symm) (by omega) h8 hEq
      simp [hc] at hm
    by_cases h9 : A < 25002
    · have hc := congrArg Prod.fst pass_11_c9
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_11 M_11_gt ps_11 11 ps_11_cov 2500 22502 11319414020213877181328994671825141270946250206492468854355024426745503862199896127245523178541155398 [] A B (by omega) (by rw [show 22502 - 1 = 22501 by rfl]; exact fac_11_9.symm) (by omega) h9 hEq
      simp [hc] at hm
    by_cases h10 : A < 27502
    · have hc := congrArg Prod.fst pass_11_c10
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_11 M_11_gt ps_11 11 ps_11_cov 2500 25002 96054536652366102914750626727827145962477907583658119049361744328710823551440535274195622915165168559 [] A B (by omega) (by rw [show 25002 - 1 = 25001 by rfl]; exact fac_11_10.symm) (by omega) h10 hEq
      simp [hc] at hm
    by_cases h11 : A < 30002
    · have hc := congrArg Prod.fst pass_11_c11
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_11 M_11_gt ps_11 11 ps_11_cov 2500 27502 35544108772505187601866280745578857920581814688684787561264275284081432730965046952423058976693429067 [] A B (by omega) (by rw [show 27502 - 1 = 27501 by rfl]; exact fac_11_11.symm) (by omega) h11 hEq
      simp [hc] at hm
    by_cases h12 : A < 32502
    · have hc := congrArg Prod.fst pass_11_c12
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_11 M_11_gt ps_11 11 ps_11_cov 2500 30002 27071167965273235698091341506552685778432220020785070557686849381145819621821563791887034476095639869 [] A B (by omega) (by rw [show 30002 - 1 = 30001 by rfl]; exact fac_11_12.symm) (by omega) h12 hEq
      simp [hc] at hm
    by_cases h13 : A < 35002
    · have hc := congrArg Prod.fst pass_11_c13
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_11 M_11_gt ps_11 11 ps_11_cov 2500 32502 24257187801332711219913124546933826337054024896503433804825626305047942878750797566971835438951299857 [] A B (by omega) (by rw [show 32502 - 1 = 32501 by rfl]; exact fac_11_13.symm) (by omega) h13 hEq
      simp [hc] at hm
    by_cases h14 : A < 37502
    · have hc := congrArg Prod.fst pass_11_c14
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_11 M_11_gt ps_11 11 ps_11_cov 2500 35002 56130425709236248269676768091581481695942188381618677713317073324154256173372561357573269031192421322 [] A B (by omega) (by rw [show 35002 - 1 = 35001 by rfl]; exact fac_11_14.symm) (by omega) h14 hEq
      simp [hc] at hm
    by_cases h15 : A < 40002
    · have hc := congrArg Prod.fst pass_11_c15
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_11 M_11_gt ps_11 11 ps_11_cov 2500 37502 22889484762573875019346349377705389149400275470860509082859155582263729014336237811842794371655009937 [] A B (by omega) (by rw [show 37502 - 1 = 37501 by rfl]; exact fac_11_15.symm) (by omega) h15 hEq
      simp [hc] at hm
    by_cases h16 : A < 42502
    · have hc := congrArg Prod.fst pass_11_c16
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_11 M_11_gt ps_11 11 ps_11_cov 2500 40002 30513191866347078578108949844964680881138310739720250988815950121819584156660575672977604855131815483 [] A B (by omega) (by rw [show 40002 - 1 = 40001 by rfl]; exact fac_11_16.symm) (by omega) h16 hEq
      simp [hc] at hm
    by_cases h17 : A < 45002
    · have hc := congrArg Prod.fst pass_11_c17
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_11 M_11_gt ps_11 11 ps_11_cov 2500 42502 77043042331332905576528556335733082334359581652186704568409253487820384639340534184621306853865126470 [] A B (by omega) (by rw [show 42502 - 1 = 42501 by rfl]; exact fac_11_17.symm) (by omega) h17 hEq
      simp [hc] at hm
    by_cases h18 : A < 47502
    · have hc := congrArg Prod.fst pass_11_c18
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_11 M_11_gt ps_11 11 ps_11_cov 2500 45002 24417507882974591252101837496504045346617604651737992882102215737288458387505122936027714668245335946 [] A B (by omega) (by rw [show 45002 - 1 = 45001 by rfl]; exact fac_11_18.symm) (by omega) h18 hEq
      simp [hc] at hm
    by_cases h19 : A < 50002
    · have hc := congrArg Prod.fst pass_11_c19
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_11 M_11_gt ps_11 11 ps_11_cov 2500 47502 86484435970227278559296007157389888394799318035182602124326597315074367237103275006719605612688620392 [] A B (by omega) (by rw [show 47502 - 1 = 47501 by rfl]; exact fac_11_19.symm) (by omega) h19 hEq
      simp [hc] at hm
    by_cases h20 : A < 52502
    · have hc := congrArg Prod.fst pass_11_c20
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_11 M_11_gt ps_11 11 ps_11_cov 2500 50002 2338583584670137957420463523842169857245482144755884306149379971016255317775985831229990959423730884 [] A B (by omega) (by rw [show 50002 - 1 = 50001 by rfl]; exact fac_11_20.symm) (by omega) h20 hEq
      simp [hc] at hm
    by_cases h21 : A < 55002
    · have hc := congrArg Prod.fst pass_11_c21
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_11 M_11_gt ps_11 11 ps_11_cov 2500 52502 71436920781017516327295514786258677780570344019560851032182851349168601844844787755792762019951993487 [] A B (by omega) (by rw [show 52502 - 1 = 52501 by rfl]; exact fac_11_21.symm) (by omega) h21 hEq
      simp [hc] at hm
    by_cases h22 : A < 57502
    · have hc := congrArg Prod.fst pass_11_c22
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_11 M_11_gt ps_11 11 ps_11_cov 2500 55002 19238199544912020908727101332167292340174977549212650437830462409928543452851860229712823999731136239 [] A B (by omega) (by rw [show 55002 - 1 = 55001 by rfl]; exact fac_11_22.symm) (by omega) h22 hEq
      simp [hc] at hm
    by_cases h23 : A < 60002
    · have hc := congrArg Prod.fst pass_11_c23
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_11 M_11_gt ps_11 11 ps_11_cov 2500 57502 37240847945731059021053379506926488605705764106435972481004095295789774460506912112439712520679542921 [] A B (by omega) (by rw [show 57502 - 1 = 57501 by rfl]; exact fac_11_23.symm) (by omega) h23 hEq
      simp [hc] at hm
    by_cases h24 : A < 62502
    · have hc := congrArg Prod.fst pass_11_c24
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_11 M_11_gt ps_11 11 ps_11_cov 2500 60002 42792666138206738875595080893363873794221889922715816721947943433574893553810215502925284126079572794 [] A B (by omega) (by rw [show 60002 - 1 = 60001 by rfl]; exact fac_11_24.symm) (by omega) h24 hEq
      simp [hc] at hm
    by_cases h25 : A < 65002
    · have hc := congrArg Prod.fst pass_11_c25
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_11 M_11_gt ps_11 11 ps_11_cov 2500 62502 94536310286452242400121914282473390498932182192850538536077210950345504920951980172536696689974151583 [] A B (by omega) (by rw [show 62502 - 1 = 62501 by rfl]; exact fac_11_25.symm) (by omega) h25 hEq
      simp [hc] at hm
    by_cases h26 : A < 67502
    · have hc := congrArg Prod.fst pass_11_c26
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_11 M_11_gt ps_11 11 ps_11_cov 2500 65002 7329459119333734339840098771125312287591301521788783856181703356967531834678226764888661187261961405 [] A B (by omega) (by rw [show 65002 - 1 = 65001 by rfl]; exact fac_11_26.symm) (by omega) h26 hEq
      simp [hc] at hm
    by_cases h27 : A < 70002
    · have hc := congrArg Prod.fst pass_11_c27
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_11 M_11_gt ps_11 11 ps_11_cov 2500 67502 32454740182386403052479005101259810373171139555140443635551264749586296116992693041233275717964413497 [] A B (by omega) (by rw [show 67502 - 1 = 67501 by rfl]; exact fac_11_27.symm) (by omega) h27 hEq
      simp [hc] at hm
    by_cases h28 : A < 72502
    · have hc := congrArg Prod.fst pass_11_c28
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_11 M_11_gt ps_11 11 ps_11_cov 2500 70002 31514231218848819915167373160028481251272006905639557976385916496719473122002507714116014832903463392 [] A B (by omega) (by rw [show 70002 - 1 = 70001 by rfl]; exact fac_11_28.symm) (by omega) h28 hEq
      simp [hc] at hm
    by_cases h29 : A < 75002
    · have hc := congrArg Prod.fst pass_11_c29
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_11 M_11_gt ps_11 11 ps_11_cov 2500 72502 50456199639172887238398623710183992363257368798255780242609563930169739492010248364176522954249489878 [] A B (by omega) (by rw [show 72502 - 1 = 72501 by rfl]; exact fac_11_29.symm) (by omega) h29 hEq
      simp [hc] at hm
    by_cases h30 : A < 77502
    · have hc := congrArg Prod.fst pass_11_c30
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_11 M_11_gt ps_11 11 ps_11_cov 2500 75002 89616059052526903524739832617858234371892113681916282955265386906602207292890923002211292350483473225 [] A B (by omega) (by rw [show 75002 - 1 = 75001 by rfl]; exact fac_11_30.symm) (by omega) h30 hEq
      simp [hc] at hm
    by_cases h31 : A < 80002
    · have hc := congrArg Prod.fst pass_11_c31
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_11 M_11_gt ps_11 11 ps_11_cov 2500 77502 97391316658159720021020803137698271384244318235042456379191023286360844304162558649179484109057087647 [] A B (by omega) (by rw [show 77502 - 1 = 77501 by rfl]; exact fac_11_31.symm) (by omega) h31 hEq
      simp [hc] at hm
    by_cases h32 : A < 82502
    · have hc := congrArg Prod.fst pass_11_c32
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_11 M_11_gt ps_11 11 ps_11_cov 2500 80002 62266183027604532758564026068937012636693161246223566950240340386177132374451458653676617212244933918 [] A B (by omega) (by rw [show 80002 - 1 = 80001 by rfl]; exact fac_11_32.symm) (by omega) h32 hEq
      simp [hc] at hm
    by_cases h33 : A < 85002
    · have hc := congrArg Prod.fst pass_11_c33
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_11 M_11_gt ps_11 11 ps_11_cov 2500 82502 89451667602186323332070493219421563693933881044174877879624627606354752556698692585447281318776878947 [] A B (by omega) (by rw [show 82502 - 1 = 82501 by rfl]; exact fac_11_33.symm) (by omega) h33 hEq
      simp [hc] at hm
    by_cases h34 : A < 87502
    · have hc := congrArg Prod.fst pass_11_c34
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_11 M_11_gt ps_11 11 ps_11_cov 2500 85002 19318107389162071716179333589466676069477141064432340599586046672056618228624844053592128112340657754 [] A B (by omega) (by rw [show 85002 - 1 = 85001 by rfl]; exact fac_11_34.symm) (by omega) h34 hEq
      simp [hc] at hm
    by_cases h35 : A < 90002
    · have hc := congrArg Prod.fst pass_11_c35
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_11 M_11_gt ps_11 11 ps_11_cov 2500 87502 20374680287072639373529277496732523760127948128179574398921959349236582158993655183261970641466056492 [] A B (by omega) (by rw [show 87502 - 1 = 87501 by rfl]; exact fac_11_35.symm) (by omega) h35 hEq
      simp [hc] at hm
    by_cases h36 : A < 92502
    · have hc := congrArg Prod.fst pass_11_c36
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_11 M_11_gt ps_11 11 ps_11_cov 2500 90002 30334063803285951792422499629751182345008206718038117991391446455251148218250032237967983391121811347 [] A B (by omega) (by rw [show 90002 - 1 = 90001 by rfl]; exact fac_11_36.symm) (by omega) h36 hEq
      simp [hc] at hm
    by_cases h37 : A < 95002
    · have hc := congrArg Prod.fst pass_11_c37
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_11 M_11_gt ps_11 11 ps_11_cov 2500 92502 92418664219155518323748371586066760609461015343668075925061589201602052952418683732848267646456971734 [] A B (by omega) (by rw [show 92502 - 1 = 92501 by rfl]; exact fac_11_37.symm) (by omega) h37 hEq
      simp [hc] at hm
    by_cases h38 : A < 97502
    · have hc := congrArg Prod.fst pass_11_c38
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_11 M_11_gt ps_11 11 ps_11_cov 2500 95002 47588167354902172157715271638636159412005897008388057177084044426395041975440835393440778772929178641 [] A B (by omega) (by rw [show 95002 - 1 = 95001 by rfl]; exact fac_11_38.symm) (by omega) h38 hEq
      simp [hc] at hm
    by_cases h39 : A < 100002
    · have hc := congrArg Prod.fst pass_11_c39
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_11 M_11_gt ps_11 11 ps_11_cov 2500 97502 62109530229861611418458813639809755567597742072423922085173501988778415837873746212591401481820765972 [] A B (by omega) (by rw [show 97502 - 1 = 97501 by rfl]; exact fac_11_39.symm) (by omega) h39 hEq
      simp [hc] at hm
    by_cases h40 : A < 102502
    · have hc := congrArg Prod.fst pass_11_c40
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_11 M_11_gt ps_11 11 ps_11_cov 2500 100002 65918101002735234358086855145631658674724838501311088592710517078410988355540420363190143823927329760 [] A B (by omega) (by rw [show 100002 - 1 = 100001 by rfl]; exact fac_11_40.symm) (by omega) h40 hEq
      simp [hc] at hm
    by_cases h41 : A < 105002
    · have hc := congrArg Prod.fst pass_11_c41
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_11 M_11_gt ps_11 11 ps_11_cov 2500 102502 47521756532025316811584645979178676181136543374988288265193260938743252341702794732300699672333751570 [] A B (by omega) (by rw [show 102502 - 1 = 102501 by rfl]; exact fac_11_41.symm) (by omega) h41 hEq
      simp [hc] at hm
    by_cases h42 : A < 107502
    · have hc := congrArg Prod.fst pass_11_c42
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_11 M_11_gt ps_11 11 ps_11_cov 2500 105002 82098590443440224315479698656125482520681237345989190088702686566850980557205548797722862251500831349 [] A B (by omega) (by rw [show 105002 - 1 = 105001 by rfl]; exact fac_11_42.symm) (by omega) h42 hEq
      simp [hc] at hm
    by_cases h43 : A < 110002
    · have hc := congrArg Prod.fst pass_11_c43
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_11 M_11_gt ps_11 11 ps_11_cov 2500 107502 21290980902937882027678053548321407183799492894533491195953738594320478946047610284672738439319742480 [] A B (by omega) (by rw [show 107502 - 1 = 107501 by rfl]; exact fac_11_43.symm) (by omega) h43 hEq
      simp [hc] at hm
    have hc := congrArg Prod.fst pass_11_c44
    rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
    have hm := filterLeafPassMulti_mem M_11 M_11_gt ps_11 11 ps_11_cov 1999 110002 37065311932296742450101854173749583512201335181351547655107105292361586220973922618525216331475918250 [] A B (by omega) (by rw [show 110002 - 1 = 110001 by rfl]; exact fac_11_44.symm) (by omega) (by omega) hEq
    simp [hc] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  have hlt : A.factorial < ∏ i ∈ Finset.range 11, (A + 1 + i) := by rcases hmem with rfl | rfl <;> decide
  have hge : ∏ i ∈ Finset.range 11, (A + 1 + i) ≤ A.factorial := by
    rw [hEq]
    exact Finset.prod_le_prod' fun i _ => by omega
  omega

private lemma cov_14_00 : allCover leaf_14_00 14 112397 5 112397 0 = true := by
  have hcov : allCoverEven leaf_14_00 14 112397 5 56192 0 = true := by
    have h0 := leaf_14_00_c0
    have h1 : allCoverEven leaf_14_00 14 112397 5 12000 0 = true := by rw [show 12000 = 6000 + 6000 by rfl, allCoverEven_add]; simp [h0, leaf_14_00_c1]
    have h2 : allCoverEven leaf_14_00 14 112397 5 18000 0 = true := by rw [show 18000 = 12000 + 6000 by rfl, allCoverEven_add]; simp [h1, leaf_14_00_c2]
    have h3 : allCoverEven leaf_14_00 14 112397 5 24000 0 = true := by rw [show 24000 = 18000 + 6000 by rfl, allCoverEven_add]; simp [h2, leaf_14_00_c3]
    have h4 : allCoverEven leaf_14_00 14 112397 5 30000 0 = true := by rw [show 30000 = 24000 + 6000 by rfl, allCoverEven_add]; simp [h3, leaf_14_00_c4]
    have h5 : allCoverEven leaf_14_00 14 112397 5 36000 0 = true := by rw [show 36000 = 30000 + 6000 by rfl, allCoverEven_add]; simp [h4, leaf_14_00_c5]
    have h6 : allCoverEven leaf_14_00 14 112397 5 42000 0 = true := by rw [show 42000 = 36000 + 6000 by rfl, allCoverEven_add]; simp [h5, leaf_14_00_c6]
    have h7 : allCoverEven leaf_14_00 14 112397 5 48000 0 = true := by rw [show 48000 = 42000 + 6000 by rfl, allCoverEven_add]; simp [h6, leaf_14_00_c7]
    have h8 : allCoverEven leaf_14_00 14 112397 5 54000 0 = true := by rw [show 54000 = 48000 + 6000 by rfl, allCoverEven_add]; simp [h7, leaf_14_00_c8]
    have h9 : allCoverEven leaf_14_00 14 112397 5 56192 0 = true := by rw [show 56192 = 54000 + 2192 by rfl, allCoverEven_add]; simp [h8, leaf_14_00_c9]
    exact h9
  exact allCover_of_even leaf_14_00 14 112397 5 (by decide) (by simp) leaf_14_00_zero hcov

private lemma cov_14_01 : allCover leaf_14_01 14 112289 5 112289 0 = true := by
  have hcov : allCoverEven leaf_14_01 14 112289 5 56138 0 = true := by
    have h0 := leaf_14_01_c0
    have h1 : allCoverEven leaf_14_01 14 112289 5 12000 0 = true := by rw [show 12000 = 6000 + 6000 by rfl, allCoverEven_add]; simp [h0, leaf_14_01_c1]
    have h2 : allCoverEven leaf_14_01 14 112289 5 18000 0 = true := by rw [show 18000 = 12000 + 6000 by rfl, allCoverEven_add]; simp [h1, leaf_14_01_c2]
    have h3 : allCoverEven leaf_14_01 14 112289 5 24000 0 = true := by rw [show 24000 = 18000 + 6000 by rfl, allCoverEven_add]; simp [h2, leaf_14_01_c3]
    have h4 : allCoverEven leaf_14_01 14 112289 5 30000 0 = true := by rw [show 30000 = 24000 + 6000 by rfl, allCoverEven_add]; simp [h3, leaf_14_01_c4]
    have h5 : allCoverEven leaf_14_01 14 112289 5 36000 0 = true := by rw [show 36000 = 30000 + 6000 by rfl, allCoverEven_add]; simp [h4, leaf_14_01_c5]
    have h6 : allCoverEven leaf_14_01 14 112289 5 42000 0 = true := by rw [show 42000 = 36000 + 6000 by rfl, allCoverEven_add]; simp [h5, leaf_14_01_c6]
    have h7 : allCoverEven leaf_14_01 14 112289 5 48000 0 = true := by rw [show 48000 = 42000 + 6000 by rfl, allCoverEven_add]; simp [h6, leaf_14_01_c7]
    have h8 : allCoverEven leaf_14_01 14 112289 5 54000 0 = true := by rw [show 54000 = 48000 + 6000 by rfl, allCoverEven_add]; simp [h7, leaf_14_01_c8]
    have h9 : allCoverEven leaf_14_01 14 112289 5 56138 0 = true := by rw [show 56138 = 54000 + 2138 by rfl, allCoverEven_add]; simp [h8, leaf_14_01_c9]
    exact h9
  exact allCover_of_even leaf_14_01 14 112289 5 (by decide) (by simp) leaf_14_01_zero hcov

private lemma cov_14_02 : allCover leaf_14_02 14 112163 5 112163 0 = true := by
  have hcov : allCoverEven leaf_14_02 14 112163 5 56075 0 = true := by
    have h0 := leaf_14_02_c0
    have h1 : allCoverEven leaf_14_02 14 112163 5 12000 0 = true := by rw [show 12000 = 6000 + 6000 by rfl, allCoverEven_add]; simp [h0, leaf_14_02_c1]
    have h2 : allCoverEven leaf_14_02 14 112163 5 18000 0 = true := by rw [show 18000 = 12000 + 6000 by rfl, allCoverEven_add]; simp [h1, leaf_14_02_c2]
    have h3 : allCoverEven leaf_14_02 14 112163 5 24000 0 = true := by rw [show 24000 = 18000 + 6000 by rfl, allCoverEven_add]; simp [h2, leaf_14_02_c3]
    have h4 : allCoverEven leaf_14_02 14 112163 5 30000 0 = true := by rw [show 30000 = 24000 + 6000 by rfl, allCoverEven_add]; simp [h3, leaf_14_02_c4]
    have h5 : allCoverEven leaf_14_02 14 112163 5 36000 0 = true := by rw [show 36000 = 30000 + 6000 by rfl, allCoverEven_add]; simp [h4, leaf_14_02_c5]
    have h6 : allCoverEven leaf_14_02 14 112163 5 42000 0 = true := by rw [show 42000 = 36000 + 6000 by rfl, allCoverEven_add]; simp [h5, leaf_14_02_c6]
    have h7 : allCoverEven leaf_14_02 14 112163 5 48000 0 = true := by rw [show 48000 = 42000 + 6000 by rfl, allCoverEven_add]; simp [h6, leaf_14_02_c7]
    have h8 : allCoverEven leaf_14_02 14 112163 5 54000 0 = true := by rw [show 54000 = 48000 + 6000 by rfl, allCoverEven_add]; simp [h7, leaf_14_02_c8]
    have h9 : allCoverEven leaf_14_02 14 112163 5 56075 0 = true := by rw [show 56075 = 54000 + 2075 by rfl, allCoverEven_add]; simp [h8, leaf_14_02_c9]
    exact h9
  exact allCover_of_even leaf_14_02 14 112163 5 (by decide) (by simp) leaf_14_02_zero hcov

private lemma cov_14_03 : allCover leaf_14_03 14 112111 5 112111 0 = true := by
  have hcov : allCoverEven leaf_14_03 14 112111 5 56049 0 = true := by
    have h0 := leaf_14_03_c0
    have h1 : allCoverEven leaf_14_03 14 112111 5 12000 0 = true := by rw [show 12000 = 6000 + 6000 by rfl, allCoverEven_add]; simp [h0, leaf_14_03_c1]
    have h2 : allCoverEven leaf_14_03 14 112111 5 18000 0 = true := by rw [show 18000 = 12000 + 6000 by rfl, allCoverEven_add]; simp [h1, leaf_14_03_c2]
    have h3 : allCoverEven leaf_14_03 14 112111 5 24000 0 = true := by rw [show 24000 = 18000 + 6000 by rfl, allCoverEven_add]; simp [h2, leaf_14_03_c3]
    have h4 : allCoverEven leaf_14_03 14 112111 5 30000 0 = true := by rw [show 30000 = 24000 + 6000 by rfl, allCoverEven_add]; simp [h3, leaf_14_03_c4]
    have h5 : allCoverEven leaf_14_03 14 112111 5 36000 0 = true := by rw [show 36000 = 30000 + 6000 by rfl, allCoverEven_add]; simp [h4, leaf_14_03_c5]
    have h6 : allCoverEven leaf_14_03 14 112111 5 42000 0 = true := by rw [show 42000 = 36000 + 6000 by rfl, allCoverEven_add]; simp [h5, leaf_14_03_c6]
    have h7 : allCoverEven leaf_14_03 14 112111 5 48000 0 = true := by rw [show 48000 = 42000 + 6000 by rfl, allCoverEven_add]; simp [h6, leaf_14_03_c7]
    have h8 : allCoverEven leaf_14_03 14 112111 5 54000 0 = true := by rw [show 54000 = 48000 + 6000 by rfl, allCoverEven_add]; simp [h7, leaf_14_03_c8]
    have h9 : allCoverEven leaf_14_03 14 112111 5 56049 0 = true := by rw [show 56049 = 54000 + 2049 by rfl, allCoverEven_add]; simp [h8, leaf_14_03_c9]
    exact h9
  exact allCover_of_even leaf_14_03 14 112111 5 (by decide) (by simp) leaf_14_03_zero hcov

private lemma cov_14_04 : allCover leaf_14_04 14 112291 5 112291 0 = true := by
  have hcov : allCoverEven leaf_14_04 14 112291 5 56139 0 = true := by
    have h0 := leaf_14_04_c0
    have h1 : allCoverEven leaf_14_04 14 112291 5 12000 0 = true := by rw [show 12000 = 6000 + 6000 by rfl, allCoverEven_add]; simp [h0, leaf_14_04_c1]
    have h2 : allCoverEven leaf_14_04 14 112291 5 18000 0 = true := by rw [show 18000 = 12000 + 6000 by rfl, allCoverEven_add]; simp [h1, leaf_14_04_c2]
    have h3 : allCoverEven leaf_14_04 14 112291 5 24000 0 = true := by rw [show 24000 = 18000 + 6000 by rfl, allCoverEven_add]; simp [h2, leaf_14_04_c3]
    have h4 : allCoverEven leaf_14_04 14 112291 5 30000 0 = true := by rw [show 30000 = 24000 + 6000 by rfl, allCoverEven_add]; simp [h3, leaf_14_04_c4]
    have h5 : allCoverEven leaf_14_04 14 112291 5 36000 0 = true := by rw [show 36000 = 30000 + 6000 by rfl, allCoverEven_add]; simp [h4, leaf_14_04_c5]
    have h6 : allCoverEven leaf_14_04 14 112291 5 42000 0 = true := by rw [show 42000 = 36000 + 6000 by rfl, allCoverEven_add]; simp [h5, leaf_14_04_c6]
    have h7 : allCoverEven leaf_14_04 14 112291 5 48000 0 = true := by rw [show 48000 = 42000 + 6000 by rfl, allCoverEven_add]; simp [h6, leaf_14_04_c7]
    have h8 : allCoverEven leaf_14_04 14 112291 5 54000 0 = true := by rw [show 54000 = 48000 + 6000 by rfl, allCoverEven_add]; simp [h7, leaf_14_04_c8]
    have h9 : allCoverEven leaf_14_04 14 112291 5 56139 0 = true := by rw [show 56139 = 54000 + 2139 by rfl, allCoverEven_add]; simp [h8, leaf_14_04_c9]
    exact h9
  exact allCover_of_even leaf_14_04 14 112291 5 (by decide) (by simp) leaf_14_04_zero hcov

private lemma cov_14_05 : allCover leaf_14_05 14 112577 5 112577 0 = true := by
  have hcov : allCoverEven leaf_14_05 14 112577 5 56282 0 = true := by
    have h0 := leaf_14_05_c0
    have h1 : allCoverEven leaf_14_05 14 112577 5 12000 0 = true := by rw [show 12000 = 6000 + 6000 by rfl, allCoverEven_add]; simp [h0, leaf_14_05_c1]
    have h2 : allCoverEven leaf_14_05 14 112577 5 18000 0 = true := by rw [show 18000 = 12000 + 6000 by rfl, allCoverEven_add]; simp [h1, leaf_14_05_c2]
    have h3 : allCoverEven leaf_14_05 14 112577 5 24000 0 = true := by rw [show 24000 = 18000 + 6000 by rfl, allCoverEven_add]; simp [h2, leaf_14_05_c3]
    have h4 : allCoverEven leaf_14_05 14 112577 5 30000 0 = true := by rw [show 30000 = 24000 + 6000 by rfl, allCoverEven_add]; simp [h3, leaf_14_05_c4]
    have h5 : allCoverEven leaf_14_05 14 112577 5 36000 0 = true := by rw [show 36000 = 30000 + 6000 by rfl, allCoverEven_add]; simp [h4, leaf_14_05_c5]
    have h6 : allCoverEven leaf_14_05 14 112577 5 42000 0 = true := by rw [show 42000 = 36000 + 6000 by rfl, allCoverEven_add]; simp [h5, leaf_14_05_c6]
    have h7 : allCoverEven leaf_14_05 14 112577 5 48000 0 = true := by rw [show 48000 = 42000 + 6000 by rfl, allCoverEven_add]; simp [h6, leaf_14_05_c7]
    have h8 : allCoverEven leaf_14_05 14 112577 5 54000 0 = true := by rw [show 54000 = 48000 + 6000 by rfl, allCoverEven_add]; simp [h7, leaf_14_05_c8]
    have h9 : allCoverEven leaf_14_05 14 112577 5 56282 0 = true := by rw [show 56282 = 54000 + 2282 by rfl, allCoverEven_add]; simp [h8, leaf_14_05_c9]
    exact h9
  exact allCover_of_even leaf_14_05 14 112577 5 (by decide) (by simp) leaf_14_05_zero hcov

private lemma cov_14_06 : allCover leaf_14_06 14 112031 5 112031 0 = true := by
  have hcov : allCoverEven leaf_14_06 14 112031 5 56009 0 = true := by
    have h0 := leaf_14_06_c0
    have h1 : allCoverEven leaf_14_06 14 112031 5 12000 0 = true := by rw [show 12000 = 6000 + 6000 by rfl, allCoverEven_add]; simp [h0, leaf_14_06_c1]
    have h2 : allCoverEven leaf_14_06 14 112031 5 18000 0 = true := by rw [show 18000 = 12000 + 6000 by rfl, allCoverEven_add]; simp [h1, leaf_14_06_c2]
    have h3 : allCoverEven leaf_14_06 14 112031 5 24000 0 = true := by rw [show 24000 = 18000 + 6000 by rfl, allCoverEven_add]; simp [h2, leaf_14_06_c3]
    have h4 : allCoverEven leaf_14_06 14 112031 5 30000 0 = true := by rw [show 30000 = 24000 + 6000 by rfl, allCoverEven_add]; simp [h3, leaf_14_06_c4]
    have h5 : allCoverEven leaf_14_06 14 112031 5 36000 0 = true := by rw [show 36000 = 30000 + 6000 by rfl, allCoverEven_add]; simp [h4, leaf_14_06_c5]
    have h6 : allCoverEven leaf_14_06 14 112031 5 42000 0 = true := by rw [show 42000 = 36000 + 6000 by rfl, allCoverEven_add]; simp [h5, leaf_14_06_c6]
    have h7 : allCoverEven leaf_14_06 14 112031 5 48000 0 = true := by rw [show 48000 = 42000 + 6000 by rfl, allCoverEven_add]; simp [h6, leaf_14_06_c7]
    have h8 : allCoverEven leaf_14_06 14 112031 5 54000 0 = true := by rw [show 54000 = 48000 + 6000 by rfl, allCoverEven_add]; simp [h7, leaf_14_06_c8]
    have h9 : allCoverEven leaf_14_06 14 112031 5 56009 0 = true := by rw [show 56009 = 54000 + 2009 by rfl, allCoverEven_add]; simp [h8, leaf_14_06_c9]
    exact h9
  exact allCover_of_even leaf_14_06 14 112031 5 (by decide) (by simp) leaf_14_06_zero hcov

private lemma cov_14_07 : allCover leaf_14_07 14 112241 5 112241 0 = true := by
  have hcov : allCoverEven leaf_14_07 14 112241 5 56114 0 = true := by
    have h0 := leaf_14_07_c0
    have h1 : allCoverEven leaf_14_07 14 112241 5 12000 0 = true := by rw [show 12000 = 6000 + 6000 by rfl, allCoverEven_add]; simp [h0, leaf_14_07_c1]
    have h2 : allCoverEven leaf_14_07 14 112241 5 18000 0 = true := by rw [show 18000 = 12000 + 6000 by rfl, allCoverEven_add]; simp [h1, leaf_14_07_c2]
    have h3 : allCoverEven leaf_14_07 14 112241 5 24000 0 = true := by rw [show 24000 = 18000 + 6000 by rfl, allCoverEven_add]; simp [h2, leaf_14_07_c3]
    have h4 : allCoverEven leaf_14_07 14 112241 5 30000 0 = true := by rw [show 30000 = 24000 + 6000 by rfl, allCoverEven_add]; simp [h3, leaf_14_07_c4]
    have h5 : allCoverEven leaf_14_07 14 112241 5 36000 0 = true := by rw [show 36000 = 30000 + 6000 by rfl, allCoverEven_add]; simp [h4, leaf_14_07_c5]
    have h6 : allCoverEven leaf_14_07 14 112241 5 42000 0 = true := by rw [show 42000 = 36000 + 6000 by rfl, allCoverEven_add]; simp [h5, leaf_14_07_c6]
    have h7 : allCoverEven leaf_14_07 14 112241 5 48000 0 = true := by rw [show 48000 = 42000 + 6000 by rfl, allCoverEven_add]; simp [h6, leaf_14_07_c7]
    have h8 : allCoverEven leaf_14_07 14 112241 5 54000 0 = true := by rw [show 54000 = 48000 + 6000 by rfl, allCoverEven_add]; simp [h7, leaf_14_07_c8]
    have h9 : allCoverEven leaf_14_07 14 112241 5 56114 0 = true := by rw [show 56114 = 54000 + 2114 by rfl, allCoverEven_add]; simp [h8, leaf_14_07_c9]
    exact h9
  exact allCover_of_even leaf_14_07 14 112241 5 (by decide) (by simp) leaf_14_07_zero hcov

private lemma cov_14_08 : allCover leaf_14_08 14 112019 5 112019 0 = true := by
  have hcov : allCoverEven leaf_14_08 14 112019 5 56003 0 = true := by
    have h0 := leaf_14_08_c0
    have h1 : allCoverEven leaf_14_08 14 112019 5 12000 0 = true := by rw [show 12000 = 6000 + 6000 by rfl, allCoverEven_add]; simp [h0, leaf_14_08_c1]
    have h2 : allCoverEven leaf_14_08 14 112019 5 18000 0 = true := by rw [show 18000 = 12000 + 6000 by rfl, allCoverEven_add]; simp [h1, leaf_14_08_c2]
    have h3 : allCoverEven leaf_14_08 14 112019 5 24000 0 = true := by rw [show 24000 = 18000 + 6000 by rfl, allCoverEven_add]; simp [h2, leaf_14_08_c3]
    have h4 : allCoverEven leaf_14_08 14 112019 5 30000 0 = true := by rw [show 30000 = 24000 + 6000 by rfl, allCoverEven_add]; simp [h3, leaf_14_08_c4]
    have h5 : allCoverEven leaf_14_08 14 112019 5 36000 0 = true := by rw [show 36000 = 30000 + 6000 by rfl, allCoverEven_add]; simp [h4, leaf_14_08_c5]
    have h6 : allCoverEven leaf_14_08 14 112019 5 42000 0 = true := by rw [show 42000 = 36000 + 6000 by rfl, allCoverEven_add]; simp [h5, leaf_14_08_c6]
    have h7 : allCoverEven leaf_14_08 14 112019 5 48000 0 = true := by rw [show 48000 = 42000 + 6000 by rfl, allCoverEven_add]; simp [h6, leaf_14_08_c7]
    have h8 : allCoverEven leaf_14_08 14 112019 5 54000 0 = true := by rw [show 54000 = 48000 + 6000 by rfl, allCoverEven_add]; simp [h7, leaf_14_08_c8]
    have h9 : allCoverEven leaf_14_08 14 112019 5 56003 0 = true := by rw [show 56003 = 54000 + 2003 by rfl, allCoverEven_add]; simp [h8, leaf_14_08_c9]
    exact h9
  exact allCover_of_even leaf_14_08 14 112019 5 (by decide) (by simp) leaf_14_08_zero hcov

private lemma cov_14_09 : allCover leaf_14_09 14 112303 5 112303 0 = true := by
  have hcov : allCoverEven leaf_14_09 14 112303 5 56145 0 = true := by
    have h0 := leaf_14_09_c0
    have h1 : allCoverEven leaf_14_09 14 112303 5 12000 0 = true := by rw [show 12000 = 6000 + 6000 by rfl, allCoverEven_add]; simp [h0, leaf_14_09_c1]
    have h2 : allCoverEven leaf_14_09 14 112303 5 18000 0 = true := by rw [show 18000 = 12000 + 6000 by rfl, allCoverEven_add]; simp [h1, leaf_14_09_c2]
    have h3 : allCoverEven leaf_14_09 14 112303 5 24000 0 = true := by rw [show 24000 = 18000 + 6000 by rfl, allCoverEven_add]; simp [h2, leaf_14_09_c3]
    have h4 : allCoverEven leaf_14_09 14 112303 5 30000 0 = true := by rw [show 30000 = 24000 + 6000 by rfl, allCoverEven_add]; simp [h3, leaf_14_09_c4]
    have h5 : allCoverEven leaf_14_09 14 112303 5 36000 0 = true := by rw [show 36000 = 30000 + 6000 by rfl, allCoverEven_add]; simp [h4, leaf_14_09_c5]
    have h6 : allCoverEven leaf_14_09 14 112303 5 42000 0 = true := by rw [show 42000 = 36000 + 6000 by rfl, allCoverEven_add]; simp [h5, leaf_14_09_c6]
    have h7 : allCoverEven leaf_14_09 14 112303 5 48000 0 = true := by rw [show 48000 = 42000 + 6000 by rfl, allCoverEven_add]; simp [h6, leaf_14_09_c7]
    have h8 : allCoverEven leaf_14_09 14 112303 5 54000 0 = true := by rw [show 54000 = 48000 + 6000 by rfl, allCoverEven_add]; simp [h7, leaf_14_09_c8]
    have h9 : allCoverEven leaf_14_09 14 112303 5 56145 0 = true := by rw [show 56145 = 54000 + 2145 by rfl, allCoverEven_add]; simp [h8, leaf_14_09_c9]
    exact h9
  exact allCover_of_even leaf_14_09 14 112303 5 (by decide) (by simp) leaf_14_09_zero hcov

private lemma M_14_gt : 1 < M_14 := by decide +kernel

private lemma ps_14_dvd : ∀ x ∈ ps_14, 1 < x.1 ∧ x.1 ∣ M_14 := by decide +kernel

private lemma ps_14_cov : ∀ x ∈ ps_14, 1 < x.1 ∧ x.1 ∣ M_14 ∧ allCover x.2.2 14 x.1 x.2.1 x.1 0 = true := by
  intro x hx
  have hd := ps_14_dvd x hx
  simp only [ps_14, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨hd.1, hd.2, cov_14_00⟩
  · exact ⟨hd.1, hd.2, cov_14_01⟩
  · exact ⟨hd.1, hd.2, cov_14_02⟩
  · exact ⟨hd.1, hd.2, cov_14_03⟩
  · exact ⟨hd.1, hd.2, cov_14_04⟩
  · exact ⟨hd.1, hd.2, cov_14_05⟩
  · exact ⟨hd.1, hd.2, cov_14_06⟩
  · exact ⟨hd.1, hd.2, cov_14_07⟩
  · exact ⟨hd.1, hd.2, cov_14_08⟩
  · exact ⟨hd.1, hd.2, cov_14_09⟩

private lemma fac_14_0 : (2 - 1).factorial % M_14 = 1 := by simp [Nat.mod_eq_of_lt M_14_gt]

private lemma fac_14_1 : (2501).factorial % M_14 = 106563725503593948825194067387850312573320533231900 := by
  have h := congrArg Prod.snd pass_14_c0
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_14 M_14_gt 2500 2 1 (by omega)
    (by rw [show 2 - 1 = 1 by rfl]; exact fac_14_0.symm)
  rw [show 2 - 1 + 2500 = 2501 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_14_2 : (5001).factorial % M_14 = 115374773004538161956985614319991008577970288991316 := by
  have h := congrArg Prod.snd pass_14_c1
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_14 M_14_gt 2500 2502 106563725503593948825194067387850312573320533231900 (by omega)
    (by rw [show 2502 - 1 = 2501 by rfl]; exact fac_14_1.symm)
  rw [show 2502 - 1 + 2500 = 5001 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_14_3 : (7501).factorial % M_14 = 84017971757734194013227193523694629626417453645252 := by
  have h := congrArg Prod.snd pass_14_c2
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_14 M_14_gt 2500 5002 115374773004538161956985614319991008577970288991316 (by omega)
    (by rw [show 5002 - 1 = 5001 by rfl]; exact fac_14_2.symm)
  rw [show 5002 - 1 + 2500 = 7501 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_14_4 : (10001).factorial % M_14 = 177551948565882322654090347692736965979740279893010 := by
  have h := congrArg Prod.snd pass_14_c3
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_14 M_14_gt 2500 7502 84017971757734194013227193523694629626417453645252 (by omega)
    (by rw [show 7502 - 1 = 7501 by rfl]; exact fac_14_3.symm)
  rw [show 7502 - 1 + 2500 = 10001 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_14_5 : (12501).factorial % M_14 = 301711349102449527534541027525205597515178540746889 := by
  have h := congrArg Prod.snd pass_14_c4
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_14 M_14_gt 2500 10002 177551948565882322654090347692736965979740279893010 (by omega)
    (by rw [show 10002 - 1 = 10001 by rfl]; exact fac_14_4.symm)
  rw [show 10002 - 1 + 2500 = 12501 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_14_6 : (15001).factorial % M_14 = 238607770733098230567451591419199298555846946902816 := by
  have h := congrArg Prod.snd pass_14_c5
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_14 M_14_gt 2500 12502 301711349102449527534541027525205597515178540746889 (by omega)
    (by rw [show 12502 - 1 = 12501 by rfl]; exact fac_14_5.symm)
  rw [show 12502 - 1 + 2500 = 15001 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_14_7 : (17501).factorial % M_14 = 88970843389999304034346465362777335655370247857693 := by
  have h := congrArg Prod.snd pass_14_c6
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_14 M_14_gt 2500 15002 238607770733098230567451591419199298555846946902816 (by omega)
    (by rw [show 15002 - 1 = 15001 by rfl]; exact fac_14_6.symm)
  rw [show 15002 - 1 + 2500 = 17501 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_14_8 : (20001).factorial % M_14 = 39798376808059121721720056885304483199270706815107 := by
  have h := congrArg Prod.snd pass_14_c7
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_14 M_14_gt 2500 17502 88970843389999304034346465362777335655370247857693 (by omega)
    (by rw [show 17502 - 1 = 17501 by rfl]; exact fac_14_7.symm)
  rw [show 17502 - 1 + 2500 = 20001 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_14_9 : (22501).factorial % M_14 = 97681907430189932297735910800586553746450916919060 := by
  have h := congrArg Prod.snd pass_14_c8
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_14 M_14_gt 2500 20002 39798376808059121721720056885304483199270706815107 (by omega)
    (by rw [show 20002 - 1 = 20001 by rfl]; exact fac_14_8.symm)
  rw [show 20002 - 1 + 2500 = 22501 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_14_10 : (25001).factorial % M_14 = 118159925452054694703701978002841522332567032684288 := by
  have h := congrArg Prod.snd pass_14_c9
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_14 M_14_gt 2500 22502 97681907430189932297735910800586553746450916919060 (by omega)
    (by rw [show 22502 - 1 = 22501 by rfl]; exact fac_14_9.symm)
  rw [show 22502 - 1 + 2500 = 25001 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_14_11 : (27501).factorial % M_14 = 111266988178616677075540197005799334002921254621153 := by
  have h := congrArg Prod.snd pass_14_c10
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_14 M_14_gt 2500 25002 118159925452054694703701978002841522332567032684288 (by omega)
    (by rw [show 25002 - 1 = 25001 by rfl]; exact fac_14_10.symm)
  rw [show 25002 - 1 + 2500 = 27501 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_14_12 : (30001).factorial % M_14 = 196803070862886354654567271746247938313662398724242 := by
  have h := congrArg Prod.snd pass_14_c11
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_14 M_14_gt 2500 27502 111266988178616677075540197005799334002921254621153 (by omega)
    (by rw [show 27502 - 1 = 27501 by rfl]; exact fac_14_11.symm)
  rw [show 27502 - 1 + 2500 = 30001 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_14_13 : (32501).factorial % M_14 = 291438032468946382606954595909451679505941827602136 := by
  have h := congrArg Prod.snd pass_14_c12
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_14 M_14_gt 2500 30002 196803070862886354654567271746247938313662398724242 (by omega)
    (by rw [show 30002 - 1 = 30001 by rfl]; exact fac_14_12.symm)
  rw [show 30002 - 1 + 2500 = 32501 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_14_14 : (35001).factorial % M_14 = 253506153236458242476983927293935445558613550145162 := by
  have h := congrArg Prod.snd pass_14_c13
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_14 M_14_gt 2500 32502 291438032468946382606954595909451679505941827602136 (by omega)
    (by rw [show 32502 - 1 = 32501 by rfl]; exact fac_14_13.symm)
  rw [show 32502 - 1 + 2500 = 35001 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_14_15 : (37501).factorial % M_14 = 29478614978430423107518627634267811190726806671005 := by
  have h := congrArg Prod.snd pass_14_c14
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_14 M_14_gt 2500 35002 253506153236458242476983927293935445558613550145162 (by omega)
    (by rw [show 35002 - 1 = 35001 by rfl]; exact fac_14_14.symm)
  rw [show 35002 - 1 + 2500 = 37501 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_14_16 : (40001).factorial % M_14 = 199065215621292634016767518679436836969367972394999 := by
  have h := congrArg Prod.snd pass_14_c15
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_14 M_14_gt 2500 37502 29478614978430423107518627634267811190726806671005 (by omega)
    (by rw [show 37502 - 1 = 37501 by rfl]; exact fac_14_15.symm)
  rw [show 37502 - 1 + 2500 = 40001 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_14_17 : (42501).factorial % M_14 = 315797366759639205162260603274667377094875725726595 := by
  have h := congrArg Prod.snd pass_14_c16
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_14 M_14_gt 2500 40002 199065215621292634016767518679436836969367972394999 (by omega)
    (by rw [show 40002 - 1 = 40001 by rfl]; exact fac_14_16.symm)
  rw [show 40002 - 1 + 2500 = 42501 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_14_18 : (45001).factorial % M_14 = 21083620481031581636401872102166426233440782893759 := by
  have h := congrArg Prod.snd pass_14_c17
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_14 M_14_gt 2500 42502 315797366759639205162260603274667377094875725726595 (by omega)
    (by rw [show 42502 - 1 = 42501 by rfl]; exact fac_14_17.symm)
  rw [show 42502 - 1 + 2500 = 45001 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_14_19 : (47501).factorial % M_14 = 175622762266822669934603858020987498405063366943559 := by
  have h := congrArg Prod.snd pass_14_c18
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_14 M_14_gt 2500 45002 21083620481031581636401872102166426233440782893759 (by omega)
    (by rw [show 45002 - 1 = 45001 by rfl]; exact fac_14_18.symm)
  rw [show 45002 - 1 + 2500 = 47501 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_14_20 : (50001).factorial % M_14 = 152761246322263192561819339151929477848033629948158 := by
  have h := congrArg Prod.snd pass_14_c19
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_14 M_14_gt 2500 47502 175622762266822669934603858020987498405063366943559 (by omega)
    (by rw [show 47502 - 1 = 47501 by rfl]; exact fac_14_19.symm)
  rw [show 47502 - 1 + 2500 = 50001 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_14_21 : (52501).factorial % M_14 = 288154740399017175598447530255191857650490928389159 := by
  have h := congrArg Prod.snd pass_14_c20
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_14 M_14_gt 2500 50002 152761246322263192561819339151929477848033629948158 (by omega)
    (by rw [show 50002 - 1 = 50001 by rfl]; exact fac_14_20.symm)
  rw [show 50002 - 1 + 2500 = 52501 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_14_22 : (55001).factorial % M_14 = 105557216971921257953797978244078529025742910857180 := by
  have h := congrArg Prod.snd pass_14_c21
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_14 M_14_gt 2500 52502 288154740399017175598447530255191857650490928389159 (by omega)
    (by rw [show 52502 - 1 = 52501 by rfl]; exact fac_14_21.symm)
  rw [show 52502 - 1 + 2500 = 55001 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_14_23 : (57501).factorial % M_14 = 15605616037354800661469981808641082411096186336102 := by
  have h := congrArg Prod.snd pass_14_c22
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_14 M_14_gt 2500 55002 105557216971921257953797978244078529025742910857180 (by omega)
    (by rw [show 55002 - 1 = 55001 by rfl]; exact fac_14_22.symm)
  rw [show 55002 - 1 + 2500 = 57501 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_14_24 : (60001).factorial % M_14 = 158462585110583809102383434716295676694228234431640 := by
  have h := congrArg Prod.snd pass_14_c23
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_14 M_14_gt 2500 57502 15605616037354800661469981808641082411096186336102 (by omega)
    (by rw [show 57502 - 1 = 57501 by rfl]; exact fac_14_23.symm)
  rw [show 57502 - 1 + 2500 = 60001 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_14_25 : (62501).factorial % M_14 = 285319135775385728647397950201257602742367641308291 := by
  have h := congrArg Prod.snd pass_14_c24
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_14 M_14_gt 2500 60002 158462585110583809102383434716295676694228234431640 (by omega)
    (by rw [show 60002 - 1 = 60001 by rfl]; exact fac_14_24.symm)
  rw [show 60002 - 1 + 2500 = 62501 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_14_26 : (65001).factorial % M_14 = 80567397307317643781662774842788057543312599767059 := by
  have h := congrArg Prod.snd pass_14_c25
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_14 M_14_gt 2500 62502 285319135775385728647397950201257602742367641308291 (by omega)
    (by rw [show 62502 - 1 = 62501 by rfl]; exact fac_14_25.symm)
  rw [show 62502 - 1 + 2500 = 65001 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_14_27 : (67501).factorial % M_14 = 5382871077104549435682923130752194495471451944910 := by
  have h := congrArg Prod.snd pass_14_c26
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_14 M_14_gt 2500 65002 80567397307317643781662774842788057543312599767059 (by omega)
    (by rw [show 65002 - 1 = 65001 by rfl]; exact fac_14_26.symm)
  rw [show 65002 - 1 + 2500 = 67501 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_14_28 : (70001).factorial % M_14 = 153941331378351942707340312219820262260241188555720 := by
  have h := congrArg Prod.snd pass_14_c27
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_14 M_14_gt 2500 67502 5382871077104549435682923130752194495471451944910 (by omega)
    (by rw [show 67502 - 1 = 67501 by rfl]; exact fac_14_27.symm)
  rw [show 67502 - 1 + 2500 = 70001 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_14_29 : (72501).factorial % M_14 = 129990533708778367042117772038574053090846899679923 := by
  have h := congrArg Prod.snd pass_14_c28
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_14 M_14_gt 2500 70002 153941331378351942707340312219820262260241188555720 (by omega)
    (by rw [show 70002 - 1 = 70001 by rfl]; exact fac_14_28.symm)
  rw [show 70002 - 1 + 2500 = 72501 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_14_30 : (75001).factorial % M_14 = 94204922474419618119384245747662031261285982392726 := by
  have h := congrArg Prod.snd pass_14_c29
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_14 M_14_gt 2500 72502 129990533708778367042117772038574053090846899679923 (by omega)
    (by rw [show 72502 - 1 = 72501 by rfl]; exact fac_14_29.symm)
  rw [show 72502 - 1 + 2500 = 75001 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_14_31 : (77501).factorial % M_14 = 171770936322740652140521062522912857054859799899162 := by
  have h := congrArg Prod.snd pass_14_c30
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_14 M_14_gt 2500 75002 94204922474419618119384245747662031261285982392726 (by omega)
    (by rw [show 75002 - 1 = 75001 by rfl]; exact fac_14_30.symm)
  rw [show 75002 - 1 + 2500 = 77501 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_14_32 : (80001).factorial % M_14 = 205996469541082321129501257222139706449960808350061 := by
  have h := congrArg Prod.snd pass_14_c31
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_14 M_14_gt 2500 77502 171770936322740652140521062522912857054859799899162 (by omega)
    (by rw [show 77502 - 1 = 77501 by rfl]; exact fac_14_31.symm)
  rw [show 77502 - 1 + 2500 = 80001 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_14_33 : (82501).factorial % M_14 = 269848735582474825593470999614747289490213978429754 := by
  have h := congrArg Prod.snd pass_14_c32
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_14 M_14_gt 2500 80002 205996469541082321129501257222139706449960808350061 (by omega)
    (by rw [show 80002 - 1 = 80001 by rfl]; exact fac_14_32.symm)
  rw [show 80002 - 1 + 2500 = 82501 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_14_34 : (85001).factorial % M_14 = 178150135878862232049674063276112966126005049182417 := by
  have h := congrArg Prod.snd pass_14_c33
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_14 M_14_gt 2500 82502 269848735582474825593470999614747289490213978429754 (by omega)
    (by rw [show 82502 - 1 = 82501 by rfl]; exact fac_14_33.symm)
  rw [show 82502 - 1 + 2500 = 85001 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_14_35 : (87501).factorial % M_14 = 246654413360684497991124560493738168373334526465169 := by
  have h := congrArg Prod.snd pass_14_c34
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_14 M_14_gt 2500 85002 178150135878862232049674063276112966126005049182417 (by omega)
    (by rw [show 85002 - 1 = 85001 by rfl]; exact fac_14_34.symm)
  rw [show 85002 - 1 + 2500 = 87501 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_14_36 : (90001).factorial % M_14 = 144043410110162598866279886634427079262295828215627 := by
  have h := congrArg Prod.snd pass_14_c35
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_14 M_14_gt 2500 87502 246654413360684497991124560493738168373334526465169 (by omega)
    (by rw [show 87502 - 1 = 87501 by rfl]; exact fac_14_35.symm)
  rw [show 87502 - 1 + 2500 = 90001 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_14_37 : (92501).factorial % M_14 = 218659555470363913971270914967477991045835342716089 := by
  have h := congrArg Prod.snd pass_14_c36
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_14 M_14_gt 2500 90002 144043410110162598866279886634427079262295828215627 (by omega)
    (by rw [show 90002 - 1 = 90001 by rfl]; exact fac_14_36.symm)
  rw [show 90002 - 1 + 2500 = 92501 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_14_38 : (95001).factorial % M_14 = 190067794332109315723204355503142230006714193964742 := by
  have h := congrArg Prod.snd pass_14_c37
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_14 M_14_gt 2500 92502 218659555470363913971270914967477991045835342716089 (by omega)
    (by rw [show 92502 - 1 = 92501 by rfl]; exact fac_14_37.symm)
  rw [show 92502 - 1 + 2500 = 95001 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_14_39 : (97501).factorial % M_14 = 211655737601900005352307822731840925095320348402322 := by
  have h := congrArg Prod.snd pass_14_c38
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_14 M_14_gt 2500 95002 190067794332109315723204355503142230006714193964742 (by omega)
    (by rw [show 95002 - 1 = 95001 by rfl]; exact fac_14_38.symm)
  rw [show 95002 - 1 + 2500 = 97501 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_14_40 : (100001).factorial % M_14 = 22905721323149265328936638262363708220318977739613 := by
  have h := congrArg Prod.snd pass_14_c39
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_14 M_14_gt 2500 97502 211655737601900005352307822731840925095320348402322 (by omega)
    (by rw [show 97502 - 1 = 97501 by rfl]; exact fac_14_39.symm)
  rw [show 97502 - 1 + 2500 = 100001 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_14_41 : (102501).factorial % M_14 = 213933402897327444837843980073309201847274805544474 := by
  have h := congrArg Prod.snd pass_14_c40
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_14 M_14_gt 2500 100002 22905721323149265328936638262363708220318977739613 (by omega)
    (by rw [show 100002 - 1 = 100001 by rfl]; exact fac_14_40.symm)
  rw [show 100002 - 1 + 2500 = 102501 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_14_42 : (105001).factorial % M_14 = 7485803626700278291182281152289144004872034459224 := by
  have h := congrArg Prod.snd pass_14_c41
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_14 M_14_gt 2500 102502 213933402897327444837843980073309201847274805544474 (by omega)
    (by rw [show 102502 - 1 = 102501 by rfl]; exact fac_14_41.symm)
  rw [show 102502 - 1 + 2500 = 105001 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_14_43 : (107501).factorial % M_14 = 119309233072039907461901780925372551501207899135446 := by
  have h := congrArg Prod.snd pass_14_c42
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_14 M_14_gt 2500 105002 7485803626700278291182281152289144004872034459224 (by omega)
    (by rw [show 105002 - 1 = 105001 by rfl]; exact fac_14_42.symm)
  rw [show 105002 - 1 + 2500 = 107501 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_14_44 : (110001).factorial % M_14 = 311022667597618791541559144317151825213774550849735 := by
  have h := congrArg Prod.snd pass_14_c43
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_14 M_14_gt 2500 107502 119309233072039907461901780925372551501207899135446 (by omega)
    (by rw [show 107502 - 1 = 107501 by rfl]; exact fac_14_43.symm)
  rw [show 107502 - 1 + 2500 = 110001 by rfl] at hf
  exact hf.symm.trans h

private lemma solve_k14 {A B : ℕ} (hA2 : 2 ≤ A) (hA_le : A ≤ 112000) (hAB : A ≤ B)
    (hEq : A.factorial = ∏ i ∈ Finset.range 14, (B + 1 + i)) : False := by
  have hmem : A ∈ ([14, 15] : List ℕ) := by
    by_cases h0 : A < 2502
    · have hc := congrArg Prod.fst pass_14_c0
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_14 M_14_gt ps_14 14 ps_14_cov 2500 2 1 [] A B (by omega) (by rw [show 2 - 1 = 1 by rfl]; exact fac_14_0.symm) (by omega) h0 hEq
      simpa [hc] using hm
    by_cases h1 : A < 5002
    · have hc := congrArg Prod.fst pass_14_c1
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_14 M_14_gt ps_14 14 ps_14_cov 2500 2502 106563725503593948825194067387850312573320533231900 [] A B (by omega) (by rw [show 2502 - 1 = 2501 by rfl]; exact fac_14_1.symm) (by omega) h1 hEq
      simp [hc] at hm
    by_cases h2 : A < 7502
    · have hc := congrArg Prod.fst pass_14_c2
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_14 M_14_gt ps_14 14 ps_14_cov 2500 5002 115374773004538161956985614319991008577970288991316 [] A B (by omega) (by rw [show 5002 - 1 = 5001 by rfl]; exact fac_14_2.symm) (by omega) h2 hEq
      simp [hc] at hm
    by_cases h3 : A < 10002
    · have hc := congrArg Prod.fst pass_14_c3
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_14 M_14_gt ps_14 14 ps_14_cov 2500 7502 84017971757734194013227193523694629626417453645252 [] A B (by omega) (by rw [show 7502 - 1 = 7501 by rfl]; exact fac_14_3.symm) (by omega) h3 hEq
      simp [hc] at hm
    by_cases h4 : A < 12502
    · have hc := congrArg Prod.fst pass_14_c4
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_14 M_14_gt ps_14 14 ps_14_cov 2500 10002 177551948565882322654090347692736965979740279893010 [] A B (by omega) (by rw [show 10002 - 1 = 10001 by rfl]; exact fac_14_4.symm) (by omega) h4 hEq
      simp [hc] at hm
    by_cases h5 : A < 15002
    · have hc := congrArg Prod.fst pass_14_c5
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_14 M_14_gt ps_14 14 ps_14_cov 2500 12502 301711349102449527534541027525205597515178540746889 [] A B (by omega) (by rw [show 12502 - 1 = 12501 by rfl]; exact fac_14_5.symm) (by omega) h5 hEq
      simp [hc] at hm
    by_cases h6 : A < 17502
    · have hc := congrArg Prod.fst pass_14_c6
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_14 M_14_gt ps_14 14 ps_14_cov 2500 15002 238607770733098230567451591419199298555846946902816 [] A B (by omega) (by rw [show 15002 - 1 = 15001 by rfl]; exact fac_14_6.symm) (by omega) h6 hEq
      simp [hc] at hm
    by_cases h7 : A < 20002
    · have hc := congrArg Prod.fst pass_14_c7
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_14 M_14_gt ps_14 14 ps_14_cov 2500 17502 88970843389999304034346465362777335655370247857693 [] A B (by omega) (by rw [show 17502 - 1 = 17501 by rfl]; exact fac_14_7.symm) (by omega) h7 hEq
      simp [hc] at hm
    by_cases h8 : A < 22502
    · have hc := congrArg Prod.fst pass_14_c8
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_14 M_14_gt ps_14 14 ps_14_cov 2500 20002 39798376808059121721720056885304483199270706815107 [] A B (by omega) (by rw [show 20002 - 1 = 20001 by rfl]; exact fac_14_8.symm) (by omega) h8 hEq
      simp [hc] at hm
    by_cases h9 : A < 25002
    · have hc := congrArg Prod.fst pass_14_c9
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_14 M_14_gt ps_14 14 ps_14_cov 2500 22502 97681907430189932297735910800586553746450916919060 [] A B (by omega) (by rw [show 22502 - 1 = 22501 by rfl]; exact fac_14_9.symm) (by omega) h9 hEq
      simp [hc] at hm
    by_cases h10 : A < 27502
    · have hc := congrArg Prod.fst pass_14_c10
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_14 M_14_gt ps_14 14 ps_14_cov 2500 25002 118159925452054694703701978002841522332567032684288 [] A B (by omega) (by rw [show 25002 - 1 = 25001 by rfl]; exact fac_14_10.symm) (by omega) h10 hEq
      simp [hc] at hm
    by_cases h11 : A < 30002
    · have hc := congrArg Prod.fst pass_14_c11
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_14 M_14_gt ps_14 14 ps_14_cov 2500 27502 111266988178616677075540197005799334002921254621153 [] A B (by omega) (by rw [show 27502 - 1 = 27501 by rfl]; exact fac_14_11.symm) (by omega) h11 hEq
      simp [hc] at hm
    by_cases h12 : A < 32502
    · have hc := congrArg Prod.fst pass_14_c12
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_14 M_14_gt ps_14 14 ps_14_cov 2500 30002 196803070862886354654567271746247938313662398724242 [] A B (by omega) (by rw [show 30002 - 1 = 30001 by rfl]; exact fac_14_12.symm) (by omega) h12 hEq
      simp [hc] at hm
    by_cases h13 : A < 35002
    · have hc := congrArg Prod.fst pass_14_c13
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_14 M_14_gt ps_14 14 ps_14_cov 2500 32502 291438032468946382606954595909451679505941827602136 [] A B (by omega) (by rw [show 32502 - 1 = 32501 by rfl]; exact fac_14_13.symm) (by omega) h13 hEq
      simp [hc] at hm
    by_cases h14 : A < 37502
    · have hc := congrArg Prod.fst pass_14_c14
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_14 M_14_gt ps_14 14 ps_14_cov 2500 35002 253506153236458242476983927293935445558613550145162 [] A B (by omega) (by rw [show 35002 - 1 = 35001 by rfl]; exact fac_14_14.symm) (by omega) h14 hEq
      simp [hc] at hm
    by_cases h15 : A < 40002
    · have hc := congrArg Prod.fst pass_14_c15
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_14 M_14_gt ps_14 14 ps_14_cov 2500 37502 29478614978430423107518627634267811190726806671005 [] A B (by omega) (by rw [show 37502 - 1 = 37501 by rfl]; exact fac_14_15.symm) (by omega) h15 hEq
      simp [hc] at hm
    by_cases h16 : A < 42502
    · have hc := congrArg Prod.fst pass_14_c16
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_14 M_14_gt ps_14 14 ps_14_cov 2500 40002 199065215621292634016767518679436836969367972394999 [] A B (by omega) (by rw [show 40002 - 1 = 40001 by rfl]; exact fac_14_16.symm) (by omega) h16 hEq
      simp [hc] at hm
    by_cases h17 : A < 45002
    · have hc := congrArg Prod.fst pass_14_c17
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_14 M_14_gt ps_14 14 ps_14_cov 2500 42502 315797366759639205162260603274667377094875725726595 [] A B (by omega) (by rw [show 42502 - 1 = 42501 by rfl]; exact fac_14_17.symm) (by omega) h17 hEq
      simp [hc] at hm
    by_cases h18 : A < 47502
    · have hc := congrArg Prod.fst pass_14_c18
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_14 M_14_gt ps_14 14 ps_14_cov 2500 45002 21083620481031581636401872102166426233440782893759 [] A B (by omega) (by rw [show 45002 - 1 = 45001 by rfl]; exact fac_14_18.symm) (by omega) h18 hEq
      simp [hc] at hm
    by_cases h19 : A < 50002
    · have hc := congrArg Prod.fst pass_14_c19
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_14 M_14_gt ps_14 14 ps_14_cov 2500 47502 175622762266822669934603858020987498405063366943559 [] A B (by omega) (by rw [show 47502 - 1 = 47501 by rfl]; exact fac_14_19.symm) (by omega) h19 hEq
      simp [hc] at hm
    by_cases h20 : A < 52502
    · have hc := congrArg Prod.fst pass_14_c20
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_14 M_14_gt ps_14 14 ps_14_cov 2500 50002 152761246322263192561819339151929477848033629948158 [] A B (by omega) (by rw [show 50002 - 1 = 50001 by rfl]; exact fac_14_20.symm) (by omega) h20 hEq
      simp [hc] at hm
    by_cases h21 : A < 55002
    · have hc := congrArg Prod.fst pass_14_c21
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_14 M_14_gt ps_14 14 ps_14_cov 2500 52502 288154740399017175598447530255191857650490928389159 [] A B (by omega) (by rw [show 52502 - 1 = 52501 by rfl]; exact fac_14_21.symm) (by omega) h21 hEq
      simp [hc] at hm
    by_cases h22 : A < 57502
    · have hc := congrArg Prod.fst pass_14_c22
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_14 M_14_gt ps_14 14 ps_14_cov 2500 55002 105557216971921257953797978244078529025742910857180 [] A B (by omega) (by rw [show 55002 - 1 = 55001 by rfl]; exact fac_14_22.symm) (by omega) h22 hEq
      simp [hc] at hm
    by_cases h23 : A < 60002
    · have hc := congrArg Prod.fst pass_14_c23
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_14 M_14_gt ps_14 14 ps_14_cov 2500 57502 15605616037354800661469981808641082411096186336102 [] A B (by omega) (by rw [show 57502 - 1 = 57501 by rfl]; exact fac_14_23.symm) (by omega) h23 hEq
      simp [hc] at hm
    by_cases h24 : A < 62502
    · have hc := congrArg Prod.fst pass_14_c24
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_14 M_14_gt ps_14 14 ps_14_cov 2500 60002 158462585110583809102383434716295676694228234431640 [] A B (by omega) (by rw [show 60002 - 1 = 60001 by rfl]; exact fac_14_24.symm) (by omega) h24 hEq
      simp [hc] at hm
    by_cases h25 : A < 65002
    · have hc := congrArg Prod.fst pass_14_c25
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_14 M_14_gt ps_14 14 ps_14_cov 2500 62502 285319135775385728647397950201257602742367641308291 [] A B (by omega) (by rw [show 62502 - 1 = 62501 by rfl]; exact fac_14_25.symm) (by omega) h25 hEq
      simp [hc] at hm
    by_cases h26 : A < 67502
    · have hc := congrArg Prod.fst pass_14_c26
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_14 M_14_gt ps_14 14 ps_14_cov 2500 65002 80567397307317643781662774842788057543312599767059 [] A B (by omega) (by rw [show 65002 - 1 = 65001 by rfl]; exact fac_14_26.symm) (by omega) h26 hEq
      simp [hc] at hm
    by_cases h27 : A < 70002
    · have hc := congrArg Prod.fst pass_14_c27
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_14 M_14_gt ps_14 14 ps_14_cov 2500 67502 5382871077104549435682923130752194495471451944910 [] A B (by omega) (by rw [show 67502 - 1 = 67501 by rfl]; exact fac_14_27.symm) (by omega) h27 hEq
      simp [hc] at hm
    by_cases h28 : A < 72502
    · have hc := congrArg Prod.fst pass_14_c28
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_14 M_14_gt ps_14 14 ps_14_cov 2500 70002 153941331378351942707340312219820262260241188555720 [] A B (by omega) (by rw [show 70002 - 1 = 70001 by rfl]; exact fac_14_28.symm) (by omega) h28 hEq
      simp [hc] at hm
    by_cases h29 : A < 75002
    · have hc := congrArg Prod.fst pass_14_c29
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_14 M_14_gt ps_14 14 ps_14_cov 2500 72502 129990533708778367042117772038574053090846899679923 [] A B (by omega) (by rw [show 72502 - 1 = 72501 by rfl]; exact fac_14_29.symm) (by omega) h29 hEq
      simp [hc] at hm
    by_cases h30 : A < 77502
    · have hc := congrArg Prod.fst pass_14_c30
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_14 M_14_gt ps_14 14 ps_14_cov 2500 75002 94204922474419618119384245747662031261285982392726 [] A B (by omega) (by rw [show 75002 - 1 = 75001 by rfl]; exact fac_14_30.symm) (by omega) h30 hEq
      simp [hc] at hm
    by_cases h31 : A < 80002
    · have hc := congrArg Prod.fst pass_14_c31
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_14 M_14_gt ps_14 14 ps_14_cov 2500 77502 171770936322740652140521062522912857054859799899162 [] A B (by omega) (by rw [show 77502 - 1 = 77501 by rfl]; exact fac_14_31.symm) (by omega) h31 hEq
      simp [hc] at hm
    by_cases h32 : A < 82502
    · have hc := congrArg Prod.fst pass_14_c32
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_14 M_14_gt ps_14 14 ps_14_cov 2500 80002 205996469541082321129501257222139706449960808350061 [] A B (by omega) (by rw [show 80002 - 1 = 80001 by rfl]; exact fac_14_32.symm) (by omega) h32 hEq
      simp [hc] at hm
    by_cases h33 : A < 85002
    · have hc := congrArg Prod.fst pass_14_c33
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_14 M_14_gt ps_14 14 ps_14_cov 2500 82502 269848735582474825593470999614747289490213978429754 [] A B (by omega) (by rw [show 82502 - 1 = 82501 by rfl]; exact fac_14_33.symm) (by omega) h33 hEq
      simp [hc] at hm
    by_cases h34 : A < 87502
    · have hc := congrArg Prod.fst pass_14_c34
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_14 M_14_gt ps_14 14 ps_14_cov 2500 85002 178150135878862232049674063276112966126005049182417 [] A B (by omega) (by rw [show 85002 - 1 = 85001 by rfl]; exact fac_14_34.symm) (by omega) h34 hEq
      simp [hc] at hm
    by_cases h35 : A < 90002
    · have hc := congrArg Prod.fst pass_14_c35
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_14 M_14_gt ps_14 14 ps_14_cov 2500 87502 246654413360684497991124560493738168373334526465169 [] A B (by omega) (by rw [show 87502 - 1 = 87501 by rfl]; exact fac_14_35.symm) (by omega) h35 hEq
      simp [hc] at hm
    by_cases h36 : A < 92502
    · have hc := congrArg Prod.fst pass_14_c36
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_14 M_14_gt ps_14 14 ps_14_cov 2500 90002 144043410110162598866279886634427079262295828215627 [] A B (by omega) (by rw [show 90002 - 1 = 90001 by rfl]; exact fac_14_36.symm) (by omega) h36 hEq
      simp [hc] at hm
    by_cases h37 : A < 95002
    · have hc := congrArg Prod.fst pass_14_c37
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_14 M_14_gt ps_14 14 ps_14_cov 2500 92502 218659555470363913971270914967477991045835342716089 [] A B (by omega) (by rw [show 92502 - 1 = 92501 by rfl]; exact fac_14_37.symm) (by omega) h37 hEq
      simp [hc] at hm
    by_cases h38 : A < 97502
    · have hc := congrArg Prod.fst pass_14_c38
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_14 M_14_gt ps_14 14 ps_14_cov 2500 95002 190067794332109315723204355503142230006714193964742 [] A B (by omega) (by rw [show 95002 - 1 = 95001 by rfl]; exact fac_14_38.symm) (by omega) h38 hEq
      simp [hc] at hm
    by_cases h39 : A < 100002
    · have hc := congrArg Prod.fst pass_14_c39
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_14 M_14_gt ps_14 14 ps_14_cov 2500 97502 211655737601900005352307822731840925095320348402322 [] A B (by omega) (by rw [show 97502 - 1 = 97501 by rfl]; exact fac_14_39.symm) (by omega) h39 hEq
      simp [hc] at hm
    by_cases h40 : A < 102502
    · have hc := congrArg Prod.fst pass_14_c40
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_14 M_14_gt ps_14 14 ps_14_cov 2500 100002 22905721323149265328936638262363708220318977739613 [] A B (by omega) (by rw [show 100002 - 1 = 100001 by rfl]; exact fac_14_40.symm) (by omega) h40 hEq
      simp [hc] at hm
    by_cases h41 : A < 105002
    · have hc := congrArg Prod.fst pass_14_c41
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_14 M_14_gt ps_14 14 ps_14_cov 2500 102502 213933402897327444837843980073309201847274805544474 [] A B (by omega) (by rw [show 102502 - 1 = 102501 by rfl]; exact fac_14_41.symm) (by omega) h41 hEq
      simp [hc] at hm
    by_cases h42 : A < 107502
    · have hc := congrArg Prod.fst pass_14_c42
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_14 M_14_gt ps_14 14 ps_14_cov 2500 105002 7485803626700278291182281152289144004872034459224 [] A B (by omega) (by rw [show 105002 - 1 = 105001 by rfl]; exact fac_14_42.symm) (by omega) h42 hEq
      simp [hc] at hm
    by_cases h43 : A < 110002
    · have hc := congrArg Prod.fst pass_14_c43
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_14 M_14_gt ps_14 14 ps_14_cov 2500 107502 119309233072039907461901780925372551501207899135446 [] A B (by omega) (by rw [show 107502 - 1 = 107501 by rfl]; exact fac_14_43.symm) (by omega) h43 hEq
      simp [hc] at hm
    have hc := congrArg Prod.fst pass_14_c44
    rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
    have hm := filterLeafPassMulti_mem M_14 M_14_gt ps_14 14 ps_14_cov 1999 110002 311022667597618791541559144317151825213774550849735 [] A B (by omega) (by rw [show 110002 - 1 = 110001 by rfl]; exact fac_14_44.symm) (by omega) (by omega) hEq
    simp [hc] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  have hlt : A.factorial < ∏ i ∈ Finset.range 14, (A + 1 + i) := by rcases hmem with rfl | rfl <;> decide
  have hge : ∏ i ∈ Finset.range 14, (A + 1 + i) ≤ A.factorial := by
    rw [hEq]
    exact Finset.prod_le_prod' fun i _ => by omega
  omega

lemma suranyi_mod2_le_112000 {A B k : ℕ} (hk : k ∈ [5, 8, 11, 14])
    (hA2 : 2 ≤ A) (hA_le : A ≤ 112000) (hAB : A ≤ B)
    (hEq : A.factorial = ∏ i ∈ Finset.range k, (B + 1 + i)) : False := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact solve_k5 hA2 hA_le hAB hEq
  · exact solve_k8 hA2 hA_le hAB hEq
  · exact solve_k11 hA2 hA_le hAB hEq
  · exact solve_k14 hA2 hA_le hAB hEq

end SuranyiSieve
