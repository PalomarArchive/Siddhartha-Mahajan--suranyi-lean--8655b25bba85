module

public import SuranyiProof.SieveCore
public import SuranyiProof.SieveLeaf_7_00
public import SuranyiProof.SieveLeaf_7_01
public import SuranyiProof.SieveLeaf_7_02
public import SuranyiProof.SieveLeaf_7_03
public import SuranyiProof.SieveLeaf_7_04
public import SuranyiProof.SieveLeaf_7_05
public import SuranyiProof.SieveLeaf_7_06
public import SuranyiProof.SieveLeaf_7_07
public import SuranyiProof.SieveLeaf_7_08
public import SuranyiProof.SieveLeaf_7_09
public import SuranyiProof.SieveLeaf_7_10
public import SuranyiProof.SieveLeaf_7_11
public import SuranyiProof.SieveLeaf_7_12
public import SuranyiProof.SieveLeaf_7_13
public import SuranyiProof.SieveLeaf_7_14
public import SuranyiProof.SieveLeaf_7_15
public import SuranyiProof.SieveLeaf_7_16
public import SuranyiProof.SieveLeaf_7_17
public import SuranyiProof.SieveLeaf_7_18
public import SuranyiProof.SieveLeaf_7_19
public import SuranyiProof.SieveLeaf_7_20
public import SuranyiProof.SievePass_7
public import SuranyiProof.SieveLeaf_10_00
public import SuranyiProof.SieveLeaf_10_01
public import SuranyiProof.SieveLeaf_10_02
public import SuranyiProof.SieveLeaf_10_03
public import SuranyiProof.SieveLeaf_10_04
public import SuranyiProof.SieveLeaf_10_05
public import SuranyiProof.SieveLeaf_10_06
public import SuranyiProof.SieveLeaf_10_07
public import SuranyiProof.SieveLeaf_10_08
public import SuranyiProof.SieveLeaf_10_09
public import SuranyiProof.SieveLeaf_10_10
public import SuranyiProof.SievePass_10
public import SuranyiProof.SieveLeaf_13_00
public import SuranyiProof.SieveLeaf_13_01
public import SuranyiProof.SieveLeaf_13_02
public import SuranyiProof.SieveLeaf_13_03
public import SuranyiProof.SieveLeaf_13_04
public import SuranyiProof.SieveLeaf_13_05
public import SuranyiProof.SieveLeaf_13_06
public import SuranyiProof.SieveLeaf_13_07
public import SuranyiProof.SieveLeaf_13_08
public import SuranyiProof.SieveLeaf_13_09
public import SuranyiProof.SieveLeaf_13_10
public import SuranyiProof.SieveLeaf_13_11
public import SuranyiProof.SieveLeaf_13_12
public import SuranyiProof.SieveLeaf_13_13
public import SuranyiProof.SieveLeaf_13_14
public import SuranyiProof.SieveLeaf_13_15
public import SuranyiProof.SieveLeaf_13_16
public import SuranyiProof.SieveLeaf_13_17
public import SuranyiProof.SieveLeaf_13_18
public import SuranyiProof.SieveLeaf_13_19
public import SuranyiProof.SieveLeaf_13_20
public import SuranyiProof.SievePass_13

@[expose] public section



namespace SuranyiSieve



private lemma cov_7_00 : allCover leaf_7_00 7 165703 6 165703 0 = true := by
  have hcov : allCoverOdd leaf_7_00 7 165703 6 82849 0 = true := by
    have h0 := leaf_7_00_c0
    have h1 : allCoverOdd leaf_7_00 7 165703 6 8000 0 = true := by rw [show 8000 = 4000 + 4000 by rfl, allCoverOdd_add]; simp [h0, leaf_7_00_c1]
    have h2 : allCoverOdd leaf_7_00 7 165703 6 12000 0 = true := by rw [show 12000 = 8000 + 4000 by rfl, allCoverOdd_add]; simp [h1, leaf_7_00_c2]
    have h3 : allCoverOdd leaf_7_00 7 165703 6 16000 0 = true := by rw [show 16000 = 12000 + 4000 by rfl, allCoverOdd_add]; simp [h2, leaf_7_00_c3]
    have h4 : allCoverOdd leaf_7_00 7 165703 6 20000 0 = true := by rw [show 20000 = 16000 + 4000 by rfl, allCoverOdd_add]; simp [h3, leaf_7_00_c4]
    have h5 : allCoverOdd leaf_7_00 7 165703 6 24000 0 = true := by rw [show 24000 = 20000 + 4000 by rfl, allCoverOdd_add]; simp [h4, leaf_7_00_c5]
    have h6 : allCoverOdd leaf_7_00 7 165703 6 28000 0 = true := by rw [show 28000 = 24000 + 4000 by rfl, allCoverOdd_add]; simp [h5, leaf_7_00_c6]
    have h7 : allCoverOdd leaf_7_00 7 165703 6 32000 0 = true := by rw [show 32000 = 28000 + 4000 by rfl, allCoverOdd_add]; simp [h6, leaf_7_00_c7]
    have h8 : allCoverOdd leaf_7_00 7 165703 6 36000 0 = true := by rw [show 36000 = 32000 + 4000 by rfl, allCoverOdd_add]; simp [h7, leaf_7_00_c8]
    have h9 : allCoverOdd leaf_7_00 7 165703 6 40000 0 = true := by rw [show 40000 = 36000 + 4000 by rfl, allCoverOdd_add]; simp [h8, leaf_7_00_c9]
    have h10 : allCoverOdd leaf_7_00 7 165703 6 44000 0 = true := by rw [show 44000 = 40000 + 4000 by rfl, allCoverOdd_add]; simp [h9, leaf_7_00_c10]
    have h11 : allCoverOdd leaf_7_00 7 165703 6 48000 0 = true := by rw [show 48000 = 44000 + 4000 by rfl, allCoverOdd_add]; simp [h10, leaf_7_00_c11]
    have h12 : allCoverOdd leaf_7_00 7 165703 6 52000 0 = true := by rw [show 52000 = 48000 + 4000 by rfl, allCoverOdd_add]; simp [h11, leaf_7_00_c12]
    have h13 : allCoverOdd leaf_7_00 7 165703 6 56000 0 = true := by rw [show 56000 = 52000 + 4000 by rfl, allCoverOdd_add]; simp [h12, leaf_7_00_c13]
    have h14 : allCoverOdd leaf_7_00 7 165703 6 60000 0 = true := by rw [show 60000 = 56000 + 4000 by rfl, allCoverOdd_add]; simp [h13, leaf_7_00_c14]
    have h15 : allCoverOdd leaf_7_00 7 165703 6 64000 0 = true := by rw [show 64000 = 60000 + 4000 by rfl, allCoverOdd_add]; simp [h14, leaf_7_00_c15]
    have h16 : allCoverOdd leaf_7_00 7 165703 6 68000 0 = true := by rw [show 68000 = 64000 + 4000 by rfl, allCoverOdd_add]; simp [h15, leaf_7_00_c16]
    have h17 : allCoverOdd leaf_7_00 7 165703 6 72000 0 = true := by rw [show 72000 = 68000 + 4000 by rfl, allCoverOdd_add]; simp [h16, leaf_7_00_c17]
    have h18 : allCoverOdd leaf_7_00 7 165703 6 76000 0 = true := by rw [show 76000 = 72000 + 4000 by rfl, allCoverOdd_add]; simp [h17, leaf_7_00_c18]
    have h19 : allCoverOdd leaf_7_00 7 165703 6 80000 0 = true := by rw [show 80000 = 76000 + 4000 by rfl, allCoverOdd_add]; simp [h18, leaf_7_00_c19]
    have h20 : allCoverOdd leaf_7_00 7 165703 6 82849 0 = true := by rw [show 82849 = 80000 + 2849 by rfl, allCoverOdd_add]; simp [h19, leaf_7_00_c20]
    exact h20
  exact allCover_of_odd leaf_7_00 7 165703 6 (by decide) (by simp) leaf_7_00_zero hcov

private lemma cov_7_01 : allCover leaf_7_01 7 165047 6 165047 0 = true := by
  have hcov : allCoverOdd leaf_7_01 7 165047 6 82521 0 = true := by
    have h0 := leaf_7_01_c0
    have h1 : allCoverOdd leaf_7_01 7 165047 6 8000 0 = true := by rw [show 8000 = 4000 + 4000 by rfl, allCoverOdd_add]; simp [h0, leaf_7_01_c1]
    have h2 : allCoverOdd leaf_7_01 7 165047 6 12000 0 = true := by rw [show 12000 = 8000 + 4000 by rfl, allCoverOdd_add]; simp [h1, leaf_7_01_c2]
    have h3 : allCoverOdd leaf_7_01 7 165047 6 16000 0 = true := by rw [show 16000 = 12000 + 4000 by rfl, allCoverOdd_add]; simp [h2, leaf_7_01_c3]
    have h4 : allCoverOdd leaf_7_01 7 165047 6 20000 0 = true := by rw [show 20000 = 16000 + 4000 by rfl, allCoverOdd_add]; simp [h3, leaf_7_01_c4]
    have h5 : allCoverOdd leaf_7_01 7 165047 6 24000 0 = true := by rw [show 24000 = 20000 + 4000 by rfl, allCoverOdd_add]; simp [h4, leaf_7_01_c5]
    have h6 : allCoverOdd leaf_7_01 7 165047 6 28000 0 = true := by rw [show 28000 = 24000 + 4000 by rfl, allCoverOdd_add]; simp [h5, leaf_7_01_c6]
    have h7 : allCoverOdd leaf_7_01 7 165047 6 32000 0 = true := by rw [show 32000 = 28000 + 4000 by rfl, allCoverOdd_add]; simp [h6, leaf_7_01_c7]
    have h8 : allCoverOdd leaf_7_01 7 165047 6 36000 0 = true := by rw [show 36000 = 32000 + 4000 by rfl, allCoverOdd_add]; simp [h7, leaf_7_01_c8]
    have h9 : allCoverOdd leaf_7_01 7 165047 6 40000 0 = true := by rw [show 40000 = 36000 + 4000 by rfl, allCoverOdd_add]; simp [h8, leaf_7_01_c9]
    have h10 : allCoverOdd leaf_7_01 7 165047 6 44000 0 = true := by rw [show 44000 = 40000 + 4000 by rfl, allCoverOdd_add]; simp [h9, leaf_7_01_c10]
    have h11 : allCoverOdd leaf_7_01 7 165047 6 48000 0 = true := by rw [show 48000 = 44000 + 4000 by rfl, allCoverOdd_add]; simp [h10, leaf_7_01_c11]
    have h12 : allCoverOdd leaf_7_01 7 165047 6 52000 0 = true := by rw [show 52000 = 48000 + 4000 by rfl, allCoverOdd_add]; simp [h11, leaf_7_01_c12]
    have h13 : allCoverOdd leaf_7_01 7 165047 6 56000 0 = true := by rw [show 56000 = 52000 + 4000 by rfl, allCoverOdd_add]; simp [h12, leaf_7_01_c13]
    have h14 : allCoverOdd leaf_7_01 7 165047 6 60000 0 = true := by rw [show 60000 = 56000 + 4000 by rfl, allCoverOdd_add]; simp [h13, leaf_7_01_c14]
    have h15 : allCoverOdd leaf_7_01 7 165047 6 64000 0 = true := by rw [show 64000 = 60000 + 4000 by rfl, allCoverOdd_add]; simp [h14, leaf_7_01_c15]
    have h16 : allCoverOdd leaf_7_01 7 165047 6 68000 0 = true := by rw [show 68000 = 64000 + 4000 by rfl, allCoverOdd_add]; simp [h15, leaf_7_01_c16]
    have h17 : allCoverOdd leaf_7_01 7 165047 6 72000 0 = true := by rw [show 72000 = 68000 + 4000 by rfl, allCoverOdd_add]; simp [h16, leaf_7_01_c17]
    have h18 : allCoverOdd leaf_7_01 7 165047 6 76000 0 = true := by rw [show 76000 = 72000 + 4000 by rfl, allCoverOdd_add]; simp [h17, leaf_7_01_c18]
    have h19 : allCoverOdd leaf_7_01 7 165047 6 80000 0 = true := by rw [show 80000 = 76000 + 4000 by rfl, allCoverOdd_add]; simp [h18, leaf_7_01_c19]
    have h20 : allCoverOdd leaf_7_01 7 165047 6 82521 0 = true := by rw [show 82521 = 80000 + 2521 by rfl, allCoverOdd_add]; simp [h19, leaf_7_01_c20]
    exact h20
  exact allCover_of_odd leaf_7_01 7 165047 6 (by decide) (by simp) leaf_7_01_zero hcov

private lemma cov_7_02 : allCover leaf_7_02 7 165313 6 165313 0 = true := by
  have hcov : allCoverOdd leaf_7_02 7 165313 6 82654 0 = true := by
    have h0 := leaf_7_02_c0
    have h1 : allCoverOdd leaf_7_02 7 165313 6 8000 0 = true := by rw [show 8000 = 4000 + 4000 by rfl, allCoverOdd_add]; simp [h0, leaf_7_02_c1]
    have h2 : allCoverOdd leaf_7_02 7 165313 6 12000 0 = true := by rw [show 12000 = 8000 + 4000 by rfl, allCoverOdd_add]; simp [h1, leaf_7_02_c2]
    have h3 : allCoverOdd leaf_7_02 7 165313 6 16000 0 = true := by rw [show 16000 = 12000 + 4000 by rfl, allCoverOdd_add]; simp [h2, leaf_7_02_c3]
    have h4 : allCoverOdd leaf_7_02 7 165313 6 20000 0 = true := by rw [show 20000 = 16000 + 4000 by rfl, allCoverOdd_add]; simp [h3, leaf_7_02_c4]
    have h5 : allCoverOdd leaf_7_02 7 165313 6 24000 0 = true := by rw [show 24000 = 20000 + 4000 by rfl, allCoverOdd_add]; simp [h4, leaf_7_02_c5]
    have h6 : allCoverOdd leaf_7_02 7 165313 6 28000 0 = true := by rw [show 28000 = 24000 + 4000 by rfl, allCoverOdd_add]; simp [h5, leaf_7_02_c6]
    have h7 : allCoverOdd leaf_7_02 7 165313 6 32000 0 = true := by rw [show 32000 = 28000 + 4000 by rfl, allCoverOdd_add]; simp [h6, leaf_7_02_c7]
    have h8 : allCoverOdd leaf_7_02 7 165313 6 36000 0 = true := by rw [show 36000 = 32000 + 4000 by rfl, allCoverOdd_add]; simp [h7, leaf_7_02_c8]
    have h9 : allCoverOdd leaf_7_02 7 165313 6 40000 0 = true := by rw [show 40000 = 36000 + 4000 by rfl, allCoverOdd_add]; simp [h8, leaf_7_02_c9]
    have h10 : allCoverOdd leaf_7_02 7 165313 6 44000 0 = true := by rw [show 44000 = 40000 + 4000 by rfl, allCoverOdd_add]; simp [h9, leaf_7_02_c10]
    have h11 : allCoverOdd leaf_7_02 7 165313 6 48000 0 = true := by rw [show 48000 = 44000 + 4000 by rfl, allCoverOdd_add]; simp [h10, leaf_7_02_c11]
    have h12 : allCoverOdd leaf_7_02 7 165313 6 52000 0 = true := by rw [show 52000 = 48000 + 4000 by rfl, allCoverOdd_add]; simp [h11, leaf_7_02_c12]
    have h13 : allCoverOdd leaf_7_02 7 165313 6 56000 0 = true := by rw [show 56000 = 52000 + 4000 by rfl, allCoverOdd_add]; simp [h12, leaf_7_02_c13]
    have h14 : allCoverOdd leaf_7_02 7 165313 6 60000 0 = true := by rw [show 60000 = 56000 + 4000 by rfl, allCoverOdd_add]; simp [h13, leaf_7_02_c14]
    have h15 : allCoverOdd leaf_7_02 7 165313 6 64000 0 = true := by rw [show 64000 = 60000 + 4000 by rfl, allCoverOdd_add]; simp [h14, leaf_7_02_c15]
    have h16 : allCoverOdd leaf_7_02 7 165313 6 68000 0 = true := by rw [show 68000 = 64000 + 4000 by rfl, allCoverOdd_add]; simp [h15, leaf_7_02_c16]
    have h17 : allCoverOdd leaf_7_02 7 165313 6 72000 0 = true := by rw [show 72000 = 68000 + 4000 by rfl, allCoverOdd_add]; simp [h16, leaf_7_02_c17]
    have h18 : allCoverOdd leaf_7_02 7 165313 6 76000 0 = true := by rw [show 76000 = 72000 + 4000 by rfl, allCoverOdd_add]; simp [h17, leaf_7_02_c18]
    have h19 : allCoverOdd leaf_7_02 7 165313 6 80000 0 = true := by rw [show 80000 = 76000 + 4000 by rfl, allCoverOdd_add]; simp [h18, leaf_7_02_c19]
    have h20 : allCoverOdd leaf_7_02 7 165313 6 82654 0 = true := by rw [show 82654 = 80000 + 2654 by rfl, allCoverOdd_add]; simp [h19, leaf_7_02_c20]
    exact h20
  exact allCover_of_odd leaf_7_02 7 165313 6 (by decide) (by simp) leaf_7_02_zero hcov

private lemma cov_7_03 : allCover leaf_7_03 7 165079 6 165079 0 = true := by
  have hcov : allCoverOdd leaf_7_03 7 165079 6 82537 0 = true := by
    have h0 := leaf_7_03_c0
    have h1 : allCoverOdd leaf_7_03 7 165079 6 8000 0 = true := by rw [show 8000 = 4000 + 4000 by rfl, allCoverOdd_add]; simp [h0, leaf_7_03_c1]
    have h2 : allCoverOdd leaf_7_03 7 165079 6 12000 0 = true := by rw [show 12000 = 8000 + 4000 by rfl, allCoverOdd_add]; simp [h1, leaf_7_03_c2]
    have h3 : allCoverOdd leaf_7_03 7 165079 6 16000 0 = true := by rw [show 16000 = 12000 + 4000 by rfl, allCoverOdd_add]; simp [h2, leaf_7_03_c3]
    have h4 : allCoverOdd leaf_7_03 7 165079 6 20000 0 = true := by rw [show 20000 = 16000 + 4000 by rfl, allCoverOdd_add]; simp [h3, leaf_7_03_c4]
    have h5 : allCoverOdd leaf_7_03 7 165079 6 24000 0 = true := by rw [show 24000 = 20000 + 4000 by rfl, allCoverOdd_add]; simp [h4, leaf_7_03_c5]
    have h6 : allCoverOdd leaf_7_03 7 165079 6 28000 0 = true := by rw [show 28000 = 24000 + 4000 by rfl, allCoverOdd_add]; simp [h5, leaf_7_03_c6]
    have h7 : allCoverOdd leaf_7_03 7 165079 6 32000 0 = true := by rw [show 32000 = 28000 + 4000 by rfl, allCoverOdd_add]; simp [h6, leaf_7_03_c7]
    have h8 : allCoverOdd leaf_7_03 7 165079 6 36000 0 = true := by rw [show 36000 = 32000 + 4000 by rfl, allCoverOdd_add]; simp [h7, leaf_7_03_c8]
    have h9 : allCoverOdd leaf_7_03 7 165079 6 40000 0 = true := by rw [show 40000 = 36000 + 4000 by rfl, allCoverOdd_add]; simp [h8, leaf_7_03_c9]
    have h10 : allCoverOdd leaf_7_03 7 165079 6 44000 0 = true := by rw [show 44000 = 40000 + 4000 by rfl, allCoverOdd_add]; simp [h9, leaf_7_03_c10]
    have h11 : allCoverOdd leaf_7_03 7 165079 6 48000 0 = true := by rw [show 48000 = 44000 + 4000 by rfl, allCoverOdd_add]; simp [h10, leaf_7_03_c11]
    have h12 : allCoverOdd leaf_7_03 7 165079 6 52000 0 = true := by rw [show 52000 = 48000 + 4000 by rfl, allCoverOdd_add]; simp [h11, leaf_7_03_c12]
    have h13 : allCoverOdd leaf_7_03 7 165079 6 56000 0 = true := by rw [show 56000 = 52000 + 4000 by rfl, allCoverOdd_add]; simp [h12, leaf_7_03_c13]
    have h14 : allCoverOdd leaf_7_03 7 165079 6 60000 0 = true := by rw [show 60000 = 56000 + 4000 by rfl, allCoverOdd_add]; simp [h13, leaf_7_03_c14]
    have h15 : allCoverOdd leaf_7_03 7 165079 6 64000 0 = true := by rw [show 64000 = 60000 + 4000 by rfl, allCoverOdd_add]; simp [h14, leaf_7_03_c15]
    have h16 : allCoverOdd leaf_7_03 7 165079 6 68000 0 = true := by rw [show 68000 = 64000 + 4000 by rfl, allCoverOdd_add]; simp [h15, leaf_7_03_c16]
    have h17 : allCoverOdd leaf_7_03 7 165079 6 72000 0 = true := by rw [show 72000 = 68000 + 4000 by rfl, allCoverOdd_add]; simp [h16, leaf_7_03_c17]
    have h18 : allCoverOdd leaf_7_03 7 165079 6 76000 0 = true := by rw [show 76000 = 72000 + 4000 by rfl, allCoverOdd_add]; simp [h17, leaf_7_03_c18]
    have h19 : allCoverOdd leaf_7_03 7 165079 6 80000 0 = true := by rw [show 80000 = 76000 + 4000 by rfl, allCoverOdd_add]; simp [h18, leaf_7_03_c19]
    have h20 : allCoverOdd leaf_7_03 7 165079 6 82537 0 = true := by rw [show 82537 = 80000 + 2537 by rfl, allCoverOdd_add]; simp [h19, leaf_7_03_c20]
    exact h20
  exact allCover_of_odd leaf_7_03 7 165079 6 (by decide) (by simp) leaf_7_03_zero hcov

private lemma cov_7_04 : allCover leaf_7_04 7 165559 6 165559 0 = true := by
  have hcov : allCoverOdd leaf_7_04 7 165559 6 82777 0 = true := by
    have h0 := leaf_7_04_c0
    have h1 : allCoverOdd leaf_7_04 7 165559 6 8000 0 = true := by rw [show 8000 = 4000 + 4000 by rfl, allCoverOdd_add]; simp [h0, leaf_7_04_c1]
    have h2 : allCoverOdd leaf_7_04 7 165559 6 12000 0 = true := by rw [show 12000 = 8000 + 4000 by rfl, allCoverOdd_add]; simp [h1, leaf_7_04_c2]
    have h3 : allCoverOdd leaf_7_04 7 165559 6 16000 0 = true := by rw [show 16000 = 12000 + 4000 by rfl, allCoverOdd_add]; simp [h2, leaf_7_04_c3]
    have h4 : allCoverOdd leaf_7_04 7 165559 6 20000 0 = true := by rw [show 20000 = 16000 + 4000 by rfl, allCoverOdd_add]; simp [h3, leaf_7_04_c4]
    have h5 : allCoverOdd leaf_7_04 7 165559 6 24000 0 = true := by rw [show 24000 = 20000 + 4000 by rfl, allCoverOdd_add]; simp [h4, leaf_7_04_c5]
    have h6 : allCoverOdd leaf_7_04 7 165559 6 28000 0 = true := by rw [show 28000 = 24000 + 4000 by rfl, allCoverOdd_add]; simp [h5, leaf_7_04_c6]
    have h7 : allCoverOdd leaf_7_04 7 165559 6 32000 0 = true := by rw [show 32000 = 28000 + 4000 by rfl, allCoverOdd_add]; simp [h6, leaf_7_04_c7]
    have h8 : allCoverOdd leaf_7_04 7 165559 6 36000 0 = true := by rw [show 36000 = 32000 + 4000 by rfl, allCoverOdd_add]; simp [h7, leaf_7_04_c8]
    have h9 : allCoverOdd leaf_7_04 7 165559 6 40000 0 = true := by rw [show 40000 = 36000 + 4000 by rfl, allCoverOdd_add]; simp [h8, leaf_7_04_c9]
    have h10 : allCoverOdd leaf_7_04 7 165559 6 44000 0 = true := by rw [show 44000 = 40000 + 4000 by rfl, allCoverOdd_add]; simp [h9, leaf_7_04_c10]
    have h11 : allCoverOdd leaf_7_04 7 165559 6 48000 0 = true := by rw [show 48000 = 44000 + 4000 by rfl, allCoverOdd_add]; simp [h10, leaf_7_04_c11]
    have h12 : allCoverOdd leaf_7_04 7 165559 6 52000 0 = true := by rw [show 52000 = 48000 + 4000 by rfl, allCoverOdd_add]; simp [h11, leaf_7_04_c12]
    have h13 : allCoverOdd leaf_7_04 7 165559 6 56000 0 = true := by rw [show 56000 = 52000 + 4000 by rfl, allCoverOdd_add]; simp [h12, leaf_7_04_c13]
    have h14 : allCoverOdd leaf_7_04 7 165559 6 60000 0 = true := by rw [show 60000 = 56000 + 4000 by rfl, allCoverOdd_add]; simp [h13, leaf_7_04_c14]
    have h15 : allCoverOdd leaf_7_04 7 165559 6 64000 0 = true := by rw [show 64000 = 60000 + 4000 by rfl, allCoverOdd_add]; simp [h14, leaf_7_04_c15]
    have h16 : allCoverOdd leaf_7_04 7 165559 6 68000 0 = true := by rw [show 68000 = 64000 + 4000 by rfl, allCoverOdd_add]; simp [h15, leaf_7_04_c16]
    have h17 : allCoverOdd leaf_7_04 7 165559 6 72000 0 = true := by rw [show 72000 = 68000 + 4000 by rfl, allCoverOdd_add]; simp [h16, leaf_7_04_c17]
    have h18 : allCoverOdd leaf_7_04 7 165559 6 76000 0 = true := by rw [show 76000 = 72000 + 4000 by rfl, allCoverOdd_add]; simp [h17, leaf_7_04_c18]
    have h19 : allCoverOdd leaf_7_04 7 165559 6 80000 0 = true := by rw [show 80000 = 76000 + 4000 by rfl, allCoverOdd_add]; simp [h18, leaf_7_04_c19]
    have h20 : allCoverOdd leaf_7_04 7 165559 6 82777 0 = true := by rw [show 82777 = 80000 + 2777 by rfl, allCoverOdd_add]; simp [h19, leaf_7_04_c20]
    exact h20
  exact allCover_of_odd leaf_7_04 7 165559 6 (by decide) (by simp) leaf_7_04_zero hcov

private lemma cov_7_05 : allCover leaf_7_05 7 165083 6 165083 0 = true := by
  have hcov : allCoverOdd leaf_7_05 7 165083 6 82539 0 = true := by
    have h0 := leaf_7_05_c0
    have h1 : allCoverOdd leaf_7_05 7 165083 6 8000 0 = true := by rw [show 8000 = 4000 + 4000 by rfl, allCoverOdd_add]; simp [h0, leaf_7_05_c1]
    have h2 : allCoverOdd leaf_7_05 7 165083 6 12000 0 = true := by rw [show 12000 = 8000 + 4000 by rfl, allCoverOdd_add]; simp [h1, leaf_7_05_c2]
    have h3 : allCoverOdd leaf_7_05 7 165083 6 16000 0 = true := by rw [show 16000 = 12000 + 4000 by rfl, allCoverOdd_add]; simp [h2, leaf_7_05_c3]
    have h4 : allCoverOdd leaf_7_05 7 165083 6 20000 0 = true := by rw [show 20000 = 16000 + 4000 by rfl, allCoverOdd_add]; simp [h3, leaf_7_05_c4]
    have h5 : allCoverOdd leaf_7_05 7 165083 6 24000 0 = true := by rw [show 24000 = 20000 + 4000 by rfl, allCoverOdd_add]; simp [h4, leaf_7_05_c5]
    have h6 : allCoverOdd leaf_7_05 7 165083 6 28000 0 = true := by rw [show 28000 = 24000 + 4000 by rfl, allCoverOdd_add]; simp [h5, leaf_7_05_c6]
    have h7 : allCoverOdd leaf_7_05 7 165083 6 32000 0 = true := by rw [show 32000 = 28000 + 4000 by rfl, allCoverOdd_add]; simp [h6, leaf_7_05_c7]
    have h8 : allCoverOdd leaf_7_05 7 165083 6 36000 0 = true := by rw [show 36000 = 32000 + 4000 by rfl, allCoverOdd_add]; simp [h7, leaf_7_05_c8]
    have h9 : allCoverOdd leaf_7_05 7 165083 6 40000 0 = true := by rw [show 40000 = 36000 + 4000 by rfl, allCoverOdd_add]; simp [h8, leaf_7_05_c9]
    have h10 : allCoverOdd leaf_7_05 7 165083 6 44000 0 = true := by rw [show 44000 = 40000 + 4000 by rfl, allCoverOdd_add]; simp [h9, leaf_7_05_c10]
    have h11 : allCoverOdd leaf_7_05 7 165083 6 48000 0 = true := by rw [show 48000 = 44000 + 4000 by rfl, allCoverOdd_add]; simp [h10, leaf_7_05_c11]
    have h12 : allCoverOdd leaf_7_05 7 165083 6 52000 0 = true := by rw [show 52000 = 48000 + 4000 by rfl, allCoverOdd_add]; simp [h11, leaf_7_05_c12]
    have h13 : allCoverOdd leaf_7_05 7 165083 6 56000 0 = true := by rw [show 56000 = 52000 + 4000 by rfl, allCoverOdd_add]; simp [h12, leaf_7_05_c13]
    have h14 : allCoverOdd leaf_7_05 7 165083 6 60000 0 = true := by rw [show 60000 = 56000 + 4000 by rfl, allCoverOdd_add]; simp [h13, leaf_7_05_c14]
    have h15 : allCoverOdd leaf_7_05 7 165083 6 64000 0 = true := by rw [show 64000 = 60000 + 4000 by rfl, allCoverOdd_add]; simp [h14, leaf_7_05_c15]
    have h16 : allCoverOdd leaf_7_05 7 165083 6 68000 0 = true := by rw [show 68000 = 64000 + 4000 by rfl, allCoverOdd_add]; simp [h15, leaf_7_05_c16]
    have h17 : allCoverOdd leaf_7_05 7 165083 6 72000 0 = true := by rw [show 72000 = 68000 + 4000 by rfl, allCoverOdd_add]; simp [h16, leaf_7_05_c17]
    have h18 : allCoverOdd leaf_7_05 7 165083 6 76000 0 = true := by rw [show 76000 = 72000 + 4000 by rfl, allCoverOdd_add]; simp [h17, leaf_7_05_c18]
    have h19 : allCoverOdd leaf_7_05 7 165083 6 80000 0 = true := by rw [show 80000 = 76000 + 4000 by rfl, allCoverOdd_add]; simp [h18, leaf_7_05_c19]
    have h20 : allCoverOdd leaf_7_05 7 165083 6 82539 0 = true := by rw [show 82539 = 80000 + 2539 by rfl, allCoverOdd_add]; simp [h19, leaf_7_05_c20]
    exact h20
  exact allCover_of_odd leaf_7_05 7 165083 6 (by decide) (by simp) leaf_7_05_zero hcov

private lemma cov_7_06 : allCover leaf_7_06 7 165463 6 165463 0 = true := by
  have hcov : allCoverOdd leaf_7_06 7 165463 6 82729 0 = true := by
    have h0 := leaf_7_06_c0
    have h1 : allCoverOdd leaf_7_06 7 165463 6 8000 0 = true := by rw [show 8000 = 4000 + 4000 by rfl, allCoverOdd_add]; simp [h0, leaf_7_06_c1]
    have h2 : allCoverOdd leaf_7_06 7 165463 6 12000 0 = true := by rw [show 12000 = 8000 + 4000 by rfl, allCoverOdd_add]; simp [h1, leaf_7_06_c2]
    have h3 : allCoverOdd leaf_7_06 7 165463 6 16000 0 = true := by rw [show 16000 = 12000 + 4000 by rfl, allCoverOdd_add]; simp [h2, leaf_7_06_c3]
    have h4 : allCoverOdd leaf_7_06 7 165463 6 20000 0 = true := by rw [show 20000 = 16000 + 4000 by rfl, allCoverOdd_add]; simp [h3, leaf_7_06_c4]
    have h5 : allCoverOdd leaf_7_06 7 165463 6 24000 0 = true := by rw [show 24000 = 20000 + 4000 by rfl, allCoverOdd_add]; simp [h4, leaf_7_06_c5]
    have h6 : allCoverOdd leaf_7_06 7 165463 6 28000 0 = true := by rw [show 28000 = 24000 + 4000 by rfl, allCoverOdd_add]; simp [h5, leaf_7_06_c6]
    have h7 : allCoverOdd leaf_7_06 7 165463 6 32000 0 = true := by rw [show 32000 = 28000 + 4000 by rfl, allCoverOdd_add]; simp [h6, leaf_7_06_c7]
    have h8 : allCoverOdd leaf_7_06 7 165463 6 36000 0 = true := by rw [show 36000 = 32000 + 4000 by rfl, allCoverOdd_add]; simp [h7, leaf_7_06_c8]
    have h9 : allCoverOdd leaf_7_06 7 165463 6 40000 0 = true := by rw [show 40000 = 36000 + 4000 by rfl, allCoverOdd_add]; simp [h8, leaf_7_06_c9]
    have h10 : allCoverOdd leaf_7_06 7 165463 6 44000 0 = true := by rw [show 44000 = 40000 + 4000 by rfl, allCoverOdd_add]; simp [h9, leaf_7_06_c10]
    have h11 : allCoverOdd leaf_7_06 7 165463 6 48000 0 = true := by rw [show 48000 = 44000 + 4000 by rfl, allCoverOdd_add]; simp [h10, leaf_7_06_c11]
    have h12 : allCoverOdd leaf_7_06 7 165463 6 52000 0 = true := by rw [show 52000 = 48000 + 4000 by rfl, allCoverOdd_add]; simp [h11, leaf_7_06_c12]
    have h13 : allCoverOdd leaf_7_06 7 165463 6 56000 0 = true := by rw [show 56000 = 52000 + 4000 by rfl, allCoverOdd_add]; simp [h12, leaf_7_06_c13]
    have h14 : allCoverOdd leaf_7_06 7 165463 6 60000 0 = true := by rw [show 60000 = 56000 + 4000 by rfl, allCoverOdd_add]; simp [h13, leaf_7_06_c14]
    have h15 : allCoverOdd leaf_7_06 7 165463 6 64000 0 = true := by rw [show 64000 = 60000 + 4000 by rfl, allCoverOdd_add]; simp [h14, leaf_7_06_c15]
    have h16 : allCoverOdd leaf_7_06 7 165463 6 68000 0 = true := by rw [show 68000 = 64000 + 4000 by rfl, allCoverOdd_add]; simp [h15, leaf_7_06_c16]
    have h17 : allCoverOdd leaf_7_06 7 165463 6 72000 0 = true := by rw [show 72000 = 68000 + 4000 by rfl, allCoverOdd_add]; simp [h16, leaf_7_06_c17]
    have h18 : allCoverOdd leaf_7_06 7 165463 6 76000 0 = true := by rw [show 76000 = 72000 + 4000 by rfl, allCoverOdd_add]; simp [h17, leaf_7_06_c18]
    have h19 : allCoverOdd leaf_7_06 7 165463 6 80000 0 = true := by rw [show 80000 = 76000 + 4000 by rfl, allCoverOdd_add]; simp [h18, leaf_7_06_c19]
    have h20 : allCoverOdd leaf_7_06 7 165463 6 82729 0 = true := by rw [show 82729 = 80000 + 2729 by rfl, allCoverOdd_add]; simp [h19, leaf_7_06_c20]
    exact h20
  exact allCover_of_odd leaf_7_06 7 165463 6 (by decide) (by simp) leaf_7_06_zero hcov

private lemma cov_7_07 : allCover leaf_7_07 7 165211 6 165211 0 = true := by
  have hcov : allCoverOdd leaf_7_07 7 165211 6 82603 0 = true := by
    have h0 := leaf_7_07_c0
    have h1 : allCoverOdd leaf_7_07 7 165211 6 8000 0 = true := by rw [show 8000 = 4000 + 4000 by rfl, allCoverOdd_add]; simp [h0, leaf_7_07_c1]
    have h2 : allCoverOdd leaf_7_07 7 165211 6 12000 0 = true := by rw [show 12000 = 8000 + 4000 by rfl, allCoverOdd_add]; simp [h1, leaf_7_07_c2]
    have h3 : allCoverOdd leaf_7_07 7 165211 6 16000 0 = true := by rw [show 16000 = 12000 + 4000 by rfl, allCoverOdd_add]; simp [h2, leaf_7_07_c3]
    have h4 : allCoverOdd leaf_7_07 7 165211 6 20000 0 = true := by rw [show 20000 = 16000 + 4000 by rfl, allCoverOdd_add]; simp [h3, leaf_7_07_c4]
    have h5 : allCoverOdd leaf_7_07 7 165211 6 24000 0 = true := by rw [show 24000 = 20000 + 4000 by rfl, allCoverOdd_add]; simp [h4, leaf_7_07_c5]
    have h6 : allCoverOdd leaf_7_07 7 165211 6 28000 0 = true := by rw [show 28000 = 24000 + 4000 by rfl, allCoverOdd_add]; simp [h5, leaf_7_07_c6]
    have h7 : allCoverOdd leaf_7_07 7 165211 6 32000 0 = true := by rw [show 32000 = 28000 + 4000 by rfl, allCoverOdd_add]; simp [h6, leaf_7_07_c7]
    have h8 : allCoverOdd leaf_7_07 7 165211 6 36000 0 = true := by rw [show 36000 = 32000 + 4000 by rfl, allCoverOdd_add]; simp [h7, leaf_7_07_c8]
    have h9 : allCoverOdd leaf_7_07 7 165211 6 40000 0 = true := by rw [show 40000 = 36000 + 4000 by rfl, allCoverOdd_add]; simp [h8, leaf_7_07_c9]
    have h10 : allCoverOdd leaf_7_07 7 165211 6 44000 0 = true := by rw [show 44000 = 40000 + 4000 by rfl, allCoverOdd_add]; simp [h9, leaf_7_07_c10]
    have h11 : allCoverOdd leaf_7_07 7 165211 6 48000 0 = true := by rw [show 48000 = 44000 + 4000 by rfl, allCoverOdd_add]; simp [h10, leaf_7_07_c11]
    have h12 : allCoverOdd leaf_7_07 7 165211 6 52000 0 = true := by rw [show 52000 = 48000 + 4000 by rfl, allCoverOdd_add]; simp [h11, leaf_7_07_c12]
    have h13 : allCoverOdd leaf_7_07 7 165211 6 56000 0 = true := by rw [show 56000 = 52000 + 4000 by rfl, allCoverOdd_add]; simp [h12, leaf_7_07_c13]
    have h14 : allCoverOdd leaf_7_07 7 165211 6 60000 0 = true := by rw [show 60000 = 56000 + 4000 by rfl, allCoverOdd_add]; simp [h13, leaf_7_07_c14]
    have h15 : allCoverOdd leaf_7_07 7 165211 6 64000 0 = true := by rw [show 64000 = 60000 + 4000 by rfl, allCoverOdd_add]; simp [h14, leaf_7_07_c15]
    have h16 : allCoverOdd leaf_7_07 7 165211 6 68000 0 = true := by rw [show 68000 = 64000 + 4000 by rfl, allCoverOdd_add]; simp [h15, leaf_7_07_c16]
    have h17 : allCoverOdd leaf_7_07 7 165211 6 72000 0 = true := by rw [show 72000 = 68000 + 4000 by rfl, allCoverOdd_add]; simp [h16, leaf_7_07_c17]
    have h18 : allCoverOdd leaf_7_07 7 165211 6 76000 0 = true := by rw [show 76000 = 72000 + 4000 by rfl, allCoverOdd_add]; simp [h17, leaf_7_07_c18]
    have h19 : allCoverOdd leaf_7_07 7 165211 6 80000 0 = true := by rw [show 80000 = 76000 + 4000 by rfl, allCoverOdd_add]; simp [h18, leaf_7_07_c19]
    have h20 : allCoverOdd leaf_7_07 7 165211 6 82603 0 = true := by rw [show 82603 = 80000 + 2603 by rfl, allCoverOdd_add]; simp [h19, leaf_7_07_c20]
    exact h20
  exact allCover_of_odd leaf_7_07 7 165211 6 (by decide) (by simp) leaf_7_07_zero hcov

private lemma cov_7_08 : allCover leaf_7_08 7 165437 6 165437 0 = true := by
  have hcov : allCoverOdd leaf_7_08 7 165437 6 82716 0 = true := by
    have h0 := leaf_7_08_c0
    have h1 : allCoverOdd leaf_7_08 7 165437 6 8000 0 = true := by rw [show 8000 = 4000 + 4000 by rfl, allCoverOdd_add]; simp [h0, leaf_7_08_c1]
    have h2 : allCoverOdd leaf_7_08 7 165437 6 12000 0 = true := by rw [show 12000 = 8000 + 4000 by rfl, allCoverOdd_add]; simp [h1, leaf_7_08_c2]
    have h3 : allCoverOdd leaf_7_08 7 165437 6 16000 0 = true := by rw [show 16000 = 12000 + 4000 by rfl, allCoverOdd_add]; simp [h2, leaf_7_08_c3]
    have h4 : allCoverOdd leaf_7_08 7 165437 6 20000 0 = true := by rw [show 20000 = 16000 + 4000 by rfl, allCoverOdd_add]; simp [h3, leaf_7_08_c4]
    have h5 : allCoverOdd leaf_7_08 7 165437 6 24000 0 = true := by rw [show 24000 = 20000 + 4000 by rfl, allCoverOdd_add]; simp [h4, leaf_7_08_c5]
    have h6 : allCoverOdd leaf_7_08 7 165437 6 28000 0 = true := by rw [show 28000 = 24000 + 4000 by rfl, allCoverOdd_add]; simp [h5, leaf_7_08_c6]
    have h7 : allCoverOdd leaf_7_08 7 165437 6 32000 0 = true := by rw [show 32000 = 28000 + 4000 by rfl, allCoverOdd_add]; simp [h6, leaf_7_08_c7]
    have h8 : allCoverOdd leaf_7_08 7 165437 6 36000 0 = true := by rw [show 36000 = 32000 + 4000 by rfl, allCoverOdd_add]; simp [h7, leaf_7_08_c8]
    have h9 : allCoverOdd leaf_7_08 7 165437 6 40000 0 = true := by rw [show 40000 = 36000 + 4000 by rfl, allCoverOdd_add]; simp [h8, leaf_7_08_c9]
    have h10 : allCoverOdd leaf_7_08 7 165437 6 44000 0 = true := by rw [show 44000 = 40000 + 4000 by rfl, allCoverOdd_add]; simp [h9, leaf_7_08_c10]
    have h11 : allCoverOdd leaf_7_08 7 165437 6 48000 0 = true := by rw [show 48000 = 44000 + 4000 by rfl, allCoverOdd_add]; simp [h10, leaf_7_08_c11]
    have h12 : allCoverOdd leaf_7_08 7 165437 6 52000 0 = true := by rw [show 52000 = 48000 + 4000 by rfl, allCoverOdd_add]; simp [h11, leaf_7_08_c12]
    have h13 : allCoverOdd leaf_7_08 7 165437 6 56000 0 = true := by rw [show 56000 = 52000 + 4000 by rfl, allCoverOdd_add]; simp [h12, leaf_7_08_c13]
    have h14 : allCoverOdd leaf_7_08 7 165437 6 60000 0 = true := by rw [show 60000 = 56000 + 4000 by rfl, allCoverOdd_add]; simp [h13, leaf_7_08_c14]
    have h15 : allCoverOdd leaf_7_08 7 165437 6 64000 0 = true := by rw [show 64000 = 60000 + 4000 by rfl, allCoverOdd_add]; simp [h14, leaf_7_08_c15]
    have h16 : allCoverOdd leaf_7_08 7 165437 6 68000 0 = true := by rw [show 68000 = 64000 + 4000 by rfl, allCoverOdd_add]; simp [h15, leaf_7_08_c16]
    have h17 : allCoverOdd leaf_7_08 7 165437 6 72000 0 = true := by rw [show 72000 = 68000 + 4000 by rfl, allCoverOdd_add]; simp [h16, leaf_7_08_c17]
    have h18 : allCoverOdd leaf_7_08 7 165437 6 76000 0 = true := by rw [show 76000 = 72000 + 4000 by rfl, allCoverOdd_add]; simp [h17, leaf_7_08_c18]
    have h19 : allCoverOdd leaf_7_08 7 165437 6 80000 0 = true := by rw [show 80000 = 76000 + 4000 by rfl, allCoverOdd_add]; simp [h18, leaf_7_08_c19]
    have h20 : allCoverOdd leaf_7_08 7 165437 6 82716 0 = true := by rw [show 82716 = 80000 + 2716 by rfl, allCoverOdd_add]; simp [h19, leaf_7_08_c20]
    exact h20
  exact allCover_of_odd leaf_7_08 7 165437 6 (by decide) (by simp) leaf_7_08_zero hcov

private lemma cov_7_09 : allCover leaf_7_09 7 165397 6 165397 0 = true := by
  have hcov : allCoverOdd leaf_7_09 7 165397 6 82696 0 = true := by
    have h0 := leaf_7_09_c0
    have h1 : allCoverOdd leaf_7_09 7 165397 6 8000 0 = true := by rw [show 8000 = 4000 + 4000 by rfl, allCoverOdd_add]; simp [h0, leaf_7_09_c1]
    have h2 : allCoverOdd leaf_7_09 7 165397 6 12000 0 = true := by rw [show 12000 = 8000 + 4000 by rfl, allCoverOdd_add]; simp [h1, leaf_7_09_c2]
    have h3 : allCoverOdd leaf_7_09 7 165397 6 16000 0 = true := by rw [show 16000 = 12000 + 4000 by rfl, allCoverOdd_add]; simp [h2, leaf_7_09_c3]
    have h4 : allCoverOdd leaf_7_09 7 165397 6 20000 0 = true := by rw [show 20000 = 16000 + 4000 by rfl, allCoverOdd_add]; simp [h3, leaf_7_09_c4]
    have h5 : allCoverOdd leaf_7_09 7 165397 6 24000 0 = true := by rw [show 24000 = 20000 + 4000 by rfl, allCoverOdd_add]; simp [h4, leaf_7_09_c5]
    have h6 : allCoverOdd leaf_7_09 7 165397 6 28000 0 = true := by rw [show 28000 = 24000 + 4000 by rfl, allCoverOdd_add]; simp [h5, leaf_7_09_c6]
    have h7 : allCoverOdd leaf_7_09 7 165397 6 32000 0 = true := by rw [show 32000 = 28000 + 4000 by rfl, allCoverOdd_add]; simp [h6, leaf_7_09_c7]
    have h8 : allCoverOdd leaf_7_09 7 165397 6 36000 0 = true := by rw [show 36000 = 32000 + 4000 by rfl, allCoverOdd_add]; simp [h7, leaf_7_09_c8]
    have h9 : allCoverOdd leaf_7_09 7 165397 6 40000 0 = true := by rw [show 40000 = 36000 + 4000 by rfl, allCoverOdd_add]; simp [h8, leaf_7_09_c9]
    have h10 : allCoverOdd leaf_7_09 7 165397 6 44000 0 = true := by rw [show 44000 = 40000 + 4000 by rfl, allCoverOdd_add]; simp [h9, leaf_7_09_c10]
    have h11 : allCoverOdd leaf_7_09 7 165397 6 48000 0 = true := by rw [show 48000 = 44000 + 4000 by rfl, allCoverOdd_add]; simp [h10, leaf_7_09_c11]
    have h12 : allCoverOdd leaf_7_09 7 165397 6 52000 0 = true := by rw [show 52000 = 48000 + 4000 by rfl, allCoverOdd_add]; simp [h11, leaf_7_09_c12]
    have h13 : allCoverOdd leaf_7_09 7 165397 6 56000 0 = true := by rw [show 56000 = 52000 + 4000 by rfl, allCoverOdd_add]; simp [h12, leaf_7_09_c13]
    have h14 : allCoverOdd leaf_7_09 7 165397 6 60000 0 = true := by rw [show 60000 = 56000 + 4000 by rfl, allCoverOdd_add]; simp [h13, leaf_7_09_c14]
    have h15 : allCoverOdd leaf_7_09 7 165397 6 64000 0 = true := by rw [show 64000 = 60000 + 4000 by rfl, allCoverOdd_add]; simp [h14, leaf_7_09_c15]
    have h16 : allCoverOdd leaf_7_09 7 165397 6 68000 0 = true := by rw [show 68000 = 64000 + 4000 by rfl, allCoverOdd_add]; simp [h15, leaf_7_09_c16]
    have h17 : allCoverOdd leaf_7_09 7 165397 6 72000 0 = true := by rw [show 72000 = 68000 + 4000 by rfl, allCoverOdd_add]; simp [h16, leaf_7_09_c17]
    have h18 : allCoverOdd leaf_7_09 7 165397 6 76000 0 = true := by rw [show 76000 = 72000 + 4000 by rfl, allCoverOdd_add]; simp [h17, leaf_7_09_c18]
    have h19 : allCoverOdd leaf_7_09 7 165397 6 80000 0 = true := by rw [show 80000 = 76000 + 4000 by rfl, allCoverOdd_add]; simp [h18, leaf_7_09_c19]
    have h20 : allCoverOdd leaf_7_09 7 165397 6 82696 0 = true := by rw [show 82696 = 80000 + 2696 by rfl, allCoverOdd_add]; simp [h19, leaf_7_09_c20]
    exact h20
  exact allCover_of_odd leaf_7_09 7 165397 6 (by decide) (by simp) leaf_7_09_zero hcov

private lemma cov_7_10 : allCover leaf_7_10 7 165049 6 165049 0 = true := by
  have hcov : allCoverOdd leaf_7_10 7 165049 6 82522 0 = true := by
    have h0 := leaf_7_10_c0
    have h1 : allCoverOdd leaf_7_10 7 165049 6 8000 0 = true := by rw [show 8000 = 4000 + 4000 by rfl, allCoverOdd_add]; simp [h0, leaf_7_10_c1]
    have h2 : allCoverOdd leaf_7_10 7 165049 6 12000 0 = true := by rw [show 12000 = 8000 + 4000 by rfl, allCoverOdd_add]; simp [h1, leaf_7_10_c2]
    have h3 : allCoverOdd leaf_7_10 7 165049 6 16000 0 = true := by rw [show 16000 = 12000 + 4000 by rfl, allCoverOdd_add]; simp [h2, leaf_7_10_c3]
    have h4 : allCoverOdd leaf_7_10 7 165049 6 20000 0 = true := by rw [show 20000 = 16000 + 4000 by rfl, allCoverOdd_add]; simp [h3, leaf_7_10_c4]
    have h5 : allCoverOdd leaf_7_10 7 165049 6 24000 0 = true := by rw [show 24000 = 20000 + 4000 by rfl, allCoverOdd_add]; simp [h4, leaf_7_10_c5]
    have h6 : allCoverOdd leaf_7_10 7 165049 6 28000 0 = true := by rw [show 28000 = 24000 + 4000 by rfl, allCoverOdd_add]; simp [h5, leaf_7_10_c6]
    have h7 : allCoverOdd leaf_7_10 7 165049 6 32000 0 = true := by rw [show 32000 = 28000 + 4000 by rfl, allCoverOdd_add]; simp [h6, leaf_7_10_c7]
    have h8 : allCoverOdd leaf_7_10 7 165049 6 36000 0 = true := by rw [show 36000 = 32000 + 4000 by rfl, allCoverOdd_add]; simp [h7, leaf_7_10_c8]
    have h9 : allCoverOdd leaf_7_10 7 165049 6 40000 0 = true := by rw [show 40000 = 36000 + 4000 by rfl, allCoverOdd_add]; simp [h8, leaf_7_10_c9]
    have h10 : allCoverOdd leaf_7_10 7 165049 6 44000 0 = true := by rw [show 44000 = 40000 + 4000 by rfl, allCoverOdd_add]; simp [h9, leaf_7_10_c10]
    have h11 : allCoverOdd leaf_7_10 7 165049 6 48000 0 = true := by rw [show 48000 = 44000 + 4000 by rfl, allCoverOdd_add]; simp [h10, leaf_7_10_c11]
    have h12 : allCoverOdd leaf_7_10 7 165049 6 52000 0 = true := by rw [show 52000 = 48000 + 4000 by rfl, allCoverOdd_add]; simp [h11, leaf_7_10_c12]
    have h13 : allCoverOdd leaf_7_10 7 165049 6 56000 0 = true := by rw [show 56000 = 52000 + 4000 by rfl, allCoverOdd_add]; simp [h12, leaf_7_10_c13]
    have h14 : allCoverOdd leaf_7_10 7 165049 6 60000 0 = true := by rw [show 60000 = 56000 + 4000 by rfl, allCoverOdd_add]; simp [h13, leaf_7_10_c14]
    have h15 : allCoverOdd leaf_7_10 7 165049 6 64000 0 = true := by rw [show 64000 = 60000 + 4000 by rfl, allCoverOdd_add]; simp [h14, leaf_7_10_c15]
    have h16 : allCoverOdd leaf_7_10 7 165049 6 68000 0 = true := by rw [show 68000 = 64000 + 4000 by rfl, allCoverOdd_add]; simp [h15, leaf_7_10_c16]
    have h17 : allCoverOdd leaf_7_10 7 165049 6 72000 0 = true := by rw [show 72000 = 68000 + 4000 by rfl, allCoverOdd_add]; simp [h16, leaf_7_10_c17]
    have h18 : allCoverOdd leaf_7_10 7 165049 6 76000 0 = true := by rw [show 76000 = 72000 + 4000 by rfl, allCoverOdd_add]; simp [h17, leaf_7_10_c18]
    have h19 : allCoverOdd leaf_7_10 7 165049 6 80000 0 = true := by rw [show 80000 = 76000 + 4000 by rfl, allCoverOdd_add]; simp [h18, leaf_7_10_c19]
    have h20 : allCoverOdd leaf_7_10 7 165049 6 82522 0 = true := by rw [show 82522 = 80000 + 2522 by rfl, allCoverOdd_add]; simp [h19, leaf_7_10_c20]
    exact h20
  exact allCover_of_odd leaf_7_10 7 165049 6 (by decide) (by simp) leaf_7_10_zero hcov

private lemma cov_7_11 : allCover leaf_7_11 7 165611 6 165611 0 = true := by
  have hcov : allCoverOdd leaf_7_11 7 165611 6 82803 0 = true := by
    have h0 := leaf_7_11_c0
    have h1 : allCoverOdd leaf_7_11 7 165611 6 8000 0 = true := by rw [show 8000 = 4000 + 4000 by rfl, allCoverOdd_add]; simp [h0, leaf_7_11_c1]
    have h2 : allCoverOdd leaf_7_11 7 165611 6 12000 0 = true := by rw [show 12000 = 8000 + 4000 by rfl, allCoverOdd_add]; simp [h1, leaf_7_11_c2]
    have h3 : allCoverOdd leaf_7_11 7 165611 6 16000 0 = true := by rw [show 16000 = 12000 + 4000 by rfl, allCoverOdd_add]; simp [h2, leaf_7_11_c3]
    have h4 : allCoverOdd leaf_7_11 7 165611 6 20000 0 = true := by rw [show 20000 = 16000 + 4000 by rfl, allCoverOdd_add]; simp [h3, leaf_7_11_c4]
    have h5 : allCoverOdd leaf_7_11 7 165611 6 24000 0 = true := by rw [show 24000 = 20000 + 4000 by rfl, allCoverOdd_add]; simp [h4, leaf_7_11_c5]
    have h6 : allCoverOdd leaf_7_11 7 165611 6 28000 0 = true := by rw [show 28000 = 24000 + 4000 by rfl, allCoverOdd_add]; simp [h5, leaf_7_11_c6]
    have h7 : allCoverOdd leaf_7_11 7 165611 6 32000 0 = true := by rw [show 32000 = 28000 + 4000 by rfl, allCoverOdd_add]; simp [h6, leaf_7_11_c7]
    have h8 : allCoverOdd leaf_7_11 7 165611 6 36000 0 = true := by rw [show 36000 = 32000 + 4000 by rfl, allCoverOdd_add]; simp [h7, leaf_7_11_c8]
    have h9 : allCoverOdd leaf_7_11 7 165611 6 40000 0 = true := by rw [show 40000 = 36000 + 4000 by rfl, allCoverOdd_add]; simp [h8, leaf_7_11_c9]
    have h10 : allCoverOdd leaf_7_11 7 165611 6 44000 0 = true := by rw [show 44000 = 40000 + 4000 by rfl, allCoverOdd_add]; simp [h9, leaf_7_11_c10]
    have h11 : allCoverOdd leaf_7_11 7 165611 6 48000 0 = true := by rw [show 48000 = 44000 + 4000 by rfl, allCoverOdd_add]; simp [h10, leaf_7_11_c11]
    have h12 : allCoverOdd leaf_7_11 7 165611 6 52000 0 = true := by rw [show 52000 = 48000 + 4000 by rfl, allCoverOdd_add]; simp [h11, leaf_7_11_c12]
    have h13 : allCoverOdd leaf_7_11 7 165611 6 56000 0 = true := by rw [show 56000 = 52000 + 4000 by rfl, allCoverOdd_add]; simp [h12, leaf_7_11_c13]
    have h14 : allCoverOdd leaf_7_11 7 165611 6 60000 0 = true := by rw [show 60000 = 56000 + 4000 by rfl, allCoverOdd_add]; simp [h13, leaf_7_11_c14]
    have h15 : allCoverOdd leaf_7_11 7 165611 6 64000 0 = true := by rw [show 64000 = 60000 + 4000 by rfl, allCoverOdd_add]; simp [h14, leaf_7_11_c15]
    have h16 : allCoverOdd leaf_7_11 7 165611 6 68000 0 = true := by rw [show 68000 = 64000 + 4000 by rfl, allCoverOdd_add]; simp [h15, leaf_7_11_c16]
    have h17 : allCoverOdd leaf_7_11 7 165611 6 72000 0 = true := by rw [show 72000 = 68000 + 4000 by rfl, allCoverOdd_add]; simp [h16, leaf_7_11_c17]
    have h18 : allCoverOdd leaf_7_11 7 165611 6 76000 0 = true := by rw [show 76000 = 72000 + 4000 by rfl, allCoverOdd_add]; simp [h17, leaf_7_11_c18]
    have h19 : allCoverOdd leaf_7_11 7 165611 6 80000 0 = true := by rw [show 80000 = 76000 + 4000 by rfl, allCoverOdd_add]; simp [h18, leaf_7_11_c19]
    have h20 : allCoverOdd leaf_7_11 7 165611 6 82803 0 = true := by rw [show 82803 = 80000 + 2803 by rfl, allCoverOdd_add]; simp [h19, leaf_7_11_c20]
    exact h20
  exact allCover_of_odd leaf_7_11 7 165611 6 (by decide) (by simp) leaf_7_11_zero hcov

private lemma cov_7_12 : allCover leaf_7_12 7 165469 6 165469 0 = true := by
  have hcov : allCoverOdd leaf_7_12 7 165469 6 82732 0 = true := by
    have h0 := leaf_7_12_c0
    have h1 : allCoverOdd leaf_7_12 7 165469 6 8000 0 = true := by rw [show 8000 = 4000 + 4000 by rfl, allCoverOdd_add]; simp [h0, leaf_7_12_c1]
    have h2 : allCoverOdd leaf_7_12 7 165469 6 12000 0 = true := by rw [show 12000 = 8000 + 4000 by rfl, allCoverOdd_add]; simp [h1, leaf_7_12_c2]
    have h3 : allCoverOdd leaf_7_12 7 165469 6 16000 0 = true := by rw [show 16000 = 12000 + 4000 by rfl, allCoverOdd_add]; simp [h2, leaf_7_12_c3]
    have h4 : allCoverOdd leaf_7_12 7 165469 6 20000 0 = true := by rw [show 20000 = 16000 + 4000 by rfl, allCoverOdd_add]; simp [h3, leaf_7_12_c4]
    have h5 : allCoverOdd leaf_7_12 7 165469 6 24000 0 = true := by rw [show 24000 = 20000 + 4000 by rfl, allCoverOdd_add]; simp [h4, leaf_7_12_c5]
    have h6 : allCoverOdd leaf_7_12 7 165469 6 28000 0 = true := by rw [show 28000 = 24000 + 4000 by rfl, allCoverOdd_add]; simp [h5, leaf_7_12_c6]
    have h7 : allCoverOdd leaf_7_12 7 165469 6 32000 0 = true := by rw [show 32000 = 28000 + 4000 by rfl, allCoverOdd_add]; simp [h6, leaf_7_12_c7]
    have h8 : allCoverOdd leaf_7_12 7 165469 6 36000 0 = true := by rw [show 36000 = 32000 + 4000 by rfl, allCoverOdd_add]; simp [h7, leaf_7_12_c8]
    have h9 : allCoverOdd leaf_7_12 7 165469 6 40000 0 = true := by rw [show 40000 = 36000 + 4000 by rfl, allCoverOdd_add]; simp [h8, leaf_7_12_c9]
    have h10 : allCoverOdd leaf_7_12 7 165469 6 44000 0 = true := by rw [show 44000 = 40000 + 4000 by rfl, allCoverOdd_add]; simp [h9, leaf_7_12_c10]
    have h11 : allCoverOdd leaf_7_12 7 165469 6 48000 0 = true := by rw [show 48000 = 44000 + 4000 by rfl, allCoverOdd_add]; simp [h10, leaf_7_12_c11]
    have h12 : allCoverOdd leaf_7_12 7 165469 6 52000 0 = true := by rw [show 52000 = 48000 + 4000 by rfl, allCoverOdd_add]; simp [h11, leaf_7_12_c12]
    have h13 : allCoverOdd leaf_7_12 7 165469 6 56000 0 = true := by rw [show 56000 = 52000 + 4000 by rfl, allCoverOdd_add]; simp [h12, leaf_7_12_c13]
    have h14 : allCoverOdd leaf_7_12 7 165469 6 60000 0 = true := by rw [show 60000 = 56000 + 4000 by rfl, allCoverOdd_add]; simp [h13, leaf_7_12_c14]
    have h15 : allCoverOdd leaf_7_12 7 165469 6 64000 0 = true := by rw [show 64000 = 60000 + 4000 by rfl, allCoverOdd_add]; simp [h14, leaf_7_12_c15]
    have h16 : allCoverOdd leaf_7_12 7 165469 6 68000 0 = true := by rw [show 68000 = 64000 + 4000 by rfl, allCoverOdd_add]; simp [h15, leaf_7_12_c16]
    have h17 : allCoverOdd leaf_7_12 7 165469 6 72000 0 = true := by rw [show 72000 = 68000 + 4000 by rfl, allCoverOdd_add]; simp [h16, leaf_7_12_c17]
    have h18 : allCoverOdd leaf_7_12 7 165469 6 76000 0 = true := by rw [show 76000 = 72000 + 4000 by rfl, allCoverOdd_add]; simp [h17, leaf_7_12_c18]
    have h19 : allCoverOdd leaf_7_12 7 165469 6 80000 0 = true := by rw [show 80000 = 76000 + 4000 by rfl, allCoverOdd_add]; simp [h18, leaf_7_12_c19]
    have h20 : allCoverOdd leaf_7_12 7 165469 6 82732 0 = true := by rw [show 82732 = 80000 + 2732 by rfl, allCoverOdd_add]; simp [h19, leaf_7_12_c20]
    exact h20
  exact allCover_of_odd leaf_7_12 7 165469 6 (by decide) (by simp) leaf_7_12_zero hcov

private lemma cov_7_13 : allCover leaf_7_13 7 165541 6 165541 0 = true := by
  have hcov : allCoverOdd leaf_7_13 7 165541 6 82768 0 = true := by
    have h0 := leaf_7_13_c0
    have h1 : allCoverOdd leaf_7_13 7 165541 6 8000 0 = true := by rw [show 8000 = 4000 + 4000 by rfl, allCoverOdd_add]; simp [h0, leaf_7_13_c1]
    have h2 : allCoverOdd leaf_7_13 7 165541 6 12000 0 = true := by rw [show 12000 = 8000 + 4000 by rfl, allCoverOdd_add]; simp [h1, leaf_7_13_c2]
    have h3 : allCoverOdd leaf_7_13 7 165541 6 16000 0 = true := by rw [show 16000 = 12000 + 4000 by rfl, allCoverOdd_add]; simp [h2, leaf_7_13_c3]
    have h4 : allCoverOdd leaf_7_13 7 165541 6 20000 0 = true := by rw [show 20000 = 16000 + 4000 by rfl, allCoverOdd_add]; simp [h3, leaf_7_13_c4]
    have h5 : allCoverOdd leaf_7_13 7 165541 6 24000 0 = true := by rw [show 24000 = 20000 + 4000 by rfl, allCoverOdd_add]; simp [h4, leaf_7_13_c5]
    have h6 : allCoverOdd leaf_7_13 7 165541 6 28000 0 = true := by rw [show 28000 = 24000 + 4000 by rfl, allCoverOdd_add]; simp [h5, leaf_7_13_c6]
    have h7 : allCoverOdd leaf_7_13 7 165541 6 32000 0 = true := by rw [show 32000 = 28000 + 4000 by rfl, allCoverOdd_add]; simp [h6, leaf_7_13_c7]
    have h8 : allCoverOdd leaf_7_13 7 165541 6 36000 0 = true := by rw [show 36000 = 32000 + 4000 by rfl, allCoverOdd_add]; simp [h7, leaf_7_13_c8]
    have h9 : allCoverOdd leaf_7_13 7 165541 6 40000 0 = true := by rw [show 40000 = 36000 + 4000 by rfl, allCoverOdd_add]; simp [h8, leaf_7_13_c9]
    have h10 : allCoverOdd leaf_7_13 7 165541 6 44000 0 = true := by rw [show 44000 = 40000 + 4000 by rfl, allCoverOdd_add]; simp [h9, leaf_7_13_c10]
    have h11 : allCoverOdd leaf_7_13 7 165541 6 48000 0 = true := by rw [show 48000 = 44000 + 4000 by rfl, allCoverOdd_add]; simp [h10, leaf_7_13_c11]
    have h12 : allCoverOdd leaf_7_13 7 165541 6 52000 0 = true := by rw [show 52000 = 48000 + 4000 by rfl, allCoverOdd_add]; simp [h11, leaf_7_13_c12]
    have h13 : allCoverOdd leaf_7_13 7 165541 6 56000 0 = true := by rw [show 56000 = 52000 + 4000 by rfl, allCoverOdd_add]; simp [h12, leaf_7_13_c13]
    have h14 : allCoverOdd leaf_7_13 7 165541 6 60000 0 = true := by rw [show 60000 = 56000 + 4000 by rfl, allCoverOdd_add]; simp [h13, leaf_7_13_c14]
    have h15 : allCoverOdd leaf_7_13 7 165541 6 64000 0 = true := by rw [show 64000 = 60000 + 4000 by rfl, allCoverOdd_add]; simp [h14, leaf_7_13_c15]
    have h16 : allCoverOdd leaf_7_13 7 165541 6 68000 0 = true := by rw [show 68000 = 64000 + 4000 by rfl, allCoverOdd_add]; simp [h15, leaf_7_13_c16]
    have h17 : allCoverOdd leaf_7_13 7 165541 6 72000 0 = true := by rw [show 72000 = 68000 + 4000 by rfl, allCoverOdd_add]; simp [h16, leaf_7_13_c17]
    have h18 : allCoverOdd leaf_7_13 7 165541 6 76000 0 = true := by rw [show 76000 = 72000 + 4000 by rfl, allCoverOdd_add]; simp [h17, leaf_7_13_c18]
    have h19 : allCoverOdd leaf_7_13 7 165541 6 80000 0 = true := by rw [show 80000 = 76000 + 4000 by rfl, allCoverOdd_add]; simp [h18, leaf_7_13_c19]
    have h20 : allCoverOdd leaf_7_13 7 165541 6 82768 0 = true := by rw [show 82768 = 80000 + 2768 by rfl, allCoverOdd_add]; simp [h19, leaf_7_13_c20]
    exact h20
  exact allCover_of_odd leaf_7_13 7 165541 6 (by decide) (by simp) leaf_7_13_zero hcov

private lemma cov_7_14 : allCover leaf_7_14 7 165041 6 165041 0 = true := by
  have hcov : allCoverOdd leaf_7_14 7 165041 6 82518 0 = true := by
    have h0 := leaf_7_14_c0
    have h1 : allCoverOdd leaf_7_14 7 165041 6 8000 0 = true := by rw [show 8000 = 4000 + 4000 by rfl, allCoverOdd_add]; simp [h0, leaf_7_14_c1]
    have h2 : allCoverOdd leaf_7_14 7 165041 6 12000 0 = true := by rw [show 12000 = 8000 + 4000 by rfl, allCoverOdd_add]; simp [h1, leaf_7_14_c2]
    have h3 : allCoverOdd leaf_7_14 7 165041 6 16000 0 = true := by rw [show 16000 = 12000 + 4000 by rfl, allCoverOdd_add]; simp [h2, leaf_7_14_c3]
    have h4 : allCoverOdd leaf_7_14 7 165041 6 20000 0 = true := by rw [show 20000 = 16000 + 4000 by rfl, allCoverOdd_add]; simp [h3, leaf_7_14_c4]
    have h5 : allCoverOdd leaf_7_14 7 165041 6 24000 0 = true := by rw [show 24000 = 20000 + 4000 by rfl, allCoverOdd_add]; simp [h4, leaf_7_14_c5]
    have h6 : allCoverOdd leaf_7_14 7 165041 6 28000 0 = true := by rw [show 28000 = 24000 + 4000 by rfl, allCoverOdd_add]; simp [h5, leaf_7_14_c6]
    have h7 : allCoverOdd leaf_7_14 7 165041 6 32000 0 = true := by rw [show 32000 = 28000 + 4000 by rfl, allCoverOdd_add]; simp [h6, leaf_7_14_c7]
    have h8 : allCoverOdd leaf_7_14 7 165041 6 36000 0 = true := by rw [show 36000 = 32000 + 4000 by rfl, allCoverOdd_add]; simp [h7, leaf_7_14_c8]
    have h9 : allCoverOdd leaf_7_14 7 165041 6 40000 0 = true := by rw [show 40000 = 36000 + 4000 by rfl, allCoverOdd_add]; simp [h8, leaf_7_14_c9]
    have h10 : allCoverOdd leaf_7_14 7 165041 6 44000 0 = true := by rw [show 44000 = 40000 + 4000 by rfl, allCoverOdd_add]; simp [h9, leaf_7_14_c10]
    have h11 : allCoverOdd leaf_7_14 7 165041 6 48000 0 = true := by rw [show 48000 = 44000 + 4000 by rfl, allCoverOdd_add]; simp [h10, leaf_7_14_c11]
    have h12 : allCoverOdd leaf_7_14 7 165041 6 52000 0 = true := by rw [show 52000 = 48000 + 4000 by rfl, allCoverOdd_add]; simp [h11, leaf_7_14_c12]
    have h13 : allCoverOdd leaf_7_14 7 165041 6 56000 0 = true := by rw [show 56000 = 52000 + 4000 by rfl, allCoverOdd_add]; simp [h12, leaf_7_14_c13]
    have h14 : allCoverOdd leaf_7_14 7 165041 6 60000 0 = true := by rw [show 60000 = 56000 + 4000 by rfl, allCoverOdd_add]; simp [h13, leaf_7_14_c14]
    have h15 : allCoverOdd leaf_7_14 7 165041 6 64000 0 = true := by rw [show 64000 = 60000 + 4000 by rfl, allCoverOdd_add]; simp [h14, leaf_7_14_c15]
    have h16 : allCoverOdd leaf_7_14 7 165041 6 68000 0 = true := by rw [show 68000 = 64000 + 4000 by rfl, allCoverOdd_add]; simp [h15, leaf_7_14_c16]
    have h17 : allCoverOdd leaf_7_14 7 165041 6 72000 0 = true := by rw [show 72000 = 68000 + 4000 by rfl, allCoverOdd_add]; simp [h16, leaf_7_14_c17]
    have h18 : allCoverOdd leaf_7_14 7 165041 6 76000 0 = true := by rw [show 76000 = 72000 + 4000 by rfl, allCoverOdd_add]; simp [h17, leaf_7_14_c18]
    have h19 : allCoverOdd leaf_7_14 7 165041 6 80000 0 = true := by rw [show 80000 = 76000 + 4000 by rfl, allCoverOdd_add]; simp [h18, leaf_7_14_c19]
    have h20 : allCoverOdd leaf_7_14 7 165041 6 82518 0 = true := by rw [show 82518 = 80000 + 2518 by rfl, allCoverOdd_add]; simp [h19, leaf_7_14_c20]
    exact h20
  exact allCover_of_odd leaf_7_14 7 165041 6 (by decide) (by simp) leaf_7_14_zero hcov

private lemma cov_7_15 : allCover leaf_7_15 7 165233 6 165233 0 = true := by
  have hcov : allCoverOdd leaf_7_15 7 165233 6 82614 0 = true := by
    have h0 := leaf_7_15_c0
    have h1 : allCoverOdd leaf_7_15 7 165233 6 8000 0 = true := by rw [show 8000 = 4000 + 4000 by rfl, allCoverOdd_add]; simp [h0, leaf_7_15_c1]
    have h2 : allCoverOdd leaf_7_15 7 165233 6 12000 0 = true := by rw [show 12000 = 8000 + 4000 by rfl, allCoverOdd_add]; simp [h1, leaf_7_15_c2]
    have h3 : allCoverOdd leaf_7_15 7 165233 6 16000 0 = true := by rw [show 16000 = 12000 + 4000 by rfl, allCoverOdd_add]; simp [h2, leaf_7_15_c3]
    have h4 : allCoverOdd leaf_7_15 7 165233 6 20000 0 = true := by rw [show 20000 = 16000 + 4000 by rfl, allCoverOdd_add]; simp [h3, leaf_7_15_c4]
    have h5 : allCoverOdd leaf_7_15 7 165233 6 24000 0 = true := by rw [show 24000 = 20000 + 4000 by rfl, allCoverOdd_add]; simp [h4, leaf_7_15_c5]
    have h6 : allCoverOdd leaf_7_15 7 165233 6 28000 0 = true := by rw [show 28000 = 24000 + 4000 by rfl, allCoverOdd_add]; simp [h5, leaf_7_15_c6]
    have h7 : allCoverOdd leaf_7_15 7 165233 6 32000 0 = true := by rw [show 32000 = 28000 + 4000 by rfl, allCoverOdd_add]; simp [h6, leaf_7_15_c7]
    have h8 : allCoverOdd leaf_7_15 7 165233 6 36000 0 = true := by rw [show 36000 = 32000 + 4000 by rfl, allCoverOdd_add]; simp [h7, leaf_7_15_c8]
    have h9 : allCoverOdd leaf_7_15 7 165233 6 40000 0 = true := by rw [show 40000 = 36000 + 4000 by rfl, allCoverOdd_add]; simp [h8, leaf_7_15_c9]
    have h10 : allCoverOdd leaf_7_15 7 165233 6 44000 0 = true := by rw [show 44000 = 40000 + 4000 by rfl, allCoverOdd_add]; simp [h9, leaf_7_15_c10]
    have h11 : allCoverOdd leaf_7_15 7 165233 6 48000 0 = true := by rw [show 48000 = 44000 + 4000 by rfl, allCoverOdd_add]; simp [h10, leaf_7_15_c11]
    have h12 : allCoverOdd leaf_7_15 7 165233 6 52000 0 = true := by rw [show 52000 = 48000 + 4000 by rfl, allCoverOdd_add]; simp [h11, leaf_7_15_c12]
    have h13 : allCoverOdd leaf_7_15 7 165233 6 56000 0 = true := by rw [show 56000 = 52000 + 4000 by rfl, allCoverOdd_add]; simp [h12, leaf_7_15_c13]
    have h14 : allCoverOdd leaf_7_15 7 165233 6 60000 0 = true := by rw [show 60000 = 56000 + 4000 by rfl, allCoverOdd_add]; simp [h13, leaf_7_15_c14]
    have h15 : allCoverOdd leaf_7_15 7 165233 6 64000 0 = true := by rw [show 64000 = 60000 + 4000 by rfl, allCoverOdd_add]; simp [h14, leaf_7_15_c15]
    have h16 : allCoverOdd leaf_7_15 7 165233 6 68000 0 = true := by rw [show 68000 = 64000 + 4000 by rfl, allCoverOdd_add]; simp [h15, leaf_7_15_c16]
    have h17 : allCoverOdd leaf_7_15 7 165233 6 72000 0 = true := by rw [show 72000 = 68000 + 4000 by rfl, allCoverOdd_add]; simp [h16, leaf_7_15_c17]
    have h18 : allCoverOdd leaf_7_15 7 165233 6 76000 0 = true := by rw [show 76000 = 72000 + 4000 by rfl, allCoverOdd_add]; simp [h17, leaf_7_15_c18]
    have h19 : allCoverOdd leaf_7_15 7 165233 6 80000 0 = true := by rw [show 80000 = 76000 + 4000 by rfl, allCoverOdd_add]; simp [h18, leaf_7_15_c19]
    have h20 : allCoverOdd leaf_7_15 7 165233 6 82614 0 = true := by rw [show 82614 = 80000 + 2614 by rfl, allCoverOdd_add]; simp [h19, leaf_7_15_c20]
    exact h20
  exact allCover_of_odd leaf_7_15 7 165233 6 (by decide) (by simp) leaf_7_15_zero hcov

private lemma cov_7_16 : allCover leaf_7_16 7 165379 6 165379 0 = true := by
  have hcov : allCoverOdd leaf_7_16 7 165379 6 82687 0 = true := by
    have h0 := leaf_7_16_c0
    have h1 : allCoverOdd leaf_7_16 7 165379 6 8000 0 = true := by rw [show 8000 = 4000 + 4000 by rfl, allCoverOdd_add]; simp [h0, leaf_7_16_c1]
    have h2 : allCoverOdd leaf_7_16 7 165379 6 12000 0 = true := by rw [show 12000 = 8000 + 4000 by rfl, allCoverOdd_add]; simp [h1, leaf_7_16_c2]
    have h3 : allCoverOdd leaf_7_16 7 165379 6 16000 0 = true := by rw [show 16000 = 12000 + 4000 by rfl, allCoverOdd_add]; simp [h2, leaf_7_16_c3]
    have h4 : allCoverOdd leaf_7_16 7 165379 6 20000 0 = true := by rw [show 20000 = 16000 + 4000 by rfl, allCoverOdd_add]; simp [h3, leaf_7_16_c4]
    have h5 : allCoverOdd leaf_7_16 7 165379 6 24000 0 = true := by rw [show 24000 = 20000 + 4000 by rfl, allCoverOdd_add]; simp [h4, leaf_7_16_c5]
    have h6 : allCoverOdd leaf_7_16 7 165379 6 28000 0 = true := by rw [show 28000 = 24000 + 4000 by rfl, allCoverOdd_add]; simp [h5, leaf_7_16_c6]
    have h7 : allCoverOdd leaf_7_16 7 165379 6 32000 0 = true := by rw [show 32000 = 28000 + 4000 by rfl, allCoverOdd_add]; simp [h6, leaf_7_16_c7]
    have h8 : allCoverOdd leaf_7_16 7 165379 6 36000 0 = true := by rw [show 36000 = 32000 + 4000 by rfl, allCoverOdd_add]; simp [h7, leaf_7_16_c8]
    have h9 : allCoverOdd leaf_7_16 7 165379 6 40000 0 = true := by rw [show 40000 = 36000 + 4000 by rfl, allCoverOdd_add]; simp [h8, leaf_7_16_c9]
    have h10 : allCoverOdd leaf_7_16 7 165379 6 44000 0 = true := by rw [show 44000 = 40000 + 4000 by rfl, allCoverOdd_add]; simp [h9, leaf_7_16_c10]
    have h11 : allCoverOdd leaf_7_16 7 165379 6 48000 0 = true := by rw [show 48000 = 44000 + 4000 by rfl, allCoverOdd_add]; simp [h10, leaf_7_16_c11]
    have h12 : allCoverOdd leaf_7_16 7 165379 6 52000 0 = true := by rw [show 52000 = 48000 + 4000 by rfl, allCoverOdd_add]; simp [h11, leaf_7_16_c12]
    have h13 : allCoverOdd leaf_7_16 7 165379 6 56000 0 = true := by rw [show 56000 = 52000 + 4000 by rfl, allCoverOdd_add]; simp [h12, leaf_7_16_c13]
    have h14 : allCoverOdd leaf_7_16 7 165379 6 60000 0 = true := by rw [show 60000 = 56000 + 4000 by rfl, allCoverOdd_add]; simp [h13, leaf_7_16_c14]
    have h15 : allCoverOdd leaf_7_16 7 165379 6 64000 0 = true := by rw [show 64000 = 60000 + 4000 by rfl, allCoverOdd_add]; simp [h14, leaf_7_16_c15]
    have h16 : allCoverOdd leaf_7_16 7 165379 6 68000 0 = true := by rw [show 68000 = 64000 + 4000 by rfl, allCoverOdd_add]; simp [h15, leaf_7_16_c16]
    have h17 : allCoverOdd leaf_7_16 7 165379 6 72000 0 = true := by rw [show 72000 = 68000 + 4000 by rfl, allCoverOdd_add]; simp [h16, leaf_7_16_c17]
    have h18 : allCoverOdd leaf_7_16 7 165379 6 76000 0 = true := by rw [show 76000 = 72000 + 4000 by rfl, allCoverOdd_add]; simp [h17, leaf_7_16_c18]
    have h19 : allCoverOdd leaf_7_16 7 165379 6 80000 0 = true := by rw [show 80000 = 76000 + 4000 by rfl, allCoverOdd_add]; simp [h18, leaf_7_16_c19]
    have h20 : allCoverOdd leaf_7_16 7 165379 6 82687 0 = true := by rw [show 82687 = 80000 + 2687 by rfl, allCoverOdd_add]; simp [h19, leaf_7_16_c20]
    exact h20
  exact allCover_of_odd leaf_7_16 7 165379 6 (by decide) (by simp) leaf_7_16_zero hcov

private lemma cov_7_17 : allCover leaf_7_17 7 165059 6 165059 0 = true := by
  have hcov : allCoverOdd leaf_7_17 7 165059 6 82527 0 = true := by
    have h0 := leaf_7_17_c0
    have h1 : allCoverOdd leaf_7_17 7 165059 6 8000 0 = true := by rw [show 8000 = 4000 + 4000 by rfl, allCoverOdd_add]; simp [h0, leaf_7_17_c1]
    have h2 : allCoverOdd leaf_7_17 7 165059 6 12000 0 = true := by rw [show 12000 = 8000 + 4000 by rfl, allCoverOdd_add]; simp [h1, leaf_7_17_c2]
    have h3 : allCoverOdd leaf_7_17 7 165059 6 16000 0 = true := by rw [show 16000 = 12000 + 4000 by rfl, allCoverOdd_add]; simp [h2, leaf_7_17_c3]
    have h4 : allCoverOdd leaf_7_17 7 165059 6 20000 0 = true := by rw [show 20000 = 16000 + 4000 by rfl, allCoverOdd_add]; simp [h3, leaf_7_17_c4]
    have h5 : allCoverOdd leaf_7_17 7 165059 6 24000 0 = true := by rw [show 24000 = 20000 + 4000 by rfl, allCoverOdd_add]; simp [h4, leaf_7_17_c5]
    have h6 : allCoverOdd leaf_7_17 7 165059 6 28000 0 = true := by rw [show 28000 = 24000 + 4000 by rfl, allCoverOdd_add]; simp [h5, leaf_7_17_c6]
    have h7 : allCoverOdd leaf_7_17 7 165059 6 32000 0 = true := by rw [show 32000 = 28000 + 4000 by rfl, allCoverOdd_add]; simp [h6, leaf_7_17_c7]
    have h8 : allCoverOdd leaf_7_17 7 165059 6 36000 0 = true := by rw [show 36000 = 32000 + 4000 by rfl, allCoverOdd_add]; simp [h7, leaf_7_17_c8]
    have h9 : allCoverOdd leaf_7_17 7 165059 6 40000 0 = true := by rw [show 40000 = 36000 + 4000 by rfl, allCoverOdd_add]; simp [h8, leaf_7_17_c9]
    have h10 : allCoverOdd leaf_7_17 7 165059 6 44000 0 = true := by rw [show 44000 = 40000 + 4000 by rfl, allCoverOdd_add]; simp [h9, leaf_7_17_c10]
    have h11 : allCoverOdd leaf_7_17 7 165059 6 48000 0 = true := by rw [show 48000 = 44000 + 4000 by rfl, allCoverOdd_add]; simp [h10, leaf_7_17_c11]
    have h12 : allCoverOdd leaf_7_17 7 165059 6 52000 0 = true := by rw [show 52000 = 48000 + 4000 by rfl, allCoverOdd_add]; simp [h11, leaf_7_17_c12]
    have h13 : allCoverOdd leaf_7_17 7 165059 6 56000 0 = true := by rw [show 56000 = 52000 + 4000 by rfl, allCoverOdd_add]; simp [h12, leaf_7_17_c13]
    have h14 : allCoverOdd leaf_7_17 7 165059 6 60000 0 = true := by rw [show 60000 = 56000 + 4000 by rfl, allCoverOdd_add]; simp [h13, leaf_7_17_c14]
    have h15 : allCoverOdd leaf_7_17 7 165059 6 64000 0 = true := by rw [show 64000 = 60000 + 4000 by rfl, allCoverOdd_add]; simp [h14, leaf_7_17_c15]
    have h16 : allCoverOdd leaf_7_17 7 165059 6 68000 0 = true := by rw [show 68000 = 64000 + 4000 by rfl, allCoverOdd_add]; simp [h15, leaf_7_17_c16]
    have h17 : allCoverOdd leaf_7_17 7 165059 6 72000 0 = true := by rw [show 72000 = 68000 + 4000 by rfl, allCoverOdd_add]; simp [h16, leaf_7_17_c17]
    have h18 : allCoverOdd leaf_7_17 7 165059 6 76000 0 = true := by rw [show 76000 = 72000 + 4000 by rfl, allCoverOdd_add]; simp [h17, leaf_7_17_c18]
    have h19 : allCoverOdd leaf_7_17 7 165059 6 80000 0 = true := by rw [show 80000 = 76000 + 4000 by rfl, allCoverOdd_add]; simp [h18, leaf_7_17_c19]
    have h20 : allCoverOdd leaf_7_17 7 165059 6 82527 0 = true := by rw [show 82527 = 80000 + 2527 by rfl, allCoverOdd_add]; simp [h19, leaf_7_17_c20]
    exact h20
  exact allCover_of_odd leaf_7_17 7 165059 6 (by decide) (by simp) leaf_7_17_zero hcov

private lemma cov_7_18 : allCover leaf_7_18 7 165037 6 165037 0 = true := by
  have hcov : allCoverOdd leaf_7_18 7 165037 6 82516 0 = true := by
    have h0 := leaf_7_18_c0
    have h1 : allCoverOdd leaf_7_18 7 165037 6 8000 0 = true := by rw [show 8000 = 4000 + 4000 by rfl, allCoverOdd_add]; simp [h0, leaf_7_18_c1]
    have h2 : allCoverOdd leaf_7_18 7 165037 6 12000 0 = true := by rw [show 12000 = 8000 + 4000 by rfl, allCoverOdd_add]; simp [h1, leaf_7_18_c2]
    have h3 : allCoverOdd leaf_7_18 7 165037 6 16000 0 = true := by rw [show 16000 = 12000 + 4000 by rfl, allCoverOdd_add]; simp [h2, leaf_7_18_c3]
    have h4 : allCoverOdd leaf_7_18 7 165037 6 20000 0 = true := by rw [show 20000 = 16000 + 4000 by rfl, allCoverOdd_add]; simp [h3, leaf_7_18_c4]
    have h5 : allCoverOdd leaf_7_18 7 165037 6 24000 0 = true := by rw [show 24000 = 20000 + 4000 by rfl, allCoverOdd_add]; simp [h4, leaf_7_18_c5]
    have h6 : allCoverOdd leaf_7_18 7 165037 6 28000 0 = true := by rw [show 28000 = 24000 + 4000 by rfl, allCoverOdd_add]; simp [h5, leaf_7_18_c6]
    have h7 : allCoverOdd leaf_7_18 7 165037 6 32000 0 = true := by rw [show 32000 = 28000 + 4000 by rfl, allCoverOdd_add]; simp [h6, leaf_7_18_c7]
    have h8 : allCoverOdd leaf_7_18 7 165037 6 36000 0 = true := by rw [show 36000 = 32000 + 4000 by rfl, allCoverOdd_add]; simp [h7, leaf_7_18_c8]
    have h9 : allCoverOdd leaf_7_18 7 165037 6 40000 0 = true := by rw [show 40000 = 36000 + 4000 by rfl, allCoverOdd_add]; simp [h8, leaf_7_18_c9]
    have h10 : allCoverOdd leaf_7_18 7 165037 6 44000 0 = true := by rw [show 44000 = 40000 + 4000 by rfl, allCoverOdd_add]; simp [h9, leaf_7_18_c10]
    have h11 : allCoverOdd leaf_7_18 7 165037 6 48000 0 = true := by rw [show 48000 = 44000 + 4000 by rfl, allCoverOdd_add]; simp [h10, leaf_7_18_c11]
    have h12 : allCoverOdd leaf_7_18 7 165037 6 52000 0 = true := by rw [show 52000 = 48000 + 4000 by rfl, allCoverOdd_add]; simp [h11, leaf_7_18_c12]
    have h13 : allCoverOdd leaf_7_18 7 165037 6 56000 0 = true := by rw [show 56000 = 52000 + 4000 by rfl, allCoverOdd_add]; simp [h12, leaf_7_18_c13]
    have h14 : allCoverOdd leaf_7_18 7 165037 6 60000 0 = true := by rw [show 60000 = 56000 + 4000 by rfl, allCoverOdd_add]; simp [h13, leaf_7_18_c14]
    have h15 : allCoverOdd leaf_7_18 7 165037 6 64000 0 = true := by rw [show 64000 = 60000 + 4000 by rfl, allCoverOdd_add]; simp [h14, leaf_7_18_c15]
    have h16 : allCoverOdd leaf_7_18 7 165037 6 68000 0 = true := by rw [show 68000 = 64000 + 4000 by rfl, allCoverOdd_add]; simp [h15, leaf_7_18_c16]
    have h17 : allCoverOdd leaf_7_18 7 165037 6 72000 0 = true := by rw [show 72000 = 68000 + 4000 by rfl, allCoverOdd_add]; simp [h16, leaf_7_18_c17]
    have h18 : allCoverOdd leaf_7_18 7 165037 6 76000 0 = true := by rw [show 76000 = 72000 + 4000 by rfl, allCoverOdd_add]; simp [h17, leaf_7_18_c18]
    have h19 : allCoverOdd leaf_7_18 7 165037 6 80000 0 = true := by rw [show 80000 = 76000 + 4000 by rfl, allCoverOdd_add]; simp [h18, leaf_7_18_c19]
    have h20 : allCoverOdd leaf_7_18 7 165037 6 82516 0 = true := by rw [show 82516 = 80000 + 2516 by rfl, allCoverOdd_add]; simp [h19, leaf_7_18_c20]
    exact h20
  exact allCover_of_odd leaf_7_18 7 165037 6 (by decide) (by simp) leaf_7_18_zero hcov

private lemma cov_7_19 : allCover leaf_7_19 7 165089 6 165089 0 = true := by
  have hcov : allCoverOdd leaf_7_19 7 165089 6 82542 0 = true := by
    have h0 := leaf_7_19_c0
    have h1 : allCoverOdd leaf_7_19 7 165089 6 8000 0 = true := by rw [show 8000 = 4000 + 4000 by rfl, allCoverOdd_add]; simp [h0, leaf_7_19_c1]
    have h2 : allCoverOdd leaf_7_19 7 165089 6 12000 0 = true := by rw [show 12000 = 8000 + 4000 by rfl, allCoverOdd_add]; simp [h1, leaf_7_19_c2]
    have h3 : allCoverOdd leaf_7_19 7 165089 6 16000 0 = true := by rw [show 16000 = 12000 + 4000 by rfl, allCoverOdd_add]; simp [h2, leaf_7_19_c3]
    have h4 : allCoverOdd leaf_7_19 7 165089 6 20000 0 = true := by rw [show 20000 = 16000 + 4000 by rfl, allCoverOdd_add]; simp [h3, leaf_7_19_c4]
    have h5 : allCoverOdd leaf_7_19 7 165089 6 24000 0 = true := by rw [show 24000 = 20000 + 4000 by rfl, allCoverOdd_add]; simp [h4, leaf_7_19_c5]
    have h6 : allCoverOdd leaf_7_19 7 165089 6 28000 0 = true := by rw [show 28000 = 24000 + 4000 by rfl, allCoverOdd_add]; simp [h5, leaf_7_19_c6]
    have h7 : allCoverOdd leaf_7_19 7 165089 6 32000 0 = true := by rw [show 32000 = 28000 + 4000 by rfl, allCoverOdd_add]; simp [h6, leaf_7_19_c7]
    have h8 : allCoverOdd leaf_7_19 7 165089 6 36000 0 = true := by rw [show 36000 = 32000 + 4000 by rfl, allCoverOdd_add]; simp [h7, leaf_7_19_c8]
    have h9 : allCoverOdd leaf_7_19 7 165089 6 40000 0 = true := by rw [show 40000 = 36000 + 4000 by rfl, allCoverOdd_add]; simp [h8, leaf_7_19_c9]
    have h10 : allCoverOdd leaf_7_19 7 165089 6 44000 0 = true := by rw [show 44000 = 40000 + 4000 by rfl, allCoverOdd_add]; simp [h9, leaf_7_19_c10]
    have h11 : allCoverOdd leaf_7_19 7 165089 6 48000 0 = true := by rw [show 48000 = 44000 + 4000 by rfl, allCoverOdd_add]; simp [h10, leaf_7_19_c11]
    have h12 : allCoverOdd leaf_7_19 7 165089 6 52000 0 = true := by rw [show 52000 = 48000 + 4000 by rfl, allCoverOdd_add]; simp [h11, leaf_7_19_c12]
    have h13 : allCoverOdd leaf_7_19 7 165089 6 56000 0 = true := by rw [show 56000 = 52000 + 4000 by rfl, allCoverOdd_add]; simp [h12, leaf_7_19_c13]
    have h14 : allCoverOdd leaf_7_19 7 165089 6 60000 0 = true := by rw [show 60000 = 56000 + 4000 by rfl, allCoverOdd_add]; simp [h13, leaf_7_19_c14]
    have h15 : allCoverOdd leaf_7_19 7 165089 6 64000 0 = true := by rw [show 64000 = 60000 + 4000 by rfl, allCoverOdd_add]; simp [h14, leaf_7_19_c15]
    have h16 : allCoverOdd leaf_7_19 7 165089 6 68000 0 = true := by rw [show 68000 = 64000 + 4000 by rfl, allCoverOdd_add]; simp [h15, leaf_7_19_c16]
    have h17 : allCoverOdd leaf_7_19 7 165089 6 72000 0 = true := by rw [show 72000 = 68000 + 4000 by rfl, allCoverOdd_add]; simp [h16, leaf_7_19_c17]
    have h18 : allCoverOdd leaf_7_19 7 165089 6 76000 0 = true := by rw [show 76000 = 72000 + 4000 by rfl, allCoverOdd_add]; simp [h17, leaf_7_19_c18]
    have h19 : allCoverOdd leaf_7_19 7 165089 6 80000 0 = true := by rw [show 80000 = 76000 + 4000 by rfl, allCoverOdd_add]; simp [h18, leaf_7_19_c19]
    have h20 : allCoverOdd leaf_7_19 7 165089 6 82542 0 = true := by rw [show 82542 = 80000 + 2542 by rfl, allCoverOdd_add]; simp [h19, leaf_7_19_c20]
    exact h20
  exact allCover_of_odd leaf_7_19 7 165089 6 (by decide) (by simp) leaf_7_19_zero hcov

private lemma cov_7_20 : allCover leaf_7_20 7 165103 6 165103 0 = true := by
  have hcov : allCoverOdd leaf_7_20 7 165103 6 82549 0 = true := by
    have h0 := leaf_7_20_c0
    have h1 : allCoverOdd leaf_7_20 7 165103 6 8000 0 = true := by rw [show 8000 = 4000 + 4000 by rfl, allCoverOdd_add]; simp [h0, leaf_7_20_c1]
    have h2 : allCoverOdd leaf_7_20 7 165103 6 12000 0 = true := by rw [show 12000 = 8000 + 4000 by rfl, allCoverOdd_add]; simp [h1, leaf_7_20_c2]
    have h3 : allCoverOdd leaf_7_20 7 165103 6 16000 0 = true := by rw [show 16000 = 12000 + 4000 by rfl, allCoverOdd_add]; simp [h2, leaf_7_20_c3]
    have h4 : allCoverOdd leaf_7_20 7 165103 6 20000 0 = true := by rw [show 20000 = 16000 + 4000 by rfl, allCoverOdd_add]; simp [h3, leaf_7_20_c4]
    have h5 : allCoverOdd leaf_7_20 7 165103 6 24000 0 = true := by rw [show 24000 = 20000 + 4000 by rfl, allCoverOdd_add]; simp [h4, leaf_7_20_c5]
    have h6 : allCoverOdd leaf_7_20 7 165103 6 28000 0 = true := by rw [show 28000 = 24000 + 4000 by rfl, allCoverOdd_add]; simp [h5, leaf_7_20_c6]
    have h7 : allCoverOdd leaf_7_20 7 165103 6 32000 0 = true := by rw [show 32000 = 28000 + 4000 by rfl, allCoverOdd_add]; simp [h6, leaf_7_20_c7]
    have h8 : allCoverOdd leaf_7_20 7 165103 6 36000 0 = true := by rw [show 36000 = 32000 + 4000 by rfl, allCoverOdd_add]; simp [h7, leaf_7_20_c8]
    have h9 : allCoverOdd leaf_7_20 7 165103 6 40000 0 = true := by rw [show 40000 = 36000 + 4000 by rfl, allCoverOdd_add]; simp [h8, leaf_7_20_c9]
    have h10 : allCoverOdd leaf_7_20 7 165103 6 44000 0 = true := by rw [show 44000 = 40000 + 4000 by rfl, allCoverOdd_add]; simp [h9, leaf_7_20_c10]
    have h11 : allCoverOdd leaf_7_20 7 165103 6 48000 0 = true := by rw [show 48000 = 44000 + 4000 by rfl, allCoverOdd_add]; simp [h10, leaf_7_20_c11]
    have h12 : allCoverOdd leaf_7_20 7 165103 6 52000 0 = true := by rw [show 52000 = 48000 + 4000 by rfl, allCoverOdd_add]; simp [h11, leaf_7_20_c12]
    have h13 : allCoverOdd leaf_7_20 7 165103 6 56000 0 = true := by rw [show 56000 = 52000 + 4000 by rfl, allCoverOdd_add]; simp [h12, leaf_7_20_c13]
    have h14 : allCoverOdd leaf_7_20 7 165103 6 60000 0 = true := by rw [show 60000 = 56000 + 4000 by rfl, allCoverOdd_add]; simp [h13, leaf_7_20_c14]
    have h15 : allCoverOdd leaf_7_20 7 165103 6 64000 0 = true := by rw [show 64000 = 60000 + 4000 by rfl, allCoverOdd_add]; simp [h14, leaf_7_20_c15]
    have h16 : allCoverOdd leaf_7_20 7 165103 6 68000 0 = true := by rw [show 68000 = 64000 + 4000 by rfl, allCoverOdd_add]; simp [h15, leaf_7_20_c16]
    have h17 : allCoverOdd leaf_7_20 7 165103 6 72000 0 = true := by rw [show 72000 = 68000 + 4000 by rfl, allCoverOdd_add]; simp [h16, leaf_7_20_c17]
    have h18 : allCoverOdd leaf_7_20 7 165103 6 76000 0 = true := by rw [show 76000 = 72000 + 4000 by rfl, allCoverOdd_add]; simp [h17, leaf_7_20_c18]
    have h19 : allCoverOdd leaf_7_20 7 165103 6 80000 0 = true := by rw [show 80000 = 76000 + 4000 by rfl, allCoverOdd_add]; simp [h18, leaf_7_20_c19]
    have h20 : allCoverOdd leaf_7_20 7 165103 6 82549 0 = true := by rw [show 82549 = 80000 + 2549 by rfl, allCoverOdd_add]; simp [h19, leaf_7_20_c20]
    exact h20
  exact allCover_of_odd leaf_7_20 7 165103 6 (by decide) (by simp) leaf_7_20_zero hcov

private lemma M_7_gt : 1 < M_7 := by decide +kernel

private lemma ps_7_dvd : ∀ x ∈ ps_7, 1 < x.1 ∧ x.1 ∣ M_7 := by decide +kernel

private lemma ps_7_cov : ∀ x ∈ ps_7, 1 < x.1 ∧ x.1 ∣ M_7 ∧ allCover x.2.2 7 x.1 x.2.1 x.1 0 = true := by
  intro x hx
  have hd := ps_7_dvd x hx
  simp only [ps_7, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨hd.1, hd.2, cov_7_00⟩
  · exact ⟨hd.1, hd.2, cov_7_01⟩
  · exact ⟨hd.1, hd.2, cov_7_02⟩
  · exact ⟨hd.1, hd.2, cov_7_03⟩
  · exact ⟨hd.1, hd.2, cov_7_04⟩
  · exact ⟨hd.1, hd.2, cov_7_05⟩
  · exact ⟨hd.1, hd.2, cov_7_06⟩
  · exact ⟨hd.1, hd.2, cov_7_07⟩
  · exact ⟨hd.1, hd.2, cov_7_08⟩
  · exact ⟨hd.1, hd.2, cov_7_09⟩
  · exact ⟨hd.1, hd.2, cov_7_10⟩
  · exact ⟨hd.1, hd.2, cov_7_11⟩
  · exact ⟨hd.1, hd.2, cov_7_12⟩
  · exact ⟨hd.1, hd.2, cov_7_13⟩
  · exact ⟨hd.1, hd.2, cov_7_14⟩
  · exact ⟨hd.1, hd.2, cov_7_15⟩
  · exact ⟨hd.1, hd.2, cov_7_16⟩
  · exact ⟨hd.1, hd.2, cov_7_17⟩
  · exact ⟨hd.1, hd.2, cov_7_18⟩
  · exact ⟨hd.1, hd.2, cov_7_19⟩
  · exact ⟨hd.1, hd.2, cov_7_20⟩

private lemma fac_7_0 : (2 - 1).factorial % M_7 = 1 := by simp [Nat.mod_eq_of_lt M_7_gt]

private lemma fac_7_1 : (2501).factorial % M_7 = 21266264909489093254891072397767182655129272558055675680538298357901000332460996184595985429199032302688116434 := by
  have h := congrArg Prod.snd pass_7_c0
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_7 M_7_gt 2500 2 1 (by omega)
    (by rw [show 2 - 1 = 1 by rfl]; exact fac_7_0.symm)
  rw [show 2 - 1 + 2500 = 2501 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_7_2 : (5001).factorial % M_7 = 5837463908748438464940445477057610459842255023597351928279624846239396386065300978849880364967302006251567391 := by
  have h := congrArg Prod.snd pass_7_c1
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_7 M_7_gt 2500 2502 21266264909489093254891072397767182655129272558055675680538298357901000332460996184595985429199032302688116434 (by omega)
    (by rw [show 2502 - 1 = 2501 by rfl]; exact fac_7_1.symm)
  rw [show 2502 - 1 + 2500 = 5001 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_7_3 : (7501).factorial % M_7 = 18964531746881900552798120312732568056021347166728440744743267152186552959280561969575643984127528383183146461 := by
  have h := congrArg Prod.snd pass_7_c2
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_7 M_7_gt 2500 5002 5837463908748438464940445477057610459842255023597351928279624846239396386065300978849880364967302006251567391 (by omega)
    (by rw [show 5002 - 1 = 5001 by rfl]; exact fac_7_2.symm)
  rw [show 5002 - 1 + 2500 = 7501 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_7_4 : (10001).factorial % M_7 = 29718108971651283490068616335234262510959703684645100668617204590285182250267229957074600154016753045216486192 := by
  have h := congrArg Prod.snd pass_7_c3
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_7 M_7_gt 2500 7502 18964531746881900552798120312732568056021347166728440744743267152186552959280561969575643984127528383183146461 (by omega)
    (by rw [show 7502 - 1 = 7501 by rfl]; exact fac_7_3.symm)
  rw [show 7502 - 1 + 2500 = 10001 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_7_5 : (12501).factorial % M_7 = 14875512753898864353083649256544764659486382020636688091677428930080426648281372423600674395106234420159572619 := by
  have h := congrArg Prod.snd pass_7_c4
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_7 M_7_gt 2500 10002 29718108971651283490068616335234262510959703684645100668617204590285182250267229957074600154016753045216486192 (by omega)
    (by rw [show 10002 - 1 = 10001 by rfl]; exact fac_7_4.symm)
  rw [show 10002 - 1 + 2500 = 12501 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_7_6 : (15001).factorial % M_7 = 29938797285915773122285478034783047821344899379220109225049850849663031627357016690398800797291333942257786172 := by
  have h := congrArg Prod.snd pass_7_c5
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_7 M_7_gt 2500 12502 14875512753898864353083649256544764659486382020636688091677428930080426648281372423600674395106234420159572619 (by omega)
    (by rw [show 12502 - 1 = 12501 by rfl]; exact fac_7_5.symm)
  rw [show 12502 - 1 + 2500 = 15001 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_7_7 : (17501).factorial % M_7 = 25523441188276091295134119594302700043946927246192623898748768427952571280873403002618926573215088648286650243 := by
  have h := congrArg Prod.snd pass_7_c6
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_7 M_7_gt 2500 15002 29938797285915773122285478034783047821344899379220109225049850849663031627357016690398800797291333942257786172 (by omega)
    (by rw [show 15002 - 1 = 15001 by rfl]; exact fac_7_6.symm)
  rw [show 15002 - 1 + 2500 = 17501 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_7_8 : (20001).factorial % M_7 = 19196561808059396707612975080027755961048132004187229722169059411004094919869239286902788653819285651726936968 := by
  have h := congrArg Prod.snd pass_7_c7
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_7 M_7_gt 2500 17502 25523441188276091295134119594302700043946927246192623898748768427952571280873403002618926573215088648286650243 (by omega)
    (by rw [show 17502 - 1 = 17501 by rfl]; exact fac_7_7.symm)
  rw [show 17502 - 1 + 2500 = 20001 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_7_9 : (22501).factorial % M_7 = 37964206546434980676498795459233491252107067859719873930917798974008969743127783103531091393589146821299142618 := by
  have h := congrArg Prod.snd pass_7_c8
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_7 M_7_gt 2500 20002 19196561808059396707612975080027755961048132004187229722169059411004094919869239286902788653819285651726936968 (by omega)
    (by rw [show 20002 - 1 = 20001 by rfl]; exact fac_7_8.symm)
  rw [show 20002 - 1 + 2500 = 22501 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_7_10 : (25001).factorial % M_7 = 28777350818130637354963617642008289277850905573760456404520747316958815247546250648505539584397204832716275155 := by
  have h := congrArg Prod.snd pass_7_c9
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_7 M_7_gt 2500 22502 37964206546434980676498795459233491252107067859719873930917798974008969743127783103531091393589146821299142618 (by omega)
    (by rw [show 22502 - 1 = 22501 by rfl]; exact fac_7_9.symm)
  rw [show 22502 - 1 + 2500 = 25001 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_7_11 : (27501).factorial % M_7 = 32809417184034312796756532860828994245932093339497246138759322876683042119446299736286858169873564960006680723 := by
  have h := congrArg Prod.snd pass_7_c10
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_7 M_7_gt 2500 25002 28777350818130637354963617642008289277850905573760456404520747316958815247546250648505539584397204832716275155 (by omega)
    (by rw [show 25002 - 1 = 25001 by rfl]; exact fac_7_10.symm)
  rw [show 25002 - 1 + 2500 = 27501 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_7_12 : (30001).factorial % M_7 = 27690598214187737226391149895120931385943273774278702434201696088691832570981683225286667182123253704021015968 := by
  have h := congrArg Prod.snd pass_7_c11
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_7 M_7_gt 2500 27502 32809417184034312796756532860828994245932093339497246138759322876683042119446299736286858169873564960006680723 (by omega)
    (by rw [show 27502 - 1 = 27501 by rfl]; exact fac_7_11.symm)
  rw [show 27502 - 1 + 2500 = 30001 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_7_13 : (32501).factorial % M_7 = 12168037108484799518190331163218026872556879096771731794534240116094276134970978453997619674724387425607639133 := by
  have h := congrArg Prod.snd pass_7_c12
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_7 M_7_gt 2500 30002 27690598214187737226391149895120931385943273774278702434201696088691832570981683225286667182123253704021015968 (by omega)
    (by rw [show 30002 - 1 = 30001 by rfl]; exact fac_7_12.symm)
  rw [show 30002 - 1 + 2500 = 32501 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_7_14 : (35001).factorial % M_7 = 33877902269796135908533940336575066465809123431336324272177803109915734264992270135612826593654879994261107627 := by
  have h := congrArg Prod.snd pass_7_c13
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_7 M_7_gt 2500 32502 12168037108484799518190331163218026872556879096771731794534240116094276134970978453997619674724387425607639133 (by omega)
    (by rw [show 32502 - 1 = 32501 by rfl]; exact fac_7_13.symm)
  rw [show 32502 - 1 + 2500 = 35001 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_7_15 : (37501).factorial % M_7 = 6340921260269835633023708248284033378468334753292837554310336950134440244642084397685581991360336286279696649 := by
  have h := congrArg Prod.snd pass_7_c14
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_7 M_7_gt 2500 35002 33877902269796135908533940336575066465809123431336324272177803109915734264992270135612826593654879994261107627 (by omega)
    (by rw [show 35002 - 1 = 35001 by rfl]; exact fac_7_14.symm)
  rw [show 35002 - 1 + 2500 = 37501 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_7_16 : (40001).factorial % M_7 = 6909406988825825277343916466503525025282163827562451949247454557203467649304736085950360714010927532702828997 := by
  have h := congrArg Prod.snd pass_7_c15
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_7 M_7_gt 2500 37502 6340921260269835633023708248284033378468334753292837554310336950134440244642084397685581991360336286279696649 (by omega)
    (by rw [show 37502 - 1 = 37501 by rfl]; exact fac_7_15.symm)
  rw [show 37502 - 1 + 2500 = 40001 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_7_17 : (42501).factorial % M_7 = 7440825172154296162605157620113178941717152009552882069812991862244748178913263173713902494844325213378783915 := by
  have h := congrArg Prod.snd pass_7_c16
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_7 M_7_gt 2500 40002 6909406988825825277343916466503525025282163827562451949247454557203467649304736085950360714010927532702828997 (by omega)
    (by rw [show 40002 - 1 = 40001 by rfl]; exact fac_7_16.symm)
  rw [show 40002 - 1 + 2500 = 42501 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_7_18 : (45001).factorial % M_7 = 24423815165667891339600900121738148631990827763604479142645983675414860051707420332285660750261474050966902472 := by
  have h := congrArg Prod.snd pass_7_c17
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_7 M_7_gt 2500 42502 7440825172154296162605157620113178941717152009552882069812991862244748178913263173713902494844325213378783915 (by omega)
    (by rw [show 42502 - 1 = 42501 by rfl]; exact fac_7_17.symm)
  rw [show 42502 - 1 + 2500 = 45001 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_7_19 : (47501).factorial % M_7 = 23562119765064674651073537590708282668732962037731445841498065593007975207386381952254004794784347484037796633 := by
  have h := congrArg Prod.snd pass_7_c18
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_7 M_7_gt 2500 45002 24423815165667891339600900121738148631990827763604479142645983675414860051707420332285660750261474050966902472 (by omega)
    (by rw [show 45002 - 1 = 45001 by rfl]; exact fac_7_18.symm)
  rw [show 45002 - 1 + 2500 = 47501 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_7_20 : (50001).factorial % M_7 = 30905708321807997566334449184799958032349504160573158892689875684575437325033107139842934856614531909139897139 := by
  have h := congrArg Prod.snd pass_7_c19
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_7 M_7_gt 2500 47502 23562119765064674651073537590708282668732962037731445841498065593007975207386381952254004794784347484037796633 (by omega)
    (by rw [show 47502 - 1 = 47501 by rfl]; exact fac_7_19.symm)
  rw [show 47502 - 1 + 2500 = 50001 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_7_21 : (52501).factorial % M_7 = 16075527260540815116363573035214580696368055527497079042636678767095095731757911221663115386890366593693610503 := by
  have h := congrArg Prod.snd pass_7_c20
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_7 M_7_gt 2500 50002 30905708321807997566334449184799958032349504160573158892689875684575437325033107139842934856614531909139897139 (by omega)
    (by rw [show 50002 - 1 = 50001 by rfl]; exact fac_7_20.symm)
  rw [show 50002 - 1 + 2500 = 52501 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_7_22 : (55001).factorial % M_7 = 8532920852110937044499919705465378340463727602664073692729143750442492361217578945254123359538234264595080461 := by
  have h := congrArg Prod.snd pass_7_c21
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_7 M_7_gt 2500 52502 16075527260540815116363573035214580696368055527497079042636678767095095731757911221663115386890366593693610503 (by omega)
    (by rw [show 52502 - 1 = 52501 by rfl]; exact fac_7_21.symm)
  rw [show 52502 - 1 + 2500 = 55001 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_7_23 : (57501).factorial % M_7 = 13016878507571651728690879033683157675688448242255549538356176833200352434940084570639702214300467931314761675 := by
  have h := congrArg Prod.snd pass_7_c22
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_7 M_7_gt 2500 55002 8532920852110937044499919705465378340463727602664073692729143750442492361217578945254123359538234264595080461 (by omega)
    (by rw [show 55002 - 1 = 55001 by rfl]; exact fac_7_22.symm)
  rw [show 55002 - 1 + 2500 = 57501 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_7_24 : (60001).factorial % M_7 = 8160480715693108077021283973511757239550849280963379097936334658226924399607633704402363889133370215004017738 := by
  have h := congrArg Prod.snd pass_7_c23
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_7 M_7_gt 2500 57502 13016878507571651728690879033683157675688448242255549538356176833200352434940084570639702214300467931314761675 (by omega)
    (by rw [show 57502 - 1 = 57501 by rfl]; exact fac_7_23.symm)
  rw [show 57502 - 1 + 2500 = 60001 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_7_25 : (62501).factorial % M_7 = 23519001722033735978921193994864716878173703716254888357862826349664676160606602988442662663924885474413827023 := by
  have h := congrArg Prod.snd pass_7_c24
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_7 M_7_gt 2500 60002 8160480715693108077021283973511757239550849280963379097936334658226924399607633704402363889133370215004017738 (by omega)
    (by rw [show 60002 - 1 = 60001 by rfl]; exact fac_7_24.symm)
  rw [show 60002 - 1 + 2500 = 62501 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_7_26 : (65001).factorial % M_7 = 27108732477643573157509670955976956378888582305350555971571783740309629578672714910160768359441959798188725904 := by
  have h := congrArg Prod.snd pass_7_c25
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_7 M_7_gt 2500 62502 23519001722033735978921193994864716878173703716254888357862826349664676160606602988442662663924885474413827023 (by omega)
    (by rw [show 62502 - 1 = 62501 by rfl]; exact fac_7_25.symm)
  rw [show 62502 - 1 + 2500 = 65001 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_7_27 : (67501).factorial % M_7 = 22419457805717753954925289628785187171242561413441724771986518954801876310271759859722498970828390782308490644 := by
  have h := congrArg Prod.snd pass_7_c26
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_7 M_7_gt 2500 65002 27108732477643573157509670955976956378888582305350555971571783740309629578672714910160768359441959798188725904 (by omega)
    (by rw [show 65002 - 1 = 65001 by rfl]; exact fac_7_26.symm)
  rw [show 65002 - 1 + 2500 = 67501 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_7_28 : (70001).factorial % M_7 = 13114927962186313183642064562108894210025842687937514094624872886842659075243032656105930731530180596620624114 := by
  have h := congrArg Prod.snd pass_7_c27
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_7 M_7_gt 2500 67502 22419457805717753954925289628785187171242561413441724771986518954801876310271759859722498970828390782308490644 (by omega)
    (by rw [show 67502 - 1 = 67501 by rfl]; exact fac_7_27.symm)
  rw [show 67502 - 1 + 2500 = 70001 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_7_29 : (72501).factorial % M_7 = 1602442864705596968234801350186275545918524318674139352007399282372378397375726780535628891419250052366535358 := by
  have h := congrArg Prod.snd pass_7_c28
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_7 M_7_gt 2500 70002 13114927962186313183642064562108894210025842687937514094624872886842659075243032656105930731530180596620624114 (by omega)
    (by rw [show 70002 - 1 = 70001 by rfl]; exact fac_7_28.symm)
  rw [show 70002 - 1 + 2500 = 72501 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_7_30 : (75001).factorial % M_7 = 18128730167649089622535840093351289766457744936178280982628256019949952247608037634029975886956117661884833530 := by
  have h := congrArg Prod.snd pass_7_c29
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_7 M_7_gt 2500 72502 1602442864705596968234801350186275545918524318674139352007399282372378397375726780535628891419250052366535358 (by omega)
    (by rw [show 72502 - 1 = 72501 by rfl]; exact fac_7_29.symm)
  rw [show 72502 - 1 + 2500 = 75001 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_7_31 : (77501).factorial % M_7 = 1874813456428553351718312294074166506587315633643306872107077806824165674236233781488713571606879663342355558 := by
  have h := congrArg Prod.snd pass_7_c30
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_7 M_7_gt 2500 75002 18128730167649089622535840093351289766457744936178280982628256019949952247608037634029975886956117661884833530 (by omega)
    (by rw [show 75002 - 1 = 75001 by rfl]; exact fac_7_30.symm)
  rw [show 75002 - 1 + 2500 = 77501 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_7_32 : (80001).factorial % M_7 = 29206548960244520783421146504826181651432181683771892471610269794379254584281152194717878294437895133135072519 := by
  have h := congrArg Prod.snd pass_7_c31
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_7 M_7_gt 2500 77502 1874813456428553351718312294074166506587315633643306872107077806824165674236233781488713571606879663342355558 (by omega)
    (by rw [show 77502 - 1 = 77501 by rfl]; exact fac_7_31.symm)
  rw [show 77502 - 1 + 2500 = 80001 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_7_33 : (82501).factorial % M_7 = 32907314551645993671933303701681374158778146404673257743207581193704268754342960057451222437690629344554157018 := by
  have h := congrArg Prod.snd pass_7_c32
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_7 M_7_gt 2500 80002 29206548960244520783421146504826181651432181683771892471610269794379254584281152194717878294437895133135072519 (by omega)
    (by rw [show 80002 - 1 = 80001 by rfl]; exact fac_7_32.symm)
  rw [show 80002 - 1 + 2500 = 82501 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_7_34 : (85001).factorial % M_7 = 8680316744063438748799597049688362331119556933087002991046455226182803269840186728723064652241601130624469631 := by
  have h := congrArg Prod.snd pass_7_c33
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_7 M_7_gt 2500 82502 32907314551645993671933303701681374158778146404673257743207581193704268754342960057451222437690629344554157018 (by omega)
    (by rw [show 82502 - 1 = 82501 by rfl]; exact fac_7_33.symm)
  rw [show 82502 - 1 + 2500 = 85001 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_7_35 : (87501).factorial % M_7 = 36480278000475968045348398747453620740995943950923724050448126756742080888896684295569379896933221159145171486 := by
  have h := congrArg Prod.snd pass_7_c34
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_7 M_7_gt 2500 85002 8680316744063438748799597049688362331119556933087002991046455226182803269840186728723064652241601130624469631 (by omega)
    (by rw [show 85002 - 1 = 85001 by rfl]; exact fac_7_34.symm)
  rw [show 85002 - 1 + 2500 = 87501 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_7_36 : (90001).factorial % M_7 = 24318166952328091805333919787887493210869182312738924317010534609631614747419072564281778315933527351787701117 := by
  have h := congrArg Prod.snd pass_7_c35
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_7 M_7_gt 2500 87502 36480278000475968045348398747453620740995943950923724050448126756742080888896684295569379896933221159145171486 (by omega)
    (by rw [show 87502 - 1 = 87501 by rfl]; exact fac_7_35.symm)
  rw [show 87502 - 1 + 2500 = 90001 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_7_37 : (92501).factorial % M_7 = 15867484500944535864606929043669952752107019440214651422109831725146579220011949073030184323383794111829915171 := by
  have h := congrArg Prod.snd pass_7_c36
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_7 M_7_gt 2500 90002 24318166952328091805333919787887493210869182312738924317010534609631614747419072564281778315933527351787701117 (by omega)
    (by rw [show 90002 - 1 = 90001 by rfl]; exact fac_7_36.symm)
  rw [show 90002 - 1 + 2500 = 92501 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_7_38 : (95001).factorial % M_7 = 35287494197286777643270794446172493505961075509839677856818094605543470555348589793111269167892826107590939201 := by
  have h := congrArg Prod.snd pass_7_c37
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_7 M_7_gt 2500 92502 15867484500944535864606929043669952752107019440214651422109831725146579220011949073030184323383794111829915171 (by omega)
    (by rw [show 92502 - 1 = 92501 by rfl]; exact fac_7_37.symm)
  rw [show 92502 - 1 + 2500 = 95001 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_7_39 : (97501).factorial % M_7 = 9940352041411109468677106530330693365214923503084862127884967883827470601489367422252228077313463796848743119 := by
  have h := congrArg Prod.snd pass_7_c38
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_7 M_7_gt 2500 95002 35287494197286777643270794446172493505961075509839677856818094605543470555348589793111269167892826107590939201 (by omega)
    (by rw [show 95002 - 1 = 95001 by rfl]; exact fac_7_38.symm)
  rw [show 95002 - 1 + 2500 = 97501 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_7_40 : (100001).factorial % M_7 = 38128787122638329412766729842769586292027817772249172778748935287263771299867527141855557020685721291432400373 := by
  have h := congrArg Prod.snd pass_7_c39
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_7 M_7_gt 2500 97502 9940352041411109468677106530330693365214923503084862127884967883827470601489367422252228077313463796848743119 (by omega)
    (by rw [show 97502 - 1 = 97501 by rfl]; exact fac_7_39.symm)
  rw [show 97502 - 1 + 2500 = 100001 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_7_41 : (102501).factorial % M_7 = 16691795451828525096009633365841041306396924117588028727991475461222108547234817801734764454878174647655149183 := by
  have h := congrArg Prod.snd pass_7_c40
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_7 M_7_gt 2500 100002 38128787122638329412766729842769586292027817772249172778748935287263771299867527141855557020685721291432400373 (by omega)
    (by rw [show 100002 - 1 = 100001 by rfl]; exact fac_7_40.symm)
  rw [show 100002 - 1 + 2500 = 102501 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_7_42 : (105001).factorial % M_7 = 1222609162482962623076345365176419409899621395629831215957224865384080202633104732033542777208553064148309724 := by
  have h := congrArg Prod.snd pass_7_c41
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_7 M_7_gt 2500 102502 16691795451828525096009633365841041306396924117588028727991475461222108547234817801734764454878174647655149183 (by omega)
    (by rw [show 102502 - 1 = 102501 by rfl]; exact fac_7_41.symm)
  rw [show 102502 - 1 + 2500 = 105001 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_7_43 : (107501).factorial % M_7 = 29645046201678614100250048828734263828369324008454009893150225464908242553597437730569360821602437668725486035 := by
  have h := congrArg Prod.snd pass_7_c42
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_7 M_7_gt 2500 105002 1222609162482962623076345365176419409899621395629831215957224865384080202633104732033542777208553064148309724 (by omega)
    (by rw [show 105002 - 1 = 105001 by rfl]; exact fac_7_42.symm)
  rw [show 105002 - 1 + 2500 = 107501 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_7_44 : (110001).factorial % M_7 = 14023478300504315228107476716556343167127380547755676798423754194153268770024735304270574275054697638257667026 := by
  have h := congrArg Prod.snd pass_7_c43
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_7 M_7_gt 2500 107502 29645046201678614100250048828734263828369324008454009893150225464908242553597437730569360821602437668725486035 (by omega)
    (by rw [show 107502 - 1 = 107501 by rfl]; exact fac_7_43.symm)
  rw [show 107502 - 1 + 2500 = 110001 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_7_45 : (112501).factorial % M_7 = 33318112155650256784806966570786399759132158601615842797668219159355002710906690142233864900362712556452717705 := by
  have h := congrArg Prod.snd pass_7_c44
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_7 M_7_gt 2500 110002 14023478300504315228107476716556343167127380547755676798423754194153268770024735304270574275054697638257667026 (by omega)
    (by rw [show 110002 - 1 = 110001 by rfl]; exact fac_7_44.symm)
  rw [show 110002 - 1 + 2500 = 112501 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_7_46 : (115001).factorial % M_7 = 23889032800961726634623777669328223659680895925254485981098249847156300266288450265302311462769534244660682608 := by
  have h := congrArg Prod.snd pass_7_c45
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_7 M_7_gt 2500 112502 33318112155650256784806966570786399759132158601615842797668219159355002710906690142233864900362712556452717705 (by omega)
    (by rw [show 112502 - 1 = 112501 by rfl]; exact fac_7_45.symm)
  rw [show 112502 - 1 + 2500 = 115001 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_7_47 : (117501).factorial % M_7 = 23002510397467296469691730093208618547317948861784289667135437193400729485051190234487256674610844072471512199 := by
  have h := congrArg Prod.snd pass_7_c46
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_7 M_7_gt 2500 115002 23889032800961726634623777669328223659680895925254485981098249847156300266288450265302311462769534244660682608 (by omega)
    (by rw [show 115002 - 1 = 115001 by rfl]; exact fac_7_46.symm)
  rw [show 115002 - 1 + 2500 = 117501 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_7_48 : (120001).factorial % M_7 = 12998027456483762561051241960403548988969721807179902985894792670739895679356578778352384842399428678649373920 := by
  have h := congrArg Prod.snd pass_7_c47
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_7 M_7_gt 2500 117502 23002510397467296469691730093208618547317948861784289667135437193400729485051190234487256674610844072471512199 (by omega)
    (by rw [show 117502 - 1 = 117501 by rfl]; exact fac_7_47.symm)
  rw [show 117502 - 1 + 2500 = 120001 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_7_49 : (122501).factorial % M_7 = 14217716689140508342939168991364705455792589687838939719179046889994476887790990658532130815142010499969002221 := by
  have h := congrArg Prod.snd pass_7_c48
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_7 M_7_gt 2500 120002 12998027456483762561051241960403548988969721807179902985894792670739895679356578778352384842399428678649373920 (by omega)
    (by rw [show 120002 - 1 = 120001 by rfl]; exact fac_7_48.symm)
  rw [show 120002 - 1 + 2500 = 122501 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_7_50 : (125001).factorial % M_7 = 1903949419262343047413838976747480261308268398448461836322099924537459978061529566868097786731711459663675677 := by
  have h := congrArg Prod.snd pass_7_c49
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_7 M_7_gt 2500 122502 14217716689140508342939168991364705455792589687838939719179046889994476887790990658532130815142010499969002221 (by omega)
    (by rw [show 122502 - 1 = 122501 by rfl]; exact fac_7_49.symm)
  rw [show 122502 - 1 + 2500 = 125001 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_7_51 : (127501).factorial % M_7 = 5384761778198061322705133198462364598015865305067582778991046402219588169119176137352526897547021287957958169 := by
  have h := congrArg Prod.snd pass_7_c50
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_7 M_7_gt 2500 125002 1903949419262343047413838976747480261308268398448461836322099924537459978061529566868097786731711459663675677 (by omega)
    (by rw [show 125002 - 1 = 125001 by rfl]; exact fac_7_50.symm)
  rw [show 125002 - 1 + 2500 = 127501 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_7_52 : (130001).factorial % M_7 = 4193481633098007830027600615178574470876832885009068981056681286544964328980763249310751058656601459469655067 := by
  have h := congrArg Prod.snd pass_7_c51
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_7 M_7_gt 2500 127502 5384761778198061322705133198462364598015865305067582778991046402219588169119176137352526897547021287957958169 (by omega)
    (by rw [show 127502 - 1 = 127501 by rfl]; exact fac_7_51.symm)
  rw [show 127502 - 1 + 2500 = 130001 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_7_53 : (132501).factorial % M_7 = 20268974253344826775924589217179042718346685371994234884637594002984580766386517731965645491648891914148194053 := by
  have h := congrArg Prod.snd pass_7_c52
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_7 M_7_gt 2500 130002 4193481633098007830027600615178574470876832885009068981056681286544964328980763249310751058656601459469655067 (by omega)
    (by rw [show 130002 - 1 = 130001 by rfl]; exact fac_7_52.symm)
  rw [show 130002 - 1 + 2500 = 132501 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_7_54 : (135001).factorial % M_7 = 22459960450666411642752555115364065783590910394645600011688585055274628035348812040988199494970217187991851627 := by
  have h := congrArg Prod.snd pass_7_c53
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_7 M_7_gt 2500 132502 20268974253344826775924589217179042718346685371994234884637594002984580766386517731965645491648891914148194053 (by omega)
    (by rw [show 132502 - 1 = 132501 by rfl]; exact fac_7_53.symm)
  rw [show 132502 - 1 + 2500 = 135001 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_7_55 : (137501).factorial % M_7 = 3670843724241104850003889080708266353207550151688469324834195912337837937253249951525079140545983497827590069 := by
  have h := congrArg Prod.snd pass_7_c54
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_7 M_7_gt 2500 135002 22459960450666411642752555115364065783590910394645600011688585055274628035348812040988199494970217187991851627 (by omega)
    (by rw [show 135002 - 1 = 135001 by rfl]; exact fac_7_54.symm)
  rw [show 135002 - 1 + 2500 = 137501 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_7_56 : (140001).factorial % M_7 = 9058271886084702553393312036200088149600129733639152200350947473208695635755653095670784151643077414432863582 := by
  have h := congrArg Prod.snd pass_7_c55
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_7 M_7_gt 2500 137502 3670843724241104850003889080708266353207550151688469324834195912337837937253249951525079140545983497827590069 (by omega)
    (by rw [show 137502 - 1 = 137501 by rfl]; exact fac_7_55.symm)
  rw [show 137502 - 1 + 2500 = 140001 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_7_57 : (142501).factorial % M_7 = 25721865097976569296912582091494557881532413707073334153346021845860370482985217304824132709874824021682581618 := by
  have h := congrArg Prod.snd pass_7_c56
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_7 M_7_gt 2500 140002 9058271886084702553393312036200088149600129733639152200350947473208695635755653095670784151643077414432863582 (by omega)
    (by rw [show 140002 - 1 = 140001 by rfl]; exact fac_7_56.symm)
  rw [show 140002 - 1 + 2500 = 142501 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_7_58 : (145001).factorial % M_7 = 31042575751502115602391425610065616240142245715325027453742377147021091634833162968550278288383312597306562851 := by
  have h := congrArg Prod.snd pass_7_c57
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_7 M_7_gt 2500 142502 25721865097976569296912582091494557881532413707073334153346021845860370482985217304824132709874824021682581618 (by omega)
    (by rw [show 142502 - 1 = 142501 by rfl]; exact fac_7_57.symm)
  rw [show 142502 - 1 + 2500 = 145001 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_7_59 : (147501).factorial % M_7 = 32654827012293067170917333011837408450814737128437481179236620396228298815985788082936770050921410803558131001 := by
  have h := congrArg Prod.snd pass_7_c58
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_7 M_7_gt 2500 145002 31042575751502115602391425610065616240142245715325027453742377147021091634833162968550278288383312597306562851 (by omega)
    (by rw [show 145002 - 1 = 145001 by rfl]; exact fac_7_58.symm)
  rw [show 145002 - 1 + 2500 = 147501 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_7_60 : (150001).factorial % M_7 = 30691897645357849238398772635014066216864459514750126768077075848309071334946710994984366754175927826022648467 := by
  have h := congrArg Prod.snd pass_7_c59
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_7 M_7_gt 2500 147502 32654827012293067170917333011837408450814737128437481179236620396228298815985788082936770050921410803558131001 (by omega)
    (by rw [show 147502 - 1 = 147501 by rfl]; exact fac_7_59.symm)
  rw [show 147502 - 1 + 2500 = 150001 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_7_61 : (152501).factorial % M_7 = 23691119058741092373288771843463575008735876716532831043662679494192598887096217648576990432592989614998535 := by
  have h := congrArg Prod.snd pass_7_c60
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_7 M_7_gt 2500 150002 30691897645357849238398772635014066216864459514750126768077075848309071334946710994984366754175927826022648467 (by omega)
    (by rw [show 150002 - 1 = 150001 by rfl]; exact fac_7_60.symm)
  rw [show 150002 - 1 + 2500 = 152501 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_7_62 : (155001).factorial % M_7 = 36281132911483920505901986959689960666925165195337900509119347592891275598648931279811026070402299484808056349 := by
  have h := congrArg Prod.snd pass_7_c61
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_7 M_7_gt 2500 152502 23691119058741092373288771843463575008735876716532831043662679494192598887096217648576990432592989614998535 (by omega)
    (by rw [show 152502 - 1 = 152501 by rfl]; exact fac_7_61.symm)
  rw [show 152502 - 1 + 2500 = 155001 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_7_63 : (157501).factorial % M_7 = 6815973744390814818116790934284520987737809009777904482129173727900284676366059531287362252565824493957971387 := by
  have h := congrArg Prod.snd pass_7_c62
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_7 M_7_gt 2500 155002 36281132911483920505901986959689960666925165195337900509119347592891275598648931279811026070402299484808056349 (by omega)
    (by rw [show 155002 - 1 = 155001 by rfl]; exact fac_7_62.symm)
  rw [show 155002 - 1 + 2500 = 157501 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_7_64 : (160001).factorial % M_7 = 6306849676704828397385119030610311770742198811064398710265323937435283816671353325962438964543932646414227588 := by
  have h := congrArg Prod.snd pass_7_c63
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_7 M_7_gt 2500 157502 6815973744390814818116790934284520987737809009777904482129173727900284676366059531287362252565824493957971387 (by omega)
    (by rw [show 157502 - 1 = 157501 by rfl]; exact fac_7_63.symm)
  rw [show 157502 - 1 + 2500 = 160001 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_7_65 : (162501).factorial % M_7 = 277692254174582858987533056337571850481087367390194135017214787004058555665319320116214046971987855128573679 := by
  have h := congrArg Prod.snd pass_7_c64
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_7 M_7_gt 2500 160002 6306849676704828397385119030610311770742198811064398710265323937435283816671353325962438964543932646414227588 (by omega)
    (by rw [show 160002 - 1 = 160001 by rfl]; exact fac_7_64.symm)
  rw [show 160002 - 1 + 2500 = 162501 by rfl] at hf
  exact hf.symm.trans h

private lemma solve_k7 {A B : ℕ} (hA2 : 2 ≤ A) (hA_le : A ≤ 165000) (hAB : A ≤ B)
    (hEq : A.factorial = ∏ i ∈ Finset.range 7, (B + 1 + i)) : False := by
  have hmem : A ∈ ([7, 8] : List ℕ) := by
    by_cases h0 : A < 2502
    · have hc := congrArg Prod.fst pass_7_c0
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_7 M_7_gt ps_7 7 ps_7_cov 2500 2 1 [] A B (by omega) (by rw [show 2 - 1 = 1 by rfl]; exact fac_7_0.symm) (by omega) h0 hEq
      simpa [hc] using hm
    by_cases h1 : A < 5002
    · have hc := congrArg Prod.fst pass_7_c1
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_7 M_7_gt ps_7 7 ps_7_cov 2500 2502 21266264909489093254891072397767182655129272558055675680538298357901000332460996184595985429199032302688116434 [] A B (by omega) (by rw [show 2502 - 1 = 2501 by rfl]; exact fac_7_1.symm) (by omega) h1 hEq
      simp [hc] at hm
    by_cases h2 : A < 7502
    · have hc := congrArg Prod.fst pass_7_c2
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_7 M_7_gt ps_7 7 ps_7_cov 2500 5002 5837463908748438464940445477057610459842255023597351928279624846239396386065300978849880364967302006251567391 [] A B (by omega) (by rw [show 5002 - 1 = 5001 by rfl]; exact fac_7_2.symm) (by omega) h2 hEq
      simp [hc] at hm
    by_cases h3 : A < 10002
    · have hc := congrArg Prod.fst pass_7_c3
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_7 M_7_gt ps_7 7 ps_7_cov 2500 7502 18964531746881900552798120312732568056021347166728440744743267152186552959280561969575643984127528383183146461 [] A B (by omega) (by rw [show 7502 - 1 = 7501 by rfl]; exact fac_7_3.symm) (by omega) h3 hEq
      simp [hc] at hm
    by_cases h4 : A < 12502
    · have hc := congrArg Prod.fst pass_7_c4
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_7 M_7_gt ps_7 7 ps_7_cov 2500 10002 29718108971651283490068616335234262510959703684645100668617204590285182250267229957074600154016753045216486192 [] A B (by omega) (by rw [show 10002 - 1 = 10001 by rfl]; exact fac_7_4.symm) (by omega) h4 hEq
      simp [hc] at hm
    by_cases h5 : A < 15002
    · have hc := congrArg Prod.fst pass_7_c5
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_7 M_7_gt ps_7 7 ps_7_cov 2500 12502 14875512753898864353083649256544764659486382020636688091677428930080426648281372423600674395106234420159572619 [] A B (by omega) (by rw [show 12502 - 1 = 12501 by rfl]; exact fac_7_5.symm) (by omega) h5 hEq
      simp [hc] at hm
    by_cases h6 : A < 17502
    · have hc := congrArg Prod.fst pass_7_c6
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_7 M_7_gt ps_7 7 ps_7_cov 2500 15002 29938797285915773122285478034783047821344899379220109225049850849663031627357016690398800797291333942257786172 [] A B (by omega) (by rw [show 15002 - 1 = 15001 by rfl]; exact fac_7_6.symm) (by omega) h6 hEq
      simp [hc] at hm
    by_cases h7 : A < 20002
    · have hc := congrArg Prod.fst pass_7_c7
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_7 M_7_gt ps_7 7 ps_7_cov 2500 17502 25523441188276091295134119594302700043946927246192623898748768427952571280873403002618926573215088648286650243 [] A B (by omega) (by rw [show 17502 - 1 = 17501 by rfl]; exact fac_7_7.symm) (by omega) h7 hEq
      simp [hc] at hm
    by_cases h8 : A < 22502
    · have hc := congrArg Prod.fst pass_7_c8
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_7 M_7_gt ps_7 7 ps_7_cov 2500 20002 19196561808059396707612975080027755961048132004187229722169059411004094919869239286902788653819285651726936968 [] A B (by omega) (by rw [show 20002 - 1 = 20001 by rfl]; exact fac_7_8.symm) (by omega) h8 hEq
      simp [hc] at hm
    by_cases h9 : A < 25002
    · have hc := congrArg Prod.fst pass_7_c9
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_7 M_7_gt ps_7 7 ps_7_cov 2500 22502 37964206546434980676498795459233491252107067859719873930917798974008969743127783103531091393589146821299142618 [] A B (by omega) (by rw [show 22502 - 1 = 22501 by rfl]; exact fac_7_9.symm) (by omega) h9 hEq
      simp [hc] at hm
    by_cases h10 : A < 27502
    · have hc := congrArg Prod.fst pass_7_c10
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_7 M_7_gt ps_7 7 ps_7_cov 2500 25002 28777350818130637354963617642008289277850905573760456404520747316958815247546250648505539584397204832716275155 [] A B (by omega) (by rw [show 25002 - 1 = 25001 by rfl]; exact fac_7_10.symm) (by omega) h10 hEq
      simp [hc] at hm
    by_cases h11 : A < 30002
    · have hc := congrArg Prod.fst pass_7_c11
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_7 M_7_gt ps_7 7 ps_7_cov 2500 27502 32809417184034312796756532860828994245932093339497246138759322876683042119446299736286858169873564960006680723 [] A B (by omega) (by rw [show 27502 - 1 = 27501 by rfl]; exact fac_7_11.symm) (by omega) h11 hEq
      simp [hc] at hm
    by_cases h12 : A < 32502
    · have hc := congrArg Prod.fst pass_7_c12
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_7 M_7_gt ps_7 7 ps_7_cov 2500 30002 27690598214187737226391149895120931385943273774278702434201696088691832570981683225286667182123253704021015968 [] A B (by omega) (by rw [show 30002 - 1 = 30001 by rfl]; exact fac_7_12.symm) (by omega) h12 hEq
      simp [hc] at hm
    by_cases h13 : A < 35002
    · have hc := congrArg Prod.fst pass_7_c13
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_7 M_7_gt ps_7 7 ps_7_cov 2500 32502 12168037108484799518190331163218026872556879096771731794534240116094276134970978453997619674724387425607639133 [] A B (by omega) (by rw [show 32502 - 1 = 32501 by rfl]; exact fac_7_13.symm) (by omega) h13 hEq
      simp [hc] at hm
    by_cases h14 : A < 37502
    · have hc := congrArg Prod.fst pass_7_c14
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_7 M_7_gt ps_7 7 ps_7_cov 2500 35002 33877902269796135908533940336575066465809123431336324272177803109915734264992270135612826593654879994261107627 [] A B (by omega) (by rw [show 35002 - 1 = 35001 by rfl]; exact fac_7_14.symm) (by omega) h14 hEq
      simp [hc] at hm
    by_cases h15 : A < 40002
    · have hc := congrArg Prod.fst pass_7_c15
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_7 M_7_gt ps_7 7 ps_7_cov 2500 37502 6340921260269835633023708248284033378468334753292837554310336950134440244642084397685581991360336286279696649 [] A B (by omega) (by rw [show 37502 - 1 = 37501 by rfl]; exact fac_7_15.symm) (by omega) h15 hEq
      simp [hc] at hm
    by_cases h16 : A < 42502
    · have hc := congrArg Prod.fst pass_7_c16
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_7 M_7_gt ps_7 7 ps_7_cov 2500 40002 6909406988825825277343916466503525025282163827562451949247454557203467649304736085950360714010927532702828997 [] A B (by omega) (by rw [show 40002 - 1 = 40001 by rfl]; exact fac_7_16.symm) (by omega) h16 hEq
      simp [hc] at hm
    by_cases h17 : A < 45002
    · have hc := congrArg Prod.fst pass_7_c17
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_7 M_7_gt ps_7 7 ps_7_cov 2500 42502 7440825172154296162605157620113178941717152009552882069812991862244748178913263173713902494844325213378783915 [] A B (by omega) (by rw [show 42502 - 1 = 42501 by rfl]; exact fac_7_17.symm) (by omega) h17 hEq
      simp [hc] at hm
    by_cases h18 : A < 47502
    · have hc := congrArg Prod.fst pass_7_c18
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_7 M_7_gt ps_7 7 ps_7_cov 2500 45002 24423815165667891339600900121738148631990827763604479142645983675414860051707420332285660750261474050966902472 [] A B (by omega) (by rw [show 45002 - 1 = 45001 by rfl]; exact fac_7_18.symm) (by omega) h18 hEq
      simp [hc] at hm
    by_cases h19 : A < 50002
    · have hc := congrArg Prod.fst pass_7_c19
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_7 M_7_gt ps_7 7 ps_7_cov 2500 47502 23562119765064674651073537590708282668732962037731445841498065593007975207386381952254004794784347484037796633 [] A B (by omega) (by rw [show 47502 - 1 = 47501 by rfl]; exact fac_7_19.symm) (by omega) h19 hEq
      simp [hc] at hm
    by_cases h20 : A < 52502
    · have hc := congrArg Prod.fst pass_7_c20
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_7 M_7_gt ps_7 7 ps_7_cov 2500 50002 30905708321807997566334449184799958032349504160573158892689875684575437325033107139842934856614531909139897139 [] A B (by omega) (by rw [show 50002 - 1 = 50001 by rfl]; exact fac_7_20.symm) (by omega) h20 hEq
      simp [hc] at hm
    by_cases h21 : A < 55002
    · have hc := congrArg Prod.fst pass_7_c21
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_7 M_7_gt ps_7 7 ps_7_cov 2500 52502 16075527260540815116363573035214580696368055527497079042636678767095095731757911221663115386890366593693610503 [] A B (by omega) (by rw [show 52502 - 1 = 52501 by rfl]; exact fac_7_21.symm) (by omega) h21 hEq
      simp [hc] at hm
    by_cases h22 : A < 57502
    · have hc := congrArg Prod.fst pass_7_c22
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_7 M_7_gt ps_7 7 ps_7_cov 2500 55002 8532920852110937044499919705465378340463727602664073692729143750442492361217578945254123359538234264595080461 [] A B (by omega) (by rw [show 55002 - 1 = 55001 by rfl]; exact fac_7_22.symm) (by omega) h22 hEq
      simp [hc] at hm
    by_cases h23 : A < 60002
    · have hc := congrArg Prod.fst pass_7_c23
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_7 M_7_gt ps_7 7 ps_7_cov 2500 57502 13016878507571651728690879033683157675688448242255549538356176833200352434940084570639702214300467931314761675 [] A B (by omega) (by rw [show 57502 - 1 = 57501 by rfl]; exact fac_7_23.symm) (by omega) h23 hEq
      simp [hc] at hm
    by_cases h24 : A < 62502
    · have hc := congrArg Prod.fst pass_7_c24
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_7 M_7_gt ps_7 7 ps_7_cov 2500 60002 8160480715693108077021283973511757239550849280963379097936334658226924399607633704402363889133370215004017738 [] A B (by omega) (by rw [show 60002 - 1 = 60001 by rfl]; exact fac_7_24.symm) (by omega) h24 hEq
      simp [hc] at hm
    by_cases h25 : A < 65002
    · have hc := congrArg Prod.fst pass_7_c25
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_7 M_7_gt ps_7 7 ps_7_cov 2500 62502 23519001722033735978921193994864716878173703716254888357862826349664676160606602988442662663924885474413827023 [] A B (by omega) (by rw [show 62502 - 1 = 62501 by rfl]; exact fac_7_25.symm) (by omega) h25 hEq
      simp [hc] at hm
    by_cases h26 : A < 67502
    · have hc := congrArg Prod.fst pass_7_c26
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_7 M_7_gt ps_7 7 ps_7_cov 2500 65002 27108732477643573157509670955976956378888582305350555971571783740309629578672714910160768359441959798188725904 [] A B (by omega) (by rw [show 65002 - 1 = 65001 by rfl]; exact fac_7_26.symm) (by omega) h26 hEq
      simp [hc] at hm
    by_cases h27 : A < 70002
    · have hc := congrArg Prod.fst pass_7_c27
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_7 M_7_gt ps_7 7 ps_7_cov 2500 67502 22419457805717753954925289628785187171242561413441724771986518954801876310271759859722498970828390782308490644 [] A B (by omega) (by rw [show 67502 - 1 = 67501 by rfl]; exact fac_7_27.symm) (by omega) h27 hEq
      simp [hc] at hm
    by_cases h28 : A < 72502
    · have hc := congrArg Prod.fst pass_7_c28
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_7 M_7_gt ps_7 7 ps_7_cov 2500 70002 13114927962186313183642064562108894210025842687937514094624872886842659075243032656105930731530180596620624114 [] A B (by omega) (by rw [show 70002 - 1 = 70001 by rfl]; exact fac_7_28.symm) (by omega) h28 hEq
      simp [hc] at hm
    by_cases h29 : A < 75002
    · have hc := congrArg Prod.fst pass_7_c29
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_7 M_7_gt ps_7 7 ps_7_cov 2500 72502 1602442864705596968234801350186275545918524318674139352007399282372378397375726780535628891419250052366535358 [] A B (by omega) (by rw [show 72502 - 1 = 72501 by rfl]; exact fac_7_29.symm) (by omega) h29 hEq
      simp [hc] at hm
    by_cases h30 : A < 77502
    · have hc := congrArg Prod.fst pass_7_c30
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_7 M_7_gt ps_7 7 ps_7_cov 2500 75002 18128730167649089622535840093351289766457744936178280982628256019949952247608037634029975886956117661884833530 [] A B (by omega) (by rw [show 75002 - 1 = 75001 by rfl]; exact fac_7_30.symm) (by omega) h30 hEq
      simp [hc] at hm
    by_cases h31 : A < 80002
    · have hc := congrArg Prod.fst pass_7_c31
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_7 M_7_gt ps_7 7 ps_7_cov 2500 77502 1874813456428553351718312294074166506587315633643306872107077806824165674236233781488713571606879663342355558 [] A B (by omega) (by rw [show 77502 - 1 = 77501 by rfl]; exact fac_7_31.symm) (by omega) h31 hEq
      simp [hc] at hm
    by_cases h32 : A < 82502
    · have hc := congrArg Prod.fst pass_7_c32
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_7 M_7_gt ps_7 7 ps_7_cov 2500 80002 29206548960244520783421146504826181651432181683771892471610269794379254584281152194717878294437895133135072519 [] A B (by omega) (by rw [show 80002 - 1 = 80001 by rfl]; exact fac_7_32.symm) (by omega) h32 hEq
      simp [hc] at hm
    by_cases h33 : A < 85002
    · have hc := congrArg Prod.fst pass_7_c33
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_7 M_7_gt ps_7 7 ps_7_cov 2500 82502 32907314551645993671933303701681374158778146404673257743207581193704268754342960057451222437690629344554157018 [] A B (by omega) (by rw [show 82502 - 1 = 82501 by rfl]; exact fac_7_33.symm) (by omega) h33 hEq
      simp [hc] at hm
    by_cases h34 : A < 87502
    · have hc := congrArg Prod.fst pass_7_c34
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_7 M_7_gt ps_7 7 ps_7_cov 2500 85002 8680316744063438748799597049688362331119556933087002991046455226182803269840186728723064652241601130624469631 [] A B (by omega) (by rw [show 85002 - 1 = 85001 by rfl]; exact fac_7_34.symm) (by omega) h34 hEq
      simp [hc] at hm
    by_cases h35 : A < 90002
    · have hc := congrArg Prod.fst pass_7_c35
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_7 M_7_gt ps_7 7 ps_7_cov 2500 87502 36480278000475968045348398747453620740995943950923724050448126756742080888896684295569379896933221159145171486 [] A B (by omega) (by rw [show 87502 - 1 = 87501 by rfl]; exact fac_7_35.symm) (by omega) h35 hEq
      simp [hc] at hm
    by_cases h36 : A < 92502
    · have hc := congrArg Prod.fst pass_7_c36
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_7 M_7_gt ps_7 7 ps_7_cov 2500 90002 24318166952328091805333919787887493210869182312738924317010534609631614747419072564281778315933527351787701117 [] A B (by omega) (by rw [show 90002 - 1 = 90001 by rfl]; exact fac_7_36.symm) (by omega) h36 hEq
      simp [hc] at hm
    by_cases h37 : A < 95002
    · have hc := congrArg Prod.fst pass_7_c37
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_7 M_7_gt ps_7 7 ps_7_cov 2500 92502 15867484500944535864606929043669952752107019440214651422109831725146579220011949073030184323383794111829915171 [] A B (by omega) (by rw [show 92502 - 1 = 92501 by rfl]; exact fac_7_37.symm) (by omega) h37 hEq
      simp [hc] at hm
    by_cases h38 : A < 97502
    · have hc := congrArg Prod.fst pass_7_c38
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_7 M_7_gt ps_7 7 ps_7_cov 2500 95002 35287494197286777643270794446172493505961075509839677856818094605543470555348589793111269167892826107590939201 [] A B (by omega) (by rw [show 95002 - 1 = 95001 by rfl]; exact fac_7_38.symm) (by omega) h38 hEq
      simp [hc] at hm
    by_cases h39 : A < 100002
    · have hc := congrArg Prod.fst pass_7_c39
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_7 M_7_gt ps_7 7 ps_7_cov 2500 97502 9940352041411109468677106530330693365214923503084862127884967883827470601489367422252228077313463796848743119 [] A B (by omega) (by rw [show 97502 - 1 = 97501 by rfl]; exact fac_7_39.symm) (by omega) h39 hEq
      simp [hc] at hm
    by_cases h40 : A < 102502
    · have hc := congrArg Prod.fst pass_7_c40
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_7 M_7_gt ps_7 7 ps_7_cov 2500 100002 38128787122638329412766729842769586292027817772249172778748935287263771299867527141855557020685721291432400373 [] A B (by omega) (by rw [show 100002 - 1 = 100001 by rfl]; exact fac_7_40.symm) (by omega) h40 hEq
      simp [hc] at hm
    by_cases h41 : A < 105002
    · have hc := congrArg Prod.fst pass_7_c41
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_7 M_7_gt ps_7 7 ps_7_cov 2500 102502 16691795451828525096009633365841041306396924117588028727991475461222108547234817801734764454878174647655149183 [] A B (by omega) (by rw [show 102502 - 1 = 102501 by rfl]; exact fac_7_41.symm) (by omega) h41 hEq
      simp [hc] at hm
    by_cases h42 : A < 107502
    · have hc := congrArg Prod.fst pass_7_c42
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_7 M_7_gt ps_7 7 ps_7_cov 2500 105002 1222609162482962623076345365176419409899621395629831215957224865384080202633104732033542777208553064148309724 [] A B (by omega) (by rw [show 105002 - 1 = 105001 by rfl]; exact fac_7_42.symm) (by omega) h42 hEq
      simp [hc] at hm
    by_cases h43 : A < 110002
    · have hc := congrArg Prod.fst pass_7_c43
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_7 M_7_gt ps_7 7 ps_7_cov 2500 107502 29645046201678614100250048828734263828369324008454009893150225464908242553597437730569360821602437668725486035 [] A B (by omega) (by rw [show 107502 - 1 = 107501 by rfl]; exact fac_7_43.symm) (by omega) h43 hEq
      simp [hc] at hm
    by_cases h44 : A < 112502
    · have hc := congrArg Prod.fst pass_7_c44
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_7 M_7_gt ps_7 7 ps_7_cov 2500 110002 14023478300504315228107476716556343167127380547755676798423754194153268770024735304270574275054697638257667026 [] A B (by omega) (by rw [show 110002 - 1 = 110001 by rfl]; exact fac_7_44.symm) (by omega) h44 hEq
      simp [hc] at hm
    by_cases h45 : A < 115002
    · have hc := congrArg Prod.fst pass_7_c45
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_7 M_7_gt ps_7 7 ps_7_cov 2500 112502 33318112155650256784806966570786399759132158601615842797668219159355002710906690142233864900362712556452717705 [] A B (by omega) (by rw [show 112502 - 1 = 112501 by rfl]; exact fac_7_45.symm) (by omega) h45 hEq
      simp [hc] at hm
    by_cases h46 : A < 117502
    · have hc := congrArg Prod.fst pass_7_c46
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_7 M_7_gt ps_7 7 ps_7_cov 2500 115002 23889032800961726634623777669328223659680895925254485981098249847156300266288450265302311462769534244660682608 [] A B (by omega) (by rw [show 115002 - 1 = 115001 by rfl]; exact fac_7_46.symm) (by omega) h46 hEq
      simp [hc] at hm
    by_cases h47 : A < 120002
    · have hc := congrArg Prod.fst pass_7_c47
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_7 M_7_gt ps_7 7 ps_7_cov 2500 117502 23002510397467296469691730093208618547317948861784289667135437193400729485051190234487256674610844072471512199 [] A B (by omega) (by rw [show 117502 - 1 = 117501 by rfl]; exact fac_7_47.symm) (by omega) h47 hEq
      simp [hc] at hm
    by_cases h48 : A < 122502
    · have hc := congrArg Prod.fst pass_7_c48
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_7 M_7_gt ps_7 7 ps_7_cov 2500 120002 12998027456483762561051241960403548988969721807179902985894792670739895679356578778352384842399428678649373920 [] A B (by omega) (by rw [show 120002 - 1 = 120001 by rfl]; exact fac_7_48.symm) (by omega) h48 hEq
      simp [hc] at hm
    by_cases h49 : A < 125002
    · have hc := congrArg Prod.fst pass_7_c49
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_7 M_7_gt ps_7 7 ps_7_cov 2500 122502 14217716689140508342939168991364705455792589687838939719179046889994476887790990658532130815142010499969002221 [] A B (by omega) (by rw [show 122502 - 1 = 122501 by rfl]; exact fac_7_49.symm) (by omega) h49 hEq
      simp [hc] at hm
    by_cases h50 : A < 127502
    · have hc := congrArg Prod.fst pass_7_c50
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_7 M_7_gt ps_7 7 ps_7_cov 2500 125002 1903949419262343047413838976747480261308268398448461836322099924537459978061529566868097786731711459663675677 [] A B (by omega) (by rw [show 125002 - 1 = 125001 by rfl]; exact fac_7_50.symm) (by omega) h50 hEq
      simp [hc] at hm
    by_cases h51 : A < 130002
    · have hc := congrArg Prod.fst pass_7_c51
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_7 M_7_gt ps_7 7 ps_7_cov 2500 127502 5384761778198061322705133198462364598015865305067582778991046402219588169119176137352526897547021287957958169 [] A B (by omega) (by rw [show 127502 - 1 = 127501 by rfl]; exact fac_7_51.symm) (by omega) h51 hEq
      simp [hc] at hm
    by_cases h52 : A < 132502
    · have hc := congrArg Prod.fst pass_7_c52
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_7 M_7_gt ps_7 7 ps_7_cov 2500 130002 4193481633098007830027600615178574470876832885009068981056681286544964328980763249310751058656601459469655067 [] A B (by omega) (by rw [show 130002 - 1 = 130001 by rfl]; exact fac_7_52.symm) (by omega) h52 hEq
      simp [hc] at hm
    by_cases h53 : A < 135002
    · have hc := congrArg Prod.fst pass_7_c53
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_7 M_7_gt ps_7 7 ps_7_cov 2500 132502 20268974253344826775924589217179042718346685371994234884637594002984580766386517731965645491648891914148194053 [] A B (by omega) (by rw [show 132502 - 1 = 132501 by rfl]; exact fac_7_53.symm) (by omega) h53 hEq
      simp [hc] at hm
    by_cases h54 : A < 137502
    · have hc := congrArg Prod.fst pass_7_c54
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_7 M_7_gt ps_7 7 ps_7_cov 2500 135002 22459960450666411642752555115364065783590910394645600011688585055274628035348812040988199494970217187991851627 [] A B (by omega) (by rw [show 135002 - 1 = 135001 by rfl]; exact fac_7_54.symm) (by omega) h54 hEq
      simp [hc] at hm
    by_cases h55 : A < 140002
    · have hc := congrArg Prod.fst pass_7_c55
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_7 M_7_gt ps_7 7 ps_7_cov 2500 137502 3670843724241104850003889080708266353207550151688469324834195912337837937253249951525079140545983497827590069 [] A B (by omega) (by rw [show 137502 - 1 = 137501 by rfl]; exact fac_7_55.symm) (by omega) h55 hEq
      simp [hc] at hm
    by_cases h56 : A < 142502
    · have hc := congrArg Prod.fst pass_7_c56
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_7 M_7_gt ps_7 7 ps_7_cov 2500 140002 9058271886084702553393312036200088149600129733639152200350947473208695635755653095670784151643077414432863582 [] A B (by omega) (by rw [show 140002 - 1 = 140001 by rfl]; exact fac_7_56.symm) (by omega) h56 hEq
      simp [hc] at hm
    by_cases h57 : A < 145002
    · have hc := congrArg Prod.fst pass_7_c57
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_7 M_7_gt ps_7 7 ps_7_cov 2500 142502 25721865097976569296912582091494557881532413707073334153346021845860370482985217304824132709874824021682581618 [] A B (by omega) (by rw [show 142502 - 1 = 142501 by rfl]; exact fac_7_57.symm) (by omega) h57 hEq
      simp [hc] at hm
    by_cases h58 : A < 147502
    · have hc := congrArg Prod.fst pass_7_c58
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_7 M_7_gt ps_7 7 ps_7_cov 2500 145002 31042575751502115602391425610065616240142245715325027453742377147021091634833162968550278288383312597306562851 [] A B (by omega) (by rw [show 145002 - 1 = 145001 by rfl]; exact fac_7_58.symm) (by omega) h58 hEq
      simp [hc] at hm
    by_cases h59 : A < 150002
    · have hc := congrArg Prod.fst pass_7_c59
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_7 M_7_gt ps_7 7 ps_7_cov 2500 147502 32654827012293067170917333011837408450814737128437481179236620396228298815985788082936770050921410803558131001 [] A B (by omega) (by rw [show 147502 - 1 = 147501 by rfl]; exact fac_7_59.symm) (by omega) h59 hEq
      simp [hc] at hm
    by_cases h60 : A < 152502
    · have hc := congrArg Prod.fst pass_7_c60
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_7 M_7_gt ps_7 7 ps_7_cov 2500 150002 30691897645357849238398772635014066216864459514750126768077075848309071334946710994984366754175927826022648467 [] A B (by omega) (by rw [show 150002 - 1 = 150001 by rfl]; exact fac_7_60.symm) (by omega) h60 hEq
      simp [hc] at hm
    by_cases h61 : A < 155002
    · have hc := congrArg Prod.fst pass_7_c61
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_7 M_7_gt ps_7 7 ps_7_cov 2500 152502 23691119058741092373288771843463575008735876716532831043662679494192598887096217648576990432592989614998535 [] A B (by omega) (by rw [show 152502 - 1 = 152501 by rfl]; exact fac_7_61.symm) (by omega) h61 hEq
      simp [hc] at hm
    by_cases h62 : A < 157502
    · have hc := congrArg Prod.fst pass_7_c62
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_7 M_7_gt ps_7 7 ps_7_cov 2500 155002 36281132911483920505901986959689960666925165195337900509119347592891275598648931279811026070402299484808056349 [] A B (by omega) (by rw [show 155002 - 1 = 155001 by rfl]; exact fac_7_62.symm) (by omega) h62 hEq
      simp [hc] at hm
    by_cases h63 : A < 160002
    · have hc := congrArg Prod.fst pass_7_c63
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_7 M_7_gt ps_7 7 ps_7_cov 2500 157502 6815973744390814818116790934284520987737809009777904482129173727900284676366059531287362252565824493957971387 [] A B (by omega) (by rw [show 157502 - 1 = 157501 by rfl]; exact fac_7_63.symm) (by omega) h63 hEq
      simp [hc] at hm
    by_cases h64 : A < 162502
    · have hc := congrArg Prod.fst pass_7_c64
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_7 M_7_gt ps_7 7 ps_7_cov 2500 160002 6306849676704828397385119030610311770742198811064398710265323937435283816671353325962438964543932646414227588 [] A B (by omega) (by rw [show 160002 - 1 = 160001 by rfl]; exact fac_7_64.symm) (by omega) h64 hEq
      simp [hc] at hm
    have hc := congrArg Prod.fst pass_7_c65
    rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
    have hm := filterLeafPassMulti_mem M_7 M_7_gt ps_7 7 ps_7_cov 2499 162502 277692254174582858987533056337571850481087367390194135017214787004058555665319320116214046971987855128573679 [] A B (by omega) (by rw [show 162502 - 1 = 162501 by rfl]; exact fac_7_65.symm) (by omega) (by omega) hEq
    simp [hc] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  have hlt : A.factorial < ∏ i ∈ Finset.range 7, (A + 1 + i) := by rcases hmem with rfl | rfl <;> decide
  have hge : ∏ i ∈ Finset.range 7, (A + 1 + i) ≤ A.factorial := by
    rw [hEq]
    exact Finset.prod_le_prod' fun i _ => by omega
  omega

private lemma cov_10_00 : allCover leaf_10_00 10 165089 6 165089 0 = true := by
  have hcov : allCoverEven leaf_10_00 10 165089 6 82540 0 = true := by
    have h0 := leaf_10_00_c0
    have h1 : allCoverEven leaf_10_00 10 165089 6 12000 0 = true := by rw [show 12000 = 6000 + 6000 by rfl, allCoverEven_add]; simp [h0, leaf_10_00_c1]
    have h2 : allCoverEven leaf_10_00 10 165089 6 18000 0 = true := by rw [show 18000 = 12000 + 6000 by rfl, allCoverEven_add]; simp [h1, leaf_10_00_c2]
    have h3 : allCoverEven leaf_10_00 10 165089 6 24000 0 = true := by rw [show 24000 = 18000 + 6000 by rfl, allCoverEven_add]; simp [h2, leaf_10_00_c3]
    have h4 : allCoverEven leaf_10_00 10 165089 6 30000 0 = true := by rw [show 30000 = 24000 + 6000 by rfl, allCoverEven_add]; simp [h3, leaf_10_00_c4]
    have h5 : allCoverEven leaf_10_00 10 165089 6 36000 0 = true := by rw [show 36000 = 30000 + 6000 by rfl, allCoverEven_add]; simp [h4, leaf_10_00_c5]
    have h6 : allCoverEven leaf_10_00 10 165089 6 42000 0 = true := by rw [show 42000 = 36000 + 6000 by rfl, allCoverEven_add]; simp [h5, leaf_10_00_c6]
    have h7 : allCoverEven leaf_10_00 10 165089 6 48000 0 = true := by rw [show 48000 = 42000 + 6000 by rfl, allCoverEven_add]; simp [h6, leaf_10_00_c7]
    have h8 : allCoverEven leaf_10_00 10 165089 6 54000 0 = true := by rw [show 54000 = 48000 + 6000 by rfl, allCoverEven_add]; simp [h7, leaf_10_00_c8]
    have h9 : allCoverEven leaf_10_00 10 165089 6 60000 0 = true := by rw [show 60000 = 54000 + 6000 by rfl, allCoverEven_add]; simp [h8, leaf_10_00_c9]
    have h10 : allCoverEven leaf_10_00 10 165089 6 66000 0 = true := by rw [show 66000 = 60000 + 6000 by rfl, allCoverEven_add]; simp [h9, leaf_10_00_c10]
    have h11 : allCoverEven leaf_10_00 10 165089 6 72000 0 = true := by rw [show 72000 = 66000 + 6000 by rfl, allCoverEven_add]; simp [h10, leaf_10_00_c11]
    have h12 : allCoverEven leaf_10_00 10 165089 6 78000 0 = true := by rw [show 78000 = 72000 + 6000 by rfl, allCoverEven_add]; simp [h11, leaf_10_00_c12]
    have h13 : allCoverEven leaf_10_00 10 165089 6 82540 0 = true := by rw [show 82540 = 78000 + 4540 by rfl, allCoverEven_add]; simp [h12, leaf_10_00_c13]
    exact h13
  exact allCover_of_even leaf_10_00 10 165089 6 (by decide) (by simp) leaf_10_00_zero hcov

private lemma cov_10_01 : allCover leaf_10_01 10 165673 6 165673 0 = true := by
  have hcov : allCoverEven leaf_10_01 10 165673 6 82832 0 = true := by
    have h0 := leaf_10_01_c0
    have h1 : allCoverEven leaf_10_01 10 165673 6 12000 0 = true := by rw [show 12000 = 6000 + 6000 by rfl, allCoverEven_add]; simp [h0, leaf_10_01_c1]
    have h2 : allCoverEven leaf_10_01 10 165673 6 18000 0 = true := by rw [show 18000 = 12000 + 6000 by rfl, allCoverEven_add]; simp [h1, leaf_10_01_c2]
    have h3 : allCoverEven leaf_10_01 10 165673 6 24000 0 = true := by rw [show 24000 = 18000 + 6000 by rfl, allCoverEven_add]; simp [h2, leaf_10_01_c3]
    have h4 : allCoverEven leaf_10_01 10 165673 6 30000 0 = true := by rw [show 30000 = 24000 + 6000 by rfl, allCoverEven_add]; simp [h3, leaf_10_01_c4]
    have h5 : allCoverEven leaf_10_01 10 165673 6 36000 0 = true := by rw [show 36000 = 30000 + 6000 by rfl, allCoverEven_add]; simp [h4, leaf_10_01_c5]
    have h6 : allCoverEven leaf_10_01 10 165673 6 42000 0 = true := by rw [show 42000 = 36000 + 6000 by rfl, allCoverEven_add]; simp [h5, leaf_10_01_c6]
    have h7 : allCoverEven leaf_10_01 10 165673 6 48000 0 = true := by rw [show 48000 = 42000 + 6000 by rfl, allCoverEven_add]; simp [h6, leaf_10_01_c7]
    have h8 : allCoverEven leaf_10_01 10 165673 6 54000 0 = true := by rw [show 54000 = 48000 + 6000 by rfl, allCoverEven_add]; simp [h7, leaf_10_01_c8]
    have h9 : allCoverEven leaf_10_01 10 165673 6 60000 0 = true := by rw [show 60000 = 54000 + 6000 by rfl, allCoverEven_add]; simp [h8, leaf_10_01_c9]
    have h10 : allCoverEven leaf_10_01 10 165673 6 66000 0 = true := by rw [show 66000 = 60000 + 6000 by rfl, allCoverEven_add]; simp [h9, leaf_10_01_c10]
    have h11 : allCoverEven leaf_10_01 10 165673 6 72000 0 = true := by rw [show 72000 = 66000 + 6000 by rfl, allCoverEven_add]; simp [h10, leaf_10_01_c11]
    have h12 : allCoverEven leaf_10_01 10 165673 6 78000 0 = true := by rw [show 78000 = 72000 + 6000 by rfl, allCoverEven_add]; simp [h11, leaf_10_01_c12]
    have h13 : allCoverEven leaf_10_01 10 165673 6 82832 0 = true := by rw [show 82832 = 78000 + 4832 by rfl, allCoverEven_add]; simp [h12, leaf_10_01_c13]
    exact h13
  exact allCover_of_even leaf_10_01 10 165673 6 (by decide) (by simp) leaf_10_01_zero hcov

private lemma cov_10_02 : allCover leaf_10_02 10 165001 6 165001 0 = true := by
  have hcov : allCoverEven leaf_10_02 10 165001 6 82496 0 = true := by
    have h0 := leaf_10_02_c0
    have h1 : allCoverEven leaf_10_02 10 165001 6 12000 0 = true := by rw [show 12000 = 6000 + 6000 by rfl, allCoverEven_add]; simp [h0, leaf_10_02_c1]
    have h2 : allCoverEven leaf_10_02 10 165001 6 18000 0 = true := by rw [show 18000 = 12000 + 6000 by rfl, allCoverEven_add]; simp [h1, leaf_10_02_c2]
    have h3 : allCoverEven leaf_10_02 10 165001 6 24000 0 = true := by rw [show 24000 = 18000 + 6000 by rfl, allCoverEven_add]; simp [h2, leaf_10_02_c3]
    have h4 : allCoverEven leaf_10_02 10 165001 6 30000 0 = true := by rw [show 30000 = 24000 + 6000 by rfl, allCoverEven_add]; simp [h3, leaf_10_02_c4]
    have h5 : allCoverEven leaf_10_02 10 165001 6 36000 0 = true := by rw [show 36000 = 30000 + 6000 by rfl, allCoverEven_add]; simp [h4, leaf_10_02_c5]
    have h6 : allCoverEven leaf_10_02 10 165001 6 42000 0 = true := by rw [show 42000 = 36000 + 6000 by rfl, allCoverEven_add]; simp [h5, leaf_10_02_c6]
    have h7 : allCoverEven leaf_10_02 10 165001 6 48000 0 = true := by rw [show 48000 = 42000 + 6000 by rfl, allCoverEven_add]; simp [h6, leaf_10_02_c7]
    have h8 : allCoverEven leaf_10_02 10 165001 6 54000 0 = true := by rw [show 54000 = 48000 + 6000 by rfl, allCoverEven_add]; simp [h7, leaf_10_02_c8]
    have h9 : allCoverEven leaf_10_02 10 165001 6 60000 0 = true := by rw [show 60000 = 54000 + 6000 by rfl, allCoverEven_add]; simp [h8, leaf_10_02_c9]
    have h10 : allCoverEven leaf_10_02 10 165001 6 66000 0 = true := by rw [show 66000 = 60000 + 6000 by rfl, allCoverEven_add]; simp [h9, leaf_10_02_c10]
    have h11 : allCoverEven leaf_10_02 10 165001 6 72000 0 = true := by rw [show 72000 = 66000 + 6000 by rfl, allCoverEven_add]; simp [h10, leaf_10_02_c11]
    have h12 : allCoverEven leaf_10_02 10 165001 6 78000 0 = true := by rw [show 78000 = 72000 + 6000 by rfl, allCoverEven_add]; simp [h11, leaf_10_02_c12]
    have h13 : allCoverEven leaf_10_02 10 165001 6 82496 0 = true := by rw [show 82496 = 78000 + 4496 by rfl, allCoverEven_add]; simp [h12, leaf_10_02_c13]
    exact h13
  exact allCover_of_even leaf_10_02 10 165001 6 (by decide) (by simp) leaf_10_02_zero hcov

private lemma cov_10_03 : allCover leaf_10_03 10 165233 6 165233 0 = true := by
  have hcov : allCoverEven leaf_10_03 10 165233 6 82612 0 = true := by
    have h0 := leaf_10_03_c0
    have h1 : allCoverEven leaf_10_03 10 165233 6 12000 0 = true := by rw [show 12000 = 6000 + 6000 by rfl, allCoverEven_add]; simp [h0, leaf_10_03_c1]
    have h2 : allCoverEven leaf_10_03 10 165233 6 18000 0 = true := by rw [show 18000 = 12000 + 6000 by rfl, allCoverEven_add]; simp [h1, leaf_10_03_c2]
    have h3 : allCoverEven leaf_10_03 10 165233 6 24000 0 = true := by rw [show 24000 = 18000 + 6000 by rfl, allCoverEven_add]; simp [h2, leaf_10_03_c3]
    have h4 : allCoverEven leaf_10_03 10 165233 6 30000 0 = true := by rw [show 30000 = 24000 + 6000 by rfl, allCoverEven_add]; simp [h3, leaf_10_03_c4]
    have h5 : allCoverEven leaf_10_03 10 165233 6 36000 0 = true := by rw [show 36000 = 30000 + 6000 by rfl, allCoverEven_add]; simp [h4, leaf_10_03_c5]
    have h6 : allCoverEven leaf_10_03 10 165233 6 42000 0 = true := by rw [show 42000 = 36000 + 6000 by rfl, allCoverEven_add]; simp [h5, leaf_10_03_c6]
    have h7 : allCoverEven leaf_10_03 10 165233 6 48000 0 = true := by rw [show 48000 = 42000 + 6000 by rfl, allCoverEven_add]; simp [h6, leaf_10_03_c7]
    have h8 : allCoverEven leaf_10_03 10 165233 6 54000 0 = true := by rw [show 54000 = 48000 + 6000 by rfl, allCoverEven_add]; simp [h7, leaf_10_03_c8]
    have h9 : allCoverEven leaf_10_03 10 165233 6 60000 0 = true := by rw [show 60000 = 54000 + 6000 by rfl, allCoverEven_add]; simp [h8, leaf_10_03_c9]
    have h10 : allCoverEven leaf_10_03 10 165233 6 66000 0 = true := by rw [show 66000 = 60000 + 6000 by rfl, allCoverEven_add]; simp [h9, leaf_10_03_c10]
    have h11 : allCoverEven leaf_10_03 10 165233 6 72000 0 = true := by rw [show 72000 = 66000 + 6000 by rfl, allCoverEven_add]; simp [h10, leaf_10_03_c11]
    have h12 : allCoverEven leaf_10_03 10 165233 6 78000 0 = true := by rw [show 78000 = 72000 + 6000 by rfl, allCoverEven_add]; simp [h11, leaf_10_03_c12]
    have h13 : allCoverEven leaf_10_03 10 165233 6 82612 0 = true := by rw [show 82612 = 78000 + 4612 by rfl, allCoverEven_add]; simp [h12, leaf_10_03_c13]
    exact h13
  exact allCover_of_even leaf_10_03 10 165233 6 (by decide) (by simp) leaf_10_03_zero hcov

private lemma cov_10_04 : allCover leaf_10_04 10 165317 6 165317 0 = true := by
  have hcov : allCoverEven leaf_10_04 10 165317 6 82654 0 = true := by
    have h0 := leaf_10_04_c0
    have h1 : allCoverEven leaf_10_04 10 165317 6 12000 0 = true := by rw [show 12000 = 6000 + 6000 by rfl, allCoverEven_add]; simp [h0, leaf_10_04_c1]
    have h2 : allCoverEven leaf_10_04 10 165317 6 18000 0 = true := by rw [show 18000 = 12000 + 6000 by rfl, allCoverEven_add]; simp [h1, leaf_10_04_c2]
    have h3 : allCoverEven leaf_10_04 10 165317 6 24000 0 = true := by rw [show 24000 = 18000 + 6000 by rfl, allCoverEven_add]; simp [h2, leaf_10_04_c3]
    have h4 : allCoverEven leaf_10_04 10 165317 6 30000 0 = true := by rw [show 30000 = 24000 + 6000 by rfl, allCoverEven_add]; simp [h3, leaf_10_04_c4]
    have h5 : allCoverEven leaf_10_04 10 165317 6 36000 0 = true := by rw [show 36000 = 30000 + 6000 by rfl, allCoverEven_add]; simp [h4, leaf_10_04_c5]
    have h6 : allCoverEven leaf_10_04 10 165317 6 42000 0 = true := by rw [show 42000 = 36000 + 6000 by rfl, allCoverEven_add]; simp [h5, leaf_10_04_c6]
    have h7 : allCoverEven leaf_10_04 10 165317 6 48000 0 = true := by rw [show 48000 = 42000 + 6000 by rfl, allCoverEven_add]; simp [h6, leaf_10_04_c7]
    have h8 : allCoverEven leaf_10_04 10 165317 6 54000 0 = true := by rw [show 54000 = 48000 + 6000 by rfl, allCoverEven_add]; simp [h7, leaf_10_04_c8]
    have h9 : allCoverEven leaf_10_04 10 165317 6 60000 0 = true := by rw [show 60000 = 54000 + 6000 by rfl, allCoverEven_add]; simp [h8, leaf_10_04_c9]
    have h10 : allCoverEven leaf_10_04 10 165317 6 66000 0 = true := by rw [show 66000 = 60000 + 6000 by rfl, allCoverEven_add]; simp [h9, leaf_10_04_c10]
    have h11 : allCoverEven leaf_10_04 10 165317 6 72000 0 = true := by rw [show 72000 = 66000 + 6000 by rfl, allCoverEven_add]; simp [h10, leaf_10_04_c11]
    have h12 : allCoverEven leaf_10_04 10 165317 6 78000 0 = true := by rw [show 78000 = 72000 + 6000 by rfl, allCoverEven_add]; simp [h11, leaf_10_04_c12]
    have h13 : allCoverEven leaf_10_04 10 165317 6 82654 0 = true := by rw [show 82654 = 78000 + 4654 by rfl, allCoverEven_add]; simp [h12, leaf_10_04_c13]
    exact h13
  exact allCover_of_even leaf_10_04 10 165317 6 (by decide) (by simp) leaf_10_04_zero hcov

private lemma cov_10_05 : allCover leaf_10_05 10 165541 6 165541 0 = true := by
  have hcov : allCoverEven leaf_10_05 10 165541 6 82766 0 = true := by
    have h0 := leaf_10_05_c0
    have h1 : allCoverEven leaf_10_05 10 165541 6 12000 0 = true := by rw [show 12000 = 6000 + 6000 by rfl, allCoverEven_add]; simp [h0, leaf_10_05_c1]
    have h2 : allCoverEven leaf_10_05 10 165541 6 18000 0 = true := by rw [show 18000 = 12000 + 6000 by rfl, allCoverEven_add]; simp [h1, leaf_10_05_c2]
    have h3 : allCoverEven leaf_10_05 10 165541 6 24000 0 = true := by rw [show 24000 = 18000 + 6000 by rfl, allCoverEven_add]; simp [h2, leaf_10_05_c3]
    have h4 : allCoverEven leaf_10_05 10 165541 6 30000 0 = true := by rw [show 30000 = 24000 + 6000 by rfl, allCoverEven_add]; simp [h3, leaf_10_05_c4]
    have h5 : allCoverEven leaf_10_05 10 165541 6 36000 0 = true := by rw [show 36000 = 30000 + 6000 by rfl, allCoverEven_add]; simp [h4, leaf_10_05_c5]
    have h6 : allCoverEven leaf_10_05 10 165541 6 42000 0 = true := by rw [show 42000 = 36000 + 6000 by rfl, allCoverEven_add]; simp [h5, leaf_10_05_c6]
    have h7 : allCoverEven leaf_10_05 10 165541 6 48000 0 = true := by rw [show 48000 = 42000 + 6000 by rfl, allCoverEven_add]; simp [h6, leaf_10_05_c7]
    have h8 : allCoverEven leaf_10_05 10 165541 6 54000 0 = true := by rw [show 54000 = 48000 + 6000 by rfl, allCoverEven_add]; simp [h7, leaf_10_05_c8]
    have h9 : allCoverEven leaf_10_05 10 165541 6 60000 0 = true := by rw [show 60000 = 54000 + 6000 by rfl, allCoverEven_add]; simp [h8, leaf_10_05_c9]
    have h10 : allCoverEven leaf_10_05 10 165541 6 66000 0 = true := by rw [show 66000 = 60000 + 6000 by rfl, allCoverEven_add]; simp [h9, leaf_10_05_c10]
    have h11 : allCoverEven leaf_10_05 10 165541 6 72000 0 = true := by rw [show 72000 = 66000 + 6000 by rfl, allCoverEven_add]; simp [h10, leaf_10_05_c11]
    have h12 : allCoverEven leaf_10_05 10 165541 6 78000 0 = true := by rw [show 78000 = 72000 + 6000 by rfl, allCoverEven_add]; simp [h11, leaf_10_05_c12]
    have h13 : allCoverEven leaf_10_05 10 165541 6 82766 0 = true := by rw [show 82766 = 78000 + 4766 by rfl, allCoverEven_add]; simp [h12, leaf_10_05_c13]
    exact h13
  exact allCover_of_even leaf_10_05 10 165541 6 (by decide) (by simp) leaf_10_05_zero hcov

private lemma cov_10_06 : allCover leaf_10_06 10 165703 6 165703 0 = true := by
  have hcov : allCoverEven leaf_10_06 10 165703 6 82847 0 = true := by
    have h0 := leaf_10_06_c0
    have h1 : allCoverEven leaf_10_06 10 165703 6 12000 0 = true := by rw [show 12000 = 6000 + 6000 by rfl, allCoverEven_add]; simp [h0, leaf_10_06_c1]
    have h2 : allCoverEven leaf_10_06 10 165703 6 18000 0 = true := by rw [show 18000 = 12000 + 6000 by rfl, allCoverEven_add]; simp [h1, leaf_10_06_c2]
    have h3 : allCoverEven leaf_10_06 10 165703 6 24000 0 = true := by rw [show 24000 = 18000 + 6000 by rfl, allCoverEven_add]; simp [h2, leaf_10_06_c3]
    have h4 : allCoverEven leaf_10_06 10 165703 6 30000 0 = true := by rw [show 30000 = 24000 + 6000 by rfl, allCoverEven_add]; simp [h3, leaf_10_06_c4]
    have h5 : allCoverEven leaf_10_06 10 165703 6 36000 0 = true := by rw [show 36000 = 30000 + 6000 by rfl, allCoverEven_add]; simp [h4, leaf_10_06_c5]
    have h6 : allCoverEven leaf_10_06 10 165703 6 42000 0 = true := by rw [show 42000 = 36000 + 6000 by rfl, allCoverEven_add]; simp [h5, leaf_10_06_c6]
    have h7 : allCoverEven leaf_10_06 10 165703 6 48000 0 = true := by rw [show 48000 = 42000 + 6000 by rfl, allCoverEven_add]; simp [h6, leaf_10_06_c7]
    have h8 : allCoverEven leaf_10_06 10 165703 6 54000 0 = true := by rw [show 54000 = 48000 + 6000 by rfl, allCoverEven_add]; simp [h7, leaf_10_06_c8]
    have h9 : allCoverEven leaf_10_06 10 165703 6 60000 0 = true := by rw [show 60000 = 54000 + 6000 by rfl, allCoverEven_add]; simp [h8, leaf_10_06_c9]
    have h10 : allCoverEven leaf_10_06 10 165703 6 66000 0 = true := by rw [show 66000 = 60000 + 6000 by rfl, allCoverEven_add]; simp [h9, leaf_10_06_c10]
    have h11 : allCoverEven leaf_10_06 10 165703 6 72000 0 = true := by rw [show 72000 = 66000 + 6000 by rfl, allCoverEven_add]; simp [h10, leaf_10_06_c11]
    have h12 : allCoverEven leaf_10_06 10 165703 6 78000 0 = true := by rw [show 78000 = 72000 + 6000 by rfl, allCoverEven_add]; simp [h11, leaf_10_06_c12]
    have h13 : allCoverEven leaf_10_06 10 165703 6 82847 0 = true := by rw [show 82847 = 78000 + 4847 by rfl, allCoverEven_add]; simp [h12, leaf_10_06_c13]
    exact h13
  exact allCover_of_even leaf_10_06 10 165703 6 (by decide) (by simp) leaf_10_06_zero hcov

private lemma cov_10_07 : allCover leaf_10_07 10 165349 6 165349 0 = true := by
  have hcov : allCoverEven leaf_10_07 10 165349 6 82670 0 = true := by
    have h0 := leaf_10_07_c0
    have h1 : allCoverEven leaf_10_07 10 165349 6 12000 0 = true := by rw [show 12000 = 6000 + 6000 by rfl, allCoverEven_add]; simp [h0, leaf_10_07_c1]
    have h2 : allCoverEven leaf_10_07 10 165349 6 18000 0 = true := by rw [show 18000 = 12000 + 6000 by rfl, allCoverEven_add]; simp [h1, leaf_10_07_c2]
    have h3 : allCoverEven leaf_10_07 10 165349 6 24000 0 = true := by rw [show 24000 = 18000 + 6000 by rfl, allCoverEven_add]; simp [h2, leaf_10_07_c3]
    have h4 : allCoverEven leaf_10_07 10 165349 6 30000 0 = true := by rw [show 30000 = 24000 + 6000 by rfl, allCoverEven_add]; simp [h3, leaf_10_07_c4]
    have h5 : allCoverEven leaf_10_07 10 165349 6 36000 0 = true := by rw [show 36000 = 30000 + 6000 by rfl, allCoverEven_add]; simp [h4, leaf_10_07_c5]
    have h6 : allCoverEven leaf_10_07 10 165349 6 42000 0 = true := by rw [show 42000 = 36000 + 6000 by rfl, allCoverEven_add]; simp [h5, leaf_10_07_c6]
    have h7 : allCoverEven leaf_10_07 10 165349 6 48000 0 = true := by rw [show 48000 = 42000 + 6000 by rfl, allCoverEven_add]; simp [h6, leaf_10_07_c7]
    have h8 : allCoverEven leaf_10_07 10 165349 6 54000 0 = true := by rw [show 54000 = 48000 + 6000 by rfl, allCoverEven_add]; simp [h7, leaf_10_07_c8]
    have h9 : allCoverEven leaf_10_07 10 165349 6 60000 0 = true := by rw [show 60000 = 54000 + 6000 by rfl, allCoverEven_add]; simp [h8, leaf_10_07_c9]
    have h10 : allCoverEven leaf_10_07 10 165349 6 66000 0 = true := by rw [show 66000 = 60000 + 6000 by rfl, allCoverEven_add]; simp [h9, leaf_10_07_c10]
    have h11 : allCoverEven leaf_10_07 10 165349 6 72000 0 = true := by rw [show 72000 = 66000 + 6000 by rfl, allCoverEven_add]; simp [h10, leaf_10_07_c11]
    have h12 : allCoverEven leaf_10_07 10 165349 6 78000 0 = true := by rw [show 78000 = 72000 + 6000 by rfl, allCoverEven_add]; simp [h11, leaf_10_07_c12]
    have h13 : allCoverEven leaf_10_07 10 165349 6 82670 0 = true := by rw [show 82670 = 78000 + 4670 by rfl, allCoverEven_add]; simp [h12, leaf_10_07_c13]
    exact h13
  exact allCover_of_even leaf_10_07 10 165349 6 (by decide) (by simp) leaf_10_07_zero hcov

private lemma cov_10_08 : allCover leaf_10_08 10 165511 6 165511 0 = true := by
  have hcov : allCoverEven leaf_10_08 10 165511 6 82751 0 = true := by
    have h0 := leaf_10_08_c0
    have h1 : allCoverEven leaf_10_08 10 165511 6 12000 0 = true := by rw [show 12000 = 6000 + 6000 by rfl, allCoverEven_add]; simp [h0, leaf_10_08_c1]
    have h2 : allCoverEven leaf_10_08 10 165511 6 18000 0 = true := by rw [show 18000 = 12000 + 6000 by rfl, allCoverEven_add]; simp [h1, leaf_10_08_c2]
    have h3 : allCoverEven leaf_10_08 10 165511 6 24000 0 = true := by rw [show 24000 = 18000 + 6000 by rfl, allCoverEven_add]; simp [h2, leaf_10_08_c3]
    have h4 : allCoverEven leaf_10_08 10 165511 6 30000 0 = true := by rw [show 30000 = 24000 + 6000 by rfl, allCoverEven_add]; simp [h3, leaf_10_08_c4]
    have h5 : allCoverEven leaf_10_08 10 165511 6 36000 0 = true := by rw [show 36000 = 30000 + 6000 by rfl, allCoverEven_add]; simp [h4, leaf_10_08_c5]
    have h6 : allCoverEven leaf_10_08 10 165511 6 42000 0 = true := by rw [show 42000 = 36000 + 6000 by rfl, allCoverEven_add]; simp [h5, leaf_10_08_c6]
    have h7 : allCoverEven leaf_10_08 10 165511 6 48000 0 = true := by rw [show 48000 = 42000 + 6000 by rfl, allCoverEven_add]; simp [h6, leaf_10_08_c7]
    have h8 : allCoverEven leaf_10_08 10 165511 6 54000 0 = true := by rw [show 54000 = 48000 + 6000 by rfl, allCoverEven_add]; simp [h7, leaf_10_08_c8]
    have h9 : allCoverEven leaf_10_08 10 165511 6 60000 0 = true := by rw [show 60000 = 54000 + 6000 by rfl, allCoverEven_add]; simp [h8, leaf_10_08_c9]
    have h10 : allCoverEven leaf_10_08 10 165511 6 66000 0 = true := by rw [show 66000 = 60000 + 6000 by rfl, allCoverEven_add]; simp [h9, leaf_10_08_c10]
    have h11 : allCoverEven leaf_10_08 10 165511 6 72000 0 = true := by rw [show 72000 = 66000 + 6000 by rfl, allCoverEven_add]; simp [h10, leaf_10_08_c11]
    have h12 : allCoverEven leaf_10_08 10 165511 6 78000 0 = true := by rw [show 78000 = 72000 + 6000 by rfl, allCoverEven_add]; simp [h11, leaf_10_08_c12]
    have h13 : allCoverEven leaf_10_08 10 165511 6 82751 0 = true := by rw [show 82751 = 78000 + 4751 by rfl, allCoverEven_add]; simp [h12, leaf_10_08_c13]
    exact h13
  exact allCover_of_even leaf_10_08 10 165511 6 (by decide) (by simp) leaf_10_08_zero hcov

private lemma cov_10_09 : allCover leaf_10_09 10 165037 6 165037 0 = true := by
  have hcov : allCoverEven leaf_10_09 10 165037 6 82514 0 = true := by
    have h0 := leaf_10_09_c0
    have h1 : allCoverEven leaf_10_09 10 165037 6 12000 0 = true := by rw [show 12000 = 6000 + 6000 by rfl, allCoverEven_add]; simp [h0, leaf_10_09_c1]
    have h2 : allCoverEven leaf_10_09 10 165037 6 18000 0 = true := by rw [show 18000 = 12000 + 6000 by rfl, allCoverEven_add]; simp [h1, leaf_10_09_c2]
    have h3 : allCoverEven leaf_10_09 10 165037 6 24000 0 = true := by rw [show 24000 = 18000 + 6000 by rfl, allCoverEven_add]; simp [h2, leaf_10_09_c3]
    have h4 : allCoverEven leaf_10_09 10 165037 6 30000 0 = true := by rw [show 30000 = 24000 + 6000 by rfl, allCoverEven_add]; simp [h3, leaf_10_09_c4]
    have h5 : allCoverEven leaf_10_09 10 165037 6 36000 0 = true := by rw [show 36000 = 30000 + 6000 by rfl, allCoverEven_add]; simp [h4, leaf_10_09_c5]
    have h6 : allCoverEven leaf_10_09 10 165037 6 42000 0 = true := by rw [show 42000 = 36000 + 6000 by rfl, allCoverEven_add]; simp [h5, leaf_10_09_c6]
    have h7 : allCoverEven leaf_10_09 10 165037 6 48000 0 = true := by rw [show 48000 = 42000 + 6000 by rfl, allCoverEven_add]; simp [h6, leaf_10_09_c7]
    have h8 : allCoverEven leaf_10_09 10 165037 6 54000 0 = true := by rw [show 54000 = 48000 + 6000 by rfl, allCoverEven_add]; simp [h7, leaf_10_09_c8]
    have h9 : allCoverEven leaf_10_09 10 165037 6 60000 0 = true := by rw [show 60000 = 54000 + 6000 by rfl, allCoverEven_add]; simp [h8, leaf_10_09_c9]
    have h10 : allCoverEven leaf_10_09 10 165037 6 66000 0 = true := by rw [show 66000 = 60000 + 6000 by rfl, allCoverEven_add]; simp [h9, leaf_10_09_c10]
    have h11 : allCoverEven leaf_10_09 10 165037 6 72000 0 = true := by rw [show 72000 = 66000 + 6000 by rfl, allCoverEven_add]; simp [h10, leaf_10_09_c11]
    have h12 : allCoverEven leaf_10_09 10 165037 6 78000 0 = true := by rw [show 78000 = 72000 + 6000 by rfl, allCoverEven_add]; simp [h11, leaf_10_09_c12]
    have h13 : allCoverEven leaf_10_09 10 165037 6 82514 0 = true := by rw [show 82514 = 78000 + 4514 by rfl, allCoverEven_add]; simp [h12, leaf_10_09_c13]
    exact h13
  exact allCover_of_even leaf_10_09 10 165037 6 (by decide) (by simp) leaf_10_09_zero hcov

private lemma cov_10_10 : allCover leaf_10_10 10 165041 6 165041 0 = true := by
  have hcov : allCoverEven leaf_10_10 10 165041 6 82516 0 = true := by
    have h0 := leaf_10_10_c0
    have h1 : allCoverEven leaf_10_10 10 165041 6 12000 0 = true := by rw [show 12000 = 6000 + 6000 by rfl, allCoverEven_add]; simp [h0, leaf_10_10_c1]
    have h2 : allCoverEven leaf_10_10 10 165041 6 18000 0 = true := by rw [show 18000 = 12000 + 6000 by rfl, allCoverEven_add]; simp [h1, leaf_10_10_c2]
    have h3 : allCoverEven leaf_10_10 10 165041 6 24000 0 = true := by rw [show 24000 = 18000 + 6000 by rfl, allCoverEven_add]; simp [h2, leaf_10_10_c3]
    have h4 : allCoverEven leaf_10_10 10 165041 6 30000 0 = true := by rw [show 30000 = 24000 + 6000 by rfl, allCoverEven_add]; simp [h3, leaf_10_10_c4]
    have h5 : allCoverEven leaf_10_10 10 165041 6 36000 0 = true := by rw [show 36000 = 30000 + 6000 by rfl, allCoverEven_add]; simp [h4, leaf_10_10_c5]
    have h6 : allCoverEven leaf_10_10 10 165041 6 42000 0 = true := by rw [show 42000 = 36000 + 6000 by rfl, allCoverEven_add]; simp [h5, leaf_10_10_c6]
    have h7 : allCoverEven leaf_10_10 10 165041 6 48000 0 = true := by rw [show 48000 = 42000 + 6000 by rfl, allCoverEven_add]; simp [h6, leaf_10_10_c7]
    have h8 : allCoverEven leaf_10_10 10 165041 6 54000 0 = true := by rw [show 54000 = 48000 + 6000 by rfl, allCoverEven_add]; simp [h7, leaf_10_10_c8]
    have h9 : allCoverEven leaf_10_10 10 165041 6 60000 0 = true := by rw [show 60000 = 54000 + 6000 by rfl, allCoverEven_add]; simp [h8, leaf_10_10_c9]
    have h10 : allCoverEven leaf_10_10 10 165041 6 66000 0 = true := by rw [show 66000 = 60000 + 6000 by rfl, allCoverEven_add]; simp [h9, leaf_10_10_c10]
    have h11 : allCoverEven leaf_10_10 10 165041 6 72000 0 = true := by rw [show 72000 = 66000 + 6000 by rfl, allCoverEven_add]; simp [h10, leaf_10_10_c11]
    have h12 : allCoverEven leaf_10_10 10 165041 6 78000 0 = true := by rw [show 78000 = 72000 + 6000 by rfl, allCoverEven_add]; simp [h11, leaf_10_10_c12]
    have h13 : allCoverEven leaf_10_10 10 165041 6 82516 0 = true := by rw [show 82516 = 78000 + 4516 by rfl, allCoverEven_add]; simp [h12, leaf_10_10_c13]
    exact h13
  exact allCover_of_even leaf_10_10 10 165041 6 (by decide) (by simp) leaf_10_10_zero hcov

private lemma M_10_gt : 1 < M_10 := by decide +kernel

private lemma ps_10_dvd : ∀ x ∈ ps_10, 1 < x.1 ∧ x.1 ∣ M_10 := by decide +kernel

private lemma ps_10_cov : ∀ x ∈ ps_10, 1 < x.1 ∧ x.1 ∣ M_10 ∧ allCover x.2.2 10 x.1 x.2.1 x.1 0 = true := by
  intro x hx
  have hd := ps_10_dvd x hx
  simp only [ps_10, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨hd.1, hd.2, cov_10_00⟩
  · exact ⟨hd.1, hd.2, cov_10_01⟩
  · exact ⟨hd.1, hd.2, cov_10_02⟩
  · exact ⟨hd.1, hd.2, cov_10_03⟩
  · exact ⟨hd.1, hd.2, cov_10_04⟩
  · exact ⟨hd.1, hd.2, cov_10_05⟩
  · exact ⟨hd.1, hd.2, cov_10_06⟩
  · exact ⟨hd.1, hd.2, cov_10_07⟩
  · exact ⟨hd.1, hd.2, cov_10_08⟩
  · exact ⟨hd.1, hd.2, cov_10_09⟩
  · exact ⟨hd.1, hd.2, cov_10_10⟩

private lemma fac_10_0 : (2 - 1).factorial % M_10 = 1 := by simp [Nat.mod_eq_of_lt M_10_gt]

private lemma fac_10_1 : (2501).factorial % M_10 = 1832743123294162661721689390177844546633459275512078916375 := by
  have h := congrArg Prod.snd pass_10_c0
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_10 M_10_gt 2500 2 1 (by omega)
    (by rw [show 2 - 1 = 1 by rfl]; exact fac_10_0.symm)
  rw [show 2 - 1 + 2500 = 2501 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_10_2 : (5001).factorial % M_10 = 1782521127631916640975786390793354891694291243379027090668 := by
  have h := congrArg Prod.snd pass_10_c1
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_10 M_10_gt 2500 2502 1832743123294162661721689390177844546633459275512078916375 (by omega)
    (by rw [show 2502 - 1 = 2501 by rfl]; exact fac_10_1.symm)
  rw [show 2502 - 1 + 2500 = 5001 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_10_3 : (7501).factorial % M_10 = 184989778316057457044989654152483966140502806203066009140 := by
  have h := congrArg Prod.snd pass_10_c2
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_10 M_10_gt 2500 5002 1782521127631916640975786390793354891694291243379027090668 (by omega)
    (by rw [show 5002 - 1 = 5001 by rfl]; exact fac_10_2.symm)
  rw [show 5002 - 1 + 2500 = 7501 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_10_4 : (10001).factorial % M_10 = 1582948460322183400432332270740451011419630810422218896857 := by
  have h := congrArg Prod.snd pass_10_c3
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_10 M_10_gt 2500 7502 184989778316057457044989654152483966140502806203066009140 (by omega)
    (by rw [show 7502 - 1 = 7501 by rfl]; exact fac_10_3.symm)
  rw [show 7502 - 1 + 2500 = 10001 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_10_5 : (12501).factorial % M_10 = 1918578192973799805829240117614723809691515999199725136966 := by
  have h := congrArg Prod.snd pass_10_c4
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_10 M_10_gt 2500 10002 1582948460322183400432332270740451011419630810422218896857 (by omega)
    (by rw [show 10002 - 1 = 10001 by rfl]; exact fac_10_4.symm)
  rw [show 10002 - 1 + 2500 = 12501 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_10_6 : (15001).factorial % M_10 = 1590578605462361362270481159874787151986640284795008092478 := by
  have h := congrArg Prod.snd pass_10_c5
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_10 M_10_gt 2500 12502 1918578192973799805829240117614723809691515999199725136966 (by omega)
    (by rw [show 12502 - 1 = 12501 by rfl]; exact fac_10_5.symm)
  rw [show 12502 - 1 + 2500 = 15001 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_10_7 : (17501).factorial % M_10 = 1687390984711804955739253104517591014237938909724183394019 := by
  have h := congrArg Prod.snd pass_10_c6
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_10 M_10_gt 2500 15002 1590578605462361362270481159874787151986640284795008092478 (by omega)
    (by rw [show 15002 - 1 = 15001 by rfl]; exact fac_10_6.symm)
  rw [show 15002 - 1 + 2500 = 17501 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_10_8 : (20001).factorial % M_10 = 21556140893344465141046710458956849038325017678190642848 := by
  have h := congrArg Prod.snd pass_10_c7
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_10 M_10_gt 2500 17502 1687390984711804955739253104517591014237938909724183394019 (by omega)
    (by rw [show 17502 - 1 = 17501 by rfl]; exact fac_10_7.symm)
  rw [show 17502 - 1 + 2500 = 20001 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_10_9 : (22501).factorial % M_10 = 564053264832270540445580817026663870342253337829049574187 := by
  have h := congrArg Prod.snd pass_10_c8
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_10 M_10_gt 2500 20002 21556140893344465141046710458956849038325017678190642848 (by omega)
    (by rw [show 20002 - 1 = 20001 by rfl]; exact fac_10_8.symm)
  rw [show 20002 - 1 + 2500 = 22501 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_10_10 : (25001).factorial % M_10 = 1737996909081383109152779784882567295728174152434550619409 := by
  have h := congrArg Prod.snd pass_10_c9
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_10 M_10_gt 2500 22502 564053264832270540445580817026663870342253337829049574187 (by omega)
    (by rw [show 22502 - 1 = 22501 by rfl]; exact fac_10_9.symm)
  rw [show 22502 - 1 + 2500 = 25001 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_10_11 : (27501).factorial % M_10 = 900785010310522677576632253072663164748831563069641956635 := by
  have h := congrArg Prod.snd pass_10_c10
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_10 M_10_gt 2500 25002 1737996909081383109152779784882567295728174152434550619409 (by omega)
    (by rw [show 25002 - 1 = 25001 by rfl]; exact fac_10_10.symm)
  rw [show 25002 - 1 + 2500 = 27501 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_10_12 : (30001).factorial % M_10 = 1344365553836692818298786978151507166470394232810292975297 := by
  have h := congrArg Prod.snd pass_10_c11
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_10 M_10_gt 2500 27502 900785010310522677576632253072663164748831563069641956635 (by omega)
    (by rw [show 27502 - 1 = 27501 by rfl]; exact fac_10_11.symm)
  rw [show 27502 - 1 + 2500 = 30001 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_10_13 : (32501).factorial % M_10 = 1717642322229864343562008583062626387822653863040535716462 := by
  have h := congrArg Prod.snd pass_10_c12
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_10 M_10_gt 2500 30002 1344365553836692818298786978151507166470394232810292975297 (by omega)
    (by rw [show 30002 - 1 = 30001 by rfl]; exact fac_10_12.symm)
  rw [show 30002 - 1 + 2500 = 32501 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_10_14 : (35001).factorial % M_10 = 1881584330705114935803977834638506985452973540174787848915 := by
  have h := congrArg Prod.snd pass_10_c13
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_10 M_10_gt 2500 32502 1717642322229864343562008583062626387822653863040535716462 (by omega)
    (by rw [show 32502 - 1 = 32501 by rfl]; exact fac_10_13.symm)
  rw [show 32502 - 1 + 2500 = 35001 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_10_15 : (37501).factorial % M_10 = 1848116197334040852674950994227571593478246904540011424213 := by
  have h := congrArg Prod.snd pass_10_c14
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_10 M_10_gt 2500 35002 1881584330705114935803977834638506985452973540174787848915 (by omega)
    (by rw [show 35002 - 1 = 35001 by rfl]; exact fac_10_14.symm)
  rw [show 35002 - 1 + 2500 = 37501 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_10_16 : (40001).factorial % M_10 = 890949265248923314163878279254115010960563905456324739856 := by
  have h := congrArg Prod.snd pass_10_c15
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_10 M_10_gt 2500 37502 1848116197334040852674950994227571593478246904540011424213 (by omega)
    (by rw [show 37502 - 1 = 37501 by rfl]; exact fac_10_15.symm)
  rw [show 37502 - 1 + 2500 = 40001 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_10_17 : (42501).factorial % M_10 = 1305946850104540478784340512819519969463581421329902152218 := by
  have h := congrArg Prod.snd pass_10_c16
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_10 M_10_gt 2500 40002 890949265248923314163878279254115010960563905456324739856 (by omega)
    (by rw [show 40002 - 1 = 40001 by rfl]; exact fac_10_16.symm)
  rw [show 40002 - 1 + 2500 = 42501 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_10_18 : (45001).factorial % M_10 = 1054964090587218842660882929345469288112186907772608005300 := by
  have h := congrArg Prod.snd pass_10_c17
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_10 M_10_gt 2500 42502 1305946850104540478784340512819519969463581421329902152218 (by omega)
    (by rw [show 42502 - 1 = 42501 by rfl]; exact fac_10_17.symm)
  rw [show 42502 - 1 + 2500 = 45001 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_10_19 : (47501).factorial % M_10 = 1879440445072763652782027080790626665472944856702804905575 := by
  have h := congrArg Prod.snd pass_10_c18
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_10 M_10_gt 2500 45002 1054964090587218842660882929345469288112186907772608005300 (by omega)
    (by rw [show 45002 - 1 = 45001 by rfl]; exact fac_10_18.symm)
  rw [show 45002 - 1 + 2500 = 47501 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_10_20 : (50001).factorial % M_10 = 2063847452133003302437851795021238099521161059444025950956 := by
  have h := congrArg Prod.snd pass_10_c19
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_10 M_10_gt 2500 47502 1879440445072763652782027080790626665472944856702804905575 (by omega)
    (by rw [show 47502 - 1 = 47501 by rfl]; exact fac_10_19.symm)
  rw [show 47502 - 1 + 2500 = 50001 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_10_21 : (52501).factorial % M_10 = 825569750284648816105375662801952113645606353892944228843 := by
  have h := congrArg Prod.snd pass_10_c20
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_10 M_10_gt 2500 50002 2063847452133003302437851795021238099521161059444025950956 (by omega)
    (by rw [show 50002 - 1 = 50001 by rfl]; exact fac_10_20.symm)
  rw [show 50002 - 1 + 2500 = 52501 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_10_22 : (55001).factorial % M_10 = 1459821468539809552307701575389983954486047070236990589070 := by
  have h := congrArg Prod.snd pass_10_c21
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_10 M_10_gt 2500 52502 825569750284648816105375662801952113645606353892944228843 (by omega)
    (by rw [show 52502 - 1 = 52501 by rfl]; exact fac_10_21.symm)
  rw [show 52502 - 1 + 2500 = 55001 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_10_23 : (57501).factorial % M_10 = 108631683656179897441922563922263902010895932561878456194 := by
  have h := congrArg Prod.snd pass_10_c22
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_10 M_10_gt 2500 55002 1459821468539809552307701575389983954486047070236990589070 (by omega)
    (by rw [show 55002 - 1 = 55001 by rfl]; exact fac_10_22.symm)
  rw [show 55002 - 1 + 2500 = 57501 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_10_24 : (60001).factorial % M_10 = 1881261364417881303466511397046880683306774023508038881014 := by
  have h := congrArg Prod.snd pass_10_c23
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_10 M_10_gt 2500 57502 108631683656179897441922563922263902010895932561878456194 (by omega)
    (by rw [show 57502 - 1 = 57501 by rfl]; exact fac_10_23.symm)
  rw [show 57502 - 1 + 2500 = 60001 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_10_25 : (62501).factorial % M_10 = 207074347622586654251646298090470994128810980945196513433 := by
  have h := congrArg Prod.snd pass_10_c24
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_10 M_10_gt 2500 60002 1881261364417881303466511397046880683306774023508038881014 (by omega)
    (by rw [show 60002 - 1 = 60001 by rfl]; exact fac_10_24.symm)
  rw [show 60002 - 1 + 2500 = 62501 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_10_26 : (65001).factorial % M_10 = 1740702809326273841339762205716755170252302364038673259259 := by
  have h := congrArg Prod.snd pass_10_c25
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_10 M_10_gt 2500 62502 207074347622586654251646298090470994128810980945196513433 (by omega)
    (by rw [show 62502 - 1 = 62501 by rfl]; exact fac_10_25.symm)
  rw [show 62502 - 1 + 2500 = 65001 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_10_27 : (67501).factorial % M_10 = 26347877887155406095620455085919214182510901242559356999 := by
  have h := congrArg Prod.snd pass_10_c26
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_10 M_10_gt 2500 65002 1740702809326273841339762205716755170252302364038673259259 (by omega)
    (by rw [show 65002 - 1 = 65001 by rfl]; exact fac_10_26.symm)
  rw [show 65002 - 1 + 2500 = 67501 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_10_28 : (70001).factorial % M_10 = 2288322991899032740808426567775041385664865374227327301407 := by
  have h := congrArg Prod.snd pass_10_c27
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_10 M_10_gt 2500 67502 26347877887155406095620455085919214182510901242559356999 (by omega)
    (by rw [show 67502 - 1 = 67501 by rfl]; exact fac_10_27.symm)
  rw [show 67502 - 1 + 2500 = 70001 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_10_29 : (72501).factorial % M_10 = 1587688398436700639972195970769816438262346446904261188078 := by
  have h := congrArg Prod.snd pass_10_c28
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_10 M_10_gt 2500 70002 2288322991899032740808426567775041385664865374227327301407 (by omega)
    (by rw [show 70002 - 1 = 70001 by rfl]; exact fac_10_28.symm)
  rw [show 70002 - 1 + 2500 = 72501 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_10_30 : (75001).factorial % M_10 = 1532898340713003162932075684986792138907147348952555578504 := by
  have h := congrArg Prod.snd pass_10_c29
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_10 M_10_gt 2500 72502 1587688398436700639972195970769816438262346446904261188078 (by omega)
    (by rw [show 72502 - 1 = 72501 by rfl]; exact fac_10_29.symm)
  rw [show 72502 - 1 + 2500 = 75001 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_10_31 : (77501).factorial % M_10 = 2402111931235382631853570451374570391180849698387412858303 := by
  have h := congrArg Prod.snd pass_10_c30
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_10 M_10_gt 2500 75002 1532898340713003162932075684986792138907147348952555578504 (by omega)
    (by rw [show 75002 - 1 = 75001 by rfl]; exact fac_10_30.symm)
  rw [show 75002 - 1 + 2500 = 77501 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_10_32 : (80001).factorial % M_10 = 122898830675440127979628700567366110328394786573504651200 := by
  have h := congrArg Prod.snd pass_10_c31
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_10 M_10_gt 2500 77502 2402111931235382631853570451374570391180849698387412858303 (by omega)
    (by rw [show 77502 - 1 = 77501 by rfl]; exact fac_10_31.symm)
  rw [show 77502 - 1 + 2500 = 80001 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_10_33 : (82501).factorial % M_10 = 915431322382314314016057783692581650306694300162520562701 := by
  have h := congrArg Prod.snd pass_10_c32
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_10 M_10_gt 2500 80002 122898830675440127979628700567366110328394786573504651200 (by omega)
    (by rw [show 80002 - 1 = 80001 by rfl]; exact fac_10_32.symm)
  rw [show 80002 - 1 + 2500 = 82501 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_10_34 : (85001).factorial % M_10 = 303211185102181380368166466091975424814500771206339287384 := by
  have h := congrArg Prod.snd pass_10_c33
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_10 M_10_gt 2500 82502 915431322382314314016057783692581650306694300162520562701 (by omega)
    (by rw [show 82502 - 1 = 82501 by rfl]; exact fac_10_33.symm)
  rw [show 82502 - 1 + 2500 = 85001 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_10_35 : (87501).factorial % M_10 = 1980862167656929539795711581521249398811224250625329228512 := by
  have h := congrArg Prod.snd pass_10_c34
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_10 M_10_gt 2500 85002 303211185102181380368166466091975424814500771206339287384 (by omega)
    (by rw [show 85002 - 1 = 85001 by rfl]; exact fac_10_34.symm)
  rw [show 85002 - 1 + 2500 = 87501 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_10_36 : (90001).factorial % M_10 = 2118852343651687089450942883812477770769993017405338465670 := by
  have h := congrArg Prod.snd pass_10_c35
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_10 M_10_gt 2500 87502 1980862167656929539795711581521249398811224250625329228512 (by omega)
    (by rw [show 87502 - 1 = 87501 by rfl]; exact fac_10_35.symm)
  rw [show 87502 - 1 + 2500 = 90001 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_10_37 : (92501).factorial % M_10 = 57097669665984565520170024280039282361035725559494109835 := by
  have h := congrArg Prod.snd pass_10_c36
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_10 M_10_gt 2500 90002 2118852343651687089450942883812477770769993017405338465670 (by omega)
    (by rw [show 90002 - 1 = 90001 by rfl]; exact fac_10_36.symm)
  rw [show 90002 - 1 + 2500 = 92501 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_10_38 : (95001).factorial % M_10 = 2108158230321968287557516051634490970985619309070059802235 := by
  have h := congrArg Prod.snd pass_10_c37
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_10 M_10_gt 2500 92502 57097669665984565520170024280039282361035725559494109835 (by omega)
    (by rw [show 92502 - 1 = 92501 by rfl]; exact fac_10_37.symm)
  rw [show 92502 - 1 + 2500 = 95001 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_10_39 : (97501).factorial % M_10 = 622842070782524782530447934827763388629319476438590297240 := by
  have h := congrArg Prod.snd pass_10_c38
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_10 M_10_gt 2500 95002 2108158230321968287557516051634490970985619309070059802235 (by omega)
    (by rw [show 95002 - 1 = 95001 by rfl]; exact fac_10_38.symm)
  rw [show 95002 - 1 + 2500 = 97501 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_10_40 : (100001).factorial % M_10 = 1716230026225803005033171838603263569051428455847988656125 := by
  have h := congrArg Prod.snd pass_10_c39
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_10 M_10_gt 2500 97502 622842070782524782530447934827763388629319476438590297240 (by omega)
    (by rw [show 97502 - 1 = 97501 by rfl]; exact fac_10_39.symm)
  rw [show 97502 - 1 + 2500 = 100001 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_10_41 : (102501).factorial % M_10 = 1659354838308058476352401203923375532410178996490841969953 := by
  have h := congrArg Prod.snd pass_10_c40
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_10 M_10_gt 2500 100002 1716230026225803005033171838603263569051428455847988656125 (by omega)
    (by rw [show 100002 - 1 = 100001 by rfl]; exact fac_10_40.symm)
  rw [show 100002 - 1 + 2500 = 102501 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_10_42 : (105001).factorial % M_10 = 1189509263345686078629177729723849717539049975894662594891 := by
  have h := congrArg Prod.snd pass_10_c41
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_10 M_10_gt 2500 102502 1659354838308058476352401203923375532410178996490841969953 (by omega)
    (by rw [show 102502 - 1 = 102501 by rfl]; exact fac_10_41.symm)
  rw [show 102502 - 1 + 2500 = 105001 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_10_43 : (107501).factorial % M_10 = 1223239156929312778557688143044529657708565535266010274760 := by
  have h := congrArg Prod.snd pass_10_c42
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_10 M_10_gt 2500 105002 1189509263345686078629177729723849717539049975894662594891 (by omega)
    (by rw [show 105002 - 1 = 105001 by rfl]; exact fac_10_42.symm)
  rw [show 105002 - 1 + 2500 = 107501 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_10_44 : (110001).factorial % M_10 = 1680242513987829461915494540748579205852747615538668855437 := by
  have h := congrArg Prod.snd pass_10_c43
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_10 M_10_gt 2500 107502 1223239156929312778557688143044529657708565535266010274760 (by omega)
    (by rw [show 107502 - 1 = 107501 by rfl]; exact fac_10_43.symm)
  rw [show 107502 - 1 + 2500 = 110001 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_10_45 : (112501).factorial % M_10 = 1737434922326693703664545995198730342055903978690007382464 := by
  have h := congrArg Prod.snd pass_10_c44
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_10 M_10_gt 2500 110002 1680242513987829461915494540748579205852747615538668855437 (by omega)
    (by rw [show 110002 - 1 = 110001 by rfl]; exact fac_10_44.symm)
  rw [show 110002 - 1 + 2500 = 112501 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_10_46 : (115001).factorial % M_10 = 131676324729710034727920791393740241757916529959928602219 := by
  have h := congrArg Prod.snd pass_10_c45
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_10 M_10_gt 2500 112502 1737434922326693703664545995198730342055903978690007382464 (by omega)
    (by rw [show 112502 - 1 = 112501 by rfl]; exact fac_10_45.symm)
  rw [show 112502 - 1 + 2500 = 115001 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_10_47 : (117501).factorial % M_10 = 1709691380409057695446100444204238045114068111020760917394 := by
  have h := congrArg Prod.snd pass_10_c46
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_10 M_10_gt 2500 115002 131676324729710034727920791393740241757916529959928602219 (by omega)
    (by rw [show 115002 - 1 = 115001 by rfl]; exact fac_10_46.symm)
  rw [show 115002 - 1 + 2500 = 117501 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_10_48 : (120001).factorial % M_10 = 1491906038453302546491907617938767386045597260702694458719 := by
  have h := congrArg Prod.snd pass_10_c47
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_10 M_10_gt 2500 117502 1709691380409057695446100444204238045114068111020760917394 (by omega)
    (by rw [show 117502 - 1 = 117501 by rfl]; exact fac_10_47.symm)
  rw [show 117502 - 1 + 2500 = 120001 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_10_49 : (122501).factorial % M_10 = 392902747215645155533022600567897383544961783298410405849 := by
  have h := congrArg Prod.snd pass_10_c48
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_10 M_10_gt 2500 120002 1491906038453302546491907617938767386045597260702694458719 (by omega)
    (by rw [show 120002 - 1 = 120001 by rfl]; exact fac_10_48.symm)
  rw [show 120002 - 1 + 2500 = 122501 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_10_50 : (125001).factorial % M_10 = 241783927067845792019051567947790205775974242017026070796 := by
  have h := congrArg Prod.snd pass_10_c49
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_10 M_10_gt 2500 122502 392902747215645155533022600567897383544961783298410405849 (by omega)
    (by rw [show 122502 - 1 = 122501 by rfl]; exact fac_10_49.symm)
  rw [show 122502 - 1 + 2500 = 125001 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_10_51 : (127501).factorial % M_10 = 2210261021940277429212473778418442229398717974219219855565 := by
  have h := congrArg Prod.snd pass_10_c50
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_10 M_10_gt 2500 125002 241783927067845792019051567947790205775974242017026070796 (by omega)
    (by rw [show 125002 - 1 = 125001 by rfl]; exact fac_10_50.symm)
  rw [show 125002 - 1 + 2500 = 127501 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_10_52 : (130001).factorial % M_10 = 191044880814869572667347232117220195889027022105453233801 := by
  have h := congrArg Prod.snd pass_10_c51
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_10 M_10_gt 2500 127502 2210261021940277429212473778418442229398717974219219855565 (by omega)
    (by rw [show 127502 - 1 = 127501 by rfl]; exact fac_10_51.symm)
  rw [show 127502 - 1 + 2500 = 130001 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_10_53 : (132501).factorial % M_10 = 1810128703871027051822379628105550832280724201726539331900 := by
  have h := congrArg Prod.snd pass_10_c52
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_10 M_10_gt 2500 130002 191044880814869572667347232117220195889027022105453233801 (by omega)
    (by rw [show 130002 - 1 = 130001 by rfl]; exact fac_10_52.symm)
  rw [show 130002 - 1 + 2500 = 132501 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_10_54 : (135001).factorial % M_10 = 1481718645926381860768604657463769415617809306908839108948 := by
  have h := congrArg Prod.snd pass_10_c53
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_10 M_10_gt 2500 132502 1810128703871027051822379628105550832280724201726539331900 (by omega)
    (by rw [show 132502 - 1 = 132501 by rfl]; exact fac_10_53.symm)
  rw [show 132502 - 1 + 2500 = 135001 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_10_55 : (137501).factorial % M_10 = 234811048629271059332391315396778052774568374133217153446 := by
  have h := congrArg Prod.snd pass_10_c54
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_10 M_10_gt 2500 135002 1481718645926381860768604657463769415617809306908839108948 (by omega)
    (by rw [show 135002 - 1 = 135001 by rfl]; exact fac_10_54.symm)
  rw [show 135002 - 1 + 2500 = 137501 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_10_56 : (140001).factorial % M_10 = 330217772223574777965554310837321079092630947275288807918 := by
  have h := congrArg Prod.snd pass_10_c55
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_10 M_10_gt 2500 137502 234811048629271059332391315396778052774568374133217153446 (by omega)
    (by rw [show 137502 - 1 = 137501 by rfl]; exact fac_10_55.symm)
  rw [show 137502 - 1 + 2500 = 140001 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_10_57 : (142501).factorial % M_10 = 437545658716430524116363908133956847012629527306981801050 := by
  have h := congrArg Prod.snd pass_10_c56
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_10 M_10_gt 2500 140002 330217772223574777965554310837321079092630947275288807918 (by omega)
    (by rw [show 140002 - 1 = 140001 by rfl]; exact fac_10_56.symm)
  rw [show 140002 - 1 + 2500 = 142501 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_10_58 : (145001).factorial % M_10 = 86913163600266890677067315799906546183508882060035476586 := by
  have h := congrArg Prod.snd pass_10_c57
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_10 M_10_gt 2500 142502 437545658716430524116363908133956847012629527306981801050 (by omega)
    (by rw [show 142502 - 1 = 142501 by rfl]; exact fac_10_57.symm)
  rw [show 142502 - 1 + 2500 = 145001 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_10_59 : (147501).factorial % M_10 = 628195508934748668441940906652379183691867307013429692109 := by
  have h := congrArg Prod.snd pass_10_c58
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_10 M_10_gt 2500 145002 86913163600266890677067315799906546183508882060035476586 (by omega)
    (by rw [show 145002 - 1 = 145001 by rfl]; exact fac_10_58.symm)
  rw [show 145002 - 1 + 2500 = 147501 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_10_60 : (150001).factorial % M_10 = 811347935269930569669592552975226904764792738549099824925 := by
  have h := congrArg Prod.snd pass_10_c59
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_10 M_10_gt 2500 147502 628195508934748668441940906652379183691867307013429692109 (by omega)
    (by rw [show 147502 - 1 = 147501 by rfl]; exact fac_10_59.symm)
  rw [show 147502 - 1 + 2500 = 150001 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_10_61 : (152501).factorial % M_10 = 2210539820454584656477890541798383157321063301992222298889 := by
  have h := congrArg Prod.snd pass_10_c60
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_10 M_10_gt 2500 150002 811347935269930569669592552975226904764792738549099824925 (by omega)
    (by rw [show 150002 - 1 = 150001 by rfl]; exact fac_10_60.symm)
  rw [show 150002 - 1 + 2500 = 152501 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_10_62 : (155001).factorial % M_10 = 728848244450692021821166742452100256838755173126018482151 := by
  have h := congrArg Prod.snd pass_10_c61
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_10 M_10_gt 2500 152502 2210539820454584656477890541798383157321063301992222298889 (by omega)
    (by rw [show 152502 - 1 = 152501 by rfl]; exact fac_10_61.symm)
  rw [show 152502 - 1 + 2500 = 155001 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_10_63 : (157501).factorial % M_10 = 132715867471421962612214448514895033848404248049867973243 := by
  have h := congrArg Prod.snd pass_10_c62
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_10 M_10_gt 2500 155002 728848244450692021821166742452100256838755173126018482151 (by omega)
    (by rw [show 155002 - 1 = 155001 by rfl]; exact fac_10_62.symm)
  rw [show 155002 - 1 + 2500 = 157501 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_10_64 : (160001).factorial % M_10 = 1748069106584846362533792209869749907250712344357888927230 := by
  have h := congrArg Prod.snd pass_10_c63
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_10 M_10_gt 2500 157502 132715867471421962612214448514895033848404248049867973243 (by omega)
    (by rw [show 157502 - 1 = 157501 by rfl]; exact fac_10_63.symm)
  rw [show 157502 - 1 + 2500 = 160001 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_10_65 : (162501).factorial % M_10 = 2330837740094124337057054562278589899120638064203574106001 := by
  have h := congrArg Prod.snd pass_10_c64
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_10 M_10_gt 2500 160002 1748069106584846362533792209869749907250712344357888927230 (by omega)
    (by rw [show 160002 - 1 = 160001 by rfl]; exact fac_10_64.symm)
  rw [show 160002 - 1 + 2500 = 162501 by rfl] at hf
  exact hf.symm.trans h

private lemma solve_k10 {A B : ℕ} (hA2 : 2 ≤ A) (hA_le : A ≤ 165000) (hAB : A ≤ B)
    (hEq : A.factorial = ∏ i ∈ Finset.range 10, (B + 1 + i)) : False := by
  have hmem : A ∈ ([10, 11] : List ℕ) := by
    by_cases h0 : A < 2502
    · have hc := congrArg Prod.fst pass_10_c0
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_10 M_10_gt ps_10 10 ps_10_cov 2500 2 1 [] A B (by omega) (by rw [show 2 - 1 = 1 by rfl]; exact fac_10_0.symm) (by omega) h0 hEq
      simpa [hc] using hm
    by_cases h1 : A < 5002
    · have hc := congrArg Prod.fst pass_10_c1
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_10 M_10_gt ps_10 10 ps_10_cov 2500 2502 1832743123294162661721689390177844546633459275512078916375 [] A B (by omega) (by rw [show 2502 - 1 = 2501 by rfl]; exact fac_10_1.symm) (by omega) h1 hEq
      simp [hc] at hm
    by_cases h2 : A < 7502
    · have hc := congrArg Prod.fst pass_10_c2
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_10 M_10_gt ps_10 10 ps_10_cov 2500 5002 1782521127631916640975786390793354891694291243379027090668 [] A B (by omega) (by rw [show 5002 - 1 = 5001 by rfl]; exact fac_10_2.symm) (by omega) h2 hEq
      simp [hc] at hm
    by_cases h3 : A < 10002
    · have hc := congrArg Prod.fst pass_10_c3
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_10 M_10_gt ps_10 10 ps_10_cov 2500 7502 184989778316057457044989654152483966140502806203066009140 [] A B (by omega) (by rw [show 7502 - 1 = 7501 by rfl]; exact fac_10_3.symm) (by omega) h3 hEq
      simp [hc] at hm
    by_cases h4 : A < 12502
    · have hc := congrArg Prod.fst pass_10_c4
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_10 M_10_gt ps_10 10 ps_10_cov 2500 10002 1582948460322183400432332270740451011419630810422218896857 [] A B (by omega) (by rw [show 10002 - 1 = 10001 by rfl]; exact fac_10_4.symm) (by omega) h4 hEq
      simp [hc] at hm
    by_cases h5 : A < 15002
    · have hc := congrArg Prod.fst pass_10_c5
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_10 M_10_gt ps_10 10 ps_10_cov 2500 12502 1918578192973799805829240117614723809691515999199725136966 [] A B (by omega) (by rw [show 12502 - 1 = 12501 by rfl]; exact fac_10_5.symm) (by omega) h5 hEq
      simp [hc] at hm
    by_cases h6 : A < 17502
    · have hc := congrArg Prod.fst pass_10_c6
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_10 M_10_gt ps_10 10 ps_10_cov 2500 15002 1590578605462361362270481159874787151986640284795008092478 [] A B (by omega) (by rw [show 15002 - 1 = 15001 by rfl]; exact fac_10_6.symm) (by omega) h6 hEq
      simp [hc] at hm
    by_cases h7 : A < 20002
    · have hc := congrArg Prod.fst pass_10_c7
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_10 M_10_gt ps_10 10 ps_10_cov 2500 17502 1687390984711804955739253104517591014237938909724183394019 [] A B (by omega) (by rw [show 17502 - 1 = 17501 by rfl]; exact fac_10_7.symm) (by omega) h7 hEq
      simp [hc] at hm
    by_cases h8 : A < 22502
    · have hc := congrArg Prod.fst pass_10_c8
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_10 M_10_gt ps_10 10 ps_10_cov 2500 20002 21556140893344465141046710458956849038325017678190642848 [] A B (by omega) (by rw [show 20002 - 1 = 20001 by rfl]; exact fac_10_8.symm) (by omega) h8 hEq
      simp [hc] at hm
    by_cases h9 : A < 25002
    · have hc := congrArg Prod.fst pass_10_c9
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_10 M_10_gt ps_10 10 ps_10_cov 2500 22502 564053264832270540445580817026663870342253337829049574187 [] A B (by omega) (by rw [show 22502 - 1 = 22501 by rfl]; exact fac_10_9.symm) (by omega) h9 hEq
      simp [hc] at hm
    by_cases h10 : A < 27502
    · have hc := congrArg Prod.fst pass_10_c10
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_10 M_10_gt ps_10 10 ps_10_cov 2500 25002 1737996909081383109152779784882567295728174152434550619409 [] A B (by omega) (by rw [show 25002 - 1 = 25001 by rfl]; exact fac_10_10.symm) (by omega) h10 hEq
      simp [hc] at hm
    by_cases h11 : A < 30002
    · have hc := congrArg Prod.fst pass_10_c11
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_10 M_10_gt ps_10 10 ps_10_cov 2500 27502 900785010310522677576632253072663164748831563069641956635 [] A B (by omega) (by rw [show 27502 - 1 = 27501 by rfl]; exact fac_10_11.symm) (by omega) h11 hEq
      simp [hc] at hm
    by_cases h12 : A < 32502
    · have hc := congrArg Prod.fst pass_10_c12
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_10 M_10_gt ps_10 10 ps_10_cov 2500 30002 1344365553836692818298786978151507166470394232810292975297 [] A B (by omega) (by rw [show 30002 - 1 = 30001 by rfl]; exact fac_10_12.symm) (by omega) h12 hEq
      simp [hc] at hm
    by_cases h13 : A < 35002
    · have hc := congrArg Prod.fst pass_10_c13
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_10 M_10_gt ps_10 10 ps_10_cov 2500 32502 1717642322229864343562008583062626387822653863040535716462 [] A B (by omega) (by rw [show 32502 - 1 = 32501 by rfl]; exact fac_10_13.symm) (by omega) h13 hEq
      simp [hc] at hm
    by_cases h14 : A < 37502
    · have hc := congrArg Prod.fst pass_10_c14
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_10 M_10_gt ps_10 10 ps_10_cov 2500 35002 1881584330705114935803977834638506985452973540174787848915 [] A B (by omega) (by rw [show 35002 - 1 = 35001 by rfl]; exact fac_10_14.symm) (by omega) h14 hEq
      simp [hc] at hm
    by_cases h15 : A < 40002
    · have hc := congrArg Prod.fst pass_10_c15
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_10 M_10_gt ps_10 10 ps_10_cov 2500 37502 1848116197334040852674950994227571593478246904540011424213 [] A B (by omega) (by rw [show 37502 - 1 = 37501 by rfl]; exact fac_10_15.symm) (by omega) h15 hEq
      simp [hc] at hm
    by_cases h16 : A < 42502
    · have hc := congrArg Prod.fst pass_10_c16
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_10 M_10_gt ps_10 10 ps_10_cov 2500 40002 890949265248923314163878279254115010960563905456324739856 [] A B (by omega) (by rw [show 40002 - 1 = 40001 by rfl]; exact fac_10_16.symm) (by omega) h16 hEq
      simp [hc] at hm
    by_cases h17 : A < 45002
    · have hc := congrArg Prod.fst pass_10_c17
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_10 M_10_gt ps_10 10 ps_10_cov 2500 42502 1305946850104540478784340512819519969463581421329902152218 [] A B (by omega) (by rw [show 42502 - 1 = 42501 by rfl]; exact fac_10_17.symm) (by omega) h17 hEq
      simp [hc] at hm
    by_cases h18 : A < 47502
    · have hc := congrArg Prod.fst pass_10_c18
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_10 M_10_gt ps_10 10 ps_10_cov 2500 45002 1054964090587218842660882929345469288112186907772608005300 [] A B (by omega) (by rw [show 45002 - 1 = 45001 by rfl]; exact fac_10_18.symm) (by omega) h18 hEq
      simp [hc] at hm
    by_cases h19 : A < 50002
    · have hc := congrArg Prod.fst pass_10_c19
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_10 M_10_gt ps_10 10 ps_10_cov 2500 47502 1879440445072763652782027080790626665472944856702804905575 [] A B (by omega) (by rw [show 47502 - 1 = 47501 by rfl]; exact fac_10_19.symm) (by omega) h19 hEq
      simp [hc] at hm
    by_cases h20 : A < 52502
    · have hc := congrArg Prod.fst pass_10_c20
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_10 M_10_gt ps_10 10 ps_10_cov 2500 50002 2063847452133003302437851795021238099521161059444025950956 [] A B (by omega) (by rw [show 50002 - 1 = 50001 by rfl]; exact fac_10_20.symm) (by omega) h20 hEq
      simp [hc] at hm
    by_cases h21 : A < 55002
    · have hc := congrArg Prod.fst pass_10_c21
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_10 M_10_gt ps_10 10 ps_10_cov 2500 52502 825569750284648816105375662801952113645606353892944228843 [] A B (by omega) (by rw [show 52502 - 1 = 52501 by rfl]; exact fac_10_21.symm) (by omega) h21 hEq
      simp [hc] at hm
    by_cases h22 : A < 57502
    · have hc := congrArg Prod.fst pass_10_c22
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_10 M_10_gt ps_10 10 ps_10_cov 2500 55002 1459821468539809552307701575389983954486047070236990589070 [] A B (by omega) (by rw [show 55002 - 1 = 55001 by rfl]; exact fac_10_22.symm) (by omega) h22 hEq
      simp [hc] at hm
    by_cases h23 : A < 60002
    · have hc := congrArg Prod.fst pass_10_c23
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_10 M_10_gt ps_10 10 ps_10_cov 2500 57502 108631683656179897441922563922263902010895932561878456194 [] A B (by omega) (by rw [show 57502 - 1 = 57501 by rfl]; exact fac_10_23.symm) (by omega) h23 hEq
      simp [hc] at hm
    by_cases h24 : A < 62502
    · have hc := congrArg Prod.fst pass_10_c24
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_10 M_10_gt ps_10 10 ps_10_cov 2500 60002 1881261364417881303466511397046880683306774023508038881014 [] A B (by omega) (by rw [show 60002 - 1 = 60001 by rfl]; exact fac_10_24.symm) (by omega) h24 hEq
      simp [hc] at hm
    by_cases h25 : A < 65002
    · have hc := congrArg Prod.fst pass_10_c25
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_10 M_10_gt ps_10 10 ps_10_cov 2500 62502 207074347622586654251646298090470994128810980945196513433 [] A B (by omega) (by rw [show 62502 - 1 = 62501 by rfl]; exact fac_10_25.symm) (by omega) h25 hEq
      simp [hc] at hm
    by_cases h26 : A < 67502
    · have hc := congrArg Prod.fst pass_10_c26
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_10 M_10_gt ps_10 10 ps_10_cov 2500 65002 1740702809326273841339762205716755170252302364038673259259 [] A B (by omega) (by rw [show 65002 - 1 = 65001 by rfl]; exact fac_10_26.symm) (by omega) h26 hEq
      simp [hc] at hm
    by_cases h27 : A < 70002
    · have hc := congrArg Prod.fst pass_10_c27
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_10 M_10_gt ps_10 10 ps_10_cov 2500 67502 26347877887155406095620455085919214182510901242559356999 [] A B (by omega) (by rw [show 67502 - 1 = 67501 by rfl]; exact fac_10_27.symm) (by omega) h27 hEq
      simp [hc] at hm
    by_cases h28 : A < 72502
    · have hc := congrArg Prod.fst pass_10_c28
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_10 M_10_gt ps_10 10 ps_10_cov 2500 70002 2288322991899032740808426567775041385664865374227327301407 [] A B (by omega) (by rw [show 70002 - 1 = 70001 by rfl]; exact fac_10_28.symm) (by omega) h28 hEq
      simp [hc] at hm
    by_cases h29 : A < 75002
    · have hc := congrArg Prod.fst pass_10_c29
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_10 M_10_gt ps_10 10 ps_10_cov 2500 72502 1587688398436700639972195970769816438262346446904261188078 [] A B (by omega) (by rw [show 72502 - 1 = 72501 by rfl]; exact fac_10_29.symm) (by omega) h29 hEq
      simp [hc] at hm
    by_cases h30 : A < 77502
    · have hc := congrArg Prod.fst pass_10_c30
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_10 M_10_gt ps_10 10 ps_10_cov 2500 75002 1532898340713003162932075684986792138907147348952555578504 [] A B (by omega) (by rw [show 75002 - 1 = 75001 by rfl]; exact fac_10_30.symm) (by omega) h30 hEq
      simp [hc] at hm
    by_cases h31 : A < 80002
    · have hc := congrArg Prod.fst pass_10_c31
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_10 M_10_gt ps_10 10 ps_10_cov 2500 77502 2402111931235382631853570451374570391180849698387412858303 [] A B (by omega) (by rw [show 77502 - 1 = 77501 by rfl]; exact fac_10_31.symm) (by omega) h31 hEq
      simp [hc] at hm
    by_cases h32 : A < 82502
    · have hc := congrArg Prod.fst pass_10_c32
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_10 M_10_gt ps_10 10 ps_10_cov 2500 80002 122898830675440127979628700567366110328394786573504651200 [] A B (by omega) (by rw [show 80002 - 1 = 80001 by rfl]; exact fac_10_32.symm) (by omega) h32 hEq
      simp [hc] at hm
    by_cases h33 : A < 85002
    · have hc := congrArg Prod.fst pass_10_c33
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_10 M_10_gt ps_10 10 ps_10_cov 2500 82502 915431322382314314016057783692581650306694300162520562701 [] A B (by omega) (by rw [show 82502 - 1 = 82501 by rfl]; exact fac_10_33.symm) (by omega) h33 hEq
      simp [hc] at hm
    by_cases h34 : A < 87502
    · have hc := congrArg Prod.fst pass_10_c34
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_10 M_10_gt ps_10 10 ps_10_cov 2500 85002 303211185102181380368166466091975424814500771206339287384 [] A B (by omega) (by rw [show 85002 - 1 = 85001 by rfl]; exact fac_10_34.symm) (by omega) h34 hEq
      simp [hc] at hm
    by_cases h35 : A < 90002
    · have hc := congrArg Prod.fst pass_10_c35
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_10 M_10_gt ps_10 10 ps_10_cov 2500 87502 1980862167656929539795711581521249398811224250625329228512 [] A B (by omega) (by rw [show 87502 - 1 = 87501 by rfl]; exact fac_10_35.symm) (by omega) h35 hEq
      simp [hc] at hm
    by_cases h36 : A < 92502
    · have hc := congrArg Prod.fst pass_10_c36
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_10 M_10_gt ps_10 10 ps_10_cov 2500 90002 2118852343651687089450942883812477770769993017405338465670 [] A B (by omega) (by rw [show 90002 - 1 = 90001 by rfl]; exact fac_10_36.symm) (by omega) h36 hEq
      simp [hc] at hm
    by_cases h37 : A < 95002
    · have hc := congrArg Prod.fst pass_10_c37
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_10 M_10_gt ps_10 10 ps_10_cov 2500 92502 57097669665984565520170024280039282361035725559494109835 [] A B (by omega) (by rw [show 92502 - 1 = 92501 by rfl]; exact fac_10_37.symm) (by omega) h37 hEq
      simp [hc] at hm
    by_cases h38 : A < 97502
    · have hc := congrArg Prod.fst pass_10_c38
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_10 M_10_gt ps_10 10 ps_10_cov 2500 95002 2108158230321968287557516051634490970985619309070059802235 [] A B (by omega) (by rw [show 95002 - 1 = 95001 by rfl]; exact fac_10_38.symm) (by omega) h38 hEq
      simp [hc] at hm
    by_cases h39 : A < 100002
    · have hc := congrArg Prod.fst pass_10_c39
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_10 M_10_gt ps_10 10 ps_10_cov 2500 97502 622842070782524782530447934827763388629319476438590297240 [] A B (by omega) (by rw [show 97502 - 1 = 97501 by rfl]; exact fac_10_39.symm) (by omega) h39 hEq
      simp [hc] at hm
    by_cases h40 : A < 102502
    · have hc := congrArg Prod.fst pass_10_c40
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_10 M_10_gt ps_10 10 ps_10_cov 2500 100002 1716230026225803005033171838603263569051428455847988656125 [] A B (by omega) (by rw [show 100002 - 1 = 100001 by rfl]; exact fac_10_40.symm) (by omega) h40 hEq
      simp [hc] at hm
    by_cases h41 : A < 105002
    · have hc := congrArg Prod.fst pass_10_c41
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_10 M_10_gt ps_10 10 ps_10_cov 2500 102502 1659354838308058476352401203923375532410178996490841969953 [] A B (by omega) (by rw [show 102502 - 1 = 102501 by rfl]; exact fac_10_41.symm) (by omega) h41 hEq
      simp [hc] at hm
    by_cases h42 : A < 107502
    · have hc := congrArg Prod.fst pass_10_c42
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_10 M_10_gt ps_10 10 ps_10_cov 2500 105002 1189509263345686078629177729723849717539049975894662594891 [] A B (by omega) (by rw [show 105002 - 1 = 105001 by rfl]; exact fac_10_42.symm) (by omega) h42 hEq
      simp [hc] at hm
    by_cases h43 : A < 110002
    · have hc := congrArg Prod.fst pass_10_c43
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_10 M_10_gt ps_10 10 ps_10_cov 2500 107502 1223239156929312778557688143044529657708565535266010274760 [] A B (by omega) (by rw [show 107502 - 1 = 107501 by rfl]; exact fac_10_43.symm) (by omega) h43 hEq
      simp [hc] at hm
    by_cases h44 : A < 112502
    · have hc := congrArg Prod.fst pass_10_c44
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_10 M_10_gt ps_10 10 ps_10_cov 2500 110002 1680242513987829461915494540748579205852747615538668855437 [] A B (by omega) (by rw [show 110002 - 1 = 110001 by rfl]; exact fac_10_44.symm) (by omega) h44 hEq
      simp [hc] at hm
    by_cases h45 : A < 115002
    · have hc := congrArg Prod.fst pass_10_c45
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_10 M_10_gt ps_10 10 ps_10_cov 2500 112502 1737434922326693703664545995198730342055903978690007382464 [] A B (by omega) (by rw [show 112502 - 1 = 112501 by rfl]; exact fac_10_45.symm) (by omega) h45 hEq
      simp [hc] at hm
    by_cases h46 : A < 117502
    · have hc := congrArg Prod.fst pass_10_c46
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_10 M_10_gt ps_10 10 ps_10_cov 2500 115002 131676324729710034727920791393740241757916529959928602219 [] A B (by omega) (by rw [show 115002 - 1 = 115001 by rfl]; exact fac_10_46.symm) (by omega) h46 hEq
      simp [hc] at hm
    by_cases h47 : A < 120002
    · have hc := congrArg Prod.fst pass_10_c47
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_10 M_10_gt ps_10 10 ps_10_cov 2500 117502 1709691380409057695446100444204238045114068111020760917394 [] A B (by omega) (by rw [show 117502 - 1 = 117501 by rfl]; exact fac_10_47.symm) (by omega) h47 hEq
      simp [hc] at hm
    by_cases h48 : A < 122502
    · have hc := congrArg Prod.fst pass_10_c48
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_10 M_10_gt ps_10 10 ps_10_cov 2500 120002 1491906038453302546491907617938767386045597260702694458719 [] A B (by omega) (by rw [show 120002 - 1 = 120001 by rfl]; exact fac_10_48.symm) (by omega) h48 hEq
      simp [hc] at hm
    by_cases h49 : A < 125002
    · have hc := congrArg Prod.fst pass_10_c49
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_10 M_10_gt ps_10 10 ps_10_cov 2500 122502 392902747215645155533022600567897383544961783298410405849 [] A B (by omega) (by rw [show 122502 - 1 = 122501 by rfl]; exact fac_10_49.symm) (by omega) h49 hEq
      simp [hc] at hm
    by_cases h50 : A < 127502
    · have hc := congrArg Prod.fst pass_10_c50
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_10 M_10_gt ps_10 10 ps_10_cov 2500 125002 241783927067845792019051567947790205775974242017026070796 [] A B (by omega) (by rw [show 125002 - 1 = 125001 by rfl]; exact fac_10_50.symm) (by omega) h50 hEq
      simp [hc] at hm
    by_cases h51 : A < 130002
    · have hc := congrArg Prod.fst pass_10_c51
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_10 M_10_gt ps_10 10 ps_10_cov 2500 127502 2210261021940277429212473778418442229398717974219219855565 [] A B (by omega) (by rw [show 127502 - 1 = 127501 by rfl]; exact fac_10_51.symm) (by omega) h51 hEq
      simp [hc] at hm
    by_cases h52 : A < 132502
    · have hc := congrArg Prod.fst pass_10_c52
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_10 M_10_gt ps_10 10 ps_10_cov 2500 130002 191044880814869572667347232117220195889027022105453233801 [] A B (by omega) (by rw [show 130002 - 1 = 130001 by rfl]; exact fac_10_52.symm) (by omega) h52 hEq
      simp [hc] at hm
    by_cases h53 : A < 135002
    · have hc := congrArg Prod.fst pass_10_c53
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_10 M_10_gt ps_10 10 ps_10_cov 2500 132502 1810128703871027051822379628105550832280724201726539331900 [] A B (by omega) (by rw [show 132502 - 1 = 132501 by rfl]; exact fac_10_53.symm) (by omega) h53 hEq
      simp [hc] at hm
    by_cases h54 : A < 137502
    · have hc := congrArg Prod.fst pass_10_c54
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_10 M_10_gt ps_10 10 ps_10_cov 2500 135002 1481718645926381860768604657463769415617809306908839108948 [] A B (by omega) (by rw [show 135002 - 1 = 135001 by rfl]; exact fac_10_54.symm) (by omega) h54 hEq
      simp [hc] at hm
    by_cases h55 : A < 140002
    · have hc := congrArg Prod.fst pass_10_c55
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_10 M_10_gt ps_10 10 ps_10_cov 2500 137502 234811048629271059332391315396778052774568374133217153446 [] A B (by omega) (by rw [show 137502 - 1 = 137501 by rfl]; exact fac_10_55.symm) (by omega) h55 hEq
      simp [hc] at hm
    by_cases h56 : A < 142502
    · have hc := congrArg Prod.fst pass_10_c56
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_10 M_10_gt ps_10 10 ps_10_cov 2500 140002 330217772223574777965554310837321079092630947275288807918 [] A B (by omega) (by rw [show 140002 - 1 = 140001 by rfl]; exact fac_10_56.symm) (by omega) h56 hEq
      simp [hc] at hm
    by_cases h57 : A < 145002
    · have hc := congrArg Prod.fst pass_10_c57
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_10 M_10_gt ps_10 10 ps_10_cov 2500 142502 437545658716430524116363908133956847012629527306981801050 [] A B (by omega) (by rw [show 142502 - 1 = 142501 by rfl]; exact fac_10_57.symm) (by omega) h57 hEq
      simp [hc] at hm
    by_cases h58 : A < 147502
    · have hc := congrArg Prod.fst pass_10_c58
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_10 M_10_gt ps_10 10 ps_10_cov 2500 145002 86913163600266890677067315799906546183508882060035476586 [] A B (by omega) (by rw [show 145002 - 1 = 145001 by rfl]; exact fac_10_58.symm) (by omega) h58 hEq
      simp [hc] at hm
    by_cases h59 : A < 150002
    · have hc := congrArg Prod.fst pass_10_c59
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_10 M_10_gt ps_10 10 ps_10_cov 2500 147502 628195508934748668441940906652379183691867307013429692109 [] A B (by omega) (by rw [show 147502 - 1 = 147501 by rfl]; exact fac_10_59.symm) (by omega) h59 hEq
      simp [hc] at hm
    by_cases h60 : A < 152502
    · have hc := congrArg Prod.fst pass_10_c60
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_10 M_10_gt ps_10 10 ps_10_cov 2500 150002 811347935269930569669592552975226904764792738549099824925 [] A B (by omega) (by rw [show 150002 - 1 = 150001 by rfl]; exact fac_10_60.symm) (by omega) h60 hEq
      simp [hc] at hm
    by_cases h61 : A < 155002
    · have hc := congrArg Prod.fst pass_10_c61
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_10 M_10_gt ps_10 10 ps_10_cov 2500 152502 2210539820454584656477890541798383157321063301992222298889 [] A B (by omega) (by rw [show 152502 - 1 = 152501 by rfl]; exact fac_10_61.symm) (by omega) h61 hEq
      simp [hc] at hm
    by_cases h62 : A < 157502
    · have hc := congrArg Prod.fst pass_10_c62
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_10 M_10_gt ps_10 10 ps_10_cov 2500 155002 728848244450692021821166742452100256838755173126018482151 [] A B (by omega) (by rw [show 155002 - 1 = 155001 by rfl]; exact fac_10_62.symm) (by omega) h62 hEq
      simp [hc] at hm
    by_cases h63 : A < 160002
    · have hc := congrArg Prod.fst pass_10_c63
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_10 M_10_gt ps_10 10 ps_10_cov 2500 157502 132715867471421962612214448514895033848404248049867973243 [] A B (by omega) (by rw [show 157502 - 1 = 157501 by rfl]; exact fac_10_63.symm) (by omega) h63 hEq
      simp [hc] at hm
    by_cases h64 : A < 162502
    · have hc := congrArg Prod.fst pass_10_c64
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_10 M_10_gt ps_10 10 ps_10_cov 2500 160002 1748069106584846362533792209869749907250712344357888927230 [] A B (by omega) (by rw [show 160002 - 1 = 160001 by rfl]; exact fac_10_64.symm) (by omega) h64 hEq
      simp [hc] at hm
    have hc := congrArg Prod.fst pass_10_c65
    rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
    have hm := filterLeafPassMulti_mem M_10 M_10_gt ps_10 10 ps_10_cov 2499 162502 2330837740094124337057054562278589899120638064203574106001 [] A B (by omega) (by rw [show 162502 - 1 = 162501 by rfl]; exact fac_10_65.symm) (by omega) (by omega) hEq
    simp [hc] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  have hlt : A.factorial < ∏ i ∈ Finset.range 10, (A + 1 + i) := by rcases hmem with rfl | rfl <;> decide
  have hge : ∏ i ∈ Finset.range 10, (A + 1 + i) ≤ A.factorial := by
    rw [hEq]
    exact Finset.prod_le_prod' fun i _ => by omega
  omega

private lemma cov_13_00 : allCover leaf_13_00 13 165049 6 165049 0 = true := by
  have hcov : allCoverOdd leaf_13_00 13 165049 6 82519 0 = true := by
    have h0 := leaf_13_00_c0
    have h1 : allCoverOdd leaf_13_00 13 165049 6 8000 0 = true := by rw [show 8000 = 4000 + 4000 by rfl, allCoverOdd_add]; simp [h0, leaf_13_00_c1]
    have h2 : allCoverOdd leaf_13_00 13 165049 6 12000 0 = true := by rw [show 12000 = 8000 + 4000 by rfl, allCoverOdd_add]; simp [h1, leaf_13_00_c2]
    have h3 : allCoverOdd leaf_13_00 13 165049 6 16000 0 = true := by rw [show 16000 = 12000 + 4000 by rfl, allCoverOdd_add]; simp [h2, leaf_13_00_c3]
    have h4 : allCoverOdd leaf_13_00 13 165049 6 20000 0 = true := by rw [show 20000 = 16000 + 4000 by rfl, allCoverOdd_add]; simp [h3, leaf_13_00_c4]
    have h5 : allCoverOdd leaf_13_00 13 165049 6 24000 0 = true := by rw [show 24000 = 20000 + 4000 by rfl, allCoverOdd_add]; simp [h4, leaf_13_00_c5]
    have h6 : allCoverOdd leaf_13_00 13 165049 6 28000 0 = true := by rw [show 28000 = 24000 + 4000 by rfl, allCoverOdd_add]; simp [h5, leaf_13_00_c6]
    have h7 : allCoverOdd leaf_13_00 13 165049 6 32000 0 = true := by rw [show 32000 = 28000 + 4000 by rfl, allCoverOdd_add]; simp [h6, leaf_13_00_c7]
    have h8 : allCoverOdd leaf_13_00 13 165049 6 36000 0 = true := by rw [show 36000 = 32000 + 4000 by rfl, allCoverOdd_add]; simp [h7, leaf_13_00_c8]
    have h9 : allCoverOdd leaf_13_00 13 165049 6 40000 0 = true := by rw [show 40000 = 36000 + 4000 by rfl, allCoverOdd_add]; simp [h8, leaf_13_00_c9]
    have h10 : allCoverOdd leaf_13_00 13 165049 6 44000 0 = true := by rw [show 44000 = 40000 + 4000 by rfl, allCoverOdd_add]; simp [h9, leaf_13_00_c10]
    have h11 : allCoverOdd leaf_13_00 13 165049 6 48000 0 = true := by rw [show 48000 = 44000 + 4000 by rfl, allCoverOdd_add]; simp [h10, leaf_13_00_c11]
    have h12 : allCoverOdd leaf_13_00 13 165049 6 52000 0 = true := by rw [show 52000 = 48000 + 4000 by rfl, allCoverOdd_add]; simp [h11, leaf_13_00_c12]
    have h13 : allCoverOdd leaf_13_00 13 165049 6 56000 0 = true := by rw [show 56000 = 52000 + 4000 by rfl, allCoverOdd_add]; simp [h12, leaf_13_00_c13]
    have h14 : allCoverOdd leaf_13_00 13 165049 6 60000 0 = true := by rw [show 60000 = 56000 + 4000 by rfl, allCoverOdd_add]; simp [h13, leaf_13_00_c14]
    have h15 : allCoverOdd leaf_13_00 13 165049 6 64000 0 = true := by rw [show 64000 = 60000 + 4000 by rfl, allCoverOdd_add]; simp [h14, leaf_13_00_c15]
    have h16 : allCoverOdd leaf_13_00 13 165049 6 68000 0 = true := by rw [show 68000 = 64000 + 4000 by rfl, allCoverOdd_add]; simp [h15, leaf_13_00_c16]
    have h17 : allCoverOdd leaf_13_00 13 165049 6 72000 0 = true := by rw [show 72000 = 68000 + 4000 by rfl, allCoverOdd_add]; simp [h16, leaf_13_00_c17]
    have h18 : allCoverOdd leaf_13_00 13 165049 6 76000 0 = true := by rw [show 76000 = 72000 + 4000 by rfl, allCoverOdd_add]; simp [h17, leaf_13_00_c18]
    have h19 : allCoverOdd leaf_13_00 13 165049 6 80000 0 = true := by rw [show 80000 = 76000 + 4000 by rfl, allCoverOdd_add]; simp [h18, leaf_13_00_c19]
    have h20 : allCoverOdd leaf_13_00 13 165049 6 82519 0 = true := by rw [show 82519 = 80000 + 2519 by rfl, allCoverOdd_add]; simp [h19, leaf_13_00_c20]
    exact h20
  exact allCover_of_odd leaf_13_00 13 165049 6 (by decide) (by simp) leaf_13_00_zero hcov

private lemma cov_13_01 : allCover leaf_13_01 13 165707 6 165707 0 = true := by
  have hcov : allCoverOdd leaf_13_01 13 165707 6 82848 0 = true := by
    have h0 := leaf_13_01_c0
    have h1 : allCoverOdd leaf_13_01 13 165707 6 8000 0 = true := by rw [show 8000 = 4000 + 4000 by rfl, allCoverOdd_add]; simp [h0, leaf_13_01_c1]
    have h2 : allCoverOdd leaf_13_01 13 165707 6 12000 0 = true := by rw [show 12000 = 8000 + 4000 by rfl, allCoverOdd_add]; simp [h1, leaf_13_01_c2]
    have h3 : allCoverOdd leaf_13_01 13 165707 6 16000 0 = true := by rw [show 16000 = 12000 + 4000 by rfl, allCoverOdd_add]; simp [h2, leaf_13_01_c3]
    have h4 : allCoverOdd leaf_13_01 13 165707 6 20000 0 = true := by rw [show 20000 = 16000 + 4000 by rfl, allCoverOdd_add]; simp [h3, leaf_13_01_c4]
    have h5 : allCoverOdd leaf_13_01 13 165707 6 24000 0 = true := by rw [show 24000 = 20000 + 4000 by rfl, allCoverOdd_add]; simp [h4, leaf_13_01_c5]
    have h6 : allCoverOdd leaf_13_01 13 165707 6 28000 0 = true := by rw [show 28000 = 24000 + 4000 by rfl, allCoverOdd_add]; simp [h5, leaf_13_01_c6]
    have h7 : allCoverOdd leaf_13_01 13 165707 6 32000 0 = true := by rw [show 32000 = 28000 + 4000 by rfl, allCoverOdd_add]; simp [h6, leaf_13_01_c7]
    have h8 : allCoverOdd leaf_13_01 13 165707 6 36000 0 = true := by rw [show 36000 = 32000 + 4000 by rfl, allCoverOdd_add]; simp [h7, leaf_13_01_c8]
    have h9 : allCoverOdd leaf_13_01 13 165707 6 40000 0 = true := by rw [show 40000 = 36000 + 4000 by rfl, allCoverOdd_add]; simp [h8, leaf_13_01_c9]
    have h10 : allCoverOdd leaf_13_01 13 165707 6 44000 0 = true := by rw [show 44000 = 40000 + 4000 by rfl, allCoverOdd_add]; simp [h9, leaf_13_01_c10]
    have h11 : allCoverOdd leaf_13_01 13 165707 6 48000 0 = true := by rw [show 48000 = 44000 + 4000 by rfl, allCoverOdd_add]; simp [h10, leaf_13_01_c11]
    have h12 : allCoverOdd leaf_13_01 13 165707 6 52000 0 = true := by rw [show 52000 = 48000 + 4000 by rfl, allCoverOdd_add]; simp [h11, leaf_13_01_c12]
    have h13 : allCoverOdd leaf_13_01 13 165707 6 56000 0 = true := by rw [show 56000 = 52000 + 4000 by rfl, allCoverOdd_add]; simp [h12, leaf_13_01_c13]
    have h14 : allCoverOdd leaf_13_01 13 165707 6 60000 0 = true := by rw [show 60000 = 56000 + 4000 by rfl, allCoverOdd_add]; simp [h13, leaf_13_01_c14]
    have h15 : allCoverOdd leaf_13_01 13 165707 6 64000 0 = true := by rw [show 64000 = 60000 + 4000 by rfl, allCoverOdd_add]; simp [h14, leaf_13_01_c15]
    have h16 : allCoverOdd leaf_13_01 13 165707 6 68000 0 = true := by rw [show 68000 = 64000 + 4000 by rfl, allCoverOdd_add]; simp [h15, leaf_13_01_c16]
    have h17 : allCoverOdd leaf_13_01 13 165707 6 72000 0 = true := by rw [show 72000 = 68000 + 4000 by rfl, allCoverOdd_add]; simp [h16, leaf_13_01_c17]
    have h18 : allCoverOdd leaf_13_01 13 165707 6 76000 0 = true := by rw [show 76000 = 72000 + 4000 by rfl, allCoverOdd_add]; simp [h17, leaf_13_01_c18]
    have h19 : allCoverOdd leaf_13_01 13 165707 6 80000 0 = true := by rw [show 80000 = 76000 + 4000 by rfl, allCoverOdd_add]; simp [h18, leaf_13_01_c19]
    have h20 : allCoverOdd leaf_13_01 13 165707 6 82848 0 = true := by rw [show 82848 = 80000 + 2848 by rfl, allCoverOdd_add]; simp [h19, leaf_13_01_c20]
    exact h20
  exact allCover_of_odd leaf_13_01 13 165707 6 (by decide) (by simp) leaf_13_01_zero hcov

private lemma cov_13_02 : allCover leaf_13_02 13 165083 6 165083 0 = true := by
  have hcov : allCoverOdd leaf_13_02 13 165083 6 82536 0 = true := by
    have h0 := leaf_13_02_c0
    have h1 : allCoverOdd leaf_13_02 13 165083 6 8000 0 = true := by rw [show 8000 = 4000 + 4000 by rfl, allCoverOdd_add]; simp [h0, leaf_13_02_c1]
    have h2 : allCoverOdd leaf_13_02 13 165083 6 12000 0 = true := by rw [show 12000 = 8000 + 4000 by rfl, allCoverOdd_add]; simp [h1, leaf_13_02_c2]
    have h3 : allCoverOdd leaf_13_02 13 165083 6 16000 0 = true := by rw [show 16000 = 12000 + 4000 by rfl, allCoverOdd_add]; simp [h2, leaf_13_02_c3]
    have h4 : allCoverOdd leaf_13_02 13 165083 6 20000 0 = true := by rw [show 20000 = 16000 + 4000 by rfl, allCoverOdd_add]; simp [h3, leaf_13_02_c4]
    have h5 : allCoverOdd leaf_13_02 13 165083 6 24000 0 = true := by rw [show 24000 = 20000 + 4000 by rfl, allCoverOdd_add]; simp [h4, leaf_13_02_c5]
    have h6 : allCoverOdd leaf_13_02 13 165083 6 28000 0 = true := by rw [show 28000 = 24000 + 4000 by rfl, allCoverOdd_add]; simp [h5, leaf_13_02_c6]
    have h7 : allCoverOdd leaf_13_02 13 165083 6 32000 0 = true := by rw [show 32000 = 28000 + 4000 by rfl, allCoverOdd_add]; simp [h6, leaf_13_02_c7]
    have h8 : allCoverOdd leaf_13_02 13 165083 6 36000 0 = true := by rw [show 36000 = 32000 + 4000 by rfl, allCoverOdd_add]; simp [h7, leaf_13_02_c8]
    have h9 : allCoverOdd leaf_13_02 13 165083 6 40000 0 = true := by rw [show 40000 = 36000 + 4000 by rfl, allCoverOdd_add]; simp [h8, leaf_13_02_c9]
    have h10 : allCoverOdd leaf_13_02 13 165083 6 44000 0 = true := by rw [show 44000 = 40000 + 4000 by rfl, allCoverOdd_add]; simp [h9, leaf_13_02_c10]
    have h11 : allCoverOdd leaf_13_02 13 165083 6 48000 0 = true := by rw [show 48000 = 44000 + 4000 by rfl, allCoverOdd_add]; simp [h10, leaf_13_02_c11]
    have h12 : allCoverOdd leaf_13_02 13 165083 6 52000 0 = true := by rw [show 52000 = 48000 + 4000 by rfl, allCoverOdd_add]; simp [h11, leaf_13_02_c12]
    have h13 : allCoverOdd leaf_13_02 13 165083 6 56000 0 = true := by rw [show 56000 = 52000 + 4000 by rfl, allCoverOdd_add]; simp [h12, leaf_13_02_c13]
    have h14 : allCoverOdd leaf_13_02 13 165083 6 60000 0 = true := by rw [show 60000 = 56000 + 4000 by rfl, allCoverOdd_add]; simp [h13, leaf_13_02_c14]
    have h15 : allCoverOdd leaf_13_02 13 165083 6 64000 0 = true := by rw [show 64000 = 60000 + 4000 by rfl, allCoverOdd_add]; simp [h14, leaf_13_02_c15]
    have h16 : allCoverOdd leaf_13_02 13 165083 6 68000 0 = true := by rw [show 68000 = 64000 + 4000 by rfl, allCoverOdd_add]; simp [h15, leaf_13_02_c16]
    have h17 : allCoverOdd leaf_13_02 13 165083 6 72000 0 = true := by rw [show 72000 = 68000 + 4000 by rfl, allCoverOdd_add]; simp [h16, leaf_13_02_c17]
    have h18 : allCoverOdd leaf_13_02 13 165083 6 76000 0 = true := by rw [show 76000 = 72000 + 4000 by rfl, allCoverOdd_add]; simp [h17, leaf_13_02_c18]
    have h19 : allCoverOdd leaf_13_02 13 165083 6 80000 0 = true := by rw [show 80000 = 76000 + 4000 by rfl, allCoverOdd_add]; simp [h18, leaf_13_02_c19]
    have h20 : allCoverOdd leaf_13_02 13 165083 6 82536 0 = true := by rw [show 82536 = 80000 + 2536 by rfl, allCoverOdd_add]; simp [h19, leaf_13_02_c20]
    exact h20
  exact allCover_of_odd leaf_13_02 13 165083 6 (by decide) (by simp) leaf_13_02_zero hcov

private lemma cov_13_03 : allCover leaf_13_03 13 165001 6 165001 0 = true := by
  have hcov : allCoverOdd leaf_13_03 13 165001 6 82495 0 = true := by
    have h0 := leaf_13_03_c0
    have h1 : allCoverOdd leaf_13_03 13 165001 6 8000 0 = true := by rw [show 8000 = 4000 + 4000 by rfl, allCoverOdd_add]; simp [h0, leaf_13_03_c1]
    have h2 : allCoverOdd leaf_13_03 13 165001 6 12000 0 = true := by rw [show 12000 = 8000 + 4000 by rfl, allCoverOdd_add]; simp [h1, leaf_13_03_c2]
    have h3 : allCoverOdd leaf_13_03 13 165001 6 16000 0 = true := by rw [show 16000 = 12000 + 4000 by rfl, allCoverOdd_add]; simp [h2, leaf_13_03_c3]
    have h4 : allCoverOdd leaf_13_03 13 165001 6 20000 0 = true := by rw [show 20000 = 16000 + 4000 by rfl, allCoverOdd_add]; simp [h3, leaf_13_03_c4]
    have h5 : allCoverOdd leaf_13_03 13 165001 6 24000 0 = true := by rw [show 24000 = 20000 + 4000 by rfl, allCoverOdd_add]; simp [h4, leaf_13_03_c5]
    have h6 : allCoverOdd leaf_13_03 13 165001 6 28000 0 = true := by rw [show 28000 = 24000 + 4000 by rfl, allCoverOdd_add]; simp [h5, leaf_13_03_c6]
    have h7 : allCoverOdd leaf_13_03 13 165001 6 32000 0 = true := by rw [show 32000 = 28000 + 4000 by rfl, allCoverOdd_add]; simp [h6, leaf_13_03_c7]
    have h8 : allCoverOdd leaf_13_03 13 165001 6 36000 0 = true := by rw [show 36000 = 32000 + 4000 by rfl, allCoverOdd_add]; simp [h7, leaf_13_03_c8]
    have h9 : allCoverOdd leaf_13_03 13 165001 6 40000 0 = true := by rw [show 40000 = 36000 + 4000 by rfl, allCoverOdd_add]; simp [h8, leaf_13_03_c9]
    have h10 : allCoverOdd leaf_13_03 13 165001 6 44000 0 = true := by rw [show 44000 = 40000 + 4000 by rfl, allCoverOdd_add]; simp [h9, leaf_13_03_c10]
    have h11 : allCoverOdd leaf_13_03 13 165001 6 48000 0 = true := by rw [show 48000 = 44000 + 4000 by rfl, allCoverOdd_add]; simp [h10, leaf_13_03_c11]
    have h12 : allCoverOdd leaf_13_03 13 165001 6 52000 0 = true := by rw [show 52000 = 48000 + 4000 by rfl, allCoverOdd_add]; simp [h11, leaf_13_03_c12]
    have h13 : allCoverOdd leaf_13_03 13 165001 6 56000 0 = true := by rw [show 56000 = 52000 + 4000 by rfl, allCoverOdd_add]; simp [h12, leaf_13_03_c13]
    have h14 : allCoverOdd leaf_13_03 13 165001 6 60000 0 = true := by rw [show 60000 = 56000 + 4000 by rfl, allCoverOdd_add]; simp [h13, leaf_13_03_c14]
    have h15 : allCoverOdd leaf_13_03 13 165001 6 64000 0 = true := by rw [show 64000 = 60000 + 4000 by rfl, allCoverOdd_add]; simp [h14, leaf_13_03_c15]
    have h16 : allCoverOdd leaf_13_03 13 165001 6 68000 0 = true := by rw [show 68000 = 64000 + 4000 by rfl, allCoverOdd_add]; simp [h15, leaf_13_03_c16]
    have h17 : allCoverOdd leaf_13_03 13 165001 6 72000 0 = true := by rw [show 72000 = 68000 + 4000 by rfl, allCoverOdd_add]; simp [h16, leaf_13_03_c17]
    have h18 : allCoverOdd leaf_13_03 13 165001 6 76000 0 = true := by rw [show 76000 = 72000 + 4000 by rfl, allCoverOdd_add]; simp [h17, leaf_13_03_c18]
    have h19 : allCoverOdd leaf_13_03 13 165001 6 80000 0 = true := by rw [show 80000 = 76000 + 4000 by rfl, allCoverOdd_add]; simp [h18, leaf_13_03_c19]
    have h20 : allCoverOdd leaf_13_03 13 165001 6 82495 0 = true := by rw [show 82495 = 80000 + 2495 by rfl, allCoverOdd_add]; simp [h19, leaf_13_03_c20]
    exact h20
  exact allCover_of_odd leaf_13_03 13 165001 6 (by decide) (by simp) leaf_13_03_zero hcov

private lemma cov_13_04 : allCover leaf_13_04 13 165611 6 165611 0 = true := by
  have hcov : allCoverOdd leaf_13_04 13 165611 6 82800 0 = true := by
    have h0 := leaf_13_04_c0
    have h1 : allCoverOdd leaf_13_04 13 165611 6 8000 0 = true := by rw [show 8000 = 4000 + 4000 by rfl, allCoverOdd_add]; simp [h0, leaf_13_04_c1]
    have h2 : allCoverOdd leaf_13_04 13 165611 6 12000 0 = true := by rw [show 12000 = 8000 + 4000 by rfl, allCoverOdd_add]; simp [h1, leaf_13_04_c2]
    have h3 : allCoverOdd leaf_13_04 13 165611 6 16000 0 = true := by rw [show 16000 = 12000 + 4000 by rfl, allCoverOdd_add]; simp [h2, leaf_13_04_c3]
    have h4 : allCoverOdd leaf_13_04 13 165611 6 20000 0 = true := by rw [show 20000 = 16000 + 4000 by rfl, allCoverOdd_add]; simp [h3, leaf_13_04_c4]
    have h5 : allCoverOdd leaf_13_04 13 165611 6 24000 0 = true := by rw [show 24000 = 20000 + 4000 by rfl, allCoverOdd_add]; simp [h4, leaf_13_04_c5]
    have h6 : allCoverOdd leaf_13_04 13 165611 6 28000 0 = true := by rw [show 28000 = 24000 + 4000 by rfl, allCoverOdd_add]; simp [h5, leaf_13_04_c6]
    have h7 : allCoverOdd leaf_13_04 13 165611 6 32000 0 = true := by rw [show 32000 = 28000 + 4000 by rfl, allCoverOdd_add]; simp [h6, leaf_13_04_c7]
    have h8 : allCoverOdd leaf_13_04 13 165611 6 36000 0 = true := by rw [show 36000 = 32000 + 4000 by rfl, allCoverOdd_add]; simp [h7, leaf_13_04_c8]
    have h9 : allCoverOdd leaf_13_04 13 165611 6 40000 0 = true := by rw [show 40000 = 36000 + 4000 by rfl, allCoverOdd_add]; simp [h8, leaf_13_04_c9]
    have h10 : allCoverOdd leaf_13_04 13 165611 6 44000 0 = true := by rw [show 44000 = 40000 + 4000 by rfl, allCoverOdd_add]; simp [h9, leaf_13_04_c10]
    have h11 : allCoverOdd leaf_13_04 13 165611 6 48000 0 = true := by rw [show 48000 = 44000 + 4000 by rfl, allCoverOdd_add]; simp [h10, leaf_13_04_c11]
    have h12 : allCoverOdd leaf_13_04 13 165611 6 52000 0 = true := by rw [show 52000 = 48000 + 4000 by rfl, allCoverOdd_add]; simp [h11, leaf_13_04_c12]
    have h13 : allCoverOdd leaf_13_04 13 165611 6 56000 0 = true := by rw [show 56000 = 52000 + 4000 by rfl, allCoverOdd_add]; simp [h12, leaf_13_04_c13]
    have h14 : allCoverOdd leaf_13_04 13 165611 6 60000 0 = true := by rw [show 60000 = 56000 + 4000 by rfl, allCoverOdd_add]; simp [h13, leaf_13_04_c14]
    have h15 : allCoverOdd leaf_13_04 13 165611 6 64000 0 = true := by rw [show 64000 = 60000 + 4000 by rfl, allCoverOdd_add]; simp [h14, leaf_13_04_c15]
    have h16 : allCoverOdd leaf_13_04 13 165611 6 68000 0 = true := by rw [show 68000 = 64000 + 4000 by rfl, allCoverOdd_add]; simp [h15, leaf_13_04_c16]
    have h17 : allCoverOdd leaf_13_04 13 165611 6 72000 0 = true := by rw [show 72000 = 68000 + 4000 by rfl, allCoverOdd_add]; simp [h16, leaf_13_04_c17]
    have h18 : allCoverOdd leaf_13_04 13 165611 6 76000 0 = true := by rw [show 76000 = 72000 + 4000 by rfl, allCoverOdd_add]; simp [h17, leaf_13_04_c18]
    have h19 : allCoverOdd leaf_13_04 13 165611 6 80000 0 = true := by rw [show 80000 = 76000 + 4000 by rfl, allCoverOdd_add]; simp [h18, leaf_13_04_c19]
    have h20 : allCoverOdd leaf_13_04 13 165611 6 82800 0 = true := by rw [show 82800 = 80000 + 2800 by rfl, allCoverOdd_add]; simp [h19, leaf_13_04_c20]
    exact h20
  exact allCover_of_odd leaf_13_04 13 165611 6 (by decide) (by simp) leaf_13_04_zero hcov

private lemma cov_13_05 : allCover leaf_13_05 13 165587 6 165587 0 = true := by
  have hcov : allCoverOdd leaf_13_05 13 165587 6 82788 0 = true := by
    have h0 := leaf_13_05_c0
    have h1 : allCoverOdd leaf_13_05 13 165587 6 8000 0 = true := by rw [show 8000 = 4000 + 4000 by rfl, allCoverOdd_add]; simp [h0, leaf_13_05_c1]
    have h2 : allCoverOdd leaf_13_05 13 165587 6 12000 0 = true := by rw [show 12000 = 8000 + 4000 by rfl, allCoverOdd_add]; simp [h1, leaf_13_05_c2]
    have h3 : allCoverOdd leaf_13_05 13 165587 6 16000 0 = true := by rw [show 16000 = 12000 + 4000 by rfl, allCoverOdd_add]; simp [h2, leaf_13_05_c3]
    have h4 : allCoverOdd leaf_13_05 13 165587 6 20000 0 = true := by rw [show 20000 = 16000 + 4000 by rfl, allCoverOdd_add]; simp [h3, leaf_13_05_c4]
    have h5 : allCoverOdd leaf_13_05 13 165587 6 24000 0 = true := by rw [show 24000 = 20000 + 4000 by rfl, allCoverOdd_add]; simp [h4, leaf_13_05_c5]
    have h6 : allCoverOdd leaf_13_05 13 165587 6 28000 0 = true := by rw [show 28000 = 24000 + 4000 by rfl, allCoverOdd_add]; simp [h5, leaf_13_05_c6]
    have h7 : allCoverOdd leaf_13_05 13 165587 6 32000 0 = true := by rw [show 32000 = 28000 + 4000 by rfl, allCoverOdd_add]; simp [h6, leaf_13_05_c7]
    have h8 : allCoverOdd leaf_13_05 13 165587 6 36000 0 = true := by rw [show 36000 = 32000 + 4000 by rfl, allCoverOdd_add]; simp [h7, leaf_13_05_c8]
    have h9 : allCoverOdd leaf_13_05 13 165587 6 40000 0 = true := by rw [show 40000 = 36000 + 4000 by rfl, allCoverOdd_add]; simp [h8, leaf_13_05_c9]
    have h10 : allCoverOdd leaf_13_05 13 165587 6 44000 0 = true := by rw [show 44000 = 40000 + 4000 by rfl, allCoverOdd_add]; simp [h9, leaf_13_05_c10]
    have h11 : allCoverOdd leaf_13_05 13 165587 6 48000 0 = true := by rw [show 48000 = 44000 + 4000 by rfl, allCoverOdd_add]; simp [h10, leaf_13_05_c11]
    have h12 : allCoverOdd leaf_13_05 13 165587 6 52000 0 = true := by rw [show 52000 = 48000 + 4000 by rfl, allCoverOdd_add]; simp [h11, leaf_13_05_c12]
    have h13 : allCoverOdd leaf_13_05 13 165587 6 56000 0 = true := by rw [show 56000 = 52000 + 4000 by rfl, allCoverOdd_add]; simp [h12, leaf_13_05_c13]
    have h14 : allCoverOdd leaf_13_05 13 165587 6 60000 0 = true := by rw [show 60000 = 56000 + 4000 by rfl, allCoverOdd_add]; simp [h13, leaf_13_05_c14]
    have h15 : allCoverOdd leaf_13_05 13 165587 6 64000 0 = true := by rw [show 64000 = 60000 + 4000 by rfl, allCoverOdd_add]; simp [h14, leaf_13_05_c15]
    have h16 : allCoverOdd leaf_13_05 13 165587 6 68000 0 = true := by rw [show 68000 = 64000 + 4000 by rfl, allCoverOdd_add]; simp [h15, leaf_13_05_c16]
    have h17 : allCoverOdd leaf_13_05 13 165587 6 72000 0 = true := by rw [show 72000 = 68000 + 4000 by rfl, allCoverOdd_add]; simp [h16, leaf_13_05_c17]
    have h18 : allCoverOdd leaf_13_05 13 165587 6 76000 0 = true := by rw [show 76000 = 72000 + 4000 by rfl, allCoverOdd_add]; simp [h17, leaf_13_05_c18]
    have h19 : allCoverOdd leaf_13_05 13 165587 6 80000 0 = true := by rw [show 80000 = 76000 + 4000 by rfl, allCoverOdd_add]; simp [h18, leaf_13_05_c19]
    have h20 : allCoverOdd leaf_13_05 13 165587 6 82788 0 = true := by rw [show 82788 = 80000 + 2788 by rfl, allCoverOdd_add]; simp [h19, leaf_13_05_c20]
    exact h20
  exact allCover_of_odd leaf_13_05 13 165587 6 (by decide) (by simp) leaf_13_05_zero hcov

private lemma cov_13_06 : allCover leaf_13_06 13 165089 6 165089 0 = true := by
  have hcov : allCoverOdd leaf_13_06 13 165089 6 82539 0 = true := by
    have h0 := leaf_13_06_c0
    have h1 : allCoverOdd leaf_13_06 13 165089 6 8000 0 = true := by rw [show 8000 = 4000 + 4000 by rfl, allCoverOdd_add]; simp [h0, leaf_13_06_c1]
    have h2 : allCoverOdd leaf_13_06 13 165089 6 12000 0 = true := by rw [show 12000 = 8000 + 4000 by rfl, allCoverOdd_add]; simp [h1, leaf_13_06_c2]
    have h3 : allCoverOdd leaf_13_06 13 165089 6 16000 0 = true := by rw [show 16000 = 12000 + 4000 by rfl, allCoverOdd_add]; simp [h2, leaf_13_06_c3]
    have h4 : allCoverOdd leaf_13_06 13 165089 6 20000 0 = true := by rw [show 20000 = 16000 + 4000 by rfl, allCoverOdd_add]; simp [h3, leaf_13_06_c4]
    have h5 : allCoverOdd leaf_13_06 13 165089 6 24000 0 = true := by rw [show 24000 = 20000 + 4000 by rfl, allCoverOdd_add]; simp [h4, leaf_13_06_c5]
    have h6 : allCoverOdd leaf_13_06 13 165089 6 28000 0 = true := by rw [show 28000 = 24000 + 4000 by rfl, allCoverOdd_add]; simp [h5, leaf_13_06_c6]
    have h7 : allCoverOdd leaf_13_06 13 165089 6 32000 0 = true := by rw [show 32000 = 28000 + 4000 by rfl, allCoverOdd_add]; simp [h6, leaf_13_06_c7]
    have h8 : allCoverOdd leaf_13_06 13 165089 6 36000 0 = true := by rw [show 36000 = 32000 + 4000 by rfl, allCoverOdd_add]; simp [h7, leaf_13_06_c8]
    have h9 : allCoverOdd leaf_13_06 13 165089 6 40000 0 = true := by rw [show 40000 = 36000 + 4000 by rfl, allCoverOdd_add]; simp [h8, leaf_13_06_c9]
    have h10 : allCoverOdd leaf_13_06 13 165089 6 44000 0 = true := by rw [show 44000 = 40000 + 4000 by rfl, allCoverOdd_add]; simp [h9, leaf_13_06_c10]
    have h11 : allCoverOdd leaf_13_06 13 165089 6 48000 0 = true := by rw [show 48000 = 44000 + 4000 by rfl, allCoverOdd_add]; simp [h10, leaf_13_06_c11]
    have h12 : allCoverOdd leaf_13_06 13 165089 6 52000 0 = true := by rw [show 52000 = 48000 + 4000 by rfl, allCoverOdd_add]; simp [h11, leaf_13_06_c12]
    have h13 : allCoverOdd leaf_13_06 13 165089 6 56000 0 = true := by rw [show 56000 = 52000 + 4000 by rfl, allCoverOdd_add]; simp [h12, leaf_13_06_c13]
    have h14 : allCoverOdd leaf_13_06 13 165089 6 60000 0 = true := by rw [show 60000 = 56000 + 4000 by rfl, allCoverOdd_add]; simp [h13, leaf_13_06_c14]
    have h15 : allCoverOdd leaf_13_06 13 165089 6 64000 0 = true := by rw [show 64000 = 60000 + 4000 by rfl, allCoverOdd_add]; simp [h14, leaf_13_06_c15]
    have h16 : allCoverOdd leaf_13_06 13 165089 6 68000 0 = true := by rw [show 68000 = 64000 + 4000 by rfl, allCoverOdd_add]; simp [h15, leaf_13_06_c16]
    have h17 : allCoverOdd leaf_13_06 13 165089 6 72000 0 = true := by rw [show 72000 = 68000 + 4000 by rfl, allCoverOdd_add]; simp [h16, leaf_13_06_c17]
    have h18 : allCoverOdd leaf_13_06 13 165089 6 76000 0 = true := by rw [show 76000 = 72000 + 4000 by rfl, allCoverOdd_add]; simp [h17, leaf_13_06_c18]
    have h19 : allCoverOdd leaf_13_06 13 165089 6 80000 0 = true := by rw [show 80000 = 76000 + 4000 by rfl, allCoverOdd_add]; simp [h18, leaf_13_06_c19]
    have h20 : allCoverOdd leaf_13_06 13 165089 6 82539 0 = true := by rw [show 82539 = 80000 + 2539 by rfl, allCoverOdd_add]; simp [h19, leaf_13_06_c20]
    exact h20
  exact allCover_of_odd leaf_13_06 13 165089 6 (by decide) (by simp) leaf_13_06_zero hcov

private lemma cov_13_07 : allCover leaf_13_07 13 165041 6 165041 0 = true := by
  have hcov : allCoverOdd leaf_13_07 13 165041 6 82515 0 = true := by
    have h0 := leaf_13_07_c0
    have h1 : allCoverOdd leaf_13_07 13 165041 6 8000 0 = true := by rw [show 8000 = 4000 + 4000 by rfl, allCoverOdd_add]; simp [h0, leaf_13_07_c1]
    have h2 : allCoverOdd leaf_13_07 13 165041 6 12000 0 = true := by rw [show 12000 = 8000 + 4000 by rfl, allCoverOdd_add]; simp [h1, leaf_13_07_c2]
    have h3 : allCoverOdd leaf_13_07 13 165041 6 16000 0 = true := by rw [show 16000 = 12000 + 4000 by rfl, allCoverOdd_add]; simp [h2, leaf_13_07_c3]
    have h4 : allCoverOdd leaf_13_07 13 165041 6 20000 0 = true := by rw [show 20000 = 16000 + 4000 by rfl, allCoverOdd_add]; simp [h3, leaf_13_07_c4]
    have h5 : allCoverOdd leaf_13_07 13 165041 6 24000 0 = true := by rw [show 24000 = 20000 + 4000 by rfl, allCoverOdd_add]; simp [h4, leaf_13_07_c5]
    have h6 : allCoverOdd leaf_13_07 13 165041 6 28000 0 = true := by rw [show 28000 = 24000 + 4000 by rfl, allCoverOdd_add]; simp [h5, leaf_13_07_c6]
    have h7 : allCoverOdd leaf_13_07 13 165041 6 32000 0 = true := by rw [show 32000 = 28000 + 4000 by rfl, allCoverOdd_add]; simp [h6, leaf_13_07_c7]
    have h8 : allCoverOdd leaf_13_07 13 165041 6 36000 0 = true := by rw [show 36000 = 32000 + 4000 by rfl, allCoverOdd_add]; simp [h7, leaf_13_07_c8]
    have h9 : allCoverOdd leaf_13_07 13 165041 6 40000 0 = true := by rw [show 40000 = 36000 + 4000 by rfl, allCoverOdd_add]; simp [h8, leaf_13_07_c9]
    have h10 : allCoverOdd leaf_13_07 13 165041 6 44000 0 = true := by rw [show 44000 = 40000 + 4000 by rfl, allCoverOdd_add]; simp [h9, leaf_13_07_c10]
    have h11 : allCoverOdd leaf_13_07 13 165041 6 48000 0 = true := by rw [show 48000 = 44000 + 4000 by rfl, allCoverOdd_add]; simp [h10, leaf_13_07_c11]
    have h12 : allCoverOdd leaf_13_07 13 165041 6 52000 0 = true := by rw [show 52000 = 48000 + 4000 by rfl, allCoverOdd_add]; simp [h11, leaf_13_07_c12]
    have h13 : allCoverOdd leaf_13_07 13 165041 6 56000 0 = true := by rw [show 56000 = 52000 + 4000 by rfl, allCoverOdd_add]; simp [h12, leaf_13_07_c13]
    have h14 : allCoverOdd leaf_13_07 13 165041 6 60000 0 = true := by rw [show 60000 = 56000 + 4000 by rfl, allCoverOdd_add]; simp [h13, leaf_13_07_c14]
    have h15 : allCoverOdd leaf_13_07 13 165041 6 64000 0 = true := by rw [show 64000 = 60000 + 4000 by rfl, allCoverOdd_add]; simp [h14, leaf_13_07_c15]
    have h16 : allCoverOdd leaf_13_07 13 165041 6 68000 0 = true := by rw [show 68000 = 64000 + 4000 by rfl, allCoverOdd_add]; simp [h15, leaf_13_07_c16]
    have h17 : allCoverOdd leaf_13_07 13 165041 6 72000 0 = true := by rw [show 72000 = 68000 + 4000 by rfl, allCoverOdd_add]; simp [h16, leaf_13_07_c17]
    have h18 : allCoverOdd leaf_13_07 13 165041 6 76000 0 = true := by rw [show 76000 = 72000 + 4000 by rfl, allCoverOdd_add]; simp [h17, leaf_13_07_c18]
    have h19 : allCoverOdd leaf_13_07 13 165041 6 80000 0 = true := by rw [show 80000 = 76000 + 4000 by rfl, allCoverOdd_add]; simp [h18, leaf_13_07_c19]
    have h20 : allCoverOdd leaf_13_07 13 165041 6 82515 0 = true := by rw [show 82515 = 80000 + 2515 by rfl, allCoverOdd_add]; simp [h19, leaf_13_07_c20]
    exact h20
  exact allCover_of_odd leaf_13_07 13 165041 6 (by decide) (by simp) leaf_13_07_zero hcov

private lemma cov_13_08 : allCover leaf_13_08 13 165589 6 165589 0 = true := by
  have hcov : allCoverOdd leaf_13_08 13 165589 6 82789 0 = true := by
    have h0 := leaf_13_08_c0
    have h1 : allCoverOdd leaf_13_08 13 165589 6 8000 0 = true := by rw [show 8000 = 4000 + 4000 by rfl, allCoverOdd_add]; simp [h0, leaf_13_08_c1]
    have h2 : allCoverOdd leaf_13_08 13 165589 6 12000 0 = true := by rw [show 12000 = 8000 + 4000 by rfl, allCoverOdd_add]; simp [h1, leaf_13_08_c2]
    have h3 : allCoverOdd leaf_13_08 13 165589 6 16000 0 = true := by rw [show 16000 = 12000 + 4000 by rfl, allCoverOdd_add]; simp [h2, leaf_13_08_c3]
    have h4 : allCoverOdd leaf_13_08 13 165589 6 20000 0 = true := by rw [show 20000 = 16000 + 4000 by rfl, allCoverOdd_add]; simp [h3, leaf_13_08_c4]
    have h5 : allCoverOdd leaf_13_08 13 165589 6 24000 0 = true := by rw [show 24000 = 20000 + 4000 by rfl, allCoverOdd_add]; simp [h4, leaf_13_08_c5]
    have h6 : allCoverOdd leaf_13_08 13 165589 6 28000 0 = true := by rw [show 28000 = 24000 + 4000 by rfl, allCoverOdd_add]; simp [h5, leaf_13_08_c6]
    have h7 : allCoverOdd leaf_13_08 13 165589 6 32000 0 = true := by rw [show 32000 = 28000 + 4000 by rfl, allCoverOdd_add]; simp [h6, leaf_13_08_c7]
    have h8 : allCoverOdd leaf_13_08 13 165589 6 36000 0 = true := by rw [show 36000 = 32000 + 4000 by rfl, allCoverOdd_add]; simp [h7, leaf_13_08_c8]
    have h9 : allCoverOdd leaf_13_08 13 165589 6 40000 0 = true := by rw [show 40000 = 36000 + 4000 by rfl, allCoverOdd_add]; simp [h8, leaf_13_08_c9]
    have h10 : allCoverOdd leaf_13_08 13 165589 6 44000 0 = true := by rw [show 44000 = 40000 + 4000 by rfl, allCoverOdd_add]; simp [h9, leaf_13_08_c10]
    have h11 : allCoverOdd leaf_13_08 13 165589 6 48000 0 = true := by rw [show 48000 = 44000 + 4000 by rfl, allCoverOdd_add]; simp [h10, leaf_13_08_c11]
    have h12 : allCoverOdd leaf_13_08 13 165589 6 52000 0 = true := by rw [show 52000 = 48000 + 4000 by rfl, allCoverOdd_add]; simp [h11, leaf_13_08_c12]
    have h13 : allCoverOdd leaf_13_08 13 165589 6 56000 0 = true := by rw [show 56000 = 52000 + 4000 by rfl, allCoverOdd_add]; simp [h12, leaf_13_08_c13]
    have h14 : allCoverOdd leaf_13_08 13 165589 6 60000 0 = true := by rw [show 60000 = 56000 + 4000 by rfl, allCoverOdd_add]; simp [h13, leaf_13_08_c14]
    have h15 : allCoverOdd leaf_13_08 13 165589 6 64000 0 = true := by rw [show 64000 = 60000 + 4000 by rfl, allCoverOdd_add]; simp [h14, leaf_13_08_c15]
    have h16 : allCoverOdd leaf_13_08 13 165589 6 68000 0 = true := by rw [show 68000 = 64000 + 4000 by rfl, allCoverOdd_add]; simp [h15, leaf_13_08_c16]
    have h17 : allCoverOdd leaf_13_08 13 165589 6 72000 0 = true := by rw [show 72000 = 68000 + 4000 by rfl, allCoverOdd_add]; simp [h16, leaf_13_08_c17]
    have h18 : allCoverOdd leaf_13_08 13 165589 6 76000 0 = true := by rw [show 76000 = 72000 + 4000 by rfl, allCoverOdd_add]; simp [h17, leaf_13_08_c18]
    have h19 : allCoverOdd leaf_13_08 13 165589 6 80000 0 = true := by rw [show 80000 = 76000 + 4000 by rfl, allCoverOdd_add]; simp [h18, leaf_13_08_c19]
    have h20 : allCoverOdd leaf_13_08 13 165589 6 82789 0 = true := by rw [show 82789 = 80000 + 2789 by rfl, allCoverOdd_add]; simp [h19, leaf_13_08_c20]
    exact h20
  exact allCover_of_odd leaf_13_08 13 165589 6 (by decide) (by simp) leaf_13_08_zero hcov

private lemma cov_13_09 : allCover leaf_13_09 13 165541 6 165541 0 = true := by
  have hcov : allCoverOdd leaf_13_09 13 165541 6 82765 0 = true := by
    have h0 := leaf_13_09_c0
    have h1 : allCoverOdd leaf_13_09 13 165541 6 8000 0 = true := by rw [show 8000 = 4000 + 4000 by rfl, allCoverOdd_add]; simp [h0, leaf_13_09_c1]
    have h2 : allCoverOdd leaf_13_09 13 165541 6 12000 0 = true := by rw [show 12000 = 8000 + 4000 by rfl, allCoverOdd_add]; simp [h1, leaf_13_09_c2]
    have h3 : allCoverOdd leaf_13_09 13 165541 6 16000 0 = true := by rw [show 16000 = 12000 + 4000 by rfl, allCoverOdd_add]; simp [h2, leaf_13_09_c3]
    have h4 : allCoverOdd leaf_13_09 13 165541 6 20000 0 = true := by rw [show 20000 = 16000 + 4000 by rfl, allCoverOdd_add]; simp [h3, leaf_13_09_c4]
    have h5 : allCoverOdd leaf_13_09 13 165541 6 24000 0 = true := by rw [show 24000 = 20000 + 4000 by rfl, allCoverOdd_add]; simp [h4, leaf_13_09_c5]
    have h6 : allCoverOdd leaf_13_09 13 165541 6 28000 0 = true := by rw [show 28000 = 24000 + 4000 by rfl, allCoverOdd_add]; simp [h5, leaf_13_09_c6]
    have h7 : allCoverOdd leaf_13_09 13 165541 6 32000 0 = true := by rw [show 32000 = 28000 + 4000 by rfl, allCoverOdd_add]; simp [h6, leaf_13_09_c7]
    have h8 : allCoverOdd leaf_13_09 13 165541 6 36000 0 = true := by rw [show 36000 = 32000 + 4000 by rfl, allCoverOdd_add]; simp [h7, leaf_13_09_c8]
    have h9 : allCoverOdd leaf_13_09 13 165541 6 40000 0 = true := by rw [show 40000 = 36000 + 4000 by rfl, allCoverOdd_add]; simp [h8, leaf_13_09_c9]
    have h10 : allCoverOdd leaf_13_09 13 165541 6 44000 0 = true := by rw [show 44000 = 40000 + 4000 by rfl, allCoverOdd_add]; simp [h9, leaf_13_09_c10]
    have h11 : allCoverOdd leaf_13_09 13 165541 6 48000 0 = true := by rw [show 48000 = 44000 + 4000 by rfl, allCoverOdd_add]; simp [h10, leaf_13_09_c11]
    have h12 : allCoverOdd leaf_13_09 13 165541 6 52000 0 = true := by rw [show 52000 = 48000 + 4000 by rfl, allCoverOdd_add]; simp [h11, leaf_13_09_c12]
    have h13 : allCoverOdd leaf_13_09 13 165541 6 56000 0 = true := by rw [show 56000 = 52000 + 4000 by rfl, allCoverOdd_add]; simp [h12, leaf_13_09_c13]
    have h14 : allCoverOdd leaf_13_09 13 165541 6 60000 0 = true := by rw [show 60000 = 56000 + 4000 by rfl, allCoverOdd_add]; simp [h13, leaf_13_09_c14]
    have h15 : allCoverOdd leaf_13_09 13 165541 6 64000 0 = true := by rw [show 64000 = 60000 + 4000 by rfl, allCoverOdd_add]; simp [h14, leaf_13_09_c15]
    have h16 : allCoverOdd leaf_13_09 13 165541 6 68000 0 = true := by rw [show 68000 = 64000 + 4000 by rfl, allCoverOdd_add]; simp [h15, leaf_13_09_c16]
    have h17 : allCoverOdd leaf_13_09 13 165541 6 72000 0 = true := by rw [show 72000 = 68000 + 4000 by rfl, allCoverOdd_add]; simp [h16, leaf_13_09_c17]
    have h18 : allCoverOdd leaf_13_09 13 165541 6 76000 0 = true := by rw [show 76000 = 72000 + 4000 by rfl, allCoverOdd_add]; simp [h17, leaf_13_09_c18]
    have h19 : allCoverOdd leaf_13_09 13 165541 6 80000 0 = true := by rw [show 80000 = 76000 + 4000 by rfl, allCoverOdd_add]; simp [h18, leaf_13_09_c19]
    have h20 : allCoverOdd leaf_13_09 13 165541 6 82765 0 = true := by rw [show 82765 = 80000 + 2765 by rfl, allCoverOdd_add]; simp [h19, leaf_13_09_c20]
    exact h20
  exact allCover_of_odd leaf_13_09 13 165541 6 (by decide) (by simp) leaf_13_09_zero hcov

private lemma cov_13_10 : allCover leaf_13_10 13 165233 6 165233 0 = true := by
  have hcov : allCoverOdd leaf_13_10 13 165233 6 82611 0 = true := by
    have h0 := leaf_13_10_c0
    have h1 : allCoverOdd leaf_13_10 13 165233 6 8000 0 = true := by rw [show 8000 = 4000 + 4000 by rfl, allCoverOdd_add]; simp [h0, leaf_13_10_c1]
    have h2 : allCoverOdd leaf_13_10 13 165233 6 12000 0 = true := by rw [show 12000 = 8000 + 4000 by rfl, allCoverOdd_add]; simp [h1, leaf_13_10_c2]
    have h3 : allCoverOdd leaf_13_10 13 165233 6 16000 0 = true := by rw [show 16000 = 12000 + 4000 by rfl, allCoverOdd_add]; simp [h2, leaf_13_10_c3]
    have h4 : allCoverOdd leaf_13_10 13 165233 6 20000 0 = true := by rw [show 20000 = 16000 + 4000 by rfl, allCoverOdd_add]; simp [h3, leaf_13_10_c4]
    have h5 : allCoverOdd leaf_13_10 13 165233 6 24000 0 = true := by rw [show 24000 = 20000 + 4000 by rfl, allCoverOdd_add]; simp [h4, leaf_13_10_c5]
    have h6 : allCoverOdd leaf_13_10 13 165233 6 28000 0 = true := by rw [show 28000 = 24000 + 4000 by rfl, allCoverOdd_add]; simp [h5, leaf_13_10_c6]
    have h7 : allCoverOdd leaf_13_10 13 165233 6 32000 0 = true := by rw [show 32000 = 28000 + 4000 by rfl, allCoverOdd_add]; simp [h6, leaf_13_10_c7]
    have h8 : allCoverOdd leaf_13_10 13 165233 6 36000 0 = true := by rw [show 36000 = 32000 + 4000 by rfl, allCoverOdd_add]; simp [h7, leaf_13_10_c8]
    have h9 : allCoverOdd leaf_13_10 13 165233 6 40000 0 = true := by rw [show 40000 = 36000 + 4000 by rfl, allCoverOdd_add]; simp [h8, leaf_13_10_c9]
    have h10 : allCoverOdd leaf_13_10 13 165233 6 44000 0 = true := by rw [show 44000 = 40000 + 4000 by rfl, allCoverOdd_add]; simp [h9, leaf_13_10_c10]
    have h11 : allCoverOdd leaf_13_10 13 165233 6 48000 0 = true := by rw [show 48000 = 44000 + 4000 by rfl, allCoverOdd_add]; simp [h10, leaf_13_10_c11]
    have h12 : allCoverOdd leaf_13_10 13 165233 6 52000 0 = true := by rw [show 52000 = 48000 + 4000 by rfl, allCoverOdd_add]; simp [h11, leaf_13_10_c12]
    have h13 : allCoverOdd leaf_13_10 13 165233 6 56000 0 = true := by rw [show 56000 = 52000 + 4000 by rfl, allCoverOdd_add]; simp [h12, leaf_13_10_c13]
    have h14 : allCoverOdd leaf_13_10 13 165233 6 60000 0 = true := by rw [show 60000 = 56000 + 4000 by rfl, allCoverOdd_add]; simp [h13, leaf_13_10_c14]
    have h15 : allCoverOdd leaf_13_10 13 165233 6 64000 0 = true := by rw [show 64000 = 60000 + 4000 by rfl, allCoverOdd_add]; simp [h14, leaf_13_10_c15]
    have h16 : allCoverOdd leaf_13_10 13 165233 6 68000 0 = true := by rw [show 68000 = 64000 + 4000 by rfl, allCoverOdd_add]; simp [h15, leaf_13_10_c16]
    have h17 : allCoverOdd leaf_13_10 13 165233 6 72000 0 = true := by rw [show 72000 = 68000 + 4000 by rfl, allCoverOdd_add]; simp [h16, leaf_13_10_c17]
    have h18 : allCoverOdd leaf_13_10 13 165233 6 76000 0 = true := by rw [show 76000 = 72000 + 4000 by rfl, allCoverOdd_add]; simp [h17, leaf_13_10_c18]
    have h19 : allCoverOdd leaf_13_10 13 165233 6 80000 0 = true := by rw [show 80000 = 76000 + 4000 by rfl, allCoverOdd_add]; simp [h18, leaf_13_10_c19]
    have h20 : allCoverOdd leaf_13_10 13 165233 6 82611 0 = true := by rw [show 82611 = 80000 + 2611 by rfl, allCoverOdd_add]; simp [h19, leaf_13_10_c20]
    exact h20
  exact allCover_of_odd leaf_13_10 13 165233 6 (by decide) (by simp) leaf_13_10_zero hcov

private lemma cov_13_11 : allCover leaf_13_11 13 165349 6 165349 0 = true := by
  have hcov : allCoverOdd leaf_13_11 13 165349 6 82669 0 = true := by
    have h0 := leaf_13_11_c0
    have h1 : allCoverOdd leaf_13_11 13 165349 6 8000 0 = true := by rw [show 8000 = 4000 + 4000 by rfl, allCoverOdd_add]; simp [h0, leaf_13_11_c1]
    have h2 : allCoverOdd leaf_13_11 13 165349 6 12000 0 = true := by rw [show 12000 = 8000 + 4000 by rfl, allCoverOdd_add]; simp [h1, leaf_13_11_c2]
    have h3 : allCoverOdd leaf_13_11 13 165349 6 16000 0 = true := by rw [show 16000 = 12000 + 4000 by rfl, allCoverOdd_add]; simp [h2, leaf_13_11_c3]
    have h4 : allCoverOdd leaf_13_11 13 165349 6 20000 0 = true := by rw [show 20000 = 16000 + 4000 by rfl, allCoverOdd_add]; simp [h3, leaf_13_11_c4]
    have h5 : allCoverOdd leaf_13_11 13 165349 6 24000 0 = true := by rw [show 24000 = 20000 + 4000 by rfl, allCoverOdd_add]; simp [h4, leaf_13_11_c5]
    have h6 : allCoverOdd leaf_13_11 13 165349 6 28000 0 = true := by rw [show 28000 = 24000 + 4000 by rfl, allCoverOdd_add]; simp [h5, leaf_13_11_c6]
    have h7 : allCoverOdd leaf_13_11 13 165349 6 32000 0 = true := by rw [show 32000 = 28000 + 4000 by rfl, allCoverOdd_add]; simp [h6, leaf_13_11_c7]
    have h8 : allCoverOdd leaf_13_11 13 165349 6 36000 0 = true := by rw [show 36000 = 32000 + 4000 by rfl, allCoverOdd_add]; simp [h7, leaf_13_11_c8]
    have h9 : allCoverOdd leaf_13_11 13 165349 6 40000 0 = true := by rw [show 40000 = 36000 + 4000 by rfl, allCoverOdd_add]; simp [h8, leaf_13_11_c9]
    have h10 : allCoverOdd leaf_13_11 13 165349 6 44000 0 = true := by rw [show 44000 = 40000 + 4000 by rfl, allCoverOdd_add]; simp [h9, leaf_13_11_c10]
    have h11 : allCoverOdd leaf_13_11 13 165349 6 48000 0 = true := by rw [show 48000 = 44000 + 4000 by rfl, allCoverOdd_add]; simp [h10, leaf_13_11_c11]
    have h12 : allCoverOdd leaf_13_11 13 165349 6 52000 0 = true := by rw [show 52000 = 48000 + 4000 by rfl, allCoverOdd_add]; simp [h11, leaf_13_11_c12]
    have h13 : allCoverOdd leaf_13_11 13 165349 6 56000 0 = true := by rw [show 56000 = 52000 + 4000 by rfl, allCoverOdd_add]; simp [h12, leaf_13_11_c13]
    have h14 : allCoverOdd leaf_13_11 13 165349 6 60000 0 = true := by rw [show 60000 = 56000 + 4000 by rfl, allCoverOdd_add]; simp [h13, leaf_13_11_c14]
    have h15 : allCoverOdd leaf_13_11 13 165349 6 64000 0 = true := by rw [show 64000 = 60000 + 4000 by rfl, allCoverOdd_add]; simp [h14, leaf_13_11_c15]
    have h16 : allCoverOdd leaf_13_11 13 165349 6 68000 0 = true := by rw [show 68000 = 64000 + 4000 by rfl, allCoverOdd_add]; simp [h15, leaf_13_11_c16]
    have h17 : allCoverOdd leaf_13_11 13 165349 6 72000 0 = true := by rw [show 72000 = 68000 + 4000 by rfl, allCoverOdd_add]; simp [h16, leaf_13_11_c17]
    have h18 : allCoverOdd leaf_13_11 13 165349 6 76000 0 = true := by rw [show 76000 = 72000 + 4000 by rfl, allCoverOdd_add]; simp [h17, leaf_13_11_c18]
    have h19 : allCoverOdd leaf_13_11 13 165349 6 80000 0 = true := by rw [show 80000 = 76000 + 4000 by rfl, allCoverOdd_add]; simp [h18, leaf_13_11_c19]
    have h20 : allCoverOdd leaf_13_11 13 165349 6 82669 0 = true := by rw [show 82669 = 80000 + 2669 by rfl, allCoverOdd_add]; simp [h19, leaf_13_11_c20]
    exact h20
  exact allCover_of_odd leaf_13_11 13 165349 6 (by decide) (by simp) leaf_13_11_zero hcov

private lemma cov_13_12 : allCover leaf_13_12 13 165617 6 165617 0 = true := by
  have hcov : allCoverOdd leaf_13_12 13 165617 6 82803 0 = true := by
    have h0 := leaf_13_12_c0
    have h1 : allCoverOdd leaf_13_12 13 165617 6 8000 0 = true := by rw [show 8000 = 4000 + 4000 by rfl, allCoverOdd_add]; simp [h0, leaf_13_12_c1]
    have h2 : allCoverOdd leaf_13_12 13 165617 6 12000 0 = true := by rw [show 12000 = 8000 + 4000 by rfl, allCoverOdd_add]; simp [h1, leaf_13_12_c2]
    have h3 : allCoverOdd leaf_13_12 13 165617 6 16000 0 = true := by rw [show 16000 = 12000 + 4000 by rfl, allCoverOdd_add]; simp [h2, leaf_13_12_c3]
    have h4 : allCoverOdd leaf_13_12 13 165617 6 20000 0 = true := by rw [show 20000 = 16000 + 4000 by rfl, allCoverOdd_add]; simp [h3, leaf_13_12_c4]
    have h5 : allCoverOdd leaf_13_12 13 165617 6 24000 0 = true := by rw [show 24000 = 20000 + 4000 by rfl, allCoverOdd_add]; simp [h4, leaf_13_12_c5]
    have h6 : allCoverOdd leaf_13_12 13 165617 6 28000 0 = true := by rw [show 28000 = 24000 + 4000 by rfl, allCoverOdd_add]; simp [h5, leaf_13_12_c6]
    have h7 : allCoverOdd leaf_13_12 13 165617 6 32000 0 = true := by rw [show 32000 = 28000 + 4000 by rfl, allCoverOdd_add]; simp [h6, leaf_13_12_c7]
    have h8 : allCoverOdd leaf_13_12 13 165617 6 36000 0 = true := by rw [show 36000 = 32000 + 4000 by rfl, allCoverOdd_add]; simp [h7, leaf_13_12_c8]
    have h9 : allCoverOdd leaf_13_12 13 165617 6 40000 0 = true := by rw [show 40000 = 36000 + 4000 by rfl, allCoverOdd_add]; simp [h8, leaf_13_12_c9]
    have h10 : allCoverOdd leaf_13_12 13 165617 6 44000 0 = true := by rw [show 44000 = 40000 + 4000 by rfl, allCoverOdd_add]; simp [h9, leaf_13_12_c10]
    have h11 : allCoverOdd leaf_13_12 13 165617 6 48000 0 = true := by rw [show 48000 = 44000 + 4000 by rfl, allCoverOdd_add]; simp [h10, leaf_13_12_c11]
    have h12 : allCoverOdd leaf_13_12 13 165617 6 52000 0 = true := by rw [show 52000 = 48000 + 4000 by rfl, allCoverOdd_add]; simp [h11, leaf_13_12_c12]
    have h13 : allCoverOdd leaf_13_12 13 165617 6 56000 0 = true := by rw [show 56000 = 52000 + 4000 by rfl, allCoverOdd_add]; simp [h12, leaf_13_12_c13]
    have h14 : allCoverOdd leaf_13_12 13 165617 6 60000 0 = true := by rw [show 60000 = 56000 + 4000 by rfl, allCoverOdd_add]; simp [h13, leaf_13_12_c14]
    have h15 : allCoverOdd leaf_13_12 13 165617 6 64000 0 = true := by rw [show 64000 = 60000 + 4000 by rfl, allCoverOdd_add]; simp [h14, leaf_13_12_c15]
    have h16 : allCoverOdd leaf_13_12 13 165617 6 68000 0 = true := by rw [show 68000 = 64000 + 4000 by rfl, allCoverOdd_add]; simp [h15, leaf_13_12_c16]
    have h17 : allCoverOdd leaf_13_12 13 165617 6 72000 0 = true := by rw [show 72000 = 68000 + 4000 by rfl, allCoverOdd_add]; simp [h16, leaf_13_12_c17]
    have h18 : allCoverOdd leaf_13_12 13 165617 6 76000 0 = true := by rw [show 76000 = 72000 + 4000 by rfl, allCoverOdd_add]; simp [h17, leaf_13_12_c18]
    have h19 : allCoverOdd leaf_13_12 13 165617 6 80000 0 = true := by rw [show 80000 = 76000 + 4000 by rfl, allCoverOdd_add]; simp [h18, leaf_13_12_c19]
    have h20 : allCoverOdd leaf_13_12 13 165617 6 82803 0 = true := by rw [show 82803 = 80000 + 2803 by rfl, allCoverOdd_add]; simp [h19, leaf_13_12_c20]
    exact h20
  exact allCover_of_odd leaf_13_12 13 165617 6 (by decide) (by simp) leaf_13_12_zero hcov

private lemma cov_13_13 : allCover leaf_13_13 13 165203 6 165203 0 = true := by
  have hcov : allCoverOdd leaf_13_13 13 165203 6 82596 0 = true := by
    have h0 := leaf_13_13_c0
    have h1 : allCoverOdd leaf_13_13 13 165203 6 8000 0 = true := by rw [show 8000 = 4000 + 4000 by rfl, allCoverOdd_add]; simp [h0, leaf_13_13_c1]
    have h2 : allCoverOdd leaf_13_13 13 165203 6 12000 0 = true := by rw [show 12000 = 8000 + 4000 by rfl, allCoverOdd_add]; simp [h1, leaf_13_13_c2]
    have h3 : allCoverOdd leaf_13_13 13 165203 6 16000 0 = true := by rw [show 16000 = 12000 + 4000 by rfl, allCoverOdd_add]; simp [h2, leaf_13_13_c3]
    have h4 : allCoverOdd leaf_13_13 13 165203 6 20000 0 = true := by rw [show 20000 = 16000 + 4000 by rfl, allCoverOdd_add]; simp [h3, leaf_13_13_c4]
    have h5 : allCoverOdd leaf_13_13 13 165203 6 24000 0 = true := by rw [show 24000 = 20000 + 4000 by rfl, allCoverOdd_add]; simp [h4, leaf_13_13_c5]
    have h6 : allCoverOdd leaf_13_13 13 165203 6 28000 0 = true := by rw [show 28000 = 24000 + 4000 by rfl, allCoverOdd_add]; simp [h5, leaf_13_13_c6]
    have h7 : allCoverOdd leaf_13_13 13 165203 6 32000 0 = true := by rw [show 32000 = 28000 + 4000 by rfl, allCoverOdd_add]; simp [h6, leaf_13_13_c7]
    have h8 : allCoverOdd leaf_13_13 13 165203 6 36000 0 = true := by rw [show 36000 = 32000 + 4000 by rfl, allCoverOdd_add]; simp [h7, leaf_13_13_c8]
    have h9 : allCoverOdd leaf_13_13 13 165203 6 40000 0 = true := by rw [show 40000 = 36000 + 4000 by rfl, allCoverOdd_add]; simp [h8, leaf_13_13_c9]
    have h10 : allCoverOdd leaf_13_13 13 165203 6 44000 0 = true := by rw [show 44000 = 40000 + 4000 by rfl, allCoverOdd_add]; simp [h9, leaf_13_13_c10]
    have h11 : allCoverOdd leaf_13_13 13 165203 6 48000 0 = true := by rw [show 48000 = 44000 + 4000 by rfl, allCoverOdd_add]; simp [h10, leaf_13_13_c11]
    have h12 : allCoverOdd leaf_13_13 13 165203 6 52000 0 = true := by rw [show 52000 = 48000 + 4000 by rfl, allCoverOdd_add]; simp [h11, leaf_13_13_c12]
    have h13 : allCoverOdd leaf_13_13 13 165203 6 56000 0 = true := by rw [show 56000 = 52000 + 4000 by rfl, allCoverOdd_add]; simp [h12, leaf_13_13_c13]
    have h14 : allCoverOdd leaf_13_13 13 165203 6 60000 0 = true := by rw [show 60000 = 56000 + 4000 by rfl, allCoverOdd_add]; simp [h13, leaf_13_13_c14]
    have h15 : allCoverOdd leaf_13_13 13 165203 6 64000 0 = true := by rw [show 64000 = 60000 + 4000 by rfl, allCoverOdd_add]; simp [h14, leaf_13_13_c15]
    have h16 : allCoverOdd leaf_13_13 13 165203 6 68000 0 = true := by rw [show 68000 = 64000 + 4000 by rfl, allCoverOdd_add]; simp [h15, leaf_13_13_c16]
    have h17 : allCoverOdd leaf_13_13 13 165203 6 72000 0 = true := by rw [show 72000 = 68000 + 4000 by rfl, allCoverOdd_add]; simp [h16, leaf_13_13_c17]
    have h18 : allCoverOdd leaf_13_13 13 165203 6 76000 0 = true := by rw [show 76000 = 72000 + 4000 by rfl, allCoverOdd_add]; simp [h17, leaf_13_13_c18]
    have h19 : allCoverOdd leaf_13_13 13 165203 6 80000 0 = true := by rw [show 80000 = 76000 + 4000 by rfl, allCoverOdd_add]; simp [h18, leaf_13_13_c19]
    have h20 : allCoverOdd leaf_13_13 13 165203 6 82596 0 = true := by rw [show 82596 = 80000 + 2596 by rfl, allCoverOdd_add]; simp [h19, leaf_13_13_c20]
    exact h20
  exact allCover_of_odd leaf_13_13 13 165203 6 (by decide) (by simp) leaf_13_13_zero hcov

private lemma cov_13_14 : allCover leaf_13_14 13 165047 6 165047 0 = true := by
  have hcov : allCoverOdd leaf_13_14 13 165047 6 82518 0 = true := by
    have h0 := leaf_13_14_c0
    have h1 : allCoverOdd leaf_13_14 13 165047 6 8000 0 = true := by rw [show 8000 = 4000 + 4000 by rfl, allCoverOdd_add]; simp [h0, leaf_13_14_c1]
    have h2 : allCoverOdd leaf_13_14 13 165047 6 12000 0 = true := by rw [show 12000 = 8000 + 4000 by rfl, allCoverOdd_add]; simp [h1, leaf_13_14_c2]
    have h3 : allCoverOdd leaf_13_14 13 165047 6 16000 0 = true := by rw [show 16000 = 12000 + 4000 by rfl, allCoverOdd_add]; simp [h2, leaf_13_14_c3]
    have h4 : allCoverOdd leaf_13_14 13 165047 6 20000 0 = true := by rw [show 20000 = 16000 + 4000 by rfl, allCoverOdd_add]; simp [h3, leaf_13_14_c4]
    have h5 : allCoverOdd leaf_13_14 13 165047 6 24000 0 = true := by rw [show 24000 = 20000 + 4000 by rfl, allCoverOdd_add]; simp [h4, leaf_13_14_c5]
    have h6 : allCoverOdd leaf_13_14 13 165047 6 28000 0 = true := by rw [show 28000 = 24000 + 4000 by rfl, allCoverOdd_add]; simp [h5, leaf_13_14_c6]
    have h7 : allCoverOdd leaf_13_14 13 165047 6 32000 0 = true := by rw [show 32000 = 28000 + 4000 by rfl, allCoverOdd_add]; simp [h6, leaf_13_14_c7]
    have h8 : allCoverOdd leaf_13_14 13 165047 6 36000 0 = true := by rw [show 36000 = 32000 + 4000 by rfl, allCoverOdd_add]; simp [h7, leaf_13_14_c8]
    have h9 : allCoverOdd leaf_13_14 13 165047 6 40000 0 = true := by rw [show 40000 = 36000 + 4000 by rfl, allCoverOdd_add]; simp [h8, leaf_13_14_c9]
    have h10 : allCoverOdd leaf_13_14 13 165047 6 44000 0 = true := by rw [show 44000 = 40000 + 4000 by rfl, allCoverOdd_add]; simp [h9, leaf_13_14_c10]
    have h11 : allCoverOdd leaf_13_14 13 165047 6 48000 0 = true := by rw [show 48000 = 44000 + 4000 by rfl, allCoverOdd_add]; simp [h10, leaf_13_14_c11]
    have h12 : allCoverOdd leaf_13_14 13 165047 6 52000 0 = true := by rw [show 52000 = 48000 + 4000 by rfl, allCoverOdd_add]; simp [h11, leaf_13_14_c12]
    have h13 : allCoverOdd leaf_13_14 13 165047 6 56000 0 = true := by rw [show 56000 = 52000 + 4000 by rfl, allCoverOdd_add]; simp [h12, leaf_13_14_c13]
    have h14 : allCoverOdd leaf_13_14 13 165047 6 60000 0 = true := by rw [show 60000 = 56000 + 4000 by rfl, allCoverOdd_add]; simp [h13, leaf_13_14_c14]
    have h15 : allCoverOdd leaf_13_14 13 165047 6 64000 0 = true := by rw [show 64000 = 60000 + 4000 by rfl, allCoverOdd_add]; simp [h14, leaf_13_14_c15]
    have h16 : allCoverOdd leaf_13_14 13 165047 6 68000 0 = true := by rw [show 68000 = 64000 + 4000 by rfl, allCoverOdd_add]; simp [h15, leaf_13_14_c16]
    have h17 : allCoverOdd leaf_13_14 13 165047 6 72000 0 = true := by rw [show 72000 = 68000 + 4000 by rfl, allCoverOdd_add]; simp [h16, leaf_13_14_c17]
    have h18 : allCoverOdd leaf_13_14 13 165047 6 76000 0 = true := by rw [show 76000 = 72000 + 4000 by rfl, allCoverOdd_add]; simp [h17, leaf_13_14_c18]
    have h19 : allCoverOdd leaf_13_14 13 165047 6 80000 0 = true := by rw [show 80000 = 76000 + 4000 by rfl, allCoverOdd_add]; simp [h18, leaf_13_14_c19]
    have h20 : allCoverOdd leaf_13_14 13 165047 6 82518 0 = true := by rw [show 82518 = 80000 + 2518 by rfl, allCoverOdd_add]; simp [h19, leaf_13_14_c20]
    exact h20
  exact allCover_of_odd leaf_13_14 13 165047 6 (by decide) (by simp) leaf_13_14_zero hcov

private lemma cov_13_15 : allCover leaf_13_15 13 165533 6 165533 0 = true := by
  have hcov : allCoverOdd leaf_13_15 13 165533 6 82761 0 = true := by
    have h0 := leaf_13_15_c0
    have h1 : allCoverOdd leaf_13_15 13 165533 6 8000 0 = true := by rw [show 8000 = 4000 + 4000 by rfl, allCoverOdd_add]; simp [h0, leaf_13_15_c1]
    have h2 : allCoverOdd leaf_13_15 13 165533 6 12000 0 = true := by rw [show 12000 = 8000 + 4000 by rfl, allCoverOdd_add]; simp [h1, leaf_13_15_c2]
    have h3 : allCoverOdd leaf_13_15 13 165533 6 16000 0 = true := by rw [show 16000 = 12000 + 4000 by rfl, allCoverOdd_add]; simp [h2, leaf_13_15_c3]
    have h4 : allCoverOdd leaf_13_15 13 165533 6 20000 0 = true := by rw [show 20000 = 16000 + 4000 by rfl, allCoverOdd_add]; simp [h3, leaf_13_15_c4]
    have h5 : allCoverOdd leaf_13_15 13 165533 6 24000 0 = true := by rw [show 24000 = 20000 + 4000 by rfl, allCoverOdd_add]; simp [h4, leaf_13_15_c5]
    have h6 : allCoverOdd leaf_13_15 13 165533 6 28000 0 = true := by rw [show 28000 = 24000 + 4000 by rfl, allCoverOdd_add]; simp [h5, leaf_13_15_c6]
    have h7 : allCoverOdd leaf_13_15 13 165533 6 32000 0 = true := by rw [show 32000 = 28000 + 4000 by rfl, allCoverOdd_add]; simp [h6, leaf_13_15_c7]
    have h8 : allCoverOdd leaf_13_15 13 165533 6 36000 0 = true := by rw [show 36000 = 32000 + 4000 by rfl, allCoverOdd_add]; simp [h7, leaf_13_15_c8]
    have h9 : allCoverOdd leaf_13_15 13 165533 6 40000 0 = true := by rw [show 40000 = 36000 + 4000 by rfl, allCoverOdd_add]; simp [h8, leaf_13_15_c9]
    have h10 : allCoverOdd leaf_13_15 13 165533 6 44000 0 = true := by rw [show 44000 = 40000 + 4000 by rfl, allCoverOdd_add]; simp [h9, leaf_13_15_c10]
    have h11 : allCoverOdd leaf_13_15 13 165533 6 48000 0 = true := by rw [show 48000 = 44000 + 4000 by rfl, allCoverOdd_add]; simp [h10, leaf_13_15_c11]
    have h12 : allCoverOdd leaf_13_15 13 165533 6 52000 0 = true := by rw [show 52000 = 48000 + 4000 by rfl, allCoverOdd_add]; simp [h11, leaf_13_15_c12]
    have h13 : allCoverOdd leaf_13_15 13 165533 6 56000 0 = true := by rw [show 56000 = 52000 + 4000 by rfl, allCoverOdd_add]; simp [h12, leaf_13_15_c13]
    have h14 : allCoverOdd leaf_13_15 13 165533 6 60000 0 = true := by rw [show 60000 = 56000 + 4000 by rfl, allCoverOdd_add]; simp [h13, leaf_13_15_c14]
    have h15 : allCoverOdd leaf_13_15 13 165533 6 64000 0 = true := by rw [show 64000 = 60000 + 4000 by rfl, allCoverOdd_add]; simp [h14, leaf_13_15_c15]
    have h16 : allCoverOdd leaf_13_15 13 165533 6 68000 0 = true := by rw [show 68000 = 64000 + 4000 by rfl, allCoverOdd_add]; simp [h15, leaf_13_15_c16]
    have h17 : allCoverOdd leaf_13_15 13 165533 6 72000 0 = true := by rw [show 72000 = 68000 + 4000 by rfl, allCoverOdd_add]; simp [h16, leaf_13_15_c17]
    have h18 : allCoverOdd leaf_13_15 13 165533 6 76000 0 = true := by rw [show 76000 = 72000 + 4000 by rfl, allCoverOdd_add]; simp [h17, leaf_13_15_c18]
    have h19 : allCoverOdd leaf_13_15 13 165533 6 80000 0 = true := by rw [show 80000 = 76000 + 4000 by rfl, allCoverOdd_add]; simp [h18, leaf_13_15_c19]
    have h20 : allCoverOdd leaf_13_15 13 165533 6 82761 0 = true := by rw [show 82761 = 80000 + 2761 by rfl, allCoverOdd_add]; simp [h19, leaf_13_15_c20]
    exact h20
  exact allCover_of_odd leaf_13_15 13 165533 6 (by decide) (by simp) leaf_13_15_zero hcov

private lemma cov_13_16 : allCover leaf_13_16 13 165443 6 165443 0 = true := by
  have hcov : allCoverOdd leaf_13_16 13 165443 6 82716 0 = true := by
    have h0 := leaf_13_16_c0
    have h1 : allCoverOdd leaf_13_16 13 165443 6 8000 0 = true := by rw [show 8000 = 4000 + 4000 by rfl, allCoverOdd_add]; simp [h0, leaf_13_16_c1]
    have h2 : allCoverOdd leaf_13_16 13 165443 6 12000 0 = true := by rw [show 12000 = 8000 + 4000 by rfl, allCoverOdd_add]; simp [h1, leaf_13_16_c2]
    have h3 : allCoverOdd leaf_13_16 13 165443 6 16000 0 = true := by rw [show 16000 = 12000 + 4000 by rfl, allCoverOdd_add]; simp [h2, leaf_13_16_c3]
    have h4 : allCoverOdd leaf_13_16 13 165443 6 20000 0 = true := by rw [show 20000 = 16000 + 4000 by rfl, allCoverOdd_add]; simp [h3, leaf_13_16_c4]
    have h5 : allCoverOdd leaf_13_16 13 165443 6 24000 0 = true := by rw [show 24000 = 20000 + 4000 by rfl, allCoverOdd_add]; simp [h4, leaf_13_16_c5]
    have h6 : allCoverOdd leaf_13_16 13 165443 6 28000 0 = true := by rw [show 28000 = 24000 + 4000 by rfl, allCoverOdd_add]; simp [h5, leaf_13_16_c6]
    have h7 : allCoverOdd leaf_13_16 13 165443 6 32000 0 = true := by rw [show 32000 = 28000 + 4000 by rfl, allCoverOdd_add]; simp [h6, leaf_13_16_c7]
    have h8 : allCoverOdd leaf_13_16 13 165443 6 36000 0 = true := by rw [show 36000 = 32000 + 4000 by rfl, allCoverOdd_add]; simp [h7, leaf_13_16_c8]
    have h9 : allCoverOdd leaf_13_16 13 165443 6 40000 0 = true := by rw [show 40000 = 36000 + 4000 by rfl, allCoverOdd_add]; simp [h8, leaf_13_16_c9]
    have h10 : allCoverOdd leaf_13_16 13 165443 6 44000 0 = true := by rw [show 44000 = 40000 + 4000 by rfl, allCoverOdd_add]; simp [h9, leaf_13_16_c10]
    have h11 : allCoverOdd leaf_13_16 13 165443 6 48000 0 = true := by rw [show 48000 = 44000 + 4000 by rfl, allCoverOdd_add]; simp [h10, leaf_13_16_c11]
    have h12 : allCoverOdd leaf_13_16 13 165443 6 52000 0 = true := by rw [show 52000 = 48000 + 4000 by rfl, allCoverOdd_add]; simp [h11, leaf_13_16_c12]
    have h13 : allCoverOdd leaf_13_16 13 165443 6 56000 0 = true := by rw [show 56000 = 52000 + 4000 by rfl, allCoverOdd_add]; simp [h12, leaf_13_16_c13]
    have h14 : allCoverOdd leaf_13_16 13 165443 6 60000 0 = true := by rw [show 60000 = 56000 + 4000 by rfl, allCoverOdd_add]; simp [h13, leaf_13_16_c14]
    have h15 : allCoverOdd leaf_13_16 13 165443 6 64000 0 = true := by rw [show 64000 = 60000 + 4000 by rfl, allCoverOdd_add]; simp [h14, leaf_13_16_c15]
    have h16 : allCoverOdd leaf_13_16 13 165443 6 68000 0 = true := by rw [show 68000 = 64000 + 4000 by rfl, allCoverOdd_add]; simp [h15, leaf_13_16_c16]
    have h17 : allCoverOdd leaf_13_16 13 165443 6 72000 0 = true := by rw [show 72000 = 68000 + 4000 by rfl, allCoverOdd_add]; simp [h16, leaf_13_16_c17]
    have h18 : allCoverOdd leaf_13_16 13 165443 6 76000 0 = true := by rw [show 76000 = 72000 + 4000 by rfl, allCoverOdd_add]; simp [h17, leaf_13_16_c18]
    have h19 : allCoverOdd leaf_13_16 13 165443 6 80000 0 = true := by rw [show 80000 = 76000 + 4000 by rfl, allCoverOdd_add]; simp [h18, leaf_13_16_c19]
    have h20 : allCoverOdd leaf_13_16 13 165443 6 82716 0 = true := by rw [show 82716 = 80000 + 2716 by rfl, allCoverOdd_add]; simp [h19, leaf_13_16_c20]
    exact h20
  exact allCover_of_odd leaf_13_16 13 165443 6 (by decide) (by simp) leaf_13_16_zero hcov

private lemma cov_13_17 : allCover leaf_13_17 13 165367 6 165367 0 = true := by
  have hcov : allCoverOdd leaf_13_17 13 165367 6 82678 0 = true := by
    have h0 := leaf_13_17_c0
    have h1 : allCoverOdd leaf_13_17 13 165367 6 8000 0 = true := by rw [show 8000 = 4000 + 4000 by rfl, allCoverOdd_add]; simp [h0, leaf_13_17_c1]
    have h2 : allCoverOdd leaf_13_17 13 165367 6 12000 0 = true := by rw [show 12000 = 8000 + 4000 by rfl, allCoverOdd_add]; simp [h1, leaf_13_17_c2]
    have h3 : allCoverOdd leaf_13_17 13 165367 6 16000 0 = true := by rw [show 16000 = 12000 + 4000 by rfl, allCoverOdd_add]; simp [h2, leaf_13_17_c3]
    have h4 : allCoverOdd leaf_13_17 13 165367 6 20000 0 = true := by rw [show 20000 = 16000 + 4000 by rfl, allCoverOdd_add]; simp [h3, leaf_13_17_c4]
    have h5 : allCoverOdd leaf_13_17 13 165367 6 24000 0 = true := by rw [show 24000 = 20000 + 4000 by rfl, allCoverOdd_add]; simp [h4, leaf_13_17_c5]
    have h6 : allCoverOdd leaf_13_17 13 165367 6 28000 0 = true := by rw [show 28000 = 24000 + 4000 by rfl, allCoverOdd_add]; simp [h5, leaf_13_17_c6]
    have h7 : allCoverOdd leaf_13_17 13 165367 6 32000 0 = true := by rw [show 32000 = 28000 + 4000 by rfl, allCoverOdd_add]; simp [h6, leaf_13_17_c7]
    have h8 : allCoverOdd leaf_13_17 13 165367 6 36000 0 = true := by rw [show 36000 = 32000 + 4000 by rfl, allCoverOdd_add]; simp [h7, leaf_13_17_c8]
    have h9 : allCoverOdd leaf_13_17 13 165367 6 40000 0 = true := by rw [show 40000 = 36000 + 4000 by rfl, allCoverOdd_add]; simp [h8, leaf_13_17_c9]
    have h10 : allCoverOdd leaf_13_17 13 165367 6 44000 0 = true := by rw [show 44000 = 40000 + 4000 by rfl, allCoverOdd_add]; simp [h9, leaf_13_17_c10]
    have h11 : allCoverOdd leaf_13_17 13 165367 6 48000 0 = true := by rw [show 48000 = 44000 + 4000 by rfl, allCoverOdd_add]; simp [h10, leaf_13_17_c11]
    have h12 : allCoverOdd leaf_13_17 13 165367 6 52000 0 = true := by rw [show 52000 = 48000 + 4000 by rfl, allCoverOdd_add]; simp [h11, leaf_13_17_c12]
    have h13 : allCoverOdd leaf_13_17 13 165367 6 56000 0 = true := by rw [show 56000 = 52000 + 4000 by rfl, allCoverOdd_add]; simp [h12, leaf_13_17_c13]
    have h14 : allCoverOdd leaf_13_17 13 165367 6 60000 0 = true := by rw [show 60000 = 56000 + 4000 by rfl, allCoverOdd_add]; simp [h13, leaf_13_17_c14]
    have h15 : allCoverOdd leaf_13_17 13 165367 6 64000 0 = true := by rw [show 64000 = 60000 + 4000 by rfl, allCoverOdd_add]; simp [h14, leaf_13_17_c15]
    have h16 : allCoverOdd leaf_13_17 13 165367 6 68000 0 = true := by rw [show 68000 = 64000 + 4000 by rfl, allCoverOdd_add]; simp [h15, leaf_13_17_c16]
    have h17 : allCoverOdd leaf_13_17 13 165367 6 72000 0 = true := by rw [show 72000 = 68000 + 4000 by rfl, allCoverOdd_add]; simp [h16, leaf_13_17_c17]
    have h18 : allCoverOdd leaf_13_17 13 165367 6 76000 0 = true := by rw [show 76000 = 72000 + 4000 by rfl, allCoverOdd_add]; simp [h17, leaf_13_17_c18]
    have h19 : allCoverOdd leaf_13_17 13 165367 6 80000 0 = true := by rw [show 80000 = 76000 + 4000 by rfl, allCoverOdd_add]; simp [h18, leaf_13_17_c19]
    have h20 : allCoverOdd leaf_13_17 13 165367 6 82678 0 = true := by rw [show 82678 = 80000 + 2678 by rfl, allCoverOdd_add]; simp [h19, leaf_13_17_c20]
    exact h20
  exact allCover_of_odd leaf_13_17 13 165367 6 (by decide) (by simp) leaf_13_17_zero hcov

private lemma cov_13_18 : allCover leaf_13_18 13 165173 6 165173 0 = true := by
  have hcov : allCoverOdd leaf_13_18 13 165173 6 82581 0 = true := by
    have h0 := leaf_13_18_c0
    have h1 : allCoverOdd leaf_13_18 13 165173 6 8000 0 = true := by rw [show 8000 = 4000 + 4000 by rfl, allCoverOdd_add]; simp [h0, leaf_13_18_c1]
    have h2 : allCoverOdd leaf_13_18 13 165173 6 12000 0 = true := by rw [show 12000 = 8000 + 4000 by rfl, allCoverOdd_add]; simp [h1, leaf_13_18_c2]
    have h3 : allCoverOdd leaf_13_18 13 165173 6 16000 0 = true := by rw [show 16000 = 12000 + 4000 by rfl, allCoverOdd_add]; simp [h2, leaf_13_18_c3]
    have h4 : allCoverOdd leaf_13_18 13 165173 6 20000 0 = true := by rw [show 20000 = 16000 + 4000 by rfl, allCoverOdd_add]; simp [h3, leaf_13_18_c4]
    have h5 : allCoverOdd leaf_13_18 13 165173 6 24000 0 = true := by rw [show 24000 = 20000 + 4000 by rfl, allCoverOdd_add]; simp [h4, leaf_13_18_c5]
    have h6 : allCoverOdd leaf_13_18 13 165173 6 28000 0 = true := by rw [show 28000 = 24000 + 4000 by rfl, allCoverOdd_add]; simp [h5, leaf_13_18_c6]
    have h7 : allCoverOdd leaf_13_18 13 165173 6 32000 0 = true := by rw [show 32000 = 28000 + 4000 by rfl, allCoverOdd_add]; simp [h6, leaf_13_18_c7]
    have h8 : allCoverOdd leaf_13_18 13 165173 6 36000 0 = true := by rw [show 36000 = 32000 + 4000 by rfl, allCoverOdd_add]; simp [h7, leaf_13_18_c8]
    have h9 : allCoverOdd leaf_13_18 13 165173 6 40000 0 = true := by rw [show 40000 = 36000 + 4000 by rfl, allCoverOdd_add]; simp [h8, leaf_13_18_c9]
    have h10 : allCoverOdd leaf_13_18 13 165173 6 44000 0 = true := by rw [show 44000 = 40000 + 4000 by rfl, allCoverOdd_add]; simp [h9, leaf_13_18_c10]
    have h11 : allCoverOdd leaf_13_18 13 165173 6 48000 0 = true := by rw [show 48000 = 44000 + 4000 by rfl, allCoverOdd_add]; simp [h10, leaf_13_18_c11]
    have h12 : allCoverOdd leaf_13_18 13 165173 6 52000 0 = true := by rw [show 52000 = 48000 + 4000 by rfl, allCoverOdd_add]; simp [h11, leaf_13_18_c12]
    have h13 : allCoverOdd leaf_13_18 13 165173 6 56000 0 = true := by rw [show 56000 = 52000 + 4000 by rfl, allCoverOdd_add]; simp [h12, leaf_13_18_c13]
    have h14 : allCoverOdd leaf_13_18 13 165173 6 60000 0 = true := by rw [show 60000 = 56000 + 4000 by rfl, allCoverOdd_add]; simp [h13, leaf_13_18_c14]
    have h15 : allCoverOdd leaf_13_18 13 165173 6 64000 0 = true := by rw [show 64000 = 60000 + 4000 by rfl, allCoverOdd_add]; simp [h14, leaf_13_18_c15]
    have h16 : allCoverOdd leaf_13_18 13 165173 6 68000 0 = true := by rw [show 68000 = 64000 + 4000 by rfl, allCoverOdd_add]; simp [h15, leaf_13_18_c16]
    have h17 : allCoverOdd leaf_13_18 13 165173 6 72000 0 = true := by rw [show 72000 = 68000 + 4000 by rfl, allCoverOdd_add]; simp [h16, leaf_13_18_c17]
    have h18 : allCoverOdd leaf_13_18 13 165173 6 76000 0 = true := by rw [show 76000 = 72000 + 4000 by rfl, allCoverOdd_add]; simp [h17, leaf_13_18_c18]
    have h19 : allCoverOdd leaf_13_18 13 165173 6 80000 0 = true := by rw [show 80000 = 76000 + 4000 by rfl, allCoverOdd_add]; simp [h18, leaf_13_18_c19]
    have h20 : allCoverOdd leaf_13_18 13 165173 6 82581 0 = true := by rw [show 82581 = 80000 + 2581 by rfl, allCoverOdd_add]; simp [h19, leaf_13_18_c20]
    exact h20
  exact allCover_of_odd leaf_13_18 13 165173 6 (by decide) (by simp) leaf_13_18_zero hcov

private lemma cov_13_19 : allCover leaf_13_19 13 165059 6 165059 0 = true := by
  have hcov : allCoverOdd leaf_13_19 13 165059 6 82524 0 = true := by
    have h0 := leaf_13_19_c0
    have h1 : allCoverOdd leaf_13_19 13 165059 6 8000 0 = true := by rw [show 8000 = 4000 + 4000 by rfl, allCoverOdd_add]; simp [h0, leaf_13_19_c1]
    have h2 : allCoverOdd leaf_13_19 13 165059 6 12000 0 = true := by rw [show 12000 = 8000 + 4000 by rfl, allCoverOdd_add]; simp [h1, leaf_13_19_c2]
    have h3 : allCoverOdd leaf_13_19 13 165059 6 16000 0 = true := by rw [show 16000 = 12000 + 4000 by rfl, allCoverOdd_add]; simp [h2, leaf_13_19_c3]
    have h4 : allCoverOdd leaf_13_19 13 165059 6 20000 0 = true := by rw [show 20000 = 16000 + 4000 by rfl, allCoverOdd_add]; simp [h3, leaf_13_19_c4]
    have h5 : allCoverOdd leaf_13_19 13 165059 6 24000 0 = true := by rw [show 24000 = 20000 + 4000 by rfl, allCoverOdd_add]; simp [h4, leaf_13_19_c5]
    have h6 : allCoverOdd leaf_13_19 13 165059 6 28000 0 = true := by rw [show 28000 = 24000 + 4000 by rfl, allCoverOdd_add]; simp [h5, leaf_13_19_c6]
    have h7 : allCoverOdd leaf_13_19 13 165059 6 32000 0 = true := by rw [show 32000 = 28000 + 4000 by rfl, allCoverOdd_add]; simp [h6, leaf_13_19_c7]
    have h8 : allCoverOdd leaf_13_19 13 165059 6 36000 0 = true := by rw [show 36000 = 32000 + 4000 by rfl, allCoverOdd_add]; simp [h7, leaf_13_19_c8]
    have h9 : allCoverOdd leaf_13_19 13 165059 6 40000 0 = true := by rw [show 40000 = 36000 + 4000 by rfl, allCoverOdd_add]; simp [h8, leaf_13_19_c9]
    have h10 : allCoverOdd leaf_13_19 13 165059 6 44000 0 = true := by rw [show 44000 = 40000 + 4000 by rfl, allCoverOdd_add]; simp [h9, leaf_13_19_c10]
    have h11 : allCoverOdd leaf_13_19 13 165059 6 48000 0 = true := by rw [show 48000 = 44000 + 4000 by rfl, allCoverOdd_add]; simp [h10, leaf_13_19_c11]
    have h12 : allCoverOdd leaf_13_19 13 165059 6 52000 0 = true := by rw [show 52000 = 48000 + 4000 by rfl, allCoverOdd_add]; simp [h11, leaf_13_19_c12]
    have h13 : allCoverOdd leaf_13_19 13 165059 6 56000 0 = true := by rw [show 56000 = 52000 + 4000 by rfl, allCoverOdd_add]; simp [h12, leaf_13_19_c13]
    have h14 : allCoverOdd leaf_13_19 13 165059 6 60000 0 = true := by rw [show 60000 = 56000 + 4000 by rfl, allCoverOdd_add]; simp [h13, leaf_13_19_c14]
    have h15 : allCoverOdd leaf_13_19 13 165059 6 64000 0 = true := by rw [show 64000 = 60000 + 4000 by rfl, allCoverOdd_add]; simp [h14, leaf_13_19_c15]
    have h16 : allCoverOdd leaf_13_19 13 165059 6 68000 0 = true := by rw [show 68000 = 64000 + 4000 by rfl, allCoverOdd_add]; simp [h15, leaf_13_19_c16]
    have h17 : allCoverOdd leaf_13_19 13 165059 6 72000 0 = true := by rw [show 72000 = 68000 + 4000 by rfl, allCoverOdd_add]; simp [h16, leaf_13_19_c17]
    have h18 : allCoverOdd leaf_13_19 13 165059 6 76000 0 = true := by rw [show 76000 = 72000 + 4000 by rfl, allCoverOdd_add]; simp [h17, leaf_13_19_c18]
    have h19 : allCoverOdd leaf_13_19 13 165059 6 80000 0 = true := by rw [show 80000 = 76000 + 4000 by rfl, allCoverOdd_add]; simp [h18, leaf_13_19_c19]
    have h20 : allCoverOdd leaf_13_19 13 165059 6 82524 0 = true := by rw [show 82524 = 80000 + 2524 by rfl, allCoverOdd_add]; simp [h19, leaf_13_19_c20]
    exact h20
  exact allCover_of_odd leaf_13_19 13 165059 6 (by decide) (by simp) leaf_13_19_zero hcov

private lemma cov_13_20 : allCover leaf_13_20 13 165293 6 165293 0 = true := by
  have hcov : allCoverOdd leaf_13_20 13 165293 6 82641 0 = true := by
    have h0 := leaf_13_20_c0
    have h1 : allCoverOdd leaf_13_20 13 165293 6 8000 0 = true := by rw [show 8000 = 4000 + 4000 by rfl, allCoverOdd_add]; simp [h0, leaf_13_20_c1]
    have h2 : allCoverOdd leaf_13_20 13 165293 6 12000 0 = true := by rw [show 12000 = 8000 + 4000 by rfl, allCoverOdd_add]; simp [h1, leaf_13_20_c2]
    have h3 : allCoverOdd leaf_13_20 13 165293 6 16000 0 = true := by rw [show 16000 = 12000 + 4000 by rfl, allCoverOdd_add]; simp [h2, leaf_13_20_c3]
    have h4 : allCoverOdd leaf_13_20 13 165293 6 20000 0 = true := by rw [show 20000 = 16000 + 4000 by rfl, allCoverOdd_add]; simp [h3, leaf_13_20_c4]
    have h5 : allCoverOdd leaf_13_20 13 165293 6 24000 0 = true := by rw [show 24000 = 20000 + 4000 by rfl, allCoverOdd_add]; simp [h4, leaf_13_20_c5]
    have h6 : allCoverOdd leaf_13_20 13 165293 6 28000 0 = true := by rw [show 28000 = 24000 + 4000 by rfl, allCoverOdd_add]; simp [h5, leaf_13_20_c6]
    have h7 : allCoverOdd leaf_13_20 13 165293 6 32000 0 = true := by rw [show 32000 = 28000 + 4000 by rfl, allCoverOdd_add]; simp [h6, leaf_13_20_c7]
    have h8 : allCoverOdd leaf_13_20 13 165293 6 36000 0 = true := by rw [show 36000 = 32000 + 4000 by rfl, allCoverOdd_add]; simp [h7, leaf_13_20_c8]
    have h9 : allCoverOdd leaf_13_20 13 165293 6 40000 0 = true := by rw [show 40000 = 36000 + 4000 by rfl, allCoverOdd_add]; simp [h8, leaf_13_20_c9]
    have h10 : allCoverOdd leaf_13_20 13 165293 6 44000 0 = true := by rw [show 44000 = 40000 + 4000 by rfl, allCoverOdd_add]; simp [h9, leaf_13_20_c10]
    have h11 : allCoverOdd leaf_13_20 13 165293 6 48000 0 = true := by rw [show 48000 = 44000 + 4000 by rfl, allCoverOdd_add]; simp [h10, leaf_13_20_c11]
    have h12 : allCoverOdd leaf_13_20 13 165293 6 52000 0 = true := by rw [show 52000 = 48000 + 4000 by rfl, allCoverOdd_add]; simp [h11, leaf_13_20_c12]
    have h13 : allCoverOdd leaf_13_20 13 165293 6 56000 0 = true := by rw [show 56000 = 52000 + 4000 by rfl, allCoverOdd_add]; simp [h12, leaf_13_20_c13]
    have h14 : allCoverOdd leaf_13_20 13 165293 6 60000 0 = true := by rw [show 60000 = 56000 + 4000 by rfl, allCoverOdd_add]; simp [h13, leaf_13_20_c14]
    have h15 : allCoverOdd leaf_13_20 13 165293 6 64000 0 = true := by rw [show 64000 = 60000 + 4000 by rfl, allCoverOdd_add]; simp [h14, leaf_13_20_c15]
    have h16 : allCoverOdd leaf_13_20 13 165293 6 68000 0 = true := by rw [show 68000 = 64000 + 4000 by rfl, allCoverOdd_add]; simp [h15, leaf_13_20_c16]
    have h17 : allCoverOdd leaf_13_20 13 165293 6 72000 0 = true := by rw [show 72000 = 68000 + 4000 by rfl, allCoverOdd_add]; simp [h16, leaf_13_20_c17]
    have h18 : allCoverOdd leaf_13_20 13 165293 6 76000 0 = true := by rw [show 76000 = 72000 + 4000 by rfl, allCoverOdd_add]; simp [h17, leaf_13_20_c18]
    have h19 : allCoverOdd leaf_13_20 13 165293 6 80000 0 = true := by rw [show 80000 = 76000 + 4000 by rfl, allCoverOdd_add]; simp [h18, leaf_13_20_c19]
    have h20 : allCoverOdd leaf_13_20 13 165293 6 82641 0 = true := by rw [show 82641 = 80000 + 2641 by rfl, allCoverOdd_add]; simp [h19, leaf_13_20_c20]
    exact h20
  exact allCover_of_odd leaf_13_20 13 165293 6 (by decide) (by simp) leaf_13_20_zero hcov

private lemma M_13_gt : 1 < M_13 := by decide +kernel

private lemma ps_13_dvd : ∀ x ∈ ps_13, 1 < x.1 ∧ x.1 ∣ M_13 := by decide +kernel

private lemma ps_13_cov : ∀ x ∈ ps_13, 1 < x.1 ∧ x.1 ∣ M_13 ∧ allCover x.2.2 13 x.1 x.2.1 x.1 0 = true := by
  intro x hx
  have hd := ps_13_dvd x hx
  simp only [ps_13, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨hd.1, hd.2, cov_13_00⟩
  · exact ⟨hd.1, hd.2, cov_13_01⟩
  · exact ⟨hd.1, hd.2, cov_13_02⟩
  · exact ⟨hd.1, hd.2, cov_13_03⟩
  · exact ⟨hd.1, hd.2, cov_13_04⟩
  · exact ⟨hd.1, hd.2, cov_13_05⟩
  · exact ⟨hd.1, hd.2, cov_13_06⟩
  · exact ⟨hd.1, hd.2, cov_13_07⟩
  · exact ⟨hd.1, hd.2, cov_13_08⟩
  · exact ⟨hd.1, hd.2, cov_13_09⟩
  · exact ⟨hd.1, hd.2, cov_13_10⟩
  · exact ⟨hd.1, hd.2, cov_13_11⟩
  · exact ⟨hd.1, hd.2, cov_13_12⟩
  · exact ⟨hd.1, hd.2, cov_13_13⟩
  · exact ⟨hd.1, hd.2, cov_13_14⟩
  · exact ⟨hd.1, hd.2, cov_13_15⟩
  · exact ⟨hd.1, hd.2, cov_13_16⟩
  · exact ⟨hd.1, hd.2, cov_13_17⟩
  · exact ⟨hd.1, hd.2, cov_13_18⟩
  · exact ⟨hd.1, hd.2, cov_13_19⟩
  · exact ⟨hd.1, hd.2, cov_13_20⟩

private lemma fac_13_0 : (2 - 1).factorial % M_13 = 1 := by simp [Nat.mod_eq_of_lt M_13_gt]

private lemma fac_13_1 : (2501).factorial % M_13 = 29298972625149780529377020199337601724220739920830437060566094991277929883324678808702725044279880846610521315 := by
  have h := congrArg Prod.snd pass_13_c0
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_13 M_13_gt 2500 2 1 (by omega)
    (by rw [show 2 - 1 = 1 by rfl]; exact fac_13_0.symm)
  rw [show 2 - 1 + 2500 = 2501 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_13_2 : (5001).factorial % M_13 = 740132177987346567651908004871121723503833923182625897656660340397271035032557924756876766901017818384342278 := by
  have h := congrArg Prod.snd pass_13_c1
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_13 M_13_gt 2500 2502 29298972625149780529377020199337601724220739920830437060566094991277929883324678808702725044279880846610521315 (by omega)
    (by rw [show 2502 - 1 = 2501 by rfl]; exact fac_13_1.symm)
  rw [show 2502 - 1 + 2500 = 5001 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_13_3 : (7501).factorial % M_13 = 214913918556221514566353190493695944099090215863697636476309903358060998763292105539873854218032148698794086 := by
  have h := congrArg Prod.snd pass_13_c2
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_13 M_13_gt 2500 5002 740132177987346567651908004871121723503833923182625897656660340397271035032557924756876766901017818384342278 (by omega)
    (by rw [show 5002 - 1 = 5001 by rfl]; exact fac_13_2.symm)
  rw [show 5002 - 1 + 2500 = 7501 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_13_4 : (10001).factorial % M_13 = 17669002821178610982985638598521883718564183674335134614400138201830833790821591287736898799210031203272545714 := by
  have h := congrArg Prod.snd pass_13_c3
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_13 M_13_gt 2500 7502 214913918556221514566353190493695944099090215863697636476309903358060998763292105539873854218032148698794086 (by omega)
    (by rw [show 7502 - 1 = 7501 by rfl]; exact fac_13_3.symm)
  rw [show 7502 - 1 + 2500 = 10001 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_13_5 : (12501).factorial % M_13 = 11945808444788594545800295401089989198803422474995934122640232326200773050831607344747679527765571105437860045 := by
  have h := congrArg Prod.snd pass_13_c4
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_13 M_13_gt 2500 10002 17669002821178610982985638598521883718564183674335134614400138201830833790821591287736898799210031203272545714 (by omega)
    (by rw [show 10002 - 1 = 10001 by rfl]; exact fac_13_4.symm)
  rw [show 10002 - 1 + 2500 = 12501 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_13_6 : (15001).factorial % M_13 = 18054945003343332495638932960359007906338319417901596441108069739660062845504357314614285232905305257864605420 := by
  have h := congrArg Prod.snd pass_13_c5
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_13 M_13_gt 2500 12502 11945808444788594545800295401089989198803422474995934122640232326200773050831607344747679527765571105437860045 (by omega)
    (by rw [show 12502 - 1 = 12501 by rfl]; exact fac_13_5.symm)
  rw [show 12502 - 1 + 2500 = 15001 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_13_7 : (17501).factorial % M_13 = 3837486531936001111344077419713751413681933552573228412680254562542629901143863596743576591299864820844880169 := by
  have h := congrArg Prod.snd pass_13_c6
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_13 M_13_gt 2500 15002 18054945003343332495638932960359007906338319417901596441108069739660062845504357314614285232905305257864605420 (by omega)
    (by rw [show 15002 - 1 = 15001 by rfl]; exact fac_13_6.symm)
  rw [show 15002 - 1 + 2500 = 17501 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_13_8 : (20001).factorial % M_13 = 23016939663737647268765807032318934889098648238296995669229316729087649237051211411530460155936566102546351990 := by
  have h := congrArg Prod.snd pass_13_c7
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_13 M_13_gt 2500 17502 3837486531936001111344077419713751413681933552573228412680254562542629901143863596743576591299864820844880169 (by omega)
    (by rw [show 17502 - 1 = 17501 by rfl]; exact fac_13_7.symm)
  rw [show 17502 - 1 + 2500 = 20001 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_13_9 : (22501).factorial % M_13 = 26534671417623497221686811209056257756005928851898486981712590430282665619340892146400135177376166693261476462 := by
  have h := congrArg Prod.snd pass_13_c8
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_13 M_13_gt 2500 20002 23016939663737647268765807032318934889098648238296995669229316729087649237051211411530460155936566102546351990 (by omega)
    (by rw [show 20002 - 1 = 20001 by rfl]; exact fac_13_8.symm)
  rw [show 20002 - 1 + 2500 = 22501 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_13_10 : (25001).factorial % M_13 = 26258081513563245831652179303423679570963568008329763264702799554473873684566601097186225506742687629610492766 := by
  have h := congrArg Prod.snd pass_13_c9
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_13 M_13_gt 2500 22502 26534671417623497221686811209056257756005928851898486981712590430282665619340892146400135177376166693261476462 (by omega)
    (by rw [show 22502 - 1 = 22501 by rfl]; exact fac_13_9.symm)
  rw [show 22502 - 1 + 2500 = 25001 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_13_11 : (27501).factorial % M_13 = 6246307354025007980368391595606107123633497275746311356405509140433006628840034393202221062651576997990742859 := by
  have h := congrArg Prod.snd pass_13_c10
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_13 M_13_gt 2500 25002 26258081513563245831652179303423679570963568008329763264702799554473873684566601097186225506742687629610492766 (by omega)
    (by rw [show 25002 - 1 = 25001 by rfl]; exact fac_13_10.symm)
  rw [show 25002 - 1 + 2500 = 27501 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_13_12 : (30001).factorial % M_13 = 21610152676109554911480345182147865580779087162347073617948146901457035333769702972666097030934311430050514993 := by
  have h := congrArg Prod.snd pass_13_c11
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_13 M_13_gt 2500 27502 6246307354025007980368391595606107123633497275746311356405509140433006628840034393202221062651576997990742859 (by omega)
    (by rw [show 27502 - 1 = 27501 by rfl]; exact fac_13_11.symm)
  rw [show 27502 - 1 + 2500 = 30001 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_13_13 : (32501).factorial % M_13 = 4113909425973261335803671876170545600403416438111191085222870794145037108273116164699496513508857183588200002 := by
  have h := congrArg Prod.snd pass_13_c12
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_13 M_13_gt 2500 30002 21610152676109554911480345182147865580779087162347073617948146901457035333769702972666097030934311430050514993 (by omega)
    (by rw [show 30002 - 1 = 30001 by rfl]; exact fac_13_12.symm)
  rw [show 30002 - 1 + 2500 = 32501 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_13_14 : (35001).factorial % M_13 = 9311218787375529671825530007940000337147713522745657341239968090021858072174781508031517301608170341274418710 := by
  have h := congrArg Prod.snd pass_13_c13
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_13 M_13_gt 2500 32502 4113909425973261335803671876170545600403416438111191085222870794145037108273116164699496513508857183588200002 (by omega)
    (by rw [show 32502 - 1 = 32501 by rfl]; exact fac_13_13.symm)
  rw [show 32502 - 1 + 2500 = 35001 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_13_15 : (37501).factorial % M_13 = 15905309638230152842963014529358520395789165117006644409869104757103999934322455576098801555354634606227474993 := by
  have h := congrArg Prod.snd pass_13_c14
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_13 M_13_gt 2500 35002 9311218787375529671825530007940000337147713522745657341239968090021858072174781508031517301608170341274418710 (by omega)
    (by rw [show 35002 - 1 = 35001 by rfl]; exact fac_13_14.symm)
  rw [show 35002 - 1 + 2500 = 37501 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_13_16 : (40001).factorial % M_13 = 16701384384135401054066067427053395732821904550630556704373200465714939906242470099666306618043984606467930369 := by
  have h := congrArg Prod.snd pass_13_c15
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_13 M_13_gt 2500 37502 15905309638230152842963014529358520395789165117006644409869104757103999934322455576098801555354634606227474993 (by omega)
    (by rw [show 37502 - 1 = 37501 by rfl]; exact fac_13_15.symm)
  rw [show 37502 - 1 + 2500 = 40001 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_13_17 : (42501).factorial % M_13 = 26340356141255139163135614362155749096384656506380942737855743962668592759130298267603405450609259807334478046 := by
  have h := congrArg Prod.snd pass_13_c16
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_13 M_13_gt 2500 40002 16701384384135401054066067427053395732821904550630556704373200465714939906242470099666306618043984606467930369 (by omega)
    (by rw [show 40002 - 1 = 40001 by rfl]; exact fac_13_16.symm)
  rw [show 40002 - 1 + 2500 = 42501 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_13_18 : (45001).factorial % M_13 = 13609040320286001183548874704827499754969439514253306381568824036203883723271990329652410822262262855720163768 := by
  have h := congrArg Prod.snd pass_13_c17
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_13 M_13_gt 2500 42502 26340356141255139163135614362155749096384656506380942737855743962668592759130298267603405450609259807334478046 (by omega)
    (by rw [show 42502 - 1 = 42501 by rfl]; exact fac_13_17.symm)
  rw [show 42502 - 1 + 2500 = 45001 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_13_19 : (47501).factorial % M_13 = 12098662643039353424200536364244690807512076536409716369670416183821843425699174004238848213228351713116463825 := by
  have h := congrArg Prod.snd pass_13_c18
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_13 M_13_gt 2500 45002 13609040320286001183548874704827499754969439514253306381568824036203883723271990329652410822262262855720163768 (by omega)
    (by rw [show 45002 - 1 = 45001 by rfl]; exact fac_13_18.symm)
  rw [show 45002 - 1 + 2500 = 47501 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_13_20 : (50001).factorial % M_13 = 3970360381359405291800859152391597479152902427146543525499355187914410079070971774857746316319044728857603575 := by
  have h := congrArg Prod.snd pass_13_c19
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_13 M_13_gt 2500 47502 12098662643039353424200536364244690807512076536409716369670416183821843425699174004238848213228351713116463825 (by omega)
    (by rw [show 47502 - 1 = 47501 by rfl]; exact fac_13_19.symm)
  rw [show 47502 - 1 + 2500 = 50001 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_13_21 : (52501).factorial % M_13 = 11734874133783625714132116446954811129138377161444738774399154537566834298616228373078077735994409030777640958 := by
  have h := congrArg Prod.snd pass_13_c20
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_13 M_13_gt 2500 50002 3970360381359405291800859152391597479152902427146543525499355187914410079070971774857746316319044728857603575 (by omega)
    (by rw [show 50002 - 1 = 50001 by rfl]; exact fac_13_20.symm)
  rw [show 50002 - 1 + 2500 = 52501 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_13_22 : (55001).factorial % M_13 = 4441490758853070391366033740186738901229511500222499520076229118298232668394481285068972137720266183429355691 := by
  have h := congrArg Prod.snd pass_13_c21
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_13 M_13_gt 2500 52502 11734874133783625714132116446954811129138377161444738774399154537566834298616228373078077735994409030777640958 (by omega)
    (by rw [show 52502 - 1 = 52501 by rfl]; exact fac_13_21.symm)
  rw [show 52502 - 1 + 2500 = 55001 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_13_23 : (57501).factorial % M_13 = 15570699006840525339158727006903385597420972606002137293218428361355465787791617564997478442446068206865041561 := by
  have h := congrArg Prod.snd pass_13_c22
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_13 M_13_gt 2500 55002 4441490758853070391366033740186738901229511500222499520076229118298232668394481285068972137720266183429355691 (by omega)
    (by rw [show 55002 - 1 = 55001 by rfl]; exact fac_13_22.symm)
  rw [show 55002 - 1 + 2500 = 57501 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_13_24 : (60001).factorial % M_13 = 24116797503414142476985973670786764724758169766168876810602210927362623575426769557661321289103048514595812704 := by
  have h := congrArg Prod.snd pass_13_c23
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_13 M_13_gt 2500 57502 15570699006840525339158727006903385597420972606002137293218428361355465787791617564997478442446068206865041561 (by omega)
    (by rw [show 57502 - 1 = 57501 by rfl]; exact fac_13_23.symm)
  rw [show 57502 - 1 + 2500 = 60001 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_13_25 : (62501).factorial % M_13 = 17675371029827566965449657606727540627146556186996419265812722214375947544440576185714403610752158635666806422 := by
  have h := congrArg Prod.snd pass_13_c24
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_13 M_13_gt 2500 60002 24116797503414142476985973670786764724758169766168876810602210927362623575426769557661321289103048514595812704 (by omega)
    (by rw [show 60002 - 1 = 60001 by rfl]; exact fac_13_24.symm)
  rw [show 60002 - 1 + 2500 = 62501 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_13_26 : (65001).factorial % M_13 = 32088665804303566424315706845294091062504856774724356678172930978911862551544987051096287604365271106415416549 := by
  have h := congrArg Prod.snd pass_13_c25
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_13 M_13_gt 2500 62502 17675371029827566965449657606727540627146556186996419265812722214375947544440576185714403610752158635666806422 (by omega)
    (by rw [show 62502 - 1 = 62501 by rfl]; exact fac_13_25.symm)
  rw [show 62502 - 1 + 2500 = 65001 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_13_27 : (67501).factorial % M_13 = 16978526754275286195048823645967867909620096559519932708525862492419739133306899578482564943611367268695657759 := by
  have h := congrArg Prod.snd pass_13_c26
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_13 M_13_gt 2500 65002 32088665804303566424315706845294091062504856774724356678172930978911862551544987051096287604365271106415416549 (by omega)
    (by rw [show 65002 - 1 = 65001 by rfl]; exact fac_13_26.symm)
  rw [show 65002 - 1 + 2500 = 67501 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_13_28 : (70001).factorial % M_13 = 34431467550407827764859930702077201257688936787735180031037849747526847814573513046965747572243604282163167241 := by
  have h := congrArg Prod.snd pass_13_c27
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_13 M_13_gt 2500 67502 16978526754275286195048823645967867909620096559519932708525862492419739133306899578482564943611367268695657759 (by omega)
    (by rw [show 67502 - 1 = 67501 by rfl]; exact fac_13_27.symm)
  rw [show 67502 - 1 + 2500 = 70001 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_13_29 : (72501).factorial % M_13 = 14777301992153891229000955549772168184620404845467736325837724125977395607873902807917884028168330820772027667 := by
  have h := congrArg Prod.snd pass_13_c28
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_13 M_13_gt 2500 70002 34431467550407827764859930702077201257688936787735180031037849747526847814573513046965747572243604282163167241 (by omega)
    (by rw [show 70002 - 1 = 70001 by rfl]; exact fac_13_28.symm)
  rw [show 70002 - 1 + 2500 = 72501 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_13_30 : (75001).factorial % M_13 = 2995682200817484877390283081814973685999289757943432348068339256445035031796074157655141231700761816223573706 := by
  have h := congrArg Prod.snd pass_13_c29
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_13 M_13_gt 2500 72502 14777301992153891229000955549772168184620404845467736325837724125977395607873902807917884028168330820772027667 (by omega)
    (by rw [show 72502 - 1 = 72501 by rfl]; exact fac_13_29.symm)
  rw [show 72502 - 1 + 2500 = 75001 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_13_31 : (77501).factorial % M_13 = 24951842540606202727945783336550195910987700915742579419782374653406061982551526368132109897132630911761633831 := by
  have h := congrArg Prod.snd pass_13_c30
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_13 M_13_gt 2500 75002 2995682200817484877390283081814973685999289757943432348068339256445035031796074157655141231700761816223573706 (by omega)
    (by rw [show 75002 - 1 = 75001 by rfl]; exact fac_13_30.symm)
  rw [show 75002 - 1 + 2500 = 77501 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_13_32 : (80001).factorial % M_13 = 13520727499791108018393014877235141373876446504256317369789707228003216090253792102441038456484604870150103743 := by
  have h := congrArg Prod.snd pass_13_c31
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_13 M_13_gt 2500 77502 24951842540606202727945783336550195910987700915742579419782374653406061982551526368132109897132630911761633831 (by omega)
    (by rw [show 77502 - 1 = 77501 by rfl]; exact fac_13_31.symm)
  rw [show 77502 - 1 + 2500 = 80001 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_13_33 : (82501).factorial % M_13 = 23676410032294547082235390574219620944654851522857883435322106963748604884054912106634661197077057956248449603 := by
  have h := congrArg Prod.snd pass_13_c32
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_13 M_13_gt 2500 80002 13520727499791108018393014877235141373876446504256317369789707228003216090253792102441038456484604870150103743 (by omega)
    (by rw [show 80002 - 1 = 80001 by rfl]; exact fac_13_32.symm)
  rw [show 80002 - 1 + 2500 = 82501 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_13_34 : (85001).factorial % M_13 = 12354826323097743556937472085932901316009185723391496087896389852776007784709436781001068556099953190166061356 := by
  have h := congrArg Prod.snd pass_13_c33
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_13 M_13_gt 2500 82502 23676410032294547082235390574219620944654851522857883435322106963748604884054912106634661197077057956248449603 (by omega)
    (by rw [show 82502 - 1 = 82501 by rfl]; exact fac_13_33.symm)
  rw [show 82502 - 1 + 2500 = 85001 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_13_35 : (87501).factorial % M_13 = 18068764481222254433779421519820104701756697755178904356696544236539159943462361539613344361892871046207376573 := by
  have h := congrArg Prod.snd pass_13_c34
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_13 M_13_gt 2500 85002 12354826323097743556937472085932901316009185723391496087896389852776007784709436781001068556099953190166061356 (by omega)
    (by rw [show 85002 - 1 = 85001 by rfl]; exact fac_13_34.symm)
  rw [show 85002 - 1 + 2500 = 87501 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_13_36 : (90001).factorial % M_13 = 1481083659052656180664862803609274720779901770923583927774305255831061623774657549441778779741916273938446036 := by
  have h := congrArg Prod.snd pass_13_c35
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_13 M_13_gt 2500 87502 18068764481222254433779421519820104701756697755178904356696544236539159943462361539613344361892871046207376573 (by omega)
    (by rw [show 87502 - 1 = 87501 by rfl]; exact fac_13_35.symm)
  rw [show 87502 - 1 + 2500 = 90001 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_13_37 : (92501).factorial % M_13 = 11675001671709733169492664385278332269147185250644738250966636317480312539774287452566994923535530048838139042 := by
  have h := congrArg Prod.snd pass_13_c36
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_13 M_13_gt 2500 90002 1481083659052656180664862803609274720779901770923583927774305255831061623774657549441778779741916273938446036 (by omega)
    (by rw [show 90002 - 1 = 90001 by rfl]; exact fac_13_36.symm)
  rw [show 90002 - 1 + 2500 = 92501 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_13_38 : (95001).factorial % M_13 = 13991043167668869422425901501846762108726182985537364921136562625546570694777819454039240161594605080395581658 := by
  have h := congrArg Prod.snd pass_13_c37
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_13 M_13_gt 2500 92502 11675001671709733169492664385278332269147185250644738250966636317480312539774287452566994923535530048838139042 (by omega)
    (by rw [show 92502 - 1 = 92501 by rfl]; exact fac_13_37.symm)
  rw [show 92502 - 1 + 2500 = 95001 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_13_39 : (97501).factorial % M_13 = 27826441796810263422373339612144237718540077459489956838626855321812379817691395326992807887757362047659707095 := by
  have h := congrArg Prod.snd pass_13_c38
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_13 M_13_gt 2500 95002 13991043167668869422425901501846762108726182985537364921136562625546570694777819454039240161594605080395581658 (by omega)
    (by rw [show 95002 - 1 = 95001 by rfl]; exact fac_13_38.symm)
  rw [show 95002 - 1 + 2500 = 97501 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_13_40 : (100001).factorial % M_13 = 26842104635074047244812068383846614013921931797212332645521130227144410808112790787276125762075719514271057622 := by
  have h := congrArg Prod.snd pass_13_c39
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_13 M_13_gt 2500 97502 27826441796810263422373339612144237718540077459489956838626855321812379817691395326992807887757362047659707095 (by omega)
    (by rw [show 97502 - 1 = 97501 by rfl]; exact fac_13_39.symm)
  rw [show 97502 - 1 + 2500 = 100001 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_13_41 : (102501).factorial % M_13 = 32894892570921352865968789437090836380277802829029046833028211307930461827036075195388792807750558908889452718 := by
  have h := congrArg Prod.snd pass_13_c40
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_13 M_13_gt 2500 100002 26842104635074047244812068383846614013921931797212332645521130227144410808112790787276125762075719514271057622 (by omega)
    (by rw [show 100002 - 1 = 100001 by rfl]; exact fac_13_40.symm)
  rw [show 100002 - 1 + 2500 = 102501 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_13_42 : (105001).factorial % M_13 = 25258582306927919679768734770085901747745866473065861467428936588920260523805292524476796649504549517011488930 := by
  have h := congrArg Prod.snd pass_13_c41
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_13 M_13_gt 2500 102502 32894892570921352865968789437090836380277802829029046833028211307930461827036075195388792807750558908889452718 (by omega)
    (by rw [show 102502 - 1 = 102501 by rfl]; exact fac_13_41.symm)
  rw [show 102502 - 1 + 2500 = 105001 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_13_43 : (107501).factorial % M_13 = 24119748508868102276094153928760719935460018953588344120139290097222484874020345670283700733470220644538554833 := by
  have h := congrArg Prod.snd pass_13_c42
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_13 M_13_gt 2500 105002 25258582306927919679768734770085901747745866473065861467428936588920260523805292524476796649504549517011488930 (by omega)
    (by rw [show 105002 - 1 = 105001 by rfl]; exact fac_13_42.symm)
  rw [show 105002 - 1 + 2500 = 107501 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_13_44 : (110001).factorial % M_13 = 24013619692991855619670028653983942889951858190825384552773133060023329614990284941135624041728834936168466770 := by
  have h := congrArg Prod.snd pass_13_c43
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_13 M_13_gt 2500 107502 24119748508868102276094153928760719935460018953588344120139290097222484874020345670283700733470220644538554833 (by omega)
    (by rw [show 107502 - 1 = 107501 by rfl]; exact fac_13_43.symm)
  rw [show 107502 - 1 + 2500 = 110001 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_13_45 : (112501).factorial % M_13 = 34519027558749637234489449146786811110356815226079401230448311960548724254027566869764091421519069498601694404 := by
  have h := congrArg Prod.snd pass_13_c44
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_13 M_13_gt 2500 110002 24013619692991855619670028653983942889951858190825384552773133060023329614990284941135624041728834936168466770 (by omega)
    (by rw [show 110002 - 1 = 110001 by rfl]; exact fac_13_44.symm)
  rw [show 110002 - 1 + 2500 = 112501 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_13_46 : (115001).factorial % M_13 = 2637421776890098917133706656069703411967550839272275744179508638828893466157414974715969570037051018374245025 := by
  have h := congrArg Prod.snd pass_13_c45
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_13 M_13_gt 2500 112502 34519027558749637234489449146786811110356815226079401230448311960548724254027566869764091421519069498601694404 (by omega)
    (by rw [show 112502 - 1 = 112501 by rfl]; exact fac_13_45.symm)
  rw [show 112502 - 1 + 2500 = 115001 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_13_47 : (117501).factorial % M_13 = 29803494024605284755932153821244170383975272335590252146875892570343183503261759928344587907201973878516016452 := by
  have h := congrArg Prod.snd pass_13_c46
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_13 M_13_gt 2500 115002 2637421776890098917133706656069703411967550839272275744179508638828893466157414974715969570037051018374245025 (by omega)
    (by rw [show 115002 - 1 = 115001 by rfl]; exact fac_13_46.symm)
  rw [show 115002 - 1 + 2500 = 117501 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_13_48 : (120001).factorial % M_13 = 17568110769260537905616920251432580025289855485452387106585079098832897806284953950939430877936794422716885179 := by
  have h := congrArg Prod.snd pass_13_c47
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_13 M_13_gt 2500 117502 29803494024605284755932153821244170383975272335590252146875892570343183503261759928344587907201973878516016452 (by omega)
    (by rw [show 117502 - 1 = 117501 by rfl]; exact fac_13_47.symm)
  rw [show 117502 - 1 + 2500 = 120001 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_13_49 : (122501).factorial % M_13 = 7656566293616730973692912615302457322580519338875621551696103682351656794105567320827616957085672281778249339 := by
  have h := congrArg Prod.snd pass_13_c48
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_13 M_13_gt 2500 120002 17568110769260537905616920251432580025289855485452387106585079098832897806284953950939430877936794422716885179 (by omega)
    (by rw [show 120002 - 1 = 120001 by rfl]; exact fac_13_48.symm)
  rw [show 120002 - 1 + 2500 = 122501 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_13_50 : (125001).factorial % M_13 = 4826489623372676781451487124000338896734558815370823594004426662904231965478738605270281237569619467576593501 := by
  have h := congrArg Prod.snd pass_13_c49
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_13 M_13_gt 2500 122502 7656566293616730973692912615302457322580519338875621551696103682351656794105567320827616957085672281778249339 (by omega)
    (by rw [show 122502 - 1 = 122501 by rfl]; exact fac_13_49.symm)
  rw [show 122502 - 1 + 2500 = 125001 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_13_51 : (127501).factorial % M_13 = 32617973331126170912564352179417867576308263730279456848487713785298128626212767791780752156907341092070708324 := by
  have h := congrArg Prod.snd pass_13_c50
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_13 M_13_gt 2500 125002 4826489623372676781451487124000338896734558815370823594004426662904231965478738605270281237569619467576593501 (by omega)
    (by rw [show 125002 - 1 = 125001 by rfl]; exact fac_13_50.symm)
  rw [show 125002 - 1 + 2500 = 127501 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_13_52 : (130001).factorial % M_13 = 8436412658117722731488287632522783710508499042113735300376526957002922698085346662731722395305735842335299078 := by
  have h := congrArg Prod.snd pass_13_c51
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_13 M_13_gt 2500 127502 32617973331126170912564352179417867576308263730279456848487713785298128626212767791780752156907341092070708324 (by omega)
    (by rw [show 127502 - 1 = 127501 by rfl]; exact fac_13_51.symm)
  rw [show 127502 - 1 + 2500 = 130001 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_13_53 : (132501).factorial % M_13 = 17848227391282719037585755346266614010758931379024926877380178568235392406588377592158919765485651156227929562 := by
  have h := congrArg Prod.snd pass_13_c52
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_13 M_13_gt 2500 130002 8436412658117722731488287632522783710508499042113735300376526957002922698085346662731722395305735842335299078 (by omega)
    (by rw [show 130002 - 1 = 130001 by rfl]; exact fac_13_52.symm)
  rw [show 130002 - 1 + 2500 = 132501 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_13_54 : (135001).factorial % M_13 = 29490147744952350490749196322238979866191255285055657976584632353175656524620715970650881699741096937214323096 := by
  have h := congrArg Prod.snd pass_13_c53
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_13 M_13_gt 2500 132502 17848227391282719037585755346266614010758931379024926877380178568235392406588377592158919765485651156227929562 (by omega)
    (by rw [show 132502 - 1 = 132501 by rfl]; exact fac_13_53.symm)
  rw [show 132502 - 1 + 2500 = 135001 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_13_55 : (137501).factorial % M_13 = 20080894971336202939972280393773674932792106383922650293286708395906255963081079982464021792456822880324375645 := by
  have h := congrArg Prod.snd pass_13_c54
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_13 M_13_gt 2500 135002 29490147744952350490749196322238979866191255285055657976584632353175656524620715970650881699741096937214323096 (by omega)
    (by rw [show 135002 - 1 = 135001 by rfl]; exact fac_13_54.symm)
  rw [show 135002 - 1 + 2500 = 137501 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_13_56 : (140001).factorial % M_13 = 11868715169211591162192495959205303290954696935947955782049113821017324528765623855599091980805939298026585580 := by
  have h := congrArg Prod.snd pass_13_c55
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_13 M_13_gt 2500 137502 20080894971336202939972280393773674932792106383922650293286708395906255963081079982464021792456822880324375645 (by omega)
    (by rw [show 137502 - 1 = 137501 by rfl]; exact fac_13_55.symm)
  rw [show 137502 - 1 + 2500 = 140001 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_13_57 : (142501).factorial % M_13 = 34000587953184288532810902231689864739825425097190547912873706198756761839417429889215280581979573670858948126 := by
  have h := congrArg Prod.snd pass_13_c56
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_13 M_13_gt 2500 140002 11868715169211591162192495959205303290954696935947955782049113821017324528765623855599091980805939298026585580 (by omega)
    (by rw [show 140002 - 1 = 140001 by rfl]; exact fac_13_56.symm)
  rw [show 140002 - 1 + 2500 = 142501 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_13_58 : (145001).factorial % M_13 = 2165594763796370150360810684764167115694319193926733800603105089163913065707468405806492459778555080330191058 := by
  have h := congrArg Prod.snd pass_13_c57
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_13 M_13_gt 2500 142502 34000587953184288532810902231689864739825425097190547912873706198756761839417429889215280581979573670858948126 (by omega)
    (by rw [show 142502 - 1 = 142501 by rfl]; exact fac_13_57.symm)
  rw [show 142502 - 1 + 2500 = 145001 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_13_59 : (147501).factorial % M_13 = 12652089237185652150815612897700202990965825531400445336606414264381657357303388099185431149021602055673735829 := by
  have h := congrArg Prod.snd pass_13_c58
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_13 M_13_gt 2500 145002 2165594763796370150360810684764167115694319193926733800603105089163913065707468405806492459778555080330191058 (by omega)
    (by rw [show 145002 - 1 = 145001 by rfl]; exact fac_13_58.symm)
  rw [show 145002 - 1 + 2500 = 147501 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_13_60 : (150001).factorial % M_13 = 25543502001729326511801026386110694372730041959039822331323346981321333842457733905051444716754122709929201379 := by
  have h := congrArg Prod.snd pass_13_c59
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_13 M_13_gt 2500 147502 12652089237185652150815612897700202990965825531400445336606414264381657357303388099185431149021602055673735829 (by omega)
    (by rw [show 147502 - 1 = 147501 by rfl]; exact fac_13_59.symm)
  rw [show 147502 - 1 + 2500 = 150001 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_13_61 : (152501).factorial % M_13 = 17050222793340159163938545082041365026933764732416618690607957801699945322846748720715209620560459601018144911 := by
  have h := congrArg Prod.snd pass_13_c60
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_13 M_13_gt 2500 150002 25543502001729326511801026386110694372730041959039822331323346981321333842457733905051444716754122709929201379 (by omega)
    (by rw [show 150002 - 1 = 150001 by rfl]; exact fac_13_60.symm)
  rw [show 150002 - 1 + 2500 = 152501 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_13_62 : (155001).factorial % M_13 = 32257446102188956471332900154142795555019291408973839970373867098873598407252934051340406455365681524677849608 := by
  have h := congrArg Prod.snd pass_13_c61
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_13 M_13_gt 2500 152502 17050222793340159163938545082041365026933764732416618690607957801699945322846748720715209620560459601018144911 (by omega)
    (by rw [show 152502 - 1 = 152501 by rfl]; exact fac_13_61.symm)
  rw [show 152502 - 1 + 2500 = 155001 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_13_63 : (157501).factorial % M_13 = 16649586038942764428963383630752810700549447677689773839972824367855707136970210488132535385325763800969563422 := by
  have h := congrArg Prod.snd pass_13_c62
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_13 M_13_gt 2500 155002 32257446102188956471332900154142795555019291408973839970373867098873598407252934051340406455365681524677849608 (by omega)
    (by rw [show 155002 - 1 = 155001 by rfl]; exact fac_13_62.symm)
  rw [show 155002 - 1 + 2500 = 157501 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_13_64 : (160001).factorial % M_13 = 5945879994314448892976028887012279853658500343490740493249729985160565645584726837675431264581770860698298845 := by
  have h := congrArg Prod.snd pass_13_c63
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_13 M_13_gt 2500 157502 16649586038942764428963383630752810700549447677689773839972824367855707136970210488132535385325763800969563422 (by omega)
    (by rw [show 157502 - 1 = 157501 by rfl]; exact fac_13_63.symm)
  rw [show 157502 - 1 + 2500 = 160001 by rfl] at hf
  exact hf.symm.trans h

private lemma fac_13_65 : (162501).factorial % M_13 = 7752807388446874294044247356935963530417432444240526973317841046666911810430632177757310976150378521521234033 := by
  have h := congrArg Prod.snd pass_13_c64
  rw [filterLeafPassMultiState_eq] at h; dsimp only at h
  have hf := facModAux_eq M_13 M_13_gt 2500 160002 5945879994314448892976028887012279853658500343490740493249729985160565645584726837675431264581770860698298845 (by omega)
    (by rw [show 160002 - 1 = 160001 by rfl]; exact fac_13_64.symm)
  rw [show 160002 - 1 + 2500 = 162501 by rfl] at hf
  exact hf.symm.trans h

private lemma solve_k13 {A B : ℕ} (hA2 : 2 ≤ A) (hA_le : A ≤ 165000) (hAB : A ≤ B)
    (hEq : A.factorial = ∏ i ∈ Finset.range 13, (B + 1 + i)) : False := by
  have hmem : A ∈ ([13, 14] : List ℕ) := by
    by_cases h0 : A < 2502
    · have hc := congrArg Prod.fst pass_13_c0
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_13 M_13_gt ps_13 13 ps_13_cov 2500 2 1 [] A B (by omega) (by rw [show 2 - 1 = 1 by rfl]; exact fac_13_0.symm) (by omega) h0 hEq
      simpa [hc] using hm
    by_cases h1 : A < 5002
    · have hc := congrArg Prod.fst pass_13_c1
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_13 M_13_gt ps_13 13 ps_13_cov 2500 2502 29298972625149780529377020199337601724220739920830437060566094991277929883324678808702725044279880846610521315 [] A B (by omega) (by rw [show 2502 - 1 = 2501 by rfl]; exact fac_13_1.symm) (by omega) h1 hEq
      simp [hc] at hm
    by_cases h2 : A < 7502
    · have hc := congrArg Prod.fst pass_13_c2
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_13 M_13_gt ps_13 13 ps_13_cov 2500 5002 740132177987346567651908004871121723503833923182625897656660340397271035032557924756876766901017818384342278 [] A B (by omega) (by rw [show 5002 - 1 = 5001 by rfl]; exact fac_13_2.symm) (by omega) h2 hEq
      simp [hc] at hm
    by_cases h3 : A < 10002
    · have hc := congrArg Prod.fst pass_13_c3
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_13 M_13_gt ps_13 13 ps_13_cov 2500 7502 214913918556221514566353190493695944099090215863697636476309903358060998763292105539873854218032148698794086 [] A B (by omega) (by rw [show 7502 - 1 = 7501 by rfl]; exact fac_13_3.symm) (by omega) h3 hEq
      simp [hc] at hm
    by_cases h4 : A < 12502
    · have hc := congrArg Prod.fst pass_13_c4
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_13 M_13_gt ps_13 13 ps_13_cov 2500 10002 17669002821178610982985638598521883718564183674335134614400138201830833790821591287736898799210031203272545714 [] A B (by omega) (by rw [show 10002 - 1 = 10001 by rfl]; exact fac_13_4.symm) (by omega) h4 hEq
      simp [hc] at hm
    by_cases h5 : A < 15002
    · have hc := congrArg Prod.fst pass_13_c5
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_13 M_13_gt ps_13 13 ps_13_cov 2500 12502 11945808444788594545800295401089989198803422474995934122640232326200773050831607344747679527765571105437860045 [] A B (by omega) (by rw [show 12502 - 1 = 12501 by rfl]; exact fac_13_5.symm) (by omega) h5 hEq
      simp [hc] at hm
    by_cases h6 : A < 17502
    · have hc := congrArg Prod.fst pass_13_c6
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_13 M_13_gt ps_13 13 ps_13_cov 2500 15002 18054945003343332495638932960359007906338319417901596441108069739660062845504357314614285232905305257864605420 [] A B (by omega) (by rw [show 15002 - 1 = 15001 by rfl]; exact fac_13_6.symm) (by omega) h6 hEq
      simp [hc] at hm
    by_cases h7 : A < 20002
    · have hc := congrArg Prod.fst pass_13_c7
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_13 M_13_gt ps_13 13 ps_13_cov 2500 17502 3837486531936001111344077419713751413681933552573228412680254562542629901143863596743576591299864820844880169 [] A B (by omega) (by rw [show 17502 - 1 = 17501 by rfl]; exact fac_13_7.symm) (by omega) h7 hEq
      simp [hc] at hm
    by_cases h8 : A < 22502
    · have hc := congrArg Prod.fst pass_13_c8
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_13 M_13_gt ps_13 13 ps_13_cov 2500 20002 23016939663737647268765807032318934889098648238296995669229316729087649237051211411530460155936566102546351990 [] A B (by omega) (by rw [show 20002 - 1 = 20001 by rfl]; exact fac_13_8.symm) (by omega) h8 hEq
      simp [hc] at hm
    by_cases h9 : A < 25002
    · have hc := congrArg Prod.fst pass_13_c9
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_13 M_13_gt ps_13 13 ps_13_cov 2500 22502 26534671417623497221686811209056257756005928851898486981712590430282665619340892146400135177376166693261476462 [] A B (by omega) (by rw [show 22502 - 1 = 22501 by rfl]; exact fac_13_9.symm) (by omega) h9 hEq
      simp [hc] at hm
    by_cases h10 : A < 27502
    · have hc := congrArg Prod.fst pass_13_c10
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_13 M_13_gt ps_13 13 ps_13_cov 2500 25002 26258081513563245831652179303423679570963568008329763264702799554473873684566601097186225506742687629610492766 [] A B (by omega) (by rw [show 25002 - 1 = 25001 by rfl]; exact fac_13_10.symm) (by omega) h10 hEq
      simp [hc] at hm
    by_cases h11 : A < 30002
    · have hc := congrArg Prod.fst pass_13_c11
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_13 M_13_gt ps_13 13 ps_13_cov 2500 27502 6246307354025007980368391595606107123633497275746311356405509140433006628840034393202221062651576997990742859 [] A B (by omega) (by rw [show 27502 - 1 = 27501 by rfl]; exact fac_13_11.symm) (by omega) h11 hEq
      simp [hc] at hm
    by_cases h12 : A < 32502
    · have hc := congrArg Prod.fst pass_13_c12
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_13 M_13_gt ps_13 13 ps_13_cov 2500 30002 21610152676109554911480345182147865580779087162347073617948146901457035333769702972666097030934311430050514993 [] A B (by omega) (by rw [show 30002 - 1 = 30001 by rfl]; exact fac_13_12.symm) (by omega) h12 hEq
      simp [hc] at hm
    by_cases h13 : A < 35002
    · have hc := congrArg Prod.fst pass_13_c13
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_13 M_13_gt ps_13 13 ps_13_cov 2500 32502 4113909425973261335803671876170545600403416438111191085222870794145037108273116164699496513508857183588200002 [] A B (by omega) (by rw [show 32502 - 1 = 32501 by rfl]; exact fac_13_13.symm) (by omega) h13 hEq
      simp [hc] at hm
    by_cases h14 : A < 37502
    · have hc := congrArg Prod.fst pass_13_c14
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_13 M_13_gt ps_13 13 ps_13_cov 2500 35002 9311218787375529671825530007940000337147713522745657341239968090021858072174781508031517301608170341274418710 [] A B (by omega) (by rw [show 35002 - 1 = 35001 by rfl]; exact fac_13_14.symm) (by omega) h14 hEq
      simp [hc] at hm
    by_cases h15 : A < 40002
    · have hc := congrArg Prod.fst pass_13_c15
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_13 M_13_gt ps_13 13 ps_13_cov 2500 37502 15905309638230152842963014529358520395789165117006644409869104757103999934322455576098801555354634606227474993 [] A B (by omega) (by rw [show 37502 - 1 = 37501 by rfl]; exact fac_13_15.symm) (by omega) h15 hEq
      simp [hc] at hm
    by_cases h16 : A < 42502
    · have hc := congrArg Prod.fst pass_13_c16
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_13 M_13_gt ps_13 13 ps_13_cov 2500 40002 16701384384135401054066067427053395732821904550630556704373200465714939906242470099666306618043984606467930369 [] A B (by omega) (by rw [show 40002 - 1 = 40001 by rfl]; exact fac_13_16.symm) (by omega) h16 hEq
      simp [hc] at hm
    by_cases h17 : A < 45002
    · have hc := congrArg Prod.fst pass_13_c17
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_13 M_13_gt ps_13 13 ps_13_cov 2500 42502 26340356141255139163135614362155749096384656506380942737855743962668592759130298267603405450609259807334478046 [] A B (by omega) (by rw [show 42502 - 1 = 42501 by rfl]; exact fac_13_17.symm) (by omega) h17 hEq
      simp [hc] at hm
    by_cases h18 : A < 47502
    · have hc := congrArg Prod.fst pass_13_c18
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_13 M_13_gt ps_13 13 ps_13_cov 2500 45002 13609040320286001183548874704827499754969439514253306381568824036203883723271990329652410822262262855720163768 [] A B (by omega) (by rw [show 45002 - 1 = 45001 by rfl]; exact fac_13_18.symm) (by omega) h18 hEq
      simp [hc] at hm
    by_cases h19 : A < 50002
    · have hc := congrArg Prod.fst pass_13_c19
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_13 M_13_gt ps_13 13 ps_13_cov 2500 47502 12098662643039353424200536364244690807512076536409716369670416183821843425699174004238848213228351713116463825 [] A B (by omega) (by rw [show 47502 - 1 = 47501 by rfl]; exact fac_13_19.symm) (by omega) h19 hEq
      simp [hc] at hm
    by_cases h20 : A < 52502
    · have hc := congrArg Prod.fst pass_13_c20
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_13 M_13_gt ps_13 13 ps_13_cov 2500 50002 3970360381359405291800859152391597479152902427146543525499355187914410079070971774857746316319044728857603575 [] A B (by omega) (by rw [show 50002 - 1 = 50001 by rfl]; exact fac_13_20.symm) (by omega) h20 hEq
      simp [hc] at hm
    by_cases h21 : A < 55002
    · have hc := congrArg Prod.fst pass_13_c21
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_13 M_13_gt ps_13 13 ps_13_cov 2500 52502 11734874133783625714132116446954811129138377161444738774399154537566834298616228373078077735994409030777640958 [] A B (by omega) (by rw [show 52502 - 1 = 52501 by rfl]; exact fac_13_21.symm) (by omega) h21 hEq
      simp [hc] at hm
    by_cases h22 : A < 57502
    · have hc := congrArg Prod.fst pass_13_c22
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_13 M_13_gt ps_13 13 ps_13_cov 2500 55002 4441490758853070391366033740186738901229511500222499520076229118298232668394481285068972137720266183429355691 [] A B (by omega) (by rw [show 55002 - 1 = 55001 by rfl]; exact fac_13_22.symm) (by omega) h22 hEq
      simp [hc] at hm
    by_cases h23 : A < 60002
    · have hc := congrArg Prod.fst pass_13_c23
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_13 M_13_gt ps_13 13 ps_13_cov 2500 57502 15570699006840525339158727006903385597420972606002137293218428361355465787791617564997478442446068206865041561 [] A B (by omega) (by rw [show 57502 - 1 = 57501 by rfl]; exact fac_13_23.symm) (by omega) h23 hEq
      simp [hc] at hm
    by_cases h24 : A < 62502
    · have hc := congrArg Prod.fst pass_13_c24
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_13 M_13_gt ps_13 13 ps_13_cov 2500 60002 24116797503414142476985973670786764724758169766168876810602210927362623575426769557661321289103048514595812704 [] A B (by omega) (by rw [show 60002 - 1 = 60001 by rfl]; exact fac_13_24.symm) (by omega) h24 hEq
      simp [hc] at hm
    by_cases h25 : A < 65002
    · have hc := congrArg Prod.fst pass_13_c25
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_13 M_13_gt ps_13 13 ps_13_cov 2500 62502 17675371029827566965449657606727540627146556186996419265812722214375947544440576185714403610752158635666806422 [] A B (by omega) (by rw [show 62502 - 1 = 62501 by rfl]; exact fac_13_25.symm) (by omega) h25 hEq
      simp [hc] at hm
    by_cases h26 : A < 67502
    · have hc := congrArg Prod.fst pass_13_c26
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_13 M_13_gt ps_13 13 ps_13_cov 2500 65002 32088665804303566424315706845294091062504856774724356678172930978911862551544987051096287604365271106415416549 [] A B (by omega) (by rw [show 65002 - 1 = 65001 by rfl]; exact fac_13_26.symm) (by omega) h26 hEq
      simp [hc] at hm
    by_cases h27 : A < 70002
    · have hc := congrArg Prod.fst pass_13_c27
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_13 M_13_gt ps_13 13 ps_13_cov 2500 67502 16978526754275286195048823645967867909620096559519932708525862492419739133306899578482564943611367268695657759 [] A B (by omega) (by rw [show 67502 - 1 = 67501 by rfl]; exact fac_13_27.symm) (by omega) h27 hEq
      simp [hc] at hm
    by_cases h28 : A < 72502
    · have hc := congrArg Prod.fst pass_13_c28
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_13 M_13_gt ps_13 13 ps_13_cov 2500 70002 34431467550407827764859930702077201257688936787735180031037849747526847814573513046965747572243604282163167241 [] A B (by omega) (by rw [show 70002 - 1 = 70001 by rfl]; exact fac_13_28.symm) (by omega) h28 hEq
      simp [hc] at hm
    by_cases h29 : A < 75002
    · have hc := congrArg Prod.fst pass_13_c29
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_13 M_13_gt ps_13 13 ps_13_cov 2500 72502 14777301992153891229000955549772168184620404845467736325837724125977395607873902807917884028168330820772027667 [] A B (by omega) (by rw [show 72502 - 1 = 72501 by rfl]; exact fac_13_29.symm) (by omega) h29 hEq
      simp [hc] at hm
    by_cases h30 : A < 77502
    · have hc := congrArg Prod.fst pass_13_c30
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_13 M_13_gt ps_13 13 ps_13_cov 2500 75002 2995682200817484877390283081814973685999289757943432348068339256445035031796074157655141231700761816223573706 [] A B (by omega) (by rw [show 75002 - 1 = 75001 by rfl]; exact fac_13_30.symm) (by omega) h30 hEq
      simp [hc] at hm
    by_cases h31 : A < 80002
    · have hc := congrArg Prod.fst pass_13_c31
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_13 M_13_gt ps_13 13 ps_13_cov 2500 77502 24951842540606202727945783336550195910987700915742579419782374653406061982551526368132109897132630911761633831 [] A B (by omega) (by rw [show 77502 - 1 = 77501 by rfl]; exact fac_13_31.symm) (by omega) h31 hEq
      simp [hc] at hm
    by_cases h32 : A < 82502
    · have hc := congrArg Prod.fst pass_13_c32
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_13 M_13_gt ps_13 13 ps_13_cov 2500 80002 13520727499791108018393014877235141373876446504256317369789707228003216090253792102441038456484604870150103743 [] A B (by omega) (by rw [show 80002 - 1 = 80001 by rfl]; exact fac_13_32.symm) (by omega) h32 hEq
      simp [hc] at hm
    by_cases h33 : A < 85002
    · have hc := congrArg Prod.fst pass_13_c33
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_13 M_13_gt ps_13 13 ps_13_cov 2500 82502 23676410032294547082235390574219620944654851522857883435322106963748604884054912106634661197077057956248449603 [] A B (by omega) (by rw [show 82502 - 1 = 82501 by rfl]; exact fac_13_33.symm) (by omega) h33 hEq
      simp [hc] at hm
    by_cases h34 : A < 87502
    · have hc := congrArg Prod.fst pass_13_c34
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_13 M_13_gt ps_13 13 ps_13_cov 2500 85002 12354826323097743556937472085932901316009185723391496087896389852776007784709436781001068556099953190166061356 [] A B (by omega) (by rw [show 85002 - 1 = 85001 by rfl]; exact fac_13_34.symm) (by omega) h34 hEq
      simp [hc] at hm
    by_cases h35 : A < 90002
    · have hc := congrArg Prod.fst pass_13_c35
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_13 M_13_gt ps_13 13 ps_13_cov 2500 87502 18068764481222254433779421519820104701756697755178904356696544236539159943462361539613344361892871046207376573 [] A B (by omega) (by rw [show 87502 - 1 = 87501 by rfl]; exact fac_13_35.symm) (by omega) h35 hEq
      simp [hc] at hm
    by_cases h36 : A < 92502
    · have hc := congrArg Prod.fst pass_13_c36
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_13 M_13_gt ps_13 13 ps_13_cov 2500 90002 1481083659052656180664862803609274720779901770923583927774305255831061623774657549441778779741916273938446036 [] A B (by omega) (by rw [show 90002 - 1 = 90001 by rfl]; exact fac_13_36.symm) (by omega) h36 hEq
      simp [hc] at hm
    by_cases h37 : A < 95002
    · have hc := congrArg Prod.fst pass_13_c37
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_13 M_13_gt ps_13 13 ps_13_cov 2500 92502 11675001671709733169492664385278332269147185250644738250966636317480312539774287452566994923535530048838139042 [] A B (by omega) (by rw [show 92502 - 1 = 92501 by rfl]; exact fac_13_37.symm) (by omega) h37 hEq
      simp [hc] at hm
    by_cases h38 : A < 97502
    · have hc := congrArg Prod.fst pass_13_c38
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_13 M_13_gt ps_13 13 ps_13_cov 2500 95002 13991043167668869422425901501846762108726182985537364921136562625546570694777819454039240161594605080395581658 [] A B (by omega) (by rw [show 95002 - 1 = 95001 by rfl]; exact fac_13_38.symm) (by omega) h38 hEq
      simp [hc] at hm
    by_cases h39 : A < 100002
    · have hc := congrArg Prod.fst pass_13_c39
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_13 M_13_gt ps_13 13 ps_13_cov 2500 97502 27826441796810263422373339612144237718540077459489956838626855321812379817691395326992807887757362047659707095 [] A B (by omega) (by rw [show 97502 - 1 = 97501 by rfl]; exact fac_13_39.symm) (by omega) h39 hEq
      simp [hc] at hm
    by_cases h40 : A < 102502
    · have hc := congrArg Prod.fst pass_13_c40
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_13 M_13_gt ps_13 13 ps_13_cov 2500 100002 26842104635074047244812068383846614013921931797212332645521130227144410808112790787276125762075719514271057622 [] A B (by omega) (by rw [show 100002 - 1 = 100001 by rfl]; exact fac_13_40.symm) (by omega) h40 hEq
      simp [hc] at hm
    by_cases h41 : A < 105002
    · have hc := congrArg Prod.fst pass_13_c41
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_13 M_13_gt ps_13 13 ps_13_cov 2500 102502 32894892570921352865968789437090836380277802829029046833028211307930461827036075195388792807750558908889452718 [] A B (by omega) (by rw [show 102502 - 1 = 102501 by rfl]; exact fac_13_41.symm) (by omega) h41 hEq
      simp [hc] at hm
    by_cases h42 : A < 107502
    · have hc := congrArg Prod.fst pass_13_c42
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_13 M_13_gt ps_13 13 ps_13_cov 2500 105002 25258582306927919679768734770085901747745866473065861467428936588920260523805292524476796649504549517011488930 [] A B (by omega) (by rw [show 105002 - 1 = 105001 by rfl]; exact fac_13_42.symm) (by omega) h42 hEq
      simp [hc] at hm
    by_cases h43 : A < 110002
    · have hc := congrArg Prod.fst pass_13_c43
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_13 M_13_gt ps_13 13 ps_13_cov 2500 107502 24119748508868102276094153928760719935460018953588344120139290097222484874020345670283700733470220644538554833 [] A B (by omega) (by rw [show 107502 - 1 = 107501 by rfl]; exact fac_13_43.symm) (by omega) h43 hEq
      simp [hc] at hm
    by_cases h44 : A < 112502
    · have hc := congrArg Prod.fst pass_13_c44
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_13 M_13_gt ps_13 13 ps_13_cov 2500 110002 24013619692991855619670028653983942889951858190825384552773133060023329614990284941135624041728834936168466770 [] A B (by omega) (by rw [show 110002 - 1 = 110001 by rfl]; exact fac_13_44.symm) (by omega) h44 hEq
      simp [hc] at hm
    by_cases h45 : A < 115002
    · have hc := congrArg Prod.fst pass_13_c45
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_13 M_13_gt ps_13 13 ps_13_cov 2500 112502 34519027558749637234489449146786811110356815226079401230448311960548724254027566869764091421519069498601694404 [] A B (by omega) (by rw [show 112502 - 1 = 112501 by rfl]; exact fac_13_45.symm) (by omega) h45 hEq
      simp [hc] at hm
    by_cases h46 : A < 117502
    · have hc := congrArg Prod.fst pass_13_c46
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_13 M_13_gt ps_13 13 ps_13_cov 2500 115002 2637421776890098917133706656069703411967550839272275744179508638828893466157414974715969570037051018374245025 [] A B (by omega) (by rw [show 115002 - 1 = 115001 by rfl]; exact fac_13_46.symm) (by omega) h46 hEq
      simp [hc] at hm
    by_cases h47 : A < 120002
    · have hc := congrArg Prod.fst pass_13_c47
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_13 M_13_gt ps_13 13 ps_13_cov 2500 117502 29803494024605284755932153821244170383975272335590252146875892570343183503261759928344587907201973878516016452 [] A B (by omega) (by rw [show 117502 - 1 = 117501 by rfl]; exact fac_13_47.symm) (by omega) h47 hEq
      simp [hc] at hm
    by_cases h48 : A < 122502
    · have hc := congrArg Prod.fst pass_13_c48
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_13 M_13_gt ps_13 13 ps_13_cov 2500 120002 17568110769260537905616920251432580025289855485452387106585079098832897806284953950939430877936794422716885179 [] A B (by omega) (by rw [show 120002 - 1 = 120001 by rfl]; exact fac_13_48.symm) (by omega) h48 hEq
      simp [hc] at hm
    by_cases h49 : A < 125002
    · have hc := congrArg Prod.fst pass_13_c49
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_13 M_13_gt ps_13 13 ps_13_cov 2500 122502 7656566293616730973692912615302457322580519338875621551696103682351656794105567320827616957085672281778249339 [] A B (by omega) (by rw [show 122502 - 1 = 122501 by rfl]; exact fac_13_49.symm) (by omega) h49 hEq
      simp [hc] at hm
    by_cases h50 : A < 127502
    · have hc := congrArg Prod.fst pass_13_c50
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_13 M_13_gt ps_13 13 ps_13_cov 2500 125002 4826489623372676781451487124000338896734558815370823594004426662904231965478738605270281237569619467576593501 [] A B (by omega) (by rw [show 125002 - 1 = 125001 by rfl]; exact fac_13_50.symm) (by omega) h50 hEq
      simp [hc] at hm
    by_cases h51 : A < 130002
    · have hc := congrArg Prod.fst pass_13_c51
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_13 M_13_gt ps_13 13 ps_13_cov 2500 127502 32617973331126170912564352179417867576308263730279456848487713785298128626212767791780752156907341092070708324 [] A B (by omega) (by rw [show 127502 - 1 = 127501 by rfl]; exact fac_13_51.symm) (by omega) h51 hEq
      simp [hc] at hm
    by_cases h52 : A < 132502
    · have hc := congrArg Prod.fst pass_13_c52
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_13 M_13_gt ps_13 13 ps_13_cov 2500 130002 8436412658117722731488287632522783710508499042113735300376526957002922698085346662731722395305735842335299078 [] A B (by omega) (by rw [show 130002 - 1 = 130001 by rfl]; exact fac_13_52.symm) (by omega) h52 hEq
      simp [hc] at hm
    by_cases h53 : A < 135002
    · have hc := congrArg Prod.fst pass_13_c53
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_13 M_13_gt ps_13 13 ps_13_cov 2500 132502 17848227391282719037585755346266614010758931379024926877380178568235392406588377592158919765485651156227929562 [] A B (by omega) (by rw [show 132502 - 1 = 132501 by rfl]; exact fac_13_53.symm) (by omega) h53 hEq
      simp [hc] at hm
    by_cases h54 : A < 137502
    · have hc := congrArg Prod.fst pass_13_c54
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_13 M_13_gt ps_13 13 ps_13_cov 2500 135002 29490147744952350490749196322238979866191255285055657976584632353175656524620715970650881699741096937214323096 [] A B (by omega) (by rw [show 135002 - 1 = 135001 by rfl]; exact fac_13_54.symm) (by omega) h54 hEq
      simp [hc] at hm
    by_cases h55 : A < 140002
    · have hc := congrArg Prod.fst pass_13_c55
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_13 M_13_gt ps_13 13 ps_13_cov 2500 137502 20080894971336202939972280393773674932792106383922650293286708395906255963081079982464021792456822880324375645 [] A B (by omega) (by rw [show 137502 - 1 = 137501 by rfl]; exact fac_13_55.symm) (by omega) h55 hEq
      simp [hc] at hm
    by_cases h56 : A < 142502
    · have hc := congrArg Prod.fst pass_13_c56
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_13 M_13_gt ps_13 13 ps_13_cov 2500 140002 11868715169211591162192495959205303290954696935947955782049113821017324528765623855599091980805939298026585580 [] A B (by omega) (by rw [show 140002 - 1 = 140001 by rfl]; exact fac_13_56.symm) (by omega) h56 hEq
      simp [hc] at hm
    by_cases h57 : A < 145002
    · have hc := congrArg Prod.fst pass_13_c57
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_13 M_13_gt ps_13 13 ps_13_cov 2500 142502 34000587953184288532810902231689864739825425097190547912873706198756761839417429889215280581979573670858948126 [] A B (by omega) (by rw [show 142502 - 1 = 142501 by rfl]; exact fac_13_57.symm) (by omega) h57 hEq
      simp [hc] at hm
    by_cases h58 : A < 147502
    · have hc := congrArg Prod.fst pass_13_c58
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_13 M_13_gt ps_13 13 ps_13_cov 2500 145002 2165594763796370150360810684764167115694319193926733800603105089163913065707468405806492459778555080330191058 [] A B (by omega) (by rw [show 145002 - 1 = 145001 by rfl]; exact fac_13_58.symm) (by omega) h58 hEq
      simp [hc] at hm
    by_cases h59 : A < 150002
    · have hc := congrArg Prod.fst pass_13_c59
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_13 M_13_gt ps_13 13 ps_13_cov 2500 147502 12652089237185652150815612897700202990965825531400445336606414264381657357303388099185431149021602055673735829 [] A B (by omega) (by rw [show 147502 - 1 = 147501 by rfl]; exact fac_13_59.symm) (by omega) h59 hEq
      simp [hc] at hm
    by_cases h60 : A < 152502
    · have hc := congrArg Prod.fst pass_13_c60
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_13 M_13_gt ps_13 13 ps_13_cov 2500 150002 25543502001729326511801026386110694372730041959039822331323346981321333842457733905051444716754122709929201379 [] A B (by omega) (by rw [show 150002 - 1 = 150001 by rfl]; exact fac_13_60.symm) (by omega) h60 hEq
      simp [hc] at hm
    by_cases h61 : A < 155002
    · have hc := congrArg Prod.fst pass_13_c61
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_13 M_13_gt ps_13 13 ps_13_cov 2500 152502 17050222793340159163938545082041365026933764732416618690607957801699945322846748720715209620560459601018144911 [] A B (by omega) (by rw [show 152502 - 1 = 152501 by rfl]; exact fac_13_61.symm) (by omega) h61 hEq
      simp [hc] at hm
    by_cases h62 : A < 157502
    · have hc := congrArg Prod.fst pass_13_c62
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_13 M_13_gt ps_13 13 ps_13_cov 2500 155002 32257446102188956471332900154142795555019291408973839970373867098873598407252934051340406455365681524677849608 [] A B (by omega) (by rw [show 155002 - 1 = 155001 by rfl]; exact fac_13_62.symm) (by omega) h62 hEq
      simp [hc] at hm
    by_cases h63 : A < 160002
    · have hc := congrArg Prod.fst pass_13_c63
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_13 M_13_gt ps_13 13 ps_13_cov 2500 157502 16649586038942764428963383630752810700549447677689773839972824367855707136970210488132535385325763800969563422 [] A B (by omega) (by rw [show 157502 - 1 = 157501 by rfl]; exact fac_13_63.symm) (by omega) h63 hEq
      simp [hc] at hm
    by_cases h64 : A < 162502
    · have hc := congrArg Prod.fst pass_13_c64
      rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
      have hm := filterLeafPassMulti_mem M_13 M_13_gt ps_13 13 ps_13_cov 2500 160002 5945879994314448892976028887012279853658500343490740493249729985160565645584726837675431264581770860698298845 [] A B (by omega) (by rw [show 160002 - 1 = 160001 by rfl]; exact fac_13_64.symm) (by omega) h64 hEq
      simp [hc] at hm
    have hc := congrArg Prod.fst pass_13_c65
    rw [filterLeafPassMultiState_eq] at hc; dsimp only at hc
    have hm := filterLeafPassMulti_mem M_13 M_13_gt ps_13 13 ps_13_cov 2499 162502 7752807388446874294044247356935963530417432444240526973317841046666911810430632177757310976150378521521234033 [] A B (by omega) (by rw [show 162502 - 1 = 162501 by rfl]; exact fac_13_65.symm) (by omega) (by omega) hEq
    simp [hc] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  have hlt : A.factorial < ∏ i ∈ Finset.range 13, (A + 1 + i) := by rcases hmem with rfl | rfl <;> decide
  have hge : ∏ i ∈ Finset.range 13, (A + 1 + i) ≤ A.factorial := by
    rw [hEq]
    exact Finset.prod_le_prod' fun i _ => by omega
  omega

lemma suranyi_mod1_le_165000 {A B k : ℕ} (hk : k ∈ [7, 10, 13])
    (hA2 : 2 ≤ A) (hA_le : A ≤ 165000) (hAB : A ≤ B)
    (hEq : A.factorial = ∏ i ∈ Finset.range k, (B + 1 + i)) : False := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl
  · exact solve_k7 hA2 hA_le hAB hEq
  · exact solve_k10 hA2 hA_le hAB hEq
  · exact solve_k13 hA2 hA_le hAB hEq

end SuranyiSieve
