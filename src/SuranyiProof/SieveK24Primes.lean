module

public import SuranyiProof.SieveCore
public import SuranyiProof.SieveK24Defs

@[expose] public section

namespace SuranyiSieve

lemma k24_M_gt : 1 < M_k24 := by decide +kernel

lemma k24_dvd : ∀ p ∈ ps_k24, p ∣ M_k24 := by decide +kernel

lemma k24_prime : ∀ p ∈ ps_k24, Nat.Prime p ∧ p ≠ 2 ∧ p < 2 ^ 20 := by
  intro p hp
  simp only [ps_k24, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

end SuranyiSieve
