module

public import Mathlib
import SuranyiProof.Suranyi

/-!
# Proof of `Erdos373.erdos_373.variants.suranyi`

Proves `Erdos373.erdos_373.variants.suranyi` from `Suranyi.suranyi_complete`.
-/

@[expose] public section

open scoped Nat

namespace Erdos373

/--
Surányi was the first to conjecture that the only non-trivial solution to `a!b!=n!`
is `6!7!=10!`.
-/
theorem erdos_373.variants.suranyi :
    {(n, a, b) : ℕ × ℕ × ℕ | n ! = a ! * b ! ∧ 1 < n ∧ 1 < a ∧ 1 < b ∧ b ≤ a ∧ a + 1 ≠ n}
      = {(10, 7, 6)} := by
  ext ⟨n, a, b⟩
  simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hEq, hn, ha, hb, hba, hne⟩
    have ha_lt_n : a < n := by
      by_contra hna
      have hfac_le : n ! ≤ a ! := Nat.factorial_le (by omega)
      have hb2 : 2 ≤ b ! := by
        calc 2 = 2 ! := by decide
          _ ≤ b ! := Nat.factorial_le (by omega)
      have ha_pos : 0 < a ! := Nat.factorial_pos a
      nlinarith
    have hBC : a + 2 ≤ n := by omega
    have hsol := Suranyi.suranyi_complete (by omega) hba hBC (by rw [mul_comm]; exact hEq.symm)
    rcases Prod.mk.inj hsol with ⟨rfl, hrest⟩
    rcases Prod.mk.inj hrest with ⟨rfl, rfl⟩
    rfl
  · intro h
    rcases Prod.mk.inj h with ⟨rfl, hrest⟩
    rcases Prod.mk.inj hrest with ⟨rfl, rfl⟩
    refine ⟨by decide, by omega, by omega, by omega, by omega, by omega⟩

end Erdos373
