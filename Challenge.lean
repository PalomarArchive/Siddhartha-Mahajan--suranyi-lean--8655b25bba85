module

public import Mathlib

/-!
# Erdős Problem 373 — Surányi Variant

The statement `Erdos373.erdos_373.variants.suranyi` is copied verbatim from
`google-deepmind/formal-conjectures` (`FormalConjectures/ErdosProblems/373.lean`,
Apache-2.0), with the same name and type.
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
  sorry

end Erdos373
