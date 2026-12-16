module

public import SuranyiProof.SieveStaged
import SuranyiProof.SieveK2_C4

@[expose] public section

namespace SuranyiSieve

/-- `k = 2` sieve window `25002 ≤ A < 30002`: `(M, primes, (25002 - 1)! % M)` per stage. -/
def k2_stages_5 : List (ℕ × List ℕ × ℕ) :=
  [
    (2030670833, [45007, 45119], 880348007),
    (2029321079, [45013, 45083], 1430913962),
    (2030133233, [45061, 45053], 1131168148),
    (2033919317, [45077, 45121], 215339110),
    (2038882987, [45181, 45127], 182994994),
    (2074617703, [45599, 45497], 1683494309),
    (45137, [45137], 9492)
  ]

theorem k2_sieve_5 : stagedEulerAt 4 25002 5000 k2_stages_5 = [] := by decide +kernel

end SuranyiSieve
