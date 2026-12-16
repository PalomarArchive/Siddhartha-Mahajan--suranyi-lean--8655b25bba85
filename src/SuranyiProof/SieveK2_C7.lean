module

public import SuranyiProof.SieveStaged
import SuranyiProof.SieveK2_C6

@[expose] public section

namespace SuranyiSieve

/-- `k = 2` sieve window `35002 ≤ A < 40002`: `(M, primes, (35002 - 1)! % M)` per stage. -/
def k2_stages_7 : List (ℕ × List ℕ × ℕ) :=
  [
    (2030670833, [45007, 45119], 328632354),
    (2029321079, [45013, 45083], 1409995405),
    (2030133233, [45061, 45053], 1437534526),
    (2033919317, [45077, 45121], 1686001265),
    (2038882987, [45181, 45127], 931295520),
    (2074617703, [45599, 45497], 170368468),
    (45137, [45137], 17373)
  ]

theorem k2_sieve_7 : stagedEulerAt 4 35002 5000 k2_stages_7 = [] := by decide +kernel

end SuranyiSieve
