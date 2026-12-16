module

public import SuranyiProof.SieveStaged
import SuranyiProof.SieveK2_C1

@[expose] public section

namespace SuranyiSieve

/-- `k = 2` sieve window `10002 ≤ A < 15002`: `(M, primes, (10002 - 1)! % M)` per stage. -/
def k2_stages_2 : List (ℕ × List ℕ × ℕ) :=
  [
    (2030670833, [45007, 45119], 1110629825),
    (2029321079, [45013, 45083], 1790280712),
    (2030133233, [45061, 45053], 1416575733),
    (2033919317, [45077, 45121], 598700287),
    (2038882987, [45181, 45127], 127317370),
    (2074617703, [45599, 45497], 1380374035),
    (45137, [45137], 44765)
  ]

theorem k2_sieve_2 : stagedEulerAt 4 10002 5000 k2_stages_2 = [] := by decide +kernel

end SuranyiSieve
