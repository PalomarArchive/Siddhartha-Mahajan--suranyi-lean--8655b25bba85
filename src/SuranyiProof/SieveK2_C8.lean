module

public import SuranyiProof.SieveStaged
import SuranyiProof.SieveK2_C7

@[expose] public section

namespace SuranyiSieve

/-- `k = 2` sieve window `40002 ≤ A < 45001`: `(M, primes, (40002 - 1)! % M)` per stage. -/
def k2_stages_8 : List (ℕ × List ℕ × ℕ) :=
  [
    (2030670833, [45007, 45119], 1358515847),
    (2029321079, [45013, 45083], 930060255),
    (2030133233, [45061, 45053], 28095238),
    (2033919317, [45077, 45121], 109541043),
    (2038882987, [45181, 45127], 685491178),
    (2074617703, [45599, 45497], 127476326),
    (45137, [45137], 303)
  ]

theorem k2_sieve_8 : stagedEulerAt 4 40002 4999 k2_stages_8 = [] := by decide +kernel

end SuranyiSieve
