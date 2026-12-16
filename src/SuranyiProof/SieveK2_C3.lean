module

public import SuranyiProof.SieveStaged
import SuranyiProof.SieveK2_C2

@[expose] public section

namespace SuranyiSieve

/-- `k = 2` sieve window `15002 ≤ A < 20002`: `(M, primes, (15002 - 1)! % M)` per stage. -/
def k2_stages_3 : List (ℕ × List ℕ × ℕ) :=
  [
    (2030670833, [45007, 45119], 611390526),
    (2029321079, [45013, 45083], 74817779),
    (2030133233, [45061, 45053], 119026242),
    (2033919317, [45077, 45121], 807057620),
    (2038882987, [45181, 45127], 1678467335),
    (2074617703, [45599, 45497], 1020230800),
    (45137, [45137], 32236)
  ]

theorem k2_sieve_3 : stagedEulerAt 4 15002 5000 k2_stages_3 = [] := by decide +kernel

end SuranyiSieve
