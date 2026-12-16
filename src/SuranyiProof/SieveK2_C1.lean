module

public import SuranyiProof.SieveStaged
import SuranyiProof.SieveK2_C0

@[expose] public section

namespace SuranyiSieve

/-- `k = 2` sieve window `5002 ≤ A < 10002`: `(M, primes, (5002 - 1)! % M)` per stage. -/
def k2_stages_1 : List (ℕ × List ℕ × ℕ) :=
  [
    (2030670833, [45007, 45119], 1599401965),
    (2029321079, [45013, 45083], 722793085),
    (2030133233, [45061, 45053], 1858705516),
    (2033919317, [45077, 45121], 1362500538),
    (2038882987, [45181, 45127], 1905140064),
    (2074617703, [45599, 45497], 1416826183),
    (45137, [45137], 43810)
  ]

theorem k2_sieve_1 : stagedEulerAt 4 5002 5000 k2_stages_1 = [] := by decide +kernel

end SuranyiSieve
