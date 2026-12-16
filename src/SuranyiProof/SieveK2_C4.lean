module

public import SuranyiProof.SieveStaged
import SuranyiProof.SieveK2_C3

@[expose] public section

namespace SuranyiSieve

/-- `k = 2` sieve window `20002 ≤ A < 25002`: `(M, primes, (20002 - 1)! % M)` per stage. -/
def k2_stages_4 : List (ℕ × List ℕ × ℕ) :=
  [
    (2030670833, [45007, 45119], 1547473472),
    (2029321079, [45013, 45083], 1775750237),
    (2030133233, [45061, 45053], 1192396892),
    (2033919317, [45077, 45121], 286253047),
    (2038882987, [45181, 45127], 608830579),
    (2074617703, [45599, 45497], 868639830),
    (45137, [45137], 39036)
  ]

theorem k2_sieve_4 : stagedEulerAt 4 20002 5000 k2_stages_4 = [] := by decide +kernel

end SuranyiSieve
