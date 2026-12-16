module

public import SuranyiProof.SieveStaged
import SuranyiProof.SieveK2_C5

@[expose] public section

namespace SuranyiSieve

/-- `k = 2` sieve window `30002 ≤ A < 35002`: `(M, primes, (30002 - 1)! % M)` per stage. -/
def k2_stages_6 : List (ℕ × List ℕ × ℕ) :=
  [
    (2030670833, [45007, 45119], 995938600),
    (2029321079, [45013, 45083], 1373994544),
    (2030133233, [45061, 45053], 1431115764),
    (2033919317, [45077, 45121], 60351663),
    (2038882987, [45181, 45127], 982255808),
    (2074617703, [45599, 45497], 1114771691),
    (45137, [45137], 27975)
  ]

theorem k2_sieve_6 : stagedEulerAt 4 30002 5000 k2_stages_6 = [] := by decide +kernel

end SuranyiSieve
