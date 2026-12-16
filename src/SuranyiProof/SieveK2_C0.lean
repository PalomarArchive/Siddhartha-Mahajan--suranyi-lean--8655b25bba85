module

public import SuranyiProof.SieveStaged
import OAI.NumberTheory.Beal.SpectralBound.Inequality
import OAI.NumberTheory.Beal.Cyclic.DegreeSix
import OAI.NumberTheory.Beal.Cyclic.DegreeSixBound
import OAI.NumberTheory.Beal.Cyclic.Local
import OAI.NumberTheory.Beal.Cyclic.Score
import OAI.NumberTheory.Beal.Cyclic.Bridge
import OAI.NumberTheory.Beal.Cyclic.LocalEstimate
import OAI.NumberTheory.Beal.Cyclic.PrimeSum
import OAI.NumberTheory.Beal.Jets.Peel
import OAI.NumberTheory.Beal.Numerics

@[expose] public section

namespace SuranyiSieve

/-- `k = 2` sieve window `2 ≤ A < 5002`: `(M, primes, (2 - 1)! % M)` per stage. -/
def k2_stages_0 : List (ℕ × List ℕ × ℕ) :=
  [
    (2030670833, [45007, 45119], 1),
    (2029321079, [45013, 45083], 1),
    (2030133233, [45061, 45053], 1),
    (2033919317, [45077, 45121], 1),
    (2038882987, [45181, 45127], 1),
    (2074617703, [45599, 45497], 1),
    (45137, [45137], 1)
  ]

theorem k2_sieve_0 : stagedEulerAt 4 2 5000 k2_stages_0 = [2, 3] := by decide +kernel

end SuranyiSieve
