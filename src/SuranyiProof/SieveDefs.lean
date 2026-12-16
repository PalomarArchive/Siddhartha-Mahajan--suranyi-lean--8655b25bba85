/-
  Pure Init-only (no Mathlib) definitions for fast `decide +kernel` sieves.
-/


module

@[expose] public section

namespace SuranyiSieve

def modPowTR : Nat → Nat → Nat → Nat → Nat → Nat
  | 0, _, _, _, acc => acc
  | f + 1, b, e, m, acc =>
    if e == 0 then acc
    else
      let acc' := if e % 2 == 1 then (acc * b) % m else acc
      modPowTR f ((b * b) % m) (e / 2) m acc'

def checkPrimesTR (c fac : Nat) : List Nat → Bool
  | [] => true
  | p :: ps =>
    if modPowTR 20 ((c * (fac % p) + 1) % p) ((p - 1) / 2) p 1 == p - 1 then false
    else checkPrimesTR c fac ps

def eulerPassTR (c M : Nat) (ps : List Nat) : Nat → Nat → Nat → List Nat → List Nat
  | 0, _, _, acc => acc.reverse
  | steps + 1, a, fac, acc =>
    let fac' := (fac * a) % M
    let acc' := if checkPrimesTR c fac' ps then a :: acc else acc
    eulerPassTR c M ps steps (a + 1) fac' acc'

def eulerPassState (c M : Nat) (ps : List Nat) : Nat → Nat → Nat → List Nat → List Nat × Nat
  | 0, _, fac, acc => (acc.reverse, fac)
  | steps + 1, a, fac, acc =>
    let fac' := (fac * a) % M
    let acc' := if checkPrimesTR c fac' ps then a :: acc else acc
    eulerPassState c M ps steps (a + 1) fac' acc'

def prodMod (B k p : Nat) : Nat :=
  match k with
  | 0 => 1 % p
  | k' + 1 => (prodMod B k' p * ((B + 1 + k') % p)) % p

def allCover (m k p : Nat) : Nat → Nat → Bool
  | 0, _ => true
  | n + 1, b =>
    if m.testBit (prodMod b k p) then allCover m k p n (b + 1) else false

def popcount7 (n : Nat) : Nat :=
  (n % 2) + ((n / 2) % 2) + ((n / 4) % 2) + ((n / 8) % 2) +
  ((n / 16) % 2) + ((n / 32) % 2) + ((n / 64) % 2)

def log2_128 (n : Nat) : Nat :=
  if n < 2 then 0
  else if n < 4 then 1
  else if n < 8 then 2
  else if n < 16 then 3
  else if n < 32 then 4
  else if n < 64 then 5
  else 6

def prodConsecTR (B : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | k + 1, acc => prodConsecTR (B + 1) k (acc * (B + 1))

def factTR : Nat → Nat → Nat
  | 0, acc => acc
  | n + 1, acc => factTR n (acc * (n + 1))

def smallALCheckRange (a_lo count maxL : Nat) (checkB : Bool) : Bool :=
  (List.range count).all fun i =>
    let A := i + a_lo
    let s2 := popcount7 A
    let lmin := log2_128 A
    let fact := factTR A 1
    (List.range (A + 1)).all fun k =>
      if k < 16 then true
      else if fact < (A + 1) ^ k then true
      else
        (List.range (maxL + 1)).all fun L =>
          if L < lmin then true
          else if !(A ≤ k + L + s2) then true
          else if !(2 ^ (k * L) < fact) then true
          else
            checkB && (L ≤ 5) && (List.range 64).all fun B =>
              if B < A then true
              else fact != prodConsecTR B k 1

def checkLeafList (fac : Nat) : List (Nat × Nat) → Bool
  | [] => true
  | (p, m) :: ps => if m.testBit (fac % p) then checkLeafList fac ps else false

def filterLeafPassMulti (M : Nat) (ps : List (Nat × Nat)) :
    Nat → Nat → Nat → List Nat → List Nat
  | 0, _, _, acc => acc.reverse
  | steps + 1, a, fac, acc =>
    let fac' := (fac * a) % M
    let acc' := if checkLeafList fac' ps then a :: acc else acc
    filterLeafPassMulti M ps steps (a + 1) fac' acc'

def filterLeafPassMultiState (M : Nat) (ps : List (Nat × Nat)) :
    Nat → Nat → Nat → List Nat → List Nat × Nat
  | 0, _, fac, acc => (acc.reverse, fac)
  | steps + 1, a, fac, acc =>
    let fac' := (fac * a) % M
    let acc' := if checkLeafList fac' ps then a :: acc else acc
    filterLeafPassMultiState M ps steps (a + 1) fac' acc'

def prodMid (k b p : Nat) : Nat :=
  match k with
  | 3 =>
    let x := b + 2
    let s := (x * x) % p
    (x * (s + p - 1)) % p
  | 5 =>
    let x := b + 3
    let s := (x * x) % p
    (((x * (s + p - 1)) % p) * (s + p - 4)) % p
  | 6 =>
    let u := ((b + 1) * (b + 6)) % p
    (((u * (u + 4)) % p) * (u + 6)) % p
  | 7 =>
    let x := b + 4
    let s := (x * x) % p
    (((((x * (s + p - 1)) % p) * (s + p - 4)) % p) * (s + p - 9)) % p
  | 8 =>
    let u := ((b + 1) * (b + 8)) % p
    (((((u * (u + 6)) % p) * (u + 10)) % p) * (u + 12)) % p
  | 9 =>
    let x := b + 5
    let s := (x * x) % p
    (((((((x * (s + p - 1)) % p) * (s + p - 4)) % p) * (s + p - 9)) % p) * (s + p - 16)) % p
  | 10 =>
    let u := ((b + 1) * (b + 10)) % p
    (((((((u * (u + 8)) % p) * (u + 14)) % p) * (u + 18)) % p) * (u + 20)) % p
  | 11 =>
    let x := b + 6
    let s := (x * x) % p
    (((((((((x * (s + p - 1)) % p) * (s + p - 4)) % p) * (s + p - 9)) % p) * (s + p - 16)) % p) * (s + p - 25)) % p
  | 12 =>
    let u := ((b + 1) * (b + 12)) % p
    (((((((((u * (u + 10)) % p) * (u + 18)) % p) * (u + 24)) % p) * (u + 28)) % p) * (u + 30)) % p
  | 13 =>
    let x := b + 7
    let s := (x * x) % p
    (((((((((((x * (s + p - 1)) % p) * (s + p - 4)) % p) * (s + p - 9)) % p) * (s + p - 16)) % p) * (s + p - 25)) % p) * (s + p - 36)) % p
  | 14 =>
    let u := ((b + 1) * (b + 14)) % p
    (((((((((((u * (u + 12)) % p) * (u + 22)) % p) * (u + 30)) % p) * (u + 36)) % p) * (u + 40)) % p) * (u + 42)) % p
  | 15 =>
    let x := b + 8
    let s := (x * x) % p
    (((((((((((((x * (s + p - 1)) % p) * (s + p - 4)) % p) * (s + p - 9)) % p) * (s + p - 16)) % p) * (s + p - 25)) % p) * (s + p - 36)) % p) * (s + p - 49)) % p
  | _ => prodMod b k p

def allCoverEven (m k p : Nat) : Nat → Nat → Bool
  | 0, _ => true
  | n + 1, b =>
    if m.testBit (prodMid k b p) then allCoverEven m k p n (b + 1) else false

def allCoverOdd (m k p : Nat) : Nat → Nat → Bool
  | 0, _ => true
  | n + 1, b =>
    let r := prodMid k b p
    if m.testBit r && m.testBit ((p - r) % p) then allCoverOdd m k p n (b + 1) else false

theorem smallALCheck_lo_ok : smallALCheckRange 2 30 7 true = true := by decide +kernel
theorem smallALCheck_mid_ok : smallALCheckRange 32 48 13 false = true := by decide +kernel
theorem smallALCheck_hi_ok : smallALCheckRange 80 48 13 false = true := by decide +kernel

end SuranyiSieve
