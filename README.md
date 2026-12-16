# Surányi's Conjecture (Erdős Problem 373, `suranyi` variant) in Lean 4

Complete, zero-`sorry`, zero-`native_decide`, pure-kernel Lean 4 formalization of **Surányi's Conjecture** (`Erdos373.erdos_373.variants.suranyi`):

$$\{(n, a, b) \in \mathbb{N}^3 \mid n! = a!\, b! \land 1 < n \land 1 < a \land 1 < b \land b \le a \land a + 1 \ne n\} = \{(10, 7, 6)\}$$

Verified with `lake comparator` and `#print axioms Erdos373.erdos_373.variants.suranyi`:
```
'Erdos373.erdos_373.variants.suranyi' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Scope and Provenance

- **What this settles:** The two-factorial case $A!\, B! = C!$ with $2 \le A \le B$ and $B + 2 \le C$ (`Erdos373.erdos_373.variants.suranyi`), matching `google-deepmind/formal-conjectures` (`FormalConjectures/ErdosProblems/373.lean`) verbatim in [Challenge.lean](Challenge.lean). It does **not** address the general multi-factorial Erdős Problem #373 (`Erdos373.erdos_373`) or Hickerson's conjecture for three or more factorials.
- **External mathematical machinery:** In the asymptotic regime (`A > cutoff`), [Suranyi.lean](src/SuranyiProof/Suranyi.lean) uses the local, cyclic, and spectral degree-six theorems from `OAI.NumberTheory.Beal.*` (`github.com/openai/math`, commit `d8a83e95f2784780115951f4e26343f0de305676`, Apache-2.0). While those Lean modules verify cleanly under the standard axioms `[propext, Classical.choice, Quot.sound]`, the underlying mathematical papers in `openai/math` are currently awaiting independent human peer review.

## Informal Proof Outline

Set $A = b$, $B = a$, $C = n$, and $k = C - B \ge 2$, so the equation becomes:
$$A! = (B + 1)(B + 2)\cdots(B + k), \qquad 2 \le A \le B.$$

1. **Legendre $2$-adic compression (`k ≤ 15` for large `A`, `Suranyi.lean`):**
   Comparing $v_2(A!) = A - s_2(A)$ with $v_2((B+k)!) - v_2(B!) = k + s_2(B) - s_2(B+k) \le k + \log_2(B+k)$ and using $2^A A! \le (A+1)^A$ together with $A! \ge (B+1)^k$ constrains $k$ tightly: for $A \ge 700$, this forces $k \le 15$, and for $A < 700$, explicit kernel checks eliminate all cases with $k \ge 16$.
2. **Asymptotic elimination via Chebyshev bounds and `(2, 3)`-blocks (`ChebyshevBound.lean`, `SuranyiAsymptotic.lean`, `Suranyi.lean`):**
   For each $2 \le k \le 15$, consecutive factors in $(B+1)\cdots(B+k)$ are paired into disjoint $2$- and $3$-blocks $(Q, L)$ with $Q + 1 = L$ (`SuranyiAsymptotic.blocks B k`). Combining the `OAI.NumberTheory.Beal` degree-six local/spectral estimate (`degreeSix_piecewise` via `Spectral.inequality`) with an elementary Chebyshev upper bound on $\theta(x) \le \psi(x)$ and a prime-factor deficit sum over $A!$ rules out all solutions above finite $k \bmod 3$ cutoffs:
   - $k \in \{2, 4\}$: $A > 580{,}000$,
   - $k \equiv 0 \pmod 3$: $A > 55{,}000$,
   - $k \equiv 2 \pmod 3$: $A > 112{,}000$,
   - $k \equiv 1 \pmod 3$: $A > 165{,}000$.
3. **Pure-kernel finite modular sieves (`SieveDefs.lean`, `SieveCore.lean`, `generate_sieves.py`):**
   - For $k \in \{2, 4\}$ and $2 \le A \le 580{,}000$, quadratic discriminant identities $4 A! + 1 = (2B + 3)^2$ ($k=2$) and $A! + 1 = (B^2 + 5B + 5)^2$ ($k=4$) are eliminated via CRT-packed Legendre-symbol passes modulo 19 primes $> 580{,}000$ (`SieveK2`, `SieveK4`).
   - For $3 \le k \le 15$ below each cutoff, greedy set-cover primes, midpoint polynomial identities (`prodMid`), symmetric half-range `allCoverEven` / `allCoverOdd`, and $4096$-bit bitset trees (`Leaf4096`) prove by `decide +kernel` that the sole remaining solution is $(A, B, C) = (6, 7, 10)$.

## Repository Structure

- `Challenge.lean` — Verbatim statement of `Erdos373.erdos_373.variants.suranyi`.
- `Solution.lean` — Proof of `Erdos373.erdos_373.variants.suranyi` from `Suranyi.suranyi_complete`.
- `comparator.json` — `lake comparator` configuration checking `Erdos373.erdos_373.variants.suranyi`.
- `formalization.yaml` — Metadata manifest (`v0.4` schema).
- `src/SuranyiProof/` — Proof modules (`module`-header enabled, each `≤ 4,045` lines).
- `OAI/` — `806`-module transitive import closure of `OAI.NumberTheory.Beal.*` from `github.com/openai/math` (commit `d8a83e95f2784780115951f4e26343f0de305676`, Apache-2.0), with `OAI/SHA256SUMS` and `OAI/PATCHES.md`.
- `generate_sieves.py` — Generator for all finite modular sieve certificates.

## Building & Verification

```sh
lake exe cache get
lake build
```

To run `lake comparator` locally (on macOS without `bubblewrap`, pass `--inadvisably-no-sandbox`; on Linux CI with `bubblewrap`, omit it):
```sh
lake comparator --inadvisably-no-sandbox
```
