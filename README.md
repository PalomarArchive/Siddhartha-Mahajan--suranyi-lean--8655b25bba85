# Surányi's Conjecture (Erdős Problem 373, `suranyi` variant) in Lean 4

Complete, zero-`sorry`, zero-`native_decide`, pure-kernel Lean 4 formalization of **Surányi's Conjecture** (`Erdos373.erdos_373.variants.suranyi`):

$$\forall n, a, b \in \mathbb{N},\quad n! = a!\, b! \land 1 < n \land 1 < a \land 1 < b \land b \le a \land a + 1 \ne n \iff (n, a, b) = (10, 7, 6)$$

Verified with `lake comparator` and `#print axioms Erdos373.erdos_373.variants.suranyi`:
```
'Erdos373.erdos_373.variants.suranyi' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Repository Structure

- `Challenge.lean` — Verbatim statement of `Erdos373.erdos_373.variants.suranyi` from `google-deepmind/formal-conjectures` (`FormalConjectures/ErdosProblems/373.lean`).
- `Solution.lean` — Proof of `Erdos373.erdos_373.variants.suranyi` from `Suranyi.suranyi_complete`.
- `comparator.json` — `lake comparator` configuration checking `Erdos373.erdos_373.variants.suranyi`.
- `formalization.yaml` — Metadata manifest (`v0.4` schema).
- `src/SuranyiProof/` — Proof modules (`module`-header enabled, each `≤ 4,045` lines):
  - `Suranyi.lean` — Top-level `Suranyi.suranyi_complete`, 2-adic Legendre compression, and `degreeSix_piecewise`.
  - `ChebyshevBound.lean` — Elementary Chebyshev bounds on $\theta(x)$, $\psi(x)$, and $\log(A!)$.
  - `SuranyiAsymptotic.lean` — Disjoint `(2, 3)`-block prime-sum decomposition and asymptotic elimination above the finite cutoffs (`580,000` for $k \in \{2,4\}$; `55,000`, `112,000`, `165,000` for $k \equiv 0, 2, 1 \pmod 3$; and all $k \ge 16$ for $A > 100{,}000$).
  - `SieveDefs.lean`, `SieveCore.lean` — Init-only bitset (`Leaf4096`), midpoint polynomial (`prodMid`), symmetric half-range `allCoverEven` / `allCoverOdd`, CRT modular passes, and soundness proofs.
  - `SieveK24Defs.lean`, `SieveK24Primes.lean`, `SieveK2_C00..C28.lean`, `SieveK4_C00..C28.lean`, `SieveK2.lean`, `SieveK4.lean` — CRT-packed modular sieves for $k \in \{2, 4\}$, $2 \le A \le 580{,}000$.
  - `SieveLeaf_*.lean`, `SievePass_*.lean`, `SieveMod0.lean`, `SieveMod2.lean`, `SieveMod1.lean` — Greedy-cover `Leaf4096` modular sieves for $3 \le k \le 15$.
- `OAI/` — `806`-module transitive import closure of `OAI.NumberTheory.Beal.*` from `github.com/openai/math` (commit `d8a83e95f2784780115951f4e26343f0de305676`, Apache-2.0), with `OAI/SHA256SUMS` and `OAI/PATCHES.md` documenting the 4 Mathlib-rename adaptations for Lean `v4.35.0-rc2` / Mathlib `06535612`.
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
