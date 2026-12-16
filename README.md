# Surányi's Conjecture (Erdős Problem 373, `suranyi` variant) in Lean 4

A Lean 4 proof of **Surányi's conjecture**, stated as `Erdos373.erdos_373.variants.suranyi` in
[`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/373.lean):

$$\{(n, a, b) \in \mathbb{N}^3 \mid n! = a!\, b! \land 1 < n \land 1 < a \land 1 < b \land b \le a \land a + 1 \ne n\} = \{(10, 7, 6)\}.$$

In words: apart from the trivial family $n! = (n-1)!\,n$ with $n = b!$ (excluded by $a + 1 \ne n$),
the only solution of $a!\,b! = n!$ with $1 < b \le a$ is $6!\,7! = 10!$.

The proof has no `sorry` and no `native_decide`. It depends only on the standard axioms:

```
'Erdos373.erdos_373.variants.suranyi' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## The statement

- [`Challenge.lean`](Challenge.lean) reproduces `Erdos373.erdos_373.variants.suranyi` verbatim
  from `formal-conjectures` (`FormalConjectures/ErdosProblems/373.lean`), importing only Mathlib.
- [`Solution.lean`](Solution.lean) proves it, and [`comparator.json`](comparator.json) configures
  [Comparator](https://github.com/leanprover/comparator) to check that `Solution` proves exactly
  the `Challenge` statement using only `propext`, `Quot.sound` and `Classical.choice`.
- Read as triples $(n, a, b)$, the conditions $1 < b \le a$ and $a + 1 \ne n$ are the usual
  normalisation of Surányi's problem: $b \le a$ removes the symmetric duplicate, $1 < b$ removes
  $b! = 1$, and $a + 1 \ne n$ removes the trivial infinite family above.

## Scope and limitations

- This settles only the two-factorial case $a!\,b! = n!$. It does **not** settle Erdős
  Problem 373 itself (`Erdos373.erdos_373`, arbitrarily many factorials), nor Hickerson's
  conjecture on products of three or more factorials.
- The proof imports results from the Lean formalization in
  [`openai/math`](https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean)
  (`OAI.NumberTheory.Beal.*`, commit `d8a83e95f2784780115951f4e26343f0de305676`, Apache-2.0). The
  806 modules of its transitive import closure are vendored under [`OAI/`](OAI), with checksums in
  `OAI/SHA256SUMS`. They are adapted to Lean `v4.35.0-rc2` / Mathlib `065356127b1d` by the lemma
  renames listed in [`OAI/PATCHES.md`](OAI/PATCHES.md), with no statement changes. Everything is
  checked by Lean's kernel together with this project.

## Literature and novelty

Surányi conjectured that $6!\,7! = 10!$ is the only non-trivial solution of $a!\,b! = n!$ (see
[erdosproblems.com/373](https://www.erdosproblems.com/373) and the `formal-conjectures` entry).
Earlier work known to us gives conditional results (via linear forms in logarithms or the abc
conjecture, by Luca, Saradha and Shorey) and computational verification for large ranges
(Habsieger). We are not aware of a previous unconditional proof. This statement of novelty rests
on our own literature search and the Erdős problems database, not on an exhaustive survey.

## Authorship, AI involvement and review

- Author and maintainer: Siddhartha Mahajan.
- The Lean development, including the generator `generate_sieves.py`, was produced with
  substantial AI assistance:
  - Gemini 4 Hydrogen in Google Antigravity (agent mode) for most of the formalization;
  - Gemini 4 Neon (high reasoning, in the Gemini app) as a consulted reviewer, whose
    suggestions were applied;
  - Claude Code (Claude Opus 5.5 and Claude Sonnet 5.5) for later proof repairs, splitting the
    `k = 2` certificate into windows, and documentation.

  The author directed the work and checked the results. `formalization.yaml` records the same.
- Checking before submission: a full `lake build` of this commit, and `#print axioms` as above.
  No independent human review of the proof has taken place.

## Repository layout

- `Challenge.lean`, `Solution.lean`, `comparator.json`, `formalization.yaml`, `LICENSE`.
- `src/SuranyiProof/`: proof modules. Every file uses a `module` header and has at most 2,100 lines.
- `generate_sieves.py` regenerates the generated modules `SieveK2*.lean`, `SieveK4.lean`,
  `SieveTrees_*.lean` and `SieveMod*.lean`.
- `OAI/`: the vendored `openai/math` modules described above.

## Building

```sh
lake exe cache get
lake build
```

Comparator (on macOS without `bubblewrap`, add `--inadvisably-no-sandbox`):

```sh
lake comparator
```

Some modules use a lot of memory when built in parallel. Building one module at a time keeps
the peak around 5 GB.

## Licence

Apache-2.0 (see [`LICENSE`](LICENSE)). The vendored `OAI/` files are Apache-2.0 from `openai/math`.
