# Changes to the `openai/math` files

The files under `OAI/` are the `806`-module transitive import closure of the `OAI.NumberTheory.Beal.*`
declarations imported by `SuranyiProof.Suranyi` from `github.com/openai/math` at commit
`d8a83e95f2784780115951f4e26343f0de305676` (`lean/`, Apache-2.0; see `LICENSE` and `OAI/SHA256SUMS`).

`openai/math` builds on Lean `v4.34.1` with Mathlib `d13f23b7`, while Palomar accepts Lean
`v4.35.0-rc2` or later. This package builds on `v4.35.0-rc2` with Mathlib `065356127b1d`.
The changes below adapt to Mathlib lemma renames between `d13f23b7` and `065356127b1d` with no
statement changes:

| File | Change |
|---|---|
| `NumberTheory/Transcendence/Arith/Place/Defs.lean` | `AddMonoid.fg_of_addGroup_fg` replaced by `AddGroup.fg_iff_addMonoid_fg.mp inferInstance` (lines 86, 90) |
| `NumberTheory/Transcendence/Arith/Place/Value.lean` | `simp [WithZero.exp]` changed to `simp` (line 62) |
| `NumberTheory/Transcendence/Schanuel/TensorHeight/FiniteGeneration.lean` | Destructure `hP` via `Submonoid.isMulFG_iff.mp hP` (line 31) |
| `NumberTheory/Transcendence/Schanuel/TensorHeight/Weights.lean` | Construct/destructure `Submonoid.FG` via `Submonoid.isMulFG_iff` (lines 110, 138) |
