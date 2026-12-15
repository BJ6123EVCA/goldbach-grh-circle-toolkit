# Attribution: `AbelSummationKit`

- **Module**: [`lean/GoldbachCircleToolkit/AbelSummationKit.lean`](../../lean/GoldbachCircleToolkit/AbelSummationKit.lean)
- **Demo**: [`lean/Examples/AbelSummationKitDemo.lean`](../../lean/Examples/AbelSummationKitDemo.lean)
- **Author / Contributor**: `@BJ6123EVCA`
- **License**: Apache-2.0
- **Upstream Provenance**: Original work, written from scratch in pure Mathlib while studying
  quadrant Goldbach problems (an independent study of `ℤ[(1+√−7)/2]` binary statements). No code
  copied from other repositories; the proofs are elementary wrappers around Mathlib's
  `Finset.sum_range_by_parts` and `Finset.sum_range_sub`.
- **Axioms**: `[propext, Classical.choice, Quot.sound]` only.
- **Generated with**: model `deepseek-flash`, harness `DeepSeek Harness` (2026-12-15); the author
  read and checked each declaration (file compiles with no `sorry`, and `#print axioms` was run on
  the module).
