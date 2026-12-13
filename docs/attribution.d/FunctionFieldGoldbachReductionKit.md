# Attribution for `FunctionFieldGoldbachReductionKit`

- **Contributor and license.** `BJ6123EVCA`, Apache-2.0 (see [LICENSE](../../LICENSE)).
- **Module and example.** [FunctionFieldGoldbachReductionKit.lean](../../lean/GoldbachCircleToolkit/FunctionFieldGoldbachReductionKit.lean)
  and [FunctionFieldGoldbachReductionKitDemo.lean](../../lean/Examples/FunctionFieldGoldbachReductionKitDemo.lean).
- **Nature and sources (adapted or not).** This module is an **independent formalization (not an adapted rewrite)**;
  no upstream module or paper text is copied. It packages the elementary half of the function-field Goldbach
  reduction: `f - a` stays monic of degree `n` when `f` is monic of degree `n` and `a` has degree `n - 1`, so
  candidate pairs are indexed by degree-`(n-1)` monic polynomials; a pigeonhole step then turns a strict
  counting inequality on the set of "bad" candidates into the decomposition `f = a + b` with `a`, `b`
  irreducible. The reduction shape is motivated by the function-field twin-prime / Goldbach circle of ideas
  (Lichtman, *A short proof of the twin prime and Goldbach conjectures over F_q[T]*) and by a public
  research-desk discussion of the function-field Goldbach task
  ([goldbach-proofs discussion #10646](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/10646)).
  The module uses only `Mathlib` and claims **no** analytic input: the remaining counting/equidistribution
  estimate is deliberately left as an explicit hypothesis of the main theorem.
- **Model and harness.** DeepSeek model `deepseek-flash` driven by the DeepSeek Harness (DSH) coding agent
  (`deepseek_chat` provider per the local CLI configuration). Local verification: `lake env lean` on Lean 4.36.0
  with the pinned Mathlib exited 0, and `#print axioms` for all three kit theorems and both demo theorems
  reported exactly `[propext, Classical.choice, Quot.sound]`.
