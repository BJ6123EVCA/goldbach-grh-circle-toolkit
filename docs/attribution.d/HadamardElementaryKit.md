# Attribution Shard: `HadamardElementaryKit`

- **Component paths**: `lean/GoldbachCircleToolkit/HadamardElementaryKit.lean` and
  `lean/Examples/HadamardElementaryKitDemo.lean`.
- **Nature and licence**: an independently written pure-Mathlib Lean 4.36.0 module giving the
  elementary Hadamard-product machinery, released under Apache-2.0.
- **Content**: the module is in the namespace `GoldbachHadamard` and contains:
  * `summable_dyadic_log` : the dyadic majorant `∑ (j+2)/2^j` (used to deduce
    `∑ 1/‖ρ‖² < ∞` from a zero count `O(R log R)`);
  * `weierstrassFactor` (the elementary factor `E₁`) with its zero set and bounds;
  * `multipliable_weierstrassFactor_one` : `Multipliable (fun i => E₁ (z / ρ i))` from
    `∑ 1/‖ρ i‖² < ∞` (and `2‖z‖ ≤ ‖ρ i‖`, `ρ i ≠ 0`);
  * `tprod_ne_zero_of_summable` : the canonical product is nonzero;
  * `logDeriv_weierstrassFactor_one_div` : `logDeriv (E₁ (· / ρ)) z = 1/(z - ρ) + 1/ρ`;
  * `logDeriv_eq_of_hadamard_product` : for a Hadamard product
    `Λ y = exp (a y + b) ∏'_i E₁(y / ρ i)` whose product is `exp (S y)` with
    `deriv S z = ∑'_i (1/(z - ρ i) + 1/ρ i)`, one has
    `logDeriv Λ z = a + ∑'_i (1/(z - ρ i) + 1/ρ i)`.
  The module contains no Goldbach statement, no platform task proof and no third-party
  mathematical source.
- **Sources and duplicate check**: the only inputs are Mathlib's `weierstrassFactor`-free
  complex analysis API (`Complex.logDeriv`, `tprod`, `Multipliable`, `Summable`) plus the
  elementary Weierstrass factor developed in this file. A keyword search of `lean/` for
  `multipliable_weierstrassFactor_one`, `tprod_ne_zero_of_summable`,
  `logDeriv_eq_of_hadamard_product`, `weierstrassFactor` and the namespace
  `GoldbachHadamard` found no existing module covering these statements.
- **Generation and review statement**: generation model: deepseek-flash. Harness: DeepSeek
  Harness. Review scope: the constituent modules were compiled locally under Lean 4.36.0
  with Mathlib `fc4f59e`, each `#print axioms` output listing only `propext`,
  `Classical.choice`, `Quot.sound`; this kit is their verbatim concatenation (imports
  collapsed to a single `import Mathlib`) and was not recompiled as a single file before
  this PR was opened. The submitter is responsible for the content.
