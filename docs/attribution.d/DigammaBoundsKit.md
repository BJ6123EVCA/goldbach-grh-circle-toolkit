# Attribution Shard: `DigammaBoundsKit`

- **Component paths**: `lean/GoldbachCircleToolkit/DigammaBoundsKit.lean` and
  `lean/Examples/DigammaBoundsKitDemo.lean`.
- **Nature and licence**: an independently written pure-Mathlib Lean 4.36.0 module giving
  unconditional digamma bounds via the Euler product for the Gamma function, released under
  Apache-2.0.
- **Content**: the module assembles the elementary Weierstrass-product route to bounds on
  `Complex.digamma = ψ = Γ'/Γ`:
  * `GoldbachMain.weierstrassFactor` (the elementary factor `E₁(z) = (1 - z) exp z`) with
    its zero set and the bound `‖E₁ z - 1‖ ≤ 3 ‖z‖²` for `‖z‖ ≤ 1/2`;
  * the finite Weierstrass identity for `Complex.GammaSeq`
    (`GoldbachPsi.inv_GammaSeq_eq`), the convergence of the product
    (`GoldbachPsi.tendsto_prod_psi`), and the Euler product
    `1 / Γ(s) = s exp (γ s) ∏'_j E₁(s / (-(j+1)))` (`GoldbachPsi.inv_Gamma_eq_tprod`);
  * the partial-fraction series for the digamma function (`GoldbachPsi.digamma_eq_tsum`);
  * the unconditional bound `‖ψ(s)‖ ≤ γ + 4 + (π² / 6) ‖s‖` for `1 / 4 ≤ Re s`
    (`GoldbachPsi.norm_digamma_le`), a general-threshold version with slack
    (`GoldbachPsi.norm_digamma_le_gen`), and the corresponding bound on `ψ'`
    (`GoldbachPsi.norm_deriv_digamma_le`).
  The module contains no Goldbach statement, no platform task proof and no third-party
  mathematical source.
- **Sources and duplicate check**: the only inputs are Mathlib lemmas
  (`Complex.GammaSeq`, `Complex.GammaSeq_tendsto_Gamma`, `Complex.digamma`,
  `Real.eulerMascheroniConstant`, the Mathlib Weierstrass-product and residue API) plus
  the elementary Weierstrass factor developed in this file. A keyword search of `lean/`
  for `norm_digamma_le`, `digamma_eq_tsum`, `inv_Gamma_eq_tprod`, `weierstrassFactor` and
  the namespaces `GoldbachPsi` / `GoldbachMain` found no existing module covering these
  statements. The closest existing module is `DigammaRealBoundsKit`, which proves real-axis
  convexity bounds and a Mittag-Leffler series, not the complex offline bound at
  `Re s ≥ 1/4` proved here.
- **Generation and review statement**: generation model: deepseek-flash. Harness: DeepSeek
  Harness. Review scope: the constituent modules were compiled locally under Lean 4.36.0
  with Mathlib `fc4f59e`, each `#print axioms` output listing only `propext`,
  `Classical.choice`, `Quot.sound`; this kit is their verbatim concatenation (imports
  collapsed to a single `import Mathlib`) and was not recompiled as a single file before
  this PR was opened. The submitter is responsible for the content.
