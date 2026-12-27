# IntegralTsumProductKit

Contributor `@BJ6123EVCA`. Released under Apache-2.0.

This module is an independently written pure-Mathlib toolkit for exchanging an
integral with a double `tsum` under a product majorant. It imports only
`Mathlib`.

Main contents:

- `integral_tsum_prod_of_bound`: for complex-valued
  `F : ℕ × ℕ → ℝ → ℂ` and summable nonnegative sequences `a`, `b`, if
  `‖F (n,m) θ‖ ≤ a n * b m` on `[-1,1]` and each `F p` is
  `AEStronglyMeasurable`, then
  `∫ θ in [-1,1], ∑' p, F p θ = ∑' p, ∫ θ in [-1,1], F p θ`;
- `integral_tsum_prod_of_bound_real`: the real-valued version;
- `norm_add_sq_sub_norm_sub_sq`: the complex polarization identity
  `‖x + y‖² - ‖x - y‖² = 4 * (x * conj y).re`;
- `star_exp_pi_theta`: `conj (exp (π θ i)) = exp (-π θ i)`.

The module stores no project-specific functions or constants. It is a
lightweight packaging of the standard dominated-interchange argument (via
Mathlib's `integral_tsum_of_summable_integral_norm`) with the product bound
`a n * b m` that is convenient for double Dirichlet-polynomial / kernel
arguments.

Related existing resources (not copied):

- `CutoffKernelMellinKit` and `RegularizedLSeriesMellinKit`: use Mathlib's
  `integral_tsum_of_summable_integral_norm` in specific Mellin settings;
- `PlancherelMellinPrimeKit`: general Plancherel/Mellin and prime-sum tools.

AI assistance used DeepSeek Harness (DeepSeek model). The kit and demo were
compiled against Lean `v4.36.0` with Mathlib
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842` with zero warnings. No human
line-by-line review has been recorded.
