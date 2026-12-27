# SmoothstepLocalEndpointKit

Contributor `@BJ6123EVCA`. Released under Apache-2.0.

This module is an independently written pure-Mathlib toolkit for explicit
smoothstep cutoffs and local endpoint estimates. It imports only `Mathlib`.

Main contents:

- `hderiv`, `clamp01`, `chiDeriv`, `chi`: an explicit Hermite/smoothstep cutoff
  supported on `[0.99, 1.26]`, with `|chiDeriv u| ≤ 75`, endpoint values
  `chi(99/100) = chi(126/100) = 0`, `chi(101/100) = 1`, flat plateau on
  `[101/100, 124/100]`, and `∫_{99/100}^{101/100} chiDeriv = 1`,
  `∫_{124/100}^{126/100} chiDeriv = -1`;
- `hstep`, `hstep_hasDerivAt`: the Hermite smoothstep `3t² - 2t³`;
- `phi`, `q` and `first_segment`/`second_segment`: auxiliary weight comparison
  inequalities for the explicit concentrated weight;
- `wI_deriv_bound`: a conditional derivative bound for `w * chi` under the
  stated weight/derivative hypotheses;
- `boundary_ideal_const`: integration by parts for a weight `w` with derivative
  `v` and explicit exponential majorants;
- `integrated_error_general`: a general integrated-error bound with arbitrary
  moment constants `M1`, `M2`.

No Goldbach- or task-specific constants are included in the kit: the concrete
cutoff and the general boundary/integrated-error lemmas are reusable on their
own. The weight comparison lemmas are kept as conditional inequalities rather
than project-specific numerical conclusions.

Related existing resources (not copied):

- `SmoothCompactMellinKit`: explicit `C^3` compactly supported flat bump
  functions and Mellin decay;
- `AdaptiveCutoffAndOverlapKit` / `DIDyadicCutoffKit`: other cutoff families and
  adaptive cutoff stability tools;
- `AnalyticEstimatesKit`: general analytic estimate infrastructure.

AI assistance used DeepSeek Harness (DeepSeek model). The kit and demo were
compiled against Lean `v4.36.0` with Mathlib
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842` with zero warnings. No human
line-by-line review has been recorded.
