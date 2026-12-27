# PrimitiveCharacterOrthogonalityKit

Contributor `@BJ6123EVCA`. Released under Apache-2.0.

This module is an independently written pure-Mathlib toolkit for primitive
Dirichlet character orthogonality, conductor decomposition and divisor-kernel
identities. It imports only `Mathlib`.

Main contents:

- `charOrth q n m = ∑_{χ primitive mod q} χ(-1) χ(n) conj(χ(m))`, with
  non-unit/non-coprime vanishing lemmas;
- `sum_all_char_conj`: orthogonality over all Dirichlet characters;
- `all_char_decomp`: decomposition of the full character sum into primitive
  character sums over divisors of `q`, via `Finset.sum_bij` and
  `DirichletCharacter.changeLevel`;
- `primSum_eq_mobius`: Möbius inversion of the primitive character sum;
- `Kq`, `KqR`, `sum_Kq_all`, `sum_Kq_ge3`: the divisor kernel
  `K_q(t) = ∑_{d | q, d | t} μ(q/d) φ(d)` and its divisor sums;
- `charOrth_eq_Kq`: for `n` and `m` coprime to `q`,
  `charOrth q n m = K_q(n + m)`.

Related existing resources (not copied; APIs only referenced conceptually):

- `DirichletMomentParityReductionKit` (all-character and odd/even orthogonality);
- `FiniteConductorTransferKit` (conductor transfer of weighted character sums);
- `CoprimeRamanujanExponentialKit` (Ramanujan sums and coprimality filters);
- `PrimitiveRootsSumKit` (Möbius inversion of primitive roots sums).

AI assistance used DeepSeek Harness (DeepSeek model). The kit and demo were
compiled against Lean `v4.36.0` with Mathlib
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. No human line-by-line review has
been recorded.
