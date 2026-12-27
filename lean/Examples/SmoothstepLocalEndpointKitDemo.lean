import GoldbachCircleToolkit.SmoothstepLocalEndpointKit

namespace GoldbachCircleToolkit.Examples

open Set SmoothstepLocalEndpoint

/-- The Hermite cutoff reaches `1` at `101/100`, its derivative integrates to `1`
on `[99/100, 101/100]`, and the smoothstep derivative is bounded by `3/2` on `[0,1]`. -/
theorem smoothstepLocalEndpointDemo :
    chi (101 / 100 : ℝ) = 1 ∧
      (∫ t in (99 / 100 : ℝ)..(101 / 100), chiDeriv t) = 1 ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, |hderiv t| ≤ 3 / 2) := by
  refine ⟨chi_at_101, left_integral, ?_⟩
  intro t ht
  exact hderiv_abs_le ht.1 ht.2

end GoldbachCircleToolkit.Examples
