import GoldbachCircleToolkit.IntegralTsumProductKit

namespace GoldbachCircleToolkit.Examples

open MeasureTheory Set IntegralTsumProduct

/-- The interchange theorem applies to the identically zero product family;
the polarization and exponential-conjugation identities are also exercised. -/
theorem integralTsumProductDemo :
    (∫ _ in Set.Icc (-1 : ℝ) 1, ∑' _ : ℕ × ℕ, (0 : ℂ)) =
      ∑' _ : ℕ × ℕ, ∫ _ in Set.Icc (-1 : ℝ) 1, (0 : ℂ) ∧
      ‖(1 : ℂ) + Complex.I‖ ^ 2 - ‖(1 : ℂ) - Complex.I‖ ^ 2 = 0 ∧
      star (Complex.exp (((Real.pi * (0 : ℝ) : ℝ) : ℂ) * Complex.I)) = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · exact integral_tsum_prod_of_bound (F := fun _ _ => (0 : ℂ))
      (a := fun _ => 0) (b := fun _ => 0) summable_zero summable_zero
      (fun _ => le_rfl) (fun _ => le_rfl)
      (fun _ => aestronglyMeasurable_const)
      (fun _ _ _ => by simp)
  · rw [norm_add_sq_sub_norm_sub_sq]
    norm_num [Complex.star_def]
  · rw [star_exp_pi_theta]
    norm_num

end GoldbachCircleToolkit.Examples
