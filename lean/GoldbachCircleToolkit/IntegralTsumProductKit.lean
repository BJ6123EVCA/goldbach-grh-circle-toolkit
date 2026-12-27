import Mathlib

/-!
# Interchange of an integral with a double `tsum` under a product bound

This pure-Mathlib kit provides a Fubini/Tonelli-style interchange theorem for
an integral over `[-1, 1]` and a double series indexed by `ℕ × ℕ`:

* `integral_tsum_prod_of_bound` (complex-valued integrand);
* `integral_tsum_prod_of_bound_real` (real-valued integrand).

Both theorems assume a product majorant
`‖F (n, m) θ‖ ≤ a n * b m` with summable nonnegative sequences `a` and `b`, and
`AEStronglyMeasurable` integrands; they conclude
`∫ θ, ∑' p, F p θ = ∑' p, ∫ θ, F p θ`.

The kit also contains two elementary complex identities used alongside such
interchange arguments:

* `norm_add_sq_sub_norm_sub_sq`: `‖x + y‖² - ‖x - y‖² = 4 * (x * conj y).re`;
* `star_exp_pi_theta`: conjugation of `exp (π θ i)`.

The file imports only Mathlib and defines no project-specific objects.

Authored for the Goldbach Toolkit contribution; released under Apache-2.0.
-/

open MeasureTheory Set Filter
open scoped Topology BigOperators

namespace GoldbachCircleToolkit.IntegralTsumProduct

/-- Interchange an integral over `[-1, 1]` with a double `tsum` indexed by
`ℕ × ℕ`, for complex-valued integrands dominated by a product `a n * b m`. -/
theorem integral_tsum_prod_of_bound
    {F : ℕ × ℕ → ℝ → ℂ} {a b : ℕ → ℝ}
    (ha : Summable a) (hb : Summable b)
    (ha0 : ∀ n, 0 ≤ a n) (hb0 : ∀ m, 0 ≤ b m)
    (hmeas : ∀ p : ℕ × ℕ,
      AEStronglyMeasurable (F p) (volume.restrict (Set.Icc (-1 : ℝ) 1)))
    (hbound : ∀ (p : ℕ × ℕ) (θ : ℝ), θ ∈ Set.Icc (-1 : ℝ) 1 →
      ‖F p θ‖ ≤ a p.1 * b p.2) :
    (∫ θ in Set.Icc (-1 : ℝ) 1, ∑' p : ℕ × ℕ, F p θ) =
      ∑' p : ℕ × ℕ, ∫ θ in Set.Icc (-1 : ℝ) 1, F p θ := by
  classical
  let μ : Measure ℝ := volume.restrict (Set.Icc (-1 : ℝ) 1)
  have hFint : ∀ p : ℕ × ℕ, Integrable (F p) μ := by
    intro p
    refine Integrable.of_bound (hmeas p) (a p.1 * b p.2) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with θ hθ
    exact hbound p θ hθ
  have hp : Summable (fun p : ℕ × ℕ => a p.1 * b p.2) :=
    ha.mul_of_nonneg hb ha0 hb0
  have hbnd : Summable (fun p : ℕ × ℕ => 2 * (a p.1 * b p.2)) :=
    hp.mul_left 2
  have hμuniv : μ.real Set.univ = 2 := by
    simp [μ, Measure.real, Real.volume_Icc]
    norm_num
  have hFsum : Summable (fun p : ℕ × ℕ => ∫ θ, ‖F p θ‖ ∂μ) := by
    refine Summable.of_nonneg_of_le
      (fun p => integral_nonneg fun _ => norm_nonneg _) ?_ hbnd
    intro p
    have hconst : Integrable (fun _ : ℝ => a p.1 * b p.2) μ := integrable_const _
    have hmono : (∫ θ, ‖F p θ‖ ∂μ) ≤ ∫ θ, (a p.1 * b p.2) ∂μ := by
      refine integral_mono_ae ?_ hconst ?_
      · exact (hFint p).norm
      · filter_upwards [ae_restrict_mem measurableSet_Icc] with θ hθ
        exact hbound p θ hθ
    have hval : (∫ θ, (a p.1 * b p.2) ∂μ) = a p.1 * b p.2 * μ.real Set.univ := by
      rw [integral_const]
      simp [smul_eq_mul]
      ring
    calc
      (∫ θ, ‖F p θ‖ ∂μ) ≤ ∫ θ, (a p.1 * b p.2) ∂μ := hmono
      _ = a p.1 * b p.2 * μ.real Set.univ := hval
      _ = 2 * (a p.1 * b p.2) := by rw [hμuniv]; ring
  have hswap := (integral_tsum_of_summable_integral_norm hFint hFsum).symm
  simpa [μ] using hswap

/-- Interchange an integral over `[-1, 1]` with a double `tsum` indexed by
`ℕ × ℕ`, for real-valued integrands dominated by a product `a n * b m`. -/
theorem integral_tsum_prod_of_bound_real
    {F : ℕ × ℕ → ℝ → ℝ} {a b : ℕ → ℝ}
    (ha : Summable a) (hb : Summable b)
    (ha0 : ∀ n, 0 ≤ a n) (hb0 : ∀ m, 0 ≤ b m)
    (hmeas : ∀ p : ℕ × ℕ,
      AEStronglyMeasurable (F p) (volume.restrict (Set.Icc (-1 : ℝ) 1)))
    (hbound : ∀ (p : ℕ × ℕ) (θ : ℝ), θ ∈ Set.Icc (-1 : ℝ) 1 →
      ‖F p θ‖ ≤ a p.1 * b p.2) :
    (∫ θ in Set.Icc (-1 : ℝ) 1, ∑' p : ℕ × ℕ, F p θ) =
      ∑' p : ℕ × ℕ, ∫ θ in Set.Icc (-1 : ℝ) 1, F p θ := by
  classical
  let μ : Measure ℝ := volume.restrict (Set.Icc (-1 : ℝ) 1)
  have hFint : ∀ p : ℕ × ℕ, Integrable (F p) μ := by
    intro p
    refine Integrable.of_bound (hmeas p) (a p.1 * b p.2) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with θ hθ
    exact hbound p θ hθ
  have hp : Summable (fun p : ℕ × ℕ => a p.1 * b p.2) :=
    ha.mul_of_nonneg hb ha0 hb0
  have hbnd : Summable (fun p : ℕ × ℕ => 2 * (a p.1 * b p.2)) :=
    hp.mul_left 2
  have hμuniv : μ.real Set.univ = 2 := by
    simp [μ, Measure.real, Real.volume_Icc]
    norm_num
  have hFsum : Summable (fun p : ℕ × ℕ => ∫ θ, ‖F p θ‖ ∂μ) := by
    refine Summable.of_nonneg_of_le
      (fun p => integral_nonneg fun _ => norm_nonneg _) ?_ hbnd
    intro p
    have hconst : Integrable (fun _ : ℝ => a p.1 * b p.2) μ := integrable_const _
    have hmono : (∫ θ, ‖F p θ‖ ∂μ) ≤ ∫ θ, (a p.1 * b p.2) ∂μ := by
      refine integral_mono_ae ?_ hconst ?_
      · exact (hFint p).norm
      · filter_upwards [ae_restrict_mem measurableSet_Icc] with θ hθ
        exact hbound p θ hθ
    have hval : (∫ θ, (a p.1 * b p.2) ∂μ) = a p.1 * b p.2 * μ.real Set.univ := by
      rw [integral_const]
      simp [smul_eq_mul]
      ring
    calc
      (∫ θ, ‖F p θ‖ ∂μ) ≤ ∫ θ, (a p.1 * b p.2) ∂μ := hmono
      _ = a p.1 * b p.2 * μ.real Set.univ := hval
      _ = 2 * (a p.1 * b p.2) := by rw [hμuniv]; ring
  have hswap := (integral_tsum_of_summable_integral_norm hFint hFsum).symm
  simpa [μ] using hswap

/-- Polarization identity for the squared norm on `ℂ`. -/
lemma norm_add_sq_sub_norm_sub_sq (x y : ℂ) :
    ‖x + y‖ ^ 2 - ‖x - y‖ ^ 2 = 4 * (x * star y).re := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.star_def,
    Complex.conj_re, Complex.conj_im]
  ring

/-- Conjugation of the unit-modulus exponential `exp (π θ i)`. -/
lemma star_exp_pi_theta (θ : ℝ) :
    star (Complex.exp (((Real.pi * θ : ℝ) : ℂ) * Complex.I)) =
      Complex.exp (-((Real.pi * θ : ℝ) : ℂ) * Complex.I) := by
  rw [Complex.star_def]
  rw [(Complex.exp_conj (((Real.pi * θ : ℝ) : ℂ) * Complex.I)).symm]
  congr 1
  simp [Complex.conj_ofReal, Complex.conj_I]

end GoldbachCircleToolkit.IntegralTsumProduct
