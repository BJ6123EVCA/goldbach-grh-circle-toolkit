/-
Copyright (c) 2026 BJ6123EVCA. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

# Discrete Abel summation and telescoping bounds

Pure-Mathlib toolkit for summation by parts on `ℕ → ℝ` sequences, extracted from a study of
quadrant Goldbach problems:

* `abelIdentity` — discrete integration by parts:
  `∑_{i<n} f i * g i = f(n-1) * ∑_{i<n} g i - ∑_{i<n-1} (f(i+1) - f i) * ∑_{k<i+1} g k`
  (a short wrapper around Mathlib's `Finset.sum_range_by_parts` in the multiplicative form);
* `sumAbsDiffRange` — for monotone `f` the total variation telescopes to `f n - f 0`;
* `sumSubSuccRange` — `∑_{i<n} (f i - f(i+1)) = f 0 - f n`;
* `abelSecondTermBound` — if `f` is antitone and the partial sums of `g` are bounded by `C`,
  the weighted-difference sum is bounded by `C * (f 0 - f n)`;
* `abelFirstTermTendstoZero` — if the partial averages of `g` vanish and `f n * n → 0`, then
  `f n * ∑_{i<n} g i → 0`.
-/
import Mathlib

open scoped Topology

namespace GoldbachCircleToolkit

/-- **Abel's summation identity** (discrete integration by parts). -/
theorem abelIdentity (f g : ℕ → ℝ) (n : ℕ) :
    (∑ i ∈ Finset.range n, f i * g i)
      = f (n - 1) * (∑ i ∈ Finset.range n, g i)
        - ∑ i ∈ Finset.range (n - 1), (f (i + 1) - f i) * (∑ k ∈ Finset.range (i + 1), g k) := by
  simpa [smul_eq_mul] using Finset.sum_range_by_parts f g n

/-- **Telescoping bound**: for monotone `f`, the total variation up to `n` is `f n − f 0`. -/
theorem sumAbsDiffRange {f : ℕ → ℝ} (hf : Monotone f) (n : ℕ) :
    (∑ i ∈ Finset.range n, |f (i + 1) - f i|) = f n - f 0 := by
  rw [← Finset.sum_range_sub (fun i => f i)]
  apply Finset.sum_congr rfl
  intro i _
  exact abs_of_nonneg (sub_nonneg.mpr (hf (Nat.le_succ i)))

/-- The decreasing difference telescopes: `∑_{i<n} (f i − f(i+1)) = f 0 − f n`. -/
theorem sumSubSuccRange (f : ℕ → ℝ) (n : ℕ) :
    (∑ i ∈ Finset.range n, (f i - f (i + 1))) = f 0 - f n := by
  have h : (∑ i ∈ Finset.range n, (f i - f (i + 1)))
      = -∑ i ∈ Finset.range n, (f (i + 1) - f i) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [h, Finset.sum_range_sub (fun i => f i)]
  ring

/-- **Second Abel term is bounded**: if `f` is antitone and the partial sums of `g` are bounded by
`C`, then the weighted-difference sum is bounded by `C · (f 0 − f n)`. -/
theorem abelSecondTermBound {f g : ℕ → ℝ} (hf : Antitone f) (n : ℕ) {C : ℝ}
    (hC : ∀ m, |∑ k ∈ Finset.range m, g k| ≤ C) (hC0 : 0 ≤ C) :
    |∑ i ∈ Finset.range n, (f (i + 1) - f i) * (∑ k ∈ Finset.range (i + 1), g k)|
      ≤ C * (f 0 - f n) := by
  have hstep : ∀ i, |f (i + 1) - f i| = f i - f (i + 1) := by
    intro i
    rw [abs_of_nonpos]
    · ring
    · have h : f (i + 1) ≤ f i := hf (Nat.le_succ i)
      linarith
  have hnonneg : ∀ i, 0 ≤ f i - f (i + 1) := fun i => by linarith [hf (Nat.le_succ i)]
  calc |∑ i ∈ Finset.range n, (f (i + 1) - f i) * (∑ k ∈ Finset.range (i + 1), g k)|
      ≤ ∑ i ∈ Finset.range n, |(f (i + 1) - f i) * (∑ k ∈ Finset.range (i + 1), g k)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ Finset.range n, (f i - f (i + 1)) * C := by
        apply Finset.sum_le_sum
        intro i _
        rw [abs_mul, hstep i]
        exact mul_le_mul_of_nonneg_left (hC (i + 1)) (hnonneg i)
    _ = (∑ i ∈ Finset.range n, (f i - f (i + 1))) * C := by rw [Finset.sum_mul]
    _ = (f 0 - f n) * C := by rw [sumSubSuccRange]
    _ = C * (f 0 - f n) := by ring

/-- **First Abel term tends to zero**: if the partial averages of `g` vanish and `f n · n → 0`,
then `f n · ∑_{i<n} g i → 0`. -/
theorem abelFirstTermTendstoZero {g f : ℕ → ℝ}
    (hg : Filter.Tendsto (fun n : ℕ => (∑ i ∈ Finset.range n, g i) / n) Filter.atTop (𝓝 0))
    (hf : Filter.Tendsto (fun n : ℕ => f n * n) Filter.atTop (𝓝 0)) :
    Filter.Tendsto (fun n : ℕ => f n * (∑ i ∈ Finset.range n, g i)) Filter.atTop (𝓝 0) := by
  have hfun : ∀ n : ℕ, f n * (∑ i ∈ Finset.range n, g i)
      = (f n * n) * ((∑ i ∈ Finset.range n, g i) / n) := by
    intro n
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn
      simp
    · have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast Nat.pos_iff_ne_zero.mp hn
      field_simp
  have h := hf.mul hg
  rw [mul_zero] at h
  refine h.congr (fun n => ?_)
  exact (hfun n).symm

end GoldbachCircleToolkit
