/- Copyright (c) 2026 BJ6123EVCA. Released under Apache-2.0. -/
import GoldbachCircleToolkit.AbelSummationKit

namespace GoldbachCircleToolkitExamples.AbelSummation

open Finset GoldbachCircleToolkit

/-- Demo of `abelIdentity`: the summation-by-parts identity for `f i = 1/(i+1)`, `g i = 1`. -/
theorem abelSummationDemo (n : ℕ) :
    (∑ i ∈ Finset.range n, (1 / ((i : ℝ) + 1)) * (1 : ℝ))
      = (1 / (((n - 1 : ℕ) : ℝ) + 1)) * (∑ _ ∈ Finset.range n, (1 : ℝ))
        - ∑ i ∈ Finset.range (n - 1),
            (1 / (((i + 1 : ℕ) : ℝ) + 1) - 1 / ((i : ℝ) + 1))
              * (∑ _ ∈ Finset.range (i + 1), (1 : ℝ)) :=
  abelIdentity (fun i : ℕ => 1 / ((i : ℝ) + 1)) (fun _ : ℕ => (1 : ℝ)) n

/-- Demo of `abelSecondTermBound`: the weighted-difference sum is bounded by `C · (f 0 − f n)`. -/
theorem abelSecondTermBoundDemo {f : ℕ → ℝ} (hf : Antitone f) (n : ℕ) {C : ℝ}
    (hC : ∀ m, |∑ _ ∈ Finset.range m, (1 : ℝ)| ≤ C) :
    |∑ i ∈ Finset.range n, (f (i + 1) - f i) * (∑ _ ∈ Finset.range (i + 1), (1 : ℝ))|
      ≤ C * (f 0 - f n) :=
  abelSecondTermBound hf n hC

end GoldbachCircleToolkitExamples.AbelSummation
