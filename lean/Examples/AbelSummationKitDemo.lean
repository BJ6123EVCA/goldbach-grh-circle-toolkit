/- Copyright (c) 2026 BJ6123EVCA. Released under Apache-2.0. -/
import GoldbachCircleToolkit.AbelSummationKit

namespace GoldbachCircleToolkitExamples.AbelSummation

open Finset GoldbachCircleToolkit

/-- Demo of `abelIdentity` on constant sequences: both sides reduce to `n`. -/
theorem abelSummationDemo (n : ℕ) :
    (∑ i ∈ Finset.range n, (1 : ℝ) * (1 : ℝ)) = (n : ℝ) := by
  have h := abelIdentity (fun _ : ℕ => (1 : ℝ)) (fun _ : ℕ => (1 : ℝ)) n
  simpa using h

/-- Demo of `sumAbsDiffRange` on the identity sequence: the total variation is `n`. -/
theorem sumAbsDiffRangeDemo (n : ℕ) :
    (∑ i ∈ Finset.range n, |((i + 1 : ℕ) : ℝ) - (i : ℝ)|) = (n : ℝ) := by
  have h := sumAbsDiffRange (f := fun i : ℕ => (i : ℝ))
    (fun a b hab => Nat.cast_le.mpr hab) n
  simpa using h

end GoldbachCircleToolkitExamples.AbelSummation
