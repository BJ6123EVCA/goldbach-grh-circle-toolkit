import GoldbachCircleToolkit.HadamardElementaryKit

namespace GoldbachCircleToolkitExamples

open Complex

/-- The logarithmic derivative of `E₁(· / 1)` at `z = 2` is `1 / (2 - 1) + 1 / 1`. -/
theorem hadamardElementaryDemo :
    logDeriv (fun w : ℂ => GoldbachHadamard.weierstrassFactor 1 (w / 1)) 2
      = 1 / (2 - 1) + 1 / 1 :=
  GoldbachHadamard.logDeriv_weierstrassFactor_one_div (by norm_num) (by norm_num)

end GoldbachCircleToolkitExamples
