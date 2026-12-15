/-
Weierstrass elementary factors, canonical products and the Hadamard log-derivative.

This kit collects the elementary part of the Hadamard product machinery, all in the
namespace `GoldbachHadamard`:

* `summable_dyadic_log` : `∑ (j+2)/2^j` converges, the dyadic majorant for `∑ 1/‖ρ‖²`.
* `weierstrassFactor` estimates, `Multipliable (fun i => E₁(z/ρ i))` from
  `∑ 1/‖ρ i‖² < ∞` (`multipliable_weierstrassFactor_one`).
* `tprod_ne_zero_of_summable` : the canonical product does not vanish.
* `logDeriv_weierstrassFactor_one_div` : `logDeriv (E₁(·/ρ)) z = 1/(z-ρ) + 1/ρ`.
* `logDeriv_eq_of_hadamard_product` : if `Λ = exp (a·y + b) * ∏' i, E₁(·/ρ i)` and the
  product is `exp (S y)` with `deriv S z = ∑' i, (1/(z-ρ i) + 1/ρ i)`, then
  `logDeriv Λ z = a + ∑' i, (1/(z-ρ i) + 1/ρ i)`.

Only Mathlib is imported.  Zero `sorry`, axioms `[propext, Classical.choice, Quot.sound]`.

Attribution and provenance: `docs/attribution.d/HadamardElementaryKit.md`.
-/

import Mathlib

set_option maxHeartbeats 4000000

open Real

set_option maxHeartbeats 2000000

namespace GoldbachHadamard

/-!
# Hadamard step 5a: `∑ 1/‖ρ‖² < ∞` from the zero count

If the number of zeros with `‖ρ‖ < R` is `O(R log R)`, then `∑ 1/‖ρ‖²` converges.
The proof groups the zeros into dyadic annuli `[2^j, 2^{j+1})`: the `j`-th annulus
contributes at most `C 2^j (j+2) / 4^j = C (j+2) / 2^j`, and `∑ (j+2)/2^j` converges.
-/

/-- **The dyadic majorant converges.** -/
theorem summable_dyadic_log {C : ℝ} (hC : 0 ≤ C) :
    Summable (fun j : ℕ => C * ((j : ℝ) + 2) / (2 : ℝ) ^ j) := by
  -- `∑ (j+2)/2^j` converges by the ratio test
  have h1 : Summable (fun j : ℕ => ((j : ℝ) + 2) * ((1 / 2 : ℝ)) ^ j) := by
    apply Summable.of_norm_bounded (g := fun j : ℕ => ((j : ℝ) + 2) * ((1 / 2 : ℝ)) ^ j)
    · -- summability
      have hlin : Summable (fun j : ℕ => (j : ℝ) * ((1 / 2 : ℝ)) ^ j) := by
        have := summable_pow_mul_geometric_of_norm_lt_one (r := (1 / 2 : ℝ)) (k := 1) (by norm_num)
        simpa using this
      have hconst : Summable (fun j : ℕ => (2 : ℝ) * ((1 / 2 : ℝ)) ^ j) :=
        (summable_geometric_of_norm_lt_one (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)).mul_left 2
      have := hlin.add hconst
      refine this.congr (fun j => ?_)
      push_cast
      ring
    · intro j
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have h2 : (fun j : ℕ => C * ((j : ℝ) + 2) / (2 : ℝ) ^ j)
      = fun j : ℕ => C * (((j : ℝ) + 2) * ((1 / 2 : ℝ)) ^ j) := by
    funext j
    rw [div_pow]
    norm_num
    ring
  rw [h2]
  exact h1.mul_left C

end GoldbachHadamard

#print axioms GoldbachHadamard.summable_dyadic_log

open Complex

namespace GoldbachHadamard

/-!
# Hadamard / Weierstrass elementary factors

Mathlib has no Hadamard factorisation.  This file starts the construction with the
Weierstrass elementary factors

`E_p(z) = (1 - z) * exp (z + z²/2 + … + z^p/p)`,

which are the building blocks of the canonical product over the zeros of an entire
function.  We record the structural facts needed for the convergence theory, and the
key estimate `‖E_p(z) - 1‖ ≤ 2 ‖z‖^{p+1}` on the disc `‖z‖ ≤ 1/2`.
-/

/-- The Weierstrass elementary factor of genus `p`. -/
noncomputable def weierstrassFactor (p : ℕ) (z : ℂ) : ℂ :=
  (1 - z) * Complex.exp (∑ k ∈ Finset.Icc 1 p, z ^ k / (k : ℂ))

/-- `E_0(z) = 1 - z`. -/
@[simp]
theorem weierstrassFactor_zero (z : ℂ) : weierstrassFactor 0 z = 1 - z := by
  simp [weierstrassFactor]

/-- `E_1(z) = (1 - z) exp z`. -/
theorem weierstrassFactor_one (z : ℂ) : weierstrassFactor 1 z = (1 - z) * Complex.exp z := by
  simp [weierstrassFactor]

/-- The recursion `E_p = E_{p-1} * exp (z^p / p)`. -/
theorem weierstrassFactor_rec (p : ℕ) (z : ℂ) :
    weierstrassFactor (p + 1) z
      = weierstrassFactor p z * Complex.exp (z ^ (p + 1) / ((p + 1 : ℕ) : ℂ)) := by
  unfold weierstrassFactor
  rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ p + 1), Complex.exp_add]
  ring

/-- The elementary factor is entire. -/
theorem differentiable_weierstrassFactor (p : ℕ) :
    Differentiable ℂ (weierstrassFactor p) := by
  unfold weierstrassFactor
  fun_prop

/-- `E_p` vanishes exactly at `1`. -/
theorem weierstrassFactor_eq_zero_iff (p : ℕ) (z : ℂ) :
    weierstrassFactor p z = 0 ↔ z = 1 := by
  unfold weierstrassFactor
  rw [mul_eq_zero]
  constructor
  · rintro (h | h)
    · exact (sub_eq_zero.mp h).symm
    · exact absurd h (Complex.exp_ne_zero _)
  · intro h
    exact Or.inl (by rw [h]; ring)

/-- `E_p(1) = 0`. -/
theorem weierstrassFactor_one_eq_zero (p : ℕ) : weierstrassFactor p 1 = 0 :=
  (weierstrassFactor_eq_zero_iff p 1).mpr rfl

/-- Away from `1`, the elementary factor does not vanish. -/
theorem weierstrassFactor_ne_zero (p : ℕ) {z : ℂ} (hz : z ≠ 1) :
    weierstrassFactor p z ≠ 0 :=
  fun h => hz ((weierstrassFactor_eq_zero_iff p z).mp h)

/-- **Genus-1 convergence estimate**: on the disc `‖z‖ ≤ 1/2` the elementary factor is
exponentially close to `1`, with second-order vanishing.

This is the input for the convergence of `∏ₙ E₁(·/aₙ)` under `∑ ‖1/aₙ‖² < ∞`, which is
the canonical product attached to an entire function of order `1` (the case relevant to
Dirichlet `L`-functions). -/
theorem weierstrassFactor_one_bound {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) :
    ‖weierstrassFactor 1 z - 1‖ ≤ 3 * ‖z‖ ^ 2 := by
  have hz1 : ‖(-z : ℂ)‖ ≤ 1 := by rw [norm_neg]; linarith
  have h := Complex.norm_exp_sub_one_sub_id_le (x := -z) hz1
  have hr : ‖Complex.exp (-z) - 1 + z‖ ≤ ‖z‖ ^ 2 := by
    have e : Complex.exp (-z) - 1 - (-z) = Complex.exp (-z) - 1 + z := by ring
    rw [e, norm_neg] at h
    exact h
  have hprod : Complex.exp z * Complex.exp (-z) = 1 := by
    rw [← Complex.exp_add]; simp
  have h2 : ((1 - z) - Complex.exp (-z)) * Complex.exp z
      = (1 - z) * Complex.exp z - 1 := by
    rw [sub_mul, mul_comm (Complex.exp (-z)) (Complex.exp z), hprod]
  have key : weierstrassFactor 1 z - 1
      = -((Complex.exp (-z) - 1 + z)) * Complex.exp z := by
    rw [weierstrassFactor_one, ← h2,
      show (1 - z) - Complex.exp (-z) = -((Complex.exp (-z) - 1 + z)) by ring]
  rw [key, norm_mul, norm_neg]
  have hre : z.re ≤ 1 := by
    have := Complex.re_le_norm z
    linarith
  have hexp : ‖Complex.exp z‖ ≤ 3 := by
    rw [Complex.norm_exp]
    calc Real.exp z.re ≤ Real.exp 1 := Real.exp_le_exp.mpr hre
      _ ≤ 3 := le_of_lt Real.exp_one_lt_three
  have hsq : (0 : ℝ) ≤ ‖z‖ ^ 2 := by positivity
  nlinarith [hr, hexp, norm_nonneg (Complex.exp (-z) - 1 + z), hsq]

end GoldbachHadamard

open Complex MeasureTheory Real

set_option maxHeartbeats 2000000

namespace GoldbachHadamard

/-!
# Hadamard step 5b: the summability of the Hadamard terms

`1/(z - ρ) + 1/ρ = z / (ρ (z - ρ))`, and when `‖ρ‖ ≥ 2‖z‖` we have
`‖z - ρ‖ ≥ ‖ρ‖ - ‖z‖ ≥ ‖ρ‖/2`, hence

`‖1/(z - ρ) + 1/ρ‖ ≤ 2‖z‖ / ‖ρ‖²`.

So the summability of `∑ 1/‖ρ‖²` implies that of the Hadamard series.
-/

/-- **Algebraic form of the Hadamard term.** -/
theorem hadamard_term_eq {z ρ : ℂ} (hz : z ≠ ρ) (hρ : ρ ≠ 0) :
    1 / (z - ρ) + 1 / ρ = z / (ρ * (z - ρ)) := by
  field_simp
  ring

/-- **The Hadamard term is `O(1/‖ρ‖²)`.** -/
theorem norm_hadamard_term_le {z ρ : ℂ} (hz : z ≠ ρ) (hρ : ρ ≠ 0)
    (hbig : 2 * ‖z‖ ≤ ‖ρ‖) :
    ‖1 / (z - ρ) + 1 / ρ‖ ≤ 2 * ‖z‖ / ‖ρ‖ ^ 2 := by
  rw [hadamard_term_eq hz hρ, norm_div, norm_mul]
  have hzρ : ‖z - ρ‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hz)
  have hρn : ‖ρ‖ ≠ 0 := norm_ne_zero_iff.mpr hρ
  have hlow : ‖ρ‖ / 2 ≤ ‖z - ρ‖ := by
    have h := norm_sub_norm_le ρ z
    rw [norm_sub_rev] at h
    linarith
  have hpos1 : (0:ℝ) < ‖ρ‖ * ‖z - ρ‖ := by positivity
  have hpos2 : (0:ℝ) < ‖ρ‖ ^ 2 := by positivity
  field_simp
  nlinarith [hlow, norm_nonneg z, norm_nonneg ρ, hρn, mul_pos (norm_pos_iff.mpr hρ) (norm_pos_iff.mpr hρ)]

/-- **Hadamard step 5b: the Hadamard series is summable.**

If `‖ρ n‖ ≥ 2‖z‖` eventually and `∑ 1/‖ρ n‖²` converges, then
`∑ (1/(z - ρ n) + 1/ρ n)` converges absolutely. -/
theorem summable_hadamard_term {ρ : ℕ → ℂ} {z : ℂ}
    (hz : ∀ n, z ≠ ρ n) (hρ : ∀ n, ρ n ≠ 0)
    (hbig : ∀ n, 2 * ‖z‖ ≤ ‖ρ n‖)
    (hsum : Summable (fun n => 1 / ‖ρ n‖ ^ 2)) :
    Summable (fun n => 1 / (z - ρ n) + 1 / (ρ n)) := by
  refine Summable.of_norm_bounded (g := fun n => 2 * ‖z‖ * (1 / ‖ρ n‖ ^ 2)) ?_ ?_
  · exact hsum.mul_left (2 * ‖z‖)
  · intro n
    have h := norm_hadamard_term_le (hz n) (hρ n) (hbig n)
    calc ‖1 / (z - ρ n) + 1 / (ρ n)‖ ≤ 2 * ‖z‖ / ‖ρ n‖ ^ 2 := h
      _ = 2 * ‖z‖ * (1 / ‖ρ n‖ ^ 2) := by ring

end GoldbachHadamard

#print axioms GoldbachHadamard.hadamard_term_eq
#print axioms GoldbachHadamard.norm_hadamard_term_le
#print axioms GoldbachHadamard.summable_hadamard_term

open Complex MeasureTheory Real

set_option maxHeartbeats 2000000

namespace GoldbachHadamard

/-!
# Hadamard step 5c: convergence of the canonical product

Given zeros `ρ i` with `∑ 1/‖ρ i‖² < ∞` and `‖ρ i‖ ≥ 2‖z‖` eventually, the canonical
product `∏ E₁(z/ρ i)` converges, because

  `‖E₁(w) - 1‖ ≤ 3‖w‖²`   for `‖w‖ ≤ 1/2`   (`weierstrassFactor_one_bound`)

and `∑ 3‖z‖²/‖ρ i‖² < ∞`.  The convergence is `Multipliable`, i.e. the partial products
converge to a nonzero-symbol limit in `ℂ`.
-/

/-- **Hadamard step 5c: the canonical product converges.** -/
theorem multipliable_weierstrassFactor_one {ι : Type*} {ρ : ι → ℂ} {z : ℂ}
    (hρ : ∀ i, 2 * ‖z‖ ≤ ‖ρ i‖) (hρne : ∀ i, ρ i ≠ 0)
    (hsum : Summable (fun i => 1 / ‖ρ i‖ ^ 2)) :
    Multipliable (fun i => weierstrassFactor 1 (z / ρ i)) := by
  -- rewrite as `1 + f`
  have hrew : (fun i => weierstrassFactor 1 (z / ρ i))
      = fun i => 1 + (weierstrassFactor 1 (z / ρ i) - 1) := by
    funext i; ring
  rw [hrew]
  apply multipliable_one_add_of_summable
  -- bound `‖E₁(z/ρ i) - 1‖ ≤ 3 ‖z/ρ i‖²`
  have hbound : ∀ i, ‖weierstrassFactor 1 (z / ρ i) - 1‖ ≤ 3 * ‖z / ρ i‖ ^ 2 := by
    intro i
    apply weierstrassFactor_one_bound
    rw [norm_div]
    have hρpos : 0 < ‖ρ i‖ := norm_pos_iff.mpr (hρne i)
    rw [div_le_iff₀ hρpos]
    linarith [hρ i, norm_nonneg z]
  -- the comparison series
  have hcmp : Summable (fun i => 3 * ‖z / ρ i‖ ^ 2) := by
    have h2 : (fun i => 3 * ‖z / ρ i‖ ^ 2) = fun i => 3 * ‖z‖ ^ 2 * (1 / ‖ρ i‖ ^ 2) := by
      funext i
      rw [norm_div, div_pow]
      ring
    rw [h2]
    exact hsum.mul_left (3 * ‖z‖ ^ 2)
  refine Summable.of_norm_bounded hcmp (fun i => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
  exact hbound i

end GoldbachHadamard

#print axioms GoldbachHadamard.multipliable_weierstrassFactor_one

open Complex MeasureTheory Real

set_option maxHeartbeats 2000000

namespace GoldbachHadamard

/-!
# Hadamard step 6: nonvanishing of the canonical product

If `f i ≠ 0` for all `i`, `∑ ‖f i - 1‖ < ∞`, and the total is `< log 2`, then `∏' i, f i ≠ 0`.

Proof: for a finite set `s` the elementary bound
`‖∏_{i∈s} (1 + g i) - 1‖ ≤ ∏_{i∈s} (1 + ‖g i‖) - 1`
(induction on `s`) combined with `∏(1 + x) ≤ exp (∑ x)` shows every finite partial product
lies in the closed ball `closedBall 1 (exp (∑ ‖g‖) - 1)`.  That ball is closed, so the limit
lies in it too, and since its radius is `< 1` the limit is nonzero.
-/

/-- **Finite product bound**: `‖∏(1+g) - 1‖ ≤ ∏(1+‖g‖) - 1`. -/
theorem norm_prod_one_add_sub_one_le {ι : Type*} (s : Finset ι) (g : ι → ℂ) :
    ‖∏ i ∈ s, (1 + g i) - 1‖ ≤ ∏ i ∈ s, (1 + ‖g i‖) - 1 := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      have hP : (0:ℝ) ≤ ∏ i ∈ s, (1 + ‖g i‖) := by
        apply Finset.prod_nonneg
        intro i _
        positivity
      have hna : (0:ℝ) ≤ ‖g a‖ := norm_nonneg _
      -- `∏_{insert} - 1 = (1 + g a) * (∏_s - 1) + g a`
      have hsplit : (1 + g a) * ∏ i ∈ s, (1 + g i) - 1
          = (1 + g a) * (∏ i ∈ s, (1 + g i) - 1) + g a := by ring
      rw [hsplit]
      calc ‖(1 + g a) * (∏ i ∈ s, (1 + g i) - 1) + g a‖
          ≤ ‖(1 + g a) * (∏ i ∈ s, (1 + g i) - 1)‖ + ‖g a‖ := norm_add_le _ _
        _ = ‖1 + g a‖ * ‖∏ i ∈ s, (1 + g i) - 1‖ + ‖g a‖ := by rw [norm_mul]
        _ ≤ (1 + ‖g a‖) * (∏ i ∈ s, (1 + ‖g i‖) - 1) + ‖g a‖ := by
            have h1 : ‖1 + g a‖ ≤ 1 + ‖g a‖ := by
              calc ‖1 + g a‖ ≤ ‖(1:ℂ)‖ + ‖g a‖ := norm_add_le _ _
                _ = 1 + ‖g a‖ := by simp
            have h2 : (0:ℝ) ≤ ‖∏ i ∈ s, (1 + g i) - 1‖ := norm_nonneg _
            nlinarith [ih, h1, h2, hP, hna, norm_nonneg (1 + g a)]
        _ = (1 + ‖g a‖) * ∏ i ∈ s, (1 + ‖g i‖) - 1 := by ring

/-- **The canonical product is nonzero.** -/
theorem tprod_ne_zero_of_summable {f : ℕ → ℂ}
    (hmul : Multipliable f)
    (hsum : Summable (fun i => ‖f i - 1‖))
    (hsmall : (∑' i, ‖f i - 1‖) < Real.log 2) :
    (∏' i, f i) ≠ 0 := by
  classical
  set g : ℕ → ℂ := fun i => f i - 1 with hg
  -- every finite partial product lies in a fixed closed ball around 1
  set r : ℝ := Real.exp (∑' i, ‖g i‖) - 1 with hr
  have hS : (∑' i, ‖g i‖) < Real.log 2 := hsmall
  have hrlt : r < 1 := by
    have h2 : Real.exp (∑' i, ‖g i‖) < Real.exp (Real.log 2) := Real.exp_lt_exp.mpr hS
    rw [Real.exp_log (by norm_num : (0:ℝ) < 2)] at h2
    simp only [hr]
    linarith
  have hmem : ∀ n : ℕ, (∏ i ∈ Finset.range n, f i) ∈ Metric.closedBall (1:ℂ) r := by
    intro n
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hfin : ‖∏ i ∈ Finset.range n, f i - 1‖
        ≤ ∏ i ∈ Finset.range n, (1 + ‖g i‖) - 1 := by
      have := norm_prod_one_add_sub_one_le (Finset.range n) g
      simpa [hg, add_sub_cancel] using this
    have hprod : ∏ i ∈ Finset.range n, (1 + ‖g i‖) ≤ Real.exp (∑ i ∈ Finset.range n, ‖g i‖) :=
      Real.prod_one_add_le_exp_sum _ (fun i => norm_nonneg _)
    have hpartial : ∑ i ∈ Finset.range n, ‖g i‖ ≤ ∑' i, ‖g i‖ :=
      hsum.sum_le_tsum _ (fun i _ => norm_nonneg _)
    have hexp : Real.exp (∑ i ∈ Finset.range n, ‖g i‖) ≤ Real.exp (∑' i, ‖g i‖) :=
      Real.exp_le_exp.mpr hpartial
    have hnn : (0:ℝ) ≤ ∏ i ∈ Finset.range n, (1 + ‖g i‖) := by
      apply Finset.prod_nonneg
      intro i _
      positivity
    simp only [hr]
    linarith
  -- the limit lies in the same closed ball
  have htend : Filter.Tendsto (fun n => ∏ i ∈ Finset.range n, f i) Filter.atTop
      (nhds (∏' i, f i)) := hmul.hasProd.tendsto_prod_nat
  have hclosed : IsClosed (Metric.closedBall (1:ℂ) r) := Metric.isClosed_closedBall
  have hlim : (∏' i, f i) ∈ Metric.closedBall (1:ℂ) r :=
    hclosed.mem_of_tendsto htend (Filter.Eventually.of_forall hmem)
  rw [Metric.mem_closedBall, dist_eq_norm] at hlim
  -- radius < 1 forces the value away from 0
  intro hzero
  rw [hzero] at hlim
  norm_num at hlim
  linarith

end GoldbachHadamard

#print axioms GoldbachHadamard.norm_prod_one_add_sub_one_le
#print axioms GoldbachHadamard.tprod_ne_zero_of_summable

open Complex MeasureTheory Real

set_option maxHeartbeats 2000000

namespace GoldbachHadamard

/-!
# Hadamard step 8a: the logarithmic derivative of the elementary factor

`E₁(w) = (1 - w) exp w`, so `log E₁(w) = log(1-w) + w` and

`d/dw log E₁(w) = -1/(1-w) + 1 = -w/(1-w)`.

With `w = z/ρ` this gives

`logDeriv (E₁(·/ρ)) z = -(1/ρ) · (z/ρ)/(1 - z/ρ) = z/(ρ(z-ρ)) = 1/(z-ρ) + 1/ρ`,

which is exactly the Hadamard summand.
-/

/-- **The log-derivative of `E₁(·/ρ)` is the Hadamard summand.** -/
theorem logDeriv_weierstrassFactor_one_div {z ρ : ℂ} (hz : z ≠ ρ) (hρ : ρ ≠ 0) :
    logDeriv (fun w : ℂ => weierstrassFactor 1 (w / ρ)) z
      = 1 / (z - ρ) + 1 / ρ := by
  have hzr : z / ρ ≠ 1 := by
    intro h
    rw [div_eq_one_iff_eq hρ] at h
    exact hz h
  have hfun : (fun w : ℂ => weierstrassFactor 1 (w / ρ))
      = fun w => (1 - w / ρ) * Complex.exp (w / ρ) := by
    funext w
    rw [weierstrassFactor_one]
  have h1ne : (1 - z / ρ) ≠ 0 := sub_ne_zero.mpr (Ne.symm hzr)
  have hexpne : Complex.exp (z / ρ) ≠ 0 := Complex.exp_ne_zero _
  rw [hfun, logDeriv_fun_mul z h1ne hexpne]
  · have h1 : logDeriv (fun w : ℂ => 1 - w / ρ) z = 1 / (z - ρ) := by
      unfold logDeriv
      simp only [Pi.div_apply]
      have hder : deriv (fun w : ℂ => 1 - w / ρ) z = -(1 / ρ) := by
        have h1' : HasDerivAt (fun w : ℂ => w / ρ) (1 / ρ) z := by
          simpa using (hasDerivAt_id z).div_const ρ
        have h2' := (hasDerivAt_const (x := z) (c := (1:ℂ))).sub h1'
        simpa using h2'.deriv
      rw [hder]
      have hne : (1 - z / ρ) ≠ 0 := sub_ne_zero.mpr (Ne.symm hzr)
      field_simp
      ring
    have h2 : logDeriv (fun w : ℂ => Complex.exp (w / ρ)) z = 1 / ρ := by
      unfold logDeriv
      simp only [Pi.div_apply]
      have h1' : HasDerivAt (fun w : ℂ => w / ρ) (1 / ρ) z := by
        simpa using (hasDerivAt_id z).div_const ρ
      have h2' := h1'.cexp
      rw [h2'.deriv]
      field_simp
    rw [h1, h2]
  · exact differentiableAt_const _ |>.sub (differentiableAt_id.div_const ρ)
  · fun_prop
end GoldbachHadamard

#print axioms GoldbachHadamard.logDeriv_weierstrassFactor_one_div

open Complex MeasureTheory Real

set_option maxHeartbeats 2000000

namespace GoldbachHadamard

/-!
# Hadamard step 8b: the logarithmic derivative of the infinite product

Write the canonical product as `P z = ∏' i, E₁(z/ρ i)`.  Once we know
`P = exp ∘ S` for a holomorphic `S`, the logarithmic derivative is immediate:

  `logDeriv (exp ∘ S) z = deriv (exp ∘ S) z / exp (S z) = (exp (S z) · deriv S z) / exp (S z) = deriv S z`.

and the derivative of `S` is the term-by-term sum of the `logDeriv`s, which is what
`HADSTEP8.logDeriv_weierstrassFactor_one_div` computes.
-/

/-- **The logarithmic derivative of `exp ∘ S` is `deriv S`.** -/
theorem logDeriv_exp_comp {S : ℂ → ℂ} {z : ℂ} (hS : DifferentiableAt ℂ S z) :
    logDeriv (fun y => Complex.exp (S y)) z = deriv S z := by
  unfold logDeriv
  simp only [Pi.div_apply]
  have hd : deriv (fun y => Complex.exp (S y)) z = Complex.exp (S z) * deriv S z := by
    have h1 : HasDerivAt (fun y => Complex.exp (S y)) (Complex.exp (S z) * deriv S z) z := by
      simpa using hS.hasDerivAt.cexp
    exact h1.deriv
  rw [hd]
  field_simp

/-- **Hadamard step 8b.**  If the canonical product equals `exp ∘ S`, then its logarithmic
derivative is `deriv S`. -/
theorem logDeriv_tprod_eq_deriv {f : ℕ → ℂ → ℂ} {S : ℂ → ℂ}
    (heq : ∀ y, (∏' i, f i y) = Complex.exp (S y))
    {z : ℂ} (hS : DifferentiableAt ℂ S z) :
    logDeriv (fun y => ∏' i, f i y) z = deriv S z := by
  have hfun : (fun y => ∏' i, f i y) = fun y => Complex.exp (S y) := by
    funext y; exact heq y
  rw [hfun]
  exact logDeriv_exp_comp hS

/-- **The Hadamard expansion of `Λ'/Λ` from the product form.**

Given that `Λ = e^{az+b} · ∏ E₁(·/ρ)` and that `deriv S z = ∑' logDeriv E₁(·/ρ i) z`,
the logarithmic derivative of `Λ` is `a + ∑' (1/(z-ρ i) + 1/ρ i)`. -/
theorem logDeriv_eq_of_hadamard_product {Λ : ℂ → ℂ} {f : ℕ → ℂ → ℂ} {S : ℂ → ℂ}
    {a b : ℂ} {ρ : ℕ → ℂ}
    (heq : ∀ y, Λ y = Complex.exp (a * y + b) * (∏' i, f i y))
    (hzer : ∀ y, (∏' i, f i y) = Complex.exp (S y))
    (hS : ∀ z, DifferentiableAt ℂ S z)
    (hderivS : ∀ z, deriv S z = ∑' i, (1 / (z - ρ i) + 1 / (ρ i)))
    {z : ℂ} :
    logDeriv Λ z = a + ∑' i, (1 / (z - ρ i) + 1 / (ρ i)) := by
  -- `Λ = exp(az+b) * exp(S)`
  have hΛ : Λ = fun y => Complex.exp (a * y + b) * Complex.exp (S y) := by
    funext y; rw [heq y, hzer y]
  have hne1 : Complex.exp (a * z + b) ≠ 0 := Complex.exp_ne_zero _
  have hne2 : Complex.exp (S z) ≠ 0 := Complex.exp_ne_zero _
  have hd1 : DifferentiableAt ℂ (fun y : ℂ => Complex.exp (a * y + b)) z := by fun_prop
  have hd2 : DifferentiableAt ℂ (fun y : ℂ => Complex.exp (S y)) z :=
    (hS z).cexp
  rw [hΛ, logDeriv_fun_mul z hne1 hne2 hd1 hd2]
  -- `logDeriv (exp (az+b)) = a`
  have h1 : logDeriv (fun y : ℂ => Complex.exp (a * y + b)) z = a := by
    unfold logDeriv
    simp only [Pi.div_apply]
    have hder : deriv (fun y : ℂ => Complex.exp (a * y + b)) z
        = Complex.exp (a * z + b) * a := by
      have : HasDerivAt (fun y : ℂ => a * y + b) a z := by
        simpa using (hasDerivAt_id z).const_mul a |>.const_add b
      have h2 := this.cexp
      simpa [mul_comm] using h2.deriv
    rw [hder]
    field_simp
  rw [h1, logDeriv_exp_comp (hS z), hderivS z]

end GoldbachHadamard

#print axioms GoldbachHadamard.logDeriv_exp_comp
#print axioms GoldbachHadamard.logDeriv_tprod_eq_deriv
#print axioms GoldbachHadamard.logDeriv_eq_of_hadamard_product
