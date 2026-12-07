/-
Copyright (c) 2026 Christoph Spiegel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christoph Spiegel
-/
module

public import Mathlib.Analysis.Convex.LineDeriv
public import Mathlib.Analysis.Calculus.FDeriv.Basic

/-!
# First-order convexity inequality via the Fréchet derivative

For `f : E → ℝ` convex on `s ⊆ E` and Fréchet-differentiable within `s` at `x ∈ s`, the
first-order convexity inequality

`f x + fderivWithin ℝ f s x (y - x) ≤ f y`

holds for `y ∈ s`. This is the Fréchet-derivative restatement of the line-derivative form
in `Mathlib.Analysis.Convex.LineDeriv`, lifted via `HasFDerivWithinAt.hasLineDerivWithinAt`.

The `HasFDerivWithinAt`-flavoured statements are the primitives; `fderivWithin`, `HasFDerivAt`,
and `fderiv` variants are corollaries.

## Main results

* `ConvexOn.add_hasFDerivWithinAt_le` — the first-order convexity inequality (Fréchet form).
* `ConvexOn.hasFDerivWithinAt_sub_nonneg` — monotonicity along the chord.
* `ConvexOn.isMinOn_of_hasFDerivWithinAt_zero` — the first-order optimality condition.
* `convexOn_iff_add_fderivWithin_le` — iff converse: differentiability on a convex set plus the
  first-order inequality everywhere implies `ConvexOn`.

Concave duals and strict variants are provided alongside.
-/

public section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {f : E → ℝ} {s : Set E} {x y : E}

namespace ConvexOn

/-- For a convex function `f` with Fréchet derivative `f'` within `s` at `x`, the first-order
inequality `f x + f' (y - x) ≤ f y` holds. -/
theorem add_hasFDerivWithinAt_le (hc : ConvexOn ℝ s f) (hx : x ∈ s) (hy : y ∈ s)
    {f' : E →L[ℝ] ℝ} (hf : HasFDerivWithinAt f f' s x) :
    f x + f' (y - x) ≤ f y :=
  hc.add_hasLineDerivWithinAt_le hx hy (hf.hasLineDerivWithinAt _)

/-- For a convex function `f` differentiable within `s` at `x`, the first-order inequality
`f x + fderivWithin ℝ f s x (y - x) ≤ f y` holds. -/
theorem add_fderivWithin_le (hc : ConvexOn ℝ s f) (hx : x ∈ s) (hy : y ∈ s)
    (hf : DifferentiableWithinAt ℝ f s x) :
    f x + fderivWithin ℝ f s x (y - x) ≤ f y :=
  hc.add_hasFDerivWithinAt_le hx hy hf.hasFDerivWithinAt

/-- For a convex function `f` with Fréchet derivative `f'` at `x`, the first-order inequality
`f x + f' (y - x) ≤ f y` holds. -/
theorem add_hasFDerivAt_le (hc : ConvexOn ℝ s f) (hx : x ∈ s) (hy : y ∈ s)
    {f' : E →L[ℝ] ℝ} (hf : HasFDerivAt f f' x) :
    f x + f' (y - x) ≤ f y :=
  hc.add_hasFDerivWithinAt_le hx hy hf.hasFDerivWithinAt

/-- For a convex function `f` Fréchet-differentiable at `x`, the first-order inequality
`f x + (fderiv ℝ f x) (y - x) ≤ f y` holds. -/
theorem add_fderiv_le (hc : ConvexOn ℝ s f) (hx : x ∈ s) (hy : y ∈ s)
    (hf : DifferentiableAt ℝ f x) :
    f x + fderiv ℝ f x (y - x) ≤ f y :=
  hc.add_hasFDerivAt_le hx hy hf.hasFDerivAt

/-- Monotonicity of the Fréchet derivative along the chord: for convex `f` with derivatives
`fx'` at `x` and `fy'` at `y` within `s`, `0 ≤ (fy' - fx') (y - x)`. -/
theorem hasFDerivWithinAt_sub_nonneg (hc : ConvexOn ℝ s f) (hx : x ∈ s) (hy : y ∈ s)
    {fx' fy' : E →L[ℝ] ℝ} (hfx : HasFDerivWithinAt f fx' s x)
    (hfy : HasFDerivWithinAt f fy' s y) :
    0 ≤ (fy' - fx') (y - x) := by
  have := hc.add_hasFDerivWithinAt_le hy hx hfy
  rw [← neg_sub, map_neg] at this
  linarith [hc.add_hasFDerivWithinAt_le hx hy hfx, sub_apply fy' fx' (y - x)]

/-- Monotonicity of the Fréchet derivative along the chord: for convex `f` differentiable
within `s` at `x` and `y`, `0 ≤ (fderivWithin ℝ f s y - fderivWithin ℝ f s x) (y - x)`. -/
theorem fderivWithin_sub_nonneg (hc : ConvexOn ℝ s f) (hx : x ∈ s) (hy : y ∈ s)
    (hfx : DifferentiableWithinAt ℝ f s x) (hfy : DifferentiableWithinAt ℝ f s y) :
    0 ≤ (fderivWithin ℝ f s y - fderivWithin ℝ f s x) (y - x) :=
  hc.hasFDerivWithinAt_sub_nonneg hx hy hfx.hasFDerivWithinAt hfy.hasFDerivWithinAt

/-- Monotonicity of the Fréchet derivative along the chord: for convex `f` differentiable
at `x` and `y`, `0 ≤ (fderiv ℝ f y - fderiv ℝ f x) (y - x)`. -/
theorem fderiv_sub_nonneg (hc : ConvexOn ℝ s f) (hx : x ∈ s) (hy : y ∈ s)
    (hfx : DifferentiableAt ℝ f x) (hfy : DifferentiableAt ℝ f y) :
    0 ≤ (fderiv ℝ f y - fderiv ℝ f x) (y - x) :=
  hc.hasFDerivWithinAt_sub_nonneg hx hy hfx.hasFDerivAt.hasFDerivWithinAt
    hfy.hasFDerivAt.hasFDerivWithinAt

/-- First-order optimality: a convex function whose derivative within `s` vanishes at `x ∈ s`
attains its minimum on `s` at `x`. -/
theorem isMinOn_of_hasFDerivWithinAt_zero (hc : ConvexOn ℝ s f) (hx : x ∈ s)
    (hf : HasFDerivWithinAt f (0 : E →L[ℝ] ℝ) s x) :
    IsMinOn f s x :=
  fun y hy ↦ by simpa using hc.add_hasFDerivWithinAt_le hx hy hf

end ConvexOn

namespace ConcaveOn

/-- For a concave function `f` with Fréchet derivative `f'` within `s` at `x`, the reverse
first-order inequality `f y ≤ f x + f' (y - x)` holds. -/
theorem le_add_hasFDerivWithinAt (hc : ConcaveOn ℝ s f) (hx : x ∈ s) (hy : y ∈ s)
    {f' : E →L[ℝ] ℝ} (hf : HasFDerivWithinAt f f' s x) :
    f y ≤ f x + f' (y - x) :=
  hc.le_add_hasLineDerivWithinAt hx hy (hf.hasLineDerivWithinAt _)

/-- For a concave function `f` differentiable within `s` at `x`, the reverse first-order
inequality `f y ≤ f x + fderivWithin ℝ f s x (y - x)` holds. -/
theorem le_add_fderivWithin (hc : ConcaveOn ℝ s f) (hx : x ∈ s) (hy : y ∈ s)
    (hf : DifferentiableWithinAt ℝ f s x) :
    f y ≤ f x + fderivWithin ℝ f s x (y - x) :=
  hc.le_add_hasFDerivWithinAt hx hy hf.hasFDerivWithinAt

/-- For a concave function `f` with Fréchet derivative `f'` at `x`, the reverse first-order
inequality `f y ≤ f x + f' (y - x)` holds. -/
theorem le_add_hasFDerivAt (hc : ConcaveOn ℝ s f) (hx : x ∈ s) (hy : y ∈ s)
    {f' : E →L[ℝ] ℝ} (hf : HasFDerivAt f f' x) :
    f y ≤ f x + f' (y - x) :=
  hc.le_add_hasFDerivWithinAt hx hy hf.hasFDerivWithinAt

/-- For a concave function `f` Fréchet-differentiable at `x`, the reverse first-order
inequality `f y ≤ f x + (fderiv ℝ f x) (y - x)` holds. -/
theorem le_add_fderiv (hc : ConcaveOn ℝ s f) (hx : x ∈ s) (hy : y ∈ s)
    (hf : DifferentiableAt ℝ f x) :
    f y ≤ f x + fderiv ℝ f x (y - x) :=
  hc.le_add_hasFDerivAt hx hy hf.hasFDerivAt

/-- First-order optimality: a concave function whose derivative within `s` vanishes at `x ∈ s`
attains its maximum on `s` at `x`. -/
theorem isMaxOn_of_hasFDerivWithinAt_zero (hc : ConcaveOn ℝ s f) (hx : x ∈ s)
    (hf : HasFDerivWithinAt f (0 : E →L[ℝ] ℝ) s x) :
    IsMaxOn f s x :=
  fun y hy ↦ by simpa using hc.le_add_hasFDerivWithinAt hx hy hf

end ConcaveOn

namespace StrictConvexOn

/-- Strict variant of the first-order inequality for strictly convex `f` with Fréchet derivative
`f'` within `s` at `x`, assuming `x ≠ y`: `f x + f' (y - x) < f y`. -/
theorem add_hasFDerivWithinAt_lt (hc : StrictConvexOn ℝ s f) (hx : x ∈ s) (hy : y ∈ s)
    (hxy : x ≠ y) {f' : E →L[ℝ] ℝ} (hf : HasFDerivWithinAt f f' s x) :
    f x + f' (y - x) < f y :=
  hc.add_hasLineDerivWithinAt_lt hx hy hxy (hf.hasLineDerivWithinAt _)

/-- Strict variant of the first-order inequality for strictly convex `f` differentiable within
`s` at `x`, assuming `x ≠ y`. -/
theorem add_fderivWithin_lt (hc : StrictConvexOn ℝ s f) (hx : x ∈ s) (hy : y ∈ s) (hxy : x ≠ y)
    (hf : DifferentiableWithinAt ℝ f s x) :
    f x + fderivWithin ℝ f s x (y - x) < f y :=
  hc.add_hasFDerivWithinAt_lt hx hy hxy hf.hasFDerivWithinAt

/-- Strict variant of the first-order inequality for strictly convex `f` with Fréchet derivative
`f'` at `x`, assuming `x ≠ y`: `f x + f' (y - x) < f y`. -/
theorem add_hasFDerivAt_lt (hc : StrictConvexOn ℝ s f) (hx : x ∈ s) (hy : y ∈ s) (hxy : x ≠ y)
    {f' : E →L[ℝ] ℝ} (hf : HasFDerivAt f f' x) :
    f x + f' (y - x) < f y :=
  hc.add_hasFDerivWithinAt_lt hx hy hxy hf.hasFDerivWithinAt

/-- Strict variant of the first-order inequality for strictly convex `f`:
when `x ≠ y`, the inequality is strict. -/
theorem add_fderiv_lt (hc : StrictConvexOn ℝ s f) (hx : x ∈ s) (hy : y ∈ s) (hxy : x ≠ y)
    (hf : DifferentiableAt ℝ f x) :
    f x + fderiv ℝ f x (y - x) < f y :=
  hc.add_hasFDerivAt_lt hx hy hxy hf.hasFDerivAt

end StrictConvexOn

namespace StrictConcaveOn

/-- Strict variant of the reverse first-order inequality for strictly concave `f` with Fréchet
derivative `f'` within `s` at `x`, assuming `x ≠ y`: `f y < f x + f' (y - x)`. -/
theorem lt_add_hasFDerivWithinAt (hc : StrictConcaveOn ℝ s f) (hx : x ∈ s) (hy : y ∈ s)
    (hxy : x ≠ y) {f' : E →L[ℝ] ℝ} (hf : HasFDerivWithinAt f f' s x) :
    f y < f x + f' (y - x) :=
  hc.lt_add_hasLineDerivWithinAt hx hy hxy (hf.hasLineDerivWithinAt _)

/-- Strict variant of the reverse first-order inequality for strictly concave `f` differentiable
within `s` at `x`, assuming `x ≠ y`. -/
theorem lt_add_fderivWithin (hc : StrictConcaveOn ℝ s f) (hx : x ∈ s) (hy : y ∈ s) (hxy : x ≠ y)
    (hf : DifferentiableWithinAt ℝ f s x) :
    f y < f x + fderivWithin ℝ f s x (y - x) :=
  hc.lt_add_hasFDerivWithinAt hx hy hxy hf.hasFDerivWithinAt

/-- Strict variant of the reverse first-order inequality for strictly concave `f` with Fréchet
derivative `f'` at `x`, assuming `x ≠ y`: `f y < f x + f' (y - x)`. -/
theorem lt_add_hasFDerivAt (hc : StrictConcaveOn ℝ s f) (hx : x ∈ s) (hy : y ∈ s) (hxy : x ≠ y)
    {f' : E →L[ℝ] ℝ} (hf : HasFDerivAt f f' x) :
    f y < f x + f' (y - x) :=
  hc.lt_add_hasFDerivWithinAt hx hy hxy hf.hasFDerivWithinAt

/-- Strict variant of the reverse first-order inequality for strictly concave `f`: when `x ≠ y`,
the inequality is strict. -/
theorem lt_add_fderiv (hc : StrictConcaveOn ℝ s f) (hx : x ∈ s) (hy : y ∈ s) (hxy : x ≠ y)
    (hf : DifferentiableAt ℝ f x) :
    f y < f x + fderiv ℝ f x (y - x) :=
  hc.lt_add_hasFDerivAt hx hy hxy hf.hasFDerivAt

end StrictConcaveOn

/-- A function differentiable on a convex set `s` is convex on `s` iff it satisfies the
first-order inequality at every pair of points of `s`. -/
theorem convexOn_iff_add_fderivWithin_le (hs : Convex ℝ s) (hf : DifferentiableOn ℝ f s) :
    ConvexOn ℝ s f ↔ ∀ x ∈ s, ∀ y ∈ s, f x + fderivWithin ℝ f s x (y - x) ≤ f y := by
  refine ⟨fun hc x hx y hy ↦ hc.add_fderivWithin_le hx hy (hf x hx), fun H ↦ ⟨hs, ?_⟩⟩
  intro x hx y hy a b ha hb hab
  obtain rfl : b = 1 - a := by linarith
  have hz := hs hx hy ha hb hab
  have h₁ := H _ hz x hx
  have h₂ := H _ hz y hy
  rw [show x - (a • x + (1 - a) • y) = (1 - a) • (x - y) by module, map_smul, smul_eq_mul] at h₁
  rw [show y - (a • x + (1 - a) • y) = -a • (x - y) by module, map_smul, smul_eq_mul] at h₂
  simp only [smul_eq_mul]
  linarith [mul_le_mul_of_nonneg_left h₁ ha, mul_le_mul_of_nonneg_left h₂ hb]

/-- A function differentiable on a convex set `s` is concave on `s` iff it satisfies the
reverse first-order inequality at every pair of points of `s`. -/
theorem concaveOn_iff_le_add_fderivWithin (hs : Convex ℝ s) (hf : DifferentiableOn ℝ f s) :
    ConcaveOn ℝ s f ↔ ∀ x ∈ s, ∀ y ∈ s, f y ≤ f x + fderivWithin ℝ f s x (y - x) := by
  refine ⟨fun hc x hx y hy ↦ hc.le_add_fderivWithin hx hy (hf x hx), fun H ↦ ⟨hs, ?_⟩⟩
  intro x hx y hy a b ha hb hab
  obtain rfl : b = 1 - a := by linarith
  have hz := hs hx hy ha hb hab
  have h₁ := H _ hz x hx
  have h₂ := H _ hz y hy
  rw [show x - (a • x + (1 - a) • y) = (1 - a) • (x - y) by module, map_smul, smul_eq_mul] at h₁
  rw [show y - (a • x + (1 - a) • y) = -a • (x - y) by module, map_smul, smul_eq_mul] at h₂
  simp only [smul_eq_mul]
  linarith [mul_le_mul_of_nonneg_left h₁ ha, mul_le_mul_of_nonneg_left h₂ hb]
