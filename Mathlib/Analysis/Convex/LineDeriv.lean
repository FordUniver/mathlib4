/-
Copyright (c) 2026 Christoph Spiegel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christoph Spiegel
-/
module

public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Calculus.LineDeriv.Basic

/-!
# First-order convexity inequality via the directional derivative

For `f : E → ℝ` convex on `s ⊆ E` and line-differentiable within `s` at `x ∈ s` in the direction
`y - x`, the first-order convexity inequality

`f x + lineDerivWithin ℝ f s x (y - x) ≤ f y`

holds for `y ∈ s`. This is the directional-derivative form of the convex subgradient inequality,
lifted from the 1D case in `Mathlib.Analysis.Convex.Deriv` via `ConvexOn.comp_affineMap`.

The `HasLineDerivWithinAt`-flavoured statements are the primitives; `lineDerivWithin`,
`HasLineDerivAt`, and `lineDeriv` variants are corollaries.

## Main results

* `ConvexOn.add_hasLineDerivWithinAt_le` — the first-order convexity inequality
  (line-derivative form).
* `ConvexOn.hasLineDerivWithinAt_sub_nonneg` — monotonicity of the directional derivative along
  the chord.

Concave duals and strict variants are provided alongside.

The iff converse to the first-order inequality lives at the Fréchet layer
(`convexOn_iff_add_fderivWithin_le` in `Mathlib.Analysis.Convex.FDeriv`); the LineDeriv layer
contains only forward implications.
-/

public section

open AffineMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {f : E → ℝ} {s : Set E} {x y : E}

namespace ConvexOn

/-- For a convex function `f` with line derivative `f'` within `s` at `x` in direction `y - x`,
the first-order inequality `f x + f' ≤ f y` holds. -/
theorem add_hasLineDerivWithinAt_le (hc : ConvexOn ℝ s f) (hx : x ∈ s) (hy : y ∈ s)
    {f' : ℝ} (hf : HasLineDerivWithinAt ℝ f f' s x (y - x)) :
    f x + f' ≤ f y := by
  have := hc.comp_affineMap (AffineMap.lineMap x y)
  rw [coe_lineMap_eq] at this
  simpa using this.add_hasDerivWithinAt_mul_le (x := 0) (y := 1) (by simpa) (by simpa) hf

/-- For a convex function `f` line-differentiable within `s` at `x` in direction `y - x`,
the first-order inequality `f x + lineDerivWithin ℝ f s x (y - x) ≤ f y` holds. -/
theorem add_lineDerivWithin_le (hc : ConvexOn ℝ s f) (hx : x ∈ s) (hy : y ∈ s)
    (hf : LineDifferentiableWithinAt ℝ f s x (y - x)) :
    f x + lineDerivWithin ℝ f s x (y - x) ≤ f y :=
  hc.add_hasLineDerivWithinAt_le hx hy hf.hasLineDerivWithinAt

/-- For a convex function `f` with line derivative `f'` at `x` in direction `y - x`,
the first-order inequality `f x + f' ≤ f y` holds. -/
theorem add_hasLineDerivAt_le (hc : ConvexOn ℝ s f) (hx : x ∈ s) (hy : y ∈ s)
    {f' : ℝ} (hf : HasLineDerivAt ℝ f f' x (y - x)) :
    f x + f' ≤ f y :=
  hc.add_hasLineDerivWithinAt_le hx hy (hf.hasLineDerivWithinAt s)

/-- For a convex function `f` line-differentiable at `x` in direction `y - x`,
the first-order inequality `f x + lineDeriv ℝ f x (y - x) ≤ f y` holds. -/
theorem add_lineDeriv_le (hc : ConvexOn ℝ s f) (hx : x ∈ s) (hy : y ∈ s)
    (hf : LineDifferentiableAt ℝ f x (y - x)) :
    f x + lineDeriv ℝ f x (y - x) ≤ f y :=
  hc.add_hasLineDerivAt_le hx hy hf.hasLineDerivAt

/-- Monotonicity of the directional derivative along the chord: for convex `f` with line
derivatives `fx'` at `x` and `fy'` at `y` within `s` in direction `y - x`, `0 ≤ fy' - fx'`. -/
theorem hasLineDerivWithinAt_sub_nonneg (hc : ConvexOn ℝ s f) (hx : x ∈ s) (hy : y ∈ s)
    {fx' fy' : ℝ} (hfx : HasLineDerivWithinAt ℝ f fx' s x (y - x))
    (hfy : HasLineDerivWithinAt ℝ f fy' s y (y - x)) :
    0 ≤ fy' - fx' := by
  have := hc.add_hasLineDerivWithinAt_le hy hx (by simpa using hfy.smul (-1))
  linarith [hc.add_hasLineDerivWithinAt_le hx hy hfx]

/-- Monotonicity of the directional derivative along the chord: for convex `f`
line-differentiable within `s` at both endpoints in direction `y - x`,
`0 ≤ lineDerivWithin ℝ f s y (y - x) - lineDerivWithin ℝ f s x (y - x)`. -/
theorem lineDerivWithin_sub_nonneg (hc : ConvexOn ℝ s f) (hx : x ∈ s) (hy : y ∈ s)
    (hfx : LineDifferentiableWithinAt ℝ f s x (y - x))
    (hfy : LineDifferentiableWithinAt ℝ f s y (y - x)) :
    0 ≤ lineDerivWithin ℝ f s y (y - x) - lineDerivWithin ℝ f s x (y - x) :=
  hc.hasLineDerivWithinAt_sub_nonneg hx hy hfx.hasLineDerivWithinAt hfy.hasLineDerivWithinAt

/-- Monotonicity of the directional derivative along the chord: for convex `f`
line-differentiable at both endpoints in direction `y - x`,
`0 ≤ lineDeriv ℝ f y (y - x) - lineDeriv ℝ f x (y - x)`. -/
theorem lineDeriv_sub_nonneg (hc : ConvexOn ℝ s f) (hx : x ∈ s) (hy : y ∈ s)
    (hfx : LineDifferentiableAt ℝ f x (y - x))
    (hfy : LineDifferentiableAt ℝ f y (y - x)) :
    0 ≤ lineDeriv ℝ f y (y - x) - lineDeriv ℝ f x (y - x) :=
  hc.hasLineDerivWithinAt_sub_nonneg hx hy (hfx.hasLineDerivAt.hasLineDerivWithinAt s)
    (hfy.hasLineDerivAt.hasLineDerivWithinAt s)

end ConvexOn

namespace ConcaveOn

/-- For a concave function `f` with line derivative `f'` within `s` at `x` in direction `y - x`,
the reverse first-order inequality `f y ≤ f x + f'` holds. -/
theorem le_add_hasLineDerivWithinAt (hc : ConcaveOn ℝ s f) (hx : x ∈ s) (hy : y ∈ s)
    {f' : ℝ} (hf : HasLineDerivWithinAt ℝ f f' s x (y - x)) :
    f y ≤ f x + f' := by
  have := hc.neg.add_hasLineDerivWithinAt_le hx hy (HasDerivWithinAt.neg hf)
  simp only [Pi.neg_apply] at this
  linarith

/-- For a concave function `f` line-differentiable within `s` at `x` in direction `y - x`,
the reverse first-order inequality `f y ≤ f x + lineDerivWithin ℝ f s x (y - x)` holds. -/
theorem le_add_lineDerivWithin (hc : ConcaveOn ℝ s f) (hx : x ∈ s) (hy : y ∈ s)
    (hf : LineDifferentiableWithinAt ℝ f s x (y - x)) :
    f y ≤ f x + lineDerivWithin ℝ f s x (y - x) :=
  hc.le_add_hasLineDerivWithinAt hx hy hf.hasLineDerivWithinAt

/-- For a concave function `f` with line derivative `f'` at `x` in direction `y - x`,
the reverse first-order inequality `f y ≤ f x + f'` holds. -/
theorem le_add_hasLineDerivAt (hc : ConcaveOn ℝ s f) (hx : x ∈ s) (hy : y ∈ s)
    {f' : ℝ} (hf : HasLineDerivAt ℝ f f' x (y - x)) :
    f y ≤ f x + f' :=
  hc.le_add_hasLineDerivWithinAt hx hy (hf.hasLineDerivWithinAt s)

/-- For a concave function `f` line-differentiable at `x` in direction `y - x`,
the reverse first-order inequality `f y ≤ f x + lineDeriv ℝ f x (y - x)` holds. -/
theorem le_add_lineDeriv (hc : ConcaveOn ℝ s f) (hx : x ∈ s) (hy : y ∈ s)
    (hf : LineDifferentiableAt ℝ f x (y - x)) :
    f y ≤ f x + lineDeriv ℝ f x (y - x) :=
  hc.le_add_hasLineDerivAt hx hy hf.hasLineDerivAt

end ConcaveOn

namespace StrictConvexOn

/-- Strict variant of the first-order inequality for strictly convex `f` with line derivative
`f'` within `s` at `x` in direction `y - x`, assuming `x ≠ y`: `f x + f' < f y`. -/
theorem add_hasLineDerivWithinAt_lt (hc : StrictConvexOn ℝ s f) (hx : x ∈ s) (hy : y ∈ s)
    (hxy : x ≠ y) {f' : ℝ} (hf : HasLineDerivWithinAt ℝ f f' s x (y - x)) :
    f x + f' < f y := by
  let g := AffineMap.lineMap (k := ℝ) x y
  have hline : StrictConvexOn ℝ (g ⁻¹' s) (f ∘ g) :=
    ⟨hc.1.affine_preimage g, fun a ha b hb hab μ ν hμ hν hμν ↦ by
      simpa only [Function.comp_apply, Convex.combo_affine_apply hμν] using
        hc.2 ha hb ((AffineMap.lineMap_injective ℝ hxy).ne hab) hμ hν hμν⟩
  rw [coe_lineMap_eq] at hline
  simpa using hline.add_hasDerivWithinAt_mul_lt (x := 0) (y := 1) (by simpa) (by simpa)
    zero_ne_one hf

/-- Strict variant of the first-order inequality for strictly convex `f` line-differentiable
within `s` at `x` in direction `y - x`, assuming `x ≠ y`. -/
theorem add_lineDerivWithin_lt (hc : StrictConvexOn ℝ s f) (hx : x ∈ s) (hy : y ∈ s) (hxy : x ≠ y)
    (hf : LineDifferentiableWithinAt ℝ f s x (y - x)) :
    f x + lineDerivWithin ℝ f s x (y - x) < f y :=
  hc.add_hasLineDerivWithinAt_lt hx hy hxy hf.hasLineDerivWithinAt

/-- Strict variant of the first-order inequality for strictly convex `f` with line derivative
`f'` at `x` in direction `y - x`, assuming `x ≠ y`: `f x + f' < f y`. -/
theorem add_hasLineDerivAt_lt (hc : StrictConvexOn ℝ s f) (hx : x ∈ s) (hy : y ∈ s) (hxy : x ≠ y)
    {f' : ℝ} (hf : HasLineDerivAt ℝ f f' x (y - x)) :
    f x + f' < f y :=
  hc.add_hasLineDerivWithinAt_lt hx hy hxy (hf.hasLineDerivWithinAt s)

/-- Strict variant of the first-order inequality for strictly convex `f`: when `x ≠ y` and `f`
is line-differentiable at `x` in direction `y - x`, the inequality is strict. -/
theorem add_lineDeriv_lt (hc : StrictConvexOn ℝ s f) (hx : x ∈ s) (hy : y ∈ s) (hxy : x ≠ y)
    (hf : LineDifferentiableAt ℝ f x (y - x)) :
    f x + lineDeriv ℝ f x (y - x) < f y :=
  hc.add_hasLineDerivAt_lt hx hy hxy hf.hasLineDerivAt

end StrictConvexOn

namespace StrictConcaveOn

/-- Strict variant of the reverse first-order inequality for strictly concave `f` with line
derivative `f'` within `s` at `x` in direction `y - x`, assuming `x ≠ y`: `f y < f x + f'`. -/
theorem lt_add_hasLineDerivWithinAt (hc : StrictConcaveOn ℝ s f) (hx : x ∈ s) (hy : y ∈ s)
    (hxy : x ≠ y) {f' : ℝ} (hf : HasLineDerivWithinAt ℝ f f' s x (y - x)) :
    f y < f x + f' := by
  have := hc.neg.add_hasLineDerivWithinAt_lt hx hy hxy (HasDerivWithinAt.neg hf)
  simp only [Pi.neg_apply] at this
  linarith

/-- Strict variant of the reverse first-order inequality for strictly concave `f`
line-differentiable within `s` at `x` in direction `y - x`, assuming `x ≠ y`. -/
theorem lt_add_lineDerivWithin (hc : StrictConcaveOn ℝ s f) (hx : x ∈ s) (hy : y ∈ s)
    (hxy : x ≠ y) (hf : LineDifferentiableWithinAt ℝ f s x (y - x)) :
    f y < f x + lineDerivWithin ℝ f s x (y - x) :=
  hc.lt_add_hasLineDerivWithinAt hx hy hxy hf.hasLineDerivWithinAt

/-- Strict variant of the reverse first-order inequality for strictly concave `f` with line
derivative `f'` at `x` in direction `y - x`, assuming `x ≠ y`: `f y < f x + f'`. -/
theorem lt_add_hasLineDerivAt (hc : StrictConcaveOn ℝ s f) (hx : x ∈ s) (hy : y ∈ s) (hxy : x ≠ y)
    {f' : ℝ} (hf : HasLineDerivAt ℝ f f' x (y - x)) :
    f y < f x + f' :=
  hc.lt_add_hasLineDerivWithinAt hx hy hxy (hf.hasLineDerivWithinAt s)

/-- Strict variant of the reverse first-order inequality for strictly concave `f`: when `x ≠ y`
and `f` is line-differentiable at `x` in direction `y - x`, the inequality is strict. -/
theorem lt_add_lineDeriv (hc : StrictConcaveOn ℝ s f) (hx : x ∈ s) (hy : y ∈ s) (hxy : x ≠ y)
    (hf : LineDifferentiableAt ℝ f x (y - x)) :
    f y < f x + lineDeriv ℝ f x (y - x) :=
  hc.lt_add_hasLineDerivAt hx hy hxy hf.hasLineDerivAt

end StrictConcaveOn
