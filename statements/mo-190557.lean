import Mathlib.RingTheory.LaurentSeries
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.AdjoinRoot

/-!
# `ℤ((x^{1/2}))` is not étale over `ℤ((x))`

Source: https://mathoverflow.net/questions/190557, comment by Laurent Moret-Bailly on the
question (which has no answer), replying to a suggestion that adjoining roots of `x` gives
étale covers: `ℤ((x^{1/2}))` is not étale over `ℤ((x))`; to see this, tensor with `𝔽₂`.
Credit: @yhay81

Conventions. `ℤ((x))` is Mathlib's `LaurentSeries ℤ` and `x` is `HahnSeries.single 1 1`.
`ℤ((x^{1/2}))` is the `ℤ((x))`-algebra `ℤ((x))[t]/(t² - x)` (`AdjoinRoot (X ^ 2 - C x)`), free
with basis `1, t = x^{1/2}`. Étale is Mathlib's `Algebra.Etale`.

Stated here: `AdjoinRoot (X ^ 2 - C x)` is not an étale `ℤ((x))`-algebra.

Not stated: the question (the étale fundamental group of `Spec ℤ((x))`), and the other
comments (the sketch that every finite étale cover is trivial).
-/

namespace OMA.S_mo_190557

open Polynomial

/-- The variable `x` of `ℤ((x))`. -/
noncomputable def x : LaurentSeries ℤ := HahnSeries.single 1 1

/-- `ℤ((x^{1/2})) = ℤ((x))[t]/(t² - x)` is not étale over `ℤ((x))`. -/
theorem main : ¬ Algebra.Etale (LaurentSeries ℤ) (AdjoinRoot (X ^ 2 - C x)) := by
  sorry

end OMA.S_mo_190557
