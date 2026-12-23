import Mathlib

/-!
# A metric on $Homeo([0,1])$

Source: https://mathoverflow.net/questions/240051
Credit: @bry789123-star

The post says that one can define a metric on the set `Homeo([0,1])` of homeomorphisms of the
unit interval by letting `dist(f,g)` be the (Lebesgue) measure of the set of points `x` where
`f(x) ≠ g(x)` (the support of `f⁻¹g`). Stated here: this function is a metric, i.e. it is
nonnegative, vanishes exactly when `f = g`, is symmetric and satisfies the triangle inequality.
The measure of a subset of `[0,1]` is taken as the Lebesgue measure of that subset of `ℝ`.
The post's wider question (whether this metric was studied and what it is called) is not stated.
-/

namespace OMA.S_mo_240051

/-- `d f g` is the Lebesgue measure of the set of points `x ∈ [0,1]` with `f x ≠ g x`. -/
noncomputable def d (f g : Set.Icc (0 : ℝ) 1 ≃ₜ Set.Icc (0 : ℝ) 1) : ℝ :=
  (MeasureTheory.volume
    ((fun x : Set.Icc (0 : ℝ) 1 => (x : ℝ)) '' {x : Set.Icc (0 : ℝ) 1 | f x ≠ g x})).toReal

theorem main :
    (∀ f g : Set.Icc (0 : ℝ) 1 ≃ₜ Set.Icc (0 : ℝ) 1, 0 ≤ d f g) ∧
    (∀ f g : Set.Icc (0 : ℝ) 1 ≃ₜ Set.Icc (0 : ℝ) 1, d f g = 0 ↔ f = g) ∧
    (∀ f g : Set.Icc (0 : ℝ) 1 ≃ₜ Set.Icc (0 : ℝ) 1, d f g = d g f) ∧
    (∀ f g h : Set.Icc (0 : ℝ) 1 ≃ₜ Set.Icc (0 : ℝ) 1, d f h ≤ d f g + d g h) := by
  sorry

end OMA.S_mo_240051
