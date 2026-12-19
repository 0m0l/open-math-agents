import Mathlib

/-!
# Classes of (non-continuous) functions with the fixed point property

Source: https://mathoverflow.net/questions/135946
Credit: @yhay81

The question asks for classes `𝒞` of possibly discontinuous functions such that every `f ∈ 𝒞`
mapping a convex body `K ⊂ ℝ^d` into itself has a fixed point. As motivation it notes that for
`d = 1` one asks for extensions of the intermediate value property, the first being Darboux's
theorem that derivatives have the intermediate value property.

Stated here: the resulting one-dimensional instance, that the class of derivatives has the fixed
point property on `K = [0,1]`: if `f` is differentiable on `[0,1]` (one-sided at the endpoints)
and its derivative `g` maps `[0,1]` into `[0,1]`, then `g` has a fixed point in `[0,1]`.

Not stated here: higher-dimensional classes, the results of Elekes and Brezis mentioned in the
question, and the classes suggested in the comments (monotone maps on complete lattices, conjugates
of continuous maps).
-/

namespace OMA.S_mo_135946

/-- A derivative mapping `[0,1]` into itself has a fixed point. -/
theorem main :
    ∀ f g : ℝ → ℝ, (∀ x ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt f (g x) (Set.Icc 0 1) x) →
      (∀ x ∈ Set.Icc (0 : ℝ) 1, g x ∈ Set.Icc (0 : ℝ) 1) →
      ∃ x ∈ Set.Icc (0 : ℝ) 1, g x = x := by
  sorry

end OMA.S_mo_135946
