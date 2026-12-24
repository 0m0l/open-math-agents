import Mathlib

/-!
# Homeomorphism but not Smooth homeomorphism counterexample

Source: https://mathoverflow.net/questions/490806
Credit: @yhay81

The question asks for examples of homeomorphic closed connected smooth manifolds
that admit no smooth homeomorphism between them, and general obstructions to
smooth homeomorphisms. In its observations section, the question states the
example of a smooth homeomorphism that is not a diffeomorphism: the map
`ℝ → ℝ`, `x ↦ x ^ 3`.

This statement formalizes that observation directly: there exists a homeomorphism
`f : Homeomorph ℝ ℝ` with `f x = x ^ 3` for all `x : ℝ` such that `f` is smooth
(`ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f`), while its inverse `f.symm` is not
differentiable on `ℝ` (and in particular not smooth, so `f` is not a
diffeomorphism).

Not stated here: the existence of closed connected smooth manifolds that are
homeomorphic but admit no smooth homeomorphism (such as the six-dimensional
example cited in the answer), general obstructions, or the remark on exotic
spheres.
-/

namespace OMA.S_mo_490806

theorem main :
    ∃ f : Homeomorph ℝ ℝ,
      (∀ x : ℝ, f x = x ^ 3) ∧
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f ∧
      ¬ Differentiable ℝ f.symm := by
  sorry

end OMA.S_mo_490806
