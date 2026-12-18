import Mathlib

/-! # Is there a co-Stokes theorem? (with the codifferential)

Source: https://mathoverflow.net/questions/444174

We test the proposed universal identity on positively oriented Euclidean
intervals. In the unit coframe `dx`, a one-form is represented by its smooth
coefficient `f`. Its formal-adjoint codifferential is `-f'`, its Hodge star
is `f`, and the induced boundary orientation counts the right endpoint
positively and the left endpoint negatively. A disproof on this class is a
counterexample to the manifold identity.
-/
namespace OMA.S_mo_444174

open scoped ContDiff

theorem main : ∀ (a b : ℝ), a < b → ∀ f : ℝ → ℝ, ContDiff ℝ ∞ f →
    (∫ x in a..b, -deriv f x) = f b - f a := by sorry

end OMA.S_mo_444174
