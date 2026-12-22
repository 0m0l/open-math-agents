import Mathlib

namespace OMA.S_mo_122362

/--
Method of characteristics for a first-order linear homogeneous PDE `Xf = 0`:
along an integral curve `x` of the vector field `a` (`x'(t) = a(x(t))`), a
differentiable function `f` is constant along `x` if and only if its directional
derivative `f'(x(t))(a(x(t)))` vanishes for all `t`.
-/
theorem main :
    ∀ (n : ℕ) (a : (Fin n → ℝ) → (Fin n → ℝ)) (x : ℝ → (Fin n → ℝ))
      (f : (Fin n → ℝ) → ℝ) (f' : (Fin n → ℝ) → (Fin n → ℝ) →L[ℝ] ℝ),
      (∀ t : ℝ, HasDerivAt x (a (x t)) t) →
      (∀ p : Fin n → ℝ, HasFDerivAt f (f' p) p) →
      ((∀ t : ℝ, f (x t) = f (x 0)) ↔ (∀ t : ℝ, f' (x t) (a (x t)) = 0)) := by
  sorry

end OMA.S_mo_122362
