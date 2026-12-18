import Mathlib

/-!
# Is a linear vector field a geodesible vector field?
Source: https://mathoverflow.net/questions/409161

The question asks whether every nonsingular linear vector field on punctured
real space can have its trajectories made unparametrized geodesics by a
Riemannian metric. The answer is negative in real dimension four. On the real
vector space `ℂ × ℂ`, the field `(z, w) ↦ (I * z + w, I * w)` is invertible
but has no continuously differentiable one-form positive on the field whose exterior derivative
annihilates the field. This is the adapted-one-form criterion from the post:
a geodesibilizing metric would provide such a form as the metric dual of the
unit tangent field. The two displayed derivative terms compute its exterior
derivative in constant tangent coordinates. The page gives an argument for
contracting fields only.
-/

namespace OMA.S_mo_409161

abbrev Space := ℂ × ℂ

def punctured : Set Space := {0}ᶜ

noncomputable def field (x : Space) : Space :=
  (Complex.I * x.1 + x.2, Complex.I * x.2)

theorem main : Function.Bijective field ∧
    ¬ ∃ α : Space → Space →L[ℝ] ℝ,
      ContDiffOn ℝ 1 α punctured ∧
      (∀ x ∈ punctured, 0 < α x (field x)) ∧
      (∀ x ∈ punctured, ∀ v : Space,
        (fderiv ℝ α x (field x)) v = (fderiv ℝ α x v) (field x)) := by
  sorry

end OMA.S_mo_409161
