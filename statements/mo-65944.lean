import Mathlib

/-!
https://mathoverflow.net/questions/65944

Stein and Shakarchi ask whether the vanishing of the integral of a continuous
function over every translate and positive dilate of one fixed toy contour
implies holomorphy on the plane. Parametrize the closed contour on the unit
interval. Piecewise smooth contours can be parametrized with zero speed at the
joins, giving a continuously differentiable parametrization. We use the precise
geometric property needed of the contour: the integral of its imaginary
coordinate against dz is nonzero. By Green's formula its real part is minus
the signed area, and its imaginary part is zero on a closed contour. This
includes every toy contour enclosing positive area, including circles.
The hypothesis cannot be dropped. If this moment vanishes, the conjugate
function z ↦ conj z passes every test, because each test integral is the
square of the dilation factor times a multiple of the moment, yet the
conjugate function is not holomorphic.
The integral test drops the nonzero constant dilation factor from the tangent.
There is a mollification proof sketch in a comment and no posted answer.
Credit: @mjkang-estrella
-/

namespace OMA.S_mo_65944

noncomputable def contourTest (γ f : ℝ → ℂ) : ℂ :=
  ∫ t in (0:ℝ)..1, f t * deriv γ t

theorem main : ∀ (γ : ℝ → ℂ), ContDiff ℝ 1 γ → γ 0 = γ 1 →
    contourTest γ (fun t => ((γ t).im : ℂ)) ≠ 0 →
    ∀ (f : ℂ → ℂ), Continuous f →
    (∀ (z : ℂ) (r : ℝ), 0 < r →
      contourTest γ (fun t => f (z + r • γ t)) = 0) →
    Differentiable ℂ f := by sorry

end OMA.S_mo_65944
