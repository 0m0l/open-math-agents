import Mathlib

/-!
# The shifted sech² soliton of the KdV equation, as printed

Source: https://arxiv.org/abs/2412.03929, Section KdV equation, Theorem with equation (KdV-s)
(Wanli Cheng, "KdV Equation for Theta Functions on Non-commutative Tori").

The paper takes the KdV equation in the form u_t = -6 u u_x - u_xxx for u(x, t) on ℝ², and its
Theorem states that for c > 0 and any constant x₀ the functions
u(x, t) = (1/2) c sech²((1/2) √c (x - c t) + x₀) - (1/6) c
are (soliton) solutions. Stated here as printed: for every c > 0, every x₀ and every point
(x, t), u_t = -6 u u_x - u_xxx, with sech = 1 / cosh, u_t and u_x the partial derivatives
(`deriv` in one variable with the other fixed) and u_xxx the third derivative in x
(`iteratedDeriv 3`).

Credit: @yhay81

Not stated: the rest of the paper (theta functions on noncommutative tori).
-/

namespace OMA.S_arxiv_2412_03929

/-- u(x, t) = (c/2) sech²((√c/2)(x - c t) + x₀) - c/6. -/
noncomputable def u (c x₀ : ℝ) (x t : ℝ) : ℝ :=
  c / 2 * (1 / Real.cosh (Real.sqrt c / 2 * (x - c * t) + x₀)) ^ 2 - c / 6

theorem main : ∀ c x₀ : ℝ, 0 < c → ∀ x t : ℝ,
    deriv (fun s => u c x₀ x s) t =
      -6 * u c x₀ x t * deriv (fun y => u c x₀ y t) x -
        iteratedDeriv 3 (fun y => u c x₀ y t) x := by sorry

end OMA.S_arxiv_2412_03929
