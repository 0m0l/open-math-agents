import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.InnerProductSpace.LinearPMap
import Mathlib.Analysis.Complex.Basic

/-!
# A transport equation with a sign-indefinite self-adjoint term

Source: https://mathoverflow.net/questions/467392 (Bazin).
Credit: @samuelkahessay

The question asks for a physical example. We use spinodal decomposition
of a binary mixture, as suggested by the phase-transition comment.
Gronski, Läuger and Laubner report observations in a polymer blend
(https://doi.org/10.1016/S0022-2860(96)09263-0). For the advective
Cahn–Hilliard model see Ó Náraigh and Thiffeault
(https://arxiv.org/abs/physics/0609258). These references supply the
physical context. The statement concerns the operator in the model.

Use constant drift c in a periodic direction, equivalently a translating
frame. Linearize the equation
  u_t + c u_x = ∂ₓ²(u³ − 2u − u_xx)
about the homogeneous state u = 0, in units with period 2π. Thus
  u_t + c u_x + (∂ₓ⁴ + 2∂ₓ²)u = 0.
In the Fourier representation on ℓ²(ℤ), the equation for mode k is
  u'_k + (i c k + k⁴ − 2 k²) u_k = 0.

For every nonzero drift, ask whether this spatial operator is non-self-
adjoint and splits on its full domain as skew-adjoint transport plus a
self-adjoint operator taking both signs. A negative direction of the full
operator also rules out *any* decomposition into a skew term and a
nonnegative term on that domain. Adjoint below is the Hilbert-space
graph adjoint, not merely a formal transpose on individual modes.
-/

namespace OMA.S_mo_467392

noncomputable section

abbrev H := lp (fun _ : ℤ => ℂ) 2

/-- The maximal graph: both the input and the diagonal product must be in ℓ². -/
def diagonal (a : ℤ → ℂ) : Submodule ℂ (H × H) where
  carrier := {z | ∀ k, z.2 k = a k * z.1 k}
  zero_mem' := by intro k; change (0 : ℂ) = a k * 0; simp
  add_mem' := by
    intro x y hx hy k
    change x.2 k + y.2 k = a k * (x.1 k + y.1 k)
    rw [hx k, hy k, mul_add]
  smul_mem' := by
    intro c x hx k
    change c * x.2 k = a k * (c * x.1 k)
    rw [hx k, mul_left_comm]

def drift (c : ℝ) (k : ℤ) : ℂ := Complex.I * ((c * (k : ℝ) : ℝ) : ℂ)

def spinodal (k : ℤ) : ℂ := (((k : ℝ) ^ 4 - 2 * (k : ℝ) ^ 2 : ℝ) : ℂ)

def spatial (c : ℝ) : ℤ → ℂ := drift c + spinodal

theorem main : ∀ c : ℝ, c ≠ 0 →
    (diagonal (drift c)).adjoint = diagonal (-drift c) ∧
    (diagonal spinodal).adjoint = diagonal spinodal ∧
    (diagonal (spatial c)).adjoint ≠ diagonal (spatial c) ∧
    (∀ x y : H, (x, y) ∈ diagonal (spatial c) ↔
      ∃ v w : H, (x, v) ∈ diagonal (drift c) ∧ (x, w) ∈ diagonal spinodal ∧ y = v + w) ∧
    (∃ x y : H, (x, y) ∈ diagonal spinodal ∧ (inner ℂ x y).re < 0) ∧
    (∃ x y : H, (x, y) ∈ diagonal spinodal ∧ 0 < (inner ℂ x y).re) ∧
    (∃ x y : H, (x, y) ∈ diagonal (spatial c) ∧
      ¬ ∃ v w : H, y = v + w ∧ (inner ℂ x v).re = 0 ∧ 0 ≤ (inner ℂ x w).re) := by
  sorry

end
end OMA.S_mo_467392
