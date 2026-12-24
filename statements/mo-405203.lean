import Mathlib

/-!
The initial point in the optics equation is singular. The equation for
the reciprocal is imposed on the punctured interval and the initial
conditions on the original unknown at zero. We give variation of
parameters for a general linear fundamental pair, then treat the
author's explicit example with a regular first order initial-value
system and an error bound on any fixed interval where the proposed
leading denominator stays positive. The free coefficient specifies
different local solutions with the same slope.

Source: https://mathoverflow.net/questions/405203
Credit: @dzako.
-/

namespace OMA.S_mo_405203

noncomputable section

def h₀ (x : ℝ) := Real.cos x + x*Real.sin x
def h₁ (x : ℝ) := Real.sin x - x*Real.cos x
def den (x : ℝ) (z : ℝ×ℝ) := h₀ x*z.1+h₁ x*z.2
def reg (ε x : ℝ) (z : ℝ×ℝ) : ℝ×ℝ :=
  (-ε^2*h₁ x/den x z, ε^2*h₀ x/den x z)
def approx (ε k x : ℝ) := ε*x/den x (1,k)
def branch (ε : ℝ) (z : ℝ → ℝ×ℝ) (x : ℝ) := ε*x/den x (z x)

def Solves (ε R : ℝ) (y : ℝ → ℝ) : Prop :=
  y 0 = 0 ∧ HasDerivAt y ε 0 ∧
  ∀ x, |x| < R → x ≠ 0 → y x ≠ 0 ∧
    -y x * deriv (deriv (fun s ↦ 1/y s)) x + y x^2 = 1-2/x^2

theorem main :
    (∀ (J : Set ℝ), IsOpen J → ∀ (f u v u' v' a b : ℝ → ℝ) (W : ℝ), W ≠ 0 →
      (∀ x ∈ J, HasDerivAt u (u' x) x ∧ HasDerivAt v (v' x) x ∧
        HasDerivAt u' (-f x*u x) x ∧ HasDerivAt v' (-f x*v x) x ∧
        u x*v' x-u' x*v x = W) →
      let P := fun x ↦ a x*u x+b x*v x
      (∀ x ∈ J, P x ≠ 0 ∧ HasDerivAt a (-v x/(W*P x)) x ∧
        HasDerivAt b (u x/(W*P x)) x) →
      ∀ x ∈ J, -(1/P x)*deriv (deriv P) x+(1/P x)^2 = f x) ∧
    (∀ (ε k R m : ℝ), 0 < ε → 0 < R → 0 < m →
      (∀ x, |x| ≤ R → m ≤ den x (1,k)) →
      8*ε^2*(1+R)^2*R ≤ m^2 →
      ∃ z : ℝ → ℝ×ℝ, z 0 = (1,k) ∧
        (∀ x, |x| < R → HasDerivAt z (reg ε x (z x)) x) ∧
        Solves ε R (branch ε z) ∧
        (∀ x, |x| ≤ R → m/2 ≤ den x (z x) ∧
          |branch ε z x - approx ε k x| ≤
            8*ε^3*(1+R)^2*|x|^2/m^3)) ∧
    (∀ (ε : ℝ), 0 < ε → ∃ (R : ℝ) (Y : ℝ → ℝ → ℝ), 0 < R ∧
      (∀ k ∈ Set.Icc (0:ℝ) 1, Solves ε R (Y k)) ∧
      (∀ k ∈ Set.Icc (0:ℝ) 1, ∀ j ∈ Set.Icc (0:ℝ) 1,
        (∀ᶠ x in nhds 0, Y k x = Y j x) → k=j)) := by
  sorry

end

end OMA.S_mo_405203
