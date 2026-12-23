import Mathlib

/-!
# Critical-line zero proportions of the Riemann xi function and its derivative

Source: https://mathoverflow.net/questions/515310 (Pierre-Aubry Simon).
Credit: @deepqntm

We state the endpoint question from the post as the implication from unit critical-line
proportion for `ξ′` to unit critical-line proportion for `ξ`. The entire Riemann xi
function is obtained from the regularized completed zeta `completedRiemannZeta₀`. The
additive constant comes from cancelling the two poles of the completed zeta.

Each zero is counted once, using the cardinality of the zero sets displayed in the post.
The height interval has strict endpoints, `T` is real, and the critical line has real part
one half. For finite, eventually nonempty zero sets, unit liminf of the ratio is equivalent
to the eventual lower bound `1 - ε` on the ratio for every positive `ε`. We include the
finiteness and nonemptiness in the predicate and state the bound by cross multiplication.
-/

namespace OMA.S_mo_515310

open Filter

noncomputable def xi (s : ℂ) : ℂ :=
  (s * (s - 1) * completedRiemannZeta₀ s + 1) / 2

def zerosBelow (f : ℂ → ℂ) (T : ℝ) : Set ℂ :=
  {z | f z = 0 ∧ 0 < z.im ∧ z.im < T}

def HasFullCriticalLineProportion (f : ℂ → ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop,
    let Z := zerosBelow f T
    Z.Finite ∧ Z.Nonempty ∧
      (1 - ε) * (Z.ncard : ℝ) ≤ ({z ∈ Z | z.re = (1 / 2 : ℝ)}.ncard : ℝ)

theorem main :
    HasFullCriticalLineProportion (deriv xi) → HasFullCriticalLineProportion xi := by
  sorry

end OMA.S_mo_515310
