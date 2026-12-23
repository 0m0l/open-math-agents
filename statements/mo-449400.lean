import Mathlib

/-!
# What can be possible conditions for the solution of an autonomous ODE to be conservative with respect to the initial data?

Source: https://mathoverflow.net/questions/449400
Credit: @marcusbuffett

Coordinate separability of the vector field is sufficient. Uniqueness
makes each coordinate of the flow depend on just the corresponding
initial coordinate. Integrating those scalar functions gives a potential
for the flow as a vector field on the space of initial data.
-/

namespace OMA.S_mo_449400

open Set ContinuousLinearMap

def Solves {n : ℕ} (F : (Fin n → ℝ) → (Fin n → ℝ))
    (x : Fin n → ℝ) (u : ℝ → (Fin n → ℝ)) : Prop :=
  u 0 = x ∧ ∀ t ≥ 0, HasDerivWithinAt u (F (u t)) (Ici 0) t

theorem main :
    ∀ (n : ℕ) (F : (Fin n → ℝ) → (Fin n → ℝ))
      (y : ℝ → (Fin n → ℝ) → (Fin n → ℝ)),
      (∀ x, Solves F x (fun t => y t x)) →
      (∀ x u, Solves F x u → ∀ t ≥ 0, u t = y t x) →
      (∀ t ≥ 0, Continuous (y t)) →
      (∀ i x z, x i = z i → F x i = F z i) →
      ∀ t ≥ 0, ∃ U : (Fin n → ℝ) → ℝ, ∀ x,
        HasFDerivAt U (∑ i, y t x i • (proj i : (Fin n → ℝ) →L[ℝ] ℝ)) x := by
  sorry

end OMA.S_mo_449400
