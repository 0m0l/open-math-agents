import Mathlib

/-!
Source: https://math.stackexchange.com/questions/4226512
Scope: The equivalence requested in the post. Uses its displayed H and Phi; the Newman threshold is the infimum of parameters for which every complex zero is real.
-/

namespace OMA.S_mse_4226512

noncomputable section

open MeasureTheory

noncomputable def phi (u : ℝ) : ℝ :=
  ∑' k : ℕ,
    let n : ℝ := k+1
    (2*Real.pi^2*n^4*Real.exp (9*u) - 3*Real.pi*n^2*Real.exp (5*u)) *
      Real.exp (-Real.pi*n^2*Real.exp (4*u))

noncomputable def H (t : ℝ) (z : ℂ) : ℂ :=
  ∫ u in Set.Ioi (0:ℝ),
    ((Real.exp (t*u^2) * phi u : ℝ) : ℂ) * Complex.cos (z*(u:ℂ))

def realZeros (t : ℝ) : Prop :=
  ∀ z : ℂ, H t z = 0 → z.im = 0

noncomputable def newmanConstant : ℝ := sInf {t : ℝ | realZeros t}

theorem main : RiemannHypothesis ↔ newmanConstant ≤ 0 := by
  sorry

end

end OMA.S_mse_4226512
