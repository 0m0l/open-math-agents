import Mathlib

/-! # Decay of solutions to the expanding wave equation
Source: https://mathoverflow.net/questions/406523

The conjectured late-time estimate on Euclidean space, in the requested case
of three spatial dimensions and p = 2/3. Only the positive-time restriction
of the field is used. The spatial norm is the Lebesgue essential supremum.
-/
namespace OMA.S_mo_406523
open MeasureTheory
abbrev Space := Fin 3 → ℝ
noncomputable def dt (f : ℝ × Space → ℝ) (t : ℝ) (x : Space) : ℝ :=
  deriv (fun s => f (s,x)) t
noncomputable def lap (f : ℝ × Space → ℝ) (t : ℝ) (x : Space) : ℝ :=
  ∑ i : Fin 3, deriv (fun s => deriv (fun r => f (t, Function.update x i r)) s) (x i)

theorem main : ∀ f : ℝ × Space → ℝ, ContDiffOn ℝ ⊤ f {z | 0 < z.1} →
    (∀ t : ℝ, 0 < t → ∀ x : Space,
      deriv (fun s => dt f s x) t + (2 / t) * dt f t x - t ^ (-4/3 : ℝ) * lap f t x = 0) →
    ∃ C : ℝ, 0 ≤ C ∧ ∃ T : ℝ, 0 < T ∧ ∀ t ≥ T,
      eLpNormEssSup (dt f t) volume ≤ ENNReal.ofReal (C * t ^ (-4/3 : ℝ)) := by sorry
end OMA.S_mo_406523
