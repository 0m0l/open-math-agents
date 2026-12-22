import Mathlib
/-! # A question for regularity of solutions to wave equation
https://mathoverflow.net/questions/379187

Counterexample on the smooth bounded domain (0,1), T=2. Use the one-dimensional
primitive realization of H¹: (c,v) represents the absolutely continuous
function c + ∫₀ˣ v with weak derivative v ∈ L². The product topology is the
Sobolev topology by FTC and Cauchy–Schwarz. Boundary values below evaluate
this spatial representative itself. The wave equation is tested in distributions.
We exclude even a solution continuous into H¹, without needing the extra
velocity and normal-trace regularity requirements.
-/
namespace OMA.S_mo_379187
open Set MeasureTheory
open scoped ContDiff
noncomputable section
abbrev D := Lp ℝ 2 (volume.restrict (Ioo (0:ℝ) 1))
abbrev H := ℝ × D
noncomputable def spatial (u : H) (x : ℝ) : ℝ := u.1 + ∫ y in (0:ℝ)..x, u.2 y
noncomputable def datum (t : ℝ) : ℝ × ℝ := (if t < 1 then 0 else 1, 0)
def Wave (u : ℝ → H) : Prop := ∀ φ : ℝ × ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
  tsupport φ ⊆ (Ioo 0 2 ×ˢ Ioo 0 1) →
  (∫ t in Ioo (0:ℝ) 2, ∫ x in Ioo (0:ℝ) 1, spatial (u t) x *
    (deriv (deriv (fun s => φ (s,x))) t - deriv (deriv (fun y => φ (t,y))) x)) = 0
theorem main : MemLp datum ⊤ (volume.restrict (Ioo (0:ℝ) 2)) ∧
  ¬ ∃ u : ℝ → H, ContinuousOn u (Ioo 0 2) ∧ Wave u ∧
    (fun t => (spatial (u t) 0, spatial (u t) 1)) =ᵐ[volume.restrict (Ioo 0 2)] datum := by sorry
end
end OMA.S_mo_379187
