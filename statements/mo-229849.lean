import Mathlib

/-!
# Straightening six analytic arcs in the closed unit disk

Source: https://mathoverflow.net/questions/229849/pizza-lemma-topology
Michael Beeson, MathOverflow (2016), CC BY-SA.
Credit: @EHRobinson

We take an analytic arc in the usual regular embedded sense, label the arcs
in counterclockwise tangent order, and allow tangency at the outer endpoint.
Only the forward homeomorphism is required to be twice continuously
differentiable, up to the boundary. A final rotation of the target disk
allows its first radius to be the positive real radius.
-/

namespace OMA.S_mo_229849

abbrev Disk := Metric.closedBall (0 : ℂ) 1

noncomputable def direction (i : Fin 6) : ℂ :=
  Complex.exp (((i.val : ℝ) * Real.pi / 3 : ℝ) * Complex.I)

def Arc (a : ℝ → ℂ) : Prop :=
  AnalyticOnNhd ℝ a (Set.Icc 0 1) ∧ Set.InjOn a (Set.Icc 0 1) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, deriv a t ≠ 0) ∧ a 0 = 0 ∧ ‖a 1‖ = 1 ∧
    ∀ t ∈ Set.Ioo (0 : ℝ) 1, ‖a t‖ < 1

/-- One common rotation aligns the six positive initial tangent rays
with the sixth roots of unity. -/
def Pizza (a : Fin 6 → ℝ → ℂ) : Prop :=
  (∀ i, Arc (a i)) ∧
    (∀ i j, i ≠ j → Disjoint (a i '' Set.Ioc 0 1) (a j '' Set.Ioc 0 1)) ∧
    ∃ u : ℂ, ‖u‖ = 1 ∧ ∀ i, ∃ c : ℝ, 0 < c ∧
      deriv (a i) 0 = (c : ℂ) * u * direction i

theorem main :
    ∀ a : Fin 6 → ℝ → ℂ, Pizza a →
    ∃ (h : Disk ≃ₜ Disk) (F : ℂ → ℂ), ContDiffOn ℝ 2 F Disk ∧
      (∀ x : Disk, F x = (h x : ℂ)) ∧ F 0 = 0 ∧
      ∀ i, (F ∘ a i) '' Set.Icc 0 1 = segment ℝ 0 (direction i) := by
  sorry

end OMA.S_mo_229849
