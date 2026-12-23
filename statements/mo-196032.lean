import Mathlib

/-! # Infinitesimal Generator of Billiard Flow
https://mathoverflow.net/questions/196032 -/
namespace OMA.S_mo_196032

abbrev Base := Set.Icc (0 : ℝ) 1
abbrev Phase := Base × Bool

/-- Time one half of interval billiards, on right-moving rays away from an endpoint hit at the observation time. True denotes positive unit covelocity. -/
def FollowsBilliard (S : Phase → Phase) : Prop :=
  ∀ x : Base, ((x : ℝ) < 1/2 → ((S (x,true)).1 : ℝ) = x.val + 1/2 ∧ (S (x,true)).2 = true) ∧
    (1/2 < (x : ℝ) → ((S (x,true)).1 : ℝ) = 2 - (x.val + 1/2) ∧ (S (x,true)).2 = false)

/-- Necessary time-slice for the proposed operator group on all continuous functions, even for the Euclidean unit interval. -/
theorem main : ∃ S : Phase → Phase, FollowsBilliard S ∧ ∀ u : C(Phase, ℝ), Continuous (fun z => u (S z)) := by sorry
end OMA.S_mo_196032
