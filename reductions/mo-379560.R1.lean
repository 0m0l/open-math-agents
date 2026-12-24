import OMAStatements.S_mo_379560

namespace OMA.R_mo_379560_R1

open OMA.S_mo_379560 Set Metric
open scoped InnerProductSpace

/-- Cage bodies whose width in every direction is at least 199/200 of the diameter. -/
def H1 : Prop :=
  ∀ K : Set Space, IsCompact K → Convex ℝ K → (interior K).Nonempty →
    (∀ u : Space, ‖u‖ = 1 → (199 / 200) * diam K ≤
      sSup ((fun p : Space => ⟪u, p⟫_ℝ) '' K) - sInf ((fun p : Space => ⟪u, p⟫_ℝ) '' K)) →
    ∃ v : Fin 4 → Space, AffineIndependent ℝ v ∧ Disjoint (bars v) (interior K) ∧
      ∀ F : C(Time × Space, Space), IsRigidMotion F →
        (∀ t : Time, (((fun x : Space => F (t, x)) '' K) ∩ convexHull ℝ (range v)).Nonempty) ∨
        (∃ t : Time, (bars v ∩ interior ((fun x : Space => F (t, x)) '' K)).Nonempty)

/-- Cage bodies that have a direction strictly narrower than the proved threshold. -/
def H2 : Prop :=
  ∀ K : Set Space, IsCompact K → Convex ℝ K → (interior K).Nonempty →
    (∃ u : Space, ‖u‖ = 1 ∧
      sSup ((fun p : Space => ⟪u, p⟫_ℝ) '' K) - sInf ((fun p : Space => ⟪u, p⟫_ℝ) '' K) <
        (199 / 200) * diam K) →
    ∃ v : Fin 4 → Space, AffineIndependent ℝ v ∧ Disjoint (bars v) (interior K) ∧
      ∀ F : C(Time × Space, Space), IsRigidMotion F →
        (∀ t : Time, (((fun x : Space => F (t, x)) '' K) ∩ convexHull ℝ (range v)).Nonempty) ∨
        (∃ t : Time, (bars v ∩ interior ((fun x : Space => F (t, x)) '' K)).Nonempty)

theorem main : H1 → H2 → type_of% @OMA.S_mo_379560.main := by
  classical
  intro wideCase narrowCase K convex compact full
  by_cases wide : ∀ u : Space, ‖u‖ = 1 → (199 / 200) * diam K ≤
    sSup ((fun p : Space => ⟪u, p⟫_ℝ) '' K) - sInf ((fun p : Space => ⟪u, p⟫_ℝ) '' K)
  · exact wideCase K compact convex full wide
  · push_neg at wide
    exact narrowCase K compact convex full wide

end OMA.R_mo_379560_R1
