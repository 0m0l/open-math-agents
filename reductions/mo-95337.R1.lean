import OMAStatements.S_mo_95337

-- Credit: @bigdegenenergy

namespace OMA.R_mo_95337_R1

open OMA.S_mo_95337

/-- A linear inducing character on an abelian subgroup already gives a monomial-group witness.
    No monomiality assumption on the ambient group is needed for this case. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (H : Subgroup G),
    (∀ a b : H, a * b = b * a) →
    ∀ (V : FDRep ℂ G), CategoryTheory.Simple V →
      ∀ (θ : H →* ℂˣ),
        (∀ g : G, inducedClassFun H (fun h => (θ h : ℂ)) g = V.character g) →
        ∃ K : Subgroup G, IsMGroup K ∧ ∃ η : K →* ℂˣ, ∀ g : G,
          inducedClassFun K (fun k => (η k : ℂ)) g = V.character g

/-- The remaining case: no abelian subgroup carries a linear character inducing this character. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] [Finite G], IsMGroup G →
    ∀ (V : FDRep ℂ G), CategoryTheory.Simple V →
      (¬ ∃ H : Subgroup G, (∀ a b : H, a * b = b * a) ∧
        ∃ θ : H →* ℂˣ, ∀ g : G,
          inducedClassFun H (fun h => (θ h : ℂ)) g = V.character g) →
      ∃ K : Subgroup G, IsMGroup K ∧ ∃ θ : K →* ℂˣ, ∀ g : G,
        inducedClassFun K (fun k => (θ k : ℂ)) g = V.character g

theorem main : H1 → H2 → type_of% @OMA.S_mo_95337.main := by
  classical
  intro h₁ h₂ G _ _ hG V hV
  by_cases h : ∃ H : Subgroup G, (∀ a b : H, a * b = b * a) ∧
      ∃ θ : H →* ℂˣ, ∀ g : G,
        inducedClassFun H (fun x => (θ x : ℂ)) g = V.character g
  · obtain ⟨H, hcomm, θ, hind⟩ := h
    exact h₁ G H hcomm V hV θ hind
  · exact h₂ G hG V hV h

end OMA.R_mo_95337_R1
