import OMAStatements.S_mo_199122

-- Reduction mo-199122.R1 of Does the Approximation Property (AP) pass to quotients by amenable subgroups?
-- Credit: @EN1AK

namespace OMA.R_mo_199122_R1

open OMA.S_mo_199122

/-- The open quotient theorem for the approximation property. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] [Countable G] (N : Subgroup G) [N.Normal],
    HasApproximationProperty G → IsAmenable N → HasApproximationProperty (G ⧸ N)

/-- The approximation property is invariant under isomorphisms of discrete groups. -/
def H2 : Prop :=
  ∀ (G K : Type) [Group G] [Group K],
    G ≃* K → HasApproximationProperty G → HasApproximationProperty K

/-- Lafforgue-de la Salle: SL(3,Z) does not have the approximation property. -/
def H3 : Prop :=
  ¬HasApproximationProperty (Matrix.SpecialLinearGroup (Fin 3) ℤ)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_199122.main := by
  intro hQuotient hEquiv hSL
  refine ⟨hQuotient, ?_⟩
  intro G _ _ φ hφ hker hG
  apply hSL
  let e : (G ⧸ φ.ker) ≃* Matrix.SpecialLinearGroup (Fin 3) ℤ :=
    QuotientGroup.quotientKerEquivOfSurjective φ hφ
  exact hEquiv _ _ e (hQuotient G φ.ker hG hker)

end OMA.R_mo_199122_R1
