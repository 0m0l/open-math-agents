import OMAStatements.S_mo_364707

-- Credit: @bigdegenenergy

namespace OMA.R_mo_364707_R1

open OMA.S_mo_364707 (mass IsPVectorOf)

/-- The classical case of two simple factors, with their generators in the
respective orthogonal subspaces. The mass of each simple vector is its Euclidean
norm, and the Gram matrix of the concatenated generators is block diagonal. -/
def H1 : Prop :=
  ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (S T : Submodule ℝ V), S ⟂ T →
    ∀ (p q : ℕ) (c d : ℝ) (v : Fin p → V) (w : Fin q → V),
      (∀ i, v i ∈ S) → (∀ j, w j ∈ T) →
      mass (p + q) ((c • ExteriorAlgebra.ιMulti ℝ p v) * (d • ExteriorAlgebra.ιMulti ℝ q w)) =
        mass p (c • ExteriorAlgebra.ιMulti ℝ p v) * mass q (d • ExteriorAlgebra.ιMulti ℝ q w)

/-- The remaining cases after extracting the two-simple-factor case. The mixed
cases are classically known; this remainder also contains the case of two
nonsimple factors, which the reduction does not resolve. -/
def H2 : Prop :=
  ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (S T : Submodule ℝ V), S ⟂ T →
    ∀ (p q : ℕ) (ξ η : ExteriorAlgebra ℝ V),
      IsPVectorOf S p ξ → IsPVectorOf T q η →
      ¬ ((∃ (c : ℝ) (v : Fin p → V), (∀ i, v i ∈ S) ∧
          ξ = c • ExteriorAlgebra.ιMulti ℝ p v) ∧
        (∃ (d : ℝ) (w : Fin q → V), (∀ j, w j ∈ T) ∧
          η = d • ExteriorAlgebra.ιMulti ℝ q w)) →
      mass (p + q) (ξ * η) = mass p ξ * mass q η

theorem main : H1 → H2 → type_of% @OMA.S_mo_364707.main := by
  classical
  intro hSimple hRest V _ _ _ S T hST p q ξ η hξ hη
  by_cases h : (∃ (c : ℝ) (v : Fin p → V), (∀ i, v i ∈ S) ∧
        ξ = c • ExteriorAlgebra.ιMulti ℝ p v) ∧
      (∃ (d : ℝ) (w : Fin q → V), (∀ j, w j ∈ T) ∧
        η = d • ExteriorAlgebra.ιMulti ℝ q w)
  · obtain ⟨⟨c, v, hv, rfl⟩, ⟨d, w, hw, rfl⟩⟩ := h
    exact hSimple V S T hST p q c d v w hv hw
  · exact hRest V S T hST p q ξ η hξ hη h

end OMA.R_mo_364707_R1
