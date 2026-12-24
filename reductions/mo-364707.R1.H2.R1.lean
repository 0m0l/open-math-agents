import OMAReductions.R_mo_364707_R1

namespace OMA.R_mo_364707_R1_H2_R1

open OMA.S_mo_364707 (mass IsPVectorOf)

/-- Mixed case: exactly one of `ξ`, `η` is simple. -/
def H1 : Prop :=
  ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (S T : Submodule ℝ V), S ⟂ T →
    ∀ (p q : ℕ) (ξ η : ExteriorAlgebra ℝ V),
      IsPVectorOf S p ξ → IsPVectorOf T q η →
      ((∃ (c : ℝ) (v : Fin p → V), (∀ i, v i ∈ S) ∧
          ξ = c • ExteriorAlgebra.ιMulti ℝ p v) ∨
        (∃ (d : ℝ) (w : Fin q → V), (∀ j, w j ∈ T) ∧
          η = d • ExteriorAlgebra.ιMulti ℝ q w)) →
      ¬ ((∃ (c : ℝ) (v : Fin p → V), (∀ i, v i ∈ S) ∧
          ξ = c • ExteriorAlgebra.ιMulti ℝ p v) ∧
        (∃ (d : ℝ) (w : Fin q → V), (∀ j, w j ∈ T) ∧
          η = d • ExteriorAlgebra.ιMulti ℝ q w)) →
      mass (p + q) (ξ * η) = mass p ξ * mass q η

/-- Both factors are nonsimple. -/
def H2 : Prop :=
  ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (S T : Submodule ℝ V), S ⟂ T →
    ∀ (p q : ℕ) (ξ η : ExteriorAlgebra ℝ V),
      IsPVectorOf S p ξ → IsPVectorOf T q η →
      (¬ ∃ (c : ℝ) (v : Fin p → V), (∀ i, v i ∈ S) ∧
          ξ = c • ExteriorAlgebra.ιMulti ℝ p v) →
      (¬ ∃ (d : ℝ) (w : Fin q → V), (∀ j, w j ∈ T) ∧
          η = d • ExteriorAlgebra.ιMulti ℝ q w) →
      mass (p + q) (ξ * η) = mass p ξ * mass q η

theorem main : H1 → H2 → OMA.R_mo_364707_R1.H2 := by
  intro h1 h2 V _ _ _ S T hST p q ξ η hξ hη hnotboth
  by_cases hs : ∃ (c : ℝ) (v : Fin p → V), (∀ i, v i ∈ S) ∧
      ξ = c • ExteriorAlgebra.ιMulti ℝ p v
  · exact h1 V S T hST p q ξ η hξ hη (Or.inl hs) hnotboth
  · by_cases ht : ∃ (d : ℝ) (w : Fin q → V), (∀ j, w j ∈ T) ∧
        η = d • ExteriorAlgebra.ιMulti ℝ q w
    · exact h1 V S T hST p q ξ η hξ hη (Or.inr ht) hnotboth
    · exact h2 V S T hST p q ξ η hξ hη hs ht

end OMA.R_mo_364707_R1_H2_R1
