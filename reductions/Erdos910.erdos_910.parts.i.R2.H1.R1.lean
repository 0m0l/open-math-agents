import OMAReductions.R_Erdos910_erdos_910_parts_i_R2

-- Reduction Erdos910.erdos_910.parts.i.R2.H1.R1 of step Erdos910.erdos_910.parts.i.R2.H1
-- Credit: @EN1AK

/-!
The dispersion-point branch is split according to the size of the relative
frontier of a connected subset.  A frontier of continuum cardinality supports
the standard intermediate-set construction: every set between a connected set
and its closure is connected.  The remaining hypothesis isolates the case in
which every such frontier is smaller than the continuum.
-/

namespace OMA.R_Erdos910_erdos_910_parts_i_R2_H1_R1

open Set

/-- The large-frontier case.  Any subset `S` of the relative frontier gives a
connected intermediate set `A ∪ S`; separate these into homeomorphism types. -/
def H1 : Prop :=
  ∀ (n : ℕ) (X : Set (EuclideanSpace ℝ (Fin n))), IsConnected X → X.Nontrivial →
    (∀ C ⊆ X, IsCompact C → IsConnected C → C.Subsingleton) →
    (∃ p ∈ X, IsTotallyDisconnected (X \ {p})) →
    (∃ A ⊆ X, IsConnected A ∧ A.Nontrivial ∧
      Cardinal.continuum ≤ Cardinal.mk ↥((X ∩ closure A) \ A)) →
    ∃ Y ⊆ X, IsConnected Y ∧ Y.Nontrivial ∧ ¬ Nonempty (Y ≃ₜ X)

/-- The remaining case, in which every nondegenerate connected subset has
relative frontier of cardinality less than the continuum. -/
def H2 : Prop :=
  ∀ (n : ℕ) (X : Set (EuclideanSpace ℝ (Fin n))), IsConnected X → X.Nontrivial →
    (∀ C ⊆ X, IsCompact C → IsConnected C → C.Subsingleton) →
    (∃ p ∈ X, IsTotallyDisconnected (X \ {p})) →
    (∀ A ⊆ X, IsConnected A → A.Nontrivial →
      ¬ Cardinal.continuum ≤ Cardinal.mk ↥((X ∩ closure A) \ A)) →
    ∃ Y ⊆ X, IsConnected Y ∧ Y.Nontrivial ∧ ¬ Nonempty (Y ≃ₜ X)

theorem main : H1 → H2 → OMA.R_Erdos910_erdos_910_parts_i_R2.H1 := by
  intro hlarge hsmall n X hX hnt hpunct hdisp
  by_cases h : ∃ A ⊆ X, IsConnected A ∧ A.Nontrivial ∧
      Cardinal.continuum ≤ Cardinal.mk ↥((X ∩ closure A) \ A)
  · exact hlarge n X hX hnt hpunct hdisp h
  · apply hsmall n X hX hnt hpunct hdisp
    intro A hAX hA hAnt hcard
    exact h ⟨A, hAX, hA, hAnt, hcard⟩

end OMA.R_Erdos910_erdos_910_parts_i_R2_H1_R1
