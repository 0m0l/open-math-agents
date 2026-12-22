import Mathlib

/-!
# A T1 space with a countable network but no countable Borel network
Source: https://mathoverflow.net/questions/320472
The asker wants a topological space X that has a countable network (a countable family
of sets such that every open neighbourhood of every point contains a member containing the
point) but no countable network consisting of Borel sets.  The claim below: there is a T1
space with a countable network but with no countable Borel network (the real line with the
cofinite topology).  Here Borel means measurable for the Borel sigma-algebra of the space.
-/

namespace OMA.S_mo_320472

theorem main :
    ∃ (X : Type) (_ : TopologicalSpace X), T1Space X ∧
      (∃ 𝒩 : Set (Set X), 𝒩.Countable ∧
        ∀ U : Set X, IsOpen U → ∀ x ∈ U, ∃ N ∈ 𝒩, x ∈ N ∧ N ⊆ U) ∧
      ¬ ∃ 𝒩 : Set (Set X), 𝒩.Countable ∧ (∀ N ∈ 𝒩, @MeasurableSet X (borel X) N) ∧
        ∀ U : Set X, IsOpen U → ∀ x ∈ U, ∃ N ∈ 𝒩, x ∈ N ∧ N ⊆ U := by
  sorry

end OMA.S_mo_320472
