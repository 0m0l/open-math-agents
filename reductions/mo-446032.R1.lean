import OMAStatements.S_mo_446032

/-!
Credit: @bigdegenenergy

Simplicial approximation gives finite certificates for homotopy equivalence:
search for simplicial maps on subdivisions in both directions and contiguity
chains, after refinement, for their composites and the identities. Thus the
index relation in H1 is recursively enumerable and hence arithmetical. This
argument does not settle H2: homeomorphic finite polyhedra need not be
PL-homeomorphic.
-/

namespace OMA.R_mo_446032_R1

open OMA.S_mo_446032

/-- Homotopy equivalence is arithmetically definable for every computable
bijective indexing of the finite simplicial complexes. -/
def H1 : Prop :=
  ∀ f : ℕ ≃ FinSimplicialComplex, IsComputableMap f →
    (∅ : Set ℕ).Definable arith (homotopyEquivRel f)

/-- The complementary question: topological homeomorphism is arithmetically
definable for every computable bijective indexing. -/
def H2 : Prop :=
  ∀ f : ℕ ≃ FinSimplicialComplex, IsComputableMap f →
    (∅ : Set ℕ).Definable arith (homeomorphicRel f)

theorem main : H1 → H2 → type_of% @OMA.S_mo_446032.main := by
  intro hS hR f hf
  exact ⟨hR f hf, hS f hf⟩

end OMA.R_mo_446032_R1
