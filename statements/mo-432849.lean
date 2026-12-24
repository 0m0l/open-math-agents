import Mathlib
/-! # Galois representations with semisimple residue representation
https://mathoverflow.net/questions/432849

Uniformizer-square obstruction to the proposed finite-extension lift. We even allow
arbitrary reduced actions and any integral domain with a prime element. -/
namespace OMA.S_mo_432849
abbrev Resid (R : Type*) [CommRing R] (π : R) := R ⧸ Ideal.span {π ^ 2}
def Stable {A G V : Type*} [CommRing A] [Group G] [AddCommGroup V] [Module A V]
    (ρ : Representation A G V) (P : Submodule A V) := ∀ g, ∀ x ∈ P, ρ g x ∈ P
/-- Complete reducibility, in terms of invariant complements. -/
def CompletelyReducible {A G V : Type*} [CommRing A] [Group G] [AddCommGroup V] [Module A V]
    (ρ : Representation A G V) := ∀ P : Submodule A V, Stable ρ P → ∃ Q, Stable ρ Q ∧ IsCompl P Q

theorem main : ∀ (R : Type*) [CommRing R] [IsDomain R] (π : R), Prime π →
    ∀ (G : Type*) [Group G] (n : ℕ), 0 < n →
    ∀ ρ : Representation (Resid R π) G (Fin n → Resid R π), ¬ CompletelyReducible ρ := by sorry
end OMA.S_mo_432849
