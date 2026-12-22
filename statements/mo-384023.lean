import Mathlib

namespace OMA.S_mo_384023

/-- The absolute Galois group of a field `K`, realized as the automorphism group
of an algebraic closure of `K` over `K`. -/
abbrev AbsoluteGaloisGroup (K : Type*) [Field K] : Type _ :=
  AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K

/-- A group is residually finite if every nontrivial element survives in some
finite quotient. -/
def IsResiduallyFinite (G : Type*) [Group G] : Prop :=
  ∀ g : G, g ≠ 1 →
    ∃ (N : Subgroup G) (_ : N.Normal), Finite (G ⧸ N) ∧ (QuotientGroup.mk g : G ⧸ N) ≠ 1

/-- A group is Hopfian if every surjective endomorphism is injective. -/
def Hopfian (G : Type*) [Group G] : Prop :=
  ∀ f : G →* G, Function.Surjective f → Function.Injective f

theorem main : ∀ (K : Type*) [Field K] (H : Subgroup (AbsoluteGaloisGroup K)),
    Group.FG H → IsResiduallyFinite H ∧ Hopfian H := by
  sorry

end OMA.S_mo_384023
