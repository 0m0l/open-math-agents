import Mathlib.Algebra.Group.Conj
import Mathlib.Analysis.Complex.Basic
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.RepresentationTheory.FinGroupCharZero

/-!
# Abelianization, irreducible representations, and conjugacy classes

Source: https://mathoverflow.net/questions/102930
Credit: @kent234535

The question begins with the twisting action of the character group of the
abelianization on complex irreducible representations. It asks for an action
of the abelianization on conjugacy classes yielding a natural correspondence.
We use the automorphism-equivariance interpretation of naturality discussed in
the comments. An automorphism transports a conjugacy class forward and
transports a representation by pullback along its inverse.

The main statement is a counterexample for this interpretation, given by a
finite perfect group. Its abelianization and its character group are both
trivial. Thus any group actions under consideration are trivial in the
counterexample. The absence of an equivariant bijection answers both the
reading in terms of twisting orbits and the reading with the irreducible
representation classes themselves on the right.
-/

open CategoryTheory

namespace Mo102930

variable (G : Type) [Group G]

abbrev SimpleRep := {ρ : FDRep ℂ G // Simple ρ}

def simpleRepIso : Setoid (SimpleRep G) where
  r ρ σ := Nonempty (ρ.val ≅ σ.val)
  iseqv :=
    ⟨fun ρ => ⟨Iso.refl ρ.val⟩, fun ⟨i⟩ => ⟨i.symm⟩,
      fun ⟨i⟩ ⟨j⟩ => ⟨i.trans j⟩⟩

/-- Isomorphism classes of all finite-dimensional simple complex representations. -/
abbrev IrreducibleClass := Quotient (simpleRepIso G)

abbrev pullback (α : G ≃* G) :=
  (Action.resEquiv (FGModuleCat ℂ) α.symm).functor

def pullbackSimple (α : G ≃* G) (ρ : SimpleRep G) : SimpleRep G :=
  ⟨(pullback G α).obj ρ.val, (simple_obj_iff (pullback G α) ρ.val).mpr ρ.property⟩

def twist (α : G ≃* G) : IrreducibleClass G → IrreducibleClass G :=
  Quotient.map (pullbackSimple G α) (fun _ _ ⟨i⟩ => ⟨(pullback G α).mapIso i⟩)

abbrev transportClass (α : G ≃* G) : ConjClasses G → ConjClasses G :=
  ConjClasses.map α.toMonoidHom

/-- A witness to failure of naturality when both groups acting in the original
orbit question are trivial because the finite group is perfect. -/
def HasPerfectCounterexample : Prop :=
  ∃ (G : Type) (group : Group G),
    letI := group
    Finite G ∧ commutator G = ⊤ ∧
      Subsingleton (Abelianization G) ∧ Subsingleton (Abelianization G →* ℂˣ) ∧
        ¬ ∃ e : ConjClasses G ≃ IrreducibleClass G,
          ∀ α : G ≃* G, ∀ c : ConjClasses G,
            e (transportClass G α c) = twist G α (e c)

end Mo102930

namespace OMA.S_mo_102930

theorem main : Mo102930.HasPerfectCounterexample := by
  sorry

end OMA.S_mo_102930
