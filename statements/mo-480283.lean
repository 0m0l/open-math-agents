import Mathlib.CategoryTheory.Limits.Shapes.BinaryBiproducts
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Why use homotopy in Karoubi's triples?

Source: https://mathoverflow.net/questions/480283
Credit: @samuelkahessay

For (p,q) = (0,0) the source of the forgetful functor consists of
graded bundles (P,N), with grading +1 on P and -1 on N. It forgets to
P ⊕ N. We address both questions.

1. Merely stabilizing by identities fails even to give a group, already
over a point. Transport the target grading back along the ungraded
isomorphism of a triple. The result is a pair of gradings on one space,
and isomorphism of triples is simultaneous conjugacy. An identity triple
has equal gradings. We exhibit a homotopy-elementary triple on the real
plane that cannot be made simultaneously conjugate to equal gradings by
adding ANY other triple and identity summands. W absorbs all added spaces.
We even allow arbitrary extra operators and injective changes of coordinates.

2. We give the universal property comparison with exact-sequence K,
keeping the actual isomorphism of each triple. See Karoubi, K-Theory:
An Introduction (https://web.ma.utexas.edu/users/abhishek/files/k-theory/karoubi.pdf),
II.2.13–16 for the composition law in the homotopy quotient, and III.4.12
for the classical isomorphism by an exact sequence. Here we use II.2.16
as a known presentation relation and normalize through all-negative
objects instead. The theorem also proves the converse: the relations
already kill every triple with identical graded endpoints, so they give
exactly the homotopy quotient. On a smooth manifold exact sequences of
vector bundles split by choosing bundle metrics. Hence the universal
additive object invariant is ordinary exact-sequence K. The formula
below gives the map on generators and proves its universal property for
every abelian target.
-/

namespace OMA.S_mo_480283

open CategoryTheory CategoryTheory.Limits

abbrev Plane := ℝ × ℝ

def grade (v : Plane) : Plane := (v.1, -v.2)

def Obstruction : Prop :=
  ∃ u : ℝ → Plane ≃ₗ[ℝ] Plane,
    Continuous (fun t => (u t).toLinearMap.toContinuousLinearMap) ∧
    u 0 = LinearEquiv.refl ℝ Plane ∧
    ∀ (W Z : Type*) [Nonempty W] (p q : W → W) (e : Plane × W → Z),
      Function.Injective e → ¬ ∃ r : Z → Z, ∀ v w,
        e (grade v, p w) = r (e (v,w)) ∧
        e ((u 1).symm (grade (u 1 v)), q w) = r (e (v,w))

variable {C A : Type*} [Category C] [HasZeroMorphisms C] [HasBinaryBiproducts C]

/-- Reorder a direct sum of ungraded objects to group summands by sign. -/
noncomputable def shuffle (P N R S : C) :
    (P ⊞ N) ⊞ (R ⊞ S) ≅ (P ⊞ R) ⊞ (N ⊞ S) :=
  biprod.associator P N (R ⊞ S) ≪≫
  biprod.mapIso (Iso.refl P)
    ((biprod.associator N R S).symm ≪≫
      biprod.mapIso (biprod.braiding N R) (Iso.refl S) ≪≫ biprod.associator R N S) ≪≫
  (biprod.associator P R (N ⊞ S)).symm

abbrev Values (C A : Type*) [Category C] [HasZeroMorphisms C] [HasBinaryBiproducts C] :=
  ∀ P N Q M : C, (P ⊞ N ≅ Q ⊞ M) → A

/-- Isomorphism of triples, direct sum, and composition. -/
def TripleLaws [AddCommGroup A] (w : Values C A) : Prop :=
  (∀ (P N Q M P' N' Q' M' : C) (f : P ⊞ N ≅ Q ⊞ M) (f' : P' ⊞ N' ≅ Q' ⊞ M')
    (a : P ≅ P') (b : N ≅ N') (c : Q ≅ Q') (d : M ≅ M'),
    f.hom ≫ (biprod.mapIso c d).hom = (biprod.mapIso a b).hom ≫ f'.hom →
    w P N Q M f = w P' N' Q' M' f') ∧
  (∀ (P N Q M R S T U : C) (f : P ⊞ N ≅ Q ⊞ M) (g : R ⊞ S ≅ T ⊞ U),
    w (P ⊞ R) (N ⊞ S) (Q ⊞ T) (M ⊞ U)
      ((shuffle P N R S).symm ≪≫ biprod.mapIso f g ≪≫ shuffle Q M T U) =
      w P N Q M f + w R S T U g) ∧
  (∀ (P N Q M R S : C) (f : P ⊞ N ≅ Q ⊞ M) (g : Q ⊞ M ≅ R ⊞ S),
    w P N Q M f + w Q M R S g = w P N R S (f ≪≫ g))

def SplitAdditive [AddCommGroup A] (k : C → A) : Prop :=
  (∀ X Y : C, (X ≅ Y) → k X = k Y) ∧ (∀ X Y : C, k (X ⊞ Y) = k X + k Y)

theorem main : Obstruction ∧
    ∀ (C A : Type*) [Category C] [HasZeroMorphisms C] [HasZeroObject C]
      [HasBinaryBiproducts C] [AddCommGroup A] (w : Values C A),
      TripleLaws w ↔ ∃! k : C → A, SplitAdditive k ∧
        ∀ (P N Q M : C) (f : P ⊞ N ≅ Q ⊞ M), w P N Q M f = k P - k Q := by
  sorry

end OMA.S_mo_480283
