import Mathlib

/-!
# Connected inverse images of dense opens under a finite étale torsor

Source: https://mathoverflow.net/questions/345678
Asked by: user148385
Credit: @evnsnclr

For every Zariski open dense subset U of X, there should be a Zariski open dense
subset V of X contained in U whose inverse image under g is connected.

The opening sentence specifies a smooth finite linear algebraic group G over K.
Here G is a group object over Spec K whose structure morphism is smooth and finite.
Finiteness makes G affine, and its finite-dimensional coordinate Hopf algebra gives
a faithful regular representation, so linearity is automatic.
The same sentence makes X proper, reduced, connected, separated and of finite type
over K. Mathlib properness includes separatedness and locally finite type, and
quasi-compactness of the structure morphism supplies finite type.
The phrase connected étale G-torsor means the domain Y is connected and g is a
torsor for the base change of G to X. We use a left action, with the canonical
map (a, y) ↦ (a ⋅ y, y) an isomorphism. An étale surjection with this isomorphism
is étale locally trivial by pulling it back along itself. Finiteness, surjectivity
and étaleness are included as in the opening sentence.
The displayed question uses the Zariski topology on scheme points and allows
equality in V ⊆ U. Connectedness uses Mathlib's nonempty convention.

Not stated here: The final question about additional conditions on X asks for
sufficient hypotheses and is separate from the central yes-or-no claim.

The comment at https://mathoverflow.net/questions/345678#comment865000_345678
points to a nodal-curve counterexample with U the complement of the node.
As a small check, over the field of five elements the nodal cubic
y² = x²(x + 1) has the two normalization parameters 1 and 4 over the node.
For two normalized copies glued crosswise there, the incidence graph has one
connected component before deleting the nodes and two afterward.
-/

namespace OMA.S_mo_345678

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

/-- The base-changed group acts on Y over X, and its action is simply transitive
in the sense of the canonical map to the fiber square. -/
def HasTorsorAction {S G X Y : Scheme.{u}} (p : G ⟶ S) (x : X ⟶ S) (g : Y ⟶ X)
    [GrpObj (Over.mk p)] : Prop :=
  let groupOverX := Over.mk (pullback.snd p x)
  let coverOverX := Over.mk g
  letI : GrpObj groupOverX := Over.grpObjMkPullbackSnd
  ∃ action : ModObj groupOverX coverOverX,
    letI := action
    IsIso (ModObj.leftSMul groupOverX coverOverX)

theorem main :
    ∀ (K : Type u) [Field K] (G X Y : Scheme.{u})
      (p : G ⟶ Spec (CommRingCat.of K)) [GrpObj (Over.mk p)] [Smooth p] [IsFinite p]
      (x : X ⟶ Spec (CommRingCat.of K)) [IsProper x] [QuasiCompact x]
      [IsReduced X] [ConnectedSpace X]
      (g : Y ⟶ X) [ConnectedSpace Y] [IsFinite g] [Surjective g] [Etale g],
      HasTorsorAction p x g →
        ∀ U : Set X, IsOpen U → Dense U →
          ∃ V : Set X, IsOpen V ∧ Dense V ∧ V ⊆ U ∧ _root_.IsConnected (g ⁻¹' V) := by
  sorry

end OMA.S_mo_345678
