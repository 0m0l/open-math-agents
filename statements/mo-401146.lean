import Mathlib

namespace OMA.S_mo_401146

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable abbrev base (k : Type) [Field k] := Spec (CommRingCat.of k)

abbrev Variety (k : Type) [Field k] :=
  {X : Over (base k) // Smooth X.hom ∧ IsProper X.hom ∧ GeometricallyConnected X.hom}

variable {k : Type} [Field k]

def IsFiber {S T : Scheme} (f : T ⟶ S) (s : base k ⟶ S) (X : Variety k) : Prop :=
  Nonempty (Over.mk (pullback.snd f s) ≅ X.val)

-- The two rational points lie on the same connected parameter scheme.
def InCommonFamily (X Y : Variety k) : Prop :=
  ∃ (S : Over (base k)) (T : Scheme) (f : T ⟶ S.left)
    (s t : base k ⟶ S.left),
    ConnectedSpace S.left ∧ IsProper f ∧ Flat f ∧
    s ≫ S.hom = 𝟙 (base k) ∧ t ≫ S.hom = 𝟙 (base k) ∧
    IsFiber f s X ∧ IsFiber f t Y

-- Each isomorphism class over k occurs exactly once among the representatives.
theorem main : ∀ (k : Type) [Field k] [Finite k] (n : ℕ), 0 < n →
    ∃ (V : Variety k) (X : Fin n → Variety k),
      (∀ i, InCommonFamily V (X i)) ∧
      ∀ Y : Variety k, InCommonFamily V Y →
        ∃! i, Nonempty ((X i).val ≅ Y.val) := by sorry

end OMA.S_mo_401146
