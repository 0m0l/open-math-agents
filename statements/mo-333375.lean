import Mathlib

open CategoryTheory
open CategoryTheory.Limits

namespace OMA.S_mo_333375

universe u v

/-- `Y` is a subquotient of `X`: it is a quotient of a subobject of `X`. -/
def IsSubquotient {C : Type u} [Category.{v} C] (Y X : C) : Prop :=
  ∃ (S : C) (i : S ⟶ X) (_ : Mono i) (q : S ⟶ Y) (_ : Epi q), True

/-- A weight structure on an abelian category, axiomatizing purity of objects. -/
structure WeightStructure (C : Type u) [Category.{v} C] [Abelian C] where
  IsPure : ℤ → C → Prop
  subquotient_pure :
    ∀ {w : ℤ} {X Y : C}, IsPure w X → IsSubquotient Y X → IsPure w Y
  pure_unique :
    ∀ {w v : ℤ} {X : C}, IsPure w X → IsPure v X → ¬ IsZero X → w = v

/-- A finite filtration of `X` whose successive quotients are pure, with prescribed weights. -/
structure PureFiltration {C : Type u} [Category.{v} C] [Abelian C]
    (W : WeightStructure C) (X : C) where
  n : ℕ
  F : Fin (n + 1) → Subobject X
  w : Fin n → ℤ
  zero : F ⟨0, Nat.succ_pos n⟩ = ⊥
  top : F ⟨n, Nat.lt_succ_self n⟩ = ⊤
  mono : ∀ i : Fin n, F i.castSucc ≤ F i.succ
  pure : ∀ i : Fin n,
    W.IsPure (w i) (cokernel (Subobject.ofLE (F i.castSucc) (F i.succ) (mono i)))

/-- The weights of a mixed object, ignoring zero graded pieces, are independent of the
chosen pure filtration.  Zero graded pieces are ignored because the zero object is pure
of every weight. -/
theorem main :
    ∀ {C : Type u} [Category.{v} C] [Abelian C]
      (W : WeightStructure C) {X : C}
      (P Q : PureFiltration W X),
      {z : ℤ |
        ∃ i : Fin P.n,
          P.w i = z ∧
            ¬ IsZero (cokernel (Subobject.ofLE (P.F i.castSucc) (P.F i.succ) (P.mono i)))} =
      {z : ℤ |
        ∃ j : Fin Q.n,
          Q.w j = z ∧
            ¬ IsZero (cokernel (Subobject.ofLE (Q.F j.castSucc) (Q.F j.succ) (Q.mono j)))} := by
  sorry

end OMA.S_mo_333375
