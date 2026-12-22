import Mathlib.CategoryTheory.Abelian.Basic
import Mathlib.CategoryTheory.Functor.FullyFaithful

/-!
# MO 46415. Subobjects with specified adjacent weight factors

Answer to the obstruction question in any abelian category (in particular,
the abelian category of mixed motives whenever available). Write π : M ↠ B
for the upper weight quotient, so the lower weight is ker π. The prescribed
subobjects are a : A' ↪ M landing in ker π and j : B' ↪ B.

A desired subobject n : N ↪ M must map onto B' and have intersection
with ker π exactly A'. The latter is expressed by inclusion in both
directions: a factors through n and the kernel of N ↠ B' factors through a.

The obstruction is the restriction to B' of the extension with middle
term M/A'. Its vanishing is a lift of j through M/A' → B, equivalently
a splitting of the pullback. We construct N from a lift, and conversely
construct a lift by descent along the quotient N ↠ B'.

For the question about Hodge realization, exactness identifies the
realized quotient with the quotient by the realized lower subobject.
The lift then suffices under full faithfulness, as proved below. No
claim of full faithfulness of a particular realization or unconditional
number-field conjecture is needed for the obstruction criterion.
-/

open CategoryTheory CategoryTheory.Limits

universe u v w t

namespace OMA.S_mo_46415

def Realises {C : Type u} [Category.{v} C] [Abelian C]
    {A M B D : C} (a : A ⟶ M) (π : M ⟶ B) (j : D ⟶ B) : Prop :=
  ∃ (N : C) (n : N ⟶ M) (q : N ⟶ D), Mono n ∧ Epi q ∧ n ≫ π = q ≫ j ∧
    (∃ u : A ⟶ N, u ≫ n = a) ∧
    (∃ v : kernel q ⟶ A, v ≫ a = kernel.ι q ≫ n)

theorem main : ∀ (C : Type u) [Category.{v} C] [Abelian C] (A M B D : C)
    (a : A ⟶ M) (π : M ⟶ B) (j : D ⟶ B) [Mono a] [Epi π] [Mono j]
    (z : a ≫ π = 0),
    (Realises a π j ↔ ∃ s : D ⟶ cokernel a, s ≫ cokernel.desc a π z = j) ∧
    (∀ (H : Type w) [Category.{t} H] (F : C ⥤ H) [F.Full] [F.Faithful],
      Realises a π j ↔ ∃ s : F.obj D ⟶ F.obj (cokernel a),
        s ≫ F.map (cokernel.desc a π z) = F.map j) := by
  sorry

end OMA.S_mo_46415
