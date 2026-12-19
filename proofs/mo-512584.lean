import OMAStatements.S_mo_512584
import Mathlib

/-!
# A global initial algebra which is not pointwise initial

Use the walking arrow as parameter category and the disjoint union of
the natural-number chain and an isolated point as target. At the source
parameter the endofunctor is the identity. At the target it advances the
chain by one and fixes the isolated point. A global algebra has to be at
the isolated point at the target, since no successor maps back to its
predecessor. Its diagram arrow forces the same choice at the source.
The source parameter alone also allows every natural number as a carrier.
-/

namespace ParametrizedCounterexample
open CategoryTheory CategoryTheory.Limits OMA.S_mo_512584

private abbrev C := ℕ ⊕ Unit
local instance : SmallCategory C := Preorder.smallCategory C

private def point : C := Sum.inr ()
private def advance : C → C
  | .inl n => .inl (n+1)
  | .inr u => .inr u

private theorem advance_mono : Monotone advance := by
  rintro (a|a) (b|b) h <;> simp_all [advance]

private theorem le_advance (x : C) : x ≤ advance x := by cases x <;> simp [advance]

private def act (a : Bool) (x : C) := if a then advance x else x

private def F : Bool × C ⥤ C where
  obj p := act p.1 p.2
  map {p q} f := homOfLE (by
    have h := leOfHom f.1
    have k := leOfHom f.2
    obtain ⟨a,x⟩ := p
    obtain ⟨b,y⟩ := q
    cases a <;> cases b <;> simp_all [act]
    · exact k.trans (le_advance y)
    · exact False.elim ((by decide : ¬ (true ≤ false)) (leOfHom f.1))
    · exact advance_mono k)

private abbrev Global := Endofunctor.Algebra (globalEndofunctor F)

private def singleton : Global where
  a := (Functor.const Bool).obj point
  str := { app := fun a => homOfLE (by cases a <;> exact le_rfl) }

private theorem at_point (M : Global) (a : Bool) : M.a.obj a = point := by
  have structureMap := leOfHom (M.str.app true)
  change advance (M.a.obj true) ≤ M.a.obj true at structureMap
  have top : M.a.obj true = point := by
    cases h : M.a.obj true with
    | inl n => simp [h,advance] at structureMap
    | inr u => cases u; rfl
  cases a
  · have transition := leOfHom (M.a.map (homOfLE (show false ≤ true by decide)))
    rw [top] at transition
    cases h : M.a.obj false with
    | inl n => simp [h,point] at transition
    | inr u => cases u; rfl
  · exact top

private def comparison (M : Global) : singleton ⟶ M where
  f := { app := fun a => homOfLE (by change point ≤ M.a.obj a; rw [at_point]) }

private def initial : IsInitial singleton :=
  IsInitial.ofUniqueHom comparison (by
    intro M f
    apply Endofunctor.Algebra.Hom.ext
    exact Subsingleton.elim _ _)

private def zeroAlgebra : Endofunctor.Algebra (pointwiseEndofunctor F false) where
  a := Sum.inl 0
  str := homOfLE le_rfl

theorem counterexample : ¬ (type_of% @OMA.S_mo_512584.main) := by
  intro claim
  obtain ⟨localInitial⟩ := (claim Bool C F singleton).mp ⟨initial⟩ false
  have h := leOfHom (localInitial.to zeroAlgebra).f
  exact (Sum.not_inr_le_inl (a:=0) (b:=())) h

end ParametrizedCounterexample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_512584.main) := ParametrizedCounterexample.counterexample
