import OMAStatements.S_mo_503402
import Mathlib

open CategoryTheory CategoryTheory.Limits
open scoped ZeroObject

namespace OMA.S_mo_503402

/-- The object with one-point base and zero fiber. -/
noncomputable def objI : Chn :=
  ⟨Opposite.op (Grpd.of (Discrete PUnit.{1})),
    (Functor.const (Discrete PUnit.{1})).obj (0 : ChAb)⟩

/-- The object with two-point base and zero fiber. -/
noncomputable def objZ : Chn :=
  ⟨Opposite.op (Grpd.of (Discrete Bool)),
    (Functor.const (Discrete Bool)).obj (0 : ChAb)⟩

theorem objI_fiber_isZero : IsZero objI.fiber :=
  Functor.isZero _ (fun _ => isZero_zero _)

theorem objI_hom_ext (Y : Chn) (f g : objI ⟶ Y) : f = g := by
  have hb : f.base = g.base := by
    apply Quiver.Hom.unop_inj
    exact Functor.punit_ext' _ _
  refine Grothendieck.ext f g hb ?_
  apply IsZero.eq_of_src
  exact Functor.isZero _ (fun X => isZero_zero _)

noncomputable def homZI (b : Bool) : objZ ⟶ objI :=
  ⟨Quiver.Hom.op (show Grpd.of (Discrete PUnit.{1}) ⟶ Grpd.of (Discrete Bool) from
      Discrete.functor (fun _ : PUnit.{1} => Discrete.mk b)),
    objI_fiber_isZero.from_ _⟩

theorem homZI_ne : homZI true ≠ homZI false := by
  intro h
  have h1 : (homZI true).base = (homZI false).base := congrArg Grothendieck.Hom.base h
  have h2 := Quiver.Hom.op_inj h1
  have h3 := congrArg (fun F : Discrete PUnit.{1} ⥤ Discrete Bool => (F.obj ⟨PUnit.unit⟩).as) h2
  exact Bool.noConfusion (show true = false from h3)

end OMA.S_mo_503402

open OMA.S_mo_503402

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_503402.main) := by
  rintro ⟨hfp, h⟩
  have := hfp
  have hI := h objI
  let adj := Adjunction.ofIsLeftAdjoint (prod.functor.obj objI)
  have e : (prod.fst : objI ⨯ objI ⟶ objI) = prod.snd := by
    apply (adj.homEquiv objI objI).injective
    exact objI_hom_ext _ _ _
  apply homZI_ne
  calc homZI true = prod.lift (homZI true) (homZI false) ≫ prod.fst := (prod.lift_fst _ _).symm
    _ = prod.lift (homZI true) (homZI false) ≫ prod.snd := by rw [e]
    _ = homZI false := prod.lift_snd _ _
