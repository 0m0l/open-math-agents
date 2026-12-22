import OMAStatements.S_mo_385211

namespace ZetaAux

open OMA.S_mo_385211 CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u v

def Zr : UnitlessCommRing.{v} := ⟨PUnit.{v + 1}⟩

instance : Subsingleton Zr.{v}.carrier := inferInstanceAs (Subsingleton PUnit)

noncomputable def zrInitial : IsInitial (Zr.{v}) :=
  IsInitial.ofUniqueHom
    (fun Y => (show Zr.{v}.carrier →ₙ+* Y.carrier from
      { toFun := fun _ => 0
        map_zero' := rfl
        map_add' := fun _ _ => by simp
        map_mul' := fun _ _ => by simp }))
    (fun Y f => by
      refine NonUnitalRingHom.ext (fun x => ?_)
      have hx : x = 0 := Subsingleton.elim _ _
      subst hx
      exact map_zero (show Zr.{v}.carrier →ₙ+* Y.carrier from f))

noncomputable def zrTerminal : IsTerminal (Zr.{v}) :=
  IsTerminal.ofUniqueHom
    (fun Y => (show Y.carrier →ₙ+* Zr.{v}.carrier from
      { toFun := fun _ => 0
        map_zero' := rfl
        map_add' := fun _ _ => rfl
        map_mul' := fun _ _ => rfl }))
    (fun Y f => by
      refine NonUnitalRingHom.ext (fun x => ?_)
      exact Subsingleton.elim _ _)

theorem no_equiv : ¬ Nonempty (Scheme.{u} ≌ (UnitlessCommRing.{v})ᵒᵖ) := by
  rintro ⟨E⟩
  have hI : IsInitial (E.inverse.obj (Opposite.op Zr.{v})) :=
    IsInitial.isInitialObj E.inverse _ zrTerminal.op
  have hT : IsTerminal (E.inverse.obj (Opposite.op Zr.{v})) :=
    IsTerminal.isTerminalObj E.inverse _ zrInitial.op
  have hE : IsEmpty (E.inverse.obj (Opposite.op Zr.{v})) :=
    isInitial_iff_isEmpty.1 ⟨hI⟩
  have hE2 : IsEmpty (Spec (CommRingCat.of (ULift.{u} ℤ))) :=
    (hT.uniqueUpToIso specULiftZIsTerminal).hom.homeomorph.symm.isEmpty
  have hN : Nonempty (Spec (CommRingCat.of (ULift.{u} ℤ))) :=
    inferInstanceAs (Nonempty (PrimeSpectrum (ULift.{u} ℤ)))
  exact (not_isEmpty_of_nonempty _) hE2

end ZetaAux

theorem OMA.solution : type_of% @OMA.S_mo_385211.main := by
  exact ZetaAux.no_equiv
