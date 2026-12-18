import OMAStatements.S_mo_347312

-- Problem: Loday's categories P(A) and C_U (MathOverflow 347312)
-- Upstream: statements/mo-347312.lean (OMA.S_mo_347312.main)
-- Credit: @yhay81

open CategoryTheory

namespace OMA.P_mo_347312

open OMA.S_mo_347312

private lemma PAHom.ext {k A : Type} [CommRing k] [CommRing A] [Algebra k A]
    {X Y : PAObj k A} {f g : PAHom X Y} (h : f.hom = g.hom) : f = g := by
  cases f; cases g; simp only [PAHom.mk.injEq]; exact h

private lemma CUHom.ext {k A : Type} [CommRing k] [CommRing A] [Algebra k A]
    {X Y : CUObj k A} {f g : CUHom X Y} (h : f.toPA = g.toPA) : f = g := by
  cases f; cases g; simp only [CUHom.mk.injEq]; exact h

private noncomputable def instCatPA (k A : Type) [CommRing k] [CommRing A] [Algebra k A] :
    SmallCategory (PAObj k A) where
  Hom X Y := PAHom X Y
  id X := ⟨AlgHom.id k _, by ext x; rfl⟩
  comp f g := ⟨g.hom.comp f.hom, by
    rw [← AlgHom.comp_assoc, g.comm, f.comm]⟩
  id_comp f := PAHom.ext (by ext x; rfl)
  comp_id f := PAHom.ext (by ext x; rfl)
  assoc f g h := PAHom.ext (by ext x; rfl)

private noncomputable def instCatCU (k A : Type) [CommRing k] [CommRing A] [Algebra k A] :
    SmallCategory (CUObj k A) where
  Hom X Y := CUHom X Y
  id X := ⟨⟨AlgHom.id k _, by ext x; rfl⟩, rfl⟩
  comp f g := ⟨⟨g.toPA.hom.comp f.toPA.hom, by
    rw [← AlgHom.comp_assoc, g.toPA.comm, f.toPA.comm]⟩, by
    simp only [AlgHom.comp_apply, f.map_elem, g.map_elem]⟩
  id_comp f := CUHom.ext (PAHom.ext (by ext x; rfl))
  comp_id f := CUHom.ext (PAHom.ext (by ext x; rfl))
  assoc f g h := CUHom.ext (PAHom.ext (by ext x; rfl))

end OMA.P_mo_347312

theorem OMA.solution : type_of% @OMA.S_mo_347312.main := by
  intro k _ A _ _
  constructor
  · letI : CategoryTheory.SmallCategory (OMA.S_mo_347312.PAObj k A) :=
      OMA.P_mo_347312.instCatPA k A
    letI : CategoryTheory.SmallCategory (OMA.S_mo_347312.CUObj k A) :=
      OMA.P_mo_347312.instCatCU k A
    let F : OMA.S_mo_347312.CUObj k A ⥤ OMA.S_mo_347312.PAObj k A :=
      { obj := fun X => X.base
        map := fun f => f.toPA
        map_id := fun _ => rfl
        map_comp := fun _ _ => rfl }
    refine ⟨inferInstance, inferInstance, F, fun _ => rfl, ?_⟩
    intro X Y f g hfg
    exact OMA.P_mo_347312.CUHom.ext hfg
  · intro X Y f
    rw [← f.map_elem]
    exact AlgHom.congr_fun f.toPA.comm X.elem
