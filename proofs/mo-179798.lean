import OMAStatements.S_mo_179798
import Mathlib

-- Problem: mo-179798
-- Upstream: https://mathoverflow.net/questions/179798
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_179798

open OMA.S_mo_179798

abbrev C : SmallCat where
  Obj := Bool
  Hom X Y := PLift (X = true → Y = true)
  id _ := ⟨fun h => h⟩
  comp f g := ⟨fun h => g.down (f.down h)⟩
  id_comp _ := Subsingleton.elim _ _
  comp_id _ := Subsingleton.elim _ _
  comp_assoc _ _ _ := Subsingleton.elim _ _

abbrev B : Endo C where
  obj _ := false
  map _ := ⟨fun h => h⟩
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

def W : ComonadOn C B where
  counit := {
    app := fun _ => ⟨fun h => Bool.noConfusion h⟩
    naturality := fun _ => Subsingleton.elim _ _ }
  comul := {
    app := fun _ => ⟨fun h => h⟩
    naturality := fun _ => Subsingleton.elim _ _ }
  left_counit _ := Subsingleton.elim _ _
  right_counit _ := Subsingleton.elim _ _
  coassoc _ := Subsingleton.elim _ _

def M : Bicomodule C B W B where
  coactL := W.comul
  coactR := W.comul
  counitL _ := Subsingleton.elim _ _
  counitR _ := Subsingleton.elim _ _
  coassocL _ := Subsingleton.elim _ _
  coassocR _ := Subsingleton.elim _ _
  compat _ := Subsingleton.elim _ _

def E : Equalizer C
    (NatTrans.whiskerRight M.coactR B)
    (NatTrans.whiskerLeft B M.coactL) where
  obj := B
  incl := W.comul
  cond _ := Subsingleton.elim _ _
  lift _ h _ := {
    app := h.app
    naturality := fun _ => Subsingleton.elim _ _ }
  lift_fac _ _ _ _ := Subsingleton.elim _ _
  lift_uniq _ _ _ _ _ := Subsingleton.elim _ _

def I : InternalCategory C where
  ob := B
  obComonad := W
  arr := B
  arrBicom := M
  cotensor := E
  idArr := NatTrans.id C B
  idArr_coactL _ := Subsingleton.elim _ _
  idArr_coactR _ := Subsingleton.elim _ _
  compArr := NatTrans.id C B
  left_id _ _ _ := Subsingleton.elim _ _
  right_id _ _ _ := Subsingleton.elim _ _
  assoc _ _ _ _ _ _ _ _ _ _ _ := Subsingleton.elim _ _

end OMA.Aux_mo_179798

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_179798.main) := by
  intro h
  obtain ⟨F⟩ := h OMA.Aux_mo_179798.C OMA.Aux_mo_179798.I
  exact Bool.noConfusion ((F.toMonad.unit.app true).down rfl)
