import OMAStatements.S_mo_203703
import Mathlib

open CategoryTheory Bicategory OMA.S_mo_203703 CategoryTheory.Limits

private abbrev Obj := ULift.{1} Unit

private instance hc : Category Unit where
  Hom _ _ := ℕ
  id _ := 0
  comp a b := a+b
  id_comp := by intros; apply Nat.zero_add
  comp_id := by intros; apply Nat.add_zero
  assoc := by intros; apply Nat.add_assoc

private instance bc : Bicategory.{0,0} Obj where
  Hom _ _ := Unit
  id _ := ()
  comp _ _ := ()
  homCategory _ _ := hc
  whiskerLeft _ _ _ a := a
  whiskerRight a _ := a
  associator _ _ _ := ⟨(0:ℕ),(0:ℕ), rfl,rfl⟩
  leftUnitor _ := ⟨(0:ℕ),(0:ℕ),rfl,rfl⟩
  rightUnitor _ := ⟨(0:ℕ),(0:ℕ),rfl,rfl⟩
  id_whiskerLeft := by intros; apply (Nat.zero_add _).symm
  comp_whiskerLeft := by intros; apply (Nat.zero_add _).symm
  whiskerRight_id := by intros; apply (Nat.zero_add _).symm
  whiskerRight_comp := by intros; apply (Nat.zero_add _).symm
  whisker_assoc := by intros; apply (Nat.zero_add _).symm
  whisker_exchange := by intros; apply Nat.add_comm

private instance st : Bicategory.Strict Obj where
  id_comp := by intros; rfl
  comp_id := by intros; rfl
  assoc := by intros; rfl
  leftUnitor_eqToIso := by intros; rfl
  rightUnitor_eqToIso := by intros; rfl
  associator_eqToIso := by intros; rfl

private instance uni (a b : Obj) : Unique (a ⟶ b) where
  default := ()
  uniq := by intros; rfl

private def testMap (X Y : LaxArrow Obj) (n : ℕ) : X ⟶ Y := ⟨(),(),n⟩

open scoped MonoidalCategory

theorem OMA.solution : type_of% @OMA.S_mo_203703.main := by
  letI : HasLimits Obj := by
    constructor
    intro J c
    constructor
    intro F
    exact ⟨⟨⟨{ pt := ⟨()⟩, π := { app := fun _ => (), naturality := by intros; rfl } }, { lift := fun _ => (), fac := by intros; rfl, uniq := by intros; rfl }⟩⟩⟩
  letI : CartesianMonoidalCategory Obj := CartesianMonoidalCategory.ofHasFiniteProducts
  letI : MonoidalClosed Obj := { closed := fun a => { rightAdj := 𝟭 Obj, adj := Adjunction.mkOfHomEquiv { homEquiv := fun _ _ => Equiv.ofUnique _ _ } } }
  intro h
  obtain ⟨cm, _⟩ := h Obj
  let T := 𝟙_ (LaxArrow Obj)
  have e : testMap T T 0 = testMap T T 1 := cm.isTerminalTensorUnit.hom_ext _ _
  exact Nat.zero_ne_one (congrArg (fun f : LaxArrowHom T T => (f.nat : ℕ)) e)
