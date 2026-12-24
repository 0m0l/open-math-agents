import OMAStatements.S_mo_512589
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.Fin

open OMA.S_mo_512589
open CategoryTheory CategoryTheory.MonoidalCategory

namespace OMA.P_mo_512589

abbrev cat (G : Grpd) : Category G.Obj where
  Hom := G.Hom
  id := G.id
  comp f g := G.comp g f
  id_comp := G.comp_id
  comp_id := G.id_comp
  assoc f g h := (G.comp_assoc h g f).symm

abbrev iso {G : Grpd} {X Y : G.Obj} (f : G.Hom X Y) : @Iso G.Obj (cat G) X Y := by
  letI := cat G
  exact ⟨f, G.inv f, G.inv_comp f, G.comp_inv f⟩

abbrev mon (M : MonGrpd) : @MonoidalCategory M.grpd.Obj (cat M.grpd) := by
  letI := cat M.grpd
  letI : MonoidalCategoryStruct M.grpd.Obj :=
    { tensorObj := M.tensorObj
      whiskerLeft := fun X {_ _} f => M.tensorHom (M.grpd.id X) f
      whiskerRight := fun {_ _} f Y => M.tensorHom f (M.grpd.id Y)
      tensorHom := M.tensorHom
      tensorUnit := M.unit
      associator := fun X Y Z => iso (M.assoc X Y Z)
      leftUnitor := fun X => iso (M.leftUnitor X)
      rightUnitor := fun X => iso (M.rightUnitor X) }
  exact ofTensorHom M.tensor_id (fun _ {_ _} _ => rfl) (fun {_ _} _ _ => rfl)
    (fun {_ _ _ _ _ _} f₁ f₂ g₁ g₂ => (M.tensor_comp g₁ f₁ g₂ f₂).symm)
    (fun {_ _ _ _ _ _} f g h => M.assoc_nat f g h)
    (fun {_ _} f => M.leftUnitor_nat f) (fun {_ _} f => M.rightUnitor_nat f)
    (fun W X Y Z => by
      simp only [← Category.assoc]
      exact M.pentagon W X Y Z) M.triangle

abbrev braidIso (S : SymMonGrpd) (X Y : S.mon.grpd.Obj) :
    @Iso S.mon.grpd.Obj (cat S.mon.grpd)
      (S.mon.tensorObj X Y) (S.mon.tensorObj Y X) := by
  letI := cat S.mon.grpd
  exact ⟨S.braid X Y, S.braid Y X, S.symm X Y, S.symm Y X⟩

abbrev symmetric (S : SymMonGrpd) :
    @SymmetricCategory S.mon.grpd.Obj (cat S.mon.grpd) (mon S.mon) := by
  letI := cat S.mon.grpd
  letI := mon S.mon
  refine { braiding := braidIso S
           braiding_naturality_right := fun X {_ _} f => S.braid_nat (S.mon.grpd.id X) f
           braiding_naturality_left := fun {_ _} f Z => S.braid_nat f (S.mon.grpd.id Z)
           hexagon_forward := ?_
           hexagon_reverse := ?_
           symmetry := S.symm }
  · intro X Y Z
    simp only [← Category.assoc]
    exact S.hexagon1 X Y Z
  · intro X Y Z
    have h : α_ Z X Y ≪≫ braidIso S Z (X ⊗ Y) ≪≫ α_ X Y Z =
        whiskerRightIso (braidIso S Z X) Y ≪≫ α_ X Z Y ≪≫ whiskerLeftIso X (braidIso S Z Y) := by
      apply Iso.ext
      simp only [Iso.trans_hom, ← Category.assoc]
      exact S.hexagon1 Z X Y
    simpa only [Iso.trans_inv, whiskerLeftIso, whiskerRightIso, braidIso, Category.assoc] using congrArg Iso.inv h

abbrev phi (S : SymMonGrpd) : C2FixedStr S.mon := by
  letI := cat S.mon.grpd
  letI := mon S.mon
  letI := symmetric S
  let C := S.mon.grpd.Obj
  refine
    { tau :=
        { toGrpd := idGrpdFunctor S.mon.grpd
          mul_iso := fun X Y => S.braid Y X
          mul_nat := fun f g => S.braid_nat g f
          unit_iso := S.mon.grpd.id S.mon.unit
          assoc_compat := ?_
          left_unit_compat := ?_
          right_unit_compat := ?_ }
      tau_lifts_obj := fun _ => rfl
      tau_lifts_map := ?_
      tau_invol_mul := ?_
      tau_invol_unit := ?_ }
  · intro X Y Z
    have h := Functor.LaxMonoidal.associativity (mopFunctor C) X Y Z
    dsimp only [MonGrpd.op, idGrpdFunctor]
    simp only [← S.mon.grpd.comp_assoc]
    exact congrArg Quiver.Hom.unmop h
  · intro X
    dsimp only [MonGrpd.op, idGrpdFunctor]
    rw [S.mon.tensor_id, S.mon.grpd.comp_id]
    exact braiding_leftUnitor X
  · intro X
    dsimp only [MonGrpd.op, idGrpdFunctor]
    rw [S.mon.tensor_id, S.mon.grpd.comp_id]
    exact braiding_rightUnitor X
  · intros
    exact (cast_eq _ _).symm
  · intro X Y
    exact (congrArg (S.mon.grpd.comp (S.braid Y X)) (cast_eq _ _)).trans
      ((S.symm X Y).trans (cast_eq _ _).symm)
  · exact (S.mon.grpd.id_comp (S.mon.grpd.id S.mon.unit)).trans (cast_eq _ _).symm

theorem bicharCocycle (A B : AbData) (γ : A.carrier → A.carrier → B.carrier)
    (h : IsAltBichar A B γ) : IsAlt2Cocycle A B γ := by
  have zero {b : B.carrier} (hb : b = B.add b b) : b = B.zero := by
    have hh := congrArg (B.add (B.neg b)) hb
    rw [← B.add_assoc, B.add_left_neg, B.zero_add] at hh
    exact hh.symm
  have left_comm (a b c : B.carrier) : B.add a (B.add b c) = B.add b (B.add a c) := by
    rw [← B.add_assoc, B.add_comm a b, B.add_assoc]
  refine ⟨?_, fun x => zero (by simpa only [A.zero_add] using h.1 A.zero A.zero x),
    fun x => zero (by simpa only [A.zero_add] using h.2.1 x A.zero A.zero), h.2.2⟩
  intro x y z
  rw [h.2.1, h.1, B.add_assoc, B.add_assoc, left_comm (γ x y), B.add_comm (γ x y)]

abbrev P := picardMonGrpd ZMod4 ZMod2

def bit {X Y : P.grpd.Obj} (f : P.grpd.Hom X Y) : Bool := f.2

theorem xorCancel {a b k : Bool} (h : xor a k = xor k b) : a = b :=
  Bool.xor_left_inj.mp (h.trans (Bool.xor_comm k b))

theorem diagonal (S : SymMonGrpd) (F : MonFunctor S.mon P) (X : S.mon.grpd.Obj) :
    bit (F.toGrpd.map (S.braid (S.mon.tensorObj X X) (S.mon.tensorObj X X))) = false := by
  letI := cat S.mon.grpd
  letI := mon S.mon
  letI := symmetric S
  let Y := S.mon.tensorObj X X
  let k : S.mon.grpd.Hom (S.mon.tensorObj Y Y) (S.mon.tensorObj Y Y) := tensorμ X X X X
  have h := SymmetricCategory.tensorμ_braid_swap X X
  change S.mon.grpd.comp (S.braid Y Y) k =
    S.mon.grpd.comp k (S.mon.tensorHom (S.braid X X) (S.braid X X)) at h
  have hh := congrArg (fun f => bit (F.toGrpd.map f)) h
  simp only [F.toGrpd.map_comp] at hh
  have ht := congrArg bit (F.mul_nat (S.braid X X) (S.braid X X))
  change xor (bit (F.mul_iso Y Y))
      (xor (bit (F.toGrpd.map (S.braid X X))) (bit (F.toGrpd.map (S.braid X X)))) =
    xor (bit (F.toGrpd.map (S.mon.tensorHom (S.braid X X) (S.braid X X))))
      (bit (F.mul_iso Y Y)) at ht
  change xor (bit (F.toGrpd.map (S.braid Y Y))) (bit (F.toGrpd.map k)) =
    xor (bit (F.toGrpd.map k))
      (bit (F.toGrpd.map (S.mon.tensorHom (S.braid X X) (S.braid X X)))) at hh
  change bit (F.toGrpd.map (S.braid Y Y)) = false
  simp only [Bool.xor_self, Bool.xor_false] at ht
  exact (xorCancel hh).trans (xorCancel (ht.symm.trans (Bool.xor_false _).symm))

theorem obstruction (S : SymMonGrpd) : ¬ Nonempty (C2FixedEquiv (phi S) counterexampleC2) := by
  rintro ⟨E⟩
  let F := E.equiv.toFun
  let G := E.equiv.invFun.toGrpd
  let X := G.obj (1 : Fin 4)
  let Y := S.mon.tensorObj X X
  have hx : F.toGrpd.obj X = (1 : Fin 4) := (E.equiv.right_iso.comp (1 : Fin 4)).1.down
  have hy : ZMod4.add (F.toGrpd.obj X) (F.toGrpd.obj X) = F.toGrpd.obj Y :=
    (F.mul_iso X X).1.down
  rw [hx] at hy
  have hy' : F.toGrpd.obj Y = (2 : Fin 4) := hy.symm
  have hu : (0 : Fin 4) = F.toGrpd.obj S.mon.unit := F.unit_iso.1.down
  have hobj : F.toGrpd.obj (S.mon.tensorObj Y Y) = F.toGrpd.obj S.mon.unit := by
    have h := (F.mul_iso Y Y).1.down
    change ZMod4.add (F.toGrpd.obj Y) (F.toGrpd.obj Y) = _ at h
    simp only [hy'] at h
    exact h.symm.trans hu
  let g : P.grpd.Hom (F.toGrpd.obj (S.mon.tensorObj Y Y)) (F.toGrpd.obj S.mon.unit) :=
    (⟨hobj⟩, false)
  let f := S.mon.grpd.comp (E.equiv.left_iso.comp S.mon.unit)
    (S.mon.grpd.comp (G.map g) (S.mon.grpd.inv (E.equiv.left_iso.comp (S.mon.tensorObj Y Y))))
  let c (Z : S.mon.grpd.Obj) : Bool := bit (E.compat.comp Z)
  have hn := congrArg bit (E.compat.nat f)
  change xor (c S.mon.unit) (bit (F.toGrpd.map f)) =
    xor (bit (F.toGrpd.map f)) (c (S.mon.tensorObj Y Y)) at hn
  have hc := congrArg bit E.compat.unit_compat
  change xor (c S.mon.unit) (xor (bit F.unit_iso) false) =
    xor (bit (F.toGrpd.map (S.mon.grpd.id S.mon.unit))) (bit F.unit_iso) at hc
  have hi := congrArg bit (F.toGrpd.map_id S.mon.unit)
  change bit (F.toGrpd.map (S.mon.grpd.id S.mon.unit)) = false at hi
  rw [hi] at hc
  have hm := congrArg bit (E.compat.mul_compat Y Y)
  change xor (c (S.mon.tensorObj Y Y)) (xor (bit (F.mul_iso Y Y))
      (muZ4Z2 (F.toGrpd.obj Y) (F.toGrpd.obj Y))) =
    xor (xor (bit (F.toGrpd.map (S.braid Y Y))) (bit (F.mul_iso Y Y)))
      (xor (c Y) (c Y)) at hm
  simp only [hy'] at hm
  have hd := diagonal S F X
  change bit (F.toGrpd.map (S.braid Y Y)) = false at hd
  rw [hd] at hm
  change xor (c (S.mon.tensorObj Y Y)) (xor (bit (F.mul_iso Y Y)) true) = _ at hm
  simp only [Bool.xor_false] at hc
  have hc' := Bool.xor_left_inj.mp hc
  have hn' := xorCancel hn
  rw [← hn', hc'] at hm
  simp only [Bool.false_xor, Bool.xor_self, Bool.xor_false] at hm
  exact Bool.noConfusion (Bool.xor_right_inj.mp (hm.trans (Bool.xor_false _).symm))

end OMA.P_mo_512589

open OMA.P_mo_512589

theorem OMA.solution : type_of% @OMA.S_mo_512589.main := by
  refine ⟨?_, ?_, bicharCocycle, ?_, ?_⟩
  · intro M
    constructor
    · rintro ⟨t⟩ x y
      simpa only [t.lifts_id] using t.map_mul_op x y
    · intro h
      exact ⟨⟨id, rfl, h, fun _ => rfl, fun _ => rfl⟩⟩
  · exact ⟨phi, fun S X Y => (cast_eq _ _).symm, obstruction⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro x y z
      change Fin 4 at x y z
      fin_cases x <;> fin_cases y <;> fin_cases z <;> rfl
    · intro x
      change Fin 4 at x
      fin_cases x <;> rfl
    · intro x
      change Fin 4 at x
      fin_cases x <;> rfl
    · intro x y
      change Fin 4 at x y
      fin_cases x <;> fin_cases y <;> rfl
  · intro γ f h
    by_contra! hn
    have h00 := hn 0 0
    have h22 := hn 2 2
    have hz := (bicharCocycle _ _ _ h).2.1 (0 : Fin 4)
    have hd := h.1 (1 : Fin 4) (1 : Fin 4) (2 : Fin 4)
    change γ 0 0 = false at hz
    change γ 2 2 = xor (γ 1 2) (γ 1 2) at hd
    change false = xor (γ 0 0) (xor (f 0) (xor (f 0) (f 0))) at h00
    change true = xor (γ 2 2) (xor (f 2) (xor (f 2) (f 0))) at h22
    rw [hz] at h00
    rw [hd] at h22
    simp only [Bool.xor_self, Bool.false_xor, Bool.xor_false, ← Bool.xor_assoc] at h00 h22
    exact Bool.noConfusion (h00.trans h22.symm)
