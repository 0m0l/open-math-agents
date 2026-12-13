import OMAStatements.S_mo_463136
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.Algebra.Group.Basic

open OMA.S_mo_463136
open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.BraidedCategory

namespace OMA.P_mo_463136

variable (S : SymMonGroupoid)

def Obj := S.Obj

instance : Category (Obj S) where
  Hom := S.Hom
  id := S.id
  comp f g := S.comp g f
  id_comp := S.comp_id
  comp_id := S.id_comp
  assoc f g h := S.comp_assoc h g f

def iso {x y : Obj S} (f : x ⟶ y) : x ≅ y :=
  ⟨f, S.inv f, S.inv_comp f, S.comp_inv f⟩

instance : MonoidalCategoryStruct (Obj S) where
  tensorObj := S.tensorObj
  whiskerLeft x _ _ f := S.tensorHom (S.id x) f
  whiskerRight f y := S.tensorHom f (S.id y)
  tensorHom := S.tensorHom
  tensorUnit := S.unit
  associator a b c := iso S (S.assoc a b c)
  leftUnitor a := iso S (S.lunit a)
  rightUnitor a := iso S (S.runit a)

instance : MonoidalCategory (Obj S) := MonoidalCategory.ofTensorHom
  S.tensorHom_id (fun _ {_ _} _ => rfl) (fun {_ _} _ _ => rfl)
  (fun f g h k => (S.tensorHom_comp h f k g).symm)
  S.assoc_nat S.lunit_nat S.runit_nat
  (fun a b c d => by rw [← Category.assoc]; exact S.pentagon a b c d)
  S.triangle

def swapIso (x y : Obj S) : x ⊗ y ≅ y ⊗ x :=
  ⟨S.braid x y, S.braid y x, S.braid_symm x y, S.braid_symm y x⟩

instance : BraidedCategory (Obj S) where
  braiding := swapIso S
  braiding_naturality_right x {_ _} f := S.braid_nat (S.id x) f
  braiding_naturality_left {_ _} f z := S.braid_nat f (S.id z)
  hexagon_forward a b c := by simp only [← Category.assoc]; exact S.hexagon a b c
  hexagon_reverse a b c := by
    have h : (α_ c a b) ≪≫ swapIso S c (a ⊗ b) ≪≫ (α_ a b c) =
        ((swapIso S c a) ⊗ᵢ Iso.refl b) ≪≫ (α_ a c b) ≪≫
          (Iso.refl a ⊗ᵢ (swapIso S c b)) := by
      apply Iso.ext
      simp only [Iso.trans_hom, MonoidalCategory.tensorIso_hom, ← Category.assoc]
      exact S.hexagon c a b
    simpa only [Iso.trans_inv, MonoidalCategory.tensorIso_inv, id_tensorHom, tensorHom_id,
        Category.assoc, swapIso, Iso.refl_inv] using congrArg Iso.inv h

theorem unitMid (x y : Obj S) :
    S.comp (S.tensorHom (S.lunit x) (S.lunit y)) (mid4 S S.unit S.unit x y) =
      S.comp (S.lunit (S.tensorObj x y))
        (S.tensorHom (S.lunit S.unit) (S.id (S.tensorObj x y))) := by
  have h : (β_ (𝟙_ (Obj S)) x).hom = (λ_ x).hom ≫ (ρ_ x).inv := by
    rw [← braiding_rightUnitor_assoc, Iso.hom_inv_id, Category.comp_id]
  dsimp only [mid4]
  simp only [S.comp_assoc]
  change (α_ (𝟙_ (Obj S)) (𝟙_ (Obj S)) (x ⊗ y)).hom ≫
    (𝟙_ (Obj S) ◁ (α_ (𝟙_ (Obj S)) x y).inv) ≫
    (𝟙_ (Obj S) ◁ ((β_ (𝟙_ (Obj S)) x).hom ▷ y)) ≫
    (𝟙_ (Obj S) ◁ (α_ x (𝟙_ (Obj S)) y).hom) ≫
    (α_ (𝟙_ (Obj S)) x ((𝟙_ (Obj S)) ⊗ y)).inv ≫
    ((λ_ x).hom ⊗ₘ (λ_ y).hom) =
      ((λ_ (𝟙_ (Obj S))).hom ▷ (x ⊗ y)) ≫ (λ_ (x ⊗ y)).hom
  rw [h]
  monoidal

theorem leftUnit (x y : S.Obj) :
    S.comp (S.lunit (S.tensorObj x y)) (S.assoc S.unit x y) =
      S.tensorHom (S.lunit x) (S.id y) :=
  (MonoidalCategory.leftUnitor_whiskerRight (C := Obj S) x y).symm

theorem repAssoc {a b c d x y z : S.Obj} (f : S.Hom (S.tensorObj a x) y)
    (g : S.Hom (S.tensorObj b y) z) (h : S.Hom (S.tensorObj c z) d) :
    S.comp (S.comp h (S.comp (S.tensorHom (S.id c) g) (S.assoc c b y)))
      (S.comp (S.tensorHom (S.id (S.tensorObj c b)) f) (S.assoc (S.tensorObj c b) a x)) =
    S.comp (S.comp h (S.comp (S.tensorHom (S.id c)
      (S.comp g (S.comp (S.tensorHom (S.id b) f) (S.assoc b a x))))
      (S.assoc c (S.tensorObj b a) x)))
      (S.tensorHom (S.assoc c b a) (S.id x)) := by
  have tw {u v w : S.Obj} (j : S.Hom v w) (k : S.Hom u v) :
      S.tensorHom (S.id c) (S.comp j k) =
        S.comp (S.tensorHom (S.id c) j) (S.tensorHom (S.id c) k) := by
    rw [← S.tensorHom_comp, S.id_comp]
  have hn := S.assoc_nat (S.id c) (S.id b) f
  rw [S.tensorHom_id] at hn
  simp only [tw, ← S.comp_assoc]
  rw [S.comp_assoc (S.assoc c b y), hn, ← S.comp_assoc, ← S.pentagon]

theorem pointwise (X : S.Obj × S.Obj) :
    Nonempty (InvHom S (S.unit, S.unit) (invTensorObj S X (invSwapObj S X))) :=
  ⟨Quot.mk _ ⟨S.tensorObj X.1 X.2, S.runit _, S.comp (S.braid X.1 X.2) (S.runit _)⟩⟩

def zero {x y : S.Obj} (k : S.Hom x y) : InvHom S (S.unit, S.unit) (x, y) :=
  Quot.mk _ ⟨x, S.runit x, S.comp k (S.runit x)⟩

theorem zeroEq {x y : S.Obj} (k : S.Hom x y)
    (r : InvHomRep S (S.unit, S.unit) (x, y))
    (h : S.comp k r.fstHom = r.sndHom) : Quot.mk _ r = zero S k := by
  apply Quot.sound
  refine ⟨S.comp r.fstHom (S.inv (S.runit r.shift)), ?_, ?_⟩
  · rw [S.runit_nat, ← S.comp_assoc, S.inv_comp, S.comp_id]
  · rw [← S.comp_assoc, S.runit_nat, ← S.comp_assoc r.fstHom, S.inv_comp, S.comp_id, h]

theorem cancel {x y z : S.Obj} (f g : S.Hom y z) (j : S.Hom x y)
    (h : S.comp f j = S.comp g j) : f = g := by
  simpa only [← S.comp_assoc, S.comp_inv, S.comp_id] using
    congrArg (fun k => S.comp k (S.inv j)) h

def ratio {x y : S.Obj} (φ : InvHom S (S.unit, S.unit) (x, y)) : S.Hom x y :=
  Quot.liftOn φ (fun r => S.comp r.sndHom (S.inv r.fstHom)) (by
    intro r₁ r₂ h
    obtain ⟨u, hf, hg⟩ := h
    apply cancel S _ _ r₁.fstHom
    calc
      _ = r₁.sndHom := by rw [← S.comp_assoc, S.inv_comp, S.comp_id]
      _ = _ := by rw [← hf, S.comp_assoc, ← S.comp_assoc r₂.sndHom, S.inv_comp, S.comp_id, hg])

theorem zeroFin (φ : InvHom finPermGroupoid ((0 : Nat), (0 : Nat)) ((0 : Nat), (0 : Nat))) :
    φ = zero finPermGroupoid (finPermGroupoid.id (0 : Nat)) := by
  induction φ using Quot.ind with
  | _ r =>
    apply zeroEq
    refine (finPermGroupoid.id_comp r.fstHom).trans ?_
    obtain ⟨s, f, g⟩ := r
    change FinBij s 0 at f g
    cases s with
    | succ n => exact Fin.elim0 (f.toFun ⟨0, Nat.zero_lt_succ n⟩)
    | zero =>
      cases f
      cases g
      dsimp
      congr <;> funext j <;> exact Fin.elim0 j

def transposition : FinBij 2 2 where
  toFun i := ⟨1 - i.val, by omega⟩
  invFun i := ⟨1 - i.val, by omega⟩
  left_inv i := Fin.ext (by dsimp; omega)
  right_inv i := Fin.ext (by dsimp; omega)

end OMA.P_mo_463136

open OMA.P_mo_463136

set_option maxHeartbeats 4000000 in
theorem OMA.solution : type_of% @OMA.S_mo_463136.main := by
  refine ⟨?_, ?_, ?_, pointwise, ?_⟩
  · intro S
    refine ⟨?_, ?_, ?_, fun _ => rfl, ?_, ?_, ?_⟩
    · intro X Y φ
      induction φ using Quot.ind with | _ r =>
      apply Quot.sound
      refine ⟨S.lunit r.shift, ?_, ?_⟩ <;>
        dsimp [invCompRep] <;> rw [S.comp_assoc, S.lunit_nat, ← S.comp_assoc, leftUnit S]
    · intro X Y φ
      induction φ using Quot.ind with | _ r =>
      apply Quot.sound
      refine ⟨S.runit r.shift, ?_, ?_⟩ <;>
        dsimp [invCompRep] <;> rw [← S.triangle]
    · intro W X Y Z χ ψ φ
      induction χ using Quot.ind with | _ h =>
      induction ψ using Quot.ind with | _ g =>
      induction φ using Quot.ind with | _ f =>
      symm
      apply Quot.sound
      exact ⟨S.assoc h.shift g.shift f.shift, (repAssoc S f.fstHom g.fstHom h.fstHom).symm,
        (repAssoc S f.sndHom g.sndHom h.sndHom).symm⟩
    · intro X Y Z ψ φ
      induction ψ using Quot.ind
      induction φ using Quot.ind
      rfl
    · intro X Y φ
      induction φ using Quot.ind
      rfl
    · intro X₁ Y₁ X₂ Y₂ φ₁ φ₂
      induction φ₁ using Quot.ind
      induction φ₂ using Quot.ind
      rfl
  · rintro ⟨η, hn⟩
    let A := finPermGroupoid
    let X : A.Obj × A.Obj := ((0 : Nat), (0 : Nat))
    let Y : A.Obj × A.Obj := ((2 : Nat), (2 : Nat))
    let p : InvHom A X Y := zero A (A.id (2 : Nat))
    let q : InvHom A X Y := zero A transposition
    have hp := hn X Y p
    have hq := hn X Y q
    rw [zeroFin (η X)] at hp hq
    have h := congrArg (fun k => (ratio A (x := (4 : Nat)) (y := (4 : Nat)) k).toFun (0 : Fin 4)) (hp.trans hq.symm)
    exact (by decide : (0 : Fin 4) ≠ 1) h
  · intro S
    constructor
    · refine ⟨fun m => zero S (S.braid m S.unit), ?_⟩
      intro m n f
      apply zeroEq
      dsimp only [invComp, invCompRep, invTensor, invTensorRep, incl1Hom, invSwap,
        invSwapObj, invTensorObj, zero]
      have move {x y z w : S.Obj} (g : S.Hom x y) (h : S.Hom z w) :
          S.comp (S.tensorHom (S.comp g (S.lunit x)) (S.comp h (S.lunit z)))
            (mid4 S S.unit S.unit x z) =
          S.comp (S.tensorHom g h) (S.comp (S.lunit (S.tensorObj x z))
            (S.tensorHom (S.lunit S.unit) (S.id (S.tensorObj x z)))) := by
        rw [← unitMid S x z, S.comp_assoc, ← S.tensorHom_comp]
      have push {x y : S.Obj} (k : S.Hom x y) :
          S.comp k (S.comp (S.lunit x) (S.tensorHom (S.lunit S.unit) (S.id x))) =
          S.comp (S.comp (S.lunit y) (S.tensorHom (S.lunit S.unit) (S.id y)))
            (S.tensorHom (S.id (S.tensorObj S.unit S.unit)) k) := by
        rw [S.comp_assoc, ← S.lunit_nat, ← S.comp_assoc, ← S.tensorHom_comp]
        rw [S.comp_id, S.id_comp, ← S.comp_assoc, ← S.tensorHom_comp, S.id_comp, S.comp_id]
      rw [← S.id_comp (S.lunit S.unit), move, move]
      simp only [S.comp_assoc]
      rw [S.braid_nat f (S.id S.unit)]
      simp only [← S.comp_assoc]
      have slide {w x y : S.Obj} (k : S.Hom x y)
          (j : S.Hom w (S.tensorObj (S.tensorObj S.unit S.unit) x)) :=
        congrArg (fun t => S.comp t j) (push k)
      simp only [← S.comp_assoc] at slide
      rw [slide]
      rw [S.comp_assoc (S.tensorHom (S.id (S.tensorObj S.unit S.unit)) (S.braid m S.unit)),
        ← S.tensorHom_comp, S.id_comp]
    · refine ⟨fun X => zero S (S.id (S.tensorObj X.1 X.2)), ?_⟩
      intro X Y φ
      induction φ using Quot.ind
      apply zeroEq
      dsimp only [invComp, invCompRep, invDiagHom, invDiagObj, zero]
      simp only [S.id_comp]
  · intro M G mul one inv ha hc hu hi i t hg hm h1 ht x
    letI : CommGroup G :=
      { mul := mul, one := one, inv := inv, mul_assoc := ha, mul_comm := hc
        one_mul := hu, mul_one := fun y => (hc y one).trans (hu y)
        inv_mul_cancel := fun y => (hc (inv y) y).trans (hi y) }
    let F : G →* G := { toFun := t, map_one' := h1, map_mul' := hm }
    have hgen (a : M) : F (i a) = (i a)⁻¹ := eq_inv_of_mul_eq_one_right (ht a)
    have hx : F x = x⁻¹ := by
      obtain ⟨a, b, rfl⟩ := hg x
      change F (i a * (i b)⁻¹) = (i a * (i b)⁻¹)⁻¹
      rw [map_mul, map_inv, hgen, hgen, mul_inv_rev, mul_comm]
    change x * F x = 1 ∧ F x = x⁻¹
    exact ⟨hx.symm ▸ hi x, hx⟩
