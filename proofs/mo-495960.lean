import OMAStatements.S_mo_495960
import Mathlib
-- Credit: @pankajarm

open CategoryTheory CategoryTheory.Limits

namespace OMA.X495960

open OMA.S_mo_495960

section General

variable {E : Type*} [Category E] {F : Type*} [Category F]
  {fStar : E ⥤ F} {fLower : F ⥤ E} (adj : fStar ⊣ fLower)

include adj in
theorem gen_a : (∀ Y, Epi (adj.counit.app Y)) ↔ fLower.Faithful :=
  ⟨fun _ => adj.faithful_R_of_epi_counit_app, fun _ Y => adj.counit_epi_of_R_faithful Y⟩

include adj in
theorem gen_b : (∀ X, Mono (adj.unit.app X)) ↔ fStar.Faithful :=
  ⟨fun _ => adj.faithful_L_of_mono_unit_app, fun _ X => adj.unit_mono_of_L_faithful X⟩

include adj in
theorem gen_c (h : ∀ X, Epi (adj.unit.app X)) : IsIdempotentAdj adj := by
  have hl : fStar.IsLeftAdjoint := ⟨_, ⟨adj⟩⟩
  have h1 : ∀ Y, IsIso (adj.unit.app (fLower.obj Y)) := by
    intro Y
    have : IsSplitMono (adj.unit.app (fLower.obj Y)) :=
      IsSplitMono.mk' ⟨fLower.map (adj.counit.app Y), adj.right_triangle_components Y⟩
    exact isIso_of_epi_of_isSplitMono _
  have h3 : ∀ X, IsIso (fStar.map (adj.unit.app X)) := by
    intro X
    have : IsSplitMono (fStar.map (adj.unit.app X)) :=
      IsSplitMono.mk' ⟨adj.counit.app (fStar.obj X), adj.left_triangle_components X⟩
    exact isIso_of_epi_of_isSplitMono _
  refine ⟨h1, fun Y => ?_, h3, fun X => ?_⟩
  · have : IsIso (adj.unit.app (fLower.obj Y) ≫ fLower.map (adj.counit.app Y)) := by
      rw [adj.right_triangle_components Y]; exact ⟨⟨𝟙 _, by simp, by simp⟩⟩
    exact IsIso.of_isIso_comp_left (adj.unit.app (fLower.obj Y)) _
  · have : IsIso (fStar.map (adj.unit.app X) ≫ adj.counit.app (fStar.obj X)) := by
      rw [adj.left_triangle_components X]; exact ⟨⟨𝟙 _, by simp, by simp⟩⟩
    exact IsIso.of_isIso_comp_left (fStar.map (adj.unit.app X)) _

include adj in
theorem gen_d (h : ∀ Y, Mono (adj.counit.app Y)) : IsIdempotentAdj adj := by
  have hr : fLower.IsRightAdjoint := ⟨_, ⟨adj⟩⟩
  have h4 : ∀ X, IsIso (adj.counit.app (fStar.obj X)) := by
    intro X
    have : IsSplitEpi (adj.counit.app (fStar.obj X)) :=
      IsSplitEpi.mk' ⟨fStar.map (adj.unit.app X), adj.left_triangle_components X⟩
    exact isIso_of_mono_of_isSplitEpi _
  have h2 : ∀ Y, IsIso (fLower.map (adj.counit.app Y)) := by
    intro Y
    have : IsSplitEpi (fLower.map (adj.counit.app Y)) :=
      IsSplitEpi.mk' ⟨adj.unit.app (fLower.obj Y), adj.right_triangle_components Y⟩
    exact isIso_of_mono_of_isSplitEpi _
  refine ⟨fun Y => ?_, h2, fun X => ?_, h4⟩
  · have : IsIso (adj.unit.app (fLower.obj Y) ≫ fLower.map (adj.counit.app Y)) := by
      rw [adj.right_triangle_components Y]; exact ⟨⟨𝟙 _, by simp, by simp⟩⟩
    exact IsIso.of_isIso_comp_right _ (fLower.map (adj.counit.app Y))
  · have : IsIso (fStar.map (adj.unit.app X) ≫ adj.counit.app (fStar.obj X)) := by
      rw [adj.left_triangle_components X]; exact ⟨⟨𝟙 _, by simp, by simp⟩⟩
    exact IsIso.of_isIso_comp_right _ (adj.counit.app (fStar.obj X))

include adj in
theorem gen_e (sη sε : NatStatus) (h1 : SatisfiesStatus adj.unit sη)
    (h2 : SatisfiesStatus adj.counit sε) : Allowed sη sε := by
  rintro (⟨rfl, hε⟩ | ⟨hη, rfl⟩)
  · obtain ⟨hm, hne⟩ := h1
    have hεm : ∀ Y, Mono (adj.counit.app Y) := by
      rcases hε with rfl | rfl
      · intro Y; have := h2 Y; infer_instance
      · exact h2.1
    have hi := gen_d adj hεm
    have hf : fStar.Faithful := (gen_b adj).1 hm
    apply hne
    intro X
    have := hi.2.2.1 X
    exact fStar.epi_of_epi_map inferInstance
  · obtain ⟨hnm, he⟩ := h2
    have hηe : ∀ X, Epi (adj.unit.app X) := by
      rcases hη with rfl | rfl
      · intro X; have := h1 X; infer_instance
      · exact h1.2
    have hi := gen_c adj hηe
    have hf : fLower.Faithful := (gen_a adj).1 he
    apply hnm
    intro Y
    have := hi.2.1 Y
    exact fLower.mono_of_mono_map inferInstance

end General

section Status

theorem monoT {C : Type} [SmallCategory C] {A B : C ⥤ Type} (f : A ⟶ B) :
    Mono f ↔ ∀ c, Function.Injective (f.app c) := by
  rw [NatTrans.mono_iff_mono_app]
  exact forall_congr' fun c => mono_iff_injective _

theorem epiT {C : Type} [SmallCategory C] {A B : C ⥤ Type} (f : A ⟶ B) :
    Epi f ↔ ∀ c, Function.Surjective (f.app c) := by
  rw [NatTrans.epi_iff_epi_app]
  exact forall_congr' fun c => epi_iff_surjective _

theorem isoT {C : Type} [SmallCategory C] {A B : C ⥤ Type} (f : A ⟶ B) :
    IsIso f ↔ ∀ c, Function.Bijective (f.app c) := by
  rw [NatTrans.isIso_iff_isIso_app]
  exact forall_congr' fun c => isIso_iff_bijective _

variable {C D : Type} [SmallCategory C] [SmallCategory D]
  {P Q : (C ⥤ Type) ⥤ (D ⥤ Type)} (α : P ⟶ Q)

theorem st_iso (h : ∀ X c, Function.Bijective ((α.app X).app c)) :
    SatisfiesStatus α .isIso := fun X => (isoT _).2 (h X)

theorem st_smono (h1 : ∀ X c, Function.Injective ((α.app X).app c)) (X0 : C ⥤ Type) (c0 : D)
    (h2 : ¬ Function.Surjective ((α.app X0).app c0)) : SatisfiesStatus α .strictMono :=
  ⟨fun X => (monoT _).2 (h1 X), fun h => h2 ((epiT _).1 (h X0) c0)⟩

theorem st_sepi (X0 : C ⥤ Type) (c0 : D) (h1 : ¬ Function.Injective ((α.app X0).app c0))
    (h2 : ∀ X c, Function.Surjective ((α.app X).app c)) : SatisfiesStatus α .strictEpi :=
  ⟨fun h => h1 ((monoT _).1 (h X0) c0), fun X => (epiT _).2 (h2 X)⟩

theorem st_nei (X0 : C ⥤ Type) (c0 : D) (h1 : ¬ Function.Injective ((α.app X0).app c0))
    (X1 : C ⥤ Type) (c1 : D) (h2 : ¬ Function.Surjective ((α.app X1).app c1)) :
    SatisfiesStatus α .neither :=
  ⟨fun h => h1 ((monoT _).1 (h X0) c0), fun h => h2 ((epiT _).1 (h X1) c1)⟩

end Status

abbrev Realizable (sη sε : NatStatus) : Prop :=
  ∃ (C D : Type) (_ : SmallCategory C) (_ : SmallCategory D)
    (fStar : (C ⥤ Type) ⥤ (D ⥤ Type)) (fLower : (D ⥤ Type) ⥤ (C ⥤ Type))
    (adj : fStar ⊣ fLower),
    PreservesFiniteLimits fStar ∧ SatisfiesStatus adj.unit sη ∧ SatisfiesStatus adj.counit sε

/-! ### Basic objects -/

abbrev Pt := Discrete PUnit
abbrev Two := Discrete Bool
abbrev M2 := SingleObj (ZMod 2)

abbrev pt0 : Pt := ⟨PUnit.unit⟩

theorem pt_map (X : Pt ⥤ Type) (f : pt0 ⟶ pt0) (x : X.obj pt0) : X.map f x = x := by
  have : f = 𝟙 pt0 := Subsingleton.elim _ _
  subst this
  simp

abbrev e0 : SingleObj.star (ZMod 2) ⟶ SingleObj.star (ZMod 2) := (0 : ZMod 2)

theorem zmod2_cases : ∀ m : ZMod 2, m = 0 ∨ m = 1 := by decide

theorem m2_map_one (A : M2 ⥤ Type) {x y : M2} (a : A.obj x) :
    A.map (X := x) (Y := y) (1 : ZMod 2) a = a := by
  have : (1 : ZMod 2) = 𝟙 x := rfl
  rw [this]
  exact Functor.map_id_apply A _ a

theorem m2_map_zero_zero (A : M2 ⥤ Type) {x y z : M2} (a : A.obj x) :
    A.map (X := y) (Y := z) (0 : ZMod 2) (A.map (X := x) (Y := y) (0 : ZMod 2) a) =
      A.map (X := x) (Y := z) (0 : ZMod 2) a := by
  rw [← Functor.map_comp_apply]
  rfl

/-- invariants of an `M2`-set -/
def FixF : (M2 ⥤ Type) ⥤ Type where
  obj A := {a : A.obj (SingleObj.star _) // A.map e0 a = a}
  map {A B} f := TypeCat.ofHom fun a => ⟨f.app _ a.1, by
    rw [← NatTrans.naturality_apply]
    rw [a.2]⟩
  map_id _ := rfl
  map_comp _ _ := rfl

theorem fix_map (A : M2 ⥤ Type) (m : ZMod 2) (a : FixF.obj A) {x y : M2} :
    A.map (X := x) (Y := y) m a.1 = a.1 := by
  rcases zmod2_cases m with rfl | rfl
  · exact a.2
  · exact m2_map_one A a.1

def fixVal (A : M2 ⥤ Type) : (Functor.const M2).obj (FixF.obj A) ⟶ A where
  app _ := TypeCat.ofHom (fun a => a.1)
  naturality x y m := by
    ext a
    exact (fix_map A m a).symm

def constFixAdj : Functor.const M2 ⊣ FixF where
  unit := { app := fun X => TypeCat.ofHom fun x => ⟨x, rfl⟩ }
  counit := { app := fun A => fixVal A }
  left_triangle_components _ := rfl
  right_triangle_components _ := rfl

instance : PreservesLimits FixF := constFixAdj.rightAdjoint_preservesLimits

/-- the regular `M2`-set -/
def regM : M2 ⥤ Type where
  obj _ := ZMod 2
  map {x y} m := TypeCat.ofHom fun n => (show ZMod 2 from m) * n
  map_id _ := by ext n; exact one_mul n
  map_comp f g := by ext n; exact mul_assoc (show ZMod 2 from g) (show ZMod 2 from f) n

/-! ### Example 1 : (isIso, isIso) -/

theorem ex1 : Realizable .isIso .isIso :=
  ⟨Pt, Pt, inferInstance, inferInstance, 𝟭 _, 𝟭 _, Adjunction.id, inferInstance,
    st_iso _ (fun _ _ => Function.bijective_id), st_iso _ (fun _ _ => Function.bijective_id)⟩

/-! ### Example 2 : (isIso, strictMono) -/

def fl2 : (M2 ⥤ Type) ⥤ (Pt ⥤ Type) := FixF ⋙ Functor.const Pt

def unit2 (X : Pt ⥤ Type) : X ⟶ fl2.obj ((Functor.const M2).obj (X.obj pt0)) where
  app j := TypeCat.ofHom fun x => (⟨x, rfl⟩ : FixF.obj _)
  naturality j j' f := by
    rcases j with ⟨⟨⟩⟩; rcases j' with ⟨⟨⟩⟩
    ext x; exact Subtype.ext (pt_map X f x)

def adj2 : ((evaluation Pt Type).obj pt0 ⋙ Functor.const M2) ⊣ fl2 where
  unit := { app := fun X => unit2 X }
  counit := { app := fun A => fixVal A }
  left_triangle_components _ := rfl
  right_triangle_components _ := rfl

theorem ex2 : Realizable .isIso .strictMono :=
  ⟨Pt, M2, inferInstance, inferInstance, _, _, adj2, inferInstance,
    st_iso _ (fun X c => ⟨fun a b h => congrArg Subtype.val h, fun y => ⟨y.1, rfl⟩⟩),
    st_smono _ (fun X c => fun a b h => Subtype.ext h) regM (SingleObj.star _) (by
      rintro h
      obtain ⟨a, ha⟩ := h (1 : ZMod 2)
      have h1 := a.2
      have h2 : (1 : ZMod 2) = 0 := by
        rw [← ha]
        have h3 : ∀ n : ZMod 2, (0 : ZMod 2) * n = 0 := fun n => zero_mul n
        exact h1.symm.trans (h3 a.1)
      exact absurd h2 (by decide))⟩

/-! ### The arrow category `Bool` -/

def arrObj (S T : Type) : Bool → Type
  | false => S
  | true => T

theorem bool_no_hom (f : true ⟶ false) : False := by
  have h := leOfHom f
  revert h
  decide

def arrMap {S T : Type} (g : S → T) : ∀ {b b' : Bool}, (b ⟶ b') → arrObj S T b → arrObj S T b'
  | false, false, _ => id
  | false, true, _ => g
  | true, true, _ => id
  | true, false, f => (bool_no_hom f).elim

def arrF {S T : Type} (g : S → T) : Bool ⥤ Type where
  obj := arrObj S T
  map f := TypeCat.ofHom (arrMap g f)
  map_id b := by cases b <;> rfl
  map_comp {a b c} f h := by
    cases a <;> cases b <;> cases c <;>
      first | rfl | exact (bool_no_hom f).elim | exact (bool_no_hom h).elim

theorem bool_map_id (Y : Bool ⥤ Type) {b : Bool} (f : b ⟶ b) (y : Y.obj b) : Y.map f y = y := by
  have : f = 𝟙 b := Subsingleton.elim _ _
  subst this
  simp

def toArr (Y : Bool ⥤ Type) : (Functor.const Bool).obj (Y.obj false) ⟶ Y where
  app d := Y.map (homOfLE (Bool.false_le d))
  naturality d d' f := by
    ext y
    show Y.map _ y = Y.map f (Y.map _ y)
    rw [← Functor.map_comp_apply]
    rfl

theorem toArr_not_inj : ¬ Function.Injective ((toArr (arrF (fun _ : Bool => ()))).app true) := by
  intro h
  have h1 : (true : Bool) = false := @h true false rfl
  exact Bool.noConfusion h1

theorem toArr_not_surj : ¬ Function.Surjective ((toArr (arrF (fun e : Empty => ()))).app true) := by
  intro h
  obtain ⟨e, -⟩ := h ()
  exact e.elim

/-! ### Example 3 : (isIso, neither) -/

def fl3 : (Bool ⥤ Type) ⥤ (Pt ⥤ Type) := (evaluation Bool Type).obj false ⋙ Functor.const Pt

def unit3 (X : Pt ⥤ Type) : X ⟶ fl3.obj ((Functor.const Bool).obj (X.obj pt0)) where
  app j := TypeCat.ofHom fun x => x
  naturality j j' f := by
    rcases j with ⟨⟨⟩⟩; rcases j' with ⟨⟨⟩⟩
    ext x; exact pt_map X f x

def counit3 : (fl3 ⋙ (evaluation Pt Type).obj pt0 ⋙ Functor.const Bool) ⟶ 𝟭 _ where
  app Y := toArr Y
  naturality X Y f := by
    ext d y
    exact (NatTrans.naturality_apply f _ y).symm

def adj3 : ((evaluation Pt Type).obj pt0 ⋙ Functor.const Bool) ⊣ fl3 where
  unit := { app := fun X => unit3 X }
  counit := counit3
  left_triangle_components X := by
    ext d x
    rfl
  right_triangle_components Y := by
    ext j y
    exact bool_map_id Y _ y

theorem ex3 : Realizable .isIso .neither :=
  ⟨Pt, Bool, inferInstance, inferInstance, _, _, adj3, inferInstance,
    st_iso _ (fun X c => ⟨fun a b h => h, fun y => ⟨y, rfl⟩⟩),
    st_nei _ _ _ toArr_not_inj _ _ toArr_not_surj⟩

/-! ### Example 4 : (strictMono, strictEpi) -/

def coindF (S : Type) : M2 ⥤ Type where
  obj _ := ZMod 2 → S
  map m := TypeCat.ofHom fun φ n => φ (n * (show ZMod 2 from m))
  map_id _ := by ext φ n; exact congrArg φ (mul_one n)
  map_comp f g := by
    ext φ n
    exact congrArg φ (mul_assoc n (show ZMod 2 from g) (show ZMod 2 from f)).symm

def fl4 : (Pt ⥤ Type) ⥤ (M2 ⥤ Type) where
  obj X := coindF (X.obj pt0)
  map f := { app := fun _ => TypeCat.ofHom fun φ n => f.app pt0 (φ n) }

def unit4 (A : M2 ⥤ Type) : A ⟶ coindF (A.obj (SingleObj.star _)) where
  app x := TypeCat.ofHom fun a n => A.map (show x ⟶ SingleObj.star _ from n) a
  naturality x y m := by
    ext a
    funext n
    exact (Functor.map_comp_apply A m (show _ ⟶ SingleObj.star _ from n) a).symm

def counit4 (X : Pt ⥤ Type) : (Functor.const Pt).obj (ZMod 2 → X.obj pt0) ⟶ X where
  app j := TypeCat.ofHom fun φ => φ 1
  naturality j j' f := by
    rcases j with ⟨⟨⟩⟩; rcases j' with ⟨⟨⟩⟩
    ext φ; exact (pt_map X f _).symm

def unitNT4 : 𝟭 (M2 ⥤ Type) ⟶
    ((evaluation M2 Type).obj (SingleObj.star _) ⋙ Functor.const Pt) ⋙ fl4 where
  app A := unit4 A
  naturality X Y f := by
    ext x a
    funext n
    exact (NatTrans.naturality_apply f _ a).symm

def adj4 : ((evaluation M2 Type).obj (SingleObj.star _) ⋙ Functor.const Pt) ⊣ fl4 where
  unit := unitNT4
  counit := { app := fun X => counit4 X }
  left_triangle_components A := by
    ext j a
    exact m2_map_one A a
  right_triangle_components X := by
    ext x φ
    funext n
    exact congrArg φ (one_mul n)

theorem ex4 : Realizable .strictMono .strictEpi :=
  ⟨M2, Pt, inferInstance, inferInstance, _, _, adj4, inferInstance,
    st_smono _ (fun A c a b h => by
        have h1 : A.map (show c ⟶ SingleObj.star _ from (1 : ZMod 2)) a =
            A.map (show c ⟶ SingleObj.star _ from (1 : ZMod 2)) b := congrFun h 1
        rwa [m2_map_one, m2_map_one] at h1)
      regM (SingleObj.star _) (by
        intro h
        obtain ⟨a, ha⟩ := h (fun _ => (1 : ZMod 2))
        have h0 := congrFun ha 0
        have h3 : ∀ n : ZMod 2, (0 : ZMod 2) * n = 0 := fun n => zero_mul n
        have h4 : (0 : ZMod 2) = 1 := (h3 a).symm.trans h0
        exact absurd h4 (by decide)),
    st_sepi _ ((Functor.const Pt).obj (ZMod 2)) pt0 (by
        intro h
        have h5 := @h (fun n => n) (fun _ => (1 : ZMod 2)) rfl
        have h6 := congrFun h5 0
        exact absurd h6 (by decide))
      (fun X c x => ⟨fun _ => x, rfl⟩)⟩

/-! ### Example 5 : (strictMono, neither) -/

def prodE : (Two ⥤ Type) ⥤ Type where
  obj B := B.obj ⟨false⟩ × B.obj ⟨true⟩
  map f := TypeCat.ofHom fun p => (f.app _ p.1, f.app _ p.2)

def fl5 : (Two ⥤ Type) ⥤ (Pt ⥤ Type) := prodE ⋙ Functor.const Pt

def projT (B : Two ⥤ Type) : ∀ d : Two, B.obj ⟨false⟩ × B.obj ⟨true⟩ → B.obj d
  | ⟨false⟩ => Prod.fst
  | ⟨true⟩ => Prod.snd

def unitNT5 : 𝟭 (Pt ⥤ Type) ⟶ ((evaluation Pt Type).obj pt0 ⋙ Functor.const Two) ⋙ fl5 where
  app X := Discrete.natTrans fun j => TypeCat.ofHom fun x => ((x, x) : X.obj pt0 × X.obj pt0)
  naturality X Y f := by
    ext j x
    rfl

def counitNT5 : (fl5 ⋙ (evaluation Pt Type).obj pt0 ⋙ Functor.const Two) ⟶ 𝟭 _ where
  app B := Discrete.natTrans fun d => TypeCat.ofHom (projT B d)
  naturality X Y f := by
    ext d p
    rcases d with ⟨_ | _⟩ <;> rfl

def adj5 : ((evaluation Pt Type).obj pt0 ⋙ Functor.const Two) ⊣ fl5 where
  unit := unitNT5
  counit := counitNT5
  left_triangle_components X := by
    ext d x
    rcases d with ⟨_ | _⟩ <;> rfl
  right_triangle_components B := by
    ext j p
    rfl

def B01 : Two ⥤ Type := Discrete.functor (fun b : Bool => cond b Unit Empty)

theorem ex5 : Realizable .strictMono .neither :=
  ⟨Pt, Two, inferInstance, inferInstance, _, _, adj5, inferInstance,
    st_smono _ (fun X c a b h => congrArg Prod.fst h) ((Functor.const Pt).obj Bool) pt0 (by
      intro h
      obtain ⟨a, ha⟩ := h ((true, false) : Bool × Bool)
      have h1 := congrArg Prod.fst ha
      have h2 := congrArg Prod.snd ha
      exact Bool.noConfusion (h1.symm.trans h2)),
    st_nei _ ((Functor.const Two).obj Bool) ⟨true⟩ (by
        intro h
        have h1 := congrArg Prod.fst (@h ((true, true) : Bool × Bool) ((false, true) : Bool × Bool) rfl)
        exact Bool.noConfusion h1)
      B01 ⟨true⟩ (by
        intro h
        obtain ⟨p, -⟩ := h ()
        exact p.1.elim)⟩

/-! ### Example 6 : (strictEpi, isIso) -/

theorem m2_map_zero_comp (A : M2 ⥤ Type) {x y z : M2} (m : x ⟶ y) (a : A.obj x) :
    A.map (show y ⟶ z from (0 : ZMod 2)) (A.map m a) = A.map (show x ⟶ z from (0 : ZMod 2)) a := by
  rw [← Functor.map_comp_apply]
  have e : (m ≫ (show y ⟶ z from (0 : ZMod 2))) = (show x ⟶ z from (0 : ZMod 2)) :=
    zero_mul (show ZMod 2 from m)
  rw [e]

def retr (A : M2 ⥤ Type) : A ⟶ (Functor.const M2).obj (FixF.obj A) where
  app x := TypeCat.ofHom fun a => ⟨A.map (show x ⟶ SingleObj.star _ from (0 : ZMod 2)) a,
    m2_map_zero_zero A a⟩
  naturality x y m := by
    ext a
    exact Subtype.ext (m2_map_zero_comp A m a)

theorem retr_surj (A : M2 ⥤ Type) (c : M2) : Function.Surjective ((retr A).app c) :=
  fun p => ⟨p.1, Subtype.ext p.2⟩

theorem retr_not_inj : ¬ Function.Injective ((retr regM).app (SingleObj.star _)) := by
  intro h
  have h1 : (0 : ZMod 2) = 1 := @h (0 : ZMod 2) (1 : ZMod 2) (Subtype.ext (by
    show (0 : ZMod 2) * 0 = 0 * 1
    decide))
  exact absurd h1 (by decide)

def fl6 : (Pt ⥤ Type) ⥤ (M2 ⥤ Type) := (evaluation Pt Type).obj pt0 ⋙ Functor.const M2

def unitNT6 : 𝟭 (M2 ⥤ Type) ⟶ (FixF ⋙ Functor.const Pt) ⋙ fl6 where
  app A := retr A
  naturality X Y f := by
    ext x a
    apply Subtype.ext
    exact (NatTrans.naturality_apply f (show x ⟶ SingleObj.star _ from (0 : ZMod 2)) a).symm

def counitNT6 : (fl6 ⋙ FixF ⋙ Functor.const Pt) ⟶ 𝟭 _ where
  app X := Discrete.natTrans fun j => TypeCat.ofHom fun p => p.1
  naturality X Y f := by
    ext j p
    rfl

def adj6 : (FixF ⋙ Functor.const Pt) ⊣ fl6 where
  unit := unitNT6
  counit := counitNT6
  left_triangle_components A := by
    ext j p
    exact Subtype.ext p.2
  right_triangle_components X := by
    ext x y
    rfl

theorem ex6 : Realizable .strictEpi .isIso :=
  ⟨M2, Pt, inferInstance, inferInstance, _, _, adj6, inferInstance,
    st_sepi _ regM (SingleObj.star _) retr_not_inj (fun A c => retr_surj A c),
    st_iso _ (fun X c => ⟨fun a b h => Subtype.ext h, fun y => ⟨⟨y, rfl⟩, rfl⟩⟩)⟩

/-! ### Example 7 : (strictEpi, strictMono) -/

def fl7 : (M2 ⥤ Type) ⥤ (M2 ⥤ Type) := FixF ⋙ Functor.const M2

def unit7 (A : M2 ⥤ Type) :
    A ⟶ (Functor.const M2).obj (FixF.obj ((Functor.const M2).obj (FixF.obj A))) where
  app x := TypeCat.ofHom fun a => ⟨(retr A).app x a, rfl⟩
  naturality x y m := by
    ext a
    exact Subtype.ext (Subtype.ext (m2_map_zero_comp A m a))

def unitNT7 : 𝟭 (M2 ⥤ Type) ⟶ (FixF ⋙ Functor.const M2) ⋙ fl7 where
  app A := unit7 A
  naturality X Y f := by
    ext x a
    apply Subtype.ext
    apply Subtype.ext
    exact (NatTrans.naturality_apply f (show x ⟶ SingleObj.star _ from (0 : ZMod 2)) a).symm

def counit7 (B : M2 ⥤ Type) :
    (Functor.const M2).obj (FixF.obj ((Functor.const M2).obj (FixF.obj B))) ⟶ B where
  app x := TypeCat.ofHom fun p => p.1.1
  naturality x y m := by
    ext p
    exact (fix_map B m p.1).symm

def counitNT7 : (fl7 ⋙ FixF ⋙ Functor.const M2) ⟶ 𝟭 _ where
  app B := counit7 B
  naturality X Y f := by
    ext x p
    rfl

def adj7 : (FixF ⋙ Functor.const M2) ⊣ fl7 where
  unit := unitNT7
  counit := counitNT7
  left_triangle_components A := by
    ext j p
    exact Subtype.ext p.2
  right_triangle_components X := by
    ext x y
    rfl

theorem ex7 : Realizable .strictEpi .strictMono :=
  ⟨M2, M2, inferInstance, inferInstance, _, _, adj7, inferInstance,
    st_sepi _ regM (SingleObj.star _) (by
        intro h
        apply retr_not_inj
        intro a b hab
        apply h
        exact congrArg (fun p => (⟨p, rfl⟩ : FixF.obj ((Functor.const M2).obj _))) hab)
      (fun A c p => ⟨p.1.1, Subtype.ext (Subtype.ext p.1.2)⟩),
    st_smono _ (fun X c a b h => Subtype.ext (Subtype.ext h)) regM (SingleObj.star _) (by
      rintro h
      obtain ⟨a, ha⟩ := h (1 : ZMod 2)
      have h1 := a.1.2
      have h2 : (1 : ZMod 2) = 0 := by
        rw [← ha]
        have h3 : ∀ n : ZMod 2, (0 : ZMod 2) * n = 0 := fun n => zero_mul n
        exact h1.symm.trans (h3 a.1.1)
      exact absurd h2 (by decide))⟩

/-! ### Example 8 : (strictEpi, neither) -/

def fl8 : (Bool ⥤ Type) ⥤ (M2 ⥤ Type) := (evaluation Bool Type).obj false ⋙ Functor.const M2

def unitNT8 : 𝟭 (M2 ⥤ Type) ⟶ (FixF ⋙ Functor.const Bool) ⋙ fl8 where
  app A := retr A
  naturality X Y f := by
    ext x a
    apply Subtype.ext
    exact (NatTrans.naturality_apply f (show x ⟶ SingleObj.star _ from (0 : ZMod 2)) a).symm

def counit8 (Y : Bool ⥤ Type) :
    (Functor.const Bool).obj (FixF.obj ((Functor.const M2).obj (Y.obj false))) ⟶ Y :=
  (Functor.const Bool).map (TypeCat.ofHom fun p => p.1) ≫ toArr Y

def counitNT8 : (fl8 ⋙ FixF ⋙ Functor.const Bool) ⟶ 𝟭 _ where
  app Y := counit8 Y
  naturality X Y f := by
    ext d p
    exact (NatTrans.naturality_apply f _ p.1).symm

def adj8 : (FixF ⋙ Functor.const Bool) ⊣ fl8 where
  unit := unitNT8
  counit := counitNT8
  left_triangle_components A := by
    ext j p
    exact Subtype.ext p.2
  right_triangle_components Y := by
    ext x y
    exact bool_map_id Y _ y

theorem ex8 : Realizable .strictEpi .neither :=
  ⟨M2, Bool, inferInstance, inferInstance, _, _, adj8, inferInstance,
    st_sepi _ regM (SingleObj.star _) retr_not_inj (fun A c => retr_surj A c),
    st_nei _ (arrF (fun _ : Bool => ())) true (by
        intro h
        have h1 := congrArg Subtype.val
          (@h (⟨true, rfl⟩ : FixF.obj ((Functor.const M2).obj Bool))
            (⟨false, rfl⟩ : FixF.obj ((Functor.const M2).obj Bool)) rfl)
        exact Bool.noConfusion h1)
      (arrF (fun e : Empty => ())) true (by
        intro h
        obtain ⟨p, -⟩ := h ()
        exact p.1.elim)⟩

/-! ### Examples on `Two` -/

def dh {b : Two} (h : b.as = true) : b ⟶ (⟨true⟩ : Two) := eqToHom (Discrete.ext h)

theorem two_map_self (A : Two ⥤ Type) {d : Two} (f : d ⟶ d) (a : A.obj d) : A.map f a = a := by
  have : f = 𝟙 d := Subsingleton.elim _ _
  subst this
  simp

theorem two_not_inj : ¬ Function.Injective
    (fun (a : Bool) (h : false = true) => (Bool.noConfusion h : Bool)) := by
  intro h
  have := @h true false (funext fun e => Bool.noConfusion e)
  exact Bool.noConfusion this

/-! ### Example 9 : (neither, isIso) -/

def fl9 : (Pt ⥤ Type) ⥤ (Two ⥤ Type) where
  obj X := Discrete.functor (fun b : Bool => b = true → X.obj pt0)
  map f := Discrete.natTrans fun d => TypeCat.ofHom fun φ h => f.app pt0 (φ h)

def unitNT9 : 𝟭 (Two ⥤ Type) ⟶ ((evaluation Two Type).obj ⟨true⟩ ⋙ Functor.const Pt) ⋙ fl9 where
  app A := Discrete.natTrans fun d => TypeCat.ofHom fun a h => A.map (dh h) a
  naturality X Y f := by
    ext d a
    funext h
    exact (NatTrans.naturality_apply f (dh h) a).symm

def counitNT9 : (fl9 ⋙ (evaluation Two Type).obj ⟨true⟩ ⋙ Functor.const Pt) ⟶ 𝟭 _ where
  app X := Discrete.natTrans fun j => TypeCat.ofHom fun φ => φ rfl
  naturality X Y f := by
    ext j φ
    rfl

def adj9 : ((evaluation Two Type).obj ⟨true⟩ ⋙ Functor.const Pt) ⊣ fl9 where
  unit := unitNT9
  counit := counitNT9
  left_triangle_components A := by
    ext j a
    exact two_map_self A _ a
  right_triangle_components X := by
    ext d φ
    rcases d with ⟨_ | _⟩
    · funext h; cases h
    · funext h; exact congrFun (two_map_self (fl9.obj X) (dh rfl) φ) rfl

theorem ex9 : Realizable .neither .isIso :=
  ⟨Two, Pt, inferInstance, inferInstance, _, _, adj9, inferInstance,
    st_nei _ ((Functor.const Two).obj Bool) ⟨false⟩ (by
        intro h
        have := @h true false (funext fun e => Bool.noConfusion e)
        exact Bool.noConfusion this)
      B01 ⟨false⟩ (by
        intro h
        obtain ⟨p, -⟩ := h (fun e => Bool.noConfusion e)
        exact p.elim),
    st_iso _ (fun X c => ⟨fun a b e => funext fun _ => e, fun y => ⟨fun _ => y, rfl⟩⟩)⟩

/-! ### Example 10 : (neither, strictMono) -/

def fl10 : (M2 ⥤ Type) ⥤ (Two ⥤ Type) where
  obj B := Discrete.functor (fun b : Bool => b = true → FixF.obj B)
  map f := Discrete.natTrans fun d => TypeCat.ofHom fun φ h => FixF.map f (φ h)

def unitNT10 : 𝟭 (Two ⥤ Type) ⟶ ((evaluation Two Type).obj ⟨true⟩ ⋙ Functor.const M2) ⋙ fl10 where
  app A := Discrete.natTrans fun d => TypeCat.ofHom fun a h =>
    (⟨A.map (dh h) a, rfl⟩ : FixF.obj ((Functor.const M2).obj (A.obj ⟨true⟩)))
  naturality X Y f := by
    ext d a
    funext h
    apply Subtype.ext
    exact (NatTrans.naturality_apply f (dh h) a).symm

def counit10 (B : M2 ⥤ Type) : (Functor.const M2).obj (true = true → FixF.obj B) ⟶ B where
  app _ := TypeCat.ofHom fun φ => (φ rfl).1
  naturality x y m := by
    ext φ
    exact (fix_map B m (φ rfl)).symm

def counitNT10 : (fl10 ⋙ (evaluation Two Type).obj ⟨true⟩ ⋙ Functor.const M2) ⟶ 𝟭 _ where
  app B := counit10 B
  naturality X Y f := by
    ext j φ
    rfl

def adj10 : ((evaluation Two Type).obj ⟨true⟩ ⋙ Functor.const M2) ⊣ fl10 where
  unit := unitNT10
  counit := counitNT10
  left_triangle_components A := by
    ext j a
    exact two_map_self A _ a
  right_triangle_components X := by
    ext d φ
    rcases d with ⟨_ | _⟩
    · funext h; cases h
    · funext h
      apply Subtype.ext
      exact congrArg Subtype.val (congrFun (two_map_self (fl10.obj X) (dh rfl) φ) rfl)

theorem ex10 : Realizable .neither .strictMono :=
  ⟨Two, M2, inferInstance, inferInstance, _, _, adj10, inferInstance,
    st_nei _ ((Functor.const Two).obj Bool) ⟨false⟩ (by
        intro h
        have := @h true false (funext fun e => Bool.noConfusion e)
        exact Bool.noConfusion this)
      B01 ⟨false⟩ (by
        intro h
        obtain ⟨p, -⟩ := h (fun e => Bool.noConfusion e)
        exact p.elim),
    st_smono _ (fun X c a b e => funext fun _ => Subtype.ext e) regM (SingleObj.star _) (by
      rintro h
      obtain ⟨φ, hφ⟩ := h (1 : ZMod 2)
      have h1 := (φ rfl).2
      have h2 : (1 : ZMod 2) = 0 := by
        rw [← hφ]
        have h3 : ∀ n : ZMod 2, (0 : ZMod 2) * n = 0 := fun n => zero_mul n
        exact h1.symm.trans (h3 (φ rfl).1)
      exact absurd h2 (by decide))⟩

/-! ### Example 12 : (neither, neither) -/

def fl12 : (Two ⥤ Type) ⥤ (Two ⥤ Type) where
  obj B := Discrete.functor (fun b : Bool => b = true → B.obj ⟨false⟩ × B.obj ⟨true⟩)
  map f := Discrete.natTrans fun d => TypeCat.ofHom fun φ h => prodE.map f (φ h)

def unitNT12 : 𝟭 (Two ⥤ Type) ⟶ ((evaluation Two Type).obj ⟨true⟩ ⋙ Functor.const Two) ⋙ fl12 where
  app A := Discrete.natTrans fun d => TypeCat.ofHom fun a h => (A.map (dh h) a, A.map (dh h) a)
  naturality X Y f := by
    ext d a
    funext h
    apply Prod.ext
    · exact (NatTrans.naturality_apply f (dh h) a).symm
    · exact (NatTrans.naturality_apply f (dh h) a).symm

def counitNT12 : (fl12 ⋙ (evaluation Two Type).obj ⟨true⟩ ⋙ Functor.const Two) ⟶ 𝟭 _ where
  app B := Discrete.natTrans fun d => TypeCat.ofHom fun φ => projT B d (φ rfl)
  naturality X Y f := by
    ext d φ
    rcases d with ⟨_ | _⟩ <;> rfl

def adj12 : ((evaluation Two Type).obj ⟨true⟩ ⋙ Functor.const Two) ⊣ fl12 where
  unit := unitNT12
  counit := counitNT12
  left_triangle_components A := by
    ext d a
    rcases d with ⟨_ | _⟩ <;> exact two_map_self A _ a
  right_triangle_components B := by
    ext d φ
    rcases d with ⟨_ | _⟩
    · funext h; cases h
    · funext h
      have e := congrFun (two_map_self (fl12.obj B) (dh rfl) φ) rfl
      exact Prod.ext (congrArg Prod.fst e) (congrArg Prod.snd e)

theorem ex12 : Realizable .neither .neither :=
  ⟨Two, Two, inferInstance, inferInstance, _, _, adj12, inferInstance,
    st_nei _ ((Functor.const Two).obj Bool) ⟨false⟩ (by
        intro h
        exact Bool.noConfusion (@h true false (funext fun e => Bool.noConfusion e)))
      B01 ⟨false⟩ (by
        intro h
        obtain ⟨p, -⟩ := h (fun e => Bool.noConfusion e)
        exact p.elim),
    st_nei _ ((Functor.const Two).obj Bool) ⟨true⟩ (by
        intro h
        have := congrFun (@h (fun _ => ((true, true) : Bool × Bool))
          (fun _ => ((false, true) : Bool × Bool)) rfl) rfl
        exact Bool.noConfusion (congrArg Prod.fst this))
      B01 ⟨true⟩ (by
        intro h
        obtain ⟨φ, -⟩ := h ()
        exact (φ rfl).1.elim)⟩

/-! ### Example 11 : (neither, strictEpi) -/

abbrev C11 := Two × M2

abbrev top : C11 := (⟨true⟩, SingleObj.star _)

def tH {p : C11} (h : p.1.as = true) (n : ZMod 2) : p ⟶ top :=
  (dh h, (show p.2 ⟶ SingleObj.star (ZMod 2) from n))

theorem tH_comp {p q : C11} (f : p ⟶ q) (h : q.1.as = true) (n : ZMod 2) :
    f ≫ tH h n = tH ((Discrete.eq_of_hom f.1).trans h) (n * (show ZMod 2 from f.2)) :=
  Prod.ext (Subsingleton.elim _ _) rfl

theorem tH_one : tH (p := top) rfl 1 = 𝟙 top :=
  Prod.ext (Subsingleton.elim _ _) rfl

def coind11 (S : Type) : C11 ⥤ Type where
  obj p := p.1.as = true → ZMod 2 → S
  map {p q} f := TypeCat.ofHom fun φ h n =>
    φ ((Discrete.eq_of_hom f.1).trans h) (n * (show ZMod 2 from f.2))
  map_id p := by
    ext φ h n
    exact congrArg (φ h) (mul_one n)
  map_comp f g := by
    ext φ h n
    exact congrArg (φ _) (mul_assoc n (show ZMod 2 from g.2) (show ZMod 2 from f.2)).symm

def fl11 : (Pt ⥤ Type) ⥤ (C11 ⥤ Type) where
  obj X := coind11 (X.obj pt0)
  map f := { app := fun _ => TypeCat.ofHom fun φ h n => f.app pt0 (φ h n) }

def unit11 (A : C11 ⥤ Type) : A ⟶ coind11 (A.obj top) where
  app p := TypeCat.ofHom fun a h n => A.map (tH h n) a
  naturality p q f := by
    ext a
    funext h n
    show A.map (tH h n) (A.map f a) = A.map (tH _ _) a
    rw [← Functor.map_comp_apply, tH_comp]

def unitNT11 : 𝟭 (C11 ⥤ Type) ⟶ ((evaluation C11 Type).obj top ⋙ Functor.const Pt) ⋙ fl11 where
  app A := unit11 A
  naturality X Y f := by
    ext p a
    funext h n
    exact (NatTrans.naturality_apply f (tH h n) a).symm

def counitNT11 : (fl11 ⋙ (evaluation C11 Type).obj top ⋙ Functor.const Pt) ⟶ 𝟭 _ where
  app X := Discrete.natTrans fun j => TypeCat.ofHom fun φ => φ rfl 1
  naturality X Y f := by
    ext j φ
    rfl

def adj11 : ((evaluation C11 Type).obj top ⋙ Functor.const Pt) ⊣ fl11 where
  unit := unitNT11
  counit := counitNT11
  left_triangle_components A := by
    ext j a
    show A.map (tH rfl 1) a = a
    rw [tH_one]
    simp
  right_triangle_components X := by
    ext p φ
    funext h n
    exact congrArg (φ h) (one_mul n)

def A11 : C11 ⥤ Type := CategoryTheory.Prod.fst Two M2 ⋙ B01

theorem ex11 : Realizable .neither .strictEpi :=
  ⟨C11, Pt, inferInstance, inferInstance, _, _, adj11, inferInstance,
    st_nei _ ((Functor.const C11).obj Bool) (⟨false⟩, SingleObj.star _) (by
        intro h
        exact Bool.noConfusion (@h true false (funext fun e => Bool.noConfusion e)))
      A11 (⟨false⟩, SingleObj.star _) (by
        intro h
        obtain ⟨p, -⟩ := h (fun e => Bool.noConfusion e)
        exact p.elim),
    st_sepi _ ((Functor.const Pt).obj (ZMod 2)) pt0 (by
        intro h
        have e := @h (fun _ n => n) (fun _ _ => (1 : ZMod 2)) rfl
        have e2 := congrFun (congrFun e rfl) 0
        exact absurd e2 (by decide))
      (fun X c x => ⟨fun _ _ => x, rfl⟩)⟩

end OMA.X495960

theorem OMA.solution : type_of% @OMA.S_mo_495960.main := by
  refine ⟨fun E F _ _ _ _ fStar fLower adj => ⟨OMA.X495960.gen_a adj, OMA.X495960.gen_b adj,
    OMA.X495960.gen_c adj, OMA.X495960.gen_d adj, OMA.X495960.gen_e adj⟩, fun sη sε => ?_⟩
  constructor
  · intro hA
    cases sη <;> cases sε <;>
      first
      | exact OMA.X495960.ex1 | exact OMA.X495960.ex2 | exact OMA.X495960.ex3
      | exact OMA.X495960.ex4 | exact OMA.X495960.ex5 | exact OMA.X495960.ex6
      | exact OMA.X495960.ex7 | exact OMA.X495960.ex8 | exact OMA.X495960.ex9
      | exact OMA.X495960.ex10 | exact OMA.X495960.ex11 | exact OMA.X495960.ex12
      | exact (hA (Or.inl ⟨rfl, Or.inl rfl⟩)).elim
      | exact (hA (Or.inl ⟨rfl, Or.inr rfl⟩)).elim
      | exact (hA (Or.inr ⟨Or.inl rfl, rfl⟩)).elim
      | exact (hA (Or.inr ⟨Or.inr rfl, rfl⟩)).elim
  · rintro ⟨C, D, _, _, fs, fl, adj, -, h1, h2⟩
    exact OMA.X495960.gen_e adj sη sε h1 h2
