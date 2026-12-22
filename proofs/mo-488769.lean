import OMAStatements.S_mo_488769
import Mathlib

namespace R488769

open CategoryTheory CategoryTheory.Limits OMA.S_mo_488769

lemma hom_ext' {A B : Loop.{u}} : ∀ (f g : Hom A B), f.toFun = g.toFun → f = g
  | ⟨_, _, _⟩, ⟨_, _, _⟩, rfl => rfl

lemma hom_ext {A B : Loop.{u}} (f g : A ⟶ B) (h : Hom.toFun f = Hom.toFun g) : f = g :=
  hom_ext' f g h

lemma comp_toFun {A B C : Loop.{u}} (f : A ⟶ B) (g : B ⟶ C) :
    Hom.toFun (f ≫ g) = Hom.toFun g ∘ Hom.toFun f := rfl

lemma id_toFun (A : Loop.{u}) : Hom.toFun (𝟙 A) = id := rfl

section limits

variable {J : Type u} [Category.{v} J] (F : J ⥤ Loop.{u})

def LimCarrier : Type u :=
  { x : ∀ j, (F.obj j).carrier // ∀ ⦃j j' : J⦄ (f : j ⟶ j'), Hom.toFun (F.map f) (x j) = x j' }

def limLoop : Loop.{u} where
  carrier := LimCarrier F
  unit := ⟨fun j => (F.obj j).unit, fun _ _ f => (F.map f).map_unit⟩
  op o x y := ⟨fun j => (F.obj j).op o (x.1 j) (y.1 j), fun _ _ f => by
    rw [(F.map f).map_op, x.2 f, y.2 f]⟩
  one_mul x := Subtype.ext (funext fun j => (F.obj j).one_mul _)
  mul_one x := Subtype.ext (funext fun j => (F.obj j).mul_one _)
  mul_ldiv x y := Subtype.ext (funext fun j => (F.obj j).mul_ldiv _ _)
  ldiv_mul x y := Subtype.ext (funext fun j => (F.obj j).ldiv_mul _ _)
  rdiv_mul x y := Subtype.ext (funext fun j => (F.obj j).rdiv_mul _ _)
  mul_rdiv x y := Subtype.ext (funext fun j => (F.obj j).mul_rdiv _ _)

def limCone : Cone F where
  pt := limLoop F
  π :=
    { app := fun j => (⟨fun x => x.1 j, rfl, fun _ _ _ => rfl⟩ : Hom (limLoop F) (F.obj j))
      naturality := fun j j' f => by
        apply hom_ext
        funext x
        exact (x.2 f).symm }

def limIsLimit : IsLimit (limCone F) where
  lift s := (⟨fun y => ⟨fun j => Hom.toFun (s.π.app j) y, fun j j' f => by
      have := congrArg Hom.toFun (s.w f)
      exact congrFun this y⟩,
    Subtype.ext (funext fun j => (s.π.app j).map_unit),
    fun o x y => Subtype.ext (funext fun j => (s.π.app j).map_op o x y)⟩ : Hom s.pt (limLoop F))
  fac s j := by
    apply hom_ext
    rfl
  uniq s m hm := by
    apply hom_ext
    funext y
    apply Subtype.ext
    funext j
    have := congrArg Hom.toFun (hm j)
    exact congrFun this y

end limits

section colimits

variable {J : Type u} [Category.{v} J] (F : J ⥤ Loop.{u})

inductive Term : Type u
  | gen (j : J) (x : (F.obj j).carrier) : Term
  | unit : Term
  | op (o : Op) (a b : Term) : Term

inductive Rel : Term F → Term F → Prop
  | refl (a) : Rel a a
  | symm {a b} : Rel a b → Rel b a
  | trans {a b c} : Rel a b → Rel b c → Rel a c
  | congr (o) {a a' b b'} : Rel a a' → Rel b b' → Rel (.op o a b) (.op o a' b')
  | one_mul (x) : Rel (.op .mul .unit x) x
  | mul_one (x) : Rel (.op .mul x .unit) x
  | mul_ldiv (x y) : Rel (.op .mul x (.op .ldiv x y)) y
  | ldiv_mul (x y) : Rel (.op .ldiv x (.op .mul x y)) y
  | rdiv_mul (x y) : Rel (.op .mul (.op .rdiv x y) y) x
  | mul_rdiv (x y) : Rel (.op .rdiv (.op .mul x y) y) x
  | map {j j' : J} (f : j ⟶ j') (x) : Rel (.gen j' (Hom.toFun (F.map f) x)) (.gen j x)
  | gen_unit (j : J) : Rel (.gen j (F.obj j).unit) .unit
  | gen_op (j : J) (o) (x y) : Rel (.gen j ((F.obj j).op o x y)) (.op o (.gen j x) (.gen j y))

def termSetoid : Setoid (Term F) where
  r := Rel F
  iseqv := ⟨Rel.refl, Rel.symm, Rel.trans⟩

def colimLoop : Loop.{u} where
  carrier := Quotient (termSetoid F)
  unit := Quotient.mk _ .unit
  op o := Quotient.map₂ (Term.op o) (fun _ _ ha _ _ hb => Rel.congr o ha hb)
  one_mul x := Quotient.inductionOn x fun a => Quotient.sound (Rel.one_mul a)
  mul_one x := Quotient.inductionOn x fun a => Quotient.sound (Rel.mul_one a)
  mul_ldiv x y := Quotient.inductionOn₂ x y fun a b => Quotient.sound (Rel.mul_ldiv a b)
  ldiv_mul x y := Quotient.inductionOn₂ x y fun a b => Quotient.sound (Rel.ldiv_mul a b)
  rdiv_mul x y := Quotient.inductionOn₂ x y fun a b => Quotient.sound (Rel.rdiv_mul a b)
  mul_rdiv x y := Quotient.inductionOn₂ x y fun a b => Quotient.sound (Rel.mul_rdiv a b)

def colimCocone : Cocone F where
  pt := colimLoop F
  ι :=
    { app := fun j => (⟨fun x => Quotient.mk _ (Term.gen j x),
        Quotient.sound (Rel.gen_unit j),
        fun o x y => Quotient.sound (Rel.gen_op j o x y)⟩ : Hom (F.obj j) (colimLoop F))
      naturality := fun j j' f => by
        apply hom_ext
        funext x
        exact Quotient.sound (Rel.map f x) }

def eval (s : Cocone F) : Term F → s.pt.carrier
  | .gen j x => Hom.toFun (s.ι.app j) x
  | .unit => s.pt.unit
  | .op o a b => s.pt.op o (eval s a) (eval s b)

lemma eval_rel (s : Cocone F) {a b : Term F} (h : Rel F a b) : eval F s a = eval F s b := by
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | congr o _ _ ih1 ih2 => simp only [eval, ih1, ih2]
  | one_mul x => exact s.pt.one_mul _
  | mul_one x => exact s.pt.mul_one _
  | mul_ldiv x y => exact s.pt.mul_ldiv _ _
  | ldiv_mul x y => exact s.pt.ldiv_mul _ _
  | rdiv_mul x y => exact s.pt.rdiv_mul _ _
  | mul_rdiv x y => exact s.pt.mul_rdiv _ _
  | map f x =>
    have := congrArg Hom.toFun (s.w f)
    exact congrFun this x
  | gen_unit j => exact (s.ι.app j).map_unit
  | gen_op j o x y => exact (s.ι.app j).map_op o x y

def colimIsColimit : IsColimit (colimCocone F) where
  desc s := (⟨Quotient.lift (eval F s) (fun _ _ h => eval_rel F s h), rfl,
    fun o x y => Quotient.inductionOn₂ x y fun _ _ => rfl⟩ : Hom (colimLoop F) s.pt)
  fac s j := by
    apply hom_ext
    rfl
  uniq s m hm := by
    apply hom_ext
    funext q
    induction q using Quotient.inductionOn with
    | h a =>
      show Hom.toFun m (Quotient.mk _ a) = eval F s a
      induction a with
      | gen j x =>
        have := congrArg Hom.toFun (hm j)
        exact congrFun this x
      | unit => exact m.map_unit
      | op o a b iha ihb =>
        have := m.map_op o (Quotient.mk _ a) (Quotient.mk _ b)
        exact this.trans (by rw [iha, ihb]; rfl)

end colimits

end R488769

open CategoryTheory CategoryTheory.Limits in
theorem OMA.solution : type_of% @OMA.S_mo_488769.main := by
  refine ⟨⟨fun J _ => ⟨fun F => HasLimit.mk ⟨R488769.limCone F, R488769.limIsLimit F⟩⟩⟩,
    ⟨fun J _ => ⟨fun F => HasColimit.mk ⟨R488769.colimCocone F, R488769.colimIsColimit F⟩⟩⟩⟩
