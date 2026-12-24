import OMAStatements.S_mo_414012

open OMA.S_mo_414012
open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor Opposite

namespace OMA.P_mo_414012
universe u v w

abbrev T := OMA.S_mo_414012.Total.{u}
abbrev U := PUnit.{u+1}
abbrev B := ULift.{u} Bool

def obj (X Y : Type u) : T.{u} where
  base := (Functor.const _).obj X
  fiber := (Functor.const _).obj Y

def nt {I : Type*} {F G : (Discrete I)ᵒᵖ ⥤ Type u}
    (a : ∀ i, F.obj i → G.obj i) : F ⟶ G where
  app := fun i => TypeCat.ofHom (a i)
  naturality := by
    intro i j f
    have e : i = j := congrArg (fun x => op (Discrete.mk x)) (Discrete.eq_of_hom f.unop).symm
    subst j
    have : f = 𝟙 _ := Subsingleton.elim _ _
    subst f
    simp

def mkH {X Y : T.{u}} (a : ∀ i, X.base.obj i → Y.base.obj i)
    (b : ∀ i : Index X.base, X.fiber.obj i →
      Y.fiber.obj ((indexMap (nt a)).obj i)) : X ⟶ Y :=
  ⟨nt a, nt b⟩

def ch {X Y X' Y' : Type u} (f : X → X') (g : Y → Y') :
    obj X Y ⟶ obj X' Y' := mkH (fun _ => f) (fun _ => g)

def ix {X : Base.{u}} (x : Carrier X) : Index X := op ⟨⟨⟨⟨x⟩⟩⟩⟩

lemma totalExt {X Y : T.{u}} (f g : X ⟶ Y)
    (a : ∀ i x, f.base.app i x = g.base.app i x)
    (b : ∀ i x, f.fiber.app i x = g.fiber.app i x) : f = g := by
  have h : f.base = g.base := by
    ext i x
    exact a i x
  apply Pseudofunctor.CoGrothendieck.Hom.ext f g h
  obtain ⟨fb, ff⟩ := f
  obtain ⟨gb, gf⟩ := g
  change fb = gb at h
  subst gb
  simp only [eqToHom_refl, Category.comp_id]
  change (ff : X.fiber ⟶ indexMap fb ⋙ Y.fiber) = gf
  apply NatTrans.ext
  funext i
  apply ConcreteCategory.hom_ext
  intro x
  exact b i x

def l : obj U U ⟶ obj B B := ch (fun _ => ⟨false⟩) (fun _ => ⟨false⟩)
def r : obj U U ⟶ obj B B := ch (fun _ => ⟨true⟩) (fun _ => ⟨true⟩)
def cross : obj U U ⟶ obj B B := ch (fun _ => ⟨false⟩) (fun _ => ⟨true⟩)

def desc {Z : T.{u}} (f g : obj U U ⟶ Z) : obj B B ⟶ Z :=
  mkH (fun i x => if x.down then g.base.app i PUnit.unit else f.base.app i PUnit.unit)
    (fun _ x => if x.down then g.fiber.app (ix PUnit.unit) PUnit.unit
      else f.fiber.app (ix PUnit.unit) PUnit.unit)

set_option maxHeartbeats 1000000 in
def col : IsColimit (BinaryCofan.mk (l : obj U U ⟶ obj B B) r) := by
  apply BinaryCofan.IsColimit.mk _ desc
  · intro Z f g
    apply totalExt
    · intro i x
      cases x
      rfl
    · intro i x
      cases x
      rfl
  · intro Z f g
    apply totalExt
    · intro i x
      cases x
      rfl
    · intro i x
      cases x
      rfl
  · intro Z f g m h k
    apply totalExt
    · intro i x
      rcases x with ⟨_ | _⟩
      · exact congrArg (fun q : obj U U ⟶ Z => q.base.app i PUnit.unit) h
      · exact congrArg (fun q : obj U U ⟶ Z => q.base.app i PUnit.unit) k
    · intro i x
      rcases x with ⟨_ | _⟩
      · let E : (obj U U ⟶ Z) → Z.fiber.obj ((indexMap f.base).obj (ix PUnit.unit)) :=
          fun q => q.fiber.app (ix PUnit.unit) PUnit.unit
        exact congrArg E h
      · let E : (obj U U ⟶ Z) → Z.fiber.obj ((indexMap g.base).obj (ix PUnit.unit)) :=
          fun q => q.fiber.app (ix PUnit.unit) PUnit.unit
        exact congrArg E k

def p : obj U U ⟶ obj U B := ch id (fun _ => ⟨false⟩)
def q : obj U U ⟶ obj U B := ch id (fun _ => ⟨true⟩)

lemma left_eq {Z : T.{u}} {a b : Z ⟶ obj U U} (h : a ≫ cross = b ≫ l) :
    a ≫ p = a ≫ q := by
  apply totalExt
  · intro i x
    rfl
  · intro i x
    have e := congrArg (fun m : Z ⟶ obj B B => m.fiber.app i x) h
    change (⟨true⟩ : B) = ⟨false⟩ at e
    contradiction

lemma right_eq {Z : T.{u}} {a b : Z ⟶ obj U U} (h : a ≫ cross = b ≫ r) :
    a ≫ p = a ≫ q := by
  apply totalExt
  · intro i x
    rfl
  · intro i x
    have t : Nonempty (Carrier Z.base) := i.unop.as.down.down
    obtain ⟨z⟩ := t
    have e := congrArg (fun m : Z ⟶ obj B B => m.base.app star z) h
    change (⟨false⟩ : B) = ⟨true⟩ at e
    contradiction

end OMA.P_mo_414012
open OMA.P_mo_414012

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_414012.main := by
  intro D cat
  constructor
  intro e
  letI : HasPullbacks OMA.S_mo_414012.Total :=  Adjunction.hasLimitsOfShape_of_equivalence e.functor
  letI : HasFiniteCoproducts OMA.S_mo_414012.Total :=  ⟨fun _ => Adjunction.hasColimitsOfShape_of_equivalence e.functor⟩
  letI : FinitaryExtensive OMA.S_mo_414012.Total :=  finitaryExtensive_of_preserves_and_reflects_isomorphism e.functor
  let a := pullback.fst cross l
  let b := pullback.fst cross r
  let c := BinaryCofan.mk a b
  have h := (BinaryCofan.isVanKampen_iff _).mp (FinitaryExtensive.vanKampen _ col)
    c (pullback.snd cross l) (pullback.snd cross r) cross
      (pullback.condition.symm) (pullback.condition.symm)
  obtain ⟨hc⟩ := h.mpr ⟨IsPullback.of_hasPullback _ _, IsPullback.of_hasPullback _ _⟩
  have e' := BinaryCofan.IsColimit.hom_ext hc (left_eq pullback.condition)
    (right_eq pullback.condition)
  have h' := congrArg (fun m : obj U U ⟶ obj U B => m.fiber.app (ix PUnit.unit) PUnit.unit) e'
  change (⟨false⟩ : B) = ⟨true⟩ at h'
  contradiction
