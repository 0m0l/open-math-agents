import OMAStatements.S_mo_429599
import Mathlib

namespace OMA.W277e
open CategoryTheory CategoryTheory.Limits OMA.S_mo_429599 MonoidalCategory
  CartesianMonoidalCategory MonObj CategoryTheory.Obj

noncomputable instance : PreservesFiniteProducts typeToCat.{0} :=
  have := Cat.connectedComponentsTypeToCatAdj.{0}.rightAdjoint_preservesLimits
  inferInstance

noncomputable instance brT : typeToCat.{0}.Braided := Functor.Braided.ofChosenFiniteProducts _

noncomputable def Mz : CommGrp (Type) :=
  CommGrpTypeEquivalenceCommGrp.inverse.obj (CommGrpCat.of (Multiplicative ℤ))

noncomputable def Dz : CommGrp Cat.{0, 0} := typeToCat.mapCommGrp.obj Mz

abbrev T : Cat.{0, 0} := typeToCat.obj PUnit

def ob {X : Cat.{0, 0}} (f : T ⟶ X) : X := f.toFunctor.obj ⟨PUnit.unit⟩

theorem ob_comp {X Y : Cat.{0, 0}} (f : T ⟶ X) (g : X ⟶ Y) : ob (f ≫ g) = g.toFunctor.obj (ob f) :=
  rfl

theorem obD_mul (f g : T ⟶ Dz.X) : (ob (f * g)).as = (ob f).as * (ob g).as := by
  obtain ⟨mf, rfl⟩ := typeToCat.{0}.map_surjective f
  obtain ⟨mg, rfl⟩ := typeToCat.{0}.map_surjective g
  have := Functor.map_mul typeToCat.{0} (X := PUnit) (M := Mz.X) mf mg
  have key : ∀ h1 h2 : T ⟶ Dz.X, h1 = h2 → (ob h1).as = (ob h2).as := fun _ _ e => e ▸ rfl
  exact (key _ _ this.symm).trans rfl


noncomputable def Phi (X Y : Cat.{0, 0}) : Cat.of (X × Y) ⟶ X ⊗ Y :=
  lift (CategoryTheory.Prod.fst X Y).toCatHom (CategoryTheory.Prod.snd X Y).toCatHom

theorem lift_eq {X Y : Cat.{0, 0}} (f : T ⟶ X) (g : T ⟶ Y) :
    lift f g = (f.toFunctor.prod' g.toFunctor).toCatHom ≫ Phi X Y := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [lift_fst, Phi]; erw [Category.assoc, lift_fst]; rfl
  · rw [lift_snd, Phi]; erw [Category.assoc, lift_snd]; rfl

theorem mul_hom {X : Cat.{0, 0}} [MonObj X] (f g f' g' : T ⟶ X) (α : ob f ⟶ ob f')
    (β : ob g ⟶ ob g') : Nonempty (ob (f * g) ⟶ ob (f' * g')) := by
  rw [Hom.mul_def, Hom.mul_def, lift_eq, lift_eq]
  exact ⟨(μ : X ⊗ X ⟶ X).toFunctor.map ((Phi X X).toFunctor.map
    (show ((ob f, ob g) : X × X) ⟶ (ob f', ob g') from (α, β)))⟩

def pick (b c : Bool) : T ⟶ Cat.of (G × G) :=
  (Discrete.functor (fun _ : PUnit => ((point b, point c) : G × G))).toCatHom

def valD (x : G × G) : Multiplicative ℤ :=
  if x.1.1.as && x.2.1.as then Multiplicative.ofAdd 1 else 1

noncomputable def fD : G × G ⥤ Dz.X where
  obj x := (⟨valD x⟩ : Discrete (Multiplicative ℤ))
  map {x y} f := eqToHom (by
    have h1 := Discrete.eq_of_hom f.1.1
    have h2 := Discrete.eq_of_hom f.2.1
    show (⟨valD x⟩ : Discrete (Multiplicative ℤ)) = ⟨valD y⟩
    rw [valD, valD, h1, h2])
  map_id _ := rfl
  map_comp _ _ := (eqToHom_trans _ _).symm

theorem part3 :
    ∀ (A B : CommGrp Cat.{0, 0}) (p q : A ⟶ B)
      (unitProduct : G × G ⥤ A.X) (unit : G ⥤ B.X),
      (∀ (D : CommGrp Cat.{0, 0}) (f : G × G ⥤ D.X),
        ∃ u : A ⟶ D, Nonempty (unitProduct ⋙ (U.map u).toFunctor ≅ f)) →
      Nonempty (unitProduct ⋙ (U.map p).toFunctor ≅ leftLeg ⋙ unit) →
      Nonempty (unitProduct ⋙ (U.map q).toFunctor ≅ rightLeg ⋙ unit) →
      ¬ (comparison p q).Full := by
  intro A B p q uP un huniv ⟨hp⟩ ⟨hq⟩ hfull
  let e : Bool → Bool → (T ⟶ A.X) := fun b c => pick b c ≫ uP.toCatHom
  let a := e true false * e false true
  let a' := e true true * e false false
  let P : A.X ⟶ B.X := p.hom.hom.hom
  let Q : A.X ⟶ B.X := q.hom.hom.hom
  have hP : ∀ b c, ob (e b c ≫ P) ⟶ ob (e b true ≫ P) := fun b c =>
    (hp.app (point b, point c)).hom ≫ (hp.app (point b, point true)).inv
  have hQ : ∀ b c, ob (e b c ≫ Q) ⟶ ob (e true c ≫ Q) := fun b c =>
    (hq.app (point b, point c)).hom ≫ (hq.app (point true, point c)).inv
  have hP' : ∀ b c, ob (e b c ≫ P) ⟶ ob (e b false ≫ P) := fun b c =>
    (hp.app (point b, point c)).hom ≫ (hp.app (point b, point false)).inv
  have hQ' : ∀ b c, ob (e b c ≫ Q) ⟶ ob (e false c ≫ Q) := fun b c =>
    (hq.app (point b, point c)).hom ≫ (hq.app (point false, point c)).inv
  have mp : Nonempty (ob (a ≫ P) ⟶ ob (a' ≫ P)) := by
    simp only [a, a', MonObj.mul_comp]
    exact mul_hom _ _ _ _ (hP true false) (hP' false true)
  have mq : Nonempty (ob (a ≫ Q) ⟶ ob (a' ≫ Q)) := by
    simp only [a, a', MonObj.mul_comp]
    rw [mul_comm (e true false ≫ Q)]
    exact mul_hom _ _ _ _ (hQ false true) (hQ' true false)
  obtain ⟨mp⟩ := mp
  obtain ⟨mq⟩ := mq
  obtain ⟨mA, -⟩ := (comparison p q).map_surjective (X := ob a) (Y := ob a')
    (show (comparison p q).obj (ob a) ⟶ (comparison p q).obj (ob a') from (mp, mq))
  obtain ⟨u, ⟨iso⟩⟩ := huniv Dz fD
  let V : A.X ⟶ Dz.X := u.hom.hom.hom
  have hv : ∀ b c, (ob (e b c ≫ V)).as = valD (point b, point c) := fun b c => by
    have := Discrete.eq_of_hom (iso.app (point b, point c)).hom
    exact this
  have h1 := Discrete.eq_of_hom ((U.map u).toFunctor.map mA)
  have h2 : (ob (a ≫ V)).as = (ob (a' ≫ V)).as := h1
  simp only [a, a', MonObj.mul_comp, obD_mul, hv] at h2
  simp [valD, point] at h2
  have h4 : ((1 : Multiplicative ℤ) * 1 : Multiplicative ℤ) = Multiplicative.ofAdd 1 * 1 := h2
  exact absurd (congrArg Multiplicative.toAdd h4) (by simp)

end OMA.W277e

open CategoryTheory OMA.S_mo_429599 in
theorem OMA.solution : type_of% @OMA.S_mo_429599.main := by
  refine ⟨?_, ?_, OMA.W277e.part3⟩
  · intro x
    refine ⟨(𝟙 x.1, (Multiplicative.ofAdd (1 : ZMod 2) : H)), fun h => ?_⟩
    have h1 := congrArg Prod.snd h
    have h2 : (Multiplicative.ofAdd (1 : ZMod 2) : H) = 1 := h1
    exact absurd h2 (by decide)
  · intro T f
    rfl
