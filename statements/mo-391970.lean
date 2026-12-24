import Mathlib

/-!
Source: https://mathoverflow.net/questions/391970
Credit: @kent234535
-/

open CategoryTheory AlgebraicTopology

namespace OMA.S_mo_391970

def forgetCommRingToAddCommGrp : CommRingCat.{0} ⥤ AddCommGrpCat.{0} where
  obj R := AddCommGrpCat.of R
  map f := AddCommGrpCat.ofHom f.hom.toAddMonoidHom

noncomputable abbrev kaehlerType {A B : SimplicialObject CommRingCat.{0}} (f : A ⟶ B)
    (n : SimplexCategoryᵒᵖ) : Type 0 :=
  @KaehlerDifferential (A.obj n) (B.obj n) _ _ ((f.app n).hom.toAlgebra)

noncomputable def kaehlerObj {A B : SimplicialObject CommRingCat.{0}} (f : A ⟶ B)
    (n : SimplexCategoryᵒᵖ) : AddCommGrpCat.{0} :=
  letI : Algebra (A.obj n) (B.obj n) := (f.app n).hom.toAlgebra
  AddCommGrpCat.of (KaehlerDifferential (A.obj n) (B.obj n))

noncomputable def kaehlerAddHom {A B : SimplicialObject CommRingCat.{0}} (f : A ⟶ B)
    {m n : SimplexCategoryᵒᵖ} (g : m ⟶ n) :
    @KaehlerDifferential (A.obj m) (B.obj m) _ _ ((f.app m).hom.toAlgebra) →+
      @KaehlerDifferential (A.obj n) (B.obj n) _ _ ((f.app n).hom.toAlgebra) :=
  letI : Algebra (A.obj m) (A.obj n) := (A.map g).hom.toAlgebra
  letI : Algebra (A.obj m) (B.obj m) := (f.app m).hom.toAlgebra
  letI : Algebra (B.obj m) (B.obj n) := (B.map g).hom.toAlgebra
  letI : Algebra (A.obj n) (B.obj n) := (f.app n).hom.toAlgebra
  letI : Algebra (A.obj m) (B.obj n) := (A.map g ≫ f.app n).hom.toAlgebra
  haveI : IsScalarTower (A.obj m) (A.obj n) (B.obj n) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower (A.obj m) (B.obj m) (B.obj n) :=
    IsScalarTower.of_algebraMap_eq fun x =>
      DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (f.naturality g)) x
  (KaehlerDifferential.map (A.obj m) (A.obj n) (B.obj m) (B.obj n)).toAddMonoidHom

noncomputable def kaehlerMap {A B : SimplicialObject CommRingCat.{0}} (f : A ⟶ B)
    {m n : SimplexCategoryᵒᵖ} (g : m ⟶ n) : kaehlerObj f m ⟶ kaehlerObj f n :=
  letI : Algebra (A.obj m) (B.obj m) := (f.app m).hom.toAlgebra
  letI : Algebra (A.obj n) (B.obj n) := (f.app n).hom.toAlgebra
  AddCommGrpCat.ofHom (kaehlerAddHom f g)

noncomputable def kaehlerSimplicial {A B : SimplicialObject CommRingCat.{0}}
    (f : A ⟶ B) : SimplicialObject AddCommGrpCat.{0} where
  obj := kaehlerObj f
  map := kaehlerMap f
  map_id n := by
    have hD : ∀ {m k : SimplexCategoryᵒᵖ} (g : m ⟶ k) (x : B.obj m),
        kaehlerAddHom f g (@KaehlerDifferential.D (A.obj m) (B.obj m) _ _ ((f.app m).hom.toAlgebra) x) =
          @KaehlerDifferential.D (A.obj k) (B.obj k) _ _ ((f.app k).hom.toAlgebra) ((B.map g).hom x) := by
      intro m k g x
      let _ : Algebra (A.obj m) (A.obj k) := (A.map g).hom.toAlgebra
      let _ : Algebra (A.obj m) (B.obj m) := (f.app m).hom.toAlgebra
      let _ : Algebra (B.obj m) (B.obj k) := (B.map g).hom.toAlgebra
      let _ : Algebra (A.obj k) (B.obj k) := (f.app k).hom.toAlgebra
      let _ : Algebra (A.obj m) (B.obj k) := (A.map g ≫ f.app k).hom.toAlgebra
      have _ : IsScalarTower (A.obj m) (A.obj k) (B.obj k) :=
        IsScalarTower.of_algebraMap_eq fun _ => rfl
      have _ : IsScalarTower (A.obj m) (B.obj m) (B.obj k) :=
        IsScalarTower.of_algebraMap_eq fun y =>
          DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (f.naturality g)) y
      exact KaehlerDifferential.map_D (A.obj m) (A.obj k) (B.obj m) (B.obj k) x
    have hsmul : ∀ {m k : SimplexCategoryᵒᵖ} (g : m ⟶ k) (r : B.obj m)
        (x : @KaehlerDifferential (A.obj m) (B.obj m) _ _ ((f.app m).hom.toAlgebra)),
        kaehlerAddHom f g (r • x) = ((B.map g).hom r) • (kaehlerAddHom f g x) := by
      intro m k g r x
      let _ : Algebra (A.obj m) (A.obj k) := (A.map g).hom.toAlgebra
      let _ : Algebra (A.obj m) (B.obj m) := (f.app m).hom.toAlgebra
      let _ : Algebra (B.obj m) (B.obj k) := (B.map g).hom.toAlgebra
      let _ : Algebra (A.obj k) (B.obj k) := (f.app k).hom.toAlgebra
      let _ : Algebra (A.obj m) (B.obj k) := (A.map g ≫ f.app k).hom.toAlgebra
      have _ : IsScalarTower (A.obj m) (A.obj k) (B.obj k) :=
        IsScalarTower.of_algebraMap_eq fun _ => rfl
      have _ : IsScalarTower (A.obj m) (B.obj m) (B.obj k) :=
        IsScalarTower.of_algebraMap_eq fun y =>
          DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (f.naturality g)) y
      exact (KaehlerDifferential.map (A.obj m) (A.obj k) (B.obj m) (B.obj k)).map_smulₛₗ r x
    let _ : Algebra (A.obj n) (B.obj n) := (f.app n).hom.toAlgebra
    ext (x : KaehlerDifferential (A.obj n) (B.obj n))
    change kaehlerAddHom f (𝟙 n) x = x
    have hx : x ∈ Submodule.span (B.obj n) (Set.range (KaehlerDifferential.D (A.obj n) (B.obj n))) := by
      rw [KaehlerDifferential.span_range_derivation]
      trivial
    refine Submodule.span_induction (fun y hy => ?_) ?_ (fun y z _ _ hy hz => ?_) (fun r y _ hy => ?_) hx
    · rcases hy with ⟨b, rfl⟩
      rw [hD, B.map_id]
      rfl
    · exact map_zero (kaehlerAddHom f (𝟙 n))
    · rw [map_add]
      exact congrArg₂ (· + ·) hy hz
    · rw [hsmul, hy, B.map_id]
      rfl
  map_comp g h := by
    have hD : ∀ {m k : SimplexCategoryᵒᵖ} (g' : m ⟶ k) (x : B.obj m),
        kaehlerAddHom f g' (@KaehlerDifferential.D (A.obj m) (B.obj m) _ _ ((f.app m).hom.toAlgebra) x) =
          @KaehlerDifferential.D (A.obj k) (B.obj k) _ _ ((f.app k).hom.toAlgebra) ((B.map g').hom x) := by
      intro m k g' x
      let _ : Algebra (A.obj m) (A.obj k) := (A.map g').hom.toAlgebra
      let _ : Algebra (A.obj m) (B.obj m) := (f.app m).hom.toAlgebra
      let _ : Algebra (B.obj m) (B.obj k) := (B.map g').hom.toAlgebra
      let _ : Algebra (A.obj k) (B.obj k) := (f.app k).hom.toAlgebra
      let _ : Algebra (A.obj m) (B.obj k) := (A.map g' ≫ f.app k).hom.toAlgebra
      have _ : IsScalarTower (A.obj m) (A.obj k) (B.obj k) :=
        IsScalarTower.of_algebraMap_eq fun _ => rfl
      have _ : IsScalarTower (A.obj m) (B.obj m) (B.obj k) :=
        IsScalarTower.of_algebraMap_eq fun y =>
          DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (f.naturality g')) y
      exact KaehlerDifferential.map_D (A.obj m) (A.obj k) (B.obj m) (B.obj k) x
    have hsmul : ∀ {m k : SimplexCategoryᵒᵖ} (g' : m ⟶ k) (r : B.obj m)
        (x : @KaehlerDifferential (A.obj m) (B.obj m) _ _ ((f.app m).hom.toAlgebra)),
        kaehlerAddHom f g' (r • x) = ((B.map g').hom r) • (kaehlerAddHom f g' x) := by
      intro m k g' r x
      let _ : Algebra (A.obj m) (A.obj k) := (A.map g').hom.toAlgebra
      let _ : Algebra (A.obj m) (B.obj m) := (f.app m).hom.toAlgebra
      let _ : Algebra (B.obj m) (B.obj k) := (B.map g').hom.toAlgebra
      let _ : Algebra (A.obj k) (B.obj k) := (f.app k).hom.toAlgebra
      let _ : Algebra (A.obj m) (B.obj k) := (A.map g' ≫ f.app k).hom.toAlgebra
      have _ : IsScalarTower (A.obj m) (A.obj k) (B.obj k) :=
        IsScalarTower.of_algebraMap_eq fun _ => rfl
      have _ : IsScalarTower (A.obj m) (B.obj m) (B.obj k) :=
        IsScalarTower.of_algebraMap_eq fun y =>
          DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (f.naturality g')) y
      exact (KaehlerDifferential.map (A.obj m) (A.obj k) (B.obj m) (B.obj k)).map_smulₛₗ r x
    rename_i k m n
    let _ : Algebra (A.obj k) (B.obj k) := (f.app k).hom.toAlgebra
    let _ : Algebra (A.obj n) (B.obj n) := (f.app n).hom.toAlgebra
    ext (x : KaehlerDifferential (A.obj k) (B.obj k))
    change kaehlerAddHom f (g ≫ h) x = kaehlerAddHom f h (kaehlerAddHom f g x)
    have hx : x ∈ Submodule.span (B.obj k) (Set.range (KaehlerDifferential.D (A.obj k) (B.obj k))) := by
      rw [KaehlerDifferential.span_range_derivation]
      trivial
    refine Submodule.span_induction (fun y hy => ?_) ?_ (fun y z _ _ hy hz => ?_) (fun r y _ hy => ?_) hx
    · rcases hy with ⟨b, rfl⟩
      rw [hD, hD, hD, B.map_comp]
      rfl
    · rw [map_zero, map_zero, map_zero]
    · rw [map_add, map_add, map_add]
      exact congrArg₂ (· + ·) hy hz
    · rw [hsmul, hsmul, hsmul, hy, B.map_comp]
      rfl

def isQuasiIso {A B : SimplicialObject CommRingCat.{0}} (f : A ⟶ B) : Prop :=
  QuasiIso ((alternatingFaceMapComplex AddCommGrpCat.{0}).map
    (Functor.whiskerRight f forgetCommRingToAddCommGrp))

def isAcyclic (M : SimplicialObject AddCommGrpCat.{0}) : Prop :=
  ∀ n : ℕ, CategoryTheory.Limits.IsZero
    (((alternatingFaceMapComplex AddCommGrpCat.{0}).obj M).homology n)

theorem main :
    ∀ (A B : SimplicialObject CommRingCat.{0}) (f : A ⟶ B),
      isQuasiIso f → isAcyclic (kaehlerSimplicial f) := by
  sorry

end OMA.S_mo_391970
