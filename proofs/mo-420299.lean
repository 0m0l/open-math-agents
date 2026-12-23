import OMAStatements.S_mo_420299

namespace LeGenAI420299

open CategoryTheory OMA.S_mo_420299

universe v₁ v₂ u₁ u₂

section

variable {C : Type u₁} [Category.{v₁} C] {C' : Type u₂} [Category.{v₂} C']
  (T : Monad C) (T' : Monad C') (F : C ⥤ C')
  (α : F ⋙ T'.toFunctor ≅ T.toFunctor ⋙ F)

lemma α_nat {X Y : C} (f : X ⟶ Y) :
    T'.map (F.map f) ≫ α.hom.app Y = α.hom.app X ≫ F.map (T.map f) :=
  α.hom.naturality f

/-- The algebra `(F A, F a ∘ α_A)` induced by a `T`-algebra `(A, a)`. -/
def ΦObj (hη : ∀ X : C, T'.η.app (F.obj X) ≫ α.hom.app X = F.map (T.η.app X))
    (hμ : ∀ X : C, T'.μ.app (F.obj X) ≫ α.hom.app X =
      T'.map (α.hom.app X) ≫ α.hom.app (T.obj X) ≫ F.map (T.μ.app X))
    (d : T.Algebra) : T'.Algebra where
  A := F.obj d.A
  a := α.hom.app d.A ≫ F.map d.a
  unit := by
    rw [← Category.assoc, hη, ← F.map_comp, d.unit]
    exact F.map_id _
  assoc := by
    have h1 := hμ d.A
    have h2 := α_nat T T' F α d.a
    calc T'.μ.app (F.obj d.A) ≫ α.hom.app d.A ≫ F.map d.a
        = (T'.μ.app (F.obj d.A) ≫ α.hom.app d.A) ≫ F.map d.a := by rw [Category.assoc]
      _ = (T'.map (α.hom.app d.A) ≫ α.hom.app (T.obj d.A) ≫ F.map (T.μ.app d.A)) ≫
            F.map d.a := by rw [h1]
      _ = T'.map (α.hom.app d.A) ≫ α.hom.app (T.obj d.A) ≫ F.map (T.μ.app d.A ≫ d.a) := by
            simp only [Category.assoc, F.map_comp]
      _ = T'.map (α.hom.app d.A) ≫ α.hom.app (T.obj d.A) ≫ F.map (T.map d.a ≫ d.a) := by
            rw [d.assoc]
      _ = T'.map (α.hom.app d.A) ≫ (α.hom.app (T.obj d.A) ≫ F.map (T.map d.a)) ≫
            F.map d.a := by simp only [Category.assoc, F.map_comp]
      _ = T'.map (α.hom.app d.A) ≫ (T'.map (F.map d.a) ≫ α.hom.app d.A) ≫ F.map d.a := by
            rw [h2]
      _ = T'.map (α.hom.app d.A ≫ F.map d.a) ≫ α.hom.app d.A ≫ F.map d.a := by
            simp only [Category.assoc, CategoryTheory.Functor.map_comp]

/-- The functor on Eilenberg–Moore categories. -/
def Φ (hη : ∀ X : C, T'.η.app (F.obj X) ≫ α.hom.app X = F.map (T.η.app X))
    (hμ : ∀ X : C, T'.μ.app (F.obj X) ≫ α.hom.app X =
      T'.map (α.hom.app X) ≫ α.hom.app (T.obj X) ≫ F.map (T.μ.app X)) :
    T.Algebra ⥤ T'.Algebra where
  obj d := ΦObj T T' F α hη hμ d
  map {d e} g :=
    { f := F.map g.f
      h := by
        change T'.map (F.map g.f) ≫ α.hom.app e.A ≫ F.map e.a =
          (α.hom.app d.A ≫ F.map d.a) ≫ F.map g.f
        rw [← Category.assoc, α_nat T T' F α g.f, Category.assoc, ← F.map_comp, g.h,
          F.map_comp]
        simp only [Category.assoc] }
  map_id d := by
    ext
    change F.map (𝟙 d.A) = 𝟙 (F.obj d.A)
    exact F.map_id _
  map_comp f g := by
    ext
    change F.map (f.f ≫ g.f) = F.map f.f ≫ F.map g.f
    exact F.map_comp _ _

end

theorem main_proof : ∀ {C : Type u₁} [Category.{v₁} C] {C' : Type u₂} [Category.{v₂} C']
    (T : Monad C) (T' : Monad C') (F : C ⥤ C')
    (α : F ⋙ T'.toFunctor ≅ T.toFunctor ⋙ F)
    (_hη : ∀ X : C, T'.η.app (F.obj X) ≫ α.hom.app X = F.map (T.η.app X))
    (_hμ : ∀ X : C, T'.μ.app (F.obj X) ≫ α.hom.app X =
      T'.map (α.hom.app X) ≫ α.hom.app (T.obj X) ≫ F.map (T.μ.app X)),
    ∃ (Φ : T.Algebra ⥤ T'.Algebra) (Γ : T.forget ⋙ F ≅ Φ ⋙ T'.forget)
      (Ϝ : F ⋙ T'.free ≅ T.free ⋙ Φ),
      ∀ d : T.Algebra, Γ.hom.app d =
        T'.adj.unit.app (F.obj (T.forget.obj d)) ≫
          T'.forget.map (Ϝ.hom.app (T.forget.obj d)) ≫
          T'.forget.map (Φ.map (T.adj.counit.app d)) := by
  intro C _ C' _ T T' F α hη hμ
  let Φ' := Φ T T' F α hη hμ
  let Γ : T.forget ⋙ F ≅ Φ' ⋙ T'.forget :=
    NatIso.ofComponents (fun d => Iso.refl (F.obj d.A)) (fun f => by
      change F.map f.f ≫ 𝟙 _ = 𝟙 _ ≫ F.map f.f
      rw [Category.comp_id, Category.id_comp])
  let Ϝ : F ⋙ T'.free ≅ T.free ⋙ Φ' :=
    NatIso.ofComponents
      (fun X => Monad.Algebra.isoMk (A := (F ⋙ T'.free).obj X) (B := (T.free ⋙ Φ').obj X)
        (α.app X) (by
          change T'.map (α.hom.app X) ≫ α.hom.app (T.obj X) ≫ F.map (T.μ.app X) =
            T'.μ.app (F.obj X) ≫ α.hom.app X
          exact (hμ X).symm))
      (fun {X Y} f => by
        ext
        change T'.map (F.map f) ≫ α.hom.app Y = α.hom.app X ≫ F.map (T.map f)
        exact α_nat T T' F α f)
  refine ⟨Φ', Γ, Ϝ, fun d => ?_⟩
  change 𝟙 (F.obj d.A) =
    (T'.η.app (F.obj d.A) ≫ 𝟙 _) ≫ α.hom.app d.A ≫ F.map (T.map (𝟙 d.A) ≫ d.a)
  rw [Category.comp_id, CategoryTheory.Functor.map_id, Category.id_comp, ← Category.assoc, hη,
    ← F.map_comp, d.unit]
  exact (F.map_id _).symm

end LeGenAI420299

theorem OMA.solution : type_of% @OMA.S_mo_420299.main := LeGenAI420299.main_proof
