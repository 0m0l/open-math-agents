import OMAStatements.S_mo_420299
import Mathlib
-- Credit: @pankajarm

open CategoryTheory

universe v₁ v₂ u₁ u₂

theorem mo420299_aux : ∀ {C : Type u₁} [Category.{v₁} C] {C' : Type u₂} [Category.{v₂} C']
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
  have nat : ∀ {X Y : C} (g : X ⟶ Y),
      T'.map (F.map g) ≫ α.hom.app Y = α.hom.app X ≫ F.map (T.map g) :=
    fun g => α.hom.naturality g
  let Φ : T.Algebra ⥤ T'.Algebra :=
    { obj := fun d =>
        { A := F.obj d.A
          a := α.hom.app d.A ≫ F.map d.a
          unit := by
            rw [← Category.assoc, hη, ← F.map_comp, d.unit]; exact F.map_id _
          assoc := by
            rw [← Category.assoc, hμ, Category.assoc, Category.assoc, ← F.map_comp, d.assoc,
              F.map_comp, T'.map_comp, Category.assoc, ← Category.assoc (T'.map (F.map d.a)),
              nat, Category.assoc] }
      map := fun {d e} g =>
        { f := F.map g.f
          h := by
            change T'.map (F.map g.f) ≫ α.hom.app e.A ≫ F.map e.a =
              (α.hom.app d.A ≫ F.map d.a) ≫ F.map g.f
            rw [← Category.assoc, nat, Category.assoc, ← F.map_comp, g.h, F.map_comp,
              Category.assoc] }
      map_id := fun d => by ext; simp
      map_comp := fun f g => by ext; simp }
  refine ⟨Φ, NatIso.ofComponents (fun d => Iso.refl _) (by intro X Y g; exact (Category.comp_id _).trans (Category.id_comp _).symm),
    NatIso.ofComponents (fun X => Monad.Algebra.isoMk (α.app X) ?_) ?_, ?_⟩
  · simp only [Iso.app_hom]
    change T'.map (α.hom.app X) ≫ α.hom.app (T.obj X) ≫ F.map (T.μ.app X) =
      T'.μ.app (F.obj X) ≫ α.hom.app X
    rw [hμ]
  · intro X Y g
    ext
    change T'.map (F.map g) ≫ α.hom.app Y = α.hom.app X ≫ F.map (T.map g)
    exact nat g
  · intro d
    simp [Φ, Monad.adj_counit, Monad.adj_unit]
    refine Eq.trans (b := 𝟙 (F.obj d.A)) rfl ?_
    refine Eq.trans ?_ (b := T'.η.app (F.obj d.A) ≫ α.hom.app d.A ≫ F.map d.a) rfl
    rw [← Category.assoc, hη, ← F.map_comp, d.unit]
    exact (F.map_id _).symm

theorem OMA.solution : type_of% @OMA.S_mo_420299.main := mo420299_aux
