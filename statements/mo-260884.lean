import Mathlib

/-!
# Refining partially coherent natural transformations between quasicategories

Source: https://mathoverflow.net/questions/260884

For a quasicategory `R` (a simplicial set admitting fillers for inner horns), `partialArrows R`
denotes the simplicial set `R^{\sim \Delta^1}` whose `n`-simplices are `1`-simplices of the
nerve of `Ho(R^{\Delta^n})`, i.e., pairs of `n`-simplices of `R` together with a homotopy class
of an edge between them in `R^{\Delta^n}`. There is a canonical comparison map
`comparison R : (ihom Δ[1]).obj R ⟶ partialArrows R` sending an `n`-simplex of `R^{\Delta^1}`
to its homotopy class viewed as a morphism in `Ho(R^{\Delta^n})`.

`main` states the affirmative answer to the MathOverflow question: every morphism
`α : Q ⟶ partialArrows R` (for a simplicial set `Q` and quasicategory `R`) can be lifted along
`comparison R` to `Q ⟶ (ihom Δ[1]).obj R`. (In fact the answer is negative, and the
accompanying proof file establishes `¬ main`.)
-/

namespace OMA.S_mo_260884

open CategoryTheory CategoryTheory.MonoidalCategory SSet
open scoped Simplicial

/-- The simplicial set `R^{\sim \Delta^1}` whose `n`-simplices are `1`-simplices of
`N(Ho(R^{\Delta^n}))`, i.e., pairs of `n`-simplices of `R` together with a homotopy class of an
edge between them in `R^{\Delta^n}`. -/
noncomputable def partialArrows (R : SSet.{0}) : SSet.{0} where
  obj n :=
    (nerveFunctor.obj (hoFunctor.obj ((ihom (SSet.stdSimplex.obj n.unop)).obj R))).obj
      (Opposite.op ⦋1⦌)
  map {m n} f :=
    (nerveFunctor.map
      (hoFunctor.map ((MonoidalClosed.pre (SSet.stdSimplex.map f.unop)).app R))).app
      (Opposite.op ⦋1⦌)
  map_id n := by
    have h1 : SSet.stdSimplex.map (𝟙 n).unop = 𝟙 (SSet.stdSimplex.obj n.unop) := by
      change SSet.stdSimplex.map (𝟙 n.unop) = 𝟙 _
      exact SSet.stdSimplex.map_id n.unop
    have h2 : (MonoidalClosed.pre (SSet.stdSimplex.map (𝟙 n).unop)).app R =
        𝟙 ((ihom (SSet.stdSimplex.obj n.unop)).obj R) := by
      rw [h1, MonoidalClosed.pre_id]
      rfl
    have h3 : nerveFunctor.map (hoFunctor.map
        ((MonoidalClosed.pre (SSet.stdSimplex.map (𝟙 n).unop)).app R)) =
        𝟙 (nerveFunctor.obj (hoFunctor.obj ((ihom (SSet.stdSimplex.obj n.unop)).obj R))) := by
      rw [h2, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
    ext x
    change ((nerveFunctor.map _).app (Opposite.op ⦋1⦌)) x = x
    rw [h3]
    rfl
  map_comp {k m n} f g := by
    have hc : SSet.stdSimplex.map (f ≫ g).unop =
        SSet.stdSimplex.map g.unop ≫ SSet.stdSimplex.map f.unop := by
      change SSet.stdSimplex.map (g.unop ≫ f.unop) = _
      exact SSet.stdSimplex.map_comp g.unop f.unop
    rw [hc, MonoidalClosed.pre_map]
    ext x
    simp only [NatTrans.comp_app, Functor.map_comp]

/-- Swap isomorphism on `A ⊗ B ⟶ B ⊗ A` in the cartesian monoidal category `SSet`. -/
noncomputable def swapProd (A B : SSet.{0}) : A ⊗ B ⟶ B ⊗ A :=
  CartesianMonoidalCategory.lift
    (SemiCartesianMonoidalCategory.snd A B)
    (SemiCartesianMonoidalCategory.fst A B)

/-- The canonical comparison map `H : R^{\Delta^1} ⟶ R^{\sim \Delta^1}` sending an `n`-simplex
of `R^{\Delta^1}` to its homotopy class viewed as a morphism of `R^{\Delta^n}`. -/
noncomputable def comparison (R : SSet.{0}) : (ihom (Δ[1] : SSet.{0})).obj R ⟶ partialArrows R where
  app n := TypeCat.ofHom fun x =>
    let f : SSet.stdSimplex.obj n.unop ⟶ (ihom (Δ[1] : SSet.{0})).obj R :=
      SSet.yonedaEquiv.symm x
    let g : (Δ[1] : SSet.{0}) ⊗ SSet.stdSimplex.obj n.unop ⟶ R := MonoidalClosed.uncurry f
    let e : ((ihom (SSet.stdSimplex.obj n.unop)).obj R).obj (Opposite.op ⦋1⦌) :=
      SSet.yonedaEquiv (MonoidalClosed.curry (swapProd (SSet.stdSimplex.obj n.unop) Δ[1] ≫ g))
    (nerveAdjunction.unit.app ((ihom (SSet.stdSimplex.obj n.unop)).obj R)).app (Opposite.op ⦋1⦌) e
  naturality {m n} φ := by
    ext x
    dsimp [partialArrows]
    have hy : ∀ {X : SSet.{0}} {a b : SimplexCategory} (u : a ⟶ b) (y : X.obj (Opposite.op b)),
        SSet.yonedaEquiv.symm (X.map u.op y) = SSet.stdSimplex.map u ≫ SSet.yonedaEquiv.symm y := by
      intro X a b u y
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv.apply_symm_apply, ← SSet.yonedaEquiv_naturality,
        SSet.yonedaEquiv.apply_symm_apply]
    set k := MonoidalClosed.curry
      (swapProd (SSet.stdSimplex.obj m.unop) Δ[1] ≫
        MonoidalClosed.uncurry (SSet.yonedaEquiv.symm x))
    set e0 := SSet.yonedaEquiv k
    have hnat := NatTrans.naturality (nerveAdjunction.{0}.unit)
      ((MonoidalClosed.pre (SSet.stdSimplex.map φ.unop)).app R)
    have hnat1 := congrArg (fun η => (η.app (Opposite.op ⦋1⦌)) e0) hnat
    dsimp only [NatTrans.comp_app, types_comp_apply, Functor.id_obj, Functor.id_map,
      Functor.comp_obj, Functor.comp_map] at hnat1
    change _ = ((nerveFunctor.map (hoFunctor.map
      ((MonoidalClosed.pre (SSet.stdSimplex.map φ.unop)).app R))).app (Opposite.op ⦋1⦌))
      ((nerveAdjunction.unit.app ((ihom (SSet.stdSimplex.obj m.unop)).obj R)).app (Opposite.op ⦋1⦌) e0)
    rw [← hnat1]
    congr 1

theorem main :
    ∀ (Q R : SSet.{0}) [R.Quasicategory] (α : Q ⟶ partialArrows R),
      ∃ α' : Q ⟶ (ihom (Δ[1] : SSet.{0})).obj R, α' ≫ comparison R = α := by
  sorry

end OMA.S_mo_260884
