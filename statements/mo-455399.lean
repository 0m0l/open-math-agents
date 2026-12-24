import Mathlib

open CategoryTheory Simplicial Opposite Limits MonoidalCategory SSet

namespace OMA.S_mo_455399

/-!
# Pushforward of exponentiable fibrations along exponentiable fibrations

Source: https://mathoverflow.net/questions/455399

Formalizes MO 455399 in the quasicategory (`SSet.Quasicategory`) model of ∞-categories,
following Lurie's Higher Algebra Appendix B.3 (flat inner fibrations = exponentiable
fibrations) and Ayala-Francis (arXiv:1702.02681, Lemma 1.10).
-/

/-- The walking isomorphism: the indiscrete category with two objects and a unique morphism
between any two objects. -/
inductive TwoIso : Type where
  | zero
  | one

instance : SmallCategory TwoIso where
  Hom _ _ := PUnit
  id _ := PUnit.unit
  comp _ _ := PUnit.unit

/-- The inclusion of object `zero` from `Δ[0]` into the nerve of the walking isomorphism. -/
noncomputable def walkingIsoZero : (Δ[0] : SSet.{0}) ⟶ nerve TwoIso :=
  SSet.yonedaEquiv.symm (ComposableArrows.mk₀ TwoIso.zero)

/-- An isofibration (categorical fibration between quasicategories) is an inner fibration with
the right lifting property against `Δ[0] ↪ nerve WalkingIso`. -/
def IsIsofibration {C D : SSet.{0}} (p : C ⟶ D) : Prop :=
  InnerFibration p ∧ HasLiftingProperty walkingIsoZero p

/-- Auxiliary functor `n ↦ (Δ[0] ⋆ n) ⋆ Δ[0]` inside `AugmentedSimplexCategory`. -/
def joinEndAux : SimplexCategory ⥤ AugmentedSimplexCategory :=
  WithInitial.incl ⋙
    MonoidalCategory.tensorLeft (WithInitial.of ⦋0⦌) ⋙
    MonoidalCategory.tensorRight (WithInitial.of ⦋0⦌)

/-- The ordinal-sum functor `n ↦ Δ[0] ⋆ n ⋆ Δ[0]` on `SimplexCategory`, sending `⦋n⦌` to
`⦋n + 2⦌`. -/
def joinEnd : SimplexCategory ⥤ SimplexCategory where
  obj n := AugmentedSimplexCategory.tensorObjOf
    (AugmentedSimplexCategory.tensorObjOf ⦋0⦌ n) ⦋0⦌
  map f := WithInitial.down (joinEndAux.map f)
  map_id n := congrArg WithInitial.down (joinEndAux.map_id n)
  map_comp f g := congrArg WithInitial.down (joinEndAux.map_comp f g)

/-- Auxiliary collapse morphism `(⦋0⦌ ⋆ n) ⋆ ⦋0⦌ ⟶ (⦋0⦌ ⋆ ⦋0⦌) ⋆ ⦋0⦌ = ⦋2⦌`. -/
def collapseMidAux (n : SimplexCategory) : joinEndAux.obj n ⟶ joinEndAux.obj ⦋0⦌ :=
  (WithInitial.of ⦋0⦌ ◁ WithInitial.incl.map (SimplexCategory.const n ⦋0⦌ 0)) ▷
    WithInitial.of ⦋0⦌

/-- The canonical monotone map `joinEnd.obj n ⟶ ⦋2⦌` sending `0 ↦ 0`, middle vertices to `1`,
and the last vertex to `2`. -/
def collapseMid (n : SimplexCategory) : joinEnd.obj n ⟶ ⦋2⦌ :=
  WithInitial.down (collapseMidAux n)

/-- Auxiliary outer-edge inclusion `(⦋0⦌ ⋆ ∅) ⋆ ⦋0⦌ = ⦋1⦌ ⟶ (⦋0⦌ ⋆ n) ⋆ ⦋0⦌`. -/
def outerEdgeAux (n : SimplexCategory) :
    (WithInitial.of ⦋0⦌ ⊗ WithInitial.star) ⊗ WithInitial.of ⦋0⦌ ⟶ joinEndAux.obj n :=
  (WithInitial.of ⦋0⦌ ◁ WithInitial.starInitial.to (WithInitial.of n)) ▷
    WithInitial.of ⦋0⦌

/-- The canonical outer-edge inclusion `⦋1⦌ ⟶ joinEnd.obj n` sending `0 ↦ 0` and `1 ↦ n + 2`. -/
def outerEdge (n : SimplexCategory) : ⦋1⦌ ⟶ joinEnd.obj n :=
  WithInitial.down (outerEdgeAux n)

/-- The factorization simplicial set (Lurie HA Def. B.3.8) of a lift `e : C _⦋1⦌` of the
composite edge `δ 1 σ` of a 2-simplex `σ : D _⦋2⦌` along `p : C ⟶ D`. Its `n`-simplices are
`(n + 2)`-simplices of `C` lifting `D.map (collapseMid n).op σ` whose outer edge is `e`. -/
def FactSimp {C D : SSet.{0}} (p : C ⟶ D) (σ : D _⦋2⦌) (e : C _⦋1⦌) : SSet.{0} where
  obj n :=
    { τ : C.obj (op (joinEnd.obj n.unop)) //
        p.app (op (joinEnd.obj n.unop)) τ = D.map (collapseMid n.unop).op σ ∧
        C.map (outerEdge n.unop).op τ = e }
  map {X Y} f := TypeCat.ofHom fun τ =>
    ⟨C.map (joinEnd.map f.unop).op τ.1,
      (types_comp_apply (C.map (joinEnd.map f.unop).op)
          (p.app (op (joinEnd.obj Y.unop))) τ.1).symm.trans
        ((ConcreteCategory.congr_hom (p.naturality (joinEnd.map f.unop).op) τ.1).trans
          ((types_comp_apply (p.app (op (joinEnd.obj X.unop)))
              (D.map (joinEnd.map f.unop).op) τ.1).trans
            ((congrArg (D.map (joinEnd.map f.unop).op) τ.2.1).trans
              ((types_comp_apply (D.map (collapseMid X.unop).op)
                  (D.map (joinEnd.map f.unop).op) σ).symm.trans
                ((ConcreteCategory.congr_hom
                    (D.map_comp (collapseMid X.unop).op (joinEnd.map f.unop).op) σ).symm.trans
                  (congrArg (fun g : joinEnd.obj Y.unop ⟶ ⦋2⦌ => D.map g.op σ)
                    (show WithInitial.down (joinEndAux.map f.unop ≫ collapseMidAux X.unop) =
                        WithInitial.down (collapseMidAux Y.unop) from
                      congrArg WithInitial.down <|
                        (MonoidalCategory.comp_whiskerRight _ _ _).symm.trans <|
                          congrArg (· ▷ WithInitial.of ⦋0⦌) <|
                            (MonoidalCategory.whiskerLeft_comp _ _ _).symm.trans <|
                              congrArg (WithInitial.of ⦋0⦌ ◁ ·) <|
                                (WithInitial.incl.map_comp _ _).symm.trans <|
                                  congrArg WithInitial.incl.map <|
                                    SimplexCategory.Hom.ext _ _ <|
                                      OrderHom.ext _ _ <|
                                        funext fun _ => Subsingleton.elim (α := Fin 1) _ _))))))),
      (types_comp_apply (C.map (joinEnd.map f.unop).op)
          (C.map (outerEdge Y.unop).op) τ.1).symm.trans
        ((ConcreteCategory.congr_hom
            (C.map_comp (joinEnd.map f.unop).op (outerEdge Y.unop).op) τ.1).symm.trans
          ((congrArg (fun g : ⦋1⦌ ⟶ joinEnd.obj X.unop => C.map g.op τ.1)
              (show WithInitial.down (outerEdgeAux Y.unop ≫ joinEndAux.map f.unop) =
                  WithInitial.down (outerEdgeAux X.unop) from
                congrArg WithInitial.down <|
                  (MonoidalCategory.comp_whiskerRight _ _ _).symm.trans <|
                    congrArg (· ▷ WithInitial.of ⦋0⦌) <|
                      (MonoidalCategory.whiskerLeft_comp _ _ _).symm.trans <|
                        congrArg (WithInitial.of ⦋0⦌ ◁ ·) <|
                          WithInitial.starInitial.hom_ext _ _)).trans τ.2.2))⟩
  map_id X := TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun τ => Subtype.ext <|
    (congrArg (fun g : joinEnd.obj X.unop ⟶ joinEnd.obj X.unop => C.map g.op τ.1)
      (joinEnd.map_id X.unop)).trans
      (ConcreteCategory.congr_hom (C.map_id (op (joinEnd.obj X.unop))) τ.1)
  map_comp {X _Y Z} f g := TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun τ => Subtype.ext <|
    (congrArg (fun h : joinEnd.obj Z.unop ⟶ joinEnd.obj X.unop => C.map h.op τ.1)
      (joinEnd.map_comp g.unop f.unop)).trans
      (ConcreteCategory.congr_hom
        (C.map_comp (joinEnd.map f.unop).op (joinEnd.map g.unop).op) τ.1)

/-- A morphism `p : C ⟶ D` of quasicategories is an exponentiable fibration (flat inner
isofibration, Lurie HA Def. B.3.8 & Prop. B.3.14) if it is an isofibration whose factorization
simplicial set `FactSimp p σ e` is weakly contractible (contractible geometric realization) for
every 2-simplex `σ` of `D` and every lift `e` of `δ 1 σ` to `C`. -/
def IsExponentiableFibration {C D : SSet.{0}} (p : C ⟶ D) : Prop :=
  IsIsofibration p ∧
    ∀ (σ : D _⦋2⦌) (e : C _⦋1⦌),
      p.app (op ⦋1⦌) e = D.map (SimplexCategory.δ (1 : Fin 3)).op σ →
        ContractibleSpace (SSet.toTop.obj (FactSimp p σ e))

/-- `r : Over D` is the pushforward `p_* q` of `q : Over C` along `p : C ⟶ D` when it represents
the functor `T ↦ Hom_{Over C}(p^* T, q)`. Since `p` is flat and `q` is a Joyal-fibrant
isofibration, this agrees with the ∞-categorical pushforward in `Cat_{∞/D}`. -/
def IsPushforward {C D : SSet.{0}} (p : C ⟶ D) (q : Over C) (r : Over D) : Prop :=
  Nonempty ((Over.pullback p).op ⋙ yoneda.obj q ≅ yoneda.obj r)

/-- MO 455399: Is the pushforward of an exponentiable fibration along an exponentiable
fibration again an exponentiable fibration? -/
theorem main :
    ∀ (D C E : SSet.{0}) [Quasicategory D] [Quasicategory C] [Quasicategory E]
      (p : C ⟶ D) (q : E ⟶ C),
      IsExponentiableFibration p →
      IsExponentiableFibration q →
      ∀ (r : Over D), IsPushforward p (Over.mk q) r →
        IsExponentiableFibration r.hom := by sorry

end OMA.S_mo_455399
