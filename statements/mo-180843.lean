import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex
import Mathlib.AlgebraicTopology.SimplicialSet.Coskeletal
import Mathlib.AlgebraicTopology.SimplicialSet.Homotopy

/-!
# MathOverflow 180843: Getting a Postnikov Tower from the Tot-tower?

Given a pointed Kan complex `(X, x₀)`, does there exist a pointed Reedy fibrant cosimplicial
simplicial set `(Y, y₀)` whose Bousfield–Kan `Tot`-tower `Tot_n Y = Map_csSet(sk_n Δ^•, Y)`
recovers the Postnikov tower `cosk_n X` (either with `Tot_n Y ≃ₕ cosk_n X` for all `n`, or
shifted by one stage with `Tot_n Y ≃ₕ cosk_{n+1} X` for all `n`)?
-/

open CategoryTheory Simplicial SSet Opposite

namespace OMA.S_mo_180843

/-- A Kan fibration of simplicial sets: a morphism with the right lifting property
against every horn inclusion `Λ[n + 1, i].ι : Λ[n + 1, i] ⟶ Δ[n + 1]`. -/
def IsKanFibration {X Y : SSet.{0}} (f : X ⟶ Y) : Prop :=
  ∀ (n : ℕ) (i : Fin (n + 2)), HasLiftingProperty (SSet.horn (n + 1) i).ι f

/-- Simplices of the `p`-th Reedy matching object `M^p Y` of a cosimplicial simplicial set `Y`:
compatible families of simplices in `Y.obj ⦋k⦌` over all proper surjections `⦋p⦌ ⟶ ⦋k⦌`
(`k < p`). -/
abbrev MatchingSimplex (Y : CosimplicialObject SSet.{0}) (p : ℕ) (m : SimplexCategoryᵒᵖ) : Type :=
  { val : ∀ (k : ℕ), k < p → (σ : ⦋p⦌ ⟶ ⦋k⦌) → Function.Surjective σ.toOrderHom →
      (Y.obj ⦋k⦌).obj m //
    ∀ (k₁ k₂ : ℕ) (hk₁ : k₁ < p) (hk₂ : k₂ < p)
      (σ₁ : ⦋p⦌ ⟶ ⦋k₁⦌) (hσ₁ : Function.Surjective σ₁.toOrderHom)
      (τ : ⦋k₁⦌ ⟶ ⦋k₂⦌) (hτ : Function.Surjective τ.toOrderHom),
      (Y.map τ).app m (val k₁ hk₁ σ₁ hσ₁) = val k₂ hk₂ (σ₁ ≫ τ) (hτ.comp hσ₁) }

/-- The `p`-th Reedy matching object `M^p Y` of a cosimplicial simplicial set `Y`. -/
def matchingObj (Y : CosimplicialObject SSet.{0}) (p : ℕ) : SSet.{0} where
  obj m := MatchingSimplex Y p m
  map f := TypeCat.ofHom fun x =>
    ⟨fun k hk σ hσ => (Y.obj ⦋k⦌).map f (x.1 k hk σ hσ),
      fun k₁ k₂ hk₁ hk₂ σ₁ hσ₁ τ hτ =>
        (congrArg (fun g => (ConcreteCategory.hom g).toFun (x.1 k₁ hk₁ σ₁ hσ₁))
          ((Y.map τ).naturality f)).trans
          (congrArg ((Y.obj ⦋k₂⦌).map f) (x.2 k₁ k₂ hk₁ hk₂ σ₁ hσ₁ τ hτ))⟩
  map_id m := ConcreteCategory.hom_ext (C := Type) _ _ fun x =>
    Subtype.ext (funext fun k => funext fun hk => funext fun σ => funext fun hσ =>
      congrArg (fun g => (ConcreteCategory.hom g).toFun (x.1 k hk σ hσ))
        ((Y.obj ⦋k⦌).map_id m))
  map_comp f g := ConcreteCategory.hom_ext (C := Type) _ _ fun x =>
    Subtype.ext (funext fun k => funext fun hk => funext fun σ => funext fun hσ =>
      congrArg (fun h => (ConcreteCategory.hom h).toFun (x.1 k hk σ hσ))
        ((Y.obj ⦋k⦌).map_comp f g))

/-- The `p`-th Reedy matching map `Y^p ⟶ M^p Y`. -/
def matchingMap (Y : CosimplicialObject SSet.{0}) (p : ℕ) : Y.obj ⦋p⦌ ⟶ matchingObj Y p where
  app m := TypeCat.ofHom fun x =>
    Subtype.mk (fun _ _ σ _ => (Y.map σ).app m x)
      (fun _ _ _ _ σ₁ _ τ _ =>
        congrArg (fun g => (ConcreteCategory.hom (g.app m)).toFun x) (Y.map_comp σ₁ τ).symm)
  naturality _ _ f := ConcreteCategory.hom_ext (C := Type) _ _ fun x =>
    Subtype.ext (funext fun _ => funext fun _ => funext fun σ => funext fun _ =>
      congrArg (fun g => (ConcreteCategory.hom g).toFun x) ((Y.map σ).naturality f))

/-- A cosimplicial simplicial set `Y` is Reedy fibrant if every matching map `Y^p ⟶ M^p Y`
is a Kan fibration. -/
def IsReedyFibrant (Y : CosimplicialObject SSet.{0}) : Prop :=
  ∀ p : ℕ, IsKanFibration (matchingMap Y p)

/-- Simplices of the `n`-skeleton of `Δ[p]`: morphisms `m ⟶ p` factoring through `⦋n⦌`. -/
abbrev SkDeltaSimplex (n : ℕ) (p : SimplexCategory) (m : SimplexCategoryᵒᵖ) : Type :=
  { α : m.unop ⟶ p // ∃ (u : m.unop ⟶ ⦋n⦌) (v : ⦋n⦌ ⟶ p), u ≫ v = α }

/-- The `n`-skeleton of the standard `p`-simplex. -/
def skDeltaObj (n : ℕ) (p : SimplexCategory) : SSet.{0} where
  obj m := SkDeltaSimplex n p m
  map f := TypeCat.ofHom fun α =>
    ⟨f.unop ≫ α.1, Exists.elim α.2 fun u hu => Exists.elim hu fun v hv =>
      ⟨f.unop ≫ u, v, (Category.assoc f.unop u v).trans (congrArg (f.unop ≫ ·) hv)⟩⟩
  map_id _ := ConcreteCategory.hom_ext (C := Type) _ _ fun _ => Subtype.ext (Category.id_comp _)
  map_comp _ _ :=
    ConcreteCategory.hom_ext (C := Type) _ _ fun _ => Subtype.ext (Category.assoc _ _ _)

/-- The cosimplicial simplicial set `sk_n Δ^•` whose `p`-th object is the `n`-skeleton
of `Δ[p]`. -/
def skDelta (n : ℕ) : CosimplicialObject SSet.{0} where
  obj p := skDeltaObj n p
  map φ :=
    { app := fun _ => TypeCat.ofHom fun α =>
        Subtype.mk (α.1 ≫ φ) (Exists.elim α.2 fun u hu => Exists.elim hu fun v hv =>
          ⟨u, v ≫ φ, (Category.assoc u v φ).symm.trans (congrArg (· ≫ φ) hv)⟩)
      naturality := fun _ _ _ =>
        ConcreteCategory.hom_ext (C := Type) _ _ fun _ => Subtype.ext (Category.assoc _ _ _) }
  map_id _ := NatTrans.ext (funext fun _ =>
    ConcreteCategory.hom_ext (C := Type) _ _ fun _ => Subtype.ext (Category.comp_id _))
  map_comp _ _ := NatTrans.ext (funext fun _ =>
    ConcreteCategory.hom_ext (C := Type) _ _ fun _ => Subtype.ext (Category.assoc _ _ _).symm)

/-- The simplicial set `(sk_n Δ[p]) × Δ[q]`. -/
def skDeltaProdObj (n : ℕ) (q p : SimplexCategory) : SSet.{0} where
  obj m := SkDeltaSimplex n p m × (m.unop ⟶ q)
  map f := TypeCat.ofHom fun x =>
    (Subtype.mk (f.unop ≫ x.1.1)
      (Exists.elim x.1.2 fun u hu => Exists.elim hu fun v hv =>
        ⟨f.unop ≫ u, v, (Category.assoc f.unop u v).trans (congrArg (f.unop ≫ ·) hv)⟩),
      f.unop ≫ x.2)
  map_id _ := ConcreteCategory.hom_ext (C := Type) _ _ fun _ =>
    Prod.ext (Subtype.ext (Category.id_comp _)) (Category.id_comp _)
  map_comp _ _ := ConcreteCategory.hom_ext (C := Type) _ _ fun _ =>
    Prod.ext (Subtype.ext (Category.assoc _ _ _)) (Category.assoc _ _ _)

/-- The cosimplicial simplicial set `(sk_n Δ^•) × Δ[q]`. -/
def skDeltaProd (n : ℕ) (q : SimplexCategory) : CosimplicialObject SSet.{0} where
  obj p := skDeltaProdObj n q p
  map φ :=
    { app := fun _ => TypeCat.ofHom fun x =>
        (Subtype.mk (x.1.1 ≫ φ)
          (Exists.elim x.1.2 fun u hu => Exists.elim hu fun v hv =>
            ⟨u, v ≫ φ, (Category.assoc u v φ).symm.trans (congrArg (· ≫ φ) hv)⟩),
          x.2)
      naturality := fun _ _ _ => ConcreteCategory.hom_ext (C := Type) _ _ fun _ =>
        Prod.ext (Subtype.ext (Category.assoc _ _ _)) rfl }
  map_id _ := NatTrans.ext (funext fun _ =>
    ConcreteCategory.hom_ext (C := Type) _ _ fun _ =>
      Prod.ext (Subtype.ext (Category.comp_id _)) rfl)
  map_comp _ _ := NatTrans.ext (funext fun _ =>
    ConcreteCategory.hom_ext (C := Type) _ _ fun _ =>
      Prod.ext (Subtype.ext (Category.assoc _ _ _).symm) rfl)

/-- Functorial map `(sk_n Δ^•) × Δ[q₁] ⟶ (sk_n Δ^•) × Δ[q₂]` induced by `θ : q₁ ⟶ q₂`. -/
def skDeltaProdMap (n : ℕ) {q₁ q₂ : SimplexCategory} (θ : q₁ ⟶ q₂) :
    skDeltaProd n q₁ ⟶ skDeltaProd n q₂ where
  app p :=
    { app := fun m => TypeCat.ofHom fun (x : SkDeltaSimplex n p m × (m.unop ⟶ q₁)) =>
        (x.1, x.2 ≫ θ)
      naturality := fun _ _ _ => ConcreteCategory.hom_ext (C := Type) _ _
        fun (x : SkDeltaSimplex n p _ × (_ ⟶ q₁)) =>
          Prod.ext rfl (Category.assoc _ x.2 θ) }
  naturality _ _ _ := NatTrans.ext (funext fun _ =>
    ConcreteCategory.hom_ext (C := Type) _ _ fun _ => rfl)

/-- The `n`-th stage `Tot_n Y = Map_csSet(sk_n Δ^•, Y)` of the Bousfield–Kan `Tot`-tower
of a cosimplicial simplicial set `Y`. -/
def totObj (Y : CosimplicialObject SSet.{0}) (n : ℕ) : SSet.{0} where
  obj q := skDeltaProd n q.unop ⟶ Y
  map θ := TypeCat.ofHom fun f => skDeltaProdMap n θ.unop ≫ f
  map_id q := ConcreteCategory.hom_ext (C := Type) _ _ fun f =>
    NatTrans.ext (funext fun p => NatTrans.ext (funext fun m =>
      ConcreteCategory.hom_ext (C := Type) _ _
        fun (x : SkDeltaSimplex n p m × (m.unop ⟶ q.unop)) =>
          congrArg (ConcreteCategory.hom ((f.app p).app m)).toFun
            (Prod.ext rfl (Category.comp_id x.2))))
  map_comp θ₁ θ₂ := ConcreteCategory.hom_ext (C := Type) _ _ fun f =>
    NatTrans.ext (funext fun p => NatTrans.ext (funext fun m =>
      ConcreteCategory.hom_ext (C := Type) _ _
        fun (x : SkDeltaSimplex n p m × (m.unop ⟶ _)) =>
          congrArg (ConcreteCategory.hom ((f.app p).app m)).toFun
            (Prod.ext rfl (Category.assoc x.2 θ₂.unop θ₁.unop).symm)))

/-- Two simplicial sets are simplicially homotopy equivalent. -/
def IsHomotopyEquiv (A B : SSet.{0}) : Prop :=
  ∃ (f : A ⟶ B) (g : B ⟶ A),
    Nonempty (SSet.Homotopy (f ≫ g) (𝟙 A)) ∧ Nonempty (SSet.Homotopy (g ≫ f) (𝟙 B))

/-- Every pointed Kan complex admits a pointed Reedy fibrant cosimplicial simplicial set
whose Bousfield–Kan `Tot`-tower has stages homotopy equivalent to the Postnikov tower
`cosk_n X` (either unshifted `Tot_n Y ≃ₕ cosk_n X` or shifted `Tot_n Y ≃ₕ cosk_{n+1} X`). -/
theorem main :
    ∀ (X : SSet.{0}) (_ : KanComplex X) (_ : X _⦋0⦌),
      ∃ (Y : CosimplicialObject SSet.{0})
        (_ : (Functor.const SimplexCategory).obj Δ[0] ⟶ Y),
        IsReedyFibrant Y ∧
        ((∀ n : ℕ, IsHomotopyEquiv (totObj Y n) ((SimplicialObject.cosk n).obj X)) ∨
         (∀ n : ℕ, IsHomotopyEquiv (totObj Y n) ((SimplicialObject.cosk (n + 1)).obj X))) := by
  sorry

end OMA.S_mo_180843
