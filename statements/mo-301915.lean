import Mathlib

/-!
Source: https://mathoverflow.net/questions/301915
Credit: @kent234535
-/

namespace OMA.S_mo_301915

open CategoryTheory AlgebraicTopology

/-- A bisimplicial set `X_{•, •}` represented as a simplicial object in `SSet`. -/
abbrev BiSSet := SimplicialObject SSet.{0}

/-- Fixing the second simplicial index `n` yields the simplicial set `X_{•, n}`. -/
def col (X : BiSSet) (n : ℕ) : SSet.{0} where
  obj m := (X.obj m).obj (Opposite.op (SimplexCategory.mk n))
  map f := (X.map f).app (Opposite.op (SimplexCategory.mk n))
  map_id m := by simp
  map_comp f g := by simp

/-- Induced map `X_{•, n} ⟶ Y_{•, n}` from a morphism of bisimplicial sets. -/
def colMap {X Y : BiSSet} (f : X ⟶ Y) (n : ℕ) : col X n ⟶ col Y n where
  app m := (f.app m).app (Opposite.op (SimplexCategory.mk n))
  naturality _ _ α := NatTrans.congr_app (f.naturality α) (Opposite.op (SimplexCategory.mk n))

/-- Diagonal simplicial set `(DX)_n = X_{n, n}`. -/
def diag (X : BiSSet) : SSet.{0} where
  obj m := (X.obj m).obj m
  map f := (X.obj _).map f ≫ (X.map f).app _
  map_id m := by simp
  map_comp {m₁ m₂ m₃} f g := by
    change (X.obj m₁).map (f ≫ g) ≫ (X.map (f ≫ g)).app m₃ =
      ((X.obj m₁).map f ≫ (X.map f).app m₂) ≫ (X.obj m₂).map g ≫ (X.map g).app m₃
    rw [Functor.map_comp, Functor.map_comp, NatTrans.comp_app, Category.assoc, Category.assoc]
    congr 1
    rw [← Category.assoc, (X.map f).naturality g, Category.assoc]

/-- Induced map `DX ⟶ DY` on diagonals from a morphism of bisimplicial sets. -/
def diagMap {X Y : BiSSet} (f : X ⟶ Y) : diag X ⟶ diag Y where
  app m := (f.app m).app m
  naturality {m₁ m₂} α := by
    change ((X.obj m₁).map α ≫ (X.map α).app m₂) ≫ (f.app m₂).app m₂ =
      (f.app m₁).app m₁ ≫ (Y.obj m₁).map α ≫ (Y.map α).app m₂
    have hnat : (X.map α).app m₂ ≫ (f.app m₂).app m₂ =
        (f.app m₁).app m₂ ≫ (Y.map α).app m₂ :=
      NatTrans.congr_app (f.naturality α) m₂
    rw [Category.assoc, hnat, ← Category.assoc, (f.app m₁).naturality α, Category.assoc]

/-- Integral alternating face map chain complex of a simplicial set. -/
noncomputable def chainComplex (Z : SSet.{0}) : ChainComplex AddCommGrpCat.{0} ℕ :=
  (alternatingFaceMapComplex AddCommGrpCat.{0}).obj (Z ⋙ AddCommGrpCat.free.{0})

/-- Induced chain map on integral chain complexes. -/
noncomputable def chainMap {Z₁ Z₂ : SSet.{0}} (φ : Z₁ ⟶ Z₂) :
    chainComplex Z₁ ⟶ chainComplex Z₂ :=
  (alternatingFaceMapComplex AddCommGrpCat.{0}).map
    (CategoryTheory.Functor.whiskerRight φ AddCommGrpCat.free.{0})

/-- Integral simplicial homology `H_k(Z, ℤ)`. -/
noncomputable def homology (Z : SSet.{0}) (k : ℕ) : AddCommGrpCat.{0} :=
  (chainComplex Z).homology k

/-- Induced homomorphism on integral simplicial homology `H_k(Z₁, ℤ) ⟶ H_k(Z₂, ℤ)`. -/
noncomputable def homologyMap {Z₁ Z₂ : SSet.{0}} (φ : Z₁ ⟶ Z₂) (k : ℕ) :
    homology Z₁ k ⟶ homology Z₂ k :=
  HomologicalComplex.homologyMap (chainMap φ) k

def SurjectiveProp : Prop :=
  ∀ (X Y : BiSSet) (f : X ⟶ Y),
    (∀ n k : ℕ, Function.Surjective (homologyMap (colMap f n) k)) →
      ∀ k : ℕ, Function.Surjective (homologyMap (diagMap f) k)

def InjectiveProp : Prop :=
  ∀ (X Y : BiSSet) (f : X ⟶ Y),
    (∀ n k : ℕ, Function.Injective (homologyMap (colMap f n) k)) →
      ∀ k : ℕ, Function.Injective (homologyMap (diagMap f) k)

theorem main : SurjectiveProp ∨ InjectiveProp := by
  sorry

end OMA.S_mo_301915
