import OMAStatements.S_mo_467223
import Mathlib

namespace MO467223

noncomputable section

open CategoryTheory AlgebraicTopology Topology Filter OMA.S_mo_467223
open scoped Classical Topology

/-!
# Singular Chain Model and Barycentric Subdivision for MO 467223

Provides:
1. A concrete `Finsupp`-based model `SChain X k := SingSimp X k →₀ ℚ` canonically isomorphic
   via `chainIso X k` to `((singularChainComplexFunctor (ModuleCat ℚ)).obj (ModuleCat.of ℚ ℚ)).obj X |>.X k`,
   intertwining differentials and induced maps.
2. Affine chains `AffChain m k`, coning `affCone`, barycentric subdivision `affSd`,
   chain homotopy `affHomotopy`, and diameter shrinkage by `k / (k + 1)`.
3. Transfer `singSd` / `singHomotopy` to any `X : TopCat.{0}` and `exists_small_homologous_cycle`
   for any finite open cover `U : Fin d → Set X`.
-/




/-! ### 1. Concrete `Finsupp` model of singular chains -/

/-- Standard topological `k`-simplex `SimplexCategory.toTop.obj [k]`. -/
abbrev ΔTop (k : ℕ) : TopCat.{0} :=
  SimplexCategory.toTop.{0}.obj (SimplexCategory.mk k)

/-- Type of singular `k`-simplices in `X : TopCat.{0}`. -/
abbrev SingSimp (X : TopCat.{0}) (k : ℕ) : Type 0 :=
  (TopCat.toSSet.{0}.obj X).obj (Opposite.op (SimplexCategory.mk k))

/-- Extract the underlying morphism `ΔTop k ⟶ X` of a singular `k`-simplex. -/
def singHom {X : TopCat.{0}} {k : ℕ} (σ : SingSimp X k) : ΔTop k ⟶ X :=
  σ.down

/-- Construct a singular `k`-simplex from a morphism `ΔTop k ⟶ X`. -/
def mkSingSimp {X : TopCat.{0}} {k : ℕ} (f : ΔTop k ⟶ X) : SingSimp X k :=
  ULift.up f

lemma singHom_mkSingSimp {X : TopCat.{0}} {k : ℕ} (f : ΔTop k ⟶ X) :
    singHom (mkSingSimp f) = f := rfl

lemma singSimp_ext {X : TopCat.{0}} {k : ℕ} {σ τ : SingSimp X k}
    (h : singHom σ = singHom τ) : σ = τ :=
  ULift.ext _ _ h

/-- Underlying point evaluation of a singular `k`-simplex on `stdSimplex ℝ (Fin (k + 1))`. -/
def singEval {X : TopCat.{0}} {k : ℕ} (σ : SingSimp X k)
    (t : stdSimplex ℝ (Fin (k + 1))) : X :=
  singHom σ (ULift.up t)

lemma continuous_singEval {X : TopCat.{0}} {k : ℕ} (σ : SingSimp X k) :
    Continuous (singEval σ) :=
  (singHom σ).hom.continuous.comp continuous_uliftUp

/-- Concrete `ℚ`-module of singular `k`-chains in `X`. -/
abbrev SChain (X : TopCat.{0}) (k : ℕ) : Type 0 :=
  SingSimp X k →₀ ℚ

/-- Mathlib's singular chain complex with `ℚ` coefficients. -/
abbrev singChain (X : TopCat.{0}) : ChainComplex (ModuleCat.{0} ℚ) ℕ :=
  ((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{0} ℚ)).obj (ModuleCat.of ℚ ℚ)).obj X

/-- Morphism of singular chain complexes induced by `f : X ⟶ Y`. -/
abbrev singChainMap {X Y : TopCat.{0}} (f : X ⟶ Y) : singChain X ⟶ singChain Y :=
  ((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{0} ℚ)).obj (ModuleCat.of ℚ ℚ)).map f

/-- `i`-th face of a singular `(k + 1)`-simplex. -/
def singFace {X : TopCat.{0}} {k : ℕ} (i : Fin (k + 2)) (σ : SingSimp X (k + 1)) :
    SingSimp X k :=
  (TopCat.toSSet.{0}.obj X).δ i σ

/-- Pushforward of a singular `k`-simplex along `f : X ⟶ Y`. -/
def singSimpMap {X Y : TopCat.{0}} (f : X ⟶ Y) {k : ℕ} (σ : SingSimp X k) :
    SingSimp Y k :=
  (TopCat.toSSet.{0}.map f).app (Opposite.op (SimplexCategory.mk k)) σ

lemma singHom_singSimpMap {X Y : TopCat.{0}} (f : X ⟶ Y) {k : ℕ} (σ : SingSimp X k) :
    singHom (singSimpMap f σ) = singHom σ ≫ f := rfl

lemma singHom_singFace {X : TopCat.{0}} {k : ℕ} (i : Fin (k + 2)) (σ : SingSimp X (k + 1)) :
    singHom (singFace i σ) = SimplexCategory.toTop.{0}.map (SimplexCategory.δ i) ≫ singHom σ := rfl

lemma singSimpMap_comp {X Y Z : TopCat.{0}} (f : X ⟶ Y) (g : Y ⟶ Z) {k : ℕ} (σ : SingSimp X k) :
    singSimpMap (f ≫ g) σ = singSimpMap g (singSimpMap f σ) := by
  apply singSimp_ext
  exact (Category.assoc (singHom σ) f g).symm

lemma singSimpMap_id {X : TopCat.{0}} {k : ℕ} (σ : SingSimp X k) :
    singSimpMap (𝟙 X) σ = σ := by
  apply singSimp_ext
  exact Category.comp_id (singHom σ)

lemma singSimpMap_face {X Y : TopCat.{0}} (f : X ⟶ Y) {k : ℕ} (i : Fin (k + 2))
    (σ : SingSimp X (k + 1)) :
    singFace i (singSimpMap f σ) = singSimpMap f (singFace i σ) := by
  apply singSimp_ext
  rw [singHom_singFace, singHom_singSimpMap, singHom_singSimpMap, singHom_singFace, Category.assoc]

/-- Pushforward of concrete singular chains along `f : X ⟶ Y`. -/
def sChainMap {X Y : TopCat.{0}} (f : X ⟶ Y) (k : ℕ) : SChain X k →ₗ[ℚ] SChain Y k :=
  Finsupp.lmapDomain ℚ ℚ (singSimpMap f)

lemma sChainMap_single {X Y : TopCat.{0}} (f : X ⟶ Y) (k : ℕ) (σ : SingSimp X k) (a : ℚ) :
    sChainMap f k (Finsupp.single σ a) = Finsupp.single (singSimpMap f σ) a := by
  rw [sChainMap, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]

lemma sChainMap_comp {X Y Z : TopCat.{0}} (f : X ⟶ Y) (g : Y ⟶ Z) (k : ℕ) (c : SChain X k) :
    sChainMap (f ≫ g) k c = sChainMap g k (sChainMap f k c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single σ a => simp [sChainMap_single, singSimpMap_comp]

lemma sChainMap_id {X : TopCat.{0}} (k : ℕ) (c : SChain X k) :
    sChainMap (𝟙 X) k c = c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single σ a => simp [sChainMap_single, singSimpMap_id]

/-- Boundary map on concrete singular chains `SChain X (k + 1) →ₗ[ℚ] SChain X k`. -/
def sChainBdry (X : TopCat.{0}) (k : ℕ) : SChain X (k + 1) →ₗ[ℚ] SChain X k :=
  Finsupp.linearCombination ℚ fun σ : SingSimp X (k + 1) =>
    ∑ i : Fin (k + 2), (-1 : ℤ) ^ (i : ℕ) • Finsupp.single (singFace i σ) (1 : ℚ)

lemma sChainBdry_single (X : TopCat.{0}) (k : ℕ) (σ : SingSimp X (k + 1)) :
    sChainBdry X k (Finsupp.single σ 1) =
      ∑ i : Fin (k + 2), (-1 : ℤ) ^ (i : ℕ) • Finsupp.single (singFace i σ) (1 : ℚ) := by
  simp [sChainBdry]

lemma sChainMap_bdry {X Y : TopCat.{0}} (f : X ⟶ Y) (k : ℕ) (c : SChain X (k + 1)) :
    sChainBdry Y k (sChainMap f (k + 1) c) = sChainMap f k (sChainBdry X k c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single σ a =>
    have h1 : Finsupp.single σ a = a • Finsupp.single σ 1 := by simp [Finsupp.smul_single]
    rw [h1, LinearMap.map_smul, LinearMap.map_smul, LinearMap.map_smul, LinearMap.map_smul]
    congr 1
    rw [sChainMap_single, sChainBdry_single, sChainBdry_single, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_zsmul, sChainMap_single, singSimpMap_face]

/-- Augmentation `ε : SChain X 0 →ₗ[ℚ] ℚ` summing coefficients. -/
def sChainAug (X : TopCat.{0}) : SChain X 0 →ₗ[ℚ] ℚ :=
  Finsupp.linearCombination ℚ (fun _ : SingSimp X 0 => (1 : ℚ))

lemma sChainAug_single (X : TopCat.{0}) (σ : SingSimp X 0) :
    sChainAug X (Finsupp.single σ 1) = 1 := by
  simp [sChainAug]

lemma sChainAug_bdry (X : TopCat.{0}) (c : SChain X 1) :
    sChainAug X (sChainBdry X 0 c) = 0 := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single σ a =>
    have h1 : Finsupp.single σ a = a • Finsupp.single σ 1 := by simp [Finsupp.smul_single]
    rw [h1, LinearMap.map_smul, LinearMap.map_smul]
    have h0 : sChainAug X (sChainBdry X 0 (Finsupp.single σ 1)) = 0 := by
      rw [sChainBdry_single, Fin.sum_univ_two]
      simp [sChainAug_single]
    rw [h0, smul_zero]

/-- Generator `ι σ 1` inside `↥((singChain X).X k)`. -/
def singIota (X : TopCat.{0}) (k : ℕ) (σ : SingSimp X k) : ↥((singChain X).X k) :=
  (Limits.Sigma.ι (fun _ : SingSimp X k => ModuleCat.of ℚ ℚ) σ) (1 : ℚ)

/-- Linear map `SChain X k →ₗ[ℚ] ↥((singChain X).X k)` sending `single σ 1 ↦ singIota X k σ`. -/
def chainToObj (X : TopCat.{0}) (k : ℕ) : SChain X k →ₗ[ℚ] ↥((singChain X).X k) :=
  Finsupp.linearCombination ℚ (singIota X k)

/-- Categorical inverse `(singChain X).X k ⟶ ModuleCat.of ℚ (SChain X k)`. -/
def objToChainHom (X : TopCat.{0}) (k : ℕ) :
    (singChain X).X k ⟶ ModuleCat.of ℚ (SChain X k) :=
  Limits.Sigma.desc fun σ : SingSimp X k =>
    ModuleCat.ofHom (LinearMap.toSpanSingleton ℚ (SChain X k) (Finsupp.single σ (1 : ℚ)))

lemma objToChain_chainToObj (X : TopCat.{0}) (k : ℕ) (c : SChain X k) :
    objToChainHom X k (chainToObj X k c) = c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single σ a =>
    have h1 : Finsupp.single σ a = a • Finsupp.single σ 1 := by simp [Finsupp.smul_single]
    rw [h1, LinearMap.map_smul, (objToChainHom X k).hom.map_smul]
    congr 1
    have hval : chainToObj X k (Finsupp.single σ 1) = singIota X k σ := by
      unfold chainToObj
      rw [Finsupp.linearCombination_single]
      exact @MulAction.one_smul ℚ ↥((singChain X).X k) _ ((singChain X).X k).isModule.toMulAction _
    rw [hval]
    have hcomp : Limits.Sigma.ι (fun _ : SingSimp X k => ModuleCat.of ℚ ℚ) σ ≫ objToChainHom X k =
        ModuleCat.ofHom (LinearMap.toSpanSingleton ℚ (SChain X k) (Finsupp.single σ (1 : ℚ))) :=
      Limits.Sigma.ι_desc _ σ
    have hev := congrArg (fun f : ModuleCat.of ℚ ℚ ⟶ ModuleCat.of ℚ (SChain X k) => f.hom (1 : ℚ)) hcomp
    simp only [ModuleCat.hom_ofHom, LinearMap.toSpanSingleton_apply, one_smul] at hev
    exact hev

lemma chainToObj_objToChain (X : TopCat.{0}) (k : ℕ) (x : ↥((singChain X).X k)) :
    chainToObj X k (objToChainHom X k x) = x := by
  let g : (∐ fun _ : SingSimp X k => ModuleCat.of ℚ ℚ) ⟶
      (∐ fun _ : SingSimp X k => ModuleCat.of ℚ ℚ) :=
    objToChainHom X k ≫ ModuleCat.ofHom (chainToObj X k)
  have hcomp : g = 𝟙 (∐ fun _ : SingSimp X k => ModuleCat.of ℚ ℚ) := by
    apply Limits.Sigma.hom_ext
    intro σ
    rw [Category.comp_id]
    change (Limits.Sigma.ι (fun _ : SingSimp X k => ModuleCat.of ℚ ℚ) σ ≫ objToChainHom X k) ≫
        ModuleCat.ofHom (chainToObj X k) =
      Limits.Sigma.ι (fun _ : SingSimp X k => ModuleCat.of ℚ ℚ) σ
    have h1 : Limits.Sigma.ι (fun _ : SingSimp X k => ModuleCat.of ℚ ℚ) σ ≫ objToChainHom X k =
        ModuleCat.ofHom (LinearMap.toSpanSingleton ℚ (SChain X k) (Finsupp.single σ (1 : ℚ))) :=
      Limits.Sigma.ι_desc _ σ
    rw [h1]
    ext
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom,
      LinearMap.toSpanSingleton_apply, one_smul]
    unfold chainToObj
    rw [Finsupp.linearCombination_single]
    exact @MulAction.one_smul ℚ ↥((singChain X).X k) _ ((singChain X).X k).isModule.toMulAction _
  have hev := congrArg
    (fun f : (∐ fun _ : SingSimp X k => ModuleCat.of ℚ ℚ) ⟶
        (∐ fun _ : SingSimp X k => ModuleCat.of ℚ ℚ) => f.hom x) hcomp
  simp only [g, ModuleCat.hom_id] at hev
  exact hev

/-- Canonical `LinearEquiv` between `SChain X k` and `↥((singChain X).X k)`. -/
def chainIso (X : TopCat.{0}) (k : ℕ) : SChain X k ≃ₗ[ℚ] ↥((singChain X).X k) :=
  LinearEquiv.ofLinearMap (chainToObj X k) (objToChainHom X k).hom
    (LinearMap.ext (chainToObj_objToChain X k))
    (LinearMap.ext (objToChain_chainToObj X k))

lemma chainIso_apply_single (X : TopCat.{0}) (k : ℕ) (σ : SingSimp X k) :
    chainIso X k (Finsupp.single σ 1) = singIota X k σ := by
  change chainToObj X k (Finsupp.single σ 1) = singIota X k σ
  unfold chainToObj
  rw [Finsupp.linearCombination_single]
  exact @MulAction.one_smul ℚ ↥((singChain X).X k) _ ((singChain X).X k).isModule.toMulAction _

lemma singChain_d_comp_iota (X : TopCat.{0}) (k : ℕ) (σ : SingSimp X (k + 1)) :
    ((singChain X).d (k + 1) k) (singIota X (k + 1) σ) =
      ∑ i : Fin (k + 2), (-1 : ℤ) ^ (i : ℕ) • singIota X k (singFace i σ) := by
  let d' : (∐ fun _ : SingSimp X (k + 1) => ModuleCat.of ℚ ℚ) ⟶
      (∐ fun _ : SingSimp X k => ModuleCat.of ℚ ℚ) :=
    ∑ i : Fin (k + 2), (-1 : ℤ) ^ (i : ℕ) •
      Limits.Sigma.map' (f := fun _ : SingSimp X (k + 1) => ModuleCat.of ℚ ℚ)
        (g := fun _ : SingSimp X k => ModuleCat.of ℚ ℚ)
        (singFace i) (fun _ => 𝟙 (ModuleCat.of ℚ ℚ))
  have hd : ((singChain X).d (k + 1) k :
      (∐ fun _ : SingSimp X (k + 1) => ModuleCat.of ℚ ℚ) ⟶
      (∐ fun _ : SingSimp X k => ModuleCat.of ℚ ℚ)) = d' := by
    simp [d', singChain, singularChainComplexFunctor, SSet.chainComplexFunctor,
      alternatingFaceMapComplex]; rfl
  have hcomp : Limits.Sigma.ι (fun _ : SingSimp X (k + 1) => ModuleCat.of ℚ ℚ) σ ≫ d' =
      ∑ i : Fin (k + 2), (-1 : ℤ) ^ (i : ℕ) •
        Limits.Sigma.ι (fun _ : SingSimp X k => ModuleCat.of ℚ ℚ) (singFace i σ) := by
    dsimp only [d']
    rw [Preadditive.comp_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Preadditive.comp_zsmul, Limits.Sigma.ι_comp_map', Category.id_comp]
  have hcomp' : Limits.Sigma.ι (fun _ : SingSimp X (k + 1) => ModuleCat.of ℚ ℚ) σ ≫
      (singChain X).d (k + 1) k =
      ∑ i : Fin (k + 2), (-1 : ℤ) ^ (i : ℕ) •
        Limits.Sigma.ι (fun _ : SingSimp X k => ModuleCat.of ℚ ℚ) (singFace i σ) := by
    change Limits.Sigma.ι (fun _ : SingSimp X (k + 1) => ModuleCat.of ℚ ℚ) σ ≫
      ((singChain X).d (k + 1) k :
        (∐ fun _ : SingSimp X (k + 1) => ModuleCat.of ℚ ℚ) ⟶
        (∐ fun _ : SingSimp X k => ModuleCat.of ℚ ℚ)) = _
    rw [hd]; exact hcomp
  have hev := congrArg (fun f : ModuleCat.of ℚ ℚ ⟶ (singChain X).X k => f.hom (1 : ℚ)) hcomp'
  have hrhs : (∑ i : Fin (k + 2), (-1 : ℤ) ^ (i : ℕ) •
      Limits.Sigma.ι (fun _ : SingSimp X k => ModuleCat.of ℚ ℚ) (singFace i σ)).hom (1 : ℚ) =
      ∑ i : Fin (k + 2), (-1 : ℤ) ^ (i : ℕ) • singIota X k (singFace i σ) := by
    rw [ModuleCat.hom_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ModuleCat.hom_zsmul]
    rfl
  exact hev.trans hrhs

lemma chainIso_bdry (X : TopCat.{0}) (k : ℕ) (c : SChain X (k + 1)) :
    ((singChain X).d (k + 1) k) (chainIso X (k + 1) c) = chainIso X k (sChainBdry X k c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single σ a =>
    have h1 : Finsupp.single σ a = a • Finsupp.single σ 1 := by simp [Finsupp.smul_single]
    rw [h1, LinearEquiv.map_smul, ((singChain X).d (k + 1) k).hom.map_smul,
      LinearMap.map_smul, LinearEquiv.map_smul]
    congr 1
    rw [chainIso_apply_single, singChain_d_comp_iota, sChainBdry_single, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_zsmul, chainIso_apply_single]

lemma chainIso_map {X Y : TopCat.{0}} (f : X ⟶ Y) (k : ℕ) (c : SChain X k) :
    ((singChainMap f).f k) (chainIso X k c) = chainIso Y k (sChainMap f k c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single σ a =>
    have h1 : Finsupp.single σ a = a • Finsupp.single σ 1 := by simp [Finsupp.smul_single]
    rw [h1, LinearEquiv.map_smul, ((singChainMap f).f k).hom.map_smul,
      LinearMap.map_smul, LinearEquiv.map_smul]
    congr 1
    rw [chainIso_apply_single, sChainMap_single, chainIso_apply_single]
    have hcomp : Limits.Sigma.ι (fun _ : SingSimp X k => ModuleCat.of ℚ ℚ) σ ≫ (singChainMap f).f k =
        Limits.Sigma.ι (fun _ : SingSimp Y k => ModuleCat.of ℚ ℚ) (singSimpMap f σ) :=
      Limits.colimit.ι_desc _ _
    have hev := congrArg (fun g : ModuleCat.of ℚ ℚ ⟶ (singChain Y).X k => g.hom (1 : ℚ)) hcomp
    exact hev

lemma sChainBdry_comp_bdry (X : TopCat.{0}) (k : ℕ) (c : SChain X (k + 2)) :
    sChainBdry X k (sChainBdry X (k + 1) c) = 0 := by
  apply (chainIso X k).injective
  rw [map_zero, ← chainIso_bdry, ← chainIso_bdry]
  have hd2 := HomologicalComplex.d_comp_d (singChain X) (k + 2) (k + 1) k
  have hev := congrArg (fun f : (singChain X).X (k + 2) ⟶ (singChain X).X k =>
    f.hom (chainIso X (k + 2) c)) hd2
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_zero, LinearMap.zero_apply] at hev
  exact hev

/-! ### 2. Affine simplices, cones, and barycentric subdivision on `stdSimplex` -/

/-- Type of vertices of an affine `k`-simplex in `stdSimplex ℝ (Fin (m + 1))`. -/
abbrev AffVert (m k : ℕ) : Type 0 := Fin (k + 1) → stdSimplex ℝ (Fin (m + 1))

/-- Free `ℚ`-module of formal affine `k`-chains in `Δ^m`. -/
abbrev AffChain (m k : ℕ) : Type 0 := AffVert m k →₀ ℚ

/-- Affine map `Δ^k → Δ^m` spanned by vertices `v : AffVert m k`. -/
def affFun {m k : ℕ} (v : AffVert m k) (t : stdSimplex ℝ (Fin (k + 1))) :
    stdSimplex ℝ (Fin (m + 1)) :=
  ⟨∑ r : Fin (k + 1), t.1 r • (v r).1, by
    refine ⟨fun j => ?_, ?_⟩
    · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact Finset.sum_nonneg fun r _ => mul_nonneg (t.2.1 r) ((v r).2.1 j)
    · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_comm]
      have hterm : ∀ r : Fin (k + 1), ∑ j : Fin (m + 1), t.1 r * (v r).1 j = t.1 r := fun r => by
        rw [← Finset.mul_sum, (v r).2.2, mul_one]
      simp_rw [hterm]
      exact t.2.2⟩

lemma continuous_affFun {m k : ℕ} (v : AffVert m k) : Continuous (affFun v) := by
  refine Continuous.subtype_mk ?_ _
  refine continuous_finsetSum Finset.univ fun r _ => ?_
  exact ((continuous_apply r).comp continuous_subtype_val).smul continuous_const

/-- Singular `k`-simplex in `ΔTop m` associated with vertices `v : AffVert m k`. -/
def affSimp {m k : ℕ} (v : AffVert m k) : SingSimp (ΔTop m) k :=
  mkSingSimp (TopCat.ofHom
    { toFun := fun t => ULift.up (affFun v t.down)
      continuous_toFun := continuous_uliftUp.comp ((continuous_affFun v).comp continuous_uliftDown) })

/-- Standard basis vertices of `Δ^m`. -/
def stdVert (m : ℕ) : AffVert m m := fun r =>
  ⟨Pi.single (M := fun _ => ℝ) r (1 : ℝ), by
    refine ⟨fun j => ?_, ?_⟩
    · by_cases h : j = r
      · subst h; simp
      · simp [Pi.single_eq_of_ne h]
    · simp⟩

lemma affFun_stdVert {m : ℕ} (t : stdSimplex ℝ (Fin (m + 1))) :
    affFun (stdVert m) t = t := by
  apply Subtype.ext
  funext j
  simp only [affFun, stdVert, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single j]
  · simp
  · intro r _ hr; simp [Pi.single_eq_of_ne (Ne.symm hr)]
  · intro h; exact (h (Finset.mem_univ j)).elim

lemma affFun_apply_stdVert {m k : ℕ} (v : AffVert m k) (r : Fin (k + 1)) :
    affFun v (stdVert k r) = v r := by
  apply Subtype.ext
  funext c
  simp only [affFun, stdVert, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single r]
  · simp
  · intro s _ hs; simp [Pi.single_eq_of_ne hs]
  · intro h; exact (h (Finset.mem_univ r)).elim

lemma affSimp_injective {m k : ℕ} : Function.Injective (@affSimp m k) := by
  intro u v h
  funext r
  have hr := congrArg (fun σ : SingSimp (ΔTop m) k => (singEval σ (stdVert k r)).down) h
  change affFun u (stdVert k r) = affFun v (stdVert k r) at hr
  rwa [affFun_apply_stdVert, affFun_apply_stdVert] at hr

lemma affSimp_stdVert (m : ℕ) : affSimp (stdVert m) = mkSingSimp (𝟙 (ΔTop m)) := by
  apply singSimp_ext
  ext t
  cases t with | up s =>
  change ULift.up (affFun (stdVert m) s) = ULift.up s
  exact congrArg ULift.up (affFun_stdVert s)

lemma singSimpMap_affSimp_id {X : TopCat.{0}} {k : ℕ} (σ : SingSimp X k) :
    singSimpMap (singHom σ) (affSimp (stdVert k)) = σ := by
  apply singSimp_ext
  rw [singHom_singSimpMap, affSimp_stdVert, singHom_mkSingSimp, Category.id_comp]

lemma stdSimplex_map_sum {m p q : ℕ} (f : Fin (p + 1) → Fin (q + 1))
    (t : stdSimplex ℝ (Fin (p + 1))) (g : Fin (q + 1) → Fin (m + 1) → ℝ) :
    ∑ j : Fin (q + 1), (stdSimplex.map f t).1 j • g j = ∑ r : Fin (p + 1), t.1 r • g (f r) := by
  have h1 : (stdSimplex.map f t).1 =
      ⇑(Finsupp.mapDomain f (Finsupp.equivFunOnFinite.symm t.1)) := rfl
  rw [h1]
  have hL : ∑ j : Fin (q + 1),
      (Finsupp.mapDomain f (Finsupp.equivFunOnFinite.symm t.1) j) • g j =
      (Finsupp.mapDomain f (Finsupp.equivFunOnFinite.symm t.1)).sum (fun j a => a • g j) :=
    (Finsupp.sum_fintype (Finsupp.mapDomain f (Finsupp.equivFunOnFinite.symm t.1))
      (fun j a => a • g j) (fun j => zero_smul ℝ (g j))).symm
  have hR : ∑ r : Fin (p + 1), t.1 r • g (f r) =
      (Finsupp.equivFunOnFinite.symm t.1).sum (fun r a => a • g (f r)) :=
    (Finsupp.sum_fintype (Finsupp.equivFunOnFinite.symm t.1)
      (fun r a => a • g (f r)) (fun r => zero_smul ℝ (g (f r)))).symm
  rw [hL, hR]
  exact Finsupp.sum_mapDomain_index (h := fun j a => a • g j)
    (fun j => zero_smul ℝ (g j)) (fun j a b => add_smul a b (g j))

lemma affFun_stdSimplex_map {m p q : ℕ} (v : AffVert m q) (f : Fin (p + 1) → Fin (q + 1))
    (t : stdSimplex ℝ (Fin (p + 1))) :
    affFun v (stdSimplex.map f t) = affFun (v ∘ f) t := by
  apply Subtype.ext
  exact stdSimplex_map_sum f t (fun j => (v j).1)

lemma singFace_affSimp {m k : ℕ} (i : Fin (k + 2)) (v : AffVert m (k + 1)) :
    singFace i (affSimp v) = affSimp (v ∘ Fin.succAbove i) := by
  apply singSimp_ext
  ext t
  cases t with | up s =>
  change ULift.up (affFun v (stdSimplex.map (Fin.succAbove i) s)) =
    ULift.up (affFun (v ∘ Fin.succAbove i) s)
  exact congrArg ULift.up (affFun_stdSimplex_map v (Fin.succAbove i) s)

lemma affFun_comp_affFun {m p k : ℕ} (u : AffVert m p) (v : AffVert p k)
    (t : stdSimplex ℝ (Fin (k + 1))) :
    affFun u (affFun v t) = affFun (fun r => affFun u (v r)) t := by
  apply Subtype.ext
  funext c
  simp only [affFun, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

lemma singSimpMap_affSimp {m p k : ℕ} (u : AffVert m p) (v : AffVert p k) :
    singSimpMap (singHom (affSimp u)) (affSimp v) = affSimp (fun r => affFun u (v r)) := by
  apply singSimp_ext
  ext t
  cases t with | up s =>
  change ULift.up (affFun u (affFun v s)) = ULift.up (affFun (fun r => affFun u (v r)) s)
  exact congrArg ULift.up (affFun_comp_affFun u v s)

/-- Realization `AffChain m k →ₗ[ℚ] SChain (ΔTop m) k`. -/
def affToSing (m k : ℕ) : AffChain m k →ₗ[ℚ] SChain (ΔTop m) k :=
  Finsupp.lmapDomain ℚ ℚ (@affSimp m k)

lemma affToSing_single (m k : ℕ) (v : AffVert m k) (a : ℚ) :
    affToSing m k (Finsupp.single v a) = Finsupp.single (affSimp v) a := by
  rw [affToSing, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]

lemma affToSing_injective (m k : ℕ) : Function.Injective (affToSing m k) :=
  Finsupp.mapDomain_injective affSimp_injective

/-- Affine boundary map `AffChain m (k + 1) →ₗ[ℚ] AffChain m k`. -/
def affBdry (m k : ℕ) : AffChain m (k + 1) →ₗ[ℚ] AffChain m k :=
  Finsupp.linearCombination ℚ fun v : AffVert m (k + 1) =>
    ∑ i : Fin (k + 2), (-1 : ℤ) ^ (i : ℕ) • Finsupp.single (v ∘ Fin.succAbove i) (1 : ℚ)

lemma affBdry_single (m k : ℕ) (v : AffVert m (k + 1)) :
    affBdry m k (Finsupp.single v 1) =
      ∑ i : Fin (k + 2), (-1 : ℤ) ^ (i : ℕ) • Finsupp.single (v ∘ Fin.succAbove i) (1 : ℚ) := by
  simp [affBdry]

lemma affToSing_bdry (m k : ℕ) (c : AffChain m (k + 1)) :
    sChainBdry (ΔTop m) k (affToSing m (k + 1) c) = affToSing m k (affBdry m k c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single v a =>
    have h1 : Finsupp.single v a = a • Finsupp.single v 1 := by simp [Finsupp.smul_single]
    rw [h1, LinearMap.map_smul, LinearMap.map_smul, LinearMap.map_smul, LinearMap.map_smul]
    congr 1
    rw [affToSing_single, sChainBdry_single, affBdry_single, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_zsmul, affToSing_single, singFace_affSimp]

/-- Affine augmentation `AffChain m 0 →ₗ[ℚ] ℚ`. -/
def affAug (m : ℕ) : AffChain m 0 →ₗ[ℚ] ℚ :=
  Finsupp.linearCombination ℚ (fun _ : AffVert m 0 => (1 : ℚ))

lemma affAug_single (m : ℕ) (v : AffVert m 0) : affAug m (Finsupp.single v 1) = 1 := by
  simp [affAug]

lemma affAug_bdry (m : ℕ) (c : AffChain m 1) : affAug m (affBdry m 0 c) = 0 := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single v a =>
    have h1 : Finsupp.single v a = a • Finsupp.single v 1 := by simp [Finsupp.smul_single]
    rw [h1, LinearMap.map_smul, LinearMap.map_smul]
    have h0 : affAug m (affBdry m 0 (Finsupp.single v 1)) = 0 := by
      rw [affBdry_single, Fin.sum_univ_two]
      simp [affAug_single]
    rw [h0, smul_zero]

lemma affBdry_comp_bdry (m k : ℕ) (c : AffChain m (k + 2)) :
    affBdry m k (affBdry m (k + 1) c) = 0 := by
  apply affToSing_injective m k
  rw [map_zero, ← affToSing_bdry, ← affToSing_bdry]
  exact sChainBdry_comp_bdry (ΔTop m) k (affToSing m (k + 2) c)

/-- Cone operator `AffChain m k →ₗ[ℚ] AffChain m (k + 1)` from a vertex `w ∈ Δ^m`. -/
def affCone {m k : ℕ} (w : stdSimplex ℝ (Fin (m + 1))) :
    AffChain m k →ₗ[ℚ] AffChain m (k + 1) :=
  Finsupp.lmapDomain ℚ ℚ (fun v : AffVert m k => Fin.cons w v)

lemma affCone_single {m k : ℕ} (w : stdSimplex ℝ (Fin (m + 1))) (v : AffVert m k) (a : ℚ) :
    affCone w (Finsupp.single v a) = Finsupp.single (Fin.cons w v) a := by
  rw [affCone, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]

lemma affBdry_affCone_zero {m : ℕ} (w : stdSimplex ℝ (Fin (m + 1))) (c : AffChain m 0) :
    affBdry m 0 (affCone w c) = c - affAug m c • Finsupp.single (fun _ : Fin 1 => w) (1 : ℚ) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy, add_smul]; abel
  | single v a =>
    have h1 : Finsupp.single v a = a • Finsupp.single v 1 := by simp [Finsupp.smul_single]
    rw [h1, LinearMap.map_smul, LinearMap.map_smul, LinearMap.map_smul, smul_assoc, ← smul_sub]
    congr 1
    rw [affCone_single, affBdry_single, affAug_single, one_smul, Fin.sum_univ_two]
    have h0 : Fin.cons w v ∘ Fin.succAbove (0 : Fin 2) = v := by
      funext r; fin_cases r; rfl
    have h1' : Fin.cons w v ∘ Fin.succAbove (1 : Fin 2) = fun _ : Fin 1 => w := by
      funext r; fin_cases r; rfl
    rw [h0, h1']
    simp [sub_eq_add_neg]

lemma affBdry_affCone_succ {m k : ℕ} (w : stdSimplex ℝ (Fin (m + 1))) (c : AffChain m (k + 1)) :
    affBdry m (k + 1) (affCone w c) = c - affCone w (affBdry m k c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]; abel
  | single v a =>
    have h1 : Finsupp.single v a = a • Finsupp.single v 1 := by simp [Finsupp.smul_single]
    rw [h1, LinearMap.map_smul, LinearMap.map_smul, LinearMap.map_smul, LinearMap.map_smul, ← smul_sub]
    congr 1
    rw [affCone_single, affBdry_single, Fin.sum_univ_succ, affBdry_single, map_sum]
    have h0 : Fin.cons w v ∘ Fin.succAbove (0 : Fin (k + 3)) = v := by
      funext r; simp [Fin.succAbove_zero]
    rw [h0]
    simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_succ, pow_succ', neg_one_mul, neg_smul,
      Finset.sum_neg_distrib, sub_eq_add_neg]
    congr 1
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_zsmul, affCone_single]
    congr 2
    funext r
    refine Fin.cases ?_ ?_ r
    · simp only [Function.comp_apply, Fin.succ_succAbove_zero, Fin.cons_zero]
    · intro s
      simp only [Function.comp_apply, Fin.succ_succAbove_succ, Fin.cons_succ]

/-- Pushforward of affine chains along any map `g : Δ^p → Δ^m`. -/
def affMap {p m : ℕ} (g : stdSimplex ℝ (Fin (p + 1)) → stdSimplex ℝ (Fin (m + 1))) (k : ℕ) :
    AffChain p k →ₗ[ℚ] AffChain m k :=
  Finsupp.lmapDomain ℚ ℚ (fun v : AffVert p k => g ∘ v)

lemma affMap_single {p m : ℕ} (g : stdSimplex ℝ (Fin (p + 1)) → stdSimplex ℝ (Fin (m + 1)))
    (k : ℕ) (v : AffVert p k) (a : ℚ) :
    affMap g k (Finsupp.single v a) = Finsupp.single (g ∘ v) a := by
  rw [affMap, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]

lemma affMap_bdry {p m : ℕ} (g : stdSimplex ℝ (Fin (p + 1)) → stdSimplex ℝ (Fin (m + 1)))
    (k : ℕ) (c : AffChain p (k + 1)) :
    affBdry m k (affMap g (k + 1) c) = affMap g k (affBdry p k c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single v a =>
    have h1 : Finsupp.single v a = a • Finsupp.single v 1 := by simp [Finsupp.smul_single]
    rw [h1, LinearMap.map_smul, LinearMap.map_smul, LinearMap.map_smul, LinearMap.map_smul]
    congr 1
    rw [affMap_single, affBdry_single, affBdry_single, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_zsmul, affMap_single]; rfl

lemma affMap_cone {p m : ℕ} (g : stdSimplex ℝ (Fin (p + 1)) → stdSimplex ℝ (Fin (m + 1)))
    (k : ℕ) (w : stdSimplex ℝ (Fin (p + 1))) (c : AffChain p k) :
    affMap g (k + 1) (affCone w c) = affCone (g w) (affMap g k c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single v a =>
    rw [affCone_single, affMap_single, affMap_single, affCone_single]
    congr 1
    funext r
    refine Fin.cases rfl (fun _ => rfl) r

/-- Barycenter of vertices `v : AffVert m k` in `Δ^m`. -/
def affBary {m k : ℕ} (v : AffVert m k) : stdSimplex ℝ (Fin (m + 1)) :=
  ⟨((k + 1 : ℝ)⁻¹) • ∑ r : Fin (k + 1), (v r).1, by
    have hk : (0 : ℝ) < (k + 1 : ℝ) := by positivity
    refine ⟨fun j => ?_, ?_⟩
    · simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
      exact mul_nonneg (inv_nonneg.mpr hk.le) (Finset.sum_nonneg fun r _ => (v r).2.1 j)
    · simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
      rw [← Finset.mul_sum, Finset.sum_comm]
      have h1 : ∀ r : Fin (k + 1), ∑ j : Fin (m + 1), (v r).1 j = 1 := fun r => (v r).2.2
      simp_rw [h1]
      simp [hk.ne']⟩

/-- Predicate that a map `g : Δ^p → Δ^m` preserves barycenters (satisfied by all affine maps). -/
def PreservesBary {p m : ℕ} (g : stdSimplex ℝ (Fin (p + 1)) → stdSimplex ℝ (Fin (m + 1))) : Prop :=
  ∀ (k : ℕ) (v : AffVert p k), g (affBary v) = affBary (g ∘ v)

lemma preservesBary_affFun {m p : ℕ} (u : AffVert m p) : PreservesBary (affFun u) := by
  intro k v
  apply Subtype.ext
  funext c
  simp only [affFun, affBary, Function.comp_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  simp_rw [mul_assoc, ← Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]

/-- Barycentric subdivision `affSd m k : AffChain m k →ₗ[ℚ] AffChain m k`. -/
def affSd (m : ℕ) : ∀ k : ℕ, AffChain m k →ₗ[ℚ] AffChain m k
  | 0 => LinearMap.id
  | k + 1 =>
    Finsupp.linearCombination ℚ fun v : AffVert m (k + 1) =>
      affCone (affBary v) (affSd m k (affBdry m k (Finsupp.single v 1)))

lemma affSd_zero (m : ℕ) (c : AffChain m 0) : affSd m 0 c = c := rfl

lemma affSd_succ_single (m k : ℕ) (v : AffVert m (k + 1)) :
    affSd m (k + 1) (Finsupp.single v 1) =
      affCone (affBary v) (affSd m k (affBdry m k (Finsupp.single v 1))) := by
  simp [affSd]

lemma affMap_affSd {p m : ℕ} {g : stdSimplex ℝ (Fin (p + 1)) → stdSimplex ℝ (Fin (m + 1))}
    (hg : PreservesBary g) : ∀ (k : ℕ) (c : AffChain p k),
    affMap g k (affSd p k c) = affSd m k (affMap g k c)
  | 0, _ => rfl
  | k + 1, c => by
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp [hx, hy]
    | single v a =>
      have h1 : Finsupp.single v a = a • Finsupp.single v 1 := by simp [Finsupp.smul_single]
      rw [h1, LinearMap.map_smul, LinearMap.map_smul, LinearMap.map_smul, LinearMap.map_smul]
      congr 1
      rw [affMap_single, affSd_succ_single, affSd_succ_single, affMap_cone, hg (k + 1) v,
        affMap_affSd hg k, ← affMap_bdry, affMap_single]

lemma affBdry_affSd (m : ℕ) : ∀ (k : ℕ) (c : AffChain m (k + 1)),
    affBdry m k (affSd m (k + 1) c) = affSd m k (affBdry m k c)
  | 0, c => by
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp [hx, hy]
    | single v a =>
      have h1 : Finsupp.single v a = a • Finsupp.single v 1 := by simp [Finsupp.smul_single]
      rw [h1, LinearMap.map_smul, LinearMap.map_smul, LinearMap.map_smul, LinearMap.map_smul]
      congr 1
      rw [affSd_succ_single, affSd_zero, affBdry_affCone_zero, affAug_bdry, zero_smul, sub_zero]
  | k + 1, c => by
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp [hx, hy]
    | single v a =>
      have h1 : Finsupp.single v a = a • Finsupp.single v 1 := by simp [Finsupp.smul_single]
      rw [h1, LinearMap.map_smul, LinearMap.map_smul, LinearMap.map_smul, LinearMap.map_smul]
      congr 1
      rw [affSd_succ_single, affBdry_affCone_succ, affBdry_affSd m k, affBdry_comp_bdry,
        map_zero, map_zero, sub_zero]

/-- Chain homotopy `affHomotopy m k : AffChain m k →ₗ[ℚ] AffChain m (k + 1)` from `id` to `affSd`. -/
def affHomotopy (m : ℕ) : ∀ k : ℕ, AffChain m k →ₗ[ℚ] AffChain m (k + 1)
  | 0 => 0
  | k + 1 =>
    Finsupp.linearCombination ℚ fun v : AffVert m (k + 1) =>
      affCone (affBary v)
        (Finsupp.single v 1 - affSd m (k + 1) (Finsupp.single v 1) -
          affHomotopy m k (affBdry m k (Finsupp.single v 1)))

lemma affHomotopy_zero (m : ℕ) (c : AffChain m 0) : affHomotopy m 0 c = 0 := rfl

lemma affHomotopy_succ_single (m k : ℕ) (v : AffVert m (k + 1)) :
    affHomotopy m (k + 1) (Finsupp.single v 1) =
      affCone (affBary v)
        (Finsupp.single v 1 - affSd m (k + 1) (Finsupp.single v 1) -
          affHomotopy m k (affBdry m k (Finsupp.single v 1))) := by
  simp [affHomotopy]

lemma affMap_affHomotopy {p m : ℕ} {g : stdSimplex ℝ (Fin (p + 1)) → stdSimplex ℝ (Fin (m + 1))}
    (hg : PreservesBary g) : ∀ (k : ℕ) (c : AffChain p k),
    affMap g (k + 1) (affHomotopy p k c) = affHomotopy m k (affMap g k c)
  | 0, _ => by simp [affHomotopy]
  | k + 1, c => by
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp [hx, hy]
    | single v a =>
      have h1 : Finsupp.single v a = a • Finsupp.single v 1 := by simp [Finsupp.smul_single]
      rw [h1, LinearMap.map_smul, LinearMap.map_smul, LinearMap.map_smul, LinearMap.map_smul]
      congr 1
      rw [affMap_single, affHomotopy_succ_single, affHomotopy_succ_single, affMap_cone,
        hg (k + 1) v]
      congr 1
      rw [map_sub, map_sub, affMap_single, affMap_affSd hg (k + 1), affMap_single,
        affMap_affHomotopy hg k, ← affMap_bdry, affMap_single]

lemma affBdry_affHomotopy (m : ℕ) : ∀ (k : ℕ) (c : AffChain m (k + 1)),
    affBdry m (k + 1) (affHomotopy m (k + 1) c) + affHomotopy m k (affBdry m k c) =
      c - affSd m (k + 1) c
  | 0, c => by
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy =>
      simp only [map_add] at hx hy ⊢
      rw [add_add_add_comm, hx, hy]; abel
    | single v a =>
      have h1 : Finsupp.single v a = a • Finsupp.single v 1 := by simp [Finsupp.smul_single]
      rw [h1, LinearMap.map_smul, LinearMap.map_smul, LinearMap.map_smul, LinearMap.map_smul, LinearMap.map_smul, ← smul_add, ← smul_sub]
      congr 1
      rw [affHomotopy_succ_single, affHomotopy_zero, sub_zero, add_zero, affBdry_affCone_succ,
        map_sub, affBdry_affSd m 0, affSd_zero, sub_self, map_zero, sub_zero]
  | k + 1, c => by
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy =>
      simp only [map_add] at hx hy ⊢
      rw [add_add_add_comm, hx, hy]; abel
    | single v a =>
      have h1 : Finsupp.single v a = a • Finsupp.single v 1 := by simp [Finsupp.smul_single]
      rw [h1, LinearMap.map_smul, LinearMap.map_smul, LinearMap.map_smul, LinearMap.map_smul, LinearMap.map_smul, ← smul_add, ← smul_sub]
      congr 1
      rw [affHomotopy_succ_single, affBdry_affCone_succ]
      have hinner : affBdry m (k + 1)
          (Finsupp.single v 1 - affSd m (k + 2) (Finsupp.single v 1) -
            affHomotopy m (k + 1) (affBdry m (k + 1) (Finsupp.single v 1))) = 0 := by
        rw [map_sub, map_sub, affBdry_affSd m (k + 1)]
        have hIH := affBdry_affHomotopy m k (affBdry m (k + 1) (Finsupp.single v 1))
        rw [affBdry_comp_bdry, map_zero, add_zero] at hIH
        rw [hIH, sub_self]
      rw [hinner, map_zero, sub_zero, sub_add_cancel]

/-! ### 3. Diameter shrinkage of iterated barycentric subdivision -/

lemma mem_support_linearMap {α β : Type*} (L : (α →₀ ℚ) →ₗ[ℚ] (β →₀ ℚ)) (c : α →₀ ℚ) {b : β}
    (hb : b ∈ (L c).support) :
    ∃ a ∈ c.support, b ∈ (L (Finsupp.single a 1)).support := by
  have hexp : c = ∑ a ∈ c.support, (c a) • Finsupp.single a (1 : ℚ) := by
    conv_lhs => rw [← Finsupp.sum_single c]
    rw [Finsupp.sum]
    refine Finset.sum_congr rfl fun a _ => by simp [Finsupp.smul_single]
  rw [hexp, map_sum] at hb
  rcases Finset.mem_biUnion.mp (Finsupp.support_finsetSum hb) with ⟨a, ha, hba⟩
  rw [LinearMap.map_smul] at hba
  exact ⟨a, ha, Finsupp.support_smul hba⟩

lemma dist_affBary_le {m k : ℕ} {D : ℝ} (v : AffVert m k)
    (hv : ∀ i j : Fin (k + 1), dist (v i) (v j) ≤ D) (i : Fin (k + 1)) :
    dist (v i) (affBary v) ≤ (k : ℝ) / (k + 1 : ℝ) * D := by
  have hkpos : (0 : ℝ) < (k + 1 : ℝ) := by positivity
  rw [Subtype.dist_eq, dist_eq_norm]
  have hdiff : (v i).1 - (affBary v).1 =
      ((k + 1 : ℝ)⁻¹) • ∑ j ∈ Finset.univ.erase i, ((v i).1 - (v j).1) := by
    have hsum : (v i).1 - (affBary v).1 = ((k + 1 : ℝ)⁻¹) • ∑ j : Fin (k + 1), ((v i).1 - (v j).1) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_sub, ← Nat.cast_smul_eq_nsmul ℝ (k + 1), smul_smul]
      have hcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; rfl
      rw [hcast, inv_mul_cancel₀ hkpos.ne', one_smul]
      rfl
    rw [hsum]
    congr 1
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), sub_self, zero_add]
  rw [hdiff, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hkpos]
  have hnorm_sum : ‖∑ j ∈ Finset.univ.erase i, ((v i).1 - (v j).1)‖ ≤ (k : ℝ) * D := by
    calc ‖∑ j ∈ Finset.univ.erase i, ((v i).1 - (v j).1)‖
        ≤ ∑ j ∈ Finset.univ.erase i, ‖(v i).1 - (v j).1‖ := norm_sum_le _ _
      _ ≤ ∑ _j ∈ Finset.univ.erase i, D :=
          Finset.sum_le_sum fun j _ => by
            simpa [Subtype.dist_eq, dist_eq_norm] using hv i j
      _ = (k : ℝ) * D := by
          rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
            Fintype.card_fin, Nat.add_sub_cancel, nsmul_eq_mul]
  calc (k + 1 : ℝ)⁻¹ * ‖∑ j ∈ Finset.univ.erase i, ((v i).1 - (v j).1)‖
      ≤ (k + 1 : ℝ)⁻¹ * ((k : ℝ) * D) := mul_le_mul_of_nonneg_left hnorm_sum (inv_nonneg.mpr hkpos.le)
    _ = (k : ℝ) / (k + 1 : ℝ) * D := by ring

lemma affSd_mem_convex {m : ℕ} (S : Set (Fin (m + 1) → ℝ)) (hS : Convex ℝ S) :
    ∀ (k : ℕ) (v : AffVert m k), (∀ i, (v i).1 ∈ S) →
      ∀ w ∈ (affSd m k (Finsupp.single v 1)).support, ∀ i, (w i).1 ∈ S
  | 0, v, hv, w, hw, i => by
    rw [affSd_zero] at hw
    have hweq : w = v := Finset.mem_singleton.mp (Finsupp.support_single_subset hw)
    subst hweq
    exact hv i
  | k + 1, v, hv, w, hw, i => by
    rw [affSd_succ_single, affCone, Finsupp.lmapDomain_apply] at hw
    have hmem : ∃ u ∈ (affSd m k (affBdry m k (Finsupp.single v 1))).support, Fin.cons (affBary v) u = w := by
      rcases Finset.mem_image.mp (Finsupp.mapDomain_support hw) with ⟨u, hu, rfl⟩
      exact ⟨u, hu, rfl⟩
    rcases hmem with ⟨u, hu, rfl⟩
    refine Fin.cases ?_ ?_ i
    · simp only [Fin.cons_zero]
      have hkpos : (0 : ℝ) < (k + 2 : ℝ) := by positivity
      have hbary : (affBary v).1 =
          ∑ r : Fin (k + 2), ((k + 2 : ℝ)⁻¹) • (v r).1 := by
        simp only [affBary]
        rw [Finset.smul_sum]
        have hcast : (((k + 1 : ℕ) : ℝ) + 1) = (k : ℝ) + 2 := by push_cast; ring
        rw [hcast]
      rw [hbary]
      refine hS.sum_mem (fun _ _ => inv_nonneg.mpr hkpos.le) ?_ (fun r _ => hv r)
      simp [hkpos.ne']
    · intro r
      simp only [Fin.cons_succ]
      rw [affBdry_single, map_sum] at hu
      rcases Finset.mem_biUnion.mp (Finsupp.support_finsetSum hu) with ⟨j, _, hj⟩
      rw [map_zsmul] at hj
      have hj' : u ∈ (affSd m k (Finsupp.single (v ∘ Fin.succAbove j) 1)).support :=
        Finsupp.support_smul hj
      exact affSd_mem_convex S hS k (v ∘ Fin.succAbove j) (fun s => hv (j.succAbove s)) u hj' r

lemma affSd_mesh (m : ℕ) : ∀ (k : ℕ) {D : ℝ}, 0 ≤ D → ∀ (v : AffVert m k),
    (∀ i j, dist (v i) (v j) ≤ D) →
      ∀ w ∈ (affSd m k (Finsupp.single v 1)).support,
        ∀ i j, dist (w i) (w j) ≤ (k : ℝ) / (k + 1 : ℝ) * D
  | 0, _, _, _, _, _, _, i, j => by
    rw [Fin.eq_zero i, Fin.eq_zero j]
    simp
  | k + 1, D, hD, v, hv, w, hw, i, j => by
    rw [affSd_succ_single, affCone, Finsupp.lmapDomain_apply] at hw
    have hmem : ∃ u ∈ (affSd m k (affBdry m k (Finsupp.single v 1))).support, Fin.cons (affBary v) u = w := by
      rcases Finset.mem_image.mp (Finsupp.mapDomain_support hw) with ⟨u, hu, rfl⟩
      exact ⟨u, hu, rfl⟩
    rcases hmem with ⟨u, hu, rfl⟩
    rw [affBdry_single, map_sum] at hu
    rcases Finset.mem_biUnion.mp (Finsupp.support_finsetSum hu) with ⟨p, _, hp⟩
    rw [map_zsmul] at hp
    have hu_face : u ∈ (affSd m k (Finsupp.single (v ∘ Fin.succAbove p) 1)).support :=
      Finsupp.support_smul hp
    set R : ℝ := ((k + 1 : ℕ) : ℝ) / ((k + 1 : ℕ) + 1 : ℝ) * D
    have hball : ∀ r : Fin (k + 1), dist (u r) (affBary v) ≤ R := by
      have hconv : Convex ℝ (Metric.closedBall (affBary v).1 R) := convex_closedBall _ _
      have hv_in : ∀ s : Fin (k + 1), ((v ∘ Fin.succAbove p) s).1 ∈ Metric.closedBall (affBary v).1 R := by
        intro s
        rw [Metric.mem_closedBall]
        exact dist_affBary_le v hv (p.succAbove s)
      intro r
      have hr := affSd_mem_convex (Metric.closedBall (affBary v).1 R) hconv k
        (v ∘ Fin.succAbove p) hv_in u hu_face r
      simpa [Metric.mem_closedBall, Subtype.dist_eq] using hr
    refine Fin.cases ?_ ?_ i
    · refine Fin.cases ?_ ?_ j
      · simp only [Fin.cons_zero, dist_self]
        positivity
      · intro s
        simp only [Fin.cons_zero, Fin.cons_succ]
        rw [dist_comm]
        exact hball s
    · intro r
      refine Fin.cases ?_ ?_ j
      · simp only [Fin.cons_zero, Fin.cons_succ]
        exact hball r
      · intro s
        simp only [Fin.cons_succ]
        have hIH := affSd_mesh m k hD (v ∘ Fin.succAbove p)
          (fun a b => hv (p.succAbove a) (p.succAbove b)) u hu_face r s
        have hfrac : (k : ℝ) / (k + 1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) / ((k + 1 : ℕ) + 1 : ℝ) := by
          push_cast
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
        exact hIH.trans (mul_le_mul_of_nonneg_right hfrac hD)

/-- Iterated affine barycentric subdivision `(affSd m k)^r`. -/
def affSdIter (m k : ℕ) : ℕ → AffChain m k →ₗ[ℚ] AffChain m k
  | 0 => LinearMap.id
  | r + 1 => (affSd m k).comp (affSdIter m k r)

lemma affSdIter_mesh (m k : ℕ) : ∀ (r : ℕ) {D : ℝ}, 0 ≤ D → ∀ (v : AffVert m k),
    (∀ i j, dist (v i) (v j) ≤ D) →
      ∀ w ∈ (affSdIter m k r (Finsupp.single v 1)).support,
        ∀ i j, dist (w i) (w j) ≤ ((k : ℝ) / (k + 1 : ℝ)) ^ r * D
  | 0, _, _, v, hv, w, hw, i, j => by
    have hweq : w = v := Finset.mem_singleton.mp (Finsupp.support_single_subset hw)
    subst hweq
    simpa using hv i j
  | r + 1, D, hD, v, hv, w, hw, i, j => by
    change w ∈ (affSd m k (affSdIter m k r (Finsupp.single v 1))).support at hw
    rcases mem_support_linearMap (affSd m k) _ hw with ⟨u, hu, hwu⟩
    have hD' : 0 ≤ ((k : ℝ) / (k + 1 : ℝ)) ^ r * D := by positivity
    have hu_mesh := affSdIter_mesh m k r hD v hv u hu
    have hstep := affSd_mesh m k hD' u hu_mesh w hwu i j
    rw [pow_succ']
    linarith [hstep, show ((k : ℝ) / (k + 1 : ℝ)) * (((k : ℝ) / (k + 1 : ℝ)) ^ r * D) =
      (((k : ℝ) / (k + 1 : ℝ)) * ((k : ℝ) / (k + 1 : ℝ)) ^ r) * D by ring]

lemma dist_affFun_le {m k : ℕ} {D : ℝ} (v : AffVert m k)
    (hv : ∀ i j, dist (v i) (v j) ≤ D) (t : stdSimplex ℝ (Fin (k + 1))) :
    dist (affFun v t) (v 0) ≤ D := by
  rw [Subtype.dist_eq, dist_eq_norm]
  have hdiff : (affFun v t).1 - (v 0).1 = ∑ r : Fin (k + 1), t.1 r • ((v r).1 - (v 0).1) := by
    rw [Finset.sum_congr rfl fun r _ => smul_sub (t.1 r) (v r).1 (v 0).1,
      Finset.sum_sub_distrib, ← Finset.sum_smul, t.2.2, one_smul]
    rfl
  rw [hdiff]
  calc ‖∑ r : Fin (k + 1), t.1 r • ((v r).1 - (v 0).1)‖
      ≤ ∑ r : Fin (k + 1), ‖t.1 r • ((v r).1 - (v 0).1)‖ := norm_sum_le _ _
    _ = ∑ r : Fin (k + 1), t.1 r * ‖(v r).1 - (v 0).1‖ := by
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (t.2.1 r)]
    _ ≤ ∑ r : Fin (k + 1), t.1 r * D :=
        Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left
          (by simpa [Subtype.dist_eq, dist_eq_norm] using hv r 0) (t.2.1 r)
    _ = D := by rw [← Finset.sum_mul, t.2.2, one_mul]

lemma stdVert_mesh (k : ℕ) (i j : Fin (k + 1)) :
    dist (stdVert k i) (stdVert k j) ≤ 1 := by
  rw [Subtype.dist_eq, dist_eq_norm, pi_norm_le_iff_of_nonneg (by norm_num)]
  intro r
  rw [Pi.sub_apply, Real.norm_eq_abs]
  dsimp only [stdVert]
  by_cases hi : r = i <;> by_cases hj : r = j
  · subst hi; subst hj; simp
  · subst hi; simp [Pi.single_eq_of_ne hj]
  · subst hj; simp [Pi.single_eq_of_ne hi]
  · simp [Pi.single_eq_of_ne hi, Pi.single_eq_of_ne hj]

/-! ### 4. Subdivision & small chains in any topological space `X` -/

/-- Singular barycentric subdivision `singSd X k : SChain X k →ₗ[ℚ] SChain X k`. -/
def singSd (X : TopCat.{0}) (k : ℕ) : SChain X k →ₗ[ℚ] SChain X k :=
  Finsupp.linearCombination ℚ fun σ : SingSimp X k =>
    sChainMap (singHom σ) k (affToSing k k (affSd k k (Finsupp.single (stdVert k) 1)))

/-- Singular chain homotopy `singHomotopy X k : SChain X k →ₗ[ℚ] SChain X (k + 1)`. -/
def singHomotopy (X : TopCat.{0}) (k : ℕ) : SChain X k →ₗ[ℚ] SChain X (k + 1) :=
  Finsupp.linearCombination ℚ fun σ : SingSimp X k =>
    sChainMap (singHom σ) (k + 1) (affToSing k (k + 1) (affHomotopy k k (Finsupp.single (stdVert k) 1)))

lemma singSd_single (X : TopCat.{0}) (k : ℕ) (σ : SingSimp X k) :
    singSd X k (Finsupp.single σ 1) =
      sChainMap (singHom σ) k (affToSing k k (affSd k k (Finsupp.single (stdVert k) 1))) := by
  simp [singSd]

lemma singHomotopy_single (X : TopCat.{0}) (k : ℕ) (σ : SingSimp X k) :
    singHomotopy X k (Finsupp.single σ 1) =
      sChainMap (singHom σ) (k + 1)
        (affToSing k (k + 1) (affHomotopy k k (Finsupp.single (stdVert k) 1))) := by
  simp [singHomotopy]

lemma sChainMap_affToSing_affFun {m p k : ℕ} (u : AffVert m p) (c : AffChain p k) :
    sChainMap (singHom (affSimp u)) k (affToSing p k c) = affToSing m k (affMap (affFun u) k c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single v a =>
    rw [affToSing_single, sChainMap_single, singSimpMap_affSimp, affMap_single, affToSing_single]
    rfl

lemma singSd_affSimp {m k : ℕ} (v : AffVert m k) :
    singSd (ΔTop m) k (Finsupp.single (affSimp v) 1) =
      affToSing m k (affSd m k (Finsupp.single v 1)) := by
  rw [singSd_single, sChainMap_affToSing_affFun, affMap_affSd (preservesBary_affFun v), affMap_single]
  have hv : affFun v ∘ stdVert k = v := by
    funext r; exact affFun_apply_stdVert v r
  rw [hv]

lemma singHomotopy_affSimp {m k : ℕ} (v : AffVert m k) :
    singHomotopy (ΔTop m) k (Finsupp.single (affSimp v) 1) =
      affToSing m (k + 1) (affHomotopy m k (Finsupp.single v 1)) := by
  rw [singHomotopy_single, sChainMap_affToSing_affFun, affMap_affHomotopy (preservesBary_affFun v),
    affMap_single]
  have hv : affFun v ∘ stdVert k = v := by
    funext r; exact affFun_apply_stdVert v r
  rw [hv]

lemma sChainMap_singSd {X Y : TopCat.{0}} (f : X ⟶ Y) (k : ℕ) (c : SChain X k) :
    sChainMap f k (singSd X k c) = singSd Y k (sChainMap f k c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single σ a =>
    have h1 : Finsupp.single σ a = a • Finsupp.single σ 1 := by simp [Finsupp.smul_single]
    rw [h1, LinearMap.map_smul, LinearMap.map_smul, LinearMap.map_smul, LinearMap.map_smul]
    congr 1
    rw [singSd_single, sChainMap_single, singSd_single, ← sChainMap_comp, singHom_singSimpMap]

lemma sChainMap_singHomotopy {X Y : TopCat.{0}} (f : X ⟶ Y) (k : ℕ) (c : SChain X k) :
    sChainMap f (k + 1) (singHomotopy X k c) = singHomotopy Y k (sChainMap f k c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single σ a =>
    have h1 : Finsupp.single σ a = a • Finsupp.single σ 1 := by simp [Finsupp.smul_single]
    rw [h1, LinearMap.map_smul, LinearMap.map_smul, LinearMap.map_smul, LinearMap.map_smul]
    congr 1
    rw [singHomotopy_single, sChainMap_single, singHomotopy_single, ← sChainMap_comp,
      singHom_singSimpMap]

lemma sChainBdry_singSd (X : TopCat.{0}) (k : ℕ) (c : SChain X (k + 1)) :
    sChainBdry X k (singSd X (k + 1) c) = singSd X k (sChainBdry X k c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single σ a =>
    have h1 : Finsupp.single σ a = a • Finsupp.single σ 1 := by simp [Finsupp.smul_single]
    rw [h1, LinearMap.map_smul, LinearMap.map_smul, LinearMap.map_smul, LinearMap.map_smul]
    congr 1
    rw [singSd_single, sChainMap_bdry, affToSing_bdry, affBdry_affSd]
    rw [affBdry_single, map_sum, map_sum, map_sum, sChainBdry_single, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_zsmul, map_zsmul, map_zsmul, map_zsmul]
    congr 1
    rw [← singSd_affSimp, sChainMap_singSd, sChainMap_single]
    have hface : singSimpMap (singHom σ) (affSimp (stdVert (k + 1) ∘ Fin.succAbove i)) = singFace i σ := by
      rw [← singFace_affSimp, ← singSimpMap_face, singSimpMap_affSimp_id]
    rw [hface]

lemma sChainBdry_singHomotopy (X : TopCat.{0}) (k : ℕ) (c : SChain X (k + 1)) :
    sChainBdry X (k + 1) (singHomotopy X (k + 1) c) + singHomotopy X k (sChainBdry X k c) =
      c - singSd X (k + 1) c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
    simp only [map_add] at hx hy ⊢
    rw [add_add_add_comm, hx, hy]; abel
  | single σ a =>
    have h1 : Finsupp.single σ a = a • Finsupp.single σ 1 := by simp [Finsupp.smul_single]
    rw [h1, LinearMap.map_smul, LinearMap.map_smul, LinearMap.map_smul, LinearMap.map_smul, LinearMap.map_smul, ← smul_add, ← smul_sub]
    congr 1
    have haff := affBdry_affHomotopy (k + 1) k (Finsupp.single (stdVert (k + 1)) 1)
    have hmap := congrArg (fun x => sChainMap (singHom σ) (k + 1) (affToSing (k + 1) (k + 1) x)) haff
    rw [map_add, map_add, map_sub, map_sub, ← affToSing_bdry, ← sChainMap_bdry,
      affToSing_single, sChainMap_single, singSimpMap_affSimp_id] at hmap
    rw [singHomotopy_single, singSd_single, ← hmap]
    congr 1
    rw [affBdry_single, map_sum, map_sum, map_sum, sChainBdry_single, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_zsmul, map_zsmul, map_zsmul, map_zsmul]
    congr 1
    rw [← singHomotopy_affSimp, sChainMap_singHomotopy, sChainMap_single]
    have hface : singSimpMap (singHom σ) (affSimp (stdVert (k + 1) ∘ Fin.succAbove i)) = singFace i σ := by
      rw [← singFace_affSimp, ← singSimpMap_face, singSimpMap_affSimp_id]
    rw [hface]

/-- Iterated singular barycentric subdivision `(singSd X k)^r`. -/
def singSdIter (X : TopCat.{0}) (k : ℕ) : ℕ → SChain X k →ₗ[ℚ] SChain X k
  | 0 => LinearMap.id
  | r + 1 => (singSd X k).comp (singSdIter X k r)

lemma singSdIter_affToSing (m k : ℕ) : ∀ (r : ℕ) (c : AffChain m k),
    singSdIter (ΔTop m) k r (affToSing m k c) = affToSing m k (affSdIter m k r c)
  | 0, _ => rfl
  | r + 1, c => by
    change singSd (ΔTop m) k (singSdIter (ΔTop m) k r (affToSing m k c)) =
      affToSing m k (affSd m k (affSdIter m k r c))
    rw [singSdIter_affToSing m k r c]
    set a := affSdIter m k r c
    induction a using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp [hx, hy]
    | single v n =>
      have h1 : Finsupp.single v n = n • Finsupp.single v 1 := by simp [Finsupp.smul_single]
      rw [h1, LinearMap.map_smul, LinearMap.map_smul, LinearMap.map_smul, LinearMap.map_smul, affToSing_single, singSd_affSimp]

lemma sChainMap_singSdIter {X Y : TopCat.{0}} (f : X ⟶ Y) (k : ℕ) :
    ∀ (r : ℕ) (c : SChain X k), sChainMap f k (singSdIter X k r c) = singSdIter Y k r (sChainMap f k c)
  | 0, _ => rfl
  | r + 1, c => by
    change sChainMap f k (singSd X k (singSdIter X k r c)) =
      singSd Y k (singSdIter Y k r (sChainMap f k c))
    rw [sChainMap_singSd, sChainMap_singSdIter f k r c]

lemma singSdIter_single (X : TopCat.{0}) (k r : ℕ) (σ : SingSimp X k) :
    singSdIter X k r (Finsupp.single σ 1) =
      sChainMap (singHom σ) k (affToSing k k (affSdIter k k r (Finsupp.single (stdVert k) 1))) := by
  rw [← singSdIter_affToSing, sChainMap_singSdIter, affToSing_single, sChainMap_single,
    singSimpMap_affSimp_id]

lemma sChainBdry_singSdIter (X : TopCat.{0}) (k : ℕ) :
    ∀ (r : ℕ) (c : SChain X (k + 1)),
      sChainBdry X k (singSdIter X (k + 1) r c) = singSdIter X k r (sChainBdry X k c)
  | 0, _ => rfl
  | r + 1, c => by
    change sChainBdry X k (singSd X (k + 1) (singSdIter X (k + 1) r c)) =
      singSd X k (singSdIter X k r (sChainBdry X k c))
    rw [sChainBdry_singSd, sChainBdry_singSdIter X k r c]

lemma exists_bdry_sub_singSdIter (X : TopCat.{0}) (k : ℕ) (z : SChain X (k + 1))
    (hz : sChainBdry X k z = 0) :
    ∀ r : ℕ, ∃ b : SChain X (k + 2), sChainBdry X (k + 1) b = z - singSdIter X (k + 1) r z
  | 0 => ⟨0, by simp [singSdIter]⟩
  | r + 1 => by
    rcases exists_bdry_sub_singSdIter X k z hz r with ⟨b, hb⟩
    set z' := singSdIter X (k + 1) r z
    have hz' : sChainBdry X k z' = 0 := by rw [sChainBdry_singSdIter, hz, map_zero]
    have hstep := sChainBdry_singHomotopy X k z'
    rw [hz', map_zero, add_zero] at hstep
    refine ⟨b + singHomotopy X (k + 1) z', ?_⟩
    rw [map_add, hb, hstep]
    change (z - z') + (z' - singSd X (k + 1) z') = z - singSd X (k + 1) z'
    abel

/-- Main Lebesgue-number subdivision theorem: every `(k + 1)`-cycle `z` in `X` is homologous
to a cycle `z'` all of whose simplices map entirely into some open set `U j` of a finite cover. -/
theorem exists_small_homologous_cycle {X : TopCat.{0}} {d : ℕ}
    (U : Fin d → Set X) (hUopen : ∀ j, IsOpen (U j)) (hUcov : (⋃ j, U j) = Set.univ)
    (k : ℕ) (z : SChain X (k + 1)) (hz : sChainBdry X k z = 0) :
    ∃ (z' : SChain X (k + 1)) (b : SChain X (k + 2)),
      sChainBdry X k z' = 0 ∧
      sChainBdry X (k + 1) b = z - z' ∧
      ∀ τ ∈ z'.support, ∃ j : Fin d, ∀ t : stdSimplex ℝ (Fin (k + 2)), singEval τ t ∈ U j := by
  have hsingle : ∀ σ : SingSimp X (k + 1), ∃ r : ℕ, ∀ r' ≥ r,
      ∀ τ ∈ (singSdIter X (k + 1) r' (Finsupp.single σ 1)).support,
        ∃ j : Fin d, ∀ t : stdSimplex ℝ (Fin (k + 2)), singEval τ t ∈ U j := by
    intro σ
    let c : Fin d → Set (stdSimplex ℝ (Fin (k + 2))) :=
      fun j => singEval σ ⁻¹' U j
    have hc_open : ∀ j, IsOpen (c j) := fun j =>
      (hUopen j).preimage (continuous_singEval σ)
    have hc_cov : (Set.univ : Set (stdSimplex ℝ (Fin (k + 2)))) ⊆ ⋃ j, c j := by
      intro t _
      have ht : singEval σ t ∈ ⋃ j, U j := by rw [hUcov]; trivial
      rcases Set.mem_iUnion.mp ht with ⟨j, hj⟩
      exact Set.mem_iUnion.mpr ⟨j, hj⟩
    have hcomp : IsCompact (Set.univ : Set (stdSimplex ℝ (Fin (k + 2)))) :=
      isCompact_iff_isCompact_univ.mp (isCompact_stdSimplex ℝ (Fin (k + 2)))
    rcases lebesgue_number_lemma_of_metric hcomp hc_open hc_cov with ⟨δ, hδ, hleb⟩
    have hratio_lt : ((k + 1 : ℕ) : ℝ) / ((k + 1 : ℕ) + 1 : ℝ) < 1 := by
      rw [div_lt_one (by positivity)]; push_cast; linarith
    have hratio_nn : 0 ≤ ((k + 1 : ℕ) : ℝ) / ((k + 1 : ℕ) + 1 : ℝ) := by positivity
    rcases exists_pow_lt_of_lt_one hδ hratio_lt with ⟨r, hr⟩
    refine ⟨r, fun r' hr' τ hτ => ?_⟩
    rw [singSdIter_single, sChainMap, affToSing, Finsupp.lmapDomain_apply, Finsupp.lmapDomain_apply] at hτ
    have hmem : ∃ w ∈ (affSdIter (k + 1) (k + 1) r' (Finsupp.single (stdVert (k + 1)) 1)).support,
        singSimpMap (singHom σ) (affSimp w) = τ := by
      rcases Finset.mem_image.mp (Finsupp.mapDomain_support hτ) with ⟨ρ, hρ, rfl⟩
      rcases Finset.mem_image.mp (Finsupp.mapDomain_support hρ) with ⟨w, hw, rfl⟩
      exact ⟨w, hw, rfl⟩
    rcases hmem with ⟨w, hw, rfl⟩
    have hw_mesh := affSdIter_mesh (k + 1) (k + 1) r' (by norm_num) (stdVert (k + 1))
      (stdVert_mesh (k + 1)) w hw
    rcases hleb (w 0) (Set.mem_univ _) with ⟨j, hj⟩
    refine ⟨j, fun t => ?_⟩
    have hdist : dist (affFun w t) (w 0) < δ := by
      have h1 := dist_affFun_le w hw_mesh t
      have hpow : (((k + 1 : ℕ) : ℝ) / ((k + 1 : ℕ) + 1 : ℝ)) ^ r' ≤
          (((k + 1 : ℕ) : ℝ) / ((k + 1 : ℕ) + 1 : ℝ)) ^ r :=
        pow_le_pow_of_le_one hratio_nn hratio_lt.le hr'
      have h2 : (((k + 1 : ℕ) : ℝ) / ((k + 1 : ℕ) + 1 : ℝ)) ^ r' * 1 < δ := by linarith
      exact lt_of_le_of_lt h1 h2
    exact hj (Metric.mem_ball.mpr hdist)
  choose rFun hrFun using hsingle
  let R : ℕ := z.support.sup rFun
  set z' := singSdIter X (k + 1) R z
  rcases exists_bdry_sub_singSdIter X k z hz R with ⟨b, hb⟩
  refine ⟨z', b, ?_, hb, ?_⟩
  · rw [sChainBdry_singSdIter, hz, map_zero]
  · intro τ hτ
    rcases mem_support_linearMap (singSdIter X (k + 1) R) z hτ with ⟨σ, hσ, hτσ⟩
    exact hrFun σ R (Finset.le_sup hσ) τ hτσ


/-! ### 4. Iterated subdivision homotopy and small bounding chains for Mayer–Vietoris -/

lemma affSd_zero_eq (m : ℕ) (c : AffChain m 0) : affSd m 0 c = c := rfl

lemma singSd_zero_eq (X : TopCat.{0}) (c : SChain X 0) : singSd X 0 c = c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single σ a =>
    have h1 : Finsupp.single σ a = a • Finsupp.single σ 1 := by simp [Finsupp.smul_single]
    rw [h1, LinearMap.map_smul]
    congr 1
    rw [singSd_single, affSd_zero_eq, affToSing_single, sChainMap_single, singSimpMap_affSimp_id]

lemma singSdIter_zero_eq (X : TopCat.{0}) : ∀ (r : ℕ) (c : SChain X 0), singSdIter X 0 r c = c
  | 0, _ => rfl
  | r + 1, c => by
    change singSd X 0 (singSdIter X 0 r c) = c
    rw [singSd_zero_eq, singSdIter_zero_eq X r c]

lemma singHomotopy_zero_eq (X : TopCat.{0}) (c : SChain X 0) : singHomotopy X 0 c = 0 := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single σ a =>
    have h1 : Finsupp.single σ a = a • Finsupp.single σ 1 := by simp [Finsupp.smul_single]
    rw [h1, LinearMap.map_smul]
    rw [singHomotopy_single, affHomotopy_zero, map_zero, map_zero, smul_zero]

/-- Iterated chain homotopy `H_r = ∑_{j < r} T ∘ Sd^j : SChain X k →ₗ[ℚ] SChain X (k + 1)`. -/
def singHomotopyIter (X : TopCat.{0}) (k : ℕ) : ℕ → SChain X k →ₗ[ℚ] SChain X (k + 1)
  | 0 => 0
  | r + 1 => singHomotopyIter X k r + (singHomotopy X k).comp (singSdIter X k r)

lemma singHomotopyIter_zero_deg (X : TopCat.{0}) :
    ∀ (r : ℕ) (c : SChain X 0), singHomotopyIter X 0 r c = 0
  | 0, _ => rfl
  | r + 1, c => by
    change singHomotopyIter X 0 r c + singHomotopy X 0 (singSdIter X 0 r c) = 0
    rw [singHomotopyIter_zero_deg X r c, singHomotopy_zero_eq, add_zero]

lemma sChainBdry_singHomotopyIter (X : TopCat.{0}) (k : ℕ) :
    ∀ (r : ℕ) (c : SChain X (k + 1)),
      sChainBdry X (k + 1) (singHomotopyIter X (k + 1) r c) +
        singHomotopyIter X k r (sChainBdry X k c) =
      c - singSdIter X (k + 1) r c
  | 0, c => by simp [singHomotopyIter, singSdIter]
  | r + 1, c => by
    have ih := sChainBdry_singHomotopyIter X k r c
    have hstep := sChainBdry_singHomotopy X k (singSdIter X (k + 1) r c)
    rw [sChainBdry_singSdIter] at hstep
    change sChainBdry X (k + 1) (singHomotopyIter X (k + 1) r c +
        singHomotopy X (k + 1) (singSdIter X (k + 1) r c)) +
      (singHomotopyIter X k r (sChainBdry X k c) +
        singHomotopy X k (singSdIter X k r (sChainBdry X k c))) =
      c - singSd X (k + 1) (singSdIter X (k + 1) r c)
    rw [map_add]
    have h1 :
        (sChainBdry X (k + 1) (singHomotopyIter X (k + 1) r c) +
          singHomotopyIter X k r (sChainBdry X k c)) +
        (sChainBdry X (k + 1) (singHomotopy X (k + 1) (singSdIter X (k + 1) r c)) +
          singHomotopy X k (singSdIter X k r (sChainBdry X k c))) =
        (c - singSdIter X (k + 1) r c) +
        (singSdIter X (k + 1) r c - singSd X (k + 1) (singSdIter X (k + 1) r c)) := by
      rw [ih, hstep]
    have h2 :
        sChainBdry X (k + 1) (singHomotopyIter X (k + 1) r c) +
          sChainBdry X (k + 1) (singHomotopy X (k + 1) (singSdIter X (k + 1) r c)) +
          (singHomotopyIter X k r (sChainBdry X k c) +
            singHomotopy X k (singSdIter X k r (sChainBdry X k c))) =
        (sChainBdry X (k + 1) (singHomotopyIter X (k + 1) r c) +
          singHomotopyIter X k r (sChainBdry X k c)) +
        (sChainBdry X (k + 1) (singHomotopy X (k + 1) (singSdIter X (k + 1) r c)) +
          singHomotopy X k (singSdIter X k r (sChainBdry X k c))) := by
      abel
    rw [h2, h1]
    abel

lemma singSd_preserves_set {X : TopCat.{0}} {S : Set X} {k : ℕ} {c : SChain X k}
    (hc : ∀ σ ∈ c.support, ∀ t : stdSimplex ℝ (Fin (k + 1)), singEval σ t ∈ S) :
    ∀ τ ∈ (singSd X k c).support, ∀ t : stdSimplex ℝ (Fin (k + 1)), singEval τ t ∈ S := by
  intro τ hτ t
  rcases mem_support_linearMap (singSd X k) c hτ with ⟨σ, hσ, hτσ⟩
  rw [singSd_single, sChainMap, Finsupp.lmapDomain_apply] at hτσ
  rcases Finset.mem_image.mp (Finsupp.mapDomain_support hτσ) with ⟨ρ, _, rfl⟩
  exact hc σ hσ (singEval ρ t).down

lemma singSdIter_preserves_set {X : TopCat.{0}} {S : Set X} {k : ℕ} :
    ∀ (r : ℕ) {c : SChain X k},
      (∀ σ ∈ c.support, ∀ t : stdSimplex ℝ (Fin (k + 1)), singEval σ t ∈ S) →
      ∀ τ ∈ (singSdIter X k r c).support, ∀ t : stdSimplex ℝ (Fin (k + 1)), singEval τ t ∈ S
  | 0, _, hc => hc
  | r + 1, _, hc => singSd_preserves_set (singSdIter_preserves_set r hc)

lemma singHomotopy_preserves_set {X : TopCat.{0}} {S : Set X} {k : ℕ} {c : SChain X k}
    (hc : ∀ σ ∈ c.support, ∀ t : stdSimplex ℝ (Fin (k + 1)), singEval σ t ∈ S) :
    ∀ τ ∈ (singHomotopy X k c).support, ∀ t : stdSimplex ℝ (Fin (k + 2)), singEval τ t ∈ S := by
  intro τ hτ t
  rcases mem_support_linearMap (singHomotopy X k) c hτ with ⟨σ, hσ, hτσ⟩
  rw [singHomotopy_single, sChainMap, Finsupp.lmapDomain_apply] at hτσ
  rcases Finset.mem_image.mp (Finsupp.mapDomain_support hτσ) with ⟨ρ, _, rfl⟩
  exact hc σ hσ (singEval ρ t).down

lemma singHomotopyIter_preserves_set {X : TopCat.{0}} {S : Set X} {k : ℕ} :
    ∀ (r : ℕ) {c : SChain X k},
      (∀ σ ∈ c.support, ∀ t : stdSimplex ℝ (Fin (k + 1)), singEval σ t ∈ S) →
      ∀ τ ∈ (singHomotopyIter X k r c).support, ∀ t : stdSimplex ℝ (Fin (k + 2)), singEval τ t ∈ S
  | 0, _, _ => by
    intro τ hτ
    simp [singHomotopyIter] at hτ
  | r + 1, c, hc => by
    intro τ hτ t
    change τ ∈ (singHomotopyIter X k r c + singHomotopy X k (singSdIter X k r c)).support at hτ
    rcases Finset.mem_union.mp (Finsupp.support_add hτ) with h1 | h2
    · exact singHomotopyIter_preserves_set r hc τ h1 t
    · exact singHomotopy_preserves_set (singSdIter_preserves_set r hc) τ h2 t

lemma singHomotopyIter_preserves_cover {X : TopCat.{0}} {d : ℕ} {U : Fin d → Set X} {k : ℕ}
    (r : ℕ) {c : SChain X k}
    (hc : ∀ σ ∈ c.support, ∃ j : Fin d, ∀ t : stdSimplex ℝ (Fin (k + 1)), singEval σ t ∈ U j) :
    ∀ τ ∈ (singHomotopyIter X k r c).support,
      ∃ j : Fin d, ∀ t : stdSimplex ℝ (Fin (k + 2)), singEval τ t ∈ U j := by
  intro τ hτ
  rcases mem_support_linearMap (singHomotopyIter X k r) c hτ with ⟨σ, hσ, hτσ⟩
  rcases hc σ hσ with ⟨j, hj⟩
  refine ⟨j, fun t => ?_⟩
  exact singHomotopyIter_preserves_set (S := U j) r
    (fun ρ hρ => by
      have heq : ρ = σ := Finset.mem_singleton.mp (Finsupp.support_single_subset hρ)
      rw [heq]; exact hj) τ hτσ t

/-- Lebesgue-number subdivision for any `(k + 1)`-chain (not necessarily a cycle). -/
lemma exists_iter_small_chain {X : TopCat.{0}} {d : ℕ}
    (U : Fin d → Set X) (hUopen : ∀ j, IsOpen (U j)) (hUcov : (⋃ j, U j) = Set.univ)
    (k : ℕ) (c : SChain X (k + 1)) :
    ∃ R : ℕ, ∀ τ ∈ (singSdIter X (k + 1) R c).support,
      ∃ j : Fin d, ∀ t : stdSimplex ℝ (Fin (k + 2)), singEval τ t ∈ U j := by
  have hsingle : ∀ σ : SingSimp X (k + 1), ∃ r : ℕ, ∀ r' ≥ r,
      ∀ τ ∈ (singSdIter X (k + 1) r' (Finsupp.single σ 1)).support,
        ∃ j : Fin d, ∀ t : stdSimplex ℝ (Fin (k + 2)), singEval τ t ∈ U j := by
    intro σ
    let cov : Fin d → Set (stdSimplex ℝ (Fin (k + 2))) := fun j => singEval σ ⁻¹' U j
    have hc_open : ∀ j, IsOpen (cov j) := fun j => (hUopen j).preimage (continuous_singEval σ)
    have hc_cov : (Set.univ : Set (stdSimplex ℝ (Fin (k + 2)))) ⊆ ⋃ j, cov j := by
      intro t _
      have ht : singEval σ t ∈ ⋃ j, U j := by rw [hUcov]; trivial
      rcases Set.mem_iUnion.mp ht with ⟨j, hj⟩
      exact Set.mem_iUnion.mpr ⟨j, hj⟩
    have hcomp : IsCompact (Set.univ : Set (stdSimplex ℝ (Fin (k + 2)))) :=
      isCompact_iff_isCompact_univ.mp (isCompact_stdSimplex ℝ (Fin (k + 2)))
    rcases lebesgue_number_lemma_of_metric hcomp hc_open hc_cov with ⟨δ, hδ, hleb⟩
    have hratio_lt : ((k + 1 : ℕ) : ℝ) / ((k + 1 : ℕ) + 1 : ℝ) < 1 := by
      rw [div_lt_one (by positivity)]; push_cast; linarith
    have hratio_nn : 0 ≤ ((k + 1 : ℕ) : ℝ) / ((k + 1 : ℕ) + 1 : ℝ) := by positivity
    rcases exists_pow_lt_of_lt_one hδ hratio_lt with ⟨r, hr⟩
    refine ⟨r, fun r' hr' τ hτ => ?_⟩
    rw [singSdIter_single, sChainMap, affToSing, Finsupp.lmapDomain_apply, Finsupp.lmapDomain_apply] at hτ
    have hmem : ∃ w ∈ (affSdIter (k + 1) (k + 1) r' (Finsupp.single (stdVert (k + 1)) 1)).support,
        singSimpMap (singHom σ) (affSimp w) = τ := by
      rcases Finset.mem_image.mp (Finsupp.mapDomain_support hτ) with ⟨ρ, hρ, rfl⟩
      rcases Finset.mem_image.mp (Finsupp.mapDomain_support hρ) with ⟨w, hw, rfl⟩
      exact ⟨w, hw, rfl⟩
    rcases hmem with ⟨w, hw, rfl⟩
    have hw_mesh := affSdIter_mesh (k + 1) (k + 1) r' (by norm_num) (stdVert (k + 1))
      (stdVert_mesh (k + 1)) w hw
    rcases hleb (w 0) (Set.mem_univ _) with ⟨j, hj⟩
    refine ⟨j, fun t => ?_⟩
    have hdist : dist (affFun w t) (w 0) < δ := by
      have h1 := dist_affFun_le w hw_mesh t
      have hpow : (((k + 1 : ℕ) : ℝ) / ((k + 1 : ℕ) + 1 : ℝ)) ^ r' ≤
          (((k + 1 : ℕ) : ℝ) / ((k + 1 : ℕ) + 1 : ℝ)) ^ r :=
        pow_le_pow_of_le_one hratio_nn hratio_lt.le hr'
      have h2 : (((k + 1 : ℕ) : ℝ) / ((k + 1 : ℕ) + 1 : ℝ)) ^ r' * 1 < δ := by linarith
      exact lt_of_le_of_lt h1 h2
    exact hj (Metric.mem_ball.mpr hdist)
  choose rFun hrFun using hsingle
  refine ⟨c.support.sup rFun, fun τ hτ => ?_⟩
  rcases mem_support_linearMap (singSdIter X (k + 1) (c.support.sup rFun)) c hτ with ⟨σ, hσ, hτσ⟩
  exact hrFun σ (c.support.sup rFun) (Finset.le_sup hσ) τ hτσ

/-- Small bounding chain theorem: if a small `k`-chain `z` is a boundary `z = ∂b` in `X`,
then `z = ∂b'` for a small `(k + 1)`-chain `b'`. -/
theorem exists_small_bounding_chain {X : TopCat.{0}} {d : ℕ}
    (U : Fin d → Set X) (hUopen : ∀ j, IsOpen (U j)) (hUcov : (⋃ j, U j) = Set.univ)
    (k : ℕ) (z : SChain X k)
    (hz_small : ∀ σ ∈ z.support, ∃ j : Fin d, ∀ t : stdSimplex ℝ (Fin (k + 1)), singEval σ t ∈ U j)
    (b : SChain X (k + 1)) (hb : sChainBdry X k b = z) :
    ∃ b' : SChain X (k + 1),
      sChainBdry X k b' = z ∧
      ∀ τ ∈ b'.support, ∃ j : Fin d, ∀ t : stdSimplex ℝ (Fin (k + 2)), singEval τ t ∈ U j := by
  rcases exists_iter_small_chain U hUopen hUcov k b with ⟨R, hR⟩
  cases k with
  | zero =>
    refine ⟨singSdIter X 1 R b, ?_, hR⟩
    rw [sChainBdry_singSdIter, hb, singSdIter_zero_eq]
  | succ m =>
    refine ⟨singSdIter X (m + 2) R b + singHomotopyIter X (m + 1) R z, ?_, ?_⟩
    · have hz_cyc : sChainBdry X m z = 0 := by rw [← hb, sChainBdry_comp_bdry]
      have hhom := sChainBdry_singHomotopyIter X m R z
      rw [hz_cyc, map_zero, add_zero] at hhom
      rw [map_add, sChainBdry_singSdIter, hb, hhom]
      abel
    · intro τ hτ
      rcases Finset.mem_union.mp (Finsupp.support_add hτ) with h1 | h2
      · exact hR τ h1
      · exact singHomotopyIter_preserves_cover R hz_small τ h2

/-!
# Singular Homology Bridge, Point Homology, and Mayer–Vietoris Exact Sequence over `ℚ`

Provides:
1. Uniform bridge `toHomology` for all degrees `k : ℕ` (including `k = 0`) between concrete cycles
   in `SChain X k` and `((singularHomologyFunctor (ModuleCat ℚ) k).obj (ModuleCat.of ℚ ℚ)).obj X`.
2. Homology of a point `PUnit.{1}`: `H 0 ≃ₗ[ℚ] ℚ` and `Subsingleton (H (k + 1))`.
3. Full concrete Mayer–Vietoris long exact sequence `(mvAlpha, mvBeta, mvDelta)` over `ℚ` for any
   open cover `X = U ∪ V` of `X : TopCat.{0}`.
-/




/-! ### 1. Singular homology bridge (all degrees `k : ℕ`) -/

abbrev H (k : ℕ) (X : TopCat.{0}) : ModuleCat.{0} ℚ :=
  ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℚ) k).obj (ModuleCat.of ℚ ℚ)).obj X

abbrev Hmap (k : ℕ) {X Y : TopCat.{0}} (f : X ⟶ Y) : H k X ⟶ H k Y :=
  ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℚ) k).obj (ModuleCat.of ℚ ℚ)).map f

lemma Hmap_id (k : ℕ) (X : TopCat.{0}) : Hmap k (𝟙 X) = 𝟙 (H k X) :=
  ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℚ) k).obj (ModuleCat.of ℚ ℚ)).map_id X

lemma Hmap_comp (k : ℕ) {X Y Z : TopCat.{0}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    Hmap k (f ≫ g) = Hmap k f ≫ Hmap k g :=
  ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℚ) k).obj (ModuleCat.of ℚ ℚ)).map_comp f g

lemma Hmap_congr_homotopy (k : ℕ) {X Y : TopCat.{0}} {f g : X ⟶ Y} (h : TopCat.Homotopy f g) :
    Hmap k f = Hmap k g :=
  h.congr_homologyMap_singularChainComplexFunctor (ModuleCat.of ℚ ℚ) k

/-- Linear equivalence on `H k` induced by a homotopy equivalence in `TopCat.{0}`. -/
def HEquiv_of_homotopyEquiv (k : ℕ) {X Y : TopCat.{0}} (f : X ⟶ Y) (g : Y ⟶ X)
    (hfg : TopCat.Homotopy (f ≫ g) (𝟙 X)) (hgf : TopCat.Homotopy (g ≫ f) (𝟙 Y)) :
    ↥(H k X) ≃ₗ[ℚ] ↥(H k Y) :=
  LinearEquiv.ofLinearMap (Hmap k f).hom (Hmap k g).hom
    (by
      ext y
      have h1 : Hmap k (g ≫ f) = 𝟙 (H k Y) := (Hmap_congr_homotopy k hgf).trans (Hmap_id k Y)
      rw [Hmap_comp] at h1
      have h2 := congrArg (fun φ : H k Y ⟶ H k Y => φ.hom y) h1
      simpa using h2)
    (by
      ext x
      have h1 : Hmap k (f ≫ g) = 𝟙 (H k X) := (Hmap_congr_homotopy k hfg).trans (Hmap_id k X)
      rw [Hmap_comp] at h1
      have h2 := congrArg (fun φ : H k X ⟶ H k X => φ.hom x) h1
      simpa using h2)

/-- Linear equivalence on `H k` induced by a homeomorphism. -/
def HEquiv_of_homeomorph (k : ℕ) {X Y : Type 0} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) :
    ↥(H k (TopCat.of X)) ≃ₗ[ℚ] ↥(H k (TopCat.of Y)) :=
  HEquiv_of_homotopyEquiv k
    (TopCat.ofHom ⟨e, e.continuous⟩)
    (TopCat.ofHom ⟨e.symm, e.symm.continuous⟩)
    ((TopCat.Homotopy.refl (𝟙 (TopCat.of X))).cast (by ext x; simp) rfl)
    ((TopCat.Homotopy.refl (𝟙 (TopCat.of Y))).cast (by ext y; simp) rfl)

lemma prev_down_nat (n : ℕ) : (ComplexShape.down ℕ).prev n = n + 1 :=
  (ComplexShape.down ℕ).prev_eq' (show (ComplexShape.down ℕ).Rel (n + 1) n by rfl)

lemma next_down_nat (k : ℕ) : (ComplexShape.down ℕ).next (k + 1) = k :=
  (ComplexShape.down ℕ).next_eq' (show (ComplexShape.down ℕ).Rel (k + 1) k by rfl)

lemma singChain_d_zero_next (X : TopCat.{0}) :
    (singChain X).d 0 ((ComplexShape.down ℕ).next 0) = 0 :=
  (singChain X).shape 0 _ (by simp [ComplexShape.down])

/-- Uniform cycle predicate for singular `k`-chains in all degrees `k : ℕ`. -/
abbrev IsCycle (X : TopCat.{0}) : (k : ℕ) → SChain X k → Prop
  | 0, _ => True
  | k + 1, z => sChainBdry X k z = 0

lemma isCycle_zero (X : TopCat.{0}) (k : ℕ) : IsCycle X k 0 := by
  cases k with
  | zero => trivial
  | succ m => exact map_zero _

lemma isCycle_add {X : TopCat.{0}} {k : ℕ} {z₁ z₂ : SChain X k}
    (h₁ : IsCycle X k z₁) (h₂ : IsCycle X k z₂) : IsCycle X k (z₁ + z₂) := by
  cases k with
  | zero => trivial
  | succ m => exact by change sChainBdry X m (z₁ + z₂) = 0; rw [map_add, h₁, h₂, add_zero]

lemma isCycle_sub {X : TopCat.{0}} {k : ℕ} {z₁ z₂ : SChain X k}
    (h₁ : IsCycle X k z₁) (h₂ : IsCycle X k z₂) : IsCycle X k (z₁ - z₂) := by
  cases k with
  | zero => trivial
  | succ m => exact by change sChainBdry X m (z₁ - z₂) = 0; rw [map_sub, h₁, h₂, sub_self]

lemma isCycle_neg {X : TopCat.{0}} {k : ℕ} {z : SChain X k}
    (hz : IsCycle X k z) : IsCycle X k (-z) := by
  cases k with
  | zero => trivial
  | succ m => exact by change sChainBdry X m (-z) = 0; rw [map_neg, hz, neg_zero]

lemma isCycle_smul {X : TopCat.{0}} {k : ℕ} (q : ℚ) {z : SChain X k}
    (hz : IsCycle X k z) : IsCycle X k (q • z) := by
  cases k with
  | zero => trivial
  | succ m => exact by change sChainBdry X m (q • z) = 0; rw [LinearMap.map_smul, hz, smul_zero]

lemma isCycle_bdry (X : TopCat.{0}) (k : ℕ) (b : SChain X (k + 1)) :
    IsCycle X k (sChainBdry X k b) := by
  cases k with
  | zero => trivial
  | succ m => exact sChainBdry_comp_bdry X m b

lemma isCycle_map {X Y : TopCat.{0}} (f : X ⟶ Y) {k : ℕ} {z : SChain X k}
    (hz : IsCycle X k z) : IsCycle Y k (sChainMap f k z) := by
  cases k with
  | zero => trivial
  | succ m => exact by change sChainBdry Y m (sChainMap f (m + 1) z) = 0; rw [sChainMap_bdry, hz, map_zero]

lemma chainIso_d_eq_zero_of_isCycle (X : TopCat.{0}) (k : ℕ) (z : SChain X k)
    (hz : IsCycle X k z) :
    (((singChain X).d k ((ComplexShape.down ℕ).next k)).hom) (chainIso X k z) = 0 := by
  cases k with
  | zero =>
    rw [singChain_d_zero_next X]
    rfl
  | succ m =>
    rw [next_down_nat m]
    change ((singChain X).d (m + 1) m) (chainIso X (m + 1) z) = 0
    rw [chainIso_bdry, hz, map_zero]

lemma isCycle_of_chainIso_d_eq_zero (X : TopCat.{0}) (k : ℕ) (z : SChain X k)
    (h : (((singChain X).d k ((ComplexShape.down ℕ).next k)).hom) (chainIso X k z) = 0) :
    IsCycle X k z := by
  cases k with
  | zero => trivial
  | succ m =>
    rw [next_down_nat m] at h
    apply (chainIso X m).injective
    rw [map_zero, ← chainIso_bdry]
    exact h

def toCycle (X : TopCat.{0}) (k : ℕ) (z : SChain X k) (hz : IsCycle X k z) :
    ↥((singChain X).cycles k) :=
  (((singChain X).sc k).moduleCatCyclesIso.inv)
    ⟨chainIso X k z, chainIso_d_eq_zero_of_isCycle X k z hz⟩

def toHomology (X : TopCat.{0}) (k : ℕ) (z : SChain X k) (hz : IsCycle X k z) :
    ↥(H k X) :=
  ((singChain X).homologyπ k) (toCycle X k z hz)

lemma iCycles_toCycle (X : TopCat.{0}) (k : ℕ) (z : SChain X k) (hz : IsCycle X k z) :
    ((singChain X).iCycles k) (toCycle X k z hz) = chainIso X k z := by
  let S := (singChain X).sc k
  have hcomp := S.moduleCatLeftHomologyData.cyclesIso_hom_comp_i
  have hinv : S.moduleCatCyclesIso.inv ≫ S.iCycles = S.moduleCatLeftHomologyData.i := by
    rw [← hcomp]
    exact Iso.inv_hom_id_assoc S.moduleCatLeftHomologyData.cyclesIso S.moduleCatLeftHomologyData.i
  let elem : ↥S.moduleCatLeftHomologyData.K :=
    ⟨chainIso X k z, chainIso_d_eq_zero_of_isCycle X k z hz⟩
  have h3 := congrArg (fun g : S.moduleCatLeftHomologyData.K ⟶ S.X₂ => g.hom elem) hinv
  rw [ModuleCat.hom_comp, LinearMap.comp_apply] at h3
  exact h3

lemma toHomology_surjective (X : TopCat.{0}) (k : ℕ) (h : ↥(H k X)) :
    ∃ (z : SChain X k) (hz : IsCycle X k z), toHomology X k z hz = h := by
  let S := (singChain X).sc k
  have hsurj : Function.Surjective (S.homologyπ : ↥S.cycles → ↥S.homology) := by
    have hepi : Epi S.homologyπ := inferInstance
    exact (ModuleCat.epi_iff_surjective S.homologyπ).mp hepi
  rcases hsurj h with ⟨c, rfl⟩
  let u := S.moduleCatCyclesIso.hom c
  let z : SChain X k := (chainIso X k).symm u.1
  have hz_iso : chainIso X k z = u.1 := LinearEquiv.apply_symm_apply (chainIso X k) u.1
  have hz : IsCycle X k z := isCycle_of_chainIso_d_eq_zero X k z (hz_iso.symm ▸ u.2)
  refine ⟨z, hz, ?_⟩
  unfold toHomology toCycle
  congr 1
  have heq : (⟨chainIso X k z, chainIso_d_eq_zero_of_isCycle X k z hz⟩ :
      ↥S.moduleCatLeftHomologyData.K) = u := Subtype.ext hz_iso
  change S.moduleCatCyclesIso.inv _ = c
  rw [heq]
  have hinv := congrArg (fun f : S.cycles ⟶ S.cycles => f.hom c) S.moduleCatCyclesIso.hom_inv_id
  rw [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_id, LinearMap.id_apply] at hinv
  exact hinv

lemma toCycle_eq_of_iCycles (X : TopCat.{0}) (k : ℕ) {c₁ c₂ : ↥((singChain X).cycles k)}
    (h : ((singChain X).iCycles k) c₁ = ((singChain X).iCycles k) c₂) :
    c₁ = c₂ := by
  have hmono : Mono ((singChain X).iCycles k) := inferInstance
  exact (ModuleCat.mono_iff_injective ((singChain X).iCycles k)).mp hmono h

lemma toHomology_zero (X : TopCat.{0}) (k : ℕ) :
    toHomology X k 0 (isCycle_zero X k) = 0 := by
  have hc : toCycle X k 0 (isCycle_zero X k) = 0 := by
    apply toCycle_eq_of_iCycles
    rw [iCycles_toCycle, map_zero, map_zero]
  unfold toHomology
  rw [hc, map_zero]
  rfl

lemma toHomology_add (X : TopCat.{0}) (k : ℕ) {z₁ z₂ : SChain X k}
    (h₁ : IsCycle X k z₁) (h₂ : IsCycle X k z₂) :
    toHomology X k (z₁ + z₂) (isCycle_add h₁ h₂) =
      toHomology X k z₁ h₁ + toHomology X k z₂ h₂ := by
  have hc : toCycle X k (z₁ + z₂) (isCycle_add h₁ h₂) =
      toCycle X k z₁ h₁ + toCycle X k z₂ h₂ := by
    apply toCycle_eq_of_iCycles
    rw [iCycles_toCycle, map_add, map_add, iCycles_toCycle, iCycles_toCycle]
  unfold toHomology
  rw [hc, map_add]
  rfl

lemma toHomology_sub (X : TopCat.{0}) (k : ℕ) {z₁ z₂ : SChain X k}
    (h₁ : IsCycle X k z₁) (h₂ : IsCycle X k z₂) :
    toHomology X k (z₁ - z₂) (isCycle_sub h₁ h₂) =
      toHomology X k z₁ h₁ - toHomology X k z₂ h₂ := by
  have hc : toCycle X k (z₁ - z₂) (isCycle_sub h₁ h₂) =
      toCycle X k z₁ h₁ - toCycle X k z₂ h₂ := by
    apply toCycle_eq_of_iCycles
    rw [iCycles_toCycle, map_sub, map_sub, iCycles_toCycle, iCycles_toCycle]
  unfold toHomology
  rw [hc, map_sub]
  rfl

lemma toHomology_neg (X : TopCat.{0}) (k : ℕ) {z : SChain X k}
    (hz : IsCycle X k z) :
    toHomology X k (-z) (isCycle_neg hz) = -toHomology X k z hz := by
  have hc : toCycle X k (-z) (isCycle_neg hz) = -toCycle X k z hz := by
    apply toCycle_eq_of_iCycles
    rw [iCycles_toCycle, map_neg, map_neg, iCycles_toCycle]
  unfold toHomology
  rw [hc, map_neg]
  rfl

lemma toHomology_smul (X : TopCat.{0}) (k : ℕ) (q : ℚ) {z : SChain X k}
    (hz : IsCycle X k z) :
    toHomology X k (q • z) (isCycle_smul q hz) = q • toHomology X k z hz := by
  have hc : toCycle X k (q • z) (isCycle_smul q hz) = q • toCycle X k z hz := by
    apply toCycle_eq_of_iCycles
    rw [iCycles_toCycle, map_smul, map_smul, iCycles_toCycle]
  unfold toHomology
  rw [hc]
  exact ((singChain X).homologyπ k).hom.map_smul q _

lemma toHomology_natural {X Y : TopCat.{0}} (f : X ⟶ Y) (k : ℕ)
    (z : SChain X k) (hz : IsCycle X k z) :
    (Hmap k f) (toHomology X k z hz) =
      toHomology Y k (sChainMap f k z) (isCycle_map f hz) := by
  unfold toHomology
  have hnat := HomologicalComplex.homologyπ_naturality (singChainMap f) k
  have hev := congrArg (fun g : (singChain X).cycles k ⟶ (singChain Y).homology k =>
    g.hom (toCycle X k z hz)) hnat
  rw [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_comp, LinearMap.comp_apply] at hev
  change (HomologicalComplex.homologyMap (singChainMap f) k).hom
    (((singChain X).homologyπ k).hom (toCycle X k z hz)) = _
  rw [hev]
  congr 1
  have hmono : Mono ((singChain Y).iCycles k) := inferInstance
  apply (ModuleCat.mono_iff_injective ((singChain Y).iCycles k)).mp hmono
  have hi := HomologicalComplex.cyclesMap_i (singChainMap f) k
  have hev2 := congrArg (fun g : (singChain X).cycles k ⟶ (singChain Y).X k =>
    g.hom (toCycle X k z hz)) hi
  rw [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_comp, LinearMap.comp_apply] at hev2
  change ((singChain Y).iCycles k).hom
    ((HomologicalComplex.cyclesMap (singChainMap f) k).hom (toCycle X k z hz)) = _
  rw [hev2]
  change ((singChainMap f).f k) (((singChain X).iCycles k) (toCycle X k z hz)) =
    ((singChain Y).iCycles k) (toCycle Y k (sChainMap f k z) _)
  rw [iCycles_toCycle, iCycles_toCycle, chainIso_map]

lemma moduleCat_shortComplex_pi_eq_zero_iff {R : Type*} [Ring R]
    (S : ShortComplex (ModuleCat R)) (x : ↥(S.g.hom.ker)) :
    S.moduleCatLeftHomologyData.π.hom x = 0 ↔ ∃ y : ↥S.X₁, S.f.hom y = x.1 := by
  change S.moduleCatToCycles.range.mkQ x = 0 ↔ _
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  constructor
  · rintro ⟨y, hy⟩; exact ⟨y, congrArg Subtype.val hy⟩
  · rintro ⟨y, hy⟩; exact ⟨y, Subtype.ext hy⟩

lemma toHomology_eq_zero_iff (X : TopCat.{0}) (k : ℕ) (z : SChain X k)
    (hz : IsCycle X k z) :
    toHomology X k z hz = 0 ↔ ∃ b : SChain X (k + 1), sChainBdry X k b = z := by
  let S := (singChain X).sc k
  let elem : ↥(S.g.hom.ker) := ⟨chainIso X k z, chainIso_d_eq_zero_of_isCycle X k z hz⟩
  let cyc : ↥S.cycles := S.moduleCatLeftHomologyData.cyclesIso.inv elem
  have hpi := S.moduleCatLeftHomologyData.homologyπ_comp_homologyIso_hom
  have heq_img : S.moduleCatLeftHomologyData.homologyIso.hom.hom (S.homologyπ.hom cyc) =
      S.moduleCatLeftHomologyData.π.hom elem := by
    have h1 := congrArg (fun g : S.cycles ⟶ S.moduleCatLeftHomologyData.H => g.hom cyc) hpi
    rw [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_comp, LinearMap.comp_apply] at h1
    rw [h1]
    congr 1
    let elemK : ↥S.moduleCatLeftHomologyData.K := elem
    have h2 := congrArg (fun g : S.moduleCatLeftHomologyData.K ⟶ S.moduleCatLeftHomologyData.K =>
      g.hom elemK) S.moduleCatLeftHomologyData.cyclesIso.inv_hom_id
    rw [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_id, LinearMap.id_apply] at h2
    exact h2
  have hinj : Function.Injective S.moduleCatLeftHomologyData.homologyIso.hom.hom :=
    (ModuleCat.mono_iff_injective S.moduleCatLeftHomologyData.homologyIso.hom).mp inferInstance
  have hiff0 : S.homologyπ.hom cyc = 0 ↔
      S.moduleCatLeftHomologyData.homologyIso.hom.hom (S.homologyπ.hom cyc) = 0 :=
    ⟨fun h => by rw [h, map_zero], fun h => hinj (by rw [h, map_zero])⟩
  change S.homologyπ.hom cyc = 0 ↔ _
  rw [hiff0, heq_img, moduleCat_shortComplex_pi_eq_zero_iff S elem]
  constructor
  · rintro ⟨y, hy⟩
    change ((singChain X).d ((ComplexShape.down ℕ).prev k) k).hom y = chainIso X k z at hy
    have hprev : (ComplexShape.down ℕ).prev k = k + 1 := prev_down_nat k
    have haux : ∀ p : ℕ, p = k + 1 → ∀ u : ↥((singChain X).X p),
        ((singChain X).d p k).hom u = chainIso X k z →
        ∃ b : SChain X (k + 1), sChainBdry X k b = z := by
      rintro _ rfl u hu
      refine ⟨(chainIso X (k + 1)).symm u, ?_⟩
      apply (chainIso X k).injective
      rw [← chainIso_bdry, LinearEquiv.apply_symm_apply]
      exact hu
    exact haux _ hprev y hy
  · rintro ⟨b, rfl⟩
    have haux : ∀ p : ℕ, p = k + 1 →
        ∃ u : ↥((singChain X).X p),
          ((singChain X).d p k).hom u = chainIso X k (sChainBdry X k b) := by
      rintro _ rfl
      exact ⟨chainIso X (k + 1) b, chainIso_bdry X k b⟩
    exact haux _ (prev_down_nat k)

lemma toHomology_eq_iff (X : TopCat.{0}) (k : ℕ) {z₁ z₂ : SChain X k}
    (h₁ : IsCycle X k z₁) (h₂ : IsCycle X k z₂) :
    toHomology X k z₁ h₁ = toHomology X k z₂ h₂ ↔
      ∃ b : SChain X (k + 1), sChainBdry X k b = z₁ - z₂ := by
  rw [← sub_eq_zero, ← toHomology_sub X k h₁ h₂, toHomology_eq_zero_iff]

lemma toHomology_bdry (X : TopCat.{0}) (k : ℕ) (b : SChain X (k + 1)) :
    toHomology X k (sChainBdry X k b) (isCycle_bdry X k b) = 0 :=
  (toHomology_eq_zero_iff X k _ _).mpr ⟨b, rfl⟩

/-! ### 2. Homology of a point `PUnit.{1}` -/

lemma H_punit_succ_subsingleton (k : ℕ) :
    Subsingleton ↥(H (k + 1) (TopCat.of PUnit.{1})) := by
  have hzero : Limits.IsZero (H (k + 1) (TopCat.of PUnit.{1})) :=
    AlgebraicTopology.isZero_singularHomologyFunctor_of_totallyDisconnectedSpace
      (ModuleCat.{0} ℚ) (k + 1) (ModuleCat.of ℚ ℚ) (TopCat.of PUnit.{1}) (Nat.succ_ne_zero k)
  exact ⟨fun x y => by
    have hid : 𝟙 (H (k + 1) (TopCat.of PUnit.{1})) = 0 := hzero.eq_of_src _ _
    have hx := congrArg (fun f : H (k + 1) (TopCat.of PUnit.{1}) ⟶ _ => f.hom x) hid
    have hy := congrArg (fun f : H (k + 1) (TopCat.of PUnit.{1}) ⟶ _ => f.hom y) hid
    simp only [ModuleCat.hom_id, LinearMap.id_apply, ModuleCat.hom_zero, LinearMap.zero_apply] at hx hy
    exact hx.trans hy.symm⟩

def punitSimp0 : SingSimp (TopCat.of PUnit.{1}) 0 :=
  mkSingSimp (TopCat.ofHom ⟨fun _ => PUnit.unit, continuous_const⟩)

lemma punitSimp0_unique (σ : SingSimp (TopCat.of PUnit.{1}) 0) : σ = punitSimp0 := by
  apply singSimp_ext
  ext u

lemma punit_sChain0_eq (c : SChain (TopCat.of PUnit.{1}) 0) :
    c = sChainAug (TopCat.of PUnit.{1}) c • Finsupp.single punitSimp0 (1 : ℚ) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
    rw [map_add, add_smul]
    exact congrArg₂ (· + ·) hx hy
  | single σ a =>
    rw [punitSimp0_unique σ]
    have h1 : Finsupp.single punitSimp0 a = a • Finsupp.single punitSimp0 (1 : ℚ) := by
      simp [Finsupp.smul_single]
    rw [h1, LinearMap.map_smul, sChainAug_single, smul_eq_mul, mul_one]

def H_punit_zero_equiv : ↥(H 0 (TopCat.of PUnit.{1})) ≃ₗ[ℚ] ℚ := by
  let toH : ℚ →ₗ[ℚ] ↥(H 0 (TopCat.of PUnit.{1})) :=
    { toFun := fun q => toHomology (TopCat.of PUnit.{1}) 0 (q • Finsupp.single punitSimp0 1) trivial
      map_add' := fun q₁ q₂ => by
        rw [add_smul, toHomology_add _ 0 trivial trivial]
      map_smul' := fun r q => by
        rw [smul_eq_mul, mul_smul, toHomology_smul (TopCat.of PUnit.{1}) 0 r trivial]
        rfl }
  have hbij : Function.Bijective toH := by
    constructor
    · intro q₁ q₂ hq
      have h0 : toHomology (TopCat.of PUnit.{1}) 0
          ((q₁ - q₂) • Finsupp.single punitSimp0 1) trivial = 0 := by
        rw [sub_smul, toHomology_sub _ 0 trivial trivial]
        exact sub_eq_zero.mpr hq
      rcases (toHomology_eq_zero_iff _ 0 _ trivial).mp h0 with ⟨b, hb⟩
      have haug := sChainAug_bdry (TopCat.of PUnit.{1}) b
      rw [hb, LinearMap.map_smul, sChainAug_single, smul_eq_mul, mul_one] at haug
      exact sub_eq_zero.mp haug
    · intro h
      rcases toHomology_surjective (TopCat.of PUnit.{1}) 0 h with ⟨z, _, rfl⟩
      refine ⟨sChainAug (TopCat.of PUnit.{1}) z, ?_⟩
      change toHomology _ 0 _ trivial = toHomology _ 0 z trivial
      congr 1
      exact (punit_sChain0_eq z).symm
  exact (LinearEquiv.ofBijective toH hbij).symm

/-! ### 3. Subspace chain lifting and 2-set open cover splitting -/

def inclSubtype {X : TopCat.{0}} (S : Set X) : TopCat.of S ⟶ X :=
  TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩

def inclInterLeft {X : TopCat.{0}} (U V : Set X) :
    TopCat.of (U ∩ V : Set X) ⟶ TopCat.of U :=
  TopCat.ofHom ⟨fun p => ⟨p.1, p.2.1⟩, Continuous.subtype_mk continuous_subtype_val _⟩

def inclInterRight {X : TopCat.{0}} (U V : Set X) :
    TopCat.of (U ∩ V : Set X) ⟶ TopCat.of V :=
  TopCat.ofHom ⟨fun p => ⟨p.1, p.2.2⟩, Continuous.subtype_mk continuous_subtype_val _⟩

lemma inclInterLeft_comp {X : TopCat.{0}} (U V : Set X) :
    inclInterLeft U V ≫ inclSubtype U = inclSubtype (U ∩ V : Set X) := rfl

lemma inclInterRight_comp {X : TopCat.{0}} (U V : Set X) :
    inclInterRight U V ≫ inclSubtype V = inclSubtype (U ∩ V : Set X) := rfl

lemma singSimpMap_subtype_injective {X : TopCat.{0}} (S : Set X) (k : ℕ) :
    Function.Injective (singSimpMap (inclSubtype S) (k := k)) := by
  intro σ τ h
  apply singSimp_ext
  ext u
  exact congrArg (fun ρ : SingSimp X k => singHom ρ u) h

lemma sChainMap_subtype_injective {X : TopCat.{0}} (S : Set X) (k : ℕ) :
    Function.Injective (sChainMap (inclSubtype S) k) := by
  intro c₁ c₂ h
  rw [sChainMap, Finsupp.lmapDomain_apply, Finsupp.lmapDomain_apply] at h
  exact Finsupp.mapDomain_injective (singSimpMap_subtype_injective S k) h

lemma sChainMap_inclInterLeft_injective {X : TopCat.{0}} (U V : Set X) (k : ℕ) :
    Function.Injective (sChainMap (inclInterLeft U V) k) := by
  intro c₁ c₂ h
  apply sChainMap_subtype_injective (U ∩ V : Set X) k
  rw [← inclInterLeft_comp U V, sChainMap_comp, sChainMap_comp, h]

lemma lift_chain_to_subtype {X : TopCat.{0}} (S : Set X) (k : ℕ) (c : SChain X k)
    (hc : ∀ σ ∈ c.support, ∀ t : stdSimplex ℝ (Fin (k + 1)), singEval σ t ∈ S) :
    ∃ c' : SChain (TopCat.of S) k, sChainMap (inclSubtype S) k c' = c := by
  have hsingle : ∀ σ : SingSimp X k,
      (∀ t : stdSimplex ℝ (Fin (k + 1)), singEval σ t ∈ S) →
      ∃ σ' : SingSimp (TopCat.of S) k, singSimpMap (inclSubtype S) σ' = σ := by
    intro σ hσ
    let σ' : SingSimp (TopCat.of S) k :=
      mkSingSimp (TopCat.ofHom
        { toFun := fun u => ⟨singHom σ u, hσ u.down⟩
          continuous_toFun := Continuous.subtype_mk (singHom σ).hom.continuous _ })
    refine ⟨σ', ?_⟩
    apply singSimp_ext
    ext u; rfl
  let liftF : SingSimp X k → SChain (TopCat.of S) k := fun σ =>
    if h : ∀ t : stdSimplex ℝ (Fin (k + 1)), singEval σ t ∈ S then
      Finsupp.single (Classical.choose (hsingle σ h)) 1
    else 0
  refine ⟨∑ σ ∈ c.support, (c σ) • liftF σ, ?_⟩
  rw [map_sum]
  have hterm : ∀ σ ∈ c.support,
      sChainMap (inclSubtype S) k ((c σ) • liftF σ) = Finsupp.single σ (c σ) := by
    intro σ hσ
    rw [LinearMap.map_smul]
    dsimp only [liftF]
    rw [dif_pos (hc σ hσ), sChainMap_single, Classical.choose_spec (hsingle σ (hc σ hσ))]
    simp [Finsupp.smul_single]
  rw [Finset.sum_congr rfl hterm]
  exact Finsupp.sum_single c

lemma support_sChainMap_subtype {X : TopCat.{0}} (S : Set X) (k : ℕ) (a : SChain (TopCat.of S) k) :
    ∀ σ ∈ (sChainMap (inclSubtype S) k a).support,
      ∀ t : stdSimplex ℝ (Fin (k + 1)), singEval σ t ∈ S := by
  intro σ hσ t
  rw [sChainMap, Finsupp.lmapDomain_apply] at hσ
  rcases Finset.mem_image.mp (Finsupp.mapDomain_support hσ) with ⟨ρ, _, rfl⟩
  exact (singEval ρ t).2

lemma split_small_chain {X : TopCat.{0}} {U V : Set X} {k : ℕ} (c : SChain X k)
    (hc : ∀ σ ∈ c.support,
      (∀ t : stdSimplex ℝ (Fin (k + 1)), singEval σ t ∈ U) ∨
      (∀ t : stdSimplex ℝ (Fin (k + 1)), singEval σ t ∈ V)) :
    ∃ (a : SChain (TopCat.of U) k) (b : SChain (TopCat.of V) k),
      sChainMap (inclSubtype U) k a + sChainMap (inclSubtype V) k b = c := by
  let pU : SingSimp X k → Prop := fun σ => ∀ t : stdSimplex ℝ (Fin (k + 1)), singEval σ t ∈ U
  let cU : SChain X k := c.filter pU
  let cV : SChain X k := c.filter (fun σ => ¬ pU σ)
  have hsum : cU + cV = c := Finsupp.filter_add_filter_not c pU
  have hcU : ∀ σ ∈ cU.support, ∀ t : stdSimplex ℝ (Fin (k + 1)), singEval σ t ∈ U := by
    intro σ hσ
    rw [Finsupp.support_filter] at hσ
    exact (Finset.mem_filter.mp hσ).2
  have hcV : ∀ σ ∈ cV.support, ∀ t : stdSimplex ℝ (Fin (k + 1)), singEval σ t ∈ V := by
    intro σ hσ
    rw [Finsupp.support_filter] at hσ
    rcases Finset.mem_filter.mp hσ with ⟨hmem, hnotU⟩
    rcases hc σ hmem with hU | hV
    · exact absurd hU hnotU
    · exact hV
  rcases lift_chain_to_subtype U k cU hcU with ⟨a, ha⟩
  rcases lift_chain_to_subtype V k cV hcV with ⟨b, hb⟩
  exact ⟨a, b, by rw [ha, hb, hsum]⟩

lemma lift_common_chain {X : TopCat.{0}} {U V : Set X} {k : ℕ}
    (a : SChain (TopCat.of U) k) (b : SChain (TopCat.of V) k)
    (heq : sChainMap (inclSubtype U) k a = sChainMap (inclSubtype V) k b) :
    ∃ w : SChain (TopCat.of (U ∩ V : Set X)) k,
      sChainMap (inclInterLeft U V) k w = a ∧ sChainMap (inclInterRight U V) k w = b := by
  have hmem : ∀ σ ∈ (sChainMap (inclSubtype U) k a).support,
      ∀ t : stdSimplex ℝ (Fin (k + 1)), singEval σ t ∈ (U ∩ V : Set X) := by
    intro σ hσ t
    refine ⟨support_sChainMap_subtype U k a σ hσ t, ?_⟩
    rw [heq] at hσ
    exact support_sChainMap_subtype V k b σ hσ t
  rcases lift_chain_to_subtype (U ∩ V : Set X) k (sChainMap (inclSubtype U) k a) hmem with ⟨w, hw⟩
  refine ⟨w, ?_, ?_⟩
  · apply sChainMap_subtype_injective U k
    rw [← sChainMap_comp, inclInterLeft_comp, hw]
  · apply sChainMap_subtype_injective V k
    rw [← sChainMap_comp, inclInterRight_comp, hw, heq]

lemma exists_small_decomp_of_homology {X : TopCat.{0}} {U V : Set X}
    (hU : IsOpen U) (hV : IsOpen V) (hcov : U ∪ V = Set.univ) (k : ℕ) (h : ↥(H k X)) :
    ∃ (a : SChain (TopCat.of U) k) (b : SChain (TopCat.of V) k)
      (hcyc : IsCycle X k (sChainMap (inclSubtype U) k a + sChainMap (inclSubtype V) k b)),
      toHomology X k (sChainMap (inclSubtype U) k a + sChainMap (inclSubtype V) k b) hcyc = h := by
  rcases toHomology_surjective X k h with ⟨z, hz, rfl⟩
  cases k with
  | zero =>
    have hz_small : ∀ σ ∈ z.support,
        (∀ t : stdSimplex ℝ (Fin 1), singEval σ t ∈ U) ∨
        (∀ t : stdSimplex ℝ (Fin 1), singEval σ t ∈ V) := by
      intro σ _
      let t0 : stdSimplex ℝ (Fin 1) := stdSimplex.vertex 0
      have ht_uniq : ∀ t : stdSimplex ℝ (Fin 1), t = t0 := by
        intro t
        apply Subtype.ext
        funext i
        have hi : i = 0 := Subsingleton.elim i 0
        subst hi
        have hs1 := t.2.2
        have hs2 := t0.2.2
        simp only [Fin.sum_univ_one] at hs1 hs2
        exact hs1.trans hs2.symm
      have hmem : singEval σ t0 ∈ U ∪ V := by rw [hcov]; trivial
      rcases hmem with h1 | h2
      · left; intro t; rw [ht_uniq t]; exact h1
      · right; intro t; rw [ht_uniq t]; exact h2
    rcases split_small_chain z hz_small with ⟨a, b, hab⟩
    refine ⟨a, b, trivial, ?_⟩
    rw [hab]
  | succ m =>
    let cov : Fin 2 → Set X := ![U, V]
    have hcov_open : ∀ j : Fin 2, IsOpen (cov j) := fun j => by
      fin_cases j <;> assumption
    have hcov_univ : (⋃ j : Fin 2, cov j) = Set.univ := by
      ext x
      simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      have hx : x ∈ U ∪ V := by rw [hcov]; trivial
      rcases hx with h1 | h2
      · exact ⟨0, h1⟩
      · exact ⟨1, h2⟩
    rcases exists_small_homologous_cycle cov hcov_open hcov_univ m z hz with
      ⟨z', c, hz', hc, hsmall⟩
    have hsmall2 : ∀ σ ∈ z'.support,
        (∀ t : stdSimplex ℝ (Fin (m + 2)), singEval σ t ∈ U) ∨
        (∀ t : stdSimplex ℝ (Fin (m + 2)), singEval σ t ∈ V) := by
      intro σ hσ
      rcases hsmall σ hσ with ⟨j, hj⟩
      fin_cases j
      · exact Or.inl hj
      · exact Or.inr hj
    rcases split_small_chain z' hsmall2 with ⟨a, b, hab⟩
    refine ⟨a, b, hab.symm ▸ hz', ?_⟩
    rw [toHomology_eq_iff]
    refine ⟨-c, ?_⟩
    rw [map_neg, hc, hab]
    abel

lemma exists_small_bdry_decomp {X : TopCat.{0}} {U V : Set X}
    (hU : IsOpen U) (hV : IsOpen V) (hcov : U ∪ V = Set.univ) (k : ℕ)
    (a : SChain (TopCat.of U) k) (b : SChain (TopCat.of V) k)
    (c : SChain X (k + 1))
    (hc : sChainBdry X k c = sChainMap (inclSubtype U) k a + sChainMap (inclSubtype V) k b) :
    ∃ (cU : SChain (TopCat.of U) (k + 1)) (cV : SChain (TopCat.of V) (k + 1)),
      sChainMap (inclSubtype U) k (sChainBdry _ k cU) +
        sChainMap (inclSubtype V) k (sChainBdry _ k cV) =
      sChainMap (inclSubtype U) k a + sChainMap (inclSubtype V) k b := by
  let cov : Fin 2 → Set X := ![U, V]
  have hcov_open : ∀ j : Fin 2, IsOpen (cov j) := fun j => by
    fin_cases j <;> assumption
  have hcov_univ : (⋃ j : Fin 2, cov j) = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    have hx : x ∈ U ∪ V := by rw [hcov]; trivial
    rcases hx with h1 | h2
    · exact ⟨0, h1⟩
    · exact ⟨1, h2⟩
  have hsmall_z : ∀ σ ∈ (sChainMap (inclSubtype U) k a + sChainMap (inclSubtype V) k b).support,
      ∃ j : Fin 2, ∀ t : stdSimplex ℝ (Fin (k + 1)), singEval σ t ∈ cov j := by
    intro σ hσ
    rcases Finset.mem_union.mp (Finsupp.support_add hσ) with h1 | h2
    · exact ⟨0, support_sChainMap_subtype U k a σ h1⟩
    · exact ⟨1, support_sChainMap_subtype V k b σ h2⟩
  rcases exists_small_bounding_chain cov hcov_open hcov_univ k _ hsmall_z c hc with
    ⟨c', hc', hsmall_c'⟩
  have hsmall2 : ∀ σ ∈ c'.support,
      (∀ t : stdSimplex ℝ (Fin (k + 2)), singEval σ t ∈ U) ∨
      (∀ t : stdSimplex ℝ (Fin (k + 2)), singEval σ t ∈ V) := by
    intro σ hσ
    rcases hsmall_c' σ hσ with ⟨j, hj⟩
    fin_cases j
    · exact Or.inl hj
    · exact Or.inr hj
  rcases split_small_chain c' hsmall2 with ⟨cU, cV, hcUV⟩
  refine ⟨cU, cV, ?_⟩
  rw [← sChainMap_bdry, ← sChainMap_bdry, ← map_add, hcUV, hc']

/-! ### 4. Mayer–Vietoris long exact sequence over `ℚ` -/

/-- `α_k : H_k(U ∩ V) →ₗ[ℚ] H_k(U) × H_k(V)`, `w ↦ (i_U* w, -i_V* w)`. -/
def mvAlpha {X : TopCat.{0}} (U V : Set X) (k : ℕ) :
    ↥(H k (TopCat.of (U ∩ V : Set X))) →ₗ[ℚ] ↥(H k (TopCat.of U)) × ↥(H k (TopCat.of V)) :=
  LinearMap.prod (Hmap k (inclInterLeft U V)).hom (-(Hmap k (inclInterRight U V)).hom)

/-- `β_k : H_k(U) × H_k(V) →ₗ[ℚ] H_k(X)`, `(u, v) ↦ j_U* u + j_V* v`. -/
def mvBeta {X : TopCat.{0}} (U V : Set X) (k : ℕ) :
    ↥(H k (TopCat.of U)) × ↥(H k (TopCat.of V)) →ₗ[ℚ] ↥(H k X) :=
  (Hmap k (inclSubtype U)).hom.coprod (Hmap k (inclSubtype V)).hom

lemma mvAlpha_apply {X : TopCat.{0}} (U V : Set X) (k : ℕ)
    (w : ↥(H k (TopCat.of (U ∩ V : Set X)))) :
    mvAlpha U V k w = ((Hmap k (inclInterLeft U V)).hom w, -(Hmap k (inclInterRight U V)).hom w) := rfl

lemma mvBeta_apply {X : TopCat.{0}} (U V : Set X) (k : ℕ)
    (u : ↥(H k (TopCat.of U))) (v : ↥(H k (TopCat.of V))) :
    mvBeta U V k (u, v) = (Hmap k (inclSubtype U)).hom u + (Hmap k (inclSubtype V)).hom v := rfl

lemma mvBeta_mvAlpha {X : TopCat.{0}} (U V : Set X) (k : ℕ)
    (w : ↥(H k (TopCat.of (U ∩ V : Set X)))) :
    mvBeta U V k (mvAlpha U V k w) = 0 := by
  rw [mvAlpha_apply, mvBeta_apply, map_neg]
  have h1 : (Hmap k (inclSubtype U)).hom ((Hmap k (inclInterLeft U V)).hom w) =
      (Hmap k (inclSubtype (U ∩ V : Set X))).hom w := by
    have hcomp : Hmap k (inclInterLeft U V) ≫ Hmap k (inclSubtype U) =
        Hmap k (inclSubtype (U ∩ V : Set X)) := by
      rw [← Hmap_comp, inclInterLeft_comp]
    exact congrArg (fun g : H k (TopCat.of (U ∩ V : Set X)) ⟶ H k X => g.hom w) hcomp
  have h2 : (Hmap k (inclSubtype V)).hom ((Hmap k (inclInterRight U V)).hom w) =
      (Hmap k (inclSubtype (U ∩ V : Set X))).hom w := by
    have hcomp : Hmap k (inclInterRight U V) ≫ Hmap k (inclSubtype V) =
        Hmap k (inclSubtype (U ∩ V : Set X)) := by
      rw [← Hmap_comp, inclInterRight_comp]
    exact congrArg (fun g : H k (TopCat.of (U ∩ V : Set X)) ⟶ H k X => g.hom w) hcomp
  rw [h1, h2, add_neg_cancel]

lemma mvBeta_zero_surjective {X : TopCat.{0}} {U V : Set X}
    (hU : IsOpen U) (hV : IsOpen V) (hcov : U ∪ V = Set.univ) :
    Function.Surjective (mvBeta U V 0) := by
  intro h
  rcases exists_small_decomp_of_homology hU hV hcov 0 h with ⟨a, b, _, rfl⟩
  refine ⟨(toHomology _ 0 a trivial, toHomology _ 0 b trivial), ?_⟩
  rw [mvBeta_apply]
  change (Hmap 0 (inclSubtype U)) (toHomology _ 0 a trivial) +
      (Hmap 0 (inclSubtype V)) (toHomology _ 0 b trivial) = _
  rw [toHomology_natural, toHomology_natural, ← toHomology_add]

lemma exists_mvAlpha_of_mvBeta_eq_zero {X : TopCat.{0}} {U V : Set X}
    (hU : IsOpen U) (hV : IsOpen V) (hcov : U ∪ V = Set.univ) (k : ℕ)
    (p : ↥(H k (TopCat.of U)) × ↥(H k (TopCat.of V)))
    (hp : mvBeta U V k p = 0) :
    ∃ w : ↥(H k (TopCat.of (U ∩ V : Set X))), mvAlpha U V k w = p := by
  rcases p with ⟨u, v⟩
  rcases toHomology_surjective (TopCat.of U) k u with ⟨a, ha, rfl⟩
  rcases toHomology_surjective (TopCat.of V) k v with ⟨b, hb, rfl⟩
  rw [mvBeta_apply] at hp
  change (Hmap k (inclSubtype U)) (toHomology _ k a ha) +
      (Hmap k (inclSubtype V)) (toHomology _ k b hb) = 0 at hp
  rw [toHomology_natural, toHomology_natural, ← toHomology_add, toHomology_eq_zero_iff] at hp
  rcases hp with ⟨c, hc⟩
  rcases exists_small_bdry_decomp hU hV hcov k a b c hc with ⟨cU, cV, hcUV⟩
  have heq : sChainMap (inclSubtype U) k (a - sChainBdry _ k cU) =
      sChainMap (inclSubtype V) k (-(b - sChainBdry _ k cV)) := by
    rw [map_sub, map_neg, map_sub]
    have h1 : sChainMap (inclSubtype U) k a + sChainMap (inclSubtype V) k b =
        sChainMap (inclSubtype U) k (sChainBdry _ k cU) +
          sChainMap (inclSubtype V) k (sChainBdry _ k cV) := hcUV.symm
    exact eq_neg_of_add_eq_zero_left (by
      calc
        (sChainMap (inclSubtype U) k a - sChainMap (inclSubtype U) k (sChainBdry _ k cU)) +
          (sChainMap (inclSubtype V) k b - sChainMap (inclSubtype V) k (sChainBdry _ k cV))
            = (sChainMap (inclSubtype U) k a + sChainMap (inclSubtype V) k b) -
              (sChainMap (inclSubtype U) k (sChainBdry _ k cU) +
                sChainMap (inclSubtype V) k (sChainBdry _ k cV)) := by abel
        _ = 0 := sub_eq_zero.mpr h1)
  rcases lift_common_chain _ _ heq with ⟨w, hwU, hwV⟩
  have hw_cyc : IsCycle (TopCat.of (U ∩ V : Set X)) k w := by
    cases k with
    | zero => trivial
    | succ m =>
      apply sChainMap_inclInterLeft_injective U V m
      rw [map_zero, ← sChainMap_bdry, hwU, map_sub, ha, sChainBdry_comp_bdry, sub_self]
  refine ⟨toHomology _ k w hw_cyc, ?_⟩
  rw [mvAlpha_apply]
  apply Prod.ext
  · change (Hmap k (inclInterLeft U V)) (toHomology _ k w hw_cyc) = toHomology _ k a ha
    rw [toHomology_natural, toHomology_eq_iff]
    refine ⟨-cU, ?_⟩
    rw [map_neg, hwU]
    abel
  · change -((Hmap k (inclInterRight U V)) (toHomology _ k w hw_cyc)) = toHomology _ k b hb
    rw [toHomology_natural, ← toHomology_neg, toHomology_eq_iff]
    refine ⟨-cV, ?_⟩
    rw [map_neg, hwV]
    abel

/-- Helper extracting the connecting class `w` from a small decomposition `j_U a + j_V b` of a
`(k + 1)`-cycle in `X`. -/
lemma exists_delta_chain {X : TopCat.{0}} {U V : Set X} (k : ℕ)
    (a : SChain (TopCat.of U) (k + 1)) (b : SChain (TopCat.of V) (k + 1))
    (hcyc : sChainBdry X k (sChainMap (inclSubtype U) (k + 1) a +
      sChainMap (inclSubtype V) (k + 1) b) = 0) :
    ∃ (w : SChain (TopCat.of (U ∩ V : Set X)) k),
      sChainMap (inclInterLeft U V) k w = sChainBdry (TopCat.of U) k a ∧
      sChainMap (inclInterRight U V) k w = -(sChainBdry (TopCat.of V) k b) ∧
      IsCycle (TopCat.of (U ∩ V : Set X)) k w := by
  have heq : sChainMap (inclSubtype U) k (sChainBdry (TopCat.of U) k a) =
      sChainMap (inclSubtype V) k (-(sChainBdry (TopCat.of V) k b)) := by
    rw [map_neg, ← sChainMap_bdry, ← sChainMap_bdry]
    rw [map_add] at hcyc
    exact eq_neg_of_add_eq_zero_left hcyc
  rcases lift_common_chain _ _ heq with ⟨w, hwU, hwV⟩
  have hw_cyc : IsCycle (TopCat.of (U ∩ V : Set X)) k w := by
    cases k with
    | zero => trivial
    | succ m =>
      apply sChainMap_inclInterLeft_injective U V m
      rw [map_zero, ← sChainMap_bdry, hwU, sChainBdry_comp_bdry]
  exact ⟨w, hwU, hwV, hw_cyc⟩

/-- Well-definedness of the Mayer–Vietoris connecting homomorphism. -/
lemma mvDelta_wellDefined {X : TopCat.{0}} {U V : Set X}
    (hU : IsOpen U) (hV : IsOpen V) (hcov : U ∪ V = Set.univ) (k : ℕ)
    {a₁ a₂ : SChain (TopCat.of U) (k + 1)} {b₁ b₂ : SChain (TopCat.of V) (k + 1)}
    (hcyc₁ : IsCycle X (k + 1) (sChainMap (inclSubtype U) (k + 1) a₁ +
      sChainMap (inclSubtype V) (k + 1) b₁))
    (hcyc₂ : IsCycle X (k + 1) (sChainMap (inclSubtype U) (k + 1) a₂ +
      sChainMap (inclSubtype V) (k + 1) b₂))
    (heq : toHomology X (k + 1) _ hcyc₁ = toHomology X (k + 1) _ hcyc₂)
    {w₁ w₂ : SChain (TopCat.of (U ∩ V : Set X)) k}
    (hw₁ : sChainMap (inclInterLeft U V) k w₁ = sChainBdry (TopCat.of U) k a₁)
    (hw₂ : sChainMap (inclInterLeft U V) k w₂ = sChainBdry (TopCat.of U) k a₂)
    (hwc₁ : IsCycle (TopCat.of (U ∩ V : Set X)) k w₁)
    (hwc₂ : IsCycle (TopCat.of (U ∩ V : Set X)) k w₂) :
    toHomology (TopCat.of (U ∩ V : Set X)) k w₁ hwc₁ =
      toHomology (TopCat.of (U ∩ V : Set X)) k w₂ hwc₂ := by
  rw [toHomology_eq_iff] at heq
  rcases heq with ⟨c, hc⟩
  have hc' : sChainBdry X (k + 1) c =
      sChainMap (inclSubtype U) (k + 1) (a₁ - a₂) +
        sChainMap (inclSubtype V) (k + 1) (b₁ - b₂) := by
    rw [hc, map_sub, map_sub]
    abel
  rcases exists_small_bdry_decomp hU hV hcov (k + 1) (a₁ - a₂) (b₁ - b₂) c hc' with
    ⟨cU, cV, hcUV⟩
  have hcom : sChainMap (inclSubtype U) (k + 1) (a₁ - a₂ - sChainBdry _ (k + 1) cU) =
      sChainMap (inclSubtype V) (k + 1) (-(b₁ - b₂ - sChainBdry _ (k + 1) cV)) := by
    rw [map_sub (sChainMap (inclSubtype U) (k + 1)) (a₁ - a₂),
      map_neg (sChainMap (inclSubtype V) (k + 1)),
      map_sub (sChainMap (inclSubtype V) (k + 1)) (b₁ - b₂)]
    exact eq_neg_of_add_eq_zero_left (by
      calc
        (sChainMap (inclSubtype U) (k + 1) (a₁ - a₂) -
          sChainMap (inclSubtype U) (k + 1) (sChainBdry _ (k + 1) cU)) +
        (sChainMap (inclSubtype V) (k + 1) (b₁ - b₂) -
          sChainMap (inclSubtype V) (k + 1) (sChainBdry _ (k + 1) cV))
            = (sChainMap (inclSubtype U) (k + 1) (a₁ - a₂) +
                sChainMap (inclSubtype V) (k + 1) (b₁ - b₂)) -
              (sChainMap (inclSubtype U) (k + 1) (sChainBdry _ (k + 1) cU) +
                sChainMap (inclSubtype V) (k + 1) (sChainBdry _ (k + 1) cV)) := by abel
        _ = 0 := sub_eq_zero.mpr hcUV.symm)
  rcases lift_common_chain _ _ hcom with ⟨e, heU, _⟩
  rw [toHomology_eq_iff]
  refine ⟨e, ?_⟩
  apply sChainMap_inclInterLeft_injective U V k
  rw [← sChainMap_bdry, heU, map_sub, map_sub, map_sub, sChainBdry_comp_bdry, sub_zero, hw₁, hw₂]

/-- Connecting homomorphism `δ_{k+1} : H_{k+1}(X) →ₗ[ℚ] H_k(U ∩ V)`. -/
def mvDelta {X : TopCat.{0}} {U V : Set X}
    (hU : IsOpen U) (hV : IsOpen V) (hcov : U ∪ V = Set.univ) (k : ℕ) :
    ↥(H (k + 1) X) →ₗ[ℚ] ↥(H k (TopCat.of (U ∩ V : Set X))) :=
  let eval : ↥(H (k + 1) X) → ↥(H k (TopCat.of (U ∩ V : Set X))) := fun h =>
    let hex := exists_small_decomp_of_homology hU hV hcov (k + 1) h
    let a := hex.choose
    let b := hex.choose_spec.choose
    let hcyc := hex.choose_spec.choose_spec.choose
    let hdel := exists_delta_chain k a b hcyc
    toHomology (TopCat.of (U ∩ V : Set X)) k hdel.choose hdel.choose_spec.2.2
  have heval_spec : ∀ (h : ↥(H (k + 1) X))
      (a : SChain (TopCat.of U) (k + 1)) (b : SChain (TopCat.of V) (k + 1))
      (hcyc : IsCycle X (k + 1) (sChainMap (inclSubtype U) (k + 1) a +
        sChainMap (inclSubtype V) (k + 1) b))
      (_ : toHomology X (k + 1) _ hcyc = h)
      (w : SChain (TopCat.of (U ∩ V : Set X)) k)
      (_ : sChainMap (inclInterLeft U V) k w = sChainBdry (TopCat.of U) k a)
      (hwc : IsCycle (TopCat.of (U ∩ V : Set X)) k w),
      eval h = toHomology (TopCat.of (U ∩ V : Set X)) k w hwc := by
    intro h a b hcyc hh w hw hwc
    dsimp only [eval]
    let hex := exists_small_decomp_of_homology hU hV hcov (k + 1) h
    let a0 := hex.choose
    let b0 := hex.choose_spec.choose
    let hcyc0 := hex.choose_spec.choose_spec.choose
    have hh0 : toHomology X (k + 1) _ hcyc0 = h := hex.choose_spec.choose_spec.choose_spec
    let hdel := exists_delta_chain k a0 b0 hcyc0
    exact mvDelta_wellDefined hU hV hcov k hcyc0 hcyc (hh0.trans hh.symm)
      hdel.choose_spec.1 hw hdel.choose_spec.2.2 hwc
  { toFun := eval
    map_add' := fun h₁ h₂ => by
      rcases exists_small_decomp_of_homology hU hV hcov (k + 1) h₁ with ⟨a₁, b₁, hcyc₁, hh₁⟩
      rcases exists_small_decomp_of_homology hU hV hcov (k + 1) h₂ with ⟨a₂, b₂, hcyc₂, hh₂⟩
      rcases exists_delta_chain k a₁ b₁ hcyc₁ with ⟨w₁, hw₁, _, hwc₁⟩
      rcases exists_delta_chain k a₂ b₂ hcyc₂ with ⟨w₂, hw₂, _, hwc₂⟩
      have hcyc12 : IsCycle X (k + 1)
          (sChainMap (inclSubtype U) (k + 1) (a₁ + a₂) +
            sChainMap (inclSubtype V) (k + 1) (b₁ + b₂)) := by
        change sChainBdry X k _ = 0
        rw [map_add (sChainMap (inclSubtype U) (k + 1)),
          map_add (sChainMap (inclSubtype V) (k + 1))]
        have hrew :
            (sChainMap (inclSubtype U) (k + 1) a₁ + sChainMap (inclSubtype U) (k + 1) a₂) +
            (sChainMap (inclSubtype V) (k + 1) b₁ + sChainMap (inclSubtype V) (k + 1) b₂) =
            (sChainMap (inclSubtype U) (k + 1) a₁ + sChainMap (inclSubtype V) (k + 1) b₁) +
            (sChainMap (inclSubtype U) (k + 1) a₂ + sChainMap (inclSubtype V) (k + 1) b₂) := by abel
        rw [hrew, map_add, hcyc₁, hcyc₂, add_zero]
      have hh12 : toHomology X (k + 1) _ hcyc12 = h₁ + h₂ := by
        rw [← hh₁, ← hh₂, ← toHomology_add]
        congr 1
        rw [map_add, map_add]
        abel
      rw [heval_spec h₁ a₁ b₁ hcyc₁ hh₁ w₁ hw₁ hwc₁,
        heval_spec h₂ a₂ b₂ hcyc₂ hh₂ w₂ hw₂ hwc₂,
        heval_spec (h₁ + h₂) (a₁ + a₂) (b₁ + b₂) hcyc12 hh12 (w₁ + w₂)
          (by rw [map_add, map_add, hw₁, hw₂]) (isCycle_add hwc₁ hwc₂),
        toHomology_add]
    map_smul' := fun q h => by
      rcases exists_small_decomp_of_homology hU hV hcov (k + 1) h with ⟨a, b, hcyc, hh⟩
      rcases exists_delta_chain k a b hcyc with ⟨w, hw, _, hwc⟩
      have hcycq : IsCycle X (k + 1)
          (sChainMap (inclSubtype U) (k + 1) (q • a) +
            sChainMap (inclSubtype V) (k + 1) (q • b)) := by
        change sChainBdry X k _ = 0
        rw [LinearMap.map_smul, LinearMap.map_smul, ← smul_add, LinearMap.map_smul, hcyc, smul_zero]
      have hhq : toHomology X (k + 1) _ hcycq = q • h := by
        rw [← hh, ← toHomology_smul]
        congr 1
        rw [LinearMap.map_smul, LinearMap.map_smul, ← smul_add]
      rw [heval_spec h a b hcyc hh w hw hwc,
        heval_spec (q • h) (q • a) (q • b) hcycq hhq (q • w)
          (by rw [LinearMap.map_smul, LinearMap.map_smul, hw]) (isCycle_smul q hwc),
        toHomology_smul]
      rfl }

lemma mvDelta_spec {X : TopCat.{0}} {U V : Set X}
    (hU : IsOpen U) (hV : IsOpen V) (hcov : U ∪ V = Set.univ) (k : ℕ)
    (a : SChain (TopCat.of U) (k + 1)) (b : SChain (TopCat.of V) (k + 1))
    (hcyc : IsCycle X (k + 1) (sChainMap (inclSubtype U) (k + 1) a +
      sChainMap (inclSubtype V) (k + 1) b))
    (w : SChain (TopCat.of (U ∩ V : Set X)) k)
    (hw : sChainMap (inclInterLeft U V) k w = sChainBdry (TopCat.of U) k a)
    (hwc : IsCycle (TopCat.of (U ∩ V : Set X)) k w) :
    mvDelta hU hV hcov k (toHomology X (k + 1) _ hcyc) =
      toHomology (TopCat.of (U ∩ V : Set X)) k w hwc := by
  unfold mvDelta
  dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
  let h := toHomology X (k + 1) _ hcyc
  let hex := exists_small_decomp_of_homology hU hV hcov (k + 1) h
  let a0 := hex.choose
  let b0 := hex.choose_spec.choose
  let hcyc0 := hex.choose_spec.choose_spec.choose
  have hh0 : toHomology X (k + 1) _ hcyc0 = h := hex.choose_spec.choose_spec.choose_spec
  let hdel := exists_delta_chain k a0 b0 hcyc0
  exact mvDelta_wellDefined hU hV hcov k hcyc0 hcyc hh0 hdel.choose_spec.1 hw
    hdel.choose_spec.2.2 hwc

lemma mvDelta_mvBeta {X : TopCat.{0}} {U V : Set X}
    (hU : IsOpen U) (hV : IsOpen V) (hcov : U ∪ V = Set.univ) (k : ℕ)
    (p : ↥(H (k + 1) (TopCat.of U)) × ↥(H (k + 1) (TopCat.of V))) :
    mvDelta hU hV hcov k (mvBeta U V (k + 1) p) = 0 := by
  rcases p with ⟨u, v⟩
  rcases toHomology_surjective (TopCat.of U) (k + 1) u with ⟨a, ha, rfl⟩
  rcases toHomology_surjective (TopCat.of V) (k + 1) v with ⟨b, hb, rfl⟩
  rw [mvBeta_apply]
  change mvDelta hU hV hcov k
    ((Hmap (k + 1) (inclSubtype U)) (toHomology _ (k + 1) a ha) +
      (Hmap (k + 1) (inclSubtype V)) (toHomology _ (k + 1) b hb)) = 0
  rw [toHomology_natural, toHomology_natural, ← toHomology_add]
  rw [mvDelta_spec hU hV hcov k a b _ 0 (by rw [map_zero, ha]) (isCycle_zero _ k)]
  exact toHomology_zero _ k

lemma exists_mvBeta_of_mvDelta_eq_zero {X : TopCat.{0}} {U V : Set X}
    (hU : IsOpen U) (hV : IsOpen V) (hcov : U ∪ V = Set.univ) (k : ℕ)
    (h : ↥(H (k + 1) X)) (hh : mvDelta hU hV hcov k h = 0) :
    ∃ p : ↥(H (k + 1) (TopCat.of U)) × ↥(H (k + 1) (TopCat.of V)),
      mvBeta U V (k + 1) p = h := by
  rcases exists_small_decomp_of_homology hU hV hcov (k + 1) h with ⟨a, b, hcyc, rfl⟩
  rcases exists_delta_chain k a b hcyc with ⟨w, hwU, hwV, hwc⟩
  rw [mvDelta_spec hU hV hcov k a b hcyc w hwU hwc, toHomology_eq_zero_iff] at hh
  rcases hh with ⟨e, he⟩
  let a' : SChain (TopCat.of U) (k + 1) := a - sChainMap (inclInterLeft U V) (k + 1) e
  let b' : SChain (TopCat.of V) (k + 1) := b + sChainMap (inclInterRight U V) (k + 1) e
  have ha' : IsCycle (TopCat.of U) (k + 1) a' := by
    change sChainBdry (TopCat.of U) k (a - sChainMap (inclInterLeft U V) (k + 1) e) = 0
    rw [map_sub, sChainMap_bdry, he, hwU, sub_self]
  have hb' : IsCycle (TopCat.of V) (k + 1) b' := by
    change sChainBdry (TopCat.of V) k (b + sChainMap (inclInterRight U V) (k + 1) e) = 0
    rw [map_add, sChainMap_bdry, he, hwV, add_neg_cancel]
  refine ⟨(toHomology _ (k + 1) a' ha', toHomology _ (k + 1) b' hb'), ?_⟩
  rw [mvBeta_apply]
  change (Hmap (k + 1) (inclSubtype U)) (toHomology _ (k + 1) a' ha') +
      (Hmap (k + 1) (inclSubtype V)) (toHomology _ (k + 1) b' hb') = _
  rw [toHomology_natural, toHomology_natural, ← toHomology_add]
  congr 1
  simp only [a', b', map_sub, map_add, ← sChainMap_comp, inclInterLeft_comp, inclInterRight_comp]
  abel

lemma mvAlpha_mvDelta {X : TopCat.{0}} {U V : Set X}
    (hU : IsOpen U) (hV : IsOpen V) (hcov : U ∪ V = Set.univ) (k : ℕ)
    (h : ↥(H (k + 1) X)) :
    mvAlpha U V k (mvDelta hU hV hcov k h) = 0 := by
  rcases exists_small_decomp_of_homology hU hV hcov (k + 1) h with ⟨a, b, hcyc, rfl⟩
  rcases exists_delta_chain k a b hcyc with ⟨w, hwU, hwV, hwc⟩
  rw [mvDelta_spec hU hV hcov k a b hcyc w hwU hwc, mvAlpha_apply]
  apply Prod.ext
  · change (Hmap k (inclInterLeft U V)) (toHomology _ k w hwc) = 0
    rw [toHomology_natural, toHomology_eq_zero_iff]
    exact ⟨a, hwU.symm⟩
  · change -((Hmap k (inclInterRight U V)) (toHomology _ k w hwc)) = 0
    rw [neg_eq_zero, toHomology_natural, toHomology_eq_zero_iff]
    exact ⟨-b, by rw [map_neg, hwV]⟩

lemma exists_mvDelta_of_mvAlpha_eq_zero {X : TopCat.{0}} {U V : Set X}
    (hU : IsOpen U) (hV : IsOpen V) (hcov : U ∪ V = Set.univ) (k : ℕ)
    (wH : ↥(H k (TopCat.of (U ∩ V : Set X)))) (hwH : mvAlpha U V k wH = 0) :
    ∃ h : ↥(H (k + 1) X), mvDelta hU hV hcov k h = wH := by
  rcases toHomology_surjective (TopCat.of (U ∩ V : Set X)) k wH with ⟨w, hwc, rfl⟩
  rw [mvAlpha_apply] at hwH
  have hU0 : (Hmap k (inclInterLeft U V)) (toHomology _ k w hwc) = 0 :=
    congrArg Prod.fst hwH
  have hV0 : (Hmap k (inclInterRight U V)) (toHomology _ k w hwc) = 0 :=
    neg_eq_zero.mp (congrArg Prod.snd hwH)
  rw [toHomology_natural, toHomology_eq_zero_iff] at hU0 hV0
  rcases hU0 with ⟨a, ha⟩
  rcases hV0 with ⟨b, hb⟩
  have hcyc : IsCycle X (k + 1)
      (sChainMap (inclSubtype U) (k + 1) a + sChainMap (inclSubtype V) (k + 1) (-b)) := by
    change sChainBdry X k _ = 0
    rw [map_add, map_neg (sChainMap (inclSubtype V) (k + 1)), sChainMap_bdry,
      map_neg (sChainBdry X k), sChainMap_bdry, ha, hb,
      ← sChainMap_comp, ← sChainMap_comp, inclInterLeft_comp, inclInterRight_comp,
      add_neg_cancel]
  refine ⟨toHomology X (k + 1) _ hcyc, ?_⟩
  exact mvDelta_spec hU hV hcov k a (-b) hcyc w ha.symm hwc

/-!
# Sphere-Product Homology Formula and Betti Numbers for MO 467223

Proves:
1. For any topological space `X : Type 0` and any `d i : ℕ`:
   - `K i X d := ker (H_i(X × S^d → X))` satisfies `H_i(X × S^d) ≃ₗ[ℚ] H_i(X) × K i X d`,
   - `K i X 0 ≃ₗ[ℚ] H_i(X)`,
   - `Subsingleton (K 0 X (d + 1))` and `K (k + 1) X (d + 1) ≃ₗ[ℚ] K k X d` via Mayer–Vietoris
     on the two punctured hemispheres `U = X × (S^{d+1} \ {N})` and `V = X × (S^{d+1} \ {S})`.
2. By induction on `d`, for `d ≥ 1`:
   `H_i(X × S^d) ≃ₗ[ℚ] H_i(X) × H_{i - d}(X)` (if `d ≤ i`) and `≃ₗ[ℚ] H_i(X)` (if `i < d`).
3. Iterating for `T^k = (Fin k → Sphere 1)` and multiplying by `Sphere (n^3)` establishes
   Clause 1: `∀ n i, 0 < n → OMA.S_mo_467223.betti n i = OMA.S_mo_467223.coefficient n i`.
-/




/-! ### 1. Sphere geometry helpers -/

lemma norm_sq_euclidean {m : ℕ} (v : EuclideanSpace ℝ (Fin m)) :
    ‖v‖ ^ 2 = ∑ i : Fin m, (v i) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Real.norm_eq_abs, sq_abs]

lemma sphere_norm_eq_one {d : ℕ} (y : Sphere d) : ‖y.1‖ = 1 :=
  mem_sphere_zero_iff_norm.mp y.2

def basePointVec (d : ℕ) : EuclideanSpace ℝ (Fin (d + 1)) :=
  WithLp.toLp 2 (fun i : Fin (d + 1) => if i = Fin.last d then (1 : ℝ) else 0)

lemma norm_basePointVec (d : ℕ) : ‖basePointVec d‖ = 1 := by
  have hsq : ‖basePointVec d‖ ^ 2 = 1 := by
    rw [norm_sq_euclidean]
    have hsum : (∑ i : Fin (d + 1), (basePointVec d i) ^ 2) =
        ∑ i : Fin (d + 1), if i = Fin.last d then (1 : ℝ) else 0 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      change (if i = Fin.last d then (1 : ℝ) else 0) ^ 2 = _
      split_ifs <;> norm_num
    rw [hsum, Finset.sum_ite_eq']
    simp
  have hnn : 0 ≤ ‖basePointVec d‖ := norm_nonneg _
  nlinarith

def northPole (d : ℕ) : Sphere d :=
  ⟨basePointVec d, mem_sphere_zero_iff_norm.mpr (norm_basePointVec d)⟩

def southPole (d : ℕ) : Sphere d :=
  ⟨-basePointVec d, by
    rw [mem_sphere_zero_iff_norm, norm_neg, norm_basePointVec]⟩

lemma northPole_ne_southPole (d : ℕ) : northPole d ≠ southPole d := by
  intro h
  have hval := congrArg (fun p : Sphere d => p.1 (Fin.last d)) h
  simp only [northPole, southPole, basePointVec, PiLp.neg_apply, WithLp.ofLp_toLp, ↓reduceIte] at hval
  linarith

def sphereProj (X : Type 0) [TopologicalSpace X] (d : ℕ) :
    TopCat.of (X × Sphere d) ⟶ TopCat.of X :=
  TopCat.ofHom ⟨Prod.fst, continuous_fst⟩

def sphereSec (X : Type 0) [TopologicalSpace X] (d : ℕ) :
    TopCat.of X ⟶ TopCat.of (X × Sphere d) :=
  TopCat.ofHom ⟨fun x => (x, southPole d), continuous_id.prodMk continuous_const⟩

lemma sphereSec_comp_proj (X : Type 0) [TopologicalSpace X] (d : ℕ) :
    sphereSec X d ≫ sphereProj X d = 𝟙 (TopCat.of X) := rfl

/-- Reduced homology kernel `K i X d := ker (p_* : H_i(X × S^d) → H_i(X))`. -/
abbrev RedK (i : ℕ) (X : Type 0) [TopologicalSpace X] (d : ℕ) : Type 0 :=
  ↥(LinearMap.ker (Hmap i (sphereProj X d)).hom)

/-- Canonical direct-sum splitting `H_i(X × S^d) ≃ₗ[ℚ] H_i(X) × RedK i X d`. -/
def H_prod_sphere_split (i : ℕ) (X : Type 0) [TopologicalSpace X] (d : ℕ) :
    ↥(H i (TopCat.of (X × Sphere d))) ≃ₗ[ℚ] ↥(H i (TopCat.of X)) × RedK i X d := by
  let p := (Hmap i (sphereProj X d)).hom
  let s := (Hmap i (sphereSec X d)).hom
  have hps : ∀ u : ↥(H i (TopCat.of X)), p (s u) = u := fun u => by
    have hcomp : Hmap i (sphereSec X d) ≫ Hmap i (sphereProj X d) = 𝟙 (H i (TopCat.of X)) := by
      rw [← Hmap_comp, sphereSec_comp_proj, Hmap_id]
    have hev := congrArg (fun g : H i (TopCat.of X) ⟶ H i (TopCat.of X) => g.hom u) hcomp
    simpa [p, s] using hev
  let toP : ↥(H i (TopCat.of (X × Sphere d))) →ₗ[ℚ] ↥(H i (TopCat.of X)) × RedK i X d :=
    { toFun := fun z => (p z, ⟨z - s (p z), by
        change p (z - s (p z)) = 0
        rw [map_sub, hps, sub_self]⟩)
      map_add' := fun z₁ z₂ => by
        apply Prod.ext
        · exact map_add p z₁ z₂
        · apply Subtype.ext
          change z₁ + z₂ - s (p (z₁ + z₂)) = (z₁ - s (p z₁)) + (z₂ - s (p z₂))
          rw [map_add, map_add]
          abel
      map_smul' := fun q z => by
        apply Prod.ext
        · exact map_smul p q z
        · apply Subtype.ext
          change q • z - s (p (q • z)) = q • (z - s (p z))
          rw [map_smul, map_smul, smul_sub] }
  let ofP : ↥(H i (TopCat.of X)) × RedK i X d →ₗ[ℚ] ↥(H i (TopCat.of (X × Sphere d))) :=
    { toFun := fun q => s q.1 + q.2.1
      map_add' := fun q₁ q₂ => by
        change s (q₁.1 + q₂.1) + (q₁.2.1 + q₂.2.1) = (s q₁.1 + q₁.2.1) + (s q₂.1 + q₂.2.1)
        rw [map_add]
        abel
      map_smul' := fun r q => by
        change s (r • q.1) + r • q.2.1 = r • (s q.1 + q.2.1)
        rw [map_smul, smul_add] }
  exact LinearEquiv.ofLinearMap toP ofP
    (LinearMap.ext fun ⟨u, ⟨k, hk⟩⟩ => by
      apply Prod.ext
      · change p (s u + k) = u
        rw [map_add, hps, show p k = 0 from hk, add_zero]
      · apply Subtype.ext
        change (s u + k) - s (p (s u + k)) = k
        rw [map_add, hps, show p k = 0 from hk, add_zero]
        abel)
    (LinearMap.ext fun z => by
      change s (p z) + (z - s (p z)) = z
      abel)

/-! ### 2. Base case `d = 0`: `RedK i X 0 ≃ₗ[ℚ] H_i(X)` -/

lemma H_empty_subsingleton (k : ℕ) {Y : TopCat.{0}} (hY : IsEmpty Y) :
    Subsingleton ↥(H k Y) := by
  refine ⟨fun a b => ?_⟩
  rcases toHomology_surjective Y k a with ⟨za, hza, rfl⟩
  rcases toHomology_surjective Y k b with ⟨zb, hzb, rfl⟩
  have hempty : ∀ σ : SingSimp Y k, False := fun σ =>
    hY.false (singEval σ (stdSimplex.vertex 0))
  have hza0 : za = 0 := by
    ext σ; exact (hempty σ).elim
  have hzb0 : zb = 0 := by
    ext σ; exact (hempty σ).elim
  congr 1
  exact hza0.trans hzb0.symm

def sphere0_pos_open (X : Type 0) [TopologicalSpace X] : Set (TopCat.of (X × Sphere 0)) :=
  {p | 0 < p.2.1 0}

def sphere0_neg_open (X : Type 0) [TopologicalSpace X] : Set (TopCat.of (X × Sphere 0)) :=
  {p | p.2.1 0 < 0}

lemma sphere0_coord_eq (y : Sphere 0) : y.1 0 = 1 ∨ y.1 0 = -1 := by
  have hsq : ‖y.1‖ ^ 2 = 1 := by rw [sphere_norm_eq_one y]; norm_num
  rw [norm_sq_euclidean, Fin.sum_univ_one] at hsq
  have hfac : (y.1 0 - 1) * (y.1 0 + 1) = 0 := by linarith
  rcases mul_eq_zero.mp hfac with h1 | h2
  · left; linarith
  · right; linarith

lemma isOpen_sphere0_pos (X : Type 0) [TopologicalSpace X] : IsOpen (sphere0_pos_open X) := by
  have hcont : Continuous (fun p : X × Sphere 0 => p.2.1 0) :=
    ((PiLp.continuous_apply 2 (fun _ : Fin 1 => ℝ) 0).comp continuous_subtype_val).comp continuous_snd
  exact isOpen_Ioi.preimage hcont

lemma isOpen_sphere0_neg (X : Type 0) [TopologicalSpace X] : IsOpen (sphere0_neg_open X) := by
  have hcont : Continuous (fun p : X × Sphere 0 => p.2.1 0) :=
    ((PiLp.continuous_apply 2 (fun _ : Fin 1 => ℝ) 0).comp continuous_subtype_val).comp continuous_snd
  exact isOpen_Iio.preimage hcont

lemma sphere0_cover (X : Type 0) [TopologicalSpace X] :
    sphere0_pos_open X ∪ sphere0_neg_open X = Set.univ := by
  ext ⟨x, y⟩
  simp only [Set.mem_union, sphere0_pos_open, sphere0_neg_open, Set.mem_univ, iff_true]
  rcases sphere0_coord_eq y with h | h
  · left; change (0 : ℝ) < y.1 0; linarith
  · right; change y.1 0 < (0 : ℝ); linarith

lemma sphere0_inter_empty (X : Type 0) [TopologicalSpace X] :
    IsEmpty (TopCat.of (sphere0_pos_open X ∩ sphere0_neg_open X : Set (TopCat.of (X × Sphere 0)))) := by
  refine ⟨fun p => ?_⟩
  have h1 : 0 < p.1.2.1 0 := p.2.1
  have h2 : p.1.2.1 0 < 0 := p.2.2
  linarith

def sphere0_pos_homeo (X : Type 0) [TopologicalSpace X] :
    ↥(sphere0_pos_open X) ≃ₜ X where
  toFun := fun p => p.1.1
  invFun := fun x => ⟨(x, northPole 0), by change (0 : ℝ) < 1; norm_num⟩
  left_inv := fun ⟨⟨x, y⟩, hy⟩ => by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      ext i
      have hi : i = 0 := Fin.ext (by have := i.isLt; omega)
      subst hi
      rcases sphere0_coord_eq y with h1 | h2
      · simp only [northPole, basePointVec, WithLp.ofLp_toLp]
        change (1 : ℝ) = y.1 0
        exact h1.symm
      · have : (0 : ℝ) < y.1 0 := hy
        linarith
  right_inv := fun _ => rfl
  continuous_toFun := continuous_fst.comp continuous_subtype_val
  continuous_invFun := Continuous.subtype_mk (continuous_id.prodMk continuous_const) _

def sphere0_neg_homeo (X : Type 0) [TopologicalSpace X] :
    ↥(sphere0_neg_open X) ≃ₜ X where
  toFun := fun p => p.1.1
  invFun := fun x => ⟨(x, southPole 0), by change (-1 : ℝ) < 0; norm_num⟩
  left_inv := fun ⟨⟨x, y⟩, hy⟩ => by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      ext i
      have hi : i = 0 := Fin.ext (by have := i.isLt; omega)
      subst hi
      rcases sphere0_coord_eq y with h1 | h2
      · have : y.1 0 < (0 : ℝ) := hy
        linarith
      · change (-1 : ℝ) = y.1 0
        exact h2.symm
  right_inv := fun _ => rfl
  continuous_toFun := continuous_fst.comp continuous_subtype_val
  continuous_invFun := Continuous.subtype_mk (continuous_id.prodMk continuous_const) _

def RedK_zero_equiv (i : ℕ) (X : Type 0) [TopologicalSpace X] :
    RedK i X 0 ≃ₗ[ℚ] ↥(H i (TopCat.of X)) := by
  let U : Set (TopCat.of (X × Sphere 0)) := sphere0_pos_open X
  let V : Set (TopCat.of (X × Sphere 0)) := sphere0_neg_open X
  have hU : IsOpen U := isOpen_sphere0_pos X
  have hV : IsOpen V := isOpen_sphere0_neg X
  have hcov : U ∪ V = Set.univ := sphere0_cover X
  have hEmpty : IsEmpty (TopCat.of (U ∩ V : Set (TopCat.of (X × Sphere 0)))) := sphere0_inter_empty X
  have hβ_bij : Function.Bijective (mvBeta U V i) := by
    constructor
    · intro p₁ p₂ hp
      have h0 : mvBeta U V i (p₁ - p₂) = 0 := by rw [map_sub, hp, sub_self]
      rcases exists_mvAlpha_of_mvBeta_eq_zero hU hV hcov i (p₁ - p₂) h0 with ⟨w, hw⟩
      have hw0 : w = 0 := (H_empty_subsingleton i hEmpty).elim w 0
      rw [hw0, map_zero] at hw
      exact sub_eq_zero.mp hw.symm
    · cases i with
      | zero => exact mvBeta_zero_surjective hU hV hcov
      | succ m =>
        intro h
        have hd0 : mvDelta hU hV hcov m h = 0 :=
          (H_empty_subsingleton m hEmpty).elim _ 0
        exact exists_mvBeta_of_mvDelta_eq_zero hU hV hcov m h hd0
  let eβ : (↥(H i (TopCat.of U)) × ↥(H i (TopCat.of V))) ≃ₗ[ℚ]
      ↥(H i (TopCat.of (X × Sphere 0))) := LinearEquiv.ofBijective (mvBeta U V i) hβ_bij
  let eU : ↥(H i (TopCat.of U)) ≃ₗ[ℚ] ↥(H i (TopCat.of X)) :=
    HEquiv_of_homeomorph i (sphere0_pos_homeo X)
  let eV : ↥(H i (TopCat.of V)) ≃ₗ[ℚ] ↥(H i (TopCat.of X)) :=
    HEquiv_of_homeomorph i (sphere0_neg_homeo X)
  have hprojU : ∀ u : ↥(H i (TopCat.of U)),
      (Hmap i (sphereProj X 0)).hom ((Hmap i (inclSubtype U)).hom u) = eU u := fun u => by
    have hcomp : inclSubtype U ≫ sphereProj X 0 =
        TopCat.ofHom ⟨sphere0_pos_homeo X, (sphere0_pos_homeo X).continuous⟩ := rfl
    have hm : Hmap i (inclSubtype U) ≫ Hmap i (sphereProj X 0) =
        Hmap i (TopCat.ofHom ⟨sphere0_pos_homeo X, (sphere0_pos_homeo X).continuous⟩) := by
      rw [← Hmap_comp, hcomp]
    exact congrArg (fun g : H i (TopCat.of U) ⟶ H i (TopCat.of X) => g.hom u) hm
  have hprojV : ∀ v : ↥(H i (TopCat.of V)),
      (Hmap i (sphereProj X 0)).hom ((Hmap i (inclSubtype V)).hom v) = eV v := fun v => by
    have hcomp : inclSubtype V ≫ sphereProj X 0 =
        TopCat.ofHom ⟨sphere0_neg_homeo X, (sphere0_neg_homeo X).continuous⟩ := rfl
    have hm : Hmap i (inclSubtype V) ≫ Hmap i (sphereProj X 0) =
        Hmap i (TopCat.ofHom ⟨sphere0_neg_homeo X, (sphere0_neg_homeo X).continuous⟩) := by
      rw [← Hmap_comp, hcomp]
    exact congrArg (fun g : H i (TopCat.of V) ⟶ H i (TopCat.of X) => g.hom v) hm
  let toX : RedK i X 0 →ₗ[ℚ] ↥(H i (TopCat.of X)) :=
    { toFun := fun k => eU (eβ.symm k.1).1
      map_add' := fun k₁ k₂ => by
        change eU (eβ.symm (k₁.1 + k₂.1)).1 = eU (eβ.symm k₁.1).1 + eU (eβ.symm k₂.1).1
        rw [map_add, Prod.fst_add, map_add]
      map_smul' := fun r k => by
        change eU (eβ.symm (r • k.1)).1 = r • eU (eβ.symm k.1).1
        rw [map_smul]
        exact map_smul eU r (eβ.symm k.1).1 }
  let ofX : ↥(H i (TopCat.of X)) →ₗ[ℚ] RedK i X 0 :=
    { toFun := fun a => ⟨eβ (eU.symm a, -(eV.symm a)), by
        change (Hmap i (sphereProj X 0)).hom (mvBeta U V i (eU.symm a, -(eV.symm a))) = 0
        rw [mvBeta_apply, map_add, map_neg, map_neg, hprojU, hprojV,
          eU.apply_symm_apply, eV.apply_symm_apply, add_neg_cancel]⟩
      map_add' := fun a₁ a₂ => by
        apply Subtype.ext
        change eβ (eU.symm (a₁ + a₂), -(eV.symm (a₁ + a₂))) =
          eβ (eU.symm a₁, -(eV.symm a₁)) + eβ (eU.symm a₂, -(eV.symm a₂))
        rw [← map_add eβ]
        congr 1
        apply Prod.ext
        · exact map_add eU.symm a₁ a₂
        · rw [map_add eV.symm a₁ a₂, neg_add]; rfl
      map_smul' := fun r a => by
        apply Subtype.ext
        change eβ (eU.symm (r • a), -(eV.symm (r • a))) = r • eβ (eU.symm a, -(eV.symm a))
        rw [← map_smul eβ]
        congr 1
        apply Prod.ext
        · exact map_smul eU.symm r a
        · change -(eV.symm (r • a)) = r • -(eV.symm a)
          rw [map_smul eV.symm r a, smul_neg] }
  exact LinearEquiv.ofLinearMap toX ofX
    (LinearMap.ext fun a => by
      change eU (eβ.symm (eβ (eU.symm a, -(eV.symm a)))).1 = a
      rw [eβ.symm_apply_apply, eU.apply_symm_apply])
    (LinearMap.ext fun ⟨z, hz⟩ => by
      apply Subtype.ext
      change eβ (eU.symm (eU (eβ.symm z).1), -(eV.symm (eU (eβ.symm z).1))) = z
      rw [eU.symm_apply_apply]
      have hpz : (Hmap i (sphereProj X 0)).hom (eβ (eβ.symm z)) = 0 := by
        rw [eβ.apply_symm_apply]; exact hz
      change (Hmap i (sphereProj X 0)).hom (mvBeta U V i (eβ.symm z)) = 0 at hpz
      rw [mvBeta_apply, map_add, hprojU, hprojV] at hpz
      have hv_eq : -(eV.symm (eU (eβ.symm z).1)) = (eβ.symm z).2 := by
        apply eV.injective
        rw [map_neg, eV.apply_symm_apply]
        exact (eq_neg_of_add_eq_zero_right hpz).symm
      rw [hv_eq]
      exact eβ.apply_symm_apply z)

/-! ### 3. Punctured hemispheres and Mayer–Vietoris step for `Sphere (d + 1)` -/

def hemiU (X : Type 0) [TopologicalSpace X] (d : ℕ) : Set (TopCat.of (X × Sphere (d + 1))) :=
  {p | p.2 ≠ northPole (d + 1)}

def hemiV (X : Type 0) [TopologicalSpace X] (d : ℕ) : Set (TopCat.of (X × Sphere (d + 1))) :=
  {p | p.2 ≠ southPole (d + 1)}

lemma isOpen_hemiU (X : Type 0) [TopologicalSpace X] (d : ℕ) : IsOpen (hemiU X d) :=
  isOpen_ne.preimage continuous_snd

lemma isOpen_hemiV (X : Type 0) [TopologicalSpace X] (d : ℕ) : IsOpen (hemiV X d) :=
  isOpen_ne.preimage continuous_snd

lemma hemi_cover (X : Type 0) [TopologicalSpace X] (d : ℕ) :
    hemiU X d ∪ hemiV X d = Set.univ := by
  ext ⟨x, y⟩
  simp only [Set.mem_union, hemiU, hemiV, Set.mem_univ, iff_true]
  by_cases h : y = northPole (d + 1)
  · right; change y ≠ southPole (d + 1); rw [h]; exact northPole_ne_southPole (d + 1)
  · left; exact h

private lemma linear_combo_ne_zero {d : ℕ} {y p : Sphere (d + 1)} (hanti : y.1 ≠ -p.1)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (1 - t) • p.1 + t • y.1 ≠ 0 := by
  intro h0
  have h1 : t • y.1 = (1 - t) • (-p.1) := by
    rw [smul_neg]
    exact eq_neg_of_add_eq_zero_right h0
  have hn := congrArg norm h1
  rw [norm_smul, norm_smul, norm_neg, sphere_norm_eq_one y, sphere_norm_eq_one p,
    Real.norm_of_nonneg ht0, Real.norm_of_nonneg (by linarith), mul_one, mul_one] at hn
  have ht_half : t = 1 / 2 := by linarith
  rw [ht_half, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at h1
  exact hanti (smul_right_injective _ (by norm_num : (1 / 2 : ℝ) ≠ 0) h1)

private lemma normalize_combo_ne_anti {d : ℕ} {y p : Sphere (d + 1)} (hanti : y.1 ≠ -p.1)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ‖(1 - t) • p.1 + t • y.1‖⁻¹ • ((1 - t) • p.1 + t • y.1) ≠ -p.1 := by
  set v := (1 - t) • p.1 + t • y.1
  have hv_ne : v ≠ 0 := linear_combo_ne_zero hanti ht0 ht1
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
  intro h
  have h1 : v = ‖v‖ • (-p.1) := by
    have := congrArg (fun u => ‖v‖ • u) h
    rw [smul_smul, mul_inv_cancel₀ hv_pos.ne', one_smul] at this
    exact this
  have h2 : t • y.1 = (‖v‖ + (1 - t)) • (-p.1) := by
    have hv_def : (1 - t) • p.1 + t • y.1 = ‖v‖ • (-p.1) := h1
    calc
      t • y.1 = ‖v‖ • (-p.1) - (1 - t) • p.1 := eq_sub_of_add_eq' hv_def
      _ = ‖v‖ • (-p.1) + (1 - t) • (-p.1) := by rw [smul_neg (1 - t) p.1, sub_eq_add_neg]
      _ = (‖v‖ + (1 - t)) • (-p.1) := (add_smul _ _ _).symm
  have hn := congrArg norm h2
  rw [norm_smul, norm_smul, norm_neg, sphere_norm_eq_one y, sphere_norm_eq_one p,
    Real.norm_of_nonneg ht0, Real.norm_of_nonneg (by linarith), mul_one, mul_one] at hn
  have ht_pos : 0 < t := by linarith
  have h3 : t • y.1 = t • (-p.1) := by rw [h2, ← hn]
  exact hanti (smul_right_injective _ ht_pos.ne' h3)

def hemiU_proj (X : Type 0) [TopologicalSpace X] (d : ℕ) :
    TopCat.of (hemiU X d) ⟶ TopCat.of X :=
  TopCat.ofHom ⟨fun p => p.1.1, continuous_fst.comp continuous_subtype_val⟩

def hemiU_sec (X : Type 0) [TopologicalSpace X] (d : ℕ) :
    TopCat.of X ⟶ TopCat.of (hemiU X d) :=
  TopCat.ofHom ⟨fun x => ⟨(x, southPole (d + 1)), (northPole_ne_southPole (d + 1)).symm⟩,
    Continuous.subtype_mk (continuous_id.prodMk continuous_const) _⟩

def hemiU_homotopy (X : Type 0) [TopologicalSpace X] (d : ℕ) :
    TopCat.Homotopy (hemiU_proj X d ≫ hemiU_sec X d) (𝟙 (TopCat.of (hemiU X d))) := by
  let S := southPole (d + 1)
  have hSN : -(S.1) = (northPole (d + 1)).1 := neg_neg _
  let vFun : unitInterval × hemiU X d → EuclideanSpace ℝ (Fin (d + 2)) :=
    fun q => (1 - (q.1 : ℝ)) • S.1 + (q.1 : ℝ) • q.2.1.2.1
  have hv_ne : ∀ q : unitInterval × hemiU X d, vFun q ≠ 0 := fun q =>
    linear_combo_ne_zero (fun h => q.2.2 (Subtype.ext (h.trans hSN))) q.1.2.1 q.1.2.2
  have hv_cont : Continuous vFun := by
    have ht : Continuous (fun q : unitInterval × hemiU X d => (q.1 : ℝ)) :=
      continuous_subtype_val.comp continuous_fst
    have hy : Continuous (fun q : unitInterval × hemiU X d => q.2.1.2.1) :=
      continuous_subtype_val.comp (continuous_snd.comp (continuous_subtype_val.comp continuous_snd))
    exact ((continuous_const.sub ht).smul continuous_const).add (ht.smul hy)
  let nFun : unitInterval × hemiU X d → EuclideanSpace ℝ (Fin (d + 2)) :=
    fun q => ‖vFun q‖⁻¹ • vFun q
  have hn_cont : Continuous nFun :=
    (hv_cont.norm.inv₀ (fun q => norm_ne_zero_iff.mpr (hv_ne q))).smul hv_cont
  have hn_mem : ∀ q, nFun q ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1 := fun q => by
    rw [mem_sphere_zero_iff_norm]
    dsimp only [nFun]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hv_ne q))]
  have hn_neN : ∀ q, (⟨nFun q, hn_mem q⟩ : Sphere (d + 1)) ≠ northPole (d + 1) := fun q h =>
    normalize_combo_ne_anti (fun he => q.2.2 (Subtype.ext (he.trans hSN))) q.1.2.1 q.1.2.2
      ((congrArg Subtype.val h).trans hSN.symm)
  exact
    { toFun := fun q => ⟨(q.2.1.1, ⟨nFun q, hn_mem q⟩), hn_neN q⟩
      continuous_toFun := Continuous.subtype_mk
        ((continuous_fst.comp (continuous_subtype_val.comp continuous_snd)).prodMk
          (Continuous.subtype_mk hn_cont hn_mem)) hn_neN
      map_zero_left := fun p => by
        apply Subtype.ext
        apply Prod.ext
        · rfl
        · apply Subtype.ext
          change ‖(1 - (0 : ℝ)) • S.1 + (0 : ℝ) • p.1.2.1‖⁻¹ •
            ((1 - (0 : ℝ)) • S.1 + (0 : ℝ) • p.1.2.1) = S.1
          simp [sphere_norm_eq_one S]
      map_one_left := fun p => by
        apply Subtype.ext
        apply Prod.ext
        · rfl
        · apply Subtype.ext
          change ‖(1 - (1 : ℝ)) • S.1 + (1 : ℝ) • p.1.2.1‖⁻¹ •
            ((1 - (1 : ℝ)) • S.1 + (1 : ℝ) • p.1.2.1) = p.1.2.1
          simp [sphere_norm_eq_one p.1.2] }

def hemiU_HEquiv (k : ℕ) (X : Type 0) [TopologicalSpace X] (d : ℕ) :
    ↥(H k (TopCat.of (hemiU X d))) ≃ₗ[ℚ] ↥(H k (TopCat.of X)) :=
  HEquiv_of_homotopyEquiv k (hemiU_proj X d) (hemiU_sec X d)
    (hemiU_homotopy X d) (TopCat.Homotopy.refl _)

def hemiV_proj (X : Type 0) [TopologicalSpace X] (d : ℕ) :
    TopCat.of (hemiV X d) ⟶ TopCat.of X :=
  TopCat.ofHom ⟨fun p => p.1.1, continuous_fst.comp continuous_subtype_val⟩

def hemiV_sec (X : Type 0) [TopologicalSpace X] (d : ℕ) :
    TopCat.of X ⟶ TopCat.of (hemiV X d) :=
  TopCat.ofHom ⟨fun x => ⟨(x, northPole (d + 1)), northPole_ne_southPole (d + 1)⟩,
    Continuous.subtype_mk (continuous_id.prodMk continuous_const) _⟩

def hemiV_homotopy (X : Type 0) [TopologicalSpace X] (d : ℕ) :
    TopCat.Homotopy (hemiV_proj X d ≫ hemiV_sec X d) (𝟙 (TopCat.of (hemiV X d))) := by
  let N := northPole (d + 1)
  have hNS : -(N.1) = (southPole (d + 1)).1 := rfl
  let vFun : unitInterval × hemiV X d → EuclideanSpace ℝ (Fin (d + 2)) :=
    fun q => (1 - (q.1 : ℝ)) • N.1 + (q.1 : ℝ) • q.2.1.2.1
  have hv_ne : ∀ q : unitInterval × hemiV X d, vFun q ≠ 0 := fun q =>
    linear_combo_ne_zero (fun h => q.2.2 (Subtype.ext (h.trans hNS))) q.1.2.1 q.1.2.2
  have hv_cont : Continuous vFun := by
    have ht : Continuous (fun q : unitInterval × hemiV X d => (q.1 : ℝ)) :=
      continuous_subtype_val.comp continuous_fst
    have hy : Continuous (fun q : unitInterval × hemiV X d => q.2.1.2.1) :=
      continuous_subtype_val.comp (continuous_snd.comp (continuous_subtype_val.comp continuous_snd))
    exact ((continuous_const.sub ht).smul continuous_const).add (ht.smul hy)
  let nFun : unitInterval × hemiV X d → EuclideanSpace ℝ (Fin (d + 2)) :=
    fun q => ‖vFun q‖⁻¹ • vFun q
  have hn_cont : Continuous nFun :=
    (hv_cont.norm.inv₀ (fun q => norm_ne_zero_iff.mpr (hv_ne q))).smul hv_cont
  have hn_mem : ∀ q, nFun q ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1 := fun q => by
    rw [mem_sphere_zero_iff_norm]
    dsimp only [nFun]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hv_ne q))]
  have hn_neS : ∀ q, (⟨nFun q, hn_mem q⟩ : Sphere (d + 1)) ≠ southPole (d + 1) := fun q h =>
    normalize_combo_ne_anti (fun he => q.2.2 (Subtype.ext (he.trans hNS))) q.1.2.1 q.1.2.2
      ((congrArg Subtype.val h).trans hNS.symm)
  exact
    { toFun := fun q => ⟨(q.2.1.1, ⟨nFun q, hn_mem q⟩), hn_neS q⟩
      continuous_toFun := Continuous.subtype_mk
        ((continuous_fst.comp (continuous_subtype_val.comp continuous_snd)).prodMk
          (Continuous.subtype_mk hn_cont hn_mem)) hn_neS
      map_zero_left := fun p => by
        apply Subtype.ext
        apply Prod.ext
        · rfl
        · apply Subtype.ext
          change ‖(1 - (0 : ℝ)) • N.1 + (0 : ℝ) • p.1.2.1‖⁻¹ •
            ((1 - (0 : ℝ)) • N.1 + (0 : ℝ) • p.1.2.1) = N.1
          simp [sphere_norm_eq_one N]
      map_one_left := fun p => by
        apply Subtype.ext
        apply Prod.ext
        · rfl
        · apply Subtype.ext
          change ‖(1 - (1 : ℝ)) • N.1 + (1 : ℝ) • p.1.2.1‖⁻¹ •
            ((1 - (1 : ℝ)) • N.1 + (1 : ℝ) • p.1.2.1) = p.1.2.1
          simp [sphere_norm_eq_one p.1.2] }

def hemiV_HEquiv (k : ℕ) (X : Type 0) [TopologicalSpace X] (d : ℕ) :
    ↥(H k (TopCat.of (hemiV X d))) ≃ₗ[ℚ] ↥(H k (TopCat.of X)) :=
  HEquiv_of_homotopyEquiv k (hemiV_proj X d) (hemiV_sec X d)
    (hemiV_homotopy X d) (TopCat.Homotopy.refl _)

/-! ### 4. Homotopy equivalence `hemiU ∩ hemiV ≃ X × Sphere d` -/

def initVec {d : ℕ} (v : EuclideanSpace ℝ (Fin (d + 2))) : EuclideanSpace ℝ (Fin (d + 1)) :=
  WithLp.toLp 2 (fun i : Fin (d + 1) => v i.castSucc)

lemma continuous_initVec (d : ℕ) : Continuous (@initVec d) := by
  unfold initVec
  refine (PiLp.continuous_toLp 2 (fun _ : Fin (d + 1) => ℝ)).comp ?_
  exact continuous_pi fun i => PiLp.continuous_apply 2 (fun _ : Fin (d + 2) => ℝ) i.castSucc

lemma initVec_ne_zero_of_ne_poles {d : ℕ} {y : Sphere (d + 1)}
    (hN : y ≠ northPole (d + 1)) (hS : y ≠ southPole (d + 1)) :
    initVec y.1 ≠ 0 := by
  intro h0
  have hcoord : ∀ i : Fin (d + 1), y.1 i.castSucc = 0 := fun i =>
    congrArg (fun u : EuclideanSpace ℝ (Fin (d + 1)) => u i) h0
  have hsq : ‖y.1‖ ^ 2 = 1 := by rw [sphere_norm_eq_one y]; norm_num
  rw [norm_sq_euclidean, Fin.sum_univ_castSucc] at hsq
  have hsum0 : (∑ i : Fin (d + 1), (y.1 i.castSucc) ^ 2) = 0 :=
    Finset.sum_eq_zero fun i _ => by rw [hcoord i]; norm_num
  rw [hsum0, zero_add] at hsq
  have hfac : (y.1 (Fin.last (d + 1)) - 1) * (y.1 (Fin.last (d + 1)) + 1) = 0 := by linarith
  rcases mul_eq_zero.mp hfac with h1 | h2
  · apply hN
    apply Subtype.ext
    ext j
    refine Fin.lastCases ?_ ?_ j
    · simp only [northPole, basePointVec, WithLp.ofLp_toLp, ↓reduceIte]; linarith
    · intro i
      rw [hcoord i]
      simp only [northPole, basePointVec, WithLp.ofLp_toLp, Fin.castSucc_ne_last, ↓reduceIte]
  · apply hS
    apply Subtype.ext
    ext j
    refine Fin.lastCases ?_ ?_ j
    · simp only [southPole, basePointVec, PiLp.neg_apply, ↓reduceIte]; linarith
    · intro i
      rw [hcoord i]
      simp only [southPole, basePointVec, PiLp.neg_apply, Fin.castSucc_ne_last,
        ↓reduceIte, neg_zero]

def snocVec {d : ℕ} (u : EuclideanSpace ℝ (Fin (d + 1))) (r : ℝ) :
    EuclideanSpace ℝ (Fin (d + 2)) :=
  WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) (fun i : Fin (d + 1) => u i) r)

lemma continuous_snocVec (d : ℕ) :
    Continuous (fun p : EuclideanSpace ℝ (Fin (d + 1)) × ℝ => snocVec p.1 p.2) := by
  unfold snocVec
  refine (PiLp.continuous_toLp 2 (fun _ : Fin (d + 2) => ℝ)).comp ?_
  refine continuous_pi fun j => ?_
  refine Fin.lastCases ?_ ?_ j
  · simp only [Fin.snoc_last]; exact continuous_snd
  · intro i
    simp only [Fin.snoc_castSucc]
    exact (PiLp.continuous_apply 2 (fun _ : Fin (d + 1) => ℝ) i).comp continuous_fst

lemma norm_sq_snocVec {d : ℕ} (u : EuclideanSpace ℝ (Fin (d + 1))) (r : ℝ) :
    ‖snocVec u r‖ ^ 2 = ‖u‖ ^ 2 + r ^ 2 := by
  rw [norm_sq_euclidean, norm_sq_euclidean, Fin.sum_univ_castSucc]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    change (Fin.snoc (α := fun _ => ℝ) (fun k => u k) r i.castSucc) ^ 2 = (u i) ^ 2
    rw [Fin.snoc_castSucc]
  · change (Fin.snoc (α := fun _ => ℝ) (fun k => u k) r (Fin.last (d + 1))) ^ 2 = r ^ 2
    rw [Fin.snoc_last]

lemma initVec_snocVec {d : ℕ} (u : EuclideanSpace ℝ (Fin (d + 1))) (r : ℝ) :
    initVec (snocVec u r) = u := by
  ext i
  change Fin.snoc (α := fun _ => ℝ) (fun k => u k) r i.castSucc = u i
  rw [Fin.snoc_castSucc]

def hemiInter_ret (X : Type 0) [TopologicalSpace X] (d : ℕ) :
    TopCat.of (hemiU X d ∩ hemiV X d : Set (TopCat.of (X × Sphere (d + 1)))) ⟶ TopCat.of (X × Sphere d) := by
  let g : ↥(hemiU X d ∩ hemiV X d : Set (TopCat.of (X × Sphere (d + 1)))) → EuclideanSpace ℝ (Fin (d + 1)) :=
    fun p => initVec p.1.2.1
  have hg_cont : Continuous g :=
    (continuous_initVec d).comp (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val))
  have hg_ne : ∀ p, g p ≠ 0 := fun p => initVec_ne_zero_of_ne_poles p.2.1 p.2.2
  let ng : ↥(hemiU X d ∩ hemiV X d : Set (TopCat.of (X × Sphere (d + 1)))) → EuclideanSpace ℝ (Fin (d + 1)) :=
    fun p => ‖g p‖⁻¹ • g p
  have hng_cont : Continuous ng :=
    (hg_cont.norm.inv₀ (fun p => norm_ne_zero_iff.mpr (hg_ne p))).smul hg_cont
  have hng_mem : ∀ p, ng p ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 := fun p => by
    rw [mem_sphere_zero_iff_norm]
    dsimp only [ng]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hg_ne p))]
  exact TopCat.ofHom
    ⟨fun p => (p.1.1, ⟨ng p, hng_mem p⟩),
     (continuous_fst.comp continuous_subtype_val).prodMk (Continuous.subtype_mk hng_cont hng_mem)⟩

def hemiInter_incl (X : Type 0) [TopologicalSpace X] (d : ℕ) :
    TopCat.of (X × Sphere d) ⟶ TopCat.of (hemiU X d ∩ hemiV X d : Set (TopCat.of (X × Sphere (d + 1)))) := by
  have hmem : ∀ z : Sphere d, snocVec z.1 0 ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1 :=
    fun z => by
      rw [mem_sphere_zero_iff_norm]
      have hsq : ‖snocVec z.1 0‖ ^ 2 = 1 := by
        rw [norm_sq_snocVec, sphere_norm_eq_one z]; norm_num
      have hnn : 0 ≤ ‖snocVec z.1 0‖ := norm_nonneg _
      nlinarith
  have hUV : ∀ p : X × Sphere d,
      (p.1, ⟨snocVec p.2.1 0, hmem p.2⟩) ∈ (hemiU X d ∩ hemiV X d : Set (TopCat.of (X × Sphere (d + 1)))) :=
    fun p => by
      refine ⟨?_, ?_⟩
      · intro h
        have hlast := congrArg (fun s : Sphere (d + 1) => s.1 (Fin.last (d + 1))) h
        simp only [snocVec, northPole, basePointVec, WithLp.ofLp_toLp, Fin.snoc_last, ↓reduceIte] at hlast
        linarith
      · intro h
        have hlast := congrArg (fun s : Sphere (d + 1) => s.1 (Fin.last (d + 1))) h
        simp only [snocVec, southPole, basePointVec, PiLp.neg_apply, WithLp.ofLp_toLp,
          Fin.snoc_last, ↓reduceIte] at hlast
        linarith
  exact TopCat.ofHom
    ⟨fun p => ⟨(p.1, ⟨snocVec p.2.1 0, hmem p.2⟩), hUV p⟩,
     Continuous.subtype_mk
       (continuous_fst.prodMk
         (Continuous.subtype_mk
           ((continuous_snocVec d).comp
             ((continuous_subtype_val.comp continuous_snd).prodMk continuous_const)) (fun p => hmem p.2))) hUV⟩

lemma hemiInter_incl_comp_ret (X : Type 0) [TopologicalSpace X] (d : ℕ) :
    hemiInter_incl X d ≫ hemiInter_ret X d = 𝟙 (TopCat.of (X × Sphere d)) := by
  apply ConcreteCategory.hom_ext
  rintro ⟨x, z⟩
  apply Prod.ext
  · rfl
  · apply Subtype.ext
    change ‖initVec (snocVec z.1 0)‖⁻¹ • initVec (snocVec z.1 0) = z.1
    rw [initVec_snocVec, sphere_norm_eq_one z]
    simp

def hemiInter_homotopy (X : Type 0) [TopologicalSpace X] (d : ℕ) :
    TopCat.Homotopy (hemiInter_ret X d ≫ hemiInter_incl X d)
      (𝟙 (TopCat.of (hemiU X d ∩ hemiV X d : Set (TopCat.of (X × Sphere (d + 1)))))) := by
  let wFun : unitInterval × ↥(hemiU X d ∩ hemiV X d : Set (TopCat.of (X × Sphere (d + 1)))) →
      EuclideanSpace ℝ (Fin (d + 2)) :=
    fun q => snocVec (initVec q.2.1.2.1) ((q.1 : ℝ) * q.2.1.2.1 (Fin.last (d + 1)))
  have hw_cont : Continuous wFun := by
    have ht : Continuous (fun q : unitInterval × ↥(hemiU X d ∩ hemiV X d : Set (TopCat.of (X × Sphere (d + 1)))) =>
        (q.1 : ℝ)) := continuous_subtype_val.comp continuous_fst
    have hy : Continuous (fun q : unitInterval × ↥(hemiU X d ∩ hemiV X d : Set (TopCat.of (X × Sphere (d + 1)))) =>
        q.2.1.2.1) :=
      continuous_subtype_val.comp (continuous_snd.comp (continuous_subtype_val.comp continuous_snd))
    have hlast : Continuous (fun q : unitInterval × ↥(hemiU X d ∩ hemiV X d : Set (TopCat.of (X × Sphere (d + 1)))) =>
        q.2.1.2.1 (Fin.last (d + 1))) :=
      (PiLp.continuous_apply 2 (fun _ : Fin (d + 2) => ℝ) (Fin.last (d + 1))).comp hy
    exact (continuous_snocVec d).comp (((continuous_initVec d).comp hy).prodMk (ht.mul hlast))
  have hw_init_ne : ∀ q, initVec (wFun q) ≠ 0 := fun q => by
    dsimp only [wFun]
    rw [initVec_snocVec]
    exact initVec_ne_zero_of_ne_poles q.2.2.1 q.2.2.2
  have hw_ne : ∀ q, wFun q ≠ 0 := fun q h0 => by
    apply hw_init_ne q
    rw [h0]
    ext i; rfl
  let nw : unitInterval × ↥(hemiU X d ∩ hemiV X d : Set (TopCat.of (X × Sphere (d + 1)))) →
      EuclideanSpace ℝ (Fin (d + 2)) :=
    fun q => ‖wFun q‖⁻¹ • wFun q
  have hnw_cont : Continuous nw :=
    (hw_cont.norm.inv₀ (fun q => norm_ne_zero_iff.mpr (hw_ne q))).smul hw_cont
  have hnw_mem : ∀ q, nw q ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1 := fun q => by
    rw [mem_sphere_zero_iff_norm]
    dsimp only [nw]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hw_ne q))]
  have hnw_UV : ∀ q,
      (q.2.1.1, ⟨nw q, hnw_mem q⟩) ∈ (hemiU X d ∩ hemiV X d : Set (TopCat.of (X × Sphere (d + 1)))) := fun q => by
    have hinit_ne : initVec (nw q) ≠ 0 := by
      intro h0
      apply hw_init_ne q
      ext i
      have hi := congrArg (fun u : EuclideanSpace ℝ (Fin (d + 1)) => u i) h0
      change ‖wFun q‖⁻¹ * (wFun q i.castSucc) = 0 at hi
      have hinv : ‖wFun q‖⁻¹ ≠ 0 := inv_ne_zero (norm_ne_zero_iff.mpr (hw_ne q))
      exact (mul_eq_zero.mp hi).resolve_left hinv
    refine ⟨?_, ?_⟩
    · intro h
      apply hinit_ne
      have hv : nw q = (northPole (d + 1)).1 := congrArg Subtype.val h
      rw [hv]
      ext i
      simp only [initVec, northPole, basePointVec, WithLp.ofLp_toLp, Fin.castSucc_ne_last, ↓reduceIte]
      rfl
    · intro h
      apply hinit_ne
      have hv : nw q = (southPole (d + 1)).1 := congrArg Subtype.val h
      rw [hv]
      ext i
      simp only [initVec, southPole, basePointVec, PiLp.neg_apply, WithLp.ofLp_toLp,
        Fin.castSucc_ne_last, ↓reduceIte, neg_zero]
      rfl
  exact
    { toFun := fun q => ⟨(q.2.1.1, ⟨nw q, hnw_mem q⟩), hnw_UV q⟩
      continuous_toFun := Continuous.subtype_mk
        ((continuous_fst.comp (continuous_subtype_val.comp continuous_snd)).prodMk
          (Continuous.subtype_mk hnw_cont hnw_mem)) hnw_UV
      map_zero_left := fun p => by
        apply Subtype.ext
        apply Prod.ext
        · rfl
        · apply Subtype.ext
          have hsn0 : wFun (0, p) = snocVec (initVec p.1.2.1) 0 := by
            dsimp only [wFun]; simp
          have hnorm0 : ‖wFun (0, p)‖ = ‖initVec p.1.2.1‖ := by
            rw [hsn0]
            have hsq : ‖snocVec (initVec p.1.2.1) 0‖ ^ 2 = ‖initVec p.1.2.1‖ ^ 2 := by
              rw [norm_sq_snocVec]; norm_num
            have h1 : 0 ≤ ‖snocVec (initVec p.1.2.1) 0‖ := norm_nonneg _
            have h2 : 0 ≤ ‖initVec p.1.2.1‖ := norm_nonneg _
            nlinarith
          ext j
          change ‖wFun (0, p)‖⁻¹ * (wFun (0, p) j) =
            Fin.snoc (α := fun _ => ℝ) (fun i => (‖initVec p.1.2.1‖⁻¹ • initVec p.1.2.1) i) 0 j
          rw [hnorm0, hsn0]
          refine Fin.lastCases ?_ ?_ j
          · simp only [snocVec, WithLp.ofLp_toLp, Fin.snoc_last, mul_zero]
          · intro i
            simp only [snocVec, WithLp.ofLp_toLp, Fin.snoc_castSucc, PiLp.smul_apply, smul_eq_mul]
      map_one_left := fun p => by
        apply Subtype.ext
        apply Prod.ext
        · rfl
        · apply Subtype.ext
          have hw1 : wFun (1, p) = p.1.2.1 := by
            ext j
            refine Fin.lastCases ?_ ?_ j
            · simp only [wFun, snocVec, WithLp.ofLp_toLp, Fin.snoc_last, Set.Icc.coe_one, one_mul]
            · intro i
              simp only [wFun, snocVec, initVec, WithLp.ofLp_toLp, Fin.snoc_castSucc]
          change ‖wFun (1, p)‖⁻¹ • wFun (1, p) = p.1.2.1
          rw [hw1, sphere_norm_eq_one p.1.2]
          simp }

def hemiInter_HEquiv (k : ℕ) (X : Type 0) [TopologicalSpace X] (d : ℕ) :
    ↥(H k (TopCat.of (hemiU X d ∩ hemiV X d : Set (TopCat.of (X × Sphere (d + 1)))))) ≃ₗ[ℚ]
      ↥(H k (TopCat.of (X × Sphere d))) :=
  HEquiv_of_homotopyEquiv k (hemiInter_ret X d) (hemiInter_incl X d)
    (hemiInter_homotopy X d)
    ((TopCat.Homotopy.refl _).cast (congrArg TopCat.Hom.hom (hemiInter_incl_comp_ret X d).symm) rfl)

/-! ### 5. Inductive suspension isomorphism on `RedK` via Mayer–Vietoris -/

private lemma mvBeta_ker_eq_zero_of_proj_zero (i : ℕ) (X : Type 0) [TopologicalSpace X] (d : ℕ)
    (p : ↥(H i (TopCat.of (hemiU X d))) × ↥(H i (TopCat.of (hemiV X d))))
    (hp : (Hmap i (sphereProj X (d + 1))).hom (mvBeta (hemiU X d) (hemiV X d) i p) = 0) :
    mvBeta (hemiU X d) (hemiV X d) i p = 0 := by
  let U := hemiU X d
  let V := hemiV X d
  let eU := hemiU_HEquiv i X d
  let eV := hemiV_HEquiv i X d
  let eI := hemiInter_HEquiv i X d
  have hprojU : ∀ u, (Hmap i (sphereProj X (d + 1))).hom ((Hmap i (inclSubtype U)).hom u) = eU u :=
    fun u => by
      have hm : Hmap i (inclSubtype U) ≫ Hmap i (sphereProj X (d + 1)) = Hmap i (hemiU_proj X d) := by
        rw [← Hmap_comp]; rfl
      exact congrArg (fun g : H i (TopCat.of U) ⟶ H i (TopCat.of X) => g.hom u) hm
  have hprojV : ∀ v, (Hmap i (sphereProj X (d + 1))).hom ((Hmap i (inclSubtype V)).hom v) = eV v :=
    fun v => by
      have hm : Hmap i (inclSubtype V) ≫ Hmap i (sphereProj X (d + 1)) = Hmap i (hemiV_proj X d) := by
        rw [← Hmap_comp]; rfl
      exact congrArg (fun g : H i (TopCat.of V) ⟶ H i (TopCat.of X) => g.hom v) hm
  have hsqU : ∀ w, eU ((Hmap i (inclInterLeft U V)).hom w) =
      (Hmap i (sphereProj X d)).hom (eI w) := fun w => by
    have hm : Hmap i (inclInterLeft U V) ≫ Hmap i (hemiU_proj X d) =
        Hmap i (hemiInter_ret X d) ≫ Hmap i (sphereProj X d) := by
      rw [← Hmap_comp, ← Hmap_comp]; rfl
    exact congrArg (fun g : H i (TopCat.of (U ∩ V : Set _)) ⟶ H i (TopCat.of X) => g.hom w) hm
  have hsqV : ∀ w, eV ((Hmap i (inclInterRight U V)).hom w) =
      (Hmap i (sphereProj X d)).hom (eI w) := fun w => by
    have hm : Hmap i (inclInterRight U V) ≫ Hmap i (hemiV_proj X d) =
        Hmap i (hemiInter_ret X d) ≫ Hmap i (sphereProj X d) := by
      rw [← Hmap_comp, ← Hmap_comp]; rfl
    exact congrArg (fun g : H i (TopCat.of (U ∩ V : Set _)) ⟶ H i (TopCat.of X) => g.hom w) hm
  rw [mvBeta_apply, map_add, hprojU, hprojV] at hp
  let a : ↥(H i (TopCat.of X)) := eU p.1
  let w : ↥(H i (TopCat.of (U ∩ V : Set _))) := eI.symm ((Hmap i (sphereSec X d)).hom a)
  have hp_sec : (Hmap i (sphereProj X d)).hom ((Hmap i (sphereSec X d)).hom a) = a := by
    have hm : Hmap i (sphereSec X d) ≫ Hmap i (sphereProj X d) = 𝟙 (H i (TopCat.of X)) := by
      rw [← Hmap_comp, sphereSec_comp_proj, Hmap_id]
    exact congrArg (fun g : H i (TopCat.of X) ⟶ H i (TopCat.of X) => g.hom a) hm
  have hα : mvAlpha U V i w = p := by
    rw [mvAlpha_apply]
    apply Prod.ext
    · apply eU.injective
      rw [hsqU, eI.apply_symm_apply, hp_sec]
    · apply eV.injective
      rw [map_neg, hsqV, eI.apply_symm_apply, hp_sec]
      exact (eq_neg_of_add_eq_zero_right hp).symm
  rw [← hα]
  exact mvBeta_mvAlpha U V i w

lemma RedK_zero_succ_subsingleton (X : Type 0) [TopologicalSpace X] (d : ℕ) :
    Subsingleton (RedK 0 X (d + 1)) := by
  refine ⟨fun a b => ?_⟩
  have hzero : ∀ z : RedK 0 X (d + 1), z = 0 := fun ⟨z, hz⟩ => by
    apply Subtype.ext
    rcases mvBeta_zero_surjective (isOpen_hemiU X d) (isOpen_hemiV X d) (hemi_cover X d) z with
      ⟨p, rfl⟩
    exact mvBeta_ker_eq_zero_of_proj_zero 0 X d p hz
  exact (hzero a).trans (hzero b).symm

def RedK_succ_equiv (k : ℕ) (X : Type 0) [TopologicalSpace X] (d : ℕ) :
    RedK (k + 1) X (d + 1) ≃ₗ[ℚ] RedK k X d := by
  let U := hemiU X d
  let V := hemiV X d
  have hU : IsOpen U := isOpen_hemiU X d
  have hV : IsOpen V := isOpen_hemiV X d
  have hcov : U ∪ V = Set.univ := hemi_cover X d
  let eU := hemiU_HEquiv k X d
  let eV := hemiV_HEquiv k X d
  let eI := hemiInter_HEquiv k X d
  have hsqU : ∀ w, eU ((Hmap k (inclInterLeft U V)).hom w) =
      (Hmap k (sphereProj X d)).hom (eI w) := fun w => by
    have hm : Hmap k (inclInterLeft U V) ≫ Hmap k (hemiU_proj X d) =
        Hmap k (hemiInter_ret X d) ≫ Hmap k (sphereProj X d) := by
      rw [← Hmap_comp, ← Hmap_comp]; rfl
    exact congrArg (fun g : H k (TopCat.of (U ∩ V : Set _)) ⟶ H k (TopCat.of X) => g.hom w) hm
  have hsqV : ∀ w, eV ((Hmap k (inclInterRight U V)).hom w) =
      (Hmap k (sphereProj X d)).hom (eI w) := fun w => by
    have hm : Hmap k (inclInterRight U V) ≫ Hmap k (hemiV_proj X d) =
        Hmap k (hemiInter_ret X d) ≫ Hmap k (sphereProj X d) := by
      rw [← Hmap_comp, ← Hmap_comp]; rfl
    exact congrArg (fun g : H k (TopCat.of (U ∩ V : Set _)) ⟶ H k (TopCat.of X) => g.hom w) hm
  let Φ : RedK (k + 1) X (d + 1) →ₗ[ℚ] RedK k X d :=
    { toFun := fun z => ⟨eI (mvDelta hU hV hcov k z.1), by
        change (Hmap k (sphereProj X d)).hom (eI (mvDelta hU hV hcov k z.1)) = 0
        rw [← hsqU]
        have h0 : mvAlpha U V k (mvDelta hU hV hcov k z.1) = 0 :=
          mvAlpha_mvDelta hU hV hcov k z.1
        have hfst : (Hmap k (inclInterLeft U V)).hom (mvDelta hU hV hcov k z.1) = 0 :=
          congrArg Prod.fst h0
        rw [hfst, map_zero]⟩
      map_add' := fun z₁ z₂ => by apply Subtype.ext; simp
      map_smul' := fun r z => by apply Subtype.ext; simp }
  have hΦ_bij : Function.Bijective Φ := by
    constructor
    · intro z₁ z₂ hz
      have hd0 : mvDelta hU hV hcov k (z₁.1 - z₂.1) = 0 := by
        apply eI.injective
        rw [map_zero, map_sub, map_sub]
        exact sub_eq_zero.mpr (congrArg Subtype.val hz)
      rcases exists_mvBeta_of_mvDelta_eq_zero hU hV hcov k (z₁.1 - z₂.1) hd0 with ⟨p, hp⟩
      have hproj0 : (Hmap (k + 1) (sphereProj X (d + 1))).hom (mvBeta U V (k + 1) p) = 0 := by
        rw [hp, map_sub, show (Hmap (k + 1) (sphereProj X (d + 1))).hom z₁.1 = 0 from z₁.2,
          show (Hmap (k + 1) (sphereProj X (d + 1))).hom z₂.1 = 0 from z₂.2, sub_self]
      have hβ0 : mvBeta U V (k + 1) p = 0 := mvBeta_ker_eq_zero_of_proj_zero (k + 1) X d p hproj0
      rw [hp] at hβ0
      exact Subtype.ext (sub_eq_zero.mp hβ0)
    · rintro ⟨y, hy⟩
      let w := eI.symm y
      have hα0 : mvAlpha U V k w = 0 := by
        rw [mvAlpha_apply]
        apply Prod.ext
        · dsimp only [Prod.fst_zero]
          apply eU.injective
          rw [map_zero, hsqU, eI.apply_symm_apply]
          exact hy
        · dsimp only [Prod.snd_zero]
          apply eV.injective
          rw [map_zero, map_neg, hsqV, eI.apply_symm_apply,
            show (Hmap k (sphereProj X d)).hom y = 0 from hy, neg_zero]
      rcases exists_mvDelta_of_mvAlpha_eq_zero hU hV hcov k w hα0 with ⟨h, hh⟩
      let u0 : ↥(H (k + 1) (TopCat.of U)) :=
        (Hmap (k + 1) (hemiU_sec X d)).hom ((Hmap (k + 1) (sphereProj X (d + 1))).hom h)
      let z := h - mvBeta U V (k + 1) (u0, 0)
      have hz_ker : (Hmap (k + 1) (sphereProj X (d + 1))).hom z = 0 := by
        dsimp only [z]
        rw [map_sub, mvBeta_apply, map_zero, add_zero]
        have hm : Hmap (k + 1) (hemiU_sec X d) ≫ Hmap (k + 1) (inclSubtype U) ≫
            Hmap (k + 1) (sphereProj X (d + 1)) = 𝟙 (H (k + 1) (TopCat.of X)) := by
          rw [← Hmap_comp, ← Hmap_comp]
          have hcomp : hemiU_sec X d ≫ inclSubtype U ≫ sphereProj X (d + 1) = 𝟙 (TopCat.of X) := rfl
          rw [hcomp, Hmap_id]
        have hev := congrArg (fun g : H (k + 1) (TopCat.of X) ⟶ H (k + 1) (TopCat.of X) =>
          g.hom ((Hmap (k + 1) (sphereProj X (d + 1))).hom h)) hm
        simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_id,
          LinearMap.id_apply] at hev
        rw [hev, sub_self]
      refine ⟨⟨z, hz_ker⟩, ?_⟩
      apply Subtype.ext
      change eI (mvDelta hU hV hcov k (h - mvBeta U V (k + 1) (u0, 0))) = y
      rw [map_sub, mvDelta_mvBeta, sub_zero, hh, eI.apply_symm_apply]
  exact LinearEquiv.ofBijective Φ hΦ_bij

/-! ### 6. Closed-form Betti numbers of `X × Sphere d`, tori, and `Manifold n` -/

private lemma moduleFinite_of_subsingleton {M : Type*} [AddCommGroup M] [Module ℚ M]
    [Subsingleton M] : Module.Finite ℚ M :=
  Module.Finite.of_surjective (0 : ℚ →ₗ[ℚ] M) fun y => ⟨0, Subsingleton.elim _ y⟩

lemma RedK_finite_and_finrank (d : ℕ) :
    ∀ (i : ℕ) (X : Type 0) [TopologicalSpace X],
      (∀ j, Module.Finite ℚ ↥(H j (TopCat.of X))) →
      Module.Finite ℚ (RedK i X d) ∧
      Module.finrank ℚ (RedK i X d) =
        if d ≤ i then Module.finrank ℚ ↥(H (i - d) (TopCat.of X)) else 0 := by
  induction d with
  | zero =>
    intro i X _ hfin
    let e := RedK_zero_equiv i X
    have _ := hfin i
    refine ⟨Module.Finite.equiv e.symm, ?_⟩
    simp [LinearEquiv.finrank_eq e]
  | succ d ih =>
    intro i X _ hfin
    cases i with
    | zero =>
      have _ : Subsingleton (RedK 0 X (d + 1)) := RedK_zero_succ_subsingleton X d
      refine ⟨moduleFinite_of_subsingleton, ?_⟩
      simp [Module.finrank_zero_of_subsingleton]
    | succ k =>
      let e := RedK_succ_equiv k X d
      obtain ⟨hfk, hfrk⟩ := ih k X hfin
      have _ := hfk
      refine ⟨Module.Finite.equiv e.symm, ?_⟩
      rw [LinearEquiv.finrank_eq e, hfrk]
      by_cases hle : d ≤ k
      · have hle' : d + 1 ≤ k + 1 := Nat.succ_le_succ hle
        rw [if_pos hle, if_pos hle', Nat.add_sub_add_right]
      · have hle' : ¬ d + 1 ≤ k + 1 := by omega
        rw [if_neg hle, if_neg hle']

lemma H_prod_sphere_finite_and_finrank (X : Type 0) [TopologicalSpace X]
    (hfin : ∀ j, Module.Finite ℚ ↥(H j (TopCat.of X))) (d i : ℕ) :
    Module.Finite ℚ ↥(H i (TopCat.of (X × Sphere d))) ∧
    Module.finrank ℚ ↥(H i (TopCat.of (X × Sphere d))) =
      Module.finrank ℚ ↥(H i (TopCat.of X)) +
        if d ≤ i then Module.finrank ℚ ↥(H (i - d) (TopCat.of X)) else 0 := by
  obtain ⟨hfk, hfrk⟩ := RedK_finite_and_finrank d i X hfin
  let e := H_prod_sphere_split i X d
  have _ := hfin i
  have _ := hfk
  refine ⟨Module.Finite.equiv e.symm, ?_⟩
  rw [LinearEquiv.finrank_eq e, Module.finrank_prod, hfrk]

lemma H_torus_finite_and_finrank (k : ℕ) :
    ∀ i : ℕ,
      Module.Finite ℚ ↥(H i (TopCat.of (Fin k → Sphere 1))) ∧
      Module.finrank ℚ ↥(H i (TopCat.of (Fin k → Sphere 1))) = k.choose i := by
  induction k with
  | zero =>
    intro i
    let e0 : (Fin 0 → Sphere 1) ≃ₜ PUnit.{1} :=
      { toFun := fun _ => PUnit.unit
        invFun := fun _ j => Fin.elim0 j
        left_inv := fun f => by ext j; exact Fin.elim0 j
        right_inv := fun _ => rfl
        continuous_toFun := continuous_const
        continuous_invFun := continuous_pi fun j => Fin.elim0 j }
    let eh := HEquiv_of_homeomorph i e0
    cases i with
    | zero =>
      let eQ := eh.trans H_punit_zero_equiv
      refine ⟨Module.Finite.equiv eQ.symm, ?_⟩
      rw [LinearEquiv.finrank_eq eQ, Module.finrank_self]
      simp
    | succ m =>
      have _ : Subsingleton ↥(H (m + 1) (TopCat.of PUnit.{1})) := H_punit_succ_subsingleton m
      have _ : Subsingleton ↥(H (m + 1) (TopCat.of (Fin 0 → Sphere 1))) :=
        eh.symm.surjective.subsingleton
      refine ⟨moduleFinite_of_subsingleton, ?_⟩
      rw [Module.finrank_zero_of_subsingleton]
      simp
  | succ k ih =>
    intro i
    let esplit : (Fin (k + 1) → Sphere 1) ≃ₜ (Fin k → Sphere 1) × Sphere 1 :=
      { toFun := fun f => (fun j => f j.castSucc, f (Fin.last k))
        invFun := fun p => Fin.snoc p.1 p.2
        left_inv := fun f => by
          ext j
          refine Fin.lastCases ?_ ?_ j
          · simp [Fin.snoc_last]
          · intro r; simp [Fin.snoc_castSucc]
        right_inv := fun ⟨g, s⟩ => by
          apply Prod.ext
          · ext r; simp [Fin.snoc_castSucc]
          · simp [Fin.snoc_last]
        continuous_toFun :=
          (continuous_pi fun j => continuous_apply j.castSucc).prodMk
            (continuous_apply (Fin.last k))
        continuous_invFun := continuous_pi fun j => by
          refine Fin.lastCases ?_ ?_ j
          · simp only [Fin.snoc_last]; exact continuous_snd
          · intro r; simp only [Fin.snoc_castSucc]
            exact (continuous_apply r).comp continuous_fst }
    let eh := HEquiv_of_homeomorph i esplit
    obtain ⟨hf_prod, hfr_prod⟩ :=
      H_prod_sphere_finite_and_finrank (Fin k → Sphere 1) (fun j => (ih j).1) 1 i
    have _ := hf_prod
    refine ⟨Module.Finite.equiv eh.symm, ?_⟩
    rw [LinearEquiv.finrank_eq eh, hfr_prod, (ih i).2]
    cases i with
    | zero => simp
    | succ m =>
      rw [if_pos (Nat.succ_le_succ (Nat.zero_le m)), Nat.add_sub_cancel, (ih m).2,
        Nat.choose_succ_succ, add_comm]

theorem clause1_betti (n i : ℕ) (_hn : 0 < n) :
    betti n i = coefficient n i := by
  unfold betti coefficient Manifold
  have htor := H_torus_finite_and_finrank (n ^ 4)
  obtain ⟨_, hfr⟩ := H_prod_sphere_finite_and_finrank (Fin (n ^ 4) → Sphere 1)
    (fun j => (htor j).1) (n ^ 3) i
  change Module.finrank ℚ ↥(H i (TopCat.of ((Fin (n ^ 4) → Sphere 1) × Sphere (n ^ 3)))) = _
  rw [hfr, (htor i).2]
  split_ifs with h
  · rw [(htor (i - n ^ 3)).2]
  · rfl

/-!
# Asymptotic Ratio and Non-Gaussian Weak Limit for MO 467223

Proves:
1. Clause 2: `Tendsto (fun n : ℕ => ((n ^ 3 : ℕ) : ℝ) / ((n ^ 4 + 1 : ℕ) : ℝ)) atTop (𝓝 0)`.
2. Exact binomial variance identity `∑_{j=0}^N C(N, j) (2 j - N)^2 = N * 2^N`.
3. Clause 3: weak convergence of the standardized Betti distribution to `(δ_{-1} + δ_1) / 2`.
-/



theorem clause2_ratio :
    Tendsto (fun n : ℕ => ((n ^ 3 : ℕ) : ℝ) / ((n ^ 4 + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
  have hinv : Tendsto (fun n : ℕ => ((n : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  refine squeeze_zero (fun n => by positivity) (fun n => ?_) hinv
  rcases n with _ | n
  · simp
  · have hn_pos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
    have hden_pos : (0 : ℝ) < ((n + 1) ^ 4 + 1 : ℝ) := by positivity
    push_cast
    rw [div_le_iff₀ hden_pos]
    have hmul : (n + 1 : ℝ)⁻¹ * ((n + 1 : ℝ) ^ 4 + 1) = (n + 1 : ℝ) ^ 3 + (n + 1 : ℝ)⁻¹ := by
      field_simp [hn_pos.ne']
    rw [hmul]
    linarith [inv_pos.mpr hn_pos]

private lemma sum_range_choose_real (N : ℕ) :
    (∑ j ∈ Finset.range (N + 1), (N.choose j : ℝ)) = (2 : ℝ) ^ N := by
  have h : (∑ j ∈ Finset.range (N + 1), N.choose j) = 2 ^ N := Nat.sum_range_choose N
  exact_mod_cast h

private lemma sum_choose_succ_shift (N : ℕ) (g : ℕ → ℝ) :
    (∑ j ∈ Finset.range (N + 2), ((N + 1).choose j : ℝ) * g j) =
      (∑ j ∈ Finset.range (N + 1), (N.choose j : ℝ) * g j) +
      (∑ j ∈ Finset.range (N + 1), (N.choose j : ℝ) * g (j + 1)) := by
  rw [Finset.sum_range_succ']
  have h1 : (∑ j ∈ Finset.range (N + 1), ((N + 1).choose (j + 1) : ℝ) * g (j + 1)) =
      (∑ j ∈ Finset.range (N + 1), (N.choose j : ℝ) * g (j + 1)) +
      (∑ j ∈ Finset.range (N + 1), (N.choose (j + 1) : ℝ) * g (j + 1)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Nat.choose_succ_succ]
    push_cast
    ring
  rw [h1]
  have h2 : (∑ j ∈ Finset.range (N + 1), (N.choose j : ℝ) * g j) =
      (∑ j ∈ Finset.range N, (N.choose (j + 1) : ℝ) * g (j + 1)) + (N.choose 0 : ℝ) * g 0 := by
    rw [Finset.sum_range_succ']
  have h3 : (∑ j ∈ Finset.range (N + 1), (N.choose (j + 1) : ℝ) * g (j + 1)) =
      ∑ j ∈ Finset.range N, (N.choose (j + 1) : ℝ) * g (j + 1) := by
    rw [Finset.sum_range_succ, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self N)]
    simp
  rw [h2, h3]
  simp only [Nat.choose_zero_right, Nat.cast_one]
  ring

private lemma binomial_variance (N : ℕ) :
    (∑ j ∈ Finset.range (N + 1), (N.choose j : ℝ) * (2 * (j : ℝ) - (N : ℝ)) ^ 2) =
      (N : ℝ) * (2 : ℝ) ^ N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_choose_succ_shift N (fun j => (2 * (j : ℝ) - ((N + 1 : ℕ) : ℝ)) ^ 2)]
    rw [← Finset.sum_add_distrib]
    have hcomb :
        (∑ j ∈ Finset.range (N + 1),
          ((N.choose j : ℝ) * (2 * (j : ℝ) - ((N + 1 : ℕ) : ℝ)) ^ 2 +
           (N.choose j : ℝ) * (2 * ((j + 1 : ℕ) : ℝ) - ((N + 1 : ℕ) : ℝ)) ^ 2)) =
        2 * (∑ j ∈ Finset.range (N + 1), (N.choose j : ℝ) * (2 * (j : ℝ) - (N : ℝ)) ^ 2) +
        2 * (∑ j ∈ Finset.range (N + 1), (N.choose j : ℝ)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      push_cast
      ring
    rw [hcomb, ih, sum_range_choose_real N]
    push_cast
    ring

private noncomputable def shiftDeg (n : ℕ) (s : ℝ) (j : ℕ) : ℝ :=
  (2 * (j : ℝ) - ((n ^ 4 : ℕ) : ℝ) + s * ((n ^ 3 : ℕ) : ℝ)) /
    Real.sqrt (((n ^ 4 : ℕ) : ℝ) + ((n ^ 3 : ℕ) : ℝ) ^ 2)

private lemma shiftDeg_neg_one (n j : ℕ) :
    shiftDeg n (-1) j = standardizedDegree n j := by
  unfold shiftDeg standardizedDegree
  push_cast
  ring

private lemma shiftDeg_pos_one (n j : ℕ) :
    shiftDeg n 1 j = standardizedDegree n (j + n ^ 3) := by
  unfold shiftDeg standardizedDegree
  push_cast
  ring

private lemma tendsto_binomial_shift_avg (s : ℝ) (hs : s = -1 ∨ s = 1)
    (f : ℝ → ℝ) (hf : Continuous f) (C : ℝ) (hC : ∀ x, |f x| ≤ C) :
    Tendsto (fun n : ℕ =>
      ∑ j ∈ Finset.range (n ^ 4 + 1),
        ((n ^ 4).choose j : ℝ) / (2 : ℝ) ^ (n ^ 4) * f (shiftDeg n s j))
      atTop (𝓝 (f s)) := by
  have hC_nn : 0 ≤ C := le_trans (abs_nonneg (f 0)) (hC 0)
  have habs_s : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hcont := Metric.continuousAt_iff.mp (hf.continuousAt (x := s)) (ε / 2) (half_pos hε)
  rcases hcont with ⟨δ, hδ, hδ_spec⟩
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (max (2 / δ) (16 * C / (δ ^ 2 * ε)) + 1)
  refine ⟨max N₀ 1, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hnN : N₀ ≤ n := le_trans (le_max_left _ _) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_gt1 : (2 / δ : ℝ) < (n : ℝ) := by
    have h1 : (N₀ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnN
    have h2 : max (2 / δ) (16 * C / (δ ^ 2 * ε)) + 1 < (N₀ : ℝ) := hN₀
    linarith [le_max_left (2 / δ) (16 * C / (δ ^ 2 * ε))]
  have hn_gt2 : (16 * C / (δ ^ 2 * ε) : ℝ) < (n : ℝ) := by
    have h1 : (N₀ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnN
    have h2 : max (2 / δ) (16 * C / (δ ^ 2 * ε)) + 1 < (N₀ : ℝ) := hN₀
    linarith [le_max_right (2 / δ) (16 * C / (δ ^ 2 * ε))]
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hn_sq_ge : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
  have hinv_sq_lt : (1 : ℝ) / (n : ℝ) ^ 2 < δ / 2 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
    have h1 : 2 < δ * (n : ℝ) := by
      have := (div_lt_iff₀ hδ).mp hn_gt1
      linarith
    nlinarith
  let D : ℝ := Real.sqrt (((n ^ 4 : ℕ) : ℝ) + ((n ^ 3 : ℕ) : ℝ) ^ 2)
  have hD_ge : (n : ℝ) ^ 3 ≤ D := by
    dsimp only [D]
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ 3)]
    apply Real.sqrt_le_sqrt
    push_cast
    nlinarith [sq_nonneg ((n : ℝ) ^ 2)]
  have hD_le : D ≤ (n : ℝ) ^ 3 + (n : ℝ) := by
    dsimp only [D]
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ 3 + (n : ℝ))]
    apply Real.sqrt_le_sqrt
    push_cast
    nlinarith [sq_nonneg (n : ℝ), sq_nonneg ((n : ℝ) ^ 2)]
  have hD_pos : 0 < D := lt_of_lt_of_le (by positivity) hD_ge
  have hpoint : ∀ j : ℕ,
      |f (shiftDeg n s j) - f s| ≤
        ε / 2 + (2 * C) * (2 * (j : ℝ) - ((n ^ 4 : ℕ) : ℝ)) ^ 2 /
          ((δ / 2) * (n : ℝ) ^ 3) ^ 2 := by
    intro j
    by_cases hgood : |2 * (j : ℝ) - ((n ^ 4 : ℕ) : ℝ)| ≤ (δ / 2) * (n : ℝ) ^ 3
    · have hdist : dist (shiftDeg n s j) s < δ := by
        rw [Real.dist_eq]
        have hrew : shiftDeg n s j - s =
            ((2 * (j : ℝ) - ((n ^ 4 : ℕ) : ℝ)) + s * ((n : ℝ) ^ 3 - D)) / D := by
          unfold shiftDeg
          change ((2 * (j : ℝ) - ((n ^ 4 : ℕ) : ℝ) + s * ((n ^ 3 : ℕ) : ℝ)) / D) - s = _
          push_cast
          field_simp [hD_pos.ne']
          ring
        rw [hrew, abs_div, abs_of_pos hD_pos]
        have hnum : |(2 * (j : ℝ) - ((n ^ 4 : ℕ) : ℝ)) + s * ((n : ℝ) ^ 3 - D)| ≤
            |2 * (j : ℝ) - ((n ^ 4 : ℕ) : ℝ)| + (D - (n : ℝ) ^ 3) := by
          have habs_D : |(n : ℝ) ^ 3 - D| = D - (n : ℝ) ^ 3 := by
            rw [abs_of_nonpos (by linarith)]; ring
          calc
            |(2 * (j : ℝ) - ((n ^ 4 : ℕ) : ℝ)) + s * ((n : ℝ) ^ 3 - D)|
                ≤ |2 * (j : ℝ) - ((n ^ 4 : ℕ) : ℝ)| + |s * ((n : ℝ) ^ 3 - D)| := abs_add_le _ _
            _ = |2 * (j : ℝ) - ((n ^ 4 : ℕ) : ℝ)| + |s| * |(n : ℝ) ^ 3 - D| := by rw [abs_mul]
            _ = |2 * (j : ℝ) - ((n ^ 4 : ℕ) : ℝ)| + (D - (n : ℝ) ^ 3) := by
                rw [habs_s, one_mul, habs_D]
        have h1 : (|2 * (j : ℝ) - ((n ^ 4 : ℕ) : ℝ)| + (D - (n : ℝ) ^ 3)) / D ≤
            ((δ / 2) * (n : ℝ) ^ 3 + (n : ℝ)) / (n : ℝ) ^ 3 := by
          calc
            (|2 * (j : ℝ) - ((n ^ 4 : ℕ) : ℝ)| + (D - (n : ℝ) ^ 3)) / D
                ≤ ((δ / 2) * (n : ℝ) ^ 3 + (n : ℝ)) / D := by
                  apply div_le_div_of_nonneg_right _ hD_pos.le
                  linarith
            _ ≤ ((δ / 2) * (n : ℝ) ^ 3 + (n : ℝ)) / (n : ℝ) ^ 3 :=
                  div_le_div_of_nonneg_left (by positivity) (by positivity) hD_ge
        have h2 : ((δ / 2) * (n : ℝ) ^ 3 + (n : ℝ)) / (n : ℝ) ^ 3 = δ / 2 + 1 / (n : ℝ) ^ 2 := by
          field_simp [hn_pos.ne']
        have h3 := div_le_div_of_nonneg_right hnum hD_pos.le
        linarith
      have hf_lt : |f (shiftDeg n s j) - f s| < ε / 2 := by
        simpa [Real.dist_eq] using hδ_spec hdist
      have hterm_nn : 0 ≤ (2 * C) * (2 * (j : ℝ) - ((n ^ 4 : ℕ) : ℝ)) ^ 2 /
          ((δ / 2) * (n : ℝ) ^ 3) ^ 2 := by positivity
      linarith
    · push Not at hgood
      have hratio_ge : (1 : ℝ) ≤ (2 * (j : ℝ) - ((n ^ 4 : ℕ) : ℝ)) ^ 2 /
          ((δ / 2) * (n : ℝ) ^ 3) ^ 2 := by
        rw [one_le_div (by positivity)]
        have habs_sq : (2 * (j : ℝ) - ((n ^ 4 : ℕ) : ℝ)) ^ 2 =
            |2 * (j : ℝ) - ((n ^ 4 : ℕ) : ℝ)| ^ 2 := (sq_abs _).symm
        rw [habs_sq]
        exact pow_le_pow_left₀ (by positivity) hgood.le 2
      have hdiff_le : |f (shiftDeg n s j) - f s| ≤ 2 * C := by
        calc
          |f (shiftDeg n s j) - f s| ≤ |f (shiftDeg n s j)| + |f s| := abs_sub _ _
          _ ≤ C + C := add_le_add (hC _) (hC _)
          _ = 2 * C := by ring
      have hmul_le : 2 * C ≤ (2 * C) * ((2 * (j : ℝ) - ((n ^ 4 : ℕ) : ℝ)) ^ 2 /
          ((δ / 2) * (n : ℝ) ^ 3) ^ 2) :=
        le_mul_of_one_le_right (by linarith) hratio_ge
      rw [← mul_div_assoc] at hmul_le
      linarith
  have hsum_w : (∑ j ∈ Finset.range (n ^ 4 + 1),
      ((n ^ 4).choose j : ℝ) / (2 : ℝ) ^ (n ^ 4)) = 1 := by
    rw [← Finset.sum_div, sum_range_choose_real, div_self (by positivity)]
  rw [Real.dist_eq]
  have hsub :
      (∑ j ∈ Finset.range (n ^ 4 + 1),
        ((n ^ 4).choose j : ℝ) / (2 : ℝ) ^ (n ^ 4) * f (shiftDeg n s j)) - f s =
      ∑ j ∈ Finset.range (n ^ 4 + 1),
        ((n ^ 4).choose j : ℝ) / (2 : ℝ) ^ (n ^ 4) * (f (shiftDeg n s j) - f s) := by
    calc
      (∑ j ∈ Finset.range (n ^ 4 + 1),
          ((n ^ 4).choose j : ℝ) / (2 : ℝ) ^ (n ^ 4) * f (shiftDeg n s j)) - f s
          = (∑ j ∈ Finset.range (n ^ 4 + 1),
              ((n ^ 4).choose j : ℝ) / (2 : ℝ) ^ (n ^ 4) * f (shiftDeg n s j)) -
            (∑ j ∈ Finset.range (n ^ 4 + 1),
              ((n ^ 4).choose j : ℝ) / (2 : ℝ) ^ (n ^ 4)) * f s := by rw [hsum_w, one_mul]
      _ = (∑ j ∈ Finset.range (n ^ 4 + 1),
              ((n ^ 4).choose j : ℝ) / (2 : ℝ) ^ (n ^ 4) * f (shiftDeg n s j)) -
            (∑ j ∈ Finset.range (n ^ 4 + 1),
              ((n ^ 4).choose j : ℝ) / (2 : ℝ) ^ (n ^ 4) * f s) := by rw [Finset.sum_mul]
      _ = ∑ j ∈ Finset.range (n ^ 4 + 1),
            ((n ^ 4).choose j : ℝ) / (2 : ℝ) ^ (n ^ 4) * (f (shiftDeg n s j) - f s) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          ring
  rw [hsub]
  have habs_sum :
      |∑ j ∈ Finset.range (n ^ 4 + 1),
          ((n ^ 4).choose j : ℝ) / (2 : ℝ) ^ (n ^ 4) * (f (shiftDeg n s j) - f s)| ≤
      ∑ j ∈ Finset.range (n ^ 4 + 1),
        ((n ^ 4).choose j : ℝ) / (2 : ℝ) ^ (n ^ 4) *
          (ε / 2 + (2 * C) * (2 * (j : ℝ) - ((n ^ 4 : ℕ) : ℝ)) ^ 2 /
            ((δ / 2) * (n : ℝ) ^ 3) ^ 2) := by
    calc
      |∑ j ∈ Finset.range (n ^ 4 + 1),
            ((n ^ 4).choose j : ℝ) / (2 : ℝ) ^ (n ^ 4) * (f (shiftDeg n s j) - f s)|
          ≤ ∑ j ∈ Finset.range (n ^ 4 + 1),
              |((n ^ 4).choose j : ℝ) / (2 : ℝ) ^ (n ^ 4) * (f (shiftDeg n s j) - f s)| :=
            Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j ∈ Finset.range (n ^ 4 + 1),
            ((n ^ 4).choose j : ℝ) / (2 : ℝ) ^ (n ^ 4) * |f (shiftDeg n s j) - f s| := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [abs_mul, abs_of_nonneg (by positivity)]
      _ ≤ _ := Finset.sum_le_sum fun j _ =>
            mul_le_mul_of_nonneg_left (hpoint j) (by positivity)
  have hvar_eval :
      (∑ j ∈ Finset.range (n ^ 4 + 1),
        ((n ^ 4).choose j : ℝ) / (2 : ℝ) ^ (n ^ 4) *
          (ε / 2 + (2 * C) * (2 * (j : ℝ) - ((n ^ 4 : ℕ) : ℝ)) ^ 2 /
            ((δ / 2) * (n : ℝ) ^ 3) ^ 2)) =
      ε / 2 + 8 * C / (δ ^ 2 * (n : ℝ) ^ 2) := by
    have hsplit :
        (∑ j ∈ Finset.range (n ^ 4 + 1),
          ((n ^ 4).choose j : ℝ) / (2 : ℝ) ^ (n ^ 4) *
            (ε / 2 + (2 * C) * (2 * (j : ℝ) - ((n ^ 4 : ℕ) : ℝ)) ^ 2 /
              ((δ / 2) * (n : ℝ) ^ 3) ^ 2)) =
        (∑ j ∈ Finset.range (n ^ 4 + 1),
          ((n ^ 4).choose j : ℝ) / (2 : ℝ) ^ (n ^ 4)) * (ε / 2) +
        (2 * C / ((δ / 2) * (n : ℝ) ^ 3) ^ 2) / (2 : ℝ) ^ (n ^ 4) *
          (∑ j ∈ Finset.range (n ^ 4 + 1),
            ((n ^ 4).choose j : ℝ) * (2 * (j : ℝ) - ((n ^ 4 : ℕ) : ℝ)) ^ 2) := by
      rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [hsplit, hsum_w, one_mul, binomial_variance (n ^ 4)]
    have h2pow : (2 : ℝ) ^ (n ^ 4) ≠ 0 := by positivity
    push_cast
    field_simp [h2pow, hδ.ne', hn_pos.ne']
    ring
  have herr_lt : 8 * C / (δ ^ 2 * (n : ℝ) ^ 2) < ε / 2 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
    have h1 : 16 * C < δ ^ 2 * ε * (n : ℝ) := by
      have := (div_lt_iff₀ (by positivity : (0 : ℝ) < δ ^ 2 * ε)).mp hn_gt2
      linarith
    have h2 : δ ^ 2 * ε * (n : ℝ) ≤ δ ^ 2 * ε * (n : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_left hn_sq_ge (by positivity)
    linarith
  linarith

theorem clause3_weak_limit (f : ℝ → ℝ) (hf : Continuous f) (hbd : ∃ C : ℝ, ∀ x, |f x| ≤ C) :
    Tendsto (fun n : ℕ =>
      ∑ i ∈ Finset.range (n ^ 4 + n ^ 3 + 1),
        (betti n i : ℝ) / (2 : ℝ) ^ (n ^ 4 + 1) * f (standardizedDegree n i))
      atTop (𝓝 ((f (-1) + f 1) / 2)) := by
  rcases hbd with ⟨C, hC⟩
  have hneg := tendsto_binomial_shift_avg (-1) (Or.inl rfl) f hf C hC
  have hpos := tendsto_binomial_shift_avg 1 (Or.inr rfl) f hf C hC
  have hcomb : Tendsto (fun n : ℕ =>
      ((∑ j ∈ Finset.range (n ^ 4 + 1),
          ((n ^ 4).choose j : ℝ) / (2 : ℝ) ^ (n ^ 4) * f (shiftDeg n (-1) j)) +
       (∑ j ∈ Finset.range (n ^ 4 + 1),
          ((n ^ 4).choose j : ℝ) / (2 : ℝ) ^ (n ^ 4) * f (shiftDeg n 1 j))) / 2)
      atTop (𝓝 ((f (-1) + f 1) / 2)) :=
    (hneg.add hpos).div_const 2
  refine hcomb.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hbetti : ∀ i : ℕ, (betti n i : ℝ) =
      ((n ^ 4).choose i : ℝ) +
        if n ^ 3 ≤ i then ((n ^ 4).choose (i - n ^ 3) : ℝ) else 0 := fun i => by
    rw [clause1_betti n i hn]
    unfold coefficient
    split_ifs <;> push_cast <;> rfl
  simp_rw [hbetti]
  have hsplit_sum :
      (∑ i ∈ Finset.range (n ^ 4 + n ^ 3 + 1),
        (((n ^ 4).choose i : ℝ) +
          if n ^ 3 ≤ i then ((n ^ 4).choose (i - n ^ 3) : ℝ) else 0) /
          (2 : ℝ) ^ (n ^ 4 + 1) * f (standardizedDegree n i)) =
      (∑ i ∈ Finset.range (n ^ 4 + n ^ 3 + 1),
        ((n ^ 4).choose i : ℝ) / (2 : ℝ) ^ (n ^ 4 + 1) * f (standardizedDegree n i)) +
      (∑ i ∈ Finset.range (n ^ 4 + n ^ 3 + 1),
        (if n ^ 3 ≤ i then ((n ^ 4).choose (i - n ^ 3) : ℝ) else 0) /
          (2 : ℝ) ^ (n ^ 4 + 1) * f (standardizedDegree n i)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [hsplit_sum]
  have hpart1 :
      (∑ i ∈ Finset.range (n ^ 4 + n ^ 3 + 1),
        ((n ^ 4).choose i : ℝ) / (2 : ℝ) ^ (n ^ 4 + 1) * f (standardizedDegree n i)) =
      (∑ j ∈ Finset.range (n ^ 4 + 1),
        ((n ^ 4).choose j : ℝ) / (2 : ℝ) ^ (n ^ 4) * f (shiftDeg n (-1) j)) / 2 := by
    have hrew_range : n ^ 4 + n ^ 3 + 1 = (n ^ 4 + 1) + n ^ 3 := by omega
    rw [hrew_range, Finset.sum_range_add]
    have hzero : (∑ k ∈ Finset.range (n ^ 3),
        ((n ^ 4).choose (n ^ 4 + 1 + k) : ℝ) / (2 : ℝ) ^ (n ^ 4 + 1) *
          f (standardizedDegree n (n ^ 4 + 1 + k))) = 0 := by
      apply Finset.sum_eq_zero
      intro k _
      rw [Nat.choose_eq_zero_of_lt (by omega)]
      simp
    rw [hzero, add_zero, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [shiftDeg_neg_one, pow_succ]
    ring
  have hpart2 :
      (∑ i ∈ Finset.range (n ^ 4 + n ^ 3 + 1),
        (if n ^ 3 ≤ i then ((n ^ 4).choose (i - n ^ 3) : ℝ) else 0) /
          (2 : ℝ) ^ (n ^ 4 + 1) * f (standardizedDegree n i)) =
      (∑ j ∈ Finset.range (n ^ 4 + 1),
        ((n ^ 4).choose j : ℝ) / (2 : ℝ) ^ (n ^ 4) * f (shiftDeg n 1 j)) / 2 := by
    have hrew_range : n ^ 4 + n ^ 3 + 1 = n ^ 3 + (n ^ 4 + 1) := by omega
    rw [hrew_range, Finset.sum_range_add]
    have hzero : (∑ i ∈ Finset.range (n ^ 3),
        (if n ^ 3 ≤ i then ((n ^ 4).choose (i - n ^ 3) : ℝ) else 0) /
          (2 : ℝ) ^ (n ^ 4 + 1) * f (standardizedDegree n i)) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      have hlt : i < n ^ 3 := Finset.mem_range.mp hi
      rw [if_neg (not_le.mpr hlt)]
      simp
    rw [hzero, zero_add, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hge : n ^ 3 ≤ n ^ 3 + j := Nat.le_add_right _ _
    rw [if_pos hge, Nat.add_sub_cancel_left, add_comm (n ^ 3) j, shiftDeg_pos_one, pow_succ]
    ring
  rw [hpart1, hpart2]
  ring

end

end MO467223

theorem OMA.solution : type_of% @OMA.S_mo_467223.main :=
  ⟨MO467223.clause1_betti, MO467223.clause2_ratio, MO467223.clause3_weak_limit⟩
