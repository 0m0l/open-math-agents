import OMAStatements.S_mo_363037

/-!
# `SU(3)` and `S^3 × S^5`: the integral cohomology ring does not determine a compact symmetric space

The answer to the question is no. This is known: `SU(3)` and `S^3 × S^5` are compact connected
Riemannian symmetric spaces with integral cohomology ring `Λ(x₃, x₅)`, and the Steenrod square
`Sq² : H^3(-; ℤ/2) → H^5(-; ℤ/2)` is nonzero on the first and zero on the second (Borel and Serre 1953;
see also arXiv:1710.10440 and arXiv:1810.10154). This file is a formal proof of that fact.

* Parts C: singular cochains, cup product, homotopy invariance, Mayer-Vietoris, the cohomology of
  `S^n × F`, and the ring of `S^5 × S^3` and of the space `V2` of orthonormal pairs in `ℂ^3`.
* Parts K, G: `Sq²` is represented by `z ∪₁ z`; it is evaluated on an explicit map from the suspension of
  `ℝP^4` to `V2`, so that `V2` is not homeomorphic to `S^5 × S^3`.
* Parts D: homogeneous submanifolds with an ambient reflection are symmetric spaces; `SU(3)` and
  `S^3 × S^5` are of this kind.
* Parts B, F: translation to the definitions of the statement.

Part C0 (small simplices, barycentric subdivision, homotopy invariance) is adapted from
`proofs/mo-416713.lean` of this repository by @laurilehtinen (Apache-2.0).
-/

/-! ## Part C0 -/

/-! Sections taken from proofs/mo-416713.lean (merged, Apache-2.0).
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e08a26b91b95b3f921c756ced630bcf49e28a055/proofs/mo-416713.lean (via LTS Wiki) -/

noncomputable section

namespace MO416713.SingChain

open CategoryTheory CategoryTheory.Limits TopologicalSpace Set Filter
open scoped BigOperators Topology

abbrev StdSimp (k : ℕ) : Type := stdSimplex ℝ (Fin (k + 1))

abbrev Sing (k : ℕ) (X : Type) [TopologicalSpace X] : Type := C(StdSimp k, X)

abbrev SChain (k : ℕ) (X : Type) [TopologicalSpace X] : Type := Sing k X →₀ ℤ

/-- Standard `i`-th face map `Δ^k → Δ^{k+1}`. -/
def faceMap {k : ℕ} (i : Fin (k + 2)) : C(StdSimp k, StdSimp (k + 1)) :=
  ⟨stdSimplex.map i.succAbove, stdSimplex.continuous_map i.succAbove⟩

/-- `i`-th face of a singular `(k+1)`-simplex. -/
def singFace {k : ℕ} {X : Type} [TopologicalSpace X] (i : Fin (k + 2))
    (σ : Sing (k + 1) X) : Sing k X :=
  σ.comp (faceMap i)

/-- Boundary map `∂ : S_{k+1}(X) → S_k(X)` on concrete singular chains. -/
def singBoundary (k : ℕ) (X : Type) [TopologicalSpace X] :
    SChain (k + 1) X →ₗ[ℤ] SChain k X :=
  Finsupp.lift (SChain k X) ℤ (Sing (k + 1) X) fun σ =>
    ∑ i : Fin (k + 2), (-1 : ℤ) ^ i.val • Finsupp.single (singFace i σ) 1

lemma singBoundary_single (k : ℕ) (X : Type) [TopologicalSpace X]
    (σ : Sing (k + 1) X) (c : ℤ) :
    singBoundary k X (Finsupp.single σ c) =
      c • ∑ i : Fin (k + 2), (-1 : ℤ) ^ i.val • Finsupp.single (singFace i σ) 1 := by
  simp [singBoundary]

/-- Pushforward of singular chains along a continuous map. -/
def singPush (k : ℕ) {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (g : C(X, Y)) : SChain k X →ₗ[ℤ] SChain k Y :=
  Finsupp.lmapDomain ℤ ℤ (fun σ : Sing k X => g.comp σ)

@[simp]
lemma singPush_single (k : ℕ) {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (g : C(X, Y)) (σ : Sing k X) (c : ℤ) :
    singPush k g (Finsupp.single σ c) = Finsupp.single (g.comp σ) c :=
  Finsupp.mapDomain_single

@[simp]
lemma singPush_id (k : ℕ) (X : Type) [TopologicalSpace X] :
    singPush k (ContinuousMap.id X) = LinearMap.id := by
  ext σ c
  simp

lemma singPush_comp (k : ℕ) {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (g : C(Y, Z)) (f : C(X, Y)) :
    singPush k (g.comp f) = (singPush k g).comp (singPush k f) := by
  ext σ c
  simp [ContinuousMap.comp_assoc]

lemma singBoundary_comp_singPush (k : ℕ) {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (g : C(X, Y)) :
    (singBoundary k Y).comp (singPush (k + 1) g) =
      (singPush k g).comp (singBoundary k X) := by
  ext σ
  simp [singBoundary, singFace, ContinuousMap.comp_assoc, map_sum]

/-! ### Comparison with Mathlib's `singularChainComplexFunctor` -/

abbrev mathlibSimp (X : Type) [TopologicalSpace X] : SimplicialObject (ModuleCat.{0} ℤ) :=
  ((sigmaConst.comp (SimplicialObject.whiskering (Type 0) (ModuleCat.{0} ℤ))).obj
    (ModuleCat.of ℤ ℤ)).obj (TopCat.toSSet.obj (TopCat.of X))

abbrev mathlibComplex (X : Type) [TopologicalSpace X] : ChainComplex (ModuleCat.{0} ℤ) ℕ :=
  ((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
    (ModuleCat.of ℤ ℤ)).obj (TopCat.of X)

abbrev mathlibComplexMap {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (g : C(X, Y)) : mathlibComplex X ⟶ mathlibComplex Y :=
  ((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
    (ModuleCat.of ℤ ℤ)).map (TopCat.ofHom g)

/-- Equivalence between Mathlib's `k`-simplices in `TopCat.toSSet.obj (TopCat.of X)` and `Sing k X`. -/
def equivSing (k : ℕ) (X : Type) [TopologicalSpace X] :
    (TopCat.toSSet.obj (TopCat.of X)).obj (Opposite.op (SimplexCategory.mk k)) ≃ Sing k X where
  toFun s := s.down.hom.comp ⟨ULift.up, continuous_uliftUp⟩
  invFun σ := ULift.up (TopCat.ofHom (σ.comp ⟨ULift.down, continuous_uliftDown⟩))
  left_inv s := by
    cases s with
    | up f =>
      congr 1
  right_inv σ := by
    ext x
    rfl

lemma equivSing_δ (k : ℕ) (X : Type) [TopologicalSpace X] (i : Fin (k + 2))
    (s : (TopCat.toSSet.obj (TopCat.of X)).obj (Opposite.op (SimplexCategory.mk (k + 1)))) :
    equivSing k X ((TopCat.toSSet.obj (TopCat.of X)).δ i s) = singFace i (equivSing (k + 1) X s) := by
  ext x
  rfl

lemma equivSing_map (k : ℕ) {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (g : C(X, Y))
    (s : (TopCat.toSSet.obj (TopCat.of X)).obj (Opposite.op (SimplexCategory.mk k))) :
    equivSing k Y ((TopCat.toSSet.map (TopCat.ofHom g)).app (Opposite.op (SimplexCategory.mk k)) s) =
      g.comp (equivSing k X s) := by
  ext x
  rfl

private lemma finsupp_lift_single {α M : Type*} [AddCommMonoid M] [Module ℤ M]
    (g : α → M) (a : α) :
    Finsupp.lift M ℤ α g (Finsupp.single a 1) = g a := by
  simp

/-- Auxiliary coproduct isomorphism for `degIso`. -/
def degIsoAux (k : ℕ) (X : Type) [TopologicalSpace X] :
    (∐ fun _ : (TopCat.toSSet.obj (TopCat.of X)).obj (Opposite.op (SimplexCategory.mk k)) =>
      ModuleCat.of ℤ ℤ) ≅ ModuleCat.of ℤ (SChain k X) where
  hom := Limits.Sigma.desc fun s =>
    ModuleCat.ofHom ((Finsupp.lsingle (equivSing k X s)) : ℤ →ₗ[ℤ] SChain k X)
  inv := ModuleCat.ofHom (Finsupp.lift _ ℤ (Sing k X) fun σ =>
    (Sigma.ι (fun _ : (TopCat.toSSet.obj (TopCat.of X)).obj (Opposite.op (SimplexCategory.mk k)) =>
      ModuleCat.of ℤ ℤ) ((equivSing k X).symm σ)) (1 : ℤ))
  hom_inv_id := by
    apply Limits.Sigma.hom_ext
    intro s
    rw [Limits.Sigma.ι_desc_assoc, Category.comp_id]
    apply ModuleCat.hom_ext
    apply LinearMap.ext_ring
    change ((Finsupp.lift _ ℤ (Sing k X) fun σ =>
      (Sigma.ι (fun _ => ModuleCat.of ℤ ℤ) ((equivSing k X).symm σ)) (1 : ℤ))
        (Finsupp.single (equivSing k X s) 1)) =
      (Sigma.ι (fun _ => ModuleCat.of ℤ ℤ) s) 1
    simp
    exact @one_smul ℤ _ _
      ((∐ fun _ : (TopCat.toSSet.obj (TopCat.of X)).obj (Opposite.op (SimplexCategory.mk k)) =>
        ModuleCat.of ℤ ℤ).isModule.toMulAction) _
  inv_hom_id := by
    apply ModuleCat.hom_ext
    apply Finsupp.lhom_ext'
    intro σ
    apply LinearMap.ext_ring
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, ModuleCat.hom_comp, ModuleCat.hom_ofHom,
      ModuleCat.hom_id, LinearMap.id_apply]
    let M := (∐ fun _ : (TopCat.toSSet.obj (TopCat.of X)).obj (Opposite.op (SimplexCategory.mk k)) =>
      ModuleCat.of ℤ ℤ)
    have hlift : (Finsupp.lift M ℤ (Sing k X) fun τ =>
        (Sigma.ι (fun _ => ModuleCat.of ℤ ℤ) ((equivSing k X).symm τ)) (1 : ℤ))
        (Finsupp.single σ 1) =
        (Sigma.ι (fun _ => ModuleCat.of ℤ ℤ) ((equivSing k X).symm σ)) (1 : ℤ) :=
      @finsupp_lift_single (Sing k X) M M.isAddCommGroup.toAddCommMonoid M.isModule _ σ
    have hcomp := congrArg (fun φ => φ (1 : ℤ))
      (Limits.Sigma.ι_desc
        (fun s => ModuleCat.ofHom ((Finsupp.lsingle (equivSing k X s)) : ℤ →ₗ[ℤ] SChain k X))
        ((equivSing k X).symm σ))
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom,
      Finsupp.lsingle_apply, Equiv.apply_symm_apply] at hcomp
    exact (congrArg (ModuleCat.Hom.hom (Limits.Sigma.desc
      (fun s => ModuleCat.ofHom ((Finsupp.lsingle (equivSing k X s)) : ℤ →ₗ[ℤ] SChain k X))))
      hlift).trans hcomp

/-- Degreewise isomorphism between Mathlib's singular chain object and `SChain k X`. -/
def degIso (k : ℕ) (X : Type) [TopologicalSpace X] :
    (mathlibComplex X).X k ≅ ModuleCat.of ℤ (SChain k X) :=
  degIsoAux k X

/-- Coproduct injection into `(mathlibComplex X).X k`. -/
def mathlibIota (k : ℕ) (X : Type) [TopologicalSpace X]
    (s : (TopCat.toSSet.obj (TopCat.of X)).obj (Opposite.op (SimplexCategory.mk k))) :
    ModuleCat.of ℤ ℤ ⟶ (mathlibComplex X).X k :=
  Sigma.ι (fun _ => ModuleCat.of ℤ ℤ) s

lemma mathlibComplex_hom_ext {k : ℕ} {X : Type} [TopologicalSpace X] {M : ModuleCat.{0} ℤ}
    {f g : (mathlibComplex X).X k ⟶ M}
    (h : ∀ s, mathlibIota k X s ≫ f = mathlibIota k X s ≫ g) : f = g :=
  Limits.Sigma.hom_ext _ _ h

lemma mathlibIota_degIso (k : ℕ) (X : Type) [TopologicalSpace X]
    (s : (TopCat.toSSet.obj (TopCat.of X)).obj (Opposite.op (SimplexCategory.mk k))) :
    mathlibIota k X s ≫ (degIso k X).hom =
      ModuleCat.ofHom ((Finsupp.lsingle (equivSing k X s)) : ℤ →ₗ[ℤ] SChain k X) :=
  Limits.Sigma.ι_desc
    (fun s => ModuleCat.ofHom ((Finsupp.lsingle (equivSing k X s)) : ℤ →ₗ[ℤ] SChain k X)) s

lemma mathlibIota_desc_assoc {k m : ℕ} {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (φ : (TopCat.toSSet.obj (TopCat.of X)).obj (Opposite.op (SimplexCategory.mk k)) →
         (TopCat.toSSet.obj (TopCat.of Y)).obj (Opposite.op (SimplexCategory.mk m)))
    {M : ModuleCat.{0} ℤ} (h : (mathlibComplex Y).X m ⟶ M)
    (s : (TopCat.toSSet.obj (TopCat.of X)).obj (Opposite.op (SimplexCategory.mk k))) :
    mathlibIota k X s ≫
        (Limits.Sigma.desc (fun t => Sigma.ι (fun _ => ModuleCat.of ℤ ℤ) (φ t)) :
          (mathlibComplex X).X k ⟶ (mathlibComplex Y).X m) ≫ h =
      mathlibIota m Y (φ s) ≫ h :=
  Limits.Sigma.ι_desc_assoc (fun t => Sigma.ι (fun _ => ModuleCat.of ℤ ℤ) (φ t)) s h

lemma degIso_d (k : ℕ) (X : Type) [TopologicalSpace X] :
    (mathlibComplex X).d (k + 1) k ≫ (degIso k X).hom =
      (degIso (k + 1) X).hom ≫ ModuleCat.ofHom (singBoundary k X) := by
  let δi : Fin (k + 2) → ((mathlibComplex X).X (k + 1) ⟶ (mathlibComplex X).X k) :=
    fun i => (mathlibSimp X).δ i
  have hd : (mathlibComplex X).d (k + 1) k =
      ∑ i : Fin (k + 2), (-1 : ℤ) ^ i.val • δi i :=
    AlgebraicTopology.AlternatingFaceMapComplex.obj_d_eq (mathlibSimp X) k
  have h1 : ∀ (s : (TopCat.toSSet.obj (TopCat.of X)).obj (Opposite.op (SimplexCategory.mk (k + 1))))
      (i : Fin (k + 2)),
      mathlibIota (k + 1) X s ≫ δi i ≫ (degIso k X).hom =
      ModuleCat.ofHom ((Finsupp.lsingle (singFace i (equivSing (k + 1) X s))) : ℤ →ₗ[ℤ] SChain k X) := by
    intro s i
    change mathlibIota (k + 1) X s ≫
      (Limits.Sigma.desc (fun t => Sigma.ι (fun _ => ModuleCat.of ℤ ℤ)
        ((TopCat.toSSet.obj (TopCat.of X)).δ i t)) :
        (mathlibComplex X).X (k + 1) ⟶ (mathlibComplex X).X k) ≫ (degIso k X).hom = _
    rw [mathlibIota_desc_assoc, mathlibIota_degIso, equivSing_δ]
  apply mathlibComplex_hom_ext
  intro s
  rw [hd, Preadditive.sum_comp, Preadditive.comp_sum]
  have hsum : ∑ i : Fin (k + 2),
        mathlibIota (k + 1) X s ≫ (((-1 : ℤ) ^ i.val • δi i) ≫ (degIso k X).hom) =
      ∑ i : Fin (k + 2), (-1 : ℤ) ^ i.val •
        ModuleCat.ofHom ((Finsupp.lsingle (singFace i (equivSing (k + 1) X s))) : ℤ →ₗ[ℤ] SChain k X) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Preadditive.zsmul_comp, Preadditive.comp_zsmul, h1]
  rw [hsum, ← Category.assoc, mathlibIota_degIso]
  apply ModuleCat.hom_ext
  apply LinearMap.ext_ring
  simp [singBoundary]

lemma singBoundary_comp_singBoundary (k : ℕ) (X : Type) [TopologicalSpace X] :
    (singBoundary k X).comp (singBoundary (k + 1) X) = 0 := by
  have h0 : (mathlibComplex X).d (k + 1 + 1) (k + 1) ≫ (mathlibComplex X).d (k + 1) k = 0 :=
    (mathlibComplex X).d_comp_d (k + 1 + 1) (k + 1) k
  have h1 : (degIso (k + 1 + 1) X).hom ≫ ModuleCat.ofHom (singBoundary (k + 1) X) ≫
      ModuleCat.ofHom (singBoundary k X) = 0 := by
    calc (degIso (k + 1 + 1) X).hom ≫ ModuleCat.ofHom (singBoundary (k + 1) X) ≫
            ModuleCat.ofHom (singBoundary k X)
        = ((degIso (k + 1 + 1) X).hom ≫ ModuleCat.ofHom (singBoundary (k + 1) X)) ≫
            ModuleCat.ofHom (singBoundary k X) := by rw [Category.assoc]
      _ = ((mathlibComplex X).d (k + 1 + 1) (k + 1) ≫ (degIso (k + 1) X).hom) ≫
            ModuleCat.ofHom (singBoundary k X) := by rw [← degIso_d (k + 1) X]
      _ = (mathlibComplex X).d (k + 1 + 1) (k + 1) ≫
            ((degIso (k + 1) X).hom ≫ ModuleCat.ofHom (singBoundary k X)) := by rw [Category.assoc]
      _ = (mathlibComplex X).d (k + 1 + 1) (k + 1) ≫
            ((mathlibComplex X).d (k + 1) k ≫ (degIso k X).hom) := by rw [← degIso_d k X]
      _ = ((mathlibComplex X).d (k + 1 + 1) (k + 1) ≫ (mathlibComplex X).d (k + 1) k) ≫
            (degIso k X).hom := by rw [Category.assoc]
      _ = 0 := by rw [h0, zero_comp]
  have h2 : ModuleCat.ofHom ((singBoundary k X).comp (singBoundary (k + 1) X)) = 0 :=
    (cancel_epi (degIso (k + 1 + 1) X).hom).mp (by simpa [Category.assoc] using h1)
  exact ModuleCat.hom_ext_iff.mp h2

/-- Concrete singular chain complex in `ChainComplex (ModuleCat.{0} ℤ) ℕ`. -/
def concreteComplex (X : Type) [TopologicalSpace X] : ChainComplex (ModuleCat.{0} ℤ) ℕ :=
  ChainComplex.of (fun k => ModuleCat.of ℤ (SChain k X))
    (fun k => ModuleCat.ofHom (singBoundary k X))
    (fun k => by
      change ModuleCat.ofHom ((singBoundary k X).comp (singBoundary (k + 1) X)) = 0
      rw [singBoundary_comp_singBoundary]
      rfl)

/-- Induced chain map on `concreteComplex`. -/
def concreteComplexMap {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (g : C(X, Y)) : concreteComplex X ⟶ concreteComplex Y where
  f k := ModuleCat.ofHom (singPush k g)
  comm' i j hij := by
    change j + 1 = i at hij
    subst hij
    simp only [concreteComplex, ChainComplex.of_d]
    change ModuleCat.ofHom ((singBoundary j Y).comp (singPush (j + 1) g)) =
      ModuleCat.ofHom ((singPush j g).comp (singBoundary j X))
    rw [singBoundary_comp_singPush]

/-- Natural isomorphism of chain complexes `mathlibComplex X ≅ concreteComplex X`. -/
def singComplexIso (X : Type) [TopologicalSpace X] :
    mathlibComplex X ≅ concreteComplex X :=
  HomologicalComplex.Hom.isoOfComponents (fun k => degIso k X) (by
    intro i j hij
    change j + 1 = i at hij
    subst hij
    change (degIso (j + 1) X).hom ≫ (concreteComplex X).d (j + 1) j =
      (mathlibComplex X).d (j + 1) j ≫ (degIso j X).hom
    have hd : (concreteComplex X).d (j + 1) j = ModuleCat.ofHom (singBoundary j X) := by
      simp [concreteComplex]
    rw [hd]
    exact (degIso_d j X).symm)

lemma singComplexIso_naturality {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (g : C(X, Y)) :
    mathlibComplexMap g ≫ (singComplexIso Y).hom =
      (singComplexIso X).hom ≫ concreteComplexMap g := by
  apply HomologicalComplex.hom_ext
  intro k
  apply mathlibComplex_hom_ext
  intro s
  change mathlibIota k X s ≫
      (Limits.Sigma.desc (fun t => Sigma.ι (fun _ => ModuleCat.of ℤ ℤ)
        ((TopCat.toSSet.map (TopCat.ofHom g)).app (Opposite.op (SimplexCategory.mk k)) t)) :
        (mathlibComplex X).X k ⟶ (mathlibComplex Y).X k) ≫ (degIso k Y).hom =
    mathlibIota k X s ≫ (degIso k X).hom ≫ ModuleCat.ofHom (singPush k g)
  rw [mathlibIota_desc_assoc, mathlibIota_degIso, ← Category.assoc, mathlibIota_degIso,
    equivSing_map]
  apply ModuleCat.hom_ext
  apply LinearMap.ext_ring
  simp

/-! ### Concrete cycles, boundaries, and homology `Hconc k X` -/


/-! ### Compact support of chains and countable monotone open exhaustions -/

/-- Open inclusion `U ↪ X`. -/
def subIncl {X : Type} [TopologicalSpace X] (U : Set X) : C(U, X) :=
  ⟨Subtype.val, continuous_subtype_val⟩

/-- Restriction of a continuous map `f : C(X, Y)` to preimage `f ⁻¹' U → U`. -/
def restrictMap {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (U : Set Y) : C(f ⁻¹' U, U) :=
  ⟨fun x => ⟨f x.1, x.2⟩, (f.continuous.comp continuous_subtype_val).subtype_mk _⟩

/-- Support of a singular chain in the ambient topological space `X`. -/
def chainImg {k : ℕ} {X : Type} [TopologicalSpace X] (c : SChain k X) : Set X :=
  ⋃ σ ∈ c.support, Set.range σ

lemma isCompact_chainImg {k : ℕ} {X : Type} [TopologicalSpace X] (c : SChain k X) :
    IsCompact (chainImg c) := by
  refine c.support.isCompact_biUnion fun σ _ => ?_
  have hStd : IsCompact (stdSimplex ℝ (Fin (k + 1))) := isCompact_stdSimplex ℝ (Fin (k + 1))
  have hComp : CompactSpace (StdSimp k) := isCompact_iff_compactSpace.mp hStd
  exact isCompact_range σ.continuous

/-- Lift a chain supported inside `U : Set X` to a chain in the subtype `U`. -/
def liftChainToSub {k : ℕ} {X : Type} [TopologicalSpace X] {U : Set X}
    (c : SChain k X) (_hc : chainImg c ⊆ U) : SChain k U := by
  classical
  exact c.sum fun σ a =>
    if h : Set.range σ ⊆ U then
      Finsupp.single ⟨fun t => ⟨σ t, h ⟨t, rfl⟩⟩, σ.continuous.subtype_mk _⟩ a
    else 0

lemma singPush_val_liftChainToSub {k : ℕ} {X : Type} [TopologicalSpace X] {U : Set X}
    (c : SChain k X) (hc : chainImg c ⊆ U) :
    singPush k (subIncl U) (liftChainToSub c hc) = c := by
  classical
  unfold liftChainToSub
  rw [map_finsuppSum]
  conv_rhs => rw [← Finsupp.sum_single c]
  refine Finsupp.sum_congr fun σ hσ => ?_
  have hsub : Set.range σ ⊆ U :=
    Subset.trans (subset_biUnion_of_mem (u := fun τ : Sing k X => Set.range τ) hσ) hc
  simp only [hsub, ↓reduceDIte, singPush_single]
  congr 1

lemma singPush_val_injective (k : ℕ) {X : Type} [TopologicalSpace X] (U : Set X) :
    Function.Injective (singPush k (subIncl U)) := by
  refine Finsupp.mapDomain_injective ?_
  intro σ₁ σ₂ h
  ext t
  exact congrArg (fun f : Sing k X => f t) h

lemma chainImg_singPush_subset {k : ℕ} {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (g : C(X, Y)) (c : SChain k X) :
    chainImg (singPush k g c) ⊆ g '' chainImg c := by
  classical
  intro y hy
  simp only [chainImg, mem_iUnion, exists_prop] at hy
  obtain ⟨τ, hτ, t, rfl⟩ := hy
  have hmem := Finsupp.mapDomain_support hτ
  simp only [Finset.mem_image] at hmem
  obtain ⟨σ, hσ, rfl⟩ := hmem
  exact ⟨σ t, mem_biUnion hσ ⟨t, rfl⟩, rfl⟩

end MO416713.SingChain
end
noncomputable section

namespace MO416713.MayerVietoris

open CategoryTheory TopologicalSpace Set Filter MO416713.SingChain
open scoped BigOperators Topology

/-! ### Part 1: Affine simplices, cone, barycentric subdivision, and chain homotopy -/

abbrev AffSimp (k m : ℕ) : Type := Fin (k + 1) → StdSimp m

abbrev AffChain (k m : ℕ) : Type := AffSimp k m →₀ ℤ

/-- Standard vertices of `StdSimp m`. -/
def stdVerts (m : ℕ) : AffSimp m m := fun i =>
  ⟨fun j => if j = i then 1 else 0,
    fun j => by dsimp; split_ifs <;> norm_num,
    by simp⟩

/-- `i`-th face of an affine `(k+1)`-simplex. -/
def affFace {k m : ℕ} (i : Fin (k + 2)) (v : AffSimp (k + 1) m) : AffSimp k m :=
  fun r => v (i.succAbove r)

/-- Boundary on affine chains. -/
def affBoundary (k m : ℕ) : AffChain (k + 1) m →ₗ[ℤ] AffChain k m :=
  Finsupp.lift (AffChain k m) ℤ (AffSimp (k + 1) m) fun v =>
    ∑ i : Fin (k + 2), (-1 : ℤ) ^ i.val • Finsupp.single (affFace i v) 1

lemma affBoundary_single (k m : ℕ) (v : AffSimp (k + 1) m) (a : ℤ) :
    affBoundary k m (Finsupp.single v a) =
      a • ∑ i : Fin (k + 2), (-1 : ℤ) ^ i.val • Finsupp.single (affFace i v) 1 := by
  simp [affBoundary]

/-- Barycenter of an affine `k`-simplex in `StdSimp m`. -/
def affBary {k m : ℕ} (v : AffSimp k m) : StdSimp m :=
  ⟨fun j => (∑ r : Fin (k + 1), (v r).1 j) / ((k : ℝ) + 1),
    fun j => div_nonneg (Finset.sum_nonneg fun r _ => (v r).2.1 j) (by positivity),
    by
      rw [← Finset.sum_div, Finset.sum_comm]
      have h1 : ∀ r : Fin (k + 1), ∑ j : Fin (m + 1), (v r).1 j = 1 := fun r => (v r).2.2
      simp only [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
        Nat.cast_add, Nat.cast_one]
      exact div_self (by positivity)⟩

/-- Cone simplex `b * [v₀, ..., v_k] = [b, v₀, ..., v_k]`. -/
def affConeSimp {k m : ℕ} (b : StdSimp m) (v : AffSimp k m) : AffSimp (k + 1) m :=
  Fin.cons b v

/-- Cone linear map on affine chains. -/
def affCone {k m : ℕ} (b : StdSimp m) : AffChain k m →ₗ[ℤ] AffChain (k + 1) m :=
  Finsupp.lmapDomain ℤ ℤ (affConeSimp b)

@[simp]
lemma affCone_single {k m : ℕ} (b : StdSimp m) (v : AffSimp k m) (a : ℤ) :
    affCone b (Finsupp.single v a) = Finsupp.single (affConeSimp b v) a :=
  Finsupp.mapDomain_single

/-- Affine realization `Δ^k → Δ^m` of an affine `k`-simplex. -/
def affMap {k m : ℕ} (v : AffSimp k m) : C(StdSimp k, StdSimp m) where
  toFun t :=
    ⟨fun j => ∑ r : Fin (k + 1), t.1 r * (v r).1 j,
      fun j => Finset.sum_nonneg fun r _ => mul_nonneg (t.2.1 r) ((v r).2.1 j),
      by
        rw [Finset.sum_comm]
        have h1 : ∀ r : Fin (k + 1), ∑ j : Fin (m + 1), t.1 r * (v r).1 j = t.1 r := fun r => by
          rw [← Finset.mul_sum, (v r).2.2, mul_one]
        simp only [h1]
        exact t.2.2⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    refine continuous_pi fun j => ?_
    refine continuous_finsetSum _ fun r _ => ?_
    exact ((continuous_apply r).comp continuous_subtype_val).mul continuous_const

lemma affMap_stdVerts (m : ℕ) : affMap (stdVerts m) = ContinuousMap.id (StdSimp m) := by
  ext t j
  change ∑ r : Fin (m + 1), t.1 r * (if j = r then (1 : ℝ) else 0) = t.1 j
  simp

lemma affMap_comp_faceMap {k m : ℕ} (i : Fin (k + 2)) (v : AffSimp (k + 1) m) :
    (affMap v).comp (faceMap i) = affMap (affFace i v) := by
  ext t j
  change ∑ r : Fin (k + 2), (stdSimplex.map i.succAbove t).1 r * (v r).1 j =
    ∑ s : Fin (k + 1), t.1 s * (v (i.succAbove s)).1 j
  let f : Fin (k + 1) →₀ ℝ := (Finsupp.linearEquivFunOnFinite ℝ ℝ (Fin (k + 1))).symm t.1
  have hmap : ∀ r : Fin (k + 2), (stdSimplex.map i.succAbove t).1 r =
      (Finsupp.mapDomain i.succAbove f) r := fun _ => rfl
  simp_rw [hmap]
  rw [← Finsupp.sum_fintype (Finsupp.mapDomain i.succAbove f) (fun r a => a * (v r).1 j)
      (fun _ => zero_mul _)]
  rw [Finsupp.sum_mapDomain_index (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)]
  rw [Finsupp.sum_fintype f (fun s a => a * (v (i.succAbove s)).1 j) (fun _ => zero_mul _)]
  rfl

lemma affMap_comp_affMap {k m p : ℕ} (w : AffSimp m p) (v : AffSimp k m) :
    (affMap w).comp (affMap v) = affMap (fun r => affMap w (v r)) := by
  ext t j
  change ∑ s : Fin (m + 1), (∑ r : Fin (k + 1), t.1 r * (v r).1 s) * (w s).1 j =
    ∑ r : Fin (k + 1), t.1 r * (∑ s : Fin (m + 1), (v r).1 s * (w s).1 j)
  simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

/-- Pushforward of an affine chain along an affine map `affMap w`. -/
def affChainMap {k m p : ℕ} (w : AffSimp m p) : AffChain k m →ₗ[ℤ] AffChain k p :=
  Finsupp.lmapDomain ℤ ℤ (fun v : AffSimp k m => fun r => affMap w (v r))

@[simp]
lemma affChainMap_single {k m p : ℕ} (w : AffSimp m p) (v : AffSimp k m) (a : ℤ) :
    affChainMap w (Finsupp.single v a) = Finsupp.single (fun r => affMap w (v r)) a :=
  Finsupp.mapDomain_single

lemma affMap_affBary {k m p : ℕ} (w : AffSimp m p) (v : AffSimp k m) :
    affMap w (affBary v) = affBary (fun r => affMap w (v r)) := by
  ext j
  change ∑ s : Fin (m + 1), ((∑ r : Fin (k + 1), (v r).1 s) / ((k : ℝ) + 1)) * (w s).1 j =
    (∑ r : Fin (k + 1), ∑ s : Fin (m + 1), (v r).1 s * (w s).1 j) / ((k : ℝ) + 1)
  simp only [div_mul_eq_mul_div, ← Finset.sum_div, Finset.sum_mul]
  rw [Finset.sum_comm]

lemma affChainMap_affCone {k m p : ℕ} (w : AffSimp m p) (b : StdSimp m) (c : AffChain k m) :
    affChainMap w (affCone b c) = affCone (affMap w b) (affChainMap w c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp [map_add, hf, hg]
  | single v a =>
    simp only [affCone_single, affChainMap_single]
    congr 1
    ext r j
    refine Fin.cases ?_ ?_ r
    · rfl
    · intro s; rfl

lemma affChainMap_affBoundary {k m p : ℕ} (w : AffSimp m p) (c : AffChain (k + 1) m) :
    affChainMap w (affBoundary k m c) = affBoundary k p (affChainMap w c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp [map_add, hf, hg]
  | single v a =>
    simp only [affBoundary_single, affChainMap_single, map_zsmul, map_sum]
    rfl

/-- Pushforward of an affine chain on `StdSimp m` along a singular simplex `σ : Sing m X`. -/
def affPush {k m : ℕ} {X : Type} [TopologicalSpace X] (σ : Sing m X) :
    AffChain k m →ₗ[ℤ] SChain k X :=
  Finsupp.lmapDomain ℤ ℤ (fun v : AffSimp k m => σ.comp (affMap v))

@[simp]
lemma affPush_single {k m : ℕ} {X : Type} [TopologicalSpace X] (σ : Sing m X)
    (v : AffSimp k m) (a : ℤ) :
    affPush σ (Finsupp.single v a) = Finsupp.single (σ.comp (affMap v)) a :=
  Finsupp.mapDomain_single

lemma singPush_affPush {k m : ℕ} {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (g : C(X, Y)) (σ : Sing m X) (c : AffChain k m) :
    singPush k g (affPush σ c) = affPush (g.comp σ) c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add f h hf hh => simp [map_add, hf, hh]
  | single v a => simp [ContinuousMap.comp_assoc]

lemma affPush_affChainMap {k m p : ℕ} {X : Type} [TopologicalSpace X]
    (σ : Sing p X) (w : AffSimp m p) (c : AffChain k m) :
    affPush σ (affChainMap w c) = affPush (σ.comp (affMap w)) c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add f h hf hh => simp [map_add, hf, hh]
  | single v a =>
    simp only [affChainMap_single, affPush_single]
    congr 1
    rw [← affMap_comp_affMap, ContinuousMap.comp_assoc]

lemma singBoundary_affPush {k m : ℕ} {X : Type} [TopologicalSpace X]
    (σ : Sing m X) (c : AffChain (k + 1) m) :
    singBoundary k X (affPush σ c) = affPush σ (affBoundary k m c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add f h hf hh => simp [map_add, hf, hh]
  | single v a =>
    simp only [affPush_single, singBoundary_single, affBoundary_single, map_zsmul, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [singFace, ContinuousMap.comp_assoc, affMap_comp_faceMap]

lemma affBoundary_affCone_zero {m : ℕ} (b : StdSimp m) (v : AffSimp 0 m) :
    affBoundary 0 m (affCone b (Finsupp.single v 1)) =
      Finsupp.single v 1 - Finsupp.single (fun _ => b) 1 := by
  rw [affCone_single, affBoundary_single, one_zsmul]
  rw [Fin.sum_univ_two]
  simp only [Fin.val_zero, pow_zero, one_zsmul, Fin.val_one, pow_one, neg_smul, sub_eq_add_neg]
  have h0 : affFace (0 : Fin 2) (affConeSimp b v) = v := by
    ext r j
    fin_cases r
    rfl
  have h1 : affFace (1 : Fin 2) (affConeSimp b v) = (fun _ => b) := by
    ext r j
    fin_cases r
    rfl
  rw [h0, h1]

lemma affBoundary_affCone_succ {k m : ℕ} (b : StdSimp m) (c : AffChain (k + 1) m) :
    affBoundary (k + 1) m (affCone b c) = c - affCone b (affBoundary k m c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg =>
    simp only [map_add, hf, hg]
    abel
  | single v a =>
    rw [affCone_single, affBoundary_single, affBoundary_single, map_zsmul, map_sum]
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, one_zsmul, Fin.val_succ, pow_succ,
      smul_add, sub_eq_add_neg]
    congr 1
    · have h0 : affFace (0 : Fin (k + 3)) (affConeSimp b v) = v := by
        ext r j; rfl
      rw [h0, Finsupp.smul_single, smul_eq_mul, mul_one]
    · rw [← smul_neg, ← Finset.sum_neg_distrib]
      refine congrArg (fun x : AffChain (k + 1) m => a • x) (Finset.sum_congr rfl fun i _ => ?_)
      simp only [map_zsmul, affCone_single]
      have hsucc : affFace i.succ (affConeSimp b v) = affConeSimp b (affFace i v) := by
        ext r j
        refine Fin.cases ?_ ?_ r
        · simp [affFace, affConeSimp, Fin.succAbove]
        · intro s
          have hidx : i.succ.succAbove s.succ = (i.succAbove s).succ := by
            apply Fin.ext
            simp only [Fin.succAbove, Fin.lt_def]
            split_ifs <;> simp only [Fin.val_succ, Fin.val_castSucc] at * <;> omega
          simp only [affFace, affConeSimp, hidx, Fin.cons_succ]
      rw [hsucc, mul_neg_one, neg_smul]

lemma affBoundary_comp_affBoundary (k m : ℕ) (c : AffChain (k + 2) m) :
    affBoundary k m (affBoundary (k + 1) m c) = 0 := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp [map_add, hf, hg]
  | single v a =>
    rw [affBoundary_single, map_zsmul, map_sum]
    simp only [map_zsmul]
    suffices h : ∑ i : Fin (k + 3), (-1 : ℤ) ^ i.val •
        affBoundary k m (Finsupp.single (affFace i v) (1 : ℤ)) = 0 by
      rw [h, smul_zero]
    simp only [affBoundary_single, Finset.smul_sum, smul_smul, one_mul]
    rw [← Finset.sum_product']
    have hsplit := Finset.sum_filter_add_sum_filter_not (s := Finset.univ (α := Fin (k + 3) × Fin (k + 2)))
      (p := fun p : Fin (k + 3) × Fin (k + 2) => p.1 ≤ p.2.castSucc)
      (f := fun p => ((-1 : ℤ) ^ p.1.val * (-1 : ℤ) ^ p.2.val) •
        Finsupp.single (affFace p.2 (affFace p.1 v)) (1 : ℤ))
    have hprod : (Finset.univ : Finset (Fin (k + 3))) ×ˢ (Finset.univ : Finset (Fin (k + 2))) =
        Finset.univ := Finset.univ_product_univ
    rw [hprod]
    rw [← hsplit]
    let swap : Fin (k + 3) × Fin (k + 2) → Fin (k + 3) × Fin (k + 2) :=
      fun p => (p.2.succ, if h : p.1.val < k + 2 then ⟨p.1.val, h⟩ else 0)
    have hbij : ∑ p ∈ Finset.univ.filter (fun p : Fin (k + 3) × Fin (k + 2) => p.1 ≤ p.2.castSucc),
        ((-1 : ℤ) ^ p.1.val * (-1 : ℤ) ^ p.2.val) •
          Finsupp.single (affFace p.2 (affFace p.1 v)) (1 : ℤ) =
      -(∑ q ∈ Finset.univ.filter (fun p : Fin (k + 3) × Fin (k + 2) => ¬ p.1 ≤ p.2.castSucc),
        ((-1 : ℤ) ^ q.1.val * (-1 : ℤ) ^ q.2.val) •
          Finsupp.single (affFace q.2 (affFace q.1 v)) (1 : ℤ)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_nbij swap ?_ ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        have hlt : p.1.val < k + 2 := lt_of_le_of_lt hp p.2.isLt
        have hp' : p.1.val ≤ p.2.val := Fin.le_def.mp hp
        simp only [swap, hlt, ↓reduceDIte, Fin.le_def, Fin.val_succ, Fin.val_castSucc]
        omega
      · intro p₁ hp₁ p₂ hp₂ heq
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
        have h1 : p₁.1.val < k + 2 := lt_of_le_of_lt hp₁ p₁.2.isLt
        have h2 : p₂.1.val < k + 2 := lt_of_le_of_lt hp₂ p₂.2.isLt
        have hf1 : p₁.2.succ = p₂.2.succ := congrArg Prod.fst heq
        have hf2 := congrArg (fun x => x.2.val) heq
        simp only [swap, h1, h2, ↓reduceDIte] at hf2
        exact Prod.ext (Fin.ext hf2) (Fin.succ_injective _ hf1)
      · intro q hq
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hq
        have hq' : q.2.val < q.1.val := Fin.lt_def.mp hq
        let p : Fin (k + 3) × Fin (k + 2) := (q.2.castSucc, ⟨q.1.val - 1, by omega⟩)
        refine ⟨p, ?_, ?_⟩
        · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, p, Fin.le_def,
            Fin.val_castSucc]
          omega
        · apply Prod.ext
          · apply Fin.ext; simp only [swap, p, Fin.val_succ]; omega
          · apply Fin.ext; simp only [swap, p, Fin.val_castSucc, q.2.isLt, ↓reduceDIte]
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        have hlt : p.1.val < k + 2 := lt_of_le_of_lt hp p.2.isLt
        have hp' : p.1.val ≤ p.2.val := Fin.le_def.mp hp
        simp only [swap, hlt, ↓reduceDIte]
        have hface : affFace p.2 (affFace p.1 v) =
            affFace ⟨p.1.val, hlt⟩ (affFace p.2.succ v) := by
          funext r
          change v (p.1.succAbove (p.2.succAbove r)) =
            v (p.2.succ.succAbove ((⟨p.1.val, hlt⟩ : Fin (k + 2)).succAbove r))
          congr 1
          apply Fin.ext
          simp only [Fin.succAbove, Fin.lt_def]
          split_ifs <;> simp only [Fin.val_succ, Fin.val_castSucc] at * <;> omega
        rw [hface, ← neg_smul]
        congr 1
        simp only [Fin.val_succ, pow_succ]
        ring
    rw [hbij, neg_add_cancel]

/-- Affine barycentric subdivision operator `affSd`. -/
def affSd : ∀ (k m : ℕ), AffChain k m →ₗ[ℤ] AffChain k m
  | 0, _ => LinearMap.id
  | k + 1, m =>
    Finsupp.lift (AffChain (k + 1) m) ℤ (AffSimp (k + 1) m) fun v =>
      affCone (affBary v) (affSd k m (affBoundary k m (Finsupp.single v 1)))

/-- Affine chain homotopy `affT` between `affSd` and `id`. -/
def affT : ∀ (k m : ℕ), AffChain k m →ₗ[ℤ] AffChain (k + 1) m
  | 0, _ => 0
  | k + 1, m =>
    Finsupp.lift (AffChain (k + 2) m) ℤ (AffSimp (k + 1) m) fun v =>
      affCone (affBary v)
        (affSd (k + 1) m (Finsupp.single v 1) - Finsupp.single v 1 -
          affT k m (affBoundary k m (Finsupp.single v 1)))

lemma affSd_zero (m : ℕ) (c : AffChain 0 m) : affSd 0 m c = c := rfl

lemma affSd_succ_single (k m : ℕ) (v : AffSimp (k + 1) m) :
    affSd (k + 1) m (Finsupp.single v 1) =
      affCone (affBary v) (affSd k m (affBoundary k m (Finsupp.single v 1))) := by
  simp [affSd]

lemma affT_zero (m : ℕ) (c : AffChain 0 m) : affT 0 m c = 0 := rfl

lemma affT_succ_single (k m : ℕ) (v : AffSimp (k + 1) m) :
    affT (k + 1) m (Finsupp.single v 1) =
      affCone (affBary v)
        (affSd (k + 1) m (Finsupp.single v 1) - Finsupp.single v 1 -
          affT k m (affBoundary k m (Finsupp.single v 1))) := by
  simp [affT]

lemma affBoundary_affSd : ∀ (k m : ℕ) (c : AffChain (k + 1) m),
    affBoundary k m (affSd (k + 1) m c) = affSd k m (affBoundary k m c)
  | 0, m, c => by
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add f g hf hg => simp [map_add, hf, hg]
    | single v a =>
      have h1 : Finsupp.single v a = a • Finsupp.single v 1 := by simp
      rw [h1, map_zsmul, map_zsmul, map_zsmul, map_zsmul]
      congr 1
      rw [affSd_succ_single, affSd_zero, affBoundary_single, one_zsmul,
        Fin.sum_univ_two]
      simp only [Fin.val_zero, pow_zero, one_zsmul, Fin.val_one, pow_one, neg_smul,
        map_add, map_neg, affBoundary_affCone_zero]
      abel
  | k + 1, m, c => by
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add f g hf hg => simp [map_add, hf, hg]
    | single v a =>
      have h1 : Finsupp.single v a = a • Finsupp.single v 1 := by simp
      rw [h1, map_zsmul, map_zsmul, map_zsmul, map_zsmul]
      congr 1
      rw [affSd_succ_single, affBoundary_affCone_succ,
        affBoundary_affSd k m (affBoundary (k + 1) m (Finsupp.single v 1)),
        affBoundary_comp_affBoundary, map_zero, map_zero, sub_zero]

lemma affBoundary_affT : ∀ (k m : ℕ) (c : AffChain k m),
    (match k with
    | 0 => affBoundary 0 m (affT 0 m c)
    | k' + 1 => affBoundary (k' + 1) m (affT (k' + 1) m c) + affT k' m (affBoundary k' m c)) =
      affSd k m c - c
  | 0, m, c => by simp [affT_zero, affSd_zero]
  | k + 1, m, c => by
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add f g hf hg =>
      dsimp only at hf hg ⊢
      simp only [map_add]
      calc (affBoundary (k + 1) m (affT (k + 1) m f) + affBoundary (k + 1) m (affT (k + 1) m g)) +
            (affT k m (affBoundary k m f) + affT k m (affBoundary k m g))
          = (affBoundary (k + 1) m (affT (k + 1) m f) + affT k m (affBoundary k m f)) +
            (affBoundary (k + 1) m (affT (k + 1) m g) + affT k m (affBoundary k m g)) := by abel
        _ = (affSd (k + 1) m f - f) + (affSd (k + 1) m g - g) := by rw [hf, hg]
        _ = affSd (k + 1) m f + affSd (k + 1) m g - (f + g) := by abel
    | single v a =>
      dsimp only
      have h1 : Finsupp.single v a = a • Finsupp.single v 1 := by simp
      rw [h1]
      simp only [map_zsmul, ← smul_add, ← smul_sub]
      congr 1
      rw [affT_succ_single, affBoundary_affCone_succ]
      have hkill : affBoundary k m (affSd (k + 1) m (Finsupp.single v 1) - Finsupp.single v 1 -
          affT k m (affBoundary k m (Finsupp.single v 1))) = 0 := by
        simp only [map_sub, affBoundary_affSd]
        cases k with
        | zero => simp [affT_zero, affSd_zero]
        | succ k' =>
          have hih := affBoundary_affT (k' + 1) m (affBoundary (k' + 1) m (Finsupp.single v 1))
          dsimp only at hih
          rw [affBoundary_comp_affBoundary, map_zero, add_zero] at hih
          rw [hih]
          abel
      rw [hkill, map_zero, sub_zero]
      abel

lemma affChainMap_affSd : ∀ (k m p : ℕ) (w : AffSimp m p) (c : AffChain k m),
    affChainMap w (affSd k m c) = affSd k p (affChainMap w c)
  | 0, _, _, _, _ => rfl
  | k + 1, m, p, w, c => by
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add f g hf hg => simp [map_add, hf, hg]
    | single v a =>
      have h1 : Finsupp.single v a = a • Finsupp.single v 1 := by simp
      rw [h1, map_zsmul, map_zsmul, map_zsmul, map_zsmul]
      congr 1
      rw [affSd_succ_single, affChainMap_affCone, affMap_affBary,
        affChainMap_affSd k m p w, affChainMap_affBoundary, affChainMap_single, affSd_succ_single]

lemma affChainMap_affT : ∀ (k m p : ℕ) (w : AffSimp m p) (c : AffChain k m),
    affChainMap w (affT k m c) = affT k p (affChainMap w c)
  | 0, _, _, _, _ => by simp [affT_zero]
  | k + 1, m, p, w, c => by
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add f g hf hg => simp [map_add, hf, hg]
    | single v a =>
      have h1 : Finsupp.single v a = a • Finsupp.single v 1 := by simp
      rw [h1, map_zsmul, map_zsmul, map_zsmul, map_zsmul]
      congr 1
      simp only [affT_succ_single, affChainMap_affCone, affMap_affBary, map_sub,
        affChainMap_affSd, affChainMap_affT k m p w, affChainMap_affBoundary, affChainMap_single]

/-! ### Part 2: Mesh shrinkage and small simplices theorem -/

lemma dist_affBary_le {k m : ℕ} (v : AffSimp (k + 1) m) {D : ℝ} (hD : 0 ≤ D)
    (_hv : ∀ r s, dist (v r) (v s) ≤ D) (x : StdSimp m)
    (hx : ∀ r, dist (v r) x ≤ D) (hx0 : ∃ r₀, dist (v r₀) x = 0) :
    dist (affBary v) x ≤ (((k : ℝ) + 1) / ((k : ℝ) + 2)) * D := by
  obtain ⟨r₀, hr₀⟩ := hx0
  -- In `StdSimp m`, `dist a b = dist a.1 b.1 = ‖a.1 - b.1‖ = sup_j |a.1 j - b.1 j|`
  rw [Subtype.dist_eq, dist_eq_norm, pi_norm_le_iff_of_nonneg (by positivity)]
  intro j
  have hden : (0 : ℝ) < (k : ℝ) + 2 := by positivity
  have hsum : (affBary v).1 j - x.1 j =
      (∑ r : Fin (k + 2), ((v r).1 j - x.1 j)) / ((k : ℝ) + 2) := by
    have hval : (affBary v).1 j = (∑ r : Fin (k + 2), (v r).1 j) / ((k : ℝ) + 2) := by
      simp [affBary]; ring
    have hxsum : ∑ _r : Fin (k + 2), x.1 j = x.1 j * ((k : ℝ) + 2) := by
      simp [Finset.sum_const, nsmul_eq_mul, mul_comm]
    rw [hval, Finset.sum_sub_distrib, sub_div, hxsum, mul_div_cancel_right₀ _ (ne_of_gt hden)]
  rw [Pi.sub_apply, Real.norm_eq_abs, hsum, abs_div, abs_of_pos hden, div_le_iff₀ hden]
  have hzero : (v r₀).1 j - x.1 j = 0 := by
    have heq : (v r₀).1 = x.1 := Subtype.ext_iff.mp (dist_eq_zero.mp hr₀)
    rw [heq, sub_self]
  have hsplit : ∑ r : Fin (k + 2), ((v r).1 j - x.1 j) =
      ∑ r ∈ Finset.univ.erase r₀, ((v r).1 j - x.1 j) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r₀), hzero, zero_add]
  rw [hsplit]
  calc |∑ r ∈ Finset.univ.erase r₀, ((v r).1 j - x.1 j)|
      ≤ ∑ r ∈ Finset.univ.erase r₀, |(v r).1 j - x.1 j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _r ∈ Finset.univ.erase r₀, D := by
        refine Finset.sum_le_sum fun r _ => ?_
        have hle := hx r
        rw [Subtype.dist_eq, dist_eq_norm] at hle
        exact le_trans (by simpa [Real.norm_eq_abs] using norm_le_pi_norm ((v r).1 - x.1) j) hle
    _ = ((k : ℝ) + 1) * D := by
        simp only [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ r₀),
          Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel, nsmul_eq_mul, Nat.cast_add,
          Nat.cast_one]
    _ = (((k : ℝ) + 1) / ((k : ℝ) + 2)) * D * ((k : ℝ) + 2) := by field_simp

lemma dist_affMap_le {k m : ℕ} (v : AffSimp k m) (x : StdSimp m) {D : ℝ} (hD : 0 ≤ D)
    (hv : ∀ r, dist (v r) x ≤ D) (t : StdSimp k) :
    dist (affMap v t) x ≤ D := by
  rw [Subtype.dist_eq, dist_eq_norm, pi_norm_le_iff_of_nonneg hD]
  intro j
  have hsub : (affMap v t).1 j - x.1 j = ∑ r : Fin (k + 1), t.1 r * ((v r).1 j - x.1 j) := by
    simp only [affMap, ContinuousMap.coe_mk, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
      t.2.2, one_mul]
  rw [Pi.sub_apply, Real.norm_eq_abs, hsub]
  calc |∑ r : Fin (k + 1), t.1 r * ((v r).1 j - x.1 j)|
      ≤ ∑ r : Fin (k + 1), |t.1 r * ((v r).1 j - x.1 j)| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ r : Fin (k + 1), t.1 r * |(v r).1 j - x.1 j| := by
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [abs_mul, abs_of_nonneg (t.2.1 r)]
    _ ≤ ∑ r : Fin (k + 1), t.1 r * D := by
        refine Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left ?_ (t.2.1 r)
        have hle := hv r
        rw [Subtype.dist_eq, dist_eq_norm] at hle
        exact le_trans (by simpa [Real.norm_eq_abs] using norm_le_pi_norm ((v r).1 - x.1) j) hle
    _ = D := by rw [← Finset.sum_mul, t.2.2, one_mul]

lemma affSd_support_in_range : ∀ (k m : ℕ) (v : AffSimp k m) (w : AffSimp k m),
    w ∈ (affSd k m (Finsupp.single v 1)).support →
      ∀ r, ∃ t : StdSimp k, w r = affMap v t
  | 0, m, v, w, hw, r => by
    rw [affSd_zero] at hw
    have hweq : w = v := Finset.mem_singleton.mp (Finsupp.support_single_subset hw)
    rw [hweq]
    refine ⟨stdVerts 0 0, ?_⟩
    fin_cases r
    ext j
    simp [affMap, stdVerts]
  | k + 1, m, v, w, hw, r => by
    classical
    rw [affSd_succ_single] at hw
    have hcone := Finsupp.mapDomain_support hw
    simp only [Finset.mem_image] at hcone
    obtain ⟨u, hu, rfl⟩ := hcone
    refine Fin.cases ?_ ?_ r
    · -- `r = 0`: `affBary v = affMap v (affBary (stdVerts (k + 1)))`
      refine ⟨affBary (stdVerts (k + 1)), ?_⟩
      change affBary v = affMap v (affBary (stdVerts (k + 1)))
      rw [affMap_affBary]
      congr 1
      ext s j
      simp [affMap, stdVerts]
    · intro s
      rw [affBoundary_single, one_zsmul, map_sum] at hu
      have hmem_sum := Finsupp.support_finsetSum hu
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and] at hmem_sum
      obtain ⟨i, hi⟩ := hmem_sum
      rw [map_zsmul] at hi
      have hi' : u ∈ (affSd k m (Finsupp.single (affFace i v) 1)).support :=
        Finsupp.support_smul hi
      obtain ⟨t, ht⟩ := affSd_support_in_range k m (affFace i v) u hi' s
      refine ⟨faceMap i t, ?_⟩
      change u s = affMap v (faceMap i t)
      rw [ht]
      exact (congrFun (congrArg DFunLike.coe (affMap_comp_faceMap i v)) t).symm

lemma affSd_dist_le : ∀ (k m : ℕ) (v : AffSimp k m) {D : ℝ} (_hD : 0 ≤ D)
    (_hv : ∀ r s, dist (v r) (v s) ≤ D) (w : AffSimp k m),
    w ∈ (affSd k m (Finsupp.single v 1)).support →
      ∀ r s, dist (w r) (w s) ≤ ((k : ℝ) / ((k : ℝ) + 1)) * D
  | 0, m, v, D, _hD, _, w, hw, r, s => by
    fin_cases r; fin_cases s
    simp [dist_self]
  | k + 1, m, v, D, hD, hv, w, hw, r, s => by
    classical
    rw [affSd_succ_single] at hw
    have hcone := Finsupp.mapDomain_support hw
    simp only [Finset.mem_image] at hcone
    obtain ⟨u, hu, rfl⟩ := hcone
    rw [affBoundary_single, one_zsmul, map_sum] at hu
    have hmem_sum := Finsupp.support_finsetSum hu
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and] at hmem_sum
    obtain ⟨i, hi⟩ := hmem_sum
    rw [map_zsmul] at hi
    have hi' : u ∈ (affSd k m (Finsupp.single (affFace i v) 1)).support :=
      Finsupp.support_smul hi
    have hface_diam : ∀ a b, dist (affFace i v a) (affFace i v b) ≤ D :=
      fun a b => hv (i.succAbove a) (i.succAbove b)
    have hratio : ((k : ℝ) / ((k : ℝ) + 1)) ≤ (((k : ℝ) + 1) / ((k : ℝ) + 2)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have hbary_u : ∀ a : Fin (k + 1),
        dist (affBary v) (u a) ≤ (((k : ℝ) + 1) / ((k : ℝ) + 2)) * D := by
      intro a
      obtain ⟨t, ht⟩ := affSd_support_in_range k m (affFace i v) u hi' a
      rw [ht]
      rw [dist_comm]
      refine dist_affMap_le (affFace i v) (affBary v) (by positivity) (fun b => ?_) t
      rw [dist_comm]
      exact dist_affBary_le v hD hv (affFace i v b)
        (fun c => hv c (i.succAbove b)) ⟨i.succAbove b, dist_self _⟩
    have hcast : ((k + 1 : ℕ) : ℝ) / (((k + 1 : ℕ) : ℝ) + 1) = ((k : ℝ) + 1) / ((k : ℝ) + 2) := by
      push_cast; ring
    rw [hcast]
    refine Fin.cases ?_ ?_ r <;> refine Fin.cases ?_ ?_ s
    · simp only [affConeSimp, Fin.cons_zero, dist_self]; positivity
    · intro b; simpa [affConeSimp] using hbary_u b
    · intro a; rw [dist_comm]; simpa [affConeSimp] using hbary_u a
    · intro a b
      have hub := affSd_dist_le k m (affFace i v) hD hface_diam u hi' b a
      exact le_trans hub (mul_le_mul_of_nonneg_right hratio hD)

lemma affSd_iter_dist_le (k m : ℕ) : ∀ (j : ℕ) (v : AffSimp k m) {D : ℝ} (_hD : 0 ≤ D)
    (_hv : ∀ r s, dist (v r) (v s) ≤ D) (w : AffSimp k m),
    w ∈ ((affSd k m)^[j] (Finsupp.single v 1)).support →
      ∀ r s, dist (w r) (w s) ≤ ((k : ℝ) / ((k : ℝ) + 1)) ^ j * D
  | 0, v, D, _, hv, w, hw, r, s => by
    simp only [Function.iterate_zero, id_eq, pow_zero, one_mul] at hw ⊢
    have hweq : w = v := Finset.mem_singleton.mp (Finsupp.support_single_subset hw)
    rw [hweq]; exact hv r s
  | j + 1, v, D, hD, hv, w, hw, r, s => by
    classical
    rw [Function.iterate_succ_apply'] at hw
    have hsum : (affSd k m) ((affSd k m)^[j] (Finsupp.single v 1)) =
        ((affSd k m)^[j] (Finsupp.single v 1)).sum fun u a => a • affSd k m (Finsupp.single u 1) := by
      conv_lhs => rw [← Finsupp.sum_single ((affSd k m)^[j] (Finsupp.single v 1))]
      rw [map_finsuppSum]
      refine Finsupp.sum_congr fun u _ => ?_
      have h1 : Finsupp.single u (((affSd k m)^[j] (Finsupp.single v 1)) u) =
          (((affSd k m)^[j] (Finsupp.single v 1)) u) • Finsupp.single u 1 := by simp
      rw [h1, map_zsmul]
    rw [hsum] at hw
    have hmem := Finsupp.support_sum hw
    simp only [Finset.mem_biUnion] at hmem
    obtain ⟨u, hu, hwu⟩ := hmem
    have hwu' : w ∈ (affSd k m (Finsupp.single u 1)).support := Finsupp.support_smul hwu
    have hu_diam := affSd_iter_dist_le k m j v hD hv u hu
    have hw_diam := affSd_dist_le k m u (by positivity) hu_diam w hwu' r s
    calc dist (w r) (w s)
        ≤ ((k : ℝ) / ((k : ℝ) + 1)) * (((k : ℝ) / ((k : ℝ) + 1)) ^ j * D) := hw_diam
      _ = ((k : ℝ) / ((k : ℝ) + 1)) ^ (j + 1) * D := by rw [pow_succ']; ring

/-! ### Part 3: Singular subdivision `singSd`, homotopy `singT`, and small-simplices theorem -/

/-- Barycentric subdivision on singular `k`-chains. -/
def singSd (k : ℕ) (X : Type) [TopologicalSpace X] : SChain k X →ₗ[ℤ] SChain k X :=
  Finsupp.lift (SChain k X) ℤ (Sing k X) fun σ =>
    affPush σ (affSd k k (Finsupp.single (stdVerts k) 1))

/-- Chain homotopy `T` between `singSd` and `id` on singular chains. -/
def singT (k : ℕ) (X : Type) [TopologicalSpace X] : SChain k X →ₗ[ℤ] SChain (k + 1) X :=
  Finsupp.lift (SChain (k + 1) X) ℤ (Sing k X) fun σ =>
    affPush σ (affT k k (Finsupp.single (stdVerts k) 1))

lemma singSd_single (k : ℕ) (X : Type) [TopologicalSpace X] (σ : Sing k X) :
    singSd k X (Finsupp.single σ 1) = affPush σ (affSd k k (Finsupp.single (stdVerts k) 1)) := by
  simp [singSd]

lemma singT_single (k : ℕ) (X : Type) [TopologicalSpace X] (σ : Sing k X) :
    singT k X (Finsupp.single σ 1) = affPush σ (affT k k (Finsupp.single (stdVerts k) 1)) := by
  simp [singT]

lemma singSd_affPush {k m : ℕ} {X : Type} [TopologicalSpace X] (σ : Sing m X) (c : AffChain k m) :
    singSd k X (affPush σ c) = affPush σ (affSd k m c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp [map_add, hf, hg]
  | single v a =>
    have h1 : Finsupp.single v a = a • Finsupp.single v 1 := by simp
    rw [h1, map_zsmul, map_zsmul, map_zsmul, map_zsmul]
    congr 1
    rw [affPush_single, singSd_single, ← affPush_affChainMap, affChainMap_affSd, affChainMap_single]
    congr 3
    ext r j
    change (affMap v (stdVerts k r)).1 j = (v r).1 j
    simp [affMap, stdVerts]

lemma singT_affPush {k m : ℕ} {X : Type} [TopologicalSpace X] (σ : Sing m X) (c : AffChain k m) :
    singT k X (affPush σ c) = affPush σ (affT k m c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp [map_add, hf, hg]
  | single v a =>
    have h1 : Finsupp.single v a = a • Finsupp.single v 1 := by simp
    rw [h1, map_zsmul, map_zsmul, map_zsmul, map_zsmul]
    congr 1
    rw [affPush_single, singT_single, ← affPush_affChainMap, affChainMap_affT, affChainMap_single]
    congr 3
    ext r j
    change (affMap v (stdVerts k r)).1 j = (v r).1 j
    simp [affMap, stdVerts]

lemma singSd_iter_single (k : ℕ) (X : Type) [TopologicalSpace X] (σ : Sing k X) :
    ∀ j : ℕ, (singSd k X)^[j] (Finsupp.single σ 1) =
      affPush σ ((affSd k k)^[j] (Finsupp.single (stdVerts k) 1))
  | 0 => by
    simp only [Function.iterate_zero, id_eq, affPush_single, affMap_stdVerts, ContinuousMap.comp_id]
  | j + 1 => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', singSd_iter_single k X σ j,
      singSd_affPush]

lemma singBoundary_singSd (k : ℕ) (X : Type) [TopologicalSpace X] (c : SChain (k + 1) X) :
    singBoundary k X (singSd (k + 1) X c) = singSd k X (singBoundary k X c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp [map_add, hf, hg]
  | single σ a =>
    have h1 : Finsupp.single σ a = a • Finsupp.single σ 1 := by simp
    rw [h1, map_zsmul, map_zsmul, map_zsmul, map_zsmul]
    congr 1
    have hpush : Finsupp.single σ 1 = affPush σ (Finsupp.single (stdVerts (k + 1)) 1) := by
      rw [affPush_single, affMap_stdVerts, ContinuousMap.comp_id]
    rw [hpush, singSd_affPush, singBoundary_affPush, affBoundary_affSd, singBoundary_affPush,
      singSd_affPush]

lemma singBoundary_singT (k : ℕ) (X : Type) [TopologicalSpace X] (c : SChain k X) :
    (match k with
    | 0 => singBoundary 0 X (singT 0 X c)
    | k' + 1 => singBoundary (k' + 1) X (singT (k' + 1) X c) + singT k' X (singBoundary k' X c)) =
      singSd k X c - c := by
  induction c using Finsupp.induction_linear with
  | zero => cases k <;> simp
  | add f g hf hg =>
    cases k with
    | zero =>
      simp only [map_add] at hf hg ⊢
      rw [hf, hg]; abel
    | succ k' =>
      simp only [map_add] at hf hg ⊢
      calc (singBoundary (k' + 1) X (singT (k' + 1) X f) +
              singBoundary (k' + 1) X (singT (k' + 1) X g)) +
            (singT k' X (singBoundary k' X f) + singT k' X (singBoundary k' X g))
          = (singBoundary (k' + 1) X (singT (k' + 1) X f) + singT k' X (singBoundary k' X f)) +
            (singBoundary (k' + 1) X (singT (k' + 1) X g) + singT k' X (singBoundary k' X g)) := by
              abel
        _ = (singSd (k' + 1) X f - f) + (singSd (k' + 1) X g - g) := by rw [hf, hg]
        _ = singSd (k' + 1) X f + singSd (k' + 1) X g - (f + g) := by abel
  | single σ a =>
    have h1 : Finsupp.single σ a = a • Finsupp.single σ 1 := by simp
    have hpush : Finsupp.single σ 1 = affPush σ (Finsupp.single (stdVerts k) 1) := by
      rw [affPush_single, affMap_stdVerts, ContinuousMap.comp_id]
    cases k with
    | zero =>
      dsimp only
      rw [h1, map_zsmul, map_zsmul, map_zsmul, ← smul_sub]
      congr 1
      have haff := affBoundary_affT 0 0 (Finsupp.single (stdVerts 0) 1)
      dsimp only at haff
      rw [hpush, singT_affPush, singBoundary_affPush, singSd_affPush, ← map_sub, haff]
    | succ k' =>
      dsimp only
      rw [h1]
      simp only [map_zsmul, ← smul_add, ← smul_sub]
      congr 1
      have haff := affBoundary_affT (k' + 1) (k' + 1) (Finsupp.single (stdVerts (k' + 1)) 1)
      dsimp only at haff
      rw [hpush, singT_affPush, singBoundary_affPush, singBoundary_affPush, singT_affPush,
        singSd_affPush, ← map_add, ← map_sub, haff]

/-- Iterated chain homotopy `D_m = ∑_{j < m} T ∘ S^j`. -/
def singD (k : ℕ) (X : Type) [TopologicalSpace X] (m : ℕ) :
    SChain k X →ₗ[ℤ] SChain (k + 1) X :=
  ∑ j ∈ Finset.range m, (singT k X).comp ((singSd k X) ^ j)

lemma singSd_pow_apply (k : ℕ) (X : Type) [TopologicalSpace X] (j : ℕ) (c : SChain k X) :
    ((singSd k X) ^ j) c = (singSd k X)^[j] c := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [pow_succ', Function.iterate_succ_apply', Module.End.mul_apply, ih]

lemma singBoundary_singSd_pow (k : ℕ) (X : Type) [TopologicalSpace X] (j : ℕ)
    (c : SChain (k + 1) X) :
    singBoundary k X (((singSd (k + 1) X) ^ j) c) = ((singSd k X) ^ j) (singBoundary k X c) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [pow_succ', Module.End.mul_apply, singBoundary_singSd, ih]

lemma singBoundary_singD (k : ℕ) (X : Type) [TopologicalSpace X] (m : ℕ) (c : SChain k X) :
    (match k with
    | 0 => singBoundary 0 X (singD 0 X m c)
    | k' + 1 => singBoundary (k' + 1) X (singD (k' + 1) X m c) +
        singD k' X m (singBoundary k' X c)) =
      ((singSd k X) ^ m) c - c := by
  induction m with
  | zero => cases k <;> simp [singD]
  | succ m ih =>
    have hstep : ∀ (r : ℕ) (x : SChain r X),
        singD r X (m + 1) x = singD r X m x + singT r X (((singSd r X) ^ m) x) := fun r x => by
      simp [singD, Finset.sum_range_succ]
    cases k with
    | zero =>
      dsimp only at ih ⊢
      have hT0 := singBoundary_singT 0 X (((singSd 0 X) ^ m) c)
      dsimp only at hT0
      rw [hstep 0 c, map_add, ih, hT0, pow_succ', Module.End.mul_apply]
      abel
    | succ k' =>
      dsimp only at ih ⊢
      have hTk := singBoundary_singT (k' + 1) X (((singSd (k' + 1) X) ^ m) c)
      dsimp only at hTk
      rw [hstep (k' + 1) c, hstep k' (singBoundary k' X c), map_add,
        ← singBoundary_singSd_pow k' X m c]
      calc (singBoundary (k' + 1) X (singD (k' + 1) X m c) +
              singBoundary (k' + 1) X (singT (k' + 1) X (((singSd (k' + 1) X) ^ m) c))) +
            (singD k' X m (singBoundary k' X c) +
              singT k' X (singBoundary k' X (((singSd (k' + 1) X) ^ m) c)))
          = (singBoundary (k' + 1) X (singD (k' + 1) X m c) + singD k' X m (singBoundary k' X c)) +
            (singBoundary (k' + 1) X (singT (k' + 1) X (((singSd (k' + 1) X) ^ m) c)) +
              singT k' X (singBoundary k' X (((singSd (k' + 1) X) ^ m) c))) := by abel
        _ = (((singSd (k' + 1) X) ^ m) c - c) +
            (singSd (k' + 1) X (((singSd (k' + 1) X) ^ m) c) -
              ((singSd (k' + 1) X) ^ m) c) := by rw [ih, hTk]
        _ = ((singSd (k' + 1) X) ^ (m + 1)) c - c := by
            rw [pow_succ', Module.End.mul_apply]; abel

/-! ### Small chains for an open cover `{U, V}` -/

/-- A singular chain is `{U, V}`-small if every simplex in its support lands inside `U` or `V`. -/
def IsSmall {k : ℕ} {X : Type} [TopologicalSpace X] (U V : Set X) (c : SChain k X) : Prop :=
  ∀ σ ∈ c.support, Set.range σ ⊆ U ∨ Set.range σ ⊆ V

lemma isSmall_zero {k : ℕ} {X : Type} [TopologicalSpace X] (U V : Set X) :
    IsSmall U V (0 : SChain k X) := by
  intro σ hσ; simp at hσ

lemma isSmall_add {k : ℕ} {X : Type} [TopologicalSpace X] {U V : Set X} {c₁ c₂ : SChain k X}
    (h₁ : IsSmall U V c₁) (h₂ : IsSmall U V c₂) : IsSmall U V (c₁ + c₂) := by
  classical
  intro σ hσ
  rcases Finset.mem_union.mp (Finsupp.support_add hσ) with h | h
  · exact h₁ σ h
  · exact h₂ σ h

lemma isSmall_neg {k : ℕ} {X : Type} [TopologicalSpace X] {U V : Set X} {c : SChain k X}
    (h : IsSmall U V c) : IsSmall U V (-c) := by
  intro σ hσ
  rw [Finsupp.support_neg] at hσ
  exact h σ hσ

lemma isSmall_sub {k : ℕ} {X : Type} [TopologicalSpace X] {U V : Set X} {c₁ c₂ : SChain k X}
    (h₁ : IsSmall U V c₁) (h₂ : IsSmall U V c₂) : IsSmall U V (c₁ - c₂) := by
  rw [sub_eq_add_neg]; exact isSmall_add h₁ (isSmall_neg h₂)

lemma isSmall_zsmul {k : ℕ} {X : Type} [TopologicalSpace X] {U V : Set X} (a : ℤ)
    {c : SChain k X} (h : IsSmall U V c) : IsSmall U V (a • c) :=
  fun σ hσ => h σ (Finsupp.support_smul hσ)

lemma isSmall_affPush {k m : ℕ} {X : Type} [TopologicalSpace X] {U V : Set X}
    {σ : Sing m X} (hσ : Set.range σ ⊆ U ∨ Set.range σ ⊆ V) (c : AffChain k m) :
    IsSmall U V (affPush σ c) := by
  classical
  intro τ hτ
  have hmem := Finsupp.mapDomain_support hτ
  simp only [Finset.mem_image] at hmem
  obtain ⟨v, _, rfl⟩ := hmem
  have hsub : Set.range (σ.comp (affMap v)) ⊆ Set.range σ := by
    rintro _ ⟨t, rfl⟩; exact ⟨affMap v t, rfl⟩
  exact hσ.imp (Subset.trans hsub) (Subset.trans hsub)

lemma isSmall_singSd {k : ℕ} {X : Type} [TopologicalSpace X] {U V : Set X} {c : SChain k X}
    (h : IsSmall U V c) : IsSmall U V (singSd k X c) := by
  classical
  have hsum : singSd k X c = c.sum fun σ a => a • singSd k X (Finsupp.single σ 1) := by
    conv_lhs => rw [← Finsupp.sum_single c]
    rw [map_finsuppSum]
    refine Finsupp.sum_congr fun σ _ => ?_
    have h1 : Finsupp.single σ (c σ) = (c σ) • Finsupp.single σ 1 := by simp
    rw [h1, map_zsmul]
  rw [hsum]
  intro τ hτ
  have hmem := Finsupp.support_sum hτ
  simp only [Finset.mem_biUnion] at hmem
  obtain ⟨σ, hσ, hτσ⟩ := hmem
  rw [singSd_single] at hτσ
  exact isSmall_zsmul (c σ) (isSmall_affPush (h σ hσ) _) τ hτσ

lemma isSmall_singT {k : ℕ} {X : Type} [TopologicalSpace X] {U V : Set X} {c : SChain k X}
    (h : IsSmall U V c) : IsSmall U V (singT k X c) := by
  classical
  have hsum : singT k X c = c.sum fun σ a => a • singT k X (Finsupp.single σ 1) := by
    conv_lhs => rw [← Finsupp.sum_single c]
    rw [map_finsuppSum]
    refine Finsupp.sum_congr fun σ _ => ?_
    have h1 : Finsupp.single σ (c σ) = (c σ) • Finsupp.single σ 1 := by simp
    rw [h1, map_zsmul]
  rw [hsum]
  intro τ hτ
  have hmem := Finsupp.support_sum hτ
  simp only [Finset.mem_biUnion] at hmem
  obtain ⟨σ, hσ, hτσ⟩ := hmem
  rw [singT_single] at hτσ
  exact isSmall_zsmul (c σ) (isSmall_affPush (h σ hσ) _) τ hτσ

lemma isSmall_singSd_pow {k : ℕ} {X : Type} [TopologicalSpace X] {U V : Set X} (j : ℕ)
    {c : SChain k X} (h : IsSmall U V c) : IsSmall U V (((singSd k X) ^ j) c) := by
  induction j with
  | zero => exact h
  | succ j ih =>
    rw [pow_succ', Module.End.mul_apply]
    exact isSmall_singSd ih

lemma isSmall_singD {k : ℕ} {X : Type} [TopologicalSpace X] {U V : Set X} (m : ℕ)
    {c : SChain k X} (h : IsSmall U V c) : IsSmall U V (singD k X m c) := by
  have hsum : singD k X m c = ∑ j ∈ Finset.range m, singT k X (((singSd k X) ^ j) c) := by
    simp [singD]
  rw [hsum]
  clear hsum
  induction m with
  | zero => simpa using isSmall_zero U V
  | succ m ih =>
    rw [Finset.sum_range_succ]
    exact isSmall_add ih (isSmall_singT (isSmall_singSd_pow m h))

lemma exists_iter_isSmall_single {k : ℕ} {X : Type} [TopologicalSpace X] {U V : Set X}
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ) (σ : Sing k X) :
    ∃ m : ℕ, IsSmall U V (((singSd k X) ^ m) (Finsupp.single σ 1)) := by
  classical
  have hcomp : IsCompact (Set.univ : Set (StdSimp k)) :=
    isCompact_iff_isCompact_univ.mp (isCompact_stdSimplex ℝ (Fin (k + 1)))
  let cov : Bool → Set (StdSimp k) := fun b => if b then σ ⁻¹' U else σ ⁻¹' V
  have hcov_open : ∀ b, IsOpen (cov b) := fun b => by
    cases b <;> simp [cov, hU.preimage σ.continuous, hV.preimage σ.continuous]
  have hcov_sub : (Set.univ : Set (StdSimp k)) ⊆ ⋃ b : Bool, cov b := by
    intro t _
    have ht : σ t ∈ U ∪ V := by rw [hUV]; trivial
    rcases ht with h | h
    · exact Set.mem_iUnion.mpr ⟨true, h⟩
    · exact Set.mem_iUnion.mpr ⟨false, h⟩
  obtain ⟨δ, hδpos, hδ⟩ := lebesgue_number_lemma_of_metric hcomp hcov_open hcov_sub
  have hratio_lt : ((k : ℝ) / ((k : ℝ) + 1)) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have hratio_nonneg : 0 ≤ ((k : ℝ) / ((k : ℝ) + 1)) := by positivity
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hδpos hratio_lt
  refine ⟨m, ?_⟩
  rw [singSd_pow_apply, singSd_iter_single]
  intro τ hτ
  have hmem := Finsupp.mapDomain_support hτ
  simp only [Finset.mem_image] at hmem
  obtain ⟨w, hw, rfl⟩ := hmem
  have hstd_diam : ∀ r s : Fin (k + 1), dist (stdVerts k r) (stdVerts k s) ≤ 1 := by
    intro r s
    rw [Subtype.dist_eq, dist_eq_norm, pi_norm_le_iff_of_nonneg zero_le_one]
    intro j
    simp only [stdVerts, Pi.sub_apply, Real.norm_eq_abs]
    split_ifs <;> norm_num
  have hw_diam := affSd_iter_dist_le k k m (stdVerts k) zero_le_one hstd_diam w hw
  obtain ⟨b, hb⟩ := hδ (w 0) (Set.mem_univ _)
  have hball : Set.range (affMap w) ⊆ Metric.ball (w 0) δ := by
    rintro _ ⟨t, rfl⟩
    rw [Metric.mem_ball]
    have hle := dist_affMap_le w (w 0) (D := ((k : ℝ) / ((k : ℝ) + 1)) ^ m) (by positivity)
      (fun r => by simpa only [mul_one] using hw_diam r 0) t
    exact lt_of_le_of_lt hle hm
  cases b with
  | true =>
    left
    rintro _ ⟨t, rfl⟩
    exact hb (hball ⟨t, rfl⟩)
  | false =>
    right
    rintro _ ⟨t, rfl⟩
    exact hb (hball ⟨t, rfl⟩)

lemma exists_iter_isSmall {k : ℕ} {X : Type} [TopologicalSpace X] {U V : Set X}
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ) (c : SChain k X) :
    ∃ m : ℕ, IsSmall U V (((singSd k X) ^ m) c) := by
  classical
  choose f hf using fun σ : Sing k X => exists_iter_isSmall_single hU hV hUV σ
  refine ⟨c.support.sup f, ?_⟩
  let T : SChain k X →ₗ[ℤ] SChain k X := (singSd k X) ^ (c.support.sup f)
  have hsum : T c = c.sum fun σ a => a • T (Finsupp.single σ 1) := by
    conv_lhs => rw [← Finsupp.sum_single c]
    rw [map_finsuppSum]
    refine Finsupp.sum_congr fun σ _ => ?_
    have h1 : Finsupp.single σ (c σ) = (c σ) • Finsupp.single σ 1 := by simp
    rw [h1, map_zsmul]
  change IsSmall U V (T c)
  rw [hsum]
  intro τ hτ
  have hmem := Finsupp.support_sum hτ
  simp only [Finset.mem_biUnion] at hmem
  obtain ⟨σ, hσ, hτσ⟩ := hmem
  have hle : f σ ≤ c.support.sup f := Finset.le_sup hσ
  have hpow : T (Finsupp.single σ 1) =
      ((singSd k X) ^ (c.support.sup f - f σ)) (((singSd k X) ^ (f σ)) (Finsupp.single σ 1)) := by
    change ((singSd k X) ^ (c.support.sup f)) (Finsupp.single σ 1) = _
    rw [← Module.End.mul_apply, ← pow_add, Nat.sub_add_cancel hle]
  rw [hpow] at hτσ
  exact isSmall_zsmul (c σ) (isSmall_singSd_pow _ (hf σ)) τ hτσ

/-- Splitting a `{U, V}`-small chain into `a ∈ S_k(U)` and `b ∈ S_k(V)`. -/
lemma exists_split_of_isSmall {k : ℕ} {X : Type} [TopologicalSpace X] {U V : Set X}
    {c : SChain k X} (hc : IsSmall U V c) :
    ∃ (a : SChain k U) (b : SChain k V),
      singPush k (subIncl U) a + singPush k (subIncl V) b = c := by
  classical
  let cU : SChain k X := c.sum fun σ r => if Set.range σ ⊆ U then Finsupp.single σ r else 0
  let cV : SChain k X := c.sum fun σ r => if Set.range σ ⊆ U then 0 else Finsupp.single σ r
  have hcU_sub : chainImg cU ⊆ U := by
    intro x hx
    simp only [chainImg, mem_iUnion, exists_prop] at hx
    obtain ⟨σ, hσ, t, rfl⟩ := hx
    have hmem := Finsupp.support_sum hσ
    simp only [Finset.mem_biUnion] at hmem
    obtain ⟨τ, _, hστ⟩ := hmem
    by_cases hU : Set.range τ ⊆ U
    · simp only [hU, ↓reduceIte] at hστ
      have heq : σ = τ := Finset.mem_singleton.mp (Finsupp.support_single_subset hστ)
      rw [heq]; exact hU ⟨t, rfl⟩
    · simp only [hU, ↓reduceIte, Finsupp.support_zero, Finset.notMem_empty] at hστ
  have hcV_sub : chainImg cV ⊆ V := by
    intro x hx
    simp only [chainImg, mem_iUnion, exists_prop] at hx
    obtain ⟨σ, hσ, t, rfl⟩ := hx
    have hmem := Finsupp.support_sum hσ
    simp only [Finset.mem_biUnion] at hmem
    obtain ⟨τ, hτ, hστ⟩ := hmem
    by_cases hU : Set.range τ ⊆ U
    · simp only [hU, ↓reduceIte, Finsupp.support_zero, Finset.notMem_empty] at hστ
    · simp only [hU, ↓reduceIte] at hστ
      have heq : σ = τ := Finset.mem_singleton.mp (Finsupp.support_single_subset hστ)
      have hV : Set.range τ ⊆ V := (hc τ hτ).resolve_left hU
      rw [heq]; exact hV ⟨t, rfl⟩
  refine ⟨liftChainToSub cU hcU_sub, liftChainToSub cV hcV_sub, ?_⟩
  rw [singPush_val_liftChainToSub, singPush_val_liftChainToSub]
  conv_rhs => rw [← Finsupp.sum_single c]
  rw [← Finsupp.sum_add]
  refine Finsupp.sum_congr fun σ _ => ?_
  by_cases hU : Set.range σ ⊆ U <;> simp [hU]

/-- Canonical inclusion `U ∩ V ↪ U`. -/
def inclLeft {X : Type} [TopologicalSpace X] (U V : Set X) : C((U ∩ V : Set X), U) :=
  ⟨fun x => ⟨x.1, x.2.1⟩, continuous_subtype_val.subtype_mk _⟩

/-- Canonical inclusion `U ∩ V ↪ V`. -/
def inclRight {X : Type} [TopologicalSpace X] (U V : Set X) : C((U ∩ V : Set X), V) :=
  ⟨fun x => ⟨x.1, x.2.2⟩, continuous_subtype_val.subtype_mk _⟩

/-- If `a ∈ S_k(U)` and `b ∈ S_k(V)` have equal pushforward in `X`, they come from `U ∩ V`. -/
lemma exists_inter_of_eq_push {k : ℕ} {X : Type} [TopologicalSpace X] {U V : Set X}
    (a : SChain k U) (b : SChain k V)
    (heq : singPush k (subIncl U) a = singPush k (subIncl V) b) :
    ∃ w : SChain k (U ∩ V : Set X),
      singPush k (inclLeft U V) w = a ∧
      singPush k (inclRight U V) w = b := by
  let c := singPush k (subIncl U) a
  have hcU : chainImg c ⊆ U := by
    have h1 := chainImg_singPush_subset (subIncl U) a
    rintro x hx
    obtain ⟨u, _, rfl⟩ := h1 hx
    exact u.2
  have hcV : chainImg c ⊆ V := by
    have h1 := chainImg_singPush_subset (subIncl V) b
    rintro x hx
    dsimp only [c] at hx
    rw [heq] at hx
    obtain ⟨v, _, rfl⟩ := h1 hx
    exact v.2
  have hcUV : chainImg c ⊆ U ∩ V := subset_inter hcU hcV
  refine ⟨liftChainToSub c hcUV, ?_, ?_⟩
  · apply singPush_val_injective k U
    rw [← LinearMap.comp_apply, ← singPush_comp]
    have hcomp : (subIncl U).comp (inclLeft U V) = subIncl (U ∩ V) := by ext _; rfl
    rw [hcomp, singPush_val_liftChainToSub]
  · apply singPush_val_injective k V
    rw [← LinearMap.comp_apply, ← singPush_comp]
    have hcomp : (subIncl V).comp (inclRight U V) = subIncl (U ∩ V) := by ext _; rfl
    rw [hcomp, singPush_val_liftChainToSub]
    exact heq

/-! ### Part 4: Concrete Mayer–Vietoris Long Exact Sequence & Five Lemma -/
end MO416713.MayerVietoris
end

/-! ## Part C1 -/

noncomputable section
namespace Coh
open MO416713.SingChain MO416713.MayerVietoris

variable {R : Type} [CommRing R] {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace Z]

/-- Simplicial operators on standard simplices. -/
def op {m n : ℕ} (g : Fin (m + 1) → Fin (n + 1)) : C(StdSimp m, StdSimp n) :=
  ⟨stdSimplex.map g, stdSimplex.continuous_map g⟩

lemma op_comp {l m n : ℕ} (g : Fin (m + 1) → Fin (n + 1)) (h : Fin (l + 1) → Fin (m + 1)) :
    (op g).comp (op h) = op (g ∘ h) := by
  ext1 x
  exact stdSimplex.map_comp_apply h g x

lemma op_id {m : ℕ} : op (id : Fin (m + 1) → Fin (m + 1)) = ContinuousMap.id _ := by
  ext1 x
  exact stdSimplex.map_id_apply x

lemma singFace_eq {k : ℕ} (i : Fin (k + 2)) (σ : Sing (k + 1) X) :
    singFace i σ = σ.comp (op i.succAbove) := rfl

variable (R) in
/-- Singular cochains with values in `R`. -/
abbrev Co (k : ℕ) (X : Type) [TopologicalSpace X] : Type := Sing k X → R

/-- Evaluation of a cochain on an integral chain. -/
def pair {k : ℕ} (φ : Co R k X) : SChain k X →+ R :=
  Finsupp.liftAddHom fun σ => zmultiplesHom R (φ σ)

lemma pair_single {k : ℕ} (φ : Co R k X) (σ : Sing k X) (a : ℤ) :
    pair φ (Finsupp.single σ a) = a • φ σ := by
  simp [pair]

lemma hom_ext_single {k : ℕ} {f g : SChain k X →+ R}
    (h : ∀ σ, f (Finsupp.single σ 1) = g (Finsupp.single σ 1)) : f = g := by
  apply Finsupp.addHom_ext
  intro σ a
  have : Finsupp.single σ a = a • (Finsupp.single σ (1 : ℤ)) := by simp
  rw [this, map_zsmul, map_zsmul, h]

/-- Coboundary. -/
def d (k : ℕ) : Co R k X →ₗ[R] Co R (k + 1) X where
  toFun φ σ := ∑ i : Fin (k + 2), (-1 : R) ^ (i : ℕ) * φ (singFace i σ)
  map_add' φ ψ := by ext σ; simp [mul_add, Finset.sum_add_distrib]
  map_smul' r φ := by ext σ; simp [Finset.mul_sum, mul_left_comm]

lemma d_apply {k : ℕ} (φ : Co R k X) (σ : Sing (k + 1) X) :
    d k φ σ = ∑ i : Fin (k + 2), (-1 : R) ^ (i : ℕ) * φ (singFace i σ) := rfl

lemma pair_d {k : ℕ} (φ : Co R k X) (c : SChain (k + 1) X) :
    pair (d k φ) c = pair φ (singBoundary k X c) := by
  have : pair (d k φ) = (pair φ).comp (singBoundary k X).toAddMonoidHom := by
    apply hom_ext_single
    intro σ
    simp [pair_single, singBoundary_single, d_apply, map_sum]
  exact DFunLike.congr_fun this c

lemma d_d {k : ℕ} (φ : Co R k X) : d (k + 1) (d k φ) = 0 := by
  ext σ
  have h := pair_d (d k φ) (Finsupp.single σ 1)
  have h2 : singBoundary k X (singBoundary (k + 1) X (Finsupp.single σ 1)) = 0 :=
    LinearMap.congr_fun (singBoundary_comp_singBoundary k X) _
  rw [pair_single, one_smul, pair_d, h2, map_zero] at h
  exact h

/-- Pullback of cochains. -/
def pb {k : ℕ} (f : C(X, Y)) : Co R k Y →ₗ[R] Co R k X where
  toFun φ σ := φ (f.comp σ)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma pb_apply {k : ℕ} (f : C(X, Y)) (φ : Co R k Y) (σ : Sing k X) :
    pb f φ σ = φ (f.comp σ) := rfl

lemma pb_comp {k : ℕ} (g : C(Y, Z)) (f : C(X, Y)) (φ : Co R k Z) :
    pb (g.comp f) φ = pb f (pb g φ) := rfl

lemma pb_id {k : ℕ} (φ : Co R k X) : pb (ContinuousMap.id X) φ = φ := rfl

lemma pb_d {k : ℕ} (f : C(X, Y)) (φ : Co R k Y) : pb f (d k φ) = d k (pb f φ) := rfl

lemma pair_pb {k : ℕ} (f : C(X, Y)) (φ : Co R k Y) (c : SChain k X) :
    pair (pb f φ) c = pair φ (singPush k f c) := by
  have : pair (pb f φ) = (pair φ).comp (singPush k f).toAddMonoidHom := by
    apply hom_ext_single
    intro σ
    simp [pair_single, pb_apply]
  exact DFunLike.congr_fun this c

/-! ### Cup product -/

def frontMap {p q n : ℕ} (h : p + q = n) : Fin (p + 1) → Fin (n + 1) := fun i => ⟨i, by omega⟩
def backMap {p q n : ℕ} (h : p + q = n) : Fin (q + 1) → Fin (n + 1) := fun i => ⟨p + i, by omega⟩

/-- Alexander–Whitney cup product, with an explicit total degree. -/
def cup {p q n : ℕ} (h : p + q = n) (φ : Co R p X) (ψ : Co R q X) : Co R n X := fun σ =>
  φ (σ.comp (op (frontMap h))) * ψ (σ.comp (op (backMap h)))

lemma cup_add_left {p q n : ℕ} (h : p + q = n) (φ φ' : Co R p X) (ψ : Co R q X) :
    cup h (φ + φ') ψ = cup h φ ψ + cup h φ' ψ := by ext σ; simp [cup, add_mul]
lemma cup_add_right {p q n : ℕ} (h : p + q = n) (φ : Co R p X) (ψ ψ' : Co R q X) :
    cup h φ (ψ + ψ') = cup h φ ψ + cup h φ ψ' := by ext σ; simp [cup, mul_add]
lemma cup_smul_left {p q n : ℕ} (h : p + q = n) (r : R) (φ : Co R p X) (ψ : Co R q X) :
    cup h (r • φ) ψ = r • cup h φ ψ := by ext σ; simp [cup, mul_assoc]
lemma cup_smul_right {p q n : ℕ} (h : p + q = n) (r : R) (φ : Co R p X) (ψ : Co R q X) :
    cup h φ (r • ψ) = r • cup h φ ψ := by ext σ; simp [cup, mul_left_comm]
lemma pb_cup {p q n : ℕ} (h : p + q = n) (f : C(X, Y)) (φ : Co R p Y) (ψ : Co R q Y) :
    pb f (cup h φ ψ) = cup h (pb f φ) (pb f ψ) := rfl

lemma leibniz {p q n : ℕ} (h : p + q = n) (φ : Co R p X) (ψ : Co R q X) :
    d n (cup h φ ψ) = cup (by omega) (d p φ) ψ + (-1 : R) ^ p • cup (by omega) φ (d q ψ) := by
  subst h
  ext σ
  have hn : (p + 1) + (q + 1) = p + q + 2 := by omega
  rw [d_apply, ← Equiv.sum_comp (finCongr hn), Fin.sum_univ_add]
  simp only [Pi.add_apply, Pi.smul_apply, cup, d_apply, smul_eq_mul]
  rw [Fin.sum_univ_castSucc (n := p + 1), Fin.sum_univ_succ (n := q + 1)]
  simp only [singFace_eq, ContinuousMap.comp_assoc, op_comp]
  have e1 : ∀ i : Fin (p + 1), ((finCongr hn (Fin.castAdd (q + 1) i)).succAbove ∘
      frontMap (rfl : p + q = p + q)) = frontMap (p := p + 1) (q := q) (n := p + q + 1) (by omega) ∘
        (Fin.castSucc i).succAbove := by
    intro i; funext j; ext
    simp only [Function.comp, frontMap, Fin.succAbove, Fin.lt_def, finCongr_apply]
    split_ifs with h1 h2 h2 <;> simp at h1 h2 ⊢ <;> omega
  have e2 : ∀ i : Fin (p + 1), ((finCongr hn (Fin.castAdd (q + 1) i)).succAbove ∘
      backMap (rfl : p + q = p + q)) = backMap (p := p + 1) (q := q) (n := p + q + 1) (by omega) := by
    intro i; funext j; ext
    simp only [Function.comp, backMap, Fin.succAbove, Fin.lt_def, finCongr_apply]
    have := i.2
    split_ifs with h1
    · simp at h1; omega
    · simp; omega
  have e3 : ∀ i : Fin (q + 1), ((finCongr hn (Fin.natAdd (p + 1) i)).succAbove ∘
      frontMap (rfl : p + q = p + q)) = frontMap (p := p) (q := q + 1) (n := p + q + 1) (by omega) := by
    intro i; funext j; ext
    simp only [Function.comp, frontMap, Fin.succAbove, Fin.lt_def, finCongr_apply]
    have := j.2
    split_ifs with h1
    · simp
    · simp at h1; omega
  have e4 : ∀ i : Fin (q + 1), ((finCongr hn (Fin.natAdd (p + 1) i)).succAbove ∘
      backMap (rfl : p + q = p + q)) = backMap (p := p) (q := q + 1) (n := p + q + 1) (by omega) ∘
        (Fin.succ i).succAbove := by
    intro i; funext j; ext
    simp only [Function.comp, backMap, Fin.succAbove, Fin.lt_def, finCongr_apply]
    split_ifs with h1 h2 h2 <;> simp at h1 h2 ⊢ <;> omega
  have e5 : frontMap (p := p + 1) (q := q) (n := p + q + 1) (by omega) ∘
      (Fin.last (p + 1)).succAbove = frontMap (p := p) (q := q + 1) (by omega) := by
    funext j; ext; simp [frontMap]
  have e6 : backMap (p := p) (q := q + 1) (n := p + q + 1) (by omega) ∘
      (0 : Fin (q + 2)).succAbove = backMap (p := p + 1) (q := q) (by omega) := by
    funext j; ext; simp [backMap]; omega
  simp only [e1, e2, e3, e4, e5, e6]
  simp only [finCongr_apply, Fin.val_cast, Fin.val_castAdd, Fin.val_natAdd, Fin.val_castSucc,
    Fin.val_last, Fin.val_succ, Fin.val_zero, pow_zero, one_mul, mul_add, add_mul, Finset.sum_mul,
    Finset.mul_sum]
  have s1 : ∀ x y : R, (-1 : R) ^ (p + 1) * x * y + (-1 : R) ^ p * (x * y) = 0 := by
    intro x y; ring
  have s2 : ∀ a b c e : R, b + c = 0 → a + b + (c + e) = a + e := by
    intro a b c e h; linear_combination h
  rw [s2 _ _ _ _ (s1 _ _)]
  congr 1
  · exact Finset.sum_congr rfl fun i _ => by ring
  · exact Finset.sum_congr rfl fun i _ => by ring

lemma cup_one_left {q : ℕ} (h : 0 + q = q) (ψ : Co R q X) : cup h (fun _ => 1) ψ = ψ := by
  ext σ
  have : backMap h = id := by funext j; ext; simp [backMap]
  simp [cup, this, op_id]
lemma cup_one_right {p : ℕ} (h : p + 0 = p) (φ : Co R p X) : cup h φ (fun _ => 1) = φ := by
  ext σ
  have : frontMap h = id := by funext j; ext; simp [frontMap]
  simp [cup, this, op_id]

/-! ### Cohomology -/

/-- Coboundaries. -/
def B (R : Type) [CommRing R] (X : Type) [TopologicalSpace X] : ∀ k : ℕ, Submodule R (Co R k X)
  | 0 => ⊥
  | k + 1 => LinearMap.range (d k)

/-- Cocycles. -/
abbrev Zc (R : Type) [CommRing R] (X : Type) [TopologicalSpace X] (k : ℕ) :
    Submodule R (Co R k X) := LinearMap.ker (d k)

/-- Singular cohomology. -/
abbrev H (R : Type) [CommRing R] (k : ℕ) (X : Type) [TopologicalSpace X] : Type :=
  Zc R X k ⧸ (B R X k).comap (Zc R X k).subtype

/-- The class of a cocycle. -/
def cls {k : ℕ} (φ : Co R k X) (h : d k φ = 0) : H R k X :=
  Submodule.Quotient.mk ⟨φ, h⟩

lemma cls_surj {k : ℕ} (a : H R k X) : ∃ φ h, a = cls φ h := by
  obtain ⟨⟨φ, h⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ a
  exact ⟨φ, h, rfl⟩

lemma cls_eq {k : ℕ} {φ ψ : Co R k X} (h h') :
    cls φ h = cls ψ h' ↔ φ - ψ ∈ B R X k := by
  rw [cls, cls, Submodule.Quotient.eq]; rfl

lemma cls_eq_zero {k : ℕ} {φ : Co R k X} (h) : cls φ h = 0 ↔ φ ∈ B R X k := by
  rw [cls, Submodule.Quotient.mk_eq_zero]; rfl

lemma cls_add {k : ℕ} {φ ψ : Co R k X} (h h') :
    cls φ h + cls ψ h' = cls (φ + ψ) (by rw [map_add, h, h', add_zero]) := rfl
lemma cls_sub {k : ℕ} {φ ψ : Co R k X} (h h') :
    cls φ h - cls ψ h' = cls (φ - ψ) (by rw [map_sub, h, h', sub_zero]) := rfl
lemma cls_smul {k : ℕ} (r : R) {φ : Co R k X} (h) :
    r • cls φ h = cls (r • φ) (by rw [map_smul, h, smul_zero]) := rfl

lemma B_le_Z {k : ℕ} {φ : Co R k X} (h : φ ∈ B R X k) : d k φ = 0 := by
  cases k with
  | zero => rw [(Submodule.mem_bot R).1 h, map_zero]
  | succ k => obtain ⟨ψ, rfl⟩ := h; exact d_d ψ

lemma pb_B {k : ℕ} (f : C(X, Y)) {φ : Co R k Y} (h : φ ∈ B R Y k) : pb f φ ∈ B R X k := by
  cases k with
  | zero => rw [(Submodule.mem_bot R).1 h, map_zero]; exact Submodule.zero_mem _
  | succ k => obtain ⟨ψ, rfl⟩ := h; exact ⟨pb f ψ, (pb_d f ψ).symm⟩

lemma pb_Z {k : ℕ} (f : C(X, Y)) {φ : Co R k Y} (h : d k φ = 0) : d k (pb f φ) = 0 := by
  rw [← pb_d, h, map_zero]

/-- Induced map on cohomology. -/
def hmL {k : ℕ} (f : C(X, Y)) : H R k Y →ₗ[R] H R k X :=
  Submodule.mapQ _ _ ((pb f).restrict (p := Zc R Y k) (q := Zc R X k) fun _ h => pb_Z f h)
    (fun _ h => pb_B f h)

/-- Induced map on cohomology, as a function. -/
def hm {k : ℕ} (f : C(X, Y)) (a : H R k Y) : H R k X := hmL (R := R) f a
lemma hm_add {k : ℕ} (f : C(X, Y)) (a b : H R k Y) : hm f (a + b) = hm f a + hm f b :=
  map_add (hmL (R := R) f) a b
lemma hm_sub {k : ℕ} (f : C(X, Y)) (a b : H R k Y) : hm f (a - b) = hm f a - hm f b :=
  map_sub (hmL (R := R) f) a b
lemma hm_smul {k : ℕ} (f : C(X, Y)) (r : R) (a : H R k Y) : hm f (r • a) = r • hm f a :=
  map_smul (hmL (R := R) f) r a
lemma hm_zero {k : ℕ} (f : C(X, Y)) : hm f (0 : H R k Y) = 0 := map_zero (hmL (R := R) f)

lemma hm_cls {k : ℕ} (f : C(X, Y)) {φ : Co R k Y} (h) :
    hm f (cls φ h) = cls (pb f φ) (pb_Z f h) := rfl

lemma hm_comp {k : ℕ} (g : C(Y, Z)) (f : C(X, Y)) (a : H R k Z) :
    hm (g.comp f) a = hm f (hm g a) := by
  obtain ⟨φ, h, rfl⟩ := cls_surj a; rfl
lemma hm_id {k : ℕ} (a : H R k X) : hm (ContinuousMap.id X) a = a := by
  obtain ⟨φ, h, rfl⟩ := cls_surj a; rfl

lemma cup_Z {p q n : ℕ} (h : p + q = n) {φ : Co R p X} {ψ : Co R q X}
    (hφ : d p φ = 0) (hψ : d q ψ = 0) : d n (cup h φ ψ) = 0 := by
  rw [leibniz, hφ, hψ]; ext σ; simp [cup]

lemma cup_B_left {p q n : ℕ} (h : p + q = n) {φ : Co R p X} {ψ : Co R q X}
    (hφ : φ ∈ B R X p) (hψ : d q ψ = 0) : cup h φ ψ ∈ B R X n := by
  cases p with
  | zero =>
    rw [(Submodule.mem_bot R).1 hφ]
    convert Submodule.zero_mem _
    ext σ; simp [cup]
  | succ p =>
    obtain ⟨χ, rfl⟩ := hφ
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨p + q, by omega⟩
    refine ⟨cup (by omega) χ ψ, ?_⟩
    rw [leibniz, hψ]; ext σ; simp [cup]

lemma cup_B_right {p q n : ℕ} (h : p + q = n) {φ : Co R p X} {ψ : Co R q X}
    (hφ : d p φ = 0) (hψ : ψ ∈ B R X q) : cup h φ ψ ∈ B R X n := by
  cases q with
  | zero =>
    rw [(Submodule.mem_bot R).1 hψ]
    convert Submodule.zero_mem _
    ext σ; simp [cup]
  | succ q =>
    obtain ⟨χ, rfl⟩ := hψ
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨p + q, by omega⟩
    refine ⟨(-1 : R) ^ p • cup (by omega) φ χ, ?_⟩
    rw [map_smul, leibniz, hφ]
    ext σ
    have : (-1 : R) ^ p * (-1 : R) ^ p = 1 := by rw [← mul_pow]; simp
    simp [cup, ← mul_assoc, this]

/-- Cup product on cohomology. -/
def hcup {p q n : ℕ} (h : p + q = n) (a : H R p X) (b : H R q X) : H R n X :=
  Quotient.liftOn₂' a b (fun φ ψ => cls (cup h φ.1 ψ.1) (cup_Z h φ.2 ψ.2)) (by
    rintro φ ψ φ' ψ' h1 h2
    have h1' : φ.1 - φ'.1 ∈ B R X p := by
      have := (Submodule.quotientRel_def _).1 h1; exact this
    have h2' : ψ.1 - ψ'.1 ∈ B R X q := by
      have := (Submodule.quotientRel_def _).1 h2; exact this
    rw [cls_eq]
    have e : cup h φ.1 ψ.1 - cup h φ'.1 ψ'.1 =
        cup h (φ.1 - φ'.1) ψ.1 + cup h φ'.1 (ψ.1 - ψ'.1) := by
      ext σ; simp only [cup, Pi.sub_apply, Pi.add_apply]; ring
    rw [e]
    exact Submodule.add_mem _ (cup_B_left h h1' ψ.2) (cup_B_right h φ'.2 h2'))

lemma hcup_cls {p q n : ℕ} (h : p + q = n) {φ : Co R p X} {ψ : Co R q X} (hφ hψ) :
    hcup h (cls φ hφ) (cls ψ hψ) = cls (cup h φ ψ) (cup_Z h hφ hψ) := rfl

lemma cls_congr {k : ℕ} {φ ψ : Co R k X} (e : φ = ψ) (h) : cls φ h = cls ψ (e ▸ h) := by
  subst e; rfl

lemma hcup_add_left {p q n : ℕ} (h : p + q = n) (a a' : H R p X) (b : H R q X) :
    hcup h (a + a') b = hcup h a b + hcup h a' b := by
  obtain ⟨φ, hφ, rfl⟩ := cls_surj a
  obtain ⟨φ', hφ', rfl⟩ := cls_surj a'
  obtain ⟨ψ, hψ, rfl⟩ := cls_surj b
  simp only [cls_add, hcup_cls]; exact cls_congr (cup_add_left h _ _ _) _
lemma hcup_add_right {p q n : ℕ} (h : p + q = n) (a : H R p X) (b b' : H R q X) :
    hcup h a (b + b') = hcup h a b + hcup h a b' := by
  obtain ⟨φ, hφ, rfl⟩ := cls_surj a
  obtain ⟨φ', hφ', rfl⟩ := cls_surj b
  obtain ⟨ψ, hψ, rfl⟩ := cls_surj b'
  simp only [cls_add, hcup_cls]; exact cls_congr (cup_add_right h _ _ _) _
lemma hcup_smul_left {p q n : ℕ} (h : p + q = n) (r : R) (a : H R p X) (b : H R q X) :
    hcup h (r • a) b = r • hcup h a b := by
  obtain ⟨φ, hφ, rfl⟩ := cls_surj a
  obtain ⟨ψ, hψ, rfl⟩ := cls_surj b
  simp only [cls_smul, hcup_cls]; exact cls_congr (cup_smul_left h _ _ _) _
lemma hcup_smul_right {p q n : ℕ} (h : p + q = n) (r : R) (a : H R p X) (b : H R q X) :
    hcup h a (r • b) = r • hcup h a b := by
  obtain ⟨φ, hφ, rfl⟩ := cls_surj a
  obtain ⟨ψ, hψ, rfl⟩ := cls_surj b
  simp only [cls_smul, hcup_cls]; exact cls_congr (cup_smul_right h _ _ _) _
lemma hcup_zero_left {p q n : ℕ} (h : p + q = n) (b : H R q X) :
    hcup h (0 : H R p X) b = 0 := by
  have := hcup_smul_left h (0 : R) (0 : H R p X) b
  simpa using this
lemma hcup_zero_right {p q n : ℕ} (h : p + q = n) (a : H R p X) :
    hcup h a (0 : H R q X) = 0 := by
  have := hcup_smul_right h (0 : R) a (0 : H R q X)
  simpa using this
lemma hm_hcup {p q n : ℕ} (h : p + q = n) (f : C(X, Y)) (a : H R p Y) (b : H R q Y) :
    hm f (hcup h a b) = hcup h (hm f a) (hm f b) := by
  obtain ⟨φ, hφ, rfl⟩ := cls_surj a
  obtain ⟨ψ, hψ, rfl⟩ := cls_surj b
  rfl

lemma d_one : d 0 (fun _ => 1 : Co R 0 X) = 0 := by
  ext σ; simp [d_apply, Fin.sum_univ_two]

/-- The unit class. -/
def one : H R 0 X := cls (fun _ => 1) d_one
lemma hm_one (f : C(X, Y)) : hm f (one : H R 0 Y) = one := rfl
lemma one_hcup {q : ℕ} (h : 0 + q = q) (b : H R q X) : hcup h one b = b := by
  obtain ⟨ψ, hψ, rfl⟩ := cls_surj b
  exact cls_congr (cup_one_left h ψ) _
lemma hcup_one {p : ℕ} (h : p + 0 = p) (a : H R p X) : hcup h a one = a := by
  obtain ⟨φ, hφ, rfl⟩ := cls_surj a
  exact cls_congr (cup_one_right h φ) _

end Coh
end

/-! ## Part C2 -/

noncomputable section
namespace Coh
open MO416713.SingChain MO416713.MayerVietoris CategoryTheory

variable {R : Type} [CommRing R] {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace Z]

/-! ### Homotopy invariance -/

/-- A chain homotopy between the maps induced by homotopic maps, from Mathlib's result. -/
def cHom {f g : C(X, Y)} (h : f.Homotopy g) :
    _root_.Homotopy (concreteComplexMap f) (concreteComplexMap g) := by
  have h1 : _root_.Homotopy (mathlibComplexMap f) (mathlibComplexMap g) :=
    TopCat.Homotopy.singularChainComplexFunctorObjMap (f := TopCat.ofHom f) (g := TopCat.ofHom g)
      h (ModuleCat.of ℤ ℤ)
  have e : ∀ u : C(X, Y), concreteComplexMap u =
      (singComplexIso X).inv ≫ mathlibComplexMap u ≫ (singComplexIso Y).hom := by
    intro u; rw [singComplexIso_naturality, Iso.inv_hom_id_assoc]
  exact (Homotopy.ofEq (e f)).trans
    (((h1.compRight (singComplexIso Y).hom).compLeft (singComplexIso X).inv).trans
      (Homotopy.ofEq (e g).symm))

/-- The components of the chain homotopy. -/
def cP {f g : C(X, Y)} (h : f.Homotopy g) (k : ℕ) : SChain k X →ₗ[ℤ] SChain (k + 1) Y :=
  ((cHom h).hom k (k + 1)).hom

lemma concrete_d (X : Type) [TopologicalSpace X] (k : ℕ) :
    (concreteComplex X).d (k + 1) k = ModuleCat.ofHom (singBoundary k X) := by
  simp [concreteComplex]

lemma cP_zero {f g : C(X, Y)} (h : f.Homotopy g) (c : SChain 0 X) :
    singPush 0 f c = singBoundary 0 Y (cP h 0 c) + singPush 0 g c := by
  have h1 := (cHom h).comm 0
  rw [Homotopy.dNext_zero_chainComplex, Homotopy.prevD_chainComplex, zero_add, concrete_d] at h1
  exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h1) c

lemma cP_succ {f g : C(X, Y)} (h : f.Homotopy g) (k : ℕ) (c : SChain (k + 1) X) :
    singPush (k + 1) f c = cP h k (singBoundary k X c) +
      singBoundary (k + 1) Y (cP h (k + 1) c) + singPush (k + 1) g c := by
  have h1 := (cHom h).comm (k + 1)
  rw [Homotopy.dNext_succ_chainComplex, Homotopy.prevD_chainComplex, concrete_d, concrete_d] at h1
  exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h1) c

lemma pair_pullL {k l : ℕ} (φ : Co R l Y) (P : SChain k X →ₗ[ℤ] SChain l Y) (c : SChain k X) :
    pair (fun σ => pair φ (P (Finsupp.single σ 1))) c = pair φ (P c) := by
  have : pair (fun σ => pair φ (P (Finsupp.single σ 1))) = (pair φ).comp P.toAddMonoidHom := by
    apply hom_ext_single
    intro σ
    rw [pair_single, one_smul]; rfl
  exact DFunLike.congr_fun this c

lemma pb_homotopic {k : ℕ} {f g : C(X, Y)} (h : f.Homotopy g) {φ : Co R k Y} (hφ : d k φ = 0) :
    pb f φ - pb g φ ∈ B R X k := by
  have hz : ∀ c, pair φ (singBoundary k Y c) = 0 := by
    intro c; rw [← pair_d, hφ]
    have : pair (0 : Co R (k + 1) Y) = 0 := by
      apply hom_ext_single; intro σ; simp [pair_single]
    rw [this]; rfl
  have hp : ∀ (u : C(X, Y)) σ, pb u φ σ = pair φ (singPush k u (Finsupp.single σ 1)) := by
    intro u σ; rw [singPush_single, pair_single, one_smul]; rfl
  cases k with
  | zero =>
    have : pb f φ - pb g φ = 0 := by
      ext σ
      rw [Pi.sub_apply, hp, hp, cP_zero h, map_add, hz]; simp
    rw [this]; exact Submodule.zero_mem _
  | succ k =>
    refine ⟨fun σ => pair φ (cP h k (Finsupp.single σ 1)), ?_⟩
    ext σ
    have e := pair_d (fun σ => pair φ (cP h k (Finsupp.single σ 1))) (Finsupp.single σ 1)
    rw [pair_single, one_smul, pair_pullL] at e
    rw [e, Pi.sub_apply, hp, hp, cP_succ h, map_add, map_add, hz]; simp

lemma hm_homotopic {k : ℕ} {f g : C(X, Y)} (h : f.Homotopic g) (a : H R k Y) :
    hm f a = hm g a := by
  obtain ⟨h⟩ := h
  obtain ⟨φ, hφ, rfl⟩ := cls_surj a
  rw [hm_cls, hm_cls, cls_eq]
  exact pb_homotopic h hφ

/-- Homotopy equivalences induce bijections. -/
lemma hm_bij_of_htpy {k : ℕ} (f : C(X, Y)) (g : C(Y, X)) (h1 : (g.comp f).Homotopic (.id X))
    (h2 : (f.comp g).Homotopic (.id Y)) : Function.Bijective (hm f : H R k Y → H R k X) := by
  refine Function.bijective_iff_has_inverse.2 ⟨hm g, fun a => ?_, fun a => ?_⟩
  · rw [← hm_comp, hm_homotopic h2, hm_id]
  · rw [← hm_comp, hm_homotopic h1, hm_id]

/-! ### Small simplices -/

/-- Smallness of a single simplex. -/
def Sm (U V : Set X) {k : ℕ} (σ : Sing k X) : Prop := Set.range σ ⊆ U ∨ Set.range σ ⊆ V

lemma Sm.face {U V : Set X} {k : ℕ} {σ : Sing (k + 1) X} (h : Sm U V σ) (i) :
    Sm U V (singFace i σ) := by
  have : Set.range (singFace i σ) ⊆ Set.range σ := by rintro _ ⟨t, rfl⟩; exact ⟨_, rfl⟩
  exact h.imp this.trans this.trans

lemma isSmall_single {U V : Set X} {k : ℕ} {σ : Sing k X} (h : Sm U V σ) (a : ℤ) :
    IsSmall U V (Finsupp.single σ a) := by
  intro τ hτ
  rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hτ)]; exact h

section cover
variable {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ)

open Classical in
/-- Number of subdivisions making a simplex small. -/
def m0 {k : ℕ} (σ : Sing k X) : ℕ := Nat.find (exists_iter_isSmall_single hU hV hUV σ)

/-- Monotone version of `m0` with respect to faces. -/
def mm : ∀ {k : ℕ}, Sing k X → ℕ
  | 0, σ => m0 hU hV hUV σ
  | k + 1, σ => max (m0 hU hV hUV σ) (Finset.univ.sup fun i : Fin (k + 2) => mm (singFace i σ))

lemma m0_le {k : ℕ} (σ : Sing k X) : m0 hU hV hUV σ ≤ mm hU hV hUV σ := by
  cases k with
  | zero => exact le_rfl
  | succ k => exact le_max_left _ _

lemma mm_face {k : ℕ} (σ : Sing (k + 1) X) (i) :
    mm hU hV hUV (singFace i σ) ≤ mm hU hV hUV σ :=
  le_trans (Finset.le_sup (f := fun i : Fin (k + 2) => mm hU hV hUV (singFace i σ))
    (Finset.mem_univ i)) (le_max_right _ _)

lemma mm_small {k : ℕ} {σ : Sing k X} (h : Sm U V σ) : mm hU hV hUV σ = 0 := by
  have h0 : ∀ {l : ℕ} {τ : Sing l X}, Sm U V τ → m0 hU hV hUV τ = 0 := by
    intro l τ hτ
    classical
    rw [m0, Nat.find_eq_zero]
    exact isSmall_single hτ 1
  induction k with
  | zero => exact h0 h
  | succ k ih =>
    have : (Finset.univ.sup fun i : Fin (k + 2) => mm hU hV hUV (singFace i σ)) = 0 := by
      rw [← Nat.le_zero]; exact Finset.sup_le fun i _ => (ih (h.face i)).le
    change max _ _ = 0
    rw [h0 h, this]; rfl

lemma mm_iter {k : ℕ} (σ : Sing k X) :
    IsSmall U V (((singSd k X) ^ (mm hU hV hUV σ)) (Finsupp.single σ 1)) := by
  classical
  have h := Nat.find_spec (exists_iter_isSmall_single hU hV hUV σ)
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le (m0_le hU hV hUV σ)
  rw [hj, add_comm, pow_add, Module.End.mul_apply]
  exact isSmall_singSd_pow j h

/-- The variable-subdivision chain homotopy. -/
def DD (k : ℕ) : SChain k X →ₗ[ℤ] SChain (k + 1) X :=
  Finsupp.lift _ ℤ _ fun σ => singD k X (mm hU hV hUV σ) (Finsupp.single σ 1)

lemma DD_single {k : ℕ} (σ : Sing k X) : DD hU hV hUV k (Finsupp.single σ 1) =
    singD k X (mm hU hV hUV σ) (Finsupp.single σ 1) := by simp [DD]

lemma DD_small {k : ℕ} {σ : Sing k X} (h : Sm U V σ) :
    DD hU hV hUV k (Finsupp.single σ 1) = 0 := by
  rw [DD_single, mm_small hU hV hUV h]; simp [singD]

lemma singD_diff {k : ℕ} {a b : ℕ} (hab : a ≤ b) {c : SChain k X}
    (hc : IsSmall U V (((singSd k X) ^ a) c)) :
    IsSmall U V (singD k X b c - singD k X a c) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hab
  clear hab
  induction j with
  | zero => simpa using isSmall_zero U V
  | succ j ih =>
    have : singD k X (a + (j + 1)) c = singD k X (a + j) c + singT k X (((singSd k X) ^ (a + j)) c) := by
      rw [← add_assoc]; simp [singD, Finset.sum_range_succ]
    rw [this, add_sub_right_comm]
    refine isSmall_add ih (isSmall_singT ?_)
    rw [add_comm, pow_add, Module.End.mul_apply]
    exact isSmall_singSd_pow j hc

/-- The retraction onto small chains, homotopic to the identity. -/
def rr : ∀ k : ℕ, SChain k X →ₗ[ℤ] SChain k X
  | 0 => LinearMap.id + (singBoundary 0 X).comp (DD hU hV hUV 0)
  | k + 1 => LinearMap.id + (singBoundary (k + 1) X).comp (DD hU hV hUV (k + 1)) +
      (DD hU hV hUV k).comp (singBoundary k X)

lemma isSmall_sum {k : ℕ} {ι : Type} (s : Finset ι) (f : ι → SChain k X)
    (h : ∀ i ∈ s, IsSmall U V (f i)) : IsSmall U V (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isSmall_zero U V
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact isSmall_add (h a (by simp)) (ih fun i hi => h i (by simp [hi]))

lemma rr_small {k : ℕ} (σ : Sing k X) : IsSmall U V (rr hU hV hUV k (Finsupp.single σ 1)) := by
  cases k with
  | zero =>
    have h := singBoundary_singD 0 X (mm hU hV hUV σ) (Finsupp.single σ 1)
    dsimp only at h
    have : rr hU hV hUV 0 (Finsupp.single σ 1) =
        ((singSd 0 X) ^ (mm hU hV hUV σ)) (Finsupp.single σ 1) := by
      simp only [rr, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply, DD_single, h]
      abel
    rw [this]; exact mm_iter hU hV hUV σ
  | succ k =>
    have h := singBoundary_singD (k + 1) X (mm hU hV hUV σ) (Finsupp.single σ 1)
    dsimp only at h
    have : rr hU hV hUV (k + 1) (Finsupp.single σ 1) =
        ((singSd (k + 1) X) ^ (mm hU hV hUV σ)) (Finsupp.single σ 1) -
        ∑ i : Fin (k + 2), (-1 : ℤ) ^ (i : ℕ) • (singD k X (mm hU hV hUV σ)
          (Finsupp.single (singFace i σ) 1) - singD k X (mm hU hV hUV (singFace i σ))
          (Finsupp.single (singFace i σ) 1)) := by
      have e1 : singD k X (mm hU hV hUV σ) (singBoundary k X (Finsupp.single σ 1)) =
          ∑ i : Fin (k + 2), (-1 : ℤ) ^ (i : ℕ) • singD k X (mm hU hV hUV σ)
          (Finsupp.single (singFace i σ) 1) := by
        rw [singBoundary_single, one_smul, map_sum]; simp only [map_zsmul]
      have e2 : DD hU hV hUV k (singBoundary k X (Finsupp.single σ 1)) =
          ∑ i : Fin (k + 2), (-1 : ℤ) ^ (i : ℕ) • singD k X (mm hU hV hUV (singFace i σ))
          (Finsupp.single (singFace i σ) 1) := by
        rw [singBoundary_single, one_smul, map_sum]; simp only [map_zsmul, DD_single]
      simp only [rr, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply, DD_single, e2,
        smul_sub, Finset.sum_sub_distrib, ← e1]
      rw [sub_eq_iff_eq_add.1 h.symm]
      abel
    rw [this]
    refine isSmall_sub (mm_iter hU hV hUV σ) (isSmall_sum _ _ fun i _ => isSmall_zsmul _ ?_)
    exact singD_diff (mm_face hU hV hUV σ i) (mm_iter hU hV hUV _)

lemma rr_of_small {k : ℕ} {σ : Sing k X} (h : Sm U V σ) :
    rr hU hV hUV k (Finsupp.single σ 1) = Finsupp.single σ 1 := by
  cases k with
  | zero => simp [rr, DD_small hU hV hUV h]
  | succ k =>
    have e2 : DD hU hV hUV k (singBoundary k X (Finsupp.single σ 1)) = 0 := by
      rw [singBoundary_single, one_smul, map_sum]
      exact Finset.sum_eq_zero fun i _ => by rw [map_zsmul, DD_small hU hV hUV (h.face i), smul_zero]
    simp only [rr, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply, e2,
      DD_small hU hV hUV h, map_zero, add_zero]

lemma bb {k : ℕ} (c : SChain (k + 2) X) : singBoundary k X (singBoundary (k + 1) X c) = 0 :=
  LinearMap.congr_fun (singBoundary_comp_singBoundary k X) c

lemma rr_boundary {k : ℕ} (c : SChain (k + 1) X) :
    singBoundary k X (rr hU hV hUV (k + 1) c) = rr hU hV hUV k (singBoundary k X c) := by
  cases k with
  | zero => simp [rr, bb]
  | succ k => simp [rr, bb]

end cover

lemma pair_congr {k : ℕ} {φ ψ : Co R k X} {c : SChain k X} (h : ∀ σ ∈ c.support, φ σ = ψ σ) :
    pair φ c = pair ψ c := by
  simp only [pair, Finsupp.liftAddHom_apply]
  exact Finsupp.sum_congr fun σ hσ => by simp [h σ hσ]

lemma pair_zero {k : ℕ} (c : SChain k X) : pair (0 : Co R k X) c = 0 := by
  have : pair (0 : Co R k X) = 0 := by apply hom_ext_single; intro σ; simp [pair_single]
  rw [this]; rfl

end Coh
end

/-! ## Part C3 -/

noncomputable section
namespace Coh
open MO416713.SingChain MO416713.MayerVietoris

variable {R : Type} [CommRing R] {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace Z]

/-- Corestriction of a simplex. -/
def lft {k : ℕ} (W : Set X) (σ : Sing k X) (h : Set.range σ ⊆ W) : Sing k W :=
  ⟨fun t => ⟨σ t, h ⟨t, rfl⟩⟩, σ.continuous.subtype_mk _⟩

lemma lft_sub {k : ℕ} (W : Set X) (τ : Sing k W) (h) : lft W ((subIncl W).comp τ) h = τ := by
  ext t; rfl

lemma range_sub {k : ℕ} (W : Set X) (τ : Sing k W) : Set.range ((subIncl W).comp τ) ⊆ W := by
  rintro _ ⟨t, rfl⟩; exact (τ t).2

section
variable {U V : Set X}

open Classical in
/-- Gluing of cochains defined on `U` and `V`, zero on simplices that are not small. -/
def glue {k : ℕ} (a : Co R k U) (b : Co R k V) : Co R k X := fun σ =>
  if h : Set.range σ ⊆ U then a (lft U σ h) else if h' : Set.range σ ⊆ V then b (lft V σ h') else 0

lemma glue_U {k : ℕ} (a : Co R k U) (b : Co R k V) : pb (subIncl U) (glue a b) = a := by
  ext τ
  rw [pb_apply, glue, dif_pos (range_sub U τ), lft_sub]

lemma glue_V {k : ℕ} {a : Co R k U} {b : Co R k V}
    (hab : pb (inclLeft U V) a = pb (inclRight U V) b) : pb (subIncl V) (glue a b) = b := by
  ext τ
  rw [pb_apply, glue]
  split_ifs with h h'
  · have h2 : Set.range ((subIncl V).comp τ) ⊆ U ∩ V := Set.subset_inter h (range_sub V τ)
    have := congrFun hab (lft (U ∩ V) _ h2)
    exact this
  · rw [lft_sub]
  · exact absurd (range_sub V τ) h'

/-- A cochain on `X` is determined on small simplices by its restrictions. -/
lemma small_of_restrict {k : ℕ} {x y : Co R k X} (h1 : pb (subIncl U) x = pb (subIncl U) y)
    (h2 : pb (subIncl V) x = pb (subIncl V) y) {σ : Sing k X} (h : Sm U V σ) : x σ = y σ := by
  rcases h with h | h
  · exact congrFun h1 (lft U σ h)
  · exact congrFun h2 (lft V σ h)

variable (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ)

/-- Precomposition with the retraction onto small chains. -/
def rs {k : ℕ} (y : Co R k X) : Co R k X := fun σ => pair y (rr hU hV hUV k (Finsupp.single σ 1))

lemma pair_rs {k : ℕ} (y : Co R k X) (c : SChain k X) :
    pair (rs hU hV hUV y) c = pair y (rr hU hV hUV k c) := pair_pullL y _ c

lemma d_rs {k : ℕ} (y : Co R k X) : d k (rs hU hV hUV y) = rs hU hV hUV (d k y) := by
  ext σ
  have e := pair_d (rs hU hV hUV y) (Finsupp.single σ 1)
  rw [pair_single, one_smul, pair_rs, ← rr_boundary, ← pair_d] at e
  exact e

lemma rs_small {k : ℕ} (y : Co R k X) {σ : Sing k X} (h : Sm U V σ) : rs hU hV hUV y σ = y σ := by
  rw [rs, rr_of_small hU hV hUV h, pair_single, one_smul]

lemma rs_U {k : ℕ} (y : Co R k X) : pb (subIncl U) (rs hU hV hUV y) = pb (subIncl U) y := by
  ext τ; exact rs_small hU hV hUV y (Or.inl (range_sub U τ))
lemma rs_V {k : ℕ} (y : Co R k X) : pb (subIncl V) (rs hU hV hUV y) = pb (subIncl V) y := by
  ext τ; exact rs_small hU hV hUV y (Or.inr (range_sub V τ))

lemma rs_congr {k : ℕ} {x y : Co R k X} (h1 : pb (subIncl U) x = pb (subIncl U) y)
    (h2 : pb (subIncl V) x = pb (subIncl V) y) : rs hU hV hUV x = rs hU hV hUV y := by
  ext σ
  exact pair_congr fun τ hτ => small_of_restrict h1 h2 (rr_small hU hV hUV σ τ hτ)

include hU hV hUV in
/-- Gluing of cocycles. -/
lemma glue_cocycle {k : ℕ} {a : Co R k U} {b : Co R k V} (ha : d k a = 0) (hb : d k b = 0)
    (hab : pb (inclLeft U V) a = pb (inclRight U V) b) :
    ∃ x : Co R k X, d k x = 0 ∧ pb (subIncl U) x = a ∧ pb (subIncl V) x = b := by
  refine ⟨rs hU hV hUV (glue a b), ?_, ?_, ?_⟩
  · rw [d_rs, rs_congr hU hV hUV (y := 0)]
    · ext σ; exact pair_zero _
    · rw [pb_d, glue_U, ha, map_zero]
    · rw [pb_d, glue_V hab, hb, map_zero]
  · rw [rs_U, glue_U]
  · rw [rs_V, glue_V hab]

lemma pair_of_zero {k : ℕ} {φ : Co R k X} (h : φ = 0) (c : SChain k X) : pair φ c = 0 := by
  rw [h, pair_zero]

lemma cob_of_rs {k : ℕ} {x : Co R (k + 1) X} (hx : d (k + 1) x = 0)
    (h : rs hU hV hUV x ∈ B R X (k + 1)) : x ∈ B R X (k + 1) := by
  obtain ⟨y, hy⟩ := h
  refine ⟨y - fun σ => pair x (DD hU hV hUV k (Finsupp.single σ 1)), ?_⟩
  rw [map_sub, hy]
  ext σ
  have e := pair_d (fun σ => pair x (DD hU hV hUV k (Finsupp.single σ 1))) (Finsupp.single σ 1)
  rw [pair_single, one_smul, pair_pullL] at e
  rw [Pi.sub_apply, e, rs, rr]
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply, map_add]
  rw [← pair_d, pair_of_zero hx, pair_single]; simp

include hU hV hUV in
/-- A cocycle whose restrictions bound compatibly is a coboundary. -/
lemma cob_of_restrict {k : ℕ} {x : Co R (k + 1) X} (hx : d (k + 1) x = 0) {a : Co R k U}
    {b : Co R k V} (ha : pb (subIncl U) x = d k a) (hb : pb (subIncl V) x = d k b)
    (hab : pb (inclLeft U V) a = pb (inclRight U V) b) : x ∈ B R X (k + 1) := by
  apply cob_of_rs hU hV hUV hx
  refine ⟨rs hU hV hUV (glue a b), ?_⟩
  rw [d_rs]
  apply rs_congr
  · rw [pb_d, glue_U, ha]
  · rw [pb_d, glue_V hab, hb]

open Classical in
/-- Extension by zero from `U ∩ V` to `U`. -/
def ez {k : ℕ} (c : Co R k (U ∩ V : Set X)) : Co R k U := fun σ =>
  if h : Set.range ((subIncl U).comp σ) ⊆ U ∩ V then c (lft _ _ h) else 0

lemma ez_res {k : ℕ} (c : Co R k (U ∩ V : Set X)) : pb (inclLeft U V) (ez c) = c := by
  ext τ
  have h : Set.range ((subIncl U).comp ((inclLeft U V).comp τ)) ⊆ U ∩ V := by
    rintro _ ⟨t, rfl⟩; exact (τ t).2
  rw [pb_apply, ez, dif_pos h]; rfl

lemma ez_smul {k : ℕ} (r : R) (c : Co R k (U ∩ V : Set X)) : ez (r • c) = r • ez c := by
  ext σ; simp only [ez, Pi.smul_apply]; split_ifs <;> simp

/-! ### Mayer–Vietoris on cohomology -/

/-- `x` represents the connecting class of the cocycle `c`. -/
def IsDel {k : ℕ} (c : Co R k (U ∩ V : Set X)) (x : Co R (k + 1) X) : Prop :=
  d (k + 1) x = 0 ∧ ∃ e : Co R k U, pb (inclLeft U V) e = c ∧ pb (subIncl U) x = d k e ∧
    pb (subIncl V) x = 0

include hU hV hUV in
lemma isDel_exists {k : ℕ} {c : Co R k (U ∩ V : Set X)} (hc : d k c = 0) :
    ∃ x, IsDel c x := by
  obtain ⟨x, h1, h2, h3⟩ := glue_cocycle hU hV hUV (a := d k (ez c)) (b := 0) (d_d _) (map_zero _)
    (by rw [pb_d, ez_res, hc, map_zero])
  exact ⟨x, h1, ez c, ez_res c, h2, h3⟩

include hU hV hUV in
lemma isDel_bound {k : ℕ} {c : Co R k (U ∩ V : Set X)} {x} (h : IsDel c x)
    {a : Co R k U} {b : Co R k V} (ha : d k a = 0) (hb : d k b = 0)
    (hc : c - (pb (inclLeft U V) a - pb (inclRight U V) b) ∈ B R _ k) : x ∈ B R X (k + 1) := by
  obtain ⟨h0, e, h1, h2, h3⟩ := h
  cases k with
  | zero =>
    have hc' := (Submodule.mem_bot R).1 hc
    refine cob_of_restrict hU hV hUV h0 (a := e - a) (b := -b) ?_ ?_ ?_
    · rw [map_sub, ha, h2, sub_zero]
    · rw [map_neg, hb, h3, neg_zero]
    · rw [map_sub, h1, map_neg, ← sub_eq_zero, ← hc']; abel
  | succ k =>
    obtain ⟨g, hg⟩ := hc
    refine cob_of_restrict hU hV hUV h0 (a := e - a - d k (ez g)) (b := -b) ?_ ?_ ?_
    · rw [map_sub, map_sub, ha, h2, d_d, sub_zero, sub_zero]
    · rw [map_neg, hb, h3, neg_zero]
    · rw [map_sub, map_sub, pb_d, ez_res, hg, h1, map_neg, ← sub_eq_zero]; abel

include hU hV hUV in
lemma isDel_unique {k : ℕ} {c c' : Co R k (U ∩ V : Set X)} {x x'} (h : IsDel c x) (h' : IsDel c' x')
    (hc : c - c' ∈ B R _ k) : x - x' ∈ B R X (k + 1) := by
  obtain ⟨h0, e, h1, h2, h3⟩ := h
  obtain ⟨h0', e', h1', h2', h3'⟩ := h'
  refine isDel_bound hU hV hUV (c := c - c') (a := 0) (b := 0)
    ⟨by rw [map_sub, h0, h0', sub_zero], e - e', by rw [map_sub, h1, h1'],
      by rw [map_sub, map_sub, h2, h2'], by rw [map_sub, h3, h3', sub_zero]⟩
    (map_zero _) (map_zero _) (by simpa using hc)

/-- The connecting map. -/
def del {k : ℕ} (c : H R k (U ∩ V : Set X)) : H R (k + 1) X :=
  Quotient.liftOn' c (fun φ => cls (isDel_exists hU hV hUV φ.2).choose
    (isDel_exists hU hV hUV φ.2).choose_spec.1) (by
    intro φ ψ h
    have h' : φ.1 - ψ.1 ∈ B R _ k := by
      have := (Submodule.quotientRel_def _).1 h; exact this
    rw [cls_eq]
    exact isDel_unique hU hV hUV (isDel_exists hU hV hUV φ.2).choose_spec
      (isDel_exists hU hV hUV ψ.2).choose_spec h')

lemma del_cls {k : ℕ} {c : Co R k (U ∩ V : Set X)} (hc) {x} (h : IsDel c x) :
    del hU hV hUV (cls c hc) = cls x h.1 := by
  change cls _ _ = _
  rw [cls_eq]
  refine isDel_unique hU hV hUV (isDel_exists hU hV hUV hc).choose_spec h ?_
  rw [sub_self]; exact Submodule.zero_mem _

lemma del_add {k : ℕ} (a b : H R k (U ∩ V : Set X)) :
    del hU hV hUV (a + b) = del hU hV hUV a + del hU hV hUV b := by
  obtain ⟨φ, hφ, rfl⟩ := cls_surj a
  obtain ⟨ψ, hψ, rfl⟩ := cls_surj b
  obtain ⟨x, hx⟩ := isDel_exists hU hV hUV hφ
  obtain ⟨y, hy⟩ := isDel_exists hU hV hUV hψ
  rw [del_cls hU hV hUV hφ hx, del_cls hU hV hUV hψ hy, cls_add, cls_add]
  obtain ⟨h0, e, h1, h2, h3⟩ := hx
  obtain ⟨h0', e', h1', h2', h3'⟩ := hy
  exact del_cls hU hV hUV _ ⟨by rw [map_add, h0, h0', add_zero], e + e', by rw [map_add, h1, h1'],
      by rw [map_add, map_add, h2, h2'], by rw [map_add, h3, h3', add_zero]⟩

lemma del_smul {k : ℕ} (r : R) (a : H R k (U ∩ V : Set X)) :
    del hU hV hUV (r • a) = r • del hU hV hUV a := by
  obtain ⟨φ, hφ, rfl⟩ := cls_surj a
  obtain ⟨x, hx⟩ := isDel_exists hU hV hUV hφ
  rw [del_cls hU hV hUV hφ hx, cls_smul, cls_smul]
  obtain ⟨h0, e, h1, h2, h3⟩ := hx
  exact del_cls hU hV hUV _ ⟨by rw [map_smul, h0, smul_zero], r • e, by rw [map_smul, h1],
      by rw [map_smul, map_smul, h2], by rw [map_smul, h3, smul_zero]⟩

lemma del_res {k : ℕ} (a : H R k U) (b : H R k V) :
    del hU hV hUV (hm (inclLeft U V) a - hm (inclRight U V) b) = 0 := by
  obtain ⟨φ, hφ, rfl⟩ := cls_surj a
  obtain ⟨ψ, hψ, rfl⟩ := cls_surj b
  rw [hm_cls, hm_cls, cls_sub]
  obtain ⟨x, hx⟩ := isDel_exists hU hV hUV (c := pb (inclLeft U V) φ - pb (inclRight U V) ψ)
    (by rw [map_sub, pb_Z _ hφ, pb_Z _ hψ, sub_zero])
  rw [del_cls hU hV hUV _ hx, cls_eq_zero]
  refine isDel_bound hU hV hUV hx hφ hψ ?_
  rw [sub_self]; exact Submodule.zero_mem _

lemma del_eq_zero {k : ℕ} {c : H R k (U ∩ V : Set X)} (h : del hU hV hUV c = 0) :
    ∃ a b, c = hm (inclLeft U V) a - hm (inclRight U V) b := by
  obtain ⟨φ, hφ, rfl⟩ := cls_surj c
  obtain ⟨x, hx⟩ := isDel_exists hU hV hUV hφ
  rw [del_cls hU hV hUV hφ hx, cls_eq_zero] at h
  obtain ⟨y, hy⟩ := h
  obtain ⟨h0, e, h1, h2, h3⟩ := hx
  refine ⟨cls (e - pb (subIncl U) y) ?_, cls (- pb (subIncl V) y) ?_, ?_⟩
  · rw [map_sub, ← pb_d, hy, h2, sub_self]
  · rw [map_neg, ← pb_d, hy, h3, neg_zero]
  · rw [hm_cls, hm_cls, cls_sub]
    refine cls_congr ?_ _
    rw [map_sub, map_neg, h1, ← pb_comp, ← pb_comp]
    have : (subIncl U).comp (inclLeft U V) = (subIncl V).comp (inclRight U V) := by ext; rfl
    rw [this]; abel

lemma del_U {k : ℕ} (c : H R k (U ∩ V : Set X)) : hm (subIncl U) (del hU hV hUV c) = 0 := by
  obtain ⟨φ, hφ, rfl⟩ := cls_surj c
  obtain ⟨x, hx⟩ := isDel_exists hU hV hUV hφ
  rw [del_cls hU hV hUV hφ hx, hm_cls, cls_eq_zero]
  obtain ⟨h0, e, h1, h2, h3⟩ := hx
  exact ⟨e, h2.symm⟩

lemma del_V {k : ℕ} (c : H R k (U ∩ V : Set X)) : hm (subIncl V) (del hU hV hUV c) = 0 := by
  obtain ⟨φ, hφ, rfl⟩ := cls_surj c
  obtain ⟨x, hx⟩ := isDel_exists hU hV hUV hφ
  rw [del_cls hU hV hUV hφ hx, hm_cls, cls_eq_zero]
  obtain ⟨h0, e, h1, h2, h3⟩ := hx
  rw [h3]; exact Submodule.zero_mem _

include hU hV hUV in
lemma mv_glue {k : ℕ} {a : H R k U} {b : H R k V}
    (h : hm (inclLeft U V) a = hm (inclRight U V) b) :
    ∃ e : H R k X, hm (subIncl U) e = a ∧ hm (subIncl V) e = b := by
  obtain ⟨φ, hφ, rfl⟩ := cls_surj a
  obtain ⟨ψ, hψ, rfl⟩ := cls_surj b
  rw [hm_cls, hm_cls, cls_eq] at h
  cases k with
  | zero =>
    obtain ⟨x, h0, h1, h2⟩ := glue_cocycle hU hV hUV hφ hψ (sub_eq_zero.1 ((Submodule.mem_bot R).1 h))
    exact ⟨cls x h0, cls_congr h1 _, cls_congr h2 _⟩
  | succ k =>
    obtain ⟨g, hg⟩ := h
    obtain ⟨x, h0, h1, h2⟩ := glue_cocycle hU hV hUV (a := φ - d k (ez g)) (b := ψ)
      (by rw [map_sub, hφ, d_d, sub_zero]) hψ (by rw [map_sub, pb_d, ez_res, hg]; abel)
    refine ⟨cls x h0, ?_, cls_congr h2 _⟩
    rw [hm_cls, cls_eq, h1]
    exact ⟨-ez g, by rw [map_neg]; abel⟩

lemma sing0_small (hUV : U ∪ V = Set.univ) (σ : Sing 0 X) : Sm U V σ := by
  have hs : ∀ t s : StdSimp 0, t = s := fun t s => Subsingleton.elim _ _
  have h : σ default ∈ U ∪ V := by rw [hUV]; trivial
  rcases h with h | h
  · left; rintro _ ⟨t, rfl⟩; rwa [hs t default]
  · right; rintro _ ⟨t, rfl⟩; rwa [hs t default]

include hUV in
lemma mv_inj_zero {a : H R 0 X} (h1 : hm (subIncl U) a = 0) (h2 : hm (subIncl V) a = 0) : a = 0 := by
  obtain ⟨φ, hφ, rfl⟩ := cls_surj a
  rw [hm_cls, cls_eq_zero] at h1 h2
  rw [cls_eq_zero]
  refine (Submodule.mem_bot R).2 ?_
  ext σ
  exact small_of_restrict (y := 0) (by rw [map_zero]; exact (Submodule.mem_bot R).1 h1)
    (by rw [map_zero]; exact (Submodule.mem_bot R).1 h2) (sing0_small hUV σ)

lemma mv_ker {k : ℕ} {a : H R (k + 1) X} (h1 : hm (subIncl U) a = 0) (h2 : hm (subIncl V) a = 0) :
    ∃ c, a = del hU hV hUV c := by
  obtain ⟨φ, hφ, rfl⟩ := cls_surj a
  rw [hm_cls, cls_eq_zero] at h1 h2
  obtain ⟨u, hu⟩ := h1
  obtain ⟨v, hv⟩ := h2
  have hc : d k (pb (inclLeft U V) u - pb (inclRight U V) v) = 0 := by
    rw [map_sub, ← pb_d, ← pb_d, hu, hv, sub_eq_zero]; rfl
  obtain ⟨x, hx⟩ := isDel_exists hU hV hUV hc
  refine ⟨cls _ hc, ?_⟩
  rw [del_cls hU hV hUV hc hx, cls_eq]
  obtain ⟨h0, e, h1, h2, h3⟩ := hx
  refine cob_of_restrict hU hV hUV (a := u - e) (b := v) ?_ ?_ ?_ ?_
  · rw [map_sub, hφ, h0, sub_zero]
  · rw [map_sub, map_sub, h2, hu]
  · rw [map_sub, h3, hv, sub_zero]
  · rw [map_sub, h1]; abel

lemma cup_del {p q n : ℕ} (h : p + q = n) (w : H R p X) (c : H R q (U ∩ V : Set X)) :
    hcup (show p + (q + 1) = n + 1 by omega) w (del hU hV hUV c) =
      (-1 : R) ^ p • del hU hV hUV (hcup h (hm (subIncl (U ∩ V)) w) c) := by
  obtain ⟨φ, hφ, rfl⟩ := cls_surj w
  obtain ⟨ψ, hψ, rfl⟩ := cls_surj c
  obtain ⟨x, hx⟩ := isDel_exists hU hV hUV hψ
  rw [del_cls hU hV hUV hψ hx, hcup_cls, hm_cls, hcup_cls, ← del_smul, cls_smul]
  obtain ⟨h0, e, h1, h2, h3⟩ := hx
  symm
  refine del_cls hU hV hUV _ ⟨cup_Z _ hφ h0, (-1 : R) ^ p • cup h (pb (subIncl U) φ) e, ?_, ?_, ?_⟩
  · rw [map_smul, pb_cup, h1]; rfl
  · rw [pb_cup, h2, map_smul, leibniz, pb_Z _ hφ]
    ext σ
    have : (-1 : R) ^ p * (-1 : R) ^ p = 1 := by rw [← mul_pow]; simp
    simp [cup, ← mul_assoc, this]
  · rw [pb_cup, h3]; ext σ; simp [cup]

lemma del_cup {p q n : ℕ} (h : p + q = n) (c : H R p (U ∩ V : Set X)) (w : H R q X) :
    hcup (show (p + 1) + q = n + 1 by omega) (del hU hV hUV c) w =
      del hU hV hUV (hcup h c (hm (subIncl (U ∩ V)) w)) := by
  obtain ⟨φ, hφ, rfl⟩ := cls_surj w
  obtain ⟨ψ, hψ, rfl⟩ := cls_surj c
  obtain ⟨x, hx⟩ := isDel_exists hU hV hUV hψ
  rw [del_cls hU hV hUV hψ hx, hcup_cls, hm_cls, hcup_cls]
  obtain ⟨h0, e, h1, h2, h3⟩ := hx
  symm
  refine del_cls hU hV hUV _ ⟨cup_Z _ h0 hφ, cup h e (pb (subIncl U) φ), ?_, ?_, ?_⟩
  · rw [pb_cup, h1]; rfl
  · rw [pb_cup, h2, leibniz, pb_Z _ hφ]
    ext σ; simp [cup]
  · rw [pb_cup, h3]; ext σ; simp [cup]

end
end Coh
end

/-! ## Part C4 -/

noncomputable section
namespace Coh
open MO416713.SingChain MO416713.MayerVietoris

variable {R : Type} [CommRing R] {E E' F : Type} [TopologicalSpace E] [TopologicalSpace E']
  [TopologicalSpace F]

/-- `E` has the cohomology of an `n`-sphere times `F`: `i` includes the fibre, `L` lifts classes
of the fibre, and `z` is the class coming from the sphere. -/
structure LH (n : ℕ) (i : C(F, E)) (L : ∀ k, H R k F → H R k E) (z : H R n E) : Prop where
  sec : ∀ k u, hm i (L k u) = u
  van : hm i z = 0
  low : ∀ k, k < n → ∀ a : H R k E, hm i a = 0 → a = 0
  ker : ∀ m k (h : m + n = k) (a : H R k E), hm i a = 0 → ∃ v, a = hcup h (L m v) z
  inj : ∀ m k (h : m + n = k) v, hcup h (L m v) z = 0 → v = 0
  comm : ∀ m k (h : m + n = k) (h' : n + m = k) v,
    hcup h' z (L m v) = (-1 : R) ^ (m * n) • hcup h (L m v) z

/-- Transfer along a cohomology isomorphism. -/
lemma LH.transfer {n : ℕ} {i : C(F, E)} {L : ∀ k, H R k F → H R k E} {z : H R n E} (h : LH n i L z)
    (φ : C(E', E)) (hφ : ∀ k, Function.Bijective (hm φ : H R k E → H R k E')) (i' : C(F, E'))
    (hi : φ.comp i' = i) : LH n i' (fun k u => hm φ (L k u)) (hm φ z) := by
  subst hi
  have e : ∀ {k} (a : H R k E), hm i' (hm φ a) = hm (φ.comp i') a := fun a => (hm_comp _ _ a).symm
  constructor
  · intro k u; rw [e, h.sec]
  · rw [e, h.van]
  · intro k hk a ha
    obtain ⟨b, rfl⟩ := (hφ k).2 a
    rw [h.low k hk b (by rwa [e] at ha), hm_zero]
  · intro m k hk a ha
    obtain ⟨b, rfl⟩ := (hφ k).2 a
    obtain ⟨v, hv⟩ := h.ker m k hk b (by rwa [e] at ha)
    exact ⟨v, by rw [hv, hm_hcup]⟩
  · intro m k hk v hv
    rw [← hm_hcup] at hv
    exact h.inj m k hk v ((hφ k).1 (by rw [hv, hm_zero]))
  · intro m k hk hk' v
    rw [← hm_hcup, h.comm m k hk hk', hm_smul, hm_hcup]

section step
variable {U V : Set E} (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ)
  (rU : C(U, F)) (rV : C(V, F)) (i : C(F, (U ∩ V : Set E)))

/-- The gluing step: passing from the intersection to the union raises the sphere by one. -/
lemma LH.step {n : ℕ} {ζ : H R n (U ∩ V : Set E)}
    (h : LH n i (fun k u => hm (rU.comp (inclLeft U V)) u) ζ)
    (hrU : rU.comp ((inclLeft U V).comp i) = .id F) (hrV : rV.comp ((inclRight U V).comp i) = .id F)
    (bU : ∀ k, Function.Bijective (hm rU : H R k F → H R k U))
    (bV : ∀ k, Function.Bijective (hm rV : H R k F → H R k V))
    (hrr : ∀ k (u : H R k F), hm (rU.comp (inclLeft U V)) u = hm (rV.comp (inclRight U V)) u)
    (L : ∀ k, H R k F → H R k E) (hLU : ∀ k u, hm (subIncl U) (L k u) = hm rU u)
    (hLV : ∀ k u, hm (subIncl V) (L k u) = hm rV u) :
    LH (n + 1) ((subIncl (U ∩ V)).comp i) L (del hU hV hUV ζ) := by
  have cU : ∀ {k} (a : H R k E),
      hm ((subIncl (U ∩ V)).comp i) a = hm ((inclLeft U V).comp i) (hm (subIncl U) a) := by
    intro k a; rw [← hm_comp]; rfl
  have cV : ∀ {k} (a : H R k E),
      hm ((subIncl (U ∩ V)).comp i) a = hm ((inclRight U V).comp i) (hm (subIncl V) a) := by
    intro k a; rw [← hm_comp]; rfl
  have LI : ∀ k (u : H R k F), hm (subIncl (U ∩ V)) (L k u) = hm (rU.comp (inclLeft U V)) u := by
    intro k u
    have : subIncl (U ∩ V) = (subIncl U).comp (inclLeft U V) := by ext; rfl
    rw [this, hm_comp, hLU, hm_comp]
  have zU : ∀ {k} (a : H R k E), hm ((subIncl (U ∩ V)).comp i) a = 0 → hm (subIncl U) a = 0 := by
    intro k a ha
    obtain ⟨u, hu⟩ := (bU k).2 (hm (subIncl U) a)
    rw [cU, ← hu, ← hm_comp, hrU, hm_id] at ha
    rw [← hu, ha, hm_zero]
  have zV : ∀ {k} (a : H R k E), hm ((subIncl (U ∩ V)).comp i) a = 0 → hm (subIncl V) a = 0 := by
    intro k a ha
    obtain ⟨u, hu⟩ := (bV k).2 (hm (subIncl V) a)
    rw [cV, ← hu, ← hm_comp, hrV, hm_id] at ha
    rw [← hu, ha, hm_zero]
  have del0 : ∀ k (u : H R k F), del hU hV hUV (hm (rU.comp (inclLeft U V)) u) = 0 := by
    intro k u
    have := del_res hU hV hUV (hm rU u) (0 : H R k V)
    rwa [hm_zero, sub_zero, ← hm_comp] at this
  have sg : ∀ (p : ℕ) {k} (x : H R k E), (-1 : R) ^ p • (-1 : R) ^ p • x = x := by
    intro p k x
    rw [smul_smul, ← mul_pow]; simp
  have hL : ∀ m k (hk : m + n = k) v, hcup (show m + (n + 1) = k + 1 by omega) (L m v)
      (del hU hV hUV ζ) =
      (-1 : R) ^ m • del hU hV hUV (hcup hk (hm (rU.comp (inclLeft U V)) v) ζ) := by
    intro m k hk v
    rw [cup_del hU hV hUV hk, LI]
  constructor
  · intro k u
    rw [cU, hLU, ← hm_comp, hrU, hm_id]
  · rw [cU, del_U, hm_zero]
  · intro k hk a ha
    cases k with
    | zero => exact mv_inj_zero hUV (zU a ha) (zV a ha)
    | succ k =>
      obtain ⟨c, rfl⟩ := mv_ker hU hV hUV (zU a ha) (zV a ha)
      have hc : c - hm (rU.comp (inclLeft U V)) (hm i c) = 0 := by
        apply h.low k (by omega)
        rw [hm_sub, h.sec, sub_self]
      rw [sub_eq_zero.1 hc, del0]
  · intro m k hk a ha
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨m + n, by omega⟩
    obtain ⟨c, rfl⟩ := mv_ker hU hV hUV (zU a ha) (zV a ha)
    obtain ⟨v, hv⟩ := h.ker m k (by omega) (c - hm (rU.comp (inclLeft U V)) (hm i c))
      (by rw [hm_sub, h.sec, sub_self])
    have hc : c = hcup (show m + n = k by omega) (hm (rU.comp (inclLeft U V)) v) ζ +
        hm (rU.comp (inclLeft U V)) (hm i c) := by rw [← hv]; abel
    have e1 : del hU hV hUV c =
        del hU hV hUV (hcup (show m + n = k by omega) (hm (rU.comp (inclLeft U V)) v) ζ) := by
      conv_lhs => rw [hc]
      rw [del_add, del0, add_zero]
    refine ⟨(-1 : R) ^ m • v, ?_⟩
    rw [hL m k (by omega), hm_smul, hcup_smul_left, del_smul, sg, e1]
  · intro m k hk v hv
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨m + n, by omega⟩
    rw [hL m k (by omega)] at hv
    have hv' : del hU hV hUV (hcup (show m + n = k by omega) (hm (rU.comp (inclLeft U V)) v) ζ) = 0 := by
      rw [← sg m (del hU hV hUV _), hv, smul_zero]
    obtain ⟨a, b, hab⟩ := del_eq_zero hU hV hUV hv'
    obtain ⟨a, rfl⟩ := (bU _).2 a
    obtain ⟨b, rfl⟩ := (bV _).2 b
    rw [← hm_comp, ← hm_comp, ← hrr, ← hm_sub] at hab
    have h0 : hm i (hcup (show m + n = k by omega) (hm (rU.comp (inclLeft U V)) v) ζ) = 0 := by
      rw [hm_hcup, h.van, hcup_zero_right]
    rw [hab, h.sec] at h0
    rw [h0, hm_zero] at hab
    exact h.inj m k _ v hab
  · intro m k hk hk' v
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨m + n, by omega⟩
    rw [hL m k (by omega), del_cup hU hV hUV (show n + m = k by omega), LI,
      h.comm m k (by omega) (by omega), del_smul, smul_smul]
    congr 1
    rw [← pow_add, show m * (n + 1) + m = m * n + 2 * m by ring, pow_add, pow_mul]; simp

include hU hV hUV in
/-- Lifts of fibre classes exist as soon as the two retractions agree on the intersection. -/
lemma exists_lift (hrr : ∀ k (u : H R k F),
      hm (rU.comp (inclLeft U V)) u = hm (rV.comp (inclRight U V)) u) :
    ∃ L : ∀ k, H R k F → H R k E, (∀ k u, hm (subIncl U) (L k u) = hm rU u) ∧
      (∀ k u, hm (subIncl V) (L k u) = hm rV u) := by
  have : ∀ k (u : H R k F), ∃ e : H R k E, hm (subIncl U) e = hm rU u ∧ hm (subIncl V) e = hm rV u := by
    intro k u
    exact mv_glue hU hV hUV (by rw [← hm_comp, ← hm_comp, hrr])
  choose L h1 h2 using this
  exact ⟨L, h1, h2⟩

end step

/-! ### Spheres in coordinates -/

/-- The unit sphere in `ℝ^(n+1)`, in coordinates. -/
abbrev Sph (n : ℕ) : Type := {v : Fin (n + 1) → ℝ // ∑ i, v i ^ 2 = 1}

lemma sq_pos_of_ne {n : ℕ} {u : Fin (n + 1) → ℝ} (h : u ≠ 0) : 0 < ∑ i, u i ^ 2 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h
  exact Finset.sum_pos' (fun j _ => sq_nonneg _) ⟨i, Finset.mem_univ i, by
    have : u i ≠ 0 := hi
    positivity⟩

/-- Normalisation. -/
def nrm {n : ℕ} (u : Fin (n + 1) → ℝ) : Fin (n + 1) → ℝ := fun i => u i / √(∑ j, u j ^ 2)

lemma nrm_mem {n : ℕ} {u : Fin (n + 1) → ℝ} (h : u ≠ 0) : ∑ i, nrm u i ^ 2 = 1 := by
  have := sq_pos_of_ne h
  simp only [nrm, div_pow, Real.sq_sqrt this.le, ← Finset.sum_div]
  exact div_self this.ne'

lemma nrm_of_mem {n : ℕ} (v : Sph n) : nrm v.1 = v.1 := by
  funext i; simp [nrm, v.2]

lemma continuous_nrm {n : ℕ} {T : Type} [TopologicalSpace T] {g : T → Fin (n + 1) → ℝ}
    (hg : Continuous g) (h0 : ∀ t, g t ≠ 0) : Continuous fun t => nrm (g t) := by
  refine continuous_pi fun i => ?_
  refine Continuous.div (by fun_prop) (by fun_prop) fun t => ?_
  exact (Real.sqrt_pos.2 (sq_pos_of_ne (h0 t))).ne'

lemma Sph.ne_zero {n : ℕ} (v : Sph n) : v.1 ≠ 0 := by
  intro h; have := v.2; rw [h] at this; simp at this

/-- Straight-line homotopies, normalised, inside a subset of `Sph n × F`. -/
lemma line_homotopic {n : ℕ} {T : Type} [TopologicalSpace T] {W : Set (Sph n × F)}
    (f g : C(T, W)) (hs : ∀ t, (f t).1.2 = (g t).1.2)
    (h0 : ∀ (s : unitInterval) t, (1 - (s : ℝ)) • (f t).1.1.1 + (s : ℝ) • (g t).1.1.1 ≠ 0)
    (hW : ∀ (s : unitInterval) t, ((⟨nrm ((1 - (s : ℝ)) • (f t).1.1.1 + (s : ℝ) • (g t).1.1.1),
      nrm_mem (h0 s t)⟩ : Sph n), (f t).1.2) ∈ W) : f.Homotopic g := by
  have hg : Continuous fun p : unitInterval × T =>
      (1 - (p.1 : ℝ)) • (f p.2).1.1.1 + (p.1 : ℝ) • (g p.2).1.1.1 := by fun_prop
  have hn := continuous_nrm hg fun p => h0 p.1 p.2
  have h2 : Continuous fun p : unitInterval × T => (f p.2).1.2 := by fun_prop
  let K : C(unitInterval × T, W) :=
    ⟨fun p => ⟨(⟨nrm ((1 - (p.1 : ℝ)) • (f p.2).1.1.1 + (p.1 : ℝ) • (g p.2).1.1.1),
      nrm_mem (h0 p.1 p.2)⟩, (f p.2).1.2), hW p.1 p.2⟩,
      ((hn.subtype_mk _).prodMk h2).subtype_mk _⟩
  refine ⟨⟨K, fun t => ?_, fun t => ?_⟩⟩
  · refine Subtype.ext (Prod.ext (Subtype.ext ?_) rfl)
    simp [K, nrm_of_mem]
  · refine Subtype.ext (Prod.ext (Subtype.ext ?_) (hs t))
    simp [K, nrm_of_mem]

end Coh
end

/-! ## Part C5 -/

noncomputable section
namespace Coh
open MO416713.SingChain MO416713.MayerVietoris

variable {R : Type} [CommRing R] {F : Type} [TopologicalSpace F]

/-! ### The zero-dimensional sphere -/

lemma sq1 {x : ℝ} (h : x ^ 2 = 1) : x = 1 ∨ x = -1 := by
  have : (x - 1) * (x + 1) = 0 := by linear_combination h
  rcases mul_eq_zero.1 this with h | h
  · left; linarith
  · right; linarith

lemma cco {n : ℕ} (i : Fin (n + 1)) : Continuous fun v : Sph n => v.1 i :=
  (continuous_apply i).comp continuous_subtype_val

def posPt : Sph 0 := ⟨fun _ => 1, by simp⟩
def negPt : Sph 0 := ⟨fun _ => -1, by simp⟩

lemma sph0_cases (v : Sph 0) : (0 < v.1 0 ∧ v = posPt) ∨ (v.1 0 < 0 ∧ v = negPt) := by
  have h := v.2
  rw [Fin.sum_univ_one] at h
  have hx : ∀ c : ℝ, v.1 0 = c → v.1 = fun _ => c := by
    intro c hc; funext i; rw [← hc, Subsingleton.elim (α := Fin 1) i 0]
  rcases sq1 h with h | h
  · left; exact ⟨by rw [h]; norm_num, Subtype.ext (hx _ h)⟩
  · right; exact ⟨by rw [h]; norm_num, Subtype.ext (hx _ h)⟩

/-- Inclusion of a fibre. -/
def fib {S : Type} [TopologicalSpace S] (F : Type) [TopologicalSpace F] (b : S) : C(F, S × F) :=
  ⟨fun f => (b, f), by fun_prop⟩
def prF (S : Type) [TopologicalSpace S] (F : Type) [TopologicalSpace F] : C(S × F, F) :=
  ⟨Prod.snd, continuous_snd⟩

lemma prF_fib {S : Type} [TopologicalSpace S] (b : S) : (prF S F).comp (fib F b) = .id F := rfl

def UU (F : Type) : Set (Sph 0 × F) := {x | 0 < x.1.1 0}
def VV (F : Type) : Set (Sph 0 × F) := {x | x.1.1 0 < 0}

lemma UU_open : IsOpen (UU F) := isOpen_lt continuous_const ((cco 0).comp continuous_fst)
lemma VV_open : IsOpen (VV F) := isOpen_lt ((cco 0).comp continuous_fst) continuous_const
lemma UV_univ : UU F ∪ VV F = Set.univ := by
  ext x; simp only [Set.mem_union, UU, VV, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
  rcases sph0_cases x.1 with h | h
  · exact Or.inl h.1
  · exact Or.inr h.1

lemma incU : subIncl (UU F) = (fib F posPt).comp ((prF (Sph 0) F).comp (subIncl (UU F))) := by
  ext1 x
  refine Prod.ext ?_ rfl
  rcases sph0_cases x.1.1 with h | h
  · exact h.2
  · exact absurd x.2 (not_lt.2 h.1.le)
lemma incV : subIncl (VV F) = (fib F negPt).comp ((prF (Sph 0) F).comp (subIncl (VV F))) := by
  ext1 x
  refine Prod.ext ?_ rfl
  rcases sph0_cases x.1.1 with h | h
  · exact absurd x.2 (not_lt.2 h.1.le)
  · exact h.2

instance (k : ℕ) : Subsingleton (H R k (UU F ∩ VV F : Set _)) := by
  have : IsEmpty (Sing k (UU F ∩ VV F : Set (Sph 0 × F))) := by
    refine ⟨fun σ => ?_⟩
    have h := (σ (stdVerts k 0)).2
    have a : (0 : ℝ) < (σ (stdVerts k 0)).1.1.1 0 := h.1
    have b : (σ (stdVerts k 0)).1.1.1 0 < (0 : ℝ) := h.2
    exact absurd a (not_lt.2 b.le)
  refine ⟨fun a b => ?_⟩
  obtain ⟨φ, hφ, rfl⟩ := cls_surj a
  obtain ⟨ψ, hψ, rfl⟩ := cls_surj b
  exact cls_congr (Subsingleton.elim _ _) _

lemma detect {k : ℕ} {a : H R k (Sph 0 × F)} (h1 : hm (fib F posPt) a = 0)
    (h2 : hm (fib F negPt) a = 0) : a = 0 := by
  have e1 : hm (subIncl (UU F)) a = 0 := by rw [incU, hm_comp, h1, hm_zero]
  have e2 : hm (subIncl (VV F)) a = 0 := by rw [incV, hm_comp, h2, hm_zero]
  cases k with
  | zero => exact mv_inj_zero UV_univ e1 e2
  | succ k =>
    obtain ⟨c, rfl⟩ := mv_ker UU_open VV_open UV_univ e1 e2
    rw [Subsingleton.elim c 0, ← zero_smul R (0 : H R k _), del_smul, zero_smul]

lemma exists_zeta0 : ∃ z : H R 0 (Sph 0 × F), hm (fib F posPt) z = 0 ∧ hm (fib F negPt) z = one := by
  obtain ⟨e, h1, h2⟩ := mv_glue (R := R) UU_open VV_open UV_univ (a := (0 : H R 0 (UU F)))
    (b := (one : H R 0 (VV F))) (Subsingleton.elim _ _)
  refine ⟨e, ?_, ?_⟩
  · have : fib F posPt = (subIncl (UU F)).comp
        ⟨fun f => ⟨(posPt, f), by simp [UU, posPt]⟩, by fun_prop⟩ := rfl
    rw [this, hm_comp, h1, hm_zero]
  · have : fib F negPt = (subIncl (VV F)).comp
        ⟨fun f => ⟨(negPt, f), by simp [VV, negPt]⟩, by fun_prop⟩ := rfl
    rw [this, hm_comp, h2]; rfl

lemma LH_zero : ∃ z : H R 0 (Sph 0 × F),
    LH 0 (fib F posPt) (fun k u => hm (prF (Sph 0) F) u) z := by
  obtain ⟨z, h1, h2⟩ := exists_zeta0 (R := R) (F := F)
  have p1 : ∀ {k} (u : H R k F) (b : Sph 0), hm (fib F b) (hm (prF (Sph 0) F) u) = u := by
    intro k u b; rw [← hm_comp, prF_fib, hm_id]
  refine ⟨z, ⟨fun k u => p1 u _, h1, fun k hk => by omega, ?_, ?_, ?_⟩⟩
  · intro m k hk a ha
    obtain rfl : m = k := by omega
    refine ⟨hm (fib F negPt) a, ?_⟩
    rw [← sub_eq_zero]
    apply detect
    · rw [hm_sub, hm_hcup, ha, h1, hcup_zero_right, sub_zero]
    · rw [hm_sub, hm_hcup, h2, hcup_one, p1, sub_self]
  · intro m k hk v hv
    obtain rfl : m = k := by omega
    have := congrArg (hm (fib F negPt)) hv
    rwa [hm_hcup, h2, hcup_one, p1, hm_zero] at this
  · intro m k hk hk' v
    obtain rfl : m = k := by omega
    rw [mul_zero, pow_zero, one_smul, ← sub_eq_zero]
    apply detect
    · rw [hm_sub, hm_hcup, hm_hcup, h1, hcup_zero_right, hcup_zero_left, sub_zero]
    · rw [hm_sub, hm_hcup, hm_hcup, h2, hcup_one, one_hcup, sub_self]

/-! ### The inductive step -/

/-- Base points on the equators. -/
def bpt : ∀ n : ℕ, Sph n
  | 0 => posPt
  | n + 1 => ⟨Fin.cons 0 (bpt n).1, by rw [Fin.sum_univ_succ]; simp [(bpt n).2]⟩

/-- Complement of the south pole, and of the north pole. -/
def Up (n : ℕ) (F : Type) : Set (Sph (n + 1) × F) := {x | -1 < x.1.1 0}
def Vp (n : ℕ) (F : Type) : Set (Sph (n + 1) × F) := {x | x.1.1 0 < 1}

variable {n : ℕ}
lemma Up_open : IsOpen (Up n F) := isOpen_lt continuous_const ((cco 0).comp continuous_fst)
lemma Vp_open : IsOpen (Vp n F) := isOpen_lt ((cco 0).comp continuous_fst) continuous_const
lemma UpVp : Up n F ∪ Vp n F = Set.univ := by
  ext x; simp only [Set.mem_union, Up, Vp, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
  by_cases h : x.1.1 0 < 1
  · exact Or.inr h
  · left; linarith [not_lt.1 h]

/-- The poles. -/
def pole (n : ℕ) (ε : ℝ) (h : ε ^ 2 = 1) : Sph (n + 1) :=
  ⟨Fin.cons ε 0, by rw [Fin.sum_univ_succ]; simp [h]⟩

lemma tail_sq (v : Sph (n + 1)) : v.1 0 ^ 2 + ∑ i : Fin (n + 1), v.1 i.succ ^ 2 = 1 := by
  have := v.2; rwa [Fin.sum_univ_succ] at this

/-- Normalised combinations stay away from the opposite pole. -/
lemma nrm_gt {u : Fin (n + 2) → ℝ} (h0 : u ≠ 0) (h : 0 < u 0 ∨ ∃ i : Fin (n + 1), u i.succ ≠ 0) :
    -1 < nrm u 0 := by
  by_contra hc
  have h1 := nrm_mem h0
  rw [Fin.sum_univ_succ] at h1
  have hp := Real.sqrt_pos.2 (sq_pos_of_ne h0)
  rcases h with h | ⟨i, hi⟩
  · have : 0 < nrm u 0 := div_pos h hp
    linarith
  · have h2 : 0 < ∑ i : Fin (n + 1), nrm u i.succ ^ 2 := by
      refine Finset.sum_pos' (fun j _ => sq_nonneg _) ⟨i, Finset.mem_univ i, ?_⟩
      have : nrm u i.succ ≠ 0 := div_ne_zero hi hp.ne'
      positivity
    nlinarith

lemma nrm_neg (u : Fin (n + 1) → ℝ) : nrm (-u) = -nrm u := by
  funext i; simp [nrm, neg_div]

lemma nrm_lt {u : Fin (n + 2) → ℝ} (h0 : u ≠ 0) (h : u 0 < 0 ∨ ∃ i : Fin (n + 1), u i.succ ≠ 0) :
    nrm u 0 < 1 := by
  have := nrm_gt (u := -u) (neg_ne_zero.2 h0) (by simpa using h)
  rw [nrm_neg] at this
  simp only [Pi.neg_apply] at this; linarith

lemma tail_ne_of {v : Sph (n + 1)} (h1 : -1 < v.1 0) (h2 : v.1 0 < 1) :
    ∃ i : Fin (n + 1), v.1 i.succ ≠ 0 := by
  by_contra hc
  push Not at hc
  have := tail_sq v
  simp only [hc] at this
  simp at this
  rcases this with h | h <;> linarith

/-- On the complement of one pole the projection to `F` is a homotopy equivalence. -/
lemma bij_cap (W : Set (Sph (n + 1) × F)) (ε : ℝ) (hε : ε ^ 2 = 1)
    (hW : ∀ x : Sph (n + 1) × F, x ∈ W ↔ -1 < ε * x.1.1 0) (k : ℕ) :
    Function.Bijective (hm ((prF _ F).comp (subIncl W)) : H R k F → H R k W) := by
  let j : C(F, W) := ⟨fun f => ⟨(pole n ε hε, f), by
    rw [hW]; simp only [pole, Fin.cons_zero]; nlinarith⟩, by fun_prop⟩
  refine hm_bij_of_htpy _ j ?_ (ContinuousMap.Homotopic.refl _)
  have key : ∀ (s : unitInterval) (t : W),
      0 < ε * ((1 - (s : ℝ)) • (pole n ε hε).1 + (s : ℝ) • t.1.1.1) 0 ∨
      ∃ i : Fin (n + 1), ((1 - (s : ℝ)) • (pole n ε hε).1 + (s : ℝ) • t.1.1.1) i.succ ≠ 0 := by
    intro s t
    have ht := (hW t.1).1 t.2
    have hs0 := s.2.1
    have hs1 := s.2.2
    simp only [pole, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.cons_zero, Fin.cons_succ,
      Pi.zero_apply, mul_zero, zero_add]
    by_cases hc : ∃ i : Fin (n + 1), (s : ℝ) * t.1.1.1 i.succ ≠ 0
    · exact Or.inr hc
    · left
      push Not at hc
      rcases eq_or_lt_of_le hs0 with h | h
      · rw [← h]; nlinarith
      · have hc' : ∀ i : Fin (n + 1), t.1.1.1 i.succ = 0 := fun i =>
          (mul_eq_zero.1 (hc i)).resolve_left h.ne'
        have h2 := tail_sq t.1.1
        simp only [hc'] at h2
        have h3 : (ε * t.1.1.1 0) ^ 2 = 1 := by rw [mul_pow, hε]; simpa using h2
        have h4 : ε * t.1.1.1 0 = 1 := by nlinarith
        have : ε * ((1 - (s : ℝ)) * ε + s * t.1.1.1 0) = 1 := by
          linear_combination (1 - (s : ℝ)) * hε + (s : ℝ) * h4
        rw [this]; norm_num
  have h0 : ∀ (s : unitInterval) (t : W),
      (1 - (s : ℝ)) • (pole n ε hε).1 + (s : ℝ) • t.1.1.1 ≠ 0 := by
    intro s t h
    have := key s t
    rw [h] at this; simp at this
  refine line_homotopic _ _ (fun _ => rfl) h0 fun s t => ?_
  rw [hW]
  rcases sq1 hε with h | h
  · subst h
    rw [one_mul]
    exact nrm_gt (h0 s t) (by have h7 := key s t; simp only [one_mul] at h7; exact h7)
  · subst h
    have h5 := nrm_lt (h0 s t) ((key s t).imp (fun h' => by linarith) id)
    have h6 : ∀ a : ℝ, a < 1 → -1 < -1 * a := fun a h => by linarith
    exact h6 _ h5

/-- The equator projection. -/
def eqp : C((Up n F ∩ Vp n F : Set _), Sph n × F) where
  toFun x := (⟨nrm fun i => x.1.1.1 i.succ, nrm_mem (by
    obtain ⟨i, hi⟩ := tail_ne_of x.2.1 x.2.2
    exact fun h => hi (congrFun h i))⟩, x.1.2)
  continuous_toFun := by
    refine Continuous.prodMk (Continuous.subtype_mk (continuous_nrm (continuous_pi fun i =>
      (cco i.succ).comp (continuous_fst.comp continuous_subtype_val)) ?_) _)
      (continuous_snd.comp continuous_subtype_val)
    intro x h
    obtain ⟨i, hi⟩ := tail_ne_of x.2.1 x.2.2
    exact hi (congrFun h i)

/-- The equator inclusion. -/
def eqi : C(Sph n × F, (Up n F ∩ Vp n F : Set _)) where
  toFun x := ⟨(⟨Fin.cons 0 x.1.1, by rw [Fin.sum_univ_succ]; simp [x.1.2]⟩, x.2),
    by simp [Up], by simp [Vp]⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.prodMk (Continuous.subtype_mk ?_ _) (by fun_prop)) _
    refine continuous_pi fun i => ?_
    refine Fin.cases ?_ (fun i => ?_) i
    · simpa using continuous_const
    · simp only [Fin.cons_succ]; exact (cco i).comp continuous_fst

lemma eqp_eqi : (eqp (n := n) (F := F)).comp eqi = .id _ := by
  ext1 x
  refine Prod.ext (Subtype.ext ?_) rfl
  simp only [eqp, eqi, ContinuousMap.comp_apply, ContinuousMap.coe_mk, Fin.cons_succ]
  exact nrm_of_mem x.1

lemma eqp_bij (k : ℕ) : Function.Bijective (hm (eqp (n := n) (F := F)) : H R k _ → H R k _) := by
  refine hm_bij_of_htpy _ eqi ?_ (by rw [eqp_eqi])
  have key : ∀ (s : unitInterval) (t : (Up n F ∩ Vp n F : Set _)), ∃ i : Fin (n + 1),
      ((1 - (s : ℝ)) • (eqi (eqp t)).1.1.1 + (s : ℝ) • t.1.1.1) i.succ ≠ 0 := by
    intro s t
    obtain ⟨i, hi⟩ := tail_ne_of t.2.1 t.2.2
    refine ⟨i, ?_⟩
    have hu : (fun i : Fin (n + 1) => t.1.1.1 i.succ) ≠ 0 := fun h => hi (congrFun h i)
    have hp := Real.sqrt_pos.2 (sq_pos_of_ne hu)
    have e : ((1 - (s : ℝ)) • (eqi (eqp t)).1.1.1 + (s : ℝ) • t.1.1.1) i.succ =
        ((1 - (s : ℝ)) / √(∑ j : Fin (n + 1), t.1.1.1 j.succ ^ 2) + s) * t.1.1.1 i.succ := by
      simp only [eqp, eqi, ContinuousMap.coe_mk, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Fin.cons_succ, nrm]
      ring
    rw [e]
    refine mul_ne_zero (ne_of_gt ?_) hi
    rcases eq_or_lt_of_le s.2.1 with h | h
    · rw [← h]; simpa using hp
    · have : 0 ≤ (1 - (s : ℝ)) / √(∑ j : Fin (n + 1), t.1.1.1 j.succ ^ 2) :=
        div_nonneg (by linarith [s.2.2]) hp.le
      linarith
  have h0 : ∀ (s : unitInterval) (t : (Up n F ∩ Vp n F : Set _)),
      (1 - (s : ℝ)) • (eqi (eqp t)).1.1.1 + (s : ℝ) • t.1.1.1 ≠ 0 := by
    intro s t h
    obtain ⟨i, hi⟩ := key s t
    exact hi (by rw [h]; rfl)
  exact line_homotopic _ _ (fun _ => rfl) h0 fun s t =>
    ⟨nrm_gt (h0 s t) (Or.inr (key s t)), nrm_lt (h0 s t) (Or.inr (key s t))⟩

/-- The cohomology of `S^n × F`. -/
theorem LH_sph (n : ℕ) : ∃ z : H R n (Sph n × F),
    LH n (fib F (bpt n)) (fun _ u => hm (prF (Sph n) F) u) z := by
  induction n with
  | zero => exact LH_zero
  | succ n ih =>
    obtain ⟨z, hz⟩ := ih
    let i : C(F, (Up n F ∩ Vp n F : Set _)) := eqi.comp (fib F (bpt n))
    have h1 := hz.transfer eqp eqp_bij i (by
      rw [← ContinuousMap.comp_assoc, eqp_eqi]; rfl)
    have h2 : LH n i (fun k u => hm (((prF _ F).comp (subIncl (Up n F))).comp
        (inclLeft (Up n F) (Vp n F))) u) (hm eqp z) := by
      convert h1 using 3
      rw [← hm_comp]; rfl
    refine ⟨_, LH.step Up_open Vp_open UpVp ((prF _ F).comp (subIncl (Up n F)))
      ((prF _ F).comp (subIncl (Vp n F))) i h2 rfl rfl
      (bij_cap _ 1 (by norm_num) fun x => by simp [Up])
      (bij_cap _ (-1) (by norm_num) fun x => by simp [Vp]) (fun k u => rfl)
      (fun _ u => hm (prF (Sph (n + 1)) F) u) (fun k u => ?_) (fun k u => ?_)⟩
    · rw [hm_comp]
    · rw [hm_comp]

end Coh
end

/-! ## Part C6 -/

noncomputable section
namespace Coh
open MO416713.SingChain MO416713.MayerVietoris

variable {R : Type} [CommRing R] {E F X Y : Type} [TopologicalSpace E] [TopologicalSpace F]
  [TopologicalSpace X] [TopologicalSpace Y]

/-- `g` freely generates its cohomology group. -/
def Gen {k : ℕ} (g : H R k X) : Prop := Function.Bijective fun r : R => r • g

lemma Gen.inj {k : ℕ} {g : H R k X} (h : Gen g) {r : R} (hr : r • g = 0) : r = 0 :=
  h.1 (by simpa using hr)

lemma gen_iff {k : ℕ} {g : H R k X} : Gen g ↔ (∀ r : R, r • g = 0 → r = 0) ∧ ∀ a, ∃ r : R, a = r • g := by
  constructor
  · intro h; exact ⟨fun r hr => h.inj hr, fun a => (h.2 a).imp fun r hr => hr.symm⟩
  · rintro ⟨h1, h2⟩
    refine ⟨fun r s hrs => sub_eq_zero.1 (h1 _ (by rw [sub_smul]; exact sub_eq_zero.2 hrs)), fun a => ?_⟩
    obtain ⟨r, hr⟩ := h2 a; exact ⟨r, hr.symm⟩

instance (k : ℕ) : Unique (Sing k PUnit) where
  default := .const _ PUnit.unit
  uniq σ := by ext1 x; rfl

lemma pt_d {k : ℕ} (φ : Co R k PUnit) (σ) :
    d k φ σ = if Even k then 0 else φ default := by
  rw [d_apply]
  have : ∀ i, singFace i σ = default := fun i => Subsingleton.elim _ _
  simp only [this]
  rw [← Finset.sum_mul, Fin.sum_univ_eq_sum_range (fun i => (-1 : R) ^ i) (k + 2), neg_one_geom_sum]
  by_cases h : Even k <;> simp [h, Nat.even_add]

lemma pt_pos {k : ℕ} (hk : k ≠ 0) (a : H R k PUnit) : a = 0 := by
  obtain ⟨φ, hφ, rfl⟩ := cls_surj a
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  rw [cls_eq_zero]
  rcases Nat.even_or_odd k with h | h
  · have h1 := congrFun hφ default
    rw [pt_d, if_neg (by rw [Nat.not_even_iff_odd]; exact h.add_one)] at h1
    have : φ = 0 := by ext σ; rw [Subsingleton.elim σ default]; exact h1
    rw [this]; exact Submodule.zero_mem _
  · refine ⟨fun _ => φ default, ?_⟩
    ext σ
    rw [pt_d, if_neg (Nat.not_even_iff_odd.2 h), Subsingleton.elim σ default]

lemma pt_one : Gen (one : H R 0 PUnit) := by
  rw [gen_iff]
  constructor
  · intro r hr
    have : r • (one : H R 0 PUnit) = cls (r • fun _ => 1) (by rw [map_smul, d_one, smul_zero]) := rfl
    rw [this, cls_eq_zero] at hr
    have := congrFun ((Submodule.mem_bot R).1 hr) default
    simpa using this
  · intro a
    obtain ⟨φ, hφ, rfl⟩ := cls_surj a
    refine ⟨φ default, cls_congr ?_ _⟩
    ext σ; rw [Subsingleton.elim σ default]; simp

lemma one_inj [Nonempty X] {r : R} (h : r • (one : H R 0 X) = 0) : r = 0 := by
  obtain ⟨x⟩ := ‹Nonempty X›
  have := congrArg (hm (ContinuousMap.const PUnit x)) h
  rw [hm_smul, hm_one, hm_zero] at this
  exact pt_one.inj this

lemma hm_homeo_bij {k : ℕ} (e : X ≃ₜ Y) : Function.Bijective (hm (e : C(X, Y)) : H R k Y → H R k X) := by
  refine hm_bij_of_htpy _ (e.symm : C(Y, X)) ?_ ?_
  · rw [e.symm_comp_toContinuousMap]
  · rw [e.toContinuousMap_comp_symm]

lemma Gen.of_bij {k : ℕ} {f : C(X, Y)} (h : Function.Bijective (hm f : H R k Y → H R k X))
    {g : H R k Y} (hg : Gen g) : Gen (hm f g) := by
  rw [gen_iff]
  constructor
  · intro r hr
    rw [← hm_smul] at hr
    exact hg.inj (h.1 (by rw [hr, hm_zero]))
  · intro a
    obtain ⟨b, rfl⟩ := h.2 a
    obtain ⟨r, hr⟩ := (gen_iff.1 hg).2 b
    exact ⟨r, by rw [hr, hm_smul]⟩

/-- The cohomology of the three-sphere. -/
theorem sph3 : (Gen (one : H R 0 (Sph 3))) ∧ (∃ s : H R 3 (Sph 3), Gen s) ∧
    ∀ k, k ≠ 0 → k ≠ 3 → ∀ a : H R k (Sph 3), a = 0 := by
  obtain ⟨z, hz⟩ := LH_sph (R := R) (F := PUnit) 3
  let e : Sph 3 ≃ₜ Sph 3 × PUnit := (Homeomorph.prodPUnit (Sph 3)).symm
  have b : ∀ k, Function.Bijective (hm (e : C(Sph 3, Sph 3 × PUnit)) : H R k _ → H R k _) :=
    fun k => hm_homeo_bij e
  haveI : Nonempty (Sph 3) := ⟨bpt 3⟩
  have h0 : Gen (one : H R 0 (Sph 3 × PUnit)) := by
    rw [gen_iff]
    refine ⟨fun r => one_inj, fun a => ?_⟩
    obtain ⟨r, hr⟩ := (gen_iff.1 pt_one).2 (hm (fib PUnit (bpt 3)) a)
    refine ⟨r, sub_eq_zero.1 (hz.low 0 (by norm_num) _ ?_)⟩
    rw [hm_sub, hr, hm_smul, hm_one, sub_self]
  have h3 : Gen z := by
    have e1 : ∀ r : R, hcup (show 0 + 3 = 3 from rfl) (hm (prF (Sph 3) PUnit) (r • one)) z = r • z := by
      intro r; rw [hm_smul, hm_one, hcup_smul_left, one_hcup]
    rw [gen_iff]
    refine ⟨fun r hr => pt_one.inj (hz.inj 0 3 rfl _ (by rw [e1, hr])), fun a => ?_⟩
    obtain ⟨v, hv⟩ := hz.ker 0 3 rfl a (pt_pos (by norm_num) _)
    obtain ⟨r, rfl⟩ := (gen_iff.1 pt_one).2 v
    exact ⟨r, by rw [hv, e1]⟩
  refine ⟨?_, ⟨_, h3.of_bij (b 3)⟩, fun k hk hk3 a => ?_⟩
  · have := h0.of_bij (b 0); rwa [hm_one] at this
  · obtain ⟨a, rfl⟩ := (b k).2 a
    have : a = 0 := by
      rcases lt_or_ge k 3 with h | h
      · exact hz.low k h _ (pt_pos hk _)
      · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h
        obtain ⟨v, hv⟩ := hz.ker m _ rfl a (pt_pos hk _)
        rw [hv, pt_pos (by omega) v, hm_zero, hcup_zero_left]
    rw [this, hm_zero]

/-- The cohomology ring is exterior on classes of degree three and five. -/
structure Ext35 (R : Type) [CommRing R] (X : Type) [TopologicalSpace X] (x : H R 3 X)
    (y : H R 5 X) : Prop where
  g0 : Gen (one : H R 0 X)
  g3 : Gen x
  g5 : Gen y
  g8 : Gen (hcup (show 3 + 5 = 8 from rfl) x y)
  cm : hcup (show 5 + 3 = 8 from rfl) y x = -hcup (show 3 + 5 = 8 from rfl) x y
  z : ∀ k, k ≠ 0 → k ≠ 3 → k ≠ 5 → k ≠ 8 → ∀ a : H R k X, a = 0

/-- From the bundle description over the five-sphere to the ring. -/
theorem ext35_of_LH {i : C(Sph 3, E)} {L : ∀ k, H R k (Sph 3) → H R k E} {y : H R 5 E}
    (h : LH 5 i L y) (hL : ∀ k, L k 0 = 0) {s : H R 3 (Sph 3)} (hs : Gen s) :
    Ext35 R E (L 3 s) y := by
  obtain ⟨f0, -, fz⟩ := sph3 (R := R)
  haveI : Nonempty E := ⟨i (bpt 3)⟩
  have ex : ∀ k, k < 5 → ∀ a b : H R k E, hm i a = hm i b → a = b := by
    intro k hk a b hab
    exact sub_eq_zero.1 (h.low k hk _ (by rw [hm_sub, hab, sub_self]))
  have L0 : ∀ r : R, L 0 (r • one) = r • one := fun r =>
    ex 0 (by norm_num) _ _ (by rw [h.sec, hm_smul, hm_one])
  have L3 : ∀ r : R, L 3 (r • s) = r • L 3 s := fun r =>
    ex 3 (by norm_num) _ _ (by rw [h.sec, hm_smul, h.sec])
  have e5 : ∀ r : R, hcup (show 0 + 5 = 5 from rfl) (L 0 (r • one)) y = r • y := by
    intro r; rw [L0, hcup_smul_left, one_hcup]
  have e8 : ∀ r : R, hcup (show 3 + 5 = 8 from rfl) (L 3 (r • s)) y =
      r • hcup (show 3 + 5 = 8 from rfl) (L 3 s) y := by
    intro r; rw [L3, hcup_smul_left]
  constructor
  · rw [gen_iff]
    refine ⟨fun r => one_inj, fun a => ?_⟩
    obtain ⟨r, hr⟩ := (gen_iff.1 f0).2 (hm i a)
    exact ⟨r, ex 0 (by norm_num) _ _ (by rw [hr, hm_smul, hm_one])⟩
  · rw [gen_iff]
    refine ⟨fun r hr => hs.inj ?_, fun a => ?_⟩
    · rw [← h.sec 3 (r • s), L3, hr, hm_zero]
    · obtain ⟨r, hr⟩ := (gen_iff.1 hs).2 (hm i a)
      exact ⟨r, ex 3 (by norm_num) _ _ (by rw [hr, hm_smul, h.sec])⟩
  · rw [gen_iff]
    refine ⟨fun r hr => f0.inj (h.inj 0 5 rfl _ (by rw [e5, hr])), fun a => ?_⟩
    obtain ⟨v, hv⟩ := h.ker 0 5 rfl a (fz 5 (by norm_num) (by norm_num) _)
    obtain ⟨r, rfl⟩ := (gen_iff.1 f0).2 v
    exact ⟨r, by rw [hv, e5]⟩
  · rw [gen_iff]
    refine ⟨fun r hr => hs.inj (h.inj 3 8 rfl _ (by rw [e8, hr])), fun a => ?_⟩
    obtain ⟨v, hv⟩ := h.ker 3 8 rfl a (fz 8 (by norm_num) (by norm_num) _)
    obtain ⟨r, rfl⟩ := (gen_iff.1 hs).2 v
    exact ⟨r, by rw [hv, e8]⟩
  · rw [h.comm 3 8 rfl rfl, show (-1 : R) ^ (3 * 5) = -1 by norm_num, neg_one_smul]
  · intro k h0 h3 h5 h8 a
    have hk := fz k h0 h3
    rcases lt_or_ge k 5 with hk5 | hk5
    · exact h.low k hk5 _ (hk _)
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk5
      obtain ⟨v, hv⟩ := h.ker m _ rfl a (hk _)
      rw [hv, fz m (by omega) (by omega) v, hL, hcup_zero_left]

/-- The product of spheres. -/
theorem ext35_prod {s : H R 3 (Sph 3)} (hs : Gen s) :
    ∃ y, Ext35 R (Sph 5 × Sph 3) (hm (prF (Sph 5) (Sph 3)) s) y := by
  obtain ⟨y, hy⟩ := LH_sph (R := R) (F := Sph 3) 5
  exact ⟨y, ext35_of_LH hy (fun k => hm_zero _) hs⟩

end Coh
end

/-! ## Part C7 -/

noncomputable section
namespace Coh
open MO416713.SingChain MO416713.MayerVietoris
open scoped ComplexConjugate

variable {R : Type} [CommRing R]

/-- Orthonormal pairs in `ℂ^3`: first and last column of a matrix in `SU(3)`. -/
def isV2 (x v : Fin 3 → ℂ) : Prop :=
  x 0 * conj (x 0) + x 1 * conj (x 1) + x 2 * conj (x 2) = 1 ∧
  v 0 * conj (v 0) + v 1 * conj (v 1) + v 2 * conj (v 2) = 1 ∧
  conj (v 0) * x 0 + conj (v 1) * x 1 + conj (v 2) * x 2 = 0

abbrev V2 : Type := {p : (Fin 3 → ℂ) × (Fin 3 → ℂ) // isV2 p.1 p.2}

lemma conj_eq {z w : ℂ} (h : z = w) : conj z = conj w := by rw [h]

/-! Real coordinates of `S^3`. -/
def ca (q : Sph 3) : ℂ := (q.1 0 : ℂ) + (q.1 3 : ℂ) * Complex.I
def cb (q : Sph 3) : ℂ := (q.1 2 : ℂ) + (q.1 1 : ℂ) * Complex.I
lemma continuous_ca : Continuous ca :=
  (Complex.continuous_ofReal.comp (cco 0)).add ((Complex.continuous_ofReal.comp (cco 3)).mul continuous_const)
lemma continuous_cb : Continuous cb :=
  (Complex.continuous_ofReal.comp (cco 2)).add ((Complex.continuous_ofReal.comp (cco 1)).mul continuous_const)

lemma normC (a b : ℝ) : ((a : ℂ) + (b : ℂ) * Complex.I) * conj ((a : ℂ) + (b : ℂ) * Complex.I) =
    ((a ^ 2 + b ^ 2 : ℝ) : ℂ) := by
  rw [Complex.mul_conj, Complex.normSq_add_mul_I]
lemma normC' (z : ℂ) : z * conj z = ((z.re ^ 2 + z.im ^ 2 : ℝ) : ℂ) := by
  rw [Complex.mul_conj, Complex.normSq_apply]; push_cast; ring

lemma ab_norm (q : Sph 3) : ca q * conj (ca q) + cb q * conj (cb q) = 1 := by
  have h : ∑ i : Fin 4, q.1 i ^ 2 = 1 := q.2
  rw [Fin.sum_univ_four] at h
  rw [ca, cb, normC, normC, ← Complex.ofReal_add]
  rw [show q.1 0 ^ 2 + q.1 3 ^ 2 + (q.1 2 ^ 2 + q.1 1 ^ 2) = 1 by linarith]; simp

/-- Point of `S^3` from two complex coordinates. -/
def mkS (a b : ℂ) (h : a * conj a + b * conj b = 1) : Sph 3 :=
  ⟨![a.re, b.im, b.re, a.im], by
    rw [normC', normC', ← Complex.ofReal_add] at h
    have h' := Complex.ofReal_injective (h.trans Complex.ofReal_one.symm)
    change ∑ i : Fin 4, (![a.re, b.im, b.re, a.im] : Fin 4 → ℝ) i ^ 2 = 1
    rw [Fin.sum_univ_four]
    simp
    linarith⟩

lemma ca_mkS (a b h) : ca (mkS a b h) = a := by simp [ca, mkS, Complex.re_add_im]
lemma cb_mkS (a b h) : cb (mkS a b h) = b := by simp [cb, mkS, Complex.re_add_im]
lemma mkS_eta (q : Sph 3) (h) : mkS (ca q) (cb q) h = q := by
  refine Subtype.ext (funext fun i => ?_)
  fin_cases i <;> simp [mkS, ca, cb]
lemma mkS_congr {a b a' b' : ℂ} (h1 : a = a') (h2 : b = b') (h h') : mkS a b h = mkS a' b' h' := by
  subst h1 h2; rfl
lemma continuous_mkS {T : Type} [TopologicalSpace T] {a b : T → ℂ} (ha : Continuous a)
    (hb : Continuous b) (h : ∀ t, a t * conj (a t) + b t * conj (b t) = 1) : Continuous fun t => mkS (a t) (b t) (h t) := by
  refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
  fin_cases i
  · exact Complex.continuous_re.comp ha
  · exact Complex.continuous_im.comp hb
  · exact Complex.continuous_re.comp hb
  · exact Complex.continuous_im.comp ha

/-! Real coordinates of `S^5`. The pole is the last basis vector. -/
def cv (v : Fin 3 → ℂ) : Fin 6 → ℝ :=
  ![(v 2).re, (v 2).im, (v 0).re, (v 0).im, (v 1).im, (v 1).re]
def vc (q : Fin 6 → ℝ) : Fin 3 → ℂ :=
  ![(q 2 : ℂ) + (q 3 : ℂ) * Complex.I, (q 5 : ℂ) + (q 4 : ℂ) * Complex.I,
    (q 0 : ℂ) + (q 1 : ℂ) * Complex.I]
lemma vc_cv (v) : vc (cv v) = v := by
  funext i; fin_cases i <;> simp [vc, cv, Complex.re_add_im]
lemma cv_vc (q) : cv (vc q) = q := by
  funext i; fin_cases i <;> simp [vc, cv]
lemma cv_mem {v : Fin 3 → ℂ} (h : v 0 * conj (v 0) + v 1 * conj (v 1) + v 2 * conj (v 2) = 1) :
    ∑ i, cv v i ^ 2 = 1 := by
  rw [normC', normC', normC', ← Complex.ofReal_add, ← Complex.ofReal_add] at h
  have h' := Complex.ofReal_injective (h.trans Complex.ofReal_one.symm)
  simp only [Fin.sum_univ_six]
  simp [cv]
  linarith
lemma vc_mem (q : Sph 5) : vc q.1 0 * conj (vc q.1 0) + vc q.1 1 * conj (vc q.1 1) +
    vc q.1 2 * conj (vc q.1 2) = 1 := by
  have h : ∑ i : Fin 6, q.1 i ^ 2 = 1 := q.2
  rw [Fin.sum_univ_six] at h
  simp only [vc, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [normC, normC, normC, ← Complex.ofReal_add, ← Complex.ofReal_add]
  rw [show q.1 2 ^ 2 + q.1 3 ^ 2 + (q.1 5 ^ 2 + q.1 4 ^ 2) + (q.1 0 ^ 2 + q.1 1 ^ 2) = 1 by linarith]
  simp
lemma continuous_cv : Continuous cv := by
  refine continuous_pi fun i => ?_
  fin_cases i <;> simp [cv] <;> fun_prop
lemma continuous_vc : Continuous vc := by
  refine continuous_pi fun i => ?_
  fin_cases i <;> simp [vc] <;> fun_prop

/-! The open sets. -/
def UE : Set V2 := {p | -1 < (p.1.2 2).re}
def VE : Set V2 := {p | (p.1.2 2).re < 1}
lemma UE_open : IsOpen UE := isOpen_lt (by fun_prop) (by fun_prop)
lemma VE_open : IsOpen VE := isOpen_lt (by fun_prop) (by fun_prop)
lemma UE_VE : UE ∪ VE = Set.univ := by
  ext x; simp only [Set.mem_union, UE, VE, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
  by_cases h : (x.1.2 2).re < 1
  · exact Or.inr h
  · left; linarith [not_lt.1 h]

lemma den_ne {z : ℂ} (h : -1 < z.re) : 1 + z ≠ 0 := by
  intro h0
  have := congrArg Complex.re h0
  simp at this; linarith

lemma rU_norm {x v : Fin 3 → ℂ} (h : isV2 x v) (h0 : 1 + v 2 ≠ 0) :
    (x 0 - v 0 * (x 2 / (1 + v 2))) * conj (x 0 - v 0 * (x 2 / (1 + v 2))) +
    (x 1 - v 1 * (x 2 / (1 + v 2))) * conj (x 1 - v 1 * (x 2 / (1 + v 2))) = 1 := by
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨q, hq⟩ : ∃ q, x 2 / (1 + v 2) = q := ⟨_, rfl⟩
  rw [hq]
  have hx : x 2 = q * (1 + v 2) := by rw [← hq]; field_simp
  rw [hx] at h1 h3
  have h3' := conj_eq h3
  simp only [map_add, map_mul, map_sub, Complex.conj_conj, map_one, map_zero] at h1 h3' ⊢
  linear_combination h1 - conj q * h3 - q * h3' + q * conj q * h2

/-- Retraction of `UE` onto the fibre. -/
def rUE : C(UE, Sph 3) where
  toFun p := mkS _ _ (rU_norm p.1.2 (den_ne p.2))
  continuous_toFun := by
    have hc : Continuous fun p : UE => p.1.1.1 2 / (1 + p.1.1.2 2) :=
      Continuous.div (by fun_prop) (by fun_prop) fun p => den_ne p.2
    exact continuous_mkS (by fun_prop) (by fun_prop) _

lemma inv_mem (q : Sph 3) {v : Fin 3 → ℂ}
    (h2 : v 0 * conj (v 0) + v 1 * conj (v 1) + v 2 * conj (v 2) = 1) (h0 : 1 + v 2 ≠ 0) :
    isV2 ![ca q - v 0 * ((conj (v 0) * ca q + conj (v 1) * cb q) / (1 + conj (v 2))),
      cb q - v 1 * ((conj (v 0) * ca q + conj (v 1) * cb q) / (1 + conj (v 2))),
      -(1 + v 2) * ((conj (v 0) * ca q + conj (v 1) * cb q) / (1 + conj (v 2)))] v := by
  have h0' : 1 + conj (v 2) ≠ 0 := by
    intro h; apply h0; have := conj_eq h; simpa using this
  obtain ⟨t, ht⟩ : ∃ t, (conj (v 0) * ca q + conj (v 1) * cb q) / (1 + conj (v 2)) = t := ⟨_, rfl⟩
  have hab := ab_norm q
  have ht1 : conj (v 0) * ca q + conj (v 1) * cb q = t * (1 + conj (v 2)) := by
    rw [← ht]; field_simp
  have ht2 := conj_eq ht1
  rw [ht]
  simp only [isV2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, map_add, map_mul,
    map_sub, map_neg, Complex.conj_conj, map_one] at ht2 ⊢
  refine ⟨?_, h2, ?_⟩
  · linear_combination hab - conj t * ht1 - t * ht2 + t * conj t * h2
  · linear_combination ht1 - t * h2

/-- The trivialisation over the complement of a pole. -/
def triv : UE ≃ₜ Up 4 (Sph 3) where
  toFun p := ⟨(⟨cv p.1.1.2, cv_mem p.1.2.2.1⟩, rUE p), by
    have := p.2; simpa [Up, cv, UE] using this⟩
  invFun q := ⟨⟨(![ca q.1.2 - vc q.1.1.1 0 * ((conj (vc q.1.1.1 0) * ca q.1.2 +
      conj (vc q.1.1.1 1) * cb q.1.2) / (1 + conj (vc q.1.1.1 2))),
      cb q.1.2 - vc q.1.1.1 1 * ((conj (vc q.1.1.1 0) * ca q.1.2 +
      conj (vc q.1.1.1 1) * cb q.1.2) / (1 + conj (vc q.1.1.1 2))),
      -(1 + vc q.1.1.1 2) * ((conj (vc q.1.1.1 0) * ca q.1.2 +
      conj (vc q.1.1.1 1) * cb q.1.2) / (1 + conj (vc q.1.1.1 2)))], vc q.1.1.1),
      inv_mem q.1.2 (vc_mem q.1.1) (den_ne (by have := q.2; simpa [Up, vc] using this))⟩, by
      have := q.2; simpa [UE, Up, vc] using this⟩
  left_inv p := by
    obtain ⟨⟨⟨x, v⟩, h⟩, hp⟩ := p
    have h0 : 1 + v 2 ≠ 0 := den_ne hp
    have h0' : 1 + conj (v 2) ≠ 0 := by
      intro h; apply h0; have := conj_eq h; simpa using this
    refine Subtype.ext (Subtype.ext (Prod.ext ?_ (vc_cv v)))
    obtain ⟨h1, h2, h3⟩ := h
    simp only [vc_cv, rUE, ContinuousMap.coe_mk, ca_mkS, cb_mkS]
    simp only at h1 h2 h3
    obtain ⟨q, hq⟩ : ∃ q, x 2 / (1 + v 2) = q := ⟨_, rfl⟩
    have hx : x 2 = q * (1 + v 2) := by rw [← hq]; field_simp
    have ht : (conj (v 0) * (x 0 - v 0 * q) + conj (v 1) * (x 1 - v 1 * q)) / (1 + conj (v 2)) =
        -q := by
      rw [div_eq_iff h0']; rw [hx] at h3; linear_combination h3 - q * h2
    funext i
    fin_cases i
    · simp only [hq, ht]; simp
    · simp only [hq, ht]; simp
    · simp only [hq, ht]; simp; rw [hx]; ring
  right_inv q := by
    obtain ⟨⟨u, s⟩, hq⟩ := q
    have h0 : 1 + vc u.1 2 ≠ 0 := den_ne (by simpa [Up, vc] using hq)
    refine Subtype.ext (Prod.ext (Subtype.ext (cv_vc _)) ?_)
    simp only [rUE, ContinuousMap.coe_mk]
    refine (mkS_congr ?_ ?_ _ (ab_norm s)).trans (mkS_eta s _)
    · simp; field_simp; ring
    · simp; field_simp; ring
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.prodMk (Continuous.subtype_mk
      (continuous_cv.comp (by fun_prop)) _) rUE.continuous) _
  continuous_invFun := by
    have hv : Continuous fun q : Up 4 (Sph 3) => vc q.1.1.1 := continuous_vc.comp (by fun_prop)
    have ha : Continuous fun q : Up 4 (Sph 3) => ca q.1.2 := continuous_ca.comp (by fun_prop)
    have hb : Continuous fun q : Up 4 (Sph 3) => cb q.1.2 := continuous_cb.comp (by fun_prop)
    have hvi : ∀ i, Continuous fun q : Up 4 (Sph 3) => vc q.1.1.1 i := fun i =>
      (continuous_apply i).comp hv
    have hci : ∀ i, Continuous fun q : Up 4 (Sph 3) => conj (vc q.1.1.1 i) := fun i =>
      Complex.continuous_conj.comp (hvi i)
    have hd : Continuous fun q : Up 4 (Sph 3) => (conj (vc q.1.1.1 0) * ca q.1.2 +
      conj (vc q.1.1.1 1) * cb q.1.2) / (1 + conj (vc q.1.1.1 2)) := by
      refine Continuous.div (((hci 0).mul ha).add ((hci 1).mul hb)) (continuous_const.add (hci 2)) ?_
      intro q h
      refine den_ne (z := vc q.1.1.1 2) (by have := q.2; simpa [Up, vc] using this) ?_
      have := conj_eq h; simpa using this
    refine Continuous.subtype_mk (Continuous.subtype_mk (Continuous.prodMk ?_ hv) _) _
    refine continuous_pi fun i => ?_
    fin_cases i
    · exact ha.sub ((hvi 0).mul hd)
    · exact hb.sub ((hvi 1).mul hd)
    · exact ((continuous_const.add (hvi 2)).neg).mul hd

lemma rUE_bij (k : ℕ) : Function.Bijective (hm rUE : H R k (Sph 3) → H R k UE) := by
  have e : rUE = ((prF (Sph 5) (Sph 3)).comp (subIncl (Up 4 (Sph 3)))).comp (triv : C(UE, _)) := rfl
  have : (hm rUE : H R k (Sph 3) → H R k UE) = hm (triv : C(UE, _)) ∘
      hm ((prF (Sph 5) (Sph 3)).comp (subIncl (Up 4 (Sph 3)))) := by
    funext a; rw [e, hm_comp]; rfl
  rw [this]
  exact (hm_homeo_bij triv).comp (bij_cap _ 1 (by norm_num) (fun x => by simp [Up]) k)

/-! The flip exchanging the two open sets. -/
lemma flip_mem {x v : Fin 3 → ℂ} (h : isV2 x v) : isV2 x (-v) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, by simpa using h2, ?_⟩
  simp only [Pi.neg_apply, map_neg]; linear_combination -h3

def flipVU : VE ≃ₜ UE where
  toFun p := ⟨⟨(p.1.1.1, -p.1.1.2), flip_mem p.1.2⟩, by
    have := p.2; simp only [VE, UE, Set.mem_ofPred_eq, Pi.neg_apply, Complex.neg_re] at this ⊢; linarith⟩
  invFun p := ⟨⟨(p.1.1.1, -p.1.1.2), flip_mem p.1.2⟩, by
    have := p.2; simp only [VE, UE, Set.mem_ofPred_eq, Pi.neg_apply, Complex.neg_re] at this ⊢; linarith⟩
  left_inv p := by refine Subtype.ext (Subtype.ext ?_); simp
  right_inv p := by refine Subtype.ext (Subtype.ext ?_); simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- Conjugation of the sign of the second coordinate. -/
def rho : Sph 3 ≃ₜ Sph 3 where
  toFun q := mkS (ca q) (-cb q) (by simpa using ab_norm q)
  invFun q := mkS (ca q) (-cb q) (by simpa using ab_norm q)
  left_inv q := (mkS_congr (by rw [ca_mkS]) (by rw [cb_mkS, neg_neg]) _ (ab_norm q)).trans (mkS_eta q _)
  right_inv q := (mkS_congr (by rw [ca_mkS]) (by rw [cb_mkS, neg_neg]) _ (ab_norm q)).trans (mkS_eta q _)
  continuous_toFun := continuous_mkS continuous_ca continuous_cb.neg fun q => by simpa using ab_norm q
  continuous_invFun := continuous_mkS continuous_ca continuous_cb.neg fun q => by simpa using ab_norm q

def rVE : C(VE, Sph 3) := (rho : C(Sph 3, Sph 3)).comp (rUE.comp (flipVU : C(VE, UE)))

lemma rVE_bij (k : ℕ) : Function.Bijective (hm rVE : H R k (Sph 3) → H R k VE) := by
  have : (hm rVE : H R k (Sph 3) → H R k VE) = hm (flipVU : C(VE, UE)) ∘ hm rUE ∘
      hm (rho : C(Sph 3, Sph 3)) := by
    funext a; rw [rVE, hm_comp, hm_comp]; rfl
  rw [this]
  exact (hm_homeo_bij flipVU).comp ((rUE_bij k).comp (hm_homeo_bij rho))

/-- The fibre over an equatorial point. -/
def iE : C(Sph 3, (UE ∩ VE : Set V2)) where
  toFun q := ⟨⟨(![ca q, 0, -cb q], ![0, 1, 0]), by
    have := ab_norm q
    simp [isV2, this]⟩, by simp [UE], by simp [VE]⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.subtype_mk (Continuous.prodMk ?_ continuous_const) _) _
    refine continuous_pi fun i => ?_
    fin_cases i
    · exact continuous_ca
    · exact continuous_const
    · exact continuous_cb.neg

lemma ca_rUE (p : UE) : ca (rUE p) = p.1.1.1 0 - p.1.1.2 0 * (p.1.1.1 2 / (1 + p.1.1.2 2)) :=
  ca_mkS _ _ (rU_norm p.1.2 (den_ne p.2))
lemma cb_rUE (p : UE) : cb (rUE p) = p.1.1.1 1 - p.1.1.2 1 * (p.1.1.1 2 / (1 + p.1.1.2 2)) :=
  cb_mkS _ _ (rU_norm p.1.2 (den_ne p.2))

lemma rUE_iE : rUE.comp ((inclLeft UE VE).comp iE) = .id _ := by
  ext1 q
  refine (mkS_congr ?_ ?_ (rU_norm (inclLeft UE VE (iE q)).1.2 (den_ne (inclLeft UE VE (iE q)).2))
    (ab_norm q)).trans (mkS_eta q _)
  · simp [iE, inclLeft]
  · simp [iE, inclLeft]

lemma rVE_iE : rVE.comp ((inclRight UE VE).comp iE) = .id _ := by
  ext1 q
  change mkS (ca (rUE (flipVU (inclRight UE VE (iE q))))) (-cb (rUE (flipVU (inclRight UE VE (iE q)))))
    (by simpa using ab_norm (rUE (flipVU (inclRight UE VE (iE q))))) = q
  refine (mkS_congr ?_ ?_ _ (ab_norm q)).trans (mkS_eta q _)
  · rw [ca_rUE]; simp [iE, inclRight, flipVU]
  · rw [cb_rUE]; simp [iE, inclRight, flipVU]

/-- The trivialisation restricted to the intersection. -/
def trivI : (UE ∩ VE : Set V2) ≃ₜ (Up 4 (Sph 3) ∩ Vp 4 (Sph 3) : Set _) where
  toFun p := ⟨(triv ⟨p.1, p.2.1⟩).1, (triv ⟨p.1, p.2.1⟩).2, by
    have := p.2.2; simpa [triv, Vp, VE, cv] using this⟩
  invFun q := ⟨(triv.symm ⟨q.1, q.2.1⟩).1, (triv.symm ⟨q.1, q.2.1⟩).2, by
    have := q.2.2
    change ((triv.symm ⟨q.1, q.2.1⟩).1.1.2 2).re < 1
    simpa [triv, Vp, vc] using this⟩
  left_inv p := by
    refine Subtype.ext ?_
    exact congrArg (fun z : UE => z.1) (triv.symm_apply_apply ⟨p.1, p.2.1⟩)
  right_inv q := by
    refine Subtype.ext ?_
    exact congrArg (fun z : Up 4 (Sph 3) => z.1) (triv.apply_symm_apply ⟨q.1, q.2.1⟩)
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_subtype_val.comp (triv.continuous.comp ?_)) _
    fun_prop
  continuous_invFun := by
    refine Continuous.subtype_mk (continuous_subtype_val.comp (triv.symm.continuous.comp ?_)) _
    fun_prop

/-- The underlying continuous map. -/
def trivC : C((UE ∩ VE : Set V2), (Up 4 (Sph 3) ∩ Vp 4 (Sph 3) : Set (Sph (4 + 1) × Sph 3))) := trivI

/-- The inclusion of a fibre in the total space. -/
def iV2 : C(Sph 3, V2) := (subIncl (UE ∩ VE)).comp iE

/-- The cohomology ring of `SU(3)`, in the model `V2`. -/
theorem ext35_V2 {s : H R 3 (Sph 3)} (hs : Gen s) :
    ∃ x y, Ext35 R V2 x y ∧ hm iV2 x = s := by
  obtain ⟨-, -, fz⟩ := sph3 (R := R)
  obtain ⟨z, hz⟩ := LH_sph (R := R) (F := Sph 3) 4
  have h1 := hz.transfer (eqp.comp trivC) (fun k => by
      have : (hm (eqp.comp trivC) : H R k _ → H R k _) =
          hm trivC ∘ hm eqp := by
        funext a; rw [hm_comp]; rfl
      rw [this]
      exact (hm_homeo_bij trivI).comp (eqp_bij k)) iE (by
    have : trivC.comp iE = eqi.comp (fib (Sph 3) (bpt 4)) := by
      ext1 q
      refine Subtype.ext (Prod.ext (Subtype.ext ?_) ?_)
      · change cv ![0, 1, 0] = Fin.cons 0 (bpt 4).1
        funext i
        fin_cases i <;> simp [cv, bpt, posPt, Fin.cons] <;> rfl
      · exact DFunLike.congr_fun rUE_iE q
    rw [ContinuousMap.comp_assoc, this, ← ContinuousMap.comp_assoc, eqp_eqi]; rfl)
  have h2 : LH 4 iE (fun k u => hm (rUE.comp (inclLeft UE VE)) u)
      (hm (eqp.comp trivC) z) := by
    convert h1 using 3
    rw [← hm_comp]; rfl
  have hrr : ∀ k (u : H R k (Sph 3)), hm (rUE.comp (inclLeft UE VE)) u =
      hm (rVE.comp (inclRight UE VE)) u := by
    intro k u
    by_cases hk : k < 4
    · refine sub_eq_zero.1 (h2.low k hk _ ?_)
      rw [hm_sub, ← hm_comp, ← hm_comp, ContinuousMap.comp_assoc, ContinuousMap.comp_assoc, rUE_iE,
        rVE_iE, sub_self]
    · rw [fz k (by omega) (by omega) u, hm_zero, hm_zero]
  obtain ⟨L, hLU, hLV⟩ := exists_lift UE_open VE_open UE_VE rUE rVE hrr
  classical
  let L' : ∀ k, H R k (Sph 3) → H R k V2 := fun k u => if u = 0 then 0 else L k u
  have h3 := LH.step UE_open VE_open UE_VE rUE rVE iE h2 rUE_iE rVE_iE rUE_bij rVE_bij hrr L'
    (fun k u => by
      by_cases h : u = 0
      · simp [L', h, hm_zero]
      · simp [L', h, hLU])
    (fun k u => by
      by_cases h : u = 0
      · simp [L', h, hm_zero]
      · simp [L', h, hLV])
  exact ⟨_, _, ext35_of_LH h3 (fun k => by simp [L']) hs, h3.sec 3 s⟩

end Coh
end

/-! ## Part B1 -/

noncomputable section
namespace Coh
open MO416713.SingChain MO416713.MayerVietoris

variable {R : Type} [CommRing R] {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- The isomorphism of free modules of rank one matching two generators. -/
def ge {k l : ℕ} {g : H R k X} {g' : H R l Y} (h : Gen g) (h' : Gen g') : H R k X ≃ₗ[R] H R l Y :=
  (LinearEquiv.ofBijective (LinearMap.toSpanSingleton R _ g) h).symm.trans
    (LinearEquiv.ofBijective (LinearMap.toSpanSingleton R _ g') h')

lemma ge_apply {k l : ℕ} {g : H R k X} {g' : H R l Y} (h : Gen g) (h' : Gen g') (r : R) :
    ge h h' (r • g) = r • g' := by
  have : (LinearEquiv.ofBijective (LinearMap.toSpanSingleton R _ g) h) r = r • g := rfl
  rw [ge, LinearEquiv.trans_apply, ← this, LinearEquiv.symm_apply_apply]; rfl

lemma ge_self {k l : ℕ} {g : H R k X} {g' : H R l Y} (h : Gen g) (h' : Gen g') : ge h h' g = g' := by
  simpa using ge_apply h h' 1

/-- The isomorphism of two zero groups. -/
def ze {k l : ℕ} (h : ∀ a : H R k X, a = 0) (h' : ∀ a : H R l Y, a = 0) : H R k X ≃ₗ[R] H R l Y where
  toFun _ := 0
  invFun _ := 0
  left_inv a := (h a).symm
  right_inv a := (h' a).symm
  map_add' _ _ := by simp
  map_smul' _ _ := by simp

/-- Spaces with the cohomology ring of `S^3 × S^5` have isomorphic rings. -/
theorem ringiso {x : H R 3 X} {y : H R 5 X} {x' : H R 3 Y} {y' : H R 5 Y}
    (h : Ext35 R X x y) (h' : Ext35 R Y x' y') :
    ∃ e : ∀ n, H R n X ≃ₗ[R] H R n Y, e 0 one = one ∧
      ∀ (p q n : ℕ) (hn : p + q = n) (a : H R p X) (b : H R q X),
        e n (hcup hn a b) = hcup hn (e p a) (e q b) := by
  let e : ∀ n, H R n X ≃ₗ[R] H R n Y := fun n => match n with
    | 0 => ge h.g0 h'.g0
    | 1 => ze (h.z 1 (by decide) (by decide) (by decide) (by decide)) (h'.z 1 (by decide) (by decide) (by decide) (by decide))
    | 2 => ze (h.z 2 (by decide) (by decide) (by decide) (by decide)) (h'.z 2 (by decide) (by decide) (by decide) (by decide))
    | 3 => ge h.g3 h'.g3
    | 4 => ze (h.z 4 (by decide) (by decide) (by decide) (by decide)) (h'.z 4 (by decide) (by decide) (by decide) (by decide))
    | 5 => ge h.g5 h'.g5
    | 6 => ze (h.z 6 (by decide) (by decide) (by decide) (by decide)) (h'.z 6 (by decide) (by decide) (by decide) (by decide))
    | 7 => ze (h.z 7 (by decide) (by decide) (by decide) (by decide)) (h'.z 7 (by decide) (by decide) (by decide) (by decide))
    | 8 => ge h.g8 h'.g8
    | n + 9 => ze (h.z (n + 9) (by omega) (by omega) (by omega) (by omega))
        (h'.z (n + 9) (by omega) (by omega) (by omega) (by omega))
  have e0 : ∀ r : R, e 0 (r • one) = r • one := ge_apply h.g0 h'.g0
  have e3 : ∀ r : R, e 3 (r • x) = r • x' := ge_apply h.g3 h'.g3
  have e5 : ∀ r : R, e 5 (r • y) = r • y' := ge_apply h.g5 h'.g5
  have e8 : ∀ r : R, e 8 (r • hcup (show 3 + 5 = 8 from rfl) x y) =
      r • hcup (show 3 + 5 = 8 from rfl) x' y' := ge_apply h.g8 h'.g8
  refine ⟨e, ge_self h.g0 h'.g0, ?_⟩
  intro p q n hn a b
  by_cases hp : p = 0
  · subst hp
    obtain rfl : n = q := by omega
    obtain ⟨r, rfl⟩ := (gen_iff.1 h.g0).2 a
    rw [e0, hcup_smul_left, hcup_smul_left, one_hcup, one_hcup, map_smul]
  by_cases hq : q = 0
  · subst hq
    obtain rfl : n = p := by omega
    obtain ⟨r, rfl⟩ := (gen_iff.1 h.g0).2 b
    rw [e0, hcup_smul_right, hcup_smul_right, hcup_one, hcup_one, map_smul]
  by_cases h35 : p = 3 ∧ q = 5
  · obtain ⟨rfl, rfl⟩ := h35
    subst hn
    obtain ⟨r, rfl⟩ := (gen_iff.1 h.g3).2 a
    obtain ⟨s, rfl⟩ := (gen_iff.1 h.g5).2 b
    rw [e3, e5, hcup_smul_left, hcup_smul_left, hcup_smul_right, hcup_smul_right, smul_smul,
      smul_smul]
    exact e8 _
  by_cases h53 : p = 5 ∧ q = 3
  · obtain ⟨rfl, rfl⟩ := h53
    subst hn
    obtain ⟨r, rfl⟩ := (gen_iff.1 h.g5).2 a
    obtain ⟨s, rfl⟩ := (gen_iff.1 h.g3).2 b
    rw [e3, e5, hcup_smul_left, hcup_smul_left, hcup_smul_right, hcup_smul_right, smul_smul,
      smul_smul]
    have e1 := h.cm
    have e2 := h'.cm
    have e3 := e8 (-(r * s))
    rw [neg_smul, neg_smul, ← smul_neg, ← smul_neg, ← e1, ← e2] at e3
    exact e3
  by_cases hn' : n = 3 ∨ n = 5 ∨ n = 8
  · have : (p ≠ 3 ∧ p ≠ 5 ∧ p ≠ 8) ∨ (q ≠ 3 ∧ q ≠ 5 ∧ q ≠ 8) := by omega
    rcases this with t | t
    · rw [h.z p hp t.1 t.2.1 t.2.2 a, map_zero, hcup_zero_left, hcup_zero_left, map_zero]
    · rw [h.z q hq t.1 t.2.1 t.2.2 b, map_zero, hcup_zero_right, hcup_zero_right, map_zero]
  · push Not at hn'
    exact (h'.z n (by omega) hn'.1 hn'.2.1 hn'.2.2 _).trans
      (h'.z n (by omega) hn'.1 hn'.2.1 hn'.2.2 _).symm

end Coh
end

/-! ## Part K0 -/

namespace Coh
/-! Machine-generated certificates: the mod 2 identity `⟨z ∪₁ z, [ΣRP⁴]⟩ = ⟨z, [ΣRP²]⟩`. -/

abbrev Vt := Fin 6 × Bool
/-- The antipode, fixing the suspension coordinate. -/
def fl (a : Vt) : Vt := (a.1, if a.1 = 0 then a.2 else !a.2)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma K_poly (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47 x48 x49 x50 x51 x52 x53 x54 x55 x56 x57 x58 x59 x60 x61 x62 x63 x64 x65 x66 x67 x68 x69 x70 x71 x72 x73 x74 x75 x76 x77 x78 x79 x80 x81 x82 x83 x84 x85 x86 x87 x88 x89 x90 x91 x92 x93 x94 x95 x96 x97 x98 x99 x100 x101 x102 x103 x104 x105 x106 x107 x108 x109 x110 x111 x112 x113 x114 x115 x116 x117 x118 x119 : ZMod 2)
    (h0 : x80 + x48 + x24 + x8 + x0 = 0)
    (h1 : x81 + x49 + x25 + x9 + x0 = 0)
    (h2 : x82 + x50 + x26 + x8 + x1 = 0)
    (h3 : x83 + x51 + x27 + x9 + x1 = 0)
    (h4 : x84 + x51 + x24 + x10 + x2 = 0)
    (h5 : x85 + x50 + x25 + x11 + x2 = 0)
    (h6 : x86 + x49 + x26 + x10 + x3 = 0)
    (h7 : x87 + x48 + x27 + x11 + x3 = 0)
    (h17 : x89 + x57 + x33 + x17 + x0 = 0)
    (h18 : x90 + x58 + x34 + x16 + x1 = 0)
    (h21 : x93 + x58 + x33 + x19 + x2 = 0)
    (h22 : x94 + x57 + x34 + x18 + x3 = 0)
    (h25 : x89 + x61 + x37 + x21 + x4 = 0)
    (h26 : x90 + x62 + x38 + x20 + x5 = 0)
    (h29 : x93 + x62 + x37 + x23 + x6 = 0)
    (h30 : x94 + x61 + x38 + x22 + x7 = 0)
    (h34 : x98 + x66 + x42 + x16 + x9 = 0)
    (h35 : x99 + x67 + x43 + x17 + x9 = 0)
    (h36 : x100 + x67 + x40 + x18 + x10 = 0)
    (h37 : x101 + x66 + x41 + x19 + x10 = 0)
    (h42 : x98 + x70 + x46 + x20 + x13 = 0)
    (h43 : x99 + x71 + x47 + x21 + x13 = 0)
    (h44 : x100 + x71 + x44 + x22 + x14 = 0)
    (h45 : x101 + x70 + x45 + x23 + x14 = 0)
    (h48 : x104 + x72 + x40 + x32 + x24 = 0)
    (h49 : x105 + x73 + x41 + x33 + x24 = 0)
    (h50 : x106 + x74 + x42 + x32 + x25 = 0)
    (h51 : x107 + x75 + x43 + x33 + x25 = 0)
    (h56 : x104 + x76 + x44 + x36 + x28 = 0)
    (h57 : x105 + x77 + x45 + x37 + x28 = 0)
    (h58 : x106 + x78 + x46 + x36 + x29 = 0)
    (h59 : x107 + x79 + x47 + x37 + x29 = 0)
    (h64 : x112 + x72 + x64 + x56 + x48 = 0)
    (h65 : x113 + x73 + x65 + x57 + x48 = 0)
    (h66 : x114 + x74 + x66 + x56 + x49 = 0)
    (h67 : x115 + x75 + x67 + x57 + x49 = 0)
    (h68 : x116 + x75 + x64 + x58 + x50 = 0)
    (h69 : x117 + x74 + x65 + x59 + x50 = 0)
    (h70 : x118 + x73 + x66 + x58 + x51 = 0)
    (h71 : x119 + x72 + x67 + x59 + x51 = 0)
    : (x72 * x0 + x40 * x80 + x16 * x112) +
      (x73 * x0 + x41 * x80 + x17 * x113) +
      (x74 * x0 + x42 * x81 + x16 * x114) +
      (x75 * x0 + x43 * x81 + x17 * x115) +
      (x75 * x1 + x40 * x82 + x16 * x116) +
      (x74 * x1 + x41 * x82 + x17 * x117) +
      (x73 * x1 + x42 * x83 + x16 * x118) +
      (x72 * x1 + x43 * x83 + x17 * x119) +
      (x72 * x2 + x40 * x84 + x18 * x119) +
      (x73 * x2 + x41 * x84 + x19 * x118) +
      (x74 * x2 + x42 * x85 + x18 * x117) +
      (x75 * x2 + x43 * x85 + x19 * x116) +
      (x75 * x3 + x40 * x86 + x18 * x115) +
      (x74 * x3 + x41 * x86 + x19 * x114) +
      (x73 * x3 + x42 * x87 + x18 * x113) +
      (x72 * x3 + x43 * x87 + x19 * x112) +
      (x76 * x4 + x44 * x80 + x20 * x112) +
      (x77 * x4 + x45 * x80 + x21 * x113) +
      (x78 * x4 + x46 * x81 + x20 * x114) +
      (x79 * x4 + x47 * x81 + x21 * x115) +
      (x79 * x5 + x44 * x82 + x20 * x116) +
      (x78 * x5 + x45 * x82 + x21 * x117) +
      (x77 * x5 + x46 * x83 + x20 * x118) +
      (x76 * x5 + x47 * x83 + x21 * x119) +
      (x76 * x6 + x44 * x84 + x22 * x119) +
      (x77 * x6 + x45 * x84 + x23 * x118) +
      (x78 * x6 + x46 * x85 + x22 * x117) +
      (x79 * x6 + x47 * x85 + x23 * x116) +
      (x79 * x7 + x44 * x86 + x22 * x115) +
      (x78 * x7 + x45 * x86 + x23 * x114) +
      (x77 * x7 + x46 * x87 + x22 * x113) +
      (x76 * x7 + x47 * x87 + x23 * x112) =
      x0 + x1 + x2 + x3 + x4 + x5 + x6 + x7 := by
  have two0 : (2 : ZMod 2) = 0 := by decide
  have sq : ∀ x : ZMod 2, x * x - x = 0 := by decide
  linear_combination (x40 + x41 + x44 + x45) * h0 +
    (x42 + x43 + x46 + x47) * h1 +
    (x40 + x41 + x44 + x45) * h2 +
    (x42 + x43 + x46 + x47) * h3 +
    (x40 + x41 + x44 + x45) * h4 +
    (x42 + x43 + x46 + x47) * h5 +
    (x40 + x41 + x44 + x45) * h6 +
    (x42 + x43 + x46 + x47) * h7 +
    (x0 + x1 + x2 + x3 + x4 + x5 + x6 + x7 + x48 + x49 + x50 + x51 + x112 + x114 + x116 + x118) * h17 +
    (x0 + x1 + x2 + x3 + x4 + x5 + x6 + x7 + x48 + x49 + x50 + x51 + x112 + x114 + x116 + x118) * h18 +
    (x0 + x1 + x2 + x3 + x4 + x5 + x6 + x7 + x48 + x49 + x50 + x51 + x112 + x114 + x116 + x118) * h21 +
    (x0 + x1 + x2 + x3 + x4 + x5 + x6 + x7 + x48 + x49 + x50 + x51 + x112 + x114 + x116 + x118) * h22 +
    (x0 + x1 + x2 + x3 + x4 + x5 + x6 + x7 + x48 + x49 + x50 + x51 + x112 + x114 + x116 + x118) * h25 +
    (x0 + x1 + x2 + x3 + x4 + x5 + x6 + x7 + x48 + x49 + x50 + x51 + x112 + x114 + x116 + x118) * h26 +
    (x0 + x1 + x2 + x3 + x4 + x5 + x6 + x7 + x48 + x49 + x50 + x51 + x112 + x114 + x116 + x118) * h29 +
    (x0 + x1 + x2 + x3 + x4 + x5 + x6 + x7 + x48 + x49 + x50 + x51 + x112 + x114 + x116 + x118) * h30 +
    (x0 + x1 + x2 + x3 + x4 + x5 + x6 + x7 + x48 + x49 + x50 + x51) * h34 +
    (x0 + x1 + x2 + x3 + x4 + x5 + x6 + x7 + x48 + x49 + x50 + x51) * h35 +
    (x0 + x1 + x2 + x3 + x4 + x5 + x6 + x7 + x48 + x49 + x50 + x51) * h36 +
    (x0 + x1 + x2 + x3 + x4 + x5 + x6 + x7 + x48 + x49 + x50 + x51) * h37 +
    (x0 + x1 + x2 + x3 + x4 + x5 + x6 + x7 + x48 + x49 + x50 + x51) * h42 +
    (x0 + x1 + x2 + x3 + x4 + x5 + x6 + x7 + x48 + x49 + x50 + x51) * h43 +
    (x0 + x1 + x2 + x3 + x4 + x5 + x6 + x7 + x48 + x49 + x50 + x51) * h44 +
    (x0 + x1 + x2 + x3 + x4 + x5 + x6 + x7 + x48 + x49 + x50 + x51) * h45 +
    (x4 + x5 + x6 + x7) * h48 +
    (x4 + x5 + x6 + x7) * h49 +
    (x4 + x5 + x6 + x7) * h50 +
    (x4 + x5 + x6 + x7) * h51 +
    (x4 + x5 + x6 + x7) * h56 +
    (x4 + x5 + x6 + x7) * h57 +
    (x4 + x5 + x6 + x7) * h58 +
    (x4 + x5 + x6 + x7) * h59 +
    (x0 + x1 + x2 + x3 + x4 + x5 + x6 + x7 + x17 + x18 + x21 + x22) * h64 +
    (x17 + x18 + x21 + x22) * h65 +
    (x0 + x1 + x2 + x3 + x4 + x5 + x6 + x7 + x17 + x18 + x21 + x22) * h66 +
    (x17 + x18 + x21 + x22) * h67 +
    (x0 + x1 + x2 + x3 + x4 + x5 + x6 + x7 + x17 + x18 + x21 + x22) * h68 +
    (x17 + x18 + x21 + x22) * h69 +
    (x0 + x1 + x2 + x3 + x4 + x5 + x6 + x7 + x17 + x18 + x21 + x22) * h70 +
    (x17 + x18 + x21 + x22) * h71 +
    (-1) * sq x0 + (-1) * sq x1 + (-1) * sq x2 + (-1) * sq x3 + (-1) * sq x4 + (-1) * sq x5 + (-1) * sq x6 + (-1) * sq x7 +
    ((-1)*x0 + (-1)*x0*x1 + (-1)*x0*x2 + (-1)*x0*x3 + (-1)*x0*x4 + (-1)*x0*x5 + (-1)*x0*x6 + (-1)*x0*x7 + (-1)*x0*x9 + (-1)*x0*x10 + (-1)*x0*x13 + (-1)*x0*x14 + (-1)*x0*x16 + (-1)*x0*x17 + (-1)*x0*x18 + (-1)*x0*x19 + (-1)*x0*x20 + (-1)*x0*x21 + (-1)*x0*x22 + (-1)*x0*x23 + (-1)*x0*x33 + (-1)*x0*x34 + (-1)*x0*x37 + (-1)*x0*x38 + (-1)*x0*x40 + (-1)*x0*x41 + (-1)*x0*x42 + (-1)*x0*x43 + (-1)*x0*x44 + (-1)*x0*x45 + (-1)*x0*x46 + (-1)*x0*x47 + (-1)*x0*x48 + (-1)*x0*x49 + (-1)*x0*x50 + (-1)*x0*x51 + (-1)*x0*x56 + (-1)*x0*x57 + (-2)*x0*x58 + (-1)*x0*x61 + (-1)*x0*x62 + (-1)*x0*x64 + (-2)*x0*x66 + (-1)*x0*x67 + (-1)*x0*x70 + (-1)*x0*x71 + (-1)*x0*x89 + (-1)*x0*x90 + (-1)*x0*x93 + (-1)*x0*x94 + (-1)*x0*x98 + (-1)*x0*x99 + (-1)*x0*x100 + (-1)*x0*x101 + (-1)*x0*x112 + (-1)*x0*x114 + (-1)*x0*x116 + (-1)*x0*x118 + (-1)*x1 + (-1)*x1*x2 + (-1)*x1*x3 + (-1)*x1*x4 + (-1)*x1*x5 + (-1)*x1*x6 + (-1)*x1*x7 + (-1)*x1*x9 + (-1)*x1*x10 + (-1)*x1*x13 + (-1)*x1*x14 + (-1)*x1*x16 + (-1)*x1*x17 + (-1)*x1*x18 + (-1)*x1*x19 + (-1)*x1*x20 + (-1)*x1*x21 + (-1)*x1*x22 + (-1)*x1*x23 + (-1)*x1*x33 + (-1)*x1*x34 + (-1)*x1*x37 + (-1)*x1*x38 + (-1)*x1*x40 + (-1)*x1*x41 + (-1)*x1*x42 + (-1)*x1*x43 + (-1)*x1*x44 + (-1)*x1*x45 + (-1)*x1*x46 + (-1)*x1*x47 + (-1)*x1*x48 + (-1)*x1*x49 + (-1)*x1*x50 + (-1)*x1*x51 + (-1)*x1*x56 + (-1)*x1*x57 + (-2)*x1*x58 + (-1)*x1*x61 + (-1)*x1*x62 + (-1)*x1*x64 + (-2)*x1*x66 + (-1)*x1*x67 + (-1)*x1*x70 + (-1)*x1*x71 + (-1)*x1*x89 + (-1)*x1*x90 + (-1)*x1*x93 + (-1)*x1*x94 + (-1)*x1*x98 + (-1)*x1*x99 + (-1)*x1*x100 + (-1)*x1*x101 + (-1)*x1*x112 + (-1)*x1*x114 + (-1)*x1*x116 + (-1)*x1*x118 + (-1)*x2 + (-1)*x2*x3 + (-1)*x2*x4 + (-1)*x2*x5 + (-1)*x2*x6 + (-1)*x2*x7 + (-1)*x2*x9 + (-1)*x2*x10 + (-1)*x2*x13 + (-1)*x2*x14 + (-1)*x2*x16 + (-1)*x2*x17 + (-1)*x2*x18 + (-1)*x2*x19 + (-1)*x2*x20 + (-1)*x2*x21 + (-1)*x2*x22 + (-1)*x2*x23 + (-1)*x2*x33 + (-1)*x2*x34 + (-1)*x2*x37 + (-1)*x2*x38 + (-1)*x2*x40 + (-1)*x2*x41 + (-1)*x2*x42 + (-1)*x2*x43 + (-1)*x2*x44 + (-1)*x2*x45 + (-1)*x2*x46 + (-1)*x2*x47 + (-1)*x2*x48 + (-1)*x2*x49 + (-1)*x2*x50 + (-1)*x2*x51 + (-1)*x2*x56 + (-1)*x2*x57 + (-2)*x2*x58 + (-1)*x2*x61 + (-1)*x2*x62 + (-1)*x2*x64 + (-2)*x2*x66 + (-1)*x2*x67 + (-1)*x2*x70 + (-1)*x2*x71 + (-1)*x2*x89 + (-1)*x2*x90 + (-1)*x2*x93 + (-1)*x2*x94 + (-1)*x2*x98 + (-1)*x2*x99 + (-1)*x2*x100 + (-1)*x2*x101 + (-1)*x2*x112 + (-1)*x2*x114 + (-1)*x2*x116 + (-1)*x2*x118 + (-1)*x3 + (-1)*x3*x4 + (-1)*x3*x5 + (-1)*x3*x6 + (-1)*x3*x7 + (-1)*x3*x9 + (-1)*x3*x10 + (-1)*x3*x13 + (-1)*x3*x14 + (-1)*x3*x16 + (-1)*x3*x17 + (-1)*x3*x18 + (-1)*x3*x19 + (-1)*x3*x20 + (-1)*x3*x21 + (-1)*x3*x22 + (-1)*x3*x23 + (-1)*x3*x33 + (-1)*x3*x34 + (-1)*x3*x37 + (-1)*x3*x38 + (-1)*x3*x40 + (-1)*x3*x41 + (-1)*x3*x42 + (-1)*x3*x43 + (-1)*x3*x44 + (-1)*x3*x45 + (-1)*x3*x46 + (-1)*x3*x47 + (-1)*x3*x48 + (-1)*x3*x49 + (-1)*x3*x50 + (-1)*x3*x51 + (-1)*x3*x56 + (-1)*x3*x57 + (-2)*x3*x58 + (-1)*x3*x61 + (-1)*x3*x62 + (-1)*x3*x64 + (-2)*x3*x66 + (-1)*x3*x67 + (-1)*x3*x70 + (-1)*x3*x71 + (-1)*x3*x89 + (-1)*x3*x90 + (-1)*x3*x93 + (-1)*x3*x94 + (-1)*x3*x98 + (-1)*x3*x99 + (-1)*x3*x100 + (-1)*x3*x101 + (-1)*x3*x112 + (-1)*x3*x114 + (-1)*x3*x116 + (-1)*x3*x118 + (-1)*x4 + (-1)*x4*x5 + (-1)*x4*x6 + (-1)*x4*x7 + (-1)*x4*x9 + (-1)*x4*x10 + (-1)*x4*x13 + (-1)*x4*x14 + (-1)*x4*x16 + (-1)*x4*x17 + (-1)*x4*x18 + (-1)*x4*x19 + (-1)*x4*x20 + (-1)*x4*x21 + (-1)*x4*x22 + (-1)*x4*x23 + (-1)*x4*x24 + (-1)*x4*x25 + (-1)*x4*x28 + (-1)*x4*x29 + (-1)*x4*x32 + (-2)*x4*x33 + (-1)*x4*x34 + (-1)*x4*x36 + (-2)*x4*x37 + (-1)*x4*x38 + (-1)*x4*x40 + (-1)*x4*x41 + (-1)*x4*x42 + (-1)*x4*x43 + (-1)*x4*x44 + (-1)*x4*x45 + (-1)*x4*x46 + (-1)*x4*x47 + (-1)*x4*x48 + (-1)*x4*x49 + (-1)*x4*x50 + (-1)*x4*x51 + (-1)*x4*x56 + (-1)*x4*x57 + (-2)*x4*x58 + (-1)*x4*x61 + (-1)*x4*x62 + (-1)*x4*x64 + (-2)*x4*x66 + (-1)*x4*x67 + (-1)*x4*x70 + (-1)*x4*x71 + (-1)*x4*x72 + (-1)*x4*x73 + (-1)*x4*x74 + (-1)*x4*x75 + (-1)*x4*x89 + (-1)*x4*x90 + (-1)*x4*x93 + (-1)*x4*x94 + (-1)*x4*x98 + (-1)*x4*x99 + (-1)*x4*x100 + (-1)*x4*x101 + (-1)*x4*x104 + (-1)*x4*x105 + (-1)*x4*x106 + (-1)*x4*x107 + (-1)*x4*x112 + (-1)*x4*x114 + (-1)*x4*x116 + (-1)*x4*x118 + (-1)*x5 + (-1)*x5*x6 + (-1)*x5*x7 + (-1)*x5*x9 + (-1)*x5*x10 + (-1)*x5*x13 + (-1)*x5*x14 + (-1)*x5*x16 + (-1)*x5*x17 + (-1)*x5*x18 + (-1)*x5*x19 + (-1)*x5*x20 + (-1)*x5*x21 + (-1)*x5*x22 + (-1)*x5*x23 + (-1)*x5*x24 + (-1)*x5*x25 + (-1)*x5*x28 + (-1)*x5*x29 + (-1)*x5*x32 + (-2)*x5*x33 + (-1)*x5*x34 + (-1)*x5*x36 + (-2)*x5*x37 + (-1)*x5*x38 + (-1)*x5*x40 + (-1)*x5*x41 + (-1)*x5*x42 + (-1)*x5*x43 + (-1)*x5*x44 + (-1)*x5*x45 + (-1)*x5*x46 + (-1)*x5*x47 + (-1)*x5*x48 + (-1)*x5*x49 + (-1)*x5*x50 + (-1)*x5*x51 + (-1)*x5*x56 + (-1)*x5*x57 + (-2)*x5*x58 + (-1)*x5*x61 + (-1)*x5*x62 + (-1)*x5*x64 + (-2)*x5*x66 + (-1)*x5*x67 + (-1)*x5*x70 + (-1)*x5*x71 + (-1)*x5*x72 + (-1)*x5*x73 + (-1)*x5*x74 + (-1)*x5*x75 + (-1)*x5*x89 + (-1)*x5*x90 + (-1)*x5*x93 + (-1)*x5*x94 + (-1)*x5*x98 + (-1)*x5*x99 + (-1)*x5*x100 + (-1)*x5*x101 + (-1)*x5*x104 + (-1)*x5*x105 + (-1)*x5*x106 + (-1)*x5*x107 + (-1)*x5*x112 + (-1)*x5*x114 + (-1)*x5*x116 + (-1)*x5*x118 + (-1)*x6 + (-1)*x6*x7 + (-1)*x6*x9 + (-1)*x6*x10 + (-1)*x6*x13 + (-1)*x6*x14 + (-1)*x6*x16 + (-1)*x6*x17 + (-1)*x6*x18 + (-1)*x6*x19 + (-1)*x6*x20 + (-1)*x6*x21 + (-1)*x6*x22 + (-1)*x6*x23 + (-1)*x6*x24 + (-1)*x6*x25 + (-1)*x6*x28 + (-1)*x6*x29 + (-1)*x6*x32 + (-2)*x6*x33 + (-1)*x6*x34 + (-1)*x6*x36 + (-2)*x6*x37 + (-1)*x6*x38 + (-1)*x6*x40 + (-1)*x6*x41 + (-1)*x6*x42 + (-1)*x6*x43 + (-1)*x6*x44 + (-1)*x6*x45 + (-1)*x6*x46 + (-1)*x6*x47 + (-1)*x6*x48 + (-1)*x6*x49 + (-1)*x6*x50 + (-1)*x6*x51 + (-1)*x6*x56 + (-1)*x6*x57 + (-2)*x6*x58 + (-1)*x6*x61 + (-1)*x6*x62 + (-1)*x6*x64 + (-2)*x6*x66 + (-1)*x6*x67 + (-1)*x6*x70 + (-1)*x6*x71 + (-1)*x6*x72 + (-1)*x6*x73 + (-1)*x6*x74 + (-1)*x6*x75 + (-1)*x6*x89 + (-1)*x6*x90 + (-1)*x6*x93 + (-1)*x6*x94 + (-1)*x6*x98 + (-1)*x6*x99 + (-1)*x6*x100 + (-1)*x6*x101 + (-1)*x6*x104 + (-1)*x6*x105 + (-1)*x6*x106 + (-1)*x6*x107 + (-1)*x6*x112 + (-1)*x6*x114 + (-1)*x6*x116 + (-1)*x6*x118 + (-1)*x7 + (-1)*x7*x9 + (-1)*x7*x10 + (-1)*x7*x13 + (-1)*x7*x14 + (-1)*x7*x16 + (-1)*x7*x17 + (-1)*x7*x18 + (-1)*x7*x19 + (-1)*x7*x20 + (-1)*x7*x21 + (-1)*x7*x22 + (-1)*x7*x23 + (-1)*x7*x24 + (-1)*x7*x25 + (-1)*x7*x28 + (-1)*x7*x29 + (-1)*x7*x32 + (-2)*x7*x33 + (-1)*x7*x34 + (-1)*x7*x36 + (-2)*x7*x37 + (-1)*x7*x38 + (-1)*x7*x40 + (-1)*x7*x41 + (-1)*x7*x42 + (-1)*x7*x43 + (-1)*x7*x44 + (-1)*x7*x45 + (-1)*x7*x46 + (-1)*x7*x47 + (-1)*x7*x48 + (-1)*x7*x49 + (-1)*x7*x50 + (-1)*x7*x51 + (-1)*x7*x56 + (-1)*x7*x57 + (-2)*x7*x58 + (-1)*x7*x61 + (-1)*x7*x62 + (-1)*x7*x64 + (-2)*x7*x66 + (-1)*x7*x67 + (-1)*x7*x70 + (-1)*x7*x71 + (-1)*x7*x72 + (-1)*x7*x73 + (-1)*x7*x74 + (-1)*x7*x75 + (-1)*x7*x89 + (-1)*x7*x90 + (-1)*x7*x93 + (-1)*x7*x94 + (-1)*x7*x98 + (-1)*x7*x99 + (-1)*x7*x100 + (-1)*x7*x101 + (-1)*x7*x104 + (-1)*x7*x105 + (-1)*x7*x106 + (-1)*x7*x107 + (-1)*x7*x112 + (-1)*x7*x114 + (-1)*x7*x116 + (-1)*x7*x118 + (-1)*x8*x40 + (-1)*x8*x41 + (-1)*x8*x44 + (-1)*x8*x45 + (-1)*x9*x42 + (-1)*x9*x43 + (-1)*x9*x46 + (-1)*x9*x47 + (-1)*x9*x48 + (-1)*x9*x49 + (-1)*x9*x50 + (-1)*x9*x51 + (-1)*x10*x40 + (-1)*x10*x41 + (-1)*x10*x44 + (-1)*x10*x45 + (-1)*x10*x48 + (-1)*x10*x49 + (-1)*x10*x50 + (-1)*x10*x51 + (-1)*x11*x42 + (-1)*x11*x43 + (-1)*x11*x46 + (-1)*x11*x47 + (-1)*x13*x48 + (-1)*x13*x49 + (-1)*x13*x50 + (-1)*x13*x51 + (-1)*x14*x48 + (-1)*x14*x49 + (-1)*x14*x50 + (-1)*x14*x51 + (-1)*x16*x48 + (-1)*x16*x49 + (-1)*x16*x50 + (-1)*x16*x51 + (-2)*x17*x48 + (-2)*x17*x49 + (-2)*x17*x50 + (-2)*x17*x51 + (-1)*x17*x56 + (-1)*x17*x57 + (-1)*x17*x58 + (-1)*x17*x59 + (-1)*x17*x64 + (-1)*x17*x65 + (-1)*x17*x66 + (-1)*x17*x67 + (-1)*x17*x72 + (-1)*x17*x73 + (-1)*x17*x74 + (-1)*x17*x75 + (-1)*x17*x112 + (-1)*x17*x114 + (-1)*x17*x116 + (-1)*x17*x118 + (-2)*x18*x48 + (-2)*x18*x49 + (-2)*x18*x50 + (-2)*x18*x51 + (-1)*x18*x56 + (-1)*x18*x57 + (-1)*x18*x58 + (-1)*x18*x59 + (-1)*x18*x64 + (-1)*x18*x65 + (-1)*x18*x66 + (-1)*x18*x67 + (-1)*x18*x72 + (-1)*x18*x73 + (-1)*x18*x74 + (-1)*x18*x75 + (-1)*x18*x112 + (-1)*x18*x114 + (-1)*x18*x116 + (-1)*x18*x118 + (-1)*x19*x48 + (-1)*x19*x49 + (-1)*x19*x50 + (-1)*x19*x51 + (-1)*x20*x48 + (-1)*x20*x49 + (-1)*x20*x50 + (-1)*x20*x51 + (-2)*x21*x48 + (-2)*x21*x49 + (-2)*x21*x50 + (-2)*x21*x51 + (-1)*x21*x56 + (-1)*x21*x57 + (-1)*x21*x58 + (-1)*x21*x59 + (-1)*x21*x64 + (-1)*x21*x65 + (-1)*x21*x66 + (-1)*x21*x67 + (-1)*x21*x72 + (-1)*x21*x73 + (-1)*x21*x74 + (-1)*x21*x75 + (-1)*x21*x112 + (-1)*x21*x114 + (-1)*x21*x116 + (-1)*x21*x118 + (-2)*x22*x48 + (-2)*x22*x49 + (-2)*x22*x50 + (-2)*x22*x51 + (-1)*x22*x56 + (-1)*x22*x57 + (-1)*x22*x58 + (-1)*x22*x59 + (-1)*x22*x64 + (-1)*x22*x65 + (-1)*x22*x66 + (-1)*x22*x67 + (-1)*x22*x72 + (-1)*x22*x73 + (-1)*x22*x74 + (-1)*x22*x75 + (-1)*x22*x112 + (-1)*x22*x114 + (-1)*x22*x116 + (-1)*x22*x118 + (-1)*x23*x48 + (-1)*x23*x49 + (-1)*x23*x50 + (-1)*x23*x51 + (-1)*x24*x40 + (-1)*x24*x41 + (-1)*x24*x44 + (-1)*x24*x45 + (-1)*x25*x42 + (-1)*x25*x43 + (-1)*x25*x46 + (-1)*x25*x47 + (-1)*x26*x40 + (-1)*x26*x41 + (-1)*x26*x44 + (-1)*x26*x45 + (-1)*x27*x42 + (-1)*x27*x43 + (-1)*x27*x46 + (-1)*x27*x47 + (-1)*x33*x48 + (-1)*x33*x49 + (-1)*x33*x50 + (-1)*x33*x51 + (-1)*x33*x112 + (-1)*x33*x114 + (-1)*x33*x116 + (-1)*x33*x118 + (-1)*x34*x48 + (-1)*x34*x49 + (-1)*x34*x50 + (-1)*x34*x51 + (-1)*x34*x112 + (-1)*x34*x114 + (-1)*x34*x116 + (-1)*x34*x118 + (-1)*x37*x48 + (-1)*x37*x49 + (-1)*x37*x50 + (-1)*x37*x51 + (-1)*x37*x112 + (-1)*x37*x114 + (-1)*x37*x116 + (-1)*x37*x118 + (-1)*x38*x48 + (-1)*x38*x49 + (-1)*x38*x50 + (-1)*x38*x51 + (-1)*x38*x112 + (-1)*x38*x114 + (-1)*x38*x116 + (-1)*x38*x118 + (-1)*x40*x48 + (-1)*x40*x49 + (-1)*x40*x50 + (-1)*x40*x51 + (-1)*x41*x48 + (-1)*x41*x49 + (-1)*x41*x50 + (-1)*x41*x51 + (-1)*x42*x48 + (-1)*x42*x49 + (-1)*x42*x50 + (-1)*x42*x51 + (-1)*x43*x48 + (-1)*x43*x49 + (-1)*x43*x50 + (-1)*x43*x51 + (-1)*x44*x48 + (-1)*x44*x49 + (-1)*x44*x50 + (-1)*x44*x51 + (-1)*x45*x48 + (-1)*x45*x49 + (-1)*x45*x50 + (-1)*x45*x51 + (-1)*x46*x48 + (-1)*x46*x49 + (-1)*x46*x50 + (-1)*x46*x51 + (-1)*x47*x48 + (-1)*x47*x49 + (-1)*x47*x50 + (-1)*x47*x51 + (-1)*x48*x57 + (-1)*x48*x58 + (-1)*x48*x61 + (-1)*x48*x62 + (-1)*x48*x66 + (-1)*x48*x67 + (-1)*x48*x70 + (-1)*x48*x71 + (-1)*x48*x89 + (-1)*x48*x90 + (-1)*x48*x93 + (-1)*x48*x94 + (-1)*x48*x98 + (-1)*x48*x99 + (-1)*x48*x100 + (-1)*x48*x101 + (-1)*x49*x57 + (-1)*x49*x58 + (-1)*x49*x61 + (-1)*x49*x62 + (-1)*x49*x66 + (-1)*x49*x67 + (-1)*x49*x70 + (-1)*x49*x71 + (-1)*x49*x89 + (-1)*x49*x90 + (-1)*x49*x93 + (-1)*x49*x94 + (-1)*x49*x98 + (-1)*x49*x99 + (-1)*x49*x100 + (-1)*x49*x101 + (-1)*x50*x57 + (-1)*x50*x58 + (-1)*x50*x61 + (-1)*x50*x62 + (-1)*x50*x66 + (-1)*x50*x67 + (-1)*x50*x70 + (-1)*x50*x71 + (-1)*x50*x89 + (-1)*x50*x90 + (-1)*x50*x93 + (-1)*x50*x94 + (-1)*x50*x98 + (-1)*x50*x99 + (-1)*x50*x100 + (-1)*x50*x101 + (-1)*x51*x57 + (-1)*x51*x58 + (-1)*x51*x61 + (-1)*x51*x62 + (-1)*x51*x66 + (-1)*x51*x67 + (-1)*x51*x70 + (-1)*x51*x71 + (-1)*x51*x89 + (-1)*x51*x90 + (-1)*x51*x93 + (-1)*x51*x94 + (-1)*x51*x98 + (-1)*x51*x99 + (-1)*x51*x100 + (-1)*x51*x101 + (-1)*x57*x112 + (-1)*x57*x114 + (-1)*x57*x116 + (-1)*x57*x118 + (-1)*x58*x112 + (-1)*x58*x114 + (-1)*x58*x116 + (-1)*x58*x118 + (-1)*x61*x112 + (-1)*x61*x114 + (-1)*x61*x116 + (-1)*x61*x118 + (-1)*x62*x112 + (-1)*x62*x114 + (-1)*x62*x116 + (-1)*x62*x118 + (-1)*x89*x112 + (-1)*x89*x114 + (-1)*x89*x116 + (-1)*x89*x118 + (-1)*x90*x112 + (-1)*x90*x114 + (-1)*x90*x116 + (-1)*x90*x118 + (-1)*x93*x112 + (-1)*x93*x114 + (-1)*x93*x116 + (-1)*x93*x118 + (-1)*x94*x112 + (-1)*x94*x114 + (-1)*x94*x116 + (-1)*x94*x118) * two0

/-- The mod 2 cochain formula for `z ∪₁ z`, `z` of degree three. -/
def sqZ (Z : Vt → Vt → Vt → Vt → ZMod 2) (a b c d e f : Vt) : ZMod 2 :=
  Z a d e f * Z a b c d + Z a b e f * Z b c d e + Z a b c f * Z c d e f

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem K_id (Z : Vt → Vt → Vt → Vt → ZMod 2)
    (hs : ∀ a b c d, Z (fl a) (fl b) (fl c) (fl d) = Z a b c d)
    (hr : ∀ a b c d e : Vt, a.1 < b.1 → b.1 < c.1 → c.1 < d.1 → d.1 < e.1 →
      Z b c d e + Z a c d e + Z a b d e + Z a b c e + Z a b c d = 0) :
    (∑ e0 : Bool, ∑ e2 : Bool, ∑ e3 : Bool, ∑ e4 : Bool, ∑ e5 : Bool,
      sqZ Z (0, e0) (1, true) (2, e2) (3, e3) (4, e4) (5, e5)) =
    ∑ e0 : Bool, ∑ e2 : Bool, ∑ e3 : Bool, Z (0, e0) (1, true) (2, e2) (3, e3) := by
  have u0 : Z (0, true) (2, false) (3, true) (4, true) = Z (0, true) (2, true) (3, false) (4, false) := hs (0, true) (2, true) (3, false) (4, false)
  have u1 : Z (0, true) (2, false) (3, true) (4, false) = Z (0, true) (2, true) (3, false) (4, true) := hs (0, true) (2, true) (3, false) (4, true)
  have u2 : Z (0, true) (2, false) (3, true) (5, false) = Z (0, true) (2, true) (3, false) (5, true) := hs (0, true) (2, true) (3, false) (5, true)
  have u3 : Z (0, true) (2, false) (3, false) (4, true) = Z (0, true) (2, true) (3, true) (4, false) := hs (0, true) (2, true) (3, true) (4, false)
  have u4 : Z (0, true) (2, false) (3, false) (4, false) = Z (0, true) (2, true) (3, true) (4, true) := hs (0, true) (2, true) (3, true) (4, true)
  have u5 : Z (0, true) (2, false) (3, false) (5, true) = Z (0, true) (2, true) (3, true) (5, false) := hs (0, true) (2, true) (3, true) (5, false)
  have u6 : Z (0, true) (2, false) (4, true) (5, true) = Z (0, true) (2, true) (4, false) (5, false) := hs (0, true) (2, true) (4, false) (5, false)
  have u7 : Z (0, true) (2, false) (4, true) (5, false) = Z (0, true) (2, true) (4, false) (5, true) := hs (0, true) (2, true) (4, false) (5, true)
  have u8 : Z (0, true) (3, false) (4, true) (5, true) = Z (0, true) (3, true) (4, false) (5, false) := hs (0, true) (3, true) (4, false) (5, false)
  have u9 : Z (0, true) (3, false) (4, true) (5, false) = Z (0, true) (3, true) (4, false) (5, true) := hs (0, true) (3, true) (4, false) (5, true)
  have u10 : Z (0, true) (3, false) (4, false) (5, true) = Z (0, true) (3, true) (4, true) (5, false) := hs (0, true) (3, true) (4, true) (5, false)
  have u11 : Z (0, true) (3, false) (4, false) (5, false) = Z (0, true) (3, true) (4, true) (5, true) := hs (0, true) (3, true) (4, true) (5, true)
  have u12 : Z (0, false) (2, false) (3, true) (5, false) = Z (0, false) (2, true) (3, false) (5, true) := hs (0, false) (2, true) (3, false) (5, true)
  have u13 : Z (0, false) (2, false) (3, false) (5, true) = Z (0, false) (2, true) (3, true) (5, false) := hs (0, false) (2, true) (3, true) (5, false)
  have u14 : Z (0, false) (2, false) (4, true) (5, true) = Z (0, false) (2, true) (4, false) (5, false) := hs (0, false) (2, true) (4, false) (5, false)
  have u15 : Z (0, false) (2, false) (4, true) (5, false) = Z (0, false) (2, true) (4, false) (5, true) := hs (0, false) (2, true) (4, false) (5, true)
  have u16 : Z (0, false) (3, false) (4, true) (5, true) = Z (0, false) (3, true) (4, false) (5, false) := hs (0, false) (3, true) (4, false) (5, false)
  have u17 : Z (0, false) (3, false) (4, true) (5, false) = Z (0, false) (3, true) (4, false) (5, true) := hs (0, false) (3, true) (4, false) (5, true)
  have u18 : Z (0, false) (3, false) (4, false) (5, true) = Z (0, false) (3, true) (4, true) (5, false) := hs (0, false) (3, true) (4, true) (5, false)
  have u19 : Z (0, false) (3, false) (4, false) (5, false) = Z (0, false) (3, true) (4, true) (5, true) := hs (0, false) (3, true) (4, true) (5, true)
  have u20 : Z (2, false) (3, true) (4, true) (5, true) = Z (2, true) (3, false) (4, false) (5, false) := hs (2, true) (3, false) (4, false) (5, false)
  have u21 : Z (2, false) (3, true) (4, true) (5, false) = Z (2, true) (3, false) (4, false) (5, true) := hs (2, true) (3, false) (4, false) (5, true)
  have u22 : Z (2, false) (3, true) (4, false) (5, true) = Z (2, true) (3, false) (4, true) (5, false) := hs (2, true) (3, false) (4, true) (5, false)
  have u23 : Z (2, false) (3, true) (4, false) (5, false) = Z (2, true) (3, false) (4, true) (5, true) := hs (2, true) (3, false) (4, true) (5, true)
  have u24 : Z (2, false) (3, false) (4, true) (5, true) = Z (2, true) (3, true) (4, false) (5, false) := hs (2, true) (3, true) (4, false) (5, false)
  have u25 : Z (2, false) (3, false) (4, true) (5, false) = Z (2, true) (3, true) (4, false) (5, true) := hs (2, true) (3, true) (4, false) (5, true)
  have u26 : Z (2, false) (3, false) (4, false) (5, true) = Z (2, true) (3, true) (4, true) (5, false) := hs (2, true) (3, true) (4, true) (5, false)
  have u27 : Z (2, false) (3, false) (4, false) (5, false) = Z (2, true) (3, true) (4, true) (5, true) := hs (2, true) (3, true) (4, true) (5, true)
  have r0 := hr (0, true) (1, true) (2, true) (3, true) (4, true) (by decide) (by decide) (by decide) (by decide)
  have r1 := hr (0, true) (1, true) (2, true) (3, true) (4, false) (by decide) (by decide) (by decide) (by decide)
  have r2 := hr (0, true) (1, true) (2, true) (3, false) (4, true) (by decide) (by decide) (by decide) (by decide)
  have r3 := hr (0, true) (1, true) (2, true) (3, false) (4, false) (by decide) (by decide) (by decide) (by decide)
  have r4 := hr (0, true) (1, true) (2, false) (3, true) (4, true) (by decide) (by decide) (by decide) (by decide)
  have r5 := hr (0, true) (1, true) (2, false) (3, true) (4, false) (by decide) (by decide) (by decide) (by decide)
  have r6 := hr (0, true) (1, true) (2, false) (3, false) (4, true) (by decide) (by decide) (by decide) (by decide)
  have r7 := hr (0, true) (1, true) (2, false) (3, false) (4, false) (by decide) (by decide) (by decide) (by decide)
  have r17 := hr (0, true) (1, true) (2, true) (3, true) (5, false) (by decide) (by decide) (by decide) (by decide)
  have r18 := hr (0, true) (1, true) (2, true) (3, false) (5, true) (by decide) (by decide) (by decide) (by decide)
  have r21 := hr (0, true) (1, true) (2, false) (3, true) (5, false) (by decide) (by decide) (by decide) (by decide)
  have r22 := hr (0, true) (1, true) (2, false) (3, false) (5, true) (by decide) (by decide) (by decide) (by decide)
  have r25 := hr (0, false) (1, true) (2, true) (3, true) (5, false) (by decide) (by decide) (by decide) (by decide)
  have r26 := hr (0, false) (1, true) (2, true) (3, false) (5, true) (by decide) (by decide) (by decide) (by decide)
  have r29 := hr (0, false) (1, true) (2, false) (3, true) (5, false) (by decide) (by decide) (by decide) (by decide)
  have r30 := hr (0, false) (1, true) (2, false) (3, false) (5, true) (by decide) (by decide) (by decide) (by decide)
  have r34 := hr (0, true) (1, true) (2, true) (4, false) (5, true) (by decide) (by decide) (by decide) (by decide)
  have r35 := hr (0, true) (1, true) (2, true) (4, false) (5, false) (by decide) (by decide) (by decide) (by decide)
  have r36 := hr (0, true) (1, true) (2, false) (4, true) (5, true) (by decide) (by decide) (by decide) (by decide)
  have r37 := hr (0, true) (1, true) (2, false) (4, true) (5, false) (by decide) (by decide) (by decide) (by decide)
  have r42 := hr (0, false) (1, true) (2, true) (4, false) (5, true) (by decide) (by decide) (by decide) (by decide)
  have r43 := hr (0, false) (1, true) (2, true) (4, false) (5, false) (by decide) (by decide) (by decide) (by decide)
  have r44 := hr (0, false) (1, true) (2, false) (4, true) (5, true) (by decide) (by decide) (by decide) (by decide)
  have r45 := hr (0, false) (1, true) (2, false) (4, true) (5, false) (by decide) (by decide) (by decide) (by decide)
  have r48 := hr (0, true) (1, true) (3, true) (4, true) (5, true) (by decide) (by decide) (by decide) (by decide)
  have r49 := hr (0, true) (1, true) (3, true) (4, true) (5, false) (by decide) (by decide) (by decide) (by decide)
  have r50 := hr (0, true) (1, true) (3, true) (4, false) (5, true) (by decide) (by decide) (by decide) (by decide)
  have r51 := hr (0, true) (1, true) (3, true) (4, false) (5, false) (by decide) (by decide) (by decide) (by decide)
  have r56 := hr (0, false) (1, true) (3, true) (4, true) (5, true) (by decide) (by decide) (by decide) (by decide)
  have r57 := hr (0, false) (1, true) (3, true) (4, true) (5, false) (by decide) (by decide) (by decide) (by decide)
  have r58 := hr (0, false) (1, true) (3, true) (4, false) (5, true) (by decide) (by decide) (by decide) (by decide)
  have r59 := hr (0, false) (1, true) (3, true) (4, false) (5, false) (by decide) (by decide) (by decide) (by decide)
  have r64 := hr (0, true) (2, true) (3, true) (4, true) (5, true) (by decide) (by decide) (by decide) (by decide)
  have r65 := hr (0, true) (2, true) (3, true) (4, true) (5, false) (by decide) (by decide) (by decide) (by decide)
  have r66 := hr (0, true) (2, true) (3, true) (4, false) (5, true) (by decide) (by decide) (by decide) (by decide)
  have r67 := hr (0, true) (2, true) (3, true) (4, false) (5, false) (by decide) (by decide) (by decide) (by decide)
  have r68 := hr (0, true) (2, true) (3, false) (4, true) (5, true) (by decide) (by decide) (by decide) (by decide)
  have r69 := hr (0, true) (2, true) (3, false) (4, true) (5, false) (by decide) (by decide) (by decide) (by decide)
  have r70 := hr (0, true) (2, true) (3, false) (4, false) (5, true) (by decide) (by decide) (by decide) (by decide)
  have r71 := hr (0, true) (2, true) (3, false) (4, false) (5, false) (by decide) (by decide) (by decide) (by decide)
  simp only [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, u26, u27] at r4 r5 r6 r7 r21 r22 r29 r30 r36 r37 r44 r45 r68 r69 r70 r71
  have K := K_poly (Z (0, true) (1, true) (2, true) (3, true))
    (Z (0, true) (1, true) (2, true) (3, false))
    (Z (0, true) (1, true) (2, false) (3, true))
    (Z (0, true) (1, true) (2, false) (3, false))
    (Z (0, false) (1, true) (2, true) (3, true))
    (Z (0, false) (1, true) (2, true) (3, false))
    (Z (0, false) (1, true) (2, false) (3, true))
    (Z (0, false) (1, true) (2, false) (3, false))
    (Z (0, true) (1, true) (2, true) (4, true))
    (Z (0, true) (1, true) (2, true) (4, false))
    (Z (0, true) (1, true) (2, false) (4, true))
    (Z (0, true) (1, true) (2, false) (4, false))
    (Z (0, false) (1, true) (2, true) (4, true))
    (Z (0, false) (1, true) (2, true) (4, false))
    (Z (0, false) (1, true) (2, false) (4, true))
    (Z (0, false) (1, true) (2, false) (4, false))
    (Z (0, true) (1, true) (2, true) (5, true))
    (Z (0, true) (1, true) (2, true) (5, false))
    (Z (0, true) (1, true) (2, false) (5, true))
    (Z (0, true) (1, true) (2, false) (5, false))
    (Z (0, false) (1, true) (2, true) (5, true))
    (Z (0, false) (1, true) (2, true) (5, false))
    (Z (0, false) (1, true) (2, false) (5, true))
    (Z (0, false) (1, true) (2, false) (5, false))
    (Z (0, true) (1, true) (3, true) (4, true))
    (Z (0, true) (1, true) (3, true) (4, false))
    (Z (0, true) (1, true) (3, false) (4, true))
    (Z (0, true) (1, true) (3, false) (4, false))
    (Z (0, false) (1, true) (3, true) (4, true))
    (Z (0, false) (1, true) (3, true) (4, false))
    (Z (0, false) (1, true) (3, false) (4, true))
    (Z (0, false) (1, true) (3, false) (4, false))
    (Z (0, true) (1, true) (3, true) (5, true))
    (Z (0, true) (1, true) (3, true) (5, false))
    (Z (0, true) (1, true) (3, false) (5, true))
    (Z (0, true) (1, true) (3, false) (5, false))
    (Z (0, false) (1, true) (3, true) (5, true))
    (Z (0, false) (1, true) (3, true) (5, false))
    (Z (0, false) (1, true) (3, false) (5, true))
    (Z (0, false) (1, true) (3, false) (5, false))
    (Z (0, true) (1, true) (4, true) (5, true))
    (Z (0, true) (1, true) (4, true) (5, false))
    (Z (0, true) (1, true) (4, false) (5, true))
    (Z (0, true) (1, true) (4, false) (5, false))
    (Z (0, false) (1, true) (4, true) (5, true))
    (Z (0, false) (1, true) (4, true) (5, false))
    (Z (0, false) (1, true) (4, false) (5, true))
    (Z (0, false) (1, true) (4, false) (5, false))
    (Z (0, true) (2, true) (3, true) (4, true))
    (Z (0, true) (2, true) (3, true) (4, false))
    (Z (0, true) (2, true) (3, false) (4, true))
    (Z (0, true) (2, true) (3, false) (4, false))
    (Z (0, false) (2, true) (3, true) (4, true))
    (Z (0, false) (2, true) (3, true) (4, false))
    (Z (0, false) (2, true) (3, false) (4, true))
    (Z (0, false) (2, true) (3, false) (4, false))
    (Z (0, true) (2, true) (3, true) (5, true))
    (Z (0, true) (2, true) (3, true) (5, false))
    (Z (0, true) (2, true) (3, false) (5, true))
    (Z (0, true) (2, true) (3, false) (5, false))
    (Z (0, false) (2, true) (3, true) (5, true))
    (Z (0, false) (2, true) (3, true) (5, false))
    (Z (0, false) (2, true) (3, false) (5, true))
    (Z (0, false) (2, true) (3, false) (5, false))
    (Z (0, true) (2, true) (4, true) (5, true))
    (Z (0, true) (2, true) (4, true) (5, false))
    (Z (0, true) (2, true) (4, false) (5, true))
    (Z (0, true) (2, true) (4, false) (5, false))
    (Z (0, false) (2, true) (4, true) (5, true))
    (Z (0, false) (2, true) (4, true) (5, false))
    (Z (0, false) (2, true) (4, false) (5, true))
    (Z (0, false) (2, true) (4, false) (5, false))
    (Z (0, true) (3, true) (4, true) (5, true))
    (Z (0, true) (3, true) (4, true) (5, false))
    (Z (0, true) (3, true) (4, false) (5, true))
    (Z (0, true) (3, true) (4, false) (5, false))
    (Z (0, false) (3, true) (4, true) (5, true))
    (Z (0, false) (3, true) (4, true) (5, false))
    (Z (0, false) (3, true) (4, false) (5, true))
    (Z (0, false) (3, true) (4, false) (5, false))
    (Z (1, true) (2, true) (3, true) (4, true))
    (Z (1, true) (2, true) (3, true) (4, false))
    (Z (1, true) (2, true) (3, false) (4, true))
    (Z (1, true) (2, true) (3, false) (4, false))
    (Z (1, true) (2, false) (3, true) (4, true))
    (Z (1, true) (2, false) (3, true) (4, false))
    (Z (1, true) (2, false) (3, false) (4, true))
    (Z (1, true) (2, false) (3, false) (4, false))
    (Z (1, true) (2, true) (3, true) (5, true))
    (Z (1, true) (2, true) (3, true) (5, false))
    (Z (1, true) (2, true) (3, false) (5, true))
    (Z (1, true) (2, true) (3, false) (5, false))
    (Z (1, true) (2, false) (3, true) (5, true))
    (Z (1, true) (2, false) (3, true) (5, false))
    (Z (1, true) (2, false) (3, false) (5, true))
    (Z (1, true) (2, false) (3, false) (5, false))
    (Z (1, true) (2, true) (4, true) (5, true))
    (Z (1, true) (2, true) (4, true) (5, false))
    (Z (1, true) (2, true) (4, false) (5, true))
    (Z (1, true) (2, true) (4, false) (5, false))
    (Z (1, true) (2, false) (4, true) (5, true))
    (Z (1, true) (2, false) (4, true) (5, false))
    (Z (1, true) (2, false) (4, false) (5, true))
    (Z (1, true) (2, false) (4, false) (5, false))
    (Z (1, true) (3, true) (4, true) (5, true))
    (Z (1, true) (3, true) (4, true) (5, false))
    (Z (1, true) (3, true) (4, false) (5, true))
    (Z (1, true) (3, true) (4, false) (5, false))
    (Z (1, true) (3, false) (4, true) (5, true))
    (Z (1, true) (3, false) (4, true) (5, false))
    (Z (1, true) (3, false) (4, false) (5, true))
    (Z (1, true) (3, false) (4, false) (5, false))
    (Z (2, true) (3, true) (4, true) (5, true))
    (Z (2, true) (3, true) (4, true) (5, false))
    (Z (2, true) (3, true) (4, false) (5, true))
    (Z (2, true) (3, true) (4, false) (5, false))
    (Z (2, true) (3, false) (4, true) (5, true))
    (Z (2, true) (3, false) (4, true) (5, false))
    (Z (2, true) (3, false) (4, false) (5, true))
    (Z (2, true) (3, false) (4, false) (5, false))
    r0 r1 r2 r3 r4 r5 r6 r7 r17 r18 r21 r22 r25 r26 r29 r30 r34 r35 r36 r37 r42 r43 r44 r45 r48 r49 r50 r51 r56 r57 r58 r59 r64 r65 r66 r67 r68 r69 r70 r71
  simp only [Fintype.sum_bool, sqZ, u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15, u16, u17, u18, u19, u20, u21, u22, u23, u24, u25, u26, u27]
  linear_combination K

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem T_cycle (W : Vt → Vt → Vt → Vt → Vt → ZMod 2)
    (hs : ∀ a b c d e, W (fl a) (fl b) (fl c) (fl d) (fl e) = W a b c d e) :
    (∑ e0 : Bool, ∑ e2 : Bool, ∑ e3 : Bool, ∑ e4 : Bool, ∑ e5 : Bool,
      (W (1, true) (2, e2) (3, e3) (4, e4) (5, e5) + W (0, e0) (2, e2) (3, e3) (4, e4) (5, e5) + W (0, e0) (1, true) (3, e3) (4, e4) (5, e5) + W (0, e0) (1, true) (2, e2) (4, e4) (5, e5) + W (0, e0) (1, true) (2, e2) (3, e3) (5, e5) + W (0, e0) (1, true) (2, e2) (3, e3) (4, e4))) = 0 := by
  have u0 : W (0, true) (2, false) (3, true) (4, true) (5, true) = W (0, true) (2, true) (3, false) (4, false) (5, false) := hs (0, true) (2, true) (3, false) (4, false) (5, false)
  have u1 : W (0, true) (2, false) (3, true) (4, true) (5, false) = W (0, true) (2, true) (3, false) (4, false) (5, true) := hs (0, true) (2, true) (3, false) (4, false) (5, true)
  have u2 : W (0, true) (2, false) (3, true) (4, false) (5, true) = W (0, true) (2, true) (3, false) (4, true) (5, false) := hs (0, true) (2, true) (3, false) (4, true) (5, false)
  have u3 : W (0, true) (2, false) (3, true) (4, false) (5, false) = W (0, true) (2, true) (3, false) (4, true) (5, true) := hs (0, true) (2, true) (3, false) (4, true) (5, true)
  have u4 : W (0, true) (2, false) (3, false) (4, true) (5, true) = W (0, true) (2, true) (3, true) (4, false) (5, false) := hs (0, true) (2, true) (3, true) (4, false) (5, false)
  have u5 : W (0, true) (2, false) (3, false) (4, true) (5, false) = W (0, true) (2, true) (3, true) (4, false) (5, true) := hs (0, true) (2, true) (3, true) (4, false) (5, true)
  have u6 : W (0, true) (2, false) (3, false) (4, false) (5, true) = W (0, true) (2, true) (3, true) (4, true) (5, false) := hs (0, true) (2, true) (3, true) (4, true) (5, false)
  have u7 : W (0, true) (2, false) (3, false) (4, false) (5, false) = W (0, true) (2, true) (3, true) (4, true) (5, true) := hs (0, true) (2, true) (3, true) (4, true) (5, true)
  have u8 : W (0, false) (2, false) (3, true) (4, true) (5, true) = W (0, false) (2, true) (3, false) (4, false) (5, false) := hs (0, false) (2, true) (3, false) (4, false) (5, false)
  have u9 : W (0, false) (2, false) (3, true) (4, true) (5, false) = W (0, false) (2, true) (3, false) (4, false) (5, true) := hs (0, false) (2, true) (3, false) (4, false) (5, true)
  have u10 : W (0, false) (2, false) (3, true) (4, false) (5, true) = W (0, false) (2, true) (3, false) (4, true) (5, false) := hs (0, false) (2, true) (3, false) (4, true) (5, false)
  have u11 : W (0, false) (2, false) (3, true) (4, false) (5, false) = W (0, false) (2, true) (3, false) (4, true) (5, true) := hs (0, false) (2, true) (3, false) (4, true) (5, true)
  have u12 : W (0, false) (2, false) (3, false) (4, true) (5, true) = W (0, false) (2, true) (3, true) (4, false) (5, false) := hs (0, false) (2, true) (3, true) (4, false) (5, false)
  have u13 : W (0, false) (2, false) (3, false) (4, true) (5, false) = W (0, false) (2, true) (3, true) (4, false) (5, true) := hs (0, false) (2, true) (3, true) (4, false) (5, true)
  have u14 : W (0, false) (2, false) (3, false) (4, false) (5, true) = W (0, false) (2, true) (3, true) (4, true) (5, false) := hs (0, false) (2, true) (3, true) (4, true) (5, false)
  have u15 : W (0, false) (2, false) (3, false) (4, false) (5, false) = W (0, false) (2, true) (3, true) (4, true) (5, true) := hs (0, false) (2, true) (3, true) (4, true) (5, true)
  have two0 : (2 : ZMod 2) = 0 := by decide
  simp only [Fintype.sum_bool, u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, u15]
  linear_combination (W (0, true) (1, true) (2, true) (3, true) (4, true) + W (0, true) (1, true) (2, true) (3, true) (4, false) + W (0, true) (1, true) (2, true) (3, true) (5, true) + W (0, true) (1, true) (2, true) (3, true) (5, false) + W (0, true) (1, true) (2, true) (3, false) (4, true) + W (0, true) (1, true) (2, true) (3, false) (4, false) + W (0, true) (1, true) (2, true) (3, false) (5, true) + W (0, true) (1, true) (2, true) (3, false) (5, false) + W (0, true) (1, true) (2, true) (4, true) (5, true) + W (0, true) (1, true) (2, true) (4, true) (5, false) + W (0, true) (1, true) (2, true) (4, false) (5, true) + W (0, true) (1, true) (2, true) (4, false) (5, false) + W (0, true) (1, true) (2, false) (3, true) (4, true) + W (0, true) (1, true) (2, false) (3, true) (4, false) + W (0, true) (1, true) (2, false) (3, true) (5, true) + W (0, true) (1, true) (2, false) (3, true) (5, false) + W (0, true) (1, true) (2, false) (3, false) (4, true) + W (0, true) (1, true) (2, false) (3, false) (4, false) + W (0, true) (1, true) (2, false) (3, false) (5, true) + W (0, true) (1, true) (2, false) (3, false) (5, false) + W (0, true) (1, true) (2, false) (4, true) (5, true) + W (0, true) (1, true) (2, false) (4, true) (5, false) + W (0, true) (1, true) (2, false) (4, false) (5, true) + W (0, true) (1, true) (2, false) (4, false) (5, false) + W (0, true) (1, true) (3, true) (4, true) (5, true) + W (0, true) (1, true) (3, true) (4, true) (5, false) + W (0, true) (1, true) (3, true) (4, false) (5, true) + W (0, true) (1, true) (3, true) (4, false) (5, false) + W (0, true) (1, true) (3, false) (4, true) (5, true) + W (0, true) (1, true) (3, false) (4, true) (5, false) + W (0, true) (1, true) (3, false) (4, false) (5, true) + W (0, true) (1, true) (3, false) (4, false) (5, false) + W (0, true) (2, true) (3, true) (4, true) (5, true) + W (0, true) (2, true) (3, true) (4, true) (5, false) + W (0, true) (2, true) (3, true) (4, false) (5, true) + W (0, true) (2, true) (3, true) (4, false) (5, false) + W (0, true) (2, true) (3, false) (4, true) (5, true) + W (0, true) (2, true) (3, false) (4, true) (5, false) + W (0, true) (2, true) (3, false) (4, false) (5, true) + W (0, true) (2, true) (3, false) (4, false) (5, false) + W (0, false) (1, true) (2, true) (3, true) (4, true) + W (0, false) (1, true) (2, true) (3, true) (4, false) + W (0, false) (1, true) (2, true) (3, true) (5, true) + W (0, false) (1, true) (2, true) (3, true) (5, false) + W (0, false) (1, true) (2, true) (3, false) (4, true) + W (0, false) (1, true) (2, true) (3, false) (4, false) + W (0, false) (1, true) (2, true) (3, false) (5, true) + W (0, false) (1, true) (2, true) (3, false) (5, false) + W (0, false) (1, true) (2, true) (4, true) (5, true) + W (0, false) (1, true) (2, true) (4, true) (5, false) + W (0, false) (1, true) (2, true) (4, false) (5, true) + W (0, false) (1, true) (2, true) (4, false) (5, false) + W (0, false) (1, true) (2, false) (3, true) (4, true) + W (0, false) (1, true) (2, false) (3, true) (4, false) + W (0, false) (1, true) (2, false) (3, true) (5, true) + W (0, false) (1, true) (2, false) (3, true) (5, false) + W (0, false) (1, true) (2, false) (3, false) (4, true) + W (0, false) (1, true) (2, false) (3, false) (4, false) + W (0, false) (1, true) (2, false) (3, false) (5, true) + W (0, false) (1, true) (2, false) (3, false) (5, false) + W (0, false) (1, true) (2, false) (4, true) (5, true) + W (0, false) (1, true) (2, false) (4, true) (5, false) + W (0, false) (1, true) (2, false) (4, false) (5, true) + W (0, false) (1, true) (2, false) (4, false) (5, false) + W (0, false) (1, true) (3, true) (4, true) (5, true) + W (0, false) (1, true) (3, true) (4, true) (5, false) + W (0, false) (1, true) (3, true) (4, false) (5, true) + W (0, false) (1, true) (3, true) (4, false) (5, false) + W (0, false) (1, true) (3, false) (4, true) (5, true) + W (0, false) (1, true) (3, false) (4, true) (5, false) + W (0, false) (1, true) (3, false) (4, false) (5, true) + W (0, false) (1, true) (3, false) (4, false) (5, false) + W (0, false) (2, true) (3, true) (4, true) (5, true) + W (0, false) (2, true) (3, true) (4, true) (5, false) + W (0, false) (2, true) (3, true) (4, false) (5, true) + W (0, false) (2, true) (3, true) (4, false) (5, false) + W (0, false) (2, true) (3, false) (4, true) (5, true) + W (0, false) (2, true) (3, false) (4, true) (5, false) + W (0, false) (2, true) (3, false) (4, false) (5, true) + W (0, false) (2, true) (3, false) (4, false) (5, false) + W (1, true) (2, true) (3, true) (4, true) (5, true) + W (1, true) (2, true) (3, true) (4, true) (5, false) + W (1, true) (2, true) (3, true) (4, false) (5, true) + W (1, true) (2, true) (3, true) (4, false) (5, false) + W (1, true) (2, true) (3, false) (4, true) (5, true) + W (1, true) (2, true) (3, false) (4, true) (5, false) + W (1, true) (2, true) (3, false) (4, false) (5, true) + W (1, true) (2, true) (3, false) (4, false) (5, false) + W (1, true) (2, false) (3, true) (4, true) (5, true) + W (1, true) (2, false) (3, true) (4, true) (5, false) + W (1, true) (2, false) (3, true) (4, false) (5, true) + W (1, true) (2, false) (3, true) (4, false) (5, false) + W (1, true) (2, false) (3, false) (4, true) (5, true) + W (1, true) (2, false) (3, false) (4, true) (5, false) + W (1, true) (2, false) (3, false) (4, false) (5, true) + W (1, true) (2, false) (3, false) (4, false) (5, false)) * two0

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem S_cycle (W : Vt → Vt → Vt → ZMod 2)
    (hs : ∀ a b c, W (fl a) (fl b) (fl c) = W a b c) :
    (∑ e0 : Bool, ∑ e2 : Bool, ∑ e3 : Bool,
      (W (1, true) (2, e2) (3, e3) + W (0, e0) (2, e2) (3, e3) + W (0, e0) (1, true) (3, e3) + W (0, e0) (1, true) (2, e2))) = 0 := by
  have u0 : W (0, true) (2, false) (3, true) = W (0, true) (2, true) (3, false) := hs (0, true) (2, true) (3, false)
  have u1 : W (0, true) (2, false) (3, false) = W (0, true) (2, true) (3, true) := hs (0, true) (2, true) (3, true)
  have u2 : W (0, false) (2, false) (3, true) = W (0, false) (2, true) (3, false) := hs (0, false) (2, true) (3, false)
  have u3 : W (0, false) (2, false) (3, false) = W (0, false) (2, true) (3, true) := hs (0, false) (2, true) (3, true)
  have two0 : (2 : ZMod 2) = 0 := by decide
  simp only [Fintype.sum_bool, u0, u1, u2, u3]
  linear_combination (W (0, true) (1, true) (2, true) + W (0, true) (1, true) (2, false) + W (0, true) (1, true) (3, true) + W (0, true) (1, true) (3, false) + W (0, true) (2, true) (3, true) + W (0, true) (2, true) (3, false) + W (0, false) (1, true) (2, true) + W (0, false) (1, true) (2, false) + W (0, false) (1, true) (3, true) + W (0, false) (1, true) (3, false) + W (0, false) (2, true) (3, true) + W (0, false) (2, true) (3, false) + W (1, true) (2, true) (3, true) + W (1, true) (2, true) (3, false) + W (1, true) (2, false) (3, true) + W (1, true) (2, false) (3, false)) * two0

end Coh

/-! ## Part K1 -/

namespace Coh

set_option maxHeartbeats 1000000 in
/-- `z ∪₁ z` is a cocycle mod 2: the identity on a six-simplex. -/
lemma sq_poly (Y : Fin 7 → Fin 7 → Fin 7 → Fin 7 → ZMod 2)
    (h : ∀ a b c d e : Fin 7, a < b → b < c → c < d → d < e →
      Y b c d e + Y a c d e + Y a b d e + Y a b c e + Y a b c d = 0) :
    (Y 1 4 5 6 * Y 1 2 3 4 + Y 1 2 5 6 * Y 2 3 4 5 + Y 1 2 3 6 * Y 3 4 5 6) +
    (Y 0 4 5 6 * Y 0 2 3 4 + Y 0 2 5 6 * Y 2 3 4 5 + Y 0 2 3 6 * Y 3 4 5 6) +
    (Y 0 4 5 6 * Y 0 1 3 4 + Y 0 1 5 6 * Y 1 3 4 5 + Y 0 1 3 6 * Y 3 4 5 6) +
    (Y 0 4 5 6 * Y 0 1 2 4 + Y 0 1 5 6 * Y 1 2 4 5 + Y 0 1 2 6 * Y 2 4 5 6) +
    (Y 0 3 5 6 * Y 0 1 2 3 + Y 0 1 5 6 * Y 1 2 3 5 + Y 0 1 2 6 * Y 2 3 5 6) +
    (Y 0 3 4 6 * Y 0 1 2 3 + Y 0 1 4 6 * Y 1 2 3 4 + Y 0 1 2 6 * Y 2 3 4 6) +
    (Y 0 3 4 5 * Y 0 1 2 3 + Y 0 1 4 5 * Y 1 2 3 4 + Y 0 1 2 5 * Y 2 3 4 5) = 0 := by
  have h2 : (2 : ZMod 2) = 0 := by decide
  have r0 := h 0 1 2 3 4 (by decide) (by decide) (by decide) (by decide)
  have r1 := h 0 1 2 3 5 (by decide) (by decide) (by decide) (by decide)
  have r2 := h 0 1 2 3 6 (by decide) (by decide) (by decide) (by decide)
  have r3 := h 0 1 2 4 5 (by decide) (by decide) (by decide) (by decide)
  have r5 := h 0 1 2 5 6 (by decide) (by decide) (by decide) (by decide)
  have r6 := h 0 1 3 4 5 (by decide) (by decide) (by decide) (by decide)
  have r9 := h 0 1 4 5 6 (by decide) (by decide) (by decide) (by decide)
  have r10 := h 0 2 3 4 5 (by decide) (by decide) (by decide) (by decide)
  have r11 := h 0 2 3 4 6 (by decide) (by decide) (by decide) (by decide)
  have r12 := h 0 2 3 5 6 (by decide) (by decide) (by decide) (by decide)
  have r13 := h 0 2 4 5 6 (by decide) (by decide) (by decide) (by decide)
  have r14 := h 0 3 4 5 6 (by decide) (by decide) (by decide) (by decide)
  linear_combination (Y 0 1 4 5 + Y 0 1 4 6 + Y 1 4 5 6) * r0 +
    (Y 0 1 5 6) * r1 +
    (Y 3 4 5 6) * r2 +
    (Y 0 1 5 6) * r3 +
    (Y 2 3 4 5) * r5 +
    (Y 0 1 5 6) * r6 +
    (Y 0 1 2 3 + Y 0 1 2 4 + Y 0 1 3 4 + Y 0 2 3 4) * r9 +
    (Y 0 1 2 6 + Y 0 1 5 6) * r10 +
    (Y 0 1 2 6) * r11 +
    (Y 0 1 2 6) * r12 +
    (Y 0 1 2 6) * r13 +
    (Y 0 1 2 3 + Y 0 1 2 6) * r14 +
    ((-1) * (Y 0 1 2 3) * (Y 0 1 4 5) + (-1) * (Y 0 1 2 3) * (Y 0 1 4 6) + (-1) * (Y 0 1 2 3) * (Y 0 1 5 6) + (-1) * (Y 0 1 2 3) * (Y 0 4 5 6) + (-1) * (Y 0 1 2 3) * (Y 1 4 5 6) + (-1) * (Y 0 1 2 3) * (Y 3 4 5 6) + (-1) * (Y 0 1 2 4) * (Y 0 1 4 5) + (-1) * (Y 0 1 2 4) * (Y 0 1 4 6) + (-1) * (Y 0 1 2 4) * (Y 0 1 5 6) + (-1) * (Y 0 1 2 4) * (Y 1 4 5 6) + (-1) * (Y 0 1 2 5) * (Y 0 1 5 6) + (-1) * (Y 0 1 2 6) * (Y 0 2 3 4) + (-1) * (Y 0 1 2 6) * (Y 0 2 3 5) + (-1) * (Y 0 1 2 6) * (Y 0 2 3 6) + (-1) * (Y 0 1 2 6) * (Y 0 2 4 5) + (-1) * (Y 0 1 2 6) * (Y 0 2 4 6) + (-1) * (Y 0 1 2 6) * (Y 0 2 5 6) + (-1) * (Y 0 1 2 6) * (Y 0 3 4 5) + (-1) * (Y 0 1 2 6) * (Y 0 3 4 6) + (-1) * (Y 0 1 2 6) * (Y 0 3 5 6) + (-1) * (Y 0 1 2 6) * (Y 0 4 5 6) + (-1) * (Y 0 1 2 6) * (Y 2 3 4 5) + (-1) * (Y 0 1 2 6) * (Y 3 4 5 6) + (-1) * (Y 0 1 3 4) * (Y 0 1 4 5) + (-1) * (Y 0 1 3 4) * (Y 0 1 4 6) + (-1) * (Y 0 1 3 4) * (Y 0 1 5 6) + (-1) * (Y 0 1 3 4) * (Y 1 4 5 6) + (-1) * (Y 0 1 3 5) * (Y 0 1 5 6) + (-1) * (Y 0 1 4 5) * (Y 0 1 5 6) + (-1) * (Y 0 1 4 5) * (Y 0 2 3 4) + (-1) * (Y 0 1 4 6) * (Y 0 2 3 4) + (-1) * (Y 0 1 5 6) * (Y 0 2 3 4) + (-1) * (Y 0 1 5 6) * (Y 0 2 3 5) + (-1) * (Y 0 1 5 6) * (Y 0 2 4 5) + (-1) * (Y 0 1 5 6) * (Y 0 3 4 5) + (-1) * (Y 0 1 5 6) * (Y 2 3 4 5) + (-1) * (Y 0 2 3 4) * (Y 1 4 5 6)) * h2

end Coh

/-! ## Part G1 -/

noncomputable section
namespace Coh
open MO416713.SingChain MO416713.MayerVietoris
open scoped ComplexConjugate

/-! ### The boundary of the cross-polytope -/

def sg (b : Bool) : ℝ := if b then 1 else -1

/-- The point of `ℝ^6` with barycentric coordinates `p` with respect to signed basis vectors. -/
def ptw {k : ℕ} (w : Fin (k + 1) → Vt) (p : Fin (k + 1) → ℝ) : Fin 6 → ℝ := fun m =>
  ∑ j, if (w j).1 = m then sg (w j).2 * p j else 0

abbrev Oc : Type := {P : Fin 6 → ℝ // ∑ i, |P i| = 1}

lemma ptw_abs {k : ℕ} {w : Fin (k + 1) → Vt} (h : Function.Injective fun j => (w j).1)
    {p : Fin (k + 1) → ℝ} (hp : ∀ j, 0 ≤ p j) (m : Fin 6) :
    |ptw w p m| = ∑ j, if (w j).1 = m then p j else 0 := by
  by_cases hm : ∃ j, (w j).1 = m
  · obtain ⟨j, rfl⟩ := hm
    have hne : ∀ i, i ≠ j → ¬ (w i).1 = (w j).1 := fun i hi e => hi (h e)
    rw [ptw, Finset.sum_eq_single j, Finset.sum_eq_single j]
    · simp only [if_true, abs_mul, abs_of_nonneg (hp j)]
      cases (w j).2 <;> simp [sg]
    · intro i _ hi; rw [if_neg (hne i hi)]
    · simp
    · intro i _ hi; rw [if_neg (hne i hi)]
    · simp
  · push Not at hm
    simp [ptw, hm]

lemma ptw_mem {k : ℕ} {w : Fin (k + 1) → Vt} (h : Function.Injective fun j => (w j).1)
    (p : StdSimp k) : ∑ i, |ptw w p i| = 1 := by
  have h1 : ∀ i, |ptw w p i| = ∑ j, if (w j).1 = i then p j else 0 := fun i =>
    ptw_abs h (fun j => p.2.1 j) i
  have h2 : ∑ j, p j = 1 := p.2.2
  rw [Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_comm]
  simpa using h2

lemma occ (i : Fin 6) : Continuous fun P : Oc => P.1 i :=
  (continuous_apply i).comp continuous_subtype_val

lemma continuous_ptw {k : ℕ} (w : Fin (k + 1) → Vt) : Continuous fun p : StdSimp k => ptw w p := by
  refine continuous_pi fun m => continuous_finsetSum _ fun j _ => ?_
  split_ifs
  · exact continuous_const.mul ((continuous_apply j).comp continuous_subtype_val)
  · exact continuous_const

lemma ptw_map {k l : ℕ} (w : Fin (l + 1) → Vt) (f : Fin (k + 1) → Fin (l + 1)) (p : StdSimp k) :
    ptw w (op f p) = ptw (w ∘ f) p := by
  funext m
  change ∑ j, (if (w j).1 = m then sg (w j).2 * (stdSimplex.map f p) j else 0) = _
  simp only [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply, ptw, Function.comp]
  have : ∀ j, (if (w j).1 = m then sg (w j).2 * ∑ x with f x = j, p x else 0) =
      ∑ x with f x = j, if (w (f x)).1 = m then sg (w (f x)).2 * p x else 0 := by
    intro j
    split_ifs with h
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [(Finset.mem_filter.1 hx).2, if_pos h]
    · symm
      refine Finset.sum_eq_zero fun x hx => ?_
      rw [(Finset.mem_filter.1 hx).2, if_neg h]
  simp only [this]
  exact Finset.sum_fiberwise _ _ _

/-- Simplices of the cross-polytope. -/
def Os {k : ℕ} (w : Fin (k + 1) → Vt) (h : Function.Injective fun j => (w j).1) : Sing k Oc :=
  ⟨fun p => ⟨ptw w p, ptw_mem h p⟩, (continuous_ptw w).subtype_mk _⟩

lemma inj_comp {k l : ℕ} {w : Fin (l + 1) → Vt} (h : Function.Injective fun j => (w j).1)
    {f : Fin (k + 1) → Fin (l + 1)} (hf : Function.Injective f) :
    Function.Injective fun j => ((w ∘ f) j).1 := fun a b hab => hf (h hab)

lemma Os_op {k l : ℕ} (w : Fin (l + 1) → Vt) (h) (f : Fin (k + 1) → Fin (l + 1))
    (hf : Function.Injective f) : (Os w h).comp (op f) = Os (w ∘ f) (inj_comp h hf) := by
  ext1 p; exact Subtype.ext (ptw_map w f p)

/-! ### The map of the suspension of `ℝP^4` to orthonormal pairs -/

/-- `s = √(1 - c²)`. -/
def sO (P : Fin 6 → ℝ) : ℝ := √(1 - P 0 ^ 2)
def nO (P : Fin 6 → ℝ) : ℝ := P 1 ^ 2 + P 2 ^ 2 + P 3 ^ 2 + P 4 ^ 2 + P 5 ^ 2
/-- `s Xᵢ Xⱼ / |X|²`. -/
def gO (i j : Fin 6) (P : Fin 6 → ℝ) : ℝ := sO P * (P i * P j / nO P)

lemma nO_nonneg (P) : 0 ≤ nO P := by unfold nO; positivity

lemma nO_zero {P : Fin 6 → ℝ} (h : nO P = 0) : P 1 = 0 ∧ P 2 = 0 ∧ P 3 = 0 ∧ P 4 = 0 ∧ P 5 = 0 := by
  unfold nO at h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> nlinarith [sq_nonneg (P 1), sq_nonneg (P 2), sq_nonneg (P 3),
    sq_nonneg (P 4), sq_nonneg (P 5)]

lemma O_le (P : Oc) : |P.1 0| ≤ 1 := by
  refine le_of_le_of_eq ?_ P.2
  exact Finset.single_le_sum (f := fun i => |P.1 i|) (fun i _ => abs_nonneg _) (Finset.mem_univ 0)

lemma sO_sq (P : Oc) : sO P.1 ^ 2 = 1 - P.1 0 ^ 2 := by
  unfold sO
  rw [Real.sq_sqrt]
  have := O_le P
  have := sq_abs (P.1 0)
  nlinarith [abs_nonneg (P.1 0)]

lemma sO_nonneg (P) : 0 ≤ sO P := Real.sqrt_nonneg _
lemma continuous_sO : Continuous fun P : Oc => sO P.1 := by
  unfold sO; exact (continuous_const.sub ((occ 0).pow 2)).sqrt
lemma continuous_nO : Continuous fun P : Oc => nO P.1 := by
  unfold nO
  exact ((((occ 1).pow 2).add ((occ 2).pow 2)).add ((occ 3).pow 2)).add ((occ 4).pow 2) |>.add ((occ 5).pow 2)

lemma sO_of_zero {P : Oc} (h : nO P.1 = 0) : sO P.1 = 0 := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := nO_zero h
  have h' := P.2
  simp only [Fin.sum_univ_six, h1, h2, h3, h4, h5, abs_zero, add_zero] at h'
  have h0 : P.1 0 ^ 2 = 1 := by rw [← sq_abs, h', one_pow]
  have := sO_sq P
  rw [h0, sub_self] at this
  exact pow_eq_zero_iff (two_ne_zero) |>.1 this

lemma frac_le (P : Fin 6 → ℝ) {i j : Fin 6} (hi : i ≠ 0) (hj : j ≠ 0) :
    |P i * P j / nO P| ≤ 1 := by
  rw [abs_div, abs_of_nonneg (nO_nonneg P)]
  refine div_le_one_of_le₀ ?_ (nO_nonneg P)
  have key : ∀ i : Fin 6, i ≠ 0 → P i ^ 2 ≤ nO P := by
    intro i hi
    unfold nO
    fin_cases i
    · exact absurd rfl hi
    all_goals
      simp
      nlinarith [sq_nonneg (P 1), sq_nonneg (P 2), sq_nonneg (P 3), sq_nonneg (P 4), sq_nonneg (P 5)]
  have h1 := key i hi
  have h2 := key j hj
  rw [abs_mul]
  nlinarith [sq_nonneg (|P i| - |P j|), sq_abs (P i), sq_abs (P j)]

lemma gO_le (P : Fin 6 → ℝ) {i j : Fin 6} (hi : i ≠ 0) (hj : j ≠ 0) : |gO i j P| ≤ sO P := by
  unfold gO
  rw [abs_mul, abs_of_nonneg (sO_nonneg P)]
  nlinarith [frac_le P hi hj, sO_nonneg P]

lemma continuous_gO {i j : Fin 6} (hi : i ≠ 0) (hj : j ≠ 0) : Continuous fun P : Oc => gO i j P.1 := by
  rw [continuous_iff_continuousAt]
  intro P
  by_cases h : nO P.1 = 0
  · have h0 : gO i j P.1 = 0 := by unfold gO; rw [sO_of_zero h, zero_mul]
    rw [ContinuousAt, h0]
    refine squeeze_zero_norm (fun Q => ?_) (sO_of_zero h ▸ continuous_sO.continuousAt.tendsto)
    exact gO_le _ hi hj
  · unfold gO
    refine continuous_sO.continuousAt.mul (ContinuousAt.div ((occ i).mul (occ j)).continuousAt continuous_nO.continuousAt h)

lemma gO_symm (i j P) : gO i j P = gO j i P := by unfold gO; rw [mul_comm (P i)]

/-- The basic quadratic relation. -/
lemma gO_mul (i j k l : Fin 6) (P) (h : nO P ≠ 0 ∨ sO P = 0) :
    gO i j P * gO k l P = gO i k P * gO j l P := by
  unfold gO; ring

lemma gO_trace (P : Oc) :
    gO 1 1 P.1 + gO 2 2 P.1 + gO 3 3 P.1 + gO 4 4 P.1 + gO 5 5 P.1 = sO P.1 := by
  by_cases h : nO P.1 = 0
  · simp [gO, sO_of_zero h]
  · have : gO 1 1 P.1 + gO 2 2 P.1 + gO 3 3 P.1 + gO 4 4 P.1 + gO 5 5 P.1 =
        sO P.1 * ((P.1 1 ^ 2 + P.1 2 ^ 2 + P.1 3 ^ 2 + P.1 4 ^ 2 + P.1 5 ^ 2) / nO P.1) := by
      unfold gO; ring
    rw [this]
    change sO P.1 * (nO P.1 / nO P.1) = _
    rw [div_self h, mul_one]

end Coh
end

/-! ## Part G2 -/

noncomputable section
namespace Coh
open MO416713.SingChain MO416713.MayerVietoris
open scoped ComplexConjugate

/-- First column. -/
def xO (P : Fin 6 → ℝ) : Fin 3 → ℂ :=
  ![⟨P 0, -sO P + 2 * (gO 1 1 P + gO 2 2 P)⟩, ⟨-2 * (gO 1 5 P - gO 2 4 P), 2 * (gO 1 4 P + gO 2 5 P)⟩,
    ⟨2 * gO 2 3 P, 2 * gO 1 3 P⟩]
/-- Last column. -/
def vO (P : Fin 6 → ℝ) : Fin 3 → ℂ :=
  ![⟨-2 * sO P * (gO 1 4 P + gO 2 5 P) + 2 * P 0 * (gO 1 5 P - gO 2 4 P),
      2 * P 0 * (gO 1 4 P + gO 2 5 P) + 2 * sO P * (gO 1 5 P - gO 2 4 P)⟩,
    ⟨1 - 2 * sO P * (gO 4 4 P + gO 5 5 P), 2 * P 0 * (gO 4 4 P + gO 5 5 P)⟩,
    ⟨-2 * sO P * gO 3 4 P + 2 * P 0 * gO 3 5 P, 2 * P 0 * gO 3 4 P + 2 * sO P * gO 3 5 P⟩]

lemma xv_mem (P : Oc) : isV2 (xO P.1) (vO P.1) := by
  have hc : P.1 0 ^ 2 + sO P.1 ^ 2 = 1 := by rw [sO_sq P]; ring
  obtain ⟨r, hr, hg⟩ : ∃ r : ℝ, r * (P.1 1 ^ 2 + P.1 2 ^ 2 + P.1 3 ^ 2 + P.1 4 ^ 2 + P.1 5 ^ 2) = sO P.1 ∧
      ∀ i j, gO i j P.1 = r * (P.1 i * P.1 j) := by
    refine ⟨sO P.1 / nO P.1, ?_, fun i j => by unfold gO; ring⟩
    change _ / nO P.1 * nO P.1 = _
    by_cases h : nO P.1 = 0
    · rw [h, mul_zero, sO_of_zero h]
    · exact div_mul_cancel₀ _ h
  simp only [isV2, xO, vO, hg]
  generalize sO P.1 = s at *
  generalize P.1 0 = c at *
  generalize P.1 1 = p1 at *
  generalize P.1 2 = p2 at *
  generalize P.1 3 = p3 at *
  generalize P.1 4 = p4 at *
  generalize P.1 5 = p5 at *
  refine ⟨?_, ?_, ?_⟩
  · apply Complex.ext
    · simp
      linear_combination hc + 4 * r * (p1 ^ 2 + p2 ^ 2) * hr
    · simp; ring
  · apply Complex.ext
    · simp
      linear_combination (4 * r * (p4 ^ 2 + p5 ^ 2) + 4 * r * (p4 ^ 2 + p5 ^ 2) * (c ^ 2 + s ^ 2 - 1)) * hr
        + 4 * s * r * (p4 ^ 2 + p5 ^ 2) * hc
    · simp; ring
  · apply Complex.ext
    · simp
      linear_combination 4 * r * (c * (p1 * p4 + p2 * p5) + s * (p1 * p5 - p2 * p4)) * hr
        + 2 * r * (p1 * p5 - p2 * p4) * hc
    · simp
      linear_combination 4 * r * (c * (p1 * p5 - p2 * p4) - s * (p1 * p4 + p2 * p5)) * hr
        - 2 * r * (p1 * p4 + p2 * p5) * hc

lemma continuous_cmk {T : Type} [TopologicalSpace T] {a b : T → ℝ} (ha : Continuous a)
    (hb : Continuous b) : Continuous fun t => (⟨a t, b t⟩ : ℂ) := by
  have : (fun t => (⟨a t, b t⟩ : ℂ)) = fun t => (a t : ℂ) + (b t : ℂ) * Complex.I := by
    funext t; exact Complex.mk_eq_add_mul_I _ _
  rw [this]; fun_prop

/-- The map from the cross-polytope to orthonormal pairs. -/
def Ps : C(Oc, V2) where
  toFun P := ⟨(xO P.1, vO P.1), xv_mem P⟩
  continuous_toFun := by
    have c0 : Continuous fun P : Oc => P.1 0 := occ 0
    have cs := continuous_sO
    have c2 : Continuous fun _ : Oc => (2 : ℝ) := continuous_const
    have c2' : Continuous fun _ : Oc => (-2 : ℝ) := continuous_const
    have g : ∀ i j : Fin 6, i ≠ 0 → j ≠ 0 → Continuous fun P : Oc => gO i j P.1 :=
      fun i j hi hj => continuous_gO hi hj
    have g11 := g 1 1 (by decide) (by decide)
    have g22 := g 2 2 (by decide) (by decide)
    have g15 := g 1 5 (by decide) (by decide)
    have g24 := g 2 4 (by decide) (by decide)
    have g14 := g 1 4 (by decide) (by decide)
    have g25 := g 2 5 (by decide) (by decide)
    have g23 := g 2 3 (by decide) (by decide)
    have g13 := g 1 3 (by decide) (by decide)
    have g44 := g 4 4 (by decide) (by decide)
    have g55 := g 5 5 (by decide) (by decide)
    have g34 := g 3 4 (by decide) (by decide)
    have g35 := g 3 5 (by decide) (by decide)
    refine Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _
    · refine continuous_pi fun i => ?_
      fin_cases i
      · exact continuous_cmk c0 (by fun_prop)
      · exact continuous_cmk (by fun_prop) (by fun_prop)
      · exact continuous_cmk (by fun_prop) (by fun_prop)
    · refine continuous_pi fun i => ?_
      fin_cases i
      · exact continuous_cmk (((c2'.mul cs).mul (g14.add g25)).add ((c2.mul c0).mul (g15.sub g24)))
          (((c2.mul c0).mul (g14.add g25)).add ((c2.mul cs).mul (g15.sub g24)))
      · exact continuous_cmk (by fun_prop) ((c2.mul c0).mul (g44.add g55))
      · exact continuous_cmk (((c2'.mul cs).mul g34).add ((c2.mul c0).mul g35))
          (((c2.mul c0).mul g34).add ((c2.mul cs).mul g35))

/-! ### Antipodal invariance -/

lemma ptw_fl {k : ℕ} (w : Fin (k + 1) → Vt) (p : Fin (k + 1) → ℝ) (m : Fin 6) :
    ptw (fun j => fl (w j)) p m = if m = 0 then ptw w p m else -ptw w p m := by
  unfold ptw fl sg
  split_ifs with hm
  · subst hm
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only
    split_ifs <;> simp_all
  · rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only
    split_ifs <;> simp_all

lemma Ps_fl {k : ℕ} (w : Fin (k + 1) → Vt) (h) (h') :
    Ps.comp (Os (fun j => fl (w j)) h') = Ps.comp (Os w h) := by
  ext1 p
  have e0 : ptw (fun j => fl (w j)) p 0 = ptw w p 0 := by rw [ptw_fl, if_pos rfl]
  have e : ∀ m, m ≠ 0 → ptw (fun j => fl (w j)) p m = -ptw w p m := fun m hm => by
    rw [ptw_fl, if_neg hm]
  have es : sO (ptw (fun j => fl (w j)) p) = sO (ptw w p) := by unfold sO; rw [e0]
  have eg : ∀ i j : Fin 6, i ≠ 0 → j ≠ 0 →
      gO i j (ptw (fun j => fl (w j)) p) = gO i j (ptw w p) := by
    intro i j hi hj
    unfold gO nO
    rw [es, e i hi, e j hj, e 1 (by decide), e 2 (by decide), e 3 (by decide), e 4 (by decide),
      e 5 (by decide)]
    simp only [neg_mul_neg, neg_sq]
  refine Subtype.ext (Prod.ext ?_ ?_)
  · change xO (ptw _ p) = xO (ptw w p)
    unfold xO
    rw [es, e0, eg 1 1 (by decide) (by decide), eg 2 2 (by decide) (by decide),
      eg 1 5 (by decide) (by decide), eg 2 4 (by decide) (by decide), eg 1 4 (by decide) (by decide),
      eg 2 5 (by decide) (by decide), eg 2 3 (by decide) (by decide), eg 1 3 (by decide) (by decide)]
  · change vO (ptw _ p) = vO (ptw w p)
    unfold vO
    rw [es, e0, eg 3 4 (by decide) (by decide), eg 3 5 (by decide) (by decide),
      eg 1 5 (by decide) (by decide), eg 2 4 (by decide) (by decide), eg 1 4 (by decide) (by decide),
      eg 2 5 (by decide) (by decide), eg 4 4 (by decide) (by decide), eg 5 5 (by decide) (by decide)]

/-! ### Values of cochains on the simplices -/

open Classical in
/-- Value of a cochain on a cross-polytope simplex, zero if vertices repeat. -/
def vl {k : ℕ} (z : Co (ZMod 2) k V2) (w : Fin (k + 1) → Vt) : ZMod 2 :=
  if h : Function.Injective fun j => (w j).1 then z (Ps.comp (Os w h)) else 0

lemma vl_fl {k : ℕ} (z : Co (ZMod 2) k V2) (w : Fin (k + 1) → Vt) :
    vl z (fun j => fl (w j)) = vl z w := by
  unfold vl
  by_cases h : Function.Injective fun j => (w j).1
  · have h' : Function.Injective fun j => (fl (w j)).1 := h
    rw [dif_pos h, dif_pos h', Ps_fl w h h']
  · have h' : ¬ Function.Injective fun j => (fl (w j)).1 := h
    rw [dif_neg h, dif_neg h']

lemma vl_d {k : ℕ} (z : Co (ZMod 2) k V2) (w : Fin (k + 2) → Vt)
    (h : Function.Injective fun j => (w j).1) :
    d k z (Ps.comp (Os w h)) = ∑ i : Fin (k + 2), vl z (w ∘ i.succAbove) := by
  rw [d_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi : Function.Injective i.succAbove := Fin.succAbove_right_injective
  have h1 : (-1 : ZMod 2) = 1 := by decide
  rw [h1, one_pow, one_mul, vl, dif_pos (inj_comp h hi), singFace_eq, ContinuousMap.comp_assoc,
    Os_op w h _ hi]

end Coh
end

/-! ## Part G3 -/

noncomputable section
namespace Coh
open MO416713.SingChain MO416713.MayerVietoris
open scoped ComplexConjugate

abbrev F2 := ZMod 2

lemma f2_neg (k : ℕ) : (-1 : F2) ^ k = 1 := by
  have h1 : (-1 : F2) = 1 := by decide
  rw [h1, one_pow]

/-! ### Detecting the generator of `H^3(S^3)` on an explicit cycle -/

/-- A family of points on the sphere, continuous in the parameters. -/
def Gd {k n : ℕ} (g : StdSimp k → Fin (n + 1) → ℝ) : Prop :=
  Continuous g ∧ ∀ t, ∑ i, g t i ^ 2 = 1

def mks {k n : ℕ} (g : StdSimp k → Fin (n + 1) → ℝ) (h : Gd g) : Sing k (Sph n) :=
  ⟨fun t => ⟨g t, h.2 t⟩, h.1.subtype_mk _⟩

open Classical in
def vs {k n : ℕ} (z : Co F2 k (Sph n)) (g : StdSimp k → Fin (n + 1) → ℝ) : F2 :=
  if h : Gd g then z (mks g h) else 0

lemma Gd.op {k l n : ℕ} {g : StdSimp l → Fin (n + 1) → ℝ} (h : Gd g) (f : Fin (k + 1) → Fin (l + 1)) :
    Gd fun t => g (Coh.op f t) := ⟨h.1.comp (Coh.op f).continuous, fun t => h.2 _⟩

lemma Gd.tail {k n : ℕ} {g : StdSimp k → Fin (n + 2) → ℝ} (h : Gd g) (h0 : ∀ t, g t 0 = 0) :
    Gd fun t => Fin.tail (g t) := by
  refine ⟨continuous_pi fun i => (continuous_apply i.succ).comp h.1, fun t => ?_⟩
  have := h.2 t
  rw [Fin.sum_univ_succ, h0] at this
  simpa [Fin.tail] using this

/-- One step of the detection. -/
lemma level {n : ℕ} {c : Co F2 n (Sph n)} (hc : d n c = 0) :
    ∃ (x : Co F2 (n + 1) (Sph (n + 1))) (e : Co F2 n (Sph (n + 1))), d (n + 1) x = 0 ∧
      (∀ g, Gd g → (∀ t, g t 0 < 1) → vs x g = 0) ∧
      (∀ g, Gd g → (∀ t, -1 < g t 0) → vs x g = ∑ i : Fin (n + 2), vs e fun t => g (op i.succAbove t)) ∧
      (∀ g, Gd g → (∀ t, g t 0 = 0) → vs e g = vs c fun t => Fin.tail (g t)) := by
  let q : C(Sph n × PUnit, Sph n) := ⟨Prod.fst, continuous_fst⟩
  let j : C(Sph (n + 1), Sph (n + 1) × PUnit) := ⟨fun x => (x, PUnit.unit), by fun_prop⟩
  obtain ⟨x, hx⟩ := isDel_exists (Up_open (n := n) (F := PUnit)) Vp_open UpVp
    (c := pb eqp (pb q c)) (by rw [← pb_d, ← pb_d, hc, map_zero, map_zero])
  obtain ⟨h0, e, h1, h2, h3⟩ := hx
  classical
  let e' : Co F2 n (Sph (n + 1) × PUnit) := glue (U := Up n PUnit) (V := Vp n PUnit) e 0
  refine ⟨pb j x, pb j e', pb_Z _ h0, ?_, ?_, ?_⟩
  · intro g hg h
    rw [vs, dif_pos hg]
    have hr : Set.range (j.comp (mks g hg)) ⊆ Vp n PUnit := by rintro _ ⟨t, rfl⟩; exact h t
    exact congrFun h3 (lft _ _ hr)
  · intro g hg h
    rw [vs, dif_pos hg]
    have hr : Set.range (j.comp (mks g hg)) ⊆ Up n PUnit := by rintro _ ⟨t, rfl⟩; exact h t
    have e1 : pb j x (mks g hg) = d n e (lft _ _ hr) := congrFun h2 (lft _ _ hr)
    rw [e1, d_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [f2_neg, one_mul, vs, dif_pos (hg.op _)]
    have := congrFun (glue_U (U := Up n PUnit) (V := Vp n PUnit) e 0) (singFace i (lft _ _ hr))
    exact this.symm
  · intro g hg h
    rw [vs, dif_pos hg, vs, dif_pos (hg.tail h)]
    have hr : Set.range (j.comp (mks g hg)) ⊆ Up n PUnit ∩ Vp n PUnit := by
      rintro _ ⟨t, rfl⟩
      constructor
      · change -1 < g t 0; rw [h]; norm_num
      · change g t 0 < 1; rw [h]; norm_num
    have hr' : Set.range (j.comp (mks g hg)) ⊆ Up n PUnit := hr.trans Set.inter_subset_left
    have e1 : pb j e' (mks g hg) = e (lft _ _ hr') := by
      have := congrFun (glue_U (U := Up n PUnit) (V := Vp n PUnit) e 0) (lft _ _ hr')
      exact this
    have e2 : e (lft _ _ hr') = pb eqp (pb q c) (lft _ _ hr) := congrFun h1 (lft _ _ hr)
    rw [e1, e2]
    change c _ = c _
    congr 1
    ext1 t
    refine Subtype.ext ?_
    change nrm (fun i : Fin (n + 1) => g t i.succ) = Fin.tail (g t)
    exact nrm_of_mem ⟨Fin.tail (g t), (hg.tail h).2 t⟩

/-- The starting class on `S^0`. -/
lemma level0 : ∃ c : Co F2 0 (Sph 0), d 0 c = 0 ∧
    (vs c fun _ _ => 1) = 0 ∧ (vs c fun _ _ => -1) = 1 := by
  obtain ⟨z, h1, h2⟩ := exists_zeta0 (R := F2) (F := PUnit)
  obtain ⟨φ, hφ, rfl⟩ := cls_surj z
  let j : C(Sph 0, Sph 0 × PUnit) := ⟨fun x => (x, PUnit.unit), by fun_prop⟩
  rw [hm_cls, cls_eq_zero] at h1
  rw [hm_cls, one, cls_eq] at h2
  have h1' := (Submodule.mem_bot _).1 h1
  have h2' := sub_eq_zero.1 ((Submodule.mem_bot _).1 h2)
  have g1 : Gd (k := 0) (n := 0) fun _ _ => (1 : ℝ) := ⟨continuous_const, fun t => by simp⟩
  have g2 : Gd (k := 0) (n := 0) fun _ _ => (-1 : ℝ) := ⟨continuous_const, fun t => by simp⟩
  refine ⟨pb j φ, pb_Z _ hφ, ?_, ?_⟩
  · rw [vs, dif_pos g1]
    exact congrFun h1' default
  · rw [vs, dif_pos g2]
    exact congrFun h2' default

/-! ### The three-dimensional cycle -/

/-- The map to the three-sphere in coordinates. -/
def qO (P : Fin 6 → ℝ) : Fin 4 → ℝ :=
  ![P 0, -2 * gO 1 3 P, -2 * gO 2 3 P, -sO P + 2 * (gO 1 1 P + gO 2 2 P)]

/-- The simplex with vertices `w` in the three-sphere. -/
def qw {k : ℕ} (w : Fin (k + 1) → Vt) (t : StdSimp k) : Fin 4 → ℝ := qO (ptw w t)

/-- Vertices are distinct and lie in the first four coordinate axes. -/
def Ok {k : ℕ} (w : Fin (k + 1) → Vt) : Prop :=
  (Function.Injective fun j => (w j).1) ∧ ∀ j, (w j).1 ≠ 4 ∧ (w j).1 ≠ 5

instance {k : ℕ} (w : Fin (k + 1) → Vt) : Decidable (Ok w) := by unfold Ok Function.Injective; infer_instance

lemma ptw_absent {k : ℕ} {w : Fin (k + 1) → Vt} {m : Fin 6} (h : ∀ j, (w j).1 ≠ m) (p) :
    ptw w p m = 0 := by simp [ptw, h]

lemma qw_Gd {k : ℕ} {w : Fin (k + 1) → Vt} (h : Ok w) : Gd (qw w) := by
  constructor
  · have c : Continuous fun t : StdSimp k => (Os w h.1 t : Oc) := (Os w h.1).continuous
    have g : ∀ i j : Fin 6, i ≠ 0 → j ≠ 0 → Continuous fun t : StdSimp k => gO i j (ptw w t) :=
      fun i j hi hj => (continuous_gO hi hj).comp c
    have g13 := g 1 3 (by decide) (by decide)
    have g23 := g 2 3 (by decide) (by decide)
    have g11 := g 1 1 (by decide) (by decide)
    have g22 := g 2 2 (by decide) (by decide)
    have cs : Continuous fun t : StdSimp k => sO (ptw w t) := continuous_sO.comp c
    have c0 : Continuous fun t : StdSimp k => ptw w t 0 := (continuous_apply 0).comp (continuous_ptw w)
    refine continuous_pi fun i => ?_
    fin_cases i
    · exact c0
    · exact continuous_const.mul g13
    · exact continuous_const.mul g23
    · exact cs.neg.add (continuous_const.mul (g11.add g22))
  · intro t
    have h4 := ptw_absent (fun j => (h.2 j).1) t
    have h5 := ptw_absent (fun j => (h.2 j).2) t
    have hm : xO (ptw w t) 0 * conj (xO (ptw w t) 0) + xO (ptw w t) 1 * conj (xO (ptw w t) 1) +
        xO (ptw w t) 2 * conj (xO (ptw w t) 2) = 1 := (xv_mem (Os w h.1 t)).1
    have e1 : xO (ptw w t) 1 = 0 := by
      simp only [xO, gO, h4, h5]; apply Complex.ext <;> simp
    rw [e1, normC' (xO (ptw w t) 0), normC' (xO (ptw w t) 2), zero_mul, add_zero, ← Complex.ofReal_add] at hm
    have hm' : (ptw w t 0 ^ 2 + (-sO (ptw w t) + 2 * (gO 1 1 (ptw w t) + gO 2 2 (ptw w t))) ^ 2) +
        ((2 * gO 2 3 (ptw w t)) ^ 2 + (2 * gO 1 3 (ptw w t)) ^ 2) = 1 :=
      Complex.ofReal_injective (hm.trans Complex.ofReal_one.symm)
    change ∑ i : Fin 4, qO (ptw w t) i ^ 2 = 1
    rw [Fin.sum_univ_four]
    change ptw w t 0 ^ 2 + (-2 * gO 1 3 (ptw w t)) ^ 2 + (-2 * gO 2 3 (ptw w t)) ^ 2 +
      (-sO (ptw w t) + 2 * (gO 1 1 (ptw w t) + gO 2 2 (ptw w t))) ^ 2 = 1
    linear_combination hm'

/-- On the first four axes the map to `V2` factors through the fibre. -/
lemma iV2_qw {k : ℕ} {w : Fin (k + 1) → Vt} (h : Ok w) :
    iV2.comp (mks (qw w) (qw_Gd h)) = Ps.comp (Os w h.1) := by
  ext1 t
  have h4 := ptw_absent (fun j => (h.2 j).1) t
  have h5 := ptw_absent (fun j => (h.2 j).2) t
  refine Subtype.ext (Prod.ext ?_ ?_)
  · funext i
    fin_cases i
    · change ca _ = xO (ptw w t) 0
      apply Complex.ext <;> simp [ca, mks, qw, qO, xO]
    · change (0 : ℂ) = xO (ptw w t) 1
      simp only [xO, gO, h4, h5]; apply Complex.ext <;> simp
    · change -cb _ = xO (ptw w t) 2
      apply Complex.ext <;> simp [cb, mks, qw, qO, xO]
  · funext i
    fin_cases i
    · change (0 : ℂ) = vO (ptw w t) 0
      simp only [vO, gO, h4, h5]; apply Complex.ext <;> simp
    · change (1 : ℂ) = vO (ptw w t) 1
      simp only [vO, gO, h4, h5]; apply Complex.ext <;> simp
    · change (0 : ℂ) = vO (ptw w t) 2
      simp only [vO, gO, h4, h5]; apply Complex.ext <;> simp

lemma vs_iV2 {k : ℕ} {w : Fin (k + 1) → Vt} (h : Ok w) (z : Co F2 k V2) :
    vs (pb iV2 z) (qw w) = vl z w := by
  rw [vs, dif_pos (qw_Gd h), vl, dif_pos h.1, pb_apply, iV2_qw h]

lemma qw_op {k l : ℕ} (w : Fin (l + 1) → Vt) (f : Fin (k + 1) → Fin (l + 1)) :
    (fun t => qw w (op f t)) = qw (w ∘ f) := by
  funext t; exact congrArg qO (ptw_map w f t)

end Coh
end

/-! ## Part G4 -/

noncomputable section
namespace Coh
open MO416713.SingChain MO416713.MayerVietoris

lemma gO_fl {k : ℕ} (w : Fin (k + 1) → Vt) (p : Fin (k + 1) → ℝ) {i j : Fin 6} (hi : i ≠ 0) (hj : j ≠ 0) :
    gO i j (ptw (fun j => fl (w j)) p) = gO i j (ptw w p) := by
  have e0 : ptw (fun j => fl (w j)) p 0 = ptw w p 0 := by rw [ptw_fl, if_pos rfl]
  have e : ∀ m, m ≠ 0 → ptw (fun j => fl (w j)) p m = -ptw w p m := fun m hm => by
    rw [ptw_fl, if_neg hm]
  unfold gO nO sO
  rw [e0, e i hi, e j hj, e 1 (by decide), e 2 (by decide), e 3 (by decide), e 4 (by decide),
    e 5 (by decide)]
  simp only [neg_mul_neg, neg_sq]

lemma qw_fl {k : ℕ} (w : Fin (k + 1) → Vt) : qw (fun j => fl (w j)) = qw w := by
  funext t
  have e0 : ptw (fun j => fl (w j)) t 0 = ptw w t 0 := by rw [ptw_fl, if_pos rfl]
  have es : sO (ptw (fun j => fl (w j)) t) = sO (ptw w t) := by unfold sO; rw [e0]
  unfold qw qO
  rw [es, e0, gO_fl w t (by decide) (by decide), gO_fl w t (by decide) (by decide),
    gO_fl w t (by decide) (by decide), gO_fl w t (by decide) (by decide)]

/-! Faces of explicit simplices. -/
section faces
variable {A : Type} (a b c d e f : A)
lemma fc1_0 : ![a, b] ∘ (0 : Fin 2).succAbove = ![b] := by funext i; fin_cases i; rfl
lemma fc1_1 : ![a, b] ∘ (1 : Fin 2).succAbove = ![a] := by funext i; fin_cases i; rfl
lemma fc2_0 : ![a, b, c] ∘ (0 : Fin 3).succAbove = ![b, c] := by funext i; fin_cases i <;> rfl
lemma fc2_1 : ![a, b, c] ∘ (1 : Fin 3).succAbove = ![a, c] := by funext i; fin_cases i <;> rfl
lemma fc2_2 : ![a, b, c] ∘ (2 : Fin 3).succAbove = ![a, b] := by funext i; fin_cases i <;> rfl
lemma fc3_0 : ![a, b, c, d] ∘ (0 : Fin 4).succAbove = ![b, c, d] := by funext i; fin_cases i <;> rfl
lemma fc3_1 : ![a, b, c, d] ∘ (1 : Fin 4).succAbove = ![a, c, d] := by funext i; fin_cases i <;> rfl
lemma fc3_2 : ![a, b, c, d] ∘ (2 : Fin 4).succAbove = ![a, b, d] := by funext i; fin_cases i <;> rfl
lemma fc3_3 : ![a, b, c, d] ∘ (3 : Fin 4).succAbove = ![a, b, c] := by funext i; fin_cases i <;> rfl
lemma fc4_0 : ![a, b, c, d, e] ∘ (0 : Fin 5).succAbove = ![b, c, d, e] := by funext i; fin_cases i <;> rfl
lemma fc4_1 : ![a, b, c, d, e] ∘ (1 : Fin 5).succAbove = ![a, c, d, e] := by funext i; fin_cases i <;> rfl
lemma fc4_2 : ![a, b, c, d, e] ∘ (2 : Fin 5).succAbove = ![a, b, d, e] := by funext i; fin_cases i <;> rfl
lemma fc4_3 : ![a, b, c, d, e] ∘ (3 : Fin 5).succAbove = ![a, b, c, e] := by funext i; fin_cases i <;> rfl
lemma fc4_4 : ![a, b, c, d, e] ∘ (4 : Fin 5).succAbove = ![a, b, c, d] := by funext i; fin_cases i <;> rfl
lemma fc5_0 : ![a, b, c, d, e, f] ∘ (0 : Fin 6).succAbove = ![b, c, d, e, f] := by funext i; fin_cases i <;> rfl
lemma fc5_1 : ![a, b, c, d, e, f] ∘ (1 : Fin 6).succAbove = ![a, c, d, e, f] := by funext i; fin_cases i <;> rfl
lemma fc5_2 : ![a, b, c, d, e, f] ∘ (2 : Fin 6).succAbove = ![a, b, d, e, f] := by funext i; fin_cases i <;> rfl
lemma fc5_3 : ![a, b, c, d, e, f] ∘ (3 : Fin 6).succAbove = ![a, b, c, e, f] := by funext i; fin_cases i <;> rfl
lemma fc5_4 : ![a, b, c, d, e, f] ∘ (4 : Fin 6).succAbove = ![a, b, c, d, f] := by funext i; fin_cases i <;> rfl
lemma fc5_5 : ![a, b, c, d, e, f] ∘ (5 : Fin 6).succAbove = ![a, b, c, d, e] := by funext i; fin_cases i <;> rfl
end faces

lemma fl_vec3 (a b c : Vt) : (fun j => fl (![a, b, c] j)) = ![fl a, fl b, fl c] := by
  funext i; fin_cases i <;> rfl
lemma fl_vec4 (a b c d : Vt) : (fun j => fl (![a, b, c, d] j)) = ![fl a, fl b, fl c, fl d] := by
  funext i; fin_cases i <;> rfl
lemma fl_vec5 (a b c d e : Vt) :
    (fun j => fl (![a, b, c, d, e] j)) = ![fl a, fl b, fl c, fl d, fl e] := by
  funext i; fin_cases i <;> rfl

lemma gO_nn {i j : Fin 6} {P : Fin 6 → ℝ} (h : 0 ≤ P i * P j) : 0 ≤ gO i j P :=
  mul_nonneg (sO_nonneg P) (div_nonneg h (nO_nonneg P))
lemma gO_np {i j : Fin 6} {P : Fin 6 → ℝ} (h : P i * P j ≤ 0) : gO i j P ≤ 0 :=
  mul_nonpos_of_nonneg_of_nonpos (sO_nonneg P) (div_nonpos_of_nonpos_of_nonneg h (nO_nonneg P))
lemma gO_l {i j : Fin 6} {P : Fin 6 → ℝ} (h : P i = 0) : gO i j P = 0 := by simp [gO, h]
lemma gO_r {i j : Fin 6} {P : Fin 6 → ℝ} (h : P j = 0) : gO i j P = 0 := by simp [gO, h]

lemma f2_two (x : F2) : x + x = 0 := by
  have h2 : (2 : F2) = 0 := by decide
  linear_combination x * h2

/-- There is a class on the three-sphere that is nonzero on the explicit cycle. -/
theorem det3 : ∃ x : Co F2 3 (Sph 3), d 3 x = 0 ∧
    (∑ e0 : Bool, ∑ e2 : Bool, ∑ e3 : Bool,
      vs x (qw ![(0, e0), (1, true), (2, e2), (3, e3)])) = 1 := by
  obtain ⟨c0, h0, h0p, h0n⟩ := level0
  obtain ⟨x1, e1, h1, a1, b1, t1⟩ := level h0
  obtain ⟨x2, e2, h2, a2, b2, t2⟩ := level h1
  obtain ⟨x3, e3, h3, a3, b3, t3⟩ := level h2
  refine ⟨x3, h3, ?_⟩
  have pos : ∀ {k : ℕ} (t : StdSimp k) (j), (0 : ℝ) ≤ t j := fun t j => t.2.1 j
  -- level three
  have L3n : ∀ ε2 ε3, vs x3 (qw ![(0, false), (1, true), (2, ε2), (3, ε3)]) = 0 := by
    intro ε2 ε3
    refine a3 _ (qw_Gd (by revert ε2 ε3; decide)) fun t => ?_
    have := pos t 0
    simp [qw, qO, ptw, Fin.sum_univ_succ, sg]
    linarith
  have L3p : ∀ ε2 ε3, vs x3 (qw ![(0, true), (1, true), (2, ε2), (3, ε3)]) =
      vs e3 (qw ![(1, true), (2, ε2), (3, ε3)]) + vs e3 (qw ![(0, true), (2, ε2), (3, ε3)]) +
      vs e3 (qw ![(0, true), (1, true), (3, ε3)]) + vs e3 (qw ![(0, true), (1, true), (2, ε2)]) := by
    intro ε2 ε3
    rw [b3 _ (qw_Gd (by revert ε2 ε3; decide)) fun t => ?_]
    · simp only [qw_op]
      rw [Fin.sum_univ_four, fc3_0, fc3_1, fc3_2, fc3_3]
    · have := pos t 0
      simp [qw, qO, ptw, Fin.sum_univ_succ, sg]
      linarith
  have S3a : vs e3 (qw ![(0, true), (2, false), (3, false)]) =
      vs e3 (qw ![(0, true), (2, true), (3, true)]) := by
    rw [← qw_fl ![(0, true), (2, true), (3, true)], fl_vec3]; rfl
  have S3b : vs e3 (qw ![(0, true), (2, false), (3, true)]) =
      vs e3 (qw ![(0, true), (2, true), (3, false)]) := by
    rw [← qw_fl ![(0, true), (2, true), (3, false)], fl_vec3]; rfl
  have T3 : ∀ ε2 ε3, vs e3 (qw ![(1, true), (2, ε2), (3, ε3)]) =
      vs x2 (fun t => Fin.tail (qw ![(1, true), (2, ε2), (3, ε3)] t)) := by
    intro ε2 ε3
    refine t3 _ (qw_Gd (by revert ε2 ε3; decide)) fun t => ?_
    exact ptw_absent (by decide +revert) t
  -- level two
  have G2 : ∀ ε2 ε3, Gd fun t => Fin.tail (qw ![(1, true), (2, ε2), (3, ε3)] t) := fun ε2 ε3 =>
    (qw_Gd (by revert ε2 ε3; decide)).tail fun t => ptw_absent (by decide +revert) t
  have L2n : ∀ ε2, vs x2 (fun t => Fin.tail (qw ![(1, true), (2, ε2), (3, true)] t)) = 0 := by
    intro ε2
    refine a2 _ (G2 _ _) fun t => ?_
    change -2 * gO 1 3 _ < 1
    have := gO_nn (i := 1) (j := 3) (P := ptw ![(1, true), (2, ε2), (3, true)] t) (by
      have := mul_nonneg (pos t 0) (pos t 2)
      simpa [ptw, Fin.sum_univ_succ, sg] using this)
    linarith
  have L2p : ∀ ε2, vs x2 (fun t => Fin.tail (qw ![(1, true), (2, ε2), (3, false)] t)) =
      vs e2 (fun t => Fin.tail (qw ![(2, ε2), (3, false)] t)) +
      vs e2 (fun t => Fin.tail (qw ![(1, true), (3, false)] t)) +
      vs e2 (fun t => Fin.tail (qw ![(1, true), (2, ε2)] t)) := by
    intro ε2
    rw [b2 _ (G2 _ _) fun t => ?_]
    · have : ∀ (f : Fin 2 → Fin 3), (fun t => Fin.tail (qw ![(1, true), (2, ε2), (3, false)] (op f t))) =
          fun t => Fin.tail (qw (![(1, true), (2, ε2), (3, false)] ∘ f) t) := by
        intro f; funext t; exact congrArg Fin.tail (congrFun (qw_op _ f) t)
      simp only [this]
      rw [Fin.sum_univ_three, fc2_0, fc2_1, fc2_2]
    · change -1 < -2 * gO 1 3 _
      have := gO_np (i := 1) (j := 3) (P := ptw ![(1, true), (2, ε2), (3, false)] t) (by
        have := mul_nonneg (pos t 0) (pos t 2)
        simpa [ptw, Fin.sum_univ_succ, sg] using this)
      linarith
  have T2a : ∀ ε2, vs e2 (fun t => Fin.tail (qw ![(2, ε2), (3, false)] t)) =
      vs x1 (fun t => Fin.tail (Fin.tail (qw ![(2, ε2), (3, false)] t))) := by
    intro ε2
    refine t2 _ ((qw_Gd (by revert ε2; decide)).tail fun t => ptw_absent (by decide +revert) t) fun t => ?_
    change -2 * gO 1 3 _ = 0
    rw [gO_l (ptw_absent (by decide +revert) t), mul_zero]
  have T2b : ∀ ε2, vs e2 (fun t => Fin.tail (qw ![(1, true), (2, ε2)] t)) =
      vs x1 (fun t => Fin.tail (Fin.tail (qw ![(1, true), (2, ε2)] t))) := by
    intro ε2
    refine t2 _ ((qw_Gd (by revert ε2; decide)).tail fun t => ptw_absent (by decide +revert) t) fun t => ?_
    change -2 * gO 1 3 _ = 0
    rw [gO_r (ptw_absent (by decide +revert) t), mul_zero]
  -- level one
  have G1a : ∀ ε2, Gd fun t => Fin.tail (Fin.tail (qw ![(2, ε2), (3, false)] t)) := fun ε2 =>
    ((qw_Gd (by revert ε2; decide)).tail fun t => ptw_absent (by decide +revert) t).tail fun t => by
      change -2 * gO 1 3 _ = 0
      rw [gO_l (ptw_absent (by decide +revert) t), mul_zero]
  have G1b : ∀ ε2, Gd fun t => Fin.tail (Fin.tail (qw ![(1, true), (2, ε2)] t)) := fun ε2 =>
    ((qw_Gd (by revert ε2; decide)).tail fun t => ptw_absent (by decide +revert) t).tail fun t => by
      change -2 * gO 1 3 _ = 0
      rw [gO_r (ptw_absent (by decide +revert) t), mul_zero]
  have L1b : ∀ ε2, vs x1 (fun t => Fin.tail (Fin.tail (qw ![(1, true), (2, ε2)] t))) = 0 := by
    intro ε2
    refine a1 _ (G1b _) fun t => ?_
    change -2 * gO 2 3 _ < 1
    rw [gO_r (ptw_absent (by decide +revert) t)]; norm_num
  have L1n : vs x1 (fun t => Fin.tail (Fin.tail (qw ![(2, false), (3, false)] t))) = 0 := by
    refine a1 _ (G1a _) fun t => ?_
    change -2 * gO 2 3 _ < 1
    have := gO_nn (i := 2) (j := 3) (P := ptw ![(2, false), (3, false)] t) (by
      have := mul_nonneg (pos t 0) (pos t 1)
      simpa [ptw, Fin.sum_univ_succ, sg] using this)
    linarith
  have L1p : vs x1 (fun t => Fin.tail (Fin.tail (qw ![(2, true), (3, false)] t))) =
      vs e1 (fun t => Fin.tail (Fin.tail (qw ![(3, false)] t))) +
      vs e1 (fun t => Fin.tail (Fin.tail (qw ![(2, true)] t))) := by
    rw [b1 _ (G1a _) fun t => ?_]
    · have : ∀ (f : Fin 1 → Fin 2), (fun t => Fin.tail (Fin.tail (qw ![(2, true), (3, false)] (op f t)))) =
          fun t => Fin.tail (Fin.tail (qw (![(2, true), (3, false)] ∘ f) t)) := by
        intro f; funext t; exact congrArg (fun v => Fin.tail (Fin.tail v)) (congrFun (qw_op _ f) t)
      simp only [this]
      rw [Fin.sum_univ_two, fc1_0, fc1_1]
    · change -1 < -2 * gO 2 3 _
      have := gO_np (i := 2) (j := 3) (P := ptw ![(2, true), (3, false)] t) (by
        have := mul_nonneg (pos t 0) (pos t 1)
        simpa [ptw, Fin.sum_univ_succ, sg] using this)
      linarith
  have one0 : ∀ t : StdSimp 0, t 0 = 1 := fun t => by simpa using t.2.2
  have P1a : ∀ (v : Vt), Ok ![v] → v.1 = 3 ∨ v.1 = 2 →
      vs e1 (fun t => Fin.tail (Fin.tail (qw ![v] t))) =
      vs c0 (fun t => Fin.tail (Fin.tail (Fin.tail (qw ![v] t)))) := by
    intro v hv hv'
    have k0 : ∀ j, (![v] j).1 ≠ 0 := by intro j; fin_cases j; rcases hv' with h | h <;> simp [h]
    have k1 : ∀ j, (![v] j).1 ≠ 1 := by intro j; fin_cases j; rcases hv' with h | h <;> simp [h]
    refine t1 _ (((qw_Gd hv).tail fun t => ptw_absent k0 t).tail fun t => ?_) fun t => ?_
    · change -2 * gO 1 3 _ = 0
      rw [gO_l (ptw_absent k1 t), mul_zero]
    · change -2 * gO 2 3 _ = 0
      rcases hv' with h | h
      · rw [gO_l (ptw_absent (by intro j; fin_cases j; simp [h]) t), mul_zero]
      · rw [gO_r (ptw_absent (by intro j; fin_cases j; simp [h]) t), mul_zero]
  have V3 : vs c0 (fun t => Fin.tail (Fin.tail (Fin.tail (qw ![(3, false)] t)))) = 1 := by
    rw [← h0n]; congr 1; funext t i
    fin_cases i
    change -sO _ + 2 * (gO 1 1 _ + gO 2 2 _) = -1
    simp [sO, gO, ptw]
  have V2' : vs c0 (fun t => Fin.tail (Fin.tail (Fin.tail (qw ![(2, true)] t)))) = 0 := by
    rw [← h0p]; congr 1; funext t i
    fin_cases i
    change -sO _ + 2 * (gO 1 1 _ + gO 2 2 _) = 1
    simp [sO, gO, nO, ptw, sg, one0]; norm_num
  simp only [Fintype.sum_bool, L3n, L3p, T3, L2n, L2p, S3a, S3b, T2a, T2b, L1b, L1n, L1p,
    P1a (3, false) (by decide) (Or.inl rfl), P1a (2, true) (by decide) (Or.inr rfl), V3, V2']
  have h2 : (2 : F2) = 0 := by decide
  generalize vs e3 (qw ![(0, true), (2, true), (3, true)]) = y1
  generalize vs e3 (qw ![(0, true), (2, true), (3, false)]) = y2
  generalize vs e3 (qw ![(0, true), (1, true), (3, true)]) = y3
  generalize vs e3 (qw ![(0, true), (1, true), (3, false)]) = y4
  generalize vs e3 (qw ![(0, true), (1, true), (2, true)]) = y5
  generalize vs e3 (qw ![(0, true), (1, true), (2, false)]) = y6
  generalize vs e2 (fun t => Fin.tail (qw ![(1, true), (3, false)] t)) = y7
  linear_combination (y1 + y2 + y3 + y4 + y5 + y6 + y7) * h2

end Coh
end

/-! ## Part G5 -/

noncomputable section
namespace Coh
open MO416713.SingChain MO416713.MayerVietoris

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- Value of a 3-cochain on the face with the given vertices. -/
def Yy {k : ℕ} (z : Co F2 3 X) (σ : Sing k X) (a b c e : Fin (k + 1)) : F2 := z (σ.comp (op ![a, b, c, e]))

/-- The cochain `z ∪₁ z`, representing `Sq²`. -/
def sqC (z : Co F2 3 X) : Co F2 5 X := fun σ =>
  Yy z σ 0 3 4 5 * Yy z σ 0 1 2 3 + Yy z σ 0 1 4 5 * Yy z σ 1 2 3 4 + Yy z σ 0 1 2 5 * Yy z σ 2 3 4 5

lemma sqC_pb (f : C(X, Y)) (z : Co F2 3 Y) : sqC (pb f z) = pb f (sqC z) := rfl

lemma comp4 {A B : Type} (f : A → B) (a b c e : A) : f ∘ ![a, b, c, e] = ![f a, f b, f c, f e] := by
  funext i; fin_cases i <;> rfl

lemma Yy_face {k : ℕ} (z : Co F2 3 X) (σ : Sing (k + 1) X) (i : Fin (k + 2)) (a b c e : Fin (k + 1)) :
    Yy z (singFace i σ) a b c e =
      Yy z σ (i.succAbove a) (i.succAbove b) (i.succAbove c) (i.succAbove e) := by
  unfold Yy
  rw [singFace_eq, ContinuousMap.comp_assoc, op_comp, comp4]

lemma Yy_rel {k : ℕ} {z : Co F2 3 X} (hz : d 3 z = 0) (σ : Sing k X) (a b c e f : Fin (k + 1)) :
    Yy z σ b c e f + Yy z σ a c e f + Yy z σ a b e f + Yy z σ a b c f + Yy z σ a b c e = 0 := by
  have h := congrFun hz (σ.comp (op ![a, b, c, e, f]))
  rw [d_apply] at h
  simp only [f2_neg, one_mul, singFace_eq, ContinuousMap.comp_assoc, op_comp] at h
  rw [Fin.sum_univ_five, fc4_0, fc4_1, fc4_2, fc4_3, fc4_4] at h
  exact h

lemma sqC_Z {z : Co F2 3 X} (hz : d 3 z = 0) : d 5 (sqC z) = 0 := by
  funext σ
  rw [d_apply]
  simp only [f2_neg, one_mul, sqC, Yy_face]
  rw [Fin.sum_univ_seven]
  exact sq_poly (Yy z σ) fun a b c e f _ _ _ _ => Yy_rel hz σ a b c e f

/-- On a coboundary-free space `Sq²` of a pulled back class bounds. -/
lemma sq_bounds (h5 : ∀ a : H F2 5 Y, a = 0) (g : C(X, Y)) {z : Co F2 3 Y} (hz : d 3 z = 0) :
    ∃ b : Co F2 4 X, sqC (pb g z) = d 4 b := by
  have h := h5 (cls (sqC z) (sqC_Z hz))
  rw [cls_eq_zero] at h
  obtain ⟨b, hb⟩ := h
  exact ⟨pb g b, by rw [sqC_pb, ← hb]; rfl⟩

lemma vl_sq (z : Co F2 3 V2) (w : Fin 6 → Vt) (h : Function.Injective fun j => (w j).1) :
    sqC z (Ps.comp (Os w h)) = sqZ (fun a b c e => vl z ![a, b, c, e]) (w 0) (w 1) (w 2) (w 3) (w 4) (w 5) := by
  have key : ∀ a b c e : Fin 6, Function.Injective ![a, b, c, e] →
      Yy z (Ps.comp (Os w h)) a b c e = vl z ![w a, w b, w c, w e] := by
    intro a b c e hi
    have h2 : Function.Injective fun j => (![w a, w b, w c, w e] j).1 := by
      rw [← comp4]; exact inj_comp h hi
    rw [vl, dif_pos h2]
    unfold Yy
    rw [ContinuousMap.comp_assoc, Os_op w h _ hi]
    congr 2
  unfold sqC sqZ
  rw [key _ _ _ _ (by decide), key _ _ _ _ (by decide), key _ _ _ _ (by decide),
    key _ _ _ _ (by decide), key _ _ _ _ (by decide), key _ _ _ _ (by decide)]

lemma vl_fl4 (z : Co F2 3 V2) (a b c e : Vt) :
    vl z ![fl a, fl b, fl c, fl e] = vl z ![a, b, c, e] := by rw [← fl_vec4, vl_fl]
lemma vl_fl5 (z : Co F2 4 V2) (a b c e f : Vt) :
    vl z ![fl a, fl b, fl c, fl e, fl f] = vl z ![a, b, c, e, f] := by rw [← fl_vec5, vl_fl]

/-- The class of a cocycle whose square bounds vanishes on the three-cycle. -/
lemma S_zero {χ : Co F2 3 V2} (hχ : d 3 χ = 0) {b : Co F2 4 V2} (hb : sqC χ = d 4 b) :
    ∑ e0 : Bool, ∑ e2 : Bool, ∑ e3 : Bool, vl χ ![(0, e0), (1, true), (2, e2), (3, e3)] = 0 := by
  rw [← K_id (fun a b c e => vl χ ![a, b, c, e]) (vl_fl4 χ) ?_]
  · rw [← T_cycle (fun a a' c e f => vl b ![a, a', c, e, f]) (vl_fl5 b)]
    refine Finset.sum_congr rfl fun e0 _ => Finset.sum_congr rfl fun e2 _ =>
      Finset.sum_congr rfl fun e3 _ => Finset.sum_congr rfl fun e4 _ => Finset.sum_congr rfl fun e5 _ => ?_
    have hi : Function.Injective fun j =>
        ((![(0, e0), (1, true), (2, e2), (3, e3), (4, e4), (5, e5)] : Fin 6 → Vt) j).1 := by
      intro i j; fin_cases i <;> fin_cases j <;> simp
    have h1 := vl_sq χ _ hi
    rw [hb, vl_d, Fin.sum_univ_six, fc5_0, fc5_1, fc5_2, fc5_3, fc5_4, fc5_5] at h1
    exact h1.symm
  · intro a b c e f h1 h2 h3 h4
    have hm : StrictMono fun j => ((![a, b, c, e, f] : Fin 5 → Vt) j).1 := by
      rw [Fin.strictMono_iff_lt_succ]
      intro i; fin_cases i
      · exact h1
      · exact h2
      · exact h3
      · exact h4
    have h := vl_d χ _ hm.injective
    rw [hχ, Fin.sum_univ_five, fc4_0, fc4_1, fc4_2, fc4_3, fc4_4] at h
    exact h.symm

lemma vs_add {k n : ℕ} (z z' : Co F2 k (Sph n)) (g) : vs (z + z') g = vs z g + vs z' g := by
  unfold vs; split_ifs <;> simp
lemma vs_smul {k n : ℕ} (r : F2) (z : Co F2 k (Sph n)) (g) : vs (r • z) g = r * vs z g := by
  unfold vs; split_ifs <;> simp

lemma vs_d {k n : ℕ} (u : Co F2 k (Sph n)) {g : StdSimp (k + 1) → Fin (n + 1) → ℝ} (hg : Gd g) :
    vs (d k u) g = ∑ i : Fin (k + 2), vs u fun t => g (op i.succAbove t) := by
  rw [vs, dif_pos hg, d_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [f2_neg, one_mul, vs, dif_pos (hg.op _)]; rfl

/-- `SU(3)` is not homeomorphic to `S^5 × S^3`. -/
theorem not_homeo : IsEmpty (V2 ≃ₜ Sph 5 × Sph 3) := by
  refine ⟨fun h => ?_⟩
  obtain ⟨-, ⟨s, hs⟩, fz⟩ := sph3 (R := F2)
  obtain ⟨x, y, -, hx⟩ := ext35_V2 hs
  obtain ⟨y', hp⟩ := ext35_prod hs
  have hg := hp.g3.of_bij (hm_homeo_bij h)
  rw [← hm_comp] at hg
  obtain ⟨r, hr⟩ := (gen_iff.1 hg).2 x
  obtain ⟨z, hz, rfl⟩ := cls_surj s
  let g : C(V2, Sph 3) := (prF (Sph 5) (Sph 3)).comp (h : C(V2, Sph 5 × Sph 3))
  obtain ⟨b, hb⟩ := sq_bounds (fz 5 (by norm_num) (by norm_num)) g hz
  have h0 := S_zero (pb_Z g hz) hb
  obtain ⟨w, hw, hw1⟩ := det3
  obtain ⟨ρ, hρ⟩ := (gen_iff.1 hs).2 (cls w hw)
  rw [← hx, hr] at hρ
  change cls w hw = ρ • hm iV2 (r • hm g (cls z hz)) at hρ
  rw [hm_cls, cls_smul, hm_cls, cls_smul, cls_eq] at hρ
  obtain ⟨u, hu⟩ := hρ
  have e1 : w = ρ • (r • pb iV2 (pb g z)) + d 2 u := by
    rw [hu]
    have : pb iV2 (r • pb g z) = r • pb iV2 (pb g z) := map_smul _ _ _
    rw [this]; abel
  have hok : ∀ e0 e2 e3 : Bool, Ok ![(0, e0), (1, true), (2, e2), (3, e3)] := by decide
  have e2 : (∑ e0 : Bool, ∑ e2 : Bool, ∑ e3 : Bool,
      vs (d 2 u) (qw ![(0, e0), (1, true), (2, e2), (3, e3)])) = 0 := by
    rw [← S_cycle (fun a b c => vs u (qw ![a, b, c])) (fun a b c => by rw [← fl_vec3, qw_fl])]
    refine Finset.sum_congr rfl fun e0 _ => Finset.sum_congr rfl fun e2 _ =>
      Finset.sum_congr rfl fun e3 _ => ?_
    rw [vs_d u (qw_Gd (hok e0 e2 e3))]
    simp only [qw_op]
    rw [Fin.sum_univ_four, fc3_0, fc3_1, fc3_2, fc3_3]
  rw [e1] at hw1
  simp only [vs_add, vs_smul, Finset.sum_add_distrib, e2, add_zero, vs_iV2 (hok _ _ _),
    ← Finset.mul_sum] at hw1
  rw [h0] at hw1
  simp at hw1

end Coh
end

/-! ## Part B2 -/

noncomputable section
namespace Coh
open MO416713.SingChain MO416713.MayerVietoris CategoryTheory Opposite Simplicial
open OMA.S_mo_363037

universe u v
variable {X : Type u} [TopologicalSpace X] {X₀ : Type} [TopologicalSpace X₀] (h : X ≃ₜ X₀)

/-- Singular simplices of `X`, seen in the homeomorphic space `X₀`. -/
def sE (n : ℕ) : SingularSSet X _⦋n⦌ ≃ Sing n X₀ :=
  (show SingularSSet X _⦋n⦌ ≃ C(StdSimp n, X) from
    TopCat.toSSetObjEquiv (TopCat.of X) (Opposite.op ⦋n⦌)).trans
    { toFun := fun σ => (h : C(X, X₀)).comp σ
      invFun := fun σ => (h.symm : C(X₀, X)).comp σ
      left_inv := fun σ => by ext1 t; exact h.symm_apply_apply _
      right_inv := fun σ => by ext1 t; exact h.apply_symm_apply _ }

lemma sE_map {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) (g : Fin (m + 1) → Fin (n + 1)) (hg : ∀ i, f.toOrderHom i = g i)
    (σ : SingularSSet X _⦋n⦌) :
    sE h m ((SingularSSet X).map f.op σ) = (sE h n σ).comp (Coh.op g) := by
  obtain rfl : (fun i => f.toOrderHom i) = g := funext hg
  ext1 t
  rfl

lemma sE_δ {n : ℕ} (i : Fin (n + 2)) (σ : SingularSSet X _⦋n + 1⦌) :
    sE h n ((SingularSSet X).δ i σ) = singFace i (sE h (n + 1) σ) :=
  sE_map h (SimplexCategory.δ i) i.succAbove (fun _ => rfl) σ

/-- Cochains correspond. -/
def cE (n : ℕ) : Cochain (SingularSSet X) n ≃+ Co ℤ n X₀ where
  toFun φ σ := φ ((sE h n).symm σ)
  invFun φ σ := φ (sE h n σ)
  left_inv φ := by funext σ; simp
  right_inv φ := by funext σ; simp
  map_add' φ ψ := rfl

lemma cE_d {n : ℕ} (φ : Cochain (SingularSSet X) n) :
    cE h (n + 1) (coboundary _ n φ) = d n (cE h n φ) := by
  funext σ
  obtain ⟨τ, rfl⟩ := (sE h (n + 1)).surjective σ
  rw [d_apply]
  change ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) *
      φ ((SingularSSet X).δ i ((sE h (n + 1)).symm (sE h (n + 1) τ))) =
    ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) * φ ((sE h n).symm (singFace i (sE h (n + 1) τ)))
  rw [Equiv.symm_apply_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← sE_δ, Equiv.symm_apply_apply]

lemma cE_cup {p q : ℕ} (φ : Cochain (SingularSSet X) p) (ψ : Cochain (SingularSSet X) q) :
    cE h (p + q) (cochainCup φ ψ) = cup rfl (cE h p φ) (cE h q ψ) := by
  funext σ
  obtain ⟨τ, rfl⟩ := (sE h (p + q)).surjective σ
  change φ _ * ψ _ = φ ((sE h p).symm ((sE h (p + q) τ).comp (Coh.op (frontMap rfl)))) *
    ψ ((sE h q).symm ((sE h (p + q) τ).comp (Coh.op (backMap rfl))))
  rw [Equiv.symm_apply_apply,
    ← sE_map h (SimplexCategory.subinterval (n := p + q) 0 p (by omega)) (frontMap rfl) (fun i => rfl),
    ← sE_map h (SimplexCategory.subinterval (n := p + q) p q le_rfl) (backMap rfl)
      (fun i => Fin.ext (Nat.add_comm _ _)), Equiv.symm_apply_apply, Equiv.symm_apply_apply]

lemma cE_Z {n : ℕ} (φ : Cochain (SingularSSet X) n) :
    φ ∈ cocycles (SingularSSet X) n ↔ d n (cE h n φ) = 0 := by
  rw [← cE_d, cocycles, AddMonoidHom.mem_ker]
  exact ((cE h (n + 1)).map_eq_zero_iff).symm

lemma cE_B {n : ℕ} (φ : Cochain (SingularSSet X) n) :
    φ ∈ coboundaries (SingularSSet X) n ↔ cE h n φ ∈ B ℤ X₀ n := by
  cases n with
  | zero =>
    change φ ∈ (⊥ : AddSubgroup _) ↔ cE h 0 φ ∈ (⊥ : Submodule ℤ _)
    rw [AddSubgroup.mem_bot, Submodule.mem_bot]
    exact ((cE h 0).map_eq_zero_iff).symm
  | succ n =>
    constructor
    · rintro ⟨ψ, rfl⟩
      exact ⟨cE h n ψ, (cE_d h ψ).symm⟩
    · rintro ⟨ψ, hψ⟩
      refine ⟨(cE h n).symm ψ, (cE h (n + 1)).injective ?_⟩
      rw [cE_d, AddEquiv.apply_symm_apply]; exact hψ

/-- The map on cocycles followed by the class. -/
def zE (n : ℕ) : cocycles (SingularSSet X) n →+ H ℤ n X₀ where
  toFun φ := cls (cE h n φ.1) ((cE_Z h φ.1).1 φ.2)
  map_zero' := (cls_eq_zero _).2 (by
    change cE h n 0 ∈ _
    rw [map_zero]; exact Submodule.zero_mem _)
  map_add' φ ψ := by
    refine Eq.trans (cls_congr (map_add (cE h n) φ.1 ψ.1) _) (cls_add _ _).symm

/-- The cohomology groups of the statement are the ones used here. -/
def hE (n : ℕ) : CohomologyGroup (SingularSSet X) n ≃+ H ℤ n X₀ :=
  (QuotientAddGroup.quotientAddEquivOfEq (by
    ext φ
    rw [AddSubgroup.mem_addSubgroupOf, AddMonoidHom.mem_ker, cE_B h]
    exact (cls_eq_zero _).symm)).trans
  (QuotientAddGroup.quotientKerEquivOfSurjective (zE h n) (fun a => by
    obtain ⟨φ, hφ, rfl⟩ := cls_surj a
    refine ⟨⟨(cE h n).symm φ, (cE_Z h _).2 (by rw [AddEquiv.apply_symm_apply]; exact hφ)⟩, ?_⟩
    exact cls_congr ((cE h n).apply_symm_apply φ) _))

lemma hE_mk {n : ℕ} (φ : cocycles (SingularSSet X) n) :
    hE h n (QuotientAddGroup.mk φ) = cls (cE h n φ.1) ((cE_Z h φ.1).1 φ.2) := rfl

variable {Y : Type v} [TopologicalSpace Y] {Y₀ : Type} [TopologicalSpace Y₀] (h' : Y ≃ₜ Y₀)

include h h' in
/-- The ring isomorphism in the form of the statement. -/
theorem iso_of_ext35 {x : H ℤ 3 X₀} {y : H ℤ 5 X₀} {x' : H ℤ 3 Y₀} {y' : H ℤ 5 Y₀}
    (hx : Ext35 ℤ X₀ x y) (hy : Ext35 ℤ Y₀ x' y') : HasIsomorphicCohomologyRing X Y := by
  obtain ⟨e, e0, em⟩ := ringiso hx hy
  refine ⟨fun n => (hE h n).trans ((e n).toAddEquiv.trans (hE h' n).symm), ?_, ?_⟩
  · intro a a' ha ha'
    change (hE h' 0).symm (e 0 (hE h 0 (QuotientAddGroup.mk a))) = _
    rw [AddEquiv.symm_apply_eq, hE_mk, hE_mk]
    have h1 : cls (cE h 0 a.1) ((cE_Z h a.1).1 a.2) = one := cls_congr (by rw [ha]; rfl) _
    have h2 : cls (cE h' 0 a'.1) ((cE_Z h' a'.1).1 a'.2) = one := cls_congr (by rw [ha']; rfl) _
    rw [h1, h2, e0]
  · intro p q a b c a' b' c' hc hc' ha hb
    change (hE h' p).symm (e p (hE h p (QuotientAddGroup.mk a))) = _ at ha
    change (hE h' q).symm (e q (hE h q (QuotientAddGroup.mk b))) = _ at hb
    change (hE h' (p + q)).symm (e (p + q) (hE h (p + q) (QuotientAddGroup.mk c))) = _
    rw [AddEquiv.symm_apply_eq] at ha hb ⊢
    rw [hE_mk, hE_mk] at ha hb ⊢
    have h1 : cls (cE h (p + q) c.1) ((cE_Z h c.1).1 c.2) =
        hcup rfl (cls (cE h p a.1) ((cE_Z h a.1).1 a.2)) (cls (cE h q b.1) ((cE_Z h b.1).1 b.2)) := by
      rw [hcup_cls]; exact cls_congr (by rw [hc, cE_cup]) _
    have h2 : cls (cE h' (p + q) c'.1) ((cE_Z h' c'.1).1 c'.2) =
        hcup rfl (cls (cE h' p a'.1) ((cE_Z h' a'.1).1 a'.2))
          (cls (cE h' q b'.1) ((cE_Z h' b'.1).1 b'.2)) := by
      rw [hcup_cls]; exact cls_congr (by rw [hc', cE_cup]) _
    rw [h1, h2, em, ha, hb]

end Coh
end

/-! ## Part D1 -/

/-! Extrinsically symmetric homogeneous submanifolds of a Euclidean space, in arbitrary universes. -/
noncomputable section
namespace Emb
open Set Manifold Bundle
open scoped ContDiff Topology Manifold

universe u v w

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type v} [TopologicalSpace H]
  {M : Type w} [TopologicalSpace M]

/-- A homogeneous embedded submanifold given by one ambient-smooth chart at a base point `e`,
ambient isometries `A` moving `e` to every point, and an ambient reflection at `e`. -/
structure Dat (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (M : Type w) [TopologicalSpace M] where
  j : M → V
  emb : Topology.IsEmbedding j
  e : M
  W : Set V
  Wo : IsOpen W
  T : Set E
  To : IsOpen T
  Φ : V → E
  Ψ : E → V
  hΦ : ContDiffOn ℝ ∞ Φ W
  hΨ : ContDiffOn ℝ ∞ Ψ T
  eW : j e ∈ W
  Ψr : ∀ y ∈ T, Ψ y ∈ range j ∧ Ψ y ∈ W ∧ Φ (Ψ y) = y
  Φr : ∀ x, j x ∈ W → Φ (j x) ∈ T ∧ Ψ (Φ (j x)) = j x
  A : M → V ≃ₗᵢ[ℝ] V
  Ae : ∀ p, A p (j e) = j p
  Ar : ∀ p x, A p (j x) ∈ range j
  Ar' : ∀ p x, (A p).symm (j x) ∈ range j
  σ : V ≃ₗᵢ[ℝ] V
  σe : σ (j e) = j e
  σσ : ∀ x, σ (σ x) = x
  σr : ∀ x, σ (j x) ∈ range j
  σt : ∀ v, σ (fderiv ℝ Ψ (Φ (j e)) v) = -fderiv ℝ Ψ (Φ (j e)) v

namespace Dat
variable (D : Dat V E M) (J : H ≃ₜ E)

/-- The pull back to `M` of an ambient point. -/
def q (x : V) : M := by classical exact if h : x ∈ range D.j then h.choose else D.e

lemma jq {x : V} (h : x ∈ range D.j) : D.j (D.q x) = x := by
  rw [q, dif_pos h]; exact h.choose_spec
lemma qj (x : M) : D.q (D.j x) = x := D.emb.injective (D.jq ⟨x, rfl⟩)

/-- The chart centred at `p`. -/
def ch (p : M) : OpenPartialHomeomorph M H where
  toFun x := J.symm (D.Φ ((D.A p).symm (D.j x)))
  invFun h := D.q (D.A p (D.Ψ (J h)))
  source := {x | (D.A p).symm (D.j x) ∈ D.W}
  target := J ⁻¹' D.T
  map_source' x hx := by
    obtain ⟨y, hy⟩ := D.Ar' p x
    change J (J.symm _) ∈ D.T
    rw [J.apply_symm_apply, ← hy]
    exact (D.Φr y (by rw [hy]; exact hx)).1
  map_target' h hh := by
    obtain ⟨⟨y, hy⟩, h2, h3⟩ := D.Ψr _ hh
    change (D.A p).symm (D.j (D.q _)) ∈ D.W
    rw [D.jq (by rw [← hy]; exact D.Ar p y), LinearIsometryEquiv.symm_apply_apply]
    exact h2
  left_inv' x hx := by
    obtain ⟨y, hy⟩ := D.Ar' p x
    change D.q (D.A p (D.Ψ (J (J.symm _)))) = x
    rw [J.apply_symm_apply, ← hy, (D.Φr y (by rw [hy]; exact hx)).2, hy,
      LinearIsometryEquiv.apply_symm_apply, D.qj]
  right_inv' h hh := by
    obtain ⟨⟨y, hy⟩, h2, h3⟩ := D.Ψr _ hh
    change J.symm (D.Φ ((D.A p).symm (D.j (D.q _)))) = h
    rw [D.jq (by rw [← hy]; exact D.Ar p y), LinearIsometryEquiv.symm_apply_apply, h3,
      J.symm_apply_apply]
  open_source := D.Wo.preimage ((D.A p).symm.continuous.comp D.emb.continuous)
  open_target := D.To.preimage J.continuous
  continuousOn_toFun := J.symm.continuous.comp_continuousOn
    (D.hΦ.continuousOn.comp ((D.A p).symm.continuous.comp D.emb.continuous).continuousOn
      fun _ hx => hx)
  continuousOn_invFun := by
    rw [D.emb.isInducing.continuousOn_iff]
    have h1 : ContinuousOn (fun h => D.A p (D.Ψ (J h))) (J ⁻¹' D.T) :=
      (D.A p).continuous.comp_continuousOn (D.hΨ.continuousOn.comp J.continuous.continuousOn
        fun _ hx => hx)
    refine h1.congr fun h hh => ?_
    obtain ⟨⟨y, hy⟩, h2, h3⟩ := D.Ψr _ hh
    exact D.jq (by rw [← hy]; exact D.Ar p y)

/-- The model with corners given by a homeomorphism. -/
def mc (J : H ≃ₜ E) : ModelWithCorners ℝ E H :=
  ModelWithCorners.ofTargetUniv ℝ J.toEquiv.toPartialEquiv rfl rfl J.continuous J.symm.continuous

lemma mc_coe : (mc J : H → E) = J := rfl
lemma mc_symm : ((mc J).symm : E → H) = J.symm := rfl

instance : (mc J).Boundaryless := ⟨J.surjective.range_eq⟩

/-- The charted space structure. -/
abbrev cs : ChartedSpace H M where
  atlas := range (D.ch J)
  chartAt := D.ch J
  mem_chart_source p := by
    change (D.A p).symm (D.j p) ∈ D.W
    rw [← D.Ae p, LinearIsometryEquiv.symm_apply_apply]
    exact D.eW
  chart_mem_atlas p := ⟨p, rfl⟩

lemma isMan : @IsManifold ℝ _ E _ _ H _ (mc J) ∞ M _ (D.cs J) := by
  letI := D.cs J
  refine isManifold_of_contDiffOn (mc J) ∞ M ?_
  rintro _ _ ⟨p, rfl⟩ ⟨r, rfl⟩
  have h1 : ContDiffOn ℝ ∞ (fun y => D.Φ ((D.A r).symm (D.A p (D.Ψ y))))
      {y | y ∈ D.T ∧ (D.A r).symm (D.A p (D.Ψ y)) ∈ D.W} := by
    refine D.hΦ.comp ?_ fun y hy => hy.2
    exact ((D.A r).symm.contDiff.comp (D.A p).contDiff).comp_contDiffOn
      (D.hΨ.mono fun y hy => hy.1)
  have key : ∀ y ∈ D.T, D.j (D.q (D.A p (D.Ψ y))) = D.A p (D.Ψ y) := by
    intro y hy
    obtain ⟨⟨x, hx⟩, -, -⟩ := D.Ψr _ hy
    exact D.jq (by rw [← hx]; exact D.Ar p x)
  refine (h1.congr_mono (fun y hy => ?_) (fun y hy => ?_))
  · obtain ⟨⟨h2, h3⟩, -⟩ := hy
    have h2' : J (J.symm y) ∈ D.T := h2
    rw [J.apply_symm_apply] at h2'
    change J (J.symm (D.Φ ((D.A r).symm (D.j (D.q (D.A p (D.Ψ (J (J.symm y))))))))) = _
    rw [J.apply_symm_apply, J.apply_symm_apply, key y h2']
  · obtain ⟨⟨h2, h3⟩, -⟩ := hy
    have h2' : J (J.symm y) ∈ D.T := h2
    have h3' : (D.A r).symm (D.j (D.q (D.A p (D.Ψ (J (J.symm y)))))) ∈ D.W := h3
    rw [J.apply_symm_apply] at h2' h3'
    rw [key y h2'] at h3'
    exact ⟨h2', h3'⟩

section smooth

/-- Ambient functions near a point restrict to smooth functions. -/
lemma ext_ch (p x : M) : letI := D.cs J; extChartAt (mc J) p x = D.Φ ((D.A p).symm (D.j x)) := by
  letI := D.cs J
  change J (J.symm _) = _
  rw [J.apply_symm_apply]

lemma j_smooth : letI := D.cs J; ContMDiff (mc J) 𝓘(ℝ, V) ∞ D.j := by
  letI := D.cs J
  intro x
  rw [contMDiffAt_iff]
  refine ⟨D.emb.continuous.continuousAt, ?_⟩
  have hx : (D.A x).symm (D.j x) = D.j D.e := by
    rw [← D.Ae x, LinearIsometryEquiv.symm_apply_apply]
  have hT := (D.Φr D.e D.eW).1
  have h1 : ContDiffAt ℝ ∞ (fun y => D.A x (D.Ψ y)) (D.Φ (D.j D.e)) :=
    (D.A x).contDiff.contDiffAt.comp _ (D.hΨ.contDiffAt (D.To.mem_nhds hT))
  rw [D.ext_ch J, hx]
  refine ContDiffAt.contDiffWithinAt (h1.congr_of_eventuallyEq ?_)
  filter_upwards [D.To.mem_nhds hT] with y hy
  change D.j (D.q (D.A x (D.Ψ (J (J.symm y))))) = _
  obtain ⟨⟨z, hz⟩, -, -⟩ := D.Ψr _ hy
  rw [J.apply_symm_apply]
  exact D.jq (by rw [← hz]; exact D.Ar x z)

/-- A self-map which is ambient-smooth is smooth. -/
lemma smooth_of (f : M → M) (h : letI := D.cs J; ContMDiff (mc J) 𝓘(ℝ, V) ∞ (D.j ∘ f)) :
    letI := D.cs J; ContMDiff (mc J) (mc J) ∞ f := by
  letI := D.cs J
  intro x
  rw [contMDiffAt_iff_target]
  refine ⟨(D.emb.continuous_iff.2 h.continuous).continuousAt, ?_⟩
  have e1 : extChartAt (mc J) (f x) ∘ f = (fun y => D.Φ ((D.A (f x)).symm y)) ∘ (D.j ∘ f) := by
    funext y; exact D.ext_ch J _ _
  rw [e1]
  refine ContMDiffAt.comp x (ContDiffAt.contMDiffAt ?_) (h x)
  refine ContDiffAt.comp _ (D.hΦ.contDiffAt (D.Wo.mem_nhds ?_)) (D.A (f x)).symm.contDiff.contDiffAt
  change (D.A (f x)).symm (D.j (f x)) ∈ D.W
  rw [← D.Ae (f x), LinearIsometryEquiv.symm_apply_apply]
  exact D.eW

/-- The differential of the embedding. -/
def dj (x : M) : letI := D.cs J; TangentSpace (mc J) x →L[ℝ] V :=
  letI := D.cs J; mfderiv (mc J) 𝓘(ℝ, V) D.j x

lemma j_md (x : M) : letI := D.cs J; MDifferentiableAt (mc J) 𝓘(ℝ, V) D.j x :=
  letI := D.cs J; (D.j_smooth J x).mdifferentiableAt (by simp)

lemma dj_inj (x : M) : Function.Injective (D.dj J x) := by
  letI := D.cs J
  haveI := D.isMan J
  have h1 := isInvertible_mfderiv_extChartAt (I := mc J) (x := x) (mem_extChartAt_source x)
  have e1 : extChartAt (mc J) x = (fun y => D.Φ ((D.A x).symm y)) ∘ D.j := by
    funext y; exact D.ext_ch J _ _
  have hd : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, E) (fun y => D.Φ ((D.A x).symm y)) (D.j x) := by
    refine DifferentiableAt.mdifferentiableAt (DifferentiableAt.comp _
      ((D.hΦ.contDiffAt (D.Wo.mem_nhds ?_)).differentiableAt (by simp))
      (D.A x).symm.differentiableAt)
    change (D.A x).symm (D.j x) ∈ D.W
    rw [← D.Ae x, LinearIsometryEquiv.symm_apply_apply]
    exact D.eW
  rw [e1, mfderiv_comp x hd (D.j_md J x)] at h1
  obtain ⟨L, hL⟩ := h1
  intro a b hab
  apply L.injective
  have e2 : ∀ a, L a = (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E) (fun y => D.Φ ((D.A x).symm y)) (D.j x)) (D.dj J x a) :=
    fun a => congrFun (congrArg DFunLike.coe hL) a
  rw [e2, e2, hab]

end smooth
end Dat
end Emb
end

/-! ## Part D2 -/

noncomputable section
namespace Emb
open Set Manifold Bundle Bornology
open scoped ContDiff Topology Manifold

universe u v w

/-- `M` carries the structure of a compact connected symmetric space whose topology is that of `X`. -/
def Good {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type v} [TopologicalSpace H]
    (J : H ≃ₜ E) (M : Type w) (X : Type) [TopologicalSpace X] : Prop :=
  ∃ (_ : EMetricSpace M) (_ : ChartedSpace H M) (_ : IsManifold (Dat.mc J) ∞ M)
    (_ : CompactSpace M) (_ : ConnectedSpace M)
    (_ : RiemannianBundle (fun x : M ↦ TangentSpace (Dat.mc J) x))
    (_ : IsContMDiffRiemannianBundle (Dat.mc J) ∞ E (fun x : M ↦ TangentSpace (Dat.mc J) x))
    (_ : IsRiemannianManifold (Dat.mc J) M),
    OMA.S_mo_363037.IsSymmetricSpace (Dat.mc J) M ∧ Nonempty (M ≃ₜ X)

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type v} [TopologicalSpace H]
  {M : Type w} [TopologicalSpace M]

namespace Dat
variable (D : Dat V E M) (J : H ≃ₜ E)

/-- The differential of the embedding with values between fixed spaces. -/
def dE (x : M) : E →L[ℝ] V := D.dj J x

/-- The inner product as a bilinear map. -/
def iL : V →L[ℝ] V →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂ (LinearMap.mk₂ ℝ (fun a b : V => (inner ℝ a b : ℝ))
    (fun a b c => inner_add_left a b c) (fun r a b => real_inner_smul_left a b r)
    (fun a b c => inner_add_right a b c) (fun r a b => real_inner_smul_right a b r)) 1
    (fun a b => by rw [one_mul]; exact norm_inner_le_norm (𝕜 := ℝ) a b)

/-- Pull back of the inner product. -/
def pbi (L : E →L[ℝ] V) : E →L[ℝ] E →L[ℝ] ℝ :=
  ((ContinuousLinearMap.compL ℝ E V ℝ).flip L).comp ((iL (V := V)).comp L)

lemma pbi_apply (L : E →L[ℝ] V) (a b : E) : pbi L a b = inner ℝ (L a) (L b) := rfl

lemma pbi_smooth [FiniteDimensional ℝ E] : ContDiff ℝ ∞ (pbi (V := V) (E := E)) := by
  refine contDiff_clm_apply_iff.2 fun a => contDiff_clm_apply_iff.2 fun b => ?_
  change ContDiff ℝ ∞ fun L : E →L[ℝ] V => (inner ℝ (L a) (L b) : ℝ)
  exact (contDiff_id.clm_apply contDiff_const).inner ℝ (contDiff_id.clm_apply contDiff_const)

/-- The metric at a point, on the model space. -/
def gE (x : M) : E →L[ℝ] E →L[ℝ] ℝ := pbi (D.dE J x)

/-- The metric at a point, on the tangent space. -/
def gT (x : M) : letI := D.cs J
    TangentSpace (mc J) x →L[ℝ] TangentSpace (mc J) x →L[ℝ] ℝ := D.gE J x

/-- The induced metric. -/
def met [FiniteDimensional ℝ E] : letI := D.cs J; haveI := D.isMan J
    ContMDiffRiemannianMetric (mc J) ∞ E (fun x : M => TangentSpace (mc J) x) :=
  letI := D.cs J
  haveI := D.isMan J
  { inner := fun x => D.gT J x
    symm := fun x a b => real_inner_comm (D.dE J x b) (D.dE J x a)
    pos := fun x a ha => by
      change 0 < inner ℝ (D.dE J x a) (D.dE J x a)
      refine real_inner_self_pos.2 fun h => ha ?_
      exact D.dj_inj J x (h.trans (map_zero (D.dE J x)).symm)
    isVonNBounded := fun x => by
      change IsVonNBounded ℝ {a : E | inner ℝ (D.dE J x a) (D.dE J x a) < 1}
      obtain ⟨K, hK, h⟩ := (LinearMap.injective_iff_antilipschitz (D.dE J x : E →ₗ[ℝ] V)).1
        (D.dj_inj J x)
      rw [NormedSpace.isVonNBounded_iff, isBounded_iff_forall_norm_le]
      refine ⟨K, fun a ha => ?_⟩
      have h1 := h.le_mul_dist a 0
      rw [dist_zero_right, map_zero, dist_zero_right] at h1
      have h2 : ‖D.dE J x a‖ ≤ 1 := by
        have h3 : inner ℝ (D.dE J x a) (D.dE J x a) < 1 := ha
        rw [real_inner_self_eq_norm_sq] at h3
        nlinarith [norm_nonneg (D.dE J x a)]
      exact h1.trans (mul_le_of_le_one_right K.2 h2)
    contMDiff := by
      intro x
      refine (contMDiffAt_section x).2 ?_
      have h1 : ContMDiffAt (mc J) 𝓘(ℝ, E →L[ℝ] V) ∞
          (inTangentCoordinates (mc J) 𝓘(ℝ, V) id D.j (mfderiv (mc J) 𝓘(ℝ, V) D.j) x) x :=
        (D.j_smooth J x).mfderiv_const (by simp)
      have h2 := (pbi_smooth (V := V) (E := E)).contMDiff.contMDiffAt.comp x h1
      refine h2.congr_of_eventuallyEq ?_
      filter_upwards [(trivializationAt E (TangentSpace (mc J)) x).open_baseSet.mem_nhds
        (mem_baseSet_trivializationAt E (TangentSpace (mc J)) x)] with y hy
      have e : inTangentCoordinates (mc J) 𝓘(ℝ, V) id D.j (mfderiv (mc J) 𝓘(ℝ, V) D.j) x y =
          (D.dE J y).comp ((trivializationAt E (TangentSpace (mc J)) x).symmL ℝ y) := by
        ext c
        change (trivializationAt V (TangentSpace 𝓘(ℝ, V)) (D.j x)).continuousLinearMapAt ℝ (D.j y)
          (mfderiv (mc J) 𝓘(ℝ, V) D.j y ((trivializationAt E (TangentSpace (mc J)) x).symmL ℝ y c)) = _
        rw [TangentBundle.continuousLinearMapAt_model_space]
        rfl
      rw [Function.comp_apply, e]
      ext a b
      change ContinuousLinearMap.inCoordinates E (TangentSpace (mc J)) (E →L[ℝ] ℝ)
        (fun x : M => TangentSpace (mc J) x →L[ℝ] ℝ) x y x y (D.gT J y) a b = _
      refine (inCoordinates_apply_eq₂ (E₃ := fun _ : M => ℝ) hy hy (by simp)).trans ?_
      refine (congrArg (fun T : ℝ →ₗ[ℝ] ℝ => T (D.gT J y
          ((trivializationAt E (TangentSpace (mc J)) x).symm y a)
          ((trivializationAt E (TangentSpace (mc J)) x).symm y b)))
        (Bundle.Trivial.linearMapAt_trivialization ℝ M ℝ y)).trans ?_
      change (inner ℝ (D.dE J y ((trivializationAt E (TangentSpace (mc J)) x).symm y a))
          (D.dE J y ((trivializationAt E (TangentSpace (mc J)) x).symm y b)) : ℝ) =
        inner ℝ (D.dE J y ((trivializationAt E (TangentSpace (mc J)) x).symmL ℝ y a))
          (D.dE J y ((trivializationAt E (TangentSpace (mc J)) x).symmL ℝ y b))
      rw [Bundle.Trivialization.symmL_apply _ hy a, Bundle.Trivialization.symmL_apply _ hy b] }

/-- The ambient symmetry at `p`. -/
def S (p : M) : V ≃ₗᵢ[ℝ] V := (D.A p).symm.trans (D.σ.trans (D.A p))

lemma S_r (p x : M) : D.S p (D.j x) ∈ range D.j := by
  obtain ⟨y, hy⟩ := D.Ar' p x
  obtain ⟨z, hz⟩ := D.σr y
  change D.A p (D.σ ((D.A p).symm (D.j x))) ∈ _
  rw [← hy, ← hz]; exact D.Ar p z

/-- The geodesic symmetry. -/
def sy (p x : M) : M := D.q (D.S p (D.j x))
lemma j_sy (p x : M) : D.j (D.sy p x) = D.S p (D.j x) := D.jq (D.S_r p x)
lemma sy_sy (p x : M) : D.sy p (D.sy p x) = x := by
  apply D.emb.injective
  rw [j_sy, j_sy]
  change D.A p (D.σ ((D.A p).symm (D.A p (D.σ ((D.A p).symm (D.j x)))))) = _
  rw [LinearIsometryEquiv.symm_apply_apply, D.σσ, LinearIsometryEquiv.apply_symm_apply]
lemma sy_p (p : M) : D.sy p p = p := by
  apply D.emb.injective
  rw [j_sy]
  change D.A p (D.σ ((D.A p).symm (D.j p))) = _
  rw [← D.Ae p, LinearIsometryEquiv.symm_apply_apply, D.σe]

lemma sy_smooth (p : M) : letI := D.cs J; ContMDiff (mc J) (mc J) ∞ (D.sy p) := by
  letI := D.cs J
  refine D.smooth_of J _ ?_
  have : D.j ∘ D.sy p = D.S p ∘ D.j := funext fun x => D.j_sy p x
  rw [this]
  exact (D.S p).contDiff.contMDiff.comp (D.j_smooth J)

/-- The geodesic symmetry as a diffeomorphism. -/
def syD (p : M) : letI := D.cs J; Diffeomorph (mc J) (mc J) M M ∞ :=
  letI := D.cs J
  { toFun := D.sy p
    invFun := D.sy p
    left_inv := D.sy_sy p
    right_inv := D.sy_sy p
    contMDiff_toFun := D.sy_smooth J p
    contMDiff_invFun := D.sy_smooth J p }

lemma dj_sy (p x : M) (a : E) : letI := D.cs J
    D.dE J (D.sy p x) (mfderiv (mc J) (mc J) (D.sy p) x a) = D.S p (D.dE J x a) := by
  letI := D.cs J
  have h1 : MDifferentiableAt (mc J) (mc J) (D.sy p) x := (D.sy_smooth J p x).mdifferentiableAt (by simp)
  have h2 := mfderiv_comp x (D.j_md J (D.sy p x)) h1
  have h3 : D.j ∘ D.sy p = D.S p ∘ D.j := funext fun x => D.j_sy p x
  have h4 := mfderiv_comp x (I' := 𝓘(ℝ, V)) (I'' := 𝓘(ℝ, V))
    (D.S p).differentiable.differentiableAt.mdifferentiableAt (D.j_md J x)
  rw [← h3, h2] at h4
  have h5 := congrFun (congrArg DFunLike.coe h4) a
  have h6 : mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (D.S p) (D.j x) =
      ((D.S p).toContinuousLinearEquiv : V →L[ℝ] V) := by
    rw [mfderiv_eq_fderiv]
    exact ((D.S p).toContinuousLinearEquiv : V →L[ℝ] V).fderiv
  rw [h6] at h5
  exact h5

lemma S_dj (p : M) (a : E) : D.S p (D.dE J p a) = -D.dE J p a := by
  letI := D.cs J
  haveI := D.isMan J
  have hT := (D.Φr D.e D.eW).1
  have hx : (D.A p).symm (D.j p) = D.j D.e := by
    rw [← D.Ae p, LinearIsometryEquiv.symm_apply_apply]
  have e0 : extChartAt (mc J) p p = D.Φ (D.j D.e) := by rw [D.ext_ch J, hx]
  have e1 : D.j =ᶠ[𝓝 p] (fun y => D.A p (D.Ψ y)) ∘ extChartAt (mc J) p := by
    filter_upwards [(chartAt H p).open_source.mem_nhds (mem_chart_source H p)] with x hx'
    have hx2 : (D.A p).symm (D.j x) ∈ D.W := hx'
    obtain ⟨y, hy⟩ := D.Ar' p x
    rw [Function.comp_apply, D.ext_ch J, ← hy, (D.Φr y (by rw [hy]; exact hx2)).2, hy,
      LinearIsometryEquiv.apply_symm_apply]
  have hd : DifferentiableAt ℝ D.Ψ (D.Φ (D.j D.e)) :=
    (D.hΨ.contDiffAt (D.To.mem_nhds hT)).differentiableAt (by simp)
  have hd' : HasFDerivAt (fun y => D.A p (D.Ψ y))
      (((D.A p).toContinuousLinearEquiv : V →L[ℝ] V).comp (fderiv ℝ D.Ψ (D.Φ (D.j D.e))))
      (D.Φ (D.j D.e)) :=
    ((D.A p).toContinuousLinearEquiv : V →L[ℝ] V).hasFDerivAt.comp _ hd.hasFDerivAt
  have h2 := mfderiv_comp p (I' := 𝓘(ℝ, E)) (I'' := 𝓘(ℝ, V)) (g := fun y => D.A p (D.Ψ y))
    (by rw [e0]; exact hd'.differentiableAt.mdifferentiableAt)
    (mdifferentiableAt_extChartAt (mem_chart_source H p))
  rw [← e1.mfderiv_eq, e0, mfderiv_eq_fderiv, hd'.fderiv] at h2
  have h3 := congrFun (congrArg DFunLike.coe h2) a
  have h4 : D.dE J p a = D.A p (fderiv ℝ D.Ψ (D.Φ (D.j D.e))
      (mfderiv (mc J) 𝓘(ℝ, E) (extChartAt (mc J) p) p a)) := h3
  rw [h4]
  change D.A p (D.σ ((D.A p).symm (D.A p _))) = _
  rw [LinearIsometryEquiv.symm_apply_apply]
  exact (congrArg (D.A p) (D.σt _)).trans (map_neg (D.A p) _)

include D in
/-- The packaged symmetric space. -/
theorem pack [FiniteDimensional ℝ E] [CompactSpace M] [ConnectedSpace M] [T3Space M]
    {X : Type} [TopologicalSpace X] (h : M ≃ₜ X) :
    Good J M X := by
  letI c := D.cs J
  haveI hM := D.isMan J
  letI rb : RiemannianBundle (fun x : M ↦ TangentSpace (mc J) x) := ⟨(D.met J).toRiemannianMetric⟩
  haveI cb : IsContMDiffRiemannianBundle (mc J) ∞ E (fun x : M ↦ TangentSpace (mc J) x) :=
    ⟨(D.met J).inner, (D.met J).contMDiff, fun _ _ _ ↦ rfl⟩
  haveI cb' : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace (mc J) x) :=
    ⟨(D.met J).inner, (D.met J).contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  have key : OMA.S_mo_363037.IsSymmetricSpace (mc J) M := by
    intro p
    refine ⟨D.syD J p, D.sy_p p, D.sy_sy p, fun x a b => ?_, fun a => ?_⟩
    · change inner ℝ (D.dE J (D.sy p x) (mfderiv (mc J) (mc J) (D.sy p) x a))
        (D.dE J (D.sy p x) (mfderiv (mc J) (mc J) (D.sy p) x b)) = inner ℝ (D.dE J x a) (D.dE J x b)
      exact (congrArg₂ (fun u v : V => (inner ℝ u v : ℝ)) (D.dj_sy J p x a) (D.dj_sy J p x b)).trans
        (LinearIsometryEquiv.inner_map_map _ _ _)
    · apply D.dj_inj J p
      have hc : ∀ (y : M) (hy : y = p) (u : TangentSpace (mc J) y),
          D.dj J p (hy ▸ u) = D.dj J y u := by
        rintro y rfl u; rfl
      refine (hc _ (D.sy_p p) _).trans ?_
      refine (D.dj_sy J p p a).trans ?_
      exact (D.S_dj J p a).trans (map_neg (D.dE J p) a).symm
  letI pm : PseudoEMetricSpace M := PseudoEMetricSpace.ofRiemannianMetric (mc J) M
  letI em : EMetricSpace M := EMetricSpace.ofRiemannianMetric (mc J) M
  exact ⟨em, c, hM, ‹_›, ‹_›, rb, cb, ⟨fun x y => rfl⟩, key, ⟨h⟩⟩

end Dat
end Emb
end

/-! ## Part D4 -/

/-! The group `SU(3)`. -/
noncomputable section
namespace Emb
open Set Matrix
open scoped ContDiff Topology ComplexConjugate

universe u v w

abbrev Mt : Type := Matrix (Fin 3) (Fin 3) ℂ
abbrev VS : Type := EuclideanSpace ℂ (Fin 3 × Fin 3)

/-- Matrices as vectors. -/
def jm : Mt ≃ₗ[ℝ] VS where
  toFun h := WithLp.toLp 2 fun p => h p.1 p.2
  invFun x := fun i k => x (i, k)
  left_inv h := rfl
  right_inv x := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma jm_apply (h : Mt) (i k) : jm h (i, k) = h i k := rfl
lemma jm_symm_apply (x : VS) (i k) : jm.symm x i k = x (i, k) := rfl

lemma jm_cont : Continuous jm :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun p =>
    (continuous_apply p.2).comp (continuous_apply p.1))
lemma jm_symm_cont : Continuous jm.symm :=
  continuous_pi fun i => continuous_pi fun k => (EuclideanSpace.proj (𝕜 := ℂ) (i, k)).continuous

lemma jm_norm (h : Mt) : ((‖jm h‖ ^ 2 : ℝ) : ℂ) = (hᴴ * h).trace := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Finset.sum_comm]
  push_cast
  rw [Matrix.trace]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.diag_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [jm_apply, Matrix.conjTranspose_apply]
  exact (Complex.conj_mul' (h i k)).symm

lemma jm_norm_eq {h h' : Mt} (e : (hᴴ * h).trace = (h'ᴴ * h').trace) : ‖jm h‖ = ‖jm h'‖ := by
  rw [← jm_norm, ← jm_norm] at e
  have e2 := Complex.ofReal_injective e
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 e2

abbrev SU : Submonoid Mt := Matrix.specialUnitaryGroup (Fin 3) ℂ
lemma SU_l {h : Mt} (hh : h ∈ SU) : hᴴ * h = 1 := by
  have := (Matrix.mem_specialUnitaryGroup_iff.1 hh).1
  exact Matrix.mem_unitaryGroup_iff'.1 this
lemma SU_r {h : Mt} (hh : h ∈ SU) : h * hᴴ = 1 := by
  have := (Matrix.mem_specialUnitaryGroup_iff.1 hh).1
  exact Matrix.mem_unitaryGroup_iff.1 this
lemma SU_d {h : Mt} (hh : h ∈ SU) : h.det = 1 := (Matrix.mem_specialUnitaryGroup_iff.1 hh).2
lemma SU_mk {h : Mt} (h1 : hᴴ * h = 1) (h2 : h.det = 1) : h ∈ SU :=
  Matrix.mem_specialUnitaryGroup_iff.2 ⟨Matrix.mem_unitaryGroup_iff'.2 h1, h2⟩
lemma SU_H {h : Mt} (hh : h ∈ SU) : hᴴ ∈ SU := by
  refine SU_mk ?_ ?_
  · rw [conjTranspose_conjTranspose, SU_r hh]
  · rw [det_conjTranspose, SU_d hh, star_one]

/-- Left multiplication as an ambient isometry. -/
def Lm (U : SU) : VS ≃ₗᵢ[ℝ] VS where
  toLinearEquiv := jm.symm.trans
    (LinearEquiv.trans
      { toFun := fun h => (U.1 * h : Mt)
        invFun := fun h => (U.1ᴴ * h : Mt)
        left_inv := fun h => by
          change U.1ᴴ * (U.1 * h) = h
          rw [← Matrix.mul_assoc, SU_l U.2, Matrix.one_mul]
        right_inv := fun h => by
          change U.1 * (U.1ᴴ * h) = h
          rw [← Matrix.mul_assoc, SU_r U.2, Matrix.one_mul]
        map_add' := fun a b => Matrix.mul_add _ _ _
        map_smul' := fun r a => Matrix.mul_smul _ _ _ } jm)
  norm_map' x := by
    obtain ⟨h, rfl⟩ := jm.surjective x
    change ‖jm (U.1 * jm.symm (jm h))‖ = _
    rw [LinearEquiv.symm_apply_apply]
    apply jm_norm_eq
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ U.1, SU_l U.2, Matrix.one_mul]

lemma Lm_apply (U : SU) (h : Mt) : Lm U (jm h) = jm (U.1 * h) := rfl
lemma Lm_symm_apply (U : SU) (h : Mt) : (Lm U).symm (jm h) = jm (U.1ᴴ * h) := rfl

/-- Conjugate transposition as an ambient isometry. -/
def St : VS ≃ₗᵢ[ℝ] VS where
  toLinearEquiv := jm.symm.trans
    (LinearEquiv.trans
      { toFun := fun h => (hᴴ : Mt)
        invFun := fun h => (hᴴ : Mt)
        left_inv := fun h => conjTranspose_conjTranspose h
        right_inv := fun h => conjTranspose_conjTranspose h
        map_add' := fun a b => conjTranspose_add _ _
        map_smul' := fun r a => by
          ext i k
          change star (r • a k i) = r • star (a k i)
          rw [star_smul, star_trivial] } jm)
  norm_map' x := by
    obtain ⟨h, rfl⟩ := jm.surjective x
    change ‖jm (hᴴ)‖ = _
    apply jm_norm_eq
    rw [conjTranspose_conjTranspose, trace_mul_comm]

lemma St_apply (h : Mt) : St (jm h) = jm hᴴ := rfl

/-- The group in any universe. -/
abbrev MS : Type w := ULift.{w} SU
def jS (x : MS.{w}) : VS := jm x.down.1
lemma jS_mem {h : Mt} (hh : h ∈ SU) : jm h ∈ range jS.{w} := ⟨⟨⟨h, hh⟩⟩, rfl⟩

/-! ### The columns -/

/-- The matrix with given first two columns. -/
def mk3 (x v : Fin 3 → ℂ) : Mt :=
  !![x 0, v 0, conj (x 1 * v 2 - x 2 * v 1);
     x 1, v 1, conj (x 2 * v 0 - x 0 * v 2);
     x 2, v 2, conj (x 0 * v 1 - x 1 * v 0)]

lemma mk3_mem {x v : Fin 3 → ℂ}
    (h1 : x 0 * conj (x 0) + x 1 * conj (x 1) + x 2 * conj (x 2) = 1)
    (h2 : v 0 * conj (v 0) + v 1 * conj (v 1) + v 2 * conj (v 2) = 1)
    (h3 : conj (v 0) * x 0 + conj (v 1) * x 1 + conj (v 2) * x 2 = 0) : mk3 x v ∈ SU := by
  have h3' : v 0 * conj (x 0) + v 1 * conj (x 1) + v 2 * conj (x 2) = 0 := by
    have := congrArg (starRingEnd ℂ) h3
    simpa using this
  have h4 : (x 1 * v 2 - x 2 * v 1) * conj (x 1 * v 2 - x 2 * v 1) +
      (x 2 * v 0 - x 0 * v 2) * conj (x 2 * v 0 - x 0 * v 2) +
      (x 0 * v 1 - x 1 * v 0) * conj (x 0 * v 1 - x 1 * v 0) = 1 := by
    simp only [map_sub, map_mul]
    linear_combination (v 0 * conj (v 0) + v 1 * conj (v 1) + v 2 * conj (v 2)) * h1 + h2 -
      (v 0 * conj (x 0) + v 1 * conj (x 1) + v 2 * conj (x 2)) * h3
  refine SU_mk ?_ ?_
  · ext i k
    rw [mul_apply, Fin.sum_univ_three]
    simp only [conjTranspose_apply, RCLike.star_def]
    fin_cases i <;> fin_cases k <;> simp [mk3]
    · linear_combination h1
    · linear_combination h3'
    · ring
    · linear_combination h3
    · linear_combination h2
    · ring
    · ring
    · ring
    · simp only [map_sub, map_mul] at h4; linear_combination h4
  · rw [det_fin_three]
    simp [mk3]
    simp only [map_sub, map_mul] at h4
    linear_combination h4

lemma SU_col {h : Mt} (hh : h ∈ SU) :
    (h 0 0 * conj (h 0 0) + h 1 0 * conj (h 1 0) + h 2 0 * conj (h 2 0) = 1) ∧
    (h 0 1 * conj (h 0 1) + h 1 1 * conj (h 1 1) + h 2 1 * conj (h 2 1) = 1) ∧
    (conj (h 0 1) * h 0 0 + conj (h 1 1) * h 1 0 + conj (h 2 1) * h 2 0 = 0) ∧
    mk3 (fun i => h i 0) (fun i => h i 1) = h := by
  have e := SU_l hh
  have ent : ∀ i k, ∑ l, conj (h l i) * h l k = (1 : Mt) i k := by
    intro i k; rw [← e, mul_apply]; rfl
  have a1 := ent 0 0
  have a2 := ent 1 1
  have a3 := ent 1 0
  simp [Fin.sum_univ_three] at a1 a2 a3
  refine ⟨by linear_combination a1, by linear_combination a2, a3, ?_⟩
  have ha : hᴴ = h.adjugate := by
    have h1 : h * h.adjugate = 1 := by rw [mul_adjugate, SU_d hh, one_smul]
    calc hᴴ = hᴴ * (h * h.adjugate) := by rw [h1, Matrix.mul_one]
      _ = h.adjugate := by rw [← Matrix.mul_assoc, e, Matrix.one_mul]
  have hb : ∀ i, conj (h.adjugate 2 i) = h i 2 := by
    intro i; rw [← ha, conjTranspose_apply]; exact Complex.conj_conj _
  ext i k
  fin_cases k
  · fin_cases i <;> rfl
  · fin_cases i <;> rfl
  · fin_cases i
    · refine Eq.trans ?_ (hb 0)
      rw [adjugate_fin_three]; simp [mk3]
      try ring
    · refine Eq.trans ?_ (hb 1)
      rw [adjugate_fin_three]; simp [mk3]
      try ring
    · refine Eq.trans ?_ (hb 2)
      rw [adjugate_fin_three]; simp [mk3]
      try ring

/-! ### The chart at the identity -/

abbrev ES0 : Type := (ℂ × ℂ × ℂ) × (ℝ × ℝ)

/-- `|x₁|² + |x₂|² + t²`. -/
def nq (y : ES0) : ℝ := ‖y.1.1‖ ^ 2 + ‖y.1.2.1‖ ^ 2 + y.2.1 ^ 2
def TS : Set ES0 := {y | nq y < 1}
def x0f (y : ES0) : ℂ := (√(1 - nq y) : ℂ) + (y.2.1 : ℂ) * Complex.I
def v1f (y : ES0) : ℂ := 1 + (y.2.2 : ℂ) * Complex.I
def v0f (y : ES0) : ℂ := -(conj y.1.1 * v1f y + conj y.1.2.1 * y.1.2.2) / conj (x0f y)
def lm (y : ES0) : ℝ := (√(‖v0f y‖ ^ 2 + (1 + y.2.2 ^ 2) + ‖y.1.2.2‖ ^ 2))⁻¹
def xf (y : ES0) : Fin 3 → ℂ := ![x0f y, y.1.1, y.1.2.1]
def vf (y : ES0) : Fin 3 → ℂ := ![lm y * v0f y, lm y * v1f y, lm y * y.1.2.2]
def PsS (y : ES0) : VS := jm (mk3 (xf y) (vf y))
def PhS (x : VS) : ES0 :=
  ((x (1, 0), x (2, 0), x (2, 1) / ((x (1, 1)).re : ℂ)), ((x (0, 0)).im, (x (1, 1)).im / (x (1, 1)).re))

lemma nsq (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * conj z := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
lemma nsq' (a b : ℝ) : ‖(a : ℂ) + (b : ℂ) * Complex.I‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I]

lemma x0_ne {y : ES0} (h : y ∈ TS) : x0f y ≠ 0 := by
  intro h0
  have h1 := congrArg Complex.re h0
  simp [x0f] at h1
  have : 0 < √(1 - nq y) := Real.sqrt_pos.2 (sub_pos.2 h)
  linarith
lemma lm_arg (y : ES0) : 0 < ‖v0f y‖ ^ 2 + (1 + y.2.2 ^ 2) + ‖y.1.2.2‖ ^ 2 := by positivity
lemma lm_pos (y : ES0) : 0 < lm y := inv_pos.2 (Real.sqrt_pos.2 (lm_arg y))
lemma lm_sq (y : ES0) : lm y ^ 2 * (‖v0f y‖ ^ 2 + (1 + y.2.2 ^ 2) + ‖y.1.2.2‖ ^ 2) = 1 := by
  rw [lm, inv_pow, Real.sq_sqrt (lm_arg y).le, inv_mul_cancel₀ (lm_arg y).ne']

lemma Ps_mem {y : ES0} (h : y ∈ TS) : mk3 (xf y) (vf y) ∈ SU := by
  have hx : conj (x0f y) ≠ 0 := (map_ne_zero _).2 (x0_ne h)
  refine mk3_mem ?_ ?_ ?_
  · change x0f y * conj (x0f y) + y.1.1 * conj y.1.1 + y.1.2.1 * conj y.1.2.1 = 1
    rw [← nsq, ← nsq, ← nsq, x0f, nsq', Real.sq_sqrt (sub_pos.2 h).le]
    unfold nq; push_cast; ring
  · change (lm y * v0f y) * conj (lm y * v0f y) + (lm y * v1f y) * conj (lm y * v1f y) +
      (lm y * y.1.2.2) * conj (lm y * y.1.2.2) = 1
    have h1 := congrArg (fun r : ℝ => (r : ℂ)) (lm_sq y)
    have h2 : ‖v1f y‖ ^ 2 = 1 + y.2.2 ^ 2 := by
      have := nsq' 1 y.2.2
      simpa [v1f] using this
    rw [← h2] at h1
    simp only [Complex.ofReal_mul, Complex.ofReal_add, nsq, Complex.ofReal_one] at h1
    simp only [map_mul, Complex.conj_ofReal]
    push_cast at h1
    linear_combination h1
  · have h3 : v0f y * conj (x0f y) = -(conj y.1.1 * v1f y + conj y.1.2.1 * y.1.2.2) := by
      rw [v0f, div_mul_cancel₀ _ hx]
    have h4 := congrArg (starRingEnd ℂ) h3
    simp only [map_mul, map_neg, map_add, Complex.conj_conj] at h4
    change conj (lm y * v0f y) * x0f y + conj (lm y * v1f y) * y.1.1 +
      conj (lm y * y.1.2.2) * y.1.2.1 = 0
    simp only [map_mul, Complex.conj_ofReal]
    linear_combination (lm y : ℂ) * h4

lemma Ph_Ps {y : ES0} (h : y ∈ TS) : 0 < (PsS y (0, 0)).re ∧ 0 < (PsS y (1, 1)).re ∧ PhS (PsS y) = y := by
  have a0 : PsS y (0, 0) = x0f y := rfl
  have a1 : PsS y (1, 1) = lm y * v1f y := rfl
  have a2 : PsS y (2, 1) = lm y * y.1.2.2 := rfl
  have a3 : PsS y (1, 0) = y.1.1 := rfl
  have a4 : PsS y (2, 0) = y.1.2.1 := rfl
  have b1 : (PsS y (1, 1)).re = lm y := by rw [a1]; simp [v1f]
  have b2 : (PsS y (1, 1)).im = lm y * y.2.2 := by rw [a1]; simp [v1f]
  have b0 : (PsS y (0, 0)).re = √(1 - nq y) := by rw [a0]; simp [x0f]
  have b3 : (PsS y (0, 0)).im = y.2.1 := by rw [a0]; simp [x0f]
  have hl := lm_pos y
  refine ⟨by rw [b0]; exact Real.sqrt_pos.2 (sub_pos.2 h), by rw [b1]; exact hl, ?_⟩
  unfold PhS
  rw [b1, b2, b3, a2, a3, a4, mul_div_cancel_left₀ _ hl.ne',
    mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 hl.ne')]

lemma Ps_Ph {h : Mt} (hh : h ∈ SU) (h0 : 0 < (h 0 0).re) (h1 : 0 < (h 1 1).re) :
    PhS (jm h) ∈ TS ∧ PsS (PhS (jm h)) = jm h := by
  obtain ⟨c1, c2, c3, c4⟩ := SU_col hh
  obtain ⟨y, hy⟩ : ∃ y, y = PhS (jm h) := ⟨_, rfl⟩
  have y1 : y.1.1 = h 1 0 := by rw [hy]; rfl
  have y2 : y.1.2.1 = h 2 0 := by rw [hy]; rfl
  have y3 : y.1.2.2 = h 2 1 / ((h 1 1).re : ℂ) := by rw [hy]; rfl
  have y4 : y.2.1 = (h 0 0).im := by rw [hy]; rfl
  have y5 : y.2.2 = (h 1 1).im / (h 1 1).re := by rw [hy]; rfl
  rw [← hy]
  have r1 : ((h 1 1).re : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h1.ne'
  have hn : 1 - nq y = (h 0 0).re ^ 2 := by
    rw [← nsq, ← nsq, ← nsq] at c1
    have c1' : ‖h 0 0‖ ^ 2 + ‖h 1 0‖ ^ 2 + ‖h 2 0‖ ^ 2 = 1 := by exact_mod_cast c1
    have : ‖h 0 0‖ ^ 2 = (h 0 0).re ^ 2 + (h 0 0).im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    unfold nq; rw [y1, y2, y4]; linarith
  have hT : y ∈ TS := by
    change nq y < 1
    have := pow_pos h0 2
    linarith
  have hx0 : x0f y = h 0 0 := by
    rw [x0f, hn, Real.sqrt_sq h0.le, y4, Complex.re_add_im]
  have hv1 : v1f y * ((h 1 1).re : ℂ) = h 1 1 := by
    rw [v1f, y5, Complex.ofReal_div, add_mul, one_mul, mul_assoc, mul_comm Complex.I, ← mul_assoc,
      div_mul_cancel₀ _ r1, Complex.re_add_im]
  have hz : y.1.2.2 * ((h 1 1).re : ℂ) = h 2 1 := by rw [y3, div_mul_cancel₀ _ r1]
  have hv0 : v0f y * ((h 1 1).re : ℂ) = h 0 1 := by
    have hx : conj (h 0 0) ≠ 0 := (map_ne_zero _).2 (by rw [← hx0]; exact x0_ne hT)
    have c3' := congrArg (starRingEnd ℂ) c3
    simp only [map_mul, map_add, Complex.conj_conj, map_zero] at c3'
    rw [v0f, hx0, y1, y2, div_mul_eq_mul_div, div_eq_iff hx]
    linear_combination -(conj (h 1 0)) * hv1 - conj (h 2 0) * hz - c3'
  have hl : lm y = (h 1 1).re := by
    have e1 : (‖v0f y‖ ^ 2 + (1 + y.2.2 ^ 2) + ‖y.1.2.2‖ ^ 2) * (h 1 1).re ^ 2 = 1 := by
      have h2 : ‖v1f y‖ ^ 2 = 1 + y.2.2 ^ 2 := by
        have := nsq' 1 y.2.2
        simpa [v1f] using this
      rw [← h2]
      rw [← nsq, ← nsq, ← nsq] at c2
      have c2' : ‖h 0 1‖ ^ 2 + ‖h 1 1‖ ^ 2 + ‖h 2 1‖ ^ 2 = 1 := by exact_mod_cast c2
      have nn : ∀ a b : ℂ, a * ((h 1 1).re : ℂ) = b → ‖b‖ ^ 2 = ‖a‖ ^ 2 * (h 1 1).re ^ 2 := by
        intro a b e
        rw [← e, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
      rw [nn _ _ hv0, nn _ _ hv1, nn _ _ hz] at c2'
      linear_combination c2'
    have e2 : ‖v0f y‖ ^ 2 + (1 + y.2.2 ^ 2) + ‖y.1.2.2‖ ^ 2 = ((h 1 1).re⁻¹) ^ 2 := by
      rw [inv_pow]; exact eq_inv_of_mul_eq_one_left e1
    rw [lm, e2, Real.sqrt_sq (inv_pos.2 h1).le, inv_inv]
  refine ⟨hT, ?_⟩
  unfold PsS
  rw [← c4]
  congr 2
  · funext i; fin_cases i
    · exact hx0
    · exact y1
    · exact y2
  · funext i; fin_cases i
    · change (lm y : ℂ) * v0f y = h 0 1
      rw [hl, mul_comm, hv0]
    · change (lm y : ℂ) * v1f y = h 1 1
      rw [hl, mul_comm, hv1]
    · change (lm y : ℂ) * y.1.2.2 = h 2 1
      rw [hl, mul_comm, hz]

end Emb
end

/-! ## Part D5 -/

noncomputable section
namespace Emb
open Set Matrix
open scoped ContDiff Topology ComplexConjugate

universe u v w

lemma cd_conj {f : ES0 → ℂ} {s : Set ES0} (h : ContDiffOn ℝ ∞ f s) :
    ContDiffOn ℝ ∞ (fun y => conj (f y)) s := Complex.conjCLE.contDiff.comp_contDiffOn h
lemma cd_real {f : ES0 → ℝ} {s : Set ES0} (h : ContDiffOn ℝ ∞ f s) :
    ContDiffOn ℝ ∞ (fun y => (f y : ℂ)) s := Complex.ofRealCLM.contDiff.comp_contDiffOn h

lemma TS_open : IsOpen TS := by
  refine isOpen_lt ?_ continuous_const
  unfold nq; fun_prop

lemma PsS_smooth : ContDiffOn ℝ ∞ PsS TS := by
  have y1 : ContDiffOn ℝ ∞ (fun y : ES0 => y.1.1) TS := (contDiff_fst.comp contDiff_fst).contDiffOn
  have y2 : ContDiffOn ℝ ∞ (fun y : ES0 => y.1.2.1) TS :=
    (contDiff_fst.comp (contDiff_snd.comp contDiff_fst)).contDiffOn
  have y3 : ContDiffOn ℝ ∞ (fun y : ES0 => y.1.2.2) TS :=
    (contDiff_snd.comp (contDiff_snd.comp contDiff_fst)).contDiffOn
  have y4 : ContDiffOn ℝ ∞ (fun y : ES0 => y.2.1) TS := (contDiff_fst.comp contDiff_snd).contDiffOn
  have y5 : ContDiffOn ℝ ∞ (fun y : ES0 => y.2.2) TS := (contDiff_snd.comp contDiff_snd).contDiffOn
  have hn : ContDiffOn ℝ ∞ nq TS := ((y1.norm_sq ℝ).add (y2.norm_sq ℝ)).add (y4.pow 2)
  have hx0 : ContDiffOn ℝ ∞ x0f TS :=
    (cd_real ((contDiffOn_const.sub hn).sqrt fun y hy => (sub_pos.2 hy).ne')).add
      ((cd_real y4).mul contDiffOn_const)
  have hv1 : ContDiffOn ℝ ∞ v1f TS := contDiffOn_const.add ((cd_real y5).mul contDiffOn_const)
  have hi : ContDiffOn ℝ ∞ (fun y => (conj (x0f y))⁻¹) TS :=
    (cd_conj hx0).inv fun y hy => (map_ne_zero _).2 (x0_ne hy)
  have hv0 : ContDiffOn ℝ ∞ v0f TS := by
    have := (((cd_conj y1).mul hv1).add ((cd_conj y2).mul y3)).neg.mul hi
    exact this
  have hl : ContDiffOn ℝ ∞ lm TS := by
    have h1 : ContDiffOn ℝ ∞ (fun y => ‖v0f y‖ ^ 2 + (1 + y.2.2 ^ 2) + ‖y.1.2.2‖ ^ 2) TS :=
      ((hv0.norm_sq ℝ).add (contDiffOn_const.add (y5.pow 2))).add (y3.norm_sq ℝ)
    exact (h1.sqrt fun y _ => (lm_arg y).ne').inv fun y _ => (Real.sqrt_pos.2 (lm_arg y)).ne'
  have w0 := (cd_real hl).mul hv0
  have w1 := (cd_real hl).mul hv1
  have w2 := (cd_real hl).mul y3
  have hc : ∀ i k, ContDiffOn ℝ ∞ (fun y => mk3 (xf y) (vf y) i k) TS := by
    intro i k
    fin_cases i <;> fin_cases k
    · exact hx0
    · exact w0
    · exact cd_conj ((y1.mul w2).sub (y2.mul w1))
    · exact y1
    · exact w1
    · exact cd_conj ((y2.mul w0).sub (hx0.mul w2))
    · exact y2
    · exact w2
    · exact cd_conj ((hx0.mul w1).sub (y1.mul w0))
  have hp : ContDiffOn ℝ ∞ (fun y => fun p : Fin 3 × Fin 3 => mk3 (xf y) (vf y) p.1 p.2) TS :=
    contDiffOn_pi.2 fun p => hc p.1 p.2
  exact ((EuclideanSpace.equiv (Fin 3 × Fin 3) ℂ).symm.toContinuousLinearMap.restrictScalars ℝ).contDiff.comp_contDiffOn hp

lemma co (p : Fin 3 × Fin 3) : ContDiff ℝ ∞ fun x : VS => x p :=
  ((EuclideanSpace.proj (𝕜 := ℂ) p : VS →L[ℂ] ℂ).restrictScalars ℝ).contDiff

/-- The domain of the chart. -/
def WS : Set VS := {x | 0 < (x (0, 0)).re ∧ 0 < (x (1, 1)).re}
lemma WS_open : IsOpen WS :=
  (isOpen_lt continuous_const (Complex.continuous_re.comp (co (0, 0)).continuous)).inter
    (isOpen_lt continuous_const (Complex.continuous_re.comp (co (1, 1)).continuous))

lemma PhS_smooth : ContDiffOn ℝ ∞ PhS WS := by
  have hr : ContDiff ℝ ∞ fun x : VS => (x (1, 1)).re := Complex.reCLM.contDiff.comp (co (1, 1))
  have hi : ContDiff ℝ ∞ fun x : VS => (x (1, 1)).im := Complex.imCLM.contDiff.comp (co (1, 1))
  have hi0 : ContDiff ℝ ∞ fun x : VS => (x (0, 0)).im := Complex.imCLM.contDiff.comp (co (0, 0))
  have hrc : ContDiff ℝ ∞ fun x : VS => ((x (1, 1)).re : ℂ) := Complex.ofRealCLM.contDiff.comp hr
  have h1 : ContDiffOn ℝ ∞ (fun x : VS => x (2, 1) * ((x (1, 1)).re : ℂ)⁻¹) WS :=
    (co (2, 1)).contDiffOn.mul (hrc.contDiffOn.inv fun x hx => Complex.ofReal_ne_zero.2 hx.2.ne')
  have h2 : ContDiffOn ℝ ∞ (fun x : VS => (x (1, 1)).im / (x (1, 1)).re) WS :=
    hi.contDiffOn.div hr.contDiffOn fun x hx => hx.2.ne'
  exact ((co (1, 0)).contDiffOn.prodMk ((co (2, 0)).contDiffOn.prodMk h1)).prodMk
    (hi0.contDiffOn.prodMk h2)

lemma one_SU : (1 : Mt) ∈ SU := SU.one_mem
lemma PhS_one : PhS (jm 1) = 0 := by
  have a : ∀ i k, jm 1 (i, k) = (1 : Mt) i k := fun _ _ => rfl
  unfold PhS
  simp only [a]
  simp
lemma zero_TS : (0 : ES0) ∈ TS := by simp [TS, nq]
lemma PsS_zero : PsS 0 = jm 1 := by
  have := (Ps_Ph one_SU (by simp) (by simp)).2
  rwa [PhS_one] at this

/-- Tangent vectors at the identity are skew-Hermitian. -/
lemma PsS_t (v : ES0) : St (fderiv ℝ PsS 0 v) = -fderiv ℝ PsS 0 v := by
  have hd : HasFDerivAt PsS (fderiv ℝ PsS 0) ((0 : ℝ) • v) := by
    rw [zero_smul]
    exact ((PsS_smooth.contDiffAt (TS_open.mem_nhds zero_TS)).differentiableAt (by simp)).hasFDerivAt
  obtain ⟨D, hD⟩ := jm.surjective (fderiv ℝ PsS 0 v)
  have hc : HasDerivAt (fun τ : ℝ => PsS (τ • v)) (jm D) 0 := by
    have h1 : HasDerivAt (fun τ : ℝ => τ • v) v 0 := by simpa using (hasDerivAt_id (0 : ℝ)).smul_const v
    rw [hD]; exact hd.comp_hasDerivAt (0 : ℝ) h1
  have hp : ∀ i k, HasDerivAt (fun τ : ℝ => PsS (τ • v) (i, k)) (D i k) 0 := fun i k =>
    ((EuclideanSpace.proj (𝕜 := ℂ) (i, k) : VS →L[ℂ] ℂ).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hc
  have hs : ∀ i k, HasDerivAt (fun τ : ℝ => conj (PsS (τ • v) (i, k))) (conj (D i k)) 0 := fun i k =>
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hp i k)
  have hev : ∀ᶠ τ : ℝ in 𝓝 0, τ • v ∈ TS := by
    have : Continuous fun τ : ℝ => τ • v := by fun_prop
    refine this.continuousAt.eventually (TS_open.mem_nhds ?_)
    change (0 : ℝ) • v ∈ TS
    rw [zero_smul]; exact zero_TS
  have key : ∀ i k, conj (D k i) + D i k = 0 := by
    intro i k
    have h1 : HasDerivAt (fun τ : ℝ => ∑ l, conj (PsS (τ • v) (l, i)) * PsS (τ • v) (l, k))
        (∑ l, (conj (D l i) * PsS ((0 : ℝ) • v) (l, k) + conj (PsS ((0 : ℝ) • v) (l, i)) * D l k)) 0 :=
      HasDerivAt.fun_sum fun l _ => (hs l i).mul (hp l k)
    have h2 : (fun τ : ℝ => ∑ l, conj (PsS (τ • v) (l, i)) * PsS (τ • v) (l, k)) =ᶠ[𝓝 0]
        fun _ => (1 : Mt) i k := by
      filter_upwards [hev] with τ hτ
      rw [← SU_l (Ps_mem hτ), mul_apply]; rfl
    have h3 := (h1.congr_of_eventuallyEq h2.symm).unique (hasDerivAt_const (0 : ℝ) ((1 : Mt) i k))
    have a : ∀ i k, PsS ((0 : ℝ) • v) (i, k) = (1 : Mt) i k := by
      intro i k; rw [zero_smul, PsS_zero]; rfl
    simp only [a, Matrix.one_apply] at h3
    simpa [Finset.sum_add_distrib, apply_ite (starRingEnd ℂ), eq_comm] using h3
  rw [← hD, St_apply, ← map_neg]
  congr 1
  ext i k
  exact eq_neg_of_add_eq_zero_left (key i k)

lemma comp_fdS {E : Type u} {F V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (ε : E ≃L[ℝ] F) {P : F → V} (hd : DifferentiableAt ℝ P 0) {x : E} (h0 : ε x = 0) (v : E) :
    fderiv ℝ (fun y => P (ε y)) x v = fderiv ℝ P 0 (ε v) := by
  have h : HasFDerivAt P (fderiv ℝ P 0) (ε x) := by rw [h0]; exact hd.hasFDerivAt
  exact congrArg (fun L : E →L[ℝ] V => L v) (h.comp x (ε : E →L[ℝ] F).hasFDerivAt).fderiv

/-- `SU(3)` as an embedded homogeneous symmetric submanifold. -/
def datS (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] (ε : E ≃L[ℝ] ES0) :
    Dat VS E MS.{w} where
  j := jS
  emb := by
    let je : Mt ≃ₜ VS := ⟨jm.toEquiv, jm_cont, jm_symm_cont⟩
    exact (je.isEmbedding.comp Topology.IsEmbedding.subtypeVal).comp Homeomorph.ulift.isEmbedding
  e := ⟨⟨1, one_SU⟩⟩
  W := WS
  Wo := WS_open
  T := ε ⁻¹' TS
  To := TS_open.preimage ε.continuous
  Φ := fun x => ε.symm (PhS x)
  Ψ := fun y => PsS (ε y)
  hΦ := ε.symm.contDiff.comp_contDiffOn PhS_smooth
  hΨ := PsS_smooth.comp ε.contDiff.contDiffOn fun x hx => hx
  eW := by
    change 0 < ((1 : Mt) 0 0).re ∧ 0 < ((1 : Mt) 1 1).re
    simp
  Ψr := by
    intro y hy
    obtain ⟨h1, h2, h3⟩ := Ph_Ps (y := ε y) hy
    refine ⟨jS_mem (Ps_mem hy), ⟨h1, h2⟩, ?_⟩
    rw [h3]; exact ε.symm_apply_apply y
  Φr := by
    rintro ⟨⟨h, hh⟩⟩ ⟨h1, h2⟩
    obtain ⟨a1, a2⟩ := Ps_Ph hh h1 h2
    constructor
    · change ε (ε.symm _) ∈ TS
      rw [ε.apply_symm_apply]; exact a1
    · change PsS (ε (ε.symm _)) = _
      rw [ε.apply_symm_apply]; exact a2
  A := fun p => Lm p.down
  Ae := fun p => by
    change Lm p.down (jm 1) = jm p.down.1
    rw [Lm_apply, Matrix.mul_one]
  Ar := fun p x => jS_mem (SU.mul_mem p.down.2 x.down.2)
  Ar' := fun p x => jS_mem (SU.mul_mem (SU_H p.down.2) x.down.2)
  σ := St
  σe := by
    change St (jm 1) = jm 1
    rw [St_apply, conjTranspose_one]
  σσ := fun x => by
    obtain ⟨h, rfl⟩ := jm.surjective x
    rw [St_apply, St_apply, conjTranspose_conjTranspose]
  σr := fun x => jS_mem (SU_H x.down.2)
  σt := fun v => by
    have hd : DifferentiableAt ℝ PsS 0 :=
      (PsS_smooth.contDiffAt (TS_open.mem_nhds zero_TS)).differentiableAt (by simp)
    have h2 := comp_fdS ε hd (x := ε.symm (PhS (jS.{w} ⟨⟨1, one_SU⟩⟩)))
      (by rw [ε.apply_symm_apply]; exact PhS_one) v
    exact (congrArg St h2).trans ((PsS_t _).trans (congrArg Neg.neg h2.symm))

end Emb
end

/-! ## Part D3 -/

/-! The product `S^3 × S^5`. -/
noncomputable section
namespace Emb
open Set
open scoped ContDiff Topology RealInnerProductSpace

universe u v w

abbrev Eu (n : ℕ) : Type := EuclideanSpace ℝ (Fin n)

section one
variable {n : ℕ}

/-- Base point of the sphere. -/
def e0 (n : ℕ) : Eu (n + 1) := EuclideanSpace.single 0 1
lemma e0_norm : ‖e0 n‖ = 1 := by simp [e0]

/-- Reflection moving the base point to `p`. -/
def Rf (p : Eu (n + 1)) : Eu (n + 1) ≃ₗᵢ[ℝ] Eu (n + 1) := (ℝ ∙ (e0 n - p))ᗮ.reflection
lemma Rf_e {p : Eu (n + 1)} (hp : ‖p‖ = 1) : Rf p (e0 n) = p :=
  Submodule.reflection_sub (by rw [e0_norm, hp])

/-- Reflection at the base point. -/
def Sg (n : ℕ) : Eu (n + 1) ≃ₗᵢ[ℝ] Eu (n + 1) := (ℝ ∙ e0 n).reflection
lemma Sg_e : Sg n (e0 n) = e0 n :=
  Submodule.reflection_mem_subspace_eq_self (Submodule.mem_span_singleton_self _)
lemma Sg_perp {x : Eu (n + 1)} (h : inner ℝ (e0 n) x = 0) : Sg n x = -x :=
  Submodule.reflection_mem_subspace_orthogonalComplement_eq_neg
    (Submodule.mem_orthogonal_singleton_iff_inner_right.2 h)

/-- The projection forgetting the first coordinate. -/
def ph (n : ℕ) : Eu (n + 1) →L[ℝ] Eu n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => WithLp.toLp 2 fun i => x i.succ
      map_add' := fun x y => by ext i; simp
      map_smul' := fun r x => by ext i; simp }
/-- The inclusion with vanishing first coordinate. -/
def il (n : ℕ) : Eu n →L[ℝ] Eu (n + 1) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => WithLp.toLp 2 (Fin.cons 0 x)
      map_add' := fun x y => by ext i; refine Fin.cases ?_ (fun i => ?_) i <;> simp
      map_smul' := fun r x => by ext i; refine Fin.cases ?_ (fun i => ?_) i <;> simp }
lemma ph_apply (x : Eu (n + 1)) (i) : ph n x i = x i.succ := rfl
lemma il_zero (x : Eu n) : il n x 0 = 0 := rfl
lemma il_succ (x : Eu n) (i) : il n x (Fin.succ i) = x i := rfl
lemma e0_zero : e0 n 0 = 1 := by simp [e0]
lemma e0_succ (i : Fin n) : e0 n i.succ = 0 := by simp [e0]
lemma sq_split (x : Eu (n + 1)) : ‖x‖ ^ 2 = x 0 ^ 2 + ‖ph n x‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ]; rfl

/-- Graph parametrisation of the upper hemisphere. -/
def gr (n : ℕ) (y : Eu n) : Eu (n + 1) := √(1 - ‖y‖ ^ 2) • e0 n + il n y
lemma gr_zero (y : Eu n) : gr n y 0 = √(1 - ‖y‖ ^ 2) := by
  change √(1 - ‖y‖ ^ 2) * e0 n 0 + il n y 0 = _
  rw [e0_zero, il_zero]; ring
lemma ph_gr (y : Eu n) : ph n (gr n y) = y := by
  ext i
  change √(1 - ‖y‖ ^ 2) * e0 n i.succ + il n y i.succ = _
  rw [e0_succ, il_succ]; ring
lemma pos_of {y : Eu n} (h : ‖y‖ < 1) : 0 < 1 - ‖y‖ ^ 2 := by nlinarith [norm_nonneg y]
lemma gr_norm {y : Eu n} (h : ‖y‖ < 1) : ‖gr n y‖ = 1 := by
  have := sq_split (gr n y)
  rw [gr_zero, ph_gr, Real.sq_sqrt (pos_of h).le] at this
  have h2 : ‖gr n y‖ ^ 2 = 1 := by linarith
  nlinarith [norm_nonneg (gr n y)]
lemma gr_ph {x : Eu (n + 1)} (hx : ‖x‖ = 1) (h : 0 < x 0) : ‖ph n x‖ < 1 ∧ gr n (ph n x) = x := by
  have h1 := sq_split x
  rw [hx] at h1
  refine ⟨by nlinarith [norm_nonneg (ph n x)], ?_⟩
  ext i
  refine Fin.cases ?_ (fun i => ?_) i
  · rw [gr_zero, show 1 - ‖ph n x‖ ^ 2 = x 0 ^ 2 by linarith, Real.sqrt_sq h.le]
  · exact congrFun (congrArg WithLp.ofLp (ph_gr (ph n x))) i
lemma gr_smooth : ContDiffOn ℝ ∞ (gr n) (Metric.ball 0 1) := by
  intro y hy
  rw [mem_ball_zero_iff] at hy
  refine ContDiffAt.contDiffWithinAt ?_
  have h1 : ContDiffAt ℝ ∞ (fun y : Eu n => 1 - ‖y‖ ^ 2) y :=
    contDiffAt_const.sub (contDiff_norm_sq ℝ).contDiffAt
  have h2 : ContDiffAt ℝ ∞ (fun y : Eu n => √(1 - ‖y‖ ^ 2)) y := h1.sqrt (pos_of hy).ne'
  have h3 : ContDiffAt ℝ ∞ (fun y : Eu n => √(1 - ‖y‖ ^ 2) • e0 n) y := h2.smul contDiffAt_const
  exact h3.add (il n).contDiff.contDiffAt
lemma gr_e : gr n 0 = e0 n := by simp [gr]
lemma ph_e0 : ph n (e0 n) = 0 := by rw [← gr_e, ph_gr]
lemma gr_d : DifferentiableAt ℝ (gr n) 0 :=
  (gr_smooth.contDiffAt (Metric.ball_mem_nhds _ one_pos)).differentiableAt (by simp)
/-- The tangent space at the base point is orthogonal to it. -/
lemma gr_t (v : Eu n) : Sg n (fderiv ℝ (gr n) 0 v) = -fderiv ℝ (gr n) 0 v := by
  apply Sg_perp
  have hd : HasFDerivAt (gr n) (fderiv ℝ (gr n) 0) 0 :=
    ((gr_smooth.contDiffAt (Metric.ball_mem_nhds _ one_pos)).differentiableAt (by simp)).hasFDerivAt
  have h1 := hd.inner ℝ hd
  have h2 : (fun y : Eu n => inner ℝ (gr n y) (gr n y)) =ᶠ[𝓝 0] fun _ => (1 : ℝ) := by
    filter_upwards [Metric.ball_mem_nhds (0 : Eu n) one_pos] with y hy
    rw [real_inner_self_eq_norm_sq, gr_norm (mem_ball_zero_iff.1 hy)]; norm_num
  have h3 := (h1.congr_of_eventuallyEq h2.symm).unique (hasFDerivAt_const (1 : ℝ) (0 : Eu n))
  have h4 := congrArg (fun L : Eu n →L[ℝ] ℝ => L v) h3
  simp only [ContinuousLinearMap.comp_apply, fderivInnerCLM_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.zero_apply] at h4
  rw [gr_e, real_inner_comm (e0 n)] at h4
  linarith

end one

/-- Ambient space of the product. -/
abbrev VP : Type := WithLp 2 (Eu 4 × Eu 6)

/-- Product of two isometries. -/
def prI (A : Eu 4 ≃ₗᵢ[ℝ] Eu 4) (B : Eu 6 ≃ₗᵢ[ℝ] Eu 6) : VP ≃ₗᵢ[ℝ] VP where
  toLinearEquiv := (WithLp.linearEquiv 2 ℝ (Eu 4 × Eu 6)).trans
    ((A.toLinearEquiv.prodCongr B.toLinearEquiv).trans (WithLp.linearEquiv 2 ℝ (Eu 4 × Eu 6)).symm)
  norm_map' x := by
    change ‖(WithLp.toLp 2 (A x.fst, B x.snd) : VP)‖ = ‖x‖
    rw [WithLp.prod_norm_eq_of_L2, WithLp.prod_norm_eq_of_L2]
    simp

lemma prI_apply (A B) (a : Eu 4) (b : Eu 6) :
    prI A B (WithLp.toLp 2 (a, b)) = WithLp.toLp 2 (A a, B b) := rfl
lemma prI_symm_apply (A B) (a : Eu 4) (b : Eu 6) :
    (prI A B).symm (WithLp.toLp 2 (a, b)) = WithLp.toLp 2 (A.symm a, B.symm b) := rfl

abbrev Sp (n : ℕ) : Type := {x : Eu (n + 1) // ‖x‖ = 1}
/-- The product of spheres, in any universe. -/
abbrev PS : Type w := ULift.{w} (Sp 3 × Sp 5)

/-- The embedding. -/
def jP (x : PS.{w}) : VP := WithLp.toLp 2 (x.down.1.1, x.down.2.1)
lemma jP_mem {a : Eu 4} {b : Eu 6} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    (WithLp.toLp 2 (a, b) : VP) ∈ range jP.{w} := ⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, rfl⟩

abbrev EP0 : Type := Eu 3 × Eu 5

/-- Chart and parametrisation. -/
def PhP (x : VP) : EP0 := (ph 3 x.fst, ph 5 x.snd)
def PsP (y : EP0) : VP := WithLp.toLp 2 (gr 3 y.1, gr 5 y.2)

lemma toLp_smooth : ContDiff ℝ ∞ (fun x : Eu 4 × Eu 6 => (WithLp.toLp 2 x : VP)) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ (Eu 4) (Eu 6)).symm.contDiff
lemma ofLp_smooth : ContDiff ℝ ∞ (fun x : VP => (x.ofLp : Eu 4 × Eu 6)) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ (Eu 4) (Eu 6)).contDiff

lemma PsP_smooth : ContDiffOn ℝ ∞ PsP (Metric.ball 0 1 ×ˢ Metric.ball 0 1) := by
  refine toLp_smooth.comp_contDiffOn (ContDiffOn.prodMk ?_ ?_)
  · exact gr_smooth.comp contDiff_fst.contDiffOn fun x hx => hx.1
  · exact gr_smooth.comp contDiff_snd.contDiffOn fun x hx => hx.2

lemma prod_fd {E₁ E₂ V₁ V₂ : Type} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [NormedAddCommGroup V₁] [NormedSpace ℝ V₁]
    [NormedAddCommGroup V₂] [NormedSpace ℝ V₂] {g₁ : E₁ → V₁} {g₂ : E₂ → V₂}
    (h1 : DifferentiableAt ℝ g₁ 0) (h2 : DifferentiableAt ℝ g₂ 0) (v : E₁ × E₂) :
    fderiv ℝ (fun y : E₁ × E₂ => (WithLp.toLp 2 (g₁ y.1, g₂ y.2) : WithLp 2 (V₁ × V₂))) 0 v =
      WithLp.toLp 2 (fderiv ℝ g₁ 0 v.1, fderiv ℝ g₂ 0 v.2) := by
  have k1 : HasFDerivAt g₁ (fderiv ℝ g₁ 0) (0 : E₁ × E₂).1 := h1.hasFDerivAt
  have k2 : HasFDerivAt g₂ (fderiv ℝ g₂ 0) (0 : E₁ × E₂).2 := h2.hasFDerivAt
  have k3 := (k1.comp (0 : E₁ × E₂) hasFDerivAt_fst).prodMk (k2.comp (0 : E₁ × E₂) hasFDerivAt_snd)
  have k4 := ((WithLp.prodContinuousLinearEquiv 2 ℝ V₁ V₂).symm :
    (V₁ × V₂) →L[ℝ] WithLp 2 (V₁ × V₂)).hasFDerivAt.comp (0 : E₁ × E₂) k3
  exact congrArg (fun L : (E₁ × E₂) →L[ℝ] WithLp 2 (V₁ × V₂) => L v) k4.fderiv

lemma comp_fd {E : Type u} {F V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (ε : E ≃L[ℝ] F) {P : F → V} (hd : DifferentiableAt ℝ P 0) {x : E} (h0 : ε x = 0) (v : E) :
    fderiv ℝ (fun y => P (ε y)) x v = fderiv ℝ P 0 (ε v) := by
  have h : HasFDerivAt P (fderiv ℝ P 0) (ε x) := by rw [h0]; exact hd.hasFDerivAt
  exact congrArg (fun L : E →L[ℝ] V => L v) (h.comp x (ε : E →L[ℝ] F).hasFDerivAt).fderiv

lemma PsP_t (v : EP0) : prI (Sg 3) (Sg 5) (fderiv ℝ PsP 0 v) = -fderiv ℝ PsP 0 v := by
  have h5 : fderiv ℝ PsP 0 v =
      WithLp.toLp 2 (fderiv ℝ (gr 3) 0 v.1, fderiv ℝ (gr 5) 0 v.2) := prod_fd gr_d gr_d v
  rw [h5, prI_apply, gr_t, gr_t]; rfl

lemma PhP_e : PhP (jP.{w} ⟨⟨e0 3, e0_norm⟩, ⟨e0 5, e0_norm⟩⟩) = 0 := Prod.ext ph_e0 ph_e0
lemma PsP_d : DifferentiableAt ℝ PsP 0 :=
  (PsP_smooth.contDiffAt ((Metric.isOpen_ball.prod Metric.isOpen_ball).mem_nhds
    ⟨Metric.mem_ball_self one_pos, Metric.mem_ball_self one_pos⟩)).differentiableAt (by simp)

/-- The product of spheres as an embedded homogeneous symmetric submanifold. -/
def datP (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] (ε : E ≃L[ℝ] EP0) :
    Dat VP E PS.{w} where
  j := jP
  emb := by
    have h1 : Topology.IsEmbedding (fun x : Sp 3 × Sp 5 => (x.1.1, x.2.1)) :=
      Topology.IsEmbedding.subtypeVal.prodMap Topology.IsEmbedding.subtypeVal
    exact ((WithLp.prodContinuousLinearEquiv 2 ℝ (Eu 4) (Eu 6)).symm.toHomeomorph.isEmbedding.comp
      h1).comp Homeomorph.ulift.isEmbedding
  e := ⟨⟨e0 3, e0_norm⟩, ⟨e0 5, e0_norm⟩⟩
  W := {x : VP | 0 < x.fst 0 ∧ 0 < x.snd 0}
  Wo := by
    have hc := ofLp_smooth.continuous
    have c1 : Continuous fun x : VP => x.fst 0 :=
      (EuclideanSpace.proj (0 : Fin 4) : Eu 4 →L[ℝ] ℝ).continuous.comp (continuous_fst.comp hc)
    have c2 : Continuous fun x : VP => x.snd 0 :=
      (EuclideanSpace.proj (0 : Fin 6) : Eu 6 →L[ℝ] ℝ).continuous.comp (continuous_snd.comp hc)
    exact (isOpen_lt continuous_const c1).inter (isOpen_lt continuous_const c2)
  T := ε ⁻¹' (Metric.ball 0 1 ×ˢ Metric.ball 0 1)
  To := (Metric.isOpen_ball.prod Metric.isOpen_ball).preimage ε.continuous
  Φ := fun x => ε.symm (PhP x)
  Ψ := fun y => PsP (ε y)
  hΦ := by
    refine (ε.symm.contDiff.comp ?_).contDiffOn
    exact ((ph 3).contDiff.comp (contDiff_fst.comp ofLp_smooth)).prodMk
      ((ph 5).contDiff.comp (contDiff_snd.comp ofLp_smooth))
  hΨ := PsP_smooth.comp ε.contDiff.contDiffOn fun x hx => hx
  eW := by
    change (0 : ℝ) < e0 3 0 ∧ (0 : ℝ) < e0 5 0
    rw [e0_zero, e0_zero]; exact ⟨one_pos, one_pos⟩
  Ψr := by
    rintro y ⟨h1, h2⟩
    rw [mem_ball_zero_iff] at h1 h2
    refine ⟨jP_mem (gr_norm h1) (gr_norm h2), ⟨?_, ?_⟩, ?_⟩
    · change 0 < gr 3 (ε y).1 0
      rw [gr_zero]; exact Real.sqrt_pos.2 (pos_of h1)
    · change 0 < gr 5 (ε y).2 0
      rw [gr_zero]; exact Real.sqrt_pos.2 (pos_of h2)
    · change ε.symm (ph 3 (gr 3 (ε y).1), ph 5 (gr 5 (ε y).2)) = y
      rw [ph_gr, ph_gr]; exact ε.symm_apply_apply y
  Φr := by
    rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ ⟨h1, h2⟩
    obtain ⟨a1, a2⟩ := gr_ph ha h1
    obtain ⟨b1, b2⟩ := gr_ph hb h2
    constructor
    · change ε (ε.symm (ph 3 a, ph 5 b)) ∈ Metric.ball (0 : Eu 3) 1 ×ˢ Metric.ball (0 : Eu 5) 1
      rw [ε.apply_symm_apply]
      exact ⟨mem_ball_zero_iff.2 a1, mem_ball_zero_iff.2 b1⟩
    · change PsP (ε (ε.symm (ph 3 a, ph 5 b))) = _
      rw [ε.apply_symm_apply]
      change (WithLp.toLp 2 (gr 3 (ph 3 a), gr 5 (ph 5 b)) : VP) = _
      rw [a2, b2]; rfl
  A := fun p => prI (Rf p.down.1.1) (Rf p.down.2.1)
  Ae := fun p => by
    change (WithLp.toLp 2 (Rf p.down.1.1 (e0 3), Rf p.down.2.1 (e0 5)) : VP) = _
    rw [Rf_e p.down.1.2, Rf_e p.down.2.2]; rfl
  Ar := fun p x => by
    refine jP_mem (a := Rf p.down.1.1 x.down.1.1) (b := Rf p.down.2.1 x.down.2.1) ?_ ?_
    · rw [LinearIsometryEquiv.norm_map]; exact x.down.1.2
    · rw [LinearIsometryEquiv.norm_map]; exact x.down.2.2
  Ar' := fun p x => by
    refine jP_mem (a := (Rf p.down.1.1).symm x.down.1.1) (b := (Rf p.down.2.1).symm x.down.2.1) ?_ ?_
    · rw [LinearIsometryEquiv.norm_map]; exact x.down.1.2
    · rw [LinearIsometryEquiv.norm_map]; exact x.down.2.2
  σ := prI (Sg 3) (Sg 5)
  σe := by
    change (WithLp.toLp 2 (Sg 3 (e0 3), Sg 5 (e0 5)) : VP) = _
    rw [Sg_e, Sg_e]; rfl
  σσ := fun x => by
    change (WithLp.toLp 2 (Sg 3 (Sg 3 x.fst), Sg 5 (Sg 5 x.snd)) : VP) = _
    unfold Sg
    rw [Submodule.reflection_reflection, Submodule.reflection_reflection]; rfl
  σr := fun x => by
    refine jP_mem (a := Sg 3 x.down.1.1) (b := Sg 5 x.down.2.1) ?_ ?_
    · rw [LinearIsometryEquiv.norm_map]; exact x.down.1.2
    · rw [LinearIsometryEquiv.norm_map]; exact x.down.2.2
  σt := fun v => by
    have h2 := comp_fd ε PsP_d (x := ε.symm (PhP (jP.{w} ⟨⟨e0 3, e0_norm⟩, ⟨e0 5, e0_norm⟩⟩)))
      (by rw [PhP_e, map_zero, map_zero]) v
    exact (congrArg (prI (Sg 3) (Sg 5)) h2).trans ((PsP_t _).trans (congrArg Neg.neg h2.symm))

end Emb
end

/-! ## Part F1 -/

noncomputable section
namespace Emb
open Set Matrix Coh MO416713.SingChain
open scoped ContDiff Topology ComplexConjugate Manifold

universe u v w u₁ v₁ w₁ u₂ v₂ w₂

/-- If the zeroth cohomology is generated by the unit, the space is connected. -/
lemma conn_of_gen {X : Type} [TopologicalSpace X] [Nonempty X] (h : Gen (one : H ℤ 0 X)) :
    ConnectedSpace X := by
  haveI : PreconnectedSpace X := by
    rw [preconnectedSpace_iff_clopen]
    intro s hs
    by_contra hne
    obtain ⟨h1, h2⟩ := not_or.1 hne
    obtain ⟨a, ha⟩ := Set.nonempty_iff_ne_empty.2 h1
    obtain ⟨b, hb⟩ := (Set.ne_univ_iff_exists_notMem s).1 h2
    classical
    let f : X → ℤ := fun x => if x ∈ s then 1 else 0
    have hf : Continuous f := Continuous.if (fun a ha => by
      have h3 : a ∈ frontier s := ha
      rw [hs.frontier_eq] at h3; exact h3.elim) continuous_const continuous_const
    let φ : Co ℤ 0 X := fun σ => f (σ default)
    have hφ : d 0 φ = 0 := by
      funext σ
      rw [d_apply, Fin.sum_univ_two]
      haveI : PreconnectedSpace (StdSimp 1) :=
        isPreconnected_iff_preconnectedSpace.1 (convex_stdSimplex ℝ (Fin 2)).isPreconnected
      have hc : ∀ p q : StdSimp 1, f (σ p) = f (σ q) := fun p q =>
        PreconnectedSpace.constant inferInstance (hf.comp σ.continuous)
      have e : ∀ p q : StdSimp 1, (-1 : ℤ) ^ 0 * f (σ p) + (-1 : ℤ) ^ 1 * f (σ q) = 0 := fun p q => by
        rw [hc p q]; ring
      exact e _ _
    obtain ⟨r, hr⟩ := (gen_iff.1 h).2 (cls φ hφ)
    have hr' : cls φ hφ = cls (r • fun _ => 1) (by rw [map_smul, d_one, smul_zero]) := hr
    rw [cls_eq] at hr'
    have h0 := sub_eq_zero.1 ((Submodule.mem_bot _).1 hr')
    have ea := congrFun h0 (ContinuousMap.const _ a)
    have eb := congrFun h0 (ContinuousMap.const _ b)
    have ea' : f a = r * 1 := ea
    have eb' : f b = r * 1 := eb
    rw [← ea'] at eb'
    simp [f, ha, hb] at eb'
  exact ⟨‹_›⟩

/-- `SU(3)` and orthonormal pairs. -/
def hS : MS.{w} ≃ₜ V2 where
  toFun h := ⟨(fun i => h.down.1 i 0, fun i => h.down.1 i 1), by
    obtain ⟨a, b, c, -⟩ := SU_col h.down.2; exact ⟨a, b, c⟩⟩
  invFun p := ⟨⟨mk3 p.1.1 p.1.2, mk3_mem p.2.1 p.2.2.1 p.2.2.2⟩⟩
  left_inv h := ULift.down_injective (Subtype.ext (SU_col h.down.2).2.2.2)
  right_inv p := by
    refine Subtype.ext (Prod.ext ?_ ?_)
    · funext i; fin_cases i <;> rfl
    · funext i; fin_cases i <;> rfl
  continuous_toFun := by
    have he : Topology.IsEmbedding (fun h : MS.{w} => h.down.1) :=
      Topology.IsEmbedding.subtypeVal.comp Homeomorph.ulift.isEmbedding
    have hc : ∀ i k, Continuous fun h : MS.{w} => h.down.1 i k := fun i k =>
      (continuous_apply k).comp ((continuous_apply i).comp he.continuous)
    exact ((continuous_pi fun i => hc i 0).prodMk (continuous_pi fun i => hc i 1)).subtype_mk _
  continuous_invFun := by
    have hx : ∀ i, Continuous fun p : V2 => p.1.1 i := fun i =>
      (continuous_apply i).comp (continuous_fst.comp continuous_subtype_val)
    have hv : ∀ i, Continuous fun p : V2 => p.1.2 i := fun i =>
      (continuous_apply i).comp (continuous_snd.comp continuous_subtype_val)
    refine continuous_uliftUp.comp (Continuous.subtype_mk ?_ _)
    refine continuous_pi fun i => continuous_pi fun k => ?_
    fin_cases i <;> fin_cases k
    · exact hx 0
    · exact hv 0
    · exact Complex.continuous_conj.comp (((hx 1).mul (hv 2)).sub ((hx 2).mul (hv 1)))
    · exact hx 1
    · exact hv 1
    · exact Complex.continuous_conj.comp (((hx 2).mul (hv 0)).sub ((hx 0).mul (hv 2)))
    · exact hx 2
    · exact hv 2
    · exact Complex.continuous_conj.comp (((hx 0).mul (hv 1)).sub ((hx 1).mul (hv 0)))

instance : CompactSpace V2 := by
  refine isCompact_iff_compactSpace.1 (IsCompact.of_isClosed_subset
    (isCompact_closedBall (0 : (Fin 3 → ℂ) × (Fin 3 → ℂ)) 1) ?_ ?_)
  · refine IsClosed.inter (isClosed_eq (by fun_prop) (by fun_prop))
      (IsClosed.inter (isClosed_eq (by fun_prop) (by fun_prop)) (isClosed_eq (by fun_prop) (by fun_prop)))
  · have key : ∀ x : Fin 3 → ℂ, x 0 * conj (x 0) + x 1 * conj (x 1) + x 2 * conj (x 2) = 1 → ‖x‖ ≤ 1 := by
      intro x hx
      rw [← nsq, ← nsq, ← nsq] at hx
      have hx' : ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 + ‖x 2‖ ^ 2 = 1 := by exact_mod_cast hx
      rw [pi_norm_le_iff_of_nonneg zero_le_one]
      intro i
      have a0 := norm_nonneg (x 0)
      have a1 := norm_nonneg (x 1)
      have a2 := norm_nonneg (x 2)
      fin_cases i
      · change ‖x 0‖ ≤ 1; nlinarith
      · change ‖x 1‖ ≤ 1; nlinarith
      · change ‖x 2‖ ≤ 1; nlinarith
    rintro ⟨x, v⟩ ⟨h1, h2, -⟩
    rw [mem_closedBall_zero_iff, Prod.norm_def]
    exact max_le (key x h1) (key v h2)

/-- The two models of spheres. -/
def hSp (n : ℕ) : Sp n ≃ₜ Sph n where
  toFun x := ⟨x.1.ofLp, by
    have := EuclideanSpace.real_norm_sq_eq x.1
    rw [x.2] at this; rw [← this]; norm_num⟩
  invFun x := ⟨WithLp.toLp 2 x.1, by
    have := EuclideanSpace.real_norm_sq_eq (WithLp.toLp 2 x.1 : Eu (n + 1))
    rw [x.2] at this
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 (by rw [this]; norm_num)⟩
  left_inv x := rfl
  right_inv x := rfl
  continuous_toFun := ((PiLp.continuous_ofLp 2 _).comp continuous_subtype_val).subtype_mk _
  continuous_invFun := ((PiLp.continuous_toLp 2 _).comp continuous_subtype_val).subtype_mk _

def hP : PS.{w} ≃ₜ Sph 5 × Sph 3 :=
  Homeomorph.ulift.trans (((hSp 3).prodCongr (hSp 5)).trans (Homeomorph.prodComm _ _))

instance (n : ℕ) : CompactSpace (Sp n) := by
  have : {x : Eu (n + 1) | ‖x‖ = 1} = Metric.sphere 0 1 := by ext x; simp
  refine (isCompact_iff_compactSpace (s := {x : Eu (n + 1) | ‖x‖ = 1})).1 ?_
  rw [this]; exact isCompact_sphere _ _

instance (n : ℕ) : CompactSpace (Sph n) := (hSp n).compactSpace

/-- A positive answer would make `SU(3)` and `S^5 × S^3` homeomorphic. -/
lemma aux (H : type_of% @OMA.S_mo_363037.main.{u₁, v₁, w₁, u₂, v₂, w₂})
    {E₁ : Type u₁} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    {H₁ : Type v₁} [TopologicalSpace H₁] {J₁ : H₁ ≃ₜ E₁} {M₁ : Type w₁}
    {E₂ : Type u₂} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    {H₂ : Type v₂} [TopologicalSpace H₂] {J₂ : H₂ ≃ₜ E₂} {M₂ : Type w₂}
    (g₁ : Good J₁ M₁ V2) (g₂ : Good J₂ M₂ (Sph 5 × Sph 3))
    {x : Coh.H ℤ 3 V2} {y : Coh.H ℤ 5 V2} {x' : Coh.H ℤ 3 (Sph 5 × Sph 3)} {y' : Coh.H ℤ 5 (Sph 5 × Sph 3)}
    (hx : Ext35 ℤ V2 x y) (hy : Ext35 ℤ (Sph 5 × Sph 3) x' y') : False := by
  obtain ⟨m1, cs1, a1, a2, a3, r1, a4, a5, s1, ⟨h1⟩⟩ := g₁
  obtain ⟨m2, cs2, b1, b2, b3, r2, b4, b5, s2, ⟨h2⟩⟩ := g₂
  obtain ⟨φ⟩ := @H _ _ _ _ _ _ (Dat.mc J₁) _ _ m1 cs1 a1 a2 a3 r1 a4 a5
    _ _ _ _ _ _ (Dat.mc J₂) _ _ m2 cs2 b1 b2 b3 r2 b4 b5 s1 s2 (iso_of_ext35 h1 h2 hx hy)
  exact not_homeo.false (h1.symm.trans (φ.toHomeomorph.trans h2))

/-- The negative answer. -/
theorem final : ¬ (type_of% @OMA.S_mo_363037.main.{u₁, v₁, w₁, u₂, v₂, w₂}) := by
  intro H
  obtain ⟨-, ⟨s, hs⟩, -⟩ := sph3 (R := ℤ)
  obtain ⟨x, y, hx, -⟩ := ext35_V2 hs
  obtain ⟨y', hy⟩ := ext35_prod hs
  haveI : Nonempty V2 := ⟨hS.{0} ⟨⟨1, one_SU⟩⟩⟩
  haveI : Nonempty (Sph 5 × Sph 3) := ⟨(bpt 5, bpt 3)⟩
  haveI c1 := conn_of_gen hx.g0
  haveI c2 := conn_of_gen hy.g0
  haveI : ConnectedSpace MS.{w₁} := hS.{w₁}.symm.surjective.connectedSpace hS.{w₁}.symm.continuous
  haveI : ConnectedSpace PS.{w₂} := hP.{w₂}.symm.surjective.connectedSpace hP.{w₂}.symm.continuous
  haveI : CompactSpace MS.{w₁} := hS.{w₁}.symm.compactSpace
  haveI : CompactSpace PS.{w₂} := hP.{w₂}.symm.compactSpace
  haveI : T2Space MS.{w₁} := hS.{w₁}.isEmbedding.t2Space
  haveI : T2Space PS.{w₂} := hP.{w₂}.isEmbedding.t2Space
  let ε₁ : ULift.{u₁} ES0 ≃L[ℝ] ES0 := ContinuousLinearEquiv.ulift
  let ε₂ : ULift.{u₂} EP0 ≃L[ℝ] EP0 := ContinuousLinearEquiv.ulift
  haveI : FiniteDimensional ℝ (ULift.{u₁} ES0) := LinearEquiv.finiteDimensional ε₁.symm.toLinearEquiv
  haveI : FiniteDimensional ℝ (ULift.{u₂} EP0) := LinearEquiv.finiteDimensional ε₂.symm.toLinearEquiv
  let J₁ : ULift.{v₁} ES0 ≃ₜ ULift.{u₁} ES0 := Homeomorph.ulift.trans Homeomorph.ulift.symm
  let J₂ : ULift.{v₂} EP0 ≃ₜ ULift.{u₂} EP0 := Homeomorph.ulift.trans Homeomorph.ulift.symm
  exact aux H ((datS.{u₁, w₁} _ ε₁).pack J₁ hS.{w₁}) ((datP.{u₂, w₂} _ ε₂).pack J₂ hP.{w₂}) hx hy

end Emb
end

/-- The answer is negative: `SU(3)` and `S^3 × S^5`. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_363037.main) := Emb.final
