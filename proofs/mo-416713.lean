import OMAStatements.S_mo_416713


/-!
# Concrete Singular Chain Complex, Homology Isomorphism, Homotopy Invariance, and Directed Unions

Establishes a natural isomorphism between `OMA.S_mo_416713.H k X` and the concrete `ℤ`-module
quotient `Hconc k X = Cycles k X ⧸ Boundaries k X` built on `Finsupp (C(stdSimplex ℝ (Fin (k + 1)), X)) ℤ`.
Also provides homotopy invariance, reduced homology `Htilde`, the acyclicity characterization,
and compatibility with countable monotone open exhaustions.
-/

noncomputable section

namespace MO416713.SingChain

open CategoryTheory CategoryTheory.Limits TopologicalSpace Set Filter OMA.S_mo_416713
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

/-- The `ℤ`-submodule of singular `k`-cycles in `SChain k X`. -/
def Cycles (k : ℕ) (X : Type) [TopologicalSpace X] : Submodule ℤ (SChain k X) :=
  match k with
  | 0 => ⊤
  | k' + 1 => LinearMap.ker (singBoundary k' X)

lemma mem_cycles_zero {X : Type} [TopologicalSpace X] (c : SChain 0 X) :
    c ∈ Cycles 0 X := trivial

lemma mem_cycles_succ {k : ℕ} {X : Type} [TopologicalSpace X] (c : SChain (k + 1) X) :
    c ∈ Cycles (k + 1) X ↔ singBoundary k X c = 0 := Iff.rfl

/-- Boundary map landing inside `Cycles k X`. -/
def boundaryToCycles (k : ℕ) (X : Type) [TopologicalSpace X] :
    SChain (k + 1) X →ₗ[ℤ] Cycles k X :=
  LinearMap.codRestrict (Cycles k X) (singBoundary k X) fun c => by
    cases k with
    | zero => trivial
    | succ k' =>
      change singBoundary k' X (singBoundary (k' + 1) X c) = 0
      exact LinearMap.congr_fun (singBoundary_comp_singBoundary k' X) c

/-- The `ℤ`-submodule of `k`-boundaries inside `Cycles k X`. -/
def Boundaries (k : ℕ) (X : Type) [TopologicalSpace X] : Submodule ℤ (Cycles k X) :=
  LinearMap.range (boundaryToCycles k X)

/-- Concrete `k`-th singular homology `ℤ`-module. -/
abbrev Hconc (k : ℕ) (X : Type) [TopologicalSpace X] : Type :=
  Cycles k X ⧸ Boundaries k X

/-- Map on cycles induced by `g : C(X, Y)`. -/
def cyclesPush (k : ℕ) {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (g : C(X, Y)) : Cycles k X →ₗ[ℤ] Cycles k Y :=
  LinearMap.codRestrict (Cycles k Y) ((singPush k g).comp (Cycles k X).subtype) fun ⟨c, hc⟩ => by
    cases k with
    | zero => trivial
    | succ k' =>
      change singBoundary k' Y (singPush (k' + 1) g c) = 0
      rw [← LinearMap.comp_apply, singBoundary_comp_singPush, LinearMap.comp_apply]
      have h0 : singBoundary k' X c = 0 := hc
      rw [h0, map_zero]

/-- Map on concrete singular homology induced by `g : C(X, Y)`. -/
def HconcMap (k : ℕ) {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (g : C(X, Y)) : Hconc k X →ₗ[ℤ] Hconc k Y :=
  Submodule.mapQ (Boundaries k X) (Boundaries k Y) (cyclesPush k g) (by
    rintro _ ⟨c, rfl⟩
    refine ⟨singPush (k + 1) g c, ?_⟩
    apply Subtype.ext
    change singBoundary k Y (singPush (k + 1) g c) = singPush k g (singBoundary k X c)
    exact LinearMap.congr_fun (singBoundary_comp_singPush k g) c)

@[simp]
lemma HconcMap_mk (k : ℕ) {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (g : C(X, Y)) (z : Cycles k X) :
    HconcMap k g (Submodule.Quotient.mk z) = Submodule.Quotient.mk (cyclesPush k g z) := rfl

lemma HconcMap_id (k : ℕ) (X : Type) [TopologicalSpace X] :
    HconcMap k (ContinuousMap.id X) = LinearMap.id := by
  ext ⟨z, hz⟩
  apply congrArg Submodule.Quotient.mk
  apply Subtype.ext
  change singPush k (ContinuousMap.id X) z = z
  simp

lemma HconcMap_comp (k : ℕ) {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (g : C(Y, Z)) (f : C(X, Y)) :
    HconcMap k (g.comp f) = (HconcMap k g).comp (HconcMap k f) := by
  ext ⟨z, hz⟩
  apply congrArg Submodule.Quotient.mk
  apply Subtype.ext
  change singPush k (g.comp f) z = singPush k g (singPush k f z)
  rw [singPush_comp]
  rfl

/-- Characterization of when a cycle vanishes in `Hconc k X`. -/
lemma mk_eq_zero_iff {k : ℕ} {X : Type} [TopologicalSpace X] (z : Cycles k X) :
    (Submodule.Quotient.mk z : Hconc k X) = 0 ↔
      ∃ c : SChain (k + 1) X, singBoundary k X c = z.1 := by
  rw [Submodule.Quotient.mk_eq_zero]
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨c, congrArg Subtype.val hc⟩
  · rintro ⟨c, hc⟩
    exact ⟨c, Subtype.ext hc⟩

lemma down_prev (k : ℕ) : (ComplexShape.down ℕ).prev k = k + 1 :=
  (ComplexShape.down ℕ).prev_eq' (rfl : k + 1 = k + 1)

lemma down_next (k : ℕ) : (ComplexShape.down ℕ).next k = k - 1 := by
  cases k with
  | zero =>
    exact (ComplexShape.down ℕ).next_eq_self 0 (fun h => by
      change (ComplexShape.down ℕ).next 0 + 1 = 0 at h; omega)
  | succ k' =>
    exact (ComplexShape.down ℕ).next_eq' (rfl : k' + 1 = k' + 1)

/-- Exact short complex at degree `k` of `concreteComplex X` without `prev`/`next` casts. -/
abbrev concreteSc (k : ℕ) (X : Type) [TopologicalSpace X] : ShortComplex (ModuleCat.{0} ℤ) :=
  (concreteComplex X).sc' (k + 1) k (k - 1)

lemma concreteSc_K_eq (k : ℕ) (X : Type) [TopologicalSpace X] :
    LinearMap.ker (ModuleCat.Hom.hom (concreteSc k X).g) = Cycles k X := by
  cases k with
  | zero =>
    ext x
    have hg : (concreteSc 0 X).g = 0 := (concreteComplex X).shape 0 0 (by simp)
    rw [LinearMap.mem_ker, hg]
    exact ⟨fun _ => trivial, fun _ => rfl⟩
  | succ k' =>
    ext x
    simp only [LinearMap.mem_ker, Cycles]
    have hd : (concreteSc (k' + 1) X).g = ModuleCat.ofHom (singBoundary k' X) := by
      change (concreteComplex X).d (k' + 1) k' = ModuleCat.ofHom (singBoundary k' X)
      simp [concreteComplex]
    rw [hd]
    rfl

/-- Explicit isomorphism from `(concreteSc k X).moduleCatLeftHomologyData.H` to `Hconc k X`. -/
def scHomologyEquiv (k : ℕ) (X : Type) [TopologicalSpace X] :
    (concreteSc k X).moduleCatLeftHomologyData.H ≃ₗ[ℤ] Hconc k X :=
  Submodule.Quotient.equiv
    (concreteSc k X).moduleCatToCycles.range
    (Boundaries k X)
    (LinearEquiv.ofEq _ _ (concreteSc_K_eq k X))
    (by
      have hf : (concreteSc k X).f = ModuleCat.ofHom (singBoundary k X) := by
        change (concreteComplex X).d (k + 1) k = ModuleCat.ofHom (singBoundary k X)
        simp [concreteComplex]
      ext ⟨z, hz⟩
      simp only [Submodule.mem_map, LinearMap.mem_range, Boundaries]
      constructor
      · rintro ⟨_, ⟨c, rfl⟩, hc⟩
        refine ⟨c, ?_⟩
        apply Subtype.ext
        have hval : ((concreteSc k X).moduleCatToCycles c).1 = z :=
          congrArg Subtype.val hc
        change singBoundary k X c = z
        rw [← hval]
        change singBoundary k X c = (ModuleCat.Hom.hom (concreteSc k X).f) c
        rw [hf]; rfl
      · rintro ⟨c, hc⟩
        refine ⟨(concreteSc k X).moduleCatToCycles c, ⟨c, rfl⟩, ?_⟩
        apply Subtype.ext
        change ((concreteSc k X).moduleCatToCycles c).1 = z
        have hval : singBoundary k X c = z := congrArg Subtype.val hc
        rw [← hval]
        change (ModuleCat.Hom.hom (concreteSc k X).f) c = singBoundary k X c
        rw [hf]; rfl)

/-- Natural isomorphism `(concreteComplex X).homology k ≅ ModuleCat.of ℤ (Hconc k X)`. -/
def concreteHomologyIso (k : ℕ) (X : Type) [TopologicalSpace X] :
    (concreteComplex X).homology k ≅ ModuleCat.of ℤ (Hconc k X) :=
  ((concreteComplex X).homologyIsoSc' (k + 1) k (k - 1) (down_prev k) (down_next k)) ≪≫
    (concreteSc k X).moduleCatHomologyIso ≪≫
    (scHomologyEquiv k X).toModuleIso

lemma concreteHomologyIso_naturality (k : ℕ) {X Y : Type}
    [TopologicalSpace X] [TopologicalSpace Y] (g : C(X, Y)) :
    HomologicalComplex.homologyMap (concreteComplexMap g) k ≫ (concreteHomologyIso k Y).hom =
      (concreteHomologyIso k X).hom ≫ ModuleCat.ofHom (HconcMap k g) := by
  have hprev := down_prev k
  have hnext := down_next k
  rw [← cancel_epi ((concreteComplex X).homologyπ k)]
  rw [HomologicalComplex.homologyπ_naturality_assoc]
  have hi_eq : ∀ (Z : Type) [TopologicalSpace Z] (c : (concreteComplex Z).cycles k),
      ((concreteSc k Z).moduleCatCyclesIso.hom
        (((concreteComplex Z).cyclesIsoSc' (k + 1) k (k - 1) hprev hnext).hom c)).1 =
        (concreteComplex Z).iCycles k c := by
    intro Z _ c
    have h1 := ShortComplex.moduleCatCyclesIso_hom_i_assoc_apply (concreteSc k Z) (𝟙 _)
      (((concreteComplex Z).cyclesIsoSc' (k + 1) k (k - 1) hprev hnext).hom c)
    simp only [CategoryTheory.ConcreteCategory.id_apply] at h1
    have h2 := congrArg (fun φ => φ
        (((concreteComplex Z).cyclesIsoSc' (k + 1) k (k - 1) hprev hnext).hom c))
      ((concreteComplex Z).cyclesIsoSc'_inv_iCycles (k + 1) k (k - 1) hprev hnext)
    simp only [CategoryTheory.ConcreteCategory.comp_apply] at h2
    have h3 : (((concreteComplex Z).cyclesIsoSc' (k + 1) k (k - 1) hprev hnext).inv
        (((concreteComplex Z).cyclesIsoSc' (k + 1) k (k - 1) hprev hnext).hom c)) = c := by
      have hinv := congrArg (fun φ => φ c)
        ((concreteComplex Z).cyclesIsoSc' (k + 1) k (k - 1) hprev hnext).hom_inv_id
      simp only [CategoryTheory.ConcreteCategory.comp_apply,
        CategoryTheory.ConcreteCategory.id_apply] at hinv
      exact hinv
    rw [h3] at h2
    exact h1.trans h2.symm
  have hstep : ∀ (Z : Type) [TopologicalSpace Z] (c : (concreteComplex Z).cycles k),
      (concreteHomologyIso k Z).hom ((concreteComplex Z).homologyπ k c) =
        Submodule.Quotient.mk ⟨(concreteComplex Z).iCycles k c, by
          rw [← hi_eq Z c, ← concreteSc_K_eq k Z]
          exact ((concreteSc k Z).moduleCatCyclesIso.hom
            (((concreteComplex Z).cyclesIsoSc' (k + 1) k (k - 1) hprev hnext).hom c)).2⟩ := by
    intro Z _ c
    have h1 : ((concreteComplex Z).homologyIsoSc' (k + 1) k (k - 1) hprev hnext).hom
        ((concreteComplex Z).homologyπ k c) =
        (concreteSc k Z).homologyπ
          (((concreteComplex Z).cyclesIsoSc' (k + 1) k (k - 1) hprev hnext).hom c) := by
      have hcomm := (concreteComplex Z).π_homologyIsoSc'_inv (k + 1) k (k - 1) hprev hnext
      have hcomm2 : (concreteSc k Z).homologyπ =
          ((concreteComplex Z).cyclesIsoSc' (k + 1) k (k - 1) hprev hnext).inv ≫
            (concreteComplex Z).homologyπ k ≫
            ((concreteComplex Z).homologyIsoSc' (k + 1) k (k - 1) hprev hnext).hom := by
        rw [← Category.assoc, ← hcomm, Category.assoc, Iso.inv_hom_id, Category.comp_id]
      have happ := congrArg (fun φ => φ
          (((concreteComplex Z).cyclesIsoSc' (k + 1) k (k - 1) hprev hnext).hom c)) hcomm2
      have hinv := congrArg (fun φ => φ c)
        ((concreteComplex Z).cyclesIsoSc' (k + 1) k (k - 1) hprev hnext).hom_inv_id
      simp only [CategoryTheory.ConcreteCategory.comp_apply,
        CategoryTheory.ConcreteCategory.id_apply] at happ hinv
      rw [hinv] at happ
      exact happ.symm
    change (scHomologyEquiv k Z)
      ((concreteSc k Z).moduleCatHomologyIso.hom
        (((concreteComplex Z).homologyIsoSc' (k + 1) k (k - 1) hprev hnext).hom
          ((concreteComplex Z).homologyπ k c))) = _
    rw [h1, ShortComplex.π_moduleCatCyclesIso_hom_apply]
    change (scHomologyEquiv k Z) (Submodule.Quotient.mk _) = _
    apply congrArg Submodule.Quotient.mk
    exact Subtype.ext (hi_eq Z c)
  apply ModuleCat.hom_ext
  ext c
  change (concreteHomologyIso k Y).hom ((concreteComplex Y).homologyπ k
      (HomologicalComplex.cyclesMap (concreteComplexMap g) k c)) =
    HconcMap k g ((concreteHomologyIso k X).hom ((concreteComplex X).homologyπ k c))
  rw [hstep Y, hstep X, HconcMap_mk]
  apply congrArg Submodule.Quotient.mk
  apply Subtype.ext
  have hic := congrArg (fun φ => φ c)
    (HomologicalComplex.cyclesMap_i (concreteComplexMap g) k)
  exact hic

/-- Master natural isomorphism `H k X ≅ ModuleCat.of ℤ (Hconc k X)`. -/
def isoHconc (k : ℕ) (X : Type) [TopologicalSpace X] :
    H k X ≅ ModuleCat.of ℤ (Hconc k X) :=
  ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℤ) (ComplexShape.down ℕ) k).mapIso
      (singComplexIso X)) ≪≫ concreteHomologyIso k X

lemma isoHconc_naturality (k : ℕ) {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (g : C(X, Y)) :
    hmap k g ≫ (isoHconc k Y).hom = (isoHconc k X).hom ≫ ModuleCat.ofHom (HconcMap k g) := by
  dsimp [isoHconc, hmap]
  change HomologicalComplex.homologyMap (mathlibComplexMap g) k ≫
      (HomologicalComplex.homologyMap (singComplexIso Y).hom k ≫ (concreteHomologyIso k Y).hom) =
    (HomologicalComplex.homologyMap (singComplexIso X).hom k ≫ (concreteHomologyIso k X).hom) ≫
      ModuleCat.ofHom (HconcMap k g)
  rw [← Category.assoc, ← HomologicalComplex.homologyMap_comp, singComplexIso_naturality,
    HomologicalComplex.homologyMap_comp, Category.assoc, concreteHomologyIso_naturality,
    Category.assoc]

lemma hmap_comp (k : ℕ) {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (g : C(Y, Z)) (f : C(X, Y)) :
    hmap k (g.comp f) = hmap k f ≫ hmap k g := by
  exact Functor.map_comp
    ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj (ModuleCat.of ℤ ℤ))
    (TopCat.ofHom f) (TopCat.ofHom g)

lemma isIso_hmap_iff_bijective (k : ℕ) {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (g : C(X, Y)) :
    IsIso (hmap k g) ↔ Function.Bijective (HconcMap k g) := by
  have hnat := isoHconc_naturality k g
  have heq : hmap k g = (isoHconc k X).hom ≫ ModuleCat.ofHom (HconcMap k g) ≫ (isoHconc k Y).inv := by
    rw [← Category.assoc, ← hnat, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [heq]
  constructor
  · intro h
    have h2 : IsIso (ModuleCat.ofHom (HconcMap k g)) := by
      have h3 : ModuleCat.ofHom (HconcMap k g) =
          (isoHconc k X).inv ≫ ((isoHconc k X).hom ≫ ModuleCat.ofHom (HconcMap k g) ≫
            (isoHconc k Y).inv) ≫ (isoHconc k Y).hom := by simp
      rw [h3]
      infer_instance
    exact (ConcreteCategory.isIso_iff_bijective (ModuleCat.ofHom (HconcMap k g))).mp h2
  · intro hbij
    have h2 : IsIso (ModuleCat.ofHom (HconcMap k g)) :=
      (ConcreteCategory.isIso_iff_bijective (ModuleCat.ofHom (HconcMap k g))).mpr hbij
    infer_instance

/-! ### Homotopy invariance -/

lemma hmap_eq_of_homotopic (k : ℕ) {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {f g : C(X, Y)} (h : ContinuousMap.Homotopy f g) :
    hmap k f = hmap k g :=
  TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor
    (f := TopCat.ofHom f) (g := TopCat.ofHom g) h (ModuleCat.of ℤ ℤ) k

lemma HconcMap_eq_of_homotopic (k : ℕ) {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {f g : C(X, Y)} (h : ContinuousMap.Homotopy f g) :
    HconcMap k f = HconcMap k g := by
  have hm := hmap_eq_of_homotopic k h
  have h1 := isoHconc_naturality k f
  have h2 := isoHconc_naturality k g
  rw [hm] at h1
  have h3 : ModuleCat.ofHom (HconcMap k f) = ModuleCat.ofHom (HconcMap k g) :=
    (cancel_epi (isoHconc k X).hom).mp (h1.symm.trans h2)
  exact ModuleCat.hom_ext_iff.mp h3

lemma isIso_hmap_of_homotopyEquiv (k : ℕ) {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (g : C(Y, X))
    (hleft : ContinuousMap.Homotopy (g.comp f) (ContinuousMap.id X))
    (hright : ContinuousMap.Homotopy (f.comp g) (ContinuousMap.id Y)) :
    IsIso (hmap k f) := by
  rw [isIso_hmap_iff_bijective]
  have hgf : (HconcMap k g).comp (HconcMap k f) = LinearMap.id := by
    rw [← HconcMap_comp, HconcMap_eq_of_homotopic k hleft, HconcMap_id]
  have hfg : (HconcMap k f).comp (HconcMap k g) = LinearMap.id := by
    rw [← HconcMap_comp, HconcMap_eq_of_homotopic k hright, HconcMap_id]
  refine ⟨Function.LeftInverse.injective (g := HconcMap k g) fun x => ?_,
          Function.RightInverse.surjective (g := HconcMap k g) fun y => ?_⟩
  · exact LinearMap.congr_fun hgf x
  · exact LinearMap.congr_fun hfg y

/-! ### Augmentation, Acyclicity, and Reduced Homology `Htilde` -/

/-- The unique continuous map to `PUnit`. -/
def toPUnit (X : Type) [TopologicalSpace X] : C(X, PUnit) :=
  ⟨fun _ => PUnit.unit, continuous_const⟩

/-- Acyclicity: the map to `PUnit` induces an isomorphism on all singular homology groups. -/
def Acyclic (X : Type) [TopologicalSpace X] : Prop :=
  ∀ k : ℕ, IsIso (hmap k (toPUnit X))

/-- Reduced concrete singular homology: `ker (H_k(X) → H_k(PUnit))`. -/
def Htilde (k : ℕ) (X : Type) [TopologicalSpace X] : Type :=
  LinearMap.ker (HconcMap k (toPUnit X))

instance (k : ℕ) (X : Type) [TopologicalSpace X] : AddCommGroup (Htilde k X) :=
  inferInstanceAs (AddCommGroup (LinearMap.ker (HconcMap k (toPUnit X))))

instance (k : ℕ) (X : Type) [TopologicalSpace X] : Module ℤ (Htilde k X) :=
  inferInstanceAs (Module ℤ (LinearMap.ker (HconcMap k (toPUnit X))))

/-- Map on reduced concrete homology induced by `g : C(X, Y)`. -/
def HtildeMap (k : ℕ) {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (g : C(X, Y)) : Htilde k X →ₗ[ℤ] Htilde k Y :=
  LinearMap.codRestrict _ ((HconcMap k g).comp (LinearMap.ker _).subtype) fun ⟨x, hx⟩ => by
    change HconcMap k (toPUnit Y) (HconcMap k g x) = 0
    rw [← LinearMap.comp_apply, ← HconcMap_comp]
    have hcomp : (toPUnit Y).comp g = toPUnit X := by ext _
    rw [hcomp]
    exact hx

lemma HtildeMap_id (k : ℕ) (X : Type) [TopologicalSpace X] :
    HtildeMap k (ContinuousMap.id X) = LinearMap.id := by
  apply LinearMap.ext
  rintro ⟨x, hx⟩
  apply Subtype.ext
  change HconcMap k (ContinuousMap.id X) x = x
  rw [HconcMap_id]; rfl

lemma HtildeMap_comp (k : ℕ) {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (g : C(Y, Z)) (f : C(X, Y)) :
    HtildeMap k (g.comp f) = (HtildeMap k g).comp (HtildeMap k f) := by
  apply LinearMap.ext
  rintro ⟨x, hx⟩
  apply Subtype.ext
  change HconcMap k (g.comp f) x = HconcMap k g (HconcMap k f x)
  rw [HconcMap_comp]; rfl

/-- Augmentation `ε : S_0(X) → ℤ` sending each 0-simplex to `1`. -/
def aug (X : Type) [TopologicalSpace X] : SChain 0 X →ₗ[ℤ] ℤ :=
  Finsupp.lift ℤ ℤ (Sing 0 X) (fun _ => 1)

lemma aug_singBoundary (X : Type) [TopologicalSpace X] (c : SChain 1 X) :
    aug X (singBoundary 0 X c) = 0 := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp [map_add, hf, hg]
  | single σ a =>
    rw [singBoundary_single, map_zsmul, map_sum]
    simp [Fin.sum_univ_two, aug]

lemma aug_comp_singPush {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (g : C(X, Y)) (c : SChain 0 X) :
    aug Y (singPush 0 g c) = aug X c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add f h hf hh => simp [map_add, hf, hh]
  | single σ a => simp [aug]

/-- Augmentation on `Hconc 0 X`. -/
def augH0 (X : Type) [TopologicalSpace X] : Hconc 0 X →ₗ[ℤ] ℤ :=
  Submodule.liftQ (Boundaries 0 X) ((aug X).comp (Cycles 0 X).subtype) (by
    rintro _ ⟨c, rfl⟩
    exact aug_singBoundary X c)

lemma augH0_comp_HconcMap {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (g : C(X, Y)) (x : Hconc 0 X) :
    augH0 Y (HconcMap 0 g x) = augH0 X x := by
  induction x using Submodule.Quotient.induction_on with
  | _ z => exact aug_comp_singPush g z.1

lemma augH0_PUnit_bijective : Function.Bijective (augH0 PUnit) := by
  let pt0 : Sing 0 PUnit := ⟨fun _ => PUnit.unit, continuous_const⟩
  constructor
  · intro x y hxy
    have hdiff : augH0 PUnit (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    suffices h0 : ∀ w : Hconc 0 PUnit, augH0 PUnit w = 0 → w = 0 by
      exact sub_eq_zero.mp (h0 (x - y) hdiff)
    intro w hw
    induction w using Submodule.Quotient.induction_on with
    | _ z =>
      have huniq : ∀ σ : Sing 0 PUnit, σ = pt0 := fun σ => by ext _
      have hsupp : z.1 = Finsupp.single pt0 (aug PUnit z.1) := by
        ext σ
        rw [huniq σ]
        simp only [Finsupp.single_eq_same]
        have : z.1 = Finsupp.single pt0 (z.1 pt0) := by
          ext τ
          rw [huniq τ]
          simp
        conv_rhs => rw [this]
        simp [aug]
      have hz0 : z.1 = 0 := by
        rw [hsupp]
        change Finsupp.single pt0 (augH0 PUnit (Submodule.Quotient.mk z)) = 0
        rw [hw, Finsupp.single_zero]
      have hz' : z = 0 := Subtype.ext hz0
      rw [hz']
      rfl
  · intro n
    refine ⟨Submodule.Quotient.mk ⟨Finsupp.single pt0 n, trivial⟩, ?_⟩
    simp [augH0, aug]

lemma Hconc_PUnit_subsingleton {k : ℕ} (hk : k ≠ 0) : Subsingleton (Hconc k PUnit) := by
  have hz : IsZero (H k PUnit) :=
    AlgebraicTopology.isZero_singularHomologyFunctor_of_totallyDisconnectedSpace
      (ModuleCat.{0} ℤ) k (ModuleCat.of ℤ ℤ) (TopCat.of PUnit) hk
  have hz' : IsZero (ModuleCat.of ℤ (Hconc k PUnit)) := hz.of_iso (isoHconc k PUnit).symm
  refine ⟨fun a b => ?_⟩
  have hid : (𝟙 (ModuleCat.of ℤ (Hconc k PUnit))) = 0 := hz'.eq_of_src _ _
  have ha : a = 0 := by simpa using congrArg (fun φ => φ a) hid
  have hb : b = 0 := by simpa using congrArg (fun φ => φ b) hid
  rw [ha, hb]

lemma mem_Htilde_zero_iff {X : Type} [TopologicalSpace X] (x : Hconc 0 X) :
    x ∈ LinearMap.ker (HconcMap 0 (toPUnit X)) ↔ augH0 X x = 0 := by
  rw [LinearMap.mem_ker]
  constructor
  · intro h
    rw [← augH0_comp_HconcMap (toPUnit X), h, map_zero]
  · intro h
    apply augH0_PUnit_bijective.1
    rw [augH0_comp_HconcMap, h, map_zero]

lemma acyclic_nonempty {X : Type} [TopologicalSpace X] (hX : Acyclic X) : Nonempty X := by
  by_contra hne
  have hempty : IsEmpty X := not_nonempty_iff.mp hne
  have hbij := (isIso_hmap_iff_bijective 0 (toPUnit X)).mp (hX 0)
  obtain ⟨x, hx⟩ := hbij.2 (augH0_PUnit_bijective.2 1).choose
  have h1 : augH0 PUnit (HconcMap 0 (toPUnit X) x) = 1 := by
    rw [hx]
    exact (augH0_PUnit_bijective.2 1).choose_spec
  rw [augH0_comp_HconcMap] at h1
  induction x using Submodule.Quotient.induction_on with
  | _ z =>
    have hz0 : z.1 = 0 := by
      ext σ
      exact hempty.elim (σ ⟨fun _ => 1, fun _ => zero_le_one, by simp⟩)
    have haug : aug X z.1 = 0 := by rw [hz0, map_zero]
    change aug X z.1 = 1 at h1
    rw [haug] at h1
    exact zero_ne_one h1

lemma acyclic_iff {X : Type} [TopologicalSpace X] :
    Acyclic X ↔ Nonempty X ∧ ∀ k : ℕ, Subsingleton (Htilde k X) := by
  constructor
  · intro hX
    refine ⟨acyclic_nonempty hX, fun k => ?_⟩
    have hbij := (isIso_hmap_iff_bijective k (toPUnit X)).mp (hX k)
    refine ⟨fun a b => Subtype.ext (hbij.1 (a.2.trans b.2.symm))⟩
  · rintro ⟨⟨x₀⟩, hsub⟩ k
    rw [isIso_hmap_iff_bijective]
    refine ⟨?_, ?_⟩
    · intro a b hab
      have hmem : a - b ∈ LinearMap.ker (HconcMap k (toPUnit X)) := by
        rw [LinearMap.mem_ker, map_sub, hab, sub_self]
      have h0 : (⟨a - b, hmem⟩ : Htilde k X) = 0 := (hsub k).elim _ _
      exact sub_eq_zero.mp (congrArg Subtype.val h0)
    · intro y
      let pt : C(PUnit, X) := ⟨fun _ => x₀, continuous_const⟩
      refine ⟨HconcMap k pt y, ?_⟩
      rw [← LinearMap.comp_apply, ← HconcMap_comp]
      have hid : (toPUnit X).comp pt = ContinuousMap.id PUnit := by ext _
      rw [hid, HconcMap_id, LinearMap.id_apply]

lemma acyclic_of_homotopyEquiv {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (g : C(Y, X))
    (hleft : ContinuousMap.Homotopy (g.comp f) (ContinuousMap.id X))
    (hright : ContinuousMap.Homotopy (f.comp g) (ContinuousMap.id Y))
    (hY : Acyclic Y) : Acyclic X := by
  intro k
  have hcomp : toPUnit X = (toPUnit Y).comp f := by ext _
  rw [hcomp, hmap_comp]
  have hf : IsIso (hmap k f) := isIso_hmap_of_homotopyEquiv k f g hleft hright
  have hy : IsIso (hmap k (toPUnit Y)) := hY k
  infer_instance

lemma isIso_of_acyclic {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (hX : Acyclic X) (hY : Acyclic Y) (k : ℕ) :
    IsIso (hmap k f) := by
  have hcomp : hmap k f ≫ hmap k (toPUnit Y) = hmap k (toPUnit X) := by
    rw [← hmap_comp]
    congr 1
  have h1 : IsIso (hmap k (toPUnit X)) := hX k
  have h2 : IsIso (hmap k (toPUnit Y)) := hY k
  have heq : hmap k f = hmap k (toPUnit X) ≫ inv (hmap k (toPUnit Y)) := by
    rw [← hcomp, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  rw [heq]
  infer_instance

lemma isIso_of_empty {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (hX : IsEmpty X) (hY : IsEmpty Y) (k : ℕ) :
    IsIso (hmap k f) := by
  rw [isIso_hmap_iff_bijective]
  let ptStd : StdSimp k := ⟨fun i => if i = 0 then 1 else 0,
    fun i => by dsimp; split_ifs <;> norm_num, by simp⟩
  have h0X : ∀ c : SChain k X, c = 0 := fun c => by
    ext σ; exact hX.elim (σ ptStd)
  have h0Y : ∀ c : SChain k Y, c = 0 := fun c => by
    ext σ; exact hY.elim (σ ptStd)
  have hsubX : Subsingleton (Hconc k X) := ⟨fun a b => by
    induction a using Submodule.Quotient.induction_on with
    | _ za =>
      induction b using Submodule.Quotient.induction_on with
      | _ zb =>
        exact congrArg Submodule.Quotient.mk (Subtype.ext ((h0X za.1).trans (h0X zb.1).symm))⟩
  have hsubY : Subsingleton (Hconc k Y) := ⟨fun a b => by
    induction a using Submodule.Quotient.induction_on with
    | _ za =>
      induction b using Submodule.Quotient.induction_on with
      | _ zb =>
        exact congrArg Submodule.Quotient.mk (Subtype.ext ((h0Y za.1).trans (h0Y zb.1).symm))⟩
  exact ⟨fun a b _ => Subsingleton.elim a b, fun y => ⟨0, Subsingleton.elim _ _⟩⟩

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

/-- If `U : ℕ → Set Y` is a monotone open cover of `Y` and `f` induces an isomorphism on `H_k` over
each `U n`, then `f` induces an isomorphism on `H_k` globally. -/
lemma isIso_of_monotone_open_cover {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (U : ℕ → Set Y) (hopen : ∀ n, IsOpen (U n)) (hmono : Monotone U)
    (hcov : ⋃ n, U n = Set.univ) (k : ℕ)
    (hiso : ∀ n, IsIso (hmap k (restrictMap f (U n)))) :
    IsIso (hmap k f) := by
  rw [isIso_hmap_iff_bijective]
  have hbij : ∀ n, Function.Bijective (HconcMap k (restrictMap f (U n))) :=
    fun n => (isIso_hmap_iff_bijective k _).mp (hiso n)
  have hex_N : ∀ K : Set Y, IsCompact K → ∃ N : ℕ, K ⊆ U N := by
    intro K hK
    have hsub : K ⊆ ⋃ n, U n := by rw [hcov]; exact subset_univ K
    obtain ⟨t, ht⟩ := hK.elim_finite_subcover U hopen hsub
    by_cases hte : t.Nonempty
    · refine ⟨t.max' hte, Subset.trans ht ?_⟩
      intro y hy
      simp only [mem_iUnion, exists_prop] at hy
      obtain ⟨n, hn, hyU⟩ := hy
      exact hmono (Finset.le_max' t n hn) hyU
    · refine ⟨0, Subset.trans ht ?_⟩
      intro y hy
      simp only [mem_iUnion, exists_prop] at hy
      obtain ⟨n, hn, _⟩ := hy
      exact absurd ⟨n, hn⟩ hte
  constructor
  · intro a b hab
    suffices h0 : ∀ w : Hconc k X, HconcMap k f w = 0 → w = 0 by
      exact sub_eq_zero.mp (h0 (a - b) (by rw [map_sub, hab, sub_self]))
    intro w hw
    induction w using Submodule.Quotient.induction_on with
    | _ z =>
      rw [HconcMap_mk, mk_eq_zero_iff] at hw
      obtain ⟨cY, hcY⟩ := hw
      have hK : IsCompact (f '' chainImg z.1 ∪ chainImg cY) :=
        ((isCompact_chainImg z.1).image f.continuous).union (isCompact_chainImg cY)
      obtain ⟨N, hN⟩ := hex_N _ hK
      have hz_sub : chainImg z.1 ⊆ f ⁻¹' U N := by
        intro x hx
        exact hN (Or.inl ⟨x, hx, rfl⟩)
      have hcY_sub : chainImg cY ⊆ U N := Subset.trans subset_union_right hN
      let zN_chain : SChain k (f ⁻¹' U N) := liftChainToSub z.1 hz_sub
      have hzN_push : singPush k (subIncl (f ⁻¹' U N)) zN_chain = z.1 :=
        singPush_val_liftChainToSub z.1 hz_sub
      have hzN_cyc : zN_chain ∈ Cycles k (f ⁻¹' U N) := by
        cases k with
        | zero => trivial
        | succ k' =>
          change singBoundary k' (f ⁻¹' U N) zN_chain = 0
          apply singPush_val_injective k' (f ⁻¹' U N)
          rw [map_zero, ← LinearMap.comp_apply, ← singBoundary_comp_singPush, LinearMap.comp_apply,
            hzN_push]
          exact z.2
      let cYN : SChain (k + 1) (U N) := liftChainToSub cY hcY_sub
      have hcYN_push : singPush (k + 1) (subIncl (U N)) cYN = cY :=
        singPush_val_liftChainToSub cY hcY_sub
      have hbd_N : singBoundary k (U N) cYN = singPush k (restrictMap f (U N)) zN_chain := by
        apply singPush_val_injective k (U N)
        rw [← LinearMap.comp_apply, ← singBoundary_comp_singPush, LinearMap.comp_apply, hcYN_push]
        rw [← LinearMap.comp_apply, ← singPush_comp]
        have hsq : (subIncl (U N)).comp (restrictMap f (U N)) = f.comp (subIncl (f ⁻¹' U N)) := by
          ext _; rfl
        rw [hsq, singPush_comp, LinearMap.comp_apply, hzN_push]
        exact hcY
      have hzero_N : HconcMap k (restrictMap f (U N))
          (Submodule.Quotient.mk ⟨zN_chain, hzN_cyc⟩) = 0 := by
        rw [HconcMap_mk, mk_eq_zero_iff]
        exact ⟨cYN, hbd_N⟩
      have hmk_N : (Submodule.Quotient.mk ⟨zN_chain, hzN_cyc⟩ : Hconc k (f ⁻¹' U N)) = 0 :=
        (hbij N).1 (by rw [hzero_N, map_zero])
      rw [mk_eq_zero_iff] at hmk_N
      obtain ⟨cX, hcX⟩ := hmk_N
      rw [mk_eq_zero_iff]
      refine ⟨singPush (k + 1) (subIncl (f ⁻¹' U N)) cX, ?_⟩
      rw [← LinearMap.comp_apply, singBoundary_comp_singPush, LinearMap.comp_apply, hcX, hzN_push]
  · intro y
    induction y using Submodule.Quotient.induction_on with
    | _ zY =>
      obtain ⟨N, hN⟩ := hex_N (chainImg zY.1) (isCompact_chainImg zY.1)
      let zYN_chain : SChain k (U N) := liftChainToSub zY.1 hN
      have hzYN_push : singPush k (subIncl (U N)) zYN_chain = zY.1 :=
        singPush_val_liftChainToSub zY.1 hN
      have hzYN_cyc : zYN_chain ∈ Cycles k (U N) := by
        cases k with
        | zero => trivial
        | succ k' =>
          change singBoundary k' (U N) zYN_chain = 0
          apply singPush_val_injective k' (U N)
          rw [map_zero, ← LinearMap.comp_apply, ← singBoundary_comp_singPush, LinearMap.comp_apply,
            hzYN_push]
          exact zY.2
      obtain ⟨xN, hxN⟩ := (hbij N).2 (Submodule.Quotient.mk ⟨zYN_chain, hzYN_cyc⟩)
      refine ⟨HconcMap k (subIncl (f ⁻¹' U N)) xN, ?_⟩
      rw [← LinearMap.comp_apply, ← HconcMap_comp]
      have hsq : f.comp (subIncl (f ⁻¹' U N)) = (subIncl (U N)).comp (restrictMap f (U N)) := by
        ext _; rfl
      rw [hsq, HconcMap_comp, LinearMap.comp_apply, hxN, HconcMap_mk]
      apply congrArg Submodule.Quotient.mk
      exact Subtype.ext hzYN_push

end MO416713.SingChain
end


/-!
# Barycentric Subdivision, Small Simplices, Mayer–Vietoris, Five Lemma, and Acyclic Splitting

1. Affine simplices on `StdSimp m`, barycentric subdivision `affSd`, and chain homotopy `affT`.
2. Mesh shrinkage (`dist ≤ (k / (k + 1)) * D`) and Lebesgue small-simplices theorem on `{U, V}`.
3. Concrete Mayer–Vietoris long exact sequence on `Hconc` with natural connecting map `mvDelta`.
4. Concrete Five Lemma (`isIso_of_open_cover`) and reduced homology splitting
   (`htilde_split_of_acyclic_sep`) for our 1D submersion acyclicity proof.
-/

noncomputable section

namespace MO416713.MayerVietoris

open CategoryTheory TopologicalSpace Set Filter OMA.S_mo_416713 MO416713.SingChain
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

private lemma singBoundary_singPush {k : ℕ} {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (g : C(X, Y)) (c : SChain (k + 1) X) :
    singBoundary k Y (singPush (k + 1) g c) = singPush k g (singBoundary k X c) :=
  LinearMap.congr_fun (singBoundary_comp_singPush k g) c

private lemma singPush_singPush {k : ℕ} {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (g : C(Y, Z)) (f : C(X, Y)) (c : SChain k X) :
    singPush k g (singPush k f c) = singPush k (g.comp f) c :=
  (LinearMap.congr_fun (singPush_comp k g f) c).symm

private lemma HconcMap_HconcMap {k : ℕ} {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (g : C(Y, Z)) (f : C(X, Y)) (x : Hconc k X) :
    HconcMap k g (HconcMap k f x) = HconcMap k (g.comp f) x :=
  (LinearMap.congr_fun (HconcMap_comp k g f) x).symm

/-- Mayer–Vietoris map `i_* : H_k(U ∩ V) → H_k(U) × H_k(V)`, `w ↦ (i_U w, -i_V w)`. -/
def mvI (k : ℕ) {X : Type} [TopologicalSpace X] (U V : Set X) :
    Hconc k (U ∩ V : Set X) →ₗ[ℤ] Hconc k U × Hconc k V :=
  (HconcMap k (inclLeft U V)).prod (-(HconcMap k (inclRight U V)))

/-- Mayer–Vietoris map `j_* : H_k(U) × H_k(V) → H_k(X)`, `(a, b) ↦ j_U a + j_V b`. -/
def mvJ (k : ℕ) {X : Type} [TopologicalSpace X] (U V : Set X) :
    Hconc k U × Hconc k V →ₗ[ℤ] Hconc k X :=
  (HconcMap k (subIncl U)).comp (LinearMap.fst ℤ _ _) +
    (HconcMap k (subIncl V)).comp (LinearMap.snd ℤ _ _)

lemma mvJ_comp_mvI (k : ℕ) {X : Type} [TopologicalSpace X] (U V : Set X)
    (w : Hconc k (U ∩ V : Set X)) :
    mvJ k U V (mvI k U V w) = 0 := by
  change HconcMap k (subIncl U) (HconcMap k (inclLeft U V) w) +
      HconcMap k (subIncl V) (-HconcMap k (inclRight U V) w) = 0
  rw [map_neg, HconcMap_HconcMap, HconcMap_HconcMap]
  have h1 : (subIncl U).comp (inclLeft U V) = subIncl (U ∩ V) := by ext _; rfl
  have h2 : (subIncl V).comp (inclRight U V) = subIncl (U ∩ V) := by ext _; rfl
  rw [h1, h2, add_neg_cancel]

/-- Existence of a small representative cycle homologous to any `k`-cycle. -/
lemma exists_small_cycle {k : ℕ} {X : Type} [TopologicalSpace X] {U V : Set X}
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ) (z : Cycles k X) :
    ∃ (z' : Cycles k X), IsSmall U V z'.1 ∧
      (Submodule.Quotient.mk z' : Hconc k X) = Submodule.Quotient.mk z := by
  obtain ⟨m, hm⟩ := exists_iter_isSmall hU hV hUV z.1
  have hcyc : ((singSd k X) ^ m) z.1 ∈ Cycles k X := by
    cases k with
    | zero => trivial
    | succ k' =>
      change singBoundary k' X (((singSd (k' + 1) X) ^ m) z.1) = 0
      rw [singBoundary_singSd_pow, z.2, map_zero]
  refine ⟨⟨((singSd k X) ^ m) z.1, hcyc⟩, hm, ?_⟩
  rw [← sub_eq_zero, ← Submodule.Quotient.mk_sub, mk_eq_zero_iff]
  refine ⟨singD k X m z.1, ?_⟩
  have hD := singBoundary_singD k X m z.1
  cases k with
  | zero => dsimp only at hD; exact hD
  | succ k' =>
    dsimp only at hD
    have hz0 : singBoundary k' X z.1 = 0 := z.2
    rw [hz0, map_zero, add_zero] at hD
    exact hD

/-- Key small-bounding lemma: a small cycle that bounds in `X` bounds a small chain. -/
lemma exists_small_bounding {k : ℕ} {X : Type} [TopologicalSpace X] {U V : Set X}
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ)
    {z : SChain k X} (hz : IsSmall U V z) {c : SChain (k + 1) X} (hc : singBoundary k X c = z) :
    ∃ c' : SChain (k + 1) X, IsSmall U V c' ∧ singBoundary k X c' = z := by
  obtain ⟨m, hm⟩ := exists_iter_isSmall hU hV hUV c
  refine ⟨((singSd (k + 1) X) ^ m) c - singD k X m z,
    isSmall_sub hm (isSmall_singD m hz), ?_⟩
  rw [map_sub, singBoundary_singSd_pow, hc]
  have hD := singBoundary_singD k X m z
  cases k with
  | zero =>
    dsimp only at hD
    rw [hD]; abel
  | succ k' =>
    dsimp only at hD
    have hdz : singBoundary k' X z = 0 := by
      rw [← hc]
      exact LinearMap.congr_fun (singBoundary_comp_singBoundary k' X) c
    rw [hdz, map_zero, add_zero] at hD
    rw [hD]; abel

/-- Relation characterizing the Mayer–Vietoris connecting homomorphism `δ : H_{k+1}(X) → H_k(U ∩ V)`. -/
def IsMVDelta {k : ℕ} {X : Type} [TopologicalSpace X] (U V : Set X)
    (x : Hconc (k + 1) X) (w : Hconc k (U ∩ V : Set X)) : Prop :=
  ∃ (a : SChain (k + 1) U) (b : SChain (k + 1) V) (d : Cycles k (U ∩ V : Set X))
    (hc : singBoundary k X (singPush (k + 1) (subIncl U) a + singPush (k + 1) (subIncl V) b) = 0),
    Submodule.Quotient.mk ⟨singPush (k + 1) (subIncl U) a + singPush (k + 1) (subIncl V) b, hc⟩ = x ∧
    singPush k (inclLeft U V) d.1 = singBoundary k U a ∧
    Submodule.Quotient.mk d = w

lemma mvDelta_exists {k : ℕ} {X : Type} [TopologicalSpace X] {U V : Set X}
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ) (x : Hconc (k + 1) X) :
    ∃ w : Hconc k (U ∩ V : Set X), IsMVDelta U V x w := by
  induction x using Submodule.Quotient.induction_on with
  | _ z =>
    obtain ⟨z', hz'small, hz'eq⟩ := exists_small_cycle hU hV hUV z
    obtain ⟨a, b, hab⟩ := exists_split_of_isSmall hz'small
    have hbd0 : singBoundary k X (singPush (k + 1) (subIncl U) a + singPush (k + 1) (subIncl V) b) = 0 := by
      rw [hab]; exact z'.2
    have heq_bd : singPush k (subIncl U) (singBoundary k U a) =
        singPush k (subIncl V) (-singBoundary k V b) := by
      rw [map_neg, ← singBoundary_singPush, ← singBoundary_singPush]
      rw [map_add] at hbd0
      exact eq_neg_of_add_eq_zero_left hbd0
    obtain ⟨d, hdU, _⟩ := exists_inter_of_eq_push (singBoundary k U a) (-singBoundary k V b) heq_bd
    have hd_cyc : d ∈ Cycles k (U ∩ V : Set X) := by
      cases k with
      | zero => trivial
      | succ k' =>
        change singBoundary k' (U ∩ V : Set X) d = 0
        apply singPush_val_injective k' (U ∩ V : Set X)
        have hcomp : subIncl (U ∩ V) = (subIncl U).comp (inclLeft U V) := by ext _; rfl
        rw [hcomp, ← singPush_singPush, map_zero, ← singBoundary_singPush, hdU]
        have h0 : singBoundary k' U (singBoundary (k' + 1) U a) = 0 :=
          LinearMap.congr_fun (singBoundary_comp_singBoundary k' U) a
        rw [h0, map_zero]
    refine ⟨Submodule.Quotient.mk ⟨d, hd_cyc⟩, a, b, ⟨d, hd_cyc⟩, hbd0, ?_, hdU, rfl⟩
    rw [← hz'eq]
    apply congrArg Submodule.Quotient.mk
    exact Subtype.ext hab

lemma mvDelta_unique {k : ℕ} {X : Type} [TopologicalSpace X] {U V : Set X}
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ)
    {x : Hconc (k + 1) X} {w₁ w₂ : Hconc k (U ∩ V : Set X)}
    (h₁ : IsMVDelta U V x w₁) (h₂ : IsMVDelta U V x w₂) : w₁ = w₂ := by
  obtain ⟨a₁, b₁, d₁, hc₁, hx₁, hd₁, hw₁⟩ := h₁
  obtain ⟨a₂, b₂, d₂, hc₂, hx₂, hd₂, hw₂⟩ := h₂
  -- Difference `(a₁ - a₂) + (b₁ - b₂)` is a small `(k+1)`-cycle bounding in `X`, hence bounds small!
  have hdiff_eq : (Submodule.Quotient.mk ⟨singPush (k + 1) (subIncl U) (a₁ - a₂) +
      singPush (k + 1) (subIncl V) (b₁ - b₂), by
        change singBoundary k X _ = 0
        simp only [map_sub, map_add] at hc₁ hc₂ ⊢
        rw [show singBoundary k X (singPush (k + 1) (subIncl U) a₁) -
            singBoundary k X (singPush (k + 1) (subIncl U) a₂) +
            (singBoundary k X (singPush (k + 1) (subIncl V) b₁) -
              singBoundary k X (singPush (k + 1) (subIncl V) b₂)) =
          (singBoundary k X (singPush (k + 1) (subIncl U) a₁) +
            singBoundary k X (singPush (k + 1) (subIncl V) b₁)) -
          (singBoundary k X (singPush (k + 1) (subIncl U) a₂) +
            singBoundary k X (singPush (k + 1) (subIncl V) b₂)) by abel]
        rw [hc₁, hc₂, sub_self]⟩ : Hconc (k + 1) X) = 0 := by
    have hsub : (Submodule.Quotient.mk ⟨singPush (k + 1) (subIncl U) a₁ +
        singPush (k + 1) (subIncl V) b₁, hc₁⟩ : Hconc (k + 1) X) -
        Submodule.Quotient.mk ⟨singPush (k + 1) (subIncl U) a₂ +
        singPush (k + 1) (subIncl V) b₂, hc₂⟩ = 0 := by
      rw [hx₁, hx₂, sub_self]
    rw [← hsub, ← Submodule.Quotient.mk_sub]
    apply congrArg Submodule.Quotient.mk
    apply Subtype.ext
    change singPush (k + 1) (subIncl U) (a₁ - a₂) + singPush (k + 1) (subIncl V) (b₁ - b₂) =
      (singPush (k + 1) (subIncl U) a₁ + singPush (k + 1) (subIncl V) b₁) -
        (singPush (k + 1) (subIncl U) a₂ + singPush (k + 1) (subIncl V) b₂)
    simp only [map_sub]
    abel
  rw [mk_eq_zero_iff] at hdiff_eq
  obtain ⟨cX, hcX⟩ := hdiff_eq
  have hsmall_diff : IsSmall U V
      (singPush (k + 1) (subIncl U) (a₁ - a₂) + singPush (k + 1) (subIncl V) (b₁ - b₂)) := by
    refine isSmall_add ?_ ?_
    · intro σ hσ
      left
      have h1 := chainImg_singPush_subset (subIncl U) (a₁ - a₂)
      rintro _ ⟨t, rfl⟩
      obtain ⟨u, _, hu⟩ := h1 (mem_biUnion hσ ⟨t, rfl⟩)
      rw [← hu]; exact u.2
    · intro σ hσ
      right
      have h1 := chainImg_singPush_subset (subIncl V) (b₁ - b₂)
      rintro _ ⟨t, rfl⟩
      obtain ⟨v, _, hv⟩ := h1 (mem_biUnion hσ ⟨t, rfl⟩)
      rw [← hv]; exact v.2
  obtain ⟨c', hc'small, hc'bd⟩ := exists_small_bounding hU hV hUV hsmall_diff hcX
  obtain ⟨cU, cV, hcUV⟩ := exists_split_of_isSmall hc'small
  rw [← hcUV, map_add, singBoundary_singPush, singBoundary_singPush] at hc'bd
  -- Rearrange: `j_U ((a₁ - a₂) - ∂ cU) = j_V (∂ cV - (b₁ - b₂))`
  have hrel : singPush (k + 1) (subIncl U) ((a₁ - a₂) - singBoundary (k + 1) U cU) =
      singPush (k + 1) (subIncl V) (singBoundary (k + 1) V cV - (b₁ - b₂)) := by
    rw [map_sub (singPush (k + 1) (subIncl U)) (a₁ - a₂),
      map_sub (singPush (k + 1) (subIncl V)) _]
    rw [sub_eq_sub_iff_add_eq_add]
    calc singPush (k + 1) (subIncl U) (a₁ - a₂) + singPush (k + 1) (subIncl V) (b₁ - b₂)
        = singPush (k + 1) (subIncl U) (singBoundary (k + 1) U cU) +
          singPush (k + 1) (subIncl V) (singBoundary (k + 1) V cV) := hc'bd.symm
      _ = singPush (k + 1) (subIncl V) (singBoundary (k + 1) V cV) +
          singPush (k + 1) (subIncl U) (singBoundary (k + 1) U cU) := add_comm _ _
  obtain ⟨e, heU, _⟩ := exists_inter_of_eq_push _ _ hrel
  rw [← hw₁, ← hw₂, ← sub_eq_zero, ← Submodule.Quotient.mk_sub, mk_eq_zero_iff]
  refine ⟨e, ?_⟩
  apply singPush_val_injective k (U ∩ V : Set X)
  have hcomp : subIncl (U ∩ V) = (subIncl U).comp (inclLeft U V) := by ext _; rfl
  rw [hcomp, ← singPush_singPush, ← singPush_singPush]
  congr 1
  rw [← singBoundary_singPush, heU, map_sub]
  have h0 : singBoundary k U (singBoundary (k + 1) U cU) = 0 :=
    LinearMap.congr_fun (singBoundary_comp_singBoundary k U) cU
  rw [h0, sub_zero, map_sub, ← hd₁, ← hd₂, ← map_sub]
  rfl

/-- Concrete Mayer–Vietoris connecting map `δ : H_{k+1}(X) → H_k(U ∩ V)`. -/
def mvDelta (k : ℕ) {X : Type} [TopologicalSpace X] {U V : Set X}
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ) (x : Hconc (k + 1) X) :
    Hconc k (U ∩ V : Set X) :=
  (mvDelta_exists hU hV hUV x).choose

lemma mvDelta_spec {k : ℕ} {X : Type} [TopologicalSpace X] {U V : Set X}
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ) (x : Hconc (k + 1) X) :
    IsMVDelta U V x (mvDelta k hU hV hUV x) :=
  (mvDelta_exists hU hV hUV x).choose_spec

lemma mvDelta_eq {k : ℕ} {X : Type} [TopologicalSpace X] {U V : Set X}
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ)
    {x : Hconc (k + 1) X} {w : Hconc k (U ∩ V : Set X)} (h : IsMVDelta U V x w) :
    mvDelta k hU hV hUV x = w :=
  mvDelta_unique hU hV hUV (mvDelta_spec hU hV hUV x) h

lemma mvDelta_add {k : ℕ} {X : Type} [TopologicalSpace X] {U V : Set X}
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ) (x y : Hconc (k + 1) X) :
    mvDelta k hU hV hUV (x + y) = mvDelta k hU hV hUV x + mvDelta k hU hV hUV y := by
  obtain ⟨a₁, b₁, d₁, hc₁, hx₁, hd₁, hw₁⟩ := mvDelta_spec hU hV hUV x
  obtain ⟨a₂, b₂, d₂, hc₂, hx₂, hd₂, hw₂⟩ := mvDelta_spec hU hV hUV y
  refine mvDelta_eq hU hV hUV ⟨a₁ + a₂, b₁ + b₂, d₁ + d₂, ?_, ?_, ?_, ?_⟩
  · simp only [map_add] at hc₁ hc₂ ⊢
    calc (singBoundary k X (singPush (k + 1) (subIncl U) a₁) +
            singBoundary k X (singPush (k + 1) (subIncl U) a₂)) +
          (singBoundary k X (singPush (k + 1) (subIncl V) b₁) +
            singBoundary k X (singPush (k + 1) (subIncl V) b₂))
        = (singBoundary k X (singPush (k + 1) (subIncl U) a₁) +
            singBoundary k X (singPush (k + 1) (subIncl V) b₁)) +
          (singBoundary k X (singPush (k + 1) (subIncl U) a₂) +
            singBoundary k X (singPush (k + 1) (subIncl V) b₂)) := by abel
      _ = 0 := by rw [hc₁, hc₂, add_zero]
  · rw [← hx₁, ← hx₂, ← Submodule.Quotient.mk_add]
    apply congrArg Submodule.Quotient.mk
    apply Subtype.ext
    change singPush (k + 1) (subIncl U) (a₁ + a₂) + singPush (k + 1) (subIncl V) (b₁ + b₂) =
      (singPush (k + 1) (subIncl U) a₁ + singPush (k + 1) (subIncl V) b₁) +
        (singPush (k + 1) (subIncl U) a₂ + singPush (k + 1) (subIncl V) b₂)
    simp only [map_add]
    abel
  · change singPush k (inclLeft U V) (d₁.1 + d₂.1) = singBoundary k U (a₁ + a₂)
    rw [map_add, map_add, hd₁, hd₂]
  · rw [Submodule.Quotient.mk_add, hw₁, hw₂]

lemma mvDelta_zero {k : ℕ} {X : Type} [TopologicalSpace X] {U V : Set X}
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ) :
    mvDelta k hU hV hUV 0 = 0 := by
  have h := mvDelta_add (k := k) hU hV hUV 0 0
  rw [add_zero] at h
  have h2 := congrArg (· - mvDelta k hU hV hUV 0) h.symm
  simpa using h2

lemma mvDelta_sub {k : ℕ} {X : Type} [TopologicalSpace X] {U V : Set X}
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ) (x y : Hconc (k + 1) X) :
    mvDelta k hU hV hUV (x - y) = mvDelta k hU hV hUV x - mvDelta k hU hV hUV y := by
  have h := mvDelta_add (k := k) hU hV hUV (x - y) y
  rw [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

lemma mvDelta_naturality {k : ℕ} {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) {U V : Set Y} (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ)
    (x : Hconc (k + 1) X) :
    let hU' : IsOpen (f ⁻¹' U) := hU.preimage f.continuous
    let hV' : IsOpen (f ⁻¹' V) := hV.preimage f.continuous
    let hUV' : f ⁻¹' U ∪ f ⁻¹' V = Set.univ := by rw [← preimage_union, hUV, preimage_univ]
    HconcMap k (restrictMap f (U ∩ V)) (mvDelta k hU' hV' hUV' x) =
      mvDelta k hU hV hUV (HconcMap (k + 1) f x) := by
  intro hU' hV' hUV'
  obtain ⟨a, b, d, hc, hx, hd, hw⟩ := mvDelta_spec hU' hV' hUV' x
  let fUV : C((f ⁻¹' U ∩ f ⁻¹' V : Set X), (U ∩ V : Set Y)) := restrictMap f (U ∩ V)
  symm
  refine mvDelta_eq hU hV hUV ⟨singPush (k + 1) (restrictMap f U) a,
    singPush (k + 1) (restrictMap f V) b, cyclesPush k fUV d, ?_, ?_, ?_, ?_⟩
  · have hsqU : (subIncl U).comp (restrictMap f U) = f.comp (subIncl (f ⁻¹' U)) := by ext _; rfl
    have hsqV : (subIncl V).comp (restrictMap f V) = f.comp (subIncl (f ⁻¹' V)) := by ext _; rfl
    rw [singPush_singPush (subIncl U), hsqU, ← singPush_singPush f,
      singPush_singPush (subIncl V), hsqV, ← singPush_singPush f,
      ← map_add, singBoundary_singPush, hc, map_zero]
  · rw [← hx, HconcMap_mk]
    apply congrArg Submodule.Quotient.mk
    apply Subtype.ext
    have hsqU : (subIncl U).comp (restrictMap f U) = f.comp (subIncl (f ⁻¹' U)) := by ext _; rfl
    have hsqV : (subIncl V).comp (restrictMap f V) = f.comp (subIncl (f ⁻¹' V)) := by ext _; rfl
    change singPush (k + 1) (subIncl U) (singPush (k + 1) (restrictMap f U) a) +
        singPush (k + 1) (subIncl V) (singPush (k + 1) (restrictMap f V) b) =
      singPush (k + 1) f (singPush (k + 1) (subIncl (f ⁻¹' U)) a +
        singPush (k + 1) (subIncl (f ⁻¹' V)) b)
    rw [map_add, singPush_singPush (subIncl U), hsqU, ← singPush_singPush f,
      singPush_singPush (subIncl V), hsqV, ← singPush_singPush f]
  · change singPush k (inclLeft U V) (singPush k fUV d.1) =
      singBoundary k U (singPush (k + 1) (restrictMap f U) a)
    have hsq : (inclLeft U V).comp fUV =
        (restrictMap f U).comp (inclLeft (f ⁻¹' U) (f ⁻¹' V)) := by ext _; rfl
    rw [singPush_singPush (inclLeft U V) fUV, hsq, ← singPush_singPush (restrictMap f U),
      hd, ← singBoundary_singPush]
  · rw [← hw]
    exact (HconcMap_mk k fUV d).symm

/-! ### Exactness of Mayer–Vietoris at all three positions -/

/-- Exactness at `H_k(U) × H_k(V)`: `j_*(a, b) = 0 ↔ ∃ w, i_*(w) = (a, b)`. -/
lemma mv_exact_mid {k : ℕ} {X : Type} [TopologicalSpace X] {U V : Set X}
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ)
    (p : Hconc k U × Hconc k V) :
    mvJ k U V p = 0 ↔ ∃ w : Hconc k (U ∩ V : Set X), mvI k U V w = p := by
  constructor
  · intro hp
    rcases p with ⟨xU, xV⟩
    induction xU using Submodule.Quotient.induction_on with
    | _ zU =>
      induction xV using Submodule.Quotient.induction_on with
      | _ zV =>
        have hzero : (Submodule.Quotient.mk ⟨singPush k (subIncl U) zU.1 +
            singPush k (subIncl V) zV.1, by
              cases k with
              | zero => trivial
              | succ k' =>
                change singBoundary k' X _ = 0
                rw [map_add, singBoundary_singPush, singBoundary_singPush,
                  zU.2, zV.2, map_zero, map_zero, add_zero]⟩ : Hconc k X) = 0 := by
          have hp' : (Submodule.Quotient.mk (cyclesPush k (subIncl U) zU) : Hconc k X) +
              Submodule.Quotient.mk (cyclesPush k (subIncl V) zV) = 0 := by
            simpa [mvJ] using hp
          rw [← Submodule.Quotient.mk_add] at hp'
          exact hp'
        rw [mk_eq_zero_iff] at hzero
        obtain ⟨cX, hcX⟩ := hzero
        have hsmall : IsSmall U V (singPush k (subIncl U) zU.1 + singPush k (subIncl V) zV.1) := by
          refine isSmall_add ?_ ?_
          · intro σ hσ; left
            rintro _ ⟨t, rfl⟩
            obtain ⟨u, _, hu⟩ := chainImg_singPush_subset (subIncl U) zU.1 (mem_biUnion hσ ⟨t, rfl⟩)
            rw [← hu]; exact u.2
          · intro σ hσ; right
            rintro _ ⟨t, rfl⟩
            obtain ⟨v, _, hv⟩ := chainImg_singPush_subset (subIncl V) zV.1 (mem_biUnion hσ ⟨t, rfl⟩)
            rw [← hv]; exact v.2
        obtain ⟨c', hc'small, hc'bd⟩ := exists_small_bounding hU hV hUV hsmall hcX
        obtain ⟨cU, cV, hcUV⟩ := exists_split_of_isSmall hc'small
        rw [← hcUV, map_add, singBoundary_singPush, singBoundary_singPush] at hc'bd
        have hrel : singPush k (subIncl U) (zU.1 - singBoundary k U cU) =
            singPush k (subIncl V) (singBoundary k V cV - zV.1) := by
          simp only [map_sub]
          rw [sub_eq_sub_iff_add_eq_add]
          calc singPush k (subIncl U) zU.1 + singPush k (subIncl V) zV.1
              = singPush k (subIncl U) (singBoundary k U cU) +
                singPush k (subIncl V) (singBoundary k V cV) := hc'bd.symm
            _ = singPush k (subIncl V) (singBoundary k V cV) +
                singPush k (subIncl U) (singBoundary k U cU) := add_comm _ _
        obtain ⟨w, hwU, hwV⟩ := exists_inter_of_eq_push _ _ hrel
        have hw_cyc : w ∈ Cycles k (U ∩ V : Set X) := by
          cases k with
          | zero => trivial
          | succ k' =>
            change singBoundary k' (U ∩ V : Set X) w = 0
            apply singPush_val_injective k' (U ∩ V : Set X)
            have hcomp : subIncl (U ∩ V) = (subIncl U).comp (inclLeft U V) := by ext _; rfl
            rw [hcomp, ← singPush_singPush, map_zero, ← singBoundary_singPush,
              hwU, map_sub, zU.2]
            have h0 : singBoundary k' U (singBoundary (k' + 1) U cU) = 0 :=
              LinearMap.congr_fun (singBoundary_comp_singBoundary k' U) cU
            rw [h0, sub_zero, map_zero]
        refine ⟨Submodule.Quotient.mk ⟨w, hw_cyc⟩, Prod.ext ?_ ?_⟩
        · change HconcMap k (inclLeft U V) (Submodule.Quotient.mk ⟨w, hw_cyc⟩) =
            Submodule.Quotient.mk zU
          rw [HconcMap_mk, ← sub_eq_zero, ← Submodule.Quotient.mk_sub, mk_eq_zero_iff]
          refine ⟨-cU, ?_⟩
          change singBoundary k U (-cU) = singPush k (inclLeft U V) w - zU.1
          rw [map_neg, hwU]; abel
        · change -HconcMap k (inclRight U V) (Submodule.Quotient.mk ⟨w, hw_cyc⟩) =
            Submodule.Quotient.mk zV
          rw [HconcMap_mk, ← sub_eq_zero, ← Submodule.Quotient.mk_neg, ← Submodule.Quotient.mk_sub,
            mk_eq_zero_iff]
          refine ⟨-cV, ?_⟩
          change singBoundary k V (-cV) = -singPush k (inclRight U V) w - zV.1
          rw [map_neg, hwV]; abel
  · rintro ⟨w, rfl⟩
    exact mvJ_comp_mvI k U V w

/-- Exactness at `H_0(X)`: `j_* : H_0(U) × H_0(V) → H_0(X)` is surjective. -/
lemma mv_exact_zero_surj {X : Type} [TopologicalSpace X] {U V : Set X}
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ) (x : Hconc 0 X) :
    ∃ p : Hconc 0 U × Hconc 0 V, mvJ 0 U V p = x := by
  induction x using Submodule.Quotient.induction_on with
  | _ z =>
    obtain ⟨z', hz'small, hz'eq⟩ := exists_small_cycle hU hV hUV z
    obtain ⟨a, b, hab⟩ := exists_split_of_isSmall hz'small
    refine ⟨(Submodule.Quotient.mk ⟨a, trivial⟩, Submodule.Quotient.mk ⟨b, trivial⟩), ?_⟩
    rw [← hz'eq]
    simp only [mvJ, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.fst_apply,
      LinearMap.snd_apply, HconcMap_mk]
    rw [← Submodule.Quotient.mk_add]
    apply congrArg Submodule.Quotient.mk
    exact Subtype.ext hab

/-- Exactness at `H_{k+1}(X)`: `δ(x) = 0 ↔ ∃ p, j_*(p) = x`. -/
lemma mv_exact_right {k : ℕ} {X : Type} [TopologicalSpace X] {U V : Set X}
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ) (x : Hconc (k + 1) X) :
    mvDelta k hU hV hUV x = 0 ↔ ∃ p : Hconc (k + 1) U × Hconc (k + 1) V, mvJ (k + 1) U V p = x := by
  constructor
  · intro hδ
    obtain ⟨a, b, d, hc, hx, hdU, hw⟩ := mvDelta_spec hU hV hUV x
    rw [hδ] at hw
    rw [mk_eq_zero_iff] at hw
    obtain ⟨e, he⟩ := hw
    have hbdU : singBoundary k U (a - singPush (k + 1) (inclLeft U V) e) = 0 := by
      rw [map_sub, ← LinearMap.comp_apply, singBoundary_comp_singPush, LinearMap.comp_apply,
        he, hdU, sub_self]
    have hbdV : singBoundary k V (b + singPush (k + 1) (inclRight U V) e) = 0 := by
      apply singPush_val_injective k V
      rw [map_zero, ← singBoundary_singPush, map_add, map_add]
      have hsq : (subIncl V).comp (inclRight U V) = (subIncl U).comp (inclLeft U V) := by ext _; rfl
      rw [singPush_singPush (subIncl V), hsq, ← singPush_singPush (subIncl U),
        singBoundary_singPush (subIncl U), singBoundary_singPush (inclLeft U V),
        he, hdU, ← singBoundary_singPush (subIncl U)]
      rw [map_add] at hc
      rw [add_comm]
      exact hc
    refine ⟨(Submodule.Quotient.mk ⟨a - singPush (k + 1) (inclLeft U V) e, hbdU⟩,
             Submodule.Quotient.mk ⟨b + singPush (k + 1) (inclRight U V) e, hbdV⟩), ?_⟩
    rw [← hx]
    simp only [mvJ, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.fst_apply,
      LinearMap.snd_apply, HconcMap_mk, ← Submodule.Quotient.mk_add]
    apply congrArg Submodule.Quotient.mk
    apply Subtype.ext
    change singPush (k + 1) (subIncl U) (a - singPush (k + 1) (inclLeft U V) e) +
        singPush (k + 1) (subIncl V) (b + singPush (k + 1) (inclRight U V) e) =
      singPush (k + 1) (subIncl U) a + singPush (k + 1) (subIncl V) b
    have hsq : (subIncl V).comp (inclRight U V) = (subIncl U).comp (inclLeft U V) := by ext _; rfl
    simp only [map_sub, map_add, singPush_singPush, hsq]
    abel
  · rintro ⟨⟨xU, xV⟩, rfl⟩
    induction xU using Submodule.Quotient.induction_on with
    | _ zU =>
      induction xV using Submodule.Quotient.induction_on with
      | _ zV =>
        refine mvDelta_eq hU hV hUV ⟨zU.1, zV.1, 0, ?_, ?_, ?_, rfl⟩
        · rw [map_add, singBoundary_singPush, singBoundary_singPush,
            zU.2, zV.2, map_zero, map_zero, add_zero]
        · simp only [mvJ, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.fst_apply,
            LinearMap.snd_apply, HconcMap_mk, ← Submodule.Quotient.mk_add]
          rfl
        · change singPush k (inclLeft U V) 0 = singBoundary k U zU.1
          rw [map_zero, zU.2]

/-- Exactness at `H_k(U ∩ V)`: `i_*(w) = 0 ↔ ∃ x, δ(x) = w`. -/
lemma mv_exact_left {k : ℕ} {X : Type} [TopologicalSpace X] {U V : Set X}
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ) (w : Hconc k (U ∩ V : Set X)) :
    mvI k U V w = 0 ↔ ∃ x : Hconc (k + 1) X, mvDelta k hU hV hUV x = w := by
  constructor
  · intro hw
    induction w using Submodule.Quotient.induction_on with
    | _ d =>
      have hU0 : HconcMap k (inclLeft U V) (Submodule.Quotient.mk d) = 0 :=
        congrArg Prod.fst hw
      have hV0 : HconcMap k (inclRight U V) (Submodule.Quotient.mk d) = 0 :=
        neg_eq_zero.mp (congrArg Prod.snd hw)
      rw [HconcMap_mk, mk_eq_zero_iff] at hU0 hV0
      obtain ⟨a, ha⟩ := hU0
      obtain ⟨b, hb⟩ := hV0
      have hc : singBoundary k X (singPush (k + 1) (subIncl U) a +
          singPush (k + 1) (subIncl V) (-b)) = 0 := by
        rw [map_add, map_neg, map_neg, singBoundary_singPush, singBoundary_singPush, ha, hb]
        change singPush k (subIncl U) (singPush k (inclLeft U V) d.1) +
            -(singPush k (subIncl V) (singPush k (inclRight U V) d.1)) = 0
        have hsq : (subIncl V).comp (inclRight U V) = (subIncl U).comp (inclLeft U V) := by
          ext _; rfl
        rw [singPush_singPush (subIncl V), hsq, ← singPush_singPush (subIncl U), add_neg_cancel]
      refine ⟨Submodule.Quotient.mk ⟨singPush (k + 1) (subIncl U) a +
          singPush (k + 1) (subIncl V) (-b), hc⟩, ?_⟩
      exact mvDelta_eq hU hV hUV ⟨a, -b, d, hc, rfl, ha.symm, rfl⟩
  · rintro ⟨x, rfl⟩
    obtain ⟨a, b, d, hc, _, hdU, hw⟩ := mvDelta_spec hU hV hUV x
    rw [← hw]
    refine Prod.ext ?_ ?_
    · change HconcMap k (inclLeft U V) (Submodule.Quotient.mk d) = 0
      rw [HconcMap_mk, mk_eq_zero_iff]
      exact ⟨a, hdU.symm⟩
    · change -HconcMap k (inclRight U V) (Submodule.Quotient.mk d) = 0
      rw [neg_eq_zero, HconcMap_mk, mk_eq_zero_iff]
      refine ⟨-b, ?_⟩
      apply singPush_val_injective k V
      have hsq : (subIncl V).comp (inclRight U V) = (subIncl U).comp (inclLeft U V) := by ext _; rfl
      rw [map_neg, map_neg, ← singBoundary_singPush]
      change -(singBoundary k X (singPush (k + 1) (subIncl V) b)) =
        singPush k (subIncl V) (singPush k (inclRight U V) d.1)
      rw [singPush_singPush (subIncl V), hsq, ← singPush_singPush (subIncl U), hdU,
        ← singBoundary_singPush]
      rw [map_add] at hc
      exact (eq_neg_of_add_eq_zero_left hc).symm

/-- Concrete Five Lemma + Mayer–Vietoris: if `f : C(X, Y)` induces `IsIso (hmap k)` over
`U`, `V`, and `U ∩ V` for all `k : ℕ`, then `f` induces `IsIso (hmap k)` on `Y` for all `k`. -/
lemma isIso_of_open_cover {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) {U V : Set Y} (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ)
    (hisoU : ∀ k, IsIso (hmap k (restrictMap f U)))
    (hisoV : ∀ k, IsIso (hmap k (restrictMap f V)))
    (hisoUV : ∀ k, IsIso (hmap k (restrictMap f (U ∩ V)))) :
    ∀ k, IsIso (hmap k f) := by
  have hU' : IsOpen (f ⁻¹' U) := hU.preimage f.continuous
  have hV' : IsOpen (f ⁻¹' V) := hV.preimage f.continuous
  have hUV' : f ⁻¹' U ∪ f ⁻¹' V = Set.univ := by rw [← preimage_union, hUV, preimage_univ]
  have hbijU : ∀ k, Function.Bijective (HconcMap k (restrictMap f U)) :=
    fun k => (isIso_hmap_iff_bijective k _).mp (hisoU k)
  have hbijV : ∀ k, Function.Bijective (HconcMap k (restrictMap f V)) :=
    fun k => (isIso_hmap_iff_bijective k _).mp (hisoV k)
  let fUV : C((f ⁻¹' U ∩ f ⁻¹' V : Set X), (U ∩ V : Set Y)) := restrictMap f (U ∩ V)
  have hbijUV : ∀ k, Function.Bijective (HconcMap k fUV) :=
    fun k => (isIso_hmap_iff_bijective k _).mp (hisoUV k)
  let fProd : ∀ k, Hconc k (f ⁻¹' U) × Hconc k (f ⁻¹' V) →ₗ[ℤ] Hconc k U × Hconc k V :=
    fun k => (HconcMap k (restrictMap f U)).prodMap (HconcMap k (restrictMap f V))
  have hbijProd : ∀ k, Function.Bijective (fProd k) := fun k =>
    ⟨fun p q h => Prod.ext ((hbijU k).1 (congrArg Prod.fst h)) ((hbijV k).1 (congrArg Prod.snd h)),
     fun p => ⟨(((hbijU k).2 p.1).choose, ((hbijV k).2 p.2).choose),
       Prod.ext ((hbijU k).2 p.1).choose_spec ((hbijV k).2 p.2).choose_spec⟩⟩
  have hnatI : ∀ k w, fProd k (mvI k (f ⁻¹' U) (f ⁻¹' V) w) =
      mvI k U V (HconcMap k fUV w) := by
    intro k w
    refine Prod.ext ?_ ?_
    · change HconcMap k (restrictMap f U) (HconcMap k (inclLeft (f ⁻¹' U) (f ⁻¹' V)) w) =
        HconcMap k (inclLeft U V) (HconcMap k fUV w)
      rw [HconcMap_HconcMap, HconcMap_HconcMap]
      congr 2
    · change HconcMap k (restrictMap f V) (-HconcMap k (inclRight (f ⁻¹' U) (f ⁻¹' V)) w) =
        -HconcMap k (inclRight U V) (HconcMap k fUV w)
      rw [map_neg, HconcMap_HconcMap, HconcMap_HconcMap]
      congr 3
  have hnatJ : ∀ k p, HconcMap k f (mvJ k (f ⁻¹' U) (f ⁻¹' V) p) =
      mvJ k U V (fProd k p) := by
    intro k ⟨xU, xV⟩
    change HconcMap k f (HconcMap k (subIncl (f ⁻¹' U)) xU +
        HconcMap k (subIncl (f ⁻¹' V)) xV) =
      HconcMap k (subIncl U) (HconcMap k (restrictMap f U) xU) +
        HconcMap k (subIncl V) (HconcMap k (restrictMap f V) xV)
    rw [map_add, HconcMap_HconcMap, HconcMap_HconcMap, HconcMap_HconcMap, HconcMap_HconcMap]
    rfl
  intro k
  rw [isIso_hmap_iff_bijective]
  constructor
  · -- Injectivity at degree `k`
    intro a b hab
    suffices h0 : ∀ x : Hconc k X, HconcMap k f x = 0 → x = 0 by
      exact sub_eq_zero.mp (h0 (a - b) (by rw [map_sub, hab, sub_self]))
    intro x hx
    cases k with
    | zero =>
      obtain ⟨p, rfl⟩ := mv_exact_zero_surj hU' hV' hUV' x
      rw [hnatJ 0 p] at hx
      obtain ⟨wY, hwY⟩ := (mv_exact_mid hU hV hUV (fProd 0 p)).mp hx
      obtain ⟨wX, rfl⟩ := (hbijUV 0).2 wY
      rw [← hnatI 0 wX] at hwY
      have hp : p = mvI 0 (f ⁻¹' U) (f ⁻¹' V) wX := ((hbijProd 0).1 hwY).symm
      rw [hp]
      exact mvJ_comp_mvI 0 (f ⁻¹' U) (f ⁻¹' V) wX
    | succ k' =>
      have hδ0 : mvDelta k' hU' hV' hUV' x = 0 := by
        apply (hbijUV k').1
        change HconcMap k' (restrictMap f (U ∩ V)) (mvDelta k' hU' hV' hUV' x) = HconcMap k' fUV 0
        rw [mvDelta_naturality f hU hV hUV x, hx, mvDelta_zero, map_zero]
      obtain ⟨p, rfl⟩ := (mv_exact_right hU' hV' hUV' x).mp hδ0
      rw [hnatJ (k' + 1) p] at hx
      obtain ⟨wY, hwY⟩ := (mv_exact_mid hU hV hUV (fProd (k' + 1) p)).mp hx
      obtain ⟨wX, rfl⟩ := (hbijUV (k' + 1)).2 wY
      rw [← hnatI (k' + 1) wX] at hwY
      have hp : p = mvI (k' + 1) (f ⁻¹' U) (f ⁻¹' V) wX := ((hbijProd (k' + 1)).1 hwY).symm
      rw [hp]
      exact mvJ_comp_mvI (k' + 1) (f ⁻¹' U) (f ⁻¹' V) wX
  · -- Surjectivity at degree `k`
    intro y
    cases k with
    | zero =>
      obtain ⟨pY, rfl⟩ := mv_exact_zero_surj hU hV hUV y
      obtain ⟨pX, hpX⟩ := (hbijProd 0).2 pY
      exact ⟨mvJ 0 (f ⁻¹' U) (f ⁻¹' V) pX, by rw [hnatJ 0 pX, hpX]⟩
    | succ k' =>
      obtain ⟨wX, hwX⟩ := (hbijUV k').2 (mvDelta k' hU hV hUV y)
      have hiX : mvI k' (f ⁻¹' U) (f ⁻¹' V) wX = 0 := by
        apply (hbijProd k').1
        rw [map_zero, hnatI k' wX, hwX]
        exact (mv_exact_left hU hV hUV _).mpr ⟨y, rfl⟩
      obtain ⟨x₁, hx₁⟩ := (mv_exact_left hU' hV' hUV' wX).mp hiX
      have hδ_diff : mvDelta k' hU hV hUV (y - HconcMap (k' + 1) f x₁) = 0 := by
        have hnat : HconcMap k' fUV (mvDelta k' hU' hV' hUV' x₁) =
            mvDelta k' hU hV hUV (HconcMap (k' + 1) f x₁) :=
          mvDelta_naturality f hU hV hUV x₁
        rw [mvDelta_sub, ← hnat, hx₁, hwX, sub_self]
      obtain ⟨pY, hpY⟩ := (mv_exact_right hU hV hUV _).mp hδ_diff
      obtain ⟨pX, hpX⟩ := (hbijProd (k' + 1)).2 pY
      refine ⟨x₁ + mvJ (k' + 1) (f ⁻¹' U) (f ⁻¹' V) pX, ?_⟩
      rw [map_add, hnatJ (k' + 1) pX, hpX, hpY, add_sub_cancel]

/-! ### Part 5: Reduced Homology Splitting for Acyclic Separators -/

/-- If `A, B ⊆ M` are open, `A ∪ B = univ`, and `B` and `A ∩ B` are `Acyclic`, then
`HtildeMap k (subIncl A) : Htilde k A → Htilde k M` is bijective for every `k`. -/
lemma htilde_iso_of_acyclic_union {M : Type} [TopologicalSpace M] {A B : Set M}
    (hA : IsOpen A) (hB : IsOpen B) (hAB : A ∪ B = Set.univ)
    (hB_ac : Acyclic B) (hAB_ac : Acyclic (A ∩ B : Set M)) (k : ℕ) :
    Function.Bijective (HtildeMap k (subIncl A)) := by
  have hB_sub : ∀ r, Subsingleton (Htilde r B) := (acyclic_iff.mp hB_ac).2
  have hAB_sub : ∀ r, Subsingleton (Htilde r (A ∩ B : Set M)) := (acyclic_iff.mp hAB_ac).2
  have hAB_ne : Nonempty (A ∩ B : Set M) := (acyclic_iff.mp hAB_ac).1
  obtain ⟨⟨p₀, hp₀A, hp₀B⟩⟩ := hAB_ne
  constructor
  · -- Injectivity on `Htilde k A`
    intro a₁ a₂ hab
    suffices h0 : ∀ (a : Htilde k A), HtildeMap k (subIncl A) a = 0 → a = 0 by
      exact sub_eq_zero.mp (h0 (a₁ - a₂) (by rw [map_sub, hab, sub_self]))
    rintro ⟨a, ha⟩ hzero
    apply Subtype.ext
    have ha0 : HconcMap k (subIncl A) a = 0 := congrArg Subtype.val hzero
    have hJ : mvJ k A B (a, 0) = 0 := by
      simpa [mvJ] using ha0
    obtain ⟨w, hw⟩ := (mv_exact_mid hA hB hAB (a, 0)).mp hJ
    have hwA : HconcMap k (inclLeft A B) w = a := congrArg Prod.fst hw
    have hw_ker : w ∈ LinearMap.ker (HconcMap k (toPUnit (A ∩ B : Set M))) := by
      rw [LinearMap.mem_ker]
      have hcomp : toPUnit (A ∩ B : Set M) = (toPUnit A).comp (inclLeft A B) := by ext _
      rw [hcomp, HconcMap_comp, LinearMap.comp_apply, hwA]
      exact ha
    have hw0 : (⟨w, hw_ker⟩ : Htilde k (A ∩ B : Set M)) = 0 := (hAB_sub k).elim _ _
    have hw0' : w = 0 := congrArg Subtype.val hw0
    change a = 0
    rw [← hwA, hw0', map_zero]
  · -- Surjectivity onto `Htilde k M`
    rintro ⟨x, hx⟩
    cases k with
    | zero =>
      obtain ⟨⟨a, b⟩, hab⟩ := mv_exact_zero_surj hA hB hAB x
      -- Adjust `(a, b)` by a multiple of the point `p₀ ∈ A ∩ B` so `aug b = 0`, hence `b = 0`!
      let ptAB : Sing 0 (A ∩ B : Set M) := ⟨fun _ => ⟨p₀, hp₀A, hp₀B⟩, continuous_const⟩
      let w : Hconc 0 (A ∩ B : Set M) :=
        Submodule.Quotient.mk ⟨Finsupp.single ptAB (augH0 B b), trivial⟩
      have hw_aug : augH0 (A ∩ B : Set M) w = augH0 B b := by simp [w, augH0, aug]
      let a' : Hconc 0 A := a + HconcMap 0 (inclLeft A B) w
      let b' : Hconc 0 B := b - HconcMap 0 (inclRight A B) w
      have hb'_aug : augH0 B b' = 0 := by
        rw [map_sub, augH0_comp_HconcMap, hw_aug, sub_self]
      have hb'_ker : b' ∈ LinearMap.ker (HconcMap 0 (toPUnit B)) :=
        (mem_Htilde_zero_iff b').mpr hb'_aug
      have hb'_zero : b' = 0 := congrArg Subtype.val ((hB_sub 0).elim ⟨b', hb'_ker⟩ 0)
      have ha'_push : HconcMap 0 (subIncl A) a' = x := by
        have hsum : mvJ 0 A B (a', b') = x := by
          have hpair : (a', b') = (a, b) + mvI 0 A B w := by
            ext <;> simp [a', b', mvI, sub_eq_add_neg]
          rw [hpair, map_add, mvJ_comp_mvI, add_zero, hab]
        simpa [mvJ, hb'_zero] using hsum
      have ha'_ker : a' ∈ LinearMap.ker (HconcMap 0 (toPUnit A)) := by
        rw [mem_Htilde_zero_iff, ← augH0_comp_HconcMap (subIncl A), ha'_push]
        exact (mem_Htilde_zero_iff x).mp hx
      exact ⟨⟨a', ha'_ker⟩, Subtype.ext ha'_push⟩
    | succ k' =>
      have hδ_ker : mvDelta k' hA hB hAB x ∈ LinearMap.ker (HconcMap k' (toPUnit (A ∩ B : Set M))) := by
        cases k' with
        | zero =>
          rw [mem_Htilde_zero_iff]
          have hcomp := augH0_comp_HconcMap (inclLeft A B) (mvDelta 0 hA hB hAB x)
          rw [← hcomp]
          have hleft : HconcMap 0 (inclLeft A B) (mvDelta 0 hA hB hAB x) = 0 :=
            congrArg Prod.fst ((mv_exact_left hA hB hAB (mvDelta 0 hA hB hAB x)).mpr ⟨x, rfl⟩)
          rw [hleft, map_zero]
        | succ k'' =>
          rw [LinearMap.mem_ker]
          exact (Hconc_PUnit_subsingleton (Nat.succ_ne_zero k'')).elim _ _
      have hδ0 : mvDelta k' hA hB hAB x = 0 :=
        congrArg Subtype.val ((hAB_sub k').elim ⟨_, hδ_ker⟩ 0)
      obtain ⟨⟨a, b⟩, hab⟩ := (mv_exact_right hA hB hAB x).mp hδ0
      have hb_ker : b ∈ LinearMap.ker (HconcMap (k' + 1) (toPUnit B)) := by
        rw [LinearMap.mem_ker]
        exact (Hconc_PUnit_subsingleton (Nat.succ_ne_zero k')).elim _ _
      have hb0 : b = 0 := congrArg Subtype.val ((hB_sub (k' + 1)).elim ⟨b, hb_ker⟩ 0)
      have ha_push : HconcMap (k' + 1) (subIncl A) a = x := by
        simpa [mvJ, hb0] using hab
      have ha_ker : a ∈ LinearMap.ker (HconcMap (k' + 1) (toPUnit A)) := by
        rw [LinearMap.mem_ker]
        exact (Hconc_PUnit_subsingleton (Nat.succ_ne_zero k')).elim _ _
      exact ⟨⟨a, ha_ker⟩, Subtype.ext ha_push⟩

/-- Direct-sum splitting for reduced homology across an acyclic separator `W`:
if `L, W, R ⊆ M` are open, `L ∪ W ∪ R = univ`, `L ∩ R = ∅`, and `W, L ∩ W, R ∩ W` are `Acyclic`,
then `(a, b) ↦ (i_L)_*(a) + (i_R)_*(b) : Htilde k L × Htilde k R →ₗ[ℤ] Htilde k M` is bijective. -/
lemma htilde_split_of_acyclic_sep {M : Type} [TopologicalSpace M] {L W R : Set M}
    (hL : IsOpen L) (hW : IsOpen W) (hR : IsOpen R)
    (hcov : L ∪ W ∪ R = Set.univ) (hdisj : L ∩ R = ∅)
    (hW_ac : Acyclic W) (hLW_ac : Acyclic (L ∩ W : Set M)) (hRW_ac : Acyclic (R ∩ W : Set M))
    (k : ℕ) :
    Function.Bijective
      ((HtildeMap k (subIncl L)).comp (LinearMap.fst ℤ (Htilde k L) (Htilde k R)) +
        (HtildeMap k (subIncl R)).comp (LinearMap.snd ℤ (Htilde k L) (Htilde k R))) := by
  -- Step 1: On `U := L ∪ W`, `Htilde k L → Htilde k (L ∪ W)` is bijective!
  let U : Set M := L ∪ W
  have hU : IsOpen U := hL.union hW
  let iLU : C(L, U) := ⟨fun x => ⟨x.1, Or.inl x.2⟩, continuous_subtype_val.subtype_mk _⟩
  let A_in_U : Set U := {u | u.1 ∈ L}
  let B_in_U : Set U := {u | u.1 ∈ W}
  have hAU : IsOpen A_in_U := hL.preimage continuous_subtype_val
  have hBU : IsOpen B_in_U := hW.preimage continuous_subtype_val
  have hABU : A_in_U ∪ B_in_U = Set.univ := by
    ext ⟨x, hx⟩; simpa [A_in_U, B_in_U, U] using hx
  have hBU_ac : Acyclic B_in_U := by
    let e : B_in_U ≃ₜ W :=
      { toFun := fun x => ⟨x.1.1, x.2⟩
        invFun := fun y => ⟨⟨y.1, Or.inr y.2⟩, y.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
        continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
    exact acyclic_of_homotopyEquiv ⟨e, e.continuous⟩ ⟨e.symm, e.symm.continuous⟩
      (ContinuousMap.Homotopy.refl _) (ContinuousMap.Homotopy.refl _) hW_ac
  have hABU_ac : Acyclic (A_in_U ∩ B_in_U : Set U) := by
    let e : (A_in_U ∩ B_in_U : Set U) ≃ₜ (L ∩ W : Set M) :=
      { toFun := fun x => ⟨x.1.1, x.2.1, x.2.2⟩
        invFun := fun y => ⟨⟨y.1, Or.inl y.2.1⟩, y.2.1, y.2.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
        continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
    exact acyclic_of_homotopyEquiv ⟨e, e.continuous⟩ ⟨e.symm, e.symm.continuous⟩
      (ContinuousMap.Homotopy.refl _) (ContinuousMap.Homotopy.refl _) hLW_ac
  have hL_to_U : Function.Bijective (HtildeMap k iLU) := by
    let eL : L ≃ₜ A_in_U :=
      { toFun := fun x => ⟨⟨x.1, Or.inl x.2⟩, x.2⟩
        invFun := fun y => ⟨y.1.1, y.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
        continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }
    let fL : C(L, A_in_U) := ⟨eL, eL.continuous⟩
    let gL : C(A_in_U, L) := ⟨eL.symm, eL.symm.continuous⟩
    have hcomp : iLU = (subIncl A_in_U).comp fL := by ext _; rfl
    rw [hcomp, HtildeMap_comp]
    have hbij1 := htilde_iso_of_acyclic_union hAU hBU hABU hBU_ac hABU_ac k
    have hbij2 : Function.Bijective (HtildeMap k fL) := by
      have hl : (HtildeMap k gL).comp (HtildeMap k fL) = LinearMap.id := by
        rw [← HtildeMap_comp]
        have : gL.comp fL = ContinuousMap.id L := by ext _; rfl
        rw [this, HtildeMap_id]
      have hr : (HtildeMap k fL).comp (HtildeMap k gL) = LinearMap.id := by
        rw [← HtildeMap_comp]
        have : fL.comp gL = ContinuousMap.id A_in_U := by ext _; rfl
        rw [this, HtildeMap_id]
      exact ⟨fun a b h => by
               have h1 := congrArg (HtildeMap k gL) h
               have ha : HtildeMap k gL (HtildeMap k fL a) = a := LinearMap.congr_fun hl a
               have hb : HtildeMap k gL (HtildeMap k fL b) = b := LinearMap.congr_fun hl b
               rw [ha, hb] at h1; exact h1,
             fun y => ⟨HtildeMap k gL y, LinearMap.congr_fun hr y⟩⟩
    exact hbij1.comp hbij2
  -- Step 2: Cover `M` by `U` and `R`; note `U ∩ R = W ∩ R ≃ₜ R ∩ W` is `Acyclic`!
  have hUR_cov : U ∪ R = Set.univ := hcov
  have hUR_ac : Acyclic (U ∩ R : Set M) := by
    have heq_set : U ∩ R = R ∩ W := by
      ext x
      simp only [U, mem_inter_iff, mem_union]
      constructor
      · rintro ⟨hL | hW, hR⟩
        · have hx : x ∈ L ∩ R := ⟨hL, hR⟩
          rw [hdisj] at hx; exact hx.elim
        · exact ⟨hR, hW⟩
      · rintro ⟨hR, hW⟩
        exact ⟨Or.inr hW, hR⟩
    let e : (U ∩ R : Set M) ≃ₜ (R ∩ W : Set M) :=
      { toFun := fun x => ⟨x.1, heq_set ▸ x.2⟩
        invFun := fun y => ⟨y.1, heq_set.symm ▸ y.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun := continuous_subtype_val.subtype_mk _
        continuous_invFun := continuous_subtype_val.subtype_mk _ }
    exact acyclic_of_homotopyEquiv ⟨e, e.continuous⟩ ⟨e.symm, e.symm.continuous⟩
      (ContinuousMap.Homotopy.refl _) (ContinuousMap.Homotopy.refl _) hRW_ac
  have hUR_sub : ∀ r, Subsingleton (Htilde r (U ∩ R : Set M)) := (acyclic_iff.mp hUR_ac).2
  obtain ⟨⟨p₀, hp₀U, hp₀R⟩⟩ := (acyclic_iff.mp hUR_ac).1
  -- Show `(u, r) ↦ i_U(u) + i_R(r) : Htilde k U × Htilde k R → Htilde k M` is bijective!
  have hUR_split : Function.Bijective
      ((HtildeMap k (subIncl U)).comp (LinearMap.fst ℤ (Htilde k U) (Htilde k R)) +
        (HtildeMap k (subIncl R)).comp (LinearMap.snd ℤ (Htilde k U) (Htilde k R))) := by
    constructor
    · -- Injectivity
      intro p₁ p₂ hp
      suffices h0 : ∀ p : Htilde k U × Htilde k R,
          HtildeMap k (subIncl U) p.1 + HtildeMap k (subIncl R) p.2 = 0 → p = 0 by
        refine sub_eq_zero.mp (h0 (p₁ - p₂) ?_)
        have hp' : HtildeMap k (subIncl U) p₁.1 + HtildeMap k (subIncl R) p₁.2 =
            HtildeMap k (subIncl U) p₂.1 + HtildeMap k (subIncl R) p₂.2 := hp
        simp only [Prod.fst_sub, Prod.snd_sub, map_sub]
        calc HtildeMap k (subIncl U) p₁.1 - HtildeMap k (subIncl U) p₂.1 +
              (HtildeMap k (subIncl R) p₁.2 - HtildeMap k (subIncl R) p₂.2)
            = (HtildeMap k (subIncl U) p₁.1 + HtildeMap k (subIncl R) p₁.2) -
              (HtildeMap k (subIncl U) p₂.1 + HtildeMap k (subIncl R) p₂.2) := by abel
          _ = 0 := sub_eq_zero.mpr hp'
      rintro ⟨⟨u, hu⟩, ⟨r, hr⟩⟩ hsum
      have hsum_val : HconcMap k (subIncl U) u + HconcMap k (subIncl R) r = 0 :=
        congrArg Subtype.val hsum
      have hJ : mvJ k U R (u, r) = 0 := by
        simpa [mvJ] using hsum_val
      obtain ⟨w, hw⟩ := (mv_exact_mid hU hR hUR_cov (u, r)).mp hJ
      have hwU : HconcMap k (inclLeft U R) w = u := congrArg Prod.fst hw
      have hwR : -HconcMap k (inclRight U R) w = r := congrArg Prod.snd hw
      have hw_ker : w ∈ LinearMap.ker (HconcMap k (toPUnit (U ∩ R : Set M))) := by
        rw [LinearMap.mem_ker]
        have hcomp : toPUnit (U ∩ R : Set M) = (toPUnit U).comp (inclLeft U R) := by ext _
        rw [hcomp, HconcMap_comp, LinearMap.comp_apply, hwU]
        exact hu
      have hw0 : w = 0 := congrArg Subtype.val ((hUR_sub k).elim ⟨w, hw_ker⟩ 0)
      apply Prod.ext
      · apply Subtype.ext; change u = 0; rw [← hwU, hw0, map_zero]
      · apply Subtype.ext; change r = 0; rw [← hwR, hw0, map_zero, neg_zero]
    · -- Surjectivity
      rintro ⟨x, hx⟩
      cases k with
      | zero =>
        obtain ⟨⟨u, r⟩, hur⟩ := mv_exact_zero_surj hU hR hUR_cov x
        let ptUR : Sing 0 (U ∩ R : Set M) := ⟨fun _ => ⟨p₀, hp₀U, hp₀R⟩, continuous_const⟩
        let w : Hconc 0 (U ∩ R : Set M) :=
          Submodule.Quotient.mk ⟨Finsupp.single ptUR (augH0 R r), trivial⟩
        have hw_aug : augH0 (U ∩ R : Set M) w = augH0 R r := by simp [w, augH0, aug]
        let u' : Hconc 0 U := u + HconcMap 0 (inclLeft U R) w
        let r' : Hconc 0 R := r - HconcMap 0 (inclRight U R) w
        have hr'_aug : augH0 R r' = 0 := by
          rw [map_sub, augH0_comp_HconcMap, hw_aug, sub_self]
        have hr'_ker : r' ∈ LinearMap.ker (HconcMap 0 (toPUnit R)) :=
          (mem_Htilde_zero_iff r').mpr hr'_aug
        have hsum : mvJ 0 U R (u', r') = x := by
          have hpair : (u', r') = (u, r) + mvI 0 U R w := by
            ext <;> simp [u', r', mvI, sub_eq_add_neg]
          rw [hpair, map_add, mvJ_comp_mvI, add_zero, hur]
        have hu'_aug : augH0 U u' = 0 := by
          have hx0 : augH0 M x = 0 := (mem_Htilde_zero_iff x).mp hx
          have hsum_aug : augH0 M (HconcMap 0 (subIncl U) u' + HconcMap 0 (subIncl R) r') = 0 := by
            simpa [mvJ] using (congrArg (augH0 M) hsum).trans hx0
          rw [map_add, augH0_comp_HconcMap, augH0_comp_HconcMap, hr'_aug, add_zero] at hsum_aug
          exact hsum_aug
        have hu'_ker : u' ∈ LinearMap.ker (HconcMap 0 (toPUnit U)) :=
          (mem_Htilde_zero_iff u').mpr hu'_aug
        refine ⟨(⟨u', hu'_ker⟩, ⟨r', hr'_ker⟩), Subtype.ext ?_⟩
        change HconcMap 0 (subIncl U) u' + HconcMap 0 (subIncl R) r' = x
        simpa [mvJ] using hsum
      | succ k' =>
        have hδ_ker : mvDelta k' hU hR hUR_cov x ∈
            LinearMap.ker (HconcMap k' (toPUnit (U ∩ R : Set M))) := by
          cases k' with
          | zero =>
            rw [mem_Htilde_zero_iff]
            have hcomp := augH0_comp_HconcMap (inclLeft U R) (mvDelta 0 hU hR hUR_cov x)
            rw [← hcomp]
            have hleft : HconcMap 0 (inclLeft U R) (mvDelta 0 hU hR hUR_cov x) = 0 :=
              congrArg Prod.fst ((mv_exact_left hU hR hUR_cov (mvDelta 0 hU hR hUR_cov x)).mpr ⟨x, rfl⟩)
            rw [hleft, map_zero]
          | succ k'' =>
            rw [LinearMap.mem_ker]
            exact (Hconc_PUnit_subsingleton (Nat.succ_ne_zero k'')).elim _ _
        have hδ0 : mvDelta k' hU hR hUR_cov x = 0 :=
          congrArg Subtype.val ((hUR_sub k').elim ⟨_, hδ_ker⟩ 0)
        obtain ⟨⟨u, r⟩, hur⟩ := (mv_exact_right hU hR hUR_cov x).mp hδ0
        have hu_ker : u ∈ LinearMap.ker (HconcMap (k' + 1) (toPUnit U)) := by
          rw [LinearMap.mem_ker]
          exact (Hconc_PUnit_subsingleton (Nat.succ_ne_zero k')).elim _ _
        have hr_ker : r ∈ LinearMap.ker (HconcMap (k' + 1) (toPUnit R)) := by
          rw [LinearMap.mem_ker]
          exact (Hconc_PUnit_subsingleton (Nat.succ_ne_zero k')).elim _ _
        refine ⟨(⟨u, hu_ker⟩, ⟨r, hr_ker⟩), Subtype.ext ?_⟩
        change HconcMap (k' + 1) (subIncl U) u + HconcMap (k' + 1) (subIncl R) r = x
        simpa [mvJ] using hur
  -- Compose `hUR_split` with `hL_to_U × id`
  have hcomp_eq :
      ((HtildeMap k (subIncl L)).comp (LinearMap.fst ℤ (Htilde k L) (Htilde k R)) +
        (HtildeMap k (subIncl R)).comp (LinearMap.snd ℤ (Htilde k L) (Htilde k R))) =
      ((HtildeMap k (subIncl U)).comp (LinearMap.fst ℤ (Htilde k U) (Htilde k R)) +
        (HtildeMap k (subIncl R)).comp (LinearMap.snd ℤ (Htilde k U) (Htilde k R))).comp
        ((HtildeMap k iLU).prodMap LinearMap.id) := by
    apply LinearMap.ext
    rintro ⟨a, b⟩
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.fst_apply, LinearMap.snd_apply,
      LinearMap.prodMap_apply, LinearMap.id_apply]
    congr 1
    rw [← LinearMap.comp_apply, ← HtildeMap_comp]
    congr 2
  rw [hcomp_eq]
  have hbij_prod : Function.Bijective ((HtildeMap k iLU).prodMap (LinearMap.id : Htilde k R →ₗ[ℤ] Htilde k R)) :=
    ⟨fun p q h => Prod.ext (hL_to_U.1 (congrArg Prod.fst h)) (by simpa using congrArg Prod.snd h),
     fun p => ⟨((hL_to_U.2 p.1).choose, p.2), Prod.ext (hL_to_U.2 p.1).choose_spec rfl⟩⟩
  exact hUR_split.comp hbij_prod

end MO416713.MayerVietoris
end


/-!
# One-Dimensional Acyclicity Gluing for `mo-416713`

Given a continuous function `g : C(M, ℝ)` such that every level set `g ⁻¹' {t₀}` admits an open
neighborhood `W` with `W`, `g ⁻¹' Iio t₀ ∩ W`, and `g ⁻¹' Ioi t₀ ∩ W` all `Acyclic`, this file
proves `Acyclic M` via the reduced-homology direct-sum splitting `htilde_split_of_acyclic_sep`
and a single supremum argument `t_* := sSup {t : ℝ | α ∈ imgSub k (g ⁻¹' Ioi t)}`.
-/

noncomputable section

open Set Topology
open MO416713.SingChain MO416713.MayerVietoris

namespace MO416713.OneDimAcyclic

/-! ### Image of `Htilde k U` inside `Htilde k M` and compact-support lifting -/

/-- The image of `Htilde k U →ₗ[ℤ] Htilde k M` induced by inclusion `U ↪ M`. -/
def imgSub {M : Type} [TopologicalSpace M] (k : ℕ) (U : Set M) :
    Submodule ℤ (Htilde k M) :=
  LinearMap.range (HtildeMap k (subIncl U))

lemma imgSub_mono {M : Type} [TopologicalSpace M] {k : ℕ} {U V : Set M} (hUV : U ⊆ V) :
    imgSub k U ≤ imgSub k V := by
  rintro _ ⟨a, rfl⟩
  let iUV : C(U, V) := ⟨fun x => ⟨x.1, hUV x.2⟩, continuous_subtype_val.subtype_mk _⟩
  have hcomp : subIncl U = (subIncl V).comp iUV := by ext _; rfl
  refine ⟨HtildeMap k iUV a, ?_⟩
  rw [← LinearMap.comp_apply, ← HtildeMap_comp, ← hcomp]

/-- Injectivity of `singPush k f` when `f : C(X, Y)` is injective. -/
lemma singPush_injective {k : ℕ} {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {f : C(X, Y)} (hf : Function.Injective f) :
    Function.Injective (singPush k f) := by
  intro c₁ c₂ h
  have hcomp_inj : Function.Injective (fun σ : Sing k X => f.comp σ) := by
    intro σ₁ σ₂ heq
    ext t
    exact hf (congrFun (congrArg DFunLike.coe heq) t)
  exact Finsupp.mapDomain_injective hcomp_inj h

/-- If a singular cycle `z` in `M` has `chainImg z ⊆ U` and represents `α ∈ Htilde k M`,
then `α ∈ imgSub k U`. -/
lemma mem_imgSub_of_chainImg_subset {M : Type} [TopologicalSpace M] {k : ℕ} {U : Set M}
    (α : Htilde k M) (z : Cycles k M)
    (hz : Submodule.Quotient.mk z = α.1)
    (hsub : chainImg z.1 ⊆ U) :
    α ∈ imgSub k U := by
  let z' : SChain k U := liftChainToSub z.1 hsub
  have hz'_push : singPush k (subIncl U) z' = z.1 := singPush_val_liftChainToSub z.1 hsub
  have hz'_cyc : z' ∈ Cycles k U := by
    cases k with
    | zero => trivial
    | succ k' =>
      change singBoundary k' U z' = 0
      apply singPush_injective (f := subIncl U) Subtype.val_injective
      rw [map_zero, ← LinearMap.comp_apply, ← singBoundary_comp_singPush, LinearMap.comp_apply,
        hz'_push]
      exact z.2
  let cU : Hconc k U := Submodule.Quotient.mk ⟨z', hz'_cyc⟩
  have hcU_push : HconcMap k (subIncl U) cU = α.1 := by
    rw [← hz]
    change Submodule.Quotient.mk ⟨singPush k (subIncl U) z', _⟩ = Submodule.Quotient.mk z
    congr 1
    exact Subtype.ext hz'_push
  have hcU_ker : cU ∈ LinearMap.ker (HconcMap k (toPUnit U)) := by
    rw [LinearMap.mem_ker]
    have hcomp : toPUnit U = (toPUnit M).comp (subIncl U) := by ext _
    rw [hcomp, HconcMap_comp, LinearMap.comp_apply, hcU_push]
    exact α.2
  exact ⟨⟨cU, hcU_ker⟩, Subtype.ext hcU_push⟩

/-- Every `α : Htilde k M` is supported in `g ⁻¹' Ioo (-B) B` for some `B : ℝ`. -/
lemma exists_Ioo_of_mem {M : Type} [TopologicalSpace M] (g : C(M, ℝ)) (k : ℕ)
    (α : Htilde k M) :
    ∃ B : ℝ, α ∈ imgSub k (g ⁻¹' Ioo (-B) B) := by
  obtain ⟨z, hz⟩ := Submodule.Quotient.mk_surjective _ α.1
  have hK : IsCompact (g '' chainImg z.1) := (isCompact_chainImg z.1).image g.continuous
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ℝ)
  refine ⟨max R 0 + 1, mem_imgSub_of_chainImg_subset α z hz ?_⟩
  intro x hx
  have hgx : g x ∈ Metric.closedBall (0 : ℝ) R := hR ⟨x, hx, rfl⟩
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hgx
  have hlt : |g x| < max R 0 + 1 := by
    have : R ≤ max R 0 := le_max_left R 0
    linarith
  exact abs_lt.mp hlt

/-- Compact-support tightening on `g ⁻¹' Iio t`: every class in `imgSub k (g ⁻¹' Iio t)`
already lies in `imgSub k (g ⁻¹' Iio t')` for some `t' < t`. -/
lemma exists_Iio_lt_of_mem {M : Type} [TopologicalSpace M] (g : C(M, ℝ)) {k : ℕ} {t : ℝ}
    {α : Htilde k M} (hα : α ∈ imgSub k (g ⁻¹' Iio t)) :
    ∃ t' : ℝ, t' < t ∧ α ∈ imgSub k (g ⁻¹' Iio t') := by
  obtain ⟨β, rfl⟩ := hα
  obtain ⟨z, hz⟩ := Submodule.Quotient.mk_surjective _ β.1
  let zM : Cycles k M :=
    ⟨singPush k (subIncl (g ⁻¹' Iio t)) z.1, by
      cases k with
      | zero => trivial
      | succ k' =>
        change singBoundary k' M (singPush (k' + 1) (subIncl (g ⁻¹' Iio t)) z.1) = 0
        rw [← LinearMap.comp_apply, singBoundary_comp_singPush, LinearMap.comp_apply]
        have hz0 : singBoundary k' (g ⁻¹' Iio t : Set M) z.1 = 0 := z.2
        rw [hz0, map_zero]⟩
  have hzM : Submodule.Quotient.mk zM = (HtildeMap k (subIncl (g ⁻¹' Iio t)) β).1 := by
    change Submodule.Quotient.mk zM = HconcMap k (subIncl (g ⁻¹' Iio t)) β.1
    rw [← hz]; rfl
  let K : Set ℝ := g '' chainImg zM.1
  have hK_comp : IsCompact K := (isCompact_chainImg zM.1).image g.continuous
  have hK_sub : K ⊆ Iio t := by
    rintro _ ⟨x, hx, rfl⟩
    have hx' := chainImg_singPush_subset (subIncl (g ⁻¹' Iio t)) z.1 hx
    obtain ⟨u, _, rfl⟩ := hx'
    exact u.2
  by_cases hne : K.Nonempty
  · obtain ⟨m, hmK, hmMax⟩ := hK_comp.exists_isMaxOn hne continuousOn_id
    have hmt : m < t := hK_sub hmK
    refine ⟨(m + t) / 2, by linarith, mem_imgSub_of_chainImg_subset _ zM hzM ?_⟩
    intro x hx
    have hgx : g x ≤ m := hmMax ⟨x, hx, rfl⟩
    show g x < (m + t) / 2
    linarith
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    refine ⟨t - 1, by linarith, mem_imgSub_of_chainImg_subset _ zM hzM ?_⟩
    intro x hx
    have : g x ∈ K := ⟨x, hx, rfl⟩
    rw [hne] at this
    exact this.elim

/-- Compact-support tightening on `g ⁻¹' Ioi t`: every class in `imgSub k (g ⁻¹' Ioi t)`
already lies in `imgSub k (g ⁻¹' Ioi t')` for some `t' > t`. -/
lemma exists_Ioi_gt_of_mem {M : Type} [TopologicalSpace M] (g : C(M, ℝ)) {k : ℕ} {t : ℝ}
    {α : Htilde k M} (hα : α ∈ imgSub k (g ⁻¹' Ioi t)) :
    ∃ t' : ℝ, t < t' ∧ α ∈ imgSub k (g ⁻¹' Ioi t') := by
  obtain ⟨β, rfl⟩ := hα
  obtain ⟨z, hz⟩ := Submodule.Quotient.mk_surjective _ β.1
  let zM : Cycles k M :=
    ⟨singPush k (subIncl (g ⁻¹' Ioi t)) z.1, by
      cases k with
      | zero => trivial
      | succ k' =>
        change singBoundary k' M (singPush (k' + 1) (subIncl (g ⁻¹' Ioi t)) z.1) = 0
        rw [← LinearMap.comp_apply, singBoundary_comp_singPush, LinearMap.comp_apply]
        have hz0 : singBoundary k' (g ⁻¹' Ioi t : Set M) z.1 = 0 := z.2
        rw [hz0, map_zero]⟩
  have hzM : Submodule.Quotient.mk zM = (HtildeMap k (subIncl (g ⁻¹' Ioi t)) β).1 := by
    change Submodule.Quotient.mk zM = HconcMap k (subIncl (g ⁻¹' Ioi t)) β.1
    rw [← hz]; rfl
  let K : Set ℝ := g '' chainImg zM.1
  have hK_comp : IsCompact K := (isCompact_chainImg zM.1).image g.continuous
  have hK_sub : K ⊆ Ioi t := by
    rintro _ ⟨x, hx, rfl⟩
    have hx' := chainImg_singPush_subset (subIncl (g ⁻¹' Ioi t)) z.1 hx
    obtain ⟨u, _, rfl⟩ := hx'
    exact u.2
  by_cases hne : K.Nonempty
  · obtain ⟨m, hmK, hmMin⟩ := hK_comp.exists_isMinOn hne continuousOn_id
    have htm : t < m := hK_sub hmK
    refine ⟨(t + m) / 2, by linarith, mem_imgSub_of_chainImg_subset _ zM hzM ?_⟩
    intro x hx
    have hgx : m ≤ g x := hmMin ⟨x, hx, rfl⟩
    show (t + m) / 2 < g x
    linarith
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    refine ⟨t + 1, by linarith, mem_imgSub_of_chainImg_subset _ zM hzM ?_⟩
    intro x hx
    have : g x ∈ K := ⟨x, hx, rfl⟩
    rw [hne] at this
    exact this.elim

/-! ### Main 1D acyclicity theorem -/

/-- If `g : C(M, ℝ)` has an acyclic tubular neighborhood around every level set `g ⁻¹' {t₀}`
whose open left and right halves are also acyclic, then `M` is `Acyclic`. -/
theorem acyclic_of_real_sep {M : Type} [TopologicalSpace M] (g : C(M, ℝ))
    (hsep : ∀ t₀ : ℝ, ∃ W : Set M, IsOpen W ∧ g ⁻¹' {t₀} ⊆ W ∧
      Acyclic W ∧ Acyclic (g ⁻¹' Iio t₀ ∩ W : Set M) ∧ Acyclic (g ⁻¹' Ioi t₀ ∩ W : Set M)) :
    Acyclic M := by
  rw [acyclic_iff]
  constructor
  · obtain ⟨W, _, _, hW_ac, _, _⟩ := hsep 0
    obtain ⟨⟨x, _⟩⟩ := (acyclic_iff.mp hW_ac).1
    exact ⟨x⟩
  · intro k
    -- At every `t : ℝ`, `Htilde k M = imgSub k (g ⁻¹' Iio t) ⊕ imgSub k (g ⁻¹' Ioi t)`.
    have hsplit : ∀ t : ℝ, Function.Bijective
        ((HtildeMap k (subIncl (g ⁻¹' Iio t))).comp
            (LinearMap.fst ℤ (Htilde k (g ⁻¹' Iio t : Set M)) (Htilde k (g ⁻¹' Ioi t : Set M))) +
          (HtildeMap k (subIncl (g ⁻¹' Ioi t))).comp
            (LinearMap.snd ℤ (Htilde k (g ⁻¹' Iio t : Set M)) (Htilde k (g ⁻¹' Ioi t : Set M)))) := by
      intro t
      obtain ⟨W, hW_open, hW_sub, hW_ac, hLW_ac, hRW_ac⟩ := hsep t
      have hcov : g ⁻¹' Iio t ∪ W ∪ g ⁻¹' Ioi t = Set.univ := by
        ext x
        simp only [mem_union, mem_preimage, mem_Iio, mem_Ioi, mem_univ, iff_true]
        rcases lt_trichotomy (g x) t with hlt | heq | hgt
        · exact Or.inl (Or.inl hlt)
        · exact Or.inl (Or.inr (hW_sub heq))
        · exact Or.inr hgt
      have hdisj : g ⁻¹' Iio t ∩ g ⁻¹' Ioi t = ∅ := by
        ext x
        simp only [mem_inter_iff, mem_preimage, mem_Iio, mem_Ioi, mem_empty_iff_false, iff_false]
        exact fun ⟨h1, h2⟩ => lt_asymm h1 h2
      exact htilde_split_of_acyclic_sep (isOpen_Iio.preimage g.continuous) hW_open
        (isOpen_Ioi.preimage g.continuous) hcov hdisj hW_ac hLW_ac hRW_ac k
    have hdisj_img : ∀ (t : ℝ) {x : Htilde k M},
        x ∈ imgSub k (g ⁻¹' Iio t) → x ∈ imgSub k (g ⁻¹' Ioi t) → x = 0 := by
      intro t x ⟨a, ha⟩ ⟨b, hb⟩
      have h0 : HtildeMap k (subIncl (g ⁻¹' Iio t)) a +
          HtildeMap k (subIncl (g ⁻¹' Ioi t)) (-b) =
          HtildeMap k (subIncl (g ⁻¹' Iio t)) 0 +
          HtildeMap k (subIncl (g ⁻¹' Ioi t)) 0 := by
        rw [map_neg, ha, hb, add_neg_cancel, map_zero, map_zero, add_zero]
      have heq := (hsplit t).1 (a₁ := (a, -b)) (a₂ := (0, 0)) h0
      have ha0 : a = 0 := congrArg Prod.fst heq
      rw [← ha, ha0, map_zero]
    have hdecomp : ∀ (t : ℝ) (x : Htilde k M),
        ∃ β ∈ imgSub k (g ⁻¹' Iio t), ∃ γ ∈ imgSub k (g ⁻¹' Ioi t), x = β + γ := by
      intro t x
      obtain ⟨⟨a, b⟩, hab⟩ := (hsplit t).2 x
      exact ⟨HtildeMap k (subIncl (g ⁻¹' Iio t)) a, ⟨a, rfl⟩,
        HtildeMap k (subIncl (g ⁻¹' Ioi t)) b, ⟨b, rfl⟩, hab.symm⟩
    refine ⟨fun x y => ?_⟩
    suffices hzero : ∀ α : Htilde k M, α = 0 by rw [hzero x, hzero y]
    intro α
    by_contra hα0
    obtain ⟨B, hB⟩ := exists_Ioo_of_mem g k α
    have hα_L : α ∈ imgSub k (g ⁻¹' Iio B) :=
      imgSub_mono (fun x hx => hx.2) hB
    have hα_R : α ∈ imgSub k (g ⁻¹' Ioi (-B)) :=
      imgSub_mono (fun x hx => hx.1) hB
    let Sset : Set ℝ := {t : ℝ | α ∈ imgSub k (g ⁻¹' Ioi t)}
    have hS_ne : Sset.Nonempty := ⟨-B, hα_R⟩
    have hS_bdd : BddAbove Sset := by
      refine ⟨B, fun t ht => ?_⟩
      by_contra hgt
      push Not at hgt
      have hα_Lt : α ∈ imgSub k (g ⁻¹' Iio t) :=
        imgSub_mono (fun x hx => lt_trans hx hgt) hα_L
      exact hα0 (hdisj_img t hα_Lt ht)
    let tStar : ℝ := sSup Sset
    obtain ⟨β, hβL, γ, hγR, hαγ⟩ := hdecomp tStar α
    obtain ⟨t', ht'_lt, hβLt'⟩ := exists_Iio_lt_of_mem g hβL
    obtain ⟨s, hsS, ht'_lt_s⟩ := exists_lt_of_lt_csSup hS_ne ht'_lt
    have hα_Rt' : α ∈ imgSub k (g ⁻¹' Ioi t') :=
      imgSub_mono (fun x hx => lt_trans ht'_lt_s hx) hsS
    have hγ_Rt' : γ ∈ imgSub k (g ⁻¹' Ioi t') :=
      imgSub_mono (fun x hx => lt_trans ht'_lt hx) hγR
    have hβ_Rt' : β ∈ imgSub k (g ⁻¹' Ioi t') := by
      have hsub : β = α - γ := eq_sub_of_add_eq hαγ.symm
      rw [hsub]
      exact Submodule.sub_mem _ hα_Rt' hγ_Rt'
    have hβ0 : β = 0 := hdisj_img t' hβLt' hβ_Rt'
    have hα_RtStar : α ∈ imgSub k (g ⁻¹' Ioi tStar) := by
      rw [hαγ, hβ0, zero_add]
      exact hγR
    obtain ⟨t'', htStar_lt, hα_Rt''⟩ := exists_Ioi_gt_of_mem g hα_RtStar
    have hle : t'' ≤ tStar := le_csSup hS_bdd hα_Rt''
    linarith

end MO416713.OneDimAcyclic
end


/-!
# Smooth Submersion Flow & 1D Acyclicity Theorem for `mo-416713`

For a smooth submersion `g : M → ℝ` on a Hausdorff second-countable smooth `m`-manifold `M`
whose every level set `g ⁻¹' {t₀}` is `Acyclic`, this file proves `Acyclic M`:
1. Constructs a global smooth vector field `V` with `dg(V) = 1` via
   `exists_contMDiffSection_forall_mem_convex_of_local`.
2. Constructs single-chart `C⁰` local integral flows via Mathlib's `IsPicardLindelof` and
   Grönwall's inequality (`dist_le_of_trajectories_ODE_of_mem`).
3. Glues a global open-domain flow `Φ : {(y, s) | |s| < ρ y} → M` via `SmoothPartitionOfUnity`
   and `isMIntegralCurveOn_Ioo_eqOn_of_contMDiff_boundaryless`, builds an open tubular
   neighborhood `W_{t₀} ≃ₜ {(x, s) : F_{t₀} × ℝ | |s| < ε_M x}` around every fiber `F_{t₀}`,
   proves `W_{t₀}`, `g ⁻¹' Iio t₀ ∩ W_{t₀}`, and `g ⁻¹' Ioi t₀ ∩ W_{t₀}` are homotopy equivalent
   to `F_{t₀}` (hence `Acyclic`), and concludes `Acyclic M` from `acyclic_of_real_sep`.
-/

noncomputable section

open Set Topology Filter
open scoped Manifold ContDiff
open MO416713.SingChain MO416713.OneDimAcyclic

namespace MO416713.SubmersionFlow

/-! ### Part 1: `SigmaCompactSpace` for second-countable Euclidean manifolds -/

/-- Every second-countable manifold modelled on `EuclideanSpace ℝ (Fin m)` is σ-compact. -/
lemma sigmaCompactSpace_of_manifold (m : ℕ) (M : Type)
    [TopologicalSpace M] [SecondCountableTopology M]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) M] :
    SigmaCompactSpace M := by
  classical
  by_cases hemp : IsEmpty M
  · exact ⟨⟨fun _ => (∅ : Set M), fun _ => isCompact_empty, by
      ext x; exact isEmptyElim x⟩⟩
  rw [not_isEmpty_iff] at hemp
  have hloc : ∀ x : M, ∃ U : Set M, IsOpen U ∧ x ∈ U ∧
      ∃ K : Set M, IsCompact K ∧ U ⊆ K := by
    intro x
    let c := chartAt (EuclideanSpace ℝ (Fin m)) x
    have hx_src : x ∈ c.source := mem_chart_source _ x
    have hx_tgt : c x ∈ c.target := c.map_source hx_src
    obtain ⟨r, hrpos, hrsub⟩ := Metric.isOpen_iff.mp c.open_target (c x) hx_tgt
    have hcb_sub : Metric.closedBall (c x) (r / 2) ⊆ c.target := by
      intro u hu
      apply hrsub
      rw [Metric.mem_ball]
      rw [Metric.mem_closedBall] at hu
      linarith
    let U : Set M := c.source ∩ c ⁻¹' Metric.ball (c x) (r / 2)
    let K : Set M := c.symm '' Metric.closedBall (c x) (r / 2)
    refine ⟨U, c.continuousOn_toFun.isOpen_inter_preimage c.open_source Metric.isOpen_ball,
      ⟨hx_src, Metric.mem_ball_self (half_pos hrpos)⟩, K,
      (isCompact_closedBall (c x) (r / 2)).image_of_continuousOn
        (c.continuousOn_symm.mono hcb_sub), ?_⟩
    intro y hy
    exact ⟨c y, Metric.ball_subset_closedBall hy.2, c.left_inv hy.1⟩
  choose U hU_open hxU K hK_comp hUK using hloc
  obtain ⟨s, hs_count, hs_cov⟩ := TopologicalSpace.isOpen_iUnion_countable U hU_open
  have huniv : (⋃ x : M, U x) = Set.univ := by
    ext x; simp only [mem_iUnion, mem_univ, iff_true]; exact ⟨x, hxU x⟩
  rw [huniv] at hs_cov
  have hs_ne : s.Nonempty := by
    obtain ⟨x₀⟩ := hemp
    have : x₀ ∈ ⋃ x ∈ s, U x := by rw [hs_cov]; trivial
    obtain ⟨x, hx, _⟩ := mem_iUnion₂.mp this
    exact ⟨x, hx⟩
  obtain ⟨e, he_surj⟩ := hs_count.exists_eq_range hs_ne
  refine ⟨⟨fun n => K (e n), fun n => hK_comp (e n), ?_⟩⟩
  ext y
  simp only [mem_iUnion, mem_univ, iff_true]
  have hy : y ∈ ⋃ x ∈ s, U x := by rw [hs_cov]; trivial
  obtain ⟨x, hxs, hyU⟩ := mem_iUnion₂.mp hy
  rw [he_surj] at hxs
  obtain ⟨n, rfl⟩ := hxs
  exact ⟨n, hUK (e n) hyU⟩

/-! ### Part 2: Global smooth vector field `V` with `dg(V) = 1` -/

/-- A smooth submersion `g : M → ℝ` admits a global smooth vector field `V` with `dg(V) = 1`. -/
lemma exists_lift_vectorField {m : ℕ} {M : Type}
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) M] [IsManifold (𝓡 m) ∞ M]
    [SigmaCompactSpace M]
    (g : M → ℝ) (hg : ContMDiff (𝓡 m) 𝓘(ℝ, ℝ) ∞ g)
    (hsub : ∀ x, Function.Surjective (mfderiv (𝓡 m) 𝓘(ℝ, ℝ) g x)) :
    ∃ V : (x : M) → TangentSpace (𝓡 m) x,
      ContMDiff (𝓡 m) (𝓡 m).tangent ∞
        (fun x => (⟨x, V x⟩ : TangentBundle (𝓡 m) M)) ∧
      ∀ x, mfderiv (𝓡 m) 𝓘(ℝ, ℝ) g x (V x) = 1 := by
  let t : (x : M) → Set (TangentSpace (𝓡 m) x) :=
    fun x => { v | mfderiv (𝓡 m) 𝓘(ℝ, ℝ) g x v = 1 }
  have ht_convex : ∀ x : M, Convex ℝ (t x) := by
    intro x v₁ hv₁ v₂ hv₂ a b ha hb hab
    show mfderiv (𝓡 m) 𝓘(ℝ, ℝ) g x (a • v₁ + b • v₂) = 1
    rw [map_add, map_smul, map_smul, hv₁, hv₂]
    change a * 1 + b * 1 = 1
    linarith
  have ht_local : ∀ x₀ : M, ∃ U ∈ nhds x₀,
      ∃ s_loc : (x : M) → TangentSpace (𝓡 m) x,
        ContMDiffOn (𝓡 m) ((𝓡 m).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin m))) ∞
          (fun x => (⟨x, s_loc x⟩ : TangentBundle (𝓡 m) M)) U ∧
        ∀ x ∈ U, s_loc x ∈ t x := by
    intro x₀
    let c := chartAt (EuclideanSpace ℝ (Fin m)) x₀
    let triv := trivializationAt (EuclideanSpace ℝ (Fin m)) (TangentSpace (𝓡 m)) x₀
    let g_loc : EuclideanSpace ℝ (Fin m) → ℝ := g ∘ c.symm
    have hx₀_src : x₀ ∈ c.source := mem_chart_source _ x₀
    have hx₀_tgt : c x₀ ∈ c.target := c.map_source hx₀_src
    have hg_loc_cd : ContDiffOn ℝ ∞ g_loc c.target :=
      contMDiffOn_iff_contDiffOn.mp (hg.comp_contMDiffOn contMDiffOn_chart_symm)
    have hfg_loc_cd : ContDiffOn ℝ ∞ (fderiv ℝ g_loc) c.target :=
      hg_loc_cd.fderiv_of_isOpen c.open_target (by simp)
    -- Find `v₀ : EuclideanSpace ℝ (Fin m)` with `fderiv ℝ g_loc (c x₀) v₀ = 1`
    have hex_v0 : ∃ v₀ : EuclideanSpace ℝ (Fin m), fderiv ℝ g_loc (c x₀) v₀ = 1 := by
      obtain ⟨w, hw⟩ := hsub x₀ (1 : ℝ)
      refine ⟨mfderiv (𝓡 m) (𝓡 m) c x₀ w, ?_⟩
      have hmd_c : MDifferentiableAt (𝓡 m) (𝓡 m) c x₀ :=
        (contMDiffOn_chart (I := 𝓡 m) (x := x₀) (n := ∞)).mdifferentiableOn (by simp)
          |>.mdifferentiableAt (c.open_source.mem_nhds hx₀_src)
      have hmd_gloc : MDifferentiableAt (𝓡 m) 𝓘(ℝ, ℝ) g_loc (c x₀) := by
        have h1 : ContMDiffAt (𝓡 m) 𝓘(ℝ, ℝ) ∞ g_loc (c x₀) :=
          (hg.comp_contMDiffOn contMDiffOn_chart_symm).contMDiffAt (c.open_target.mem_nhds hx₀_tgt)
        exact h1.mdifferentiableAt (by simp)
      have hcomp := hmd_gloc.hasMFDerivAt.comp x₀ hmd_c.hasMFDerivAt
      have hev : (g_loc ∘ c) =ᶠ[nhds x₀] g := by
        filter_upwards [c.open_source.mem_nhds hx₀_src] with z hz
        simp [g_loc, c.left_inv hz]
      have hmf_eq : mfderiv (𝓡 m) 𝓘(ℝ, ℝ) g x₀ =
          (mfderiv (𝓡 m) 𝓘(ℝ, ℝ) g_loc (c x₀)).comp (mfderiv (𝓡 m) (𝓡 m) c x₀) :=
        (hcomp.congr_of_eventuallyEq hev.symm).mfderiv
      have hfeq : mfderiv (𝓡 m) 𝓘(ℝ, ℝ) g_loc (c x₀) = fderiv ℝ g_loc (c x₀) :=
        mfderiv_eq_fderiv
      have h1 := congrArg (fun L => L w) hmf_eq
      rw [hw] at h1
      change (1 : ℝ) = (mfderiv (𝓡 m) 𝓘(ℝ, ℝ) g_loc (c x₀)) (mfderiv (𝓡 m) (𝓡 m) c x₀ w) at h1
      rw [hfeq] at h1
      exact h1.symm
    obtain ⟨v₀, hv₀⟩ := hex_v0
    let α : EuclideanSpace ℝ (Fin m) → ℝ := fun u => fderiv ℝ g_loc u v₀
    have hα_cd : ContDiffOn ℝ ∞ α c.target :=
      hfg_loc_cd.clm_apply contDiffOn_const
    let V₀ : Set (EuclideanSpace ℝ (Fin m)) := c.target ∩ α ⁻¹' Ioi (1 / 2 : ℝ)
    have hV₀_open : IsOpen V₀ :=
      hα_cd.continuousOn.isOpen_inter_preimage c.open_target isOpen_Ioi
    let U : Set M := c.source ∩ c ⁻¹' V₀
    have hU_open : IsOpen U :=
      c.continuousOn_toFun.isOpen_inter_preimage c.open_source hV₀_open
    have hx₀_U : x₀ ∈ U := ⟨hx₀_src, hx₀_tgt, by
      show (1 / 2 : ℝ) < fderiv ℝ g_loc (c x₀) v₀
      rw [hv₀]; norm_num⟩
    let v_coord : M → EuclideanSpace ℝ (Fin m) := fun x => (α (c x))⁻¹ • v₀
    let s_loc : (x : M) → TangentSpace (𝓡 m) x :=
      fun x => mfderiv (𝓡 m) (𝓡 m) c.symm (c x) (v_coord x)
    refine ⟨U, hU_open.mem_nhds hx₀_U, s_loc, ?_, ?_⟩
    · have hc_U : ContMDiffOn (𝓡 m) (𝓡 m) ∞ c U :=
        (contMDiffOn_chart (I := 𝓡 m) (x := x₀)).mono inter_subset_left
      have hα_md : ContMDiffOn (𝓡 m) 𝓘(ℝ, ℝ) ∞ α c.target := by
        rwa [contMDiffOn_iff_contDiffOn]
      have hαc_U : ContMDiffOn (𝓡 m) 𝓘(ℝ, ℝ) ∞ (fun x => α (c x)) U :=
        hα_md.comp hc_U (fun _ hx => hx.2.1)
      have hinv_md : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun r : ℝ => r⁻¹) (Ioi (1 / 2 : ℝ)) := by
        rw [contMDiffOn_iff_contDiffOn]
        intro r hr
        exact (contDiffWithinAt_id (s := Ioi (1 / 2 : ℝ)) (x := r)).inv
          (ne_of_gt (lt_trans (by norm_num : (0 : ℝ) < 1 / 2) hr))
      have hα_inv_U : ContMDiffOn (𝓡 m) 𝓘(ℝ, ℝ) ∞ (fun x => (α (c x))⁻¹) U :=
        hinv_md.comp hαc_U (fun _ hx => hx.2.2)
      have hv_coord_U : ContMDiffOn (𝓡 m) (𝓡 m) ∞ v_coord U :=
        hα_inv_U.smul contMDiffOn_const
      have htriv_inv : ContMDiffOn ((𝓡 m).prod (𝓡 m)) (𝓡 m).tangent ∞
          triv.toOpenPartialHomeomorph.symm triv.target := triv.contMDiffOn_symm
      have hpair_U : ContMDiffOn (𝓡 m) ((𝓡 m).prod (𝓡 m)) ∞ (fun x => (x, v_coord x)) U :=
        contMDiffOn_id.prodMk hv_coord_U
      have hmaps_triv : MapsTo (fun x => (x, v_coord x)) U triv.target := by
        intro x hx
        rw [TangentBundle.trivializationAt_target]
        exact ⟨hx.1, Set.mem_univ _⟩
      refine (htriv_inv.comp hpair_U hmaps_triv).congr ?_
      intro x hx
      have hx_src : x ∈ c.source := hx.1
      have hx_tgt : c x ∈ c.target := c.map_source hx_src
      have htriv_eq : triv ⟨x, s_loc x⟩ = (x, v_coord x) := by
        refine Prod.ext
          (triv.coe_fst (by rw [TangentBundle.trivializationAt_source]; exact hx_src)) ?_
        have h1 : (triv ⟨x, s_loc x⟩).2 = triv.continuousLinearMapAt ℝ x (s_loc x) := by
          rw [Bundle.Trivialization.continuousLinearMapAt_apply,
            Bundle.Trivialization.linearMapAt_def_of_mem _
              (by simpa [triv, TangentBundle.trivializationAt_baseSet] using hx_src)]
          rfl
        rw [h1, TangentBundle.continuousLinearMapAt_trivializationAt hx_src]
        have hmd1 : MDifferentiableAt (𝓡 m) (𝓡 m) c.symm (c x) :=
          (contMDiffOn_chart_symm (I := 𝓡 m) (x := x₀) (n := ∞)).mdifferentiableOn (by simp)
            |>.mdifferentiableAt (c.open_target.mem_nhds hx_tgt)
        have hmd2 : MDifferentiableAt (𝓡 m) (𝓡 m) (extChartAt (𝓡 m) x₀) (c.symm (c x)) := by
          rw [c.left_inv hx_src]; exact mdifferentiableAt_extChartAt hx_src
        have hcomp := (mfderiv_comp (c x) hmd2 hmd1).symm
        rw [c.left_inv hx_src] at hcomp
        have hev_id : (extChartAt (𝓡 m) x₀ ∘ c.symm) =ᶠ[nhds (c x)] id := by
          filter_upwards [c.open_target.mem_nhds hx_tgt] with u hu
          show c (c.symm u) = u
          exact c.right_inv hu
        have hder_id : mfderiv (𝓡 m) (𝓡 m) (extChartAt (𝓡 m) x₀ ∘ c.symm) (c x) =
            ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m)) := by
          rw [mfderiv_eq_fderiv]
          exact ((hasFDerivAt_id (c x)).congr_of_eventuallyEq hev_id).fderiv
        exact congrArg (fun L => L (v_coord x)) (hcomp.trans hder_id)
      have hmem_src : (⟨x, s_loc x⟩ : TangentBundle (𝓡 m) M) ∈ triv.source := by
        rw [TangentBundle.trivializationAt_source]; exact hx_src
      show (⟨x, s_loc x⟩ : TangentBundle (𝓡 m) M) = triv.toOpenPartialHomeomorph.symm (x, v_coord x)
      rw [← htriv_eq]
      exact (triv.toOpenPartialHomeomorph.left_inv hmem_src).symm
    · intro x hx
      have hx_src : x ∈ c.source := hx.1
      have hx_tgt : c x ∈ c.target := hx.2.1
      show mfderiv (𝓡 m) 𝓘(ℝ, ℝ) g x (s_loc x) = 1
      have hmd1 : MDifferentiableAt (𝓡 m) (𝓡 m) c.symm (c x) :=
        (contMDiffOn_chart_symm (I := 𝓡 m) (x := x₀) (n := ∞)).mdifferentiableOn (by simp)
          |>.mdifferentiableAt (c.open_target.mem_nhds hx_tgt)
      have hmd2 : MDifferentiableAt (𝓡 m) 𝓘(ℝ, ℝ) g (c.symm (c x)) := by
        rw [c.left_inv hx_src]; exact hg.mdifferentiable (by simp) x
      have hcomp := (mfderiv_comp (c x) hmd2 hmd1).symm
      rw [c.left_inv hx_src] at hcomp
      have hfeq : mfderiv (𝓡 m) 𝓘(ℝ, ℝ) g_loc (c x) = fderiv ℝ g_loc (c x) := mfderiv_eq_fderiv
      have hval : mfderiv (𝓡 m) 𝓘(ℝ, ℝ) g x (s_loc x) = fderiv ℝ g_loc (c x) (v_coord x) :=
        congrArg (fun L => L (v_coord x)) (hcomp.trans hfeq)
      rw [hval]
      change fderiv ℝ g_loc (c x) ((α (c x))⁻¹ • v₀) = 1
      rw [map_smul, smul_eq_mul]
      have hne : α (c x) ≠ 0 := by
        have hgt : (1 / 2 : ℝ) < α (c x) := hx.2.2
        linarith
      exact inv_mul_cancel₀ hne
  obtain ⟨s, hs⟩ := exists_contMDiffSection_forall_mem_convex_of_local (𝓡 m)
    (n := (⊤ : ℕ∞)) (F_fiber := EuclideanSpace ℝ (Fin m))
    (TangentSpace (𝓡 m)) t ht_convex ht_local
  exact ⟨fun x => s x, s.contMDiff, fun x => hs x⟩

/-! ### Part 3: Local `C⁰` ODE flows via Picard–Lindelöf and Grönwall -/

/-- Local continuous ODE flow in Euclidean space via `IsPicardLindelof` and Grönwall. -/
lemma local_euclid_flow {m : ℕ} (f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (hf : ContDiff ℝ ∞ f) (y₀ : EuclideanSpace ℝ (Fin m)) (R : ℝ) (hR : 0 < R) :
    ∃ (δ : ℝ) (φ : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)),
      0 < δ ∧
      ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin m) => φ p.1 p.2)
        (Ioo (-δ) δ ×ˢ Metric.ball y₀ (R / 2)) ∧
      (∀ y ∈ Metric.ball y₀ (R / 2), φ 0 y = y) ∧
      (∀ y ∈ Metric.ball y₀ (R / 2), ∀ t ∈ Ioo (-δ) δ, φ t y ∈ Metric.ball y₀ R) ∧
      (∀ y ∈ Metric.ball y₀ (R / 2), ∀ t ∈ Ioo (-δ) δ,
        HasDerivAt (fun s => φ s y) (f (φ t y)) t) := by
  classical
  let E := EuclideanSpace ℝ (Fin m)
  let b : ContDiffBump y₀ := ⟨3 * R / 4, R, by linarith, by linarith⟩
  let g : E → E := fun u => b u • f u
  have hg_cd : ContDiff ℝ ∞ g := b.contDiff.smul hf
  have hK_comp : IsCompact (Metric.closedBall y₀ R) := isCompact_closedBall y₀ R
  obtain ⟨B₀, hB₀⟩ := hK_comp.exists_bound_of_continuousOn hg_cd.continuous.continuousOn
  have hg_bound_all : ∀ u : E, ‖g u‖ ≤ max B₀ 1 := by
    intro u
    by_cases hu : u ∈ Metric.closedBall y₀ R
    · exact le_trans (hB₀ u hu) (le_max_left _ _)
    · have hbu : b u = 0 := by
        apply b.zero_of_le_dist
        simp only [Metric.mem_closedBall, not_le] at hu
        exact le_of_lt hu
      simp only [g, hbu, zero_smul, norm_zero]
      exact le_trans zero_le_one (le_max_right _ _)
  obtain ⟨C₀, hC₀⟩ := hK_comp.exists_bound_of_continuousOn
    (hg_cd.continuous_fderiv (by simp)).continuousOn
  let K_lip : NNReal := ⟨max C₀ 0, le_max_right _ _⟩
  have hg_lip : LipschitzOnWith K_lip g (Metric.closedBall y₀ R) :=
    Convex.lipschitzOnWith_of_nnnorm_fderiv_le
      (fun u _ => hg_cd.differentiable (by simp) u)
      (fun u hu => by
        show (‖fderiv ℝ g u‖₊ : ℝ) ≤ max C₀ 0
        exact le_trans (hC₀ u hu) (le_max_left _ _))
      (convex_closedBall y₀ R)
  let L_nn : NNReal := ⟨max B₀ 1, le_trans zero_le_one (le_max_right _ _)⟩
  have hL_pos : (0 : ℝ) < (L_nn : ℝ) := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let δ : ℝ := (R / 4) / (L_nn : ℝ)
  have hδpos : 0 < δ := div_pos (by linarith) hL_pos
  let a_nn : NNReal := ⟨R, le_of_lt hR⟩
  let r_nn : NNReal := ⟨R / 2, by linarith⟩
  have hPL : IsPicardLindelof (fun _ : ℝ => g)
      ⟨(0 : ℝ), ⟨neg_nonpos.mpr (le_of_lt hδpos), le_of_lt hδpos⟩⟩ y₀ a_nn r_nn L_nn K_lip := by
    refine IsPicardLindelof.mk (fun _ _ => hg_lip) (fun _ _ => continuousOn_const)
      (fun _ _ u _ => hg_bound_all u) ?_
    have hmax : max (δ - 0) (0 - -δ) = δ := by simp
    rw [hmax]
    show (L_nn : ℝ) * ((R / 4) / (L_nn : ℝ)) ≤ R - R / 2
    rw [mul_div_cancel₀ _ (ne_of_gt hL_pos)]
    linarith
  have hex : ∀ y : E, ∃ α : ℝ → E,
      (y ∈ Metric.closedBall y₀ (R / 2) →
        α 0 = y ∧ ∀ t ∈ Icc (-δ) δ, HasDerivWithinAt α (g (α t)) (Icc (-δ) δ) t) := by
    intro y
    by_cases hy : y ∈ Metric.closedBall y₀ (R / 2)
    · obtain ⟨α, hα0, hαd⟩ := hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt hy
      exact ⟨α, fun _ => ⟨hα0, hαd⟩⟩
    · exact ⟨fun _ => y, fun h => (hy h).elim⟩
  choose sol hsol using hex
  let φ : ℝ → E → E := fun t y => sol y t
  have hφ_0 : ∀ y ∈ Metric.closedBall y₀ (R / 2), φ 0 y = y := fun y hy => (hsol y hy).1
  have hφ_deriv : ∀ y ∈ Metric.closedBall y₀ (R / 2), ∀ t ∈ Icc (-δ) δ,
      HasDerivWithinAt (fun s => φ s y) (g (φ t y)) (Icc (-δ) δ) t := fun y hy => (hsol y hy).2
  have hφ_lip_t : ∀ y ∈ Metric.closedBall y₀ (R / 2), ∀ s ∈ Icc (-δ) δ, ∀ t ∈ Icc (-δ) δ,
      dist (φ s y) (φ t y) ≤ (L_nn : ℝ) * |s - t| := by
    intro y hy s hs t ht
    rw [dist_eq_norm]
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun u hu => hφ_deriv y hy u hu)
      (fun u _ => hg_bound_all (φ u y))
      (convex_Icc (-δ) δ) ht hs
    rw [Real.norm_eq_abs] at hmvt
    exact hmvt
  have hφ_in_ball : ∀ y ∈ Metric.ball y₀ (R / 2), ∀ t ∈ Icc (-δ) δ,
      φ t y ∈ Metric.ball y₀ (3 * R / 4) := by
    intro y hy t ht
    have hy_cb : y ∈ Metric.closedBall y₀ (R / 2) := Metric.ball_subset_closedBall hy
    have h0_mem : (0 : ℝ) ∈ Icc (-δ) δ := ⟨neg_nonpos.mpr (le_of_lt hδpos), le_of_lt hδpos⟩
    have hmove := hφ_lip_t y hy_cb t ht 0 h0_mem
    rw [hφ_0 y hy_cb, sub_zero] at hmove
    have habs : |t| ≤ δ := abs_le.mpr ht
    have hbound : dist (φ t y) y ≤ R / 4 := by
      calc dist (φ t y) y ≤ (L_nn : ℝ) * |t| := hmove
        _ ≤ (L_nn : ℝ) * δ := mul_le_mul_of_nonneg_left habs (le_of_lt hL_pos)
        _ = R / 4 := mul_div_cancel₀ _ (ne_of_gt hL_pos)
    rw [Metric.mem_ball] at hy ⊢
    calc dist (φ t y) y₀ ≤ dist (φ t y) y + dist y y₀ := dist_triangle _ _ _
      _ < R / 4 + R / 2 := by linarith
      _ = 3 * R / 4 := by ring
  have hφ_in_cb : ∀ y ∈ Metric.ball y₀ (R / 2), ∀ t ∈ Icc (-δ) δ,
      φ t y ∈ Metric.closedBall y₀ R := fun y hy t ht =>
    Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) (hφ_in_ball y hy t ht))
  -- Grönwall spatial stability on `Icc (-δ) δ`
  have hφ_gronwall : ∀ y₁ ∈ Metric.ball y₀ (R / 2), ∀ y₂ ∈ Metric.ball y₀ (R / 2),
      ∀ t ∈ Icc (-δ) δ, dist (φ t y₁) (φ t y₂) ≤ dist y₁ y₂ * Real.exp ((K_lip : ℝ) * δ) := by
    intro y₁ hy₁ y₂ hy₂ t ht
    have hy₁_cb : y₁ ∈ Metric.closedBall y₀ (R / 2) := Metric.ball_subset_closedBall hy₁
    have hy₂_cb : y₂ ∈ Metric.closedBall y₀ (R / 2) := Metric.ball_subset_closedBall hy₂
    have hcont1 : ContinuousOn (fun s => φ s y₁) (Icc (-δ) δ) := fun s hs =>
      (hφ_deriv y₁ hy₁_cb s hs).continuousWithinAt
    have hcont2 : ContinuousOn (fun s => φ s y₂) (Icc (-δ) δ) := fun s hs =>
      (hφ_deriv y₂ hy₂_cb s hs).continuousWithinAt
    by_cases ht0 : 0 ≤ t
    · have hsub : Icc (0 : ℝ) δ ⊆ Icc (-δ) δ := Icc_subset_Icc_left (neg_nonpos.mpr (le_of_lt hδpos))
      have hici : ∀ u ∈ Ico (0 : ℝ) δ,
          Icc (-δ) δ ∈ nhdsWithin u (Ici u) := fun u hu => by
        rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
        refine ⟨Ioo (-δ) δ, isOpen_Ioo.mem_nhds ⟨by linarith [hu.1], hu.2⟩, ?_⟩
        intro z hz; exact Ioo_subset_Icc_self hz.1
      have hgr := dist_le_of_trajectories_ODE_of_mem
        (v := fun _ => g) (s := fun _ => Metric.closedBall y₀ R) (K := K_lip)
        (f := fun s => φ s y₁) (g := fun s => φ s y₂) (a := 0) (b := δ) (δ := dist y₁ y₂)
        (fun _ _ => hg_lip)
        (hcont1.mono hsub)
        (fun u hu => (hφ_deriv y₁ hy₁_cb u (hsub (Ico_subset_Icc_self hu))).mono_of_mem_nhdsWithin
          (hici u hu))
        (fun u hu => hφ_in_cb y₁ hy₁ u (hsub (Ico_subset_Icc_self hu)))
        (hcont2.mono hsub)
        (fun u hu => (hφ_deriv y₂ hy₂_cb u (hsub (Ico_subset_Icc_self hu))).mono_of_mem_nhdsWithin
          (hici u hu))
        (fun u hu => hφ_in_cb y₂ hy₂ u (hsub (Ico_subset_Icc_self hu)))
        (by rw [hφ_0 y₁ hy₁_cb, hφ_0 y₂ hy₂_cb])
        t ⟨ht0, ht.2⟩
      have hexp : Real.exp ((K_lip : ℝ) * (t - 0)) ≤ Real.exp ((K_lip : ℝ) * δ) := by
        apply Real.exp_le_exp.mpr
        rw [sub_zero]
        exact mul_le_mul_of_nonneg_left ht.2 K_lip.coe_nonneg
      exact le_trans hgr (mul_le_mul_of_nonneg_left hexp dist_nonneg)
    · -- Negative time `t < 0`: reverse time `u ↦ φ (-u) y` on `[0, δ]` with vector field `-g`
      push Not at ht0
      have hneg_lip : LipschitzOnWith K_lip (fun u => -g u) (Metric.closedBall y₀ R) := by
        intro u₁ hu₁ u₂ hu₂
        simpa [edist_neg_neg] using hg_lip hu₁ hu₂
      have hmaps_neg : MapsTo (fun u : ℝ => -u) (Icc (0 : ℝ) δ) (Icc (-δ) δ) := by
        intro u hu; exact ⟨by linarith [hu.2], by linarith [hu.1]⟩
      have hderiv_rev : ∀ y ∈ Metric.closedBall y₀ (R / 2), ∀ u ∈ Ico (0 : ℝ) δ,
          HasDerivWithinAt (fun s => φ (-s) y) (-g (φ (-u) y)) (Ici u) u := by
        intro y hy u hu
        have hmem_oo : -u ∈ Ioo (-δ) δ := ⟨by linarith [hu.2], by linarith [hu.1]⟩
        have hhd : HasDerivAt (fun s => φ s y) (g (φ (-u) y)) (-u) :=
          (hφ_deriv y hy (-u) (Ioo_subset_Icc_self hmem_oo)).hasDerivAt
            (mem_nhds_iff.mpr ⟨Ioo (-δ) δ, Ioo_subset_Icc_self, isOpen_Ioo, hmem_oo⟩)
        have hcomp : HasFDerivAt (fun s => φ (-s) y)
            ((ContinuousLinearMap.toSpanSingleton ℝ (g (φ (-u) y))).comp
              (-(ContinuousLinearMap.id ℝ ℝ))) u :=
          hhd.hasFDerivAt.comp u (hasFDerivAt_id u).neg
        have hclm : (ContinuousLinearMap.toSpanSingleton ℝ (g (φ (-u) y))).comp
            (-(ContinuousLinearMap.id ℝ ℝ)) =
            ContinuousLinearMap.toSpanSingleton ℝ (-g (φ (-u) y)) := by
          ext r; simp
        rw [hclm] at hcomp
        exact hcomp.hasFDerivWithinAt
      have hgr := dist_le_of_trajectories_ODE_of_mem
        (v := fun _ u => -g u) (s := fun _ => Metric.closedBall y₀ R) (K := K_lip)
        (f := fun s => φ (-s) y₁) (g := fun s => φ (-s) y₂) (a := 0) (b := δ) (δ := dist y₁ y₂)
        (fun _ _ => hneg_lip)
        (hcont1.comp continuousOn_neg hmaps_neg)
        (fun u hu => hderiv_rev y₁ hy₁_cb u hu)
        (fun u hu => hφ_in_cb y₁ hy₁ (-u) (hmaps_neg (Ico_subset_Icc_self hu)))
        (hcont2.comp continuousOn_neg hmaps_neg)
        (fun u hu => hderiv_rev y₂ hy₂_cb u hu)
        (fun u hu => hφ_in_cb y₂ hy₂ (-u) (hmaps_neg (Ico_subset_Icc_self hu)))
        (by simp [hφ_0 y₁ hy₁_cb, hφ_0 y₂ hy₂_cb])
        (-t) ⟨by linarith, by linarith [ht.1]⟩
      have hexp : Real.exp ((K_lip : ℝ) * (-t - 0)) ≤ Real.exp ((K_lip : ℝ) * δ) := by
        apply Real.exp_le_exp.mpr
        rw [sub_zero]
        exact mul_le_mul_of_nonneg_left (by linarith [ht.1]) K_lip.coe_nonneg
      simpa only [neg_neg] using le_trans hgr (mul_le_mul_of_nonneg_left hexp dist_nonneg)
  refine ⟨δ, φ, hδpos, ?_, fun y hy => hφ_0 y (Metric.ball_subset_closedBall hy),
    fun y hy t ht => Metric.ball_subset_ball (by linarith) (hφ_in_ball y hy t (Ioo_subset_Icc_self ht)),
    ?_⟩
  · -- Joint continuity on `Ioo (-δ) δ ×ˢ Metric.ball y₀ (R / 2)`
    rw [Metric.continuousOn_iff]
    intro p hp ε hε
    have hCpos : 0 < Real.exp ((K_lip : ℝ) * δ) + (L_nn : ℝ) := by positivity
    refine ⟨ε / (Real.exp ((K_lip : ℝ) * δ) + (L_nn : ℝ)), div_pos hε hCpos, fun q hq hdist => ?_⟩
    have hdt : |q.1 - p.1| < ε / (Real.exp ((K_lip : ℝ) * δ) + (L_nn : ℝ)) := by
      have := lt_of_le_of_lt (le_max_left (dist q.1 p.1) (dist q.2 p.2)) hdist
      simpa [Real.dist_eq] using this
    have hdy : dist q.2 p.2 < ε / (Real.exp ((K_lip : ℝ) * δ) + (L_nn : ℝ)) :=
      lt_of_le_of_lt (le_max_right (dist q.1 p.1) (dist q.2 p.2)) hdist
    have h1 := hφ_gronwall q.2 hq.2 p.2 hp.2 q.1 (Ioo_subset_Icc_self hq.1)
    have h2 := hφ_lip_t p.2 (Metric.ball_subset_closedBall hp.2) q.1 (Ioo_subset_Icc_self hq.1)
      p.1 (Ioo_subset_Icc_self hp.1)
    have htri : dist (φ q.1 q.2) (φ p.1 p.2) ≤
        dist (φ q.1 q.2) (φ q.1 p.2) + dist (φ q.1 p.2) (φ p.1 p.2) := dist_triangle _ _ _
    have hmul : dist q.2 p.2 * Real.exp ((K_lip : ℝ) * δ) + (L_nn : ℝ) * |q.1 - p.1| < ε := by
      have hm1 : dist q.2 p.2 * Real.exp ((K_lip : ℝ) * δ) <
          (ε / (Real.exp ((K_lip : ℝ) * δ) + (L_nn : ℝ))) * Real.exp ((K_lip : ℝ) * δ) :=
        mul_lt_mul_of_pos_right hdy (Real.exp_pos _)
      have hm2 : (L_nn : ℝ) * |q.1 - p.1| <
          (L_nn : ℝ) * (ε / (Real.exp ((K_lip : ℝ) * δ) + (L_nn : ℝ))) :=
        mul_lt_mul_of_pos_left hdt hL_pos
      have hsum : (ε / (Real.exp ((K_lip : ℝ) * δ) + (L_nn : ℝ))) * Real.exp ((K_lip : ℝ) * δ) +
          (L_nn : ℝ) * (ε / (Real.exp ((K_lip : ℝ) * δ) + (L_nn : ℝ))) = ε := by
        field_simp [ne_of_gt hCpos]
      linarith
    linarith
  · -- Derivative equals `f (φ t y)` since `φ t y ∈ ball y₀ (3 * R / 4)` where `b = 1`
    intro y hy t ht
    have hhd : HasDerivAt (fun s => φ s y) (g (φ t y)) t :=
      (hφ_deriv y (Metric.ball_subset_closedBall hy) t (Ioo_subset_Icc_self ht)).hasDerivAt
        (mem_nhds_iff.mpr ⟨Ioo (-δ) δ, Ioo_subset_Icc_self, isOpen_Ioo, ht⟩)
    have hb1 : b (φ t y) = 1 :=
      b.one_of_mem_closedBall (Metric.ball_subset_closedBall (hφ_in_ball y hy t (Ioo_subset_Icc_self ht)))
    simpa [g, hb1] using hhd

/-- Local continuous manifold flow of a smooth vector field `V` in a single chart around `x₀`. -/
lemma local_manifold_flow_c0 {m : ℕ} {M : Type}
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) M] [IsManifold (𝓡 m) ∞ M]
    (V : (x : M) → TangentSpace (𝓡 m) x)
    (hV : ContMDiff (𝓡 m) (𝓡 m).tangent ∞
      (fun x => (⟨x, V x⟩ : TangentBundle (𝓡 m) M)))
    (x₀ : M) :
    ∃ (δ : ℝ) (U : Set M) (ψ : ℝ → M → M),
      0 < δ ∧ IsOpen U ∧ x₀ ∈ U ∧
      ContinuousOn (fun p : ℝ × M => ψ p.1 p.2) (Ioo (-δ) δ ×ˢ U) ∧
      (∀ x ∈ U, ψ 0 x = x) ∧
      (∀ x ∈ U, IsMIntegralCurveOn (fun t => ψ t x) V (Ioo (-δ) δ)) := by
  classical
  let c := chartAt (EuclideanSpace ℝ (Fin m)) x₀
  let y₀ : EuclideanSpace ℝ (Fin m) := c x₀
  have hy₀ : y₀ ∈ c.target := c.map_source (mem_chart_source _ x₀)
  obtain ⟨R₀, hR₀pos, hR₀sub⟩ := Metric.isOpen_iff.mp c.open_target y₀ hy₀
  set R := R₀ / 3 with hR_def
  have hRpos : 0 < R := by linarith
  let b : ContDiffBump y₀ := ⟨R, 2 * R, hRpos, by linarith⟩
  have hball_sub : Metric.closedBall y₀ (2 * R) ⊆ c.target := by
    intro y hy
    apply hR₀sub
    rw [Metric.mem_ball]
    rw [Metric.mem_closedBall] at hy
    linarith [hR_def]
  let triv := trivializationAt (EuclideanSpace ℝ (Fin m)) (TangentSpace (𝓡 m)) x₀
  let vChart : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) :=
    fun y => (triv ⟨c.symm y, V (c.symm y)⟩).2
  let f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) :=
    fun y => if y ∈ c.target then b y • vChart y else 0
  have hvChart_smooth : ContDiffOn ℝ ∞ vChart c.target := by
    have hc_symm : ContMDiffOn (𝓡 m) (𝓡 m) ∞ c.symm c.target := contMDiffOn_chart_symm
    have hV_comp : ContMDiffOn (𝓡 m) (𝓡 m).tangent ∞
        (fun y => (⟨c.symm y, V (c.symm y)⟩ : TangentBundle (𝓡 m) M)) c.target :=
      hV.comp_contMDiffOn hc_symm
    have htriv_smooth : ContMDiffOn (𝓡 m).tangent ((𝓡 m).prod (𝓡 m)) ∞
        triv triv.source := triv.contMDiffOn
    have hmaps : MapsTo (fun y => (⟨c.symm y, V (c.symm y)⟩ : TangentBundle (𝓡 m) M))
        c.target triv.source := by
      intro y hy
      rw [TangentBundle.trivializationAt_source]
      exact c.map_target hy
    have hsnd : ContMDiffOn (𝓡 m) (𝓡 m) ∞ vChart c.target :=
      contMDiff_snd.comp_contMDiffOn (htriv_smooth.comp hV_comp hmaps)
    rwa [contMDiffOn_iff_contDiffOn] at hsnd
  have hf_smooth : ContDiff ℝ ∞ f := by
    rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy' : y ∈ Metric.closedBall y₀ (2 * R)
    · have hy_tgt : y ∈ c.target := hball_sub hy'
      have hcd : ContDiffAt ℝ ∞ (fun z => b z • vChart z) y :=
        (b.contDiff.contDiffAt).smul (hvChart_smooth.contDiffAt (c.open_target.mem_nhds hy_tgt))
      refine hcd.congr_of_eventuallyEq ?_
      filter_upwards [c.open_target.mem_nhds hy_tgt] with z hz
      simp [f, hz]
    · have hopen_compl : IsOpen (Metric.closedBall y₀ (2 * R))ᶜ :=
        Metric.isClosed_closedBall.isOpen_compl
      refine contDiffAt_const (c := (0 : EuclideanSpace ℝ (Fin m))).congr_of_eventuallyEq ?_
      filter_upwards [hopen_compl.mem_nhds hy'] with z hz
      have hbz : b z = 0 := by
        apply b.zero_of_le_dist
        simp only [Set.mem_compl_iff, Metric.mem_closedBall, not_le] at hz
        exact le_of_lt hz
      simp [f, hbz]
  obtain ⟨δ, φ, hδpos, hφ_cont, hφ0, hφ_ball, hφ_deriv⟩ :=
    local_euclid_flow f hf_smooth y₀ R hRpos
  let U : Set M := c.source ∩ c ⁻¹' Metric.ball y₀ (R / 2)
  have hU_open : IsOpen U :=
    c.continuousOn_toFun.isOpen_inter_preimage c.open_source Metric.isOpen_ball
  have hx₀_U : x₀ ∈ U := ⟨mem_chart_source _ x₀, Metric.mem_ball_self (half_pos hRpos)⟩
  let ψ : ℝ → M → M := fun t x => c.symm (φ t (c x))
  refine ⟨δ, U, ψ, hδpos, hU_open, hx₀_U, ?_, ?_, ?_⟩
  · have hstep1 : ContinuousOn (fun p : ℝ × M => (p.1, c p.2)) (Ioo (-δ) δ ×ˢ U) :=
      continuousOn_fst.prodMk (c.continuousOn_toFun.comp continuousOn_snd (fun _ hp => hp.2.1))
    have hstep12 : ContinuousOn (fun p : ℝ × M => φ p.1 (c p.2)) (Ioo (-δ) δ ×ˢ U) :=
      hφ_cont.comp hstep1 (fun _ hp => ⟨hp.1, hp.2.2⟩)
    exact c.continuousOn_symm.comp hstep12 (fun p hp =>
      hball_sub (Metric.ball_subset_closedBall
        (Metric.ball_subset_ball (by linarith) (hφ_ball (c p.2) hp.2.2 p.1 hp.1))))
  · intro x hx
    rw [show ψ 0 x = c.symm (φ 0 (c x)) from rfl, hφ0 (c x) hx.2, c.left_inv hx.1]
  · intro x hx t ht
    have hyt : φ t (c x) ∈ Metric.ball y₀ R := hφ_ball (c x) hx.2 t ht
    have hyt_tgt : φ t (c x) ∈ c.target :=
      hball_sub (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hyt))
    have hbt : b (φ t (c x)) = 1 := b.one_of_mem_closedBall (Metric.ball_subset_closedBall hyt)
    have hft : f (φ t (c x)) = vChart (φ t (c x)) := by simp [f, hyt_tgt, hbt]
    have hderiv_φ : HasDerivAt (fun s => φ s (c x)) (vChart (φ t (c x))) t := by
      rw [← hft]; exact hφ_deriv (c x) hx.2 t ht
    have hmf_φ : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 m) (fun s => φ s (c x)) t
        (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (vChart (φ t (c x)))) := by
      rw [hasMFDerivAt_iff_hasFDerivAt]; exact hderiv_φ.hasFDerivAt
    have hmd_symm : MDifferentiableAt (𝓡 m) (𝓡 m) c.symm (φ t (c x)) :=
      (contMDiffOn_chart_symm (I := 𝓡 m) (x := x₀) (n := ∞)).mdifferentiableOn (by simp)
        |>.mdifferentiableAt (c.open_target.mem_nhds hyt_tgt)
    have hmf_comp := hmd_symm.hasMFDerivAt.comp t hmf_φ
    have hval : mfderiv (𝓡 m) (𝓡 m) c.symm (φ t (c x)) (vChart (φ t (c x))) = V (ψ t x) := by
      let z := ψ t x
      have hz_src : z ∈ c.source := c.map_target hyt_tgt
      have hcz : c z = φ t (c x) := c.right_inv hyt_tgt
      have hv_eq : vChart (φ t (c x)) =
          mfderiv (𝓡 m) (𝓡 m) (extChartAt (𝓡 m) x₀) z (V z) := by
        show (triv ⟨z, V z⟩).2 = _
        have h1 : (triv ⟨z, V z⟩).2 = triv.continuousLinearMapAt ℝ z (V z) := by
          rw [Bundle.Trivialization.continuousLinearMapAt_apply,
            Bundle.Trivialization.linearMapAt_def_of_mem _
              (by simpa [triv, TangentBundle.trivializationAt_baseSet] using hz_src)]
          rfl
        rw [h1, TangentBundle.continuousLinearMapAt_trivializationAt hz_src]
        rfl
      have hsymm_eq : mfderiv (𝓡 m) (𝓡 m) c.symm (φ t (c x)) =
          mfderivWithin (𝓡 m) (𝓡 m) (extChartAt (𝓡 m) x₀).symm
            (range (𝓡 m)) (extChartAt (𝓡 m) x₀ z) := by
        have hr : range (𝓡 m) = Set.univ := by simp
        rw [hr, mfderivWithin_univ]
        show mfderiv (𝓡 m) (𝓡 m) c.symm (φ t (c x)) = mfderiv (𝓡 m) (𝓡 m) c.symm (c z)
        rw [hcz]
      rw [hv_eq, hsymm_eq]
      have hz_tgt : extChartAt (𝓡 m) x₀ z ∈ (extChartAt (𝓡 m) x₀).target := by
        rw [extChartAt_target, extChartAt_coe]
        exact ⟨by simpa [c, hcz] using hyt_tgt, Set.mem_range_self _⟩
      have hinv := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt (I := 𝓡 m) hz_tgt
      have hz_src' : z ∈ (extChartAt (𝓡 m) x₀).source := by simpa [extChartAt_source] using hz_src
      have hli : (extChartAt (𝓡 m) x₀).symm (extChartAt (𝓡 m) x₀ z) = z :=
        (extChartAt (𝓡 m) x₀).left_inv hz_src'
      rw [hli] at hinv
      exact congrArg (fun L => L (V z)) hinv
    refine Eq.mp ?_ (hmf_comp.hasMFDerivWithinAt (s := Ioo (-δ) δ))
    congr 1
    apply ContinuousLinearMap.ext
    intro (s : ℝ)
    change (mfderiv (𝓡 m) (𝓡 m) c.symm (φ t (c x))) (s • vChart (φ t (c x))) =
      s • V (c.symm (φ t (c x)))
    have hs := map_smul (mfderiv (𝓡 m) (𝓡 m) c.symm (φ t (c x))) s (vChart (φ t (c x)))
    exact hs.trans (congrArg (s • ·) hval)

/-! ### Part 4: Partition-of-unity weighted radius helper -/

/-- Given an open cover `{U x}` of `M` and positive numbers `δ x > 0`, a smooth partition of unity
gives a continuous positive function `ρ : M → ℝ` such that for every `y : M`, there exists `x`
with `y ∈ U x` and `ρ y ≤ δ x` (strictly `< δ x` if scaled by `1/2`). -/
lemma exists_continuous_radius {m : ℕ} {M : Type}
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) M] [IsManifold (𝓡 m) ∞ M]
    [SigmaCompactSpace M]
    (U : M → Set M) (hU_open : ∀ x, IsOpen (U x)) (hxU : ∀ x, x ∈ U x)
    (δ : M → ℝ) (hδpos : ∀ x, 0 < δ x) :
    ∃ ρ : M → ℝ, Continuous ρ ∧ (∀ y, 0 < ρ y) ∧
      ∀ y, ∃ x, y ∈ U x ∧ ρ y < δ x := by
  classical
  have hcov : (Set.univ : Set M) ⊆ ⋃ x : M, U x := fun x _ => mem_iUnion.mpr ⟨x, hxU x⟩
  obtain ⟨pU, hpU_sub⟩ := SmoothPartitionOfUnity.exists_isSubordinate (𝓡 m) isClosed_univ U hU_open hcov
  let ρ : M → ℝ := fun y => (1 / 2 : ℝ) * ∑ᶠ x : M, pU x y * δ x
  have hρ_cont : Continuous ρ := by
    rw [continuous_iff_continuousAt]
    intro y₀
    obtain ⟨N, hN_nhds, hN_fin⟩ := pU.locallyFinite y₀
    let S : Finset M := hN_fin.toFinset
    have hEq : ρ =ᶠ[nhds y₀] fun y => (1 / 2 : ℝ) * ∑ x ∈ S, pU x y * δ x := by
      filter_upwards [hN_nhds] with y hyN
      show (1 / 2 : ℝ) * ∑ᶠ x : M, pU x y * δ x = (1 / 2 : ℝ) * ∑ x ∈ S, pU x y * δ x
      congr 1
      refine finsum_eq_sum_of_support_subset _ ?_
      intro x hx
      rw [Function.mem_support] at hx
      have hpx : pU x y ≠ 0 := left_ne_zero_of_mul hx
      exact hN_fin.mem_toFinset.mpr ⟨y, hpx, hyN⟩
    have hcont_fin : Continuous (fun y => (1 / 2 : ℝ) * ∑ x ∈ S, pU x y * δ x) :=
      continuous_const.mul
        (continuous_finsetSum S fun x _ => (pU x).2.continuous.mul continuous_const)
    exact hcont_fin.continuousAt.congr hEq.symm
  refine ⟨ρ, hρ_cont, ?_, ?_⟩
  · intro y
    have hsum1 : ∑ᶠ x : M, pU x y = 1 := pU.sum_eq_one (mem_univ y)
    have hfin : (Function.support fun x => pU x y).Finite := by
      obtain ⟨N, hN_nhds, hN_fin⟩ := pU.locallyFinite y
      exact hN_fin.subset fun x hx => ⟨y, hx, mem_of_mem_nhds hN_nhds⟩
    let S : Finset M := hfin.toFinset
    have hS_ne : S.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have h0 : ∑ᶠ x : M, pU x y = 0 := by
        rw [finsum_eq_sum_of_support_subset (s := S) _ (fun x hx => hfin.mem_toFinset.mpr hx),
          hempty, Finset.sum_empty]
      linarith
    obtain ⟨x₀, hx₀S⟩ := hS_ne
    have hpx₀ : 0 < pU x₀ y :=
      lt_of_le_of_ne (pU.nonneg x₀ y) (Ne.symm (hfin.mem_toFinset.mp hx₀S))
    have hsum_eq : ∑ᶠ x : M, pU x y * δ x = ∑ x ∈ S, pU x y * δ x := by
      refine finsum_eq_sum_of_support_subset _ fun x hx => ?_
      exact hfin.mem_toFinset.mpr (left_ne_zero_of_mul hx)
    have hpos_sum : 0 < ∑ x ∈ S, pU x y * δ x := by
      have hle : pU x₀ y * δ x₀ ≤ ∑ x ∈ S, pU x y * δ x :=
        Finset.single_le_sum (fun x _ => mul_nonneg (pU.nonneg x y) (le_of_lt (hδpos x))) hx₀S
      exact lt_of_lt_of_le (mul_pos hpx₀ (hδpos x₀)) hle
    show 0 < (1 / 2 : ℝ) * ∑ᶠ x : M, pU x y * δ x
    rw [hsum_eq]
    linarith
  · intro y
    have hsum1 : ∑ᶠ x : M, pU x y = 1 := pU.sum_eq_one (mem_univ y)
    have hfin : (Function.support fun x => pU x y).Finite := by
      obtain ⟨N, hN_nhds, hN_fin⟩ := pU.locallyFinite y
      exact hN_fin.subset fun x hx => ⟨y, hx, mem_of_mem_nhds hN_nhds⟩
    let S : Finset M := hfin.toFinset
    have hS_ne : S.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have h0 : ∑ᶠ x : M, pU x y = 0 := by
        rw [finsum_eq_sum_of_support_subset (s := S) _ (fun x hx => hfin.mem_toFinset.mpr hx),
          hempty, Finset.sum_empty]
      linarith
    obtain ⟨xMax, hxMaxS, hxMax⟩ := Finset.exists_max_image S δ hS_ne
    have hpxMax : pU xMax y ≠ 0 := hfin.mem_toFinset.mp hxMaxS
    have hyU : y ∈ U xMax := hpU_sub xMax (subset_tsupport (pU xMax) hpxMax)
    have hsum1_S : ∑ x ∈ S, pU x y = 1 := by
      rw [← hsum1]
      exact (finsum_eq_sum_of_support_subset _ (fun x hx => hfin.mem_toFinset.mpr hx)).symm
    have hsum_eq : ∑ᶠ x : M, pU x y * δ x = ∑ x ∈ S, pU x y * δ x :=
      finsum_eq_sum_of_support_subset _ fun x hx => hfin.mem_toFinset.mpr (left_ne_zero_of_mul hx)
    have hle : ∑ x ∈ S, pU x y * δ x ≤ δ xMax := by
      calc ∑ x ∈ S, pU x y * δ x
          ≤ ∑ x ∈ S, pU x y * δ xMax :=
            Finset.sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (hxMax x hx) (pU.nonneg x y)
        _ = (∑ x ∈ S, pU x y) * δ xMax := (Finset.sum_mul _ _ _).symm
        _ = δ xMax := by rw [hsum1_S, one_mul]
    refine ⟨xMax, hyU, ?_⟩
    show (1 / 2 : ℝ) * ∑ᶠ x : M, pU x y * δ x < δ xMax
    rw [hsum_eq]
    linarith [hδpos xMax]

/-! ### Part 5: 1D smooth submersion with acyclic fibers ⇒ `Acyclic M` -/

/-- If `g : M → ℝ` is a smooth submersion on a Hausdorff second-countable smooth `m`-manifold `M`
whose every fiber `g ⁻¹' {t₀}` is `Acyclic`, then `M` is `Acyclic`. -/
theorem acyclic_of_submersion_real {m : ℕ} {M : Type}
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) M] [IsManifold (𝓡 m) ∞ M]
    (g : M → ℝ) (hg : ContMDiff (𝓡 m) 𝓘(ℝ, ℝ) ∞ g)
    (hsub : ∀ x, Function.Surjective (mfderiv (𝓡 m) 𝓘(ℝ, ℝ) g x))
    (hfib : ∀ t₀ : ℝ, Acyclic ({x : M // g x = t₀} : Type)) :
    Acyclic M := by
  classical
  have hsc : SigmaCompactSpace M := sigmaCompactSpace_of_manifold m M
  obtain ⟨V, hV_smooth, hdgV⟩ := @exists_lift_vectorField m M _ _ _ _ _ hsc g hg hsub
  have hV1 : ContMDiff (𝓡 m) (𝓡 m).tangent 1
      (fun x => (⟨x, V x⟩ : TangentBundle (𝓡 m) M)) :=
    hV_smooth.of_le (WithTop.coe_le_coe.mpr le_top)
  choose δloc Uloc ψloc hδloc hUloc hxUloc hψcont hψ0 hψic using
    fun x : M => local_manifold_flow_c0 V hV_smooth x
  obtain ⟨ρ, hρ_cont, hρ_pos, hρ_cov⟩ :=
    @exists_continuous_radius m M _ _ _ _ _ hsc Uloc hUloc hxUloc δloc hδloc
  choose pick hpickU hpickδ using hρ_cov
  let Φ : M → ℝ → M := fun y s => ψloc (pick y) s y
  have hΦ_0 : ∀ y : M, Φ y 0 = y := fun y => hψ0 (pick y) y (hpickU y)
  have hΦ_ic : ∀ y : M, IsMIntegralCurveOn (Φ y) V (Ioo (-ρ y) (ρ y)) := fun y =>
    (hψic (pick y) y (hpickU y)).mono
      (Ioo_subset_Ioo (neg_le_neg (le_of_lt (hpickδ y))) (le_of_lt (hpickδ y)))
  have hΦ_eq_loc : ∀ a y : M, y ∈ Uloc a → ∀ s : ℝ, |s| < ρ y → |s| < δloc a →
      Φ y s = ψloc a s y := by
    intro a y hy s hsρ hsδ
    let r : ℝ := min (ρ y) (δloc a)
    have hrpos : 0 < r := lt_min (hρ_pos y) (hδloc a)
    have hsr : s ∈ Ioo (-r) r := abs_lt.mp (lt_min hsρ hsδ)
    have hic1 : IsMIntegralCurveOn (Φ y) V (Ioo (-r) r) :=
      (hΦ_ic y).mono (Ioo_subset_Ioo (neg_le_neg (min_le_left _ _)) (min_le_left _ _))
    have hic2 : IsMIntegralCurveOn (fun t => ψloc a t y) V (Ioo (-r) r) :=
      (hψic a y hy).mono (Ioo_subset_Ioo (neg_le_neg (min_le_right _ _)) (min_le_right _ _))
    have h0 : Φ y 0 = ψloc a 0 y := by rw [hΦ_0 y, hψ0 a y hy]
    exact isMIntegralCurveOn_Ioo_eqOn_of_contMDiff_boundaryless
      ⟨neg_lt_zero.mpr hrpos, hrpos⟩ hV1 hic1 hic2 h0 hsr
  let Ω : Set (M × ℝ) := { p | |p.2| < ρ p.1 }
  have hΩ_open : IsOpen Ω :=
    isOpen_lt (continuous_abs.comp continuous_snd) (hρ_cont.comp continuous_fst)
  have hΦ_cont : ContinuousOn (fun p : M × ℝ => Φ p.1 p.2) Ω := by
    intro p hp
    let a := pick p.1
    have hmemU : p.1 ∈ Uloc a := hpickU p.1
    have hpδ : |p.2| < δloc a := lt_trans hp (hpickδ p.1)
    let N : Set (M × ℝ) := Ω ∩ (Uloc a ×ˢ Ioo (-(δloc a)) (δloc a))
    have hN_open : IsOpen N := hΩ_open.inter ((hUloc a).prod isOpen_Ioo)
    have hpN : p ∈ N := ⟨hp, hmemU, abs_lt.mp hpδ⟩
    have hψ_at : ContinuousAt (fun q : M × ℝ => ψloc a q.2 q.1) p := by
      have hswap : ContinuousOn (fun q : M × ℝ => (q.2, q.1))
          (Uloc a ×ˢ Ioo (-(δloc a)) (δloc a)) := continuousOn_snd.prodMk continuousOn_fst
      have hcomp := (hψcont a).comp hswap (fun q hq => ⟨hq.2, hq.1⟩)
      exact hcomp.continuousAt (((hUloc a).prod isOpen_Ioo).mem_nhds ⟨hmemU, abs_lt.mp hpδ⟩)
    refine (hψ_at.congr ?_).continuousWithinAt
    filter_upwards [hN_open.mem_nhds hpN] with q hq
    exact (hΦ_eq_loc a q.1 hq.2.1 q.2 hq.1 (abs_lt.mpr hq.2.2)).symm
  -- Along integral curves of `V`, `g(Φ y s) = g y + s`
  have hg_Φ : ∀ (y : M) (s : ℝ), |s| < ρ y → g (Φ y s) = g y + s := by
    intro y s hs
    let h : ℝ → ℝ := fun t => g (Φ y t) - t
    have hderiv : ∀ t ∈ Ioo (-ρ y) (ρ y), HasFDerivAt h (0 : ℝ →L[ℝ] ℝ) t := by
      intro t ht
      have hic_t := hΦ_ic y t ht
      have hmf_g : HasMFDerivAt (𝓡 m) 𝓘(ℝ, ℝ) g (Φ y t)
          (mfderiv (𝓡 m) 𝓘(ℝ, ℝ) g (Φ y t)) := (hg.mdifferentiable (by simp) _).hasMFDerivAt
      have hmf_φ := hic_t.hasMFDerivAt (isOpen_Ioo.mem_nhds ht)
      have hmf_comp := hmf_g.comp t hmf_φ
      rw [hasMFDerivAt_iff_hasFDerivAt] at hmf_comp
      have hmf_comp' : HasFDerivAt (fun u => g (Φ y u)) (ContinuousLinearMap.id ℝ ℝ) t := by
        refine Eq.mp ?_ hmf_comp
        congr 1
        apply ContinuousLinearMap.ext
        intro (r : ℝ)
        change (mfderiv (𝓡 m) 𝓘(ℝ, ℝ) g (Φ y t)) (r • V (Φ y t)) = r
        have h1 : (mfderiv (𝓡 m) 𝓘(ℝ, ℝ) g (Φ y t)) (r • V (Φ y t)) =
            r • (mfderiv (𝓡 m) 𝓘(ℝ, ℝ) g (Φ y t)) (V (Φ y t)) := map_smul _ r _
        rw [h1, hdgV (Φ y t)]
        exact mul_one r
      have hsub := hmf_comp'.sub (hasFDerivAt_id t)
      rw [sub_self] at hsub
      exact hsub
    have hconst : h s = h 0 := by
      apply (convex_Ioo (-ρ y) (ρ y)).is_const_of_fderivWithin_eq_zero
        (fun t ht => (hderiv t ht).differentiableAt.differentiableWithinAt)
        (fun t ht => by
          rw [fderivWithin_eq_fderiv (isOpen_Ioo.uniqueDiffWithinAt ht)
            (hderiv t ht).differentiableAt, (hderiv t ht).fderiv])
        (abs_lt.mp hs) ⟨neg_lt_zero.mpr (hρ_pos y), hρ_pos y⟩
    simp only [h, hΦ_0 y, sub_zero] at hconst
    linarith
  -- Inverse flow identity: if `|s| < ρ y` and `|s| < ρ (Φ y s)`, then `Φ (Φ y s) (-s) = y`
  have hΦ_inv : ∀ (y : M) (s : ℝ), |s| < ρ y → |s| < ρ (Φ y s) → Φ (Φ y s) (-s) = y := by
    intro y s hs1 hs2
    let a : ℝ := max (-ρ y) (s - ρ (Φ y s))
    let b : ℝ := min (ρ y) (s + ρ (Φ y s))
    have hs1' := abs_lt.mp hs1
    have hs2' := abs_lt.mp hs2
    have h0_ab : (0 : ℝ) ∈ Ioo a b :=
      ⟨max_lt (neg_lt_zero.mpr (hρ_pos y)) (by linarith),
       lt_min (hρ_pos y) (by linarith)⟩
    have hs_ab : s ∈ Ioo a b :=
      ⟨max_lt hs1'.1 (by linarith [hρ_pos (Φ y s)]),
       lt_min hs1'.2 (by linarith [hρ_pos (Φ y s)])⟩
    have hic1 : IsMIntegralCurveOn (Φ y) V (Ioo a b) :=
      (hΦ_ic y).mono (Ioo_subset_Ioo (le_max_left _ _) (min_le_left _ _))
    have hic2 : IsMIntegralCurveOn (fun u => Φ (Φ y s) (u - s)) V (Ioo a b) := by
      intro u hu
      have ha2 : s - ρ (Φ y s) ≤ a := le_max_right _ _
      have hb2 : b ≤ s + ρ (Φ y s) := min_le_right _ _
      have hu' : u - s ∈ Ioo (-ρ (Φ y s)) (ρ (Φ y s)) :=
        ⟨by linarith [hu.1], by linarith [hu.2]⟩
      have h1 := (hΦ_ic (Φ y s) (u - s) hu').hasMFDerivAt (isOpen_Ioo.mem_nhds hu')
      have hsub_der : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => t - s) u
          (ContinuousLinearMap.id ℝ ℝ) :=
        ((hasFDerivAt_id u).sub_const s).hasMFDerivAt
      have hcomp := h1.comp u hsub_der
      refine Eq.mp ?_ (hcomp.hasMFDerivWithinAt (s := Ioo a b))
      congr 1
    have hmatch : Φ y s = Φ (Φ y s) (s - s) := by rw [sub_self, hΦ_0]
    have heq := isMIntegralCurveOn_Ioo_eqOn_of_contMDiff_boundaryless hs_ab hV1 hic1 hic2 hmatch h0_ab
    simpa [hΦ_0 y] using heq.symm
  -- Second partition of unity: continuous positive `εM : M → ℝ` so `|s| < εM y → |s| < ρ y ∧ |s| < ρ (Φ y s)`
  have hex_η : ∀ x₀ : M, ∃ V₀ : Set M, IsOpen V₀ ∧ x₀ ∈ V₀ ∧
      ∃ η : ℝ, 0 < η ∧ ∀ y ∈ V₀, ∀ s : ℝ, |s| < η → |s| < ρ y ∧ |s| < ρ (Φ y s) := by
    intro x₀
    have hp0 : (x₀, (0 : ℝ)) ∈ Ω := by simp [Ω, hρ_pos x₀]
    have hcomp_at : ContinuousAt (fun p : M × ℝ => ρ (Φ p.1 p.2)) (x₀, 0) :=
      hρ_cont.continuousAt.comp (hΦ_cont.continuousAt (hΩ_open.mem_nhds hp0))
    have hval0 : ρ (Φ x₀ 0) = ρ x₀ := by rw [hΦ_0 x₀]
    let r₀ : ℝ := ρ x₀ / 2
    have hr₀pos : 0 < r₀ := half_pos (hρ_pos x₀)
    have hr₀lt : r₀ < ρ x₀ := half_lt_self (hρ_pos x₀)
    have hpre1 : { p : M × ℝ | r₀ < ρ p.1 } ∈ nhds (x₀, (0 : ℝ)) :=
      (isOpen_lt continuous_const (hρ_cont.comp continuous_fst)).mem_nhds hr₀lt
    have hpre2 : { p : M × ℝ | r₀ < ρ (Φ p.1 p.2) } ∈ nhds (x₀, (0 : ℝ)) :=
      hcomp_at.preimage_mem_nhds (isOpen_Ioi.mem_nhds (by rw [hval0]; exact hr₀lt))
    have hmem : Ω ∩ ({ p | r₀ < ρ p.1 } ∩ { p | r₀ < ρ (Φ p.1 p.2) }) ∈ nhds (x₀, (0 : ℝ)) :=
      Filter.inter_mem (hΩ_open.mem_nhds hp0) (Filter.inter_mem hpre1 hpre2)
    rw [nhds_prod_eq, Filter.mem_prod_iff] at hmem
    obtain ⟨s₁, hs₁, s₂, hs₂, hs_sub⟩ := hmem
    obtain ⟨V₀, hV₀_sub, hV₀_open, hx₀V₀⟩ := mem_nhds_iff.mp hs₁
    obtain ⟨η₁, hη₁pos, hη₁sub⟩ := Metric.mem_nhds_iff.mp hs₂
    let η : ℝ := min η₁ r₀
    refine ⟨V₀, hV₀_open, hx₀V₀, η, lt_min hη₁pos hr₀pos, fun y hy s hs => ?_⟩
    have hsη₁ : s ∈ s₂ := hη₁sub (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero]
      exact lt_of_lt_of_le hs (min_le_left _ _))
    have hsr₀ : |s| < r₀ := lt_of_lt_of_le hs (min_le_right _ _)
    have hp := hs_sub (mk_mem_prod (hV₀_sub hy) hsη₁)
    exact ⟨lt_trans hsr₀ hp.2.1, lt_trans hsr₀ hp.2.2⟩
  choose Vloc hVloc_open hxVloc ηloc hηloc_pos hηloc_prop using hex_η
  obtain ⟨εM, hεM_cont, hεM_pos, hεM_cov⟩ :=
    @exists_continuous_radius m M _ _ _ _ _ hsc Vloc hVloc_open hxVloc ηloc hηloc_pos
  have hεM_ok : ∀ (y : M) (s : ℝ), |s| < εM y → |s| < ρ y ∧ |s| < ρ (Φ y s) := by
    intro y s hs
    obtain ⟨x, hyV, hlt⟩ := hεM_cov y
    exact hηloc_prop x y hyV s (lt_trans hs hlt)
  -- Apply `acyclic_of_real_sep` to `g`
  apply acyclic_of_real_sep ⟨g, hg.continuous⟩
  intro t₀
  let F := {x : M // g x = t₀}
  let Ω₀ : Set M := { y : M | |t₀ - g y| < ρ y }
  have hΩ₀_open : IsOpen Ω₀ :=
    isOpen_lt (continuous_abs.comp (continuous_const.sub hg.continuous)) hρ_cont
  have hproj_cont : ContinuousOn (fun y : M => Φ y (t₀ - g y)) Ω₀ :=
    hΦ_cont.comp (continuousOn_id.prodMk (continuousOn_const.sub hg.continuous.continuousOn))
      (fun _ hy => hy)
  let W : Set M := { y : M | |t₀ - g y| < ρ y ∧ |g y - t₀| < εM (Φ y (t₀ - g y)) }
  have hW_open : IsOpen W := by
    have hcont_rhs : ContinuousOn (fun y : M => εM (Φ y (t₀ - g y))) Ω₀ :=
      hεM_cont.continuousOn.comp hproj_cont (fun _ _ => mem_univ _)
    have hcont_lhs : ContinuousOn (fun y : M => |g y - t₀|) Ω₀ :=
      (continuous_abs.comp (hg.continuous.sub continuous_const)).continuousOn
    have hopen_sub : IsOpen { y : Ω₀ | |g y.1 - t₀| < εM (Φ y.1 (t₀ - g y.1)) } :=
      isOpen_lt (continuousOn_iff_continuous_domRestrict.mp hcont_lhs)
        (continuousOn_iff_continuous_domRestrict.mp hcont_rhs)
    rw [isOpen_induced_iff] at hopen_sub
    obtain ⟨U', hU'_open, hU'_eq⟩ := hopen_sub
    have hWeq : W = Ω₀ ∩ U' := by
      ext y
      constructor
      · intro hy
        have hmem : (⟨y, hy.1⟩ : Ω₀) ∈ Subtype.val ⁻¹' U' := by rw [hU'_eq]; exact hy.2
        exact ⟨hy.1, hmem⟩
      · rintro ⟨hy0, hyU⟩
        have hmem : (⟨y, hy0⟩ : Ω₀) ∈ { z : Ω₀ | |g z.1 - t₀| < εM (Φ z.1 (t₀ - g z.1)) } := by
          rw [← hU'_eq]; exact hyU
        exact ⟨hy0, hmem⟩
    rw [hWeq]
    exact hΩ₀_open.inter hU'_open
  have hF_sub_W : (⟨g, hg.continuous⟩ : C(M, ℝ)) ⁻¹' {t₀} ⊆ W := by
    intro y hy
    change g y = t₀ at hy
    refine ⟨by simp [hy, hρ_pos y], ?_⟩
    simp [hy, hΦ_0 y, hεM_pos y]
  -- Explicit homeomorphism `W ≃ₜ {(x, s) : F × ℝ | |s| < εM x.1}`
  let Tube := { p : F × ℝ // |p.2| < εM p.1.1 }
  let eTube : W ≃ₜ Tube :=
    { toFun := fun y =>
        ⟨(⟨Φ y.1 (t₀ - g y.1), by
            rw [hg_Φ y.1 (t₀ - g y.1) y.2.1]; ring⟩, g y.1 - t₀), y.2.2⟩
      invFun := fun p =>
        ⟨Φ p.1.1.1 p.1.2, by
          have hok := hεM_ok p.1.1.1 p.1.2 p.2
          have hgval : g (Φ p.1.1.1 p.1.2) = t₀ + p.1.2 := by
            rw [hg_Φ p.1.1.1 p.1.2 hok.1, p.1.1.2]
          have htsub : t₀ - g (Φ p.1.1.1 p.1.2) = -p.1.2 := by linarith
          have hgsub : g (Φ p.1.1.1 p.1.2) - t₀ = p.1.2 := by linarith
          refine ⟨by rw [htsub, abs_neg]; exact hok.2, ?_⟩
          rw [htsub, hgsub, hΦ_inv p.1.1.1 p.1.2 hok.1 hok.2]
          exact p.2⟩
      left_inv := fun y => by
        apply Subtype.ext
        have hok := hεM_ok (Φ y.1 (t₀ - g y.1)) (g y.1 - t₀) y.2.2
        have hneg : -(t₀ - g y.1) = g y.1 - t₀ := by ring
        have h1 : |t₀ - g y.1| < ρ (Φ y.1 (t₀ - g y.1)) := by
          rw [abs_sub_comm]; exact hok.1
        have hinv := hΦ_inv y.1 (t₀ - g y.1) y.2.1 h1
        simpa [hneg] using hinv
      right_inv := fun p => by
        apply Subtype.ext
        have hok := hεM_ok p.1.1.1 p.1.2 p.2
        have hgval : g (Φ p.1.1.1 p.1.2) = t₀ + p.1.2 := by
          rw [hg_Φ p.1.1.1 p.1.2 hok.1, p.1.1.2]
        have htsub : t₀ - g (Φ p.1.1.1 p.1.2) = -p.1.2 := by linarith
        apply Prod.ext
        · apply Subtype.ext
          change Φ (Φ p.1.1.1 p.1.2) (t₀ - g (Φ p.1.1.1 p.1.2)) = p.1.1.1
          rw [htsub]
          exact hΦ_inv p.1.1.1 p.1.2 hok.1 hok.2
        · change g (Φ p.1.1.1 p.1.2) - t₀ = p.1.2
          linarith
      continuous_toFun := by
        refine Continuous.subtype_mk ?_ _
        have hW_sub_Ω₀ : ∀ y : W, y.1 ∈ Ω₀ := fun y => y.2.1
        have h1 : Continuous (fun y : W => Φ y.1 (t₀ - g y.1)) :=
          hproj_cont.comp_continuous continuous_subtype_val hW_sub_Ω₀
        exact (h1.subtype_mk _).prodMk ((hg.continuous.comp continuous_subtype_val).sub continuous_const)
      continuous_invFun := by
        refine Continuous.subtype_mk ?_ _
        refine hΦ_cont.comp_continuous
          ((continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).prodMk
            (continuous_snd.comp continuous_subtype_val)) fun p => ?_
        exact (hεM_ok p.1.1.1 p.1.2 p.2).1 }
  -- Helper: any fiberwise nonempty open interval `(a x, b x)` inside `(-εM x, εM x)` is homotopy equiv to `F`
  have hinterval_ac : ∀ (lo hi : F → ℝ) (hlo_cont : Continuous lo) (hhi_cont : Continuous hi)
      (hlo_lt : ∀ x : F, lo x < hi x) (hlo_ge : ∀ x : F, -εM x.1 ≤ lo x)
      (hhi_le : ∀ x : F, hi x ≤ εM x.1)
      (S : Set M) (hS_eq : S = { y : M | ∃ hy : y ∈ W, lo (eTube ⟨y, hy⟩).1.1 < (eTube ⟨y, hy⟩).1.2 ∧
        (eTube ⟨y, hy⟩).1.2 < hi (eTube ⟨y, hy⟩).1.1 }),
      Acyclic S := by
    intro lo hi hlo_cont hhi_cont hlo_lt hlo_ge hhi_le S hS_eq
    let SubTube := { p : F × ℝ // lo p.1 < p.2 ∧ p.2 < hi p.1 }
    let eS : S ≃ₜ SubTube :=
      { toFun := fun y =>
          have hy := (Set.ext_iff.mp hS_eq y.1).mp y.2
          ⟨(eTube ⟨y.1, hy.1⟩).1, hy.2⟩
        invFun := fun p =>
          have hp_tube : |p.1.2| < εM p.1.1.1 :=
            abs_lt.mpr ⟨lt_of_le_of_lt (hlo_ge p.1.1) p.2.1, lt_of_lt_of_le p.2.2 (hhi_le p.1.1)⟩
          ⟨(eTube.symm ⟨p.1, hp_tube⟩).1, by
            rw [hS_eq]
            refine ⟨(eTube.symm ⟨p.1, hp_tube⟩).2, ?_⟩
            have hri : eTube (eTube.symm ⟨p.1, hp_tube⟩) = ⟨p.1, hp_tube⟩ := eTube.right_inv _
            simpa [hri] using p.2⟩
        left_inv := fun y => by
          apply Subtype.ext
          dsimp only
          have hy := (Set.ext_iff.mp hS_eq y.1).mp y.2
          exact congrArg (Subtype.val : W → M) (eTube.left_inv ⟨y.1, hy.1⟩)
        right_inv := fun p => by
          apply Subtype.ext
          dsimp only
          have hp_tube : |p.1.2| < εM p.1.1.1 :=
            abs_lt.mpr ⟨lt_of_le_of_lt (hlo_ge p.1.1) p.2.1, lt_of_lt_of_le p.2.2 (hhi_le p.1.1)⟩
          exact congrArg (Subtype.val : Tube → F × ℝ) (eTube.right_inv ⟨p.1, hp_tube⟩)
        continuous_toFun := by
          refine Continuous.subtype_mk ?_ _
          have hincl : Continuous (fun y : S =>
              (⟨y.1, ((Set.ext_iff.mp hS_eq y.1).mp y.2).1⟩ : W)) :=
            continuous_subtype_val.subtype_mk _
          exact continuous_subtype_val.comp (eTube.continuous.comp hincl)
        continuous_invFun := by
          refine Continuous.subtype_mk ?_ _
          have htoTube : Continuous (fun p : SubTube =>
              (⟨p.1, abs_lt.mpr ⟨lt_of_le_of_lt (hlo_ge p.1.1) p.2.1,
                lt_of_lt_of_le p.2.2 (hhi_le p.1.1)⟩⟩ : Tube)) :=
            continuous_subtype_val.subtype_mk _
          exact continuous_subtype_val.comp (eTube.symm.continuous.comp htoTube) }
    have hSub_ac : Acyclic SubTube := by
      let proj : C(SubTube, F) := ⟨fun p => p.1.1, continuous_fst.comp continuous_subtype_val⟩
      let sect : C(F, SubTube) :=
        ⟨fun x => ⟨(x, (lo x + hi x) / 2),
          ⟨by linarith [hlo_lt x], by linarith [hlo_lt x]⟩⟩,
         (continuous_id.prodMk ((hlo_cont.add hhi_cont).div_const 2)).subtype_mk _⟩
      have hps : proj.comp sect = ContinuousMap.id F := by ext x; rfl
      let H : ContinuousMap.Homotopy (sect.comp proj) (ContinuousMap.id SubTube) :=
        { toFun := fun q =>
            let t : ℝ := q.1.1
            let x : F := q.2.1.1
            let s : ℝ := q.2.1.2
            let m : ℝ := (lo x + hi x) / 2
            ⟨(x, (1 - t) * m + t * s), by
              dsimp only
              have ht0 : 0 ≤ t := q.1.2.1
              have ht1 : t ≤ 1 := q.1.2.2
              have hm_lo : lo x < m := by show lo x < (lo x + hi x) / 2; linarith [hlo_lt x]
              have hm_hi : m < hi x := by show (lo x + hi x) / 2 < hi x; linarith [hlo_lt x]
              have hs_lo : lo x < s := q.2.2.1
              have hs_hi : s < hi x := q.2.2.2
              constructor
              · rcases eq_or_lt_of_le ht0 with ht0' | ht0'
                · rw [← ht0']; linarith
                · nlinarith [mul_nonneg (sub_nonneg.mpr ht1) (le_of_lt (sub_pos.mpr hm_lo)),
                    mul_pos ht0' (sub_pos.mpr hs_lo)]
              · rcases eq_or_lt_of_le ht0 with ht0' | ht0'
                · rw [← ht0']; linarith
                · nlinarith [mul_nonneg (sub_nonneg.mpr ht1) (le_of_lt (sub_pos.mpr hm_hi)),
                    mul_pos ht0' (sub_pos.mpr hs_hi)]⟩
          continuous_toFun := by
            refine Continuous.subtype_mk ?_ _
            have htx : Continuous (fun q : unitInterval × SubTube => q.2.1.1) :=
              continuous_fst.comp (continuous_subtype_val.comp continuous_snd)
            have hts : Continuous (fun q : unitInterval × SubTube => q.2.1.2) :=
              continuous_snd.comp (continuous_subtype_val.comp continuous_snd)
            have htt : Continuous (fun q : unitInterval × SubTube => (q.1 : ℝ)) :=
              continuous_subtype_val.comp continuous_fst
            have htm : Continuous (fun q : unitInterval × SubTube => (lo q.2.1.1 + hi q.2.1.1) / 2) :=
              ((hlo_cont.comp htx).add (hhi_cont.comp htx)).div_const 2
            exact htx.prodMk (((continuous_const.sub htt).mul htm).add (htt.mul hts))
          map_zero_left := fun p => by apply Subtype.ext; simp [sect, proj]
          map_one_left := fun p => by apply Subtype.ext; simp }
      refine acyclic_of_homotopyEquiv proj sect H ?_ (hfib t₀)
      rw [hps]
      exact ContinuousMap.Homotopy.refl _
    have hlr : (⟨eS.symm, eS.symm.continuous⟩ : C(SubTube, S)).comp ⟨eS, eS.continuous⟩ =
        ContinuousMap.id S := by
      apply ContinuousMap.ext; intro y; exact eS.left_inv y
    have hrl : (⟨eS, eS.continuous⟩ : C(S, SubTube)).comp ⟨eS.symm, eS.symm.continuous⟩ =
        ContinuousMap.id SubTube := by
      apply ContinuousMap.ext; intro p; exact eS.right_inv p
    exact acyclic_of_homotopyEquiv ⟨eS, eS.continuous⟩ ⟨eS.symm, eS.symm.continuous⟩
      (by rw [hlr]; exact ContinuousMap.Homotopy.refl _)
      (by rw [hrl]; exact ContinuousMap.Homotopy.refl _) hSub_ac
  refine ⟨W, hW_open, hF_sub_W, ?_, ?_, ?_⟩
  · -- `W` is `Acyclic`
    exact hinterval_ac (fun x => -εM x.1) (fun x => εM x.1)
      (hεM_cont.comp continuous_subtype_val).neg (hεM_cont.comp continuous_subtype_val)
      (fun x => by linarith [hεM_pos x.1]) (fun _ => le_rfl) (fun _ => le_rfl) W (by
        ext y
        constructor
        · intro hy
          refine ⟨hy, ?_⟩
          exact abs_lt.mp (eTube ⟨y, hy⟩).2
        · rintro ⟨hy, _⟩; exact hy)
  · -- `g ⁻¹' Iio t₀ ∩ W` is `Acyclic`
    exact hinterval_ac (fun x => -εM x.1) (fun _ => 0)
      (hεM_cont.comp continuous_subtype_val).neg continuous_const
      (fun x => by linarith [hεM_pos x.1]) (fun _ => le_rfl) (fun x => le_of_lt (hεM_pos x.1))
      ((⟨g, hg.continuous⟩ : C(M, ℝ)) ⁻¹' Iio t₀ ∩ W) (by
        ext y
        constructor
        · rintro ⟨hgy, hyW⟩
          refine ⟨hyW, (abs_lt.mp (eTube ⟨y, hyW⟩).2).1, ?_⟩
          change g y - t₀ < 0
          change g y < t₀ at hgy
          linarith
        · rintro ⟨hyW, _, hlt⟩
          change g y - t₀ < 0 at hlt
          exact ⟨by show g y < t₀; linarith, hyW⟩)
  · -- `g ⁻¹' Ioi t₀ ∩ W` is `Acyclic`
    exact hinterval_ac (fun _ => 0) (fun x => εM x.1)
      continuous_const (hεM_cont.comp continuous_subtype_val)
      (fun x => hεM_pos x.1) (fun x => by linarith [hεM_pos x.1]) (fun _ => le_rfl)
      ((⟨g, hg.continuous⟩ : C(M, ℝ)) ⁻¹' Ioi t₀ ∩ W) (by
        ext y
        constructor
        · rintro ⟨hgy, hyW⟩
          refine ⟨hyW, ?_, (abs_lt.mp (eTube ⟨y, hyW⟩).2).2⟩
          change 0 < g y - t₀
          change t₀ < g y at hgy
          linarith
        · rintro ⟨hyW, hgt, _⟩
          change 0 < g y - t₀ at hgt
          exact ⟨by show t₀ < g y; linarith, hyW⟩)

end MO416713.SubmersionFlow
end


/-!
# Codimension-1 Fiber Manifold and Submersion Restriction for `mo-416713`

Given a surjective smooth submersion `f : M → EuclideanSpace ℝ (Fin (n + 1))` on a Hausdorff
second-countable smooth `(m' + 1)`-manifold `M`, let `g x := f x (Fin.last n)` and fix `t₀ : ℝ`.
This file constructs:
1. A smooth `m'`-manifold structure (`ChartedSpace (EuclideanSpace ℝ (Fin m'))` and
   `IsManifold (𝓡 m') ∞`) on the level set `F := {x : M // g x = t₀}` via coordinate-dropping
   submersion charts and `ContDiffAt.toOpenPartialHomeomorph` / `ContDiffAt.to_localInverse`.
2. Proof that `f' : F → EuclideanSpace ℝ (Fin n)` (`fun p => WithLp.toLp 2 (fun i => f p.1 i.castSucc)`)
   is a surjective smooth submersion.
-/

noncomputable section

open Set Topology Filter
open scoped Manifold ContDiff

namespace MO416713.FiberManifold

/-! ### Explicit coordinate-dropping linear equivalence -/

/-- Drop coordinate `i₀` from `EuclideanSpace ℝ (Fin (m' + 1))`. -/
def dropCoord {m' : ℕ} (i₀ : Fin (m' + 1)) :
    EuclideanSpace ℝ (Fin (m' + 1)) →L[ℝ] EuclideanSpace ℝ (Fin m') :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => WithLp.toLp 2 (fun j : Fin m' => v (i₀.succAbove j))
      map_add' := fun u v => by ext j; rfl
      map_smul' := fun c v => by ext j; rfl }

/-- Embed `EuclideanSpace ℝ (Fin m')` into `EuclideanSpace ℝ (Fin (m' + 1))` with `0` at `i₀`. -/
def embedCoord {m' : ℕ} (i₀ : Fin (m' + 1)) :
    EuclideanSpace ℝ (Fin m') →L[ℝ] EuclideanSpace ℝ (Fin (m' + 1)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w => ∑ j : Fin m', w j • EuclideanSpace.single (i₀.succAbove j) (1 : ℝ)
      map_add' := fun u v => by simp only [← Finset.sum_add_distrib, PiLp.add_apply, add_smul]
      map_smul' := fun c w => by
        simp only [Finset.smul_sum, RingHom.id_apply, PiLp.smul_apply, smul_eq_mul, smul_smul] }

lemma dropCoord_apply {m' : ℕ} (i₀ : Fin (m' + 1)) (v : EuclideanSpace ℝ (Fin (m' + 1))) (j : Fin m') :
    dropCoord i₀ v j = v (i₀.succAbove j) := rfl

lemma embedCoord_apply_succAbove {m' : ℕ} (i₀ : Fin (m' + 1)) (w : EuclideanSpace ℝ (Fin m'))
    (j : Fin m') :
    embedCoord i₀ w (i₀.succAbove j) = w j := by
  change (∑ r : Fin m', w r • EuclideanSpace.single (i₀.succAbove r) (1 : ℝ)) (i₀.succAbove j) = w j
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  have hterm : ∀ r : Fin m',
      (w r • EuclideanSpace.single (i₀.succAbove r) (1 : ℝ)) (i₀.succAbove j) =
        if r = j then w j else 0 := by
    intro r
    simp only [PiLp.smul_apply, smul_eq_mul, PiLp.single_apply]
    by_cases hr : r = j
    · subst hr; simp
    · have hne : i₀.succAbove j ≠ i₀.succAbove r := fun h => hr (Fin.succAbove_right_injective h.symm)
      simp [hr, hne]
  simp [hterm]

lemma embedCoord_apply_self {m' : ℕ} (i₀ : Fin (m' + 1)) (w : EuclideanSpace ℝ (Fin m')) :
    embedCoord i₀ w i₀ = 0 := by
  change (∑ r : Fin m', w r • EuclideanSpace.single (i₀.succAbove r) (1 : ℝ)) i₀ = 0
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  refine Finset.sum_eq_zero fun r _ => ?_
  have hne : i₀ ≠ i₀.succAbove r := (Fin.succAbove_ne i₀ r).symm
  simp [PiLp.smul_apply, hne]

lemma dropCoord_embedCoord {m' : ℕ} (i₀ : Fin (m' + 1)) (w : EuclideanSpace ℝ (Fin m')) :
    dropCoord i₀ (embedCoord i₀ w) = w := by
  ext j
  rw [dropCoord_apply, embedCoord_apply_succAbove]

lemma dropCoord_single_self {m' : ℕ} (i₀ : Fin (m' + 1)) :
    dropCoord i₀ (EuclideanSpace.single i₀ (1 : ℝ)) = 0 := by
  ext j
  rw [dropCoord_apply]
  have hne : i₀.succAbove j ≠ i₀ := Fin.succAbove_ne i₀ j
  simp [hne]

lemma eq_embedCoord_add_single {m' : ℕ} (i₀ : Fin (m' + 1)) (v : EuclideanSpace ℝ (Fin (m' + 1))) :
    v = embedCoord i₀ (dropCoord i₀ v) + v i₀ • EuclideanSpace.single i₀ (1 : ℝ) := by
  ext k
  by_cases hk : k = i₀
  · subst hk
    simp [embedCoord_apply_self]
  · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hk
    simp [embedCoord_apply_succAbove, dropCoord_apply, Fin.succAbove_ne i₀ j]

/-- Given `L : ℝ^{m'+1} →L ℝ` with `L (e_{i₀}) ≠ 0`, `v ↦ (dropCoord i₀ v, L v)` is a `CLE`. -/
def splitCLE {m' : ℕ} (i₀ : Fin (m' + 1)) (L : EuclideanSpace ℝ (Fin (m' + 1)) →L[ℝ] ℝ)
    (hne : L (EuclideanSpace.single i₀ (1 : ℝ)) ≠ 0) :
    EuclideanSpace ℝ (Fin (m' + 1)) ≃L[ℝ] EuclideanSpace ℝ (Fin m') × ℝ :=
  let a : ℝ := L (EuclideanSpace.single i₀ (1 : ℝ))
  let fwd : EuclideanSpace ℝ (Fin (m' + 1)) →L[ℝ] EuclideanSpace ℝ (Fin m') × ℝ :=
    (dropCoord i₀).prod L
  let inv : EuclideanSpace ℝ (Fin m') × ℝ →L[ℝ] EuclideanSpace ℝ (Fin (m' + 1)) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun p => embedCoord i₀ p.1 +
            (a⁻¹ * (p.2 - L (embedCoord i₀ p.1))) • EuclideanSpace.single i₀ (1 : ℝ)
        map_add' := fun p q => by
          simp only [Prod.fst_add, Prod.snd_add, map_add]
          rw [show a⁻¹ * (p.2 + q.2 - (L (embedCoord i₀ p.1) + L (embedCoord i₀ q.1))) =
              a⁻¹ * (p.2 - L (embedCoord i₀ p.1)) + a⁻¹ * (q.2 - L (embedCoord i₀ q.1)) by ring]
          rw [add_smul]
          abel
        map_smul' := fun c p => by
          simp only [Prod.smul_fst, Prod.smul_snd, map_smul, RingHom.id_apply, smul_eq_mul, smul_add,
            smul_smul]
          congr 2
          ring }
  ContinuousLinearEquiv.equivOfInverse fwd inv
    (fun v => by
      change embedCoord i₀ (dropCoord i₀ v) +
          (a⁻¹ * (L v - L (embedCoord i₀ (dropCoord i₀ v)))) • EuclideanSpace.single i₀ (1 : ℝ) = v
      have hdecomp := eq_embedCoord_add_single i₀ v
      have hLv : L v = L (embedCoord i₀ (dropCoord i₀ v)) + v i₀ * a := by
        conv_lhs => rw [hdecomp]
        rw [map_add, map_smul, smul_eq_mul]
      have hcoeff : a⁻¹ * (L v - L (embedCoord i₀ (dropCoord i₀ v))) = v i₀ := by
        have ha : a ≠ 0 := hne
        rw [hLv, add_sub_cancel_left, mul_comm (v i₀) a, inv_mul_cancel_left₀ ha]
      rw [hcoeff]
      exact hdecomp.symm)
    (fun p => by
      apply Prod.ext
      · change dropCoord i₀ (embedCoord i₀ p.1 +
            (a⁻¹ * (p.2 - L (embedCoord i₀ p.1))) • EuclideanSpace.single i₀ (1 : ℝ)) = p.1
        rw [map_add, map_smul, dropCoord_embedCoord, dropCoord_single_self, smul_zero, add_zero]
      · change L (embedCoord i₀ p.1 +
            (a⁻¹ * (p.2 - L (embedCoord i₀ p.1))) • EuclideanSpace.single i₀ (1 : ℝ)) = p.2
        rw [map_add, map_smul, smul_eq_mul]
        show L (embedCoord i₀ p.1) + a⁻¹ * (p.2 - L (embedCoord i₀ p.1)) * a = p.2
        have ha : a ≠ 0 := hne
        rw [mul_comm (a⁻¹), mul_assoc, inv_mul_cancel₀ ha, mul_one, add_sub_cancel])

lemma exists_single_ne_zero {m' : ℕ} (L : EuclideanSpace ℝ (Fin (m' + 1)) →L[ℝ] ℝ)
    (hsurj : Function.Surjective L) :
    ∃ i₀ : Fin (m' + 1), L (EuclideanSpace.single i₀ (1 : ℝ)) ≠ 0 := by
  by_contra hall
  push Not at hall
  obtain ⟨v, hv⟩ := hsurj (1 : ℝ)
  have hv_sum : v = ∑ i : Fin (m' + 1), v i • EuclideanSpace.single i (1 : ℝ) := by
    ext k
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    simp [PiLp.smul_apply]
  have hL0 : L v = 0 := by
    rw [hv_sum, map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [map_smul, hall i, smul_zero]
  linarith

/-! ### Local submersion chart data around a point of a codimension-1 fiber -/

/-- Local chart package for `F = {x : M // g x = t₀}` around a point `p : F`. -/
structure FiberChartData {m' : ℕ} {M : Type}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin (m' + 1))) M]
    (g : M → ℝ) (t₀ : ℝ) (p : {x : M // g x = t₀}) where
  idx : Fin (m' + 1)
  r : ℝ
  hr : 0 < r
  δ : ℝ
  hδ : 0 < δ
  e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin (m' + 1))) (EuclideanSpace ℝ (Fin m') × ℝ)
  hp_e : chartAt (EuclideanSpace ℝ (Fin (m' + 1))) p.1 p.1 ∈ e.source
  he_coe : ∀ u, e u = (dropCoord idx u, g ((chartAt (EuclideanSpace ℝ (Fin (m' + 1))) p.1).symm u))
  hbox_tgt : Metric.ball (dropCoord idx (chartAt (EuclideanSpace ℝ (Fin (m' + 1))) p.1 p.1)) r ×ˢ
      Ioo (t₀ - δ) (t₀ + δ) ⊆ e.target
  hbox_src : ∀ q ∈ Metric.ball (dropCoord idx (chartAt (EuclideanSpace ℝ (Fin (m' + 1))) p.1 p.1)) r ×ˢ
      Ioo (t₀ - δ) (t₀ + δ), e.symm q ∈ (chartAt (EuclideanSpace ℝ (Fin (m' + 1))) p.1).target
  he_symm_cd : ContDiffOn ℝ ∞ e.symm
      (Metric.ball (dropCoord idx (chartAt (EuclideanSpace ℝ (Fin (m' + 1))) p.1 p.1)) r ×ˢ
        Ioo (t₀ - δ) (t₀ + δ))
  hL_ne : fderiv ℝ (g ∘ (chartAt (EuclideanSpace ℝ (Fin (m' + 1))) p.1).symm)
      (chartAt (EuclideanSpace ℝ (Fin (m' + 1))) p.1 p.1) (EuclideanSpace.single idx (1 : ℝ)) ≠ 0

lemma exists_fiberChartData {m' : ℕ} {M : Type}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin (m' + 1))) M]
    [IsManifold (𝓡 (m' + 1)) ∞ M]
    (g : M → ℝ) (hg : ContMDiff (𝓡 (m' + 1)) 𝓘(ℝ, ℝ) ∞ g)
    (hsub : ∀ x, Function.Surjective (mfderiv (𝓡 (m' + 1)) 𝓘(ℝ, ℝ) g x))
    (t₀ : ℝ) (p : {x : M // g x = t₀}) :
    Nonempty (FiberChartData (m' := m') g t₀ p) := by
  let c := chartAt (EuclideanSpace ℝ (Fin (m' + 1))) p.1
  let u₀ := c p.1
  have hp_src : p.1 ∈ c.source := mem_chart_source _ p.1
  have hu₀_tgt : u₀ ∈ c.target := c.map_source hp_src
  let g_loc : EuclideanSpace ℝ (Fin (m' + 1)) → ℝ := g ∘ c.symm
  have hg_loc_cd : ContDiffOn ℝ ∞ g_loc c.target :=
    contMDiffOn_iff_contDiffOn.mp (hg.comp_contMDiffOn contMDiffOn_chart_symm)
  have hfg_loc_cd : ContDiffOn ℝ ∞ (fderiv ℝ g_loc) c.target :=
    hg_loc_cd.fderiv_of_isOpen c.open_target (by simp)
  -- `fderiv ℝ g_loc u₀` is surjective
  have hL_surj : Function.Surjective (fderiv ℝ g_loc u₀) := by
    intro y
    obtain ⟨w, hw⟩ := hsub p.1 y
    refine ⟨mfderiv (𝓡 (m' + 1)) (𝓡 (m' + 1)) c p.1 w, ?_⟩
    have hmd_c : MDifferentiableAt (𝓡 (m' + 1)) (𝓡 (m' + 1)) c p.1 :=
      (contMDiffOn_chart (I := 𝓡 (m' + 1)) (x := p.1) (n := ∞)).mdifferentiableOn (by simp)
        |>.mdifferentiableAt (c.open_source.mem_nhds hp_src)
    have hmd_gloc : MDifferentiableAt (𝓡 (m' + 1)) 𝓘(ℝ, ℝ) g_loc u₀ :=
      (hg.comp_contMDiffOn contMDiffOn_chart_symm).contMDiffAt (c.open_target.mem_nhds hu₀_tgt)
        |>.mdifferentiableAt (by simp)
    have hcomp := hmd_gloc.hasMFDerivAt.comp p.1 hmd_c.hasMFDerivAt
    have hev : (g_loc ∘ c) =ᶠ[nhds p.1] g := by
      filter_upwards [c.open_source.mem_nhds hp_src] with z hz
      simp [g_loc, c.left_inv hz]
    have hmf_eq : mfderiv (𝓡 (m' + 1)) 𝓘(ℝ, ℝ) g p.1 =
        (mfderiv (𝓡 (m' + 1)) 𝓘(ℝ, ℝ) g_loc u₀).comp (mfderiv (𝓡 (m' + 1)) (𝓡 (m' + 1)) c p.1) :=
      (hcomp.congr_of_eventuallyEq hev.symm).mfderiv
    have hfeq : mfderiv (𝓡 (m' + 1)) 𝓘(ℝ, ℝ) g_loc u₀ = fderiv ℝ g_loc u₀ := mfderiv_eq_fderiv
    have h1 := congrArg (fun L => L w) hmf_eq
    rw [hw] at h1
    change y = (mfderiv (𝓡 (m' + 1)) 𝓘(ℝ, ℝ) g_loc u₀) (mfderiv (𝓡 (m' + 1)) (𝓡 (m' + 1)) c p.1 w) at h1
    rw [hfeq] at h1
    exact h1.symm
  obtain ⟨i₀, hi₀⟩ := exists_single_ne_zero (fderiv ℝ g_loc u₀) hL_surj
  let Ψ : EuclideanSpace ℝ (Fin (m' + 1)) → EuclideanSpace ℝ (Fin m') × ℝ :=
    fun u => (dropCoord i₀ u, g_loc u)
  have hΨ_cd_on : ContDiffOn ℝ ∞ Ψ c.target :=
    (dropCoord i₀).contDiff.contDiffOn.prodMk hg_loc_cd
  have hΨ_der : ∀ u ∈ c.target, HasFDerivAt Ψ ((dropCoord i₀).prod (fderiv ℝ g_loc u)) u := by
    intro u hu
    have hgd : HasFDerivAt g_loc (fderiv ℝ g_loc u) u :=
      ((hg_loc_cd.contDiffAt (c.open_target.mem_nhds hu)).differentiableAt (by simp)).hasFDerivAt
    exact (dropCoord i₀).hasFDerivAt.prodMk hgd
  let A₀ := splitCLE i₀ (fderiv ℝ g_loc u₀) hi₀
  have hΨ_cd0 : ContDiffAt ℝ ∞ Ψ u₀ := hΨ_cd_on.contDiffAt (c.open_target.mem_nhds hu₀_tgt)
  have hΨ_der0 : HasFDerivAt Ψ (A₀ : EuclideanSpace ℝ (Fin (m' + 1)) →L[ℝ] _) u₀ := hΨ_der u₀ hu₀_tgt
  let e := hΨ_cd0.toOpenPartialHomeomorph Ψ hΨ_der0 (by simp)
  have hu₀_esrc : u₀ ∈ e.source := hΨ_cd0.mem_toOpenPartialHomeomorph_source hΨ_der0 (by simp)
  have he_coe : ∀ u, e u = Ψ u := fun u => congrFun (hΨ_cd0.toOpenPartialHomeomorph_coe hΨ_der0 (by simp)) u
  have hΨ_u₀ : Ψ u₀ = (dropCoord i₀ u₀, t₀) := by
    show (dropCoord i₀ u₀, g_loc u₀) = (dropCoord i₀ u₀, t₀)
    congr 1
    show g (c.symm (c p.1)) = t₀
    rw [c.left_inv hp_src, p.2]
  -- Open set `V ⊆ c.target ∩ e.source` where `fderiv g_loc u (e_{i₀}) ≠ 0`
  let V : Set (EuclideanSpace ℝ (Fin (m' + 1))) :=
    (c.target ∩ e.source) ∩ { u | fderiv ℝ g_loc u (EuclideanSpace.single i₀ (1 : ℝ)) ≠ 0 }
  have hV_open : IsOpen V := by
    have hcont : ContinuousOn (fun u => fderiv ℝ g_loc u (EuclideanSpace.single i₀ (1 : ℝ))) c.target :=
      (hfg_loc_cd.clm_apply contDiffOn_const).continuousOn
    have hopen1 : IsOpen (c.target ∩ { u | fderiv ℝ g_loc u (EuclideanSpace.single i₀ (1 : ℝ)) ≠ 0 }) :=
      hcont.isOpen_inter_preimage c.open_target isOpen_ne
    have hVeq : V = (c.target ∩ { u | fderiv ℝ g_loc u (EuclideanSpace.single i₀ (1 : ℝ)) ≠ 0 }) ∩ e.source := by
      ext u; simp only [V, mem_inter_iff]; tauto
    rw [hVeq]
    exact hopen1.inter e.open_source
  have hu₀_V : u₀ ∈ V := ⟨⟨hu₀_tgt, hu₀_esrc⟩, hi₀⟩
  let Q : Set (EuclideanSpace ℝ (Fin m') × ℝ) := e.target ∩ e.symm ⁻¹' V
  have hQ_open : IsOpen Q := e.continuousOn_symm.isOpen_inter_preimage e.open_target hV_open
  have hq₀_Q : (dropCoord i₀ u₀, t₀) ∈ Q := by
    have h1 : Ψ u₀ ∈ e.target := by rw [← he_coe u₀]; exact e.map_source hu₀_esrc
    rw [hΨ_u₀] at h1
    refine ⟨h1, ?_⟩
    show e.symm (dropCoord i₀ u₀, t₀) ∈ V
    rw [← hΨ_u₀, ← he_coe u₀, e.left_inv hu₀_esrc]
    exact hu₀_V
  obtain ⟨ε, hεpos, hεsub⟩ := Metric.isOpen_iff.mp hQ_open (dropCoord i₀ u₀, t₀) hq₀_Q
  have hbox_Q : Metric.ball (dropCoord i₀ u₀) ε ×ˢ Ioo (t₀ - ε) (t₀ + ε) ⊆ Q := by
    intro q hq
    apply hεsub
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    refine ⟨hq.1, ?_⟩
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [hq.2.1], by linarith [hq.2.2]⟩
  have he_symm_cd : ContDiffOn ℝ ∞ e.symm (Metric.ball (dropCoord i₀ u₀) ε ×ˢ Ioo (t₀ - ε) (t₀ + ε)) := by
    intro q hq
    have hqQ : q ∈ Q := hbox_Q hq
    let u := e.symm q
    have huV : u ∈ V := hqQ.2
    have hu_tgt : u ∈ c.target := huV.1.1
    have hu_ne : fderiv ℝ g_loc u (EuclideanSpace.single i₀ (1 : ℝ)) ≠ 0 := huV.2
    let Au := splitCLE i₀ (fderiv ℝ g_loc u) hu_ne
    have hcd_u : ContDiffAt ℝ ∞ Ψ u := hΨ_cd_on.contDiffAt (c.open_target.mem_nhds hu_tgt)
    have hder_u : HasFDerivAt Ψ (Au : EuclideanSpace ℝ (Fin (m' + 1)) →L[ℝ] _) u := hΨ_der u hu_tgt
    let eu := hcd_u.toOpenPartialHomeomorph Ψ hder_u (by simp)
    have hΨu_eq : Ψ u = q := by rw [← he_coe u]; exact e.right_inv hqQ.1
    have heu_cd : ContDiffAt ℝ ∞ eu.symm q := by
      rw [← hΨu_eq]
      exact hcd_u.to_localInverse hder_u (by simp)
    refine (heu_cd.congr_of_eventuallyEq ?_).contDiffWithinAt
    have hu_eusrc : u ∈ eu.source := hcd_u.mem_toOpenPartialHomeomorph_source hder_u (by simp)
    have hcont_q : ContinuousAt e.symm q := e.continuousOn_symm.continuousAt (e.open_target.mem_nhds hqQ.1)
    have hnhds_q : e.target ∩ e.symm ⁻¹' eu.source ∈ nhds q :=
      Filter.inter_mem (e.open_target.mem_nhds hqQ.1)
        (hcont_q.preimage_mem_nhds (eu.open_source.mem_nhds hu_eusrc))
    filter_upwards [hnhds_q] with q' hq'
    have hΨ_q' : Ψ (e.symm q') = q' := by rw [← he_coe]; exact e.right_inv hq'.1
    have hli := eu.left_inv hq'.2
    rw [ContDiffAt.toOpenPartialHomeomorph_coe, hΨ_q'] at hli
    exact hli.symm
  exact ⟨⟨i₀, ε, hεpos, ε, hεpos, e, hu₀_esrc, he_coe,
    fun q hq => (hbox_Q hq).1, fun q hq => (hbox_Q hq).2.1.1, he_symm_cd, hi₀⟩⟩

open scoped Classical in
/-- Open partial homeomorphism chart for `F = {x : M // g x = t₀}` from `FiberChartData`. -/
def mkFiberChart {m' : ℕ} {M : Type}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin (m' + 1))) M]
    (g : M → ℝ) (t₀ : ℝ) (p : {x : M // g x = t₀})
    (D : FiberChartData (m' := m') g t₀ p) :
    OpenPartialHomeomorph {x : M // g x = t₀} (EuclideanSpace ℝ (Fin m')) :=
  let c := chartAt (EuclideanSpace ℝ (Fin (m' + 1))) p.1
  let w₀ := dropCoord D.idx (c p.1)
  { toFun := fun x => dropCoord D.idx (c x.1)
    invFun := fun w =>
      if hw : w ∈ Metric.ball w₀ D.r then
        ⟨c.symm (D.e.symm (w, t₀)), by
          have hmem : (w, t₀) ∈ Metric.ball w₀ D.r ×ˢ Ioo (t₀ - D.δ) (t₀ + D.δ) :=
            ⟨hw, by linarith [D.hδ], by linarith [D.hδ]⟩
          have hri := congrArg Prod.snd (D.e.right_inv (D.hbox_tgt hmem))
          rw [D.he_coe] at hri
          exact hri⟩
      else p
    source := { x : {x : M // g x = t₀} |
      x.1 ∈ c.source ∧ c x.1 ∈ D.e.source ∧ dropCoord D.idx (c x.1) ∈ Metric.ball w₀ D.r }
    target := Metric.ball w₀ D.r
    map_source' := fun _ hx => hx.2.2
    map_target' := fun w hw => by
      simp only [hw, ↓reduceDIte, mem_ofPred_eq]
      have hmem : (w, t₀) ∈ Metric.ball w₀ D.r ×ˢ Ioo (t₀ - D.δ) (t₀ + D.δ) :=
        ⟨hw, by linarith [D.hδ], by linarith [D.hδ]⟩
      have hctgt : D.e.symm (w, t₀) ∈ c.target := D.hbox_src (w, t₀) hmem
      have hes : D.e.symm (w, t₀) ∈ D.e.source := D.e.map_target (D.hbox_tgt hmem)
      have hri1 := congrArg Prod.fst (D.e.right_inv (D.hbox_tgt hmem))
      rw [D.he_coe] at hri1
      dsimp only at hri1
      refine ⟨c.map_target hctgt, ?_, ?_⟩
      · rw [c.right_inv hctgt]; exact hes
      · rw [c.right_inv hctgt]; rw [hri1]; exact hw
    left_inv' := fun x hx => by
      simp only [hx.2.2, ↓reduceDIte]
      apply Subtype.ext
      show c.symm (D.e.symm (dropCoord D.idx (c x.1), t₀)) = x.1
      have heval : D.e (c x.1) = (dropCoord D.idx (c x.1), t₀) := by
        rw [D.he_coe, c.left_inv hx.1, x.2]
      rw [← heval, D.e.left_inv hx.2.1, c.left_inv hx.1]
    right_inv' := fun w hw => by
      simp only [hw, ↓reduceDIte]
      have hmem : (w, t₀) ∈ Metric.ball w₀ D.r ×ˢ Ioo (t₀ - D.δ) (t₀ + D.δ) :=
        ⟨hw, by linarith [D.hδ], by linarith [D.hδ]⟩
      have hctgt : D.e.symm (w, t₀) ∈ c.target := D.hbox_src (w, t₀) hmem
      rw [c.right_inv hctgt]
      have hri1 := congrArg Prod.fst (D.e.right_inv (D.hbox_tgt hmem))
      rw [D.he_coe] at hri1
      exact hri1
    open_source := by
      have h1 : IsOpen { x : M | x ∈ c.source ∧ c x ∈ D.e.source } :=
        c.continuousOn_toFun.isOpen_inter_preimage c.open_source D.e.open_source
      have h2 : IsOpen { x : M | x ∈ c.source ∧ dropCoord D.idx (c x) ∈ Metric.ball w₀ D.r } :=
        ((dropCoord D.idx).continuous.continuousOn.comp c.continuousOn_toFun (fun _ _ => mem_univ _))
          |>.isOpen_inter_preimage c.open_source Metric.isOpen_ball
      have heq : { x : {x : M // g x = t₀} |
          x.1 ∈ c.source ∧ c x.1 ∈ D.e.source ∧ dropCoord D.idx (c x.1) ∈ Metric.ball w₀ D.r } =
          Subtype.val ⁻¹' ({ x : M | x ∈ c.source ∧ c x ∈ D.e.source } ∩
            { x : M | x ∈ c.source ∧ dropCoord D.idx (c x) ∈ Metric.ball w₀ D.r }) := by
        ext x; simp only [mem_ofPred_eq, mem_preimage, mem_inter_iff]; tauto
      rw [heq]
      exact (h1.inter h2).preimage continuous_subtype_val
    open_target := Metric.isOpen_ball
    continuousOn_toFun :=
      (dropCoord D.idx).continuous.continuousOn.comp
        (c.continuousOn_toFun.comp continuous_subtype_val.continuousOn (fun _ hx => hx.1))
        (fun _ _ => mem_univ _)
    continuousOn_invFun := by
      have hcont : ContinuousOn (fun w : EuclideanSpace ℝ (Fin m') =>
          c.symm (D.e.symm (w, t₀))) (Metric.ball w₀ D.r) := by
        have h1 : ContinuousOn (fun w : EuclideanSpace ℝ (Fin m') => (w, t₀)) (Metric.ball w₀ D.r) :=
          continuousOn_id.prodMk continuousOn_const
        have h2 : ContinuousOn (fun w => D.e.symm (w, t₀)) (Metric.ball w₀ D.r) :=
          D.e.continuousOn_symm.comp h1 (fun w hw => D.hbox_tgt ⟨hw, by linarith [D.hδ], by linarith [D.hδ]⟩)
        exact c.continuousOn_symm.comp h2 (fun w hw => D.hbox_src (w, t₀)
          ⟨hw, by linarith [D.hδ], by linarith [D.hδ]⟩)
      rw [continuousOn_iff_continuous_domRestrict]
      have h1 : Continuous (fun w : Metric.ball w₀ D.r => c.symm (D.e.symm (w.1, t₀))) :=
        continuousOn_iff_continuous_domRestrict.mp hcont
      refine (h1.subtype_mk ?_).congr ?_
      · intro w
        have hmem : (w.1, t₀) ∈ Metric.ball w₀ D.r ×ˢ Ioo (t₀ - D.δ) (t₀ + D.δ) :=
          ⟨w.2, by linarith [D.hδ], by linarith [D.hδ]⟩
        have hri := congrArg Prod.snd (D.e.right_inv (D.hbox_tgt hmem))
        rw [D.he_coe] at hri
        exact hri
      · intro w
        show (⟨c.symm (D.e.symm (w.1, t₀)), _⟩ : {x : M // g x = t₀}) =
          if hw : w.1 ∈ Metric.ball w₀ D.r then _ else p
        rw [dif_pos w.2] }

open scoped Classical in
lemma mkFiberChart_symm_val {m' : ℕ} {M : Type}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin (m' + 1))) M]
    (g : M → ℝ) (t₀ : ℝ) (p : {x : M // g x = t₀})
    (D : FiberChartData (m' := m') g t₀ p)
    {w : EuclideanSpace ℝ (Fin m')} (hw : w ∈ (mkFiberChart g t₀ p D).target) :
    ((mkFiberChart g t₀ p D).symm w).1 =
      (chartAt (EuclideanSpace ℝ (Fin (m' + 1))) p.1).symm (D.e.symm (w, t₀)) := by
  have hw' : w ∈ Metric.ball (dropCoord D.idx (chartAt (EuclideanSpace ℝ (Fin (m' + 1))) p.1 p.1)) D.r := hw
  change (if h : w ∈ Metric.ball (dropCoord D.idx (chartAt (EuclideanSpace ℝ (Fin (m' + 1))) p.1 p.1)) D.r
    then _ else p).1 = _
  rw [dif_pos hw']

/-! ### Smooth `m'`-manifold structure on `F` and restricted submersion `f'` -/

/-- Clean bundle of smoothness and submersion properties for `f' : F → ℝ^n` under a charted space. -/
def FiberManifoldProp {m' n : ℕ} (F : Type) [TopologicalSpace F]
    [ChartedSpace (EuclideanSpace ℝ (Fin m')) F]
    (f' : F → EuclideanSpace ℝ (Fin n)) : Prop :=
  IsManifold (𝓡 m') ∞ F ∧
  ContMDiff (𝓡 m') (𝓡 n) ∞ f' ∧
  (∀ p : F, Function.Surjective (mfderiv (𝓡 m') (𝓡 n) f' p)) ∧
  Function.Surjective f'

/-- Package proving that a codimension-1 fiber `F = {x : M // f x (Fin.last n) = t₀}` carries a
smooth `m'`-manifold structure on which `f' p := (f p.1 0, ..., f p.1 (n-1))` is a surjective
smooth submersion. -/
theorem fiber_manifold_and_submersion {m' n : ℕ} {M : Type}
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (EuclideanSpace ℝ (Fin (m' + 1))) M] [IsManifold (𝓡 (m' + 1)) ∞ M]
    (f : M → EuclideanSpace ℝ (Fin (n + 1)))
    (hf : ContMDiff (𝓡 (m' + 1)) (𝓡 (n + 1)) ∞ f)
    (hsub : ∀ x, Function.Surjective (mfderiv (𝓡 (m' + 1)) (𝓡 (n + 1)) f x))
    (hsurj : Function.Surjective f) (t₀ : ℝ) :
    let g : M → ℝ := fun x => f x (Fin.last n)
    let F := {x : M // g x = t₀}
    let f' : F → EuclideanSpace ℝ (Fin n) :=
      fun p => WithLp.toLp 2 (fun i : Fin n => f p.1 i.castSucc)
    ∃ (cs : ChartedSpace (EuclideanSpace ℝ (Fin m')) F),
      @FiberManifoldProp m' n F _ cs f' := by
  classical
  intro g F f'
  -- Last coordinate projection is a surjective smooth submersion
  let projLast : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun y => y (Fin.last n)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
  let projInit : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun y => WithLp.toLp 2 (fun i : Fin n => y i.castSucc)
        map_add' := fun _ _ => by ext i; rfl
        map_smul' := fun _ _ => by ext i; rfl }
  have hg : ContMDiff (𝓡 (m' + 1)) 𝓘(ℝ, ℝ) ∞ g :=
    projLast.contDiff.contMDiff.comp hf
  have hg_sub : ∀ x, Function.Surjective (mfderiv (𝓡 (m' + 1)) 𝓘(ℝ, ℝ) g x) := by
    intro x (r : ℝ)
    obtain ⟨v, hv⟩ := hsub x (r • EuclideanSpace.single (Fin.last n) (1 : ℝ))
    refine ⟨v, ?_⟩
    have hcomp := mfderiv_comp x ((projLast.contDiff (n := ∞)).contMDiff.mdifferentiable (by simp) (f x))
      (hf.mdifferentiable (by simp) x)
    have hproj_der : mfderiv (𝓡 (n + 1)) 𝓘(ℝ, ℝ) projLast (f x) = projLast := by
      rw [mfderiv_eq_fderiv]; exact projLast.fderiv
    change (mfderiv (𝓡 (m' + 1)) 𝓘(ℝ, ℝ) (projLast ∘ f) x) v = r
    rw [hcomp, ContinuousLinearMap.comp_apply, hv]
    have hval := congrArg (fun L => L (r • EuclideanSpace.single (Fin.last n) (1 : ℝ))) hproj_der
    change (mfderiv (𝓡 (n + 1)) 𝓘(ℝ, ℝ) projLast (f x))
        (r • EuclideanSpace.single (Fin.last n) (1 : ℝ)) =
      projLast (r • EuclideanSpace.single (Fin.last n) (1 : ℝ)) at hval
    rw [hval]
    change (r • EuclideanSpace.single (Fin.last n) (1 : ℝ)) (Fin.last n) = r
    simp [PiLp.smul_apply]
  let data : ∀ p : F, FiberChartData (m' := m') g t₀ p :=
    fun p => Classical.choice (exists_fiberChartData (m' := m') g hg hg_sub t₀ p)
  let ch : F → OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin m')) :=
    fun p => mkFiberChart g t₀ p (data p)
  have hp_mem : ∀ p : F, p ∈ (ch p).source := fun p =>
    ⟨mem_chart_source _ p.1, (data p).hp_e, Metric.mem_ball_self (data p).hr⟩
  let cs : ChartedSpace (EuclideanSpace ℝ (Fin m')) F :=
    { atlas := Set.range ch
      chartAt := ch
      mem_chart_source := hp_mem
      chart_mem_atlas := fun p => ⟨p, rfl⟩ }
  -- Smooth transition maps between `ch p` and `ch q`
  have htrans : ∀ p q : F,
      ContDiffOn ℝ ∞ ((ch q) ∘ (ch p).symm) ((ch p).target ∩ (ch p).symm ⁻¹' (ch q).source) := by
    intro p q
    let cp := chartAt (EuclideanSpace ℝ (Fin (m' + 1))) p.1
    let cq := chartAt (EuclideanSpace ℝ (Fin (m' + 1))) q.1
    let Dp := data p
    let Dq := data q
    let S := (ch p).target ∩ (ch p).symm ⁻¹' (ch q).source
    have h1 : ContDiffOn ℝ ∞ (fun w : EuclideanSpace ℝ (Fin m') => Dp.e.symm (w, t₀)) S :=
      Dp.he_symm_cd.comp (contDiffOn_id.prodMk contDiffOn_const)
        (fun w hw => ⟨hw.1, by linarith [Dp.hδ], by linarith [Dp.hδ]⟩)
    have htrans_M : ContDiffOn ℝ ∞ (cq ∘ cp.symm) (cp.target ∩ cp.symm ⁻¹' cq.source) :=
      contMDiffOn_iff_contDiffOn.mp
        ((contMDiffOn_chart (I := 𝓡 (m' + 1)) (x := q.1)).comp
          ((contMDiffOn_chart_symm (I := 𝓡 (m' + 1)) (x := p.1)).mono inter_subset_left)
          (fun _ hu => hu.2))
    have h2 : ContDiffOn ℝ ∞ (fun w : EuclideanSpace ℝ (Fin m') =>
        dropCoord Dq.idx (cq (cp.symm (Dp.e.symm (w, t₀))))) S := by
      refine (dropCoord Dq.idx).contDiff.comp_contDiffOn (htrans_M.comp h1 fun w hw => ?_)
      have hmem : (w, t₀) ∈ Metric.ball (dropCoord Dp.idx (cp p.1)) Dp.r ×ˢ
          Ioo (t₀ - Dp.δ) (t₀ + Dp.δ) := ⟨hw.1, by linarith [Dp.hδ], by linarith [Dp.hδ]⟩
      refine ⟨Dp.hbox_src (w, t₀) hmem, ?_⟩
      have hqsrc : ((ch p).symm w).1 ∈ cq.source := hw.2.1
      rwa [mkFiberChart_symm_val g t₀ p Dp hw.1] at hqsrc
    refine h2.congr fun w hw => ?_
    change dropCoord Dq.idx (cq ((ch p).symm w).1) =
      dropCoord Dq.idx (cq (cp.symm (Dp.e.symm (w, t₀))))
    rw [mkFiberChart_symm_val g t₀ p Dp hw.1]
  have hman : @IsManifold ℝ _ (EuclideanSpace ℝ (Fin m')) _ _ (EuclideanSpace ℝ (Fin m')) _
      (𝓡 m') ∞ F _ cs := by
    refine @IsManifold.mk' ℝ _ (EuclideanSpace ℝ (Fin m')) _ _ (EuclideanSpace ℝ (Fin m')) _
      (𝓡 m') ∞ F _ cs ⟨?_⟩
    rintro e₁ e₂ ⟨p, rfl⟩ ⟨q, rfl⟩
    refine ⟨?_, ?_⟩
    · simpa [contDiffPregroupoid, OpenPartialHomeomorph.trans_source,
        OpenPartialHomeomorph.symm_source] using htrans p q
    · simpa [contDiffPregroupoid, OpenPartialHomeomorph.trans_target,
        OpenPartialHomeomorph.symm_target] using htrans q p
  -- Smoothness and submersion property of `f'`
  have hf'_cont : Continuous f' :=
    projInit.continuous.comp (hf.continuous.comp continuous_subtype_val)
  have hf'_loc_cd : ∀ p : F, ContDiffOn ℝ ∞ (f' ∘ (ch p).symm) (ch p).target := by
    intro p
    let cp := chartAt (EuclideanSpace ℝ (Fin (m' + 1))) p.1
    let Dp := data p
    have h1 : ContDiffOn ℝ ∞ (fun w : EuclideanSpace ℝ (Fin m') => Dp.e.symm (w, t₀)) (ch p).target :=
      Dp.he_symm_cd.comp (contDiffOn_id.prodMk contDiffOn_const)
        (fun w hw => ⟨hw, by linarith [Dp.hδ], by linarith [Dp.hδ]⟩)
    have hf_cp : ContDiffOn ℝ ∞ (projInit ∘ f ∘ cp.symm) cp.target :=
      projInit.contDiff.comp_contDiffOn
        (contMDiffOn_iff_contDiffOn.mp (hf.comp_contMDiffOn contMDiffOn_chart_symm))
    have h2 : ContDiffOn ℝ ∞ (fun w : EuclideanSpace ℝ (Fin m') =>
        projInit (f (cp.symm (Dp.e.symm (w, t₀))))) (ch p).target :=
      hf_cp.comp h1 fun w hw => Dp.hbox_src (w, t₀) ⟨hw, by linarith [Dp.hδ], by linarith [Dp.hδ]⟩
    refine h2.congr fun w hw => ?_
    change projInit (f ((ch p).symm w).1) = projInit (f (cp.symm (Dp.e.symm (w, t₀))))
    rw [mkFiberChart_symm_val g t₀ p Dp hw]
  have hf'_md_and_sub : ∀ [csF : ChartedSpace (EuclideanSpace ℝ (Fin m')) F],
      (∀ p, @chartAt _ _ _ _ csF p = ch p) →
      @IsManifold ℝ _ (EuclideanSpace ℝ (Fin m')) _ _ (EuclideanSpace ℝ (Fin m')) _ (𝓡 m') ∞ F _ csF →
      @FiberManifoldProp m' n F _ csF f' := by
    intro csF hchart_eq hmanF
    have hf'_md : ContMDiff (𝓡 m') (𝓡 n) ∞ f' := by
      intro p
      rw [contMDiffAt_iff]
      refine ⟨hf'_cont.continuousAt, ?_⟩
      have hmem : ch p p ∈ (ch p).target := (ch p).map_source (hp_mem p)
      have hcd_at : ContDiffAt ℝ ∞ (f' ∘ (ch p).symm) (ch p p) :=
        (hf'_loc_cd p).contDiffAt ((ch p).open_target.mem_nhds hmem)
      simpa [extChartAt, chartAt_self_eq, hchart_eq p] using hcd_at.contDiffWithinAt
    have hf'_surj : Function.Surjective f' := by
      intro y
      let yExt : EuclideanSpace ℝ (Fin (n + 1)) :=
        WithLp.toLp 2 (Fin.snoc (fun i : Fin n => y i) t₀)
      obtain ⟨x, hx⟩ := hsurj yExt
      have hgx : g x = t₀ := by
        change f x (Fin.last n) = t₀
        rw [hx]
        simp [yExt, Fin.snoc_last]
      refine ⟨⟨x, hgx⟩, ?_⟩
      ext i
      change f x i.castSucc = y i
      rw [hx]
      simp [yExt, Fin.snoc_castSucc]
    refine ⟨hmanF, hf'_md, ?_, hf'_surj⟩
    intro p (y : EuclideanSpace ℝ (Fin n))
    let cp := chartAt (EuclideanSpace ℝ (Fin (m' + 1))) p.1
    let Dp := data p
    let u₀ := cp p.1
    let w₀ := dropCoord Dp.idx u₀
    have hp_src : p.1 ∈ cp.source := mem_chart_source _ p.1
    have hu₀_tgt : u₀ ∈ cp.target := cp.map_source hp_src
    have hw₀_tgt : w₀ ∈ (ch p).target := Metric.mem_ball_self Dp.hr
    -- Lift `y : ℝ^n` to `yExt : ℝ^{n+1}` with last coordinate `0`
    let yExt : EuclideanSpace ℝ (Fin (n + 1)) :=
      WithLp.toLp 2 (Fin.snoc (fun i : Fin n => y i) (0 : ℝ))
    have hyExt_init : projInit yExt = y := by
      ext i; simp [projInit, yExt, Fin.snoc_castSucc]
    have hyExt_last : projLast yExt = 0 := by
      change yExt (Fin.last n) = 0
      simp [yExt]
    obtain ⟨vM, hvM⟩ := hsub p.1 yExt
    let v : EuclideanSpace ℝ (Fin (m' + 1)) := mfderiv (𝓡 (m' + 1)) (𝓡 (m' + 1)) cp p.1 vM
    -- Show `fderiv (f ∘ cp.symm) u₀ v = yExt`
    have hf_loc_cd : ContDiffOn ℝ ∞ (f ∘ cp.symm) cp.target :=
      contMDiffOn_iff_contDiffOn.mp (hf.comp_contMDiffOn contMDiffOn_chart_symm)
    have hfv : fderiv ℝ (f ∘ cp.symm) u₀ v = yExt := by
      have hmd_c : MDifferentiableAt (𝓡 (m' + 1)) (𝓡 (m' + 1)) cp p.1 :=
        (contMDiffOn_chart (I := 𝓡 (m' + 1)) (x := p.1) (n := ∞)).mdifferentiableOn (by simp)
          |>.mdifferentiableAt (cp.open_source.mem_nhds hp_src)
      have hmd_floc : MDifferentiableAt (𝓡 (m' + 1)) (𝓡 (n + 1)) (f ∘ cp.symm) u₀ :=
        (hf.comp_contMDiffOn contMDiffOn_chart_symm).contMDiffAt (cp.open_target.mem_nhds hu₀_tgt)
          |>.mdifferentiableAt (by simp)
      have hev : ((f ∘ cp.symm) ∘ cp) =ᶠ[nhds p.1] f := by
        filter_upwards [cp.open_source.mem_nhds hp_src] with z hz
        simp [cp.left_inv hz]
      have hmf_eq : mfderiv (𝓡 (m' + 1)) (𝓡 (n + 1)) f p.1 =
          (mfderiv (𝓡 (m' + 1)) (𝓡 (n + 1)) (f ∘ cp.symm) u₀).comp
            (mfderiv (𝓡 (m' + 1)) (𝓡 (m' + 1)) cp p.1) :=
        ((hmd_floc.hasMFDerivAt.comp p.1 hmd_c.hasMFDerivAt).congr_of_eventuallyEq hev.symm).mfderiv
      have hfeq : mfderiv (𝓡 (m' + 1)) (𝓡 (n + 1)) (f ∘ cp.symm) u₀ = fderiv ℝ (f ∘ cp.symm) u₀ :=
        mfderiv_eq_fderiv
      have h1 := congrArg (fun L => L vM) hmf_eq
      rw [hvM] at h1
      change yExt = (mfderiv (𝓡 (m' + 1)) (𝓡 (n + 1)) (f ∘ cp.symm) u₀) v at h1
      rw [hfeq] at h1
      exact h1.symm
    -- Last coordinate gives `fderiv (g ∘ cp.symm) u₀ v = 0`
    have hgv0 : fderiv ℝ (g ∘ cp.symm) u₀ v = 0 := by
      have hf_at : HasFDerivAt (f ∘ cp.symm) (fderiv ℝ (f ∘ cp.symm) u₀) u₀ :=
        ((hf_loc_cd.contDiffAt (cp.open_target.mem_nhds hu₀_tgt)).differentiableAt (by simp)).hasFDerivAt
      have hg_at : HasFDerivAt (g ∘ cp.symm) (projLast.comp (fderiv ℝ (f ∘ cp.symm) u₀)) u₀ :=
        projLast.hasFDerivAt.comp u₀ hf_at
      rw [hg_at.fderiv, ContinuousLinearMap.comp_apply, hfv, hyExt_last]
    -- Thus `A₀ v = (dropCoord Dp.idx v, 0)`, so `fderiv Dp.e.symm (w₀, t₀) (dropCoord Dp.idx v, 0) = v`
    let A₀ := splitCLE Dp.idx (fderiv ℝ (g ∘ cp.symm) u₀) Dp.hL_ne
    have hA₀v : A₀ v = (dropCoord Dp.idx v, (0 : ℝ)) := by
      show (dropCoord Dp.idx v, fderiv ℝ (g ∘ cp.symm) u₀ v) = (dropCoord Dp.idx v, 0)
      rw [hgv0]
    have hder_esymm : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin m') => Dp.e.symm (w, t₀))
        ((A₀.symm : _ →L[ℝ] _).comp (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin m')) ℝ)) w₀ := by
      have hq₀_box : (w₀, t₀) ∈ Metric.ball w₀ Dp.r ×ˢ Ioo (t₀ - Dp.δ) (t₀ + Dp.δ) :=
        ⟨Metric.mem_ball_self Dp.hr, by linarith [Dp.hδ], by linarith [Dp.hδ]⟩
      have hdiff_symm : DifferentiableAt ℝ Dp.e.symm (w₀, t₀) :=
        (Dp.he_symm_cd.contDiffAt ((Metric.isOpen_ball.prod isOpen_Ioo).mem_nhds hq₀_box))
          |>.differentiableAt (by simp)
      have he_u₀ : Dp.e u₀ = (w₀, t₀) := by
        rw [Dp.he_coe, cp.left_inv hp_src, p.2]
      have hsymm_q₀ : Dp.e.symm (w₀, t₀) = u₀ := by rw [← he_u₀, Dp.e.left_inv Dp.hp_e]
      have hder_e : HasFDerivAt Dp.e (A₀ : _ →L[ℝ] _) u₀ := by
        have hg_cd : ContDiffOn ℝ ∞ (g ∘ cp.symm) cp.target :=
          contMDiffOn_iff_contDiffOn.mp (hg.comp_contMDiffOn contMDiffOn_chart_symm)
        have hgd : HasFDerivAt (g ∘ cp.symm) (fderiv ℝ (g ∘ cp.symm) u₀) u₀ :=
          ((hg_cd.contDiffAt (cp.open_target.mem_nhds hu₀_tgt)).differentiableAt (by simp)).hasFDerivAt
        have h1 : HasFDerivAt (fun u => (dropCoord Dp.idx u, g (cp.symm u))) (A₀ : _ →L[ℝ] _) u₀ :=
          (dropCoord Dp.idx).hasFDerivAt.prodMk hgd
        exact h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u => Dp.he_coe u)
      have hcomp_id : HasFDerivAt (Dp.e ∘ Dp.e.symm)
          ((A₀ : _ →L[ℝ] _).comp (fderiv ℝ Dp.e.symm (w₀, t₀))) (w₀, t₀) := by
        have h1 : HasFDerivAt Dp.e (A₀ : _ →L[ℝ] _) (Dp.e.symm (w₀, t₀)) := by
          rw [hsymm_q₀]; exact hder_e
        exact h1.comp (w₀, t₀) hdiff_symm.hasFDerivAt
      have hev_id : (Dp.e ∘ Dp.e.symm) =ᶠ[nhds (w₀, t₀)] id := by
        filter_upwards [Dp.e.open_target.mem_nhds (Dp.hbox_tgt hq₀_box)] with q hq
        exact Dp.e.right_inv hq
      have huniq : (A₀ : _ →L[ℝ] _).comp (fderiv ℝ Dp.e.symm (w₀, t₀)) =
          ContinuousLinearMap.id ℝ _ :=
        hcomp_id.unique ((hasFDerivAt_id (w₀, t₀)).congr_of_eventuallyEq hev_id)
      have hfeq : fderiv ℝ Dp.e.symm (w₀, t₀) = (A₀.symm : _ →L[ℝ] _) := by
        apply ContinuousLinearMap.ext
        intro q
        have h1 := congrArg (fun L => L q) huniq
        have h2 : A₀ (fderiv ℝ Dp.e.symm (w₀, t₀) q) = q := h1
        have h3 := congrArg A₀.symm h2
        simpa using h3
      have hsymm_der : HasFDerivAt Dp.e.symm (A₀.symm : _ →L[ℝ] _) (w₀, t₀) := by
        rw [← hfeq]; exact hdiff_symm.hasFDerivAt
      have hinl : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin m') => (w, t₀))
          (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin m')) ℝ) w₀ :=
        (hasFDerivAt_id w₀).prodMk (hasFDerivAt_const t₀ w₀)
      exact hsymm_der.comp w₀ hinl
    -- Chain rule for `f' ∘ (ch p).symm` at `w₀`
    have hf'_loc_der : HasFDerivAt (f' ∘ (ch p).symm)
        ((projInit.comp (fderiv ℝ (f ∘ cp.symm) u₀)).comp
          ((A₀.symm : _ →L[ℝ] _).comp (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin m')) ℝ))) w₀ := by
      have hf_at : HasFDerivAt (projInit ∘ f ∘ cp.symm)
          (projInit.comp (fderiv ℝ (f ∘ cp.symm) u₀)) (Dp.e.symm (w₀, t₀)) := by
        have he_u₀ : Dp.e u₀ = (w₀, t₀) := by rw [Dp.he_coe, cp.left_inv hp_src, p.2]
        rw [← he_u₀, Dp.e.left_inv Dp.hp_e]
        exact projInit.hasFDerivAt.comp u₀
          ((hf_loc_cd.contDiffAt (cp.open_target.mem_nhds hu₀_tgt)).differentiableAt (by simp)).hasFDerivAt
      have hcomp := hf_at.comp w₀ hder_esymm
      refine hcomp.congr_of_eventuallyEq ?_
      filter_upwards [(ch p).open_target.mem_nhds hw₀_tgt] with w hw
      change projInit (f ((ch p).symm w).1) = projInit (f (cp.symm (Dp.e.symm (w, t₀))))
      rw [mkFiberChart_symm_val g t₀ p Dp hw]
    -- Push `dropCoord Dp.idx v` through `(ch p).symm` at `w₀`!
    have hsymm_w₀ : (ch p).symm w₀ = p := (ch p).left_inv (hp_mem p)
    have hmd_symm : MDifferentiableAt (𝓡 m') (𝓡 m') (ch p).symm w₀ := by
      rw [← hchart_eq p]
      exact ((contMDiffOn_chart_symm (I := 𝓡 m') (x := p) (n := ∞)).mdifferentiableOn (by simp)).mdifferentiableAt
        (by rw [hchart_eq p]; exact (ch p).open_target.mem_nhds hw₀_tgt)
    have hmd_f' : MDifferentiableAt (𝓡 m') (𝓡 n) f' ((ch p).symm w₀) :=
      hf'_md.mdifferentiable (by simp) _
    have hcomp := mfderiv_comp w₀ hmd_f' hmd_symm
    have hfeq : mfderiv (𝓡 m') (𝓡 n) (f' ∘ (ch p).symm) w₀ = fderiv ℝ (f' ∘ (ch p).symm) w₀ :=
      mfderiv_eq_fderiv
    have hval : (mfderiv (𝓡 m') (𝓡 n) f' ((ch p).symm w₀))
        (mfderiv (𝓡 m') (𝓡 m') (ch p).symm w₀ (dropCoord Dp.idx v)) = y := by
      have h1 := congrArg (fun L => L (dropCoord Dp.idx v))
        ((hcomp.symm.trans hfeq).trans hf'_loc_der.fderiv)
      change (mfderiv (𝓡 m') (𝓡 n) f' ((ch p).symm w₀))
          (mfderiv (𝓡 m') (𝓡 m') (ch p).symm w₀ (dropCoord Dp.idx v)) =
        projInit (fderiv ℝ (f ∘ cp.symm) u₀ (A₀.symm (dropCoord Dp.idx v, (0 : ℝ)))) at h1
      have hAv : A₀.symm (dropCoord Dp.idx v, (0 : ℝ)) = v := by
        rw [← hA₀v]; exact A₀.symm_apply_apply v
      rw [hAv, hfv, hyExt_init] at h1
      exact h1
    have hex : ∃ vF, (mfderiv (𝓡 m') (𝓡 n) f' ((ch p).symm w₀)) vF = y := ⟨_, hval⟩
    rwa [hsymm_w₀] at hex
  exact ⟨cs, @hf'_md_and_sub cs (fun _ => rfl) hman⟩

end MO416713.FiberManifold
end


/-!
# Main Assembly for `mo-416713`

Completes the proof of `OMA.S_mo_416713.main`:
1. `acyclic_of_submersion_euclid`: induction on `n` using `FiberManifold.fiber_manifold_and_submersion`
   and `SubmersionFlow.acyclic_of_submersion_real` showing that any surjective smooth submersion
   `f : M → EuclideanSpace ℝ (Fin n)` with acyclic fibers has `Acyclic M`.
2. `openBox_diffeo`: explicit coordinatewise smooth diffeomorphism between an open axis-aligned box
   `OpenBox a b ⊆ EuclideanSpace ℝ (Fin n)` and `EuclideanSpace ℝ (Fin n)` via `t ↦ log((t - a)/(b - t))`.
3. `isIso_of_open_euclid`: `IsIso (hmap k (restrictMap f V))` for every open `V ⊆ EuclideanSpace ℝ (Fin n)`
   via finite unions of open boxes (`isIso_of_open_cover`) and countable rational-box exhaustion
   (`isIso_of_monotone_open_cover`).
4. `main_proof`: countable coordinate-box cover of `Y`, finite-union induction via
   `isIso_of_open_cover`, and monotone exhaustion via `isIso_of_monotone_open_cover`.
-/

noncomputable section

open Set Topology Filter CategoryTheory
open scoped Manifold ContDiff
open OMA.S_mo_416713 MO416713.SingChain MO416713.MayerVietoris
  MO416713.SubmersionFlow MO416713.FiberManifold

namespace MO416713.Main

/-! ### Helper: `Acyclic` transport under homeomorphism and `IsIso` conjugation -/

lemma acyclic_of_homeomorph {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    (e : A ≃ₜ B) (hB : Acyclic B) : Acyclic A := by
  let f : C(A, B) := ⟨e, e.continuous⟩
  let g : C(B, A) := ⟨e.symm, e.symm.continuous⟩
  have hgf : g.comp f = ContinuousMap.id A := by ext a; exact e.left_inv a
  have hfg : f.comp g = ContinuousMap.id B := by ext b; exact e.right_inv b
  exact acyclic_of_homotopyEquiv f g
    (by rw [hgf]; exact ContinuousMap.Homotopy.refl _)
    (by rw [hfg]; exact ContinuousMap.Homotopy.refl _) hB

lemma isIso_of_homeomorph_conj {A₁ B₁ A₂ B₂ : Type}
    [TopologicalSpace A₁] [TopologicalSpace B₁] [TopologicalSpace A₂] [TopologicalSpace B₂]
    (f₁ : C(A₁, B₁)) (f₂ : C(A₂, B₂)) (eA : A₁ ≃ₜ A₂) (eB : B₁ ≃ₜ B₂)
    (hcomm : ∀ a : A₁, eB (f₁ a) = f₂ (eA a))
    (hiso : ∀ k, IsIso (hmap k f₂)) :
    ∀ k, IsIso (hmap k f₁) := by
  intro k
  rw [isIso_hmap_iff_bijective]
  have hbij2 : Function.Bijective (HconcMap k f₂) := (isIso_hmap_iff_bijective k f₂).mp (hiso k)
  let cA : C(A₁, A₂) := ⟨eA, eA.continuous⟩
  let cA' : C(A₂, A₁) := ⟨eA.symm, eA.symm.continuous⟩
  let cB : C(B₁, B₂) := ⟨eB, eB.continuous⟩
  let cB' : C(B₂, B₁) := ⟨eB.symm, eB.symm.continuous⟩
  have hbijA : Function.Bijective (HconcMap k cA) := by
    have hl : (HconcMap k cA').comp (HconcMap k cA) = LinearMap.id := by
      rw [← HconcMap_comp]
      have : cA'.comp cA = ContinuousMap.id A₁ := by ext a; exact eA.left_inv a
      rw [this, HconcMap_id]
    have hr : (HconcMap k cA).comp (HconcMap k cA') = LinearMap.id := by
      rw [← HconcMap_comp]
      have : cA.comp cA' = ContinuousMap.id A₂ := by ext a; exact eA.right_inv a
      rw [this, HconcMap_id]
    exact ⟨fun x y h => by
             have h1 := congrArg (HconcMap k cA') h
             have hx : HconcMap k cA' (HconcMap k cA x) = x := LinearMap.congr_fun hl x
             have hy : HconcMap k cA' (HconcMap k cA y) = y := LinearMap.congr_fun hl y
             rw [hx, hy] at h1; exact h1,
           fun y => ⟨HconcMap k cA' y, LinearMap.congr_fun hr y⟩⟩
  have hbijB' : Function.Bijective (HconcMap k cB') := by
    have hl : (HconcMap k cB).comp (HconcMap k cB') = LinearMap.id := by
      rw [← HconcMap_comp]
      have : cB.comp cB' = ContinuousMap.id B₂ := by ext b; exact eB.right_inv b
      rw [this, HconcMap_id]
    have hr : (HconcMap k cB').comp (HconcMap k cB) = LinearMap.id := by
      rw [← HconcMap_comp]
      have : cB'.comp cB = ContinuousMap.id B₁ := by ext b; exact eB.left_inv b
      rw [this, HconcMap_id]
    exact ⟨fun x y h => by
             have h1 := congrArg (HconcMap k cB) h
             have hx : HconcMap k cB (HconcMap k cB' x) = x := LinearMap.congr_fun hl x
             have hy : HconcMap k cB (HconcMap k cB' y) = y := LinearMap.congr_fun hl y
             rw [hx, hy] at h1; exact h1,
           fun y => ⟨HconcMap k cB y, LinearMap.congr_fun hr y⟩⟩
  have hfact : f₁ = cB'.comp (f₂.comp cA) := by
    ext a
    change f₁ a = eB.symm (f₂ (eA a))
    rw [← hcomm a, eB.symm_apply_apply]
  rw [hfact, HconcMap_comp, HconcMap_comp]
  exact hbijB'.comp (hbij2.comp hbijA)

/-- Open subset inclusion `U ↪ M` is smooth and has identity `mfderiv` at every point. -/
lemma opens_val_contMDiff {m : ℕ} {M : Type}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin m)) M] [IsManifold (𝓡 m) ∞ M]
    (U : TopologicalSpace.Opens M) :
    ContMDiff (𝓡 m) (𝓡 m) ∞ (Subtype.val : U → M) := by
  intro u
  rw [contMDiffAt_iff]
  refine ⟨continuous_subtype_val.continuousAt, ?_⟩
  let cU := chartAt (EuclideanSpace ℝ (Fin m)) u
  have hu_src : u ∈ cU.source := mem_chart_source _ u
  have hu_tgt : cU u ∈ cU.target := cU.map_source hu_src
  have hev : (extChartAt (𝓡 m) u.1 ∘ (Subtype.val : U → M) ∘ (extChartAt (𝓡 m) u).symm) =ᶠ[nhds (cU u)]
      id := by
    filter_upwards [cU.open_target.mem_nhds hu_tgt] with v hv
    have hmem : cU.symm v ∈ cU.source := cU.map_target hv
    have hval : chartAt (EuclideanSpace ℝ (Fin m)) u.1 (cU.symm v).1 = cU (cU.symm v) := rfl
    change chartAt (EuclideanSpace ℝ (Fin m)) u.1 (cU.symm v).1 = v
    rw [hval, cU.right_inv hv]
  exact (contDiffAt_id.congr_of_eventuallyEq hev).contDiffWithinAt

lemma opens_val_mfderiv_surjective {m : ℕ} {M : Type}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin m)) M] [IsManifold (𝓡 m) ∞ M]
    (U : TopologicalSpace.Opens M) (u : U) :
    Function.Surjective (mfderiv (𝓡 m) (𝓡 m) (Subtype.val : U → M) u) := by
  let cU := chartAt (EuclideanSpace ℝ (Fin m)) u
  let cM := chartAt (EuclideanSpace ℝ (Fin m)) u.1
  have hu_src : u ∈ cU.source := mem_chart_source _ u
  have hu_tgt : cU u ∈ cU.target := cU.map_source hu_src
  have hu1_src : u.1 ∈ cM.source := mem_chart_source _ u.1
  have hval_pt : cU u = cM u.1 := rfl
  have hsymm_u : cU.symm (cU u) = u := cU.left_inv hu_src
  have hmd_val : MDifferentiableAt (𝓡 m) (𝓡 m) (Subtype.val : U → M) (cU.symm (cU u)) :=
    (opens_val_contMDiff U).mdifferentiable (by simp) _
  have hmd_cUsymm : MDifferentiableAt (𝓡 m) (𝓡 m) cU.symm (cU u) :=
    ((contMDiffOn_chart_symm (I := 𝓡 m) (x := u) (n := ∞)).mdifferentiableOn (by simp)).mdifferentiableAt
      (cU.open_target.mem_nhds hu_tgt)
  have hmd_cMsymm : MDifferentiableAt (𝓡 m) (𝓡 m) cM.symm (cM u.1) :=
    ((contMDiffOn_chart_symm (I := 𝓡 m) (x := u.1) (n := ∞)).mdifferentiableOn (by simp)).mdifferentiableAt
      (cM.open_target.mem_nhds (cM.map_source hu1_src))
  have hmd_cM : MDifferentiableAt (𝓡 m) (𝓡 m) cM u.1 :=
    ((contMDiffOn_chart (I := 𝓡 m) (x := u.1) (n := ∞)).mdifferentiableOn (by simp)).mdifferentiableAt
      (cM.open_source.mem_nhds hu1_src)
  have hev1 : ((Subtype.val : U → M) ∘ cU.symm) =ᶠ[nhds (cU u)] cM.symm := by
    filter_upwards [cU.open_target.mem_nhds hu_tgt] with z hz
    have h1 : (cU.symm z).1 ∈ cM.source := (cU.map_target hz).2
    have h2 : cM (cU.symm z).1 = z := by
      change cU (cU.symm z) = z
      exact cU.right_inv hz
    show (cU.symm z).1 = cM.symm z
    conv_rhs => rw [← h2]
    exact (cM.left_inv h1).symm
  have hcomp1 : mfderiv (𝓡 m) (𝓡 m) cM.symm (cU u) =
      (mfderiv (𝓡 m) (𝓡 m) (Subtype.val : U → M) (cU.symm (cU u))).comp
        (mfderiv (𝓡 m) (𝓡 m) cU.symm (cU u)) := by
    have h1 := (hmd_val.hasMFDerivAt.comp (cU u) hmd_cUsymm.hasMFDerivAt).congr_of_eventuallyEq hev1.symm
    exact h1.mfderiv
  have hev2 : (cM.symm ∘ cM) =ᶠ[nhds u.1] id := by
    filter_upwards [cM.open_source.mem_nhds hu1_src] with z hz
    exact cM.left_inv hz
  have hcomp2 : (mfderiv (𝓡 m) (𝓡 m) cM.symm (cM u.1)).comp (mfderiv (𝓡 m) (𝓡 m) cM u.1) =
      ContinuousLinearMap.id ℝ (TangentSpace (𝓡 m) u.1) := by
    have h1 := (hmd_cMsymm.hasMFDerivAt.comp u.1 hmd_cM.hasMFDerivAt).congr_of_eventuallyEq hev2.symm
    exact (h1.mfderiv.symm).trans (hasMFDerivAt_id (I := 𝓡 m) (x := u.1)).mfderiv
  intro v
  have hval : (mfderiv (𝓡 m) (𝓡 m) (Subtype.val : U → M) (cU.symm (cU u)))
      (mfderiv (𝓡 m) (𝓡 m) cU.symm (cU u) (mfderiv (𝓡 m) (𝓡 m) cM u.1 v)) = v := by
    have h1 := congrArg (fun L => L (mfderiv (𝓡 m) (𝓡 m) cM u.1 v)) hcomp1
    have h2 := congrArg (fun L => L v) hcomp2
    change (mfderiv (𝓡 m) (𝓡 m) cM.symm (cM u.1)) (mfderiv (𝓡 m) (𝓡 m) cM u.1 v) = v at h2
    exact h1.symm.trans h2
  have hex : ∃ w, (mfderiv (𝓡 m) (𝓡 m) (Subtype.val : U → M) (cU.symm (cU u))) w = v := ⟨_, hval⟩
  rwa [hsymm_u] at hex

/-! ### Part 1: Induction on `n` for submersions `M → EuclideanSpace ℝ (Fin n)` -/

private lemma subtype_secondCountable {M : Type} [TopologicalSpace M] [SecondCountableTopology M]
    (P : M → Prop) : SecondCountableTopology {x : M // P x} :=
  Topology.IsInducing.subtypeVal.secondCountableTopology

theorem acyclic_of_submersion_euclid :
    ∀ (n m : ℕ) (M : Type)
      [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
      [ChartedSpace (EuclideanSpace ℝ (Fin m)) M] [IsManifold (𝓡 m) ∞ M]
      (f : M → EuclideanSpace ℝ (Fin n)),
      ContMDiff (𝓡 m) (𝓡 n) ∞ f →
      (∀ x, Function.Surjective (mfderiv (𝓡 m) (𝓡 n) f x)) →
      Function.Surjective f →
      (∀ y : EuclideanSpace ℝ (Fin n), Acyclic ({x : M // f x = y} : Type)) →
      Acyclic M
  | 0, m, M, _, _, _, _, _, f, _, _, _, hfib => by
    let e : M ≃ₜ {x : M // f x = (0 : EuclideanSpace ℝ (Fin 0))} :=
      { toFun := fun x => ⟨x, Subsingleton.elim _ _⟩
        invFun := Subtype.val
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun := continuous_id.subtype_mk _
        continuous_invFun := continuous_subtype_val }
    exact acyclic_of_homeomorph e (hfib 0)
  | n + 1, m, M, _, _, hSC, _, _, f, hf, hsub, hsurj, hfib => by
    -- First deduce `m ≠ 0` from surjectivity of `mfderiv f x₀ : ℝ^m → ℝ^{n+1}`
    cases m with
    | zero =>
      obtain ⟨x₀, _⟩ := hsurj 0
      obtain ⟨v, hv⟩ := hsub x₀ (EuclideanSpace.single (Fin.last n) (1 : ℝ))
      have hv0 : v = 0 := by
        have h : (v : EuclideanSpace ℝ (Fin 0)) = 0 := PiLp.ext fun i => Fin.elim0 i
        exact h
      rw [hv0, map_zero] at hv
      have hv' : (0 : EuclideanSpace ℝ (Fin (n + 1))) =
          EuclideanSpace.single (Fin.last n) (1 : ℝ) := hv
      have h1 := congrArg (fun u : EuclideanSpace ℝ (Fin (n + 1)) => u (Fin.last n)) hv'
      simp at h1
    | succ m' =>
      let projLast : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ :=
        LinearMap.toContinuousLinearMap
          { toFun := fun y => y (Fin.last n)
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl }
      let g : M → ℝ := fun x => f x (Fin.last n)
      have hg : ContMDiff (𝓡 (m' + 1)) 𝓘(ℝ, ℝ) ∞ g := projLast.contDiff.contMDiff.comp hf
      have hg_sub : ∀ x, Function.Surjective (mfderiv (𝓡 (m' + 1)) 𝓘(ℝ, ℝ) g x) := by
        intro x (r : ℝ)
        obtain ⟨v, hv⟩ := hsub x (r • EuclideanSpace.single (Fin.last n) (1 : ℝ))
        refine ⟨v, ?_⟩
        have hcomp := mfderiv_comp x ((projLast.contDiff (n := ∞)).contMDiff.mdifferentiable (by simp) (f x))
          (hf.mdifferentiable (by simp) x)
        have hproj_der : mfderiv (𝓡 (n + 1)) 𝓘(ℝ, ℝ) projLast (f x) = projLast := by
          rw [mfderiv_eq_fderiv]; exact projLast.fderiv
        change (mfderiv (𝓡 (m' + 1)) 𝓘(ℝ, ℝ) (projLast ∘ f) x) v = r
        rw [hcomp, ContinuousLinearMap.comp_apply, hv]
        have hval := congrArg (fun L => L (r • EuclideanSpace.single (Fin.last n) (1 : ℝ))) hproj_der
        change (mfderiv (𝓡 (n + 1)) 𝓘(ℝ, ℝ) projLast (f x))
            (r • EuclideanSpace.single (Fin.last n) (1 : ℝ)) =
          projLast (r • EuclideanSpace.single (Fin.last n) (1 : ℝ)) at hval
        rw [hval]
        change (r • EuclideanSpace.single (Fin.last n) (1 : ℝ)) (Fin.last n) = r
        simp [PiLp.smul_apply]
      apply acyclic_of_submersion_real g hg hg_sub
      intro t₀
      obtain ⟨cs, hman, hf'_md, hf'_sub, hf'_surj⟩ :=
        fiber_manifold_and_submersion f hf hsub hsurj t₀
      let F := {x : M // g x = t₀}
      let f' : F → EuclideanSpace ℝ (Fin n) :=
        fun p => WithLp.toLp 2 (fun i : Fin n => f p.1 i.castSucc)
      refine @acyclic_of_submersion_euclid n m' {x : M // g x = t₀}
        instTopologicalSpaceSubtype inferInstance
        (@subtype_secondCountable M _ hSC (fun x => g x = t₀))
        cs hman f' hf'_md hf'_sub hf'_surj ?_
      intro y
      let yExt : EuclideanSpace ℝ (Fin (n + 1)) :=
        WithLp.toLp 2 (Fin.snoc (fun i : Fin n => y i) t₀)
      let eFib : {p : F // f' p = y} ≃ₜ {x : M // f x = yExt} :=
        { toFun := fun p => ⟨p.1.1, by
            ext i
            refine Fin.lastCases ?_ ?_ i
            · change g p.1.1 = yExt (Fin.last n)
              rw [p.1.2]; simp [yExt]
            · intro j
              have hj := congrArg (fun u : EuclideanSpace ℝ (Fin n) => u j) p.2
              change f p.1.1 j.castSucc = y j at hj
              rw [hj]; simp [yExt, Fin.snoc_castSucc]⟩
          invFun := fun x => ⟨⟨x.1, by
            change f x.1 (Fin.last n) = t₀
            rw [x.2]; simp [yExt, Fin.snoc_last]⟩, by
            ext j
            change f x.1 j.castSucc = y j
            rw [x.2]; simp [yExt, Fin.snoc_castSucc]⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          continuous_toFun := by
            rw [continuous_induced_rng]
            change Continuous (fun p : {p : F // f' p = y} => p.1.1)
            exact continuous_subtype_val.comp continuous_subtype_val
          continuous_invFun := by
            rw [continuous_induced_rng]
            change Continuous (fun x : {x : M // f x = yExt} => (⟨x.1, _⟩ : F))
            rw [continuous_induced_rng]
            exact continuous_subtype_val }
      exact acyclic_of_homeomorph eFib (hfib yExt)

/-! ### Part 2: Open axis-aligned boxes and open subsets of `EuclideanSpace ℝ (Fin n)` -/

/-- Open axis-aligned box `∏ i, (a i, b i)` in `EuclideanSpace ℝ (Fin n)`. -/
def OpenBox {n : ℕ} (a b : Fin n → ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  { y | ∀ i, a i < y i ∧ y i < b i }

lemma isOpen_openBox {n : ℕ} (a b : Fin n → ℝ) : IsOpen (OpenBox a b) := by
  have heq : OpenBox a b = ⋂ i : Fin n,
      ((fun y : EuclideanSpace ℝ (Fin n) => y i) ⁻¹' Ioo (a i) (b i)) := by
    ext y; simp [OpenBox]
  rw [heq]
  exact isOpen_iInter_of_finite fun i => isOpen_Ioo.preimage (EuclideanSpace.proj i).continuous

lemma openBox_inter {n : ℕ} (a₁ b₁ a₂ b₂ : Fin n → ℝ) :
    OpenBox a₁ b₁ ∩ OpenBox a₂ b₂ = OpenBox (fun i => max (a₁ i) (a₂ i)) (fun i => min (b₁ i) (b₂ i)) := by
  ext y
  simp only [mem_inter_iff, OpenBox, mem_ofPred_eq, max_lt_iff, lt_min_iff]
  constructor
  · rintro ⟨h1, h2⟩ i; exact ⟨⟨(h1 i).1, (h2 i).1⟩, ⟨(h1 i).2, (h2 i).2⟩⟩
  · intro h; exact ⟨fun i => ⟨(h i).1.1, (h i).2.1⟩, fun i => ⟨(h i).1.2, (h i).2.2⟩⟩

/-- Coordinatewise diffeomorphism `t ↦ log((t - a)/(b - t))` from `OpenBox a b` onto `ℝ^n`. -/
def boxFwd {n : ℕ} (a b : Fin n → ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i => Real.log ((y i - a i) / (b i - y i)))

/-- Inverse coordinatewise diffeomorphism `s ↦ (a + b * exp s) / (1 + exp s)`. -/
def boxInv {n : ℕ} (a b : Fin n → ℝ) (z : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i => (a i + b i * Real.exp (z i)) / (1 + Real.exp (z i)))

lemma boxInv_mem_openBox {n : ℕ} {a b : Fin n → ℝ} (hab : ∀ i, a i < b i)
    (z : EuclideanSpace ℝ (Fin n)) :
    boxInv a b z ∈ OpenBox a b := by
  intro i
  have hexp : 0 < Real.exp (z i) := Real.exp_pos (z i)
  have hden : 0 < 1 + Real.exp (z i) := by linarith
  have hlt := hab i
  constructor
  · change a i < (a i + b i * Real.exp (z i)) / (1 + Real.exp (z i))
    rw [lt_div_iff₀ hden]; nlinarith
  · change (a i + b i * Real.exp (z i)) / (1 + Real.exp (z i)) < b i
    rw [div_lt_iff₀ hden]; nlinarith

lemma boxFwd_boxInv {n : ℕ} {a b : Fin n → ℝ} (hab : ∀ i, a i < b i)
    (z : EuclideanSpace ℝ (Fin n)) :
    boxFwd a b (boxInv a b z) = z := by
  ext i
  have hexp : 0 < Real.exp (z i) := Real.exp_pos (z i)
  have hden : (1 : ℝ) + Real.exp (z i) ≠ 0 := by linarith
  have hba : b i - a i ≠ 0 := ne_of_gt (sub_pos.mpr (hab i))
  change Real.log ((((a i + b i * Real.exp (z i)) / (1 + Real.exp (z i))) - a i) /
      (b i - ((a i + b i * Real.exp (z i)) / (1 + Real.exp (z i))))) = z i
  have hrat : (((a i + b i * Real.exp (z i)) / (1 + Real.exp (z i))) - a i) /
      (b i - ((a i + b i * Real.exp (z i)) / (1 + Real.exp (z i)))) = Real.exp (z i) := by
    have h1 : (a i + b i * Real.exp (z i)) / (1 + Real.exp (z i)) - a i =
        (b i - a i) * Real.exp (z i) / (1 + Real.exp (z i)) := by field_simp [hden]; ring
    have h2 : b i - (a i + b i * Real.exp (z i)) / (1 + Real.exp (z i)) =
        (b i - a i) / (1 + Real.exp (z i)) := by field_simp [hden]; ring
    rw [h1, h2, div_div_div_cancel_right₀ hden, mul_div_cancel_left₀ _ hba]
  rw [hrat, Real.log_exp]

lemma boxInv_boxFwd {n : ℕ} {a b : Fin n → ℝ} {y : EuclideanSpace ℝ (Fin n)}
    (hy : y ∈ OpenBox a b) :
    boxInv a b (boxFwd a b y) = y := by
  ext i
  have h1 : 0 < y i - a i := sub_pos.mpr (hy i).1
  have h2 : 0 < b i - y i := sub_pos.mpr (hy i).2
  have hpos : 0 < (y i - a i) / (b i - y i) := div_pos h1 h2
  have hba : b i - a i ≠ 0 := by linarith
  change (a i + b i * Real.exp (Real.log ((y i - a i) / (b i - y i)))) /
      (1 + Real.exp (Real.log ((y i - a i) / (b i - y i)))) = y i
  rw [Real.exp_log hpos]
  have hnum : a i + b i * ((y i - a i) / (b i - y i)) = y i * (b i - a i) / (b i - y i) := by
    field_simp [ne_of_gt h2]; ring
  have hden : 1 + (y i - a i) / (b i - y i) = (b i - a i) / (b i - y i) := by
    field_simp [ne_of_gt h2]; ring
  rw [hnum, hden, div_div_div_cancel_right₀ (ne_of_gt h2), mul_div_cancel_right₀ _ hba]

lemma boxFwd_contDiffOn {n : ℕ} (a b : Fin n → ℝ) :
    ContDiffOn ℝ ∞ (boxFwd a b) (OpenBox a b) := by
  have heq : boxFwd a b = (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm ∘
      fun y i => Real.log ((y i - a i) / (b i - y i)) := rfl
  rw [heq]
  refine (EuclideanSpace.equiv (Fin n) ℝ).symm.contDiff.comp_contDiffOn ?_
  rw [contDiffOn_pi]
  intro i y hy
  have hproj : ContDiffAt ℝ ∞ (fun u : EuclideanSpace ℝ (Fin n) => u i) y :=
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).contDiff.contDiffAt
  have hnum : ContDiffAt ℝ ∞ (fun u : EuclideanSpace ℝ (Fin n) => u i - a i) y :=
    hproj.sub contDiffAt_const
  have hden : ContDiffAt ℝ ∞ (fun u : EuclideanSpace ℝ (Fin n) => b i - u i) y :=
    contDiffAt_const.sub hproj
  have hdiv : ContDiffAt ℝ ∞ (fun u : EuclideanSpace ℝ (Fin n) => (u i - a i) / (b i - u i)) y :=
    hnum.div hden (ne_of_gt (sub_pos.mpr (hy i).2))
  have hne : (y i - a i) / (b i - y i) ≠ 0 :=
    ne_of_gt (div_pos (sub_pos.mpr (hy i).1) (sub_pos.mpr (hy i).2))
  exact (hdiv.log hne).contDiffWithinAt

lemma boxInv_contDiff {n : ℕ} (a b : Fin n → ℝ) :
    ContDiff ℝ ∞ (boxInv a b) := by
  have heq : boxInv a b = (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm ∘
      fun z i => (a i + b i * Real.exp (z i)) / (1 + Real.exp (z i)) := rfl
  rw [heq]
  refine (EuclideanSpace.equiv (Fin n) ℝ).symm.contDiff.comp ?_
  rw [contDiff_pi]
  intro i
  have hproj : ContDiff ℝ ∞ (fun z : EuclideanSpace ℝ (Fin n) => z i) :=
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).contDiff
  have hexp : ContDiff ℝ ∞ (fun z : EuclideanSpace ℝ (Fin n) => Real.exp (z i)) :=
    Real.contDiff_exp.comp hproj
  exact (contDiff_const.add (contDiff_const.mul hexp)).div (contDiff_const.add hexp)
    (fun z => by linarith [Real.exp_pos (z i)])

lemma boxFwd_fderiv_surjective {n : ℕ} {a b : Fin n → ℝ} (hab : ∀ i, a i < b i)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ OpenBox a b) :
    Function.Surjective (fderiv ℝ (boxFwd a b) y) := by
  have hcd_fwd : DifferentiableAt ℝ (boxFwd a b) y :=
    ((boxFwd_contDiffOn a b).contDiffAt ((isOpen_openBox a b).mem_nhds hy)).differentiableAt (by simp)
  have hcd_inv : DifferentiableAt ℝ (boxInv a b) (boxFwd a b y) :=
    (boxInv_contDiff a b).differentiable (by simp) _
  have hev : (boxFwd a b ∘ boxInv a b) =ᶠ[nhds (boxFwd a b y)] id :=
    Filter.Eventually.of_forall fun z => boxFwd_boxInv hab z
  have hcomp : HasFDerivAt (boxFwd a b ∘ boxInv a b)
      ((fderiv ℝ (boxFwd a b) y).comp (fderiv ℝ (boxInv a b) (boxFwd a b y))) (boxFwd a b y) := by
    have h1 : HasFDerivAt (boxFwd a b) (fderiv ℝ (boxFwd a b) y) (boxInv a b (boxFwd a b y)) := by
      rw [boxInv_boxFwd hy]; exact hcd_fwd.hasFDerivAt
    exact h1.comp (boxFwd a b y) hcd_inv.hasFDerivAt
  have hid : (fderiv ℝ (boxFwd a b) y).comp (fderiv ℝ (boxInv a b) (boxFwd a b y)) =
      ContinuousLinearMap.id ℝ _ :=
    hcomp.unique ((hasFDerivAt_id _).congr_of_eventuallyEq hev)
  intro w
  exact ⟨fderiv ℝ (boxInv a b) (boxFwd a b y) w, congrArg (fun L => L w) hid⟩

lemma acyclic_euclid (n : ℕ) : Acyclic (EuclideanSpace ℝ (Fin n)) := by
  let p : C(EuclideanSpace ℝ (Fin n), PUnit) := toPUnit _
  let q : C(PUnit, EuclideanSpace ℝ (Fin n)) := ⟨fun _ => 0, continuous_const⟩
  let H : ContinuousMap.Homotopy (q.comp p) (ContinuousMap.id _) :=
    { toFun := fun s => (s.1 : ℝ) • s.2
      continuous_toFun := (continuous_subtype_val.comp continuous_fst).smul continuous_snd
      map_zero_left := fun x => by simp [q, p]
      map_one_left := fun x => by simp }
  have hpq : p.comp q = ContinuousMap.id PUnit := by ext _
  refine acyclic_of_homotopyEquiv p q H (by rw [hpq]; exact ContinuousMap.Homotopy.refl _) ?_
  rw [acyclic_iff]
  refine ⟨⟨PUnit.unit⟩, fun k => ⟨fun a b => ?_⟩⟩
  have h0 : ∀ x : Htilde k PUnit, x = 0 := by
    rintro ⟨x, hx⟩
    apply Subtype.ext
    have hid : toPUnit PUnit = ContinuousMap.id PUnit := by ext _
    rw [LinearMap.mem_ker, hid, HconcMap_id] at hx
    exact hx
  rw [h0 a, h0 b]

/-- For a surjective smooth submersion `f : M → EuclideanSpace ℝ (Fin n)` with acyclic fibers,
`restrictMap f (OpenBox a b)` induces a homology isomorphism in every degree. -/
lemma isIso_of_openBox {m n : ℕ} {M : Type}
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) M] [IsManifold (𝓡 m) ∞ M]
    (f : M → EuclideanSpace ℝ (Fin n)) (hf : ContMDiff (𝓡 m) (𝓡 n) ∞ f)
    (hsub : ∀ x, Function.Surjective (mfderiv (𝓡 m) (𝓡 n) f x))
    (hsurj : Function.Surjective f)
    (hfib : ∀ y : EuclideanSpace ℝ (Fin n), Acyclic ({x : M // f x = y} : Type))
    (a b : Fin n → ℝ) :
    ∀ k, IsIso (hmap k (restrictMap ⟨f, hf.continuous⟩ (OpenBox a b))) := by
  by_cases hab : ∀ i, a i < b i
  · let Q : Set (EuclideanSpace ℝ (Fin n)) := OpenBox a b
    let U : TopologicalSpace.Opens M := ⟨f ⁻¹' Q, (isOpen_openBox a b).preimage hf.continuous⟩
    let φ : U → EuclideanSpace ℝ (Fin n) := fun u => boxFwd a b (f u.1)
    have hφ_md : ContMDiff (𝓡 m) (𝓡 n) ∞ φ := by
      have hbf_md : ContMDiffOn (𝓡 n) (𝓡 n) ∞ (boxFwd a b) Q :=
        contMDiffOn_iff_contDiffOn.mpr (boxFwd_contDiffOn a b)
      have hfu : ContMDiff (𝓡 m) (𝓡 n) ∞ (fun u : U => f u.1) :=
        hf.comp (opens_val_contMDiff U)
      exact hbf_md.comp_contMDiff hfu (fun u => u.2)
    have hφ_sub : ∀ u : U, Function.Surjective (mfderiv (𝓡 m) (𝓡 n) φ u) := by
      intro u w
      obtain ⟨w₁, hw₁⟩ := boxFwd_fderiv_surjective hab u.2 w
      obtain ⟨v₁, hv₁⟩ := hsub u.1 w₁
      obtain ⟨v, hv⟩ := opens_val_mfderiv_surjective U u v₁
      refine ⟨v, ?_⟩
      have hmd1 : MDifferentiableAt (𝓡 m) (𝓡 m) (Subtype.val : U → M) u :=
        (opens_val_contMDiff U).mdifferentiable (by simp) u
      have hmd2 : MDifferentiableAt (𝓡 m) (𝓡 n) f u.1 := hf.mdifferentiable (by simp) u.1
      have hmd3 : MDifferentiableAt (𝓡 n) (𝓡 n) (boxFwd a b) (f u.1) :=
        ((contMDiffOn_iff_contDiffOn.mpr (boxFwd_contDiffOn a b)).contMDiffAt
          ((isOpen_openBox a b).mem_nhds u.2)).mdifferentiableAt (by simp)
      have hcomp1 := mfderiv_comp u hmd2 hmd1
      have hcomp2 := mfderiv_comp u hmd3 (hmd2.comp u hmd1)
      change (mfderiv (𝓡 m) (𝓡 n) (boxFwd a b ∘ (f ∘ (Subtype.val : U → M))) u) v = w
      rw [hcomp2, hcomp1]
      simp only [ContinuousLinearMap.comp_apply, hv, hv₁]
      have hfeq : mfderiv (𝓡 n) (𝓡 n) (boxFwd a b) (f u.1) = fderiv ℝ (boxFwd a b) (f u.1) :=
        mfderiv_eq_fderiv
      exact (congrArg (fun L => L w₁) hfeq).trans hw₁
    have hφ_surj : Function.Surjective φ := by
      intro z
      obtain ⟨x, hx⟩ := hsurj (boxInv a b z)
      have hxQ : x ∈ f ⁻¹' Q := by show f x ∈ OpenBox a b; rw [hx]; exact boxInv_mem_openBox hab z
      exact ⟨⟨x, hxQ⟩, by change boxFwd a b (f x) = z; rw [hx, boxFwd_boxInv hab z]⟩
    have hφ_fib : ∀ z : EuclideanSpace ℝ (Fin n), Acyclic ({u : U // φ u = z} : Type) := by
      intro z
      let eFib : {u : U // φ u = z} ≃ₜ {x : M // f x = boxInv a b z} :=
        { toFun := fun u => ⟨u.1.1,
            (boxInv_boxFwd u.1.2).symm.trans (congrArg (boxInv a b) u.2)⟩
          invFun := fun x => ⟨⟨x.1, by show f x.1 ∈ Q; rw [x.2]; exact boxInv_mem_openBox hab z⟩,
            by change boxFwd a b (f x.1) = z; rw [x.2, boxFwd_boxInv hab z]⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
          continuous_invFun := Continuous.subtype_mk
            (continuous_subtype_val.subtype_mk fun x => by
              show f x.1 ∈ Q; rw [x.2]; exact boxInv_mem_openBox hab z)
            (fun x => by change boxFwd a b (f x.1) = z; rw [x.2, boxFwd_boxInv hab z]) }
      exact acyclic_of_homeomorph eFib (hfib (boxInv a b z))
    have hU_ac : Acyclic (U : Type) :=
      acyclic_of_submersion_euclid n m U φ hφ_md hφ_sub hφ_surj hφ_fib
    have hQ_ac : Acyclic (Q : Type) := by
      let eQ : Q ≃ₜ EuclideanSpace ℝ (Fin n) :=
        { toFun := fun y => boxFwd a b y.1
          invFun := fun z => ⟨boxInv a b z, boxInv_mem_openBox hab z⟩
          left_inv := fun y => Subtype.ext (boxInv_boxFwd y.2)
          right_inv := fun z => boxFwd_boxInv hab z
          continuous_toFun := (boxFwd_contDiffOn a b).continuousOn.comp_continuous
            continuous_subtype_val (fun y => y.2)
          continuous_invFun := (boxInv_contDiff a b).continuous.subtype_mk _ }
      exact acyclic_of_homeomorph eQ (acyclic_euclid n)
    intro k
    exact isIso_of_acyclic (restrictMap ⟨f, hf.continuous⟩ Q) hU_ac hQ_ac k
  · push Not at hab
    obtain ⟨i₀, hi₀⟩ := hab
    have hQempty : IsEmpty (OpenBox a b : Set (EuclideanSpace ℝ (Fin n))) :=
      ⟨fun ⟨y, hy⟩ => by linarith [(hy i₀).1, (hy i₀).2]⟩
    have hUempty : IsEmpty ((⟨f, hf.continuous⟩ : C(M, _)) ⁻¹' OpenBox a b : Set M) :=
      ⟨fun ⟨x, hx⟩ => hQempty.elim ⟨f x, hx⟩⟩
    intro k
    exact isIso_of_empty (restrictMap ⟨f, hf.continuous⟩ (OpenBox a b)) hUempty hQempty k

/-- For every open set `V ⊆ EuclideanSpace ℝ (Fin n)`, `restrictMap f V` induces a homology iso. -/
theorem isIso_of_open_euclid {m n : ℕ} {M : Type}
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) M] [IsManifold (𝓡 m) ∞ M]
    (f : M → EuclideanSpace ℝ (Fin n)) (hf : ContMDiff (𝓡 m) (𝓡 n) ∞ f)
    (hsub : ∀ x, Function.Surjective (mfderiv (𝓡 m) (𝓡 n) f x))
    (hsurj : Function.Surjective f)
    (hfib : ∀ y : EuclideanSpace ℝ (Fin n), Acyclic ({x : M // f x = y} : Type))
    (V : Set (EuclideanSpace ℝ (Fin n))) (hV : IsOpen V) :
    ∀ k, IsIso (hmap k (restrictMap ⟨f, hf.continuous⟩ V)) := by
  let fc : C(M, EuclideanSpace ℝ (Fin n)) := ⟨f, hf.continuous⟩
  -- Step 1: Finite unions of open boxes induce homology isomorphisms
  have hfin : ∀ (r : ℕ) (A B : Fin r → Fin n → ℝ),
      ∀ k, IsIso (hmap k (restrictMap fc (⋃ j : Fin r, OpenBox (A j) (B j)))) := by
    intro r
    induction r with
    | zero =>
      intro A B k
      have hemp : IsEmpty ((⋃ j : Fin 0, OpenBox (A j) (B j)) : Set (EuclideanSpace ℝ (Fin n))) :=
        ⟨fun ⟨_, hy⟩ => by simp at hy⟩
      have hemp' : IsEmpty (fc ⁻¹' (⋃ j : Fin 0, OpenBox (A j) (B j)) : Set M) :=
        ⟨fun ⟨x, hx⟩ => hemp.elim ⟨f x, hx⟩⟩
      exact isIso_of_empty _ hemp' hemp k
    | succ r ih =>
      intro A B
      let W : Set (EuclideanSpace ℝ (Fin n)) := ⋃ j : Fin (r + 1), OpenBox (A j) (B j)
      let U₁ : Set (EuclideanSpace ℝ (Fin n)) := ⋃ j : Fin r, OpenBox (A j.castSucc) (B j.castSucc)
      let U₂ : Set (EuclideanSpace ℝ (Fin n)) := OpenBox (A (Fin.last r)) (B (Fin.last r))
      let U₁W : Set W := { y | y.1 ∈ U₁ }
      let U₂W : Set W := { y | y.1 ∈ U₂ }
      have hU₁_open : IsOpen U₁ := isOpen_iUnion fun j => isOpen_openBox _ _
      have hU₂_open : IsOpen U₂ := isOpen_openBox _ _
      have hcov : U₁W ∪ U₂W = Set.univ := by
        ext ⟨y, hy⟩
        simp only [mem_union, mem_univ, iff_true, U₁W, U₂W, mem_ofPred_eq]
        obtain ⟨j, hj⟩ := mem_iUnion.mp hy
        exact Fin.lastCases (fun hj => Or.inr hj)
          (fun j' hj => Or.inl (mem_iUnion.mpr ⟨j', hj⟩)) j hj
      -- Transfer `IsIso` to `U₁W`, `U₂W`, and `U₁W ∩ U₂W`
      have htransfer : ∀ (S : Set (EuclideanSpace ℝ (Fin n))) (SW : Set W)
          (_hSW : ∀ y : W, y ∈ SW ↔ y.1 ∈ S) (_hS_sub : S ⊆ W)
          (_hisoS : ∀ k, IsIso (hmap k (restrictMap fc S))),
          ∀ k, IsIso (hmap k (restrictMap (restrictMap fc W) SW)) := by
        intro S SW hSW hS_sub hisoS
        let eA : (restrictMap fc W ⁻¹' SW : Set (fc ⁻¹' W : Set M)) ≃ₜ (fc ⁻¹' S : Set M) :=
          { toFun := fun x => ⟨x.1.1, (hSW ⟨f x.1.1, x.1.2⟩).mp x.2⟩
            invFun := fun x => ⟨⟨x.1, hS_sub x.2⟩, (hSW ⟨f x.1, hS_sub x.2⟩).mpr x.2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl
            continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
            continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
        let eB : (SW : Set W) ≃ₜ (S : Set (EuclideanSpace ℝ (Fin n))) :=
          { toFun := fun y => ⟨y.1.1, (hSW y.1).mp y.2⟩
            invFun := fun y => ⟨⟨y.1, hS_sub y.2⟩, (hSW ⟨y.1, hS_sub y.2⟩).mpr y.2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl
            continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
            continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
        exact isIso_of_homeomorph_conj (restrictMap (restrictMap fc W) SW) (restrictMap fc S)
          eA eB (fun _ => rfl) hisoS
      have hU₁W_iso : ∀ k, IsIso (hmap k (restrictMap (restrictMap fc W) U₁W)) :=
        htransfer U₁ U₁W (fun _ => Iff.rfl)
          (fun y hy => by obtain ⟨j, hj⟩ := mem_iUnion.mp hy; exact mem_iUnion.mpr ⟨j.castSucc, hj⟩)
          (ih (fun j => A j.castSucc) (fun j => B j.castSucc))
      have hU₂W_iso : ∀ k, IsIso (hmap k (restrictMap (restrictMap fc W) U₂W)) :=
        htransfer U₂ U₂W (fun _ => Iff.rfl)
          (fun y hy => mem_iUnion.mpr ⟨Fin.last r, hy⟩)
          (isIso_of_openBox f hf hsub hsurj hfib _ _)
      have hInter_eq : U₁ ∩ U₂ =
          ⋃ j : Fin r, OpenBox (fun i => max (A j.castSucc i) (A (Fin.last r) i))
            (fun i => min (B j.castSucc i) (B (Fin.last r) i)) := by
        ext y
        simp only [mem_inter_iff, U₁, U₂, mem_iUnion]
        constructor
        · rintro ⟨⟨j, hj⟩, hlast⟩
          exact ⟨j, by rw [← openBox_inter]; exact ⟨hj, hlast⟩⟩
        · rintro ⟨j, hj⟩
          rw [← openBox_inter] at hj
          exact ⟨⟨j, hj.1⟩, hj.2⟩
      have hInter_iso : ∀ k, IsIso (hmap k (restrictMap (restrictMap fc W) (U₁W ∩ U₂W))) := by
        have hiso_int : ∀ k, IsIso (hmap k (restrictMap fc (U₁ ∩ U₂))) := by
          rw [hInter_eq]
          exact ih (fun j i => max (A j.castSucc i) (A (Fin.last r) i))
            (fun j i => min (B j.castSucc i) (B (Fin.last r) i))
        exact htransfer (U₁ ∩ U₂) (U₁W ∩ U₂W) (fun _ => Iff.rfl)
          (fun y hy => mem_iUnion.mpr ⟨Fin.last r, hy.2⟩) hiso_int
      exact isIso_of_open_cover (restrictMap fc W)
        (hU₁_open.preimage continuous_subtype_val)
        (hU₂_open.preimage continuous_subtype_val)
        hcov hU₁W_iso hU₂W_iso hInter_iso
  -- Step 2: Exhaust open `V ⊆ ℝ^n` by rational open boxes
  let RatBox := (Fin n → ℚ) × (Fin n → ℚ)
  let boxOf : RatBox → Set (EuclideanSpace ℝ (Fin n)) :=
    fun pq => OpenBox (fun i => (pq.1 i : ℝ)) (fun i => (pq.2 i : ℝ))
  let Good : Set RatBox := { pq | boxOf pq ⊆ V }
  have hcover_V : ⋃ pq ∈ Good, boxOf pq = V := by
    ext y
    constructor
    · rintro hy
      obtain ⟨pq, hpq, hyb⟩ := mem_iUnion₂.mp hy
      exact hpq hyb
    · intro hyV
      obtain ⟨ε, hεpos, hεsub⟩ := Metric.isOpen_iff.mp hV y hyV
      let r : ℝ := ε / (Real.sqrt (n : ℝ) + 1)
      have hrpos : 0 < r := div_pos hεpos (by positivity)
      have hex_q : ∀ i : Fin n, ∃ p q : ℚ, (p : ℝ) < y i ∧ y i < (q : ℝ) ∧
          (y i - (p : ℝ)) < r ∧ ((q : ℝ) - y i) < r := by
        intro i
        obtain ⟨p, hp1, hp2⟩ := exists_rat_btwn (show y i - r < y i by linarith)
        obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show y i < y i + r by linarith)
        exact ⟨p, q, hp2, hq1, by linarith, by linarith⟩
      choose p q hp1 hq1 hp2 hq2 using hex_q
      refine mem_iUnion₂.mpr ⟨(p, q), ?_, fun i => ⟨hp1 i, hq1 i⟩⟩
      intro z hz
      apply hεsub
      rw [Metric.mem_ball, dist_eq_norm]
      have hcoord : ∀ i : Fin n, |z i - y i| ≤ r := by
        intro i
        rw [abs_le]
        exact ⟨by linarith [(hz i).1, hp2 i], by linarith [(hz i).2, hq2 i]⟩
      have hnorm : ‖z - y‖ ≤ Real.sqrt (n : ℝ) * r := by
        rw [EuclideanSpace.norm_eq]
        calc √(∑ i : Fin n, ‖(z - y) i‖ ^ 2)
            ≤ √(∑ _i : Fin n, r ^ 2) := by
              apply Real.sqrt_le_sqrt
              refine Finset.sum_le_sum fun i _ => ?_
              rw [PiLp.sub_apply, Real.norm_eq_abs]
              exact pow_le_pow_left₀ (abs_nonneg _) (hcoord i) 2
          _ = √((n : ℝ) * r ^ 2) := by simp [Finset.sum_const, nsmul_eq_mul]
          _ = Real.sqrt (n : ℝ) * r := by
              rw [Real.sqrt_mul (Nat.cast_nonneg n), Real.sqrt_sq (le_of_lt hrpos)]
      have hlt : Real.sqrt (n : ℝ) * r < ε := by
        have hpos : 0 < Real.sqrt (n : ℝ) + 1 := by positivity
        show Real.sqrt (n : ℝ) * (ε / (Real.sqrt (n : ℝ) + 1)) < ε
        rw [mul_div_assoc', div_lt_iff₀ hpos]
        nlinarith [Real.sqrt_nonneg (n : ℝ)]
      linarith
  by_cases hGne : Good.Nonempty
  · have hGcount : Good.Countable := Set.to_countable Good
    obtain ⟨e, he_range⟩ := hGcount.exists_eq_range hGne
    let Wseq : ℕ → Set (EuclideanSpace ℝ (Fin n)) :=
      fun r => ⋃ j : Fin r, boxOf (e j)
    let WseqV : ℕ → Set V := fun r => { y | y.1 ∈ Wseq r }
    have hWseq_sub : ∀ r, Wseq r ⊆ V := by
      intro r y hy
      obtain ⟨j, hj⟩ := mem_iUnion.mp hy
      have hej : e j.1 ∈ Good := by rw [he_range]; exact mem_range_self j.1
      exact hej hj
    have hWseqV_open : ∀ r, IsOpen (WseqV r) := fun r =>
      (isOpen_iUnion fun j => isOpen_openBox _ _).preimage continuous_subtype_val
    have hWseqV_mono : Monotone WseqV := by
      intro r₁ r₂ hle y hy
      obtain ⟨j, hj⟩ := mem_iUnion.mp hy
      exact mem_iUnion.mpr ⟨⟨j.1, lt_of_lt_of_le j.2 hle⟩, hj⟩
    have hWseqV_cov : ⋃ r : ℕ, WseqV r = Set.univ := by
      ext ⟨y, hy⟩
      simp only [mem_iUnion, mem_univ, iff_true, WseqV, mem_ofPred_eq, Wseq]
      rw [← hcover_V] at hy
      obtain ⟨pq, hpq, hyb⟩ := mem_iUnion₂.mp hy
      rw [he_range] at hpq
      obtain ⟨j, rfl⟩ := hpq
      exact ⟨j + 1, ⟨j, Nat.lt_succ_self j⟩, hyb⟩
    have hWseqV_iso : ∀ r k, IsIso (hmap k (restrictMap (restrictMap fc V) (WseqV r))) := by
      intro r
      let eA : (restrictMap fc V ⁻¹' WseqV r : Set (fc ⁻¹' V : Set M)) ≃ₜ (fc ⁻¹' Wseq r : Set M) :=
        { toFun := fun x => ⟨x.1.1, x.2⟩
          invFun := fun x => ⟨⟨x.1, hWseq_sub r x.2⟩, x.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
          continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
      let eB : (WseqV r : Set V) ≃ₜ (Wseq r : Set (EuclideanSpace ℝ (Fin n))) :=
        { toFun := fun y => ⟨y.1.1, y.2⟩
          invFun := fun y => ⟨⟨y.1, hWseq_sub r y.2⟩, y.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
          continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
      exact isIso_of_homeomorph_conj (restrictMap (restrictMap fc V) (WseqV r))
        (restrictMap fc (Wseq r)) eA eB (fun _ => rfl)
        (hfin r (fun j i => ((e j).1 i : ℝ)) (fun j i => ((e j).2 i : ℝ)))
    exact fun k => isIso_of_monotone_open_cover (restrictMap fc V) WseqV
      hWseqV_open hWseqV_mono hWseqV_cov k (fun r => hWseqV_iso r k)
  · rw [Set.not_nonempty_iff_eq_empty] at hGne
    have hVempty : V = ∅ := by rw [← hcover_V, hGne]; simp
    have hVemp : IsEmpty (V : Set (EuclideanSpace ℝ (Fin n))) := ⟨fun ⟨y, hy⟩ => by rw [hVempty] at hy; exact hy⟩
    have hUemp : IsEmpty (fc ⁻¹' V : Set M) := ⟨fun ⟨x, hx⟩ => hVemp.elim ⟨f x, hx⟩⟩
    intro k
    exact isIso_of_empty (restrictMap fc V) hUemp hVemp k

/-! ### Part 3: Main Theorem `OMA.S_mo_416713.main` -/

theorem main_proof :
    ∀ (m n : ℕ)
      (X : Type) [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
        [ChartedSpace (EuclideanSpace ℝ (Fin m)) X]
        [IsManifold (𝓡 m) ∞ X] [ConnectedSpace X]
      (Y : Type) [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
        [ChartedSpace (EuclideanSpace ℝ (Fin n)) Y]
        [IsManifold (𝓡 n) ∞ Y] [ConnectedSpace Y]
      (f : X → Y) (hf : ContMDiff (𝓡 m) (𝓡 n) ∞ f),
      (∀ x, Function.Surjective (mfderiv (𝓡 m) (𝓡 n) f x)) →
      Function.Surjective f →
      (∀ (y : Y) (k : ℕ),
        IsIso
          (hmap k (⟨fun _ : {x : X // f x = y} => PUnit.unit, continuous_const⟩ :
            C({x : X // f x = y}, PUnit)))) →
      ∀ k : ℕ, IsIso (hmap k (⟨f, hf.continuous⟩ : C(X, Y))) := by
  intro m n X _ _ _ _ _ _ Y _ _ _ _ _ _ f hf hsub hsurj hfib
  let fc : C(X, Y) := ⟨f, hf.continuous⟩
  -- For every `y₀ : Y`, find an open chart-box `B y₀ ∋ y₀` such that EVERY open `U ⊆ B y₀` has `IsIso`
  have hex_good : ∀ y₀ : Y, ∃ B : Set Y, IsOpen B ∧ y₀ ∈ B ∧
      ∀ U : Set Y, IsOpen U → U ⊆ B → ∀ k, IsIso (hmap k (restrictMap fc U)) := by
    intro y₀
    let cY := chartAt (EuclideanSpace ℝ (Fin n)) y₀
    have hy₀_src : y₀ ∈ cY.source := mem_chart_source _ y₀
    have hy₀_tgt : cY y₀ ∈ cY.target := cY.map_source hy₀_src
    obtain ⟨ε, hεpos, hεsub⟩ := Metric.isOpen_iff.mp cY.open_target (cY y₀) hy₀_tgt
    let r : ℝ := ε / (Real.sqrt (n : ℝ) + 1)
    have hrpos : 0 < r := div_pos hεpos (by positivity)
    let a : Fin n → ℝ := fun i => cY y₀ i - r
    let b : Fin n → ℝ := fun i => cY y₀ i + r
    have hab : ∀ i, a i < b i := fun i => by show cY y₀ i - r < cY y₀ i + r; linarith
    have hbox_sub : OpenBox a b ⊆ cY.target := by
      intro z hz
      apply hεsub
      rw [Metric.mem_ball, dist_eq_norm]
      have hcoord : ∀ i : Fin n, |z i - cY y₀ i| ≤ r := fun i =>
        abs_le.mpr ⟨by have := (hz i).1; dsimp only [a] at this; linarith,
          by have := (hz i).2; dsimp only [b] at this; linarith⟩
      have hnorm : ‖z - cY y₀‖ ≤ Real.sqrt (n : ℝ) * r := by
        rw [EuclideanSpace.norm_eq]
        calc √(∑ i : Fin n, ‖(z - cY y₀) i‖ ^ 2)
            ≤ √(∑ _i : Fin n, r ^ 2) := by
              apply Real.sqrt_le_sqrt
              refine Finset.sum_le_sum fun i _ => ?_
              rw [PiLp.sub_apply, Real.norm_eq_abs]
              exact pow_le_pow_left₀ (abs_nonneg _) (hcoord i) 2
          _ = √((n : ℝ) * r ^ 2) := by simp [Finset.sum_const, nsmul_eq_mul]
          _ = Real.sqrt (n : ℝ) * r := by
              rw [Real.sqrt_mul (Nat.cast_nonneg n), Real.sqrt_sq (le_of_lt hrpos)]
      have hlt : Real.sqrt (n : ℝ) * r < ε := by
        have hpos : 0 < Real.sqrt (n : ℝ) + 1 := by positivity
        show Real.sqrt (n : ℝ) * (ε / (Real.sqrt (n : ℝ) + 1)) < ε
        rw [mul_div_assoc', div_lt_iff₀ hpos]
        nlinarith [Real.sqrt_nonneg (n : ℝ)]
      linarith
    let B : Set Y := cY.source ∩ cY ⁻¹' OpenBox a b
    have hB_open : IsOpen B :=
      cY.continuousOn_toFun.isOpen_inter_preimage cY.open_source (isOpen_openBox a b)
    have hy₀_B : y₀ ∈ B := ⟨hy₀_src, fun i => ⟨by show cY y₀ i - r < cY y₀ i; linarith,
      by show cY y₀ i < cY y₀ i + r; linarith⟩⟩
    let UB : TopologicalSpace.Opens X := ⟨f ⁻¹' B, hB_open.preimage hf.continuous⟩
    let φ : UB → EuclideanSpace ℝ (Fin n) := fun u => boxFwd a b (cY (f u.1))
    have hφ_md : ContMDiff (𝓡 m) (𝓡 n) ∞ φ := by
      have hbf_md : ContMDiffOn (𝓡 n) (𝓡 n) ∞ (boxFwd a b) (OpenBox a b) :=
        contMDiffOn_iff_contDiffOn.mpr (boxFwd_contDiffOn a b)
      have hcY_md : ContMDiffOn (𝓡 n) (𝓡 n) ∞ cY cY.source := contMDiffOn_chart
      have hfu : ContMDiff (𝓡 m) (𝓡 n) ∞ (fun u : UB => f u.1) :=
        hf.comp (opens_val_contMDiff UB)
      have hcYfu : ContMDiff (𝓡 m) (𝓡 n) ∞ (fun u : UB => cY (f u.1)) :=
        hcY_md.comp_contMDiff hfu (fun u => u.2.1)
      exact hbf_md.comp_contMDiff hcYfu (fun u => u.2.2)
    have hφ_sub : ∀ u : UB, Function.Surjective (mfderiv (𝓡 m) (𝓡 n) φ u) := by
      intro u w
      obtain ⟨w₁, hw₁⟩ := boxFwd_fderiv_surjective hab u.2.2 w
      have hcY_inv : MDifferentiableAt (𝓡 n) (𝓡 n) cY.symm (cY (f u.1)) :=
        (contMDiffOn_chart_symm (I := 𝓡 n) (x := y₀) (n := ∞)).mdifferentiableOn (by simp)
          |>.mdifferentiableAt (cY.open_target.mem_nhds (cY.map_source u.2.1))
      have hcY_md : MDifferentiableAt (𝓡 n) (𝓡 n) cY (f u.1) :=
        (contMDiffOn_chart (I := 𝓡 n) (x := y₀) (n := ∞)).mdifferentiableOn (by simp)
          |>.mdifferentiableAt (cY.open_source.mem_nhds u.2.1)
      have hcY_surj : Function.Surjective (mfderiv (𝓡 n) (𝓡 n) cY (f u.1)) := by
        intro z
        refine ⟨mfderiv (𝓡 n) (𝓡 n) cY.symm (cY (f u.1)) z, ?_⟩
        have hcomp := mfderiv_comp (cY (f u.1)) (by rw [cY.left_inv u.2.1]; exact hcY_md) hcY_inv
        have hev : (cY ∘ cY.symm) =ᶠ[nhds (cY (f u.1))] id := by
          filter_upwards [cY.open_target.mem_nhds (cY.map_source u.2.1)] with v hv
          exact cY.right_inv hv
        have hid : mfderiv (𝓡 n) (𝓡 n) (cY ∘ cY.symm) (cY (f u.1)) =
            ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) := by
          rw [mfderiv_eq_fderiv]
          exact ((hasFDerivAt_id _).congr_of_eventuallyEq hev).fderiv
        rw [cY.left_inv u.2.1] at hcomp
        have h1 := congrArg (fun L => L z) (hcomp.symm.trans hid)
        exact h1
      obtain ⟨w₂, hw₂⟩ := hcY_surj w₁
      obtain ⟨v₁, hv₁⟩ := hsub u.1 w₂
      obtain ⟨v, hv⟩ := opens_val_mfderiv_surjective UB u v₁
      refine ⟨v, ?_⟩
      have hmd1 : MDifferentiableAt (𝓡 m) (𝓡 m) (Subtype.val : UB → X) u :=
        (opens_val_contMDiff UB).mdifferentiable (by simp) u
      have hmd2 : MDifferentiableAt (𝓡 m) (𝓡 n) f u.1 := hf.mdifferentiable (by simp) u.1
      have hmd3 : MDifferentiableAt (𝓡 n) (𝓡 n) (boxFwd a b) (cY (f u.1)) :=
        ((contMDiffOn_iff_contDiffOn.mpr (boxFwd_contDiffOn a b)).contMDiffAt
          ((isOpen_openBox a b).mem_nhds u.2.2)).mdifferentiableAt (by simp)
      have h1 := hmd2.hasMFDerivAt.comp u hmd1.hasMFDerivAt
      have h2 := hcY_md.hasMFDerivAt.comp u h1
      have h3 := hmd3.hasMFDerivAt.comp u h2
      have hval := congrArg (fun L => L v) h3.mfderiv
      change (mfderiv (𝓡 m) (𝓡 n) φ u) v =
        (mfderiv (𝓡 n) (𝓡 n) (boxFwd a b) (cY (f u.1)))
          ((mfderiv (𝓡 n) (𝓡 n) cY (f u.1))
            ((mfderiv (𝓡 m) (𝓡 n) f u.1)
              ((mfderiv (𝓡 m) (𝓡 m) (Subtype.val : UB → X) u) v))) at hval
      rw [hval, hv, hv₁, hw₂]
      have hfeq : mfderiv (𝓡 n) (𝓡 n) (boxFwd a b) (cY (f u.1)) = fderiv ℝ (boxFwd a b) (cY (f u.1)) :=
        mfderiv_eq_fderiv
      exact (congrArg (fun L => L w₁) hfeq).trans hw₁
    have hφ_surj : Function.Surjective φ := by
      intro z
      let y := cY.symm (boxInv a b z)
      have hy_tgt : boxInv a b z ∈ cY.target := hbox_sub (boxInv_mem_openBox hab z)
      have hyB : y ∈ B := ⟨cY.map_target hy_tgt, by
        show cY (cY.symm (boxInv a b z)) ∈ OpenBox a b
        rw [cY.right_inv hy_tgt]; exact boxInv_mem_openBox hab z⟩
      obtain ⟨x, hx⟩ := hsurj y
      refine ⟨⟨x, by show f x ∈ B; rw [hx]; exact hyB⟩, ?_⟩
      change boxFwd a b (cY (f x)) = z
      rw [hx, show cY y = boxInv a b z from cY.right_inv hy_tgt, boxFwd_boxInv hab z]
    have hφ_fib : ∀ z : EuclideanSpace ℝ (Fin n), Acyclic ({u : UB // φ u = z} : Type) := by
      intro z
      let y := cY.symm (boxInv a b z)
      have hy_tgt : boxInv a b z ∈ cY.target := hbox_sub (boxInv_mem_openBox hab z)
      have hyB : y ∈ B := ⟨cY.map_target hy_tgt, by
        show cY (cY.symm (boxInv a b z)) ∈ OpenBox a b
        rw [cY.right_inv hy_tgt]; exact boxInv_mem_openBox hab z⟩
      let eFib : {u : UB // φ u = z} ≃ₜ {x : X // f x = y} :=
        { toFun := fun u => ⟨u.1.1, by
            have h1 : cY (f u.1.1) = boxInv a b z :=
              (boxInv_boxFwd u.1.2.2).symm.trans (congrArg (boxInv a b) u.2)
            have h3 := congrArg cY.symm h1
            rwa [cY.left_inv u.1.2.1] at h3⟩
          invFun := fun x => ⟨⟨x.1, by show f x.1 ∈ B; rw [x.2]; exact hyB⟩, by
            change boxFwd a b (cY (f x.1)) = z
            rw [x.2, show cY y = boxInv a b z from cY.right_inv hy_tgt, boxFwd_boxInv hab z]⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          continuous_toFun := by
            rw [continuous_induced_rng]
            change Continuous (fun u : {u : UB // φ u = z} => u.1.1)
            exact continuous_subtype_val.comp continuous_subtype_val
          continuous_invFun := Continuous.subtype_mk
            (continuous_subtype_val.subtype_mk fun x => by show f x.1 ∈ B; rw [x.2]; exact hyB)
            (fun x => by
              change boxFwd a b (cY (f x.1)) = z
              rw [x.2, show cY y = boxInv a b z from cY.right_inv hy_tgt, boxFwd_boxInv hab z]) }
      exact acyclic_of_homeomorph eFib (hfib y)
    -- Homeomorphism `eB : B ≃ₜ ℝ^n`
    let eB : B ≃ₜ EuclideanSpace ℝ (Fin n) :=
      { toFun := fun y => boxFwd a b (cY y.1)
        invFun := fun z => ⟨cY.symm (boxInv a b z), cY.map_target (hbox_sub (boxInv_mem_openBox hab z)),
          by show cY (cY.symm (boxInv a b z)) ∈ OpenBox a b
             rw [cY.right_inv (hbox_sub (boxInv_mem_openBox hab z))]
             exact boxInv_mem_openBox hab z⟩
        left_inv := fun y => Subtype.ext (by
          change cY.symm (boxInv a b (boxFwd a b (cY y.1))) = y.1
          rw [boxInv_boxFwd y.2.2, cY.left_inv y.2.1])
        right_inv := fun z => by
          change boxFwd a b (cY (cY.symm (boxInv a b z))) = z
          rw [cY.right_inv (hbox_sub (boxInv_mem_openBox hab z)), boxFwd_boxInv hab z]
        continuous_toFun := (boxFwd_contDiffOn a b).continuousOn.comp_continuous
          (cY.continuousOn_toFun.comp_continuous continuous_subtype_val (fun y => y.2.1))
          (fun y => y.2.2)
        continuous_invFun := (cY.continuousOn_symm.comp_continuous (boxInv_contDiff a b).continuous
          (fun z => hbox_sub (boxInv_mem_openBox hab z))).subtype_mk _ }
    refine ⟨B, hB_open, hy₀_B, fun U hU_open hU_sub => ?_⟩
    let V : Set (EuclideanSpace ℝ (Fin n)) := eB.symm ⁻¹' { y : B | y.1 ∈ U }
    have hV_open : IsOpen V := (hU_open.preimage continuous_subtype_val).preimage eB.symm.continuous
    have hisoV := isIso_of_open_euclid φ hφ_md hφ_sub hφ_surj hφ_fib V hV_open
    let eDom : (fc ⁻¹' U : Set X) ≃ₜ ((⟨φ, hφ_md.continuous⟩ : C(UB, _)) ⁻¹' V : Set UB) :=
      { toFun := fun x => ⟨⟨x.1, hU_sub x.2⟩, by
          show (eB.symm (eB ⟨f x.1, hU_sub x.2⟩)).1 ∈ U
          rw [eB.symm_apply_apply]; exact x.2⟩
        invFun := fun u => ⟨u.1.1, by
          have hu : (eB.symm (eB ⟨f u.1.1, u.1.2⟩)).1 ∈ U := u.2
          rwa [eB.symm_apply_apply] at hu⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun :=
          (continuous_subtype_val.subtype_mk (fun x : (fc ⁻¹' U : Set X) => hU_sub x.2)).subtype_mk
            (fun x : (fc ⁻¹' U : Set X) => by
              show (eB.symm (eB ⟨f x.1, hU_sub x.2⟩)).1 ∈ U
              rw [eB.symm_apply_apply]; exact x.2)
        continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk
          (fun u : ((⟨φ, hφ_md.continuous⟩ : C(UB, _)) ⁻¹' V : Set UB) => by
            have hu : (eB.symm (eB ⟨f u.1.1, u.1.2⟩)).1 ∈ U := u.2
            rwa [eB.symm_apply_apply] at hu) }
    let eCod : (U : Set Y) ≃ₜ (V : Set (EuclideanSpace ℝ (Fin n))) :=
      { toFun := fun y => ⟨eB ⟨y.1, hU_sub y.2⟩, by
          show (eB.symm (eB ⟨y.1, hU_sub y.2⟩)).1 ∈ U
          rw [eB.symm_apply_apply]; exact y.2⟩
        invFun := fun z => ⟨(eB.symm z.1).1, z.2⟩
        left_inv := fun y => Subtype.ext (congrArg (Subtype.val : B → Y) (eB.symm_apply_apply ⟨y.1, hU_sub y.2⟩))
        right_inv := fun z => Subtype.ext (eB.apply_symm_apply z.1)
        continuous_toFun := (eB.continuous.comp (continuous_subtype_val.subtype_mk fun y => hU_sub y.2)).subtype_mk
          (fun y => by
            show (eB.symm (eB ⟨y.1, hU_sub y.2⟩)).1 ∈ U
            rw [eB.symm_apply_apply]; exact y.2)
        continuous_invFun := (continuous_subtype_val.comp (eB.symm.continuous.comp continuous_subtype_val)).subtype_mk
          (fun z : (V : Set (EuclideanSpace ℝ (Fin n))) => z.2) }
    exact isIso_of_homeomorph_conj (restrictMap fc U) (restrictMap ⟨φ, hφ_md.continuous⟩ V)
      eDom eCod (fun _ => rfl) hisoV
  -- Extract a countable cover `B_0, B_1, ...` of `Y` by such coordinate boxes
  choose Bloc hBloc_open hyBloc hBloc_iso using hex_good
  obtain ⟨s, hs_count, hs_cov⟩ := TopologicalSpace.isOpen_iUnion_countable Bloc hBloc_open
  have huniv : (⋃ y : Y, Bloc y) = Set.univ := by
    ext y; simp only [mem_iUnion, mem_univ, iff_true]; exact ⟨y, hyBloc y⟩
  rw [huniv] at hs_cov
  have hs_ne : s.Nonempty := by
    obtain ⟨y₀⟩ := (inferInstance : Nonempty Y)
    have : y₀ ∈ ⋃ y ∈ s, Bloc y := by rw [hs_cov]; trivial
    obtain ⟨y, hy, _⟩ := mem_iUnion₂.mp this
    exact ⟨y, hy⟩
  obtain ⟨seq, hseq_range⟩ := hs_count.exists_eq_range hs_ne
  let Bseq : ℕ → Set Y := fun r => Bloc (seq r)
  let Useq : ℕ → Set Y := fun r => ⋃ j : Fin r, Bseq j
  have hUseq_open : ∀ r, IsOpen (Useq r) := fun r => isOpen_iUnion fun j => hBloc_open _
  have hUseq_mono : Monotone Useq := by
    intro r₁ r₂ hle y hy
    obtain ⟨j, hj⟩ := mem_iUnion.mp hy
    exact mem_iUnion.mpr ⟨⟨j.1, lt_of_lt_of_le j.2 hle⟩, hj⟩
  have hUseq_cov : ⋃ r : ℕ, Useq r = Set.univ := by
    ext y
    simp only [mem_iUnion, mem_univ, iff_true, Useq]
    have hy : y ∈ ⋃ y' ∈ s, Bloc y' := by rw [hs_cov]; trivial
    obtain ⟨y', hy's, hyB⟩ := mem_iUnion₂.mp hy
    rw [hseq_range] at hy's
    obtain ⟨r, rfl⟩ := hy's
    exact ⟨r + 1, ⟨r, Nat.lt_succ_self r⟩, hyB⟩
  -- Finite union induction via Mayer–Vietoris Five Lemma (`isIso_of_open_cover`)
  have hUseq_iso : ∀ r k, IsIso (hmap k (restrictMap fc (Useq r))) := by
    intro r
    induction r with
    | zero =>
      intro k
      have hemp : IsEmpty (Useq 0 : Set Y) := ⟨fun ⟨_, hy⟩ => by simp [Useq] at hy⟩
      have hemp' : IsEmpty (fc ⁻¹' Useq 0 : Set X) := ⟨fun ⟨x, hx⟩ => hemp.elim ⟨f x, hx⟩⟩
      exact isIso_of_empty _ hemp' hemp k
    | succ r ih =>
      let W := Useq (r + 1)
      let U₁W : Set W := { y | y.1 ∈ Useq r }
      let U₂W : Set W := { y | y.1 ∈ Bseq r }
      have hcov : U₁W ∪ U₂W = Set.univ := by
        ext ⟨y, hy⟩
        simp only [mem_union, mem_univ, iff_true, U₁W, U₂W, mem_ofPred_eq]
        obtain ⟨j, hj⟩ := mem_iUnion.mp hy
        exact Fin.lastCases (fun hj => Or.inr hj)
          (fun j' hj => Or.inl (mem_iUnion.mpr ⟨j', hj⟩)) j hj
      have htransfer : ∀ (S : Set Y) (SW : Set W)
          (_hSW : ∀ y : W, y ∈ SW ↔ y.1 ∈ S) (_hS_sub : S ⊆ W)
          (_hisoS : ∀ k, IsIso (hmap k (restrictMap fc S))),
          ∀ k, IsIso (hmap k (restrictMap (restrictMap fc W) SW)) := by
        intro S SW hSW hS_sub hisoS
        let eA : (restrictMap fc W ⁻¹' SW : Set (fc ⁻¹' W : Set X)) ≃ₜ (fc ⁻¹' S : Set X) :=
          { toFun := fun x => ⟨x.1.1, (hSW ⟨f x.1.1, x.1.2⟩).mp x.2⟩
            invFun := fun x => ⟨⟨x.1, hS_sub x.2⟩, (hSW ⟨f x.1, hS_sub x.2⟩).mpr x.2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl
            continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
            continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
        let eB : (SW : Set W) ≃ₜ (S : Set Y) :=
          { toFun := fun y => ⟨y.1.1, (hSW y.1).mp y.2⟩
            invFun := fun y => ⟨⟨y.1, hS_sub y.2⟩, (hSW ⟨y.1, hS_sub y.2⟩).mpr y.2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl
            continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
            continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
        exact isIso_of_homeomorph_conj (restrictMap (restrictMap fc W) SW) (restrictMap fc S)
          eA eB (fun _ => rfl) hisoS
      have hU₁W_iso : ∀ k, IsIso (hmap k (restrictMap (restrictMap fc W) U₁W)) :=
        htransfer (Useq r) U₁W (fun _ => Iff.rfl)
          (fun y hy => hUseq_mono (Nat.le_succ r) hy) ih
      have hU₂W_iso : ∀ k, IsIso (hmap k (restrictMap (restrictMap fc W) U₂W)) :=
        htransfer (Bseq r) U₂W (fun _ => Iff.rfl)
          (fun y hy => mem_iUnion.mpr ⟨Fin.last r, hy⟩)
          (hBloc_iso (seq r) (Bseq r) (hBloc_open _) Subset.rfl)
      have hInter_iso : ∀ k, IsIso (hmap k (restrictMap (restrictMap fc W) (U₁W ∩ U₂W))) :=
        htransfer (Useq r ∩ Bseq r) (U₁W ∩ U₂W) (fun _ => Iff.rfl)
          (fun y hy => mem_iUnion.mpr ⟨Fin.last r, hy.2⟩)
          (hBloc_iso (seq r) (Useq r ∩ Bseq r) ((hUseq_open r).inter (hBloc_open _)) inter_subset_right)
      exact isIso_of_open_cover (restrictMap fc W)
        ((hUseq_open r).preimage continuous_subtype_val)
        ((hBloc_open _).preimage continuous_subtype_val)
        hcov hU₁W_iso hU₂W_iso hInter_iso
  exact fun k => isIso_of_monotone_open_cover fc Useq
    hUseq_open hUseq_mono hUseq_cov k (fun r => hUseq_iso r k)

end MO416713.Main
end

theorem OMA.solution : type_of% @OMA.S_mo_416713.main :=
  MO416713.Main.main_proof
