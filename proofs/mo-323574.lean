import OMAStatements.S_mo_323574
import Mathlib.Algebra.Category.ModuleCat.Ulift
import Mathlib.Topology.Category.TopCat.ULift

/-
Crux. For every {F E : Type*} [TopologicalSpace F] [T2Space F]
[SecondCountableTopology F] [ChartedSpace (EuclideanHalfSpace 2) F]
[TopologicalSpace E] and (p : E → F), if IsIntervalBundle p, IsOrientable 2 F
and IsOrientable 3 E, then there exists s : manifoldInterior 2 F → E
such that Continuous s, ∀ b : manifoldInterior 2 F, p (s b) = b.val,
and ∀ (t : Bundle.Trivialization Interval p) (b : manifoldInterior 2 F),
b.val ∈ t.baseSet → (t (s b)).2 = ⊥ ∨ (t (s b)).2 = ⊤.

The comparison of the two orientations induces an orientation of the fiber
in each product chart. Preserving the order of the interval preserves this
comparison. Reversing the order negates the relative suspension isomorphism.
-/

namespace OMA.IntervalBundleProof

open CategoryTheory Limits Simplicial Set
universe u

noncomputable section

abbrev Simplex (X : TopCat.{u}) (n : ℕ) := (TopCat.toSSet.obj X) _⦋n⦌

abbrev Coeff := ModuleCat.of ℤ (ULift.{u} ℤ)

abbrev SChain (X : TopCat.{u}) :=
  (TopCat.toSSet.obj X).chainComplex Coeff

abbrev Chain (X : TopCat.{u}) (n : ℕ) := Simplex X n →₀ ULift.{u} ℤ

def chainIso (X : TopCat.{u}) (n : ℕ) : ModuleCat.of ℤ (Chain X n) ≅ (SChain X).X n :=
  (ModuleCat.finsuppCoconeIsColimit ℤ (ULift.{u} ℤ) (Simplex X n)).coconePointUniqueUpToIso
    ((TopCat.toSSet.obj X).isColimitChainComplexXCofan Coeff n)

lemma chainIso_hom_single (X : TopCat.{u}) (n : ℕ) (x : Simplex X n) (r : ULift.{u} ℤ) :
    (chainIso X n).hom (Finsupp.single x r) =
      ((TopCat.toSSet.obj X).ιChainComplex (R := Coeff) x) r := by
  have h := (ModuleCat.finsuppCoconeIsColimit ℤ (ULift.{u} ℤ) (Simplex X n)).fac
    ((TopCat.toSSet.obj X).chainComplexXCofan Coeff n) ⟨x⟩
  exact congr($h r)

lemma chainIso_inv_ι (X : TopCat.{u}) (n : ℕ) (x : Simplex X n) (r : ULift.{u} ℤ) :
    (chainIso X n).inv (((TopCat.toSSet.obj X).ιChainComplex (R := Coeff) x) r) =
      Finsupp.single x r := by
  rw [← chainIso_hom_single]
  have h := (chainIso X n).hom_inv_id
  exact congr($h (Finsupp.single x r))

def chainMap {X Y : TopCat.{u}} (f : X ⟶ Y) (n : ℕ) : Chain X n →ₗ[ℤ] Chain Y n :=
  ((chainIso X n).hom ≫
      (SSet.chainComplexMap (TopCat.toSSet.map f) Coeff).f n ≫
      (chainIso Y n).inv).hom

lemma chainMap_single {X Y : TopCat.{u}} (f : X ⟶ Y) (n : ℕ) (x : Simplex X n) (r : ULift.{u} ℤ) :
    chainMap f n (Finsupp.single x r) = Finsupp.single ((TopCat.toSSet.map f).app _ x) r := by
  unfold chainMap
  change ((chainIso X n).hom ≫
      (SSet.chainComplexMap (TopCat.toSSet.map f) Coeff).f n ≫
      (chainIso Y n).inv) (Finsupp.single x r) = _
  rw [ModuleCat.comp_apply, ModuleCat.comp_apply, chainIso_hom_single]
  have e := (TopCat.toSSet.obj X).ι_chainComplexMap_f (TopCat.toSSet.obj Y)
    (TopCat.toSSet.map f) Coeff x
  change (chainIso Y n).inv (((TopCat.toSSet.obj X).ιChainComplex (R := Coeff) x ≫
    (SSet.chainComplexMap (TopCat.toSSet.map f) Coeff).f n) r) = _
  rw [e, chainIso_inv_ι]

def boundary (X : TopCat.{u}) (n : ℕ) : Chain X (n + 1) →ₗ[ℤ] Chain X n :=
  ((chainIso X (n + 1)).hom ≫ (SChain X).d (n + 1) n ≫ (chainIso X n).inv).hom

lemma boundary_single (X : TopCat.{u}) (n : ℕ) (x : Simplex X (n + 1)) (r : ULift.{u} ℤ) :
    boundary X n (Finsupp.single x r) =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val • Finsupp.single ((TopCat.toSSet.obj X).δ i x) r := by
  unfold boundary
  change ((chainIso X (n + 1)).hom ≫ (SChain X).d (n + 1) n ≫
    (chainIso X n).inv) (Finsupp.single x r) = _
  rw [ModuleCat.comp_apply, ModuleCat.comp_apply, chainIso_hom_single]
  change (chainIso X n).inv (((TopCat.toSSet.obj X).ιChainComplex (R := Coeff) x ≫
    (SChain X).d (n + 1) n) r) = _
  rw [SSet.ιChainComplex_d]
  change (chainIso X n).inv ((∑ i : Fin (n + 2),
    (-1 : ℤ) ^ i.val • (TopCat.toSSet.obj X).ιChainComplex (R := Coeff)
      ((TopCat.toSSet.obj X).δ i x)).hom r) = _
  rw [ModuleCat.hom_sum, LinearMap.sum_apply]
  change (chainIso X n).inv.hom (∑ i : Fin (n + 2), _) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [ModuleCat.hom_zsmul]
  change (chainIso X n).inv.hom ((-1 : ℤ) ^ i.val •
    ((TopCat.toSSet.obj X).ιChainComplex (R := Coeff) ((TopCat.toSSet.obj X).δ i x)) r) = _
  let a := ((TopCat.toSSet.obj X).ιChainComplex (R := Coeff)
    ((TopCat.toSSet.obj X).δ i x)) r
  let z := (-1 : ℤ) ^ i.val
  calc
    (chainIso X n).inv.hom (z • a) = z • (chainIso X n).inv.hom a := by
      first
      | exact (chainIso X n).inv.hom.map_smul z a
      | exact map_zsmul (chainIso X n).inv.hom.toAddMonoidHom a z
      | exact (chainIso X n).inv.hom.map_smul_of_tower z a
    _ = _ := congrArg (z • ·) (chainIso_inv_ι X n _ r)

end

end OMA.IntervalBundleProof

namespace OMA.IntervalBundleProof

open CategoryTheory Simplicial Set
open scoped BigOperators

noncomputable section

abbrev Vertices (α : Type*) (n : ℕ) := Fin (n + 1) → α
abbrev VertexChain (α : Type*) (n : ℕ) := Vertices α n →₀ ℤ

def pushVertices {α : Type*} {β : Type*} (f : α → β) (n : ℕ) :
    VertexChain α n →ₗ[ℤ] VertexChain β n := Finsupp.lmapDomain ℤ ℤ (f ∘ ·)

def vertexBoundary (α : Type*) (n : ℕ) : VertexChain α (n + 1) →ₗ[ℤ] VertexChain α n :=
  ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val • Finsupp.lmapDomain ℤ ℤ (· ∘ i.succAbove)

def vertexCone {α : Type*} (a : α) (n : ℕ) : VertexChain α n →ₗ[ℤ] VertexChain α (n + 1) :=
  Finsupp.lmapDomain ℤ ℤ (fun v => Fin.cons a v)

def augmentation (α : Type*) : VertexChain α 0 →ₗ[ℤ] ℤ :=
  Finsupp.lsum ℤ (fun _ => LinearMap.id)

lemma pushVertices_single {α : Type*} {β : Type*} (f : α → β) (n : ℕ)
    (v : Vertices α n) (z : ℤ) :
    pushVertices f n (Finsupp.single v z) = Finsupp.single (f ∘ v) z := by
  simp [pushVertices]

lemma vertexBoundary_single {α : Type*} (n : ℕ) (v : Vertices α (n + 1)) (z : ℤ) :
    vertexBoundary α n (Finsupp.single v z) =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val • Finsupp.single (v ∘ i.succAbove) z := by
  simp [vertexBoundary]

lemma vertexCone_single {α : Type*} (a : α) (n : ℕ) (v : Vertices α n) (z : ℤ) :
    vertexCone a n (Finsupp.single v z) = Finsupp.single (Fin.cons a v) z := by
  simp [vertexCone]

lemma augmentation_single {α : Type*} (v : Vertices α 0) (z : ℤ) :
    augmentation α (Finsupp.single v z) = z := by
  simp [augmentation]

lemma vertexBoundary_cone_zero {α : Type*} (a : α) (c : VertexChain α 0) :
    vertexBoundary α 0 (vertexCone a 0 c) =
      c - Finsupp.single (fun _ => a) (augmentation α c) := by
  refine Finsupp.induction c ?_ ?_
  · simp
  · intro v z f hv hz h
    rw [map_add, map_add, map_add, vertexCone_single, vertexBoundary_single, h,
      augmentation_single, Finsupp.single_add]
    rw [Fin.sum_univ_two]
    have h0 : Fin.cons a v ∘ (0 : Fin 2).succAbove = v := by
      funext i
      fin_cases i
      rfl
    have h1 : Fin.cons a v ∘ (1 : Fin 2).succAbove = fun _ => a := by
      funext i
      fin_cases i
      rfl
    rw [h0, h1]
    simp
    abel

lemma vertexBoundary_cone {α : Type*} (a : α) (n : ℕ) (c : VertexChain α (n + 1)) :
    vertexBoundary α (n + 1) (vertexCone a (n + 1) c) =
      c - vertexCone a n (vertexBoundary α n c) := by
  refine Finsupp.induction c ?_ ?_
  · simp
  · intro v z f hv hz h
    rw [map_add, map_add, map_add, map_add, vertexCone_single, vertexBoundary_single, h,
      vertexBoundary_single, Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_succ, pow_succ,
      map_sum, map_smul, vertexCone_single, Fin.cons_comp_succ_succAbove]
    have h0 : Fin.cons a v ∘ (0 : Fin (n + 3)).succAbove = v := by
      funext i
      simp
    rw [h0]
    simp only [show ∀ i : Fin (n + 2), i.removeNth v = v ∘ i.succAbove from fun _ => rfl,
      mul_neg_one, neg_smul, Finset.sum_neg_distrib]
    abel

abbrev vertexSimplicial (α : Type*) : SimplicialObject (ModuleCat ℤ) where
  obj n := ModuleCat.of ℤ (VertexChain α n.unop.len)
  map f := ModuleCat.ofHom (Finsupp.lmapDomain ℤ ℤ (fun v => v ∘ f.unop.toOrderHom))
  map_id _ := by
    apply ModuleCat.hom_ext
    apply Finsupp.lhom_ext
    intro v z
    simp
  map_comp f g := by
    apply ModuleCat.hom_ext
    apply Finsupp.lhom_ext
    intro v z
    simp
    rfl

lemma vertexBoundary_eq (α : Type*) (n : ℕ) : ModuleCat.ofHom (vertexBoundary α n) =
    AlgebraicTopology.AlternatingFaceMapComplex.objD (vertexSimplicial α) n := by
  apply ModuleCat.hom_ext
  apply Finsupp.lhom_ext
  intro v z
  change vertexBoundary α n (Finsupp.single v z) =
    (∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val • (vertexSimplicial α).δ i).hom (Finsupp.single v z)
  rw [vertexBoundary_single]
  simp only [ModuleCat.hom_sum, LinearMap.sum_apply, ModuleCat.hom_zsmul, LinearMap.smul_apply]
  have hδ (i : Fin (n + 2)) : ((vertexSimplicial α).δ i).hom (Finsupp.single v z) =
      Finsupp.single (v ∘ i.succAbove) z := by
    change (Finsupp.lmapDomain ℤ ℤ (· ∘ i.succAbove)) (Finsupp.single v z) = _
    simp
  simp only [hδ]

lemma vertexBoundary_sq (α : Type*) (n : ℕ) (c : VertexChain α (n + 2)) :
    vertexBoundary α n (vertexBoundary α (n + 1) c) = 0 := by
  have h := AlgebraicTopology.AlternatingFaceMapComplex.d_squared (vertexSimplicial α) n
  rw [← vertexBoundary_eq, ← vertexBoundary_eq] at h
  exact congr($h c)

lemma augmentation_boundary (α : Type*) (c : VertexChain α 1) :
    augmentation α (vertexBoundary α 0 c) = 0 := by
  refine Finsupp.induction c (by simp) ?_
  intro v z f hv hz ih
  rw [map_add, map_add, ih, add_zero, vertexBoundary_single, Fin.sum_univ_two]
  simp [augmentation_single]

def vertexSubdivision {α : Type*} (center : ∀ n, Vertices α n → α) (n : ℕ) :
    VertexChain α n →ₗ[ℤ] VertexChain α n := match n with
  | .zero => LinearMap.id
  | .succ n => Finsupp.lsum ℤ fun v =>
      LinearMap.toSpanSingleton ℤ _ (vertexCone (center (n + 1) v) n
        (vertexSubdivision center n (vertexBoundary α n (Finsupp.single v 1))))

lemma vertexSubdivision_single {α : Type*} (center : ∀ n, Vertices α n → α)
    (n : ℕ) (v : Vertices α (n + 1)) (z : ℤ) :
    vertexSubdivision center (n + 1) (Finsupp.single v z) =
      vertexCone (center (n + 1) v) n
        (vertexSubdivision center n (vertexBoundary α n (Finsupp.single v z))) := by
  rw [vertexSubdivision, Finsupp.lsum_single, LinearMap.toSpanSingleton_apply]
  conv_rhs => rw [← Finsupp.smul_single_one v z]
  simp only [map_smul]

lemma vertexSubdivision_boundary {α : Type*} (center : ∀ n, Vertices α n → α)
    (n : ℕ) (c : VertexChain α (n + 1)) :
    vertexBoundary α n (vertexSubdivision center (n + 1) c) =
      vertexSubdivision center n (vertexBoundary α n c) := by
  induction n with
  | zero =>
    refine Finsupp.induction c (by simp) ?_
    intro v z f hv hz ih
    rw [map_add, map_add, map_add, map_add, ih, vertexSubdivision_single,
      vertexBoundary_cone_zero]
    simp [vertexSubdivision, augmentation_boundary]
  | succ n ihn =>
    refine Finsupp.induction c (by simp) ?_
    intro v z f hv hz ih
    rw [map_add, map_add, map_add, map_add, ih, vertexSubdivision_single, vertexBoundary_cone,
      ihn, vertexBoundary_sq]
    simp

def vertexSubdivisionPrism {α : Type*} (center : ∀ n, Vertices α n → α) (n : ℕ) :
    VertexChain α n →ₗ[ℤ] VertexChain α (n + 1) := match n with
  | .zero => 0
  | .succ n => Finsupp.lsum ℤ fun v =>
      LinearMap.toSpanSingleton ℤ _ (vertexCone (center (n + 1) v) (n + 1)
        (Finsupp.single v 1 - vertexSubdivision center (n + 1) (Finsupp.single v 1) -
          vertexSubdivisionPrism center n (vertexBoundary α n (Finsupp.single v 1))))

lemma vertexSubdivisionPrism_single {α : Type*} (center : ∀ n, Vertices α n → α)
    (n : ℕ) (v : Vertices α (n + 1)) (z : ℤ) :
    vertexSubdivisionPrism center (n + 1) (Finsupp.single v z) =
      vertexCone (center (n + 1) v) (n + 1)
        (Finsupp.single v z - vertexSubdivision center (n + 1) (Finsupp.single v z) -
          vertexSubdivisionPrism center n (vertexBoundary α n (Finsupp.single v z))) := by
  rw [vertexSubdivisionPrism, Finsupp.lsum_single, LinearMap.toSpanSingleton_apply]
  conv_rhs => simp only [← Finsupp.smul_single_one v z]
  simp only [map_smul, smul_sub, map_sub]

lemma vertexSubdivision_homotopy {α : Type*} (center : ∀ n, Vertices α n → α)
    (n : ℕ) (c : VertexChain α (n + 1)) :
    vertexBoundary α (n + 1) (vertexSubdivisionPrism center (n + 1) c) +
        vertexSubdivisionPrism center n (vertexBoundary α n c) =
      c - vertexSubdivision center (n + 1) c := by
  induction n with
  | zero =>
    have hc (c : VertexChain α 1) : vertexBoundary α 0
        (c - vertexSubdivision center 1 c -
          vertexSubdivisionPrism center 0 (vertexBoundary α 0 c)) = 0 := by
      rw [map_sub, map_sub, vertexSubdivision_boundary]
      change vertexBoundary α 0 c - vertexBoundary α 0 c - vertexBoundary α 0 0 = 0
      simp
    refine Finsupp.induction c (by simp) ?_
    intro v z f hv hz ih
    have h0 : vertexSubdivisionPrism center 0 = 0 := rfl
    have hc' (c : VertexChain α 1) :
        vertexBoundary α 0 (c - vertexSubdivision center 1 c) = 0 := by
      simpa only [h0, LinearMap.zero_apply, sub_zero] using hc c
    simp only [h0, LinearMap.zero_apply, add_zero] at ih ⊢
    simp only [map_add, vertexSubdivisionPrism_single, vertexBoundary_cone, hc', hc,
      map_zero, sub_zero, h0, LinearMap.zero_apply] at ⊢
    rw [ih]
    abel
  | succ n ihn =>
    have hc (c : VertexChain α (n + 2)) : vertexBoundary α (n + 1)
        (c - vertexSubdivision center (n + 2) c -
          vertexSubdivisionPrism center (n + 1) (vertexBoundary α (n + 1) c)) = 0 := by
      have h := ihn (vertexBoundary α (n + 1) c)
      rw [vertexBoundary_sq, map_zero, add_zero] at h
      rw [map_sub, map_sub, vertexSubdivision_boundary, h, sub_self]
    refine Finsupp.induction c (by simp) ?_
    intro v z f hv hz ih
    simp only [map_add, add_sub_add_comm, vertexSubdivisionPrism_single, vertexBoundary_cone, hc,
      map_zero, sub_zero] at ih ⊢
    rw [eq_sub_of_add_eq ih]
    abel

lemma pushVertices_boundary {α β : Type*} (f : α → β) (n : ℕ) (c : VertexChain α (n + 1)) :
    pushVertices f n (vertexBoundary α n c) =
      vertexBoundary β n (pushVertices f (n + 1) c) := by
  refine Finsupp.induction c (by simp) ?_
  intro v z g hv hz ih
  simp only [map_add, ih, vertexBoundary_single, pushVertices_single, map_sum, map_smul]
  rfl

lemma pushVertices_cone {α β : Type*} (f : α → β) (a : α) (n : ℕ) (c : VertexChain α n) :
    pushVertices f (n + 1) (vertexCone a n c) =
      vertexCone (f a) n (pushVertices f n c) := by
  refine Finsupp.induction c (by simp) ?_
  intro v z g hv hz ih
  simp only [map_add, ih, vertexCone_single, pushVertices_single]
  congr 2
  exact Fin.comp_cons _ _ _

lemma pushVertices_subdivision {α β : Type*} (f : α → β)
    {a : ∀ n, Vertices α n → α} {b : ∀ n, Vertices β n → β}
    (h : ∀ n (v : Vertices α n), f (a n v) = b n (f ∘ v))
    (n : ℕ) (c : VertexChain α n) :
    pushVertices f n (vertexSubdivision a n c) = vertexSubdivision b n (pushVertices f n c) := by
  induction n with
  | zero => rfl
  | succ n ihn =>
    refine Finsupp.induction c (by simp) ?_
    intro v z g hv hz ih
    simp only [map_add, ih, pushVertices_single, vertexSubdivision_single, pushVertices_cone,
      h, ihn, pushVertices_boundary]

lemma pushVertices_prism {α β : Type*} (f : α → β)
    {a : ∀ n, Vertices α n → α} {b : ∀ n, Vertices β n → β}
    (h : ∀ n (v : Vertices α n), f (a n v) = b n (f ∘ v))
    (n : ℕ) (c : VertexChain α n) :
    pushVertices f (n + 1) (vertexSubdivisionPrism a n c) =
      vertexSubdivisionPrism b n (pushVertices f n c) := by
  induction n with
  | zero =>
    change pushVertices f 1 0 = 0
    exact map_zero _
  | succ n ihn =>
    refine Finsupp.induction c (by simp) ?_
    intro v z g hv hz ih
    simp only [map_add, ih, pushVertices_single, vertexSubdivisionPrism_single, pushVertices_cone,
      h, map_sub, pushVertices_subdivision f h, ihn, pushVertices_boundary]

abbrev BarySimplex (n : ℕ) := stdSimplex ℝ (Fin (n + 1))

def affineSimplex {m n : ℕ} (v : Vertices (BarySimplex m) n) :
    C(BarySimplex n, BarySimplex m) where
  toFun x := ⟨∑ i, x.val i • (v i).val, by
    exact (convex_stdSimplex ℝ _).sum_mem (fun i _ => x.prop.1 i) x.prop.2
      (fun i _ => (v i).prop)⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply continuous_finset_sum
    intro i _
    exact ((continuous_apply i).comp continuous_subtype_val).smul continuous_const

def modelVertices (n : ℕ) : Vertices (BarySimplex n) n :=
  fun i => ⟨Pi.single i 1, single_mem_stdSimplex _ _⟩

lemma affineSimplex_model (n : ℕ) : affineSimplex (modelVertices n) = ContinuousMap.id _ := by
  ext x j
  change (∑ i, x.val i • Pi.single i (1 : ℝ)) j = x.val j
  simp [Finset.sum_apply, Pi.single_apply, mul_ite]

lemma affineSimplex_apply_map {m n k : ℕ} (f : Fin (k + 1) → Fin (n + 1))
    (v : Vertices (BarySimplex m) n) (x : BarySimplex k) :
    affineSimplex v (stdSimplex.map f x) = affineSimplex (v ∘ f) x := by
  apply Subtype.ext
  funext j
  change (∑ i, FunOnFinite.linearMap ℝ ℝ f x.val i • (v i).val) j =
    (∑ i, x.val i • (v (f i)).val) j
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, FunOnFinite.linearMap_apply_apply]
  simp only [Finset.sum_mul]
  conv_rhs => rw [← Finset.sum_fiberwise Finset.univ f (fun i => x.val i * (v (f i)).val j)]
  refine Finset.sum_congr rfl fun b _ => ?_
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [(Finset.mem_filter.mp hi).2]

lemma affineSimplex_map {n k : ℕ} (f : Fin (k + 1) → Fin (n + 1))
    (x : BarySimplex k) :
    stdSimplex.map f x = affineSimplex (modelVertices n ∘ f) x := by
  rw [← affineSimplex_apply_map, affineSimplex_model]
  rfl

lemma affineSimplex_map_fun {n k : ℕ} (f : Fin (k + 1) → Fin (n + 1)) :
    (stdSimplex.map (S := ℝ) f : BarySimplex k → BarySimplex n) =
      affineSimplex (modelVertices n ∘ f) := funext (affineSimplex_map f)

lemma affineSimplex_comp {m n k : ℕ} (v : Vertices (BarySimplex m) n)
    (w : Vertices (BarySimplex n) k) (x : BarySimplex k) :
    affineSimplex v (affineSimplex w x) = affineSimplex (affineSimplex v ∘ w) x := by
  apply Subtype.ext
  funext j
  change (∑ i, (∑ l, x.val l • (w l).val) i • (v i).val) j =
    (∑ l, x.val l • (∑ i, (w l).val i • (v i).val)) j
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [mul_assoc]

def simplexUniform (n : ℕ) : BarySimplex n :=
  ⟨fun _ => ((n : ℝ) + 1)⁻¹, fun _ => by positivity, by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_add, Nat.cast_one]
    exact mul_inv_cancel₀ (by positivity)⟩

def simplexCenter (m n : ℕ) (v : Vertices (BarySimplex m) n) : BarySimplex m :=
  affineSimplex v (simplexUniform n)

lemma affineSimplex_preserves_center {m n k : ℕ} (v : Vertices (BarySimplex m) n)
    (w : Vertices (BarySimplex n) k) :
    affineSimplex v (simplexCenter n k w) = simplexCenter m k (affineSimplex v ∘ w) :=
  affineSimplex_comp v w _

lemma map_preserves_center {m n k : ℕ} (f : Fin (n + 1) → Fin (m + 1))
    (w : Vertices (BarySimplex n) k) :
    stdSimplex.map f (simplexCenter n k w) = simplexCenter m k (stdSimplex.map f ∘ w) := by
  rw [affineSimplex_map_fun]
  exact affineSimplex_preserves_center _ _

end
end OMA.IntervalBundleProof
namespace OMA.IntervalBundleProof

open CategoryTheory Simplicial Set
universe u

noncomputable section

def affineRealization {X : TopCat.{u}} {m n : ℕ} (x : Simplex X m)
    (v : Vertices (BarySimplex m) n) : Simplex X n :=
  (X.toSSetObjEquiv _).symm ((X.toSSetObjEquiv _ x).comp (affineSimplex v))

lemma affineRealization_model {X : TopCat.{u}} {n : ℕ} (x : Simplex X n) :
    affineRealization x (modelVertices n) = x := by
  simp [affineRealization, affineSimplex_model]

lemma affineRealization_face {X : TopCat.{u}} {m n : ℕ} (x : Simplex X m)
    (v : Vertices (BarySimplex m) (n + 1)) (i : Fin (n + 2)) :
    (TopCat.toSSet.obj X).δ i (affineRealization x v) = affineRealization x (v ∘ i.succAbove) := by
  apply (X.toSSetObjEquiv _).injective
  ext y
  rw [TopCat.toSSetObjEquiv_δ_apply]
  simp only [affineRealization, Equiv.apply_symm_apply, ContinuousMap.comp_apply,
    affineSimplex_apply_map]

def realizeVertices {X : TopCat.{u}} {m : ℕ} (x : Simplex X m) (n : ℕ) :
    VertexChain (BarySimplex m) n →ₗ[ℤ] Chain X n :=
  Finsupp.lsum ℤ fun v => LinearMap.toSpanSingleton ℤ _
    (Finsupp.single (affineRealization x v) ⟨1⟩)

lemma realizeVertices_single {X : TopCat.{u}} {m n : ℕ} (x : Simplex X m)
    (v : Vertices (BarySimplex m) n) (z : ℤ) :
    realizeVertices x n (Finsupp.single v z) = Finsupp.single (affineRealization x v) ⟨z⟩ := by
  rw [realizeVertices, Finsupp.lsum_single, LinearMap.toSpanSingleton_apply]
  simp only [Finsupp.smul_single]
  congr 1
  apply ULift.ext
  exact mul_one z

lemma realizeVertices_boundary {X : TopCat.{u}} {m : ℕ} (x : Simplex X m)
    (n : ℕ) (c : VertexChain (BarySimplex m) (n + 1)) :
    realizeVertices x n (vertexBoundary _ n c) = boundary X n (realizeVertices x (n + 1) c) := by
  refine Finsupp.induction c (by simp) ?_
  intro v z f hv hz ih
  simp only [map_add, ih, vertexBoundary_single, map_sum, map_smul, realizeVertices_single,
    boundary_single, affineRealization_face]

lemma affineRealization_face_left {X : TopCat.{u}} {m n : ℕ} (x : Simplex X (m + 1))
    (i : Fin (m + 2)) (v : Vertices (BarySimplex m) n) :
    affineRealization ((TopCat.toSSet.obj X).δ i x) v =
      affineRealization x (stdSimplex.map i.succAbove ∘ v) := by
  apply (X.toSSetObjEquiv _).injective
  ext y
  simp only [affineRealization, Equiv.apply_symm_apply, ContinuousMap.comp_apply,
    TopCat.toSSetObjEquiv_δ_apply, affineSimplex_map_fun, affineSimplex_comp]

lemma realizeVertices_face {X : TopCat.{u}} {m n : ℕ} (x : Simplex X (m + 1))
    (i : Fin (m + 2)) (c : VertexChain (BarySimplex m) n) :
    realizeVertices ((TopCat.toSSet.obj X).δ i x) n c =
      realizeVertices x n (pushVertices (stdSimplex.map i.succAbove) n c) := by
  refine Finsupp.induction c (by simp) ?_
  intro v z f hv hz ih
  simp only [map_add, ih, pushVertices_single, realizeVertices_single, affineRealization_face_left]

def subdivision (X : TopCat.{u}) (n : ℕ) : Chain X n →ₗ[ℤ] Chain X n :=
  Finsupp.lsum ℤ fun x => ((realizeVertices x n).comp (vertexSubdivision (simplexCenter n) n)).comp
    ((Finsupp.lsingle (modelVertices n)).comp ULift.moduleEquiv.toLinearMap)

lemma subdivision_single {X : TopCat.{u}} {n : ℕ} (x : Simplex X n) (z : ULift.{u} ℤ) :
    subdivision X n (Finsupp.single x z) =
      realizeVertices x n (vertexSubdivision (simplexCenter n) n
        (Finsupp.single (modelVertices n) z.down)) := by
  rw [subdivision, Finsupp.lsum_single]
  rfl

def subdivisionPrism (X : TopCat.{u}) (n : ℕ) : Chain X n →ₗ[ℤ] Chain X (n + 1) :=
  Finsupp.lsum ℤ fun x => ((realizeVertices x (n + 1)).comp
    (vertexSubdivisionPrism (simplexCenter n) n)).comp
      ((Finsupp.lsingle (modelVertices n)).comp ULift.moduleEquiv.toLinearMap)

lemma subdivisionPrism_single {X : TopCat.{u}} {n : ℕ} (x : Simplex X n) (z : ULift.{u} ℤ) :
    subdivisionPrism X n (Finsupp.single x z) =
      realizeVertices x (n + 1) (vertexSubdivisionPrism (simplexCenter n) n
        (Finsupp.single (modelVertices n) z.down)) := by
  rw [subdivisionPrism, Finsupp.lsum_single]
  rfl

lemma modelVertices_map {m n : ℕ} (f : Fin (m + 1) → Fin (n + 1)) :
    stdSimplex.map f ∘ modelVertices m = modelVertices n ∘ f := by
  funext i
  exact stdSimplex.map_vertex f i

lemma affineRealization_comp {X : TopCat.{u}} {m n k : ℕ} (x : Simplex X m)
    (v : Vertices (BarySimplex m) n) (w : Vertices (BarySimplex n) k) :
    affineRealization (affineRealization x v) w =
      affineRealization x (affineSimplex v ∘ w) := by
  apply (X.toSSetObjEquiv _).injective
  ext y
  simp only [affineRealization, Equiv.apply_symm_apply, ContinuousMap.comp_apply,
    affineSimplex_comp]

lemma realizeVertices_comp {X : TopCat.{u}} {m n k : ℕ} (x : Simplex X m)
    (v : Vertices (BarySimplex m) n) (c : VertexChain (BarySimplex n) k) :
    realizeVertices (affineRealization x v) k c =
      realizeVertices x k (pushVertices (affineSimplex v) k c) := by
  refine Finsupp.induction c (by simp) ?_
  intro w z f hw hz ih
  simp only [map_add, ih, pushVertices_single, realizeVertices_single, affineRealization_comp]

lemma subdivision_realize {X : TopCat.{u}} {m n : ℕ} (x : Simplex X m)
    (c : VertexChain (BarySimplex m) n) :
    subdivision X n (realizeVertices x n c) =
      realizeVertices x n (vertexSubdivision (simplexCenter m) n c) := by
  refine Finsupp.induction c (by simp) ?_
  intro v z f hv hz ih
  simp only [map_add, ih, realizeVertices_single, subdivision_single, realizeVertices_comp,
    pushVertices_subdivision _ (fun _ => affineSimplex_preserves_center _)]
  rw [pushVertices_single]
  have hV : (affineSimplex v : BarySimplex n → BarySimplex m) ∘ modelVertices n = v := by
    funext i
    apply Subtype.ext
    change (∑ j, (modelVertices n i).val j • (v j).val) = (v i).val
    rw [Finset.sum_eq_single i]
    · simp [modelVertices]
    · intro j _ hij
      simp [modelVertices, Pi.single_eq_of_ne hij]
    · simp
  rw [hV]

lemma subdivision_boundary (X : TopCat.{u}) (n : ℕ) (c : Chain X (n + 1)) :
    subdivision X n (boundary X n c) = boundary X n (subdivision X (n + 1) c) := by
  refine Finsupp.induction c (by simp) ?_
  intro x z f hx hz ih
  simp only [map_add, ih, boundary_single, map_sum, map_smul, subdivision_single,
    ← realizeVertices_boundary, vertexSubdivision_boundary]
  rw [vertexBoundary_single, map_sum, map_sum]
  simp only [map_smul, realizeVertices_face, pushVertices_subdivision _
    (fun _ => map_preserves_center _), pushVertices_single, modelVertices_map]

lemma subdivision_homotopy (X : TopCat.{u}) (n : ℕ) (c : Chain X (n + 1)) :
    boundary X (n + 1) (subdivisionPrism X (n + 1) c) +
        subdivisionPrism X n (boundary X n c) =
      c - subdivision X (n + 1) c := by
  refine Finsupp.induction c (by simp) ?_
  intro x z f hx hz ih
  simp only [map_add, map_sub, subdivisionPrism_single, subdivision_single,
    ← realizeVertices_boundary]
  have e := congrArg (realizeVertices x (n + 1))
    (vertexSubdivision_homotopy (simplexCenter (n + 1)) n
      (Finsupp.single (modelVertices (n + 1)) z.down))
  simp only [map_add, map_sub, realizeVertices_single, affineRealization_model] at e
  have hf :
      subdivisionPrism X n (boundary X n (Finsupp.single x z)) =
        realizeVertices x (n + 1) (vertexSubdivisionPrism (simplexCenter (n + 1)) n
          (vertexBoundary _ n (Finsupp.single (modelVertices (n + 1)) z.down))) := by
    rw [boundary_single, vertexBoundary_single]
    simp only [map_sum, map_smul, subdivisionPrism_single, realizeVertices_face,
      pushVertices_prism _ (fun _ => map_preserves_center _), pushVertices_single, modelVertices_map]
  rw [hf]
  rw [eq_sub_of_add_eq e, eq_sub_of_add_eq ih]
  abel

end
end OMA.IntervalBundleProof

namespace OMA.IntervalBundleProof

open Set
open scoped BigOperators

noncomputable section

lemma affineSimplex_dist_point {m n : ℕ} (v : Vertices (BarySimplex m) n)
    (a : BarySimplex m) (d : ℝ) (h : ∀ i, dist (v i) a ≤ d)
    (x : BarySimplex n) : dist (affineSimplex v x) a ≤ d := by
  change dist (∑ i, x.val i • (v i).val) a.val ≤ d
  rw [dist_eq_norm]
  have eq : (∑ i, x.val i • (v i).val) - a.val =
      ∑ i, x.val i • ((v i).val - a.val) := by
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, x.prop.2, one_smul]
  rw [eq]
  calc
    ‖∑ i, x.val i • ((v i).val - a.val)‖ ≤
      ∑ i, ‖x.val i • ((v i).val - a.val)‖ := norm_sum_le _ _
    _ ≤ ∑ i, x.val i * d := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (x.prop.1 i)]
      apply mul_le_mul_of_nonneg_left _ (x.prop.1 i)
      simpa only [Subtype.dist_eq, dist_eq_norm] using h i
    _ = d := by rw [← Finset.sum_mul, x.prop.2, one_mul]

lemma affineSimplex_dist {m n : ℕ} (v : Vertices (BarySimplex m) n)
    (d : ℝ) (h : ∀ i j, dist (v i) (v j) ≤ d) (x y : BarySimplex n) :
    dist (affineSimplex v x) (affineSimplex v y) ≤ d := by
  apply affineSimplex_dist_point
  intro i
  rw [dist_comm]
  exact affineSimplex_dist_point v (v i) d (fun j => h j i) y

lemma simplexCenter_dist_vertex {m n : ℕ} (v : Vertices (BarySimplex m) n)
    (d : ℝ) (h : ∀ i j, dist (v i) (v j) ≤ d) (j : Fin (n + 1)) :
    dist (simplexCenter m n v) (v j) ≤ (n : ℝ) / (n + 1) * d := by
  classical
  let w := simplexUniform n
  let T := Finset.univ.erase j
  change dist (∑ i, w.val i • (v i).val) (v j).val ≤ _
  rw [dist_eq_norm]
  have eq : (∑ i, w.val i • (v i).val) - (v j).val =
      ∑ i ∈ T, w.val i • ((v i).val - (v j).val) := by
    have hs : (∑ i ∈ T, w.val i • ((v i).val - (v j).val)) +
        w.val j • ((v j).val - (v j).val) =
        ∑ i, w.val i • ((v i).val - (v j).val) :=
      Finset.sum_erase_add _ _ (Finset.mem_univ _)
    rw [sub_self, smul_zero, add_zero] at hs
    rw [hs]
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, w.prop.2, one_smul]
  rw [eq]
  calc
    ‖∑ i ∈ T, w.val i • ((v i).val - (v j).val)‖ ≤
      ∑ i ∈ T, ‖w.val i • ((v i).val - (v j).val)‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ T, ((n : ℝ) + 1)⁻¹ * d := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (w.prop.1 i)]
      change ((n : ℝ) + 1)⁻¹ * ‖(v i).val - (v j).val‖ ≤ _
      apply mul_le_mul_of_nonneg_left _ (w.prop.1 i)
      simpa only [Subtype.dist_eq, dist_eq_norm] using h i j
    _ = _ := by
      have hT : T.card = n := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
        exact Nat.add_sub_cancel _ _
      simp only [Finset.sum_const, hT, nsmul_eq_mul]
      rw [div_eq_mul_inv, mul_assoc]

lemma simplexCenter_dist_hull {m n : ℕ} (v : Vertices (BarySimplex m) n)
    (d : ℝ) (h : ∀ i j, dist (v i) (v j) ≤ d) (x : BarySimplex n) :
    dist (simplexCenter m n v) (affineSimplex v x) ≤ (n : ℝ) / (n + 1) * d := by
  rw [dist_comm]
  apply affineSimplex_dist_point
  intro i
  rw [dist_comm]
  exact simplexCenter_dist_vertex v d h i

end
end OMA.IntervalBundleProof

namespace OMA.IntervalBundleProof

open Set
open scoped BigOperators

noncomputable section

lemma mem_support_sum_exists {α ι A : Type*} [AddCommMonoid A] {s : Finset ι}
    {f : ι → α →₀ A} {a : α} (h : a ∈ (∑ i ∈ s, f i).support) :
    ∃ i ∈ s, a ∈ (f i).support := by
  classical
  by_contra! hn
  apply Finsupp.mem_support_iff.mp h
  rw [Finsupp.finset_sum_apply]
  exact Finset.sum_eq_zero fun i hi => Finsupp.notMem_support_iff.mp (hn i hi)

lemma mem_vertexSubdivision_succ {α : Type*} (center : ∀ n, Vertices α n → α)
    (n : ℕ) (v : Vertices α (n + 1)) (w : Vertices α (n + 1)) (z : ℤ)
    (hw : w ∈ (vertexSubdivision center (n + 1) (Finsupp.single v z)).support) :
    ∃ (i : Fin (n + 2)) (u : Vertices α n),
      u ∈ (vertexSubdivision center n (Finsupp.single (v ∘ i.succAbove) z)).support ∧
      w = Fin.cons (center (n + 1) v) u := by
  classical
  let g : Fin (n + 2) → VertexChain α n :=
    fun i => (-1 : ℤ) ^ i.val •
      vertexSubdivision center n (Finsupp.single (v ∘ i.succAbove) z)
  let c : VertexChain α n := ∑ i, g i
  let f : Vertices α n → Vertices α (n + 1) :=
    Fin.cons (α := fun _ : Fin (n + 2) => α) (center (n + 1) v)
  have e₁ : vertexSubdivision center n (vertexBoundary α n (Finsupp.single v z)) = c := by
    simp only [vertexBoundary_single, map_sum, map_smul, c, g]
  have e₂ : vertexSubdivision center (n + 1) (Finsupp.single v z) = Finsupp.mapDomain f c := by
    rw [vertexSubdivision_single center n v z, e₁]
    rfl
  have hMap : w ∈ (Finsupp.mapDomain f c).support := e₂ ▸ hw
  have hImage : w ∈ c.support.image f := Finsupp.mapDomain_support hMap
  obtain ⟨u, hu, he⟩ := Finset.mem_image.mp hImage
  have huSum : u ∈ (∑ i, g i).support := hu
  obtain ⟨i, _, hi⟩ := mem_support_sum_exists huSum
  have hi' : u ∈ (vertexSubdivision center n (Finsupp.single (v ∘ i.succAbove) z)).support :=
    Finsupp.support_smul hi
  exact ⟨i, u, hi', he.symm⟩

lemma vertexSubdivision_mesh_single {m n : ℕ} (v : Vertices (BarySimplex m) n)
    (z : ℤ) (w : Vertices (BarySimplex m) n)
    (hw : w ∈ (vertexSubdivision (simplexCenter m) n (Finsupp.single v z)).support)
    (d : ℝ) (h : ∀ i j, dist (v i) (v j) ≤ d) :
    (∀ i, w i ∈ range (affineSimplex v)) ∧
      (∀ i j, dist (w i) (w j) ≤ (n : ℝ) / (n + 1) * d) := by
  induction n with
  | zero =>
    letI : Subsingleton (Fin (0 + 1)) := inferInstanceAs (Subsingleton (Fin 1))
    change w ∈ (Finsupp.single v z).support at hw
    have hEq := Finsupp.support_single_subset hw
    rw [Finset.mem_singleton] at hEq
    subst w
    constructor
    · intro i
      refine ⟨simplexUniform 0, ?_⟩
      apply Subtype.ext
      change (∑ j : Fin 1, (simplexUniform 0).val j • (v j).val) = (v i).val
      rw [Subsingleton.elim i 0, Fin.sum_univ_one]
      simp [simplexUniform]
    · intro i j
      rw [Subsingleton.elim j i]
      simp
  | succ n ih =>
    obtain ⟨face, u, hu, rfl⟩ := mem_vertexSubdivision_succ (simplexCenter m) n v w z hw
    obtain ⟨huHull, huDist⟩ :=
      ih (v ∘ face.succAbove) u hu (fun i j => h _ _)
    have hHull (i : Fin (n + 1)) : u i ∈ range (affineSimplex v) := by
      obtain ⟨x, hx⟩ := huHull i
      exact ⟨stdSimplex.map face.succAbove x, (affineSimplex_apply_map _ _ _).trans hx⟩
    have hd : 0 ≤ d := by simpa using h 0 0
    have hFactor : (n : ℝ) / (n + 1) ≤ (n + 1 : ℝ) / (n + 1 + 1) := by
      apply (div_le_div_iff₀ (by positivity) (by positivity)).2
      linarith
    constructor
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact ⟨simplexUniform (n + 1), rfl⟩
      · simpa using hHull j
    · intro i j
      refine Fin.cases ?_ (fun i => ?_) i
      · refine Fin.cases ?_ (fun j => ?_) j
        · simp
          positivity
        · obtain ⟨x, hx⟩ := hHull j
          simpa only [Fin.cons_zero, Fin.cons_succ, hx, Nat.cast_succ] using
            simplexCenter_dist_hull v d h x
      · refine Fin.cases ?_ (fun j => ?_) j
        · obtain ⟨x, hx⟩ := hHull i
          simpa only [Fin.cons_zero, Fin.cons_succ, hx, Nat.cast_succ, dist_comm] using
            simplexCenter_dist_hull v d h x
        · simpa only [Fin.cons_succ, Nat.cast_succ] using
            (huDist i j).trans (mul_le_mul_of_nonneg_right hFactor hd)

end
end OMA.IntervalBundleProof

namespace OMA.IntervalBundleProof

open CategoryTheory Simplicial Set Filter
open scoped BigOperators Topology

universe u

noncomputable section

def supportedChains {A V : Type*} [AddCommGroup V] [Module ℤ V]
    (P : A → Prop) : Submodule ℤ (A →₀ V) where
  carrier := {c | ∀ a ∈ c.support, P a}
  zero_mem' := by simp
  add_mem' {a b} ha hb x hx := by
    classical
    rcases Finset.mem_union.mp (Finsupp.support_add hx) with h | h
    · exact ha x h
    · exact hb x h
  smul_mem' z a ha x hx := by
    apply ha x
    apply Finsupp.mem_support_iff.mpr
    intro h
    apply Finsupp.mem_support_iff.mp hx
    change (Finsupp.applyAddHom x) (z • a) = 0
    rw [map_zsmul, show Finsupp.applyAddHom x a = 0 from h, zsmul_zero]

lemma supportedChains_single {A V : Type*} [AddCommGroup V] [Module ℤ V]
    {P : A → Prop} {a : A} (ha : P a) (z : V) :
    Finsupp.single a z ∈ supportedChains P := by
  intro b hb
  simpa only [Finset.mem_singleton.mp (Finsupp.support_single_subset hb)] using ha

lemma linearMap_mem_supportedChains
    {A B V W : Type*} [AddCommGroup V] [Module ℤ V] [AddCommGroup W] [Module ℤ W]
    (f : (A →₀ V) →ₗ[ℤ] (B →₀ W)) (P : A → Prop) (Q : B → Prop)
    (h : ∀ a, P a → ∀ z, f (Finsupp.single a z) ∈ supportedChains Q)
    {c : A →₀ V} (hc : c ∈ supportedChains P) : f c ∈ supportedChains Q := by
  classical
  induction c using Finsupp.induction with
  | zero => rw [map_zero]; exact (supportedChains Q).zero_mem
  | single_add a z c ha hz ih =>
    rw [map_add]
    change (∀ b ∈ (Finsupp.single a z + c).support, P b) at hc
    apply (supportedChains Q).add_mem
    · apply h a _ z
      apply hc a (Finsupp.mem_support_iff.mpr _)
      have ha₀ := Finsupp.notMem_support_iff.mp ha
      simpa [Finsupp.add_apply, ha₀] using hz
    · apply ih
      intro b hb
      apply hc b (Finsupp.mem_support_iff.mpr _)
      have hne : a ≠ b := fun e => ha (e.symm ▸ hb)
      simpa [Finsupp.add_apply, Finsupp.single_eq_of_ne hne.symm] using
        (Finsupp.mem_support_iff.mp hb)

def CoverSmall (X : TopCat.{u}) {ι : Type*} (U : ι → Set X)
    {n : ℕ} (x : Simplex X n) : Prop :=
  ∃ i, range (X.toSSetObjEquiv _ x) ⊆ U i

def smallChains (X : TopCat.{u}) {ι : Type*} (U : ι → Set X) (n : ℕ) :
    Submodule ℤ (Chain X n) :=
  supportedChains (CoverSmall X U)

lemma realizeVertices_mem_supported {X : TopCat.{u}} {m n : ℕ} (x : Simplex X m)
    (P : Simplex X n → Prop) {c : VertexChain (BarySimplex m) n}
    (hc : c ∈ supportedChains (fun v => P (affineRealization x v))) :
    realizeVertices x n c ∈ supportedChains P :=
  linearMap_mem_supportedChains _ _ _ (fun v hv z => by
    rw [realizeVertices_single]
    exact supportedChains_single hv _) hc

lemma affineRealization_range {X : TopCat.{u}} {m n : ℕ} (x : Simplex X m)
    (v : Vertices (BarySimplex m) n) :
    range (X.toSSetObjEquiv _ (affineRealization x v)) ⊆ range (X.toSSetObjEquiv _ x) := by
  rintro b ⟨y, rfl⟩
  exact ⟨affineSimplex v y, by simp [affineRealization]⟩

lemma smallChains_boundary {X : TopCat.{u}} {ι : Type*} (U : ι → Set X) (n : ℕ)
    {c : Chain X (n + 1)} (hc : c ∈ smallChains X U (n + 1)) :
    boundary X n c ∈ smallChains X U n := by
  refine linearMap_mem_supportedChains (boundary X n) (CoverSmall X U) (CoverSmall X U) ?_ hc
  intro x hx z
  obtain ⟨i, hi⟩ := hx
  rw [boundary_single]
  apply (smallChains X U n).sum_mem
  intro j hj
  apply (smallChains X U n).smul_mem
  apply supportedChains_single
  refine ⟨i, ?_⟩
  rintro _ ⟨y, rfl⟩
  rw [TopCat.toSSetObjEquiv_δ_apply]
  exact hi ⟨_, rfl⟩

lemma smallChains_subdivision {X : TopCat.{u}} {ι : Type*} (U : ι → Set X) (n : ℕ)
    {c : Chain X n} (hc : c ∈ smallChains X U n) :
    subdivision X n c ∈ smallChains X U n := by
  refine linearMap_mem_supportedChains (subdivision X n) (CoverSmall X U) (CoverSmall X U) ?_ hc
  intro x hx z
  obtain ⟨i, hi⟩ := hx
  rw [subdivision_single]
  apply realizeVertices_mem_supported
  intro v hv
  exact ⟨i, (affineRealization_range x v).trans hi⟩

lemma smallChains_prism {X : TopCat.{u}} {ι : Type*} (U : ι → Set X) (n : ℕ)
    {c : Chain X n} (hc : c ∈ smallChains X U n) :
    subdivisionPrism X n c ∈ smallChains X U (n + 1) := by
  refine linearMap_mem_supportedChains (subdivisionPrism X n) (CoverSmall X U) (CoverSmall X U) ?_ hc
  intro x hx z
  obtain ⟨i, hi⟩ := hx
  rw [subdivisionPrism_single]
  apply realizeVertices_mem_supported
  intro v hv
  exact ⟨i, (affineRealization_range x v).trans hi⟩

lemma iterate_vertexSubdivision_mesh {m n : ℕ} (k : ℕ) (d : ℝ)
    (c : VertexChain (BarySimplex m) n)
    (hc : c ∈ supportedChains (fun v => ∀ i j, dist (v i) (v j) ≤ d)) :
    ((vertexSubdivision (simplexCenter m) n)^[k]) c ∈ supportedChains
      (fun v => ∀ i j, dist (v i) (v j) ≤ ((n : ℝ) / (n + 1)) ^ k * d) := by
  induction k with
  | zero => simpa using hc
  | succ k ih =>
    rw [Function.iterate_succ_apply', pow_succ', mul_assoc]
    let D := ((n : ℝ) / (n + 1)) ^ k * d
    refine linearMap_mem_supportedChains (vertexSubdivision (simplexCenter m) n)
      (fun v => ∀ i j, dist (v i) (v j) ≤ D)
      (fun v => ∀ i j, dist (v i) (v j) ≤ (n : ℝ) / (n + 1) * D) ?_ ih
    intro v hv z w hw
    exact (vertexSubdivision_mesh_single v z w hw D hv).2

lemma iterate_subdivision_realize {X : TopCat.{u}} {m n : ℕ} (x : Simplex X m)
    (c : VertexChain (BarySimplex m) n) (k : ℕ) :
    ((subdivision X n)^[k]) (realizeVertices x n c) =
      realizeVertices x n (((vertexSubdivision (simplexCenter m) n)^[k]) c) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [Function.iterate_succ_apply', ih, subdivision_realize]

lemma eventually_small_single {X : TopCat.{u}} {ι : Type*} (U : ι → Set X)
    (hU : ∀ i, IsOpen (U i)) (hcover : ⋃ i, U i = univ) {n : ℕ}
    (x : Simplex X n) (z : ULift.{u} ℤ) :
    ∀ᶠ k in atTop, ((subdivision X n)^[k]) (Finsupp.single x z) ∈ smallChains X U n := by
  let f : C(BarySimplex n, X) := X.toSSetObjEquiv _ x
  obtain ⟨δ, hδ, hball⟩ := lebesgue_number_lemma_of_metric
    (s := (univ : Set (BarySimplex n))) isCompact_univ
    (fun i => (hU i).preimage f.continuous) (by
      intro a _
      obtain ⟨i, hi⟩ := mem_iUnion.mp (show f a ∈ ⋃ i, U i from hcover.symm ▸ mem_univ _)
      exact mem_iUnion.mpr ⟨i, hi⟩)
  obtain ⟨d, hd⟩ := Metric.isBounded_iff.mp (Set.finite_range (modelVertices n)).isBounded
  have hdist (i j : Fin (n + 1)) : dist (modelVertices n i) (modelVertices n j) ≤ d :=
    hd (mem_range_self i) (mem_range_self j)
  have hpow : Tendsto (fun k : ℕ => ((n : ℝ) / (n + 1)) ^ k * d)
      atTop (𝓝 (0 : ℝ)) := by
    have hf : (n : ℝ) / (n + 1) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hf).mul_const d
  filter_upwards [hpow (Iio_mem_nhds hδ)] with k hk
  have hre : realizeVertices x n (Finsupp.single (modelVertices n) z.down) = Finsupp.single x z := by
    rw [realizeVertices_single, affineRealization_model]
  rw [← hre, iterate_subdivision_realize]
  apply realizeVertices_mem_supported
  have h := iterate_vertexSubdivision_mesh k d (Finsupp.single (modelVertices n) z.down)
    (supportedChains_single hdist _)
  intro v hv
  obtain ⟨i, hi⟩ := hball (v 0) (mem_univ _)
  refine ⟨i, ?_⟩
  rintro _ ⟨a, rfl⟩
  have hmem : affineSimplex v a ∈ Metric.ball (v 0) δ := by
    apply (affineSimplex_dist_point v (v 0) _ (fun j => h v hv j 0) a).trans_lt
    exact hk
  simpa [affineRealization, f] using hi hmem

lemma eventually_small_chains {X : TopCat.{u}} {ι : Type*} (U : ι → Set X)
    (hU : ∀ i, IsOpen (U i)) (hcover : ⋃ i, U i = univ) (n : ℕ) (c : Chain X n) :
    ∀ᶠ k in atTop, ((subdivision X n)^[k]) c ∈ smallChains X U n := by
  have hadd (k : ℕ) (a b : Chain X n) :
      ((subdivision X n)^[k]) (a + b) =
        ((subdivision X n)^[k]) a + ((subdivision X n)^[k]) b := by
    induction k with
    | zero => rfl
    | succ k ih => simp only [Function.iterate_succ_apply', ih, map_add]
  induction c using Finsupp.induction with
  | zero =>
    have hz (k : ℕ) : ((subdivision X n)^[k]) (0 : Chain X n) = 0 := by
      induction k with
      | zero => rfl
      | succ k ih => simp only [Function.iterate_succ_apply', ih, map_zero]
    exact Eventually.of_forall fun k => by rw [hz k]; exact (smallChains X U n).zero_mem
  | single_add x z c hx hz ih =>
    filter_upwards [eventually_small_single U hU hcover x z, ih] with k hk hk'
    rw [hadd]
    exact (smallChains X U n).add_mem hk hk'

end
end OMA.IntervalBundleProof

namespace OMA.IntervalBundleProof

open CategoryTheory Category HomologicalComplex

universe u

noncomputable section

abbrev ZComplex := ChainComplex (ModuleCat.{u} ℤ) ℕ

lemma cycleLift_exists (K : ZComplex) {n : ℕ} (x : K.X n)
    (hx : K.d n ((ComplexShape.down ℕ).next n) x = 0) :
    ∃ z : K.cycles n, K.iCycles n z = x := by
  let S := ShortComplex.mk (K.iCycles n) (K.d n ((ComplexShape.down ℕ).next n)) (K.iCycles_d n ((ComplexShape.down ℕ).next n))
  exact S.moduleCat_exact_iff.mp
    (S.exact_of_f_is_kernel (K.cyclesIsKernel n ((ComplexShape.down ℕ).next n) rfl)) x hx

lemma cycleBoundary_iff (K : ZComplex) (n : ℕ) (z : K.cycles n) :
    K.homologyπ n z = 0 ↔ ∃ x : K.X (n + 1), K.d (n + 1) n x = K.iCycles n z := by
  let S := ShortComplex.mk (K.toCycles (n + 1) n) (K.homologyπ n)
    (K.toCycles_comp_homologyπ (n + 1) n)
  have hh : (ComplexShape.down ℕ).prev n = n + 1 :=
    (ComplexShape.down ℕ).prev_eq' (i := n) rfl
  have he := S.moduleCat_exact_iff.mp
    (S.exact_of_g_is_cokernel (K.homologyIsCokernel (n + 1) n hh))
  have hd (x : K.X (n + 1)) : K.iCycles n (K.toCycles (n + 1) n x) =
      K.d (n + 1) n x := congr($(K.toCycles_i (n + 1) n) x)
  refine ⟨fun h => ?_, ?_⟩
  · obtain ⟨x, hx⟩ := he z h
    exact ⟨x, (hd x).symm.trans (congrArg (K.iCycles n) hx)⟩
  · rintro ⟨x, hx⟩
    have h : K.toCycles (n + 1) n x = z :=
      (ModuleCat.mono_iff_injective _).mp inferInstance ((hd x).trans hx)
    rw [← h]
    exact congr($(K.toCycles_comp_homologyπ (n + 1) n) x)

lemma homologyMap_bijective_of_lift {K L : ZComplex} (f : K ⟶ L) (n : ℕ)
    (h₁ : ∀ y : L.X n, L.d n ((ComplexShape.down ℕ).next n) y = 0 →
      ∃ x : K.X n, K.d n ((ComplexShape.down ℕ).next n) x = 0 ∧
        ∃ b : L.X (n + 1), L.d (n + 1) n b = y - f.f n x)
    (h₂ : ∀ x : K.X n, K.d n ((ComplexShape.down ℕ).next n) x = 0 →
      (∃ b : L.X (n + 1), L.d (n + 1) n b = f.f n x) →
      ∃ a : K.X (n + 1), K.d (n + 1) n a = x) :
    Function.Bijective (homologyMap f n) := by
  have hk : Function.Surjective (K.homologyπ n) := (ModuleCat.epi_iff_surjective _).mp inferInstance
  have hl : Function.Surjective (L.homologyπ n) := (ModuleCat.epi_iff_surjective _).mp inferInstance
  have hπ (z : K.cycles n) : homologyMap f n (K.homologyπ n z) =
      L.homologyπ n (cyclesMap f n z) :=
    congr($(homologyπ_naturality f n) z)
  have hι (z : K.cycles n) : L.iCycles n (cyclesMap f n z) = f.f n (K.iCycles n z) :=
    congr($(cyclesMap_i f n) z)
  constructor
  · apply (injective_iff_map_eq_zero (homologyMap f n).hom).mpr
    intro a ha
    obtain ⟨z, rfl⟩ := hk a
    have hzero : L.homologyπ n (cyclesMap f n z) = 0 := (hπ z).symm.trans ha
    obtain ⟨b, hb⟩ := (cycleBoundary_iff L n _).mp hzero
    apply (cycleBoundary_iff K n z).mpr
    exact h₂ _ congr($(K.iCycles_d n ((ComplexShape.down ℕ).next n)) z) ⟨b, hb.trans (hι z)⟩
  · intro b
    obtain ⟨w, rfl⟩ := hl b
    obtain ⟨x, hx, a, ha⟩ := h₁ _ congr($(L.iCycles_d n ((ComplexShape.down ℕ).next n)) w)
    obtain ⟨z, hz⟩ := cycleLift_exists K x hx
    refine ⟨K.homologyπ n z, ?_⟩
    rw [hπ]
    have hzero : L.homologyπ n (w - cyclesMap f n z) = 0 := by
      apply (cycleBoundary_iff L n _).mpr
      refine ⟨a, ha.trans ?_⟩
      symm
      rw [map_sub, hι, hz]
      rfl
    rw [map_sub, sub_eq_zero] at hzero
    exact hzero.symm

lemma quasiIso_of_lift {K L : ZComplex} (f : K ⟶ L)
    (h₁ : ∀ (n : ℕ) (y : L.X n), L.d n ((ComplexShape.down ℕ).next n) y = 0 →
      ∃ x : K.X n, K.d n ((ComplexShape.down ℕ).next n) x = 0 ∧
        ∃ b : L.X (n + 1), L.d (n + 1) n b = y - f.f n x)
    (h₂ : ∀ (n : ℕ) (x : K.X n), K.d n ((ComplexShape.down ℕ).next n) x = 0 →
      (∃ b : L.X (n + 1), L.d (n + 1) n b = f.f n x) →
      ∃ a : K.X (n + 1), K.d (n + 1) n a = x) :
    QuasiIso f := by
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  obtain ⟨hi, hs⟩ := homologyMap_bijective_of_lift f n (h₁ n) (h₂ n)
  letI := (ModuleCat.mono_iff_injective _).mpr hi
  letI := (ModuleCat.epi_iff_surjective _).mpr hs
  exact isIso_of_mono_of_epi (homologyMap f n)

end
end OMA.IntervalBundleProof

namespace OMA.IntervalBundleProof

open CategoryTheory Category HomologicalComplex Set Filter

universe u

noncomputable section

def smallSubdivisionHomotopy (X : TopCat.{u}) (n : ℕ) : ℕ →
    Chain X n → Chain X (n + 1)
  | 0 => fun _ => 0
  | k + 1 => fun c =>
    smallSubdivisionHomotopy X n k c + subdivisionPrism X n (((subdivision X n)^[k]) c)

lemma iterate_subdivision_boundary (X : TopCat.{u}) (n k : ℕ) (c : Chain X (n + 1)) :
    boundary X n (((subdivision X (n + 1))^[k]) c) =
      ((subdivision X n)^[k]) (boundary X n c) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [Function.iterate_succ_apply', ← subdivision_boundary, ih]

lemma subdivision_zero_apply (X : TopCat.{u}) (c : Chain X 0) : subdivision X 0 c = c := by
  induction c using Finsupp.induction with
  | zero => rw [map_zero]
  | single_add x z c hx hz ih =>
    rw [map_add, ih, subdivision_single]
    change realizeVertices x 0 (Finsupp.single (modelVertices 0) z.down) + c = _
    rw [realizeVertices_single, affineRealization_model]

lemma subdivisionPrism_zero_apply (X : TopCat.{u}) (c : Chain X 0) :
    subdivisionPrism X 0 c = 0 := by
  induction c using Finsupp.induction with
  | zero => rw [map_zero]
  | single_add x z c hx hz ih =>
    rw [map_add, ih, subdivisionPrism_single]
    change realizeVertices x 1 0 + 0 = _
    rw [map_zero, add_zero]

def SingularCycle (X : TopCat.{u}) : (n : ℕ) → Chain X n → Prop
  | 0, _ => True
  | j + 1, c => boundary X j c = 0

lemma iterate_subdivision_zero (X : TopCat.{u}) (n k : ℕ) :
    ((subdivision X n)^[k]) (0 : Chain X n) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [Function.iterate_succ_apply', ih, map_zero]

lemma subdivision_cycle_boundary (X : TopCat.{u}) (n k : ℕ) (c : Chain X n)
    (hc : SingularCycle X n c) :
    boundary X n (smallSubdivisionHomotopy X n k c) = c - ((subdivision X n)^[k]) c := by
  induction k with
  | zero => simp [smallSubdivisionHomotopy]
  | succ k ih =>
    have hstep : boundary X n (subdivisionPrism X n (((subdivision X n)^[k]) c)) =
        ((subdivision X n)^[k]) c - subdivision X n (((subdivision X n)^[k]) c) := by
      cases n with
      | zero => rw [subdivisionPrism_zero_apply, map_zero, subdivision_zero_apply, sub_self]
      | succ j =>
        have hb : boundary X j c = 0 := hc
        have hb' : boundary X j (((subdivision X (j + 1))^[k]) c) = 0 := by
          rw [iterate_subdivision_boundary, hb]
          exact iterate_subdivision_zero X j k
        have h := subdivision_homotopy X j (((subdivision X (j + 1))^[k]) c)
        rwa [hb', map_zero, add_zero] at h
    change boundary X n (smallSubdivisionHomotopy X n k c +
      subdivisionPrism X n (((subdivision X n)^[k]) c)) = _
    rw [map_add, ih, hstep, Function.iterate_succ_apply']
    abel

lemma iterate_subdivision_small {X : TopCat.{u}} {ι : Type*} (U : ι → Set X)
    (n k : ℕ) (c : Chain X n) (hc : c ∈ smallChains X U n) :
    ((subdivision X n)^[k]) c ∈ smallChains X U n := by
  induction k with
  | zero => exact hc
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact smallChains_subdivision U n ih

lemma subdivisionHomotopy_small {X : TopCat.{u}} {ι : Type*} (U : ι → Set X)
    (n k : ℕ) (c : Chain X n) (hc : c ∈ smallChains X U n) :
    smallSubdivisionHomotopy X n k c ∈ smallChains X U (n + 1) := by
  induction k with
  | zero => exact (smallChains X U (n + 1)).zero_mem
  | succ k ih =>
    exact (smallChains X U (n + 1)).add_mem ih
      (smallChains_prism U n (iterate_subdivision_small U n k c hc))

lemma chainIso_boundary (X : TopCat.{u}) (n : ℕ) (c : Chain X (n + 1)) :
    (chainIso X n).hom (boundary X n c) =
      (SChain X).d (n + 1) n ((chainIso X (n + 1)).hom c) := by
  change (chainIso X n).hom (((chainIso X (n + 1)).hom ≫
    (SChain X).d (n + 1) n ≫ (chainIso X n).inv) c) = _
  simp only [ModuleCat.comp_apply]
  exact congr($((chainIso X n).inv_hom_id) _)

def coverDiff (X : TopCat.{u}) {ι : Type*} (U : ι → Set X) (n : ℕ) :
    ModuleCat.of ℤ (smallChains X U (n + 1)) ⟶ ModuleCat.of ℤ (smallChains X U n) :=
  ModuleCat.ofHom ((boundary X n).restrict (fun _ hx => smallChains_boundary U n hx))

abbrev coverChainComplex (X : TopCat.{u}) {ι : Type*} (U : ι → Set X) : ZComplex.{u} :=
  ChainComplex.of (fun n => ModuleCat.of ℤ (smallChains X U n)) (coverDiff X U) (by
    intro n
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro c
    apply Subtype.ext
    apply (ModuleCat.mono_iff_injective (chainIso X n).hom).mp inferInstance
    change (chainIso X n).hom (boundary X n (boundary X (n + 1) c.val)) =
      (chainIso X n).hom 0
    rw [chainIso_boundary, chainIso_boundary, map_zero]
    exact congr($((SChain X).d_comp_d (n + 2) (n + 1) n) _))

def coverInclusion (X : TopCat.{u}) {ι : Type*} (U : ι → Set X) :
    coverChainComplex X U ⟶ SChain X :=
  ChainComplex.ofHom (fun n => ModuleCat.ofHom (smallChains X U n).subtype ≫ (chainIso X n).hom)
    (fun n => by
      change _ = ChainComplex.of.d (fun k => ModuleCat.of ℤ (smallChains X U k))
        (coverDiff X U) (n + 1) n ≫ _
      rw [ChainComplex.of_d]
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro c
      exact (chainIso_boundary X n c.val).symm)

lemma coverInclusion_apply (X : TopCat.{u}) {ι : Type*} (U : ι → Set X) (n : ℕ)
    (c : (coverChainComplex X U).X n) :
    (coverInclusion X U).f n c = (chainIso X n).hom c.val := rfl

lemma coverDiff_apply (X : TopCat.{u}) {ι : Type*} (U : ι → Set X) (n : ℕ)
    (c : (coverChainComplex X U).X (n + 1)) :
    ((coverChainComplex X U).d (n + 1) n c).val = boundary X n c.val := by
  change ((ChainComplex.of.d (fun k => ModuleCat.of ℤ (smallChains X U k))
    (coverDiff X U) (n + 1) n) c).val = _
  rw [ChainComplex.of_d]
  rfl

lemma coverInclusion_quasiIso (X : TopCat.{u}) {ι : Type*} (U : ι → Set X)
    (hU : ∀ i, IsOpen (U i)) (hcover : ⋃ i, U i = univ) :
    QuasiIso (coverInclusion X U) := by
  apply quasiIso_of_lift
  · intro n y hy
    let c := (chainIso X n).inv y
    have hc : (chainIso X n).hom c = y := congr($((chainIso X n).inv_hom_id) y)
    obtain ⟨k, hk⟩ := (eventually_small_chains U hU hcover n c).exists
    have hcyc : SingularCycle X n c := by
      cases n with
      | zero => trivial
      | succ j =>
        apply (ModuleCat.mono_iff_injective (chainIso X j).hom).mp inferInstance
        rw [chainIso_boundary, hc, map_zero]
        rwa [(ComplexShape.down ℕ).next_eq' (j := j) rfl] at hy
    let a : (coverChainComplex X U).X n := ⟨((subdivision X n)^[k]) c, hk⟩
    refine ⟨a, ?_, (chainIso X (n + 1)).hom (smallSubdivisionHomotopy X n k c), ?_⟩
    · cases n with
      | zero =>
        rw [(coverChainComplex X U).shape 0 _ (by simp [ComplexShape.down_Rel])]
        rfl
      | succ j =>
        rw [(ComplexShape.down ℕ).next_eq' (j := j) rfl]
        apply Subtype.ext
        rw [coverDiff_apply, iterate_subdivision_boundary, show boundary X j c = 0 from hcyc]
        exact iterate_subdivision_zero X j k
    · rw [coverInclusion_apply, ← chainIso_boundary, subdivision_cycle_boundary X n k c hcyc,
        map_sub, hc]
  · intro n x hx
    rintro ⟨b, hb⟩
    let c := (chainIso X (n + 1)).inv b
    have hc : (chainIso X (n + 1)).hom c = b := congr($((chainIso X (n + 1)).inv_hom_id) b)
    have hx' : boundary X n c = x.val := by
      apply (ModuleCat.mono_iff_injective (chainIso X n).hom).mp inferInstance
      rw [chainIso_boundary, hc, hb, coverInclusion_apply]
    have hcyc : SingularCycle X n x.val := by
      cases n with
      | zero => trivial
      | succ j =>
        rw [(ComplexShape.down ℕ).next_eq' (j := j) rfl] at hx
        change boundary X j x.val = 0
        rw [← coverDiff_apply X U j x, hx]
        rfl
    obtain ⟨k, hk⟩ := (eventually_small_chains U hU hcover (n + 1) c).exists
    let a : (coverChainComplex X U).X (n + 1) :=
      ⟨((subdivision X (n + 1))^[k]) c + smallSubdivisionHomotopy X n k x.val,
        (smallChains X U (n + 1)).add_mem hk (subdivisionHomotopy_small U n k x.val x.property)⟩
    refine ⟨a, Subtype.ext ?_⟩
    rw [coverDiff_apply]
    change boundary X n (((subdivision X (n + 1))^[k]) c +
      smallSubdivisionHomotopy X n k x.val) = x.val
    rw [map_add, iterate_subdivision_boundary, hx', subdivision_cycle_boundary X n k x.val hcyc]
    abel

end
end OMA.IntervalBundleProof

namespace OMA.IntervalBundleProof

open CategoryTheory Category Limits HomologicalComplex Set Simplicial Opposite
open scoped Topology

universe u

noncomputable section

abbrev subspace (X : TopCat.{u}) (A : Set X) : TopCat.{u} := TopCat.of A

def subspaceMap (X : TopCat.{u}) {A B : Set X} (h : A ⊆ B) :
    subspace X A ⟶ subspace X B :=
  TopCat.ofHom ⟨fun x => ⟨x.val, h x.property⟩, continuous_subtype_val.subtype_mk _⟩

def subspaceInclusion (X : TopCat.{u}) (A : Set X) : subspace X A ⟶ X :=
  TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩

abbrev singularMap {X Y : TopCat.{u}} (f : X ⟶ Y) : SChain X ⟶ SChain Y :=
  (AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj Coeff |>.map f

lemma subspaceMap_comp (X : TopCat.{u}) {A B C : Set X} (h : A ⊆ B) (k : B ⊆ C) :
    subspaceMap X h ≫ subspaceMap X k = subspaceMap X (h.trans k) := rfl

lemma subspaceMap_inclusion (X : TopCat.{u}) {A B : Set X} (h : A ⊆ B) :
    subspaceMap X h ≫ subspaceInclusion X B = subspaceInclusion X A := rfl

lemma singularMap_comp {X Y Z : TopCat.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    singularMap f ≫ singularMap g = singularMap (f ≫ g) :=
  (AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj Coeff |>.map_comp f g |>.symm

lemma chainMap_comp {X Y Z : TopCat.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (n : ℕ)
    (c : Chain X n) :
    chainMap g n (chainMap f n c) = chainMap (f ≫ g) n c := by
  induction c using Finsupp.induction with
  | zero => simp
  | single_add x z c hx hz ih =>
    simp only [map_add, chainMap_single, ih, Functor.map_comp, NatTrans.comp_app, types_comp_apply]

lemma chainIso_chainMap {X Y : TopCat.{u}} (f : X ⟶ Y) (n : ℕ) (c : Chain X n) :
    (chainIso Y n).hom (chainMap f n c) = (singularMap f).f n ((chainIso X n).hom c) := by
  change (chainIso Y n).hom (((chainIso X n).hom ≫ (singularMap f).f n ≫
    (chainIso Y n).inv) c) = _
  exact congr($((chainIso Y n).inv_hom_id) _)

lemma subspace_simplex_range (X : TopCat.{u}) (A : Set X) (n : ℕ) :
    range ((TopCat.toSSet.map (subspaceInclusion X A)).app (op ⦋n⦌)) =
      {x | range (X.toSSetObjEquiv (op ⦋n⦌) x) ⊆ A} := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩ z ⟨a, rfl⟩
    exact ((subspace X A).toSSetObjEquiv _ y a).property
  · intro hx
    let y := X.toSSetObjEquiv _ x
    let z : C(_, subspace X A) :=
      ⟨fun a => ⟨y a, hx (mem_range_self a)⟩, y.continuous.subtype_mk _⟩
    refine ⟨((subspace X A).toSSetObjEquiv _).symm z, ?_⟩
    apply (X.toSSetObjEquiv _).injective
    ext a
    change (((subspace X A).toSSetObjEquiv _) (((subspace X A).toSSetObjEquiv _).symm z) a).val = _
    rw [Equiv.apply_symm_apply]
    rfl

lemma subspace_simplex_injective (X : TopCat.{u}) (A : Set X) (n : ℕ) :
    Function.Injective ((TopCat.toSSet.map (subspaceInclusion X A)).app (op ⦋n⦌)) := by
  intro x y h
  apply ((subspace X A).toSSetObjEquiv _).injective
  ext a
  exact congrArg (fun z => X.toSSetObjEquiv _ z a) h

lemma chainMap_eq_mapDomain {X Y : TopCat.{u}} (f : X ⟶ Y) (n : ℕ) (c : Chain X n) :
    chainMap f n c = Finsupp.mapDomain ((TopCat.toSSet.map f).app (op ⦋n⦌)) c := by
  induction c using Finsupp.induction with
  | zero => simp
  | single_add x z c hx hz ih =>
    simp only [map_add, chainMap_single, ih, Finsupp.mapDomain_add, Finsupp.mapDomain_single]

lemma subspace_chainMap_injective (X : TopCat.{u}) (A : Set X) (n : ℕ) :
    Function.Injective (chainMap (subspaceInclusion X A) n) := by
  intro c d h
  rw [chainMap_eq_mapDomain, chainMap_eq_mapDomain] at h
  exact Finsupp.mapDomain_injective (subspace_simplex_injective X A n) h

lemma subspace_chainMap_range (X : TopCat.{u}) (A : Set X) (n : ℕ) (c : Chain X n) :
    (∃ a, chainMap (subspaceInclusion X A) n a = c) ↔
      c ∈ supportedChains (fun x => range (X.toSSetObjEquiv _ x) ⊆ A) := by
  classical
  let e : Simplex (subspace X A) n ↪ Simplex X n :=
    ⟨_, subspace_simplex_injective X A n⟩
  have he (a : Chain (subspace X A) n) :
      chainMap (subspaceInclusion X A) n a = Finsupp.embDomain e a := by
    rw [chainMap_eq_mapDomain, Finsupp.embDomain_eq_mapDomain]
    rfl
  have hr : range e = {x | range (X.toSSetObjEquiv (op ⦋n⦌) x) ⊆ A} :=
    subspace_simplex_range X A n
  constructor
  · rintro ⟨a, rfl⟩
    intro x hx
    rw [he, Finsupp.support_embDomain] at hx
    obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp hx
    exact (show e y ∈ _ from hr ▸ mem_range_self y)
  · intro hc
    have hs : ↑c.support ⊆ range e := by
      rw [hr]
      exact hc
    refine ⟨Finsupp.comapDomain e c (e.injective.injOn), ?_⟩
    rw [he, Finsupp.embDomain_comapDomain hs]

def toCover (X : TopCat.{u}) {ι : Type*} (U : ι → Set X) (i : ι) :
    SChain (subspace X (U i)) ⟶ coverChainComplex X U :=
  ChainComplex.ofHom (fun n => (chainIso (subspace X (U i)) n).inv ≫ ModuleCat.ofHom
    ((chainMap (subspaceInclusion X (U i)) n).codRestrict (smallChains X U n) (fun a x hx => by
      have h := (subspace_chainMap_range X (U i) n _).mp ⟨a, rfl⟩
      exact ⟨i, h x hx⟩))) (by
    intro n
    have hinj := (ModuleCat.mono_iff_injective (chainIso X n).hom).mp inferInstance
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    apply Subtype.ext
    apply hinj
    change (chainIso X n).hom (((coverChainComplex X U).d (n + 1) n _).val) =
      (chainIso X n).hom (chainMap (subspaceInclusion X (U i)) n _)
    rw [coverDiff_apply]
    change (chainIso X n).hom (boundary X n (chainMap (subspaceInclusion X (U i)) (n + 1)
      ((chainIso (subspace X (U i)) (n + 1)).inv a))) =
      (chainIso X n).hom (chainMap (subspaceInclusion X (U i)) n
        ((chainIso (subspace X (U i)) n).inv ((SChain (subspace X (U i))).d (n + 1) n a)))
    rw [chainIso_boundary, chainIso_chainMap, chainIso_chainMap]
    have h₁ : (chainIso (subspace X (U i)) (n + 1)).hom
        ((chainIso (subspace X (U i)) (n + 1)).inv a) = a :=
      congr($((chainIso (subspace X (U i)) (n + 1)).inv_hom_id) a)
    have h₂ (b : (SChain (subspace X (U i))).X n) :
        (chainIso (subspace X (U i)) n).hom ((chainIso (subspace X (U i)) n).inv b) = b :=
      congr($((chainIso (subspace X (U i)) n).inv_hom_id) b)
    rw [h₁, h₂]
    have hh := (singularMap (subspaceInclusion X (U i))).comm (n + 1) n
    exact congr($hh a))

lemma toCover_apply (X : TopCat.{u}) {ι : Type*} (U : ι → Set X) (i : ι) (n : ℕ)
    (c : (SChain (subspace X (U i))).X n) :
    ((toCover X U i).f n c).val =
      chainMap (subspaceInclusion X (U i)) n ((chainIso (subspace X (U i)) n).inv c) := rfl

lemma toCover_comp (X : TopCat.{u}) {ι : Type*} (U : ι → Set X) (i : ι) :
    toCover X U i ≫ coverInclusion X U = singularMap (subspaceInclusion X (U i)) := by
  ext1 n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  change (coverInclusion X U).f n ((toCover X U i).f n a) = _
  rw [coverInclusion_apply, toCover_apply, chainIso_chainMap]
  have h := (chainIso (subspace X (U i)) n).inv_hom_id
  exact congrArg ((singularMap (subspaceInclusion X (U i))).f n) congr($h a)

lemma coverInclusion_injective (X : TopCat.{u}) {ι : Type*} (U : ι → Set X) (n : ℕ) :
    Function.Injective ((coverInclusion X U).f n) := by
  intro a b hab
  exact Subtype.ext ((ModuleCat.mono_iff_injective (chainIso X n).hom).mp inferInstance hab)

instance (X : TopCat.{u}) {ι : Type*} (U : ι → Set X) : Mono (coverInclusion X U) :=
  HomologicalComplex.mono_of_mono_f _ fun n =>
    (ModuleCat.mono_iff_injective _).mpr (coverInclusion_injective X U n)

abbrev twoOpens (X : TopCat.{u}) (A B : Set X) (b : Bool) : Set X :=
  if b then B else A

lemma smallChains_split (X : TopCat.{u}) (A B : Set X) (n : ℕ)
    (c : Chain X n) (hc : c ∈ smallChains X (twoOpens X A B) n) :
    ∃ a b : Chain X n,
      a ∈ supportedChains (fun x => range (X.toSSetObjEquiv _ x) ⊆ A) ∧
      b ∈ supportedChains (fun x => range (X.toSSetObjEquiv _ x) ⊆ B) ∧ a + b = c := by
  classical
  let P (x : Simplex X n) := range (X.toSSetObjEquiv _ x) ⊆ A
  refine ⟨c.filter P, c.filter (fun x => ¬ P x), ?_, ?_, Finsupp.filter_add_filter_not c P⟩
  · intro x hx
    rw [Finsupp.support_filter, Finset.mem_filter] at hx
    exact hx.2
  · intro x hx
    rw [Finsupp.support_filter, Finset.mem_filter] at hx
    obtain ⟨hx, hP⟩ := hx
    obtain ⟨i, hi⟩ := hc x hx
    cases i with
    | false => exact (hP hi).elim
    | true => exact hi

end
end OMA.IntervalBundleProof

namespace OMA.IntervalBundleProof

open CategoryTheory Category Limits HomologicalComplex Set Opposite

universe u

noncomputable section

def chainPair {K L : ZComplex.{u}} (n : ℕ) (a : K.X n) (b : L.X n) : (K ⊞ L).X n :=
  (biprod.inl : K ⟶ K ⊞ L).f n a + (biprod.inr : L ⟶ K ⊞ L).f n b

lemma chainPair_fst {K L : ZComplex.{u}} (n : ℕ) (a : K.X n) (b : L.X n) :
    (biprod.fst : K ⊞ L ⟶ K).f n (chainPair n a b) = a := by
  rw [chainPair, map_add]
  have h₁ := congr($(biprod_inl_fst_f K L n) a)
  have h₂ := congr($(biprod_inr_fst_f K L n) b)
  change (biprod.fst : K ⊞ L ⟶ K).f n ((biprod.inl : K ⟶ K ⊞ L).f n a) = a at h₁
  change (biprod.fst : K ⊞ L ⟶ K).f n ((biprod.inr : L ⟶ K ⊞ L).f n b) = 0 at h₂
  rw [h₁, h₂, add_zero]

lemma chainPair_snd {K L : ZComplex.{u}} (n : ℕ) (a : K.X n) (b : L.X n) :
    (biprod.snd : K ⊞ L ⟶ L).f n (chainPair n a b) = b := by
  rw [chainPair, map_add]
  have h₁ := congr($(biprod_inl_snd_f K L n) a)
  have h₂ := congr($(biprod_inr_snd_f K L n) b)
  change (biprod.snd : K ⊞ L ⟶ L).f n ((biprod.inl : K ⟶ K ⊞ L).f n a) = 0 at h₁
  change (biprod.snd : K ⊞ L ⟶ L).f n ((biprod.inr : L ⟶ K ⊞ L).f n b) = b at h₂
  rw [h₁, h₂, zero_add]

lemma chainPair_eta {K L : ZComplex.{u}} (n : ℕ) (z : (K ⊞ L).X n) :
    chainPair n ((biprod.fst : K ⊞ L ⟶ K).f n z) ((biprod.snd : K ⊞ L ⟶ L).f n z) = z :=
  congr($(biprod_total_f K L n) z)

lemma chainPair_desc {K L M : ZComplex.{u}} (n : ℕ) (f : K ⟶ M) (g : L ⟶ M)
    (a : K.X n) (b : L.X n) :
    (biprod.desc f g).f n (chainPair n a b) = f.f n a + g.f n b := by
  rw [chainPair, map_add]
  have h₁ : (biprod.desc f g).f n ((biprod.inl : K ⟶ K ⊞ L).f n a) = f.f n a :=
    congr($(biprod_inl_desc_f f g n) a)
  have h₂ : (biprod.desc f g).f n ((biprod.inr : L ⟶ K ⊞ L).f n b) = g.f n b :=
    congr($(biprod_inr_desc_f f g n) b)
  rw [h₁, h₂]

lemma chainPair_lift {K L M : ZComplex.{u}} (n : ℕ) (f : M ⟶ K) (g : M ⟶ L)
    (a : M.X n) :
    (biprod.lift f g).f n a = chainPair n (f.f n a) (g.f n a) := by
  conv_lhs => rw [← chainPair_eta n ((biprod.lift f g).f n a)]
  have h₁ := congr($(biprod_lift_fst_f f g n) a)
  have h₂ := congr($(biprod_lift_snd_f f g n) a)
  exact congrArg₂ (chainPair n) h₁ h₂

def ambientChain (X : TopCat.{u}) (A : Set X) (n : ℕ) :
    (SChain (subspace X A)).X n →ₗ[ℤ] Chain X n :=
  (chainMap (subspaceInclusion X A) n).comp (chainIso (subspace X A) n).inv.hom

lemma ambientChain_injective (X : TopCat.{u}) (A : Set X) (n : ℕ) :
    Function.Injective (ambientChain X A n) :=
  (subspace_chainMap_injective X A n).comp
    ((ModuleCat.mono_iff_injective _).mp (inferInstance : Mono (chainIso (subspace X A) n).inv))

lemma ambientChain_mem (X : TopCat.{u}) (A : Set X) (n : ℕ) (a : (SChain (subspace X A)).X n) :
    ambientChain X A n a ∈ supportedChains (fun x => range (X.toSSetObjEquiv _ x) ⊆ A) :=
  (subspace_chainMap_range X A n _).mp ⟨(chainIso (subspace X A) n).inv a, rfl⟩

lemma ambientChain_exists (X : TopCat.{u}) (A : Set X) (n : ℕ) (a : Chain X n)
    (ha : a ∈ supportedChains (fun x => range (X.toSSetObjEquiv _ x) ⊆ A)) :
    ∃ a', ambientChain X A n a' = a := by
  obtain ⟨r, hr⟩ := (subspace_chainMap_range X A n _).mpr ha
  refine ⟨(chainIso (subspace X A) n).hom r, ?_⟩
  have h := congr($((chainIso (subspace X A) n).hom_inv_id) r)
  exact (congrArg (chainMap (subspaceInclusion X A) n) h).trans hr

lemma ambientChain_map (X : TopCat.{u}) {A B : Set X} (h : A ⊆ B) (n : ℕ)
    (a : (SChain (subspace X A)).X n) :
    ambientChain X B n ((singularMap (subspaceMap X h)).f n a) = ambientChain X A n a := by
  let r := (chainIso (subspace X A) n).inv a
  have hr : (chainIso (subspace X A) n).hom r = a :=
    congr($((chainIso (subspace X A) n).inv_hom_id) a)
  have h₁ : (chainIso (subspace X B) n).inv ((singularMap (subspaceMap X h)).f n a) =
      chainMap (subspaceMap X h) n r := by
    apply (ModuleCat.mono_iff_injective (chainIso (subspace X B) n).hom).mp inferInstance
    rw [chainIso_chainMap, hr]
    exact congr($((chainIso (subspace X B) n).inv_hom_id) _)
  change chainMap (subspaceInclusion X B) n _ = chainMap (subspaceInclusion X A) n r
  rw [h₁, chainMap_comp, subspaceMap_inclusion]

abbrev twoCoverSequence (X : TopCat.{u}) (A B : Set X) : ShortComplex ZComplex.{u} :=
  ShortComplex.mk
    (biprod.lift (singularMap (subspaceMap X (inter_subset_left : A ∩ B ⊆ A)))
      (-singularMap (subspaceMap X (inter_subset_right : A ∩ B ⊆ B))))
    (biprod.desc (toCover X (twoOpens X A B) false) (toCover X (twoOpens X A B) true))
    (by
      rw [← cancel_mono (coverInclusion X (twoOpens X A B)), zero_comp,
        biprod.lift_desc, Preadditive.add_comp, Category.assoc, Category.assoc,
        toCover_comp, toCover_comp, Preadditive.neg_comp, singularMap_comp, singularMap_comp]
      exact add_neg_cancel (singularMap (subspaceInclusion X (A ∩ B))))

lemma twoCoverSequence_shortExact (X : TopCat.{u}) (A B : Set X) :
    (twoCoverSequence X A B).ShortExact := by
  let S := twoCoverSequence X A B
  let K := SChain (subspace X A)
  let L := SChain (subspace X B)
  let iA := singularMap (subspaceMap X (inter_subset_left : A ∩ B ⊆ A))
  let iB := singularMap (subspaceMap X (inter_subset_right : A ∩ B ⊆ B))
  apply shortExact_of_degreewise_shortExact S
  intro n
  let Sn := S.map (eval _ _ n)
  have hf (r : (SChain (subspace X (A ∩ B))).X n) :
      Sn.f r = chainPair n (iA.f n r) (-iB.f n r) := by
    have h : ((-iB).f n) r = -(iB.f n r) := rfl
    exact (chainPair_lift n iA (-iB) r).trans (congrArg (chainPair n (iA.f n r)) h)
  have hg (a : K.X n) (b : L.X n) :
      (Sn.g (chainPair n a b)).val = ambientChain X A n a + ambientChain X B n b := by
    change ((biprod.desc (toCover X (twoOpens X A B) false)
      (toCover X (twoOpens X A B) true)).f n (chainPair n a b)).val = _
    rw [chainPair_desc]
    rfl
  change Sn.ShortExact
  refine ShortComplex.ShortExact.mk' (Sn.moduleCat_exact_iff.mpr ?_)
    ((ModuleCat.mono_iff_injective _).mpr ?_) ((ModuleCat.epi_iff_surjective _).mpr ?_)
  · intro z hz
    let a := (biprod.fst : K ⊞ L ⟶ K).f n z
    let b := (biprod.snd : K ⊞ L ⟶ L).f n z
    have hab : chainPair n a b = z := chainPair_eta n z
    have heq : ambientChain X A n a = -(ambientChain X B n b) := by
      apply eq_neg_iff_add_eq_zero.mpr
      rw [← hg, hab, hz]
      rfl
    have ha := ambientChain_mem X A n a
    have hb := ambientChain_mem X B n b
    obtain ⟨r, hr⟩ := ambientChain_exists X (A ∩ B) n (ambientChain X A n a) (by
      intro x hx
      have hx' : x ∈ (ambientChain X B n b).support := by
        rwa [Finsupp.mem_support_iff, heq, Finsupp.neg_apply, neg_ne_zero, ← Finsupp.mem_support_iff] at hx
      exact subset_inter (ha x hx) (hb x hx'))
    refine ⟨r, ?_⟩
    rw [hf, ← hab]
    congr 1
    · apply ambientChain_injective X A n
      rw [ambientChain_map, hr]
    · apply ambientChain_injective X B n
      rw [map_neg, ambientChain_map, hr, heq, neg_neg]
  · intro x y h
    have hp := (hf x).symm.trans (h.trans (hf y))
    have hh := congrArg ((biprod.fst : K ⊞ L ⟶ K).f n) hp
    rw [chainPair_fst, chainPair_fst] at hh
    apply ambientChain_injective X (A ∩ B) n
    rw [← ambientChain_map X (inter_subset_left : A ∩ B ⊆ A) n x,
      ← ambientChain_map X (inter_subset_left : A ∩ B ⊆ A) n y, hh]
  · intro z
    obtain ⟨a, b, ha, hb, h⟩ := smallChains_split X A B n z.val z.property
    obtain ⟨a', ha'⟩ := ambientChain_exists X A n a ha
    obtain ⟨b', hb'⟩ := ambientChain_exists X B n b hb
    exact ⟨chainPair n a' b', Subtype.ext ((hg a' b').trans (by rw [ha', hb', h]))⟩

end
end OMA.IntervalBundleProof

namespace OMA.IntervalBundleProof

open CategoryTheory Category Limits HomologicalComplex HomologicalComplex.homotopyCofiber

universe u

noncomputable section

variable {K L : ZComplex.{u}} (f : K ⟶ L)

abbrev nextRel (n : ℕ) : (ComplexShape.down ℕ).Rel (n + 1) n := rfl

abbrev coneFst (n : ℕ) := fstX f (n + 1) n (nextRel n)
abbrev coneSnd (n : ℕ) := sndX f n

def conePair (n : ℕ) (a : K.X n) (b : L.X (n + 1)) : (homotopyCofiber f).X (n + 1) :=
  inlX f n (n + 1) (nextRel n) a + inrX f (n + 1) b

lemma conePair_fst (n : ℕ) (a : K.X n) (b : L.X (n + 1)) :
    coneFst f n (conePair f n a b) = a := by
  rw [conePair, map_add]
  have h₁ : coneFst f n (inlX f n (n + 1) (nextRel n) a) = a :=
    congr($(inlX_fstX f n (n + 1) (nextRel n)) a)
  have h₂ : coneFst f n (inrX f (n + 1) b) = 0 :=
    congr($(inrX_fstX f (n + 1) n (nextRel n)) b)
  rw [h₁, h₂, add_zero]

lemma conePair_snd (n : ℕ) (a : K.X n) (b : L.X (n + 1)) :
    coneSnd f (n + 1) (conePair f n a b) = b := by
  rw [conePair, map_add]
  have h₁ : coneSnd f (n + 1) (inlX f n (n + 1) (nextRel n) a) = 0 :=
    congr($(inlX_sndX f n (n + 1) (nextRel n)) a)
  have h₂ : coneSnd f (n + 1) (inrX f (n + 1) b) = b :=
    congr($(inrX_sndX f (n + 1)) b)
  rw [h₁, h₂, zero_add]

lemma cone_ext (n : ℕ) {x y : (homotopyCofiber f).X (n + 1)}
    (h₁ : coneFst f n x = coneFst f n y)
    (h₂ : coneSnd f (n + 1) x = coneSnd f (n + 1) y) : x = y := by
  have h : coneFst f n ≫ inlX f n (n + 1) (nextRel n) +
      coneSnd f (n + 1) ≫ inrX f (n + 1) = 𝟙 _ := by
    apply ext_to_X f (n + 1) n (nextRel n)
    all_goals simp [Preadditive.add_comp]
  have he (z : (homotopyCofiber f).X (n + 1)) :
      conePair f n (coneFst f n z) (coneSnd f (n + 1) z) = z := congr($h z)
  rw [← he x, ← he y, h₁, h₂]

lemma cone_ext_zero {x y : (homotopyCofiber f).X 0}
    (h : coneSnd f 0 x = coneSnd f 0 y) : x = y := by
  have eq : coneSnd f 0 ≫ inrX f 0 = 𝟙 _ :=
    sndX_inrX f 0 (by simp [ComplexShape.down])
  exact congr($eq x).symm.trans ((congrArg (inrX f 0) h).trans congr($eq y))

lemma cone_d_snd (n : ℕ) (x : (homotopyCofiber f).X (n + 1)) :
    coneSnd f n ((homotopyCofiber f).d (n + 1) n x) =
      f.f n (coneFst f n x) + L.d (n + 1) n (coneSnd f (n + 1) x) :=
  congr($(d_sndX f (n + 1) n (nextRel n)) x)

lemma cone_d_fst (n : ℕ) (x : (homotopyCofiber f).X (n + 1 + 1)) :
    coneFst f n ((homotopyCofiber f).d (n + 1 + 1) (n + 1) x) =
      -(K.d (n + 1) n (coneFst f (n + 1) x)) :=
  congr($(d_fstX f (n + 1 + 1) (n + 1) n (nextRel (n + 1)) (nextRel n)) x)

lemma chain_d_comp_elem (C : ZComplex.{u}) (n : ℕ) (x : C.X (n + 1 + 1)) :
    C.d (n + 1) n (C.d (n + 1 + 1) (n + 1) x) = 0 :=
  congr($(C.d_comp_d (n + 1 + 1) (n + 1) n) x)

lemma chain_comm_elem (n : ℕ) (x : K.X (n + 1)) :
    L.d (n + 1) n (f.f (n + 1) x) = f.f n (K.d (n + 1) n x) :=
  congr($(f.comm (n + 1) n) x)

def coneToCokernel : homotopyCofiber f ⟶ cokernel f :=
  homotopyCofiber.desc f (cokernel.π f) (Homotopy.ofEq (cokernel.condition f))

lemma coneToCokernel_f (n : ℕ) :
    (coneToCokernel f).f n = coneSnd f n ≫ (cokernel.π f).f n := by
  by_cases hn : (ComplexShape.down ℕ).Rel n ((ComplexShape.down ℕ).next n)
  · rw [coneToCokernel, desc_f _ _ _ _ _ hn]
    simp [Homotopy.ofEq]
  · exact desc_f' _ _ _ _ hn

lemma coneToCokernel_apply (n : ℕ) (x : (homotopyCofiber f).X n) :
    (coneToCokernel f).f n x = (cokernel.π f).f n (coneSnd f n x) :=
  congr($(coneToCokernel_f f n) x)

lemma cokernelπ_surjective (n : ℕ) : Function.Surjective ((cokernel.π f).f n) :=
  (ModuleCat.epi_iff_surjective _).mp inferInstance

lemma cokernelπ_exact (n : ℕ) (z : L.X n) :
    (cokernel.π f).f n z = 0 ↔ ∃ a : K.X n, f.f n a = z := by
  let S := ShortComplex.cokernelSequence f
  let T := S.map (eval _ _ n)
  have hS : S.Exact := ShortComplex.cokernelSequence_exact f
  exact ⟨(ShortComplex.moduleCat_exact_iff T).mp (hS.map (eval _ _ n)) z, by
    rintro ⟨a, rfl⟩
    exact congr($((congrArg (fun g : K ⟶ cokernel f => g.f n) (cokernel.condition f))) a)⟩

lemma coneToCokernel_quasiIso (hf : ∀ n, Function.Injective (f.f n)) :
    QuasiIso (coneToCokernel f) := by
  apply quasiIso_of_lift
  · intro n y hy
    obtain ⟨b, hb⟩ := cokernelπ_surjective f n y
    cases n with
    | zero =>
      refine ⟨inrX f 0 b, ?_, 0, ?_⟩
      · have h : (homotopyCofiber f).d 0 ((ComplexShape.down ℕ).next 0) = 0 :=
          (homotopyCofiber f).shape _ _ (by simp [ComplexShape.down])
        rw [h]
        rfl
      · have h : coneSnd f 0 (inrX f 0 b) = b := congr($(inrX_sndX f 0) b)
        rw [map_zero, coneToCokernel_apply, h, hb, sub_self]
    | succ n =>
      rw [(ComplexShape.down ℕ).next_eq' (nextRel n)] at hy
      have hdy : (cokernel.π f).f n (L.d (n + 1) n b) = 0 := by
        rw [← chain_comm_elem, hb, hy]
      obtain ⟨a, ha⟩ := (cokernelπ_exact f n _).mp hdy
      refine ⟨conePair f n (-a) b, ?_, 0, ?_⟩
      · rw [(ComplexShape.down ℕ).next_eq' (nextRel n)]
        have hs : coneSnd f n ((homotopyCofiber f).d (n + 1) n
            (conePair f n (-a) b)) = 0 := by
          rw [cone_d_snd, conePair_snd, conePair_fst, map_neg, ha, neg_add_cancel]
        cases n with
        | zero => exact cone_ext_zero f (hs.trans (map_zero _).symm)
        | succ n =>
          apply cone_ext f n
          · rw [cone_d_fst, conePair_fst, map_neg, neg_neg, map_zero]
            apply (hf n)
            rw [← chain_comm_elem, ha, chain_d_comp_elem, map_zero]
          · exact hs.trans (map_zero _).symm
      · rw [map_zero, coneToCokernel_apply, conePair_snd, hb, sub_self]
  · intro n x hx
    rintro ⟨c, hc⟩
    obtain ⟨b, hb⟩ := cokernelπ_surjective f (n + 1) c
    have hy : (cokernel.π f).f n (coneSnd f n x - L.d (n + 1) n b) = 0 := by
      rw [map_sub, ← chain_comm_elem, hb, hc, coneToCokernel_apply, sub_self]
    obtain ⟨a, ha⟩ := (cokernelπ_exact f n _).mp hy
    have hs : coneSnd f n ((homotopyCofiber f).d (n + 1) n (conePair f n a b)) =
        coneSnd f n x := by
      rw [cone_d_snd, conePair_fst, conePair_snd, ha, sub_add_cancel]
    refine ⟨conePair f n a b, ?_⟩
    cases n with
    | zero => exact cone_ext_zero f hs
    | succ n =>
      rw [(ComplexShape.down ℕ).next_eq' (nextRel n)] at hx
      apply cone_ext f n _ hs
      rw [cone_d_fst, conePair_fst]
      apply hf n
      rw [map_neg, ← chain_comm_elem, ha, map_sub, chain_d_comp_elem, sub_zero]
      have h := cone_d_snd f n x
      rw [hx, map_zero] at h
      exact (eq_neg_iff_add_eq_zero.mpr h.symm).symm

end
end OMA.IntervalBundleProof

namespace OMA.IntervalBundleProof

open CategoryTheory Category Limits HomologicalComplex HomologicalComplex.homotopyCofiber

universe u

noncomputable section

variable {K L K' L' : ZComplex.{u}} {f : K ⟶ L} {g : K' ⟶ L'}

abbrev coneMap (α : Arrow.mk f ⟶ Arrow.mk g) : homotopyCofiber f ⟶ homotopyCofiber g :=
  mapArrowHom f g (fun n => ⟨n + 1, rfl⟩) α

lemma coneMap_f_snd (α : Arrow.mk f ⟶ Arrow.mk g) (n : ℕ) :
    (coneMap α).f n ≫ coneSnd g n = coneSnd f n ≫ α.right.f n := by
  by_cases hn : (ComplexShape.down ℕ).Rel n ((ComplexShape.down ℕ).next n)
  · simp [mapArrowHom, desc_f _ _ _ _ _ hn, inrCompHomotopy_hom _ _ _ _ hn]
  · simp [mapArrowHom, desc_f' _ _ _ _ hn]

lemma coneMap_f_fst (α : Arrow.mk f ⟶ Arrow.mk g) (n : ℕ) :
    (coneMap α).f (n + 1) ≫ coneFst g n = coneFst f n ≫ α.left.f n := by
  simp [mapArrowHom, desc_f _ _ _ (n + 1) n (nextRel n),
    inrCompHomotopy_hom _ _ _ _ (nextRel n)]

def quotientMap (α : Arrow.mk f ⟶ Arrow.mk g) : cokernel f ⟶ cokernel g :=
  cokernel.desc f (α.right ≫ cokernel.π g)
    (by
      have h : α.left ≫ g = f ≫ α.right := α.w
      rw [← Category.assoc, ← h, Category.assoc, cokernel.condition, comp_zero])

lemma quotientMap_π (α : Arrow.mk f ⟶ Arrow.mk g) :
    cokernel.π f ≫ quotientMap α = α.right ≫ cokernel.π g :=
  cokernel.π_desc _ _ _

lemma quotientMap_apply (α : Arrow.mk f ⟶ Arrow.mk g) (n : ℕ) (y : L.X n) :
    (quotientMap α).f n ((cokernel.π f).f n y) = (cokernel.π g).f n (α.right.f n y) :=
  congr($(congrArg (fun h : L ⟶ cokernel g => h.f n) (quotientMap_π α)) y)

lemma coneToCokernel_naturality (α : Arrow.mk f ⟶ Arrow.mk g) :
    coneMap α ≫ coneToCokernel g = coneToCokernel f ≫ quotientMap α := by
  ext1 n
  have h : (cokernel.π f).f n ≫ (quotientMap α).f n =
      α.right.f n ≫ (cokernel.π g).f n :=
    congrArg (fun k : L ⟶ cokernel g => k.f n) (quotientMap_π α)
  simp only [comp_f, coneToCokernel_f, ← Category.assoc]
  rw [coneMap_f_snd, Category.assoc, Category.assoc, h]

lemma coneMap_isQuasiIso (α : Arrow.mk f ⟶ Arrow.mk g)
    (hf : ∀ n, Function.Injective (f.f n)) (hg : ∀ n, Function.Injective (g.f n))
    (h : QuasiIso (quotientMap α)) : QuasiIso (coneMap α) := by
  letI := coneToCokernel_quasiIso f hf
  letI := coneToCokernel_quasiIso g hg
  rw [← quasiIso_iff_comp_right (coneMap α) (coneToCokernel g), coneToCokernel_naturality]
  infer_instance

lemma quotientMap_quasiIso (α : Arrow.mk f ⟶ Arrow.mk g)
    (hf : Mono f) (hg : Mono g) (ha : QuasiIso α.left) (hb : QuasiIso α.right) :
    QuasiIso (quotientMap α) := by
  let S := ShortComplex.cokernelSequence f
  let T := ShortComplex.cokernelSequence g
  let q : S ⟶ T :=
    { τ₁ := α.left
      τ₂ := α.right
      τ₃ := quotientMap α
      comm₁₂ := α.w
      comm₂₃ := (quotientMap_π α).symm }
  have hS : S.ShortExact := ShortComplex.ShortExact.mk' (ShortComplex.cokernelSequence_exact f)
    hf (show Epi (cokernel.π f) from inferInstance)
  have hT : T.ShortExact := ShortComplex.ShortExact.mk' (ShortComplex.cokernelSequence_exact g)
    hg (show Epi (cokernel.π g) from inferInstance)
  exact HomologySequence.quasiIso_τ₃ q hS hT ha hb

lemma coneMap_quasiIso (α : Arrow.mk f ⟶ Arrow.mk g)
    (hf : ∀ n, Function.Injective (f.f n)) (hg : ∀ n, Function.Injective (g.f n))
    (ha : QuasiIso α.left) (hb : QuasiIso α.right) : QuasiIso (coneMap α) :=
  coneMap_isQuasiIso α hf hg
    (quotientMap_quasiIso α
      (mono_of_mono_f _ fun n => (ModuleCat.mono_iff_injective _).mpr (hf n))
      (mono_of_mono_f _ fun n => (ModuleCat.mono_iff_injective _).mpr (hg n)) ha hb)

end
end OMA.IntervalBundleProof

namespace OMA.IntervalBundleProof

open CategoryTheory Category Limits HomologicalComplex Set

universe u

noncomputable section

variable {I K L M : ZComplex.{u}} (i : I ⟶ K) (j : I ⟶ L) (k : K ⟶ M) (l : L ⟶ M)

def quotientSquare (h : j ≫ l = i ≫ k) : Arrow.mk i ⟶ Arrow.mk l :=
  Arrow.homMk j k h

lemma quotientSquare_isIso (h : j ≫ l = i ≫ k)
    (he : (ShortComplex.mk (biprod.lift i (-j)) (biprod.desc k l)
      (by rw [biprod.lift_desc, Preadditive.neg_comp, h, add_neg_cancel])).ShortExact) :
    IsIso (quotientMap (quotientSquare i j k l h)) := by
  let q := quotientMap (quotientSquare i j k l h)
  let S := ShortComplex.mk (biprod.lift i (-j)) (biprod.desc k l)
    (by rw [biprod.lift_desc, Preadditive.neg_comp, h, add_neg_cancel])
  suffices hh : ∀ n, IsIso (q.f n) from HomologicalComplex.Hom.isIso_of_components q
  intro n
  have hSn := (shortExact_iff_degreewise_shortExact S).mp he n
  have eqn (a : K.X n) : q.f n ((cokernel.π i).f n a) =
      (cokernel.π l).f n (k.f n a) :=
    quotientMap_apply (quotientSquare i j k l h) n a
  have hf (x : I.X n) : (biprod.lift i (-j)).f n x = chainPair n (i.f n x) (-(j.f n x)) :=
    chainPair_lift n i (-j) x
  have hg (a : K.X n) (b : L.X n) :
      (biprod.desc k l).f n (chainPair n a b) = k.f n a + l.f n b :=
    chainPair_desc n k l a b
  have hinj : Function.Injective (q.f n) := by
    apply (injective_iff_map_eq_zero (q.f n).hom).mpr
    intro y hy
    obtain ⟨a, rfl⟩ := cokernelπ_surjective i n y
    have hz : (cokernel.π l).f n (k.f n a) = 0 := (eqn a).symm.trans hy
    obtain ⟨b, hb⟩ := (cokernelπ_exact l n _).mp hz
    have hh : (biprod.desc k l).f n (chainPair n a (-b)) = 0 := by
      rw [hg, map_neg, hb, add_neg_cancel]
    obtain ⟨w, hw⟩ := (ShortComplex.moduleCat_exact_iff _).mp hSn.exact _ hh
    have hw' : (biprod.lift i (-j)).f n w = chainPair n a (-b) := hw
    have heq := (hf w).symm.trans hw'
    have hai := congrArg ((biprod.fst : K ⊞ L ⟶ K).f n) heq
    rw [chainPair_fst, chainPair_fst] at hai
    exact (cokernelπ_exact i n a).mpr ⟨w, hai⟩
  have hsurj : Function.Surjective (q.f n) := by
    intro y
    obtain ⟨z, rfl⟩ := cokernelπ_surjective l n y
    obtain ⟨w, hw⟩ := hSn.moduleCat_surjective_g z
    let a := (biprod.fst : K ⊞ L ⟶ K).f n w
    let b := (biprod.snd : K ⊞ L ⟶ L).f n w
    have ha : (biprod.desc k l).f n (chainPair n a b) = z :=
      (congrArg ((biprod.desc k l).f n) (chainPair_eta n w)).trans hw
    rw [hg] at ha
    refine ⟨(cokernel.π i).f n a, ?_⟩
    rw [eqn, ← ha, map_add, (cokernelπ_exact l n _).mpr ⟨b, rfl⟩, add_zero]
  letI := (ModuleCat.mono_iff_injective _).mpr hinj
  letI := (ModuleCat.epi_iff_surjective _).mpr hsurj
  exact isIso_of_mono_of_epi (q.f n)

lemma singularInclusion_injective (X : TopCat.{u}) (A : Set X) (n : ℕ) :
    Function.Injective ((singularMap (subspaceInclusion X A)).f n) := by
  intro a b h
  have h' : (chainIso X n).hom (ambientChain X A n a) =
      (chainIso X n).hom (ambientChain X A n b) := by
    change (chainIso X n).hom (chainMap (subspaceInclusion X A) n ((chainIso (subspace X A) n).inv a)) =
      (chainIso X n).hom (chainMap (subspaceInclusion X A) n ((chainIso (subspace X A) n).inv b))
    rw [chainIso_chainMap, chainIso_chainMap]
    have hr (x : (SChain (subspace X A)).X n) :
        (chainIso (subspace X A) n).hom ((chainIso (subspace X A) n).inv x) = x :=
      congr($((chainIso (subspace X A) n).inv_hom_id) x)
    rw [hr, hr, h]
  exact ambientChain_injective X A n
    ((ModuleCat.mono_iff_injective _).mp (inferInstance : Mono (chainIso X n).hom) h')

lemma toCover_injective (X : TopCat.{u}) {ι : Type*} (U : ι → Set X) (i : ι) (n : ℕ) :
    Function.Injective ((toCover X U i).f n) := by
  intro a b h
  apply singularInclusion_injective X (U i) n
  have eq := congrArg (fun m : _ ⟶ SChain X => m.f n) (toCover_comp X U i)
  rw [← eq]
  exact congrArg ((coverInclusion X U).f n) h

def intersectToLeft (X : TopCat.{u}) (A B : Set X) :
    SChain (subspace X (A ∩ B)) ⟶ SChain (subspace X A) :=
  singularMap (subspaceMap X inter_subset_left : subspace X (A ∩ B) ⟶ subspace X A)

def intersectToRight (X : TopCat.{u}) (A B : Set X) :
    SChain (subspace X (A ∩ B)) ⟶ SChain (subspace X B) :=
  singularMap (subspaceMap X inter_subset_right : subspace X (A ∩ B) ⟶ subspace X B)

lemma intersectToCover (X : TopCat.{u}) (A B : Set X) :
    intersectToRight X A B ≫ toCover X (twoOpens X A B) true =
      intersectToLeft X A B ≫ toCover X (twoOpens X A B) false := by
  rw [← cancel_mono (coverInclusion X (twoOpens X A B)), Category.assoc, Category.assoc,
    toCover_comp, toCover_comp]
  unfold intersectToRight intersectToLeft
  rw [singularMap_comp, singularMap_comp]
  rfl

lemma intersectToLeft_injective (X : TopCat.{u}) (A B : Set X) (n : ℕ) :
    Function.Injective ((intersectToLeft X A B).f n) := by
  intro a b h
  apply singularInclusion_injective X (A ∩ B) n
  have eq : intersectToLeft X A B ≫ singularMap (subspaceInclusion X A) =
      singularMap (subspaceInclusion X (A ∩ B)) := by
    rw [intersectToLeft, singularMap_comp, subspaceMap_inclusion]
  rw [← congrArg (fun m : _ ⟶ SChain X => m.f n) eq]
  exact congrArg ((singularMap (subspaceInclusion X A)).f n) h

def excisionSquare (X : TopCat.{u}) (A B : Set X) :
    Arrow.mk (intersectToLeft X A B) ⟶ Arrow.mk (singularMap (subspaceInclusion X B)) :=
  Arrow.homMk (intersectToRight X A B) (singularMap (subspaceInclusion X A))
    (by
      change intersectToRight X A B ≫ singularMap (subspaceInclusion X B) =
        intersectToLeft X A B ≫ singularMap (subspaceInclusion X A)
      unfold intersectToRight intersectToLeft
      rw [singularMap_comp, singularMap_comp, subspaceMap_inclusion, subspaceMap_inclusion])

lemma excisionSquare_quasiIso (X : TopCat.{u}) (A B : Set X)
    (hA : IsOpen A) (hB : IsOpen B) (hcover : A ∪ B = univ) :
    QuasiIso (coneMap (excisionSquare X A B)) := by
  let U := twoOpens X A B
  let α := quotientSquare (intersectToLeft X A B) (intersectToRight X A B)
    (toCover X U false) (toCover X U true) (intersectToCover X A B)
  let β : Arrow.mk (toCover X U true) ⟶ Arrow.mk (singularMap (subspaceInclusion X B)) :=
    Arrow.homMk (𝟙 _) (coverInclusion X U) (by
      change 𝟙 _ ≫ singularMap (subspaceInclusion X B) = toCover X U true ≫ coverInclusion X U
      rw [id_comp, toCover_comp]
      rfl)
  have hα : QuasiIso (coneMap α) := by
    apply coneMap_isQuasiIso α (intersectToLeft_injective X A B) (toCover_injective X U true)
    have hq := quotientSquare_isIso _ _ _ _ (intersectToCover X A B)
      (twoCoverSequence_shortExact X A B)
    exact inferInstanceAs (QuasiIso (quotientMap α))
  have hβ : QuasiIso (coneMap β) := by
    apply coneMap_quasiIso β (toCover_injective X U true) (singularInclusion_injective X B)
    · exact inferInstanceAs (QuasiIso (𝟙 _))
    · apply coverInclusion_quasiIso
      · intro b
        cases b
        · exact hA
        · exact hB
      · apply eq_univ_of_forall
        intro x
        have hx : x ∈ A ∪ B := hcover ▸ mem_univ x
        rcases hx with hx | hx
        · exact mem_iUnion.mpr ⟨false, hx⟩
        · exact mem_iUnion.mpr ⟨true, hx⟩
  have heq : α ≫ β = excisionSquare X A B := by
    apply Arrow.hom_ext
    · exact comp_id _
    · exact toCover_comp X U false
  have hcomp : coneMap (α ≫ β) = coneMap α ≫ coneMap β :=
    homotopyCofiber.mapArrowHom_comp _ _ _ _ α β
  rw [← heq, hcomp]
  infer_instance

end
end OMA.IntervalBundleProof

namespace OMA.IntervalBundleProof

open CategoryTheory Category Limits HomologicalComplex HomologicalComplex.homotopyCofiber

universe u

noncomputable section

variable {A B C D : ZComplex.{u}} {f : A ⟶ B} {g : C ⟶ D}

lemma coneMap_snd_apply (α : Arrow.mk f ⟶ Arrow.mk g) (n : ℕ) (x : (homotopyCofiber f).X n) :
    coneSnd g n ((coneMap α).f n x) = α.right.f n (coneSnd f n x) :=
  congr($(coneMap_f_snd α n) x)

lemma coneMap_fst_apply (α : Arrow.mk f ⟶ Arrow.mk g) (n : ℕ)
    (x : (homotopyCofiber f).X (n + 1)) :
    coneFst g n ((coneMap α).f (n + 1) x) = α.left.f n (coneFst f n x) :=
  congr($(coneMap_f_fst α n) x)

lemma coneMap_hom_ext_zero (α : Arrow.mk f ⟶ Arrow.mk g)
    (h₁ : α.left = 0) (h₂ : α.right = 0) : coneMap α = 0 := by
  ext1 n
  cases n with
  | zero =>
    apply ext_to_X' g 0 (by simp [ComplexShape.down])
    simp [coneMap_f_snd, h₂]
  | succ n =>
    apply ext_to_X g (n + 1) n (nextRel n)
    · simp [coneMap_f_fst, h₁]
    · simp [coneMap_f_snd, h₂]

variable {S T : ShortComplex ZComplex.{u}} (α : S ⟶ T)

def coneSequence.fArrow : Arrow.mk α.τ₁ ⟶ Arrow.mk α.τ₂ :=
  Arrow.homMk S.f T.f α.comm₁₂.symm

def coneSequence.gArrow : Arrow.mk α.τ₂ ⟶ Arrow.mk α.τ₃ :=
  Arrow.homMk S.g T.g α.comm₂₃.symm

def coneSequence : ShortComplex ZComplex.{u} :=
  ShortComplex.mk (coneMap (coneSequence.fArrow α)) (coneMap (coneSequence.gArrow α))
    (by
      rw [← mapArrowHom_comp]
      exact coneMap_hom_ext_zero _ S.zero T.zero)

lemma coneSequence_shortExact (hS : S.ShortExact) (hT : T.ShortExact) :
    (coneSequence α).ShortExact := by
  apply shortExact_of_degreewise_shortExact
  intro n
  let R := (coneSequence α).map (eval _ _ n)
  change R.ShortExact
  have hu (m : ℕ) := (shortExact_iff_degreewise_shortExact S).mp hS m
  have hv (m : ℕ) := (shortExact_iff_degreewise_shortExact T).mp hT m
  have hfs (x : (homotopyCofiber α.τ₁).X n) :
      coneSnd α.τ₂ n (R.f x) = T.f.f n (coneSnd α.τ₁ n x) :=
    coneMap_snd_apply (coneSequence.fArrow α) n x
  have hgs (x : (homotopyCofiber α.τ₂).X n) :
      coneSnd α.τ₃ n (R.g x) = T.g.f n (coneSnd α.τ₂ n x) :=
    coneMap_snd_apply (coneSequence.gArrow α) n x
  refine ShortComplex.ShortExact.mk' (R.moduleCat_exact_iff.mpr ?_)
    ((ModuleCat.mono_iff_injective _).mpr ?_) ((ModuleCat.epi_iff_surjective _).mpr ?_)
  · intro x hx
    have hxs : T.g.f n (coneSnd α.τ₂ n x) = 0 := by
      exact (hgs x).symm.trans
        ((congrArg (coneSnd α.τ₃ n) hx).trans (map_zero (coneSnd α.τ₃ n).hom))
    obtain ⟨b, hb⟩ := (ShortComplex.moduleCat_exact_iff _).mp (hv n).exact _ hxs
    cases n with
    | zero =>
      refine ⟨inrX α.τ₁ 0 b, cone_ext_zero α.τ₂ ?_⟩
      rw [hfs]
      exact (congrArg (T.f.f 0) congr($(inrX_sndX α.τ₁ 0) b)).trans hb
    | succ n =>
      have hxf : S.g.f n (coneFst α.τ₂ n x) = 0 := by
        have h := coneMap_fst_apply (coneSequence.gArrow α) n x
        change coneFst α.τ₃ n (R.g x) = _ at h
        exact h.symm.trans ((congrArg (coneFst α.τ₃ n) hx).trans (map_zero (coneFst α.τ₃ n).hom))
      obtain ⟨a, ha⟩ := (ShortComplex.moduleCat_exact_iff _).mp (hu n).exact _ hxf
      refine ⟨conePair α.τ₁ n a b, cone_ext α.τ₂ n ?_ ?_⟩
      · have h := coneMap_fst_apply (coneSequence.fArrow α) n (conePair α.τ₁ n a b)
        exact h.trans ((congrArg (S.f.f n) (conePair_fst α.τ₁ n a b)).trans ha)
      · exact (hfs _).trans ((congrArg (T.f.f (n + 1)) (conePair_snd α.τ₁ n a b)).trans hb)
  · intro x y h
    have h₁ : coneSnd α.τ₁ n x = coneSnd α.τ₁ n y :=
      (hv n).moduleCat_injective_f ((hfs x).symm.trans ((congrArg (coneSnd α.τ₂ n) h).trans (hfs y)))
    cases n with
    | zero => exact cone_ext_zero α.τ₁ h₁
    | succ n =>
      apply cone_ext α.τ₁ n _ h₁
      apply (hu n).moduleCat_injective_f
      have hx := coneMap_fst_apply (coneSequence.fArrow α) n x
      have hy := coneMap_fst_apply (coneSequence.fArrow α) n y
      exact hx.symm.trans ((congrArg (coneFst α.τ₂ n) h).trans hy)
  · intro y
    obtain ⟨b, hb⟩ := (hv n).moduleCat_surjective_g (coneSnd α.τ₃ n y)
    cases n with
    | zero =>
      refine ⟨inrX α.τ₂ 0 b, cone_ext_zero α.τ₃ ?_⟩
      rw [hgs]
      exact (congrArg (T.g.f 0) congr($(inrX_sndX α.τ₂ 0) b)).trans hb
    | succ n =>
      obtain ⟨a, ha⟩ := (hu n).moduleCat_surjective_g (coneFst α.τ₃ n y)
      refine ⟨conePair α.τ₂ n a b, cone_ext α.τ₃ n ?_ ?_⟩
      · have h := coneMap_fst_apply (coneSequence.gArrow α) n (conePair α.τ₂ n a b)
        exact h.trans ((congrArg (S.g.f n) (conePair_fst α.τ₂ n a b)).trans ha)
      · exact (hgs _).trans ((congrArg (T.g.f (n + 1)) (conePair_snd α.τ₂ n a b)).trans hb)

end
end OMA.IntervalBundleProof

namespace OMA.IntervalBundleProof

open CategoryTheory Category Limits HomologicalComplex HomologicalComplex.homotopyCofiber

universe u

noncomputable section

variable {S T S' T' : ShortComplex ZComplex.{u}} (α : S ⟶ T) (β : S' ⟶ T')
  (s : S ⟶ S') (t : T ⟶ T') (h : s ≫ β = α ≫ t)

def coneSequenceMap.arrow₁ : Arrow.mk α.τ₁ ⟶ Arrow.mk β.τ₁ :=
  Arrow.homMk s.τ₁ t.τ₁ (congrArg ShortComplex.Hom.τ₁ h)

def coneSequenceMap.arrow₂ : Arrow.mk α.τ₂ ⟶ Arrow.mk β.τ₂ :=
  Arrow.homMk s.τ₂ t.τ₂ (congrArg ShortComplex.Hom.τ₂ h)

def coneSequenceMap.arrow₃ : Arrow.mk α.τ₃ ⟶ Arrow.mk β.τ₃ :=
  Arrow.homMk s.τ₃ t.τ₃ (congrArg ShortComplex.Hom.τ₃ h)

def coneSequenceMap : coneSequence α ⟶ coneSequence β where
  τ₁ := coneMap (coneSequenceMap.arrow₁ α β s t h)
  τ₂ := coneMap (coneSequenceMap.arrow₂ α β s t h)
  τ₃ := coneMap (coneSequenceMap.arrow₃ α β s t h)
  comm₁₂ := by
    change coneMap (coneSequenceMap.arrow₁ α β s t h) ≫ coneMap (coneSequence.fArrow β) =
      coneMap (coneSequence.fArrow α) ≫ coneMap (coneSequenceMap.arrow₂ α β s t h)
    rw [← mapArrowHom_comp, ← mapArrowHom_comp]
    congr 1
    exact Arrow.hom_ext _ _ s.comm₁₂ t.comm₁₂
  comm₂₃ := by
    change coneMap (coneSequenceMap.arrow₂ α β s t h) ≫ coneMap (coneSequence.gArrow β) =
      coneMap (coneSequence.gArrow α) ≫ coneMap (coneSequenceMap.arrow₃ α β s t h)
    rw [← mapArrowHom_comp, ← mapArrowHom_comp]
    congr 1
    exact Arrow.hom_ext _ _ s.comm₂₃ t.comm₂₃

variable {A B C D : ZComplex.{u}} {f : A ⟶ B} {g : C ⟶ D}

def negativeArrow (a : Arrow.mk f ⟶ Arrow.mk g) : Arrow.mk f ⟶ Arrow.mk g :=
  Arrow.homMk (-a.left) (-a.right) (by
    rw [Preadditive.neg_comp, Preadditive.comp_neg, a.w])

lemma coneMap_neg (a : Arrow.mk f ⟶ Arrow.mk g) :
    coneMap (negativeArrow a) = -coneMap a := by
  ext1 n
  have hs : (coneMap (negativeArrow a)).f n ≫ coneSnd g n =
      (-coneMap a).f n ≫ coneSnd g n := by
    rw [coneMap_f_snd, neg_f_apply, Preadditive.neg_comp, coneMap_f_snd]
    change coneSnd f n ≫ (-a.right).f n = _
    rw [neg_f_apply, Preadditive.comp_neg]
  cases n with
  | zero => exact ext_to_X' g 0 (by simp [ComplexShape.down]) hs
  | succ n =>
    apply ext_to_X g (n + 1) n (nextRel n) _ hs
    rw [coneMap_f_fst, neg_f_apply, Preadditive.neg_comp, coneMap_f_fst]
    change coneFst f n ≫ (-a.left).f n = _
    rw [neg_f_apply, Preadditive.comp_neg]

end
end OMA.IntervalBundleProof

namespace OMA.IntervalBundleProof
open CategoryTheory Set OMA.S_mo_323574
universe u
noncomputable section
variable {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {S : Set X} {T : Set Y} {U : Set Z}

def complementMap {f : X → Y} (hf : Continuous f) (h : MapsTo f Sᶜ Tᶜ) : C(↑(Sᶜ), ↑(Tᶜ)) :=
  ⟨fun x => ⟨f x, h x.2⟩, (hf.comp continuous_subtype_val).subtype_mk _⟩

def pairArrow {f : X → Y} (hf : Continuous f) (h : MapsTo f Sᶜ Tᶜ) :
    Arrow.mk (complementInclusion S) ⟶ Arrow.mk (complementInclusion T) :=
  Arrow.homMk
    (singularChains.map (TopCat.ofHom (complementMap hf h)))
    (singularChains.map (TopCat.ofHom ⟨f, hf⟩))
    (by
      dsimp only [Arrow.mk, complementInclusion]
      rw [← Functor.map_comp, ← Functor.map_comp]
      rfl)

def pairChainMap {f : X → Y} (hf : Continuous f) (h : MapsTo f Sᶜ Tᶜ) :
    HomologicalComplex.homotopyCofiber (complementInclusion S) ⟶
      HomologicalComplex.homotopyCofiber (complementInclusion T) :=
  HomologicalComplex.homotopyCofiber.mapArrowHom (complementInclusion S) (complementInclusion T)
    (fun j => ⟨j + 1, rfl⟩) (pairArrow hf h)

def pairHomologyMap (n : ℕ) {f : X → Y} (hf : Continuous f) (h : MapsTo f Sᶜ Tᶜ) :
    (HomologicalComplex.homotopyCofiber (complementInclusion S)).homology n ⟶
      (HomologicalComplex.homotopyCofiber (complementInclusion T)).homology n :=
  (HomologicalComplex.homologyFunctor _ _ n).map (pairChainMap hf h)

lemma pairArrow_id : pairArrow (S := S) (T := S) continuous_id (mapsTo_id _) = 𝟙 _ := by
  apply Arrow.hom_ext
  · change singularChains.map _ = 𝟙 _
    rw [← singularChains.map_id]
    congr 1
  · change singularChains.map _ = 𝟙 _
    rw [← singularChains.map_id]
    congr 1

lemma pairArrow_comp {f : X → Y} {g : Y → Z} (hf : Continuous f)
    (hg : Continuous g) (h : MapsTo f Sᶜ Tᶜ) (k : MapsTo g Tᶜ Uᶜ) :
    pairArrow (hg.comp hf) (k.comp h) = pairArrow hf h ≫ pairArrow hg k := by
  apply Arrow.hom_ext
  · change singularChains.map _ = singularChains.map _ ≫ singularChains.map _
    rw [← singularChains.map_comp]
    rfl
  · change singularChains.map _ = singularChains.map _ ≫ singularChains.map _
    rw [← singularChains.map_comp]
    rfl

lemma pairChainMap_id :
    pairChainMap (S := S) (T := S) continuous_id (mapsTo_id _) = 𝟙 _ := by
  rw [pairChainMap, pairArrow_id, HomologicalComplex.homotopyCofiber.mapArrowHom_id]

lemma pairChainMap_comp {f : X → Y} {g : Y → Z} (hf : Continuous f)
    (hg : Continuous g) (h : MapsTo f Sᶜ Tᶜ) (k : MapsTo g Tᶜ Uᶜ) :
    pairChainMap (hg.comp hf) (k.comp h) = pairChainMap hf h ≫ pairChainMap hg k := by
  unfold pairChainMap
  rw [pairArrow_comp, HomologicalComplex.homotopyCofiber.mapArrowHom_comp]

lemma pairHomologyMap_id (n : ℕ) :
    pairHomologyMap n (S := S) (T := S) continuous_id (mapsTo_id _) = 𝟙 _ := by
  rw [pairHomologyMap, pairChainMap_id]
  exact (HomologicalComplex.homologyFunctor _ _ n).map_id _

lemma pairHomologyMap_comp (n : ℕ) {f : X → Y} {g : Y → Z} (hf : Continuous f)
    (hg : Continuous g) (h : MapsTo f Sᶜ Tᶜ) (k : MapsTo g Tᶜ Uᶜ) :
    pairHomologyMap n (hg.comp hf) (k.comp h) =
      pairHomologyMap n hf h ≫ pairHomologyMap n hg k := by
  rw [pairHomologyMap, pairChainMap_comp, Functor.map_comp]
  rfl

lemma pairHomologyMap_restrict (n : ℕ) {T : Set X} (h : T ⊆ S) :
    pairHomologyMap n (S := S) (T := T) continuous_id (fun _ hx ht => hx (h ht)) =
      restrictHomology n h := by
  unfold pairHomologyMap pairChainMap restrictHomology
  congr 1
  congr 1
  apply Arrow.hom_ext
  · rfl
  · change singularChains.map (TopCat.ofHom ⟨id, continuous_id⟩) = 𝟙 _
    exact singularChains.map_id _

lemma restrictHomology_comp (n : ℕ) {S T U : Set X} (h : T ⊆ S) (k : U ⊆ T) :
    restrictHomology n h ≫ restrictHomology n k = restrictHomology n (k.trans h) := by
  have hh : MapsTo (id : X → X) Sᶜ Tᶜ := fun _ hx ht => hx (h ht)
  have hk : MapsTo (id : X → X) Tᶜ Uᶜ := fun _ hx hu => hx (k hu)
  rw [← pairHomologyMap_restrict n h, ← pairHomologyMap_restrict n k]
  have hcomp := pairHomologyMap_comp n continuous_id continuous_id hh hk
  exact hcomp.symm.trans (pairHomologyMap_restrict n (k.trans h))

lemma restrictHomology_id (n : ℕ) (S : Set X) :
    restrictHomology n (Subset.rfl : S ⊆ S) = 𝟙 _ := by
  rw [← pairHomologyMap_restrict]
  exact pairHomologyMap_id n


end
end OMA.IntervalBundleProof

namespace OMA.IntervalBundleProof

open CategoryTheory Category Limits HomologicalComplex Set OMA.S_mo_323574

universe u

noncomputable section

variable {X : Type u} [TopologicalSpace X]

def complementInOpenHomeomorph (A S : Set X) :
    (↑((Subtype.val ⁻¹' S : Set A)ᶜ) : Type u) ≃ₜ ↑(A ∩ Sᶜ) where
  toFun x := ⟨x.val.val, x.val.property, x.property⟩
  invFun x := ⟨⟨x.val, x.property.1⟩, x.property.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

lemma relativeExcision_isIso (n : ℕ) {A S : Set X} (hA : IsOpen A) (hS : IsClosed S)
    (hAS : S ⊆ A) :
    IsIso (pairHomologyMap n (S := (Subtype.val ⁻¹' S : Set A)) (T := S)
      continuous_subtype_val (fun _ hx => hx)) := by
  let Y := TopCat.of X
  let e : TopCat.of ↑((Subtype.val ⁻¹' S : Set A)ᶜ) ≅ subspace Y (A ∩ Sᶜ) :=
    TopCat.isoOfHomeo (complementInOpenHomeomorph A S)
  let δ : Arrow.mk (complementInclusion (Subtype.val ⁻¹' S : Set A)) ⟶ Arrow.mk (intersectToLeft Y A Sᶜ) :=
    Arrow.homMk (singularMap e.hom) (𝟙 _) (by
      change singularMap e.hom ≫ intersectToLeft Y A Sᶜ = complementInclusion (Subtype.val ⁻¹' S : Set A) ≫ 𝟙 _
      rw [comp_id, intersectToLeft, singularMap_comp]
      rfl)
  have hδ : QuasiIso (coneMap δ) := by
    apply coneMap_quasiIso δ
    · exact singularInclusion_injective (TopCat.of A) _
    · exact intersectToLeft_injective Y A Sᶜ
    · let F := (AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj Coeff
      letI : IsIso (F.map e.hom) := F.map_isIso e.hom
      exact inferInstanceAs (QuasiIso (F.map e.hom))
    · exact inferInstanceAs (QuasiIso (𝟙 _))
  have hcover : A ∪ Sᶜ = univ := by
    apply eq_univ_of_forall
    intro x
    by_cases hx : x ∈ S
    · exact Or.inl (hAS hx)
    · exact Or.inr hx
  have hε := excisionSquare_quasiIso Y A Sᶜ hA hS.isOpen_compl hcover
  have heq : δ ≫ excisionSquare Y A Sᶜ =
      pairArrow (S := (Subtype.val ⁻¹' S : Set A)) (T := S) continuous_subtype_val (fun _ hx => hx) := by
    apply Arrow.hom_ext
    · change singularMap e.hom ≫ intersectToRight Y A Sᶜ = _
      rw [intersectToRight, singularMap_comp]
      rfl
    · change 𝟙 _ ≫ singularMap (subspaceInclusion Y A) = _
      rw [id_comp]
      rfl
  have hcomp : coneMap (δ ≫ excisionSquare Y A Sᶜ) =
      coneMap δ ≫ coneMap (excisionSquare Y A Sᶜ) :=
    homotopyCofiber.mapArrowHom_comp _ _ _ _ _ _
  have h : QuasiIso (coneMap (δ ≫ excisionSquare Y A Sᶜ)) := by
    rw [hcomp]
    infer_instance
  rw [heq, quasiIso_iff] at h
  exact (quasiIsoAt_iff_isIso_homologyMap _ _).mp (h n)

end
end OMA.IntervalBundleProof

namespace OMA.IntervalBundleProof

open CategoryTheory Category Limits HomologicalComplex Set

universe u

noncomputable section

abbrev diagonalSequence (K : ZComplex.{u}) : ShortComplex ZComplex.{u} :=
  ShortComplex.mk (biprod.lift (𝟙 K) (-𝟙 K)) (biprod.desc (𝟙 K) (𝟙 K))
    (by simp [biprod.lift_desc])

lemma diagonalSequence_shortExact (K : ZComplex.{u}) : (diagonalSequence K).ShortExact := by
  apply shortExact_of_degreewise_shortExact
  intro n
  let S := (diagonalSequence K).map (eval _ _ n)
  change S.ShortExact
  have hf : ∀ (x : K.X n), S.f x = chainPair n x (-x) :=
    chainPair_lift n (𝟙 K) (-𝟙 K)
  have hg : ∀ (x y : K.X n), S.g (chainPair n x y) = x + y :=
    chainPair_desc n (𝟙 K) (𝟙 K)
  refine ShortComplex.ShortExact.mk' (S.moduleCat_exact_iff.mpr ?_)
    ((ModuleCat.mono_iff_injective _).mpr ?_) ((ModuleCat.epi_iff_surjective _).mpr ?_)
  · intro z hz
    let x := (biprod.fst : K ⊞ K ⟶ K).f n z
    let y := (biprod.snd : K ⊞ K ⟶ K).f n z
    have hxy := chainPair_eta n z
    have hh : x + y = 0 := (hg x y).symm.trans ((congrArg S.g hxy).trans hz)
    exact ⟨x, (hf x).trans ((congrArg (chainPair n x)
      (eq_neg_iff_add_eq_zero.mpr (by simpa only [add_comm] using hh)).symm).trans hxy)⟩
  · intro x y he
    have hh := congrArg ((biprod.fst : K ⊞ K ⟶ K).f n) ((hf x).symm.trans (he.trans (hf y)))
    exact (chainPair_fst n x (-x)).symm.trans (hh.trans (chainPair_fst n y (-y)))
  · intro x
    exact ⟨chainPair n x 0, (hg x 0).trans (add_zero x)⟩

lemma biprodMap_elem {K L K' L' : ZComplex.{u}} (f : K ⟶ K') (g : L ⟶ L') (n : ℕ)
    (a : K.X n) (b : L.X n) :
    (biprod.map f g).f n (chainPair n a b) = chainPair n (f.f n a) (g.f n b) := by
  have h₁ : (biprod.inl : K ⟶ K ⊞ L) ≫ biprod.map f g = f ≫ biprod.inl := by simp
  have h₂ : (biprod.inr : L ⟶ K ⊞ L) ≫ biprod.map f g = g ≫ biprod.inr := by simp
  simp only [chainPair, map_add]
  exact congrArg₂ (· + ·) congr($(congrArg (fun h : K ⟶ K' ⊞ L' => h.f n) h₁) a)
    congr($(congrArg (fun h : L ⟶ K' ⊞ L' => h.f n) h₂) b)

lemma biprodMap_injective {K L K' L' : ZComplex.{u}} (f : K ⟶ K') (g : L ⟶ L') (n : ℕ)
    (hf : Function.Injective (f.f n)) (hg : Function.Injective (g.f n)) :
    Function.Injective ((biprod.map f g).f n) := by
  intro x y h
  let a := (biprod.fst : K ⊞ L ⟶ K).f n x
  let b := (biprod.snd : K ⊞ L ⟶ L).f n x
  let c := (biprod.fst : K ⊞ L ⟶ K).f n y
  let d := (biprod.snd : K ⊞ L ⟶ L).f n y
  have hx : (biprod.map f g).f n x = chainPair n (f.f n a) (g.f n b) :=
    (congrArg ((biprod.map f g).f n) (chainPair_eta n x)).symm.trans (biprodMap_elem f g n a b)
  have hy : (biprod.map f g).f n y = chainPair n (f.f n c) (g.f n d) :=
    (congrArg ((biprod.map f g).f n) (chainPair_eta n y)).symm.trans (biprodMap_elem f g n c d)
  have h' := hx.symm.trans (h.trans hy)
  have h₁ : a = c := hf (by
    have he := congrArg ((biprod.fst : K' ⊞ L' ⟶ K').f n) h'
    rw [chainPair_fst, chainPair_fst] at he
    exact he)
  have h₂ : b = d := hg (by
    have he := congrArg ((biprod.snd : K' ⊞ L' ⟶ L').f n) h'
    rw [chainPair_snd, chainPair_snd] at he
    exact he)
  exact (chainPair_eta n x).symm.trans ((congrArg₂ (chainPair n) h₁ h₂).trans (chainPair_eta n y))

lemma biprodMap_quasiIso {K L K' L' : ZComplex.{u}} (f : K ⟶ K') (g : L ⟶ L')
    (hf : QuasiIso f) (hg : QuasiIso g) : QuasiIso (biprod.map f g) := by
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  let F := homologyFunctor (ModuleCat.{u} ℤ) (ComplexShape.down ℕ) n
  letI : IsIso (F.map f) := by
    exact (quasiIsoAt_iff_isIso_homologyMap _ _).mp (hf.1 n)
  letI : IsIso (F.map g) := by
    exact (quasiIsoAt_iff_isIso_homologyMap _ _).mp (hg.1 n)
  letI : F.Additive := inferInstanceAs ((homologyFunctor (ModuleCat.{u} ℤ) (ComplexShape.down ℕ) n).Additive)
  letI : PreservesBinaryBiproducts F := preservesBinaryBiproducts_of_preservesBinaryProducts F
  change IsIso (F.map (biprod.map f g))
  have h : F.map (biprod.map f g) ≫ (F.mapBiprod K' L').hom =
      (F.mapBiprod K L).hom ≫ biprod.map (F.map f) (F.map g) := by
    apply biprod.hom_ext
    · rw [Functor.mapBiprod_hom, Functor.mapBiprod_hom, Category.assoc, biprod.lift_fst,
        Category.assoc, biprod.map_fst, ← Category.assoc, biprod.lift_fst, ← F.map_comp,
        ← F.map_comp, biprod.map_fst]
    · rw [Functor.mapBiprod_hom, Functor.mapBiprod_hom, Category.assoc, biprod.lift_snd,
        Category.assoc, biprod.map_snd, ← Category.assoc, biprod.lift_snd, ← F.map_comp,
        ← F.map_comp, biprod.map_snd]
  have eq : F.map (biprod.map f g) =
      ((F.mapBiprod K L).hom ≫ biprod.map (F.map f) (F.map g)) ≫ (F.mapBiprod K' L').inv := by
    rw [← h, Category.assoc, Iso.hom_inv_id, comp_id]
  let i : F.obj (K ⊞ L) ≅ F.obj (K' ⊞ L') :=
    (F.mapBiprod K L).trans ((biprod.mapIso (asIso (F.map f)) (asIso (F.map g))).trans
      (F.mapBiprod K' L').symm)
  have he : F.map (biprod.map f g) = i.hom := by
    rw [eq]
    simp only [i, Iso.trans_hom, biprod.mapIso_hom, asIso_hom, Iso.symm_hom, Category.assoc]
  rw [he]
  exact i.isIso_hom

abbrev twoCoverIntoAmbient (X : TopCat.{u}) (A B : Set X) :
    twoCoverSequence X A B ⟶ diagonalSequence (SChain X) where
  τ₁ := singularMap (subspaceInclusion X (A ∩ B))
  τ₂ := biprod.map (singularMap (subspaceInclusion X A)) (singularMap (subspaceInclusion X B))
  τ₃ := coverInclusion X (twoOpens X A B)
  comm₁₂ := by
    change singularMap (subspaceInclusion X (A ∩ B)) ≫ biprod.lift (𝟙 _) (-𝟙 _) =
      biprod.lift (intersectToLeft X A B) (-intersectToRight X A B) ≫ biprod.map _ _
    apply biprod.hom_ext
    · simp only [Category.assoc, biprod.lift_fst, comp_id, biprod.map_fst]
      rw [← Category.assoc, biprod.lift_fst, intersectToLeft, singularMap_comp, subspaceMap_inclusion]
    · simp only [Category.assoc, biprod.lift_snd, biprod.map_snd, Preadditive.comp_neg, comp_id]
      rw [← Category.assoc, biprod.lift_snd, Preadditive.neg_comp,
        intersectToRight, singularMap_comp, subspaceMap_inclusion]
  comm₂₃ := by
    change biprod.map _ _ ≫ biprod.desc (𝟙 _) (𝟙 _) =
      biprod.desc (toCover X (twoOpens X A B) false) (toCover X (twoOpens X A B) true) ≫
        coverInclusion X (twoOpens X A B)
    apply biprod.hom_ext'
    all_goals (simp [Category.assoc, toCover_comp] <;> rfl)

lemma cone_acyclic_of_quasiIso {K L : ZComplex.{u}} (f : K ⟶ L)
    (hf : ∀ n, Function.Injective (f.f n)) (h : QuasiIso f) :
    (homotopyCofiber f).Acyclic := by
  let S := ShortComplex.cokernelSequence f
  letI : Mono f := mono_of_mono_f _ fun n => (ModuleCat.mono_iff_injective _).mpr (hf n)
  have hs : S.ShortExact := ShortComplex.ShortExact.mk' (ShortComplex.cokernelSequence_exact f)
    (show Mono f from inferInstance) (show Epi (cokernel.π f) from inferInstance)
  have ha := hs.acyclic_X₃ h
  have hq := (quasiIso_iff _).mp (coneToCokernel_quasiIso f hf)
  intro n
  have hz := (exactAt_iff_isZero_homology _ _).mp (ha n)
  letI : IsIso (homologyMap (coneToCokernel f) n) := (quasiIsoAt_iff_isIso_homologyMap _ _).mp (hq n)
  let e := asIso (homologyMap (coneToCokernel f) n)
  exact (exactAt_iff_isZero_homology _ _).mpr (hz.of_iso e)

lemma relativeMV_middle_acyclic (X : TopCat.{u}) (A B : Set X)
    (hA : QuasiIso (singularMap (subspaceInclusion X A)))
    (hB : QuasiIso (singularMap (subspaceInclusion X B))) :
    (coneSequence (twoCoverIntoAmbient X A B)).X₂.Acyclic := by
  apply cone_acyclic_of_quasiIso
  · intro n
    exact biprodMap_injective _ _ n (singularInclusion_injective X A n) (singularInclusion_injective X B n)
  · exact biprodMap_quasiIso _ _ hA hB

def relativeMVδ (X : TopCat.{u}) (A B : Set X) (n : ℕ) :
    (coneSequence (twoCoverIntoAmbient X A B)).X₃.homology (n + 1) ⟶
      (coneSequence (twoCoverIntoAmbient X A B)).X₁.homology n :=
  (coneSequence_shortExact _ (twoCoverSequence_shortExact X A B)
    (diagonalSequence_shortExact (SChain X))).δ (n + 1) n (nextRel n)

lemma relativeMVδ_isIso (X : TopCat.{u}) (A B : Set X) (n : ℕ)
    (hA : QuasiIso (singularMap (subspaceInclusion X A)))
    (hB : QuasiIso (singularMap (subspaceInclusion X B))) :
    IsIso (relativeMVδ X A B n) := by
  apply ShortComplex.ShortExact.isIso_δ
  · exact (exactAt_iff_isZero_homology _ _).mp (relativeMV_middle_acyclic X A B hA hB (n + 1))
  · exact (exactAt_iff_isZero_homology _ _).mp (relativeMV_middle_acyclic X A B hA hB n)

end
end OMA.IntervalBundleProof

namespace OMA.IntervalBundleProof
open CategoryTheory Category Limits HomologicalComplex Set OMA.S_mo_323574
universe u
noncomputable section

abbrev OpenInterval := Set.Ioo (0 : ℝ) 1

def intervalMix (t : unitInterval) (r s : OpenInterval) : OpenInterval :=
  ⟨(1 - (t : ℝ)) * (r : ℝ) + (t : ℝ) * (s : ℝ),
    (convex_Ioo (0 : ℝ) 1) r.property s.property
      (sub_nonneg.mpr t.property.2) t.property.1 (sub_add_cancel _ _)⟩

lemma intervalMix_zero (r s : OpenInterval) : intervalMix 0 r s = r :=
  Subtype.ext (by simp [intervalMix])

lemma intervalMix_one (r s : OpenInterval) : intervalMix 1 r s = s :=
  Subtype.ext (by simp [intervalMix])

lemma continuous_intervalMix {P : Type*} [TopologicalSpace P] {t : P → unitInterval}
    {r s : P → OpenInterval} (ht : Continuous t) (hr : Continuous r) (hs : Continuous s) :
    Continuous (fun x => intervalMix (t x) (r x) (s x)) :=
  (((continuous_const.sub (continuous_subtype_val.comp ht)).mul
    (continuous_subtype_val.comp hr)).add
    ((continuous_subtype_val.comp ht).mul (continuous_subtype_val.comp hs))).subtype_mk _

def VerticalConvex {X : Type u} (A : Set (X × OpenInterval)) : Prop :=
  ∀ x r s, (x, r) ∈ A → (x, s) ∈ A → ∀ t, (x, intervalMix t r s) ∈ A

def verticalHomotopy {P X : Type u} [TopologicalSpace P] [TopologicalSpace X]
    {A : Set (X × OpenInterval)} (hA : VerticalConvex A)
    (f g : TopCat.of P ⟶ TopCat.of A)
    (h : ∀ z : P, (f z).val.1 = (g z).val.1) :
    TopCat.Homotopy f g where
  toFun tz := ⟨((f tz.2).val.1, intervalMix tz.1 (f tz.2).val.2 (g tz.2).val.2),
    hA _ _ _ (f tz.2).property (h tz.2 ▸ (g tz.2).property) _⟩
  continuous_toFun := (((continuous_subtype_val.comp f.hom.continuous).fst.comp continuous_snd).prodMk
    (continuous_intervalMix continuous_fst
      ((continuous_subtype_val.comp f.hom.continuous).snd.comp continuous_snd)
      ((continuous_subtype_val.comp g.hom.continuous).snd.comp continuous_snd))).subtype_mk _
  map_zero_left z := Subtype.ext (by simp [intervalMix_zero])
  map_one_left z := Subtype.ext (by simp [intervalMix_one, h z])

lemma homology_quasi_inverse {X Y : TopCat.{u}} (f : X ⟶ Y) (g : Y ⟶ X)
    (h₁ : TopCat.Homotopy (f ≫ g) (𝟙 X)) (h₂ : TopCat.Homotopy (g ≫ f) (𝟙 Y)) :
    QuasiIso (singularMap f) := by
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  refine ⟨⟨homologyMap (singularMap g) n, ?_, ?_⟩⟩
  · rw [← homologyMap_comp, singularMap_comp]
    have h := h₁.congr_homologyMap_singularChainComplexFunctor Coeff n
    change homologyMap (singularMap (f ≫ g)) n = homologyMap (singularMap (𝟙 X)) n at h
    rw [h]
    rw [show singularMap (𝟙 _) = 𝟙 _ from CategoryTheory.Functor.map_id _ _]
    exact homologyMap_id (SChain _) n
  · rw [← homologyMap_comp, singularMap_comp]
    have h := h₂.congr_homologyMap_singularChainComplexFunctor Coeff n
    change homologyMap (singularMap (g ≫ f)) n = homologyMap (singularMap (𝟙 Y)) n at h
    rw [h]
    rw [show singularMap (𝟙 _) = 𝟙 _ from CategoryTheory.Functor.map_id _ _]
    exact homologyMap_id (SChain _) n

lemma verticalProjection_quasiIso {X : Type u} [TopologicalSpace X]
    {A : Set (X × OpenInterval)} {B : Set X} (hA : VerticalConvex A)
    (hB : MapsTo Prod.fst A B) (r : OpenInterval) (hr : ∀ x ∈ B, (x,r) ∈ A) :
    QuasiIso (singularMap (TopCat.ofHom (⟨fun x : A => ⟨x.val.1, hB x.property⟩,
      continuous_subtype_val.fst.subtype_mk _⟩ : C(A,B)))) := by
  let p : TopCat.of A ⟶ TopCat.of B := TopCat.ofHom ⟨fun x => ⟨x.val.1, hB x.property⟩,
    continuous_subtype_val.fst.subtype_mk _⟩
  let i : TopCat.of B ⟶ TopCat.of A := TopCat.ofHom
    ⟨fun x => ⟨(x.val,r), hr x x.property⟩, (continuous_subtype_val.prodMk continuous_const).subtype_mk _⟩
  apply homology_quasi_inverse p i
  · exact verticalHomotopy hA _ _ (fun _ => rfl)
  · have hh : i ≫ p = 𝟙 _ := by ext x; rfl
    rw [hh]
    exact ContinuousMap.Homotopy.refl _

lemma singularHomeomorph_quasiIso {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) :
    QuasiIso (singularMap (TopCat.isoOfHomeo (X := TopCat.of X) (Y := TopCat.of Y) e).hom) := by
  let F := (AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj Coeff
  letI : IsIso (F.map (TopCat.isoOfHomeo (X := TopCat.of X) (Y := TopCat.of Y) e).hom) := F.map_isIso _
  exact inferInstanceAs (QuasiIso (F.map (TopCat.isoOfHomeo (X := TopCat.of X) (Y := TopCat.of Y) e).hom))

lemma verticalInclusion_quasiIso {X : Type u} [TopologicalSpace X]
    {A : Set (X × OpenInterval)} (hA : VerticalConvex A)
    (r : OpenInterval) (hr : ∀ x, (x,r) ∈ A) :
    QuasiIso (singularMap (subspaceInclusion (TopCat.of (X × OpenInterval)) A)) := by
  let B : Set (X × OpenInterval) := univ
  let j : TopCat.of A ⟶ TopCat.of (X × OpenInterval) :=
    subspaceInclusion (TopCat.of (X × OpenInterval)) A
  let p : TopCat.of (X × OpenInterval) ⟶ TopCat.of X := TopCat.ofHom ⟨Prod.fst, continuous_fst⟩
  let e : (X × OpenInterval) ≃ₜ B := (Homeomorph.Set.univ _).symm
  let b : Set X := univ
  let q : TopCat.of B ⟶ TopCat.of b :=
    TopCat.ofHom ⟨fun x => ⟨x.val.1, mem_univ _⟩, continuous_subtype_val.fst.subtype_mk _⟩
  let e' : b ≃ₜ X := Homeomorph.Set.univ _
  have hP : QuasiIso (singularMap p) := by
    have he : (TopCat.isoOfHomeo (X := TopCat.of (X × OpenInterval)) (Y := TopCat.of B) e).hom ≫ q ≫ (TopCat.isoOfHomeo (X := TopCat.of b) (Y := TopCat.of X) e').hom = p := rfl
    rw [← he, ← singularMap_comp, ← singularMap_comp]
    letI := singularHomeomorph_quasiIso e
    letI := singularHomeomorph_quasiIso e'
    letI : QuasiIso (singularMap q) := verticalProjection_quasiIso (fun _ _ _ _ _ _ => mem_univ _)
      (fun _ _ => mem_univ _) r (fun _ _ => mem_univ _)
    infer_instance
  change QuasiIso (singularMap j)
  rw [← quasiIso_iff_comp_right (singularMap j) (singularMap p), singularMap_comp]
  have he : j ≫ p = (TopCat.ofHom ⟨fun x : A => ⟨x.val.1, mem_univ _⟩,
      continuous_subtype_val.fst.subtype_mk _⟩ : TopCat.of A ⟶ TopCat.of b) ≫
      (TopCat.isoOfHomeo (X := TopCat.of b) (Y := TopCat.of X) e').hom := rfl
  rw [he, ← singularMap_comp]
  letI := singularHomeomorph_quasiIso e'
  letI := verticalProjection_quasiIso hA (B := b) (fun _ _ => mem_univ _) r (fun x _ => hr x)
  infer_instance

end
end OMA.IntervalBundleProof

namespace OMA.IntervalBundleProof

open Set Function Topology
open OMA.S_mo_323574

universe u
noncomputable section

variable {F E : Type u} [TopologicalSpace F] [TopologicalSpace E] {p : E → F}

lemma manifoldInterior_open (n : ℕ) (X : Type u) [TopologicalSpace X] :
    IsOpen (manifoldInterior n X) := by
  rw [show manifoldInterior n X =
      ⋃ e : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin n)), e.source by
    ext x; exact mem_iUnion.symm]
  exact isOpen_iUnion fun e => e.open_source

lemma intervalBundle_continuous (h : IsIntervalBundle p) : Continuous p :=
  continuous_iff_continuousAt.mpr fun x => by
    obtain ⟨t, ht⟩ := h (p x)
    exact t.continuousAt_proj (t.mem_source.mpr ht)

lemma intervalBundle_t2 [T2Space F] (h : IsIntervalBundle p) : T2Space E where
  t2 x y hxy := by
    by_cases hp : p x = p y
    · obtain ⟨t, ht⟩ := h (p x)
      let e := t.toOpenPartialHomeomorph
      let a : e.target := ⟨e x, e.map_source (t.mem_source.mpr ht)⟩
      let b : e.target := ⟨e y, e.map_source (t.mem_source.mpr (hp ▸ ht))⟩
      have ha : e.symm a = x := e.left_inv (t.mem_source.mpr ht)
      have hb : e.symm b = y := e.left_inv (t.mem_source.mpr (hp ▸ ht))
      have hn : a ≠ b := fun he => hxy (ha.symm.trans ((congrArg (fun z : e.target => e.symm z) he).trans hb))
      obtain ⟨U, V, hU, hV, hxU, hyV, hd⟩ :=
        separated_by_isOpenEmbedding e.symm.isOpenEmbedding_restrict hn
      exact ⟨U, V, hU, hV, ha ▸ hxU, hb ▸ hyV, hd⟩
    · exact separated_by_continuous (intervalBundle_continuous h) hp

abbrev intervalInteriorIncl (r : OpenInterval) : Interval := ⟨r.val, r.property.1.le, r.property.2.le⟩

lemma intervalInteriorIncl_openEmbedding : IsOpenEmbedding intervalInteriorIncl := by
  let A : Set Interval := Subtype.val ⁻¹' Ioo (0 : ℝ) 1
  let e : OpenInterval ≃ₜ A :=
    { toFun := fun r => ⟨intervalInteriorIncl r, r.property⟩
      invFun := fun r => ⟨r.val.val, r.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
      continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }
  exact ((isOpen_Ioo.preimage (continuous_subtype_val : Continuous (Subtype.val : Interval → ℝ))).isOpenEmbedding_subtypeVal).comp e.isOpenEmbedding

abbrev interiorBase (t : Bundle.Trivialization Interval p) : Set F :=
  t.baseSet ∩ manifoldInterior 2 F

lemma interiorBase_open (t : Bundle.Trivialization Interval p) : IsOpen (interiorBase t) :=
  t.open_baseSet.inter (manifoldInterior_open 2 F)

def interiorProduct (t : Bundle.Trivialization Interval p) (z : interiorBase t × OpenInterval) : E :=
  t.toOpenPartialHomeomorph.symm (z.1.val, intervalInteriorIncl z.2)

lemma interiorProduct_openEmbedding (t : Bundle.Trivialization Interval p) :
    IsOpenEmbedding (interiorProduct t) := by
  let e := t.toOpenPartialHomeomorph
  let j : interiorBase t × OpenInterval → F × Interval :=
    Prod.map Subtype.val intervalInteriorIncl
  have hj : IsOpenEmbedding j :=
    (interiorBase_open t).isOpenEmbedding_subtypeVal.prodMap intervalInteriorIncl_openEmbedding
  let k : interiorBase t × OpenInterval → e.target := fun z => ⟨j z, t.mem_target.mpr z.1.property.1⟩
  have he : IsOpenEmbedding k := by
    refine ⟨?_, ?_⟩
    · exact IsEmbedding.of_comp (hj.continuous.subtype_mk _) continuous_subtype_val hj.isEmbedding
    · have hk : range k = Subtype.val ⁻¹' range j := by
        ext z
        exact ⟨fun ⟨w, hw⟩ => ⟨w, congrArg Subtype.val hw⟩,
          fun ⟨w, hw⟩ => ⟨w, Subtype.ext hw⟩⟩
      exact hk.symm ▸ hj.isOpen_range.preimage continuous_subtype_val
  exact e.symm.isOpenEmbedding_restrict.comp he

lemma interiorProduct_proj (t : Bundle.Trivialization Interval p) (z : interiorBase t × OpenInterval) :
    p (interiorProduct t z) = z.1.val := by
  exact t.proj_symm_apply (t.mem_target.mpr z.1.property.1)

lemma interiorProduct_mem (t : Bundle.Trivialization Interval p) (z : interiorBase t × OpenInterval) :
    interiorProduct t z ∈ manifoldInterior 3 E := by
  obtain ⟨a, ha⟩ := z.1.property.2
  let b := (isOpen_Ioo : IsOpen (Set.Ioo (0 : ℝ) 1)).isOpenEmbedding_subtypeVal
  let c := intervalInteriorIncl_openEmbedding
  letI : Nonempty OpenInterval := ⟨z.2⟩
  let i := c.toOpenPartialHomeomorph intervalInteriorIncl
  let j := b.toOpenPartialHomeomorph (Subtype.val : OpenInterval → ℝ)
  let k : EuclideanSpace ℝ (Fin 2) × ℝ ≃ₜ EuclideanSpace ℝ (Fin 3) :=
    (ContinuousLinearEquiv.ofFinrankEq (𝕜 := ℝ) (by
      rw [Module.finrank_prod, finrank_euclideanSpace_fin, Module.finrank_self,
        finrank_euclideanSpace_fin])).toHomeomorph
  refine ⟨(t.toOpenPartialHomeomorph.trans (a.prod (i.symm.trans j))).transHomeomorph k, ?_⟩
  have htarget : (z.1.val, intervalInteriorIncl z.2) ∈ t.toOpenPartialHomeomorph.target :=
    t.mem_target.mpr z.1.property.1
  have ht : t (interiorProduct t z) = (z.1.val, intervalInteriorIncl z.2) :=
    t.toOpenPartialHomeomorph.right_inv htarget
  have hs : intervalInteriorIncl z.2 ∈ i.target := by
    rw [c.toOpenPartialHomeomorph_target]
    exact mem_range_self _
  change interiorProduct t z ∈ (t.toOpenPartialHomeomorph.trans (a.prod (i.symm.trans j))).source
  rw [OpenPartialHomeomorph.trans_source]
  refine ⟨t.toOpenPartialHomeomorph.map_target htarget, ?_⟩
  change t (interiorProduct t z) ∈ (a.prod (i.symm.trans j)).source
  rw [ht]
  exact ⟨ha, ⟨hs, by rw [b.toOpenPartialHomeomorph_source]; exact mem_univ _⟩⟩

end
end OMA.IntervalBundleProof


namespace OMA.IntervalBundleProof
open CategoryTheory Category Limits HomologicalComplex Set OMA.S_mo_323574
universe u
noncomputable section

def inducedSubspace {X Y : TopCat.{u}} (f : X ⟶ Y) {A : Set X} {B : Set Y}
    (h : MapsTo f A B) : subspace X A ⟶ subspace Y B :=
  TopCat.ofHom ⟨fun x => ⟨f x, h x.property⟩,
    (f.hom.continuous.comp continuous_subtype_val).subtype_mk _⟩

lemma inducedSubspace_incl {X Y : TopCat.{u}} (f : X ⟶ Y) {A : Set X} {B : Set Y}
    (h : MapsTo f A B) :
    inducedSubspace f h ≫ subspaceInclusion Y B = subspaceInclusion X A ≫ f := rfl

def coverSequenceMap {X Y : TopCat.{u}} {A B : Set X} {C D : Set Y} (f : X ⟶ Y)
    (hA : MapsTo f A C) (hB : MapsTo f B D) : twoCoverSequence X A B ⟶ twoCoverSequence Y C D := by
  let S := twoCoverSequence X A B
  let T := twoCoverSequence Y C D
  let f₁ : S.X₁ ⟶ T.X₁ := singularMap (inducedSubspace f (hA.inter_inter hB))
  let f₂ : S.X₂ ⟶ T.X₂ := biprod.map (singularMap (inducedSubspace f hA)) (singularMap (inducedSubspace f hB))
  have hf : f₁ ≫ T.f = S.f ≫ f₂ := by
    apply biprod.hom_ext
    · change (f₁ ≫ biprod.lift _ _) ≫ biprod.fst = (biprod.lift _ _ ≫ f₂) ≫ biprod.fst
      simp only [f₂, Category.assoc, biprod.map_fst, biprod.lift_fst]
      simp only [← Category.assoc, biprod.lift_fst]
      simp only [f₁, singularMap_comp]
      rfl
    · change (f₁ ≫ biprod.lift _ _) ≫ biprod.snd = (biprod.lift _ _ ≫ f₂) ≫ biprod.snd
      simp only [f₂, Category.assoc, biprod.map_snd, biprod.lift_snd, Preadditive.comp_neg]
      simp only [← Category.assoc, biprod.lift_snd, Preadditive.comp_neg, Preadditive.neg_comp, f₁, singularMap_comp]
      rfl
  letI : Epi S.g := (twoCoverSequence_shortExact X A B).epi_g
  let hs := (twoCoverSequence_shortExact X A B).exact.gIsCokernel
  let co : CokernelCofork S.f := CokernelCofork.ofπ (f₂ ≫ T.g) (by rw [← Category.assoc, ← hf, Category.assoc, T.zero, comp_zero])
  exact ⟨f₁, f₂, hs.desc co, hf, (hs.fac co WalkingParallelPair.one).symm⟩

def coverSequenceSwap (X : TopCat.{u}) (A B : Set X) :
    twoCoverSequence X A B ⟶ twoCoverSequence X B A := by
  let S := twoCoverSequence X A B
  let T := twoCoverSequence X B A
  let f₁ : S.X₁ ⟶ T.X₁ := -singularMap (subspaceMap X (inter_comm A B).le)
  let f₂ : S.X₂ ⟶ T.X₂ := biprod.lift biprod.snd biprod.fst
  have hf : f₁ ≫ T.f = S.f ≫ f₂ := by
    apply biprod.hom_ext
    · change (f₁ ≫ biprod.lift _ _) ≫ biprod.fst = (biprod.lift _ _ ≫ f₂) ≫ biprod.fst
      simp only [f₂, Category.assoc, biprod.lift_fst, biprod.lift_snd, f₁,
        Preadditive.neg_comp, ← singularMap_comp]
      rw [singularMap_comp, subspaceMap_comp]
    · change (f₁ ≫ biprod.lift _ _) ≫ biprod.snd = (biprod.lift _ _ ≫ f₂) ≫ biprod.snd
      simp only [f₂, Category.assoc, biprod.lift_fst, biprod.lift_snd, f₁,
        Preadditive.neg_comp, Preadditive.comp_neg, neg_neg, ← singularMap_comp]
      rw [singularMap_comp, subspaceMap_comp]
  letI : Epi S.g := (twoCoverSequence_shortExact X A B).epi_g
  let hs := (twoCoverSequence_shortExact X A B).exact.gIsCokernel
  let co : CokernelCofork S.f := CokernelCofork.ofπ (f₂ ≫ T.g) (by rw [← Category.assoc, ← hf, Category.assoc, T.zero, comp_zero])
  exact ⟨f₁, f₂, hs.desc co, hf, (hs.fac co WalkingParallelPair.one).symm⟩

def diagSequenceMap {K L : ZComplex.{u}} (f : K ⟶ L) (rev : Bool) :
    diagonalSequence K ⟶ diagonalSequence L where
  τ₁ := if rev then -f else f
  τ₂ := if rev then biprod.lift (biprod.snd ≫ f) (biprod.fst ≫ f) else biprod.map f f
  τ₃ := f
  comm₁₂ := by
    cases rev <;> apply biprod.hom_ext <;>
      simp [diagonalSequence, Category.assoc]
  comm₂₃ := by
    cases rev <;> apply biprod.hom_ext' <;>
      simp [diagonalSequence, Category.assoc, biprod.lift_desc, Preadditive.comp_add, add_comm]

lemma singularMap_id (X : TopCat.{u}) : singularMap (𝟙 X) = 𝟙 (SChain X) :=
  CategoryTheory.Functor.map_id _ _

def coverAmbient {U X : TopCat.{u}} (m : U ⟶ X) (A B : Set U) :
    twoCoverSequence U A B ⟶ diagonalSequence (SChain X) :=
  twoCoverIntoAmbient U A B ≫ diagSequenceMap (singularMap m) false

lemma coverSequence_ambient₃ {U X : TopCat.{u}} (m : U ⟶ X) (A B : Set U) :
    (twoCoverSequence U A B).g ≫ (coverAmbient m A B).τ₃ =
      biprod.desc (singularMap (subspaceInclusion U A ≫ m))
        (singularMap (subspaceInclusion U B ≫ m)) := by
  change _ ≫ (coverInclusion U (twoOpens U A B) ≫ singularMap m) = _
  rw [← Category.assoc]
  change (biprod.desc _ _ ≫ coverInclusion U (twoOpens U A B)) ≫ singularMap m = _
  apply biprod.hom_ext'
  · simp only [Category.assoc, biprod.inl_desc_assoc]
    rw [← Category.assoc, toCover_comp, singularMap_comp, biprod.inl_desc]
    rfl
  · simp only [Category.assoc, biprod.inr_desc_assoc]
    rw [← Category.assoc, toCover_comp, singularMap_comp, biprod.inr_desc]
    rfl

lemma coverAmbient_natural {U V X Y : TopCat.{u}} {m : U ⟶ X} {k : V ⟶ Y}
    (f : U ⟶ V) (g : X ⟶ Y) (sq : f ≫ k = m ≫ g)
    {A B : Set U} {C D : Set V} (ha : MapsTo f A C) (hb : MapsTo f B D) :
    coverSequenceMap f ha hb ≫ coverAmbient k C D =
      coverAmbient m A B ≫ diagSequenceMap (singularMap g) false := by
  apply ShortComplex.hom_ext
  · change singularMap (inducedSubspace f (ha.inter_inter hb)) ≫
      (singularMap (subspaceInclusion V (C ∩ D)) ≫ singularMap k) =
      (singularMap (subspaceInclusion U (A ∩ B)) ≫ singularMap m) ≫ singularMap g
    simp only [singularMap_comp, ← Category.assoc, inducedSubspace_incl]
    simp only [Category.assoc, sq]
  · change biprod.map _ _ ≫ (biprod.map _ _ ≫ biprod.map _ _) =
      (biprod.map _ _ ≫ biprod.map _ _) ≫ biprod.map _ _
    apply biprod.hom_ext
    all_goals
      simp only [Category.assoc, biprod.map_fst, biprod.map_snd, biprod.map_fst_assoc, biprod.map_snd_assoc]
      simp only [singularMap_comp, ← Category.assoc, inducedSubspace_incl]
      simp only [Category.assoc, sq]
  · let S := twoCoverSequence U A B
    let h := coverSequenceMap f ha hb
    letI : Epi S.g := (twoCoverSequence_shortExact U A B).epi_g
    change h.τ₃ ≫ (coverAmbient k C D).τ₃ = (coverAmbient m A B).τ₃ ≫ singularMap g
    rw [← cancel_epi S.g, ← Category.assoc, ← h.comm₂₃, Category.assoc,
      coverSequence_ambient₃, ← Category.assoc, coverSequence_ambient₃]
    change biprod.map _ _ ≫ biprod.desc _ _ = _
    apply biprod.hom_ext'
    all_goals
      simp only [Category.assoc, biprod.inl_map_assoc, biprod.inr_map_assoc, biprod.inl_desc, biprod.inr_desc, biprod.inl_desc_assoc, biprod.inr_desc_assoc]
      simp only [singularMap_comp, ← Category.assoc, inducedSubspace_incl]
      simp only [Category.assoc, sq]

lemma coverAmbient_swap {U X : TopCat.{u}} (m : U ⟶ X) (A B : Set U) :
    coverSequenceSwap U A B ≫ coverAmbient m B A =
      coverAmbient m A B ≫ diagSequenceMap (singularMap (𝟙 X)) true := by
  apply ShortComplex.hom_ext
  · change (-singularMap (subspaceMap U (inter_comm A B).le)) ≫
      (singularMap (subspaceInclusion U (B ∩ A)) ≫ singularMap m) =
      (singularMap (subspaceInclusion U (A ∩ B)) ≫ singularMap m) ≫ (-singularMap (𝟙 X))
    simp only [Preadditive.neg_comp, Preadditive.comp_neg, singularMap_id, comp_id]
    rw [← Category.assoc, singularMap_comp, subspaceMap_inclusion]
  · apply biprod.hom_ext
    · change ((biprod.lift biprod.snd biprod.fst ≫ (biprod.map _ _ ≫ biprod.map _ _)) ≫ biprod.fst) =
        (((biprod.map _ _ ≫ biprod.map _ _) ≫ biprod.lift (_ ≫ _) (_ ≫ _)) ≫ biprod.fst)
      simp only [Category.assoc, biprod.map_snd, biprod.map_fst, biprod.lift_fst, biprod.lift_snd, biprod.map_fst_assoc, biprod.map_snd_assoc,
        biprod.lift_fst_assoc, biprod.lift_snd_assoc, singularMap_id]
      simp only [biprod.map_fst_assoc, biprod.map_snd_assoc, biprod.inl_desc, biprod.inr_desc, comp_id]
    · change ((biprod.lift biprod.snd biprod.fst ≫ (biprod.map _ _ ≫ biprod.map _ _)) ≫ biprod.snd) =
        (((biprod.map _ _ ≫ biprod.map _ _) ≫ biprod.lift (_ ≫ _) (_ ≫ _)) ≫ biprod.snd)
      simp only [Category.assoc, biprod.map_snd, biprod.map_fst, biprod.lift_fst, biprod.lift_snd, biprod.map_fst_assoc, biprod.map_snd_assoc,
        biprod.lift_fst_assoc, biprod.lift_snd_assoc, singularMap_id]
      simp only [biprod.map_fst_assoc, biprod.map_snd_assoc, comp_id]
  · let S := twoCoverSequence U A B
    let h := coverSequenceSwap U A B
    letI : Epi S.g := (twoCoverSequence_shortExact U A B).epi_g
    change h.τ₃ ≫ (coverAmbient m B A).τ₃ = (coverAmbient m A B).τ₃ ≫ singularMap (𝟙 X)
    rw [← cancel_epi S.g, ← Category.assoc, ← h.comm₂₃, Category.assoc,
      coverSequence_ambient₃, ← Category.assoc, coverSequence_ambient₃]
    change biprod.lift biprod.snd biprod.fst ≫ biprod.desc _ _ = _
    apply biprod.hom_ext'
    all_goals
      simp only [biprod.lift_desc, Preadditive.comp_add, Category.assoc, biprod.inl_fst,
        biprod.inl_snd, biprod.inr_fst, biprod.inr_snd, zero_comp, id_comp, add_zero, zero_add,
        biprod.inl_desc, biprod.inr_desc, biprod.inl_desc_assoc, biprod.inr_desc_assoc,
        biprod.inl_fst_assoc, biprod.inl_snd_assoc, biprod.inr_fst_assoc, biprod.inr_snd_assoc,
        singularMap_id]
      simp only [biprod.map_fst_assoc, biprod.map_snd_assoc, biprod.inl_desc, biprod.inr_desc, comp_id]

end
end OMA.IntervalBundleProof

namespace OMA.IntervalBundleProof
open CategoryTheory Category Limits HomologicalComplex Set OMA.S_mo_323574
universe u
noncomputable section

structure PairCover {X : Type u} [TopologicalSpace X] (S : Set X) where
  left : Set ↥Sᶜ
  right : Set ↥Sᶜ
  left_open : IsOpen left
  right_open : IsOpen right
  union_eq : left ∪ right = univ

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  {S : Set X} {T : Set Y}

abbrev PairCover.top (c : PairCover S) := twoCoverSequence (TopCat.of ↥Sᶜ) c.left c.right
abbrev PairCover.bottom (S : Set X) := diagonalSequence (SChain (TopCat.of X))
abbrev PairCover.arrow (c : PairCover S) : c.top ⟶ PairCover.bottom S :=
  coverAmbient (subspaceInclusion (TopCat.of X) Sᶜ) c.left c.right

abbrev PairCover.cones (c : PairCover S) := coneSequence c.arrow

lemma PairCover.cones_exact (c : PairCover S) : c.cones.ShortExact :=
  coneSequence_shortExact _ (twoCoverSequence_shortExact _ _ _) (diagonalSequence_shortExact _)

def PairCover.toPair (c : PairCover S) :
    Arrow.mk c.arrow.τ₃ ⟶ Arrow.mk (complementInclusion S) :=
  Arrow.homMk (coverInclusion (TopCat.of ↥Sᶜ) (twoOpens (TopCat.of ↥Sᶜ) c.left c.right))
    (𝟙 _) (by
    change coverInclusion (TopCat.of ↥Sᶜ) (twoOpens (TopCat.of ↥Sᶜ) c.left c.right) ≫
      complementInclusion S = (coverInclusion (TopCat.of ↥Sᶜ) (twoOpens (TopCat.of ↥Sᶜ) c.left c.right) ≫
      complementInclusion S) ≫ 𝟙 (SChain (TopCat.of X))
    exact (comp_id _).symm)

lemma PairCover.toPair_quasiIso (c : PairCover S) : QuasiIso (coneMap c.toPair) := by
  apply coneMap_quasiIso
  · intro n
    change Function.Injective
      (((coverInclusion (TopCat.of ↥Sᶜ) (twoOpens (TopCat.of ↥Sᶜ) c.left c.right)) ≫ complementInclusion S).f n)
    exact (singularInclusion_injective (TopCat.of X) Sᶜ n).comp
      (coverInclusion_injective _ _ n)
  · exact singularInclusion_injective (TopCat.of X) Sᶜ
  · apply coverInclusion_quasiIso (TopCat.of ↥Sᶜ) (twoOpens (TopCat.of ↥Sᶜ) c.left c.right)
    · intro j
      cases j
      · exact c.left_open
      · exact c.right_open
    · apply eq_univ_of_forall
      intro x
      have hx : x ∈ c.left ∪ c.right := by rw [c.union_eq]; exact mem_univ _
      exact hx.elim (fun h => mem_iUnion.mpr ⟨false, h⟩) (fun h => mem_iUnion.mpr ⟨true, h⟩)
  · exact inferInstanceAs (QuasiIso (𝟙 _))

def PairCover.bridge (c : PairCover S) (n : ℕ) :
    c.cones.X₃.homology n ≅ relativeHomology n S := by
  letI : QuasiIso (coneMap c.toPair) := c.toPair_quasiIso
  letI : IsIso (homologyMap (coneMap c.toPair) n) :=
    (quasiIsoAt_iff_isIso_homologyMap _ _).mp (QuasiIso.quasiIsoAt n)
  exact @asIso _ _ _ _ (homologyMap (coneMap c.toPair) n) (by assumption)

def PairCover.boundary (c : PairCover S) (n : ℕ) :
    relativeHomology (n + 1) S ⟶ c.cones.X₁.homology n :=
  (c.bridge (n + 1)).inv ≫ c.cones_exact.δ (n + 1) n (nextRel n)

lemma PairCover.middle_acyclic (c : PairCover S)
    (hL : QuasiIso (singularMap (subspaceInclusion (TopCat.of ↥Sᶜ) c.left ≫
      subspaceInclusion (TopCat.of X) Sᶜ)))
    (hR : QuasiIso (singularMap (subspaceInclusion (TopCat.of ↥Sᶜ) c.right ≫
      subspaceInclusion (TopCat.of X) Sᶜ))) : c.cones.X₂.Acyclic := by
  have h : c.arrow.τ₂ = biprod.map
      (singularMap (subspaceInclusion (TopCat.of ↥Sᶜ) c.left ≫ subspaceInclusion (TopCat.of X) Sᶜ))
      (singularMap (subspaceInclusion (TopCat.of ↥Sᶜ) c.right ≫ subspaceInclusion (TopCat.of X) Sᶜ)) := by
    change biprod.map _ _ ≫ biprod.map _ _ = _
    apply biprod.hom_ext
    all_goals simp only [Category.assoc, biprod.map_fst, biprod.map_snd,
      biprod.map_fst_assoc, biprod.map_snd_assoc, singularMap_comp]
  change (homotopyCofiber c.arrow.τ₂).Acyclic
  rw [h]
  apply cone_acyclic_of_quasiIso
  · intro n
    apply biprodMap_injective
    all_goals
      rw [← singularMap_comp, comp_f]
      exact (singularInclusion_injective _ _ n).comp (singularInclusion_injective _ _ n)
  · exact biprodMap_quasiIso _ _ hL hR

lemma PairCover.boundary_isIso (c : PairCover S) (n : ℕ)
    (hL : QuasiIso (singularMap (subspaceInclusion (TopCat.of ↥Sᶜ) c.left ≫
      subspaceInclusion (TopCat.of X) Sᶜ)))
    (hR : QuasiIso (singularMap (subspaceInclusion (TopCat.of ↥Sᶜ) c.right ≫
      subspaceInclusion (TopCat.of X) Sᶜ))) : IsIso (c.boundary n) := by
  letI : IsIso (c.cones_exact.δ (n + 1) n (nextRel n)) := by
    exact c.cones_exact.isIso_δ (n + 1) n (nextRel n)
      ((exactAt_iff_isZero_homology _ _).mp (c.middle_acyclic hL hR (n + 1)))
      ((exactAt_iff_isZero_homology _ _).mp (c.middle_acyclic hL hR n))
  unfold PairCover.boundary
  infer_instance

def PairCover.swap (c : PairCover S) : PairCover S :=
  ⟨c.right, c.left, c.right_open, c.left_open, (union_comm _ _).trans c.union_eq⟩

abbrev pairRestricted {f : X → Y} (hf : Continuous f) (h : MapsTo f Sᶜ Tᶜ) :
    TopCat.of ↥Sᶜ ⟶ TopCat.of ↥Tᶜ := TopCat.ofHom (complementMap hf h)

abbrev pairWhole {f : X → Y} (hf : Continuous f) : TopCat.of X ⟶ TopCat.of Y :=
  TopCat.ofHom ⟨f, hf⟩

def PairCover.naturalCones (c : PairCover S) (d : PairCover T) {f : X → Y}
    (hf : Continuous f) (h : MapsTo f Sᶜ Tᶜ)
    (ha : MapsTo (pairRestricted hf h) c.left d.left)
    (hb : MapsTo (pairRestricted hf h) c.right d.right) : c.cones ⟶ d.cones :=
  coneSequenceMap c.arrow d.arrow (coverSequenceMap (pairRestricted hf h) ha hb)
    (diagSequenceMap (singularMap (pairWhole hf)) false)
    (coverAmbient_natural (pairRestricted hf h) (pairWhole hf) rfl ha hb)

def PairCover.swapCones (c : PairCover S) : c.cones ⟶ c.swap.cones :=
  coneSequenceMap c.arrow c.swap.arrow (coverSequenceSwap (TopCat.of ↥Sᶜ) c.left c.right)
    (diagSequenceMap (singularMap (𝟙 (TopCat.of X))) true)
    (coverAmbient_swap (subspaceInclusion (TopCat.of X) Sᶜ) c.left c.right)

lemma PairCover.bridge_natural (c : PairCover S) (d : PairCover T) {f : X → Y}
    (hf : Continuous f) (h : MapsTo f Sᶜ Tᶜ)
    (ha : MapsTo (pairRestricted hf h) c.left d.left)
    (hb : MapsTo (pairRestricted hf h) c.right d.right) (n : ℕ) :
    homologyMap (c.naturalCones d hf h ha hb).τ₃ n ≫ (d.bridge n).hom =
      (c.bridge n).hom ≫ pairHomologyMap n hf h := by
  change homologyMap (coneMap (coneSequenceMap.arrow₃ c.arrow d.arrow
    (coverSequenceMap (pairRestricted hf h) ha hb)
    (diagSequenceMap (singularMap (pairWhole hf)) false)
    (coverAmbient_natural (pairRestricted hf h) (pairWhole hf) rfl ha hb))) n ≫ homologyMap (coneMap d.toPair) n =
    homologyMap (coneMap c.toPair) n ≫ homologyMap (coneMap (pairArrow hf h)) n
  simp only [← homologyMap_comp, ← homotopyCofiber.mapArrowHom_comp]
  congr 2
  apply Arrow.hom_ext
  · have hh := congrArg ShortComplex.Hom.τ₃
      (coverAmbient_natural (pairRestricted hf h) (pairRestricted hf h)
        (m := 𝟙 (TopCat.of ↥Sᶜ)) (k := 𝟙 (TopCat.of ↥Tᶜ)) (by simp) ha hb)
    change (coverSequenceMap (pairRestricted hf h) ha hb).τ₃ ≫
      (coverInclusion (TopCat.of ↥Tᶜ) (twoOpens (TopCat.of ↥Tᶜ) d.left d.right) ≫
        singularMap (𝟙 (TopCat.of ↥Tᶜ))) =
      (coverInclusion (TopCat.of ↥Sᶜ) (twoOpens (TopCat.of ↥Sᶜ) c.left c.right) ≫
        singularMap (𝟙 (TopCat.of ↥Sᶜ))) ≫ singularMap (pairRestricted hf h) at hh
    simp only [singularMap_id, comp_id] at hh
    exact hh
  · change singularMap (pairWhole hf) ≫ 𝟙 _ = 𝟙 _ ≫ singularMap (pairWhole hf)
    simp

lemma PairCover.bridge_swap (c : PairCover S) (n : ℕ) :
    homologyMap c.swapCones.τ₃ n ≫ (c.swap.bridge n).hom = (c.bridge n).hom := by
  change homologyMap (coneMap (coneSequenceMap.arrow₃ c.arrow c.swap.arrow
    (coverSequenceSwap _ _ _) (diagSequenceMap (singularMap (𝟙 (TopCat.of X))) true)
    (coverAmbient_swap _ _ _))) n ≫ homologyMap (coneMap c.swap.toPair) n =
    homologyMap (coneMap c.toPair) n
  simp only [← homologyMap_comp, ← homotopyCofiber.mapArrowHom_comp]
  congr 2
  apply Arrow.hom_ext
  · have hh := congrArg ShortComplex.Hom.τ₃ (coverAmbient_swap (𝟙 (TopCat.of ↥Sᶜ)) c.left c.right)
    change (coverSequenceSwap _ _ _).τ₃ ≫ coverInclusion _ _ = coverInclusion _ _
    change (coverSequenceSwap (TopCat.of ↥Sᶜ) c.left c.right).τ₃ ≫
      (coverInclusion (TopCat.of ↥Sᶜ) (twoOpens (TopCat.of ↥Sᶜ) c.right c.left) ≫
        singularMap (𝟙 (TopCat.of ↥Sᶜ))) =
      (coverInclusion (TopCat.of ↥Sᶜ) (twoOpens (TopCat.of ↥Sᶜ) c.left c.right) ≫
        singularMap (𝟙 (TopCat.of ↥Sᶜ))) ≫ singularMap (𝟙 (TopCat.of ↥Sᶜ)) at hh
    simp only [singularMap_id, comp_id] at hh
    exact hh
  · change singularMap (𝟙 (TopCat.of X)) ≫ 𝟙 _ = 𝟙 _
    simp only [singularMap_id, comp_id]

lemma PairCover.boundary_natural (c : PairCover S) (d : PairCover T) {f : X → Y}
    (hf : Continuous f) (h : MapsTo f Sᶜ Tᶜ)
    (ha : MapsTo (pairRestricted hf h) c.left d.left)
    (hb : MapsTo (pairRestricted hf h) c.right d.right) (n : ℕ) :
    c.boundary n ≫ homologyMap (c.naturalCones d hf h ha hb).τ₁ n =
      pairHomologyMap (n + 1) hf h ≫ d.boundary n := by
  erw [← cancel_epi (c.bridge (n + 1)).hom]
  simp only [PairCover.boundary, Category.assoc, Iso.hom_inv_id_assoc]
  erw [HomologySequence.δ_naturality (c.naturalCones d hf h ha hb) c.cones_exact d.cones_exact,
    ← Category.assoc]
  let δ := d.cones_exact.δ (n + 1) n (nextRel n)
  let m := homologyMap (c.naturalCones d hf h ha hb).τ₃ (n + 1)
  change m ≫ δ = _
  have hh := c.bridge_natural d hf h ha hb (n + 1)
  calc
    m ≫ δ = (m ≫ (d.bridge (n + 1)).hom) ≫ ((d.bridge (n + 1)).inv ≫ δ) := by
      rw [Category.assoc, Iso.hom_inv_id_assoc]
    _ = _ := by
      exact (congrArg (fun k => k ≫ ((d.bridge (n + 1)).inv ≫ δ)) hh).trans
        (Category.assoc _ _ _)

lemma PairCover.boundary_swap (c : PairCover S) (n : ℕ) :
    c.boundary n ≫ homologyMap c.swapCones.τ₁ n = c.swap.boundary n := by
  erw [← cancel_epi (c.bridge (n + 1)).hom]
  simp only [PairCover.boundary, Category.assoc, Iso.hom_inv_id_assoc]
  erw [HomologySequence.δ_naturality c.swapCones c.cones_exact c.swap.cones_exact]
  conv_rhs =>
    rw [← c.bridge_swap (n + 1)]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]

end
end OMA.IntervalBundleProof

namespace OMA.IntervalBundleProof
open CategoryTheory Category Limits HomologicalComplex Set OMA.S_mo_323574
universe u
noncomputable section

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

abbrev box (S : Set X) (a b : OpenInterval) : Set (X × OpenInterval) := S ×ˢ Icc a b

abbrev boxLower (S : Set X) (a : OpenInterval) : Set (X × OpenInterval) :=
  {z | z.1 ∉ S ∨ z.2 < a}

abbrev boxUpper (S : Set X) (b : OpenInterval) : Set (X × OpenInterval) :=
  {z | z.1 ∉ S ∨ b < z.2}

def boxCover {S : Set X} (hS : IsClosed S) (a b : OpenInterval) :
    PairCover (box S a b) where
  left := Subtype.val ⁻¹' boxLower S a
  right := Subtype.val ⁻¹' boxUpper S b
  left_open := ((hS.isOpen_compl.preimage continuous_fst).union
    (isOpen_Iio.preimage continuous_snd)).preimage continuous_subtype_val
  right_open := ((hS.isOpen_compl.preimage continuous_fst).union
    (isOpen_Ioi.preimage continuous_snd)).preimage continuous_subtype_val
  union_eq := by
    ext z
    refine ⟨fun _ => mem_univ _, fun _ => ?_⟩
    by_cases hx : z.val.1 ∈ S
    · by_cases ha : z.val.2 < a
      · exact Or.inl (Or.inr ha)
      · by_cases hb : b < z.val.2
        · exact Or.inr (Or.inr hb)
        · exact False.elim (z.property ⟨hx, le_of_not_gt ha, le_of_not_gt hb⟩)
    · exact Or.inl (Or.inl hx)

lemma boxLeft_quasiIso {S : Set X} (hS : IsClosed S) (a b : OpenInterval) :
    QuasiIso (singularMap (subspaceInclusion (TopCat.of ↥(box S a b)ᶜ) (boxCover hS a b).left ≫
      subspaceInclusion (TopCat.of (X × OpenInterval)) (box S a b)ᶜ)) := by
  let c := boxCover hS a b
  let e : c.left ≃ₜ boxLower S a :=
    { toFun := fun z => ⟨z.val.val, z.property⟩
      invFun := fun z => ⟨⟨z.val, fun h => z.property.elim (fun h' => h' h.1)
        (fun h' => (not_lt_of_ge h.2.1) h')⟩, z.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
  let k : TopCat.of ↥c.left ⟶ TopCat.of ↥(boxLower S a) :=
    TopCat.ofHom ⟨e, e.continuous⟩
  have hk : subspaceInclusion (TopCat.of ↥(box S a b)ᶜ) c.left ≫
      subspaceInclusion (TopCat.of (X × OpenInterval)) (box S a b)ᶜ =
      k ≫ subspaceInclusion (TopCat.of (X × OpenInterval)) (boxLower S a) := rfl
  change QuasiIso (singularMap (subspaceInclusion (TopCat.of ↥(box S a b)ᶜ) c.left ≫
    subspaceInclusion (TopCat.of (X × OpenInterval)) (box S a b)ᶜ))
  rw [hk]
  letI : QuasiIso (singularMap k) := singularHomeomorph_quasiIso e
  rw [← singularMap_comp]
  obtain ⟨r, hr⟩ : ∃ r : OpenInterval, r < a := by
    refine ⟨⟨(a : ℝ) / 2, ?_⟩, ?_⟩
    · constructor <;> linarith [a.property.1, a.property.2]
    · change (a : ℝ) / 2 < (a : ℝ)
      linarith [a.property.1]
  letI : QuasiIso (singularMap (subspaceInclusion (TopCat.of (X × OpenInterval)) (boxLower S a))) := by
    apply verticalInclusion_quasiIso (A := boxLower S a) _ r (fun x => Or.inr hr)
    intro x r s h₁ h₂ t
    by_cases hx : x ∈ S
    · right
      change (1 - (t : ℝ)) * (r : ℝ) + (t : ℝ) * (s : ℝ) < (a : ℝ)
      have h₁' : (r : ℝ) < (a : ℝ) := h₁.resolve_left (not_not_intro hx)
      have h₂' : (s : ℝ) < (a : ℝ) := h₂.resolve_left (not_not_intro hx)
      have hm : max (r : ℝ) (s : ℝ) < (a : ℝ) := max_lt h₁' h₂'
      calc
        _ ≤ (1 - (t : ℝ)) * max (r : ℝ) (s : ℝ) + (t : ℝ) * max (r : ℝ) (s : ℝ) :=
          add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) (sub_nonneg.mpr t.property.2))
            (mul_le_mul_of_nonneg_left (le_max_right _ _) t.property.1)
        _ = _ := by ring
        _ < _ := hm
    · exact Or.inl hx
  infer_instance

lemma boxRight_quasiIso {S : Set X} (hS : IsClosed S) (a b : OpenInterval) :
    QuasiIso (singularMap (subspaceInclusion (TopCat.of ↥(box S a b)ᶜ) (boxCover hS a b).right ≫
      subspaceInclusion (TopCat.of (X × OpenInterval)) (box S a b)ᶜ)) := by
  let c := boxCover hS a b
  let e : c.right ≃ₜ boxUpper S b :=
    { toFun := fun z => ⟨z.val.val, z.property⟩
      invFun := fun z => ⟨⟨z.val, fun h => z.property.elim (fun h' => h' h.1)
        (fun h' => (not_lt_of_ge h.2.2) h')⟩, z.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
  let k : TopCat.of ↥c.right ⟶ TopCat.of ↥(boxUpper S b) :=
    TopCat.ofHom ⟨e, e.continuous⟩
  have hk : subspaceInclusion (TopCat.of ↥(box S a b)ᶜ) c.right ≫
      subspaceInclusion (TopCat.of (X × OpenInterval)) (box S a b)ᶜ =
      k ≫ subspaceInclusion (TopCat.of (X × OpenInterval)) (boxUpper S b) := rfl
  change QuasiIso (singularMap (subspaceInclusion (TopCat.of ↥(box S a b)ᶜ) c.right ≫
    subspaceInclusion (TopCat.of (X × OpenInterval)) (box S a b)ᶜ))
  rw [hk]
  letI : QuasiIso (singularMap k) := singularHomeomorph_quasiIso e
  rw [← singularMap_comp]
  obtain ⟨r, hr⟩ : ∃ r : OpenInterval, b < r := by
    refine ⟨⟨(1 + (b : ℝ)) / 2, ?_⟩, ?_⟩
    · constructor <;> linarith [b.property.1, b.property.2]
    · change (b : ℝ) < (1 + (b : ℝ)) / 2
      linarith [b.property.2]
  letI : QuasiIso (singularMap (subspaceInclusion (TopCat.of (X × OpenInterval)) (boxUpper S b))) := by
    apply verticalInclusion_quasiIso (A := boxUpper S b) _ r (fun x => Or.inr hr)
    intro x r s h₁ h₂ t
    by_cases hx : x ∈ S
    · right
      change (b : ℝ) < (1 - (t : ℝ)) * (r : ℝ) + (t : ℝ) * (s : ℝ)
      have h₁' : (b : ℝ) < (r : ℝ) := h₁.resolve_left (not_not_intro hx)
      have h₂' : (b : ℝ) < (s : ℝ) := h₂.resolve_left (not_not_intro hx)
      have hm : (b : ℝ) < min (r : ℝ) (s : ℝ) := lt_min h₁' h₂'
      calc
        _ < _ := hm
        _ = (1 - (t : ℝ)) * min (r : ℝ) (s : ℝ) + (t : ℝ) * min (r : ℝ) (s : ℝ) := by ring
        _ ≤ _ :=
          add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) (sub_nonneg.mpr t.property.2))
            (mul_le_mul_of_nonneg_left (min_le_right _ _) t.property.1)
    · exact Or.inl hx
  infer_instance

def boxIntersect {S : Set X} (hS : IsClosed S) {a b : OpenInterval} (hab : a ≤ b) :
    ↑((boxCover hS a b).left ∩ (boxCover hS a b).right) ≃ₜ (↥Sᶜ × OpenInterval) where
  toFun z :=
    ⟨⟨z.val.val.1, fun hx => (not_lt_of_ge hab)
      ((z.property.2.resolve_left (not_not_intro hx)).trans (z.property.1.resolve_left (not_not_intro hx)))⟩,
      z.val.val.2⟩
  invFun z := ⟨⟨(z.1.val,z.2), fun hx => z.1.property hx.1⟩, Or.inl z.1.property, Or.inl z.1.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := ((continuous_subtype_val.comp continuous_subtype_val).fst.subtype_mk _).prodMk
    (continuous_subtype_val.comp continuous_subtype_val).snd
  continuous_invFun := (((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd).subtype_mk _).subtype_mk _

def boxProjection {S : Set X} (hS : IsClosed S) {a b : OpenInterval} (hab : a ≤ b) :
    Arrow.mk (boxCover hS a b).arrow.τ₁ ⟶ Arrow.mk (complementInclusion S) :=
  Arrow.homMk
    (singularMap (TopCat.ofHom ⟨fun z => (boxIntersect hS hab z).1,
      (boxIntersect hS hab).continuous.fst⟩))
    (singularMap (TopCat.ofHom ⟨Prod.fst, continuous_fst⟩))
    (by
      change singularMap _ ≫ singularMap _ = (singularMap _ ≫ singularMap _) ≫ singularMap _
      simp only [singularMap_comp]
      rfl)

lemma productProjection_quasiIso (X : Type u) [TopologicalSpace X] :
    QuasiIso (singularMap (TopCat.ofHom (⟨Prod.fst, continuous_fst⟩ : C(X × OpenInterval, X)))) := by
  let e : (X × OpenInterval) ≃ₜ (univ : Set (X × OpenInterval)) := (Homeomorph.Set.univ _).symm
  let e' : (univ : Set X) ≃ₜ X := Homeomorph.Set.univ _
  let r : OpenInterval := ⟨1/2, by constructor <;> norm_num⟩
  let p : TopCat.of ↥(univ : Set (X × OpenInterval)) ⟶ TopCat.of ↥(univ : Set X) :=
    TopCat.ofHom ⟨fun x => ⟨x.val.1, mem_univ _⟩, continuous_subtype_val.fst.subtype_mk _⟩
  change QuasiIso (singularMap ((TopCat.isoOfHomeo (X := TopCat.of _) (Y := TopCat.of _) e).hom ≫ p ≫ (TopCat.isoOfHomeo (X := TopCat.of _) (Y := TopCat.of _) e').hom))
  rw [← singularMap_comp, ← singularMap_comp]
  letI := singularHomeomorph_quasiIso e
  letI := singularHomeomorph_quasiIso e'
  letI : QuasiIso (singularMap p) :=
    verticalProjection_quasiIso (fun _ _ _ _ _ _ => mem_univ _) (fun _ _ => mem_univ _) r (fun _ _ => mem_univ _)
  infer_instance

lemma boxProjection_quasiIso {S : Set X} (hS : IsClosed S) {a b : OpenInterval} (hab : a ≤ b) :
    QuasiIso (coneMap (boxProjection hS hab)) := by
  apply coneMap_quasiIso
  · intro n
    change Function.Injective ((singularMap _ ≫ singularMap _).f n)
    rw [comp_f]
    exact (singularInclusion_injective _ _ n).comp (singularInclusion_injective _ _ n)
  · exact singularInclusion_injective _ _
  · change QuasiIso (singularMap ((TopCat.isoOfHomeo (X := TopCat.of _) (Y := TopCat.of _) (boxIntersect hS hab)).hom ≫
      TopCat.ofHom (⟨Prod.fst, continuous_fst⟩ : C(↥Sᶜ × OpenInterval, ↥Sᶜ))))
    rw [← singularMap_comp]
    letI := singularHomeomorph_quasiIso (boxIntersect hS hab)
    letI := productProjection_quasiIso ↥Sᶜ
    infer_instance
  · exact productProjection_quasiIso X

def boxDesuspend (n : ℕ) {S : Set X} (hS : IsClosed S) {a b : OpenInterval} (hab : a ≤ b) :
    relativeHomology (n + 1) (box S a b) ⟶ relativeHomology n S :=
  (boxCover hS a b).boundary n ≫ homologyMap (coneMap (boxProjection hS hab)) n

lemma boxDesuspend_isIso (n : ℕ) {S : Set X} (hS : IsClosed S) {a b : OpenInterval} (hab : a ≤ b) :
    IsIso (boxDesuspend n hS hab) := by
  let c := boxCover hS a b
  let f := c.boundary n
  let g : c.cones.X₁.homology n ⟶ relativeHomology n S :=
    homologyMap (coneMap (boxProjection hS hab)) n
  letI : IsIso f := c.boundary_isIso n (boxLeft_quasiIso hS a b) (boxRight_quasiIso hS a b)
  letI : IsIso g :=
    (quasiIsoAt_iff_isIso_homologyMap _ _).mp ((boxProjection_quasiIso hS hab).1 n)
  exact inferInstanceAs (IsIso (f ≫ g))

def boxSuspension (n : ℕ) {S : Set X} (hS : IsClosed S) {a b : OpenInterval} (hab : a ≤ b) :
    relativeHomology n S ≅ relativeHomology (n + 1) (box S a b) :=
  (@asIso _ _ _ _ (boxDesuspend n hS hab) (boxDesuspend_isIso n hS hab)).symm

end
end OMA.IntervalBundleProof

namespace OMA.IntervalBundleProof
open CategoryTheory Category Limits HomologicalComplex Set OMA.S_mo_323574 Topology
universe u
noncomputable section

variable {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

lemma pairHomologyMap_homeo (n : ℕ) {S : Set X} {T : Set Y} (e : X ≃ₜ Y)
    (h : ∀ x, e x ∈ T ↔ x ∈ S) :
    IsIso (pairHomologyMap n (S := S) (T := T) e.continuous (fun _ hx ht => hx ((h _).mp ht))) := by
  let a := pairArrow (S := S) (T := T) e.continuous (fun _ hx ht => hx ((h _).mp ht))
  let k : MapsTo e.symm Tᶜ Sᶜ := fun y hy hS => hy (by simpa using (h (e.symm y)).mpr hS)
  let b := pairArrow (S := T) (T := S) e.symm.continuous k
  have hab : a ≫ b = 𝟙 _ := by
    dsimp only [a, b]
    erw [← pairArrow_comp e.continuous e.symm.continuous]
    rw [← pairArrow_id]
    apply Arrow.hom_ext
    · change singularChains.map _ = singularChains.map _
      congr 1
      apply TopCat.hom_ext
      ext z
      exact e.symm_apply_apply z.val
    · change singularChains.map _ = singularChains.map _
      congr 1
      apply TopCat.hom_ext
      ext z
      exact e.symm_apply_apply z
  have hba : b ≫ a = 𝟙 _ := by
    dsimp only [a, b]
    erw [← pairArrow_comp e.symm.continuous e.continuous]
    rw [← pairArrow_id]
    apply Arrow.hom_ext
    · change singularChains.map _ = singularChains.map _
      congr 1
      apply TopCat.hom_ext
      ext z
      exact e.apply_symm_apply z.val
    · change singularChains.map _ = singularChains.map _
      congr 1
      apply TopCat.hom_ext
      ext z
      exact e.apply_symm_apply z
  let i : Arrow.mk (complementInclusion S) ≅ Arrow.mk (complementInclusion T) := ⟨a,b,hab,hba⟩
  change IsIso ((homologyFunctor _ _ n).map (coneMap i.hom))
  have hi : IsIso (coneMap i.hom) := by
    refine ⟨⟨coneMap i.inv, ?_, ?_⟩⟩
    · rw [← homotopyCofiber.mapArrowHom_comp, i.hom_inv_id, homotopyCofiber.mapArrowHom_id]
    · rw [← homotopyCofiber.mapArrowHom_comp, i.inv_hom_id, homotopyCofiber.mapArrowHom_id]
  exact (homologyFunctor _ _ n).map_isIso _

lemma pairHomologyMap_openEmbedding (n : ℕ) {S : Set X} {T : Set Y} {f : X → Y}
    (hf : IsOpenEmbedding f) (hT : f '' S = T) (hclosed : IsClosed T)
    (hmap : MapsTo f Sᶜ Tᶜ) :
    IsIso (pairHomologyMap n hf.continuous hmap) := by
  subst T
  let A := range f
  let e : X ≃ₜ A := hf.isEmbedding.toHomeomorph
  have he (x : X) : (e x).val = f x := rfl
  let S' : Set A := Subtype.val ⁻¹' (f '' S)
  have hSS (x : X) : e x ∈ S' ↔ x ∈ S := by
    change f x ∈ f '' S ↔ x ∈ S
    exact hf.injective.mem_set_image
  letI := pairHomologyMap_homeo n e hSS
  letI := relativeExcision_isIso (A := A) n hf.isOpen_range hclosed (image_subset_range _ _)
  have hi := pairHomologyMap_comp (U := f '' S) n e.continuous continuous_subtype_val
    (fun _ hx ht => hx ((hSS _).mp ht)) (fun _ hx => hx)
  erw [hi]
  infer_instance

lemma pairHomologyMap_restrict_natural (n : ℕ) {S S' : Set X} {T T' : Set Y} {f : X → Y}
    (hf : Continuous f) (hS : S' ⊆ S) (hT : T' ⊆ T)
    (h : MapsTo f Sᶜ Tᶜ) (h' : MapsTo f S'ᶜ T'ᶜ) :
    pairHomologyMap n hf h ≫ restrictHomology n hT =
      restrictHomology n hS ≫ pairHomologyMap n hf h' := by
  rw [← pairHomologyMap_restrict n hS, ← pairHomologyMap_restrict n hT]
  exact (pairHomologyMap_comp n hf continuous_id h
    (fun _ hx ht => hx (hT ht))).symm.trans
    (pairHomologyMap_comp n continuous_id hf (fun _ hx ht => hx (hS ht)) h')

def pointMap (n : ℕ) {f : X → Y} (hf : Continuous f) (hi : Function.Injective f) (x : X) :
    relativeHomology n ({x} : Set X) ⟶ relativeHomology n ({f x} : Set Y) :=
  pairHomologyMap n hf (fun z hz h => hz (hi h))

lemma pointMap_comp (n : ℕ) {f : X → Y} {g : Y → Z}
    (hf : Continuous f) (hg : Continuous g) (hi : Function.Injective f)
    (hj : Function.Injective g) (x : X) :
    pointMap n (hg.comp hf) (hj.comp hi) x = pointMap n hf hi x ≫ pointMap n hg hj (f x) :=
  pairHomologyMap_comp n _ _ _ _

lemma pointMap_isIso [T2Space Y] (n : ℕ) {f : X → Y} (hf : IsOpenEmbedding f) (x : X) :
    IsIso (pointMap n hf.continuous hf.injective x) := by
  exact pairHomologyMap_openEmbedding n hf image_singleton isClosed_singleton _

lemma germPull [LocallyCompactSpace X] [T2Space Y] (n : ℕ) {f : X → Y}
    (hf : IsOpenEmbedding f)
    (ori : ∀ y : manifoldInterior n Y, relativeHomology n ({y.val} : Set Y))
    (hori : ∀ y : manifoldInterior n Y, ∃ U : Set Y, IsOpen U ∧ y.val ∈ U ∧
      U ⊆ manifoldInterior n Y ∧ ∃ c : relativeHomology n U,
        ∀ (z : manifoldInterior n Y) (hz : z.val ∈ U),
          restrictHomology n (singleton_subset_iff.mpr hz) c = ori z)
    (hinter : ∀ x, f x ∈ manifoldInterior n Y) (x : X) :
    ∃ S : Set X, IsCompact S ∧ S ∈ 𝓝 x ∧ ∃ c : relativeHomology n S,
      ∀ y (hy : y ∈ S), pointMap n hf.continuous hf.injective y
        (restrictHomology n (singleton_subset_iff.mpr hy) c) = ori ⟨f y, hinter y⟩ := by
  obtain ⟨U, hU, hxU, _, c, hc⟩ := hori ⟨f x, hinter x⟩
  obtain ⟨S, hS, hSU, hcS⟩ := LocallyCompactSpace.local_compact_nhds x _
    ((hU.preimage hf.continuous).mem_nhds hxU)
  let T := f '' S
  have hTU : T ⊆ U := image_subset_iff.mpr hSU
  have hpre : MapsTo f Sᶜ Tᶜ := fun _ hx ⟨z,hz,heq⟩ => hx (hf.injective heq ▸ hz)
  let m := pairHomologyMap n hf.continuous hpre
  letI : IsIso m := pairHomologyMap_openEmbedding n hf rfl (hcS.image hf.continuous).isClosed hpre
  have hsurj := (ModuleCat.epi_iff_surjective m).mp inferInstance
  obtain ⟨d, hd⟩ := hsurj (restrictHomology n hTU c)
  refine ⟨S, hcS, hS, d, ?_⟩
  intro y hy
  have hn := pairHomologyMap_restrict_natural n hf.continuous
    (singleton_subset_iff.mpr hy) (singleton_subset_iff.mpr (mem_image_of_mem f hy))
    hpre (fun _ hx h => hx (hf.injective h))
  have he := congr($hn d)
  change restrictHomology n _ (m d) = _ at he
  rw [hd] at he
  change _ = pointMap n hf.continuous hf.injective y (restrictHomology n (singleton_subset_iff.mpr hy) d) at he
  have hcomp := congr($(restrictHomology_comp n hTU
    (singleton_subset_iff.mpr (mem_image_of_mem f hy))) c)
  exact he.symm.trans (hcomp.trans (hc ⟨f y, hinter y⟩ (hSU hy)))

end
end OMA.IntervalBundleProof

namespace OMA.IntervalBundleProof
open CategoryTheory Category Limits HomologicalComplex Set Simplicial OMA.S_mo_323574
universe u
noncomputable section

variable {X : Type u} [TopologicalSpace X]


lemma restrictChain_injective {S T : Set X} (h : T ⊆ S) (n : ℕ) :
    Function.Injective ((pairChainMap (S := S) (T := T) continuous_id
      (fun _ hx ht => hx (h ht))).f n) := by
  let a := pairArrow (S := S) (T := T) continuous_id (fun _ hx ht => hx (h ht))
  change Function.Injective ((coneMap a).f n)
  have hr : a.right = 𝟙 _ := singularChains.map_id _
  have hl (m : ℕ) : Function.Injective (a.left.f m) := by
    change Function.Injective ((singularMap (subspaceMap (TopCat.of X)
      (compl_subset_compl.mpr h))).f m)
    apply Function.Injective.of_comp (f := (singularMap (subspaceInclusion (TopCat.of X) Tᶜ)).f m)
    change Function.Injective (((singularMap (subspaceMap (TopCat.of X) (compl_subset_compl.mpr h)) ≫
      singularMap (subspaceInclusion (TopCat.of X) Tᶜ)).f m))
    rw [singularMap_comp, subspaceMap_inclusion]
    exact singularInclusion_injective _ _ _
  intro x y he
  cases n with
  | zero =>
    apply cone_ext_zero
    have hh := congrArg (coneSnd (complementInclusion T) 0) he
    simp only [coneMap_snd_apply, hr, id_f] at hh
    erw [ModuleCat.id_apply, ModuleCat.id_apply] at hh
    exact hh
  | succ n =>
    apply cone_ext (complementInclusion _) n
    · apply hl n
      simpa only [coneMap_fst_apply] using congrArg (coneFst (complementInclusion T) n) he
    · have hh := congrArg (coneSnd (complementInclusion T) (n + 1)) he
      simp only [coneMap_snd_apply, hr, id_f] at hh
      erw [ModuleCat.id_apply, ModuleCat.id_apply] at hh
      exact hh

lemma localFill [T2Space X] (x : X) (m : ℕ)
    (a : (SChain (TopCat.of ↥({x} : Set X)ᶜ)).X m) :
    ∃ V : Set X, IsOpen V ∧ x ∈ V ∧
      ∀ (T : Set X) (hx : x ∈ T), T ⊆ V →
        ∃ b : (SChain (TopCat.of ↥Tᶜ)).X m,
          (singularMap (subspaceMap (TopCat.of X)
            (compl_subset_compl.mpr (singleton_subset_iff.mpr hx)))).f m b = a := by
  classical
  let Z := TopCat.of ↥({x} : Set X)ᶜ
  let c := ambientChain (TopCat.of X) ({x} : Set X)ᶜ m a
  let K := ⋃ zi : c.support, range ((TopCat.of X).toSSetObjEquiv (Opposite.op ⦋m⦌) zi.val)
  have hc : IsCompact K := isCompact_iUnion (fun zi => isCompact_range
    ((TopCat.of X).toSSetObjEquiv (Opposite.op ⦋m⦌) zi.val).continuous)
  have hK : K ⊆ ({x} : Set X)ᶜ := by
    intro y hy
    obtain ⟨i, hi⟩ := mem_iUnion.mp hy
    exact ambientChain_mem (TopCat.of X) _ m a i.val i.property hi
  refine ⟨Kᶜ, hc.isClosed.isOpen_compl, fun hx => hK hx rfl, ?_⟩
  intro T hx hT
  obtain ⟨b, hb⟩ := ambientChain_exists (TopCat.of X) Tᶜ m c (by
    intro i hi y hy ht
    exact hT ht (mem_iUnion.mpr ⟨⟨i, hi⟩, hy⟩))
  refine ⟨b, ambientChain_injective (TopCat.of X) ({x} : Set X)ᶜ m ?_⟩
  rw [ambientChain_map, hb]

lemma restrictChain_pair {S T : Set X} (h : T ⊆ S) (n : ℕ)
    (a : (singularChains.obj (TopCat.of ↥Sᶜ)).X n)
    (b : (singularChains.obj (TopCat.of X)).X (n + 1)) :
    (pairChainMap (S := S) (T := T) continuous_id
      (fun _ hx ht => hx (h ht))).f (n + 1) (conePair (complementInclusion S) n a b) =
      conePair (complementInclusion T) n
        ((singularChains.map (subspaceMap (TopCat.of X) (compl_subset_compl.mpr h))).f n a) b := by
  let q := pairArrow (S := S) (T := T) continuous_id (fun _ hx ht => hx (h ht))
  change (coneMap q).f (n + 1) _ = _
  have hr : q.right = 𝟙 _ := singularChains.map_id _
  apply cone_ext (complementInclusion _) n
  · rw [coneMap_fst_apply, conePair_fst, conePair_fst]
    rfl
  · simp only [coneMap_snd_apply, conePair_snd, hr, id_f]
    exact ModuleCat.id_apply _ _

lemma restrictChain_comp {S T U : Set X} (h : T ⊆ S) (k : U ⊆ T) :
    pairChainMap (S := S) (T := T) continuous_id (fun _ hx ht => hx (h ht)) ≫
      pairChainMap (S := T) (T := U) continuous_id (fun _ hx ht => hx (k ht)) =
      pairChainMap (S := S) (T := U) continuous_id (fun _ hx ht => hx (h (k ht))) :=
  (pairChainMap_comp continuous_id continuous_id _ _).symm

lemma restriction_zero_near [T2Space X] (n : ℕ) {S : Set X} (x : X) (hx : x ∈ S)
    (c : relativeHomology n S)
    (hc : restrictHomology n (singleton_subset_iff.mpr hx) c = 0) :
    ∃ V : Set X, IsOpen V ∧ x ∈ V ∧
      restrictHomology n (inter_subset_left : S ∩ V ⊆ S) c = 0 := by
  let P (T : Set X) := homotopyCofiber (complementInclusion T)
  let R {S T : Set X} (h : T ⊆ S) :=
    pairChainMap (S := S) (T := T) continuous_id (fun _ hx ht => hx (h ht))
  let h := singleton_subset_iff.mpr hx
  obtain ⟨z, hz⟩ := (ModuleCat.epi_iff_surjective ((P S).homologyπ n)).mp inferInstance c
  have hz' : (P {x}).homologyπ n (cyclesMap (R h) n z) = 0 := by
    have he := congr($(homologyπ_naturality (R h) n) z)
    change (P {x}).homologyπ n (cyclesMap (R h) n z) = _
    rw [← show homologyMap (R h) n ((P S).homologyπ n z) =
      (P {x}).homologyπ n (cyclesMap (R h) n z) from he]
    rw [hz]
    have hh := pairHomologyMap_restrict n h
    exact congr($hh c).trans hc
  obtain ⟨w, hw⟩ := (cycleBoundary_iff (P {x}) n _).mp hz'
  obtain ⟨V, hVo, hxV, hV⟩ := localFill x n (coneFst (complementInclusion {x}) n w)
  let T := S ∩ V
  let k : T ⊆ S := inter_subset_left
  let l : ({x} : Set X) ⊆ T := singleton_subset_iff.mpr ⟨hx, hxV⟩
  obtain ⟨a, ha⟩ := hV T ⟨hx, hxV⟩ inter_subset_right
  let b := coneSnd (complementInclusion {x}) (n + 1) w
  let w' := conePair (complementInclusion T) n a b
  have hww : (R l).f (n + 1) w' = w := by
    change (pairChainMap (S := T) (T := {x}) continuous_id (fun _ hx ht => hx (l ht))).f (n + 1)
      (conePair (complementInclusion T) n a b) = w
    erw [restrictChain_pair l n a b, ha]
    apply cone_ext (complementInclusion _) n
    · exact conePair_fst _ _ _ _
    · exact conePair_snd _ _ _ _
  have hb : (P T).d (n + 1) n w' = (P T).iCycles n (cyclesMap (R k) n z) := by
    apply restrictChain_injective l
    change (R l).f n _ = (R l).f n _
    rw [← chain_comm_elem (R l) n w', hww, hw]
    have h₁ := congr($(cyclesMap_i (R l) n) (cyclesMap (R k) n z))
    have h₂ := congr($(cyclesMap_comp (R k) (R l) n) z)
    change (P {x}).iCycles n (cyclesMap (R l) n (cyclesMap (R k) n z)) =
      (R l).f n ((P T).iCycles n (cyclesMap (R k) n z)) at h₁
    change cyclesMap (R k ≫ R l) n z = cyclesMap (R l) n (cyclesMap (R k) n z) at h₂
    rw [← h₁, ← h₂, restrictChain_comp k l]
  refine ⟨V, hVo, hxV, ?_⟩
  have hzero := (cycleBoundary_iff (P T) n _).mpr ⟨w', hb⟩
  have he := congr($(homologyπ_naturality (R k) n) z)
  change homologyMap (R k) n ((P S).homologyπ n z) =
    (P T).homologyπ n (cyclesMap (R k) n z) at he
  rw [hz, hzero] at he
  exact (congr($(pairHomologyMap_restrict n k) c)).symm.trans he

end
end OMA.IntervalBundleProof

namespace OMA.IntervalBundleProof
open Set Function Topology Filter OMA.S_mo_323574
universe u
noncomputable section

lemma intervalOrder (e : Interval ≃ₜ Interval) :
    (StrictMono e ∧ e ⊥ = ⊥ ∧ e ⊤ = ⊤) ∨
      (StrictAnti e ∧ e ⊥ = ⊤ ∧ e ⊤ = ⊥) := by
  rcases Continuous.strictMono_of_inj_boundedOrder' e.continuous e.injective with he | he
  · left
    refine ⟨he, ?_, ?_⟩
    · apply le_antisymm _ bot_le
      obtain ⟨x, hx⟩ := e.surjective ⊥
      have hh : e ⊥ ≤ e x := he.monotone bot_le
      rw [hx] at hh
      exact hh
    · apply le_antisymm le_top
      obtain ⟨x, hx⟩ := e.surjective ⊤
      have hh : e x ≤ e ⊤ := he.monotone le_top
      rw [hx] at hh
      exact hh
  · right
    refine ⟨he, ?_, ?_⟩
    · apply le_antisymm le_top
      obtain ⟨x, hx⟩ := e.surjective ⊤
      have hh : e x ≤ e ⊥ := he.antitone bot_le
      rw [hx] at hh
      exact hh
    · apply le_antisymm _ bot_le
      obtain ⟨x, hx⟩ := e.surjective ⊥
      have hh : e ⊤ ≤ e x := he.antitone le_top
      rw [hx] at hh
      exact hh

lemma intervalOrderInterior (e : Interval ≃ₜ Interval) (r : OpenInterval) :
    (0 : ℝ) < (e (intervalInteriorIncl r)).val ∧ (e (intervalInteriorIncl r)).val < 1 := by
  have h₁ : (⊥ : Interval) < intervalInteriorIncl r := r.property.1
  have h₂ : intervalInteriorIncl r < (⊤ : Interval) := r.property.2
  change (⊥ : Interval) < e (intervalInteriorIncl r) ∧ e (intervalInteriorIncl r) < ⊤
  rcases intervalOrder e with ⟨h, hb, ht⟩ | ⟨h, hb, ht⟩
  · exact ⟨hb ▸ h h₁, ht ▸ h h₂⟩
  · exact ⟨ht ▸ h h₂, hb ▸ h h₁⟩

variable {F E : Type u} [TopologicalSpace F] [TopologicalSpace E] {p : E → F}
  (s t : Bundle.Trivialization Interval p) (hst : s.baseSet ⊆ t.baseSet)

def transitionBase (x : interiorBase s) : interiorBase t :=
  ⟨x.val, hst x.property.1, x.property.2⟩

def transitionProduct (z : interiorBase s × OpenInterval) : interiorBase t × OpenInterval :=
  (transitionBase s t hst z.1,
    ⟨(t (interiorProduct s z)).2.val, intervalOrderInterior
      (s.coordChangeHomeomorph t z.1.property.1 (hst z.1.property.1)) z.2⟩)

lemma transitionProduct_continuous : Continuous (transitionProduct s t hst) := by
  apply (continuous_subtype_val.subtype_mk _).comp continuous_fst |>.prodMk
  apply Continuous.subtype_mk
  apply continuous_subtype_val.comp
  exact t.toOpenPartialHomeomorph.continuousOn.snd.comp_continuous
    (interiorProduct_openEmbedding s).continuous fun z => t.mem_source.mpr
      ((interiorProduct_proj s z).symm ▸ hst z.1.property.1)

lemma transitionProduct_comp (z : interiorBase s × OpenInterval) :
    interiorProduct t (transitionProduct s t hst z) = interiorProduct s z := by
  have hs : p (interiorProduct s z) ∈ t.baseSet :=
    (interiorProduct_proj s z).symm ▸ hst z.1.property.1
  have h := t.symm_apply_mk_proj (t.mem_source.mpr hs)
  rw [interiorProduct_proj s z] at h
  exact h

lemma transitionProduct_injective : Injective (transitionProduct s t hst) := by
  intro x y h
  apply (interiorProduct_openEmbedding s).injective
  rw [← transitionProduct_comp s t hst x, ← transitionProduct_comp s t hst y, h]

end
end OMA.IntervalBundleProof

namespace OMA.IntervalBundleProof
open CategoryTheory Category Limits HomologicalComplex Set OMA.S_mo_323574
universe u
noncomputable section

lemma homologyCone_comp {K L K' L' K'' L'' : ZComplex.{u}}
    {f : K ⟶ L} {g : K' ⟶ L'} {h : K'' ⟶ L''}
    (a : Arrow.mk f ⟶ Arrow.mk g) (b : Arrow.mk g ⟶ Arrow.mk h) (n : ℕ) :
    homologyMap (coneMap a) n ≫ homologyMap (coneMap b) n =
      homologyMap (coneMap (a ≫ b)) n := by
  rw [← homologyMap_comp]
  exact congrArg (fun q => homologyMap q n)
    (homotopyCofiber.mapArrowHom_comp _ _ _ _ a b).symm

lemma homologyCone_neg {K L K' L' : ZComplex.{u}} {f : K ⟶ L} {g : K' ⟶ L'}
    (a : Arrow.mk f ⟶ Arrow.mk g) (n : ℕ) :
    homologyMap (coneMap (negativeArrow a)) n = -homologyMap (coneMap a) n := by
  rw [coneMap_neg, homologyMap_neg]

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  {S : Set X} {T : Set Y} {a b c d : OpenInterval}
  (hS : IsClosed S) (hT : IsClosed T) (hab : a ≤ b) (hcd : c ≤ d)
  {f : X → Y} {g : X × OpenInterval → Y × OpenInterval}
  (hf : Continuous f) (hg : Continuous g) (hp : ∀ z, (g z).1 = f z.1)
  (h : MapsTo f Sᶜ Tᶜ)

include hp in
lemma boxDesuspend_natural (n : ℕ)
    (ha : MapsTo g (boxLower S a) (boxLower T c))
    (hb : MapsTo g (boxUpper S b) (boxUpper T d)) (k : MapsTo g (box S a b)ᶜ (box T c d)ᶜ) :
    boxDesuspend n hS hab ≫ pairHomologyMap n hf h =
      pairHomologyMap (n + 1) hg k ≫ boxDesuspend n hT hcd := by
  let C := boxCover hS a b
  let D := boxCover hT c d
  have ha' : MapsTo (pairRestricted hg k) C.left D.left := fun _ hx => ha hx
  have hb' : MapsTo (pairRestricted hg k) C.right D.right := fun _ hx => hb hx
  let N := C.naturalCones D hg k ha' hb'
  have hproj : boxProjection hS hab ≫ pairArrow hf h =
      coneSequenceMap.arrow₁ C.arrow D.arrow (coverSequenceMap (pairRestricted hg k) ha' hb')
        (diagSequenceMap (singularMap (pairWhole hg)) false)
        (coverAmbient_natural (pairRestricted hg k) (pairWhole hg) rfl ha' hb') ≫ boxProjection hT hcd := by
    apply Arrow.hom_ext
    · change singularMap _ ≫ singularMap _ = singularMap _ ≫ singularMap _
      rw [singularMap_comp, singularMap_comp]
      congr 1
      ext z
      exact (hp z.val.val).symm
    · change singularMap _ ≫ singularMap _ = singularMap _ ≫ singularMap _
      rw [singularMap_comp, singularMap_comp]
      congr 1
      ext z
      exact (hp z).symm
  let A := boxProjection hS hab
  let B := boxProjection hT hcd
  let m := pairArrow hf h
  let r := coneSequenceMap.arrow₁ C.arrow D.arrow (coverSequenceMap (pairRestricted hg k) ha' hb')
    (diagSequenceMap (singularMap (pairWhole hg)) false)
    (coverAmbient_natural (pairRestricted hg k) (pairWhole hg) rfl ha' hb')
  have hh : homologyMap (coneMap A) n ≫ homologyMap (coneMap m) n =
      homologyMap (coneMap r) n ≫ homologyMap (coneMap B) n :=
    (homologyCone_comp A m n).trans <| (congrArg (fun q => homologyMap (coneMap q) n) hproj).trans
      (homologyCone_comp r B n).symm
  change homologyMap (coneMap (boxProjection hS hab)) n ≫ pairHomologyMap n hf h =
    homologyMap N.τ₁ n ≫ homologyMap (coneMap (boxProjection hT hcd)) n at hh
  unfold boxDesuspend
  erw [Category.assoc, hh, ← Category.assoc, C.boundary_natural D hg k ha' hb', Category.assoc]

-- The ordered complement cover contributes one minus sign when its members are exchanged.
private lemma reverse_boundary {A B C D P Q R : ModuleCat.{u} ℤ}
    (δ : A ⟶ B) (δ' : A ⟶ C) (δ'' : D ⟶ P)
    (l : B ⟶ C) (l' : C ⟶ P) (j : A ⟶ D)
    (a : B ⟶ R) (b : P ⟶ Q) (m : R ⟶ Q)
    (hs : δ ≫ l = δ') (hn : δ' ≫ l' = j ≫ δ'')
    (hm : l ≫ (l' ≫ b) = -(a ≫ m)) :
    (δ ≫ a) ≫ m = -(j ≫ (δ'' ≫ b)) := by
  calc
    _ = -(δ ≫ (l ≫ (l' ≫ b))) := by rw [Category.assoc, hm, Preadditive.comp_neg, neg_neg]
    _ = _ := by rw [← Category.assoc δ, hs, ← Category.assoc δ', hn, Category.assoc]

variable (k : MapsTo g (box S a b)ᶜ (box T c d)ᶜ)
  (ha : MapsTo g (boxLower S a) (boxUpper T d))
  (hb : MapsTo g (boxUpper S b) (boxLower T c))

include hb in
lemma boxReverseLeft : MapsTo (pairRestricted hg k)
    (boxCover hS a b).swap.left (boxCover hT c d).left := fun _ hx => hb hx

include ha in
lemma boxReverseRight : MapsTo (pairRestricted hg k)
    (boxCover hS a b).swap.right (boxCover hT c d).right := fun _ hx => ha hx

def PairCover.swapFirstArrow {W : Type u} [TopologicalSpace W] {U : Set W}
    (C : PairCover U) : Arrow.mk C.arrow.τ₁ ⟶ Arrow.mk C.swap.arrow.τ₁ :=
  coneSequenceMap.arrow₁ C.arrow C.swap.arrow (coverSequenceSwap (TopCat.of ↥Uᶜ) C.left C.right)
    (diagSequenceMap (singularMap (𝟙 (TopCat.of W))) true) (coverAmbient_swap (subspaceInclusion (TopCat.of W) Uᶜ) C.left C.right)

def boxReverseArrow : Arrow.mk (boxCover hS a b).swap.arrow.τ₁ ⟶ Arrow.mk (boxCover hT c d).arrow.τ₁ :=
  let C := boxCover hS a b
  let D := boxCover hT c d
  let ha' := boxReverseLeft hS hT hg k hb
  let hb' := boxReverseRight hS hT hg k ha
  coneSequenceMap.arrow₁ C.swap.arrow D.arrow (coverSequenceMap (pairRestricted hg k) ha' hb')
    (diagSequenceMap (singularMap (pairWhole hg)) false)
    (coverAmbient_natural (pairRestricted hg k) (pairWhole hg) rfl ha' hb')

set_option maxHeartbeats 700000 in
include hp in
lemma boxReverseArrow_projection :
    (boxCover hS a b).swapFirstArrow ≫ boxReverseArrow hS hT hg k ha hb ≫ boxProjection hT hcd =
      negativeArrow (boxProjection hS hab ≫ pairArrow hf h) := by
  apply Arrow.hom_ext
  · change (-singularMap _) ≫ (singularMap _ ≫ singularMap _) = -(singularMap _ ≫ singularMap _)
    rw [Preadditive.neg_comp]
    erw [singularMap_comp, singularMap_comp, singularMap_comp]
    congr 2
    ext z
    exact hp z.val.val
  · change (-singularMap (𝟙 _)) ≫ (singularMap _ ≫ singularMap _) =
      -(singularMap _ ≫ singularMap _)
    rw [Preadditive.neg_comp, show singularMap (𝟙 _) = 𝟙 _ from CategoryTheory.Functor.map_id _ _, id_comp]
    erw [singularMap_comp, singularMap_comp]
    congr 2
    ext z
    exact hp z

set_option maxHeartbeats 700000 in
include hp in
lemma boxReverseArrow_homology (n : ℕ) :
    homologyMap (coneMap ((boxCover hS a b).swapFirstArrow)) n ≫
      (homologyMap (coneMap (boxReverseArrow hS hT hg k ha hb)) n ≫
        homologyMap (coneMap (boxProjection hT hcd)) n) =
      -(homologyMap (coneMap (boxProjection hS hab)) n ≫ pairHomologyMap n hf h) := by
  let q := (boxCover hS a b).swapFirstArrow
  let r := boxReverseArrow hS hT hg k ha hb
  let A := boxProjection hS hab
  let B := boxProjection hT hcd
  let m := pairArrow hf h
  have hp' : q ≫ (r ≫ B) = negativeArrow (A ≫ m) :=
    boxReverseArrow_projection hS hT hab hcd hf hg hp h k ha hb
  change homologyMap (coneMap q) n ≫ (homologyMap (coneMap r) n ≫ homologyMap (coneMap B) n) =
    -(homologyMap (coneMap A) n ≫ homologyMap (coneMap m) n)
  calc
    _ = homologyMap (coneMap (q ≫ (r ≫ B))) n := by
      rw [homologyCone_comp r B n, homologyCone_comp q (r ≫ B) n]
    _ = homologyMap (coneMap (negativeArrow (A ≫ m))) n :=
      congrArg (fun w => homologyMap (coneMap w) n) hp'
    _ = _ := (homologyCone_neg (A ≫ m) n).trans
      (congrArg Neg.neg (homologyCone_comp A m n).symm)

set_option maxHeartbeats 700000 in
include hp in
lemma boxDesuspend_reverse (n : ℕ) (ha : MapsTo g (boxLower S a) (boxUpper T d))
    (hb : MapsTo g (boxUpper S b) (boxLower T c)) (k : MapsTo g (box S a b)ᶜ (box T c d)ᶜ) :
    boxDesuspend n hS hab ≫ pairHomologyMap n hf h =
      -(pairHomologyMap (n + 1) hg k ≫ boxDesuspend n hT hcd) := by
  let C := boxCover hS a b
  let D := boxCover hT c d
  let ha' := boxReverseLeft hS hT hg k hb
  let hb' := boxReverseRight hS hT hg k ha
  let N := C.swap.naturalCones D hg k ha' hb'
  have hm := boxReverseArrow_homology hS hT hab hcd hf hg hp h k ha hb n
  exact reverse_boundary (C.boundary n) (C.swap.boundary n) (D.boundary n)
    (homologyMap C.swapCones.τ₁ n) (homologyMap N.τ₁ n)
    (pairHomologyMap (n + 1) hg k) (homologyMap (coneMap (boxProjection hS hab)) n)
    (homologyMap (coneMap (boxProjection hT hcd)) n) (pairHomologyMap n hf h)
    (C.boundary_swap n) (C.swap.boundary_natural D hg k ha' hb' n) hm

include hp in
lemma boxSuspension_natural (n : ℕ)
    (ha : MapsTo g (boxLower S a) (boxLower T c))
    (hb : MapsTo g (boxUpper S b) (boxUpper T d)) (k : MapsTo g (box S a b)ᶜ (box T c d)ᶜ) :
    (boxSuspension n hS hab).hom ≫ pairHomologyMap (n + 1) hg k =
      pairHomologyMap n hf h ≫ (boxSuspension n hT hcd).hom := by
  let A := boxSuspension n hS hab
  let B := boxSuspension n hT hcd
  let m : relativeHomology n S ⟶ relativeHomology n T := pairHomologyMap n hf h
  let q : relativeHomology (n + 1) (box S a b) ⟶ relativeHomology (n + 1) (box T c d) :=
    pairHomologyMap (n + 1) hg k
  change A.hom ≫ q = m ≫ B.hom
  apply (cancel_epi A.inv).mp
  apply (cancel_mono B.inv).mp
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id, comp_id]
  exact (boxDesuspend_natural hS hT hab hcd hf hg hp h n ha hb k).symm

include hp in
lemma boxSuspension_reverse (n : ℕ)
    (ha : MapsTo g (boxLower S a) (boxUpper T d))
    (hb : MapsTo g (boxUpper S b) (boxLower T c)) (k : MapsTo g (box S a b)ᶜ (box T c d)ᶜ) :
    (boxSuspension n hS hab).hom ≫ pairHomologyMap (n + 1) hg k =
      -(pairHomologyMap n hf h ≫ (boxSuspension n hT hcd).hom) := by
  let A := boxSuspension n hS hab
  let B := boxSuspension n hT hcd
  let m : relativeHomology n S ⟶ relativeHomology n T := pairHomologyMap n hf h
  let q : relativeHomology (n + 1) (box S a b) ⟶ relativeHomology (n + 1) (box T c d) :=
    pairHomologyMap (n + 1) hg k
  change A.hom ≫ q = -(m ≫ B.hom)
  apply (cancel_epi A.inv).mp
  apply (cancel_mono B.inv).mp
  simp only [Preadditive.neg_comp, Preadditive.comp_neg, Category.assoc, Iso.inv_hom_id_assoc,
    Iso.hom_inv_id, comp_id]
  have hh : A.inv ≫ m = -(q ≫ B.inv) :=
    boxDesuspend_reverse hS hT hab hcd hf hg hp h n ha hb k
  exact (neg_eq_iff_eq_neg.mp hh.symm)

end
end OMA.IntervalBundleProof

namespace OMA.IntervalBundleProof
open CategoryTheory Category Limits HomologicalComplex Set OMA.S_mo_323574 Topology Filter
universe u
noncomputable section

-- Coherence on closed neighborhoods allows the base class to suspend over a closed box.
structure CoherentOrientation (n : ℕ) (X : Type u) [TopologicalSpace X] where
  value : ∀ x : X, relativeHomology n ({x} : Set X)
  generates : ∀ x, Function.Bijective (fun k : ℤ => k • value x)
  coherence : ∀ x : X, ∃ S : Set X, S ∈ 𝓝 x ∧ IsClosed S ∧ ∃ c : relativeHomology n S,
    ∀ y (hy : y ∈ S), restrictHomology n (singleton_subset_iff.mpr hy) c = value y

lemma moduleHom_smul {A B : ModuleCat.{u} ℤ} (f : A ⟶ B) (k : ℤ) (x : A) :
    f (k • x) = k • f x := map_zsmul f.hom.toAddMonoidHom k x

lemma moduleHom_smul_sub {A B : ModuleCat.{u} ℤ} (f : A ⟶ B) (k : ℤ) (x y : A) :
    f (k • x - y) = k • f x - f y := by
  change f.hom (k • x - y) = k • f.hom x - f.hom y
  rw [f.hom.map_sub]
  exact congrArg (· - f.hom y) (map_zsmul f.hom.toAddMonoidHom k x)

lemma moduleHom_zero {A B : ModuleCat.{u} ℤ} (f : A ⟶ B) : f 0 = 0 := f.hom.map_zero

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

def pullOrientation [LocallyCompactSpace X] [T2Space X] [T2Space Y]
    (n : ℕ) {f : X → Y} (hf : IsOpenEmbedding f)
    (ori : ∀ y : manifoldInterior n Y, relativeHomology n ({y.val} : Set Y))
    (hgen : ∀ y, Function.Bijective (fun k : ℤ => k • ori y))
    (hori : ∀ y : manifoldInterior n Y, ∃ U : Set Y, IsOpen U ∧ y.val ∈ U ∧
      U ⊆ manifoldInterior n Y ∧ ∃ c : relativeHomology n U,
        ∀ (z : manifoldInterior n Y) (hz : z.val ∈ U),
          restrictHomology n (singleton_subset_iff.mpr hz) c = ori z)
    (hinter : ∀ x, f x ∈ manifoldInterior n Y) : CoherentOrientation n X := by
  let m (x : X) := pointMap n hf.continuous hf.injective x
  letI (x : X) : IsIso (m x) := pointMap_isIso n hf x
  let e (x : X) := asIso (m x)
  refine ⟨fun x => (e x).inv (ori ⟨f x, hinter x⟩), ?_, ?_⟩
  · intro x
    have hb := ((ModuleCat.epi_iff_surjective (e x).inv).mp inferInstance)
    have hi := ((ModuleCat.mono_iff_injective (e x).inv).mp inferInstance)
    have h := Function.Bijective.comp ⟨hi,hb⟩ (hgen ⟨f x, hinter x⟩)
    have heq : (fun k : ℤ => k • (e x).inv (ori ⟨f x, hinter x⟩)) =
        (fun k : ℤ => (e x).inv (k • ori ⟨f x, hinter x⟩)) := by
      funext k
      exact (moduleHom_smul (e x).inv k (ori ⟨f x, hinter x⟩)).symm
    rw [heq]
    exact h
  · intro x
    obtain ⟨S, hS, hSn, c, hc⟩ := germPull n hf ori hori hinter x
    refine ⟨S, hSn, hS.isClosed, c, ?_⟩
    intro y hy
    exact ((ModuleCat.mono_iff_injective (m y)).mp inferInstance) ((hc y hy).trans
      (congr($((e y).inv_hom_id) (ori ⟨f y, hinter y⟩))).symm)

lemma pullOrientation_apply [LocallyCompactSpace X] [T2Space X] [T2Space Y]
    (n : ℕ) {f : X → Y} (hf : IsOpenEmbedding f) (ori) (hgen) (hori) (hinter) (x : X) :
    pointMap n hf.continuous hf.injective x
      ((pullOrientation n hf ori hgen hori hinter).value x) = ori ⟨f x, hinter x⟩ := by
  letI := pointMap_isIso n hf x
  exact congr($(Iso.inv_hom_id (asIso (pointMap n hf.continuous hf.injective x))) _)

lemma boxPointEq (z : X × OpenInterval) :
    box ({z.1} : Set X) z.2 z.2 = {z} := by
  ext w
  change (w.1 ∈ ({z.1} : Set X) ∧ w.2 ∈ Icc z.2 z.2) ↔ w ∈ ({z} : Set (X × OpenInterval))
  simp [Prod.ext_iff]

lemma restrictHomology_isIso_of_eq (n : ℕ) {S T : Set X} (h : S = T) (k : T ⊆ S) :
    IsIso (restrictHomology n k) := by
  subst T
  rw [restrictHomology_id]
  infer_instance

def suspensionPoint [T2Space X] (n : ℕ) (z : X × OpenInterval) :
    relativeHomology n ({z.1} : Set X) ≅ relativeHomology (n + 1) ({z} : Set (X × OpenInterval)) :=
  (boxSuspension n isClosed_singleton le_rfl).trans
    (@asIso _ _ _ _ (restrictHomology (n + 1) (boxPointEq z).ge)
      (restrictHomology_isIso_of_eq _ (boxPointEq z) _))

set_option maxHeartbeats 600000 in
lemma suspensionPoint_restrict [T2Space X] {S : Set X} (hS : IsClosed S)
    {a b : OpenInterval} (hab : a ≤ b) (z : X × OpenInterval)
    (hz : z ∈ box S a b) (n : ℕ) :
    (boxSuspension n hS hab).hom ≫ restrictHomology (n + 1) (singleton_subset_iff.mpr hz) =
      restrictHomology n (singleton_subset_iff.mpr hz.1) ≫ (suspensionPoint n z).hom := by
  have hsub : box ({z.1} : Set X) z.2 z.2 ⊆ box S a b :=
    (boxPointEq z).le.trans (singleton_subset_iff.mpr hz)
  have ha : MapsTo id (boxLower S a) (boxLower ({z.1} : Set X) z.2) := by
    intro p hp
    exact hp.imp (fun h' hp' => h' (hp' ▸ hz.1)) (fun h' => h'.trans_le hz.2.1)
  have hb : MapsTo id (boxUpper S b) (boxUpper ({z.1} : Set X) z.2) := by
    intro p hp
    exact hp.imp (fun h' hp' => h' (hp' ▸ hz.1)) (fun h' => hz.2.2.trans_lt h')
  have hc := boxSuspension_natural hS (isClosed_singleton (x := z.1)) hab le_rfl
      continuous_id continuous_id (fun _ => rfl)
      (fun _ hx ht => hx (singleton_subset_iff.mpr hz.1 ht)) n ha hb
      (fun _ hx ht => hx (hsub ht))
  rw [pairHomologyMap_restrict n (singleton_subset_iff.mpr hz.1),
    pairHomologyMap_restrict (n + 1) hsub] at hc
  let Q := box ({z.1} : Set X) z.2 z.2
  let q : relativeHomology (n + 1) (box S a b) ⟶ relativeHomology (n + 1) Q :=
    restrictHomology (n + 1) hsub
  let m : relativeHomology (n + 1) Q ⟶ relativeHomology (n + 1) ({z} : Set (X × OpenInterval)) :=
    restrictHomology (n + 1) (boxPointEq z).ge
  let A : relativeHomology n S ⟶ relativeHomology (n + 1) (box S a b) :=
    (boxSuspension n hS hab).hom
  let B : relativeHomology n ({z.1} : Set X) ⟶ relativeHomology (n + 1) Q :=
    (boxSuspension n isClosed_singleton le_rfl).hom
  let r : relativeHomology n S ⟶ relativeHomology n ({z.1} : Set X) :=
    restrictHomology n (singleton_subset_iff.mpr hz.1)
  have hr : q ≫ m = restrictHomology (n + 1) (singleton_subset_iff.mpr hz) :=
    restrictHomology_comp (n + 1) hsub (boxPointEq z).ge
  change A ≫ q = r ≫ B at hc
  change A ≫ restrictHomology (n + 1) (singleton_subset_iff.mpr hz) = r ≫ (B ≫ m)
  rw [← hr, ← Category.assoc, hc, Category.assoc]

def suspendOrientation [T2Space X] {n : ℕ} (o : CoherentOrientation n X) :
    CoherentOrientation (n + 1) (X × OpenInterval) where
  value z := (suspensionPoint n z).hom (o.value z.1)
  generates z := by
    have hf := (ModuleCat.mono_iff_injective (suspensionPoint n z).hom).mp inferInstance
    have hg := (ModuleCat.epi_iff_surjective (suspensionPoint n z).hom).mp inferInstance
    have h := Function.Bijective.comp ⟨hf,hg⟩ (o.generates z.1)
    have heq : (fun k : ℤ => k • (suspensionPoint n z).hom (o.value z.1)) =
        (fun k : ℤ => (suspensionPoint n z).hom (k • o.value z.1)) := by
      funext k
      exact (moduleHom_smul (suspensionPoint n z).hom k (o.value z.1)).symm
    rw [heq]
    exact h
  coherence z := by
    obtain ⟨S, hS, hSc, c, hc⟩ := o.coherence z.1
    obtain ⟨a, ha⟩ : ∃ a : OpenInterval, a < z.2 := by
      refine ⟨⟨(z.2 : ℝ) / 2, ?_⟩, ?_⟩
      · constructor <;> linarith [z.2.property.1,z.2.property.2]
      · change (z.2 : ℝ) / 2 < (z.2 : ℝ)
        linarith [z.2.property.1]
    obtain ⟨b, hb⟩ : ∃ b : OpenInterval, z.2 < b := by
      refine ⟨⟨(1 + (z.2 : ℝ))/2, ?_⟩, ?_⟩
      · constructor <;> linarith [z.2.property.1,z.2.property.2]
      · change (z.2 : ℝ) < (1 + (z.2 : ℝ))/2
        linarith [z.2.property.2]
    have hN : box S a b ∈ 𝓝 z := by
      rw [nhds_prod_eq]
      exact Filter.prod_mem_prod hS (Icc_mem_nhds ha hb)
    refine ⟨box S a b, hN, hSc.prod isClosed_Icc,
      (boxSuspension n hSc (ha.le.trans hb.le)).hom c, ?_⟩
    intro w hw
    exact (congr($(suspensionPoint_restrict hSc (ha.le.trans hb.le) w hw n) c)).trans
      (congrArg (suspensionPoint n w).hom (hc w.1 hw.1))

def orientationSign {n : ℕ} (o q : CoherentOrientation n X) (x : X) : ℤ :=
  Classical.choose ((o.generates x).2 (q.value x))

lemma orientationSign_spec {n : ℕ} (o q : CoherentOrientation n X) (x : X) :
    orientationSign o q x • o.value x = q.value x :=
  Classical.choose_spec ((o.generates x).2 (q.value x))

lemma orientationSign_values {n : ℕ} (o q : CoherentOrientation n X) (x : X) :
    orientationSign o q x = 1 ∨ orientationSign o q x = -1 := by
  apply Int.eq_one_or_neg_one_of_mul_eq_one (v := orientationSign q o x)
  apply (q.generates x).1
  change (orientationSign o q x * orientationSign q o x) • q.value x = 1 • q.value x
  rw [mul_smul, orientationSign_spec q o, orientationSign_spec o q, one_smul]

lemma restrictHomology_comp_apply (n : ℕ) {S T U : Set X} (h : T ⊆ S)
    (k : U ⊆ T) (c : relativeHomology n S) :
    restrictHomology n k (restrictHomology n h c) =
      restrictHomology n (k.trans h) c :=
  congr($(restrictHomology_comp n h k) c)

lemma restrictHomology_smul_sub (n : ℕ) {S T : Set X} (h : T ⊆ S) (k : ℤ)
    (c d : relativeHomology n S) :
    restrictHomology n h (k • c - d) =
      k • restrictHomology n h c - restrictHomology n h d :=
  moduleHom_smul_sub (restrictHomology n h) k c d

lemma restrictHomology_apply_zero (n : ℕ) {S T : Set X} (h : T ⊆ S) :
    restrictHomology n h 0 = 0 :=
  moduleHom_zero (restrictHomology n h)

set_option maxHeartbeats 500000 in
lemma orientationSign_locallyConstant [T2Space X] {n : ℕ} (o q : CoherentOrientation n X) :
    IsLocallyConstant (orientationSign o q) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  obtain ⟨S, hSn, _, c, hc⟩ := o.coherence x
  obtain ⟨T, hTn, _, d, hd⟩ := q.coherence x
  let U := S ∩ T
  let a : relativeHomology n U := restrictHomology n (inter_subset_left : U ⊆ S) c
  let b : relativeHomology n U := restrictHomology n (inter_subset_right : U ⊆ T) d
  have hu : U ∈ 𝓝 x := inter_mem hSn hTn
  let k := orientationSign o q x
  let w : relativeHomology n U := k • a - b
  have hvalue (y : X) (hy : y ∈ U) :
      restrictHomology n (singleton_subset_iff.mpr hy) w = k • o.value y - q.value y :=
    (restrictHomology_smul_sub n (singleton_subset_iff.mpr hy) k a b).trans
      (congrArg₂ (fun i j => k • i - j)
        ((restrictHomology_comp_apply n inter_subset_left (singleton_subset_iff.mpr hy) c).trans (hc y hy.1))
        ((restrictHomology_comp_apply n inter_subset_right (singleton_subset_iff.mpr hy) d).trans (hd y hy.2)))
  have hzero : restrictHomology n (singleton_subset_iff.mpr (mem_of_mem_nhds hu)) w = 0 :=
    (hvalue x (mem_of_mem_nhds hu)).trans (sub_eq_zero.mpr (orientationSign_spec o q x))
  obtain ⟨V, hV, hxV, hW⟩ := restriction_zero_near n x (mem_of_mem_nhds hu) w hzero
  filter_upwards [inter_mem hu (hV.mem_nhds hxV)] with y hy
  let r : ({y} : Set X) ⊆ U ∩ V := singleton_subset_iff.mpr hy
  have hz := (restrictHomology_comp_apply n inter_subset_left r w).symm.trans
    ((congrArg (fun z : relativeHomology n (U ∩ V) => restrictHomology n r z) hW).trans
      (restrictHomology_apply_zero n r))
  have he := sub_eq_zero.mp ((hvalue y hy.1).symm.trans hz)
  exact (o.generates y).1 ((orientationSign_spec o q y).trans he.symm)

end
end OMA.IntervalBundleProof

namespace OMA.IntervalBundleProof
open CategoryTheory Category Limits HomologicalComplex Set OMA.S_mo_323574 Topology Filter
universe u
noncomputable section

variable {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

lemma suspensionPoint_map [T2Space X] [T2Space Y] (n : ℕ)
    {f : X → Y} {v : X × OpenInterval → OpenInterval}
    (hf : Continuous f) (hfi : Function.Injective f) (hv : Continuous v)
    (hgi : Function.Injective (fun z : X × OpenInterval => (f z.1, v z))) (z : X × OpenInterval) (rev : Bool)
    (horder : if rev then StrictAnti (fun r => v (z.1, r))
      else StrictMono (fun r => v (z.1, r))) :
    (suspensionPoint n z).hom ≫ pointMap (n + 1) ((hf.comp continuous_fst).prodMk hv) hgi z =
      if rev then -(pointMap n hf hfi z.1 ≫ (suspensionPoint n (f z.1, v z)).hom)
      else pointMap n hf hfi z.1 ≫ (suspensionPoint n (f z.1, v z)).hom := by
  let g (w : X × OpenInterval) := (f w.1, v w)
  let w := g z
  have hg : Continuous g := (hf.comp continuous_fst).prodMk hv
  have k : MapsTo f ({z.1}ᶜ : Set X) ({f z.1}ᶜ : Set Y) := fun _ ha hb => ha (hfi hb)
  have l : MapsTo g (box {z.1} z.2 z.2)ᶜ (box {w.1} w.2 w.2)ᶜ := by
    rw [boxPointEq z, boxPointEq w]
    exact fun _ ha hb => ha (hgi hb)
  have hR := pairHomologyMap_restrict_natural (n + 1) hg (boxPointEq z).ge (boxPointEq w).ge l
    (fun _ ha hb => ha (hgi hb))
  change pairHomologyMap (n + 1) hg l ≫ restrictHomology (n + 1) (boxPointEq w).ge =
    restrictHomology (n + 1) (boxPointEq z).ge ≫ pointMap (n + 1) hg hgi z at hR
  have h₁ {y : X × OpenInterval} (hy : y.1 ∉ ({z.1} : Set X)) :
      (g y).1 ∉ ({w.1} : Set Y) := k hy
  have hs : ∀ (y : X × OpenInterval), y.1 ∈ ({z.1} : Set X) → y = (z.1, y.2) :=
    fun y hy => Prod.ext hy rfl
  let A : relativeHomology n ({z.1} : Set X) ⟶ relativeHomology (n + 1) (box {z.1} z.2 z.2) :=
    (boxSuspension n isClosed_singleton le_rfl).hom
  let B : relativeHomology n ({w.1} : Set Y) ⟶ relativeHomology (n + 1) (box {w.1} w.2 w.2) :=
    (boxSuspension n isClosed_singleton le_rfl).hom
  let r : relativeHomology n ({z.1} : Set X) ⟶ relativeHomology n {w.1} := pointMap n hf hfi z.1
  let k' : relativeHomology (n + 1) (box ({z.1} : Set X) z.2 z.2) ⟶
      relativeHomology (n + 1) (box ({w.1} : Set Y) w.2 w.2) := pairHomologyMap (n + 1) hg l
  let l' : relativeHomology (n + 1) (box ({z.1} : Set X) z.2 z.2) ⟶
      relativeHomology (n + 1) ({z} : Set (X × OpenInterval)) :=
    restrictHomology (n + 1) (boxPointEq z).ge
  let r' : relativeHomology (n + 1) (box ({w.1} : Set Y) w.2 w.2) ⟶
      relativeHomology (n + 1) ({w} : Set (Y × OpenInterval)) :=
    restrictHomology (n + 1) (boxPointEq w).ge
  let m : relativeHomology (n + 1) ({z} : Set (X × OpenInterval)) ⟶ relativeHomology (n + 1) {w} :=
    pointMap (n + 1) hg hgi z
  change k' ≫ r' = l' ≫ m at hR
  change (A ≫ l') ≫ m = if rev then -(r ≫ (B ≫ r')) else r ≫ (B ≫ r')
  rw [Category.assoc, ← hR, ← Category.assoc]
  cases rev
  · have hm : StrictMono (fun r => v (z.1, r)) := horder
    have ha : MapsTo g (boxLower {z.1} z.2) (boxLower {w.1} w.2) := by
      intro y hy
      by_cases hh : y.1 ∈ ({z.1} : Set X)
      · have hy' := hm (hy.resolve_left (not_not_intro hh))
        exact Or.inr (show v y < v z from (hs y hh).symm ▸ hy')
      · exact Or.inl (h₁ hh)
    have hb : MapsTo g (boxUpper {z.1} z.2) (boxUpper {w.1} w.2) := by
      intro y hy
      by_cases hh : y.1 ∈ ({z.1} : Set X)
      · have hy' := hm (hy.resolve_left (not_not_intro hh))
        exact Or.inr (show v z < v y from (hs y hh).symm ▸ hy')
      · exact Or.inl (h₁ hh)
    have hn := boxSuspension_natural isClosed_singleton isClosed_singleton le_rfl le_rfl
      hf hg (fun _ => rfl) k n ha hb l
    change A ≫ k' = r ≫ B at hn
    rw [hn, Category.assoc]
    rfl
  · have hm : StrictAnti (fun r => v (z.1, r)) := horder
    have ha : MapsTo g (boxLower {z.1} z.2) (boxUpper {w.1} w.2) := by
      intro y hy
      by_cases hh : y.1 ∈ ({z.1} : Set X)
      · have hy' := hm (hy.resolve_left (not_not_intro hh))
        exact Or.inr (show v z < v y from (hs y hh).symm ▸ hy')
      · exact Or.inl (h₁ hh)
    have hb : MapsTo g (boxUpper {z.1} z.2) (boxLower {w.1} w.2) := by
      intro y hy
      by_cases hh : y.1 ∈ ({z.1} : Set X)
      · have hy' := hm (hy.resolve_left (not_not_intro hh))
        exact Or.inr (show v y < v z from (hs y hh).symm ▸ hy')
      · exact Or.inl (h₁ hh)
    have hn := boxSuspension_reverse isClosed_singleton isClosed_singleton le_rfl le_rfl
      hf hg (fun _ => rfl) k n ha hb l
    change A ≫ k' = -(r ≫ B) at hn
    rw [hn, Preadditive.neg_comp, Category.assoc]
    rfl

lemma pullOrientation_map [LocallyCompactSpace X] [LocallyCompactSpace Y]
    [T2Space X] [T2Space Y] [T2Space Z]
    (n : ℕ) {f : X → Y} (hf : Continuous f) (hi : Function.Injective f)
    {a : X → Z} {b : Y → Z} (ha : IsOpenEmbedding a) (hb : IsOpenEmbedding b)
    (h : b ∘ f = a) (ori) (hgen) (hori) (hma) (hmb) (x : X) :
    pointMap n hf hi x ((pullOrientation n ha ori hgen hori hma).value x) =
      (pullOrientation n hb ori hgen hori hmb).value (f x) := by
  subst a
  have hm := pointMap_isIso n hb (f x)
  apply (ModuleCat.mono_iff_injective (pointMap n hb.continuous hb.injective (f x))).mp inferInstance
  have hc := congr($(pointMap_comp n hf hb.continuous hi hb.injective x)
    ((pullOrientation n ha ori hgen hori hma).value x))
  change _ = pointMap n hb.continuous hb.injective (f x)
    (pointMap n hf hi x ((pullOrientation n ha ori hgen hori hma).value x)) at hc
  rw [← hc]
  exact (pullOrientation_apply n ha ori hgen hori hma x).trans
    (pullOrientation_apply n hb ori hgen hori hmb (f x)).symm

lemma orientationSign_transport [T2Space X] [T2Space Y] {n : ℕ}
    (a : CoherentOrientation n X) (b : CoherentOrientation n Y)
    (c : CoherentOrientation (n + 1) (X × OpenInterval))
    (d : CoherentOrientation (n + 1) (Y × OpenInterval))
    {f : X → Y} {v : X × OpenInterval → OpenInterval}
    (hf : Continuous f) (hfi : Function.Injective f) (hv : Continuous v)
    (hgi : Function.Injective (fun z : X × OpenInterval => (f z.1, v z))) (z : X × OpenInterval) (rev : Bool)
    (horder : if rev then StrictAnti (fun r => v (z.1, r))
      else StrictMono (fun r => v (z.1, r)))
    (ha : pointMap n hf hfi z.1 (a.value z.1) = b.value (f z.1))
    (hc : pointMap (n + 1) ((hf.comp continuous_fst).prodMk hv) hgi z (c.value z) =
      d.value (f z.1, v z)) :
    orientationSign (suspendOrientation b) d (f z.1, v z) =
      if rev then -orientationSign (suspendOrientation a) c z
      else orientationSign (suspendOrientation a) c z := by
  let e := orientationSign (suspendOrientation a) c z
  let w : Y × OpenInterval := (f z.1, v z)
  let q : relativeHomology (n + 1) ({z} : Set (X × OpenInterval)) ⟶
      relativeHomology (n + 1) ({w} : Set (Y × OpenInterval)) :=
    pointMap (n + 1) ((hf.comp continuous_fst).prodMk hv) hgi z
  let l := (suspensionPoint n z).hom
  let r := (suspensionPoint n w).hom
  change q (c.value z) = d.value w at hc
  have hq : e • q (l (a.value z.1)) = d.value w :=
    (map_zsmul q.hom.toAddMonoidHom e (l (a.value z.1))).symm.trans
      ((congrArg (fun x => q x) (orientationSign_spec (suspendOrientation a) c z)).trans hc)
  have hs := congr($(suspensionPoint_map n hf hfi hv hgi z rev horder) (a.value z.1))
  apply ((suspendOrientation b).generates w).1
  change orientationSign (suspendOrientation b) d w • (suspendOrientation b).value w =
    (if rev then -e else e) • (suspendOrientation b).value w
  rw [orientationSign_spec]
  change d.value w = (if rev then -e else e) • r (b.value (f z.1))
  cases rev
  · change q (l (a.value z.1)) = r (pointMap n hf hfi z.1 (a.value z.1)) at hs
    rw [hs, ha] at hq
    exact hq.symm
  · change q (l (a.value z.1)) = -(r (pointMap n hf hfi z.1 (a.value z.1))) at hs
    rw [hs, ha, zsmul_neg, ← neg_zsmul] at hq
    exact hq.symm

end
end OMA.IntervalBundleProof

namespace OMA.IntervalBundleProof

open Set Function Topology Filter OMA.S_mo_323574
universe u
noncomputable section

variable {F E : Type u} [TopologicalSpace F] [TopologicalSpace E]
  [LocallyCompactSpace F] [T2Space F] [T2Space E] {p : E → F}
  (hF : IsOrientable 2 F) (hE : IsOrientable 3 E) (t : Bundle.Trivialization Interval p)

local instance interiorBase_locallyCompact : LocallyCompactSpace ↥(interiorBase t) :=
  (interiorBase_open t).locallyCompactSpace

local instance openInterval_locallyCompact : LocallyCompactSpace OpenInterval :=
  isOpen_Ioo.locallyCompactSpace

def chartBaseOrientation : CoherentOrientation 2 ↥(interiorBase t) :=
  pullOrientation 2 (interiorBase_open t).isOpenEmbedding_subtypeVal
    hF.choose hF.choose_spec.1 hF.choose_spec.2 (fun x => x.property.2)

def chartTotalOrientation : CoherentOrientation 3 (↥(interiorBase t) × OpenInterval) :=
  pullOrientation 3 (interiorProduct_openEmbedding t)
    hE.choose hE.choose_spec.1 hE.choose_spec.2 (interiorProduct_mem t)

def chartSign : interiorBase t × OpenInterval → ℤ :=
  orientationSign (suspendOrientation (chartBaseOrientation hF t)) (chartTotalOrientation hE t)

lemma chartSign_locallyConstant : IsLocallyConstant (chartSign hF hE t) :=
  orientationSign_locallyConstant _ _

def middleInterval : OpenInterval := ⟨1 / 2, by constructor <;> norm_num⟩

def chartEndpointCoord (x : interiorBase t) : Interval := by
  classical
  exact if chartSign hF hE t (x, middleInterval) = 1 then ⊥ else ⊤

lemma chartEndpointCoord_continuous : Continuous (chartEndpointCoord hF hE t) := by
  classical
  exact (((chartSign_locallyConstant hF hE t).comp_continuous
    (continuous_id.prodMk continuous_const)).comp (fun k : ℤ =>
      if k = 1 then (⊥ : Interval) else ⊤)).continuous

def chartEndpoint (x : interiorBase t) : E :=
  t.toOpenPartialHomeomorph.symm (x.val, chartEndpointCoord hF hE t x)

lemma chartEndpoint_continuous : Continuous (chartEndpoint hF hE t) :=
  t.toOpenPartialHomeomorph.continuousOn_symm.comp_continuous
    (continuous_subtype_val.prodMk (chartEndpointCoord_continuous hF hE t))
    (fun x => t.mem_target.mpr x.property.1)

lemma chartEndpoint_proj (x : interiorBase t) : p (chartEndpoint hF hE t x) = x.val :=
  t.proj_symm_apply' x.property.1

lemma chartSign_fiber (x : interiorBase t) (r : OpenInterval) :
    chartSign hF hE t (x, r) = chartSign hF hE t (x, middleInterval) := by
  letI : PreconnectedSpace OpenInterval := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ioo
  exact ((chartSign_locallyConstant hF hE t).comp_continuous
    (continuous_const.prodMk continuous_id)).apply_eq_of_preconnectedSpace r middleInterval

lemma chartEndpoint_subset (s : Bundle.Trivialization Interval p)
    (hst : s.baseSet ⊆ t.baseSet) (x : interiorBase s) :
    chartEndpoint hF hE s x = chartEndpoint hF hE t (transitionBase s t hst x) := by
  let f := transitionBase s t hst
  let g := transitionProduct s t hst
  let v (z : interiorBase s × OpenInterval) := (g z).2
  let z : interiorBase s × OpenInterval := (x, middleInterval)
  let y := f x
  have hf : Continuous f := continuous_subtype_val.subtype_mk _
  have hfi : Injective f := fun _ _ h => Subtype.ext (congrArg (fun z : interiorBase t => z.val) h)
  have hv : Continuous v := (transitionProduct_continuous s t hst).snd
  have hgi : Injective (fun w : interiorBase s × OpenInterval => (f w.1, v w)) := transitionProduct_injective s t hst
  have hbase : _ := pullOrientation_map 2 hf hfi
    (interiorBase_open s).isOpenEmbedding_subtypeVal (interiorBase_open t).isOpenEmbedding_subtypeVal
    rfl hF.choose hF.choose_spec.1 hF.choose_spec.2 (fun w => w.property.2) (fun w => w.property.2) x
  have htotal : _ := pullOrientation_map 3 ((hf.comp continuous_fst).prodMk hv) hgi
    (interiorProduct_openEmbedding s) (interiorProduct_openEmbedding t)
    (funext (transitionProduct_comp s t hst))
    hE.choose hE.choose_spec.1 hE.choose_spec.2 (interiorProduct_mem s) (interiorProduct_mem t) z
  have hh (b : Bool) (horder : if b then StrictAnti (fun r => v (x, r))
      else StrictMono (fun r => v (x, r))) :
      chartSign hF hE t (y, middleInterval) =
        if b then -chartSign hF hE s (x, middleInterval)
        else chartSign hF hE s (x, middleInterval) := by
    rw [← chartSign_fiber hF hE t y (v z)]
    exact orientationSign_transport (chartBaseOrientation hF s) (chartBaseOrientation hF t)
      (chartTotalOrientation hE s) (chartTotalOrientation hE t) hf hfi hv hgi z b horder hbase htotal
  let e := s.coordChangeHomeomorph t x.property.1 (hst x.property.1)
  have he : e (chartEndpointCoord hF hE s x) = chartEndpointCoord hF hE t y := by
    classical
    have hvalues := orientationSign_values (suspendOrientation (chartBaseOrientation hF s))
      (chartTotalOrientation hE s) z
    change chartSign hF hE s (x, middleInterval) = 1 ∨
      chartSign hF hE s (x, middleInterval) = -1 at hvalues
    rcases intervalOrder e with ⟨hm, h₀, h₁⟩ | ⟨hm, h₀, h₁⟩
    · have h := hh false (fun _ _ hr => hm (show intervalInteriorIncl _ < intervalInteriorIncl _ from hr))
      change chartSign hF hE t (y, middleInterval) = chartSign hF hE s (x, middleInterval) at h
      rcases hvalues with hval | hval <;>
        norm_num [chartEndpointCoord, h, hval, h₀, h₁]
    · have h := hh true (fun _ _ hr => hm (show intervalInteriorIncl _ < intervalInteriorIncl _ from hr))
      change chartSign hF hE t (y, middleInterval) = -chartSign hF hE s (x, middleInterval) at h
      rcases hvalues with hval | hval <;>
        norm_num [chartEndpointCoord, h, hval, h₀, h₁]
  have hh' := s.mk_coordChange t x.property.1 (hst x.property.1) (chartEndpointCoord hF hE s x)
  change (x.val, e (chartEndpointCoord hF hE s x)) = t (chartEndpoint hF hE s x) at hh'
  have hx : chartEndpoint hF hE s x ∈ t.toOpenPartialHomeomorph.source :=
    t.mem_source.mpr ((chartEndpoint_proj hF hE s x).symm ▸ hst x.property.1)
  rw [he] at hh'
  change _ = t.toOpenPartialHomeomorph.symm (x.val, chartEndpointCoord hF hE t y)
  rw [hh']
  exact (t.toOpenPartialHomeomorph.left_inv hx).symm

lemma chartEndpoint_agree (s : Bundle.Trivialization Interval p) (x : interiorBase s)
    (ht : x.val ∈ t.baseSet) :
    chartEndpoint hF hE s x = chartEndpoint hF hE t ⟨x.val, ht, x.property.2⟩ := by
  let r := s.restrOpen t.baseSet t.open_baseSet
  let y : interiorBase r := ⟨x.val, ⟨x.property.1, ht⟩, x.property.2⟩
  exact (chartEndpoint_subset hF hE s r inter_subset_left y).symm.trans
    (chartEndpoint_subset hF hE t r inter_subset_right y)

include hF hE in
lemma orientedEndpoint (hBundle : IsIntervalBundle p) :
    ∃ s : manifoldInterior 2 F → E, Continuous s ∧
      (∀ b : manifoldInterior 2 F, p (s b) = b.val) ∧
      ∀ (t : Bundle.Trivialization Interval p) (b : manifoldInterior 2 F),
        b.val ∈ t.baseSet → (t (s b)).2 = ⊥ ∨ (t (s b)).2 = ⊤ := by
  classical
  choose t ht using hBundle
  let s (b : manifoldInterior 2 F) := chartEndpoint hF hE (t b.val) ⟨b.val, ht b.val, b.property⟩
  have heq (a : Bundle.Trivialization Interval p) (x : interiorBase a) :
      s ⟨x.val, x.property.2⟩ = chartEndpoint hF hE a x :=
    chartEndpoint_agree hF hE a (t x.val) _ x.property.1
  refine ⟨s, ?_, fun b => chartEndpoint_proj hF hE _ _, ?_⟩
  · apply continuous_iff_continuousAt.mpr
    intro b
    let a := t b.val
    let j (x : interiorBase a) : manifoldInterior 2 F := ⟨x.val, x.property.2⟩
    have hj : IsOpenEmbedding j := by
      apply IsOpenEmbedding.of_comp j (manifoldInterior_open 2 F).isOpenEmbedding_subtypeVal
      exact (interiorBase_open a).isOpenEmbedding_subtypeVal
    let x : interiorBase a := ⟨b.val, ht b.val, b.property⟩
    have hcomp : Continuous (s ∘ j) := by
      have hEq : s ∘ j = chartEndpoint hF hE a := funext (heq a)
      rw [hEq]
      exact chartEndpoint_continuous hF hE a
    have hc : ContinuousAt (s ∘ j) x := hcomp.continuousAt
    exact (hj.continuousAt_iff (x := x) (g := s)).mp hc
  · intro a b hb
    let x : interiorBase a := ⟨b.val, hb, b.property⟩
    rw [show s b = chartEndpoint hF hE a x from heq a x]
    have h := a.apply_symm_apply' (x := chartEndpointCoord hF hE a x) hb
    change a (chartEndpoint hF hE a x) = (b.val, chartEndpointCoord hF hE a x) at h
    rw [h]
    change chartEndpointCoord hF hE a x = ⊥ ∨ chartEndpointCoord hF hE a x = ⊤
    unfold chartEndpointCoord
    split <;> simp

end
end OMA.IntervalBundleProof

open OMA.S_mo_323574 Set Function Topology TopologicalSpace
open scoped BigOperators

namespace OMA.IntervalBundleProof

private theorem properProjection
    {B E ι : Type*} [TopologicalSpace B] [TopologicalSpace E] (p : E → B)
    (t : ι → Bundle.Trivialization Interval p)
    (cover : ∀ b, ∃ i, b ∈ (t i).baseSet) : IsProperMap p := by
  have hp : Continuous p := continuous_iff_continuousAt.mpr fun x => by
    obtain ⟨i, hi⟩ := cover (p x)
    exact (t i).continuousAt_proj ((t i).mem_source.mpr hi)
  let U : ι → Opens B := fun i => ⟨(t i).baseSet, (t i).open_baseSet⟩
  have hU : IsOpenCover U := by
    exact IsOpenCover.of_sets (fun i => (t i).open_baseSet)
      (eq_univ_of_forall fun b => mem_iUnion.mpr (cover b))
  refine isProperMap_iff_isClosedMap_and_compact_fibers.mpr ⟨hp, ?_, ?_⟩
  · apply (hU.isClosedMap_iff_restrictPreimage).mpr
    intro i
    let e := (t i).preimageHomeomorph (s := (t i).baseSet) Subset.rfl
    have he : (U i).1.restrictPreimage p = Prod.fst ∘ e := by
      funext x
      apply Subtype.ext
      change p x = ((e x).1 : B)
      dsimp only [e]
      rw [(t i).preimageHomeomorph_apply]
    rw [he]
    exact isClosedMap_fst_of_compactSpace.comp e.isClosedMap
  · intro b
    obtain ⟨i, hi⟩ := cover b
    rw [isCompact_iff_compactSpace]
    exact ((t i).preimageSingletonHomeomorph hi).symm.compactSpace

private theorem trivializeIncreasing
    {B E ι : Type*} [TopologicalSpace B] [T2Space B] [NormalSpace B]
    [ParacompactSpace B] [TopologicalSpace E] (p : E → B)
    (t : ι → Bundle.Trivialization Interval p)
    (cover : ∀ b, ∃ i, b ∈ (t i).baseSet)
    (increasing : ∀ i j b, b ∈ (t i).baseSet → b ∈ (t j).baseSet →
      StrictMono ((t i).coordChange (t j) b)) :
    ∃ e : E ≃ₜ Interval × B, ∀ x, (e x).2 = p x := by
  classical
  have hp := properProjection p t cover
  obtain ⟨ρ, hρ⟩ := PartitionOfUnity.exists_isSubordinate
    (s := (univ : Set B)) isClosed_univ (fun i => (t i).baseSet)
    (fun i => (t i).open_baseSet) (fun b _ => mem_iUnion.mpr (cover b))
  let a (i : ι) (x : E) : ℝ := ((t i x).2 : ℝ)
  let q (x : E) : ℝ := ∑ᶠ i, ρ i (p x) * a i x
  have ha (i : ι) : ContinuousOn (a i) ((t i).source) :=
    continuous_subtype_val.comp_continuousOn (t i).toOpenPartialHomeomorph.continuousOn.snd
  have hloc : LocallyFinite (fun i : ι => support (fun x : E => ρ i (p x))) :=
    ρ.locallyFinite.preimage_continuous hp.continuous
  have hq : Continuous q := by
    apply continuous_finsum
    · intro i
      apply continuous_of_tsupport
      intro x hx
      have hxs : x ∈ tsupport (fun x : E => ρ i (p x)) :=
        tsupport_mul_subset_left hx
      have hpx : p x ∈ tsupport (ρ i) := (hp.continuous.closure_preimage_subset _) hxs
      exact ((ρ i).continuous.comp hp.continuous).continuousAt.mul
        ((ha i).continuousAt ((t i).open_source.mem_nhds ((t i).mem_source.mpr (hρ i hpx))))
    · apply hloc.subset
      intro i
      exact support_mul_subset_left _ _
  have hsum (b : B) : ∑ i ∈ ρ.finsupport b, ρ i b = 1 := ρ.sum_finsupport (mem_univ b)
  have hqsum (x : E) : q x = ∑ i ∈ ρ.finsupport (p x), ρ i (p x) * a i x := by
    apply finsum_eq_sum_of_support_subset
    intro i hi
    exact (ρ.mem_finsupport _ (i := i)).mpr (support_mul_subset_left _ _ hi)
  have hj (b : B) {i : ι} (hi : i ∈ ρ.finsupport b) : b ∈ (t i).baseSet :=
    hρ i (subset_tsupport _ ((ρ.mem_finsupport _ (i := i)).mp hi))
  have hqmem (x : E) : q x ∈ Icc (0 : ℝ) 1 := by
    rw [hqsum]
    constructor
    · exact Finset.sum_nonneg fun i _ => mul_nonneg (ρ.nonneg i _) (t i x).2.2.1
    · calc
        _ ≤ ∑ i ∈ ρ.finsupport (p x), ρ i (p x) :=
          Finset.sum_le_sum fun i _ => mul_le_of_le_one_right (ρ.nonneg i _) (t i x).2.2.2
        _ = 1 := hsum _
  let Q (x : E) : Interval × B := (⟨q x, hqmem x⟩, p x)
  have hQ : Continuous Q := (hq.subtype_mk hqmem).prodMk hp.continuous
  have hfiber (b : B) (i : ι) (hi : b ∈ (t i).baseSet) :
      StrictMono (fun v : Interval => q ((t i).toOpenPartialHomeomorph.symm (b, v))) ∧
      q ((t i).toOpenPartialHomeomorph.symm (b, ⊥)) = 0 ∧
      q ((t i).toOpenPartialHomeomorph.symm (b, ⊤)) = 1 := by
    have hp' (v : Interval) : p ((t i).toOpenPartialHomeomorph.symm (b, v)) = b :=
      (t i).proj_symm_apply' hi
    have hformula (v : Interval) :
        q ((t i).toOpenPartialHomeomorph.symm (b, v)) =
          ∑ j ∈ ρ.finsupport b, ρ j b * ((t i).coordChange (t j) b v : ℝ) := by
      rw [hqsum, hp']
      rfl
    refine ⟨?_, ?_, ?_⟩
    · intro v w hvw
      dsimp only
      rw [hformula, hformula]
      obtain ⟨j, hjpos⟩ := ρ.exists_pos (mem_univ b)
      have hjmem : j ∈ ρ.finsupport b :=
        (ρ.mem_finsupport _ (i := j)).mpr (ne_of_gt hjpos)
      apply Finset.sum_lt_sum
      · intro k hk
        exact mul_le_mul_of_nonneg_left ((increasing i k b hi (hj b hk)).monotone hvw.le)
          (ρ.nonneg k b)
      · refine ⟨j, hjmem, mul_lt_mul_of_pos_left ?_ hjpos⟩
        exact increasing i j b hi (hj b hjmem) hvw
    · rw [hformula]
      apply Finset.sum_eq_zero
      intro j hjmem
      let c := (t i).coordChangeHomeomorph (t j) hi (hj b hjmem)
      obtain ⟨w, hw⟩ := c.surjective ⊥
      have hbot : c ⊥ = ⊥ := by
        apply le_bot_iff.mp
        calc
          c ⊥ ≤ c w := (increasing i j b hi (hj b hjmem)).monotone bot_le
          _ = ⊥ := hw
      change ρ j b * (c ⊥ : ℝ) = 0
      rw [hbot]
      exact mul_zero _
    · rw [hformula]
      calc
        _ = ∑ j ∈ ρ.finsupport b, ρ j b := by
          apply Finset.sum_congr rfl
          intro j hjmem
          let c := (t i).coordChangeHomeomorph (t j) hi (hj b hjmem)
          obtain ⟨w, hw⟩ := c.surjective ⊤
          have htop : c ⊤ = ⊤ := by
            apply top_le_iff.mp
            calc
              ⊤ = c w := hw.symm
              _ ≤ c ⊤ := (increasing i j b hi (hj b hjmem)).monotone le_top
          change ρ j b * (c ⊤ : ℝ) = ρ j b
          rw [htop]
          exact mul_one _
        _ = 1 := hsum b
  have hbij : Bijective Q := by
    constructor
    · intro x y hxy
      have hp' : p x = p y := congrArg Prod.snd hxy
      have hq' : q x = q y := congrArg (fun z : Interval × B => (z.1 : ℝ)) hxy
      obtain ⟨i, hi⟩ := cover (p x)
      have hx := (t i).symm_apply_mk_proj ((t i).mem_source.mpr hi)
      have hy := (t i).symm_apply_mk_proj ((t i).mem_source.mpr (hp' ▸ hi))
      have hxy' := (hfiber (p x) i hi).1.injective (a₁ := (t i x).2) (a₂ := (t i y).2)
      rw [hx, hp', hy] at hxy'
      have hs := hxy' hq'
      rw [← hx, ← hy, hp', hs]
    · rintro ⟨v, b⟩
      obtain ⟨i, hi⟩ := cover b
      let s (w : Interval) := (t i).toOpenPartialHomeomorph.symm (b, w)
      have hs : Continuous s := (t i).toOpenPartialHomeomorph.continuousOn_symm.comp_continuous
        (continuous_const.prodMk continuous_id) (fun w => (t i).mem_target.mpr hi)
      obtain ⟨_, hlo, hhi⟩ := hfiber b i hi
      have hir : Icc (q (s ⊥)) (q (s ⊤)) ⊆ range (q ∘ s) := by
        have h := isPreconnected_univ.intermediate_value (mem_univ (⊥ : Interval))
          (mem_univ (⊤ : Interval)) (hq.comp hs).continuousOn
        rw [image_univ] at h
        exact h
      have hv' : (v : ℝ) ∈ Icc (q (s ⊥)) (q (s ⊤)) := by
        change (v : ℝ) ∈ Icc (q ((t i).toOpenPartialHomeomorph.symm (b, ⊥)))
          (q ((t i).toOpenPartialHomeomorph.symm (b, ⊤)))
        rw [hlo, hhi]
        exact v.2
      obtain ⟨w, hw⟩ := hir hv'
      exact ⟨s w, Prod.ext (Subtype.ext hw) ((t i).proj_symm_apply' hi)⟩
  have hQc : IsClosedMap Q :=
    (isProperMap_of_comp_of_t2 hQ continuous_snd hp).isClosedMap
  exact ⟨(Equiv.ofBijective Q hbij).toHomeomorphOfContinuousClosed hQ hQc, fun x => rfl⟩

end OMA.IntervalBundleProof

open OMA.S_mo_323574 Set Function Topology TopologicalSpace
open scoped Manifold

namespace OMA.IntervalBundleProof

private abbrev HalfPlane := EuclideanHalfSpace 2
private abbrev Plane := EuclideanSpace ℝ (Fin 2)

private noncomputable def positiveChart : OpenPartialHomeomorph HalfPlane Plane where
  toFun := (𝓡∂ 2)
  invFun := (𝓡∂ 2).symm
  source := {x | 0 < (𝓡∂ 2) x 0}
  target := {x | 0 < x 0}
  map_source' _ h := h
  map_target' x h := by
    have hx : x ∈ range (𝓡∂ 2) := by
      rw [range_modelWithCornersEuclideanHalfSpace]
      exact (show 0 < x 0 from h).le
    change 0 < (𝓡∂ 2) ((𝓡∂ 2).symm x) 0
    rw [(𝓡∂ 2).right_inv hx]
    exact h
  left_inv' x _ := (𝓡∂ 2).left_inv x
  right_inv' x hx := (𝓡∂ 2).right_inv (by
    rw [range_modelWithCornersEuclideanHalfSpace]
    exact (show 0 < x 0 from hx).le)
  open_source := isOpen_lt continuous_const ((PiLp.continuous_apply 2 _ 0).comp (𝓡∂ 2).continuous)
  open_target := isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 0)
  continuousOn_toFun := (𝓡∂ 2).continuous.continuousOn
  continuousOn_invFun := (𝓡∂ 2).continuous_symm.continuousOn

private theorem interiorPatch {B : Type*} [TopologicalSpace B] [ChartedSpace HalfPlane B]
    {U : Set B} (hU : IsOpen U) {b : B} (hb : b ∈ U) :
    ∃ V : Set B, IsOpen V ∧ b ∈ V ∧ V ⊆ U ∧
      ∃ D : Set B, D ⊆ V ∩ manifoldInterior 2 B ∧ IsPreconnected D ∧ V ⊆ closure D := by
  let e := chartAt HalfPlane b
  have hbs : b ∈ e.source := mem_chart_source HalfPlane b
  let W := e.target ∩ e.symm ⁻¹' U
  have hW : IsOpen W := e.continuousOn_symm.isOpen_inter_preimage e.open_target hU
  have hbe : e b ∈ W := ⟨e.map_source hbs, by simpa only [mem_preimage, e.left_inv hbs]⟩
  let I := (𝓡∂ 2)
  obtain ⟨W₀, hW₀, heW⟩ := I.isClosedEmbedding.isEmbedding.isInducing.isOpen_iff.mp hW
  have hbe₀ : I (e b) ∈ W₀ := by
    change e b ∈ I ⁻¹' W₀
    rwa [heW]
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hW₀ (I (e b)) hbe₀
  let P : Set Plane := range I
  let L : Set Plane := Metric.ball (I (e b)) r
  let C := P ∩ L
  let A : Set HalfPlane := I ⁻¹' L
  have hAW : A ⊆ W := by
    rw [← heW]
    exact preimage_mono hball
  have hA : A ⊆ e.target := fun _ hx => (hAW hx).1
  let V := e.source ∩ e ⁻¹' A
  have hL : IsOpen L := Metric.isOpen_ball
  have hV : IsOpen V := e.continuousOn.isOpen_inter_preimage e.open_source
    (hL.preimage I.continuous)
  have hbV : b ∈ V := ⟨hbs, Metric.mem_ball_self hr⟩
  have hVU : V ⊆ U := fun x hx => by
    have h := (hAW hx.2).2
    rwa [mem_preimage, e.left_inv hx.1] at h
  have hPc : Convex ℝ P := by
    rw [show P = range (𝓡∂ 2) from rfl, range_modelWithCornersEuclideanHalfSpace]
    exact EuclideanHalfSpace.convex
  have hCint : interior C = interior P ∩ L := by
    rw [show C = P ∩ L from rfl, interior_inter, hL.interior_eq]
  have hCi : (interior C).Nonempty := by
    have hc : I (e b) ∈ closure (interior P) :=
      I.range_subset_closure_interior (mem_range_self (e b))
    obtain ⟨z, hzL, hzP⟩ := mem_closure_iff.mp hc L hL (Metric.mem_ball_self hr)
    rw [hCint]
    exact ⟨z, hzP, hzL⟩
  have hCc : Convex ℝ C := hPc.inter (convex_ball _ _)
  have hCcl : C ⊆ closure (interior C) := by
    rw [hCc.closure_interior_eq_closure_of_nonempty_interior hCi]
    exact subset_closure
  let f : Plane → HalfPlane := I.symm
  let g : Plane → B := e.symm ∘ f
  have hf (z : Plane) (hz : z ∈ C) : f z ∈ A := by
    change I (f z) ∈ L
    rw [I.right_inv hz.1]
    exact hz.2
  have hg : ContinuousOn g C := e.continuousOn_symm.comp (𝓡∂ 2).continuous_symm.continuousOn
    (fun z hz => hA (hf z hz))
  let D : Set B := g '' interior C
  have hDV : D ⊆ V := by
    rintro x ⟨z, hz, rfl⟩
    have hm := hf z (interior_subset hz)
    exact ⟨e.map_target (hA hm), by change e (e.symm (f z)) ∈ A; rwa [e.right_inv (hA hm)]⟩
  refine ⟨V, hV, hbV, hVU, D, subset_inter hDV ?_, ?_, ?_⟩
  · rintro x ⟨z, hz, rfl⟩
    refine ⟨e.trans positiveChart, ?_⟩
    rw [OpenPartialHomeomorph.trans_source]
    have hm := hA (hf z (interior_subset hz))
    refine ⟨e.map_target hm, ?_⟩
    change 0 < I (e (e.symm (f z))) 0
    rw [e.right_inv hm, I.right_inv (interior_subset hz).1]
    have hz' : z ∈ interior P := by rw [hCint] at hz; exact hz.1
    rwa [show P = range (𝓡∂ 2) from rfl, interior_range_modelWithCornersEuclideanHalfSpace] at hz'
  · exact hCc.interior.isPreconnected.image _ (hg.mono interior_subset)
  · intro x hx
    have hz : I (e x) ∈ C := ⟨mem_range_self (e x), hx.2⟩
    have hT := ((hg (I (e x)) hz).mono interior_subset).mem_closure (hCcl hz)
      (mapsTo_image g (interior C))
    have hgx : g (I (e x)) = x := by
      change e.symm (I.symm (I (e x))) = x
      rw [I.left_inv, e.left_inv hx.1]
    rwa [hgx] at hT


private theorem locallyOrientEndpoints {B E : Type*} [TopologicalSpace B] [TopologicalSpace E]
    [ChartedSpace HalfPlane B] (p : E → B) (hp : IsIntervalBundle p)
    (s : manifoldInterior 2 B → E) (hs : Continuous s)
    (hproj : ∀ b, p (s b) = b.val)
    (hend : ∀ (t : Bundle.Trivialization Interval p) (b : manifoldInterior 2 B),
      b.val ∈ t.baseSet → (t (s b)).2 = ⊥ ∨ (t (s b)).2 = ⊤) :
    ∃ t : B → Bundle.Trivialization Interval p,
      (∀ b, b ∈ (t b).baseSet) ∧
      ∀ i j b, b ∈ (t i).baseSet → b ∈ (t j).baseSet →
        StrictMono ((t i).coordChange (t j) b) := by
  classical
  choose t ht using hp
  choose V hVo hbV hVsub D hDsub hDconn hVcl using
    fun b => interiorPatch (t b).open_baseSet (ht b)
  let X := ↥(manifoldInterior 2 B)
  let u : X → B := Subtype.val
  let A (i : B) : Set X := u ⁻¹' D i
  let W (i : B) : Set X := u ⁻¹' V i
  have hAD (i : B) : u '' A i = D i := image_preimage_eq_of_subset (fun x hx =>
    ⟨⟨x, (hDsub i hx).2⟩, rfl⟩)
  have hAW (i : B) : A i ⊆ W i := fun x hx => (hDsub i hx).1
  have hWcl (i : B) : W i ⊆ closure (A i) := by
    rw [IsInducing.subtypeVal.closure_eq_preimage_closure_image, hAD]
    exact fun _ hx => hVcl i hx
  have hconstant (i : B) :
      ∃ v : Interval, (v = ⊥ ∨ v = ⊤) ∧
        ∀ x : X, x.val ∈ V i → (t i (s x)).2 = v := by
    have hcont : ContinuousOn (fun x : X => (t i (s x)).2) (W i) :=
      (t i).toOpenPartialHomeomorph.continuousOn.snd.comp hs.continuousOn
        (fun x hx => (t i).mem_source.mpr (hproj x ▸ hVsub i hx))
    have hprec : IsPreconnected (A i) := IsInducing.subtypeVal.isPreconnected_image.mp
      ((hAD i).symm ▸ hDconn i)
    obtain ⟨v, hv, heq⟩ := hprec.eqOn_const_of_mapsTo
      ((finite_singleton (⊤ : Interval)).insert (⊥ : Interval)).isDiscrete
      (hcont.mono (hAW i))
      (fun x hx => by simpa using hend (t i) x (hVsub i (hAW i hx)))
      (insert_nonempty ⊥ {(⊤ : Interval)})
    exact ⟨v, by simpa using hv,
      heq.of_subset_closure hcont continuousOn_const (hAW i) (hWcl i)⟩
  choose v hv hvalue using hconstant
  let flip (i : B) : Interval ≃ₜ Interval :=
    if v i = ⊥ then Homeomorph.refl Interval else unitInterval.symmHomeomorph
  let T (i : B) := ((t i).restrOpen (V i) (hVo i)).transFiberHomeomorph (flip i)
  have hbT (b : B) : b ∈ (T b).baseSet := ⟨ht b, hbV b⟩
  have hbottom (i : B) (b : X) (hb : b.val ∈ (T i).baseSet) : (T i (s b)).2 = ⊥ := by
    change flip i ((t i (s b)).2) = ⊥
    rw [hvalue i b hb.2]
    rcases hv i with h | h
    · simp [flip, h]
    · have hne : v i ≠ ⊥ := h.trans_ne top_ne_bot
      simp only [flip, if_neg hne, h]
      exact unitInterval.symm_one
  have hdense : Dense (manifoldInterior 2 B) := fun b =>
    (closure_mono (fun _ hx => (hDsub b hx).2)) (hVcl b (hbV b))
  refine ⟨T, hbT, ?_⟩
  intro i j b hi hj
  let O := (T i).baseSet ∩ (T j).baseSet
  have hO : IsOpen O := (T i).open_baseSet.inter (T j).open_baseSet
  have hcb : ContinuousOn (fun z => (T i).coordChange (T j) z ⊥) O := by
    apply (T j).toOpenPartialHomeomorph.continuousOn.snd.comp
      ((T i).continuousOn_symm_prodMk_left.mono (show O ⊆ (T i).baseSet from inter_subset_left))
    intro z hz
    apply (T j).mem_source.mpr
    rw [(T i).proj_symm_apply' hz.1]
    exact hz.2
  have hfix : EqOn (fun z => (T i).coordChange (T j) z ⊥) (const B ⊥)
      (manifoldInterior 2 B ∩ O) := by
    intro z hz
    have hpz := hproj ⟨z, hz.1⟩
    have h1 := hbottom i ⟨z, hz.1⟩ hz.2.1
    have h2 := hbottom j ⟨z, hz.1⟩ hz.2.2
    have h := (T i).coordChange_apply_snd (T j)
      (show p (s ⟨z, hz.1⟩) ∈ (T i).baseSet from hpz.symm ▸ hz.2.1)
    rwa [h1, h2, hpz] at h
  have hfixed := hfix.of_subset_closure hcb continuousOn_const inter_subset_right
    (by simpa only [inter_comm] using hdense.open_subset_closure_inter hO) (show b ∈ O from ⟨hi, hj⟩)
  let φ := (T i).coordChangeHomeomorph (T j) hi hj
  rcases Continuous.strictMono_of_inj_boundedOrder' φ.continuous φ.injective with hmono | hanti
  · exact hmono
  · have hbt : (⊥ : Interval) < ⊤ := by
      change (0 : ℝ) < 1
      exact zero_lt_one
    have hh := hanti hbt
    change ((T i).coordChange (T j) b ⊤ : Interval) < (T i).coordChange (T j) b ⊥ at hh
    change (T i).coordChange (T j) b ⊥ = ⊥ at hfixed
    rw [hfixed] at hh
    exact False.elim (not_lt_bot hh)


end OMA.IntervalBundleProof

namespace OMA.IntervalBundleProof
open CategoryTheory Limits HomologicalComplex Simplicial OMA.S_mo_323574
noncomputable section

-- The base and total space may be in different universes. Lift the pinned chains through
-- the exact module functor so the orientation classes and their restrictions lift together.
abbrev moduleLift.{u, v} : ModuleCat.{u} ℤ ⥤ ModuleCat.{max u v} ℤ := ModuleCat.uliftFunctor.{v, u} ℤ
abbrev complexLift.{u, v} : ZComplex.{u} ⥤ ZComplex.{max u v} := (moduleLift.{u, v}).mapHomologicalComplex (ComplexShape.down ℕ)

universe u v

def simplexHomeomorphEquiv {X : TopCat.{u}} {Y : TopCat.{v}} (e : X ≃ₜ Y) (n : ℕ) :
    Simplex X n ≃ Simplex Y n :=
  (X.toSSetObjEquiv _).trans
    ((show C(_, X) ≃ C(_, Y) from
      { toFun := fun a => (⟨e, e.continuous⟩ : C(X, Y)).comp a
        invFun := fun a => (⟨e.symm, e.symm.continuous⟩ : C(Y, X)).comp a
        left_inv := fun a => ContinuousMap.ext (fun x => e.symm_apply_apply (a x))
        right_inv := fun a => ContinuousMap.ext (fun x => e.apply_symm_apply (a x)) }).trans
      (Y.toSSetObjEquiv _).symm)

lemma simplexHomeomorphEquiv_apply {X : TopCat.{u}} {Y : TopCat.{v}} (e : X ≃ₜ Y)
    (n : ℕ) (a : Simplex X n) (x : stdSimplex ℝ (Fin (n + 1))) :
    Y.toSSetObjEquiv _ (simplexHomeomorphEquiv e n a) x = e (X.toSSetObjEquiv _ a x) := by
  simp [simplexHomeomorphEquiv]

lemma simplexHomeomorphEquiv_face {X : TopCat.{u}} {Y : TopCat.{v}} (e : X ≃ₜ Y)
    (n : ℕ) (a : Simplex X (n + 1)) (i : Fin (n + 2)) :
    simplexHomeomorphEquiv e n ((TopCat.toSSet.obj X).δ i a) =
      (TopCat.toSSet.obj Y).δ i (simplexHomeomorphEquiv e (n + 1) a) := by
  apply (Y.toSSetObjEquiv _).injective
  ext x
  simp only [simplexHomeomorphEquiv_apply, TopCat.toSSetObjEquiv_δ_apply]

def chainsHomeomorphEquiv {X : TopCat.{u}} {Y : TopCat.{v}} (e : X ≃ₜ Y) (n : ℕ) :
    Chain X n ≃ₗ[ℤ] Chain Y n :=
  Finsupp.lcongr (simplexHomeomorphEquiv e n)
    (ULift.moduleEquiv.trans ULift.moduleEquiv.symm)

lemma chainsHomeomorphEquiv_boundary {X : TopCat.{u}} {Y : TopCat.{v}} (e : X ≃ₜ Y)
    (n : ℕ) (a : Chain X (n + 1)) :
    chainsHomeomorphEquiv e n (boundary X n a) =
      boundary Y n (chainsHomeomorphEquiv e (n + 1) a) := by
  classical
  induction a using Finsupp.induction with
  | zero => simp
  | single_add t z a _ _ ih =>
    simpa only [map_add, ih] using congrArg
      (· + boundary Y n (chainsHomeomorphEquiv e (n + 1) a))
      (show chainsHomeomorphEquiv e n (boundary X n (Finsupp.single t z)) =
        boundary Y n (chainsHomeomorphEquiv e (n + 1) (Finsupp.single t z)) by
        simp only [chainsHomeomorphEquiv, boundary_single, Finsupp.lcongr_single,
          map_sum, map_zsmul, simplexHomeomorphEquiv_face])

lemma simplexHomeomorphEquiv_map {X X' : TopCat.{u}} {Y Y' : TopCat.{v}}
    (e : X ≃ₜ Y) (e' : X' ≃ₜ Y') (f : X ⟶ X') (g : Y ⟶ Y')
    (h : ∀ x, e' (f x) = g (e x)) (n : ℕ) (a : Simplex X n) :
    simplexHomeomorphEquiv e' n ((TopCat.toSSet.map f).app _ a) =
      (TopCat.toSSet.map g).app _ (simplexHomeomorphEquiv e n a) := by
  apply (Y'.toSSetObjEquiv _).injective
  ext z
  rw [simplexHomeomorphEquiv_apply]
  change e' (f (X.toSSetObjEquiv _ a z)) =
    g (Y.toSSetObjEquiv _ (simplexHomeomorphEquiv e n a) z)
  rw [simplexHomeomorphEquiv_apply, h]

lemma chainsHomeomorphEquiv_map {X X' : TopCat.{u}} {Y Y' : TopCat.{v}}
    (e : X ≃ₜ Y) (e' : X' ≃ₜ Y') (f : X ⟶ X') (g : Y ⟶ Y')
    (h : ∀ x, e' (f x) = g (e x)) (n : ℕ) (a : Chain X n) :
    chainsHomeomorphEquiv e' n (chainMap f n a) =
      chainMap g n (chainsHomeomorphEquiv e n a) := by
  classical
  induction a using Finsupp.induction with
  | zero => simp
  | single_add t z a _ _ ih =>
    simpa only [map_add, ih] using congrArg
      (· + chainMap g n (chainsHomeomorphEquiv e n a))
      (show chainsHomeomorphEquiv e' n (chainMap f n (Finsupp.single t z)) =
        chainMap g n (chainsHomeomorphEquiv e n (Finsupp.single t z)) by
        simp only [chainsHomeomorphEquiv, chainMap_single, Finsupp.lcongr_single,
          simplexHomeomorphEquiv_map e e' f g h])

def singularLiftDegree {X : TopCat.{u}} {Y : TopCat.{max u v}} (e : X ≃ₜ Y) (n : ℕ) :
    moduleLift.{u, v}.obj ((SChain X).X n) ≅ (SChain Y).X n :=
  (ULift.moduleEquiv ≪≫ₗ (chainIso X n).symm.toLinearEquiv ≪≫ₗ
      chainsHomeomorphEquiv e n ≪≫ₗ (chainIso Y n).toLinearEquiv).toModuleIso

lemma singularLiftDegree_hom {X : TopCat.{u}} {Y : TopCat.{max u v}} (e : X ≃ₜ Y)
    (n : ℕ) (a : Chain X n) :
    (singularLiftDegree e n).hom (ULift.up ((chainIso X n).hom a)) =
      (chainIso Y n).hom (chainsHomeomorphEquiv e n a) := by
  change (chainIso Y n).hom (chainsHomeomorphEquiv e n
    ((chainIso X n).inv ((chainIso X n).hom a))) = _
  rw [← ModuleCat.comp_apply, Iso.hom_inv_id, ModuleCat.id_apply]

def singularLiftIso {X : TopCat.{u}} {Y : TopCat.{max u v}} (e : X ≃ₜ Y) :
    complexLift.{u, v}.obj (SChain X) ≅ SChain Y :=
  HomologicalComplex.Hom.isoOfComponents (singularLiftDegree e) (by
    intro i j hij
    have he : i = j + 1 := hij.symm
    subst i
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change ULift.{v, u} ((SChain X).X (j+1)) at x
    obtain ⟨a, ha⟩ := (chainIso X (j+1)).toLinearEquiv.surjective x.down
    have hx : x = ULift.up ((chainIso X (j+1)).hom a) := ULift.down_injective ha.symm
    symm
    change (singularLiftDegree e j).hom (ULift.up ((SChain X).d (j+1) j x.down)) =
      (SChain Y).d (j+1) j ((singularLiftDegree e (j+1)).hom x)
    rw [hx, ← chainIso_boundary, singularLiftDegree_hom, singularLiftDegree_hom,
      ← chainIso_boundary, chainsHomeomorphEquiv_boundary])

lemma singularLiftIso_natural {X X' : TopCat.{u}} {Y Y' : TopCat.{max u v}}
    (e : X ≃ₜ Y) (e' : X' ≃ₜ Y') (f : X ⟶ X') (g : Y ⟶ Y')
    (h : ∀ x, e' (f x) = g (e x)) :
    complexLift.{u, v}.map (singularMap f) ≫ (singularLiftIso e').hom =
      (singularLiftIso e).hom ≫ singularMap g := by
  ext n : 1
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change ULift.{v, u} ((SChain X).X n) at x
  obtain ⟨a, ha⟩ := (chainIso X n).toLinearEquiv.surjective x.down
  have hx : x = ULift.up ((chainIso X n).hom a) := ULift.down_injective ha.symm
  change (singularLiftDegree e' n).hom (ULift.up ((singularMap f).f n x.down)) =
    (singularMap g).f n ((singularLiftDegree e n).hom x)
  rw [hx, ← chainIso_chainMap, singularLiftDegree_hom, singularLiftDegree_hom,
    ← chainIso_chainMap, chainsHomeomorphEquiv_map e e' f g h]

end
end OMA.IntervalBundleProof

namespace OMA.IntervalBundleProof
open CategoryTheory Limits HomologicalComplex HomologicalComplex.homotopyCofiber Set OMA.S_mo_323574
universe u v
noncomputable section

variable {K L K' L' : ZComplex.{u}} {f : K ⟶ L} {g : K' ⟶ L'}

lemma coneMap_inrX (α : Arrow.mk f ⟶ Arrow.mk g) (n : ℕ) :
    inrX f n ≫ (coneMap α).f n = α.right.f n ≫ inrX g n := by
  have hs : (inrX f n ≫ (coneMap α).f n) ≫ coneSnd g n =
      (α.right.f n ≫ inrX g n) ≫ coneSnd g n := by
    simp only [Category.assoc, coneMap_f_snd, inrX_sndX, inrX_sndX_assoc]
    exact (Category.comp_id _).symm
  cases n with
  | zero => exact ext_to_X' g 0 (by simp [ComplexShape.down]) hs
  | succ n =>
    apply ext_to_X g (n+1) n (nextRel n) _ hs
    simp only [Category.assoc, coneMap_f_fst, inrX_fstX, inrX_fstX_assoc, zero_comp, comp_zero]

lemma coneMap_inlX (α : Arrow.mk f ⟶ Arrow.mk g) (n : ℕ) :
    inlX f n (n+1) (nextRel n) ≫ (coneMap α).f (n+1) =
      α.left.f n ≫ inlX g n (n+1) (nextRel n) := by
  apply ext_to_X g (n+1) n (nextRel n)
  · simp only [Category.assoc, coneMap_f_fst, inlX_fstX, inlX_fstX_assoc]
    exact (Category.comp_id _).symm
  · simp only [Category.assoc, coneMap_f_snd, inlX_sndX, inlX_sndX_assoc, zero_comp, comp_zero]

def liftConeArrow (α : Arrow.mk f ⟶ Arrow.mk g) :
    Arrow.mk (complexLift.{u, v}.map f) ⟶ Arrow.mk (complexLift.{u, v}.map g) :=
  Arrow.homMk (complexLift.{u, v}.map α.left) (complexLift.{u, v}.map α.right) (by
    change complexLift.{u, v}.map α.left ≫ complexLift.{u, v}.map g =
      complexLift.{u, v}.map f ≫ complexLift.{u, v}.map α.right
    rw [← Functor.map_comp, ← Functor.map_comp, Arrow.w_mk α])

abbrev liftConeIso (f : K ⟶ L) :
    complexLift.{u, v}.obj (homotopyCofiber f) ≅
      homotopyCofiber (complexLift.{u, v}.map f) :=
  homotopyCofiber.mapHomologicalComplexObjIso f moduleLift.{u, v}

lemma liftConeIso_inv_natural (α : Arrow.mk f ⟶ Arrow.mk g) :
    coneMap (liftConeArrow.{u, v} α) ≫ (liftConeIso.{u, v} g).inv =
      (liftConeIso.{u, v} f).inv ≫ complexLift.{u, v}.map (coneMap α) := by
  let H := moduleLift.{u, v}
  let C := complexLift.{u, v}
  let a := liftConeArrow.{u,v} α
  let A := C.map f
  let B := C.map g
  let e (n : ℕ) := mapHomologicalComplexObjXIso f H n
  let e' (n : ℕ) := mapHomologicalComplexObjXIso g H n
  have hr (n : ℕ) : inrX A n ≫ ((coneMap a).f n ≫ (e' n).inv) =
      inrX A n ≫ ((e n).inv ≫ H.map ((coneMap α).f n)) := by
    rw [← Category.assoc, coneMap_inrX, Category.assoc, inrX_mapHomologicalComplexObjXIso_inv]
    rw [← Category.assoc, inrX_mapHomologicalComplexObjXIso_inv]
    change H.map (α.right.f n) ≫ H.map (inrX g n) =
      H.map (inrX f n) ≫ H.map ((coneMap α).f n)
    rw [← Functor.map_comp, ← Functor.map_comp, coneMap_inrX]
  have hl (n : ℕ) : inlX A n (n+1) (nextRel n) ≫ ((coneMap a).f (n+1) ≫ (e' (n+1)).inv) =
      inlX A n (n+1) (nextRel n) ≫ ((e (n+1)).inv ≫ H.map ((coneMap α).f (n+1))) := by
    rw [← Category.assoc, coneMap_inlX, Category.assoc, inlX_mapHomologicalComplexObjXIso_inv]
    rw [← Category.assoc, inlX_mapHomologicalComplexObjXIso_inv]
    change H.map (α.left.f n) ≫ H.map (inlX g n (n+1) (nextRel n)) =
      H.map (inlX f n (n+1) (nextRel n)) ≫ H.map ((coneMap α).f (n+1))
    rw [← Functor.map_comp, ← Functor.map_comp, coneMap_inlX]
  ext n : 1
  change (coneMap a).f n ≫ (e' n).inv = (e n).inv ≫ H.map ((coneMap α).f n)
  cases n with
  | zero => exact ext_from_X' A 0 (by simp [ComplexShape.down]) (hr 0)
  | succ n => exact ext_from_X A n (n+1) (nextRel n) (hl n) (hr (n+1))

lemma liftConeIso_hom_natural (α : Arrow.mk f ⟶ Arrow.mk g) :
    complexLift.{u, v}.map (coneMap α) ≫ (liftConeIso.{u, v} g).hom =
      (liftConeIso.{u, v} f).hom ≫ coneMap (liftConeArrow.{u, v} α) := by
  rw [← cancel_epi (liftConeIso.{u,v} f).inv, ← cancel_mono (liftConeIso.{u,v} g).inv]
  simpa only [Category.assoc, Iso.hom_inv_id, Iso.inv_hom_id_assoc, Category.comp_id] using
    (liftConeIso_inv_natural.{u,v} α).symm

abbrev homologyLiftIso (K : ZComplex.{u}) (n : ℕ) :
    moduleLift.{u,v}.obj (K.homology n) ≅ (complexLift.{u,v}.obj K).homology n :=
  ((K.sc n).mapHomologyIso moduleLift.{u,v}).symm

lemma homologyLiftIso_natural {K L : ZComplex.{u}} (f : K ⟶ L) (n : ℕ) :
    moduleLift.{u,v}.map (homologyMap f n) ≫ (homologyLiftIso.{u,v} L n).hom =
      (homologyLiftIso.{u,v} K n).hom ≫ homologyMap (complexLift.{u,v}.map f) n :=
  ShortComplex.mapHomologyIso_inv_naturality
    ((shortComplexFunctor _ _ n).map f) moduleLift.{u,v}

end
end OMA.IntervalBundleProof

namespace OMA.IntervalBundleProof
open OMA.S_mo_323574 Set Function
universe u v

def liftProjection {F : Type u} {E : Type v} (p : E → F) :
    ULift.{u} E → ULift.{v} F := fun x => ⟨p x.down⟩

def liftTrivialization {F : Type u} {E : Type v} [TopologicalSpace F]
    [TopologicalSpace E] {p : E → F} (t : Bundle.Trivialization Interval p) :
    Bundle.Trivialization Interval (liftProjection p) :=
  (t.compHomeomorph Homeomorph.ulift).homeomorphComp Homeomorph.ulift.symm

lemma liftBundle {F : Type u} {E : Type v} [TopologicalSpace F]
    [TopologicalSpace E] {p : E → F} (h : IsIntervalBundle p) :
    IsIntervalBundle (liftProjection p) := by
  intro a
  obtain ⟨t, ht⟩ := h a.down
  exact ⟨liftTrivialization t, ht⟩

lemma ulift_mem_manifoldInterior {X : Type u} [TopologicalSpace X] (n : ℕ)
    (x : ULift.{v} X) : x ∈ manifoldInterior n (ULift.{v} X) ↔ x.down ∈ manifoldInterior n X := by
  constructor
  · rintro ⟨e, he⟩
    exact ⟨Homeomorph.ulift.symm.transOpenPartialHomeomorph e, he⟩
  · rintro ⟨e, he⟩
    exact ⟨Homeomorph.ulift.transOpenPartialHomeomorph e, he⟩

private lemma liftRestrictIso {X : Type u} [TopologicalSpace X] (n : ℕ)
    {S T : Set X} (h : S = T) (k : T ⊆ S) : CategoryTheory.IsIso (restrictHomology n k) := by
  subst T
  rw [restrictHomology_id]
  infer_instance

lemma orientable_ulift_of_pair_comparison {X : Type u} [TopologicalSpace X] (n : ℕ)
    (j : ∀ S : Set X, relativeHomology n S ≃ₗ[ℤ]
      relativeHomology n (ULift.down ⁻¹' S : Set (ULift.{v} X)))
    (hj : ∀ (S T : Set X) (h : T ⊆ S) (c : relativeHomology n S),
      restrictHomology n (preimage_mono h : (ULift.down ⁻¹' T : Set (ULift.{v} X)) ⊆
        ULift.down ⁻¹' S) (j S c) = j T (restrictHomology n h c))
    (hX : IsOrientable n X) : IsOrientable n (ULift.{v} X) := by
  classical
  obtain ⟨o, hgen, hcoh⟩ := hX
  let xDown (x : manifoldInterior n (ULift.{v} X)) : manifoldInterior n X :=
    ⟨x.val.down, (ulift_mem_manifoldInterior n x.val).mp x.property⟩
  have hs (x : ULift.{v} X) : (ULift.down ⁻¹' ({x.down} : Set X) : Set (ULift.{v} X)) = {x} := by
    ext y
    exact ULift.down_injective.eq_iff
  let oUp (x : manifoldInterior n (ULift.{v} X)) : relativeHomology n ({x.val} : Set (ULift.{v} X)) :=
    restrictHomology n (hs x.val).ge (j {x.val.down} (o (xDown x)))
  refine ⟨oUp, ?_, ?_⟩
  · intro x
    let f := restrictHomology n (hs x.val).ge
    have hi : CategoryTheory.IsIso f := liftRestrictIso n (hs x.val) _
    letI := hi
    have hb := (ModuleCat.epi_iff_surjective f).mp inferInstance
    have ha := (ModuleCat.mono_iff_injective f).mp inferInstance
    have h := (show Bijective f from ⟨ha, hb⟩).comp ((j {x.val.down}).bijective.comp (hgen (xDown x)))
    convert h using 1
    funext m
    change m • f (j {x.val.down} (o (xDown x))) = f (j {x.val.down} (m • o (xDown x)))
    rw [map_zsmul, map_zsmul]
  · intro x
    obtain ⟨U, hU, hxU, hUI, c, hc⟩ := hcoh (xDown x)
    let V : Set (ULift.{v} X) := ULift.down ⁻¹' U
    refine ⟨V, hU.preimage Homeomorph.ulift.continuous, hxU, ?_, j U c, ?_⟩
    · intro y hy
      exact (ulift_mem_manifoldInterior n y).mpr (hUI hy)
    · intro y hy
      have hh : ({y.val.down} : Set X) ⊆ U := singleton_subset_iff.mpr hy
      change restrictHomology n _ (j U c) = _
      have hcomp := restrictHomology_comp n
        (preimage_mono hh : (ULift.down ⁻¹' ({y.val.down} : Set X) : Set (ULift.{v} X)) ⊆ V)
        (hs y.val).ge
      have hcomp' := congr($(hcomp) (j U c))
      change restrictHomology n (hs y.val).ge (restrictHomology n (preimage_mono hh) (j U c)) =
        restrictHomology n _ (j U c) at hcomp'
      rw [← hcomp', hj U {y.val.down} hh, hc (xDown y) hy]

end OMA.IntervalBundleProof

namespace OMA.IntervalBundleProof
open CategoryTheory Limits HomologicalComplex Set OMA.S_mo_323574
universe u v
noncomputable section

variable {X : Type u} [TopologicalSpace X]

abbrev liftedSet (S : Set X) : Set (ULift.{v} X) := ULift.down ⁻¹' S

def liftComplementHomeomorph (S : Set X) : ↥Sᶜ ≃ₜ ↥(liftedSet.{u,v} S)ᶜ :=
  (Homeomorph.ulift.symm : X ≃ₜ ULift.{v} X).subtype (fun _ => Iff.rfl)

def liftPairArrowIso (S : Set X) :
    Arrow.mk (complexLift.{u,v}.map (complementInclusion S)) ≅
      Arrow.mk (complementInclusion (liftedSet.{u,v} S)) :=
  Arrow.isoMk' _ _
    (singularLiftIso (X := TopCat.of ↥Sᶜ) (Y := TopCat.of ↥(liftedSet.{u,v} S)ᶜ)
      (liftComplementHomeomorph S))
    (singularLiftIso (X := TopCat.of X) (Y := TopCat.of (ULift.{v} X)) Homeomorph.ulift.symm)
    ((singularLiftIso_natural _ _ (subspaceInclusion (TopCat.of X) Sᶜ)
      (subspaceInclusion (TopCat.of (ULift.{v} X)) (liftedSet.{u,v} S)ᶜ) (fun _ => rfl)).symm)

abbrev restrictPairArrow {S T : Set X} (h : T ⊆ S) :
    Arrow.mk (complementInclusion S) ⟶ Arrow.mk (complementInclusion T) :=
  pairArrow (S := S) (T := T) continuous_id (fun _ hx ht => hx (h ht))

lemma liftPairArrowIso_natural {S T : Set X} (h : T ⊆ S) :
    liftConeArrow.{u,v} (restrictPairArrow h) ≫ (liftPairArrowIso.{u,v} T).hom =
      (liftPairArrowIso.{u,v} S).hom ≫ restrictPairArrow (preimage_mono h :
        liftedSet.{u,v} T ⊆ liftedSet.{u,v} S) := by
  apply Arrow.hom_ext
  · exact singularLiftIso_natural (X := TopCat.of ↥Sᶜ) (X' := TopCat.of ↥Tᶜ)
      (Y := TopCat.of ↥(liftedSet.{u,v} S)ᶜ) (Y' := TopCat.of ↥(liftedSet.{u,v} T)ᶜ)
      (liftComplementHomeomorph S) (liftComplementHomeomorph T)
      (subspaceMap (TopCat.of X) (compl_subset_compl.mpr h))
      (subspaceMap (TopCat.of (ULift.{v} X)) (compl_subset_compl.mpr (preimage_mono h)))
      (fun _ => rfl)
  · exact singularLiftIso_natural
      (X := TopCat.of X) (X' := TopCat.of X)
      (Y := TopCat.of (ULift.{v} X)) (Y' := TopCat.of (ULift.{v} X))
      Homeomorph.ulift.symm Homeomorph.ulift.symm
      (TopCat.ofHom ⟨id, continuous_id⟩) (TopCat.ofHom ⟨id, continuous_id⟩) (fun _ => rfl)

def liftPairConeIso (S : Set X) :
    complexLift.{u,v}.obj (homotopyCofiber (complementInclusion S)) ≅
      homotopyCofiber (complementInclusion (liftedSet.{u,v} S)) :=
  (liftConeIso.{u,v} (complementInclusion S)).trans
    (homotopyCofiber.mapArrowIso _ _ (fun j => ⟨j+1, rfl⟩) (liftPairArrowIso.{u,v} S))

lemma liftPairConeIso_natural {S T : Set X} (h : T ⊆ S) :
    complexLift.{u,v}.map (coneMap (restrictPairArrow h)) ≫ (liftPairConeIso.{u,v} T).hom =
      (liftPairConeIso.{u,v} S).hom ≫ coneMap (restrictPairArrow (preimage_mono h :
        liftedSet.{u,v} T ⊆ liftedSet.{u,v} S)) := by
  let a := restrictPairArrow h
  let b := restrictPairArrow (preimage_mono h : liftedSet.{u,v} T ⊆ liftedSet.{u,v} S)
  let e := (liftPairArrowIso.{u,v} S).hom
  let e' := (liftPairArrowIso.{u,v} T).hom
  let i := (liftConeIso.{u,v} (complementInclusion S)).hom
  let j := (liftConeIso.{u,v} (complementInclusion T)).hom
  change complexLift.{u,v}.map (coneMap a) ≫ (j ≫ coneMap e') =
    (i ≫ coneMap e) ≫ coneMap b
  have hc : coneMap (liftConeArrow.{u,v} a) ≫ coneMap e' = coneMap e ≫ coneMap b := by
    rw [← homotopyCofiber.mapArrowHom_comp, ← homotopyCofiber.mapArrowHom_comp,
      liftPairArrowIso_natural h]
  rw [← Category.assoc, liftConeIso_hom_natural, Category.assoc, hc, Category.assoc]

def liftRelativeIso (n : ℕ) (S : Set X) :
    moduleLift.{u,v}.obj (relativeHomology n S) ≅ relativeHomology n (liftedSet.{u,v} S) :=
  (homologyLiftIso.{u,v} _ n).trans ((homologyFunctor _ _ n).mapIso (liftPairConeIso.{u,v} S))

lemma liftRelativeIso_natural (n : ℕ) {S T : Set X} (h : T ⊆ S) :
    moduleLift.{u,v}.map (restrictHomology n h) ≫ (liftRelativeIso.{u,v} n T).hom =
      (liftRelativeIso.{u,v} n S).hom ≫ restrictHomology n
        (preimage_mono h : liftedSet.{u,v} T ⊆ liftedSet.{u,v} S) := by
  let a := coneMap (restrictPairArrow h)
  let b := coneMap (restrictPairArrow (preimage_mono h : liftedSet.{u,v} T ⊆ liftedSet.{u,v} S))
  let A := liftPairConeIso.{u,v} S
  let B := liftPairConeIso.{u,v} T
  let J := homologyLiftIso.{u,v} (homotopyCofiber (complementInclusion S)) n
  let J' := homologyLiftIso.{u,v} (homotopyCofiber (complementInclusion T)) n
  have ha : homologyMap a n = restrictHomology n h := pairHomologyMap_restrict n h
  have hb : homologyMap b n = restrictHomology n
      (preimage_mono h : liftedSet.{u,v} T ⊆ liftedSet.{u,v} S) :=
    pairHomologyMap_restrict n (preimage_mono h)
  change moduleLift.{u,v}.map (restrictHomology n h) ≫ (J'.hom ≫ homologyMap B.hom n) =
    (J.hom ≫ homologyMap A.hom n) ≫ restrictHomology n
      (preimage_mono h : liftedSet.{u,v} T ⊆ liftedSet.{u,v} S)
  rw [← ha, ← hb]
  have hc : homologyMap (complexLift.{u,v}.map a) n ≫ homologyMap B.hom n =
      homologyMap A.hom n ≫ homologyMap b n := by
    rw [← homologyMap_comp, ← homologyMap_comp]
    exact congrArg (fun q => homologyMap q n) (liftPairConeIso_natural h)
  change moduleLift.{u,v}.map (homologyMap a n) ≫ (J'.hom ≫ homologyMap B.hom n) =
    (J.hom ≫ homologyMap A.hom n) ≫ homologyMap b n
  have hd : moduleLift.{u,v}.map (homologyMap a n) ≫ J'.hom =
      J.hom ≫ homologyMap (complexLift.{u,v}.map a) n := homologyLiftIso_natural a n
  rw [← Category.assoc, hd, Category.assoc, hc, Category.assoc]

def liftRelativeEquiv (n : ℕ) (S : Set X) :
    relativeHomology n S ≃ₗ[ℤ] relativeHomology n (liftedSet.{u,v} S) :=
  ULift.moduleEquiv.symm ≪≫ₗ (liftRelativeIso.{u,v} n S).toLinearEquiv

lemma liftRelativeEquiv_natural (n : ℕ) (S T : Set X) (h : T ⊆ S)
    (c : relativeHomology n S) :
    restrictHomology n (preimage_mono h : liftedSet.{u,v} T ⊆ liftedSet.{u,v} S)
      (liftRelativeEquiv.{u,v} n S c) =
        liftRelativeEquiv.{u,v} n T (restrictHomology n h c) :=
  (congr($(liftRelativeIso_natural.{u,v} n h) (ULift.up c))).symm

lemma orientable_ulift (n : ℕ) (h : IsOrientable n X) : IsOrientable n (ULift.{v} X) :=
  orientable_ulift_of_pair_comparison n (liftRelativeEquiv.{u,v} n)
    (liftRelativeEquiv_natural.{u,v} n) h

end
end OMA.IntervalBundleProof

namespace OMA.IntervalBundleProof
open OMA.S_mo_323574
universe u v

theorem descendInteriorEndpoint
    {F : Type u} {E : Type v} [TopologicalSpace F] [TopologicalSpace E] (p : E → F)
    (h : ∃ s : manifoldInterior 2 (ULift.{v} F) → ULift.{u} E, Continuous s ∧
      (∀ b : manifoldInterior 2 (ULift.{v} F), liftProjection p (s b) = b.val) ∧
      ∀ (t : Bundle.Trivialization Interval (liftProjection p))
        (b : manifoldInterior 2 (ULift.{v} F)),
        b.val ∈ t.baseSet → (t (s b)).2 = ⊥ ∨ (t (s b)).2 = ⊤) :
    ∃ s : manifoldInterior 2 F → E, Continuous s ∧
      (∀ b : manifoldInterior 2 F, p (s b) = b.val) ∧
      ∀ (t : Bundle.Trivialization Interval p) (b : manifoldInterior 2 F),
        b.val ∈ t.baseSet → (t (s b)).2 = ⊥ ∨ (t (s b)).2 = ⊤ := by
  obtain ⟨s, hs, hp, ht⟩ := h
  let j (b : manifoldInterior 2 F) : manifoldInterior 2 (ULift.{v} F) :=
    ⟨⟨b.val⟩, (ulift_mem_manifoldInterior 2 _).mpr b.property⟩
  have hj : Continuous j :=
    (Homeomorph.ulift.symm.continuous.comp continuous_subtype_val).subtype_mk _
  refine ⟨fun b => (s (j b)).down, Homeomorph.ulift.continuous.comp (hs.comp hj), ?_, ?_⟩
  · intro b
    exact congrArg ULift.down (hp (j b))
  · intro t b hb
    exact ht (liftTrivialization t) (j b) hb

end OMA.IntervalBundleProof

namespace OMA.IntervalBundleProof

universe u v

private theorem interiorEndpoint
    {F : Type u} {E : Type v} [TopologicalSpace F] [T2Space F] [SecondCountableTopology F]
    [ChartedSpace HalfPlane F] [TopologicalSpace E] (p : E → F)
    (hBundle : IsIntervalBundle p) (hF : IsOrientable 2 F) (hE : IsOrientable 3 E) :
    ∃ s : manifoldInterior 2 F → E, Continuous s ∧
      (∀ b : manifoldInterior 2 F, p (s b) = b.val) ∧
      ∀ (t : Bundle.Trivialization Interval p) (b : manifoldInterior 2 F),
        b.val ∈ t.baseSet → (t (s b)).2 = ⊥ ∨ (t (s b)).2 = ⊤ := by
  letI : LocallyCompactSpace (EuclideanHalfSpace 2) :=
    (𝓡∂ 2).isClosedEmbedding.locallyCompactSpace
  letI : LocallyCompactSpace F := ChartedSpace.locallyCompactSpace (EuclideanHalfSpace 2) F
  letI : LocallyCompactSpace (ULift.{v} F) :=
    (Homeomorph.ulift : ULift.{v} F ≃ₜ F).isOpenEmbedding.locallyCompactSpace
  have hLift : IsIntervalBundle (liftProjection p) := liftBundle hBundle
  letI : T2Space (ULift.{u} E) := intervalBundle_t2 hLift
  exact descendInteriorEndpoint p
    (orientedEndpoint (orientable_ulift.{u,v} 2 hF) (orientable_ulift.{v,u} 3 hE) hLift)

end OMA.IntervalBundleProof

open OMA.IntervalBundleProof

theorem OMA.solution : type_of% @OMA.S_mo_323574.main := by
  intro F E _ _ _ _ _ p hBundle hF hE
  letI : LocallyCompactSpace (EuclideanHalfSpace 2) :=
    (𝓡∂ 2).isClosedEmbedding.locallyCompactSpace
  letI : LocallyCompactSpace F := ChartedSpace.locallyCompactSpace (EuclideanHalfSpace 2) F
  obtain ⟨s, hs, hp, hEnd⟩ := interiorEndpoint p hBundle hF hE
  obtain ⟨t, ht, hinc⟩ := locallyOrientEndpoints p hBundle s hs hp hEnd
  exact trivializeIncreasing p t (fun b => ⟨b, ht b⟩) hinc
