-- Credit: @longvvy
import OMAReductions.R_opg_which_compact_boundaryless_3_manifolds_embed_smoothly_in_the_4_sphere_R1_H1_R3

namespace Helium3MfldH3

open Manifold Topology Filter Set Metric
open scoped BigOperators ContDiff Manifold RealInnerProductSpace

abbrev E3 := EuclideanSpace ℝ (Fin 3)
abbrev E4 := EuclideanSpace ℝ (Fin 4)
abbrev E5 := EuclideanSpace ℝ (Fin 5)
abbrev S4 := ↥(Metric.sphere (0 : E5) 1)

/-! ## Section 1: Elementary linear algebra in ℝ⁴ (det4, cross3, reflections) -/

/-- Determinant of 4 vectors in `ℝ⁴` placed as columns of a `4 × 4` matrix. -/
def det4 (v₀ v₁ v₂ v₃ : E4) : ℝ :=
  Matrix.det (Matrix.of fun r c : Fin 4 =>
    match c with
    | 0 => v₀.ofLp r
    | 1 => v₁.ofLp r
    | 2 => v₂.ofLp r
    | 3 => v₃.ofLp r)

/-- The 4D ternary cross product of three vectors in `ℝ⁴`, uniquely characterized by
`⟪w, cross3 v₁ v₂ v₃⟫ = det4 w v₁ v₂ v₃`. -/
noncomputable def cross3 (v₁ v₂ v₃ : E4) : E4 :=
  WithLp.toLp 2 fun i =>
    det4 (EuclideanSpace.single i 1) v₁ v₂ v₃

lemma inner_cross3 (w v₁ v₂ v₃ : E4) :
    ⟪w, cross3 v₁ v₂ v₃⟫ = det4 w v₁ v₂ v₃ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct, cross3, det4]
  rw [Matrix.det_succ_column_zero]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hsingle : (Matrix.of fun r c : Fin 4 =>
      match c with
      | 0 => (EuclideanSpace.single i (1 : ℝ)).ofLp r
      | 1 => v₁.ofLp r
      | 2 => v₂.ofLp r
      | 3 => v₃.ofLp r).det =
    (-1) ^ (i : ℕ) *
      ((Matrix.of fun r c : Fin 4 =>
        match c with
        | 0 => w.ofLp r
        | 1 => v₁.ofLp r
        | 2 => v₂.ofLp r
        | 3 => v₃.ofLp r).submatrix i.succAbove Fin.succ).det := by
    rw [Matrix.det_succ_column_zero]
    rw [Finset.sum_eq_single i]
    · simp only [Matrix.of_apply, PiLp.single_apply, if_true, mul_one]
      congr 2
      ext r c
      simp only [Matrix.submatrix_apply, Matrix.of_apply]
      fin_cases c <;> rfl
    · intro j _ hji
      simp [Matrix.of_apply, PiLp.single_apply, hji]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  simp only [Matrix.of_apply]
  rw [hsingle]
  ring

lemma det4_eq_zero_of_col_eq {M : Matrix (Fin 4) (Fin 4) ℝ} {i j : Fin 4}
    (hij : i ≠ j) (hcol : ∀ r, M r i = M r j) : M.det = 0 := by
  rw [← Matrix.det_transpose]
  exact Matrix.det_zero_of_row_eq hij (funext fun r => hcol r)

lemma inner_cross3_eq_zero_1 (v₁ v₂ v₃ : E4) : ⟪v₁, cross3 v₁ v₂ v₃⟫ = 0 := by
  rw [inner_cross3, det4]
  exact det4_eq_zero_of_col_eq (i := 0) (j := 1) (by decide) fun r => rfl

lemma inner_cross3_eq_zero_2 (v₁ v₂ v₃ : E4) : ⟪v₂, cross3 v₁ v₂ v₃⟫ = 0 := by
  rw [inner_cross3, det4]
  exact det4_eq_zero_of_col_eq (i := 0) (j := 2) (by decide) fun r => rfl

lemma inner_cross3_eq_zero_3 (v₁ v₂ v₃ : E4) : ⟪v₃, cross3 v₁ v₂ v₃⟫ = 0 := by
  rw [inner_cross3, det4]
  exact det4_eq_zero_of_col_eq (i := 0) (j := 3) (by decide) fun r => rfl

lemma cross3_ne_zero_of_linearIndependent {v₁ v₂ v₃ : E4}
    (hli : LinearIndependent ℝ ![v₁, v₂, v₃]) : cross3 v₁ v₂ v₃ ≠ 0 := by
  intro hzero
  have hspan : Submodule.span ℝ (Set.range ![v₁, v₂, v₃]) ≠ ⊤ := by
    intro htop
    have hfr := finrank_span_eq_card hli
    rw [htop, finrank_top, finrank_euclideanSpace_fin] at hfr
    norm_num at hfr
  have hne : ∃ w : E4, w ∉ Submodule.span ℝ (Set.range ![v₁, v₂, v₃]) := by
    by_contra h
    push Not at h
    exact hspan (Submodule.ext fun x => ⟨fun _ => trivial, fun _ => h x⟩)
  obtain ⟨w, hw⟩ := hne
  have hli4 : LinearIndependent ℝ ![w, v₁, v₂, v₃] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] at hg
    have hg0 : g 0 = 0 := by
      by_contra h0
      apply hw
      have hw_eq : w = -(g 0)⁻¹ • (g 1 • v₁ + g 2 • v₂ + g 3 • v₃) := by
        have : g 0 • w = -(g 1 • v₁ + g 2 • v₂ + g 3 • v₃) := eq_neg_of_add_eq_zero_left (by abel_nf at hg ⊢; exact hg)
        rw [neg_smul, ← smul_neg, ← this, inv_smul_smul₀ h0]
      rw [hw_eq]
      exact Submodule.smul_mem _ _ (Submodule.add_mem _
        (Submodule.add_mem _
          (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
          (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨2, rfl⟩)))
    rw [hg0, zero_smul, zero_add] at hg
    have hli' := Fintype.linearIndependent_iff.mp hli (fun i => g i.succ)
    have hsum' : ∑ i : Fin 3, g i.succ • ![v₁, v₂, v₃] i = 0 := by
      simpa [Fin.sum_univ_three] using hg
    have hrest := hli' hsum'
    intro i
    fin_cases i
    · exact hg0
    · exact hrest 0
    · exact hrest 1
    · exact hrest 2
  have hdet_zero : det4 w v₁ v₂ v₃ = 0 := by
    rw [← inner_cross3, hzero, inner_zero_right]
  let M : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun r c => (![w, v₁, v₂, v₃] c).ofLp r
  have hMdet : M.det = 0 := by
    rw [← hdet_zero, det4]
    congr 1; ext r c; fin_cases c <;> rfl
  have hker : ¬ Function.Injective M.mulVec := by
    intro hinj
    have hunit : IsUnit M.det := by
      rw [← Matrix.isUnit_iff_isUnit_det]
      exact Matrix.mulVec_injective_iff_isUnit.mp hinj
    exact hunit.ne_zero hMdet
  apply hker
  intro x y hxy
  have hx : M.mulVec (x - y) = 0 := by rw [Matrix.mulVec_sub, hxy, sub_self]
  have hlin : ∑ c : Fin 4, (x - y) c • ![w, v₁, v₂, v₃] c = 0 := by
    ext r
    have hr := congr_fun hx r
    simpa [M, Matrix.mulVec, dotProduct, mul_comm] using hr
  exact sub_eq_zero.mp (funext (Fintype.linearIndependent_iff.mp hli4 (x - y) hlin))

lemma continuousAt_cross3 {X : Type*} [TopologicalSpace X] {f₁ f₂ f₃ : X → E4} {x : X}
    (h₁ : ContinuousAt f₁ x) (h₂ : ContinuousAt f₂ x) (h₃ : ContinuousAt f₃ x) :
    ContinuousAt (fun y => cross3 (f₁ y) (f₂ y) (f₃ y)) x := by
  have hcoord : ∀ (k : Fin 4) (f : X → E4), ContinuousAt f x →
      ContinuousAt (fun y => (f y).ofLp k) x :=
    fun k f hf => (EuclideanSpace.proj k).continuous.continuousAt.comp hf
  have hpi : ContinuousAt (fun y (i : Fin 4) =>
      det4 (EuclideanSpace.single i 1) (f₁ y) (f₂ y) (f₃ y)) x := by
    rw [continuousAt_pi]
    intro i
    simp only [det4]
    have hmat_cont : Continuous (fun M : Fin 4 → Fin 4 → ℝ => (Matrix.of M).det) :=
      Continuous.matrix_det (continuous_pi fun r => continuous_pi fun c =>
        (continuous_apply c).comp (continuous_apply r))
    refine hmat_cont.continuousAt.comp (continuousAt_pi.mpr fun r =>
      continuousAt_pi.mpr fun c => ?_)
    fin_cases c
    · exact continuousAt_const
    · exact hcoord r f₁ h₁
    · exact hcoord r f₂ h₂
    · exact hcoord r f₃ h₃
  exact (PiLp.continuous_toLp 2 (fun _ : Fin 4 => ℝ)).continuousAt.comp hpi

lemma det4_apply_linear_cols (v₀ : E4) (L : E3 →L[ℝ] E4) (A : E3 →L[ℝ] E3) :
    det4 v₀
      (L (A (EuclideanSpace.single 0 1)))
      (L (A (EuclideanSpace.single 1 1)))
      (L (A (EuclideanSpace.single 2 1))) =
    det4 v₀
      (L (EuclideanSpace.single 0 1))
      (L (EuclideanSpace.single 1 1))
      (L (EuclideanSpace.single 2 1)) * A.det := by
  let M : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun r c =>
    match c with
    | 0 => v₀.ofLp r
    | 1 => (L (EuclideanSpace.single 0 1)).ofLp r
    | 2 => (L (EuclideanSpace.single 1 1)).ofLp r
    | 3 => (L (EuclideanSpace.single 2 1)).ofLp r
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  let B3 : Matrix (Fin 3) (Fin 3) ℝ := LinearMap.toMatrix b.toBasis b.toBasis A.toLinearMap
  let B4 : Matrix (Fin 4) (Fin 4) ℝ :=
    Matrix.of fun r c =>
      match r, c with
      | ⟨0, _⟩, ⟨0, _⟩ => 1
      | ⟨0, _⟩, ⟨_ + 1, _⟩ => 0
      | ⟨_ + 1, _⟩, ⟨0, _⟩ => 0
      | ⟨r' + 1, hr⟩, ⟨c' + 1, hc⟩ => B3 ⟨r', by omega⟩ ⟨c', by omega⟩
  have hprod : (Matrix.of fun r c : Fin 4 =>
      match c with
      | 0 => v₀.ofLp r
      | 1 => (L (A (EuclideanSpace.single 0 1))).ofLp r
      | 2 => (L (A (EuclideanSpace.single 1 1))).ofLp r
      | 3 => (L (A (EuclideanSpace.single 2 1))).ofLp r) = M * B4 := by
    ext r c
    fin_cases c
    · simp [M, B4, Matrix.mul_apply, Fin.sum_univ_four]
    · have hA : A (EuclideanSpace.single 0 1) =
          ∑ k : Fin 3, B3 k 0 • EuclideanSpace.single k (1 : ℝ) := by
        simpa [B3, b, LinearMap.toMatrix_apply, EuclideanSpace.basisFun_apply] using
          (b.sum_repr (A (b 0))).symm
      rw [hA, map_sum]
      simp [M, B4, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_three, map_smul, mul_comm]
    · have hA : A (EuclideanSpace.single 1 1) =
          ∑ k : Fin 3, B3 k 1 • EuclideanSpace.single k (1 : ℝ) := by
        simpa [B3, b, LinearMap.toMatrix_apply, EuclideanSpace.basisFun_apply] using
          (b.sum_repr (A (b 1))).symm
      rw [hA, map_sum]
      simp [M, B4, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_three, map_smul, mul_comm]
    · have hA : A (EuclideanSpace.single 2 1) =
          ∑ k : Fin 3, B3 k 2 • EuclideanSpace.single k (1 : ℝ) := by
        simpa [B3, b, LinearMap.toMatrix_apply, EuclideanSpace.basisFun_apply] using
          (b.sum_repr (A (b 2))).symm
      rw [hA, map_sum]
      simp [M, B4, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_three, map_smul, mul_comm]
  have hdetB4 : B4.det = B3.det := by
    rw [Matrix.det_succ_row_zero]
    rw [Finset.sum_eq_single 0]
    · simp only [Fin.val_zero, pow_zero, one_mul, Fin.succAbove_zero]
      have hsub : B4.submatrix Fin.succ Fin.succ = B3 := by
        ext r c; rfl
      rw [show B4 0 0 = 1 from rfl, one_mul, hsub]
    · intro j _ hj0
      have : B4 0 j = 0 := by fin_cases j <;> simp_all [B4]
      simp [this]
    · intro h0; exact absurd (Finset.mem_univ 0) h0
  have hdetB3 : B3.det = A.det := by
    rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix b.toBasis]
  simp only [det4]
  rw [hprod, Matrix.det_mul, hdetB4, hdetB3]

/-- Smooth linear reflection of `ℝ³` flipping coordinate 0 (`det = -1`). -/
noncomputable def reflE3 : E3 ≃L[ℝ] E3 :=
  { toFun := fun x => WithLp.toLp 2 fun i => if i = 0 then -(x.ofLp i) else x.ofLp i
    invFun := fun x => WithLp.toLp 2 fun i => if i = 0 then -(x.ofLp i) else x.ofLp i
    left_inv := fun x => by ext i; by_cases h : i = 0 <;> simp [h]
    right_inv := fun x => by ext i; by_cases h : i = 0 <;> simp [h]
    map_add' := fun x y => by ext i; by_cases h : i = 0 <;> simp [h]; ring
    map_smul' := fun r x => by ext i; by_cases h : i = 0 <;> simp [h]
    continuous_toFun := by
      refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
      by_cases h : i = 0
      · subst h; exact (EuclideanSpace.proj (0 : Fin 3)).continuous.neg
      · simpa [h] using (EuclideanSpace.proj i).continuous
    continuous_invFun := by
      refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
      by_cases h : i = 0
      · subst h; exact (EuclideanSpace.proj (0 : Fin 3)).continuous.neg
      · simpa [h] using (EuclideanSpace.proj i).continuous }

lemma det_reflE3 : reflE3.toContinuousLinearMap.det = -1 := by
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  change LinearMap.det reflE3.toContinuousLinearMap.toLinearMap = -1
  rw [← LinearMap.det_toMatrix b.toBasis]
  let d : Fin 3 → ℝ := fun i => if i = 0 then -1 else 1
  have hM : LinearMap.toMatrix b.toBasis b.toBasis reflE3.toContinuousLinearMap.toLinearMap =
      Matrix.diagonal d := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [LinearMap.toMatrix_apply, b, EuclideanSpace.basisFun_apply, reflE3,
        PiLp.single_apply, Matrix.diagonal, d]
  rw [hM, Matrix.det_diagonal, Fin.prod_univ_three]
  simp only [d, if_true, Fin.isValue, show (1 : Fin 3) ≠ 0 by decide,
    show (2 : Fin 3) ≠ 0 by decide, if_false]
  norm_num

/-! ## Section 2: Compactness of `Realization code` and stereographic reduction to `ℝ⁴` -/

lemma compactSpace_realization (code : ℕ × List (List ℕ)) :
    CompactSpace {x : Fin code.1 → ℝ // (∀ i, 0 ≤ x i) ∧ (∑ i, x i) = 1 ∧
      ∃ simplex ∈ code.2, ∀ i, x i ≠ 0 → i.val ∈ simplex} := by
  let S : Set (Fin code.1 → ℝ) :=
    {x | (∀ i, 0 ≤ x i) ∧ (∑ i, x i) = 1 ∧
      ∃ simplex ∈ code.2, ∀ i, x i ≠ 0 → i.val ∈ simplex}
  have hcomp : IsCompact (Set.univ.pi fun _ : Fin code.1 => Set.Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  have hsub : S ⊆ Set.univ.pi fun _ : Fin code.1 => Set.Icc (0 : ℝ) 1 := by
    intro x hx i _
    exact ⟨hx.1 i, by
      calc x i ≤ ∑ j : Fin code.1, x j :=
            Finset.single_le_sum (fun j _ => hx.1 j) (Finset.mem_univ i)
        _ = 1 := hx.2.1⟩
  have hclosed1 : IsClosed {x : Fin code.1 → ℝ | ∀ i, 0 ≤ x i} := by
    have : {x : Fin code.1 → ℝ | ∀ i, 0 ≤ x i} = ⋂ i : Fin code.1, {x | 0 ≤ x i} := by
      ext x; simp
    rw [this]
    exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
  have hclosed2 : IsClosed {x : Fin code.1 → ℝ | (∑ i, x i) = 1} :=
    isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const
  have hclosed3 : IsClosed {x : Fin code.1 → ℝ |
      ∃ simplex ∈ code.2, ∀ i, x i ≠ 0 → i.val ∈ simplex} := by
    have : {x : Fin code.1 → ℝ | ∃ simplex ∈ code.2, ∀ i, x i ≠ 0 → i.val ∈ simplex} =
        ⋃ simplex ∈ code.2.toFinset, ⋂ i : Fin code.1,
          {x | i.val ∉ simplex → x i = 0} := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, List.mem_toFinset, Set.mem_iInter]
      refine exists_congr fun s => ?_
      constructor
      · rintro ⟨hs, hx⟩; exact ⟨hs, fun i hi => by_contra fun h => hi (hx i h)⟩
      · rintro ⟨hs, hx⟩; exact ⟨hs, fun i hi => by_contra fun h => hi (hx i h)⟩
    rw [this]
    refine isClosed_biUnion_finset fun s _ => isClosed_iInter fun i => ?_
    by_cases hi : i.val ∈ s
    · simp [hi, isClosed_univ]
    · simp [hi]
      exact isClosed_eq (continuous_apply i) continuous_const
  have hS : IsClosed S := hclosed1.inter (hclosed2.inter hclosed3)
  exact isCompact_iff_compactSpace.mp (hcomp.of_isClosed_subset hS hsub)

/-- From a smooth embedding `f : M → S⁴` missing a point `p ∈ S⁴`, stereographic projection
produces a smooth embedding `g : M → ℝ⁴` which is a closed embedding with injective derivative
in every chart. -/
lemma stereographic_embedding {M : Type} [TopologicalSpace M] [CompactSpace M]
    [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M]
    {f : M → S4} (hf : IsSmoothEmbedding (𝓡 3) (𝓡 4) ∞ f)
    {p : S4} (hp : p ∉ Set.range f) :
    ∃ g : M → E4,
      Topology.IsClosedEmbedding g ∧
      ContMDiff (𝓡 3) (𝓡 4) ∞ g ∧
      ∀ (e : OpenPartialHomeomorph M E3), e ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M →
        ∀ y ∈ e.target,
          ContDiffAt ℝ ∞ (g ∘ e.symm) y ∧
          Function.Injective (fderiv ℝ (g ∘ e.symm) y) := by
  have : Fact (Module.finrank ℝ E5 = 4 + 1) := ⟨finrank_euclideanSpace_fin⟩
  let ψ : OpenPartialHomeomorph S4 E4 := chartAt E4 (-p)
  have hψ_src : ψ.source = {p}ᶜ := by
    change (stereographic' 4 (-(-p))).source = {p}ᶜ
    simp
  have hψ_mem : ψ ∈ IsManifold.maximalAtlas (𝓡 4) ∞ S4 :=
    IsManifold.chart_mem_maximalAtlas (-p)
  have hψ_cont : ContMDiffOn (𝓡 4) (𝓡 4) ∞ ψ ψ.source :=
    contMDiffOn_of_mem_maximalAtlas hψ_mem
  have hψ_symm_cont : ContMDiffOn (𝓡 4) (𝓡 4) ∞ ψ.symm ψ.target :=
    contMDiffOn_symm_of_mem_maximalAtlas hψ_mem
  let g : M → E4 := ψ ∘ f
  have hmem_src : ∀ q : M, f q ∈ ψ.source := fun q => by
    rw [hψ_src]
    exact fun h => hp ⟨q, h⟩
  have hg_smooth : ContMDiff (𝓡 3) (𝓡 4) ∞ g := fun q => by
    have hfq : ContMDiffAt (𝓡 3) (𝓡 4) ∞ f q := (hf.isImmersion.isImmersionAt q).contMDiffAt
    have hψq : ContMDiffAt (𝓡 4) (𝓡 4) ∞ ψ (f q) :=
      (hψ_cont (f q) (hmem_src q)).contMDiffAt (ψ.open_source.mem_nhds (hmem_src q))
    exact hψq.comp q hfq
  have hg_inj : Function.Injective g := by
    intro q₁ q₂ h
    have hf_eq : f q₁ = f q₂ := ψ.injOn (hmem_src q₁) (hmem_src q₂) h
    exact hf.isEmbedding.injective hf_eq
  have hg_cemb : Topology.IsClosedEmbedding g :=
    hg_smooth.continuous.isClosedEmbedding hg_inj
  refine ⟨g, hg_cemb, hg_smooth, ?_⟩
  intro e he y hy
  set q : M := e.symm y with hq_def
  have hq_src : q ∈ e.source := e.map_target hy
  have hge_smooth : ContDiffAt ℝ ∞ (g ∘ e.symm) y := by
    have hes : ContMDiffAt (𝓡 3) (𝓡 3) ∞ e.symm y :=
      contMDiffAt_symm_of_mem_maximalAtlas he hy
    have hcomp := (hg_smooth q).comp y hes
    exact hcomp.contDiffAt
  refine ⟨hge_smooth, ?_⟩
  -- Use the immersion normal form at `q`
  let hi := hf.isImmersion.isImmersionAt q
  let dom := hi.domChart
  let cod := hi.codChart
  have hdom_mem : dom ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M := hi.domChart_mem_maximalAtlas
  have hcod_mem : cod ∈ IsManifold.maximalAtlas (𝓡 4) ∞ S4 := hi.codChart_mem_maximalAtlas
  have hq_dom : q ∈ dom.source := hi.mem_domChart_source
  have hfq_cod : f q ∈ cod.source := hi.mem_codChart_source
  -- Transition maps
  let τ : E3 → E3 := dom ∘ e.symm
  let τ_inv : E3 → E3 := e ∘ dom.symm
  let σ : E4 → E4 := ψ ∘ cod.symm
  let σ_inv : E4 → E4 := cod ∘ ψ.symm
  have hτ_diff : DifferentiableAt ℝ τ y := by
    have h1 := contMDiffAt_of_mem_maximalAtlas hdom_mem hq_dom
    have h2 := contMDiffAt_symm_of_mem_maximalAtlas he hy
    exact (h1.comp y h2).contDiffAt.differentiableAt (by simp)
  have hτinv_diff : DifferentiableAt ℝ τ_inv (dom q) := by
    have hdom_y : dom q ∈ dom.target := dom.map_source hq_dom
    have h1 : ContMDiffAt (𝓡 3) (𝓡 3) ∞ e (dom.symm (dom q)) := by
      rw [show dom.symm (dom q) = q from dom.left_inv hq_dom]
      exact contMDiffAt_of_mem_maximalAtlas he hq_src
    have h2 := contMDiffAt_symm_of_mem_maximalAtlas hdom_mem hdom_y
    exact (h1.comp (dom q) h2).contDiffAt.differentiableAt (by simp)
  have hτ_inj : Function.Injective (fderiv ℝ τ y) := by
    have heq : τ_inv ∘ τ =ᶠ[𝓝 y] id := by
      filter_upwards [(e.continuousOn_invFun.continuousAt (e.open_target.mem_nhds hy)).preimage_mem_nhds
        (dom.open_source.mem_nhds hq_dom), e.open_target.mem_nhds hy] with z hz1 hz2
      simp only [Function.comp_apply, τ_inv, τ, id_eq]
      rw [show dom.symm (dom (e.symm z)) = e.symm z from dom.left_inv hz1, e.right_inv hz2]
    have hcomp : fderiv ℝ τ_inv (dom q) ∘L fderiv ℝ τ y = ContinuousLinearMap.id ℝ E3 := by
      have h1 := hτinv_diff.hasFDerivAt.comp y hτ_diff.hasFDerivAt
      rw [heq.hasFDerivAt_iff] at h1
      exact h1.unique (hasFDerivAt_id y)
    intro u₁ u₂ hu
    have h1 : fderiv ℝ τ_inv (dom q) (fderiv ℝ τ y u₁) = fderiv ℝ τ_inv (dom q) (fderiv ℝ τ y u₂) :=
      congr_arg _ hu
    have hl := fun u => congr_fun (congr_arg DFunLike.coe hcomp) u
    simpa [ContinuousLinearMap.comp_apply] using (hl u₁).symm.trans (h1.trans (hl u₂))
  have hσ_diff : DifferentiableAt ℝ σ (cod (f q)) := by
    have hcod_fq : cod (f q) ∈ cod.target := cod.map_source hfq_cod
    have h1 : ContMDiffAt (𝓡 4) (𝓡 4) ∞ ψ (cod.symm (cod (f q))) := by
      rw [show cod.symm (cod (f q)) = f q from cod.left_inv hfq_cod]
      exact contMDiffAt_of_mem_maximalAtlas hψ_mem (hmem_src q)
    have h2 := contMDiffAt_symm_of_mem_maximalAtlas hcod_mem hcod_fq
    exact (h1.comp (cod (f q)) h2).contDiffAt.differentiableAt (by simp)
  have hσinv_diff : DifferentiableAt ℝ σ_inv (g q) := by
    have hgq : g q ∈ ψ.target := ψ.map_source (hmem_src q)
    have h1 : ContMDiffAt (𝓡 4) (𝓡 4) ∞ cod (ψ.symm (g q)) := by
      rw [show ψ.symm (g q) = f q from ψ.left_inv (hmem_src q)]
      exact contMDiffAt_of_mem_maximalAtlas hcod_mem hfq_cod
    have h2 := contMDiffAt_symm_of_mem_maximalAtlas hψ_mem hgq
    exact (h1.comp (g q) h2).contDiffAt.differentiableAt (by simp)
  have hσ_inj : Function.Injective (fderiv ℝ σ (cod (f q))) := by
    have hcod_fq : cod (f q) ∈ cod.target := cod.map_source hfq_cod
    have hσ_eq : σ (cod (f q)) = g q := by
      simp only [σ, Function.comp_apply, g, show cod.symm (cod (f q)) = f q from cod.left_inv hfq_cod]
    have heq : σ_inv ∘ σ =ᶠ[𝓝 (cod (f q))] id := by
      have hcod_symm_eq : cod.symm (cod (f q)) = f q := cod.left_inv hfq_cod
      have hcont : ContinuousAt cod.symm (cod (f q)) :=
        cod.continuousOn_invFun.continuousAt (cod.open_target.mem_nhds hcod_fq)
      have hpre : cod.symm ⁻¹' ψ.source ∈ 𝓝 (cod (f q)) :=
        hcont.preimage_mem_nhds (by
          rw [hcod_symm_eq]; exact ψ.open_source.mem_nhds (hmem_src q))
      filter_upwards [hpre, cod.open_target.mem_nhds hcod_fq] with z hz1 hz2
      simp only [Function.comp_apply, σ_inv, σ, id_eq]
      rw [show ψ.symm (ψ (cod.symm z)) = cod.symm z from ψ.left_inv hz1, cod.right_inv hz2]
    have hcomp : fderiv ℝ σ_inv (g q) ∘L fderiv ℝ σ (cod (f q)) = ContinuousLinearMap.id ℝ E4 := by
      have hd : DifferentiableAt ℝ σ_inv (σ (cod (f q))) := by rwa [hσ_eq]
      have h1 := hd.hasFDerivAt.comp (cod (f q)) hσ_diff.hasFDerivAt
      rw [heq.hasFDerivAt_iff] at h1
      simpa [hσ_eq] using h1.unique (hasFDerivAt_id (cod (f q)))
    intro u₁ u₂ hu
    have h1 : fderiv ℝ σ_inv (g q) (fderiv ℝ σ (cod (f q)) u₁) =
        fderiv ℝ σ_inv (g q) (fderiv ℝ σ (cod (f q)) u₂) := congr_arg _ hu
    have hl := fun u => congr_fun (congr_arg DFunLike.coe hcomp) u
    simpa [ContinuousLinearMap.comp_apply] using (hl u₁).symm.trans (h1.trans (hl u₂))
  let ι : E3 →L[ℝ] E4 := hi.equiv.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ E3 hi.complement)
  have hι_inj : Function.Injective ι :=
    hi.equiv.injective.comp fun u₁ u₂ h => congr_arg Prod.fst h
  have hfeq : g ∘ e.symm =ᶠ[𝓝 y] σ ∘ ι ∘ τ := by
    have hf_cont : ContinuousAt f q := hi.continuousAt
    have he_inv_cont : ContinuousAt e.symm y := e.continuousOn_invFun.continuousAt (e.open_target.mem_nhds hy)
    have h_dom : ∀ᶠ z in 𝓝 y, e.symm z ∈ dom.source :=
      he_inv_cont.preimage_mem_nhds (dom.open_source.mem_nhds hq_dom)
    have h_cod : ∀ᶠ z in 𝓝 y, f (e.symm z) ∈ cod.source :=
      (hf_cont.comp he_inv_cont).preimage_mem_nhds (cod.open_source.mem_nhds hfq_cod)
    filter_upwards [h_dom, h_cod] with z hz_dom hz_cod
    have htz : τ z ∈ dom.target := dom.map_source hz_dom
    have hw := hi.writtenInCharts (by simpa using htz)
    simp only [Function.comp_apply, OpenPartialHomeomorph.extend_coe,
      OpenPartialHomeomorph.extend_coe_symm, modelWithCornersSelf_coe,
      modelWithCornersSelf_coe_symm, id_eq] at hw
    rw [show hi.domChart.symm (τ z) = e.symm z from dom.left_inv hz_dom] at hw
    simp only [Function.comp_apply, g, σ, ι, τ, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.inl_apply, ContinuousLinearEquiv.coe_coe]
    change ψ (f (e.symm z)) = ψ (cod.symm (hi.equiv (τ z, 0)))
    rw [← hw, cod.left_inv hz_cod]
  have hcomp_deriv : fderiv ℝ (g ∘ e.symm) y =
      fderiv ℝ σ (cod (f q)) ∘L ι ∘L fderiv ℝ τ y := by
    have h1 := ι.hasFDerivAt.comp y hτ_diff.hasFDerivAt
    have hι_dom : ι (τ y) = cod (f q) := by
      have htz : τ y ∈ dom.target := dom.map_source hq_dom
      have hw := hi.writtenInCharts (by simpa using htz)
      simp only [Function.comp_apply, OpenPartialHomeomorph.extend_coe,
        OpenPartialHomeomorph.extend_coe_symm, modelWithCornersSelf_coe,
        modelWithCornersSelf_coe_symm, id_eq] at hw
      rw [show hi.domChart.symm (τ y) = q from dom.left_inv hq_dom] at hw
      exact hw.symm
    have h2 : HasFDerivAt (σ ∘ ι ∘ τ) (fderiv ℝ σ (cod (f q)) ∘L ι ∘L fderiv ℝ τ y) y := by
      rw [← hι_dom] at hσ_diff ⊢
      exact hσ_diff.hasFDerivAt.comp y h1
    exact (h2.congr_of_eventuallyEq hfeq).fderiv
  rw [hcomp_deriv]
  exact hσ_inj.comp (hι_inj.comp hτ_inj)

/-! ## Section 3: Tangent spaces, unit normals, local slice charts, and overlap sign constancy -/

section Geometry

variable {M : Type} [TopologicalSpace M] [CompactSpace M]
  [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M]
  {g : M → E4}

abbrev SmoothImmersionClosed (g : M → E4) : Prop :=
  Topology.IsClosedEmbedding g ∧
  ContMDiff (𝓡 3) (𝓡 4) ∞ g ∧
  ∀ (e : OpenPartialHomeomorph M E3), e ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M →
    ∀ y ∈ e.target,
      ContDiffAt ℝ ∞ (g ∘ e.symm) y ∧
      Function.Injective (fderiv ℝ (g ∘ e.symm) y)

noncomputable def tangentAt (g : M → E4) (q : M) : Submodule ℝ E4 :=
  LinearMap.range (fderiv ℝ (g ∘ (chartAt E3 q).symm) (chartAt E3 q q)).toLinearMap

def IsUnitNormal (g : M → E4) (q : M) (v : E4) : Prop :=
  ‖v‖ = 1 ∧ v ∈ (tangentAt g q)ᗮ

noncomputable def grad (φ : E4 → ℝ) (x : E4) : E4 :=
  (InnerProductSpace.toDual ℝ E4).symm (fderiv ℝ φ x)

@[simp]
lemma inner_grad (φ : E4 → ℝ) (x w : E4) : ⟪grad φ x, w⟫ = fderiv ℝ φ x w := by
  simp [grad]

lemma continuousAt_grad {φ : E4 → ℝ} {x : E4} (hφ : ContDiffAt ℝ 1 φ x) :
    ContinuousAt (grad φ) x := by
  have h1 : ContinuousAt (fderiv ℝ φ) x := (hφ.continuousAt_fderiv (by simp))
  exact (InnerProductSpace.toDual ℝ E4).symm.continuous.continuousAt.comp h1

omit [CompactSpace M] in
lemma tangentAt_eq_range_chart (hg : SmoothImmersionClosed g)
    {e : OpenPartialHomeomorph M E3} (he : e ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M)
    {y : E3} (hy : y ∈ e.target) :
    LinearMap.range (fderiv ℝ (g ∘ e.symm) y).toLinearMap = tangentAt g (e.symm y) := by
  set q := e.symm y
  set c := chartAt E3 q
  have hc : c ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M := IsManifold.chart_mem_maximalAtlas q
  have hq_c : q ∈ c.source := mem_chart_source E3 q
  have hq_e : q ∈ e.source := e.map_target hy
  let τ : E3 → E3 := c ∘ e.symm
  let τ_inv : E3 → E3 := e ∘ c.symm
  have hτ_diff : DifferentiableAt ℝ τ y := by
    have h1 := contMDiffAt_of_mem_maximalAtlas hc hq_c
    have h2 := contMDiffAt_symm_of_mem_maximalAtlas he hy
    exact (h1.comp y h2).contDiffAt.differentiableAt (by simp)
  have hτinv_diff : DifferentiableAt ℝ τ_inv (c q) := by
    have hcq : c q ∈ c.target := c.map_source hq_c
    have h1 : ContMDiffAt (𝓡 3) (𝓡 3) ∞ e (c.symm (c q)) := by
      rw [show c.symm (c q) = q from c.left_inv hq_c]
      exact contMDiffAt_of_mem_maximalAtlas he hq_e
    have h2 := contMDiffAt_symm_of_mem_maximalAtlas hc hcq
    exact (h1.comp (c q) h2).contDiffAt.differentiableAt (by simp)
  have hτ_surj : Function.Surjective (fderiv ℝ τ y) := by
    have heq : τ ∘ τ_inv =ᶠ[𝓝 (c q)] id := by
      have hcq : c q ∈ c.target := c.map_source hq_c
      have hsym : c.symm (c q) = q := c.left_inv hq_c
      have hpre : c.symm ⁻¹' e.source ∈ 𝓝 (c q) :=
        (c.continuousOn_invFun.continuousAt (c.open_target.mem_nhds hcq)).preimage_mem_nhds
          (by change e.source ∈ 𝓝 (c.symm (c q)); rw [hsym]; exact e.open_source.mem_nhds hq_e)
      filter_upwards [hpre, c.open_target.mem_nhds hcq] with z hz1 hz2
      simp only [Function.comp_apply, τ, τ_inv, id_eq]
      rw [show e.symm (e (c.symm z)) = c.symm z from e.left_inv hz1, c.right_inv hz2]
    have hcomp : fderiv ℝ τ y ∘L fderiv ℝ τ_inv (c q) = ContinuousLinearMap.id ℝ E3 := by
      have hty : τ_inv (c q) = y := by
        simp only [τ_inv, Function.comp_apply, show c.symm (c q) = q from c.left_inv hq_c, q, e.right_inv hy]
      have hd : DifferentiableAt ℝ τ (τ_inv (c q)) := by rwa [hty]
      have h1 := hd.hasFDerivAt.comp (c q) hτinv_diff.hasFDerivAt
      rw [heq.hasFDerivAt_iff] at h1
      simpa [hty] using h1.unique (hasFDerivAt_id (c q))
    intro u
    exact ⟨fderiv ℝ τ_inv (c q) u, by
      have := congr_fun (congr_arg DFunLike.coe hcomp) u
      simpa [ContinuousLinearMap.comp_apply] using this⟩
  have hge_eq : g ∘ e.symm =ᶠ[𝓝 y] (g ∘ c.symm) ∘ τ := by
    filter_upwards [(e.continuousOn_invFun.continuousAt (e.open_target.mem_nhds hy)).preimage_mem_nhds
      (c.open_source.mem_nhds hq_c)] with z hz
    simp only [Function.comp_apply, τ, show c.symm (c (e.symm z)) = e.symm z from c.left_inv hz]
  have hgc_diff : DifferentiableAt ℝ (g ∘ c.symm) (c q) :=
    (hg.2.2 c hc (c q) (c.map_source hq_c)).1.differentiableAt (by simp)
  have hderiv : fderiv ℝ (g ∘ e.symm) y = fderiv ℝ (g ∘ c.symm) (c q) ∘L fderiv ℝ τ y := by
    have h1 := hgc_diff.hasFDerivAt.comp y hτ_diff.hasFDerivAt
    exact (h1.congr_of_eventuallyEq hge_eq).fderiv
  rw [hderiv, tangentAt]
  ext w
  simp only [LinearMap.mem_range, ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply]
  constructor
  · rintro ⟨u, hu⟩; exact ⟨fderiv ℝ τ y u, hu⟩
  · rintro ⟨v, hv⟩
    obtain ⟨u, rfl⟩ := hτ_surj v
    exact ⟨u, hv⟩

omit [CompactSpace M] in
lemma finrank_tangentAt (hg : SmoothImmersionClosed g) (q : M) :
    Module.finrank ℝ (tangentAt g q) = 3 := by
  have hc : chartAt E3 q ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M := IsManifold.chart_mem_maximalAtlas q
  have hq : chartAt E3 q q ∈ (chartAt E3 q).target := (chartAt E3 q).map_source (mem_chart_source E3 q)
  have hinj := (hg.2.2 _ hc _ hq).2
  rw [tangentAt, LinearMap.finrank_range_of_inj hinj, finrank_euclideanSpace_fin]

omit [CompactSpace M] in
lemma finrank_orthogonal_tangentAt (hg : SmoothImmersionClosed g) (q : M) :
    Module.finrank ℝ (tangentAt g q)ᗮ = 1 := by
  have hadd := Submodule.finrank_add_finrank_orthogonal (tangentAt g q)
  rw [finrank_tangentAt hg q, finrank_euclideanSpace_fin] at hadd
  omega

omit [CompactSpace M] in
lemma eq_smul_of_mem_orthogonal_tangentAt (hg : SmoothImmersionClosed g) {q : M}
    {v₁ v₂ : E4} (hv₁ : v₁ ∈ (tangentAt g q)ᗮ) (hv₁_ne : v₁ ≠ 0) (hv₂ : v₂ ∈ (tangentAt g q)ᗮ) :
    ∃ c : ℝ, v₂ = c • v₁ := by
  have hle : Submodule.span ℝ {v₁} ≤ (tangentAt g q)ᗮ :=
    Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv₁)
  have hfr : Module.finrank ℝ (Submodule.span ℝ {v₁}) = Module.finrank ℝ (tangentAt g q)ᗮ := by
    rw [finrank_span_singleton hv₁_ne, finrank_orthogonal_tangentAt hg q]
  have heq : Submodule.span ℝ {v₁} = (tangentAt g q)ᗮ :=
    Submodule.eq_of_le_of_finrank_eq hle hfr
  rw [← heq, Submodule.mem_span_singleton] at hv₂
  obtain ⟨c, hc⟩ := hv₂
  exact ⟨c, hc.symm⟩

omit [CompactSpace M] in
lemma unitNormal_eq_or_neg (hg : SmoothImmersionClosed g) {q : M}
    {v₁ v₂ : E4} (h₁ : IsUnitNormal g q v₁) (h₂ : IsUnitNormal g q v₂) :
    v₂ = v₁ ∨ v₂ = -v₁ := by
  have hv₁_ne : v₁ ≠ 0 := fun h => by have := h₁.1; simp [h] at this
  obtain ⟨c, hc⟩ := eq_smul_of_mem_orthogonal_tangentAt hg h₁.2 hv₁_ne h₂.2
  have habs : |c| = 1 := by
    have := h₂.1
    rw [hc, norm_smul, h₁.1, mul_one, Real.norm_eq_abs] at this
    exact this
  rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp habs with rfl | rfl
  · left; simp [hc]
  · right; simp [hc]

noncomputable def chartCross (g : M → E4) (e : OpenPartialHomeomorph M E3) (y : E3) : E4 :=
  let L := fderiv ℝ (g ∘ e.symm) y
  cross3 (L (EuclideanSpace.single 0 1)) (L (EuclideanSpace.single 1 1))
    (L (EuclideanSpace.single 2 1))

noncomputable def chartNormal (g : M → E4) (e : OpenPartialHomeomorph M E3) (y : E3) : E4 :=
  ‖chartCross g e y‖⁻¹ • chartCross g e y

omit [CompactSpace M] [IsManifold (𝓡 3) ∞ M] in
lemma chartCross_ne_zero (hg : SmoothImmersionClosed g)
    {e : OpenPartialHomeomorph M E3} (he : e ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M)
    {y : E3} (hy : y ∈ e.target) :
    chartCross g e y ≠ 0 := by
  apply cross3_ne_zero_of_linearIndependent
  have hinj : Function.Injective (fderiv ℝ (g ∘ e.symm) y).toLinearMap := (hg.2.2 e he y hy).2
  have hb : LinearIndependent ℝ (fun i : Fin 3 => (EuclideanSpace.basisFun (Fin 3) ℝ) i) :=
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.linearIndependent
  have hmap := hb.map' (fderiv ℝ (g ∘ e.symm) y).toLinearMap (LinearMap.ker_eq_bot.mpr hinj)
  have heq_f : (![(fderiv ℝ (g ∘ e.symm) y) (EuclideanSpace.single 0 1),
      (fderiv ℝ (g ∘ e.symm) y) (EuclideanSpace.single 1 1),
      (fderiv ℝ (g ∘ e.symm) y) (EuclideanSpace.single 2 1)] : Fin 3 → E4) =
    (fun i : Fin 3 => (fderiv ℝ (g ∘ e.symm) y) ((EuclideanSpace.basisFun (Fin 3) ℝ) i)) := by
    ext i; fin_cases i <;> simp [EuclideanSpace.basisFun_apply]
  rw [heq_f]
  exact hmap

omit [CompactSpace M] in
lemma isUnitNormal_chartNormal (hg : SmoothImmersionClosed g)
    {e : OpenPartialHomeomorph M E3} (he : e ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M)
    {y : E3} (hy : y ∈ e.target) :
    IsUnitNormal g (e.symm y) (chartNormal g e y) := by
  have hne : chartCross g e y ≠ 0 := chartCross_ne_zero hg he hy
  refine ⟨?_, ?_⟩
  · simp [chartNormal, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne)]
  · rw [← tangentAt_eq_range_chart hg he hy, Submodule.mem_orthogonal]
    intro w hw
    obtain ⟨u, rfl⟩ := hw
    have hu : u = ∑ i : Fin 3, u.ofLp i • EuclideanSpace.single i (1 : ℝ) := by
      ext j
      simp [Pi.single_apply]
    simp only [ContinuousLinearMap.coe_coe, chartNormal, inner_smul_right]
    suffices ⟪(fderiv ℝ (g ∘ e.symm) y) u, chartCross g e y⟫ = 0 by simp [this]
    rw [hu, map_sum, sum_inner]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [map_smul, inner_smul_left]
    fin_cases i
    · simp [chartCross, inner_cross3_eq_zero_1]
    · simp [chartCross, inner_cross3_eq_zero_2]
    · simp [chartCross, inner_cross3_eq_zero_3]

omit [CompactSpace M] [IsManifold (𝓡 3) ∞ M] in
lemma continuousOn_chartNormal (hg : SmoothImmersionClosed g)
    {e : OpenPartialHomeomorph M E3} (he : e ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M) :
    ContinuousOn (chartNormal g e) e.target := by
  have hcross : ContinuousOn (chartCross g e) e.target := by
    intro y hy
    have hL : ContinuousAt (fderiv ℝ (g ∘ e.symm)) y :=
      (hg.2.2 e he y hy).1.continuousAt_fderiv (by simp)
    have hcol : ∀ k : Fin 3, ContinuousAt (fun z => fderiv ℝ (g ∘ e.symm) z (EuclideanSpace.single k 1)) y :=
      fun k => (ContinuousLinearMap.apply ℝ E4 (EuclideanSpace.single k 1)).continuous.continuousAt.comp hL
    exact (continuousAt_cross3 (hcol 0) (hcol 1) (hcol 2)).continuousWithinAt
  intro y hy
  have hne : ‖chartCross g e y‖ ≠ 0 := norm_ne_zero_iff.mpr (chartCross_ne_zero hg he hy)
  exact ((hcross y hy).norm.inv₀ hne).smul (hcross y hy)

omit [CompactSpace M] in
lemma exists_unitNormal (hg : SmoothImmersionClosed g) (q : M) :
    ∃ v : E4, IsUnitNormal g q v := by
  set e := chartAt E3 q
  have he : e ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M := IsManifold.chart_mem_maximalAtlas q
  have hy : e q ∈ e.target := e.map_source (mem_chart_source E3 q)
  refine ⟨chartNormal g e (e q), ?_⟩
  simpa [e.left_inv (mem_chart_source E3 q)] using isUnitNormal_chartNormal hg he hy

/-- Local slice chart around `g q` in `ℝ⁴`. -/
structure SliceChart (g : M → E4) (q : M) where
  W : Set E4
  φ : E4 → ℝ
  n : E4
  ε : ℝ
  hε : 0 < ε
  hn : IsUnitNormal g q n
  mem_W : g q ∈ W
  isOpen_W : IsOpen W
  contDiffAt_φ : ∀ x ∈ W, ContDiffAt ℝ 1 φ x
  zero_iff : ∀ x ∈ W, x ∈ Set.range g ↔ φ x = 0
  deriv_ne_zero : ∀ x ∈ W, fderiv ℝ φ x ≠ 0
  line_eq : ∀ t ∈ Ioo (-ε) ε, φ (g q + t • n) = t
  deriv_n : ∀ z ∈ W, z ∈ Set.range g → fderiv ℝ φ z n = 1
  grad_orth : ∀ z ∈ W, ∀ q', g q' = z → grad φ z ∈ (tangentAt g q')ᗮ
  local_fiber : ∀ z ∈ W, z ∈ Set.range g → ∀ V, IsOpen V → z ∈ V →
    ∃ U, IsOpen U ∧ z ∈ U ∧ U ⊆ V ∩ W ∧
      ∀ x ∈ U, ∃ (z' : E4) (t : ℝ), z' ∈ V ∩ W ∩ Set.range g ∧
        x = z' + t • n ∧ φ x = t ∧
        (∀ s, |s| ≤ |t| → z' + s • n ∈ V ∩ W)

/-- If `F : E3 × ℝ → E4` is smooth at `p` with injective derivative `fderiv ℝ F p`, and `H` is an
`OpenPartialHomeomorph` agreeing with `F` on `H.source` with `p ∈ H.source`, then `H.symm` is `C¹`
at `H p`. -/
lemma contDiffAt_one_symm_of_inj_fderiv
    {F : E3 × ℝ → E4} {H : OpenPartialHomeomorph (E3 × ℝ) E4} {p : E3 × ℝ}
    (hp : p ∈ H.source) (hcoe : (H : E3 × ℝ → E4) = F)
    (hFsmooth : ContDiffAt ℝ ∞ F p) (hinj : Function.Injective (fderiv ℝ F p)) :
    ContDiffAt ℝ 1 H.symm (H p) := by
  have hfr : Module.finrank ℝ (E3 × ℝ) = Module.finrank ℝ E4 := by
    simp [Module.finrank_prod]
  have hbij : Function.Bijective (fderiv ℝ F p) :=
    ⟨hinj, LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfr |>.mp hinj⟩
  let dFp : (E3 × ℝ) ≃L[ℝ] E4 :=
    (LinearEquiv.ofBijective (fderiv ℝ F p).toLinearMap hbij).toContinuousLinearEquiv
  have hfd : HasFDerivAt H dFp.toContinuousLinearMap p := by
    rw [hcoe]
    exact (hFsmooth.differentiableAt (by simp)).hasFDerivAt
  have hcd : ContDiffAt ℝ 1 H p := by
    rw [hcoe]
    exact hFsmooth.of_le (by simp)
  have hlim : H.symm (H p) = p := H.left_inv hp
  exact H.contDiffAt_symm (H.map_source hp) (by rwa [hlim]) (by rwa [hlim])

omit [CompactSpace M] [IsManifold (𝓡 3) ∞ M] in
private lemma slice_F_smooth (hg : SmoothImmersionClosed g)
    {e : OpenPartialHomeomorph M E3} (he : e ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M)
    (n : E4) {p : E3 × ℝ} (hp : p.1 ∈ e.target) :
    ContDiffAt ℝ ∞ (fun p : E3 × ℝ => g (e.symm p.1) + p.2 • n) p := by
  have h1 : ContDiffAt ℝ ∞ (fun p : E3 × ℝ => g (e.symm p.1)) p :=
    (hg.2.2 e he p.1 hp).1.comp p contDiffAt_fst
  have h2 : ContDiffAt ℝ ∞ (fun p : E3 × ℝ => p.2 • n) p :=
    contDiffAt_snd.smul contDiffAt_const
  exact h1.add h2

omit [CompactSpace M] [IsManifold (𝓡 3) ∞ M] in
private lemma slice_F_deriv (hg : SmoothImmersionClosed g)
    {e : OpenPartialHomeomorph M E3} (he : e ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M)
    (n : E4) {p : E3 × ℝ} (hp : p.1 ∈ e.target) :
    HasFDerivAt (fun p : E3 × ℝ => g (e.symm p.1) + p.2 • n)
      ((fderiv ℝ (g ∘ e.symm) p.1).comp (ContinuousLinearMap.fst ℝ E3 ℝ) +
        (ContinuousLinearMap.snd ℝ E3 ℝ).smulRight n) p := by
  have h1 : HasFDerivAt (fun p : E3 × ℝ => g (e.symm p.1))
      ((fderiv ℝ (g ∘ e.symm) p.1).comp (ContinuousLinearMap.fst ℝ E3 ℝ)) p :=
    ((hg.2.2 e he p.1 hp).1.differentiableAt (by simp)).hasFDerivAt.comp p
      (ContinuousLinearMap.fst ℝ E3 ℝ).hasFDerivAt
  have h2 : HasFDerivAt (fun p : E3 × ℝ => p.2 • n)
      ((ContinuousLinearMap.snd ℝ E3 ℝ).smulRight n) p :=
    (ContinuousLinearMap.snd ℝ E3 ℝ).hasFDerivAt.smul_const n
  exact h1.add h2

omit [CompactSpace M] [IsManifold (𝓡 3) ∞ M] in
private lemma slice_det_open (hg : SmoothImmersionClosed g)
    {e : OpenPartialHomeomorph M E3} (he : e ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M)
    (n : E4) :
    IsOpen {p : E3 × ℝ | p.1 ∈ e.target ∧
      det4 n (fderiv ℝ (g ∘ e.symm) p.1 (EuclideanSpace.single 0 1))
        (fderiv ℝ (g ∘ e.symm) p.1 (EuclideanSpace.single 1 1))
        (fderiv ℝ (g ∘ e.symm) p.1 (EuclideanSpace.single 2 1)) ≠ 0} := by
  rw [isOpen_iff_mem_nhds]
  rintro ⟨y, t⟩ ⟨hy, hdet⟩
  have h1 : ∀ᶠ p : E3 × ℝ in 𝓝 (y, t), p.1 ∈ e.target :=
    continuous_fst.continuousAt.preimage_mem_nhds (e.open_target.mem_nhds hy)
  have hL : ContinuousAt (fun p : E3 × ℝ => fderiv ℝ (g ∘ e.symm) p.1) (y, t) :=
    ((hg.2.2 e he y hy).1.continuousAt_fderiv (by simp)).comp continuous_fst.continuousAt
  have hcol : ∀ k : Fin 3, ContinuousAt
      (fun p : E3 × ℝ => fderiv ℝ (g ∘ e.symm) p.1 (EuclideanSpace.single k 1)) (y, t) :=
    fun k => (ContinuousLinearMap.apply ℝ E4 (EuclideanSpace.single k 1)).continuous.continuousAt.comp hL
  have hdet_cont : ContinuousAt (fun p : E3 × ℝ =>
      det4 n (fderiv ℝ (g ∘ e.symm) p.1 (EuclideanSpace.single 0 1))
        (fderiv ℝ (g ∘ e.symm) p.1 (EuclideanSpace.single 1 1))
        (fderiv ℝ (g ∘ e.symm) p.1 (EuclideanSpace.single 2 1))) (y, t) := by
    have heq : ∀ p : E3 × ℝ,
        det4 n (fderiv ℝ (g ∘ e.symm) p.1 (EuclideanSpace.single 0 1))
          (fderiv ℝ (g ∘ e.symm) p.1 (EuclideanSpace.single 1 1))
          (fderiv ℝ (g ∘ e.symm) p.1 (EuclideanSpace.single 2 1)) =
        ⟪n, cross3 (fderiv ℝ (g ∘ e.symm) p.1 (EuclideanSpace.single 0 1))
          (fderiv ℝ (g ∘ e.symm) p.1 (EuclideanSpace.single 1 1))
          (fderiv ℝ (g ∘ e.symm) p.1 (EuclideanSpace.single 2 1))⟫ :=
      fun p => (inner_cross3 _ _ _ _).symm
    simp_rw [heq]
    exact continuousAt_const.inner (continuousAt_cross3 (hcol 0) (hcol 1) (hcol 2))
  filter_upwards [h1, hdet_cont.eventually_ne hdet] with p hp1 hp2
  exact ⟨hp1, hp2⟩

omit [CompactSpace M] [IsManifold (𝓡 3) ∞ M] in
private lemma slice_dF_inj_of_det (hg : SmoothImmersionClosed g)
    {e : OpenPartialHomeomorph M E3} (he : e ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M)
    (n : E4) {p : E3 × ℝ} (hp : p.1 ∈ e.target)
    (hdet : det4 n (fderiv ℝ (g ∘ e.symm) p.1 (EuclideanSpace.single 0 1))
      (fderiv ℝ (g ∘ e.symm) p.1 (EuclideanSpace.single 1 1))
      (fderiv ℝ (g ∘ e.symm) p.1 (EuclideanSpace.single 2 1)) ≠ 0) :
    Function.Injective (fderiv ℝ (fun p : E3 × ℝ => g (e.symm p.1) + p.2 • n) p) := by
  rw [(slice_F_deriv hg he n hp).fderiv]
  rw [injective_iff_map_eq_zero]
  rintro ⟨u, s⟩ h
  change fderiv ℝ (g ∘ e.symm) p.1 u + s • n = 0 at h
  have hu : u = ∑ i : Fin 3, u.ofLp i • EuclideanSpace.single i (1 : ℝ) := by
    ext j; simp [Pi.single_apply]
  have hs0 : s = 0 := by
    have hi : ⟪fderiv ℝ (g ∘ e.symm) p.1 u + s • n, chartCross g e p.1⟫ = 0 := by
      rw [h, inner_zero_left]
    have hperp : ⟪fderiv ℝ (g ∘ e.symm) p.1 u, chartCross g e p.1⟫ = 0 := by
      rw [hu, map_sum, sum_inner]
      apply Finset.sum_eq_zero
      intro i _
      rw [map_smul, inner_smul_left]
      fin_cases i
      · simp [chartCross, inner_cross3_eq_zero_1]
      · simp [chartCross, inner_cross3_eq_zero_2]
      · simp [chartCross, inner_cross3_eq_zero_3]
    rw [inner_add_left, hperp, zero_add, inner_smul_left] at hi
    have hnc : ⟪n, chartCross g e p.1⟫ ≠ 0 := by
      change ⟪n, cross3 _ _ _⟫ ≠ 0
      rw [inner_cross3]; exact hdet
    simpa [hnc] using hi
  have hu0 : u = 0 := by
    rw [hs0, zero_smul, add_zero] at h
    exact (hg.2.2 e he p.1 hp).2 (by simpa using h)
  ext <;> simp [hu0, hs0]

omit [CompactSpace M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M] in
private lemma slice_local_fiber_aux
    {e : OpenPartialHomeomorph M E3} {H : OpenPartialHomeomorph (E3 × ℝ) E4}
    {n : E4} {y₀ : E3} {ρ₀ : ℝ} (hρ₀_pos : 0 < ρ₀)
    {W₁ W₂ : Set E4} (hW₁_open : IsOpen W₁) (hW₂_open : IsOpen W₂)
    (hW₁_eq : W₁ = H '' (Metric.ball y₀ ρ₀ ×ˢ Ioo (-ρ₀) ρ₀))
    (hW₂_eq : g ⁻¹' W₂ = e.symm '' Metric.ball y₀ ρ₀)
    (hH_coe : (H : E3 × ℝ → E4) = fun p => g (e.symm p.1) + p.2 • n)
    (hbox_sub : ∀ p ∈ Metric.ball y₀ ρ₀ ×ˢ Ioo (-ρ₀) ρ₀, p ∈ H.source) :
    let W := W₁ ∩ W₂
    let φ : E4 → ℝ := fun x => (H.symm x).2
    ∀ z ∈ W, z ∈ Set.range g → ∀ V, IsOpen V → z ∈ V →
      ∃ U, IsOpen U ∧ z ∈ U ∧ U ⊆ V ∩ W ∧
        ∀ x ∈ U, ∃ (z' : E4) (t : ℝ), z' ∈ V ∩ W ∩ Set.range g ∧
          x = z' + t • n ∧ φ x = t ∧
          (∀ s, |s| ≤ |t| → z' + s • n ∈ V ∩ W) := by
  intro W φ z hz hz_range V hV_open hz_V
  have hW_open : IsOpen W := hW₁_open.inter hW₂_open
  have hz₁ : z ∈ H '' (Metric.ball y₀ ρ₀ ×ˢ Ioo (-ρ₀) ρ₀) := hW₁_eq ▸ hz.1
  obtain ⟨p, hp, hHp⟩ := hz₁
  have hp_src : p ∈ H.source := hbox_sub p hp
  have hp2 : p.2 = 0 := by
    obtain ⟨q', hq'⟩ := hz_range
    have hq'_mem : q' ∈ e.symm '' Metric.ball y₀ ρ₀ := by
      rw [← hW₂_eq]; change g q' ∈ W₂; rw [hq']; exact hz.2
    obtain ⟨y', hy', rfl⟩ := hq'_mem
    have hmem : (y', (0 : ℝ)) ∈ H.source :=
      hbox_sub (y', 0) ⟨hy', ⟨neg_lt_zero.mpr hρ₀_pos, hρ₀_pos⟩⟩
    have : p = (y', 0) := H.injOn hp_src hmem (by rw [hHp, ← hq', hH_coe]; simp)
    rw [this]
  have hopen_pre' : IsOpen (H.source ∩ H ⁻¹' (V ∩ W)) :=
    H.continuousOn_toFun.isOpen_inter_preimage H.open_source (hV_open.inter hW_open)
  have hbox_pre : IsOpen ((Metric.ball y₀ ρ₀ ×ˢ Ioo (-ρ₀) ρ₀) ∩ (H.source ∩ H ⁻¹' (V ∩ W))) :=
    (Metric.isOpen_ball.prod isOpen_Ioo).inter hopen_pre'
  have hp_mem : p ∈ (Metric.ball y₀ ρ₀ ×ˢ Ioo (-ρ₀) ρ₀) ∩ (H.source ∩ H ⁻¹' (V ∩ W)) :=
    ⟨hp, hp_src, by change H p ∈ V ∩ W; rw [hHp]; exact ⟨hz_V, hz⟩⟩
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hbox_pre p hp_mem
  have hrect : Metric.ball p.1 δ ×ˢ Ioo (-δ) δ ⊆
      (Metric.ball y₀ ρ₀ ×ˢ Ioo (-ρ₀) ρ₀) ∩ (H.source ∩ H ⁻¹' (V ∩ W)) := by
    intro ⟨y', s⟩ ⟨hy', hs⟩
    apply hδ_sub
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨Metric.mem_ball.mp hy', by simpa [hp2, Real.dist_eq, abs_lt] using hs⟩
  let U : Set E4 := H '' (Metric.ball p.1 δ ×ˢ Ioo (-δ) δ)
  have hU_open : IsOpen U :=
    H.isOpen_image_of_subset_source (Metric.isOpen_ball.prod isOpen_Ioo)
      (hrect.trans (Set.inter_subset_right.trans Set.inter_subset_left))
  have hz_U : z ∈ U :=
    ⟨p, ⟨Metric.mem_ball_self hδ_pos, by rw [hp2]; exact ⟨neg_lt_zero.mpr hδ_pos, hδ_pos⟩⟩, hHp⟩
  have hU_sub : U ⊆ V ∩ W := by
    rintro x ⟨p', hp', rfl⟩
    exact (hrect hp').2.2
  have hU_prop : ∀ x ∈ U, ∃ (z' : E4) (t : ℝ), z' ∈ V ∩ W ∩ Set.range g ∧
      x = z' + t • n ∧ φ x = t ∧ (∀ s, |s| ≤ |t| → z' + s • n ∈ V ∩ W) := by
    rintro x ⟨⟨y', t⟩, ⟨hy', ht⟩, rfl⟩
    have ht_abs : |t| < δ := abs_lt.mpr ht
    have h0_mem := hrect (show (y', (0 : ℝ)) ∈ Metric.ball p.1 δ ×ˢ Ioo (-δ) δ from
      ⟨hy', ⟨neg_lt_zero.mpr hδ_pos, hδ_pos⟩⟩)
    have ht_mem := hrect (show (y', t) ∈ Metric.ball p.1 δ ×ˢ Ioo (-δ) δ from ⟨hy', ht⟩)
    let z' : E4 := g (e.symm y')
    have hz'_VW : z' ∈ V ∩ W := by
      have := h0_mem.2.2
      rw [hH_coe] at this
      simpa [z'] using this
    have hz'_r : z' ∈ Set.range g := ⟨e.symm y', rfl⟩
    have hx_eq : H (y', t) = z' + t • n := by
      rw [hH_coe]
    have hφx : φ (H (y', t)) = t := by
      change (H.symm (H (y', t))).2 = t
      rw [H.left_inv ht_mem.2.1]
    have hseg : ∀ s, |s| ≤ |t| → z' + s • n ∈ V ∩ W := by
      intro s hs
      have hs_mem := hrect (show (y', s) ∈ Metric.ball p.1 δ ×ˢ Ioo (-δ) δ from
        ⟨hy', abs_lt.mp (lt_of_le_of_lt hs ht_abs)⟩)
      have := hs_mem.2.2
      rw [hH_coe] at this
      simpa [z'] using this
    exact ⟨z', t, ⟨hz'_VW, hz'_r⟩, hx_eq, hφx, hseg⟩
  exact ⟨U, hU_open, hz_U, hU_sub, hU_prop⟩

omit [CompactSpace M] in
private lemma slice_build_of_homeomorph (hg : SmoothImmersionClosed g)
    {q : M} {n : E4} (hn : IsUnitNormal g q n)
    {e : OpenPartialHomeomorph M E3} (he : e ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M)
    (hq_src : q ∈ e.source)
    {H : OpenPartialHomeomorph (E3 × ℝ) E4}
    (hy₀_mem_H : (e q, (0 : ℝ)) ∈ H.source)
    (hH_coe : (H : E3 × ℝ → E4) = fun p => g (e.symm p.1) + p.2 • n)
    (hdet_at0 : det4 n (fderiv ℝ (g ∘ e.symm) (e q) (EuclideanSpace.single 0 1))
      (fderiv ℝ (g ∘ e.symm) (e q) (EuclideanSpace.single 1 1))
      (fderiv ℝ (g ∘ e.symm) (e q) (EuclideanSpace.single 2 1)) ≠ 0) :
    Nonempty (SliceChart g q) := by
  let y₀ : E3 := e q
  have hy₀ : y₀ ∈ e.target := e.map_source hq_src
  let F : E3 × ℝ → E4 := fun p => g (e.symm p.1) + p.2 • n
  have hH_app : ∀ p, H p = F p := fun p => congr_fun hH_coe p
  have hH_gq : F (y₀, 0) = g q := by
    change g (e.symm (e q)) + (0 : ℝ) • n = g q
    rw [e.left_inv hq_src, zero_smul, add_zero]
  let Bopen : Set (E3 × ℝ) := H.source ∩ {p | p.1 ∈ e.target ∧
    det4 n (fderiv ℝ (g ∘ e.symm) p.1 (EuclideanSpace.single 0 1))
      (fderiv ℝ (g ∘ e.symm) p.1 (EuclideanSpace.single 1 1))
      (fderiv ℝ (g ∘ e.symm) p.1 (EuclideanSpace.single 2 1)) ≠ 0}
  have hBopen : IsOpen Bopen := H.open_source.inter (slice_det_open hg he n)
  have hBmem : (y₀, (0 : ℝ)) ∈ Bopen := ⟨hy₀_mem_H, hy₀, hdet_at0⟩
  obtain ⟨ρ₀, hρ₀_pos, hρ₀_sub⟩ := Metric.isOpen_iff.mp hBopen (y₀, 0) hBmem
  have hbox_sub : Metric.ball y₀ ρ₀ ×ˢ Ioo (-ρ₀) ρ₀ ⊆ Bopen := by
    intro ⟨y, t⟩ ⟨hy, ht⟩
    apply hρ₀_sub
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨Metric.mem_ball.mp hy, by simpa [Real.dist_eq, abs_lt] using ht⟩
  let W₁ : Set E4 := H '' (Metric.ball y₀ ρ₀ ×ˢ Ioo (-ρ₀) ρ₀)
  have hW₁_open : IsOpen W₁ :=
    H.isOpen_image_of_subset_source (Metric.isOpen_ball.prod isOpen_Ioo)
      (hbox_sub.trans Set.inter_subset_left)
  have hball_sub_tgt : Metric.ball y₀ ρ₀ ⊆ e.target := fun y hy =>
    (hbox_sub (show (y, (0 : ℝ)) ∈ Metric.ball y₀ ρ₀ ×ˢ Ioo (-ρ₀) ρ₀ from
      ⟨hy, ⟨neg_lt_zero.mpr hρ₀_pos, hρ₀_pos⟩⟩)).2.1
  have hU₀_open : IsOpen (e.symm '' Metric.ball y₀ ρ₀) :=
    e.symm.isOpen_image_of_subset_source Metric.isOpen_ball hball_sub_tgt
  obtain ⟨W₂, hW₂_open, hW₂_eq⟩ := hg.1.toIsEmbedding.isInducing.isOpen_iff.mp hU₀_open
  let W : Set E4 := W₁ ∩ W₂
  let φ : E4 → ℝ := fun x => (H.symm x).2
  have hW_open : IsOpen W := hW₁_open.inter hW₂_open
  have hgq_W₁ : g q ∈ W₁ := by
    have hpt : H (y₀, 0) = g q := by rw [hH_app]; exact hH_gq
    exact ⟨(y₀, 0), ⟨Metric.mem_ball_self hρ₀_pos, neg_lt_zero.mpr hρ₀_pos, hρ₀_pos⟩, hpt⟩
  have hgq_W₂ : g q ∈ W₂ := by
    change q ∈ g ⁻¹' W₂
    rw [hW₂_eq]
    exact ⟨y₀, Metric.mem_ball_self hρ₀_pos, e.left_inv hq_src⟩
  have hHsymm_smooth : ∀ x ∈ W₁, ContDiffAt ℝ 1 H.symm x := by
    rintro x ⟨p, hp, rfl⟩
    have hpB := hbox_sub hp
    exact contDiffAt_one_symm_of_inj_fderiv hpB.1 hH_coe (slice_F_smooth hg he n hpB.2.1)
      (slice_dF_inj_of_det hg he n hpB.2.1 hpB.2.2)
  have hφ_deriv_comp : ∀ x ∈ W₁,
      fderiv ℝ φ x ∘L fderiv ℝ F (H.symm x) = ContinuousLinearMap.snd ℝ E3 ℝ := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := hx
    have hpB := hbox_sub hp
    have hpx : H.symm (H p) = p := H.left_inv hpB.1
    rw [hpx]
    have h1 : DifferentiableAt ℝ φ (H p) :=
      (contDiffAt_snd.comp (H p) (hHsymm_smooth (H p) ⟨p, hp, rfl⟩)).differentiableAt (by simp)
    have h2 : HasFDerivAt F (fderiv ℝ F p) p :=
      ((slice_F_smooth hg he n hpB.2.1).differentiableAt (by simp)).hasFDerivAt
    have hcomp : HasFDerivAt (φ ∘ F) (fderiv ℝ φ (H p) ∘L fderiv ℝ F p) p := by
      have h1' : HasFDerivAt φ (fderiv ℝ φ (H p)) (F p) := by
        rw [← hH_app p]; exact h1.hasFDerivAt
      exact h1'.comp p h2
    have heq : φ ∘ F =ᶠ[𝓝 p] Prod.snd := by
      filter_upwards [H.open_source.mem_nhds hpB.1] with p' hp'
      change (H.symm (F p')).2 = p'.2
      rw [← hH_app p', H.left_inv hp']
    rw [heq.hasFDerivAt_iff] at hcomp
    exact hcomp.unique (ContinuousLinearMap.snd ℝ E3 ℝ).hasFDerivAt
  have h_contDiffAt_φ : ∀ x ∈ W, ContDiffAt ℝ 1 φ x :=
    fun x hx => contDiffAt_snd.comp x (hHsymm_smooth x hx.1)
  have h_zero_iff : ∀ x ∈ W, x ∈ Set.range g ↔ φ x = 0 := by
    intro x hx
    constructor
    · rintro ⟨q', rfl⟩
      have hq'_mem : q' ∈ e.symm '' Metric.ball y₀ ρ₀ := by
        rw [← hW₂_eq]; exact hx.2
      obtain ⟨y', hy', rfl⟩ := hq'_mem
      have hmem : (y', (0 : ℝ)) ∈ H.source :=
        (hbox_sub (show (y', (0 : ℝ)) ∈ Metric.ball y₀ ρ₀ ×ˢ Ioo (-ρ₀) ρ₀ from
          ⟨hy', ⟨neg_lt_zero.mpr hρ₀_pos, hρ₀_pos⟩⟩)).1
      change (H.symm (g (e.symm y'))).2 = 0
      have hpt : g (e.symm y') = H (y', 0) := by rw [hH_app]; simp [F]
      rw [hpt, H.left_inv hmem]
    · intro hφ0
      obtain ⟨p, hp, rfl⟩ := hx.1
      have hpx : H.symm (H p) = p := H.left_inv (hbox_sub hp).1
      have hp2 : p.2 = 0 := by simpa [φ, hpx] using hφ0
      exact ⟨e.symm p.1, by simp [hH_coe, hp2]⟩
  have h_deriv_ne_zero : ∀ x ∈ W, fderiv ℝ φ x ≠ 0 := by
    intro x hx hzero
    have := hφ_deriv_comp x hx.1
    rw [hzero, ContinuousLinearMap.zero_comp] at this
    have := congr_fun (congr_arg DFunLike.coe this) (0, 1)
    simp at this
  have h_line_eq : ∀ t ∈ Ioo (-ρ₀) ρ₀, φ (g q + t • n) = t := by
    intro t ht
    have hmem : (y₀, t) ∈ H.source := (hbox_sub ⟨Metric.mem_ball_self hρ₀_pos, ht⟩).1
    have hpt : g q + t • n = H (y₀, t) := by rw [hH_app]; simp [F, y₀, e.left_inv hq_src]
    rw [hpt]
    change (H.symm (H (y₀, t))).2 = t
    rw [H.left_inv hmem]
  have h_deriv_n : ∀ z ∈ W, z ∈ Set.range g → fderiv ℝ φ z n = 1 := by
    intro z hz _
    obtain ⟨p, hp, hHp⟩ := hz.1
    have hpB := hbox_sub hp
    have hpx : H.symm z = p := by rw [← hHp, H.left_inv hpB.1]
    have hcomp := hφ_deriv_comp z hz.1
    rw [hpx] at hcomp
    have hval := congr_fun (congr_arg DFunLike.coe hcomp) (0, 1)
    have hFd := congr_fun (congr_arg DFunLike.coe (slice_F_deriv hg he n hpB.2.1).fderiv) (0, 1)
    change fderiv ℝ φ z (fderiv ℝ F p (0, 1)) = 1 at hval
    change fderiv ℝ F p (0, 1) = fderiv ℝ (g ∘ e.symm) p.1 0 + (1 : ℝ) • n at hFd
    simp only [map_zero, zero_add, one_smul] at hFd
    rw [hFd] at hval
    exact hval
  have h_grad_orth : ∀ z ∈ W, ∀ q', g q' = z → grad φ z ∈ (tangentAt g q')ᗮ := by
    intro z hz q' hq'
    obtain ⟨p, hp, hHp⟩ := hz.1
    have hpB := hbox_sub hp
    have hpx : H.symm z = p := by rw [← hHp, H.left_inv hpB.1]
    have hp2 : p.2 = 0 := by
      have hφ0 : φ z = 0 := by
        have hq'_mem : q' ∈ e.symm '' Metric.ball y₀ ρ₀ := by
          rw [← hW₂_eq]; change g q' ∈ W₂; rw [hq']; exact hz.2
        obtain ⟨y', hy', hy'eq⟩ := hq'_mem
        have hmem : (y', (0 : ℝ)) ∈ H.source :=
          (hbox_sub (show (y', (0 : ℝ)) ∈ Metric.ball y₀ ρ₀ ×ˢ Ioo (-ρ₀) ρ₀ from
            ⟨hy', ⟨neg_lt_zero.mpr hρ₀_pos, hρ₀_pos⟩⟩)).1
        have hz_eq : z = H (y', 0) := by
          rw [hH_coe, ← hq', ← hy'eq]; change g (e.symm y') = g (e.symm y') + (0 : ℝ) • n; simp
        rw [← hHp] at hz_eq
        have hp_eq : p = (y', 0) := H.injOn hpB.1 hmem hz_eq
        change (H.symm z).2 = 0
        rw [hpx, hp_eq]
      simpa [φ, hpx] using hφ0
    have hq'_eq : q' = e.symm p.1 := by
      apply hg.1.injective
      rw [hq', ← hHp, hH_coe]
      change g (e.symm p.1) + p.2 • n = g (e.symm p.1)
      rw [hp2, zero_smul, add_zero]
    rw [hq'_eq, ← tangentAt_eq_range_chart hg he hpB.2.1, Submodule.mem_orthogonal]
    intro w hw
    obtain ⟨u, rfl⟩ := hw
    rw [real_inner_comm, inner_grad]
    have hcomp := hφ_deriv_comp z hz.1
    rw [hpx] at hcomp
    have hval := congr_fun (congr_arg DFunLike.coe hcomp) (u, 0)
    have hFd := congr_fun (congr_arg DFunLike.coe (slice_F_deriv hg he n hpB.2.1).fderiv) (u, 0)
    change fderiv ℝ φ z (fderiv ℝ F p (u, 0)) = 0 at hval
    change fderiv ℝ F p (u, 0) = fderiv ℝ (g ∘ e.symm) p.1 u + (0 : ℝ) • n at hFd
    simp only [zero_smul, add_zero] at hFd
    rw [hFd] at hval
    exact hval
  have h_local_fiber :=
    slice_local_fiber_aux (g := g) hρ₀_pos hW₁_open hW₂_open rfl hW₂_eq hH_coe
      (fun p hp => (hbox_sub hp).1)
  exact ⟨{
    W := W
    φ := φ
    n := n
    ε := ρ₀
    hε := hρ₀_pos
    hn := hn
    mem_W := ⟨hgq_W₁, hgq_W₂⟩
    isOpen_W := hW_open
    contDiffAt_φ := h_contDiffAt_φ
    zero_iff := h_zero_iff
    deriv_ne_zero := h_deriv_ne_zero
    line_eq := h_line_eq
    deriv_n := h_deriv_n
    grad_orth := h_grad_orth
    local_fiber := h_local_fiber
  }⟩

omit [CompactSpace M] in
lemma exists_sliceChart (hg : SmoothImmersionClosed g) (q : M) :
    Nonempty (SliceChart g q) := by
  obtain ⟨n, hn⟩ := exists_unitNormal hg q
  set e := chartAt E3 q
  have he : e ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M := IsManifold.chart_mem_maximalAtlas q
  have hq_src : q ∈ e.source := mem_chart_source E3 q
  set y₀ : E3 := e q
  have hy₀ : y₀ ∈ e.target := e.map_source hq_src
  let F : E3 × ℝ → E4 := fun p => g (e.symm p.1) + p.2 • n
  have hdet_at0 : det4 n (fderiv ℝ (g ∘ e.symm) y₀ (EuclideanSpace.single 0 1))
      (fderiv ℝ (g ∘ e.symm) y₀ (EuclideanSpace.single 1 1))
      (fderiv ℝ (g ∘ e.symm) y₀ (EuclideanSpace.single 2 1)) ≠ 0 := by
    rw [← inner_cross3]
    change ⟪n, chartCross g e y₀⟫ ≠ 0
    have hne : chartCross g e y₀ ≠ 0 := chartCross_ne_zero hg he hy₀
    have hcn : IsUnitNormal g q (chartNormal g e y₀) := by
      have := isUnitNormal_chartNormal hg he hy₀
      rwa [show e.symm y₀ = q from e.left_inv hq_src] at this
    have hval : ⟪n, chartCross g e y₀⟫ = ‖chartCross g e y₀‖ * ⟪n, chartNormal g e y₀⟫ := by
      simp [chartNormal, inner_smul_right]
      field_simp [norm_ne_zero_iff.mpr hne]
    rw [hval]
    rcases unitNormal_eq_or_neg hg hcn hn with heq | heq
    · rw [heq, real_inner_self_eq_norm_sq, hcn.1]; positivity
    · rw [heq, inner_neg_left, real_inner_self_eq_norm_sq, hcn.1]; simp [norm_ne_zero_iff.mpr hne]
  have hdF₀_inj : Function.Injective (fderiv ℝ F (y₀, 0)) :=
    slice_dF_inj_of_det hg he n hy₀ hdet_at0
  have hdF₀_bij : Function.Bijective (fderiv ℝ F (y₀, 0)) := by
    have hfr : Module.finrank ℝ (E3 × ℝ) = Module.finrank ℝ E4 := by
      simp [Module.finrank_prod]
    exact ⟨hdF₀_inj, LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfr |>.mp hdF₀_inj⟩
  have hH_ex : ∃ H : OpenPartialHomeomorph (E3 × ℝ) E4,
      (y₀, (0 : ℝ)) ∈ H.source ∧ (H : E3 × ℝ → E4) = F := by
    let dF₀_equiv : (E3 × ℝ) ≃L[ℝ] E4 :=
      (LinearEquiv.ofBijective (fderiv ℝ F (y₀, 0)).toLinearMap hdF₀_bij).toContinuousLinearEquiv
    have hdF₀_strict : HasStrictFDerivAt F dF₀_equiv.toContinuousLinearMap (y₀, 0) :=
      ((slice_F_smooth hg he n hy₀).hasStrictFDerivAt (by simp))
    exact ⟨hdF₀_strict.toOpenPartialHomeomorph F,
      hdF₀_strict.mem_toOpenPartialHomeomorph_source,
      hdF₀_strict.toOpenPartialHomeomorph_coe⟩
  obtain ⟨H, hy₀_mem_H, hH_coe⟩ := hH_ex
  exact slice_build_of_homeomorph hg hn he hq_src hy₀_mem_H hH_coe hdet_at0

omit [CompactSpace M] in
/-- **Key overlap sign constancy lemma**: On any connected set `C ⊆ S₁.W ∩ S₂.W`, the sign
comparison between two slice charts agrees everywhere (both off `Set.range g` via `φ₁ * φ₂`,
and on `Set.range g` via `⟪grad φ₁, grad φ₂⟫`). -/
lemma overlap_sign_const (hg : SmoothImmersionClosed g)
    {q₁ q₂ : M} (S₁ : SliceChart g q₁) (S₂ : SliceChart g q₂)
    {C : Set E4} (hC_conn : IsConnected C) (hC_sub : C ⊆ S₁.W ∩ S₂.W) :
    ∀ x y, x ∈ C → y ∈ C →
      haveI := Classical.propDecidable
      (if x ∈ Set.range g then decide (0 < ⟪grad S₁.φ x, grad S₂.φ x⟫)
        else decide (0 < S₁.φ x * S₂.φ x)) =
      (if y ∈ Set.range g then decide (0 < ⟪grad S₁.φ y, grad S₂.φ y⟫)
        else decide (0 < S₁.φ y * S₂.φ y)) := by
  classical
  let σ : E4 → Bool := fun x =>
    if x ∈ Set.range g then decide (0 < ⟪grad S₁.φ x, grad S₂.φ x⟫)
    else decide (0 < S₁.φ x * S₂.φ x)
  have hlc : IsLocallyConstant (fun x : C => σ x.1) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    rintro ⟨x, hx⟩
    have hx1 : x ∈ S₁.W := (hC_sub hx).1
    have hx2 : x ∈ S₂.W := (hC_sub hx).2
    by_cases hxr : x ∈ Set.range g
    · obtain ⟨q', hq'⟩ := hxr
      have hgrad1_orth : grad S₁.φ x ∈ (tangentAt g q')ᗮ := S₁.grad_orth x hx1 q' hq'
      have hgrad2_orth : grad S₂.φ x ∈ (tangentAt g q')ᗮ := S₂.grad_orth x hx2 q' hq'
      have hgrad1_ne : grad S₁.φ x ≠ 0 := by
        intro h; apply S₁.deriv_ne_zero x hx1
        ext w; rw [← inner_grad, h, inner_zero_left]; rfl
      have hgrad2_ne : grad S₂.φ x ≠ 0 := by
        intro h; apply S₂.deriv_ne_zero x hx2
        ext w; rw [← inner_grad, h, inner_zero_left]; rfl
      obtain ⟨c, hc⟩ := eq_smul_of_mem_orthogonal_tangentAt hg hgrad2_orth hgrad2_ne hgrad1_orth
      have hc_ne : c ≠ 0 := fun h => hgrad1_ne (by simp [hc, h])
      have hS2_n : fderiv ℝ S₂.φ x S₂.n = 1 := S₂.deriv_n x hx2 ⟨q', hq'⟩
      have hdir1_eq : fderiv ℝ S₁.φ x S₂.n = c := by
        rw [← inner_grad, hc, inner_smul_left, inner_grad, hS2_n]; simp
      have hinner_eq : ⟪grad S₁.φ x, grad S₂.φ x⟫ = c * ‖grad S₂.φ x‖ ^ 2 := by
        rw [hc, inner_smul_left, real_inner_self_eq_norm_sq]; simp
      have hpos_iff : 0 < ⟪grad S₁.φ x, grad S₂.φ x⟫ ↔ 0 < fderiv ℝ S₁.φ x S₂.n := by
        rw [hinner_eq, hdir1_eq]
        have hsq : 0 < ‖grad S₂.φ x‖ ^ 2 := by positivity
        exact ⟨fun h => by nlinarith, fun h => by nlinarith⟩
      have hdir_cont : ContinuousAt (fun w => fderiv ℝ S₁.φ w S₂.n) x :=
        (ContinuousLinearMap.apply ℝ ℝ S₂.n).continuous.continuousAt.comp
          ((S₁.contDiffAt_φ x hx1).continuousAt_fderiv (by simp))
      have hinner_cont : ContinuousAt (fun w => ⟪grad S₁.φ w, grad S₂.φ w⟫) x :=
        (continuousAt_grad (S₁.contDiffAt_φ x hx1)).inner (continuousAt_grad (S₂.contDiffAt_φ x hx2))
      have hdir_ne : fderiv ℝ S₁.φ x S₂.n ≠ 0 := by rwa [hdir1_eq]
      have hinner_ne : ⟪grad S₁.φ x, grad S₂.φ x⟫ ≠ 0 := by
        rw [hinner_eq]; exact mul_ne_zero hc_ne (by positivity)
      have hev_V : ∀ᶠ w in 𝓝 x, w ∈ S₁.W ∩ S₂.W ∧
          (0 < fderiv ℝ S₁.φ w S₂.n ↔ 0 < fderiv ℝ S₁.φ x S₂.n) ∧
          (0 < ⟪grad S₁.φ w, grad S₂.φ w⟫ ↔ 0 < ⟪grad S₁.φ x, grad S₂.φ x⟫) := by
        have h1 : ∀ᶠ w in 𝓝 x, w ∈ S₁.W ∩ S₂.W := (S₁.isOpen_W.inter S₂.isOpen_W).mem_nhds ⟨hx1, hx2⟩
        have h2 : ∀ᶠ w in 𝓝 x, 0 < fderiv ℝ S₁.φ w S₂.n ↔ 0 < fderiv ℝ S₁.φ x S₂.n := by
          rcases lt_or_gt_of_ne hdir_ne with hlt | hgt
          · filter_upwards [hdir_cont.eventually (gt_mem_nhds hlt)] with w hw
            constructor <;> intro h <;> linarith
          · filter_upwards [hdir_cont.eventually (lt_mem_nhds hgt)] with w hw
            constructor <;> intro h <;> linarith
        have h3 : ∀ᶠ w in 𝓝 x, 0 < ⟪grad S₁.φ w, grad S₂.φ w⟫ ↔ 0 < ⟪grad S₁.φ x, grad S₂.φ x⟫ := by
          rcases lt_or_gt_of_ne hinner_ne with hlt | hgt
          · filter_upwards [hinner_cont.eventually (gt_mem_nhds hlt)] with w hw
            constructor <;> intro h <;> linarith
          · filter_upwards [hinner_cont.eventually (lt_mem_nhds hgt)] with w hw
            constructor <;> intro h <;> linarith
        exact h1.and (h2.and h3)
      obtain ⟨V, hV_sub, hV_open, hx_V⟩ := _root_.mem_nhds_iff.mp hev_V
      obtain ⟨U, hU_open, hx_U, hU_sub, hU_fib⟩ := S₂.local_fiber x hx2 ⟨q', hq'⟩ V hV_open hx_V
      have hU_nhds : ∀ᶠ y : C in 𝓝 ⟨x, hx⟩, y.1 ∈ U :=
        continuous_subtype_val.continuousAt.preimage_mem_nhds (hU_open.mem_nhds hx_U)
      filter_upwards [hU_nhds] with ⟨y, hy⟩ hy_U
      change σ y = σ x
      have hy_V : y ∈ V := (hU_sub hy_U).1
      have hxr' : x ∈ Set.range g := ⟨q', hq'⟩
      simp only [σ, hxr', if_true]
      by_cases hyr : y ∈ Set.range g
      · simp only [hyr, if_true, decide_eq_decide]
        exact (hV_sub hy_V).2.2
      · simp only [hyr, if_false, decide_eq_decide]
        obtain ⟨z', t, hz', hyt, hφ2, hseg⟩ := hU_fib y hy_U
        have ht_ne : t ≠ 0 := by
          intro h0; apply hyr; rw [hyt, h0, zero_smul, add_zero]; exact hz'.2
        have hφ1_z' : S₁.φ z' = 0 := (S₁.zero_iff z' (hV_sub hz'.1.1).1.1).mp hz'.2
        let h : ℝ → ℝ := fun s => S₁.φ (z' + s • S₂.n)
        have hderiv : ∀ s, |s| ≤ |t| → HasDerivAt h (fderiv ℝ S₁.φ (z' + s • S₂.n) S₂.n) s := by
          intro s hs
          have hmem : z' + s • S₂.n ∈ S₁.W := (hV_sub (hseg s hs).1).1.1
          have hφd := (S₁.contDiffAt_φ _ hmem).differentiableAt (by simp)
          have hline : HasDerivAt (fun s : ℝ => z' + s • S₂.n) S₂.n s := by
            simpa using ((hasDerivAt_id s).smul_const S₂.n).const_add z'
          exact hφd.hasFDerivAt.comp_hasDerivAt s hline
        have hprod_pos : 0 < S₁.φ y * S₂.φ y ↔ 0 < fderiv ℝ S₁.φ x S₂.n := by
          rw [hφ2, hyt]
          rcases lt_or_gt_of_ne ht_ne with ht_neg | ht_pos
          · have hcont_Icc : ContinuousOn h (Icc t 0) :=
              fun s hs => (hderiv s (by rw [abs_of_neg ht_neg, abs_of_nonpos hs.2]; linarith [hs.1])).continuousAt.continuousWithinAt
            obtain ⟨θ, hθ, hθ_eq⟩ := exists_hasDerivAt_eq_slope h (fun s => fderiv ℝ S₁.φ (z' + s • S₂.n) S₂.n)
              ht_neg hcont_Icc (fun s hs => hderiv s (by rw [abs_of_neg ht_neg, abs_of_neg hs.2]; linarith [hs.1]))
            have hθ_V : z' + θ • S₂.n ∈ V := (hseg θ (by rw [abs_of_neg ht_neg, abs_of_neg hθ.2]; linarith [hθ.1])).1
            have hval : h t = t * fderiv ℝ S₁.φ (z' + θ • S₂.n) S₂.n := by
              have h0 : h 0 = 0 := by simpa [h] using hφ1_z'
              rw [h0, zero_sub, zero_sub, neg_div_neg_eq] at hθ_eq
              field_simp [ht_ne] at hθ_eq
              linarith
            have : h t * t = t ^ 2 * fderiv ℝ S₁.φ (z' + θ • S₂.n) S₂.n := by rw [hval]; ring
            change 0 < h t * t ↔ _
            rw [this]
            have ht2 : 0 < t ^ 2 := by positivity
            exact ⟨fun hp => (hV_sub hθ_V).2.1.mp (by nlinarith),
              fun hp => mul_pos ht2 ((hV_sub hθ_V).2.1.mpr hp)⟩
          · have hcont_Icc : ContinuousOn h (Icc 0 t) :=
              fun s hs => (hderiv s (by rw [abs_of_pos ht_pos, abs_of_nonneg hs.1]; linarith [hs.2])).continuousAt.continuousWithinAt
            obtain ⟨θ, hθ, hθ_eq⟩ := exists_hasDerivAt_eq_slope h (fun s => fderiv ℝ S₁.φ (z' + s • S₂.n) S₂.n)
              ht_pos hcont_Icc (fun s hs => hderiv s (by rw [abs_of_pos ht_pos, abs_of_pos hs.1]; linarith [hs.2]))
            have hθ_V : z' + θ • S₂.n ∈ V := (hseg θ (by rw [abs_of_pos ht_pos, abs_of_pos hθ.1]; linarith [hθ.2])).1
            have hval : h t = t * fderiv ℝ S₁.φ (z' + θ • S₂.n) S₂.n := by
              have h0 : h 0 = 0 := by simpa [h] using hφ1_z'
              rw [h0, sub_zero, sub_zero] at hθ_eq
              field_simp [ht_ne] at hθ_eq
              linarith
            have : h t * t = t ^ 2 * fderiv ℝ S₁.φ (z' + θ • S₂.n) S₂.n := by rw [hval]; ring
            change 0 < h t * t ↔ _
            rw [this]
            have ht2 : 0 < t ^ 2 := by positivity
            exact ⟨fun hp => (hV_sub hθ_V).2.1.mp (by nlinarith),
              fun hp => mul_pos ht2 ((hV_sub hθ_V).2.1.mpr hp)⟩
        exact hprod_pos.trans hpos_iff.symm
    · -- Off `Set.range g`: `φ₁ * φ₂` is continuous and nonzero
      have hne1 : S₁.φ x ≠ 0 := fun h => hxr ((S₁.zero_iff x hx1).mpr h)
      have hne2 : S₂.φ x ≠ 0 := fun h => hxr ((S₂.zero_iff x hx2).mpr h)
      have hprod_ne : S₁.φ x * S₂.φ x ≠ 0 := mul_ne_zero hne1 hne2
      have hcont : ContinuousAt (fun w => S₁.φ w * S₂.φ w) x :=
        (S₁.contDiffAt_φ x hx1).continuousAt.mul (S₂.contDiffAt_φ x hx2).continuousAt
      have hev : ∀ᶠ y : C in 𝓝 ⟨x, hx⟩, y.1 ∉ Set.range g ∧
          (0 < S₁.φ y.1 * S₂.φ y.1 ↔ 0 < S₁.φ x * S₂.φ x) := by
        have h1 : ∀ᶠ w in 𝓝 x, w ∉ Set.range g := hg.1.isClosed_range.isOpen_compl.mem_nhds hxr
        have h2 : ∀ᶠ w in 𝓝 x, 0 < S₁.φ w * S₂.φ w ↔ 0 < S₁.φ x * S₂.φ x := by
          rcases lt_or_gt_of_ne hprod_ne with hlt | hgt
          · filter_upwards [hcont.eventually (gt_mem_nhds hlt)] with w hw
            constructor <;> intro h <;> linarith
          · filter_upwards [hcont.eventually (lt_mem_nhds hgt)] with w hw
            constructor <;> intro h <;> linarith
        exact (continuous_subtype_val.continuousAt (x := ⟨x, hx⟩)).eventually (h1.and h2)
      filter_upwards [hev] with ⟨y, hy⟩ ⟨hyr, hiff⟩
      simp only [σ, hxr, hyr, if_false, decide_eq_decide]
      exact hiff
  intro x y hx hy
  have : PreconnectedSpace C := isPreconnected_iff_preconnectedSpace.mp hC_conn.isPreconnected
  have heq := hlc.apply_eq_of_preconnectedSpace ⟨x, hx⟩ ⟨y, hy⟩
  simpa [σ] using heq

/-! ## Section 4: Global continuous unit normal implies `SmoothlyOrientable` -/

lemma isManifold_of_compat {M : Type} [TopologicalSpace M] (c : ChartedSpace E3 M)
    (hcompat : ∀ e ∈ c.atlas, ∀ e' ∈ c.atlas, e.symm.trans e' ∈ contDiffGroupoid ∞ (𝓡 3)) :
    letI := c; IsManifold (𝓡 3) ∞ M := by
  let := c
  have : HasGroupoid M (contDiffGroupoid ∞ (𝓡 3)) :=
    { compatible := fun he he' => hcompat _ he _ he' }
  exact ⟨⟩

omit [CompactSpace M] in
lemma smoothlyOrientable_of_global_normal (hg : SmoothImmersionClosed g)
    (ν : M → E4) (hν_cont : Continuous ν) (hν_norm : ∀ q, IsUnitNormal g q (ν q)) :
    ∃ c : ChartedSpace E3 M,
      (letI := c; IsManifold (𝓡 3) ∞ M) ∧
        ∀ e ∈ c.atlas, ∀ e' ∈ c.atlas,
          ∀ y ∈ (OpenPartialHomeomorph.trans e.symm e').source,
            0 < ContinuousLinearMap.det
              (fderiv ℝ ((OpenPartialHomeomorph.trans e.symm e') : E3 → E3) y) := by
  classical
  -- Step 1: For each `q : M`, build a ball-restricted chart `e_q` whose target is a connected open ball
  -- and on which `det4 (ν (e_q.symm y)) (∂₀) (∂₁) (∂₂) > 0` everywhere.
  have hbuild : ∀ q : M, ∃ e : OpenPartialHomeomorph M E3,
      q ∈ e.source ∧
      e ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M ∧
      ∀ y ∈ e.target,
        0 < det4 (ν (e.symm y))
          (fderiv ℝ (g ∘ e.symm) y (EuclideanSpace.single 0 1))
          (fderiv ℝ (g ∘ e.symm) y (EuclideanSpace.single 1 1))
          (fderiv ℝ (g ∘ e.symm) y (EuclideanSpace.single 2 1)) := by
    intro q
    set c := chartAt E3 q
    have hc : c ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M := IsManifold.chart_mem_maximalAtlas q
    have hq_c : q ∈ c.source := mem_chart_source E3 q
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp c.open_target (c q) (c.map_source hq_c)
    let e₀ : OpenPartialHomeomorph M E3 := c.restr (c.symm '' Metric.ball (c q) r)
    have he₀_target : e₀.target = Metric.ball (c q) r := by
      have hopen : IsOpen (c.symm '' Metric.ball (c q) r) :=
        c.symm.isOpen_image_of_subset_source Metric.isOpen_ball hr_sub
      ext y
      simp only [e₀, OpenPartialHomeomorph.restr_target, Set.mem_inter_iff, Set.mem_preimage]
      rw [hopen.interior_eq]
      constructor
      · rintro ⟨hy, z, hz, hzy⟩
        have hz_eq : z = y := by
          have := congr_arg c hzy
          rwa [c.right_inv (hr_sub hz), c.right_inv hy] at this
        rwa [← hz_eq]
      · intro hy
        exact ⟨hr_sub hy, y, hy, rfl⟩
    have hq_e₀ : q ∈ e₀.source := by
      refine ⟨hq_c, ?_⟩
      have hopen : IsOpen (c.symm '' Metric.ball (c q) r) :=
        c.symm.isOpen_image_of_subset_source Metric.isOpen_ball hr_sub
      rw [hopen.interior_eq]
      exact ⟨c q, Metric.mem_ball_self hr_pos, c.left_inv hq_c⟩
    have he₀_mem : e₀ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M := by
      rw [IsManifold.mem_maximalAtlas_iff_contMDiffOn]
      refine ⟨(contMDiffOn_of_mem_maximalAtlas hc).mono (fun x hx => hx.1),
        (contMDiffOn_symm_of_mem_maximalAtlas hc).mono (fun y hy => hy.1)⟩
    let d₀ : E3 → ℝ := fun y =>
      det4 (ν (e₀.symm y))
        (fderiv ℝ (g ∘ e₀.symm) y (EuclideanSpace.single 0 1))
        (fderiv ℝ (g ∘ e₀.symm) y (EuclideanSpace.single 1 1))
        (fderiv ℝ (g ∘ e₀.symm) y (EuclideanSpace.single 2 1))
    have hd₀_cont : ContinuousOn d₀ e₀.target := by
      intro y hy
      have hν_y : ContinuousAt (fun z => ν (e₀.symm z)) y :=
        hν_cont.continuousAt.comp (e₀.continuousOn_invFun.continuousAt (e₀.open_target.mem_nhds hy))
      have hL : ContinuousAt (fderiv ℝ (g ∘ e₀.symm)) y :=
        (hg.2.2 e₀ he₀_mem y hy).1.continuousAt_fderiv (by simp)
      have hcol : ∀ k : Fin 3, ContinuousAt
          (fun z => fderiv ℝ (g ∘ e₀.symm) z (EuclideanSpace.single k 1)) y :=
        fun k => (ContinuousLinearMap.apply ℝ E4 (EuclideanSpace.single k 1)).continuous.continuousAt.comp hL
      have hcd : ContinuousAt d₀ y := by
        have hd₀_eq : d₀ = fun z => ⟪ν (e₀.symm z), cross3
            (fderiv ℝ (g ∘ e₀.symm) z (EuclideanSpace.single 0 1))
            (fderiv ℝ (g ∘ e₀.symm) z (EuclideanSpace.single 1 1))
            (fderiv ℝ (g ∘ e₀.symm) z (EuclideanSpace.single 2 1))⟫ :=
          funext fun z => (inner_cross3 _ _ _ _).symm
        rw [hd₀_eq]
        exact hν_y.inner (continuousAt_cross3 (hcol 0) (hcol 1) (hcol 2))
      exact hcd.continuousWithinAt
    have hd₀_ne : ∀ y ∈ e₀.target, d₀ y ≠ 0 := by
      intro y hy
      have hcn := isUnitNormal_chartNormal hg he₀_mem hy
      have hcc_ne := chartCross_ne_zero hg he₀_mem hy
      have hval : d₀ y = ‖chartCross g e₀ y‖ * ⟪ν (e₀.symm y), chartNormal g e₀ y⟫ := by
        change det4 _ _ _ _ = _
        rw [← inner_cross3]
        change ⟪ν (e₀.symm y), chartCross g e₀ y⟫ = _
        simp only [chartNormal, inner_smul_right]
        field_simp [norm_ne_zero_iff.mpr hcc_ne]
      rw [hval]
      rcases unitNormal_eq_or_neg hg hcn (hν_norm (e₀.symm y)) with heq | heq
      · rw [heq, real_inner_self_eq_norm_sq, hcn.1]; positivity
      · rw [heq, inner_neg_left, real_inner_self_eq_norm_sq, hcn.1]; simp [norm_ne_zero_iff.mpr hcc_ne]
    have hconn : IsPreconnected e₀.target := by
      rw [he₀_target]
      exact (convex_ball (c q) r).isPreconnected
    have hsign_const : (∀ y ∈ e₀.target, 0 < d₀ y) ∨ (∀ y ∈ e₀.target, d₀ y < 0) := by
      have hq_t : c q ∈ e₀.target := by rw [he₀_target]; exact Metric.mem_ball_self hr_pos
      rcases lt_or_gt_of_ne (hd₀_ne (c q) hq_t) with hneg | hpos
      · right
        intro y hy
        by_contra hy_nonneg
        push Not at hy_nonneg
        have hy_pos : 0 < d₀ y := lt_of_le_of_ne hy_nonneg (hd₀_ne y hy).symm
        obtain ⟨z, hz, hz0⟩ := hconn.intermediate_value₂ hq_t hy hd₀_cont continuousOn_const
          (le_of_lt hneg) (le_of_lt hy_pos)
        exact hd₀_ne z hz hz0
      · left
        intro y hy
        by_contra hy_nonpos
        push Not at hy_nonpos
        have hy_neg : d₀ y < 0 := lt_of_le_of_ne hy_nonpos (hd₀_ne y hy)
        obtain ⟨z, hz, hz0⟩ := hconn.intermediate_value₂ hy hq_t hd₀_cont continuousOn_const
          (le_of_lt hy_neg) (le_of_lt hpos)
        exact hd₀_ne z hz hz0
    rcases hsign_const with hpos | hneg
    · exact ⟨e₀, hq_e₀, he₀_mem, hpos⟩
    · -- Compose with reflection `reflE3` to flip the sign!
      let e₁ : OpenPartialHomeomorph M E3 := e₀.trans reflE3.toHomeomorph.toOpenPartialHomeomorph
      have he₁_mem : e₁ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M := by
        rw [IsManifold.mem_maximalAtlas_iff_contMDiffOn]
        have hR : ContMDiff (𝓡 3) (𝓡 3) ∞ (reflE3 : E3 → E3) :=
          reflE3.contDiff.contMDiff
        have hRinv : ContMDiff (𝓡 3) (𝓡 3) ∞ (reflE3.symm : E3 → E3) :=
          reflE3.symm.contDiff.contMDiff
        refine ⟨hR.comp_contMDiffOn ((contMDiffOn_of_mem_maximalAtlas he₀_mem).mono fun x hx => hx.1),
          (contMDiffOn_symm_of_mem_maximalAtlas he₀_mem).comp hRinv.contMDiffOn fun y hy => by
            simpa [e₁] using hy.2⟩
      refine ⟨e₁, ⟨hq_e₀, trivial⟩, he₁_mem, ?_⟩
      intro y hy
      have hry : reflE3 y ∈ e₀.target := by
        change reflE3.symm y ∈ e₀.target
        simpa [e₁] using hy.2
      have hfeq : g ∘ e₁.symm = (g ∘ e₀.symm) ∘ reflE3 := by
        ext z; rfl
      have hderiv : fderiv ℝ (g ∘ e₁.symm) y =
          fderiv ℝ (g ∘ e₀.symm) (reflE3 y) ∘L reflE3.toContinuousLinearMap := by
        rw [hfeq]
        exact ((hg.2.2 e₀ he₀_mem (reflE3 y) hry).1.differentiableAt (by simp)).hasFDerivAt.comp y
          reflE3.toContinuousLinearMap.hasFDerivAt |>.fderiv
      have hdet := det4_apply_linear_cols (ν (e₀.symm (reflE3 y)))
        (fderiv ℝ (g ∘ e₀.symm) (reflE3 y)) reflE3.toContinuousLinearMap
      rw [det_reflE3] at hdet
      change 0 < det4 (ν (e₀.symm (reflE3 y))) _ _ _
      rw [hderiv]
      simp only [ContinuousLinearMap.comp_apply]
      rw [hdet]
      have := hneg (reflE3 y) hry
      linarith
  choose e_of he_src he_mem he_pos using hbuild
  have hg_compat : ∀ q₁ q₂ : M, (e_of q₁).symm.trans (e_of q₂) ∈ contDiffGroupoid ∞ (𝓡 3) := by
    intro q₁ q₂
    rw [contDiffGroupoid, mem_groupoid_of_pregroupoid]
    simp only [contDiffPregroupoid, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
      Set.range_id, Set.inter_univ, Function.comp_def, id_eq]
    have h12 : ∀ y ∈ ((e_of q₁).symm.trans (e_of q₂)).source,
        ContDiffAt ℝ ∞ ((e_of q₂) ∘ (e_of q₁).symm) y := by
      intro y hy
      have h1 : ContMDiffAt (𝓡 3) (𝓡 3) ∞ (e_of q₂) ((e_of q₁).symm y) :=
        contMDiffAt_of_mem_maximalAtlas (he_mem q₂) hy.2
      have h2 : ContMDiffAt (𝓡 3) (𝓡 3) ∞ (e_of q₁).symm y :=
        contMDiffAt_symm_of_mem_maximalAtlas (he_mem q₁) hy.1
      exact (h1.comp y h2).contDiffAt
    have h21 : ∀ y ∈ ((e_of q₁).symm.trans (e_of q₂)).target,
        ContDiffAt ℝ ∞ ((e_of q₁) ∘ (e_of q₂).symm) y := by
      intro y hy
      have h1 : ContMDiffAt (𝓡 3) (𝓡 3) ∞ (e_of q₁) ((e_of q₂).symm y) :=
        contMDiffAt_of_mem_maximalAtlas (he_mem q₁) hy.2
      have h2 : ContMDiffAt (𝓡 3) (𝓡 3) ∞ (e_of q₂).symm y :=
        contMDiffAt_symm_of_mem_maximalAtlas (he_mem q₂) hy.1
      exact (h1.comp y h2).contDiffAt
    exact ⟨fun y hy => (h12 y hy).contDiffWithinAt, fun y hy => (h21 y hy).contDiffWithinAt⟩
  have hτ_diff_all : ∀ q₁ q₂ y, y ∈ ((e_of q₁).symm.trans (e_of q₂)).source →
      DifferentiableAt ℝ ((e_of q₂) ∘ (e_of q₁).symm) y := by
    intro q₁ q₂ y hy
    have h1 : ContMDiffAt (𝓡 3) (𝓡 3) ∞ (e_of q₂) ((e_of q₁).symm y) :=
      contMDiffAt_of_mem_maximalAtlas (he_mem q₂) hy.2
    have h2 : ContMDiffAt (𝓡 3) (𝓡 3) ∞ (e_of q₁).symm y :=
      contMDiffAt_symm_of_mem_maximalAtlas (he_mem q₁) hy.1
    exact (h1.comp y h2).contDiffAt.differentiableAt (by simp)
  let c : ChartedSpace E3 M :=
    { atlas := Set.range e_of
      chartAt := e_of
      mem_chart_source := he_src
      chart_mem_atlas := fun q => ⟨q, rfl⟩ }
  refine ⟨c, isManifold_of_compat c (by rintro _ ⟨q₁, rfl⟩ _ ⟨q₂, rfl⟩; exact hg_compat q₁ q₂), ?_⟩
  · -- Every transition preserves orientation!
    rintro _ ⟨q₁, rfl⟩ _ ⟨q₂, rfl⟩ y hy
    have hy1 : y ∈ (e_of q₁).target := hy.1
    have hq_mem : (e_of q₁).symm y ∈ (e_of q₂).source := hy.2
    set y2 : E3 := (e_of q₂) ((e_of q₁).symm y)
    have hy2 : y2 ∈ (e_of q₂).target := (e_of q₂).map_source hq_mem
    let τ : E3 → E3 := (e_of q₂) ∘ (e_of q₁).symm
    have hτ_diff : DifferentiableAt ℝ τ y := hτ_diff_all q₁ q₂ y hy
    have hge_eq : g ∘ (e_of q₁).symm =ᶠ[𝓝 y] (g ∘ (e_of q₂).symm) ∘ τ := by
      filter_upwards [((e_of q₁).continuousOn_invFun.continuousAt ((e_of q₁).open_target.mem_nhds hy1)).preimage_mem_nhds
        ((e_of q₂).open_source.mem_nhds hq_mem)] with z hz
      simp only [Function.comp_apply, τ, show (e_of q₂).symm ((e_of q₂) ((e_of q₁).symm z)) = (e_of q₁).symm z from (e_of q₂).left_inv hz]
    have hderiv : fderiv ℝ (g ∘ (e_of q₁).symm) y =
        fderiv ℝ (g ∘ (e_of q₂).symm) y2 ∘L fderiv ℝ τ y := by
      have h1 := ((hg.2.2 (e_of q₂) (he_mem q₂) y2 hy2).1.differentiableAt (by simp)).hasFDerivAt.comp y
        hτ_diff.hasFDerivAt
      exact (h1.congr_of_eventuallyEq hge_eq).fderiv
    have hdet := det4_apply_linear_cols (ν ((e_of q₁).symm y))
      (fderiv ℝ (g ∘ (e_of q₂).symm) y2) (fderiv ℝ τ y)
    have hpos1 := he_pos q₁ y hy1
    have hpos2 : 0 < det4 (ν ((e_of q₁).symm y))
        (fderiv ℝ (g ∘ (e_of q₂).symm) y2 (EuclideanSpace.single 0 1))
        (fderiv ℝ (g ∘ (e_of q₂).symm) y2 (EuclideanSpace.single 1 1))
        (fderiv ℝ (g ∘ (e_of q₂).symm) y2 (EuclideanSpace.single 2 1)) := by
      simpa [y2, (e_of q₂).left_inv hq_mem] using he_pos q₂ y2 hy2
    rw [hderiv] at hpos1
    simp only [ContinuousLinearMap.comp_apply] at hpos1
    rw [hdet] at hpos1
    change 0 < (fderiv ℝ τ y).det
    nlinarith

/-! ## Section 5: Existence of global continuous unit normal OR orientation-reversing loop -/

omit [CompactSpace M] in
lemma normal_or_reversing_loop (hg : SmoothImmersionClosed g) :
    (∃ ν : M → E4, Continuous ν ∧ ∀ q, IsUnitNormal g q (ν q)) ∨
    ∃ (q₀ : M) (n₀ : E4) (α : ℝ → M) (ν : ℝ → E4),
      IsUnitNormal g q₀ n₀ ∧
      ContinuousOn α (Icc 0 1) ∧
      ContinuousOn ν (Icc 0 1) ∧
      α 0 = q₀ ∧ α 1 = q₀ ∧
      ν 0 = n₀ ∧ ν 1 = -n₀ ∧
      ∀ t ∈ Icc 0 1, IsUnitNormal g (α t) (ν t) := by
  classical
  -- On each connected component `K`, either a continuous unit normal exists on `K`,
  -- or there is an orientation-reversing loop based in `K`.
  have hcomp : ∀ q₀ : M,
      (∃ ν : M → E4, ContinuousOn ν (connectedComponent q₀) ∧
        ∀ q ∈ connectedComponent q₀, IsUnitNormal g q (ν q)) ∨
      ∃ (n₀ : E4) (α : ℝ → M) (ν : ℝ → E4),
        IsUnitNormal g q₀ n₀ ∧
        ContinuousOn α (Icc 0 1) ∧
        ContinuousOn ν (Icc 0 1) ∧
        α 0 = q₀ ∧ α 1 = q₀ ∧
        ν 0 = n₀ ∧ ν 1 = -n₀ ∧
        ∀ t ∈ Icc 0 1, IsUnitNormal g (α t) (ν t) := by
    intro q₀
    obtain ⟨n₀, hn₀⟩ := exists_unitNormal hg q₀
    let Reach : M → E4 → Prop := fun q v =>
      ∃ (α : ℝ → M) (ν : ℝ → E4),
        ContinuousOn α (Icc 0 1) ∧ ContinuousOn ν (Icc 0 1) ∧
        α 0 = q₀ ∧ ν 0 = n₀ ∧ α 1 = q ∧ ν 1 = v ∧
        ∀ t ∈ Icc 0 1, IsUnitNormal g (α t) (ν t)
    have hconcat : ∀ {q₁ q₂ : M} {v₁ v₂ : E4},
        Reach q₁ v₁ →
        (∃ (β : ℝ → M) (μ : ℝ → E4),
          ContinuousOn β (Icc 0 1) ∧ ContinuousOn μ (Icc 0 1) ∧
          β 0 = q₁ ∧ μ 0 = v₁ ∧ β 1 = q₂ ∧ μ 1 = v₂ ∧
          ∀ t ∈ Icc 0 1, IsUnitNormal g (β t) (μ t)) →
        Reach q₂ v₂ := by
      rintro q₁ q₂ v₁ v₂ ⟨α, ν, hαc, hνc, hα0, hν0, hα1, hν1, hN1⟩
        ⟨β, μ, hβc, hμc, hβ0, hμ0, hβ1, hμ1, hN2⟩
      let α' : ℝ → M := fun t => if t ≤ (1 / 2 : ℝ) then α (2 * t) else β (2 * t - 1)
      let ν' : ℝ → E4 := fun t => if t ≤ (1 / 2 : ℝ) then ν (2 * t) else μ (2 * t - 1)
      have hα'_c : ContinuousOn α' (Icc 0 1) := by
        have hI1 : Icc (0 : ℝ) 1 = Icc 0 (1/2) ∪ Icc (1/2) 1 := by
          ext t; simp only [mem_Icc, mem_union]; constructor
          · intro ⟨h0, h1⟩; by_cases h : t ≤ 1/2 <;> [exact Or.inl ⟨h0, h⟩; exact Or.inr ⟨by linarith, h1⟩]
          · rintro (⟨h0, h1⟩ | ⟨h0, h1⟩) <;> exact ⟨by linarith, by linarith⟩
        rw [hI1]
        refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc
        · refine (hαc.comp (continuous_const (y := (2 : ℝ)).mul continuous_id).continuousOn ?_).congr ?_
          · intro t ht; exact ⟨by change 0 ≤ 2 * t; linarith [ht.1], by change 2 * t ≤ 1; linarith [ht.2]⟩
          · intro t ht; dsimp only [α']; exact if_pos ht.2
        · refine (hβc.comp ((continuous_const (y := (2 : ℝ)).mul continuous_id).sub (continuous_const (y := (1 : ℝ)))).continuousOn ?_).congr ?_
          · intro t ht; exact ⟨by change 0 ≤ 2 * t - 1; linarith [ht.1], by change 2 * t - 1 ≤ 1; linarith [ht.2]⟩
          · intro t ht
            by_cases h : t ≤ 1/2
            · have ht_eq : t = 1/2 := le_antisymm h ht.1
              rw [ht_eq]; simp only [α', show (1 : ℝ) / 2 ≤ 1 / 2 from le_refl _, if_true]
              norm_num [hα1, hβ0]
            · dsimp only [α']; exact if_neg h
      have hν'_c : ContinuousOn ν' (Icc 0 1) := by
        have hI1 : Icc (0 : ℝ) 1 = Icc 0 (1/2) ∪ Icc (1/2) 1 := by
          ext t; simp only [mem_Icc, mem_union]; constructor
          · intro ⟨h0, h1⟩; by_cases h : t ≤ 1/2 <;> [exact Or.inl ⟨h0, h⟩; exact Or.inr ⟨by linarith, h1⟩]
          · rintro (⟨h0, h1⟩ | ⟨h0, h1⟩) <;> exact ⟨by linarith, by linarith⟩
        rw [hI1]
        refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc
        · refine (hνc.comp (continuous_const (y := (2 : ℝ)).mul continuous_id).continuousOn ?_).congr ?_
          · intro t ht; exact ⟨by change 0 ≤ 2 * t; linarith [ht.1], by change 2 * t ≤ 1; linarith [ht.2]⟩
          · intro t ht; dsimp only [ν']; exact if_pos ht.2
        · refine (hμc.comp ((continuous_const (y := (2 : ℝ)).mul continuous_id).sub (continuous_const (y := (1 : ℝ)))).continuousOn ?_).congr ?_
          · intro t ht; exact ⟨by change 0 ≤ 2 * t - 1; linarith [ht.1], by change 2 * t - 1 ≤ 1; linarith [ht.2]⟩
          · intro t ht
            by_cases h : t ≤ 1/2
            · have ht_eq : t = 1/2 := le_antisymm h ht.1
              rw [ht_eq]; simp only [ν', show (1 : ℝ) / 2 ≤ 1 / 2 from le_refl _, if_true]
              norm_num [hν1, hμ0]
            · dsimp only [ν']; exact if_neg h
      refine ⟨α', ν', hα'_c, hν'_c, ?_, ?_, ?_, ?_, ?_⟩
      · simp [α', hα0]
      · simp [ν', hν0]
      · simp [α']; norm_num [hβ1]
      · simp [ν']; norm_num [hμ1]
      · intro t ht
        by_cases h : t ≤ 1/2
        · simp only [α', ν', h, if_true]; exact hN1 _ ⟨by linarith [ht.1], by linarith⟩
        · simp only [α', ν', h, if_false]; exact hN2 _ ⟨by linarith, by linarith [ht.2]⟩
    -- Local transport lemma inside a ball chart
    have hlocal_step : ∀ (q : M), ∃ (V : Set M) (nV : M → E4),
        IsOpen V ∧ q ∈ V ∧ ContinuousOn nV V ∧ (∀ x ∈ V, IsUnitNormal g x (nV x)) ∧
        ∀ x ∈ V, ∀ y ∈ V, ∀ (s : ℝ), s = 1 ∨ s = -1 →
          ∃ (β : ℝ → M) (μ : ℝ → E4),
            ContinuousOn β (Icc 0 1) ∧ ContinuousOn μ (Icc 0 1) ∧
            β 0 = x ∧ μ 0 = s • nV x ∧ β 1 = y ∧ μ 1 = s • nV y ∧
            ∀ t ∈ Icc 0 1, IsUnitNormal g (β t) (μ t) := by
      intro q
      set e := chartAt E3 q
      have he : e ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M := IsManifold.chart_mem_maximalAtlas q
      have hq_c : q ∈ e.source := mem_chart_source E3 q
      obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp e.open_target (e q) (e.map_source hq_c)
      let V : Set M := e.symm '' Metric.ball (e q) r
      let nV : M → E4 := fun x => chartNormal g e (e x)
      have hV_open : IsOpen V := e.symm.isOpen_image_of_subset_source Metric.isOpen_ball hr_sub
      have hV_sub : V ⊆ e.source := by rintro _ ⟨y, hy, rfl⟩; exact e.map_target (hr_sub hy)
      have hq_V : q ∈ V := ⟨e q, Metric.mem_ball_self hr_pos, e.left_inv hq_c⟩
      have hnV_cont : ContinuousOn nV V := by
        refine (continuousOn_chartNormal hg he).comp (e.continuousOn_toFun.mono hV_sub) ?_
        intro x hx; exact e.map_source (hV_sub hx)
      have hnV_norm : ∀ x ∈ V, IsUnitNormal g x (nV x) := by
        intro x hx
        have hxe := hV_sub hx
        simpa [nV, e.left_inv hxe] using isUnitNormal_chartNormal hg he (e.map_source hxe)
      refine ⟨V, nV, hV_open, hq_V, hnV_cont, hnV_norm, ?_⟩
      intro x hx y hy s hs
      have hxe : x ∈ e.source := hV_sub hx
      have hye : y ∈ e.source := hV_sub hy
      have hex_b : e x ∈ Metric.ball (e q) r := by
        obtain ⟨y', hy', rfl⟩ := hx; rwa [e.right_inv (hr_sub hy')]
      have hey_b : e y ∈ Metric.ball (e q) r := by
        obtain ⟨y', hy', rfl⟩ := hy; rwa [e.right_inv (hr_sub hy')]
      let line : ℝ → E3 := fun t => (1 - t) • e x + t • e y
      have hline_mem : ∀ t ∈ Icc (0 : ℝ) 1, line t ∈ Metric.ball (e q) r := by
        intro t ht
        exact (convex_ball (e q) r) hex_b hey_b (by linarith [ht.2]) ht.1 (by ring)
      let β : ℝ → M := fun t => e.symm (line t)
      let μ : ℝ → E4 := fun t => s • chartNormal g e (line t)
      have hline_cont : Continuous line :=
        ((continuous_const.sub continuous_id).smul continuous_const).add (continuous_id.smul continuous_const)
      refine ⟨β, μ, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · exact e.continuousOn_invFun.comp hline_cont.continuousOn fun t ht => hr_sub (hline_mem t ht)
      · exact ((continuousOn_chartNormal hg he).comp hline_cont.continuousOn
          fun t ht => hr_sub (hline_mem t ht)).const_smul s
      · simp [β, line, e.left_inv hxe]
      · simp [μ, nV, line]
      · simp [β, line, e.left_inv hye]
      · simp [μ, nV, line]
      · intro t ht
        have hN := isUnitNormal_chartNormal hg he (hr_sub (hline_mem t ht))
        rcases hs with rfl | rfl
        · simpa [β, μ] using hN
        · exact ⟨by simpa [μ] using hN.1, by simpa [β, μ] using Submodule.neg_mem _ hN.2⟩
    -- Check if there is any point reachable with both `v` and `-v`
    by_cases hrev : ∃ q v, Reach q v ∧ Reach q (-v)
    · right
      obtain ⟨q, v, ⟨α₁, ν₁, hα₁c, hν₁c, hα₁0, hν₁0, hα₁1, hν₁1, hN₁⟩,
        ⟨α₂, ν₂, hα₂c, hν₂c, hα₂0, hν₂0, hα₂1, hν₂1, hN₂⟩⟩ := hrev
      -- Concatenate `(α₁, ν₁)` with the reversed negated path `t ↦ (α₂(1-t), -ν₂(1-t))`!
      have hrev2 : ∃ (β : ℝ → M) (μ : ℝ → E4),
          ContinuousOn β (Icc 0 1) ∧ ContinuousOn μ (Icc 0 1) ∧
          β 0 = q ∧ μ 0 = v ∧ β 1 = q₀ ∧ μ 1 = -n₀ ∧
          ∀ t ∈ Icc 0 1, IsUnitNormal g (β t) (μ t) := by
        refine ⟨fun t => α₂ (1 - t), fun t => -(ν₂ (1 - t)), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · exact hα₂c.comp (continuous_const (y := (1 : ℝ)).sub continuous_id).continuousOn fun t ht =>
            ⟨by change 0 ≤ 1 - t; linarith [ht.2], by change 1 - t ≤ 1; linarith [ht.1]⟩
        · exact (hν₂c.comp (continuous_const (y := (1 : ℝ)).sub continuous_id).continuousOn fun t ht =>
            ⟨by change 0 ≤ 1 - t; linarith [ht.2], by change 1 - t ≤ 1; linarith [ht.1]⟩).neg
        · simp [hα₂1]
        · simp [hν₂1]
        · simp [hα₂0]
        · simp [hν₂0]
        · intro t ht
          have hN := hN₂ (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
          exact ⟨by simpa using hN.1, Submodule.neg_mem _ hN.2⟩
      obtain ⟨α, ν, hαc, hνc, hα0, hν0, hα1, hν1, hN⟩ :=
        hconcat ⟨α₁, ν₁, hα₁c, hν₁c, hα₁0, hν₁0, hα₁1, hν₁1, hN₁⟩ hrev2
      exact ⟨n₀, α, ν, hn₀, hαc, hνc, hα0, hα1, hν0, hν1, hN⟩
    · -- No reversing loop: every `q ∈ connectedComponent q₀` has a UNIQUE reachable normal!
      left
      let K := connectedComponent q₀
      let U₁ : Set M := {q | ∃ v, Reach q v}
      have hU₁_open : IsOpen U₁ := by
        rw [isOpen_iff_forall_mem_open]
        intro q ⟨v, hv⟩
        obtain ⟨V, nV, hV_open, hq_V, _, hnV_norm, hstep⟩ := hlocal_step q
        refine ⟨V, ?_, hV_open, hq_V⟩
        intro x hx
        have hv_unit : IsUnitNormal g q v := by
          obtain ⟨α, ν, _, _, _, _, hα1, hν1, hN⟩ := hv
          simpa [hα1, hν1] using hN 1 ⟨by norm_num, by norm_num⟩
        rcases unitNormal_eq_or_neg hg (hnV_norm q hq_V) hv_unit with heq | heq
        · obtain ⟨β, μ, hβc, hμc, hβ0, hμ0, hβ1, hμ1, hN⟩ := hstep q hq_V x hx 1 (Or.inl rfl)
          exact ⟨nV x, hconcat hv ⟨β, μ, hβc, hμc, hβ0, by simpa [heq] using hμ0, hβ1, by simpa using hμ1, hN⟩⟩
        · obtain ⟨β, μ, hβc, hμc, hβ0, hμ0, hβ1, hμ1, hN⟩ := hstep q hq_V x hx (-1) (Or.inr rfl)
          exact ⟨-(nV x), hconcat hv ⟨β, μ, hβc, hμc, hβ0, by simpa [heq] using hμ0, hβ1, by simpa using hμ1, hN⟩⟩
      have hU₁_closed : IsClosed U₁ := by
        rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
        intro q hq
        obtain ⟨V, nV, hV_open, hq_V, _, hnV_norm, hstep⟩ := hlocal_step q
        refine ⟨V, ?_, hV_open, hq_V⟩
        intro x hx ⟨v, hv⟩
        apply hq
        have hv_unit : IsUnitNormal g x v := by
          obtain ⟨α, ν, _, _, _, _, hα1, hν1, hN⟩ := hv
          simpa [hα1, hν1] using hN 1 ⟨by norm_num, by norm_num⟩
        rcases unitNormal_eq_or_neg hg (hnV_norm x hx) hv_unit with heq | heq
        · obtain ⟨β, μ, hβc, hμc, hβ0, hμ0, hβ1, hμ1, hN⟩ := hstep x hx q hq_V 1 (Or.inl rfl)
          exact ⟨nV q, hconcat hv ⟨β, μ, hβc, hμc, hβ0, by simpa [heq] using hμ0, hβ1, by simpa using hμ1, hN⟩⟩
        · obtain ⟨β, μ, hβc, hμc, hβ0, hμ0, hβ1, hμ1, hN⟩ := hstep x hx q hq_V (-1) (Or.inr rfl)
          exact ⟨-(nV q), hconcat hv ⟨β, μ, hβc, hμc, hβ0, by simpa [heq] using hμ0, hβ1, by simpa using hμ1, hN⟩⟩
      have hq₀_U₁ : q₀ ∈ U₁ :=
        ⟨n₀, fun _ => q₀, fun _ => n₀, continuousOn_const, continuousOn_const, rfl, rfl, rfl, rfl, fun _ _ => hn₀⟩
      have hK_sub_U₁ : K ⊆ U₁ := by
        intro x hx
        by_contra hx_not
        have hne1 : (K ∩ U₁).Nonempty := ⟨q₀, mem_connectedComponent, hq₀_U₁⟩
        have hne2 : (K ∩ U₁ᶜ).Nonempty := ⟨x, hx, hx_not⟩
        have hsub : K ⊆ U₁ ∪ U₁ᶜ := fun y _ => em (y ∈ U₁)
        obtain ⟨z, _, hz1, hz2⟩ := isPreconnected_connectedComponent U₁ U₁ᶜ hU₁_open hU₁_closed.isOpen_compl hsub hne1 hne2
        exact hz2 hz1
      let ν : M → E4 := fun q => if h : q ∈ U₁ then Classical.choose h else 0
      have hν_reach : ∀ q ∈ K, Reach q (ν q) := by
        intro q hq
        have hqU := hK_sub_U₁ hq
        simp only [ν, hqU, dif_pos]
        exact Classical.choose_spec hqU
      have hν_norm : ∀ q ∈ K, IsUnitNormal g q (ν q) := by
        intro q hq
        obtain ⟨α, μ, _, _, _, _, hα1, hμ1, hN⟩ := hν_reach q hq
        simpa [hα1, hμ1] using hN 1 ⟨by norm_num, by norm_num⟩
      have hν_uniq : ∀ q ∈ K, ∀ v, Reach q v → v = ν q := by
        intro q hq v hv
        have hv_unit : IsUnitNormal g q v := by
          obtain ⟨α, μ, _, _, _, _, hα1, hμ1, hN⟩ := hv
          simpa [hα1, hμ1] using hN 1 ⟨by norm_num, by norm_num⟩
        rcases unitNormal_eq_or_neg hg (hν_norm q hq) hv_unit with heq | heq
        · exact heq
        · exfalso; exact hrev ⟨q, ν q, hν_reach q hq, heq ▸ hv⟩
      have hν_cont : ContinuousOn ν K := by
        intro q hq
        obtain ⟨V, nV, hV_open, hq_V, hnV_cont, hnV_norm, hstep⟩ := hlocal_step q
        have heq_on : Set.EqOn ν (fun x => if ν q = nV q then nV x else -(nV x)) (V ∩ K) := by
          intro x ⟨hxV, hxK⟩
          rcases unitNormal_eq_or_neg hg (hnV_norm x hxV) (hν_norm x hxK) with h1 | h1
          all_goals
            rcases unitNormal_eq_or_neg hg (hnV_norm q hq_V) (hν_norm q hq) with hq1 | hq1
            · obtain ⟨β, μ, hβc, hμc, hβ0, hμ0, hβ1, hμ1, hN⟩ := hstep q hq_V x hxV 1 (Or.inl rfl)
              have hrx := hconcat (hν_reach q hq) ⟨β, μ, hβc, hμc, hβ0, by simpa [hq1] using hμ0, hβ1, by simpa using hμ1, hN⟩
              have := hν_uniq x hxK (nV x) hrx
              simp [hq1, this]
            · have hne : ν q ≠ nV q := by
                intro heq; have hneg : nV q = -nV q := heq.symm.trans hq1
                have hzero : nV q = 0 := by
                  have : (2 : ℝ) • nV q = 0 := by rw [two_smul]; exact add_eq_zero_iff_eq_neg.mpr hneg
                  exact (smul_eq_zero.mp this).resolve_left (by norm_num)
                have := (hnV_norm q hq_V).1; simp [hzero] at this
              obtain ⟨β, μ, hβc, hμc, hβ0, hμ0, hβ1, hμ1, hN⟩ := hstep q hq_V x hxV (-1) (Or.inr rfl)
              have hrx := hconcat (hν_reach q hq) ⟨β, μ, hβc, hμc, hβ0, by simpa [hq1] using hμ0, hβ1, by simpa using hμ1, hN⟩
              have := hν_uniq x hxK (-(nV x)) hrx
              simp [hne, this]
        have hcont_rhs : ContinuousAt (fun x => if ν q = nV q then nV x else -(nV x)) q := by
          by_cases h : ν q = nV q
          · simp only [h, if_true]; exact hnV_cont.continuousAt (hV_open.mem_nhds hq_V)
          · simp only [h, if_false]; exact (hnV_cont.continuousAt (hV_open.mem_nhds hq_V)).neg
        have hK_open : IsOpen K := by
          -- Every connected component of a locally connected manifold is open
          rw [isOpen_iff_forall_mem_open]
          intro x hx
          obtain ⟨Vx, _, hVx_open, hx_Vx, _, _, hstepx⟩ := hlocal_step x
          refine ⟨Vx, ?_, hVx_open, hx_Vx⟩
          intro y hy
          obtain ⟨β, _, hβc, _, hβ0, _, hβ1, _, _⟩ := hstepx x hx_Vx y hy 1 (Or.inl rfl)
          have hsub : β '' Icc 0 1 ⊆ connectedComponent x :=
            (isConnected_Icc (by norm_num : (0 : ℝ) ≤ 1)).image β hβc |>.isPreconnected.subset_connectedComponent
              ⟨0, ⟨by norm_num, by norm_num⟩, hβ0⟩
          have hy_c : y ∈ connectedComponent x := hsub ⟨1, ⟨by norm_num, by norm_num⟩, hβ1⟩
          change y ∈ connectedComponent q₀
          rw [show connectedComponent q₀ = connectedComponent x from connectedComponent_eq hx]
          exact hy_c
        have hmem_VK : V ∩ K ∈ 𝓝 q := (hV_open.inter hK_open).mem_nhds ⟨hq_V, hq⟩
        exact (hcont_rhs.congr (Filter.eventually_of_mem hmem_VK (fun x hx => (heq_on hx).symm))).continuousWithinAt
      exact ⟨ν, hν_cont, hν_norm⟩
  by_cases hbad : ∃ q₀ : M, ∃ (n₀ : E4) (α : ℝ → M) (ν : ℝ → E4),
      IsUnitNormal g q₀ n₀ ∧
      ContinuousOn α (Icc 0 1) ∧ ContinuousOn ν (Icc 0 1) ∧
      α 0 = q₀ ∧ α 1 = q₀ ∧ ν 0 = n₀ ∧ ν 1 = -n₀ ∧
      ∀ t ∈ Icc 0 1, IsUnitNormal g (α t) (ν t)
  · right; exact hbad
  · left
    have hall : ∀ q₀ : M, ∃ ν : M → E4,
        ContinuousOn ν (connectedComponent q₀) ∧ ∀ q ∈ connectedComponent q₀, IsUnitNormal g q (ν q) := by
      intro q₀
      rcases hcomp q₀ with h | h
      · exact h
      · exfalso; exact hbad ⟨q₀, h⟩
    let pick : ConnectedComponents M → M → E4 := fun C =>
      Classical.choose (hall C.out)
    have hpick_cont : ∀ C : ConnectedComponents M,
        ContinuousOn (pick C) (connectedComponent C.out) :=
      fun C => (Classical.choose_spec (hall C.out)).1
    have hpick_norm : ∀ C : ConnectedComponents M, ∀ q ∈ connectedComponent C.out,
        IsUnitNormal g q (pick C q) :=
      fun C => (Classical.choose_spec (hall C.out)).2
    let ν_glued : M → E4 := fun q => pick (ConnectedComponents.mk q) q
    have hK_open : ∀ q : M, IsOpen (connectedComponent q) := by
      intro q
      rw [isOpen_iff_forall_mem_open]
      intro x hx
      set e := chartAt E3 x
      obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp e.open_target (e x) (e.map_source (mem_chart_source E3 x))
      refine ⟨e.symm '' Metric.ball (e x) r, ?_,
        e.symm.isOpen_image_of_subset_source Metric.isOpen_ball hr_sub,
        ⟨e x, Metric.mem_ball_self hr_pos, e.left_inv (mem_chart_source E3 x)⟩⟩
      rintro _ ⟨y, hy, rfl⟩
      have hconn : IsConnected (e.symm '' Metric.ball (e x) r) :=
        ((convex_ball (e x) r).isConnected ⟨e x, Metric.mem_ball_self hr_pos⟩).image e.symm
          (e.continuousOn_invFun.mono hr_sub)
      have hx_mem : x ∈ e.symm '' Metric.ball (e x) r :=
        ⟨e x, Metric.mem_ball_self hr_pos, e.left_inv (mem_chart_source E3 x)⟩
      have hsub := hconn.isPreconnected.subset_connectedComponent hx_mem
      have hy_c : e.symm y ∈ connectedComponent x := hsub ⟨y, hy, rfl⟩
      rw [show connectedComponent q = connectedComponent x from connectedComponent_eq hx]
      exact hy_c
    refine ⟨ν_glued, ?_, ?_⟩
    · rw [continuous_iff_continuousAt]
      intro q
      have hmk_eq : ∀ x ∈ connectedComponent q, ConnectedComponents.mk x = ConnectedComponents.mk q :=
        fun x hx => Quotient.sound (connectedComponent_eq hx).symm
      have heq_mem : q ∈ connectedComponent (ConnectedComponents.mk q).out := by
        have hq_out : ConnectedComponents.mk (ConnectedComponents.mk q).out = ConnectedComponents.mk q :=
          Quotient.out_eq (ConnectedComponents.mk q)
        have : connectedComponent (ConnectedComponents.mk q).out = connectedComponent q :=
          Quotient.exact hq_out
        rw [this]; exact mem_connectedComponent
      have hcont_at : ContinuousAt (pick (ConnectedComponents.mk q)) q :=
        (hpick_cont (ConnectedComponents.mk q)).continuousAt ((hK_open _).mem_nhds heq_mem)
      exact hcont_at.congr (Filter.eventually_of_mem ((hK_open q).mem_nhds mem_connectedComponent)
        fun x hx => by simp [ν_glued, hmk_eq x hx])
    · intro q
      have heq_mem : q ∈ connectedComponent (ConnectedComponents.mk q).out := by
        have hq_out : ConnectedComponents.mk (ConnectedComponents.mk q).out = ConnectedComponents.mk q :=
          Quotient.out_eq (ConnectedComponents.mk q)
        have : connectedComponent (ConnectedComponents.mk q).out = connectedComponent q :=
          Quotient.exact hq_out
        rw [this]; exact mem_connectedComponent
      exact hpick_norm (ConnectedComponents.mk q) q heq_mem

/-! ## Section 6: Tubular clearance, `ZMod 2` grid parity contradiction, and main theorem -/

/-- By compactness of `M`, there is a uniform `δ > 0` such that moving a distance `r ∈ (0, δ]`
from any point `g q` along any unit normal `v` avoids `Set.range g`. -/
lemma tubular_clearance (hg : SmoothImmersionClosed g)
    (S : ∀ q : M, SliceChart g q) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (q : M) (v : E4), IsUnitNormal g q v →
      ∀ r : ℝ, 0 < r → r ≤ δ → g q + r • v ∉ Set.range g := by
  by_contra h
  push Not at h
  have hseq : ∀ k : ℕ, ∃ (q : M) (v : E4) (r : ℝ),
      IsUnitNormal g q v ∧ 0 < r ∧ r ≤ (1 : ℝ) / (k + 1) ∧ g q + r • v ∈ Set.range g := by
    intro k
    obtain ⟨q, v, hv, r, hr0, hrk, hmem⟩ := h ((1 : ℝ) / (k + 1)) (by positivity)
    exact ⟨q, v, r, hv, hr0, hrk, hmem⟩
  choose q v r hv hr0 hrk hmem using hseq
  -- Extract a cluster point `(q₀, v₀)` in compact `M × sphere 0 1` (NO first-countability needed!)
  have hcomp_sph : IsCompact (Metric.sphere (0 : E4) 1) := isCompact_sphere 0 1
  have hmem_sph : ∀ k, (q k, v k) ∈ (Set.univ : Set M) ×ˢ Metric.sphere (0 : E4) 1 :=
    fun k => ⟨trivial, by simp [(hv k).1]⟩
  have hpt_mem : ∀ᶠ k in atTop, (q k, v k) ∈ (Set.univ : Set M) ×ˢ Metric.sphere (0 : E4) 1 :=
    Filter.Eventually.of_forall hmem_sph
  obtain ⟨⟨q₀, v₀⟩, ⟨_, hv₀_sph⟩, hclust⟩ :=
    (isCompact_univ.prod hcomp_sph).exists_clusterPt (f := Filter.map (fun k => (q k, v k)) atTop)
      (by simpa [Filter.le_principal_iff, Filter.mem_map] using hpt_mem)
  have hv₀_norm : ‖v₀‖ = 1 := by simpa using hv₀_sph
  have hv₀_unit : IsUnitNormal g q₀ v₀ := by
    refine ⟨hv₀_norm, ?_⟩
    set e := chartAt E3 q₀
    have he : e ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M := IsManifold.chart_mem_maximalAtlas q₀
    have hq₀_e : q₀ ∈ e.source := mem_chart_source E3 q₀
    have hcn_cont : ContinuousAt (fun x => chartNormal g e (e x)) q₀ :=
      ((continuousOn_chartNormal hg he).continuousAt (e.open_target.mem_nhds (e.map_source hq₀_e))).comp
        (e.continuousOn_toFun.continuousAt (e.open_source.mem_nhds hq₀_e))
    have habs : |⟪v₀, chartNormal g e (e q₀)⟫| = 1 := by
      by_contra hne
      have hε : 0 < |(|⟪v₀, chartNormal g e (e q₀)⟫| - 1)| := abs_pos.mpr (sub_ne_zero.mpr hne)
      have hcont : ContinuousAt (fun p : M × E4 => |⟪p.2, chartNormal g e (e p.1)⟫|) (q₀, v₀) := by
        have h1 : ContinuousAt (fun p : M × E4 => p.2) (q₀, v₀) := continuousAt_snd
        have h2 : ContinuousAt (fun p : M × E4 => chartNormal g e (e p.1)) (q₀, v₀) :=
          ContinuousAt.comp (g := fun x : M => chartNormal g e (e x)) (f := Prod.fst) hcn_cont continuousAt_fst
        exact (h1.inner h2).abs
      have hev_U : ∀ᶠ p : M × E4 in 𝓝 (q₀, v₀),
          p.1 ∈ e.source ∧ |⟪p.2, chartNormal g e (e p.1)⟫| ≠ 1 := by
        have h1 : ∀ᶠ p : M × E4 in 𝓝 (q₀, v₀), p.1 ∈ e.source :=
          continuousAt_fst.preimage_mem_nhds (e.open_source.mem_nhds hq₀_e)
        have h2 : ∀ᶠ p : M × E4 in 𝓝 (q₀, v₀), |⟪p.2, chartNormal g e (e p.1)⟫| ≠ 1 :=
          hcont.eventually_ne hne
        exact h1.and h2
      have hfreq : ∃ᶠ k in atTop, (q k, v k).1 ∈ e.source ∧
          |⟪(q k, v k).2, chartNormal g e (e (q k, v k).1)⟫| ≠ 1 := by
        have hmem := hclust.frequently hev_U
        exact Filter.frequently_map.mp hmem
      obtain ⟨k, hk_e, hk_ne⟩ := hfreq.exists
      apply hk_ne
      have hcn_k : IsUnitNormal g (q k) (chartNormal g e (e (q k))) := by
        have := isUnitNormal_chartNormal hg he (e.map_source hk_e)
        rwa [show e.symm (e (q k)) = q k from e.left_inv hk_e] at this
      rcases unitNormal_eq_or_neg hg hcn_k (hv k) with heq | heq
      · rw [heq, real_inner_self_eq_norm_sq, hcn_k.1]; norm_num
      · rw [heq, inner_neg_left, real_inner_self_eq_norm_sq, hcn_k.1]; norm_num
    have hcn0 : IsUnitNormal g q₀ (chartNormal g e (e q₀)) := by
      have := isUnitNormal_chartNormal hg he (e.map_source hq₀_e)
      rwa [show e.symm (e q₀) = q₀ from e.left_inv hq₀_e] at this
    have hdp : ‖v₀ - ⟪v₀, chartNormal g e (e q₀)⟫ • chartNormal g e (e q₀)‖ ^ 2 = 0 := by
      rw [norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, hcn0.1, mul_one,
        hv₀_norm, habs]
      have : ⟪v₀, chartNormal g e (e q₀)⟫ ^ 2 = 1 := by rw [← sq_abs, habs]; norm_num
      nlinarith
    have heq : v₀ = ⟪v₀, chartNormal g e (e q₀)⟫ • chartNormal g e (e q₀) :=
      sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hdp))
    rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp habs with h1 | h1
    · rw [heq, h1, one_smul]; exact hcn0.2
    · rw [heq, h1, neg_one_smul]; exact Submodule.neg_mem _ hcn0.2
  -- Use slice chart `S q₀` and Rolle's theorem directly from `hclust`!
  let S₀ := S q₀
  have hS0_n : fderiv ℝ S₀.φ (g q₀) S₀.n = 1 := S₀.deriv_n (g q₀) S₀.mem_W ⟨q₀, rfl⟩
  have hval0 : |fderiv ℝ S₀.φ (g q₀) v₀| = 1 := by
    rcases unitNormal_eq_or_neg hg S₀.hn hv₀_unit with rfl | rfl
    · simp [hS0_n]
    · simp [hS0_n]
  have hd_cont : ContinuousAt (fun x : E4 × E4 => |fderiv ℝ S₀.φ x.1 x.2|) (g q₀, v₀) := by
    have hφ_cd : ContinuousAt (fderiv ℝ S₀.φ) (g q₀) :=
      (S₀.contDiffAt_φ (g q₀) S₀.mem_W).continuousAt_fderiv (by simp)
    have h1 : ContinuousAt (fun x : E4 × E4 => fderiv ℝ S₀.φ x.1) (g q₀, v₀) :=
      ContinuousAt.comp (g := fderiv ℝ S₀.φ) (f := Prod.fst) hφ_cd continuousAt_fst
    exact (h1.clm_apply continuousAt_snd).abs
  have hd_pos_nhds : ∀ᶠ x : E4 × E4 in 𝓝 (g q₀, v₀),
      x.1 ∈ S₀.W ∧ (1 / 2 : ℝ) < |fderiv ℝ S₀.φ x.1 x.2| := by
    have h1 : ∀ᶠ x : E4 × E4 in 𝓝 (g q₀, v₀), x.1 ∈ S₀.W :=
      continuousAt_fst.preimage_mem_nhds (S₀.isOpen_W.mem_nhds S₀.mem_W)
    have h2 : ∀ᶠ x : E4 × E4 in 𝓝 (g q₀, v₀), (1 / 2 : ℝ) < |fderiv ℝ S₀.φ x.1 x.2| :=
      hd_cont.eventually (lt_mem_nhds (by linarith))
    exact h1.and h2
  obtain ⟨ρ, hρ_pos, hρ_sub⟩ := Metric.mem_nhds_iff.mp hd_pos_nhds
  have hev_p : ∀ᶠ p : M × E4 in 𝓝 (q₀, v₀),
      dist (g p.1) (g q₀) < ρ / 2 ∧ dist p.2 v₀ < ρ := by
    have hg_at : ContinuousAt (fun p : M × E4 => g p.1) (q₀, v₀) :=
      ContinuousAt.comp (g := g) (f := Prod.fst) hg.1.continuous.continuousAt continuousAt_fst
    have h1 : ∀ᶠ p : M × E4 in 𝓝 (q₀, v₀), dist (g p.1) (g q₀) < ρ / 2 :=
      hg_at.preimage_mem_nhds (Metric.ball_mem_nhds (g q₀) (half_pos hρ_pos))
    have h2 : ∀ᶠ p : M × E4 in 𝓝 (q₀, v₀), dist p.2 v₀ < ρ :=
      (continuousAt_snd : ContinuousAt (Prod.snd : M × E4 → E4) (q₀, v₀)).preimage_mem_nhds
        (Metric.ball_mem_nhds v₀ hρ_pos)
    exact h1.and h2
  have hfreq_p : ∃ᶠ k in atTop, dist (g (q k)) (g q₀) < ρ / 2 ∧ dist (v k) v₀ < ρ := by
    have hmem := hclust.frequently hev_p
    exact Filter.frequently_map.mp hmem
  obtain ⟨m, hm⟩ := exists_nat_gt (2 / ρ)
  have hfreq_k : ∃ k ≥ m, dist (g (q k)) (g q₀) < ρ / 2 ∧ dist (v k) v₀ < ρ := by
    rw [Filter.frequently_atTop] at hfreq_p
    exact hfreq_p m
  obtain ⟨k, hkm, hk_g, hk_v⟩ := hfreq_k
  have hrk_lt : r k < ρ / 2 := by
    have h1 : (1 : ℝ) / (k + 1) < ρ / 2 := by
      have hm' : 2 / ρ < (k + 1 : ℝ) := by
        have : (m : ℝ) ≤ k := by exact_mod_cast hkm
        linarith
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      have := (div_lt_iff₀ hρ_pos).mp hm'
      linarith
    exact lt_of_le_of_lt (hrk k) h1
  have hseg_prop : ∀ s ∈ Icc (0 : ℝ) (r k),
      g (q k) + s • v k ∈ S₀.W ∧ (1 / 2 : ℝ) < |fderiv ℝ S₀.φ (g (q k) + s • v k) (v k)| := by
    intro s hs
    refine hρ_sub (a := (g (q k) + s • v k, v k)) ?_
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    refine ⟨?_, hk_v⟩
    calc dist (g (q k) + s • v k) (g q₀)
        ≤ dist (g (q k) + s • v k) (g (q k)) + dist (g (q k)) (g q₀) := dist_triangle _ _ _
      _ = ‖s • v k‖ + dist (g (q k)) (g q₀) := by rw [dist_eq_norm, add_sub_cancel_left]
      _ = s + dist (g (q k)) (g q₀) := by
          rw [norm_smul, (hv k).1, mul_one, Real.norm_of_nonneg hs.1]
      _ ≤ r k + dist (g (q k)) (g q₀) := by linarith [hs.2]
      _ < ρ / 2 + ρ / 2 := add_lt_add hrk_lt hk_g
      _ = ρ := by ring
  let hfun : ℝ → ℝ := fun s => S₀.φ (g (q k) + s • v k)
  have h0 : hfun 0 = 0 := by
    simp only [hfun, zero_smul, add_zero]
    exact (S₀.zero_iff _ (by simpa using (hseg_prop 0 ⟨le_refl 0, le_of_lt (hr0 k)⟩).1)).mp ⟨q k, rfl⟩
  have h1 : hfun (r k) = 0 :=
    (S₀.zero_iff _ (hseg_prop (r k) ⟨le_of_lt (hr0 k), le_refl _⟩).1).mp (hmem k)
  have hd : ∀ s ∈ Icc (0 : ℝ) (r k),
      HasDerivAt hfun (fderiv ℝ S₀.φ (g (q k) + s • v k) (v k)) s := by
    intro s hs
    have hφd := (S₀.contDiffAt_φ _ (hseg_prop s hs).1).differentiableAt (by simp)
    have hline : HasDerivAt (fun s : ℝ => g (q k) + s • v k) (v k) s := by
      simpa using ((hasDerivAt_id s).smul_const (v k)).const_add (g (q k))
    exact hφd.hasFDerivAt.comp_hasDerivAt s hline
  obtain ⟨s, hs, hds⟩ := exists_hasDerivAt_eq_zero (hr0 k)
    (fun s hs => (hd s hs).continuousAt.continuousWithinAt) (h0.trans h1.symm)
    (fun s hs => hd s (Ioo_subset_Icc_self hs))
  have hgt := (hseg_prop s (Ioo_subset_Icc_self hs)).2
  rw [hds, abs_zero] at hgt
  linarith

/-- Main contradiction: no orientation-reversing loop exists in the unit normal bundle of a
compact smooth 3-manifold embedded in `ℝ⁴`. -/
lemma no_reversing_loop (hg : SmoothImmersionClosed g)
    {q₀ : M} {n₀ : E4} {α : ℝ → M} {ν : ℝ → E4}
    (hn₀ : IsUnitNormal g q₀ n₀)
    (hα_c : ContinuousOn α (Icc 0 1)) (hν_c : ContinuousOn ν (Icc 0 1))
    (hα0 : α 0 = q₀) (hα1 : α 1 = q₀) (hν0 : ν 0 = n₀) (hν1 : ν 1 = -n₀)
    (hN : ∀ t ∈ Icc 0 1, IsUnitNormal g (α t) (ν t)) : False := by
  classical
  -- Choose a slice chart at every `q : M`, with `S q₀` using the exact normal `n₀`!
  have hS_ex : ∀ q : M, Nonempty (SliceChart g q) := fun q => exists_sliceChart hg q
  let S : ∀ q : M, SliceChart g q := fun q => Classical.choice (hS_ex q)
  obtain ⟨δ, hδ_pos, hclear⟩ := tubular_clearance hg S
  -- Step 1: Lebesgue number `ρ > 0` covering `Set.range g` by slice charts `S q`,
  -- also ensuring `ball (g q₀) ρ ⊆ (S q₀).W`.
  have hleb : ∃ ρ : ℝ, 0 < ρ ∧ (∀ z ∈ Set.range g, ∃ q : M, Metric.ball z ρ ⊆ (S q).W) ∧
      Metric.ball (g q₀) ρ ⊆ (S q₀).W := by
    obtain ⟨ρ₁, hρ₁_pos, hρ₁⟩ := lebesgue_number_lemma_of_metric (isCompact_range hg.1.continuous)
      (fun q : M => (S q).isOpen_W) (fun z hz => by obtain ⟨q, rfl⟩ := hz; exact mem_iUnion.mpr ⟨q, (S q).mem_W⟩)
    obtain ⟨ρ₂, hρ₂_pos, hρ₂⟩ := Metric.isOpen_iff.mp (S q₀).isOpen_W (g q₀) (S q₀).mem_W
    refine ⟨min ρ₁ ρ₂, lt_min hρ₁_pos hρ₂_pos, ?_, (Metric.ball_subset_ball (min_le_right _ _)).trans hρ₂⟩
    intro z hz
    obtain ⟨q, hq⟩ := hρ₁ z hz
    exact ⟨q, (Metric.ball_subset_ball (min_le_left _ _)).trans hq⟩
  obtain ⟨ρ₀, hρ₀_pos, hleb₀, hball_S0⟩ := hleb
  -- Also ensure `x₀ ∉ Set.range g` at distance > `ρ₀`
  obtain ⟨R, hR_sub⟩ := (isCompact_range hg.1.continuous).isBounded.subset_closedBall (0 : E4)
  let x₀ : E4 := (max R 0 + ρ₀ + 2) • EuclideanSpace.single (0 : Fin 4) (1 : ℝ)
  have hx₀_dist : ∀ z ∈ Set.range g, ρ₀ + 1 < dist x₀ z := by
    intro z hz
    have hzR : ‖z‖ ≤ max R 0 := (mem_closedBall_zero_iff.mp (hR_sub hz)).trans (le_max_left R 0)
    have hx₀_norm : ‖x₀‖ = max R 0 + ρ₀ + 2 := by
      simp [x₀, norm_smul, abs_of_pos (by linarith [le_max_right R 0] : (0 : ℝ) < max R 0 + ρ₀ + 2)]
    calc ρ₀ + 1 < (max R 0 + ρ₀ + 2) - max R 0 := by linarith
      _ ≤ ‖x₀‖ - ‖z‖ := by linarith
      _ ≤ ‖x₀ - z‖ := norm_sub_norm_le x₀ z
      _ = dist x₀ z := (dist_eq_norm x₀ z).symm
  have hx₀_not_range : x₀ ∉ Set.range g := fun h => by
    have := hx₀_dist x₀ h; simp at this; linarith
  -- Choose the base loop `γ₀` on `[0, 1]` with crossing at `t = 3/4`
  -- Wait: make `S₀` use `n₀` (since `n₀ = ±(S q₀).n`, replace `S q₀.n` sign cleanly!)
  let sgn₀ : ℝ := if n₀ = (S q₀).n then 1 else -1
  have hsgn₀ : n₀ = sgn₀ • (S q₀).n := by
    rcases unitNormal_eq_or_neg hg (S q₀).hn hn₀ with h | h
    · simp [sgn₀, h]
    · by_cases heq : n₀ = (S q₀).n
      · simp [sgn₀, heq]
      · simp [sgn₀, h]
  have hS0_line : ∀ t ∈ Ioo (-(S q₀).ε) (S q₀).ε,
      (S q₀).φ (g q₀ + t • n₀) = sgn₀ * t := by
    intro t ht
    rw [hsgn₀, smul_smul, mul_comm t sgn₀]
    by_cases heq : n₀ = (S q₀).n
    · simp only [sgn₀, heq, if_true, one_mul]; exact (S q₀).line_eq t ht
    · simp only [sgn₀, heq, if_false, neg_one_mul]
      exact (S q₀).line_eq (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
  let γ₀ : ℝ → E4 := fun t =>
    if t ≤ (1 / 2 : ℝ) then g (α (2 * t)) + (δ / 2) • ν (2 * t)
    else g q₀ + ((4 * t - 3) * (δ / 2)) • n₀
  have hγ₀_cont : ContinuousOn γ₀ (Icc 0 1) := by
      have hI : Icc (0 : ℝ) 1 = Icc 0 (1/2) ∪ Icc (1/2) 1 := by
        ext t; simp only [mem_Icc, mem_union]; constructor
        · intro ⟨h0, h1⟩; by_cases h : t ≤ 1/2 <;> [exact Or.inl ⟨h0, h⟩; exact Or.inr ⟨by linarith, h1⟩]
        · rintro (⟨h0, h1⟩ | ⟨h0, h1⟩) <;> exact ⟨by linarith, by linarith⟩
      rw [hI]
      refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc
      · refine ((hg.1.continuous.comp_continuousOn (hα_c.comp (continuous_const (y := (2 : ℝ)).mul continuous_id).continuousOn ?_)).add
          ((hν_c.comp (continuous_const (y := (2 : ℝ)).mul continuous_id).continuousOn ?_).const_smul (δ / 2))).congr ?_
        · intro t ht; exact ⟨by change 0 ≤ 2 * t; linarith [ht.1], by change 2 * t ≤ 1; linarith [ht.2]⟩
        · intro t ht; exact ⟨by change 0 ≤ 2 * t; linarith [ht.1], by change 2 * t ≤ 1; linarith [ht.2]⟩
        · intro t ht; dsimp only [γ₀]; exact if_pos ht.2
      · have hc2 : Continuous fun t : ℝ => g q₀ + ((4 * t - 3) * (δ / 2)) • n₀ :=
          continuous_const.add ((((continuous_const.mul continuous_id).sub continuous_const).mul continuous_const).smul continuous_const)
        refine hc2.continuousOn.congr ?_
        intro t ht
        by_cases h : t ≤ 1/2
        · have ht_eq : t = 1/2 := le_antisymm h ht.1
          rw [ht_eq]
          simp only [γ₀, show (1 : ℝ) / 2 ≤ 1 / 2 from le_refl _, if_true]
          norm_num [hα1, hν1]
        · simp only [γ₀, h, if_false]
  have hγ₀_01 : γ₀ 0 = γ₀ 1 := by
    simp only [γ₀, show (0 : ℝ) ≤ 1/2 by norm_num, if_true,
      show ¬((1 : ℝ) ≤ 1/2) by norm_num, if_false, mul_zero, hα0, hν0]
    norm_num
  have hγ₀_avoid : ∀ t ∈ Icc (0 : ℝ) 1, t ≠ 3 / 4 → γ₀ t ∉ Set.range g := by
    intro t ht hne
    by_cases h : t ≤ 1/2
    · simp only [γ₀, h, if_true]
      exact hclear (α (2 * t)) (ν (2 * t)) (hN _ ⟨by linarith [ht.1], by linarith⟩)
        (δ / 2) (half_pos hδ_pos) (by linarith)
    · simp only [γ₀, h, if_false]
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hpos : 0 < (3 - 4 * t) * (δ / 2) := by nlinarith
        have hle : (3 - 4 * t) * (δ / 2) ≤ δ := by nlinarith
        have hneg_u : IsUnitNormal g q₀ (-n₀) := ⟨by simpa using hn₀.1, Submodule.neg_mem _ hn₀.2⟩
        have heq : g q₀ + ((4 * t - 3) * (δ / 2)) • n₀ = g q₀ + ((3 - 4 * t) * (δ / 2)) • (-n₀) := by
          rw [smul_neg, ← neg_smul]; congr 2; ring
        rw [heq]
        exact hclear q₀ (-n₀) hneg_u _ hpos hle
      · have hpos : 0 < (4 * t - 3) * (δ / 2) := by nlinarith
        have hle : (4 * t - 3) * (δ / 2) ≤ δ := by nlinarith [ht.2]
        exact hclear q₀ n₀ hn₀ _ hpos hle
  -- Homotopy `H(s, t) = (1 - s) • γ₀ t + s • x₀` on `[0, 1] × [0, 1]`
  let H : ℝ × ℝ → E4 := fun p => (1 - p.1) • γ₀ p.2 + p.1 • x₀
  have hH_cont : ContinuousOn H (Icc 0 1 ×ˢ Icc 0 1) :=
    ((continuous_const (y := (1 : ℝ)).sub continuous_fst).continuousOn.smul
      (hγ₀_cont.comp continuous_snd.continuousOn fun _ hp => hp.2)).add
      (continuous_fst.continuousOn.smul (continuous_const (y := x₀)).continuousOn)
  have hH_unif : UniformContinuousOn H (Icc 0 1 ×ˢ Icc 0 1) :=
    (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hH_cont
  rw [Metric.uniformContinuousOn_iff] at hH_unif
  obtain ⟨η, hη_pos, hη⟩ := hH_unif (ρ₀ / 2) (half_pos hρ₀_pos)
  -- Pick `k : ℕ` large enough that `N := 4*k + 2` satisfies `1/N < η` and `δ/N < (S q₀).ε`
  obtain ⟨k, hk1, hk2⟩ : ∃ k : ℕ, 1 / ((4 * k + 2 : ℕ) : ℝ) < η ∧
      δ / ((4 * k + 2 : ℕ) : ℝ) < (S q₀).ε := by
    obtain ⟨m, hm⟩ := exists_nat_gt (max (1 / η) (δ / (S q₀).ε))
    refine ⟨m, ?_, ?_⟩
    · have hNpos : (0 : ℝ) < ((4 * m + 2 : ℕ) : ℝ) := by positivity
      have hgt : 1 / η < ((4 * m + 2 : ℕ) : ℝ) := by
        calc 1 / η ≤ max (1 / η) (δ / (S q₀).ε) := le_max_left _ _
          _ < m := hm
          _ ≤ ((4 * m + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : m ≤ 4 * m + 2)
      exact (div_lt_iff₀ hNpos).mpr (by have := (div_lt_iff₀ hη_pos).mp hgt; linarith)
    · have hNpos : (0 : ℝ) < ((4 * m + 2 : ℕ) : ℝ) := by positivity
      have hgt : δ / (S q₀).ε < ((4 * m + 2 : ℕ) : ℝ) := by
        calc δ / (S q₀).ε ≤ max (1 / η) (δ / (S q₀).ε) := le_max_right _ _
          _ < m := hm
          _ ≤ ((4 * m + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : m ≤ 4 * m + 2)
      exact (div_lt_iff₀ hNpos).mpr (by have := (div_lt_iff₀ (S q₀).hε).mp hgt; linarith)
  set N : ℕ := 4 * k + 2
  have hN_pos : 0 < N := by omega
  have hN_rpos : (0 : ℝ) < N := by exact_mod_cast hN_pos
  -- Step 2: `Set.range g` has empty interior in `ℝ⁴`!
  have hrange_int_empty : interior (Set.range g) = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    intro z hz
    have hz_r : z ∈ Set.range g := interior_subset hz
    obtain ⟨q, rfl⟩ := hz_r
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp isOpen_interior (g q) hz
    obtain ⟨r', hr'_pos, hr'_sub⟩ := Metric.isOpen_iff.mp (S q).isOpen_W (g q) (S q).mem_W
    let t : ℝ := min ((S q).ε / 2) (min (r / 2) (r' / 2))
    have ht_pos : 0 < t := lt_min (half_pos (S q).hε) (lt_min (half_pos hr_pos) (half_pos hr'_pos))
    have ht_lt_ε : t < (S q).ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self (S q).hε)
    have ht_lt_r : t < r := lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _)) (half_lt_self hr_pos)
    have ht_lt_r' : t < r' := lt_of_le_of_lt ((min_le_right _ _).trans (min_le_right _ _)) (half_lt_self hr'_pos)
    have hpt_W : g q + t • (S q).n ∈ (S q).W := hr'_sub (by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, (S q).hn.1, mul_one,
        Real.norm_of_nonneg (le_of_lt ht_pos)]
      exact ht_lt_r')
    have hpt_range : g q + t • (S q).n ∈ Set.range g := interior_subset (hr_sub (by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, (S q).hn.1, mul_one,
        Real.norm_of_nonneg (le_of_lt ht_pos)]
      exact ht_lt_r))
    have hφ0 : (S q).φ (g q + t • (S q).n) = 0 := ((S q).zero_iff _ hpt_W).mp hpt_range
    have hφt : (S q).φ (g q + t • (S q).n) = t := (S q).line_eq t ⟨by linarith, ht_lt_ε⟩
    linarith
  -- Step 3: Perturbation `v` with `‖v‖ < ρ₀ / 4` avoiding all interior grid vertices!
  let s_pt : Fin (N + 1) → ℝ := fun i => (i.val : ℝ) / N
  let t_pt : Fin (N + 1) → ℝ := fun j => (j.val : ℝ) / N
  have hbad_dense : ∀ (i j : Fin (N + 1)), 0 < i.val → i.val < N →
      IsOpen {v : E4 | H (s_pt i, t_pt j) + (s_pt i * (1 - s_pt i)) • v ∉ Set.range g} ∧
      Dense {v : E4 | H (s_pt i, t_pt j) + (s_pt i * (1 - s_pt i)) • v ∉ Set.range g} := by
    intro i j hi0 hiN
    set c_ij : ℝ := s_pt i * (1 - s_pt i)
    have hc_pos : 0 < c_ij := by
      have hs0 : 0 < s_pt i := div_pos (by exact_mod_cast hi0) hN_rpos
      have hs1 : s_pt i < 1 := (div_lt_one hN_rpos).mpr (by exact_mod_cast hiN)
      exact mul_pos hs0 (sub_pos.mpr hs1)
    have hcont : Continuous (fun v : E4 => H (s_pt i, t_pt j) + c_ij • v) :=
      continuous_const.add (continuous_const (y := c_ij).smul continuous_id)
    refine ⟨hg.1.isClosed_range.isOpen_compl.preimage hcont, ?_⟩
    have hdense_compl : Dense (Set.range g)ᶜ := by
      rw [dense_iff_closure_eq, closure_compl, hrange_int_empty, compl_empty]
    have hopenmap : IsOpenMap (fun v : E4 => H (s_pt i, t_pt j) + c_ij • v) :=
      (Homeomorph.addLeft (H (s_pt i, t_pt j))).isOpenMap.comp
        (Homeomorph.smulOfNeZero c_ij (ne_of_gt hc_pos)).isOpenMap
    exact hdense_compl.preimage hopenmap
  -- Finite intersection of open dense sets is dense, so meets `ball 0 (ρ₀ / 4)`!
  let good : Set E4 := ⋂ i : Fin (N + 1), ⋂ j : Fin (N + 1),
    if 0 < i.val ∧ i.val < N then
      {v : E4 | H (s_pt i, t_pt j) + (s_pt i * (1 - s_pt i)) • v ∉ Set.range g}
    else Set.univ
  have hgood_dense : Dense good := by
    refine dense_iInter_of_isOpen (fun i => ?_) (fun i => ?_)
    · exact isOpen_iInter_of_finite fun j => by
        by_cases h : 0 < i.val ∧ i.val < N
        · simp only [h, and_self, if_true]; exact (hbad_dense i j h.1 h.2).1
        · simp only [h, if_false]; exact isOpen_univ
    · exact dense_iInter_of_isOpen (fun j => by
        by_cases h : 0 < i.val ∧ i.val < N
        · simp only [h, and_self, if_true]; exact (hbad_dense i j h.1 h.2).1
        · simp only [h, if_false]; exact isOpen_univ) (fun j => by
        by_cases h : 0 < i.val ∧ i.val < N
        · simp only [h, and_self, if_true]; exact (hbad_dense i j h.1 h.2).2
        · simp only [h, if_false]; exact dense_univ)
  obtain ⟨v, hv_ball, hv_good⟩ := hgood_dense.inter_open_nonempty
    (Metric.ball (0 : E4) (ρ₀ / 4)) Metric.isOpen_ball ⟨0, Metric.mem_ball_self (by linarith)⟩
  have hv_norm : ‖v‖ < ρ₀ / 4 := by simpa [mem_ball_zero_iff] using hv_ball
  let Hv : ℝ × ℝ → E4 := fun p => H p + (p.1 * (1 - p.1)) • v
  -- No grid vertex maps into `Set.range g`!
  have hvertex_avoid : ∀ (i j : Fin (N + 1)), Hv (s_pt i, t_pt j) ∉ Set.range g := by
    intro i j
    by_cases hi0 : i.val = 0
    · have hs0 : s_pt i = 0 := by simp [s_pt, hi0]
      simp only [Hv, H, hs0, zero_mul, zero_smul, add_zero, sub_zero, one_smul]
      apply hγ₀_avoid (t_pt j) ⟨div_nonneg (Nat.cast_nonneg _) (le_of_lt hN_rpos),
        (div_le_one hN_rpos).mpr (by exact_mod_cast Nat.le_of_lt_succ j.isLt)⟩
      intro heq
      have hmul : (j.val : ℝ) * 4 = 3 * (N : ℝ) := by
        simp only [t_pt] at heq
        field_simp [ne_of_gt hN_rpos] at heq
        linarith
      have hnat : 4 * j.val = 3 * N := by exact_mod_cast (by linarith : (4 * j.val : ℝ) = 3 * N)
      omega
    · by_cases hiN : i.val = N
      · have hs1 : s_pt i = 1 := by simp [s_pt, hiN]
        simp only [Hv, H, hs1, sub_self, mul_zero, zero_smul, add_zero, zero_add, one_smul]
        exact hx₀_not_range
      · have hmem := Set.mem_iInter.mp (Set.mem_iInter.mp hv_good i) j
        have hi_int : 0 < i.val ∧ i.val < N := ⟨Nat.pos_of_ne_zero hi0, lt_of_le_of_ne (Nat.le_of_lt_succ i.isLt) hiN⟩
        simp only [hi_int, and_self, if_true, Set.mem_ofPred_eq] at hmem
        exact hmem
  -- Every grid square `Q_{i,j}` maps to a set of diameter `< ρ₀`!
  have hsq_diam : ∀ (i j : Fin N), ∀ p q : ℝ × ℝ,
      p.1 ∈ Icc (s_pt i.castSucc) (s_pt i.succ) →
      p.2 ∈ Icc (t_pt j.castSucc) (t_pt j.succ) →
      q.1 ∈ Icc (s_pt i.castSucc) (s_pt i.succ) →
      q.2 ∈ Icc (t_pt j.castSucc) (t_pt j.succ) →
      dist (Hv p) (Hv q) < ρ₀ := by
    intro i j p q hp1 hp2 hq1 hq2
    have hI_p : p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 :=
      ⟨⟨le_trans (div_nonneg (Nat.cast_nonneg _) (le_of_lt hN_rpos)) hp1.1,
        le_trans hp1.2 ((div_le_one hN_rpos).mpr (by exact_mod_cast i.isLt))⟩,
       ⟨le_trans (div_nonneg (Nat.cast_nonneg _) (le_of_lt hN_rpos)) hp2.1,
        le_trans hp2.2 ((div_le_one hN_rpos).mpr (by exact_mod_cast j.isLt))⟩⟩
    have hI_q : q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 :=
      ⟨⟨le_trans (div_nonneg (Nat.cast_nonneg _) (le_of_lt hN_rpos)) hq1.1,
        le_trans hq1.2 ((div_le_one hN_rpos).mpr (by exact_mod_cast i.isLt))⟩,
       ⟨le_trans (div_nonneg (Nat.cast_nonneg _) (le_of_lt hN_rpos)) hq2.1,
        le_trans hq2.2 ((div_le_one hN_rpos).mpr (by exact_mod_cast j.isLt))⟩⟩
    have hdpq : dist p q < η := by
      rw [Prod.dist_eq, max_lt_iff]
      constructor
      · rw [Real.dist_eq, abs_lt]
        have hstep : s_pt i.succ - s_pt i.castSucc = 1 / N := by
          simp [s_pt, Fin.val_succ, Fin.val_castSucc]; field_simp; ring
        constructor <;> linarith [hp1.1, hp1.2, hq1.1, hq1.2, hk1]
      · rw [Real.dist_eq, abs_lt]
        have hstep : t_pt j.succ - t_pt j.castSucc = 1 / N := by
          simp [t_pt, Fin.val_succ, Fin.val_castSucc]; field_simp; ring
        constructor <;> linarith [hp2.1, hp2.2, hq2.1, hq2.2, hk1]
    have hH_dist : dist (H p) (H q) < ρ₀ / 2 := hη p hI_p q hI_q hdpq
    have hpert : dist ((p.1 * (1 - p.1)) • v) ((q.1 * (1 - q.1)) • v) < ρ₀ / 2 := by
      rw [dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs]
      have hbd_p : 0 ≤ p.1 * (1 - p.1) ∧ p.1 * (1 - p.1) ≤ 1/4 :=
        ⟨mul_nonneg hI_p.1.1 (sub_nonneg.mpr hI_p.1.2), by nlinarith [sq_nonneg (p.1 - 1/2)]⟩
      have hbd_q : 0 ≤ q.1 * (1 - q.1) ∧ q.1 * (1 - q.1) ≤ 1/4 :=
        ⟨mul_nonneg hI_q.1.1 (sub_nonneg.mpr hI_q.1.2), by nlinarith [sq_nonneg (q.1 - 1/2)]⟩
      have hdiff : |p.1 * (1 - p.1) - q.1 * (1 - q.1)| ≤ 1 := by
        rw [abs_le]; constructor <;> linarith
      calc |p.1 * (1 - p.1) - q.1 * (1 - q.1)| * ‖v‖
          ≤ 1 * ‖v‖ := mul_le_mul_of_nonneg_right hdiff (norm_nonneg v)
        _ = ‖v‖ := one_mul _
        _ < ρ₀ / 4 := hv_norm
        _ < ρ₀ / 2 := by linarith
    calc dist (Hv p) (Hv q)
        ≤ ‖(H p - H q) + ((p.1 * (1 - p.1)) • v - (q.1 * (1 - q.1)) • v)‖ := by
          rw [dist_eq_norm]; refine le_of_eq (congr_arg norm ?_); simp [Hv]; abel
      _ ≤ ‖H p - H q‖ + ‖(p.1 * (1 - p.1)) • v - (q.1 * (1 - q.1)) • v‖ := norm_add_le _ _
      _ = dist (H p) (H q) + dist ((p.1 * (1 - p.1)) • v) ((q.1 * (1 - q.1)) • v) := by
          simp [dist_eq_norm]
      _ < ρ₀ / 2 + ρ₀ / 2 := add_lt_add hH_dist hpert
      _ = ρ₀ := by ring
  -- Step 4: `ZMod 2` edge parity!
  let sgnZ : ℝ → ZMod 2 := fun r => if 0 < r then 0 else 1
  have hsgnZ_mul : ∀ {a b : ℝ}, a ≠ 0 → b ≠ 0 → sgnZ (a * b) = sgnZ a + sgnZ b := by
    intro a b ha hb
    rcases lt_or_gt_of_ne ha with ha' | ha' <;> rcases lt_or_gt_of_ne hb with hb' | hb'
    · have : 0 < a * b := mul_pos_of_neg_of_neg ha' hb'
      simp [sgnZ, this, not_lt.mpr (le_of_lt ha'), not_lt.mpr (le_of_lt hb')]; decide
    · have : ¬(0 < a * b) := not_lt.mpr (le_of_lt (mul_neg_of_neg_of_pos ha' hb'))
      simp [sgnZ, this, not_lt.mpr (le_of_lt ha'), hb']
    · have : ¬(0 < a * b) := not_lt.mpr (le_of_lt (mul_neg_of_pos_of_neg ha' hb'))
      simp [sgnZ, this, ha', not_lt.mpr (le_of_lt hb')]
    · have : 0 < a * b := mul_pos ha' hb'
      simp [sgnZ, this, ha', hb']
  let edgePar : Set E4 → E4 → E4 → ZMod 2 := fun E a b =>
    if h : (E ∩ Set.range g).Nonempty then
      let q := Classical.choose (hleb₀ _ (Classical.choose_spec h).2)
      sgnZ ((S q).φ a * (S q).φ b)
    else 0
  have hedgePar_eq_of_chart : ∀ (E : Set E4) (a b : E4) (q : M),
      IsConnected E → a ∈ E → b ∈ E → a ∉ Set.range g → b ∉ Set.range g →
      E ⊆ (S q).W →
      (∀ x ∈ E, ∀ y ∈ E, dist x y < ρ₀) →
      edgePar E a b = sgnZ ((S q).φ a) + sgnZ ((S q).φ b) := by
    intro E a b q hE_conn ha hb ha_nr hb_nr hE_sub hE_diam
    have ha_nz : (S q).φ a ≠ 0 := fun h => ha_nr (((S q).zero_iff a (hE_sub ha)).mpr h)
    have hb_nz : (S q).φ b ≠ 0 := fun h => hb_nr (((S q).zero_iff b (hE_sub hb)).mpr h)
    rw [← hsgnZ_mul ha_nz hb_nz]
    by_cases hne : (E ∩ Set.range g).Nonempty
    · simp only [edgePar, hne, dif_pos]
      set z := Classical.choose hne
      have hz := Classical.choose_spec hne
      set q₁ := Classical.choose (hleb₀ z hz.2)
      have hq₁_ball := Classical.choose_spec (hleb₀ z hz.2)
      have hq₁_sub : E ⊆ (S q₁).W := fun x hx =>
        hq₁_ball (Metric.mem_ball.mpr (hE_diam x hx z hz.1))
      have hconst := overlap_sign_const hg (S q₁) (S q) hE_conn (subset_inter hq₁_sub hE_sub) a b ha hb
      simp only [ha_nr, hb_nr, if_false, decide_eq_decide] at hconst
      have h1a : (S q₁).φ a ≠ 0 := fun h => ha_nr (((S q₁).zero_iff a (hq₁_sub ha)).mpr h)
      have h1b : (S q₁).φ b ≠ 0 := fun h => hb_nr (((S q₁).zero_iff b (hq₁_sub hb)).mpr h)
      have hiff : (0 < (S q₁).φ a * (S q₁).φ b) ↔ (0 < (S q).φ a * (S q).φ b) := by
        have hprod_pos : 0 < ((S q₁).φ a * (S q).φ a) * ((S q₁).φ b * (S q).φ b) := by
          by_cases hp : 0 < (S q₁).φ a * (S q).φ a
          · exact mul_pos hp (hconst.mp hp)
          · have h1n : (S q₁).φ a * (S q).φ a < 0 :=
              lt_of_le_of_ne (not_lt.mp hp) (mul_ne_zero h1a ha_nz)
            have h2n : (S q₁).φ b * (S q).φ b < 0 :=
              lt_of_le_of_ne (not_lt.mp (fun h => hp (hconst.mpr h))) (mul_ne_zero h1b hb_nz)
            exact mul_pos_of_neg_of_neg h1n h2n
        rw [show ((S q₁).φ a * (S q).φ a) * ((S q₁).φ b * (S q).φ b) =
            ((S q₁).φ a * (S q₁).φ b) * ((S q).φ a * (S q).φ b) by ring] at hprod_pos
        constructor
        · intro h1; by_contra h2
          have h2n : (S q).φ a * (S q).φ b < 0 :=
            lt_of_le_of_ne (not_lt.mp h2) (mul_ne_zero ha_nz hb_nz)
          linarith [mul_neg_of_pos_of_neg h1 h2n]
        · intro h2; by_contra h1
          have h1n : (S q₁).φ a * (S q₁).φ b < 0 :=
            lt_of_le_of_ne (not_lt.mp h1) (mul_ne_zero h1a h1b)
          linarith [mul_neg_of_neg_of_pos h1n h2]
      simp [sgnZ, hiff]
    · simp only [edgePar, hne, dite_false]
      have hnz : ∀ x ∈ E, (S q).φ x ≠ 0 := fun x hx h0 =>
        hne ⟨x, hx, ((S q).zero_iff x (hE_sub hx)).mpr h0⟩
      have hpos : 0 < (S q).φ a * (S q).φ b := by
        have hcont : ContinuousOn (S q).φ E := fun x hx =>
          ((S q).contDiffAt_φ x (hE_sub hx)).continuousAt.continuousWithinAt
        rcases lt_or_gt_of_ne ha_nz with ha' | ha' <;> rcases lt_or_gt_of_ne hb_nz with hb' | hb'
        · exact mul_pos_of_neg_of_neg ha' hb'
        · exfalso
          obtain ⟨z, hz, hz0⟩ := hE_conn.isPreconnected.intermediate_value₂ ha hb hcont continuousOn_const
            (le_of_lt ha') (le_of_lt hb')
          exact hnz z hz hz0
        · exfalso
          obtain ⟨z, hz, hz0⟩ := hE_conn.isPreconnected.intermediate_value₂ hb ha hcont continuousOn_const
            (le_of_lt hb') (le_of_lt ha')
          exact hnz z hz hz0
        · exact mul_pos ha' hb'
      simp [sgnZ, hpos]
  let hEdge : Fin (N + 1) → Fin N → ZMod 2 := fun i j =>
    edgePar (Hv '' (({s_pt i} : Set ℝ) ×ˢ Icc (t_pt j.castSucc) (t_pt j.succ)))
      (Hv (s_pt i, t_pt j.castSucc)) (Hv (s_pt i, t_pt j.succ))
  let vEdge : Fin N → Fin (N + 1) → ZMod 2 := fun i j =>
    edgePar (Hv '' (Icc (s_pt i.castSucc) (s_pt i.succ) ×ˢ ({t_pt j} : Set ℝ)))
      (Hv (s_pt i.castSucc, t_pt j)) (Hv (s_pt i.succ, t_pt j))
  -- Every grid square boundary sums to 0!
  have hsq_sum : ∀ (i j : Fin N),
      hEdge i.castSucc j + hEdge i.succ j + vEdge i j.castSucc + vEdge i j.succ = 0 := by
    intro i j
    let Q : Set (ℝ × ℝ) := Icc (s_pt i.castSucc) (s_pt i.succ) ×ˢ Icc (t_pt j.castSucc) (t_pt j.succ)
    have hHv_cont : ContinuousOn Hv Q := by
      have hQ_sub : Q ⊆ Icc 0 1 ×ˢ Icc 0 1 := by
        intro ⟨s, t⟩ ⟨hs, ht⟩
        exact ⟨⟨le_trans (div_nonneg (Nat.cast_nonneg _) (le_of_lt hN_rpos)) hs.1,
          le_trans hs.2 ((div_le_one hN_rpos).mpr (by exact_mod_cast i.isLt))⟩,
         ⟨le_trans (div_nonneg (Nat.cast_nonneg _) (le_of_lt hN_rpos)) ht.1,
          le_trans ht.2 ((div_le_one hN_rpos).mpr (by exact_mod_cast j.isLt))⟩⟩
      exact (hH_cont.mono hQ_sub).add ((continuous_fst.mul (continuous_const (y := (1 : ℝ)).sub continuous_fst)).continuousOn.smul (continuous_const (y := v)).continuousOn)
    have hE_conn : ∀ (A : Set (ℝ × ℝ)), IsConnected A → A ⊆ Q → IsConnected (Hv '' A) :=
      fun A hA hAQ => hA.image Hv (hHv_cont.mono hAQ)
    by_cases hhit : (Hv '' Q ∩ Set.range g).Nonempty
    · obtain ⟨z, ⟨p₀, hp₀, rfl⟩, hz_range⟩ := hhit
      obtain ⟨q, hq_sub⟩ := hleb₀ (Hv p₀) hz_range
      have hQ_W : Hv '' Q ⊆ (S q).W := by
        rintro _ ⟨p, hp, rfl⟩
        exact hq_sub (Metric.mem_ball.mpr (hsq_diam i j p p₀ hp.1 hp.2 hp₀.1 hp₀.2))
      have hs_le : s_pt i.castSucc ≤ s_pt i.succ := by
        simp only [s_pt, Fin.val_castSucc, Fin.val_succ]; gcongr; exact Nat.le_succ _
      have ht_le : t_pt j.castSucc ≤ t_pt j.succ := by
        simp only [t_pt, Fin.val_castSucc, Fin.val_succ]; gcongr; exact Nat.le_succ _
      have h1 := hedgePar_eq_of_chart _ _ _ q
        (hE_conn _ (isConnected_singleton.prod (isConnected_Icc ht_le))
          (by rintro ⟨s, t⟩ ⟨hs, ht⟩; have := mem_singleton_iff.mp hs; exact ⟨⟨by rw [this], by rw [this]; exact hs_le⟩, ht⟩))
        ⟨(s_pt i.castSucc, t_pt j.castSucc), ⟨rfl, left_mem_Icc.mpr ht_le⟩, rfl⟩
        ⟨(s_pt i.castSucc, t_pt j.succ), ⟨rfl, right_mem_Icc.mpr ht_le⟩, rfl⟩
        (hvertex_avoid i.castSucc j.castSucc) (hvertex_avoid i.castSucc j.succ)
        (Set.image_mono (by rintro ⟨s, t⟩ ⟨hs, ht⟩; have := mem_singleton_iff.mp hs; exact ⟨⟨by rw [this], by rw [this]; exact hs_le⟩, ht⟩) |>.trans hQ_W)
        (by rintro _ ⟨⟨s1, t1⟩, ⟨hs1, ht1⟩, rfl⟩ _ ⟨⟨s2, t2⟩, ⟨hs2, ht2⟩, rfl⟩
            have hs1' := mem_singleton_iff.mp hs1; have hs2' := mem_singleton_iff.mp hs2
            exact hsq_diam i j (s1, t1) (s2, t2) ⟨by rw [hs1'], by rw [hs1']; exact hs_le⟩ ht1
              ⟨by rw [hs2'], by rw [hs2']; exact hs_le⟩ ht2)
      have h2 := hedgePar_eq_of_chart _ _ _ q
        (hE_conn _ (isConnected_singleton.prod (isConnected_Icc ht_le))
          (by rintro ⟨s, t⟩ ⟨hs, ht⟩; have := mem_singleton_iff.mp hs; exact ⟨⟨by rw [this]; exact hs_le, by rw [this]⟩, ht⟩))
        ⟨(s_pt i.succ, t_pt j.castSucc), ⟨rfl, left_mem_Icc.mpr ht_le⟩, rfl⟩
        ⟨(s_pt i.succ, t_pt j.succ), ⟨rfl, right_mem_Icc.mpr ht_le⟩, rfl⟩
        (hvertex_avoid i.succ j.castSucc) (hvertex_avoid i.succ j.succ)
        (Set.image_mono (by rintro ⟨s, t⟩ ⟨hs, ht⟩; have := mem_singleton_iff.mp hs; exact ⟨⟨by rw [this]; exact hs_le, by rw [this]⟩, ht⟩) |>.trans hQ_W)
        (by rintro _ ⟨⟨s1, t1⟩, ⟨hs1, ht1⟩, rfl⟩ _ ⟨⟨s2, t2⟩, ⟨hs2, ht2⟩, rfl⟩
            have hs1' := mem_singleton_iff.mp hs1; have hs2' := mem_singleton_iff.mp hs2
            exact hsq_diam i j (s1, t1) (s2, t2) ⟨by rw [hs1']; exact hs_le, by rw [hs1']⟩ ht1
              ⟨by rw [hs2']; exact hs_le, by rw [hs2']⟩ ht2)
      have h3 := hedgePar_eq_of_chart _ _ _ q
        (hE_conn _ ((isConnected_Icc hs_le).prod isConnected_singleton)
          (by rintro ⟨s, t⟩ ⟨hs, ht⟩; have := mem_singleton_iff.mp ht; exact ⟨hs, ⟨by rw [this], by rw [this]; exact ht_le⟩⟩))
        ⟨(s_pt i.castSucc, t_pt j.castSucc), ⟨left_mem_Icc.mpr hs_le, rfl⟩, rfl⟩
        ⟨(s_pt i.succ, t_pt j.castSucc), ⟨right_mem_Icc.mpr hs_le, rfl⟩, rfl⟩
        (hvertex_avoid i.castSucc j.castSucc) (hvertex_avoid i.succ j.castSucc)
        (Set.image_mono (by rintro ⟨s, t⟩ ⟨hs, ht⟩; have := mem_singleton_iff.mp ht; exact ⟨hs, ⟨by rw [this], by rw [this]; exact ht_le⟩⟩) |>.trans hQ_W)
        (by rintro _ ⟨⟨s1, t1⟩, ⟨hs1, ht1⟩, rfl⟩ _ ⟨⟨s2, t2⟩, ⟨hs2, ht2⟩, rfl⟩
            have ht1' := mem_singleton_iff.mp ht1; have ht2' := mem_singleton_iff.mp ht2
            exact hsq_diam i j (s1, t1) (s2, t2) hs1 ⟨by rw [ht1'], by rw [ht1']; exact ht_le⟩
              hs2 ⟨by rw [ht2'], by rw [ht2']; exact ht_le⟩)
      have h4 := hedgePar_eq_of_chart _ _ _ q
        (hE_conn _ ((isConnected_Icc hs_le).prod isConnected_singleton)
          (by rintro ⟨s, t⟩ ⟨hs, ht⟩; have := mem_singleton_iff.mp ht; exact ⟨hs, ⟨by rw [this]; exact ht_le, by rw [this]⟩⟩))
        ⟨(s_pt i.castSucc, t_pt j.succ), ⟨left_mem_Icc.mpr hs_le, rfl⟩, rfl⟩
        ⟨(s_pt i.succ, t_pt j.succ), ⟨right_mem_Icc.mpr hs_le, rfl⟩, rfl⟩
        (hvertex_avoid i.castSucc j.succ) (hvertex_avoid i.succ j.succ)
        (Set.image_mono (by rintro ⟨s, t⟩ ⟨hs, ht⟩; have := mem_singleton_iff.mp ht; exact ⟨hs, ⟨by rw [this]; exact ht_le, by rw [this]⟩⟩) |>.trans hQ_W)
        (by rintro _ ⟨⟨s1, t1⟩, ⟨hs1, ht1⟩, rfl⟩ _ ⟨⟨s2, t2⟩, ⟨hs2, ht2⟩, rfl⟩
            have ht1' := mem_singleton_iff.mp ht1; have ht2' := mem_singleton_iff.mp ht2
            exact hsq_diam i j (s1, t1) (s2, t2) hs1 ⟨by rw [ht1']; exact ht_le, by rw [ht1']⟩
              hs2 ⟨by rw [ht2']; exact ht_le, by rw [ht2']⟩)
      change edgePar _ _ _ + edgePar _ _ _ + edgePar _ _ _ + edgePar _ _ _ = 0
      rw [h1, h2, h3, h4]
      have h2x : ∀ x : ZMod 2, x + x = 0 := CharTwo.add_self_eq_zero
      calc (sgnZ ((S q).φ (Hv (s_pt i.castSucc, t_pt j.castSucc))) +
              sgnZ ((S q).φ (Hv (s_pt i.castSucc, t_pt j.succ)))) +
            (sgnZ ((S q).φ (Hv (s_pt i.succ, t_pt j.castSucc))) +
              sgnZ ((S q).φ (Hv (s_pt i.succ, t_pt j.succ)))) +
            (sgnZ ((S q).φ (Hv (s_pt i.castSucc, t_pt j.castSucc))) +
              sgnZ ((S q).φ (Hv (s_pt i.succ, t_pt j.castSucc)))) +
            (sgnZ ((S q).φ (Hv (s_pt i.castSucc, t_pt j.succ))) +
              sgnZ ((S q).φ (Hv (s_pt i.succ, t_pt j.succ))))
          = (sgnZ ((S q).φ (Hv (s_pt i.castSucc, t_pt j.castSucc))) +
              sgnZ ((S q).φ (Hv (s_pt i.castSucc, t_pt j.castSucc)))) +
            (sgnZ ((S q).φ (Hv (s_pt i.castSucc, t_pt j.succ))) +
              sgnZ ((S q).φ (Hv (s_pt i.castSucc, t_pt j.succ)))) +
            (sgnZ ((S q).φ (Hv (s_pt i.succ, t_pt j.castSucc))) +
              sgnZ ((S q).φ (Hv (s_pt i.succ, t_pt j.castSucc)))) +
            (sgnZ ((S q).φ (Hv (s_pt i.succ, t_pt j.succ))) +
              sgnZ ((S q).φ (Hv (s_pt i.succ, t_pt j.succ)))) := by ring
        _ = 0 := by simp [h2x]
    · -- Square avoids `Set.range g` completely: all 4 edges are 0!
      have hempty : ∀ A, A ⊆ Q → ¬(Hv '' A ∩ Set.range g).Nonempty :=
        fun A hA h => hhit (h.mono (inter_subset_inter_left _ (image_mono hA)))
      have hs_le : s_pt i.castSucc ≤ s_pt i.succ := by
        simp only [s_pt, Fin.val_castSucc, Fin.val_succ]; gcongr; exact Nat.le_succ _
      have ht_le : t_pt j.castSucc ≤ t_pt j.succ := by
        simp only [t_pt, Fin.val_castSucc, Fin.val_succ]; gcongr; exact Nat.le_succ _
      have h1e := hempty (({s_pt i.castSucc} : Set ℝ) ×ˢ Icc (t_pt j.castSucc) (t_pt j.succ))
        (by rintro ⟨s, t⟩ ⟨hs, ht⟩; exact ⟨⟨by rw [mem_singleton_iff.mp hs], by rw [mem_singleton_iff.mp hs]; exact hs_le⟩, ht⟩)
      have h2e := hempty (({s_pt i.succ} : Set ℝ) ×ˢ Icc (t_pt j.castSucc) (t_pt j.succ))
        (by rintro ⟨s, t⟩ ⟨hs, ht⟩; exact ⟨⟨by rw [mem_singleton_iff.mp hs]; exact hs_le, by rw [mem_singleton_iff.mp hs]⟩, ht⟩)
      have h3e := hempty (Icc (s_pt i.castSucc) (s_pt i.succ) ×ˢ ({t_pt j.castSucc} : Set ℝ))
        (by rintro ⟨s, t⟩ ⟨hs, ht⟩; exact ⟨hs, ⟨by rw [mem_singleton_iff.mp ht], by rw [mem_singleton_iff.mp ht]; exact ht_le⟩⟩)
      have h4e := hempty (Icc (s_pt i.castSucc) (s_pt i.succ) ×ˢ ({t_pt j.succ} : Set ℝ))
        (by rintro ⟨s, t⟩ ⟨hs, ht⟩; exact ⟨hs, ⟨by rw [mem_singleton_iff.mp ht]; exact ht_le, by rw [mem_singleton_iff.mp ht]⟩⟩)
      simp only [hEdge, vEdge, edgePar, h1e, h2e, h3e, h4e, dite_false, add_zero]
  -- Telescope the sum over all `i, j : Fin N`!
  have htel : ∀ (n : ℕ) (f : Fin (n + 1) → ZMod 2),
      ∑ i : Fin n, (f i.castSucc + f i.succ) = f 0 + f (Fin.last n) := by
    intro n
    induction n with
    | zero => intro f; simp [CharTwo.add_self_eq_zero]
    | succ n ih =>
      intro f
      rw [Fin.sum_univ_castSucc]
      have hprev := ih (fun i => f i.castSucc)
      change (∑ i : Fin n, (f i.castSucc.castSucc + f i.succ.castSucc)) +
        (f (Fin.last n).castSucc + f (Fin.last (n + 1))) = f 0 + f (Fin.last (n + 1))
      rw [hprev]
      rw [Fin.castSucc_zero]
      rw [show (f 0 + f (Fin.last n).castSucc) + (f (Fin.last n).castSucc + f (Fin.last (n + 1))) =
        f 0 + (f (Fin.last n).castSucc + f (Fin.last n).castSucc) + f (Fin.last (n + 1)) by ring]
      rw [CharTwo.add_self_eq_zero, add_zero]
  have htop_bot : ∀ i : Fin N, vEdge i 0 = vEdge i (Fin.last N) := by
    intro i
    have ht0 : t_pt 0 = 0 := by simp [t_pt]
    have ht1 : t_pt (Fin.last N) = 1 := by simp [t_pt]
    have heq_Hv : ∀ s : ℝ, Hv (s, 0) = Hv (s, 1) := fun s => by simp [Hv, H, hγ₀_01]
    simp only [vEdge, ht0, ht1]
    congr 1
    · ext x; simp [heq_Hv]
    · exact heq_Hv _
    · exact heq_Hv _
  have htotal : (∑ j : Fin N, hEdge 0 j) + (∑ j : Fin N, hEdge (Fin.last N) j) = 0 := by
    have h0 : ∑ i : Fin N, ∑ j : Fin N,
        (hEdge i.castSucc j + hEdge i.succ j + vEdge i j.castSucc + vEdge i j.succ) = 0 :=
      Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => hsq_sum i j
    have hsplit : (∑ i : Fin N, ∑ j : Fin N,
        (hEdge i.castSucc j + hEdge i.succ j + vEdge i j.castSucc + vEdge i j.succ)) =
      (∑ j : Fin N, ∑ i : Fin N, (hEdge i.castSucc j + hEdge i.succ j)) +
      (∑ i : Fin N, ∑ j : Fin N, (vEdge i j.castSucc + vEdge i j.succ)) := by
      have ha : ∀ i j : Fin N,
          hEdge i.castSucc j + hEdge i.succ j + vEdge i j.castSucc + vEdge i j.succ =
          (hEdge i.castSucc j + hEdge i.succ j) + (vEdge i j.castSucc + vEdge i j.succ) :=
        fun _ _ => by ring
      calc (∑ i : Fin N, ∑ j : Fin N,
            (hEdge i.castSucc j + hEdge i.succ j + vEdge i j.castSucc + vEdge i j.succ))
          = (∑ i : Fin N, ∑ j : Fin N,
              ((hEdge i.castSucc j + hEdge i.succ j) + (vEdge i j.castSucc + vEdge i j.succ))) := by
            simp_rw [ha]
        _ = (∑ i : Fin N, ∑ j : Fin N, (hEdge i.castSucc j + hEdge i.succ j)) +
            (∑ i : Fin N, ∑ j : Fin N, (vEdge i j.castSucc + vEdge i j.succ)) := by
            simp_rw [Finset.sum_add_distrib]
        _ = (∑ j : Fin N, ∑ i : Fin N, (hEdge i.castSucc j + hEdge i.succ j)) +
            (∑ i : Fin N, ∑ j : Fin N, (vEdge i j.castSucc + vEdge i j.succ)) := by
            apply congr_arg₂ (· + ·) _ rfl
            exact Finset.sum_comm
    rw [hsplit] at h0
    have hleft_tel : ∀ j : Fin N, ∑ i : Fin N, (hEdge i.castSucc j + hEdge i.succ j) =
        hEdge 0 j + hEdge (Fin.last N) j := fun j => htel N (fun i => hEdge i j)
    have hright_tel : ∀ i : Fin N, ∑ j : Fin N, (vEdge i j.castSucc + vEdge i j.succ) =
        vEdge i 0 + vEdge i (Fin.last N) := fun i => htel N (fun j => vEdge i j)
    simp_rw [hleft_tel, hright_tel] at h0
    have hv_zero : ∑ i : Fin N, (vEdge i 0 + vEdge i (Fin.last N)) = 0 :=
      Finset.sum_eq_zero fun i _ => by rw [htop_bot i]; exact CharTwo.add_self_eq_zero _
    rw [hv_zero, add_zero] at h0
    have hsum_add : (∑ j : Fin N, (hEdge 0 j + hEdge (Fin.last N) j)) =
        (∑ j : Fin N, hEdge 0 j) + (∑ j : Fin N, hEdge (Fin.last N) j) :=
      Finset.sum_add_distrib
    rw [← hsum_add]
    exact h0
  -- Right boundary edges all avoid `Set.range g` (they map constantly to `x₀`), so sum to 0!
  have hright_zero : ∑ j : Fin N, hEdge (Fin.last N) j = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    have hs1 : s_pt (Fin.last N) = 1 := by simp [s_pt]
    have hempty : ¬(Hv '' (({s_pt (Fin.last N)} : Set ℝ) ×ˢ Icc (t_pt j.castSucc) (t_pt j.succ)) ∩ Set.range g).Nonempty := by
      rintro ⟨_, ⟨⟨s, t⟩, ⟨rfl, _⟩, rfl⟩, hmem⟩
      simp only [Hv, H, hs1, sub_self, mul_zero, zero_smul, add_zero, zero_add, one_smul] at hmem
      exact hx₀_not_range hmem
    simp only [hEdge, edgePar]
    exact dif_neg (fun h => hempty (by
      obtain ⟨_, ⟨⟨s, t⟩, ⟨hs, ht⟩, rfl⟩, hmem⟩ := h
      exact ⟨Hv (s, t), ⟨(s, t), ⟨hs, ht⟩, rfl⟩, hmem⟩))
  rw [hright_zero, add_zero] at htotal
  -- Left boundary edges: ONLY `j* = 3*k + 1` crosses `Set.range g`, with parity `1`!
  let jStar : Fin N := ⟨3 * k + 1, by omega⟩
  have hleft_val : ∀ j : Fin N, hEdge 0 j = if j = jStar then 1 else 0 := by
    intro j
    have hs0 : s_pt 0 = 0 := by simp [s_pt]
    have hE_eq : Hv '' (({s_pt 0} : Set ℝ) ×ˢ Icc (t_pt j.castSucc) (t_pt j.succ)) =
        γ₀ '' Icc (t_pt j.castSucc) (t_pt j.succ) := by
      ext x; simp [Hv, H, hs0]
    by_cases hj : j = jStar
    · subst hj
      simp only [if_true, hEdge, hE_eq]
      have ht_lo : t_pt jStar.castSucc = (3 * k + 1 : ℝ) / N := by simp [t_pt, jStar]
      have ht_hi : t_pt jStar.succ = (3 * k + 2 : ℝ) / N := by simp [t_pt, jStar, Nat.cast_add]; ring
      have ht_lo_ge : (1 / 2 : ℝ) ≤ t_pt jStar.castSucc := by
        rw [ht_lo]; rw [div_le_div_iff₀ (by norm_num) hN_rpos]
        have : (N : ℝ) = 4 * k + 2 := by exact_mod_cast rfl
        linarith
      have hmid_mem : (3 / 4 : ℝ) ∈ Icc (t_pt jStar.castSucc) (t_pt jStar.succ) := by
        rw [ht_lo, ht_hi]
        have : (N : ℝ) = 4 * k + 2 := by exact_mod_cast rfl
        constructor <;> rw [div_le_div_iff₀] <;> linarith
      have hhit : (γ₀ '' Icc (t_pt jStar.castSucc) (t_pt jStar.succ) ∩ Set.range g).Nonempty := by
        refine ⟨g q₀, ⟨3 / 4, hmid_mem, ?_⟩, ⟨q₀, rfl⟩⟩
        have : ¬((3 / 4 : ℝ) ≤ 1 / 2) := by norm_num
        simp [γ₀]; norm_num
      have hsub_S0 : γ₀ '' Icc (t_pt jStar.castSucc) (t_pt jStar.succ) ⊆ (S q₀).W := by
        rintro _ ⟨t, ht, rfl⟩
        have hdist : dist (Hv (0, t)) (Hv (0, 3 / 4)) < ρ₀ :=
          hsq_diam ⟨0, hN_pos⟩ jStar (0, t) (0, 3 / 4)
            ⟨by simp [s_pt], by simp only [s_pt, Fin.val_succ, zero_add]; positivity⟩ ht
            ⟨by simp [s_pt], by simp only [s_pt, Fin.val_succ, zero_add]; positivity⟩ hmid_mem
        have hHv_t : Hv (0, t) = γ₀ t := by simp [Hv, H]
        have hHv_m : Hv (0, 3 / 4) = g q₀ := by
          simp [Hv, H, γ₀]; norm_num
        rw [hHv_t, hHv_m] at hdist
        exact hball_S0 (Metric.mem_ball.mpr hdist)
      -- Evaluate `sgnZ ((S q₀).φ (γ₀ t_lo)) + sgnZ ((S q₀).φ (γ₀ t_hi)) = 1`!
      have hc_lo : (4 * t_pt jStar.castSucc - 3) * (δ / 2) = -(δ / N) := by
        rw [ht_lo]; have : (N : ℝ) = 4 * k + 2 := by exact_mod_cast rfl
        field_simp; linarith
      have hc_hi : (4 * t_pt jStar.succ - 3) * (δ / 2) = δ / N := by
        rw [ht_hi]; have : (N : ℝ) = 4 * k + 2 := by exact_mod_cast rfl
        field_simp; linarith
      have hγ_lo : γ₀ (t_pt jStar.castSucc) = g q₀ + (-(δ / N)) • n₀ := by
        have hge := ht_lo_ge
        by_cases hle : t_pt jStar.castSucc ≤ 1/2
        · have heq : t_pt jStar.castSucc = 1/2 := le_antisymm hle hge
          have h2 : 2 * t_pt jStar.castSucc = 1 := by linarith
          dsimp only [γ₀]
          rw [if_pos hle, h2, hα1, hν1]
          have : -(δ / N) = -(δ / 2) := by
            rw [ht_lo] at heq; have : (N : ℝ) = 4 * k + 2 := by exact_mod_cast rfl
            field_simp at heq ⊢; linarith
          rw [this, neg_smul, smul_neg]
        · dsimp only [γ₀]; rw [if_neg hle, hc_lo]
      have hγ_hi : γ₀ (t_pt jStar.succ) = g q₀ + (δ / N) • n₀ := by
        have hgt : ¬(t_pt jStar.succ ≤ 1/2) := by
          have : (N : ℝ) = 4 * k + 2 := by exact_mod_cast rfl
          rw [ht_hi]; intro hle; rw [div_le_div_iff₀ hN_rpos (by norm_num)] at hle; linarith
        dsimp only [γ₀]; rw [if_neg hgt, hc_hi]
      have hφ_lo : (S q₀).φ (γ₀ (t_pt jStar.castSucc)) = sgn₀ * (-(δ / N)) := by
        rw [hγ_lo]; exact hS0_line _ ⟨by linarith, by linarith [div_pos hδ_pos hN_rpos, (S q₀).hε]⟩
      have hφ_hi : (S q₀).φ (γ₀ (t_pt jStar.succ)) = sgn₀ * (δ / N) := by
        rw [hγ_hi]; exact hS0_line _ ⟨by linarith [div_pos hδ_pos hN_rpos, (S q₀).hε], hk2⟩
      have hprod_neg : ¬(0 < (S q₀).φ (γ₀ (t_pt jStar.castSucc)) * (S q₀).φ (γ₀ (t_pt jStar.succ))) := by
        rw [hφ_lo, hφ_hi]
        have hsgn_sq : sgn₀ ^ 2 = 1 := by by_cases h : n₀ = (S q₀).n <;> simp [sgn₀, h]
        have : sgn₀ * (-(δ / N)) * (sgn₀ * (δ / N)) = -(δ / N) ^ 2 := by
          calc _ = -(sgn₀ ^ 2 * (δ / N) ^ 2) := by ring
            _ = -(δ / N) ^ 2 := by rw [hsgn_sq, one_mul]
        rw [this]
        have : 0 < (δ / N) ^ 2 := by positivity
        linarith
      have ha_nr0 : γ₀ (t_pt jStar.castSucc) ∉ Set.range g := by simpa [Hv, H, hs0] using hvertex_avoid 0 jStar.castSucc
      have hb_nr0 : γ₀ (t_pt jStar.succ) ∉ Set.range g := by simpa [Hv, H, hs0] using hvertex_avoid 0 jStar.succ
      have ht_lo_le_hi : t_pt jStar.castSucc ≤ t_pt jStar.succ := by
        rw [ht_lo, ht_hi]; gcongr; norm_num
      have hlo_mem : γ₀ (t_pt jStar.castSucc) ∈ γ₀ '' Icc (t_pt jStar.castSucc) (t_pt jStar.succ) :=
        ⟨t_pt jStar.castSucc, left_mem_Icc.mpr ht_lo_le_hi, rfl⟩
      have hhi_mem : γ₀ (t_pt jStar.succ) ∈ γ₀ '' Icc (t_pt jStar.castSucc) (t_pt jStar.succ) :=
        ⟨t_pt jStar.succ, right_mem_Icc.mpr ht_lo_le_hi, rfl⟩
      have hpar := hedgePar_eq_of_chart (γ₀ '' Icc (t_pt jStar.castSucc) (t_pt jStar.succ))
        (γ₀ (t_pt jStar.castSucc)) (γ₀ (t_pt jStar.succ)) q₀
        ((isConnected_Icc ht_lo_le_hi).image γ₀ (hγ₀_cont.mono (fun t ht =>
          ⟨le_trans (div_nonneg (Nat.cast_nonneg _) (le_of_lt hN_rpos)) ht.1,
           le_trans ht.2 ((div_le_one hN_rpos).mpr (by exact_mod_cast jStar.isLt))⟩)))
        hlo_mem hhi_mem ha_nr0 hb_nr0 hsub_S0
        (by
          rintro _ ⟨t1, ht1, rfl⟩ _ ⟨t2, ht2, rfl⟩
          have hdist := hsq_diam ⟨0, hN_pos⟩ jStar (0, t1) (0, t2)
            ⟨by simp [s_pt], by simp only [s_pt, Fin.val_succ, zero_add]; positivity⟩ ht1
            ⟨by simp [s_pt], by simp only [s_pt, Fin.val_succ, zero_add]; positivity⟩ ht2
          simpa [Hv, H] using hdist)
      have ha_nz0 : (S q₀).φ (γ₀ (t_pt jStar.castSucc)) ≠ 0 := fun h =>
        ha_nr0 (((S q₀).zero_iff _ (hsub_S0 hlo_mem)).mpr h)
      have hb_nz0 : (S q₀).φ (γ₀ (t_pt jStar.succ)) ≠ 0 := fun h =>
        hb_nr0 (((S q₀).zero_iff _ (hsub_S0 hhi_mem)).mpr h)
      rw [← hsgnZ_mul ha_nz0 hb_nz0] at hpar
      simp only [Hv, H, hs0, zero_mul, zero_smul, add_zero, sub_zero, one_smul]
      rw [hpar]
      simp [sgnZ, hprod_neg]
    · simp only [hj, if_false, hEdge, hE_eq]
      have hempty : ¬(γ₀ '' Icc (t_pt j.castSucc) (t_pt j.succ) ∩ Set.range g).Nonempty := by
        rintro ⟨_, ⟨t, ht, rfl⟩, hmem⟩
        have ht_ne : t ≠ 3 / 4 := by
          intro heq; subst heq
          apply hj
          apply Fin.ext
          have hNr : (N : ℝ) = 4 * (k : ℝ) + 2 := by dsimp [N]; push_cast; ring
          have hlo : (j.val : ℝ) * 4 ≤ 3 * (4 * (k : ℝ) + 2) := by
            have h1 : (j.val : ℝ) / N ≤ 3 / 4 := ht.1
            have := (div_le_div_iff₀ hN_rpos (by norm_num : (0 : ℝ) < 4)).mp h1
            linarith
          have hhi : 3 * (4 * (k : ℝ) + 2) ≤ ((j.val : ℝ) + 1) * 4 := by
            have h2 : (3 : ℝ) / 4 ≤ ((j.val : ℝ) + 1) / N := by
              have h2' := ht.2
              change (3 : ℝ) / 4 ≤ ((j.succ.val : ℕ) : ℝ) / N at h2'
              rw [Fin.val_succ, Nat.cast_add, Nat.cast_one] at h2'
              exact h2'
            have := (div_le_div_iff₀ (by norm_num : (0 : ℝ) < 4) hN_rpos).mp h2
            linarith
          have h1 : 4 * j.val ≤ 12 * k + 6 := by
            have : ((4 * j.val : ℕ) : ℝ) ≤ ((12 * k + 6 : ℕ) : ℝ) := by push_cast; linarith
            exact_mod_cast this
          have h2 : 12 * k + 6 ≤ 4 * (j.val + 1) := by
            have : ((12 * k + 6 : ℕ) : ℝ) ≤ ((4 * (j.val + 1) : ℕ) : ℝ) := by push_cast; linarith
            exact_mod_cast this
          dsimp [jStar]; omega
        exact hγ₀_avoid t ⟨le_trans (div_nonneg (Nat.cast_nonneg _) (le_of_lt hN_rpos)) ht.1,
          le_trans ht.2 ((div_le_one hN_rpos).mpr (by exact_mod_cast j.isLt))⟩ ht_ne hmem
      simp [edgePar, hempty]
  simp_rw [hleft_val] at htotal
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true] at htotal
  exact absurd htotal (by decide)

end Geometry

/-! ## Top-level theorem for `H3` -/

lemma smoothlyOrientable_of_separates
    (code : OMA.S_opg_which_compact_boundaryless_3_manifolds_embed_smoothly_in_the_4_sphere.TriangulationCode)
    (hsep : ∃ atlas : ChartedSpace E3
        (OMA.S_opg_which_compact_boundaryless_3_manifolds_embed_smoothly_in_the_4_sphere.Realization code),
      letI := atlas
      ∃ smooth : IsManifold (𝓡 3) ∞
          (OMA.S_opg_which_compact_boundaryless_3_manifolds_embed_smoothly_in_the_4_sphere.Realization code),
        letI := smooth
        ∃ f : OMA.S_opg_which_compact_boundaryless_3_manifolds_embed_smoothly_in_the_4_sphere.Realization code → S4,
          IsSmoothEmbedding (𝓡 3) (𝓡 4) ∞ f ∧
            Nat.card (ConnectedComponents ↥(Set.range f)ᶜ) = 2) :
    ∃ c : ChartedSpace E3
        (OMA.S_opg_which_compact_boundaryless_3_manifolds_embed_smoothly_in_the_4_sphere.Realization code),
      (letI := c; IsManifold (𝓡 3) ∞
        (OMA.S_opg_which_compact_boundaryless_3_manifolds_embed_smoothly_in_the_4_sphere.Realization code)) ∧
        ∀ e ∈ c.atlas, ∀ e' ∈ c.atlas,
          ∀ y ∈ (OpenPartialHomeomorph.trans e.symm e').source,
            0 < ContinuousLinearMap.det
              (fderiv ℝ ((OpenPartialHomeomorph.trans e.symm e') : E3 → E3) y) := by
  obtain ⟨atlas, smooth, f, hf, hcard⟩ := hsep
  let := atlas
  let := smooth
  have := compactSpace_realization code
  -- From `Nat.card (ConnectedComponents ↥(Set.range f)ᶜ) = 2`, the complement is nonempty!
  have hne_compl : Nonempty ↥(Set.range f)ᶜ := by
    by_contra h
    rw [not_nonempty_iff] at h
    have : IsEmpty (ConnectedComponents ↥(Set.range f)ᶜ) := ⟨fun c => IsEmpty.false c.out⟩
    have h0 : Nat.card (ConnectedComponents ↥(Set.range f)ᶜ) = 0 := Nat.card_of_isEmpty
    omega
  obtain ⟨⟨p, hp⟩⟩ := hne_compl
  obtain ⟨g, hg_cemb, hg_smooth, hg_imm⟩ := stereographic_embedding hf hp
  have hg : SmoothImmersionClosed g := ⟨hg_cemb, hg_smooth, hg_imm⟩
  rcases normal_or_reversing_loop hg with ⟨ν, hν_cont, hν_norm⟩ | ⟨q₀, n₀, α, ν, hn₀, hαc, hνc, hα0, hα1, hν0, hν1, hN⟩
  · exact smoothlyOrientable_of_global_normal hg ν hν_cont hν_norm
  · exact (no_reversing_loop hg hn₀ hαc hνc hα0 hα1 hν0 hν1 hN).elim

end Helium3MfldH3

theorem OMA.solution :
    OMA.R_opg_which_compact_boundaryless_3_manifolds_embed_smoothly_in_the_4_sphere_R1_H1_R3.H3 := by
  intro code _ hsep
  exact Helium3MfldH3.smoothlyOrientable_of_separates code hsep
