import OMAStatements.S_mo_310934

open OMA.S_mo_310934
open MeasureTheory Metric Set
open scoped RealInnerProductSpace ENNReal MatrixOrder Pointwise

namespace OMA.P_mo_310934

lemma inner_space_eq (x y : Space n) : ⟪x, y⟫ = ∑ j : Fin n, x j * y j := by
  simp [PiLp.inner_apply, mul_comm]

lemma gram_eq_transpose_mul {n : ℕ} (u : Fin n → Space n) (hu : ∀ i, ‖u i‖ = 1) :
    let U : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun j i => u i j
    (Matrix.of fun i j => -Real.cos (angles u i j)) = U.transpose * U := by
  intro U
  ext i j
  simp only [Matrix.of_apply, angles, Real.cos_pi_sub, neg_neg,
    InnerProductGeometry.cos_angle, hu i, hu j, mul_one, div_one,
    Matrix.mul_apply, Matrix.transpose_apply, U, inner_space_eq]

lemma exists_linearIsometryEquiv_of_gram {n : ℕ} (u v : Fin n → Space n)
    (h : ∀ i j, ⟪u i, u j⟫ = ⟪v i, v j⟫) :
    ∃ e : Space n ≃ₗᵢ[ℝ] Space n, ∀ i, e (u i) = v i := by
  let U : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun j i => u i j
  let V : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun j i => v i j
  let f : (Fin n → ℝ) →ₗ[ℝ] Space n :=
    (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.toLinearMap.comp U.mulVecLin
  let g : (Fin n → ℝ) →ₗ[ℝ] Space n :=
    (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.toLinearMap.comp V.mulVecLin
  have hf_eq (c : Fin n → ℝ) : f c = ∑ i : Fin n, c i • u i := by
    ext j
    simp [f, U, Matrix.mulVec, dotProduct, mul_comm]
  have hg_eq (c : Fin n → ℝ) : g c = ∑ i : Fin n, c i • v i := by
    ext j
    simp [g, V, Matrix.mulVec, dotProduct, mul_comm]
  have hnorm (c : Fin n → ℝ) : ‖g c‖ = ‖f c‖ := by
    have hinner : ⟪g c, g c⟫ = ⟪f c, f c⟫ := by
      rw [hf_eq, hg_eq]
      simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right,
        RCLike.conj_to_real, ← h]
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq, hinner]
  have hker : LinearMap.ker f ≤ LinearMap.ker g := by
    intro c hc
    have h0 : ‖g c‖ = 0 := by rw [hnorm c, LinearMap.mem_ker.mp hc, norm_zero]
    exact LinearMap.mem_ker.mpr (norm_eq_zero.mp h0)
  let L₀_lin : LinearMap.range f →ₗ[ℝ] Space n :=
    ((LinearMap.ker f).liftQ g hker).comp f.quotKerEquivRange.symm.toLinearMap
  have hL₀_apply (c : Fin n → ℝ) : L₀_lin ⟨f c, LinearMap.mem_range_self f c⟩ = g c := by
    have : f.quotKerEquivRange.symm ⟨f c, LinearMap.mem_range_self f c⟩ =
        Submodule.Quotient.mk c := by
      apply f.quotKerEquivRange.injective
      ext
      simp [LinearMap.quotKerEquivRange]
    simp [L₀_lin, this]
  let L₀ : LinearMap.range f →ₗᵢ[ℝ] Space n :=
    { toLinearMap := L₀_lin
      norm_map' := fun y => by
        rcases y with ⟨_, c, rfl⟩
        rw [hL₀_apply, hnorm c]
        rfl }
  let L : Space n →ₗᵢ[ℝ] Space n := L₀.extend
  have hL_bij : Function.Bijective L.toLinearMap :=
    ⟨L.injective, LinearMap.injective_iff_surjective.mp L.injective⟩
  let e : Space n ≃ₗᵢ[ℝ] Space n :=
    { toLinearEquiv := LinearEquiv.ofBijective L.toLinearMap hL_bij
      norm_map' := L.norm_map }
  refine ⟨e, fun i => ?_⟩
  have hf_single : f (Pi.single i 1) = u i := by
    rw [hf_eq]
    simp [Pi.single_apply]
  have hg_single : g (Pi.single i 1) = v i := by
    rw [hg_eq]
    simp [Pi.single_apply]
  change L (u i) = v i
  rw [← hf_single]
  have := L₀.extend_apply ⟨f (Pi.single i 1), LinearMap.mem_range_self f (Pi.single i 1)⟩
  rw [show L (f (Pi.single i 1)) = L₀ ⟨f (Pi.single i 1), LinearMap.mem_range_self f _⟩ from this]
  simp [L₀, hL₀_apply, hg_single]

lemma area_preimage_isometry {n : ℕ} (e : Space n ≃ₗᵢ[ℝ] Space n)
    {s : Set (Sphere n)} (hs : MeasurableSet s) :
    let es : Sphere n → Sphere n := fun x => ⟨e x, by simp [x.2]⟩
    area n (es ⁻¹' s) = area n s := by
  intro es
  have hes_cont : Continuous es :=
    (e.continuous.comp continuous_subtype_val).subtype_mk _
  have hs' : MeasurableSet (es ⁻¹' s) := hes_cont.measurable hs
  rw [area, Measure.toSphere_apply' volume hs', Measure.toSphere_apply' volume hs]
  congr 1
  have hset : Ioo (0 : ℝ) 1 • ((↑) '' (es ⁻¹' s) : Set (Space n)) =
      e ⁻¹' (Ioo (0 : ℝ) 1 • ((↑) '' s : Set (Space n))) := by
    ext x
    simp only [mem_smul, mem_image, mem_preimage, Subtype.exists, exists_and_right,
      exists_eq_right, es]
    constructor
    · rintro ⟨t, ht, y, ⟨hy_mem, hy⟩, rfl⟩
      exact ⟨t, ht, e y, ⟨by simpa [mem_sphere_zero_iff_norm] using hy_mem, hy⟩,
        by simp [map_smul]⟩
    · rintro ⟨t, ht, z, ⟨hz_mem, hz⟩, htz⟩
      refine ⟨t, ht, e.symm z, ⟨by simpa [mem_sphere_zero_iff_norm] using hz_mem, ?_⟩, ?_⟩
      · simpa using hz
      · apply e.injective
        simpa [map_smul] using htz
  rw [hset]
  have hdet : LinearMap.det (e.toLinearEquiv : Space n →ₗ[ℝ] Space n) = 1 ∨
      LinearMap.det (e.toLinearEquiv : Space n →ₗ[ℝ] Space n) = -1 := by
    let b := EuclideanSpace.basisFun (Fin n) ℝ
    have h1 : (LinearMap.toMatrix b.toBasis b.toBasis e.toLinearMap).transpose *
        LinearMap.toMatrix b.toBasis b.toBasis e.toLinearMap = 1 := by
      ext i j
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply]
      have hbite (p q : Fin n) : ⟪b p, b q⟫ = if p = q then 1 else 0 :=
        orthonormal_iff_ite.mp b.orthonormal p q
      have hij : ⟪e (b i), e (b j)⟫ = ⟪b i, b j⟫ := e.inner_map_map (b i) (b j)
      rw [hbite i j] at hij
      rw [← hij]
      have hrepr (k : Fin n) :
          e (b k) = ∑ l : Fin n, LinearMap.toMatrix b.toBasis b.toBasis e.toLinearMap l k • b l := by
        conv_lhs => rw [← b.sum_repr (e (b k))]
        simp [LinearMap.toMatrix_apply, b]
      rw [hrepr i, hrepr j]
      simp [sum_inner, inner_sum, inner_smul_left, inner_smul_right, hbite, mul_comm]
    have hdet_sq : (LinearMap.det e.toLinearMap) ^ 2 = 1 := by
      let M := LinearMap.toMatrix b.toBasis b.toBasis e.toLinearMap
      calc (LinearMap.det e.toLinearMap) ^ 2
          = M.det * M.det := by rw [← LinearMap.det_toMatrix b.toBasis e.toLinearMap, sq]
        _ = M.transpose.det * M.det := by rw [Matrix.det_transpose]
        _ = (M.transpose * M).det := (Matrix.det_mul M.transpose M).symm
        _ = 1 := by rw [h1, Matrix.det_one]
    exact sq_eq_one_iff.mp hdet_sq
  have hdet_ne : LinearMap.det e.toLinearMap ≠ 0 := by
    rcases hdet with h | h <;> simp [h]
  have hpres : volume (e ⁻¹' (Ioo (0 : ℝ) 1 • ((↑) '' s : Set (Space n)))) =
      ENNReal.ofReal |(LinearMap.det e.toLinearMap)⁻¹| *
        volume (Ioo (0 : ℝ) 1 • ((↑) '' s : Set (Space n))) :=
    Measure.addHaar_preimage_linearMap volume (f := e.toLinearMap) hdet_ne _
  rw [hpres]
  rcases hdet with h | h <;> simp [h]

lemma isClosed_cell {n : ℕ} (u : Fin n → Space n) : IsClosed (cell u) := by
  change IsClosed {x : Sphere n | ∀ i, 0 ≤ ⟪u i, (x : Space n)⟫}
  have : {x : Sphere n | ∀ i, 0 ≤ ⟪u i, (x : Space n)⟫} =
      ⋂ i : Fin n, {x : Sphere n | 0 ≤ ⟪u i, (x : Space n)⟫} := by
    ext x; simp
  rw [this]
  exact isClosed_iInter fun i =>
    isClosed_le continuous_const (continuous_const.inner continuous_subtype_val)

lemma part1 {n : ℕ} (u : Fin n → Space n) (hu : ∀ i, ‖u i‖ = 1) :
    area n (cell u) = angleFormula (angles u) := by
  let G : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => -Real.cos (angles u i j)
  let U : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun j i => u i j
  have hG_eq : G = U.transpose * U := gram_eq_transpose_mul u hu
  have hG_psd : G.PosSemidef := by
    rw [hG_eq]
    exact Matrix.posSemidef_conjTranspose_mul_self U
  let S : Matrix (Fin n) (Fin n) ℝ := CFC.sqrt G
  have hS_psd : S.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg G)
  have hS_herm : S.transpose = S := hS_psd.isHermitian
  have hS_sq : S * S = G := by
    simpa [sq] using CFC.sq_sqrt G
  let v : Fin n → Space n := fun i => WithLp.toLp 2 (fun j => S j i)
  have hgram : ∀ i j, ⟪u i, u j⟫ = ⟪v i, v j⟫ := by
    intro i j
    have h1 : G i j = ⟪u i, u j⟫ := by
      rw [hG_eq]
      simp [U, Matrix.mul_apply, Matrix.transpose_apply, inner_space_eq]
    have h2 : G i j = ⟪v i, v j⟫ := by
      rw [← hS_sq]
      calc (S * S) i j = (S.transpose * S) i j := by rw [hS_herm]
        _ = ∑ k : Fin n, S k i * S k j := by simp [Matrix.mul_apply, Matrix.transpose_apply]
        _ = ⟪v i, v j⟫ := by simp [v, inner_space_eq]
    rw [← h1, h2]
  obtain ⟨e, he⟩ := exists_linearIsometryEquiv_of_gram u v hgram
  change area n (cell u) = area n (cell v)
  let es : Sphere n → Sphere n := fun x => ⟨e x, by simp [x.2]⟩
  have hpre : es ⁻¹' cell v = cell u := by
    ext x
    simp only [mem_preimage, cell, mem_setOf_eq, es]
    constructor <;> intro hx i
    · have := hx i
      rw [← he i, e.inner_map_map] at this
      exact this
    · rw [← he i, e.inner_map_map]
      exact hx i
  rw [← hpre]
  exact area_preimage_isometry e (isClosed_cell v).measurableSet

lemma measure_biUnion_finset_of_ae_disjoint {α β : Type*} [MeasurableSpace β]
    (μ : Measure β) (s : Finset α) (f : α → Set β)
    (hm : ∀ a ∈ s, MeasurableSet (f a))
    (hd : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → μ (f a ∩ f b) = 0) :
    μ (⋃ a ∈ s, f a) = ∑ a ∈ s, μ (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hm_a : MeasurableSet (f a) := hm a (Finset.mem_insert_self a s)
    have hm_s : ∀ b ∈ s, MeasurableSet (f b) := fun b hb => hm b (Finset.mem_insert_of_mem hb)
    have hm_U : MeasurableSet (⋃ b ∈ s, f b) :=
      Finset.measurableSet_biUnion s hm_s
    have hU_eq : (⋃ b ∈ insert a s, f b) = f a ∪ ⋃ b ∈ s, f b := by
      ext x; simp
    have hinter_zero : μ (f a ∩ ⋃ b ∈ s, f b) = 0 := by
      have : f a ∩ ⋃ b ∈ s, f b = ⋃ b ∈ s, (f a ∩ f b) := by
        ext x; simp
      rw [this]
      refine le_antisymm ?_ (by simp)
      calc μ (⋃ b ∈ s, f a ∩ f b)
          ≤ ∑ b ∈ s, μ (f a ∩ f b) := measure_biUnion_finset_le s _
        _ = 0 := Finset.sum_eq_zero fun b hb =>
              hd a (Finset.mem_insert_self a s) b (Finset.mem_insert_of_mem hb)
                (fun h => ha (h ▸ hb))
    rw [hU_eq, Finset.sum_insert ha]
    have hadd := measure_union_add_inter (f a) hm_U (μ := μ)
    rw [hinter_zero, add_zero] at hadd
    rw [hadd, ih hm_s (fun x hx y hy hxy =>
      hd x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy) hxy)]

lemma isClosed_normals {n : ℕ} (V : Finset (Space n)) (v : Space n) :
    IsClosed (normals V v) := by
  change IsClosed {x : Sphere n | ∀ w ∈ V, ⟪w, (x : Space n)⟫ ≤ ⟪v, (x : Space n)⟫}
  have : {x : Sphere n | ∀ w ∈ V, ⟪w, (x : Space n)⟫ ≤ ⟪v, (x : Space n)⟫} =
      ⋂ w ∈ V, {x : Sphere n | ⟪w, (x : Space n)⟫ ≤ ⟪v, (x : Space n)⟫} := by
    ext x; simp
  rw [this]
  exact isClosed_biInter fun w _ =>
    isClosed_le (continuous_const.inner continuous_subtype_val)
      (continuous_const.inner continuous_subtype_val)

lemma part2 {n : ℕ} (V : Finset (Space n)) (hV : V.Nonempty) :
    ∑ v ∈ V, defect V v = area n Set.univ := by
  have hcover : (⋃ v ∈ V, normals V v) = Set.univ := by
    ext x
    simp only [mem_iUnion, mem_univ, iff_true, normals, mem_setOf_eq]
    obtain ⟨v, hv, hmax⟩ := Finset.exists_max_image V (fun w => ⟪w, (x : Space n)⟫) hV
    exact ⟨v, hv, hmax⟩
  have hnull : ∀ v ∈ V, ∀ w ∈ V, v ≠ w → area n (normals V v ∩ normals V w) = 0 := by
    intro v _ w _ hvw
    have hm : MeasurableSet (normals V v ∩ normals V w) :=
      (isClosed_normals V v).measurableSet.inter (isClosed_normals V w).measurableSet
    rw [area, Measure.toSphere_apply' volume hm]
    let H : Submodule ℝ (Space n) := LinearMap.ker (innerSL ℝ (v - w)).toLinearMap
    have hH_ne_top : H ≠ ⊤ := by
      intro htop
      have hmem : v - w ∈ H := htop ▸ Submodule.mem_top
      have hzero : ⟪v - w, v - w⟫ = 0 := hmem
      exact hvw (sub_eq_zero.mp (inner_self_eq_zero.mp hzero))
    have hsub : Ioo (0 : ℝ) 1 • ((↑) '' (normals V v ∩ normals V w) : Set (Space n)) ⊆
        (H : Set (Space n)) := by
      rintro x ⟨t, _, y, ⟨z, ⟨hz1, hz2⟩, rfl⟩, rfl⟩
      have heq : ⟪v, (z : Space n)⟫ = ⟪w, (z : Space n)⟫ :=
        le_antisymm (hz2 v (by assumption)) (hz1 w (by assumption))
      have hdiff : ⟪v - w, (z : Space n)⟫ = 0 := by
        rw [inner_sub_left, heq, sub_self]
      show ⟪v - w, t • (z : Space n)⟫ = 0
      rw [inner_smul_right, hdiff, mul_zero]
    have hvol_zero : volume (Ioo (0 : ℝ) 1 • ((↑) '' (normals V v ∩ normals V w) : Set (Space n))) = 0 :=
      measure_mono_null hsub (Measure.addHaar_submodule volume H hH_ne_top)
    rw [hvol_zero, mul_zero]
  change ∑ v ∈ V, area n (normals V v) = area n Set.univ
  rw [← hcover]
  exact (measure_biUnion_finset_of_ae_disjoint (area n) V (normals V)
    (fun v _ => (isClosed_normals V v).measurableSet) hnull).symm

end OMA.P_mo_310934

theorem OMA.solution : type_of% @OMA.S_mo_310934.main := by
  intro n _
  exact ⟨fun u hu => OMA.P_mo_310934.part1 u hu,
    fun V hV => OMA.P_mo_310934.part2 V hV⟩
