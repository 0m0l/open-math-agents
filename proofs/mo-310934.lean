import OMAStatements.S_mo_310934
import Mathlib

namespace OMA_H_C
open OMA.S_mo_310934 MeasureTheory Metric Set
open scoped RealInnerProductSpace MatrixOrder Pointwise
variable {n : ℕ}

theorem align (u v : Fin n → Space n) (h : Matrix.gram ℝ u = Matrix.gram ℝ v) :
    ∃ e : Space n ≃ₗᵢ[ℝ] Space n, ∀ i, e (u i) = v i := by
  classical
  let f := (LinearEquiv.piRing ℝ (Space n) (Fin n) ℝ).symm u
  let g := (LinearEquiv.piRing ℝ (Space n) (Fin n) ℝ).symm v
  have hn (x : Fin n → ℝ) : ‖f x‖ = ‖g x‖ := by
    have hh : ⟪f x, f x⟫ = ⟪g x, g x⟫ := by
      simpa only [f, g, LinearEquiv.piRing_symm_apply, ← Matrix.star_dotProduct_gram_mulVec, h]
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hh
    simpa using congrArg Real.sqrt hh
  have hk : LinearMap.ker f ≤ LinearMap.ker g := by
    intro x hx
    apply LinearMap.mem_ker.mpr
    apply norm_eq_zero.mp
    rw [← hn, LinearMap.mem_ker.mp hx, norm_zero]
  let L := ((LinearMap.ker f).liftQ g hk).comp f.quotKerEquivRange.symm.toLinearMap
  have hl (x : Fin n → ℝ) (hx : f x ∈ LinearMap.range f) : L ⟨f x, hx⟩ = g x := by
    simp [L, LinearMap.quotKerEquivRange_symm_apply_image, Submodule.mkQ_apply]
  let I : LinearMap.range f →ₗᵢ[ℝ] Space n :=
    ⟨L, by
      intro y
      obtain ⟨x, hx⟩ := y.property
      have hy : y = ⟨f x, ⟨x, rfl⟩⟩ := Subtype.ext hx.symm
      rw [hy]
      exact (congrArg norm (hl x _)).trans (hn x).symm⟩
  let J := I.extend
  refine ⟨LinearIsometryEquiv.ofSurjective J
    (LinearMap.surjective_of_injective J.injective), fun i => ?_⟩
  let x : Fin n → ℝ := Pi.single i 1
  have hf : f x = u i := by simp [f, x, Pi.single_apply]
  have hg : g x = v i := by simp [g, x, Pi.single_apply]
  change J (u i) = v i
  rw [← hf, ← hg]
  exact (I.extend_apply ⟨f x, ⟨x, rfl⟩⟩).trans (hl x _)

theorem cellClosed (u : Fin n → Space n) : IsClosed (cell u) := by
  rw [show cell u = ⋂ i, {x : Sphere n | 0 ≤ ⟪u i, (x : Space n)⟫} by
    ext x; simp [cell]]
  exact isClosed_iInter fun i => isClosed_le continuous_const
    ((innerSL ℝ (u i)).continuous.comp continuous_subtype_val)

theorem cellArea (u v : Fin n → Space n) (h : Matrix.gram ℝ u = Matrix.gram ℝ v) :
    area n (cell u) = area n (cell v) := by
  obtain ⟨e, he⟩ := align u v h
  unfold area
  rw [Measure.toSphere_apply' _ (cellClosed u).measurableSet,
    Measure.toSphere_apply' _ (cellClosed v).measurableSet]
  congr 1
  let S (w : Fin n → Space n) : Set (Space n) :=
    Ioo (0 : ℝ) 1 • ((Subtype.val : Sphere n → Space n) '' cell w)
  change volume (S u) = volume (S v)
  have him : ∀ (a b : Fin n → Space n) (d : Space n ≃ₗᵢ[ℝ] Space n),
      (∀ i, d (a i) = b i) → MapsTo d (S a) (S b) := by
    intro a b d hd z hz
    change z ∈ Ioo (0 : ℝ) 1 • ((Subtype.val : Sphere n → Space n) '' cell a) at hz
    obtain ⟨r, hr, _, ⟨x, hx, rfl⟩, rfl⟩ := Set.mem_smul.mp hz
    have hs : d (x : Space n) ∈ sphere (0 : Space n) 1 := by
      simpa [mem_sphere, dist_zero_right] using x.property
    apply Set.mem_smul.mpr
    refine ⟨r, hr, d (x : Space n), ⟨⟨d x, hs⟩, ?_, rfl⟩, (d.map_smul r _).symm⟩
    intro i
    change 0 ≤ ⟪b i, d (x : Space n)⟫
    rw [← hd i, d.inner_map_map]
    exact hx i
  have hi : e '' S u = S v := by
    refine Subset.antisymm (image_subset_iff.mpr (him u v e he)) ?_
    intro z hz
    exact ⟨e.symm z, him v u e.symm (fun i => by rw [← he i, e.symm_apply_apply]) hz,
      e.apply_symm_apply z⟩
  rw [← hi]
  have hm := e.toHomeomorph.measurableEmbedding.map_apply (volume : Measure (Space n)) (e '' S u)
  change (volume : Measure (Space n)).map e (e '' S u) = volume (e ⁻¹' (e '' S u)) at hm
  rw [e.measurePreserving.map_eq, e.injective.preimage_image] at hm
  exact hm.symm

theorem formula (u : Fin n → Space n) (hu : ∀ i, ‖u i‖ = 1) :
    area n (cell u) = angleFormula (angles u) := by
  classical
  unfold angleFormula
  have hG : (Matrix.of fun i j => -Real.cos (angles u i j)) = Matrix.gram ℝ u := by
    ext i j
    simp [angles, Real.cos_pi_sub, InnerProductGeometry.cos_angle, hu]
  simp only [hG]
  apply cellArea
  let B := CFC.sqrt (Matrix.gram ℝ u)
  have hb : B.IsHermitian := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).1
  have hh : B * B = Matrix.gram ℝ u := by
    simpa [B, pow_two] using CFC.sq_sqrt (Matrix.gram ℝ u) (Matrix.posSemidef_gram ℝ u).nonneg
  change Matrix.gram ℝ u = Matrix.gram ℝ (fun i : Fin n => (WithLp.toLp 2 (fun k => B k i) : Space n))
  refine hh.symm.trans ?_
  ext i j
  change (B * B) i j = ⟪(WithLp.toLp 2 (fun k => B k i) : Space n),
    (WithLp.toLp 2 (fun k => B k j) : Space n)⟫
  rw [Matrix.mul_apply, PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro k _
  have ht : B k i = B i k := by
    have ht := congrFun (congrFun hb.eq i) k
    simpa [Matrix.conjTranspose_apply] using ht
  simp [ht, real_inner_comm, Real.inner_apply, mul_comm]

theorem nullPlane (a : Space n) (ha : a ≠ 0) :
    area n {x | ⟪a, (x : Space n)⟫ = 0} = 0 := by
  let K := LinearMap.ker (innerSL ℝ a).toLinearMap
  have hk : K ≠ ⊤ := by
    intro h
    have hm : a ∈ K := by rw [h]; trivial
    exact ha (inner_self_eq_zero.mp (LinearMap.mem_ker.mp hm))
  unfold area
  have hm : MeasurableSet {x : Sphere n | ⟪a, (x : Space n)⟫ = 0} :=
    (isClosed_eq ((innerSL ℝ a).continuous.comp continuous_subtype_val) continuous_const).measurableSet
  rw [Measure.toSphere_apply' _ hm]
  have hz : volume (Ioo (0 : ℝ) 1 • ((Subtype.val : Sphere n → Space n) '' {x : Sphere n | ⟪a, (x : Space n)⟫ = 0})) = 0 := by
    apply measure_mono_null _ (Measure.addHaar_submodule volume K hk)
    intro z hz
    obtain ⟨r, _, _, ⟨x, hx, rfl⟩, rfl⟩ := Set.mem_smul.mp hz
    exact K.smul_mem r (LinearMap.mem_ker.mpr hx)
  rw [hz, mul_zero]

theorem total (V : Finset (Space n)) (hV : V.Nonempty) :
    ∑ v ∈ V, defect V v = area n univ := by
  classical
  unfold defect
  have hc (v : Space n) : IsClosed (normals V v) := by
    rw [show normals V v = ⋂ w, ⋂ (_ : w ∈ V),
        {x : Sphere n | ⟪w, (x : Space n)⟫ ≤ ⟪v, (x : Space n)⟫} by
      ext x; simp [normals]]
    exact isClosed_iInter fun w => isClosed_iInter fun _ : w ∈ V =>
      isClosed_le ((innerSL ℝ w).continuous.comp continuous_subtype_val)
        ((innerSL ℝ v).continuous.comp continuous_subtype_val)
  rw [← measure_biUnion_finset₀ (μ := area n) (f := normals V) (s := V)
    (fun v hv w hw hne => ?_) (fun v _ => (hc v).measurableSet.nullMeasurableSet)]
  · congr 1
    apply eq_univ_of_forall
    intro x
    obtain ⟨v, hv, hm⟩ := V.exists_max_image (fun w => ⟪w, (x : Space n)⟫) hV
    exact mem_iUnion.mpr ⟨v, mem_iUnion.mpr ⟨hv, hm⟩⟩
  · apply measure_mono_null _ (nullPlane (v - w) (sub_ne_zero.mpr hne))
    intro x hx
    change ⟪v - w, (x : Space n)⟫ = 0
    rw [inner_sub_left, sub_eq_zero]
    exact le_antisymm (hx.2 v hv) (hx.1 w hw)

end OMA_H_C

theorem OMA.solution : type_of% @OMA.S_mo_310934.main := by
  intro n _
  exact ⟨OMA_H_C.formula, OMA_H_C.total⟩
