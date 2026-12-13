import OMAStatements.S_mo_310934
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-!
The angle formula uses reflections, a matrix square root and polar coordinates.
For the defect formula, a direction outside the finitely many bisecting
hyperplanes picks a unique supporting vertex.
-/

namespace SphericalCuts

open OMA.S_mo_310934 MeasureTheory Metric Set
open scoped InnerProductSpace MatrixOrder ENNReal Pointwise

variable {n m : ℕ}

/-- Sending one more vector to its target by a reflection fixes all the
already matched ones, as the difference is orthogonal to them. -/
private lemma match_part (u v : Fin m → Space n)
    (h : ∀ i j, ⟪u i, u j⟫_ℝ = ⟪v i, v j⟫_ℝ) (s : Finset (Fin m)) :
    ∃ e : Space n ≃ₗᵢ[ℝ] Space n, ∀ i ∈ s, e (u i) = v i := by
  induction s using Finset.induction_on with
  | empty => exact ⟨LinearIsometryEquiv.refl ℝ _, by simp⟩
  | @insert i s _ ih =>
    obtain ⟨e, he⟩ := ih
    let R := (ℝ ∙ (e (u i) - v i))ᗮ.reflection
    refine ⟨e.trans R, ?_⟩
    intro j hj
    rw [LinearIsometryEquiv.trans_apply]
    rcases Finset.mem_insert.mp hj with rfl | hj
    · apply Submodule.reflection_sub
      rw [e.norm_map, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
        ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
      exact h _ _
    · refine (Submodule.reflection_mem_subspace_eq_self ?_).trans (he j hj)
      rw [Submodule.mem_orthogonal_singleton_iff_inner_left, inner_sub_right,
        e.inner_map_map, he j hj, h j i, sub_self]

private lemma gram_angles {u : Fin m → Space n} (hu : ∀ i, ‖u i‖ = 1) :
    (angles u).map Real.cos = Matrix.gram ℝ u := by
  ext i j
  have hb : |⟪u i, u j⟫_ℝ| ≤ 1 := by
    simpa [hu] using abs_real_inner_le_norm (u i) (u j)
  exact Real.cos_arccos (abs_le.mp hb).1 (abs_le.mp hb).2

private noncomputable def col (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) : Space n :=
  WithLp.toLp 2 (fun j => A j i)

private lemma col_inner (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) (x : Space n) :
    ⟪col A i, x⟫_ℝ = ∑ j, A j i * x j := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, col, mul_comm]

private lemma gram_col (G : Matrix (Fin n) (Fin n) ℝ) (hG : G.PosSemidef) (i j : Fin n) :
    ⟪col (CFC.sqrt G) i, col (CFC.sqrt G) j⟫_ℝ = G i j := by
  have h := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg G)).isHermitian
  have hs : CFC.sqrt G * CFC.sqrt G = G := by rw [← sq, CFC.sq_sqrt G hG.nonneg]
  rw [col_inner]
  conv_rhs => rw [← hs, Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro k _
  have he : CFC.sqrt G k i = CFC.sqrt G i k := by simpa using h.apply i k
  rw [he]
  rfl

private def sector (u : Fin m → Space n) :=
  {x : Space n | ‖x‖ < 1 ∧ ∀ i, 0 ≤ ⟪u i, x⟫_ℝ}

private lemma sector_meas (u : Fin m → Space n) : MeasurableSet (sector u) := by
  unfold sector
  rw [ofPred_and, ofPred_forall]
  exact (isOpen_lt continuous_norm continuous_const).measurableSet.inter
    (MeasurableSet.iInter (fun _ =>
      (isClosed_le continuous_const (continuous_const.inner continuous_id)).measurableSet))

private lemma cut_meas (u : Fin m → Space n) : MeasurableSet (cut u) := by
  unfold cut
  rw [ofPred_forall]
  exact MeasurableSet.iInter (fun _ =>
    (isClosed_le continuous_const (continuous_const.inner continuous_subtype_val)).measurableSet)

private lemma radial (u : Fin m → Space n) :
    Ioo (0 : ℝ) 1 • (Subtype.val '' cut u) = sector u \ {0} := by
  ext x
  constructor
  · rintro ⟨r, hr, _, ⟨y, hy, rfl⟩, rfl⟩
    have hnorm : ‖r • (y : Space n)‖ = r := by
      rw [norm_smul, Real.norm_of_nonneg hr.1.le,
        mem_sphere_zero_iff_norm.mp y.property, mul_one]
    refine ⟨⟨hnorm.trans_lt hr.2, fun i => ?_⟩,
      norm_pos_iff.mp (hnorm.symm ▸ hr.1)⟩
    rw [real_inner_smul_right]
    exact mul_nonneg hr.1.le (hy i)
  · rintro ⟨⟨hx, hu⟩, hn⟩
    have hp : 0 < ‖x‖ := norm_pos_iff.mpr hn
    have hs : ‖x‖⁻¹ • x ∈ sphere (0 : Space n) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hp.le),
        inv_mul_cancel₀ hp.ne']
    refine ⟨‖x‖, ⟨hp, hx⟩, _, ⟨⟨_, hs⟩, ?_, rfl⟩, smul_inv_smul₀ hp.ne' x⟩
    intro i
    change 0 ≤ ⟪u i, ‖x‖⁻¹ • x⟫_ℝ
    rw [real_inner_smul_right]
    exact mul_nonneg (inv_nonneg.mpr hp.le) (hu i)

private lemma polar (hn : 0 < n) (u : Fin m → Space n) :
    area n (cut u) = n * volume (sector u) := by
  let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hd : Module.finrank ℝ (Space n) = n := by simp [Space]
  rw [area, Measure.toSphere_apply' _ (cut_meas u), radial, measure_sdiff_null
    (measure_singleton _), hd]

private lemma same_gram (hn : 0 < n) (u v : Fin m → Space n)
    (h : ∀ i j, ⟪u i, u j⟫_ℝ = ⟪v i, v j⟫_ℝ) :
    area n (cut u) = area n (cut v) := by
  obtain ⟨e,he⟩ := match_part u v h Finset.univ
  have hpre : e ⁻¹' sector v = sector u := by
    ext x
    change (‖e x‖ < 1 ∧ ∀ i, 0 ≤ ⟪v i, e x⟫_ℝ) ↔ _
    rw [e.norm_map]
    have hi (i : Fin m) : ⟪v i, e x⟫_ℝ = ⟪u i, x⟫_ℝ := by
      rw [← he i (Finset.mem_univ i), e.inner_map_map]
    simp only [hi, sector, mem_ofPred_eq]
  rw [polar hn, polar hn, ← hpre,
    e.measurePreserving.measure_preimage (sector_meas v).nullMeasurableSet]

private lemma by_angles (n m : ℕ) (hn : 0 < n) (u v : Fin m → Space n)
    (hu : ∀ i, ‖u i‖ = 1) (hv : ∀ i, ‖v i‖ = 1) (h : angles u = angles v) :
    area n (cut u) = area n (cut v) := by
  have hg : Matrix.gram ℝ u = Matrix.gram ℝ v := by
    rw [← gram_angles hu, ← gram_angles hv, h]
  exact same_gram hn u v (fun i j => congrFun (congrFun hg i) j)

private lemma compute (n : ℕ) (hn : 0 < n) (u : Fin n → Space n)
    (hu : ∀ i, ‖u i‖ = 1) : area n (cut u) = formula (angles u) := by
  let G := Matrix.gram ℝ u
  have hg := Matrix.posSemidef_gram ℝ u
  have he : area n (cut u) = area n (cut (col (CFC.sqrt G))) :=
    same_gram hn u _ (fun i j => (gram_col G hg i j).symm)
  rw [he, polar hn, formula, gram_angles hu]
  simp only [sector, col_inner, G]

private def support (V : Finset (Space n)) (v : Space n) : Set (Sky n) :=
  {x | ∀ w ∈ V, ⟪w, (x : Space n)⟫_ℝ ≤ ⟪v, (x : Space n)⟫_ℝ}

private lemma support_meas (V : Finset (Space n)) (v : Space n) :
    MeasurableSet (support V v) := by
  unfold support
  rw [ofPred_forall]
  apply IsClosed.measurableSet
  refine isClosed_iInter (fun w => ?_)
  rw [ofPred_forall]
  exact isClosed_iInter (fun _ =>
    (isClosed_le (continuous_const.inner continuous_subtype_val)
      (continuous_const.inner continuous_subtype_val)))

private lemma almost_disjoint {V : Finset (Space n)} {v w : Space n}
    (hv : v ∈ V) (hw : w ∈ V) (hne : v ≠ w) :
    AEDisjoint (area n) (support V v) (support V w) := by
  let H := (ℝ ∙ (v - w))ᗮ
  have ht : H ≠ ⊤ := by
    intro he
    have hx : v-w ∈ H := by rw [he]; exact Submodule.mem_top
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_self_eq_zero] at hx
    exact hne (sub_eq_zero.mp hx)
  change area n (support V v ∩ support V w) = 0
  rw [area, Measure.toSphere_apply' _
    ((support_meas V v).inter (support_meas V w))]
  suffices volume (Ioo (0 : ℝ) 1 • (Subtype.val '' (support V v ∩ support V w))) = 0 by
    rw [this, mul_zero]
  refine measure_mono_null ?_ (Measure.addHaar_submodule volume H ht)
  rintro _ ⟨r, _, _, ⟨x, ⟨h₁, h₂⟩, rfl⟩, rfl⟩
  apply H.smul_mem
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_left]
  exact sub_eq_zero.mpr (le_antisymm (h₂ v hv) (h₁ w hw))

private lemma defect_sum (n : ℕ) (_hn : 0 < n) (V : Finset (Space n)) (hV : V.Nonempty) :
    ∑ v ∈ V, defect V v = area n univ := by
  have hc : ⋃ v ∈ V, support V v = univ := by
    apply eq_univ_of_forall
    intro x
    obtain ⟨v, hv, hm⟩ := V.exists_max_image (fun v => ⟪v, (x : Space n)⟫_ℝ) hV
    exact mem_iUnion₂.mpr ⟨v, hv, hm⟩
  rw [← hc, measure_biUnion_finset₀
    (fun _ hv _ hw hne => almost_disjoint hv hw hne)
    (fun v _ => (support_meas V v).nullMeasurableSet)]
  rfl

end SphericalCuts

open SphericalCuts in
theorem OMA.solution : type_of% @OMA.S_mo_310934.main := by
  exact ⟨compute, by_angles, defect_sum⟩
