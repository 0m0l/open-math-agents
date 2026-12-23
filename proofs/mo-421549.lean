import OMAStatements.S_mo_421549
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Real.Pi.Bounds

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace Pointwise

namespace MO421549

abbrev E := OMA.S_mo_421549.E
abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-! ## Part 1: Orthonormal frames, 2D Hausdorff measure, pyramids, and scaling -/

/-- Any unit vector in `E` extends to an orthonormal basis with `b 0 = u`. -/
lemma exists_orthonormalBasis_first (u : E) (hu : ‖u‖ = 1) :
    ∃ b : OrthonormalBasis (Fin 3) ℝ E, b 0 = u := by
  have horth : Orthonormal ℝ (({(0 : Fin 3)} : Set (Fin 3)).domRestrict (fun _ : Fin 3 => u)) := by
    rw [orthonormal_iff_ite]
    rintro ⟨i, hi⟩ ⟨j, hj⟩
    simp only [mem_singleton_iff] at hi hj
    subst hi; subst hj
    simp [hu]
  obtain ⟨b, hb⟩ := horth.exists_orthonormalBasis_extension_of_card_eq (by simp [E])
  exact ⟨b, hb 0 (mem_singleton 0)⟩

/-- Affine isometry from `E2` onto the hyperplane `{x : E | ⟪b 0, x⟫ = h}`. -/
noncomputable def planeMap (b : OrthonormalBasis (Fin 3) ℝ E) (h : ℝ) (w : E2) : E :=
  h • b 0 + w 0 • b 1 + w 1 • b 2

lemma planeMap_isometry (b : OrthonormalBasis (Fin 3) ℝ E) (h : ℝ) :
    Isometry (planeMap b h) := by
  rw [isometry_iff_dist_eq]
  intro w₁ w₂
  rw [dist_eq_norm, dist_eq_norm]
  have hdiff : planeMap b h w₁ - planeMap b h w₂ =
      (w₁ 0 - w₂ 0) • b 1 + (w₁ 1 - w₂ 1) • b 2 := by
    simp only [planeMap]
    module
  rw [hdiff]
  have hnorm_sq : ‖(w₁ 0 - w₂ 0) • b 1 + (w₁ 1 - w₂ 1) • b 2‖ ^ 2 = ‖w₁ - w₂‖ ^ 2 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, b.orthonormal.1 1, b.orthonormal.1 2,
      mul_one, mul_one, inner_smul_left, inner_smul_right,
      b.orthonormal.2 (by decide : (1 : Fin 3) ≠ 2)]
    simp only [mul_zero, add_zero, Real.norm_eq_abs, sq_abs]
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [Real.norm_eq_abs, sq_abs]
  nlinarith [norm_nonneg ((w₁ 0 - w₂ 0) • b 1 + (w₁ 1 - w₂ 1) • b 2),
    norm_nonneg (w₁ - w₂)]

lemma inner_planeMap (b : OrthonormalBasis (Fin 3) ℝ E) (h : ℝ) (w : E2) :
    ⟪b 0, planeMap b h w⟫ = h := by
  simp only [planeMap, inner_add_right, inner_smul_right,
    b.orthonormal.1 0, real_inner_self_eq_norm_sq,
    b.orthonormal.2 (by decide : (0 : Fin 3) ≠ 1),
    b.orthonormal.2 (by decide : (0 : Fin 3) ≠ 2)]
  ring

lemma planeMap_range (b : OrthonormalBasis (Fin 3) ℝ E) (h : ℝ) :
    range (planeMap b h) = {x : E | ⟪b 0, x⟫ = h} := by
  ext x
  constructor
  · rintro ⟨w, rfl⟩
    exact inner_planeMap b h w
  · intro hx
    refine ⟨WithLp.toLp 2 ![⟪b 1, x⟫, ⟪b 2, x⟫], ?_⟩
    have hsum := b.sum_repr' x
    rw [Fin.sum_univ_three] at hsum
    change h • b 0 + ⟪b 1, x⟫ • b 1 + ⟪b 2, x⟫ • b 2 = x
    rw [← hx]
    exact hsum

/-- Measure-preserving equivalence `E ≃ᵐ ℝ × E2` aligned with an orthonormal basis `b`. -/
noncomputable def frameMeasEquiv (b : OrthonormalBasis (Fin 3) ℝ E) : E ≃ᵐ ℝ × E2 :=
  (b.repr.toHomeomorph.toMeasurableEquiv.trans
    (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm).trans
    ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).trans
      ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))))

lemma frameMeasEquiv_apply (b : OrthonormalBasis (Fin 3) ℝ E) (x : E) :
    frameMeasEquiv b x = (⟪b 0, x⟫, WithLp.toLp 2 ![⟪b 1, x⟫, ⟪b 2, x⟫]) := by
  apply Prod.ext
  · change (b.repr x).ofLp 0 = ⟪b 0, x⟫
    exact b.repr_apply_apply x 0
  · ext i
    fin_cases i
    · change (b.repr x).ofLp 1 = ⟪b 1, x⟫
      exact b.repr_apply_apply x 1
    · change (b.repr x).ofLp 2 = ⟪b 2, x⟫
      exact b.repr_apply_apply x 2

lemma frameMeasEquiv_symm_apply (b : OrthonormalBasis (Fin 3) ℝ E) (z : ℝ) (w : E2) :
    (frameMeasEquiv b).symm (z, w) = planeMap b z w := by
  apply (frameMeasEquiv b).injective
  rw [MeasurableEquiv.apply_symm_apply, frameMeasEquiv_apply]
  apply Prod.ext
  · exact (inner_planeMap b z w).symm
  · ext i
    fin_cases i
    · change w 0 = ⟪b 1, planeMap b z w⟫
      simp [planeMap, inner_add_right, inner_smul_right,
        b.orthonormal.1 1,
        b.orthonormal.2 (by decide : (1 : Fin 3) ≠ 0),
        b.orthonormal.2 (by decide : (1 : Fin 3) ≠ 2)]
    · change w 1 = ⟪b 2, planeMap b z w⟫
      simp [planeMap, inner_add_right, inner_smul_right,
        b.orthonormal.1 2,
        b.orthonormal.2 (by decide : (2 : Fin 3) ≠ 0),
        b.orthonormal.2 (by decide : (2 : Fin 3) ≠ 1)]

lemma volume_preserving_frameMeasEquiv (b : OrthonormalBasis (Fin 3) ℝ E) :
    MeasurePreserving (frameMeasEquiv b) volume (volume.prod volume) := by
  unfold frameMeasEquiv
  have h1 : MeasurePreserving b.repr.toHomeomorph.toMeasurableEquiv volume volume :=
    b.measurePreserving_repr
  have h2 : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm volume volume :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)
  have h3 : MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0)
      volume (volume.prod volume) :=
    volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0
  have h4 : MeasurePreserving
      ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)))
      (volume.prod volume) (volume.prod volume) :=
    (MeasurePreserving.id volume).prod
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).symm
  exact h4.comp (h3.comp (h2.comp h1))

lemma isAddHaarMeasure_hausdorff2_E2 :
    Measure.IsAddHaarMeasure (μH[(2 : ℝ)] : Measure E2) := by
  have hdim : (Module.finrank ℝ E2 : ℝ) = 2 := by simp [E2]
  rw [← hdim]
  exact isAddHaarMeasure_hausdorffMeasure

/-- Positive scalar factor relating `μH[2]` and `volume` on `E2`. -/
noncomputable def c2 : ℝ≥0 :=
  haveI := isAddHaarMeasure_hausdorff2_E2
  Measure.addHaarScalarFactor (μH[(2 : ℝ)] : Measure E2) (volume : Measure E2)

lemma hausdorff2_E2_eq : (μH[(2 : ℝ)] : Measure E2) = c2 • (volume : Measure E2) := by
  have := isAddHaarMeasure_hausdorff2_E2
  exact Measure.isAddLeftInvariant_eq_smul_of_regular (μH[(2 : ℝ)] : Measure E2) volume

lemma c2_pos : (0 : ℝ) < (c2 : ℝ) := by
  have := isAddHaarMeasure_hausdorff2_E2
  exact_mod_cast Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure
    (μH[(2 : ℝ)] : Measure E2) (volume : Measure E2)

lemma hausdorff2_planeMap_image (b : OrthonormalBasis (Fin 3) ℝ E) (h : ℝ) (A : Set E2) :
    μH[(2 : ℝ)] (planeMap b h '' A) = (c2 : ℝ≥0∞) * volume A := by
  rw [(planeMap_isometry b h).hausdorffMeasure_image (Or.inl (by norm_num)),
    hausdorff2_E2_eq]
  simp [Measure.smul_apply]

/-- Any 1D affine line in `E` has zero 2-dimensional Hausdorff measure. -/
lemma hausdorff2_line_eq_zero (p d : E) :
    μH[(2 : ℝ)] ((fun t : ℝ => p + t • d) '' univ) = 0 := by
  have hlip : LipschitzWith ‖d‖₊ (fun t : ℝ => p + t • d) := by
    refine LipschitzWith.of_dist_le_mul fun t₁ t₂ => ?_
    rw [dist_eq_norm, dist_eq_norm]
    have : (p + t₁ • d) - (p + t₂ • d) = (t₁ - t₂) • d := by module
    rw [this, norm_smul, mul_comm]
    rfl
  have hR : (μH[(2 : ℝ)] : Measure ℝ) univ = 0 := by
    have huniv : (univ : Set ℝ) = ⋃ n : ℤ, Icc (n : ℝ) (n + 1) := by
      ext x; simp only [mem_univ, mem_iUnion, mem_Icc, true_iff]
      exact ⟨⌊x⌋, Int.floor_le x, (Int.lt_floor_add_one x).le⟩
    rw [huniv, measure_iUnion_null_iff]
    intro n
    have hfin : μH[(1 : ℝ)] (Icc (n : ℝ) (n + 1)) ≠ ⊤ := by
      rw [hausdorffMeasure_real]
      exact (isCompact_Icc.measure_lt_top).ne
    rcases Measure.hausdorffMeasure_zero_or_top (by norm_num : (1 : ℝ) < 2)
        (Icc (n : ℝ) (n + 1)) with h0 | htop
    · exact h0
    · exact absurd htop hfin
  have hle := hlip.hausdorffMeasure_image_le (by norm_num : (0 : ℝ) ≤ 2) (univ : Set ℝ)
  rw [hR, mul_zero] at hle
  exact nonpos_iff_eq_zero.mp hle

/-- Any subset of an affine subspace of `finrank ≤ 1` has zero 2D Hausdorff measure. -/
lemma hausdorff2_eq_zero_of_finrank_le_one {S : Set E}
    (hS : Module.finrank ℝ (affineSpan ℝ S).direction ≤ 1) :
    μH[(2 : ℝ)] S = 0 := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨p, hp⟩
  · simp
  have hsub : ∃ d : E, ∀ x ∈ S, ∃ t : ℝ, x = p + t • d := by
    by_cases h0 : (affineSpan ℝ S).direction = ⊥
    · refine ⟨0, fun x hx => ⟨0, ?_⟩⟩
      have hv : x -ᵥ p ∈ (affineSpan ℝ S).direction :=
        AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ S hx) (subset_affineSpan ℝ S hp)
      rw [h0, Submodule.mem_bot, vsub_eq_zero_iff_eq] at hv
      simp [hv]
    · obtain ⟨d, hd_mem, hd_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h0
      have hspan : Submodule.span ℝ {d} = (affineSpan ℝ S).direction := by
        apply Submodule.eq_of_le_of_finrank_le
        · exact Submodule.span_le.mpr (singleton_subset_iff.mpr hd_mem)
        · rw [finrank_span_singleton hd_ne]
          exact hS
      refine ⟨d, fun x hx => ?_⟩
      have hv : x -ᵥ p ∈ Submodule.span ℝ {d} := by
        rw [hspan]
        exact AffineSubspace.vsub_mem_direction
          (subset_affineSpan ℝ S hx) (subset_affineSpan ℝ S hp)
      rw [Submodule.mem_span_singleton] at hv
      obtain ⟨t, ht⟩ := hv
      refine ⟨t, ?_⟩
      rw [vsub_eq_sub] at ht
      rw [ht]
      abel
  obtain ⟨d, hd⟩ := hsub
  refine measure_mono_null (fun x hx => ?_) (hausdorff2_line_eq_zero p d)
  obtain ⟨t, rfl⟩ := hd x hx
  exact ⟨t, mem_univ _, rfl⟩

/-- Pyramid / frustum volume formula via Fubini in orthonormal frame `b`. -/
lemma volume_radial_cone (b : OrthonormalBasis (Fin 3) ℝ E) {h a c : ℝ}
    (hh : 0 < h) (ha : 0 ≤ a) (hac : a ≤ c) {A : Set E2} (hA : MeasurableSet A) :
    volume {x : E | ∃ t : ℝ, a < t ∧ t ≤ c ∧ ∃ w ∈ A, x = t • planeMap b h w} =
      ENNReal.ofReal (h * (c ^ 3 - a ^ 3) / 3) * volume A := by
  let S : Set E := {x : E | ∃ t : ℝ, a < t ∧ t ≤ c ∧ ∃ w ∈ A, x = t • planeMap b h w}
  let T : Set (ℝ × E2) := {p | a * h < p.1 ∧ p.1 ≤ c * h ∧ (h / p.1) • p.2 ∈ A}
  have hST : frameMeasEquiv b ⁻¹' T = S := by
    ext x
    simp only [mem_preimage, T, S, mem_ofPred_eq]
    constructor
    · rintro ⟨h1, h2, h3⟩
      set z := (frameMeasEquiv b x).1
      set w0 := (frameMeasEquiv b x).2
      have hz_pos : 0 < z := lt_of_le_of_lt (mul_nonneg ha hh.le) h1
      refine ⟨z / h, (lt_div_iff₀ hh).mpr h1, (div_le_iff₀ hh).mpr h2,
        (h / z) • w0, h3, ?_⟩
      have hx : x = planeMap b z w0 := by
        have := (frameMeasEquiv b).symm_apply_apply x
        rw [← this, frameMeasEquiv_symm_apply]
      rw [hx]
      simp only [planeMap, PiLp.smul_apply, smul_eq_mul, smul_add, smul_smul]
      have hzh : z / h * h = z := div_mul_cancel₀ z hh.ne'
      have hhz : z / h * (h / z) = 1 := by field_simp [hh.ne', hz_pos.ne']
      rw [hzh, ← mul_assoc, hhz, one_mul, ← mul_assoc, hhz, one_mul]
    · rintro ⟨t, ht1, ht2, w, hw, rfl⟩
      have ht_pos : 0 < t := lt_of_le_of_lt ha ht1
      have hlin : t • planeMap b h w = planeMap b (t * h) (t • w) := by
        simp only [planeMap, PiLp.smul_apply, smul_eq_mul, smul_add, smul_smul]
      have hfm : frameMeasEquiv b (t • planeMap b h w) = (t * h, t • w) := by
        rw [hlin, ← frameMeasEquiv_symm_apply, MeasurableEquiv.apply_symm_apply]
      rw [hfm]
      refine ⟨mul_lt_mul_of_pos_right ht1 hh, mul_le_mul_of_nonneg_right ht2 hh.le, ?_⟩
      have : (h / (t * h)) • (t • w) = w := by
        rw [smul_smul]
        have : h / (t * h) * t = 1 := by field_simp [hh.ne', ht_pos.ne']
        rw [this, one_smul]
      rwa [this]
  have hT_meas : MeasurableSet T := by
    have h1 : MeasurableSet {p : ℝ × E2 | a * h < p.1} :=
      (isOpen_lt continuous_const continuous_fst).measurableSet
    have h2 : MeasurableSet {p : ℝ × E2 | p.1 ≤ c * h} :=
      (isClosed_le continuous_fst continuous_const).measurableSet
    have h3 : MeasurableSet {p : ℝ × E2 | (h / p.1) • p.2 ∈ A} := by
      have hm : Measurable (fun p : ℝ × E2 => (h / p.1) • p.2) :=
        (measurable_const.div measurable_fst).smul measurable_snd
      exact hA.preimage hm
    have hTeq : T = ({p : ℝ × E2 | a * h < p.1} ∩ {p : ℝ × E2 | p.1 ≤ c * h}) ∩
        {p : ℝ × E2 | (h / p.1) • p.2 ∈ A} := by
      ext p; simp [T, and_assoc]
    rw [hTeq]
    exact (h1.inter h2).inter h3
  change volume S = _
  rw [← hST, (volume_preserving_frameMeasEquiv b).measure_preimage hT_meas.nullMeasurableSet]
  rw [Measure.prod_apply hT_meas]
  have hslice : ∀ z : ℝ, volume (Prod.mk z ⁻¹' T) =
      (Ioc (a * h) (c * h)).indicator
        (fun z => ENNReal.ofReal ((z / h) ^ 2) * volume A) z := by
    intro z
    by_cases hz : z ∈ Ioc (a * h) (c * h)
    · rw [indicator_of_mem hz]
      have hz_pos : 0 < z := lt_of_le_of_lt (mul_nonneg ha hh.le) hz.1
      have hpre : Prod.mk z ⁻¹' T = (z / h) • A := by
        ext w
        simp only [mem_preimage, T, mem_ofPred_eq, hz.1, hz.2, true_and, mem_smul_set]
        constructor
        · intro hw
          refine ⟨(h / z) • w, hw, ?_⟩
          rw [smul_smul]
          have : z / h * (h / z) = 1 := by field_simp [hh.ne', hz_pos.ne']
          rw [this, one_smul]
        · rintro ⟨u, hu, rfl⟩
          rw [smul_smul]
          have : h / z * (z / h) = 1 := by field_simp [hh.ne', hz_pos.ne']
          rwa [this, one_smul]
      rw [hpre, Measure.addHaar_smul_of_nonneg volume (div_nonneg hz_pos.le hh.le)]
      simp [E2]
    · rw [indicator_of_notMem hz]
      have hemp : Prod.mk z ⁻¹' T = ∅ := by
        ext w
        simp only [mem_preimage, T, mem_ofPred_eq, mem_empty_iff_false, iff_false]
        rintro ⟨h1, h2, _⟩
        exact hz ⟨h1, h2⟩
      rw [hemp, measure_empty]
  simp_rw [hslice]
  rw [lintegral_indicator measurableSet_Ioc, lintegral_mul_const _ (by measurability)]
  congr 1
  have hcont : ContinuousOn (fun z : ℝ => (z / h) ^ 2) (Icc (a * h) (c * h)) :=
    ((continuous_id.div_const h).pow 2).continuousOn
  have hnn : ∀ᵐ z ∂(volume.restrict (Ioc (a * h) (c * h))), 0 ≤ (z / h) ^ 2 :=
    ae_of_all _ (fun z => sq_nonneg _)
  rw [← ofReal_integral_eq_lintegral_ofReal
    (hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self) hnn]
  have hab : a * h ≤ c * h := mul_le_mul_of_nonneg_right hac hh.le
  rw [← intervalIntegral.integral_of_le hab]
  have hderiv : ∀ z ∈ uIcc (a * h) (c * h),
      HasDerivAt (fun x : ℝ => x ^ 3 / (3 * h ^ 2)) ((z / h) ^ 2) z := by
    intro z _
    have h1 : HasDerivAt (fun x : ℝ => x ^ 3) (3 * z ^ 2) z := by
      simpa using hasDerivAt_pow 3 z
    have h2 := h1.div_const (3 * h ^ 2)
    have heq : 3 * z ^ 2 / (3 * h ^ 2) = (z / h) ^ 2 := by
      rw [div_pow]
      field_simp [hh.ne']
    rwa [heq] at h2
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((uIcc_of_le hab ▸ hcont).intervalIntegrable)]
  congr 1
  field_simp [hh.ne']

/-! ### Translation and positive-scaling invariance of `polyhedron`, `faces`, `volume`, `area`, `optimal` -/

lemma direction_affineSpan_vadd (a : E) (S : Set E) :
    (affineSpan ℝ (a +ᵥ S)).direction = (affineSpan ℝ S).direction := by
  rw [direction_affineSpan, direction_affineSpan, vectorSpan_def, vectorSpan_def]
  congr 1
  ext v
  simp only [Set.mem_vsub, mem_vadd_set, vsub_eq_sub, vadd_eq_add]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨x, hx, y, hy, by abel⟩
  · rintro ⟨x, hx, y, hy, rfl⟩
    exact ⟨a + x, ⟨x, hx, rfl⟩, a + y, ⟨y, hy, rfl⟩, by abel⟩

lemma direction_affineSpan_smul {r : ℝ} (hr : r ≠ 0) (S : Set E) :
    (affineSpan ℝ (r • S)).direction = (affineSpan ℝ S).direction := by
  rw [direction_affineSpan, direction_affineSpan, vectorSpan_def, vectorSpan_def]
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro v ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
    dsimp only
    have h1 : r • x -ᵥ r • y = r • (x -ᵥ y) := by simp [vsub_eq_sub, smul_sub]
    rw [h1]
    exact Submodule.smul_mem _ r (Submodule.subset_span ⟨x, hx, y, hy, rfl⟩)
  · rw [Submodule.span_le]
    rintro v ⟨x, hx, y, hy, rfl⟩
    dsimp only
    have h1 : x -ᵥ y = r⁻¹ • (r • x -ᵥ r • y) := by
      simp [vsub_eq_sub, ← smul_sub, inv_smul_smul₀ hr]
    rw [h1]
    exact Submodule.smul_mem _ r⁻¹
      (Submodule.subset_span ⟨r • x, ⟨x, hx, rfl⟩, r • y, ⟨y, hy, rfl⟩, rfl⟩)

lemma polyhedron_vadd (a : E) {P : Set E} (hP : OMA.S_mo_421549.polyhedron P) :
    OMA.S_mo_421549.polyhedron (a +ᵥ P) := by
  rcases hP with ⟨⟨x, hx⟩, s, hs⟩
  refine ⟨⟨a + x, ?_⟩, s.image (fun y => a + y), ?_⟩
  · have hopen : IsOpen ((fun y => a + y) '' interior P) :=
      (Homeomorph.addLeft a).isOpenMap _ isOpen_interior
    have hsub : (fun y => a + y) '' interior P ⊆ a +ᵥ P := by
      rintro _ ⟨y, hy, rfl⟩
      exact ⟨y, interior_subset hy, rfl⟩
    exact interior_maximal hsub hopen ⟨x, hx, rfl⟩
  · rw [Finset.coe_image]
    let f : E →ᵃ[ℝ] E := (AffineEquiv.constVAdd ℝ E a).toAffineMap
    have hmap : ((fun y : E => a + y) '' (s : Set E)) = f '' (s : Set E) := by
      ext y; simp [f]
    rw [hmap, ← AffineMap.image_convexHull, hs]
    ext y
    simp only [f, AffineEquiv.coe_toAffineMap, AffineEquiv.constVAdd_apply, vadd_eq_add,
      mem_image, mem_vadd_set]

lemma polyhedron_smul {r : ℝ} (hr : 0 < r) {P : Set E} (hP : OMA.S_mo_421549.polyhedron P) :
    OMA.S_mo_421549.polyhedron (r • P) := by
  rcases hP with ⟨⟨x, hx⟩, s, hs⟩
  refine ⟨⟨r • x, ?_⟩, s.image (fun y => r • y), ?_⟩
  · have hopen : IsOpen ((fun y : E => r • y) '' interior P) :=
      (Homeomorph.smulOfNeZero r hr.ne').isOpenMap _ isOpen_interior
    have hsub : (fun y : E => r • y) '' interior P ⊆ r • P := by
      rintro _ ⟨y, hy, rfl⟩
      exact ⟨y, interior_subset hy, rfl⟩
    exact interior_maximal hsub hopen ⟨x, hx, rfl⟩
  · rw [Finset.coe_image]
    let f : E →ₗ[ℝ] E := r • LinearMap.id
    have hmap : ((fun y : E => r • y) '' (s : Set E)) = f '' (s : Set E) := rfl
    rw [hmap, ← LinearMap.image_convexHull, hs]
    ext y; simp [f, mem_smul_set]

lemma faces_vadd (a : E) (P : Set E) (d : ℕ) :
    OMA.S_mo_421549.faces (a +ᵥ P) d = (fun F => a +ᵥ F) '' OMA.S_mo_421549.faces P d := by
  ext G
  simp only [OMA.S_mo_421549.faces, mem_ofPred_eq, mem_image]
  constructor
  · rintro ⟨hGne, hGdim, L, b, hLne, hLb, hGeq⟩
    refine ⟨(-a) +ᵥ G, ⟨?_, ?_, L, b - L a, hLne, ?_, ?_⟩, ?_⟩
    · rcases hGne with ⟨x, hx⟩; exact ⟨-a + x, ⟨x, hx, rfl⟩⟩
    · rw [direction_affineSpan_vadd]; exact hGdim
    · intro x hx
      have : L (a + x) ≤ b := hLb (a + x) ⟨x, hx, rfl⟩
      rw [map_add] at this
      linarith
    · ext x
      simp only [mem_vadd_set, mem_ofPred_eq]
      constructor
      · rintro ⟨y, hy, rfl⟩
        rw [hGeq] at hy
        rcases hy with ⟨⟨z, hz, rfl⟩, hLy⟩
        simp only [vadd_eq_add] at hLy ⊢
        rw [neg_add_cancel_left]
        refine ⟨hz, ?_⟩
        rw [map_add] at hLy
        linarith
      · rintro ⟨hxP, hLx⟩
        refine ⟨a + x, ?_, by simp⟩
        rw [hGeq]
        refine ⟨⟨x, hxP, rfl⟩, ?_⟩
        rw [map_add]; linarith
    · ext y; simp
  · rintro ⟨F, ⟨hFne, hFdim, L, b, hLne, hLb, hFeq⟩, rfl⟩
    refine ⟨?_, ?_, L, b + L a, hLne, ?_, ?_⟩
    · rcases hFne with ⟨x, hx⟩; exact ⟨a + x, ⟨x, hx, rfl⟩⟩
    · rw [direction_affineSpan_vadd]; exact hFdim
    · rintro _ ⟨x, hx, rfl⟩
      change L (a + x) ≤ b + L a
      rw [map_add]
      linarith [hLb x hx]
    · ext y
      simp only [mem_vadd_set, mem_ofPred_eq]
      constructor
      · rintro ⟨x, hx, rfl⟩
        rw [hFeq] at hx
        refine ⟨⟨x, hx.1, rfl⟩, ?_⟩
        change L (a + x) = b + L a
        rw [map_add, hx.2, add_comm]
      · rintro ⟨⟨x, hx, rfl⟩, hLy⟩
        refine ⟨x, ?_, rfl⟩
        rw [hFeq]
        refine ⟨hx, ?_⟩
        change L (a + x) = b + L a at hLy
        rw [map_add] at hLy
        linarith

lemma faces_smul {r : ℝ} (hr : 0 < r) (P : Set E) (d : ℕ) :
    OMA.S_mo_421549.faces (r • P) d = (fun F => r • F) '' OMA.S_mo_421549.faces P d := by
  ext G
  simp only [OMA.S_mo_421549.faces, mem_ofPred_eq, mem_image]
  constructor
  · rintro ⟨hGne, hGdim, L, b, hLne, hLb, hGeq⟩
    refine ⟨r⁻¹ • G, ⟨?_, ?_, L, r⁻¹ * b, hLne, ?_, ?_⟩, ?_⟩
    · rcases hGne with ⟨x, hx⟩; exact ⟨r⁻¹ • x, ⟨x, hx, rfl⟩⟩
    · rw [direction_affineSpan_smul (inv_ne_zero hr.ne')]; exact hGdim
    · intro x hx
      have : L (r • x) ≤ b := hLb (r • x) ⟨x, hx, rfl⟩
      rw [map_smul, smul_eq_mul] at this
      have hpos : 0 < r⁻¹ := inv_pos.mpr hr
      calc L x = r⁻¹ * (r * L x) := by field_simp [hr.ne']
        _ ≤ r⁻¹ * b := mul_le_mul_of_nonneg_left this hpos.le
    · ext x
      simp only [mem_smul_set, mem_ofPred_eq]
      constructor
      · rintro ⟨y, hy, rfl⟩
        rw [hGeq] at hy
        rcases hy with ⟨⟨z, hz, rfl⟩, hLy⟩
        rw [inv_smul_smul₀ hr.ne']
        refine ⟨hz, ?_⟩
        rw [map_smul, smul_eq_mul] at hLy
        field_simp [hr.ne'] at hLy ⊢
        linarith
      · rintro ⟨hxP, hLx⟩
        refine ⟨r • x, ?_, inv_smul_smul₀ hr.ne' x⟩
        rw [hGeq]
        refine ⟨⟨x, hxP, rfl⟩, ?_⟩
        rw [map_smul, smul_eq_mul, hLx]
        field_simp [hr.ne']
    · ext y
      simp only [mem_smul_set]
      constructor
      · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
        rwa [smul_inv_smul₀ hr.ne']
      · intro hy
        exact ⟨r⁻¹ • y, ⟨y, hy, rfl⟩, smul_inv_smul₀ hr.ne' y⟩
  · rintro ⟨F, ⟨hFne, hFdim, L, b, hLne, hLb, hFeq⟩, rfl⟩
    refine ⟨?_, ?_, L, r * b, hLne, ?_, ?_⟩
    · rcases hFne with ⟨x, hx⟩; exact ⟨r • x, ⟨x, hx, rfl⟩⟩
    · rw [direction_affineSpan_smul hr.ne']; exact hFdim
    · rintro _ ⟨x, hx, rfl⟩
      rw [map_smul, smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (hLb x hx) hr.le
    · ext y
      simp only [mem_smul_set, mem_ofPred_eq]
      constructor
      · rintro ⟨x, hx, rfl⟩
        rw [hFeq] at hx
        refine ⟨⟨x, hx.1, rfl⟩, ?_⟩
        rw [map_smul, smul_eq_mul, hx.2]
      · rintro ⟨⟨x, hx, rfl⟩, hLy⟩
        refine ⟨x, ?_, rfl⟩
        rw [hFeq]
        refine ⟨hx, ?_⟩
        rw [map_smul, smul_eq_mul] at hLy
        exact mul_left_cancel₀ hr.ne' hLy

lemma area_vadd (a : E) (P : Set E) :
    OMA.S_mo_421549.area (a +ᵥ P) = OMA.S_mo_421549.area P := by
  unfold OMA.S_mo_421549.area
  have h1 : a +ᵥ P = (Homeomorph.addLeft a) '' P := by
    ext y
    simp only [mem_vadd_set, mem_image, Homeomorph.coe_addLeft]
    rfl
  have hfr : frontier (a +ᵥ P) = (IsometryEquiv.vaddConst a) '' frontier P := by
    rw [h1, ← (Homeomorph.addLeft a).image_frontier]
    ext y; simp [IsometryEquiv.vaddConst, add_comm]
  rw [hfr, (IsometryEquiv.vaddConst a).hausdorffMeasure_image]

lemma area_smul {r : ℝ} (hr : 0 < r) (P : Set E) :
    OMA.S_mo_421549.area (r • P) = ENNReal.ofReal (r ^ 2) * OMA.S_mo_421549.area P := by
  unfold OMA.S_mo_421549.area
  have h1 : r • P = (Homeomorph.smulOfNeZero r hr.ne') '' P := by
    ext y; simp [mem_smul_set]
  have hfr : frontier (r • P) = r • frontier P := by
    rw [h1, ← (Homeomorph.smulOfNeZero r hr.ne').image_frontier]
    ext y; simp [mem_smul_set]
  rw [hfr, Measure.hausdorffMeasure_smul₀ (by norm_num : (0 : ℝ) ≤ 2) hr.ne']
  rw [ENNReal.smul_def, smul_eq_mul]
  congr 1
  rw [Real.nnnorm_of_nonneg hr.le, ENNReal.coe_rpow_of_nonneg _ (by norm_num),
    ENNReal.rpow_two, ENNReal.ofReal_pow hr.le, ENNReal.ofReal_eq_coe_nnreal hr.le]

lemma volume_vadd (a : E) (P : Set E) : volume (a +ᵥ P) = volume P := by
  simp

lemma volume_smul {r : ℝ} (hr : 0 < r) (P : Set E) :
    volume (r • P) = ENNReal.ofReal (r ^ 3) * volume P := by
  rw [Measure.addHaar_smul_of_nonneg volume hr.le]
  simp [E]

lemma faces_ncard_vadd (a : E) (P : Set E) (d : ℕ) :
    (OMA.S_mo_421549.faces (a +ᵥ P) d).ncard = (OMA.S_mo_421549.faces P d).ncard := by
  rw [faces_vadd]
  refine Set.ncard_image_of_injective _ ?_
  intro F₁ F₂ h
  dsimp only at h
  ext x
  have hx : a + x ∈ a +ᵥ F₁ ↔ a + x ∈ a +ᵥ F₂ := by rw [h]
  simpa [mem_vadd_set] using hx

lemma faces_ncard_smul {r : ℝ} (hr : 0 < r) (P : Set E) (d : ℕ) :
    (OMA.S_mo_421549.faces (r • P) d).ncard = (OMA.S_mo_421549.faces P d).ncard := by
  rw [faces_smul hr]
  refine Set.ncard_image_of_injective _ ?_
  intro F₁ F₂ h
  dsimp only at h
  ext x
  have hx : r • x ∈ r • F₁ ↔ r • x ∈ r • F₂ := by rw [h]
  simpa [mem_smul_set, smul_right_inj hr.ne'] using hx

lemma optimal_vadd (a : E) {P : Set E} (hP : OMA.S_mo_421549.optimal P) :
    OMA.S_mo_421549.optimal (a +ᵥ P) := by
  refine ⟨polyhedron_vadd a hP.1, fun Q hQ hcard harea => ?_⟩
  rw [faces_ncard_vadd] at hcard
  rw [area_vadd] at harea
  rw [volume_vadd]
  exact hP.2 Q hQ hcard harea

lemma optimal_smul {r : ℝ} (hr : 0 < r) {P : Set E} (hP : OMA.S_mo_421549.optimal P) :
    OMA.S_mo_421549.optimal (r • P) := by
  refine ⟨polyhedron_smul hr hP.1, fun Q hQ hcard harea => ?_⟩
  have hQ' : OMA.S_mo_421549.polyhedron (r⁻¹ • Q) := polyhedron_smul (inv_pos.mpr hr) hQ
  have hcard' : (OMA.S_mo_421549.faces (r⁻¹ • Q) 2).ncard = (OMA.S_mo_421549.faces P 2).ncard := by
    rw [faces_ncard_smul (inv_pos.mpr hr), hcard, faces_ncard_smul hr]
  have harea' : OMA.S_mo_421549.area (r⁻¹ • Q) = OMA.S_mo_421549.area P := by
    rw [area_smul (inv_pos.mpr hr), harea, area_smul hr, ← mul_assoc,
      ← ENNReal.ofReal_mul (sq_nonneg _)]
    have : (r⁻¹) ^ 2 * r ^ 2 = 1 := by field_simp [hr.ne']
    rw [this, ENNReal.ofReal_one, one_mul]
  have hvol := hP.2 (r⁻¹ • Q) hQ' hcard' harea'
  rw [volume_smul (inv_pos.mpr hr)] at hvol
  calc volume Q = ENNReal.ofReal (r ^ 3) * (ENNReal.ofReal ((r⁻¹) ^ 3) * volume Q) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (pow_nonneg hr.le 3)]
        have : r ^ 3 * (r⁻¹) ^ 3 = 1 := by field_simp [hr.ne']
        rw [this, ENNReal.ofReal_one, one_mul]
    _ ≤ ENNReal.ofReal (r ^ 3) * volume P := by gcongr
    _ = volume (r • P) := (volume_smul hr P).symm

lemma edge_ncard_vadd (a : E) (P F : Set E) :
    {e | e ∈ OMA.S_mo_421549.faces (a +ᵥ P) 1 ∧ e ⊆ a +ᵥ F}.ncard =
      {e | e ∈ OMA.S_mo_421549.faces P 1 ∧ e ⊆ F}.ncard := by
  have heq : {e | e ∈ OMA.S_mo_421549.faces (a +ᵥ P) 1 ∧ e ⊆ a +ᵥ F} =
      (fun e => a +ᵥ e) '' {e | e ∈ OMA.S_mo_421549.faces P 1 ∧ e ⊆ F} := by
    ext g
    simp only [faces_vadd, mem_ofPred_eq, mem_image]
    constructor
    · rintro ⟨⟨e, he, rfl⟩, hsub⟩
      refine ⟨e, ⟨he, fun x hx => ?_⟩, rfl⟩
      have : a + x ∈ a +ᵥ F := hsub ⟨x, hx, rfl⟩
      simpa [mem_vadd_set] using this
    · rintro ⟨e, ⟨he, hsub⟩, rfl⟩
      exact ⟨⟨e, he, rfl⟩, vadd_set_subset_vadd_set_iff.mpr hsub⟩
  rw [heq]
  refine Set.ncard_image_of_injective _ ?_
  intro e₁ e₂ h
  dsimp only at h
  ext x
  have hx : a + x ∈ a +ᵥ e₁ ↔ a + x ∈ a +ᵥ e₂ := by rw [h]
  simpa [mem_vadd_set] using hx

lemma edge_ncard_smul {r : ℝ} (hr : 0 < r) (P F : Set E) :
    {e | e ∈ OMA.S_mo_421549.faces (r • P) 1 ∧ e ⊆ r • F}.ncard =
      {e | e ∈ OMA.S_mo_421549.faces P 1 ∧ e ⊆ F}.ncard := by
  have heq : {e | e ∈ OMA.S_mo_421549.faces (r • P) 1 ∧ e ⊆ r • F} =
      (fun e => r • e) '' {e | e ∈ OMA.S_mo_421549.faces P 1 ∧ e ⊆ F} := by
    ext g
    simp only [faces_smul hr, mem_ofPred_eq, mem_image]
    constructor
    · rintro ⟨⟨e, he, rfl⟩, hsub⟩
      refine ⟨e, ⟨he, fun x hx => ?_⟩, rfl⟩
      have : r • x ∈ r • F := hsub ⟨x, hx, rfl⟩
      simpa [mem_smul_set, smul_right_inj hr.ne'] using this
    · rintro ⟨e, ⟨he, hsub⟩, rfl⟩
      exact ⟨⟨e, he, rfl⟩, smul_set_mono hsub⟩
  rw [heq]
  refine Set.ncard_image_of_injective _ ?_
  intro e₁ e₂ h
  dsimp only at h
  ext x
  have hx : r • x ∈ r • e₁ ↔ r • x ∈ r • e₂ := by rw [h]
  simpa [mem_smul_set, smul_right_inj hr.ne'] using hx

/-! ## Part 2: Polyhedron V-to-H and H-to-V representations, area, volume, and edges -/

lemma polyhedron_isCompact {P : Set E} (hP : OMA.S_mo_421549.polyhedron P) : IsCompact P := by
  rcases hP with ⟨_, s, rfl⟩
  exact s.finite_toSet.isCompact_convexHull ℝ

lemma polyhedron_convex {P : Set E} (hP : OMA.S_mo_421549.polyhedron P) : Convex ℝ P := by
  rcases hP with ⟨_, s, rfl⟩
  exact convex_convexHull ℝ (s : Set E)

lemma polyhedron_isClosed {P : Set E} (hP : OMA.S_mo_421549.polyhedron P) : IsClosed P :=
  (polyhedron_isCompact hP).isClosed

lemma linearMap_eq_inner (L : E →ₗ[ℝ] ℝ) : ∃ w : E, ∀ x : E, L x = ⟪w, x⟫ := by
  let e := EuclideanSpace.basisFun (Fin 3) ℝ
  let w : E := WithLp.toLp 2 ![L (e 0), L (e 1), L (e 2)]
  refine ⟨w, fun x => ?_⟩
  have hsum := e.sum_repr' x
  rw [Fin.sum_univ_three] at hsum
  have hr : ∀ i : Fin 3, ⟪e i, x⟫ = x i := fun i => (e.repr_apply_apply x i).symm
  have hLx : L x = x 0 * L (e 0) + x 1 * L (e 1) + x 2 * L (e 2) := by
    conv_lhs => rw [← hsum]
    simp only [map_add, map_smul, smul_eq_mul, hr]
  rw [hLx, PiLp.inner_apply, Fin.sum_univ_three]
  simp [w]

lemma exposed_face_eq_convexHull (s : Finset E) (L : E →ₗ[ℝ] ℝ) (b : ℝ)
    (hLb : ∀ x ∈ convexHull ℝ (s : Set E), L x ≤ b) :
    {x | x ∈ convexHull ℝ (s : Set E) ∧ L x = b} =
      convexHull ℝ ((s.filter (fun p => L p = b) : Finset E) : Set E) := by
  apply Subset.antisymm
  · intro x hx
    rcases hx with ⟨hxH, hLx⟩
    rw [Finset.convexHull_eq] at hxH ⊢
    rcases hxH with ⟨w, hw0, hw1, hwx⟩
    have hzero : ∀ p ∈ s, w p ≠ 0 → L p = b := by
      intro p hp hwp
      by_contra hne
      have hle : L p ≤ b := hLb p (subset_convexHull ℝ (s : Set E) hp)
      have hlt : L p < b := lt_of_le_of_ne hle hne
      have hsum : ∑ q ∈ s, w q * (b - L q) = 0 := by
        have h1 : ∑ q ∈ s, w q * L q = b := by
          have := congrArg L hwx
          rw [s.centerMass_eq_of_sum_1 id hw1, map_sum] at this
          simpa [map_smul, smul_eq_mul, hLx] using this
        have h2 : ∑ q ∈ s, w q * b = b := by
          rw [← Finset.sum_mul, hw1, one_mul]
        calc ∑ q ∈ s, w q * (b - L q)
            = ∑ q ∈ s, (w q * b - w q * L q) := by congr 1; ext q; ring
          _ = (∑ q ∈ s, w q * b) - ∑ q ∈ s, w q * L q := Finset.sum_sub_distrib _ _
          _ = 0 := by linarith
      have hpos_term : 0 < w p * (b - L p) :=
        mul_pos (lt_of_le_of_ne (hw0 p hp) (Ne.symm hwp)) (sub_pos.mpr hlt)
      have hnn : ∀ q ∈ s, 0 ≤ w q * (b - L q) := fun q hq =>
        mul_nonneg (hw0 q hq) (sub_nonneg.mpr (hLb q (subset_convexHull ℝ (s : Set E) hq)))
      have hle_sum : w p * (b - L p) ≤ ∑ q ∈ s, w q * (b - L q) :=
        Finset.single_le_sum hnn hp
      linarith
    have hw1' : ∑ p ∈ s.filter (fun p => L p = b), w p = 1 := by
      rw [← hw1]
      apply Finset.sum_subset (Finset.filter_subset _ s)
      intro p hp hnot
      by_contra hne
      exact hnot (Finset.mem_filter.mpr ⟨hp, hzero p hp hne⟩)
    refine ⟨w, fun p hp => hw0 p (Finset.mem_of_mem_filter p hp), hw1', ?_⟩
    rw [(s.filter (fun p => L p = b)).centerMass_eq_of_sum_1 id hw1']
    rw [s.centerMass_eq_of_sum_1 id hw1] at hwx
    rw [← hwx]
    apply Finset.sum_subset (Finset.filter_subset _ s)
    intro p hp hnot
    have hw0p : w p = 0 := by
      by_contra hne
      exact hnot (Finset.mem_filter.mpr ⟨hp, hzero p hp hne⟩)
    simp [hw0p]
  · apply convexHull_min
    · intro p hp
      simp only [Finset.coe_filter, mem_ofPred_eq] at hp
      exact ⟨subset_convexHull ℝ (s : Set E) hp.1, hp.2⟩
    · have hconv1 : Convex ℝ (convexHull ℝ (s : Set E)) := convex_convexHull ℝ _
      have hconv2 : Convex ℝ {x : E | L x = b} := by
        intro x hx y hy a c _ _ hac
        simp only [mem_ofPred_eq] at hx hy ⊢
        rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hx, hy, ← add_mul, hac, one_mul]
      exact hconv1.inter hconv2

/-- Every exposed face of a polyhedron `P = convexHull s` is determined by `F ∩ s`. -/
lemma faces_finite {P : Set E} (hP : OMA.S_mo_421549.polyhedron P) (d : ℕ) :
    (OMA.S_mo_421549.faces P d).Finite := by
  rcases hP with ⟨_, s, rfl⟩
  classical
  let φ : Set E → Finset E := fun F => s.filter (fun p => p ∈ F)
  have hinj : InjOn φ (OMA.S_mo_421549.faces (convexHull ℝ (s : Set E)) d) := by
    intro F₁ hF₁ F₂ hF₂ hEq
    rcases hF₁ with ⟨_, _, L₁, b₁, _, hLb₁, hF₁eq⟩
    rcases hF₂ with ⟨_, _, L₂, b₂, _, hLb₂, hF₂eq⟩
    have hset1 : s.filter (fun p => L₁ p = b₁) = φ F₁ := by
      ext p
      simp only [Finset.mem_filter, φ]
      constructor
      · rintro ⟨hp, hL⟩
        refine ⟨hp, ?_⟩
        rw [hF₁eq]
        exact ⟨subset_convexHull ℝ _ hp, hL⟩
      · rintro ⟨hp, hpF⟩
        rw [hF₁eq] at hpF
        exact ⟨hp, hpF.2⟩
    have hset2 : s.filter (fun p => L₂ p = b₂) = φ F₂ := by
      ext p
      simp only [Finset.mem_filter, φ]
      constructor
      · rintro ⟨hp, hL⟩
        refine ⟨hp, ?_⟩
        rw [hF₂eq]
        exact ⟨subset_convexHull ℝ _ hp, hL⟩
      · rintro ⟨hp, hpF⟩
        rw [hF₂eq] at hpF
        exact ⟨hp, hpF.2⟩
    have h1 : F₁ = convexHull ℝ ((φ F₁ : Finset E) : Set E) := by
      conv_lhs => rw [hF₁eq]
      rw [exposed_face_eq_convexHull s L₁ b₁ hLb₁, hset1]
    have h2 : F₂ = convexHull ℝ ((φ F₂ : Finset E) : Set E) := by
      conv_lhs => rw [hF₂eq]
      rw [exposed_face_eq_convexHull s L₂ b₂ hLb₂, hset2]
    rw [h1, h2, hEq]
  exact Set.Finite.of_finite_image (Set.Finite.subset (s.powerset.finite_toSet)
    (fun t ht => by rcases ht with ⟨F, _, rfl⟩; exact Finset.mem_powerset.mpr (Finset.filter_subset _ s))) hinj

/-- Any face `F ∈ faces P d` is given by a unit outward normal `u` and support `h`. -/
lemma face_exists_unit_normal {P F : Set E} {d : ℕ}
    (hF : F ∈ OMA.S_mo_421549.faces P d) :
    ∃ (u : E) (h : ℝ), ‖u‖ = 1 ∧ (∀ x ∈ P, ⟪u, x⟫ ≤ h) ∧ F = {x | x ∈ P ∧ ⟪u, x⟫ = h} := by
  rcases hF with ⟨_, _, L, b, hLne, hLb, hFeq⟩
  obtain ⟨w, hw⟩ := linearMap_eq_inner L
  have hwne : w ≠ 0 := by
    intro h0; apply hLne; ext x; simp [hw, h0]
  have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hwne
  refine ⟨‖w‖⁻¹ • w, ‖w‖⁻¹ * b, ?_, ?_, ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hwn.le), inv_mul_cancel₀ hwn.ne']
  · intro x hx
    rw [inner_smul_left]
    simp only [conj_trivial]
    have := hLb x hx
    rw [hw] at this
    exact mul_le_mul_of_nonneg_left this (inv_nonneg.mpr hwn.le)
  · rw [hFeq]; ext x
    simp only [mem_ofPred_eq, inner_smul_left, conj_trivial, hw]
    constructor
    · rintro ⟨hxP, hwx⟩; exact ⟨hxP, by rw [hwx]⟩
    · rintro ⟨hxP, hwx⟩; exact ⟨hxP, mul_left_cancel₀ (inv_ne_zero hwn.ne') hwx⟩

/-- For an interior point `x₀ ∈ interior P`, any supporting unit normal satisfies `⟪u, x₀⟫ < h`. -/
lemma inner_lt_of_mem_interior {P : Set E} {x₀ u : E} {h : ℝ}
    (hx₀ : x₀ ∈ interior P) (hu : ‖u‖ = 1) (hP : ∀ x ∈ P, ⟪u, x⟫ ≤ h) :
    ⟪u, x₀⟫ < h := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x₀ hx₀
  have hmem : x₀ + (r / 2) • u ∈ P := by
    apply interior_subset
    apply hball
    rw [Metric.mem_ball, dist_eq_norm]
    have : x₀ + (r / 2) • u - x₀ = (r / 2) • u := by abel
    rw [this, norm_smul, hu, mul_one, Real.norm_of_nonneg (by linarith)]
    linarith
  have hle := hP _ hmem
  rw [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, hu] at hle
  linarith

/-- Uniqueness of the unit outward normal `(u, h)` of a 2D facet `F ∈ faces P 2`. -/
lemma facet_unit_normal_unique {P F : Set E} (hP : OMA.S_mo_421549.polyhedron P)
    (hF : F ∈ OMA.S_mo_421549.faces P 2)
    {u₁ u₂ : E} {h₁ h₂ : ℝ}
    (hu₁ : ‖u₁‖ = 1) (hu₂ : ‖u₂‖ = 1)
    (hP₁ : ∀ x ∈ P, ⟪u₁, x⟫ ≤ h₁) (hP₂ : ∀ x ∈ P, ⟪u₂, x⟫ ≤ h₂)
    (hF₁ : F = {x | x ∈ P ∧ ⟪u₁, x⟫ = h₁}) (hF₂ : F = {x | x ∈ P ∧ ⟪u₂, x⟫ = h₂}) :
    u₁ = u₂ ∧ h₁ = h₂ := by
  rcases hP with ⟨⟨x₀, hx₀⟩, _⟩
  rcases hF with ⟨⟨p, hp⟩, hdim, _⟩
  have horth1 : u₁ ∈ (affineSpan ℝ F).directionᗮ := by
    rw [Submodule.mem_orthogonal]
    intro v hv
    rw [direction_affineSpan, vectorSpan_def] at hv
    refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ ha hb => by rw [inner_add_left, ha, hb, add_zero])
      (fun r _ _ ha => by rw [inner_smul_left, ha, mul_zero]) hv
    rintro _ ⟨x, hx, y, hy, rfl⟩
    dsimp only
    rw [vsub_eq_sub, inner_sub_left]
    rw [hF₁] at hx hy
    rw [real_inner_comm u₁ x, real_inner_comm u₁ y, hx.2, hy.2, sub_self]
  have horth2 : u₂ ∈ (affineSpan ℝ F).directionᗮ := by
    rw [Submodule.mem_orthogonal]
    intro v hv
    rw [direction_affineSpan, vectorSpan_def] at hv
    refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ ha hb => by rw [inner_add_left, ha, hb, add_zero])
      (fun r _ _ ha => by rw [inner_smul_left, ha, mul_zero]) hv
    rintro _ ⟨x, hx, y, hy, rfl⟩
    dsimp only
    rw [vsub_eq_sub, inner_sub_left]
    rw [hF₂] at hx hy
    rw [real_inner_comm u₂ x, real_inner_comm u₂ y, hx.2, hy.2, sub_self]
  have hdim_orth : Module.finrank ℝ (affineSpan ℝ F).directionᗮ = 1 := by
    have hadd := Submodule.finrank_add_finrank_orthogonal (affineSpan ℝ F).direction
    have hE : Module.finrank ℝ E = 3 := by simp [E]
    rw [hdim, hE] at hadd
    omega
  have hu₁_ne : u₁ ≠ 0 := by intro h; simp [h] at hu₁
  have hspan : Submodule.span ℝ {u₁} = (affineSpan ℝ F).directionᗮ := by
    apply Submodule.eq_of_le_of_finrank_le
    · exact Submodule.span_le.mpr (singleton_subset_iff.mpr horth1)
    · rw [finrank_span_singleton hu₁_ne, hdim_orth]
  have hu₂_mem : u₂ ∈ Submodule.span ℝ {u₁} := by rwa [hspan]
  rw [Submodule.mem_span_singleton] at hu₂_mem
  obtain ⟨c, hc⟩ := hu₂_mem
  have hc_abs : |c| = 1 := by
    have := congrArg norm hc
    rw [norm_smul, hu₁, hu₂, mul_one, Real.norm_eq_abs] at this
    exact this
  have h1lt : ⟪u₁, x₀⟫ < h₁ := inner_lt_of_mem_interior hx₀ hu₁ hP₁
  have h2lt : ⟪u₂, x₀⟫ < h₂ := inner_lt_of_mem_interior hx₀ hu₂ hP₂
  have hp1 : ⟪u₁, p⟫ = h₁ := by rw [hF₁] at hp; exact hp.2
  have hp2 : ⟪u₂, p⟫ = h₂ := by rw [hF₂] at hp; exact hp.2
  have hsub : ⟪u₂, p - x₀⟫ = c * ⟪u₁, p - x₀⟫ := by
    rw [← hc, inner_smul_left]; simp
  have hpos1 : 0 < ⟪u₁, p - x₀⟫ := by rw [inner_sub_right, hp1]; linarith
  have hpos2 : 0 < ⟪u₂, p - x₀⟫ := by rw [inner_sub_right, hp2]; linarith
  have hc_pos : 0 < c := by nlinarith
  have hc1 : c = 1 := by rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp hc_abs with h | h <;> linarith
  subst hc1
  simp only [one_smul] at hc
  refine ⟨hc, ?_⟩
  rw [← hp1, ← hp2, hc]

/-- Canonical unit outward normal of a facet `F ∈ faces P 2`. -/
noncomputable def facetNormal (P F : Set E) : E :=
  open Classical in
  if h : F ∈ OMA.S_mo_421549.faces P 2 then (face_exists_unit_normal h).choose else 0

/-- Canonical support height of a facet `F ∈ faces P 2`. -/
noncomputable def facetHeight (P F : Set E) : ℝ :=
  open Classical in
  if h : F ∈ OMA.S_mo_421549.faces P 2 then (face_exists_unit_normal h).choose_spec.choose else 0

lemma facetNormal_spec {P F : Set E} (hF : F ∈ OMA.S_mo_421549.faces P 2) :
    ‖facetNormal P F‖ = 1 ∧ (∀ x ∈ P, ⟪facetNormal P F, x⟫ ≤ facetHeight P F) ∧
      F = {x | x ∈ P ∧ ⟪facetNormal P F, x⟫ = facetHeight P F} := by
  simp only [facetNormal, facetHeight, dif_pos hF]
  exact (face_exists_unit_normal hF).choose_spec.choose_spec

/-- Distinct facets of a polyhedron have distinct unit outward normals. -/
lemma facetNormal_injOn {P : Set E} :
    InjOn (facetNormal P) (OMA.S_mo_421549.faces P 2) := by
  intro F₁ hF₁ F₂ hF₂ hEq
  obtain ⟨_, hP₁, hF₁eq⟩ := facetNormal_spec hF₁
  obtain ⟨_, hP₂, hF₂eq⟩ := facetNormal_spec hF₂
  rcases hF₁ with ⟨⟨p₁, hp₁⟩, _⟩
  rcases hF₂ with ⟨⟨p₂, hp₂⟩, _⟩
  have hle1 : facetHeight P F₁ ≤ facetHeight P F₂ := by
    rw [hF₁eq] at hp₁
    rw [← hp₁.2, hEq]
    exact hP₂ p₁ hp₁.1
  have hle2 : facetHeight P F₂ ≤ facetHeight P F₁ := by
    rw [hF₂eq] at hp₂
    rw [← hp₂.2, ← hEq]
    exact hP₁ p₂ hp₂.1
  have hH : facetHeight P F₁ = facetHeight P F₂ := le_antisymm hle1 hle2
  rw [hF₁eq, hF₂eq, hEq, hH]

/-- Any nonempty open ball in `E` avoids any finite collection of proper affine subspaces. -/
lemma exists_mem_ball_not_mem_finset_affine {x : E} {r : ℝ} (hr : 0 < r)
    (𝒜 : Finset (AffineSubspace ℝ E)) (h𝒜 : ∀ A ∈ 𝒜, A ≠ ⊤) :
    ∃ y ∈ Metric.ball x r, ∀ A ∈ 𝒜, y ∉ A := by
  have hzero : volume (⋃ A ∈ (𝒜 : Set (AffineSubspace ℝ E)), (A : Set E)) = 0 := by
    rw [measure_biUnion_null_iff 𝒜.countable_toSet]
    intro A hA
    exact Measure.addHaar_affineSubspace volume A (h𝒜 A hA)
  have hpos : 0 < volume (Metric.ball x r) :=
    Metric.isOpen_ball.measure_pos volume ⟨x, Metric.mem_ball_self hr⟩
  have hne : (Metric.ball x r \ ⋃ A ∈ (𝒜 : Set (AffineSubspace ℝ E)), (A : Set E)).Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hemp
    have hle := measure_mono (μ := volume) hemp
    rw [hzero] at hle
    exact (not_le_of_gt hpos) hle
  obtain ⟨y, hyB, hyN⟩ := hne
  refine ⟨y, hyB, fun A hA hyA => hyN ?_⟩
  exact mem_biUnion hA hyA

/-- If `x ∈ convexHull ℝ s` and `finrank (affineSpan ℝ (convexHull ℝ s)).direction ≤ 1`,
then `x ∈ affineSpan ℝ {a, b}` for some `a, b ∈ s`. -/
lemma mem_affineSpan_pair_of_finrank_le_one (s : Finset E) {x : E}
    (hx : x ∈ convexHull ℝ (s : Set E))
    (hdim : Module.finrank ℝ (affineSpan ℝ (convexHull ℝ (s : Set E))).direction ≤ 1) :
    ∃ a ∈ s, ∃ b ∈ s, x ∈ affineSpan ℝ ({a, b} : Set E) := by
  have hne : s.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    simp [hemp] at hx
  obtain ⟨p₀, hp₀⟩ := hne
  by_cases h0 : (affineSpan ℝ (convexHull ℝ (s : Set E))).direction = ⊥
  · refine ⟨p₀, hp₀, p₀, hp₀, ?_⟩
    have hv : x -ᵥ p₀ ∈ (affineSpan ℝ (convexHull ℝ (s : Set E))).direction :=
      AffineSubspace.vsub_mem_direction
        (subset_affineSpan ℝ _ hx)
        (subset_affineSpan ℝ _ (subset_convexHull ℝ _ hp₀))
    rw [h0, Submodule.mem_bot, vsub_eq_zero_iff_eq] at hv
    rw [hv]
    exact subset_affineSpan ℝ _ (by simp)
  · have hex : ∃ a ∈ s, a ≠ p₀ := by
      by_contra hall
      push Not at hall
      have hsub : (s : Set E) ⊆ {p₀} := fun y hy => mem_singleton_iff.mpr (hall y hy)
      have hch : convexHull ℝ (s : Set E) ⊆ {p₀} :=
        convexHull_min hsub (convex_singleton p₀)
      apply h0
      rw [direction_affineSpan, vectorSpan_def, Submodule.span_eq_bot]
      rintro v ⟨y, hy, z, hz, rfl⟩
      have hy' := mem_singleton_iff.mp (hch hy)
      have hz' := mem_singleton_iff.mp (hch hz)
      simp [hy', hz']
    obtain ⟨a, ha, hap₀⟩ := hex
    have hdir_le : (affineSpan ℝ ({p₀, a} : Set E)).direction ≤
        (affineSpan ℝ (convexHull ℝ (s : Set E))).direction := by
      apply AffineSubspace.direction_le
      apply affineSpan_mono
      intro y hy
      simp only [mem_insert_iff, mem_singleton_iff] at hy
      rcases hy with rfl | rfl
      · exact subset_convexHull ℝ _ hp₀
      · exact subset_convexHull ℝ _ ha
    have hvne : a -ᵥ p₀ ≠ 0 := vsub_ne_zero.mpr hap₀
    have hvmem : a -ᵥ p₀ ∈ (affineSpan ℝ ({p₀, a} : Set E)).direction :=
      AffineSubspace.vsub_mem_direction
        (subset_affineSpan ℝ _ (by simp)) (subset_affineSpan ℝ _ (by simp))
    have hfin1 : 1 ≤ Module.finrank ℝ (affineSpan ℝ ({p₀, a} : Set E)).direction := by
      have := Submodule.finrank_mono (Submodule.span_le.mpr (singleton_subset_iff.mpr hvmem))
      rwa [finrank_span_singleton hvne] at this
    have hdir_eq : (affineSpan ℝ ({p₀, a} : Set E)).direction =
        (affineSpan ℝ (convexHull ℝ (s : Set E))).direction :=
      Submodule.eq_of_le_of_finrank_le hdir_le (hdim.trans hfin1)
    refine ⟨p₀, hp₀, a, ha, ?_⟩
    have hvx : x -ᵥ p₀ ∈ (affineSpan ℝ ({p₀, a} : Set E)).direction := by
      rw [hdir_eq]
      exact AffineSubspace.vsub_mem_direction
        (subset_affineSpan ℝ _ hx) (subset_affineSpan ℝ _ (subset_convexHull ℝ _ hp₀))
    have hx_eq : x = (x -ᵥ p₀) +ᵥ p₀ := (vsub_vadd x p₀).symm
    rw [hx_eq]
    exact AffineSubspace.vadd_mem_of_mem_direction hvx (subset_affineSpan ℝ _ (by simp))

/-- V-to-H representation: a polyhedron is the intersection of its facet half-spaces,
and its frontier is the union of its facets. -/
lemma polyhedron_H_rep {P : Set E} (hP : OMA.S_mo_421549.polyhedron P) :
    P = ⋂ F ∈ OMA.S_mo_421549.faces P 2, {x : E | ⟪facetNormal P F, x⟫ ≤ facetHeight P F} ∧
    frontier P = ⋃ F ∈ OMA.S_mo_421549.faces P 2, F := by
  have hcomp := polyhedron_isCompact hP
  have hconv := polyhedron_convex hP
  have hclosed := polyhedron_isClosed hP
  rcases hP with ⟨⟨x₀, hx₀⟩, s, rfl⟩
  set P := convexHull ℝ (s : Set E)
  have hP_sub : P ⊆ ⋂ F ∈ OMA.S_mo_421549.faces P 2,
      {x : E | ⟪facetNormal P F, x⟫ ≤ facetHeight P F} := by
    intro x hx
    simp only [mem_iInter, mem_ofPred_eq]
    intro F hF
    exact (facetNormal_spec hF).2.1 x hx
  -- Core step: any point z outside P has a facet separating it from P (up to strict inequality on x)
  have hsep_not_mem : ∀ x : E, x ∉ P →
      ∃ F ∈ OMA.S_mo_421549.faces P 2, facetHeight P F < ⟪facetNormal P F, x⟫ := by
    intro x hx
    -- Pick a point z on (x₀, x) still outside P (since P is closed)
    have hx_open : Pᶜ ∈ 𝓝 x := hclosed.isOpen_compl.mem_nhds hx
    have hcont_seg : Continuous (fun δ : ℝ => (1 - δ) • x + δ • x₀) :=
      ((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const)
    have h0 : (1 - (0 : ℝ)) • x + (0 : ℝ) • x₀ = x := by simp
    have hev : ∀ᶠ δ in 𝓝 (0 : ℝ), (1 - δ) • x + δ • x₀ ∈ Pᶜ := by
      have := hcont_seg.continuousAt.preimage_mem_nhds (by rw [h0]; exact hx_open)
      exact this
    obtain ⟨δ₀, hδ₀, hballδ⟩ := Metric.mem_nhds_iff.mp hev
    let δ : ℝ := min (δ₀ / 2) (1 / 2)
    have hδ_pos : 0 < δ := lt_min (by linarith) (by norm_num)
    have hδ_lt1 : δ < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
    let z : E := (1 - δ) • x + δ • x₀
    have hz_not : z ∉ P := by
      apply hballδ
      rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg hδ_pos.le]
      exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
    -- Proper affine subspaces spanned by {x₀, a, b} for a, b ∈ s
    classical
    let 𝒜 : Finset (AffineSubspace ℝ E) :=
      (s ×ˢ s).image (fun ab => affineSpan ℝ ({x₀, ab.1, ab.2} : Set E))
    have h𝒜 : ∀ A ∈ 𝒜, A ≠ ⊤ := by
      intro A hA
      simp only [𝒜, Finset.mem_image, Finset.mem_product] at hA
      rcases hA with ⟨⟨a, b⟩, _, rfl⟩
      intro htop
      have hdim3 : Module.finrank ℝ (affineSpan ℝ ({x₀, a, b} : Set E)).direction = 3 := by
        rw [htop, AffineSubspace.direction_top]
        simp [E]
      have hdim_le : Module.finrank ℝ (affineSpan ℝ ({x₀, a, b} : Set E)).direction ≤ 2 := by
        rw [direction_affineSpan, vectorSpan_def]
        have hsub : Submodule.span ℝ (({x₀, a, b} : Set E) -ᵥ ({x₀, a, b} : Set E)) ≤
            Submodule.span ℝ ({a - x₀, b - x₀} : Set E) := by
          rw [Submodule.span_le]
          rintro v ⟨p, hp, q, hq, rfl⟩
          have hp' : p - x₀ ∈ Submodule.span ℝ ({a - x₀, b - x₀} : Set E) := by
            simp only [mem_insert_iff, mem_singleton_iff] at hp
            rcases hp with rfl | rfl | rfl
            · simp
            · exact Submodule.subset_span (by simp)
            · exact Submodule.subset_span (by simp)
          have hq' : q - x₀ ∈ Submodule.span ℝ ({a - x₀, b - x₀} : Set E) := by
            simp only [mem_insert_iff, mem_singleton_iff] at hq
            rcases hq with rfl | rfl | rfl
            · simp
            · exact Submodule.subset_span (by simp)
            · exact Submodule.subset_span (by simp)
          dsimp only
          have : p -ᵥ q = (p - x₀) - (q - x₀) := by simp [vsub_eq_sub]
          rw [this]
          exact Submodule.sub_mem _ hp' hq'
        calc Module.finrank ℝ (Submodule.span ℝ (({x₀, a, b} : Set E) -ᵥ ({x₀, a, b} : Set E)))
            ≤ Module.finrank ℝ (Submodule.span ℝ ({a - x₀, b - x₀} : Set E)) :=
              Submodule.finrank_mono hsub
          _ ≤ (({a - x₀, b - x₀} : Finset E) : Set E).toFinset.card := by
              have hcoe : (({a - x₀, b - x₀} : Finset E) : Set E) = {a - x₀, b - x₀} := by
                simp
              rw [← hcoe]
              exact finrank_span_le_card _
          _ ≤ 2 := by
              simpa using (Finset.card_le_two (a := a - x₀) (b := b - x₀))
      omega
    -- For every ε > 0 with ball z ε disjoint from P, pick generic z' ∈ ball z ε and find a facet F
    obtain ⟨ε₀, hε₀, hballz⟩ := Metric.isOpen_iff.mp hclosed.isOpen_compl z hz_not
    have hstep : ∀ n : ℕ, ∃ z' ∈ Metric.ball z (min ε₀ (1 / ((n : ℝ) + 1))),
        ∃ F ∈ OMA.S_mo_421549.faces P 2, facetHeight P F < ⟪facetNormal P F, z'⟫ := by
      intro n
      have hrad : 0 < min ε₀ (1 / ((n : ℝ) + 1)) := lt_min hε₀ (by positivity)
      obtain ⟨z', hz'ball, hz'avoid⟩ := exists_mem_ball_not_mem_finset_affine hrad 𝒜 h𝒜
      have hz'_not : z' ∉ P := hballz (Metric.ball_subset_ball (min_le_left _ _) hz'ball)
      let T : Set ℝ := {t : ℝ | 0 ≤ t ∧ t ≤ 1 ∧ (1 - t) • x₀ + t • z' ∈ P}
      have hTne : T.Nonempty := ⟨0, le_rfl, zero_le_one, by simpa using interior_subset hx₀⟩
      have hTbd : BddAbove T := ⟨1, fun t ht => ht.2.1⟩
      have hTclosed : IsClosed T := by
        have h1 : IsClosed {t : ℝ | 0 ≤ t} := isClosed_le continuous_const continuous_id
        have h2 : IsClosed {t : ℝ | t ≤ 1} := isClosed_le continuous_id continuous_const
        have h3 : IsClosed {t : ℝ | (1 - t) • x₀ + t • z' ∈ P} :=
          hclosed.preimage (((continuous_const.sub continuous_id).smul continuous_const).add
            (continuous_id.smul continuous_const))
        have hTeq : T = ({t : ℝ | 0 ≤ t} ∩ {t : ℝ | t ≤ 1}) ∩
            {t : ℝ | (1 - t) • x₀ + t • z' ∈ P} := by
          ext t; simp [T, and_assoc]
        rw [hTeq]; exact (h1.inter h2).inter h3
      let t₁ : ℝ := sSup T
      have ht₁_mem : t₁ ∈ T := hTclosed.csSup_mem hTne hTbd
      have ht₁_lt1 : t₁ < 1 := by
        rcases eq_or_lt_of_le ht₁_mem.2.1 with h1 | hlt
        · exfalso; apply hz'_not
          have := ht₁_mem.2.2; rw [h1] at this; simpa using this
        · exact hlt
      have ht₁_pos : 0 < t₁ := by
        have hcont0 : Continuous (fun t : ℝ => (1 - t) • x₀ + t • z') :=
          ((continuous_const.sub continuous_id).smul continuous_const).add
            (continuous_id.smul continuous_const)
        have h0mem : (1 - (0 : ℝ)) • x₀ + (0 : ℝ) • z' ∈ interior P := by simpa using hx₀
        have hev0 := hcont0.continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds h0mem)
        obtain ⟨r0, hr0, hbr0⟩ := Metric.mem_nhds_iff.mp hev0
        let t0 : ℝ := min (r0 / 2) 1
        have ht0_pos : 0 < t0 := lt_min (by linarith) one_pos
        have ht0_T : t0 ∈ T := ⟨ht0_pos.le, min_le_right _ _, interior_subset (hbr0 (by
          rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg ht0_pos.le]
          exact lt_of_le_of_lt (min_le_left _ _) (by linarith)))⟩
        exact lt_of_lt_of_le ht0_pos (le_csSup hTbd ht0_T)
      let p' : E := (1 - t₁) • x₀ + t₁ • z'
      have hp'_mem : p' ∈ P := ht₁_mem.2.2
      have hp'_not_int : p' ∉ interior P := by
        intro hp'int
        have hcont1 : Continuous (fun t : ℝ => (1 - t) • x₀ + t • z') :=
          ((continuous_const.sub continuous_id).smul continuous_const).add
            (continuous_id.smul continuous_const)
        have hev1 := hcont1.continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds hp'int)
        obtain ⟨r1, hr1, hbr1⟩ := Metric.mem_nhds_iff.mp hev1
        let t2 : ℝ := min (t₁ + r1 / 2) 1
        have ht2_gt : t₁ < t2 := lt_min (by linarith) ht₁_lt1
        have ht2_T : t2 ∈ T := ⟨le_trans ht₁_pos.le ht2_gt.le, min_le_right _ _,
          interior_subset (hbr1 (by
            rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr ht2_gt)]
            linarith [min_le_left (t₁ + r1 / 2) 1]))⟩
        exact not_lt_of_ge (le_csSup hTbd ht2_T) ht2_gt
      -- Separate interior P from p'
      obtain ⟨Lc, hsep⟩ := geometric_hahn_banach_open_point hconv.interior isOpen_interior hp'_not_int
      have hL_le : ∀ y ∈ P, Lc y ≤ Lc p' := by
        have hcl : P = closure (interior P) := by
          rw [hconv.closure_interior_eq_closure_of_nonempty_interior ⟨x₀, hx₀⟩,
            hclosed.closure_eq]
        intro y hy
        rw [hcl] at hy
        exact isClosed_le Lc.continuous continuous_const |>.closure_subset_iff.mpr
          (fun w hw => (hsep w hw).le) hy
      have hLne : Lc.toLinearMap ≠ 0 := by
        intro h0
        have := hsep x₀ hx₀
        have hx0_eq : Lc x₀ = 0 := by simpa using LinearMap.congr_fun h0 x₀
        have hp'_eq : Lc p' = 0 := by simpa using LinearMap.congr_fun h0 p'
        linarith
      let G : Set E := {y | y ∈ P ∧ Lc.toLinearMap y = Lc p'}
      have hp'_G : p' ∈ G := ⟨hp'_mem, rfl⟩
      have hG_hull : G = convexHull ℝ ((s.filter (fun q => Lc.toLinearMap q = Lc p') : Finset E) : Set E) :=
        exposed_face_eq_convexHull s Lc.toLinearMap (Lc p') hL_le
      have hdim_le2 : Module.finrank ℝ (affineSpan ℝ G).direction ≤ 2 := by
        have hle_ker : (affineSpan ℝ G).direction ≤ LinearMap.ker Lc.toLinearMap := by
          rw [direction_affineSpan, vectorSpan_def, Submodule.span_le]
          rintro v ⟨y, hy, w, hw, rfl⟩
          dsimp only
          rw [vsub_eq_sub]
          exact LinearMap.mem_ker.mpr (by rw [map_sub, hy.2, hw.2, sub_self])
        have hker_ne : LinearMap.ker Lc.toLinearMap ≠ ⊤ := by
          intro htop; apply hLne; ext y
          exact LinearMap.mem_ker.mp (htop ▸ Submodule.mem_top)
        have hker_lt : Module.finrank ℝ (LinearMap.ker Lc.toLinearMap) < Module.finrank ℝ E :=
          Submodule.finrank_lt hker_ne
        have hE : Module.finrank ℝ E = 3 := by simp [E]
        have := Submodule.finrank_mono hle_ker
        omega
      have hdim_not_le1 : ¬ Module.finrank ℝ (affineSpan ℝ G).direction ≤ 1 := by
        intro hle1
        rw [hG_hull] at hp'_G hle1
        obtain ⟨a, ha, b, hb, hp'_ab⟩ := mem_affineSpan_pair_of_finrank_le_one _ hp'_G hle1
        have has : a ∈ s := (Finset.mem_filter.mp ha).1
        have hbs : b ∈ s := (Finset.mem_filter.mp hb).1
        have hA_mem : affineSpan ℝ ({x₀, a, b} : Set E) ∈ 𝒜 :=
          Finset.mem_image.mpr ⟨(a, b), Finset.mem_product.mpr ⟨has, hbs⟩, rfl⟩
        apply hz'avoid _ hA_mem
        have hp'_in : p' ∈ affineSpan ℝ ({x₀, a, b} : Set E) := by
          apply affineSpan_mono (k := ℝ) (s₁ := {a, b}) (s₂ := {x₀, a, b})
          · intro y hy; simp only [mem_insert_iff, mem_singleton_iff] at hy ⊢; tauto
          · exact hp'_ab
        have hz'_eq : z' = t₁⁻¹ • (p' -ᵥ x₀) +ᵥ x₀ := by
          simp only [p', vsub_eq_sub, vadd_eq_add]
          have : (1 - t₁) • x₀ + t₁ • z' - x₀ = t₁ • (z' - x₀) := by module
          rw [this, inv_smul_smul₀ ht₁_pos.ne']
          abel
        rw [hz'_eq]
        exact AffineSubspace.vadd_mem_of_mem_direction
          (Submodule.smul_mem _ t₁⁻¹ (AffineSubspace.vsub_mem_direction hp'_in
            (subset_affineSpan ℝ _ (by simp))))
          (subset_affineSpan ℝ _ (by simp))
      have hG_dim : Module.finrank ℝ (affineSpan ℝ G).direction = 2 := by omega
      have hG_face : G ∈ OMA.S_mo_421549.faces P 2 :=
        ⟨⟨p', hp'_G⟩, hG_dim, Lc.toLinearMap, Lc p', hLne, hL_le, rfl⟩
      obtain ⟨huG, hPG, hGeq⟩ := facetNormal_spec hG_face
      have hGz' : facetHeight P G < ⟪facetNormal P G, z'⟫ := by
        have hGx₀ : ⟪facetNormal P G, x₀⟫ < facetHeight P G :=
          inner_lt_of_mem_interior hx₀ huG hPG
        have hGp' : ⟪facetNormal P G, p'⟫ = facetHeight P G := by
          rw [hGeq] at hp'_G; exact hp'_G.2
        have hcomb : ⟪facetNormal P G, p'⟫ =
            (1 - t₁) * ⟪facetNormal P G, x₀⟫ + t₁ * ⟪facetNormal P G, z'⟫ := by
          simp only [p', inner_add_right, inner_smul_right]
        nlinarith
      exact ⟨z', hz'ball, G, hG_face, hGz'⟩
    -- Pigeonhole over the finite set `faces P 2`
    choose z' hz'ball Fseq hFseq hFsep using hstep
    have hfin : (OMA.S_mo_421549.faces P 2).Finite := faces_finite ⟨⟨x₀, hx₀⟩, s, rfl⟩ 2
    have := hfin.to_subtype
    obtain ⟨⟨F, hF⟩, hinf⟩ := Finite.exists_infinite_fiber
      (f := fun n : ℕ => (⟨Fseq n, hFseq n⟩ : OMA.S_mo_421549.faces P 2))
    refine ⟨F, hF, ?_⟩
    -- Along the infinite fiber, z' n → z and ⟪u_F, z' n⟫ > h_F, so ⟪u_F, z⟫ ≥ h_F
    have hFz : facetHeight P F ≤ ⟪facetNormal P F, z⟫ := by
      by_contra hlt
      push Not at hlt
      let gap : ℝ := facetHeight P F - ⟪facetNormal P F, z⟫
      have hgap : 0 < gap := sub_pos.mpr hlt
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / gap)
      have hne_inf : ({n : ℕ | Fseq n = F} \ Set.Iio N).Nonempty := by
        by_contra hemp
        rw [not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hemp
        have hfin_fib : {n : ℕ | Fseq n = F}.Finite :=
          (Set.finite_Iio N).subset hemp
        have hsub_eq : ((fun n : ℕ => (⟨Fseq n, hFseq n⟩ : OMA.S_mo_421549.faces P 2)) ⁻¹' {⟨F, hF⟩}) =
            {n : ℕ | Fseq n = F} := by
          ext n; simp [Subtype.ext_iff]
        rw [hsub_eq] at hinf
        exact (Set.infinite_coe_iff.mp hinf) hfin_fib
      obtain ⟨n, hnF, hnN⟩ := hne_inf
      simp only [mem_Iio, not_lt] at hnN
      have hsep_n : facetHeight P F < ⟪facetNormal P F, z' n⟫ := by
        have := hFsep n; rw [hnF] at this; exact this
      have hdist : ‖z' n - z‖ < 1 / ((n : ℝ) + 1) := by
        have := Metric.mem_ball.mp (hz'ball n)
        rw [dist_eq_norm] at this
        exact lt_of_lt_of_le this (min_le_right _ _)
      have hcs : |⟪facetNormal P F, z' n - z⟫| ≤ ‖z' n - z‖ := by
        have := abs_real_inner_le_norm (facetNormal P F) (z' n - z)
        rwa [(facetNormal_spec hF).1, one_mul] at this
      have h1 : 1 / ((n : ℝ) + 1) < gap := by
        have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        rw [div_lt_iff₀ hn_pos]
        have : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hnN
        have : 1 / gap < (n : ℝ) + 1 := by linarith
        rwa [div_lt_iff₀ hgap, mul_comm] at this
      have : ⟪facetNormal P F, z' n⟫ - ⟪facetNormal P F, z⟫ < gap := by
        rw [← inner_sub_right]
        exact lt_of_le_of_lt (le_trans (le_abs_self _) hcs) (lt_trans hdist h1)
      linarith [show gap = facetHeight P F - ⟪facetNormal P F, z⟫ from rfl]
    obtain ⟨huF, hPF, _⟩ := facetNormal_spec hF
    have hFx₀ : ⟪facetNormal P F, x₀⟫ < facetHeight P F :=
      inner_lt_of_mem_interior hx₀ huF hPF
    have hz_inner : ⟪facetNormal P F, z⟫ =
        (1 - δ) * ⟪facetNormal P F, x⟫ + δ * ⟪facetNormal P F, x₀⟫ := by
      simp only [z, inner_add_right, inner_smul_right]
    nlinarith
  -- Conclude both equalities!
  refine ⟨?_, ?_⟩
  · apply Subset.antisymm hP_sub
    intro x hx
    by_contra hxP
    obtain ⟨F, hF, hlt⟩ := hsep_not_mem x hxP
    have hle : ⟪facetNormal P F, x⟫ ≤ facetHeight P F := by
      simp only [mem_iInter, mem_ofPred_eq] at hx
      exact hx F hF
    linarith
  · apply Subset.antisymm
    · intro p hp
      rw [hclosed.frontier_eq] at hp
      rcases hp with ⟨hpP, hp_not_int⟩
      have hstep : ∀ n : ℕ, ∃ F ∈ OMA.S_mo_421549.faces P 2,
          facetHeight P F < ⟪facetNormal P F, p + (1 / ((n : ℝ) + 1)) • (p - x₀)⟫ := by
        intro n
        have hout : p + (1 / ((n : ℝ) + 1)) • (p - x₀) ∉ P := by
          intro hin
          apply hp_not_int
          -- p is a strict convex combination of x₀ ∈ interior P and q = p + t • (p - x₀) ∈ P
          let t : ℝ := 1 / ((n : ℝ) + 1)
          have ht : 0 < t := by positivity
          have h1t : 0 < 1 + t := by linarith
          obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x₀ hx₀
          have hball_p : Metric.ball p ((t / (1 + t)) * r) ⊆ P := by
            intro y hy
            let x' : E := x₀ + ((1 + t) / t) • (y - p)
            have hx'_mem : x' ∈ P := by
              apply interior_subset
              apply hball
              rw [Metric.mem_ball, dist_eq_norm]
              have hdiff : x' - x₀ = ((1 + t) / t) • (y - p) := by simp [x']
              rw [hdiff, norm_smul, Real.norm_of_nonneg (by positivity)]
              have hy' : ‖y - p‖ < (t / (1 + t)) * r := by
                simpa [Metric.mem_ball, dist_eq_norm] using hy
              calc (1 + t) / t * ‖y - p‖ < (1 + t) / t * ((t / (1 + t)) * r) :=
                    mul_lt_mul_of_pos_left hy' (by positivity)
                _ = r := by field_simp [ht.ne', h1t.ne']
            have hy_eq : y = (t / (1 + t)) • x' + (1 / (1 + t)) • (p + t • (p - x₀)) := by
              simp only [x', smul_add, smul_smul, smul_sub]
              have hc1 : t / (1 + t) * ((1 + t) / t) = 1 := by field_simp [ht.ne', h1t.ne']
              have hc2 : 1 / (1 + t) + 1 / (1 + t) * t = 1 := by field_simp [h1t.ne']
              have hc3 : t / (1 + t) - 1 / (1 + t) * t = 0 := by field_simp [h1t.ne']; ring
              rw [hc1, one_smul, one_smul]
              symm
              calc (t / (1 + t)) • x₀ + (y - p) +
                    ((1 / (1 + t)) • p + ((1 / (1 + t) * t) • p - (1 / (1 + t) * t) • x₀))
                  = (t / (1 + t) - 1 / (1 + t) * t) • x₀ +
                    (1 / (1 + t) + 1 / (1 + t) * t - 1) • p + y := by module
                _ = y := by rw [hc3, hc2, sub_self, zero_smul, zero_smul, zero_add, zero_add]
            rw [hy_eq]
            exact hconv hx'_mem hin (by positivity) (by positivity)
              (by field_simp [h1t.ne']; ring)
          exact interior_maximal hball_p Metric.isOpen_ball
            (Metric.mem_ball_self (by positivity))
        exact hsep_not_mem _ hout
      choose Fseq hFseq hFsep using hstep
      have hfin : (OMA.S_mo_421549.faces P 2).Finite := faces_finite ⟨⟨x₀, hx₀⟩, s, rfl⟩ 2
      have := hfin.to_subtype
      obtain ⟨⟨F, hF⟩, hinf⟩ := Finite.exists_infinite_fiber
        (f := fun n : ℕ => (⟨Fseq n, hFseq n⟩ : OMA.S_mo_421549.faces P 2))
      refine mem_biUnion hF ?_
      obtain ⟨_, hPF, hFeq⟩ := facetNormal_spec hF
      rw [hFeq]
      refine ⟨hpP, le_antisymm (hPF p hpP) ?_⟩
      by_contra hlt
      push Not at hlt
      let gap : ℝ := facetHeight P F - ⟪facetNormal P F, p⟫
      have hgap : 0 < gap := sub_pos.mpr hlt
      let C : ℝ := |⟪facetNormal P F, p - x₀⟫| + 1
      have hC : 0 < C := by positivity
      obtain ⟨N, hN⟩ := exists_nat_gt (C / gap)
      have hne_inf : ({n : ℕ | Fseq n = F} \ Set.Iio N).Nonempty := by
        by_contra hemp
        rw [not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hemp
        have hfin_fib : {n : ℕ | Fseq n = F}.Finite := (Set.finite_Iio N).subset hemp
        have hsub_eq : ((fun n : ℕ => (⟨Fseq n, hFseq n⟩ : OMA.S_mo_421549.faces P 2)) ⁻¹' {⟨F, hF⟩}) =
            {n : ℕ | Fseq n = F} := by ext n; simp [Subtype.ext_iff]
        rw [hsub_eq] at hinf
        exact (Set.infinite_coe_iff.mp hinf) hfin_fib
      obtain ⟨n, hnF, hnN⟩ := hne_inf
      simp only [mem_Iio, not_lt] at hnN
      have hsep_n : facetHeight P F < ⟪facetNormal P F, p + (1 / ((n : ℝ) + 1)) • (p - x₀)⟫ := by
        have := hFsep n; rw [hnF] at this; exact this
      rw [inner_add_right, inner_smul_right] at hsep_n
      have hsmall : (1 / ((n : ℝ) + 1)) * ⟪facetNormal P F, p - x₀⟫ < gap := by
        have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        have hle1 : (1 / ((n : ℝ) + 1)) * ⟪facetNormal P F, p - x₀⟫ ≤
            (1 / ((n : ℝ) + 1)) * C := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          linarith [le_abs_self ⟪facetNormal P F, p - x₀⟫]
        have hlt2 : (1 / ((n : ℝ) + 1)) * C < gap := by
          rw [one_div, inv_mul_eq_div, div_lt_iff₀ hn_pos]
          have : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hnN
          have : C / gap < (n : ℝ) + 1 := by linarith
          rwa [div_lt_iff₀ hgap, mul_comm] at this
        exact lt_of_le_of_lt hle1 hlt2
      linarith [show gap = facetHeight P F - ⟪facetNormal P F, p⟫ from rfl]
    · intro p hp
      simp only [mem_iUnion] at hp
      rcases hp with ⟨F, hF, hpF⟩
      obtain ⟨huF, hPF, hFeq⟩ := facetNormal_spec hF
      rw [hFeq] at hpF
      rw [hclosed.frontier_eq]
      refine ⟨hpF.1, fun hpint => ?_⟩
      have := inner_lt_of_mem_interior hpint huF hPF
      linarith [hpF.2]

/-! ### Part 2B: Facet intersections, area/volume formulas, edge count, and H-to-V representation -/

/-- Any two distinct 2D facets of a polyhedron intersect in a set of affine dimension `≤ 1`. -/
lemma facet_inter_finrank_le_one {P F₁ F₂ : Set E} (hP : OMA.S_mo_421549.polyhedron P)
    (hF₁ : F₁ ∈ OMA.S_mo_421549.faces P 2) (hF₂ : F₂ ∈ OMA.S_mo_421549.faces P 2)
    (hne : F₁ ≠ F₂) :
    Module.finrank ℝ (affineSpan ℝ (F₁ ∩ F₂)).direction ≤ 1 := by
  obtain ⟨hu₁, hP₁, hF₁eq⟩ := facetNormal_spec hF₁
  obtain ⟨hu₂, hP₂, hF₂eq⟩ := facetNormal_spec hF₂
  set u₁ := facetNormal P F₁
  set u₂ := facetNormal P F₂
  set h₁ := facetHeight P F₁
  set h₂ := facetHeight P F₂
  have hu_ne : u₁ ≠ u₂ := fun h => hne (facetNormal_injOn hF₁ hF₂ h)
  rcases hP with ⟨⟨x₀, hx₀⟩, _⟩
  by_cases hopp : u₁ = -u₂
  · -- Opposite normals: F₁ ∩ F₂ = ∅
    have hemp : F₁ ∩ F₂ = ∅ := by
      ext x
      simp only [mem_inter_iff, mem_empty_iff_false, iff_false]
      rintro ⟨hx1, hx2⟩
      rw [hF₁eq] at hx1; rw [hF₂eq] at hx2
      have h1lt := inner_lt_of_mem_interior hx₀ hu₁ hP₁
      have h2lt := inner_lt_of_mem_interior hx₀ hu₂ hP₂
      have hx1' : ⟪u₁, x⟫ = h₁ := hx1.2
      have hx2' : ⟪u₂, x⟫ = h₂ := hx2.2
      rw [hopp, inner_neg_left] at hx1' h1lt
      linarith
    rw [hemp, direction_affineSpan, vectorSpan_def, Set.vsub_empty, Submodule.span_empty, finrank_bot]
    exact zero_le_one
  · -- Linearly independent unit normals: orthogonal complement of span {u₁, u₂} has finrank 1
    have hdir_le : (affineSpan ℝ (F₁ ∩ F₂)).direction ≤
        (Submodule.span ℝ ({u₁, u₂} : Set E))ᗮ := by
      rw [direction_affineSpan, vectorSpan_def, Submodule.span_le]
      rintro v ⟨x, hx, y, hy, rfl⟩
      dsimp only
      rw [vsub_eq_sub, SetLike.mem_coe, Submodule.mem_orthogonal]
      intro w hw
      refine Submodule.span_induction ?_ (by simp)
        (fun _ _ _ _ ha hb => by rw [inner_add_left, ha, hb, add_zero])
        (fun r _ _ ha => by rw [inner_smul_left, ha, mul_zero]) hw
      intro z hz
      simp only [mem_insert_iff, mem_singleton_iff] at hz
      rcases hz with rfl | rfl
      · rw [inner_sub_right]
        have hx1 := hx.1; have hy1 := hy.1
        rw [hF₁eq] at hx1 hy1
        rw [hx1.2, hy1.2, sub_self]
      · rw [inner_sub_right]
        have hx2 := hx.2; have hy2 := hy.2
        rw [hF₂eq] at hx2 hy2
        rw [hx2.2, hy2.2, sub_self]
    have hlin : LinearIndependent ℝ ![u₁, u₂] := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      rw [Fin.sum_univ_two] at hg
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hg
      have h0 : g 0 = 0 := by
        by_contra h0
        have hu1eq : u₁ = (-(g 1 / g 0)) • u₂ := by
          have : g 0 • u₁ = -(g 1) • u₂ := by
            rw [neg_smul]; exact eq_neg_of_add_eq_zero_left hg
          calc u₁ = (g 0)⁻¹ • (g 0 • u₁) := (inv_smul_smul₀ h0 u₁).symm
            _ = (g 0)⁻¹ • (-(g 1) • u₂) := by rw [this]
            _ = (-(g 1 / g 0)) • u₂ := by rw [smul_smul]; congr 1; ring
        have habs : |-(g 1 / g 0)| = 1 := by
          have := congrArg norm hu1eq
          rw [hu₁, norm_smul, hu₂, mul_one, Real.norm_eq_abs] at this
          exact this.symm
        rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp habs with h1 | h1
        · rw [h1, one_smul] at hu1eq; exact hu_ne hu1eq
        · rw [h1, neg_one_smul] at hu1eq; exact hopp hu1eq
      have h1 : g 1 = 0 := by
        rw [h0, zero_smul, zero_add] at hg
        rcases smul_eq_zero.mp hg with h | h
        · exact h
        · exfalso; simp [h] at hu₂
      intro i; fin_cases i <;> assumption
    have hspan_eq : Submodule.span ℝ ({u₁, u₂} : Set E) = Submodule.span ℝ (range ![u₁, u₂]) := by
      congr 1; ext z; simp [or_comm]
    have hdim2 : Module.finrank ℝ (Submodule.span ℝ ({u₁, u₂} : Set E)) = 2 := by
      rw [hspan_eq, finrank_span_eq_card hlin]
      simp
    have hadd := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ ({u₁, u₂} : Set E))
    have hE : Module.finrank ℝ E = 3 := by simp [E]
    have hle := Submodule.finrank_mono hdir_le
    omega

/-- Any 2D facet is compact (hence measurable) and has positive finite 2D Hausdorff measure. -/
lemma facet_isCompact {P F : Set E} (hP : OMA.S_mo_421549.polyhedron P)
    (hF : F ∈ OMA.S_mo_421549.faces P 2) : IsCompact F := by
  obtain ⟨_, _, hFeq⟩ := facetNormal_spec hF
  rw [hFeq]
  exact (polyhedron_isCompact hP).inter_right
    (isClosed_eq (continuous_const.inner continuous_id) continuous_const)

lemma facet_hausdorff2_ne_top {P F : Set E} (hP : OMA.S_mo_421549.polyhedron P)
    (hF : F ∈ OMA.S_mo_421549.faces P 2) : μH[(2 : ℝ)] F ≠ ⊤ := by
  obtain ⟨hu, _, hFeq⟩ := facetNormal_spec hF
  obtain ⟨b, hb⟩ := exists_orthonormalBasis_first (facetNormal P F) hu
  let A : Set E2 := planeMap b (facetHeight P F) ⁻¹' F
  have hF_im : planeMap b (facetHeight P F) '' A = F := by
    apply image_preimage_eq_iff.mpr
    rw [planeMap_range, hb]
    intro x hx
    have hx' := hx; rw [hFeq] at hx'
    exact hx'.2
  have hA_comp : IsCompact A :=
    (planeMap_isometry b (facetHeight P F)).isClosedEmbedding.isCompact_preimage
      (facet_isCompact hP hF)
  rw [← hF_im, hausdorff2_planeMap_image]
  exact ENNReal.mul_ne_top ENNReal.coe_ne_top hA_comp.measure_lt_top.ne

lemma facet_hausdorff2_pos {P F : Set E} (hP : OMA.S_mo_421549.polyhedron P)
    (hF : F ∈ OMA.S_mo_421549.faces P 2) : 0 < μH[(2 : ℝ)] F := by
  obtain ⟨hu, _, hFeq⟩ := facetNormal_spec hF
  obtain ⟨b, hb⟩ := exists_orthonormalBasis_first (facetNormal P F) hu
  let A : Set E2 := planeMap b (facetHeight P F) ⁻¹' F
  have hF_im : planeMap b (facetHeight P F) '' A = F := by
    apply image_preimage_eq_iff.mpr
    rw [planeMap_range, hb]
    intro x hx
    have hx' := hx; rw [hFeq] at hx'
    exact hx'.2
  rw [← hF_im, hausdorff2_planeMap_image]
  have hc2 : (0 : ℝ≥0∞) < (c2 : ℝ≥0∞) := by
    exact_mod_cast c2_pos
  apply ENNReal.mul_pos hc2.ne'
  have hA_conv : Convex ℝ A := by
    have hF_conv : Convex ℝ F := by
      rw [hFeq]
      intro x hx y hy a c ha hc hac
      refine ⟨(polyhedron_convex hP) hx.1 hy.1 ha hc hac, ?_⟩
      rw [inner_add_right, inner_smul_right, inner_smul_right, hx.2, hy.2, ← add_mul, hac, one_mul]
    intro w₁ hw₁ w₂ hw₂ a c ha hc hac
    change planeMap b (facetHeight P F) (a • w₁ + c • w₂) ∈ F
    have hlin : planeMap b (facetHeight P F) (a • w₁ + c • w₂) =
        a • planeMap b (facetHeight P F) w₁ + c • planeMap b (facetHeight P F) w₂ := by
      simp only [planeMap, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, smul_add, smul_smul]
      have h1 : facetHeight P F • b 0 = (a * facetHeight P F) • b 0 + (c * facetHeight P F) • b 0 := by
        rw [← add_smul, ← add_mul, hac, one_mul]
      rw [h1]; module
    rw [hlin]
    exact hF_conv hw₁ hw₂ ha hc hac
  have hA_ne : A.Nonempty := by
    rcases hF.1 with ⟨p, hp⟩
    rw [← hF_im] at hp
    rcases hp with ⟨w, hw, _⟩
    exact ⟨w, hw⟩
  have hdir_top : (affineSpan ℝ A).direction = ⊤ := by
    have hF_dim : Module.finrank ℝ (affineSpan ℝ F).direction = 2 := hF.2.1
    apply Submodule.eq_top_of_finrank_eq
    have hE2 : Module.finrank ℝ E2 = 2 := by simp [E2]
    rw [hE2]
    let L : E2 →ₗ[ℝ] E :=
      { toFun := fun w => w 0 • b 1 + w 1 • b 2
        map_add' := fun w₁ w₂ => by simp [add_smul]; abel
        map_smul' := fun r w => by simp [smul_add, smul_smul] }
    have hL_inj : Function.Injective L := by
      intro w₁ w₂ h
      have h' : w₁ 0 • b 1 + w₁ 1 • b 2 = w₂ 0 • b 1 + w₂ 1 • b 2 := h
      have h0 : planeMap b (facetHeight P F) w₁ = planeMap b (facetHeight P F) w₂ := by
        simp only [planeMap, add_assoc]
        exact congrArg (facetHeight P F • b 0 + ·) h'
      exact (planeMap_isometry b (facetHeight P F)).injective h0
    have hdir_map : (affineSpan ℝ A).direction.map L = (affineSpan ℝ F).direction := by
      rw [direction_affineSpan, direction_affineSpan, vectorSpan_def, vectorSpan_def,
        Submodule.map_span]
      congr 1
      ext v
      simp only [mem_image, Set.mem_vsub, vsub_eq_sub]
      constructor
      · rintro ⟨_, ⟨w₁, hw₁, w₂, hw₂, rfl⟩, rfl⟩
        refine ⟨planeMap b (facetHeight P F) w₁, hw₁, planeMap b (facetHeight P F) w₂, hw₂, ?_⟩
        change planeMap b (facetHeight P F) w₁ - planeMap b (facetHeight P F) w₂ =
          (w₁ 0 - w₂ 0) • b 1 + (w₁ 1 - w₂ 1) • b 2
        simp only [planeMap]; module
      · rintro ⟨x, hx, y, hy, rfl⟩
        rw [← hF_im] at hx hy
        rcases hx with ⟨w₁, hw₁, rfl⟩
        rcases hy with ⟨w₂, hw₂, rfl⟩
        refine ⟨w₁ - w₂, ⟨w₁, hw₁, w₂, hw₂, rfl⟩, ?_⟩
        change (w₁ 0 - w₂ 0) • b 1 + (w₁ 1 - w₂ 1) • b 2 =
          planeMap b (facetHeight P F) w₁ - planeMap b (facetHeight P F) w₂
        simp only [planeMap]; module
    have hrange : (affineSpan ℝ A).direction.map L =
        LinearMap.range (L.comp (affineSpan ℝ A).direction.subtype) := by
      ext x; simp
    have hfin : Module.finrank ℝ ((affineSpan ℝ A).direction.map L) =
        Module.finrank ℝ (affineSpan ℝ A).direction := by
      rw [hrange]
      exact LinearMap.finrank_range_of_inj (hL_inj.comp Subtype.val_injective)
    rw [hdir_map, hF_dim] at hfin
    exact hfin.symm
  obtain ⟨a₀, ha₀⟩ := hA_ne
  have hex1 : ∃ a₁ ∈ A, a₁ ≠ a₀ := by
    by_contra hall
    push Not at hall
    have hsub : A ⊆ {a₀} := fun w hw => mem_singleton_iff.mpr (hall w hw)
    have hbot : (affineSpan ℝ A).direction = ⊥ := by
      rw [direction_affineSpan, vectorSpan_def, Submodule.span_eq_bot]
      rintro v ⟨x, hx, y, hy, rfl⟩
      dsimp only
      rw [mem_singleton_iff.mp (hsub hx), mem_singleton_iff.mp (hsub hy), vsub_self]
    rw [hdir_top] at hbot
    have : Module.finrank ℝ (⊤ : Submodule ℝ E2) = 0 := by rw [hbot]; simp
    simp [E2] at this
  obtain ⟨a₁, ha₁, ha₁ne⟩ := hex1
  have hex2 : ∃ a₂ ∈ A, a₂ - a₀ ∉ Submodule.span ℝ ({a₁ - a₀} : Set E2) := by
    by_contra hall
    push Not at hall
    have hle : (affineSpan ℝ A).direction ≤ Submodule.span ℝ ({a₁ - a₀} : Set E2) := by
      rw [direction_affineSpan, vectorSpan_def, Submodule.span_le]
      rintro v ⟨x, hx, y, hy, rfl⟩
      dsimp only
      have : x -ᵥ y = (x - a₀) - (y - a₀) := by simp [vsub_eq_sub]
      rw [this]
      exact Submodule.sub_mem _ (hall x hx) (hall y hy)
    rw [hdir_top] at hle
    have h2 : Module.finrank ℝ E2 ≤ 1 := by
      calc Module.finrank ℝ E2 = Module.finrank ℝ (⊤ : Submodule ℝ E2) := by simp
        _ ≤ Module.finrank ℝ (Submodule.span ℝ ({a₁ - a₀} : Set E2)) := Submodule.finrank_mono hle
        _ = 1 := finrank_span_singleton (sub_ne_zero.mpr ha₁ne)
    simp [E2] at h2
  obtain ⟨a₂, ha₂, ha₂not⟩ := hex2
  let T : E2 →ₗ[ℝ] E2 :=
    { toFun := fun p => p 0 • (a₁ - a₀) + p 1 • (a₂ - a₀)
      map_add' := fun p q => by simp [add_smul]; abel
      map_smul' := fun r p => by simp [smul_add, smul_smul] }
  have hT_inj : Function.Injective T := by
    rw [injective_iff_map_eq_zero]
    intro p hp
    have hp' : p 0 • (a₁ - a₀) + p 1 • (a₂ - a₀) = 0 := hp
    have h1 : p 1 = 0 := by
      by_contra h1ne
      apply ha₂not
      have : a₂ - a₀ = (-(p 0 / p 1)) • (a₁ - a₀) := by
        have h' : p 1 • (a₂ - a₀) = -(p 0 • (a₁ - a₀)) := eq_neg_of_add_eq_zero_right hp'
        calc a₂ - a₀ = (p 1)⁻¹ • (p 1 • (a₂ - a₀)) := (inv_smul_smul₀ h1ne _).symm
          _ = (p 1)⁻¹ • (-(p 0 • (a₁ - a₀))) := by rw [h']
          _ = (-(p 0 / p 1)) • (a₁ - a₀) := by rw [smul_neg, smul_smul, neg_smul]; congr 1; ring
      rw [this]
      exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
    have h0 : p 0 = 0 := by
      rw [h1, zero_smul, add_zero] at hp'
      rcases smul_eq_zero.mp hp' with h | h
      · exact h
      · exact absurd h (sub_ne_zero.mpr ha₁ne)
    ext i; fin_cases i <;> assumption
  let Te : E2 ≃ₗ[ℝ] E2 := LinearEquiv.ofInjectiveEndo T hT_inj
  let U : Set E2 := {p : E2 | 0 < p 0 ∧ 0 < p 1 ∧ p 0 + p 1 < 1}
  have hU_open : IsOpen U := by
    have h1 : IsOpen {p : E2 | (0 : ℝ) < p 0} := isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 0)
    have h2 : IsOpen {p : E2 | (0 : ℝ) < p 1} := isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 1)
    have h3 : IsOpen {p : E2 | p 0 + p 1 < (1 : ℝ)} :=
      isOpen_lt ((PiLp.continuous_apply 2 _ 0).add (PiLp.continuous_apply 2 _ 1)) continuous_const
    have hUeq : U = ({p : E2 | (0 : ℝ) < p 0} ∩ {p : E2 | (0 : ℝ) < p 1}) ∩
        {p : E2 | p 0 + p 1 < (1 : ℝ)} := by ext p; simp [U, and_assoc]
    rw [hUeq]; exact (h1.inter h2).inter h3
  have hU_ne : U.Nonempty := ⟨WithLp.toLp 2 ![1 / 4, 1 / 4], by norm_num [U]⟩
  have hsub_A : (fun p : E2 => a₀ + Te p) '' U ⊆ A := by
    rintro _ ⟨p, ⟨hp0, hp1, hp01⟩, rfl⟩
    have heq : a₀ + Te p = (1 - p 0 - p 1) • a₀ + p 0 • a₁ + p 1 • a₂ := by
      change a₀ + (p 0 • (a₁ - a₀) + p 1 • (a₂ - a₀)) = _
      module
    dsimp only
    rw [heq]
    have h12 : (p 0 / (p 0 + p 1)) • a₁ + (p 1 / (p 0 + p 1)) • a₂ ∈ A :=
      hA_conv ha₁ ha₂ (by positivity) (by positivity) (by field_simp [show p 0 + p 1 ≠ 0 by linarith])
    have hcomb : (1 - p 0 - p 1) • a₀ + p 0 • a₁ + p 1 • a₂ =
        (1 - (p 0 + p 1)) • a₀ + (p 0 + p 1) • ((p 0 / (p 0 + p 1)) • a₁ + (p 1 / (p 0 + p 1)) • a₂) := by
      rw [smul_add, smul_smul, smul_smul]
      have hne : p 0 + p 1 ≠ 0 := by linarith
      rw [mul_div_cancel₀ _ hne, mul_div_cancel₀ _ hne]
      module
    rw [hcomb]
    exact hA_conv ha₀ h12 (by linarith) (by linarith) (by ring)
  have him_open : IsOpen ((fun p : E2 => a₀ + Te p) '' U) := by
    have : (fun p : E2 => a₀ + Te p) '' U =
        (Homeomorph.addLeft a₀) '' (Te.toContinuousLinearEquiv.toHomeomorph '' U) := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩; exact ⟨Te x, ⟨x, hx, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x, hx, rfl⟩
    rw [this]
    exact (Homeomorph.addLeft a₀).isOpenMap _
      (Te.toContinuousLinearEquiv.toHomeomorph.isOpenMap _ hU_open)
  have hpos_open : 0 < volume ((fun p : E2 => a₀ + Te p) '' U) :=
    him_open.measure_pos volume (hU_ne.image _)
  exact (lt_of_lt_of_le hpos_open (measure_mono hsub_A)).ne'

/-- The surface area `area P` equals the sum of `μH[2] F` over all 2D facets `F` of `P`. -/
lemma area_eq_sum_facets {P : Set E} (hP : OMA.S_mo_421549.polyhedron P) :
    OMA.S_mo_421549.area P = ∑ F ∈ (faces_finite hP 2).toFinset, μH[(2 : ℝ)] F := by
  unfold OMA.S_mo_421549.area
  have hfr := (polyhedron_H_rep hP).2
  set S := (faces_finite hP 2).toFinset
  have hfr' : frontier P = ⋃ F ∈ S, F := by
    rw [hfr]; ext x; simp [S]
  rw [hfr']
  -- Almost-disjoint finite union of measurable sets
  have hmeas : ∀ F ∈ S, MeasurableSet F := fun F hF =>
    (facet_isCompact hP ((Set.Finite.mem_toFinset _).mp hF)).isClosed.measurableSet
  have hdisj : PairwiseDisjoint (S : Set (Set E)) (fun F => F) → True := fun _ => trivial
  -- Prove by induction on Finset T ⊆ S
  suffices ∀ T : Finset (Set E), T ⊆ S → μH[(2 : ℝ)] (⋃ F ∈ T, F) = ∑ F ∈ T, μH[(2 : ℝ)] F by
    exact this S Subset.rfl
  intro T
  classical
  induction T using Finset.induction_on with
  | empty => intro _; simp
  | @insert F T hFT ih =>
    intro hsub
    have hFS : F ∈ S := hsub (Finset.mem_insert_self F T)
    have hTS : T ⊆ S := Subset.trans (Finset.subset_insert F T) hsub
    rw [Finset.set_biUnion_insert, Finset.sum_insert hFT, ← ih hTS]
    have hnull : μH[(2 : ℝ)] (F ∩ ⋃ G ∈ T, G) = 0 := by
      rw [inter_iUnion₂]
      have hTcount : (T : Set (Set E)).Countable := T.countable_toSet
      have hbi : (⋃ G ∈ T, F ∩ G) = ⋃ G ∈ (T : Set (Set E)), F ∩ G := rfl
      rw [hbi, measure_biUnion_null_iff hTcount]
      intro G hGT
      have hGS : G ∈ S := hTS hGT
      have hFG : F ≠ G := fun heq => hFT (heq ▸ hGT)
      exact hausdorff2_eq_zero_of_finrank_le_one
        (facet_inter_finrank_le_one hP ((Set.Finite.mem_toFinset _).mp hFS)
          ((Set.Finite.mem_toFinset _).mp hGS) hFG)
    have hUmeas : MeasurableSet (⋃ G ∈ T, G) :=
      Finset.measurableSet_biUnion T (fun G hG => hmeas G (hTS hG))
    have := measure_union_add_inter (μ := μH[(2 : ℝ)]) F hUmeas
    rw [hnull, add_zero] at this
    exact this

lemma area_pos_and_ne_top {P : Set E} (hP : OMA.S_mo_421549.polyhedron P) :
    0 < OMA.S_mo_421549.area P ∧ OMA.S_mo_421549.area P ≠ ⊤ := by
  rw [area_eq_sum_facets hP]
  set S := (faces_finite hP 2).toFinset
  have hS_ne : S.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hfr := (polyhedron_H_rep hP).2
    have hfr0 : frontier P = ∅ := by
      rw [hfr]; ext x; simp only [mem_iUnion, mem_empty_iff_false, iff_false]
      rintro ⟨F, hF, _⟩
      have : F ∈ S := (Set.Finite.mem_toFinset _).mpr hF
      rw [hemp] at this; exact Finset.notMem_empty F this
    -- A nonempty compact set in E with empty frontier cannot exist since E is connected and P ≠ univ!
    rcases hP.1 with ⟨x₀, hx₀⟩
    have hopen : IsOpen P := by
      rw [← interior_eq_iff_isOpen]
      have hcl := (polyhedron_isClosed hP).frontier_eq
      rw [hfr0] at hcl
      exact Subset.antisymm interior_subset (Set.sdiff_eq_empty.mp hcl.symm)
    have hclopen : IsClopen P := ⟨polyhedron_isClosed hP, hopen⟩
    have huniv : P = univ := hclopen.eq_univ ⟨x₀, interior_subset hx₀⟩
    have hbd := (polyhedron_isCompact hP).isBounded
    rw [huniv] at hbd
    obtain ⟨R, hR⟩ := hbd.subset_closedBall (0 : E)
    have hmem : (|R| + 1) • (EuclideanSpace.basisFun (Fin 3) ℝ 0) ∈ Metric.closedBall (0 : E) R :=
      hR (mem_univ _)
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity),
      (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal.1 0, mul_one] at hmem
    linarith [le_abs_self R]
  refine ⟨?_, ?_⟩
  · obtain ⟨F, hF⟩ := hS_ne
    exact lt_of_lt_of_le (facet_hausdorff2_pos hP ((Set.Finite.mem_toFinset _).mp hF))
      (Finset.single_le_sum (f := fun G => μH[(2 : ℝ)] G) (fun _ _ => bot_le) hF)
  · exact ENNReal.sum_ne_top.mpr fun F hF =>
      facet_hausdorff2_ne_top hP ((Set.Finite.mem_toFinset _).mp hF)

lemma volume_pos_and_ne_top {P : Set E} (hP : OMA.S_mo_421549.polyhedron P) :
    0 < volume P ∧ volume P ≠ ⊤ := by
  refine ⟨?_, (polyhedron_isCompact hP).measure_lt_top.ne⟩
  exact lt_of_lt_of_le (isOpen_interior.measure_pos volume hP.1) (measure_mono interior_subset)

/-- Volume of the radial cone over a facet `F` (with `0 < h_F`) in terms of `μH[2] F`. -/
lemma volume_facet_cone {P F : Set E} (hP : OMA.S_mo_421549.polyhedron P)
    (hF : F ∈ OMA.S_mo_421549.faces P 2) {a c : ℝ} (ha : 0 ≤ a) (hac : a ≤ c)
    (hh : 0 < facetHeight P F) :
    volume {x : E | ∃ t : ℝ, a < t ∧ t ≤ c ∧ ∃ y ∈ F, x = t • y} =
      ENNReal.ofReal (facetHeight P F * (c ^ 3 - a ^ 3) / 3) * (c2 : ℝ≥0∞)⁻¹ * μH[(2 : ℝ)] F := by
  obtain ⟨hu, _, hFeq⟩ := facetNormal_spec hF
  obtain ⟨b, hb⟩ := exists_orthonormalBasis_first (facetNormal P F) hu
  let A : Set E2 := planeMap b (facetHeight P F) ⁻¹' F
  have hF_im : planeMap b (facetHeight P F) '' A = F := by
    apply image_preimage_eq_iff.mpr
    rw [planeMap_range, hb]
    intro x hx
    have hx' := hx; rw [hFeq] at hx'
    exact hx'.2
  have hA_meas : MeasurableSet A :=
    ((facet_isCompact hP hF).isClosed.preimage (planeMap_isometry b (facetHeight P F)).continuous).measurableSet
  have hset_eq : {x : E | ∃ t : ℝ, a < t ∧ t ≤ c ∧ ∃ y ∈ F, x = t • y} =
      {x : E | ∃ t : ℝ, a < t ∧ t ≤ c ∧ ∃ w ∈ A, x = t • planeMap b (facetHeight P F) w} := by
    ext x; simp only [mem_ofPred_eq]
    constructor
    · rintro ⟨t, ht1, ht2, y, hy, rfl⟩
      rw [← hF_im] at hy; rcases hy with ⟨w, hw, rfl⟩
      exact ⟨t, ht1, ht2, w, hw, rfl⟩
    · rintro ⟨t, ht1, ht2, w, hw, rfl⟩
      exact ⟨t, ht1, ht2, planeMap b (facetHeight P F) w, hw, rfl⟩
  rw [hset_eq, volume_radial_cone b hh ha hac hA_meas, ← hF_im, hausdorff2_planeMap_image]
  have hc2_ne0 : (c2 : ℝ≥0∞) ≠ 0 := by exact_mod_cast c2_pos.ne'
  rw [mul_assoc, ← mul_assoc (c2 : ℝ≥0∞)⁻¹, ENNReal.inv_mul_cancel hc2_ne0 ENNReal.coe_ne_top, one_mul]

/-- Pyramid volume decomposition: if `0 ∈ interior P`, then `volume P = ∑_F (h_F / 3) * c2⁻¹ * μH[2] F`. -/
lemma volume_eq_sum_facets {P : Set E} (hP : OMA.S_mo_421549.polyhedron P)
    (h0 : (0 : E) ∈ interior P) :
    volume P = ∑ F ∈ (faces_finite hP 2).toFinset,
      ENNReal.ofReal (facetHeight P F / 3) * (c2 : ℝ≥0∞)⁻¹ * μH[(2 : ℝ)] F := by
  set S := (faces_finite hP 2).toFinset
  let cone (F : Set E) : Set E := {x : E | ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ ∃ y ∈ F, x = t • y}
  have hP_diff : P \ {0} = ⋃ F ∈ S, cone F := by
    ext x
    simp only [Set.mem_sdiff, mem_iUnion]
    constructor
    · rintro ⟨hxP, hx0⟩
      -- Ray t • x exits P at some finite t₁ ≥ 1, landing on frontier P = ⋃ F ∈ S, F
      have hbd := (polyhedron_isCompact hP).isBounded
      obtain ⟨M, hM⟩ := hbd.subset_closedBall (0 : E)
      let T : Set ℝ := {t : ℝ | 0 ≤ t ∧ t • x ∈ P}
      have hTne : T.Nonempty := ⟨1, zero_le_one, by simpa using hxP⟩
      have hTbd : BddAbove T := by
        refine ⟨(|M| + 1) / ‖x‖, fun t ht => ?_⟩
        have hmem := hM ht.2
        rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg ht.1] at hmem
        have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
        rw [le_div_iff₀ hxpos]
        linarith [le_abs_self M]
      have hTclosed : IsClosed T :=
        (isClosed_le continuous_const continuous_id).inter
          ((polyhedron_isClosed hP).preimage (continuous_id.smul continuous_const))
      let t₁ : ℝ := sSup T
      have ht₁_mem : t₁ ∈ T := hTclosed.csSup_mem hTne hTbd
      have ht₁_ge1 : 1 ≤ t₁ := le_csSup hTbd ⟨zero_le_one, by simpa using hxP⟩
      have ht₁_pos : 0 < t₁ := lt_of_lt_of_le one_pos ht₁_ge1
      have hfr_mem : t₁ • x ∈ frontier P := by
        rw [(polyhedron_isClosed hP).frontier_eq]
        refine ⟨ht₁_mem.2, fun hint => ?_⟩
        have hcont : Continuous (fun t : ℝ => t • x) := continuous_id.smul continuous_const
        have hev := hcont.continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds hint)
        obtain ⟨r, hr, hbr⟩ := Metric.mem_nhds_iff.mp hev
        have ht2 : t₁ + r / 2 ∈ T := ⟨by linarith, interior_subset (hbr (by
          rw [Metric.mem_ball, Real.dist_eq]
          simp [abs_of_pos (half_pos hr)]; linarith))⟩
        linarith [le_csSup hTbd ht2]
      rw [(polyhedron_H_rep hP).2] at hfr_mem
      simp only [mem_iUnion] at hfr_mem
      obtain ⟨F, hF, hyF⟩ := hfr_mem
      refine ⟨F, (Set.Finite.mem_toFinset _).mpr hF, t₁⁻¹, inv_pos.mpr ht₁_pos,
        inv_le_one_of_one_le₀ ht₁_ge1, t₁ • x, hyF, ?_⟩
      rw [inv_smul_smul₀ ht₁_pos.ne']
    · rintro ⟨F, hFS, t, ht0, ht1, y, hyF, rfl⟩
      have hF := (Set.Finite.mem_toFinset _).mp hFS
      obtain ⟨huF, hPF, hFeq⟩ := facetNormal_spec hF
      have hh_pos : 0 < facetHeight P F := by
        have := inner_lt_of_mem_interior h0 huF hPF
        simpa using this
      rw [hFeq] at hyF
      refine ⟨?_, ?_⟩
      · have : t • y = (1 - t) • (0 : E) + t • y := by simp
        rw [this]
        exact (polyhedron_convex hP) (interior_subset h0) hyF.1 (by linarith) ht0.le (by ring)
      · intro hzero
        have : ⟪facetNormal P F, t • y⟫ = 0 := by rw [hzero, inner_zero_right]
        rw [inner_smul_right, hyF.2] at this
        have : 0 < t * facetHeight P F := mul_pos ht0 hh_pos
        linarith
  have hvol0 : volume P = volume (P \ {0}) := by
    have h0sub : volume ({0} : Set E) = 0 := by simp
    have := measure_sdiff_null h0sub (s := P)
    exact this.symm
  rw [hvol0, hP_diff]
  -- Pairwise intersections of cones have volume 0
  have hcone_meas : ∀ F ∈ S, MeasurableSet (cone F) := by
    intro F hFS
    have hF := (Set.Finite.mem_toFinset _).mp hFS
    obtain ⟨hu, _, hFeq⟩ := facetNormal_spec hF
    obtain ⟨b, hb⟩ := exists_orthonormalBasis_first (facetNormal P F) hu
    have hh_pos : 0 < facetHeight P F := by
      simpa using inner_lt_of_mem_interior h0 hu (facetNormal_spec hF).2.1
    let A : Set E2 := planeMap b (facetHeight P F) ⁻¹' F
    have hF_im : planeMap b (facetHeight P F) '' A = F := by
      apply image_preimage_eq_iff.mpr
      rw [planeMap_range, hb]
      intro x hx
      have hx' := hx; rw [hFeq] at hx'
      exact hx'.2
    have hA_meas : MeasurableSet A :=
      ((facet_isCompact hP hF).isClosed.preimage (planeMap_isometry b (facetHeight P F)).continuous).measurableSet
    let T : Set (ℝ × E2) := {p | 0 < p.1 ∧ p.1 ≤ facetHeight P F ∧ (facetHeight P F / p.1) • p.2 ∈ A}
    have hST : frameMeasEquiv b ⁻¹' T = cone F := by
      ext x
      simp only [mem_preimage, T, cone, mem_ofPred_eq]
      constructor
      · rintro ⟨h1, h2, h3⟩
        set z := (frameMeasEquiv b x).1
        set w0 := (frameMeasEquiv b x).2
        refine ⟨z / facetHeight P F, div_pos h1 hh_pos, (div_le_one hh_pos).mpr h2,
          planeMap b (facetHeight P F) ((facetHeight P F / z) • w0), h3, ?_⟩
        · have hx : x = planeMap b z w0 := by
            have := (frameMeasEquiv b).symm_apply_apply x
            rw [← this, frameMeasEquiv_symm_apply]
          rw [hx]
          simp only [planeMap, PiLp.smul_apply, smul_eq_mul, smul_add, smul_smul]
          have hzh : z / facetHeight P F * facetHeight P F = z := div_mul_cancel₀ z hh_pos.ne'
          have hhz : z / facetHeight P F * (facetHeight P F / z) = 1 := by field_simp [hh_pos.ne', h1.ne']
          rw [hzh, ← mul_assoc, hhz, one_mul, ← mul_assoc, hhz, one_mul]
      · rintro ⟨t, ht1, ht2, y, hy, rfl⟩
        rw [← hF_im] at hy; rcases hy with ⟨w, hw, rfl⟩
        have hlin : t • planeMap b (facetHeight P F) w = planeMap b (t * facetHeight P F) (t • w) := by
          simp only [planeMap, PiLp.smul_apply, smul_eq_mul, smul_add, smul_smul]
        have hfm : frameMeasEquiv b (t • planeMap b (facetHeight P F) w) = (t * facetHeight P F, t • w) := by
          rw [hlin, ← frameMeasEquiv_symm_apply, MeasurableEquiv.apply_symm_apply]
        rw [hfm]
        refine ⟨mul_pos ht1 hh_pos, mul_le_of_le_one_left hh_pos.le ht2, ?_⟩
        have : (facetHeight P F / (t * facetHeight P F)) • (t • w) = w := by
          rw [smul_smul]
          have : facetHeight P F / (t * facetHeight P F) * t = 1 := by field_simp [hh_pos.ne', ht1.ne']
          rw [this, one_smul]
        rwa [this]
    have hT_meas : MeasurableSet T := by
      have hTeq : T = ({p : ℝ × E2 | 0 < p.1} ∩ {p : ℝ × E2 | p.1 ≤ facetHeight P F}) ∩
          {p : ℝ × E2 | (facetHeight P F / p.1) • p.2 ∈ A} := by ext p; simp [T, and_assoc]
      rw [hTeq]
      exact ((isOpen_lt continuous_const continuous_fst).measurableSet.inter
        (isClosed_le continuous_fst continuous_const).measurableSet).inter
        (hA_meas.preimage ((measurable_const.div measurable_fst).smul measurable_snd))
    rw [← hST]
    exact hT_meas.preimage (frameMeasEquiv b).measurable
  have hcone_inter_zero : ∀ F₁ ∈ S, ∀ F₂ ∈ S, F₁ ≠ F₂ → volume (cone F₁ ∩ cone F₂) = 0 := by
    intro F₁ hF₁S F₂ hF₂S hne
    have hF₁ := (Set.Finite.mem_toFinset _).mp hF₁S
    have hF₂ := (Set.Finite.mem_toFinset _).mp hF₂S
    obtain ⟨hu₁, hP₁, hF₁eq⟩ := facetNormal_spec hF₁
    obtain ⟨hu₂, hP₂, hF₂eq⟩ := facetNormal_spec hF₂
    have hh₁ : 0 < facetHeight P F₁ := by simpa using inner_lt_of_mem_interior h0 hu₁ hP₁
    have hh₂ : 0 < facetHeight P F₂ := by simpa using inner_lt_of_mem_interior h0 hu₂ hP₂
    have hsub : cone F₁ ∩ cone F₂ ⊆ {x : E | ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ ∃ y ∈ F₁ ∩ F₂, x = t • y} := by
      rintro x ⟨⟨t₁, ht₁0, ht₁1, y₁, hy₁, rfl⟩, ⟨t₂, ht₂0, ht₂1, y₂, hy₂, heq⟩⟩
      have h12 : t₁ = t₂ := by
        have hy₁' := hy₁; have hy₂' := hy₂
        rw [hF₁eq] at hy₁'; rw [hF₂eq] at hy₂'
        have hle1 : t₁ * facetHeight P F₁ ≤ t₂ * facetHeight P F₁ := by
          have := hP₁ y₂ hy₂'.1
          have hmul : ⟪facetNormal P F₁, t₁ • y₁⟫ = ⟪facetNormal P F₁, t₂ • y₂⟫ := by rw [heq]
          rw [inner_smul_right, inner_smul_right, hy₁'.2] at hmul
          rw [hmul]; exact mul_le_mul_of_nonneg_left this ht₂0.le
        have hle2 : t₂ * facetHeight P F₂ ≤ t₁ * facetHeight P F₂ := by
          have := hP₂ y₁ hy₁'.1
          have hmul : ⟪facetNormal P F₂, t₂ • y₂⟫ = ⟪facetNormal P F₂, t₁ • y₁⟫ := by rw [heq]
          rw [inner_smul_right, inner_smul_right, hy₂'.2] at hmul
          rw [hmul]; exact mul_le_mul_of_nonneg_left this ht₁0.le
        have h1 : t₁ ≤ t₂ := le_of_mul_le_mul_right hle1 hh₁
        have h2 : t₂ ≤ t₁ := le_of_mul_le_mul_right hle2 hh₂
        exact le_antisymm h1 h2
      subst h12
      have hy_eq : y₁ = y₂ := smul_right_injective E ht₁0.ne' heq
      exact ⟨t₁, ht₁0, ht₁1, y₁, ⟨hy₁, hy_eq ▸ hy₂⟩, rfl⟩
    -- Now compute volume of cone over F₁ ∩ F₂ via volume_radial_cone!
    obtain ⟨b, hb⟩ := exists_orthonormalBasis_first (facetNormal P F₁) hu₁
    let A12 : Set E2 := planeMap b (facetHeight P F₁) ⁻¹' (F₁ ∩ F₂)
    have hF12_im : planeMap b (facetHeight P F₁) '' A12 = F₁ ∩ F₂ := by
      apply image_preimage_eq_iff.mpr
      rw [planeMap_range, hb]
      intro x hx; rw [hF₁eq] at hx; exact hx.1.2
    have hA12_meas : MeasurableSet A12 :=
      (((facet_isCompact hP hF₁).isClosed.inter (facet_isCompact hP hF₂).isClosed).preimage
        (planeMap_isometry b (facetHeight P F₁)).continuous).measurableSet
    have hA12_zero : volume A12 = 0 := by
      have h0h : μH[(2 : ℝ)] (F₁ ∩ F₂) = 0 :=
        hausdorff2_eq_zero_of_finrank_le_one (facet_inter_finrank_le_one hP hF₁ hF₂ hne)
      rw [← hF12_im, hausdorff2_planeMap_image] at h0h
      have hc2_ne0 : (c2 : ℝ≥0∞) ≠ 0 := by exact_mod_cast c2_pos.ne'
      exact (mul_eq_zero.mp h0h).resolve_left hc2_ne0
    have hset_eq : {x : E | ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ ∃ y ∈ F₁ ∩ F₂, x = t • y} =
        {x : E | ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ ∃ w ∈ A12, x = t • planeMap b (facetHeight P F₁) w} := by
      ext x; simp only [mem_ofPred_eq]
      constructor
      · rintro ⟨t, ht1, ht2, y, hy, rfl⟩
        rw [← hF12_im] at hy; rcases hy with ⟨w, hw, rfl⟩
        exact ⟨t, ht1, ht2, w, hw, rfl⟩
      · rintro ⟨t, ht1, ht2, w, hw, rfl⟩
        exact ⟨t, ht1, ht2, planeMap b (facetHeight P F₁) w, hF12_im ▸ mem_image_of_mem _ hw, rfl⟩
    refine measure_mono_null hsub ?_
    rw [hset_eq, volume_radial_cone b hh₁ le_rfl zero_le_one hA12_meas, hA12_zero, mul_zero]
  -- Sum over finite S by induction
  have hsum_cones : ∀ T : Finset (Set E), T ⊆ S → volume (⋃ F ∈ T, cone F) = ∑ F ∈ T, volume (cone F) := by
    intro T
    classical
    induction T using Finset.induction_on with
    | empty => intro _; simp
    | @insert F T hFT ih =>
      intro hsub
      have hFS : F ∈ S := hsub (Finset.mem_insert_self F T)
      have hTS : T ⊆ S := Subset.trans (Finset.subset_insert F T) hsub
      rw [Finset.set_biUnion_insert, Finset.sum_insert hFT, ← ih hTS]
      have hnull : volume (cone F ∩ ⋃ G ∈ T, cone G) = 0 := by
        rw [inter_iUnion₂]
        have hbi : (⋃ G ∈ T, cone F ∩ cone G) = ⋃ G ∈ (T : Set (Set E)), cone F ∩ cone G := rfl
        rw [hbi, measure_biUnion_null_iff T.countable_toSet]
        intro G hGT
        exact hcone_inter_zero F hFS G (hTS hGT) (fun heq => hFT (heq ▸ hGT))
      have hUmeas : MeasurableSet (⋃ G ∈ T, cone G) :=
        Finset.measurableSet_biUnion T (fun G hG => hcone_meas G (hTS hG))
      have := measure_union_add_inter (μ := volume) (cone F) hUmeas
      rw [hnull, add_zero] at this
      exact this
  rw [hsum_cones S Subset.rfl]
  refine Finset.sum_congr rfl fun F hFS => ?_
  have hF := (Set.Finite.mem_toFinset _).mp hFS
  have hh_pos : 0 < facetHeight P F := by
    simpa using inner_lt_of_mem_interior h0 (facetNormal_spec hF).1 (facetNormal_spec hF).2.1
  simpa [cone] using volume_facet_cone hP hF le_rfl zero_le_one hh_pos

/-- Radial-frustum volume upper bound for parallel expansion `P_t = ⋂_F {⟪u_F, x⟫ ≤ h_F + t}` (`t > 0`). -/
lemma volume_parallel_expansion_le {P : Set E} (hP : OMA.S_mo_421549.polyhedron P)
    (h0 : (0 : E) ∈ interior P) {t : ℝ} (ht : 0 ≤ t) :
    let S := (faces_finite hP 2).toFinset
    let Pt : Set E := ⋂ F ∈ OMA.S_mo_421549.faces P 2,
      {x : E | ⟪facetNormal P F, x⟫ ≤ facetHeight P F + t}
    volume (Pt \ P) ≤ ∑ F ∈ S,
      ENNReal.ofReal (facetHeight P F * ((1 + t / facetHeight P F) ^ 3 - 1) / 3) *
        (c2 : ℝ≥0∞)⁻¹ * μH[(2 : ℝ)] F := by
  intro S Pt
  let frust (F : Set E) : Set E :=
    {x : E | ∃ r : ℝ, 1 < r ∧ r ≤ 1 + t / facetHeight P F ∧ ∃ y ∈ F, x = r • y}
  have hsub : Pt \ P ⊆ ⋃ F ∈ S, frust F := by
    intro x hx
    rcases hx with ⟨hxPt, hxnotP⟩
    rw [(polyhedron_H_rep hP).1] at hxnotP
    simp only [mem_iInter, mem_ofPred_eq, not_forall, not_le] at hxnotP
    obtain ⟨F₀, hF₀, hlt₀⟩ := hxnotP
    have hS_ne : S.Nonempty := ⟨F₀, (Set.Finite.mem_toFinset _).mpr hF₀⟩
    obtain ⟨F, hFS, hFmax⟩ := Finset.exists_max_image S (fun G => ⟪facetNormal P G, x⟫ / facetHeight P G) hS_ne
    have hF := (Set.Finite.mem_toFinset _).mp hFS
    have hhF : 0 < facetHeight P F := by
      simpa using inner_lt_of_mem_interior h0 (facetNormal_spec hF).1 (facetNormal_spec hF).2.1
    have hhF₀ : 0 < facetHeight P F₀ := by
      simpa using inner_lt_of_mem_interior h0 (facetNormal_spec hF₀).1 (facetNormal_spec hF₀).2.1
    set r : ℝ := ⟪facetNormal P F, x⟫ / facetHeight P F
    have hr_gt1 : 1 < r := by
      have h1 : 1 < ⟪facetNormal P F₀, x⟫ / facetHeight P F₀ := (one_lt_div hhF₀).mpr hlt₀
      exact lt_of_lt_of_le h1 (hFmax F₀ ((Set.Finite.mem_toFinset _).mpr hF₀))
    have hr_le : r ≤ 1 + t / facetHeight P F := by
      have hxF : ⟪facetNormal P F, x⟫ ≤ facetHeight P F + t := by
        simp only [Pt, mem_iInter, mem_ofPred_eq] at hxPt
        exact hxPt F hF
      calc r = ⟪facetNormal P F, x⟫ / facetHeight P F := rfl
        _ ≤ (facetHeight P F + t) / facetHeight P F := div_le_div_of_nonneg_right hxF hhF.le
        _ = 1 + t / facetHeight P F := by rw [add_div, div_self hhF.ne']
    have hyP : r⁻¹ • x ∈ P := by
      rw [(polyhedron_H_rep hP).1]
      simp only [mem_iInter, mem_ofPred_eq]
      intro G hG
      have hhG : 0 < facetHeight P G := by
        simpa using inner_lt_of_mem_interior h0 (facetNormal_spec hG).1 (facetNormal_spec hG).2.1
      have hleG : ⟪facetNormal P G, x⟫ / facetHeight P G ≤ r :=
        hFmax G ((Set.Finite.mem_toFinset _).mpr hG)
      rw [inner_smul_right, inv_mul_le_iff₀ (lt_trans zero_lt_one hr_gt1)]
      rw [div_le_iff₀ hhG] at hleG
      linarith
    have hyF : r⁻¹ • x ∈ F := by
      rw [(facetNormal_spec hF).2.2]
      refine ⟨hyP, ?_⟩
      rw [inner_smul_right]
      have : r * facetHeight P F = ⟪facetNormal P F, x⟫ := div_mul_cancel₀ _ hhF.ne'
      rw [← this, inv_mul_cancel_left₀ (lt_trans zero_lt_one hr_gt1).ne']
    refine mem_biUnion hFS ⟨r, hr_gt1, hr_le, r⁻¹ • x, hyF, ?_⟩
    rw [smul_inv_smul₀ (lt_trans zero_lt_one hr_gt1).ne']
  calc volume (Pt \ P)
      ≤ volume (⋃ F ∈ S, frust F) := measure_mono hsub
    _ ≤ ∑ F ∈ S, volume (frust F) := measure_biUnion_finset_le S frust
    _ = ∑ F ∈ S, ENNReal.ofReal (facetHeight P F * ((1 + t / facetHeight P F) ^ 3 - 1) / 3) *
          (c2 : ℝ≥0∞)⁻¹ * μH[(2 : ℝ)] F := by
        refine Finset.sum_congr rfl fun F hFS => ?_
        have hF := (Set.Finite.mem_toFinset _).mp hFS
        have hhF : 0 < facetHeight P F := by
          simpa using inner_lt_of_mem_interior h0 (facetNormal_spec hF).1 (facetNormal_spec hF).2.1
        have h1le : 1 ≤ 1 + t / facetHeight P F := by linarith [div_nonneg ht hhF.le]
        simpa [frust] using volume_facet_cone hP hF zero_le_one h1le hhF

/-- Every 1D edge `e ⊆ F` of a polyhedron `P` equals `F ∩ G` for some neighboring facet `G ≠ F`. -/
lemma edge_ncard_le_neighbors {P F : Set E} (hP : OMA.S_mo_421549.polyhedron P)
    (hF : F ∈ OMA.S_mo_421549.faces P 2) :
    {e | e ∈ OMA.S_mo_421549.faces P 1 ∧ e ⊆ F}.ncard ≤
      {G | G ∈ OMA.S_mo_421549.faces P 2 ∧ G ≠ F ∧ (F ∩ G).Nonempty}.ncard := by
  have hnb_fin : {G | G ∈ OMA.S_mo_421549.faces P 2 ∧ G ≠ F ∧ (F ∩ G).Nonempty}.Finite :=
    (faces_finite hP 2).subset (fun G hG => hG.1)
  have hsurj : {e | e ∈ OMA.S_mo_421549.faces P 1 ∧ e ⊆ F} ⊆
      (fun G => F ∩ G) '' {G | G ∈ OMA.S_mo_421549.faces P 2 ∧ G ≠ F ∧ (F ∩ G).Nonempty} := by
    intro e ⟨he, heF⟩
    rcases he with ⟨⟨a, ha⟩, hedim, L, c, hLne, hLc, heeq⟩
    -- Since dim e = 1, pick b ∈ e with b ≠ a
    have hex_b : ∃ b ∈ e, b ≠ a := by
      by_contra hall
      push Not at hall
      have hbot : (affineSpan ℝ e).direction = ⊥ := by
        rw [direction_affineSpan, vectorSpan_def, Submodule.span_eq_bot]
        rintro v ⟨x, hx, y, hy, rfl⟩
        dsimp only
        rw [hall x hx, hall y hy, vsub_self]
      rw [hbot] at hedim
      simp at hedim
    obtain ⟨b, hb, hba⟩ := hex_b
    let m : E := (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b
    have hm_e : m ∈ e := by
      rw [heeq] at ha hb ⊢
      refine ⟨(polyhedron_convex hP) ha.1 hb.1 (by norm_num) (by norm_num) (by norm_num), ?_⟩
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, ha.2, hb.2]; ring
    -- Must exist some G ∈ faces P 2 with G ≠ F and m ∈ G!
    have hex_G : ∃ G ∈ OMA.S_mo_421549.faces P 2, G ≠ F ∧ m ∈ G := by
      by_contra hno
      push Not at hno
      set S' := ((faces_finite hP 2).toFinset).erase F
      have hstrict : ∀ G ∈ S', ⟪facetNormal P G, m⟫ < facetHeight P G := by
        intro G hG
        have hGF : G ≠ F := (Finset.mem_erase.mp hG).1
        have hGface : G ∈ OMA.S_mo_421549.faces P 2 :=
          (Set.Finite.mem_toFinset _).mp (Finset.mem_erase.mp hG).2
        have hmP : m ∈ P := by rw [heeq] at hm_e; exact hm_e.1
        have hle := (facetNormal_spec hGface).2.1 m hmP
        refine lt_of_le_of_ne hle fun heq_h => hno G hGface hGF ?_
        rw [(facetNormal_spec hGface).2.2]
        exact ⟨hmP, heq_h⟩
      -- Choose r > 0 smaller than all gaps (h_G - ⟪u_G, m⟫) for G ∈ S'
      have hex_r : ∃ r : ℝ, 0 < r ∧ ∀ G ∈ S', r < facetHeight P G - ⟪facetNormal P G, m⟫ := by
        rcases S'.eq_empty_or_nonempty with hemp | hne
        · exact ⟨1, one_pos, fun G hG => by rw [hemp] at hG; exact absurd hG (Finset.notMem_empty _)⟩
        · obtain ⟨G₀, hG₀, hmin⟩ := Finset.exists_min_image S'
            (fun G => facetHeight P G - ⟪facetNormal P G, m⟫) hne
          have hpos : 0 < facetHeight P G₀ - ⟪facetNormal P G₀, m⟫ := sub_pos.mpr (hstrict G₀ hG₀)
          exact ⟨(facetHeight P G₀ - ⟪facetNormal P G₀, m⟫) / 2, half_pos hpos,
            fun G hG => lt_of_lt_of_le (by linarith) (hmin G hG)⟩
      obtain ⟨r, hr, hr_lt⟩ := hex_r
      -- Then for EVERY v ∈ ker ⟪u_F, ·⟫ with ‖v‖ < r, both m + v and m - v lie in P!
      have hL_zero_dir : ∀ v : E, ⟪facetNormal P F, v⟫ = 0 → L v = 0 := by
        intro v hv
        by_cases hv0 : v = 0
        · simp [hv0]
        have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv0
        let t : ℝ := (r / 2) / ‖v‖
        have ht : 0 < t := div_pos (half_pos hr) hvn
        have htv_norm : ‖t • v‖ < r := by
          rw [norm_smul, Real.norm_of_nonneg ht.le]
          have : t * ‖v‖ = r / 2 := div_mul_cancel₀ (r / 2) hvn.ne'
          linarith
        have hmem_pm : ∀ sgn : ℝ, |sgn| = 1 → m + (sgn * t) • v ∈ P := by
          intro sgn hsgn
          rw [(polyhedron_H_rep hP).1]
          simp only [mem_iInter, mem_ofPred_eq]
          intro G hG
          by_cases hGF : G = F
          · rw [hGF]
            have hmF : m ∈ F := heF hm_e
            rw [(facetNormal_spec hF).2.2] at hmF
            rw [inner_add_right, inner_smul_right, hv, mul_zero, add_zero, hmF.2]
          · have hGS' : G ∈ S' := Finset.mem_erase.mpr ⟨hGF, (Set.Finite.mem_toFinset _).mpr hG⟩
            rw [inner_add_right]
            have hcs : |⟪facetNormal P G, (sgn * t) • v⟫| ≤ ‖(sgn * t) • v‖ := by
              have := abs_real_inner_le_norm (facetNormal P G) ((sgn * t) • v)
              rwa [(facetNormal_spec hG).1, one_mul] at this
            have hnorm_eq : ‖(sgn * t) • v‖ = ‖t • v‖ := by
              rw [mul_smul, norm_smul, Real.norm_eq_abs, hsgn, one_mul]
            have hgap := hr_lt G hGS'
            linarith [le_abs_self ⟪facetNormal P G, (sgn * t) • v⟫]
        have hplus := hLc _ (hmem_pm 1 (by norm_num))
        have hminus := hLc _ (hmem_pm (-1) (by norm_num))
        have hLm : L m = c := by rw [heeq] at hm_e; exact hm_e.2
        rw [map_add, map_smul, smul_eq_mul, hLm] at hplus hminus
        have htv0 : t * L v = 0 := by linarith
        exact (mul_eq_zero.mp htv0).resolve_left ht.ne'
      -- Hence L is constant = c on all of F, so F ⊆ e, contradicting finrank F = 2 > 1 = finrank e!
      have hFe : F ⊆ e := by
        intro x hxF
        rw [heeq]
        have hmF : m ∈ F := heF hm_e
        have hxF' := hxF; rw [(facetNormal_spec hF).2.2] at hxF' hmF
        have hdiff0 : ⟪facetNormal P F, x - m⟫ = 0 := by
          rw [inner_sub_right, hxF'.2, hmF.2, sub_self]
        have hLx : L (x - m) = 0 := hL_zero_dir (x - m) hdiff0
        rw [map_sub] at hLx
        have hLm : L m = c := by rw [heeq] at hm_e; exact hm_e.2
        exact ⟨hxF'.1, by linarith⟩
      have hdim_le := Submodule.finrank_mono (AffineSubspace.direction_le (affineSpan_mono ℝ hFe))
      rw [hF.2.1, hedim] at hdim_le
      exact absurd hdim_le (by decide)
    obtain ⟨G, hG, hGF, hmG⟩ := hex_G
    refine ⟨G, ⟨hG, hGF, ⟨m, heF hm_e, hmG⟩⟩, ?_⟩
    -- Prove F ∩ G = e!
    obtain ⟨_, hPG, hGeq⟩ := facetNormal_spec hG
    have haP : a ∈ P := by rw [heeq] at ha; exact ha.1
    have hbP : b ∈ P := by rw [heeq] at hb; exact hb.1
    have haG : a ∈ G := by
      rw [hGeq] at hmG ⊢
      have hm_eq : ⟪facetNormal P G, m⟫ =
          (1 / 2) * ⟪facetNormal P G, a⟫ + (1 / 2) * ⟪facetNormal P G, b⟫ := by
        simp only [m, inner_add_right, inner_smul_right]
      exact ⟨haP, by linarith [hPG a haP, hPG b hbP, hmG.2]⟩
    have hbG : b ∈ G := by
      rw [hGeq] at hmG ⊢
      have hm_eq : ⟪facetNormal P G, m⟫ =
          (1 / 2) * ⟪facetNormal P G, a⟫ + (1 / 2) * ⟪facetNormal P G, b⟫ := by
        simp only [m, inner_add_right, inner_smul_right]
      exact ⟨hbP, by linarith [hPG a haP, hPG b hbP, hmG.2]⟩
    have hdir_span_ab : Submodule.span ℝ ({b - a} : Set E) ≤ (affineSpan ℝ ({a, b} : Set E)).direction := by
      rw [Submodule.span_le, singleton_subset_iff]
      have : b - a = b -ᵥ a := rfl
      rw [this]
      exact AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ _ (by simp))
        (subset_affineSpan ℝ _ (by simp))
    have hfin1_ab : 1 ≤ Module.finrank ℝ (affineSpan ℝ ({a, b} : Set E)).direction := by
      have := Submodule.finrank_mono hdir_span_ab
      rwa [finrank_span_singleton (sub_ne_zero.mpr hba)] at this
    -- Both e and F ∩ G have affine direction equal to affineSpan {a, b}.direction!
    have hdir_e : (affineSpan ℝ ({a, b} : Set E)).direction = (affineSpan ℝ e).direction := by
      apply Submodule.eq_of_le_of_finrank_le
      · apply AffineSubspace.direction_le; apply affineSpan_mono
        intro z hz; simp only [mem_insert_iff, mem_singleton_iff] at hz
        rcases hz with rfl | rfl <;> assumption
      · rw [hedim]; exact hfin1_ab
    have hdir_FG : (affineSpan ℝ ({a, b} : Set E)).direction = (affineSpan ℝ (F ∩ G)).direction := by
      apply Submodule.eq_of_le_of_finrank_le
      · apply AffineSubspace.direction_le; apply affineSpan_mono
        intro z hz; simp only [mem_insert_iff, mem_singleton_iff] at hz
        rcases hz with rfl | rfl
        · exact ⟨heF ha, haG⟩
        · exact ⟨heF hb, hbG⟩
      · exact (facet_inter_finrank_le_one hP hF hG hGF.symm).trans hfin1_ab
    have hdir_ab_eq : (affineSpan ℝ ({a, b} : Set E)).direction = Submodule.span ℝ ({b - a} : Set E) := by
      apply Submodule.eq_of_le_of_finrank_le _ (by rw [finrank_span_singleton (sub_ne_zero.mpr hba)]; omega)
      -- Wait: direction of {a, b} is ≤ span {b - a}
      rw [direction_affineSpan, vectorSpan_def, Submodule.span_le]
      rintro v ⟨x, hx, y, hy, rfl⟩
      dsimp only
      simp only [mem_insert_iff, mem_singleton_iff] at hx hy
      rcases hx with hx | hx <;> rcases hy with hy | hy
      · rw [hx, hy]; simp
      · rw [hx, hy]
        have : a -ᵥ b = -(b - a) := by simp [vsub_eq_sub]
        rw [this]; exact Submodule.neg_mem _ (Submodule.subset_span rfl)
      · rw [hx, hy]; exact Submodule.subset_span rfl
      · rw [hx, hy]; simp
    apply Subset.antisymm
    · intro x ⟨hxF, hxG⟩
      rw [heeq]
      refine ⟨(facetNormal_spec hF).2.2 ▸ hxF |>.1, ?_⟩
      have hxv : x -ᵥ a ∈ Submodule.span ℝ ({b - a} : Set E) := by
        rw [← hdir_ab_eq, hdir_FG]
        exact AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ _ ⟨hxF, hxG⟩)
          (subset_affineSpan ℝ _ ⟨heF ha, haG⟩)
      rw [Submodule.mem_span_singleton] at hxv
      obtain ⟨t, ht⟩ := hxv
      have hx_eq : x = a + t • (b - a) := by rw [vsub_eq_sub] at ht; rw [ht]; abel
      rw [heeq] at ha hb
      rw [hx_eq, map_add, map_smul, map_sub, ha.2, hb.2, sub_self, smul_zero, add_zero]
    · intro x hx_e
      refine ⟨heF hx_e, ?_⟩
      rw [hGeq]
      refine ⟨heeq ▸ hx_e |>.1, ?_⟩
      have hxv : x -ᵥ a ∈ Submodule.span ℝ ({b - a} : Set E) := by
        rw [← hdir_ab_eq, hdir_e]
        exact AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ _ hx_e)
          (subset_affineSpan ℝ _ ha)
      rw [Submodule.mem_span_singleton] at hxv
      obtain ⟨t, ht⟩ := hxv
      have hx_eq : x = a + t • (b - a) := by rw [vsub_eq_sub] at ht; rw [ht]; abel
      rw [hGeq] at haG hbG
      rw [hx_eq, inner_add_right, inner_smul_right, inner_sub_right, haG.2, hbG.2, sub_self, mul_zero, add_zero]
  exact (Set.ncard_le_ncard hsurj (hnb_fin.image _)).trans (Set.ncard_image_le hnb_fin)

/-- H-to-V representation for circumscribed polyhedra `Q = {x | ∀ u ∈ U, ⟪u, x⟫ ≤ 1}`:
if `U` is a finite set of unit vectors and `Q` is bounded, then `Q` is a `polyhedron`,
its 2D facets are in exact bijection with `U`, and `area Q = c2 * 3 * volume Q`. -/
lemma polyhedron_of_unit_normals (U : Finset E) (hU : ∀ u ∈ U, ‖u‖ = 1)
    (hbd : Bornology.IsBounded {x : E | ∀ u ∈ U, ⟪u, x⟫ ≤ 1}) :
    let Q : Set E := {x : E | ∀ u ∈ U, ⟪u, x⟫ ≤ 1}
    OMA.S_mo_421549.polyhedron Q ∧
    (0 : E) ∈ interior Q ∧
    OMA.S_mo_421549.faces Q 2 = (fun u => {x : E | x ∈ Q ∧ ⟪u, x⟫ = 1}) '' (U : Set E) ∧
    (OMA.S_mo_421549.faces Q 2).ncard = U.card ∧
    OMA.S_mo_421549.area Q = (c2 : ℝ≥0∞) * ENNReal.ofReal 3 * volume Q := by
  classical
  intro Q
  have hQ_closed : IsClosed Q := by
    have hQeq : Q = ⋂ u ∈ U, {x : E | ⟪u, x⟫ ≤ 1} := by ext x; simp [Q]
    rw [hQeq]
    exact isClosed_biInter fun u _ => isClosed_le (continuous_const.inner continuous_id) continuous_const
  have hQ_comp : IsCompact Q := Metric.isCompact_of_isClosed_isBounded hQ_closed hbd
  have hQ_conv : Convex ℝ Q := by
    intro x hx y hy a b ha hb hab u hu
    rw [inner_add_right, inner_smul_right, inner_smul_right]
    have hx' := hx u hu; have hy' := hy u hu
    nlinarith
  have hball_Q : Metric.closedBall (0 : E) 1 ⊆ Q := by
    intro x hx u hu
    rw [Metric.mem_closedBall, dist_zero_right] at hx
    have hcs := abs_real_inner_le_norm u x
    rw [hU u hu, one_mul] at hcs
    exact (le_abs_self _).trans (hcs.trans hx)
  have h0_int : (0 : E) ∈ interior Q :=
    interior_maximal (Metric.ball_subset_closedBall.trans hball_Q) Metric.isOpen_ball
      (Metric.mem_ball_self one_pos)
  -- Define finite vertex candidate set V from unique solutions of 3 equations ⟪u_i, x⟫ = 1
  let triplePt : E × E × E → E := fun t =>
    if h : ∃! x : E, ⟪t.1, x⟫ = 1 ∧ ⟪t.2.1, x⟫ = 1 ∧ ⟪t.2.2, x⟫ = 1 then h.choose else 0
  let V : Finset E := ((U ×ˢ (U ×ˢ U)).image triplePt).filter (fun x => x ∈ Q)
  have hV_sub : (V : Set E) ⊆ Q := fun x hx => (Finset.mem_filter.mp hx).2
  -- Induction on k = finrank (span S)ᗮ showing {x ∈ Q | ∀ u ∈ S, ⟪u, x⟫ = 1} ⊆ convexHull ℝ V
  have hind : ∀ k : ℕ, ∀ S : Finset E, S ⊆ U →
      Module.finrank ℝ (Submodule.span ℝ (S : Set E))ᗮ ≤ k →
      ∀ x ∈ Q, (∀ u ∈ S, ⟪u, x⟫ = 1) → x ∈ convexHull ℝ (V : Set E) := by
    intro k
    induction k with
    | zero =>
      intro S hSU hdim0 x hxQ hxS
      have horth_bot : (Submodule.span ℝ (S : Set E))ᗮ = ⊥ :=
        Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero hdim0)
      have hspan_top : Submodule.span ℝ (S : Set E) = ⊤ := by
        have hadd := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ (S : Set E))
        rw [horth_bot, finrank_bot, add_zero] at hadd
        exact Submodule.eq_top_of_finrank_eq hadd
      -- Extract 3 vectors u₁, u₂, u₃ ∈ S that span E!
      have hbasis_ex : ∃ u₁ ∈ S, ∃ u₂ ∈ S, ∃ u₃ ∈ S,
          Submodule.span ℝ ({u₁, u₂, u₃} : Set E) = ⊤ := by
        obtain ⟨b_set, hb_sub, hb_span, hb_li⟩ := exists_linearIndependent ℝ (S : Set E)
        have htop_b : Submodule.span ℝ b_set = ⊤ := by rw [hb_span, hspan_top]
        have hb_fin : b_set.Finite := S.finite_toSet.subset hb_sub
        let _ : Fintype b_set := hb_fin.fintype
        have hb_card : hb_fin.toFinset.card = 3 := by
          have h1 := finrank_span_eq_card (R := ℝ) (b := ((↑) : b_set → E)) hb_li
          rw [Subtype.range_coe, htop_b, finrank_top] at h1
          have hE : Module.finrank ℝ E = 3 := by simp [E]
          rw [hE] at h1
          have hcard_eq : hb_fin.toFinset.card = Fintype.card b_set := by
            rw [← Fintype.card_coe]
            exact Fintype.card_congr (Equiv.setCongr hb_fin.coe_toFinset)
          rw [hcard_eq, ← h1]
        -- Directly extract 3 elements from Finset of card 3
        obtain ⟨u₁, u₂, u₃, _, _, _, heq3⟩ := Finset.card_eq_three.mp hb_card
        have hu1 : u₁ ∈ S := hb_sub ((Set.Finite.mem_toFinset hb_fin).mp (heq3 ▸ by simp))
        have hu2 : u₂ ∈ S := hb_sub ((Set.Finite.mem_toFinset hb_fin).mp (heq3 ▸ by simp))
        have hu3 : u₃ ∈ S := hb_sub ((Set.Finite.mem_toFinset hb_fin).mp (heq3 ▸ by simp))
        refine ⟨u₁, hu1, u₂, hu2, u₃, hu3, ?_⟩
        have hset3 : ({u₁, u₂, u₃} : Set E) = b_set := by
          rw [← hb_fin.coe_toFinset, heq3]; simp
        rw [hset3, htop_b]
      obtain ⟨u₁, hu₁, u₂, hu₂, u₃, hu₃, hsp3⟩ := hbasis_ex
      have huniq : ∃! y : E, ⟪u₁, y⟫ = 1 ∧ ⟪u₂, y⟫ = 1 ∧ ⟪u₃, y⟫ = 1 := by
        refine ⟨x, ⟨hxS u₁ hu₁, hxS u₂ hu₂, hxS u₃ hu₃⟩, fun y ⟨hy1, hy2, hy3⟩ => ?_⟩
        have horth : ∀ w : E, ⟪w, y - x⟫ = 0 := by
          intro w
          have hw : w ∈ Submodule.span ℝ ({u₁, u₂, u₃} : Set E) := hsp3 ▸ Submodule.mem_top
          refine Submodule.span_induction ?_ (by simp)
            (fun _ _ _ _ ha hb => by rw [inner_add_left, ha, hb, add_zero])
            (fun r _ _ ha => by rw [inner_smul_left, ha, mul_zero]) hw
          intro z hz
          simp only [mem_insert_iff, mem_singleton_iff] at hz
          rcases hz with hz | hz | hz
          · rw [hz, inner_sub_right, hy1, hxS u₁ hu₁, sub_self]
          · rw [hz, inner_sub_right, hy2, hxS u₂ hu₂, sub_self]
          · rw [hz, inner_sub_right, hy3, hxS u₃ hu₃, sub_self]
        have h0 := horth (y - x)
        exact sub_eq_zero.mp (inner_self_eq_zero.mp h0)
      have hxV : x ∈ V := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨(u₁, u₂, u₃),
          Finset.mem_product.mpr ⟨hSU hu₁, Finset.mem_product.mpr ⟨hSU hu₂, hSU hu₃⟩⟩, ?_⟩, hxQ⟩
        simp only [triplePt, dif_pos huniq]
        exact (huniq.unique huniq.choose_spec.1 ⟨hxS u₁ hu₁, hxS u₂ hu₂, hxS u₃ hu₃⟩)
      exact subset_convexHull ℝ (V : Set E) hxV
    | succ k ih =>
      intro S hSU hdim_le x hxQ hxS
      by_cases hle : Module.finrank ℝ (Submodule.span ℝ (S : Set E))ᗮ ≤ k
      · exact ih S hSU hle x hxQ hxS
      have hpos_dim : 0 < Module.finrank ℝ (Submodule.span ℝ (S : Set E))ᗮ := by omega
      have hne_bot : (Submodule.span ℝ (S : Set E))ᗮ ≠ ⊥ := by
        intro hbot; rw [hbot, finrank_bot] at hpos_dim; omega
      obtain ⟨d, hd_orth, hd_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
      have hstep_dir : ∀ v : E, v ∈ (Submodule.span ℝ (S : Set E))ᗮ → v ≠ 0 →
          ∃ t : ℝ, 0 ≤ t ∧ x + t • v ∈ convexHull ℝ (V : Set E) := by
        intro v hv_orth hv_ne
        let T : Set ℝ := {t : ℝ | 0 ≤ t ∧ x + t • v ∈ Q}
        have hTne : T.Nonempty := ⟨0, le_rfl, by simpa using hxQ⟩
        obtain ⟨M, hM⟩ := hbd.subset_closedBall (0 : E)
        have hTbd : BddAbove T := by
          refine ⟨(|M| + ‖x‖ + 1) / ‖v‖, fun t ht => ?_⟩
          have hmem := hM ht.2
          rw [Metric.mem_closedBall, dist_zero_right] at hmem
          have htri : t * ‖v‖ - ‖x‖ ≤ ‖x + t • v‖ := by
            have := norm_sub_norm_le (t • v) (-x)
            rw [sub_neg_eq_add, add_comm, norm_neg, norm_smul, Real.norm_of_nonneg ht.1] at this
            exact this
          have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
          rw [le_div_iff₀ hvpos]
          linarith [le_abs_self M]
        have hTclosed : IsClosed T :=
          (isClosed_le continuous_const continuous_id).inter
            (hQ_closed.preimage (continuous_const.add (continuous_id.smul continuous_const)))
        let t₁ : ℝ := sSup T
        have ht₁_mem : t₁ ∈ T := hTclosed.csSup_mem hTne hTbd
        let x₁ : E := x + t₁ • v
        have hx₁Q : x₁ ∈ Q := ht₁_mem.2
        -- For every n, x₁ + (1/(n+1)) • v ∉ Q, so some u ∈ U violates ≤ 1!
        have hout : ∀ n : ℕ, ∃ u ∈ U, 1 < ⟪u, x₁ + (1 / ((n : ℝ) + 1)) • v⟫ := by
          intro n
          have hnotQ : x₁ + (1 / ((n : ℝ) + 1)) • v ∉ Q := by
            intro hin
            have ht2 : t₁ + 1 / ((n : ℝ) + 1) ∈ T := by
              refine ⟨by linarith [ht₁_mem.1, show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity], ?_⟩
              have : x + (t₁ + 1 / ((n : ℝ) + 1)) • v = x₁ + (1 / ((n : ℝ) + 1)) • v := by
                simp only [x₁, add_smul]; abel
              rwa [this]
            linarith [le_csSup hTbd ht2, show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
          simp only [Q, mem_ofPred_eq, not_forall, not_le] at hnotQ
          rcases hnotQ with ⟨u, hu, hlt⟩
          exact ⟨u, hu, hlt⟩
        choose useq huU husep using hout
        have := U.finite_toSet.to_subtype
        obtain ⟨⟨u₀, hu₀⟩, hinf⟩ := Finite.exists_infinite_fiber
          (f := fun n : ℕ => (⟨useq n, huU n⟩ : (U : Set E)))
        have hu₀_eq : ⟪u₀, x₁⟫ = 1 := by
          apply le_antisymm (hx₁Q u₀ hu₀)
          by_contra hlt
          push Not at hlt
          let gap : ℝ := 1 - ⟪u₀, x₁⟫
          have hgap : 0 < gap := sub_pos.mpr hlt
          let C : ℝ := |⟪u₀, v⟫| + 1
          obtain ⟨N, hN⟩ := exists_nat_gt (C / gap)
          have hne_inf : ({n : ℕ | useq n = u₀} \ Set.Iio N).Nonempty := by
            by_contra hemp
            rw [not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hemp
            have hfin_fib : {n : ℕ | useq n = u₀}.Finite := (Set.finite_Iio N).subset hemp
            have hsub_eq : ((fun n : ℕ => (⟨useq n, huU n⟩ : (U : Set E))) ⁻¹' {⟨u₀, hu₀⟩}) =
                {n : ℕ | useq n = u₀} := by ext n; simp [Subtype.ext_iff]
            rw [hsub_eq] at hinf
            exact (Set.infinite_coe_iff.mp hinf) hfin_fib
          obtain ⟨n, hnu, hnN⟩ := hne_inf
          simp only [mem_Iio, not_lt] at hnN
          have hsep_n : 1 < ⟪u₀, x₁ + (1 / ((n : ℝ) + 1)) • v⟫ := by
            have := husep n; rw [hnu] at this; exact this
          rw [inner_add_right, inner_smul_right] at hsep_n
          have hsmall : (1 / ((n : ℝ) + 1)) * ⟪u₀, v⟫ < gap := by
            have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
            have h1 : (1 / ((n : ℝ) + 1)) * ⟪u₀, v⟫ ≤ (1 / ((n : ℝ) + 1)) * C :=
              mul_le_mul_of_nonneg_left (by linarith [le_abs_self ⟪u₀, v⟫]) (by positivity)
            have h2 : (1 / ((n : ℝ) + 1)) * C < gap := by
              rw [one_div, inv_mul_eq_div, div_lt_iff₀ hn_pos]
              have : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hnN
              have : C / gap < (n : ℝ) + 1 := by linarith
              rwa [div_lt_iff₀ hgap, mul_comm] at this
            exact lt_of_le_of_lt h1 h2
          linarith [show gap = 1 - ⟪u₀, x₁⟫ from rfl]
        -- Also ⟪u₀, v⟫ > 0, so u₀ ∉ span S!
        have huv_pos : 0 < ⟪u₀, v⟫ := by
          have hne_fib : ({n : ℕ | useq n = u₀}).Nonempty := by
            by_contra hemp
            rw [not_nonempty_iff_eq_empty] at hemp
            have hsub_eq : ((fun n : ℕ => (⟨useq n, huU n⟩ : (U : Set E))) ⁻¹' {⟨u₀, hu₀⟩}) =
                {n : ℕ | useq n = u₀} := by ext n; simp [Subtype.ext_iff]
            rw [hsub_eq, hemp] at hinf
            exact (Set.infinite_coe_iff.mp hinf) Set.finite_empty
          obtain ⟨n, hnu⟩ := hne_fib
          have hsep_n : 1 < ⟪u₀, x₁ + (1 / ((n : ℝ) + 1)) • v⟫ := by
            have := husep n; rw [hnu] at this; exact this
          rw [inner_add_right, inner_smul_right, hu₀_eq] at hsep_n
          have hn_pos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
          nlinarith
        have hv_not_orth_u0 : v ∉ (Submodule.span ℝ ((insert u₀ S : Finset E) : Set E))ᗮ := by
          intro hmem
          have := (Submodule.mem_orthogonal _ _).mp hmem u₀
            (Submodule.subset_span (by simp))
          linarith
        have hlt_sub : (Submodule.span ℝ ((insert u₀ S : Finset E) : Set E))ᗮ <
            (Submodule.span ℝ (S : Set E))ᗮ := by
          refine lt_of_le_of_ne ?_ (fun heq => hv_not_orth_u0 (heq.symm ▸ hv_orth))
          exact Submodule.orthogonal_le (Submodule.span_mono (by simp))
        have hdim_lt : Module.finrank ℝ (Submodule.span ℝ ((insert u₀ S : Finset E) : Set E))ᗮ ≤ k := by
          have := Submodule.finrank_lt_finrank_of_lt hlt_sub
          omega
        refine ⟨t₁, ht₁_mem.1, ih (insert u₀ S) (Finset.insert_subset hu₀ hSU) hdim_lt x₁ hx₁Q ?_⟩
        intro u hu
        rcases Finset.mem_insert.mp hu with rfl | huS
        · exact hu₀_eq
        · rw [show x₁ = x + t₁ • v from rfl, inner_add_right, inner_smul_right, hxS u huS]
          have h0 := (Submodule.mem_orthogonal _ _).mp hv_orth u (Submodule.subset_span huS)
          rw [h0, mul_zero, add_zero]
      obtain ⟨t₁, ht₁, hx₁⟩ := hstep_dir d hd_orth hd_ne
      obtain ⟨t₂, ht₂, hx₂⟩ := hstep_dir (-d) (Submodule.neg_mem _ hd_orth) (neg_ne_zero.mpr hd_ne)
      by_cases ht12 : t₁ + t₂ = 0
      · have ht10 : t₁ = 0 := by linarith
        simpa [ht10] using hx₁
      · have hpos12 : 0 < t₁ + t₂ := lt_of_le_of_ne (by linarith) (Ne.symm ht12)
        have hx_eq : x = (t₂ / (t₁ + t₂)) • (x + t₁ • d) + (t₁ / (t₁ + t₂)) • (x + t₂ • (-d)) := by
          rw [smul_add, smul_add, smul_smul, smul_smul, smul_neg]
          have h1 : t₂ / (t₁ + t₂) + t₁ / (t₁ + t₂) = 1 := by field_simp [hpos12.ne']; ring
          have h2 : t₂ / (t₁ + t₂) * t₁ - t₁ / (t₁ + t₂) * t₂ = 0 := by ring
          calc x = (1 : ℝ) • x + (0 : ℝ) • d := by simp
            _ = (t₂ / (t₁ + t₂) + t₁ / (t₁ + t₂)) • x +
                (t₂ / (t₁ + t₂) * t₁ - t₁ / (t₁ + t₂) * t₂) • d := by rw [h1, h2]
            _ = (t₂ / (t₁ + t₂)) • x + (t₂ / (t₁ + t₂) * t₁) • d +
                ((t₁ / (t₁ + t₂)) • x + -((t₁ / (t₁ + t₂) * t₂) • d)) := by module
        rw [hx_eq]
        exact convex_convexHull ℝ (V : Set E) hx₁ hx₂ (by positivity) (by positivity)
          (by field_simp [hpos12.ne']; ring)
  have hQ_hull : convexHull ℝ (V : Set E) = Q := by
    apply Subset.antisymm (convexHull_min hV_sub hQ_conv)
    intro x hxQ
    refine hind 3 ∅ (Finset.empty_subset U) ?_ x hxQ (by simp)
    have hE : Module.finrank ℝ E = 3 := by simp [E]
    calc Module.finrank ℝ (Submodule.span ℝ ((∅ : Finset E) : Set E))ᗮ
        ≤ Module.finrank ℝ E := Submodule.finrank_le _
      _ = 3 := hE
  have hQ_poly : OMA.S_mo_421549.polyhedron Q := ⟨⟨0, h0_int⟩, V, hQ_hull⟩
  -- Next: prove faces Q 2 = (fun u => {x ∈ Q | ⟪u, x⟫ = 1}) '' U
  let Fu (u : E) : Set E := {x : E | x ∈ Q ∧ ⟪u, x⟫ = 1}
  have hFu_mem : ∀ u ∈ U, Fu u ∈ OMA.S_mo_421549.faces Q 2 := by
    intro u hu
    have huQ : u ∈ Q := hball_Q (by rw [Metric.mem_closedBall, dist_zero_right, hU u hu])
    have hu_in : u ∈ Fu u := ⟨huQ, by rw [real_inner_self_eq_norm_sq, hU u hu, one_pow]⟩
    -- For every w ∈ U.erase u, ⟪w, u⟫ < 1 (since ‖w‖ = ‖u‖ = 1 and w ≠ u)
    have hstrict : ∀ w ∈ U.erase u, ⟪w, u⟫ < 1 := by
      intro w hw
      have hwu : w ≠ u := (Finset.mem_erase.mp hw).1
      have hwU : w ∈ U := (Finset.mem_erase.mp hw).2
      have hle : ⟪w, u⟫ ≤ 1 := huQ w hwU
      refine lt_of_le_of_ne hle fun heq => hwu ?_
      have hsq : ‖w - u‖ ^ 2 = 0 := by
        rw [norm_sub_sq_real, hU w hwU, hU u hu, heq]; ring
      exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
    have hex_r : ∃ r : ℝ, 0 < r ∧ ∀ w ∈ U.erase u, r < 1 - ⟪w, u⟫ := by
      rcases (U.erase u).eq_empty_or_nonempty with hemp | hne
      · exact ⟨1, one_pos, fun w hw => by rw [hemp] at hw; exact absurd hw (Finset.notMem_empty _)⟩
      · obtain ⟨w₀, hw₀, hmin⟩ := Finset.exists_min_image (U.erase u) (fun w => 1 - ⟪w, u⟫) hne
        have hpos : 0 < 1 - ⟪w₀, u⟫ := sub_pos.mpr (hstrict w₀ hw₀)
        exact ⟨(1 - ⟪w₀, u⟫) / 2, half_pos hpos, fun w hw => lt_of_lt_of_le (by linarith) (hmin w hw)⟩
    obtain ⟨r, hr, hr_lt⟩ := hex_r
    obtain ⟨b, hb⟩ := exists_orthonormalBasis_first u (hU u hu)
    have hdir_Fu : Module.finrank ℝ (affineSpan ℝ (Fu u)).direction = 2 := by
      have hsub_Fu : ∀ v : E, ⟪u, v⟫ = 0 → ‖v‖ < r → u + v ∈ Fu u := by
        intro v hv hvn
        refine ⟨fun w hw => ?_, ?_⟩
        · by_cases hwu : w = u
          · subst hwu; rw [inner_add_right, hv, add_zero, real_inner_self_eq_norm_sq, hU w hw, one_pow]
          · have hw' : w ∈ U.erase u := Finset.mem_erase.mpr ⟨hwu, hw⟩
            rw [inner_add_right]
            have hcs := abs_real_inner_le_norm w v
            rw [hU w hw, one_mul] at hcs
            linarith [le_abs_self ⟪w, v⟫, hr_lt w hw']
        · rw [inner_add_right, hv, add_zero, real_inner_self_eq_norm_sq, hU u hu, one_pow]
      have hle2 : Module.finrank ℝ (affineSpan ℝ (Fu u)).direction ≤ 2 := by
        have hle_orth : (affineSpan ℝ (Fu u)).direction ≤ (Submodule.span ℝ ({u} : Set E))ᗮ := by
          rw [direction_affineSpan, vectorSpan_def, Submodule.span_le]
          rintro v ⟨x, hx, y, hy, rfl⟩
          dsimp only; rw [vsub_eq_sub, SetLike.mem_coe, Submodule.mem_orthogonal]
          intro w hw
          refine Submodule.span_induction ?_ (by simp)
            (fun _ _ _ _ ha hb => by rw [inner_add_left, ha, hb, add_zero])
            (fun c _ _ ha => by rw [inner_smul_left, ha, mul_zero]) hw
          intro z hz; rw [mem_singleton_iff.mp hz, inner_sub_right, hx.2, hy.2, sub_self]
        have hadd := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ ({u} : Set E))
        have hE : Module.finrank ℝ E = 3 := by simp [E]
        have hu_ne : u ≠ 0 := by intro h0; have := hU u hu; simp [h0] at this
        have h1 : Module.finrank ℝ (Submodule.span ℝ ({u} : Set E)) = 1 := finrank_span_singleton hu_ne
        have := Submodule.finrank_mono hle_orth
        omega
      have hge2 : 2 ≤ Module.finrank ℝ (affineSpan ℝ (Fu u)).direction := by
        have hb1 : (r / 2) • b 1 ∈ (affineSpan ℝ (Fu u)).direction := by
          have hmem := hsub_Fu ((r / 2) • b 1)
            (by rw [← hb, inner_smul_right, b.orthonormal.2 (by decide : (0 : Fin 3) ≠ 1), mul_zero])
            (by rw [norm_smul, Real.norm_of_nonneg (half_pos hr).le, b.orthonormal.1 1, mul_one]; linarith)
          have : (r / 2) • b 1 = (u + (r / 2) • b 1) -ᵥ u := by simp [vsub_eq_sub]
          rw [this]
          exact AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ _ hmem) (subset_affineSpan ℝ _ hu_in)
        have hb2 : (r / 2) • b 2 ∈ (affineSpan ℝ (Fu u)).direction := by
          have hmem := hsub_Fu ((r / 2) • b 2)
            (by rw [← hb, inner_smul_right, b.orthonormal.2 (by decide : (0 : Fin 3) ≠ 2), mul_zero])
            (by rw [norm_smul, Real.norm_of_nonneg (half_pos hr).le, b.orthonormal.1 2, mul_one]; linarith)
          have : (r / 2) • b 2 = (u + (r / 2) • b 2) -ᵥ u := by simp [vsub_eq_sub]
          rw [this]
          exact AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ _ hmem) (subset_affineSpan ℝ _ hu_in)
        have hb1' : b 1 ∈ (affineSpan ℝ (Fu u)).direction := by
          have := Submodule.smul_mem _ (r / 2)⁻¹ hb1
          rwa [inv_smul_smul₀ (half_pos hr).ne'] at this
        have hb2' : b 2 ∈ (affineSpan ℝ (Fu u)).direction := by
          have := Submodule.smul_mem _ (r / 2)⁻¹ hb2
          rwa [inv_smul_smul₀ (half_pos hr).ne'] at this
        have hli : LinearIndependent ℝ ![b 1, b 2] := by
          rw [Fintype.linearIndependent_iff]
          intro g hg i
          have hinner := congrArg (fun z : E => ⟪b i.succ, z⟫) hg
          simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
            inner_add_right, inner_smul_right, inner_zero_right] at hinner
          fin_cases i
          · change g 0 * ⟪b 1, b 1⟫ + g 1 * ⟪b 1, b 2⟫ = 0 at hinner
            rw [real_inner_self_eq_norm_sq, b.orthonormal.1 1, one_pow, mul_one,
              b.orthonormal.2 (by decide : (1 : Fin 3) ≠ 2), mul_zero, add_zero] at hinner
            exact hinner
          · change g 0 * ⟪b 2, b 1⟫ + g 1 * ⟪b 2, b 2⟫ = 0 at hinner
            rw [real_inner_self_eq_norm_sq, b.orthonormal.1 2, one_pow, mul_one,
              b.orthonormal.2 (by decide : (2 : Fin 3) ≠ 1), mul_zero, zero_add] at hinner
            exact hinner
        have hsp_le : Submodule.span ℝ (range ![b 1, b 2]) ≤ (affineSpan ℝ (Fu u)).direction := by
          rw [Submodule.span_le]
          rintro _ ⟨i, rfl⟩
          fin_cases i <;> assumption
        have hfin := Submodule.finrank_mono hsp_le
        rw [finrank_span_eq_card hli] at hfin
        simpa using hfin
      omega
    let L : E →ₗ[ℝ] ℝ := (innerSL ℝ u).toLinearMap
    have hLne : L ≠ 0 := by
      intro h0
      have hLu : L u = ⟪u, u⟫ := rfl
      rw [h0, LinearMap.zero_apply, real_inner_self_eq_norm_sq, hU u hu, one_pow] at hLu
      norm_num at hLu
    exact ⟨⟨u, hu_in⟩, hdir_Fu, L, 1, hLne, fun x hx => hx u hu, rfl⟩
  have hfaces_eq : OMA.S_mo_421549.faces Q 2 = Fu '' (U : Set E) := by
    apply Subset.antisymm
    · intro F hF
      -- Every point of F lies in frontier Q ⊆ ⋃ u ∈ U, Fu u!
      have hF_sub : F ⊆ ⋃ u ∈ U, Fu u := by
        intro x hxF
        have hxfr : x ∈ frontier Q := by
          rw [(polyhedron_H_rep hQ_poly).2]
          exact mem_biUnion hF hxF
        rw [hQ_closed.frontier_eq] at hxfr
        rcases hxfr with ⟨hxQ, hxnotint⟩
        by_contra hno
        simp only [mem_iUnion, not_exists] at hno
        have hstrict : ∀ u ∈ U, ⟪u, x⟫ < 1 := fun u hu =>
          lt_of_le_of_ne (hxQ u hu) fun heq => hno u hu ⟨hxQ, heq⟩
        have hex_r : ∃ r : ℝ, 0 < r ∧ ∀ u ∈ U, r < 1 - ⟪u, x⟫ := by
          rcases U.eq_empty_or_nonempty with hemp | hne
          · exact ⟨1, one_pos, fun u hu => by rw [hemp] at hu; exact absurd hu (Finset.notMem_empty _)⟩
          · obtain ⟨u₀, hu₀, hmin⟩ := Finset.exists_min_image U (fun u => 1 - ⟪u, x⟫) hne
            have hpos : 0 < 1 - ⟪u₀, x⟫ := sub_pos.mpr (hstrict u₀ hu₀)
            exact ⟨(1 - ⟪u₀, x⟫) / 2, half_pos hpos, fun u hu => lt_of_lt_of_le (by linarith) (hmin u hu)⟩
        obtain ⟨r, hr, hr_lt⟩ := hex_r
        have hball : Metric.ball x r ⊆ Q := by
          intro y hy u hu
          rw [Metric.mem_ball, dist_eq_norm] at hy
          have hcs := abs_real_inner_le_norm u (y - x)
          rw [hU u hu, one_mul] at hcs
          have : ⟪u, y⟫ = ⟪u, x⟫ + ⟪u, y - x⟫ := by rw [inner_sub_right]; ring
          linarith [le_abs_self ⟪u, y - x⟫, hr_lt u hu]
        exact hxnotint (interior_maximal hball Metric.isOpen_ball (Metric.mem_ball_self hr))
      -- Since μH[2] F > 0 and F ⊆ ⋃ u ∈ U, (F ∩ Fu u), some u ∈ U has μH[2] (F ∩ Fu u) > 0, hence F = Fu u!
      by_contra hnot_im
      have hzero : μH[(2 : ℝ)] F = 0 := by
        have hF_eq : F = ⋃ u ∈ (U : Set E), (F ∩ Fu u) := by
          apply Subset.antisymm
          · intro x hxF
            have := hF_sub hxF
            simp only [mem_iUnion] at this ⊢
            rcases this with ⟨u, hu, hxu⟩
            exact ⟨u, hu, hxF, hxu⟩
          · intro x hx; simp only [mem_iUnion] at hx; rcases hx with ⟨_, _, hxF, _⟩; exact hxF
        rw [hF_eq, measure_biUnion_null_iff U.countable_toSet]
        intro u hu
        have hne : F ≠ Fu u := fun heq => hnot_im ⟨u, hu, heq.symm⟩
        exact hausdorff2_eq_zero_of_finrank_le_one
          (facet_inter_finrank_le_one hQ_poly hF (hFu_mem u hu) hne)
      exact (facet_hausdorff2_pos hQ_poly hF).ne' hzero
    · rintro _ ⟨u, hu, rfl⟩
      exact hFu_mem u hu
  have hFu_inj : InjOn Fu (U : Set E) := by
    intro u₁ hu₁ u₂ hu₂ hEq
    have hu1_in : u₁ ∈ Fu u₁ :=
      ⟨hball_Q (by rw [Metric.mem_closedBall, dist_zero_right, hU u₁ hu₁]),
        by rw [real_inner_self_eq_norm_sq, hU u₁ hu₁, one_pow]⟩
    rw [hEq] at hu1_in
    have hsq : ‖u₂ - u₁‖ ^ 2 = 0 := by
      rw [norm_sub_sq_real, hU u₂ hu₂, hU u₁ hu₁, hu1_in.2]; ring
    exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))).symm
  have hncard : (OMA.S_mo_421549.faces Q 2).ncard = U.card := by
    rw [hfaces_eq, hFu_inj.ncard_image, Set.ncard_coe_finset]
  -- Finally: area Q = c2 * 3 * volume Q (since every facet height is 1!)
  have hheight1 : ∀ F ∈ OMA.S_mo_421549.faces Q 2, facetHeight Q F = 1 := by
    intro F hF
    rw [hfaces_eq] at hF
    rcases hF with ⟨u, hu, rfl⟩
    have hF' := hFu_mem u hu
    obtain ⟨huF, hPF, hFeq⟩ := facetNormal_spec hF'
    exact (facet_unit_normal_unique hQ_poly hF' huF (hU u hu) hPF (fun x hx => hx u hu) hFeq rfl).2
  have harea_vol : OMA.S_mo_421549.area Q = (c2 : ℝ≥0∞) * ENNReal.ofReal 3 * volume Q := by
    rw [area_eq_sum_facets hQ_poly, volume_eq_sum_facets hQ_poly h0_int, Finset.mul_sum]
    refine Finset.sum_congr rfl fun F hFS => ?_
    have hF := (Set.Finite.mem_toFinset _).mp hFS
    rw [hheight1 F hF]
    have hc2_ne0 : (c2 : ℝ≥0∞) ≠ 0 := by exact_mod_cast c2_pos.ne'
    calc μH[(2 : ℝ)] F
        = ((c2 : ℝ≥0∞) * (c2 : ℝ≥0∞)⁻¹) * (ENNReal.ofReal 3 * ENNReal.ofReal (1 / 3)) * μH[(2 : ℝ)] F := by
          rw [ENNReal.mul_inv_cancel hc2_ne0 ENNReal.coe_ne_top, one_mul,
            ← ENNReal.ofReal_mul (by norm_num), show (3 : ℝ) * (1 / 3) = 1 by norm_num,
            ENNReal.ofReal_one, one_mul]
      _ = (c2 : ℝ≥0∞) * ENNReal.ofReal 3 *
          (ENNReal.ofReal (1 / 3) * (c2 : ℝ≥0∞)⁻¹ * μH[(2 : ℝ)] F) := by ring
  exact ⟨hQ_poly, h0_int, hfaces_eq, hncard, harea_vol⟩

/-! ## Part 3: 1D, 2D, and 3D Brunn-Minkowski Inequality and Equality Case -/

/-- Measure-preserving equivalence `E2 ≃ᵐ ℝ × ℝ`. -/
noncomputable def frame2MeasEquiv : E2 ≃ᵐ ℝ × ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow

lemma frame2MeasEquiv_apply (w : E2) : frame2MeasEquiv w = (w 0, w 1) := rfl

lemma frame2MeasEquiv_symm_apply (p : ℝ × ℝ) :
    frame2MeasEquiv.symm p = WithLp.toLp 2 ![p.1, p.2] := by
  ext i; fin_cases i <;> rfl

lemma volume_preserving_frame2MeasEquiv :
    MeasurePreserving frame2MeasEquiv volume (volume.prod volume) := by
  unfold frame2MeasEquiv
  exact (volume_preserving_finTwoArrow ℝ).comp
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2))

/-- Any nonempty compact convex subset of `ℝ` is a closed interval `Icc (sInf S) (sSup S)`. -/
lemma compact_convex_real_eq_Icc {S : Set ℝ} (hcomp : IsCompact S) (hconv : Convex ℝ S)
    (hne : S.Nonempty) : S = Icc (sInf S) (sSup S) := by
  have hbd_below : BddBelow S := hcomp.bddBelow
  have hbd_above : BddAbove S := hcomp.bddAbove
  have hinf : sInf S ∈ S := hcomp.isClosed.csInf_mem hne hbd_below
  have hsup : sSup S ∈ S := hcomp.isClosed.csSup_mem hne hbd_above
  apply Subset.antisymm
  · intro x hx
    exact ⟨csInf_le hbd_below hx, le_csSup hbd_above hx⟩
  · exact hconv.ordConnected.out hinf hsup

/-- 1D Brunn-Minkowski inequality for nonempty compact convex subsets of `ℝ`. -/
lemma bm_1d {S T : Set ℝ} (hSc : IsCompact S) (hSv : Convex ℝ S) (hSn : S.Nonempty)
    (hTc : IsCompact T) (hTv : Convex ℝ T) (hTn : T.Nonempty)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a * volume.real S + b * volume.real T ≤ volume.real (a • S + b • T) := by
  set s₀ := sInf S
  set s₁ := sSup S
  set t₀ := sInf T
  set t₁ := sSup T
  have hSeq : S = Icc s₀ s₁ := compact_convex_real_eq_Icc hSc hSv hSn
  have hTeq : T = Icc t₀ t₁ := compact_convex_real_eq_Icc hTc hTv hTn
  have hs01 : s₀ ≤ s₁ := le_csSup hSc.bddAbove (hSc.isClosed.csInf_mem hSn hSc.bddBelow)
  have ht01 : t₀ ≤ t₁ := le_csSup hTc.bddAbove (hTc.isClosed.csInf_mem hTn hTc.bddBelow)
  have hsub : Icc (a * s₀ + b * t₀) (a * s₁ + b * t₁) ⊆ a • S + b • T := by
    intro z ⟨hz1, hz2⟩
    set L : ℝ := a * (s₁ - s₀) + b * (t₁ - t₀)
    by_cases hL0 : L = 0
    · have hz_eq : z = a * s₀ + b * t₀ := by linarith
      refine ⟨a * s₀, ⟨s₀, hSeq ▸ left_mem_Icc.mpr hs01, rfl⟩,
        b * t₀, ⟨t₀, hTeq ▸ left_mem_Icc.mpr ht01, rfl⟩, hz_eq.symm⟩
    · have hLpos : 0 < L := lt_of_le_of_ne (by nlinarith) (Ne.symm hL0)
      set θ : ℝ := (z - (a * s₀ + b * t₀)) / L
      have hθ0 : 0 ≤ θ := div_nonneg (by linarith) hLpos.le
      have hθ1 : θ ≤ 1 := (div_le_one hLpos).mpr (by linarith)
      set x : ℝ := (1 - θ) * s₀ + θ * s₁
      set y : ℝ := (1 - θ) * t₀ + θ * t₁
      have hxS : x ∈ S := by rw [hSeq]; exact ⟨by nlinarith, by nlinarith⟩
      have hyT : y ∈ T := by rw [hTeq]; exact ⟨by nlinarith, by nlinarith⟩
      refine ⟨a * x, ⟨x, hxS, rfl⟩, b * y, ⟨y, hyT, rfl⟩, ?_⟩
      have hθL : θ * L = z - (a * s₀ + b * t₀) := div_mul_cancel₀ _ hLpos.ne'
      dsimp only [x, y, L] at hθL ⊢
      linarith
  have hcomp_sum : IsCompact (a • S + b • T) :=
    (hSc.image (continuous_const_smul a)).add (hTc.image (continuous_const_smul b))
  have hle : volume.real (Icc (a * s₀ + b * t₀) (a * s₁ + b * t₁)) ≤
      volume.real (a • S + b • T) :=
    measureReal_mono hsub hcomp_sum.measure_lt_top.ne
  rw [Real.volume_real_Icc_of_le (by nlinarith)] at hle
  have hvolS : volume.real S = s₁ - s₀ := by rw [hSeq, Real.volume_real_Icc_of_le hs01]
  have hvolT : volume.real T = t₁ - t₀ := by rw [hTeq, Real.volume_real_Icc_of_le ht01]
  rw [hvolS, hvolT]
  linarith

/-- A nonnegative concave function on `[x₀, x₁]` with positive integral is strictly positive on `(x₀, x₁)`. -/
lemma concave_pos_of_integral_pos {x₀ x₁ : ℝ} (h01 : x₀ < x₁) {f : ℝ → ℝ}
    (hconc : ConcaveOn ℝ (Icc x₀ x₁) f) (hnn : ∀ x ∈ Icc x₀ x₁, 0 ≤ f x)
    (hpos : 0 < ∫ x in x₀..x₁, f x) : ∀ x ∈ Ioo x₀ x₁, 0 < f x := by
  intro x hx
  by_contra hle
  push Not at hle
  have hfx0 : f x = 0 := le_antisymm hle (hnn x (Ioo_subset_Icc_self hx))
  have hzero : ∀ u ∈ Ioo x₀ x₁, f u = 0 := by
    intro u hu
    rcases lt_trichotomy u x with hux | rfl | hxu
    · set a : ℝ := (x₁ - x) / (x₁ - u)
      set b : ℝ := (x - u) / (x₁ - u)
      have hden : 0 < x₁ - u := by linarith [hu.2]
      have ha : 0 < a := div_pos (by linarith [hx.2]) hden
      have hb : 0 ≤ b := div_nonneg (by linarith) hden.le
      have hab : a + b = 1 := by simp only [a, b]; field_simp [hden.ne']; ring
      have hcomb : a • u + b • x₁ = x := by
        simp only [smul_eq_mul, a, b]; field_simp [hden.ne']; ring
      have hc := hconc.2 (Ioo_subset_Icc_self hu) (right_mem_Icc.mpr h01.le) ha.le hb hab
      rw [hcomb, hfx0] at hc
      have hfx1 : 0 ≤ f x₁ := hnn x₁ (right_mem_Icc.mpr h01.le)
      have hfu : 0 ≤ f u := hnn u (Ioo_subset_Icc_self hu)
      simp only [smul_eq_mul] at hc
      nlinarith
    · exact hfx0
    · set a : ℝ := (u - x) / (u - x₀)
      set b : ℝ := (x - x₀) / (u - x₀)
      have hden : 0 < u - x₀ := by linarith [hu.1]
      have ha : 0 ≤ a := div_nonneg (by linarith) hden.le
      have hb : 0 < b := div_pos (by linarith [hx.1]) hden
      have hab : a + b = 1 := by simp only [a, b]; field_simp [hden.ne']; ring
      have hcomb : a • x₀ + b • u = x := by
        simp only [smul_eq_mul, a, b]; field_simp [hden.ne']; ring
      have hc := hconc.2 (left_mem_Icc.mpr h01.le) (Ioo_subset_Icc_self hu) ha hb.le hab
      rw [hcomb, hfx0] at hc
      have hfx0' : 0 ≤ f x₀ := hnn x₀ (left_mem_Icc.mpr h01.le)
      have hfu : 0 ≤ f u := hnn u (Ioo_subset_Icc_self hu)
      simp only [smul_eq_mul] at hc
      nlinarith
  have hint0 : ∫ t in x₀..x₁, f t = 0 := by
    rw [intervalIntegral.integral_of_le h01.le, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_eq_zero_of_forall_eq_zero hzero
  linarith

/-- Quantile inverse construction for a positive continuous density integrating to `1` on `[x₀, x₁]`. -/
lemma exists_quantile_inverse {x₀ x₁ : ℝ} (h01 : x₀ < x₁) {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Ioo x₀ x₁)) (hf_pos : ∀ x ∈ Ioo x₀ x₁, 0 < f x)
    (hf_int : IntegrableOn f (Icc x₀ x₁)) (hf_tot : ∫ x in x₀..x₁, f x = 1) :
    ∃ a : ℝ → ℝ, a 0 = x₀ ∧ a 1 = x₁ ∧
      StrictMonoOn a (Icc 0 1) ∧ ContinuousOn a (Icc 0 1) ∧
      (∀ s ∈ Ioo 0 1, a s ∈ Ioo x₀ x₁) ∧
      (∀ s ∈ Ioo 0 1, HasDerivAt a (f (a s))⁻¹ s) := by
  let F : ℝ → ℝ := fun x => ∫ t in x₀..x, f t
  have hF0 : F x₀ = 0 := intervalIntegral.integral_same
  have hF1 : F x₁ = 1 := hf_tot
  have hf_ii : IntervalIntegrable f volume x₀ x₁ :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le h01.le).mpr hf_int
  have hF_cont : ContinuousOn F (Icc x₀ x₁) := by
    have h := intervalIntegral.continuousOn_primitive_interval (a := x₀) (b := x₁) (μ := volume)
      (by rw [uIcc_of_le h01.le]; exact hf_int)
    rwa [uIcc_of_le h01.le] at h
  have hF_deriv : ∀ x ∈ Ioo x₀ x₁, HasDerivAt F (f x) x := by
    intro x hx
    have hmem : x ∈ uIcc x₀ x₁ := by rw [uIcc_of_le h01.le]; exact Ioo_subset_Icc_self hx
    have hxx0 : IntervalIntegrable f volume x₀ x :=
      hf_ii.mono_set (uIcc_subset_uIcc left_mem_uIcc hmem)
    have hca : ContinuousAt f x := hf_cont.continuousAt (Ioo_mem_nhds hx.1 hx.2)
    have hmeas_at : StronglyMeasurableAtFilter f (𝓝 x) volume := by
      simpa [isOpen_Ioo.nhdsWithin_eq hx] using
        hf_cont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Ioo x
    exact intervalIntegral.integral_hasDerivAt_right hxx0 hmeas_at hca
  have hF_mono : StrictMonoOn F (Icc x₀ x₁) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc x₀ x₁) hF_cont
    intro x hx
    rw [interior_Icc] at hx
    rw [(hF_deriv x hx).deriv]
    exact hf_pos x hx
  have hF_surj : Icc (0 : ℝ) 1 ⊆ F '' Icc x₀ x₁ := by
    rw [← hF0, ← hF1]
    exact intermediate_value_Icc h01.le hF_cont
  have hex_pre : ∀ s ∈ Icc (0 : ℝ) 1, ∃ x ∈ Icc x₀ x₁, F x = s := fun s hs => hF_surj hs
  let a : ℝ → ℝ := fun s =>
    if hs : s ∈ Icc (0 : ℝ) 1 then (hex_pre s hs).choose else x₀
  have ha_mem_Icc : ∀ s ∈ Icc (0 : ℝ) 1, a s ∈ Icc x₀ x₁ := fun s hs => by
    simp only [a, dif_pos hs]; exact (hex_pre s hs).choose_spec.1
  have hFa : ∀ s ∈ Icc (0 : ℝ) 1, F (a s) = s := fun s hs => by
    simp only [a, dif_pos hs]; exact (hex_pre s hs).choose_spec.2
  have ha0 : a 0 = x₀ :=
    hF_mono.injOn (ha_mem_Icc 0 (left_mem_Icc.mpr zero_le_one)) (left_mem_Icc.mpr h01.le)
      (by rw [hFa 0 (left_mem_Icc.mpr zero_le_one), hF0])
  have ha1 : a 1 = x₁ :=
    hF_mono.injOn (ha_mem_Icc 1 (right_mem_Icc.mpr zero_le_one)) (right_mem_Icc.mpr h01.le)
      (by rw [hFa 1 (right_mem_Icc.mpr zero_le_one), hF1])
  have ha_mono : StrictMonoOn a (Icc 0 1) := by
    intro s hs t ht hst
    by_contra hle
    push Not at hle
    have hFle : F (a t) ≤ F (a s) := hF_mono.monotoneOn (ha_mem_Icc t ht) (ha_mem_Icc s hs) hle
    rw [hFa t ht, hFa s hs] at hFle
    linarith
  have ha_Ioo : ∀ s ∈ Ioo (0 : ℝ) 1, a s ∈ Ioo x₀ x₁ := by
    intro s hs
    rw [← ha0, ← ha1]
    exact ⟨ha_mono (left_mem_Icc.mpr zero_le_one) (Ioo_subset_Icc_self hs) hs.1,
      ha_mono (Ioo_subset_Icc_self hs) (right_mem_Icc.mpr zero_le_one) hs.2⟩
  have ha_cont : ContinuousOn a (Icc 0 1) := by
    rw [Metric.continuousOn_iff]
    intro s hs ε hε
    rcases eq_or_lt_of_le hs.1 with rfl | hs0
    · set x' : ℝ := min (x₀ + ε / 2) ((x₀ + x₁) / 2)
      have hx'_mem : x' ∈ Icc x₀ x₁ := ⟨le_min (by linarith) (by linarith), (min_le_right _ _).trans (by linarith)⟩
      have hx'_gt : x₀ < x' := lt_min (by linarith) (by linarith)
      have hδ : 0 < F x' := by rw [← hF0]; exact hF_mono (left_mem_Icc.mpr h01.le) hx'_mem hx'_gt
      refine ⟨F x', hδ, fun t ht hdist => ?_⟩
      rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1] at hdist
      have hlt : a t < x' := by
        by_contra hge; push Not at hge
        have := hF_mono.monotoneOn hx'_mem (ha_mem_Icc t ht) hge
        rw [hFa t ht] at this; linarith
      have hge0 : x₀ ≤ a t := (ha_mem_Icc t ht).1
      rw [ha0, Real.dist_eq, abs_of_nonneg (by linarith)]
      have : x' ≤ x₀ + ε / 2 := min_le_left _ _
      linarith
    · rcases eq_or_lt_of_le hs.2 with rfl | hs1
      · set x' : ℝ := max (x₁ - ε / 2) ((x₀ + x₁) / 2)
        have hx'_mem : x' ∈ Icc x₀ x₁ := ⟨(by linarith : x₀ ≤ (x₀ + x₁) / 2).trans (le_max_right _ _),
          max_le (by linarith) (by linarith)⟩
        have hx'_lt : x' < x₁ := max_lt (by linarith) (by linarith)
        have hδ : 0 < 1 - F x' := by
          have := hF_mono hx'_mem (right_mem_Icc.mpr h01.le) hx'_lt
          rw [hF1] at this; linarith
        refine ⟨1 - F x', hδ, fun t ht hdist => ?_⟩
        rw [Real.dist_eq, abs_of_nonpos (by linarith [ht.2])] at hdist
        have hgt : x' < a t := by
          by_contra hle; push Not at hle
          have := hF_mono.monotoneOn (ha_mem_Icc t ht) hx'_mem hle
          rw [hFa t ht] at this; linarith
        have hle1 : a t ≤ x₁ := (ha_mem_Icc t ht).2
        rw [ha1, Real.dist_eq, abs_of_nonpos (by linarith)]
        have : x₁ - ε / 2 ≤ x' := le_max_left _ _
        linarith
      · have has := ha_Ioo s ⟨hs0, hs1⟩
        set xl : ℝ := max (a s - ε / 2) ((x₀ + a s) / 2)
        set xr : ℝ := min (a s + ε / 2) ((a s + x₁) / 2)
        have hxl_mem : xl ∈ Icc x₀ x₁ :=
          ⟨(by linarith [has.1] : x₀ ≤ (x₀ + a s) / 2).trans (le_max_right _ _),
            max_le (by linarith [has.2]) (by linarith [has.2])⟩
        have hxr_mem : xr ∈ Icc x₀ x₁ :=
          ⟨le_min (by linarith [has.1]) (by linarith [has.1]),
            (min_le_right _ _).trans (by linarith [has.2])⟩
        have hxl_lt : xl < a s := max_lt (by linarith) (by linarith [has.1])
        have hxr_gt : a s < xr := lt_min (by linarith) (by linarith [has.2])
        have hFl : F xl < s := by
          rw [← hFa s hs]; exact hF_mono hxl_mem (ha_mem_Icc s hs) hxl_lt
        have hFr : s < F xr := by
          rw [← hFa s hs]; exact hF_mono (ha_mem_Icc s hs) hxr_mem hxr_gt
        refine ⟨min (s - F xl) (F xr - s), lt_min (by linarith) (by linarith), fun t ht hdist => ?_⟩
        rw [Real.dist_eq, abs_lt] at hdist
        have ht1 : F xl < t := by linarith [min_le_left (s - F xl) (F xr - s)]
        have ht2 : t < F xr := by linarith [min_le_right (s - F xl) (F xr - s)]
        have hat_gt : xl < a t := by
          by_contra hle; push Not at hle
          have := hF_mono.monotoneOn (ha_mem_Icc t ht) hxl_mem hle
          rw [hFa t ht] at this; linarith
        have hat_lt : a t < xr := by
          by_contra hge; push Not at hge
          have := hF_mono.monotoneOn hxr_mem (ha_mem_Icc t ht) hge
          rw [hFa t ht] at this; linarith
        rw [Real.dist_eq, abs_lt]
        have h1 : a s - ε / 2 ≤ xl := le_max_left _ _
        have h2 : xr ≤ a s + ε / 2 := min_le_left _ _
        constructor <;> linarith
  have ha_deriv : ∀ s ∈ Ioo (0 : ℝ) 1, HasDerivAt a (f (a s))⁻¹ s := by
    intro s hs
    exact (hF_deriv (a s) (ha_Ioo s hs)).of_local_left_inverse
      (ha_cont.continuousAt (Icc_mem_nhds hs.1 hs.2))
      (hf_pos (a s) (ha_Ioo s hs)).ne'
      (Filter.eventually_of_mem (Icc_mem_nhds hs.1 hs.2) fun t ht => hFa t ht)
  exact ⟨a, ha0, ha1, ha_mono, ha_cont, ha_Ioo, ha_deriv⟩

/-- Core weighted quantile inequality for 2D Brunn-Minkowski (`p = 1`). -/
lemma quantile_ineq_2d {x₀ x₁ y₀ y₁ t : ℝ} (hx01 : x₀ < x₁) (hy01 : y₀ < y₁)
    (ht0 : 0 < t) (ht1 : t < 1) {f g h : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Ioo x₀ x₁)) (hf_pos : ∀ x ∈ Ioo x₀ x₁, 0 < f x)
    (hf_int : IntegrableOn f (Icc x₀ x₁)) (hf_tot : ∫ x in x₀..x₁, f x = 1)
    (hg_cont : ContinuousOn g (Ioo y₀ y₁)) (hg_pos : ∀ y ∈ Ioo y₀ y₁, 0 < g y)
    (hg_int : IntegrableOn g (Icc y₀ y₁)) (hg_tot : ∫ y in y₀..y₁, g y = 1)
    (hh_nn : ∀ z, 0 ≤ h z)
    (hh_int : IntegrableOn h (Icc ((1 - t) * x₀ + t * y₀) ((1 - t) * x₁ + t * y₁)))
    (hpt : ∀ x ∈ Ioo x₀ x₁, ∀ y ∈ Ioo y₀ y₁,
      (1 - t) * f x + t * g y ≤ h ((1 - t) * x + t * y)) :
    1 ≤ ∫ z in ((1 - t) * x₀ + t * y₀)..((1 - t) * x₁ + t * y₁), h z := by
  obtain ⟨a, ha0, ha1, ha_mono, ha_cont, ha_Ioo, ha_deriv⟩ :=
    exists_quantile_inverse hx01 hf_cont hf_pos hf_int hf_tot
  obtain ⟨b, hb0, hb1, hb_mono, hb_cont, hb_Ioo, hb_deriv⟩ :=
    exists_quantile_inverse hy01 hg_cont hg_pos hg_int hg_tot
  let c : ℝ → ℝ := fun s => (1 - t) * a s + t * b s
  let c' : ℝ → ℝ := fun s => (1 - t) * (f (a s))⁻¹ + t * (g (b s))⁻¹
  have hc_cont : ContinuousOn c (Icc 0 1) :=
    (continuousOn_const.mul ha_cont).add (continuousOn_const.mul hb_cont)
  have hc_deriv : ∀ s ∈ Ioo (0 : ℝ) 1, HasDerivAt c (c' s) s := fun s hs =>
    ((ha_deriv s hs).const_mul (1 - t)).add ((hb_deriv s hs).const_mul t)
  have hc'_pos : ∀ s ∈ Ioo (0 : ℝ) 1, 0 < c' s := fun s hs =>
    add_pos (mul_pos (by linarith) (inv_pos.mpr (hf_pos _ (ha_Ioo s hs))))
      (mul_pos ht0 (inv_pos.mpr (hg_pos _ (hb_Ioo s hs))))
  have hbd_eps : ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
      1 - 2 * ε ≤ ∫ z in ((1 - t) * x₀ + t * y₀)..((1 - t) * x₁ + t * y₁), h z := by
    intro ε hε0 hε1
    have hεle : ε ≤ 1 - ε := by linarith
    have hsub01 : Icc ε (1 - ε) ⊆ Icc 0 1 := fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hsubIoo : Ioo ε (1 - ε) ⊆ Ioo 0 1 := fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hchg : ∫ s in ε..(1 - ε), h (c s) * c' s = ∫ z in (c ε)..(c (1 - ε)), h z := by
      have h1 := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg (a := ε) (b := 1 - ε)
        (f := c) (f' := c') (g := h)
        (by rw [uIcc_of_le hεle]; exact hc_cont.mono hsub01)
        (fun s hs => by rw [min_eq_left hεle, max_eq_right hεle] at hs; exact hc_deriv s (hsubIoo hs))
        (fun s hs => by rw [min_eq_left hεle, max_eq_right hεle] at hs; exact (hc'_pos s (hsubIoo hs)).le)
      exact h1
    have hc_le1 : (1 - t) * x₀ + t * y₀ ≤ c ε := by
      dsimp only [c]; rw [← ha0, ← hb0]
      have h1 := ha_mono.monotoneOn (left_mem_Icc.mpr zero_le_one) (hsub01 (left_mem_Icc.mpr hεle)) hε0.le
      have h2 := hb_mono.monotoneOn (left_mem_Icc.mpr zero_le_one) (hsub01 (left_mem_Icc.mpr hεle)) hε0.le
      nlinarith
    have hc_le2 : c ε ≤ c (1 - ε) := by
      dsimp only [c]
      have h1 := ha_mono.monotoneOn (hsub01 (left_mem_Icc.mpr hεle)) (hsub01 (right_mem_Icc.mpr hεle)) hεle
      have h2 := hb_mono.monotoneOn (hsub01 (left_mem_Icc.mpr hεle)) (hsub01 (right_mem_Icc.mpr hεle)) hεle
      nlinarith
    have hc_le3 : c (1 - ε) ≤ (1 - t) * x₁ + t * y₁ := by
      dsimp only [c]; rw [← ha1, ← hb1]
      have h1 := ha_mono.monotoneOn (hsub01 (right_mem_Icc.mpr hεle)) (right_mem_Icc.mpr zero_le_one) (by linarith)
      have h2 := hb_mono.monotoneOn (hsub01 (right_mem_Icc.mpr hεle)) (right_mem_Icc.mpr zero_le_one) (by linarith)
      nlinarith
    have hhi_sub : IntervalIntegrable h volume (c ε) (c (1 - ε)) :=
      ((intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith : (1 - t) * x₀ + t * y₀ ≤ (1 - t) * x₁ + t * y₁)).mpr hh_int).mono_set
        (by rw [uIcc_of_le hc_le2, uIcc_of_le (by linarith)]; exact Icc_subset_Icc hc_le1 hc_le3)
    have hint_lhs : IntervalIntegrable (fun s => h (c s) * c' s) volume ε (1 - ε) :=
      (intervalIntegral.integrable_comp_mul_deriv_iff_of_deriv_nonneg (a := ε) (b := 1 - ε)
        (f := c) (f' := c') (g := h)
        (by rw [uIcc_of_le hεle]; exact hc_cont.mono hsub01)
        (fun s hs => by rw [min_eq_left hεle, max_eq_right hεle] at hs; exact hc_deriv s (hsubIoo hs))
        (fun s hs => by rw [min_eq_left hεle, max_eq_right hεle] at hs; exact (hc'_pos s (hsubIoo hs)).le)).mpr hhi_sub
    have hge1 : ∀ s ∈ Ioo ε (1 - ε), (1 : ℝ) ≤ h (c s) * c' s := by
      intro s hs
      have hs01 := hsubIoo hs
      have hfa := hf_pos _ (ha_Ioo s hs01)
      have hgb := hg_pos _ (hb_Ioo s hs01)
      have h1 := hpt (a s) (ha_Ioo s hs01) (b s) (hb_Ioo s hs01)
      have h2 : (1 : ℝ) ≤ ((1 - t) * f (a s) + t * g (b s)) * c' s := by
        have hid : ((1 - t) * f (a s) + t * g (b s)) * c' s - 1 =
            t * (1 - t) * (f (a s) - g (b s)) ^ 2 / (f (a s) * g (b s)) := by
          dsimp only [c']; field_simp [hfa.ne', hgb.ne']; ring
        have hnn_rhs : 0 ≤ t * (1 - t) * (f (a s) - g (b s)) ^ 2 / (f (a s) * g (b s)) := by
          have : 0 ≤ 1 - t := by linarith
          positivity
        linarith
      exact h2.trans (mul_le_mul_of_nonneg_right h1 (hc'_pos s hs01).le)
    have hmono1 : ∫ _ in ε..(1 - ε), (1 : ℝ) ≤ ∫ s in ε..(1 - ε), h (c s) * c' s := by
      rw [intervalIntegral.integral_of_le hεle, intervalIntegral.integral_of_le hεle,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      refine setIntegral_mono_on (integrableOn_const (by simp))
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le hεle).mp hint_lhs)
        measurableSet_Ioo hge1
    have h1val : ∫ _ in ε..(1 - ε), (1 : ℝ) = 1 - 2 * ε := by
      simp; ring
    have hmono2 : ∫ z in (c ε)..(c (1 - ε)), h z ≤
        ∫ z in ((1 - t) * x₀ + t * y₀)..((1 - t) * x₁ + t * y₁), h z := by
      rw [intervalIntegral.integral_of_le hc_le2,
        intervalIntegral.integral_of_le (by linarith : (1 - t) * x₀ + t * y₀ ≤ (1 - t) * x₁ + t * y₁)]
      exact setIntegral_mono_set
        (hh_int.mono_set Ioc_subset_Icc_self)
        (Filter.Eventually.of_forall hh_nn)
        (Filter.Eventually.of_forall (Ioc_subset_Ioc hc_le1 hc_le3))
    linarith [h1val, hmono1, hchg, hmono2]
  by_contra hlt
  push Not at hlt
  set I : ℝ := ∫ z in ((1 - t) * x₀ + t * y₀)..((1 - t) * x₁ + t * y₁), h z
  set ε : ℝ := min ((1 - I) / 4) (1 / 4)
  have h1 := hbd_eps ε (lt_min (by linarith) (by norm_num)) ((min_le_right _ _).trans_lt (by norm_num))
  have h2 : ε ≤ (1 - I) / 4 := min_le_left _ _
  linarith

/-- A nonnegative function with concave square root and positive integral on `[x₀, x₁]` is strictly positive on `(x₀, x₁)`. -/
lemma sqrt_concave_pos_of_integral_pos {x₀ x₁ : ℝ} (h01 : x₀ < x₁) {f : ℝ → ℝ}
    (hconc : ConcaveOn ℝ (Icc x₀ x₁) (fun x => Real.sqrt (f x))) (hnn : ∀ x, 0 ≤ f x)
    (hpos : 0 < ∫ x in x₀..x₁, f x) : ∀ x ∈ Ioo x₀ x₁, 0 < f x := by
  intro x hx
  suffices h : 0 < Real.sqrt (f x) from Real.sqrt_pos.mp h
  by_contra hle; push Not at hle
  have hfx0 : Real.sqrt (f x) = 0 := le_antisymm hle (Real.sqrt_nonneg _)
  have hzero : ∀ u ∈ Ioo x₀ x₁, f u = 0 := by
    intro u hu
    have hsu0 : Real.sqrt (f u) = 0 := by
      rcases lt_trichotomy u x with hux | rfl | hxu
      · set c1 : ℝ := (x₁ - x) / (x₁ - u)
        set c2' : ℝ := (x - u) / (x₁ - u)
        have hden : 0 < x₁ - u := by linarith [hu.2]
        have hc1 : 0 < c1 := div_pos (by linarith [hx.2]) hden
        have hc2' : 0 ≤ c2' := div_nonneg (by linarith) hden.le
        have hc12 : c1 + c2' = 1 := by simp only [c1, c2']; field_simp [hden.ne']; ring
        have hcomb : c1 • u + c2' • x₁ = x := by simp only [smul_eq_mul, c1, c2']; field_simp [hden.ne']; ring
        have hc := hconc.2 (Ioo_subset_Icc_self hu) (right_mem_Icc.mpr h01.le) hc1.le hc2' hc12
        dsimp only at hc; rw [hcomb, hfx0] at hc; simp only [smul_eq_mul] at hc
        nlinarith [Real.sqrt_nonneg (f u), Real.sqrt_nonneg (f x₁)]
      · exact hfx0
      · set c1 : ℝ := (u - x) / (u - x₀)
        set c2' : ℝ := (x - x₀) / (u - x₀)
        have hden : 0 < u - x₀ := by linarith [hu.1]
        have hc1 : 0 ≤ c1 := div_nonneg (by linarith) hden.le
        have hc2' : 0 < c2' := div_pos (by linarith [hx.1]) hden
        have hc12 : c1 + c2' = 1 := by simp only [c1, c2']; field_simp [hden.ne']; ring
        have hcomb : c1 • x₀ + c2' • u = x := by simp only [smul_eq_mul, c1, c2']; field_simp [hden.ne']; ring
        have hc := hconc.2 (left_mem_Icc.mpr h01.le) (Ioo_subset_Icc_self hu) hc1 hc2'.le hc12
        dsimp only at hc; rw [hcomb, hfx0] at hc; simp only [smul_eq_mul] at hc
        nlinarith [Real.sqrt_nonneg (f u), Real.sqrt_nonneg (f x₀)]
    have hsq : (Real.sqrt (f u)) ^ 2 = 0 := by rw [hsu0]; ring
    rwa [Real.sq_sqrt (hnn u)] at hsq
  have hint0 : ∫ t in x₀..x₁, f t = 0 := by
    rw [intervalIntegral.integral_of_le h01.le, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_eq_zero_of_forall_eq_zero hzero
  linarith

/-- First-moment difference identity for two quantile inverses differing by a constant `C`. -/
lemma quantile_moment_diff {x₀ x₁ y₀ y₁ C : ℝ} (hx01 : x₀ < x₁) (hy01 : y₀ < y₁)
    {f g a b : ℝ → ℝ}
    (hf_pos : ∀ x ∈ Ioo x₀ x₁, 0 < f x) (hf_int : IntegrableOn f (Icc x₀ x₁))
    (hg_pos : ∀ y ∈ Ioo y₀ y₁, 0 < g y) (hg_int : IntegrableOn g (Icc y₀ y₁))
    (ha0 : a 0 = x₀) (ha1 : a 1 = x₁) (ha_cont : ContinuousOn a (Icc 0 1))
    (ha_Ioo : ∀ s ∈ Ioo 0 1, a s ∈ Ioo x₀ x₁) (ha_deriv : ∀ s ∈ Ioo 0 1, HasDerivAt a (f (a s))⁻¹ s)
    (hb0 : b 0 = y₀) (hb1 : b 1 = y₁) (hb_cont : ContinuousOn b (Icc 0 1))
    (hb_Ioo : ∀ s ∈ Ioo 0 1, b s ∈ Ioo y₀ y₁) (hb_deriv : ∀ s ∈ Ioo 0 1, HasDerivAt b (g (b s))⁻¹ s)
    (hdiff : ∀ s ∈ Icc (0 : ℝ) 1, a s - b s = C) :
    x₁ - y₁ = (∫ x in x₀..x₁, x * f x) - (∫ y in y₀..y₁, y * g y) := by
  have hx1y1 : x₁ - y₁ = C := by
    rw [← ha1, ← hb1]; exact hdiff 1 (right_mem_Icc.mpr zero_le_one)
  have hxf_ii : IntervalIntegrable (fun x => x * f x) volume x₀ x₁ :=
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hx01.le).mpr hf_int).continuousOn_mul
      (by rw [uIcc_of_le hx01.le]; exact continuousOn_id)
  have hyg_ii : IntervalIntegrable (fun y => y * g y) volume y₀ y₁ :=
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hy01.le).mpr hg_int).continuousOn_mul
      (by rw [uIcc_of_le hy01.le]; exact continuousOn_id)
  let Mf : ℝ → ℝ := fun u => ∫ x in x₀..u, x * f x
  let Mg : ℝ → ℝ := fun u => ∫ y in y₀..u, y * g y
  have hMf_cont : ContinuousOn Mf (Icc x₀ x₁) := by
    have h := intervalIntegral.continuousOn_primitive_interval (a := x₀) (b := x₁) (μ := volume)
      (by rw [uIcc_of_le hx01.le]; exact (intervalIntegrable_iff_integrableOn_Icc_of_le hx01.le).mp hxf_ii)
    rwa [uIcc_of_le hx01.le] at h
  have hMg_cont : ContinuousOn Mg (Icc y₀ y₁) := by
    have h := intervalIntegral.continuousOn_primitive_interval (a := y₀) (b := y₁) (μ := volume)
      (by rw [uIcc_of_le hy01.le]; exact (intervalIntegrable_iff_integrableOn_Icc_of_le hy01.le).mp hyg_ii)
    rwa [uIcc_of_le hy01.le] at h
  have hstep_n : ∀ n : ℕ,
      let ε : ℝ := 1 / ((n : ℝ) + 3)
      (Mf (a (1 - ε)) - Mf (a ε)) - (Mg (b (1 - ε)) - Mg (b ε)) = C * (1 - 2 * ε) := by
    intro n
    set ε : ℝ := 1 / ((n : ℝ) + 3)
    have hε0 : 0 < ε := by positivity
    have hε1 : ε < 1 / 2 := by
      dsimp only [ε]; rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have hεle : ε ≤ 1 - ε := by linarith
    have hsub01 : Icc ε (1 - ε) ⊆ Icc 0 1 := fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hsubIoo : Ioo ε (1 - ε) ⊆ Ioo 0 1 := fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hMf_eq : Mf (a (1 - ε)) - Mf (a ε) = ∫ x in (a ε)..(a (1 - ε)), x * f x := by
      dsimp only [Mf]
      have h1 : IntervalIntegrable (fun x => x * f x) volume x₀ (a ε) :=
        hxf_ii.mono_set (uIcc_subset_uIcc left_mem_uIcc
          (by rw [uIcc_of_le hx01.le]; exact Ioo_subset_Icc_self (ha_Ioo ε ⟨hε0, by linarith⟩)))
      have h2 : IntervalIntegrable (fun x => x * f x) volume (a ε) (a (1 - ε)) :=
        hxf_ii.mono_set (uIcc_subset_uIcc
          (by rw [uIcc_of_le hx01.le]; exact Ioo_subset_Icc_self (ha_Ioo ε ⟨hε0, by linarith⟩))
          (by rw [uIcc_of_le hx01.le]; exact Ioo_subset_Icc_self (ha_Ioo (1 - ε) ⟨by linarith, by linarith⟩)))
      linarith [intervalIntegral.integral_add_adjacent_intervals h1 h2]
    have hMg_eq : Mg (b (1 - ε)) - Mg (b ε) = ∫ y in (b ε)..(b (1 - ε)), y * g y := by
      dsimp only [Mg]
      have h1 : IntervalIntegrable (fun y => y * g y) volume y₀ (b ε) :=
        hyg_ii.mono_set (uIcc_subset_uIcc left_mem_uIcc
          (by rw [uIcc_of_le hy01.le]; exact Ioo_subset_Icc_self (hb_Ioo ε ⟨hε0, by linarith⟩)))
      have h2 : IntervalIntegrable (fun y => y * g y) volume (b ε) (b (1 - ε)) :=
        hyg_ii.mono_set (uIcc_subset_uIcc
          (by rw [uIcc_of_le hy01.le]; exact Ioo_subset_Icc_self (hb_Ioo ε ⟨hε0, by linarith⟩))
          (by rw [uIcc_of_le hy01.le]; exact Ioo_subset_Icc_self (hb_Ioo (1 - ε) ⟨by linarith, by linarith⟩)))
      linarith [intervalIntegral.integral_add_adjacent_intervals h1 h2]
    have hch_a : ∫ x in (a ε)..(a (1 - ε)), x * f x = ∫ s in ε..(1 - ε), a s := by
      rw [← intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg (a := ε) (b := 1 - ε)
        (f := a) (f' := fun s => (f (a s))⁻¹) (g := fun x => x * f x)
        (by rw [uIcc_of_le hεle]; exact ha_cont.mono hsub01)
        (fun s hs => by rw [min_eq_left hεle, max_eq_right hεle] at hs; exact ha_deriv s (hsubIoo hs))
        (fun s hs => by rw [min_eq_left hεle, max_eq_right hεle] at hs; exact (inv_pos.mpr (hf_pos _ (ha_Ioo s (hsubIoo hs)))).le)]
      apply intervalIntegral.integral_congr
      intro s hs; rw [uIcc_of_le hεle] at hs
      have hfa := hf_pos _ (ha_Ioo s ⟨by linarith [hs.1], by linarith [hs.2]⟩)
      dsimp only [Function.comp_apply]; field_simp [hfa.ne']
    have hch_b : ∫ y in (b ε)..(b (1 - ε)), y * g y = ∫ s in ε..(1 - ε), b s := by
      rw [← intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg (a := ε) (b := 1 - ε)
        (f := b) (f' := fun s => (g (b s))⁻¹) (g := fun y => y * g y)
        (by rw [uIcc_of_le hεle]; exact hb_cont.mono hsub01)
        (fun s hs => by rw [min_eq_left hεle, max_eq_right hεle] at hs; exact hb_deriv s (hsubIoo hs))
        (fun s hs => by rw [min_eq_left hεle, max_eq_right hεle] at hs; exact (inv_pos.mpr (hg_pos _ (hb_Ioo s (hsubIoo hs)))).le)]
      apply intervalIntegral.integral_congr
      intro s hs; rw [uIcc_of_le hεle] at hs
      have hgb := hg_pos _ (hb_Ioo s ⟨by linarith [hs.1], by linarith [hs.2]⟩)
      dsimp only [Function.comp_apply]; field_simp [hgb.ne']
    dsimp only
    rw [hMf_eq, hMg_eq, hch_a, hch_b,
      ← intervalIntegral.integral_sub ((ha_cont.mono (by rw [uIcc_of_le hεle]; exact hsub01)).intervalIntegrable)
        ((hb_cont.mono (by rw [uIcc_of_le hεle]; exact hsub01)).intervalIntegrable)]
    have hcongr : ∫ s in ε..(1 - ε), (a s - b s) = ∫ _ in ε..(1 - ε), C := by
      apply intervalIntegral.integral_congr
      intro s hs; rw [uIcc_of_le hεle] at hs; exact hdiff s (hsub01 hs)
    rw [hcongr]; simp; ring
  have hε_lim0 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 3)) atTop (𝓝 0) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 2)).congr
      fun n => by dsimp; push_cast; ring
  have hε_lt1 : ∀ n : ℕ, (1 : ℝ) / ((n : ℝ) + 3) < 1 := fun n => by
    rw [div_lt_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hε_in0 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 3)) atTop (𝓝[Icc 0 1] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hε_lim0, Filter.Eventually.of_forall fun n => ⟨by positivity, (hε_lt1 n).le⟩⟩
  have hε_in1 : Tendsto (fun n : ℕ => 1 - (1 : ℝ) / ((n : ℝ) + 3)) atTop (𝓝[Icc 0 1] 1) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa using tendsto_const_nhds.sub hε_lim0,
      Filter.Eventually.of_forall fun n => ⟨by linarith [hε_lt1 n], by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 3) by positivity]⟩⟩
  have ha_lim0 : Tendsto (fun n : ℕ => a (1 / ((n : ℝ) + 3))) atTop (𝓝[Icc x₀ x₁] x₀) :=
    tendsto_nhdsWithin_iff.mpr ⟨ha0 ▸ (ha_cont 0 (left_mem_Icc.mpr zero_le_one)).tendsto.comp hε_in0,
      Filter.Eventually.of_forall fun n => Ioo_subset_Icc_self (ha_Ioo _ ⟨by positivity, hε_lt1 n⟩)⟩
  have ha_lim1 : Tendsto (fun n : ℕ => a (1 - 1 / ((n : ℝ) + 3))) atTop (𝓝[Icc x₀ x₁] x₁) :=
    tendsto_nhdsWithin_iff.mpr ⟨ha1 ▸ (ha_cont 1 (right_mem_Icc.mpr zero_le_one)).tendsto.comp hε_in1,
      Filter.Eventually.of_forall fun n => Ioo_subset_Icc_self (ha_Ioo _ ⟨by linarith [hε_lt1 n], by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 3) by positivity]⟩)⟩
  have hb_lim0 : Tendsto (fun n : ℕ => b (1 / ((n : ℝ) + 3))) atTop (𝓝[Icc y₀ y₁] y₀) :=
    tendsto_nhdsWithin_iff.mpr ⟨hb0 ▸ (hb_cont 0 (left_mem_Icc.mpr zero_le_one)).tendsto.comp hε_in0,
      Filter.Eventually.of_forall fun n => Ioo_subset_Icc_self (hb_Ioo _ ⟨by positivity, hε_lt1 n⟩)⟩
  have hb_lim1 : Tendsto (fun n : ℕ => b (1 - 1 / ((n : ℝ) + 3))) atTop (𝓝[Icc y₀ y₁] y₁) :=
    tendsto_nhdsWithin_iff.mpr ⟨hb1 ▸ (hb_cont 1 (right_mem_Icc.mpr zero_le_one)).tendsto.comp hε_in1,
      Filter.Eventually.of_forall fun n => Ioo_subset_Icc_self (hb_Ioo _ ⟨by linarith [hε_lt1 n], by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 3) by positivity]⟩)⟩
  have hL_lim : Tendsto (fun n : ℕ =>
      (Mf (a (1 - 1 / ((n : ℝ) + 3))) - Mf (a (1 / ((n : ℝ) + 3)))) -
      (Mg (b (1 - 1 / ((n : ℝ) + 3))) - Mg (b (1 / ((n : ℝ) + 3)))))
      atTop (𝓝 ((Mf x₁ - Mf x₀) - (Mg y₁ - Mg y₀))) :=
    (((hMf_cont x₁ (right_mem_Icc.mpr hx01.le)).tendsto.comp ha_lim1).sub
      ((hMf_cont x₀ (left_mem_Icc.mpr hx01.le)).tendsto.comp ha_lim0)).sub
    (((hMg_cont y₁ (right_mem_Icc.mpr hy01.le)).tendsto.comp hb_lim1).sub
      ((hMg_cont y₀ (left_mem_Icc.mpr hy01.le)).tendsto.comp hb_lim0))
  have hR_lim : Tendsto (fun n : ℕ => C * (1 - 2 * (1 / ((n : ℝ) + 3)))) atTop (𝓝 C) := by
    have h1 : Tendsto (fun n : ℕ => 1 - 2 * ((1 : ℝ) / ((n : ℝ) + 3))) atTop (𝓝 (1 - 2 * 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.mul hε_lim0)
    simpa using tendsto_const_nhds.mul h1
  have heq_fn : (fun n : ℕ =>
      (Mf (a (1 - 1 / ((n : ℝ) + 3))) - Mf (a (1 / ((n : ℝ) + 3)))) -
      (Mg (b (1 - 1 / ((n : ℝ) + 3))) - Mg (b (1 / ((n : ℝ) + 3))))) =
      (fun n : ℕ => C * (1 - 2 * (1 / ((n : ℝ) + 3)))) := funext hstep_n
  rw [heq_fn] at hL_lim
  have hCeq := tendsto_nhds_unique hR_lim hL_lim
  have hMf0 : Mf x₀ = 0 := intervalIntegral.integral_same
  have hMg0 : Mg y₀ = 0 := intervalIntegral.integral_same
  rw [hMf0, hMg0, sub_zero, sub_zero] at hCeq
  rw [hx1y1, hCeq]

/-- Core weighted quantile inequality + equality characterization for 3D Brunn-Minkowski (`p = 2`). -/
lemma quantile_ineq_3d {x₀ x₁ y₀ y₁ t : ℝ} (hx01 : x₀ < x₁) (hy01 : y₀ < y₁)
    (ht0 : 0 < t) (ht1 : t < 1) {f g h : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Ioo x₀ x₁)) (hf_pos : ∀ x ∈ Ioo x₀ x₁, 0 < f x)
    (hf_int : IntegrableOn f (Icc x₀ x₁)) (hf_tot : ∫ x in x₀..x₁, f x = 1)
    (hg_cont : ContinuousOn g (Ioo y₀ y₁)) (hg_pos : ∀ y ∈ Ioo y₀ y₁, 0 < g y)
    (hg_int : IntegrableOn g (Icc y₀ y₁)) (hg_tot : ∫ y in y₀..y₁, g y = 1)
    (hh_nn : ∀ z, 0 ≤ h z)
    (hh_int : IntegrableOn h (Icc ((1 - t) * x₀ + t * y₀) ((1 - t) * x₁ + t * y₁)))
    (hpt : ∀ x ∈ Ioo x₀ x₁, ∀ y ∈ Ioo y₀ y₁,
      ((1 - t) * Real.sqrt (f x) + t * Real.sqrt (g y)) ^ 2 ≤ h ((1 - t) * x + t * y)) :
    (1 ≤ ∫ z in ((1 - t) * x₀ + t * y₀)..((1 - t) * x₁ + t * y₁), h z) ∧
    (∫ z in ((1 - t) * x₀ + t * y₀)..((1 - t) * x₁ + t * y₁), h z = 1 →
      x₁ - y₁ = (∫ x in x₀..x₁, x * f x) - (∫ y in y₀..y₁, y * g y)) := by
  obtain ⟨a, ha0, ha1, ha_mono, ha_cont, ha_Ioo, ha_deriv⟩ :=
    exists_quantile_inverse hx01 hf_cont hf_pos hf_int hf_tot
  obtain ⟨b, hb0, hb1, hb_mono, hb_cont, hb_Ioo, hb_deriv⟩ :=
    exists_quantile_inverse hy01 hg_cont hg_pos hg_int hg_tot
  let c : ℝ → ℝ := fun s => (1 - t) * a s + t * b s
  let c' : ℝ → ℝ := fun s => (1 - t) * (f (a s))⁻¹ + t * (g (b s))⁻¹
  let exc : ℝ → ℝ := fun s =>
    (1 - t) * t * (Real.sqrt (f (a s)) - Real.sqrt (g (b s))) ^ 2 *
      ((1 - t) * Real.sqrt (f (a s)) * (Real.sqrt (f (a s)) + 2 * Real.sqrt (g (b s))) +
        t * Real.sqrt (g (b s)) * (2 * Real.sqrt (f (a s)) + Real.sqrt (g (b s)))) /
      (f (a s) * g (b s))
  have hc_cont : ContinuousOn c (Icc 0 1) :=
    (continuousOn_const.mul ha_cont).add (continuousOn_const.mul hb_cont)
  have hc_deriv : ∀ s ∈ Ioo (0 : ℝ) 1, HasDerivAt c (c' s) s := fun s hs =>
    ((ha_deriv s hs).const_mul (1 - t)).add ((hb_deriv s hs).const_mul t)
  have hc'_pos : ∀ s ∈ Ioo (0 : ℝ) 1, 0 < c' s := fun s hs =>
    add_pos (mul_pos (by linarith) (inv_pos.mpr (hf_pos _ (ha_Ioo s hs))))
      (mul_pos ht0 (inv_pos.mpr (hg_pos _ (hb_Ioo s hs))))
  have hexc_cont : ContinuousOn exc (Ioo 0 1) := by
    have hfa_c : ContinuousOn (fun s => f (a s)) (Ioo 0 1) :=
      hf_cont.comp (ha_cont.mono Ioo_subset_Icc_self) (fun s hs => ha_Ioo s hs)
    have hgb_c : ContinuousOn (fun s => g (b s)) (Ioo 0 1) :=
      hg_cont.comp (hb_cont.mono Ioo_subset_Icc_self) (fun s hs => hb_Ioo s hs)
    have hu_c : ContinuousOn (fun s => Real.sqrt (f (a s))) (Ioo 0 1) :=
      Real.continuous_sqrt.comp_continuousOn hfa_c
    have hv_c : ContinuousOn (fun s => Real.sqrt (g (b s))) (Ioo 0 1) :=
      Real.continuous_sqrt.comp_continuousOn hgb_c
    refine ContinuousOn.div ?_ (hfa_c.mul hgb_c) fun s hs =>
      mul_ne_zero (hf_pos _ (ha_Ioo s hs)).ne' (hg_pos _ (hb_Ioo s hs)).ne'
    exact (((continuousOn_const.mul ((hu_c.sub hv_c).pow 2))).mul
      (((continuousOn_const.mul hu_c).mul (hu_c.add (continuousOn_const.mul hv_c))).add
        ((continuousOn_const.mul hv_c).mul ((continuousOn_const.mul hu_c).add hv_c))))
  have hexc_nn : ∀ s ∈ Ioo (0 : ℝ) 1, 0 ≤ exc s := by
    intro s hs
    have hfa := hf_pos _ (ha_Ioo s hs)
    have hgb := hg_pos _ (hb_Ioo s hs)
    have hu : 0 ≤ Real.sqrt (f (a s)) := Real.sqrt_nonneg _
    have hv : 0 ≤ Real.sqrt (g (b s)) := Real.sqrt_nonneg _
    have h1t : 0 ≤ 1 - t := by linarith
    dsimp only [exc]
    positivity
  have hmain_eps : ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
      1 - 2 * ε + ∫ s in ε..(1 - ε), exc s ≤
        ∫ z in ((1 - t) * x₀ + t * y₀)..((1 - t) * x₁ + t * y₁), h z := by
    intro ε hε0 hε1
    have hεle : ε ≤ 1 - ε := by linarith
    have hsub01 : Icc ε (1 - ε) ⊆ Icc 0 1 := fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hsubIoo : Ioo ε (1 - ε) ⊆ Ioo 0 1 := fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hsubIccIoo : Icc ε (1 - ε) ⊆ Ioo 0 1 := fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hchg : ∫ s in ε..(1 - ε), h (c s) * c' s = ∫ z in (c ε)..(c (1 - ε)), h z :=
      intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg (a := ε) (b := 1 - ε)
        (f := c) (f' := c') (g := h)
        (by rw [uIcc_of_le hεle]; exact hc_cont.mono hsub01)
        (fun s hs => by rw [min_eq_left hεle, max_eq_right hεle] at hs; exact hc_deriv s (hsubIoo hs))
        (fun s hs => by rw [min_eq_left hεle, max_eq_right hεle] at hs; exact (hc'_pos s (hsubIoo hs)).le)
    have hc_le1 : (1 - t) * x₀ + t * y₀ ≤ c ε := by
      dsimp only [c]; rw [← ha0, ← hb0]
      have h1 := ha_mono.monotoneOn (left_mem_Icc.mpr zero_le_one) (hsub01 (left_mem_Icc.mpr hεle)) hε0.le
      have h2 := hb_mono.monotoneOn (left_mem_Icc.mpr zero_le_one) (hsub01 (left_mem_Icc.mpr hεle)) hε0.le
      nlinarith
    have hc_le2 : c ε ≤ c (1 - ε) := by
      dsimp only [c]
      have h1 := ha_mono.monotoneOn (hsub01 (left_mem_Icc.mpr hεle)) (hsub01 (right_mem_Icc.mpr hεle)) hεle
      have h2 := hb_mono.monotoneOn (hsub01 (left_mem_Icc.mpr hεle)) (hsub01 (right_mem_Icc.mpr hεle)) hεle
      nlinarith
    have hc_le3 : c (1 - ε) ≤ (1 - t) * x₁ + t * y₁ := by
      dsimp only [c]; rw [← ha1, ← hb1]
      have h1 := ha_mono.monotoneOn (hsub01 (right_mem_Icc.mpr hεle)) (right_mem_Icc.mpr zero_le_one) (by linarith)
      have h2 := hb_mono.monotoneOn (hsub01 (right_mem_Icc.mpr hεle)) (right_mem_Icc.mpr zero_le_one) (by linarith)
      nlinarith
    have hhi_sub : IntervalIntegrable h volume (c ε) (c (1 - ε)) :=
      ((intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith : (1 - t) * x₀ + t * y₀ ≤ (1 - t) * x₁ + t * y₁)).mpr hh_int).mono_set
        (by rw [uIcc_of_le hc_le2, uIcc_of_le (by linarith)]; exact Icc_subset_Icc hc_le1 hc_le3)
    have hint_lhs : IntervalIntegrable (fun s => h (c s) * c' s) volume ε (1 - ε) :=
      (intervalIntegral.integrable_comp_mul_deriv_iff_of_deriv_nonneg (a := ε) (b := 1 - ε)
        (f := c) (f' := c') (g := h)
        (by rw [uIcc_of_le hεle]; exact hc_cont.mono hsub01)
        (fun s hs => by rw [min_eq_left hεle, max_eq_right hεle] at hs; exact hc_deriv s (hsubIoo hs))
        (fun s hs => by rw [min_eq_left hεle, max_eq_right hεle] at hs; exact (hc'_pos s (hsubIoo hs)).le)).mpr hhi_sub
    have hexc_ii : IntervalIntegrable exc volume ε (1 - ε) :=
      (hexc_cont.mono (by rw [uIcc_of_le hεle]; exact hsubIccIoo)).intervalIntegrable
    have hge_exc : ∀ s ∈ Ioo ε (1 - ε), 1 + exc s ≤ h (c s) * c' s := by
      intro s hs
      have hs01 := hsubIoo hs
      have hfa := hf_pos _ (ha_Ioo s hs01)
      have hgb := hg_pos _ (hb_Ioo s hs01)
      have h1 := hpt (a s) (ha_Ioo s hs01) (b s) (hb_Ioo s hs01)
      set u : ℝ := Real.sqrt (f (a s))
      set v : ℝ := Real.sqrt (g (b s))
      have hu2 : u ^ 2 = f (a s) := Real.sq_sqrt hfa.le
      have hv2 : v ^ 2 = g (b s) := Real.sq_sqrt hgb.le
      have hu_ne : u ≠ 0 := (Real.sqrt_pos.mpr hfa).ne'
      have hv_ne : v ≠ 0 := (Real.sqrt_pos.mpr hgb).ne'
      have hid : ((1 - t) * u + t * v) ^ 2 * ((1 - t) * (u ^ 2)⁻¹ + t * (v ^ 2)⁻¹) =
          1 + (1 - t) * t * (u - v) ^ 2 *
            ((1 - t) * u * (u + 2 * v) + t * v * (2 * u + v)) / (u ^ 2 * v ^ 2) := by
        field_simp [hu_ne, hv_ne]; ring
      have heq : 1 + exc s = ((1 - t) * u + t * v) ^ 2 * c' s := by
        change 1 + (1 - t) * t * (u - v) ^ 2 *
          ((1 - t) * u * (u + 2 * v) + t * v * (2 * u + v)) / (f (a s) * g (b s)) =
          ((1 - t) * u + t * v) ^ 2 * ((1 - t) * (f (a s))⁻¹ + t * (g (b s))⁻¹)
        rw [← hu2, ← hv2, hid]
      rw [heq]
      exact mul_le_mul_of_nonneg_right h1 (hc'_pos s hs01).le
    have hmono1 : ∫ s in ε..(1 - ε), (1 + exc s) ≤ ∫ s in ε..(1 - ε), h (c s) * c' s := by
      rw [intervalIntegral.integral_of_le hεle, intervalIntegral.integral_of_le hεle,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      refine setIntegral_mono_on
        ((integrableOn_const (by simp)).add ((intervalIntegrable_iff_integrableOn_Ioo_of_le hεle).mp hexc_ii))
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le hεle).mp hint_lhs)
        measurableSet_Ioo hge_exc
    have hsplit : ∫ s in ε..(1 - ε), (1 + exc s) = (1 - 2 * ε) + ∫ s in ε..(1 - ε), exc s := by
      rw [intervalIntegral.integral_add intervalIntegrable_const hexc_ii]
      simp; ring
    have hmono2 : ∫ z in (c ε)..(c (1 - ε)), h z ≤
        ∫ z in ((1 - t) * x₀ + t * y₀)..((1 - t) * x₁ + t * y₁), h z := by
      rw [intervalIntegral.integral_of_le hc_le2,
        intervalIntegral.integral_of_le (by linarith : (1 - t) * x₀ + t * y₀ ≤ (1 - t) * x₁ + t * y₁)]
      exact setIntegral_mono_set
        (hh_int.mono_set Ioc_subset_Icc_self)
        (Filter.Eventually.of_forall hh_nn)
        (Filter.Eventually.of_forall (Ioc_subset_Ioc hc_le1 hc_le3))
    linarith [hsplit, hmono1, hchg, hmono2]
  constructor
  · by_contra hlt
    push Not at hlt
    set I : ℝ := ∫ z in ((1 - t) * x₀ + t * y₀)..((1 - t) * x₁ + t * y₁), h z
    set ε : ℝ := min ((1 - I) / 4) (1 / 4)
    have hε0 : 0 < ε := lt_min (by linarith) (by norm_num)
    have hε1 : ε < 1 / 2 := (min_le_right _ _).trans_lt (by norm_num)
    have h1 := hmain_eps ε hε0 hε1
    have hnn_int : 0 ≤ ∫ s in ε..(1 - ε), exc s := by
      rw [intervalIntegral.integral_of_le (by linarith)]
      exact setIntegral_nonneg measurableSet_Ioc fun s hs => hexc_nn s ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have h2 : ε ≤ (1 - I) / 4 := min_le_left _ _
    linarith
  · intro heq1
    -- Every s ∈ (0, 1) has exc s = 0, hence f (a s) = g (b s)
    have hexc_zero : ∀ s ∈ Ioo (0 : ℝ) 1, exc s = 0 := by
      intro s₀ hs₀
      by_contra hne0
      have hpos0 : 0 < exc s₀ := lt_of_le_of_ne (hexc_nn s₀ hs₀) (Ne.symm hne0)
      have hcont_at : ContinuousAt exc s₀ := hexc_cont.continuousAt (Ioo_mem_nhds hs₀.1 hs₀.2)
      have hev := Metric.continuousAt_iff.mp hcont_at (exc s₀ / 2) (half_pos hpos0)
      obtain ⟨r, hr, hball⟩ := hev
      set d : ℝ := min (r / 2) (min (s₀ / 2) ((1 - s₀) / 2))
      have hd_pos : 0 < d := lt_min (half_pos hr) (lt_min (by linarith [hs₀.1]) (by linarith [hs₀.2]))
      have hd_le_r : d ≤ r / 2 := min_le_left _ _
      have hd_le_s0 : d ≤ s₀ / 2 := (min_le_right _ _).trans (min_le_left _ _)
      have hd_le_1s0 : d ≤ (1 - s₀) / 2 := (min_le_right _ _).trans (min_le_right _ _)
      have hpos_int : d * exc s₀ ≤ ∫ s in (s₀ - d)..(s₀ + d), exc s := by
        have hsub_d : Icc (s₀ - d) (s₀ + d) ⊆ Ioo 0 1 := fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩
        have hii_d : IntervalIntegrable exc volume (s₀ - d) (s₀ + d) :=
          (hexc_cont.mono (by rw [uIcc_of_le (by linarith)]; exact hsub_d)).intervalIntegrable
        have hle_d : ∫ _ in (s₀ - d)..(s₀ + d), (exc s₀ / 2) ≤ ∫ s in (s₀ - d)..(s₀ + d), exc s := by
          apply intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const hii_d
          intro s hs
          have hdist : dist s s₀ < r := by
            rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hs.1, hs.2]
          have hclose := hball hdist
          rw [Real.dist_eq, abs_lt] at hclose
          linarith
        have hval : ∫ _ in (s₀ - d)..(s₀ + d), (exc s₀ / 2) = d * exc s₀ := by
          simp; ring
        linarith
      -- Choose ε < min (s₀ - d) (1 - (s₀ + d)) and 2 * ε < d * exc s₀
      set ε : ℝ := min (min (s₀ - d) (1 - (s₀ + d)) / 2) (min (d * exc s₀ / 4) (1 / 4))
      have hε0 : 0 < ε :=
        lt_min (half_pos (lt_min (by linarith [hs₀.1]) (by linarith [hs₀.2])))
          (lt_min (by positivity) (by norm_num))
      have hε1 : ε < 1 / 2 :=
        (min_le_right _ _).trans_lt ((min_le_right _ _).trans_lt (by norm_num))
      have hε_l : ε ≤ s₀ - d :=
        (min_le_left _ _).trans (by linarith [min_le_left (s₀ - d) (1 - (s₀ + d))])
      have hε_r : s₀ + d ≤ 1 - ε := by
        have : ε ≤ (1 - (s₀ + d)) / 2 := (min_le_left _ _).trans (by linarith [min_le_right (s₀ - d) (1 - (s₀ + d))])
        linarith [hs₀.2]
      have hε_small : 2 * ε < d * exc s₀ := by
        have : ε ≤ d * exc s₀ / 4 := (min_le_right _ _).trans (min_le_left _ _)
        linarith [mul_pos hd_pos hpos0]
      have hmain := hmain_eps ε hε0 hε1
      rw [heq1] at hmain
      have hsub_int : ∫ s in (s₀ - d)..(s₀ + d), exc s ≤ ∫ s in ε..(1 - ε), exc s := by
        rw [intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_of_le (by linarith)]
        have hii_eps : IntegrableOn exc (Icc ε (1 - ε)) :=
          (hexc_cont.mono (fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩)).integrableOn_Icc
        exact setIntegral_mono_set (hii_eps.mono_set Ioc_subset_Icc_self)
          (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs => hexc_nn s ⟨by linarith [hs.1], by linarith [hs.2]⟩)
          (Filter.Eventually.of_forall (Ioc_subset_Ioc hε_l hε_r))
      linarith
    have hfg_eq : ∀ s ∈ Ioo (0 : ℝ) 1, f (a s) = g (b s) := by
      intro s hs
      have h0 := hexc_zero s hs
      have hfa := hf_pos _ (ha_Ioo s hs)
      have hgb := hg_pos _ (hb_Ioo s hs)
      have hu : 0 < Real.sqrt (f (a s)) := Real.sqrt_pos.mpr hfa
      have hv : 0 < Real.sqrt (g (b s)) := Real.sqrt_pos.mpr hgb
      dsimp only [exc] at h0
      have hden_ne : f (a s) * g (b s) ≠ 0 := mul_ne_zero hfa.ne' hgb.ne'
      have hnum0 : (1 - t) * t * (Real.sqrt (f (a s)) - Real.sqrt (g (b s))) ^ 2 *
          ((1 - t) * Real.sqrt (f (a s)) * (Real.sqrt (f (a s)) + 2 * Real.sqrt (g (b s))) +
            t * Real.sqrt (g (b s)) * (2 * Real.sqrt (f (a s)) + Real.sqrt (g (b s)))) = 0 :=
        (div_eq_zero_iff.mp h0).resolve_right hden_ne
      have hfac_pos : 0 < (1 - t) * Real.sqrt (f (a s)) * (Real.sqrt (f (a s)) + 2 * Real.sqrt (g (b s))) +
          t * Real.sqrt (g (b s)) * (2 * Real.sqrt (f (a s)) + Real.sqrt (g (b s))) := by
        have h1t : 0 < 1 - t := by linarith
        positivity
      have hsq0 : (Real.sqrt (f (a s)) - Real.sqrt (g (b s))) ^ 2 = 0 := by
        have h1t : 0 < 1 - t := by linarith
        have h1 := (mul_eq_zero.mp hnum0).resolve_right hfac_pos.ne'
        exact (mul_eq_zero.mp h1).resolve_left (mul_pos h1t ht0).ne'
      have hsqrt_eq : Real.sqrt (f (a s)) = Real.sqrt (g (b s)) := sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
      calc f (a s) = (Real.sqrt (f (a s))) ^ 2 := (Real.sq_sqrt hfa.le).symm
        _ = (Real.sqrt (g (b s))) ^ 2 := by rw [hsqrt_eq]
        _ = g (b s) := Real.sq_sqrt hgb.le
    -- Hence a - b has derivative 0 on (0, 1), so a s - b s = C = x₁ - y₁ for all s ∈ [0, 1]
    set C : ℝ := a (1 / 2) - b (1 / 2)
    have hdiff_const_Ioo : ∀ s ∈ Ioo (0 : ℝ) 1, a s - b s = C := by
      intro s hs
      have hsub_uIcc : uIcc (1 / 2 : ℝ) s ⊆ Ioo (0 : ℝ) 1 := by
        intro u hu
        rw [mem_uIcc] at hu
        rcases hu with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨by linarith, by linarith [hs.2]⟩
        · exact ⟨by linarith [hs.1], by linarith⟩
      have hd0 : ∀ u ∈ uIcc (1 / 2 : ℝ) s, HasDerivAt (a - b) 0 u := fun u hu => by
        have hu' := hsub_uIcc hu
        have hd := (ha_deriv u hu').sub (hb_deriv u hu')
        rwa [hfg_eq u hu', sub_self] at hd
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd0 intervalIntegrable_const
      simp only [intervalIntegral.integral_zero, Pi.sub_apply] at hftc
      linarith [show C = a (1 / 2) - b (1 / 2) from rfl]
    have hdiff_const_Icc : ∀ s ∈ Icc (0 : ℝ) 1, a s - b s = C := by
      have hcont_d : ContinuousOn (fun u => a u - b u) (Icc 0 1) := ha_cont.sub hb_cont
      have hlim_n2 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
        (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr
          fun n => by dsimp; push_cast; ring
      intro s hs
      rcases eq_or_lt_of_le hs.1 with rfl | hs0
      · have hseq : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝[Icc 0 1] 0) := by
          rw [tendsto_nhdsWithin_iff]
          refine ⟨hlim_n2, Filter.Eventually.of_forall fun n => ⟨by positivity, by
            have : (1 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
            exact div_le_one_of_le₀ this (by positivity)⟩⟩
        have hlim : Tendsto (fun n : ℕ => a (1 / ((n : ℝ) + 2)) - b (1 / ((n : ℝ) + 2))) atTop (𝓝 (a 0 - b 0)) :=
          (hcont_d 0 (left_mem_Icc.mpr zero_le_one)).tendsto.comp hseq
        have hconst : (fun n : ℕ => a (1 / ((n : ℝ) + 2)) - b (1 / ((n : ℝ) + 2))) = fun _ => C := by
          ext n
          exact hdiff_const_Ioo _ ⟨by positivity, by
            rw [div_lt_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]⟩
        rw [hconst] at hlim
        exact tendsto_nhds_unique hlim tendsto_const_nhds
      · rcases eq_or_lt_of_le hs.2 with rfl | hs1
        · have hseq : Tendsto (fun n : ℕ => 1 - (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝[Icc 0 1] 1) := by
            rw [tendsto_nhdsWithin_iff]
            refine ⟨by simpa using tendsto_const_nhds.sub hlim_n2,
              Filter.Eventually.of_forall fun n => ⟨by
                have : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 := div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
                linarith, by
                have : (0 : ℝ) ≤ 1 / ((n : ℝ) + 2) := by positivity
                linarith⟩⟩
          have hlim : Tendsto (fun n : ℕ => a (1 - 1 / ((n : ℝ) + 2)) - b (1 - 1 / ((n : ℝ) + 2))) atTop (𝓝 (a 1 - b 1)) :=
            (hcont_d 1 (right_mem_Icc.mpr zero_le_one)).tendsto.comp hseq
          have hconst : (fun n : ℕ => a (1 - 1 / ((n : ℝ) + 2)) - b (1 - 1 / ((n : ℝ) + 2))) = fun _ => C := by
            ext n
            have hlt1 : (1 : ℝ) / ((n : ℝ) + 2) < 1 := by
              rw [div_lt_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
            exact hdiff_const_Ioo _ ⟨by linarith, by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 2) by positivity]⟩
          rw [hconst] at hlim
          exact tendsto_nhds_unique hlim tendsto_const_nhds
        · exact hdiff_const_Ioo s ⟨hs0, hs1⟩
    exact quantile_moment_diff hx01 hy01 hf_pos hf_int hg_pos hg_int
      ha0 ha1 ha_cont ha_Ioo ha_deriv hb0 hb1 hb_cont hb_Ioo hb_deriv hdiff_const_Icc

/-- Fubini volume of a compact set in `E2` equals the interval integral of its vertical slice lengths. -/
lemma volume_real_E2_eq_integral_slices {A : Set E2} (hAc : IsCompact A) (hAv : Convex ℝ A)
    (hAn : A.Nonempty) :
    let x₀ := sInf ((fun w : E2 => w 0) '' A)
    let x₁ := sSup ((fun w : E2 => w 0) '' A)
    let f : ℝ → ℝ := fun x => volume.real {y : ℝ | WithLp.toLp 2 ![x, y] ∈ A}
    volume.real A = ∫ x in x₀..x₁, f x ∧
    IntegrableOn f (Icc x₀ x₁) ∧
    ConcaveOn ℝ (Icc x₀ x₁) f ∧
    x₀ ≤ x₁ := by
  intro x₀ x₁ f
  have hproj_comp : IsCompact ((fun w : E2 => w 0) '' A) :=
    hAc.image (PiLp.continuous_apply 2 _ 0)
  have hproj_conv : Convex ℝ ((fun w : E2 => w 0) '' A) :=
    hAv.linear_image { toFun := fun w : E2 => w 0, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have hproj_ne : ((fun w : E2 => w 0) '' A).Nonempty := hAn.image _
  have hproj_eq : (fun w : E2 => w 0) '' A = Icc x₀ x₁ :=
    compact_convex_real_eq_Icc hproj_comp hproj_conv hproj_ne
  have hx01 : x₀ ≤ x₁ := le_csSup hproj_comp.bddAbove (hproj_comp.isClosed.csInf_mem hproj_ne hproj_comp.bddBelow)
  have hA_meas : MeasurableSet A := hAc.isClosed.measurableSet
  let A' : Set (ℝ × ℝ) := frame2MeasEquiv.symm ⁻¹' A
  have hA'_meas : MeasurableSet A' := hA_meas.preimage frame2MeasEquiv.symm.measurable
  have hvol_eq : volume A = (volume.prod volume) A' := by
    have hmp := volume_preserving_frame2MeasEquiv.symm
    rw [← hmp.measure_preimage hA_meas.nullMeasurableSet]
  have hf_eq : ∀ x : ℝ, volume (Prod.mk x ⁻¹' A') = ENNReal.ofReal (f x) := by
    intro x
    have hset : Prod.mk x ⁻¹' A' = {y : ℝ | WithLp.toLp 2 ![x, y] ∈ A} := by
      ext y; simp [A', frame2MeasEquiv_symm_apply]
    rw [hset]
    have hsl_comp : IsCompact {y : ℝ | WithLp.toLp 2 ![x, y] ∈ A} := by
      have hiso : IsClosedEmbedding (fun y : ℝ => WithLp.toLp 2 ![x, y]) := by
        refine (Isometry.isClosedEmbedding (f := fun y : ℝ => WithLp.toLp 2 ![x, y]) ?_)
        rw [isometry_iff_dist_eq]
        intro y₁ y₂
        rw [dist_eq_norm, Real.dist_eq, EuclideanSpace.norm_eq, Fin.sum_univ_two]
        simp [Real.norm_eq_abs, Real.sqrt_sq_eq_abs]
      exact hiso.isCompact_preimage hAc
    exact (ENNReal.ofReal_toReal hsl_comp.measure_lt_top.ne).symm
  have hlint : volume A = ∫⁻ x : ℝ, ENNReal.ofReal (f x) := by
    rw [hvol_eq, Measure.prod_apply hA'_meas]
    exact lintegral_congr hf_eq
  have hf_supp : ∀ x : ℝ, x ∉ Icc x₀ x₁ → f x = 0 := by
    intro x hx
    have hemp : {y : ℝ | WithLp.toLp 2 ![x, y] ∈ A} = ∅ := by
      ext y; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      intro hmem
      apply hx; rw [← hproj_eq]
      exact ⟨WithLp.toLp 2 ![x, y], hmem, rfl⟩
    simp [f, hemp]
  have hf_meas : Measurable f := by
    have hm : Measurable (fun x : ℝ => volume (Prod.mk x ⁻¹' A')) :=
      measurable_measure_prodMk_left hA'_meas
    have hfeq' : f = fun x => (volume (Prod.mk x ⁻¹' A')).toReal := by
      ext x; rw [hf_eq x, ENNReal.toReal_ofReal measureReal_nonneg]
    rw [hfeq']
    exact hm.ennreal_toReal
  have hf_int_all : Integrable f := by
    refine ⟨hf_meas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun _ => measureReal_nonneg)]
    rw [← hlint]
    exact hAc.measure_lt_top
  have hvol_real : volume.real A = ∫ x in x₀..x₁, f x := by
    rw [Measure.real, hlint,
      ← integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ => measureReal_nonneg)
        hf_meas.aestronglyMeasurable]
    rw [intervalIntegral.integral_of_le hx01, ← integral_Icc_eq_integral_Ioc]
    symm
    exact setIntegral_eq_integral_of_forall_compl_eq_zero hf_supp
  have hconc : ConcaveOn ℝ (Icc x₀ x₁) f := by
    refine ⟨convex_Icc x₀ x₁, fun x hx y hy a b ha hb hab => ?_⟩
    have hcont_sl : ∀ u : ℝ, IsClosedEmbedding (fun v : ℝ => WithLp.toLp 2 ![u, v]) := fun u =>
      Isometry.isClosedEmbedding (by
        rw [isometry_iff_dist_eq]; intro y₁ y₂
        rw [dist_eq_norm, Real.dist_eq, EuclideanSpace.norm_eq, Fin.sum_univ_two]
        simp [Real.norm_eq_abs, Real.sqrt_sq_eq_abs])
    have hSx_c : IsCompact {v : ℝ | WithLp.toLp 2 ![x, v] ∈ A} := (hcont_sl x).isCompact_preimage hAc
    have hSy_c : IsCompact {v : ℝ | WithLp.toLp 2 ![y, v] ∈ A} := (hcont_sl y).isCompact_preimage hAc
    have hSx_n : {v : ℝ | WithLp.toLp 2 ![x, v] ∈ A}.Nonempty := by
      rw [← hproj_eq] at hx; rcases hx with ⟨w, hw, hwx⟩
      refine ⟨w 1, ?_⟩
      show WithLp.toLp 2 ![x, w 1] ∈ A
      have hw_eq : WithLp.toLp 2 ![x, w 1] = w := by
        ext i; fin_cases i
        · exact hwx.symm
        · rfl
      rw [hw_eq]; exact hw
    have hSy_n : {v : ℝ | WithLp.toLp 2 ![y, v] ∈ A}.Nonempty := by
      rw [← hproj_eq] at hy; rcases hy with ⟨w, hw, hwy⟩
      refine ⟨w 1, ?_⟩
      show WithLp.toLp 2 ![y, w 1] ∈ A
      have hw_eq : WithLp.toLp 2 ![y, w 1] = w := by
        ext i; fin_cases i
        · exact hwy.symm
        · rfl
      rw [hw_eq]; exact hw
    have hSx_v : Convex ℝ {v : ℝ | WithLp.toLp 2 ![x, v] ∈ A} := by
      intro v₁ hv₁ v₂ hv₂ c d hc hd hcd
      have hcomb : WithLp.toLp 2 ![x, c * v₁ + d * v₂] =
          c • WithLp.toLp 2 ![x, v₁] + d • WithLp.toLp 2 ![x, v₂] := by
        ext i; fin_cases i
        · change x = c * x + d * x; linear_combination -x * hcd
        · rfl
      show WithLp.toLp 2 ![x, c * v₁ + d * v₂] ∈ A
      rw [hcomb]; exact hAv hv₁ hv₂ hc hd hcd
    have hSy_v : Convex ℝ {v : ℝ | WithLp.toLp 2 ![y, v] ∈ A} := by
      intro v₁ hv₁ v₂ hv₂ c d hc hd hcd
      have hcomb : WithLp.toLp 2 ![y, c * v₁ + d * v₂] =
          c • WithLp.toLp 2 ![y, v₁] + d • WithLp.toLp 2 ![y, v₂] := by
        ext i; fin_cases i
        · change y = c * y + d * y; linear_combination -y * hcd
        · rfl
      show WithLp.toLp 2 ![y, c * v₁ + d * v₂] ∈ A
      rw [hcomb]; exact hAv hv₁ hv₂ hc hd hcd
    have hsub : a • {v : ℝ | WithLp.toLp 2 ![x, v] ∈ A} + b • {v : ℝ | WithLp.toLp 2 ![y, v] ∈ A} ⊆
        {v : ℝ | WithLp.toLp 2 ![a * x + b * y, v] ∈ A} := by
      rintro _ ⟨_, ⟨v₁, hv₁, rfl⟩, _, ⟨v₂, hv₂, rfl⟩, rfl⟩
      have hcomb : WithLp.toLp 2 ![a * x + b * y, a * v₁ + b * v₂] =
          a • WithLp.toLp 2 ![x, v₁] + b • WithLp.toLp 2 ![y, v₂] := by
        ext i; fin_cases i <;> rfl
      show WithLp.toLp 2 ![a * x + b * y, a * v₁ + b * v₂] ∈ A
      rw [hcomb]; exact hAv hv₁ hv₂ ha hb hab
    have h1 := bm_1d hSx_c hSx_v hSx_n hSy_c hSy_v hSy_n ha hb
    have h2 : volume.real (a • {v : ℝ | WithLp.toLp 2 ![x, v] ∈ A} +
        b • {v : ℝ | WithLp.toLp 2 ![y, v] ∈ A}) ≤ f (a * x + b * y) :=
      measureReal_mono hsub ((hcont_sl (a * x + b * y)).isCompact_preimage hAc).measure_lt_top.ne
    simpa only [smul_eq_mul] using h1.trans h2
  exact ⟨hvol_real, hf_int_all.integrableOn, hconc, hx01⟩

/-- 2D Brunn-Minkowski for unit-volume compact convex sets in `E2`. -/
lemma bm_2d_unit {A B : Set E2} (hAc : IsCompact A) (hAv : Convex ℝ A) (hvolA : volume.real A = 1)
    (hBc : IsCompact B) (hBv : Convex ℝ B) (hvolB : volume.real B = 1)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    1 ≤ volume.real ((1 - t) • A + t • B) := by
  have hAn : A.Nonempty := by
    by_contra hemp; rw [not_nonempty_iff_eq_empty] at hemp; simp [hemp] at hvolA
  have hBn : B.Nonempty := by
    by_contra hemp; rw [not_nonempty_iff_eq_empty] at hemp; simp [hemp] at hvolB
  let C : Set E2 := (1 - t) • A + t • B
  have hCc : IsCompact C :=
    (hAc.image (continuous_const_smul (1 - t))).add (hBc.image (continuous_const_smul t))
  have hCv : Convex ℝ C := (hAv.smul _).add (hBv.smul _)
  have hCn : C.Nonempty := (hAn.image _).add (hBn.image _)
  obtain ⟨hAfub, hAint, hAconc, hx01_le⟩ := volume_real_E2_eq_integral_slices hAc hAv hAn
  obtain ⟨hBfub, hBint, hBconc, hy01_le⟩ := volume_real_E2_eq_integral_slices hBc hBv hBn
  obtain ⟨hCfub, hCint, _, _⟩ := volume_real_E2_eq_integral_slices hCc hCv hCn
  set x₀ := sInf ((fun w : E2 => w 0) '' A)
  set x₁ := sSup ((fun w : E2 => w 0) '' A)
  set y₀ := sInf ((fun w : E2 => w 0) '' B)
  set y₁ := sSup ((fun w : E2 => w 0) '' B)
  set z₀ := sInf ((fun w : E2 => w 0) '' C)
  set z₁ := sSup ((fun w : E2 => w 0) '' C)
  have hx01 : x₀ < x₁ := by
    refine lt_of_le_of_ne hx01_le fun heq => ?_
    rw [heq, intervalIntegral.integral_same] at hAfub; linarith [hvolA]
  have hy01 : y₀ < y₁ := by
    refine lt_of_le_of_ne hy01_le fun heq => ?_
    rw [heq, intervalIntegral.integral_same] at hBfub; linarith [hvolB]
  have hAf_pos : ∀ x ∈ Ioo x₀ x₁, 0 < volume.real {y : ℝ | WithLp.toLp 2 ![x, y] ∈ A} :=
    concave_pos_of_integral_pos hx01 hAconc (fun _ _ => measureReal_nonneg) (by linarith [hvolA, hAfub])
  have hBg_pos : ∀ y ∈ Ioo y₀ y₁, 0 < volume.real {v : ℝ | WithLp.toLp 2 ![y, v] ∈ B} :=
    concave_pos_of_integral_pos hy01 hBconc (fun _ _ => measureReal_nonneg) (by linarith [hvolB, hBfub])
  have hAf_cont : ContinuousOn (fun x => volume.real {y : ℝ | WithLp.toLp 2 ![x, y] ∈ A}) (Ioo x₀ x₁) := by
    have := hAconc.continuousOn_interior; rwa [interior_Icc] at this
  have hBg_cont : ContinuousOn (fun y => volume.real {v : ℝ | WithLp.toLp 2 ![y, v] ∈ B}) (Ioo y₀ y₁) := by
    have := hBconc.continuousOn_interior; rwa [interior_Icc] at this
  have hAp := compact_convex_real_eq_Icc (hAc.image (PiLp.continuous_apply 2 _ 0))
    (hAv.linear_image { toFun := fun w : E2 => w 0, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl })
    (hAn.image _)
  have hBp := compact_convex_real_eq_Icc (hBc.image (PiLp.continuous_apply 2 _ 0))
    (hBv.linear_image { toFun := fun w : E2 => w 0, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl })
    (hBn.image _)
  have hz0_eq : z₀ = (1 - t) * x₀ + t * y₀ := by
    have hCp_bd : BddBelow ((fun w : E2 => w 0) '' C) := (hCc.image (PiLp.continuous_apply 2 _ 0)).bddBelow
    apply le_antisymm
    · rcases (hAp ▸ left_mem_Icc.mpr hx01.le) with ⟨wx, hwx, hwx0⟩
      rcases (hBp ▸ left_mem_Icc.mpr hy01.le) with ⟨wy, hwy, hwy0⟩
      refine csInf_le hCp_bd ⟨(1 - t) • wx + t • wy,
        ⟨(1 - t) • wx, ⟨wx, hwx, rfl⟩, t • wy, ⟨wy, hwy, rfl⟩, rfl⟩, ?_⟩
      change wx 0 = x₀ at hwx0; change wy 0 = y₀ at hwy0
      change (1 - t) * wx 0 + t * wy 0 = _; rw [hwx0, hwy0]
    · refine le_csInf (hCn.image _) ?_
      rintro _ ⟨_, ⟨_, ⟨wx, hwx, rfl⟩, _, ⟨wy, hwy, rfl⟩, rfl⟩, rfl⟩
      have h1 : x₀ ≤ wx 0 := (hAp ▸ mem_image_of_mem (fun w : E2 => w 0) hwx).1
      have h2 : y₀ ≤ wy 0 := (hBp ▸ mem_image_of_mem (fun w : E2 => w 0) hwy).1
      change (1 - t) * x₀ + t * y₀ ≤ (1 - t) * wx 0 + t * wy 0; nlinarith
  have hz1_eq : z₁ = (1 - t) * x₁ + t * y₁ := by
    have hCp_bd : BddAbove ((fun w : E2 => w 0) '' C) := (hCc.image (PiLp.continuous_apply 2 _ 0)).bddAbove
    apply le_antisymm
    · refine csSup_le (hCn.image _) ?_
      rintro _ ⟨_, ⟨_, ⟨wx, hwx, rfl⟩, _, ⟨wy, hwy, rfl⟩, rfl⟩, rfl⟩
      have h1 : wx 0 ≤ x₁ := (hAp ▸ mem_image_of_mem (fun w : E2 => w 0) hwx).2
      have h2 : wy 0 ≤ y₁ := (hBp ▸ mem_image_of_mem (fun w : E2 => w 0) hwy).2
      change (1 - t) * wx 0 + t * wy 0 ≤ (1 - t) * x₁ + t * y₁; nlinarith
    · rcases (hAp ▸ right_mem_Icc.mpr hx01.le) with ⟨wx, hwx, hwx1⟩
      rcases (hBp ▸ right_mem_Icc.mpr hy01.le) with ⟨wy, hwy, hwy1⟩
      refine le_csSup hCp_bd ⟨(1 - t) • wx + t • wy,
        ⟨(1 - t) • wx, ⟨wx, hwx, rfl⟩, t • wy, ⟨wy, hwy, rfl⟩, rfl⟩, ?_⟩
      change wx 0 = x₁ at hwx1; change wy 0 = y₁ at hwy1
      change (1 - t) * wx 0 + t * wy 0 = _; rw [hwx1, hwy1]
  change 1 ≤ volume.real C
  rw [hCfub, hz0_eq, hz1_eq]
  refine quantile_ineq_2d hx01 hy01 ht0 ht1 hAf_cont hAf_pos hAint (hAfub.symm.trans hvolA)
    hBg_cont hBg_pos hBint (hBfub.symm.trans hvolB) (fun _ => measureReal_nonneg)
    (by rw [← hz0_eq, ← hz1_eq]; exact hCint) ?_
  intro x hx y hy
  have hcont_sl : ∀ u : ℝ, IsClosedEmbedding (fun v : ℝ => WithLp.toLp 2 ![u, v]) := fun u =>
    Isometry.isClosedEmbedding (by
      rw [isometry_iff_dist_eq]; intro y₁ y₂
      rw [dist_eq_norm, Real.dist_eq, EuclideanSpace.norm_eq, Fin.sum_univ_two]
      simp [Real.norm_eq_abs, Real.sqrt_sq_eq_abs])
  have hSx_n : {v : ℝ | WithLp.toLp 2 ![x, v] ∈ A}.Nonempty := by
    rcases (hAp ▸ Ioo_subset_Icc_self hx) with ⟨w, hw, hwx⟩
    refine ⟨w 1, ?_⟩
    show WithLp.toLp 2 ![x, w 1] ∈ A
    have hweq : WithLp.toLp 2 ![x, w 1] = w := by ext i; fin_cases i; exact hwx.symm; rfl
    rw [hweq]; exact hw
  have hSy_n : {v : ℝ | WithLp.toLp 2 ![y, v] ∈ B}.Nonempty := by
    rcases (hBp ▸ Ioo_subset_Icc_self hy) with ⟨w, hw, hwy⟩
    refine ⟨w 1, ?_⟩
    show WithLp.toLp 2 ![y, w 1] ∈ B
    have hweq : WithLp.toLp 2 ![y, w 1] = w := by ext i; fin_cases i; exact hwy.symm; rfl
    rw [hweq]; exact hw
  have hSx_v : Convex ℝ {v : ℝ | WithLp.toLp 2 ![x, v] ∈ A} := by
    intro v₁ hv₁ v₂ hv₂ c d hc hd hcd
    have hcomb : WithLp.toLp 2 ![x, c * v₁ + d * v₂] =
        c • WithLp.toLp 2 ![x, v₁] + d • WithLp.toLp 2 ![x, v₂] := by
      ext i; fin_cases i
      · change x = c * x + d * x; linear_combination -x * hcd
      · rfl
    show WithLp.toLp 2 ![x, c * v₁ + d * v₂] ∈ A; rw [hcomb]; exact hAv hv₁ hv₂ hc hd hcd
  have hSy_v : Convex ℝ {v : ℝ | WithLp.toLp 2 ![y, v] ∈ B} := by
    intro v₁ hv₁ v₂ hv₂ c d hc hd hcd
    have hcomb : WithLp.toLp 2 ![y, c * v₁ + d * v₂] =
        c • WithLp.toLp 2 ![y, v₁] + d • WithLp.toLp 2 ![y, v₂] := by
      ext i; fin_cases i
      · change y = c * y + d * y; linear_combination -y * hcd
      · rfl
    show WithLp.toLp 2 ![y, c * v₁ + d * v₂] ∈ B; rw [hcomb]; exact hBv hv₁ hv₂ hc hd hcd
  have hsub : (1 - t) • {v : ℝ | WithLp.toLp 2 ![x, v] ∈ A} +
      t • {v : ℝ | WithLp.toLp 2 ![y, v] ∈ B} ⊆
      {v : ℝ | WithLp.toLp 2 ![(1 - t) * x + t * y, v] ∈ C} := by
    rintro _ ⟨_, ⟨v₁, hv₁, rfl⟩, _, ⟨v₂, hv₂, rfl⟩, rfl⟩
    have hcomb : WithLp.toLp 2 ![(1 - t) * x + t * y, (1 - t) * v₁ + t * v₂] =
        (1 - t) • WithLp.toLp 2 ![x, v₁] + t • WithLp.toLp 2 ![y, v₂] := by
      ext i; fin_cases i <;> rfl
    show WithLp.toLp 2 ![(1 - t) * x + t * y, (1 - t) * v₁ + t * v₂] ∈ C
    rw [hcomb]
    exact ⟨(1 - t) • WithLp.toLp 2 ![x, v₁], ⟨_, hv₁, rfl⟩,
      t • WithLp.toLp 2 ![y, v₂], ⟨_, hv₂, rfl⟩, rfl⟩
  exact (bm_1d ((hcont_sl x).isCompact_preimage hAc) hSx_v hSx_n
    ((hcont_sl y).isCompact_preimage hBc) hSy_v hSy_n (by linarith) ht0.le).trans
    (measureReal_mono hsub ((hcont_sl _).isCompact_preimage hCc).measure_lt_top.ne)

/-- Full 2D Brunn-Minkowski inequality for nonempty compact convex sets in `E2`. -/
lemma bm_2d {A B : Set E2} (hAc : IsCompact A) (hAv : Convex ℝ A) (hAn : A.Nonempty)
    (hBc : IsCompact B) (hBv : Convex ℝ B) (hBn : B.Nonempty)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (1 - t) * Real.sqrt (volume.real A) + t * Real.sqrt (volume.real B) ≤
      Real.sqrt (volume.real ((1 - t) • A + t • B)) := by
  have hABc : IsCompact ((1 - t) • A + t • B) :=
    (hAc.image (continuous_const_smul (1 - t))).add (hBc.image (continuous_const_smul t))
  rcases eq_or_lt_of_le ht0 with rfl | ht0'
  · have h0B : (0 : ℝ) • B = {0} := by
      ext w; simp only [mem_smul_set, mem_singleton_iff]
      constructor
      · rintro ⟨_, _, rfl⟩; simp
      · rintro rfl; rcases hBn with ⟨b, hb⟩; exact ⟨b, hb, zero_smul ℝ b⟩
    simp [sub_zero, one_smul, h0B]
  rcases eq_or_lt_of_le ht1 with rfl | ht1'
  · have h0A : (0 : ℝ) • A = {0} := by
      ext w; simp only [mem_smul_set, mem_singleton_iff]
      constructor
      · rintro ⟨_, _, rfl⟩; simp
      · rintro rfl; rcases hAn with ⟨a, ha⟩; exact ⟨a, ha, zero_smul ℝ a⟩
    simp [sub_self, one_smul, h0A]
  by_cases hA0 : volume.real A = 0
  · rw [hA0, Real.sqrt_zero, mul_zero, zero_add]
    rcases hAn with ⟨p, hp⟩
    have hsub : ((1 - t) • p) +ᵥ (t • B) ⊆ (1 - t) • A + t • B := by
      rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      exact ⟨(1 - t) • p, ⟨p, hp, rfl⟩, t • y, ⟨y, hy, rfl⟩, rfl⟩
    have hvol_le : volume.real (((1 - t) • p) +ᵥ (t • B)) ≤ volume.real ((1 - t) • A + t • B) :=
      measureReal_mono hsub hABc.measure_lt_top.ne
    have hvol_B : volume.real (((1 - t) • p) +ᵥ (t • B)) = t ^ 2 * volume.real B := by
      simp only [Measure.real, measure_vadd, Measure.addHaar_smul, ENNReal.toReal_mul]
      have hdim : Module.finrank ℝ E2 = 2 := by simp [E2]
      rw [hdim, ENNReal.toReal_ofReal (by positivity), abs_of_pos (pow_pos ht0' 2)]
    rw [hvol_B] at hvol_le
    calc t * Real.sqrt (volume.real B) = Real.sqrt (t ^ 2 * volume.real B) := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_sq ht0'.le]
      _ ≤ Real.sqrt (volume.real ((1 - t) • A + t • B)) := Real.sqrt_le_sqrt hvol_le
  by_cases hB0 : volume.real B = 0
  · rw [hB0, Real.sqrt_zero, mul_zero, add_zero]
    rcases hBn with ⟨q, hq⟩
    have hsub : (t • q) +ᵥ ((1 - t) • A) ⊆ (1 - t) • A + t • B := by
      rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨(1 - t) • x, ⟨x, hx, rfl⟩, t • q, ⟨q, hq, rfl⟩, add_comm _ _⟩
    have hvol_le : volume.real ((t • q) +ᵥ ((1 - t) • A)) ≤ volume.real ((1 - t) • A + t • B) :=
      measureReal_mono hsub hABc.measure_lt_top.ne
    have hvol_A : volume.real ((t • q) +ᵥ ((1 - t) • A)) = (1 - t) ^ 2 * volume.real A := by
      simp only [Measure.real, measure_vadd, Measure.addHaar_smul, ENNReal.toReal_mul]
      have hdim : Module.finrank ℝ E2 = 2 := by simp [E2]
      rw [hdim, ENNReal.toReal_ofReal (by positivity), abs_of_pos (pow_pos (sub_pos.mpr ht1') 2)]
    rw [hvol_A] at hvol_le
    calc (1 - t) * Real.sqrt (volume.real A) = Real.sqrt ((1 - t) ^ 2 * volume.real A) := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (sub_pos.mpr ht1').le]
      _ ≤ Real.sqrt (volume.real ((1 - t) • A + t • B)) := Real.sqrt_le_sqrt hvol_le
  have hApos : 0 < volume.real A := lt_of_le_of_ne measureReal_nonneg (Ne.symm hA0)
  have hBpos : 0 < volume.real B := lt_of_le_of_ne measureReal_nonneg (Ne.symm hB0)
  set rA : ℝ := Real.sqrt (volume.real A)
  set rB : ℝ := Real.sqrt (volume.real B)
  have hrA : 0 < rA := Real.sqrt_pos.mpr hApos
  have hrB : 0 < rB := Real.sqrt_pos.mpr hBpos
  let A' : Set E2 := rA⁻¹ • A
  let B' : Set E2 := rB⁻¹ • B
  set S : ℝ := (1 - t) * rA + t * rB
  have hS : 0 < S := by nlinarith
  set lam : ℝ := (t * rB) / S
  have hlam0 : 0 < lam := div_pos (mul_pos ht0' hrB) hS
  have hlam1 : lam < 1 := (div_lt_one hS).mpr (by nlinarith)
  have h1lam : 1 - lam = ((1 - t) * rA) / S := by
    simp only [lam]; field_simp [hS.ne']; dsimp only [S]; ring
  have hvolA' : volume.real A' = 1 := by
    simp only [A', Measure.real, Measure.addHaar_smul, ENNReal.toReal_mul]
    have hdim : Module.finrank ℝ E2 = 2 := by simp [E2]
    rw [hdim, ENNReal.toReal_ofReal (by positivity), abs_of_pos (pow_pos (inv_pos.mpr hrA) 2), inv_pow,
      Real.sq_sqrt hApos.le]
    exact inv_mul_cancel₀ hApos.ne'
  have hvolB' : volume.real B' = 1 := by
    simp only [B', Measure.real, Measure.addHaar_smul, ENNReal.toReal_mul]
    have hdim : Module.finrank ℝ E2 = 2 := by simp [E2]
    rw [hdim, ENNReal.toReal_ofReal (by positivity), abs_of_pos (pow_pos (inv_pos.mpr hrB) 2), inv_pow,
      Real.sq_sqrt hBpos.le]
    exact inv_mul_cancel₀ hBpos.ne'
  let C' : Set E2 := (1 - lam) • A' + lam • B'
  have hC'_ge1 : 1 ≤ volume.real C' :=
    bm_2d_unit (hAc.image (continuous_const_smul rA⁻¹)) (hAv.smul _) hvolA'
      (hBc.image (continuous_const_smul rB⁻¹)) (hBv.smul _) hvolB' hlam0 hlam1
  have hscale_eq : (1 - t) • A + t • B = S • C' := by
    ext w
    simp only [C', Set.mem_add, mem_smul_set]
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
      refine ⟨(1 - lam) • (rA⁻¹ • x) + lam • (rB⁻¹ • y),
        ⟨(1 - lam) • (rA⁻¹ • x), ⟨rA⁻¹ • x, ⟨x, hx, rfl⟩, rfl⟩,
          lam • (rB⁻¹ • y), ⟨rB⁻¹ • y, ⟨y, hy, rfl⟩, rfl⟩, rfl⟩, ?_⟩
      rw [smul_add, smul_smul, smul_smul, smul_smul, smul_smul, h1lam]
      have h1 : S * ((1 - t) * rA / S) * rA⁻¹ = 1 - t := by field_simp [hS.ne', hrA.ne']
      have h2 : S * lam * rB⁻¹ = t := by simp only [lam]; field_simp [hS.ne', hrB.ne']
      rw [h1, h2]
    · rintro ⟨_, ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, _, ⟨_, ⟨y, hy, rfl⟩, rfl⟩, rfl⟩, rfl⟩
      refine ⟨(1 - t) • x, ⟨x, hx, rfl⟩, t • y, ⟨y, hy, rfl⟩, ?_⟩
      change (1 - t) • x + t • y = S • ((1 - lam) • (rA⁻¹ • x) + lam • (rB⁻¹ • y))
      rw [smul_add, smul_smul, smul_smul, smul_smul, smul_smul, h1lam]
      have h1 : S * ((1 - t) * rA / S) * rA⁻¹ = 1 - t := by field_simp [hS.ne', hrA.ne']
      have h2 : S * lam * rB⁻¹ = t := by simp only [lam]; field_simp [hS.ne', hrB.ne']
      rw [h1, h2]
  have hvol_S : volume.real ((1 - t) • A + t • B) = S ^ 2 * volume.real C' := by
    rw [hscale_eq]
    simp only [Measure.real, Measure.addHaar_smul, ENNReal.toReal_mul]
    have hdim : Module.finrank ℝ E2 = 2 := by simp [E2]
    rw [hdim, ENNReal.toReal_ofReal (by positivity), abs_of_pos (pow_pos hS 2)]
  calc S = Real.sqrt (S ^ 2 * 1) := by rw [mul_one, Real.sqrt_sq hS.le]
    _ ≤ Real.sqrt (S ^ 2 * volume.real C') := Real.sqrt_le_sqrt (by nlinarith)
    _ = Real.sqrt (volume.real ((1 - t) • A + t • B)) := by rw [hvol_S]

/-- Fubini volume and first moment of a compact convex set in `E` along an orthonormal frame `b`. -/
lemma volume_real_E_eq_integral_slices (b : OrthonormalBasis (Fin 3) ℝ E)
    {A : Set E} (hAc : IsCompact A) (hAv : Convex ℝ A) (hAn : A.Nonempty) :
    let x₀ := sInf ((fun p : E => ⟪b 0, p⟫) '' A)
    let x₁ := sSup ((fun p : E => ⟪b 0, p⟫) '' A)
    let f : ℝ → ℝ := fun x => volume.real {w : E2 | planeMap b x w ∈ A}
    volume.real A = ∫ x in x₀..x₁, f x ∧
    IntegrableOn f (Icc x₀ x₁) ∧
    ConcaveOn ℝ (Icc x₀ x₁) (fun x => Real.sqrt (f x)) ∧
    x₀ ≤ x₁ ∧
    ⟪b 0, ∫ p in A, p⟫ = ∫ x in x₀..x₁, x * f x := by
  intro x₀ x₁ f
  have hproj_comp : IsCompact ((fun p : E => ⟪b 0, p⟫) '' A) :=
    hAc.image (continuous_const.inner continuous_id)
  have hproj_conv : Convex ℝ ((fun p : E => ⟪b 0, p⟫) '' A) :=
    hAv.linear_image (innerSL ℝ (b 0)).toLinearMap
  have hproj_ne : ((fun p : E => ⟪b 0, p⟫) '' A).Nonempty := hAn.image _
  have hproj_eq : (fun p : E => ⟪b 0, p⟫) '' A = Icc x₀ x₁ :=
    compact_convex_real_eq_Icc hproj_comp hproj_conv hproj_ne
  have hx01 : x₀ ≤ x₁ := le_csSup hproj_comp.bddAbove (hproj_comp.isClosed.csInf_mem hproj_ne hproj_comp.bddBelow)
  have hA_meas : MeasurableSet A := hAc.isClosed.measurableSet
  let A' : Set (ℝ × E2) := (frameMeasEquiv b).symm ⁻¹' A
  have hA'_meas : MeasurableSet A' := hA_meas.preimage (frameMeasEquiv b).symm.measurable
  have hvol_eq : volume A = (volume.prod volume) A' := by
    have hmp := (volume_preserving_frameMeasEquiv b).symm
    rw [← hmp.measure_preimage hA_meas.nullMeasurableSet]
  have hf_eq : ∀ x : ℝ, volume (Prod.mk x ⁻¹' A') = ENNReal.ofReal (f x) := by
    intro x
    have hset : Prod.mk x ⁻¹' A' = {w : E2 | planeMap b x w ∈ A} := by
      ext w; simp [A', frameMeasEquiv_symm_apply]
    rw [hset]
    have hsl_comp : IsCompact {w : E2 | planeMap b x w ∈ A} :=
      (planeMap_isometry b x).isClosedEmbedding.isCompact_preimage hAc
    exact (ENNReal.ofReal_toReal hsl_comp.measure_lt_top.ne).symm
  have hlint : volume A = ∫⁻ x : ℝ, ENNReal.ofReal (f x) := by
    rw [hvol_eq, Measure.prod_apply hA'_meas]
    exact lintegral_congr hf_eq
  have hf_supp : ∀ x : ℝ, x ∉ Icc x₀ x₁ → f x = 0 := by
    intro x hx
    have hemp : {w : E2 | planeMap b x w ∈ A} = ∅ := by
      ext w; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      intro hmem
      apply hx; rw [← hproj_eq]
      exact ⟨planeMap b x w, hmem, inner_planeMap b x w⟩
    simp [f, hemp]
  have hf_meas : Measurable f := by
    have hm : Measurable (fun x : ℝ => volume (Prod.mk x ⁻¹' A')) :=
      measurable_measure_prodMk_left hA'_meas
    have hfeq' : f = fun x => (volume (Prod.mk x ⁻¹' A')).toReal := by
      ext x; rw [hf_eq x, ENNReal.toReal_ofReal measureReal_nonneg]
    rw [hfeq']
    exact hm.ennreal_toReal
  have hf_int_all : Integrable f := by
    refine ⟨hf_meas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun _ => measureReal_nonneg)]
    rw [← hlint]
    exact hAc.measure_lt_top
  have hvol_real : volume.real A = ∫ x in x₀..x₁, f x := by
    rw [Measure.real, hlint,
      ← integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ => measureReal_nonneg)
        hf_meas.aestronglyMeasurable]
    rw [intervalIntegral.integral_of_le hx01, ← integral_Icc_eq_integral_Ioc]
    symm
    exact setIntegral_eq_integral_of_forall_compl_eq_zero hf_supp
  have hconc : ConcaveOn ℝ (Icc x₀ x₁) (fun x => Real.sqrt (f x)) := by
    refine ⟨convex_Icc x₀ x₁, fun x hx y hy c d hc hd hcd => ?_⟩
    have hSx_c : IsCompact {w : E2 | planeMap b x w ∈ A} :=
      (planeMap_isometry b x).isClosedEmbedding.isCompact_preimage hAc
    have hSy_c : IsCompact {w : E2 | planeMap b y w ∈ A} :=
      (planeMap_isometry b y).isClosedEmbedding.isCompact_preimage hAc
    have hSx_n : {w : E2 | planeMap b x w ∈ A}.Nonempty := by
      rw [← hproj_eq] at hx; rcases hx with ⟨p, hp, hpx⟩
      have hmem : p ∈ range (planeMap b x) := by rw [planeMap_range]; exact hpx
      rcases hmem with ⟨w, hw⟩
      exact ⟨w, by change planeMap b x w ∈ A; rwa [hw]⟩
    have hSy_n : {w : E2 | planeMap b y w ∈ A}.Nonempty := by
      rw [← hproj_eq] at hy; rcases hy with ⟨p, hp, hpy⟩
      have hmem : p ∈ range (planeMap b y) := by rw [planeMap_range]; exact hpy
      rcases hmem with ⟨w, hw⟩
      exact ⟨w, by change planeMap b y w ∈ A; rwa [hw]⟩
    have hSx_v : Convex ℝ {w : E2 | planeMap b x w ∈ A} := by
      intro w₁ hw₁ w₂ hw₂ a₁ a₂ ha₁ ha₂ ha12
      have hcomb : planeMap b x (a₁ • w₁ + a₂ • w₂) =
          a₁ • planeMap b x w₁ + a₂ • planeMap b x w₂ := by
        simp only [planeMap, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, smul_add, smul_smul]
        have hx1 : x • b 0 = (a₁ * x) • b 0 + (a₂ * x) • b 0 := by
          rw [← add_smul, ← add_mul, ha12, one_mul]
        rw [hx1]; module
      show planeMap b x (a₁ • w₁ + a₂ • w₂) ∈ A
      rw [hcomb]; exact hAv hw₁ hw₂ ha₁ ha₂ ha12
    have hSy_v : Convex ℝ {w : E2 | planeMap b y w ∈ A} := by
      intro w₁ hw₁ w₂ hw₂ a₁ a₂ ha₁ ha₂ ha12
      have hcomb : planeMap b y (a₁ • w₁ + a₂ • w₂) =
          a₁ • planeMap b y w₁ + a₂ • planeMap b y w₂ := by
        simp only [planeMap, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, smul_add, smul_smul]
        have hy1 : y • b 0 = (a₁ * y) • b 0 + (a₂ * y) • b 0 := by
          rw [← add_smul, ← add_mul, ha12, one_mul]
        rw [hy1]; module
      show planeMap b y (a₁ • w₁ + a₂ • w₂) ∈ A
      rw [hcomb]; exact hAv hw₁ hw₂ ha₁ ha₂ ha12
    have hsub : c • {w : E2 | planeMap b x w ∈ A} + d • {w : E2 | planeMap b y w ∈ A} ⊆
        {w : E2 | planeMap b (c * x + d * y) w ∈ A} := by
      rintro _ ⟨_, ⟨w₁, hw₁, rfl⟩, _, ⟨w₂, hw₂, rfl⟩, rfl⟩
      have hcomb : planeMap b (c * x + d * y) (c • w₁ + d • w₂) =
          c • planeMap b x w₁ + d • planeMap b y w₂ := by
        simp only [planeMap, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, smul_add, smul_smul]
        module
      show planeMap b (c * x + d * y) (c • w₁ + d • w₂) ∈ A
      rw [hcomb]; exact hAv hw₁ hw₂ hc hd hcd
    have hcd1 : c = 1 - d := by linarith
    rw [hcd1] at hsub ⊢
    have h1 := bm_2d hSx_c hSx_v hSx_n hSy_c hSy_v hSy_n hd (by linarith)
    have h2 : Real.sqrt (volume.real ((1 - d) • {w : E2 | planeMap b x w ∈ A} +
        d • {w : E2 | planeMap b y w ∈ A})) ≤ Real.sqrt (f ((1 - d) * x + d * y)) :=
      Real.sqrt_le_sqrt (measureReal_mono hsub
        ((planeMap_isometry b _).isClosedEmbedding.isCompact_preimage hAc).measure_lt_top.ne)
    simpa only [smul_eq_mul] using h1.trans h2
  -- First moment via ContinuousLinearMap.integral_comp_comm + Fubini
  have hmom : ⟪b 0, ∫ p in A, p⟫ = ∫ x in x₀..x₁, x * f x := by
    have hint_id : IntegrableOn (fun p : E => p) A := continuousOn_id.integrableOn_compact hAc
    have hcomm : ⟪b 0, ∫ p in A, p⟫ = ∫ p in A, ⟪b 0, p⟫ := by
      simpa using (ContinuousLinearMap.integral_comp_comm (innerSL ℝ (b 0)) hint_id).symm
    rw [hcomm, ← integral_indicator hA_meas]
    have hmp := (volume_preserving_frameMeasEquiv b).symm
    rw [← hmp.integral_comp' (g := A.indicator (fun p : E => ⟪b 0, p⟫))]
    have hfn_eq : (fun q : ℝ × E2 => A.indicator (fun p : E => ⟪b 0, p⟫) ((frameMeasEquiv b).symm q)) =
        (fun q : ℝ × E2 => A'.indicator (fun q : ℝ × E2 => q.1) q) := by
      ext ⟨x, w⟩
      by_cases hmem : (x, w) ∈ A'
      · have hp : planeMap b x w ∈ A := by
          simpa [A', frameMeasEquiv_symm_apply] using hmem
        simp [hmem, frameMeasEquiv_symm_apply, hp, inner_planeMap]
      · have hp : planeMap b x w ∉ A := by
          simpa [A', frameMeasEquiv_symm_apply] using hmem
        simp [hmem, frameMeasEquiv_symm_apply, hp]
    rw [hfn_eq]
    have hint_A' : Integrable (A'.indicator (fun q : ℝ × E2 => q.1)) (volume.prod volume) := by
      change Integrable (fun q : ℝ × E2 => A'.indicator (fun q : ℝ × E2 => q.1) q) (volume.prod volume)
      rw [← hfn_eq]
      exact (hmp.integrable_comp_emb (frameMeasEquiv b).symm.measurableEmbedding).mpr
        ((continuous_const.inner continuous_id).continuousOn.integrableOn_compact hAc |>.integrable_indicator hA_meas)
    rw [integral_prod _ hint_A']
    have hinner : ∀ x : ℝ, ∫ w : E2, A'.indicator (fun q : ℝ × E2 => q.1) (x, w) = x * f x := by
      intro x
      have hfun : (fun w : E2 => A'.indicator (fun q : ℝ × E2 => q.1) (x, w)) =
          {w : E2 | planeMap b x w ∈ A}.indicator (fun _ => x) := by
        ext w
        by_cases hw : planeMap b x w ∈ A
        · have hw' : (x, w) ∈ A' := by simpa [A', frameMeasEquiv_symm_apply] using hw
          simp [hw, hw']
        · have hw' : (x, w) ∉ A' := by simpa [A', frameMeasEquiv_symm_apply] using hw
          simp [hw, hw']
      have hmeas_sl : MeasurableSet {w : E2 | planeMap b x w ∈ A} :=
        ((planeMap_isometry b x).isClosedEmbedding.isCompact_preimage hAc).isClosed.measurableSet
      rw [hfun, integral_indicator hmeas_sl, setIntegral_const, smul_eq_mul, mul_comm]
    simp_rw [hinner]
    rw [intervalIntegral.integral_of_le hx01, ← integral_Icc_eq_integral_Ioc]
    symm
    exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by rw [hf_supp x hx, mul_zero]
  exact ⟨hvol_real, hf_int_all.integrableOn, hconc, hx01, hmom⟩

/-- Directional helper for 3D Brunn-Minkowski unit-volume sets along any unit vector `v`. -/
lemma bm_3d_unit_dir {A B : Set E} (hAc : IsCompact A) (hAv : Convex ℝ A) (hvolA : volume.real A = 1)
    (hBc : IsCompact B) (hBv : Convex ℝ B) (hvolB : volume.real B = 1)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (v : E) (hv : ‖v‖ = 1) :
    1 ≤ volume.real ((1 - t) • A + t • B) ∧
    (volume.real ((1 - t) • A + t • B) = 1 →
      sSup ((fun p : E => ⟪v, p⟫) '' A) - sSup ((fun p : E => ⟪v, p⟫) '' B) =
        ⟪v, (∫ p in A, p) - (∫ p in B, p)⟫) := by
  have hAn : A.Nonempty := by
    by_contra hemp; rw [not_nonempty_iff_eq_empty] at hemp; simp [hemp] at hvolA
  have hBn : B.Nonempty := by
    by_contra hemp; rw [not_nonempty_iff_eq_empty] at hemp; simp [hemp] at hvolB
  obtain ⟨b, hb⟩ := exists_orthonormalBasis_first v hv
  let C : Set E := (1 - t) • A + t • B
  have hCc : IsCompact C :=
    (hAc.image (continuous_const_smul (1 - t))).add (hBc.image (continuous_const_smul t))
  have hCv : Convex ℝ C := (hAv.smul _).add (hBv.smul _)
  have hCn : C.Nonempty := (hAn.image _).add (hBn.image _)
  obtain ⟨hAfub, hAint, hAconc, hx01_le, hAmom⟩ := volume_real_E_eq_integral_slices b hAc hAv hAn
  obtain ⟨hBfub, hBint, hBconc, hy01_le, hBmom⟩ := volume_real_E_eq_integral_slices b hBc hBv hBn
  obtain ⟨hCfub, hCint, _, _, _⟩ := volume_real_E_eq_integral_slices b hCc hCv hCn
  set x₀ := sInf ((fun p : E => ⟪b 0, p⟫) '' A)
  set x₁ := sSup ((fun p : E => ⟪b 0, p⟫) '' A)
  set y₀ := sInf ((fun p : E => ⟪b 0, p⟫) '' B)
  set y₁ := sSup ((fun p : E => ⟪b 0, p⟫) '' B)
  set z₀ := sInf ((fun p : E => ⟪b 0, p⟫) '' C)
  set z₁ := sSup ((fun p : E => ⟪b 0, p⟫) '' C)
  let f : ℝ → ℝ := fun x => volume.real {w : E2 | planeMap b x w ∈ A}
  let g : ℝ → ℝ := fun y => volume.real {w : E2 | planeMap b y w ∈ B}
  let h : ℝ → ℝ := fun z => volume.real {w : E2 | planeMap b z w ∈ C}
  have hx01 : x₀ < x₁ := by
    refine lt_of_le_of_ne hx01_le fun heq => ?_
    rw [heq, intervalIntegral.integral_same] at hAfub; linarith [hvolA]
  have hy01 : y₀ < y₁ := by
    refine lt_of_le_of_ne hy01_le fun heq => ?_
    rw [heq, intervalIntegral.integral_same] at hBfub; linarith [hvolB]
  have hf_pos : ∀ x ∈ Ioo x₀ x₁, 0 < f x :=
    sqrt_concave_pos_of_integral_pos hx01 hAconc (fun _ => measureReal_nonneg) (by linarith [hAfub, hvolA])
  have hg_pos : ∀ y ∈ Ioo y₀ y₁, 0 < g y :=
    sqrt_concave_pos_of_integral_pos hy01 hBconc (fun _ => measureReal_nonneg) (by linarith [hBfub, hvolB])
  have hf_cont : ContinuousOn f (Ioo x₀ x₁) := by
    have hsq : ContinuousOn (fun x => (Real.sqrt (f x)) ^ 2) (Ioo x₀ x₁) := by
      have h := hAconc.continuousOn_interior; rw [interior_Icc] at h; exact h.pow 2
    exact hsq.congr fun x _ => (Real.sq_sqrt measureReal_nonneg).symm
  have hg_cont : ContinuousOn g (Ioo y₀ y₁) := by
    have hsq : ContinuousOn (fun y => (Real.sqrt (g y)) ^ 2) (Ioo y₀ y₁) := by
      have h := hBconc.continuousOn_interior; rw [interior_Icc] at h; exact h.pow 2
    exact hsq.congr fun y _ => (Real.sq_sqrt measureReal_nonneg).symm
  have hAp := compact_convex_real_eq_Icc (hAc.image (continuous_const.inner continuous_id))
    (hAv.linear_image (innerSL ℝ (b 0)).toLinearMap) (hAn.image _)
  have hBp := compact_convex_real_eq_Icc (hBc.image (continuous_const.inner continuous_id))
    (hBv.linear_image (innerSL ℝ (b 0)).toLinearMap) (hBn.image _)
  have hz0_eq : z₀ = (1 - t) * x₀ + t * y₀ := by
    have hCp_bd : BddBelow ((fun p : E => ⟪b 0, p⟫) '' C) :=
      (hCc.image (continuous_const.inner continuous_id)).bddBelow
    apply le_antisymm
    · rcases (hAp ▸ left_mem_Icc.mpr hx01.le) with ⟨px, hpx, hpx0⟩
      rcases (hBp ▸ left_mem_Icc.mpr hy01.le) with ⟨py, hpy, hpy0⟩
      refine csInf_le hCp_bd ⟨(1 - t) • px + t • py,
        ⟨(1 - t) • px, ⟨px, hpx, rfl⟩, t • py, ⟨py, hpy, rfl⟩, rfl⟩, ?_⟩
      change ⟪b 0, px⟫ = x₀ at hpx0; change ⟪b 0, py⟫ = y₀ at hpy0
      dsimp only; rw [inner_add_right, inner_smul_right, inner_smul_right, hpx0, hpy0]
    · refine le_csInf (hCn.image _) ?_
      rintro _ ⟨_, ⟨_, ⟨px, hpx, rfl⟩, _, ⟨py, hpy, rfl⟩, rfl⟩, rfl⟩
      have h1 : x₀ ≤ ⟪b 0, px⟫ := (hAp ▸ mem_image_of_mem (fun p : E => ⟪b 0, p⟫) hpx).1
      have h2 : y₀ ≤ ⟪b 0, py⟫ := (hBp ▸ mem_image_of_mem (fun p : E => ⟪b 0, p⟫) hpy).1
      dsimp only; rw [inner_add_right, inner_smul_right, inner_smul_right]; nlinarith
  have hz1_eq : z₁ = (1 - t) * x₁ + t * y₁ := by
    have hCp_bd : BddAbove ((fun p : E => ⟪b 0, p⟫) '' C) :=
      (hCc.image (continuous_const.inner continuous_id)).bddAbove
    apply le_antisymm
    · refine csSup_le (hCn.image _) ?_
      rintro _ ⟨_, ⟨_, ⟨px, hpx, rfl⟩, _, ⟨py, hpy, rfl⟩, rfl⟩, rfl⟩
      have h1 : ⟪b 0, px⟫ ≤ x₁ := (hAp ▸ mem_image_of_mem (fun p : E => ⟪b 0, p⟫) hpx).2
      have h2 : ⟪b 0, py⟫ ≤ y₁ := (hBp ▸ mem_image_of_mem (fun p : E => ⟪b 0, p⟫) hpy).2
      dsimp only; rw [inner_add_right, inner_smul_right, inner_smul_right]; nlinarith
    · rcases (hAp ▸ right_mem_Icc.mpr hx01.le) with ⟨px, hpx, hpx1⟩
      rcases (hBp ▸ right_mem_Icc.mpr hy01.le) with ⟨py, hpy, hpy1⟩
      refine le_csSup hCp_bd ⟨(1 - t) • px + t • py,
        ⟨(1 - t) • px, ⟨px, hpx, rfl⟩, t • py, ⟨py, hpy, rfl⟩, rfl⟩, ?_⟩
      change ⟪b 0, px⟫ = x₁ at hpx1; change ⟪b 0, py⟫ = y₁ at hpy1
      dsimp only; rw [inner_add_right, inner_smul_right, inner_smul_right, hpx1, hpy1]
  have hpt : ∀ x ∈ Ioo x₀ x₁, ∀ y ∈ Ioo y₀ y₁,
      ((1 - t) * Real.sqrt (f x) + t * Real.sqrt (g y)) ^ 2 ≤ h ((1 - t) * x + t * y) := by
    intro x hx y hy
    have hSx_c : IsCompact {w : E2 | planeMap b x w ∈ A} :=
      (planeMap_isometry b x).isClosedEmbedding.isCompact_preimage hAc
    have hSy_c : IsCompact {w : E2 | planeMap b y w ∈ B} :=
      (planeMap_isometry b y).isClosedEmbedding.isCompact_preimage hBc
    have hSx_n : {w : E2 | planeMap b x w ∈ A}.Nonempty := by
      rcases (hAp ▸ Ioo_subset_Icc_self hx) with ⟨p, hp, hpx⟩
      have hmem : p ∈ range (planeMap b x) := by rw [planeMap_range]; exact hpx
      rcases hmem with ⟨w, hw⟩; exact ⟨w, by change planeMap b x w ∈ A; rwa [hw]⟩
    have hSy_n : {w : E2 | planeMap b y w ∈ B}.Nonempty := by
      rcases (hBp ▸ Ioo_subset_Icc_self hy) with ⟨p, hp, hpy⟩
      have hmem : p ∈ range (planeMap b y) := by rw [planeMap_range]; exact hpy
      rcases hmem with ⟨w, hw⟩; exact ⟨w, by change planeMap b y w ∈ B; rwa [hw]⟩
    have hSx_v : Convex ℝ {w : E2 | planeMap b x w ∈ A} := by
      intro w₁ hw₁ w₂ hw₂ a₁ a₂ ha₁ ha₂ ha12
      have hcomb : planeMap b x (a₁ • w₁ + a₂ • w₂) =
          a₁ • planeMap b x w₁ + a₂ • planeMap b x w₂ := by
        simp only [planeMap, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, smul_add, smul_smul]
        have hx1 : x • b 0 = (a₁ * x) • b 0 + (a₂ * x) • b 0 := by rw [← add_smul, ← add_mul, ha12, one_mul]
        rw [hx1]; module
      show planeMap b x (a₁ • w₁ + a₂ • w₂) ∈ A; rw [hcomb]; exact hAv hw₁ hw₂ ha₁ ha₂ ha12
    have hSy_v : Convex ℝ {w : E2 | planeMap b y w ∈ B} := by
      intro w₁ hw₁ w₂ hw₂ a₁ a₂ ha₁ ha₂ ha12
      have hcomb : planeMap b y (a₁ • w₁ + a₂ • w₂) =
          a₁ • planeMap b y w₁ + a₂ • planeMap b y w₂ := by
        simp only [planeMap, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, smul_add, smul_smul]
        have hy1 : y • b 0 = (a₁ * y) • b 0 + (a₂ * y) • b 0 := by rw [← add_smul, ← add_mul, ha12, one_mul]
        rw [hy1]; module
      show planeMap b y (a₁ • w₁ + a₂ • w₂) ∈ B; rw [hcomb]; exact hBv hw₁ hw₂ ha₁ ha₂ ha12
    have hsub : (1 - t) • {w : E2 | planeMap b x w ∈ A} + t • {w : E2 | planeMap b y w ∈ B} ⊆
        {w : E2 | planeMap b ((1 - t) * x + t * y) w ∈ C} := by
      rintro _ ⟨_, ⟨w₁, hw₁, rfl⟩, _, ⟨w₂, hw₂, rfl⟩, rfl⟩
      have hcomb : planeMap b ((1 - t) * x + t * y) ((1 - t) • w₁ + t • w₂) =
          (1 - t) • planeMap b x w₁ + t • planeMap b y w₂ := by
        simp only [planeMap, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, smul_add, smul_smul]; module
      show planeMap b ((1 - t) * x + t * y) ((1 - t) • w₁ + t • w₂) ∈ C
      rw [hcomb]
      exact ⟨(1 - t) • planeMap b x w₁, ⟨_, hw₁, rfl⟩, t • planeMap b y w₂, ⟨_, hw₂, rfl⟩, rfl⟩
    have h1 := bm_2d hSx_c hSx_v hSx_n hSy_c hSy_v hSy_n ht0.le ht1.le
    have hSc_c : IsCompact {w : E2 | planeMap b ((1 - t) * x + t * y) w ∈ C} :=
      (planeMap_isometry b _).isClosedEmbedding.isCompact_preimage hCc
    have h2 := measureReal_mono hsub (hSc_c.measure_lt_top (μ := volume)).ne
    have hnn : 0 ≤ (1 - t) * Real.sqrt (f x) + t * Real.sqrt (g y) := by
      have := Real.sqrt_nonneg (f x); have := Real.sqrt_nonneg (g y); nlinarith
    calc ((1 - t) * Real.sqrt (f x) + t * Real.sqrt (g y)) ^ 2
        ≤ (Real.sqrt (volume.real ((1 - t) • {w : E2 | planeMap b x w ∈ A} +
            t • {w : E2 | planeMap b y w ∈ B}))) ^ 2 := pow_le_pow_left₀ hnn h1 2
      _ = volume.real ((1 - t) • {w : E2 | planeMap b x w ∈ A} +
            t • {w : E2 | planeMap b y w ∈ B}) := Real.sq_sqrt measureReal_nonneg
      _ ≤ h ((1 - t) * x + t * y) := h2
  obtain ⟨hq1, hq2⟩ := quantile_ineq_3d hx01 hy01 ht0 ht1 hf_cont hf_pos hAint (hAfub.symm.trans hvolA)
    hg_cont hg_pos hBint (hBfub.symm.trans hvolB) (fun _ => measureReal_nonneg)
    (by rw [← hz0_eq, ← hz1_eq]; exact hCint) hpt
  constructor
  · rw [show (1 - t) • A + t • B = C from rfl, hCfub, hz0_eq, hz1_eq]; exact hq1
  · intro heq1
    rw [show (1 - t) • A + t • B = C from rfl, hCfub, hz0_eq, hz1_eq] at heq1
    have hdiff := hq2 heq1
    rw [← hAmom, ← hBmom, ← inner_sub_right, hb] at hdiff
    simpa only [x₁, y₁, hb] using hdiff

/-- 3D Brunn-Minkowski for unit-volume compact convex sets, together with the equality case! -/
lemma bm_3d_unit {A B : Set E} (hAc : IsCompact A) (hAv : Convex ℝ A) (hvolA : volume.real A = 1)
    (hBc : IsCompact B) (hBv : Convex ℝ B) (hvolB : volume.real B = 1)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    1 ≤ volume.real ((1 - t) • A + t • B) ∧
    (volume.real ((1 - t) • A + t • B) = 1 → ∃ a : E, A = a +ᵥ B) := by
  have hAn : A.Nonempty := by
    by_contra hemp; rw [not_nonempty_iff_eq_empty] at hemp; simp [hemp] at hvolA
  have hBn : B.Nonempty := by
    by_contra hemp; rw [not_nonempty_iff_eq_empty] at hemp; simp [hemp] at hvolB
  have hu0 : ‖WithLp.toLp 2 ![(1 : ℝ), 0, 0]‖ = 1 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]; simp
  refine ⟨(bm_3d_unit_dir hAc hAv hvolA hBc hBv hvolB ht0 ht1 _ hu0).1, fun heq1 => ?_⟩
  let a : E := (∫ p in A, p) - (∫ p in B, p)
  refine ⟨a, ?_⟩
  have hsup_eq : ∀ v : E, ‖v‖ = 1 →
      sSup ((fun p : E => ⟪v, p⟫) '' A) = sSup ((fun p : E => ⟪v, p⟫) '' (a +ᵥ B)) := by
    intro v hv
    have hdiff := (bm_3d_unit_dir hAc hAv hvolA hBc hBv hvolB ht0 ht1 v hv).2 heq1
    have hshift : (fun p : E => ⟪v, p⟫) '' (a +ᵥ B) =
        (fun r : ℝ => ⟪v, a⟫ + r) '' ((fun p : E => ⟪v, p⟫) '' B) := by
      ext r; simp only [mem_image, mem_vadd_set]
      constructor
      · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
        exact ⟨⟪v, p⟫, ⟨p, hp, rfl⟩, by rw [vadd_eq_add, inner_add_right]⟩
      · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
        exact ⟨a +ᵥ p, ⟨p, hp, rfl⟩, by rw [vadd_eq_add, inner_add_right]⟩
    have hsup_shift : sSup ((fun p : E => ⟪v, p⟫) '' (a +ᵥ B)) =
        ⟪v, a⟫ + sSup ((fun p : E => ⟪v, p⟫) '' B) := by
      rw [hshift]
      have hbd : BddAbove ((fun p : E => ⟪v, p⟫) '' B) :=
        (hBc.image (continuous_const.inner continuous_id)).bddAbove
      apply le_antisymm
      · refine csSup_le ((hBn.image _).image _) ?_
        rintro _ ⟨r, hr, rfl⟩
        linarith [le_csSup hbd hr]
      · rw [← le_sub_iff_add_le']
        refine csSup_le (hBn.image _) ?_
        intro r hr
        have hbd' : BddAbove ((fun r : ℝ => ⟪v, a⟫ + r) '' ((fun p : E => ⟪v, p⟫) '' B)) :=
          ((hBc.image (continuous_const.inner continuous_id)).image (continuous_const.add continuous_id)).bddAbove
        linarith [le_csSup hbd' (mem_image_of_mem _ hr)]
    linarith [hsup_shift]
  have hsub_of_sup : ∀ X Y : Set E, IsCompact X → Convex ℝ X → X.Nonempty →
      IsCompact Y → Convex ℝ Y → Y.Nonempty →
      (∀ v : E, ‖v‖ = 1 → sSup ((fun p : E => ⟪v, p⟫) '' X) ≤ sSup ((fun p : E => ⟪v, p⟫) '' Y)) →
      X ⊆ Y := by
    intro X Y hXc _ _ hYc hYv hYn hle x hxX
    by_contra hxnotY
    obtain ⟨f, α, hltX, hgtY⟩ := geometric_hahn_banach_point_closed hYv hYc.isClosed hxnotY
    obtain ⟨w, hw⟩ := linearMap_eq_inner f.toLinearMap
    have hw_ne : w ≠ 0 := by
      intro h0
      rcases hYn with ⟨y, hy⟩
      have h1 := hltX; have h2 := hgtY y hy
      change f.toLinearMap x < α at h1; change α < f.toLinearMap y at h2
      rw [hw, h0, inner_zero_left] at h1 h2; linarith
    have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
    let v : E := -(‖w‖⁻¹ • w)
    have hv : ‖v‖ = 1 := by
      dsimp only [v]
      rw [norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hwn.le), inv_mul_cancel₀ hwn.ne']
    have hsupY : sSup ((fun p : E => ⟪v, p⟫) '' Y) ≤ (-α) / ‖w‖ := by
      refine csSup_le (hYn.image _) ?_
      rintro _ ⟨y, hy, rfl⟩
      have h1 : α < ⟪w, y⟫ := by rw [← hw y]; exact hgtY y hy
      dsimp only [v]
      rw [inner_neg_left, inner_smul_left, RCLike.conj_to_real, inv_mul_eq_div, ← neg_div]
      exact div_le_div_of_nonneg_right (by linarith) hwn.le
    have hsupX : (-α) / ‖w‖ < sSup ((fun p : E => ⟪v, p⟫) '' X) := by
      have h2 : ⟪w, x⟫ < α := by rw [← hw x]; exact hltX
      have hlt : (-α) / ‖w‖ < ⟪v, x⟫ := by
        dsimp only [v]
        rw [inner_neg_left, inner_smul_left, RCLike.conj_to_real, inv_mul_eq_div, ← neg_div]
        exact div_lt_div_of_pos_right (by linarith) hwn
      exact lt_of_lt_of_le hlt
        (le_csSup (hXc.image (continuous_const.inner continuous_id)).bddAbove (mem_image_of_mem _ hxX))
    linarith [hle v hv]
  apply Subset.antisymm
  · exact hsub_of_sup A (a +ᵥ B) hAc hAv hAn (hBc.vadd a) (hBv.vadd a) (hBn.image _)
      (fun v hv => (hsup_eq v hv).le)
  · exact hsub_of_sup (a +ᵥ B) A (hBc.vadd a) (hBv.vadd a) (hBn.image _) hAc hAv hAn
      (fun v hv => (hsup_eq v hv).ge)

/-- Full 3D Brunn-Minkowski inequality for compact convex sets of positive volume in `E`. -/
lemma bm_3d {A B : Set E} (hAc : IsCompact A) (hAv : Convex ℝ A) (hApos : 0 < volume.real A)
    (hBc : IsCompact B) (hBv : Convex ℝ B) (hBpos : 0 < volume.real B)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (1 - t) * (volume.real A) ^ ((1 : ℝ) / 3) + t * (volume.real B) ^ ((1 : ℝ) / 3) ≤
      (volume.real ((1 - t) • A + t • B)) ^ ((1 : ℝ) / 3) := by
  have hAn : A.Nonempty := by
    by_contra hemp; rw [not_nonempty_iff_eq_empty] at hemp; simp [hemp] at hApos
  have hBn : B.Nonempty := by
    by_contra hemp; rw [not_nonempty_iff_eq_empty] at hemp; simp [hemp] at hBpos
  rcases eq_or_lt_of_le ht0 with rfl | ht0'
  · have h0B : (0 : ℝ) • B = {0} := by
      ext w; simp only [mem_smul_set, mem_singleton_iff]
      constructor
      · rintro ⟨_, _, rfl⟩; simp
      · rintro rfl; rcases hBn with ⟨b, hb⟩; exact ⟨b, hb, zero_smul ℝ b⟩
    simp [sub_zero, one_smul, h0B]
  rcases eq_or_lt_of_le ht1 with rfl | ht1'
  · have h0A : (0 : ℝ) • A = {0} := by
      ext w; simp only [mem_smul_set, mem_singleton_iff]
      constructor
      · rintro ⟨_, _, rfl⟩; simp
      · rintro rfl; rcases hAn with ⟨a, ha⟩; exact ⟨a, ha, zero_smul ℝ a⟩
    simp [sub_self, one_smul, h0A]
  set rA : ℝ := (volume.real A) ^ ((1 : ℝ) / 3)
  set rB : ℝ := (volume.real B) ^ ((1 : ℝ) / 3)
  have hrA : 0 < rA := Real.rpow_pos_of_pos hApos _
  have hrB : 0 < rB := Real.rpow_pos_of_pos hBpos _
  have hrA3 : rA ^ 3 = volume.real A := by
    dsimp only [rA]; rw [← Real.rpow_natCast, ← Real.rpow_mul hApos.le]; norm_num
  have hrB3 : rB ^ 3 = volume.real B := by
    dsimp only [rB]; rw [← Real.rpow_natCast, ← Real.rpow_mul hBpos.le]; norm_num
  let A' : Set E := rA⁻¹ • A
  let B' : Set E := rB⁻¹ • B
  set S : ℝ := (1 - t) * rA + t * rB
  have hS : 0 < S := by nlinarith
  set lam : ℝ := (t * rB) / S
  have hlam0 : 0 < lam := div_pos (mul_pos ht0' hrB) hS
  have hlam1 : lam < 1 := (div_lt_one hS).mpr (by nlinarith)
  have h1lam : 1 - lam = ((1 - t) * rA) / S := by
    simp only [lam]; field_simp [hS.ne']; dsimp only [S]; ring
  have hvolA' : volume.real A' = 1 := by
    simp only [A', Measure.real, Measure.addHaar_smul, ENNReal.toReal_mul]
    have hdim : Module.finrank ℝ E = 3 := by simp [E]
    rw [hdim, ENNReal.toReal_ofReal (by positivity), abs_of_pos (pow_pos (inv_pos.mpr hrA) 3), inv_pow, hrA3]
    exact inv_mul_cancel₀ hApos.ne'
  have hvolB' : volume.real B' = 1 := by
    simp only [B', Measure.real, Measure.addHaar_smul, ENNReal.toReal_mul]
    have hdim : Module.finrank ℝ E = 3 := by simp [E]
    rw [hdim, ENNReal.toReal_ofReal (by positivity), abs_of_pos (pow_pos (inv_pos.mpr hrB) 3), inv_pow, hrB3]
    exact inv_mul_cancel₀ hBpos.ne'
  let C' : Set E := (1 - lam) • A' + lam • B'
  have hC'_ge1 : 1 ≤ volume.real C' :=
    (bm_3d_unit (hAc.image (continuous_const_smul rA⁻¹)) (hAv.smul _) hvolA'
      (hBc.image (continuous_const_smul rB⁻¹)) (hBv.smul _) hvolB' hlam0 hlam1).1
  have hscale_eq : (1 - t) • A + t • B = S • C' := by
    ext w
    simp only [C', Set.mem_add, mem_smul_set]
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
      refine ⟨(1 - lam) • (rA⁻¹ • x) + lam • (rB⁻¹ • y),
        ⟨(1 - lam) • (rA⁻¹ • x), ⟨rA⁻¹ • x, ⟨x, hx, rfl⟩, rfl⟩,
          lam • (rB⁻¹ • y), ⟨rB⁻¹ • y, ⟨y, hy, rfl⟩, rfl⟩, rfl⟩, ?_⟩
      rw [smul_add, smul_smul, smul_smul, smul_smul, smul_smul, h1lam]
      have h1 : S * ((1 - t) * rA / S) * rA⁻¹ = 1 - t := by field_simp [hS.ne', hrA.ne']
      have h2 : S * lam * rB⁻¹ = t := by simp only [lam]; field_simp [hS.ne', hrB.ne']
      rw [h1, h2]
    · rintro ⟨_, ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, _, ⟨_, ⟨y, hy, rfl⟩, rfl⟩, rfl⟩, rfl⟩
      refine ⟨(1 - t) • x, ⟨x, hx, rfl⟩, t • y, ⟨y, hy, rfl⟩, ?_⟩
      change (1 - t) • x + t • y = S • ((1 - lam) • (rA⁻¹ • x) + lam • (rB⁻¹ • y))
      rw [smul_add, smul_smul, smul_smul, smul_smul, smul_smul, h1lam]
      have h1 : S * ((1 - t) * rA / S) * rA⁻¹ = 1 - t := by field_simp [hS.ne', hrA.ne']
      have h2 : S * lam * rB⁻¹ = t := by simp only [lam]; field_simp [hS.ne', hrB.ne']
      rw [h1, h2]
  have hvol_S : volume.real ((1 - t) • A + t • B) = S ^ 3 * volume.real C' := by
    rw [hscale_eq]
    simp only [Measure.real, Measure.addHaar_smul, ENNReal.toReal_mul]
    have hdim : Module.finrank ℝ E = 3 := by simp [E]
    rw [hdim, ENNReal.toReal_ofReal (by positivity), abs_of_pos (pow_pos hS 3)]
  have hS3 : S ^ 3 ≤ volume.real ((1 - t) • A + t • B) := by
    rw [hvol_S]; nlinarith [pow_pos hS 3]
  calc S = (S ^ 3) ^ ((1 : ℝ) / 3) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hS.le]; norm_num
    _ ≤ (volume.real ((1 - t) • A + t • B)) ^ ((1 : ℝ) / 3) :=
        Real.rpow_le_rpow (by positivity) hS3 (by positivity)

/-! ## Part 4: Lindelof's Theorem (Every Optimal Polyhedron is Circumscribed About a Sphere) -/

/-- Real-valued quadratic upper bound on parallel expansion volume `volume.real (P_t) ≤ V(P) + t * A(P) + C * t^2`. -/
lemma parallel_expansion_real_bound {P : Set E} (hP : OMA.S_mo_421549.polyhedron P)
    (h0 : (0 : E) ∈ interior P) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      volume.real (⋂ F ∈ OMA.S_mo_421549.faces P 2,
        {x : E | ⟪facetNormal P F, x⟫ ≤ facetHeight P F + t}) ≤
        volume.real P + t * ((OMA.S_mo_421549.area P).toReal / (c2 : ℝ)) + C * t ^ 2 := by
  set S := (faces_finite hP 2).toFinset
  let C : ℝ := ∑ F ∈ S,
    (1 / facetHeight P F + 1 / (3 * (facetHeight P F) ^ 2)) * ((μH[(2 : ℝ)] F).toReal / (c2 : ℝ))
  have hh_pos : ∀ F ∈ S, 0 < facetHeight P F := fun F hFS => by
    have hF := (Set.Finite.mem_toFinset _).mp hFS
    simpa using inner_lt_of_mem_interior h0 (facetNormal_spec hF).1 (facetNormal_spec hF).2.1
  have hC_nn : 0 ≤ C := by
    refine Finset.sum_nonneg fun F hFS => ?_
    have hh := hh_pos F hFS
    have hc2p : (0 : ℝ) < (c2 : ℝ) := c2_pos
    positivity
  refine ⟨C, hC_nn, fun t ht0 ht1 => ?_⟩
  let Pt : Set E := ⋂ F ∈ OMA.S_mo_421549.faces P 2,
    {x : E | ⟪facetNormal P F, x⟫ ≤ facetHeight P F + t}
  have hP_sub : P ⊆ Pt := by
    intro x hx
    simp only [Pt, mem_iInter, mem_ofPred_eq]
    intro F hF
    linarith [(facetNormal_spec hF).2.1 x hx]
  have hvol_diff := volume_parallel_expansion_le hP h0 ht0
  have hsum_ne_top : (∑ F ∈ S,
      ENNReal.ofReal (facetHeight P F * ((1 + t / facetHeight P F) ^ 3 - 1) / 3) *
        (c2 : ℝ≥0∞)⁻¹ * μH[(2 : ℝ)] F) ≠ ⊤ := by
    refine (ENNReal.sum_lt_top.mpr fun F hFS => ?_).ne
    have hF := (Set.Finite.mem_toFinset _).mp hFS
    have hc2_inv : (c2 : ℝ≥0∞)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr (by exact_mod_cast c2_pos.ne')
    exact ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hc2_inv.lt_top)
      (facet_hausdorff2_ne_top hP hF).lt_top
  have hdiff_ne_top : volume (Pt \ P) ≠ ⊤ := (lt_of_le_of_lt hvol_diff hsum_ne_top.lt_top).ne
  have hP_ne_top : volume P ≠ ⊤ := (volume_pos_and_ne_top hP).2
  have hPt_le : volume Pt ≤ volume P + volume (Pt \ P) := by
    calc volume Pt = volume (P ∪ (Pt \ P)) := by rw [union_sdiff_cancel hP_sub]
      _ ≤ volume P + volume (Pt \ P) := measure_union_le _ _
  have hPt_real : volume.real Pt ≤ volume.real P + volume.real (Pt \ P) := by
    simp only [Measure.real]
    rw [← ENNReal.toReal_add hP_ne_top hdiff_ne_top]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hP_ne_top, hdiff_ne_top⟩) hPt_le
  have hdiff_real : volume.real (Pt \ P) ≤
      t * ((OMA.S_mo_421549.area P).toReal / (c2 : ℝ)) + C * t ^ 2 := by
    have h1 : volume.real (Pt \ P) ≤
        (∑ F ∈ S, ENNReal.ofReal (facetHeight P F * ((1 + t / facetHeight P F) ^ 3 - 1) / 3) *
          (c2 : ℝ≥0∞)⁻¹ * μH[(2 : ℝ)] F).toReal :=
      ENNReal.toReal_mono hsum_ne_top hvol_diff
    rw [ENNReal.toReal_sum fun F hFS => by
      have hF := (Set.Finite.mem_toFinset _).mp hFS
      have hc2_inv : (c2 : ℝ≥0∞)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr (by exact_mod_cast c2_pos.ne')
      exact ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hc2_inv)
        (facet_hausdorff2_ne_top hP hF)] at h1
    have harea_sum : (OMA.S_mo_421549.area P).toReal / (c2 : ℝ) =
        ∑ F ∈ S, (μH[(2 : ℝ)] F).toReal / (c2 : ℝ) := by
      rw [area_eq_sum_facets hP, ENNReal.toReal_sum fun F hFS =>
        facet_hausdorff2_ne_top hP ((Set.Finite.mem_toFinset _).mp hFS), Finset.sum_div]
    rw [harea_sum, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine h1.trans (Finset.sum_le_sum fun F hFS => ?_)
    have hh := hh_pos F hFS
    have hnn_term : 0 ≤ facetHeight P F * ((1 + t / facetHeight P F) ^ 3 - 1) / 3 := by
      have h1le : (1 : ℝ) ≤ 1 + t / facetHeight P F := by linarith [div_nonneg ht0 hh.le]
      have hcube : (1 : ℝ) ≤ (1 + t / facetHeight P F) ^ 3 := one_le_pow₀ h1le
      nlinarith
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hnn_term, ENNReal.toReal_inv,
      ENNReal.coe_toReal]
    have hfac_eq : facetHeight P F * ((1 + t / facetHeight P F) ^ 3 - 1) / 3 =
        t + t ^ 2 / facetHeight P F + t ^ 3 / (3 * (facetHeight P F) ^ 2) := by
      field_simp [hh.ne']; ring
    have hfac_le : facetHeight P F * ((1 + t / facetHeight P F) ^ 3 - 1) / 3 ≤
        t + (1 / facetHeight P F + 1 / (3 * (facetHeight P F) ^ 2)) * t ^ 2 := by
      rw [hfac_eq]
      have ht3 : t ^ 3 ≤ t ^ 2 := by nlinarith
      have h3le : t ^ 3 / (3 * (facetHeight P F) ^ 2) ≤ t ^ 2 / (3 * (facetHeight P F) ^ 2) :=
        div_le_div_of_nonneg_right ht3 (by positivity)
      have hrhs : (1 / facetHeight P F + 1 / (3 * (facetHeight P F) ^ 2)) * t ^ 2 =
          t ^ 2 / facetHeight P F + t ^ 2 / (3 * (facetHeight P F) ^ 2) := by ring
      linarith
    have hareaF_nn : 0 ≤ (μH[(2 : ℝ)] F).toReal / (c2 : ℝ) := div_nonneg ENNReal.toReal_nonneg (NNReal.coe_nonneg _)
    have hrew : (facetHeight P F * ((1 + t / facetHeight P F) ^ 3 - 1) / 3) * (c2 : ℝ)⁻¹ * (μH[(2 : ℝ)] F).toReal =
        (facetHeight P F * ((1 + t / facetHeight P F) ^ 3 - 1) / 3) * ((μH[(2 : ℝ)] F).toReal / (c2 : ℝ)) := by ring
    rw [hrew]
    calc (facetHeight P F * ((1 + t / facetHeight P F) ^ 3 - 1) / 3) * ((μH[(2 : ℝ)] F).toReal / (c2 : ℝ))
        ≤ (t + (1 / facetHeight P F + 1 / (3 * (facetHeight P F) ^ 2)) * t ^ 2) *
            ((μH[(2 : ℝ)] F).toReal / (c2 : ℝ)) := mul_le_mul_of_nonneg_right hfac_le hareaF_nn
      _ = t * ((μH[(2 : ℝ)] F).toReal / (c2 : ℝ)) +
            (1 / facetHeight P F + 1 / (3 * (facetHeight P F) ^ 2)) * ((μH[(2 : ℝ)] F).toReal / (c2 : ℝ)) * t ^ 2 := by
          ring
  linarith

/-- Concavity helper for Lindelof's equality case: if `vol((1 - s) A + s B) ≤ 1 + D s^2` for small `s`,
then the midpoint `(1/2) A + (1/2) B` has volume `1`. -/
lemma lindelof_equality_midpoint {A B : Set E} (hAc : IsCompact A) (hAv : Convex ℝ A)
    (hvolA : volume.real A = 1) (hBc : IsCompact B) (hBv : Convex ℝ B) (hvolB : volume.real B = 1)
    {s₀ D : ℝ} (hs₀ : 0 < s₀) (hs₀_half : s₀ ≤ 1 / 2) (hD_nn : 0 ≤ D)
    (hupper : ∀ s : ℝ, 0 < s → s ≤ s₀ → volume.real ((1 - s) • A + s • B) ≤ 1 + D * s ^ 2) :
    volume.real ((1 / 2 : ℝ) • A + (1 / 2 : ℝ) • B) = 1 := by
  let M : Set E := (1 / 2 : ℝ) • A + (1 / 2 : ℝ) • B
  have hMeq : (1 - (1 / 2 : ℝ)) • A + (1 / 2 : ℝ) • B = M := by
    dsimp only [M]; norm_num
  have hM_ge1 : 1 ≤ volume.real M := by
    have h1 := (bm_3d_unit hAc hAv hvolA hBc hBv hvolB (t := 1 / 2) (by norm_num) (by norm_num)).1
    rwa [hMeq] at h1
  apply le_antisymm _ hM_ge1
  set m : ℝ := (volume.real M) ^ ((1 : ℝ) / 3)
  suffices hm_le1 : m ≤ 1 by
    have : m ^ 3 ≤ 1 ^ 3 := pow_le_pow_left₀ (by positivity) hm_le1 3
    have hm3 : m ^ 3 = volume.real M := by
      dsimp only [m]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
    linarith
  by_contra hm_gt1; push Not at hm_gt1
  set s : ℝ := min s₀ ((m - 1) / (D + 1))
  have hs0 : 0 < s := lt_min hs₀ (div_pos (by linarith) (by linarith))
  have hs_le : s ≤ s₀ := min_le_left _ _
  have hs_m : s ≤ (m - 1) / (D + 1) := min_le_right _ _
  have h1s : 0 < 1 - s := by linarith
  have hsub_M : (1 - 2 * s) • A + (2 * s) • M ⊆ (1 - s) • A + s • B := by
    rintro _ ⟨_, ⟨x, hxA, rfl⟩, _, ⟨_, ⟨_, ⟨y, hyA, rfl⟩, _, ⟨z, hzB, rfl⟩, rfl⟩, rfl⟩, rfl⟩
    have hxy : ((1 - 2 * s) / (1 - s)) • x + (s / (1 - s)) • y ∈ A :=
      hAv hxA hyA (div_nonneg (by linarith) h1s.le) (div_nonneg hs0.le h1s.le)
        (by field_simp [h1s.ne']; ring)
    refine ⟨(1 - s) • (((1 - 2 * s) / (1 - s)) • x + (s / (1 - s)) • y), ⟨_, hxy, rfl⟩,
      s • z, ⟨z, hzB, rfl⟩, ?_⟩
    change (1 - s) • (((1 - 2 * s) / (1 - s)) • x + (s / (1 - s)) • y) + s • z =
      (1 - 2 * s) • x + (2 * s) • ((1 / 2 : ℝ) • y + (1 / 2 : ℝ) • z)
    rw [smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul,
      mul_div_cancel₀ _ h1s.ne', mul_div_cancel₀ _ h1s.ne']
    have h2s : 2 * s * (1 / 2 : ℝ) = s := by ring
    rw [h2s]; abel
  have hM_comp : IsCompact M :=
    (hAc.image (continuous_const_smul _)).add (hBc.image (continuous_const_smul _))
  have hM_conv : Convex ℝ M := (hAv.smul _).add (hBv.smul _)
  have hbm_M := bm_3d hAc hAv (by linarith [hvolA]) hM_comp hM_conv (by linarith [hM_ge1])
    (by linarith : 0 ≤ 2 * s) (by linarith : 2 * s ≤ 1)
  rw [hvolA, Real.one_rpow, mul_one] at hbm_M
  have hAB_comp : IsCompact ((1 - s) • A + s • B) :=
    (hAc.image (continuous_const_smul _)).add (hBc.image (continuous_const_smul _))
  have hmono := measureReal_mono hsub_M (hAB_comp.measure_lt_top (μ := volume)).ne
  have hlower : (1 + 2 * s * (m - 1)) ^ 3 ≤ volume.real ((1 - s) • A + s • B) := by
    have h1 : 1 + 2 * s * (m - 1) = (1 - 2 * s) + 2 * s * m := by ring
    rw [h1]
    calc ((1 - 2 * s) + 2 * s * m) ^ 3
        ≤ ((volume.real ((1 - 2 * s) • A + (2 * s) • M)) ^ ((1 : ℝ) / 3)) ^ 3 :=
          pow_le_pow_left₀ (by nlinarith) hbm_M 3
      _ = volume.real ((1 - 2 * s) • A + (2 * s) • M) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul measureReal_nonneg]; norm_num
      _ ≤ volume.real ((1 - s) • A + s • B) := hmono
  have hup := hupper s hs0 hs_le
  have hcub_exp : 1 + 6 * s * (m - 1) ≤ (1 + 2 * s * (m - 1)) ^ 3 := by
    have hu : 0 ≤ 2 * s * (m - 1) := by nlinarith
    nlinarith [sq_nonneg (2 * s * (m - 1))]
  have hcontra : 6 * (m - 1) ≤ D * s := by nlinarith
  have hDs : D * s ≤ D * ((m - 1) / (D + 1)) := mul_le_mul_of_nonneg_left hs_m hD_nn
  have hlt : D * ((m - 1) / (D + 1)) < m - 1 := by
    rw [mul_div_assoc', div_lt_iff₀ (by linarith : (0 : ℝ) < D + 1)]
    nlinarith
  linarith

/-- Helper for Lindelof's theorem: given the quadratic parallel-expansion bound and equality
in Minkowski's first inequality, `P₁` is homothetic to `K`. -/
lemma lindelof_homothety_of_isop {P₁ K : Set E}
    (hP₁ : OMA.S_mo_421549.polyhedron P₁) (hK : OMA.S_mo_421549.polyhedron K)
    {C : ℝ} (hC_nn : 0 ≤ C)
    (hsum_le : ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      volume.real (P₁ + t • K) ≤
        volume.real P₁ + t * ((OMA.S_mo_421549.area P₁).toReal / (c2 : ℝ)) + C * t ^ 2)
    (hA₁_eq : (OMA.S_mo_421549.area P₁).toReal / (c2 : ℝ) =
      3 * ((volume.real P₁) ^ ((1 : ℝ) / 3)) ^ 2 * (volume.real K) ^ ((1 : ℝ) / 3)) :
    ∃ (a : E) (r : ℝ), 0 < r ∧ a +ᵥ (r • P₁) = K := by
  set V₁ : ℝ := volume.real P₁
  set VK : ℝ := volume.real K
  set A₁ : ℝ := (OMA.S_mo_421549.area P₁).toReal / (c2 : ℝ)
  have hV₁_pos : 0 < V₁ := ENNReal.toReal_pos (volume_pos_and_ne_top hP₁).1.ne' (volume_pos_and_ne_top hP₁).2
  have hVK_pos : 0 < VK := ENNReal.toReal_pos (volume_pos_and_ne_top hK).1.ne' (volume_pos_and_ne_top hK).2
  set v1 : ℝ := V₁ ^ ((1 : ℝ) / 3)
  set vk : ℝ := VK ^ ((1 : ℝ) / 3)
  have hv1_pos : 0 < v1 := Real.rpow_pos_of_pos hV₁_pos _
  have hvk_pos : 0 < vk := Real.rpow_pos_of_pos hVK_pos _
  have hv1_3 : v1 ^ 3 = V₁ := by dsimp only [v1]; rw [← Real.rpow_natCast, ← Real.rpow_mul hV₁_pos.le]; norm_num
  have hvk_3 : vk ^ 3 = VK := by dsimp only [vk]; rw [← Real.rpow_natCast, ← Real.rpow_mul hVK_pos.le]; norm_num
  set r : ℝ := vk / v1
  have hr : 0 < r := div_pos hvk_pos hv1_pos
  let P₂ : Set E := r • P₁
  let ρ : ℝ := vk⁻¹
  have hρ : 0 < ρ := inv_pos.mpr hvk_pos
  let A : Set E := ρ • P₂
  let B : Set E := ρ • K
  have hA_comp : IsCompact A :=
    ((polyhedron_isCompact hP₁).image (continuous_const_smul r)).image (continuous_const_smul ρ)
  have hB_comp : IsCompact B := (polyhedron_isCompact hK).image (continuous_const_smul ρ)
  have hA_conv : Convex ℝ A := ((polyhedron_convex hP₁).smul r).smul ρ
  have hB_conv : Convex ℝ B := (polyhedron_convex hK).smul ρ
  have hvolA : volume.real A = 1 := by
    simp only [A, P₂, Measure.real]
    rw [volume_smul hρ, volume_smul hr, ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)]
    have hV1_def : (volume P₁).toReal = V₁ := rfl
    rw [hV1_def]
    dsimp only [ρ, r]; rw [inv_pow, div_pow, hv1_3, hvk_3]; field_simp [hV₁_pos.ne', hVK_pos.ne']
  have hvolB : volume.real B = 1 := by
    simp only [B, Measure.real]
    rw [volume_smul hρ, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
    have hVK_def : (volume K).toReal = VK := rfl
    rw [hVK_def]
    dsimp only [ρ]; rw [inv_pow, hvk_3]; exact inv_mul_cancel₀ hVK_pos.ne'
  set s₀ : ℝ := min (1 / 2) (r / (1 + r))
  have hs₀ : 0 < s₀ := lt_min (by norm_num) (div_pos hr (by linarith))
  have hM_eq1 : volume.real ((1 / 2 : ℝ) • A + (1 / 2 : ℝ) • B) = 1 := by
    refine lindelof_equality_midpoint hA_comp hA_conv hvolA hB_comp hB_conv hvolB
      hs₀ (min_le_left _ _) (by positivity : 0 ≤ C * r / VK) fun s hs0 hs_le => ?_
    have hs_half : s ≤ 1 / 2 := hs_le.trans (min_le_left _ _)
    have hs_r : s ≤ r / (1 + r) := hs_le.trans (min_le_right _ _)
    set t : ℝ := s / (1 - s)
    have h1s : 0 < 1 - s := by linarith
    have ht_le_r : t ≤ r := by
      dsimp only [t]; rw [div_le_iff₀ h1s]
      rw [le_div_iff₀ (by linarith : (0 : ℝ) < 1 + r)] at hs_r; nlinarith
    have hsc_set : (1 - s) • A + s • B = ((1 - s) * ρ * r) • (P₁ + (t / r) • K) := by
      ext z; simp only [A, P₂, B, Set.mem_add, mem_smul_set]
      constructor
      · rintro ⟨_, ⟨_, ⟨_, ⟨p, hp, rfl⟩, rfl⟩, rfl⟩, _, ⟨_, ⟨k, hk, rfl⟩, rfl⟩, rfl⟩
        refine ⟨p + (t / r) • k, ⟨p, hp, (t / r) • k, ⟨k, hk, rfl⟩, rfl⟩, ?_⟩
        rw [smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
        have h1 : (1 - s) * ρ * r * (t / r) = s * ρ := by dsimp only [t]; field_simp [h1s.ne', hr.ne']
        rw [h1]
      · rintro ⟨_, ⟨p, hp, _, ⟨k, hk, rfl⟩, rfl⟩, rfl⟩
        refine ⟨(1 - s) • (ρ • (r • p)), ⟨ρ • (r • p), ⟨r • p, ⟨p, hp, rfl⟩, rfl⟩, rfl⟩,
          s • (ρ • k), ⟨ρ • k, ⟨k, hk, rfl⟩, rfl⟩, ?_⟩
        rw [smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
        have h1 : (1 - s) * ρ * r * (t / r) = s * ρ := by dsimp only [t]; field_simp [h1s.ne', hr.ne']
        rw [h1]
    have hvol_sc : volume.real ((1 - s) • A + s • B) =
        ((1 - s) * ρ * r) ^ 3 * volume.real (P₁ + (t / r) • K) := by
      rw [hsc_set]; simp only [Measure.real]
      rw [volume_smul (by positivity : 0 < (1 - s) * ρ * r), ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (by positivity)]
    have hbd := hsum_le (t / r) (by positivity) ((div_le_one hr).mpr ht_le_r)
    have hcoeff : ((1 - s) * ρ * r) ^ 3 * (V₁ + (t / r) * A₁ + C * (t / r) ^ 2) =
        1 - 3 * s ^ 2 + 2 * s ^ 3 + (C * r / VK) * (1 - s) * s ^ 2 := by
      have hpr3 : (ρ * r) ^ 3 = V₁⁻¹ := by
        dsimp only [ρ, r]; rw [mul_pow, inv_pow, div_pow, hv1_3, hvk_3]; field_simp [hV₁_pos.ne', hVK_pos.ne']
      have hA1_r : (ρ * r) ^ 3 * (A₁ / r) = 3 := by
        rw [hpr3, hA₁_eq]; dsimp only [r]; rw [← hv1_3]; field_simp [hv1_pos.ne', hvk_pos.ne']
      have hC_r : (ρ * r) ^ 3 * (C / r ^ 2) = C * r / VK := by
        dsimp only [ρ, r]; rw [mul_pow, inv_pow, div_pow, ← hvk_3]
        field_simp [hv1_pos.ne', hvk_pos.ne']
      have h1 : ((1 - s) * ρ * r) ^ 3 * (V₁ + (t / r) * A₁ + C * (t / r) ^ 2) =
          (1 - s) ^ 3 * ((ρ * r) ^ 3 * V₁ + t * ((ρ * r) ^ 3 * (A₁ / r)) + t ^ 2 * ((ρ * r) ^ 3 * (C / r ^ 2))) := by
        ring
      rw [h1, hA1_r, hC_r, hpr3, inv_mul_cancel₀ hV₁_pos.ne']
      dsimp only [t]; field_simp [h1s.ne']; ring
    rw [hvol_sc]
    have hmul : ((1 - s) * ρ * r) ^ 3 * volume.real (P₁ + (t / r) • K) ≤
        ((1 - s) * ρ * r) ^ 3 * (V₁ + (t / r) * A₁ + C * (t / r) ^ 2) :=
      mul_le_mul_of_nonneg_left hbd (by positivity)
    rw [hcoeff] at hmul
    nlinarith [mul_nonneg (show 0 ≤ C * r / VK by positivity) (mul_nonneg hs0.le (sq_nonneg s))]
  have hMeq : (1 - (1 / 2 : ℝ)) • A + (1 / 2 : ℝ) • B = (1 / 2 : ℝ) • A + (1 / 2 : ℝ) • B := by norm_num
  have hM_eq1' : volume.real ((1 - (1 / 2 : ℝ)) • A + (1 / 2 : ℝ) • B) = 1 := by rwa [hMeq]
  obtain ⟨a₀, ha₀⟩ := (bm_3d_unit hA_comp hA_conv hvolA hB_comp hB_conv hvolB (t := 1 / 2)
    (by norm_num) (by norm_num)).2 hM_eq1'
  have hP2_eq : P₂ = (ρ⁻¹ • a₀) +ᵥ K := by
    have h1 := congrArg (fun X : Set E => ρ⁻¹ • X) ha₀
    have hLHS : ρ⁻¹ • A = P₂ := by
      ext z; simp only [A, mem_smul_set]
      constructor
      · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; rwa [inv_smul_smul₀ hρ.ne']
      · intro hz; exact ⟨ρ • z, ⟨z, hz, rfl⟩, inv_smul_smul₀ hρ.ne' z⟩
    have hRHS : ρ⁻¹ • (a₀ +ᵥ B) = (ρ⁻¹ • a₀) +ᵥ K := by
      ext z; simp only [B, mem_smul_set, mem_vadd_set, vadd_eq_add]
      constructor
      · rintro ⟨_, ⟨_, ⟨y, hy, rfl⟩, rfl⟩, rfl⟩
        exact ⟨y, hy, by rw [smul_add, inv_smul_smul₀ hρ.ne']⟩
      · rintro ⟨y, hy, rfl⟩
        exact ⟨a₀ + ρ • y, ⟨ρ • y, ⟨y, hy, rfl⟩, rfl⟩, by rw [smul_add, inv_smul_smul₀ hρ.ne']⟩
    rwa [hLHS, hRHS] at h1
  refine ⟨-(ρ⁻¹ • a₀), r, hr, ?_⟩
  ext z
  simp only [mem_vadd_set, vadd_eq_add]
  constructor
  · rintro ⟨y, hy, rfl⟩
    have hy' : y ∈ (ρ⁻¹ • a₀) +ᵥ K := hP2_eq ▸ hy
    rcases hy' with ⟨k, hk, rfl⟩
    have : -(ρ⁻¹ • a₀) + (ρ⁻¹ • a₀ +ᵥ k) = k := by rw [vadd_eq_add]; abel
    rwa [this]
  · intro hk
    have hz2 : (ρ⁻¹ • a₀) +ᵥ z ∈ P₂ := hP2_eq.symm ▸ ⟨z, hk, rfl⟩
    refine ⟨(ρ⁻¹ • a₀) +ᵥ z, hz2, ?_⟩
    rw [vadd_eq_add]; abel

/-- Lindelof's theorem: every optimal polyhedron can be translated and positively scaled to a
bounded circumscribed polyhedron `{x | ∀ u ∈ U, ⟪u, x⟫ ≤ 1}` about the unit sphere. -/
lemma optimal_exists_circumscribed {P : Set E} (hopt : OMA.S_mo_421549.optimal P) :
    ∃ (a : E) (r : ℝ) (U : Finset E), 0 < r ∧ (∀ u ∈ U, ‖u‖ = 1) ∧
      a +ᵥ (r • P) = {x : E | ∀ u ∈ U, ⟪u, x⟫ ≤ 1} ∧
      Bornology.IsBounded {x : E | ∀ u ∈ U, ⟪u, x⟫ ≤ 1} := by
  classical
  have hP := hopt.1
  obtain ⟨x₀, hx₀⟩ := hP.1
  let P₁ : Set E := (-x₀) +ᵥ P
  have hopt₁ : OMA.S_mo_421549.optimal P₁ := optimal_vadd (-x₀) hopt
  have hP₁ : OMA.S_mo_421549.polyhedron P₁ := hopt₁.1
  have h0₁ : (0 : E) ∈ interior P₁ := by
    obtain ⟨r, hr, hbr⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hx₀)
    refine interior_maximal ?_ Metric.isOpen_ball (Metric.mem_ball_self hr)
    intro y hy
    refine ⟨x₀ + y, interior_subset (hbr ?_), by simp⟩
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
    simpa [Metric.mem_ball, dist_zero_right] using hy
  set S := (faces_finite hP₁ 2).toFinset
  have hS_ne : S.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have harea0 : OMA.S_mo_421549.area P₁ = 0 := by
      rw [area_eq_sum_facets hP₁]
      change ∑ F ∈ S, μH[(2 : ℝ)] F = 0
      rw [hemp, Finset.sum_empty]
    exact (area_pos_and_ne_top hP₁).1.ne' harea0
  let U : Finset E := S.image (facetNormal P₁)
  have hU : ∀ u ∈ U, ‖u‖ = 1 := by
    intro u hu
    rcases Finset.mem_image.mp hu with ⟨F, hFS, rfl⟩
    exact (facetNormal_spec ((Set.Finite.mem_toFinset _).mp hFS)).1
  have hU_card : U.card = (OMA.S_mo_421549.faces P₁ 2).ncard := by
    have hinj : Set.InjOn (facetNormal P₁) (S : Set (Set E)) := by
      intro F₁ hF₁ F₂ hF₂ hEq
      exact facetNormal_injOn ((Set.Finite.mem_toFinset _).mp hF₁)
        ((Set.Finite.mem_toFinset _).mp hF₂) hEq
    rw [Finset.card_image_of_injOn hinj, Set.ncard_eq_toFinset_card _ (faces_finite hP₁ 2)]
  let K : Set E := {x : E | ∀ u ∈ U, ⟪u, x⟫ ≤ 1}
  obtain ⟨F₀, hF₀S, hminF⟩ := Finset.exists_min_image S (facetHeight P₁) hS_ne
  set r₀ : ℝ := facetHeight P₁ F₀
  have hr₀ : 0 < r₀ := by
    have hF₀ := (Set.Finite.mem_toFinset _).mp hF₀S
    simpa [r₀] using inner_lt_of_mem_interior h0₁ (facetNormal_spec hF₀).1 (facetNormal_spec hF₀).2.1
  have hK_bd : Bornology.IsBounded K := by
    have hsub : K ⊆ r₀⁻¹ • P₁ := by
      intro x hx
      refine ⟨r₀ • x, ?_, inv_smul_smul₀ hr₀.ne' x⟩
      rw [(polyhedron_H_rep hP₁).1]
      simp only [mem_iInter, mem_ofPred_eq]
      intro F hF
      have hFS : F ∈ S := (Set.Finite.mem_toFinset _).mpr hF
      have huU : facetNormal P₁ F ∈ U := Finset.mem_image_of_mem _ hFS
      rw [inner_smul_right]
      have h1 : ⟪facetNormal P₁ F, x⟫ ≤ 1 := hx _ huU
      have h2 : r₀ ≤ facetHeight P₁ F := hminF F hFS
      nlinarith
    exact ((polyhedron_isCompact hP₁).image (continuous_const_smul r₀⁻¹)).isBounded.subset hsub
  obtain ⟨hK_poly, hK0, _, hK_ncard, hK_area⟩ := polyhedron_of_unit_normals U hU hK_bd
  have hncard_eq : (OMA.S_mo_421549.faces K 2).ncard = (OMA.S_mo_421549.faces P₁ 2).ncard := by
    rw [hK_ncard, hU_card]
  set V₁ : ℝ := volume.real P₁
  set VK : ℝ := volume.real K
  set A₁ : ℝ := (OMA.S_mo_421549.area P₁).toReal / (c2 : ℝ)
  have hV₁_pos : 0 < V₁ := ENNReal.toReal_pos (volume_pos_and_ne_top hP₁).1.ne' (volume_pos_and_ne_top hP₁).2
  have hVK_pos : 0 < VK := ENNReal.toReal_pos (volume_pos_and_ne_top hK_poly).1.ne' (volume_pos_and_ne_top hK_poly).2
  have hA₁_pos : 0 < A₁ := div_pos (ENNReal.toReal_pos (area_pos_and_ne_top hP₁).1.ne' (area_pos_and_ne_top hP₁).2) c2_pos
  have hK_area_real : (OMA.S_mo_421549.area K).toReal / (c2 : ℝ) = 3 * VK := by
    have hK_a : OMA.S_mo_421549.area K = (c2 : ℝ≥0∞) * ENNReal.ofReal 3 * volume K := hK_area
    rw [hK_a, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.coe_toReal,
      ENNReal.toReal_ofReal (by norm_num)]
    have hc2ne : (c2 : ℝ) ≠ 0 := c2_pos.ne'
    have hVK_def : (volume K).toReal = VK := rfl
    rw [hVK_def]; field_simp [hc2ne]
  obtain ⟨C, hC_nn, hC_bd⟩ := parallel_expansion_real_bound hP₁ h0₁
  have hsum_le : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → volume.real (P₁ + t • K) ≤ V₁ + t * A₁ + C * t ^ 2 := by
    intro t ht0 ht1
    let Pt : Set E := ⋂ F ∈ OMA.S_mo_421549.faces P₁ 2,
      {x : E | ⟪facetNormal P₁ F, x⟫ ≤ facetHeight P₁ F + t}
    have hsub : P₁ + t • K ⊆ Pt := by
      rintro _ ⟨p, hp, _, ⟨k, hk, rfl⟩, rfl⟩
      simp only [Pt, mem_iInter, mem_ofPred_eq]
      intro F hF
      have huU : facetNormal P₁ F ∈ U := Finset.mem_image_of_mem _ ((Set.Finite.mem_toFinset _).mpr hF)
      rw [inner_add_right, inner_smul_right]
      have h1 := (facetNormal_spec hF).2.1 p hp
      have h2 := hk _ huU
      nlinarith
    have hPt_ne_top : volume Pt ≠ ⊤ := by
      have h1 := volume_parallel_expansion_le hP₁ h0₁ ht0
      have hP_sub : P₁ ⊆ Pt := fun x hx => by
        simp only [Pt, mem_iInter, mem_ofPred_eq]; intro F hF; linarith [(facetNormal_spec hF).2.1 x hx]
      have hsum_lt : (∑ F ∈ S,
          ENNReal.ofReal (facetHeight P₁ F * ((1 + t / facetHeight P₁ F) ^ 3 - 1) / 3) *
            (c2 : ℝ≥0∞)⁻¹ * μH[(2 : ℝ)] F) < ⊤ :=
        ENNReal.sum_lt_top.mpr fun F hFS => ENNReal.mul_lt_top
          (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.inv_ne_top.mpr (by exact_mod_cast c2_pos.ne')).lt_top)
          (facet_hausdorff2_ne_top hP₁ ((Set.Finite.mem_toFinset _).mp hFS)).lt_top
      have hPt_le : volume Pt ≤ volume P₁ + volume (Pt \ P₁) := by
        calc volume Pt = volume (P₁ ∪ (Pt \ P₁)) := by rw [union_sdiff_cancel hP_sub]
          _ ≤ volume P₁ + volume (Pt \ P₁) := measure_union_le _ _
      exact (lt_of_le_of_lt hPt_le (ENNReal.add_lt_top.mpr
        ⟨(volume_pos_and_ne_top hP₁).2.lt_top, lt_of_le_of_lt h1 hsum_lt⟩)).ne
    exact (measureReal_mono hsub hPt_ne_top).trans (hC_bd t ht0 ht1)
  set v1 : ℝ := V₁ ^ ((1 : ℝ) / 3)
  set vk : ℝ := VK ^ ((1 : ℝ) / 3)
  have hv1_pos : 0 < v1 := Real.rpow_pos_of_pos hV₁_pos _
  have hvk_pos : 0 < vk := Real.rpow_pos_of_pos hVK_pos _
  have hv1_3 : v1 ^ 3 = V₁ := by dsimp only [v1]; rw [← Real.rpow_natCast, ← Real.rpow_mul hV₁_pos.le]; norm_num
  have hvk_3 : vk ^ 3 = VK := by dsimp only [vk]; rw [← Real.rpow_natCast, ← Real.rpow_mul hVK_pos.le]; norm_num
  have hbm_add : ∀ t : ℝ, 0 < t → (v1 + t * vk) ^ 3 ≤ volume.real (P₁ + t • K) := by
    intro t ht
    set s : ℝ := t / (1 + t)
    have h1t : 0 < 1 + t := by linarith
    have hs0 : 0 ≤ s := by positivity
    have hs1 : s ≤ 1 := (div_le_one h1t).mpr (by linarith)
    have h1s : 1 - s = 1 / (1 + t) := by simp only [s]; field_simp [h1t.ne']; ring
    have hbm := bm_3d (polyhedron_isCompact hP₁) (polyhedron_convex hP₁) hV₁_pos
      (polyhedron_isCompact hK_poly) (polyhedron_convex hK_poly) hVK_pos hs0 hs1
    have hscale : P₁ + t • K = (1 + t) • ((1 - s) • P₁ + s • K) := by
      ext z; simp only [Set.mem_add, mem_smul_set]
      constructor
      · rintro ⟨p, hp, _, ⟨k, hk, rfl⟩, rfl⟩
        refine ⟨(1 - s) • p + s • k, ⟨(1 - s) • p, ⟨p, hp, rfl⟩, s • k, ⟨k, hk, rfl⟩, rfl⟩, ?_⟩
        rw [smul_add, smul_smul, smul_smul, h1s]
        have h1 : (1 + t) * (1 / (1 + t)) = 1 := by field_simp [h1t.ne']
        have h2 : (1 + t) * s = t := by simp only [s]; field_simp [h1t.ne']
        rw [h1, one_smul, h2]
      · rintro ⟨_, ⟨_, ⟨p, hp, rfl⟩, _, ⟨k, hk, rfl⟩, rfl⟩, rfl⟩
        refine ⟨p, hp, t • k, ⟨k, hk, rfl⟩, ?_⟩
        rw [smul_add, smul_smul, smul_smul, h1s]
        have h1 : (1 + t) * (1 / (1 + t)) = 1 := by field_simp [h1t.ne']
        have h2 : (1 + t) * s = t := by simp only [s]; field_simp [h1t.ne']
        rw [h1, one_smul, h2]
    have hvol_sc : volume.real (P₁ + t • K) = (1 + t) ^ 3 * volume.real ((1 - s) • P₁ + s • K) := by
      rw [hscale]; simp only [Measure.real]
      rw [volume_smul h1t, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
    have hcub : ((1 - s) * v1 + s * vk) ^ 3 ≤ volume.real ((1 - s) • P₁ + s • K) := by
      have hnn : 0 ≤ (1 - s) * v1 + s * vk := by nlinarith
      calc ((1 - s) * v1 + s * vk) ^ 3
          ≤ ((volume.real ((1 - s) • P₁ + s • K)) ^ ((1 : ℝ) / 3)) ^ 3 := pow_le_pow_left₀ hnn hbm 3
        _ = volume.real ((1 - s) • P₁ + s • K) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul measureReal_nonneg]; norm_num
    rw [hvol_sc]
    have hid : (v1 + t * vk) ^ 3 = (1 + t) ^ 3 * ((1 - s) * v1 + s * vk) ^ 3 := by
      rw [← mul_pow, h1s]; simp only [s]; congr 1; field_simp [h1t.ne']
    rw [hid]
    exact mul_le_mul_of_nonneg_left hcub (by positivity)
  have hisop : 3 * v1 ^ 2 * vk ≤ A₁ := by
    by_contra hlt; push Not at hlt
    set δ : ℝ := 3 * v1 ^ 2 * vk - A₁
    have hδ : 0 < δ := sub_pos.mpr hlt
    set t : ℝ := min 1 (δ / (2 * (C + 1)))
    have ht0 : 0 < t := lt_min one_pos (div_pos hδ (by linarith))
    have ht1 : t ≤ 1 := min_le_left _ _
    have h1 := hbm_add t ht0
    have h2 := hsum_le t ht0.le ht1
    have hexp : (v1 + t * vk) ^ 3 = V₁ + 3 * t * v1 ^ 2 * vk + 3 * t ^ 2 * v1 * vk ^ 2 + t ^ 3 * VK := by
      rw [← hv1_3, ← hvk_3]; ring
    have h3 : V₁ + 3 * t * v1 ^ 2 * vk ≤ V₁ + t * A₁ + C * t ^ 2 := by
      nlinarith [mul_nonneg (show 0 ≤ 3 * t ^ 2 * v1 by positivity) (sq_nonneg vk),
        mul_nonneg (pow_nonneg ht0.le 3) hVK_pos.le]
    have h4 : δ ≤ C * t := by nlinarith
    have h5 : t ≤ δ / (2 * (C + 1)) := min_le_right _ _
    have h6 : C * t ≤ C * (δ / (2 * (C + 1))) := mul_le_mul_of_nonneg_left h5 hC_nn
    have h7 : C * (δ / (2 * (C + 1))) < δ := by
      rw [mul_div_assoc', div_lt_iff₀ (by linarith : (0 : ℝ) < 2 * (C + 1))]
      nlinarith
    linarith
  have hA₁_eq : A₁ = 3 * v1 ^ 2 * vk := by
    apply le_antisymm _ hisop
    set sc : ℝ := Real.sqrt (A₁ / (3 * VK))
    have hsc : 0 < sc := Real.sqrt_pos.mpr (div_pos hA₁_pos (by positivity))
    have hsc2 : sc ^ 2 = A₁ / (3 * VK) := Real.sq_sqrt (by positivity)
    have hQ_area : OMA.S_mo_421549.area (sc • K) = OMA.S_mo_421549.area P₁ := by
      rw [area_smul hsc]
      have hne1 : ENNReal.ofReal (sc ^ 2) * OMA.S_mo_421549.area K ≠ ⊤ :=
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top (area_pos_and_ne_top hK_poly).2
      have hne2 : OMA.S_mo_421549.area P₁ ≠ ⊤ := (area_pos_and_ne_top hP₁).2
      rw [← ENNReal.ofReal_toReal hne1, ← ENNReal.ofReal_toReal hne2]
      congr 1
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), hsc2]
      have hK_a : (OMA.S_mo_421549.area K).toReal = (c2 : ℝ) * (3 * VK) := by
        have := hK_area_real; rw [div_eq_iff c2_pos.ne'] at this; linarith
      rw [hK_a]
      have hc2ne : (c2 : ℝ) ≠ 0 := c2_pos.ne'
      have h3ne : 3 * VK ≠ 0 := by positivity
      dsimp only [A₁]; field_simp [hc2ne, h3ne]
    have hQ_vol := hopt₁.2 (sc • K) (polyhedron_smul hsc hK_poly)
      (by rw [faces_ncard_smul hsc, hncard_eq]) hQ_area
    have hQ_vol_r : sc ^ 3 * VK ≤ V₁ := by
      have h1 : volume.real (sc • K) ≤ V₁ :=
        ENNReal.toReal_mono (volume_pos_and_ne_top hP₁).2 hQ_vol
      rw [Measure.real, volume_smul hsc, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at h1
      exact h1
    have hsq : (sc ^ 3 * VK) ^ 2 ≤ V₁ ^ 2 := pow_le_pow_left₀ (by positivity) hQ_vol_r 2
    have hsc6 : (sc ^ 3 * VK) ^ 2 = A₁ ^ 3 / (27 * VK) := by
      have : (sc ^ 3 * VK) ^ 2 = (sc ^ 2) ^ 3 * VK ^ 2 := by ring
      rw [this, hsc2]; field_simp [hVK_pos.ne']; ring
    rw [hsc6, div_le_iff₀ (by positivity : (0 : ℝ) < 27 * VK)] at hsq
    have hcub : A₁ ^ 3 ≤ (3 * v1 ^ 2 * vk) ^ 3 := by
      have : (3 * v1 ^ 2 * vk) ^ 3 = 27 * (v1 ^ 3) ^ 2 * vk ^ 3 := by ring
      rw [this, hv1_3, hvk_3]; linarith
    by_contra hgt; push Not at hgt
    have : (3 * v1 ^ 2 * vk) ^ 3 < A₁ ^ 3 := pow_lt_pow_left₀ hgt (by positivity) (by decide)
    linarith
  obtain ⟨a₁, r, hr, hP₁_eq⟩ := lindelof_homothety_of_isop hP₁ hK_poly hC_nn hsum_le hA₁_eq
  refine ⟨a₁ - r • x₀, r, U, hr, hU, ?_, hK_bd⟩
  ext z
  simp only [mem_vadd_set, mem_smul_set, vadd_eq_add]
  constructor
  · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    have hp1 : (-x₀) +ᵥ p ∈ P₁ := ⟨p, hp, rfl⟩
    have hp2 : a₁ +ᵥ (r • ((-x₀) +ᵥ p)) ∈ {x : E | ∀ u ∈ U, ⟪u, x⟫ ≤ 1} :=
      hP₁_eq ▸ ⟨r • ((-x₀) +ᵥ p), ⟨_, hp1, rfl⟩, rfl⟩
    have hzeq : a₁ - r • x₀ + r • p = a₁ +ᵥ (r • ((-x₀) +ᵥ p)) := by
      rw [vadd_eq_add, vadd_eq_add, smul_add, smul_neg]; abel
    rwa [hzeq]
  · intro hk
    have hp2 : z ∈ a₁ +ᵥ (r • P₁) := hP₁_eq.symm ▸ hk
    rcases hp2 with ⟨_, ⟨_, ⟨p, hp, rfl⟩, rfl⟩, heq⟩
    refine ⟨r • p, ⟨p, hp, rfl⟩, ?_⟩
    dsimp only at heq
    rw [vadd_eq_add, vadd_eq_add, smul_add, smul_neg] at heq
    calc a₁ - r • x₀ + r • p = a₁ + (-(r • x₀) + r • p) := by abel
      _ = z := heq

/-! ## Part 5: Shaving, Compact Net, Cylinder-Markov-Packing, Deletion Contradiction, and Main Theorem -/

/-- An optimal circumscribed polyhedron minimizes volume among all bounded circumscribed polyhedra
with the same number of unit normals. -/
lemma optimal_circumscribed_volume_le {U W : Finset E}
    (hU : ∀ u ∈ U, ‖u‖ = 1) (hP_bd : Bornology.IsBounded {x : E | ∀ u ∈ U, ⟪u, x⟫ ≤ 1})
    (hopt : OMA.S_mo_421549.optimal {x : E | ∀ u ∈ U, ⟪u, x⟫ ≤ 1})
    (hW : ∀ w ∈ W, ‖w‖ = 1) (hQ_bd : Bornology.IsBounded {x : E | ∀ w ∈ W, ⟪w, x⟫ ≤ 1})
    (hcard : W.card = U.card) :
    volume.real {x : E | ∀ u ∈ U, ⟪u, x⟫ ≤ 1} ≤ volume.real {x : E | ∀ w ∈ W, ⟪w, x⟫ ≤ 1} := by
  let P : Set E := {x : E | ∀ u ∈ U, ⟪u, x⟫ ≤ 1}
  let Q : Set E := {x : E | ∀ w ∈ W, ⟪w, x⟫ ≤ 1}
  obtain ⟨hP_poly, _, _, hP_ncard, hP_area⟩ := polyhedron_of_unit_normals U hU hP_bd
  obtain ⟨hQ_poly, _, _, hQ_ncard, hQ_area⟩ := polyhedron_of_unit_normals W hW hQ_bd
  have hVP_pos : 0 < volume.real P :=
    ENNReal.toReal_pos (volume_pos_and_ne_top hP_poly).1.ne' (volume_pos_and_ne_top hP_poly).2
  have hVQ_pos : 0 < volume.real Q :=
    ENNReal.toReal_pos (volume_pos_and_ne_top hQ_poly).1.ne' (volume_pos_and_ne_top hQ_poly).2
  set s : ℝ := Real.sqrt (volume.real P / volume.real Q)
  have hs : 0 < s := Real.sqrt_pos.mpr (div_pos hVP_pos hVQ_pos)
  have hs2 : s ^ 2 = volume.real P / volume.real Q := Real.sq_sqrt (by positivity)
  have harea_eq : OMA.S_mo_421549.area (s • Q) = OMA.S_mo_421549.area P := by
    rw [area_smul hs, hQ_area, hP_area]
    have h1 : ENNReal.ofReal (s ^ 2) * volume Q = volume P := by
      rw [← ENNReal.ofReal_toReal (volume_pos_and_ne_top hQ_poly).2,
        ← ENNReal.ofReal_toReal (volume_pos_and_ne_top hP_poly).2,
        ← ENNReal.ofReal_mul (sq_nonneg s), hs2]
      congr 1; exact div_mul_cancel₀ _ hVQ_pos.ne'
    calc ENNReal.ofReal (s ^ 2) * ((c2 : ℝ≥0∞) * ENNReal.ofReal 3 * volume Q)
        = (c2 : ℝ≥0∞) * ENNReal.ofReal 3 * (ENNReal.ofReal (s ^ 2) * volume Q) := by ring
      _ = (c2 : ℝ≥0∞) * ENNReal.ofReal 3 * volume P := by rw [h1]
  have hvol_le := hopt.2 (s • Q) (polyhedron_smul hs hQ_poly)
    (by rw [faces_ncard_smul hs, hQ_ncard, hP_ncard, hcard]) harea_eq
  have hreal_le : s ^ 3 * volume.real Q ≤ volume.real P := by
    have h1 : volume.real (s • Q) ≤ volume.real P :=
      ENNReal.toReal_mono (volume_pos_and_ne_top hP_poly).2 hvol_le
    rw [Measure.real, volume_smul hs, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at h1
    exact h1
  have hsq : (s ^ 3 * volume.real Q) ^ 2 ≤ (volume.real P) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hreal_le 2
  have hid : (s ^ 3 * volume.real Q) ^ 2 = (volume.real P) ^ 3 / volume.real Q := by
    have : (s ^ 3 * volume.real Q) ^ 2 = (s ^ 2) ^ 3 * (volume.real Q) ^ 2 := by ring
    rw [this, hs2]; field_simp [hVQ_pos.ne']
  rw [hid, div_le_iff₀ hVQ_pos] at hsq
  nlinarith [sq_pos_of_pos hVP_pos]

/-- Ice-cream cone shaving lemma: slicing off a point `v ∈ P` with `1 < ‖v‖` and `‖v‖^2 ≤ 17/16`
by the new unit normal `u_new = ‖v‖⁻¹ • v` removes volume at least `(1/20) * (‖v‖^2 - 1)^2`. -/
lemma ice_cream_shave {U : Finset E} (hU : ∀ u ∈ U, ‖u‖ = 1)
    (hP_bd : Bornology.IsBounded {x : E | ∀ u ∈ U, ⟪u, x⟫ ≤ 1})
    {v : E} (hvP : v ∈ {x : E | ∀ u ∈ U, ⟪u, x⟫ ≤ 1})
    (hv1 : 1 < ‖v‖) (hv_hi : ‖v‖ ^ 2 ≤ 17 / 16) :
    let P : Set E := {x : E | ∀ u ∈ U, ⟪u, x⟫ ≤ 1}
    let u_new : E := ‖v‖⁻¹ • v
    ‖u_new‖ = 1 ∧ u_new ∉ U ∧
    (1 / 20 : ℝ) * (‖v‖ ^ 2 - 1) ^ 2 ≤ volume.real {x : E | x ∈ P ∧ 1 < ⟪u_new, x⟫} := by
  intro P u_new
  have hvpos : 0 < ‖v‖ := by linarith
  have hu_norm : ‖u_new‖ = 1 := by
    dsimp only [u_new]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hvpos.le), inv_mul_cancel₀ hvpos.ne']
  have hu_notU : u_new ∉ U := by
    intro hmem
    have hle : ⟪u_new, v⟫ ≤ 1 := hvP u_new hmem
    have heq : ⟪u_new, v⟫ = ‖v‖ := by
      dsimp only [u_new]; rw [inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq]
      field_simp [hvpos.ne']
    linarith
  refine ⟨hu_norm, hu_notU, ?_⟩
  obtain ⟨b, hb⟩ := exists_orthonormalBasis_first u_new hu_norm
  set R : ℝ := Real.sqrt (‖v‖ ^ 2 - 1)
  have hR2 : R ^ 2 = ‖v‖ ^ 2 - 1 := Real.sq_sqrt (by nlinarith)
  have hRpos : 0 < R := Real.sqrt_pos.mpr (by nlinarith)
  have hP_conv : Convex ℝ P := fun x hx y hy a c ha hc hac u hu => by
    rw [inner_add_right, inner_smul_right, inner_smul_right]
    have := hx u hu; have := hy u hu; nlinarith
  have hball_P : Metric.closedBall (0 : E) 1 ⊆ P := fun x hx u hu => by
    rw [Metric.mem_closedBall, dist_zero_right] at hx
    have hcs := abs_real_inner_le_norm u x
    rw [hU u hu, one_mul] at hcs
    exact (le_abs_self _).trans (hcs.trans hx)
  -- Construct measurable ice-cream cone K_cone ⊆ {x ∈ P | 1 < ⟪u_new, x⟫} in frame b
  let T : Set (ℝ × E2) := {q : ℝ × E2 | 1 < q.1 ∧ q.1 < ‖v‖ ∧ ‖q.2‖ < (‖v‖ - q.1) / R}
  have hT_meas : MeasurableSet T := by
    have h1 : IsOpen {q : ℝ × E2 | (1 : ℝ) < q.1} := isOpen_lt continuous_const continuous_fst
    have h2 : IsOpen {q : ℝ × E2 | q.1 < ‖v‖} := isOpen_lt continuous_fst continuous_const
    have h3 : IsOpen {q : ℝ × E2 | ‖q.2‖ < (‖v‖ - q.1) / R} :=
      isOpen_lt (continuous_snd.norm) ((continuous_const.sub continuous_fst).div_const R)
    have hTeq : T = ({q : ℝ × E2 | (1 : ℝ) < q.1} ∩ {q : ℝ × E2 | q.1 < ‖v‖}) ∩
        {q : ℝ × E2 | ‖q.2‖ < (‖v‖ - q.1) / R} := by ext q; simp [T, and_assoc]
    rw [hTeq]; exact ((h1.inter h2).inter h3).measurableSet
  have hsub : (frameMeasEquiv b) ⁻¹' T ⊆ {x : E | x ∈ P ∧ 1 < ⟪u_new, x⟫} := by
    intro x hx
    simp only [mem_preimage, T, mem_ofPred_eq] at hx
    rcases hx with ⟨hz1, hz2, hw_lt⟩
    set z : ℝ := (frameMeasEquiv b x).1
    set w : E2 := (frameMeasEquiv b x).2
    have hx_eq : x = planeMap b z w := by
      have := (frameMeasEquiv b).symm_apply_apply x
      rw [← this, frameMeasEquiv_symm_apply]
    have hz_in : ⟪u_new, x⟫ = z := by rw [← hb, hx_eq, inner_planeMap]
    refine ⟨?_, by linarith⟩
    -- Write x = (1 - t) • v + t • y with y ∈ closedBall 0 1 ⊆ P
    set t : ℝ := (‖v‖ - z) * ‖v‖ / R ^ 2
    have ht0 : 0 < t := div_pos (mul_pos (by linarith) hvpos) (by positivity)
    have ht1 : t < 1 := by
      dsimp only [t]; rw [div_lt_one (by positivity), hR2]; nlinarith
    let y : E := planeMap b (‖v‖⁻¹) (t⁻¹ • w)
    have hy_norm : ‖y‖ ≤ 1 := by
      have hsq : ‖y‖ ^ 2 = (‖v‖⁻¹) ^ 2 + ‖t⁻¹ • w‖ ^ 2 := by
        dsimp only [y, planeMap]
        have horth1 : ⟪b 0, b 1⟫ = 0 := b.orthonormal.2 (by decide)
        have horth2 : ⟪b 0, b 2⟫ = 0 := b.orthonormal.2 (by decide)
        have horth12 : ⟪b 1, b 2⟫ = 0 := b.orthonormal.2 (by decide)
        have h1 : ‖‖v‖⁻¹ • b 0 + (t⁻¹ • w) 0 • b 1 + (t⁻¹ • w) 1 • b 2‖ ^ 2 =
            (‖v‖⁻¹) ^ 2 + ((t⁻¹ • w) 0) ^ 2 + ((t⁻¹ • w) 1) ^ 2 := by
          rw [norm_add_sq_real, norm_add_sq_real]
          simp only [norm_smul, Real.norm_eq_abs, b.orthonormal.1 0, b.orthonormal.1 1, b.orthonormal.1 2,
            mul_one, sq_abs, inner_add_left, inner_smul_left, inner_smul_right,
            horth1, horth2, horth12, mul_zero, add_zero]
        rw [h1, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp only [Real.norm_eq_abs, sq_abs]; ring
      have htw_le : ‖t⁻¹ • w‖ ≤ R / ‖v‖ := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht0.le), inv_mul_eq_div, div_le_iff₀ ht0]
        calc ‖w‖ ≤ (‖v‖ - z) / R := hw_lt.le
          _ = R / ‖v‖ * t := by dsimp only [t]; field_simp [hvpos.ne', hRpos.ne']
      have hsq_le : ‖y‖ ^ 2 ≤ 1 := by
        rw [hsq]
        have h1 : ‖t⁻¹ • w‖ ^ 2 ≤ (R / ‖v‖) ^ 2 := by nlinarith [norm_nonneg (t⁻¹ • w), div_nonneg hRpos.le hvpos.le]
        have h2 : (‖v‖⁻¹) ^ 2 + (R / ‖v‖) ^ 2 = 1 := by
          rw [div_pow, hR2, inv_pow]; field_simp [hvpos.ne']; ring
        linarith
      nlinarith [norm_nonneg y]
    have hv_plane : v = planeMap b ‖v‖ 0 := by
      simp only [planeMap, PiLp.zero_apply, zero_smul, add_zero, hb, u_new]
      rw [smul_smul, mul_inv_cancel₀ hvpos.ne', one_smul]
    have hx_comb : x = (1 - t) • v + t • y := by
      rw [hx_eq, hv_plane]
      dsimp only [y, planeMap]
      simp only [PiLp.zero_apply, PiLp.smul_apply, smul_eq_mul, zero_smul, add_zero, smul_add, smul_smul]
      have hz_c : (1 - t) * ‖v‖ + t * ‖v‖⁻¹ = z := by
        dsimp only [t]; rw [hR2]; field_simp [hvpos.ne', (show ‖v‖ ^ 2 - 1 ≠ 0 by nlinarith)]
        ring
      have htw0 : t * (t⁻¹ * w 0) = w 0 := by field_simp [ht0.ne']
      have htw1 : t * (t⁻¹ * w 1) = w 1 := by field_simp [ht0.ne']
      rw [htw0, htw1, ← hz_c]
      module
    rw [hx_comb]
    exact hP_conv hvP (hball_P (by rw [Metric.mem_closedBall, dist_zero_right]; exact hy_norm))
      (by linarith) ht0.le (by ring)
  -- Compute exact volume of (frameMeasEquiv b) ⁻¹' T by Fubini!
  have hvol_T : volume ((frameMeasEquiv b) ⁻¹' T) = (volume.prod volume) T :=
    (volume_preserving_frameMeasEquiv b).measure_preimage hT_meas.nullMeasurableSet
  have hvol_cone : (volume.prod volume) T =
      ENNReal.ofReal (Real.pi * (‖v‖ ^ 2 - 1) ^ 2 / (3 * (‖v‖ + 1) ^ 3)) := by
    rw [Measure.prod_apply hT_meas]
    have hslice : ∀ z : ℝ, volume (Prod.mk z ⁻¹' T) =
        ENNReal.ofReal ((Ioo 1 ‖v‖).indicator (fun z => ((‖v‖ - z) / R) ^ 2 * Real.pi) z) := by
      intro z
      by_cases hz : z ∈ Ioo 1 ‖v‖
      · have hset : Prod.mk z ⁻¹' T = Metric.ball (0 : E2) ((‖v‖ - z) / R) := by
          ext w; simp [T, Metric.mem_ball, dist_zero_right, hz.1, hz.2]
        rw [hset, EuclideanSpace.volume_ball_fin_two, indicator_of_mem hz,
          ← ENNReal.ofReal_pow (div_nonneg (by linarith [hz.2]) hRpos.le),
          ← ENNReal.ofReal_mul (sq_nonneg _)]
      · have hset : Prod.mk z ⁻¹' T = ∅ := by
          ext w; simp only [mem_preimage, T, mem_ofPred_eq, mem_empty_iff_false, iff_false]
          rintro ⟨h1, h2, _⟩; exact hz ⟨h1, h2⟩
        rw [hset, measure_empty, indicator_of_notMem hz, ENNReal.ofReal_zero]
    simp_rw [hslice]
    have hnn : ∀ z : ℝ, 0 ≤ (Ioo 1 ‖v‖).indicator (fun z => ((‖v‖ - z) / R) ^ 2 * Real.pi) z := fun z => by
      by_cases hz : z ∈ Ioo 1 ‖v‖
      · rw [indicator_of_mem hz]; positivity
      · rw [indicator_of_notMem hz]
    have hint : Integrable ((Ioo 1 ‖v‖).indicator (fun z => ((‖v‖ - z) / R) ^ 2 * Real.pi)) := by
      have hc : Continuous (fun z : ℝ => ((‖v‖ - z) / R) ^ 2 * Real.pi) := by fun_prop
      exact (hc.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self).integrable_indicator measurableSet_Ioo
    rw [← ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall hnn)]
    congr 1
    rw [integral_indicator measurableSet_Ioo, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hv1.le]
    -- Compute ∫ z in 1..‖v‖, ((‖v‖ - z) / R)^2 * π via FTC!
    have hftc : ∫ z in (1 : ℝ)..‖v‖, ((‖v‖ - z) / R) ^ 2 * Real.pi =
        Real.pi * (‖v‖ - 1) ^ 3 / (3 * R ^ 2) := by
      let G : ℝ → ℝ := fun z => -(Real.pi / (3 * R ^ 2)) * (‖v‖ - z) ^ 3
      have hd : ∀ z ∈ uIcc (1 : ℝ) ‖v‖, HasDerivAt G (((‖v‖ - z) / R) ^ 2 * Real.pi) z := fun z _ => by
        have h1 : HasDerivAt (fun x : ℝ => ‖v‖ - x) (0 - 1) z :=
          (hasDerivAt_const z ‖v‖).sub (hasDerivAt_id z)
        have h2 : HasDerivAt (fun x : ℝ => (‖v‖ - x) ^ 3) (3 * (‖v‖ - z) ^ 2 * (0 - 1)) z :=
          h1.pow 3
        have h3 := h2.const_mul (-(Real.pi / (3 * R ^ 2)))
        have hder : -(Real.pi / (3 * R ^ 2)) * (3 * (‖v‖ - z) ^ 2 * (0 - 1)) =
            ((‖v‖ - z) / R) ^ 2 * Real.pi := by
          rw [div_pow]; field_simp [hRpos.ne']; ring
        exact hder ▸ h3
      have hc : Continuous (fun z : ℝ => ((‖v‖ - z) / R) ^ 2 * Real.pi) := by fun_prop
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable _ _)]
      dsimp only [G]; ring
    rw [hftc, hR2]
    have hne1 : ‖v‖ ^ 2 - 1 ≠ 0 := by nlinarith
    have hne2 : ‖v‖ + 1 ≠ 0 := by linarith
    field_simp [hne1, hne2]
    ring
  have hP_ne_top : volume {x : E | x ∈ P ∧ 1 < ⟪u_new, x⟫} ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono (fun x hx => hx.1))
      (volume_pos_and_ne_top (polyhedron_of_unit_normals U hU hP_bd).1).2.lt_top).ne
  have hmono : volume.real ((frameMeasEquiv b) ⁻¹' T) ≤ volume.real {x : E | x ∈ P ∧ 1 < ⟪u_new, x⟫} :=
    measureReal_mono hsub hP_ne_top
  rw [Measure.real, hvol_T, hvol_cone, ENNReal.toReal_ofReal (by positivity)] at hmono
  have hv_lt : ‖v‖ < 5 / 4 := by nlinarith
  have hden_lt : 3 * (‖v‖ + 1) ^ 3 < 40 := by
    have h1 : ‖v‖ + 1 < 9 / 4 := by linarith
    have h2 : (‖v‖ + 1) ^ 3 < (9 / 4 : ℝ) ^ 3 := pow_lt_pow_left₀ h1 (by linarith) (by decide)
    norm_num at h2; linarith
  have hcoef : (1 / 20 : ℝ) ≤ Real.pi / (3 * (‖v‖ + 1) ^ 3) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    nlinarith
  calc (1 / 20 : ℝ) * (‖v‖ ^ 2 - 1) ^ 2
      ≤ (Real.pi / (3 * (‖v‖ + 1) ^ 3)) * (‖v‖ ^ 2 - 1) ^ 2 :=
        mul_le_mul_of_nonneg_right hcoef (sq_nonneg _)
    _ = Real.pi * (‖v‖ ^ 2 - 1) ^ 2 / (3 * (‖v‖ + 1) ^ 3) := by ring
    _ ≤ volume.real {x : E | x ∈ P ∧ 1 < ⟪u_new, x⟫} := hmono

/-- Compact net bound: there exists `N₀` such that every optimal circumscribed polyhedron with
at least `N₀` facets lies inside `closedBall 0 √(17/16)` (i.e. `R_max ≤ 1/4`). -/
lemma exists_sphere_net_bound :
    ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ (U : Finset E), (∀ u ∈ U, ‖u‖ = 1) →
      Bornology.IsBounded {x : E | ∀ u ∈ U, ⟪u, x⟫ ≤ 1} →
      OMA.S_mo_421549.optimal {x : E | ∀ u ∈ U, ⟪u, x⟫ ≤ 1} →
      N₀ ≤ U.card → ∀ v ∈ {x : E | ∀ u ∈ U, ⟪u, x⟫ ≤ 1}, ‖v‖ ^ 2 ≤ 17 / 16 := by
  classical
  have hcomp : IsCompact (Metric.sphere (0 : E) 1) := isCompact_sphere (0 : E) 1
  have hcov : Metric.sphere (0 : E) 1 ⊆ ⋃ w ∈ Metric.sphere (0 : E) 1, Metric.ball w (1 / 1000) :=
    fun w hw => mem_biUnion hw (Metric.mem_ball_self (by norm_num))
  obtain ⟨W₀_set, hW₀_sub, hW₀_fin, hW₀_cov⟩ := hcomp.elim_finite_subcover_image
    (fun w _ => Metric.isOpen_ball) hcov
  let W₀ : Finset E := hW₀_fin.toFinset
  have hW₀_unit : ∀ w ∈ W₀, ‖w‖ = 1 := fun w hw => by
    have := hW₀_sub (hW₀_fin.mem_toFinset.mp hw)
    simpa [Metric.mem_sphere, dist_zero_right] using this
  have hsph_inf : (Metric.sphere (0 : E) 1).Infinite := by
    let φ : ℕ → E := fun n =>
      WithLp.toLp 2 ![(n : ℝ) / Real.sqrt ((n : ℝ) ^ 2 + 1), 1 / Real.sqrt ((n : ℝ) ^ 2 + 1), 0]
    have hφ_mem : ∀ n : ℕ, φ n ∈ Metric.sphere (0 : E) 1 := by
      intro n
      rw [Metric.mem_sphere, dist_zero_right]
      have hpos : (0 : ℝ) < (n : ℝ) ^ 2 + 1 := by positivity
      have hsq : ‖φ n‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
        simp only [φ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons, Real.norm_eq_abs, sq_abs, div_pow,
          Real.sq_sqrt hpos.le, one_pow]
        ring_nf; field_simp [hpos.ne']; ring
      nlinarith [norm_nonneg (φ n)]
    have hφ_inj : Function.Injective φ := by
      intro m n h
      have h0 : (φ m) 0 = (φ n) 0 := congrArg (fun x : E => x 0) h
      have h1 : (φ m) 1 = (φ n) 1 := congrArg (fun x : E => x 1) h
      dsimp only [φ] at h0 h1
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
      have hposm : (0 : ℝ) < Real.sqrt ((m : ℝ) ^ 2 + 1) := Real.sqrt_pos.mpr (by positivity)
      have hposn : (0 : ℝ) < Real.sqrt ((n : ℝ) ^ 2 + 1) := Real.sqrt_pos.mpr (by positivity)
      have hden : Real.sqrt ((m : ℝ) ^ 2 + 1) = Real.sqrt ((n : ℝ) ^ 2 + 1) := by
        rw [one_div, one_div, inv_inj] at h1; exact h1
      rw [hden, div_left_inj' hposn.ne'] at h0
      exact Nat.cast_injective h0
    exact Set.infinite_of_injective_forall_mem hφ_inj hφ_mem
  refine ⟨W₀.card + 4, by omega, fun U hU hP_bd hopt hcard v hvP => ?_⟩
  by_contra hgt; push Not at hgt
  -- Extend W₀ to a Finset W ⊆ sphere 0 1 of card = U.card
  have hdiff_inf : (Metric.sphere (0 : E) 1 \ (W₀ : Set E)).Infinite := hsph_inf.sdiff W₀.finite_toSet
  obtain ⟨W₁, hW₁_sub, hW₁_card⟩ := hdiff_inf.exists_subset_card_eq (U.card - W₀.card)
  let W : Finset E := W₀ ∪ W₁
  have hdisj : Disjoint W₀ W₁ := by
    rw [Finset.disjoint_left]
    intro w hw0 hw1; exact (hW₁_sub hw1).2 hw0
  have hW_card : W.card = U.card := by
    rw [Finset.card_union_of_disjoint hdisj, hW₁_card]; omega
  have hW_unit : ∀ w ∈ W, ‖w‖ = 1 := by
    intro w hw
    rcases Finset.mem_union.mp hw with hw0 | hw1
    · exact hW₀_unit w hw0
    · have := (hW₁_sub hw1).1; simpa [Metric.mem_sphere, dist_zero_right] using this
  let Q : Set E := {x : E | ∀ w ∈ W, ⟪w, x⟫ ≤ 1}
  have hQ_sub : Q ⊆ Metric.closedBall (0 : E) (2000000 / 1999999 : ℝ) := by
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    by_cases hx0 : x = 0
    · simp [hx0]; norm_num
    have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    let u : E := ‖x‖⁻¹ • x
    have hu_sph : u ∈ Metric.sphere (0 : E) 1 := by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hxn.le),
        inv_mul_cancel₀ hxn.ne']
    have hmem_cov := hW₀_cov hu_sph
    simp only [mem_iUnion] at hmem_cov
    obtain ⟨w, hw0_set, hdist⟩ := hmem_cov
    have hw0 : w ∈ W₀ := hW₀_fin.mem_toFinset.mpr hw0_set
    rw [Metric.mem_ball, dist_eq_norm] at hdist
    have hwW : w ∈ W := Finset.mem_union_left W₁ hw0
    have hwu : (1999999 / 2000000 : ℝ) ≤ ⟪w, u⟫ := by
      have hsq : ‖u - w‖ ^ 2 = 2 - 2 * ⟪w, u⟫ := by
        rw [norm_sub_sq_real, show ‖u‖ = 1 from by simpa [Metric.mem_sphere, dist_zero_right] using hu_sph,
          hW₀_unit w hw0, real_inner_comm]; ring
      have hlt : ‖u - w‖ ^ 2 < (1 / 1000 : ℝ) ^ 2 := by nlinarith [norm_nonneg (u - w)]
      linarith
    have hwx : ⟪w, x⟫ ≤ 1 := hx w hwW
    have heq : ⟪w, x⟫ = ‖x‖ * ⟪w, u⟫ := by
      dsimp only [u]; rw [inner_smul_right, ← mul_assoc, mul_inv_cancel₀ hxn.ne', one_mul]
    rw [heq] at hwx
    nlinarith
  have hQ_bd : Bornology.IsBounded Q := Metric.isBounded_closedBall.subset hQ_sub
  have hvol_PQ : volume.real {x : E | ∀ u ∈ U, ⟪u, x⟫ ≤ 1} ≤ volume.real Q :=
    optimal_circumscribed_volume_le hU hP_bd hopt hW_unit hQ_bd hW_card
  have hvol_Q_le : volume.real Q ≤ (2000000 / 1999999 : ℝ) ^ 3 * (Real.pi * 4 / 3) := by
    have h1 := measureReal_mono hQ_sub (isCompact_closedBall (0 : E) _ |>.measure_lt_top (μ := volume)).ne
    have h2 : volume.real (Metric.closedBall (0 : E) (2000000 / 1999999 : ℝ)) =
        (2000000 / 1999999 : ℝ) ^ 3 * (Real.pi * 4 / 3) := by
      rw [Measure.real, EuclideanSpace.volume_closedBall_fin_three, ENNReal.toReal_mul,
        ENNReal.toReal_pow, ENNReal.toReal_ofReal (by norm_num),
        ENNReal.toReal_ofReal (by positivity)]
    linarith
  -- Scale v down to v' ∈ P with ‖v'‖^2 = 17/16, shave v' to get lower bound > vol Q!
  have hvpos : 0 < ‖v‖ := by nlinarith [norm_nonneg v]
  set r' : ℝ := Real.sqrt (17 / 16)
  have hr'2 : r' ^ 2 = 17 / 16 := Real.sq_sqrt (by norm_num)
  have hr'1 : 1 < r' := by nlinarith [Real.sqrt_nonneg (17 / 16 : ℝ)]
  have hr'_lt : r' < ‖v‖ := by nlinarith [Real.sqrt_nonneg (17 / 16 : ℝ)]
  let v' : E := (r' / ‖v‖) • v
  have hv'_norm : ‖v'‖ = r' := by
    dsimp only [v']; rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hvpos.ne']
  have hv'_P : v' ∈ {x : E | ∀ u ∈ U, ⟪u, x⟫ ≤ 1} := fun u hu => by
    dsimp only [v']; rw [inner_smul_right]
    have hle1 : r' / ‖v‖ ≤ 1 := (div_le_one hvpos).mpr hr'_lt.le
    have hle2 : ⟪u, v⟫ ≤ 1 := hvP u hu
    nlinarith [div_nonneg (by linarith : 0 ≤ r') hvpos.le]
  obtain ⟨hu_n, _, hshave⟩ := ice_cream_shave hU hP_bd hv'_P (by linarith) (by rw [hv'_norm, hr'2])
  let S_sh : Set E := {x : E | x ∈ {y : E | ∀ u ∈ U, ⟪u, y⟫ ≤ 1} ∧ 1 < ⟪‖v'‖⁻¹ • v', x⟫}
  have hshave_num : (1 / 5120 : ℝ) ≤ volume.real S_sh := by
    have : (1 / 20 : ℝ) * (‖v'‖ ^ 2 - 1) ^ 2 = 1 / 5120 := by rw [hv'_norm, hr'2]; norm_num
    linarith
  have hball_sub : Metric.closedBall (0 : E) 1 ⊆ {x : E | ∀ u ∈ U, ⟪u, x⟫ ≤ 1} := fun x hx u hu => by
    rw [Metric.mem_closedBall, dist_zero_right] at hx
    have hcs := abs_real_inner_le_norm u x
    rw [hU u hu, one_mul] at hcs
    exact (le_abs_self _).trans (hcs.trans hx)
  have hdisj_S : Disjoint (Metric.closedBall (0 : E) 1) S_sh := by
    rw [Set.disjoint_left]
    intro x hxb hxs
    rw [Metric.mem_closedBall, dist_zero_right] at hxb
    have hcs := abs_real_inner_le_norm (‖v'‖⁻¹ • v') x
    rw [hu_n, one_mul] at hcs
    linarith [le_abs_self ⟪‖v'‖⁻¹ • v', x⟫, hxs.2]
  have hS_meas : MeasurableSet S_sh := by
    show MeasurableSet ({x : E | ∀ u ∈ U, ⟪u, x⟫ ≤ 1} ∩ {x : E | (1 : ℝ) < ⟪‖v'‖⁻¹ • v', x⟫})
    exact ((polyhedron_isClosed (polyhedron_of_unit_normals U hU hP_bd).1).measurableSet).inter
      (isOpen_lt continuous_const (continuous_const.inner continuous_id)).measurableSet
  have hP_ne_top : volume {x : E | ∀ u ∈ U, ⟪u, x⟫ ≤ 1} ≠ ⊤ :=
    (volume_pos_and_ne_top (polyhedron_of_unit_normals U hU hP_bd).1).2
  have hunion_sub : Metric.closedBall (0 : E) 1 ∪ S_sh ⊆ {x : E | ∀ u ∈ U, ⟪u, x⟫ ≤ 1} :=
    union_subset hball_sub (fun _ hx => hx.1)
  have hvol_P_ge : (Real.pi * 4 / 3) + 1 / 5120 ≤ volume.real {x : E | ∀ u ∈ U, ⟪u, x⟫ ≤ 1} := by
    have h1 := measure_mono (μ := volume) hunion_sub
    rw [measure_union hdisj_S hS_meas] at h1
    have h2 : volume.real (Metric.closedBall (0 : E) 1) + volume.real S_sh ≤
        volume.real {x : E | ∀ u ∈ U, ⟪u, x⟫ ≤ 1} := by
      simp only [Measure.real]
      rw [← ENNReal.toReal_add (isCompact_closedBall (0 : E) 1 |>.measure_lt_top (μ := volume)).ne
        (lt_of_le_of_lt (measure_mono (μ := volume) (fun _ hx => hx.1)) hP_ne_top.lt_top).ne]
      exact ENNReal.toReal_mono hP_ne_top h1
    have hball_vol : volume.real (Metric.closedBall (0 : E) 1) = Real.pi * 4 / 3 := by
      rw [Measure.real, EuclideanSpace.volume_closedBall_fin_three, ENNReal.toReal_mul,
        ENNReal.toReal_pow, ENNReal.toReal_ofReal zero_le_one, one_pow, one_mul,
        ENNReal.toReal_ofReal (by positivity)]
    linarith
  have hpi4 : Real.pi < 4 := Real.pi_lt_four
  have hnum : ((2000000 / 1999999 : ℝ) ^ 3 - 1) * (4 * 4 / 3) < 1 / 5120 := by norm_num
  have hpi_pos : 0 < Real.pi * 4 / 3 := by positivity
  have hdiff_pos : 0 < (2000000 / 1999999 : ℝ) ^ 3 - 1 := by norm_num
  nlinarith

/-- Neighbor cylinder volume bound: for a facet `Fu u₁` of a circumscribed polyhedron with
`‖x‖^2 ≤ 1 + R^2` (`0 < R ≤ 1/4`), every neighboring normal `u ∈ N` satisfies `‖u - u₁‖ ≤ 2 R`
and `∑ u ∈ N, planeArea (Fu u) ≤ 27 * π * R^2`. -/
lemma neighbor_cylinder_sum_area {U : Finset E} (hU : ∀ u ∈ U, ‖u‖ = 1)
    (hP_bd : Bornology.IsBounded {x : E | ∀ u ∈ U, ⟪u, x⟫ ≤ 1})
    {R : ℝ} (hR0 : 0 < R) (hR_le : R ≤ 1 / 4)
    (hP_rad : ∀ x ∈ {x : E | ∀ u ∈ U, ⟪u, x⟫ ≤ 1}, ‖x‖ ^ 2 ≤ 1 + R ^ 2)
    {u₁ : E} (hu₁ : u₁ ∈ U) {N : Finset E} (hN_sub : N ⊆ U.erase u₁)
    (hN_int : ∀ u ∈ N,
      ({x : E | x ∈ {y : E | ∀ w ∈ U, ⟪w, y⟫ ≤ 1} ∧ ⟪u₁, x⟫ = 1} ∩
       {x : E | x ∈ {y : E | ∀ w ∈ U, ⟪w, y⟫ ≤ 1} ∧ ⟪u, x⟫ = 1}).Nonempty) :
    let P : Set E := {x : E | ∀ u ∈ U, ⟪u, x⟫ ≤ 1}
    let Fu : E → Set E := fun u => {x : E | x ∈ P ∧ ⟪u, x⟫ = 1}
    (∀ u ∈ N, ‖u - u₁‖ ≤ 2 * R) ∧
    ∑ u ∈ N, (μH[(2 : ℝ)] (Fu u)).toReal / (c2 : ℝ) ≤ 27 * Real.pi * R ^ 2 := by
  classical
  intro P Fu
  obtain ⟨hP_poly, hP0, hfaces_eq, _, _⟩ := polyhedron_of_unit_normals U hU hP_bd
  have hFu_rad : ∀ u ∈ U, ∀ y ∈ Fu u, ‖y - u‖ ≤ R := fun u hu y hy => by
    have hsq : ‖y - u‖ ^ 2 ≤ R ^ 2 := by
      rw [norm_sub_sq_real, real_inner_comm, hy.2, hU u hu]
      linarith [hP_rad y hy.1]
    nlinarith [norm_nonneg (y - u)]
  have hN_dist : ∀ u ∈ N, ‖u - u₁‖ ≤ 2 * R := by
    intro u hu
    have huU : u ∈ U := (Finset.mem_erase.mp (hN_sub hu)).2
    rcases hN_int u hu with ⟨p, hp1, hpu⟩
    have h1 : ‖p - u₁‖ ≤ R := hFu_rad u₁ hu₁ p hp1
    have h2 : ‖p - u‖ ≤ R := hFu_rad u huU p hpu
    have htri : ‖u - u₁‖ ≤ ‖u - p‖ + ‖p - u₁‖ := by
      have : u - u₁ = (u - p) + (p - u₁) := by abel
      rw [this]; exact norm_add_le _ _
    rw [norm_sub_rev u p] at htri
    linarith
  refine ⟨hN_dist, ?_⟩
  obtain ⟨b₁, hb₁⟩ := exists_orthonormalBasis_first u₁ (hU u₁ hu₁)
  let cone : E → Set E := fun u => {x : E | ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ ∃ y ∈ Fu u, x = t • y}
  let Cyl : Set E := (frameMeasEquiv b₁) ⁻¹' (Ioc 0 1 ×ˢ Metric.closedBall (0 : E2) (3 * R))
  have hcone_sub : ∀ u ∈ N, cone u ⊆ Cyl := by
    intro u hu
    rintro x ⟨t, ht0, ht1, y, hy, rfl⟩
    have huU : u ∈ U := (Finset.mem_erase.mp (hN_sub hu)).2
    have hyu : ‖y - u‖ ≤ R := hFu_rad u huU y hy
    have huu1 : ‖u - u₁‖ ≤ 2 * R := hN_dist u hu
    have hyu1 : ‖y - u₁‖ ≤ 3 * R := by
      have : y - u₁ = (y - u) + (u - u₁) := by abel
      rw [this]; linarith [norm_add_le (y - u) (u - u₁)]
    have hy_in_pos : 0 < ⟪u₁, y⟫ := by
      have hcs := abs_real_inner_le_norm u₁ (y - u₁)
      rw [hU u₁ hu₁, one_mul] at hcs
      have heq : ⟪u₁, y⟫ = 1 + ⟪u₁, y - u₁⟫ := by
        rw [inner_sub_right, real_inner_self_eq_norm_sq, hU u₁ hu₁]; ring
      linarith [neg_abs_le ⟪u₁, y - u₁⟫]
    have hy_in_le : ⟪u₁, y⟫ ≤ 1 := hy.1 u₁ hu₁
    simp only [Cyl, mem_preimage, mem_prod, mem_Ioc, Metric.mem_closedBall, dist_zero_right,
      frameMeasEquiv_apply, hb₁]
    refine ⟨⟨by rw [inner_smul_right]; positivity, by rw [inner_smul_right]; nlinarith⟩, ?_⟩
    -- Transverse norm of t • y is t * ‖proj(y)‖ ≤ ‖proj(y - u₁)‖ ≤ ‖y - u₁‖ ≤ 3 R
    have hnorm_w : ‖WithLp.toLp 2 ![⟪b₁ 1, t • y⟫, ⟪b₁ 2, t • y⟫]‖ ^ 2 ≤ (3 * R) ^ 2 := by
      have h1 : ‖WithLp.toLp 2 ![⟪b₁ 1, y⟫, ⟪b₁ 2, y⟫]‖ ^ 2 ≤ ‖y - u₁‖ ^ 2 := by
        have hpyth : ‖y - u₁‖ ^ 2 = ⟪b₁ 0, y - u₁⟫ ^ 2 + ⟪b₁ 1, y - u₁⟫ ^ 2 + ⟪b₁ 2, y - u₁⟫ ^ 2 := by
          have := b₁.repr.norm_map (y - u₁)
          rw [← this, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
          simp only [Real.norm_eq_abs, sq_abs, b₁.repr_apply_apply]
        have ho1 : ⟪b₁ 1, u₁⟫ = 0 := by rw [← hb₁]; exact b₁.orthonormal.2 (by decide)
        have ho2 : ⟪b₁ 2, u₁⟫ = 0 := by rw [← hb₁]; exact b₁.orthonormal.2 (by decide)
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
        rw [inner_sub_right, inner_sub_right, inner_sub_right, ho1, ho2, sub_zero, sub_zero] at hpyth
        nlinarith [sq_nonneg (⟪b₁ 0, y⟫ - ⟪b₁ 0, u₁⟫)]
      have h2 : ‖WithLp.toLp 2 ![⟪b₁ 1, t • y⟫, ⟪b₁ 2, t • y⟫]‖ ^ 2 =
          t ^ 2 * ‖WithLp.toLp 2 ![⟪b₁ 1, y⟫, ⟪b₁ 2, y⟫]‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
        simp only [inner_smul_right, Matrix.cons_val_zero, Matrix.cons_val_one,
          Real.norm_eq_abs, abs_mul, mul_pow, sq_abs]; ring
      rw [h2]
      have h3 : ‖y - u₁‖ ^ 2 ≤ (3 * R) ^ 2 := by nlinarith [norm_nonneg (y - u₁)]
      have ht2 : t ^ 2 ≤ 1 := by nlinarith
      have hnn : 0 ≤ ‖WithLp.toLp 2 ![⟪b₁ 1, y⟫, ⟪b₁ 2, y⟫]‖ ^ 2 := sq_nonneg _
      nlinarith
    nlinarith [norm_nonneg (WithLp.toLp 2 ![⟪b₁ 1, t • y⟫, ⟪b₁ 2, t • y⟫])]
  -- Pairwise intersections of cones have measure 0, and each cone has volume (1/3) * c2⁻¹ * μH[2](Fu u)
  have hFu_face : ∀ u ∈ U, Fu u ∈ OMA.S_mo_421549.faces P 2 := fun u hu =>
    hfaces_eq.symm ▸ mem_image_of_mem Fu hu
  have hFu_h1 : ∀ u ∈ U, facetHeight P (Fu u) = 1 ∧ facetNormal P (Fu u) = u := fun u hu => by
    have hF := hFu_face u hu
    obtain ⟨huF, hPF, hFeq⟩ := facetNormal_spec hF
    have huniq := facet_unit_normal_unique hP_poly hF huF (hU u hu) hPF (fun x hx => hx u hu) hFeq rfl
    exact ⟨huniq.2, huniq.1⟩
  have hcone_vol : ∀ u ∈ U, volume (cone u) = ENNReal.ofReal (1 / 3) * (c2 : ℝ≥0∞)⁻¹ * μH[(2 : ℝ)] (Fu u) := by
    intro u hu
    have hv := volume_facet_cone hP_poly (hFu_face u hu) le_rfl zero_le_one
      (by rw [(hFu_h1 u hu).1]; exact one_pos)
    rw [(hFu_h1 u hu).1, show (1 : ℝ) * (1 ^ 3 - 0 ^ 3) / 3 = 1 / 3 by norm_num] at hv
    exact hv
  have hcone_meas : ∀ u ∈ U, MeasurableSet (cone u) := by
    intro u hu
    obtain ⟨b, hb⟩ := exists_orthonormalBasis_first u (hU u hu)
    let A : Set E2 := planeMap b 1 ⁻¹' (Fu u)
    have hA_meas : MeasurableSet A :=
      ((facet_isCompact hP_poly (hFu_face u hu)).isClosed.preimage (planeMap_isometry b 1).continuous).measurableSet
    let T : Set (ℝ × E2) := {q | 0 < q.1 ∧ q.1 ≤ 1 ∧ (1 / q.1) • q.2 ∈ A}
    have hT_m : MeasurableSet T := by
      have hTeq : T = ({q : ℝ × E2 | 0 < q.1} ∩ {q : ℝ × E2 | q.1 ≤ 1}) ∩
          ((fun q : ℝ × E2 => (1 / q.1) • q.2) ⁻¹' A) := by ext q; simp [T, and_assoc]
      rw [hTeq]
      exact ((measurableSet_Ioi.preimage measurable_fst).inter
        (measurableSet_Iic.preimage measurable_fst)).inter
        (hA_meas.preimage ((measurable_const.div measurable_fst).smul measurable_snd))
    have hpre : frameMeasEquiv b ⁻¹' T = cone u := by
      ext x; simp only [mem_preimage, T, cone, mem_ofPred_eq]
      constructor
      · rintro ⟨h1, h2, h3⟩
        set z := (frameMeasEquiv b x).1; set w := (frameMeasEquiv b x).2
        refine ⟨z, h1, h2, planeMap b 1 ((1 / z) • w), h3, ?_⟩
        have hx : x = planeMap b z w := by
          have := (frameMeasEquiv b).symm_apply_apply x; rw [← this, frameMeasEquiv_symm_apply]
        rw [hx]; simp only [planeMap, PiLp.smul_apply, smul_eq_mul, smul_add, smul_smul]
        rw [mul_one, ← mul_assoc, mul_one_div_cancel h1.ne', one_mul,
          ← mul_assoc, mul_one_div_cancel h1.ne', one_mul]
      · rintro ⟨t, ht1, ht2, y, hy, rfl⟩
        have hy_im : y ∈ range (planeMap b 1) := by rw [planeMap_range, hb]; exact hy.2
        rcases hy_im with ⟨w, rfl⟩
        have hlin : t • planeMap b 1 w = planeMap b t (t • w) := by
          simp only [planeMap, PiLp.smul_apply, smul_eq_mul, smul_add, smul_smul, mul_one]
        have hfm : frameMeasEquiv b (t • planeMap b 1 w) = (t, t • w) := by
          rw [hlin, ← frameMeasEquiv_symm_apply, MeasurableEquiv.apply_symm_apply]
        rw [hfm]
        refine ⟨ht1, ht2, ?_⟩
        show planeMap b 1 ((1 / t) • (t • w)) ∈ Fu u
        rw [smul_smul, one_div_mul_cancel ht1.ne', one_smul]; exact hy
    rw [← hpre]; exact hT_m.preimage (frameMeasEquiv b).measurable
  have hcone_inter : ∀ u ∈ U, ∀ u' ∈ U, u ≠ u' → volume (cone u ∩ cone u') = 0 := by
    intro u hu u' hu' hne
    have hFne : Fu u ≠ Fu u' := fun hEq => hne (by
      have h1 := (hFu_h1 u hu).2; have h2 := (hFu_h1 u' hu').2; rw [hEq] at h1; exact h1.symm.trans h2)
    have hsub : cone u ∩ cone u' ⊆ {x : E | ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ ∃ y ∈ Fu u ∩ Fu u', x = t • y} := by
      rintro x ⟨⟨t₁, ht₁0, ht₁1, y₁, hy₁, rfl⟩, ⟨t₂, ht₂0, _, y₂, hy₂, heq⟩⟩
      have ht12 : t₁ = t₂ := by
        have h1 : t₁ ≤ t₂ := by
          have := congrArg (fun z => ⟪u, z⟫) heq
          rw [inner_smul_right, inner_smul_right, hy₁.2, mul_one] at this
          nlinarith [hy₂.1 u hu]
        have h2 : t₂ ≤ t₁ := by
          have := congrArg (fun z => ⟪u', z⟫) heq
          rw [inner_smul_right, inner_smul_right, hy₂.2, mul_one] at this
          nlinarith [hy₁.1 u' hu']
        exact le_antisymm h1 h2
      subst ht12
      exact ⟨t₁, ht₁0, ht₁1, y₁, ⟨hy₁, (smul_right_injective E ht₁0.ne' heq) ▸ hy₂⟩, rfl⟩
    obtain ⟨b, hb⟩ := exists_orthonormalBasis_first u (hU u hu)
    let A12 : Set E2 := planeMap b 1 ⁻¹' (Fu u ∩ Fu u')
    have hA12_meas : MeasurableSet A12 :=
      (((facet_isCompact hP_poly (hFu_face u hu)).isClosed.inter
        (facet_isCompact hP_poly (hFu_face u' hu')).isClosed).preimage
        (planeMap_isometry b 1).continuous).measurableSet
    have hA12_im : planeMap b 1 '' A12 = Fu u ∩ Fu u' :=
      image_preimage_eq_iff.mpr fun x hx => by rw [planeMap_range, hb]; exact hx.1.2
    have hA12_zero : volume A12 = 0 := by
      have h0h := hausdorff2_eq_zero_of_finrank_le_one
        (facet_inter_finrank_le_one hP_poly (hFu_face u hu) (hFu_face u' hu') hFne)
      rw [← hA12_im, hausdorff2_planeMap_image] at h0h
      exact (mul_eq_zero.mp h0h).resolve_left (by exact_mod_cast c2_pos.ne')
    have hset_eq : {x : E | ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ ∃ y ∈ Fu u ∩ Fu u', x = t • y} =
        {x : E | ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ ∃ w ∈ A12, x = t • planeMap b 1 w} := by
      ext x; simp only [mem_ofPred_eq]; constructor
      · rintro ⟨t, h1, h2, y, hy, rfl⟩; rw [← hA12_im] at hy; rcases hy with ⟨w, hw, rfl⟩; exact ⟨t, h1, h2, w, hw, rfl⟩
      · rintro ⟨t, h1, h2, w, hw, rfl⟩; exact ⟨t, h1, h2, planeMap b 1 w, hw, rfl⟩
    refine measure_mono_null hsub ?_
    rw [hset_eq, volume_radial_cone b one_pos le_rfl zero_le_one hA12_meas, hA12_zero, mul_zero]
  have hsum_eq : ∀ T : Finset E, T ⊆ U → volume (⋃ u ∈ T, cone u) = ∑ u ∈ T, volume (cone u) := by
    intro T
    induction T using Finset.induction_on with
    | empty => intro _; simp
    | @insert u T huT ih =>
      intro hTU
      have huU : u ∈ U := hTU (Finset.mem_insert_self u T)
      have hsubT : T ⊆ U := (Finset.subset_insert u T).trans hTU
      rw [Finset.set_biUnion_insert, Finset.sum_insert huT, ← ih hsubT]
      have hnull : volume (cone u ∩ ⋃ w ∈ T, cone w) = 0 := by
        rw [inter_iUnion₂]
        have hbi : (⋃ w ∈ T, cone u ∩ cone w) = ⋃ w ∈ (T : Set E), cone u ∩ cone w := rfl
        rw [hbi, measure_biUnion_null_iff T.countable_toSet]
        intro w hw; exact hcone_inter u huU w (hsubT hw) (fun h => huT (h ▸ hw))
      have hUm : MeasurableSet (⋃ w ∈ T, cone w) :=
        Finset.measurableSet_biUnion T fun w hw => hcone_meas w (hsubT hw)
      have := measure_union_add_inter (μ := volume) (cone u) hUm
      rwa [hnull, add_zero] at this
  have hNU : N ⊆ U := hN_sub.trans (Finset.erase_subset _ _)
  have hvol_cyl : volume Cyl = ENNReal.ofReal (9 * Real.pi * R ^ 2) := by
    have hprod_m : MeasurableSet (Ioc (0 : ℝ) 1 ×ˢ Metric.closedBall (0 : E2) (3 * R)) :=
      measurableSet_Ioc.prod measurableSet_closedBall
    rw [show volume Cyl = (volume.prod volume) (Ioc (0 : ℝ) 1 ×ˢ Metric.closedBall (0 : E2) (3 * R)) from
      (volume_preserving_frameMeasEquiv b₁).measure_preimage hprod_m.nullMeasurableSet,
      Measure.prod_prod, Real.volume_Ioc, sub_zero, ENNReal.ofReal_one, one_mul,
      EuclideanSpace.volume_closedBall_fin_two, ← ENNReal.ofReal_pow (by positivity),
      ← ENNReal.ofReal_mul (sq_nonneg _)]
    congr 1; ring
  have hle_enn : ∑ u ∈ N, ENNReal.ofReal (1 / 3) * (c2 : ℝ≥0∞)⁻¹ * μH[(2 : ℝ)] (Fu u) ≤
      ENNReal.ofReal (9 * Real.pi * R ^ 2) := by
    calc ∑ u ∈ N, ENNReal.ofReal (1 / 3) * (c2 : ℝ≥0∞)⁻¹ * μH[(2 : ℝ)] (Fu u)
        = ∑ u ∈ N, volume (cone u) := Finset.sum_congr rfl fun u hu => (hcone_vol u (hNU hu)).symm
      _ = volume (⋃ u ∈ N, cone u) := (hsum_eq N hNU).symm
      _ ≤ volume Cyl := measure_mono (iUnion₂_subset fun u hu => hcone_sub u hu)
      _ = ENNReal.ofReal (9 * Real.pi * R ^ 2) := hvol_cyl
  have hle_real := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_enn
  rw [ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_sum fun u hu =>
    ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.inv_ne_top.mpr (by exact_mod_cast c2_pos.ne')))
      (facet_hausdorff2_ne_top hP_poly (hFu_face u (hNU hu)))] at hle_real
  have hsum_simp : (∑ u ∈ N, (ENNReal.ofReal (1 / 3) * (c2 : ℝ≥0∞)⁻¹ * μH[(2 : ℝ)] (Fu u)).toReal) =
      (1 / 3 : ℝ) * ∑ u ∈ N, (μH[(2 : ℝ)] (Fu u)).toReal / (c2 : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num),
      ENNReal.toReal_inv, ENNReal.coe_toReal]
    ring
  linarith

/-- 2D disk packing in the tangent plane to `u₁`: among `N'` unit vectors within distance `2 R`
of `u₁` (`R ≤ 1/4`, `k ≥ 100`, `k ≤ 2 * N'.card`), two distinct vectors lie within `20 R / √k`. -/
lemma two_dim_disk_packing {N' : Finset E} {u₁ : E} (hu₁ : ‖u₁‖ = 1)
    {R : ℝ} (hR0 : 0 < R) (hR_le : R ≤ 1 / 4) {k : ℕ} (hk : 100 ≤ k) (hcard : k ≤ 2 * N'.card)
    (hN' : ∀ u ∈ N', ‖u‖ = 1 ∧ ‖u - u₁‖ ≤ 2 * R) :
    ∃ u_j ∈ N', ∃ u_l ∈ N', u_j ≠ u_l ∧ ‖u_j - u_l‖ ≤ 20 * R / Real.sqrt (k : ℝ) := by
  by_contra hno
  push Not at hno
  obtain ⟨b₁, hb₁⟩ := exists_orthonormalBasis_first u₁ hu₁
  let proj : E → E2 := fun x => (frameMeasEquiv b₁ x).2
  set r : ℝ := 5 * R / Real.sqrt (k : ℝ)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hsk_pos : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr hk_pos
  have hsk_ge10 : 10 ≤ Real.sqrt (k : ℝ) := by
    have h100 : (100 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have := Real.sqrt_le_sqrt h100
    rwa [show Real.sqrt 100 = 10 by rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at this
  have hr_pos : 0 < r := div_pos (by positivity) hsk_pos
  have hr_le : r ≤ R / 2 := by
    dsimp only [r]; rw [div_le_div_iff₀ hsk_pos (by norm_num)]; nlinarith
  -- Projection norm bounds: ‖proj u‖ ≤ 2 R and ‖proj u - proj u'‖ ≥ (1/2) ‖u - u'‖
  have hproj_norm : ∀ u ∈ N', ‖proj u‖ ≤ 2 * R := fun u hu => by
    have hpyth : ‖u - u₁‖ ^ 2 = ⟪b₁ 0, u - u₁⟫ ^ 2 + ‖proj u‖ ^ 2 := by
      have := b₁.repr.norm_map (u - u₁)
      rw [← this, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp only [proj, frameMeasEquiv_apply, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs, b₁.repr_apply_apply]
      have ho1 : ⟪b₁ 1, u₁⟫ = 0 := by rw [← hb₁]; exact b₁.orthonormal.2 (by decide)
      have ho2 : ⟪b₁ 2, u₁⟫ = 0 := by rw [← hb₁]; exact b₁.orthonormal.2 (by decide)
      rw [inner_sub_right, inner_sub_right, inner_sub_right, ho1, ho2, sub_zero, sub_zero]; ring
    nlinarith [(hN' u hu).2, norm_nonneg (proj u), norm_nonneg (u - u₁), sq_nonneg ⟪b₁ 0, u - u₁⟫]
  have hproj_dist : ∀ u ∈ N', ∀ u' ∈ N', u ≠ u' → 2 * r < ‖proj u - proj u'‖ := by
    intro u hu u' hu' hne
    have hgt := hno u hu u' hu' hne
    have h1 : ⟪u₁, u⟫ = 1 - ‖u - u₁‖ ^ 2 / 2 := by
      have := norm_sub_sq_real u u₁; rw [(hN' u hu).1, hu₁, real_inner_comm] at this; linarith
    have h2 : ⟪u₁, u'⟫ = 1 - ‖u' - u₁‖ ^ 2 / 2 := by
      have := norm_sub_sq_real u' u₁; rw [(hN' u' hu').1, hu₁, real_inner_comm] at this; linarith
    have habs : |⟪u₁, u - u'⟫| ≤ (1 / 2) * ‖u - u'‖ := by
      rw [inner_sub_right, h1, h2]
      have hid : (1 - ‖u - u₁‖ ^ 2 / 2) - (1 - ‖u' - u₁‖ ^ 2 / 2) =
          (1 / 2) * (‖u' - u₁‖ - ‖u - u₁‖) * (‖u' - u₁‖ + ‖u - u₁‖) := by ring
      rw [hid, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
        abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
      have htri : |‖u' - u₁‖ - ‖u - u₁‖| ≤ ‖u - u'‖ := by
        have := abs_norm_sub_norm_le (u' - u₁) (u - u₁)
        rw [sub_sub_sub_cancel_right] at this
        rwa [norm_sub_rev u' u] at this
      have hsum : ‖u' - u₁‖ + ‖u - u₁‖ ≤ 1 := by linarith [(hN' u hu).2, (hN' u' hu').2]
      nlinarith [abs_nonneg (‖u' - u₁‖ - ‖u - u₁‖)]
    have hpyth : ‖u - u'‖ ^ 2 = ⟪u₁, u - u'⟫ ^ 2 + ‖proj u - proj u'‖ ^ 2 := by
      have := b₁.repr.norm_map (u - u')
      rw [← this, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp only [proj, frameMeasEquiv_apply, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
        PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs,
        b₁.repr_apply_apply, hb₁, inner_sub_right]
      ring
    have hsq_ge : (3 / 4 : ℝ) * ‖u - u'‖ ^ 2 ≤ ‖proj u - proj u'‖ ^ 2 := by
      have : ⟪u₁, u - u'⟫ ^ 2 ≤ ((1 / 2) * ‖u - u'‖) ^ 2 := by
        rw [← sq_abs ⟪u₁, u - u'⟫]; nlinarith [abs_nonneg ⟪u₁, u - u'⟫]
      linarith
    have h2r : 2 * r = 10 * R / Real.sqrt (k : ℝ) := by dsimp only [r]; ring
    have hgt2 : (20 * R / Real.sqrt (k : ℝ)) ^ 2 < ‖u - u'‖ ^ 2 := by
      nlinarith [div_nonneg (by positivity : 0 ≤ 20 * R) hsk_pos.le]
    have h2r2 : (2 * r) ^ 2 = (10 * R / Real.sqrt (k : ℝ)) ^ 2 := by rw [h2r]
    have hnum : (10 * R / Real.sqrt (k : ℝ)) ^ 2 < (3 / 4 : ℝ) * (20 * R / Real.sqrt (k : ℝ)) ^ 2 := by
      have hpos : 0 < (R / Real.sqrt (k : ℝ)) ^ 2 := sq_pos_of_pos (div_pos hR0 hsk_pos)
      have h1 : (10 * R / Real.sqrt (k : ℝ)) ^ 2 = 100 * (R / Real.sqrt (k : ℝ)) ^ 2 := by ring
      have h2 : (3 / 4 : ℝ) * (20 * R / Real.sqrt (k : ℝ)) ^ 2 = 300 * (R / Real.sqrt (k : ℝ)) ^ 2 := by ring
      linarith
    nlinarith [norm_nonneg (proj u - proj u')]
  -- Disjoint balls ball (proj u) r ⊆ ball 0 (5/2 * R)
  have hdisj : Set.PairwiseDisjoint (N' : Set E) (fun u => Metric.ball (proj u) r) := by
    intro u hu u' hu' hne
    rw [Function.onFun, Set.disjoint_left]
    intro w hw1 hw2
    rw [Metric.mem_ball, dist_eq_norm] at hw1 hw2
    have htri : ‖proj u - proj u'‖ ≤ ‖proj u - w‖ + ‖w - proj u'‖ := by
      have : proj u - proj u' = (proj u - w) + (w - proj u') := by abel
      rw [this]; exact norm_add_le _ _
    rw [norm_sub_rev (proj u) w] at htri
    linarith [hproj_dist u hu u' hu' hne]
  have hsub : ⋃ u ∈ N', Metric.ball (proj u) r ⊆ Metric.ball (0 : E2) ((5 / 2) * R) := by
    refine iUnion₂_subset fun u hu w hw => ?_
    rw [Metric.mem_ball, dist_eq_norm] at hw
    rw [Metric.mem_ball, dist_zero_right]
    have htri : ‖w‖ ≤ ‖w - proj u‖ + ‖proj u‖ := by
      simpa [sub_add_cancel] using norm_add_le (w - proj u) (proj u)
    linarith [hproj_norm u hu]
  have hvol_le : ∑ u ∈ N', volume (Metric.ball (proj u) r) ≤ volume (Metric.ball (0 : E2) ((5 / 2) * R)) := by
    rw [← measure_biUnion_finset hdisj (fun _ _ => measurableSet_ball)]
    exact measure_mono hsub
  simp only [EuclideanSpace.volume_ball_fin_two, Finset.sum_const, nsmul_eq_mul] at hvol_le
  have hreal_le := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
    ENNReal.ofReal_ne_top) hvol_le
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_pow, ENNReal.toReal_pow, ENNReal.toReal_ofReal hr_pos.le,
    ENNReal.toReal_ofReal Real.pi_pos.le, ENNReal.toReal_ofReal (by positivity)] at hreal_le
  have hpi : 0 < Real.pi := Real.pi_pos
  have hcard_r : (k : ℝ) ≤ 2 * (N'.card : ℝ) := by exact_mod_cast hcard
  have hr2 : r ^ 2 = 25 * R ^ 2 / (k : ℝ) := by
    dsimp only [r]; rw [div_pow, Real.sq_sqrt hk_pos.le]; ring
  rw [hr2] at hreal_le
  have hbig : (25 / 2 : ℝ) * R ^ 2 ≤ (N'.card : ℝ) * (25 * R ^ 2 / (k : ℝ)) := by
    rw [← mul_div_assoc, le_div_iff₀ hk_pos]
    nlinarith [sq_pos_of_pos hR0]
  have hsmall : ((5 / 2 : ℝ) * R) ^ 2 = (25 / 4 : ℝ) * R ^ 2 := by ring
  rw [hsmall] at hreal_le
  nlinarith [mul_pos hpi (sq_pos_of_pos hR0)]

/-- Deletion frustum bound: removing one normal `u_j` that has a nearby surviving normal `u_l`
(`δ = ‖u_j - u_l‖`, `η = δ^2/2 + δ R ≤ 1/100`) keeps `Q' = P(U.erase u_j)` bounded and increases
volume by at most `3 * η * planeArea (Fu u_j)`. -/
lemma delete_frustum_bound {U : Finset E} (hU : ∀ u ∈ U, ‖u‖ = 1)
    (hP_bd : Bornology.IsBounded {x : E | ∀ u ∈ U, ⟪u, x⟫ ≤ 1})
    {R : ℝ} (hR0 : 0 < R)
    (hP_rad : ∀ x ∈ {x : E | ∀ u ∈ U, ⟪u, x⟫ ≤ 1}, ‖x‖ ^ 2 ≤ 1 + R ^ 2)
    {u_j u_l : E} (huj : u_j ∈ U) (hul : u_l ∈ U) (hne : u_j ≠ u_l)
    (hη : ‖u_j - u_l‖ ^ 2 / 2 + ‖u_j - u_l‖ * R ≤ 1 / 100) :
    let P : Set E := {x : E | ∀ u ∈ U, ⟪u, x⟫ ≤ 1}
    let Q' : Set E := {x : E | ∀ u ∈ U.erase u_j, ⟪u, x⟫ ≤ 1}
    let Fu_j : Set E := {x : E | x ∈ P ∧ ⟪u_j, x⟫ = 1}
    let η : ℝ := ‖u_j - u_l‖ ^ 2 / 2 + ‖u_j - u_l‖ * R
    Bornology.IsBounded Q' ∧
    volume.real (Q' \ P) ≤ 3 * η * ((μH[(2 : ℝ)] Fu_j).toReal / (c2 : ℝ)) := by
  classical
  intro P Q' Fu_j η
  obtain ⟨hP_poly, _, hfaces_eq, _, _⟩ := polyhedron_of_unit_normals U hU hP_bd
  have hη_nn : 0 ≤ η := by dsimp only [η]; positivity
  have hul_er : u_l ∈ U.erase u_j := Finset.mem_erase.mpr ⟨hne.symm, hul⟩
  have hinner_l : ∀ y ∈ Fu_j, 1 - η ≤ ⟪u_l, y⟫ := by
    intro y hy
    have hyu : ‖y - u_j‖ ≤ R := by
      have hsq : ‖y - u_j‖ ^ 2 ≤ R ^ 2 := by
        rw [norm_sub_sq_real, real_inner_comm, hy.2, hU u_j huj]
        linarith [hP_rad y hy.1]
      nlinarith [norm_nonneg (y - u_j)]
    have h1 : ⟪u_l, u_j⟫ = 1 - ‖u_j - u_l‖ ^ 2 / 2 := by
      have := norm_sub_sq_real u_j u_l; rw [hU u_j huj, hU u_l hul, real_inner_comm] at this; linarith
    have h2 : ⟪u_l, y⟫ = ⟪u_l, u_j⟫ + ⟪u_l - u_j, y - u_j⟫ := by
      rw [inner_sub_left, inner_sub_right, inner_sub_right, hy.2, real_inner_self_eq_norm_sq, hU u_j huj]
      ring
    have hcs := abs_real_inner_le_norm (u_l - u_j) (y - u_j)
    rw [norm_sub_rev u_l u_j] at hcs
    have h3 : -(‖u_j - u_l‖ * R) ≤ ⟪u_l - u_j, y - u_j⟫ := by
      have hle : |⟪u_l - u_j, y - u_j⟫| ≤ ‖u_j - u_l‖ * R :=
        hcs.trans (mul_le_mul_of_nonneg_left hyu (norm_nonneg _))
      linarith [neg_abs_le ⟪u_l - u_j, y - u_j⟫]
    dsimp only [η]; linarith
  let frust : Set E := {x : E | ∃ r : ℝ, 1 < r ∧ r ≤ 1 + 2 * η ∧ ∃ y ∈ Fu_j, x = r • y}
  have hsub_frust : Q' \ P ⊆ frust := by
    rintro x ⟨hxQ, hxnotP⟩
    have hx_gt1 : 1 < ⟪u_j, x⟫ := by
      by_contra hle; push Not at hle
      apply hxnotP; intro u hu
      by_cases huj_eq : u = u_j
      · exact huj_eq ▸ hle
      · exact hxQ u (Finset.mem_erase.mpr ⟨huj_eq, hu⟩)
    set r : ℝ := ⟪u_j, x⟫
    have hr0 : 0 < r := by linarith
    let y : E := r⁻¹ • x
    have hyP : y ∈ P := fun u hu => by
      dsimp only [y]; rw [inner_smul_right]
      by_cases huj_eq : u = u_j
      · rw [huj_eq, inv_mul_cancel₀ hr0.ne']
      · have h1 : ⟪u, x⟫ ≤ 1 := hxQ u (Finset.mem_erase.mpr ⟨huj_eq, hu⟩)
        rw [inv_mul_le_iff₀ hr0]; linarith
    have hyF : y ∈ Fu_j := ⟨hyP, by dsimp only [y]; rw [inner_smul_right, inv_mul_cancel₀ hr0.ne']⟩
    have hr_le : r ≤ 1 + 2 * η := by
      have h1 : 1 - η ≤ ⟪u_l, y⟫ := hinner_l y hyF
      have h2 : ⟪u_l, x⟫ ≤ 1 := hxQ u_l hul_er
      have h3 : ⟪u_l, x⟫ = r * ⟪u_l, y⟫ := by
        dsimp only [y]; rw [inner_smul_right, ← mul_assoc, mul_inv_cancel₀ hr0.ne', one_mul]
      rw [h3] at h2
      have hη_le : η ≤ 1 / 100 := hη
      nlinarith
    exact ⟨r, hx_gt1, hr_le, y, hyF, (smul_inv_smul₀ hr0.ne' x).symm⟩
  have hQ'_bd : Bornology.IsBounded Q' := by
    refine Metric.isBounded_closedBall (x := (0 : E)) (r := 2 * (1 + R)) |>.subset fun x hxQ => ?_
    rw [Metric.mem_closedBall, dist_zero_right]
    by_cases hxP : x ∈ P
    · have h1 : ‖x‖ ^ 2 ≤ 1 + R ^ 2 := hP_rad x hxP
      nlinarith [norm_nonneg x]
    · obtain ⟨r, _, hr_le, y, hyF, rfl⟩ := hsub_frust ⟨hxQ, hxP⟩
      rw [norm_smul, Real.norm_of_nonneg (by linarith)]
      have hy_bd : ‖y‖ ≤ 1 + R := by nlinarith [hP_rad y hyF.1, norm_nonneg y]
      have hη_le : η ≤ 1 / 100 := hη
      nlinarith [norm_nonneg y]
  refine ⟨hQ'_bd, ?_⟩
  have hF_face : Fu_j ∈ OMA.S_mo_421549.faces P 2 := hfaces_eq.symm ▸ mem_image_of_mem _ huj
  have hF_h1 : facetHeight P Fu_j = 1 := by
    obtain ⟨huF, hPF, hFeq⟩ := facetNormal_spec hF_face
    exact (facet_unit_normal_unique hP_poly hF_face huF (hU u_j huj) hPF (fun x hx => hx u_j huj) hFeq rfl).2
  have hfrust_vol : volume frust =
      ENNReal.ofReal (((1 + 2 * η) ^ 3 - 1) / 3) * (c2 : ℝ≥0∞)⁻¹ * μH[(2 : ℝ)] Fu_j := by
    have hv := volume_facet_cone hP_poly hF_face zero_le_one (by linarith : (1 : ℝ) ≤ 1 + 2 * η)
      (by rw [hF_h1]; exact one_pos)
    rw [hF_h1, one_mul, one_pow] at hv
    exact hv
  have hfrust_ne_top : volume frust ≠ ⊤ := by
    rw [hfrust_vol]
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.inv_ne_top.mpr (by exact_mod_cast c2_pos.ne')))
      (facet_hausdorff2_ne_top hP_poly hF_face)
  have hmono : volume.real (Q' \ P) ≤ volume.real frust := measureReal_mono hsub_frust hfrust_ne_top
  have hfrust_r : volume.real frust =
      (((1 + 2 * η) ^ 3 - 1) / 3) * ((μH[(2 : ℝ)] Fu_j).toReal / (c2 : ℝ)) := by
    rw [Measure.real, hfrust_vol, ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by
        have h1 : (1 : ℝ) ≤ 1 + 2 * η := by linarith
        have h2 : (1 : ℝ) ≤ (1 + 2 * η) ^ 3 := one_le_pow₀ h1
        linarith),
      ENNReal.toReal_inv, ENNReal.coe_toReal]
    ring
  rw [hfrust_r] at hmono
  have hη_le : η ≤ 1 / 100 := hη
  have hpoly : ((1 + 2 * η) ^ 3 - 1) / 3 ≤ 3 * η := by nlinarith [sq_nonneg η]
  have harea_nn : 0 ≤ (μH[(2 : ℝ)] Fu_j).toReal / (c2 : ℝ) :=
    div_nonneg ENNReal.toReal_nonneg (NNReal.coe_nonneg _)
  exact hmono.trans (mul_le_mul_of_nonneg_right hpoly harea_nn)

/-- Helper for `circumscribed_edge_bound`: swapping a small-area closely-backed facet `u_j` for
the shaving normal `u_new = ‖v‖⁻¹ • v` strictly decreases volume, contradicting optimality. -/
lemma circumscribed_swap_contradiction {U : Finset E} (hU : ∀ u ∈ U, ‖u‖ = 1)
    (hP_bd : Bornology.IsBounded {x : E | ∀ u ∈ U, ⟪u, x⟫ ≤ 1})
    (hopt : OMA.S_mo_421549.optimal {x : E | ∀ u ∈ U, ⟪u, x⟫ ≤ 1})
    {v : E} (hvP : v ∈ {x : E | ∀ u ∈ U, ⟪u, x⟫ ≤ 1}) (hv_gt1 : 1 < ‖v‖)
    (hP_17 : ∀ x ∈ {x : E | ∀ u ∈ U, ⟪u, x⟫ ≤ 1}, ‖x‖ ^ 2 ≤ 17 / 16)
    {R : ℝ} (hR0 : 0 < R) (hR_le : R ≤ 1 / 4) (hR2 : R ^ 2 = ‖v‖ ^ 2 - 1)
    (hP_rad : ∀ x ∈ {x : E | ∀ u ∈ U, ⟪u, x⟫ ≤ 1}, ‖x‖ ^ 2 ≤ 1 + R ^ 2)
    {k : ℕ} (hk_ge : 100000 ≤ k) {u_j u_l : E} (hujU : u_j ∈ U) (hulU : u_l ∈ U)
    (hjl_ne : u_j ≠ u_l) (hδ_le : ‖u_j - u_l‖ ≤ 20 * R / Real.sqrt (k : ℝ))
    (huj_area : (μH[(2 : ℝ)] {x : E | x ∈ {y : E | ∀ u ∈ U, ⟪u, y⟫ ≤ 1} ∧ ⟪u_j, x⟫ = 1}).toReal / (c2 : ℝ) ≤
      54 * Real.pi * R ^ 2 / (k : ℝ)) : False := by
  classical
  let P : Set E := {x : E | ∀ u ∈ U, ⟪u, x⟫ ≤ 1}
  have hP_poly := (polyhedron_of_unit_normals U hU hP_bd).1
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  set δ : ℝ := ‖u_j - u_l‖
  set η : ℝ := δ ^ 2 / 2 + δ * R
  have hsk_ge : 300 ≤ Real.sqrt (k : ℝ) := by
    have h9 : (90000 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 90000 ≤ k)
    have := Real.sqrt_le_sqrt h9
    rwa [show Real.sqrt 90000 = 300 by rw [show (90000 : ℝ) = 300 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at this
  have hδ_le_R : δ ≤ R / 15 := by
    calc δ ≤ 20 * R / Real.sqrt (k : ℝ) := hδ_le
      _ ≤ 20 * R / 300 := div_le_div_of_nonneg_left (by positivity) (by norm_num) hsk_ge
      _ = R / 15 := by ring
  have hη_le_R2 : η ≤ 40 * R ^ 2 / Real.sqrt (k : ℝ) := by
    have hδ_nn : 0 ≤ δ := norm_nonneg _
    have h1 : δ ^ 2 / 2 + δ * R ≤ (2 * R) * δ := by nlinarith
    have h2 : (2 * R) * δ ≤ (2 * R) * (20 * R / Real.sqrt (k : ℝ)) :=
      mul_le_mul_of_nonneg_left hδ_le (by positivity)
    dsimp only [η]
    linarith [show (2 * R) * (20 * R / Real.sqrt (k : ℝ)) = 40 * R ^ 2 / Real.sqrt (k : ℝ) by ring]
  have hη_100 : η ≤ 1 / 100 := by
    have h1 : 40 * R ^ 2 / Real.sqrt (k : ℝ) ≤ 40 * (1 / 4 : ℝ) ^ 2 / 300 :=
      div_le_div₀ (by positivity) (by nlinarith) (by norm_num) hsk_ge
    linarith [show (40 : ℝ) * (1 / 4 : ℝ) ^ 2 / 300 = 1 / 120 by norm_num]
  obtain ⟨hQ'_bd, hfrust_le⟩ := delete_frustum_bound hU hP_bd hR0 hP_rad hujU hulU hjl_ne hη_100
  obtain ⟨hu_new_n, hu_new_notU, hshave_ge⟩ := ice_cream_shave hU hP_bd hvP hv_gt1 (hP_17 v hvP)
  let u_new : E := ‖v‖⁻¹ • v
  let U'' : Finset E := insert u_new (U.erase u_j)
  have hU''_unit : ∀ u ∈ U'', ‖u‖ = 1 := fun u hu => by
    rcases Finset.mem_insert.mp hu with rfl | hu'
    · exact hu_new_n
    · exact hU u (Finset.mem_of_mem_erase hu')
  have hU''_card : U''.card = U.card := by
    have hnot : u_new ∉ U.erase u_j := fun h => hu_new_notU (Finset.mem_of_mem_erase h)
    rw [Finset.card_insert_of_notMem hnot, Finset.card_erase_of_mem hujU]
    have : 1 ≤ U.card := Finset.card_pos.mpr ⟨u_j, hujU⟩
    omega
  let Q' : Set E := {x : E | ∀ u ∈ U.erase u_j, ⟪u, x⟫ ≤ 1}
  let Q'' : Set E := {x : E | ∀ u ∈ U'', ⟪u, x⟫ ≤ 1}
  let S_sh : Set E := {x : E | x ∈ P ∧ 1 < ⟪u_new, x⟫}
  have hQ''_sub_Q' : Q'' ⊆ Q' := fun x hx u hu => hx u (Finset.mem_insert_of_mem hu)
  have hQ''_bd : Bornology.IsBounded Q'' := hQ'_bd.subset hQ''_sub_Q'
  have hvol_PQ'' : volume.real P ≤ volume.real Q'' :=
    optimal_circumscribed_volume_le hU hP_bd hopt hU''_unit hQ''_bd hU''_card
  have hQ''_cov : Q'' ⊆ (P \ S_sh) ∪ (Q' \ P) := by
    intro x hx
    by_cases hxP : x ∈ P
    · refine Or.inl ⟨hxP, fun hS => ?_⟩
      have hle : ⟪u_new, x⟫ ≤ 1 := hx u_new (Finset.mem_insert_self _ _)
      linarith [hS.2]
    · exact Or.inr ⟨hQ''_sub_Q' hx, hxP⟩
  have hP_ne_top : volume P ≠ ⊤ := (volume_pos_and_ne_top hP_poly).2
  have hQ'_ne_top : volume Q' ≠ ⊤ :=
    (Metric.isBounded_iff_subset_closedBall (0 : E) |>.mp hQ'_bd).choose_spec |> fun hsub =>
      (lt_of_le_of_lt (measure_mono hsub) (isCompact_closedBall (0 : E) _ |>.measure_lt_top (μ := volume))).ne
  have hS_meas : MeasurableSet S_sh := by
    show MeasurableSet (P ∩ {x : E | (1 : ℝ) < ⟪u_new, x⟫})
    exact (polyhedron_isClosed hP_poly).measurableSet.inter
      (isOpen_lt continuous_const (continuous_const.inner continuous_id)).measurableSet
  have hvol_Q''_le : volume.real Q'' ≤ volume.real P - volume.real S_sh + volume.real (Q' \ P) := by
    have h1 : volume Q'' ≤ volume (P \ S_sh) + volume (Q' \ P) :=
      (measure_mono hQ''_cov).trans (measure_union_le _ _)
    have hne1 : volume (P \ S_sh) ≠ ⊤ := (lt_of_le_of_lt (measure_mono sdiff_subset) hP_ne_top.lt_top).ne
    have hne2 : volume (Q' \ P) ≠ ⊤ := (lt_of_le_of_lt (measure_mono sdiff_subset) hQ'_ne_top.lt_top).ne
    have h2 : volume.real Q'' ≤ volume.real (P \ S_sh) + volume.real (Q' \ P) := by
      simp only [Measure.real]
      rw [← ENNReal.toReal_add hne1 hne2]
      exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hne1, hne2⟩) h1
    have hdiff : volume.real (P \ S_sh) = volume.real P - volume.real S_sh := by
      have hS_sub : S_sh ⊆ P := fun _ hx => hx.1
      have hS_ne_top : volume S_sh ≠ ⊤ := (lt_of_le_of_lt (measure_mono hS_sub) hP_ne_top.lt_top).ne
      simp only [Measure.real]
      rw [measure_sdiff hS_sub hS_meas.nullMeasurableSet hS_ne_top,
        ENNReal.toReal_sub_of_le (measure_mono hS_sub) hP_ne_top]
    linarith
  have hgain_lt_loss : volume.real (Q' \ P) < volume.real S_sh := by
    have hR4_eq : (‖v‖ ^ 2 - 1) ^ 2 = R ^ 4 := by rw [← hR2]; ring
    have hloss : (1 / 20 : ℝ) * R ^ 4 ≤ volume.real S_sh := by rw [← hR4_eq]; exact hshave_ge
    have hgain : volume.real (Q' \ P) ≤ 3 * (40 * R ^ 2 / Real.sqrt (k : ℝ)) * (54 * Real.pi * R ^ 2 / (k : ℝ)) :=
      hfrust_le.trans (mul_le_mul (mul_le_mul_of_nonneg_left hη_le_R2 (by norm_num)) huj_area
        (div_nonneg ENNReal.toReal_nonneg (NNReal.coe_nonneg _)) (by positivity))
    have hpi4 : Real.pi < 4 := Real.pi_lt_four
    have hk_r : (100000 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge
    have hden_ge : (30000000 : ℝ) ≤ Real.sqrt (k : ℝ) * (k : ℝ) := by nlinarith
    have hbound : 3 * (40 * R ^ 2 / Real.sqrt (k : ℝ)) * (54 * Real.pi * R ^ 2 / (k : ℝ)) < (1 / 20 : ℝ) * R ^ 4 := by
      have hrew : 3 * (40 * R ^ 2 / Real.sqrt (k : ℝ)) * (54 * Real.pi * R ^ 2 / (k : ℝ)) =
          (6480 * Real.pi / (Real.sqrt (k : ℝ) * (k : ℝ))) * R ^ 4 := by ring
      rw [hrew]
      have hcoef : 6480 * Real.pi / (Real.sqrt (k : ℝ) * (k : ℝ)) < 1 / 20 := by
        rw [div_lt_iff₀ (by positivity)]
        nlinarith
      exact mul_lt_mul_of_pos_right hcoef (pow_pos hR0 4)
    linarith
  linarith

/-- Universal edge bound for optimal circumscribed polyhedra. -/
lemma circumscribed_edge_bound :
    ∃ B : ℕ, ∀ (U : Finset E), (∀ u ∈ U, ‖u‖ = 1) →
      Bornology.IsBounded {x : E | ∀ u ∈ U, ⟪u, x⟫ ≤ 1} →
      OMA.S_mo_421549.optimal {x : E | ∀ u ∈ U, ⟪u, x⟫ ≤ 1} →
      ∀ F ∈ OMA.S_mo_421549.faces {x : E | ∀ u ∈ U, ⟪u, x⟫ ≤ 1} 2,
        {e | e ∈ OMA.S_mo_421549.faces {x : E | ∀ u ∈ U, ⟪u, x⟫ ≤ 1} 1 ∧ e ⊆ F}.ncard ≤ B := by
  classical
  obtain ⟨N₀, hN₀_ge4, hnet⟩ := exists_sphere_net_bound
  refine ⟨max N₀ 100000, fun U hU hP_bd hopt F hF => ?_⟩
  let P : Set E := {x : E | ∀ u ∈ U, ⟪u, x⟫ ≤ 1}
  obtain ⟨hP_poly, _, hfaces_eq, hncard, _⟩ := polyhedron_of_unit_normals U hU hP_bd
  -- Small n < N₀: edge count ≤ number of other facets ≤ U.card ≤ N₀ ≤ B
  by_cases hsmall : U.card < N₀
  · have h1 := edge_ncard_le_neighbors hP_poly hF
    have h2 : {G | G ∈ OMA.S_mo_421549.faces P 2 ∧ G ≠ F ∧ (F ∩ G).Nonempty}.ncard ≤
        (OMA.S_mo_421549.faces P 2).ncard :=
      Set.ncard_le_ncard (fun G hG => hG.1) (faces_finite hP_poly 2)
    have h3 : (OMA.S_mo_421549.faces P 2).ncard = U.card := hncard
    exact h1.trans (h2.trans (by omega))
  push Not at hsmall
  -- Large n ≥ N₀: every x ∈ P has ‖x‖^2 ≤ 17/16
  have hP_17 : ∀ x ∈ P, ‖x‖ ^ 2 ≤ 17 / 16 := hnet U hU hP_bd hopt hsmall
  -- Identify F = Fu u₁ and relate edges to neighbor set N
  have hF_im := hfaces_eq ▸ hF
  rcases hF_im with ⟨u₁, hu₁, rfl⟩
  let Fu : E → Set E := fun u => {x : E | x ∈ P ∧ ⟪u, x⟫ = 1}
  let N : Finset E := (U.erase u₁).filter (fun u => (Fu u₁ ∩ Fu u).Nonempty)
  have hedge_le_N : {e | e ∈ OMA.S_mo_421549.faces P 1 ∧ e ⊆ Fu u₁}.ncard ≤ N.card := by
    have h1 := edge_ncard_le_neighbors hP_poly hF
    have hsub : {G | G ∈ OMA.S_mo_421549.faces P 2 ∧ G ≠ Fu u₁ ∧ (Fu u₁ ∩ G).Nonempty} ⊆
        Fu '' (N : Set E) := by
      intro G ⟨hG, hGne, hne_int⟩
      rcases (hfaces_eq ▸ hG) with ⟨u, huU, rfl⟩
      have hu_ne : u ≠ u₁ := fun h => hGne (congrArg Fu h)
      exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hu_ne, huU⟩, hne_int⟩, rfl⟩
    have h2 : {G | G ∈ OMA.S_mo_421549.faces P 2 ∧ G ≠ Fu u₁ ∧ (Fu u₁ ∩ G).Nonempty}.ncard ≤
        (Fu '' (N : Set E)).ncard := Set.ncard_le_ncard hsub (N.finite_toSet.image Fu)
    exact h1.trans (h2.trans ((Set.ncard_image_le N.finite_toSet).trans (by rw [Set.ncard_coe_finset])))
  suffices hN_le : N.card ≤ 100000 from hedge_le_N.trans (hN_le.trans (le_max_right _ _))
  by_contra hbig; push Not at hbig
  set k : ℕ := N.card
  have hk_ge : 100000 ≤ k := by omega
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  -- Pick maximum-norm point v ∈ P; show 1 < ‖v‖ and R = √(‖v‖^2 - 1) ∈ (0, 1/4]
  have hP_comp : IsCompact P := polyhedron_isCompact hP_poly
  have hP_ne : P.Nonempty := ⟨0, fun u _ => by simp⟩
  obtain ⟨v, hvP, hvmax⟩ := hP_comp.exists_isMaxOn hP_ne continuous_norm.continuousOn
  have hv_gt1 : 1 < ‖v‖ := by
    have hF_dim : Module.finrank ℝ (affineSpan ℝ (Fu u₁)).direction = 2 := hF.2.1
    have hex_p : ∃ p ∈ Fu u₁, p ≠ u₁ := by
      by_contra hall; push Not at hall
      have hbot : (affineSpan ℝ (Fu u₁)).direction = ⊥ := by
        rw [direction_affineSpan, vectorSpan_def, Submodule.span_eq_bot]
        rintro z ⟨x, hx, y, hy, rfl⟩; dsimp only; rw [hall x hx, hall y hy, vsub_self]
      rw [hbot, finrank_bot] at hF_dim; omega
    obtain ⟨p, hp, hpne⟩ := hex_p
    have hp_gt1 : 1 < ‖p‖ := by
      have hsq : ‖p‖ ^ 2 = 1 + ‖p - u₁‖ ^ 2 := by
        have := norm_sub_sq_real p u₁; rw [real_inner_comm, hp.2, hU u₁ hu₁] at this; linarith
      have hpos : 0 < ‖p - u₁‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hpne))
      nlinarith [norm_nonneg p]
    exact lt_of_lt_of_le hp_gt1 (hvmax hp.1)
  set R : ℝ := Real.sqrt (‖v‖ ^ 2 - 1)
  have hR2 : R ^ 2 = ‖v‖ ^ 2 - 1 := Real.sq_sqrt (by nlinarith)
  have hR0 : 0 < R := Real.sqrt_pos.mpr (by nlinarith)
  have hR_le : R ≤ 1 / 4 := by
    have : R ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by linarith [hP_17 v hvP]
    nlinarith
  have hP_rad : ∀ x ∈ P, ‖x‖ ^ 2 ≤ 1 + R ^ 2 := fun x hx => by
    have hle : ‖x‖ ≤ ‖v‖ := hvmax hx
    nlinarith [norm_nonneg x]
  -- Cylinder sum bound + Markov pruning + 2D disk packing
  obtain ⟨hN_dist, hsum_area⟩ := neighbor_cylinder_sum_area hU hP_bd hR0 hR_le hP_rad hu₁
    (Finset.filter_subset _ _) (fun u hu => (Finset.mem_filter.mp hu).2)
  let N' : Finset E := N.filter (fun u => (μH[(2 : ℝ)] (Fu u)).toReal / (c2 : ℝ) ≤ 54 * Real.pi * R ^ 2 / (k : ℝ))
  have hN'_card : k ≤ 2 * N'.card := by
    by_contra hlt; push Not at hlt
    let Nbad : Finset E := N.filter (fun u => ¬((μH[(2 : ℝ)] (Fu u)).toReal / (c2 : ℝ) ≤ 54 * Real.pi * R ^ 2 / (k : ℝ)))
    have hsplit : N'.card + Nbad.card = k := by
      have hdisj : Disjoint N' Nbad := Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
      have hunion : N' ∪ Nbad = N := by
        ext u; simp only [N', Nbad, Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro h
          by_cases hp : (μH[(2 : ℝ)] (Fu u)).toReal / (c2 : ℝ) ≤ 54 * Real.pi * R ^ 2 / (k : ℝ)
          · exact Or.inl ⟨h, hp⟩
          · exact Or.inr ⟨h, hp⟩
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    have hbad_gt : (k : ℝ) / 2 < (Nbad.card : ℝ) := by
      have : k < 2 * Nbad.card := by omega
      have h' : (k : ℝ) < 2 * (Nbad.card : ℝ) := by exact_mod_cast this
      linarith
    have hsum_bad : (Nbad.card : ℝ) * (54 * Real.pi * R ^ 2 / (k : ℝ)) <
        ∑ u ∈ Nbad, (μH[(2 : ℝ)] (Fu u)).toReal / (c2 : ℝ) := by
      have hbad_ne : Nbad.Nonempty := Finset.card_pos.mp (by omega)
      have hlt_s := Finset.sum_lt_sum_of_nonempty hbad_ne fun u hu =>
        lt_of_not_ge (Finset.mem_filter.mp hu).2
      simpa [Finset.sum_const, nsmul_eq_mul] using hlt_s
    have hsub_le : ∑ u ∈ Nbad, (μH[(2 : ℝ)] (Fu u)).toReal / (c2 : ℝ) ≤
        ∑ u ∈ N, (μH[(2 : ℝ)] (Fu u)).toReal / (c2 : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ =>
        div_nonneg ENNReal.toReal_nonneg (NNReal.coe_nonneg _)
    have hprod : 27 * Real.pi * R ^ 2 < (Nbad.card : ℝ) * (54 * Real.pi * R ^ 2 / (k : ℝ)) := by
      have hpiR : 0 < 54 * Real.pi * R ^ 2 / (k : ℝ) := by positivity
      have h1 : (k : ℝ) / 2 * (54 * Real.pi * R ^ 2 / (k : ℝ)) = 27 * Real.pi * R ^ 2 := by
        field_simp [hk_pos.ne']; ring
      nlinarith
    linarith
  have hN'_prop : ∀ u ∈ N', ‖u‖ = 1 ∧ ‖u - u₁‖ ≤ 2 * R := fun u hu =>
    let huN := (Finset.mem_filter.mp hu).1
    ⟨hU u ((Finset.mem_erase.mp (Finset.mem_filter.mp huN).1).2), hN_dist u huN⟩
  obtain ⟨u_j, huj', u_l, hul', hjl_ne, hδ_le⟩ :=
    two_dim_disk_packing (hU u₁ hu₁) hR0 hR_le (by omega) hN'_card hN'_prop
  have hujU : u_j ∈ U := (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_filter.mp huj').1).1).2
  have hulU : u_l ∈ U := (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hul').1).1).2
  have huj_area : (μH[(2 : ℝ)] (Fu u_j)).toReal / (c2 : ℝ) ≤ 54 * Real.pi * R ^ 2 / (k : ℝ) :=
    (Finset.mem_filter.mp huj').2
  exact circumscribed_swap_contradiction hU hP_bd hopt hvP hv_gt1 hP_17 hR0 hR_le hR2 hP_rad
    hk_ge hujU hulU hjl_ne hδ_le huj_area

end MO421549

theorem OMA.solution : type_of% @OMA.S_mo_421549.main := by
  obtain ⟨B, hB⟩ := MO421549.circumscribed_edge_bound
  refine ⟨B, fun P hopt F hF => ?_⟩
  obtain ⟨a, r, U, hr, hU, heq, hbd⟩ := MO421549.optimal_exists_circumscribed hopt
  have hopt_Q : OMA.S_mo_421549.optimal {x : MO421549.E | ∀ u ∈ U, ⟪u, x⟫ ≤ 1} := by
    rw [← heq]
    exact MO421549.optimal_vadd a (MO421549.optimal_smul hr hopt)
  have hF_Q : a +ᵥ (r • F) ∈ OMA.S_mo_421549.faces {x : MO421549.E | ∀ u ∈ U, ⟪u, x⟫ ≤ 1} 2 := by
    rw [← heq, MO421549.faces_vadd, MO421549.faces_smul hr]
    exact ⟨r • F, ⟨F, hF, rfl⟩, rfl⟩
  have h1 := hB U hU hbd hopt_Q (a +ᵥ (r • F)) hF_Q
  rw [← heq, MO421549.edge_ncard_vadd, MO421549.edge_ncard_smul hr] at h1
  exact h1
