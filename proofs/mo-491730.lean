import OMAStatements.S_mo_491730
import Mathlib

open scoped Manifold Topology
open MeasureTheory Set Filter

namespace OMA_mo_491730

open OMA.S_mo_491730

abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-- Conformal factor `f(s) = 1 + 9 / (1 + 5 s^2) + 2500 * (1 - s)^2 / (1 + s^2)`. -/
noncomputable def fConf (s : ℝ) : ℝ :=
  1 + 9 / (1 + 5 * s ^ 2) + 2500 * (1 - s) ^ 2 / (1 + s ^ 2)

noncomputable def fConf' (s : ℝ) : ℝ :=
  -90 * s / (1 + 5 * s ^ 2) ^ 2 +
    (-5000 * (1 - s) * (1 + s ^ 2) - 5000 * (1 - s) ^ 2 * s) / (1 + s ^ 2) ^ 2

noncomputable def fConf'' (s : ℝ) : ℝ :=
  (-90 * (1 + 5 * s ^ 2) ^ 2 - (-90 * s) * (20 * s * (1 + 5 * s ^ 2))) / (1 + 5 * s ^ 2) ^ 4 +
    (((5000 * (1 + s ^ 2) - 5000 * (1 - s) * (2 * s)) -
      (-10000 * (1 - s) * s + 5000 * (1 - s) ^ 2)) * (1 + s ^ 2) ^ 2 -
      (-5000 * (1 - s) * (1 + s ^ 2) - 5000 * (1 - s) ^ 2 * s) * (4 * s * (1 + s ^ 2))) /
      (1 + s ^ 2) ^ 4

lemma fConf_one : fConf 1 = 5 / 2 := by
  simp [fConf]
  norm_num

lemma fConf'_one : fConf' 1 = -5 / 2 := by
  simp [fConf']
  norm_num

lemma fConf''_one : fConf'' 1 = 35 / 6 + 2500 := by
  simp [fConf'']
  norm_num

lemma fConf_ge_one (s : ℝ) : 1 ≤ fConf s := by
  unfold fConf
  have h1 : 0 ≤ 9 / (1 + 5 * s ^ 2) := by positivity
  have h2 : 0 ≤ 2500 * (1 - s) ^ 2 / (1 + s ^ 2) := by positivity
  linarith

lemma fConf_pos (s : ℝ) : 0 < fConf s :=
  lt_of_lt_of_le zero_lt_one (fConf_ge_one s)

lemma contDiff_fConf : ContDiff ℝ ⊤ fConf := by
  unfold fConf
  refine ((contDiff_const.add (contDiff_const.div (contDiff_const.add
    (contDiff_const.mul (contDiff_id.pow 2))) (fun s => by positivity))).add
    (((contDiff_const.mul ((contDiff_const.sub contDiff_id).pow 2))).div
      (contDiff_const.add (contDiff_id.pow 2)) (fun s => by positivity)))

lemma contDiff_fConf' : ContDiff ℝ ⊤ fConf' := by
  unfold fConf'
  have h1 : ContDiff ℝ ⊤ (fun s : ℝ => -90 * s / (1 + 5 * s ^ 2) ^ 2) :=
    (contDiff_const.mul contDiff_id).div
      ((contDiff_const.add (contDiff_const.mul (contDiff_id.pow 2))).pow 2)
      (fun s => by positivity)
  have h2 : ContDiff ℝ ⊤ (fun s : ℝ =>
      (-5000 * (1 - s) * (1 + s ^ 2) - 5000 * (1 - s) ^ 2 * s) / (1 + s ^ 2) ^ 2) :=
    ((((contDiff_const.mul (contDiff_const.sub contDiff_id)).mul
      (contDiff_const.add (contDiff_id.pow 2))).sub
      ((contDiff_const.mul ((contDiff_const.sub contDiff_id).pow 2)).mul contDiff_id))).div
      ((contDiff_const.add (contDiff_id.pow 2)).pow 2) (fun s => by positivity)
  exact h1.add h2

lemma continuous_fConf'' : Continuous fConf'' := by
  unfold fConf''
  fun_prop (disch := intro s; positivity)

lemma hasDerivAt_fConf (s : ℝ) : HasDerivAt fConf (fConf' s) s := by
  unfold fConf fConf'
  have h1 : HasDerivAt (fun x : ℝ => 9 / (1 + 5 * x ^ 2))
      (-90 * s / (1 + 5 * s ^ 2) ^ 2) s := by
    have hd : HasDerivAt (fun x : ℝ => 1 + 5 * x ^ 2) (10 * s) s :=
      (((hasDerivAt_pow 2 s).const_mul 5).const_add (1 : ℝ)).congr_deriv (by ring)
    exact ((hasDerivAt_const s (9 : ℝ)).div hd (by positivity)).congr_deriv (by ring)
  have h2 : HasDerivAt (fun x : ℝ => 2500 * (1 - x) ^ 2 / (1 + x ^ 2))
      ((-5000 * (1 - s) * (1 + s ^ 2) - 5000 * (1 - s) ^ 2 * s) / (1 + s ^ 2) ^ 2) s := by
    have hsub : HasDerivAt (fun x : ℝ => 1 - x) (-1) s :=
      ((hasDerivAt_id' s).const_sub (1 : ℝ)).congr_deriv (by ring)
    have hnum : HasDerivAt (fun x : ℝ => 2500 * (1 - x) ^ 2) (-5000 * (1 - s)) s :=
      ((hsub.pow 2).const_mul 2500).congr_deriv (by ring)
    have hden : HasDerivAt (fun x : ℝ => 1 + x ^ 2) (2 * s) s :=
      ((hasDerivAt_pow 2 s).const_add (1 : ℝ)).congr_deriv (by ring)
    exact (hnum.div hden (by positivity)).congr_deriv (by ring)
  exact ((h1.const_add (1 : ℝ)).add h2).congr_deriv (by ring)

lemma hasDerivAt_fConf' (s : ℝ) : HasDerivAt fConf' (fConf'' s) s := by
  unfold fConf' fConf''
  have h1 : HasDerivAt (fun x : ℝ => -90 * x / (1 + 5 * x ^ 2) ^ 2)
      ((-90 * (1 + 5 * s ^ 2) ^ 2 - (-90 * s) * (20 * s * (1 + 5 * s ^ 2))) /
        (1 + 5 * s ^ 2) ^ 4) s := by
    have hnum : HasDerivAt (fun x : ℝ => -90 * x) (-90) s :=
      ((hasDerivAt_id' s).const_mul (-90)).congr_deriv (by ring)
    have hbase : HasDerivAt (fun x : ℝ => 1 + 5 * x ^ 2) (10 * s) s :=
      (((hasDerivAt_pow 2 s).const_mul 5).const_add (1 : ℝ)).congr_deriv (by ring)
    have hden : HasDerivAt (fun x : ℝ => (1 + 5 * x ^ 2) ^ 2) (20 * s * (1 + 5 * s ^ 2)) s :=
      (hbase.pow 2).congr_deriv (by ring)
    exact (hnum.div hden (by positivity)).congr_deriv (by ring)
  have h2 : HasDerivAt (fun x : ℝ =>
        (-5000 * (1 - x) * (1 + x ^ 2) - 5000 * (1 - x) ^ 2 * x) / (1 + x ^ 2) ^ 2)
      ((((5000 * (1 + s ^ 2) - 5000 * (1 - s) * (2 * s)) -
        (-10000 * (1 - s) * s + 5000 * (1 - s) ^ 2)) * (1 + s ^ 2) ^ 2 -
        (-5000 * (1 - s) * (1 + s ^ 2) - 5000 * (1 - s) ^ 2 * s) * (4 * s * (1 + s ^ 2))) /
        (1 + s ^ 2) ^ 4) s := by
    have hsub : HasDerivAt (fun x : ℝ => 1 - x) (-1) s :=
      ((hasDerivAt_id' s).const_sub (1 : ℝ)).congr_deriv (by ring)
    have hq : HasDerivAt (fun x : ℝ => 1 + x ^ 2) (2 * s) s :=
      ((hasDerivAt_pow 2 s).const_add (1 : ℝ)).congr_deriv (by ring)
    have hA : HasDerivAt (fun x : ℝ => -5000 * (1 - x) * (1 + x ^ 2))
        (5000 * (1 + s ^ 2) - 5000 * (1 - s) * (2 * s)) s :=
      ((hsub.const_mul (-5000)).mul hq).congr_deriv (by ring)
    have hB : HasDerivAt (fun x : ℝ => 5000 * (1 - x) ^ 2 * x)
        (-10000 * (1 - s) * s + 5000 * (1 - s) ^ 2) s :=
      (((hsub.pow 2).const_mul 5000).mul (hasDerivAt_id' s)).congr_deriv
        (by simp only [Pi.pow_apply]; ring)
    have hden : HasDerivAt (fun x : ℝ => (1 + x ^ 2) ^ 2) (4 * s * (1 + s ^ 2)) s :=
      (hq.pow 2).congr_deriv (by ring)
    exact ((hA.sub hB).div hden (by positivity)).congr_deriv
      (by simp only [Pi.sub_apply]; ring)
  exact h1.add h2

noncomputable def gMetricFun (x : E2) :
    TangentSpace 𝓘(ℝ, E2) x →ₗ[ℝ] TangentSpace 𝓘(ℝ, E2) x →ₗ[ℝ] ℝ where
  toFun u :=
    { toFun := fun v => fConf (‖x‖ ^ 2) * @inner ℝ E2 _ u v
      map_add' := fun v₁ v₂ => by
        let u' : E2 := u
        let v₁' : E2 := v₁
        let v₂' : E2 := v₂
        change fConf (‖x‖ ^ 2) * inner ℝ u' (v₁' + v₂') =
          fConf (‖x‖ ^ 2) * inner ℝ u' v₁' + fConf (‖x‖ ^ 2) * inner ℝ u' v₂'
        rw [inner_add_right, mul_add]
      map_smul' := fun c v => by
        let u' : E2 := u
        let v' : E2 := v
        change fConf (‖x‖ ^ 2) * inner ℝ u' (c • v') = c * (fConf (‖x‖ ^ 2) * inner ℝ u' v')
        rw [inner_smul_right]
        ring }
  map_add' u₁ u₂ := by
    ext v
    let u₁' : E2 := u₁
    let u₂' : E2 := u₂
    let v' : E2 := v
    change fConf (‖x‖ ^ 2) * inner ℝ (u₁' + u₂') v' =
      fConf (‖x‖ ^ 2) * inner ℝ u₁' v' + fConf (‖x‖ ^ 2) * inner ℝ u₂' v'
    rw [inner_add_left, mul_add]
  map_smul' c u := by
    ext v
    let u' : E2 := u
    let v' : E2 := v
    change fConf (‖x‖ ^ 2) * inner ℝ (c • u') v' = c * (fConf (‖x‖ ^ 2) * inner ℝ u' v')
    rw [inner_smul_left]
    simp only [starRingEnd_apply, star_trivial]
    ring

lemma gMetric_smooth :
    ContMDiff (𝓘(ℝ, E2).prod 𝓘(ℝ, E2)) 𝓘(ℝ, ℝ) ⊤
      (fun p : TangentBundle 𝓘(ℝ, E2) E2 => gMetricFun p.proj p.2 p.2) := by
  let f1 : TangentBundle 𝓘(ℝ, E2) E2 → E2 := fun p => p.proj
  let f2 : TangentBundle 𝓘(ℝ, E2) E2 → E2 := fun p => p.2
  have hp1 : ContMDiff (𝓘(ℝ, E2).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ⊤ f1 := by
    rw [contMDiff_iff]
    refine ⟨FiberBundle.continuous_proj E2 (TangentSpace 𝓘(ℝ, E2)), fun p y => ?_⟩
    have hsimp : (↑(extChartAt 𝓘(ℝ, E2) y) ∘ f1 ∘
        ↑(extChartAt (𝓘(ℝ, E2).prod 𝓘(ℝ, E2)) p).symm) = Prod.fst := by
      funext z
      simp [f1, extChartAt, OpenPartialHomeomorph.extend, chartAt_self_eq,
        tangentBundle_model_space_chartAt, PartialEquiv.trans_refl]
      rfl
    rw [hsimp]
    exact contDiff_fst.contDiffOn
  have hp2 : ContMDiff (𝓘(ℝ, E2).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ⊤ f2 :=
    @contMDiff_snd_tangentBundle_modelSpace ℝ _ ⊤ E2 _ _ E2 _ 𝓘(ℝ, E2)
  have hf1 : ContDiff ℝ ⊤ (fun x : E2 => fConf (inner ℝ x x)) :=
    contDiff_fConf.comp (contDiff_id.inner ℝ contDiff_id)
  have hf2 : ContDiff ℝ ⊤ (fun v : E2 => inner ℝ v v) :=
    contDiff_id.inner ℝ contDiff_id
  have hprod : ContMDiff (𝓘(ℝ, E2).prod 𝓘(ℝ, E2)) 𝓘(ℝ, ℝ) ⊤
      (fun p : TangentBundle 𝓘(ℝ, E2) E2 =>
        fConf (inner ℝ (f1 p) (f1 p)) * inner ℝ (f2 p) (f2 p)) :=
    (hf1.contMDiff.comp hp1).mul (hf2.contMDiff.comp hp2)
  have heq : (fun p : TangentBundle 𝓘(ℝ, E2) E2 => gMetricFun p.proj p.2 p.2) =
      (fun p : TangentBundle 𝓘(ℝ, E2) E2 =>
        fConf (inner ℝ (f1 p) (f1 p)) * inner ℝ (f2 p) (f2 p)) := by
    ext p
    dsimp [gMetricFun, f1, f2]
    rw [real_inner_self_eq_norm_sq]
  rw [heq]
  exact hprod

noncomputable def gMetric : RiemannianMetric E2 E2 where
  g := gMetricFun
  symm x u v := by
    let u' : E2 := u
    let v' : E2 := v
    change fConf (‖x‖ ^ 2) * inner ℝ u' v' = fConf (‖x‖ ^ 2) * inner ℝ v' u'
    rw [real_inner_comm]
  pos x v hv := by
    let v' : E2 := v
    change 0 < fConf (‖x‖ ^ 2) * inner ℝ v' v'
    have h1 : 0 < fConf (‖x‖ ^ 2) := fConf_pos _
    have h2 : 0 < inner ℝ v' v' := real_inner_self_pos.mpr hv
    exact mul_pos h1 h2
  smooth := gMetric_smooth

lemma curveVelocityWithin_eq_derivWithin (γ : ℝ → E2) (s : Set ℝ) (t : ℝ) :
    (curveVelocityWithin (E := E2) γ s t : E2) = derivWithin γ s t := by
  unfold curveVelocityWithin derivWithin
  rw [mfderivWithin_eq_fderivWithin]
  rfl

lemma norm_le_curveLength {γ : ℝ → E2}
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E2) ⊤ γ (Set.Icc 0 1)) :
    ‖γ 1 - γ 0‖ ≤ curveLength E2 E2 gMetric γ 0 1 := by
  have hcd : ContDiffOn ℝ ⊤ γ (Set.Icc 0 1) := contMDiffOn_iff_contDiffOn.mp hγ
  have hderiv : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt γ (derivWithin γ (Set.Icc 0 1) t) t := by
    intro t ht
    have hdiff := (hcd.differentiableOn (by simp)) t (Ioo_subset_Icc_self ht)
    exact (hdiff.hasDerivWithinAt.hasDerivAt (Icc_mem_nhds ht.1 ht.2))
  have hcont_dv : ContinuousOn (derivWithin γ (Set.Icc 0 1)) (Set.Icc 0 1) := by
    have hf : ContDiffOn ℝ 1 (fderivWithin ℝ γ (Set.Icc 0 1)) (Set.Icc 0 1) :=
      hcd.fderivWithin (uniqueDiffOn_Icc (by norm_num)) (by simp)
    exact hf.continuousOn.clm_apply continuousOn_const
  have hint_dv : IntervalIntegrable (derivWithin γ (Set.Icc 0 1)) volume 0 1 :=
    hcont_dv.intervalIntegrable_of_Icc (by norm_num)
  have hsub : ∫ t in (0 : ℝ)..1, derivWithin γ (Set.Icc 0 1) t = γ 1 - γ 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num) hcd.continuousOn hderiv hint_dv
  rw [← hsub]
  have hint_norm : IntervalIntegrable (fun t => ‖derivWithin γ (Set.Icc 0 1) t‖) volume 0 1 :=
    hint_dv.norm
  have hcont_len : ContinuousOn (fun t => Real.sqrt (fConf (‖γ t‖ ^ 2) *
      inner ℝ (derivWithin γ (Set.Icc 0 1) t) (derivWithin γ (Set.Icc 0 1) t))) (Set.Icc 0 1) := by
    refine Real.continuous_sqrt.comp_continuousOn ?_
    refine (contDiff_fConf.continuous.comp_continuousOn ((hcd.continuousOn.norm).pow 2)).mul ?_
    exact hcont_dv.inner hcont_dv
  have hint_len : IntervalIntegrable (fun t => Real.sqrt (fConf (‖γ t‖ ^ 2) *
      inner ℝ (derivWithin γ (Set.Icc 0 1) t) (derivWithin γ (Set.Icc 0 1) t))) volume 0 1 :=
    hcont_len.intervalIntegrable_of_Icc (by norm_num)
  calc ‖∫ t in (0 : ℝ)..1, derivWithin γ (Set.Icc 0 1) t‖
      ≤ ∫ t in (0 : ℝ)..1, ‖derivWithin γ (Set.Icc 0 1) t‖ :=
        intervalIntegral.norm_integral_le_integral_norm (by norm_num)
    _ ≤ ∫ t in (0 : ℝ)..1, Real.sqrt (fConf (‖γ t‖ ^ 2) *
          inner ℝ (derivWithin γ (Set.Icc 0 1) t) (derivWithin γ (Set.Icc 0 1) t)) := by
        refine intervalIntegral.integral_mono_on (by norm_num) hint_norm hint_len ?_
        intro t _
        rw [real_inner_self_eq_norm_sq]
        nth_rw 1 [← Real.sqrt_sq (norm_nonneg _)]
        exact Real.sqrt_le_sqrt (le_mul_of_one_le_left (sq_nonneg _) (fConf_ge_one _))
    _ = curveLength E2 E2 gMetric γ 0 1 := by
        unfold curveLength
        refine intervalIntegral.integral_congr ?_
        intro t _
        rw [Set.uIcc_of_le (by norm_num)]
        simp [gMetric, gMetricFun, curveVelocityWithin_eq_derivWithin]

lemma dist_le_riemannianDist (x y : E2) : ‖y - x‖ ≤ riemannianDist E2 E2 gMetric x y := by
  unfold riemannianDist
  refine le_csInf ?_ ?_
  · let γ : ℝ → E2 := fun t => (1 - t) • x + t • y
    refine ⟨curveLength E2 E2 gMetric γ 0 1, γ, ?_, by simp [γ], by simp [γ], rfl⟩
    rw [contMDiffOn_iff_contDiffOn]
    exact (((contDiff_const.sub contDiff_id).smul contDiff_const).add
      (contDiff_id.smul contDiff_const)).contDiffOn
  · rintro L ⟨γ, hγ, rfl, rfl, rfl⟩
    exact norm_le_curveLength hγ

lemma isComplete_gMetric : IsCompleteRiemannian E2 E2 gMetric := by
  intro seq hseq
  refine CompleteSpace.complete ?_
  change CauchySeq seq
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := hseq ε hε
  refine ⟨N, fun m hm n hn => ?_⟩
  have h1 : dist (seq m) (seq n) = ‖seq n - seq m‖ := by
    rw [dist_comm, dist_eq_norm]
  rw [h1]
  exact lt_of_le_of_lt (dist_le_riemannianDist (seq m) (seq n)) (hN m hm n hn)

noncomputable def e0Vec : E2 := WithLp.toLp 2 ![1, 0]
noncomputable def e1Vec : E2 := WithLp.toLp 2 ![0, 1]

/-- Point `(cos θ, sin θ)` in `E2`. -/
noncomputable def circlePt (θ : ℝ) : E2 :=
  Real.cos θ • e0Vec + Real.sin θ • e1Vec

/-- Tangent vector `(-sin θ, cos θ)` in `E2`. -/
noncomputable def circleTan (θ : ℝ) : E2 :=
  (-Real.sin θ) • e0Vec + Real.cos θ • e1Vec

noncomputable def γCircle (σ t : ℝ) : E2 := circlePt (σ * Real.pi * t)
noncomputable def γ₁ : ℝ → E2 := γCircle 1
noncomputable def γ₂ : ℝ → E2 := γCircle (-1)

lemma circlePt_apply_0 (θ : ℝ) : circlePt θ 0 = Real.cos θ := by
  simp [circlePt, e0Vec, e1Vec]

lemma circlePt_apply_1 (θ : ℝ) : circlePt θ 1 = Real.sin θ := by
  simp [circlePt, e0Vec, e1Vec]

lemma circlePt_norm_sq (θ : ℝ) : ‖circlePt θ‖ ^ 2 = 1 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [circlePt_apply_0, circlePt_apply_1, Fin.sum_univ_two, Real.cos_sq_add_sin_sq]

lemma circleTan_norm_sq (θ : ℝ) : ‖circleTan θ‖ ^ 2 = 1 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [circleTan, e0Vec, e1Vec, Fin.sum_univ_two]

lemma circlePt_inner_tan (θ : ℝ) : inner ℝ (circlePt θ) (circleTan θ) = 0 := by
  rw [PiLp.inner_apply]
  simp [circlePt, circleTan, e0Vec, e1Vec, Fin.sum_univ_two]
  ring

lemma hasDerivAt_circlePt (θ : ℝ) : HasDerivAt circlePt (circleTan θ) θ := by
  have h1 : HasDerivAt (fun x : ℝ => Real.cos x • e0Vec) ((-Real.sin θ) • e0Vec) θ :=
    (Real.hasDerivAt_cos θ).smul_const e0Vec
  have h2 : HasDerivAt (fun x : ℝ => Real.sin x • e1Vec) (Real.cos θ • e1Vec) θ :=
    (Real.hasDerivAt_sin θ).smul_const e1Vec
  exact h1.add h2

lemma hasDerivAt_circleTan (θ : ℝ) : HasDerivAt circleTan (-circlePt θ) θ := by
  have h1 : HasDerivAt (fun x : ℝ => (-Real.sin x) • e0Vec) ((-Real.cos θ) • e0Vec) θ :=
    ((Real.hasDerivAt_sin θ).neg).smul_const e0Vec
  have h2 : HasDerivAt (fun x : ℝ => Real.cos x • e1Vec) ((-Real.sin θ) • e1Vec) θ :=
    (Real.hasDerivAt_cos θ).smul_const e1Vec
  refine (h1.add h2).congr_deriv ?_
  simp only [circlePt, neg_smul, neg_add]

lemma contDiff_circlePt : ContDiff ℝ ⊤ circlePt :=
  (Real.contDiff_cos.smul contDiff_const).add (Real.contDiff_sin.smul contDiff_const)

lemma hasDerivAt_γCircle (σ t : ℝ) :
    HasDerivAt (γCircle σ) ((σ * Real.pi) • circleTan (σ * Real.pi * t)) t := by
  have hlin : HasDerivAt (fun u : ℝ => σ * Real.pi * u) (σ * Real.pi) t :=
    ((hasDerivAt_id' t).const_mul (σ * Real.pi)).congr_deriv (by ring)
  exact (hasDerivAt_circlePt (σ * Real.pi * t)).scomp t hlin

lemma hasDerivAt_γCircle_deriv (σ t : ℝ) (hσ : σ ^ 2 = 1) :
    HasDerivAt (fun u => (σ * Real.pi) • circleTan (σ * Real.pi * u))
      (-(Real.pi ^ 2) • γCircle σ t) t := by
  have hlin : HasDerivAt (fun u : ℝ => σ * Real.pi * u) (σ * Real.pi) t :=
    ((hasDerivAt_id' t).const_mul (σ * Real.pi)).congr_deriv (by ring)
  have htan : HasDerivAt (fun u => circleTan (σ * Real.pi * u))
      ((σ * Real.pi) • (-circlePt (σ * Real.pi * t))) t :=
    (hasDerivAt_circleTan (σ * Real.pi * t)).scomp t hlin
  refine (htan.const_smul (σ * Real.pi)).congr_deriv ?_
  rw [smul_smul, smul_neg, ← neg_smul]
  congr 1
  calc -((σ * Real.pi) * (σ * Real.pi)) = -(σ ^ 2 * Real.pi ^ 2) := by ring
    _ = -(Real.pi ^ 2) := by rw [hσ, one_mul]

lemma contDiff_γCircle (σ : ℝ) : ContDiff ℝ ⊤ (γCircle σ) :=
  contDiff_circlePt.comp (contDiff_const.mul contDiff_id)

lemma γCircle_endpoints : γ₁ 0 = γ₂ 0 ∧ γ₁ 1 = γ₂ 1 := by
  constructor
  · simp [γ₁, γ₂, γCircle]
  · simp [γ₁, γ₂, γCircle, circlePt]

lemma curveLength_γCircle (σ : ℝ) (hσ : σ ^ 2 = 1) :
    curveLength E2 E2 gMetric (γCircle σ) 0 1 = Real.pi * Real.sqrt (5 / 2) := by
  unfold curveLength
  have hcongr : EqOn
      (fun t => Real.sqrt (gMetric.g (γCircle σ t)
        (curveVelocityWithin (γCircle σ) (Set.uIcc 0 1) t)
        (curveVelocityWithin (γCircle σ) (Set.uIcc 0 1) t)))
      (fun _ => Real.pi * Real.sqrt (5 / 2)) (Set.uIcc 0 1) := by
    intro t ht
    have ht' : t ∈ Set.Icc (0 : ℝ) 1 := by rwa [Set.uIcc_of_le (by norm_num)] at ht
    have hvel : (curveVelocityWithin (E := E2) (γCircle σ) (Set.uIcc 0 1) t : E2) =
        (σ * Real.pi) • circleTan (σ * Real.pi * t) := by
      rw [curveVelocityWithin_eq_derivWithin, Set.uIcc_of_le (by norm_num)]
      exact ((hasDerivAt_γCircle σ t).hasDerivWithinAt).derivWithin
        ((uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 1)) t ht')
    simp only [gMetric, gMetricFun, LinearMap.coe_mk, AddHom.coe_mk, hvel]
    unfold γCircle
    rw [circlePt_norm_sq, fConf_one, real_inner_self_eq_norm_sq, norm_smul, mul_pow,
      circleTan_norm_sq, mul_one, Real.norm_eq_abs, sq_abs]
    have hsq : (σ * Real.pi) ^ 2 = Real.pi ^ 2 := by
      calc (σ * Real.pi) ^ 2 = σ ^ 2 * Real.pi ^ 2 := by ring
        _ = Real.pi ^ 2 := by rw [hσ, one_mul]
    rw [hsq, show (5 / 2 : ℝ) * Real.pi ^ 2 = Real.pi ^ 2 * (5 / 2) by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq Real.pi_pos.le]
  rw [intervalIntegral.integral_congr hcongr]
  simp

lemma hasDerivAt_s_partial {a b s₁ s₂ : ℝ} {φ : ℝ × ℝ → E2}
    (hφ : ContDiffOn ℝ ⊤ φ (Set.Icc s₁ s₂ ×ˢ Set.Icc a b))
    {s t : ℝ} (hs : s ∈ Set.Ioo s₁ s₂) (ht : t ∈ Set.Ioo a b) :
    HasDerivAt (fun x => φ (x, t))
      (fderivWithin ℝ φ (Set.Icc s₁ s₂ ×ˢ Set.Icc a b) (s, t) (1, 0)) s := by
  let R : Set (ℝ × ℝ) := Set.Icc s₁ s₂ ×ˢ Set.Icc a b
  have hmem : R ∈ 𝓝 (s, t) :=
    mem_nhds_iff.mpr ⟨Set.Ioo s₁ s₂ ×ˢ Set.Ioo a b,
      Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self,
      isOpen_Ioo.prod isOpen_Ioo, ⟨hs, ht⟩⟩
  have hpath : HasDerivAt (fun x : ℝ => (x, t)) ((1 : ℝ), (0 : ℝ)) s :=
    (hasDerivAt_id' s).prodMk (hasDerivAt_const s t)
  have hfd := ((hφ.contDiffAt hmem).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s hpath
  refine hfd.congr_deriv ?_
  rw [fderivWithin_of_mem_nhds hmem]

lemma fderivWithin_swap_interior {a b s₁ s₂ : ℝ} {φ : ℝ × ℝ → E2}
    (hφ : ContDiffOn ℝ ⊤ φ (Set.Icc s₁ s₂ ×ˢ Set.Icc a b))
    {s t : ℝ} (hs : s ∈ Set.Ioo s₁ s₂) (ht : t ∈ Set.Ioo a b) :
    fderivWithin ℝ (fun p => fderivWithin ℝ φ (Set.Icc s₁ s₂ ×ˢ Set.Icc a b) p (0, 1))
      (Set.Icc s₁ s₂ ×ˢ Set.Icc a b) (s, t) (1, 0) =
    fderivWithin ℝ (fun p => fderivWithin ℝ φ (Set.Icc s₁ s₂ ×ˢ Set.Icc a b) p (1, 0))
      (Set.Icc s₁ s₂ ×ˢ Set.Icc a b) (s, t) (0, 1) := by
  let R : Set (ℝ × ℝ) := Set.Icc s₁ s₂ ×ˢ Set.Icc a b
  have hmem : R ∈ 𝓝 (s, t) :=
    mem_nhds_iff.mpr ⟨Set.Ioo s₁ s₂ ×ˢ Set.Ioo a b,
      Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self,
      isOpen_Ioo.prod isOpen_Ioo, ⟨hs, ht⟩⟩
  have hφat : ContDiffAt ℝ ⊤ φ (s, t) := hφ.contDiffAt hmem
  have hsymm : IsSymmSndFDerivAt ℝ φ (s, t) := hφat.isSymmSndFDerivAt (by simp)
  have hU : Set.Ioo s₁ s₂ ×ˢ Set.Ioo a b ∈ 𝓝 (s, t) :=
    (isOpen_Ioo.prod isOpen_Ioo).mem_nhds ⟨hs, ht⟩
  have h1 : fderiv ℝ (fun p => fderivWithin ℝ φ R p (0, 1)) (s, t) =
      fderiv ℝ (fun p => fderiv ℝ φ p (0, 1)) (s, t) := by
    refine Filter.EventuallyEq.fderiv_eq ?_
    filter_upwards [hU] with p hp
    have hp_nhds : R ∈ 𝓝 p := mem_nhds_iff.mpr ⟨Set.Ioo s₁ s₂ ×ˢ Set.Ioo a b,
      Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self,
      isOpen_Ioo.prod isOpen_Ioo, hp⟩
    rw [fderivWithin_of_mem_nhds hp_nhds]
  have h2 : fderiv ℝ (fun p => fderivWithin ℝ φ R p (1, 0)) (s, t) =
      fderiv ℝ (fun p => fderiv ℝ φ p (1, 0)) (s, t) := by
    refine Filter.EventuallyEq.fderiv_eq ?_
    filter_upwards [hU] with p hp
    have hp_nhds : R ∈ 𝓝 p := mem_nhds_iff.mpr ⟨Set.Ioo s₁ s₂ ×ˢ Set.Ioo a b,
      Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self,
      isOpen_Ioo.prod isOpen_Ioo, hp⟩
    rw [fderivWithin_of_mem_nhds hp_nhds]
  have hclm1 : fderiv ℝ (fun p => fderiv ℝ φ p (0, 1)) (s, t) (1, 0) =
      fderiv ℝ (fderiv ℝ φ) (s, t) (1, 0) (0, 1) := by
    have hdf : DifferentiableAt ℝ (fderiv ℝ φ) (s, t) :=
      (hφat.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)
    rw [fderiv_clm_apply hdf (differentiableAt_const _)]
    simp
  have hclm2 : fderiv ℝ (fun p => fderiv ℝ φ p (1, 0)) (s, t) (0, 1) =
      fderiv ℝ (fderiv ℝ φ) (s, t) (0, 1) (1, 0) := by
    have hdf : DifferentiableAt ℝ (fderiv ℝ φ) (s, t) :=
      (hφat.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)
    rw [fderiv_clm_apply hdf (differentiableAt_const _)]
    simp
  rw [fderivWithin_of_mem_nhds hmem, fderivWithin_of_mem_nhds hmem, h1, h2, hclm1, hclm2]
  exact hsymm.eq (1, 0) (0, 1)

/-- First variation of `curveEnergy` for a smooth variation `H` on `[s₁, s₂] × [a, b]`. -/
lemma hasDerivAt_curveEnergy {a b s₁ s₂ : ℝ} (hab : a < b) (hs : s₁ < s₂)
    {H : ℝ × ℝ → E2}
    (hH : ContDiffOn ℝ ⊤ H (Set.Icc s₁ s₂ ×ˢ Set.Icc a b))
    {s₀ : ℝ} (hs₀ : s₀ ∈ Set.Ioo s₁ s₂) :
    HasDerivAt (fun s => curveEnergy E2 E2 gMetric (fun t => H (s, t)) a b)
      (∫ t in a..b,
        fConf' (‖H (s₀, t)‖ ^ 2) *
          inner ℝ (H (s₀, t)) (fderivWithin ℝ H (Set.Icc s₁ s₂ ×ˢ Set.Icc a b) (s₀, t) (1, 0)) *
          ‖fderivWithin ℝ H (Set.Icc s₁ s₂ ×ˢ Set.Icc a b) (s₀, t) (0, 1)‖ ^ 2 +
        fConf (‖H (s₀, t)‖ ^ 2) *
          inner ℝ (fderivWithin ℝ H (Set.Icc s₁ s₂ ×ˢ Set.Icc a b) (s₀, t) (0, 1))
            (fderivWithin ℝ (fun p => fderivWithin ℝ H (Set.Icc s₁ s₂ ×ˢ Set.Icc a b) p (1, 0))
              (Set.Icc s₁ s₂ ×ˢ Set.Icc a b) (s₀, t) (0, 1)))
      s₀ := by
  let R : Set (ℝ × ℝ) := Set.Icc s₁ s₂ ×ˢ Set.Icc a b
  have hRu : UniqueDiffOn ℝ R := (uniqueDiffOn_Icc hs).prod (uniqueDiffOn_Icc hab)
  let Hs : ℝ × ℝ → E2 := fun p => fderivWithin ℝ H R p (1, 0)
  let Ht : ℝ × ℝ → E2 := fun p => fderivWithin ℝ H R p (0, 1)
  let Hts : ℝ × ℝ → E2 := fun p => fderivWithin ℝ Hs R p (0, 1)
  have hHs_cd : ContDiffOn ℝ ⊤ Hs R :=
    (hH.fderivWithin hRu (m := ⊤) le_top).clm_apply contDiffOn_const
  have hHt_cd : ContDiffOn ℝ ⊤ Ht R :=
    (hH.fderivWithin hRu (m := ⊤) le_top).clm_apply contDiffOn_const
  have hHts_cd : ContDiffOn ℝ ⊤ Hts R :=
    (hHs_cd.fderivWithin hRu (m := ⊤) le_top).clm_apply contDiffOn_const
  let Fp : ℝ × ℝ → ℝ := fun p =>
    (1 / 2 : ℝ) * (fConf (inner ℝ (H p) (H p)) * inner ℝ (Ht p) (Ht p))
  let F'p : ℝ × ℝ → ℝ := fun p =>
    fConf' (inner ℝ (H p) (H p)) * inner ℝ (H p) (Hs p) *
      inner ℝ (Ht p) (Ht p) +
    fConf (inner ℝ (H p) (H p)) * inner ℝ (Ht p) (Hts p)
  have hF_cont : ContinuousOn Fp R := by
    refine continuousOn_const.mul ?_
    refine ((contDiff_fConf.continuous.comp_continuousOn
      (hH.continuousOn.inner hH.continuousOn)).mul
      (hHt_cd.continuousOn.inner hHt_cd.continuousOn))
  have hF'_cont : ContinuousOn F'p R := by
    refine ((contDiff_fConf'.continuous.comp_continuousOn
      (hH.continuousOn.inner hH.continuousOn)).mul
      (hH.continuousOn.inner hHs_cd.continuousOn)).mul
      (hHt_cd.continuousOn.inner hHt_cd.continuousOn) |>.add ?_
    exact (contDiff_fConf.continuous.comp_continuousOn
      (hH.continuousOn.inner hH.continuousOn)).mul
      (hHt_cd.continuousOn.inner hHts_cd.continuousOn)
  let δ : ℝ := min (s₀ - s₁) (s₂ - s₀) / 2
  have hδ : 0 < δ := by
    have : 0 < min (s₀ - s₁) (s₂ - s₀) := lt_min (sub_pos.mpr hs₀.1) (sub_pos.mpr hs₀.2)
    dsimp [δ]
    linarith
  have hIcc_sub : Set.Icc (s₀ - δ) (s₀ + δ) ⊆ Set.Ioo s₁ s₂ := by
    intro s hs'
    have h1 : δ ≤ (s₀ - s₁) / 2 := by dsimp [δ]; linarith [min_le_left (s₀ - s₁) (s₂ - s₀)]
    have h2 : δ ≤ (s₂ - s₀) / 2 := by dsimp [δ]; linarith [min_le_right (s₀ - s₁) (s₂ - s₀)]
    exact ⟨by linarith [hs'.1, h1, hs₀.1], by linarith [hs'.2, h2, hs₀.2]⟩
  let K : Set (ℝ × ℝ) := Set.Icc (s₀ - δ) (s₀ + δ) ×ˢ Set.Icc a b
  have hKR : K ⊆ R := Set.prod_mono (hIcc_sub.trans Set.Ioo_subset_Icc_self) Set.Subset.rfl
  have hK_cpt : IsCompact K := isCompact_Icc.prod isCompact_Icc
  obtain ⟨B, hB⟩ := hK_cpt.exists_bound_of_continuousOn (hF'_cont.mono hKR)
  have hR_nhds : ∀ s ∈ Set.Ioo (s₀ - δ) (s₀ + δ), ∀ t ∈ Set.Ioo a b, R ∈ 𝓝 (s, t) := by
    intro s hs' t ht'
    have hs'' : s ∈ Set.Ioo s₁ s₂ := hIcc_sub (Set.Ioo_subset_Icc_self hs')
    exact mem_nhds_iff.mpr ⟨Set.Ioo s₁ s₂ ×ˢ Set.Ioo a b,
      Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self,
      isOpen_Ioo.prod isOpen_Ioo, ⟨hs'', ht'⟩⟩
  have hderiv_pt : ∀ s ∈ Set.Ioo (s₀ - δ) (s₀ + δ), ∀ t ∈ Set.Ioo a b,
      HasDerivAt (fun x => Fp (x, t)) (F'p (s, t)) s := by
    intro s hs' t ht'
    have hs'' : s ∈ Set.Ioo s₁ s₂ := hIcc_sub (Set.Ioo_subset_Icc_self hs')
    have hH_s : HasDerivAt (fun x => H (x, t)) (Hs (s, t)) s :=
      hasDerivAt_s_partial hH hs'' ht'
    have hHt_s : HasDerivAt (fun x => Ht (x, t)) (Hts (s, t)) s := by
      refine (hasDerivAt_s_partial hHt_cd hs'' ht').congr_deriv ?_
      exact fderivWithin_swap_interior hH hs'' ht'
    have hnormH : HasDerivAt (fun x => inner ℝ (H (x, t)) (H (x, t)))
        (2 * inner ℝ (H (s, t)) (Hs (s, t))) s := by
      refine (hH_s.inner ℝ hH_s).congr_deriv ?_
      rw [real_inner_comm (Hs (s, t)) (H (s, t))]
      ring
    have hfconf : HasDerivAt (fun x => fConf (inner ℝ (H (x, t)) (H (x, t))))
        (fConf' (inner ℝ (H (s, t)) (H (s, t))) *
          (2 * inner ℝ (H (s, t)) (Hs (s, t)))) s :=
      (hasDerivAt_fConf _).comp s hnormH
    have hnormHt : HasDerivAt (fun x => inner ℝ (Ht (x, t)) (Ht (x, t)))
        (2 * inner ℝ (Ht (s, t)) (Hts (s, t))) s := by
      refine (hHt_s.inner ℝ hHt_s).congr_deriv ?_
      rw [real_inner_comm (Hts (s, t)) (Ht (s, t))]
      ring
    exact ((hfconf.mul hnormHt).const_mul (1 / 2 : ℝ)).congr_deriv (by dsimp [F'p]; ring)
  have hball_sub : ∀ s ∈ Metric.ball s₀ δ, s ∈ Set.Ioo (s₀ - δ) (s₀ + δ) := by
    intro s hs_ball
    rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff] at hs_ball
    exact ⟨by linarith, by linarith⟩
  have hF_meas : ∀ᶠ s in 𝓝 s₀, MeasureTheory.AEStronglyMeasurable (fun t => Fp (s, t))
      (MeasureTheory.volume.restrict (Set.uIoc a b)) := by
    refine Filter.eventually_of_mem (Metric.ball_mem_nhds s₀ hδ) fun s hs_ball => ?_
    have hs_R : s ∈ Set.Icc s₁ s₂ := Set.Ioo_subset_Icc_self (hIcc_sub (Set.Ioo_subset_Icc_self (hball_sub s hs_ball)))
    have hcont_t : ContinuousOn (fun t : ℝ => Fp (s, t)) (Set.Icc a b) :=
      hF_cont.comp (continuous_const.prodMk continuous_id).continuousOn (fun t ht => ⟨hs_R, ht⟩)
    exact (hcont_t.aestronglyMeasurable measurableSet_Icc).mono_measure
      (MeasureTheory.Measure.restrict_mono (by rw [Set.uIoc_of_le hab.le]; exact Set.Ioc_subset_Icc_self) le_rfl)
  have hs₀_R : s₀ ∈ Set.Icc s₁ s₂ := Set.Ioo_subset_Icc_self hs₀
  have hF_int : IntervalIntegrable (fun t => Fp (s₀, t)) MeasureTheory.volume a b := by
    have hcont_t : ContinuousOn (fun t : ℝ => Fp (s₀, t)) (Set.Icc a b) :=
      hF_cont.comp (continuous_const.prodMk continuous_id).continuousOn (fun t ht => ⟨hs₀_R, ht⟩)
    exact hcont_t.intervalIntegrable_of_Icc hab.le
  have hF'_meas : MeasureTheory.AEStronglyMeasurable (fun t => F'p (s₀, t))
      (MeasureTheory.volume.restrict (Set.uIoc a b)) := by
    have hcont_t : ContinuousOn (fun t : ℝ => F'p (s₀, t)) (Set.Icc a b) :=
      hF'_cont.comp (continuous_const.prodMk continuous_id).continuousOn (fun t ht => ⟨hs₀_R, ht⟩)
    exact (hcont_t.aestronglyMeasurable measurableSet_Icc).mono_measure
      (MeasureTheory.Measure.restrict_mono (by rw [Set.uIoc_of_le hab.le]; exact Set.Ioc_subset_Icc_self) le_rfl)
  have h_bound : ∀ᵐ t : ℝ ∂MeasureTheory.volume,
      t ∈ Set.uIoc a b → ∀ s ∈ Metric.ball s₀ δ, ‖F'p (s, t)‖ ≤ B := by
    refine Filter.Eventually.of_forall fun t ht s hs_ball => ?_
    rw [Set.uIoc_of_le hab.le] at ht
    exact hB (s, t) ⟨Set.Ioo_subset_Icc_self (hball_sub s hs_ball), Set.Ioc_subset_Icc_self ht⟩
  have h_diff : ∀ᵐ t : ℝ ∂MeasureTheory.volume,
      t ∈ Set.uIoc a b → ∀ s ∈ Metric.ball s₀ δ, HasDerivAt (fun x => Fp (x, t)) (F'p (s, t)) s := by
    have hne : ∀ᵐ t : ℝ ∂MeasureTheory.volume, t ≠ b := by
      rw [MeasureTheory.ae_iff]
      simp
    filter_upwards [hne] with t htb ht s hs_ball
    rw [Set.uIoc_of_le hab.le] at ht
    exact hderiv_pt s (hball_sub s hs_ball) t ⟨ht.1, lt_of_le_of_ne ht.2 htb⟩
  have hderiv_int : HasDerivAt (fun s => ∫ t in a..b, Fp (s, t)) (∫ t in a..b, F'p (s₀, t)) s₀ :=
    (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (Metric.ball_mem_nhds s₀ hδ) hF_meas hF_int hF'_meas h_bound intervalIntegrable_const h_diff).2
  have h_vel_eq : ∀ s ∈ Set.Icc s₁ s₂, ∀ t ∈ Set.Icc a b,
      (curveVelocityWithin (E := E2) (fun u => H (s, u)) (Set.uIcc a b) t : E2) = Ht (s, t) := by
    intro s hs_R t ht_R
    rw [curveVelocityWithin_eq_derivWithin, Set.uIcc_of_le hab.le]
    have hpt : HasFDerivWithinAt H (fderivWithin ℝ H R (s, t)) R (s, t) :=
      (hH.differentiableOn (by simp) (s, t) ⟨hs_R, ht_R⟩).hasFDerivWithinAt
    have hpath : HasDerivWithinAt (fun u : ℝ => (s, u)) ((0 : ℝ), (1 : ℝ)) (Set.Icc a b) t :=
      (hasDerivWithinAt_const t (Set.Icc a b) s).prodMk (hasDerivWithinAt_id t (Set.Icc a b))
    exact (hpt.comp_hasDerivWithinAt t hpath (fun u hu => ⟨hs_R, hu⟩)).derivWithin
      ((uniqueDiffOn_Icc hab) t ht_R)
  have hev : (fun s => curveEnergy E2 E2 gMetric (fun t => H (s, t)) a b) =ᶠ[𝓝 s₀]
      (fun s => ∫ t in a..b, Fp (s, t)) := by
    filter_upwards [Metric.ball_mem_nhds s₀ hδ] with s hs_ball
    have hs_R : s ∈ Set.Icc s₁ s₂ :=
      Set.Ioo_subset_Icc_self (hIcc_sub (Set.Ioo_subset_Icc_self (hball_sub s hs_ball)))
    unfold curveEnergy
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le hab.le] at ht
    have hvel := h_vel_eq s hs_R t ht
    dsimp [gMetric, gMetricFun, Fp]
    rw [hvel, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  refine (hderiv_int.congr_of_eventuallyEq hev).congr_deriv ?_
  refine intervalIntegral.integral_congr fun t _ => ?_
  dsimp [F'p, Hs, Ht, Hts, R]
  simp only [real_inner_self_eq_norm_sq]

lemma contDiffOn_of_contMDiffOn_prod {R : Set (ℝ × ℝ)} {H : ℝ × ℝ → E2}
    (hH : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, E2) ⊤ H R) :
    ContDiffOn ℝ ⊤ H R := by
  rw [contMDiffOn_iff] at hH
  obtain ⟨_, hdiff⟩ := hH
  have h1 := hdiff ((0 : ℝ), (0 : ℝ)) (0 : E2)
  have hsimp_prod : (extChartAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ((0 : ℝ), (0 : ℝ))).symm =
      PartialEquiv.refl (ℝ × ℝ) := by
    ext p <;> simp [extChartAt, OpenPartialHomeomorph.extend, chartAt_self_eq,
      OpenPartialHomeomorph.refl_prod_refl, modelWithCorners_prod_toPartialEquiv,
      modelWithCornersSelf_partialEquiv, PartialEquiv.refl_prod_refl]
  have hsimp_E2 : (extChartAt 𝓘(ℝ, E2) (0 : E2)) = PartialEquiv.refl E2 := by
    ext x <;> simp [extChartAt, OpenPartialHomeomorph.extend, chartAt_self_eq,
      modelWithCornersSelf_partialEquiv]
  have hsimp_prod_fwd : (extChartAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ((0 : ℝ), (0 : ℝ))) =
      PartialEquiv.refl (ℝ × ℝ) := by
    ext p <;> simp [extChartAt, OpenPartialHomeomorph.extend, chartAt_self_eq,
      OpenPartialHomeomorph.refl_prod_refl, modelWithCorners_prod_toPartialEquiv,
      modelWithCornersSelf_partialEquiv, PartialEquiv.refl_prod_refl]
  rw [hsimp_prod, hsimp_E2, hsimp_prod_fwd] at h1
  simpa using h1

lemma hasDerivWithinAt_curve_zero {t₀ : ℝ} (ht₀ : 0 < t₀) {σ : ℝ}
    {H : ℝ × ℝ → E2} (hH : ContDiffOn ℝ ⊤ H (Set.Icc (-1) 1 ×ˢ Set.Icc 0 t₀))
    (hH0 : ∀ t ∈ Set.Icc 0 t₀, H (0, t) = γCircle σ t) :
    ∀ t ∈ Set.Icc 0 t₀,
      fderivWithin ℝ H (Set.Icc (-1) 1 ×ˢ Set.Icc 0 t₀) (0, t) (0, 1) =
        (σ * Real.pi) • circleTan (σ * Real.pi * t) := by
  intro t ht
  let R : Set (ℝ × ℝ) := Set.Icc (-1) 1 ×ˢ Set.Icc 0 t₀
  have hpt : HasFDerivWithinAt H (fderivWithin ℝ H R (0, t)) R (0, t) :=
    (hH.differentiableOn (by simp) (0, t) ⟨⟨by norm_num, by norm_num⟩, ht⟩).hasFDerivWithinAt
  have hpath : HasDerivWithinAt (fun u : ℝ => ((0 : ℝ), u)) ((0 : ℝ), (1 : ℝ)) (Set.Icc 0 t₀) t :=
    (hasDerivWithinAt_const t (Set.Icc 0 t₀) (0 : ℝ)).prodMk (hasDerivWithinAt_id t (Set.Icc 0 t₀))
  have hderivH := hpt.comp_hasDerivWithinAt t hpath (fun u hu => ⟨⟨by norm_num, by norm_num⟩, hu⟩)
  have hderivγ : HasDerivWithinAt (γCircle σ) ((σ * Real.pi) • circleTan (σ * Real.pi * t))
      (Set.Icc 0 t₀) t :=
    (hasDerivAt_γCircle σ t).hasDerivWithinAt
  have hderivH' : HasDerivWithinAt (fun u => H (0, u))
      ((σ * Real.pi) • circleTan (σ * Real.pi * t)) (Set.Icc 0 t₀) t :=
    hderivγ.congr (fun u hu => hH0 u hu) (hH0 t ht)
  exact (hderivH.derivWithin ((uniqueDiffOn_Icc ht₀) t ht)).symm.trans
    (hderivH'.derivWithin ((uniqueDiffOn_Icc ht₀) t ht))

lemma isGeodesic_γCircle (σ : ℝ) (hσ : σ ^ 2 = 1) :
    IsGeodesicOn01 E2 E2 gMetric (γCircle σ) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [contMDiffOn_iff_contDiffOn]
    exact (contDiff_γCircle σ).contDiffOn
  · refine ⟨(5 / 2 : ℝ) * Real.pi ^ 2, fun t ht => ?_⟩
    have hvel : (curveVelocityWithin (E := E2) (γCircle σ) (Set.Icc 0 1) t : E2) =
        (σ * Real.pi) • circleTan (σ * Real.pi * t) := by
      rw [curveVelocityWithin_eq_derivWithin]
      exact ((hasDerivAt_γCircle σ t).hasDerivWithinAt).derivWithin
        ((uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 1)) t ht)
    simp only [gMetric, gMetricFun, LinearMap.coe_mk, AddHom.coe_mk, hvel]
    unfold γCircle
    rw [circlePt_norm_sq, fConf_one, real_inner_self_eq_norm_sq, norm_smul, mul_pow,
      circleTan_norm_sq, mul_one, Real.norm_eq_abs, sq_abs]
    calc (5 / 2 : ℝ) * (σ * Real.pi) ^ 2 = (5 / 2 : ℝ) * (σ ^ 2 * Real.pi ^ 2) := by ring
      _ = (5 / 2 : ℝ) * Real.pi ^ 2 := by rw [hσ, one_mul]
  · intro H hH_m hH0 hHb
    have hH : ContDiffOn ℝ ⊤ H (Set.Icc (-1) 1 ×ˢ Set.Icc 0 1) :=
      contDiffOn_of_contMDiffOn_prod hH_m
    have hderiv := hasDerivAt_curveEnergy (by norm_num : (0 : ℝ) < 1)
      (by norm_num : (-1 : ℝ) < 1) hH (s₀ := 0) (by norm_num)
    let R : Set (ℝ × ℝ) := Set.Icc (-1) 1 ×ˢ Set.Icc 0 1
    have hRu : UniqueDiffOn ℝ R := (uniqueDiffOn_Icc (by norm_num)).prod (uniqueDiffOn_Icc (by norm_num))
    let V : ℝ → E2 := fun t => fderivWithin ℝ H R (0, t) (1, 0)
    let Vt : ℝ → E2 := fun t => fderivWithin ℝ (fun p => fderivWithin ℝ H R p (1, 0)) R (0, t) (0, 1)
    have hV_cd : ContDiffOn ℝ ⊤ (fun t => fderivWithin ℝ H R (0, t) (1, 0)) (Set.Icc 0 1) := by
      have hHs : ContDiffOn ℝ ⊤ (fun p => fderivWithin ℝ H R p (1, 0)) R :=
        (hH.fderivWithin hRu (m := ⊤) le_top).clm_apply contDiffOn_const
      exact hHs.comp (contDiffOn_const.prodMk contDiffOn_id) fun t ht => ⟨⟨by norm_num, by norm_num⟩, ht⟩
    have hVt_deriv : ∀ t ∈ Set.Icc 0 1, HasDerivWithinAt V (Vt t) (Set.Icc 0 1) t := by
      intro t ht
      have hHs : ContDiffOn ℝ ⊤ (fun p => fderivWithin ℝ H R p (1, 0)) R :=
        (hH.fderivWithin hRu (m := ⊤) le_top).clm_apply contDiffOn_const
      have hpt : HasFDerivWithinAt (fun p => fderivWithin ℝ H R p (1, 0))
          (fderivWithin ℝ (fun p => fderivWithin ℝ H R p (1, 0)) R (0, t)) R (0, t) :=
        (hHs.differentiableOn (by simp) (0, t) ⟨⟨by norm_num, by norm_num⟩, ht⟩).hasFDerivWithinAt
      have hpath : HasDerivWithinAt (fun u : ℝ => ((0 : ℝ), u)) ((0 : ℝ), (1 : ℝ)) (Set.Icc 0 1) t :=
        (hasDerivWithinAt_const t (Set.Icc 0 1) (0 : ℝ)).prodMk (hasDerivWithinAt_id t (Set.Icc 0 1))
      exact hpt.comp_hasDerivWithinAt t hpath (fun u hu => ⟨⟨by norm_num, by norm_num⟩, hu⟩)
    let F₀ : ℝ → ℝ := fun t =>
      (5 / 2 : ℝ) * inner ℝ ((σ * Real.pi) • circleTan (σ * Real.pi * t)) (V t)
    have hF₀_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt F₀
        (fConf' (‖H (0, t)‖ ^ 2) * inner ℝ (H (0, t)) (V t) *
            ‖fderivWithin ℝ H R (0, t) (0, 1)‖ ^ 2 +
          fConf (‖H (0, t)‖ ^ 2) * inner ℝ (fderivWithin ℝ H R (0, t) (0, 1)) (Vt t)) t := by
      intro t ht
      have ht_icc : t ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self ht
      have ht_nhds : Set.Icc (0 : ℝ) 1 ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
      have hd_tan : HasDerivAt (fun u => (σ * Real.pi) • circleTan (σ * Real.pi * u))
          (-(Real.pi ^ 2) • γCircle σ t) t :=
        hasDerivAt_γCircle_deriv σ t hσ
      have hd_V : HasDerivAt V (Vt t) t := (hVt_deriv t ht_icc).hasDerivAt ht_nhds
      refine ((hd_tan.inner ℝ hd_V).const_mul (5 / 2 : ℝ)).congr_deriv ?_
      have hHt := hasDerivWithinAt_curve_zero (by norm_num : (0 : ℝ) < 1) hH hH0 t ht_icc
      have hH0t := hH0 t ht_icc
      rw [hH0t, hHt]
      have hnormγ : ‖γCircle σ t‖ ^ 2 = 1 := circlePt_norm_sq (σ * Real.pi * t)
      have hnormTan : ‖(σ * Real.pi) • circleTan (σ * Real.pi * t)‖ ^ 2 = Real.pi ^ 2 := by
        rw [norm_smul, mul_pow, circleTan_norm_sq, mul_one, Real.norm_eq_abs, sq_abs]
        calc (σ * Real.pi) ^ 2 = σ ^ 2 * Real.pi ^ 2 := by ring
          _ = Real.pi ^ 2 := by rw [hσ, one_mul]
      rw [hnormγ, fConf_one, fConf'_one, hnormTan]
      simp only [inner_smul_left, starRingEnd_apply, star_trivial]
      ring
    have hcont_tan : Continuous (fun t : ℝ => (σ * Real.pi) • circleTan (σ * Real.pi * t)) :=
      (((Real.continuous_sin.neg.smul continuous_const).add
        (Real.continuous_cos.smul continuous_const)).comp
        (continuous_const.mul continuous_id)).const_smul (σ * Real.pi)
    have hF₀_cont : ContinuousOn F₀ (Set.Icc 0 1) :=
      continuousOn_const.mul (hcont_tan.continuousOn.inner hV_cd.continuousOn)
    have hF₀'_int : IntervalIntegrable
        (fun t => fConf' (‖H (0, t)‖ ^ 2) * inner ℝ (H (0, t)) (V t) *
            ‖fderivWithin ℝ H R (0, t) (0, 1)‖ ^ 2 +
          fConf (‖H (0, t)‖ ^ 2) * inner ℝ (fderivWithin ℝ H R (0, t) (0, 1)) (Vt t))
        MeasureTheory.volume 0 1 := by
      have hH_cd0 : ContinuousOn (fun t : ℝ => H (0, t)) (Set.Icc 0 1) :=
        hH.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
          fun t ht => ⟨⟨by norm_num, by norm_num⟩, ht⟩
      have hHt_cd0 : ContinuousOn (fun t : ℝ => fderivWithin ℝ H R (0, t) (0, 1)) (Set.Icc 0 1) :=
        ((hH.fderivWithin hRu (m := ⊤) le_top).clm_apply contDiffOn_const).continuousOn.comp
          (continuous_const.prodMk continuous_id).continuousOn fun t ht => ⟨⟨by norm_num, by norm_num⟩, ht⟩
      have hVt_cd0 : ContinuousOn Vt (Set.Icc 0 1) :=
        (((hH.fderivWithin hRu (m := ⊤) le_top).clm_apply contDiffOn_const).fderivWithin
          hRu (m := ⊤) le_top).clm_apply contDiffOn_const |>.continuousOn.comp
            (continuous_const.prodMk continuous_id).continuousOn fun t ht => ⟨⟨by norm_num, by norm_num⟩, ht⟩
      have hcont : ContinuousOn
          (fun t => fConf' (‖H (0, t)‖ ^ 2) * inner ℝ (H (0, t)) (V t) *
              ‖fderivWithin ℝ H R (0, t) (0, 1)‖ ^ 2 +
            fConf (‖H (0, t)‖ ^ 2) * inner ℝ (fderivWithin ℝ H R (0, t) (0, 1)) (Vt t))
          (Set.Icc 0 1) := by
        refine ((contDiff_fConf'.continuous.comp_continuousOn ((hH_cd0.norm).pow 2)).mul
          (hH_cd0.inner hV_cd.continuousOn)).mul ((hHt_cd0.norm).pow 2) |>.add ?_
        exact (contDiff_fConf.continuous.comp_continuousOn ((hH_cd0.norm).pow 2)).mul
          (hHt_cd0.inner hVt_cd0)
      exact hcont.intervalIntegrable_of_Icc (by norm_num)
    have h_int_eq := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
      (by norm_num : (0 : ℝ) ≤ 1) hF₀_cont hF₀_deriv hF₀'_int
    have hV_end : ∀ t ∈ ({(0 : ℝ), 1} : Set ℝ), V t = 0 := by
      intro t ht
      have ht_icc : t ∈ Set.Icc (0 : ℝ) 1 := by
        rcases ht with rfl | rfl <;> norm_num
      have hconst : ∀ s ∈ Set.Icc (-1 : ℝ) 1, H (s, t) = γCircle σ t := by
        intro s hs
        rcases ht with rfl | rfl
        · exact (hHb s hs).1
        · exact (hHb s hs).2
      have hpt : HasFDerivWithinAt H (fderivWithin ℝ H R (0, t)) R (0, t) :=
        (hH.differentiableOn (by simp) (0, t) ⟨⟨by norm_num, by norm_num⟩, ht_icc⟩).hasFDerivWithinAt
      have hpath : HasDerivWithinAt (fun x : ℝ => (x, t)) ((1 : ℝ), (0 : ℝ)) (Set.Icc (-1) 1) 0 :=
        (hasDerivWithinAt_id (0 : ℝ) (Set.Icc (-1) 1)).prodMk
          (hasDerivWithinAt_const (0 : ℝ) (Set.Icc (-1) 1) t)
      have hd1 : HasDerivWithinAt (fun x => H (x, t)) (V t) (Set.Icc (-1) 1) 0 :=
        hpt.comp_hasDerivWithinAt 0 hpath (fun x hx => Set.mem_prod.mpr ⟨hx, ht_icc⟩)
      have hd2 : HasDerivWithinAt (fun x => H (x, t)) 0 (Set.Icc (-1) 1) 0 :=
        (hasDerivWithinAt_const (0 : ℝ) (Set.Icc (-1) 1) (γCircle σ t)).congr
          (fun x hx => hconst x hx) (hconst 0 ⟨by norm_num, by norm_num⟩)
      exact (hd1.derivWithin ((uniqueDiffOn_Icc (by norm_num : (-1 : ℝ) < 1)) 0 ⟨by norm_num, by norm_num⟩)).symm.trans
        (hd2.derivWithin ((uniqueDiffOn_Icc (by norm_num : (-1 : ℝ) < 1)) 0 ⟨by norm_num, by norm_num⟩))
    have hF₀_0 : F₀ 0 = 0 := by
      dsimp [F₀]
      rw [hV_end 0 (by simp), inner_zero_right, mul_zero]
    have hF₀_1 : F₀ 1 = 0 := by
      dsimp [F₀]
      rw [hV_end 1 (by simp), inner_zero_right, mul_zero]
    rw [hF₀_1, hF₀_0, sub_zero] at h_int_eq
    have h_zero : (∫ t in (0 : ℝ)..1,
        fConf' (‖H (0, t)‖ ^ 2) *
          inner ℝ (H (0, t)) (fderivWithin ℝ H (Set.Icc (-1) 1 ×ˢ Set.Icc 0 1) (0, t) (1, 0)) *
          ‖fderivWithin ℝ H (Set.Icc (-1) 1 ×ˢ Set.Icc 0 1) (0, t) (0, 1)‖ ^ 2 +
        fConf (‖H (0, t)‖ ^ 2) *
          inner ℝ (fderivWithin ℝ H (Set.Icc (-1) 1 ×ˢ Set.Icc 0 1) (0, t) (0, 1))
            (fderivWithin ℝ (fun p => fderivWithin ℝ H (Set.Icc (-1) 1 ×ˢ Set.Icc 0 1) p (1, 0))
              (Set.Icc (-1) 1 ×ˢ Set.Icc 0 1) (0, t) (0, 1))) = 0 := h_int_eq
    rw [h_zero] at hderiv
    exact hderiv

lemma eq_zero_of_nonneg_of_continuousOn_of_integral_le_zero {a b : ℝ} (hab : a < b)
    {f : ℝ → ℝ} (hf_cont : ContinuousOn f (Set.Icc a b))
    (hf_nn : ∀ t ∈ Set.Icc a b, 0 ≤ f t)
    (h_le : ∫ t in a..b, f t ≤ 0) :
    ∀ t ∈ Set.Icc a b, f t = 0 := by
  intro t ht
  by_contra hf_ne
  have hf_pos : 0 < f t := lt_of_le_of_ne (hf_nn t ht) (Ne.symm hf_ne)
  obtain ⟨δ, hδ, hδ_prop⟩ := Metric.continuousWithinAt_iff.mp (hf_cont t ht) (f t / 2) (half_pos hf_pos)
  let c : ℝ := max a (t - δ / 2)
  let d : ℝ := min b (t + δ / 2)
  have hac : a ≤ c := le_max_left _ _
  have hdb : d ≤ b := min_le_left _ _
  have hcd : c < d := max_lt_iff.mpr
    ⟨lt_min hab (by linarith [ht.1]), lt_min (by linarith [ht.2]) (by linarith)⟩
  have had : a ≤ d := hac.trans hcd.le
  have h_cd_sub : Set.Icc c d ⊆ Set.Icc a b :=
    fun u hu => ⟨hac.trans hu.1, hu.2.trans hdb⟩
  have h_cd_low : ∀ u ∈ Set.Icc c d, f t / 2 ≤ f u := by
    intro u hu
    have htc : t - δ / 2 ≤ c := le_max_right _ _
    have hdt : d ≤ t + δ / 2 := min_le_right _ _
    have hdist : dist u t < δ := by
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [hu.1, htc], by linarith [hu.2, hdt]⟩
    have hfdist : dist (f u) (f t) < f t / 2 := hδ_prop (h_cd_sub hu) hdist
    rw [Real.dist_eq, abs_lt] at hfdist
    linarith [hfdist.1]
  have hcb : c ≤ b := hcd.le.trans hdb
  have h_ac_int : IntervalIntegrable f MeasureTheory.volume a c :=
    (hf_cont.mono (Set.Icc_subset_Icc le_rfl hcb)).intervalIntegrable_of_Icc hac
  have h_cd_int : IntervalIntegrable f MeasureTheory.volume c d :=
    (hf_cont.mono h_cd_sub).intervalIntegrable_of_Icc hcd.le
  have h_ad_int : IntervalIntegrable f MeasureTheory.volume a d :=
    h_ac_int.trans h_cd_int
  have h_db_int : IntervalIntegrable f MeasureTheory.volume d b :=
    (hf_cont.mono (Set.Icc_subset_Icc (hac.trans hcd.le) le_rfl)).intervalIntegrable_of_Icc hdb
  have hsplit1 := intervalIntegral.integral_add_adjacent_intervals h_ac_int h_cd_int
  have hsplit2 := intervalIntegral.integral_add_adjacent_intervals h_ad_int h_db_int
  have h_ac_nn : 0 ≤ ∫ u in a..c, f u :=
    intervalIntegral.integral_nonneg hac fun u hu => hf_nn u ⟨hu.1, hu.2.trans hcb⟩
  have h_db_nn : 0 ≤ ∫ u in d..b, f u :=
    intervalIntegral.integral_nonneg hdb fun u hu => hf_nn u ⟨(hac.trans hcd.le).trans hu.1, hu.2⟩
  have h_cd_mono : ∫ u in c..d, (f t / 2) ≤ ∫ u in c..d, f u :=
    intervalIntegral.integral_mono_on hcd.le intervalIntegrable_const h_cd_int h_cd_low
  have h_cd_const : (∫ u in c..d, (f t / 2)) = (d - c) * (f t / 2) := by
    simp [intervalIntegral.integral_const, smul_eq_mul]
    ring
  have h_cd_pos : 0 < (d - c) * (f t / 2) := mul_pos (sub_pos.mpr hcd) (half_pos hf_pos)
  linarith only [hsplit1, hsplit2, h_ac_nn, h_db_nn, h_cd_mono, h_cd_const, h_cd_pos, h_le]

noncomputable def secondVarIntegrand (H : ℝ × ℝ → E2) (t₀ : ℝ) (p : ℝ × ℝ) : ℝ :=
  let R := Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc 0 t₀
  let Hs := fun q => fderivWithin ℝ H R q (1, 0)
  let Ht := fun q => fderivWithin ℝ H R q (0, 1)
  let Hts := fun q => fderivWithin ℝ Hs R q (0, 1)
  let Hss := fun q => fderivWithin ℝ Hs R q (1, 0)
  let Htss := fun q => fderivWithin ℝ Hts R q (1, 0)
  2 * fConf'' (inner ℝ (H p) (H p)) * (inner ℝ (H p) (Hs p)) ^ 2 * inner ℝ (Ht p) (Ht p) +
  fConf' (inner ℝ (H p) (H p)) *
    (inner ℝ (Hs p) (Hs p) + inner ℝ (H p) (Hss p)) * inner ℝ (Ht p) (Ht p) +
  4 * fConf' (inner ℝ (H p) (H p)) * inner ℝ (H p) (Hs p) * inner ℝ (Ht p) (Hts p) +
  fConf (inner ℝ (H p) (H p)) * (inner ℝ (Hts p) (Hts p) + inner ℝ (Ht p) (Htss p))

lemma second_deriv_energy_eq {t₀ : ℝ} (ht₀_pos : 0 < t₀) {H : ℝ × ℝ → E2}
    (hH : ContDiffOn ℝ ⊤ H (Set.Icc (-1) 1 ×ˢ Set.Icc 0 t₀)) :
    deriv (deriv (fun s => curveEnergy E2 E2 gMetric (fun t => H (s, t)) 0 t₀)) 0 =
      ∫ t in (0 : ℝ)..t₀, secondVarIntegrand H t₀ (0, t) := by
  let R : Set (ℝ × ℝ) := Set.Icc (-1) 1 ×ˢ Set.Icc 0 t₀
  have hRu : UniqueDiffOn ℝ R :=
    (uniqueDiffOn_Icc (by norm_num : (-1 : ℝ) < 1)).prod (uniqueDiffOn_Icc ht₀_pos)
  let Hs : ℝ × ℝ → E2 := fun p => fderivWithin ℝ H R p (1, 0)
  let Ht : ℝ × ℝ → E2 := fun p => fderivWithin ℝ H R p (0, 1)
  let Hts : ℝ × ℝ → E2 := fun p => fderivWithin ℝ Hs R p (0, 1)
  let Hss : ℝ × ℝ → E2 := fun p => fderivWithin ℝ Hs R p (1, 0)
  let Htss : ℝ × ℝ → E2 := fun p => fderivWithin ℝ Hts R p (1, 0)
  have hHs_cd : ContDiffOn ℝ ⊤ Hs R :=
    (hH.fderivWithin hRu (m := ⊤) le_top).clm_apply contDiffOn_const
  have hHt_cd : ContDiffOn ℝ ⊤ Ht R :=
    (hH.fderivWithin hRu (m := ⊤) le_top).clm_apply contDiffOn_const
  have hHts_cd : ContDiffOn ℝ ⊤ Hts R :=
    (hHs_cd.fderivWithin hRu (m := ⊤) le_top).clm_apply contDiffOn_const
  have hHss_cd : ContDiffOn ℝ ⊤ Hss R :=
    (hHs_cd.fderivWithin hRu (m := ⊤) le_top).clm_apply contDiffOn_const
  have hHtss_cd : ContDiffOn ℝ ⊤ Htss R :=
    (hHts_cd.fderivWithin hRu (m := ⊤) le_top).clm_apply contDiffOn_const
  let F1p : ℝ × ℝ → ℝ := fun p =>
    fConf' (inner ℝ (H p) (H p)) * inner ℝ (H p) (Hs p) * inner ℝ (Ht p) (Ht p) +
    fConf (inner ℝ (H p) (H p)) * inner ℝ (Ht p) (Hts p)
  let E : ℝ → ℝ := fun s => curveEnergy E2 E2 gMetric (fun t => H (s, t)) 0 t₀
  have hE_deriv : ∀ s ∈ Set.Ioo (-1 : ℝ) 1, HasDerivAt E (∫ t in (0 : ℝ)..t₀, F1p (s, t)) s := by
    intro s hs
    have hd := hasDerivAt_curveEnergy ht₀_pos (by norm_num : (-1 : ℝ) < 1) hH hs
    refine hd.congr_deriv ?_
    refine intervalIntegral.integral_congr fun t _ => ?_
    dsimp [F1p, Hs, Ht, Hts, R]
    simp only [real_inner_self_eq_norm_sq]
  have hev_deriv : deriv E =ᶠ[𝓝 (0 : ℝ)] fun s => ∫ t in (0 : ℝ)..t₀, F1p (s, t) := by
    have hmem : Set.Ioo (-1 : ℝ) 1 ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (by norm_num) (by norm_num)
    filter_upwards [hmem] with s hs
    exact (hE_deriv s hs).deriv
  have hF1_cont : ContinuousOn F1p R := by
    refine ((contDiff_fConf'.continuous.comp_continuousOn
      (hH.continuousOn.inner hH.continuousOn)).mul
      (hH.continuousOn.inner hHs_cd.continuousOn)).mul
      (hHt_cd.continuousOn.inner hHt_cd.continuousOn) |>.add ?_
    exact (contDiff_fConf.continuous.comp_continuousOn
      (hH.continuousOn.inner hH.continuousOn)).mul
      (hHt_cd.continuousOn.inner hHts_cd.continuousOn)
  have hF2_cont : ContinuousOn (secondVarIntegrand H t₀) R := by
    have hnormH_c : ContinuousOn (fun p => inner ℝ (H p) (H p)) R :=
      hH.continuousOn.inner hH.continuousOn
    have h1 : ContinuousOn (fun p => 2 * fConf'' (inner ℝ (H p) (H p)) *
        (inner ℝ (H p) (Hs p)) ^ 2 * inner ℝ (Ht p) (Ht p)) R :=
      (((continuousOn_const (c := (2 : ℝ))).mul
        (continuous_fConf''.comp_continuousOn hnormH_c)).mul
        ((hH.continuousOn.inner hHs_cd.continuousOn).pow 2)).mul
        (hHt_cd.continuousOn.inner hHt_cd.continuousOn)
    have h2 : ContinuousOn (fun p => fConf' (inner ℝ (H p) (H p)) *
        (inner ℝ (Hs p) (Hs p) + inner ℝ (H p) (Hss p)) * inner ℝ (Ht p) (Ht p)) R :=
      ((contDiff_fConf'.continuous.comp_continuousOn hnormH_c).mul
        ((hHs_cd.continuousOn.inner hHs_cd.continuousOn).add
          (hH.continuousOn.inner hHss_cd.continuousOn))).mul
        (hHt_cd.continuousOn.inner hHt_cd.continuousOn)
    have h3 : ContinuousOn (fun p => 4 * fConf' (inner ℝ (H p) (H p)) *
        inner ℝ (H p) (Hs p) * inner ℝ (Ht p) (Hts p)) R :=
      (((continuousOn_const (c := (4 : ℝ))).mul
        (contDiff_fConf'.continuous.comp_continuousOn hnormH_c)).mul
        (hH.continuousOn.inner hHs_cd.continuousOn)).mul
        (hHt_cd.continuousOn.inner hHts_cd.continuousOn)
    have h4 : ContinuousOn (fun p => fConf (inner ℝ (H p) (H p)) *
        (inner ℝ (Hts p) (Hts p) + inner ℝ (Ht p) (Htss p))) R :=
      (contDiff_fConf.continuous.comp_continuousOn hnormH_c).mul
        ((hHts_cd.continuousOn.inner hHts_cd.continuousOn).add
          (hHt_cd.continuousOn.inner hHtss_cd.continuousOn))
    exact ((h1.add h2).add h3).add h4
  let δ : ℝ := 1 / 2
  have hδ : 0 < δ := by norm_num [δ]
  have hIcc_sub : Set.Icc (0 - δ) (0 + δ) ⊆ Set.Ioo (-1 : ℝ) 1 := by
    intro s hs'
    dsimp [δ] at hs'
    exact ⟨by linarith [hs'.1], by linarith [hs'.2]⟩
  let K : Set (ℝ × ℝ) := Set.Icc (0 - δ) (0 + δ) ×ˢ Set.Icc 0 t₀
  have hKR : K ⊆ R := Set.prod_mono (hIcc_sub.trans Set.Ioo_subset_Icc_self) Set.Subset.rfl
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn (hF2_cont.mono hKR)
  have hball_sub : ∀ s ∈ Metric.ball (0 : ℝ) δ, s ∈ Set.Ioo (0 - δ) (0 + δ) := by
    intro s hs_ball
    rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff] at hs_ball
    exact ⟨by linarith, by linarith⟩
  have hderiv_pt : ∀ s ∈ Set.Ioo (0 - δ) (0 + δ), ∀ t ∈ Set.Ioo 0 t₀,
      HasDerivAt (fun x => F1p (x, t)) (secondVarIntegrand H t₀ (s, t)) s := by
    intro s hs' t ht'
    have hs'' : s ∈ Set.Ioo (-1 : ℝ) 1 := hIcc_sub (Set.Ioo_subset_Icc_self hs')
    have hH_s : HasDerivAt (fun x => H (x, t)) (Hs (s, t)) s :=
      hasDerivAt_s_partial hH hs'' ht'
    have hHs_s : HasDerivAt (fun x => Hs (x, t)) (Hss (s, t)) s :=
      hasDerivAt_s_partial hHs_cd hs'' ht'
    have hHt_s : HasDerivAt (fun x => Ht (x, t)) (Hts (s, t)) s := by
      refine (hasDerivAt_s_partial hHt_cd hs'' ht').congr_deriv ?_
      exact fderivWithin_swap_interior hH hs'' ht'
    have hHts_s : HasDerivAt (fun x => Hts (x, t)) (Htss (s, t)) s :=
      hasDerivAt_s_partial hHts_cd hs'' ht'
    have hnormH : HasDerivAt (fun x => inner ℝ (H (x, t)) (H (x, t)))
        (2 * inner ℝ (H (s, t)) (Hs (s, t))) s := by
      refine (hH_s.inner ℝ hH_s).congr_deriv ?_
      rw [real_inner_comm (Hs (s, t)) (H (s, t))]
      ring
    have hnormHt : HasDerivAt (fun x => inner ℝ (Ht (x, t)) (Ht (x, t)))
        (2 * inner ℝ (Ht (s, t)) (Hts (s, t))) s := by
      refine (hHt_s.inner ℝ hHt_s).congr_deriv ?_
      rw [real_inner_comm (Hts (s, t)) (Ht (s, t))]
      ring
    have hfconf' : HasDerivAt (fun x => fConf' (inner ℝ (H (x, t)) (H (x, t))))
        (fConf'' (inner ℝ (H (s, t)) (H (s, t))) * (2 * inner ℝ (H (s, t)) (Hs (s, t)))) s :=
      (hasDerivAt_fConf' _).comp s hnormH
    have hfconf : HasDerivAt (fun x => fConf (inner ℝ (H (x, t)) (H (x, t))))
        (fConf' (inner ℝ (H (s, t)) (H (s, t))) * (2 * inner ℝ (H (s, t)) (Hs (s, t)))) s :=
      (hasDerivAt_fConf _).comp s hnormH
    have hA : HasDerivAt
        (fun x => fConf' (inner ℝ (H (x, t)) (H (x, t))) * inner ℝ (H (x, t)) (Hs (x, t)) *
          inner ℝ (Ht (x, t)) (Ht (x, t)))
        ((fConf'' (inner ℝ (H (s, t)) (H (s, t))) * (2 * inner ℝ (H (s, t)) (Hs (s, t))) *
            inner ℝ (H (s, t)) (Hs (s, t)) +
          fConf' (inner ℝ (H (s, t)) (H (s, t))) *
            (inner ℝ (H (s, t)) (Hss (s, t)) + inner ℝ (Hs (s, t)) (Hs (s, t)))) *
            inner ℝ (Ht (s, t)) (Ht (s, t)) +
          fConf' (inner ℝ (H (s, t)) (H (s, t))) * inner ℝ (H (s, t)) (Hs (s, t)) *
            (2 * inner ℝ (Ht (s, t)) (Hts (s, t)))) s :=
      (hfconf'.mul (hH_s.inner ℝ hHs_s)).mul hnormHt
    have hB_deriv : HasDerivAt
        (fun x => fConf (inner ℝ (H (x, t)) (H (x, t))) * inner ℝ (Ht (x, t)) (Hts (x, t)))
        (fConf' (inner ℝ (H (s, t)) (H (s, t))) * (2 * inner ℝ (H (s, t)) (Hs (s, t))) *
            inner ℝ (Ht (s, t)) (Hts (s, t)) +
          fConf (inner ℝ (H (s, t)) (H (s, t))) *
            (inner ℝ (Ht (s, t)) (Htss (s, t)) + inner ℝ (Hts (s, t)) (Hts (s, t)))) s :=
      hfconf.mul (hHt_s.inner ℝ hHts_s)
    exact (hA.add hB_deriv).congr_deriv (by unfold secondVarIntegrand; ring)
  have hF1_meas : ∀ᶠ s in 𝓝 (0 : ℝ), MeasureTheory.AEStronglyMeasurable (fun t => F1p (s, t))
      (MeasureTheory.volume.restrict (Set.uIoc 0 t₀)) := by
    refine Filter.eventually_of_mem (Metric.ball_mem_nhds 0 hδ) fun s hs_ball => ?_
    have hs_R : s ∈ Set.Icc (-1 : ℝ) 1 :=
      Set.Ioo_subset_Icc_self (hIcc_sub (Set.Ioo_subset_Icc_self (hball_sub s hs_ball)))
    have hcont_t : ContinuousOn (fun t : ℝ => F1p (s, t)) (Set.Icc 0 t₀) :=
      hF1_cont.comp (continuous_const.prodMk continuous_id).continuousOn (fun t ht => ⟨hs_R, ht⟩)
    exact (hcont_t.aestronglyMeasurable measurableSet_Icc).mono_measure
      (MeasureTheory.Measure.restrict_mono
        (by rw [Set.uIoc_of_le ht₀_pos.le]; exact Set.Ioc_subset_Icc_self) le_rfl)
  have hF1_int : IntervalIntegrable (fun t => F1p (0, t)) MeasureTheory.volume 0 t₀ := by
    have hcont_t : ContinuousOn (fun t : ℝ => F1p (0, t)) (Set.Icc 0 t₀) :=
      hF1_cont.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun t ht => ⟨⟨by norm_num, by norm_num⟩, ht⟩)
    exact hcont_t.intervalIntegrable_of_Icc ht₀_pos.le
  have hF2_meas : MeasureTheory.AEStronglyMeasurable (fun t => secondVarIntegrand H t₀ (0, t))
      (MeasureTheory.volume.restrict (Set.uIoc 0 t₀)) := by
    have hcont_t : ContinuousOn (fun t : ℝ => secondVarIntegrand H t₀ (0, t)) (Set.Icc 0 t₀) :=
      hF2_cont.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun t ht => ⟨⟨by norm_num, by norm_num⟩, ht⟩)
    exact (hcont_t.aestronglyMeasurable measurableSet_Icc).mono_measure
      (MeasureTheory.Measure.restrict_mono
        (by rw [Set.uIoc_of_le ht₀_pos.le]; exact Set.Ioc_subset_Icc_self) le_rfl)
  have h_bound : ∀ᵐ t : ℝ ∂MeasureTheory.volume,
      t ∈ Set.uIoc 0 t₀ → ∀ s ∈ Metric.ball (0 : ℝ) δ, ‖secondVarIntegrand H t₀ (s, t)‖ ≤ B := by
    refine Filter.Eventually.of_forall fun t ht s hs_ball => ?_
    rw [Set.uIoc_of_le ht₀_pos.le] at ht
    exact hB (s, t) ⟨Set.Ioo_subset_Icc_self (hball_sub s hs_ball), Set.Ioc_subset_Icc_self ht⟩
  have h_diff : ∀ᵐ t : ℝ ∂MeasureTheory.volume,
      t ∈ Set.uIoc 0 t₀ → ∀ s ∈ Metric.ball (0 : ℝ) δ,
        HasDerivAt (fun x => F1p (x, t)) (secondVarIntegrand H t₀ (s, t)) s := by
    have hne : ∀ᵐ t : ℝ ∂MeasureTheory.volume, t ≠ t₀ := by
      rw [MeasureTheory.ae_iff]
      simp
    filter_upwards [hne] with t htb ht s hs_ball
    rw [Set.uIoc_of_le ht₀_pos.le] at ht
    exact hderiv_pt s (hball_sub s hs_ball) t ⟨ht.1, lt_of_le_of_ne ht.2 htb⟩
  have hG_deriv : HasDerivAt (fun s => ∫ t in (0 : ℝ)..t₀, F1p (s, t))
      (∫ t in (0 : ℝ)..t₀, secondVarIntegrand H t₀ (0, t)) 0 :=
    (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (Metric.ball_mem_nhds 0 hδ) hF1_meas hF1_int hF2_meas h_bound intervalIntegrable_const h_diff).2
  exact (hG_deriv.congr_of_eventuallyEq hev_deriv).deriv

noncomputable def secondVarVal (σ t : ℝ) (v vt w wt : E2) : ℝ :=
  2 * fConf'' 1 * (inner ℝ (γCircle σ t) v) ^ 2 * Real.pi ^ 2 +
  fConf' 1 * (inner ℝ v v + inner ℝ (γCircle σ t) w) * Real.pi ^ 2 +
  4 * fConf' 1 * inner ℝ (γCircle σ t) v * inner ℝ ((σ * Real.pi) • circleTan (σ * Real.pi * t)) vt +
  fConf 1 * (inner ℝ vt vt + inner ℝ ((σ * Real.pi) • circleTan (σ * Real.pi * t)) wt)

lemma hortho_circle (σ : ℝ) (hσ : σ ^ 2 = 1) (θ : ℝ) (x : E2) :
    inner ℝ x x = (inner ℝ (σ • circleTan θ) x) ^ 2 + (inner ℝ (circlePt θ) x) ^ 2 := by
  rw [PiLp.inner_apply, PiLp.inner_apply, PiLp.inner_apply]
  simp only [Fin.sum_univ_two, PiLp.smul_apply, smul_eq_mul, circleTan, circlePt,
    PiLp.add_apply, e0Vec, e1Vec, Matrix.cons_val_zero, Matrix.cons_val_one,
    mul_one, mul_zero, add_zero, zero_add, RCLike.inner_apply, conj_trivial]
  have hcs := Real.cos_sq_add_sin_sq θ
  have hstep : (x 0 * (σ * -Real.sin θ) + x 1 * (σ * Real.cos θ)) ^ 2 =
      σ ^ 2 * (-x 0 * Real.sin θ + x 1 * Real.cos θ) ^ 2 := by ring
  rw [hstep, hσ, one_mul]
  calc x 0 * x 0 + x 1 * x 1
      = (Real.cos θ ^ 2 + Real.sin θ ^ 2) * (x 0 * x 0 + x 1 * x 1) := by rw [hcs, one_mul]
    _ = (-x 0 * Real.sin θ + x 1 * Real.cos θ) ^ 2 +
          (x 0 * Real.cos θ + x 1 * Real.sin θ) ^ 2 := by ring

noncomputable def circleUθ (σ t : ℝ) : E2 :=
  σ • circleTan (σ * Real.pi * t)

noncomputable def circleAlpha (σ : ℝ) (V : ℝ → E2) (t : ℝ) : ℝ :=
  inner ℝ (circleUθ σ t) (V t)

noncomputable def circleBeta (σ : ℝ) (V : ℝ → E2) (t : ℝ) : ℝ :=
  inner ℝ (γCircle σ t) (V t)

noncomputable def circleAlpha' (σ : ℝ) (V Vt : ℝ → E2) (t : ℝ) : ℝ :=
  inner ℝ ((-Real.pi) • γCircle σ t) (V t) + inner ℝ (circleUθ σ t) (Vt t)

noncomputable def circleBeta' (σ : ℝ) (V Vt : ℝ → E2) (t : ℝ) : ℝ :=
  inner ℝ (Real.pi • circleUθ σ t) (V t) + inner ℝ (γCircle σ t) (Vt t)

noncomputable def secondVarP (σ : ℝ) (V Vt : ℝ → E2) (t : ℝ) : ℝ :=
  (2 * fConf'' 1 - 10) * Real.pi ^ 2 * (circleBeta σ V t) ^ 2 +
    (5 / 2 : ℝ) * ((circleAlpha' σ V Vt t) ^ 2 + (circleBeta' σ V Vt t) ^ 2)

noncomputable def secondVarGBdry (σ : ℝ) (V W : ℝ → E2) (t : ℝ) : ℝ :=
  (5 / 2 : ℝ) * inner ℝ (Real.pi • circleUθ σ t) (W t) -
    5 * Real.pi * (circleAlpha σ V t * circleBeta σ V t)

noncomputable def secondVarGBdry' (σ : ℝ) (V Vt W Wt : ℝ → E2) (t : ℝ) : ℝ :=
  (5 / 2 : ℝ) * (inner ℝ (-(Real.pi ^ 2) • γCircle σ t) (W t) +
      inner ℝ (Real.pi • circleUθ σ t) (Wt t)) -
    5 * Real.pi * (circleAlpha' σ V Vt t * circleBeta σ V t +
      circleAlpha σ V t * circleBeta' σ V Vt t)

lemma secondVarVal_decomp (σ t : ℝ) (hσ : σ ^ 2 = 1) (V Vt W Wt : ℝ → E2) :
    secondVarVal σ t (V t) (Vt t) (W t) (Wt t) =
      secondVarP σ V Vt t + secondVarGBdry' σ V Vt W Wt t := by
  have h_oV : inner ℝ (V t) (V t) =
      circleAlpha σ V t ^ 2 + circleBeta σ V t ^ 2 :=
    hortho_circle σ hσ (σ * Real.pi * t) (V t)
  have h_oVt : inner ℝ (Vt t) (Vt t) =
      (inner ℝ (circleUθ σ t) (Vt t)) ^ 2 + (inner ℝ (γCircle σ t) (Vt t)) ^ 2 :=
    hortho_circle σ hσ (σ * Real.pi * t) (Vt t)
  have htan_eq : (σ * Real.pi) • circleTan (σ * Real.pi * t) = Real.pi • circleUθ σ t := by
    unfold circleUθ
    rw [smul_smul, mul_comm]
  have huVt : inner ℝ (circleUθ σ t) (Vt t) =
      circleAlpha' σ V Vt t + Real.pi * circleBeta σ V t := by
    unfold circleAlpha' circleBeta
    simp only [inner_smul_left, starRingEnd_apply, star_trivial]
    ring
  have hγVt : inner ℝ (γCircle σ t) (Vt t) =
      circleBeta' σ V Vt t - Real.pi * circleAlpha σ V t := by
    unfold circleBeta' circleAlpha
    simp only [inner_smul_left, starRingEnd_apply, star_trivial]
    ring
  unfold secondVarVal secondVarP secondVarGBdry'
  rw [htan_eq, h_oV, h_oVt, fConf_one, fConf'_one]
  change 2 * fConf'' 1 * (circleBeta σ V t) ^ 2 * Real.pi ^ 2 +
        (-5 / 2) * (circleAlpha σ V t ^ 2 + circleBeta σ V t ^ 2 + inner ℝ (γCircle σ t) (W t)) *
          Real.pi ^ 2 +
        4 * (-5 / 2) * circleBeta σ V t * inner ℝ (Real.pi • circleUθ σ t) (Vt t) +
        5 / 2 * ((inner ℝ (circleUθ σ t) (Vt t)) ^ 2 + (inner ℝ (γCircle σ t) (Vt t)) ^ 2 +
          inner ℝ (Real.pi • circleUθ σ t) (Wt t)) = _
  simp only [inner_smul_left, starRingEnd_apply, star_trivial]
  rw [huVt, hγVt]
  ring

lemma hasDerivAt_circleUθ (σ : ℝ) (hσ : σ ^ 2 = 1) (t : ℝ) :
    HasDerivAt (circleUθ σ) ((-Real.pi) • γCircle σ t) t := by
  have hlin : HasDerivAt (fun u : ℝ => σ * Real.pi * u) (σ * Real.pi) t :=
    ((hasDerivAt_id' t).const_mul (σ * Real.pi)).congr_deriv (by ring)
  have htan := (hasDerivAt_circleTan (σ * Real.pi * t)).scomp t hlin
  refine (htan.const_smul σ).congr_deriv ?_
  dsimp [γCircle]
  rw [smul_smul, smul_neg, ← neg_smul]
  congr 1
  calc -(σ * (σ * Real.pi)) = -(σ ^ 2 * Real.pi) := by ring
    _ = -Real.pi := by rw [hσ, one_mul]

lemma hasDerivAt_γCircle_uθ (σ t : ℝ) :
    HasDerivAt (γCircle σ) (Real.pi • circleUθ σ t) t := by
  refine (hasDerivAt_γCircle σ t).congr_deriv ?_
  dsimp [circleUθ]
  rw [smul_smul, mul_comm]

lemma continuous_circleUθ (σ : ℝ) : Continuous (circleUθ σ) :=
  (((Real.continuous_sin.neg.smul continuous_const).add
    (Real.continuous_cos.smul continuous_const)).comp
    (continuous_const.mul continuous_id)).const_smul σ

lemma hasDerivAt_circleAlpha {σ t₀ : ℝ} (hσ : σ ^ 2 = 1) {V Vt : ℝ → E2}
    (hV_deriv : ∀ t ∈ Set.Ioo 0 t₀, HasDerivAt V (Vt t) t) :
    ∀ t ∈ Set.Ioo 0 t₀, HasDerivAt (circleAlpha σ V) (circleAlpha' σ V Vt t) t :=
  fun t ht => ((hasDerivAt_circleUθ σ hσ t).inner ℝ (hV_deriv t ht)).congr_deriv (add_comm _ _)

lemma hasDerivAt_circleBeta {σ t₀ : ℝ} {V Vt : ℝ → E2}
    (hV_deriv : ∀ t ∈ Set.Ioo 0 t₀, HasDerivAt V (Vt t) t) :
    ∀ t ∈ Set.Ioo 0 t₀, HasDerivAt (circleBeta σ V) (circleBeta' σ V Vt t) t :=
  fun t ht => ((hasDerivAt_γCircle_uθ σ t).inner ℝ (hV_deriv t ht)).congr_deriv (add_comm _ _)

lemma continuous_γCircle (σ : ℝ) : Continuous (γCircle σ) :=
  ((Real.continuous_cos.smul continuous_const).add
    (Real.continuous_sin.smul continuous_const)).comp
    (continuous_const.mul continuous_id)

lemma continuousOn_circleAlpha (σ t₀ : ℝ) {V : ℝ → E2} (hV_cont : ContinuousOn V (Set.Icc 0 t₀)) :
    ContinuousOn (circleAlpha σ V) (Set.Icc 0 t₀) :=
  (continuous_circleUθ σ).continuousOn.inner hV_cont

lemma continuousOn_circleBeta (σ t₀ : ℝ) {V : ℝ → E2} (hV_cont : ContinuousOn V (Set.Icc 0 t₀)) :
    ContinuousOn (circleBeta σ V) (Set.Icc 0 t₀) :=
  (continuous_γCircle σ).continuousOn.inner hV_cont

lemma continuousOn_circleAlpha' (σ t₀ : ℝ) {V Vt : ℝ → E2}
    (hV_cont : ContinuousOn V (Set.Icc 0 t₀)) (hVt_cont : ContinuousOn Vt (Set.Icc 0 t₀)) :
    ContinuousOn (circleAlpha' σ V Vt) (Set.Icc 0 t₀) :=
  (((continuous_γCircle σ).const_smul (-Real.pi)).continuousOn.inner hV_cont).add
    ((continuous_circleUθ σ).continuousOn.inner hVt_cont)

lemma continuousOn_circleBeta' (σ t₀ : ℝ) {V Vt : ℝ → E2}
    (hV_cont : ContinuousOn V (Set.Icc 0 t₀)) (hVt_cont : ContinuousOn Vt (Set.Icc 0 t₀)) :
    ContinuousOn (circleBeta' σ V Vt) (Set.Icc 0 t₀) :=
  (((continuous_circleUθ σ).const_smul Real.pi).continuousOn.inner hV_cont).add
    ((continuous_γCircle σ).continuousOn.inner hVt_cont)

lemma integral_secondVarP_le_zero {σ t₀ : ℝ} (hσ : σ ^ 2 = 1) (ht₀_pos : 0 < t₀)
    {V Vt W Wt : ℝ → E2}
    (hV_end : V 0 = 0 ∧ V t₀ = 0)
    (hW_end : W 0 = 0 ∧ W t₀ = 0)
    (hV_deriv : ∀ t ∈ Set.Ioo 0 t₀, HasDerivAt V (Vt t) t)
    (hW_deriv : ∀ t ∈ Set.Ioo 0 t₀, HasDerivAt W (Wt t) t)
    (hV_cont : ContinuousOn V (Set.Icc 0 t₀))
    (hVt_cont : ContinuousOn Vt (Set.Icc 0 t₀))
    (hW_cont : ContinuousOn W (Set.Icc 0 t₀))
    (hWt_cont : ContinuousOn Wt (Set.Icc 0 t₀))
    (h_int_le : ∫ t in (0 : ℝ)..t₀, secondVarVal σ t (V t) (Vt t) (W t) (Wt t) ≤ 0) :
    ∫ t in (0 : ℝ)..t₀, secondVarP σ V Vt t ≤ 0 := by
  have hα_deriv := hasDerivAt_circleAlpha hσ hV_deriv
  have hβ_deriv := hasDerivAt_circleBeta (σ := σ) hV_deriv
  have hG_bdry_deriv : ∀ t ∈ Set.Ioo 0 t₀,
      HasDerivAt (secondVarGBdry σ V W) (secondVarGBdry' σ V Vt W Wt t) t := by
    intro t ht
    have hd_piu : HasDerivAt (fun u => Real.pi • circleUθ σ u) (-(Real.pi ^ 2) • γCircle σ t) t := by
      refine ((hasDerivAt_circleUθ σ hσ t).const_smul Real.pi).congr_deriv ?_
      rw [smul_smul]
      congr 1
      ring
    have hd1 := (hd_piu.inner ℝ (hW_deriv t ht)).const_mul (5 / 2 : ℝ)
    have hd2 := ((hα_deriv t ht).mul (hβ_deriv t ht)).const_mul (5 * Real.pi)
    exact (hd1.sub hd2).congr_deriv (by unfold secondVarGBdry'; ring)
  have hα_cont := continuousOn_circleAlpha σ t₀ hV_cont
  have hβ_cont := continuousOn_circleBeta σ t₀ hV_cont
  have hα'_cont := continuousOn_circleAlpha' σ t₀ hV_cont hVt_cont
  have hβ'_cont := continuousOn_circleBeta' σ t₀ hV_cont hVt_cont
  have hP_cont : ContinuousOn (secondVarP σ V Vt) (Set.Icc 0 t₀) :=
    ((continuousOn_const (c := (2 * fConf'' 1 - 10) * Real.pi ^ 2)).mul (hβ_cont.pow 2)).add
      ((continuousOn_const (c := (5 / 2 : ℝ))).mul ((hα'_cont.pow 2).add (hβ'_cont.pow 2)))
  have hG_bdry_cont : ContinuousOn (secondVarGBdry σ V W) (Set.Icc 0 t₀) :=
    ((continuousOn_const (c := (5 / 2 : ℝ))).mul
      (((continuous_circleUθ σ).const_smul Real.pi).continuousOn.inner hW_cont)).sub
      ((continuousOn_const (c := 5 * Real.pi)).mul (hα_cont.mul hβ_cont))
  have hG_bdry'_cont : ContinuousOn (secondVarGBdry' σ V Vt W Wt) (Set.Icc 0 t₀) := by
    have h1 := (continuousOn_const (c := (5 / 2 : ℝ))).mul
      ((((continuous_γCircle σ).const_smul (-(Real.pi ^ 2))).continuousOn.inner hW_cont).add
        (((continuous_circleUθ σ).const_smul Real.pi).continuousOn.inner hWt_cont))
    have h2 := (continuousOn_const (c := 5 * Real.pi)).mul
      ((hα'_cont.mul hβ_cont).add (hα_cont.mul hβ'_cont))
    exact h1.sub h2
  have h_bdry_int := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    ht₀_pos.le hG_bdry_cont hG_bdry_deriv (hG_bdry'_cont.intervalIntegrable_of_Icc ht₀_pos.le)
  have hG0 : secondVarGBdry σ V W 0 = 0 := by
    unfold secondVarGBdry circleAlpha circleBeta
    rw [hW_end.1, hV_end.1, inner_zero_right, inner_zero_right]
    ring
  have hGt₀ : secondVarGBdry σ V W t₀ = 0 := by
    unfold secondVarGBdry circleAlpha circleBeta
    rw [hW_end.2, hV_end.2, inner_zero_right, inner_zero_right]
    ring
  rw [hGt₀, hG0, sub_zero] at h_bdry_int
  have h_int_P : (∫ t in (0 : ℝ)..t₀, secondVarVal σ t (V t) (Vt t) (W t) (Wt t)) =
      ∫ t in (0 : ℝ)..t₀, secondVarP σ V Vt t := by
    rw [intervalIntegral.integral_congr fun t _ => secondVarVal_decomp σ t hσ V Vt W Wt]
    rw [intervalIntegral.integral_add (hP_cont.intervalIntegrable_of_Icc ht₀_pos.le)
      (hG_bdry'_cont.intervalIntegrable_of_Icc ht₀_pos.le), h_bdry_int, add_zero]
  linarith only [h_int_P, h_int_le]

lemma circleBeta_and_alpha'_zero {σ t₀ t_nz : ℝ} (ht₀_pos : 0 < t₀) (ht_nz : t_nz ∈ Set.Ioo 0 t₀)
    {V Vt : ℝ → E2}
    (hV_cont : ContinuousOn V (Set.Icc 0 t₀))
    (hVt_cont : ContinuousOn Vt (Set.Icc 0 t₀))
    (hP_le : ∫ t in (0 : ℝ)..t₀, secondVarP σ V Vt t ≤ 0) :
    circleBeta σ V t_nz = 0 ∧ ∀ t ∈ Set.Ioo 0 t₀, circleAlpha' σ V Vt t = 0 := by
  have hβ_cont := continuousOn_circleBeta σ t₀ hV_cont
  have hα'_cont := continuousOn_circleAlpha' σ t₀ hV_cont hVt_cont
  have hβ'_cont := continuousOn_circleBeta' σ t₀ hV_cont hVt_cont
  have hP_cont : ContinuousOn (secondVarP σ V Vt) (Set.Icc 0 t₀) :=
    ((continuousOn_const (c := (2 * fConf'' 1 - 10) * Real.pi ^ 2)).mul (hβ_cont.pow 2)).add
      ((continuousOn_const (c := (5 / 2 : ℝ))).mul ((hα'_cont.pow 2).add (hβ'_cont.pow 2)))
  have hc_pos : 0 < (2 * fConf'' 1 - 10) * Real.pi ^ 2 := by
    rw [fConf''_one]
    exact mul_pos (by norm_num) (sq_pos_of_pos Real.pi_pos)
  have hP_nn : ∀ t ∈ Set.Icc 0 t₀, 0 ≤ secondVarP σ V Vt t := fun t _ => by
    unfold secondVarP
    exact add_nonneg (mul_nonneg hc_pos.le (sq_nonneg _))
      (mul_nonneg (by norm_num) (add_nonneg (sq_nonneg _) (sq_nonneg _)))
  have hP_zero := eq_zero_of_nonneg_of_continuousOn_of_integral_le_zero ht₀_pos hP_cont hP_nn hP_le
  refine ⟨?_, ?_⟩
  · have hp0 := hP_zero t_nz (Set.Ioo_subset_Icc_self ht_nz)
    unfold secondVarP at hp0
    have h_ge : 0 ≤ (5 / 2 : ℝ) * ((circleAlpha' σ V Vt t_nz) ^ 2 + (circleBeta' σ V Vt t_nz) ^ 2) := by
      positivity
    have h_ge1 : 0 ≤ (2 * fConf'' 1 - 10) * Real.pi ^ 2 * (circleBeta σ V t_nz) ^ 2 :=
      mul_nonneg hc_pos.le (sq_nonneg _)
    have h1 : (2 * fConf'' 1 - 10) * Real.pi ^ 2 * (circleBeta σ V t_nz) ^ 2 = 0 := by
      linarith only [hp0, h_ge, h_ge1]
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp h1).resolve_left hc_pos.ne')
  · intro t ht
    have hp0 := hP_zero t (Set.Ioo_subset_Icc_self ht)
    unfold secondVarP at hp0
    have h_ge1 : 0 ≤ (2 * fConf'' 1 - 10) * Real.pi ^ 2 * (circleBeta σ V t) ^ 2 :=
      mul_nonneg hc_pos.le (sq_nonneg _)
    have h_ge2 : 0 ≤ (5 / 2 : ℝ) * ((circleAlpha' σ V Vt t) ^ 2 + (circleBeta' σ V Vt t) ^ 2) := by
      positivity
    have h2 : (5 / 2 : ℝ) * ((circleAlpha' σ V Vt t) ^ 2 + (circleBeta' σ V Vt t) ^ 2) = 0 := by
      linarith only [hp0, h_ge1, h_ge2]
    have hsq : (circleAlpha' σ V Vt t) ^ 2 + (circleBeta' σ V Vt t) ^ 2 = 0 :=
      (mul_eq_zero.mp h2).resolve_left (by norm_num)
    have ha2 : (circleAlpha' σ V Vt t) ^ 2 = 0 := by
      linarith only [hsq, sq_nonneg (circleAlpha' σ V Vt t), sq_nonneg (circleBeta' σ V Vt t)]
    exact sq_eq_zero_iff.mp ha2

lemma not_hasConjugatePoint_core {σ t₀ t_nz : ℝ} (hσ : σ ^ 2 = 1) (ht₀_pos : 0 < t₀)
    (ht_nz : t_nz ∈ Set.Ioo 0 t₀) {V Vt W Wt : ℝ → E2}
    (hV_nz : V t_nz ≠ 0)
    (hV_end : V 0 = 0 ∧ V t₀ = 0)
    (hW_end : W 0 = 0 ∧ W t₀ = 0)
    (hV_deriv : ∀ t ∈ Set.Ioo 0 t₀, HasDerivAt V (Vt t) t)
    (hW_deriv : ∀ t ∈ Set.Ioo 0 t₀, HasDerivAt W (Wt t) t)
    (hV_cont : ContinuousOn V (Set.Icc 0 t₀))
    (hVt_cont : ContinuousOn Vt (Set.Icc 0 t₀))
    (hW_cont : ContinuousOn W (Set.Icc 0 t₀))
    (hWt_cont : ContinuousOn Wt (Set.Icc 0 t₀))
    (h_int_le : ∫ t in (0 : ℝ)..t₀, secondVarVal σ t (V t) (Vt t) (W t) (Wt t) ≤ 0) :
    False := by
  have hP_le := integral_secondVarP_le_zero hσ ht₀_pos hV_end hW_end hV_deriv hW_deriv
    hV_cont hVt_cont hW_cont hWt_cont h_int_le
  obtain ⟨hβ_nz, hα'_zero⟩ := circleBeta_and_alpha'_zero ht₀_pos ht_nz hV_cont hVt_cont hP_le
  have hα_cont := continuousOn_circleAlpha σ t₀ hV_cont
  have hα'_cont := continuousOn_circleAlpha' σ t₀ hV_cont hVt_cont
  have hα_deriv := hasDerivAt_circleAlpha hσ hV_deriv
  have hα_nz : circleAlpha σ V t_nz = 0 := by
    have hα_int := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
      ht_nz.1.le (hα_cont.mono (Set.Icc_subset_Icc le_rfl ht_nz.2.le))
      (fun t ht => hα_deriv t ⟨ht.1, ht.2.trans ht_nz.2⟩)
      ((hα'_cont.mono (Set.Icc_subset_Icc le_rfl ht_nz.2.le)).intervalIntegrable_of_Icc ht_nz.1.le)
    have h_zero_int : (∫ t in (0 : ℝ)..t_nz, circleAlpha' σ V Vt t) = 0 := by
      have heq : EqOn (circleAlpha' σ V Vt) (fun _ => (0 : ℝ)) (Set.Ioo 0 t_nz) := fun t ht =>
        hα'_zero t ⟨ht.1, ht.2.trans ht_nz.2⟩
      have hne : ∀ᵐ t : ℝ ∂MeasureTheory.volume, t ≠ t_nz := by
        rw [MeasureTheory.ae_iff]
        simp
      have hae : ∀ᵐ t : ℝ ∂MeasureTheory.volume, t ∈ Set.uIoc 0 t_nz → circleAlpha' σ V Vt t = 0 := by
        filter_upwards [hne] with t htb ht_u
        rw [Set.uIoc_of_le ht_nz.1.le] at ht_u
        exact heq ⟨ht_u.1, lt_of_le_of_ne ht_u.2 htb⟩
      rw [intervalIntegral.integral_congr_ae hae]
      exact intervalIntegral.integral_zero
    have hα0 : circleAlpha σ V 0 = 0 := by
      unfold circleAlpha
      rw [hV_end.1, inner_zero_right]
    linarith only [hα_int, h_zero_int, hα0]
  have ha_eq : inner ℝ (σ • circleTan (σ * Real.pi * t_nz)) (V t_nz) = 0 := hα_nz
  have hb_eq : inner ℝ (circlePt (σ * Real.pi * t_nz)) (V t_nz) = 0 := hβ_nz
  have hV_sq_zero : inner ℝ (V t_nz) (V t_nz) = 0 := by
    rw [hortho_circle σ hσ (σ * Real.pi * t_nz) (V t_nz), ha_eq, hb_eq]
    ring
  rw [real_inner_self_eq_norm_sq] at hV_sq_zero
  exact hV_nz (norm_eq_zero.mp (sq_eq_zero_iff.mp hV_sq_zero))

/-- For `σ^2 = 1`, `γCircle σ` has no conjugate point on `(0, 1)`. -/
lemma not_hasConjugatePoint_γCircle (σ : ℝ) (hσ : σ ^ 2 = 1) :
    ∀ t₀ ∈ Set.Ioo (0 : ℝ) 1, ¬ HasConjugatePointOn E2 E2 gMetric (γCircle σ) t₀ := by
  intro t₀ ht₀ ⟨H, hH_m, hH0, hHb, ⟨t_nz, ht_nz, hmf_nz⟩, hE''_le⟩
  have ht₀_pos : 0 < t₀ := ht₀.1
  have hH : ContDiffOn ℝ ⊤ H (Set.Icc (-1) 1 ×ˢ Set.Icc 0 t₀) :=
    contDiffOn_of_contMDiffOn_prod hH_m
  let R : Set (ℝ × ℝ) := Set.Icc (-1) 1 ×ˢ Set.Icc 0 t₀
  have hRu : UniqueDiffOn ℝ R :=
    (uniqueDiffOn_Icc (by norm_num : (-1 : ℝ) < 1)).prod (uniqueDiffOn_Icc ht₀_pos)
  let Hs : ℝ × ℝ → E2 := fun p => fderivWithin ℝ H R p (1, 0)
  let Hts : ℝ × ℝ → E2 := fun p => fderivWithin ℝ Hs R p (0, 1)
  let Hss : ℝ × ℝ → E2 := fun p => fderivWithin ℝ Hs R p (1, 0)
  let Htss : ℝ × ℝ → E2 := fun p => fderivWithin ℝ Hts R p (1, 0)
  let Hsst : ℝ × ℝ → E2 := fun p => fderivWithin ℝ Hss R p (0, 1)
  have hHs_cd : ContDiffOn ℝ ⊤ Hs R :=
    (hH.fderivWithin hRu (m := ⊤) le_top).clm_apply contDiffOn_const
  have hHts_cd : ContDiffOn ℝ ⊤ Hts R :=
    (hHs_cd.fderivWithin hRu (m := ⊤) le_top).clm_apply contDiffOn_const
  have hHss_cd : ContDiffOn ℝ ⊤ Hss R :=
    (hHs_cd.fderivWithin hRu (m := ⊤) le_top).clm_apply contDiffOn_const
  have hHsst_cd : ContDiffOn ℝ ⊤ Hsst R :=
    (hHss_cd.fderivWithin hRu (m := ⊤) le_top).clm_apply contDiffOn_const
  let V : ℝ → E2 := fun t => Hs (0, t)
  let Vt : ℝ → E2 := fun t => Hts (0, t)
  let W : ℝ → E2 := fun t => Hss (0, t)
  let Wt : ℝ → E2 := fun t => Hsst (0, t)
  have hV_nz : V t_nz ≠ 0 := by
    have h_eq : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E2) (fun s => H (s, t_nz)) 0 1 = V t_nz := by
      rw [mfderiv_eq_fderiv]
      have hd : HasDerivAt (fun s => H (s, t_nz)) (V t_nz) 0 :=
        hasDerivAt_s_partial hH (by norm_num : (0 : ℝ) ∈ Set.Ioo (-1) 1) ht_nz
      change deriv (fun s => H (s, t_nz)) 0 = V t_nz
      exact hd.deriv
    rwa [h_eq] at hmf_nz
  have hHs_bdry : ∀ t ∈ ({(0 : ℝ), t₀} : Set ℝ), ∀ s ∈ Set.Icc (-1 : ℝ) 1, Hs (s, t) = 0 := by
    intro t ht s hs
    have ht_icc : t ∈ Set.Icc 0 t₀ := by
      rcases ht with rfl | rfl
      · exact ⟨le_rfl, ht₀_pos.le⟩
      · exact ⟨ht₀_pos.le, le_rfl⟩
    have hconst : ∀ x ∈ Set.Icc (-1 : ℝ) 1, H (x, t) = γCircle σ t := by
      intro x hx
      rcases ht with rfl | rfl
      · exact (hHb x hx).1
      · exact (hHb x hx).2
    have hpt : HasFDerivWithinAt H (fderivWithin ℝ H R (s, t)) R (s, t) :=
      (hH.differentiableOn (by simp) (s, t) ⟨hs, ht_icc⟩).hasFDerivWithinAt
    have hpath : HasDerivWithinAt (fun x : ℝ => (x, t)) ((1 : ℝ), (0 : ℝ)) (Set.Icc (-1) 1) s :=
      (hasDerivWithinAt_id s (Set.Icc (-1) 1)).prodMk (hasDerivWithinAt_const s (Set.Icc (-1) 1) t)
    have hd1 : HasDerivWithinAt (fun x => H (x, t)) (Hs (s, t)) (Set.Icc (-1) 1) s :=
      hpt.comp_hasDerivWithinAt s hpath (fun x hx => Set.mem_prod.mpr ⟨hx, ht_icc⟩)
    have hd2 : HasDerivWithinAt (fun x => H (x, t)) 0 (Set.Icc (-1) 1) s :=
      (hasDerivWithinAt_const s (Set.Icc (-1) 1) (γCircle σ t)).congr
        (fun x hx => hconst x hx) (hconst s hs)
    exact (hd1.derivWithin ((uniqueDiffOn_Icc (by norm_num : (-1 : ℝ) < 1)) s hs)).symm.trans
      (hd2.derivWithin ((uniqueDiffOn_Icc (by norm_num : (-1 : ℝ) < 1)) s hs))
  have hV_end : V 0 = 0 ∧ V t₀ = 0 :=
    ⟨hHs_bdry 0 (by simp) 0 ⟨by norm_num, by norm_num⟩,
      hHs_bdry t₀ (by simp) 0 ⟨by norm_num, by norm_num⟩⟩
  have hW_end_aux : ∀ t ∈ ({(0 : ℝ), t₀} : Set ℝ), W t = 0 := by
    intro t ht
    have ht_icc : t ∈ Set.Icc 0 t₀ := by
      rcases ht with rfl | rfl
      · exact ⟨le_rfl, ht₀_pos.le⟩
      · exact ⟨ht₀_pos.le, le_rfl⟩
    have hpt : HasFDerivWithinAt Hs (fderivWithin ℝ Hs R (0, t)) R (0, t) :=
      (hHs_cd.differentiableOn (by simp) (0, t) ⟨⟨by norm_num, by norm_num⟩, ht_icc⟩).hasFDerivWithinAt
    have hpath : HasDerivWithinAt (fun x : ℝ => (x, t)) ((1 : ℝ), (0 : ℝ)) (Set.Icc (-1) 1) 0 :=
      (hasDerivWithinAt_id (0 : ℝ) (Set.Icc (-1) 1)).prodMk
        (hasDerivWithinAt_const (0 : ℝ) (Set.Icc (-1) 1) t)
    have hd1 := hpt.comp_hasDerivWithinAt 0 hpath (fun x hx => Set.mem_prod.mpr ⟨hx, ht_icc⟩)
    have hd2 : HasDerivWithinAt (fun x => Hs (x, t)) 0 (Set.Icc (-1) 1) 0 :=
      (hasDerivWithinAt_const (0 : ℝ) (Set.Icc (-1) 1) (0 : E2)).congr
        (fun x hx => hHs_bdry t ht x hx) (hHs_bdry t ht 0 ⟨by norm_num, by norm_num⟩)
    exact (hd1.derivWithin ((uniqueDiffOn_Icc (by norm_num : (-1 : ℝ) < 1)) 0 ⟨by norm_num, by norm_num⟩)).symm.trans
      (hd2.derivWithin ((uniqueDiffOn_Icc (by norm_num : (-1 : ℝ) < 1)) 0 ⟨by norm_num, by norm_num⟩))
  have hW_end : W 0 = 0 ∧ W t₀ = 0 := ⟨hW_end_aux 0 (by simp), hW_end_aux t₀ (by simp)⟩
  have hV_deriv : ∀ t ∈ Set.Ioo 0 t₀, HasDerivAt V (Vt t) t := by
    intro t ht
    have hpt : HasFDerivWithinAt Hs (fderivWithin ℝ Hs R (0, t)) R (0, t) :=
      (hHs_cd.differentiableOn (by simp) (0, t)
        ⟨⟨by norm_num, by norm_num⟩, Set.Ioo_subset_Icc_self ht⟩).hasFDerivWithinAt
    have hpath : HasDerivWithinAt (fun u : ℝ => ((0 : ℝ), u)) ((0 : ℝ), (1 : ℝ)) (Set.Icc 0 t₀) t :=
      (hasDerivWithinAt_const t (Set.Icc 0 t₀) (0 : ℝ)).prodMk (hasDerivWithinAt_id t (Set.Icc 0 t₀))
    have hd := hpt.comp_hasDerivWithinAt t hpath (fun u hu => Set.mem_prod.mpr ⟨⟨by norm_num, by norm_num⟩, hu⟩)
    exact hd.hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  have hW_deriv : ∀ t ∈ Set.Ioo 0 t₀, HasDerivAt W (Wt t) t := by
    intro t ht
    have hpt : HasFDerivWithinAt Hss (fderivWithin ℝ Hss R (0, t)) R (0, t) :=
      (hHss_cd.differentiableOn (by simp) (0, t)
        ⟨⟨by norm_num, by norm_num⟩, Set.Ioo_subset_Icc_self ht⟩).hasFDerivWithinAt
    have hpath : HasDerivWithinAt (fun u : ℝ => ((0 : ℝ), u)) ((0 : ℝ), (1 : ℝ)) (Set.Icc 0 t₀) t :=
      (hasDerivWithinAt_const t (Set.Icc 0 t₀) (0 : ℝ)).prodMk (hasDerivWithinAt_id t (Set.Icc 0 t₀))
    have hd := hpt.comp_hasDerivWithinAt t hpath (fun u hu => Set.mem_prod.mpr ⟨⟨by norm_num, by norm_num⟩, hu⟩)
    exact hd.hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  have hV_cont : ContinuousOn V (Set.Icc 0 t₀) :=
    hHs_cd.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      fun t ht => ⟨⟨by norm_num, by norm_num⟩, ht⟩
  have hVt_cont : ContinuousOn Vt (Set.Icc 0 t₀) :=
    hHts_cd.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      fun t ht => ⟨⟨by norm_num, by norm_num⟩, ht⟩
  have hW_cont : ContinuousOn W (Set.Icc 0 t₀) :=
    hHss_cd.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      fun t ht => ⟨⟨by norm_num, by norm_num⟩, ht⟩
  have hWt_cont : ContinuousOn Wt (Set.Icc 0 t₀) :=
    hHsst_cd.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      fun t ht => ⟨⟨by norm_num, by norm_num⟩, ht⟩
  rw [second_deriv_energy_eq ht₀_pos hH] at hE''_le
  have h_ae_eq : ∀ᵐ t : ℝ ∂MeasureTheory.volume,
      t ∈ Set.uIoc 0 t₀ →
        secondVarIntegrand H t₀ (0, t) = secondVarVal σ t (V t) (Vt t) (W t) (Wt t) := by
    have hne : ∀ᵐ t : ℝ ∂MeasureTheory.volume, t ≠ t₀ := by
      rw [MeasureTheory.ae_iff]
      simp
    filter_upwards [hne] with t htb ht_uIoc
    rw [Set.uIoc_of_le ht₀_pos.le] at ht_uIoc
    have ht : t ∈ Set.Ioo 0 t₀ := ⟨ht_uIoc.1, lt_of_le_of_ne ht_uIoc.2 htb⟩
    have ht_icc : t ∈ Set.Icc 0 t₀ := Set.Ioo_subset_Icc_self ht
    have hH0t : H (0, t) = γCircle σ t := hH0 t ht_icc
    have hHt0t : fderivWithin ℝ H R (0, t) (0, 1) = (σ * Real.pi) • circleTan (σ * Real.pi * t) :=
      hasDerivWithinAt_curve_zero ht₀_pos hH hH0 t ht_icc
    have hHtss_eq : Htss (0, t) = Wt t :=
      fderivWithin_swap_interior hHs_cd (by norm_num : (0 : ℝ) ∈ Set.Ioo (-1) 1) ht
    have h_inner_γ : inner ℝ (γCircle σ t) (γCircle σ t) = 1 := by
      rw [real_inner_self_eq_norm_sq]
      exact circlePt_norm_sq (σ * Real.pi * t)
    have h_inner_Ht : inner ℝ ((σ * Real.pi) • circleTan (σ * Real.pi * t))
        ((σ * Real.pi) • circleTan (σ * Real.pi * t)) = Real.pi ^ 2 := by
      rw [real_inner_self_eq_norm_sq, norm_smul, mul_pow, circleTan_norm_sq, mul_one,
        Real.norm_eq_abs, sq_abs]
      calc (σ * Real.pi) ^ 2 = σ ^ 2 * Real.pi ^ 2 := by ring
        _ = Real.pi ^ 2 := by rw [hσ, one_mul]
    unfold secondVarIntegrand secondVarVal
    dsimp only [V, Vt, W, Wt, Hs, Hts, Hss, Htss, Hsst] at hHtss_eq ⊢
    change 2 * fConf'' (inner ℝ (H (0, t)) (H (0, t))) *
          (inner ℝ (H (0, t)) (fderivWithin ℝ H R (0, t) (1, 0))) ^ 2 *
          inner ℝ (fderivWithin ℝ H R (0, t) (0, 1)) (fderivWithin ℝ H R (0, t) (0, 1)) +
        fConf' (inner ℝ (H (0, t)) (H (0, t))) *
          (inner ℝ (fderivWithin ℝ H R (0, t) (1, 0)) (fderivWithin ℝ H R (0, t) (1, 0)) +
            inner ℝ (H (0, t)) (fderivWithin ℝ (fun q => fderivWithin ℝ H R q (1, 0)) R (0, t) (1, 0))) *
          inner ℝ (fderivWithin ℝ H R (0, t) (0, 1)) (fderivWithin ℝ H R (0, t) (0, 1)) +
        4 * fConf' (inner ℝ (H (0, t)) (H (0, t))) *
          inner ℝ (H (0, t)) (fderivWithin ℝ H R (0, t) (1, 0)) *
          inner ℝ (fderivWithin ℝ H R (0, t) (0, 1))
            (fderivWithin ℝ (fun q => fderivWithin ℝ H R q (1, 0)) R (0, t) (0, 1)) +
        fConf (inner ℝ (H (0, t)) (H (0, t))) *
          (inner ℝ (fderivWithin ℝ (fun q => fderivWithin ℝ H R q (1, 0)) R (0, t) (0, 1))
              (fderivWithin ℝ (fun q => fderivWithin ℝ H R q (1, 0)) R (0, t) (0, 1)) +
            inner ℝ (fderivWithin ℝ H R (0, t) (0, 1))
              (fderivWithin ℝ (fun q => fderivWithin ℝ (fun q' => fderivWithin ℝ H R q' (1, 0)) R q (0, 1))
                R (0, t) (1, 0))) = _
    rw [hH0t, hHt0t, hHtss_eq, h_inner_γ, h_inner_Ht]
  rw [intervalIntegral.integral_congr_ae h_ae_eq] at hE''_le
  exact not_hasConjugatePoint_core hσ ht₀_pos ht_nz hV_nz hV_end hW_end
    hV_deriv hW_deriv hV_cont hVt_cont hW_cont hWt_cont hE''_le

lemma contMDiffOn_prod_of_contDiffOn {R : Set (ℝ × ℝ)} {H : ℝ × ℝ → E2}
    (hH : ContDiffOn ℝ ⊤ H R) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, E2) ⊤ H R := by
  rw [contMDiffOn_iff]
  refine ⟨hH.continuousOn, fun x y => ?_⟩
  have hsimp_prod : (extChartAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) x).symm = PartialEquiv.refl (ℝ × ℝ) := by
    ext p <;> simp [extChartAt, OpenPartialHomeomorph.extend, chartAt_self_eq,
      OpenPartialHomeomorph.refl_prod_refl, modelWithCorners_prod_toPartialEquiv,
      modelWithCornersSelf_partialEquiv, PartialEquiv.refl_prod_refl]
  have hsimp_E2 : (extChartAt 𝓘(ℝ, E2) y) = PartialEquiv.refl E2 := by
    ext z <;> simp [extChartAt, OpenPartialHomeomorph.extend, chartAt_self_eq,
      modelWithCornersSelf_partialEquiv]
  have hsimp_prod_fwd : (extChartAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) x) = PartialEquiv.refl (ℝ × ℝ) := by
    ext p <;> simp [extChartAt, OpenPartialHomeomorph.extend, chartAt_self_eq,
      OpenPartialHomeomorph.refl_prod_refl, modelWithCorners_prod_toPartialEquiv,
      modelWithCornersSelf_partialEquiv, PartialEquiv.refl_prod_refl]
  rw [hsimp_prod, hsimp_E2, hsimp_prod_fwd]
  simp only [PartialEquiv.refl_coe, PartialEquiv.refl_source, PartialEquiv.refl_target,
    Set.preimage_id, Set.univ_inter, Function.comp_id, Function.id_comp]
  exact hH.mono Set.inter_subset_left

lemma curveEnergy_γCircle (σ : ℝ) (hσ : σ ^ 2 = 1) :
    curveEnergy E2 E2 gMetric (γCircle σ) 0 1 = (5 / 4 : ℝ) * Real.pi ^ 2 := by
  unfold curveEnergy
  have hcongr : EqOn
      (fun t => gMetric.g (γCircle σ t)
        (curveVelocityWithin (γCircle σ) (Set.uIcc 0 1) t)
        (curveVelocityWithin (γCircle σ) (Set.uIcc 0 1) t))
      (fun _ => (5 / 2 : ℝ) * Real.pi ^ 2) (Set.uIcc 0 1) := by
    intro t ht
    have ht' : t ∈ Set.Icc (0 : ℝ) 1 := by rwa [Set.uIcc_of_le (by norm_num)] at ht
    have hvel : (curveVelocityWithin (E := E2) (γCircle σ) (Set.uIcc 0 1) t : E2) =
        (σ * Real.pi) • circleTan (σ * Real.pi * t) := by
      rw [curveVelocityWithin_eq_derivWithin, Set.uIcc_of_le (by norm_num)]
      exact ((hasDerivAt_γCircle σ t).hasDerivWithinAt).derivWithin
        ((uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 1)) t ht')
    simp only [gMetric, gMetricFun, LinearMap.coe_mk, AddHom.coe_mk, hvel]
    unfold γCircle
    rw [circlePt_norm_sq, fConf_one, real_inner_self_eq_norm_sq, norm_smul, mul_pow,
      circleTan_norm_sq, mul_one, Real.norm_eq_abs, sq_abs]
    calc (5 / 2 : ℝ) * (σ * Real.pi) ^ 2 = (5 / 2 : ℝ) * (σ ^ 2 * Real.pi ^ 2) := by ring
      _ = (5 / 2 : ℝ) * Real.pi ^ 2 := by rw [hσ, one_mul]
  rw [intervalIntegral.integral_congr hcongr]
  simp
  ring

lemma inner_e0Vec (x : E2) : inner ℝ e0Vec x = x 0 := by
  rw [PiLp.inner_apply]
  simp [e0Vec, Fin.sum_univ_two]

lemma inner_e1Vec (x : E2) : inner ℝ e1Vec x = x 1 := by
  rw [PiLp.inner_apply]
  simp [e1Vec, Fin.sum_univ_two]

lemma derivWithin_curve_Icc01_hasDerivAt {η : ℝ → E2}
    (hη_cd : ContDiffOn ℝ ⊤ η (Set.Icc 0 1)) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt η (derivWithin η (Set.Icc 0 1) t) t := by
  have hdiff := (hη_cd.differentiableOn (by simp)) t (Set.Ioo_subset_Icc_self ht)
  exact hdiff.hasDerivWithinAt.hasDerivAt (Icc_mem_nhds ht.1 ht.2)

lemma derivWithin_curve_Icc01_cont {η : ℝ → E2}
    (hη_cd : ContDiffOn ℝ ⊤ η (Set.Icc 0 1)) :
    ContinuousOn (fun t => derivWithin η (Set.Icc 0 1) t) (Set.Icc 0 1) := by
  have hf : ContDiffOn ℝ 1 (fderivWithin ℝ η (Set.Icc 0 1)) (Set.Icc 0 1) :=
    hη_cd.fderivWithin (uniqueDiffOn_Icc (by norm_num)) (by simp)
  exact hf.continuousOn.clm_apply continuousOn_const

lemma geodesic_variation_speed_const {Γ : ℝ × ℝ → E2}
    (hΓ : IsGeodesicVariation E2 E2 gMetric γ₁ γ₂ Γ) :
    ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      fConf (‖Γ (s, t)‖ ^ 2) * ‖derivWithin (fun u => Γ (s, u)) (Set.Icc 0 1) t‖ ^ 2 =
        (5 / 2 : ℝ) * Real.pi ^ 2 := by
  rcases hΓ with ⟨hΓ_m, hΓ_geo, hΓ_bdry, hΓ_ends⟩
  have hΓ_cd : ContDiffOn ℝ ⊤ Γ (Set.Icc 0 1 ×ˢ Set.Icc 0 1) :=
    contDiffOn_of_contMDiffOn_prod hΓ_m
  let R : Set (ℝ × ℝ) := Set.Icc 0 1 ×ˢ Set.Icc 0 1
  have hRu : UniqueDiffOn ℝ R := (uniqueDiffOn_Icc (by norm_num)).prod (uniqueDiffOn_Icc (by norm_num))
  let Γt : ℝ × ℝ → E2 := fun p => fderivWithin ℝ Γ R p (0, 1)
  have hΓt_cd : ContDiffOn ℝ ⊤ Γt R :=
    (hΓ_cd.fderivWithin hRu (m := ⊤) le_top).clm_apply contDiffOn_const
  let Fp : ℝ × ℝ → ℝ := fun p =>
    (1 / 2 : ℝ) * (fConf (inner ℝ (Γ p) (Γ p)) * inner ℝ (Γt p) (Γt p))
  have hFp_cont : ContinuousOn Fp R :=
    (continuousOn_const (c := (1 / 2 : ℝ))).mul
      ((contDiff_fConf.continuous.comp_continuousOn
        (hΓ_cd.continuousOn.inner hΓ_cd.continuousOn)).mul
        (hΓt_cd.continuousOn.inner hΓt_cd.continuousOn))
  let E : ℝ → ℝ := fun s => curveEnergy E2 E2 gMetric (fun t => Γ (s, t)) 0 1
  have h_vel_eq : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (curveVelocityWithin (E := E2) (fun u => Γ (s, u)) (Set.uIcc 0 1) t : E2) = Γt (s, t) := by
    intro s hs t ht
    rw [curveVelocityWithin_eq_derivWithin, Set.uIcc_of_le (by norm_num)]
    have hpt : HasFDerivWithinAt Γ (fderivWithin ℝ Γ R (s, t)) R (s, t) :=
      (hΓ_cd.differentiableOn (by simp) (s, t) ⟨hs, ht⟩).hasFDerivWithinAt
    have hpath : HasDerivWithinAt (fun u : ℝ => (s, u)) ((0 : ℝ), (1 : ℝ)) (Set.Icc 0 1) t :=
      (hasDerivWithinAt_const t (Set.Icc 0 1) s).prodMk (hasDerivWithinAt_id t (Set.Icc 0 1))
    exact (hpt.comp_hasDerivWithinAt t hpath (fun u hu => Set.mem_prod.mpr ⟨hs, hu⟩)).derivWithin
      ((uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 1)) t ht)
  have hE_eq : ∀ s ∈ Set.Icc (0 : ℝ) 1, E s = ∫ t in (0 : ℝ)..1, Fp (s, t) := by
    intro s hs
    unfold E curveEnergy
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le (by norm_num)] at ht
    have hvel := h_vel_eq s hs t ht
    dsimp [gMetric, gMetricFun, Fp]
    rw [hvel, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  have hE_cont : ContinuousOn E (Set.Icc 0 1) := by
    have hFp_uc : UniformContinuousOn Fp R :=
      (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hFp_cont
    rw [Metric.continuousOn_iff]
    intro s₀ hs₀ ε hε
    obtain ⟨δ, hδ, hδ_prop⟩ := Metric.uniformContinuousOn_iff.mp hFp_uc (ε / 2) (half_pos hε)
    refine ⟨δ, hδ, fun s hs hdist => ?_⟩
    rw [hE_eq s hs, hE_eq s₀ hs₀, Real.dist_eq]
    have h_int_s : IntervalIntegrable (fun t => Fp (s, t)) MeasureTheory.volume 0 1 :=
      (hFp_cont.comp (continuous_const.prodMk continuous_id).continuousOn
        fun t ht => ⟨hs, ht⟩).intervalIntegrable_of_Icc (by norm_num)
    have h_int_s₀ : IntervalIntegrable (fun t => Fp (s₀, t)) MeasureTheory.volume 0 1 :=
      (hFp_cont.comp (continuous_const.prodMk continuous_id).continuousOn
        fun t ht => ⟨hs₀, ht⟩).intervalIntegrable_of_Icc (by norm_num)
    rw [← intervalIntegral.integral_sub h_int_s h_int_s₀]
    have h_pt_bound : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖Fp (s, t) - Fp (s₀, t)‖ ≤ ε / 2 := by
      intro t ht
      have hdist_prod : dist (s, t) (s₀, t) < δ := by
        rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
        exact hdist
      have hd := hδ_prop (s, t) ⟨hs, ht⟩ (s₀, t) ⟨hs₀, ht⟩ hdist_prod
      rw [Real.dist_eq] at hd
      exact le_of_lt hd
    have h_norm_int : IntervalIntegrable (fun t => ‖Fp (s, t) - Fp (s₀, t)‖) MeasureTheory.volume 0 1 :=
      (h_int_s.sub h_int_s₀).norm
    calc ‖∫ t in (0 : ℝ)..1, (Fp (s, t) - Fp (s₀, t))‖
        ≤ ∫ t in (0 : ℝ)..1, ‖Fp (s, t) - Fp (s₀, t)‖ :=
          intervalIntegral.norm_integral_le_integral_norm (by norm_num)
      _ ≤ ∫ t in (0 : ℝ)..1, (ε / 2 : ℝ) :=
          intervalIntegral.integral_mono_on (by norm_num) h_norm_int intervalIntegrable_const h_pt_bound
      _ = ε / 2 := by simp
      _ < ε := half_lt_self hε
  have hE_deriv : ∀ s₀ ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt E 0 s₀ := by
    intro s₀ hs₀
    let δ : ℝ := min s₀ (1 - s₀)
    have hδ_pos : 0 < δ := lt_min hs₀.1 (sub_pos.mpr hs₀.2)
    let H : ℝ × ℝ → E2 := fun p => Γ (s₀ + δ * p.1, p.2)
    have hH_maps : Set.MapsTo (fun p : ℝ × ℝ => (s₀ + δ * p.1, p.2))
        (Set.Icc (-1) 1 ×ˢ Set.Icc 0 1) R := by
      intro p hp
      rcases hp with ⟨hp1, hp2⟩
      have h1 : δ ≤ s₀ := min_le_left _ _
      have h2 : δ ≤ 1 - s₀ := min_le_right _ _
      have hmul1 : -δ ≤ δ * p.1 := by nlinarith [hp1.1, hδ_pos]
      have hmul2 : δ * p.1 ≤ δ := by nlinarith [hp1.2, hδ_pos]
      exact ⟨⟨by linarith, by linarith⟩, hp2⟩
    have hH_cd : ContDiffOn ℝ ⊤ H (Set.Icc (-1) 1 ×ˢ Set.Icc 0 1) :=
      hΓ_cd.comp ((contDiff_const.add (contDiff_const.mul contDiff_fst)).prodMk contDiff_snd).contDiffOn
        hH_maps
    have hH_m : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, E2) ⊤ H (Set.Icc (-1) 1 ×ˢ Set.Icc 0 1) :=
      contMDiffOn_prod_of_contDiffOn hH_cd
    have hgeo := (hΓ_geo s₀ (Set.Ioo_subset_Icc_self hs₀)).2.2 H hH_m
      (fun t _ => by dsimp [H]; rw [mul_zero, add_zero])
      (fun u hu => by
        have hsu : s₀ + δ * u ∈ Set.Icc (0 : ℝ) 1 :=
          (hH_maps (x := (u, 0)) ⟨hu, ⟨by norm_num, by norm_num⟩⟩).1
        have hs₀_icc : s₀ ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hs₀
        refine ⟨?_, ?_⟩
        · dsimp [H]
          exact (hΓ_bdry (s₀ + δ * u) hsu).1.trans (hΓ_bdry s₀ hs₀_icc).1.symm
        · dsimp [H]
          exact (hΓ_bdry (s₀ + δ * u) hsu).2.trans (hΓ_bdry s₀ hs₀_icc).2.symm)
    have hg : HasDerivAt (fun s : ℝ => (s - s₀) / δ) δ⁻¹ s₀ := by
      refine (((hasDerivAt_id' s₀).sub_const s₀).div_const δ).congr_deriv ?_
      ring
    have hg0 : (s₀ - s₀) / δ = 0 := by simp
    have hgeo' : HasDerivAt (fun u : ℝ => E (s₀ + δ * u)) 0 ((s₀ - s₀) / δ) := by
      rw [hg0]
      exact hgeo
    have hcomp : HasDerivAt ((fun u : ℝ => E (s₀ + δ * u)) ∘ (fun s : ℝ => (s - s₀) / δ)) (0 * δ⁻¹) s₀ :=
      hgeo'.comp s₀ hg
    have heq : ((fun u : ℝ => E (s₀ + δ * u)) ∘ (fun s : ℝ => (s - s₀) / δ)) = E := by
      ext s
      dsimp only [Function.comp_def]
      have hdiv : s₀ + δ * ((s - s₀) / δ) = s := by field_simp [hδ_pos.ne']; ring
      rw [hdiv]
    rw [heq, zero_mul] at hcomp
    exact hcomp
  have hE0 : E 0 = (5 / 4 : ℝ) * Real.pi ^ 2 := by
    rw [← curveEnergy_γCircle 1 (by norm_num)]
    unfold E curveEnergy
    congr 1
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le (by norm_num)] at ht
    have h_pt_eq : Γ (0, t) = γ₁ t := (hΓ_ends t ht).1
    have hvel_eq : curveVelocityWithin (E := E2) (fun u => Γ (0, u)) (Set.uIcc 0 1) t =
        curveVelocityWithin (E := E2) γ₁ (Set.uIcc 0 1) t := by
      rw [curveVelocityWithin_eq_derivWithin, curveVelocityWithin_eq_derivWithin,
        Set.uIcc_of_le (by norm_num)]
      have hcd0 : ContDiffOn ℝ ⊤ (fun u => Γ (0, u)) (Set.Icc 0 1) :=
        hΓ_cd.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun u hu => ⟨⟨by norm_num, by norm_num⟩, hu⟩
      have hd1 := (hcd0.differentiableOn (by simp) t ht).hasDerivWithinAt
      have hd2 := hd1.congr (fun u hu => (hΓ_ends u hu).1.symm) h_pt_eq.symm
      exact (hd1.derivWithin ((uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 1)) t ht)).trans
        (hd2.derivWithin ((uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 1)) t ht)).symm
    dsimp only
    rw [h_pt_eq, hvel_eq]
    rfl
  have hE_const : ∀ s ∈ Set.Icc (0 : ℝ) 1, E s = (5 / 4 : ℝ) * Real.pi ^ 2 := by
    intro s hs
    rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
    · exact hE0
    · have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
        hs_pos.le (hE_cont.mono (Set.Icc_subset_Icc le_rfl hs.2))
        (fun u hu => hE_deriv u ⟨hu.1, hu.2.trans_le hs.2⟩)
        intervalIntegrable_const
      simp only [intervalIntegral.integral_zero] at hint
      linarith only [hint, hE0]
  intro s hs
  obtain ⟨c, hc⟩ := (hΓ_geo s hs).2.1
  have hEc : E s = c / 2 := by
    unfold E curveEnergy
    have hcongr : EqOn
        (fun t => gMetric.g (Γ (s, t))
          (curveVelocityWithin (fun u => Γ (s, u)) (Set.uIcc 0 1) t)
          (curveVelocityWithin (fun u => Γ (s, u)) (Set.uIcc 0 1) t))
        (fun _ => c) (Set.uIcc 0 1) := by
      intro t ht
      rw [Set.uIcc_of_le (by norm_num)] at ht ⊢
      exact hc t ht
    rw [intervalIntegral.integral_congr hcongr]
    simp
    ring
  have hc_val : c = (5 / 2 : ℝ) * Real.pi ^ 2 := by
    have hs_eq := hE_const s hs
    linarith only [hs_eq, hEc]
  intro t ht
  have hct := hc t ht
  have hvel := h_vel_eq s hs t ht
  have hvel_icc : (curveVelocityWithin (E := E2) (fun u => Γ (s, u)) (Set.Icc 0 1) t : E2) =
      derivWithin (fun u => Γ (s, u)) (Set.Icc 0 1) t := by
    rw [curveVelocityWithin_eq_derivWithin]
  simp only [gMetric, gMetricFun, LinearMap.coe_mk, AddHom.coe_mk, hvel_icc,
    real_inner_self_eq_norm_sq] at hct
  linarith only [hct, hc_val]

lemma fConf_ge_225_of_norm_le {x : E2} (hx : ‖x‖ ≤ 3 / 4) :
    (225 : ℝ) ≤ fConf (‖x‖ ^ 2) := by
  set u : ℝ := ‖x‖ ^ 2
  have hu0 : 0 ≤ u := sq_nonneg _
  have hu1 : u ≤ 9 / 16 := by nlinarith [norm_nonneg x, hx]
  have hden : 0 < 1 + u ^ 2 := by positivity
  have hfrac : (225 : ℝ) ≤ 2500 * (1 - u) ^ 2 / (1 + u ^ 2) := by
    rw [le_div_iff₀ hden]
    nlinarith [hu0, hu1]
  unfold fConf
  have h1 : 0 ≤ 9 / (1 + 5 * u ^ 2) := by positivity
  linarith only [h1, hfrac]

lemma norm_gt_half_of_speed {η : ℝ → E2} (hη_cd : ContDiffOn ℝ ⊤ η (Set.Icc 0 1))
    (hη0 : η 0 = e0Vec) (hη1 : η 1 = -e0Vec)
    (h_spd : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      fConf (‖η t‖ ^ 2) * ‖derivWithin η (Set.Icc 0 1) t‖ ^ 2 = (5 / 2 : ℝ) * Real.pi ^ 2) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, (1 / 2 : ℝ) < ‖η t‖ := by
  intro t_star ht_star
  by_contra hle
  push Not at hle
  have hnorm_e0_sq : ‖e0Vec‖ ^ 2 = 1 := by
    simpa [circlePt] using circlePt_norm_sq 0
  have hnorm_e0 : ‖e0Vec‖ = 1 := by nlinarith [norm_nonneg e0Vec, hnorm_e0_sq]
  let S₁ : Set ℝ := Set.Icc 0 t_star ∩ (fun t => ‖η t‖) ⁻¹' Set.Ici (3 / 4)
  have hS₁_closed : IsClosed S₁ :=
    (hη_cd.continuousOn.norm.mono (fun u hu => ⟨hu.1, hu.2.trans ht_star.2⟩)).preimage_isClosed_of_isClosed
      isClosed_Icc isClosed_Ici
  have h0_S₁ : (0 : ℝ) ∈ S₁ :=
    ⟨⟨le_rfl, ht_star.1⟩, by show (3 / 4 : ℝ) ≤ ‖η 0‖; rw [hη0, hnorm_e0]; norm_num⟩
  have hS₁_bdd : BddAbove S₁ := ⟨t_star, fun u hu => hu.1.2⟩
  let a : ℝ := sSup S₁
  have ha_S₁ : a ∈ S₁ := hS₁_closed.csSup_mem ⟨0, h0_S₁⟩ hS₁_bdd
  have hat_lt : a < t_star := by
    refine lt_of_le_of_ne ha_S₁.1.2 fun heq => ?_
    have h1 : (3 / 4 : ℝ) ≤ ‖η a‖ := ha_S₁.2
    rw [heq] at h1
    linarith only [h1, hle]
  let S₂ : Set ℝ := Set.Icc t_star 1 ∩ (fun t => ‖η t‖) ⁻¹' Set.Ici (3 / 4)
  have hS₂_closed : IsClosed S₂ :=
    (hη_cd.continuousOn.norm.mono (fun u hu => ⟨ht_star.1.trans hu.1, hu.2⟩)).preimage_isClosed_of_isClosed
      isClosed_Icc isClosed_Ici
  have h1_S₂ : (1 : ℝ) ∈ S₂ :=
    ⟨⟨ht_star.2, le_rfl⟩, by show (3 / 4 : ℝ) ≤ ‖η 1‖; rw [hη1, norm_neg, hnorm_e0]; norm_num⟩
  have hS₂_bdd : BddBelow S₂ := ⟨t_star, fun u hu => hu.1.1⟩
  let b : ℝ := sInf S₂
  have hb_S₂ : b ∈ S₂ := hS₂_closed.csInf_mem ⟨1, h1_S₂⟩ hS₂_bdd
  have htb_lt : t_star < b := by
    refine lt_of_le_of_ne hb_S₂.1.1 fun heq => ?_
    have h1 : (3 / 4 : ℝ) ≤ ‖η b‖ := hb_S₂.2
    rw [← heq] at h1
    linarith only [h1, hle]
  have h_deriv_bd : ∀ u ∈ Set.Icc (0 : ℝ) 1, ‖η u‖ ≤ 3 / 4 →
      ‖derivWithin η (Set.Icc 0 1) u‖ ≤ 1 / 3 := by
    intro u hu hnu
    have h225 := fConf_ge_225_of_norm_le hnu
    have hsu := h_spd u hu
    have hpi : Real.pi ^ 2 < (3.15 : ℝ) ^ 2 := by
      have hp := Real.pi_lt_d2
      nlinarith [Real.pi_pos]
    have hsq : ‖derivWithin η (Set.Icc 0 1) u‖ ^ 2 < (1 / 3 : ℝ) ^ 2 := by
      nlinarith [sq_nonneg ‖derivWithin η (Set.Icc 0 1) u‖, h225, hsu, hpi]
    nlinarith [norm_nonneg (derivWithin η (Set.Icc 0 1) u), hsq]
  have h_diff_cont := derivWithin_curve_Icc01_cont hη_cd
  have h_seg1 : (1 / 4 : ℝ) ≤ (t_star - a) * (1 / 3) := by
    have hdiff : (1 / 4 : ℝ) ≤ ‖η t_star - η a‖ := by
      have h1 : ‖η a‖ - ‖η t_star‖ ≤ ‖η a - η t_star‖ := norm_sub_norm_le _ _
      rw [norm_sub_rev] at h1
      have ha_ge : (3 / 4 : ℝ) ≤ ‖η a‖ := ha_S₁.2
      linarith only [h1, ha_ge, hle]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hat_lt.le
      (hη_cd.continuousOn.mono fun u hu => ⟨ha_S₁.1.1.trans hu.1, hu.2.trans ht_star.2⟩)
      (fun u hu => derivWithin_curve_Icc01_hasDerivAt hη_cd
        ⟨lt_of_le_of_lt ha_S₁.1.1 hu.1, lt_of_lt_of_le hu.2 ht_star.2⟩)
      ((h_diff_cont.mono fun u hu => ⟨ha_S₁.1.1.trans hu.1, hu.2.trans ht_star.2⟩).intervalIntegrable_of_Icc
        hat_lt.le)
    have h_ae : ∀ᵐ u : ℝ ∂MeasureTheory.volume, u ∈ Set.Icc a t_star →
        ‖derivWithin η (Set.Icc 0 1) u‖ ≤ 1 / 3 := by
      have hne : ∀ᵐ u : ℝ ∂MeasureTheory.volume, u ≠ a := by rw [MeasureTheory.ae_iff]; simp
      filter_upwards [hne] with u hua ht_u
      have hau : a < u := lt_of_le_of_ne ht_u.1 hua.symm
      have hu_lt : ‖η u‖ ≤ 3 / 4 := by
        by_contra hgt
        push Not at hgt
        have hu_S₁ : u ∈ S₁ := ⟨⟨ha_S₁.1.1.trans ht_u.1, ht_u.2⟩, hgt.le⟩
        exact (not_le_of_gt hau) (le_csSup hS₁_bdd hu_S₁)
      exact h_deriv_bd u ⟨ha_S₁.1.1.trans ht_u.1, ht_u.2.trans ht_star.2⟩ hu_lt
    have h_mono := intervalIntegral.integral_mono_ae_restrict hat_lt.le
      ((h_diff_cont.mono fun u hu => ⟨ha_S₁.1.1.trans hu.1, hu.2.trans ht_star.2⟩).norm.intervalIntegrable_of_Icc
        hat_lt.le)
      (intervalIntegrable_const (μ := MeasureTheory.volume) (c := (1 / 3 : ℝ)))
      ((MeasureTheory.ae_restrict_iff' measurableSet_Icc).mpr h_ae)
    have hnorm_le := intervalIntegral.norm_integral_le_integral_norm
      (f := fun u => derivWithin η (Set.Icc 0 1) u) (a := a) (b := t_star)
      (μ := MeasureTheory.volume) hat_lt.le
    rw [hftc] at hnorm_le
    simp only [intervalIntegral.integral_const, smul_eq_mul] at h_mono
    linarith only [hdiff, hnorm_le, h_mono]
  have h_seg2 : (1 / 4 : ℝ) ≤ (b - t_star) * (1 / 3) := by
    have hdiff : (1 / 4 : ℝ) ≤ ‖η b - η t_star‖ := by
      have h1 : ‖η b‖ - ‖η t_star‖ ≤ ‖η b - η t_star‖ := norm_sub_norm_le _ _
      have hb_ge : (3 / 4 : ℝ) ≤ ‖η b‖ := hb_S₂.2
      linarith only [h1, hb_ge, hle]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le htb_lt.le
      (hη_cd.continuousOn.mono fun u hu => ⟨ht_star.1.trans hu.1, hu.2.trans hb_S₂.1.2⟩)
      (fun u hu => derivWithin_curve_Icc01_hasDerivAt hη_cd
        ⟨lt_of_le_of_lt ht_star.1 hu.1, lt_of_lt_of_le hu.2 hb_S₂.1.2⟩)
      ((h_diff_cont.mono fun u hu => ⟨ht_star.1.trans hu.1, hu.2.trans hb_S₂.1.2⟩).intervalIntegrable_of_Icc
        htb_lt.le)
    have h_ae : ∀ᵐ u : ℝ ∂MeasureTheory.volume, u ∈ Set.Icc t_star b →
        ‖derivWithin η (Set.Icc 0 1) u‖ ≤ 1 / 3 := by
      have hne : ∀ᵐ u : ℝ ∂MeasureTheory.volume, u ≠ b := by rw [MeasureTheory.ae_iff]; simp
      filter_upwards [hne] with u hub ht_u
      have hub_lt : u < b := lt_of_le_of_ne ht_u.2 hub
      have hu_lt : ‖η u‖ ≤ 3 / 4 := by
        by_contra hgt
        push Not at hgt
        have hu_S₂ : u ∈ S₂ := ⟨⟨ht_u.1, ht_u.2.trans hb_S₂.1.2⟩, hgt.le⟩
        exact (not_le_of_gt hub_lt) (csInf_le hS₂_bdd hu_S₂)
      exact h_deriv_bd u ⟨ht_star.1.trans ht_u.1, ht_u.2.trans hb_S₂.1.2⟩ hu_lt
    have h_mono := intervalIntegral.integral_mono_ae_restrict htb_lt.le
      ((h_diff_cont.mono fun u hu => ⟨ht_star.1.trans hu.1, hu.2.trans hb_S₂.1.2⟩).norm.intervalIntegrable_of_Icc
        htb_lt.le)
      (intervalIntegrable_const (μ := MeasureTheory.volume) (c := (1 / 3 : ℝ)))
      ((MeasureTheory.ae_restrict_iff' measurableSet_Icc).mpr h_ae)
    have hnorm_le := intervalIntegral.norm_integral_le_integral_norm
      (f := fun u => derivWithin η (Set.Icc 0 1) u) (a := t_star) (b := b)
      (μ := MeasureTheory.volume) htb_lt.le
    rw [hftc] at hnorm_le
    simp only [intervalIntegral.integral_const, smul_eq_mul] at h_mono
    linarith only [hdiff, hnorm_le, h_mono]
  linarith only [h_seg1, h_seg2, ha_S₁.1.1, hb_S₂.1.2]

lemma s_mul_fConf_ge_and_eq_one {s : ℝ} (hs : (1 / 4 : ℝ) ≤ s) :
    (5 / 2 : ℝ) ≤ s * fConf s ∧ (s * fConf s = (5 / 2 : ℝ) → s = 1) := by
  by_cases hs_half : s < 1 / 2
  · have hden : 0 < 1 + s ^ 2 := by positivity
    have hfrac : (500 : ℝ) ≤ 2500 * (1 - s) ^ 2 / (1 + s ^ 2) := by
      rw [le_div_iff₀ hden]
      nlinarith [hs, hs_half]
    have h1 : 0 ≤ 9 / (1 + 5 * s ^ 2) := by positivity
    have hgt : (5 / 2 : ℝ) < s * fConf s := by
      unfold fConf
      nlinarith [hs, h1, hfrac]
    exact ⟨hgt.le, fun heq => False.elim (hgt.ne' heq)⟩
  · push Not at hs_half
    have hd1 : (0 : ℝ) < 2 * (1 + 5 * s ^ 2) := by positivity
    have hd2 : (0 : ℝ) < 1 + s ^ 2 := by positivity
    have hid : s * fConf s - 5 / 2 =
        5 * (s - 1) ^ 2 * (2 * s - 1) / (2 * (1 + 5 * s ^ 2)) +
          2500 * s * (1 - s) ^ 2 / (1 + s ^ 2) := by
      unfold fConf
      field_simp
      ring
    have ht1 : 0 ≤ 5 * (s - 1) ^ 2 * (2 * s - 1) / (2 * (1 + 5 * s ^ 2)) :=
      div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (by linarith only [hs_half]))
        hd1.le
    have ht2 : 0 ≤ 2500 * s * (1 - s) ^ 2 / (1 + s ^ 2) :=
      div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith only [hs])) (sq_nonneg _))
        hd2.le
    refine ⟨by linarith only [hid, ht1, ht2], fun heq => ?_⟩
    have ht2_zero : 2500 * s * (1 - s) ^ 2 / (1 + s ^ 2) ≤ 0 := by linarith only [hid, heq, ht1]
    have hnum_zero : 2500 * s * (1 - s) ^ 2 ≤ 0 := by
      simpa using (div_le_iff₀ hd2).mp ht2_zero
    have hsq_le : (1 - s) ^ 2 ≤ 0 := by nlinarith [hs_half, hnum_zero]
    have h1s : 1 - s = 0 := sq_eq_zero_iff.mp (le_antisymm hsq_le (sq_nonneg _))
    linarith only [h1s]

lemma arccos_diff_le_integral_of_u_crossing {η : ℝ → E2}
    (hη_cd : ContDiffOn ℝ ⊤ η (Set.Icc 0 1))
    (hη_norm : ∀ t ∈ Set.Icc (0 : ℝ) 1, (1 / 2 : ℝ) < ‖η t‖)
    {c d L R : ℝ} (hc0 : 0 ≤ c) (hcd : c ≤ d) (hd1 : d ≤ 1)
    (hL1 : -1 < L) (hLR : L ≤ R) (hR1 : R < 1)
    (huc : R ≤ η c 0 / ‖η c‖) (hud : η d 0 / ‖η d‖ ≤ L) :
    Real.arccos L - Real.arccos R ≤
      ∫ t in c..d, ‖derivWithin η (Set.Icc 0 1) t‖ / ‖η t‖ := by
  let u : ℝ → ℝ := fun t => inner ℝ e0Vec (η t) / ‖η t‖
  have h_u_eq : ∀ t : ℝ, u t = η t 0 / ‖η t‖ := fun t => by simp [u, inner_e0Vec]
  rw [← h_u_eq c] at huc
  rw [← h_u_eq d] at hud
  have hη_pos : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < ‖η t‖ := fun t ht =>
    lt_trans (by norm_num) (hη_norm t ht)
  have h_diff_cont := derivWithin_curve_Icc01_cont hη_cd
  have h_int_cont : ContinuousOn (fun t => ‖derivWithin η (Set.Icc 0 1) t‖ / ‖η t‖) (Set.Icc 0 1) :=
    h_diff_cont.norm.div hη_cd.continuousOn.norm (fun t ht => (hη_pos t ht).ne')
  have h_cd_sub : Set.Icc c d ⊆ Set.Icc 0 1 := fun t ht => ⟨hc0.trans ht.1, ht.2.trans hd1⟩
  rcases eq_or_lt_of_le hLR with rfl | hLR_lt
  · rw [sub_self]
    exact intervalIntegral.integral_nonneg hcd fun t ht =>
      div_nonneg (norm_nonneg _) (norm_nonneg _)
  have hu_cont : ContinuousOn u (Set.Icc 0 1) :=
    (continuousOn_const.inner hη_cd.continuousOn).div hη_cd.continuousOn.norm
      (fun t ht => (hη_pos t ht).ne')
  let S₁ : Set ℝ := Set.Icc c d ∩ u ⁻¹' Set.Ici R
  have hS₁_closed : IsClosed S₁ :=
    (hu_cont.mono h_cd_sub).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hc_S₁ : c ∈ S₁ := ⟨⟨le_rfl, hcd⟩, huc⟩
  have hS₁_bdd : BddAbove S₁ := ⟨d, fun t ht => ht.1.2⟩
  let a : ℝ := sSup S₁
  have ha_S₁ : a ∈ S₁ := hS₁_closed.csSup_mem ⟨c, hc_S₁⟩ hS₁_bdd
  have had_lt : a < d := lt_of_le_of_ne ha_S₁.1.2 fun heq => by
    have h_aR : R ≤ u a := ha_S₁.2
    rw [heq] at h_aR
    linarith only [h_aR, hud, hLR_lt]
  have hua : u a = R := by
    refine le_antisymm ?_ ha_S₁.2
    by_contra hgt
    push Not at hgt
    have hua_cont : ContinuousWithinAt u (Set.Icc c d) a :=
      (hu_cont.mono h_cd_sub) a ha_S₁.1
    obtain ⟨δ, hδ, hδ_prop⟩ := Metric.continuousWithinAt_iff.mp hua_cont (u a - R) (sub_pos.mpr hgt)
    let t_probe := min d (a + δ / 2)
    have h_probe_lt : a < t_probe := lt_min had_lt (by linarith)
    have h_probe_icc : t_probe ∈ Set.Icc c d :=
      ⟨ha_S₁.1.1.trans h_probe_lt.le, min_le_left _ _⟩
    have hdist : dist t_probe a < δ := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr h_probe_lt)]
      linarith [min_le_right d (a + δ / 2)]
    have hudist := hδ_prop h_probe_icc hdist
    rw [Real.dist_eq, abs_lt] at hudist
    have hu_probe : R ≤ u t_probe := by linarith [hudist.1]
    exact (not_le_of_gt h_probe_lt) (le_csSup hS₁_bdd ⟨h_probe_icc, hu_probe⟩)
  let S₂ : Set ℝ := Set.Icc a d ∩ u ⁻¹' Set.Iic L
  have hS₂_closed : IsClosed S₂ :=
    (hu_cont.mono (fun t ht => h_cd_sub ⟨ha_S₁.1.1.trans ht.1, ht.2⟩)).preimage_isClosed_of_isClosed
      isClosed_Icc isClosed_Iic
  have hd_S₂ : d ∈ S₂ := ⟨⟨had_lt.le, le_rfl⟩, hud⟩
  have hS₂_bdd : BddBelow S₂ := ⟨a, fun t ht => ht.1.1⟩
  let b : ℝ := sInf S₂
  have hb_S₂ : b ∈ S₂ := hS₂_closed.csInf_mem ⟨d, hd_S₂⟩ hS₂_bdd
  have hab_lt : a < b := lt_of_le_of_ne hb_S₂.1.1 fun heq => by
    have h_bL : u b ≤ L := hb_S₂.2
    rw [← heq, hua] at h_bL
    linarith only [h_bL, hLR_lt]
  have hub : u b = L := by
    refine le_antisymm hb_S₂.2 ?_
    by_contra hlt
    push Not at hlt
    have hub_cont : ContinuousWithinAt u (Set.Icc a d) b :=
      (hu_cont.mono (fun t ht => h_cd_sub ⟨ha_S₁.1.1.trans ht.1, ht.2⟩)) b hb_S₂.1
    obtain ⟨δ, hδ, hδ_prop⟩ := Metric.continuousWithinAt_iff.mp hub_cont (L - u b) (sub_pos.mpr hlt)
    let t_probe := max a (b - δ / 2)
    have h_probe_lt : t_probe < b := max_lt hab_lt (by linarith)
    have h_probe_icc : t_probe ∈ Set.Icc a d :=
      ⟨le_max_left _ _, h_probe_lt.le.trans hb_S₂.1.2⟩
    have hdist : dist t_probe b < δ := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr h_probe_lt)]
      linarith [le_max_right a (b - δ / 2)]
    have hudist := hδ_prop h_probe_icc hdist
    rw [Real.dist_eq, abs_lt] at hudist
    have hu_probe : u t_probe ≤ L := by linarith [hudist.2]
    exact (not_le_of_gt h_probe_lt) (csInf_le hS₂_bdd ⟨h_probe_icc, hu_probe⟩)
  have hu_bounds : ∀ t ∈ Set.Icc a b, L ≤ u t ∧ u t ≤ R := by
    intro t ht
    refine ⟨?_, ?_⟩
    · rcases eq_or_lt_of_le ht.2 with rfl | htb
      · rw [hub]
      · by_contra hlt
        push Not at hlt
        exact (not_le_of_gt htb) (csInf_le hS₂_bdd ⟨⟨ht.1, ht.2.trans hb_S₂.1.2⟩, hlt.le⟩)
    · rcases eq_or_lt_of_le ht.1 with rfl | hat
      · rw [hua]
      · by_contra hgt
        push Not at hgt
        exact (not_le_of_gt hat) (le_csSup hS₁_bdd
          ⟨⟨ha_S₁.1.1.trans ht.1, ht.2.trans hb_S₂.1.2⟩, hgt.le⟩)
  have h_u'_exists : ∀ t ∈ Set.Icc 0 1,
      ∃ u'_val : ℝ,
        u'_val = (η t 1 * (η t 1 * derivWithin η (Set.Icc 0 1) t 0 -
          η t 0 * derivWithin η (Set.Icc 0 1) t 1)) / ‖η t‖ ^ 3 := fun _ _ => ⟨_, rfl⟩
  let u' : ℝ → ℝ := fun t =>
    (η t 1 * (η t 1 * derivWithin η (Set.Icc 0 1) t 0 -
      η t 0 * derivWithin η (Set.Icc 0 1) t 1)) / ‖η t‖ ^ 3
  have hu'_cont : ContinuousOn u' (Set.Icc 0 1) := by
    have h0c : ContinuousOn (fun t => inner ℝ e0Vec (η t)) (Set.Icc 0 1) :=
      continuousOn_const.inner hη_cd.continuousOn
    have h1c : ContinuousOn (fun t => inner ℝ e1Vec (η t)) (Set.Icc 0 1) :=
      continuousOn_const.inner hη_cd.continuousOn
    have hd0c : ContinuousOn (fun t => inner ℝ e0Vec (derivWithin η (Set.Icc 0 1) t)) (Set.Icc 0 1) :=
      continuousOn_const.inner h_diff_cont
    have hd1c : ContinuousOn (fun t => inner ℝ e1Vec (derivWithin η (Set.Icc 0 1) t)) (Set.Icc 0 1) :=
      continuousOn_const.inner h_diff_cont
    exact ((h1c.mul ((h1c.mul hd0c).sub (h0c.mul hd1c))).div
      (hη_cd.continuousOn.norm.pow 3) (fun t ht => pow_ne_zero 3 (hη_pos t ht).ne')).congr
      fun t _ => by simp [u', inner_e0Vec, inner_e1Vec]
  have hu_deriv : ∀ t ∈ Set.Ioo a b, HasDerivAt u (u' t) t := by
    intro t ht
    have ht01 : t ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨lt_of_le_of_lt (hc0.trans ha_S₁.1.1) ht.1,
        lt_of_lt_of_le ht.2 (hb_S₂.1.2.trans hd1)⟩
    have hη_at := derivWithin_curve_Icc01_hasDerivAt hη_cd ht01
    have h0_at : HasDerivAt (fun x => inner ℝ e0Vec (η x))
        (inner ℝ e0Vec (derivWithin η (Set.Icc 0 1) t)) t := by
      simpa using ((hasDerivAt_const t e0Vec).inner ℝ hη_at)
    have hnorm_sq_at : HasDerivAt (fun x => inner ℝ (η x) (η x))
        (2 * inner ℝ (η t) (derivWithin η (Set.Icc 0 1) t)) t := by
      refine (hη_at.inner ℝ hη_at).congr_deriv ?_
      rw [real_inner_comm (derivWithin η (Set.Icc 0 1) t) (η t)]
      ring
    have hnorm_pos : 0 < inner ℝ (η t) (η t) := by
      rw [real_inner_self_eq_norm_sq]
      exact sq_pos_of_pos (hη_pos t (Set.Ioo_subset_Icc_self ht01))
    have hnorm_at : HasDerivAt (fun x => ‖η x‖)
        ((2 * inner ℝ (η t) (derivWithin η (Set.Icc 0 1) t)) /
          (2 * Real.sqrt (inner ℝ (η t) (η t)))) t := by
      have heq : (fun x => ‖η x‖) = fun x => Real.sqrt (inner ℝ (η x) (η x)) := by
        ext x
        rw [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
      rw [heq]
      exact ((Real.hasDerivAt_sqrt hnorm_pos.ne').comp t hnorm_sq_at).congr_deriv (by ring)
    have hq := h0_at.div hnorm_at (hη_pos t (Set.Ioo_subset_Icc_self ht01)).ne'
    refine hq.congr_deriv ?_
    have hsqrt_eq : Real.sqrt (inner ℝ (η t) (η t)) = ‖η t‖ := by
      rw [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
    have h_inner_η : inner ℝ (η t) (derivWithin η (Set.Icc 0 1) t) =
        η t 0 * derivWithin η (Set.Icc 0 1) t 0 + η t 1 * derivWithin η (Set.Icc 0 1) t 1 := by
      rw [PiLp.inner_apply]
      simp [Fin.sum_univ_two, mul_comm]
    have hnorm_sq_expand : ‖η t‖ ^ 2 = (η t 0) ^ 2 + (η t 1) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [Fin.sum_univ_two]
    rw [hsqrt_eq, inner_e0Vec, inner_e0Vec, h_inner_η]
    have hne : ‖η t‖ ≠ 0 := (hη_pos t (Set.Ioo_subset_Icc_self ht01)).ne'
    dsimp [u']
    field_simp [hne]
    rw [hnorm_sq_expand]
    ring
  let θ' : ℝ → ℝ := fun t => -(u' t) / Real.sqrt (1 - u t ^ 2)
  have h_one_sub_u : ∀ t ∈ Set.Icc a b, 0 < 1 - u t ^ 2 := by
    intro t ht
    obtain ⟨hLt, htR⟩ := hu_bounds t ht
    have h1 : -1 < u t := lt_of_lt_of_le hL1 hLt
    have h2 : u t < 1 := lt_of_le_of_lt htR hR1
    nlinarith
  have hθ_deriv : ∀ t ∈ Set.Ioo a b, HasDerivAt (fun x => Real.arccos (u x)) (θ' t) t := by
    intro t ht
    have ht_icc := Set.Ioo_subset_Icc_self ht
    obtain ⟨hLt, htR⟩ := hu_bounds t ht_icc
    have h1 : u t ≠ -1 := (lt_of_lt_of_le hL1 hLt).ne'
    have h2 : u t ≠ 1 := (lt_of_le_of_lt htR hR1).ne
    have harc := (Real.hasDerivAt_arccos h1 h2).comp t (hu_deriv t ht)
    refine harc.congr_deriv ?_
    dsimp [θ']
    ring
  have hθ'_cont : ContinuousOn θ' (Set.Icc a b) := by
    have h_ab_01 : Set.Icc a b ⊆ Set.Icc 0 1 := fun t ht =>
      h_cd_sub ⟨ha_S₁.1.1.trans ht.1, ht.2.trans hb_S₂.1.2⟩
    refine (hu'_cont.mono h_ab_01).neg.div
      (Real.continuous_sqrt.comp_continuousOn
        (continuousOn_const.sub ((hu_cont.mono h_ab_01).pow 2)))
      fun t ht => (Real.sqrt_pos.mpr (h_one_sub_u t ht)).ne'
  have h_ftc : Real.arccos L - Real.arccos R = ∫ t in a..b, θ' t := by
    have h_int := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab_lt.le
      (Real.continuous_arccos.comp_continuousOn
        (hu_cont.mono fun t ht => h_cd_sub ⟨ha_S₁.1.1.trans ht.1, ht.2.trans hb_S₂.1.2⟩))
      hθ_deriv (hθ'_cont.intervalIntegrable_of_Icc hab_lt.le)
    dsimp only [Function.comp_def] at h_int
    rw [hub, hua] at h_int
    exact h_int.symm
  have hθ'_le : ∀ t ∈ Set.Icc a b, θ' t ≤ ‖derivWithin η (Set.Icc 0 1) t‖ / ‖η t‖ := by
    intro t ht
    have ht01 : t ∈ Set.Icc (0 : ℝ) 1 :=
      h_cd_sub ⟨ha_S₁.1.1.trans ht.1, ht.2.trans hb_S₂.1.2⟩
    have hpos := hη_pos t ht01
    have hnorm_sq : ‖η t‖ ^ 2 = (η t 0) ^ 2 + (η t 1) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [Fin.sum_univ_two]
    have hdnorm_sq : ‖derivWithin η (Set.Icc 0 1) t‖ ^ 2 =
        (derivWithin η (Set.Icc 0 1) t 0) ^ 2 + (derivWithin η (Set.Icc 0 1) t 1) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [Fin.sum_univ_two]
    have h_sqrt_u : Real.sqrt (1 - u t ^ 2) = |η t 1| / ‖η t‖ := by
      have h1u : 1 - u t ^ 2 = (η t 1) ^ 2 / ‖η t‖ ^ 2 := by
        rw [h_u_eq]
        field_simp [hpos.ne']
        linarith only [hnorm_sq]
      rw [h1u, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq_eq_abs, Real.sqrt_sq hpos.le]
    have h_eta1_ne : η t 1 ≠ 0 := by
      intro heq
      have hpos_sq := Real.sqrt_pos.mpr (h_one_sub_u t ht)
      rw [h_sqrt_u, heq, abs_zero, zero_div] at hpos_sq
      exact lt_irrefl 0 hpos_sq
    have h_abs_eta1 : 0 < |η t 1| := abs_pos.mpr h_eta1_ne
    have hcs : (η t 1 * derivWithin η (Set.Icc 0 1) t 0 -
        η t 0 * derivWithin η (Set.Icc 0 1) t 1) ^ 2 ≤
        (‖η t‖ * ‖derivWithin η (Set.Icc 0 1) t‖) ^ 2 := by
      rw [mul_pow, hnorm_sq, hdnorm_sq]
      nlinarith [sq_nonneg (η t 0 * derivWithin η (Set.Icc 0 1) t 0 +
        η t 1 * derivWithin η (Set.Icc 0 1) t 1)]
    have h_abs_cs : |η t 1 * derivWithin η (Set.Icc 0 1) t 0 -
        η t 0 * derivWithin η (Set.Icc 0 1) t 1| ≤
        ‖η t‖ * ‖derivWithin η (Set.Icc 0 1) t‖ := by
      have hsq : |η t 1 * derivWithin η (Set.Icc 0 1) t 0 -
          η t 0 * derivWithin η (Set.Icc 0 1) t 1| ^ 2 ≤
          (‖η t‖ * ‖derivWithin η (Set.Icc 0 1) t‖) ^ 2 := by
        simpa [sq_abs] using hcs
      nlinarith [abs_nonneg (η t 1 * derivWithin η (Set.Icc 0 1) t 0 -
        η t 0 * derivWithin η (Set.Icc 0 1) t 1),
        mul_nonneg hpos.le (norm_nonneg (derivWithin η (Set.Icc 0 1) t)), hsq]
    have h_abs_θ' : |θ' t| ≤ ‖derivWithin η (Set.Icc 0 1) t‖ / ‖η t‖ := by
      dsimp [θ', u']
      rw [h_sqrt_u, abs_div, abs_neg, abs_div, abs_mul, abs_pow, abs_of_pos hpos,
        abs_div, abs_of_pos h_abs_eta1, abs_of_pos hpos]
      have hrew : (|η t 1| * |η t 1 * derivWithin η (Set.Icc 0 1) t 0 -
            η t 0 * derivWithin η (Set.Icc 0 1) t 1| / ‖η t‖ ^ 3) / (|η t 1| / ‖η t‖) =
          |η t 1 * derivWithin η (Set.Icc 0 1) t 0 -
            η t 0 * derivWithin η (Set.Icc 0 1) t 1| / ‖η t‖ ^ 2 := by
        field_simp [h_abs_eta1.ne', hpos.ne']
      rw [hrew, div_le_div_iff₀ (sq_pos_of_pos hpos) hpos]
      nlinarith [h_abs_cs, hpos]
    exact le_trans (le_abs_self _) h_abs_θ'
  have h_mono_ab : ∫ t in a..b, θ' t ≤
      ∫ t in a..b, ‖derivWithin η (Set.Icc 0 1) t‖ / ‖η t‖ :=
    intervalIntegral.integral_mono_on hab_lt.le (hθ'_cont.intervalIntegrable_of_Icc hab_lt.le)
      ((h_int_cont.mono fun t ht => h_cd_sub ⟨ha_S₁.1.1.trans ht.1, ht.2.trans hb_S₂.1.2⟩).intervalIntegrable_of_Icc
        hab_lt.le)
      hθ'_le
  have h_ca_int : IntervalIntegrable (fun t => ‖derivWithin η (Set.Icc 0 1) t‖ / ‖η t‖)
      MeasureTheory.volume c a :=
    (h_int_cont.mono fun t ht => h_cd_sub ⟨ht.1, ht.2.trans (hab_lt.le.trans hb_S₂.1.2)⟩).intervalIntegrable_of_Icc
      ha_S₁.1.1
  have h_ab_int : IntervalIntegrable (fun t => ‖derivWithin η (Set.Icc 0 1) t‖ / ‖η t‖)
      MeasureTheory.volume a b :=
    (h_int_cont.mono fun t ht => h_cd_sub ⟨ha_S₁.1.1.trans ht.1, ht.2.trans hb_S₂.1.2⟩).intervalIntegrable_of_Icc
      hab_lt.le
  have h_cb_int := h_ca_int.trans h_ab_int
  have h_bd_int : IntervalIntegrable (fun t => ‖derivWithin η (Set.Icc 0 1) t‖ / ‖η t‖)
      MeasureTheory.volume b d :=
    (h_int_cont.mono fun t ht => h_cd_sub ⟨(ha_S₁.1.1.trans hab_lt.le).trans ht.1, ht.2⟩).intervalIntegrable_of_Icc
      hb_S₂.1.2
  have hsp1 := intervalIntegral.integral_add_adjacent_intervals h_ca_int h_ab_int
  have hsp2 := intervalIntegral.integral_add_adjacent_intervals h_cb_int h_bd_int
  have hca_nn : 0 ≤ ∫ t in c..a, ‖derivWithin η (Set.Icc 0 1) t‖ / ‖η t‖ :=
    intervalIntegral.integral_nonneg ha_S₁.1.1 fun _ _ => div_nonneg (norm_nonneg _) (norm_nonneg _)
  have hbd_nn : 0 ≤ ∫ t in b..d, ‖derivWithin η (Set.Icc 0 1) t‖ / ‖η t‖ :=
    intervalIntegral.integral_nonneg hb_S₂.1.2 fun _ _ => div_nonneg (norm_nonneg _) (norm_nonneg _)
  linarith only [h_ftc, h_mono_ab, hsp1, hsp2, hca_nn, hbd_nn]

lemma angle_and_midpoint_of_geodesic {η : ℝ → E2}
    (hη_cd : ContDiffOn ℝ ⊤ η (Set.Icc 0 1))
    (hη0 : η 0 = e0Vec) (hη1 : η 1 = -e0Vec)
    (h_spd : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      fConf (‖η t‖ ^ 2) * ‖derivWithin η (Set.Icc 0 1) t‖ ^ 2 = (5 / 2 : ℝ) * Real.pi ^ 2) :
    η (1 / 2) 1 = 1 ∨ η (1 / 2) 1 = -1 := by
  have hη_norm := norm_gt_half_of_speed hη_cd hη0 hη1 h_spd
  have hnorm_e0_sq : ‖e0Vec‖ ^ 2 = 1 := by simpa [circlePt] using circlePt_norm_sq 0
  have hnorm_e0 : ‖e0Vec‖ = 1 := by nlinarith [norm_nonneg e0Vec, hnorm_e0_sq]
  have h_e0_0 : e0Vec 0 = 1 := by simp [e0Vec]
  have h_spd_bd : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖derivWithin η (Set.Icc 0 1) t‖ / ‖η t‖ ≤ Real.pi := by
    intro t ht
    have h14 : (1 / 4 : ℝ) ≤ ‖η t‖ ^ 2 := by nlinarith [hη_norm t ht]
    have hs_ge := (s_mul_fConf_ge_and_eq_one h14).1
    have hpos : 0 < ‖η t‖ := lt_trans (by norm_num) (hη_norm t ht)
    have hsq_le : (‖derivWithin η (Set.Icc 0 1) t‖ / ‖η t‖) ^ 2 ≤ Real.pi ^ 2 := by
      have hmul : (5 / 2 : ℝ) * (‖derivWithin η (Set.Icc 0 1) t‖ / ‖η t‖) ^ 2 ≤
          (‖η t‖ ^ 2 * fConf (‖η t‖ ^ 2)) * (‖derivWithin η (Set.Icc 0 1) t‖ / ‖η t‖) ^ 2 :=
        mul_le_mul_of_nonneg_right hs_ge (sq_nonneg _)
      have h_id : (‖η t‖ ^ 2 * fConf (‖η t‖ ^ 2)) *
            (‖derivWithin η (Set.Icc 0 1) t‖ / ‖η t‖) ^ 2 =
          fConf (‖η t‖ ^ 2) * ‖derivWithin η (Set.Icc 0 1) t‖ ^ 2 := by
        field_simp [hpos.ne']
      rw [h_id, h_spd t ht] at hmul
      linarith only [hmul]
    nlinarith [div_nonneg (norm_nonneg (derivWithin η (Set.Icc 0 1) t)) hpos.le, Real.pi_pos, hsq_le]
  have h_int_ge_pi : Real.pi ≤ ∫ t in (0 : ℝ)..1, ‖derivWithin η (Set.Icc 0 1) t‖ / ‖η t‖ := by
    by_contra hlt
    push Not at hlt
    set δ₀ := Real.pi - ∫ t in (0 : ℝ)..1, ‖derivWithin η (Set.Icc 0 1) t‖ / ‖η t‖
    have hδ₀ : 0 < δ₀ := sub_pos.mpr hlt
    obtain ⟨r₁, hr₁, h_r1⟩ := Metric.continuousAt_iff.mp
      (Real.continuous_arccos.continuousAt (x := -1)) (δ₀ / 2) (half_pos hδ₀)
    obtain ⟨r₂, hr₂, h_r2⟩ := Metric.continuousAt_iff.mp
      (Real.continuous_arccos.continuousAt (x := 1)) (δ₀ / 2) (half_pos hδ₀)
    let ε : ℝ := min (1 / 4) (min (r₁ / 2) (r₂ / 2))
    have hε : 0 < ε := lt_min (by norm_num) (lt_min (half_pos hr₁) (half_pos hr₂))
    have hd1 : dist (-1 + ε) (-1) < r₁ := by
      rw [Real.dist_eq, show -1 + ε - -1 = ε by ring, abs_of_pos hε]
      exact lt_of_le_of_lt (min_le_right _ _) (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr₁))
    have hd2 : dist (1 - ε) 1 < r₂ := by
      rw [Real.dist_eq, show 1 - ε - 1 = -ε by ring, abs_neg, abs_of_pos hε]
      exact lt_of_le_of_lt (min_le_right _ _) (lt_of_le_of_lt (min_le_right _ _) (half_lt_self hr₂))
    have ha1 := h_r1 hd1
    have ha2 := h_r2 hd2
    rw [Real.dist_eq, Real.arccos_neg_one, abs_lt] at ha1
    rw [Real.dist_eq, Real.arccos_one, sub_zero, abs_lt] at ha2
    have h_ε_le : ε ≤ 1 / 4 := min_le_left _ _
    have h_cross := arccos_diff_le_integral_of_u_crossing hη_cd hη_norm
      (le_refl 0) (by norm_num) (le_refl 1) (L := -1 + ε) (R := 1 - ε)
      (by linarith only [hε]) (by linarith only [h_ε_le]) (by linarith only [hε])
      (by rw [hη0, hnorm_e0, h_e0_0, div_one]; linarith only [hε])
      (by rw [hη1, PiLp.neg_apply, norm_neg, hnorm_e0, h_e0_0, div_one]; linarith only [hε])
    linarith only [h_cross, ha1.1, ha2.2]
  have h_diff_cont := derivWithin_curve_Icc01_cont hη_cd
  have hη_pos : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < ‖η t‖ := fun t ht =>
    lt_trans (by norm_num) (hη_norm t ht)
  have h_q_cont : ContinuousOn (fun t => ‖derivWithin η (Set.Icc 0 1) t‖ / ‖η t‖) (Set.Icc 0 1) :=
    h_diff_cont.norm.div hη_cd.continuousOn.norm (fun t ht => (hη_pos t ht).ne')
  have h_spd_eq : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖derivWithin η (Set.Icc 0 1) t‖ / ‖η t‖ = Real.pi := by
    have h_gap_le : ∫ t in (0 : ℝ)..1, (Real.pi - ‖derivWithin η (Set.Icc 0 1) t‖ / ‖η t‖) ≤ 0 := by
      rw [intervalIntegral.integral_sub intervalIntegrable_const
        (h_q_cont.intervalIntegrable_of_Icc (by norm_num))]
      simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul]
      linarith only [h_int_ge_pi]
    have h_gap_zero := eq_zero_of_nonneg_of_continuousOn_of_integral_le_zero (by norm_num : (0 : ℝ) < 1)
      (continuousOn_const.sub h_q_cont) (fun t ht => sub_nonneg.mpr (h_spd_bd t ht)) h_gap_le
    intro t ht
    have h0 := h_gap_zero t ht
    dsimp only [Pi.sub_apply] at h0
    linarith only [h0]
  have h_mid_norm : ‖η (1 / 2)‖ = 1 := by
    have ht_mid : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
    have hq := h_spd_eq (1 / 2) ht_mid
    have hpos := hη_pos (1 / 2) ht_mid
    have h_id : ‖η (1 / 2)‖ ^ 2 * fConf (‖η (1 / 2)‖ ^ 2) = 5 / 2 := by
      have hmul : (‖η (1 / 2)‖ ^ 2 * fConf (‖η (1 / 2)‖ ^ 2)) *
            (‖derivWithin η (Set.Icc 0 1) (1 / 2)‖ / ‖η (1 / 2)‖) ^ 2 =
          fConf (‖η (1 / 2)‖ ^ 2) * ‖derivWithin η (Set.Icc 0 1) (1 / 2)‖ ^ 2 := by
        field_simp [hpos.ne']
      rw [h_spd (1 / 2) ht_mid, hq] at hmul
      have hpi2 : Real.pi ^ 2 ≠ 0 := (sq_pos_of_pos Real.pi_pos).ne'
      exact mul_right_cancel₀ hpi2 (by linarith only [hmul])
    have hsq1 : ‖η (1 / 2)‖ ^ 2 = 1 :=
      (s_mul_fConf_ge_and_eq_one (by nlinarith [hη_norm (1 / 2) ht_mid])).2 h_id
    nlinarith [hpos, hsq1]
  have h_mid_0 : η (1 / 2) 0 = 0 := by
    set u_mid := η (1 / 2) 0 / ‖η (1 / 2)‖
    have hu_mid_bd : |u_mid| ≤ 1 := by
      rw [abs_div, abs_of_pos (hη_pos (1 / 2) (by norm_num)),
        div_le_one (hη_pos (1 / 2) (by norm_num))]
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (η (1 / 2)) (0 : Fin 2)
    have h_not_pos : ¬ (0 < u_mid) := by
      intro hpos_u
      have h_arc_lt : Real.arccos u_mid < Real.pi / 2 := by
        rw [← Real.arccos_zero]
        exact Real.strictAntiOn_arccos ⟨by norm_num, by norm_num⟩ (abs_le.mp hu_mid_bd) hpos_u
      set η₀ := min (Real.pi / 2 - Real.arccos u_mid) (Real.pi / 4)
      have hη₀ : 0 < η₀ := lt_min (sub_pos.mpr h_arc_lt) (by linarith only [Real.pi_pos])
      obtain ⟨r₁, hr₁, h_r1⟩ := Metric.continuousAt_iff.mp
        (Real.continuous_arccos.continuousAt (x := -1)) (η₀ / 2) (half_pos hη₀)
      obtain ⟨r₂, hr₂, h_r2⟩ := Metric.continuousAt_iff.mp
        (Real.continuous_arccos.continuousAt (x := 1)) (η₀ / 2) (half_pos hη₀)
      let ε : ℝ := min (1 / 4) (min (r₁ / 2) (r₂ / 2))
      have hε : 0 < ε := lt_min (by norm_num) (lt_min (half_pos hr₁) (half_pos hr₂))
      have hd1 : dist (-1 + ε) (-1) < r₁ := by
        rw [Real.dist_eq, show -1 + ε - -1 = ε by ring, abs_of_pos hε]
        exact lt_of_le_of_lt (min_le_right _ _) (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr₁))
      have hd2 : dist (1 - ε) 1 < r₂ := by
        rw [Real.dist_eq, show 1 - ε - 1 = -ε by ring, abs_neg, abs_of_pos hε]
        exact lt_of_le_of_lt (min_le_right _ _) (lt_of_le_of_lt (min_le_right _ _) (half_lt_self hr₂))
      have ha1 := h_r1 hd1
      have ha2 := h_r2 hd2
      rw [Real.dist_eq, Real.arccos_neg_one, abs_lt] at ha1
      rw [Real.dist_eq, Real.arccos_one, sub_zero, abs_lt] at ha2
      have h_ε_le : ε ≤ 1 / 4 := min_le_left _ _
      have h_arc_R_le : Real.arccos (min u_mid (1 - ε)) ≤ Real.pi / 2 - η₀ := by
        rcases le_total u_mid (1 - ε) with hle_u | hle_u
        · rw [min_eq_left hle_u]
          linarith only [min_le_left (Real.pi / 2 - Real.arccos u_mid) (Real.pi / 4)]
        · rw [min_eq_right hle_u]
          have h_pi4 : η₀ ≤ Real.pi / 4 := min_le_right _ _
          linarith only [ha2.2, h_pi4, hη₀]
      have h_cross := arccos_diff_le_integral_of_u_crossing hη_cd hη_norm
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1) (le_refl 1)
        (L := -1 + ε) (R := min u_mid (1 - ε))
        (by linarith only [hε])
        (le_min (by linarith only [hpos_u, h_ε_le]) (by linarith only [h_ε_le]))
        (lt_of_le_of_lt (min_le_right _ _) (by linarith only [hε]))
        (min_le_left _ _)
        (by rw [hη1, PiLp.neg_apply, norm_neg, hnorm_e0, h_e0_0, div_one]; linarith only [hε])
      have h_int_half : ∫ t in (1 / 2 : ℝ)..1, ‖derivWithin η (Set.Icc 0 1) t‖ / ‖η t‖ =
          Real.pi / 2 := by
        have hcongr : EqOn (fun t => ‖derivWithin η (Set.Icc 0 1) t‖ / ‖η t‖)
            (fun _ => Real.pi) (Set.uIcc (1 / 2) 1) := fun t ht => by
          rw [Set.uIcc_of_le (by norm_num)] at ht
          exact h_spd_eq t ⟨by linarith only [ht.1], ht.2⟩
        rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const, smul_eq_mul]
        ring
      linarith only [h_cross, h_int_half, ha1.1, h_arc_R_le, hη₀]
    have h_not_neg : ¬ (u_mid < 0) := by
      intro hneg_u
      have h_arc_gt : Real.pi / 2 < Real.arccos u_mid := by
        rw [← Real.arccos_zero]
        exact Real.strictAntiOn_arccos (abs_le.mp hu_mid_bd) ⟨by norm_num, by norm_num⟩ hneg_u
      set η₀ := min (Real.arccos u_mid - Real.pi / 2) (Real.pi / 4)
      have hη₀ : 0 < η₀ := lt_min (sub_pos.mpr h_arc_gt) (by linarith only [Real.pi_pos])
      obtain ⟨r₁, hr₁, h_r1⟩ := Metric.continuousAt_iff.mp
        (Real.continuous_arccos.continuousAt (x := -1)) (η₀ / 2) (half_pos hη₀)
      obtain ⟨r₂, hr₂, h_r2⟩ := Metric.continuousAt_iff.mp
        (Real.continuous_arccos.continuousAt (x := 1)) (η₀ / 2) (half_pos hη₀)
      let ε : ℝ := min (1 / 4) (min (r₁ / 2) (r₂ / 2))
      have hε : 0 < ε := lt_min (by norm_num) (lt_min (half_pos hr₁) (half_pos hr₂))
      have hd1 : dist (-1 + ε) (-1) < r₁ := by
        rw [Real.dist_eq, show -1 + ε - -1 = ε by ring, abs_of_pos hε]
        exact lt_of_le_of_lt (min_le_right _ _) (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr₁))
      have hd2 : dist (1 - ε) 1 < r₂ := by
        rw [Real.dist_eq, show 1 - ε - 1 = -ε by ring, abs_neg, abs_of_pos hε]
        exact lt_of_le_of_lt (min_le_right _ _) (lt_of_le_of_lt (min_le_right _ _) (half_lt_self hr₂))
      have ha1 := h_r1 hd1
      have ha2 := h_r2 hd2
      rw [Real.dist_eq, Real.arccos_neg_one, abs_lt] at ha1
      rw [Real.dist_eq, Real.arccos_one, sub_zero, abs_lt] at ha2
      have h_ε_le : ε ≤ 1 / 4 := min_le_left _ _
      have h_arc_L_ge : Real.pi / 2 + η₀ ≤ Real.arccos (max u_mid (-1 + ε)) := by
        rcases le_total (-1 + ε) u_mid with hle_u | hle_u
        · rw [max_eq_left hle_u]
          linarith only [min_le_left (Real.arccos u_mid - Real.pi / 2) (Real.pi / 4)]
        · rw [max_eq_right hle_u]
          have h_pi4 : η₀ ≤ Real.pi / 4 := min_le_right _ _
          linarith only [ha1.1, h_pi4, hη₀]
      have h_cross := arccos_diff_le_integral_of_u_crossing hη_cd hη_norm
        (le_refl 0) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
        (L := max u_mid (-1 + ε)) (R := 1 - ε)
        (lt_of_lt_of_le (by linarith only [hε]) (le_max_right _ _))
        (max_le (by linarith only [hneg_u, h_ε_le]) (by linarith only [h_ε_le]))
        (by linarith only [hε])
        (by rw [hη0, hnorm_e0, h_e0_0, div_one]; linarith only [hε])
        (le_max_left _ _)
      have h_int_half : ∫ t in (0 : ℝ)..(1 / 2 : ℝ), ‖derivWithin η (Set.Icc 0 1) t‖ / ‖η t‖ =
          Real.pi / 2 := by
        have hcongr : EqOn (fun t => ‖derivWithin η (Set.Icc 0 1) t‖ / ‖η t‖)
            (fun _ => Real.pi) (Set.uIcc 0 (1 / 2)) := fun t ht => by
          rw [Set.uIcc_of_le (by norm_num)] at ht
          exact h_spd_eq t ⟨ht.1, by linarith only [ht.2]⟩
        rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const, smul_eq_mul]
        ring
      linarith only [h_cross, h_int_half, ha2.2, h_arc_L_ge, hη₀]
    have hu0 : u_mid = 0 := le_antisymm (not_lt.mp h_not_pos) (not_lt.mp h_not_neg)
    dsimp [u_mid] at hu0
    rw [h_mid_norm, div_one] at hu0
    exact hu0
  have hsq : (η (1 / 2) 1) ^ 2 = 1 := by
    have hn : ‖η (1 / 2)‖ ^ 2 = (η (1 / 2) 0) ^ 2 + (η (1 / 2) 1) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [Fin.sum_univ_two]
    rw [h_mid_norm, h_mid_0] at hn
    linarith only [hn]
  exact sq_eq_one_iff.mp hsq

end OMA_mo_491730

open OMA_mo_491730 OMA.S_mo_491730 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_491730.main) := by
  intro hmain
  obtain ⟨Γ, hΓ⟩ := hmain E2 E2 gMetric isComplete_gMetric γ₁ γ₂
    (isGeodesic_γCircle 1 (by norm_num))
    (isGeodesic_γCircle (-1) (by norm_num))
    γCircle_endpoints.1
    γCircle_endpoints.2
    ((curveLength_γCircle 1 (by norm_num)).trans (curveLength_γCircle (-1) (by norm_num)).symm)
    (not_hasConjugatePoint_γCircle 1 (by norm_num))
    (not_hasConjugatePoint_γCircle (-1) (by norm_num))
  have h_spd := geodesic_variation_speed_const hΓ
  rcases hΓ with ⟨hΓ_m, _, hΓ_bdry, hΓ_ends⟩
  have hΓ_cd : ContDiffOn ℝ ⊤ Γ (Set.Icc 0 1 ×ˢ Set.Icc 0 1) :=
    contDiffOn_of_contMDiffOn_prod hΓ_m
  let f : ℝ → ℝ := fun s => Γ (s, 1 / 2) 1
  have hf_cont : ContinuousOn f (Set.Icc 0 1) := by
    have h_e1 : ContinuousOn (fun s : ℝ => inner ℝ e1Vec (Γ (s, 1 / 2))) (Set.Icc 0 1) :=
      continuousOn_const.inner
        (hΓ_cd.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
          fun s hs => ⟨hs, by norm_num⟩)
    refine h_e1.congr fun s _ => ?_
    exact (inner_e1Vec (Γ (s, 1 / 2))).symm
  have hf0 : f 0 = 1 := by
    dsimp [f]
    rw [(hΓ_ends (1 / 2) (by norm_num)).1]
    simp [γ₁, γCircle, circlePt_apply_1]
    rw [← div_eq_mul_inv, Real.sin_pi_div_two]
  have hf1 : f 1 = -1 := by
    dsimp [f]
    rw [(hΓ_ends (1 / 2) (by norm_num)).2]
    simp [γ₂, γCircle, circlePt_apply_1]
    rw [← div_eq_mul_inv, Real.sin_pi_div_two]
  have h_ivt : (0 : ℝ) ∈ f '' Set.Icc (0 : ℝ) 1 :=
    intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1) hf_cont ⟨by linarith only [hf1], by linarith only [hf0]⟩
  obtain ⟨s_star, hs_star, hs_zero⟩ := h_ivt
  have hη_cd : ContDiffOn ℝ ⊤ (fun t => Γ (s_star, t)) (Set.Icc 0 1) :=
    hΓ_cd.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun t ht => ⟨hs_star, ht⟩
  have hη0 : Γ (s_star, 0) = e0Vec := by
    rw [(hΓ_bdry s_star hs_star).1]
    simp [γ₁, γCircle, circlePt]
  have hη1 : Γ (s_star, 1) = -e0Vec := by
    rw [(hΓ_bdry s_star hs_star).2]
    simp [γ₁, γCircle, circlePt, Real.cos_pi, Real.sin_pi]
  have h_mid := angle_and_midpoint_of_geodesic hη_cd hη0 hη1 (h_spd s_star hs_star)
  rcases h_mid with h1 | h1
  · exact one_ne_zero (h1.symm.trans hs_zero)
  · linarith only [h1, hs_zero]
