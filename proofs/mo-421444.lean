import OMAStatements.S_mo_421444
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable

open MeasureTheory Set Filter Topology

namespace OMA.P_mo_421444

lemma exists_norm_bound_of_isCompact {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    (hK_comp : IsCompact K) : ∃ R : ℝ, 0 ≤ R ∧ ∀ y ∈ K, ‖y‖ ≤ R := by
  obtain ⟨R, hR⟩ := hK_comp.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin d))
  refine ⟨max R 0, le_max_right _ _, fun y hy => ?_⟩
  have h1 : dist y 0 ≤ R := Metric.mem_closedBall.mp (hR hy)
  rw [dist_zero_right] at h1
  exact h1.trans (le_max_left _ _)

lemma aestronglyMeasurable_clm_apply {X : Type*} [MeasurableSpace X] {P : Measure X}
    {d n : ℕ}
    {M : X → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin n))}
    {f : X → EuclideanSpace ℝ (Fin d)}
    (hM : StronglyMeasurable M) (hf : AEStronglyMeasurable f P) :
    AEStronglyMeasurable (fun x => M x (f x)) P :=
  isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
    (hM.aestronglyMeasurable.prodMk hf)

lemma stronglyMeasurable_clm_apply {X : Type*} [MeasurableSpace X]
    {d n : ℕ}
    {M : X → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin n))}
    {f : X → EuclideanSpace ℝ (Fin d)}
    (hM : StronglyMeasurable M) (hf : StronglyMeasurable f) :
    StronglyMeasurable (fun x => M x (f x)) :=
  isBoundedBilinearMap_apply.continuous.comp_stronglyMeasurable (hM.prodMk hf)

lemma integrable_clm_apply {X : Type*} [MeasurableSpace X] {P : Measure X}
    {d n : ℕ}
    {M : X → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin n))}
    {K : Set (EuclideanSpace ℝ (Fin d))}
    {f : X → EuclideanSpace ℝ (Fin d)}
    (hM : StronglyMeasurable M)
    (hM_int : Integrable (fun x => ‖M x‖) P)
    (hK_comp : IsCompact K)
    (hf_meas : AEStronglyMeasurable f P)
    (hf_K : ∀ᵐ x ∂P, f x ∈ K) :
    Integrable (fun x => M x (f x)) P := by
  obtain ⟨R, hR0, hKR⟩ := exists_norm_bound_of_isCompact hK_comp
  refine (hM_int.mul_const R).mono' (aestronglyMeasurable_clm_apply hM hf_meas) ?_
  filter_upwards [hf_K] with x hx
  calc ‖M x (f x)‖ ≤ ‖M x‖ * ‖f x‖ := ContinuousLinearMap.le_opNorm (M x) (f x)
    _ ≤ ‖M x‖ * R := mul_le_mul_of_nonneg_left (hKR (f x) hx) (norm_nonneg _)

lemma aumann_nonempty {X : Type*} [MeasurableSpace X] (P : Measure X)
    {d n : ℕ}
    (M : X → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin n)))
    {K : Set (EuclideanSpace ℝ (Fin d))}
    (hK_ne : K.Nonempty) :
    (OMA.S_mo_421444.aumannIntegral P M K).Nonempty := by
  obtain ⟨y₀, hy₀⟩ := hK_ne
  exact ⟨∫ x, M x y₀ ∂P, fun _ => y₀, aestronglyMeasurable_const,
    Eventually.of_forall (fun _ => hy₀), rfl⟩

lemma aumann_convex {X : Type*} [MeasurableSpace X] (P : Measure X)
    {d n : ℕ}
    (M : X → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin n)))
    {K : Set (EuclideanSpace ℝ (Fin d))}
    (hM : StronglyMeasurable M)
    (hM_int : Integrable (fun x => ‖M x‖) P)
    (hK_comp : IsCompact K)
    (hK_conv : Convex ℝ K) :
    Convex ℝ (OMA.S_mo_421444.aumannIntegral P M K) := by
  rintro z₁ ⟨f₁, hf₁m, hf₁K, rfl⟩ z₂ ⟨f₂, hf₂m, hf₂K, rfl⟩ a b ha hb hab
  have hint₁ := integrable_clm_apply hM hM_int hK_comp hf₁m hf₁K
  have hint₂ := integrable_clm_apply hM hM_int hK_comp hf₂m hf₂K
  refine ⟨fun x => a • f₁ x + b • f₂ x,
    (hf₁m.const_smul a).add (hf₂m.const_smul b), ?_, ?_⟩
  · filter_upwards [hf₁K, hf₂K] with x hx₁ hx₂
    exact hK_conv hx₁ hx₂ ha hb hab
  · have hlin : (fun x => M x (a • f₁ x + b • f₂ x)) =
        (fun x => a • M x (f₁ x) + b • M x (f₂ x)) := by
      ext x
      simp [map_add, map_smul]
    have h1 : Integrable (fun x => a • M x (f₁ x)) P := hint₁.smul a
    have h2 : Integrable (fun x => b • M x (f₂ x)) P := hint₂.smul b
    rw [hlin, integral_add h1 h2, integral_smul, integral_smul]

lemma aumann_diam {X : Type*} [MeasurableSpace X] (P : Measure X)
    {d n : ℕ}
    (M : X → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin n)))
    {K : Set (EuclideanSpace ℝ (Fin d))}
    (hM : StronglyMeasurable M)
    (hM_int : Integrable (fun x => ‖M x‖) P)
    (hK_comp : IsCompact K)
    {R : ℝ} (hR : 0 ≤ R) (hKR : ∀ y ∈ K, ‖y‖ ≤ R) :
    ∀ z₁ ∈ OMA.S_mo_421444.aumannIntegral P M K,
    ∀ z₂ ∈ OMA.S_mo_421444.aumannIntegral P M K,
      ‖z₁ - z₂‖ ≤ 2 * R * ∫ x, ‖M x‖ ∂P := by
  rintro z₁ ⟨f₁, hf₁m, hf₁K, rfl⟩ z₂ ⟨f₂, hf₂m, hf₂K, rfl⟩
  have hint₁ := integrable_clm_apply hM hM_int hK_comp hf₁m hf₁K
  have hint₂ := integrable_clm_apply hM hM_int hK_comp hf₂m hf₂K
  rw [← integral_sub hint₁ hint₂]
  have hsub : (fun x => M x (f₁ x) - M x (f₂ x)) = fun x => M x (f₁ x - f₂ x) := by
    ext x
    rw [← map_sub]
  rw [hsub]
  have hint_sub : Integrable (fun x => M x (f₁ x - f₂ x)) P := by
    rw [← hsub]
    exact hint₁.sub hint₂
  calc ‖∫ x, M x (f₁ x - f₂ x) ∂P‖
      ≤ ∫ x, ‖M x (f₁ x - f₂ x)‖ ∂P := norm_integral_le_integral_norm _
    _ ≤ ∫ x, (2 * R) * ‖M x‖ ∂P := by
        refine integral_mono_ae hint_sub.norm (hM_int.const_mul (2 * R)) ?_
        filter_upwards [hf₁K, hf₂K] with x hx₁ hx₂
        calc ‖M x (f₁ x - f₂ x)‖
            ≤ ‖M x‖ * ‖f₁ x - f₂ x‖ := ContinuousLinearMap.le_opNorm (M x) _
          _ ≤ ‖M x‖ * (‖f₁ x‖ + ‖f₂ x‖) :=
              mul_le_mul_of_nonneg_left (norm_sub_le _ _) (norm_nonneg _)
          _ ≤ ‖M x‖ * (R + R) :=
              mul_le_mul_of_nonneg_left (add_le_add (hKR _ hx₁) (hKR _ hx₂)) (norm_nonneg _)
          _ = (2 * R) * ‖M x‖ := by ring
    _ = 2 * R * ∫ x, ‖M x‖ ∂P := integral_const_mul _ _

lemma sInf_inner_eq_min {d n : ℕ}
    (L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (w : EuclideanSpace ℝ (Fin n))
    {K : Set (EuclideanSpace ℝ (Fin d))}
    (hK_ne : K.Nonempty) (hK_comp : IsCompact K) :
    ∃ y₀ ∈ K,
      (∀ y ∈ K, inner ℝ w (L y₀) ≤ inner ℝ w (L y)) ∧
      sInf ((fun y => inner ℝ w (L y)) '' K) = inner ℝ w (L y₀) := by
  have hcont : ContinuousOn (fun y => inner ℝ w (L y)) K :=
    ((innerSL ℝ w).continuous.comp L.continuous).continuousOn
  obtain ⟨y₀, hy₀K, hy₀_min⟩ := hK_comp.exists_isMinOn hK_ne hcont
  refine ⟨y₀, hy₀K, fun y hy => hy₀_min hy, ?_⟩
  apply le_antisymm
  · refine csInf_le ⟨inner ℝ w (L y₀), ?_⟩ ⟨y₀, hy₀K, rfl⟩
    rintro _ ⟨y, hy, rfl⟩
    exact hy₀_min hy
  · refine le_csInf (hK_ne.image _) ?_
    rintro _ ⟨y, hy, rfl⟩
    exact hy₀_min hy

lemma exists_measurableArgmin {X : Type*} [MeasurableSpace X] {d n : ℕ}
    (M : X → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin n)))
    (hM : StronglyMeasurable M)
    (w : EuclideanSpace ℝ (Fin n))
    {K : Set (EuclideanSpace ℝ (Fin d))}
    {y₀ : EuclideanSpace ℝ (Fin d)} (hy₀ : y₀ ∈ K)
    (ys : List (EuclideanSpace ℝ (Fin d))) (hys : ∀ y ∈ ys, y ∈ K) :
    ∃ f : X → EuclideanSpace ℝ (Fin d),
      StronglyMeasurable f ∧
      (∀ x, f x ∈ K) ∧
      (∀ x, inner ℝ w (M x (f x)) ≤ inner ℝ w (M x y₀) ∧
        ∀ y ∈ ys, inner ℝ w (M x (f x)) ≤ inner ℝ w (M x y)) := by
  induction ys with
  | nil =>
    refine ⟨fun _ => y₀, stronglyMeasurable_const, fun _ => hy₀, fun x => ⟨le_rfl, fun _ h => nomatch h⟩⟩
  | cons y ys ih =>
    obtain ⟨prev, hprev_m, hprev_K, hprev_le⟩ := ih (fun z hz => hys z (List.mem_cons_of_mem y hz))
    let f : X → EuclideanSpace ℝ (Fin d) :=
      fun x => if inner ℝ w (M x y) < inner ℝ w (M x (prev x)) then y else prev x
    have h1 : Measurable (fun x => inner ℝ w (M x y)) :=
      (((innerSL ℝ w).continuous.comp_stronglyMeasurable
        (stronglyMeasurable_clm_apply hM stronglyMeasurable_const))).measurable
    have h2 : Measurable (fun x => inner ℝ w (M x (prev x))) :=
      (((innerSL ℝ w).continuous.comp_stronglyMeasurable
        (stronglyMeasurable_clm_apply hM hprev_m))).measurable
    refine ⟨f, StronglyMeasurable.ite (measurableSet_lt h1 h2) stronglyMeasurable_const hprev_m, ?_, ?_⟩
    · intro x
      dsimp [f]
      split_ifs
      · exact hys y List.mem_cons_self
      · exact hprev_K x
    · intro x
      obtain ⟨ih0, ihs⟩ := hprev_le x
      dsimp [f]
      split_ifs with hlt
      · refine ⟨hlt.le.trans ih0, fun z hz => ?_⟩
        rcases List.mem_cons.mp hz with rfl | hmem
        · exact le_rfl
        · exact hlt.le.trans (ihs z hmem)
      · refine ⟨ih0, fun z hz => ?_⟩
        rcases List.mem_cons.mp hz with rfl | hmem
        · exact le_of_not_gt hlt
        · exact ihs z hmem

lemma exists_pointwise_eps_selection {X : Type*} [MeasurableSpace X] {d n : ℕ}
    (M : X → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin n)))
    (hM : StronglyMeasurable M)
    (w : EuclideanSpace ℝ (Fin n))
    {K : Set (EuclideanSpace ℝ (Fin d))}
    (hK_ne : K.Nonempty) (hK_comp : IsCompact K)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ f : X → EuclideanSpace ℝ (Fin d),
      StronglyMeasurable f ∧
      (∀ x, f x ∈ K) ∧
      (∀ x, sInf ((fun y => inner ℝ w (M x y)) '' K) ≤ inner ℝ w (M x (f x))) ∧
      (∀ x, inner ℝ w (M x (f x)) ≤
        sInf ((fun y => inner ℝ w (M x y)) '' K) + ‖w‖ * δ * ‖M x‖) := by
  obtain ⟨t, htK, ht_fin, hcover⟩ := hK_comp.finite_cover_balls hδ
  have ⟨y_init, hy_init⟩ := hK_ne
  let ys : List (EuclideanSpace ℝ (Fin d)) := ht_fin.toFinset.toList
  have hys_K : ∀ y ∈ ys, y ∈ K := by
    intro y hy
    exact htK (ht_fin.mem_toFinset.mp (Finset.mem_toList.mp hy))
  obtain ⟨f, hfm, hfK, hfle⟩ := exists_measurableArgmin M hM w hy_init ys hys_K
  refine ⟨f, hfm, hfK, ?_, ?_⟩
  · intro x
    obtain ⟨y_min, _, hy_min_le, hmin_eq⟩ := sInf_inner_eq_min (M x) w hK_ne hK_comp
    rw [hmin_eq]
    exact hy_min_le (f x) (hfK x)
  · intro x
    obtain ⟨y_min, hy_minK, _, hmin_eq⟩ := sInf_inner_eq_min (M x) w hK_ne hK_comp
    rw [hmin_eq]
    have hmem_union := hcover hy_minK
    rw [Set.mem_iUnion₂] at hmem_union
    obtain ⟨u, hut, hu_ball⟩ := hmem_union
    have hu_ys : u ∈ ys := Finset.mem_toList.mpr (ht_fin.mem_toFinset.mpr hut)
    have hle_u : inner ℝ w (M x (f x)) ≤ inner ℝ w (M x u) := (hfle x).2 u hu_ys
    have hdist : ‖u - y_min‖ < δ := by
      rw [← dist_eq_norm, dist_comm]
      exact Metric.mem_ball.mp hu_ball
    have hdiff : inner ℝ w (M x u) - inner ℝ w (M x y_min) ≤ ‖w‖ * δ * ‖M x‖ := by
      have h1 : inner ℝ w (M x u) - inner ℝ w (M x y_min) = inner ℝ w (M x (u - y_min)) := by
        rw [map_sub, inner_sub_right]
      rw [h1]
      calc inner ℝ w (M x (u - y_min))
          ≤ ‖w‖ * ‖M x (u - y_min)‖ := real_inner_le_norm w _
        _ ≤ ‖w‖ * (‖M x‖ * ‖u - y_min‖) :=
            mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm (M x) _) (norm_nonneg _)
        _ ≤ ‖w‖ * (‖M x‖ * δ) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hdist.le (norm_nonneg _)) (norm_nonneg _)
        _ = ‖w‖ * δ * ‖M x‖ := by ring
    linarith

lemma integrable_sInf_inner {X : Type*} [MeasurableSpace X] (P : Measure X)
    {d n : ℕ}
    (M : X → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin n)))
    (hM : StronglyMeasurable M)
    (hM_int : Integrable (fun x => ‖M x‖) P)
    (w : EuclideanSpace ℝ (Fin n))
    {K : Set (EuclideanSpace ℝ (Fin d))}
    (hK_ne : K.Nonempty) (hK_comp : IsCompact K) :
    Integrable (fun x => sInf ((fun y => inner ℝ w (M x y)) '' K)) P := by
  let h : X → ℝ := fun x => sInf ((fun y => inner ℝ w (M x y)) '' K)
  have hmeas_h : Measurable h := by
    have hex : ∀ k : ℕ, ∃ f : X → EuclideanSpace ℝ (Fin d),
        StronglyMeasurable f ∧
        (∀ x, h x ≤ inner ℝ w (M x (f x))) ∧
        (∀ x, inner ℝ w (M x (f x)) ≤ h x + ‖w‖ * (1 / ((k : ℝ) + 1)) * ‖M x‖) := by
      intro k
      obtain ⟨f, hfm, _, hle1, hle2⟩ :=
        exists_pointwise_eps_selection M hM w hK_ne hK_comp (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 1))
      exact ⟨f, hfm, hle1, hle2⟩
    choose f hfm hle1 hle2 using hex
    refine measurable_of_tendsto_metrizable
      (f := fun k x => inner ℝ w (M x (f k x)))
      (fun k => ((innerSL ℝ w).continuous.comp_stronglyMeasurable
        (stronglyMeasurable_clm_apply hM (hfm k))).measurable)
      (tendsto_pi_nhds.mpr fun x => ?_)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
      (fun k => hle1 k x) (fun k => hle2 k x)
    have h0 : Tendsto (fun k : ℕ => ‖w‖ * (1 / ((k : ℝ) + 1)) * ‖M x‖) atTop (nhds 0) := by
      have hinv : Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1)) atTop (nhds 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      simpa using (hinv.const_mul ‖w‖).mul_const ‖M x‖
    simpa using tendsto_const_nhds.add h0
  obtain ⟨R, hR0, hKR⟩ := exists_norm_bound_of_isCompact hK_comp
  refine (hM_int.const_mul (‖w‖ * R)).mono' hmeas_h.aestronglyMeasurable ?_
  refine Eventually.of_forall fun x => ?_
  obtain ⟨y_min, hy_minK, _, hmin_eq⟩ := sInf_inner_eq_min (M x) w hK_ne hK_comp
  change ‖h x‖ ≤ ‖w‖ * R * ‖M x‖
  rw [show h x = inner ℝ w (M x y_min) from hmin_eq, Real.norm_eq_abs]
  calc |inner ℝ w (M x y_min)|
      ≤ ‖w‖ * ‖M x y_min‖ := abs_real_inner_le_norm w _
    _ ≤ ‖w‖ * (‖M x‖ * ‖y_min‖) :=
        mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm (M x) _) (norm_nonneg _)
    _ ≤ ‖w‖ * (‖M x‖ * R) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (hKR _ hy_minK) (norm_nonneg _)) (norm_nonneg _)
    _ = ‖w‖ * R * ‖M x‖ := by ring

lemma inner_integral_eq {X : Type*} [MeasurableSpace X] (P : Measure X)
    {n : ℕ} (w : EuclideanSpace ℝ (Fin n))
    {g : X → EuclideanSpace ℝ (Fin n)} (hg : Integrable g P) :
    inner ℝ w (∫ x, g x ∂P) = ∫ x, inner ℝ w (g x) ∂P := by
  exact ((innerSL ℝ w).integral_comp_comm hg).symm

lemma aumann_inner_ge_integral_sInf {X : Type*} [MeasurableSpace X] (P : Measure X)
    {d n : ℕ}
    (M : X → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin n)))
    (hM : StronglyMeasurable M)
    (hM_int : Integrable (fun x => ‖M x‖) P)
    {K : Set (EuclideanSpace ℝ (Fin d))}
    (hK_ne : K.Nonempty) (hK_comp : IsCompact K)
    (w : EuclideanSpace ℝ (Fin n))
    {z : EuclideanSpace ℝ (Fin n)} (hz : z ∈ OMA.S_mo_421444.aumannIntegral P M K) :
    ∫ x, sInf ((fun y => inner ℝ w (M x y)) '' K) ∂P ≤ inner ℝ w z := by
  obtain ⟨f, hfm, hfK, rfl⟩ := hz
  have hh_int : Integrable (fun x => sInf ((fun y => inner ℝ w (M x y)) '' K)) P :=
    integrable_sInf_inner P M hM hM_int w hK_ne hK_comp
  have hf_int : Integrable (fun x => M x (f x)) P :=
    integrable_clm_apply hM hM_int hK_comp hfm hfK
  rw [inner_integral_eq P w hf_int]
  have hinner_int : Integrable (fun x => inner ℝ w (M x (f x))) P :=
    (innerSL ℝ w).integrable_comp hf_int
  refine integral_mono_ae hh_int hinner_int ?_
  filter_upwards [hfK] with x hx
  obtain ⟨y_min, _, hy_min_le, hmin_eq⟩ := sInf_inner_eq_min (M x) w hK_ne hK_comp
  rw [hmin_eq]
  exact hy_min_le (f x) hx

lemma aumann_lmo_duality {X : Type*} [MeasurableSpace X] (P : Measure X)
    {d n : ℕ}
    (M : X → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin n)))
    (hM : StronglyMeasurable M)
    (hM_int : Integrable (fun x => ‖M x‖) P)
    {K : Set (EuclideanSpace ℝ (Fin d))}
    (hK_ne : K.Nonempty) (hK_comp : IsCompact K)
    (w : EuclideanSpace ℝ (Fin n)) :
    Integrable (fun x => sInf ((fun y => inner ℝ w (M x y)) '' K)) P ∧
    sInf ((fun z => inner ℝ w z) '' OMA.S_mo_421444.aumannIntegral P M K) =
      ∫ x, sInf ((fun y => inner ℝ w (M x y)) '' K) ∂P ∧
    (∀ ε : ℝ, 0 < ε →
      ∃ f : X → EuclideanSpace ℝ (Fin d),
        StronglyMeasurable f ∧ (∀ x, f x ∈ K) ∧
        (∫ x, M x (f x) ∂P) ∈ OMA.S_mo_421444.aumannIntegral P M K ∧
        inner ℝ w (∫ x, M x (f x) ∂P) ≤
          (∫ x, sInf ((fun y => inner ℝ w (M x y)) '' K) ∂P) + ε) := by
  have hh_int : Integrable (fun x => sInf ((fun y => inner ℝ w (M x y)) '' K)) P :=
    integrable_sInf_inner P M hM hM_int w hK_ne hK_comp
  have hI_nonneg : 0 ≤ ∫ x, ‖M x‖ ∂P := integral_nonneg (fun _ => norm_nonneg _)
  have heps : ∀ ε : ℝ, 0 < ε →
      ∃ f : X → EuclideanSpace ℝ (Fin d),
        StronglyMeasurable f ∧ (∀ x, f x ∈ K) ∧
        (∫ x, M x (f x) ∂P) ∈ OMA.S_mo_421444.aumannIntegral P M K ∧
        inner ℝ w (∫ x, M x (f x) ∂P) ≤
          (∫ x, sInf ((fun y => inner ℝ w (M x y)) '' K) ∂P) + ε := by
    intro ε hε
    let I := ∫ x, ‖M x‖ ∂P
    have hdenom : 0 < ‖w‖ * I + 1 := by positivity
    let δ := ε / (‖w‖ * I + 1)
    have hδ : 0 < δ := div_pos hε hdenom
    obtain ⟨f, hfm, hfK, _, hle⟩ :=
      exists_pointwise_eps_selection M hM w hK_ne hK_comp hδ
    have hf_int : Integrable (fun x => M x (f x)) P :=
      integrable_clm_apply hM hM_int hK_comp hfm.aestronglyMeasurable (Eventually.of_forall hfK)
    have hmem : (∫ x, M x (f x) ∂P) ∈ OMA.S_mo_421444.aumannIntegral P M K :=
      ⟨f, hfm.aestronglyMeasurable, Eventually.of_forall hfK, rfl⟩
    refine ⟨f, hfm, hfK, hmem, ?_⟩
    rw [inner_integral_eq P w hf_int]
    have hinner_int : Integrable (fun x => inner ℝ w (M x (f x))) P :=
      (innerSL ℝ w).integrable_comp hf_int
    calc ∫ x, inner ℝ w (M x (f x)) ∂P
        ≤ ∫ x, (sInf ((fun y => inner ℝ w (M x y)) '' K) + ‖w‖ * δ * ‖M x‖) ∂P :=
          integral_mono hinner_int (hh_int.add (hM_int.const_mul (‖w‖ * δ))) hle
      _ = (∫ x, sInf ((fun y => inner ℝ w (M x y)) '' K) ∂P) + ‖w‖ * δ * I := by
          rw [integral_add hh_int (hM_int.const_mul (‖w‖ * δ)), integral_const_mul]
      _ ≤ (∫ x, sInf ((fun y => inner ℝ w (M x y)) '' K) ∂P) + ε := by
          have hbound : ‖w‖ * δ * I ≤ ε := by
            have h1 : ‖w‖ * δ * I = ε * (‖w‖ * I / (‖w‖ * I + 1)) := by
              dsimp [δ]
              ring
            rw [h1]
            have h2 : ‖w‖ * I / (‖w‖ * I + 1) ≤ 1 := by
              rw [div_le_one hdenom]
              linarith
            nlinarith
          linarith
  have hlb : ∀ z ∈ OMA.S_mo_421444.aumannIntegral P M K,
      ∫ x, sInf ((fun y => inner ℝ w (M x y)) '' K) ∂P ≤ inner ℝ w z :=
    fun z hz => aumann_inner_ge_integral_sInf P M hM hM_int hK_ne hK_comp w hz
  have hbdd : BddBelow ((fun z => inner ℝ w z) '' OMA.S_mo_421444.aumannIntegral P M K) := by
    refine ⟨∫ x, sInf ((fun y => inner ℝ w (M x y)) '' K) ∂P, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    exact hlb z hz
  refine ⟨hh_int, ?_, heps⟩
  apply le_antisymm
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨f, _, _, hmem, hle⟩ := heps ε hε
    exact (csInf_le hbdd ⟨∫ x, M x (f x) ∂P, hmem, rfl⟩).trans hle
  · refine le_csInf ((aumann_nonempty P M hK_ne).image _) ?_
    rintro _ ⟨z, hz, rfl⟩
    exact hlb z hz

lemma hasDerivAt_line {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hφ_grad : ∀ x, HasGradientAt φ (g x) x)
    (x y : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    HasDerivAt (fun s : ℝ => φ (x + s • (y - x)))
      (inner ℝ (g (x + t • (y - x))) (y - x)) t := by
  have hline : HasDerivAt (fun s : ℝ => x + s • (y - x)) (y - x) t := by
    rw [hasDerivAt_iff_tendsto_slope_zero]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h (hh : h ≠ 0)
    have hsub : (x + (t + h) • (y - x)) - (x + t • (y - x)) = h • (y - x) := by
      rw [add_smul]
      abel
    rw [hsub, inv_smul_smul₀ hh]
  exact (hφ_grad (x + t • (y - x))).hasFDerivAt.comp_hasDerivAt t hline

lemma convex_first_order {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hφ_conv : ConvexOn ℝ Set.univ φ)
    (hφ_grad : ∀ x, HasGradientAt φ (g x) x)
    (x y : EuclideanSpace ℝ (Fin n)) :
    φ x + inner ℝ (g x) (y - x) ≤ φ y := by
  have hd : HasDerivAt (fun s : ℝ => φ (x + s • (y - x))) (inner ℝ (g x) (y - x)) 0 := by
    simpa using hasDerivAt_line hφ_grad x y 0
  have htend : Tendsto (fun t : ℝ => t⁻¹ • (φ (x + t • (y - x)) - φ x)) (𝓝[>] 0)
      (𝓝 (inner ℝ (g x) (y - x))) := by
    simpa only [zero_add, zero_smul, add_zero] using hd.tendsto_slope_zero_right
  have hle : ∀ᶠ t : ℝ in 𝓝[>] 0,
      t⁻¹ • (φ (x + t • (y - x)) - φ x) ≤ φ y - φ x := by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with t ht
    have ht0 : 0 < t := ht.1
    have ht1 : t < 1 := ht.2
    have heq : x + t • (y - x) = (1 - t) • x + t • y := by
      rw [smul_sub, sub_smul, one_smul]
      abel
    have hconv := hφ_conv.2 (Set.mem_univ x) (Set.mem_univ y)
      (show 0 ≤ 1 - t by linarith) ht0.le (by ring)
    simp only [smul_eq_mul] at hconv ⊢
    rw [heq]
    have hsub : φ ((1 - t) • x + t • y) - φ x ≤ t * (φ y - φ x) := by linarith
    have hmul := mul_le_mul_of_nonneg_left hsub (inv_nonneg.mpr ht0.le)
    rw [← mul_assoc, inv_mul_cancel₀ ht0.ne', one_mul] at hmul
    exact hmul
  have hlim : inner ℝ (g x) (y - x) ≤ φ y - φ x := le_of_tendsto htend hle
  linarith

lemma descent_lemma {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {L : NNReal}
    (hφ_grad : ∀ x, HasGradientAt φ (g x) x)
    (hg_lip : LipschitzWith L g)
    (x y : EuclideanSpace ℝ (Fin n)) :
    φ y ≤ φ x + inner ℝ (g x) (y - x) + ((L : ℝ) / 2) * ‖y - x‖ ^ 2 := by
  have hcont_line : Continuous (fun t : ℝ => x + t • (y - x)) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hcont_deriv : Continuous (fun t : ℝ => inner ℝ (g (x + t • (y - x))) (y - x)) :=
    Continuous.inner (hg_lip.continuous.comp hcont_line) continuous_const
  have hftc : ∫ t in (0 : ℝ)..1, inner ℝ (g (x + t • (y - x))) (y - x) = φ y - φ x := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => hasDerivAt_line hφ_grad x y t)
      (hcont_deriv.intervalIntegrable 0 1)
    simpa [one_smul, zero_smul] using h
  have hrhs_cont : Continuous (fun t : ℝ => inner ℝ (g x) (y - x) + (L : ℝ) * ‖y - x‖ ^ 2 * t) :=
    continuous_const.add (continuous_const.mul continuous_id)
  have hmono :
      ∫ t in (0 : ℝ)..1, inner ℝ (g (x + t • (y - x))) (y - x) ≤
      ∫ t in (0 : ℝ)..1, (inner ℝ (g x) (y - x) + (L : ℝ) * ‖y - x‖ ^ 2 * t) := by
    refine intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1)
      (hcont_deriv.intervalIntegrable 0 1) (hrhs_cont.intervalIntegrable 0 1) ?_
    intro t ht
    have ht0 : 0 ≤ t := ht.1
    have h1 : inner ℝ (g (x + t • (y - x))) (y - x) - inner ℝ (g x) (y - x) =
        inner ℝ (g (x + t • (y - x)) - g x) (y - x) := by
      rw [inner_sub_left]
    have h2 : inner ℝ (g (x + t • (y - x)) - g x) (y - x) ≤ (L : ℝ) * ‖y - x‖ ^ 2 * t := by
      calc inner ℝ (g (x + t • (y - x)) - g x) (y - x)
          ≤ ‖g (x + t • (y - x)) - g x‖ * ‖y - x‖ := real_inner_le_norm _ _
        _ = dist (g (x + t • (y - x))) (g x) * ‖y - x‖ := by rw [dist_eq_norm]
        _ ≤ ((L : ℝ) * dist (x + t • (y - x)) x) * ‖y - x‖ :=
            mul_le_mul_of_nonneg_right (hg_lip.dist_le_mul _ _) (norm_nonneg _)
        _ = (L : ℝ) * ‖t • (y - x)‖ * ‖y - x‖ := by
            rw [dist_eq_norm, add_sub_cancel_left]
        _ = (L : ℝ) * (|t| * ‖y - x‖) * ‖y - x‖ := by rw [norm_smul, Real.norm_eq_abs]
        _ = (L : ℝ) * (t * ‖y - x‖) * ‖y - x‖ := by rw [abs_of_nonneg ht0]
        _ = (L : ℝ) * ‖y - x‖ ^ 2 * t := by ring
    linarith
  have hint_rhs :
      ∫ t in (0 : ℝ)..1, (inner ℝ (g x) (y - x) + (L : ℝ) * ‖y - x‖ ^ 2 * t) =
      inner ℝ (g x) (y - x) + ((L : ℝ) / 2) * ‖y - x‖ ^ 2 := by
    have hlin_int : IntervalIntegrable (fun t : ℝ => (L : ℝ) * ‖y - x‖ ^ 2 * t) volume 0 1 :=
      (continuous_const.mul continuous_id).intervalIntegrable 0 1
    rw [intervalIntegral.integral_add intervalIntegrable_const hlin_int]
    rw [intervalIntegral.integral_const, intervalIntegral.integral_const_mul]
    have hid : ∫ t in (0 : ℝ)..1, t = (1 : ℝ) / 2 := by
      have hderiv : ∀ t : ℝ, HasDerivAt (fun s : ℝ => s ^ 2 / 2) t t := by
        intro t
        rw [hasDerivAt_iff_tendsto_slope_zero]
        have htend : Tendsto (fun h : ℝ => t + h / 2) (𝓝[≠] 0) (𝓝 t) := by
          have h1 : Tendsto (fun h : ℝ => t + h / 2) (𝓝 0) (𝓝 (t + 0 / 2)) :=
            tendsto_const_nhds.add (continuous_id.tendsto 0 |>.div_const 2)
          simpa using h1.mono_left nhdsWithin_le_nhds
        refine htend.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with h (hh : h ≠ 0)
        simp only [smul_eq_mul]
        field_simp [hh]
        ring
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t _ => hderiv t) (continuous_id.intervalIntegrable 0 1)
      norm_num at h
      exact h
    rw [hid]
    simp only [sub_zero, smul_eq_mul, one_mul]
    ring
  linarith

lemma fw_step_mem {n : ℕ} {A : Set (EuclideanSpace ℝ (Fin n))}
    (hA_conv : Convex ℝ A)
    {z s : ℕ → EuclideanSpace ℝ (Fin n)}
    (hz0 : z 0 ∈ A) (hs : ∀ k, s k ∈ A)
    (hrec : ∀ k, z (k + 1) = (1 - 2 / ((k : ℝ) + 2)) • z k + (2 / ((k : ℝ) + 2)) • s k) :
    ∀ k, z k ∈ A := by
  intro k
  induction k with
  | zero => exact hz0
  | succ k ih =>
    rw [hrec k]
    have hk : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    have hγ0 : 0 ≤ 2 / ((k : ℝ) + 2) := by positivity
    have hγ1 : 2 / ((k : ℝ) + 2) ≤ 1 := by
      rw [div_le_one hk]
      linarith [Nat.cast_nonneg (α := ℝ) k]
    exact hA_conv ih (hs k) (by linarith) hγ0 (by ring)

lemma fw_convergence_rate {n : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin n))}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {L : NNReal} {D δ : ℝ}
    (hD : 0 ≤ D) (hδ : 0 ≤ δ)
    (hdiam : ∀ z₁ ∈ A, ∀ z₂ ∈ A, ‖z₁ - z₂‖ ≤ D)
    (hφ_conv : ConvexOn ℝ Set.univ φ)
    (hφ_grad : ∀ x, HasGradientAt φ (g x) x)
    (hg_lip : LipschitzWith L g)
    {z s : ℕ → EuclideanSpace ℝ (Fin n)}
    (hz : ∀ k, z k ∈ A) (hs : ∀ k, s k ∈ A)
    (hrec : ∀ k, z (k + 1) = (1 - 2 / ((k : ℝ) + 2)) • z k + (2 / ((k : ℝ) + 2)) • s k)
    (hlmo : ∀ k, ∀ zStar ∈ A,
      inner ℝ (g (z k)) (s k) ≤ inner ℝ (g (z k)) zStar + δ / (2 * ((k : ℝ) + 2))) :
    ∀ k, 1 ≤ k → ∀ zStar ∈ A,
      φ (z k) - φ zStar ≤ (2 * (L : ℝ) * D ^ 2 + δ) / ((k : ℝ) + 2) := by
  intro k hk zStar hzStar
  have hstep : ∀ m : ℕ,
      φ (z (m + 1)) - φ zStar ≤
        (1 - 2 / ((m : ℝ) + 2)) * (φ (z m) - φ zStar) +
        (2 / ((m : ℝ) + 2)) * (δ / (2 * ((m : ℝ) + 2))) +
        ((L : ℝ) / 2) * (2 / ((m : ℝ) + 2)) ^ 2 * D ^ 2 := by
    intro m
    let γ : ℝ := 2 / ((m : ℝ) + 2)
    have hm_pos : (0 : ℝ) < (m : ℝ) + 2 := by positivity
    have hγ0 : 0 ≤ γ := by positivity
    have hdiff : z (m + 1) - z m = γ • (s m - z m) := by
      rw [hrec m, sub_smul, one_smul, smul_sub]
      abel
    have hdesc := descent_lemma hφ_grad hg_lip (z m) (z (m + 1))
    rw [hdiff] at hdesc
    have hnorm : ‖γ • (s m - z m)‖ ≤ γ * D := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hγ0]
      exact mul_le_mul_of_nonneg_left (hdiam _ (hs m) _ (hz m)) hγ0
    have hsq : ‖γ • (s m - z m)‖ ^ 2 ≤ γ ^ 2 * D ^ 2 := by
      have h1 : ‖γ • (s m - z m)‖ ^ 2 ≤ (γ * D) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hnorm 2
      linarith [mul_pow γ D 2]
    have hL0 : 0 ≤ (L : ℝ) / 2 := by positivity
    have hquad : ((L : ℝ) / 2) * ‖γ • (s m - z m)‖ ^ 2 ≤ ((L : ℝ) / 2) * γ ^ 2 * D ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_left hsq hL0
      linarith
    have hfo := convex_first_order hφ_conv hφ_grad (z m) zStar
    have hlin : inner ℝ (g (z m)) (s m - z m) ≤
        φ zStar - φ (z m) + δ / (2 * ((m : ℝ) + 2)) := by
      have h1 := hlmo m zStar hzStar
      have h2 : inner ℝ (g (z m)) (s m - z m) =
          inner ℝ (g (z m)) (s m) - inner ℝ (g (z m)) (z m) := inner_sub_right _ _ _
      have h3 : inner ℝ (g (z m)) (zStar - z m) =
          inner ℝ (g (z m)) zStar - inner ℝ (g (z m)) (z m) := inner_sub_right _ _ _
      linarith
    have hinner : inner ℝ (g (z m)) (γ • (s m - z m)) ≤
        γ * (φ zStar - φ (z m) + δ / (2 * ((m : ℝ) + 2))) := by
      rw [inner_smul_right]
      exact mul_le_mul_of_nonneg_left hlin hγ0
    have hcomb : φ (z (m + 1)) - φ zStar ≤
        (1 - γ) * (φ (z m) - φ zStar) +
        γ * (δ / (2 * ((m : ℝ) + 2))) +
        ((L : ℝ) / 2) * γ ^ 2 * D ^ 2 := by
      linarith
    exact hcomb
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  clear hk
  induction m with
  | zero =>
    have h0 := hstep 0
    simp only [Nat.cast_zero, zero_add] at h0 ⊢
    have hLD : 0 ≤ (L : ℝ) * D ^ 2 := by positivity
    linarith
  | succ m ih =>
    have hms := hstep (m + 1)
    let C : ℝ := 2 * (L : ℝ) * D ^ 2 + δ
    have hC0 : 0 ≤ C := by positivity
    have hpos1 : (0 : ℝ) < (m : ℝ) + 3 := by positivity
    have hpos2 : (0 : ℝ) < (m : ℝ) + 4 := by positivity
    have hcast1 : ((m + 1 : ℕ) : ℝ) + 2 = (m : ℝ) + 3 := by push_cast; ring
    have hcast2 : ((m + 1 + 1 : ℕ) : ℝ) + 2 = (m : ℝ) + 4 := by push_cast; ring
    rw [hcast1] at hms ih
    rw [hcast2]
    have hcoef_nonneg : 0 ≤ 1 - 2 / ((m : ℝ) + 3) := by
      have hle : 2 / ((m : ℝ) + 3) ≤ 1 := by
        rw [div_le_one hpos1]
        linarith [Nat.cast_nonneg (α := ℝ) m]
      linarith
    have hmul := mul_le_mul_of_nonneg_left ih hcoef_nonneg
    have hcomb : φ (z (m + 1 + 1)) - φ zStar ≤
        (1 - 2 / ((m : ℝ) + 3)) * (C / ((m : ℝ) + 3)) +
        (2 / ((m : ℝ) + 3)) * (δ / (2 * ((m : ℝ) + 3))) +
        ((L : ℝ) / 2) * (2 / ((m : ℝ) + 3)) ^ 2 * D ^ 2 := by
      exact hms.trans (by linarith)
    have halg :
        (1 - 2 / ((m : ℝ) + 3)) * (C / ((m : ℝ) + 3)) +
        (2 / ((m : ℝ) + 3)) * (δ / (2 * ((m : ℝ) + 3))) +
        ((L : ℝ) / 2) * (2 / ((m : ℝ) + 3)) ^ 2 * D ^ 2 =
        C * ((m : ℝ) + 2) / ((m : ℝ) + 3) ^ 2 := by
      dsimp [C]
      field_simp [hpos1.ne']
      ring
    rw [halg] at hcomb
    have hineq : C * ((m : ℝ) + 2) / ((m : ℝ) + 3) ^ 2 ≤ C / ((m : ℝ) + 4) := by
      rw [div_le_div_iff₀ (sq_pos_of_pos hpos1) hpos2]
      have hdiff : ((m : ℝ) + 3) ^ 2 - ((m : ℝ) + 2) * ((m : ℝ) + 4) = 1 := by ring
      nlinarith
    exact hcomb.trans hineq

end OMA.P_mo_421444

open OMA.S_mo_421444 OMA.P_mo_421444

theorem OMA.solution : type_of% @OMA.S_mo_421444.main := by
  intro X _ P _ d n M K hM hM_int hK_ne hK_comp hK_conv
  have hA_ne := aumann_nonempty P M hK_ne
  have hA_conv := aumann_convex P M hM hM_int hK_comp hK_conv
  have hduality := fun w => aumann_lmo_duality P M hM hM_int hK_ne hK_comp w
  refine ⟨⟨hA_ne, hA_conv, fun R hR hKR => aumann_diam P M hM hM_int hK_comp hR hKR⟩,
    hduality, ?_⟩
  intro φ g L R hR hKR hφ_conv hφ_grad hg_lip
  dsimp only
  set D : ℝ := 2 * R * ∫ x, ‖M x‖ ∂P
  have hD : 0 ≤ D := mul_nonneg (mul_nonneg (by norm_num) hR)
    (integral_nonneg fun _ => norm_nonneg _)
  have hdiam : ∀ z₁ ∈ aumannIntegral P M K, ∀ z₂ ∈ aumannIntegral P M K, ‖z₁ - z₂‖ ≤ D :=
    aumann_diam P M hM hM_int hK_comp hR hKR
  constructor
  · intro δ hδ
    have hsel : ∀ (k : ℕ) (z_curr : EuclideanSpace ℝ (Fin n)),
        ∃ f : X → EuclideanSpace ℝ (Fin d),
          StronglyMeasurable f ∧ (∀ x, f x ∈ K) ∧
          (∫ x, M x (f x) ∂P) ∈ aumannIntegral P M K ∧
          inner ℝ (g z_curr) (∫ x, M x (f x) ∂P) ≤
            (∫ x, sInf ((fun y => inner ℝ (g z_curr) (M x y)) '' K) ∂P) +
            δ / (2 * ((k : ℝ) + 2)) := by
      intro k z_curr
      exact (hduality (g z_curr)).2.2 (δ / (2 * ((k : ℝ) + 2))) (by positivity)
    choose f_of hf_meas hf_K hs_mem hs_opt using hsel
    let s_of : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
      fun k z_curr => ∫ x, M x (f_of k z_curr x) ∂P
    obtain ⟨z₀, hz₀⟩ := hA_ne
    let z : ℕ → EuclideanSpace ℝ (Fin n) :=
      Nat.rec z₀ (fun k z_k =>
        (1 - 2 / ((k : ℝ) + 2)) • z_k + (2 / ((k : ℝ) + 2)) • s_of k z_k)
    let s : ℕ → EuclideanSpace ℝ (Fin n) := fun k => s_of k (z k)
    have hrec : ∀ k, z (k + 1) =
        (1 - 2 / ((k : ℝ) + 2)) • z k + (2 / ((k : ℝ) + 2)) • s k := fun _ => rfl
    have hsA : ∀ k, s k ∈ aumannIntegral P M K := fun k => hs_mem k (z k)
    have hzA : ∀ k, z k ∈ aumannIntegral P M K := fw_step_mem hA_conv hz₀ hsA hrec
    have hlmo : ∀ k, ∀ zStar ∈ aumannIntegral P M K,
        inner ℝ (g (z k)) (s k) ≤
          inner ℝ (g (z k)) zStar + δ / (2 * ((k : ℝ) + 2)) := by
      intro k zStar hzStar
      have h1 : inner ℝ (g (z k)) (s k) ≤
          (∫ x, sInf ((fun y => inner ℝ (g (z k)) (M x y)) '' K) ∂P) +
          δ / (2 * ((k : ℝ) + 2)) := hs_opt k (z k)
      have h2 : ∫ x, sInf ((fun y => inner ℝ (g (z k)) (M x y)) '' K) ∂P ≤
          inner ℝ (g (z k)) zStar :=
        aumann_inner_ge_integral_sInf P M hM hM_int hK_ne hK_comp (g (z k)) hzStar
      linarith
    refine ⟨z, s, hzA, fun k => ⟨f_of k (z k), hf_meas k (z k), hf_K k (z k), rfl⟩,
      hrec, fw_convergence_rate hD hδ.le hdiam hφ_conv hφ_grad hg_lip hzA hsA hrec hlmo⟩
  · intro z s hz0 hsA hlmo hrec
    have hzA : ∀ k, z k ∈ aumannIntegral P M K := fw_step_mem hA_conv hz0 hsA hrec
    refine ⟨hzA, ?_⟩
    have hrate := fw_convergence_rate (δ := 0) hD le_rfl hdiam hφ_conv hφ_grad hg_lip hzA hsA hrec
      (fun k zStar hzStar => by simpa using hlmo k zStar hzStar)
    intro k hk zStar hzStar
    simpa using hrate k hk zStar hzStar
