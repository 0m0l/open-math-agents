import OMAStatements.S_mo_199540
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

open MeasureTheory Filter Set
open scoped Topology ENNReal InnerProductSpace
open OMA.S_mo_199540

noncomputable section

section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private theorem differences_dense [CompleteSpace H] {I : Type*} (P : I → H →L[ℝ] H)
    (hP : ∀ i x, ‖P i x‖ ≤ ‖x‖) (hFixed : ∀ x, (∀ i, P i x = x) → x = 0)
    (G : Set H) (hG : Dense G) :
    (Submodule.span ℝ (differences P G)).topologicalClosure = ⊤ := by
  let S := Submodule.span ℝ (differences P G)
  have hOrtho : Sᗮ = ⊥ := by
    apply le_antisymm _ bot_le
    intro x hx
    rw [Submodule.mem_bot]
    apply hFixed x
    intro i
    let F := {g : H | ⟪g - P i g, x⟫_ℝ = 0}
    have hFClosed : IsClosed F := isClosed_eq (by fun_prop) continuous_const
    have hFG : G ⊆ F := by
      intro g hg
      exact S.inner_right_of_mem_orthogonal
        (Submodule.subset_span ⟨i, g, hg, rfl⟩) hx
    have hInner : ⟪x - P i x, x⟫_ℝ = 0 := closure_minimal hFG hFClosed (hG x)
    rw [inner_sub_left, real_inner_self_eq_norm_sq] at hInner
    have hSwap : ⟪x, P i x⟫_ℝ = ‖x‖ ^ 2 := by
      rw [real_inner_comm]
      linarith
    have hLe : ‖P i x‖ ^ 2 ≤ ‖x‖ ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2 (hP i x)
    have hZero : ‖x - P i x‖ ^ 2 = 0 := by
      apply le_antisymm _ (sq_nonneg _)
      rw [norm_sub_sq_real, hSwap]
      linarith
    have hX : x - P i x = 0 := by
      by_contra h
      exact (pow_ne_zero 2 (norm_pos_iff.mpr h).ne') hZero
    exact (sub_eq_zero.mp hX).symm
  change S.topologicalClosure = ⊤
  rw [← S.orthogonal_orthogonal_eq_closure, hOrtho]
  simp

private theorem occupation_transfer [CompleteSpace H] {I : Type*} (P : I → H →L[ℝ] H)
    (hP : ∀ i x, ‖P i x‖ ≤ ‖x‖) (hFixed : ∀ x, (∀ i, P i x = x) → x = 0)
    (G : Set H) (hG : Dense G) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : ℕ → H →L[ℝ] E) (hA : ∀ n x, ‖A n x‖ ≤ ‖x‖)
    (hD : ∀ i g, g ∈ G → Tendsto (fun n => A n (g - P i g)) atTop (𝓝 0)) :
    ∀ x : H, Tendsto (fun n => A n x) atTop (𝓝 0) := by
  let D := differences P G
  let S := Submodule.span ℝ D
  have hDense : S.topologicalClosure = ⊤ := differences_dense P hP hFixed G hG
  have hT : ∀ y ∈ S, Tendsto (fun n => A n y) atTop (𝓝 0) := by
    intro y hy
    refine Submodule.span_induction (p := fun z _ => Tendsto (fun n => A n z) atTop (𝓝 0))
      ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨i, g, hg, rfl⟩
      exact hD i g hg
    · simpa only [map_zero] using (tendsto_const_nhds (f := atTop) (x := (0 : E)))
    · intro a b _ _ ha hb
      simpa only [map_add, add_zero] using ha.add hb
    · intro k a _ ha
      simpa only [map_smul, smul_zero] using tendsto_const_nhds.smul ha (c := k)
  intro x
  have hx : x ∈ closure (S : Set H) := by
    change x ∈ S.topologicalClosure
    rw [hDense]
    trivial
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨y, hy, hxy⟩ := Metric.mem_closure_iff.1 hx (ε / 2) (by positivity)
  have hCl : ‖x - y‖ < ε / 2 := by simpa only [dist_eq_norm] using hxy
  filter_upwards [(hT y hy).eventually (Metric.ball_mem_nhds (0 : E) (half_pos hε))] with n hn
  have hYn : ‖A n y‖ < ε / 2 := by
    simpa only [Metric.mem_ball, dist_zero_right] using hn
  rw [dist_zero_right]
  calc
    _ = ‖A n (x - y) + A n y‖ := by rw [map_sub, sub_add_cancel]
    _ ≤ ‖A n (x - y)‖ + ‖A n y‖ := norm_add_le _ _
    _ ≤ ‖x - y‖ + ‖A n y‖ := add_le_add (hA _ _) le_rfl
    _ < ε := by linarith

end

private theorem strip_volume (T h : ℝ) (hh : 0 ≤ h) :
    ((volume.restrict (Ioc (0 : ℝ) T)).prod (volume.restrict (Ioc (0 : ℝ) T))) (strip h) ≤
      ENNReal.ofReal (2 * h * T) := by
  let τ : Measure ℝ := volume.restrict (Ioc (0 : ℝ) T)
  have hτ : τ univ = ENNReal.ofReal T := by simp [τ, Real.volume_Ioc]
  have hG : MeasurableSet (strip h) :=
    (isOpen_lt (continuous_fst.sub continuous_snd).abs continuous_const).measurableSet
  have hSection (s : ℝ) : τ (Prod.mk s ⁻¹' strip h) ≤ ENNReal.ofReal (2 * h) := by
    have hSub : Prod.mk s ⁻¹' strip h ⊆ Ioo (s - h) (s + h) := by
      intro t ht
      have ht' : |s - t| < h := ht
      obtain ⟨hl, hr⟩ := abs_lt.1 ht'
      exact ⟨by linarith, by linarith⟩
    calc
      _ ≤ volume (Prod.mk s ⁻¹' strip h) := Measure.restrict_le_self _
      _ ≤ volume (Ioo (s - h) (s + h)) := measure_mono hSub
      _ = _ := by rw [Real.volume_Ioo]; congr 1; ring
  change (τ.prod τ) (strip h) ≤ _
  rw [Measure.prod_apply hG]
  calc
    _ ≤ ∫⁻ _ : ℝ, ENNReal.ofReal (2 * h) ∂τ := lintegral_mono hSection
    _ = _ := by rw [lintegral_const, hτ, ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * h)]

private theorem integrable_lag_product {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (τ : Measure ℝ) [IsFiniteMeasure τ]
    (d : ℝ × Ω → ℝ) (hd : Measurable d) (B : ℝ) (hB : 0 ≤ B)
    (hBound : ∀ p, |d p| ≤ B) :
    Integrable (fun p : (ℝ × ℝ) × Ω => d (p.1.1, p.2) * d (p.1.2, p.2)) ((τ.prod τ).prod μ) := by
  have hM : Measurable (fun p : (ℝ × ℝ) × Ω => d (p.1.1, p.2) * d (p.1.2, p.2)) :=
    (hd.comp (measurable_fst.fst.prodMk measurable_snd)).mul
      (hd.comp (measurable_fst.snd.prodMk measurable_snd))
  refine (integrable_const (B ^ 2)).mono' hM.aestronglyMeasurable (Eventually.of_forall fun p => ?_)
  rw [Real.norm_eq_abs, abs_mul, pow_two]
  exact mul_le_mul (hBound _) (hBound _) (abs_nonneg _) hB

private theorem occupation_covariance_identity {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (d : ℝ × Ω → ℝ) (hd : Measurable d) (B : ℝ) (hB : 0 ≤ B)
    (hBound : ∀ p, |d p| ≤ B) (T : ℝ) :
    (∫ ω, occupation T (fun s => d (s, ω)) ^ 2 ∂μ) =
      ∫ z, (∫ ω, d (z.1, ω) * d (z.2, ω) ∂μ) ∂((volume.restrict (Ioc (0 : ℝ) T)).prod
        (volume.restrict (Ioc (0 : ℝ) T))) := by
  let τ : Measure ℝ := volume.restrict (Ioc (0 : ℝ) T)
  have hFinite : IsFiniteMeasure τ := ⟨by simp [τ, Real.volume_Ioc]⟩
  let K : (ℝ × ℝ) × Ω → ℝ := fun p => d (p.1.1, p.2) * d (p.1.2, p.2)
  have hK : Integrable K ((τ.prod τ).prod μ) := integrable_lag_product μ τ d hd B hB hBound
  calc
    _ = ∫ ω, (∫ p : ℝ × ℝ, K (p, ω) ∂τ.prod τ) ∂μ := by
      apply integral_congr_ae
      filter_upwards [] with ω
      unfold occupation K
      rw [pow_two]
      exact (integral_prod_mul (μ := τ) (ν := τ) (fun s => d (s, ω)) (fun t => d (t, ω))).symm
    _ = _ := (integral_prod_symm _ hK).symm.trans (integral_prod _ hK)

private theorem strip_covariance_second_moment {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (d : ℝ × Ω → ℝ) (hd : Measurable d)
    (B : ℝ) (hB : 0 ≤ B) (hBound : ∀ p, |d p| ≤ B)
    (h : ℝ) (hh : 0 ≤ h)
    (hCov : ∀ s t : ℝ, h ≤ |s - t| → (∫ ω, d (s, ω) * d (t, ω) ∂μ) = 0)
    (T : ℝ) (hT : 0 ≤ T) :
    (∫ ω, occupation T (fun s => d (s, ω)) ^ 2 ∂μ) ≤ 2 * h * T * B ^ 2 := by
  let τ : Measure ℝ := volume.restrict (Ioc (0 : ℝ) T)
  have hFinite : IsFiniteMeasure τ := ⟨by simp [τ, Real.volume_Ioc]⟩
  let K : (ℝ × ℝ) × Ω → ℝ := fun p => d (p.1.1, p.2) * d (p.1.2, p.2)
  let C : ℝ × ℝ → ℝ := fun p => ∫ ω, K (p, ω) ∂μ
  have hKmeas : Measurable K := by
    unfold K
    exact (hd.comp (measurable_fst.fst.prodMk measurable_snd)).mul
      (hd.comp (measurable_fst.snd.prodMk measurable_snd))
  have hKbound (p : (ℝ × ℝ) × Ω) : |K p| ≤ B ^ 2 := by
    unfold K
    rw [abs_mul, pow_two]
    exact mul_le_mul (hBound _) (hBound _) (abs_nonneg _) hB
  have hK : Integrable K ((τ.prod τ).prod μ) :=
    integrable_lag_product μ τ d hd B hB hBound
  have hCi : Integrable C (τ.prod τ) := hK.integral_prod_left
  have hCp (p : ℝ × ℝ) : |C p| ≤ B ^ 2 := by
    have hKp : Integrable (fun ω => K (p, ω)) μ :=
      (integrable_const (B ^ 2)).mono'
        (hKmeas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
        (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hKbound (p, ω))
    calc
      _ ≤ ∫ ω, |K (p, ω)| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ _ : Ω, B ^ 2 ∂μ := integral_mono hKp.abs (integrable_const _) (fun ω => hKbound (p, ω))
      _ = _ := by simp
  have hStrip : MeasurableSet (strip h) :=
    (isOpen_lt (continuous_fst.sub continuous_snd).abs continuous_const).measurableSet
  have hMajor (p : ℝ × ℝ) : C p ≤ (strip h).indicator (fun _ => B ^ 2) p := by
    by_cases hp : p ∈ strip h
    · rw [indicator_of_mem hp]
      exact (le_abs_self _).trans (hCp p)
    · rw [indicator_of_notMem hp]
      have hFar : h ≤ |p.1 - p.2| := le_of_not_gt hp
      exact (hCov p.1 p.2 hFar).le
  have hVol := strip_volume T h hh
  have hVolReal : (τ.prod τ).real (strip h) ≤ 2 * h * T := by
    change ((τ.prod τ) (strip h)).toReal ≤ _
    have hc : 0 ≤ 2 * h * T := by positivity
    have hUpper := ENNReal.toReal_mono ENNReal.ofReal_ne_top hVol
    rwa [ENNReal.toReal_ofReal hc] at hUpper
  calc
    _ = ∫ p, C p ∂τ.prod τ := occupation_covariance_identity μ d hd B hB hBound T
    _ ≤ ∫ p, (strip h).indicator (fun _ => B ^ 2) p ∂τ.prod τ :=
      integral_mono hCi ((integrable_const _).indicator hStrip) hMajor
    _ = (τ.prod τ).real (strip h) * B ^ 2 := by
      rw [integral_indicator hStrip, setIntegral_const, smul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hVolReal (sq_nonneg B)

private theorem interval_integrable_of_bound (f : ℝ → ℝ) (hf : Measurable f)
    (M : ℝ) (hM : ∀ t, |f t| ≤ M) (a b : ℝ) :
    IntervalIntegrable f volume a b := by
  rw [intervalIntegrable_iff]
  let τ : Measure ℝ := volume.restrict (uIoc a b)
  have hτ : IsFiniteMeasure τ := ⟨by simp [τ, uIoc, Real.volume_Ioc]⟩
  exact (integrable_const (μ := τ) M).mono' hf.aestronglyMeasurable
    (Eventually.of_forall fun s => by simpa only [Real.norm_eq_abs] using hM s)

private theorem occupation_bound (T : ℝ) (hT : 0 ≤ T) (f : ℝ → ℝ) (M : ℝ)
    (hM : ∀ t, |f t| ≤ M) :
    |occupation T f| ≤ T * M := by
  unfold occupation
  rw [← intervalIntegral.integral_of_le hT, ← Real.norm_eq_abs]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := 0) (b := T) (f := f) (C := M) (fun s _ => by simpa only [Real.norm_eq_abs] using hM s)
  simpa only [sub_zero, abs_of_nonneg hT, mul_comm] using h

private theorem occupation_shift_error (f : ℝ → ℝ) (hf : Measurable f) (M : ℝ)
    (hM : ∀ t, |f t| ≤ M) (T h : ℝ) (hT : 0 ≤ T) (hh : 0 ≤ h) :
    |occupation T f - occupation T (fun t => f (t + h))| ≤ 2 * h * M := by
  have hi (a b : ℝ) : IntervalIntegrable f volume a b :=
    interval_integrable_of_bound f hf M hM a b
  have h₁ := intervalIntegral.integral_add_adjacent_intervals (hi 0 h) (hi h (T + h))
  have h₂ := intervalIntegral.integral_add_adjacent_intervals (hi 0 T) (hi T (T + h))
  have hShift : occupation T f - occupation T (fun t => f (t + h)) =
      (∫ t in (0 : ℝ)..h, f t) - ∫ t in T..(T + h), f t := by
    unfold occupation
    rw [← intervalIntegral.integral_of_le hT, ← intervalIntegral.integral_of_le hT,
      intervalIntegral.integral_comp_add_right, zero_add]
    linarith
  rw [hShift, sub_eq_add_neg]
  have hb₀ : |∫ t in (0 : ℝ)..h, f t| ≤ h * M := by
    rw [intervalIntegral.integral_of_le hh]
    exact occupation_bound h hh f M hM
  have hb₁ : |∫ t in T..(T + h), f t| ≤ h * M := by
    rw [← Real.norm_eq_abs]
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := T) (b := T + h) (f := f) (C := M)
      (fun s _ => by simpa only [Real.norm_eq_abs] using hM s)
    simpa only [add_sub_cancel_left, abs_of_nonneg hh, mul_comm] using hb
  apply (abs_add_le _ _).trans
  rw [abs_neg]
  linarith

private theorem integrable_bounded {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {f : Ω → ℝ} (hf : Measurable f) {M : ℝ} (hM : ∀ ω, |f ω| ≤ M) :
    Integrable f μ :=
  (integrable_const M).mono' hf.aestronglyMeasurable
    (Eventually.of_forall fun ω => by simpa only [Real.norm_eq_abs] using hM ω)

private theorem lagged_orthogonality {Ω : Type*} [base : MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (F : ℝ → MeasurableSpace Ω) (hF : Monotone F) (hLe : ∀ t, F t ≤ base)
    (h : ℝ) (d : ℝ × Ω → ℝ) (hd : Measurable d)
    (B : ℝ) (hB : 0 ≤ B) (hBd : ∀ z, |d z| ≤ B)
    (hAdapt : ∀ t, @Measurable Ω ℝ (F (t + h)) _ (fun ω => d (t, ω)))
    (hMart : ∀ t, μ[fun ω => d (t, ω) | F t] =ᵐ[μ] 0) :
    ∀ s t : ℝ, h ≤ |s - t| → (∫ ω, d (s, ω) * d (t, ω) ∂μ) = 0 := by
  have hOn (s t : ℝ) (hst : s + h ≤ t) : (∫ ω, d (s, ω) * d (t, ω) ∂μ) = 0 := by
    let u := fun ω => d (s, ω)
    let v := fun ω => d (t, ω)
    have hu : Measurable u := hd.comp (measurable_const.prodMk measurable_id)
    have hv : Measurable v := hd.comp (measurable_const.prodMk measurable_id)
    have hvI : Integrable v μ := integrable_bounded hv (fun ω => hBd (t, ω))
    have hPair : Integrable (u * v) μ := integrable_bounded (hu.mul hv) (M := B ^ 2) (fun ω => by
      change |d (s, ω) * d (t, ω)| ≤ B ^ 2
      rw [abs_mul, pow_two]
      exact mul_le_mul (hBd _) (hBd _) (abs_nonneg _) hB)
    have huF : @Measurable Ω ℝ (F t) _ u :=
      (hAdapt s).mono (hF hst) le_rfl
    have hPull := condExp_mul_of_stronglyMeasurable_left (m := F t)
      huF.stronglyMeasurable hPair hvI
    change (∫ ω, (u * v) ω ∂μ) = _
    rw [← integral_condExp (f := u * v) (hLe t)]
    calc
      _ = ∫ ω, (u * μ[v | F t]) ω ∂μ := integral_congr_ae hPull
      _ = _ := by
        rw [← integral_zero (α := Ω) (μ := μ) (G := ℝ)]
        apply integral_congr_ae
        filter_upwards [hMart t] with ω hω
        change u ω * μ[v | F t] ω = 0
        rw [show μ[v | F t] ω = 0 from hω, mul_zero]
  intro s t hst
  rcases le_total s t with hst' | hts'
  · rw [abs_of_nonpos (sub_nonpos.mpr hst')] at hst
    exact hOn s t (by linarith)
  · rw [abs_of_nonneg (sub_nonneg.mpr hts')] at hst
    simpa only [mul_comm] using hOn t s (by linarith)

private theorem measurable_occupation {Ω : Type*} [MeasurableSpace Ω] (T : ℝ)
    (g : ℝ × Ω → ℝ) (hg : Measurable g) :
    Measurable (fun ω => occupation T (fun s => g (s, ω))) := by
  unfold occupation
  exact (hg.comp measurable_swap).stronglyMeasurable.integral_prod_right'.measurable

private theorem lagged_occupation_second_moment {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (f p : ℝ × Ω → ℝ) (hf : Measurable f) (hp : Measurable p)
    (M : ℝ) (hM : 0 ≤ M) (hfb : ∀ z, |f z| ≤ M) (hpb : ∀ z, |p z| ≤ M)
    (h T : ℝ) (hh : 0 ≤ h) (hT : 0 < T)
    (hCov : ∀ s t : ℝ, h ≤ |s - t| →
      (∫ ω, laggedIncrement h f p (s, ω) * laggedIncrement h f p (t, ω) ∂μ) = 0) :
    (∫ ω, ((occupation T (fun s => f (s, ω) - p (s, ω))) / T) ^ 2 ∂μ) ≤
      16 * h * M ^ 2 / T + 8 * h ^ 2 * M ^ 2 / T ^ 2 := by
  let F : ℝ × Ω → ℝ := fun z => f (z.1 + h, z.2)
  let d := laggedIncrement h f p
  let A := fun ω => occupation T (fun s => f (s, ω) - p (s, ω))
  let D := fun ω => occupation T (fun s => d (s, ω))
  let E := fun ω => occupation T (fun s => f (s, ω)) - occupation T (fun s => F (s, ω))
  have hF : Measurable F := hf.comp ((measurable_fst.add_const h).prodMk measurable_snd)
  have hd : Measurable d := hF.sub hp
  have hbDiff (u v : ℝ) (hu : |u| ≤ M) (hv : |v| ≤ M) : |u - v| ≤ 2 * M := by
    rw [sub_eq_add_neg]
    exact (abs_add_le _ _).trans (by rw [abs_neg]; linarith)
  have hBd (z : ℝ × Ω) : |d z| ≤ 2 * M := hbDiff _ _ (hfb _) (hpb _)
  have hBa (z : ℝ × Ω) : |f z - p z| ≤ 2 * M := hbDiff _ _ (hfb _) (hpb _)
  have hGI (g : ℝ × Ω → ℝ) (hg : Measurable g) (hgB : ∀ z, |g z| ≤ M) (ω : Ω) :
      Integrable (fun s => g (s, ω)) (volume.restrict (Ioc (0 : ℝ) T)) :=
    (interval_integrable_of_bound _ (hg.comp (measurable_id.prodMk measurable_const))
      M (fun s => hgB (s, ω)) 0 T).1
  have hAEq (ω : Ω) : A ω = D ω + E ω := by
    unfold A D E occupation
    rw [integral_sub (hGI f hf hfb ω) (hGI p hp hpb ω)]
    have hDs : (∫ s in Ioc (0 : ℝ) T, d (s, ω)) =
        (∫ s in Ioc (0 : ℝ) T, F (s, ω)) - ∫ s in Ioc (0 : ℝ) T, p (s, ω) :=
      integral_sub (hGI F hF (fun z => hfb _) ω) (hGI p hp hpb ω)
    rw [hDs]
    ring
  have hAmeas : Measurable A := measurable_occupation T _ (hf.sub hp)
  have hDmeas : Measurable D := measurable_occupation T d hd
  have hEmeas : Measurable E :=
    (measurable_occupation T f hf).sub (measurable_occupation T F hF)
  have hEbound (ω : Ω) : |E ω| ≤ 2 * h * M :=
    occupation_shift_error (fun s => f (s, ω)) (hf.comp (measurable_id.prodMk measurable_const))
      M (fun s => hfb _) T h hT.le hh
  have hDmoment : (∫ ω, D ω ^ 2 ∂μ) ≤ 2 * h * T * (2 * M) ^ 2 :=
    strip_covariance_second_moment μ d hd (2 * M) (by positivity) hBd h hh hCov T hT.le
  have hSqIntegral (a : Ω → ℝ) (ha : Measurable a) (K : ℝ) (hK : 0 ≤ K)
      (hKa : ∀ ω, |a ω| ≤ K) :
      Integrable (fun ω => a ω ^ 2) μ := integrable_bounded (ha.pow_const _) (fun ω => by
    rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
    exact (sq_le_sq₀ (abs_nonneg _) hK).2 (hKa ω))
  have hAI : Integrable (fun ω => A ω ^ 2) μ :=
    hSqIntegral A hAmeas (T * (2 * M)) (by positivity) (fun ω =>
      occupation_bound T hT.le _ (2 * M) (fun s => hBa (s, ω)))
  have hDI : Integrable (fun ω => D ω ^ 2) μ :=
    hSqIntegral D hDmeas (T * (2 * M)) (by positivity) (fun ω =>
      occupation_bound T hT.le _ (2 * M) (fun s => hBd (s, ω)))
  have hEI : Integrable (fun ω => E ω ^ 2) μ :=
    hSqIntegral E hEmeas (2 * h * M) (by positivity) hEbound
  have hEmoment : (∫ ω, E ω ^ 2 ∂μ) ≤ (2 * h * M) ^ 2 := by
    calc
      _ ≤ ∫ _ : Ω, (2 * h * M) ^ 2 ∂μ := integral_mono hEI (integrable_const _) (fun ω => by
        rw [← sq_abs]
        exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).2 (hEbound ω))
      _ = _ := by simp
  have hSum : (∫ ω, A ω ^ 2 ∂μ) ≤
      2 * (∫ ω, D ω ^ 2 ∂μ) + 2 * (∫ ω, E ω ^ 2 ∂μ) := by
    calc
      _ ≤ ∫ ω, 2 * D ω ^ 2 + 2 * E ω ^ 2 ∂μ :=
        integral_mono hAI ((hDI.const_mul 2).add (hEI.const_mul 2)) (fun ω => by
          rw [hAEq]
          nlinarith [sq_nonneg (D ω - E ω)])
      _ = _ := by rw [integral_add (hDI.const_mul 2) (hEI.const_mul 2), integral_const_mul, integral_const_mul]
  change (∫ ω, (A ω / T) ^ 2 ∂μ) ≤ _
  simp_rw [div_pow]
  rw [integral_div]
  calc
    _ ≤ (2 * (2 * h * T * (2 * M) ^ 2) + 2 * (2 * h * M) ^ 2) / T ^ 2 :=
      div_le_div_of_nonneg_right (hSum.trans (by linarith)) (sq_nonneg _)
    _ = _ := by field_simp; ring


private theorem lagged_occupation_l2 {Ω : Type*} [base : MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (F : ℝ → MeasurableSpace Ω) (hF : Monotone F) (hLe : ∀ t, F t ≤ base)
    (f p : ℝ × Ω → ℝ) (hf : Measurable f) (hp : Measurable p)
    (M : ℝ) (hM : 0 ≤ M) (hfb : ∀ z, |f z| ≤ M) (hpb : ∀ z, |p z| ≤ M)
    (h : ℝ) (hh : 0 ≤ h)
    (hAdapt : ∀ t, @Measurable Ω ℝ (F (t + h)) _ (fun ω => laggedIncrement h f p (t, ω)))
    (hMart : ∀ t, μ[fun ω => laggedIncrement h f p (t, ω) | F t] =ᵐ[μ] 0) :
    Tendsto (fun T : ℝ => ∫ ω, ((occupation T (fun s => f (s, ω) - p (s, ω))) / T) ^ 2 ∂μ)
      atTop (𝓝 0) := by
  let d := laggedIncrement h f p
  have hd : Measurable d :=
    (hf.comp ((measurable_fst.add_const h).prodMk measurable_snd)).sub hp
  have hBd (z : ℝ × Ω) : |d z| ≤ 2 * M := by
    unfold d laggedIncrement
    rw [sub_eq_add_neg]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg]
    linarith [hfb (z.1 + h, z.2), hpb z]
  have hCov := lagged_orthogonality μ F hF hLe h d hd (2 * M) (by positivity) hBd hAdapt hMart
  have hInv := tendsto_inv_atTop_zero (𝕜 := ℝ)
  have hFirst := (tendsto_const_nhds (x := 16 * h * M ^ 2)).mul hInv
  have hSecond := (tendsto_const_nhds (x := 8 * h ^ 2 * M ^ 2)).mul (hInv.pow 2)
  have hCombined : Tendsto (fun T : ℝ => 16 * h * M ^ 2 / T + 8 * h ^ 2 * M ^ 2 / T ^ 2)
      atTop (𝓝 0) := by
    simpa only [inv_pow, ← div_eq_mul_inv, mul_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero]
      using hFirst.add hSecond
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hCombined
  · exact Eventually.of_forall fun _ => integral_nonneg (fun _ => sq_nonneg _)
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    exact lagged_occupation_second_moment μ f p hf hp M hM hfb hpb h T hh hT hCov

private theorem occupation_primitive_measurable (c : ℝ → ℝ) (hc : Measurable c) :
    Measurable (fun t => occupation t c) := by
  let G : Set (ℝ × ℝ) := {p | 0 < p.2 ∧ p.2 ≤ p.1}
  have hG : MeasurableSet G :=
    (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd measurable_fst)
  let g : ℝ × ℝ → ℝ := G.indicator (fun p => c p.2)
  have hg : Measurable g := (hc.comp measurable_snd).indicator hG
  have hFun (t : ℝ) : (∫ s, g (t, s)) = occupation t c := by
    have hEq : (fun s => g (t, s)) = (Ioc 0 t).indicator c := by
      funext s
      by_cases hs : s ∈ Ioc 0 t <;> simp [g, G, ← mem_Ioc, hs]
    rw [hEq, integral_indicator measurableSet_Ioc]
    rfl
  simpa only [hFun] using (hg.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure ℝ))).measurable

private theorem lag_row_integral (c : ℝ → ℝ) (hc : Measurable c)
    (B : ℝ) (hB : ∀ s, |c s| ≤ B) (T s : ℝ) (hs₀ : 0 ≤ s) (hsT : s ≤ T) :
    (∫ t in Ioc (0 : ℝ) T, c |s - t|) = occupation s c + occupation (T - s) c := by
  let φ (t : ℝ) := c |s - t|
  have hφ : Measurable φ := hc.comp (by fun_prop)
  have i (a b : ℝ) : IntervalIntegrable φ volume a b :=
    interval_integrable_of_bound φ hφ B (fun t => hB _) a b
  have hSplit := intervalIntegral.integral_add_adjacent_intervals (i 0 s) (i s T)
  have hLeft : (∫ t in (0 : ℝ)..s, φ t) = occupation s c := by
    have hIntegral : (∫ t in (0 : ℝ)..s, φ t) = ∫ t in (0 : ℝ)..s, c (s - t) := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le hs₀]
      intro t ht
      unfold φ
      rw [abs_of_nonneg (sub_nonneg.mpr ht.2)]
    rw [hIntegral, intervalIntegral.integral_comp_sub_left, sub_self, sub_zero,
      intervalIntegral.integral_of_le hs₀]
    rfl
  have hRight : (∫ t in s..T, φ t) = occupation (T - s) c := by
    have hIntegral : (∫ t in s..T, φ t) = ∫ t in s..T, c (t - s) := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le hsT]
      intro t ht
      unfold φ
      rw [abs_of_nonpos (sub_nonpos.mpr ht.1), neg_sub]
    rw [hIntegral, intervalIntegral.integral_comp_sub_right, sub_self,
      intervalIntegral.integral_of_le (sub_nonneg.mpr hsT)]
    rfl
  rw [hLeft, hRight, intervalIntegral.integral_of_le (hs₀.trans hsT)] at hSplit
  exact hSplit.symm

private theorem stationary_occupation_variance {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (d : ℝ × Ω → ℝ) (hd : Measurable d) (M : ℝ) (hM : 0 ≤ M)
    (hBound : ∀ p, |d p| ≤ M) (c : ℝ → ℝ) (hc : Measurable c)
    (B : ℝ) (hB : 0 ≤ B) (hCB : ∀ t, |c t| ≤ B)
    (hCov : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → (∫ ω, d (s, ω) * d (t, ω) ∂μ) = c |s - t|)
    (T : ℝ) (hT : 0 ≤ T) :
    (∫ ω, occupation T (fun t => d (t, ω)) ^ 2 ∂μ) =
      2 * occupation T (fun t => occupation t c) := by
  let τ : Measure ℝ := volume.restrict (Ioc (0 : ℝ) T)
  have hτ : IsFiniteMeasure τ := ⟨by simp [τ, Real.volume_Ioc]⟩
  let k (z : ℝ × ℝ) := c |z.1 - z.2|
  have hk : Measurable k := hc.comp (by fun_prop)
  have hkI : Integrable k (τ.prod τ) :=
    (integrable_const B).mono' hk.aestronglyMeasurable
      (Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact hCB _)
  let C (t : ℝ) := occupation t c
  have hC : Measurable C := occupation_primitive_measurable c hc
  have hCI : Integrable C τ := by
    refine (integrable_const (T * B)).mono' hC.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with t ht
    rw [Real.norm_eq_abs]
    exact (occupation_bound t ht.1.le c B hCB).trans (mul_le_mul_of_nonneg_right ht.2 hB)
  have hRear : (∫ t, C (T - t) ∂τ) = ∫ t, C t ∂τ := by
    change (∫ t in Ioc (0 : ℝ) T, C (T - t)) = ∫ t in Ioc (0 : ℝ) T, C t
    rw [← intervalIntegral.integral_of_le hT, ← intervalIntegral.integral_of_le hT,
      intervalIntegral.integral_comp_sub_left, sub_self, sub_zero]
  have hRearI : Integrable (fun t => C (T - t)) τ := by
    refine (integrable_const (T * B)).mono' (hC.comp (by fun_prop)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with t ht
    rw [Real.norm_eq_abs]
    exact (occupation_bound (T - t) (sub_nonneg.mpr ht.2) c B hCB).trans
      (mul_le_mul_of_nonneg_right (sub_le_self _ ht.1.le) hB)
  rw [occupation_covariance_identity μ d hd M hM hBound T]
  have hSquare : ∀ᵐ z ∂(τ.prod τ), z ∈ Ioc (0 : ℝ) T ×ˢ Ioc (0 : ℝ) T := by
    apply (Measure.ae_prod_mem_iff_ae_ae_mem (measurableSet_Ioc.prod measurableSet_Ioc)).2
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with s hs
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with t ht
    exact ⟨hs, ht⟩
  have hEq : (∫ z : ℝ × ℝ, (∫ ω, d (z.1, ω) * d (z.2, ω) ∂μ) ∂τ.prod τ) =
      ∫ z, k z ∂τ.prod τ := by
    apply integral_congr_ae
    filter_upwards [hSquare] with z hz
    exact hCov z.1 z.2 hz.1.1.le hz.2.1.le
  rw [hEq, integral_prod _ hkI]
  calc
    _ = ∫ t, C t + C (T - t) ∂τ := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with t ht
      exact lag_row_integral c hc B hCB T t ht.1.le ht.2
    _ = _ := by
      rw [integral_add hCI hRearI, hRear]
      change (∫ t, C t ∂τ) + (∫ t, C t ∂τ) = 2 * (∫ t, C t ∂τ)
      ring

private theorem stationary_cesaro_l2 {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (d : ℝ × Ω → ℝ) (hd : Measurable d) (M : ℝ) (hM : 0 ≤ M)
    (hBound : ∀ p, |d p| ≤ M) (c : ℝ → ℝ) (hc : Measurable c)
    (B : ℝ) (hB : 0 ≤ B) (hCB : ∀ t, |c t| ≤ B)
    (hCov : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → (∫ ω, d (s, ω) * d (t, ω) ∂μ) = c |s - t|)
    (hCesaro : Tendsto (fun T => occupation T c / T) atTop (𝓝 0)) :
    Tendsto (fun T : ℝ => ∫ ω, (occupation T (fun s => d (s, ω)) / T) ^ 2 ∂μ)
      atTop (𝓝 0) := by
  let C (T : ℝ) := occupation T c
  let τ : Measure ℝ := volume.restrict (Ioc (0 : ℝ) 1)
  have hτ : IsFiniteMeasure τ := ⟨by simp [τ, Real.volume_Ioc]⟩
  have hC : Measurable C := occupation_primitive_measurable c hc
  have hDCT : Tendsto (fun T : ℝ => ∫ u, C (T * u) / T ∂τ) atTop (𝓝 0) := by
    have hNonneg : ∀ᶠ T : ℝ in atTop, 0 < T := eventually_gt_atTop _
    have hA : ∀ᶠ T : ℝ in atTop, AEStronglyMeasurable (fun u => C (T * u) / T) τ :=
      Eventually.of_forall fun T => ((hC.comp (by fun_prop)).div_const _).aestronglyMeasurable
    have hDom : ∀ᶠ T : ℝ in atTop, ∀ᵐ u ∂τ, ‖C (T * u) / T‖ ≤ B := by
      filter_upwards [hNonneg] with T hT
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with u hu
      rw [Real.norm_eq_abs, abs_div, abs_of_pos hT]
      apply (div_le_iff₀ hT).2
      exact (occupation_bound (T * u) (mul_nonneg hT.le hu.1.le) c B hCB).trans
        (by nlinarith [mul_le_mul_of_nonneg_left hu.2 (mul_nonneg hT.le hB)])
    have hPoint : ∀ᵐ u ∂τ, Tendsto (fun T => C (T * u) / T) atTop (𝓝 0) := by
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with u hu
      have hMul : Tendsto (fun T : ℝ => T * u) atTop atTop :=
        tendsto_id.atTop_mul_const hu.1
      have hBase := hCesaro.comp hMul
      have hLim : Tendsto (fun T : ℝ => u * (C (T * u) / (T * u))) atTop (𝓝 0) := by
        simpa only [Function.comp_apply, mul_zero] using (tendsto_const_nhds (x := u)).mul hBase
      refine hLim.congr' ?_
      filter_upwards [hNonneg] with T hT
      field_simp [hT.ne', hu.1.ne']
    have h := tendsto_integral_filter_of_dominated_convergence (fun _ => B)
      hA hDom (integrable_const B) hPoint
    simpa only [integral_zero] using h
  have h2 : Tendsto (fun T : ℝ => 2 * (∫ u, C (T * u) / T ∂τ)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x := (2 : ℝ))).mul hDCT
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  simp_rw [div_pow, integral_div]
  rw [stationary_occupation_variance μ d hd M hM hBound c hc B hB hCB hCov T hT.le]
  have hScale :
      (∫ u, C (T * u) ∂τ) = T⁻¹ * occupation T C := by
    change (∫ u in Ioc (0 : ℝ) 1, C (T * u)) = _
    rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
      intervalIntegral.integral_comp_mul_left C hT.ne', mul_zero, mul_one, smul_eq_mul,
      intervalIntegral.integral_of_le hT.le]
    rfl
  rw [hScale]
  change 2 * ((T⁻¹ * occupation T C) / T) = (2 * occupation T C) / T ^ 2
  field_simp [hT.ne']

private theorem identify_occupation_limit {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (d : ℝ × Ω → ℝ) (hd : Measurable d) (M : ℝ) (hM : 0 ≤ M)
    (hBound : ∀ p, |d p| ≤ M) (c : ℝ → ℝ) (hc : Measurable c)
    (B : ℝ) (hB : 0 ≤ B) (hCB : ∀ t, |c t| ≤ B)
    (hCov : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t →
      (∫ ω, d (s, ω) * d (t, ω) ∂μ) = c |s - t|)
    (hCesaro : Tendsto (fun T => occupation T c / T) atTop (𝓝 0))
    (u : Ω → ℝ) (hu : Measurable u)
    (hLimit : ∀ᵐ ω ∂μ, Tendsto (fun T : ℝ => occupation T (fun s => d (s, ω)) / T)
      atTop (𝓝 (u ω))) :
    ∀ᵐ ω ∂μ, u ω = 0 := by
  let A (T : ℝ) (ω : Ω) := occupation T (fun s => d (s, ω)) / T
  have hAbs (T : ℝ) (hT : 0 < T) (ω : Ω) : |A T ω| ≤ M := by
    unfold A
    rw [abs_div, abs_of_pos hT]
    exact (div_le_iff₀ hT).2 (by
      rw [mul_comm]
      exact occupation_bound T hT.le _ M (fun s => hBound (s, ω)))
  have hMeas (T : ℝ) : Measurable (A T) := by
    have hOccup : Measurable (fun ω => occupation T (fun s => d (s, ω))) := by
      unfold occupation
      exact (hd.comp measurable_swap).stronglyMeasurable.integral_prod_right'.measurable
    exact hOccup.div_const T
  have hMlim : ∀ᵐ ω ∂μ, |u ω| ≤ M := by
    filter_upwards [hLimit] with ω hω
    apply le_of_tendsto hω.abs
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    exact hAbs T hT ω
  have hSquareBound : ∀ᶠ T : ℝ in atTop, ∀ᵐ ω ∂μ, ‖A T ω ^ 2‖ ≤ M ^ 2 := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    exact Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
      exact (sq_le_sq₀ (abs_nonneg _) hM).2 (hAbs T hT ω)
  have hLim : ∀ᵐ ω ∂μ, Tendsto (fun T : ℝ => A T ω ^ 2) atTop (𝓝 (u ω ^ 2)) := by
    filter_upwards [hLimit] with ω hω
    exact hω.pow 2
  have hMoment := tendsto_integral_filter_of_dominated_convergence
    (fun _ => M ^ 2)
    (Eventually.of_forall fun T => ((hMeas T).pow_const 2).aestronglyMeasurable)
    hSquareBound (integrable_const _) hLim
  have hZero : (∫ ω, u ω ^ 2 ∂μ) = 0 :=
    tendsto_nhds_unique hMoment
      (stationary_cesaro_l2 μ d hd M hM hBound c hc B hB hCB hCov hCesaro)
  have hIntegrable : Integrable (fun ω => u ω ^ 2) μ := by
    refine (integrable_const (M ^ 2)).mono' (hu.pow_const 2).aestronglyMeasurable ?_
    filter_upwards [hMlim] with ω hω
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
    exact (sq_le_sq₀ (abs_nonneg _) hM).2 hω
  have hAE := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hIntegrable).1 hZero
  filter_upwards [hAE] with ω hω
  by_contra hne
  exact (pow_ne_zero 2 hne) hω

theorem OMA.solution : type_of% @OMA.S_mo_199540.main := by
  refine ⟨@stationary_occupation_variance, ?_, ?_, @occupation_transfer⟩
  · intro Ω _ μ _ d hd M hM hdB c hc B hB hcB hCov hCesaro
    exact ⟨stationary_cesaro_l2 μ d hd M hM hdB c hc B hB hcB hCov hCesaro,
      identify_occupation_limit μ d hd M hM hdB c hc B hB hcB hCov hCesaro⟩
  · intro Ω _ μ _ F hF hLe f p hf hp M hM hfb hpb h hh hAdapt hMart
    let d := laggedIncrement h f p
    have hd : Measurable d :=
      (hf.comp ((measurable_fst.add_const h).prodMk measurable_snd)).sub hp
    have hBd (z : ℝ × Ω) : |d z| ≤ 2 * M := by
      unfold d laggedIncrement
      rw [sub_eq_add_neg]
      refine (abs_add_le _ _).trans ?_
      rw [abs_neg]
      linarith [hfb (z.1 + h, z.2), hpb z]
    have hCov := lagged_orthogonality μ F hF hLe h d hd (2 * M) (by positivity) hBd hAdapt hMart
    exact ⟨fun T hT => lagged_occupation_second_moment μ f p hf hp M hM hfb hpb h T hh hT hCov,
      lagged_occupation_l2 μ F hF hLe f p hf hp M hM hfb hpb h hh hAdapt hMart⟩

end
