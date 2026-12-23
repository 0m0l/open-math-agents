import OMAStatements.S_mo_359831
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

open MeasureTheory Set
open scoped FourierTransform

namespace OMA.Sobolev359831

theorem compact_of_vanishes {u : ℝ → ℂ} (hu : ∀ x, x ∉ Ioo (1 : ℝ) 2 → u x = 0) :
    HasCompactSupport u := by
  apply HasCompactSupport.intro isCompact_Icc
  exact fun x hx => hu x (fun h => hx (Ioo_subset_Icc_self h))

theorem fourier_bound {u : ℝ → ℂ} (x : ℝ) :
    ‖𝓕 u x‖ ≤ ∫ t, ‖u t‖ := by
  rw [Real.fourier_real_eq]
  simpa only [Circle.norm_smul] using
    (norm_integral_le_integral_norm (fun t : ℝ => Real.fourierChar (-(t * x)) • u t))

theorem supercritical (s : ℝ) (hs : 1 / 2 < s) : ∃ C : ℝ, 0 < C ∧
    ∀ (u : ℝ → ℂ), Continuous u → (∀ x, x ∉ Ioo (1 : ℝ) 2 → u x = 0) →
    Integrable (fun ξ : ℝ => |ξ| ^ (2 * s) * ‖𝓕 u ξ‖ ^ 2) →
    ∀ x, ‖u x‖ ≤ C * Real.sqrt (∫ ξ : ℝ, |ξ| ^ (2 * s) * ‖𝓕 u ξ‖ ^ 2) := by
  let d : ℝ := 1 / 4
  let L := Icc (-d) d
  let T := Lᶜ
  have hd : 0 < d := by norm_num [d]
  have hL : MeasurableSet L := measurableSet_Icc
  have hT : MeasurableSet T := hL.compl
  -- Away from zero, the inverse Fourier weight is square integrable.
  have hw : IntegrableOn (fun ξ : ℝ => |ξ| ^ (-2 * s)) T := by
    have hp : IntegrableOn (fun ξ : ℝ => ξ ^ (-2 * s)) (Ioi d) :=
      integrableOn_Ioi_rpow_of_lt (by linarith) hd
    have hn : IntegrableOn (fun ξ : ℝ => (-ξ) ^ (-2 * s)) (Iio (-d)) := by
      have hpre : (fun ξ : ℝ => -ξ) ⁻¹' Ioi d = Iio (-d) := by
        ext ξ
        simp only [mem_preimage, mem_Ioi, mem_Iio]
        constructor <;> intro h <;> linarith
      rw [← hpre]
      exact ((Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
        (Homeomorph.neg ℝ).measurableEmbedding).2 hp
    change IntegrableOn _ (Icc (-d) d)ᶜ
    have heq : (Icc (-d) d)ᶜ = Iio (-d) ∪ Ioi d := by
      ext ξ
      change (¬ (-d ≤ ξ ∧ ξ ≤ d)) ↔ ξ < -d ∨ d < ξ
      rw [not_and_or, not_le, not_le]
    rw [heq, integrableOn_union]
    exact ⟨hn.congr_fun (fun ξ hξ => by rw [abs_of_neg (by have := mem_Iio.mp hξ; linarith)])
      measurableSet_Iio, hp.congr_fun (fun ξ hξ => by rw [abs_of_pos (hd.trans hξ)])
      measurableSet_Ioi⟩
  let K := Real.sqrt (∫ ξ in T, |ξ| ^ (-2 * s))
  refine ⟨2 * K + 1, by dsimp [K]; positivity, ?_⟩
  intro u hu hzero hE
  have hui : Integrable u := hu.integrable_of_hasCompactSupport (compact_of_vanishes hzero)
  obtain ⟨z, hz, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (by norm_num : (1 : ℝ) ≤ 2)) hu.norm.continuousOn
  have hglob (x : ℝ) : ‖u x‖ ≤ ‖u z‖ := by
    by_cases hx : x ∈ Icc (1 : ℝ) 2
    · exact hmax hx
    · rw [hzero x (fun h => hx (Ioo_subset_Icc_self h)), norm_zero]
      exact norm_nonneg _
  have huL : (∫ ξ, ‖u ξ‖) ≤ ‖u z‖ := by
    have heq : (fun ξ => ‖u ξ‖) = (Icc (1 : ℝ) 2).indicator (fun ξ => ‖u ξ‖) := by
      funext ξ
      by_cases hξ : ξ ∈ Icc (1 : ℝ) 2
      · simp [hξ]
      · simp [hξ, hzero ξ (fun h => hξ (Ioo_subset_Icc_self h))]
    rw [heq, integral_indicator measurableSet_Icc]
    calc
      _ ≤ ∫ _ in Icc (1 : ℝ) 2, ‖u z‖ :=
        setIntegral_mono_on hui.norm.integrableOn (integrableOn_const (by simp))
          measurableSet_Icc (fun ξ _ => hglob ξ)
      _ = _ := by norm_num [Measure.real, Real.volume_Icc]
  have hf : Continuous (𝓕 u) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hui
  have hlow : IntegrableOn (fun ξ => ‖𝓕 u ξ‖) L :=
    hf.norm.continuousOn.integrableOn_compact isCompact_Icc
  -- The interval supporting u has length one, and the low frequencies have length one half.
  have hlowB : (∫ ξ in L, ‖𝓕 u ξ‖) ≤ ‖u z‖ / 2 := by
    calc
      _ ≤ ∫ _ in L, ‖u z‖ :=
        setIntegral_mono_on hlow (integrableOn_const (by simp [L])) hL
          (fun ξ _ => (fourier_bound ξ).trans huL)
      _ = _ := by simp [L, d, Measure.real, Real.volume_Icc]; ring
  let a := fun ξ : ℝ => |ξ| ^ s * ‖𝓕 u ξ‖
  let b := fun ξ : ℝ => |ξ| ^ (-s)
  have ha (ξ : ℝ) : a ξ ^ 2 = |ξ| ^ (2 * s) * ‖𝓕 u ξ‖ ^ 2 := by
    dsimp [a]
    rw [mul_pow, ← Real.rpow_mul_natCast (abs_nonneg ξ)]
    norm_num [mul_comm s 2]
  have hb (ξ : ℝ) : b ξ ^ 2 = |ξ| ^ (-2 * s) := by
    dsimp [b]
    rw [← Real.rpow_mul_natCast (abs_nonneg ξ)]
    norm_num
    ring_nf
  have haLp : MemLp a 2 (volume.restrict T) := by
    have hmeas : Measurable a :=
      (continuous_abs.measurable.pow measurable_const).mul hf.norm.measurable
    apply (memLp_two_iff_integrable_sq hmeas.aestronglyMeasurable).2
    simpa only [ha, IntegrableOn] using hE.integrableOn (s := T)
  have hbLp : MemLp b 2 (volume.restrict T) := by
    apply (memLp_two_iff_integrable_sq (f := b)
      (continuous_abs.measurable.pow measurable_const).aestronglyMeasurable).2
    simpa only [hb, IntegrableOn] using hw
  have hprod (ξ : ℝ) (hξ : ξ ∈ T) : a ξ * b ξ = ‖𝓕 u ξ‖ := by
    have hξ0 : ξ ≠ 0 := by
      intro h
      apply hξ
      simp [L, h, hd.le]
    dsimp [a, b]
    rw [mul_right_comm, ← Real.rpow_add (abs_pos.mpr hξ0), add_neg_cancel, Real.rpow_zero, one_mul]
  have hhigh : IntegrableOn (fun ξ => ‖𝓕 u ξ‖) T := by
    have hab := haLp.integrable_mul hbLp
    change IntegrableOn (fun ξ => a ξ * b ξ) T at hab
    exact hab.congr_fun hprod hT
  have hhighB : (∫ ξ in T, ‖𝓕 u ξ‖) ≤
      Real.sqrt (∫ ξ, |ξ| ^ (2 * s) * ‖𝓕 u ξ‖ ^ 2) * K := by
    have hh := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
      (Filter.Eventually.of_forall (fun ξ => show 0 ≤ a ξ by dsimp [a]; positivity))
      (Filter.Eventually.of_forall (fun ξ => show 0 ≤ b ξ by dsimp [b]; positivity))
      (by simpa using haLp : MemLp a (ENNReal.ofReal 2) (volume.restrict T))
      (by simpa using hbLp : MemLp b (ENNReal.ofReal 2) (volume.restrict T))
    simp only [Real.rpow_two, ha, hb, ← Real.sqrt_eq_rpow] at hh
    rw [← setIntegral_congr_fun hT hprod]
    apply hh.trans
    apply mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _)
    exact setIntegral_le_integral hE (Filter.Eventually.of_forall (fun _ => by positivity))
  have hfi : Integrable (𝓕 u) := (integrable_norm_iff hf.aestronglyMeasurable).1
    (integrableOn_univ.1 (by rw [← union_compl_self L]; exact integrableOn_union.2 ⟨hlow, hhigh⟩))
  have hinv (x : ℝ) : ‖u x‖ ≤ (∫ ξ, ‖𝓕 u ξ‖) := by
    rw [← hui.fourierInv_fourier_eq hfi hu.continuousAt, Real.fourierInv_eq_fourier_neg]
    exact fourier_bound (-x)
  have hzB := hinv z
  rw [← integral_add_compl hL hfi.norm] at hzB
  have hbound := add_le_add hlowB hhighB
  intro x
  have hroot : 0 ≤ Real.sqrt (∫ ξ, |ξ| ^ (2 * s) * ‖𝓕 u ξ‖ ^ 2) := Real.sqrt_nonneg _
  nlinarith [hglob x]

noncomputable def cutoff : ContDiffBump (0 : ℝ) :=
  ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩

noncomputable def bump (a : ℝ) (x : ℝ) : ℂ :=
  (cutoff (a * (x - 3 / 2)) : ℂ)

theorem bump_center (a : ℝ) : bump a (3 / 2) = 1 := by
  have h := cutoff.one_of_mem_closedBall (Metric.mem_closedBall_self cutoff.rIn_pos.le)
  simp [bump, h]

theorem bump_smooth (a : ℝ) : ContDiff ℝ (↑(⊤ : ENat)) (bump a) := by
  have h : ContDiff ℝ (↑(⊤ : ENat)) (fun x : ℝ => a * (x - 3 / 2)) := by fun_prop
  have hc : ContDiff ℝ (↑(⊤ : ENat)) (cutoff : ℝ → ℝ) := cutoff.contDiff (n := ⊤)
  exact Complex.ofRealCLM.contDiff.comp (hc.comp h)

theorem bump_vanishes {a : ℝ} (ha : 1 ≤ a) (x : ℝ) (hx : x ∉ Ioo (1 : ℝ) 2) :
    bump a x = 0 := by
  have h : 1 / 2 ≤ |x - 3 / 2| := by
    have h' : x ≤ 1 ∨ 2 ≤ x := by
      change ¬ (1 < x ∧ x < 2) at hx
      rwa [not_and_or, not_lt, not_lt] at hx
    rcases h' with h' | h'
    · rw [abs_of_nonpos (by linarith)]
      linarith
    · rw [abs_of_nonneg (by linarith)]
      linarith
  have hz : cutoff (a * (x - 3 / 2)) = 0 := by
    apply cutoff.zero_of_le_dist
    rw [Real.dist_eq, sub_zero, abs_mul, abs_of_nonneg (by linarith : 0 ≤ a)]
    change 1 / 4 ≤ a * |x - 3 / 2|
    nlinarith
  simp [bump, hz]

theorem fourier_bump (a : ℝ) (ha : 0 < a) (ξ : ℝ) :
    ‖𝓕 (bump a) ξ‖ = a⁻¹ * ‖𝓕 (fun x : ℝ => (cutoff x : ℂ)) (a⁻¹ * ξ)‖ := by
  let f := fun x : ℝ => (cutoff x : ℂ)
  let g := fun y : ℝ => Real.fourierChar (-(y * ξ)) • f (a * y)
  have hshift : 𝓕 (bump a) ξ = Real.fourierChar (-((3 / 2) * ξ)) • (∫ y, g y) := by
    rw [Real.fourier_real_eq]
    simp only [Circle.smul_def]
    rw [← integral_smul,
      ← integral_add_right_eq_self (fun x : ℝ => (Real.fourierChar (-(x * ξ)) : ℂ) • bump a x)
        (3 / 2)]
    congr 1
    funext y
    dsimp [g, f, bump]
    rw [add_sub_cancel_right]
    simp only [Circle.smul_def, smul_eq_mul]
    have hphase : Real.fourierChar (-((y + 3 / 2) * ξ)) =
        Real.fourierChar (-((3 / 2) * ξ)) * Real.fourierChar (-(y * ξ)) := by
      rw [← AddChar.map_add_eq_mul]
      congr 1
      ring
    rw [hphase, Circle.coe_mul, mul_assoc]
  have hscale : (∫ y, g y) = a⁻¹ • 𝓕 f (a⁻¹ * ξ) := by
    rw [Real.fourier_real_eq]
    calc
      _ = ∫ y, (fun t : ℝ => Real.fourierChar (-(t * (a⁻¹ * ξ))) • f t) (a * y) := by
        apply integral_congr_ae
        filter_upwards with y
        dsimp [g]
        congr 2
        field_simp
      _ = _ := by
        simpa only [abs_of_pos (inv_pos.mpr ha)] using
          Measure.integral_comp_mul_left
            (fun t : ℝ => Real.fourierChar (-(t * (a⁻¹ * ξ))) • f t) a
  rw [hshift, hscale, Circle.norm_smul, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr ha)]

noncomputable def density (u : ℝ → ℂ) (ξ : ℝ) : ℝ :=
  (1 + |ξ|) * ‖𝓕 u ξ‖ ^ 2

theorem schwartz_fourier_moment (f : SchwartzMap ℝ ℂ) :
    Integrable (fun ξ : ℝ => (1 + |ξ|) * ‖𝓕 (f : ℝ → ℂ) ξ‖) := by
  have h := ((𝓕 f).integrable_pow_mul volume 0).add ((𝓕 f).integrable_pow_mul volume 1)
  exact h.congr (.of_forall fun ξ => by
    simp [Pi.add_apply, add_mul, Real.norm_eq_abs, SchwartzMap.fourier_coe])

theorem schwartz_density (f : SchwartzMap ℝ ℂ) : Integrable (density f) := by
  let M := SchwartzMap.seminorm ℝ 0 0 (𝓕 f)
  refine ((schwartz_fourier_moment f).const_mul M).mono' ?_ ?_
  · exact ((continuous_const.add continuous_abs).mul
      ((𝓕 f).continuous.norm.pow 2)).aestronglyMeasurable
  · filter_upwards with ξ
    rw [Real.norm_of_nonneg (by unfold density; positivity), density]
    have hm := SchwartzMap.norm_le_seminorm ℝ (𝓕 f) ξ
    rw [SchwartzMap.fourier_coe] at hm
    calc
      _ = ((1 + |ξ|) * ‖𝓕 (f : ℝ → ℂ) ξ‖) * ‖𝓕 (f : ℝ → ℂ) ξ‖ := by ring
      _ ≤ _ := by rw [mul_comm M]; exact mul_le_mul_of_nonneg_left hm (by positivity)


theorem bump_energy (a : ℝ) (ha : 1 ≤ a) :
    (∫ ξ, density (bump a) ξ) ≤ ∫ ξ, density (fun x : ℝ => (cutoff x : ℂ)) ξ := by
  have ha0 : 0 < a := by linarith
  have hInv : 0 < a⁻¹ := inv_pos.mpr ha0
  have hInv1 : a⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ha
  let f := fun x : ℝ => (cutoff x : ℂ)
  have hfs : ContDiff ℝ (↑(⊤ : ENat)) f :=
    Complex.ofRealCLM.contDiff.comp (cutoff.contDiff (n := ⊤))
  have hfc : HasCompactSupport f := by
    apply HasCompactSupport.intro (isCompact_closedBall (0 : ℝ) cutoff.rOut)
    intro x hx
    change (cutoff x : ℂ) = 0
    rw [cutoff.zero_of_le_dist (le_of_lt (lt_of_not_ge hx)), Complex.ofReal_zero]
  let F := hfc.toSchwartzMap hfs
  have hF : Integrable (density f) := schwartz_density F
  let G := fun ξ : ℝ => (a⁻¹ + |ξ|) * ‖𝓕 f ξ‖ ^ 2
  have hG : Integrable G := by
    refine hF.mono' ?_ (.of_forall fun ξ => ?_)
    · have hcts : Continuous (𝓕 f) := (𝓕 F).continuous
      exact ((continuous_const.add continuous_abs).mul (hcts.norm.pow 2)).aestronglyMeasurable
    · change ‖(a⁻¹ + |ξ|) * ‖𝓕 f ξ‖ ^ 2‖ ≤ (1 + |ξ|) * ‖𝓕 f ξ‖ ^ 2
      rw [Real.norm_of_nonneg (by positivity)]
      gcongr
  -- The homogeneous contribution is invariant under dilation, and the L² part decreases.
  have hEq (ξ : ℝ) : density (bump a) ξ = a⁻¹ * G (a⁻¹ * ξ) := by
    rw [density, fourier_bump a ha0]
    dsimp [G, f]
    rw [abs_mul, abs_of_pos hInv]
    ring
  calc
    _ = ∫ ξ, G ξ := by
      simp_rw [hEq, integral_const_mul]
      rw [Measure.integral_comp_inv_mul_left G, abs_of_pos ha0, smul_eq_mul,
        ← mul_assoc, inv_mul_cancel₀ ha0.ne', one_mul]
    _ ≤ _ := integral_mono hG hF (fun ξ => by
      dsimp [G, density]
      gcongr)

theorem fourier_add_schwartz (f g : SchwartzMap ℝ ℂ) (ξ : ℝ) :
    𝓕 ((f : ℝ → ℂ) + (g : ℝ → ℂ)) ξ = 𝓕 (f : ℝ → ℂ) ξ + 𝓕 (g : ℝ → ℂ) ξ := by
  change 𝓕 ((f + g : SchwartzMap ℝ ℂ) : ℝ → ℂ) ξ = _
  rw [← SchwartzMap.fourier_coe]
  exact congrFun (congrArg (fun h : SchwartzMap ℝ ℂ => (h : ℝ → ℂ)) (FourierAdd.fourier_add f g)) ξ

theorem critical (C : ℝ) : ∃ (u : ℝ → ℂ), Continuous u ∧
    (∀ x, x ∉ Ioo (1 : ℝ) 2 → u x = 0) ∧ Integrable (density u) ∧
    ∃ x, C * Real.sqrt (∫ ξ, density u ξ) < ‖u x‖ := by
  let D := (∫ ξ, density (fun x : ℝ => (cutoff x : ℂ)) ξ) + 1
  have hD : 0 < D := by
    have h : 0 ≤ ∫ ξ, density (fun x : ℝ => (cutoff x : ℂ)) ξ :=
      integral_nonneg (fun _ => by unfold density; positivity)
    dsimp [D]
    linarith
  let B : ℝ := ∫ ξ, ‖(cutoff ξ : ℂ)‖
  have hex (n : ℕ) : ∃ u : ℝ → ℂ, ContDiff ℝ (↑(⊤ : ENat)) u ∧
      (∀ x, x ∉ Ioo (1 : ℝ) 2 → u x = 0) ∧ u (3 / 2) = n ∧
      (∫ ξ, density u ξ) ≤ n * D := by
    induction n with
    | zero =>
      refine ⟨0, contDiff_const, fun _ _ => rfl, by simp, ?_⟩
      simp [density, Real.fourier_real_eq]
    | succ n ih =>
      obtain ⟨u, hus, huz, huc, huE⟩ := ih
      let F := (compact_of_vanishes huz).toSchwartzMap hus
      let P := fun ξ : ℝ => (1 + |ξ|) * ‖𝓕 u ξ‖
      have hPi : Integrable P := schwartz_fourier_moment F
      let M := ∫ ξ, P ξ
      -- Narrow the new bump until the integral of the cross term is at most one.
      let a := max 1 (2 * B * M)
      have ha : 1 ≤ a := le_max_left _ _
      have ha0 : 0 < a := zero_lt_one.trans_le ha
      let b := bump a
      have hbs : ContDiff ℝ (↑(⊤ : ENat)) b := bump_smooth a
      have hbz : ∀ x, x ∉ Ioo (1 : ℝ) 2 → b x = 0 := bump_vanishes ha
      let G := (compact_of_vanishes hbz).toSchwartzMap hbs
      refine ⟨u + b, hus.add hbs, fun x hx => by simp [Pi.add_apply, huz x hx, hbz x hx],
        by simp [Pi.add_apply, huc, b, bump_center], ?_⟩
      have hBi (ξ : ℝ) : ‖𝓕 b ξ‖ ≤ a⁻¹ * B := by
        change ‖𝓕 (bump a) ξ‖ ≤ _
        rw [fourier_bump a ha0]
        exact mul_le_mul_of_nonneg_left (fourier_bound _) (inv_nonneg.mpr ha0.le)
      let k := 2 * (a⁻¹ * B)
      have hPt (ξ : ℝ) :
          density (u + b) ξ ≤ (density u ξ + density b ξ) + k * P ξ := by
        have hadd : 𝓕 (u + b) ξ = 𝓕 u ξ + 𝓕 b ξ := fourier_add_schwartz F G ξ
        have ht := norm_add_le (𝓕 u ξ) (𝓕 b ξ)
        have hsq := pow_le_pow_left₀ (norm_nonneg _) ht 2
        have hcross := mul_le_mul_of_nonneg_left (hBi ξ)
          (show 0 ≤ (1 + |ξ|) * (2 * ‖𝓕 u ξ‖) by positivity)
        dsimp [density, k, P]
        rw [hadd]
        have hsq' := mul_le_mul_of_nonneg_left hsq (show 0 ≤ 1 + |ξ| by positivity)
        linarith
      have hkm : k * M ≤ 1 := by
        dsimp [k]
        rw [show 2 * (a⁻¹ * B) * M = (2 * B * M) / a by ring]
        exact (div_le_one ha0).2 (le_max_right _ _)
      have huI : Integrable (density u) := schwartz_density F
      have hbI : Integrable (density b) := schwartz_density G
      have huvI : Integrable (density (u + b)) := schwartz_density (F + G)
      calc
        _ ≤ ∫ ξ, (density u ξ + density b ξ) + k * P ξ :=
          integral_mono huvI ((huI.add hbI).add (hPi.const_mul k)) hPt
        _ = (∫ ξ, density u ξ) + (∫ ξ, density b ξ) + k * M := by
          have hs : Integrable (fun ξ => density u ξ + density b ξ) := huI.add hbI
          rw [integral_add hs (hPi.const_mul k), integral_add huI hbI, integral_const_mul]
        _ ≤ (↑(n + 1) : ℝ) * D := by
          have hbE := bump_energy a ha
          push_cast
          dsimp [D] at huE ⊢
          change (∫ ξ, density b ξ) ≤ _ at hbE
          linarith
  obtain ⟨n, hn⟩ := exists_nat_gt (C ^ 2 * D)
  obtain ⟨u, hus, huz, huc, huE⟩ := hex n
  have hn0 : 0 < (n : ℝ) := lt_of_le_of_lt (by positivity) hn
  refine ⟨u, hus.continuous, huz, schwartz_density ((compact_of_vanishes huz).toSchwartzMap hus),
    3 / 2, ?_⟩
  rw [huc, Complex.norm_natCast]
  rcases le_or_gt C 0 with hC | hC
  · exact (mul_nonpos_of_nonpos_of_nonneg hC (Real.sqrt_nonneg _)).trans_lt hn0
  · have hE0 : 0 ≤ ∫ ξ, density u ξ := integral_nonneg (fun _ => by unfold density; positivity)
    apply lt_of_pow_lt_pow_left₀ 2 hn0.le
    rw [mul_pow, Real.sq_sqrt hE0]
    calc
      _ ≤ C ^ 2 * (n * D) := mul_le_mul_of_nonneg_left huE (sq_nonneg _)
      _ < (n : ℝ) ^ 2 := by nlinarith [mul_lt_mul_of_pos_left hn hn0]

end OMA.Sobolev359831

theorem OMA.solution : type_of% @OMA.S_mo_359831.main := by
  exact ⟨OMA.Sobolev359831.supercritical, OMA.Sobolev359831.critical⟩
