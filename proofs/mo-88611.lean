import OMAStatements.S_mo_88611
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

open OMA.S_mo_88611
open MeasureTheory Set
open scoped ContDiff

namespace OMA.P_mo_88611

private lemma hasDerivAt_fst (G : ℝ → ℝ → ℝ) (hG : ContDiff ℝ 1 (Function.uncurry G))
    (u v : ℝ) :
    HasDerivAt (fun s => G s v) (fderiv ℝ (Function.uncurry G) (u, v) (1, 0)) u := by
  have hd : DifferentiableAt ℝ (Function.uncurry G) (u, v) :=
    hG.differentiable one_ne_zero (u, v)
  have h1 : HasDerivAt (fun s : ℝ => (s, v)) (1, 0) u :=
    (hasFDerivAt_prodMk_left (𝕜 := ℝ) u v).hasDerivAt
  exact hd.hasFDerivAt.comp_hasDerivAt u h1

private lemma rightFactor_eq (G : ℝ → ℝ → ℝ) (hG : ContDiff ℝ 1 (Function.uncurry G))
    (u v : ℝ) :
    rightFactor G u v = -fderiv ℝ (Function.uncurry G) (u, v) (1, 0) := by
  simp [rightFactor, (hasDerivAt_fst G hG u v).deriv]

private lemma continuous_rightFactor (G : ℝ → ℝ → ℝ) (hG : ContDiff ℝ 1 (Function.uncurry G)) :
    Continuous (Function.uncurry (rightFactor G)) := by
  have heq : Function.uncurry (rightFactor G) =
      fun p : ℝ × ℝ => -fderiv ℝ (Function.uncurry G) p (1, 0) := by
    ext ⟨u, v⟩
    exact rightFactor_eq G hG u v
  rw [heq]
  exact ((hG.continuous_fderiv one_ne_zero).clm_apply continuous_const).neg

private lemma continuous_snd_slice (G : ℝ → ℝ → ℝ) (hG : ContDiff ℝ 1 (Function.uncurry G))
    (x : ℝ) : Continuous (fun v => G x v) :=
  hG.continuous.comp (continuous_const.prodMk continuous_id)

private lemma swap_double_integral (a b c d : ℝ) (hab : a ≤ b) (hcd : c ≤ d)
    (H : ℝ → ℝ → ℝ) (hH : Continuous (Function.uncurry H)) :
    (∫ u in a..b, ∫ v in c..d, H u v) = ∫ v in c..d, ∫ u in a..b, H u v := by
  simp_rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hcd]
  apply MeasureTheory.integral_integral_swap
  rw [Measure.prod_restrict]
  have hI : IntegrableOn (Function.uncurry H) (Icc a b ×ˢ Icc c d) (volume.prod volume) :=
    hH.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  exact hI.mono_set (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)

private lemma triangular_of_factors (G L R : ℝ → ℝ → ℝ)
    (hG : ContDiff ℝ 1 (Function.uncurry G))
    (hF : Factors G L R) :
    TriangularAndZeroAtOne G := by
  constructor
  · intro x hx v hv hxv
    let f : ℝ → ℝ := fun t => max 0 (t - x) * G x t
    have hGc : Continuous (fun t => G x t) := continuous_snd_slice G hG x
    have hf : Continuous f :=
      (continuous_const.max (continuous_id.sub continuous_const)).mul hGc
    have hEq := hF f hf x hx
    have hinner : ∀ u : ℝ, ∫ t in (0 : ℝ)..x, R u t * f t = 0 := by
      intro u
      rw [intervalIntegral.integral_of_le hx.1]
      apply setIntegral_eq_zero_of_forall_eq_zero
      intro t ht
      have hmax : max (0 : ℝ) (t - x) = 0 := max_eq_left (sub_nonpos.mpr ht.2)
      simp [f, hmax]
    have hzero : ∫ t in (0 : ℝ)..1, G x t * f t = 0 := by
      simpa [hinner] using hEq
    have hleft0 : ∫ t in (0 : ℝ)..x, G x t * f t = 0 := by
      rw [intervalIntegral.integral_of_le hx.1]
      apply setIntegral_eq_zero_of_forall_eq_zero
      intro t ht
      have hmax : max (0 : ℝ) (t - x) = 0 := max_eq_left (sub_nonpos.mpr ht.2)
      simp [f, hmax]
    have htail : ∫ t in x..1, G x t * f t = 0 := by
      have hadj := intervalIntegral.integral_add_adjacent_intervals
        ((hGc.mul hf).intervalIntegrable (μ := volume) 0 x)
        ((hGc.mul hf).intervalIntegrable (μ := volume) x 1)
      dsimp only [Pi.mul_apply] at hadj
      linarith
    by_contra hne
    have hpos : 0 < ∫ t in x..1, G x t * f t := by
      apply intervalIntegral.integral_pos (lt_of_lt_of_le hxv hv.2)
      · exact (hGc.mul hf).continuousOn
      · intro t _
        have hsq : 0 ≤ G x t * G x t := mul_self_nonneg (G x t)
        have hmx : 0 ≤ max (0 : ℝ) (t - x) := le_max_left 0 _
        dsimp [f]
        have : G x t * (max 0 (t - x) * G x t) = max 0 (t - x) * (G x t * G x t) := by ring
        rw [this]
        exact mul_nonneg hmx hsq
      · refine ⟨v, ⟨hxv.le, hv.2⟩, ?_⟩
        dsimp [f]
        have : G x v * (max 0 (v - x) * G x v) = max 0 (v - x) * (G x v * G x v) := by ring
        rw [this]
        exact mul_pos (lt_of_lt_of_le (sub_pos.mpr hxv) (le_max_right 0 _)) (mul_self_pos.mpr hne)
    linarith
  · intro v hv
    let f : ℝ → ℝ := fun t => G 1 t
    have hGc : Continuous f := continuous_snd_slice G hG 1
    have hEq := hF f hGc 1 ⟨zero_le_one, le_rfl⟩
    have hzero : ∫ t in (0 : ℝ)..1, G 1 t * G 1 t = 0 := by
      simpa [f] using hEq
    by_contra hne
    have hpos : 0 < ∫ t in (0 : ℝ)..1, G 1 t * G 1 t := by
      apply intervalIntegral.integral_pos zero_lt_one
      · exact (hGc.mul hGc).continuousOn
      · intro t _
        exact mul_self_nonneg (G 1 t)
      · exact ⟨v, hv, mul_self_pos.mpr hne⟩
    linarith

private lemma factors_of_triangular (G : ℝ → ℝ → ℝ)
    (hG : ContDiff ℝ 1 (Function.uncurry G))
    (hT : TriangularAndZeroAtOne G) :
    Factors G (fun _ _ => 1) (rightFactor G) := by
  have hRc : Continuous (Function.uncurry (rightFactor G)) := continuous_rightFactor G hG
  intro f hf x hx
  have hHc : Continuous (Function.uncurry fun u v => rightFactor G u v * f v) :=
    hRc.mul (hf.comp continuous_snd)
  have hGc : Continuous (fun v => G x v) := continuous_snd_slice G hG x
  have htail : ∫ v in x..1, G x v * f v = 0 := by
    rw [intervalIntegral.integral_of_le hx.2]
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro v hv
    have hvIcc : v ∈ Icc (0 : ℝ) 1 := ⟨hx.1.trans hv.1.le, hv.2⟩
    simp [hT.1 x hx v hvIcc hv.1]
  have hlhs : ∫ v in (0 : ℝ)..1, G x v * f v = ∫ v in (0 : ℝ)..x, G x v * f v := by
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      ((hGc.mul hf).intervalIntegrable (μ := volume) 0 x)
      ((hGc.mul hf).intervalIntegrable (μ := volume) x 1)
    dsimp only [Pi.mul_apply] at hadj
    linarith
  rw [hlhs]
  simp only [one_mul]
  rw [swap_double_integral x 1 0 x hx.2 hx.1 _ hHc]
  apply intervalIntegral.integral_congr
  intro v hv
  have hvIcc : v ∈ Icc (0 : ℝ) x := by
    simpa [uIcc_of_le hx.1] using hv
  have hv01 : v ∈ Icc (0 : ℝ) 1 := ⟨hvIcc.1, hvIcc.2.trans hx.2⟩
  have hderiv_cont : Continuous (fun u => deriv (fun s => G s v) u) := by
    have h1 : Continuous (fun u => rightFactor G u v) :=
      hRc.comp (continuous_id.prodMk continuous_const)
    have h2 : (fun u => deriv (fun s => G s v) u) = fun u => -rightFactor G u v := by
      ext u
      simp [rightFactor]
    rw [h2]
    exact h1.neg
  have hftc : ∫ u in x..1, deriv (fun s => G s v) u = G 1 v - G x v :=
    intervalIntegral.integral_deriv_eq_sub
      (fun u _ => (hasDerivAt_fst G hG u v).differentiableAt)
      (hderiv_cont.intervalIntegrable x 1)
  dsimp only
  rw [intervalIntegral.integral_mul_const]
  have hneg : ∫ u in x..1, rightFactor G u v = G x v := by
    calc
      ∫ u in x..1, rightFactor G u v
          = ∫ u in x..1, -deriv (fun s => G s v) u := rfl
      _ = -∫ u in x..1, deriv (fun s => G s v) u := intervalIntegral.integral_neg
      _ = -(G 1 v - G x v) := by rw [hftc]
      _ = G x v := by rw [hT.2 v hv01]; ring
  rw [hneg]

end OMA.P_mo_88611

theorem OMA.solution : type_of% @OMA.S_mo_88611.main := by
  intro G hG
  refine ⟨?_, ?_⟩
  · constructor
    · rintro ⟨L, R, _, _, hF⟩
      exact OMA.P_mo_88611.triangular_of_factors G L R hG hF
    · intro hT
      exact ⟨fun _ _ => 1, rightFactor G, continuous_const,
        OMA.P_mo_88611.continuous_rightFactor G hG,
        OMA.P_mo_88611.factors_of_triangular G hG hT⟩
  · intro hT
    exact ⟨OMA.P_mo_88611.continuous_rightFactor G hG,
      OMA.P_mo_88611.factors_of_triangular G hG hT⟩
