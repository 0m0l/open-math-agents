import OMAStatements.S_mo_290554
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Analysis.Calculus.Deriv.Mul

open OMA.S_mo_290554
open MeasureTheory Set Function

set_option maxHeartbeats 800000 in
theorem OMA.solution : type_of% @OMA.S_mo_290554.main := by
  intro n Ω hΩ
  let E := Fin (n + 1) → ℝ
  obtain ⟨R, hR⟩ := hΩ.exists_norm_le
  let B := max R 0
  have hB : ∀ x ∈ Ω, ‖x‖ ≤ B := fun x hx => (hR x hx).trans (le_max_left _ _)
  let T := 2 * B + 1
  have hT : 0 < T := by dsimp [T, B]; positivity
  refine ⟨T, hT, ?_⟩
  intro u hu hs
  let v : E := fun _ => 1
  have hv : ‖v‖ ≤ 1 := (pi_norm_le_iff_of_nonneg (by norm_num)).2 (by intro i; simp [v])
  let F : E → ℝ := fun x => u x ^ 2
  let G : E → ℝ := fun x => ‖fderiv ℝ u x‖ ^ 2
  have hF0 : ∀ x ∉ Ω, F x = 0 := by
    intro x hx
    simp [F, image_eq_zero_of_notMem_tsupport (fun h => hx (hs h))]
  have hG0 : ∀ x ∉ Ω, G x = 0 := by
    intro x hx
    simp [G, fderiv_of_notMem_tsupport (𝕜 := ℝ) (f := u) (fun h => hx (hs h))]
  have hFc : Continuous F := hu.continuous.pow 2
  have huc := hu.continuous_fderiv (by norm_num)
  have hGc : Continuous G := huc.norm.pow 2
  have hFi : Integrable F := hFc.integrable_of_hasCompactSupport <|
    (isCompact_closedBall (0 : E) B).of_isClosed_subset (isClosed_tsupport _) <|
      closure_minimal (fun x hx => by
        rw [Metric.mem_closedBall, dist_zero_right]
        exact hB x (by by_contra hn; exact hx (hF0 x hn))) Metric.isClosed_closedBall
  let I := Ioc 0 T
  let ν : Measure ℝ := volume.restrict I
  have hm : ν.real univ = T := by
    simp [Measure.real, ν, I, Real.volume_Ioc, hT.le]
  let shift := fun t : ℝ => max 0 (min T t)
  have hshift : ∀ t ∈ I, shift t = t := fun t ht => by
    dsimp [shift]
    rw [min_eq_right ht.2, max_eq_right ht.1.le]
  let H : E → ℝ → ℝ := fun x t => G (x + shift t • v)
  have hHc : Continuous (uncurry H) := hGc.comp (by
    change Continuous (fun p : E × ℝ => p.1 + max 0 (min T p.2) • v)
    fun_prop)
  have hHi : Integrable (uncurry H) ((volume : Measure E).prod ν) := by
    let K := Metric.closedBall (0 : E) (B + T)
    have hk : support (uncurry H) ⊆ K ×ˢ univ := by
      intro p hp
      refine ⟨?_, mem_univ _⟩
      have hx : p.1 + shift p.2 • v ∈ Ω := by
        by_contra hn
        exact hp (hG0 _ hn)
      have hpos : 0 ≤ shift p.2 := le_max_left _ _
      have hle : shift p.2 ≤ T := max_le hT.le (min_le_left _ _)
      have htv : ‖shift p.2 • v‖ ≤ T := by
        rw [norm_smul, Real.norm_of_nonneg hpos]
        exact (mul_le_of_le_one_right hpos hv).trans hle
      change p.1 ∈ Metric.closedBall (0 : E) (B + T)
      rw [Metric.mem_closedBall, dist_zero_right]
      calc
        ‖p.1‖ = ‖(p.1 + shift p.2 • v) - shift p.2 • v‖ := by rw [add_sub_cancel_right]
        _ ≤ B + T := (norm_sub_le _ _).trans (add_le_add (hB _ hx) htv)
    apply (integrableOn_iff_integrable_of_support_subset hk).mp
    rw [IntegrableOn, ← Measure.prod_restrict K univ, Measure.restrict_univ,
      show ν = volume.restrict I from rfl, Measure.prod_restrict]
    exact ((hHc.continuousOn).integrableOn_compact ((isCompact_closedBall _ _).prod isCompact_Icc)).mono_set
      (prod_mono_right Ioc_subset_Icc_self)
  have hpoint : ∀ x : E, F x ≤ T * ∫ t, H x t ∂ν := by
    intro x
    by_cases hx : x ∈ Ω
    · have hout : x + T • v ∉ Ω := by
        intro hy
        have hx0 : -B ≤ x 0 := by
          have h := (norm_le_pi_norm x 0).trans (hB x hx)
          rw [Real.norm_eq_abs] at h
          exact (abs_le.mp h).1
        have hy0 := (norm_le_pi_norm (x + T • v) 0).trans (hB _ hy)
        change ‖x 0 + T * 1‖ ≤ B at hy0
        rw [Real.norm_eq_abs] at hy0
        have := (abs_le.mp hy0).2
        linarith [show T = 2 * B + 1 from rfl]
      have huend : u (x + T • v) = 0 :=
        image_eq_zero_of_notMem_tsupport (fun h => hout (hs h))
      let d : ℝ → ℝ := fun t => fderiv ℝ u (x + t • v) v
      have hd : Continuous d := (hu.continuous_fderiv_apply (by norm_num)).comp <|
        show Continuous (fun t : ℝ => (x + t • v, v)) by fun_prop
      have hdi : Integrable d ν := (hd.intervalIntegrable 0 T).1
      have hHd : Integrable (H x) ν :=
        ((hGc.comp (show Continuous (fun t : ℝ => x + shift t • v) by dsimp [shift]; fun_prop)).intervalIntegrable 0 T).1
      have hFTC : ∫ t, d t ∂ν = -u x := by
        change (∫ t in Ioc 0 T, d t) = _
        rw [← intervalIntegral.integral_of_le hT.le]
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun t => u (x + t • v)) (fun t _ => ?_) (hd.intervalIntegrable _ _)]
        · simp [huend]
        · exact (hu.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt t
            (by simpa using (((hasDerivAt_id' t).smul_const v).const_add x))
      let k := u x / T
      have hsq : ∀ t ∈ I, d t ^ 2 ≤ H x t := by
        intro t ht
        have hh := (fderiv ℝ u (x + t • v)).le_opNorm v
        have hh' : ‖d t‖ ≤ ‖fderiv ℝ u (x + t • v)‖ :=
          hh.trans (mul_le_of_le_one_right (norm_nonneg _) hv)
        simpa [H, G, hshift t ht, Real.norm_eq_abs, sq_abs] using
          (pow_le_pow_left₀ (norm_nonneg _) hh' 2)
      have hle := integral_mono_ae (hdi.const_mul (-2 * k))
        ((integrable_const (k ^ 2)).add hHd) (by
          filter_upwards [ae_restrict_mem (μ := volume) (show MeasurableSet I from measurableSet_Ioc)]
            with t ht
          change (-2 * k) * d t ≤ k ^ 2 + H x t
          nlinarith [sq_nonneg (d t + k), hsq t ht])
      change (∫ t, (-2 * k) * d t ∂ν) ≤ ∫ t, k ^ 2 + H x t ∂ν at hle
      rw [integral_const_mul, integral_add (integrable_const _) hHd, hFTC,
        integral_const, hm, smul_eq_mul] at hle
      have hk : k * T = u x := div_mul_cancel₀ _ hT.ne'
      have haux : T * k ^ 2 ≤ ∫ t, H x t ∂ν := by
        nlinarith [congrArg (fun a : ℝ => k * a) hk]
      change u x ^ 2 ≤ T * _
      calc
        u x ^ 2 = T * (T * k ^ 2) := by rw [← hk]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left haux hT.le
    · rw [hF0 x hx]
      exact mul_nonneg hT.le (integral_nonneg fun t => sq_nonneg _)
  have hglobal : (∫ x, F x) ≤ T ^ 2 * ∫ x, G x := by
    calc
      _ ≤ ∫ x, T * ∫ t, H x t ∂ν :=
        integral_mono hFi (hHi.integral_prod_left.const_mul T) hpoint
      _ = _ := by
        rw [integral_const_mul, integral_integral_swap hHi]
        simp_rw [show ∀ t, (∫ x, H x t) = ∫ x, G x from
          fun t => integral_add_right_eq_self G (shift t • v)]
        rw [integral_const]
        rw [hm, smul_eq_mul]
        ring
  have hset (f : E → ℝ) (h : ∀ x ∉ Ω, f x = 0) : (∫ x in Ω, f x) = ∫ x, f x := by
    calc
      _ = ∫ x in univ, f x :=
        (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero MeasurableSet.univ
          (subset_univ Ω) (fun x hx => h x hx.2)).symm
      _ = _ := setIntegral_univ
  change (∫ x in Ω, F x) ≤ T ^ 2 * ∫ x in Ω, G x
  rw [hset F hF0, hset G hG0]
  exact hglobal
