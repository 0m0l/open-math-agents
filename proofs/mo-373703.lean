import OMAStatements.S_mo_373703
import Mathlib

namespace OMA_H_S
open OMA.S_mo_373703 Real MeasureTheory intervalIntegral

theorem cs (g : ℝ → ℝ) (hg : ContDiff ℝ 1 g) (a b : ℝ) (hab : a ≤ b) :
    (g b - g a)^2 ≤ (b - a) * ∫ x in a..b, (deriv g x)^2 := by
  have hd : Continuous (deriv g) := hg.continuous_deriv le_rfl
  rcases hab.eq_or_lt with h | h
  · subst h; simp
  set k := (g b - g a) / (b - a) with hk
  have hftc : ∫ x in a..b, deriv g x = g b - g a :=
    integral_deriv_eq_sub (fun x _ => (hg.differentiable one_ne_zero) x) (hd.intervalIntegrable _ _)
  have h0 : 0 ≤ ∫ x in a..b, (deriv g x - k)^2 :=
    integral_nonneg hab (fun x _ => sq_nonneg _)
  have e : (∫ x in a..b, (deriv g x - k)^2)
      = (∫ x in a..b, (deriv g x)^2) - 2 * k * (g b - g a) + k^2 * (b - a) := by
    have : (fun x => (deriv g x - k)^2) = fun x => ((deriv g x)^2 - 2 * k * deriv g x) + k^2 := by
      funext x; ring
    rw [this, intervalIntegral.integral_add, intervalIntegral.integral_sub, intervalIntegral.integral_const_mul, hftc,
      intervalIntegral.integral_const, smul_eq_mul]
    · ring
    all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _
  have hba : 0 < b - a := by linarith
  have hk' : g b - g a = k * (b - a) := by rw [hk]; field_simp
  rw [e, hk'] at h0
  rw [hk']
  nlinarith [mul_nonneg hba.le h0]

theorem poin (g : ℝ → ℝ) (L : ℝ) (hL : 0 < L) (hg : ContDiff ℝ 1 g) (h0 : g 0 = 0) (h1 : g L = 0) :
    (∫ x in (0 : ℝ)..L, (g x) ^ 2) ≤ (L ^ 2 / 8) * ∫ x in (0 : ℝ)..L, (deriv g x) ^ 2 := by
  have hd : Continuous (deriv g) := hg.continuous_deriv le_rfl
  have hc := hg.continuous
  have hi : ∀ a b : ℝ, IntervalIntegrable (fun x => (deriv g x)^2) volume a b :=
    fun a b => Continuous.intervalIntegrable (by fun_prop) _ _
  have hi2 : ∀ a b : ℝ, IntervalIntegrable (fun x => (g x)^2) volume a b :=
    fun a b => Continuous.intervalIntegrable (by fun_prop) _ _
  set A := ∫ x in (0:ℝ)..(L/2), (deriv g x)^2 with hA
  set B := ∫ x in (L/2)..L, (deriv g x)^2 with hB
  have p1 : (∫ x in (0:ℝ)..(L/2), (g x)^2) ≤ ∫ x in (0:ℝ)..(L/2), x * A := by
    apply integral_mono_on (by linarith) (hi2 _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
    intro x hx
    have h := cs g hg 0 x hx.1
    rw [h0, sub_zero, sub_zero] at h
    refine h.trans (mul_le_mul_of_nonneg_left ?_ hx.1)
    exact integral_mono_interval le_rfl hx.1 hx.2
      (Filter.Eventually.of_forall fun _ => sq_nonneg _) (hi _ _)
  have p2 : (∫ x in (L/2)..L, (g x)^2) ≤ ∫ x in (L/2)..L, (L - x) * B := by
    apply integral_mono_on (by linarith) (hi2 _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
    intro x hx
    have h := cs g hg x L hx.2
    rw [h1, zero_sub, neg_sq] at h
    refine h.trans (mul_le_mul_of_nonneg_left ?_ (by linarith [hx.2]))
    exact integral_mono_interval hx.1 hx.2 le_rfl
      (Filter.Eventually.of_forall fun _ => sq_nonneg _) (hi _ _)
  have q1 : (∫ x in (0:ℝ)..(L/2), x * A) = L^2/8 * A := by
    rw [intervalIntegral.integral_mul_const, integral_id]; ring
  have q2 : (∫ x in (L/2)..L, (L - x) * B) = L^2/8 * B := by
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_sub, integral_id,
      intervalIntegral.integral_const, smul_eq_mul]
    · ring
    all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _
  rw [← integral_add_adjacent_intervals (hi2 0 (L/2)) (hi2 (L/2) L),
    ← integral_add_adjacent_intervals (hi 0 (L/2)) (hi (L/2) L), ← hA, ← hB, mul_add]
  linarith

theorem energy (w V : ℝ → ℝ → ℝ) (L T : ℝ) (hL : 0 < L)
    (hw : ContDiff ℝ 2 (Function.uncurry w))
    (heq : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x ∈ Set.Icc (0 : ℝ) L,
        deriv (fun s => w s x) t -
          deriv (fun z => deriv (fun r => w t r) z) x + V t x * w t x = 0)
    (hV : Continuous (Function.uncurry V))
    (hbc : ∀ t ∈ Set.Icc (0 : ℝ) T, w t 0 = 0 ∧ w t L = 0) (k : ℝ)
    (hk : ∀ t ∈ Set.Icc (0 : ℝ) T,
      -(∫ x in (0:ℝ)..L, (deriv (fun r => w t r) x)^2) - (∫ x in (0:ℝ)..L, V t x * (w t x)^2)
        ≤ k * heatEnergy w L t) :
    ∀ t ∈ Set.Icc (0 : ℝ) T, heatEnergy w L t ≤ Real.exp (k * t) * heatEnergy w L 0 := by
  set F := Function.uncurry w with hF
  have hFd : Differentiable ℝ F := hw.differentiable two_ne_zero
  set D : ℝ × ℝ → ℝ := fun p => fderiv ℝ F p (1, 0) with hD
  have hDc : Continuous D := (hw.continuous_fderiv two_ne_zero).clm_apply continuous_const
  have hwt : ∀ t x, HasDerivAt (fun s => w s x) (D (t, x)) t := by
    intro t x
    have h := (hFd (t, x)).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))
    exact h
  have hwc : Continuous (fun p : ℝ × ℝ => w p.1 p.2) := hw.continuous
  have hslice : ∀ t, ContDiff ℝ 2 (fun r => w t r) := by
    intro t
    exact hw.comp (contDiff_const.prodMk contDiff_id)
  have hcw : ∀ t, Continuous (fun x => w t x) := fun t => (hslice t).continuous
  have hE : ∀ t, HasDerivAt (heatEnergy w L) (∫ x in (0:ℝ)..L, w t x * D (t, x)) t := by
    intro t
    set G : ℝ × ℝ → ℝ := fun p => 2 * w p.1 p.2 * D p with hG
    have hGc : Continuous G := (continuous_const.mul hwc).mul hDc
    obtain ⟨C, hC⟩ := ((isCompact_closedBall t 1).prod (isCompact_uIcc (a := (0:ℝ)) (b := L))).exists_bound_of_continuousOn hGc.continuousOn
    have h := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun s x => (w s x)^2) (F' := fun s x => G (s, x)) (x₀ := t) (a := 0) (b := L)
      (μ := volume) (bound := fun _ => C) (s := Metric.ball t 1) (Metric.ball_mem_nhds t one_pos)
      (Filter.Eventually.of_forall fun s => ((hcw s).pow 2).aestronglyMeasurable)
      (Continuous.intervalIntegrable ((hcw t).pow 2) _ _)
      (hGc.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x hx s hs =>
        hC (s, x) ⟨Metric.ball_subset_closedBall hs, Set.uIoc_subset_uIcc hx⟩)
      intervalIntegrable_const
      (Filter.Eventually.of_forall fun x _ s _ => by
        have := (hwt s x).fun_pow 2
        simpa [hG] using this)).2
    have h2 := h.const_mul (1/2 : ℝ)
    have e : (1/2 : ℝ) * (∫ x in (0:ℝ)..L, G (t, x)) = ∫ x in (0:ℝ)..L, w t x * D (t, x) := by
      rw [← intervalIntegral.integral_const_mul]
      congr 1; funext x; simp only [hG]; ring
    rw [e] at h2
    exact h2
  have hle : ∀ t ∈ Set.Icc (0:ℝ) T, (∫ x in (0:ℝ)..L, w t x * D (t, x)) ≤ k * heatEnergy w L t := by
    intro t ht
    have hs := hslice t
    have h1 : ContDiff ℝ 1 (deriv (fun r => w t r)) :=
      (contDiff_succ_iff_deriv.1 (show ContDiff ℝ (1+1) (fun r => w t r) by
        rw [one_add_one_eq_two]; exact hs)).2.2
    have hd1 : Continuous (deriv (fun r => w t r)) := h1.continuous
    have hd2 : Continuous (deriv (deriv (fun r => w t r))) := h1.continuous_deriv le_rfl
    have hVc : Continuous (fun x => V t x) := hV.comp (continuous_const.prodMk continuous_id)
    have hwx := hcw t
    have ibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (u := fun x => w t x) (u' := deriv (fun r => w t r))
      (v := deriv (fun r => w t r)) (v' := deriv (deriv (fun r => w t r))) (a := 0) (b := L)
      (fun x _ => ((hs.differentiable two_ne_zero) x).hasDerivAt)
      (fun x _ => ((h1.differentiable one_ne_zero) x).hasDerivAt)
      (hd1.intervalIntegrable _ _) (hd2.intervalIntegrable _ _)
    rw [(hbc t ht).1, (hbc t ht).2] at ibp
    have e : (∫ x in (0:ℝ)..L, w t x * D (t, x))
        = (∫ x in (0:ℝ)..L, w t x * deriv (deriv (fun r => w t r)) x)
          - ∫ x in (0:ℝ)..L, V t x * (w t x)^2 := by
      rw [← intervalIntegral.integral_sub]
      · apply intervalIntegral.integral_congr
        intro x hx
        rw [Set.uIcc_of_le hL.le] at hx
        have h := heq t ht x hx
        rw [(hwt t x).deriv] at h
        have : D (t, x) = deriv (deriv (fun r => w t r)) x - V t x * w t x := by
          linarith
        simp only [this]; ring
      all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _
    have e2 : (∫ x in (0:ℝ)..L, deriv (fun r => w t r) x * deriv (fun r => w t r) x)
        = ∫ x in (0:ℝ)..L, (deriv (fun r => w t r) x)^2 := by
      congr 1; funext x; ring
    rw [e, ibp, e2]
    simpa using hk t ht
  intro t ht
  have hder : ∀ s, HasDerivAt (fun s => heatEnergy w L s * Real.exp (-(k*s)))
      (((∫ x in (0:ℝ)..L, w s x * D (s, x)) - k * heatEnergy w L s) * Real.exp (-(k*s))) s := by
    intro s
    have h := (hE s).mul (((hasDerivAt_id s).const_mul k).neg.exp)
    refine h.congr_deriv ?_
    simp only [id_eq, Pi.neg_apply]
    ring
  have anti : AntitoneOn (fun s => heatEnergy w L s * Real.exp (-(k*s))) (Set.Icc 0 T) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (fun s _ => (hder s).continuousAt.continuousWithinAt)
      (fun s _ => (hder s).differentiableAt.differentiableWithinAt)
    intro s hs
    rw [(hder s).deriv]
    have := hle s (interior_subset hs)
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.exp_pos _).le
  have h := anti ⟨le_rfl, ht.1.trans ht.2⟩ ht ht.1
  simp only [mul_zero, neg_zero, Real.exp_zero, mul_one] at h
  have h2 := mul_le_mul_of_nonneg_left h (Real.exp_pos (k*t)).le
  have : Real.exp (k*t) * (heatEnergy w L t * Real.exp (-(k*t))) = heatEnergy w L t := by
    rw [Real.exp_neg]; field_simp
  rwa [this] at h2

end OMA_H_S

theorem OMA.solution : type_of% @OMA.S_mo_373703.main := by
  open OMA.S_mo_373703 Real MeasureTheory intervalIntegral in
  refine ⟨?_, OMA_H_S.poin, ?_, ?_, ?_⟩
  · intro w V L T M hL hT hM hw hV heq hbc hVb
    have hcw : ∀ t, Continuous (fun x => w t x) := fun t =>
      hw.continuous.comp (continuous_const.prodMk continuous_id)
    have main : ∀ t ∈ Set.Icc (0 : ℝ) T,
        heatEnergy w L t ≤ Real.exp (2 * M * t) * heatEnergy w L 0 := by
      apply OMA_H_S.energy w V L T hL hw heq hV hbc
      intro t ht
      have h1 : 0 ≤ ∫ x in (0:ℝ)..L, (deriv (fun r => w t r) x)^2 :=
        intervalIntegral.integral_nonneg hL.le (fun _ _ => sq_nonneg _)
      have hVc : Continuous (fun x => V t x) := hV.comp (continuous_const.prodMk continuous_id)
      have hwx := hcw t
      have h2 : (∫ x in (0:ℝ)..L, -M * (w t x)^2) ≤ ∫ x in (0:ℝ)..L, V t x * (w t x)^2 := by
        apply intervalIntegral.integral_mono_on hL.le
          (Continuous.intervalIntegrable (by fun_prop) _ _)
          (Continuous.intervalIntegrable (by fun_prop) _ _)
        intro x hx
        exact mul_le_mul_of_nonneg_right (hVb t ht x hx) (sq_nonneg _)
      rw [intervalIntegral.integral_const_mul] at h2
      unfold heatEnergy
      linarith
    refine ⟨main, fun h0 t ht x hx => ?_⟩
    have hE0 : heatEnergy w L 0 = 0 := by
      unfold heatEnergy
      rw [intervalIntegral.integral_congr (g := fun _ => (0:ℝ)), intervalIntegral.integral_zero,
        mul_zero]
      intro y hy
      rw [Set.uIcc_of_le hL.le] at hy
      simp [h0 y hy]
    have h := main t ht
    rw [hE0, mul_zero] at h
    unfold heatEnergy at h
    by_contra hne
    have : 0 < ∫ y in (0:ℝ)..L, (w t y)^2 :=
      intervalIntegral.integral_pos hL ((hcw t).pow 2).continuousOn (fun _ _ => sq_nonneg _)
        ⟨x, hx, by positivity⟩
    linarith
  · intro w V L T hL hT hw hV heq hbc hVb t ht
    have h := OMA_H_S.energy w V L T hL hw heq hV hbc (-(16 / L^2)) (by
      intro t ht
      have hs : ContDiff ℝ 1 (fun r => w t r) :=
        (hw.comp (contDiff_const.prodMk contDiff_id)).of_le one_le_two
      have p := OMA_H_S.poin (fun r => w t r) L hL hs (hbc t ht).1 (hbc t ht).2
      have h2 : 0 ≤ ∫ x in (0:ℝ)..L, V t x * (w t x)^2 :=
        intervalIntegral.integral_nonneg hL.le (fun x hx => mul_nonneg (hVb t ht x hx) (sq_nonneg _))
      unfold heatEnergy
      have e : -(16 / L^2) * (1/2 * ∫ x in (0:ℝ)..L, (w t x)^2)
          = -((8 / L^2) * ∫ x in (0:ℝ)..L, (w t x)^2) := by ring
      rw [e]
      have := mul_le_mul_of_nonneg_left p (show 0 ≤ 8 / L^2 by positivity)
      have e2 : ∀ z : ℝ, 8 / L^2 * (L^2/8 * z) = z := fun z => by field_simp
      rw [e2] at this
      linarith) t ht
    have e : -(16 / L^2) * t = -(16 * t / L^2) := by ring
    rwa [e] at h
  · intro lam T c hlam hT hc
    have hd : ∀ t : ℝ, HasDerivAt (duhamel lam c) (c t - lam * duhamel lam c t) t := by
      have e : duhamel lam c = fun t => Real.exp (-(lam*t)) * ∫ s in (0:ℝ)..t, Real.exp (lam*s) * c s := by
        funext t
        unfold duhamel
        rw [← intervalIntegral.integral_const_mul]
        congr 1; funext s
        rw [← mul_assoc, ← Real.exp_add]; ring_nf
      intro t
      have hg : Continuous (fun s => Real.exp (lam*s) * c s) := by fun_prop
      have h := (((hasDerivAt_id t).const_mul lam).neg.exp).mul
        (hg.integral_hasStrictDerivAt 0 t).hasDerivAt
      rw [e]
      refine h.congr_deriv ?_
      simp only [id_eq, Pi.neg_apply]
      have : Real.exp (-(lam*t)) * Real.exp (lam*t) = 1 := by
        rw [← Real.exp_add]; simp
      linear_combination (c t) * this
    have h0 : duhamel lam c 0 = 0 := by simp [duhamel]
    refine ⟨h0, hd, ?_⟩
    have hv : Continuous (duhamel lam c) :=
      continuous_iff_continuousAt.2 fun t => (hd t).continuousAt
    have ftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := T)
      (f := fun t => (duhamel lam c t)^2)
      (f' := fun t => 2 * duhamel lam c t * (c t - lam * duhamel lam c t))
      (fun t _ => by simpa using (hd t).fun_pow 2)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
    rw [h0] at ftc
    have m : (∫ t in (0:ℝ)..T, 2 * duhamel lam c t * (c t - lam * duhamel lam c t))
        ≤ ∫ t in (0:ℝ)..T, ((1/lam) * (c t)^2 - lam * (duhamel lam c t)^2) := by
      apply intervalIntegral.integral_mono_on hT.le
        (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _)
      intro t _
      have key : (1/lam) * (c t)^2 - lam * (duhamel lam c t)^2
          - 2 * duhamel lam c t * (c t - lam * duhamel lam c t)
          = (c t - lam * duhamel lam c t)^2 / lam := by
        field_simp; ring
      have : 0 ≤ (c t - lam * duhamel lam c t)^2 / lam := by positivity
      linarith
    rw [ftc, intervalIntegral.integral_sub, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul] at m
    · linarith
    all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _
  · intro c L hc hL u
    have hsq : Real.sqrt c ^ 2 = c := Real.sq_sqrt hc.le
    have hS : Real.sinh (Real.sqrt c * L) ≠ 0 :=
      (Real.sinh_pos_iff.2 (mul_pos (Real.sqrt_pos.2 hc) hL)).ne'
    refine ⟨fun t => ⟨?_, ?_⟩, fun t x => ?_⟩
    · simp only [u, sub_zero]; field_simp
    · simp [u]
    · have ht : HasDerivAt (fun s => u s x)
          (c * Real.exp (c*t) * Real.sinh (Real.sqrt c * (L - x)) / Real.sinh (Real.sqrt c * L)) t := by
        have h := ((((hasDerivAt_id t).const_mul c).exp).mul_const
          (Real.sinh (Real.sqrt c * (L - x)))).div_const (Real.sinh (Real.sqrt c * L))
        refine h.congr_deriv ?_
        simp only [id_eq]; ring
      have hin : ∀ z : ℝ, HasDerivAt (fun r => Real.sqrt c * (L - r)) (-Real.sqrt c) z := by
        intro z
        simpa using ((hasDerivAt_id z).const_sub L).const_mul (Real.sqrt c)
      have hx1 : (fun z => deriv (fun r => u t r) z) = fun z =>
          Real.exp (c*t) * (Real.cosh (Real.sqrt c * (L - z)) * (-Real.sqrt c)) / Real.sinh (Real.sqrt c * L) := by
        funext z
        exact (((hin z).sinh.const_mul (Real.exp (c*t))).div_const _).deriv
      have hx2 := ((((hin x).cosh.mul_const (-Real.sqrt c)).const_mul (Real.exp (c*t))).div_const
        (Real.sinh (Real.sqrt c * L))).deriv
      rw [ht.deriv, hx1, hx2]
      linear_combination (-(Real.exp (c*t) * Real.sinh (Real.sqrt c * (L - x)) / Real.sinh (Real.sqrt c * L))) * hsq
