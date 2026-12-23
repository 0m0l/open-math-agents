import OMAStatements.S_mo_454947
import Mathlib

open scoped BigOperators
open Set Filter Topology

namespace OMA.S_mo_454947

/-- Coordinate derivative, definitionally the statement's one. -/
noncomputable def pd (i : Fin 2) (f : (Fin 2 → ℝ) → ℝ) (x : Fin 2 → ℝ) : ℝ :=
  fderiv ℝ f x (Pi.single i 1)

/-- The counterexample field. -/
noncomputable def Xc : (Fin 2 → ℝ) → (Fin 2 → ℝ) :=
  fun x => ![(x 0 ^ 3 - x 0) * (1 - x 1 ^ 2), 0]

/-- Coefficients of the divergence-form operator. -/
noncomputable def coef (g : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ) (i j : Fin 2)
    (y : Fin 2 → ℝ) : ℝ :=
  Real.sqrt (metricDet g y) * metricInv g y i j

/-- The barrier. -/
noncomputable def wb (lam : ℝ) (x : Fin 2 → ℝ) : ℝ := Real.exp (lam * x 0)

theorem Xc_analytic : ∀ i : Fin 2, AnalyticOnNhd ℝ (fun x => Xc x i) Set.univ := by
  have h (i : Fin 2) : AnalyticOnNhd ℝ (fun x : Fin 2 → ℝ => x i) Set.univ :=
    fun x _ => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) i).analyticAt x
  intro i
  fin_cases i
  · exact ((h 0).pow 3 |>.sub (h 0)).mul (analyticOnNhd_const.sub ((h 1).pow 2))
  · exact analyticOnNhd_const

theorem Xc_smooth (i : Fin 2) : ContDiff ℝ (⊤ : ℕ∞) (fun x => Xc x i) :=
  (Xc_analytic i).contDiff

theorem pd_smooth {f : (Fin 2 → ℝ) → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (i : Fin 2) :
    ContDiff ℝ (⊤ : ℕ∞) (pd i f) := by
  have h := (contDiff_infty_iff_fderiv.1 hf).2
  exact h.clm_apply contDiff_const

theorem pd_mul {a f : (Fin 2 → ℝ) → ℝ} {x : Fin 2 → ℝ} (i : Fin 2)
    (ha : DifferentiableAt ℝ a x) (hf : DifferentiableAt ℝ f x) :
    pd i (fun y => a y * f y) x = pd i a x * f x + a x * pd i f x := by
  unfold pd
  rw [fderiv_fun_mul ha hf]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring

theorem pd_add_mul {f h : (Fin 2 → ℝ) → ℝ} {x : Fin 2 → ℝ} (i : Fin 2) (c : ℝ)
    (hf : DifferentiableAt ℝ f x) (hh : DifferentiableAt ℝ h x) :
    pd i (fun y => f y + c * h y) x = pd i f x + c * pd i h x := by
  unfold pd
  rw [fderiv_fun_add hf (hh.const_mul c), fderiv_const_mul hh]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]

theorem pd_sub_mul {f h : (Fin 2 → ℝ) → ℝ} {x : Fin 2 → ℝ} (i : Fin 2) (c : ℝ)
    (hf : DifferentiableAt ℝ f x) (hh : DifferentiableAt ℝ h x) :
    pd i (fun y => f y - c * h y) x = pd i f x - c * pd i h x := by
  unfold pd
  rw [fderiv_fun_sub hf (hh.const_mul c), fderiv_const_mul hh]
  simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]

theorem second_order_1d (φ : ℝ → ℝ) (hmin : IsLocalMin φ 0) (hd : deriv φ 0 = 0)
    (hc : ContinuousAt φ 0) : 0 ≤ deriv (deriv φ) 0 := by
  by_contra hneg
  push_neg at hneg
  have hmax : IsLocalMax φ 0 := isLocalMax_of_deriv_deriv_neg hneg hd hc
  have heq : φ =ᶠ[𝓝 0] fun _ => φ 0 := by
    filter_upwards [hmin, hmax] with y h1 h2
    exact le_antisymm h2 h1
  have h2 : deriv φ =ᶠ[𝓝 0] deriv (fun _ : ℝ => φ 0) := heq.deriv
  have h3 : deriv (deriv φ) 0 = deriv (deriv (fun _ : ℝ => φ 0)) 0 := h2.deriv_eq
  simp at h3
  linarith

theorem second_order_dir (v : (Fin 2 → ℝ) → ℝ) (hv : ContDiff ℝ (⊤ : ℕ∞) v)
    (p : Fin 2 → ℝ) (hmin : IsLocalMin v p) (d : Fin 2 → ℝ) :
    0 ≤ fderiv ℝ (fun y => fderiv ℝ v y d) p d := by
  let φ : ℝ → ℝ := fun t => v (p + t • d)
  have hline (t : ℝ) : HasDerivAt (fun s : ℝ => p + s • d) d t := by
    simpa using ((hasDerivAt_id t).smul_const d).const_add p
  have hvd : Differentiable ℝ v := hv.differentiable (by simp)
  have hfirst (t : ℝ) : deriv φ t = fderiv ℝ v (p + t • d) d := by
    exact ((hvd (p + t • d)).hasFDerivAt.comp_hasDerivAt t (hline t)).deriv
  have hfirstfun : deriv φ = fun t => fderiv ℝ v (p + t • d) d :=
    funext hfirst
  have hs : ContDiff ℝ (⊤ : ℕ∞) (fun y => fderiv ℝ v y d) :=
    (contDiff_infty_iff_fderiv.mp hv).2.clm_apply contDiff_const
  have hsd : Differentiable ℝ (fun y => fderiv ℝ v y d) :=
    hs.differentiable (by simp)
  have hsecond : deriv (deriv φ) 0 = fderiv ℝ (fun y => fderiv ℝ v y d) p d := by
    rw [hfirstfun]
    simpa only [Function.comp_def, zero_smul, add_zero] using ((hsd (p + (0 : ℝ) • d)).hasFDerivAt.comp_hasDerivAt 0 (hline 0)).deriv
  have hm : IsLocalMin φ 0 := by
    have hm' : IsLocalMin v (p + (0 : ℝ) • d) := by simpa using hmin
    exact hm'.comp_continuous (g := fun s : ℝ => p + s • d) (b := 0)
      (hline 0).continuousAt
  have hz : deriv φ 0 = 0 := by
    rw [hfirst]
    simp [hmin.fderiv_eq_zero]
  have hc : ContinuousAt φ 0 :=
    hv.continuous.continuousAt.comp (hline 0).continuousAt
  rw [← hsecond]
  exact second_order_1d φ hm hz hc

namespace CodexW99459

theorem expand (f : (Fin 2 → ℝ) → ℝ) (x d : Fin 2 → ℝ) :
    fderiv ℝ f x d = d 0 * pd 0 f x + d 1 * pd 1 f x := by
  have hd : d = d 0 • Pi.single 0 1 + d 1 • Pi.single 1 1 := by
    ext i
    fin_cases i <;> simp
  calc
    fderiv ℝ f x d = fderiv ℝ f x (d 0 • Pi.single 0 1 + d 1 • Pi.single 1 1) :=
      congrArg (fderiv ℝ f x) hd
    _ = _ := by simp [map_add, map_smul, pd, smul_eq_mul]

theorem expand_second (v : (Fin 2 → ℝ) → ℝ) (hv : ContDiff ℝ (⊤ : ℕ∞) v)
    (p d : Fin 2 → ℝ) :
    fderiv ℝ (fun y => fderiv ℝ v y d) p d =
      d 0 * d 0 * pd 0 (pd 0 v) p + d 0 * d 1 * pd 0 (pd 1 v) p +
      d 1 * d 0 * pd 1 (pd 0 v) p + d 1 * d 1 * pd 1 (pd 1 v) p := by
  have h0 : DifferentiableAt ℝ (pd 0 v) p :=
    (pd_smooth hv 0).differentiable (by simp) p
  have h1 : DifferentiableAt ℝ (pd 1 v) p :=
    (pd_smooth hv 1).differentiable (by simp) p
  have he : (fun y => fderiv ℝ v y d) =
      (fun y => d 0 * pd 0 v y + d 1 * pd 1 v y) := by
    funext y
    exact CodexW99459.expand v y d
  rw [he, fderiv_fun_add (h0.const_mul (d 0)) (h1.const_mul (d 1)),
    fderiv_const_mul h0, fderiv_const_mul h1]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  rw [CodexW99459.expand (pd 0 v), CodexW99459.expand (pd 1 v)]
  ring

end CodexW99459

theorem trace_nonneg (v : (Fin 2 → ℝ) → ℝ) (hv : ContDiff ℝ (⊤ : ℕ∞) v)
    (p : Fin 2 → ℝ) (hmin : IsLocalMin v p) (a : Fin 2 → Fin 2 → ℝ)
    (hs : a 0 1 = a 1 0) (h0 : 0 < a 0 0) (hdet : 0 < a 0 0 * a 1 1 - a 0 1 * a 1 0) :
    0 ≤ ∑ i : Fin 2, ∑ j : Fin 2, a i j * pd i (pd j v) p := by
  have hq := second_order_dir v hv p hmin ![a 0 0, a 0 1]
  have hr := second_order_dir v hv p hmin ![0, 1]
  rw [CodexW99459.expand_second v hv] at hq hr
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    zero_mul, one_mul, mul_zero, add_zero, zero_add] at hq hr
  simp only [Fin.sum_univ_two]
  have hprod := mul_nonneg (le_of_lt hdet) hr
  have hid :
      a 0 0 * (a 0 0 * pd 0 (pd 0 v) p + a 0 1 * pd 0 (pd 1 v) p +
        (a 1 0 * pd 1 (pd 0 v) p + a 1 1 * pd 1 (pd 1 v) p)) =
      (a 0 0 * a 0 0 * pd 0 (pd 0 v) p + a 0 0 * a 0 1 * pd 0 (pd 1 v) p +
        a 0 1 * a 0 0 * pd 1 (pd 0 v) p + a 0 1 * a 0 1 * pd 1 (pd 1 v) p) +
      (a 0 0 * a 1 1 - a 0 1 * a 1 0) * pd 1 (pd 1 v) p := by
    rw [hs]
    ring
  exact nonneg_of_mul_nonneg_right (hid.symm ▸ add_nonneg hq hprod) h0

theorem metric_pos (g : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ)
    (hg : IsSmoothRiemannianMetric g) (x : Fin 2 → ℝ) :
    0 < metricDet g x ∧ 0 < g x 1 1 := by
  have h00 : 0 < g x 0 0 := by
    have h := hg.2.2 x ![1, 0] (by
      intro h
      have h0 := congrFun h 0
      simpa using h0)
    simpa [Fin.sum_univ_two] using h
  have h11 : 0 < g x 1 1 := by
    have h := hg.2.2 x ![0, 1] (by
      intro h
      have h1 := congrFun h 1
      simpa using h1)
    simpa [Fin.sum_univ_two] using h
  have hv : (![ -(g x 0 1), g x 0 0] : Fin 2 → ℝ) ≠ 0 := by
    intro h
    have h1 := congrFun h 1
    have hz : g x 0 0 = 0 := by simpa using h1
    exact (ne_of_gt h00) hz
  have hq := hg.2.2 x ![-(g x 0 1), g x 0 0] hv
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons] at hq
  have hs := hg.2.1 x 0 1
  have hprod : 0 < g x 0 0 * metricDet g x := by
    unfold metricDet
    rw [← hs] at hq ⊢
    nlinarith only [hq]
  exact ⟨(mul_pos_iff_of_pos_left h00).mp hprod, h11⟩

theorem coef_smooth (g : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ)
    (hg : IsSmoothRiemannianMetric g) (i j : Fin 2) :
    ContDiff ℝ (⊤ : ℕ∞) (coef g i j) := by
  have hd : ContDiff ℝ (⊤ : ℕ∞) (metricDet g) :=
    ((hg.1 0 0).mul (hg.1 1 1)).sub ((hg.1 0 1).mul (hg.1 1 0))
  have hn : ∀ x, metricDet g x ≠ 0 := fun x => ne_of_gt (metric_pos g hg x).1
  have hs := hd.sqrt hn
  unfold coef
  apply hs.mul
  fin_cases i <;> fin_cases j
  · exact (hg.1 1 1).div hd hn
  · exact (hg.1 0 1).neg.div hd hn
  · exact (hg.1 1 0).neg.div hd hn
  · exact (hg.1 0 0).div hd hn

theorem coef_props (g : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ)
    (hg : IsSmoothRiemannianMetric g) (y : Fin 2 → ℝ) :
    coef g 0 1 y = coef g 1 0 y ∧ 0 < coef g 0 0 y ∧
      0 < coef g 0 0 y * coef g 1 1 y - coef g 0 1 y * coef g 1 0 y := by
  obtain ⟨hd, h11⟩ := metric_pos g hg y
  have hs : 0 < Real.sqrt (metricDet g y) := Real.sqrt_pos.2 hd
  constructor
  · change Real.sqrt (metricDet g y) * (-g y 0 1 / metricDet g y) =
      Real.sqrt (metricDet g y) * (-g y 1 0 / metricDet g y)
    rw [hg.2.1 y 0 1]
  constructor
  · change 0 < Real.sqrt (metricDet g y) * (g y 1 1 / metricDet g y)
    exact mul_pos hs (div_pos h11 hd)
  · have heq : coef g 0 0 y * coef g 1 1 y -
        coef g 0 1 y * coef g 1 0 y = 1 := by
      change Real.sqrt (metricDet g y) * (g y 1 1 / metricDet g y) *
          (Real.sqrt (metricDet g y) * (g y 0 0 / metricDet g y)) -
          Real.sqrt (metricDet g y) * (-g y 0 1 / metricDet g y) *
          (Real.sqrt (metricDet g y) * (-g y 1 0 / metricDet g y)) = 1
      calc
        _ = (Real.sqrt (metricDet g y)) ^ 2 * metricDet g y /
            (metricDet g y) ^ 2 := by
          field_simp [ne_of_gt hd]
          unfold metricDet
          ring
        _ = 1 := by
          rw [Real.sq_sqrt hd.le]
          field_simp
    rw [heq]
    norm_num

theorem u_smooth (ρ : (Fin 2 → ℝ) → ℝ) (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (hρ0 : ∀ x, ρ x ≠ 0) :
    ContDiff ℝ (⊤ : ℕ∞) (divVol ρ Xc) := by
  have h : ∀ i : Fin 2, ContDiff ℝ (⊤ : ℕ∞) (pd i (fun y => ρ y * Xc y i)) :=
    fun i => pd_smooth (hρ.mul (Xc_smooth i)) i
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun x => 1 / ρ x) := contDiff_const.div hρ hρ0
  have h2 : ContDiff ℝ (⊤ : ℕ∞) (fun x => ∑ i : Fin 2, pd i (fun y => ρ y * Xc y i) x) :=
    ContDiff.sum (fun i _ => h i)
  exact h1.mul h2

theorem u_at_zero (ρ : (Fin 2 → ℝ) → ℝ) (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (hρ0 : ∀ x, ρ x ≠ 0)
    (p : Fin 2 → ℝ) (hp : (p 0 ^ 3 - p 0) * (1 - p 1 ^ 2) = 0) :
    divVol ρ Xc p = (3 * p 0 ^ 2 - 1) * (1 - p 1 ^ 2) := by
  have h0 := hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 2) p
  have h1 := hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin 2) p
  have hd := ((h0.pow 3).sub h0).mul ((hasFDerivAt_const (1 : ℝ) p).sub (h1.pow 2))
  have hx : pd 0 (fun y => Xc y 0) p = (3 * p 0 ^ 2 - 1) * (1 - p 1 ^ 2) := by
    change fderiv ℝ (fun y : Fin 2 → ℝ => (y 0 ^ 3 - y 0) * (1 - y 1 ^ 2)) p
      (Pi.single 0 1) = _
    have he : fderiv ℝ (fun y : Fin 2 → ℝ => (y 0 ^ 3 - y 0) * (1 - y 1 ^ 2)) p =
        _ := hd.fderiv
    rw [he]
    simp
    ring
  have hz : Xc p 0 = 0 := by simpa [Xc] using hp
  have hz1 : pd 1 (fun y => ρ y * Xc y 1) p = 0 := by
    simp [Xc, pd]
  change (1 / ρ p) * (∑ i : Fin 2, pd i (fun y => ρ y * Xc y i) p) = _
  rw [Fin.sum_univ_two, hz1, add_zero]
  rw [pd_mul 0 ((hρ.differentiable (by simp)).differentiableAt)
    (((Xc_smooth 0).differentiable (by simp)).differentiableAt)]
  rw [hz, mul_zero, zero_add, hx]
  field_simp [hρ0 p]

theorem sphere_facts (p : Fin 2 → ℝ) (hp : ‖p‖ = 1) :
    (p 0 ^ 3 - p 0) * (1 - p 1 ^ 2) = 0 ∧ 0 ≤ (3 * p 0 ^ 2 - 1) * (1 - p 1 ^ 2) ∧ p 0 ≤ 1 := by
  have hb (i : Fin 2) : |p i| ≤ 1 := by
    simpa only [Real.norm_eq_abs, hp] using norm_le_pi_norm p i
  have he : |p 0| = 1 ∨ |p 1| = 1 := by
    by_contra h
    have hn := not_or.mp h
    have hl : ‖p‖ < 1 := (pi_norm_lt_iff (by norm_num : (0 : ℝ) < 1)).2 (by
      intro i
      fin_cases i
      · change |p 0| < 1
        have hbound := hb 0
        have hne := hn.1
        by_contra hnot
        apply hne
        linarith
      · change |p 1| < 1
        have hbound := hb 1
        have hne := hn.2
        by_contra hnot
        apply hne
        linarith)
    exact (ne_of_lt hl) hp
  have hs : p 0 ^ 2 = 1 ∨ p 1 ^ 2 = 1 := by
    rcases he with h | h
    · left
      nlinarith [sq_abs (p 0)]
    · right
      nlinarith [sq_abs (p 1)]
  have h0 := (abs_le.mp (hb 0)).2
  have h1 := abs_le.mp (hb 1)
  have hy : p 1 ^ 2 ≤ 1 := by
    have hm := mul_nonneg (by linarith : 0 ≤ 1 - p 1)
      (by linarith : 0 ≤ 1 + p 1)
    nlinarith
  rcases hs with hx | hy'
  · have hc : p 0 ^ 3 - p 0 = 0 := by
      calc
        p 0 ^ 3 - p 0 = p 0 * (p 0 ^ 2 - 1) := by ring
        _ = 0 := by rw [hx]; ring
    refine ⟨by rw [hc, zero_mul], ?_, h0⟩
    rw [hx]
    nlinarith
  · exact ⟨by rw [hy']; ring, by rw [hy']; ring_nf; rfl, h0⟩

theorem barrier (a c : (Fin 2 → ℝ) → ℝ) (ha : Continuous a) (hc : Continuous c)
    (hpos : ∀ x, 0 < a x) :
    ∃ lam : ℝ, 0 < lam ∧ ∀ x ∈ Metric.closedBall (0 : Fin 2 → ℝ) 1, 0 < lam * a x + c x := by
  have hne : (Metric.closedBall (0 : Fin 2 → ℝ) 1).Nonempty :=
    ⟨0, by simp⟩
  obtain ⟨u, hu, hamin⟩ :=
    (isCompact_closedBall (0 : Fin 2 → ℝ) 1).exists_isMinOn hne ha.continuousOn
  obtain ⟨v, hv, hcmin⟩ :=
    (isCompact_closedBall (0 : Fin 2 → ℝ) 1).exists_isMinOn hne hc.continuousOn
  have hnum : 0 < |c v| + 1 := by positivity
  have hlam : 0 < (|c v| + 1) / a u := div_pos hnum (hpos u)
  refine ⟨(|c v| + 1) / a u, hlam, ?_⟩
  intro x hx
  have hax : a u ≤ a x := isMinOn_iff.mp hamin x hx
  have hcx : c v ≤ c x := isMinOn_iff.mp hcmin x hx
  have hmul := mul_le_mul_of_nonneg_left hax (le_of_lt hlam)
  have heq : (|c v| + 1) / a u * a u = |c v| + 1 :=
    div_mul_cancel₀ _ (ne_of_gt (hpos u))
  rw [heq] at hmul
  have habs := neg_abs_le (c v)
  linarith

theorem wb_smooth (lam : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (wb lam) := by
  unfold wb
  exact (contDiff_const.mul (contDiff_apply ℝ ℝ (0 : Fin 2))).exp

theorem pd0_wb (lam : ℝ) : pd 0 (wb lam) = fun y => lam * wb lam y := by
  funext y
  have h : HasFDerivAt (fun x : Fin 2 → ℝ => Real.exp (lam * x 0)) _ y :=
    ((hasFDerivAt_apply (0 : Fin 2) y).const_mul lam).exp
  unfold pd wb
  rw [h.fderiv]
  simp
  ring

theorem pd1_wb (lam : ℝ) : pd 1 (wb lam) = fun _ => 0 := by
  funext y
  have h : HasFDerivAt (fun x : Fin 2 → ℝ => Real.exp (lam * x 0)) _ y :=
    ((hasFDerivAt_apply (0 : Fin 2) y).const_mul lam).exp
  unfold pd wb
  rw [h.fderiv]
  simp

theorem no_metric (g : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ) (ρ : (Fin 2 → ℝ) → ℝ)
    (hg : IsSmoothRiemannianMetric g) (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (hρ0 : ∀ x, ρ x ≠ 0)
    (hharm : ∀ x, laplaceBeltrami g (divVol ρ Xc) x = 0) : False := by
  obtain ⟨u, hu_def⟩ : ∃ u, u = divVol ρ Xc := ⟨_, rfl⟩
  rw [← hu_def] at hharm
  have hu : ContDiff ℝ (⊤ : ℕ∞) u := by rw [hu_def]; exact u_smooth ρ hρ hρ0
  have hA : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (coef g i j) := coef_smooth g hg
  have hM : ∀ x, ∑ i : Fin 2, ∑ j : Fin 2, pd i (fun y => coef g i j y * pd j u y) x = 0 := by
    intro x
    have h1 : (1 / Real.sqrt (metricDet g x)) *
        ∑ i : Fin 2, ∑ j : Fin 2, pd i (fun y => coef g i j y * pd j u y) x = 0 := hharm x
    have hpos : 0 < Real.sqrt (metricDet g x) := Real.sqrt_pos.2 (metric_pos g hg x).1
    exact (mul_eq_zero.1 h1).resolve_left (one_div_pos.2 hpos).ne'
  have hdiff : ∀ f : (Fin 2 → ℝ) → ℝ, ContDiff ℝ (⊤ : ℕ∞) f → Differentiable ℝ f :=
    fun f hf => hf.differentiable (by simp)
  have hcm : ∀ (i : Fin 2) (c : ℝ) (f : (Fin 2 → ℝ) → ℝ) (x : Fin 2 → ℝ),
      DifferentiableAt ℝ f x → pd i (fun y => c * f y) x = c * pd i f x := by
    intro i c f x hf
    simp only [pd]
    rw [fderiv_const_mul hf]
    simp
  obtain ⟨lam, hlam, hbar⟩ := barrier (coef g 0 0)
    (fun x => pd 0 (coef g 0 0) x + pd 1 (coef g 1 0) x) (hA 0 0).continuous
    ((pd_smooth (hA 0 0) 0).continuous.add (pd_smooth (hA 1 0) 1).continuous)
    (fun x => (coef_props g hg x).2.1)
  obtain ⟨ε, hε_def⟩ : ∃ ε : ℝ, ε = Real.exp (-lam) := ⟨_, rfl⟩
  have hε : 0 < ε := by rw [hε_def]; exact Real.exp_pos _
  have hw : ContDiff ℝ (⊤ : ℕ∞) (wb lam) := wb_smooth lam
  obtain ⟨V, hV⟩ : ∃ V : (Fin 2 → ℝ) → ℝ, V = fun x => u x - ε * wb lam x := ⟨_, rfl⟩
  have hVs : ContDiff ℝ (⊤ : ℕ∞) V := by rw [hV]; exact hu.sub (contDiff_const.mul hw)
  obtain ⟨p, hpK, hpmin⟩ := (isCompact_closedBall (0 : Fin 2 → ℝ) 1).exists_isMinOn
    ⟨0, Metric.mem_closedBall_self zero_le_one⟩ hVs.continuous.continuousOn
  have hu0 : u 0 = -1 := by
    rw [hu_def, u_at_zero ρ hρ hρ0 0 (by simp)]
    norm_num
  have hV0 : V 0 < -1 := by
    have : 0 < ε * wb lam 0 := mul_pos hε (Real.exp_pos _)
    rw [hV]
    show u 0 - ε * wb lam 0 < -1
    linarith
  have hVb : ∀ q : Fin 2 → ℝ, ‖q‖ = 1 → -1 ≤ V q := by
    intro q hq
    obtain ⟨hz, hnn, hq0⟩ := sphere_facts q hq
    have huq : 0 ≤ u q := by rw [hu_def, u_at_zero ρ hρ hρ0 q hz]; exact hnn
    have hwq : ε * wb lam q ≤ 1 := by
      rw [hε_def, wb, ← Real.exp_add, ← Real.exp_zero]
      exact Real.exp_le_exp.2 (by nlinarith [mul_le_mul_of_nonneg_left hq0 hlam.le])
    rw [hV]
    show -1 ≤ u q - ε * wb lam q
    linarith
  have hp1 : ‖p‖ < 1 := by
    rcases (mem_closedBall_zero_iff.1 hpK).lt_or_eq with h | h
    · exact h
    · exfalso
      have h1 := isMinOn_iff.1 hpmin 0 (Metric.mem_closedBall_self zero_le_one)
      have h2 := hVb p h
      linarith
  have hloc : IsLocalMin V p := hpmin.isLocalMin
    (Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hp1))
      Metric.ball_subset_closedBall)
  have hgrad : fderiv ℝ V p = 0 := hloc.fderiv_eq_zero
  have hdu := hdiff u hu
  have hdw := hdiff (wb lam) hw
  have hlin : ∀ j y, pd j V y = pd j u y - ε * pd j (wb lam) y := by
    intro j y
    rw [hV]
    exact pd_sub_mul j ε (hdu y) (hdw y)
  have hdu_p : ∀ j, pd j u p = ε * pd j (wb lam) p := by
    intro j
    have h0 : pd j V p = 0 := by simp only [pd, hgrad, ContinuousLinearMap.zero_apply]
    have := hlin j p
    linarith
  have hddu : ∀ i j, pd i (pd j u) p = pd i (pd j V) p + ε * pd i (pd j (wb lam)) p := by
    intro i j
    have hfun : pd j u = fun y => pd j V y + ε * pd j (wb lam) y := by
      funext y
      rw [hlin j y]
      ring
    rw [hfun]
    exact pd_add_mul i ε ((hdiff _ (pd_smooth hVs j)) p) ((hdiff _ (pd_smooth hw j)) p)
  have hexp : ∀ i j, pd i (fun y => coef g i j y * pd j u y) p =
      pd i (coef g i j) p * pd j u p + coef g i j p * pd i (pd j u) p :=
    fun i j => pd_mul i ((hdiff _ (hA i j)) p) ((hdiff _ (pd_smooth hu j)) p)
  have hw0 : pd 0 (wb lam) p = lam * wb lam p := by rw [pd0_wb]
  have hw1 : pd 1 (wb lam) p = 0 := by rw [pd1_wb]
  have hw00 : pd 0 (pd 0 (wb lam)) p = lam * (lam * wb lam p) := by
    rw [pd0_wb, hcm 0 lam (wb lam) p (hdw p), hw0]
  have hw10 : pd 1 (pd 0 (wb lam)) p = 0 := by
    rw [pd0_wb, hcm 1 lam (wb lam) p (hdw p), hw1, mul_zero]
  have hw01 : pd 0 (pd 1 (wb lam)) p = 0 := by
    rw [pd1_wb]
    simp [pd]
  have hw11 : pd 1 (pd 1 (wb lam)) p = 0 := by
    rw [pd1_wb]
    simp [pd]
  have hT := trace_nonneg V hVs p hloc (fun i j => coef g i j p)
    (coef_props g hg p).1 (coef_props g hg p).2.1 (coef_props g hg p).2.2
  have hbp : 0 < lam * coef g 0 0 p + (pd 0 (coef g 0 0) p + pd 1 (coef g 1 0) p) :=
    hbar p hpK
  have hwp : 0 < wb lam p := Real.exp_pos _
  have h0 := hM p
  simp only [Fin.sum_univ_two] at h0 hT
  rw [hexp 0 0, hexp 0 1, hexp 1 0, hexp 1 1, hdu_p 0, hdu_p 1, hddu 0 0, hddu 0 1,
    hddu 1 0, hddu 1 1, hw0, hw1, hw00, hw10, hw01, hw11] at h0
  nlinarith [mul_pos (mul_pos (mul_pos hε hlam) hwp) hbp]

end OMA.S_mo_454947

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_454947.main) := by
  intro h
  obtain ⟨g, ρ, hg, hρ, hρ0, hharm⟩ := h OMA.S_mo_454947.Xc OMA.S_mo_454947.Xc_analytic
  exact OMA.S_mo_454947.no_metric g ρ hg hρ hρ0 hharm
