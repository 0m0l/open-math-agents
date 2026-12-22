import OMAStatements.S_mo_391609

open OMA.S_mo_391609
open Set Metric MeasureTheory Filter
open scoped Topology Interval

theorem OMA.solution : type_of% @OMA.S_mo_391609.main := by
  intro d c hd hc hc₂ z hz r hr hr₁
  let A := -c / 2
  let B := -(d : ℝ) / 2
  let f : ℝ → ℝ := fun t => t ^ A * (1-t) ^ B
  let F : ℝ → ℝ := fun s => ∫ t in 0..s, f t
  let w : EuclideanSpace ℝ (Fin d) → ℝ := fun x => 1 - ‖x‖ ^ 2
  let line := fun (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) (t : ℝ) =>
    x + t • EuclideanSpace.single i (1 : ℝ)
  have hint (s : ℝ) (hs : 0 ≤ s) (hs' : s < 1) : IntervalIntegrable f volume 0 s := by
    apply (intervalIntegral.intervalIntegrable_rpow' (r := A) (by dsimp [A]; linarith)).mul_continuousOn
    rw [uIcc_of_le hs]
    intro t ht
    apply ContinuousAt.continuousWithinAt
    exact ((continuousAt_const.sub continuousAt_id).rpow_const (Or.inl (by change 1-t ≠ 0; linarith [ht.2])) : ContinuousAt (fun t : ℝ => (1-t)^B) t)
  have hfd (s : ℝ) (hs : s ∈ Ioo 0 1) :
      HasDerivAt f (f s * (A/s - B/(1-s))) s := by
    have hs₀ : s ≠ 0 := ne_of_gt hs.1
    have hs₁ : 1-s ≠ 0 := by linarith [hs.2]
    have H := (Real.hasDerivAt_rpow_const (p := A) (Or.inl hs₀)).mul
      (((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)).rpow_const (p := B) (Or.inl hs₁))
    simp only [sub_zero, zero_sub, id_eq, Pi.sub_apply] at H
    rw [Real.rpow_sub_one hs₀, Real.rpow_sub_one hs₁] at H
    convert H using 1 <;> first | rfl | (dsimp [f]; ring) | ring
  have hF (s : ℝ) (hs : s ∈ Ioo 0 1) : HasDerivAt F (f s) s := by
    exact intervalIntegral.integral_hasDerivAt_right (hint s hs.1.le hs.2)
      (by exact (by dsimp [f]; fun_prop : Measurable f).aestronglyMeasurable.stronglyMeasurableAtFilter)
      (hfd s hs).continuousAt
  have hw : ContDiff ℝ 2 w := contDiff_const.sub (contDiff_norm_sq ℝ)
  have wcap (x : EuclideanSpace ℝ (Fin d)) (hx : x ∈ ball z r) : ‖x‖ > 1-r := by
    have h := norm_sub_norm_le z x
    rw [hz, ← dist_eq_norm] at h
    have h' := Metric.mem_ball.mp hx
    rw [dist_comm] at h'
    linarith
  have wmap (x : EuclideanSpace ℝ (Fin d)) (hx : x ∈ ball 0 1 ∩ ball z r) :
      w x ∈ Ioo 0 1 := by
    have h₁ : ‖x‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hx.1
    have h₂ := wcap x hx.2
    constructor <;> dsimp [w] <;> nlinarith [norm_nonneg x, mul_pos (show 0 < ‖x‖ by linarith) (show 0 < ‖x‖ by linarith)]
  have hFcd : ContDiffOn ℝ 2 F (Ioo 0 1) := by
    rw [show (2 : WithTop ℕ∞) = 1 + 1 by rfl, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
    refine ⟨fun s hs => (hF s hs).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    refine (show ContDiffOn ℝ 1 f (Ioo 0 1) from ?_).congr (fun s hs => (hF s hs).deriv)
    intro s hs
    apply ContDiffAt.contDiffWithinAt
    exact (Real.contDiffAt_rpow_const_of_ne hs.1.ne').mul
      ((Real.contDiffAt_rpow_const_of_ne (show 1-s ≠ 0 by linarith [hs.2])).comp s (contDiffAt_const.sub contDiffAt_id))
  have hline (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) (t : ℝ) :
      w (line x i t) = w x - (2 * x i * t + t^2) := by
    dsimp [w, line]
    simp only [EuclideanSpace.real_norm_sq_eq, PiLp.add_apply, PiLp.smul_apply, EuclideanSpace.single_apply, smul_eq_mul]
    have H : ∀ j : Fin d, (x j + t * (if j = i then 1 else 0))^2 =
        (x j)^2 + if j = i then 2*x i*t+t^2 else 0 := by
      intro j
      split_ifs with h
      · subst j; ring
      · ring
    simp_rw [H, Finset.sum_add_distrib]
    simp
    ring
  have hwd (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
      HasDerivAt (fun t => w (line x i t)) (-2*x i) 0 := by
    have H := (hasDerivAt_const (0 : ℝ) (w x)).sub
      (((hasDerivAt_id (0 : ℝ)).const_mul (2*x i)).add ((hasDerivAt_id (0 : ℝ)).pow 2))
    rw [show (fun t => w (line x i t)) = (fun t : ℝ => w x - (2*x i*t+t^2)) from funext (hline x i)]
    have H' : HasDerivAt (fun t : ℝ => w x - (2*x i*t+t^2)) (0 - (2*x i*1 + (2 : ℝ)*0^(2-1)*1)) 0 := H
    convert H' using 1 <;> ring
  let h := fun x => F (w x)
  have hpd (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) (hx : w x ∈ Ioo 0 1) :
      pd h i x = f (w x) * (-2*x i) := by
    have H := (hF (w (line x i 0)) (by simpa [line] using hx)).comp 0 (hwd x i)
    simpa [pd, h, line, Function.comp_def] using H.deriv
  refine ⟨h, ?_, ?_, hFcd.comp hw.contDiffOn wmap, ?_, ?_⟩
  · let b := 1-(1-r)^2
    have hb : 0 ≤ b := by dsimp [b]; nlinarith
    have hb' : b < 1 := by dsimp [b]; nlinarith [sq_pos_of_pos (show 0 < 1-r by linarith)]
    have H := intervalIntegral.continuousOn_primitive_interval' (hint b hb hb') (left_mem_uIcc : (0 : ℝ) ∈ uIcc 0 b)
    apply H.comp hw.continuous.continuousOn
    intro x hx
    rw [uIcc_of_le hb]
    have hx₀ : ‖x‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hx.1
    have hx₁ := wcap x hx.2
    constructor <;> dsimp [w, b] <;> nlinarith [norm_nonneg x]
  · intro x hx _
    simp [h, w, hx, F]
  · intro x hx
    have hxw := wmap x hx
    let g := f (w x) * (A / w x - B / (1-w x))
    have hsec (i : Fin d) : deriv (fun t => pd h i (line x i t)) 0 =
        g * (-2*x i)^2 - 2*f (w x) := by
      have H := (hfd (w (line x i 0)) (by simpa [line] using hxw)).comp 0 (hwd x i)
      have Hi : HasDerivAt (fun t : ℝ => -2 * (x i + t)) (-2) 0 := by
        convert ((hasDerivAt_const (0 : ℝ) (x i)).add (hasDerivAt_id 0)).const_mul (-2) using 1 <;> first | rfl | ring
      have H' := H.mul Hi
      have He : (fun t => pd h i (line x i t)) =ᶠ[𝓝 0] (fun t => f (w (line x i t)) * (-2*(x i+t))) := by
        have Hn : ∀ᶠ t in 𝓝 (0 : ℝ), w (line x i t) ∈ Ioo 0 1 :=
          (hwd x i).continuousAt (isOpen_Ioo.mem_nhds (by simpa [line] using hxw))
        filter_upwards [Hn] with t ht
        rw [hpd _ _ ht]
        simp [line, PiLp.add_apply, PiLp.smul_apply, EuclideanSpace.single_apply]
      have H'' := H'.congr_of_eventuallyEq He
      convert H''.deriv using 1 <;> simp [line, g] <;> ring
    change w x * (∑ i : Fin d, deriv (fun t => pd h i (line x i t)) 0) - c * ∑ i, x i * pd h i x = 0
    simp_rw [hsec, hpd _ _ hxw]
    have HS : (∑ i : Fin d, (g * (-2*x i)^2 - 2*f (w x))) =
        4*g*‖x‖^2 - (d : ℝ)*2*f (w x) := by
      rw [Finset.sum_sub_distrib, EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have HH : (∑ i : Fin d, g * (-2*x i)^2) = ∑ i : Fin d, 4*g*(x i)^2 := by
        apply Finset.sum_congr rfl
        intro i _
        ring
      rw [HH]
      ring
    have HT : ∑ i : Fin d, x i * (f (w x) * (-2*x i)) = -2*f (w x)*‖x‖^2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [HS, HT]
    have h₀ : w x ≠ 0 := hxw.1.ne'
    have h₁ : 1-w x ≠ 0 := by linarith [hxw.2]
    change w x * (4*g*‖x‖^2 - (d : ℝ)*2*f (w x)) - c*(-2*f (w x)*‖x‖^2) = 0
    have he : ‖x‖^2 = 1-w x := by dsimp [w]; ring
    rw [he]
    dsimp [g, A, B]
    field_simp
    ring
  · intro x hx
    have hxw := wmap x hx
    have H := intervalIntegral.integral_mono_on_of_le_Ioo (μ := volume) hxw.1.le
      (continuous_const.intervalIntegrable 0 (w x) : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume 0 (w x))
      (hint _ hxw.1.le hxw.2) (fun t ht => by
        dsimp [f]
        apply one_le_mul_of_one_le_of_one_le
        · exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht.1 (by linarith [ht.2, hxw.2]) (by dsimp [A]; linarith)
        · exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos (by linarith [ht.2, hxw.2]) (by linarith [ht.1]) (by dsimp [B]; have hdn : 0 ≤ (d : ℝ) := Nat.cast_nonneg d; linarith))
    simp at H
    exact hxw.1.trans_le H
