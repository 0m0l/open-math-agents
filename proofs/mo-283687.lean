import OMAStatements.S_mo_283687

open OMA.S_mo_283687 Filter Set MeasureTheory InnerProductSpace ComplexConjugate Real
open scoped Topology ENNReal

private theorem fs_cont : Continuous fs := by
  unfold fs
  exact (continuous_const.add (continuous_norm.pow 2)).log (fun z ↦ by
    change 1 + ‖z‖ ^ 2 ≠ 0
    positivity)

private theorem fs_nonneg (z : ℂ) : 0 ≤ fs z := by
  apply Real.log_nonneg
  nlinarith [sq_nonneg ‖z‖]

private theorem fs_transition (z : ℂ) (hz : z ≠ 0) :
    fs z = fs z⁻¹ + Real.log (‖z‖ ^ 2) := by
  have h : 0 < ‖z‖ := norm_pos_iff.mpr hz
  unfold fs
  rw [norm_inv, ← Real.log_mul (by positivity : 1 + (‖z‖⁻¹) ^ 2 ≠ 0)
    (by positivity : ‖z‖ ^ 2 ≠ 0)]
  congr 1
  field_simp
  ring

private theorem fs_submean : ContinuousSubharmonic fs := by
  refine ⟨fs_cont, fun c ↦ ?_⟩
  let g : ℂ → ℂ := fun z ↦ 1 + conj c * z
  have hga (z : ℂ) : AnalyticAt ℂ g z := by
    dsimp [g]
    fun_prop
  have hgc : g c = ((1 + ‖c‖ ^ 2 : ℝ) : ℂ) := by
    unfold g
    rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
    push_cast
    ring
  have hgcn : g c ≠ 0 := by
    rw [hgc]
    exact_mod_cast (by positivity : 1 + ‖c‖ ^ 2 ≠ 0)
  have hne : ∀ᶠ z in 𝓝 c, g z ≠ 0 :=
    (hga c).continuousAt.eventually_ne hgcn
  obtain ⟨δ, hδ, hδg⟩ := Metric.mem_nhds_iff.mp hne
  refine ⟨δ, hδ, fun r hr hrd ↦ ?_⟩
  have hgn (z : ℂ) (hz : z ∈ Metric.closedBall c |r|) : g z ≠ 0 :=
    hδg (Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hz).trans_lt (by rwa [abs_of_pos hr])))
  let l : ℂ → ℝ := fun z ↦ Real.log ‖g z‖
  have hl : HarmonicOnNhd l (Metric.closedBall c |r|) :=
    fun z hz ↦ (hga z).harmonicAt_log_norm (hgn z hz)
  have h2 : HarmonicOnNhd (fun z ↦ (2 : ℝ) • l z) (Metric.closedBall c |r|) :=
    fun z hz ↦ (hl z hz).const_smul
  have hsup : HarmonicOnNhd (fun z ↦ 2 * l z - fs c) (Metric.closedBall c |r|) :=
    fun z hz ↦ (h2 z hz).sub (by
      have h : AnalyticAt ℂ (fun _ : ℂ ↦ (fs c : ℂ)) z := by fun_prop
      simpa only [Complex.ofReal_re] using h.harmonicAt_re)
  have hn : ‖g c‖ = 1 + ‖c‖ ^ 2 := by
    rw [hgc, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have hcenter : 2 * l c - fs c = fs c := by simp [l, hn, fs]; ring
  rw [← hcenter, ← hsup.circleAverage_eq]
  apply circleAverage_mono
  · exact (hsup.continuousOn.mono Metric.sphere_subset_closedBall).circleIntegrable'
  · exact fs_cont.continuousOn.circleIntegrable'
  intro z hz
  have hnz : 0 < ‖g z‖ := norm_pos_iff.mpr (hgn z (Metric.sphere_subset_closedBall hz))
  have hs : ‖g z‖ ^ 2 ≤ (1 + ‖c‖ ^ 2) * (1 + ‖z‖ ^ 2) := by
    simp only [← Complex.normSq_eq_norm_sq]
    simp [g, Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
    nlinarith [sq_nonneg (c.re - z.re), sq_nonneg (c.im - z.im)]
  have hlog := Real.strictMonoOn_log.monotoneOn
    (show ‖g z‖ ^ 2 ∈ Ioi 0 from pow_pos hnz _)
    (show (1 + ‖c‖ ^ 2) * (1 + ‖z‖ ^ 2) ∈ Ioi 0 from
      Set.mem_Ioi.mpr (by positivity)) hs
  rw [Real.log_pow, Real.log_mul (by positivity) (by positivity)] at hlog
  norm_num at hlog
  dsimp [fs, l]
  linarith

private theorem fs_not_pluriharmonic : ¬ PluriharmonicAt fs 0 := by
  rintro ⟨g, hg, heq⟩
  have hh : HarmonicAt fs 0 := (harmonicAt_congr_nhds heq).mpr hg.harmonicAt_re
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hh.eventually
  let r := δ / 2
  have hr : 0 < r := by dsimp [r]; positivity
  have H : HarmonicOnNhd fs (Metric.closedBall (0 : ℂ) |r|) := by
    intro z hz
    apply hball
    have h := Metric.mem_closedBall.mp hz
    rw [abs_of_pos hr] at h
    exact Metric.mem_ball.mpr (h.trans_lt (by dsimp [r]; linarith))
  have hav : circleAverage fs 0 r = Real.log (1 + r ^ 2) :=
    circleAverage_const_on_circle (fun z hz ↦ by
      have h := Metric.mem_sphere.mp hz
      simp only [dist_zero_right, abs_of_pos hr] at h
      simp [fs, h])
  rw [H.circleAverage_eq] at hav
  have hpos : 0 < Real.log (1 + r ^ 2) := Real.log_pos (by nlinarith [sq_pos_of_pos hr])
  simp [fs] at hav
  linarith

private theorem bounded_disk (a : ℂ → EReal) (ha : UpperSemicontinuous a)
    (haf : ∀ z, a z ≠ ⊤) : ∃ C : ℝ, ∀ z, ‖z‖ ≤ 1 → a z ≤ (C : EReal) := by
  let s := Metric.closedBall (0 : ℂ) 1
  have hs : IsCompact s := isCompact_closedBall _ _
  have hne : s.Nonempty := ⟨0, by simp [s]⟩
  obtain ⟨z, hz, hm⟩ := (ha.upperSemicontinuousOn s).exists_isMaxOn hne hs
  refine ⟨(a z).toReal, fun w hw ↦ ?_⟩
  exact (hm (by simpa [s] using hw)).trans (EReal.le_coe_toReal (haf z))

private theorem fs_minimal : MinimalOOneWeights fs fs := by
  intro a b ha hb haf hbf hab
  obtain ⟨A, hA⟩ := bounded_disk a ha haf
  obtain ⟨B, hB⟩ := bounded_disk b hb hbf
  let C := max A B
  have idisk (z : ℂ) (h : ‖z‖ ≤ 1) : a z ≤ ((fs z + C : ℝ) : EReal) :=
    (hA z h).trans (by exact_mod_cast (show A ≤ fs z + C by
      have := fs_nonneg z
      have : A ≤ C := le_max_left A B
      linarith))
  have jdisk (z : ℂ) (h : ‖z‖ ≤ 1) : b z ≤ ((fs z + C : ℝ) : EReal) :=
    (hB z h).trans (by exact_mod_cast (show B ≤ fs z + C by
      have := fs_nonneg z
      have : B ≤ C := le_max_right A B
      linarith))
  have invdisk (z : ℂ) (h : ¬ ‖z‖ ≤ 1) : ‖z⁻¹‖ ≤ 1 := by
    rw [norm_inv, inv_le_one_iff₀]
    exact Or.inr (lt_of_not_ge h).le
  refine ⟨C, fun z ↦ ?_, fun w ↦ ?_⟩
  · by_cases hz : ‖z‖ ≤ 1
    · exact idisk z hz
    have hn : z ≠ 0 := by intro h; simp [h] at hz
    rw [hab z hn, fs_transition z hn, add_right_comm, EReal.coe_add]
    exact add_le_add_left (jdisk z⁻¹ (invdisk z hz)) _
  · by_cases hw : ‖w‖ ≤ 1
    · exact jdisk w hw
    have hn : w ≠ 0 := by intro h; simp [h] at hw
    have he := hab w⁻¹ (inv_ne_zero hn)
    rw [inv_inv] at he
    have h := idisk w⁻¹ (invdisk w hw)
    rw [he, fs_transition w⁻¹ (inv_ne_zero hn), inv_inv, add_right_comm, EReal.coe_add] at h
    exact (EReal.addLECancellable_coe _).add_le_add_iff_right.mp h

private theorem multiplierWeight_add (t : EReal) (s : ℝ) :
    multiplierWeight (t + (s : EReal)) =
      ENNReal.ofReal (Real.exp (-2 * s)) * multiplierWeight t := by
  induction t using EReal.rec with
  | bot =>
      have h : ENNReal.ofReal (Real.exp (-(2 * s))) ≠ 0 := by
        simp [not_le.mpr (Real.exp_pos _)]
      simp [multiplierWeight, ENNReal.mul_top, h]
  | top =>
      simp [multiplierWeight]
  | coe t =>
      simp only [← EReal.coe_add, multiplierWeight, EReal.coe_ne_bot, EReal.coe_ne_top,
        if_false, EReal.toReal_coe]
      rw [show -2 * (t + s) = -2 * s + -2 * t by ring, Real.exp_add,
        ENNReal.ofReal_mul (Real.exp_nonneg _)]

private theorem perturb {n : ℕ} (x : Fin n → ℂ) (φ : (Fin n → ℂ) → EReal)
    (ψ : (Fin n → ℂ) → ℝ) (hψ : PluriharmonicAt ψ x) :
    MultiplierGerms (fun y ↦ φ y + (ψ y : EReal)) x = MultiplierGerms φ x := by
  obtain ⟨g, hg, he⟩ := hψ
  have hc : ContinuousAt ψ x := (Complex.continuous_re.continuousAt.comp hg.continuousAt).congr he.symm
  have hcb : ∀ᶠ y in 𝓝 x, ψ y ∈ Ioo (ψ x - 1) (ψ x + 1) :=
    hc (Ioo_mem_nhds (by linarith) (by linarith))
  obtain ⟨δ, hδ, hb⟩ := Metric.mem_nhds_iff.mp hcb
  let K : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-2 * (ψ x - 1)))
  let L : ℝ≥0∞ := ENNReal.ofReal (Real.exp (2 * (ψ x + 1)))
  have hK : K ≠ ∞ := ENNReal.ofReal_ne_top
  have hL : L ≠ ∞ := ENNReal.ofReal_ne_top
  ext f
  change (AnalyticAt ℂ f x ∧ _) ↔ (AnalyticAt ℂ f x ∧ _)
  apply and_congr_right
  intro _
  let a : (Fin n → ℂ) → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (‖f y‖ ^ 2) * multiplierWeight (φ y)
  let b : (Fin n → ℂ) → ℝ≥0∞ := fun y ↦
    ENNReal.ofReal (‖f y‖ ^ 2) * multiplierWeight (φ y + (ψ y : EReal))
  have hab (y) : b y = ENNReal.ofReal (Real.exp (-2 * ψ y)) * a y := by
    simp only [a, b, multiplierWeight_add]
    ac_rfl
  have hba (y) : a y = ENNReal.ofReal (Real.exp (2 * ψ y)) * b y := by
    rw [hab, ← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
    rw [show 2 * ψ y + -2 * ψ y = 0 by ring]
    simp
  have imply (u v : (Fin n → ℂ) → ℝ≥0∞) (M : ℝ≥0∞) (hM : M ≠ ∞)
      (h : ∀ y ∈ Metric.ball x δ, u y ≤ M * v y)
      (hv : ∃ r : ℝ, 0 < r ∧ (∫⁻ y in Metric.ball x r, v y) < ∞) :
      ∃ r : ℝ, 0 < r ∧ (∫⁻ y in Metric.ball x r, u y) < ∞ := by
    obtain ⟨r, hr, hvr⟩ := hv
    refine ⟨min r δ, lt_min hr hδ, ?_⟩
    have hrsub := Metric.ball_subset_ball (x := x) (min_le_left r δ)
    have hδsub := Metric.ball_subset_ball (x := x) (min_le_right r δ)
    calc
      (∫⁻ y in Metric.ball x (min r δ), u y)
          ≤ ∫⁻ y in Metric.ball x (min r δ), M * v y :=
        setLIntegral_mono' measurableSet_ball (fun y hy ↦ h y (hδsub hy))
      _ = M * (∫⁻ y in Metric.ball x (min r δ), v y) := lintegral_const_mul' M _ hM
      _ < ∞ := ENNReal.mul_lt_top hM.lt_top
        ((lintegral_mono' (Measure.restrict_mono hrsub le_rfl) le_rfl).trans_lt hvr)
  exact ⟨imply a b L hL (fun y hy ↦ by
      rw [hba]
      gcongr
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by linarith [(hb hy).2]))),
    imply b a K hK (fun y hy ↦ by
      rw [hab]
      gcongr
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by linarith [(hb hy).1])))⟩

theorem OMA.solution : type_of% @OMA.S_mo_283687.main := by
  refine ⟨⟨?_, ?_, fs_submean, fs_minimal, fs_not_pluriharmonic⟩, fun _ ↦ perturb⟩
  · refine ⟨1, Polynomial.X, Polynomial.X, 1, ?_, ?_, ?_, ?_⟩
    · intro z hz
      simp [hz]
    · intro z _
      simp
    · simp
    · simp
  · intro z hz
    simpa only [EReal.coe_add] using congrArg (fun x : ℝ ↦ (x : EReal)) (fs_transition z hz)
