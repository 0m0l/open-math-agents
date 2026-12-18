import OMAStatements.S_mo_293820
import Mathlib

namespace OMA.MO293820

open MeasureTheory Complex Filter Topology OMA.S_mo_293820

/-- The line. -/
abbrev E := EuclideanSpace ℝ (Fin 1)

/-- The unit vector of the line. -/
noncomputable def e : E := EuclideanSpace.single 0 1

theorem norm_e : ‖e‖ = 1 := by simp [e]

theorem gauss_int (c : ℝ) (hc : 0 < c) : Integrable (fun v : E => Real.exp (-c * ‖v‖ ^ 2)) := by
  have h := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := E) (b := (c : ℂ))
    (by simpa using hc) 0 0
  have h2 := h.norm
  refine h2.congr (Eventually.of_forall fun v => ?_)
  simp only [Complex.norm_exp]
  congr 1
  have : (-(c:ℂ) * (‖v‖:ℂ) ^ 2 + 0 * (inner ℝ (0:E) v : ℂ)) = ((-c * ‖v‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    ring
  rw [this, Complex.ofReal_re]

theorem KR (M r : ℝ) :
    (1 + 2 * Real.pi * r) * Real.exp (2 * Real.pi * M * r - Real.pi * r ^ 2) ≤
      Real.exp (2 * Real.pi * (M + 1) ^ 2) * Real.exp (-(Real.pi / 2) * r ^ 2) := by
  have hpi := Real.pi_pos
  have h1 : 1 + 2 * Real.pi * r ≤ Real.exp (2 * Real.pi * r) := by
    have := Real.add_one_le_exp (2 * Real.pi * r)
    linarith
  have h2 : 2 * Real.pi * r + (2 * Real.pi * M * r - Real.pi * r ^ 2) ≤
      2 * Real.pi * (M + 1) ^ 2 + -(Real.pi / 2) * r ^ 2 := by
    have := mul_nonneg hpi.le (sq_nonneg (r - 2 * (M + 1)))
    nlinarith
  calc (1 + 2 * Real.pi * r) * Real.exp (2 * Real.pi * M * r - Real.pi * r ^ 2)
      ≤ Real.exp (2 * Real.pi * r) * Real.exp (2 * Real.pi * M * r - Real.pi * r ^ 2) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ = Real.exp (2 * Real.pi * r + (2 * Real.pi * M * r - Real.pi * r ^ 2)) := by
        rw [Real.exp_add]
    _ ≤ Real.exp (2 * Real.pi * (M + 1) ^ 2 + -(Real.pi / 2) * r ^ 2) := Real.exp_le_exp.mpr h2
    _ = _ := by rw [Real.exp_add]

theorem exp_sq (x : ℝ) : Real.exp x ^ 2 = Real.exp (2 * x) := by
  rw [sq, ← Real.exp_add, two_mul]

/-- The Gaussian `exp (-π ‖t‖²)`. -/
noncomputable def f0 (t : E) : ℂ := ((Real.exp (-Real.pi * ‖t‖ ^ 2) : ℝ) : ℂ)

theorem f0_cont : Continuous f0 := by
  unfold f0
  fun_prop

theorem norm_f0 (t : E) : ‖f0 t‖ = Real.exp (-Real.pi * ‖t‖ ^ 2) := by
  unfold f0
  rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]

theorem f0_memLp : MemLp f0 2 volume := by
  rw [memLp_two_iff_integrable_sq_norm f0_cont.aestronglyMeasurable]
  refine (gauss_int (2 * Real.pi) (by positivity)).congr (Eventually.of_forall fun t => ?_)
  show Real.exp (-(2 * Real.pi) * ‖t‖ ^ 2) = ‖f0 t‖ ^ 2
  rw [norm_f0, exp_sq]
  congr 1
  ring

theorem f0_ne : ¬ (f0 =ᵐ[volume] 0) := by
  intro h
  have h0 : volume {t : E | ¬ f0 t = (0 : E → ℂ) t} = 0 := ae_iff.mp h
  have huniv : {t : E | ¬ f0 t = (0 : E → ℂ) t} = Set.univ := by
    ext t
    simp [f0]
  rw [huniv] at h0
  have hpos := Metric.measure_ball_pos (volume : Measure E) 0 one_pos
  have h1 := measure_mono_null (Set.subset_univ (Metric.ball (0:E) 1)) h0
  rw [h1] at hpos
  exact lt_irrefl _ hpos

/-- The real exponent rate `-2π ⟨s, e⟩`. -/
noncomputable def kap (s : E) : ℝ := -(2 * Real.pi * inner ℝ s e)

theorem abs_kap (s : E) : |kap s| ≤ 2 * Real.pi * ‖s‖ := by
  unfold kap
  rw [abs_neg, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2 * Real.pi)]
  have h := abs_real_inner_le_norm s e
  rw [norm_e, mul_one] at h
  exact mul_le_mul_of_nonneg_left h (by positivity)

/-- The integrand of `G`. -/
noncomputable def Fz (g : E → ℂ) (z : ℂ) (s : E) : ℂ :=
  (starRingEnd ℂ) (g s) * f0 s * Complex.exp ((kap s : ℂ) * z)

/-- The derivative in `z` of the integrand of `G`. -/
noncomputable def Fz' (g : E → ℂ) (z : ℂ) (s : E) : ℂ :=
  (starRingEnd ℂ) (g s) * f0 s * (Complex.exp ((kap s : ℂ) * z) * (kap s : ℂ))

/-- The dominating function. -/
noncomputable def bd (g : E → ℂ) (M : ℝ) (s : E) : ℝ :=
  (‖g s‖ ^ 2 + Real.exp (4 * Real.pi * (M + 1) ^ 2) * Real.exp (-Real.pi * ‖s‖ ^ 2)) / 2

theorem bd_int (g : E → ℂ) (hg : MemLp g 2 volume) (M : ℝ) : Integrable (bd g M) := by
  unfold bd
  exact (((memLp_two_iff_integrable_sq_norm hg.1).mp hg).add
    ((gauss_int Real.pi Real.pi_pos).const_mul _)).div_const 2

theorem core_bound (g : E → ℂ) (M : ℝ) (z : ℂ) (hz : ‖z‖ ≤ M) (s : E) :
    ‖g s‖ * ((1 + 2 * Real.pi * ‖s‖) *
      (Real.exp (-Real.pi * ‖s‖ ^ 2) * Real.exp (kap s * z.re))) ≤ bd g M s := by
  have hpi := Real.pi_pos
  have hs := norm_nonneg s
  have hre : |z.re| ≤ M := (Complex.abs_re_le_norm z).trans hz
  have h1 : kap s * z.re ≤ 2 * Real.pi * M * ‖s‖ := by
    have hk := abs_kap s
    calc kap s * z.re ≤ |kap s * z.re| := le_abs_self _
      _ = |kap s| * |z.re| := abs_mul _ _
      _ ≤ (2 * Real.pi * ‖s‖) * M := mul_le_mul hk hre (abs_nonneg _) (by positivity)
      _ = 2 * Real.pi * M * ‖s‖ := by ring
  have h2 : Real.exp (-Real.pi * ‖s‖ ^ 2) * Real.exp (kap s * z.re) ≤
      Real.exp (2 * Real.pi * M * ‖s‖ - Real.pi * ‖s‖ ^ 2) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    linarith
  have hB0 : 0 ≤ (1 + 2 * Real.pi * ‖s‖) *
      (Real.exp (-Real.pi * ‖s‖ ^ 2) * Real.exp (kap s * z.re)) := by positivity
  have hB1 : (1 + 2 * Real.pi * ‖s‖) *
      (Real.exp (-Real.pi * ‖s‖ ^ 2) * Real.exp (kap s * z.re)) ≤
        Real.exp (2 * Real.pi * (M + 1) ^ 2) * Real.exp (-(Real.pi / 2) * ‖s‖ ^ 2) :=
    (mul_le_mul_of_nonneg_left h2 (by positivity)).trans (KR M ‖s‖)
  have hB2 : ((1 + 2 * Real.pi * ‖s‖) *
      (Real.exp (-Real.pi * ‖s‖ ^ 2) * Real.exp (kap s * z.re))) ^ 2 ≤
        Real.exp (4 * Real.pi * (M + 1) ^ 2) * Real.exp (-Real.pi * ‖s‖ ^ 2) := by
    calc _ ≤ (Real.exp (2 * Real.pi * (M + 1) ^ 2) *
          Real.exp (-(Real.pi / 2) * ‖s‖ ^ 2)) ^ 2 := pow_le_pow_left₀ hB0 hB1 2
      _ = _ := by
          rw [mul_pow, exp_sq, exp_sq]
          congr 2 <;> ring
  unfold bd
  generalize (1 + 2 * Real.pi * ‖s‖) *
      (Real.exp (-Real.pi * ‖s‖ ^ 2) * Real.exp (kap s * z.re)) = B at hB2 ⊢
  nlinarith [sq_nonneg (‖g s‖ - B)]

theorem norm_Fz (g : E → ℂ) (z : ℂ) (s : E) :
    ‖Fz g z s‖ = ‖g s‖ * (Real.exp (-Real.pi * ‖s‖ ^ 2) * Real.exp (kap s * z.re)) := by
  unfold Fz
  rw [norm_mul, norm_mul, RCLike.norm_conj, norm_f0, Complex.norm_exp, Complex.re_ofReal_mul,
    mul_assoc]

theorem norm_Fz' (g : E → ℂ) (z : ℂ) (s : E) :
    ‖Fz' g z s‖ =
      ‖g s‖ * (Real.exp (-Real.pi * ‖s‖ ^ 2) * Real.exp (kap s * z.re)) * |kap s| := by
  unfold Fz'
  rw [norm_mul, norm_mul, norm_mul, RCLike.norm_conj, norm_f0, Complex.norm_exp,
    Complex.re_ofReal_mul, Complex.norm_real, Real.norm_eq_abs]
  ring

theorem Fz_le (g : E → ℂ) (M : ℝ) (z : ℂ) (hz : ‖z‖ ≤ M) (s : E) : ‖Fz g z s‖ ≤ bd g M s := by
  rw [norm_Fz]
  refine le_trans ?_ (core_bound g M z hz s)
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  have hX : 0 ≤ Real.exp (-Real.pi * ‖s‖ ^ 2) * Real.exp (kap s * z.re) := by positivity
  have h1 : (1:ℝ) ≤ 1 + 2 * Real.pi * ‖s‖ := le_add_of_nonneg_right (by positivity)
  exact le_mul_of_one_le_left hX h1

theorem Fz'_le (g : E → ℂ) (M : ℝ) (z : ℂ) (hz : ‖z‖ ≤ M) (s : E) :
    ‖Fz' g z s‖ ≤ bd g M s := by
  rw [norm_Fz']
  refine le_trans ?_ (core_bound g M z hz s)
  have hk := abs_kap s
  have hX : 0 ≤ Real.exp (-Real.pi * ‖s‖ ^ 2) * Real.exp (kap s * z.re) := by positivity
  calc ‖g s‖ * (Real.exp (-Real.pi * ‖s‖ ^ 2) * Real.exp (kap s * z.re)) * |kap s|
      = ‖g s‖ * (|kap s| * (Real.exp (-Real.pi * ‖s‖ ^ 2) * Real.exp (kap s * z.re))) := by
        ring
    _ ≤ ‖g s‖ * ((1 + 2 * Real.pi * ‖s‖) *
          (Real.exp (-Real.pi * ‖s‖ ^ 2) * Real.exp (kap s * z.re))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) hX) (norm_nonneg _)

theorem Fz_meas (g : E → ℂ) (hg : AEStronglyMeasurable g volume) (z : ℂ) :
    AEStronglyMeasurable (Fz g z) volume := by
  unfold Fz
  refine ((Complex.continuous_conj.comp_aestronglyMeasurable hg).mul
    f0_cont.aestronglyMeasurable).mul (Continuous.aestronglyMeasurable ?_)
  unfold kap
  fun_prop

theorem Fz'_meas (g : E → ℂ) (hg : AEStronglyMeasurable g volume) (z : ℂ) :
    AEStronglyMeasurable (Fz' g z) volume := by
  unfold Fz'
  refine ((Complex.continuous_conj.comp_aestronglyMeasurable hg).mul
    f0_cont.aestronglyMeasurable).mul (Continuous.aestronglyMeasurable ?_)
  unfold kap
  fun_prop

/-- The entire function behind the STFT of the Gaussian. -/
noncomputable def G (g : E → ℂ) (z : ℂ) : ℂ := ∫ s, Fz g z s

theorem G_diff (g : E → ℂ) (hg : MemLp g 2 volume) : Differentiable ℂ (G g) := by
  intro z0
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := (volume : Measure E))
    (F := Fz g) (F' := Fz' g) (x₀ := z0) (s := Metric.ball z0 1) (bound := bd g (‖z0‖ + 1))
    (Metric.ball_mem_nhds z0 one_pos)
    (Eventually.of_forall fun z => Fz_meas g hg.1 z)
    ((bd_int g hg _).mono' (Fz_meas g hg.1 z0)
      (Eventually.of_forall fun s => Fz_le g _ z0 (by linarith) s))
    (Fz'_meas g hg.1 z0)
    (Eventually.of_forall fun s z hz => Fz'_le g _ z (by
      have h1 : ‖z - z0‖ < 1 := by rwa [← dist_eq_norm]
      have h2 := norm_sub_norm_le z z0
      linarith) s)
    (bd_int g hg _)
    (Eventually.of_forall fun s z _ => by
      have h1 : HasDerivAt (fun y : ℂ => (kap s : ℂ) * y) (kap s : ℂ) z := by
        simpa using (hasDerivAt_id z).const_mul (kap s : ℂ)
      exact h1.cexp.const_mul _)
  exact key.2.differentiableAt

theorem pt (c : ℂ) (n σ a b : ℝ) :
    ((Real.exp (-Real.pi * (n + 2 * a * σ + a ^ 2)) : ℝ) : ℂ) * c *
        Complex.exp (((-(2 * Real.pi * (b * σ + a * b)) : ℝ) : ℂ) * Complex.I) =
      Complex.exp (((-Real.pi * a ^ 2 : ℝ) : ℂ) +
          ((-(2 * Real.pi * a * b) : ℝ) : ℂ) * Complex.I) *
        (c * ((Real.exp (-Real.pi * n) : ℝ) : ℂ) *
          Complex.exp (((-(2 * Real.pi * σ) : ℝ) : ℂ) * ((a : ℂ) + (b : ℂ) * Complex.I))) := by
  rw [Complex.ofReal_exp, Complex.ofReal_exp]
  have h : Complex.exp (((-Real.pi * (n + 2 * a * σ + a ^ 2) : ℝ) : ℂ)) *
      Complex.exp (((-(2 * Real.pi * (b * σ + a * b)) : ℝ) : ℂ) * Complex.I) =
      Complex.exp (((-Real.pi * a ^ 2 : ℝ) : ℂ) +
          ((-(2 * Real.pi * a * b) : ℝ) : ℂ) * Complex.I) *
        (Complex.exp (((-Real.pi * n : ℝ) : ℂ)) *
          Complex.exp (((-(2 * Real.pi * σ) : ℝ) : ℂ) * ((a : ℂ) + (b : ℂ) * Complex.I))) := by
    rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  linear_combination c * h

theorem stft_eq (g : E → ℂ) (a b : ℝ) :
    stft f0 g (a • e) (b • e) =
      Complex.exp (((-Real.pi * a ^ 2 : ℝ) : ℂ) +
          ((-(2 * Real.pi * a * b) : ℝ) : ℂ) * Complex.I) *
        G g ((a : ℂ) + (b : ℂ) * Complex.I) := by
  have h1 : stft f0 g (a • e) (b • e) = ∫ s, f0 (s + a • e) * (starRingEnd ℂ) (g s) *
      Complex.exp (((-(2 * Real.pi * inner ℝ (s + a • e) (b • e)) : ℝ) : ℂ) * Complex.I) := by
    unfold stft
    rw [← integral_add_right_eq_self (fun t => f0 t * (starRingEnd ℂ) (g (t - a • e)) *
      Complex.exp (((-(2 * Real.pi * inner ℝ t (b • e)) : ℝ) : ℂ) * Complex.I)) (a • e)]
    simp only [add_sub_cancel_right]
  rw [h1]
  unfold G
  rw [← integral_const_mul]
  congr 1
  funext s
  have hn : ‖s + a • e‖ ^ 2 = ‖s‖ ^ 2 + 2 * a * inner ℝ s e + a ^ 2 := by
    rw [norm_add_sq_real, inner_smul_right, norm_smul, norm_e, Real.norm_eq_abs, mul_one,
      sq_abs]
    ring
  have hi : inner ℝ (s + a • e) (b • e) = b * inner ℝ s e + a * b := by
    rw [inner_add_left, inner_smul_right, inner_smul_left, inner_smul_right,
      real_inner_self_eq_norm_sq, norm_e]
    simp
  unfold Fz f0 kap
  rw [hn, hi]
  exact pt _ _ _ a b

theorem norm_stft (g : E → ℂ) (a b : ℝ) :
    ‖stft f0 g (a • e) (b • e)‖ =
      Real.exp (-Real.pi * a ^ 2) * ‖G g ((a : ℂ) + (b : ℂ) * Complex.I)‖ := by
  have hre : (((-Real.pi * a ^ 2 : ℝ) : ℂ) +
      ((-(2 * Real.pi * a * b) : ℝ) : ℂ) * Complex.I).re = -Real.pi * a ^ 2 := by
    rw [Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero,
      add_zero]
  rw [stft_eq, norm_mul, Complex.norm_exp, hre]

/-- The entire function to which the maximum principle is applied. -/
noncomputable def Phi (g : E → ℂ) (z : ℂ) : ℂ :=
  G g z * Complex.exp (((-(Real.pi / 2) : ℝ) : ℂ) * (z * z))

theorem Phi_diff (g : E → ℂ) (hg : MemLp g 2 volume) : Differentiable ℂ (Phi g) := by
  unfold Phi
  exact (G_diff g hg).mul (by fun_prop)

theorem norm_Phi (g : E → ℂ) (z : ℂ) :
    ‖Phi g z‖ = ‖G g z‖ * Real.exp (-(Real.pi / 2) * (z.re ^ 2 - z.im ^ 2)) := by
  unfold Phi
  rw [norm_mul, Complex.norm_exp, Complex.re_ofReal_mul, Complex.mul_re]
  congr 2
  ring

theorem Phi_zero (g : E → ℂ) : Phi g 0 = ∫ t, f0 t * (starRingEnd ℂ) (g t) := by
  unfold Phi G Fz
  simp only [mul_zero, Complex.exp_zero, mul_one]
  congr 1
  funext s
  ring

end OMA.MO293820

open MeasureTheory Complex Filter Topology OMA.S_mo_293820 OMA.MO293820 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_293820.main) := by
  intro hmain
  obtain ⟨g, hg, hbound⟩ := hmain 1 f0 f0_memLp f0_ne 10 (by norm_num) (1 / 2) (by norm_num)
  simp only [Nat.cast_ofNat] at hbound
  have hI0nn : 0 ≤ ‖∫ t, f0 t * (starRingEnd ℂ) (g t)‖ := norm_nonneg _
  have hsphere : ∀ z ∈ frontier (Metric.ball (0:ℂ) 1),
      ‖Phi g z‖ ≤ Real.exp (Real.pi / 2) * (‖∫ t, f0 t * (starRingEnd ℂ) (g t)‖ / 10) := by
    intro z hz
    rw [frontier_ball 0 one_ne_zero, mem_sphere_zero_iff_norm] at hz
    have hsq : z.re ^ 2 + z.im ^ 2 = 1 := by
      have h := Complex.sq_norm z
      rw [hz, Complex.normSq_apply] at h
      nlinarith
    have hb := hbound (z.re • e) (z.im • e) (by
      rw [norm_smul, norm_smul, norm_e, Real.norm_eq_abs, Real.norm_eq_abs, mul_one, mul_one,
        sq_abs, sq_abs]
      nlinarith)
    rw [norm_stft, Complex.re_add_im z] at hb
    rw [norm_Phi]
    have hexp : Real.exp (-(Real.pi / 2) * (z.re ^ 2 - z.im ^ 2)) =
        Real.exp (Real.pi / 2) * Real.exp (-Real.pi * z.re ^ 2) := by
      rw [← Real.exp_add]
      congr 1
      have him : z.im ^ 2 = 1 - z.re ^ 2 := by linarith
      rw [him]
      ring
    rw [hexp]
    calc ‖G g z‖ * (Real.exp (Real.pi / 2) * Real.exp (-Real.pi * z.re ^ 2))
        = Real.exp (Real.pi / 2) * (Real.exp (-Real.pi * z.re ^ 2) * ‖G g z‖) := by ring
      _ ≤ Real.exp (Real.pi / 2) * (‖∫ t, f0 t * (starRingEnd ℂ) (g t)‖ / 10) :=
          mul_le_mul_of_nonneg_left hb.le (Real.exp_pos _).le
  have hmax := Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball
    (Phi_diff g hg).diffContOnCl hsphere (subset_closure (Metric.mem_ball_self one_pos))
  rw [Phi_zero] at hmax
  have hexp : Real.exp (Real.pi / 2) < 10 := by
    have h1 : Real.exp (Real.pi / 2) ≤ Real.exp 2 :=
      Real.exp_le_exp.mpr (by linarith [Real.pi_lt_d2])
    have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
      rw [← Real.exp_add]
      norm_num
    have h3 := Real.exp_one_lt_d9
    have h4 : 0 < Real.exp 1 := Real.exp_pos 1
    nlinarith
  have hI0z : ‖∫ t, f0 t * (starRingEnd ℂ) (g t)‖ = 0 := by nlinarith
  have hb := hbound e 0 (by
    rw [norm_e]
    norm_num)
  rw [hI0z] at hb
  simp only [zero_div] at hb
  exact absurd hb (not_lt.mpr (norm_nonneg _))
