import OMAStatements.S_arxiv_2311_14201

open OMA.S_arxiv_2311_14201
open MeasureTheory Set Filter

namespace OMA.P_arxiv_2311_14201

noncomputable def d (x : ℝ) := 1 - Real.cos (2 * Real.pi * x) / 2
noncomputable def g (x : ℝ) := (d x)⁻¹
noncomputable def h (x : ℝ) := x - Real.sin (2 * Real.pi * x) / (4 * Real.pi)

lemma d_pos (x : ℝ) : 0 < d x := by
  unfold d
  linarith [Real.cos_le_one (2 * Real.pi * x)]

lemma hd (x : ℝ) : HasDerivAt d (Real.pi * Real.sin (2 * Real.pi * x)) x := by
  have H := ((hasDerivAt_id x).const_mul (2 * Real.pi)).cos
  convert (hasDerivAt_const x (1 : ℝ)).sub (H.div_const 2) using 1 <;> (try rfl) <;> simp [d, id] <;> ring

lemma hh (x : ℝ) : HasDerivAt h (d x) x := by
  have H := ((hasDerivAt_id x).const_mul (2 * Real.pi)).sin
  convert (hasDerivAt_id x).sub (H.div_const (4 * Real.pi)) using 1 <;> (try rfl) <;> simp [d, h, id] <;> field_simp [Real.pi_ne_zero] <;> ring

lemma hg (x : ℝ) : HasDerivAt g (-(Real.pi * Real.sin (2 * Real.pi * x)) / d x ^ 2) x := by
  convert (hd x).inv (d_pos x).ne' using 1 <;> (try rfl) <;> simp [g, div_eq_mul_inv]

lemma g_smooth : ContDiff ℝ ⊤ g := by
  unfold g d
  apply ContDiff.inv (by fun_prop)
  intro x
  exact (d_pos x).ne'

lemma g_bound (x : ℝ) : ‖g x‖ ≤ 2 := by
  rw [g, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (d_pos x)), inv_eq_one_div]
  apply (div_le_iff₀ (d_pos x)).2
  unfold d
  linarith [Real.cos_le_one (2 * Real.pi * x)]

lemma g_lip : LipschitzWith 16 g := by
  apply lipschitzWith_of_nnnorm_deriv_le (fun x => (hg x).differentiableAt)
  intro x
  change ‖deriv g x‖ ≤ (16 : ℝ)
  rw [(hg x).deriv, Real.norm_eq_abs, abs_div, abs_neg, abs_mul, abs_of_pos Real.pi_pos,
    abs_pow, abs_of_pos (d_pos x)]
  apply (div_le_iff₀ (pow_pos (d_pos x) 2)).2
  have H : 1 / 2 ≤ d x := by unfold d; linarith [Real.cos_le_one (2 * Real.pi * x)]
  have J : |Real.sin (2 * Real.pi * x)| ≤ 1 := Real.abs_sin_le_one _
  nlinarith [mul_le_mul_of_nonneg_left J Real.pi_pos.le, Real.pi_lt_four,
    sq_nonneg (d x - 1 / 2)]

lemma h_surj : Function.Surjective h := by
  intro t
  have hc : Continuous h := continuous_iff_continuousAt.mpr fun x => (hh x).continuousAt
  have H (x : ℝ) : |Real.sin (2 * Real.pi * x) / (4 * Real.pi)| ≤ 1 := by
    rw [abs_div, abs_of_pos (by positivity : 0 < 4 * Real.pi)]
    apply (div_le_iff₀ (by positivity)).2
    linarith [Real.abs_sin_le_one (2 * Real.pi * x), Real.pi_gt_three]
  have ht : t ∈ Icc (h (t - 1)) (h (t + 1)) := by
    have A := abs_le.mp (H (t - 1))
    have B := abs_le.mp (H (t + 1))
    unfold h
    constructor <;> linarith
  obtain ⟨x, _, hx⟩ := intermediate_value_Icc (show t - 1 ≤ t + 1 by linarith) hc.continuousOn ht
  exact ⟨x, hx⟩

noncomputable def iso : ℝ ≃o ℝ :=
  OrderIso.ofSurjective (OrderEmbedding.ofStrictMono h (strictMono_of_hasDerivAt_pos hh d_pos)) h_surj

lemma iso_apply (x : ℝ) : iso x = h x := rfl

lemma inv_deriv (t : ℝ) : HasDerivAt iso.symm (g (iso.symm t)) t := by
  apply HasDerivAt.of_local_left_inverse iso.symm.continuous.continuousAt (hh (iso.symm t))
    (d_pos _).ne'
  exact Eventually.of_forall fun y => by rw [← iso_apply, iso.apply_symm_apply]

lemma inv_zero : iso.symm 0 = 0 := by
  apply iso.injective
  rw [iso.apply_symm_apply, iso_apply]
  simp [h]

lemma inv_one : iso.symm 1 = 1 := by
  apply iso.injective
  rw [iso.apply_symm_apply, iso_apply]
  simp [h, Real.sin_two_pi]

noncomputable def e : State := WithLp.toLp 2 (1, 0)
noncomputable def s : State := WithLp.toLp 2 (0, 1)
noncomputable def f : Drift := fun v => g v.fst • e

lemma e_norm : ‖e‖ = 1 := by simp [e]
lemma g_zero : g 0 = 2 := by norm_num [g, d]
lemma g_two : g 2 = 2 := by
  have H : 2 * Real.pi * 2 = 2 * (2 * Real.pi) := by ring
  have J := Real.cos_nat_mul_two_pi 2
  norm_num at J
  norm_num [g, d, H, J]

lemma f_lip : LipschitzWith 16 f := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [f, dist_eq_norm, ← sub_smul, norm_smul, e_norm, mul_one]
  have H := g_lip.dist_le_mul x.fst y.fst
  rw [dist_eq_norm, dist_eq_norm] at H
  refine H.trans ?_
  exact mul_le_mul_of_nonneg_left (WithLp.norm_fst_le (p := 2) ℝ (x - y)) (by positivity)

end OMA.P_arxiv_2311_14201

open OMA.P_arxiv_2311_14201

theorem OMA.solution : type_of% @OMA.S_arxiv_2311_14201.main := by
  refine ⟨f, s, ?_, ⟨16, ?_⟩, ?_, ?_, ?_, ?_⟩
  · exact (g_smooth.comp (WithLp.fstL 2 ℝ ℝ ℝ).contDiff).smul contDiff_const
  · intro v
    exact ⟨by rw [f, norm_smul, e_norm, mul_one]; linarith [g_bound v.fst],
      by exact norm_fderiv_le_of_lipschitz ℝ f_lip⟩
  · intro H
    have := congrArg WithLp.snd H
    norm_num [s] at this
  · refine ⟨0, (1 / 2 : ℝ) • e, ?_⟩
    intro H
    have J := congrArg WithLp.fst H
    have K : 2 * Real.pi * (1 / 2) = Real.pi := by ring
    norm_num [f, e, g, d, K, Real.cos_pi] at J
  · intro W a ts
    induction ts generalizing a with
    | nil => simp [constantSums, endpoint, delta]
    | cons b ts ih =>
      rw [constantSums, ih, ← add_smul]
      congr 1
      simp [endpoint, delta]
  · intro W hW
    let y : ℝ → State := fun t => iso.symm t • e + delta W 0 t • s
    have hy : Continuous y := iso.symm.continuous.smul continuous_const |>.add
      (hW.sub continuous_const |>.smul continuous_const)
    have hyf (t : ℝ) : f (y t) = g (iso.symm t) • e := by simp [f, y, e, s]
    refine ⟨y, hy, ?_, ?_⟩
    · intro t ht
      simp_rw [hyf]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x _ => (inv_deriv x).smul_const e)
        (((g_smooth.continuous.comp iso.symm.continuous).smul continuous_const).intervalIntegrable _ _)]
      simp [y, inv_zero]
    · intro C hC
      have hE : euler f s W 0 1 0 = (2 : ℝ) • e + delta W 0 1 • s := by
        simp [euler, sample, f, g_zero]
      have hF : f (euler f s W 0 1 0) = f 0 := by
        rw [hE]
        simp [f, e, s, g_zero, g_two]
      have hH : heun f s W 0 1 0 = euler f s W 0 1 0 := by
        unfold heun
        have H : sample f s W 0 1 (euler f s W 0 1 0) = sample f s W 0 1 0 := by
          unfold sample
          rw [hF]
        rw [H, euler, ← two_smul ℝ, smul_smul]
        norm_num
      have ha : accepts f s W C 0 1 0 := by
        simp [accepts, hH, hC.le]
      refine ⟨hH ▸ Run.accept (by norm_num) ha, ?_⟩
      intro ts z hr
      cases hr with
      | accept _ _ =>
        rw [hH, hE]
        constructor
        · norm_num [mesh]
        · have H : (2 : ℝ) • e + delta W 0 1 • s - y 1 = e := by
            simp only [y, inv_one, one_smul]
            module
          rw [H, e_norm]
      | split _ hn _ _ => exact (hn ha).elim
