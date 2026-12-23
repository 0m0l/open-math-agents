import OMAReductions.R_mo_109443_R1
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-!
# Complex heat kernel and its local Abel boundary

Source: https://mathoverflow.net/questions/109443.
Statement by @samuelmichelich; reduction by @bigdegenenergy.
This establishes the quadratic Fourier evaluation and its compactly
supported Abel limit. We apply Mathlib's Euclidean complex Gaussian
integral, normalize the principal power in the right half-plane, and
continue the integral against a compactly supported test function along
the horizontal line through the nonzero imaginary boundary parameter.
-/

open Filter MeasureTheory Set
open scoped Topology SchwartzMap InnerProductSpace
open OMA.S_mo_109443

private noncomputable def heat (n : ℕ) (z : ℂ) (r : ℝ) : ℂ :=
  (1 / (2 ^ n * Real.pi ^ ((n : ℝ) / 2)) : ℝ) *
    z ^ (-((n : ℝ) / 2 : ℝ) : ℂ) * Complex.exp (-(r : ℂ) ^ 2 / (4 * z))

private theorem scale_pi (n : ℕ) (z : ℂ) (hz : 0 < z.re) :
    (Real.pi / z : ℂ) ^ ((n : ℂ)/2) =
      (Real.pi ^ ((n : ℝ)/2) : ℝ) * z ^ (-((n : ℝ)/2 : ℝ) : ℂ) := by
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  have hs : z ∈ Complex.slitPlane := Or.inl hz
  obtain ⟨ha,hz0⟩ := Complex.mem_slitPlane_iff_arg.mp hs
  rw [Complex.ofReal_cpow Real.pi_pos.le, div_eq_mul_inv (↑Real.pi : ℂ) z]
  push_cast
  rw [Complex.cpow_def_of_ne_zero (mul_ne_zero hπ (inv_ne_zero hz0)),
    Complex.log_ofReal_mul Real.pi_pos (inv_ne_zero hz0), Complex.log_inv _ ha,
    Complex.cpow_def_of_ne_zero hπ, Complex.cpow_def_of_ne_zero hz0, ← Complex.exp_add]
  congr 1
  rw [← Complex.ofReal_log Real.pi_pos.le]
  ring

private theorem gauss (n : ℕ) (z : ℂ) (hz : 0 < z.re) (x : Space n) :
    heat n z ‖x‖ = (1 / (2 * Real.pi) ^ n : ℝ) *
      ∫ ξ : Space n, inversePhase x ξ * dampedMultiplier 2 z ξ := by
  have he : (∫ ξ : Space n, inversePhase x ξ * dampedMultiplier 2 z ξ) =
      (Real.pi / z : ℂ) ^ ((n : ℂ)/2) * Complex.exp (-(‖x‖ : ℂ)^2 / (4*z)) := by
    calc
      _ = ∫ ξ : Space n, Complex.exp (-z * (‖ξ‖ : ℂ) ^ 2 +
          Complex.I * (⟪x,ξ⟫_ℝ : ℂ)) := by
        apply integral_congr_ae
        filter_upwards [] with ξ
        simp only [inversePhase,dampedMultiplier,Real.rpow_two,Complex.ofReal_pow,← Complex.exp_add]
        rw [add_comm]
      _ = _ := by
        simpa only [Fintype.card_fin, Complex.I_sq, neg_one_mul] using
          GaussianFourier.integral_cexp_neg_mul_sq_norm_add_of_euclideanSpace hz Complex.I x
  rw [he, scale_pi n z hz]
  have hsq : Real.pi ^ n = (Real.pi ^ ((n : ℝ)/2))^2 := by
    rw [pow_two, ← Real.rpow_add Real.pi_pos, add_halves, Real.rpow_natCast]
  have ha : (1 / (2*Real.pi)^n : ℝ) * Real.pi^((n:ℝ)/2) =
      1 / (2^n * Real.pi^((n:ℝ)/2)) := by
    rw [mul_pow, hsq]
    have hp : 0 < Real.pi ^ ((n : ℝ) / 2) := by positivity
    field_simp
  unfold heat
  rw [← ha, Complex.ofReal_mul]
  ring

private theorem boundary (n : ℕ) (t : ℝ) (ht : t ≠ 0)
    (φ : 𝓢(Space n, ℂ)) (hφ : HasCompactSupport φ) :
    Tendsto (fun ε : ℝ => ∫ x : Space n, heat n ((ε : ℂ) - Complex.I * (t : ℂ)) ‖x‖ * φ x)
      (𝓝[Ioi 0] 0) (𝓝 (∫ x : Space n, heat n (-Complex.I * (t : ℂ)) ‖x‖ * φ x)) := by
  let F := fun (p : ℝ) (x : Space n) => heat n ((p : ℂ) - Complex.I * (t : ℂ)) ‖x‖ * φ x
  have hs (p : ℝ) : (p : ℂ) - Complex.I * (t : ℂ) ∈ Complex.slitPlane := by
    apply Or.inr
    simpa using ht
  have hcont : Continuous (Function.uncurry F) := by
    apply continuous_iff_continuousAt.mpr
    intro q
    have hz : ContinuousAt (fun w : ℝ × Space n => (w.1 : ℂ) - Complex.I*(t:ℂ)) q := by fun_prop
    have hz0 := (Complex.mem_slitPlane_iff_arg.mp (hs q.1)).2
    have hp : ContinuousAt (fun w : ℝ × Space n =>
        ((w.1 : ℂ) - Complex.I*(t:ℂ)) ^ (-((n:ℝ)/2 : ℝ) : ℂ)) q :=
      hz.cpow continuousAt_const (hs q.1)
    change ContinuousAt (fun w : ℝ × Space n =>
      (1 / (2^n * Real.pi^((n:ℝ)/2)) : ℝ) *
      ((w.1 : ℂ)-Complex.I*(t:ℂ))^(-((n:ℝ)/2 : ℝ) : ℂ) *
      Complex.exp (-(‖w.2‖:ℂ)^2/(4*((w.1:ℂ)-Complex.I*(t:ℂ)))) * φ w.2) q
    apply ContinuousAt.mul _ (φ.continuous.continuousAt.comp continuous_snd.continuousAt)
    apply ContinuousAt.mul (continuousAt_const.mul hp)
    apply Complex.continuous_exp.continuousAt.comp
    exact (by fun_prop : ContinuousAt (fun w : ℝ × Space n => -(‖w.2‖:ℂ)^2) q).div
      (continuousAt_const.mul hz) (mul_ne_zero (by norm_num) hz0)
  have hi : ContinuousOn (fun p => ∫ x, F p x) univ :=
    continuousOn_integral_of_compact_support hφ hcont.continuousOn
      (fun p x _ hx => by simp [F, image_eq_zero_of_notMem_tsupport hx])
  simpa [ContinuousWithinAt, F, neg_mul] using
    (continuousOn_univ.mp hi).continuousAt.continuousWithinAt
      (s := Ioi 0) (x := (0:ℝ))

theorem OMA.solution : OMA.R_mo_109443_R1.H2 := by
  intro n _
  exact ⟨gauss n, boundary n⟩
