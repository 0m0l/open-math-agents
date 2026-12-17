import OMAStatements.S_mo_407866
import Mathlib

open scoped ContDiff

namespace OMA.S_mo_407866

private lemma periodic_deriv {f : ℝ → ℝ} (hf : Function.Periodic f period) :
    Function.Periodic (deriv f) period := by
  intro x
  have h1 : (fun t => f (t + period)) = f := funext hf
  have h2 : deriv (fun t => f (t + period)) x = deriv f (x + period) := by
    rw [deriv_comp_add_const]
  rw [h1] at h2
  exact h2.symm

private lemma ibp_periodic {u v : ℝ → ℝ}
    (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v)
    (hup : Function.Periodic u period) (hvp : Function.Periodic v period) :
    ∫ x in (0 : ℝ)..period, deriv u x * v x = - ∫ x in (0 : ℝ)..period, u x * deriv v x := by
  have hu' : ∀ x ∈ Set.uIcc 0 period, HasDerivAt u (deriv u x) x :=
    fun x _ => (hu.differentiable (by simp)).differentiableAt.hasDerivAt
  have hv' : ∀ x ∈ Set.uIcc 0 period, HasDerivAt v (deriv v x) x :=
    fun x _ => (hv.differentiable (by simp)).differentiableAt.hasDerivAt
  have hcu' : IntervalIntegrable (deriv u) MeasureTheory.volume 0 period :=
    (hu.continuous_deriv (by simp)).intervalIntegrable _ _
  have hcv' : IntervalIntegrable (deriv v) MeasureTheory.volume 0 period :=
    (hv.continuous_deriv (by simp)).intervalIntegrable _ _
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu' hv' hcu' hcv'
  have hbdry : u period * v period - u 0 * v 0 = 0 := by
    have hu0 : u period = u 0 := by simpa using hup 0
    have hv0 : v period = v 0 := by simpa using hvp 0
    rw [hu0, hv0, sub_self]
  rw [hbdry] at hibp
  have hcomm : ∫ x in (0 : ℝ)..period, deriv u x * v x = ∫ x in (0 : ℝ)..period, v x * deriv u x := by
    apply intervalIntegral.integral_congr
    intro x _
    ring
  linarith

private lemma solution_aux :
    (∀ f g, sectionOnCircle f → sectionOnCircle g → pairing (P f) g = pairing f (P g)) ∧
    ¬ (∃ k : ℝ, 0 < k ∧ ∀ f, sectionOnCircle f →
      0 ≤ pairing (fun x => P f x + k * f x) f) := by
  constructor
  · intro f g ⟨hf_sm, hf_per⟩ ⟨hg_sm, hg_per⟩
    have hf'_sm : ContDiff ℝ ∞ (deriv f) := (contDiff_infty_iff_deriv.mp hf_sm).2
    have hg'_sm : ContDiff ℝ ∞ (deriv g) := (contDiff_infty_iff_deriv.mp hg_sm).2
    have hf'_per : Function.Periodic (deriv f) period := periodic_deriv hf_per
    have hg'_per : Function.Periodic (deriv g) period := periodic_deriv hg_per
    have h1 := ibp_periodic hf'_sm hg_sm hf'_per hg_per
    have h2 := ibp_periodic hg'_sm hf_sm hg'_per hf_per
    have hcomm1 : ∫ x in (0 : ℝ)..period, deriv f x * deriv g x =
        ∫ x in (0 : ℝ)..period, deriv g x * deriv f x :=
      intervalIntegral.integral_congr fun x _ => mul_comm _ _
    have hcomm2 : ∫ x in (0 : ℝ)..period, f x * deriv (deriv g) x =
        ∫ x in (0 : ℝ)..period, deriv (deriv g) x * f x :=
      intervalIntegral.integral_congr fun x _ => mul_comm _ _
    unfold pairing P
    linarith
  · rintro ⟨k, hk, hall⟩
    obtain ⟨n, hn⟩ := exists_nat_gt (Real.sqrt k)
    have hn_pos : 0 < (n : ℝ) := lt_of_le_of_lt (Real.sqrt_nonneg k) hn
    have hkn : k < (n : ℝ) ^ 2 := by
      have hsq : Real.sqrt k ^ 2 < (n : ℝ) ^ 2 :=
        sq_lt_sq' (by linarith [Real.sqrt_nonneg k]) hn
      rwa [Real.sq_sqrt hk.le] at hsq
    let f : ℝ → ℝ := fun x => Real.sin ((n : ℝ) * x)
    have hf_sec : sectionOnCircle f := by
      refine ⟨?_, ?_⟩
      · exact Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)
      · intro x
        simp only [f, period, mul_add]
        rw [show (n : ℝ) * (2 * Real.pi) = (n : ℕ) * (2 * Real.pi) from rfl]
        exact Real.sin_add_nat_mul_two_pi _ n
    have hderiv1 : deriv f = fun x => (n : ℝ) * Real.cos ((n : ℝ) * x) := by
      funext x
      have h1 : HasDerivAt (fun t => (n : ℝ) * t) (n : ℝ) x := by
        simpa using (hasDerivAt_id x).const_mul (n : ℝ)
      have h2 : HasDerivAt f (Real.cos ((n : ℝ) * x) * (n : ℝ)) x :=
        (Real.hasDerivAt_sin ((n : ℝ) * x)).comp x h1
      rw [h2.deriv, mul_comm]
    have hPf : P f = fun x => -((n : ℝ) ^ 2) * f x := by
      unfold P
      rw [hderiv1]
      funext x
      have h1 : HasDerivAt (fun t => (n : ℝ) * t) (n : ℝ) x := by
        simpa using (hasDerivAt_id x).const_mul (n : ℝ)
      have h2 : HasDerivAt (fun t => (n : ℝ) * Real.cos ((n : ℝ) * t))
          ((n : ℝ) * (-Real.sin ((n : ℝ) * x) * (n : ℝ))) x :=
        ((Real.hasDerivAt_cos ((n : ℝ) * x)).comp x h1).const_mul (n : ℝ)
      rw [h2.deriv]
      dsimp only [f]
      ring
    have hnonneg := hall f hf_sec
    have hpair : pairing (fun x => P f x + k * f x) f =
        (k - (n : ℝ) ^ 2) * ∫ x in (0 : ℝ)..period, (f x) ^ 2 := by
      unfold pairing
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro x _
      rw [hPf]
      ring
    have hint_pos : 0 < ∫ x in (0 : ℝ)..period, (f x) ^ 2 := by
      have hper_pos : 0 < period := by unfold period; positivity
      have hcont : Continuous fun x => (f x) ^ 2 := by
        dsimp only [f]; fun_prop
      rw [intervalIntegral.integral_of_le hper_pos.le]
      have hpos_pt : Real.pi / (2 * (n : ℝ)) ∈ Set.Ioo 0 period := by
        constructor
        · positivity
        · unfold period
          have hn1 : (1 : ℝ) ≤ n := by
            have hn_ne : n ≠ 0 := by
              intro h0; rw [h0, Nat.cast_zero] at hn_pos; linarith
            exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn_ne
          rw [div_lt_iff₀ (by positivity)]
          nlinarith [Real.pi_pos]
      have hf_pos : 0 < (f (Real.pi / (2 * (n : ℝ)))) ^ 2 := by
        dsimp only [f]
        have heq : (n : ℝ) * (Real.pi / (2 * (n : ℝ))) = Real.pi / 2 := by
          field_simp [hn_pos.ne']
        rw [heq, Real.sin_pi_div_two]
        norm_num
      have hio : 0 < ∫ x in Set.Ioo 0 period, (f x) ^ 2 :=
        MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae
          (Filter.Eventually.of_forall fun x => sq_nonneg (f x))
          (hcont.continuousOn.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self) |>.mpr (by
            have hopen : IsOpen (Function.support (fun x => (f x) ^ 2) ∩ Set.Ioo 0 period) :=
              (hcont.isOpen_support).inter isOpen_Ioo
            exact hopen.measure_pos MeasureTheory.volume
              ⟨Real.pi / (2 * (n : ℝ)), hf_pos.ne', hpos_pt⟩)
      rwa [MeasureTheory.integral_Ioc_eq_integral_Ioo]
    rw [hpair] at hnonneg
    nlinarith

end OMA.S_mo_407866

theorem OMA.solution : type_of% @OMA.S_mo_407866.main := OMA.S_mo_407866.solution_aux
