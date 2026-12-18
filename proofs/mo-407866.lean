-- Credit: @zhibuzhibu
import OMAStatements.S_mo_407866

open scoped ContDiff
open OMA.S_mo_407866

namespace OMA.Work

theorem deriv_periodic {f : ℝ → ℝ} (h : Function.Periodic f period) :
    Function.Periodic (deriv f) period := by
  intro x
  have heq : (fun y => f (y + period)) = f := funext h
  have hd := deriv_comp_add_const f period x
  rw [heq] at hd
  exact hd.symm

theorem self_adjoint (f g : ℝ → ℝ) (hf : sectionOnCircle f)
    (hg : sectionOnCircle g) : pairing (P f) g = pairing f (P g) := by
  have cf : ContDiff ℝ ∞ (deriv f) := by
    simpa using hf.1.iterate_deriv 1
  have cg : ContDiff ℝ ∞ (deriv g) := by
    simpa using hg.1.iterate_deriv 1
  have df : Differentiable ℝ f := hf.1.differentiable (by simp)
  have dg : Differentiable ℝ g := hg.1.differentiable (by simp)
  have df' : Differentiable ℝ (deriv f) := cf.differentiable (by simp)
  have dg' : Differentiable ℝ (deriv g) := cg.differentiable (by simp)
  have h₁ := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (a := 0) (b := period)
    (fun x _ => (df' x).hasDerivAt) (fun x _ => (dg x).hasDerivAt)
    ((cf.continuous_deriv (by simp)).intervalIntegrable 0 period)
    (cg.continuous.intervalIntegrable 0 period)
  have h₂ := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (a := 0) (b := period)
    (fun x _ => (df x).hasDerivAt) (fun x _ => (dg' x).hasDerivAt)
    (cf.continuous.intervalIntegrable 0 period)
    ((cg.continuous_deriv (by simp)).intervalIntegrable 0 period)
  have ef : f period = f 0 := by simpa using hf.2 0
  have eg : g period = g 0 := by simpa using hg.2 0
  have ef' : deriv f period = deriv f 0 := by
    simpa using deriv_periodic hf.2 0
  have eg' : deriv g period = deriv g 0 := by
    simpa using deriv_periodic hg.2 0
  rw [ef', eg, sub_self] at h₁
  rw [ef, eg', sub_self] at h₂
  dsimp [pairing, P]
  linarith

theorem cos_second_deriv (a x : ℝ) :
    P (fun y => Real.cos (a * y)) x = -(a ^ 2) * Real.cos (a * x) := by
  have h₁ : deriv (fun y : ℝ => Real.cos (a * y)) =
      fun y => -Real.sin (a * y) * a := by
    funext y
    have hd : HasDerivAt (fun z : ℝ => Real.cos (a * z))
        (-Real.sin (a * y) * a) y := by
      simpa only [Function.comp_def, Pi.neg_apply, mul_one] using
        (Real.hasDerivAt_cos (a * y)).comp y ((hasDerivAt_id y).const_mul a)
    exact hd.deriv
  have h₂ : HasDerivAt (fun y : ℝ => -Real.sin (a * y) * a)
      (-(Real.cos (a * x) * a) * a) x := by
    simpa only [Function.comp_def, Pi.neg_apply, mul_one] using
      (((Real.hasDerivAt_sin (a * x)).comp x
        ((hasDerivAt_id x).const_mul a)).neg.mul_const a)
  dsimp [P]
  rw [h₁, h₂.deriv]
  ring

theorem no_shift :
    ¬ (∃ k : ℝ, 0 < k ∧ ∀ f, sectionOnCircle f →
      0 ≤ pairing (fun x => P f x + k * f x) f) := by
  rintro ⟨k, hk, hbound⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (max k 1)
  have hkn : k < (n : ℝ) := lt_of_le_of_lt (le_max_left k 1) hn
  have hn1 : (1 : ℝ) < (n : ℝ) := lt_of_le_of_lt (le_max_right k 1) hn
  have hsq : k < (n : ℝ) ^ 2 := by
    nlinarith [sq_nonneg ((n : ℝ) - 1)]
  let f : ℝ → ℝ := fun x => Real.cos ((n : ℝ) * x)
  have cf : ContDiff ℝ ∞ f :=
    Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)
  have pf : Function.Periodic f period := by
    intro x
    dsimp [f, period]
    rw [mul_add, Real.cos_add_nat_mul_two_pi]
  have hp : (0 : ℝ) < period := by
    dsimp [period]
    positivity
  have hi : 0 < ∫ x in (0 : ℝ)..period, f x * f x := by
    apply intervalIntegral.integral_pos hp (cf.continuous.mul cf.continuous).continuousOn
    · intro x hx
      exact mul_self_nonneg (f x)
    · refine ⟨0, ⟨le_rfl, hp.le⟩, ?_⟩
      simp [f]
  have he : pairing (fun x => P f x + k * f x) f =
      (k - (n : ℝ) ^ 2) * ∫ x in (0 : ℝ)..period, f x * f x := by
    unfold pairing
    calc
      (∫ x in (0 : ℝ)..period, (P f x + k * f x) * f x) =
          ∫ x in (0 : ℝ)..period, (k - (n : ℝ) ^ 2) * (f x * f x) := by
        apply intervalIntegral.integral_congr
        intro x hx
        dsimp [f]
        rw [cos_second_deriv]
        ring
      _ = _ := intervalIntegral.integral_const_mul _ _
  have hb := hbound f ⟨cf, pf⟩
  rw [he] at hb
  exact (not_lt_of_ge hb) (mul_neg_of_neg_of_pos (sub_neg.mpr hsq) hi)

end OMA.Work

theorem OMA.solution : type_of% @OMA.S_mo_407866.main := by
  exact ⟨OMA.Work.self_adjoint, OMA.Work.no_shift⟩
