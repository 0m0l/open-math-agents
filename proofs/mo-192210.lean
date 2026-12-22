import OMAStatements.S_mo_192210

namespace OMA.P_mo_192210

open OMA.S_mo_192210
open MeasureTheory Set Filter Complex Metric
open scoped Topology ContDiff

noncomputable section

private def disk : Set ℂ := ball 0 1

private def circleParam (a t : ℝ) : ℂ :=
  circleMap 0 1 (Real.pi * (t - a))

private lemma circleParam_eq_exp (a : ℝ) :
    circleParam a = fun t => exp ((↑(Real.pi * (t - a)) : ℂ) * I) := by
  funext t
  simp [circleParam, circleMap_zero]

private lemma circleParam_smooth (a : ℝ) : ContDiff ℝ ∞ (circleParam a) := by
  rw [circleParam_eq_exp]
  have hlin : ContDiff ℝ ∞ (fun t : ℝ => Real.pi * (t - a)) := by fun_prop
  have hreal : ContDiff ℝ ∞ (fun t : ℝ => (↑(Real.pi * (t - a)) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp hlin
  exact Complex.contDiff_exp.comp (hreal.mul contDiff_const)

private lemma circleParam_deriv (a t : ℝ) :
    deriv (circleParam a) t = (Real.pi : ℂ) * I * circleParam a t := by
  have hlin : HasDerivAt (fun x : ℝ => Real.pi * (x - a)) Real.pi t := by
    simpa using ((hasDerivAt_id' t).sub_const a).const_mul Real.pi
  have harg := hlin.ofReal_comp.mul_const I
  have hexp := (Complex.hasDerivAt_exp ((↑(Real.pi * (t - a)) : ℂ) * I)).hasFDerivAt
  have h := (hexp.restrictScalars ℝ).comp_hasDerivAt t harg
  simp only [circleParam_eq_exp]
  simpa [Function.comp_def, mul_comm, mul_left_comm] using h.deriv

private lemma circleParam_periodic (a : ℝ) : Function.Periodic (circleParam a) 2 := by
  intro t
  unfold circleParam
  rw [show Real.pi * (t + 2 - a) = Real.pi * (t - a) + 2 * Real.pi by ring]
  exact periodic_circleMap 0 1 _

private lemma circleParam_norm (a t : ℝ) : ‖circleParam a t‖ = 1 := by
  simp [circleParam]

private lemma circleParam_mem (a : ℝ) : IsParam disk id (circleParam a) := by
  refine ⟨circleParam_smooth a, circleParam_periodic a, ?_, ?_, ?_⟩
  · intro t ht u hu h
    have hangle : |Real.pi * (t - a) - Real.pi * (u - a)| < 2 * Real.pi := by
      have habs : |t - a - (u - a)| < 2 := by
        rw [abs_lt]
        constructor <;> linarith [ht.1, ht.2, hu.1, hu.2]
      rw [← mul_sub, abs_mul, abs_of_pos Real.pi_pos, mul_comm (2 : ℝ)]
      exact mul_lt_mul_of_pos_left habs Real.pi_pos
    have heq := eq_of_circleMap_eq (c := (0 : ℂ)) (R := (1 : ℝ)) one_ne_zero hangle h
    have hsub := mul_left_cancel₀ Real.pi_ne_zero heq
    linarith
  · have hcover : circleParam a '' Ioc (-1) 1 = range (circleParam a) := by
      simpa only [show (-1 : ℝ) + 2 = 1 by norm_num] using
        (circleParam_periodic a).image_Ioc (by norm_num) (-1)
    rw [hcover]
    change range (circleParam a) = frontier (ball 0 (1 : ℝ))
    rw [frontier_ball (0 : ℂ) one_ne_zero]
    apply Subset.antisymm
    · rintro _ ⟨t, rfl⟩
      exact circleMap_mem_sphere 0 zero_le_one _
    · intro x hx
      let w : Circle := ⟨x, hx⟩
      obtain ⟨θ, hθ⟩ := Circle.exp_surjective w
      refine ⟨θ / Real.pi + a, ?_⟩
      rw [circleParam_eq_exp]
      change exp ((↑(Real.pi * (θ / Real.pi + a - a)) : ℂ) * I) = x
      rw [add_sub_cancel_right, mul_div_cancel₀ _ Real.pi_ne_zero]
      exact congrArg (fun u : Circle => (u : ℂ)) hθ
  · intro t
    have hnorm := circleParam_norm a t
    have hne : circleParam a t ≠ 0 := by
      intro heq
      simp [heq] at hnorm
    refine ⟨?_, hnorm, ?_, ?_⟩
    · rw [circleParam_deriv]
      exact mul_ne_zero (mul_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero) I_ne_zero) hne
    · rw [circleParam_deriv]
      simp [dot, Complex.mul_re, Complex.mul_im] <;> ring
    · filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with h hh
      have hhpos : 0 < h := hh
      change circleParam a t + h • circleParam a t ∉ closure (ball (0 : ℂ) 1)
      have hsmul : (1 + h) • circleParam a t = circleParam a t + h • circleParam a t := by
        rw [add_smul, one_smul]
      rw [closure_ball (0 : ℂ) one_ne_zero, mem_closedBall, dist_zero_right, ← hsmul,
        norm_smul, circleParam_norm, mul_one, Real.norm_eq_abs,
        abs_of_pos (by linarith : 0 < 1 + h)]
      linarith

private def periodicPart (s : ℝ) : ℂ :=
  hankelKernel 1 (circleParam 0 0) (circleParam 0 s)
    (deriv (circleParam 0) 0) (deriv (circleParam 0) s)

private lemma periodicPart_periodic : Function.Periodic periodicPart 2 := by
  intro s
  simp only [periodicPart, circleParam_deriv, circleParam_periodic 0 s]

private lemma recentered (a : ℝ) :
    integrand 1 (circleParam a) (fun _ => 1) a = fun s => periodicPart s - pole s := by
  have hshift (s : ℝ) : circleParam a (a + s) = circleParam 0 s := by
    unfold circleParam
    rw [show a + s - a = s - 0 by ring]
  have hbase : circleParam a a = circleParam 0 0 := by simpa only [add_zero] using hshift 0
  funext s
  simp only [integrand, Function.comp_def, deriv_const, mul_zero, zero_add, mul_one,
    periodicPart, circleParam_deriv, hshift, hbase]

private lemma subinterval {f : ℝ → ℂ} {a b c d : ℝ}
    (hf : IntervalIntegrable f volume a b) (hac : a ≤ c) (hcd : c ≤ d) (hdb : d ≤ b) :
    IntervalIntegrable f volume c d := by
  apply hf.mono_set
  rw [uIcc_of_le (hac.trans (hcd.trans hdb)), uIcc_of_le hcd]
  exact Icc_subset_Icc hac hdb

private def poleDifference (s : ℝ) : ℝ :=
  1 / (Real.pi * s^2) - 1 / (Real.pi * (s - 2)^2)

private lemma poleDifference_pos {s : ℝ} (hs : s ∈ Icc (1 / 2 : ℝ) 1) (hlt : s < 1) :
    0 < poleDifference s := by
  have h₁ : 0 < Real.pi * s^2 := mul_pos Real.pi_pos (sq_pos_of_pos (by linarith [hs.1]))
  have h₂ : 0 < Real.pi * (s - 2)^2 :=
    mul_pos Real.pi_pos (sq_pos_of_neg (by linarith [hs.2]))
  apply sub_pos.mpr
  exact (div_lt_div_iff₀ h₂ h₁).2 (by
    simpa using mul_lt_mul_of_pos_left (show s^2 < (s - 2)^2 by nlinarith) Real.pi_pos)

private lemma poleDifference_continuous : ContinuousOn poleDifference (Icc (1 / 2 : ℝ) 1) := by
  unfold poleDifference
  apply ContinuousOn.sub
  · exact continuousOn_const.div (by fun_prop) fun s hs =>
      mul_ne_zero Real.pi_ne_zero (pow_ne_zero _ (by linarith [hs.1]))
  · exact continuousOn_const.div (by fun_prop) fun s hs =>
      mul_ne_zero Real.pi_ne_zero (pow_ne_zero _ (by linarith [hs.2]))

private lemma poleDifference_integral_ne_zero :
    (∫ s in (1 / 2 : ℝ)..1, (poleDifference s : ℂ)) ≠ 0 := by
  have hp : 0 < ∫ s in (1 / 2 : ℝ)..1, poleDifference s := by
    refine intervalIntegral.integral_pos (by norm_num) poleDifference_continuous ?_ ?_
    · intro s hs
      by_cases hs' : s = 1
      · subst s
        norm_num [poleDifference]
      · exact (poleDifference_pos ⟨hs.1.le, hs.2⟩ (lt_of_le_of_ne hs.2 hs')).le
    · refine ⟨1 / 2, by norm_num, poleDifference_pos ?_ (by norm_num)⟩
      norm_num
  rw [intervalIntegral.integral_ofReal]
  exact ofReal_ne_zero.mpr hp.ne'

/-- Translating the outer interval cancels its periodic contribution. The remaining rational
term has a strictly positive integral. -/
private lemma differentCuts (g : ℝ → ℂ) (hg : Function.Periodic g 2) (Q : ℂ) :
    ¬ (HasPV (fun s => g s - pole s) (-1) 1 Q ∧
      HasPV (fun s => g s - pole s) (-3 / 2) (1 / 2) Q) := by
  rintro ⟨⟨hi₀, hl₀⟩, ⟨hi₁, hl₁⟩⟩
  let f : ℝ → ℂ := fun s => g s - pole s
  let C : ℂ := ∫ s in (1 / 2 : ℝ)..1, (poleDifference s : ℂ)
  have hC : C ≠ 0 := poleDifference_integral_ne_zero
  have heq : (fun ε => cutoff f (-3 / 2) (1 / 2) ε - cutoff f (-1) 1 ε)
      =ᶠ[𝓝[>] (0 : ℝ)] fun _ => C := by
    have hsmall : Ioo (0 : ℝ) (1 / 2) ∈ 𝓝[>] (0 : ℝ) :=
      Ioo_mem_nhdsGT (by norm_num)
    filter_upwards [hsmall, hi₀, hi₁] with ε hε h₀ h₁
    have he : ε < 1 / 2 := hε.2
    have ha₀ : (-1 : ℝ) ≤ -ε := by linarith
    have ha₁ : (-3 / 2 : ℝ) ≤ -ε := by linarith
    have hb₀ : ε ≤ (1 : ℝ) := by linarith
    have hb₁ : ε ≤ (1 / 2 : ℝ) := he.le
    simp only [max_eq_right ha₀, min_eq_right hb₀] at h₀
    simp only [max_eq_right ha₁, min_eq_right hb₁] at h₁
    have hleft : IntervalIntegrable f volume (-3 / 2) (-1) :=
      subinterval h₁.1 le_rfl (by norm_num) ha₀
    have hright : IntervalIntegrable f volume (1 / 2) 1 :=
      subinterval h₀.2 hb₁ (by norm_num) le_rfl
    have hl := intervalIntegral.integral_add_adjacent_intervals hleft h₀.1
    have hr := intervalIntegral.integral_add_adjacent_intervals h₁.2 hright
    simp only [cutoff, max_eq_right ha₀, max_eq_right ha₁, min_eq_right hb₀, min_eq_right hb₁]
    rw [← hl, ← hr]
    have hd : (∫ s in (-3 / 2 : ℝ)..(-1), f s) - (∫ s in (1 / 2 : ℝ)..1, f s) = C := by
      have hshift : (∫ s in (1 / 2 : ℝ)..1, f (s + -2)) =
          ∫ s in (-3 / 2 : ℝ)..(-1), f s := by
        simpa only [show (1 / 2 : ℝ) + -2 = -3 / 2 by norm_num,
          show (1 : ℝ) + -2 = -1 by norm_num] using
          intervalIntegral.integral_comp_add_right (a := (1 / 2 : ℝ)) (b := 1) f (-2)
      rw [← hshift]
      have hshiftInt : IntervalIntegrable (fun s => f (s + -2)) volume (1 / 2) 1 := by
        have hi : IntervalIntegrable f volume ((1 / 2 : ℝ) + -2) (1 + -2) := by
          convert hleft using 1 <;> norm_num
        exact (IntervalIntegrable.comp_add_right_iff (f := f) (c := -2)).2 hi
      rw [← intervalIntegral.integral_sub hshiftInt hright]
      unfold C
      apply intervalIntegral.integral_congr
      intro s _
      simp only [f, pole, poleDifference, ← sub_eq_add_neg, hg.sub_eq, ofReal_sub]
      ring
    linear_combination hd
  have hlim := hl₁.sub hl₀
  rw [sub_self] at hlim
  have hzero : (0 : ℂ) = C :=
    tendsto_nhds_unique_of_eventuallyEq hlim tendsto_const_nhds heq
  exact hC hzero.symm

end

end OMA.P_mo_192210

open OMA.S_mo_192210 OMA.P_mo_192210
open MeasureTheory Set Filter Complex Metric
open scoped Topology ContDiff

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_192210.main) := by
  intro h
  have hne : disk.Nonempty := ⟨0, by simp [disk]⟩
  have hcontractible : ContractibleSpace disk := (convex_ball (0 : ℂ) 1).contractibleSpace hne
  have hc : SimplyConnectedSpace disk := inferInstance
  have hcall (a : ℝ) (ha : a ∈ Icc (-1) 1) :=
    h disk 1 id (fun _ => 1) (circleParam a) isOpen_ball isBounded_ball hc
      zero_lt_one (circleParam_mem a) contDiff_const a ha
  obtain ⟨q₀, ht₀, hp₀⟩ := hcall 0 (by norm_num)
  obtain ⟨q₁, ht₁, hp₁⟩ := hcall (1 / 2) (by norm_num)
  have heval (a : ℝ) : circleParam a a = 1 := by
    simp [circleParam_eq_exp]
  rw [heval] at ht₀ ht₁
  have hq : q₁ = q₀ := tendsto_nhds_unique ht₁.2 ht₀.2
  rw [recentered] at hp₀ hp₁
  simp only [circleParam_deriv, heval, mul_one, hq] at hp₀ hp₁
  have hzero : HasPV (fun s => periodicPart s - pole s) (-1) 1
      ((‖(Real.pi : ℂ) * I‖ : ℂ) * q₀) := by
    simpa using hp₀
  have hhalf : HasPV (fun s => periodicPart s - pole s) (-3 / 2) (1 / 2)
      ((‖(Real.pi : ℂ) * I‖ : ℂ) * q₀) := by
    convert hp₁ using 1 <;> norm_num
  exact differentCuts periodicPart periodicPart_periodic _ ⟨hzero, hhalf⟩
