import OMAStatements.S_mo_188028
import Mathlib
-- Credit: @pankajarm

namespace OMA.X212W1EN

theorem phi_hasDeriv {p : ℝ} (hp : 1 < p) (u : ℝ) :
    HasDerivAt (fun u : ℝ => |u| ^ p / p) (|u| ^ (p - 2) * u) u := by
  have h := (hasDerivAt_abs_rpow u hp).div_const p
  have hp0 : p ≠ 0 := by linarith
  have e : p * |u| ^ (p - 2) * u / p = |u| ^ (p - 2) * u := by field_simp
  rw [e] at h
  exact h

theorem phi_cont {p : ℝ} (hp : 1 < p) : Continuous (fun u : ℝ => |u| ^ (p - 2) * u) := by
  have hc := (contDiff_norm_rpow (E := ℝ) hp).continuous_deriv le_rfl
  have he : deriv (fun x : ℝ => ‖x‖ ^ p) = fun u => p * (|u| ^ (p - 2) * u) := by
    funext u
    rw [(hasDerivAt_norm_rpow u hp).deriv]
    simp [Real.norm_eq_abs, mul_assoc]
  rw [he] at hc
  have hp0 : p ≠ 0 := by linarith
  have := hc.const_smul p⁻¹
  convert this using 1
  funext u
  simp only [Pi.smul_apply, smul_eq_mul]
  field_simp

end OMA.X212W1EN

open OMA.X212W1EN in
theorem OMA.solution : type_of% @OMA.S_mo_188028.main := by
  intro p L T ux uxt ut f hp hL hT hux huxt hut hf hd hyp
  have hL' : (0 : ℝ) ≤ L := hL.le
  set G : ℝ → ℝ → ℝ := fun s x => |ux s x| ^ (p - 2) * ux s x * uxt s x with hGdef
  have hGc : Continuous (fun q : ℝ × ℝ => G q.1 q.2) :=
    ((phi_cont hp).comp hux).mul huxt
  -- Step A: FTC in time for each x
  have stepA : ∀ x, |ux T x| ^ p / p - |ux 0 x| ^ p / p = ∫ s in (0 : ℝ)..T, G s x := by
    intro x
    have hcs : Continuous (fun s => G s x) :=
      hGc.comp (continuous_id.prodMk continuous_const)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun s => |ux s x| ^ p / p)
      (fun s _ => by have h := (phi_hasDeriv hp (ux s x)).comp s (hd s x); exact h)
      (hcs.intervalIntegrable _ _)]
  have huxT : Continuous (fun x => |ux T x| ^ p) := by
    have : Continuous (fun x => ux T x) := hux.comp (continuous_const.prodMk continuous_id)
    exact this.abs.rpow_const (fun _ => Or.inr (by linarith))
  have hux0 : Continuous (fun x => |ux 0 x| ^ p) := by
    have : Continuous (fun x => ux 0 x) := hux.comp (continuous_const.prodMk continuous_id)
    exact this.abs.rpow_const (fun _ => Or.inr (by linarith))
  have stepB : (1 / p) * (∫ x in (0 : ℝ)..L, |ux T x| ^ p) - (1 / p) * (∫ x in (0 : ℝ)..L, |ux 0 x| ^ p)
      = ∫ s in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L, G s x := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub]
    · have e1 : ∀ x, 1 / p * |ux T x| ^ p - 1 / p * |ux 0 x| ^ p = ∫ s in (0 : ℝ)..T, G s x := by
        intro x; rw [← stepA]; ring
      simp_rw [e1]
      apply MeasureTheory.intervalIntegral_intervalIntegral_swap
      have hc2 : Continuous (Function.uncurry (fun x s => G s x)) :=
        hGc.comp continuous_swap
      exact (hc2.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
        (Set.prod_mono Set.uIoc_subset_uIcc Set.uIoc_subset_uIcc)
    · exact (continuous_const.mul huxT).intervalIntegrable _ _
    · exact (continuous_const.mul hux0).intervalIntegrable _ _
  -- continuity of the time-dependent spatial integrals
  have cI : ∀ F : ℝ → ℝ → ℝ, Continuous (fun q : ℝ × ℝ => F q.1 q.2) →
      Continuous (fun t => ∫ x in (0 : ℝ)..L, F t x) := by
    intro F hF
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hF 0 L
  have cU := cI (fun t x => (ut t x) ^ 2) (hut.pow 2)
  have cF := cI (fun t x => (f t x) ^ 2) (hf.pow 2)
  have cFU := cI (fun t x => f t x * ut t x) (hf.mul hut)
  have stepC : (∫ s in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L, G s x) =
      (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L, f t x * ut t x) -
        ∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L, (ut t x) ^ 2 := by
    rw [← intervalIntegral.integral_sub (cFU.intervalIntegrable _ _) (cU.intervalIntegrable _ _)]
    apply intervalIntegral.integral_congr
    intro t _
    have := hyp t
    simp only [hGdef]
    linarith
  have pw : ∀ t, (∫ x in (0 : ℝ)..L, f t x * ut t x) ≤
      (1 / 2 : ℝ) * (∫ x in (0 : ℝ)..L, (f t x) ^ 2) + (1 / 2 : ℝ) * ∫ x in (0 : ℝ)..L, (ut t x) ^ 2 := by
    intro t
    have c1 : Continuous (fun x => f t x) := hf.comp (continuous_const.prodMk continuous_id)
    have c2 : Continuous (fun x => ut t x) := hut.comp (continuous_const.prodMk continuous_id)
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add]
    · apply intervalIntegral.integral_mono_on hL'
      · exact (c1.mul c2).intervalIntegrable _ _
      · exact ((continuous_const.mul (c1.pow 2)).add (continuous_const.mul (c2.pow 2))).intervalIntegrable _ _
      · intro x _
        nlinarith [sq_nonneg (f t x - ut t x)]
    · exact (continuous_const.mul (c1.pow 2)).intervalIntegrable _ _
    · exact (continuous_const.mul (c2.pow 2)).intervalIntegrable _ _
  have stepD : (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L, f t x * ut t x) ≤
      (1 / 2 : ℝ) * (∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L, (f t x) ^ 2) +
        (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..T, ∫ x in (0 : ℝ)..L, (ut t x) ^ 2 := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add]
    · apply intervalIntegral.integral_mono_on hT
      · exact cFU.intervalIntegrable _ _
      · exact ((continuous_const.mul cF).add (continuous_const.mul cU)).intervalIntegrable _ _
      · intro t _; exact pw t
    · exact (continuous_const.mul cF).intervalIntegrable _ _
    · exact (continuous_const.mul cU).intervalIntegrable _ _
  linarith
