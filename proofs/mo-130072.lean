import OMAStatements.S_mo_130072
import Mathlib

namespace OMA_H_S
open MeasureTheory

lemma cs (L : ℝ) (f : ℝ → ℝ) (hf : Continuous f) (hL : 0 < L) :
    (∫ s in (0:ℝ)..L, f s)^2 ≤ L * ∫ s in (0:ℝ)..L, (f s)^2 := by
  set I := ∫ s in (0:ℝ)..L, f s
  have h : 0 ≤ ∫ s in (0:ℝ)..L, (f s - I / L)^2 :=
    intervalIntegral.integral_nonneg hL.le (fun _ _ => sq_nonneg _)
  have e : (∫ s in (0:ℝ)..L, (f s - I / L)^2) = (∫ s in (0:ℝ)..L, (f s)^2) - I^2 / L := by
    have : (fun s => (f s - I / L)^2) = fun s => ((f s)^2 - (2 * (I/L)) * f s) + (I/L)^2 := by
      funext s; ring
    rw [this, intervalIntegral.integral_add, intervalIntegral.integral_sub,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const]
    · simp only [sub_zero, smul_eq_mul]
      change _ - 2 * (I/L) * I + _ = _
      field_simp
      ring
    all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _
  rw [e] at h
  have := mul_nonneg hL.le h
  rw [mul_sub, mul_div_cancel₀ _ hL.ne'] at this
  linarith

lemma dlin (a b : ℝ) : deriv (fun x : ℝ => a + b * x) = fun _ => b := by
  funext x
  exact (by simpa using ((hasDerivAt_id x).const_mul b).const_add a :
    HasDerivAt (fun x : ℝ => a + b * x) b x).deriv

end OMA_H_S

open OMA.S_mo_130072 OMA_H_S MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_130072.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro L tau g0 g1 x hL ht
    intro u
    have hd : (2 + tau * L) ≠ 0 := by positivity
    have hu : u = fun x => robinA L tau g0 g1 + robinB L tau g0 g1 * x := rfl
    have du : deriv u = fun _ => robinB L tau g0 g1 := by rw [hu, dlin]
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · rw [du]; simp
    · rw [du, hu]; simp only [robinA]; field_simp; ring
    · rw [du, hu]; simp only [robinA, robinB]; field_simp; ring
    · intro w hw h2 h0 h1
      have hw' : ContDiff ℝ (1+1) w := by rw [one_add_one_eq_two]; exact hw
      have d1 : Differentiable ℝ w := hw.differentiable (by norm_num)
      have d2 : Differentiable ℝ (deriv w) :=
        (contDiff_succ_iff_deriv.1 hw').2.2.differentiable (by norm_num)
      have c : ∀ s, deriv w s = deriv w 0 := fun s => is_const_of_deriv_eq_zero d2 h2 s 0
      have lin : ∀ s, w s = w 0 + deriv w 0 * s := by
        intro s
        have := is_const_of_deriv_eq_zero (f := fun s => w s - deriv w 0 * s)
          (d1.sub (differentiable_id.const_mul _)) (fun t => by
            have : HasDerivAt (fun s => w s - deriv w 0 * s) (deriv w t - deriv w 0 * 1) t :=
              (d1 t).hasDerivAt.sub ((hasDerivAt_id t).const_mul _)
            rw [this.deriv, c t]; ring) s 0
        simp at this; linarith
      rw [c L, lin L] at h1
      have e0 : deriv w 0 = tau * w 0 := by linarith
      rw [e0] at h1
      have : w 0 * (tau * (2 + tau * L)) = 0 := by linear_combination h1
      have w0 : w 0 = 0 := by
        rcases mul_eq_zero.1 this with h | h
        · exact h
        · exact absurd h (mul_ne_zero ht.ne' hd)
      rw [lin x, e0, w0]; ring
  · intro L tau w x hL ht hw hx
    have cd : Continuous (deriv w) := hw.continuous_deriv le_rfl
    have d1 : Differentiable ℝ w := hw.differentiable (by norm_num)
    have key : (w x)^2 ≤ (1 / tau + L) * (tau * (w 0)^2 + ∫ s in (0:ℝ)..L, (deriv w s)^2) := by
      have ftc : (∫ s in (0:ℝ)..x, deriv w s) = w x - w 0 :=
        intervalIntegral.integral_deriv_eq_sub (fun s _ => d1 s) (cd.intervalIntegrable _ _)
      set J := ∫ s in (0:ℝ)..L, (deriv w s)^2 with hJ
      have J0 : 0 ≤ J := intervalIntegral.integral_nonneg hL.le (fun _ _ => sq_nonneg _)
      have b : (w x - w 0)^2 ≤ L * J := by
        rcases hx.1.eq_or_lt with h | h
        · rw [← h]; simp; positivity
        · have := cs x (deriv w) cd h
          rw [ftc] at this
          refine this.trans ?_
          apply mul_le_mul hx.2 _ (intervalIntegral.integral_nonneg h.le (fun _ _ => sq_nonneg _)) hL.le
          exact intervalIntegral.integral_mono_interval le_rfl h.le hx.2
            (Filter.Eventually.of_forall (fun _ => sq_nonneg _))
            (Continuous.intervalIntegrable (by fun_prop) _ _)
      set a := w 0
      set d := w x - w 0 with hd
      have : w x = a + d := by rw [hd]; ring
      rw [this]
      have e : (1 / tau + L) * (tau * a^2 + J) = (1 + L * tau) * (a^2 + J / tau) := by
        field_simp
      rw [e]
      have dJ : d^2 / (L * tau) ≤ J / tau := by
        rw [div_le_div_iff₀ (by positivity) ht]
        nlinarith [mul_le_mul_of_nonneg_right b ht.le]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_le_add le_rfl dJ) (by positivity))
      have e2 : (1 + L * tau) * (a^2 + d^2 / (L*tau)) - (a+d)^2 = (L*tau*a - d)^2 / (L*tau) := by
        field_simp; ring
      have : 0 ≤ (L*tau*a - d)^2 / (L*tau) := by positivity
      linarith
    refine ⟨key, fun h => ?_⟩
    unfold robinQuad at h
    have J0 : 0 ≤ ∫ s in (0:ℝ)..L, (deriv w s)^2 :=
      intervalIntegral.integral_nonneg hL.le (fun _ _ => sq_nonneg _)
    have p : 0 ≤ tau * (w 0 ^2 + w L ^2) := by positivity
    have J : (∫ s in (0:ℝ)..L, (deriv w s)^2) = 0 := by linarith
    have q : tau * (w 0 ^2 + w L ^2) = 0 := by linarith
    have w0 : w 0 ^ 2 = 0 := by
      have := (mul_eq_zero.1 q).resolve_left ht.ne'
      nlinarith [sq_nonneg (w 0), sq_nonneg (w L)]
    rw [J, w0] at key
    simp at key
    exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by simpa using key) (sq_nonneg _))
  · intro L tau g0 g1 v hL ht hv
    have cd : Continuous (deriv v) := hv.continuous_deriv le_rfl
    have d1 : Differentiable ℝ v := hv.differentiable (by norm_num)
    have main : robinEnergy L tau g0 g1 (fun s => robinSol L tau g0 g1 s + v s) - robinEnergy L tau g0 g1 (robinSol L tau g0 g1) = (1 / 2 : ℝ) * robinQuad L tau v := by
      have hd : (2 + tau * L) ≠ 0 := by positivity
      set a := robinA L tau g0 g1 with ha
      set b := robinB L tau g0 g1 with hb
      have hu : robinSol L tau g0 g1 = fun x => a + b * x := rfl
      have e1 : deriv (fun s => a + b * s + v s) = fun s => b + deriv v s := by
        funext s
        have : HasDerivAt (fun s => a + b * s + v s) (b * 1 + deriv v s) s :=
          (((hasDerivAt_id s).const_mul b).const_add a).add (d1 s).hasDerivAt
        simpa using this.deriv
      have i1 : (∫ s in (0:ℝ)..L, (b + deriv v s)^2) = b^2 * L + 2 * b * (v L - v 0) + ∫ s in (0:ℝ)..L, (deriv v s)^2 := by
        have : (fun s => (b + deriv v s)^2) = fun s => (b^2 + (2*b) * deriv v s) + (deriv v s)^2 := by
          funext s; ring
        rw [this, intervalIntegral.integral_add, intervalIntegral.integral_add,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const,
          intervalIntegral.integral_deriv_eq_sub (fun s _ => d1 s) (cd.intervalIntegrable _ _)]
        · simp only [sub_zero, smul_eq_mul]; ring
        all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _
      have i2 : (∫ s in (0:ℝ)..L, b^2) = b^2 * L := by
        rw [intervalIntegral.integral_const]; simp [mul_comm]
      have h0 : tau * a = g0 + b := by
        rw [ha]; unfold robinA; rw [← hb]; field_simp
      have h1 : b * (2 + tau * L) = g1 - g0 := by
        rw [hb]; unfold robinB; field_simp
      unfold robinEnergy robinQuad
      rw [hu, e1, dlin, i1, i2]
      linear_combination (v 0 + v L) * h0 + v L * h1
    refine ⟨main, ?_⟩
    have : 0 ≤ robinQuad L tau v := by
      unfold robinQuad
      have : 0 ≤ ∫ s in (0:ℝ)..L, (deriv v s)^2 :=
        intervalIntegral.integral_nonneg hL.le (fun _ _ => sq_nonneg _)
      positivity
    linarith
  · intro k R tau hk hR ht
    intro f
    have df : deriv f = fun r => (k:ℝ) * r^(k-1) := by
      funext r; simp [f]
    have ddf : deriv (deriv f) R = (k:ℝ) * (((k-1 : ℕ):ℝ) * R^(k-1-1)) := by
      rw [df]; simp
    have kp : (0:ℝ) < k := by exact_mod_cast hk
    have e : deriv f R + tau * f R = ((k:ℝ) + tau * R) * R^(k-1) := by
      rw [df]
      obtain ⟨n, rfl⟩ : ∃ n, k = n+1 := ⟨k-1, by omega⟩
      simp [f, pow_succ]; ring
    refine ⟨?_, e, by positivity, ?_, ?_⟩
    · rw [ddf, df]
      obtain ⟨n, rfl⟩ : ∃ n, k = n+1 := ⟨k-1, by omega⟩
      cases n with
      | zero => simp [f]
      | succ m => simp [f, pow_succ]; ring
    · rw [e]
      obtain ⟨n, rfl⟩ : ∃ n, k = n+1 := ⟨k-1, by omega⟩
      have : R^n ≠ 0 := pow_ne_zero _ hR.ne'
      simp only [f, Nat.add_sub_cancel, pow_succ]
      rw [mul_comm ((_:ℝ) + tau * R), mul_div_mul_left _ _ this]
    · exact div_le_div_of_nonneg_left hR.le kp (by nlinarith)
