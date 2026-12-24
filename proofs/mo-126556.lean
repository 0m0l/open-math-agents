import OMAStatements.S_mo_126556
import Mathlib

-- Problem: mo-126556
-- Upstream: https://mathoverflow.net/questions/126556
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_126556
open OMA.S_mo_126556 Real

lemma paths (g : ℝ → ℝ) (u : ℝ → ℝ → ℝ) :
    SolvesTransport g u ↔ Differentiable ℝ (Function.uncurry u) ∧
      ∀ y t : ℝ, HasDerivAt (fun s => u s (s + y)) (g (u t (t + y))) t := by
  unfold SolvesTransport
  apply and_congr_right
  intro h
  have d (y t : ℝ) : HasDerivAt (fun s => u s (s + y))
      (fderiv ℝ (Function.uncurry u) (t, t + y) (1, 1)) t :=
    (h (t, t + y)).hasFDerivAt.comp_hasDerivAt (f := fun s => (s, s + y)) t
      ((hasDerivAt_id' t).prodMk ((hasDerivAt_id' t).add_const y))
  constructor
  · intro e y t
    exact (d y t).congr_deriv (e _ _)
  · intro e t x
    simpa using (d (x - t) t).unique (e (x - t) t)

lemma growth (a : ℝ → ℝ) (h : ∀ t, HasDerivAt a (a t) t) (t : ℝ) :
    a t = exp t * a 0 := by
  have d (s : ℝ) : HasDerivAt (fun r => a r / exp r) 0 s := by
    simpa [Pi.div_def] using (h s).div (Real.hasDerivAt_exp s) (exp_pos s).ne'
  have e := is_const_of_deriv_eq_zero (fun s => (d s).differentiableAt)
    (fun s => (d s).deriv) t 0
  simpa [div_eq_iff (exp_pos t).ne', mul_comm] using e

lemma dr : HasDerivAt reaction 1 1 := by
  unfold reaction
  simpa [Pi.mul_def] using (hasDerivAt_id' (1 : ℝ)).mul (Real.hasDerivAt_log one_ne_zero)

lemma normEq (v : ℝ → ℝ) (t : ℝ) :
    supNorm (tangentEvolution v t) = exp t * supNorm v := by
  change (⨆ x, |exp t * v (x - t)|) = exp t * ⨆ x, |v x|
  simp only [abs_mul, abs_of_pos (exp_pos t), Real.mul_iSup_of_nonneg (exp_pos t).le]
  exact (Equiv.subRight t).iSup_comp (g := fun x => exp t * |v x|)

end OMA.Aux_mo_126556

open OMA.S_mo_126556 OMA.Aux_mo_126556 Real Filter

theorem OMA.solution : type_of% @OMA.S_mo_126556.main := by
  refine ⟨?_, ?_, dr, ?_, ?_, ?_, ?_⟩
  · simp [reaction, (Real.log_pos (show (1 : ℝ) < 2 by norm_num)).ne']
  · rw [paths]
    exact ⟨differentiable_const _, fun y t => by simpa [reaction] using
      (hasDerivAt_const t (1 : ℝ))⟩
  · intro f hf hp u
    rw [paths]
    constructor
    · rintro ⟨⟨_, h⟩, p, rfl⟩
      funext t x
      have e (y : ℝ) := growth (fun s => log (u s (s + y))) (fun s => by
        apply ((h y s).log (p _ _).ne').congr_deriv
        unfold reaction
        field_simp [(p s (s + y)).ne']) t
      have a := congrArg exp (e (x - t))
      simpa [evolution, Real.exp_log (p _ _)] using a
    · rintro rfl
      refine ⟨⟨?_, ?_⟩, fun _ _ => exp_pos _, ?_⟩
      · exact (differentiable_fst.exp.mul
          ((hf.comp (differentiable_snd.sub differentiable_fst)).log
            (fun _ => (hp _).ne'))).exp
      · intro y t
        simpa [evolution, reaction] using
          ((Real.hasDerivAt_exp t).mul_const (log (f y))).exp
      · funext x
        simp [evolution, Real.exp_log (hp x)]
  · intro v hv w
    rw [paths, dr.deriv]
    simp only [one_mul]
    constructor
    · rintro ⟨⟨_, h⟩, rfl⟩
      funext t x
      simpa [tangentEvolution] using growth (fun s => w s (s + (x - t))) (h (x - t)) t
    · rintro rfl
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · exact differentiable_fst.exp.mul (hv.comp (differentiable_snd.sub differentiable_fst))
      · intro y t
        simpa [tangentEvolution] using (Real.hasDerivAt_exp t).mul_const (v y)
      · funext x
        simp [tangentEvolution]
  · intro v t x
    simpa [evolution, tangentEvolution] using
      (((hasDerivAt_id' (0 : ℝ)).mul_const (v (x - t))).const_mul (exp t)).exp
  · intro v _ hb hn
    have pos : 0 < supNorm v := by
      obtain ⟨x, hx⟩ := Function.ne_iff.mp hn
      exact lt_of_lt_of_le (abs_pos.mpr hx) (le_csSup hb ⟨x, rfl⟩)
    refine ⟨normEq v, fun t => ⟨?_, by rw [normEq]; exact mul_pos (exp_pos _) pos⟩, ?_⟩
    · refine ⟨exp t * supNorm v, ?_⟩
      rintro _ ⟨x, rfl⟩
      simp only [tangentEvolution, abs_mul, abs_of_pos (exp_pos t)]
      exact mul_le_mul_of_nonneg_left (le_csSup hb ⟨x - t, rfl⟩) (exp_pos t).le
    · apply tendsto_const_nhds.congr'
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      simp [normEq, pos.ne', ht.ne']
