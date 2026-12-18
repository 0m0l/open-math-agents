import OMAStatements.S_mo_361983
import Mathlib
open Real

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_361983.main) := by
  intro h
  have d : deriv (fun x => sin (2 * π * x)) = fun x => cos (2 * π * x) * (2 * π) := funext fun x => by
    simpa [Function.comp_def] using ((hasDerivAt_sin _).comp x ((hasDerivAt_id x).const_mul (2 * π))).deriv
  obtain ⟨hf, hc⟩ := h 1 (fun _ => -(2 * π) ^ 2) one_pos continuous_const 0 (fun x => sin (2 * π * x)) ⟨by fun_prop, by simp, by simpa [mul_comm] using sin_nat_mul_pi 2,
    ⟨1 / 4, by norm_num, by norm_num [show 2 * π * (1 / 4) = π / 2 by ring]⟩, fun x _ => by
      have := (((hasDerivAt_cos _).comp x ((hasDerivAt_id x).const_mul (2 * π))).mul_const (2 * π)).deriv
      simp only [Function.comp_def, id] at this; rw [d, this]; simp; ring⟩
    (Set.finite_empty.subset fun a ⟨ha, F, _, _, hF⟩ => by simp at ha; linarith [abs_nonneg F])
  obtain ⟨a, ha, F, _, _, hF⟩ := Set.nonempty_of_ncard_ne_zero (hc ▸ (Set.ncard_pos hf).2 ⟨1 / 2, by norm_num, by norm_num [show 2 * π * (1 / 2) = π by ring]⟩).ne'
  simp at ha; linarith [abs_nonneg F]
