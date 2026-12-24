import OMAStatements.S_mo_323251
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.NormNum

open OMA.S_mo_323251

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_323251.main) := by
  intro h
  have hd1 : deriv (fun x : ℝ => x) = fun _ => (1 : ℝ) := by
    ext x
    exact (hasDerivAt_id x).deriv
  have hd2 : deriv (deriv (fun x : ℝ => x)) = fun _ => (0 : ℝ) := by
    rw [hd1]
    ext x
    exact (hasDerivAt_const x (1 : ℝ)).deriv
  have hd3 : deriv (deriv (deriv (fun x : ℝ => x))) = fun _ => (0 : ℝ) := by
    rw [hd2]
    ext x
    exact (hasDerivAt_const x (0 : ℝ)).deriv
  have hcov2 : covDeriv2 (fun x : ℝ => x) (fun x : ℝ => x) = fun x => -x := by
    have hc1 : covDeriv1 (fun x : ℝ => x) = fun _ => (1 : ℝ) := hd1
    ext x
    simp only [covDeriv2, hc1, mul_one]
    rw [(hasDerivAt_const x (1 : ℝ)).deriv, zero_sub]
  have hcov3_0 : covDeriv3 (fun x : ℝ => x) (fun x : ℝ => x) 0 = -1 := by
    simp only [covDeriv3, hcov2]
    have hdneg : deriv (fun x : ℝ => -x) 0 = -1 := (hasDerivAt_id (0 : ℝ)).neg.deriv
    rw [hdneg]
    norm_num
  have hclaim := h (fun x : ℝ => x) (fun x : ℝ => x) differentiable_id rfl
    differentiable_id (by rw [hd1]; exact differentiable_const _)
    (by rw [hd2]; exact differentiable_const _)
  rw [hcov3_0, hd3] at hclaim
  norm_num at hclaim
