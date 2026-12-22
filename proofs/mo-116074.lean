import OMAStatements.S_mo_116074
import Mathlib
open OMA.S_mo_116074 Complex
theorem OMA.solution : type_of% @OMA.S_mo_116074.main := by
  intro n hn
  have h : (n : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  refine ⟨fun t => by rw [rot, ← exp_nat_mul]; congr 1; field_simp, fun z w hw c => ?_⟩
  have hd a : deriv (fun t => rot n t * a) 0 = I / n * a := by simpa [rot] using (((((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const I).div_const (n : ℂ)).cexp).mul_const a).deriv
  rw [hd, hd, show hopf z w (I / n * z) (I / n * w) = (normSq z + normSq w : ℝ) * (I / n) by simp [hopf, normSq_eq_conj_mul_self]; ring, hw]
  field_simp
  norm_cast
  simp
