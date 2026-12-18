import OMAStatements.S_mo_448993
import Mathlib

open OMA.S_mo_448993

private lemma noModule : IsEmpty (Module Aᵐᵒᵖ K) := by
  constructor
  intro inst
  letI := inst
  have casesK : ∀ x : K, x = 0 ∨ x = 1 := by decide
  have act (a : Aᵐᵒᵖ) (x : K) : a • x = x * (a • (1 : K)) := by
    rcases casesK x with rfl | rfl <;> simp
  let p : Aᵐᵒᵖ := MulOpposite.op !![0,1;0,0]
  let q : Aᵐᵒᵖ := MulOpposite.op !![0,0;1,0]
  have h : p*q + q*p = 1 := by
    apply MulOpposite.unop_injective
    ext i j
    fin_cases i <;> fin_cases j <;> decide
  have e := congrArg (fun z : Aᵐᵒᵖ => z • (1 : K)) h
  change (p*q+q*p) • (1 : K) = 1 • (1 : K) at e
  rw [add_smul, mul_smul, mul_smul, act p (q • (1 : K)), act q (p • (1 : K)), one_smul] at e
  rcases casesK (p • (1 : K)) with hp | hp <;> rcases casesK (q • (1 : K)) with hq | hq <;> rw [hp,hq] at e <;> revert e <;> decide

theorem OMA.solution : type_of% @OMA.S_mo_448993.main := by
  exact ⟨0, by simp, noModule⟩
