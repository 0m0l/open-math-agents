import OMAStatements.S_mo_90160
import Mathlib
open Real
open Finset
open OMA.S_mo_90160
private lemma dotA {n : ℕ} (p : P n) (v : Fin n → ℝ) : (∑ i, rootA p i * v i) = v p.1.1 - v p.1.2 := by
 simp [rootA, sub_mul, sum_sub_distrib, ite_mul]
theorem OMA.solution : type_of% @OMA.S_mo_90160.main := by
 intro n t g l α ht
 rw [radial, add_assoc, ← sum_add_distrib]
 congr 1
 apply sum_congr rfl
 intro p _
 rw [dotA, dotA, exp_sub]
 have h : exp (t p.1.1) ≠ exp (t p.1.2) := fun e => p.2.ne (ht (exp_injective e))
 have hj := exp_ne_zero (t p.1.2)
 have hd : exp (t p.1.1) / exp (t p.1.2) - 1 ≠ 0 := sub_ne_zero.2 (fun e => h (by simpa using (div_eq_iff hj).1 e))
 field_simp [hd, hj, sub_ne_zero.2 h] <;> ring
