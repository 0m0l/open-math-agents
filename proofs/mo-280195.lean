import OMAStatements.S_mo_280195
import Mathlib

/-!
# MO 280195: `(k + t)^n` equals its Lagrange interpolant at `n + 1` distinct nodes

`f = (X + k)^n` has degree `n < n + 1`, so Mathlib's `Lagrange.eq_interpolate` gives
`f = ∑_i f(d_i) · ∏_{j ≠ i} (X - d_j)/(d_i - d_j)`. Evaluating at `t` gives the identity.
-/

namespace OMA.P280195

open Polynomial Lagrange

theorem main' : ∀ (n : ℕ), 0 < n → ∀ (k t : ℝ) (d : Fin (n + 1) → ℝ), Function.Injective d →
    (k + t) ^ n = ∑ i, (k + d i) ^ n * ∏ j ∈ Finset.univ.erase i, (t - d j) / (d i - d j) := by
  intro n _ k t d hd
  set f : ℝ[X] := (X + C k) ^ n with hf
  have hnat : f.natDegree = n := by rw [hf, natDegree_pow, natDegree_X_add_C, mul_one]
  have hdeg : f.degree < (Finset.univ : Finset (Fin (n + 1))).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    calc f.degree ≤ f.natDegree := degree_le_natDegree
      _ = (n : WithBot ℕ) := by rw [hnat]
      _ < ((n + 1 : ℕ) : WithBot ℕ) := by exact_mod_cast Nat.lt_succ_self n
  have h := eq_interpolate (s := Finset.univ) (v := d) (fun a _ b _ hab => hd hab) hdeg
  have h2 := congrArg (eval t) h
  rw [interpolate_apply, eval_finsetSum] at h2
  simp only [hf, eval_pow, eval_add, eval_X, eval_C, eval_mul, Lagrange.basis, eval_prod,
    basisDivisor, eval_sub] at h2
  rw [add_comm k t, h2]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [add_comm k (d i)]
  congr 1
  exact Finset.prod_congr rfl fun j _ => by rw [div_eq_inv_mul]

end OMA.P280195

theorem OMA.solution : type_of% @OMA.S_mo_280195.main := OMA.P280195.main'
