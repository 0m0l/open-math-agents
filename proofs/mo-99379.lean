import OMAStatements.S_mo_99379
import Mathlib

theorem Yrf (x : ℂ) (n : ℕ) : OMA.S_mo_99379.risingFactorial x (n + 1) =
    OMA.S_mo_99379.risingFactorial x n * (x + n) := by
  unfold OMA.S_mo_99379.risingFactorial
  rw [Fin.prod_univ_castSucc]; simp

theorem Yrf0 (x : ℂ) : OMA.S_mo_99379.risingFactorial x 0 = 1 := by
  unfold OMA.S_mo_99379.risingFactorial; simp

theorem Yrf1 (n : ℕ) : OMA.S_mo_99379.risingFactorial 1 n = n.factorial := by
  induction n with
  | zero => simp [Yrf0]
  | succ n ih => rw [Yrf, ih, Nat.factorial_succ]; push_cast; ring

theorem Yg1 (k : ℕ) : OMA.S_mo_99379.gaussianCoeff 1 1 1 1 k = 1 := by
  unfold OMA.S_mo_99379.gaussianCoeff
  rw [Yrf1]
  have : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
  rw [one_pow, mul_one]
  exact div_self (mul_ne_zero this this)

theorem Ygm (j : ℕ) : OMA.S_mo_99379.gaussianCoeff (-1) 1 2 1 (j + 2) = 0 := by
  unfold OMA.S_mo_99379.gaussianCoeff
  have : OMA.S_mo_99379.risingFactorial (-1) (j + 2) = 0 :=
    Finset.prod_eq_zero (i := ⟨1, by omega⟩) (Finset.mem_univ _) (by simp)
  simp [this]

theorem Ygm0 : OMA.S_mo_99379.gaussianCoeff (-1) 1 2 1 0 = 1 := by
  unfold OMA.S_mo_99379.gaussianCoeff; simp [Yrf0]

theorem Ygm1 : OMA.S_mo_99379.gaussianCoeff (-1) 1 2 1 1 = -1 / 2 := by
  unfold OMA.S_mo_99379.gaussianCoeff
  have h1 := Yrf (-1) 0
  have h2 := Yrf 1 0
  have h3 := Yrf 2 0
  rw [Yrf0] at h1 h2 h3
  simp only [zero_add, Nat.cast_zero, add_zero, one_mul] at h1 h2 h3
  rw [h1, h2, h3]
  norm_num

theorem Yp1 : ∀ n : ℕ, OMA.S_mo_99379.productExampleCoeff n = if n = 0 then 1 else (2 : ℂ)⁻¹ := by
  intro n
  unfold OMA.S_mo_99379.productExampleCoeff
  simp only [Yg1, one_mul]
  rcases n with _ | m
  · simp [Ygm0]
  · rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_eq_zero]
    · rw [Nat.sub_self, show m + 1 - m = 1 by omega, Ygm0, Ygm1]
      norm_num
    · intro k hk
      rw [Finset.mem_range] at hk
      rw [show m + 1 - k = (m - 1 - k) + 2 by omega]
      exact Ygm _

theorem Yrec {p q : ℕ} (a : Fin p → ℂ) (b : Fin q → ℂ) (w : ℂ) (n : ℕ) :
    OMA.S_mo_99379.hypergeometricCoeff a b w (n + 1) =
      OMA.S_mo_99379.hypergeometricCoeff a b w n * ((∏ i, (a i + n)) * w) /
        ((∏ j, (b j + n)) * (n + 1)) := by
  unfold OMA.S_mo_99379.hypergeometricCoeff
  simp only [Yrf, Finset.prod_mul_distrib, pow_succ, Nat.factorial_succ]
  push_cast
  rw [div_mul_eq_mul_div, div_div]
  congr 1 <;> ring

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_99379.main := by
  refine ⟨Yp1, ?_⟩
  rintro ⟨p, q, a, b, w, h⟩
  have hn : ∀ n : ℕ, OMA.S_mo_99379.hypergeometricCoeff a b w n =
      if n = 0 then 1 else (2 : ℂ)⁻¹ := fun n => (h n).trans (Yp1 n)
  have key : ∀ n : ℕ, 1 ≤ n → (∏ i, (a i + n)) * w = (∏ j, (b j + n)) * (n + 1) := by
    intro n hn1
    have e := Yrec a b w n
    rw [hn, hn, if_neg (by omega), if_neg (by omega)] at e
    by_cases hb : (∏ j, (b j + n)) * ((n : ℂ) + 1) = 0
    · rw [hb, div_zero] at e; norm_num at e
    · rw [eq_div_iff hb] at e
      linear_combination -2 * e
  have e0 := Yrec a b w 0
  rw [hn, hn, if_pos rfl, if_neg (by omega)] at e0
  have hb0 : (∏ j, (b j + ((0:ℕ):ℂ))) * (((0:ℕ):ℂ) + 1) ≠ 0 := by
    intro hb; rw [hb, div_zero] at e0; norm_num at e0
  have e0' : (∏ i, (a i + ((0:ℕ):ℂ))) * w * 2 = (∏ j, (b j + ((0:ℕ):ℂ))) * (((0:ℕ):ℂ) + 1) := by
    rw [eq_div_iff hb0] at e0
    linear_combination -2 * e0
  let P : ℂ[X] := C w * ∏ i, (C (a i) + X)
  let Q : ℂ[X] := (X + 1) * ∏ j, (C (b j) + X)
  have hPQ : P = Q := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply Set.infinite_of_injective_forall_mem (f := fun n : ℕ => ((n + 1 : ℕ) : ℂ))
    · intro m k hmk
      have := Nat.cast_injective (R := ℂ) hmk
      omega
    · intro n
      have := key (n + 1) (by omega)
      simp only [Set.mem_setOf_eq, P, Q, eval_mul, eval_prod, eval_add, eval_X, eval_C, eval_one]
      linear_combination this
  have h0 := congrArg (Polynomial.eval (0:ℂ)) hPQ
  simp only [P, Q, eval_mul, eval_prod, eval_add, eval_X, eval_C, eval_one] at h0
  apply hb0
  simp only [Nat.cast_zero, add_zero, zero_add, mul_one, one_mul] at e0' h0 ⊢
  linear_combination e0' - 2 * h0
