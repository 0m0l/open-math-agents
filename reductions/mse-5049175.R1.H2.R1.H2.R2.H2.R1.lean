import OMAReductions.R_mse_5049175_R1_H2_R1_H2_R2
import Mathlib

-- Credit: @bigdegenenergy

/-!
From complex roots to coprimality over the rationals

Write `w n` for the standard part of `f n`: `(X (X+1))^2` for odd `n` and
`X (X+1) (X + 1/2)` for even `n`, and `core n = f n / w n` for the rest.

`H1` is the classical divisibility `w n ∣ f n` for `n > 3` (vanishing of the odd
Bernoulli numbers and the symmetry of Bernoulli polynomials).

`H2` is the open core in a form that is decidable for each fixed pair: the
cores of `f n` and `f m` are coprime in `ℚ[X]` for `n ≠ m`, `n, m > 3`, outside `{9, 10}`.

The glue: a common complex root outside `{0, -1, -1/2}` does not kill `w`, so it is a
common root of both cores, which contradicts a Bezout identity mapped to `ℂ`.
-/

namespace OMA.R_mse_5049175_R1_H2_R1_H2_R2_H2_R1

open OMA.S_mse_5049175 Polynomial

def H1 : Prop := ∀ n : ℕ, 3 < n →
  (if n % 2 = 1 then (X * (X + 1)) ^ 2 else X * (X + 1) * (X + C (1 / 2)) : ℚ[X]) ∣ f n

def H2 : Prop := ∀ n m : ℕ, 3 < n → 3 < m → n ≠ m → ¬ (n = 9 ∧ m = 10) → ¬ (n = 10 ∧ m = 9) →
  IsCoprime (f n / (if n % 2 = 1 then (X * (X + 1)) ^ 2 else X * (X + 1) * (X + C (1 / 2))))
    (f m / (if m % 2 = 1 then (X * (X + 1)) ^ 2 else X * (X + 1) * (X + C (1 / 2))))

theorem main : H1 → H2 → OMA.R_mse_5049175_R1_H2_R1_H2_R2.H2 := by
  intro h1 h2 n m hn hm hne h9 h10 z hz0 hz1 hz2 hrn hrm
  have hz1' : z + 1 ≠ 0 := fun h => hz1 (by linear_combination h)
  have hz2' : z + 1 / 2 ≠ 0 := fun h => hz2 (by linear_combination h)
  have hwz : ∀ k : ℕ, eval z (((if k % 2 = 1 then (X * (X + 1)) ^ 2 else X * (X + 1) * (X + C (1 / 2)) : ℚ[X])).map (algebraMap ℚ ℂ)) ≠ 0 := by
    intro k
    split_ifs
    · simp only [Polynomial.map_pow, Polynomial.map_mul, Polynomial.map_add, map_X, Polynomial.map_one,
        eval_pow, eval_mul, eval_add, eval_X, eval_one]
      exact pow_ne_zero _ (mul_ne_zero hz0 hz1')
    · simp only [Polynomial.map_mul, Polynomial.map_add, map_X, Polynomial.map_one, map_C,
        eval_mul, eval_add, eval_X, eval_one, eval_C]
      refine mul_ne_zero (mul_ne_zero hz0 hz1') ?_
      have hq : algebraMap ℚ ℂ (1 / 2) = 1 / 2 := by simp
      rw [hq]
      exact hz2'
  have hcore : ∀ k : ℕ, 3 < k → ((f k).map (algebraMap ℚ ℂ)).IsRoot z →
      eval z ((f k / (if k % 2 = 1 then (X * (X + 1)) ^ 2 else X * (X + 1) * (X + C (1 / 2)) : ℚ[X])).map (algebraMap ℚ ℂ)) = 0 := by
    intro k hk hr
    obtain ⟨c, hc⟩ := h1 k hk
    have hw0 : (if k % 2 = 1 then (X * (X + 1)) ^ 2 else X * (X + 1) * (X + C (1 / 2)) : ℚ[X]) ≠ 0 := by
      intro h0
      apply hwz k
      rw [h0, Polynomial.map_zero, eval_zero]
    have hcc : f k / (if k % 2 = 1 then (X * (X + 1)) ^ 2 else X * (X + 1) * (X + C (1 / 2)) : ℚ[X]) = c := by
      rw [hc]
      exact mul_div_cancel_left₀ c hw0
    rw [hcc]
    have hr' := hr.eq_zero
    rw [hc, Polynomial.map_mul, eval_mul] at hr'
    exact (mul_eq_zero.mp hr').resolve_left (hwz k)
  obtain ⟨a, b, hab⟩ := h2 n m hn hm hne h9 h10
  have he := congrArg (fun p : ℚ[X] => eval z (p.map (algebraMap ℚ ℂ))) hab
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one, eval_add, eval_mul,
    eval_one] at he
  rw [hcore n hn hrn, hcore m hm hrm] at he
  simp at he

end OMA.R_mse_5049175_R1_H2_R1_H2_R2_H2_R1
