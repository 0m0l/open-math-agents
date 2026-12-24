import Mathlib

/-!
# Is BinVal the hardest linear function for the (1+1) EA? (Witt's question)

Source: C. Witt, Tight bounds on the optimization time of a randomized search heuristic on linear
functions, Combin. Probab. Comput. 22 (2013), https://doi.org/10.1017/S0963548312000600
Problem: https://lefttosolve.com/p/is-binval-the-hardest-linear-function-for-the-1-1-ea-witt-s-p-0039
Credit: @nlhoahiep

Question, as the source states it: "With the standard rate p=1/n, is the runtime on BinVal
stochastically largest among all linear functions, that is, Pr[T_{f_w}>t] ≤ Pr[T_BinVal>t] for all
n≥1, w∈(0,∞)^n, t≥0?" (The (1+1) EA: `x₀` uniform on `{0,1}^n`; in round `t` an offspring `y`
flips each bit of `x_t` independently with probability `p`; `x_{t+1} = y` if `f(y) ≥ f(x_t)`,
else `x_t`. `T_f = min {t ≥ 0 : f(x_t) = max f}`. `f_w(x) = ∑ w_i x_i`; BinVal has
`w_i = 2^{i-1}`.)

Conventions:
* Bit strings are `Fin n → Bool`; the bit `i : Fin n` stands for `x_{i+1}`, so BinVal has weight
  `2 ^ i` on bit `i`.
* The law of `x_t` is computed exactly: `law f p 0` is uniform, and
  `law f p (t+1) z = ∑_x law f p t x * ∑_y mutProb p x y * [the step from x with offspring y ends at z]`,
  with `mutProb p x y = ∏_i (p if x i ≠ y i else 1 - p)` the probability of the offspring `y`.
* The EA never accepts a worse point, so `f(x_s) ≤ f(x_t)` for `s ≤ t`; hence `T_f > t` iff
  `f(x_t) ≠ max f`. For positive weights the maximum is attained only at `1^n` (all `true`), so
  `Pr[T_{f_w} > t] = ∑_{z ≠ 1^n} law f_w p t z`. It suffices to take `t` a natural number
  (`Pr[T > t]` only depends on `⌊t⌋`).
* `p = 1/n`.

`main` states the positive answer. A counterexample (`n`, `w`, `t` violating the inequality) proves
its negation.
-/

namespace OMA.S_is_binval_the_hardest_linear_function_for_the_1_1_ea_witt_s_p_0039

open BigOperators

/-- The probability that mutation with rate `p` turns `x` into `y`. -/
noncomputable def mutProb {n : ℕ} (p : ℝ) (x y : Fin n → Bool) : ℝ :=
  ∏ i, if x i = y i then 1 - p else p

/-- The law of `x_t` for the (1+1) EA with rate `p` maximising `f`. -/
noncomputable def law {n : ℕ} (f : (Fin n → Bool) → ℝ) (p : ℝ) : ℕ → (Fin n → Bool) → ℝ
  | 0 => fun _ => 1 / 2 ^ n
  | t + 1 => fun z =>
      ∑ x, law f p t x * ∑ y, mutProb p x y *
        (if f x ≤ f y then (if y = z then 1 else 0) else (if x = z then 1 else 0))

/-- `Pr[T_f > t]` for a function `f` whose maximum is attained only at `1^n`. -/
noncomputable def tail {n : ℕ} (f : (Fin n → Bool) → ℝ) (p : ℝ) (t : ℕ) : ℝ :=
  ∑ z ∈ Finset.univ.filter (fun z : Fin n → Bool => z ≠ fun _ => true), law f p t z

/-- The linear function with weights `w`. -/
noncomputable def linear {n : ℕ} (w : Fin n → ℝ) (x : Fin n → Bool) : ℝ :=
  ∑ i, if x i then w i else 0

/-- BinVal: weight `2 ^ i` on bit `i`. -/
noncomputable def binVal {n : ℕ} : (Fin n → Bool) → ℝ :=
  linear fun i => (2 : ℝ) ^ (i : ℕ)

/-- With rate `1/n`, the runtime on BinVal is stochastically largest among linear functions with
positive weights. -/
theorem main :
    ∀ (n : ℕ) (w : Fin n → ℝ) (t : ℕ), 1 ≤ n → (∀ i, 0 < w i) →
      tail (linear w) (1 / n) t ≤ tail (binVal (n := n)) (1 / n) t := by
  sorry

end OMA.S_is_binval_the_hardest_linear_function_for_the_1_1_ea_witt_s_p_0039
