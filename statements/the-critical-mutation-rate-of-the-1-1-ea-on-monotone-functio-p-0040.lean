import Mathlib

/-!
# The critical mutation rate of the (1+1) EA on monotone functions

Source: J. Lengler, A general dichotomy of evolutionary algorithms on monotone functions, IEEE
Trans. Evol. Comput. 24 (2020), https://doi.org/10.1109/TEVC.2019.2917014
Problem: https://lefttosolve.com/p/the-critical-mutation-rate-of-the-1-1-ea-on-monotone-functio-p-0040
Credit: @nlhoahiep

Question, as the source states it: "A function f:{0,1}^n→ℝ is (strictly) monotone if f(x)<f(y)
whenever x≤y componentwise and x≠y; its unique maximum is 1^n. The (1+1) EA maximising f starts at
a uniformly random x₀∈{0,1}^n; in each round it creates y from x_t by flipping each bit
independently with probability p=c/n, where c>0 is a constant, and sets x_{t+1}=y if f(y)≥f(x_t),
otherwise x_{t+1}=x_t. Let T_f=min{t: x_t=1^n} be its optimisation time. Call the rate c efficient
if there is a polynomial P_c with E[T_f]≤P_c(n) for every n and every monotone f on {0,1}^n. ...
Here c₀=2.13692… is the smallest c for which cx−e^{−c(1−x)}−x/(1−x)=0 has a solution x∈[0,1).
Question. Is every c with 0<c<c₀ efficient?"

Conventions:
* Bit strings are `Fin n → Bool`, with `x ≤ y` componentwise meaning `x i = true → y i = true`.
* The law of `x_t` is computed exactly: `law f p 0` is uniform, and
  `law f p (t+1) z = ∑_x law f p t x * ∑_y mutProb p x y * [the step from x with offspring y ends at z]`.
* `T_f > t` iff `x_t ≠ 1^n` (the EA never leaves `1^n`, the unique maximum), so
  `Pr[T_f > t] = ∑_{z ≠ 1^n} law f p t z` and `E[T_f] = ∑_{t ≥ 0} Pr[T_f > t]` (in `ℝ≥0∞`).
* `p = c/n` is a probability only for `n ≥ c`; the bound is asked for those `n` (for `c < c₀ < 3`
  at most `n = 1, 2` are left out, which does not affect the existence of a polynomial bound).
* `c₀` is never named: as the equation has no solution for `c ≤ 0`, `c < c₀` (with `c₀` the
  smallest `c` with a solution) means that no `c' ∈ (0, c]` has a solution `x ∈ [0, 1)`.
* Polynomial: `Polynomial ℕ`, evaluated at `n`.

`main` states the positive answer: every such `c` is efficient. Its negation (one such `c` that is
not efficient) answers it negatively.
-/

namespace OMA.S_the_critical_mutation_rate_of_the_1_1_ea_on_monotone_functio_p_0040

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

/-- `Pr[T_f > t] = Pr[x_t ≠ 1^n]`. -/
noncomputable def tail {n : ℕ} (f : (Fin n → Bool) → ℝ) (p : ℝ) (t : ℕ) : ℝ :=
  ∑ z ∈ Finset.univ.filter (fun z : Fin n → Bool => z ≠ fun _ => true), law f p t z

/-- `E[T_f] = ∑_t Pr[T_f > t]`. -/
noncomputable def expectedTime {n : ℕ} (f : (Fin n → Bool) → ℝ) (p : ℝ) : ENNReal :=
  ∑' t, ENNReal.ofReal (tail f p t)

/-- `f` is strictly monotone. -/
def IsMonotone {n : ℕ} (f : (Fin n → Bool) → ℝ) : Prop :=
  ∀ x y : Fin n → Bool, (∀ i, x i = true → y i = true) → x ≠ y → f x < f y

/-- The rate `c` is efficient. -/
def Efficient (c : ℝ) : Prop :=
  ∃ P : Polynomial ℕ, ∀ (n : ℕ) (f : (Fin n → Bool) → ℝ), c ≤ n → IsMonotone f →
    expectedTime f (c / n) ≤ ((P.eval n : ℕ) : ENNReal)

/-- Every rate below the threshold `c₀` is efficient. -/
theorem main :
    ∀ c : ℝ, 0 < c →
      (∀ c' ∈ Set.Ioc (0 : ℝ) c, ¬ ∃ x ∈ Set.Ico (0 : ℝ) 1,
        c' * x - Real.exp (-(c' * (1 - x))) - x / (1 - x) = 0) →
      Efficient c := by
  sorry

end OMA.S_the_critical_mutation_rate_of_the_1_1_ea_on_monotone_functio_p_0040
