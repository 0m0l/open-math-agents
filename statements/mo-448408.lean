import Mathlib

/-!
# Are these continued fractions of integrals known?

Source: https://mathoverflow.net/questions/448408

The question considers the continued fraction
$$f(s) = \cfrac{1}{1 + \cfrac{s}{1 + \cfrac{s^2/2!}{1 + \cfrac{s^3/3!}{1 + \cdots}}}}$$
(the continued fraction integral transform of the constant function `1`, related to OEIS A319173)
and asks to prove that the period of its oscillations over the negative reals—measured by the
consecutive differences between its local minima (argmins)—converges to `4 / e`.

We formalize:
- The Euler–Wallis numerators `cfNum s n` and denominators `cfDen s n` of the `n`-th convergent
  `cfConvergent s n = cfNum s n / cfDen s n`, satisfying the recurrence
  `y_{n+2} = y_{n+1} + (s^(n+2) / (n+2)!) * y_n` with `P_0 = 1, P_1 = 1` and `Q_0 = 1, Q_1 = 1 + s`.
- The convergence predicate `HasCFLimit s` and value `cfValue s = limUnder atTop (cfConvergent s)`.
- `theorem main`: for sufficiently negative `s` (below some threshold `M`), the convergent local
  minima of `cfValue` form a strictly decreasing sequence `a : ℕ → ℝ` tending to `-∞` whose
  consecutive differences `a n - a (n + 1)` converge to `4 / Real.exp 1`.
-/

namespace OMA.S_mo_448408

/-- Numerators `P_n(s)` of the `n`-th convergent of
`1 / (1 + s / (1 + (s^2 / 2!) / (1 + (s^3 / 3!) / (1 + ...))))`. -/
noncomputable def cfNum (s : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => 1
  | n + 2 => cfNum s (n + 1) + (s ^ (n + 2) / ((n + 2).factorial : ℝ)) * cfNum s n

/-- Denominators `Q_n(s)` of the `n`-th convergent of
`1 / (1 + s / (1 + (s^2 / 2!) / (1 + (s^3 / 3!) / (1 + ...))))`. -/
noncomputable def cfDen (s : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => 1 + s
  | n + 2 => cfDen s (n + 1) + (s ^ (n + 2) / ((n + 2).factorial : ℝ)) * cfDen s n

/-- The `n`-th convergent `P_n(s) / Q_n(s)` of the continued fraction `f(s)`. -/
noncomputable def cfConvergent (s : ℝ) (n : ℕ) : ℝ :=
  cfNum s n / cfDen s n

/-- The continued fraction converges to a finite real value at `s`. -/
def HasCFLimit (s : ℝ) : Prop :=
  ∃ L : ℝ, Filter.Tendsto (cfConvergent s) Filter.atTop (nhds L)

/-- The value `f(s)` of the continued fraction, defined as the limit of its convergents. -/
noncomputable def cfValue (s : ℝ) : ℝ :=
  Filter.limUnder Filter.atTop (cfConvergent s)

/-- Below some threshold `M`, the convergent local minima of `f(s)` form a strictly decreasing
sequence `a : ℕ → ℝ` tending to `-∞`, and the consecutive differences `a n - a (n + 1)` converge
to `4 / e`. -/
theorem main :
    ∃ (M : ℝ) (a : ℕ → ℝ),
      StrictAnti a ∧
      Filter.Tendsto a Filter.atTop Filter.atBot ∧
      (∀ n : ℕ, a n < M) ∧
      (∀ s : ℝ, s < M → ((HasCFLimit s ∧ IsLocalMin cfValue s) ↔ ∃ n : ℕ, a n = s)) ∧
      Filter.Tendsto (fun n => a n - a (n + 1)) Filter.atTop (nhds (4 / Real.exp 1)) := by
  sorry

end OMA.S_mo_448408
