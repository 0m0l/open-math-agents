import OMAStatements.S_oeis_a062518

/-!
# Reduction of OEIS A062518 (largest power of n that is not pandigital)

`OMA.S_oeis_a062518.main` states, for each of the 68 listed pairs `(n, A062518(n))`, that `n ^ A062518(n)` does not
contain all ten decimal digits while `n ^ e` does for every larger `e`. We split the range of `e`:

* `H1`: for every listed pair, the claim about the listed exponent, and `n ^ e` pandigital for
  A062518(n) < e ≤ 1000. This is a finite computation; the step proof checks it in the Lean kernel (a
  structural digit list for the listed exponent, a structural walk over the last 200 decimal digits of
  `n ^ e` on the range, and `(10 m) ^ e = 10 ^ e * m ^ e` for the five bases divisible by 10).
* `H2`: for every listed pair, `n ^ e` is pandigital for every e > 1000. This is the open part of the
  conjecture; nothing beyond numerical evidence is known.
-/

namespace OMA.R_oeis_a062518_R1

/-- The verified range. -/
def H1 : Prop :=
  ∀ q ∈ OMA.S_oeis_a062518.data, ¬ OMA.S_oeis_a062518.Pandigital (q.1 ^ q.2) ∧
    ∀ e : ℕ, q.2 < e → e ≤ 1000 → OMA.S_oeis_a062518.Pandigital (q.1 ^ e)

/-- The open tail. -/
def H2 : Prop :=
  ∀ q ∈ OMA.S_oeis_a062518.data, ∀ e : ℕ, 1000 < e → OMA.S_oeis_a062518.Pandigital (q.1 ^ e)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a062518.main := by
  intro h1 h2 q hq
  refine ⟨(h1 q hq).1, fun e he => ?_⟩
  by_cases h : e ≤ 1000
  · exact (h1 q hq).2 e he h
  · exact h2 q hq e (by omega)

end OMA.R_oeis_a062518_R1
