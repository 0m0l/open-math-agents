import OMAStatements.S_mo_211315

/-!
# Approximating a real by a ratio of primes: the asymptotic and the four optimal values

The target is a conjunction of five independent claims:

* `H1`, the uniform asymptotic: for every `eta > 0` there is `C > 0` such that for every
  `eps` in `(0, 1)` the denominators up to `Q = C * eps^(-(20/19) - eta)` already suffice to
  approximate every real of `(0, 1 - eps)` from above by a quotient `p / q` of two primes
  with an error at most `eps`. This is the short-interval prime theorem in quantitative form.
* `H2` and `H3`, the four exact optimality statements of the source at the widths `1/10^4`,
  `1/10^5`, `1/10^6` and `1/10^7`: the least denominator bound that covers is `20023`,
  `200383`, `2000083` and `20000161`. Each is a finite claim (a covering certificate together
  with a gap for every smaller bound). They are grouped by size: the two small widths in `H2`,
  the two large widths in `H3`, whose certificates are far bigger.

No conjunct implies another, and `main` is exactly the conjunction.
-/

namespace OMA.R_mo_211315_R1

open OMA.S_mo_211315

/-- The uniform asymptotic: for every `eta > 0` some `C > 0` works for all `eps` in `(0, 1)`. -/
def H1 : Prop :=
  ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 < C ∧
    ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ Q : ℕ,
      (Q : ℝ) ≤ C * ε ^ (-(20 / 19 : ℝ) - η) ∧ Covers ε Q

/-- The optimal denominator bounds at the widths `1/10000` and `1/100000`. -/
def H2 : Prop := Optimal 10000 20023 ∧ Optimal 100000 200383

/-- The optimal denominator bounds at the widths `1/1000000` and `1/10000000`. -/
def H3 : Prop := Optimal 1000000 2000083 ∧ Optimal 10000000 20000161

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_211315.main := by
  intro h1 ⟨h2, h2'⟩ ⟨h3, h3'⟩
  exact ⟨h1, h2, h2', h3, h3'⟩

end OMA.R_mo_211315_R1
