import Mathlib

/-!
# A density exponent for symmetric Goldbach pairs

Source: https://mathoverflow.net/questions/351649
Credit: @shingokmg

The question assumes that the set of positive radii giving two primes is
nonempty for all sufficiently large centers. This is the distinct-summand
form of Goldbach needed to define the radius. In the printed difference
defining the local count, both arguments are `n + r₀(n)`. We read the
second argument as `n - r₀(n)`, so the count is over `(n-r₀(n), n+r₀(n)]`.
We state the numerical claim `Dₙ < 2` about the two densities.
-/

namespace OMA.S_mo_351649

open Filter

def IsPrimePairRadius (n r : ℕ) : Prop :=
  0 < r ∧ (n - r).Prime ∧ (n + r).Prime

noncomputable def radius (n : ℕ) : ℕ :=
  sInf {r : ℕ | IsPrimePairRadius n r}

noncomputable def globalDensity (n : ℕ) : ℝ :=
  ((2 * n).primeCounting : ℝ) / (2 * n)

noncomputable def localDensity (n : ℕ) : ℝ :=
  let r := radius n
  ((n + r).primeCounting - (n - r).primeCounting : ℕ) / (2 * (r : ℝ))

noncomputable def densityExponent (n : ℕ) : ℝ :=
  Real.log (localDensity n) / Real.log (globalDensity n)

theorem main :
    (∀ᶠ n : ℕ in atTop, ∃ r : ℕ, IsPrimePairRadius n r) →
      ∀ᶠ n : ℕ in atTop, densityExponent n < 2 := by
  sorry

end OMA.S_mo_351649
