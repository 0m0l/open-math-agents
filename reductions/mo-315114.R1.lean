import OMAStatements.S_mo_315114

/-!
# Semiprime values of a quadratic: how many, and with which Legendre symbol

For an irreducible quadratic `G` with positive leading coefficient that takes an odd value, a
semiprime value `G(n) = p * q` with primes `p < q` carries the sign of the Legendre symbol
`(p / q)`. The target is a conjunction of two independent claims about these values, for every
such quadratic:

* `H1` (infinitude): the number of positive inputs up to `N` with a semiprime value tends to
  infinity.
* `H2` (both signs): for each of the two signs `1` and `-1`, some fixed `c > 0` bounds from
  below the proportion of the semiprime values carrying that sign, for all large `N`.

The second claim does not imply the first (it is a statement about proportions and holds
trivially when there are no semiprime values at all), and the first says nothing about the
signs. `main` is exactly the conjunction.
-/

namespace OMA.R_mo_315114_R1

open OMA.S_mo_315114 Filter

/-- Infinitude: every such quadratic takes a semiprime value `p * q` with primes `p < q` for
infinitely many positive inputs. -/
def H1 : Prop := ∀ G : Polynomial ℤ, G.natDegree = 2 → Irreducible G → 0 < G.leadingCoeff →
  (∃ n : ℤ, ¬ (2 : ℤ) ∣ G.eval n) → Tendsto (countSemiprimes G) atTop atTop

/-- Both signs: for each sign, a fixed positive proportion of the semiprime values carries it,
eventually in `N`. -/
def H2 : Prop := ∀ G : Polynomial ℤ, G.natDegree = 2 → Irreducible G → 0 < G.leadingCoeff →
  (∃ n : ℤ, ¬ (2 : ℤ) ∣ G.eval n) → ∀ sign : ℤ, (sign = -1 ∨ sign = 1) →
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ N in atTop,
      c * (countSemiprimes G N : ℝ) ≤ (countSign G sign N : ℝ)

theorem main : H1 → H2 → type_of% @OMA.S_mo_315114.main := by
  intro h1 h2 G hdeg hirr hpos hodd
  exact ⟨h1 G hdeg hirr hpos hodd, h2 G hdeg hirr hpos hodd⟩

end OMA.R_mo_315114_R1
