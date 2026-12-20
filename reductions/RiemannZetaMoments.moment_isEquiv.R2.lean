import FormalConjectures.Paper.RiemannZetaMoments

/-!
# Reduction of the `∃ c` zeta-moment asymptotic to Keating–Snaith
Credit: @

`RiemannZetaMoments.moment_isEquiv` asks only for the existence of a positive constant `c`
with `moment k ~ c (log T)^{k^2}`.  The Keating–Snaith conjecture `moment_isEquivₖ` gives the
explicit constant
`arithmeticFactor k * ∏_{j<k} j!/(j+k)!`, so it is strictly stronger and implies the
existential statement (the explicit constant is positive).

`H1` is the explicit Keating–Snaith asymptotic, `H2` the deduction of the `∃ c` form from it.
-/

open Filter
open scoped Asymptotics Nat

namespace OMA.R_RiemannZetaMoments_moment_isEquiv_R2

/-- The explicit Keating–Snaith asymptotic with its predicted constant. -/
def H1 : Prop :=
  ∀ k : ℕ, RiemannZetaMoments.moment k ~[atTop]
    fun T ↦ (RiemannZetaMoments.arithmeticFactor k *
      ∏ j ∈ Finset.range k, (j ! : ℝ) / (j + k) !) * T.log ^ (k ^ 2)

/-- The explicit constant is positive, so the Keating–Snaith asymptotic gives the
existential form. -/
def H2 : Prop :=
  (∀ k : ℕ, RiemannZetaMoments.moment k ~[atTop]
    fun T ↦ (RiemannZetaMoments.arithmeticFactor k *
      ∏ j ∈ Finset.range k, (j ! : ℝ) / (j + k) !) * T.log ^ (k ^ 2)) →
  ∀ k : ℕ, ∃ c > (0 : ℝ),
    RiemannZetaMoments.moment k ~[atTop] fun T ↦ c * T.log ^ (k ^ 2)

theorem main : H1 → H2 → type_of% @RiemannZetaMoments.moment_isEquiv := by
  intro h1 h2
  exact h2 h1

end OMA.R_RiemannZetaMoments_moment_isEquiv_R2
