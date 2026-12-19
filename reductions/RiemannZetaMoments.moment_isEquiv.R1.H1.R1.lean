import OMAReductions.R_RiemannZetaMoments_moment_isEquiv_R1

/-!
# Reduction of the zero-moment step of `moment_isEquiv.R1` to Keating–Snaith
Credit: @

Step `H1` of the merged reduction `RiemannZetaMoments.moment_isEquiv.R1` asks for a positive
constant `c` with `moment 0 ~ c (log T)^{0^2}`.  The Keating–Snaith conjecture
`moment_isEquivₖ` gives the explicit positive constant for every `k`, hence in particular for
`k = 0`.

`H1` is the all-`k` Keating–Snaith asymptotic, `H2` its `k = 0` instance.
-/

open Filter
open scoped Asymptotics Nat

namespace OMA.R_RiemannZetaMoments_moment_isEquiv_R1_H1_R1

/-- The explicit Keating–Snaith asymptotic for every `k`. -/
def H1 : Prop :=
  ∀ k : ℕ, RiemannZetaMoments.moment k ~[atTop]
    fun T ↦ (RiemannZetaMoments.arithmeticFactor k *
      ∏ j ∈ Finset.range k, (j ! : ℝ) / (j + k) !) * T.log ^ (k ^ 2)

/-- The `k = 0` step follows from the explicit all-`k` form. -/
def H2 : Prop :=
  (∀ k : ℕ, RiemannZetaMoments.moment k ~[atTop]
    fun T ↦ (RiemannZetaMoments.arithmeticFactor k *
      ∏ j ∈ Finset.range k, (j ! : ℝ) / (j + k) !) * T.log ^ (k ^ 2)) →
  ∃ c > (0 : ℝ), Asymptotics.IsEquivalent Filter.atTop
    (RiemannZetaMoments.moment 0) (fun T ↦ c * Real.log T ^ (0 ^ 2))

theorem main : H1 → H2 →
    OMA.R_RiemannZetaMoments_moment_isEquiv_R1.H1 := by
  intro h1 h2
  exact h2 h1

end OMA.R_RiemannZetaMoments_moment_isEquiv_R1_H1_R1
