import OMAReductions.R_RiemannZetaMoments_moment_isEquiv_R1

/-!
# Reduction of the low-moment step of `moment_isEquiv.R1` to Keating–Snaith
Credit: @

Step `H2` of the merged reduction `RiemannZetaMoments.moment_isEquiv.R1` asks for positive
constants in the `k = 1` and `k = 2` moment asymptotics.  The Keating–Snaith conjecture
`moment_isEquivₖ` gives the explicit positive constant for every `k`, hence for both `k = 1`
and `k = 2`.

`H1` is the all-`k` Keating–Snaith asymptotic, `H2` its `k = 1, 2` instances.
-/

open Filter
open scoped Asymptotics Nat

namespace OMA.R_RiemannZetaMoments_moment_isEquiv_R1_H2_R1

/-- The explicit Keating–Snaith asymptotic for every `k`. -/
def H1 : Prop :=
  ∀ k : ℕ, RiemannZetaMoments.moment k ~[atTop]
    fun T ↦ (RiemannZetaMoments.arithmeticFactor k *
      ∏ j ∈ Finset.range k, (j ! : ℝ) / (j + k) !) * T.log ^ (k ^ 2)

/-- The `k = 1, 2` step follows from the explicit all-`k` form. -/
def H2 : Prop :=
  (∀ k : ℕ, RiemannZetaMoments.moment k ~[atTop]
    fun T ↦ (RiemannZetaMoments.arithmeticFactor k *
      ∏ j ∈ Finset.range k, (j ! : ℝ) / (j + k) !) * T.log ^ (k ^ 2)) →
  (∃ c > (0 : ℝ), Asymptotics.IsEquivalent Filter.atTop
    (RiemannZetaMoments.moment 1) (fun T ↦ c * Real.log T ^ (1 ^ 2))) ∧
  (∃ c > (0 : ℝ), Asymptotics.IsEquivalent Filter.atTop
    (RiemannZetaMoments.moment 2) (fun T ↦ c * Real.log T ^ (2 ^ 2)))

theorem main : H1 → H2 →
    OMA.R_RiemannZetaMoments_moment_isEquiv_R1.H2 := by
  intro h1 h2
  exact h2 h1

end OMA.R_RiemannZetaMoments_moment_isEquiv_R1_H2_R1
