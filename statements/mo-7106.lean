import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Topology.IsLocalHomeomorph

/-!
# Is there a theory of differential equations for smooth correspondences?

Source: https://mathoverflow.net/questions/7106

The answer illustrates how solutions to a differential equation can exist locally as functions
but globally only as multi-valued correspondences: the ODE `z · f'(z) = 1` is solved by `log z`,
represented as the correspondence `ℂ ←[exp]-- ℂ --[id]--> ℂ`. In general, a correspondence
`X ←[p]-- Z --> Y` exists locally as a function iff `p` is a local homeomorphism. Here we
formalize the complete complex-exponential correspondence:
1. `Complex.exp : ℂ → ℂ` is a local homeomorphism (`IsLocalHomeomorph Complex.exp`).
2. Around every `w : ℂ`, there is an open neighborhood `U` of `Complex.exp w` and a local
   continuous section `s : ℂ → ℂ` with `s (Complex.exp w) = w`, `Complex.exp (s z) = z` for
   all `z ∈ U`, and `HasDerivAt s z⁻¹ z` with `z * deriv s z = 1` for all `z ∈ U`.
3. `Complex.exp` is globally multi-valued (`Complex.exp (w + 2 * π * I) = Complex.exp w` with
   `w + 2 * π * I ≠ w`).
-/

namespace OMA.S_mo_7106

/-- The complex exponential correspondence `ℂ ←[exp]-- ℂ --[id]--> ℂ` is a local homeomorphism
whose local sections solve the ODE `z · s'(z) = 1`, while being globally multi-valued. -/
theorem main :
    IsLocalHomeomorph Complex.exp ∧
    (∀ w : ℂ, ∃ (U : Set ℂ) (s : ℂ → ℂ),
      IsOpen U ∧ Complex.exp w ∈ U ∧ s (Complex.exp w) = w ∧
      (∀ z ∈ U, Complex.exp (s z) = z) ∧
      (∀ z ∈ U, HasDerivAt s z⁻¹ z ∧ z * deriv s z = 1)) ∧
    (∀ w : ℂ, ∃ w' : ℂ, w' ≠ w ∧ Complex.exp w' = Complex.exp w) := by
  sorry

end OMA.S_mo_7106
