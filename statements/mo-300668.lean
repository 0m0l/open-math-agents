import Mathlib

namespace OMA.S_mo_300668

/-- For the fppf cover `Spec ℂ → Spec ℝ` (corresponding to `Complex.ofReal : ℝ →+* ℂ`) and the
squaring action of `G = 𝔾_m` on `S = 𝔾_m` given by `g • s = g ^ 2 * s`, the naive presheaf
quotient `(G \ S)(U) = G(U) \ S(U)` fails the sheaf separation axiom: there exist two distinct
orbits in `ℝˣ / (ℝˣ)²` that map to the same orbit in `ℂˣ / (ℂˣ)²`. Thus the naive presheaf
quotient is not necessarily an fppf sheaf. -/
theorem main :
    ∃ x y : ℝˣ,
      (¬ ∃ g : ℝˣ, g ^ 2 * x = y) ∧
      (∃ g : ℂˣ, g ^ 2 * Units.map Complex.ofRealHom.toMonoidHom x =
        Units.map Complex.ofRealHom.toMonoidHom y) := by
  sorry

end OMA.S_mo_300668
