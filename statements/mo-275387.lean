import Mathlib

/-!
# Siegel-Walfisz for the Mobius function cannot be uniform in the modulus
Source: https://mathoverflow.net/questions/275387

The asker notes that Opera de Cribro (Chapter 20) uses the bound
`sum_{N m <= x} mu(m) psi(m) << x (log x)^(-A)` (the implied constant depending only on `A`)
for an arbitrary character `psi`, while the usual Siegel-Walfisz theorem needs the modulus `q`
of the character to satisfy `q <= (log x)^N`, and the asker asks whether the bound can really be
used with the modulus as large as `x`.

Claim formalized here (the rational-integer analogue, with Dirichlet characters): for every
`A > 0` there is no constant `C` such that
`|sum_{n <= x} mu(n) chi(n)| <= C x (log x)^(-A)` holds for all `x >= 2`, all moduli `q >= 1` and
all Dirichlet characters `chi` modulo `q`.  So a Siegel-Walfisz bound with an implied constant
depending only on `A` is false once the modulus is allowed to grow with `x`: a restriction such
as `q <= (log x)^N` is really needed.
-/

namespace OMA.S_mo_275387


theorem main : ∀ A : ℝ, 0 < A →
    ¬ ∃ C : ℝ, ∀ x : ℝ, 2 ≤ x → ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (ArithmeticFunction.moebius n : ℂ) * χ (n : ZMod q)‖ ≤ C * x * Real.log x ^ (-A) := by
  sorry

end OMA.S_mo_275387
