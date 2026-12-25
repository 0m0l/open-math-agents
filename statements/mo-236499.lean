import Mathlib

/-!
# The Logarithmic `q`-Expansion Derivation `θ = q d/dq` on Formal Power Series

Source: https://mathoverflow.net/questions/236499 (question body on comparing
algebraic and analytic `q`-expansions of modular forms, and comment highlighting
`ℂ⟦q⟧ (dt/t)^{⊗ k}` with the logarithmic differential `dt/t`).

Let `θ(f) = PowerSeries.X * PowerSeries.derivative R f` be the Ramanujan–Serre
theta operator `q d/dq` on `PowerSeries R`. This statement formalizes three
exact properties:
1. **Coefficient formula:** for every commutative ring `R`, `f : PowerSeries R`,
   and `n : ℕ`, `PowerSeries.coeff n (X * derivative R f) = (n : R) * PowerSeries.coeff n f`
   (in particular `PowerSeries.constantCoeff (X * derivative R f) = 0`).
2. **Leibniz rule:** `θ (f * g) = θ f * g + f * θ g` for all `f g : PowerSeries R`.
3. **Kernel of `θ` in characteristic `0` and `q`-order cancellation:** over a
   field `K` with `CharZero K`, `θ f = 0 ↔ f = PowerSeries.C (PowerSeries.constantCoeff f)`,
   and for any commutative ring `R`, `PowerSeries.X * f = PowerSeries.X * g → f = g`
   (so shifting by `(dt/t)^{⊗ k}` / multiplying by `q^k` is injective on `q`-expansions).

What is not formalized: GAGA, Tate elliptic curves over the punctured unit disc,
or the comparison isomorphism between algebraic and analytic modular forms.

Credit: @yhay81
-/

namespace OMA.S_mo_236499

theorem main : (∀ (R : Type) [CommRing R] (f : PowerSeries R) (n : ℕ), PowerSeries.coeff n (PowerSeries.X * PowerSeries.derivative R f) = (n : R) * PowerSeries.coeff n f) ∧ (∀ (R : Type) [CommRing R] (f g : PowerSeries R), PowerSeries.X * PowerSeries.derivative R (f * g) = (PowerSeries.X * PowerSeries.derivative R f) * g + f * (PowerSeries.X * PowerSeries.derivative R g)) ∧ (∀ (K : Type) [Field K] [CharZero K] (f : PowerSeries K), PowerSeries.X * PowerSeries.derivative K f = 0 ↔ f = PowerSeries.C (PowerSeries.constantCoeff f)) ∧ (∀ (R : Type) [CommRing R] (f g : PowerSeries R), PowerSeries.X * f = PowerSeries.X * g → f = g) := by sorry

end OMA.S_mo_236499
