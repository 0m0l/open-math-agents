import Mathlib

/-!
# Each term of a q-expansion is periodic with period one

Source: https://mathoverflow.net/questions/121589
Credit: @vince-gonzalez

The post concerns the generating series `Ω⁽ᵏ⁾(z₁, z₂, τ) = Σ mᵏ⁻¹ ω⁽ᵏ⁾(z₁, z₂) e^(2πi m τ)` behind
the Doi-Naganuma lift, which is a Hilbert modular form in `z₁` and `z₂` and a classical modular
form in `τ`.

Formalized here is the invariance in `τ` that the shape of this series produces: for each natural
number `m`, the function `τ ↦ e^(2πi m τ)` is periodic with period one. Every term of the series
carries this periodicity, which is the `T`-invariance half of being a classical modular form in `τ`
and the reason the lift is written as a `q`-expansion at all.

NOT captured: real quadratic fields and their rings of integers, the kernel functions `ω⁽ᵏ⁾`, the
different `δ`, Hilbert modular forms, the weight `k` action in `z₁` and `z₂`, convergence of the
series, and the `S`-invariance that the rest of modularity requires.
-/

namespace OMA.S_mo_121589

theorem main : ∀ m : ℕ,
    Function.Periodic (fun τ : ℂ => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * m * τ)) 1 := by
  sorry

end OMA.S_mo_121589
