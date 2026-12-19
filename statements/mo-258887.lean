import Mathlib

/-!
# MathOverflow 258887: Minimum product of degrees of generators of finite field extension

Source: https://mathoverflow.net/questions/258887
Credit: @YevhenDiachenko0

For a finite field extension `L/K` the question considers the minimum, over all finite generating
sets `{α₁, …, αₙ}` (so `L = K(α₁, …, αₙ)`), of the product `∏ [K(αᵢ) : K]`, and asks when it equals
`[L : K]` (it does for separable extensions, by the primitive element theorem). It says that the
equality should fail in general for purely inseparable extensions and asks for an explicit
counterexample.

`main` states that a counterexample exists: a finite, purely inseparable extension `L/K` such that
every finite generating set `s` satisfies `[L : K] < ∏_{a ∈ s} [K(a) : K]`. As the product is always
at least `[L : K]`, this says exactly that the minimum is not `[L : K]`. Conventions: generating
sets are `Finset`s of `L` (no repetitions; the empty set generates only when `L = K`, and then the
strict inequality fails), `K(S)` is `IntermediateField.adjoin K S`, degrees are `Module.finrank`.
-/

namespace OMA.S_mo_258887

theorem main : ∃ (K L : Type) (_ : Field K) (_ : Field L) (_ : Algebra K L),
    FiniteDimensional K L ∧ IsPurelyInseparable K L ∧
    ∀ s : Finset L, IntermediateField.adjoin K (s : Set L) = ⊤ →
      Module.finrank K L < ∏ a ∈ s, Module.finrank K (IntermediateField.adjoin K {a}) := by
  sorry

end OMA.S_mo_258887
