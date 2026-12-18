import Mathlib

/-!
# The differential normal cone ideal for `I = (x²)` in `ℂ[x]`
Source: https://mathoverflow.net/questions/452828

For `A` a ring and `I` an ideal, the asker considers the normal cone ring
`Ā = ⊕ₙ Iⁿ/Iⁿ⁺¹`, the degree `-1` derivation `δ̄` of `Ā` induced by a derivation `δ` of `A`
(`δ̄` sends the class of `a ∈ Iⁿ` to the class of `δ a ∈ Iⁿ⁻¹`), and the largest ideal `J` of `Ā`
contained in `Ā₊ = ⊕ₙ₍ₙ>₀₎ Iⁿ/Iⁿ⁺¹` with `δ̄ J ⊆ J` for every derivation `δ`.  The asker states,
as the example illustrating the construction, that for `A = ℂ[x]` and `I = (x²)` the ideal `J` has
codimension `3`.  The question itself asks whether `J` has been considered in the literature; the
claim below proves the asker's example.

Formalization.  `Ā` is realized in the standard way as `R(I)/I·R(I)`, where
`R(I) = ⊕ₙ Iⁿ tⁿ ⊆ A[t]` is Mathlib's `reesAlgebra I`; the degree `n` component of the class of
`p = ∑ aₙ tⁿ ∈ R(I)` is the class of `aₙ` in `Iⁿ/Iⁿ⁺¹`.  Thus
* the class of `p` lies in `Ā₊` iff `a₀ ∈ I`;
* `δ̄` sends the class of `p` to the class of `q = ∑ₙ δ(aₙ₊₁) tⁿ` (which lies in `R(I)`).
`Admissible J` says exactly that `J ⊆ Ā₊` and `δ̄ J ⊆ J` for every `ℂ`-linear derivation `δ` of
`ℂ[x]` (stated for every `q` whose coefficients are `δ(aₙ₊₁)`, i.e. for `q` representing
`δ̄` of the class of `p`).  The theorem says: there is a largest admissible ideal `J` and
`dim_ℂ (Ā/J) = 3`.
-/

namespace OMA.S_mo_452828

open Polynomial

/-- The ideal `I = (x²)` of `A = ℂ[x]`. -/
noncomputable abbrev Isq : Ideal ℂ[X] := Ideal.span {X ^ 2}

/-- The ideal `I · R(I)` of the Rees algebra `R(I)`. -/
noncomputable abbrev IR : Ideal (reesAlgebra Isq) :=
  Ideal.map (algebraMap ℂ[X] (reesAlgebra Isq)) Isq

/-- The normal cone ring `Ā = ⊕ₙ Iⁿ/Iⁿ⁺¹`, realized as `R(I)/I·R(I)`. -/
noncomputable abbrev Abar : Type := reesAlgebra Isq ⧸ IR

/-- `J ⊆ Ā₊`, and `δ̄ J ⊆ J` for every derivation `δ` of `ℂ[x]`. -/
def Admissible (J : Ideal Abar) : Prop :=
  (∀ p : reesAlgebra Isq, Ideal.Quotient.mk IR p ∈ J → (p : ℂ[X][X]).coeff 0 ∈ Isq) ∧
  ∀ δ : Derivation ℂ ℂ[X] ℂ[X], ∀ p q : reesAlgebra Isq,
    (∀ n, (q : ℂ[X][X]).coeff n = δ ((p : ℂ[X][X]).coeff (n + 1))) →
    Ideal.Quotient.mk IR p ∈ J → Ideal.Quotient.mk IR q ∈ J

theorem main : ∃ J : Ideal Abar, Admissible J ∧ (∀ J' : Ideal Abar, Admissible J' → J' ≤ J) ∧
    Module.finrank ℂ (Abar ⧸ J) = 3 := by
  sorry

end OMA.S_mo_452828
