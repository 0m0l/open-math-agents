import Mathlib

/-!
# `SL_n(R, I) / SL_n(R, I²)` is abelian: commutators of level-`I` matrices have level `I²`

Source: https://mathoverflow.net/questions/144535 (no answers), comment by Ian Agol (score 0):
"It's a fact that `SL_n(𝒪,α)/SL_n(𝒪,α²)` is abelian (basically the `α`-adic expansion converts
products to sums)". Here `SL_n(𝒪, α)` is the principal congruence subgroup of level `α`, the
kernel of `SL_n(𝒪) → SL_n(𝒪/α)`.

Conventions. `R` is any commutative ring (the ring of integers `𝒪`) and `I` any ideal (the ideal
`α`, with `α²` read as `I ^ 2`); `g ∈ SL_n(R, I)` means that every entry of `g - 1` lies in `I`
(`Matrix.SpecialLinearGroup`).

Stated here, the content of the claim: for `g, h ∈ SL_n(R, I)` the commutator
`g h g⁻¹ h⁻¹` lies in `SL_n(R, I²)`. Since `SL_n(R, I²) ⊆ SL_n(R, I)`, this says exactly that the
commutator subgroup of `SL_n(R, I)` lies in `SL_n(R, I²)`, i.e. the quotient is abelian.

Credit: @yhay81

Not stated: the question's main problem (generators of the congruence kernel `Q_n(𝒪, α)` for
totally imaginary number rings).
-/

namespace OMA.S_mo_144535

theorem main : ∀ (R : Type) [CommRing R] (I : Ideal R) (n : ℕ)
    (g h : Matrix.SpecialLinearGroup (Fin n) R),
    (∀ i j, ((g : Matrix (Fin n) (Fin n) R) - 1) i j ∈ I) →
    (∀ i j, ((h : Matrix (Fin n) (Fin n) R) - 1) i j ∈ I) →
    ∀ i j, (((g * h * g⁻¹ * h⁻¹ : Matrix.SpecialLinearGroup (Fin n) R) :
      Matrix (Fin n) (Fin n) R) - 1) i j ∈ I ^ 2 := by
  sorry

end OMA.S_mo_144535
