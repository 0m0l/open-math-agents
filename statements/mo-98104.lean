import Mathlib

/-!
# Rosenberg's proof of Bass-Heller-Swan

Source: https://mathoverflow.net/questions/98104
Credit: @yhay81

In the proof of the Bass–Heller–Swan theorem, Higman's trick puts every
element of the cokernel of `Φ : K_0(R) ⊕ K_1(R) → K_1(R[t, t⁻¹])` in the form
`[1 + (P + N)(t - 1)]` for commuting matrices `P, N` with `P` idempotent and
`N` nilpotent. The question notes that `([1 + P N t], [1 + (1 - P) N t⁻¹])` is
not a preimage under `α : NK_1^+(R) ⊕ NK_1^-(R) → coker(Φ)`, and proposes a
corrected preimage (with `P` and `1 - P` swapped relative to
`1 + (P + N)(t - 1)`).

This statement formalizes the exact corrected factorization showing that
`1 + (P + N)(t - 1)` splits as a product of:
- `1 - P + P t` (a unit representing `[P]` from `K_0`),
- `u₁ u₂ = (1 + P N)(1 - (1 - P) N)` (a unit in `R`, representing an element
  from `K_1(R)`),
- `1 + u₂⁻¹ (1 - P) N t` (with `u₂⁻¹ (1 - P) N` nilpotent in `R`), and
- `1 - u₁⁻¹ P N t⁻¹` (with `-u₁⁻¹ P N` nilpotent in `R`),
for any ring homomorphism `f : R →+* S` and unit `t : Sˣ` commuting with the
image of `f` (in particular, `M_n(R) → M_n(R[t, t⁻¹])`).

Not stated here: Higman's trick, the definition of `K_0`, `K_1`, `NK_1^±`, the
injectivity of `α`, or the full Bass–Heller–Swan isomorphism.
-/

namespace OMA.S_mo_98104

theorem main :
    ∀ (R S : Type) [Ring R] [Ring S] (f : R →+* S) (t : Sˣ) (P N : R),
      P * P = P →
      Commute P N →
      IsNilpotent N →
      (∀ r : R, Commute (t : S) (f r)) →
      ∃ (u₁ u₂ : Rˣ),
        (u₁ : R) = 1 + P * N ∧
        (u₂ : R) = 1 - (1 - P) * N ∧
        IsNilpotent (((u₂⁻¹ : Rˣ) : R) * (1 - P) * N) ∧
        IsNilpotent (-(((u₁⁻¹ : Rˣ) : R) * P * N)) ∧
        IsUnit (1 - f P + f P * (t : S)) ∧
        1 + f (P + N) * ((t : S) - 1) =
          (1 - f P + f P * (t : S)) *
          f ((u₁ : R) * (u₂ : R)) *
          (1 + f (((u₂⁻¹ : Rˣ) : R) * (1 - P) * N) * (t : S)) *
          (1 - f (((u₁⁻¹ : Rˣ) : R) * P * N) * ((t⁻¹ : Sˣ) : S)) := by
  sorry

end OMA.S_mo_98104
