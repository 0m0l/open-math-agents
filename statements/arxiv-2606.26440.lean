import Mathlib

/-!
Conjecture 1.7, function-field assertion, of https://arxiv.org/abs/2606.26440.
The sums are over monic irreducible polynomials. A degree-<n representative
of a residue class modulo a monic degree-n polynomial has residue at infinity
equal to its coefficient of degree n-1. The residue symbol is the character
of its norm, computed by the resultant with the monic polynomial.
The asserted exponential growth is expressed in magnitude.
-/

open Polynomial Filter
open scoped BigOperators Topology

namespace OMA.S_arxiv_2606_26440

variable {F : Type*} [Field F] [Fintype F]

noncomputable def monicPolynomial (n : ℕ) (v : Fin n → F) : F[X] := by
  classical
  exact X ^ n + ofFn n v

noncomputable def gauss (χ : F →*₀ ℂ) (ψ : F → ℂ) (n : ℕ) (v : Fin n → F) : ℂ := by
  classical
  exact ∑ a : Fin n → F,
    ψ ((ofFn n a).coeff (n - 1)) * χ ((monicPolynomial n v).resultant (ofFn n a))

noncomputable def primeSum (χ : F →*₀ ℂ) (ψ : F → ℂ) (n : ℕ) : ℂ := by
  classical
  exact ∑ v : Fin n → F, if Irreducible (monicPolynomial n v) then gauss χ ψ n v else 0

def HasOrder (χ : F →*₀ ℂ) (o : ℕ) : Prop :=
  (∀ a ≠ 0, χ a ^ o = 1) ∧ ∀ j, 0 < j → j < o → ∃ a ≠ 0, χ a ^ j ≠ 1

noncomputable def additiveCharacter (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) F]
    (a : F) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * ((Algebra.trace (ZMod p) F a).val : ℂ) / p)

theorem main : ∀ {F : Type} [Field F] [Fintype F]
    (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) F], Odd p →
    ∀ (χ : F →*₀ ℂ) (ℓ k : ℕ), ℓ.Prime → 0 < k →
    (HasOrder χ (ℓ ^ k) ∨ Odd ℓ ∧ HasOrder χ (2 * ℓ ^ k)) →
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
      ∀ᶠ n in atTop,
        ‖primeSum χ (additiveCharacter p) n‖ /
          (Fintype.card F : ℝ) ^ ((n : ℝ) / 2) =
        (Fintype.card F : ℝ) ^ ((1 / 2 + 1 / (ℓ : ℝ) ^ k + ε n) * n) := by
  sorry

end OMA.S_arxiv_2606_26440
