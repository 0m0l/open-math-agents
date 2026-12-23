import OMAReductions.R_Transcendental_pi_pow_exp_transcendental_R1

-- Reduction Transcendental.pi_pow_exp_transcendental.R1.H2.R1 of step Transcendental.pi_pow_exp_transcendental.R1.H2
-- Credit: @Oceanswave

/-!
# Integer-Polynomial Algebraic-Independence Reduction of Schanuel's Conjecture (`n = 3`)

Eliminates `LinearIndependent ℚ`, `Cardinal`, `Algebra.trdeg`, and `IntermediateField.adjoin`
from `OMA.R_Transcendental_pi_pow_exp_transcendental_R1.H2` (Schanuel's conjecture for `n = 3`),
reducing it to the concrete existence of three indices in `Fin 6` whose coordinates in
`(z 0, z 1, z 2, exp (z 0), exp (z 1), exp (z 2))` satisfy no nonzero integer polynomial relation
in `MvPolynomial (Fin 3) ℤ`:

* `H1`: **Integer-Linearity & Denominator-Clearing Bridge** —
  1. `LinearIndependent ℚ z` implies integer linear independence
     `∀ c : Fin 3 → ℤ, ∑ i, (c i : ℂ) * z i = 0 → ∀ i, c i = 0`.
  2. Clearing denominators in `MvPolynomial (Fin 3) ℚ` upgrades non-vanishing of all nonzero
     integer polynomials `P : MvPolynomial (Fin 3) ℤ` at `Fin.append z (Complex.exp ∘ z) ∘ f`
     into `AlgebraicIndependent ℚ` inside `IntermediateField.adjoin ℚ (range z ∪ range (exp ∘ z))`,
     hence `((3 : ℕ) : Cardinal) ≤ Algebra.trdeg ℚ (...)` via `AlgebraicIndependent.cardinalMk_le_trdeg`.
* `H2`: **Concrete Integer-Polynomial Core (`n = 3`)** — for every `ℤ`-linearly independent triple
  `z : Fin 3 → ℂ`, there exists `f : Fin 3 → Fin 6` such that no nonzero integer polynomial
  `P : MvPolynomial (Fin 3) ℤ` vanishes at `Fin.append z (Complex.exp ∘ z) ∘ f`.
-/

namespace OMA.R_Transcendental_pi_pow_exp_transcendental_R1_H2_R1

open IntermediateField

/-- Integer-linearity extraction and denominator-clearing transcendence-degree bridge for `n = 3`. -/
def H1 : Prop :=
  (∀ z : Fin 3 → ℂ, LinearIndependent ℚ z →
    ∀ c : Fin 3 → ℤ, (∑ i : Fin 3, (c i : ℂ) * z i) = 0 → ∀ i : Fin 3, c i = 0) ∧
  (∀ z : Fin 3 → ℂ,
    (∃ f : Fin 3 → Fin 6, ∀ P : MvPolynomial (Fin 3) ℤ,
      MvPolynomial.aeval (Fin.append z (Complex.exp ∘ z) ∘ f) P = 0 → P = 0) →
    ((3 : ℕ) : Cardinal) ≤
      Algebra.trdeg ℚ (adjoin ℚ (Set.range z ∪ Set.range (Complex.exp ∘ z))))

/-- Concrete integer-polynomial form of Schanuel's conjecture for `n = 3`. -/
def H2 : Prop :=
  ∀ z : Fin 3 → ℂ,
    (∀ c : Fin 3 → ℤ, (∑ i : Fin 3, (c i : ℂ) * z i) = 0 → ∀ i : Fin 3, c i = 0) →
    ∃ f : Fin 3 → Fin 6, ∀ P : MvPolynomial (Fin 3) ℤ,
      MvPolynomial.aeval (Fin.append z (Complex.exp ∘ z) ∘ f) P = 0 → P = 0

theorem main : H1 → H2 → OMA.R_Transcendental_pi_pow_exp_transcendental_R1.H2 := by
  intro h1 h2 z hz
  obtain ⟨hlinZ, htrdeg⟩ := h1
  exact htrdeg z (h2 z (hlinZ z hz))

end OMA.R_Transcendental_pi_pow_exp_transcendental_R1_H2_R1
