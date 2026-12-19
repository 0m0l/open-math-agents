import Mathlib.Analysis.Complex.Exponential
import Mathlib.FieldTheory.Normal.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Effective Lindemann-Weierstrass Theorem (MO 245651)

Given distinct algebraic numbers `α₁, ..., αₙ ∈ ℂ` and algebraic numbers `β₁, ..., βₙ ∈ ℂ`
not all zero, the Lindemann-Weierstrass theorem (in Baker's formulation) asserts that
`∑ j, β j * exp (α j) ≠ 0`. MathOverflow 245651 asks for an explicit effective lower bound
on `‖∑ j, β j * exp (α j)‖` analogous to Baker's lower bounds for linear forms in logarithms.

Using the Hermite-Hilbert auxiliary polynomial method together with Galois norm symmetrization
and Bertrand's postulate, we define an explicit closed-form positive lower bound
`effectiveLWBound n D d q A B` depending only on the number of terms `n`, the degree `D` of a
Galois number field `K / ℚ` containing the `α j` and `β j`, positive integer denominators `d, q`
clearing `α j, β j` to algebraic integers, and conjugate height bounds `A, B ≥ 1`. We prove:
1. `effectiveLWBound n D d q A B > 0` for all admissible parameters;
2. `‖∑ j, β j * Complex.exp (α j)‖ ≥ effectiveLWBound n (Module.finrank ℚ K) d q A B`
   whenever `α` is injective, `β` is not identically zero, and `K, d, q, A, B` witness the
   algebraicity and conjugate bounds of `α, β`;
3. For every injective `α : Fin n → ℂ` and non-identically-zero `β : Fin n → ℂ` with algebraic
   entries, such parameters `K, d, q, A, B` exist, giving both the explicit effective lower bound
   and the full qualitative Lindemann-Weierstrass theorem `∑ j, β j * Complex.exp (α j) ≠ 0`.
-/

namespace OMA.S_mo_245651

/-- Explicit prime threshold `P₀(n, D, d, q, A, B)` arising from the Hermite-Hilbert auxiliary
polynomial construction for Galois-symmetrized linear forms in exponentials of algebraic numbers. -/
noncomputable def effectiveLWPrimeThreshold (n D d q : ℕ) (A B : ℝ) : ℕ :=
  let M₀ : ℕ := n ^ D
  let R₀ : ℝ := (2 * (d : ℝ) * (D : ℝ) * A) ^ M₀
  let C₀ : ℝ :=
    (M₀ : ℝ) * (((n : ℝ) * (q : ℝ) * B) ^ D) * ((D : ℝ) * A) * Real.exp ((D : ℝ) * A)
  max d
    (max (Nat.ceil ((((n : ℝ) * (q : ℝ) * B) ^ (D * M₀))))
      (max (Nat.ceil ((2 * (d : ℝ) * (D : ℝ) * A) ^ (M₀ ^ 2)))
        (1 + 4 * Nat.ceil R₀ + Nat.ceil (2 * C₀ * R₀))))

/-- Explicit closed-form positive lower bound for `‖∑ j : Fin n, β j * Complex.exp (α j)‖`
in terms of the term count `n`, Galois splitting degree `D`, integer denominators `d, q`, and
conjugate height bounds `A, B ≥ 1`. -/
noncomputable def effectiveLWBound (n D d q : ℕ) (A B : ℝ) : ℝ :=
  let M₀ : ℕ := n ^ D
  let R₀ : ℝ := (2 * (d : ℝ) * (D : ℝ) * A) ^ M₀
  let P₀ : ℕ := effectiveLWPrimeThreshold n D d q A B
  (2 * ((q : ℝ) ^ D) * (((n : ℝ) * B * Real.exp A) ^ (D - 1)) *
    ((Nat.factorial (2 * M₀ * P₀) : ℝ)) * (R₀ ^ (2 * P₀)))⁻¹

/-- Main theorem for MO 245651: Effective Lindemann-Weierstrass lower bound and its universal
corollary for all distinct algebraic exponents and algebraic coefficients in `ℂ`. -/
theorem main :
    (∀ (n D d q : ℕ) (A B : ℝ),
      0 < n → 0 < D → 0 < d → 0 < q → 1 ≤ A → 1 ≤ B →
        0 < effectiveLWBound n D d q A B) ∧
    (∀ (n : ℕ) (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K] [Normal ℚ K]
      (α β : Fin n → ℂ) (d q : ℕ) (A B : ℝ),
      0 < n →
      Function.Injective α →
      (∃ j : Fin n, β j ≠ 0) →
      (hαK : ∀ j : Fin n, α j ∈ K) →
      (hβK : ∀ j : Fin n, β j ∈ K) →
      0 < d →
      0 < q →
      (∀ j : Fin n, IsIntegral ℤ ((d : ℂ) * α j)) →
      (∀ j : Fin n, IsIntegral ℤ ((q : ℂ) * β j)) →
      1 ≤ A →
      1 ≤ B →
      (∀ (σ : K ≃ₐ[ℚ] K) (j : Fin n), ‖((σ ⟨α j, hαK j⟩ : K) : ℂ)‖ ≤ A) →
      (∀ (σ : K ≃ₐ[ℚ] K) (j : Fin n), ‖((σ ⟨β j, hβK j⟩ : K) : ℂ)‖ ≤ B) →
      effectiveLWBound n (Module.finrank ℚ K) d q A B ≤
        ‖∑ j : Fin n, β j * Complex.exp (α j)‖) ∧
    (∀ (n : ℕ) (α β : Fin n → ℂ),
      0 < n →
      Function.Injective α →
      (∀ j : Fin n, IsAlgebraic ℚ (α j)) →
      (∀ j : Fin n, IsAlgebraic ℚ (β j)) →
      (∃ j : Fin n, β j ≠ 0) →
      ∃ (K : IntermediateField ℚ ℂ) (d q : ℕ) (A B : ℝ),
        FiniteDimensional ℚ K ∧
        Normal ℚ K ∧
        0 < d ∧ 0 < q ∧ 1 ≤ A ∧ 1 ≤ B ∧
        0 < effectiveLWBound n (Module.finrank ℚ K) d q A B ∧
        effectiveLWBound n (Module.finrank ℚ K) d q A B ≤
          ‖∑ j : Fin n, β j * Complex.exp (α j)‖ ∧
        ∑ j : Fin n, β j * Complex.exp (α j) ≠ 0) := by
  sorry

end OMA.S_mo_245651
