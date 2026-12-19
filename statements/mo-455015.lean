import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.Field.Rat

/-!
# Problem mo-455015: Klyachko-type inequalities for shifted Schur structure constants

References:
- MathOverflow 455015: Klyachko-type inequalities for shifted Schur structure constants.
- A. Okounkov and G. Olshanski, "Shifted Schur functions", St. Petersburg Math. J. 9
  (1998), 239-300.

For any number of variables `n : ℕ` and partition `μ : Fin n → ℕ` (`μ₀ ≥ μ₁ ≥ ... ≥ μ_{n-1}`),
the Okounkov-Olshanski shifted Schur function is defined from first principles by the
falling-factorial alternant ratio
$$s^*_\mu(x_1, \dots, x_n) =
  \frac{\det[(x_i + n - 1 - i \downarrow \mu_j + n - 1 - j)]_{i,j}}
       {\prod_{i < j} ((x_i + n - 1 - i) - (x_j + n - 1 - j))}.$$

We formalize from first principles:
1. General `n`-variable Okounkov-Olshanski vanishing and diagonal positivity:
   `s^*_μ(λ) = 0` whenever `μ ⊈ λ`, and `s^*_μ(μ) > 0` for every partition `μ`.
2. General `n`-variable shifted Littlewood-Richardson containment and uniqueness:
   whenever `s^*_μ · s^*_ν = ∑_{ρ ∈ S} c_ρ s^*_ρ` holds on partitions, the coefficients
   `c_ρ` are unique and every `ρ ∈ S` with `c_ρ ≠ 0` satisfies the Klyachko lower bounds
   `μ ⊆ ρ`, `ν ⊆ ρ`, and `max(|μ|, |ν|) ≤ |ρ|`.
3. Universal `n = 2` shifted Pieri rule for all partitions `(a, b)` (`b ≤ a`), showing
   exact recovery of the classical top-degree terms and universal strict relaxation of
   classical Klyachko degree equality (`c^{(a,b)}_{(1,0),(a,b)} = a + b > 0` for `a + b ≥ 1`).
4. Explicit non-Pieri `n = 2` shifted LR expansions (`s^*_{(1,1)}^2`, `s^*_{(2,0)} s^*_{(1,1)}`,
   `s^*_{(2,0)}^2`), whose exact supports match the `n = 2` shifted Klyachko polytope
   `IsKlyachkoShifted2` if and only if.
-/

namespace OMA.S_mo_455015

/-- Falling factorial `(x ↓ k) = x (x - 1) ⋯ (x - k + 1)` over `ℚ`. -/
def fall (x : ℚ) : ℕ → ℚ
  | 0 => 1
  | k + 1 => fall x k * (x - (k : ℚ))

/-- A partition of length at most `n` is a non-increasing function `Fin n → ℕ`. -/
def IsPartition (n : ℕ) (μ : Fin n → ℕ) : Prop :=
  ∀ i j : Fin n, i ≤ j → μ j ≤ μ i

/-- Size `|μ| = ∑ i, μ i` of a partition. -/
def partSize {n : ℕ} (μ : Fin n → ℕ) : ℕ :=
  ∑ i : Fin n, μ i

/-- Young-diagram containment `μ ⊆ λ` (`μ i ≤ λ i` for all `i`). -/
def PartLe {n : ℕ} (μ lam : Fin n → ℕ) : Prop :=
  ∀ i : Fin n, μ i ≤ lam i

/-- The `n × n` Okounkov-Olshanski shifted alternant matrix
`[(x_i + n - 1 - i ↓ μ_j + n - 1 - j)]`. -/
def altMat (n : ℕ) (μ : Fin n → ℕ) (x : Fin n → ℚ) : Matrix (Fin n) (Fin n) ℚ :=
  Matrix.of fun i j =>
    fall (x i + ((n - 1 - i.1 : ℕ) : ℚ)) (μ j + (n - 1 - j.1))

/-- The shifted Vandermonde denominator `∏_{i < j} ((x_i + n - 1 - i) - (x_j + n - 1 - j))`. -/
def vandProd (n : ℕ) (x : Fin n → ℚ) : ℚ :=
  ∏ i : Fin n, ∏ j : Fin n,
    if i < j then
      (x i + ((n - 1 - i.1 : ℕ) : ℚ)) - (x j + ((n - 1 - j.1 : ℕ) : ℚ))
    else 1

/-- The Okounkov-Olshanski shifted Schur function `s^*_μ(x)`. -/
def shiftedSchur (n : ℕ) (μ : Fin n → ℕ) (x : Fin n → ℚ) : ℚ :=
  (altMat n μ x).det / vandProd n x

/-- Rational evaluation vector corresponding to a partition `λ : Fin n → ℕ`. -/
def partEval {n : ℕ} (lam : Fin n → ℕ) : Fin n → ℚ :=
  fun i => (lam i : ℚ)

/-- Two-row partition `(a, b)` as a function `Fin 2 → ℕ`. -/
def pairPart (a b : ℕ) : Fin 2 → ℕ :=
  fun i => if i.1 = 0 then a else b

/-- The shifted Klyachko polytope inequalities for `n = 2` partitions `μ, ν, λ`. -/
def IsKlyachkoShifted2 (μ ν lam : ℕ × ℕ) : Prop :=
  μ.1 ≤ lam.1 ∧ μ.2 ≤ lam.2 ∧
  ν.1 ≤ lam.1 ∧ ν.2 ≤ lam.2 ∧
  lam.1 ≤ μ.1 + ν.1 ∧
  lam.2 ≤ μ.1 + ν.2 ∧
  lam.2 ≤ μ.2 + ν.1 ∧
  lam.1 + lam.2 ≤ μ.1 + μ.2 + ν.1 + ν.2

/-- Main theorem for `mo-455015`:
1. General `n`-variable vanishing (`μ ⊈ λ → s^*_μ(λ) = 0`) and diagonal positivity
   (`0 < s^*_μ(μ)`).
2. General `n`-variable shifted LR containment (`c_ρ ≠ 0 → μ ⊆ ρ ∧ ν ⊆ ρ`) and uniqueness.
3. Universal `n = 2` shifted Pieri rule and universal lower-degree relaxation of classical
   Klyachko degree equality.
4. Exact non-Pieri `n = 2` shifted LR expansions matching the `IsKlyachkoShifted2` support. -/
theorem main :
    -- (1) General n-variable vanishing and diagonal positivity
    (∀ (n : ℕ) (μ lam : Fin n → ℕ),
      IsPartition n μ → IsPartition n lam →
      (¬ PartLe μ lam → shiftedSchur n μ (partEval lam) = 0) ∧
      0 < shiftedSchur n μ (partEval μ)) ∧
    -- (2) General n-variable shifted LR containment and uniqueness
    (∀ (n : ℕ) (μ ν : Fin n → ℕ) (S : Finset (Fin n → ℕ)) (c : (Fin n → ℕ) → ℚ),
      IsPartition n μ → IsPartition n ν →
      (∀ ρ ∈ S, IsPartition n ρ) →
      (∀ lam : Fin n → ℕ, IsPartition n lam →
        shiftedSchur n μ (partEval lam) * shiftedSchur n ν (partEval lam) =
          ∑ ρ ∈ S, c ρ * shiftedSchur n ρ (partEval lam)) →
      (∀ ρ ∈ S, c ρ ≠ 0 →
        PartLe μ ρ ∧ PartLe ν ρ ∧ max (partSize μ) (partSize ν) ≤ partSize ρ) ∧
      (∀ c' : (Fin n → ℕ) → ℚ,
        (∀ lam : Fin n → ℕ, IsPartition n lam →
          shiftedSchur n μ (partEval lam) * shiftedSchur n ν (partEval lam) =
            ∑ ρ ∈ S, c' ρ * shiftedSchur n ρ (partEval lam)) →
        ∀ ρ ∈ S, c' ρ = c ρ)) ∧
    -- (3) Universal n = 2 shifted Pieri rule and Klyachko degree-equality relaxation
    ((∀ x : Fin 2 → ℚ, x 0 + 1 ≠ x 1 →
        shiftedSchur 2 (pairPart 1 0) x = x 0 + x 1) ∧
     (∀ (a b : ℕ), b ≤ a →
        (∀ x : Fin 2 → ℚ, x 0 + 1 ≠ x 1 →
          shiftedSchur 2 (pairPart 1 0) x * shiftedSchur 2 (pairPart a b) x =
            ((a + b : ℕ) : ℚ) * shiftedSchur 2 (pairPart a b) x +
            shiftedSchur 2 (pairPart (a + 1) b) x +
            (if b < a then shiftedSchur 2 (pairPart a (b + 1)) x else 0)) ∧
        IsKlyachkoShifted2 (1, 0) (a, b) (a + 1, b) ∧
        (b < a → IsKlyachkoShifted2 (1, 0) (a, b) (a, b + 1)) ∧
        (1 ≤ a + b → IsKlyachkoShifted2 (1, 0) (a, b) (a, b) ∧
          a + b < (1 + 0) + (a + b)))) ∧
    -- (4) Exact non-Pieri n = 2 shifted LR expansions and exact shifted Klyachko supports
    ((∀ x : Fin 2 → ℚ, x 0 + 1 ≠ x 1 →
        shiftedSchur 2 (pairPart 1 1) x * shiftedSchur 2 (pairPart 1 1) x =
          2 * shiftedSchur 2 (pairPart 1 1) x +
          shiftedSchur 2 (pairPart 2 1) x +
          shiftedSchur 2 (pairPart 2 2) x) ∧
     (∀ l₁ l₂ : ℕ, l₂ ≤ l₁ →
        (IsKlyachkoShifted2 (1, 1) (1, 1) (l₁, l₂) ↔
          (l₁, l₂) = (1, 1) ∨ (l₁, l₂) = (2, 1) ∨ (l₁, l₂) = (2, 2))) ∧
     (∀ x : Fin 2 → ℚ, x 0 + 1 ≠ x 1 →
        shiftedSchur 2 (pairPart 2 0) x * shiftedSchur 2 (pairPart 1 1) x =
          3 * shiftedSchur 2 (pairPart 2 1) x +
          shiftedSchur 2 (pairPart 3 1) x) ∧
     (∀ l₁ l₂ : ℕ, l₂ ≤ l₁ →
        (IsKlyachkoShifted2 (2, 0) (1, 1) (l₁, l₂) ↔
          (l₁, l₂) = (2, 1) ∨ (l₁, l₂) = (3, 1))) ∧
     (∀ x : Fin 2 → ℚ, x 0 + 1 ≠ x 1 →
        shiftedSchur 2 (pairPart 2 0) x * shiftedSchur 2 (pairPart 2 0) x =
          2 * shiftedSchur 2 (pairPart 2 0) x +
          shiftedSchur 2 (pairPart 2 1) x +
          4 * shiftedSchur 2 (pairPart 3 0) x +
          shiftedSchur 2 (pairPart 2 2) x +
          shiftedSchur 2 (pairPart 3 1) x +
          shiftedSchur 2 (pairPart 4 0) x) ∧
     (∀ l₁ l₂ : ℕ, l₂ ≤ l₁ →
        (IsKlyachkoShifted2 (2, 0) (2, 0) (l₁, l₂) ↔
          (l₁, l₂) = (2, 0) ∨ (l₁, l₂) = (2, 1) ∨ (l₁, l₂) = (3, 0) ∨
          (l₁, l₂) = (2, 2) ∨ (l₁, l₂) = (3, 1) ∨ (l₁, l₂) = (4, 0)))) := by
  sorry

end OMA.S_mo_455015
