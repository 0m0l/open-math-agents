import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Analysis.Real.Sqrt

open Matrix
open scoped BigOperators

namespace OMA.S_mo_313509

abbrev Index (n : ℕ) := ZMod (n+1)
abbrev Register (n : ℕ) := ZMod 2 × Index n

/-- The unnormalized joint amplitude after the two local phase oracles. -/
def phased {n : ℕ} (x y : Register n → ℝ) : Matrix (Register n) (Register n) ℝ :=
  diagonal fun a => x a * y a

/-- The normalized joint amplitude matrix of the two messages. -/
noncomputable def message {n : ℕ} (x y : Register n → ℝ) : Matrix (Register n) (Register n) ℝ :=
  (1 / Real.sqrt (2 * (n+1 : ℝ))) • phased x y

/-- A reversible subtraction of the first register from the second. -/
def erase (n : ℕ) : (Register n × Register n) ≃ (Register n × Register n) where
  toFun a := (a.1, a.2 - a.1)
  invFun a := (a.1, a.2 + a.1)
  left_inv := by rintro ⟨a,b⟩; simp
  right_inv := by rintro ⟨a,b⟩; simp

def branch {n : ℕ} (x y : Register n → ℝ) (b : ZMod 2) : Index n → ℝ :=
  fun i => x (b,i) * y (b,i)

/-- The lifted forrelation when the referee uses the normalized binary Hadamard matrix. -/
noncomputable def correlation {n : ℕ} (H : Matrix (Index n) (Index n) ℝ)
    (x y : Register n → ℝ) : ℝ :=
  (∑ i, branch x y 0 i * (H *ᵥ branch x y 1) i) / (n+1 : ℝ)

/-- A referee outcome weight after controlled \(H\) and a Hadamard on the control. -/
noncomputable def weight {n : ℕ} (H : Matrix (Index n) (Index n) ℝ)
    (x y : Register n → ℝ) (sign : ℝ) : ℝ :=
  (∑ i, (branch x y 0 i + sign * (H *ᵥ branch x y 1) i)^2) / (4 * (n+1 : ℝ))

def maskedDistance {n : ℕ} (x y mask : Index n → ZMod 2) (σ : Index n ≃ Index n) : ℕ :=
  (Finset.univ.filter fun i => x i + mask i ≠ y (σ i)).card

/-- The squared overlap of the product phase messages with one masked permutation vector. -/
noncomputable def bareWeight {n : ℕ} (x y mask : Index n → ZMod 2)
    (σ : Index n ≃ Index n) : ℝ :=
  (∑ i, if x i + mask i = y (σ i) then (1 : ℝ) else -1)^2 / (n+1 : ℝ)^3

/--
The entangled simultaneous protocol of Girish–Raz–Tal has maximally mixed
individual messages and a normalized referee output whose bias is the lifted
forrelation. The one-copy identities hold for any real orthogonal \(H\).
The bare protocol of Gavinsky uses product messages instead. Its outcome
weight is the squared centered Hamming distance, with maximum possible
weight \(1/N\) for a single masked permutation of \(N\) coordinates.
These finite-amplitude identities apply to the two separations relevant to
MathOverflow 313509.
-/
theorem main :
    (∀ (n : ℕ) (H : Matrix (Index n) (Index n) ℝ) (x y : Register n → ℝ),
      Hᵀ * H = 1 → (∀ a, (x a)^2 = 1) → (∀ a, (y a)^2 = 1) →
      (message x y * (message x y)ᵀ = (1 / (2 * (n+1 : ℝ))) • 1 ∧
        (message x y)ᵀ * message x y = (1 / (2 * (n+1 : ℝ))) • 1) ∧
      (∀ a b, let p := (erase n).symm (a,b)
        phased x y p.1 p.2 = if b = 0 then x a*y a else 0) ∧
      0 ≤ weight H x y 1 ∧ 0 ≤ weight H x y (-1) ∧
      weight H x y 1 + weight H x y (-1) = 1 ∧
      weight H x y 1 - weight H x y (-1) = correlation H x y) ∧
    (∀ (n : ℕ) (x y mask : Index n → ZMod 2) (σ : Index n ≃ Index n),
      bareWeight x y mask σ =
        ((n+1 : ℝ) - 2 * (maskedDistance x y mask σ : ℝ))^2 / (n+1 : ℝ)^3 ∧
      bareWeight x y mask σ ≤ 1 / (n+1 : ℝ)) := by
  sorry

end OMA.S_mo_313509
