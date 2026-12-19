import Mathlib.Data.Int.Basic
import Mathlib.Data.Fin.Basic

/-!
# Determinant shifts for rational Littlewood–Richardson multiplicities

Source: https://mathoverflow.net/questions/272454
Credit: @kent234535

The weights of rational GL(n) representations are weakly decreasing
integer vectors. In the integer hive model for their Littlewood–Richardson
multiplicities, the boundary increments α and β along two sides have
combined increment γ along the third. The corners are (0,0), (n,n), and
(0,n). We fix the first corner at zero and take values outside the triangle
to be zero so they do not contribute to the count.

The shift of α by a, of β by b, and of γ by a+b corresponds to twisting the
three representations by the determinant powers a, b, and a+b. The first
clause gives the explicit combinatorial invariance. The second transfers
the polynomial saturation statement from the question, which is the
hypothesis for nonnegative dominant weights, to all dominant integer weights.
The identification of multiplicities with integer hives is the usual
Knutson–Tao hive rule.
-/

namespace OMA.S_mo_272454

abbrev Weight (n : ℕ) := Fin n → ℤ
abbrev Grid := ℕ → ℕ → ℤ

def addWeight {n : ℕ} (w : Weight n) (c : ℤ) : Weight n := fun i => w i + c

def scaleWeight {n : ℕ} (w : Weight n) (k : ℕ) : Weight n := fun i => (k : ℤ) * w i

def dominant {n : ℕ} (w : Weight n) : Prop := ∀ i j, i ≤ j → w j ≤ w i

structure IsHive {n : ℕ} (α β γ : Weight n) (h : Grid) : Prop where
  origin : h 0 0 = 0
  outside : ∀ x y, ¬ (x ≤ y ∧ y ≤ n) → h x y = 0
  first : ∀ x y, x + 1 ≤ y → y + 1 ≤ n →
    h (x + 1) y + h x (y + 1) ≤ h x y + h (x + 1) (y + 1)
  second : ∀ x y, x + 1 ≤ y → y + 1 ≤ n →
    h x y + h (x + 2) (y + 1) ≤ h (x + 1) y + h (x + 1) (y + 1)
  third : ∀ x y, x ≤ y → y + 2 ≤ n →
    h x y + h (x + 1) (y + 2) ≤ h x (y + 1) + h (x + 1) (y + 1)
  edgeA : ∀ i : Fin n, h (i.val + 1) (i.val + 1) - h i.val i.val = α i
  edgeB : ∀ i : Fin n, h (n - (i.val + 1)) n - h (n - i.val) n = β i
  edgeC : ∀ i : Fin n, h 0 (i.val + 1) - h 0 i.val = γ i

abbrev Hive {n : ℕ} (α β γ : Weight n) := {h : Grid // IsHive α β γ h}

def Saturates {n : ℕ} (α β γ : Weight n) (k : ℕ) : Prop :=
  Nonempty (Hive α β γ) ↔
    Nonempty (Hive (scaleWeight α k) (scaleWeight β k) (scaleWeight γ k))

theorem main :
    (∀ (n : ℕ) (α β γ : Weight n) (a b : ℤ),
      Nonempty (Hive α β γ ≃ Hive (addWeight α a) (addWeight β b) (addWeight γ (a + b)))) ∧
    (∀ (n k : ℕ), 0 < k →
      (∀ α β γ : Weight n, dominant α → dominant β → dominant γ →
        (∀ i, 0 ≤ α i) → (∀ i, 0 ≤ β i) → (∀ i, 0 ≤ γ i) → Saturates α β γ k) →
      ∀ α β γ : Weight n, dominant α → dominant β → dominant γ → Saturates α β γ k) := by
  sorry

end OMA.S_mo_272454
