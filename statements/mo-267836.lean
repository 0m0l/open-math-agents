import Mathlib

/-!
# Tropical RSK for nonnegative real weights

Source: https://mathoverflow.net/questions/267836
Credit: arjun (MathOverflow question); uses tropical RSK growth diagrams.
See https://www.combinatorics.org/ojs/index.php/eljc/article/view/v24i4p6.

The local max, min, and addition rules make sense for real weights.
The resulting shapes are nonnegative and interlace in both directions.
Their first entries give last-passage weights by the usual up-right
path recurrence. The grid and the shape entries are indexed from one.
-/

namespace OMA.S_mo_267836

abbrev Weights := ℕ → ℕ → ℝ
abbrev Shapes := ℕ → ℕ → ℕ → ℝ
abbrev Path (i j : ℕ) := Fin (i + j - 2 + 1) → ℕ × ℕ

def UpRight {i j : ℕ} (p : Path i j) : Prop :=
  p 0 = (1, 1) ∧ p (Fin.last (i + j - 2)) = (i, j) ∧
    ∀ a : Fin (i + j - 2),
      p a.succ = ((p a.castSucc).1 + 1, (p a.castSucc).2) ∨
      p a.succ = ((p a.castSucc).1, (p a.castSucc).2 + 1)

noncomputable def weight {i j : ℕ} (w : Weights) (p : Path i j) : ℝ :=
  ∑ a, w (p a).1 (p a).2

def InGrid (m n i j : ℕ) : Prop := 0 < i ∧ i ≤ m ∧ 0 < j ∧ j ≤ n

def IsTropicalDiagram (m n : ℕ) (w : Weights) (L : Shapes) : Prop :=
  (∀ i j r, i ≤ m → j ≤ n → 0 ≤ L i j r) ∧
  (∀ i j r, i ≤ m → j ≤ n → (r = 0 ∨ min i j < r) → L i j r = 0) ∧
  ∀ i j, InGrid m n i j →
    L i j 1 = w i j + max (L (i - 1) j 1) (L i (j - 1) 1) ∧
    ∀ r : ℕ, 0 < r →
      L i j (r + 1) = max (L (i - 1) j (r + 1)) (L i (j - 1) (r + 1)) +
        min (L (i - 1) j r) (L i (j - 1) r) - L (i - 1) (j - 1) r ∧
      L i j (r + 1) ≤ L (i - 1) j r ∧ L (i - 1) j r ≤ L i j r ∧
      L i j (r + 1) ≤ L i (j - 1) r ∧ L i (j - 1) r ≤ L i j r

theorem main :
    ∀ (m n : ℕ) (w : Weights), (∀ i j, InGrid m n i j → 0 ≤ w i j) →
      ∃ L : Shapes, IsTropicalDiagram m n w L ∧
        ∀ i j, InGrid m n i j →
          (∃ p : Path i j, UpRight p ∧ weight w p = L i j 1) ∧
          (∀ p : Path i j, UpRight p → weight w p ≤ L i j 1) := by
  sorry

end OMA.S_mo_267836
