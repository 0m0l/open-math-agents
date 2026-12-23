import Mathlib

/-!
# Existence or construction of a sequence of orthogonal matrices with three properties

Source: https://mathoverflow.net/questions/225395
Credit: @marcusbuffett
-/

namespace OMA.S_mo_225395

open scoped BigOperators

/-- The squared norm of row `i` restricted to columns after the first `k` columns. -/
noncomputable def tailNormSq {m : ℕ} (T : Matrix (Fin m) (Fin m) ℝ)
    (k : ℕ) (i : Fin m) : ℝ :=
  ∑ j : Fin m, if k ≤ j.val then (T i j)^2 else 0

/-- Both row selections retain the order of the original rows and use the same tail columns. -/
def tailRowsDistinct {m : ℕ} (T : Matrix (Fin m) (Fin m) ℝ) (k : ℕ) (α : ℝ) : Prop :=
  ∀ β : ℝ, 0 < β → β < α →
    ∀ g h : Fin ⌊β * (m : ℝ)⌋₊ → Fin m,
      StrictMono g → StrictMono h → (∀ i, (g i).val < k) → (∀ i, k ≤ (h i).val) →
      ¬ (∀ i (j : Fin m), k ≤ j.val → T (g i) j = T (h i) j) ∧
      ¬ (∀ i (j : Fin m), k ≤ j.val → T (g i) j = -T (h i) j)

theorem main :
    ∀ ε α : ℝ, ε ∈ Set.Ioo 0 1 → α ∈ Set.Ioo 0 1 →
      ∃ N : ℕ, ∀ m : ℕ, N ≤ m → 8 ≤ m → Even m →
        ∃ T : Matrix (Fin m) (Fin m) ℝ,
          T.transpose * T = 1 ∧
          (∀ i j : Fin m, i ≤ j → T i j ≠ 0) ∧
          (let k := ⌊α * (m : ℝ)⌋₊
           (∃ i : Fin m, k ≤ i.val ∧ ε ≤ tailNormSq T k i ∧
              tailNormSq T k i ≤ 1 - ε ∧
              (∀ r : Fin m, k ≤ r.val → tailNormSq T k i ≤ tailNormSq T k r)) ∧
            tailRowsDistinct T k α) := by
  sorry

end OMA.S_mo_225395
