import Mathlib

/-!
# Correcting the displayed formula for four-line Latin rectangles
Source: https://mathoverflow.net/questions/41345

The asker requests a correction of the factorial in the displayed formula for the
number of four-line Latin rectangles. In the inner sum the factorial belongs in the
denominator, and a term is zero when there are too few symbols for its distinct blocks.
The table indexes the same fifteen column partitions using their multiplicities.
The left side counts arrays with injective rows and columns, with fixed row, column,
and symbol labels. The identity includes the case k = n highlighted in the post.
The page discusses gamma-function cancellation and gives no working correction.
-/

namespace OMA.S_mo_41345

open scoped BigOperators

abbrev Counts (k : ℕ) := Fin 15 → Fin (k + 1)

def alpha {k : ℕ} (c : Counts k) : ℕ := (c 0).val

def beta {k : ℕ} (c : Counts k) (i : Fin 6) : ℕ :=
  (c ⟨i.val + 1, by omega⟩).val

def gamma {k : ℕ} (c : Counts k) (i : Fin 3) : ℕ :=
  (c ⟨i.val + 7, by omega⟩).val

def delta {k : ℕ} (c : Counts k) (i : Fin 4) : ℕ :=
  (c ⟨i.val + 10, by omega⟩).val

def epsilon {k : ℕ} (c : Counts k) : ℕ := (c 14).val

def singletonPairs : Fin 4 → Finset (Fin 6) :=
  ![{3, 4, 5}, {1, 2, 5}, {0, 2, 4}, {0, 1, 3}]

def firstPairs : Fin 3 → Fin 6 := ![0, 1, 2]

def secondPairs : Fin 3 → Fin 6 := ![5, 4, 3]

def rowFactor (n k : ℕ) (c : Counts k) : ℕ :=
  ∏ i : Fin 4, (n - k + alpha c + (∑ j ∈ singletonPairs i, beta c j) + delta c i).factorial

def innerFactor (n k : ℕ) (c : Counts k) : ℚ :=
  ∑ theta : Fin 3 → Fin (k + 1),
    let q₀ := (∑ i, beta c i) + 2 * (∑ i, gamma c i) + (∑ i, delta c i) + epsilon c
    let matched := ∑ i, (theta i).val
    if matched ≤ q₀ ∧ q₀ - matched ≤ n then
      (∏ i : Fin 3,
        ((beta c (firstPairs i) + gamma c i).choose (theta i).val : ℚ) *
          ((beta c (secondPairs i) + gamma c i).choose (theta i).val : ℚ) *
          ((theta i).val.factorial : ℚ)) / ((n - (q₀ - matched)).factorial : ℚ)
    else 0

def correctedCount (n k : ℕ) : ℚ :=
  ((n.factorial : ℚ) * (k.factorial : ℚ) / ((n - k).factorial : ℚ) ^ 4) *
    ∑ c : Counts k,
      if (∑ j : Fin 15, (c j).val) = k then
        ((-1 : ℚ) ^ ((∑ i, beta c i) + epsilon c) *
          (2 : ℚ) ^ (∑ i, delta c i) * (6 : ℚ) ^ epsilon c) /
          (∏ j : Fin 15, ((c j).val.factorial : ℚ)) *
            innerFactor n k c * (rowFactor n k c : ℚ)
      else 0

def latinRectangles (n k : ℕ) : Finset (Fin 4 → Fin k → Fin n) :=
  Finset.univ.filter fun A =>
    (∀ i, Function.Injective (A i)) ∧ (∀ j, Function.Injective (fun i => A i j))

theorem main :
    ∀ n k : ℕ, k ≤ n → ((latinRectangles n k).card : ℚ) = correctedCount n k := by
  sorry

end OMA.S_mo_41345
