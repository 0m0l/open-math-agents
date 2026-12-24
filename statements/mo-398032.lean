import Mathlib

/-!
# A representation of a partial order by a slowly changing sequence of linear orders

Source: https://mathoverflow.net/questions/398032
Credit: Sudharsan Rajendiran

Conjecture (posed in the question, verified there by computer for all n ≤ 8): for every n, every
partial order P on [n] and every linear order L₀ ⊇ P on [n], there is a slowly changing cyclic
sequence L₀, L₁, …, L_{k+1} = L₀ of linear orders on [n] with P = ⋂ₘ Lₘ. Slowly changing means:
(1) each Lₘ₊₁ arises from Lₘ by swapping two elements i, j that are adjacent in Lₘ
(equivalently |Lₘ Δ Lₘ₊₁| = 2), and (2) each pair of distinct elements participates in at most
two of these swaps.

Formalization conventions:
* [n] is `Fin n`. A linear order on `Fin n` is encoded by its rank bijection `r : Equiv.Perm (Fin n)`,
  the order being `a ≤ b ↔ r a ≤ r b`. Orders are taken reflexive (non-strict), as is the partial
  order P; the condition |Lₘ Δ Lₘ₊₁| = 2 is the same for strict and non-strict versions.
* The number of steps is `s = k + 1`, with `L 0 = L s = r₀`. We also allow `s = 0` (the one-term
  sequence L₀): without it the claim fails trivially when P = L₀ is itself linear, since any genuine
  swap removes a pair of L₀ from the intersection.
* A swap of i, j adjacent in Lₘ with i before j is `L (m+1) = (Equiv.swap i j).trans (L m)` with
  rank of j equal to rank of i plus one. Step m swaps the pair {i, j} exactly when both i and j
  change rank at step m, which is how condition (2) is counted.
-/

namespace OMA.S_mo_398032

/-- Step `m` of the rank sequence `L` is an adjacent swap: `L (m+1)` is `L m` with two elements
of consecutive rank exchanged. -/
def IsAdjSwapStep {n : ℕ} (L : ℕ → Equiv.Perm (Fin n)) (m : ℕ) : Prop :=
  ∃ i j : Fin n, ((L m j : Fin n) : ℕ) = ((L m i : Fin n) : ℕ) + 1 ∧
    L (m + 1) = (Equiv.swap i j).trans (L m)

/-- The number of steps among the first `s` at which the pair `{i, j}` is swapped. -/
def swapCount {n : ℕ} (L : ℕ → Equiv.Perm (Fin n)) (s : ℕ) (i j : Fin n) : ℕ :=
  ((Finset.range s).filter (fun m => L (m + 1) i ≠ L m i ∧ L (m + 1) j ≠ L m j)).card

theorem main :
    ∀ (n : ℕ) (P : Fin n → Fin n → Prop) (r₀ : Equiv.Perm (Fin n)),
      (∀ a, P a a) → (∀ a b, P a b → P b a → a = b) → (∀ a b c, P a b → P b c → P a c) →
      (∀ a b, P a b → r₀ a ≤ r₀ b) →
      ∃ (s : ℕ) (L : ℕ → Equiv.Perm (Fin n)),
        L 0 = r₀ ∧ L s = r₀ ∧
        (∀ m < s, IsAdjSwapStep L m) ∧
        (∀ i j : Fin n, i ≠ j → swapCount L s i j ≤ 2) ∧
        (∀ a b, P a b ↔ ∀ m ≤ s, L m a ≤ L m b) := by
  sorry

end OMA.S_mo_398032
