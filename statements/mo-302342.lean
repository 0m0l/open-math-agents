import Mathlib

/-!
# Entropy of selected longest zero-run locations

Source: https://mathoverflow.net/questions/302342
Credit: @romechenko

Bits are uniform, positions are cyclic, and locations are unordered.
Select a fixed number comparable to n / log n. Whenever enough long
maximal zero runs exist, use only their distinct starting locations.
This yields a log-log entropy per selected position. The binomial
upper bound applies to any selection of the same size.
-/

open Filter
open scoped Topology

namespace OMA.S_mo_302342

def cyclic {n : ℕ} (i : Fin n) (j : ℕ) : Fin n :=
  ⟨(i.val + j) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

noncomputable def starts {n : ℕ} (w : Fin n → Bool) (t : ℕ) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun i => w (cyclic i (n - 1)) = true ∧
    ∀ j < t, w (cyclic i j) = false

noncomputable def probability {n : ℕ}
    (select : (Fin n → Bool) → Finset (Fin n)) (S : Finset (Fin n)) : ℝ :=
  ((Finset.univ.filter (fun w : Fin n → Bool => select w = S)).card : ℝ) / (2 : ℝ) ^ n

noncomputable def entropy {n : ℕ}
    (select : (Fin n → Bool) → Finset (Fin n)) : ℝ :=
  ∑ S : Finset (Fin n), -(probability select S) * Real.logb 2 (probability select S)

def count (n : ℕ) : ℕ :=
  n / (8 * max 1 (Nat.log 2 n))

def threshold (n : ℕ) : ℕ :=
  Nat.log 2 (Nat.log 2 n)

theorem main :
    (∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      0 < count n ∧ ∃ select : (Fin n → Bool) → Finset (Fin n),
        (∀ w, (select w).card = count n) ∧
        (∀ w, count n ≤ (starts w (threshold n)).card →
          select w ⊆ starts w (threshold n)) ∧
        c * (count n : ℝ) * Real.logb 2 (Real.logb 2 (n : ℝ)) ≤ entropy select) ∧
    (∀ (n k : ℕ) (select : (Fin n → Bool) → Finset (Fin n)),
      (∀ w, (select w).card = k) → entropy select ≤ Real.logb 2 (n.choose k : ℝ)) := by
  sorry

end OMA.S_mo_302342
