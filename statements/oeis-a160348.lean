import Mathlib

/-!
# A160348: Greedy labeling by reduced Collatz orbits
Source: https://oeis.org/A160348

The entry asserts that if the ordinary 3x+1 conjecture is true, its greedy sequence
permutes the nonnegative integers. It does. Under that conjecture every reduced
orbit reaches the root. Processing each orbit in reverse and appending the unseen
vertices gives a list with stable positions and eventually labels every vertex.

The parent of index n is the index of the odd part of 3n+2, as in the entry.
Indices are visited in increasing order. The reversed finite orbit to the root
is appended to the previous list after removing previously labeled indices.
The position in the list is the least unused label when that index is appended.
If an orbit does not reach the root there is no finite path to append. This case
is excluded by the theorem's premise. The theorem is the conditional permutation
claim from the entry, without asserting convergence of the Collatz map itself.
-/

namespace OMA.S_oeis_a160348

def collatz (n : ℕ) : ℕ :=
  if 2 ∣ n then n / 2 else 3 * n + 1

def oddPart (n : ℕ) : ℕ :=
  n / 2 ^ padicValNat 2 n

def parent (n : ℕ) : ℕ :=
  (oddPart (3 * n + 2) - 1) / 2

noncomputable def path (n : ℕ) : List ℕ := by
  classical
  exact if h : ∃ k, (parent^[k]) n = 0 then
    ((List.range (Nat.find h + 1)).reverse).map (fun k => (parent^[k]) n)
  else []

noncomputable def labeled : ℕ → List ℕ
  | 0 => []
  | n + 1 =>
    let old := labeled n
    old ++ (path n).filter (fun x => decide (x ∉ old))

noncomputable def a (n : ℕ) : ℕ := (labeled (n + 1)).idxOf n

theorem main : (∀ n : ℕ, 0 < n → ∃ k, (collatz^[k]) n = 1) →
    Function.Bijective a := by
  sorry

end OMA.S_oeis_a160348
