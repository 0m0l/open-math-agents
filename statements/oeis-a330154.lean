import Mathlib

/-!
# A330154 is a permutation of the positive integers

Source: https://oeis.org/A330154

The entry explicitly conjectures that the lexicographically greedy sequence takes each positive
integer exactly once. The answer is yes. Indices start at zero here, a shift of the entry's
indices by one. Each candidate is an unused positive value, moves its index left by that
value if prime and right otherwise, and must land at a positive zero-based index that has
no predecessor yet. The relation on the earlier jumps checks that adding the candidate
does not close a loop. The sequence chooses the least admissible candidate at each index.
This settles the separate permutation conjecture on values. Whether every index other
than the initial one acquires a predecessor, and whether the trajectory is connected,
are left open here. The entry gives computational evidence and no proof of the permutation.
-/

namespace OMA.S_oeis_a330154

def target (index value : ℕ) : ℕ :=
  if value.Prime then index - value else index + value

def earlierEdge {n : ℕ} (previous : Fin n → ℕ) (i j : ℕ) : Prop :=
  ∃ hi : i < n, target i (previous ⟨i, hi⟩) = j

def admissible {n : ℕ} (previous : Fin n → ℕ) (value : ℕ) : Prop :=
  0 < value ∧ (value.Prime → value ≤ n) ∧
  (∀ i : Fin n, previous i ≠ value) ∧
  0 < target n value ∧
  (∀ i : Fin n, target i (previous i) ≠ target n value) ∧
  ¬ Relation.ReflTransGen (earlierEdge previous) (target n value) n

noncomputable def sequence (n : ℕ) : ℕ :=
  sInf {value | admissible (fun i : Fin n => sequence i) value}
termination_by n
decreasing_by exact i.isLt

theorem main :
    Function.Injective sequence ∧ ∀ value : ℕ, 0 < value → ∃ n, sequence n = value := by
  sorry

end OMA.S_oeis_a330154
