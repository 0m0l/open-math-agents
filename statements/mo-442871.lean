import Mathlib

namespace OMA.S_mo_442871

def block {N : ℕ} (x : Fin N → Fin 3) (i : ℕ) (h : 2 * i < N) : List (Fin 3) :=
  List.ofFn (fun k : Fin (i + 1) => x ⟨i + k.1, by
    have hk : k.1 ≤ i := by omega
    omega⟩)

/-- Friedman's statement for three letters: in any long enough sequence `x_1, ..., x_n` from a three-letter
alphabet, some block `(x_i, ..., x_{2i})` is a subsequence of a later block `(x_j, ..., x_{2j})`, `1 ≤ i < j`.
Position `0` of `x` is unused, so that indices match the one-based indexing of the original statement. -/
theorem main : ∃ N : ℕ, ∀ x : Fin N → Fin 3,
    ∃ i j : ℕ, ∃ (_hi : 0 < i) (hij : i < j) (hjN : 2 * j < N),
      (block x i (by omega)).Sublist (block x j (by omega)) := by
  sorry

end OMA.S_mo_442871
