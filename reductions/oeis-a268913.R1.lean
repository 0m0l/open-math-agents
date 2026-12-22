import OMAStatements.S_oeis_a268913

-- Credit: @1468mikasa
-- Three disjoint three-term progressions with a common positive difference.
-- The finite cutoff includes 195, which has a square but no such triple of progressions.

namespace OMA.R_oeis_a268913_R1

open OMA.S_oeis_a268913 (IsPrimeSemimagic)

def H1 : Prop := ∀ n : ℕ, Odd n → 111 < n → n ≤ 195 →
  ∃ M : Fin 3 → Fin 3 → ℕ, IsPrimeSemimagic M n

def H2 : Prop := ∀ n : ℕ, Odd n → 195 < n →
  ∃ (a : Fin 3 → ℕ) (d : ℕ), 0 < d ∧ a 0 + a 1 + a 2 + 3 * d = n ∧
    (∀ i j : Fin 3, Nat.Prime (a i + j.val * d)) ∧
    Function.Injective (fun p : Fin 3 × Fin 3 => a p.1 + p.2.val * d)

lemma latin_injective :
    Function.Injective (fun p : Fin 3 × Fin 3 => (p.1 + p.2, p.1 - p.2)) := by
  have check : ∀ i j k l : Fin 3, (i + j, i - j) = (k + l, k - l) → i = k ∧ j = l := by
    decide
  intro ⟨i, j⟩ ⟨k, l⟩ eq
  obtain ⟨rfl, rfl⟩ := check i j k l eq
  rfl

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a268913.main := by
  intro small progressions n odd lo
  by_cases h : n ≤ 195
  · exact small n odd lo h
  obtain ⟨a, d, _, total, prime, distinct⟩ := progressions n odd (by omega)
  let M (i j : Fin 3) : ℕ := a (i + j) + (i - j).val * d
  refine ⟨M, ?_, ?_, ?_, ?_⟩
  · intro i j
    exact prime (i + j) (i - j)
  · intro p q eq
    apply latin_injective
    exact @distinct (p.1 + p.2, p.1 - p.2) (q.1 + q.2, q.1 - q.2) eq
  · intro i
    rw [Fin.sum_univ_three]
    fin_cases i
    · change (a 0 + 0 * d) + (a 1 + 2 * d) + (a 2 + 1 * d) = n
      omega
    · change (a 1 + 1 * d) + (a 2 + 0 * d) + (a 0 + 2 * d) = n
      omega
    · change (a 2 + 2 * d) + (a 0 + 1 * d) + (a 1 + 0 * d) = n
      omega
  · intro j
    rw [Fin.sum_univ_three]
    fin_cases j
    · change (a 0 + 0 * d) + (a 1 + 1 * d) + (a 2 + 2 * d) = n
      omega
    · change (a 1 + 2 * d) + (a 2 + 0 * d) + (a 0 + 1 * d) = n
      omega
    · change (a 2 + 1 * d) + (a 0 + 2 * d) + (a 1 + 0 * d) = n
      omega

end OMA.R_oeis_a268913_R1
