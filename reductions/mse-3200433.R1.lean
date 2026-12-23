import OMAStatements.S_mse_3200433

/- Credit: @bigdegenenergy. -/

namespace OMA.R_mse_3200433_R1

/-- The ordered collisions with both rows at most 22. -/
def H1 : Prop :=
  ∀ n k m l : ℕ,
    n ≤ 22 → 2 ≤ k → 2 * k ≤ n → 2 ≤ l → 2 * l ≤ m → m < n →
    n.choose k = m.choose l →
    ((n, k, m, l) = (16, 2, 10, 3) ∨
     (n, k, m, l) = (21, 2, 10, 4) ∨
     (n, k, m, l) = (15, 5, 14, 6))

/-- The remaining classification, for the larger row strictly above 22. -/
def H2 : Prop :=
  ∀ n k m l : ℕ,
    22 < n → 2 ≤ k → 2 * k ≤ n → 2 ≤ l → 2 * l ≤ m → m < n →
    n.choose k = m.choose l →
    ((n, k, m, l) ∈ ({
      (56, 2, 22, 3), (120, 2, 36, 3), (153, 2, 19, 5),
      (221, 2, 17, 8), (78, 2, 15, 5), (78, 2, 14, 6)
    } : Set (ℕ × ℕ × ℕ × ℕ))) ∨
    ∃ i : ℕ, 1 ≤ i ∧
      n = Nat.fib (2 * i + 2) * Nat.fib (2 * i + 3) ∧
      k = Nat.fib (2 * i) * Nat.fib (2 * i + 3) ∧
      m = n - 1 ∧ l = k + 1

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem bounded_check :
    ∀ (n m : Fin 23) (k l : Fin 12),
      2 ≤ k.val → 2 * k.val ≤ n.val → 2 ≤ l.val → 2 * l.val ≤ m.val →
      m.val < n.val → n.val.choose k.val = m.val.choose l.val →
      ((n.val, k.val, m.val, l.val) = (16, 2, 10, 3) ∨
       (n.val, k.val, m.val, l.val) = (21, 2, 10, 4) ∨
       (n.val, k.val, m.val, l.val) = (15, 5, 14, 6)) := by
  simp only [Nat.choose_eq_descFactorial_div_factorial]
  decide

theorem bounded_case : H1 := by
  intro n k m l hn hk hkn hl hlm hmn heq
  exact bounded_check ⟨n, by omega⟩ ⟨m, by omega⟩ ⟨k, by omega⟩ ⟨l, by omega⟩
    hk hkn hl hlm hmn heq

theorem main : H1 → H2 → type_of% @OMA.S_mse_3200433.main := by
  intro hsmall hlarge n k m l hk hkn hl hlm hmn heq
  by_cases hn : n ≤ 22
  · left
    have h := hsmall n k m l hn hk hkn hl hlm hmn heq
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rcases h with h | h | h <;> simp [h]
  · rcases hlarge n k m l (by omega) hk hkn hl hlm hmn heq with h | h
    · left
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h ⊢
      rcases h with h | h | h | h | h | h <;> simp [h]
    · exact Or.inr h

end OMA.R_mse_3200433_R1
