import OMAStatements.S_mo_184838

namespace OMA.P184838
open OMA.S_mo_184838

theorem choices_len (i : ℕ) (hi : i ≠ 1) : (choices i).length = i / 2 := by
  simp [choices, hi]

theorem seqs_len (n : ℕ) : (seqs (n + 1)).length = (seqs n).length * (choices (n + 1)).length := by
  rw [seqs, List.length_flatMap]
  simp only [List.length_map, List.length_append]
  rw [List.map_const', List.sum_replicate, smul_eq_mul]

theorem odd_len : ∀ n : ℕ, (seqs (2 * n + 1)).length = (n.factorial) ^ 2 := by
  intro n
  induction n with
  | zero => decide
  | succ n ih =>
    have h1 : 2 * (n + 1) + 1 = (2 * n + 2) + 1 := by ring
    rw [h1, seqs_len, seqs_len, ih, choices_len _ (by omega), choices_len _ (by omega)]
    have e1 : (2 * n + 1 + 1) / 2 = n + 1 := by omega
    have e2 : (2 * n + 2 + 1) / 2 = n + 1 := by omega
    rw [e1, e2, Nat.factorial_succ]
    ring

end OMA.P184838

open OMA.S_mo_184838 in
theorem OMA.solution : type_of% @OMA.S_mo_184838.main := by
  refine ⟨fun n => ⟨OMA.P184838.odd_len n, ?_⟩, by decide +kernel⟩
  rw [OMA.P184838.seqs_len, OMA.P184838.odd_len, OMA.P184838.choices_len _ (by omega),
    Nat.factorial_succ]
  have e : (2 * n + 1 + 1) / 2 = n + 1 := by omega
  rw [e]
  ring
