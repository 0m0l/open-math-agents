import OMAStatements.S_mo_34936
import Mathlib

open OMA.S_mo_34936 in
theorem OMA.solution : type_of% @OMA.S_mo_34936.main := by
  intro K _ _ d ⟨n, hn, h⟩
  have htr : ∀ (k : ℕ) (w : Word K n k), 2 ≤ k → (w.value).trace = 0 := by
    intro k w hk
    cases w with
    | leaf A => omega
    | bracket u v =>
      simp only [Word.value]
      rw [Matrix.trace_sub, Matrix.trace_mul_comm u.value, sub_self]
  obtain ⟨l, hl, hsum⟩ := h 1
  have h0 : (l.map (fun w : (Σ k : ℕ, Word K n k) => w.2.value)).sum.trace = 0 := by
    rw [Matrix.trace_list_sum, List.map_map]
    apply List.sum_eq_zero
    intro x hx
    rw [List.mem_map] at hx
    rcases hx with ⟨⟨k, w⟩, hw, rfl⟩
    exact htr k w (hl ⟨k, w⟩ hw).1
  rw [hsum, Matrix.trace_one] at h0
  simp at h0
  omega
