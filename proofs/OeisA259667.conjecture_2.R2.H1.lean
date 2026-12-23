import OMAReductions.R_OeisA259667_conjecture_2_R2

namespace OMA.A259667Aux

theorem mem_of : ∀ i x : ℕ, x / 3 ^ i % 3 = 2 → 2 ∈ Nat.digits 3 x
  | 0, x, h => by
    have hx : x % 3 = 2 := by simpa using h
    have hx0 : 0 < x := by
      rcases Nat.eq_zero_or_pos x with h0 | h0
      · subst h0; simp at hx
      · exact h0
    rw [Nat.digits_def' (by norm_num) hx0, hx]
    exact List.mem_cons_self
  | i + 1, x, h => by
    have h' : x / 3 / 3 ^ i % 3 = 2 := by
      rwa [Nat.div_div_eq_div_mul, ← pow_succ']
    have ih := mem_of i (x / 3) h'
    have hx0 : 0 < x := by
      rcases Nat.eq_zero_or_pos x with h0 | h0
      · subst h0; simp at h
      · exact h0
    rw [Nat.digits_def' (by norm_num) hx0]
    exact List.mem_cons_of_mem _ ih

theorem ok : (List.range 6561).all (fun j => j == 0 || j == 1 || j == 4 ||
    (List.range 22).any (fun i => 4 ^ j % 3 ^ 22 / 3 ^ i % 3 == 2)) = true := by
  decide +kernel

end OMA.A259667Aux

theorem OMA.solution : OMA.R_OeisA259667_conjecture_2_R2.H1 := by
  intro j hj h0 h1 h4
  have h := List.all_eq_true.mp OMA.A259667Aux.ok j (List.mem_range.mpr (by norm_num at hj; omega))
  simp only [h0, h1, h4, beq_iff_eq, Bool.or_eq_true, List.any_eq_true, List.mem_range,
    false_or] at h
  obtain ⟨i, -, hi⟩ := h
  exact OMA.A259667Aux.mem_of i _ hi
