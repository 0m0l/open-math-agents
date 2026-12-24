import OMAStatements.S_mo_265747

theorem OMA.solution : type_of% @OMA.S_mo_265747.main := by
  intro R _ _ _ S x σ hS hx hxx hcl r
  have key : ∀ r : R, ∃ a ∈ S, ∃ b ∈ S, r = a + b * x := by
    intro r
    have hr : r ∈ Subring.closure (↑S ∪ {x} : Set R) := by rw [hcl]; trivial
    induction hr using Subring.closure_induction with
    | mem y hy =>
      rcases hy with hy | hy
      · exact ⟨y, hy, 0, S.zero_mem, by ring⟩
      · rw [Set.mem_singleton_iff] at hy
        exact ⟨0, S.zero_mem, 1, S.one_mem, by rw [hy]; ring⟩
    | zero => exact ⟨0, S.zero_mem, 0, S.zero_mem, by ring⟩
    | one => exact ⟨1, S.one_mem, 0, S.zero_mem, by ring⟩
    | add y z _ _ hy hz =>
      obtain ⟨a, ha, b, hb, rfl⟩ := hy
      obtain ⟨c, hc, d, hd, rfl⟩ := hz
      exact ⟨a + c, S.add_mem ha hc, b + d, S.add_mem hb hd, by ring⟩
    | neg y _ hy =>
      obtain ⟨a, ha, b, hb, rfl⟩ := hy
      exact ⟨-a, S.neg_mem ha, -b, S.neg_mem hb, by ring⟩
    | mul y z _ _ hy hz =>
      obtain ⟨a, ha, b, hb, rfl⟩ := hy
      obtain ⟨c, hc, d, hd, rfl⟩ := hz
      exact ⟨a * c + b * d * (x * x), S.add_mem (S.mul_mem ha hc) (S.mul_mem (S.mul_mem hb hd) hxx),
        a * d + b * c, S.add_mem (S.mul_mem ha hd) (S.mul_mem hb hc), by ring⟩
  constructor
  · intro h
    obtain ⟨a, ha, b, hb, rfl⟩ := key r
    rw [map_add, map_mul, hS a ha, hS b hb, hx] at h
    have h2 : (2 : R) * (b * x) = 0 := by linear_combination -h
    have h2' : (2 : R) ≠ 0 := two_ne_zero
    have : b * x = 0 := (mul_eq_zero.mp h2).resolve_left h2'
    rw [this, add_zero]; exact ha
  · intro h; exact hS r h
