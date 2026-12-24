import OMAStatements.S_mo_22375

open OMA.S_mo_22375

theorem OMA.solution : type_of% @OMA.S_mo_22375.main := by
  intro L x d
  have tr (n : ℤ) : Orbit L x d (x + 2*n*L) (d - n*x - n^2*L) := by
    induction n using Int.induction_on with
    | zero => simpa using (Orbit.start (L := L) (x := x) (d := d))
    | succ n ih =>
      convert ih.finite.affine using 1 <;> ring
    | pred n ih =>
      convert ih.affine.finite using 1 <;> ring
  have normal (y e : ℤ) (h : Orbit L x d y e) :
      ∃ n : ℤ, (y = x + 2*n*L ∨ y = -(x + 2*n*L)) ∧ e = d - n*x - n^2*L := by
    induction h with
    | start => exact ⟨0, Or.inl (by ring), by ring⟩
    | finite _ ih =>
      obtain ⟨n, h | h, rfl⟩ := ih
      · exact ⟨n, Or.inr (by rw [h]), rfl⟩
      · exact ⟨n, Or.inl (by rw [h, neg_neg]), rfl⟩
    | affine _ ih =>
      obtain ⟨n, h | h, rfl⟩ := ih
      · exact ⟨n-1, Or.inr (by rw [h]; ring), by rw [h]; ring⟩
      · exact ⟨n+1, Or.inl (by rw [h]; ring), by rw [h]; ring⟩
  constructor
  · intro y e
    refine ⟨normal y e, ?_⟩
    rintro ⟨n, rfl | rfl, rfl⟩
    · exact tr n
    · exact (tr n).finite
  by_cases hz : L = 0 ∧ x = 0
  · refine Or.inl ⟨hz.1, hz.2, ?_⟩
    intro y e h
    obtain ⟨n, hy, he⟩ := normal y e h
    simp [hz.1, hz.2] at hy he ⊢
    exact ⟨hy, he⟩
  refine Or.inr ⟨fun n => (x + 2*n*L, d - n*x - n^2*L), ?_, tr⟩
  intro a b h
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
  by_cases hl : L = 0
  · have hx : x ≠ 0 := fun he => hz ⟨hl, he⟩
    subst L
    apply mul_right_cancel₀ hx
    linear_combination -h₂
  · exact mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0)
      (mul_right_cancel₀ hl (add_left_cancel h₁))
