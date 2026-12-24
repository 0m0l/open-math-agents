import OMAStatements.S_mo_182884
open OMA.S_mo_182884

theorem OMA.solution : type_of% @OMA.S_mo_182884.main := by
  intro S genus lo hi grad sphere torus join dilate h0 h1 add pos scale g ε hε
  have realize : ∀ n : ℕ, ∃ x, genus x = n := by
    intro n
    induction n with
    | zero => exact ⟨sphere, h0⟩
    | succ n ih =>
      obtain ⟨x, hx⟩ := ih
      exact ⟨join x torus, by rw [add, hx, h1]⟩
  obtain ⟨x, hx⟩ := realize g
  let A := max (hi x) (grad x / lo x)
  obtain ⟨R, hR⟩ := exists_gt (max 0 (A / ε))
  have hr := lt_of_le_of_lt (le_max_left _ _) hR
  have hA : A < ε * R := by
    rw [mul_comm]
    exact (div_lt_iff₀ hε).mp (lt_of_le_of_lt (le_max_right _ _) hR)
  obtain ⟨hg, hl, hh, hd⟩ := scale R hr x
  refine ⟨dilate R x, hg.trans hx, pos _, ?_, ?_⟩
  · rw [hh, div_lt_iff₀ hr]
    exact lt_of_le_of_lt (le_max_left _ _) hA
  · have hp := pos x
    have eq : grad x / R ^ 2 / (lo x / R) = grad x / lo x / R := by
      field_simp
    rw [hd, hl, eq, div_lt_iff₀ hr]
    exact lt_of_le_of_lt (le_max_right _ _) hA
