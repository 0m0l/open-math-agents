import OMAStatements.S_mo_207544

theorem OMA.solution : type_of% @OMA.S_mo_207544.main := by
  intro S _ _ σ _ hσ_ne E _ _ ψ h_lin1 h_adj _ h_ne h_lin2
  have hex : ∃ a : S, σ a ≠ a := by
    by_contra h
    push_neg at h
    apply hσ_ne
    ext a
    exact h a
  rcases hex with ⟨a, ha⟩
  rcases h_ne with ⟨v, w, hvw⟩
  have h1 : a * ψ v w = σ a * ψ v w := by
    calc a * ψ v w = ψ (a • v) w := (h_lin1 a v w).symm
      _ = ψ v (σ a • w) := h_adj a v w
      _ = σ a * ψ v w := h_lin2 (σ a) v w
  have h2 : (a - σ a) * ψ v w = 0 := by
    rw [sub_mul, h1, sub_self]
  rcases mul_eq_zero.mp h2 with h3 | h3
  · exact ha (sub_eq_zero.mp h3).symm
  · exact hvw h3
