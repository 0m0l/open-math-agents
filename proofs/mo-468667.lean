import OMAStatements.S_mo_468667

theorem OMA.solution : type_of% @OMA.S_mo_468667.main := by
  intro A B S _ _ _ V W _ _ _ _ D σ z
  constructor
  · rintro ⟨u, hu⟩
    refine ⟨fun a => (Fintype.card S : ℚ)⁻¹ • ∑ s, u a s, ?_⟩
    intro b
    have h : (Fintype.card S : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
    have t : ∑ a, D b a (∑ s, u a s) = (Fintype.card S : ℚ) • z b := by
      calc
        _ = ∑ a, ∑ s, D b a (u a (σ b a s)) := by
          apply Finset.sum_congr rfl
          intro a _
          rw [map_sum]
          exact (Equiv.sum_comp (σ b a) (fun s => D b a (u a s))).symm
        _ = ∑ s : S, z b := by rw [Finset.sum_comm]; simp_rw [hu]
        _ = _ := by simp [Nat.cast_smul_eq_nsmul]
    simp_rw [map_smul]
    rw [← Finset.smul_sum, t, inv_smul_smul₀ h]
  · rintro ⟨v, hv⟩
    exact ⟨fun a _ => v a, fun b _ => hv b⟩
