import OMAStatements.S_mo_117631

theorem OMA.solution : type_of% @OMA.S_mo_117631.main := by
  refine ⟨?_, ?_⟩
  · intro G K M _ _ _ Φ hΦ hinj g κ
    constructor
    · intro h
      apply hinj
      rw [hΦ, h]
    · intro h
      rw [← hΦ, h]
  · intro G V _ _ _ _ _ _ C hC hG κ hκ
    refine ⟨?_, ?_⟩
    · have hpos : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
      have := hC.sum_mem (t := Finset.univ) (w := fun _ : G => (Fintype.card G : ℝ)⁻¹)
        (z := fun g => g • κ) (fun _ _ => by positivity)
        (by simp [Finset.card_univ]) (fun g _ => hG g κ hκ)
      simpa [Finset.smul_sum] using this
    · intro h
      rw [smul_comm, Finset.smul_sum]
      congr 1
      simp_rw [smul_smul]
      exact Fintype.sum_equiv (Equiv.mulLeft h) _ _ (fun _ => rfl)

