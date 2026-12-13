import OMAReductions.R_opg_unfriendly_partitions_R2

open OMA.S_opg_unfriendly_partitions

theorem OMA.solution :
    OMA.R_opg_unfriendly_partitions_R2.H1 := by
  intro V _ _ G ⟨col⟩
  refine ⟨fun v => decide (col v = 0), fun v => ?_⟩
  haveI : IsEmpty {w : V // G.Adj v w ∧ decide (col w = 0) = decide (col v = 0)} := by
    refine ⟨fun ⟨w, hadj, heq⟩ => ?_⟩
    have hne : col v ≠ col w := col.valid hadj
    simp only [decide_eq_decide] at heq
    have h1 : (col v : ℕ) < 2 := (col v).isLt
    have h2 : (col w : ℕ) < 2 := (col w).isLt
    have hne_val : (col v : ℕ) ≠ (col w : ℕ) := fun h => hne (Fin.ext h)
    simp only [Fin.ext_iff, Fin.val_zero] at heq
    omega
  simp only [Cardinal.mk_eq_zero, zero_le]
