import OMAStatements.S_oeis_a373487

open OMA.S_oeis_a373487

private def witness : ℕ := 559469993635709872356669612125495026320977730

private theorem exp_witness : primorialExp witness = 855523 := by
  unfold primorialExp
  rw [← Finset.prod_subset (s₁ := (Finset.range 114).filter Nat.Prime)]
  · decide +kernel
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_range] at hp ⊢
    exact ⟨by unfold witness; omega, hp.2⟩
  · intro p hp hp'
    have h : 113 ≤ p - 1 := by
      simp only [Finset.mem_filter, Finset.mem_range] at hp hp'
      by_contra! hlt
      exact hp' ⟨by omega, hp.2⟩
    have hw : witness < primorial 113 := by decide +kernel
    simp [digit, Nat.div_eq_of_lt (hw.trans_le (primorial_mono h))]

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a373487.main) := by
  intro h
  have hd : a327860 witness ∣ witness := by
    rw [a327860, exp_witness]
    decide +kernel
  have hp := h witness hd 113 (by decide)
  have hx : digit 113 witness = 2 := by decide +kernel
  omega
