import OMAReductions.R_oeis_a276465_R1

-- Step oeis-a276465.R1.H1: hypothesis H1 of reduction oeis-a276465.R1
-- Credit: @AbelCz
-- H1 := ∀ n : ℕ, n ≤ 100 → 0 < n → ((∃ z : ℤ, S n = z) ↔ n = 16450)

open OMA.S_oeis_a276465 in
lemma OMA.aux_den : ∀ n ∈ Finset.Icc 1 100, (S n).den ≠ 1 := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a276465_R1.H1 := by
  intro n hn hpos
  constructor
  · rintro ⟨z, hz⟩
    exfalso
    apply OMA.aux_den n (Finset.mem_Icc.2 ⟨hpos, hn⟩)
    rw [hz]
    rfl
  · intro h
    omega
