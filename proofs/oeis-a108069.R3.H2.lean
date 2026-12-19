import OMAReductions.R_oeis_a108069_R3

-- The value 4 is attained at n = 720 = 1! * 6! = 3! * 5!.
-- Credit: @manolosake (same witness and argument as proofs/oeis-a108069.R1.H1.lean)

open OMA.S_oeis_a108069

private theorem idx_le_six {i j : ℕ} (h : i.factorial * j.factorial = 720) : i ≤ 6 := by
  by_contra! hi
  have h7 : (7 : ℕ).factorial ≤ i.factorial := Nat.factorial_le hi
  have hle : i.factorial ≤ 720 := by
    rw [← h]
    exact Nat.le_mul_of_pos_right _ (Nat.factorial_pos _)
  norm_num [Nat.factorial] at h7
  omega

theorem OMA.solution : OMA.R_oeis_a108069_R3.H2 := by
  refine ⟨720, ?_⟩
  unfold a
  have h :
      ((Finset.Icc 1 720 ×ˢ Finset.Icc 1 720).filter
        (fun p => p.1.factorial * p.2.factorial = 720)) =
      ((Finset.Icc 1 6 ×ˢ Finset.Icc 1 6).filter
        (fun p => p.1.factorial * p.2.factorial = 720)) := by
    ext ⟨i, j⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨⟨hi, _⟩, ⟨hj, _⟩⟩, he⟩
      exact ⟨⟨⟨hi, idx_le_six he⟩, ⟨hj, idx_le_six (by rwa [mul_comm])⟩⟩, he⟩
    · rintro ⟨⟨⟨hi, hi6⟩, ⟨hj, hj6⟩⟩, he⟩
      exact ⟨⟨⟨hi, by omega⟩, ⟨hj, by omega⟩⟩, he⟩
  rw [h]
  decide
