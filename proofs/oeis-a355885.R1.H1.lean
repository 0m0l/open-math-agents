import OMAReductions.R_oeis_a355885_R1

open OMA.S_oeis_a355885

theorem OMA.solution : OMA.R_oeis_a355885_R1.H1 := by
  rintro ⟨k₀, hk₀⟩
  have hle : ∀ n : ℕ, a n ≤ k₀ := fun n => Nat.sInf_le (hk₀ n)
  have hmono : Monotone a := by
    intro m n hmn
    apply csInf_le_csInf (OrderBot.bddBelow _) ⟨k₀, hk₀ n⟩
    intro k hk
    exact ⟨hk.1, fun i hi1 him => hk.2 i hi1 (him.trans hmn)⟩
  let S : Set ℕ := Set.range a
  have hne : S.Nonempty := ⟨a 0, 0, rfl⟩
  have hbdd : BddAbove S := ⟨k₀, by rintro _ ⟨n, rfl⟩; exact hle n⟩
  have hmem : sSup S ∈ S := Nat.sSup_mem hne hbdd
  obtain ⟨N, hN⟩ := hmem
  refine ⟨sSup S, N, fun n hn => le_antisymm ?_ ?_⟩
  · exact le_csSup hbdd ⟨n, rfl⟩
  · rw [← hN]
    exact hmono hn
