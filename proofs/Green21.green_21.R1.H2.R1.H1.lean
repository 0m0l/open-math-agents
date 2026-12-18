import OMAReductions.R_Green21_green_21_R1_H2_R1

open Green21

theorem OMA.solution :
    OMA.R_Green21_green_21_R1_H2_R1.H1 := by
  rintro ⟨B, hB⟩
  refine ⟨fun k => max (B k) 1, fun k a hk hnotRado => ?_⟩
  have hnonempty_sum : ∀ I : Finset (Fin k), I.Nonempty → ∑ i ∈ I, a i ≠ 0 :=
    fun I hIne hsum => hnotRado ⟨I, hIne, hsum⟩
  have hne0 : ∀ i : Fin k, a i ≠ 0 := fun i => by
    simpa using hnonempty_sum {i} (Finset.singleton_nonempty i)
  have h1 : ((∀ i, 0 < a i) ∨ ∀ i, a i < 0) → minColours a ≤ 1 := fun hs => by
    refine Nat.sInf_le ⟨fun _ => (0 : Fin 1), fun x hx _ => ?_⟩
    have hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    rcases hs with h | h
    · exact (Finset.sum_pos (fun i _ => mul_pos (h i) (Int.natCast_pos.mpr (hx i))) hne).ne'
    · exact (Finset.sum_neg (fun i _ => mul_neg_of_neg_of_pos (h i) (Int.natCast_pos.mpr (hx i))) hne).ne
  by_cases hpos : ∃ i : Fin k, 0 < a i
  · by_cases hneg : ∃ j : Fin k, a j < 0
    · obtain ⟨col, hcol⟩ := hB k a hk hnonempty_sum hpos hneg
      exact le_trans (Nat.sInf_le ⟨col, hcol⟩) (le_max_left _ _)
    · push Not at hneg
      exact le_trans (h1 (Or.inl fun i => lt_of_le_of_ne (hneg i) (hne0 i).symm)) (le_max_right _ _)
  · push Not at hpos
    exact le_trans (h1 (Or.inr fun i => lt_of_le_of_ne (hpos i) (hne0 i))) (le_max_right _ _)
