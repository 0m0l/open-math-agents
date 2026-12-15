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
  by_cases hpos : ∃ i : Fin k, 0 < a i
  · by_cases hneg : ∃ j : Fin k, a j < 0
    · obtain ⟨col, hcol⟩ := hB k a hk hnonempty_sum hpos hneg
      have hle : minColours a ≤ B k := Nat.sInf_le ⟨col, hcol⟩
      exact le_trans hle (le_max_left _ _)
    · push Not at hneg
      have hall_pos : ∀ i : Fin k, 0 < a i := fun i =>
        lt_of_le_of_ne (hneg i) (hne0 i).symm
      have h1 : minColours a ≤ 1 := by
        refine Nat.sInf_le ⟨fun _ => (0 : Fin 1), fun x hx _ => ?_⟩
        have hsum_pos : 0 < ∑ i : Fin k, a i * (x i : ℤ) := by
          refine Finset.sum_pos (fun i _ => mul_pos (hall_pos i) (Int.natCast_pos.mpr (hx i))) ?_
          exact ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
        exact hsum_pos.ne'
      exact le_trans h1 (le_max_right _ _)
  · push Not at hpos
    have hall_neg : ∀ i : Fin k, a i < 0 := fun i =>
      lt_of_le_of_ne (hpos i) (hne0 i)
    have h1 : minColours a ≤ 1 := by
      refine Nat.sInf_le ⟨fun _ => (0 : Fin 1), fun x hx _ => ?_⟩
      have hsum_neg : ∑ i : Fin k, a i * (x i : ℤ) < 0 := by
        refine Finset.sum_neg (fun i _ => mul_neg_of_neg_of_pos (hall_neg i) (Int.natCast_pos.mpr (hx i))) ?_
        exact ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
      exact hsum_neg.ne
    exact le_trans h1 (le_max_right _ _)
