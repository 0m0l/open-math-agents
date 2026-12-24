import OMAReductions.R_Erdos142_erdos_142_variants_lower_R4_H1_R3_H2_R1

open scoped Classical

theorem OMA.solution :
    OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R3_H2_R1.H1 := by
  intro N q c
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · exact Fin.elim0 (c 0)
  · have hsum : (Finset.Icc 1 N).card =
        ∑ t : Fin q, ((Finset.Icc 1 N).filter fun x => c x = t).card :=
      Finset.card_eq_sum_card_fiberwise (f := c) (s := Finset.Icc 1 N) (t := Finset.univ)
        fun _ _ => Finset.mem_univ _
    have ht : ∃ t : Fin q, N ≤ q * ((Finset.Icc 1 N).filter fun x => c x = t).card := by
      by_contra h
      push Not at h
      have : Nonempty (Fin q) := ⟨⟨0, hq⟩⟩
      have hlt : ∑ t : Fin q, q * ((Finset.Icc 1 N).filter fun x => c x = t).card <
          ∑ _t : Fin q, N :=
        Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun t _ => h t
      have hmul : ∑ t : Fin q, q * ((Finset.Icc 1 N).filter fun x => c x = t).card = q * N := by
        rw [← Finset.mul_sum, ← hsum, Nat.card_Icc, Nat.add_sub_cancel]
      have hconst : ∑ _t : Fin q, N = q * N := by simp
      rw [hmul, hconst] at hlt
      omega
    obtain ⟨t, ht⟩ := ht
    exact ⟨t, (Finset.Icc 1 N).filter fun x => c x = t, Finset.filter_subset _ _, ht,
      fun _ hx => (Finset.mem_filter.mp hx).2⟩
