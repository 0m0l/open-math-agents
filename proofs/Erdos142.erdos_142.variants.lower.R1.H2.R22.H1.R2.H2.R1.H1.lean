import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R22_H1_R2_H2_R1

open scoped Classical

theorem OMA.solution :
    OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R22_H1_R2_H2_R1.H1 := by
  intro L r f
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · exact Fin.elim0 (f 0)
  · by_contra h
    push Not at h
    have hsum : (Finset.Icc 1 L).card =
        ∑ c : Fin r, ((Finset.Icc 1 L).filter fun x => f x = c).card :=
      Finset.card_eq_sum_card_fiberwise (f := f) (s := Finset.Icc 1 L) (t := Finset.univ)
        fun _ _ => Finset.mem_univ _
    have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
    have hlt : ∑ c : Fin r, r * ((Finset.Icc 1 L).filter fun x => f x = c).card <
        ∑ _c : Fin r, L :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun c _ => h c
    have hmul : ∑ c : Fin r, r * ((Finset.Icc 1 L).filter fun x => f x = c).card = r * L := by
      rw [← Finset.mul_sum, ← hsum, Nat.card_Icc, Nat.add_sub_cancel]
    have hconst : ∑ _c : Fin r, L = r * L := by simp
    rw [hmul, hconst] at hlt
    omega
