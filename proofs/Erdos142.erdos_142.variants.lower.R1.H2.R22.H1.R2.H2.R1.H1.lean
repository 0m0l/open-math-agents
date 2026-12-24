import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R22_H1_R2_H2_R1

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R22_H1_R2_H2_R1.H1 := by
  intro L r f
  by_contra! h
  have hIcc : (Finset.Icc 1 L).card = L := by simp
  have hsum :
      ∑ c : Fin r, r * ((Finset.Icc 1 L).filter (fun x => f x = c)).card <
        ∑ _c : Fin r, L :=
    Finset.sum_lt_sum_of_nonempty ⟨f 0, Finset.mem_univ _⟩ (fun c _ => h c)
  have hcard :
      ∑ c : Fin r, ((Finset.Icc 1 L).filter (fun x => f x = c)).card = (Finset.Icc 1 L).card :=
    (Finset.card_eq_sum_card_fiberwise (f := f) (t := Finset.univ)
      (fun x _ => Finset.mem_univ (f x))).symm
  rw [← Finset.mul_sum, hcard, hIcc, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, mul_comm] at hsum
  exact Nat.lt_irrefl _ hsum
