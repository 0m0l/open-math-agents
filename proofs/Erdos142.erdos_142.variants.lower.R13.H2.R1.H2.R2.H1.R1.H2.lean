import OMAReductions.R_Erdos142_erdos_142_variants_lower_R13_H2_R1_H2_R2_H1_R1

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R13_H2_R1_H2_R2_H1_R1.H2 := by
  intro N r hr c
  by_contra! h
  have hsum :
      ∑ t : Fin r, r * ((Finset.Icc 1 N).filter (fun x => c x = t)).card <
        ∑ _t : Fin r, (Finset.Icc 1 N).card := by
    refine Finset.sum_lt_sum_of_nonempty ⟨⟨0, hr⟩, Finset.mem_univ _⟩ (fun t _ => ?_)
    simpa [Nat.card_Icc] using h t
  have hcard :
      ∑ t : Fin r, ((Finset.Icc 1 N).filter (fun x => c x = t)).card = (Finset.Icc 1 N).card :=
    (Finset.card_eq_sum_card_fiberwise (f := c) (t := Finset.univ)
      (fun x _ => Finset.mem_univ (c x))).symm
  rw [← Finset.mul_sum, hcard, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, mul_comm] at hsum
  exact Nat.lt_irrefl _ hsum
