import OMAReductions.R_Erdos142_erdos_142_variants_lower_R50_H1_R1_H1_R2_H1_R1

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R50_H1_R1_H1_R2_H1_R1.H2 := by
  intro r hr A c
  by_contra! h
  have hsum : ∑ j : Fin r, r * (A.filter (fun x => c x = j)).card < ∑ _j : Fin r, A.card :=
    Finset.sum_lt_sum_of_nonempty ⟨⟨0, hr⟩, Finset.mem_univ _⟩ (fun j _ => h j)
  have hcard : ∑ j : Fin r, (A.filter (fun x => c x = j)).card = A.card :=
    (Finset.card_eq_sum_card_fiberwise (f := c) (t := Finset.univ)
      (fun x _ => Finset.mem_univ (c x))).symm
  rw [← Finset.mul_sum, hcard, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, mul_comm] at hsum
  exact Nat.lt_irrefl _ hsum
