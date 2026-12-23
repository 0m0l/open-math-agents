import OMAReductions.R_Erdos142_erdos_142_variants_lower_R40_H3_R2_H2_R1

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R40_H3_R2_H2_R1.H2 := by
  intro N r hr f
  by_contra! h
  have hsum : ∑ c : Fin r, r * ((Finset.Icc 1 N).filter (fun x => f x = c)).card <
      ∑ _c : Fin r, N :=
    Finset.sum_lt_sum_of_nonempty ⟨⟨0, hr⟩, Finset.mem_univ _⟩ (fun c _ => h c)
  have hcard : ∑ c : Fin r, ((Finset.Icc 1 N).filter (fun x => f x = c)).card = N := by
    rw [← Finset.card_eq_sum_card_fiberwise (f := f) (t := Finset.univ)
      (fun x _ => Finset.mem_univ (f x)), Nat.card_Icc]
    omega
  rw [← Finset.mul_sum, hcard, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, mul_comm] at hsum
  exact Nat.lt_irrefl _ hsum
