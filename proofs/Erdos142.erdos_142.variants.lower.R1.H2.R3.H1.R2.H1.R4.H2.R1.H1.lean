import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R4_H2_R1

theorem OMA.solution :
    OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R4_H2_R1.H1 := by
  intro L q f hq hf
  by_contra hall
  push Not at hall
  have hsum : ∑ col ∈ Finset.range q, (L.filter (fun x => f x = col)).card = L.card :=
    (Finset.card_eq_sum_card_fiberwise (f := f) (t := Finset.range q)
      (fun x hx => Finset.mem_range.mpr (hf x hx))).symm
  have hlt : ∑ col ∈ Finset.range q, q * (L.filter (fun x => f x = col)).card <
      ∑ _col ∈ Finset.range q, L.card :=
    Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr (by omega))
      (fun col hcol => hall col (Finset.mem_range.mp hcol))
  rw [← Finset.mul_sum, hsum, Finset.sum_const, Finset.card_range, smul_eq_mul] at hlt
  omega
