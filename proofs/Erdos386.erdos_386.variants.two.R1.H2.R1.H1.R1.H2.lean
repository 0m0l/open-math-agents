import OMAReductions.R_Erdos386_erdos_386_variants_two_R1_H2_R1_H1_R1

open Finset

theorem OMA.solution : OMA.R_Erdos386_erdos_386_variants_two_R1_H2_R1_H1_R1.H2 := by
  intro s t a hst ht
  obtain ⟨p, hpt, hps⟩ := Finset.exists_of_ssubset hst
  calc
    a * (∏ q ∈ s, q) ≤ p * (∏ q ∈ s, q) := Nat.mul_le_mul_right _ (ht p hpt).2
    _ = ∏ q ∈ insert p s, q := by rw [Finset.prod_insert hps]
    _ ≤ ∏ q ∈ t, q := Finset.prod_le_prod_of_subset_of_one_le
      (Finset.insert_subset hpt hst.1) (fun q _ => Nat.zero_le q) (fun q hq _ => (ht q hq).1)
