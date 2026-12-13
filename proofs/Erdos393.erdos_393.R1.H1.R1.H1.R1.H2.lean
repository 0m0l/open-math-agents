import OMAReductions.R_Erdos393_erdos_393_R1_H1_R1_H1_R1

theorem OMA.solution : OMA.R_Erdos393_erdos_393_R1_H1_R1_H1_R1.H2 := by
  intro u v hu hv
  unfold ABC.radical
  have hpos (s : Finset ℕ) (hs : s ⊆ u.primeFactors) : 1 ≤ s.prod id :=
    Finset.prod_pos fun _ hp => (Nat.prime_of_mem_primeFactors (hs hp)).pos
  refine ⟨hpos _ (Finset.Subset.refl _), ?_⟩
  rw [Nat.primeFactors_mul hu.ne' hv.ne']
  calc
    _ ≤ (u.primeFactors ∪ v.primeFactors).prod id *
        (u.primeFactors ∩ v.primeFactors).prod id :=
      Nat.le_mul_of_pos_right _ (hpos _ Finset.inter_subset_left)
    _ = u.primeFactors.prod id * v.primeFactors.prod id := Finset.prod_union_inter
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.le_of_dvd hv (Nat.prod_primeFactors_dvd v))
