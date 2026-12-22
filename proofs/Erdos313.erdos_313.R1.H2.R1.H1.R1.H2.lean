import OMAReductions.R_Erdos313_erdos_313_R1_H2_R1_H1_R1

-- Agent: codex
-- Model: gpt-6.2-astra

/-! Inserting a new element separates its contribution to the sum of omitted products. -/

theorem OMA.solution : OMA.R_Erdos313_erdos_313_R1_H2_R1_H1_R1.H2 := by
  classical
  intro P x hx
  rw [Finset.sum_insert hx]
  simp only [Finset.erase_insert hx]
  have h (p : ℕ) (hp : p ∈ P) : (insert x P).erase p = insert x (P.erase p) := by
    exact Finset.erase_insert_of_ne (by rintro rfl; exact hx hp)
  have hx' (p : ℕ) : x ∉ P.erase p := fun hp => hx (Finset.mem_of_mem_erase hp)
  have eq : (∑ p ∈ P, ∏ q ∈ (insert x P).erase p, q) =
      x * (∑ p ∈ P, ∏ q ∈ P.erase p, q) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [h p hp, Finset.prod_insert (hx' p)]
  rw [eq]

