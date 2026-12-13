import OMAReductions.R_Erdos313_erdos_313_R1_H2_R1_H1_R1

open Finset

theorem OMA.solution : OMA.R_Erdos313_erdos_313_R1_H2_R1_H1_R1.H2 := by
  intro P x hx
  rw [sum_insert hx, erase_insert hx, mul_sum]
  congr 1
  apply sum_congr rfl
  intro p hp
  have hxp : x ≠ p := fun h => hx (h.symm ▸ hp)
  have he : (insert x P).erase p = insert x (P.erase p) := by
    ext q
    by_cases h : q = x
    · simp [h, hxp]
    · simp [h]
  rw [he, prod_insert (by simp [hx])]
