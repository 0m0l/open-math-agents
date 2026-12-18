import OMAStatements.S_oeis_a357197

open Finset OMA.S_oeis_a357197
namespace OMA.P_oeis_a357197

lemma alternating_iff (n : ℕ) (i j : Fin 6) (k l : Fin n) (h : k < l) :
    alternating (i,k) (i+1,k) (j,l) (j+1,l) ↔ i=j ∨ i=j+1 := by
  fin_cases i <;> fin_cases j <;>
    simp [alternating, between, before, h, not_lt_of_ge (le_of_lt h)]

lemma crossPairs_card (n : ℕ) : (crossPairs n).card = 12 * n.choose 2 := by
  have he : crossPairs n =
      ((univ : Finset (Fin 6 × Fin 6)).filter fun p => p.1=p.2 ∨ p.1=p.2+1) ×ˢ
      ((univ : Finset (Fin n)) ×ˢ univ).filter (fun p => p.1<p.2) := by
    ext c
    simp only [crossPairs, mem_filter, mem_univ, true_and, mem_product]
    by_cases h : c.2.1 < c.2.2
    · simp [h, alternating_iff n c.1.1 c.1.2 c.2.1 c.2.2 h, and_comm]
    · simp [h]
  rw [he, card_product, card_product_filter_lt, card_univ, Fintype.card_fin]
  congr 1

end OMA.P_oeis_a357197

theorem OMA.solution : type_of% @OMA.S_oeis_a357197.main := fun n h => by
  rw [a, card_image_iff.mpr h, OMA.P_oeis_a357197.crossPairs_card]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  have := Nat.cast_choose_two ℚ n
  exact_mod_cast (by nlinarith : (6 + 6*n + 12*n.choose 2 : ℚ) = 6*(n:ℚ)^2+6)
