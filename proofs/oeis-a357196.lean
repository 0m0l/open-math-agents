import OMAStatements.S_oeis_a357196

open Finset OMA.S_oeis_a357196
namespace OMA.P_oeis_a357196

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

lemma incidences (n : ℕ) :
    (∑ e : Label n, ((crossPairs n).filter (incident e)).card) = 2*(crossPairs n).card := by
  have hd := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := (univ : Finset (Label n)))
    (t := crossPairs n) (r := fun e c => incident e c)
  change (∑ e : Label n, ((crossPairs n).filter (incident e)).card) =
    ∑ c ∈ crossPairs n, ((univ : Finset (Label n)).filter (fun e => incident e c)).card at hd
  rw [hd, mul_comm, ← smul_eq_mul, ← sum_const]
  refine sum_congr rfl fun c hc => ?_
  rw [← card_pair fun hh : (c.1.1,c.2.1) = (c.1.2,c.2.2) => (mem_filter.1 hc).2.1.ne (congrArg Prod.snd hh)]
  congr 1
  ext
  rw [mem_filter]
  simp [incident]

end OMA.P_oeis_a357196

open OMA.P_oeis_a357196 in
theorem OMA.solution : type_of% @OMA.S_oeis_a357196.main := fun n h => by
  have hc (e : Label n) : (cuts n e).card = ((crossPairs n).filter (incident e)).card :=
    card_image_iff.mpr (h.mono (filter_subset _ _))
  have := Nat.cast_choose_two ℚ n
  have : 12 * n.choose 2 + 6 * n = 6 * n^2 := by
    exact_mod_cast (by nlinarith : (12 * n.choose 2 + 6*n : ℚ) = 6*n^2)
  simp only [a, numEdges, numVertices, hc, card_image_iff.mpr h, sum_add_distrib, incidences,
    crossPairs_card, sum_const, card_univ, smul_eq_mul, mul_one, Fintype.card_sum,
    Fintype.card_prod, Fintype.card_fin]
  omega
