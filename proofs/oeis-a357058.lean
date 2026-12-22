import OMAStatements.S_oeis_a357058

open Finset OMA.S_oeis_a357058
namespace OMA.P_oeis_a357058

lemma alternating_iff (n : ℕ) (i j : Fin 4) (k l : Fin n) (h : k < l) :
    alternating (i,k) (i+1,k) (j,l) (j+1,l) ↔ i=j ∨ i=j+1 := by
  fin_cases i <;> fin_cases j <;>
    simp [alternating, between, before, h, not_lt_of_ge (le_of_lt h)]

lemma crossPairs_card (n : ℕ) : (crossPairs n).card = 8 * n.choose 2 := by
  have he : crossPairs n =
      ((univ : Finset (Fin 4 × Fin 4)).filter fun p => p.1=p.2 ∨ p.1=p.2+1) ×ˢ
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

end OMA.P_oeis_a357058

open OMA.P_oeis_a357058 in
theorem OMA.solution : type_of% @OMA.S_oeis_a357058.main := by
  refine ⟨fun n h => ?_, ?_⟩
  · have hc (e : Label n) : (cuts n e).card = ((crossPairs n).filter (incident e)).card :=
      card_image_iff.mpr (h.mono (filter_subset _ _))
    have := Nat.cast_choose_two ℚ n
    have : 8 * n.choose 2 + 4 * n = 4 * n^2 := by
      exact_mod_cast (by nlinarith : (8 * n.choose 2 + 4*n : ℚ) = 4*n^2)
    simp only [a, numEdges, numVertices, hc, card_image_iff.mpr h, sum_add_distrib, incidences,
      crossPairs_card, sum_const, card_univ, smul_eq_mul, mul_one, Fintype.card_sum,
      Fintype.card_prod, Fintype.card_fin]
    omega
  rintro n ⟨k, rfl⟩ hn h
  let l : Fin (2*k+1) := ⟨k, by omega⟩
  let u : Fin (2*k+1) := ⟨k+1, by omega⟩
  let v : Fin (2*k+1) := ⟨2*k, by omega⟩
  let c : PairIndex (2*k+1) := ((0,0),(u,v))
  let d : PairIndex (2*k+1) := ((1,0),(l,u))
  have huv : u < v := by change k+1 < 2*k; omega
  have hlu : l < u := by change k < k+1; omega
  have hc : c ∈ crossPairs (2*k+1) :=
    mem_filter.2 ⟨mem_univ _, huv, (alternating_iff _ 0 0 u v huv).2 (Or.inl rfl)⟩
  have hd : d ∈ crossPairs (2*k+1) :=
    mem_filter.2 ⟨mem_univ _, hlu, (alternating_iff _ 1 0 l u hlu).2 (Or.inr rfl)⟩
  have hloc : intersection (2*k+1) c = intersection (2*k+1) d := by
    have hq : (2:ℚ) ≤ k := by exact_mod_cast (by omega : 2 ≤ k)
    have h01 : (0:Fin 4)+1=1 := rfl
    have h11 : (1:Fin 4)+1=2 := rfl
    have h21 : (2:Fin 4)+1=3 := rfl
    have h0 : corner 0 = (1,0) := rfl
    have h1 : corner 1 = (0,1) := rfl
    have h2 : corner 2 = (-1,0) := rfl
    have h3 : corner 3 = (0,-1) := rfl
    ext <;>
      norm_num [intersection, position, det, c,d,l,u,v,
        h01,h11,h21,h0,h1,h2,h3] <;>
      (have hd1 : (-4 + 4*(k:ℚ)^2) ≠ 0 := by nlinarith
       have hd2 : (-4 - 8*(k:ℚ) - 4*(k:ℚ)^2) ≠ 0 := by nlinarith
       have hd3 : (-1 + (k:ℚ)^2) ≠ 0 := by nlinarith
       ring_nf at hd1 hd2 ⊢
       field_simp [hd1, hd2, hd3]
       ring)
  exact zero_ne_one (congrArg (fun x : PairIndex _ => x.1.1) (h hc hd hloc))
