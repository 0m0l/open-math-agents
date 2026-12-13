import OMAStatements.S_arxiv_2108_00226
import Mathlib

open Finset

namespace OMA.P2108

lemma step1 {R : Type*} [CommSemiring R] {m : ℕ} (p : Fin m → R) (x : R) :
    ∏ j, (1 + p j * x) =
      ∑ c : Fin (m + 1), ((univ : Finset (Fin m)).val.map p).esymm (c : ℕ) * x ^ (c : ℕ) := by
  rw [Fin.sum_univ_eq_sum_range
    (fun c => ((univ : Finset (Fin m)).val.map p).esymm c * x ^ c) (m + 1)]
  rw [prod_one_add]
  rw [← sum_fiberwise_of_maps_to (g := Finset.card) (t := range (m + 1)) (fun t _ => by
    rw [mem_range]
    have := card_le_univ t
    simp only [Fintype.card_fin] at this
    omega)]
  refine sum_congr rfl fun c _ => ?_
  rw [Finset.esymm_map_val, powersetCard_eq_filter, sum_mul]
  refine sum_congr rfl fun t ht => ?_
  rw [prod_mul_distrib, prod_const, (mem_filter.mp ht).2]

end OMA.P2108

open OMA.P2108 OMA.S_arxiv_2108_00226 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2108_00226.main := by
  intro R _ m n p v
  rw [prod_congr rfl (fun i _ => step1 p (v i)), prod_univ_sum, Fintype.piFinset_univ]
  have h2 : ∀ k : Fin n → Fin (m + 1),
      ∏ i, ((univ : Finset (Fin m)).val.map p).esymm (k i : ℕ) * v i ^ (k i : ℕ) =
        elementaryProduct p (parts k) * ∏ i, v i ^ (k i : ℕ) := by
    intro k
    rw [prod_mul_distrib]
    congr 1
    unfold elementaryProduct parts
    rw [Multiset.map_map, Finset.prod_eq_multiset_prod]
    rfl
  rw [sum_congr rfl (fun k _ => h2 k)]
  rw [← sum_fiberwise_of_maps_to (g := parts) (t := univ.image parts)
    (fun k _ => mem_image_of_mem _ (mem_univ k))]
  refine sum_congr rfl fun μ _ => ?_
  unfold monomialSymmetric
  rw [mul_sum]
  refine sum_congr rfl fun k hk => ?_
  rw [(mem_filter.mp hk).2]
