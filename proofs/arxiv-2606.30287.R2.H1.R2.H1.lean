import OMAReductions.R_arxiv_2606_30287_R2_H1_R2

namespace OMA.R_arxiv_2606_30287_R2_H1_R2

open Finset

/-- The tail is binomial for every real bias, as an identity of polynomials. -/
theorem binomial_tail {m : ℕ} (V : Finset (Fin m)) (p : ℝ) (r : ℕ) :
    (∑ x : Fin m → Bool, (∏ j, if x j then p else 1-p) *
      (if r ≤ (V.filter (fun j => x j = true)).card then 1 else 0)) =
      ∑ k ∈ Finset.Icc r V.card, (V.card.choose k : ℝ) * p^k * (1-p)^(V.card-k) := by
  classical
  let atom (x : Fin m → Bool) := ∏ j, if x j then p else 1-p
  let pick (x : Fin m → Bool) := V.filter (fun j => x j = true)
  have sub (x) : pick x ⊆ V := Finset.filter_subset _ _
  have exactCount (k : ℕ) :
      (∑ x, atom x * (if (pick x).card = k then (1 : ℝ) else 0)) =
        (V.card.choose k : ℝ) * p^k * (1-p)^(V.card-k) := by
    have partition (x : Fin m → Bool) :
        (∑ T ∈ V.powersetCard k, if pick x = T then (1 : ℝ) else 0) =
        (if (pick x).card = k then 1 else 0) := by
      simp [Finset.mem_powersetCard, sub x]
    simp_rw [← partition, Finset.mul_sum]
    rw [Finset.sum_comm]
    calc
      _ = ∑ T ∈ V.powersetCard k, p^k*(1-p)^(V.card-k) := by
        apply Finset.sum_congr rfl
        intro T hT
        obtain ⟨hTV, hk⟩ := Finset.mem_powersetCard.mp hT
        simpa only [hk] using configuration_mass V T hTV p
      _ = _ := by simp [Finset.card_powersetCard, nsmul_eq_mul, mul_assoc]
  have partition (x : Fin m → Bool) :
      (∑ k ∈ Finset.Icc r V.card, if (pick x).card = k then (1 : ℝ) else 0) =
      (if r ≤ (pick x).card then 1 else 0) := by
    simp [Finset.card_le_card (sub x)]
  change (∑ x, atom x * (if r ≤ (pick x).card then 1 else 0)) = _
  simp_rw [← partition, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => exactCount k

end OMA.R_arxiv_2606_30287_R2_H1_R2

open Finset OMA.R_arxiv_2606_30287_R2_H1_R2 in
theorem OMA.solution : OMA.R_arxiv_2606_30287_R2_H1_R2.H1 := by
  classical
  intro m w p hp hp' hw V r heavy
  rw [← binomial_tail V p r]
  apply Finset.sum_le_sum
  intro x _
  apply mul_le_mul_of_nonneg_left
  · by_cases many : r ≤ (V.filter (fun j => x j = true)).card
    · obtain ⟨T, sub, size⟩ := Finset.exists_subset_card_eq many
      have wins := heavy T (Finset.mem_powersetCard.mpr ⟨sub.trans (Finset.filter_subset _ _), size⟩)
      have eq : (∑ i ∈ T, w i) = ∑ i ∈ T, if x i then w i else 0 := by
        exact Finset.sum_congr rfl fun i hi => by simp [(Finset.mem_filter.mp (sub hi)).2]
      have le : (∑ i ∈ T, if x i then w i else 0) ≤ ∑ i, if x i then w i else 0 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => by
          split <;> first | exact hw i | exact le_rfl
      simp [many, wins.trans_le (eq.le.trans le)]
    · rw [if_neg many]
      split <;> norm_num
  · exact Finset.prod_nonneg fun j _ => by split <;> linarith
