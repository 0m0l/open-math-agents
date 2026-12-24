import OMAStatements.S_mo_411866
import Mathlib

open OMA.S_mo_411866

theorem OMA.solution : type_of% @OMA.S_mo_411866.main := by
  have hp : ∀ p, 0 < weight p := fun p => by unfold weight; positivity
  have hw : Summable weight := by
    have hs : Summable fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 2 := by
      simpa using (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two)
    refine Summable.of_nonneg_of_le (fun p => (hp p).le) (fun p => ?_)
      (hs.mul_of_nonneg hs (fun n => by positivity) fun n => by positivity)
    unfold weight
    rw [div_mul_div_comm, one_mul]
    exact one_div_le_one_div_of_le (by positivity)
      (le_mul_of_one_le_right (by positivity) (le_max_of_le_left (by simp)))
  refine ⟨fun a ha => ?_, fun U c hc hU V hV => ?_, fun c hc => ?_⟩
  · have hb : ∀ p, ‖a p * weight p‖ ≤ weight p := fun p => by
      simpa [abs_of_pos (hp p)] using mul_le_of_le_one_left (hp p).le (ha p)
    refine ⟨Summable.of_norm_bounded hw hb, fun U => ?_⟩
    simp only [tail, one_mul]
    rw [← Real.norm_eq_abs]
    exact tsum_of_norm_bounded (hw.subtype _).hasSum fun p => hb p.1
  · have h1 : ∑ x ∈ V, (weight x - c) ≤ ∑ x ∈ U, (weight x - c) :=
      (Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left fun i hi hn => by
        linarith [(hU i).1 ((Finset.mem_union.1 hi).resolve_left hn)]).trans <| by
        have h2 : ∑ x ∈ (V ∪ U) \ U, (weight x - c) ≤ 0 := Finset.sum_nonpos fun i hi => by
          linarith [not_le.1 ((hU i).not.1 (Finset.mem_sdiff.1 hi).2)]
        rw [← Finset.sum_sdiff (Finset.subset_union_right (s₁ := V))]
        linarith
    simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at h1
    unfold tail
    simp only [one_mul]
    linarith [hw.sum_add_tsum_subtype_compl U, hw.sum_add_tsum_subtype_compl V,
      mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).2 hV) hc]
  · obtain h := Filter.eventually_cofinite.1 (hw.tendsto_cofinite_zero.eventually (gt_mem_nhds hc))
    exact ⟨h.toFinset, by simp⟩
