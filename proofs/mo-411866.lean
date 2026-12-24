import OMAStatements.S_mo_411866
open OMA.S_mo_411866
namespace OMAAux_S_mo_411866

theorem main_aux :
    (∀ (a : ℕ × ℕ → ℝ), (∀ p, |a p| ≤ 1) →
      Summable (fun p => a p * weight p) ∧
      ∀ U : Finset (ℕ × ℕ), |tail U a| ≤ tail U (fun _ => 1)) ∧
    (∀ (U : Finset (ℕ × ℕ)) (c : ℝ), 0 ≤ c →
      (∀ p, p ∈ U ↔ c ≤ weight p) →
      ∀ V : Finset (ℕ × ℕ), V.card ≤ U.card →
        tail U (fun _ => 1) ≤ tail V (fun _ => 1)) ∧
    (∀ c : ℝ, 0 < c → ∃ U : Finset (ℕ × ℕ), ∀ p, p ∈ U ↔ c ≤ weight p)  := by
  have wpos : ∀ p, 0 < weight p := by
    intro p
    unfold weight
    have : (0:ℝ) < max ((p.1 : ℝ) + 1) ((p.2 : ℝ) + 1) := lt_max_of_lt_left (by positivity)
    positivity
  have one_le : ∀ p : ℕ × ℕ, (1:ℝ) ≤ max ((p.1 : ℝ) + 1) ((p.2 : ℝ) + 1) := by
    intro p
    exact le_max_of_le_left (by have : (0:ℝ) ≤ p.1 := Nat.cast_nonneg _; linarith)
  have wle : ∀ p : ℕ × ℕ, weight p ≤ (1 / ((p.1 : ℝ) + 1) ^ 2) * (1 / ((p.2 : ℝ) + 1) ^ 2) := by
    intro p
    unfold weight
    rw [div_mul_div_comm, one_mul]
    apply one_div_le_one_div_of_le (by positivity)
    exact le_mul_of_one_le_right (by positivity) (one_le p)
  have s1 : Summable (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 2) := by
    have h := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2))
    simpa using h
  have sw : Summable weight := by
    refine Summable.of_nonneg_of_le (fun p => (wpos p).le) wle ?_
    exact s1.mul_of_nonneg s1 (fun n => by positivity) (fun n => by positivity)
  have sa : ∀ (a : ℕ × ℕ → ℝ), (∀ p, |a p| ≤ 1) → ∀ p, ‖a p * weight p‖ ≤ weight p := by
    intro a ha p
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (wpos p)]
    exact mul_le_of_le_one_left (wpos p).le (ha p)
  have tail1 : ∀ U : Finset (ℕ × ℕ), tail U (fun _ => 1) = (∑' p, weight p) - ∑ p ∈ U, weight p := by
    intro U
    unfold tail
    simp only [one_mul]
    have := sw.sum_add_tsum_subtype_compl U
    linarith
  refine ⟨fun a ha => ⟨Summable.of_norm_bounded sw (sa a ha), fun U => ?_⟩, ?_, ?_⟩
  · unfold tail
    simp only [one_mul]
    rw [← Real.norm_eq_abs]
    exact tsum_of_norm_bounded (sw.subtype _).hasSum (fun p => sa a ha p.1)
  · intro U c hc hU V hV
    rw [tail1, tail1]
    have key : ∑ p ∈ V, weight p ≤ ∑ p ∈ U, weight p := by
      rw [← Finset.sum_inter_add_sum_sdiff V U, ← Finset.sum_inter_add_sum_sdiff U V, Finset.inter_comm]
      refine add_le_add le_rfl ?_
      have h1 : ∑ p ∈ V \ U, weight p ≤ (V \ U).card • c := by
        refine Finset.sum_le_card_nsmul _ _ _ (fun p hp => ?_)
        rw [Finset.mem_sdiff, hU] at hp
        exact (lt_of_not_ge hp.2).le
      have h2 : (U \ V).card • c ≤ ∑ p ∈ U \ V, weight p := by
        refine Finset.card_nsmul_le_sum _ _ _ (fun p hp => ?_)
        rw [Finset.mem_sdiff] at hp
        exact (hU p).mp hp.1
      have h3 : (V \ U).card ≤ (U \ V).card := Finset.card_sdiff_le_card_sdiff_iff.mpr hV
      exact h1.trans ((nsmul_le_nsmul_left hc h3).trans h2)
    linarith
  · intro c hc
    have fin : {p : ℕ × ℕ | c ≤ weight p}.Finite := by
      have h := sw.tendsto_cofinite_zero
      have := h.eventually_lt_const hc
      rw [Filter.eventually_cofinite] at this
      simpa only [not_lt] using this
    exact ⟨fin.toFinset, fun p => by simp⟩
end OMAAux_S_mo_411866

theorem OMA.solution : type_of% @OMA.S_mo_411866.main := by exact @OMAAux_S_mo_411866.main_aux
