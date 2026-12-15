import OMAStatements.S_mo_473961
open OMA.S_mo_473961 Real

-- Each balance claim is one simp only call with factor or clip; the counterexample is a single norm_num.
theorem balance {S : Type*} [Fintype S] {w : S → ℝ} {q a : S → S → ℝ}
    (h : ∀ x y, w x * q x y * a x y = w y * q y x * a y x) : ∀ y, step w q a y = w y := fun y => by
  simp only [step, h _ y, mul_assoc, ← Finset.mul_sum]; ring

theorem factor (f b : ℝ) (hf : 0 < f) : f * min 1 (b / f) = min f b := by
  rw [mul_min_of_nonneg _ _ hf.le, mul_one, mul_div_cancel₀ _ hf.ne']

theorem clip (f b : ℝ) (hf : 0 ≤ f) (hb : 0 ≤ b) : f * accept f b = min f b := by
  rcases hf.eq_or_lt with h | h
  · simp [← h, hb]
  · rw [accept, if_neg h.ne', factor _ _ h]

theorem OMA.solution : type_of% @OMA.S_mo_473961.main := by
  classical
  refine ⟨fun S _ E q hq _ => balance fun x z => ?_, fun D _ _ hb => let ⟨j, _, hj⟩ := Finset.exists_of_ssubset hb; ⟨1, fun i => if i = j then 1/2 else 1, fun i => ⟨one_pos, by positivity⟩, fun i hi => (if_neg (ne_of_mem_of_not_mem hi hj)).symm, by norm_num⟩, fun S D _ _ l hl q hq _ => balance fun x z => ?_, ⟨fun i x => if x then ![2, 2, 1/4] i else 1, by norm_num [Fin.forall_fin_succ, step, Fin.sum_univ_succ, Fin.prod_univ_succ]⟩, fun S D _ _ l hl q _ _ hq => balance fun x z => ?_⟩
  · simp only [← neg_sub_neg (E _), exp_sub, div_mul_eq_mul_div, div_div, factor _ _ (mul_pos (exp_pos _) (hq _ _)), min_comm]
  · have h (x z : S) : 0 ≤ (∏ i, l i x) * q x z := mul_nonneg (Finset.prod_nonneg fun i _ => (hl i x).le) (hq x z)
    simp only [clip _ _ (h _ _) (h _ _), min_comm]
  · simp only [mul_right_comm _ (q _ _), hq x z, ← Finset.prod_mul_distrib, factor _ _ (hl _ _), min_comm (l _ x)]
