import OMAStatements.S_arxiv_2308_02186

-- Lemma 5.1 of arXiv:2308.02186. With a = S_p and D = w_{p+1} + ... + w_l ≥ 0 one has S_l = a + D,
-- and all three claims are statements about the floor and fractional part of a and a + D.
-- S_l = a + D is Finset.sum_Ioc_consecutive; then split on floor(a) = floor(a + D) or floor(a) < floor(a + D)
-- and close every implication with omega or linarith.

open OMA.S_arxiv_2308_02186 Finset Int in
theorem OMA.solution : type_of% @OMA.S_arxiv_2308_02186.main := by
  intro M w hw _ p l _ hpl hl
  have hD : 0 ≤ ∑ i ∈ Ioc p l, w i := sum_nonneg fun i hi => (hw i (by simp at hi ⊢; omega)).le
  unfold μ u fract
  rw [show partialSum w l = partialSum w p + _ from (sum_Ioc_consecutive w p.zero_le hpl.le).symm]
  generalize ∑ i ∈ Ioc p l, w i = D at hD ⊢
  generalize partialSum w p = a
  have h1 := floor_le (a + D)
  have h2 := lt_floor_add_one (a + D)
  obtain h | h := (floor_mono (by linarith : a ≤ a + D)).eq_or_lt <;> [rw [← h] at h2 ⊢; have : (⌊a⌋ : ℝ) + 1 ≤ ⌊a + D⌋ := by exact_mod_cast h] <;> split_ands <;> constructor <;> intro <;> first | omega | linarith

