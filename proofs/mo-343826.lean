import OMAStatements.S_mo_343826

-- Credit: @mjkang-estrella

namespace OMA.P_mo_343826

/-- Negativity lemma, nonnegativity part. -/
theorem neg_lemma {ι : Type} [Fintype ι] (M : Matrix ι ι ℝ)
    (hoff : ∀ i j, i ≠ j → 0 ≤ M i j)
    (hneg : ∀ v : ι → ℝ, v ≠ 0 → v ⬝ᵥ M.mulVec v < 0)
    (a : ι → ℝ) (ha : ∀ j, M.mulVec a j ≤ 0) : ∀ i, 0 ≤ a i := by
  set v : ι → ℝ := fun i => max (-a i) 0 with hv
  set p : ι → ℝ := fun i => max (a i) 0 with hp
  have hv0 : ∀ i, 0 ≤ v i := fun i => le_max_right _ _
  have hp0 : ∀ i, 0 ≤ p i := fun i => le_max_right _ _
  have hapv : a = p - v := by
    funext i
    simp only [hp, hv, Pi.sub_apply]
    rcases le_total 0 (a i) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
  have hdisj : ∀ i, v i * p i = 0 := by
    intro i
    simp only [hp, hv]
    rcases le_total 0 (a i) with h | h
    · rw [max_eq_right (by linarith : -a i ≤ 0)]; ring
    · rw [max_eq_right h]; ring
  have hexp : ∀ w : ι → ℝ, v ⬝ᵥ M.mulVec w = ∑ i, ∑ j, v i * M i j * w j := by
    intro w
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]
  have h1 : 0 ≤ v ⬝ᵥ M.mulVec p := by
    rw [hexp]
    apply Finset.sum_nonneg
    intro i _
    apply Finset.sum_nonneg
    intro j _
    by_cases hij : i = j
    · subst hij
      have := hdisj i
      have e : v i * M i i * p i = M i i * (v i * p i) := by ring
      rw [e, this, mul_zero]
    · exact mul_nonneg (mul_nonneg (hv0 i) (hoff i j hij)) (hp0 j)
  have h2 : v ⬝ᵥ M.mulVec a ≤ 0 := by
    simp only [dotProduct]
    apply Finset.sum_nonpos
    intro i _
    exact mul_nonpos_of_nonneg_of_nonpos (hv0 i) (ha i)
  have h3 : v ⬝ᵥ M.mulVec a = v ⬝ᵥ M.mulVec p - v ⬝ᵥ M.mulVec v := by
    rw [hapv, Matrix.mulVec_sub, dotProduct_sub]
  have hvz : v = 0 := by
    by_contra hne
    have := hneg v hne
    linarith
  intro i
  have : a i = p i - v i := by rw [hapv]; rfl
  rw [this, hvz]
  simpa using hp0 i

end OMA.P_mo_343826

theorem OMA.solution : type_of% @OMA.S_mo_343826.main := by
  intro ι _ M _ hoff hneg a ha
  refine ⟨OMA.P_mo_343826.neg_lemma M hoff hneg a ha, ?_⟩
  intro h0
  have hna : ∀ j, M.mulVec (-a) j ≤ 0 := by
    intro j
    rw [Matrix.mulVec_neg, Pi.neg_apply, h0 j, neg_zero]
  have hn := OMA.P_mo_343826.neg_lemma M hoff hneg (-a) hna
  have hp := OMA.P_mo_343826.neg_lemma M hoff hneg a ha
  funext i
  have := hn i
  simp only [Pi.neg_apply] at this
  have := hp i
  simp only [Pi.zero_apply]
  linarith
