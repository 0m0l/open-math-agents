import OMAStatements.S_mo_102456

/-! The constant-coefficient case of https://mathoverflow.net/questions/102456.
The earlier formal proof is credited to @Solfanbtc. -/

open Polynomial Function OMA.S_mo_102456

private lemma root_iff {p : ℂ[X]} {z : ℂ} :
    z ∈ p.rootSet ℂ ↔ p ≠ 0 ∧ p.eval z = 0 := by
  simp [mem_rootSet, aeval_def]

private lemma shiftedPower {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (n : ℕ) :
    Confined (((X : ℂ[X]) - C (x : ℂ))^n) := by
  intro z hz
  have h : (z - (x : ℂ))^n = 0 := by simpa using (root_iff.mp hz).2
  exact ⟨x, hx, (sub_eq_zero.mp (eq_zero_of_pow_eq_zero h)).symm⟩

private lemma shift {N : ℕ} (c : Fin (N+1) → ℂ) (p : ℂ[X]) :
    applyDiff c (p.comp (X - C 1)) = (applyDiff c p).comp (X - C 1) := by
  have h : Function.Commute (derivative : ℂ[X] → ℂ[X]) (fun q => q.comp (X - C 1)) :=
    fun q => by simp [derivative_comp]
  simp only [applyDiff, sum_comp, mul_comp, C_comp]
  exact Finset.sum_congr rfl fun j _ => congrArg (C (c j) * ·) ((h.iterate_left j.val) p)

private lemma diffCoeff {N : ℕ} (c : Fin (N+1) → ℂ) (i : Fin (N+1)) :
    (applyDiff c (X^N)).coeff (N-i.val) = c i * (N.descFactorial i.val : ℂ) := by
  simp only [applyDiff, finsetSum_coeff, iterate_derivative_X_pow_eq_C_mul, coeff_C_mul,
    coeff_X_pow, mul_ite, mul_zero, mul_one]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    have h : N - i.val ≠ N - j.val := by
      have := i.isLt
      have := j.isLt
      exact fun e => hj (Fin.ext (by omega))
    simp [h]
  · simp

private lemma derivativeConfined {p : ℂ[X]} (hp : Confined p) : Confined p.derivative := by
  by_cases h : 0 < p.degree
  · exact (rootSet_derivative_subset_convexHull_rootSet h).trans
      (convexHull_min hp ((convex_Icc (0 : ℝ) 1).linear_image Complex.ofRealCLM.toLinearMap))
  · rw [eq_C_of_degree_le_zero (le_of_not_gt h), derivative_C]
    simp [Confined]

theorem OMA.solution : type_of% @OMA.S_mo_102456.main := by
  intro N c
  constructor
  · intro h
    let K := applyDiff c (X^N)
    have hK : Confined K := h _ (by simpa using shiftedPower (x := 0) (by norm_num) N)
    have hs : Confined (K.comp (X-C 1)) := by
      rw [← shift]
      apply h
      simpa using shiftedPower (x := 1) (by norm_num) N
    have hr : ∀ z ∈ K.roots, z = 0 := by
      intro z hz
      have hk := ne_zero_of_mem_roots hz
      have he := (mem_roots hk).mp hz
      have hks : K.comp (X-C 1) ≠ 0 := by
        intro hzero
        exact hk ((comp_eq_zero_iff.mp hzero).resolve_right fun hg => by
          simpa only [natDegree_X_sub_C, natDegree_C, Nat.one_ne_zero] using
            congrArg natDegree hg.2)
      obtain ⟨x,hx,rfl⟩ := hK (root_iff.mpr ⟨hk,he⟩)
      have hroot : (x : ℂ) + 1 ∈ (K.comp (X-C 1)).rootSet ℂ :=
        root_iff.mpr ⟨hks, by simpa [eval_comp] using he⟩
      obtain ⟨y,hy,hyx⟩ := hs hroot
      have hxy := congrArg Complex.re hyx
      simp at hxy
      have hx0 : x = 0 := by linarith [hx.1, hy.2]
      simp [hx0]
    have hm : K = C K.leadingCoeff * X^K.roots.card := by
      conv_lhs => rw [(IsAlgClosed.splits K).eq_prod_roots]
      rw [Multiset.eq_replicate_card.mpr hr]
      simp
    let i : Fin (N+1) := ⟨N-K.roots.card, by omega⟩
    refine ⟨i, fun j hj => ?_⟩
    have hjN := Nat.le_of_lt_succ j.isLt
    have hd : N-j.val ≠ K.roots.card := by
      intro e
      apply hj
      exact Fin.ext (show j.val = N-K.roots.card by omega)
    have hc : K.coeff (N-j.val) = 0 := by
      conv_lhs => rw [hm]
      simp [coeff_X_pow, hd]
    exact (mul_eq_zero.mp ((diffCoeff c j).symm.trans hc)).resolve_right
      (by exact_mod_cast (Nat.descFactorial_pos.mpr hjN).ne')
  · rintro ⟨i, hi⟩ p hp
    rw [applyDiff, Finset.sum_eq_single i]
    · have hd (j : ℕ) : Confined (derivative^[j] p) := by
        induction j with
        | zero => exact hp
        | succ j ih => exact (iterate_succ_apply' ..).symm ▸ derivativeConfined ih
      intro z hz
      obtain ⟨hn, he⟩ := root_iff.mp hz
      have hn' : derivative^[i.val] p ≠ 0 := fun h => hn (by simp [h])
      have hc : c i ≠ 0 := fun h => hn (by simp [h])
      exact hd _ (root_iff.mpr ⟨hn', by simpa [hc] using he⟩)
    · intro j _ hj
      simp [hi j hj]
    · simp
