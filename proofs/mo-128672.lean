import OMAStatements.S_mo_128672

-- Credit: @menelikbaye-digitalmethod

open OMA.S_mo_128672

private theorem term_strict {z s t : ℝ} (hz : z ≠ 0) (hs : 0 < s) (hst : s < t) :
    z * Real.exp (z / t) < z * Real.exp (z / s) := by
  have hi : t⁻¹ < s⁻¹ := by simpa using one_div_lt_one_div_of_lt hs hst
  simp only [div_eq_mul_inv]
  rcases lt_or_gt_of_ne hz with hn | hp
  · exact mul_lt_mul_of_neg_left (Real.exp_lt_exp.mpr (mul_lt_mul_of_neg_left hi hn)) hn
  · exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left hi hp)) hp

private theorem bracket {m : ℕ} (s : Fin (m+2) → ℝ) {C : ℝ}
    (hl : s (Fin.last (m+1)) ≤ C) (h0 : C ≤ s 0) :
    ∃ j : Fin (m+1), s j.succ ≤ C ∧ C ≤ s j.castSucc := by
  by_contra h
  have step (j : Fin (m+1)) (hj : C ≤ s j.castSucc) : C < s j.succ :=
    lt_of_not_ge (fun hj' => h ⟨j, hj', hj⟩)
  have all (j : Fin (m+2)) : C ≤ s j :=
    Fin.induction h0 (fun i ih => (step i ih).le) j
  exact (not_lt_of_ge hl) (by simpa using step (Fin.last m) (all _))

theorem OMA.solution : type_of% @OMA.S_mo_128672.main := by
  intro m grid hpos hgrid
  let init : Fin (m+2) → ℝ := fun _ => 0
  let upd := fun (s : Fin (m+2) → ℝ) (z : ℝ) (k : Fin (m+2)) =>
    s k + z * Real.exp (z / grid k)
  refine ⟨init, upd, ?_⟩
  intro x n C
  dsimp only
  let F (t : ℝ) := ∑ i ∈ Finset.range n, x i * Real.exp (x i / t)
  have state (k : Fin (m+2)) : streamState init upd x n k = F (grid k) := by
    dsimp [F]
    induction n with
    | zero => simp [streamState, init]
    | succ n ih =>
      rw [Finset.sum_range_succ]
      exact congrArg (· + x n * Real.exp (x n / grid k)) ih
  have weakTerm (i : ℕ) {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) :
      x i * Real.exp (x i / t) ≤ x i * Real.exp (x i / s) := by
    rcases hst.eq_or_lt with rfl | lt
    · rfl
    by_cases hz : x i = 0
    · simp [hz]
    exact (term_strict hz hs lt).le
  have decreasing {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) : F t ≤ F s :=
    Finset.sum_le_sum (fun i _ => weakTerm i hs hst)
  have strict (hn : ∃ i < n, x i ≠ 0) {s t : ℝ} (hs : 0 < s) (hst : s < t) :
      F t < F s := by
    obtain ⟨i, hin, hi⟩ := hn
    exact Finset.sum_lt_sum (fun j _ => weakTerm j hs hst.le)
      ⟨i, Finset.mem_range.mpr hin, term_strict hi hs hst⟩
  refine ⟨state, ?_, ?_, ?_⟩
  · rintro ⟨hl, h0⟩
    obtain ⟨j, hj, hj'⟩ := bracket _ hl h0
    refine ⟨j, hj, hj', ?_⟩
    rw [state] at hj hj'
    have order := (hgrid j.castSucc_lt_succ).le
    have hc : ContinuousOn F (Set.Icc (grid j.castSucc) (grid j.succ)) := by
      apply continuousOn_finsetSum
      intro i _
      exact continuousOn_const.mul (Real.continuous_exp.continuousOn.comp
        (continuousOn_const.div continuousOn_id (fun t ht => ((hpos _).trans_le ht.1).ne'))
        (fun _ _ => Set.mem_univ _))
    obtain ⟨T, hT, heq⟩ := intermediate_value_Icc' order hc (show C ∈ Set.Icc _ _ from ⟨hj,hj'⟩)
    refine ⟨T, hT, heq, abs_le.mpr ⟨by linarith [hT.1], by linarith [hT.2]⟩, ?_⟩
    intro hn T' ht' hT'
    change F T' = C at hT'
    have ht := (hpos _).trans_le hT.1
    rcases lt_trichotomy T' T with lt | eq | gt
    · exact False.elim ((strict hn ht' lt).ne (heq.trans hT'.symm))
    · exact eq
    · exact False.elim ((strict hn ht gt).ne (hT'.trans heq.symm))
  · intro h T ht
    rw [state] at h
    exact ((decreasing (hpos _) ht).trans_lt h).ne
  · intro h T ht hlast
    rw [state] at h
    exact (h.trans_le (decreasing ht hlast)).ne'
