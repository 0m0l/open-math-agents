import OMAStatements.S_mo_351297

open OMA.S_mo_351297
open BallPDE MeasureTheory Set Filter Topology Laplacian InnerProductSpace

private lemma cubeReal (x : ℝ) : x ^ (3 : ℝ) = x ^ (3 : ℕ) := by
  simpa using Real.rpow_natCast x 3

private lemma negGround {n : ℕ} {t : ℝ} {u : FieldOn n}
    (h : ground 3 t u) : ground 3 t (-u) := by
  obtain ⟨⟨hs, hb, he, hm⟩, hmin⟩ := h
  refine ⟨⟨hs.neg, ?_, ?_, ?_⟩, ?_⟩
  · intro x hx
    simp [hb x hx]
  · intro x hx
    refine ⟨Or.inr ⟨3, by norm_num⟩, ?_⟩
    have eq := (he x hx).2
    rw [cubeReal] at eq
    rw [laplacian_neg, Pi.neg_apply, Pi.neg_apply, cubeReal]
    linarith
  · simpa only [Pi.neg_apply, neg_sq] using hm
  · intro v hv
    have same : energy 3 t (-u) = energy 3 t u := by
      unfold energy
      apply integral_congr_ae
      filter_upwards with x
      simp only [fderiv_neg, norm_neg, Pi.neg_apply, cubeReal]
      ring
    exact same.le.trans (hmin v hv)

theorem OMA.solution : type_of% @OMA.S_mo_351297.main := by
  classical
  intro existsGround
  have hadm : admissible 3 3 := by norm_num [admissible]
  obtain ⟨hfirst, hex⟩ := existsGround 3 3 hadm
  refine ⟨3, 3, hadm, hfirst, ?_⟩
  choose! U hU using hex
  have h1 := hU 1 ⟨zero_lt_one, hfirst⟩
  let V : ℝ → FieldOn 3 := fun t => if t = 1 then -U 1 else U t
  have hV : family 3 V := by
    intro t ht
    by_cases e : t = 1
    · subst t
      simpa [V] using negGround h1
    · simpa [V, e] using hU t ht
  have bad : ∃ W : ℝ → FieldOn 3, family 3 W ∧
      ¬ ContinuousAt (fun t => pairing (U 1) (W t)) 1 := by
    by_cases hc : ContinuousAt (fun t => pairing (U 1) (U t)) 1
    · refine ⟨V, hV, fun hd => ?_⟩
      have eq : pairing (U 1) (U 1) = pairing (U 1) (V 1) := by
        apply tendsto_nhds_unique_of_eventuallyEq (l := 𝓝[≠] (1 : ℝ))
          (hc.tendsto.mono_left nhdsWithin_le_nhds)
          (hd.tendsto.mono_left nhdsWithin_le_nhds)
        filter_upwards [self_mem_nhdsWithin] with t ht
        have ne : t ≠ 1 := ht
        simp [V, ne]
      have pos : 0 < pairing (U 1) (U 1) := by
        simpa only [pairing, pow_two] using h1.1.2.2.2
      have opp : pairing (U 1) (V 1) = -pairing (U 1) (U 1) := by
        simp [V, pairing, integral_neg]
      linarith
    · exact ⟨U, hU, hc⟩
  obtain ⟨W, hw, hn⟩ := bad
  exact ⟨W, U 1, hw, h1.1.1, hn, fun h => hn h.continuousAt⟩
