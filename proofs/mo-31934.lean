import OMAStatements.S_mo_31934

open Set Metric

theorem OMA.solution : type_of% @OMA.S_mo_31934.main := by
  classical
  intro A S
  refine ⟨?_, fun ⟨hA, hS⟩ => ⟨0, hS.countable, hS.pairwise _, differentiable_const 0,
    fun _ _ => rfl, fun _ => by simpa using hA, fun _ hp _ hq h => absurd (hS hp hq) h⟩⟩
  rintro ⟨v, _, _, hvd, hv0, hva, hvj⟩
  refine ⟨(norm_nonneg _).trans (hva 0), fun p hp q hq => by_contra fun hpq => ?_⟩
  obtain ⟨T, γ, hT, hγ0, hγT, hγc, hγd, _⟩ := hvj p hp q hq hpq
  obtain ⟨K, hK, hB⟩ := (hvd p).hasFDerivAt.isBigO_sub.exists_nonneg
  obtain ⟨δ, hδ, hB⟩ := Metric.eventually_nhds_iff.mp hB.bound
  set Z := {t ∈ Icc 0 T | γ t = p}
  have hZb : BddAbove Z := ⟨T, fun _ h => h.1.2⟩
  have ht₀ : sSup Z ∈ Z :=
    (hγc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton).csSup_mem
      ⟨0, left_mem_Icc.mpr hT.le, hγ0⟩ hZb
  set t₀ := sSup Z
  obtain ⟨η, hη, hηd⟩ := Metric.continuousWithinAt_iff.mp (hγc t₀ ht₀.1) δ hδ
  set t₁ := min T (t₀ + η / 2)
  have htlt : t₀ < t₁ := lt_min (lt_of_le_of_ne ht₀.1.2 fun h => hpq (by rw [← ht₀.2, h, hγT]))
    (by linarith)
  have hsub : Icc t₀ t₁ ⊆ Icc 0 T := fun _ h => ⟨ht₀.1.1.trans h.1, h.2.trans (min_le_left _ _)⟩
  have hz := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
    (f := fun t => γ t - p)
    (f' := fun t => if HasDerivWithinAt γ 0 (Ici t) t then 0 else v (γ t))
    (K := K) ((hγc.mono hsub).sub continuousOn_const)
    (fun t h => by
      split_ifs with h0
      · exact h0.sub_const p
      · exact ((hγd t ⟨ht₀.1.1.trans h.1, h.2.trans_le (min_le_left _ _)⟩).resolve_left h0).sub_const p)
    (sub_eq_zero.mpr ht₀.2)
    (fun t h => by
      split_ifs with h0
      · simp; positivity
      · have := hB (ht₀.2 ▸ hηd (hsub ⟨h.1, h.2.le⟩) (by
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr h.1)]
          linarith [h.2, min_le_right T (t₀ + η / 2)]))
        simpa [hv0 p hp] using this)
    t₁ (right_mem_Icc.mpr htlt.le)
  exact not_le_of_gt htlt (le_csSup hZb ⟨⟨ht₀.1.1.trans htlt.le, min_le_left _ _⟩, sub_eq_zero.mp hz⟩)
