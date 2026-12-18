import OMAStatements.S_mo_391014

open OMA.S_mo_391014

private lemma polyHull_empty : polyHull ∅ = ∅ := by
  ext z
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hz
  have h1 := hz 1
  simp only [Polynomial.eval_one, norm_one, Set.image_empty, Real.sSup_empty] at h1
  linarith

private lemma subset_polyHull_of_compact {K : Set ℂ} (hK : IsCompact K) : K ⊆ polyHull K := by
  intro z hz p
  have hbdd : BddAbove ((fun w => ‖p.eval w‖) '' K) :=
    (hK.image (continuous_norm.comp p.continuous)).bddAbove
  exact le_csSup hbdd ⟨z, hz, rfl⟩

theorem OMA.solution : type_of% @OMA.S_mo_391014.main := by
  refine ⟨fun K hK => subset_polyHull_of_compact hK, ?_, ?_, ?_⟩
  · intro K₁ K₂ hK₂ hsub z hz p
    rcases K₁.eq_empty_or_nonempty with rfl | hne
    · rw [polyHull_empty] at hz
      exact False.elim hz
    · have hbdd : BddAbove ((fun w => ‖p.eval w‖) '' K₂) :=
        (hK₂.image (continuous_norm.comp p.continuous)).bddAbove
      exact le_trans (hz p) (csSup_le_csSup hbdd (hne.image _) (Set.image_mono hsub))
  · intro K hK
    apply Set.Subset.antisymm
    · intro z hz p
      rcases (polyHull K).eq_empty_or_nonempty with hemp | hne
      · rw [hemp] at hz
        rw [polyHull_empty] at hz
        exact False.elim hz
      · have hle : sSup ((fun w => ‖p.eval w‖) '' polyHull K) ≤
            sSup ((fun w => ‖p.eval w‖) '' K) := by
          apply csSup_le (hne.image _)
          rintro _ ⟨w, hw, rfl⟩
          exact hw p
        exact le_trans (hz p) hle
    · intro z hz p
      have hbdd : BddAbove ((fun w => ‖p.eval w‖) '' polyHull K) := by
        refine ⟨sSup ((fun w => ‖p.eval w‖) '' K), ?_⟩
        rintro _ ⟨w, hw, rfl⟩
        exact hw p
      exact le_csSup hbdd ⟨z, hz, rfl⟩
  · intro c r
    apply Set.Subset.antisymm
    · intro z hz
      rcases lt_or_ge r 0 with hr | hr
      · have hemp : Metric.closedBall c r = ∅ := Metric.closedBall_eq_empty.mpr hr
        rw [hemp, polyHull_empty] at hz
        exact False.elim hz
      · have hne : (Metric.closedBall c r).Nonempty := ⟨c, Metric.mem_closedBall_self hr⟩
        have hp := hz (Polynomial.X - Polynomial.C c)
        simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at hp
        have hsup : sSup ((fun w => ‖w - c‖) '' Metric.closedBall c r) ≤ r := by
          apply csSup_le (hne.image _)
          rintro _ ⟨w, hw, rfl⟩
          simpa [dist_eq_norm] using Metric.mem_closedBall.mp hw
        rw [Metric.mem_closedBall, dist_eq_norm]
        exact le_trans hp hsup
    · exact subset_polyHull_of_compact (isCompact_closedBall c r)
