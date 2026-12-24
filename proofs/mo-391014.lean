import OMAStatements.S_mo_391014

open OMA.S_mo_391014 Polynomial

namespace HullProof

private theorem nonempty {K : Set ℂ} {z : ℂ} (hz : z ∈ polyHull K) :
    K.Nonempty := by
  by_contra h
  have h1 := hz (1 : Polynomial ℂ)
  simp [Set.not_nonempty_iff_eq_empty.mp h, Real.sSup_empty] at h1
  exact one_pos.not_ge h1

private theorem bound {K : Set ℂ} {z : ℂ} (hz : z ∈ polyHull K)
    (p : Polynomial ℂ) {b : ℝ} (h : ∀ w ∈ K, ‖p.eval w‖ ≤ b) :
    ‖p.eval z‖ ≤ b := by
  refine (hz p).trans (csSup_le ((nonempty hz).image _) ?_)
  rintro _ ⟨w, hw, rfl⟩
  exact h w hw

private theorem extensive (K : Set ℂ) (hK : IsCompact K) : K ⊆ polyHull K := by
  intro z hz p
  exact le_csSup (hK.bddAbove_image p.continuous.norm.continuousOn)
    (Set.mem_image_of_mem _ hz)

end HullProof

open HullProof

theorem OMA.solution : type_of% @OMA.S_mo_391014.main := by
  refine ⟨extensive, ?_, ?_, ?_⟩
  · intro K₁ K₂ h₂ hsub z hz p
    exact bound hz p (fun w hw => extensive K₂ h₂ (hsub hw) p)
  · intro K hK
    apply Set.Subset.antisymm
    · intro z hz p
      exact bound hz p (fun w hw => hw p)
    · intro z hz p
      refine bound hz p ?_
      intro w hw
      refine le_csSup ?_ (Set.mem_image_of_mem _ (extensive K hK hw))
      refine ⟨sSup ((fun u => ‖p.eval u‖) '' K), ?_⟩
      rintro _ ⟨u, hu, rfl⟩
      exact hu p
  · intro c r
    refine Set.Subset.antisymm ?_ (extensive _ (isCompact_closedBall c r))
    intro z hz
    rw [Metric.mem_closedBall, dist_eq_norm]
    have h := bound hz (X - C c) (b := r) (by
      intro w hw
      simpa [Metric.mem_closedBall, dist_eq_norm] using hw)
    simpa using h
