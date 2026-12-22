import OMAStatements.S_mo_439337

open OMA.S_mo_439337

theorem OMA.solution : type_of% @OMA.S_mo_439337.main := by
  intro γ γ' c _hc hper hd
  ext p
  constructor
  · rintro ⟨t, h, _⟩
    exact ⟨t, h⟩
  · rintro ⟨t0, ht0⟩
    set f : ℝ → ℝ := fun t => ‖γ t - p‖ ^ 2 with hf
    have hγc : Continuous γ := continuous_iff_continuousAt.2 fun t => (hd t).continuousAt
    have hfc : Continuous f := by
      rw [hf]; fun_prop
    have hfper : Function.Periodic f 1 := by
      intro t
      simp only [hf, hper t]
    obtain ⟨s, -, hs⟩ := isCompact_Icc.exists_isMinOn
      (Set.nonempty_Icc.2 (zero_le_one : (0:ℝ) ≤ 1)) hfc.continuousOn
    have hglob : ∀ t, f s ≤ f t := by
      intro t
      obtain ⟨y, hy, hty⟩ := hfper.exists_mem_Ico₀ one_pos t
      rw [hty]
      exact hs (Set.Ico_subset_Icc_self hy)
    have hloc : IsLocalMin f s :=
      Filter.Eventually.of_forall (fun t => hglob t)
    have hder : HasDerivAt f (2 * inner ℝ (γ s - p) (γ' s)) s :=
      ((hd s).sub_const p).norm_sq
    have h0 := hloc.hasDerivAt_eq_zero hder
    refine ⟨s, ?_, ?_⟩
    · have h1 : f s ≤ f t0 := hglob t0
      simp only [hf] at h1
      rw [dist_comm, dist_eq_norm] at ht0 ⊢
      have a := norm_nonneg (γ s - p)
      have b := norm_nonneg (γ t0 - p)
      nlinarith
    · have : inner ℝ (γ s - p) (γ' s) = 0 := by linarith
      rw [← neg_sub, inner_neg_left, this, neg_zero]
