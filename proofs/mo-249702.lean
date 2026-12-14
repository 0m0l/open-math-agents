import OMAStatements.S_mo_249702
import Mathlib



theorem OMA.solution : type_of% @OMA.S_mo_249702.main := by
  intro γ hγ hinj h0 h1 chords
  have hch : chords = {d : ℝ | 0 ≤ d ∧ ∃ s ∈ Set.Icc (0 : ℝ) 1, ∃ t ∈ Set.Icc (0 : ℝ) 1,
      γ t - γ s = (d, 0)} := rfl
  clear_value chords
  subst hch
  have hx : ContinuousOn (fun t => (γ t).1) (Set.Icc (0:ℝ) 1) :=
    continuous_fst.comp_continuousOn hγ
  have hy : ContinuousOn (fun t => (γ t).2) (Set.Icc (0:ℝ) 1) :=
    continuous_snd.comp_continuousOn hγ
  have hy0 : (γ 0).2 = 0 := by rw [h0]
  have hy1 : (γ 1).2 = 0 := by rw [h1]
  refine ⟨?_, ?_, ?_⟩
  · have hG : ContinuousOn (fun p : ℝ × ℝ => γ p.2 - γ p.1)
        (Set.Icc (0:ℝ) 1 ×ˢ Set.Icc (0:ℝ) 1) := by
      apply ContinuousOn.sub
      · exact hγ.comp continuous_snd.continuousOn (fun p hp => hp.2)
      · exact hγ.comp continuous_fst.continuousOn (fun p hp => hp.1)
    have hC : IsClosed {q : ℝ × ℝ | q.2 = 0 ∧ 0 ≤ q.1} :=
      (isClosed_eq continuous_snd continuous_const).inter
        (isClosed_le continuous_const continuous_fst)
    have hS : IsCompact (Set.Icc (0:ℝ) 1 ×ˢ Set.Icc (0:ℝ) 1) := isCompact_Icc.prod isCompact_Icc
    have hK : IsCompact ((Set.Icc (0:ℝ) 1 ×ˢ Set.Icc (0:ℝ) 1)
        ∩ (fun p : ℝ × ℝ => γ p.2 - γ p.1) ⁻¹' {q : ℝ × ℝ | q.2 = 0 ∧ 0 ≤ q.1}) :=
      hS.of_isClosed_subset (hG.preimage_isClosed_of_isClosed hS.isClosed hC)
        Set.inter_subset_left
    have himg : {d : ℝ | 0 ≤ d ∧ ∃ s ∈ Set.Icc (0 : ℝ) 1, ∃ t ∈ Set.Icc (0 : ℝ) 1,
        γ t - γ s = (d, 0)}
        = (fun p : ℝ × ℝ => (γ p.2 - γ p.1).1) '' ((Set.Icc (0:ℝ) 1 ×ˢ Set.Icc (0:ℝ) 1)
          ∩ (fun p : ℝ × ℝ => γ p.2 - γ p.1) ⁻¹' {q : ℝ × ℝ | q.2 = 0 ∧ 0 ≤ q.1}) := by
      ext d
      constructor
      · rintro ⟨hd, s, hs, t, ht, hst⟩
        refine ⟨(s, t), ⟨⟨hs, ht⟩, ?_⟩, ?_⟩
        · show (γ t - γ s).2 = 0 ∧ 0 ≤ (γ t - γ s).1
          rw [hst]
          exact ⟨rfl, hd⟩
        · show (γ t - γ s).1 = d
          rw [hst]
      · rintro ⟨⟨s, t⟩, ⟨⟨hs, ht⟩, hq2, hq1⟩, rfl⟩
        exact ⟨hq1, s, hs, t, ht, Prod.ext rfl hq2⟩
    rw [himg]
    exact hK.image_of_continuousOn
      ((continuous_fst.comp_continuousOn hG).mono Set.inter_subset_left)
  · exact ⟨zero_le_one, 0, ⟨le_rfl, zero_le_one⟩, 1, ⟨zero_le_one, le_rfl⟩, by
      rw [h1, h0]
      simp⟩
  · rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨η, hη, hunif⟩ := Metric.uniformContinuousOn_iff.mp
      (isCompact_Icc.uniformContinuousOn_of_continuous hx) ε hε
    have helper : ∀ f : ℝ → ℝ, ContinuousOn f (Set.Icc (0:ℝ) 1) → ∀ t₀ ∈ Set.Ioo (0:ℝ) 1,
        (∀ t ∈ Set.Icc (0:ℝ) 1, f t ≤ f t₀) →
        ∃ s ∈ Set.Icc (0:ℝ) 1, ∃ t ∈ Set.Icc (0:ℝ) 1, s ≠ t ∧ dist s t < η ∧ f s = f t := by
      intro f hf t₀ ht₀ hmax
      obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = min (η / 3) (min t₀ (1 - t₀)) := ⟨_, rfl⟩
      have hδpos : 0 < δ := by
        rw [hδ]
        exact lt_min (by positivity) (lt_min ht₀.1 (by linarith [ht₀.2]))
      have hδ1 : δ ≤ η / 3 := by
        rw [hδ]
        exact min_le_left _ _
      have hδ2 : δ ≤ t₀ := by
        rw [hδ]
        exact (min_le_right _ _).trans (min_le_left _ _)
      have hδ3 : δ ≤ 1 - t₀ := by
        rw [hδ]
        exact (min_le_right _ _).trans (min_le_right _ _)
      have hs1 : t₀ - δ ∈ Set.Icc (0:ℝ) 1 := ⟨by linarith, by linarith [ht₀.2]⟩
      have ht1 : t₀ + δ ∈ Set.Icc (0:ℝ) 1 := ⟨by linarith [ht₀.1], by linarith⟩
      have ht₀' : t₀ ∈ Set.Icc (0:ℝ) 1 := ⟨ht₀.1.le, ht₀.2.le⟩
      obtain ⟨c, hc⟩ : ∃ c : ℝ, c = max (f (t₀ - δ)) (f (t₀ + δ)) := ⟨_, rfl⟩
      have hc1 : f (t₀ - δ) ≤ c := by
        rw [hc]
        exact le_max_left _ _
      have hc2 : f (t₀ + δ) ≤ c := by
        rw [hc]
        exact le_max_right _ _
      have hc3 : c ≤ f t₀ := by
        rw [hc]
        exact max_le (hmax _ hs1) (hmax _ ht1)
      have hsub1 : Set.Icc (t₀ - δ) t₀ ⊆ Set.Icc (0:ℝ) 1 := Set.Icc_subset_Icc hs1.1 ht₀'.2
      have hsub2 : Set.Icc t₀ (t₀ + δ) ⊆ Set.Icc (0:ℝ) 1 := Set.Icc_subset_Icc ht₀'.1 ht1.2
      obtain ⟨s, hs, hfs⟩ := intermediate_value_Icc (by linarith : t₀ - δ ≤ t₀)
        (hf.mono hsub1) ⟨hc1, hc3⟩
      obtain ⟨t, ht, hft⟩ := intermediate_value_Icc' (by linarith : t₀ ≤ t₀ + δ)
        (hf.mono hsub2) ⟨hc2, hc3⟩
      by_cases hst : s = t
      · have hs0 : s = t₀ := le_antisymm hs.2 (by
          rw [hst]
          exact ht.1)
        have hcM : c = f t₀ := by rw [← hfs, hs0]
        rcases max_cases (f (t₀ - δ)) (f (t₀ + δ)) with ⟨hm, _⟩ | ⟨hm, _⟩
        · refine ⟨t₀ - δ, hs1, t₀, ht₀', (by linarith : t₀ - δ < t₀).ne, ?_,
            hm.symm.trans (hc.symm.trans hcM)⟩
          rw [Real.dist_eq, abs_of_neg (by linarith)]
          linarith
        · refine ⟨t₀, ht₀', t₀ + δ, ht1, (by linarith : t₀ < t₀ + δ).ne, ?_,
            (hm.symm.trans (hc.symm.trans hcM)).symm⟩
          rw [Real.dist_eq, abs_of_neg (by linarith)]
          linarith
      · refine ⟨s, hsub1 hs, t, hsub2 ht, hst, ?_, by rw [hfs, hft]⟩
        rw [Real.dist_eq, abs_lt]
        constructor <;> linarith [hs.1, hs.2, ht.1, ht.2]
    have hpair : ∃ s ∈ Set.Icc (0:ℝ) 1, ∃ t ∈ Set.Icc (0:ℝ) 1, s ≠ t ∧ dist s t < η
        ∧ (γ s).2 = (γ t).2 := by
      obtain ⟨tM, htM, hMax⟩ := isCompact_Icc.exists_isMaxOn
        (Set.nonempty_Icc.mpr zero_le_one) hy
      obtain ⟨tm, htm, hMin⟩ := isCompact_Icc.exists_isMinOn
        (Set.nonempty_Icc.mpr zero_le_one) hy
      by_cases hMint : tM ∈ Set.Ioo (0:ℝ) 1
      · exact helper (fun t => (γ t).2) hy tM hMint (fun t ht => isMaxOn_iff.mp hMax t ht)
      · by_cases hmint : tm ∈ Set.Ioo (0:ℝ) 1
        · obtain ⟨s, hs, t, ht, hne, hd, hf⟩ := helper (fun t => -(γ t).2) hy.neg tm hmint
            (fun t ht => neg_le_neg (isMinOn_iff.mp hMin t ht))
          exact ⟨s, hs, t, ht, hne, hd, neg_injective hf⟩
        · have hM0 : (γ tM).2 = 0 := by
            rcases eq_or_lt_of_le htM.1 with h | h
            · rw [← h]
              exact hy0
            · rcases eq_or_lt_of_le htM.2 with h' | h'
              · rw [h']
                exact hy1
              · exact absurd ⟨h, h'⟩ hMint
          have hm0 : (γ tm).2 = 0 := by
            rcases eq_or_lt_of_le htm.1 with h | h
            · rw [← h]
              exact hy0
            · rcases eq_or_lt_of_le htm.2 with h' | h'
              · rw [h']
                exact hy1
              · exact absurd ⟨h, h'⟩ hmint
          have hzero : ∀ t ∈ Set.Icc (0:ℝ) 1, (γ t).2 = 0 := by
            intro t ht
            have h1' : (γ t).2 ≤ (γ tM).2 := isMaxOn_iff.mp hMax t ht
            have h2' : (γ tm).2 ≤ (γ t).2 := isMinOn_iff.mp hMin t ht
            linarith
          have hmpos : 0 < min (η / 2) 1 := lt_min (by positivity) one_pos
          refine ⟨0, ⟨le_rfl, zero_le_one⟩, min (η/2) 1, ⟨hmpos.le, min_le_right _ _⟩,
            hmpos.ne, ?_, ?_⟩
          · rw [Real.dist_eq, zero_sub, abs_neg, abs_of_pos hmpos]
            exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
          · rw [hy0, hzero _ ⟨hmpos.le, min_le_right _ _⟩]
    obtain ⟨s, hs, t, ht, hne, hdist, hyst⟩ := hpair
    have hxne : (γ s).1 ≠ (γ t).1 := by
      intro hxe
      exact hne (hinj hs ht (Prod.ext hxe hyst))
    have hsmall : dist ((γ s).1) ((γ t).1) < ε := hunif s hs t ht hdist
    rw [Real.dist_eq, abs_lt] at hsmall
    rcases lt_or_gt_of_ne hxne with hlt | hgt
    · refine ⟨(γ t).1 - (γ s).1, ⟨⟨by linarith, s, hs, t, ht, Prod.ext rfl (by
        show (γ t).2 - (γ s).2 = 0
        rw [hyst]
        ring)⟩, ?_⟩, ?_⟩
      · intro h
        rw [Set.mem_singleton_iff] at h
        linarith
      · rw [Real.dist_eq, zero_sub, abs_neg, abs_of_pos (by linarith)]
        linarith [hsmall.1]
    · refine ⟨(γ s).1 - (γ t).1, ⟨⟨by linarith, t, ht, s, hs, Prod.ext rfl (by
        show (γ s).2 - (γ t).2 = 0
        rw [hyst]
        ring)⟩, ?_⟩, ?_⟩
      · intro h
        rw [Set.mem_singleton_iff] at h
        linarith
      · rw [Real.dist_eq, zero_sub, abs_neg, abs_of_pos (by linarith)]
        linarith [hsmall.2]
