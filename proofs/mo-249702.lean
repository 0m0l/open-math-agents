import OMAStatements.S_mo_249702

/-!
# Proof for MathOverflow 249702

Proves `OMA.S_mo_249702.main`: for any simple continuous plane arc `γ : [0, 1] → ℝ × ℝ` from
`(0, 0)` to `(1, 0)`, the horizontal chord set `chords` is compact, contains `1`, and has `0` as
an accumulation point.
-/

open Set

private lemma chord_of_same_y {γ : ℝ → ℝ × ℝ} (hγ_inj : InjOn γ (Icc 0 1))
    {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) (hab : a ≠ b)
    (hy : (γ a).2 = (γ b).2) {ε : ℝ} (hdist : |(γ b).1 - (γ a).1| < ε) :
    ∃ d ∈ {d : ℝ | 0 ≤ d ∧ ∃ s ∈ Icc (0 : ℝ) 1, ∃ t ∈ Icc (0 : ℝ) 1, γ t - γ s = (d, 0)},
      0 < d ∧ d < ε := by
  have hne : (γ b).1 ≠ (γ a).1 := by
    intro hxeq
    apply hab
    apply hγ_inj ha hb
    ext
    · exact hxeq.symm
    · exact hy
  refine ⟨|(γ b).1 - (γ a).1|, ⟨abs_nonneg _, ?_⟩, abs_pos.mpr (sub_ne_zero.mpr hne), hdist⟩
  rcases le_total (γ a).1 (γ b).1 with h | h
  · refine ⟨a, ha, b, hb, Prod.ext ?_ (sub_eq_zero.mpr hy.symm)⟩
    simp [abs_of_nonneg (sub_nonneg.mpr h)]
  · refine ⟨b, hb, a, ha, Prod.ext ?_ (sub_eq_zero.mpr hy)⟩
    simp [abs_of_nonpos (sub_nonpos.mpr h)]

private lemma exists_small_chord_of_pos {γ : ℝ → ℝ × ℝ}
    (hγ : ContinuousOn γ (Icc 0 1)) (hγ_inj : InjOn γ (Icc 0 1))
    {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1)) (hf0 : f 0 = 0) (hf1 : f 1 = 0)
    (hfy : ∀ s t, f s = f t → (γ s).2 = (γ t).2)
    {t₀ : ℝ} (ht₀_mem : t₀ ∈ Icc (0 : ℝ) 1) (ht₀_pos : 0 < f t₀)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ d ∈ {d : ℝ | 0 ≤ d ∧ ∃ s ∈ Icc (0 : ℝ) 1, ∃ t ∈ Icc (0 : ℝ) 1, γ t - γ s = (d, 0)},
      0 < d ∧ d < ε := by
  let K : Set ℝ := Icc 0 1
  obtain ⟨t_max, ht_max_mem, ht_max⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.mpr zero_le_one⟩ hf
  set M := f t_max
  have hM_pos : 0 < M := lt_of_lt_of_le ht₀_pos (ht_max ht₀_mem)
  let S : Set ℝ := K ∩ f ⁻¹' {M}
  have hS_closed : IsClosed S := hf.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  have hS_ne : S.Nonempty := ⟨t_max, ht_max_mem, rfl⟩
  have hS_bdd : BddBelow S := ⟨0, fun _ ht => ht.1.1⟩
  set t₁ := sInf S
  have ht₁_mem : t₁ ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
  have ht₁_pos : 0 < t₁ := lt_of_le_of_ne ht₁_mem.1.1 (by
    intro h0
    have : f 0 = M := by simpa [h0] using ht₁_mem.2
    linarith)
  have ht₁_lt_one : t₁ < 1 := lt_of_le_of_ne ht₁_mem.1.2 (by
    intro h1
    have : f 1 = M := by simpa [h1] using ht₁_mem.2
    linarith)
  let x : ℝ → ℝ := fun t => (γ t).1
  have hx : ContinuousOn x K := continuous_fst.comp_continuousOn hγ
  have hx_at : ContinuousAt x t₁ := hx.continuousAt (Icc_mem_nhds ht₁_pos ht₁_lt_one)
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.continuousAt_iff.mp hx_at (ε / 2) (half_pos hε)
  set δ := min (δ₀ / 2) (min (t₁ / 2) ((1 - t₁) / 2))
  have hδ_pos : 0 < δ :=
    lt_min (half_pos hδ₀_pos) (lt_min (half_pos ht₁_pos) (half_pos (sub_pos.mpr ht₁_lt_one)))
  have hδ_lt_δ₀ : δ < δ₀ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ₀_pos)
  have h_sub_pos : 0 < t₁ - δ := by
    have : δ ≤ t₁ / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
    linarith
  have h_add_lt : t₁ + δ < 1 := by
    have : δ ≤ (1 - t₁) / 2 := le_trans (min_le_right _ _) (min_le_right _ _)
    linarith
  have hx_near : ∀ t ∈ Icc (t₁ - δ) (t₁ + δ), |x t - x t₁| < ε / 2 := by
    intro t ht
    have hdt : dist t t₁ < δ₀ := by
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [ht.1, ht.2]
    simpa [Real.dist_eq] using hδ₀ hdt
  have h_sub_Icc : Icc (t₁ - δ) (t₁ + δ) ⊆ K := fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  by_cases hflat : ∃ t ∈ Ioc t₁ (t₁ + δ), f t = M
  · rcases hflat with ⟨t, ht, hft⟩
    have ht_Icc : t ∈ Icc (t₁ - δ) (t₁ + δ) := ⟨by linarith [ht.1], ht.2⟩
    refine chord_of_same_y hγ_inj ht₁_mem.1 (h_sub_Icc ht_Icc) ht.1.ne (hfy _ _ ?_) ?_
    · exact ht₁_mem.2.trans hft.symm
    · exact lt_trans (hx_near t ht_Icc) (half_lt_self hε)
  · have hleft_lt : f (t₁ - δ) < M := by
      have hmem : t₁ - δ ∈ K := h_sub_Icc ⟨le_rfl, by linarith⟩
      refine lt_of_le_of_ne (ht_max hmem) ?_
      intro heq
      have hs : t₁ - δ ∈ S := ⟨hmem, heq⟩
      have := csInf_le hS_bdd hs
      linarith
    have hright_lt : f (t₁ + δ) < M := by
      have hmem : t₁ + δ ∈ K := h_sub_Icc ⟨by linarith, le_rfl⟩
      refine lt_of_le_of_ne (ht_max hmem) ?_
      intro heq
      exact hflat ⟨t₁ + δ, ⟨by linarith, le_rfl⟩, heq⟩
    set c := (max (f (t₁ - δ)) (f (t₁ + δ)) + M) / 2
    have hft₁ : f t₁ = M := ht₁_mem.2
    have h_max_lt : max (f (t₁ - δ)) (f (t₁ + δ)) < M := max_lt hleft_lt hright_lt
    have hc_gt_left : f (t₁ - δ) < c := by
      dsimp [c]; linarith [le_max_left (f (t₁ - δ)) (f (t₁ + δ))]
    have hc_gt_right : f (t₁ + δ) < c := by
      dsimp [c]; linarith [le_max_right (f (t₁ - δ)) (f (t₁ + δ))]
    have hc_lt_M : c < M := by dsimp [c]; linarith
    have hI₁ : Icc (t₁ - δ) t₁ ⊆ K := fun t ht => h_sub_Icc ⟨ht.1, by linarith [ht.2]⟩
    have hI₂ : Icc t₁ (t₁ + δ) ⊆ K := fun t ht => h_sub_Icc ⟨by linarith [ht.1], ht.2⟩
    have hc_left : c ∈ f '' Icc (t₁ - δ) t₁ :=
      intermediate_value_Icc (by linarith) (hf.mono hI₁) ⟨hc_gt_left.le, (hft₁ ▸ hc_lt_M.le)⟩
    have hc_right : c ∈ f '' Icc t₁ (t₁ + δ) :=
      intermediate_value_Icc' (by linarith) (hf.mono hI₂) ⟨hc_gt_right.le, (hft₁ ▸ hc_lt_M.le)⟩
    rcases hc_left with ⟨a, ha_mem, hfa⟩
    rcases hc_right with ⟨b, hb_mem, hfb⟩
    have ha_lt : a < t₁ := lt_of_le_of_ne ha_mem.2 (fun h => by rw [h] at hfa; linarith [hft₁])
    have hb_gt : t₁ < b := lt_of_le_of_ne hb_mem.1 (fun h => by rw [← h] at hfb; linarith [hft₁])
    have ha_near := hx_near a ⟨ha_mem.1, by linarith [ha_mem.2]⟩
    have hb_near := hx_near b ⟨by linarith [hb_mem.1], hb_mem.2⟩
    have hdist : |x b - x a| < ε := by
      calc
        |x b - x a| = |(x b - x t₁) + (x t₁ - x a)| := by ring_nf
        _ ≤ |x b - x t₁| + |x t₁ - x a| := abs_add_le _ _
        _ = |x b - x t₁| + |x a - x t₁| := by rw [abs_sub_comm (x t₁) (x a)]
        _ < ε / 2 + ε / 2 := add_lt_add hb_near ha_near
        _ = ε := add_halves ε
    exact chord_of_same_y hγ_inj (hI₁ ha_mem) (hI₂ hb_mem) (ne_of_lt (lt_trans ha_lt hb_gt))
      (hfy a b (hfa.trans hfb.symm)) hdist

/-- Horizontal chords of a simple arc from `(0, 0)` to `(1, 0)` form a compact set containing
`1` and accumulating at `0`. -/
theorem OMA.solution : type_of% @OMA.S_mo_249702.main := by
  intro γ hγ hγ_inj hγ0 hγ1
  dsimp only
  let K : Set ℝ := Icc 0 1
  let chords : Set ℝ := {d : ℝ | 0 ≤ d ∧ ∃ s ∈ K, ∃ t ∈ K, γ t - γ s = (d, 0)}
  have h1 : (1 : ℝ) ∈ chords :=
    ⟨zero_le_one, 0, left_mem_Icc.mpr zero_le_one, 1, right_mem_Icc.mpr zero_le_one, by
      simp [hγ0, hγ1]⟩
  have hcompact : IsCompact chords := by
    let φ : ℝ × ℝ → ℝ × ℝ := fun p => γ p.2 - γ p.1
    have hφ : ContinuousOn φ (K ×ˢ K) :=
      (hγ.comp continuous_snd.continuousOn fun _ hp => hp.2).sub
        (hγ.comp continuous_fst.continuousOn fun _ hp => hp.1)
    let Q : Set (ℝ × ℝ) := (φ '' (K ×ˢ K)) ∩ (Ici 0 ×ˢ {0})
    have hQ_cpt : IsCompact Q :=
      ((isCompact_Icc.prod isCompact_Icc).image_of_continuousOn hφ).inter_right
        (isClosed_Ici.prod isClosed_singleton)
    have hchords : chords = Prod.fst '' Q := by
      ext d
      constructor
      · rintro ⟨hd0, s, hs, t, ht, hst⟩
        exact ⟨(d, 0), ⟨⟨(s, t), ⟨hs, ht⟩, hst⟩, hd0, rfl⟩, rfl⟩
      · rintro ⟨⟨d', y⟩, ⟨⟨⟨s, t⟩, ⟨hs, ht⟩, hst⟩, hd0, hy⟩, rfl⟩
        have hy0 : y = 0 := hy
        subst hy0
        exact ⟨hd0, s, hs, t, ht, hst⟩
    rw [hchords]
    exact hQ_cpt.image continuous_fst
  have h0_closure : (0 : ℝ) ∈ closure (chords \ {0}) := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    by_cases hflat : ∀ t ∈ K, (γ t).2 = 0
    · set d := min (1 / 2) (ε / 2)
      have hd_pos : 0 < d := lt_min (by norm_num) (half_pos hε)
      have hd_le_one : d ≤ 1 := le_trans (min_le_left _ _) (by norm_num)
      have hd_lt_ε : d < ε := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hε)
      have hx : ContinuousOn (fun t => (γ t).1) K :=
        continuous_fst.comp_continuousOn hγ
      have hd_mem : d ∈ (fun t => (γ t).1) '' K :=
        intermediate_value_Icc zero_le_one hx ⟨by simp [hγ0, hd_pos.le], by simp [hγ1, hd_le_one]⟩
      rcases hd_mem with ⟨t, ht, hxt⟩
      have hdt : γ t - γ 0 = (d, 0) := by
        ext
        · simp [hγ0, hxt]
        · simp [hγ0, hflat t ht]
      refine ⟨d, ⟨⟨hd_pos.le, 0, left_mem_Icc.mpr zero_le_one, t, ht, hdt⟩, hd_pos.ne'⟩, ?_⟩
      simpa [Real.dist_eq, abs_of_pos hd_pos] using hd_lt_ε
    · push Not at hflat
      rcases hflat with ⟨t₀, ht₀, hy₀⟩
      have hsub : ∃ d ∈ chords, 0 < d ∧ d < ε := by
        rcases lt_or_gt_of_ne hy₀ with hy_neg | hy_pos
        · exact exists_small_chord_of_pos hγ hγ_inj
            (continuous_snd.comp_continuousOn hγ).neg
            (by simp [hγ0]) (by simp [hγ1]) (fun _ _ h => by dsimp at h; linarith) ht₀
            (neg_pos.mpr hy_neg) hε
        · exact exists_small_chord_of_pos hγ hγ_inj
            (continuous_snd.comp_continuousOn hγ)
            (by simp [hγ0]) (by simp [hγ1]) (fun _ _ h => h) ht₀ hy_pos hε
      rcases hsub with ⟨d, hd, hd_pos, hd_lt⟩
      refine ⟨d, ⟨hd, hd_pos.ne'⟩, ?_⟩
      simpa [Real.dist_eq, abs_of_pos hd_pos] using hd_lt
  exact ⟨hcompact, h1, h0_closure⟩
