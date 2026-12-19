import OMAStatements.S_mo_173567
import Mathlib

open OMA.S_mo_173567 in
theorem OMA.solution : type_of% @OMA.S_mo_173567.main := by
  intro f _ H
  have hno : ∀ t : ℝ, 1 ≤ |t| → ¬ InFlowDomain f 0 t := by
    intro t ht h
    rcases (H 0 t).mp h with h0 | h0
    · exact lt_irrefl _ h0
    · rw [sub_zero, div_one] at h0
      linarith
  have shift : ∀ (η : ℝ → ℝ) (s a₁ b₁ : ℝ), (∀ v ∈ Set.Ioo a₁ b₁, HasDerivAt η (f (η v)) v) →
      ∀ v ∈ Set.Ioo (s + a₁) (s + b₁), HasDerivAt (fun w => η (w - s)) (f (η (v - s))) v := by
    intro η s a₁ b₁ hη v hv
    have h1 : HasDerivAt η (f (η (v - s))) (v - s) :=
      hη (v - s) ⟨by linarith [hv.1], by linarith [hv.2]⟩
    first
      | exact HasDerivAt.comp_sub_const v s h1
      | exact h1.comp_sub_const v s
      | simpa using h1.comp v ((hasDerivAt_id v).sub_const s)
  have glue : ∀ (φ ψ : ℝ → ℝ) (s p q p' q' : ℝ), p < s → s < q → p' < s → s < q' → φ s = ψ s →
      (∀ v ∈ Set.Ioo p q, HasDerivAt φ (f (φ v)) v) → (∀ v ∈ Set.Ioo p' q', HasDerivAt ψ (f (ψ v)) v) →
      ∃ g : ℝ → ℝ, (∀ v, v ≤ s → g v = φ v) ∧ (∀ v, s ≤ v → g v = ψ v) ∧
        ∀ v ∈ Set.Ioo p q', HasDerivAt g (f (g v)) v := by
    intro φ ψ s p q p' q' hps hsq hp's hsq' hφψ hφ hψ
    have hgl : ∀ v, v ≤ s → (if v ≤ s then φ v else ψ v) = φ v := fun v hv => if_pos hv
    have hgr : ∀ v, s ≤ v → (if v ≤ s then φ v else ψ v) = ψ v := by
      intro v hv
      rcases eq_or_lt_of_le hv with h | h
      · subst h
        rw [if_pos le_rfl]
        exact hφψ
      · rw [if_neg (not_le.mpr h)]
    refine ⟨fun v => if v ≤ s then φ v else ψ v, hgl, hgr, ?_⟩
    intro v hv
    rcases lt_trichotomy v s with h | h | h
    · have e : (fun w => if w ≤ s then φ w else ψ w) =ᶠ[nhds v] φ := by
        filter_upwards [Iio_mem_nhds h] with w hw
        exact if_pos (le_of_lt hw)
      have hv' : (if v ≤ s then φ v else ψ v) = φ v := if_pos h.le
      show HasDerivAt (fun w => if w ≤ s then φ w else ψ w) (f (if v ≤ s then φ v else ψ v)) v
      rw [hv']
      exact (hφ v ⟨hv.1, lt_trans h hsq⟩).congr_of_eventuallyEq e
    · have hL : HasDerivWithinAt (fun w => if w ≤ s then φ w else ψ w) (f (φ s)) (Set.Iic s) s :=
        (hφ s ⟨hps, hsq⟩).hasDerivWithinAt.congr (fun w hw => hgl w hw) (hgl s le_rfl)
      have hR : HasDerivWithinAt (fun w => if w ≤ s then φ w else ψ w) (f (φ s)) (Set.Ici s) s := by
        have h1 : HasDerivAt ψ (f (φ s)) s := by
          rw [hφψ]
          exact hψ s ⟨hp's, hsq'⟩
        exact h1.hasDerivWithinAt.congr (fun w hw => hgr w hw) (hgr s le_rfl)
      have hU := hL.union hR
      rw [Set.Iic_union_Ici, hasDerivWithinAt_univ] at hU
      rw [h]
      show HasDerivAt (fun w => if w ≤ s then φ w else ψ w) (f (if s ≤ s then φ s else ψ s)) s
      rw [if_pos le_rfl]
      exact hU
    · have e : (fun w => if w ≤ s then φ w else ψ w) =ᶠ[nhds v] ψ := by
        filter_upwards [Ioi_mem_nhds h] with w hw
        exact if_neg (not_le.mpr hw)
      have hv' : (if v ≤ s then φ v else ψ v) = ψ v := if_neg (not_le.mpr h)
      show HasDerivAt (fun w => if w ≤ s then φ w else ψ w) (f (if v ≤ s then φ v else ψ v)) v
      rw [hv']
      exact (hψ v ⟨lt_trans hp's h, hv.2⟩).congr_of_eventuallyEq e
  obtain ⟨a₀, b₀, ha₀, hb₀, -, -, γ, hγ0, hγ⟩ := (H 0 0).mpr (Or.inr (by norm_num))
  have hd : HasDerivAt γ (f 0) 0 := by
    have h := hγ 0 ⟨ha₀, hb₀⟩
    rwa [hγ0] at h
  have hslope := hasDerivAt_iff_tendsto_slope.mp hd
  rcases lt_trichotomy (f 0) 0 with hf | hf | hf
  · -- f 0 < 0: the solution was in x > 0 just before time 0
    have hsl : Filter.Tendsto (slope γ 0) (nhdsWithin (0 : ℝ) (Set.Iio 0)) (nhds (f 0)) :=
      hslope.mono_left (nhdsWithin_mono 0 (fun u hu => ne_of_lt (Set.mem_Iio.mp hu)))
    have e1 : ∀ᶠ u in nhdsWithin (0 : ℝ) (Set.Iio 0), slope γ 0 u < 0 := hsl.eventually (gt_mem_nhds hf)
    have e2 : ∀ᶠ u in nhdsWithin (0 : ℝ) (Set.Iio 0), u ∈ Set.Iio (0 : ℝ) := self_mem_nhdsWithin
    have e3 : ∀ᶠ u in nhdsWithin (0 : ℝ) (Set.Iio 0), u ∈ Set.Ioi a₀ := nhdsWithin_le_nhds (Ioi_mem_nhds ha₀)
    obtain ⟨s, hs1, hs2, hs3⟩ := (e1.and (e2.and e3)).exists
    have hs2' : s < 0 := hs2
    have hs3' : a₀ < s := hs3
    rw [slope_def_field, hγ0, sub_zero, sub_zero] at hs1
    have hne : s ≠ 0 := ne_of_lt hs2'
    have hγs : 0 < γ s := by
      have h5 : γ s = (γ s / s) * s := by field_simp
      rw [h5]
      exact mul_pos_of_neg_of_neg hs1 hs2'
    obtain ⟨a₁, b₁, ha₁, hb₁, h3, -, η, hη0, hη⟩ := (H (γ s) (-3)).mpr (Or.inl hγs)
    have hψ := shift η s a₁ b₁ hη
    obtain ⟨g, hgl, hgr, hg⟩ := glue (fun w => η (w - s)) γ s (s + a₁) (s + b₁) a₀ b₀
      (by linarith) (by linarith) hs3' (by linarith) (by simp [hη0]) hψ hγ
    apply hno (-2) (by rw [abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; norm_num)
    unfold InFlowDomain
    refine ⟨s + a₁, b₀, by linarith, hb₀, by linarith, by linarith, g, ?_, hg⟩
    rw [hgr 0 (le_of_lt hs2')]
    exact hγ0
  · -- f 0 = 0: the constant solution lives for ever
    apply hno 2 (by rw [abs_of_pos (by norm_num : (0 : ℝ) < 2)]; norm_num)
    unfold InFlowDomain
    refine ⟨-3, 3, by norm_num, by norm_num, by norm_num, by norm_num, fun _ => 0, rfl, ?_⟩
    intro u _
    show HasDerivAt (fun _ : ℝ => (0 : ℝ)) (f 0) u
    rw [hf]
    exact hasDerivAt_const u 0
  · -- 0 < f 0: the solution is in x > 0 just after time 0
    have hsl : Filter.Tendsto (slope γ 0) (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (f 0)) :=
      hslope.mono_left (nhdsWithin_mono 0 (fun u hu => ne_of_gt (Set.mem_Ioi.mp hu)))
    have e1 : ∀ᶠ u in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 < slope γ 0 u := hsl.eventually (lt_mem_nhds hf)
    have e2 : ∀ᶠ u in nhdsWithin (0 : ℝ) (Set.Ioi 0), u ∈ Set.Ioi (0 : ℝ) := self_mem_nhdsWithin
    have e3 : ∀ᶠ u in nhdsWithin (0 : ℝ) (Set.Ioi 0), u ∈ Set.Iio b₀ := nhdsWithin_le_nhds (Iio_mem_nhds hb₀)
    obtain ⟨s, hs1, hs2, hs3⟩ := (e1.and (e2.and e3)).exists
    have hs2' : 0 < s := hs2
    have hs3' : s < b₀ := hs3
    rw [slope_def_field, hγ0, sub_zero, sub_zero] at hs1
    have hne : s ≠ 0 := ne_of_gt hs2'
    have hγs : 0 < γ s := by
      have h5 : γ s = (γ s / s) * s := by field_simp
      rw [h5]
      exact mul_pos hs1 hs2'
    obtain ⟨a₁, b₁, ha₁, hb₁, -, h3, η, hη0, hη⟩ := (H (γ s) 3).mpr (Or.inl hγs)
    have hψ := shift η s a₁ b₁ hη
    obtain ⟨g, hgl, hgr, hg⟩ := glue γ (fun w => η (w - s)) s a₀ b₀ (s + a₁) (s + b₁)
      (by linarith) hs3' (by linarith) (by linarith) (by simp [hη0]) hγ hψ
    apply hno 2 (by rw [abs_of_pos (by norm_num : (0 : ℝ) < 2)]; norm_num)
    unfold InFlowDomain
    refine ⟨a₀, s + b₁, ha₀, by linarith, by linarith, by linarith, g, ?_, hg⟩
    rw [hgl 0 (le_of_lt hs2')]
    exact hγ0
