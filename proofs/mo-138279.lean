import OMAStatements.S_mo_138279
import Mathlib

namespace OMA.S_mo_138279

private lemma wellPointed_of_homeomorph {Y₁ Y₂ : Type} [TopologicalSpace Y₁]
    [TopologicalSpace Y₂] (e : Y₁ ≃ₜ Y₂) {b : Y₁}
    (hb : WellPointed (e b)) : WellPointed b := by
  intro Z _ f p hf hp hp0
  have hp0' : p 0 = (f ∘ e.symm) (e b) := by simpa using hp0
  obtain ⟨F', hF', hF0, hFb⟩ := hb Z (f ∘ e.symm) p (hf.comp e.symm.continuous) hp hp0'
  refine ⟨fun q ↦ F' (q.1, e q.2), hF'.comp (continuous_fst.prodMk (e.continuous.comp continuous_snd)), ?_, ?_⟩
  · intro y
    simpa using hF0 (e y)
  · intro t
    exact hFb t

private lemma wellPointed_starConvex {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Set E) (b : s) (hs : StarConvex ℝ b.val s) : WellPointed b := by
  intro Z _ f p hf hp hp0
  let d : s → ℝ := fun y ↦ min 1 ‖y.val - b.val‖
  have hd_cont : Continuous d :=
    continuous_const.min (continuous_subtype_val.sub continuous_const).norm
  have hd_nonneg : ∀ y : s, 0 ≤ d y := fun y ↦ le_min zero_le_one (norm_nonneg _)
  have hd_le_one : ∀ y : s, d y ≤ 1 := fun y ↦ min_le_left _ _
  let c : unitInterval × s → ℝ := fun q ↦
    if d q.2 = 0 then 0 else max 0 (1 - (q.1 : ℝ) / d q.2)
  have hc_nonneg : ∀ q, 0 ≤ c q := by
    intro q
    dsimp [c]
    split_ifs <;> simp
  have hc_le_one : ∀ q, c q ≤ 1 := by
    intro q
    dsimp [c]
    split_ifs with h0
    · exact zero_le_one
    · have hdiv : 0 ≤ (q.1 : ℝ) / d q.2 := div_nonneg q.1.2.1 (hd_nonneg q.2)
      exact max_le zero_le_one (sub_le_self 1 hdiv)
  let gVal : unitInterval × s → E := fun q ↦ (1 - c q) • b.val + c q • q.2.val
  have hg_mem : ∀ q, gVal q ∈ s := by
    intro q
    exact hs q.2.2 (sub_nonneg.mpr (hc_le_one q)) (hc_nonneg q) (sub_add_cancel 1 (c q))
  let g : unitInterval × s → s := fun q ↦ ⟨gVal q, hg_mem q⟩
  have hg_cont : Continuous g := by
    refine Continuous.subtype_mk ?_ hg_mem
    rw [continuous_iff_continuousAt]
    intro q₀
    by_cases hy : q₀.2 = b
    · rw [Metric.continuousAt_iff]
      intro ε hε
      refine ⟨ε, hε, ?_⟩
      intro q hq
      have hdist : dist q.2 b < ε := by
        rw [← hy]
        exact lt_of_le_of_lt (le_max_right _ _) hq
      have hnorm : ‖q.2.val - b.val‖ < ε := by simpa [Subtype.dist_eq, dist_eq_norm] using hdist
      have hgb : gVal q₀ = b.val := by
        simp [gVal, hy]
        module
      have hgdiff : gVal q - b.val = c q • (q.2.val - b.val) := by
        simp only [gVal, sub_smul, one_smul, smul_sub]
        abel
      rw [dist_eq_norm, hgb, hgdiff, norm_smul, Real.norm_of_nonneg (hc_nonneg q)]
      calc c q * ‖q.2.val - b.val‖ ≤ 1 * ‖q.2.val - b.val‖ :=
            mul_le_mul_of_nonneg_right (hc_le_one q) (norm_nonneg _)
        _ = ‖q.2.val - b.val‖ := one_mul _
        _ < ε := hnorm
    · have hd0 : d q₀.2 ≠ 0 := by
        intro h
        apply hy
        apply Subtype.ext
        have hnorm : ‖q₀.2.val - b.val‖ = 0 := by
          have : min 1 ‖q₀.2.val - b.val‖ = 0 := h
          rcases min_eq_iff.mp this with ⟨h1, _⟩ | ⟨h2, _⟩
          · norm_num at h1
          · exact h2
        exact sub_eq_zero.mp (norm_eq_zero.mp hnorm)
      have hc_eq : ∀ᶠ q in nhds q₀, c q = max 0 (1 - (q.1 : ℝ) / d q.2) := by
        have hne : ∀ᶠ q in nhds q₀, d q.2 ≠ 0 :=
          (hd_cont.comp continuous_snd).continuousAt.eventually_ne hd0
        exact hne.mono fun q hq ↦ if_neg hq
      have hc_cont : ContinuousAt c q₀ := by
        refine ContinuousAt.congr ?_ (Filter.EventuallyEq.symm hc_eq)
        have hdiv : ContinuousAt (fun q : unitInterval × s ↦ (q.1 : ℝ) / d q.2) q₀ :=
          (continuous_subtype_val.comp continuous_fst).continuousAt.div
            (hd_cont.comp continuous_snd).continuousAt hd0
        exact continuousAt_const.max (continuousAt_const.sub hdiv)
      exact ((continuousAt_const.sub hc_cont).smul continuousAt_const).add
        (hc_cont.smul (continuous_subtype_val.comp continuous_snd).continuousAt)
  let h : unitInterval × s → unitInterval := fun q ↦
    ⟨max 0 ((q.1 : ℝ) - d q.2), le_max_left _ _,
      max_le zero_le_one (le_trans (sub_le_self _ (hd_nonneg q.2)) q.1.2.2)⟩
  have hh_cont : Continuous h := by
    refine Continuous.subtype_mk ?_ _
    exact continuous_const.max ((continuous_subtype_val.comp continuous_fst).sub
      (hd_cont.comp continuous_snd))
  let F : unitInterval × s → Z := fun q ↦
    if (q.1 : ℝ) ≤ d q.2 then f (g q) else p (h q)
  have hF_cont : Continuous F := by
    refine Continuous.if_le (hf.comp hg_cont) (hp.comp hh_cont)
      (continuous_subtype_val.comp continuous_fst) (hd_cont.comp continuous_snd) ?_
    intro q hq
    have hg_eq : g q = b := by
      apply Subtype.ext
      by_cases hy : q.2 = b
      · simp [g, gVal, hy]
        module
      · have hd0 : d q.2 ≠ 0 := by
          intro h0
          apply hy
          apply Subtype.ext
          rcases min_eq_iff.mp h0 with ⟨h1, _⟩ | ⟨h2, _⟩
          · norm_num at h1
          · exact sub_eq_zero.mp (norm_eq_zero.mp h2)
        have hc0 : c q = 0 := by
          simp [c, hd0, hq]
        simp [g, gVal, hc0]
    have hh_eq : h q = 0 := by
      apply Subtype.ext
      simp [h, hq]
    rw [hg_eq, hh_eq, hp0]
  refine ⟨F, hF_cont, ?_, ?_⟩
  · intro y
    have h0 : 0 ≤ d y := hd_nonneg y
    have hc1 : d y ≠ 0 → c (0, y) = 1 := by
      intro hd0
      simp [c, hd0]
    have hg0 : g (0, y) = y := by
      apply Subtype.ext
      by_cases hd0 : d y = 0
      · have hyb : y = b := by
          apply Subtype.ext
          rcases min_eq_iff.mp hd0 with ⟨h1, _⟩ | ⟨h2, _⟩
          · norm_num at h1
          · exact sub_eq_zero.mp (norm_eq_zero.mp h2)
        simp [g, gVal, hyb]
        module
      · simp [g, gVal, hc1 hd0]
    dsimp [F]
    rw [if_pos h0, hg0]
  · intro t
    by_cases ht0 : (t : ℝ) ≤ d b
    · have hdb : d b = 0 := by simp [d]
      have ht_eq : t = 0 := by
        apply Subtype.ext
        exact le_antisymm (by simpa [hdb] using ht0) t.2.1
      have hgb : g (t, b) = b := by
        apply Subtype.ext
        simp [g, gVal]
        module
      dsimp [F]
      rw [if_pos ht0, hgb, ht_eq, hp0]
    · have hdb : d b = 0 := by simp [d]
      have hht : h (t, b) = t := by
        apply Subtype.ext
        simp [h, hdb, t.2.1]
      dsimp [F]
      rw [if_neg ht0, hht]

end OMA.S_mo_138279

theorem OMA.solution : type_of% @OMA.S_mo_138279.main := by
  intro X E _ _ _ _ _ s e hs
  exact OMA.S_mo_138279.wellPointed_of_homeomorph e
    (OMA.S_mo_138279.wellPointed_starConvex s (e OnePoint.infty) hs)
