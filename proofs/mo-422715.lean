import OMAStatements.S_mo_422715
import Mathlib

/-!
Bound each eligible quotient before taking suprema, accounting for empty sets. Zero seminorm implies local constancy on the convex domain.
-/

open OMA.S_mo_422715 in
theorem OMA.solution : type_of% @OMA.S_mo_422715.main := by
  intro B _ _ U α hU _
  let S := holderSet (B := B) U α
  let H := holderSeminorm (B := B) U α
  have nn (F : ℂ → B) : 0 ≤ H F := by
    change 0 ≤ sSup (S F)
    by_cases h : BddAbove (S F)
    · rcases (S F).eq_empty_or_nonempty with he | ⟨r, hr⟩
      · rw [he, Real.sSup_empty]
      · apply le_trans _ (le_csSup h hr)
        obtain ⟨z, _, w, _, _, _, rfl⟩ := hr
        positivity
    · rw [Real.sSup_of_not_bddAbove h]
  have upper (F : ℂ → B) (a : ℝ) (ha : 0 ≤ a) (h : ∀ r ∈ S F, r ≤ a) : H F ≤ a := by
    change sSup (S F) ≤ a
    rcases (S F).eq_empty_or_nonempty with he | hn
    · rwa [he, Real.sSup_empty]
    · exact csSup_le hn h
  have bd (F : ℂ → B) (h : BddAbove (S F)) (z : ℂ) (hz : z ∈ U) (w : ℂ) (hw : w ∈ U)
      (hp : 0 < ‖z - w‖) (hl : ‖z - w‖ < 1) : ‖F z - F w‖ / ‖z - w‖ ^ α ≤ H F :=
    le_csSup h ⟨z, hz, w, hw, hp, hl, rfl⟩
  refine ⟨?_, ?_, ?_⟩
  · intro F G hf hg
    apply upper _ _ (add_nonneg (nn F) (nn G))
    rintro _ ⟨z, hz, w, hw, hp, hl, rfl⟩
    rw [Pi.add_apply, Pi.add_apply, add_sub_add_comm]
    apply le_trans (div_le_div_of_nonneg_right (norm_add_le _ _) (by positivity))
    rw [add_div]
    exact add_le_add (bd F hf z hz w hw hp hl) (bd G hg z hz w hw hp hl)
  · intro c F hf
    have eq (z w : ℂ) : ‖(c • F) z - (c • F) w‖ / ‖z - w‖ ^ α =
        ‖c‖ * (‖F z - F w‖ / ‖z - w‖ ^ α) := by
      rw [Pi.smul_apply, Pi.smul_apply, ← smul_sub, norm_smul, mul_div_assoc]
    have hb : ∀ r ∈ S (c • F), r ≤ ‖c‖ * H F := by
      rintro _ ⟨z, hz, w, hw, hp, hl, rfl⟩
      rw [eq]
      exact mul_le_mul_of_nonneg_left (bd F hf z hz w hw hp hl) (norm_nonneg _)
    refine le_antisymm (upper _ _ (mul_nonneg (norm_nonneg _) (nn F)) hb) ?_
    by_cases hc : c = 0
    · rw [hc, norm_zero, zero_mul]
      exact nn _
    have hpos := norm_pos_iff.mpr hc
    change ‖c‖ * H F ≤ H (c • F)
    rw [mul_comm, ← le_div_iff₀ hpos]
    apply upper _ _ (div_nonneg (nn _) hpos.le)
    rintro _ ⟨z, hz, w, hw, hp, hl, rfl⟩
    rw [le_div_iff₀ hpos, mul_comm, ← eq]
    exact bd _ ⟨_, hb⟩ z hz w hw hp hl
  · intro F hf he z hz w hw
    have hloc : IsLocallyConstant (fun x : U => F x.val) := by
      rw [IsLocallyConstant.iff_eventually_eq]
      intro x
      filter_upwards [Metric.ball_mem_nhds x zero_lt_one] with y hy
      by_cases h : y.val = x.val
      · exact congrArg F h
      have hp := norm_sub_pos_iff.mpr h
      have hl : ‖y.val - x.val‖ < 1 := by rw [← dist_eq_norm]; exact hy
      have ht := bd F hf _ y.property _ x.property hp hl
      change H F = 0 at he
      rw [he, div_le_iff₀ (by positivity), zero_mul] at ht
      exact sub_eq_zero.mp (norm_le_zero_iff.mp ht)
    have : PreconnectedSpace U := isPreconnected_iff_preconnectedSpace.mp hU.isPreconnected
    exact hloc.apply_eq_of_preconnectedSpace ⟨z, hz⟩ ⟨w, hw⟩
