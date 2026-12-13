import OMAStatements.S_arxiv_2406_06733
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2406_06733.main := by
  intro E _ _ _ J H hE
  have key : ∀ a : E, a ≠ 0 → ‖H a‖ < ‖a‖ := by
    intro a ha
    have h1 := hE a ha
    have h2 : inner ℝ a (-J (H a)) ≤ ‖a‖ * ‖H a‖ := by
      calc inner ℝ a (-J (H a)) ≤ ‖a‖ * ‖-J (H a)‖ := real_inner_le_norm _ _
        _ = ‖a‖ * ‖H a‖ := by rw [norm_neg, LinearIsometry.norm_map]
    have hapos : 0 < ‖a‖ := norm_pos_iff.mpr ha
    by_contra hc
    push Not at hc
    nlinarith [norm_nonneg (H a)]
  refine ⟨key, ?_⟩
  intro hHH
  obtain ⟨a, ha⟩ := exists_ne (0 : E)
  have hHa : H (H a) = -a := by
    have := LinearMap.congr_fun hHH a
    simpa using this
  have hHa0 : H a ≠ 0 := by
    intro h0; rw [h0, map_zero] at hHa; exact ha (neg_eq_zero.mp hHa.symm)
  have k1 := key a ha
  have k2 := key (H a) hHa0
  rw [hHa, norm_neg] at k2
  linarith
