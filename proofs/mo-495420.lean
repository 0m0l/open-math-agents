import OMAStatements.S_mo_495420
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

theorem OMA.solution : type_of% @OMA.S_mo_495420.main := by
  constructor
  · intro E _ N W δ₀ r₀ R₀ hN hδ₀ hr₀ hrR hNbdd hnear hfar hmid
    obtain ⟨y₀, hy₀⟩ := hN
    have hR₀ : 0 < R₀ := lt_of_le_of_lt hr₀ hrR
    have hRr_pos : 0 < R₀ + r₀ := by linarith
    have hRsub_pos : 0 < R₀ - r₀ := by linarith
    set c₁ : ℝ := min 1 (min (δ₀ ^ 2 / (4 * (R₀ + r₀) ^ 2)) ((R₀ / (R₀ + r₀)) ^ 2)) with hc₁_def
    set C₁ : ℝ := max 1 (max (4 * R₀ ^ 2 / δ₀ ^ 2) ((R₀ / (R₀ - r₀)) ^ 2)) with hC₁_def
    have hc₁_pos : 0 < c₁ := by
      rw [hc₁_def]
      refine lt_min one_pos (lt_min ?_ ?_) <;> positivity
    have hc₁_le1 : c₁ ≤ 1 := min_le_left _ _
    have h1_leC₁ : 1 ≤ C₁ := le_max_left _ _
    refine ⟨c₁, C₁, hc₁_pos, le_trans hc₁_le1 h1_leC₁, ?_⟩
    intro a
    set d : ℝ := Metric.infDist a N with hd_def
    have hd_nonneg : 0 ≤ d := Metric.infDist_nonneg
    have hd_le_y₀ : d ≤ ‖a‖ + r₀ := by
      have h1 : d ≤ dist a y₀ := Metric.infDist_le_dist_of_mem hy₀
      have h2 : dist a y₀ = ‖a - y₀‖ := dist_eq_norm a y₀
      have h3 : ‖a - y₀‖ ≤ ‖a‖ + ‖y₀‖ := norm_sub_le a y₀
      have h4 : ‖y₀‖ ≤ r₀ := hNbdd y₀ hy₀
      linarith
    by_cases h1 : d < δ₀ / 2
    · rw [hnear a h1]
      constructor
      · exact mul_le_of_le_one_left (sq_nonneg _) hc₁_le1
      · exact le_mul_of_one_le_left (sq_nonneg _) h1_leC₁
    · push_neg at h1
      by_cases h2 : R₀ < ‖a‖
      · rw [hfar a h2]
        have hd_ge : (R₀ - r₀) / R₀ * ‖a‖ ≤ d := by
          rw [hd_def, Metric.le_infDist ⟨y₀, hy₀⟩]
          intro y hy
          have hny : ‖y‖ ≤ r₀ := hNbdd y hy
          have htri : ‖a‖ - ‖y‖ ≤ ‖a - y‖ := norm_sub_norm_le a y
          rw [dist_eq_norm]
          have hscale : (R₀ - r₀) / R₀ * ‖a‖ ≤ ‖a‖ - r₀ := by
            rw [div_mul_eq_mul_div, div_le_iff₀ hR₀]
            nlinarith
          linarith
        have hd_le : d ≤ (R₀ + r₀) / R₀ * ‖a‖ := by
          have hscale : ‖a‖ + r₀ ≤ (R₀ + r₀) / R₀ * ‖a‖ := by
            rw [div_mul_eq_mul_div, le_div_iff₀ hR₀]
            nlinarith
          linarith
        constructor
        · have hc_le : c₁ ≤ (R₀ / (R₀ + r₀)) ^ 2 :=
            le_trans (min_le_right _ _) (min_le_right _ _)
          have hsq : d ^ 2 ≤ ((R₀ + r₀) / R₀ * ‖a‖) ^ 2 :=
            pow_le_pow_left₀ hd_nonneg hd_le 2
          calc c₁ * d ^ 2 ≤ (R₀ / (R₀ + r₀)) ^ 2 * d ^ 2 :=
                mul_le_mul_of_nonneg_right hc_le (sq_nonneg _)
            _ ≤ (R₀ / (R₀ + r₀)) ^ 2 * ((R₀ + r₀) / R₀ * ‖a‖) ^ 2 :=
                mul_le_mul_of_nonneg_left hsq (sq_nonneg _)
            _ = ‖a‖ ^ 2 := by field_simp [hR₀.ne', hRr_pos.ne']
        · have hC_ge : (R₀ / (R₀ - r₀)) ^ 2 ≤ C₁ :=
            le_trans (le_max_right _ _) (le_max_right _ _)
          have hsq : ((R₀ - r₀) / R₀ * ‖a‖) ^ 2 ≤ d ^ 2 :=
            pow_le_pow_left₀ (by positivity) hd_ge 2
          calc ‖a‖ ^ 2 = (R₀ / (R₀ - r₀)) ^ 2 * ((R₀ - r₀) / R₀ * ‖a‖) ^ 2 := by
                field_simp [hR₀.ne', hRsub_pos.ne']
            _ ≤ (R₀ / (R₀ - r₀)) ^ 2 * d ^ 2 :=
                mul_le_mul_of_nonneg_left hsq (sq_nonneg _)
            _ ≤ C₁ * d ^ 2 :=
                mul_le_mul_of_nonneg_right hC_ge (sq_nonneg _)
      · push_neg at h2
        obtain ⟨hwlo, hwhi⟩ := hmid a h1 h2
        have hd_le_R : d ≤ R₀ + r₀ := by linarith
        constructor
        · have hc_le : c₁ ≤ δ₀ ^ 2 / (4 * (R₀ + r₀) ^ 2) :=
            le_trans (min_le_right _ _) (min_le_left _ _)
          have hsq : d ^ 2 ≤ (R₀ + r₀) ^ 2 := pow_le_pow_left₀ hd_nonneg hd_le_R 2
          calc c₁ * d ^ 2 ≤ (δ₀ ^ 2 / (4 * (R₀ + r₀) ^ 2)) * d ^ 2 :=
                mul_le_mul_of_nonneg_right hc_le (sq_nonneg _)
            _ ≤ (δ₀ ^ 2 / (4 * (R₀ + r₀) ^ 2)) * (R₀ + r₀) ^ 2 :=
                mul_le_mul_of_nonneg_left hsq (by positivity)
            _ = δ₀ ^ 2 / 4 := by field_simp [hRr_pos.ne']
            _ ≤ W a := hwlo
        · have hC_ge : 4 * R₀ ^ 2 / δ₀ ^ 2 ≤ C₁ :=
            le_trans (le_max_left _ _) (le_max_right _ _)
          have hsq : (δ₀ / 2) ^ 2 ≤ d ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
          calc W a ≤ R₀ ^ 2 := hwhi
            _ = (4 * R₀ ^ 2 / δ₀ ^ 2) * (δ₀ / 2) ^ 2 := by field_simp [hδ₀.ne']; ring
            _ ≤ (4 * R₀ ^ 2 / δ₀ ^ 2) * d ^ 2 :=
                mul_le_mul_of_nonneg_left hsq (by positivity)
            _ ≤ C₁ * d ^ 2 :=
                mul_le_mul_of_nonneg_right hC_ge (sq_nonneg _)
  · intro H hdown h0 hstep
    have heven : ∀ m : ℕ, H (2 * m) := by
      intro m
      induction m with
      | zero => exact h0
      | succ k ih => exact hstep (2 * k) ih
    intro k
    rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · simpa [two_mul] using heven m
    · exact hdown (2 * m + 1) (by simpa [Nat.mul_succ] using heven (m + 1))
