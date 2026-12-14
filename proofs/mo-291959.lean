import OMAStatements.S_mo_291959

open OMA.S_mo_291959

lemma oma_huber_canonical (γ t : ℝ) (hγ : 0 < γ) :
    min |t| γ + max (|t| - γ) 0 = |t| ∧
    (min |t| γ)^2 / (2 * γ) + max (|t| - γ) 0 = huberLoss γ t := by
  by_cases h : |t| < γ
  · rw [min_eq_left h.le, max_eq_right (sub_nonpos.mpr h.le), add_zero, add_zero,
      huberLoss, if_pos h, sq_abs]
    exact ⟨rfl, rfl⟩
  · have hle : γ ≤ |t| := le_of_not_gt h
    rw [min_eq_right hle, max_eq_left (sub_nonneg.mpr hle), huberLoss, if_neg h]
    constructor
    · ring
    · have he : γ^2 / (2 * γ) = γ / 2 :=
        (div_eq_iff (mul_ne_zero two_ne_zero hγ.ne')).2 (by ring)
      rw [he]
      ring

lemma oma_huber_lower (γ t p q : ℝ) (hγ : 0 < γ)
    (hq : 0 ≤ q) (ht : |t| ≤ p + q) :
    huberLoss γ t ≤ p^2 / (2 * γ) + q := by
  have hden : 0 < 2 * γ := by positivity
  suffices hm : huberLoss γ t * (2 * γ) ≤ (p^2 / (2 * γ) + q) * (2 * γ) by
    exact le_of_not_gt (fun h => (not_lt_of_ge hm) (mul_lt_mul_of_pos_right h hden))
  rw [add_mul, div_mul_cancel₀ _ hden.ne', huberLoss]
  split_ifs with h
  · rw [div_mul_cancel₀ _ hden.ne', ← sq_abs t]
    have h1 := mul_nonneg (abs_nonneg t) (sub_nonneg.mpr ht)
    have h2 := mul_nonneg (sub_nonneg.mpr h.le) hq
    nlinarith only [h1, h2, sq_nonneg (p - |t|)]
  · have h1 := mul_nonneg hγ.le (sub_nonneg.mpr ht)
    nlinarith only [h1, sq_nonneg (p - γ)]

theorem OMA.solution : type_of% @OMA.S_mo_291959.main := by
  intro m n A b γ α hγ hα x r p₀ q₀ u₀
  have hs (i : Fin m) : p₀ i + q₀ i = |r i| := (oma_huber_canonical γ (r i) hγ).1
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro i
    refine ⟨le_min (abs_nonneg _) hγ.le, min_le_right _ _, le_max_right _ _, ?_, ?_⟩
    · calc
        -(p₀ i) - q₀ i = -(p₀ i + q₀ i) := by ring
        _ = -|r i| := by rw [hs i]
        _ ≤ r i := neg_abs_le _
    · rw [hs i]
      exact le_abs_self _
  · intro j
    exact ⟨neg_abs_le _, le_abs_self _⟩
  · unfold quadraticObjective huberObjective
    congr 1
    exact Finset.sum_congr rfl (fun i _ => (oma_huber_canonical γ (r i) hγ).2)
  · intro p q u h
    unfold quadraticObjective huberObjective
    refine add_le_add (Finset.sum_le_sum fun i _ => ?_)
      (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => abs_le.mpr (h.2 j)) hα)
    obtain ⟨_, _, hq, hl, hu⟩ := h.1 i
    exact oma_huber_lower γ (r i) (p i) (q i) hγ hq
      (abs_le.mpr ⟨by linarith, hu⟩)
