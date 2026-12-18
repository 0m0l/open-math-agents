import OMAStatements.S_arxiv_1910_08260
import Mathlib
theorem OMA.solution : type_of% @OMA.S_arxiv_1910_08260.main := by
  intro x y dx dy t₀ t₁ a b ht ha hb hx₀ hy₀ hx₁ hy₁ hx hy hxneg hypos
  intro Δ α β
  have hxc : ContinuousOn x (Set.Icc t₀ t₁) := fun t h => (hx t h).continuousAt.continuousWithinAt
  have hyc : ContinuousOn y (Set.Icc t₀ t₁) := fun t h => (hy t h).continuousAt.continuousWithinAt
  have hIo : ∀ t ∈ Set.Ioo t₀ t₁, t ∈ Set.Icc t₀ t₁ := fun t h => Set.Ioo_subset_Icc_self h
  have hxa : StrictAntiOn x (Set.Icc t₀ t₁) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _) hxc
    intro t ht'
    rw [interior_Icc] at ht'
    rw [(hx t (hIo t ht')).deriv]; exact hxneg t (hIo t ht')
  have hym : StrictMonoOn y (Set.Icc t₀ t₁) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) hyc
    intro t ht'
    rw [interior_Icc] at ht'
    rw [(hy t (hIo t ht')).deriv]; exact hypos t (hIo t ht')
  have h0 : t₀ ∈ Set.Icc t₀ t₁ := ⟨le_rfl, ht.le⟩
  have h1 : t₁ ∈ Set.Icc t₀ t₁ := ⟨ht.le, le_rfl⟩
  have hΔ : ∀ t ∈ Set.Icc t₀ t₁, 0 < Δ t := by
    intro t htt
    have hyt : 0 ≤ y t := by rw [← hy₀]; exact hym.monotoneOn h0 htt htt.1
    have hdx := hxneg t htt
    have hdy := hypos t htt
    show 0 < x t * dy t - dx t * y t
    rcases lt_or_eq_of_le htt.2 with hlt | heq
    · have hxt : 0 < x t := by rw [← hx₁]; exact hxa htt h1 hlt
      nlinarith
    · subst heq
      rw [hx₁, hy₁]; nlinarith
  have hkey : Set.EqOn (fun t => (α t + β t) / (α t * β t) * Δ t) (fun t => dy t - dx t)
      (Set.uIcc t₀ t₁) := by
    intro t htt
    rw [Set.uIcc_of_le ht.le] at htt
    have h1 := hΔ t htt
    have h2 := hxneg t htt
    have h3 := hypos t htt
    have h1' : Δ t ≠ 0 := h1.ne'
    have h2' : dx t ≠ 0 := h2.ne
    have h3' : dy t ≠ 0 := h3.ne'
    simp only [α, β]
    field_simp
    ring
  rw [intervalIntegral.integral_congr hkey]
  have hIoo : ∀ t ∈ Set.Ioo (min t₀ t₁) (max t₀ t₁), t ∈ Set.Icc t₀ t₁ := by
    intro t h; rw [min_eq_left ht.le, max_eq_right ht.le] at h; exact Set.Ioo_subset_Icc_self h
  have hyi : IntervalIntegrable dy MeasureTheory.volume t₀ t₁ := by
    apply intervalIntegral.intervalIntegrable_deriv_of_nonneg (g := y)
    · rw [Set.uIcc_of_le ht.le]; exact hyc
    · intro t h; exact hy t (hIoo t h)
    · intro t h; exact (hypos t (hIoo t h)).le
  have hxi' : IntervalIntegrable (fun t => -dx t) MeasureTheory.volume t₀ t₁ := by
    apply intervalIntegral.intervalIntegrable_deriv_of_nonneg (g := fun t => -x t)
    · rw [Set.uIcc_of_le ht.le]; exact hxc.neg
    · intro t h; exact (hx t (hIoo t h)).neg
    · intro t h; linarith [hxneg t (hIoo t h)]
  have hxi : IntervalIntegrable dx MeasureTheory.volume t₀ t₁ := by
    have h := hxi'.neg
    rwa [show (-fun t => -dx t) = dx from by ext t; simp] at h
  rw [intervalIntegral.integral_sub hyi hxi]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.le hyc
      (fun t h => hy t (hIo t h)) hyi,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.le hxc
      (fun t h => hx t (hIo t h)) hxi]
  rw [hx₀, hy₀, hx₁, hy₁]; ring
