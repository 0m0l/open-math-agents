import OMAStatements.S_mo_258134
import Mathlib.Tactic.Linarith

open OMA.S_mo_258134
open scoped RealInnerProductSpace

private lemma energy_sub {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f u v : H) :
    energy f v - energy f u =
      (⟪u, v - u⟫ - ⟪f, v - u⟫) + (1 / 2 : ℝ) * ‖v - u‖ ^ 2 := by
  have hv : v = u + (v - u) := by abel
  unfold energy
  conv_lhs => rw [hv]
  rw [norm_add_sq_real, inner_add_right]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_258134.main := by
  intro H _ _ K hK f
  constructor
  · intro u hu
    constructor
    · intro hvi v hv
      have h1 := energy_sub f u v
      have h2 := hvi v hv
      have h3 : 0 ≤ ‖v - u‖ ^ 2 := sq_nonneg _
      linarith
    · intro hmin v hv
      by_contra hlt
      push Not at hlt
      set a := ⟪f, v - u⟫ - ⟪u, v - u⟫ with ha_def
      have ha : 0 < a := by linarith
      set b := ‖v - u‖ ^ 2 with hb_def
      have hb : 0 ≤ b := sq_nonneg _
      set t := min (1 : ℝ) (a / (b + 1)) with ht_def
      have ht_pos : 0 < t := lt_min zero_lt_one (div_pos ha (by linarith))
      have ht_le_one : t ≤ 1 := min_le_left _ _
      have ht_le_div : t ≤ a / (b + 1) := min_le_right _ _
      have hvt_mem : (1 - t) • u + t • v ∈ K :=
        hK hu hv (by linarith) ht_pos.le (by ring)
      have hle := hmin _ hvt_mem
      have hsub := energy_sub f u ((1 - t) • u + t • v)
      have hdiff : (1 - t) • u + t • v - u = t • (v - u) := by
        rw [sub_smul, one_smul, smul_sub]
        abel
      rw [hdiff, inner_smul_right, inner_smul_right, norm_smul, Real.norm_of_nonneg ht_pos.le,
        mul_pow] at hsub
      have h0 : 0 ≤ t * (-a + (1 / 2 : ℝ) * t * b) := by
        have : (⟪u, v - u⟫ - ⟪f, v - u⟫) = -a := by linarith
        linarith
      have h1 : 0 ≤ -a + (1 / 2 : ℝ) * t * b := by
        nlinarith
      have htb : t * b ≤ a := by
        have hbp : (0 : ℝ) < b + 1 := by linarith
        have htb1 : t * (b + 1) ≤ a := (le_div_iff₀ hbp).mp ht_le_div
        nlinarith
      linarith
  · intro u₁ hu₁ u₂ hu₂ h1 h2
    have h12 := h1 u₂ hu₂
    have h21 := h2 u₁ hu₁
    have hsub : u₁ - u₂ = -(u₂ - u₁) := by abel
    rw [hsub, inner_neg_right, inner_neg_right] at h21
    have hsq : ⟪u₁ - u₂, u₁ - u₂⟫ ≤ 0 := by
      rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_comm u₂ u₁]
      rw [inner_sub_right, inner_sub_right] at h12 h21
      rw [real_inner_comm u₂ u₁] at h12
      linarith
    rw [real_inner_self_eq_norm_sq] at hsq
    have hnorm : ‖u₁ - u₂‖ = 0 := by
      have : ‖u₁ - u₂‖ ^ 2 = 0 := le_antisymm hsq (sq_nonneg _)
      exact sq_eq_zero_iff.mp this
    exact sub_eq_zero.mp (norm_eq_zero.mp hnorm)
