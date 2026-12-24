import OMAStatements.S_arxiv_2508_17672
import Mathlib

open Cardinal

theorem OMA.solution : type_of% @OMA.S_arxiv_2508_17672.main := by
  have key : ∀ κ : Cardinal.{0}, 2 ≤ κ →
      aleph 1 ≤ (2 : Cardinal.{0}) ^ aleph0 ∧
      (2 : Cardinal.{0}) ^ aleph0 ≤ κ ^ aleph0 ∧
      ℵ₀ ≤ κ ^ aleph0 ∧ aleph 1 ≤ κ ^ aleph0 ∧
      aleph 1 * κ ^ aleph0 = κ ^ aleph0 := by
    intro κ hκ
    have h1 : aleph 1 ≤ (2 : Cardinal.{0}) ^ aleph0 := by
      rw [← succ_aleph0]
      exact Order.succ_le_of_lt (cantor _)
    have h2 : (2 : Cardinal.{0}) ^ aleph0 ≤ κ ^ aleph0 := power_le_power_right hκ
    have h3 : aleph 1 ≤ κ ^ aleph0 := h1.trans h2
    have h4 : ℵ₀ ≤ κ ^ aleph0 := (aleph0_le_aleph 1).trans h3
    exact ⟨h1, h2, h4, h3, mul_eq_right h4 h3 (aleph_pos 1).ne'⟩
  refine ⟨?_, ?_⟩
  · intro κ hκ
    obtain ⟨h1, h2, h4, h3, h5⟩ := key κ hκ
    have h6 : (κ ^ aleph0) ^ aleph0 = κ ^ aleph0 := by
      rw [← power_mul, aleph0_mul_aleph0]
    have hself : κ ≤ κ ^ aleph0 := by
      have := power_le_power_left (a := κ) (b := 1) (c := ℵ₀) (by
        intro h; rw [h] at hκ; simp at hκ) one_le_aleph0
      simpa using this
    have h7 : κ * aleph 1 ≤ κ ^ aleph0 :=
      (mul_le_mul' hself h3).trans (mul_eq_self h4).le
    refine ⟨h1, h2, h5, h6, h7, Order.succ_le_succ h7, ?_, Order.lt_succ _⟩
    exact lt_cof_power (a := aleph0) (b := κ) le_rfl (lt_of_lt_of_le one_lt_two hκ)
  · intro κ X ι M hκ hι hM
    obtain ⟨h1, h2, h4, h3, h5⟩ := key κ hκ
    refine (mk_iUnion_le M).trans ?_
    refine (mul_le_mul' (hι.trans h3) (ciSup_le' hM)).trans (mul_eq_self h4).le
