import OMAStatements.S_mo_266787
import Mathlib
-- Credit: @pankajarm

open Cardinal

theorem OMA.mo266787_powLt_succ (μ : Cardinal.{0}) :
    OMA.S_mo_266787.powLt (Order.succ μ) = (2 : Cardinal.{0}) ^ μ := by
  unfold OMA.S_mo_266787.powLt
  apply le_antisymm
  · apply ciSup_le'
    intro ν
    exact power_le_power_left two_ne_zero (Order.lt_succ_iff.1 ν.2)
  · have hb : BddAbove (Set.range fun ν : {ν : Cardinal.{0} // ν < Order.succ μ} =>
        (2 : Cardinal.{0}) ^ ν.1) := by
      refine ⟨(2 : Cardinal.{0}) ^ μ, ?_⟩
      rintro _ ⟨ν, rfl⟩
      exact power_le_power_left two_ne_zero (Order.lt_succ_iff.1 ν.2)
    exact le_ciSup (f := fun ν : {ν : Cardinal.{0} // ν < Order.succ μ} =>
        (2 : Cardinal.{0}) ^ ν.1) hb ⟨μ, Order.lt_succ μ⟩

theorem OMA.solution : type_of% @OMA.S_mo_266787.main := by
  intro H
  refine ⟨?_, ?_⟩
  · intro μ hμ
    have h1 : ℵ₀ < Order.succ μ := lt_of_le_of_lt hμ (Order.lt_succ μ)
    have := H (Order.succ μ) h1 (isRegular_succ hμ)
    rwa [OMA.mo266787_powLt_succ] at this
  · rintro ⟨κ, hκ, hreg, hlt⟩
    have h := H κ hκ hreg
    have hle : OMA.S_mo_266787.powLt κ ≤ κ := by
      unfold OMA.S_mo_266787.powLt
      apply ciSup_le'
      intro ν
      exact (hlt ν.1 ν.2).le
    rw [h] at hle
    exact absurd hle (not_le.2 (Order.lt_succ κ))
