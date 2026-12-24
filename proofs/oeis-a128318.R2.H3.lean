import OMAReductions.R_oeis_a128318_R2
import Mathlib
open Finset Filter PowerSeries OMA.S_oeis_a128318

theorem OMA.solution : OMA.R_oeis_a128318_R2.H3 := by
  intro f L h
  have hn : ∀ᶠ n : ℕ in atTop, (n.factorial : ℝ) * (8/3 : ℝ)^n / Real.sqrt n ≠ 0 := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    have := Nat.factorial_pos n
    positivity
  rw [Asymptotics.isEquivalent_iff_tendsto_one hn]
  exact ⟨fun h1 => tendsto_nhds_unique h h1, fun h1 => h1 ▸ h⟩
