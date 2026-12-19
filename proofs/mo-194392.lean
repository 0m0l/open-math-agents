import OMAStatements.S_mo_194392
import Mathlib
open OMA.S_mo_194392 in
theorem OMA.solution : type_of% @OMA.S_mo_194392.main := by
  intro X Y L P hX hY hP hPL
  have hsq : ∀ (g : ℝ → ℝ), Continuous g → ∀ a b c : ℝ,
      ∫ s in a..b, (g s - c)^2 =
        (∫ s in a..b, g s^2) - 2*c*(∫ s in a..b, g s) + c^2*(b-a) := by
    intro g hg a b c
    have e : (fun s => (g s - c)^2) = fun s => (g s^2 - 2*c*g s) + c^2 := by
      funext s
      ring
    rw [e, intervalIntegral.integral_add, intervalIntegral.integral_sub,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]
    · ring
    · exact (hg.pow 2).intervalIntegrable a b
    · exact (continuous_const.mul hg).intervalIntegrable a b
    · exact ((hg.pow 2).sub (continuous_const.mul hg)).intervalIntegrable a b
    · exact intervalIntegrable_const
  have hin : ∀ a b, inertia X Y a b =
      (∫ s in a..b, (X s - center X a b)^2) + ∫ s in a..b, (Y s - center Y a b)^2 := by
    intro a b
    unfold inertia
    apply intervalIntegral.integral_add
    · exact ((hX.sub continuous_const).pow 2).intervalIntegrable a b
    · exact ((hY.sub continuous_const).pow 2).intervalIntegrable a b
  rw [hin, hin, hin, hsq X hX, hsq X hX, hsq X hX, hsq Y hY, hsq Y hY, hsq Y hY]
  have split : ∀ g : ℝ → ℝ, Continuous g →
      (∫ s in (0:ℝ)..L, g s) = (∫ s in (0:ℝ)..P, g s) + ∫ s in P..L, g s :=
    fun g hg => (intervalIntegral.integral_add_adjacent_intervals
      (hg.intervalIntegrable _ _) (hg.intervalIntegrable _ _)).symm
  unfold center
  rw [split X hX, split Y hY, split (fun s => X s ^ 2) (hX.pow 2),
    split (fun s => Y s ^ 2) (hY.pow 2)]
  have hP0 : P ≠ 0 := hP.ne'
  have hLP : L - P ≠ 0 := (sub_pos.mpr hPL).ne'
  have hL : L ≠ 0 := (hP.trans hPL).ne'
  simp only [sub_zero]
  field_simp
  ring
