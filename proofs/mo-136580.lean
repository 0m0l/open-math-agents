import OMAStatements.S_mo_136580
import Mathlib

-- Problem: mo-136580
-- Upstream: https://mathoverflow.net/questions/136580
-- Credit: @pankajarm
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_136580

theorem OMA.solution : type_of% @OMA.S_mo_136580.main := by
  intro c x hx
  have chips (d : ℤ →₀ ℕ) (y : ℤ) (n : ℕ) :
      totalChips (d + Finsupp.single y n) = totalChips d + n := by
    unfold totalChips
    rw [Finsupp.sum_add_index' (by simp) (by simp), Finsupp.sum_single_index (by simp)]
  have moment (d : ℤ →₀ ℕ) (y : ℤ) (n : ℕ) :
      secondMoment (d + Finsupp.single y n) = secondMoment d + (n : ℤ) * y ^ 2 := by
    unfold secondMoment
    rw [Finsupp.sum_add_index' (by simp) (by simp [add_mul]), Finsupp.sum_single_index (by simp)]
  let d := c - Finsupp.single x 2
  have restore : d + Finsupp.single x 2 = c :=
    tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hx)
  have hc := chips d x 2
  have hm := moment d x 2
  rw [restore] at hc hm
  have step (a b : ℤ) (ha : a = -1 ∨ a = 1) (hb : b = -1 ∨ b = 1) :
      secondMoment (fire c x a b) = secondMoment c + 2 + 2 * (a + b) * x := by
    unfold fire
    rw [moment, moment, hm]
    unfold d
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> ring
  constructor
  · intro a b ha hb
    refine ⟨?_, step a b ha hb⟩
    unfold fire
    rw [chips, chips, hc]
  · rw [step _ _ (.inl rfl) (.inl rfl), step _ _ (.inl rfl) (.inr rfl),
        step _ _ (.inr rfl) (.inl rfl), step _ _ (.inr rfl) (.inr rfl)]
    ring
