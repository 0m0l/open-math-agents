import OMAStatements.S_mo_221806
import Mathlib
open OMA.S_mo_221806

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_221806.main) := by
  intro h
  obtain ⟨k, hk⟩ := h 14 (by norm_num) ![0, 1, 2] (by simp) (by simp)
  suffices ∀ k, ∃ s, after 14 (![0, 1, 2], ![1, 0, 0]) k = some s ∧ ∃ p u : ℝ, 0 ≤ u ∧ 7 * u < 2 * p ∧
      (s.2 0 - s.2 1 = p ∧ s.2 1 - s.2 2 = -14 * u ∨ s.2 1 - s.2 2 = p ∧ s.2 0 - s.2 1 = -14 * u) by
    obtain ⟨s, hs, -⟩ := this k; simp [hs] at hk
  intro k
  induction k with
  | zero => exact ⟨_, rfl, 1, 0, le_rfl, by norm_num, .inl ⟨by simp, by simp⟩⟩
  | succ k ih =>
    obtain ⟨⟨x, v⟩, hs, p, u, hu, hp, ⟨a, b⟩ | ⟨b, a⟩⟩ := ih <;> simp only at a b
    · exact ⟨_, by rw [after, hs]; simp [step, show v 1 < v 0 by linarith, show v 1 ≤ v 2 by linarith]; rfl,
        15 / 2 * p - 14 * u, p, by linarith, by linarith, .inr ⟨by simp [bounce01]; linarith, by simp [bounce01]; linarith⟩⟩
    · exact ⟨_, by rw [after, hs]; simp [step, show ¬ v 1 < v 0 by linarith, show v 2 < v 1 by linarith]; rfl,
        15 / 2 * p - 14 * u, p, by linarith, by linarith, .inl ⟨by simp [bounce12]; linarith, by simp [bounce12]; linarith⟩⟩
