import OMAReductions.R_mo_412276_R1_H2_R1
import Mathlib

namespace OMA.MO412276aux

open OMA.S_mo_412276

/-- Fuelled search for `1` along the orbit. -/
def reach : ℕ → ℕ → Bool
  | 0, n => decide (n = 1)
  | f + 1, n => decide (n = 1) || reach f (T n)

theorem reach_sound : ∀ f n, reach f n = true → ∃ j : ℕ, T^[j] n = 1 := by
  intro f
  induction f with
  | zero =>
    intro n h
    exact ⟨0, of_decide_eq_true h⟩
  | succ f ih =>
    intro n h
    unfold reach at h
    rw [Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with h | h
    · exact ⟨0, h⟩
    · obtain ⟨j, hj⟩ := ih _ h
      exact ⟨j + 1, by rw [Function.iterate_succ_apply]; exact hj⟩

theorem key : ∀ x, x < 81 → 60 < x → reach 1000 (3 ^ x) = true := by
  decide +kernel

end OMA.MO412276aux

open OMA.MO412276aux in
theorem OMA.solution : OMA.R_mo_412276_R1_H2_R1.H1 := by
  intro x h1 h2
  exact reach_sound 1000 _ (key x (by omega) h1)
