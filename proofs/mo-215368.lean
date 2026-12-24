import OMAStatements.S_mo_215368
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_215368.main := by
  intro n hn a b
  refine ⟨fun h => ?_, ?_⟩
  · have hm : a ^ (2 * n) = (a ^ n) ^ 2 := by ring
    have sq : ∀ k B : ℤ, 0 ≤ k → k ^ 2 < B ^ 2 → B ^ 2 < (k + 1) ^ 2 → False := fun k B hk h1 h2 => by
      have := abs_nonneg B
      have := sq_abs B
      rcases le_or_gt |B| k with c | c <;> nlinarith
    by_cases ha : a = 3
    · subst ha
      exact ⟨rfl, sq_eq_sq_iff_eq_or_eq_neg.1 (by rw [h]; ring)⟩
    exfalso
    have hM := abs_nonneg (a ^ n)
    have hs := sq_abs (a ^ n)
    rcases le_or_gt |a| 1 with h1 | h1
    · have : |a ^ n| ≤ 1 := by
        rw [abs_pow]
        exact pow_le_one₀ (abs_nonneg _) h1
      nlinarith [abs_le.1 h1, sq_nonneg b]
    · have hp : a ^ 2 ≤ |a ^ n| := by
        rw [abs_pow, ← sq_abs]
        exact pow_le_pow_right₀ h1.le (by omega)
      rw [hm] at h
      rcases lt_or_gt_of_ne ha with d | d
      · have : 4 ≤ a ^ 2 := by rcases lt_abs.1 h1 with c | c <;> nlinarith
        exact sq (|a ^ n| - 1) b (by linarith) (by nlinarith) (by nlinarith)
      · have : 4 ≤ a := by omega
        exact sq _ b hM (by nlinarith) (by nlinarith [abs_of_pos (show 0 < a by omega)])
  · rintro ⟨rfl, hb | hb⟩ <;> subst hb <;> ring
