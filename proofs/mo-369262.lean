import OMAStatements.S_mo_369262
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_369262.main := by
  intro f x
  have hd : ∀ y, deriv f y = 4 * y := by
    intro y
    simp only [f]
    simp
    ring
  refine ⟨fun y => by simp only [f]; nlinarith [sq_nonneg y], by simp [x], fun n => ?_, fun C hC => ?_⟩
  · rw [hd]
    simp only [x]
    ring
  · obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt C (by norm_num : (1 : ℝ) < 3 / 2)
    refine ⟨n, ?_⟩
    simp only [x]
    rw [abs_pow, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    have h2 : ((n : ℝ) + 1) ≤ 2 ^ n := by
      have := Nat.lt_two_pow_self (n := n)
      exact_mod_cast this
    have hs : Real.sqrt ((n : ℝ) + 1) ≤ 2 ^ n := by
      calc Real.sqrt ((n : ℝ) + 1) ≤ Real.sqrt (((n : ℝ) + 1) ^ 2) :=
            Real.sqrt_le_sqrt (by nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
        _ = (n : ℝ) + 1 := Real.sqrt_sq (by positivity)
        _ ≤ 2 ^ n := h2
    have h3 : (3 : ℝ) ^ n = (3 / 2) ^ n * 2 ^ n := by rw [← mul_pow]; norm_num
    rw [h3]
    have h2p : (0 : ℝ) < 2 ^ n := by positivity
    calc C * Real.sqrt ((n : ℝ) + 1) ≤ C * 2 ^ n := by gcongr
      _ < (3 / 2) ^ n * 2 ^ n := by gcongr
