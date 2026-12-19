import OMAStatements.S_oeis_a206912
import Mathlib

open OMA.S_oeis_a206912 in
theorem OMA.solution : type_of% @OMA.S_oeis_a206912.main := by
  intro n _
  unfold a
  set A := {j : ℕ | 1 ≤ j ∧ (harmonic j : ℝ) < Real.log (n + 1)}
  set B := {j : ℕ | 1 ≤ j ∧ (harmonic j : ℝ) < Real.log ((n + 1 : ℕ) + 1)}
  have lt (j m : ℕ) (h : (harmonic j : ℝ) < Real.log (m + 1)) : j < m := by
    have := (log_add_one_le_harmonic j).trans_lt h
    rw [Real.log_lt_log_iff (by positivity) (by positivity)] at this
    push_cast at this
    exact_mod_cast (by linarith : (j : ℝ) < m)
  have hAB : A ⊆ B := fun j h =>
    ⟨h.1, h.2.trans_le (Real.log_le_log (by positivity) (by push_cast; linarith))⟩
  have hB : B.Finite := (Set.finite_Iio _).subset fun j h => lt j _ h.2
  have h1 : (B \ A).ncard ≤ 1 := by
    rw [Set.ncard_le_one hB.sdiff]
    intro j hj k hk
    by_contra hne
    wlog h : j < k generalizing j k
    · exact this k hk j hj (Ne.symm hne) (by omega)
    have hm : (harmonic (j + 1) : ℝ) ≤ harmonic k := by
      exact_mod_cast Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h)
        fun _ _ _ => by positivity
    rw [harmonic_succ] at hm
    push_cast at hm
    have hj' := not_lt.1 fun h' => hj.2 ⟨hj.1.1, h'⟩
    have hi : ((n : ℝ) + 1)⁻¹ ≤ ((j : ℝ) + 1)⁻¹ :=
      inv_anti₀ (by positivity) (by have := lt j _ hj.1.2; exact_mod_cast (by omega : j + 1 ≤ n + 1))
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (n + 1 + 1) / (n + 1) by positivity)
    rw [Real.log_div (by positivity) (by positivity), div_sub_one (by positivity),
      add_sub_cancel_left, one_div] at this
    have := hk.1.2
    push_cast at this
    linarith
  have := Set.ncard_sdiff_add_ncard_of_subset hAB hB
  omega
