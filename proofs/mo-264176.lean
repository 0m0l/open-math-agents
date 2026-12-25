import OMAStatements.S_mo_264176
import Mathlib

open OMA.S_mo_264176

theorem OMA.solution : type_of% @OMA.S_mo_264176.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h n
    have hdbl : 2 * chiDisk h n = chiSurf h n := by unfold chiDisk chiSurf; ring
    have hlt : chiDisk h n < 0 ↔ 3 ≤ 2 * h + n := by
      unfold chiDisk
      constructor
      · intro hlt
        have hr : (3 : ℝ) ≤ 2 * (h : ℝ) + (n : ℝ) := by
          by_contra hc; push Not at hc
          have hn : 2 * h + n ≤ 2 := by
            by_contra h3; push Not at h3
            have : (3 : ℝ) ≤ (2 * h + n : ℕ) := by exact_mod_cast h3
            push_cast at this; linarith
          have : (2 * h + n : ℝ) ≤ 2 := by exact_mod_cast hn
          linarith
        have hnat : (3 : ℝ) ≤ ((2 * h + n : ℕ) : ℝ) := by push_cast; linarith
        exact_mod_cast hnat
      · intro h3
        have hr : (3 : ℝ) ≤ ((2 * h + n : ℕ) : ℝ) := by exact_mod_cast h3
        push_cast at hr; linarith
    refine ⟨hdbl, hlt, ?_⟩
    rw [hlt]; push Not; omega
  · intro h n h3
    unfold dimTeichDisk
    exact ⟨by ring, by omega, by omega⟩
  · unfold dimTeichDisk; norm_num
  · intro h n g m hh
    unfold chiDisk chiSurf
    have hh' : ((h - 1 : ℕ) : ℝ) = (h : ℝ) - 1 := by
      simpa using (Nat.cast_sub (R := ℝ) hh)
    have hg' : ((h - 1 + 2 * g : ℕ) : ℝ) = (h : ℝ) - 1 + 2 * (g : ℝ) := by push_cast; rw [hh']
    have hm' : ((n + 2 * m : ℕ) : ℝ) = (n : ℝ) + 2 * (m : ℝ) := by push_cast; rfl
    exact ⟨by rw [hh']; ring, by rw [hg', hm']; ring⟩
