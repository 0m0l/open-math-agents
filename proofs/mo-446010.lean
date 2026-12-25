import OMAStatements.S_mo_446010
import Mathlib

open OMA.S_mo_446010

theorem OMA.solution : type_of% @OMA.S_mo_446010.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro g k; unfold chiFano; ring
  · intro g k
    refine ⟨by unfold chiFano; ring, by unfold chiFano; ring, by unfold chiFano; ring,
      by unfold chiFano; ring⟩
  · intro g hg
    have h1 : chiFano g 1 = g + 2 := by unfold chiFano; ring
    rw [h1]; exact ⟨by linarith, by linarith⟩
  · intro g k
    exact ⟨by unfold chiFano; ring, by unfold chiFano; ring⟩
  · intro g k
    have h6 : (6 : ℤ) ∣ k * (k + 1) * (2 * k + 1) := by
      have h2 : (2 : ℤ) ∣ k * (k + 1) * (2 * k + 1) := by
        rcases Int.even_or_odd k with ⟨t, ht⟩ | ⟨t, ht⟩
        · exact ⟨t * (k + 1) * (2 * k + 1), by rw [ht]; ring⟩
        · exact ⟨k * (t + 1) * (2 * k + 1), by rw [ht]; ring⟩
      have h3 : (3 : ℤ) ∣ k * (k + 1) * (2 * k + 1) := by
        have hmod : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
        rcases hmod with hm | hm | hm
        · exact ⟨(k / 3) * (k + 1) * (2 * k + 1), by
            have hk : k = 3 * (k / 3) := by omega
            calc k * (k + 1) * (2 * k + 1) = (3 * (k / 3)) * (3 * (k / 3) + 1) * (2 * (3 * (k / 3)) + 1) := by rw [← hk]
              _ = 3 * ((k / 3) * (3 * (k / 3) + 1) * (2 * (3 * (k / 3)) + 1)) := by ring
              _ = 3 * ((k / 3) * (k + 1) * (2 * k + 1)) := by rw [← hk]⟩
        · exact ⟨k * (k + 1) * (2 * (k / 3) + 1), by
            have hk : k = 3 * (k / 3) + 1 := by omega
            calc k * (k + 1) * (2 * k + 1) = k * (k + 1) * (2 * (3 * (k / 3) + 1) + 1) := by rw [← hk]
              _ = 3 * (k * (k + 1) * (2 * (k / 3) + 1)) := by ring⟩
        · exact ⟨k * (k / 3 + 1) * (2 * k + 1), by
            have hk : k = 3 * (k / 3) + 2 := by omega
            calc k * (k + 1) * (2 * k + 1) = k * (3 * (k / 3) + 2 + 1) * (2 * k + 1) := by rw [← hk]
              _ = 3 * (k * (k / 3 + 1) * (2 * k + 1)) := by ring⟩
      obtain ⟨u, hu⟩ := h2
      obtain ⟨v, hv⟩ := h3
      exact ⟨2 * v - u, by linarith⟩
    obtain ⟨q, hq⟩ := h6
    refine ⟨(g - 1) * q + 2 * k + 1, ?_⟩
    have hqQ : ((k : ℚ) * ((k : ℚ) + 1) * (2 * (k : ℚ) + 1)) = 6 * (q : ℚ) := by
      exact_mod_cast hq
    unfold chiFano
    push_cast
    calc 1 + (k : ℚ) * (2 * (g : ℚ) - 2 + 24) / 12 + (k : ℚ) ^ 2 * (2 * (g : ℚ) - 2) / 4 +
            (k : ℚ) ^ 3 * (2 * (g : ℚ) - 2) / 6
        = ((g : ℚ) - 1) * ((k : ℚ) * ((k : ℚ) + 1) * (2 * (k : ℚ) + 1)) / 6 + 2 * (k : ℚ) + 1 := by ring
      _ = ((g : ℚ) - 1) * (6 * (q : ℚ)) / 6 + 2 * (k : ℚ) + 1 := by rw [hqQ]
      _ = ((g : ℚ) - 1) * (q : ℚ) + 2 * (k : ℚ) + 1 := by ring
