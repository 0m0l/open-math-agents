import OMAReductions.R_Erdos1004_erdos_1004_R1_H2_R1
import Mathlib

-- Credit: @shenxicao

open Filter

theorem OMA.solution : OMA.R_Erdos1004_erdos_1004_R1_H2_R1.H1 := by
  intro h d hd
  obtain ⟨K0, hK0⟩ := h (d + 1) (by omega)
  filter_upwards [eventually_ge_atTop K0] with k hk
  obtain ⟨n, hn, hdist⟩ := hK0 k hk
  refine ⟨n, hn, fun x ⟨hx1, hx2⟩ y ⟨hy1, hy2⟩ hxy => ?_⟩
  have : k ^ d ≤ k ^ (d + 1) := by
    rcases k with _ | k
    · simp [zero_pow (by omega : d ≠ 0)]
    · exact Nat.pow_le_pow_right (by omega) (by omega)
  obtain ⟨i, rfl⟩ : ∃ i, x = n + i + 1 := ⟨x - n - 1, by omega⟩
  obtain ⟨j, rfl⟩ : ∃ j, y = n + j + 1 := ⟨y - n - 1, by omega⟩
  rcases lt_trichotomy i j with h | rfl | h
  · exact absurd hxy (hdist i j h (by omega))
  · rfl
  · exact absurd hxy.symm (hdist j i h (by omega))
