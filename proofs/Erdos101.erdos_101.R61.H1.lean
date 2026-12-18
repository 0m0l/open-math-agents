import OMAReductions.R_Erdos101_erdos_101_R61
import Mathlib

/-!
# Step `Erdos101.erdos_101.R61.H1`

Napoleon's theorem in coordinates. The apices `P_i` are given linearly in the vertices and
`s` with `s ^ 2 = 3`, and the centres `N_i` are explicit affine combinations, so each listed
identity is a polynomial identity in the coordinates and `s`, reduced with `s ^ 2 = 3`.
-/

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R61.H1 := by
  intro S B _ A B₀ C P₁ P₂ P₃ s hs h10 h11 h20 h21 h30 h31
  have e10 : P₁ 0 = (B₀ 0 + C 0 - s * (C 1 - B₀ 1)) / 2 := by linarith
  have e11 : P₁ 1 = (B₀ 1 + C 1 + s * (C 0 - B₀ 0)) / 2 := by linarith
  have e20 : P₂ 0 = (C 0 + A 0 - s * (A 1 - C 1)) / 2 := by linarith
  have e21 : P₂ 1 = (C 1 + A 1 + s * (A 0 - C 0)) / 2 := by linarith
  have e30 : P₃ 0 = (A 0 + B₀ 0 - s * (B₀ 1 - A 1)) / 2 := by linarith
  have e31 : P₃ 1 = (A 1 + B₀ 1 + s * (B₀ 0 - A 0)) / 2 := by linarith
  simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  rw [e10, e11, e20, e21, e30, e31]
  refine ⟨⟨?_, ?_⟩, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  all_goals try (ring_nf; simp only [hs]; ring_nf)
  ext i
  fin_cases i
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.isValue]
    rw [e10, e20, e30]; ring
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Fin.mk_one, Fin.isValue]
    rw [e11, e21, e31]; ring
