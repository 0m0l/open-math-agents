import OMAStatements.S_arxiv_2205_11167
import Mathlib.Tactic.Linarith

open OMA.S_arxiv_2205_11167

theorem OMA.solution : type_of% @OMA.S_arxiv_2205_11167.main := by
  intro x h
  set k : ℤ := ⌊x / 2⌋
  have hk1 : (k : ℝ) ≤ x / 2 := Int.floor_le (x / 2)
  have hk2 : x / 2 < (k : ℝ) + 1 := Int.lt_floor_add_one (x / 2)
  set u : ℝ := x - 2 * (k : ℝ)
  have hu0 : 0 ≤ u := by linarith
  have hu2 : u < 2 := by linarith
  by_cases hu1 : u ≤ 1
  · have hB : sphereB.Exterior u 0 (0 + 4 * (k : ℝ) * 0) :=
      h k sphereB (by simp [spinalSpheres])
    simp only [SpinalSphere.Exterior, sphereB] at hB
    have hsq1 : (u - 1) ^ 2 ≤ 1 := by nlinarith
    have hsq2 : ((u - 1) ^ 2 + 1) ^ 2 ≤ 4 := by nlinarith
    have hsq3 : (-2 * u) ^ 2 ≤ 4 := by nlinarith
    nlinarith
  · have h6 : (⟨2, 0, 0, 4⟩ : SpinalSphere).Exterior u 0 (0 + 4 * (k : ℝ) * 0) :=
      h k ⟨2, 0, 0, 4⟩ (by simp [spinalSpheres])
    simp only [SpinalSphere.Exterior] at h6
    have hsq1 : (u - 2) ^ 2 ≤ 1 := by nlinarith
    have hsq2 : ((u - 2) ^ 2) ^ 2 ≤ 1 := by nlinarith
    nlinarith
