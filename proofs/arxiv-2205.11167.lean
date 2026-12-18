import OMAStatements.S_arxiv_2205_11167
import Mathlib

open OMA.S_arxiv_2205_11167

theorem OMA.solution : type_of% @OMA.S_arxiv_2205_11167.main := by
  intro x h
  have hmem : sphereB ∈ spinalSpheres := by
    unfold spinalSpheres
    exact List.mem_cons_self
  have := h ⌊(x + 1 / 2) / 2⌋ sphereB hmem
  have h1 : ((⌊(x + 1 / 2) / 2⌋ : ℤ) : ℝ) ≤ (x + 1 / 2) / 2 := Int.floor_le _
  have h2 : (x + 1 / 2) / 2 < ((⌊(x + 1 / 2) / 2⌋ : ℤ) : ℝ) + 1 := Int.lt_floor_add_one _
  unfold SpinalSphere.Exterior sphereB at this
  simp only at this
  set k : ℝ := ((⌊(x + 1 / 2) / 2⌋ : ℤ) : ℝ)
  set w := x - 2 * k - 1 / 2 with hw
  have hlo : -1 ≤ w := by rw [hw]; linarith
  have hhi : w ≤ 1 := by rw [hw]; linarith
  have e : x - 2 * k = w + 1 / 2 := by rw [hw]; ring
  rw [e] at this
  nlinarith [mul_nonneg (sub_nonneg.2 hlo) (sub_nonneg.2 hhi), sq_nonneg w,
    mul_nonneg (sq_nonneg w) (mul_nonneg (by linarith : (0:ℝ) ≤ w + 1) (by linarith : (0:ℝ) ≤ 1 - w)),
    mul_nonneg (sq_nonneg w) (by linarith : (0:ℝ) ≤ w + 1),
    mul_nonneg (sq_nonneg w) (by linarith : (0:ℝ) ≤ 1 - w)]
