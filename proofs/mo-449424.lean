-- Upstream: statements/mo-449424.lean (declaration OMA.S_mo_449424.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_449424
import Mathlib

open OMA.S_mo_449424

theorem OMA.solution : type_of% @OMA.S_mo_449424.main := by
  intro X Y _ _
  refine ⟨fun x y x' y' => ⟨?_, ?_, ?_⟩, fun x y x' y' z' hxy' hyy' => ?_,
    fun f c hc hf x y x' y' => ?_⟩
  · simp only [crossRatio]; ring
  · simp only [crossRatio, dist_comm x' x, dist_comm y' y, dist_comm x' y, dist_comm y' x]
    ring
  · simp only [crossRatio, inv_div]
  · have h1 : dist x y' ≠ 0 := dist_ne_zero.mpr hxy'
    have h2 : dist y y' ≠ 0 := dist_ne_zero.mpr hyy'
    simp only [crossRatio]
    rw [div_mul_div_comm, ← mul_div_mul_right (dist x x' * dist y z') (dist x z' * dist y x')
      (mul_ne_zero h1 h2)]
    congr 1 <;> ring
  · have hc' : c * c ≠ 0 := by positivity
    simp only [crossRatio, hf]
    rw [show ∀ p q r s : ℝ, c * p * (c * q) / (c * r * (c * s)) = p * q / (r * s) from
      fun p q r s => by rw [mul_mul_mul_comm, mul_mul_mul_comm c r, mul_div_mul_left _ _ hc']]
