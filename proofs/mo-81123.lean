import OMAStatements.S_mo_81123
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_81123.main := by
  intro G _ _
  haveI : NeZero ((Fintype.card G : ℂ)) := ⟨Nat.cast_ne_zero.2 Fintype.card_ne_zero⟩
  obtain ⟨n, d, hd, ⟨e⟩⟩ :=
    IsSemisimpleRing.exists_algEquiv_pi_matrix_of_isAlgClosed ℂ (MonoidAlgebra ℂ G)
  refine ⟨n, d, e, fun i => Nat.pos_of_ne_zero (hd i).out, fun a => ?_⟩
  have h1 : (Algebra.lmul ℂ (MonoidAlgebra ℂ G) a).det ≠ 0 ↔ IsUnit a := by
    rw [← isUnit_iff_ne_zero, ← LinearMap.isUnit_iff_isUnit_det, Algebra.lmul_isUnit_iff]
  have h2 : IsUnit a ↔ IsUnit (e a) := (isUnit_map_iff e a).symm
  have h4 : ∀ i, IsUnit (e a i) ↔ (e a i).det ≠ 0 := fun i => by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  rw [← not_iff_not]
  push Not
  rw [h1, h2, Pi.isUnit_iff]
  exact forall_congr' h4
