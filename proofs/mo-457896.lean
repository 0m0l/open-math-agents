import OMAStatements.S_mo_457896
import Mathlib
-- Credit: @pankajarm

/-- Conjugation by a unitary as a star-ring equivalence. -/
def OMA.conjUnitaryEquiv (A : Type) [Ring A] [StarRing A] (u : unitary A) : A ≃⋆+* A where
  toFun x := (u : A) * x * star (u : A)
  invFun x := star (u : A) * x * (u : A)
  left_inv x := by
    simp only
    have h1 : star (u : A) * (u : A) = 1 := Unitary.coe_star_mul_self u
    calc star (u : A) * ((u : A) * x * star (u : A)) * (u : A)
        = (star (u : A) * (u : A)) * x * (star (u : A) * (u : A)) := by noncomm_ring
      _ = x := by rw [h1]; simp
  right_inv x := by
    simp only
    have h1 : (u : A) * star (u : A) = 1 := Unitary.coe_mul_star_self u
    calc (u : A) * (star (u : A) * x * (u : A)) * star (u : A)
        = ((u : A) * star (u : A)) * x * ((u : A) * star (u : A)) := by noncomm_ring
      _ = x := by rw [h1]; simp
  map_mul' x y := by
    have h1 : star (u : A) * (u : A) = 1 := Unitary.coe_star_mul_self u
    calc (u : A) * (x * y) * star (u : A)
        = (u : A) * x * 1 * y * star (u : A) := by rw [mul_one, mul_assoc (u : A) x y]
      _ = (u : A) * x * star (u : A) * ((u : A) * y * star (u : A)) := by
          rw [← h1]; noncomm_ring
  map_add' x y := by noncomm_ring
  map_star' x := by
    show (u : A) * star x * star (u : A) = star ((u : A) * x * star (u : A))
    rw [star_mul, star_mul, star_star, mul_assoc]

theorem OMA.solution : type_of% @OMA.S_mo_457896.main :=
  fun A _ _ u => ⟨OMA.conjUnitaryEquiv A u, fun _ => rfl, fun _ => rfl⟩
