import Mathlib

open scoped TensorProduct BigOperators

namespace OMA.S_mo_149348

theorem main : ∀ {A : Type*} {n : Type*} [Ring A] [StarRing A] [HopfAlgebra ℂ A]
    [Fintype n] [DecidableEq n] (u : Matrix n n A),
    (∀ i j, Coalgebra.comul (u i j) = ∑ k, u i k ⊗ₜ[ℂ] u k j) →
    Matrix.conjTranspose u * u = 1 →
    u * Matrix.conjTranspose u = 1 →
    u.map (fun x => HopfAlgebra.antipode (R := ℂ) (A := A) x) = Matrix.conjTranspose u := by
  sorry

end OMA.S_mo_149348
