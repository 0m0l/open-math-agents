import Mathlib

/-!
# Cofactor identity for the Lagrangian interface normal

Fei Jiang, Han Jiang, and Song Jiang, *Rayleigh-Taylor Instability in Stratified
Compressible Fluids with/without the Interfacial Surface Tension*, equation (1.19).
https://arxiv.org/abs/2309.13370

At a point let M be the Jacobian of the Lagrangian deformation, J its determinant,
and A the transpose of its inverse. Then J A applied to the third coordinate vector
is the cross product of the first two columns of M, the tangent vectors to the interface.
-/

open Matrix

namespace OMA.S_arxiv_2309_13370

theorem main : ∀ (M : Matrix (Fin 3) (Fin 3) ℝ), M.det ≠ 0 →
    M.det • ((M⁻¹)ᵀ *ᵥ (Pi.single 2 1 : Fin 3 → ℝ)) =
      (fun i => M i 0) ⨯₃ (fun i => M i 1) := by
  sorry

end OMA.S_arxiv_2309_13370
