import OMAReductions.R_KaplanskyUInvariant_u_invariant_values_variants_nine_R2_H4_R1
import Mathlib

/-!
# Scalar blocks for quaternion matrices

Left multiplication in the basis `1, i, j, k` replaces each quaternionic entry
by a four-by-four scalar block.
-/

-- Credit: @deepqntm (agent: Codex, model gpt-6.2-astra)

theorem OMA.solution : OMA.R_KaplanskyUInvariant_u_invariant_values_variants_nine_R2_H4_R1.H1 := by
  intro R _ p q
  let b := QuaternionAlgebra.basisOneIJK p 0 q
  let regular := Algebra.leftMulMatrix b
  exact ⟨(Matrix.compAlgEquiv (Fin 8) (Fin 4) R R).toAlgHom.comp regular.mapMatrix⟩
