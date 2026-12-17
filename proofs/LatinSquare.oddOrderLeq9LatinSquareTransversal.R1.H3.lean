import OMAReductions.R_LatinSquare_oddOrderLeq9LatinSquareTransversal_R1
import Mathlib

theorem OMA.solution : OMA.R_LatinSquare_oddOrderLeq9LatinSquareTransversal_R1.H3 := fun n _ L => by
  let α := Equiv.ofBijective _ (Finite.injective_iff_bijective.1 (L.row_injective 0))
  let β := Equiv.ofBijective _ (Finite.injective_iff_bijective.1 (L.col_injective (α.symm 0)))
  have : β.symm 0 = 0 := β.symm_apply_eq.2 (α.apply_symm_apply 0).symm
  refine ⟨⟨Matrix.of fun i j => L.mat (β.symm i) (α.symm j), fun i => (L.row_injective _).comp α.symm.injective, fun j a b h => β.symm.injective (L.col_injective _ h)⟩,
    fun i => ?_, β.apply_symm_apply, fun ⟨σ, h1, h2⟩ => ⟨fun r => α.symm (σ (β r)), fun a b h => β.injective (h1 (α.symm.injective h)), fun a b h => β.injective (h2 (by simpa using h))⟩⟩
  show L.mat (β.symm 0) _ = i
  rw [this]
  exact α.apply_symm_apply i
