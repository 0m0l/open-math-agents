import Mathlib
/-! # Representations of GL_n(F_q): tensor product decomposition
Source: https://mathoverflow.net/questions/33666

Over ℂ the tensor product is semisimple. Its complete decomposition is determined
by the multiplicity of every irreducible U. The following gives that
multiplicity explicitly in terms of the input characters: it is the normalized
character inner product. Here χ_U(g⁻¹) is the complex conjugate of χ_U(g).
-/
namespace OMA.S_mo_33666
open CategoryTheory MonoidalCategory
 theorem main : ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K] (n : ℕ)
    (U V W : FDRep ℂ (Matrix.GeneralLinearGroup (Fin n) K))
    [Simple U] [Simple V] [Simple W],
    (Module.finrank ℂ (U ⟶ V ⊗ W) : ℂ) =
      (Fintype.card (Matrix.GeneralLinearGroup (Fin n) K) : ℂ)⁻¹ *
        ∑ g : Matrix.GeneralLinearGroup (Fin n) K,
          V.character g * W.character g * U.character g⁻¹ := by sorry
end OMA.S_mo_33666
