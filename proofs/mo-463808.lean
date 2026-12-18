import OMAStatements.S_mo_463808
import Mathlib.Algebra.Star.Unitary

open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_463808.main := by
  intro n d B C hB _ _ μ hμ
  let D := diagonal d
  let N := fromBlocks D B C (-Dᴴ)
  let J : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ := fromBlocks 0 1 (-1) 0
  let U : unitary (Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ) :=
    ⟨J, Unitary.mem_iff.2 (by
      change Jᴴ * J = 1 ∧ J * Jᴴ = 1
      constructor <;> rw [← fromBlocks_one (l := Fin n) (m := Fin n)] <;>
        simp [J, fromBlocks_conjTranspose, fromBlocks_multiply])⟩
  have hm : (U : Matrix _ _ ℂ) * (-star N) * (star U : Matrix _ _ ℂ) =
      fromBlocks D B Cᴴ (-Dᴴ) := by
    change J * (-Nᴴ) * Jᴴ = _
    simp [J, N, fromBlocks_conjTranspose, fromBlocks_neg, fromBlocks_multiply, hB]
  change -star μ ∈ spectrum ℂ (fromBlocks D B Cᴴ (-Dᴴ))
  rw [← hm, Unitary.spectrum_star_right_conjugate, ← spectrum.neg_eq, spectrum.map_star]
  simpa [N, D, Set.mem_neg, Set.mem_star] using hμ
