import Mathlib

/-!
The question recalls that the four classical families of Dynkin diagrams `A_ℓ, B_ℓ, C_ℓ, D_ℓ` are
usually listed only for `ℓ ≥ 1, 2, 3, 4` respectively, to avoid repetitions such as `A_1 = C_1` and
`B_2 = C_2`, and asks whether the family `C_ℓ` should instead be taken from `ℓ = 1`. This file states
the coincidences behind that convention, at the level of Cartan matrices (Mathlib's
`CartanMatrix.A`, `B`, `C`, `D`): `B_1`, `C_1` and `A_1` are equal; `B_2` and `C_2` agree after
swapping the two nodes; `D_3` and `A_3` agree after relabeling the nodes. It also records that `C_ℓ`
is the transpose of `B_ℓ` for every `ℓ`.

Not stated here: the facts about `Sp(2n, ℝ)` and the other examples in the question, or any view on
which labelling is preferable.

Source: https://mathoverflow.net/questions/52323
-/

namespace OMA.S_mo_52323

open CartanMatrix

/-- `A_1 = B_1 = C_1`, `B_2 ≅ C_2`, `D_3 ≅ A_3` (each up to a relabeling of the nodes), and `C_ℓ = B_ℓᵀ`. -/
theorem main :
    B 1 = A 1 ∧ C 1 = A 1 ∧
      (∃ σ : Equiv.Perm (Fin 2), (C 2).submatrix σ σ = B 2) ∧
      (∃ σ : Equiv.Perm (Fin 3), (D 3).submatrix σ σ = A 3) ∧
      ∀ ℓ, (B ℓ).transpose = C ℓ := by
  sorry

end OMA.S_mo_52323
