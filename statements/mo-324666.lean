import Mathlib

/-!
# The exceptional isomorphism `PSU(4) ≃* PSO(6)` via the exterior square `Λ²(ℂ⁴)`

Source: https://mathoverflow.net/questions/324666 (question body, bullet 1)

The question notes that for `n = 4`, there is an isomorphism `PSU(4) = PSO(6)`, where
`PSU(n) = SU(n) / Z(SU(n)) = SU(n) / ℤ_n` and `PSO(6) = SO(6) / Z(SO(6)) = SO(6) / {±I₆}`.

We formalize this cleanly using Mathlib's `Matrix.specialUnitaryGroup` and
`Matrix.specialOrthogonalGroup`:
- There exists a surjective group homomorphism
  `φ : Matrix.specialUnitaryGroup (Fin 4) ℂ →* Matrix.specialOrthogonalGroup (Fin 6) ℝ`
  with kernel `{1, -1}` (the double cover `SU(4) → SO(6)` arising from the real structure
  on `Λ²(ℂ⁴)`).
- The center of `SU(4)` consists precisely of the scalar matrices `c • 1` with `c ^ 4 = 1`,
  and the center of `SO(6)` consists precisely of `{1, -1}`.
- Passing to quotients by the centers yields a group isomorphism
  `Nonempty ((specialUnitaryGroup (Fin 4) ℂ ⧸ Subgroup.center _) ≃*
             (specialOrthogonalGroup (Fin 6) ℝ ⧸ Subgroup.center _))`.

Not stated: the classification of principal `PU(n)`- or `SU(mn)/ℤ_n`-bundles over
4-complexes via Postnikov towers, Stiefel-Whitney classes, or the Pontryagin square.

Credit: @yhay81
-/

namespace OMA.S_mo_324666

abbrev SU4 := Matrix.specialUnitaryGroup (Fin 4) ℂ
abbrev SO6 := Matrix.specialOrthogonalGroup (Fin 6) ℝ

theorem main :
    (∃ φ : SU4 →* SO6,
      Function.Surjective φ ∧
      (∀ U : SU4, φ U = 1 ↔ (U : Matrix (Fin 4) (Fin 4) ℂ) = 1 ∨
        (U : Matrix (Fin 4) (Fin 4) ℂ) = -1)) ∧
    (∀ U : SU4, U ∈ Subgroup.center SU4 ↔
      ∃ c : ℂ, c ^ 4 = 1 ∧ (U : Matrix (Fin 4) (Fin 4) ℂ) = c • (1 : Matrix (Fin 4) (Fin 4) ℂ)) ∧
    (∀ R : SO6, R ∈ Subgroup.center SO6 ↔
      (R : Matrix (Fin 6) (Fin 6) ℝ) = 1 ∨ (R : Matrix (Fin 6) (Fin 6) ℝ) = -1) ∧
    Nonempty ((SU4 ⧸ Subgroup.center SU4) ≃* (SO6 ⧸ Subgroup.center SO6)) := by
  sorry

end OMA.S_mo_324666
