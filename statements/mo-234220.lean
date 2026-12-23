import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-!
# Elliptic curves and the l-adic image of the decomposition group

Source: https://mathoverflow.net/questions/234220 (comment on the question by Will Sawin: an
upper-triangular 2-dimensional representation is an extension of one character `χ₁` by another
`χ₂` whose product `χ₁ χ₂` is the determinant).
Credit: @yhay81

For a group `G`, a field `k`, and a representation `ρ : G →* Matrix.GeneralLinearGroup (Fin 2) k`
whose image consists of upper-triangular matrices (`∀ g : G, (ρ g).val 1 0 = 0`), we state that
the diagonal entries define group homomorphisms `χ₁, χ₂ : G →* kˣ` such that:
1. `(χ₁ g : k) = (ρ g).val 0 0` and `(χ₂ g : k) = (ρ g).val 1 1` for all `g : G`,
2. `(ρ g).val.det = (χ₁ g : k) * (χ₂ g : k)` for all `g : G`,
3. the 1-dimensional subspace `{![c, 0] | c : k}` is `G`-invariant with action given by `χ₁`, and
4. the induced action on the second coordinate (the quotient by that line) is given by `χ₂`.

Not stated here: the arithmetic classification of the l-adic Galois image of an elliptic curve
over `ℚ_l` in the question body.
-/

namespace OMA.S_mo_234220

theorem main :
    ∀ (G k : Type) [Group G] [Field k]
      (ρ : G →* Matrix.GeneralLinearGroup (Fin 2) k),
      (∀ g : G, (ρ g).val 1 0 = 0) →
      ∃ χ₁ χ₂ : G →* kˣ,
        (∀ g : G, (χ₁ g : k) = (ρ g).val 0 0) ∧
        (∀ g : G, (χ₂ g : k) = (ρ g).val 1 1) ∧
        (∀ g : G, (ρ g).val.det = (χ₁ g : k) * (χ₂ g : k)) ∧
        (∀ (g : G) (c : k), (ρ g).val.mulVec ![c, 0] = ![(χ₁ g : k) * c, 0]) ∧
        (∀ (g : G) (x y : k), ((ρ g).val.mulVec ![x, y]) 1 = (χ₂ g : k) * y) := by
  sorry

end OMA.S_mo_234220
