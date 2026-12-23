import Mathlib

/-!
# How to obtain a faithful representation of $\pi_{1}(\Sigma_{2})$ into ${\rm PSL}(2,\mathbb{Z}[i])$?

Asked by Haimiao Chen on MathOverflow. https://mathoverflow.net/questions/223365
Credit: @evnsnclr

Does the fundamental group of the closed orientable surface of genus two admit an
injective group homomorphism into the projective special linear group of degree two
over the Gaussian integers?

The sentence specifying that `Σ₂` is the closed orientable surface of genus 2
fixes the domain. We use its standard polygon presentation with generators
`a₁, b₁, a₂, b₂` and boundary word `[a₁,b₁][a₂,b₂]`, where `[a,b] = aba⁻¹b⁻¹`.
The title fixes the target `PSL(2, ℤ[i])` and asks for a faithful representation,
meaning an injective group homomorphism. The target uses `GaussianInt` for `ℤ[i]`
and Mathlib's quotient of determinant-one matrices by their center. In degree
two over the Gaussian integers this center consists of `I` and `-I`.

As a numerical control, the four Gaussian integer matrices from Maskit's
Theorem 4 have determinant one. Substituting `b⁻¹, d⁻¹, g⁻¹, e⁻¹` for the four
generators gives the identity matrix for the boundary word. Maskit gives the
complete relation for the subgroup in Theorem 4, with genus two in Remark 1.
https://www.acadsci.fi/mathematica/1969/no442pp01-08.pdf#page=5
-/

namespace OMA.S_mo_223365

open scoped MatrixGroups commutatorElement

/-- The boundary word of the genus-two polygon, with edge labels in order of first appearance. -/
def surfaceRelator : FreeGroup (Fin 4) :=
  ⁅FreeGroup.of (0 : Fin 4), FreeGroup.of (1 : Fin 4)⁆ *
    ⁅FreeGroup.of (2 : Fin 4), FreeGroup.of (3 : Fin 4)⁆

/-- The standard presentation of the fundamental group of the closed orientable genus-two surface. -/
abbrev SurfaceGroup := PresentedGroup {surfaceRelator}

theorem main : ∃ ρ : SurfaceGroup →* PSL(2, GaussianInt), Function.Injective ρ := by
  sorry

end OMA.S_mo_223365

