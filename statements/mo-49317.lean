import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Prod
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Algebra.Group.Subgroup.Ker

namespace OMA.S_mo_49317

/- Source: https://mathoverflow.net/questions/49317 by user631.
In the Betti model of E squared, the complex Mumford–Tate group acts
diagonally when E is non-CM. For E times a negative quadratic twist of E,
the same diagonal subgroup acts, and conjugation acquires a sign on the
second summand. The forms below are the two product polarizations in
symplectic bases. -/

abbrev W := ℂ × ℂ
abbrev V := W × W

def diagonal : (W ≃ₗ[ℂ] W) →* (V ≃ₗ[ℂ] V) where
  toFun a := a.prodCongr a
  map_one' := LinearEquiv.ext fun _ => rfl
  map_mul' _ _ := LinearEquiv.ext fun _ => rfl

abbrev diagonalNormalizer := Subgroup.normalizer (diagonal.range : Set (V ≃ₗ[ℂ] V))

def reflection : W ≃ₗ[ℂ] W :=
  (LinearEquiv.refl ℂ ℂ).prodCongr (LinearEquiv.neg ℂ)

def sign : V ≃ₗ[ℂ] V :=
  (LinearEquiv.refl ℂ W).prodCongr (LinearEquiv.neg ℂ)

def untwisted : V ≃ₗ[ℂ] V := diagonal reflection

def twisted : V ≃ₗ[ℂ] V := untwisted * sign

def polarization (v w : V) : ℂ :=
  v.1.1 * w.1.2 - v.1.2 * w.1.1 + (v.2.1 * w.2.2 - v.2.2 * w.2.1)

theorem main :
    untwisted ∈ diagonalNormalizer ∧ twisted ∈ diagonalNormalizer ∧
    untwisted * untwisted = 1 ∧ twisted * twisted = 1 ∧
    (∀ v w : V,
      polarization (untwisted v) (untwisted w) = -polarization v w ∧
      polarization (twisted v) (twisted w) = -polarization v w) ∧
    (∀ a ∈ diagonalNormalizer, a * untwisted * a⁻¹ ≠ twisted) := by sorry

end OMA.S_mo_49317
