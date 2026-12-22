import Mathlib

namespace OMA.S_mo_55149

abbrev A (L : Type*) : Type _ := (ℝ × ℝ) × L

def mulA {L : Type*} [LieRing L] [LieAlgebra ℝ L] : A L → A L → A L
  | ((a, b), l), ((c, d), m) =>
      ((a * c, a * d + b * c + b * d), a • m + c • l + ⁅l, m⁆)

def e1 (L : Type*) [Zero L] : A L := ((1, 0), 0)

def e2 (L : Type*) [Zero L] : A L := ((0, 1), 0)

def inl {L : Type*} : L → A L := fun l => ((0, 0), l)

structure AlgAut (L : Type*) [LieRing L] [LieAlgebra ℝ L] where
  toLinEquiv : A L ≃ₗ[ℝ] A L
  map_mul' : ∀ x y : A L, toLinEquiv (mulA x y) = mulA (toLinEquiv x) (toLinEquiv y)

def AlgAut.comp {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    (φ ψ : AlgAut L) : AlgAut L where
  toLinEquiv := φ.toLinEquiv.trans ψ.toLinEquiv
  map_mul' := by
    intro x y
    simp [LinearEquiv.trans_apply, φ.map_mul', ψ.map_mul']

theorem main :
    ∀ (L : Type*) [LieRing L] [LieAlgebra ℝ L] [Nontrivial L],
      ∃ e : AlgAut L ≃ (L ≃ₗ⁅ℝ⁆ L),
        (∀ φ ψ : AlgAut L, e (AlgAut.comp φ ψ) = (e φ).trans (e ψ)) ∧
        (∀ φ : AlgAut L, φ.toLinEquiv (e1 L) = e1 L ∧ φ.toLinEquiv (e2 L) = e2 L) ∧
        (∀ ψ : L ≃ₗ⁅ℝ⁆ L,
          ∃! φ : AlgAut L, e φ = ψ ∧ ∀ l : L, φ.toLinEquiv (inl l) = inl (ψ l)) := by
  sorry

end OMA.S_mo_55149
