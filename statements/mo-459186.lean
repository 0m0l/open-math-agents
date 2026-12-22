import Mathlib

/-!
# Anisotropic kernel of groups of type A

Source: https://mathoverflow.net/questions/459186

Let `D` be a finite-dimensional central division algebra of degree `d` over a
field `k`. The group in the question is the inner type A group
`SL_(r+1)(D)` of Tits index `¹A_(n,r)^(d)`, where `n + 1 = (r + 1) * d`.
The semisimple anisotropic kernel is the product of `r + 1` copies of
`SL_1(D)`, embedded as the diagonal blocks.

We identify the subgroups inside the ambient group by their geometric points over
`AlgebraicClosure k`, using any matrix splitting of the scalar extension of `D`.
The scalar diagonal torus with product of scalars one is split of dimension `r`
and is therefore maximal for the given Tits index. The semisimple anisotropic
kernel is the derived algebraic subgroup of its centralizer. The block map is
the scalar extension of diagonal insertion over `k`. Each block is a unit of
the scalar extension of `D` with reduced norm one, evaluated by the determinant
in the chosen splitting. Identifying the resulting geometric subgroups inside
the ambient group identifies the closed reduced algebraic subgroups over `k`.
-/

namespace OMA.S_mo_459186

open Matrix
open scoped TensorProduct commutatorElement

/-- Geometric points of the scalar diagonal torus with product of scalars one. -/
def scalarTorus (L : Type*) [Field L] (r d : ℕ) :
    Set (SpecialLinearGroup (Fin d × Fin (r + 1)) L) :=
  {g | ∃ t : Fin (r + 1) → L, (∏ i, t i) = 1 ∧
    g.val = diagonal (fun p => t p.2)}

/-- The product of the split special linear groups embedded by diagonal blocks. -/
def blockSpecial (L : Type*) [Field L] (r d : ℕ) :
    (Fin (r + 1) → SpecialLinearGroup (Fin d) L) →*
      SpecialLinearGroup (Fin d × Fin (r + 1)) L where
  toFun g := ⟨blockDiagonal (fun i => (g i).val), by
    rw [det_blockDiagonal]
    simp⟩
  map_one' := Subtype.ext (blockDiagonal_one)
  map_mul' g h := Subtype.ext (blockDiagonal_mul (fun i => (g i).val) (fun i => (h i).val))

variable {k D : Type*} [Field k] [DivisionRing D] [Algebra k D]

/-- Reduced norm on the units of the scalar extension, in splitting coordinates. -/
noncomputable def normOnUnits {d : ℕ}
    (splitting : (AlgebraicClosure k ⊗[k] D) ≃ₐ[AlgebraicClosure k]
      Matrix (Fin d) (Fin d) (AlgebraicClosure k)) :
    (AlgebraicClosure k ⊗[k] D)ˣ →* (AlgebraicClosure k)ˣ :=
  GeneralLinearGroup.det.comp (Units.map splitting.toRingEquiv.toMonoidHom)

/-- Each geometric norm-one unit gives a special linear block in splitting coordinates. -/
noncomputable def normOneToBlock {d : ℕ}
    (splitting : (AlgebraicClosure k ⊗[k] D) ≃ₐ[AlgebraicClosure k]
      Matrix (Fin d) (Fin d) (AlgebraicClosure k)) :
    (normOnUnits splitting).ker →* SpecialLinearGroup (Fin d) (AlgebraicClosure k) where
  toFun x := ⟨splitting (x.val : AlgebraicClosure k ⊗[k] D), by
    exact congrArg Units.val x.property⟩
  map_one' := Subtype.ext (map_one splitting)
  map_mul' x y := Subtype.ext (map_mul splitting (x.val : AlgebraicClosure k ⊗[k] D) y.val)

/-- The diagonal embedding of the product of the geometric norm-one groups. -/
noncomputable def normOneBlocks {r d : ℕ}
    (splitting : (AlgebraicClosure k ⊗[k] D) ≃ₐ[AlgebraicClosure k]
      Matrix (Fin d) (Fin d) (AlgebraicClosure k)) :
    (Fin (r + 1) → (normOnUnits splitting).ker) →*
      SpecialLinearGroup (Fin d × Fin (r + 1)) (AlgebraicClosure k) :=
  (blockSpecial (AlgebraicClosure k) r d).comp
    { toFun := fun g i => normOneToBlock splitting (g i)
      map_one' := funext fun _ => map_one _
      map_mul' := fun _ _ => funext fun _ => map_mul _ _ _ }

theorem main :
    ∀ (k D : Type*) [Field k] [DivisionRing D] [Algebra k D]
    [Algebra.IsCentral k D] [FiniteDimensional k D]
    (r d : ℕ), 0 < d → 1 < (r + 1) * d →
    ∀ (splitting : (AlgebraicClosure k ⊗[k] D) ≃ₐ[AlgebraicClosure k]
      Matrix (Fin d) (Fin d) (AlgebraicClosure k)),
    let C := Subgroup.centralizer (scalarTorus (AlgebraicClosure k) r d)
    ⁅C, C⁆ = (normOneBlocks (r := r) splitting).range ∧
      Function.Injective (normOneBlocks (r := r) splitting) := by
  sorry

end OMA.S_mo_459186
