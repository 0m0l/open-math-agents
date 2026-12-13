import Mathlib

namespace OMA.S_mo_513441

open Matrix
open scoped MatrixGroups

abbrev Indices (ℓ : ℕ) := Fin ℓ ⊕ Fin ℓ

/-- The inverse-transpose homomorphism on the general linear group. -/
def inverseTranspose (ℓ : ℕ) : GL (Indices ℓ) ℂ →* GL (Indices ℓ) ℂ where
  toFun g :=
    { val := (g⁻¹ : GL (Indices ℓ) ℂ).val.transpose
      inv := g.val.transpose
      val_inv := by rw [← Matrix.transpose_mul, g.mul_inv, Matrix.transpose_one]
      inv_val := by rw [← Matrix.transpose_mul, g.inv_mul, Matrix.transpose_one] }
  map_one' := Units.ext Matrix.transpose_one
  map_mul' g h := Units.ext (by
    change ((g * h)⁻¹ : GL (Indices ℓ) ℂ).val.transpose =
      (g⁻¹ : GL (Indices ℓ) ℂ).val.transpose * (h⁻¹ : GL (Indices ℓ) ℂ).val.transpose
    rw [_root_.mul_inv_rev, Units.val_mul, Matrix.transpose_mul])

noncomputable def graph (ℓ : ℕ) : GL (Indices ℓ) ℂ →* GL (Indices ℓ) ℂ :=
  let j := GeneralLinearGroup.mk'' (Matrix.J (Fin ℓ) ℂ) (Matrix.isUnit_det_J _ _)
  (MulAut.conj j).toMonoidHom.comp (inverseTranspose ℓ)

/-- The graph involution induced on the adjoint type A group over ℂ. -/
noncomputable def adjointGraph (ℓ : ℕ) : PGL(Indices ℓ, ℂ) →* PGL(Indices ℓ, ℂ) :=
  ProjGenLinGroup.lift (ProjGenLinGroup.mk.comp (graph ℓ)) (by
    ext u
    change ProjGenLinGroup.mk
      (graph ℓ (GeneralLinearGroup.scalar (Indices ℓ) u)) = 1
    have h : inverseTranspose ℓ (GeneralLinearGroup.scalar (Indices ℓ) u) =
        GeneralLinearGroup.scalar (Indices ℓ) u⁻¹ := by
      apply Units.ext
      change ((GeneralLinearGroup.scalar (Indices ℓ) u)⁻¹).val.transpose =
        (GeneralLinearGroup.scalar (Indices ℓ) u⁻¹).val
      rw [← map_inv, GeneralLinearGroup.coe_scalar]
      change (Matrix.diagonal fun _ : Indices ℓ ↦ (u⁻¹).val).transpose =
        Matrix.diagonal (fun _ : Indices ℓ ↦ (u⁻¹).val)
      ext i j
      simp [Matrix.diagonal, eq_comm]
    simp [graph, MulAut.conj_apply, h])

/-- The simply connected twisted group, using the inclusion of SL into GL. -/
noncomputable def twistedSimplyConnected (ℓ : ℕ) : Subgroup (SpecialLinearGroup (Indices ℓ) ℂ) :=
  ((graph ℓ).comp SpecialLinearGroup.toGL).eqLocus SpecialLinearGroup.toGL

/-- The adjoint twisted group consists of the fixed projective classes. -/
noncomputable def twistedAdjoint (ℓ : ℕ) : Subgroup (PGL(Indices ℓ, ℂ)) :=
  (adjointGraph ℓ).eqLocus (MonoidHom.id _)

/-- The adjoint type C group is the projective image of the symplectic group. -/
def projectiveSymplectic (ℓ : ℕ) : Subgroup (PGL(Indices ℓ, ℂ)) :=
  let toSL : symplecticGroup (Fin ℓ) ℂ →* SpecialLinearGroup (Indices ℓ) ℂ :=
    { toFun := fun g ↦ ⟨g.val, SymplecticGroup.det_eq_one g.property⟩
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl }
  (SpecialLinearGroup.toPGL.comp toSL).range

/--
Isomorphisms between certain twisted Chevalley groups and untwisted Chevalley groups.

Source: https://mathoverflow.net/questions/513441, asked by Deep Makadiya.
Credit: @evnsnclr

Part 1 asks whether, over ℂ and with identity field automorphism, the graph-fixed
group of type A at rank 2ℓ − 1 is isomorphic to the type C group of rank ℓ,
in each of the simply connected and adjoint forms.

The opening sentence about a nontrivial graph automorphism forces ℓ ≥ 2,
since the diagram of A₁ has no nontrivial symmetry. By the graph-automorphism
convention in that sentence, we use the pinned lift of diagram reversal,
which sends each simple-root generator to the reversed simple-root generator
with the same parameter. See §3.4.6 of https://arxiv.org/html/2505.24430v1.
In a symplectic basis it has matrix formula g ↦ J (g⁻¹)ᵀ J⁻¹, with J the
standard alternating matrix. The opening definition of the twist and the
identity field automorphism in part 1 give the full fixed subgroups of that
map and its projective descent. The simply connected and adjoint lattices
named in part 1 correspond respectively to SL and PGL for type A over ℂ,
and to Sp and its projective image for type C over ℂ. Isomorphism is
expressed as existence of a multiplicative equivalence.

The fixed-group identifications appear in §4 of
https://arxiv.org/pdf/1403.2889#page=5 for SL and in §5 of
https://jep.centre-mersenne.org/article/JEP_2015__2__153_0.pdf#page=12 for PGL.

Not stated here: Parts 2–4 ask for isomorphism classifications for intermediate
lattices, for other fields or rings, and between twisted groups, respectively.

Controls: At ℓ = 2 and 3, exact matrix multiplication in the signed
antidiagonal basis checked diagram reversal on every simple-root transvection
with parameter 1. In the block basis, with zero-based indices, the matrices
`g = I + 3E_{0,ℓ}`, `i g`, and `I + 3E_{0,1}` were fixed in GL and
PGL, fixed only in PGL, and fixed in neither, respectively. These checks
agreed with preservation of J and preservation of J up to scalar.
-/
theorem main :
    ∀ ℓ : ℕ, 2 ≤ ℓ →
    Nonempty (twistedSimplyConnected ℓ ≃* symplecticGroup (Fin ℓ) ℂ) ∧
    Nonempty (twistedAdjoint ℓ ≃* projectiveSymplectic ℓ) := by
  sorry

end OMA.S_mo_513441
