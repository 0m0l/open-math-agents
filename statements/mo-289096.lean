import Mathlib

/-!
# The quotient in relative Lie algebra cohomology

Source: https://mathoverflow.net/questions/289096
Credit: @kent234535

We answer the explicitly listed subquestion (c), including the follow-up
about transitivity. The quotient is the vector-space quotient by the given
Lie subalgebra. The proposed single-bracket relation can fail to be transitive
even for a pair whose Lie-algebra action integrates to a smooth action of a
finite-dimensional real Lie group extending its adjoint action.
-/

open scoped Matrix.Norms.Operator Manifold

namespace OMA.S_mo_289096

noncomputable section

abbrev MatrixLie := Matrix (Fin 5) (Fin 5) ℝ

scoped instance : LieRing MatrixLie := LieRing.ofAssociativeRing
scoped instance : LieAlgebra ℝ MatrixLie := LieAlgebra.ofAssociativeAlgebra
private abbrev normedTopology (E : Type) [NormedAddCommGroup E] : TopologicalSpace E :=
  inferInstance

scoped instance (priority := 2000) : TopologicalSpace MatrixLie :=
  normedTopology MatrixLie
scoped instance (priority := 2000) (h : LieSubalgebra ℝ MatrixLie) : TopologicalSpace h :=
  normedTopology h

theorem main :
    (∀ (L : Type) [LieRing L] [LieAlgebra ℝ L] (k : LieSubalgebra ℝ L)
      (x y : L), k.toSubmodule.mkQ x = k.toSubmodule.mkQ y ↔ x - y ∈ k) ∧
    (∃ (h : LieSubalgebra ℝ MatrixLie)
      (ρ : h → MatrixLie ≃ₗ⁅ℝ⁆ MatrixLie)
      (e : AddGroupLieAlgebra 𝓘(ℝ, h) h ≃ₗ⁅ℝ⁆ h),
      FiniteDimensional ℝ h ∧
      (∀ v, e v = NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : h) v) ∧
      (∀ x, ρ 0 x = x) ∧ (∀ a b x, ρ (a + b) x = ρ a (ρ b x)) ∧
      (∀ a (b : h), ρ a (b : MatrixLie) = (b : MatrixLie)) ∧
      ContDiff ℝ ⊤ (fun p : h × MatrixLie => ρ p.1 p.2) ∧
      (∀ (x : MatrixLie) (v : AddGroupLieAlgebra 𝓘(ℝ, h) h),
        mfderiv 𝓘(ℝ, h) 𝓘(ℝ, MatrixLie) (fun a => ρ a x) 0 v =
          ⁅(e v : MatrixLie), x⁆) ∧
      ¬ IsTrans MatrixLie (fun x y : MatrixLie => ∃ a : h, ∃ z : MatrixLie,
        x - y = ⁅(a : MatrixLie), z⁆)) := by
  sorry

end

end OMA.S_mo_289096
