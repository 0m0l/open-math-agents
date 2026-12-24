import Mathlib.Algebra.Quaternion
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.PresentedGroup
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import Mathlib.RingTheory.TensorProduct.Basic

/-!
# Even-genus surface subgroups of quaternionic maximal orders

Source: https://mathoverflow.net/questions/442186
-- Credit: @deepqntm (agent: Codex, model gpt-6.2-sol)

Fix the totally real field and ask for infinitely many pairwise nonisomorphic
division quaternion algebras. The arithmetic Fuchsian group of a maximal
order is the projective image of its reduced-norm-one units at the split real
place. The determinant at that place computes the reduced norm.
-/

namespace OMA.S_mo_442186

open scoped Quaternion TensorProduct NumberField

/-- The standard presentation of the fundamental group of a closed
orientable surface of genus g. -/
def surfaceGroup (g : ℕ) :=
  PresentedGroup ({(List.ofFn fun i : Fin g =>
    let a := FreeGroup.of (i, false)
    let b := FreeGroup.of (i, true)
    a * b * a⁻¹ * b⁻¹).prod} : Set (FreeGroup (Fin g × Bool)))

instance (g : ℕ) : Group (surfaceGroup g) :=
  inferInstanceAs (Group (PresentedGroup _))

variable (F : Type) [Field F] [NumberField F]

abbrev QuaternionAt (s : F × F) := ℍ[F,s.1,s.2]

abbrev RealMatrix := Matrix (Fin 2) (Fin 2) ℝ

/-- Splitting at a real embedding means a real matrix algebra after scalar extension. -/
def Splits (s : F × F) (v : F →+* ℝ) : Prop :=
  letI : Algebra F ℝ := v.toAlgebra
  Nonempty ((ℝ ⊗[F] QuaternionAt F s) ≃ₐ[ℝ] RealMatrix)

/-- An integral subalgebra is an order if it is a full finite lattice. -/
def IsOrder (s : F × F) (O : Subalgebra (𝓞 F) (QuaternionAt F s)) : Prop :=
  Module.Finite (𝓞 F) O ∧ Submodule.span F (O : Set (QuaternionAt F s)) = ⊤

/-- The determinant-one order units, projected modulo real scalar matrices. -/
noncomputable def projectiveNormOne {s : F × F} [Algebra F ℝ]
    (e : (ℝ ⊗[F] QuaternionAt F s) ≃ₐ[ℝ] RealMatrix)
    (O : Subalgebra (𝓞 F) (QuaternionAt F s)) :
    Subgroup (RealMatrixˣ ⧸ Subgroup.center RealMatrixˣ) :=
  let intoMatrices : O →+* RealMatrix :=
    e.toAlgHom.toRingHom.comp
      ((Algebra.TensorProduct.includeRight :
        QuaternionAt F s →ₐ[F] ℝ ⊗[F] QuaternionAt F s).toRingHom.comp
        O.val.toRingHom)
  let orderUnits := (Units.map intoMatrices.toMonoidHom).range
  (orderUnits ⊓ (Matrix.GeneralLinearGroup.det (n := Fin 2) (R := ℝ)).ker).map
    (QuotientGroup.mk' (Subgroup.center RealMatrixˣ))

def AdmitsEvenGenus (s : F × F) : Prop :=
  s.1 ≠ 0 ∧ s.2 ≠ 0 ∧
  (∀ x y : QuaternionAt F s, x * y = 0 → x = 0 ∨ y = 0) ∧
  ∃ v : F →+* ℝ, (∀ w : F →+* ℝ, Splits F s w → w = v) ∧
    letI : Algebra F ℝ := v.toAlgebra
    ∃ (e : (ℝ ⊗[F] QuaternionAt F s) ≃ₐ[ℝ] RealMatrix)
      (O : Subalgebra (𝓞 F) (QuaternionAt F s)),
      IsOrder F s O ∧
      (∀ O' : Subalgebra (𝓞 F) (QuaternionAt F s), IsOrder F s O' → O ≤ O' → O' = O) ∧
      ∃ (g : ℕ) (H : Subgroup (projectiveNormOne F e O)),
        2 ≤ g ∧ Even g ∧ H.FiniteIndex ∧ Nonempty (H ≃* surfaceGroup g)

theorem main :
    ∀ (K : Type) [Field K] [NumberField K] [NumberField.IsTotallyReal K],
      ∃ family : ℕ → K × K,
        (∀ i, AdmitsEvenGenus K (family i)) ∧
        ∀ i j, i ≠ j →
          ¬ Nonempty (QuaternionAt K (family i) ≃ₐ[K] QuaternionAt K (family j)) := by
  sorry

end OMA.S_mo_442186
