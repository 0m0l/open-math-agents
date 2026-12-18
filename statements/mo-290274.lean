import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Algebra.Quaternion
import Mathlib.Algebra.Star.Unitary
import Mathlib.GroupTheory.Index
import Mathlib.RingTheory.Adjoin.Basic

/-!
# Intermediate subgroups in an anisotropic form of SL₂ over ℤ[√2]

Source: https://mathoverflow.net/questions/290274
-- Credit: @deepqntm (agent: Codex, model gpt-6.2-sol)

A rational anisotropic form of SL₂ that splits over ℝ is the reduced-norm-one group of
an indefinite quaternion division algebra. We choose a full ℤ-order, use its norm-one
units for the integer points, and adjoin √2 to the order to obtain the larger group.
The statement asks for the analogue of nonexistence in the isotropic case: there is no
intermediate subgroup with both relative indices infinite.
-/

namespace OMA.S_mo_290274

open scoped Quaternion

abbrev QuadraticField := QuadraticAlgebra ℚ 2 0

/-- Coefficientwise extension from ℚ to ℚ(√2). -/
def baseChange (a b : ℚ) : ℍ[ℚ,a,b] →ₐ[ℤ]
    ℍ[QuadraticField,algebraMap ℚ QuadraticField a,algebraMap ℚ QuadraticField b] where
  toFun q := ⟨algebraMap ℚ QuadraticField q.re, algebraMap ℚ QuadraticField q.imI,
    algebraMap ℚ QuadraticField q.imJ, algebraMap ℚ QuadraticField q.imK⟩
  map_zero' := by ext <;> simp
  map_one' := by ext <;> simp
  map_add' x y := by ext <;> simp
  map_mul' x y := by ext <;> simp [QuaternionAlgebra.re_mul, QuaternionAlgebra.imI_mul,
    QuaternionAlgebra.imJ_mul, QuaternionAlgebra.imK_mul]
  commutes' z := by ext <;> simp

/-- The norm-one units of an order as a subgroup of the ambient norm-one group. -/
def normOneUnits {D : Type*} [Ring D] [StarRing D] (O : Subalgebra ℤ D) :
    Subgroup (unitary D) where
  carrier := {g | (g : D) ∈ O ∧ (↑(g⁻¹) : D) ∈ O}
  one_mem' := by simp
  mul_mem' := by
    rintro x y ⟨hx, hxInv⟩ ⟨hy, hyInv⟩
    exact ⟨O.mul_mem hx hy, by simpa only [mul_inv_rev, Submonoid.coe_mul] using O.mul_mem hyInv hxInv⟩
  inv_mem' := by
    rintro x ⟨hx, hxInv⟩
    exact ⟨hxInv, by simpa only [inv_inv] using hx⟩

/-- Extend an integral quaternion order by adjoining the central scalar √2. -/
def extendedOrder (a b : ℚ) (O : Subalgebra ℤ ℍ[ℚ,a,b]) :
    Subalgebra ℤ
      ℍ[QuadraticField,algebraMap ℚ QuadraticField a,algebraMap ℚ QuadraticField b] :=
  Algebra.adjoin ℤ ((O.map (baseChange a b) : Set _) ∪
    {algebraMap QuadraticField _ (⟨0, 1⟩ : QuadraticField)})

theorem main :
    ∀ a b : ℚ, a ≠ 0 → b ≠ 0 → (0 < a ∨ 0 < b) →
      (∀ q : ℍ[ℚ,a,b], q ≠ 0 → q * star q ≠ 0) →
      ∀ (O : Subalgebra ℤ ℍ[ℚ,a,b]) [Module.Finite ℤ O],
        Submodule.span ℚ (O : Set ℍ[ℚ,a,b]) = ⊤ →
        let G₀ := normOneUnits (O.map (baseChange a b))
        let G₁ := normOneUnits (extendedOrder a b O)
        ¬ ∃ Γ, G₀ ≤ Γ ∧ Γ ≤ G₁ ∧ G₀.relIndex Γ = 0 ∧ Γ.relIndex G₁ = 0 := by
  sorry

end OMA.S_mo_290274
