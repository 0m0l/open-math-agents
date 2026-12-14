import Mathlib

/-!
Source: https://mathoverflow.net/questions/293228
Credit: @kent234535

Scope: the second question, the construction of a causal fermion system from
a fractal. The input geometry is the middle-thirds Cantor set and its fair
Bernoulli measure. The example has spin dimension one and its spacetime
preserves the Cantor metric up to a constant. Both timelike and spacelike
pairs occur. The question about foliations is separate.
-/

open MeasureTheory ProbabilityTheory Set Polynomial
open scoped NNReal

namespace OMA.S_mo_293228

noncomputable section

abbrev H := EuclideanSpace ℂ (Fin 2)
abbrev Operator := H →L[ℂ] H
abbrev Mat := Matrix (Fin 2) (Fin 2) ℂ

abbrev coord := Matrix.toLinAlgEquiv (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis

def matrixOperator (A : Mat) : Operator :=
  ⟨coord A, (coord A).continuous_of_finiteDimensional⟩

def base : Mat := !![2, 0; 0, -1]
def slopeMatrix : Mat := !![0, 4; 4, 0]
def F (x : ℝ) : Operator := matrixOperator base + x • matrixOperator slopeMatrix

def poly (T : Operator) : ℂ[X] := T.toLinearMap.charpoly

/-- All spin-one admissible operators on this particle space, with zero eigenvalues allowed. -/
def Admissible (T : Operator) : Prop :=
  T.toLinearMap.IsSymmetric ∧ ∃ (p q : ℝ), 0 ≤ p ∧ q ≤ 0 ∧
    poly T = (X - C (p : ℂ)) * (X - C (q : ℂ))

/-- The regular spin-one admissible operators on the two-dimensional particle space. -/
def SpinOne (T : Operator) : Prop :=
  T.toLinearMap.IsSymmetric ∧ ∃ (p q : ℝ), 0 < p ∧ q < 0 ∧
    poly T = (X - C (p : ℂ)) * (X - C (q : ℂ))

def fairCoin : Measure Bool := bernoulliMeasure false true ⟨1 / 2, by norm_num⟩

instance : IsProbabilityMeasure fairCoin := by unfold fairCoin; infer_instance

def coinPath : Measure (ℕ → Bool) := Measure.infinitePi (fun _ : ℕ => fairCoin)

def decode (b : ℕ → Bool) : ℝ := (cantorSetHomeomorphNatToBool.symm b).val

/-- Timelike separation has real roots of different absolute value.
Spacelike separation has nonreal conjugate roots. The polynomial here is
the characteristic polynomial of the product of the actual operators. -/
theorem main :
    (∀ x, SpinOne (F x)) ∧
    (∃ c : ℝ, 0 < c ∧ ∀ x y, dist (F x) (F y) = c * dist x y) ∧
    (∃ ρ : Measure {T : Operator // Admissible T}, IsProbabilityMeasure ρ ∧
      Measure.map Subtype.val ρ = Measure.map (F ∘ decode) coinPath ∧
      (Measure.map Subtype.val ρ).support = F '' cantorSet ∧
      dimH (Measure.map Subtype.val ρ).support = dimH cantorSet) ∧
    (∃ x ∈ cantorSet, ∃ y ∈ cantorSet, x ≠ y ∧
      poly (F x * F y) = (X - C 2) * (X - C 3)) ∧
    ∃ x ∈ cantorSet, ∃ y ∈ cantorSet, x ≠ y ∧
      ∃ z : ℂ, z.im ≠ 0 ∧ poly (F x * F y) = (X - C z) * (X - C (star z)) := by
  sorry

end

end OMA.S_mo_293228
