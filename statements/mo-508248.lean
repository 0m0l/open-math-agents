import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# A one-variable formula for qubit Connes–Størmer relative entropy

Source: https://mathoverflow.net/questions/508248

For two maximal abelian subalgebras of M₂, represent their axes as
(0,0,1) and (s,0,c), where c,s are nonnegative and c²+s²=1.
A positive partition of the identity is represented by Bloch
coefficients (m,x,y,z) with nonnegative m and x²+y²+z² ≤ m².
The trace-normalized expectations have eigenvalues m±z and m±(c z+s x).
The theorem reduces the resulting partition supremum to one compact
interval and gives a maximizing two-outcome orthogonal partition.
-/

open scoped BigOperators ComplexOrder

namespace OMA.S_mo_508248

structure Effect where
  mass : ℝ
  x : ℝ
  y : ℝ
  z : ℝ

def Positive (e : Effect) : Prop :=
  0 ≤ e.mass ∧ e.x ^ 2 + e.y ^ 2 + e.z ^ 2 ≤ e.mass ^ 2

def IsPartition {ι : Type*} [Fintype ι] (a : ι → Effect) : Prop :=
  (∀ i, Positive (a i)) ∧ (∑ i, (a i).mass) = 1 ∧
    (∑ i, (a i).x) = 0 ∧ (∑ i, (a i).y) = 0 ∧ (∑ i, (a i).z) = 0

noncomputable def pairEntropy (m r : ℝ) : ℝ :=
  (Real.negMulLog (m + r) + Real.negMulLog (m - r)) / 2

noncomputable def biasEntropy (b : ℝ) : ℝ := Real.binEntropy ((1 + b) / 2)

noncomputable def score (c s : ℝ) (e : Effect) : ℝ :=
  pairEntropy e.mass (c * e.z + s * e.x) - pairEntropy e.mass e.z

noncomputable def candidate (c s z : ℝ) : ℝ :=
  biasEntropy (c * z - s * Real.sqrt (1 - z ^ 2)) - biasEntropy z

noncomputable def antipodal (z : ℝ) (i : Fin 2) : Effect :=
  if i = 0 then ⟨1 / 2, -Real.sqrt (1 - z ^ 2) / 2, 0, z / 2⟩
  else ⟨1 / 2, Real.sqrt (1 - z ^ 2) / 2, 0, -z / 2⟩

abbrev QubitMatrix := Matrix (Fin 2) (Fin 2) ℂ

noncomputable def blochMatrix (e : Effect) : QubitMatrix := fun i j ↦
  if i = j then Complex.mk (e.mass + if i = 0 then e.z else -e.z) 0
  else Complex.mk e.x (if i = 0 then -e.y else e.y)

def IsMatrixPartition {ι : Type*} [Fintype ι] (a : ι → QubitMatrix) : Prop :=
  (∀ i, (a i).PosSemidef) ∧ ∑ i, a i = 1

noncomputable def axisProjector (c s : ℝ) (positive : Bool) : QubitMatrix :=
  blochMatrix ⟨1 / 2, (if positive then s else -s) / 2, 0, (if positive then c else -c) / 2⟩

/-- Entropy of the two pinching eigenvalues, with normalized matrix trace. -/
noncomputable def matrixPinchingEntropy (c s : ℝ) (a : QubitMatrix) : ℝ :=
  (Real.negMulLog (Matrix.trace (axisProjector c s true * a)).re +
    Real.negMulLog (Matrix.trace (axisProjector c s false * a)).re) / 2

noncomputable def matrixScore (c s : ℝ) (a : QubitMatrix) : ℝ :=
  matrixPinchingEntropy c s a - matrixPinchingEntropy 1 0 a

theorem main :
    (∀ c s : ℝ, 0 ≤ c → 0 ≤ s → c ^ 2 + s ^ 2 = 1 →
      (axisProjector c s true + axisProjector c s false = 1 ∧
        ∀ p : Bool, (axisProjector c s p).PosSemidef ∧
          axisProjector c s p * axisProjector c s p = axisProjector c s p ∧
          (axisProjector c s p).trace = 1) ∧
      ∃ z ∈ Set.Icc s 1,
        IsMaxOn (candidate c s) (Set.Icc s 1) z ∧
        (∀ (ι : Type) [Fintype ι] (a : ι → QubitMatrix), IsMatrixPartition a →
          (∑ i, matrixScore c s (a i)) ≤ candidate c s z) ∧
        IsMatrixPartition (fun i ↦ blochMatrix (antipodal z i)) ∧
        (∀ i, blochMatrix (antipodal z i) * blochMatrix (antipodal z i) = blochMatrix (antipodal z i) ∧
          (blochMatrix (antipodal z i)).trace = 1) ∧
        (∑ i, matrixScore c s (blochMatrix (antipodal z i))) = candidate c s z) ∧
    Real.binEntropy (4 / 5) <
      ∑ i, matrixScore (3 / 5) (4 / 5) (blochMatrix (antipodal (24 / 25) i)) := by
  sorry

end OMA.S_mo_508248
