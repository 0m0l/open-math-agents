import Mathlib.Algebra.Star.Subalgebra
import Mathlib.Analysis.InnerProductSpace.Adjoint

namespace OMA.S_mo_328517

/-- A unital `*-subalgebra` `M` of bounded linear operators on a complex Hilbert space `H`
is a von Neumann algebra if it coincides with its double commutant `M''`. -/
def IsVonNeumannAlgebra {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (M : StarSubalgebra ℂ (H →L[ℂ] H)) : Prop :=
  ∀ T : H →L[ℂ] H,
    (∀ S : H →L[ℂ] H, (∀ A ∈ M, A * S = S * A) → T * S = S * T) → T ∈ M

/-- A subalgebra `U` of `M` is dense in `M` in the strong operator topology (SOT). -/
def IsSOTDenseIn {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (U M : StarSubalgebra ℂ (H →L[ℂ] H)) : Prop :=
  ∀ A ∈ M, ∀ (s : Finset H) (ε : ℝ), 0 < ε →
    ∃ B ∈ U, ∀ x ∈ s, ‖(B - A) x‖ < ε

/-- A `*-subalgebra` `U` has a separating vector if there exists `v ∈ H` such that
`B v = 0` implies `B = 0` for all `B ∈ U`. -/
def HasSeparatingVector {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (U : StarSubalgebra ℂ (H →L[ℂ] H)) : Prop :=
  ∃ v : H, ∀ B ∈ U, B v = 0 → B = 0

/--
MathOverflow 328517: Separating vector on dense subalgebra.
Suppose `M` is a von Neumann algebra on a complex Hilbert space `H`, and `U` is a
strong-operator-topology (SOT) dense self-adjoint subalgebra of `M`.
If `U` has a separating vector, does `M` necessarily have a separating vector?
-/
theorem main :
    ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (M U : StarSubalgebra ℂ (H →L[ℂ] H)),
      IsVonNeumannAlgebra M →
      U ≤ M →
      IsSOTDenseIn U M →
      HasSeparatingVector U →
      HasSeparatingVector M := by
  sorry

end OMA.S_mo_328517
