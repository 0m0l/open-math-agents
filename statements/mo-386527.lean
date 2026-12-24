import Mathlib

open MeasureTheory Set Filter Topology
open scoped InnerProductSpace

namespace OMA.S_mo_386527

namespace IntervalHeat

noncomputable abbrev H (a b : ℝ) := Lp ℂ 2 (volume.restrict (Icc a b))

/-- Spectral definition of the positive-time Dirichlet heat operator on [a,b].
J k x evaluates the k-th spatial derivative of the smooth heat output at x.
The eigenfunction equation is imposed on the heated basis vectors, which
are the original eigenvectors multiplied by the nonzero heat factors. -/
structure Heat (a b α t : ℝ) where
  op : H a b →L[ℂ] H a b
  basis : HilbertBasis ℕ ℂ (H a b)
  ev : ℕ → ℝ
  diagonal : ∀ n u, ⟪basis n, op u⟫_ℂ =
    (Real.exp (t * ev n) : ℂ) * ⟪basis n, u⟫_ℂ
  J : ℕ → ℝ → H a b →L[ℂ] ℂ
  repr : ∀ u, (fun x => J 0 x u) =ᵐ[volume.restrict (Icc a b)] (op u : ℝ → ℂ)
  diff : ∀ k u x, x ∈ Icc a b →
    HasDerivWithinAt (fun z => J k z u) (J (k+1) x u) (Icc a b) x
  left : ∀ n, J 0 a (basis n) = 0
  right : ∀ n, J 0 b (basis n) = 0
  ode : ∀ n x, x ∈ Icc a b → J 2 x (basis n) =
    ((ev n - α * Real.cos x : ℝ) : ℂ) * J 0 x (basis n)

/-- Write B = exp(2Δ), so that S₂ is its inverse on its range.
For input h = (I+Z)u, the auxiliary vector v is exactly S₂(Tu).
This asks for the actual resolvent on all of L². -/
def IsCayley (a b α : ℝ) (Q : H a b →L[ℂ] H a b) : Prop :=
  ∃ (T : Heat a b α 1) (B : Heat a b 0 2),
    ∀ h, ∃ u v, T.op u = B.op v ∧ h = u + T.op v ∧ Q h = T.op v - u

def NormLimit : Prop :=
  ∀ a b : ℝ, a < b → ∃ Q : ℝ → H a b →L[ℂ] H a b,
    (∀ᶠ α in 𝓝[>] (0 : ℝ), IsCayley a b α (Q α)) ∧
    Tendsto Q (𝓝[>] 0) (𝓝 0)

def StrongLimit : Prop :=
  ∀ a b : ℝ, a < b → ∃ Q : ℝ → H a b →L[ℂ] H a b,
    (∀ᶠ α in 𝓝[>] (0 : ℝ), IsCayley a b α (Q α)) ∧
    ∀ u, Tendsto (fun α => Q α u) (𝓝[>] 0) (𝓝 0)

end IntervalHeat

theorem main : (¬ IntervalHeat.NormLimit) ∧ (¬ IntervalHeat.StrongLimit) := by sorry

end OMA.S_mo_386527
