import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.RingTheory.Finiteness.Defs
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Topology.Algebra.Nonarchimedean.AdicTopology

/-!
# MathOverflow 436946: Is the ring of power series with `p`-adic coefficients Huber?

Source: https://mathoverflow.net/questions/436946

Asked by Noam Nissan (December 20, 2022): does the formal power series ring `ℚ_p[[t]]` carry a
complete separated Huber (or `f`-adic) ring topology (following the convention of Huber and
Scholze-Weinstein that complete Huber rings for adic spaces are complete and Hausdorff) for which
the coefficient inclusion `ℚ_p →+* ℚ_p[[t]]` is continuous?
-/

namespace OMA.S_mo_436946

/-- A topological commutative ring `A` is a Huber (or `f`-adic) ring if it is a topological ring
admitting an open subring `A₀` (a ring of definition) whose subspace topology is `I`-adic for a
finitely generated ideal `I` of `A₀` (an ideal of definition). -/
def IsHuberRing (A : Type*) [CommRing A] [τ : TopologicalSpace A] : Prop :=
  IsTopologicalRing A ∧
    ∃ (A₀ : Subring A) (I : Ideal A₀),
      IsOpen (A₀ : Set A) ∧ I.FG ∧ @IsAdic A₀ _ (τ.induced A₀.subtype) I

/-- Existence question of MathOverflow 436946: is there a prime `p` for which the formal power
series ring `ℚ_p[[X]]` admits a complete separated Huber (or `f`-adic) ring uniformity making the
coefficient inclusion `PowerSeries.C : ℚ_p →+* ℚ_p[[X]]` continuous? -/
theorem main :
    ∃ (p : ℕ) (_ : Fact p.Prime) (u : UniformSpace (PowerSeries ℚ_[p])),
      @IsUniformAddGroup (PowerSeries ℚ_[p]) u _ ∧
      @CompleteSpace (PowerSeries ℚ_[p]) u ∧
      @T2Space (PowerSeries ℚ_[p]) u.toTopologicalSpace ∧
      @IsHuberRing (PowerSeries ℚ_[p]) _ u.toTopologicalSpace ∧
      @Continuous ℚ_[p] (PowerSeries ℚ_[p]) inferInstance u.toTopologicalSpace
        (PowerSeries.C : ℚ_[p] →+* PowerSeries ℚ_[p]) := by
  sorry

end OMA.S_mo_436946
