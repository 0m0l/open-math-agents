import Mathlib

/-!
# Generalised theta series for fixed-rank sublattices

Source: https://mathoverflow.net/questions/279118
Credit: @bufoproover

Let Λ be a lattice in a finite-dimensional real Euclidean space, and fix an
integer r with 1 ≤ r ≤ rank Λ. For real τ > 0, sum exp(−τπ det(ℓ)²)
over the rank-r sublattices ℓ of Λ. Count each sublattice once, not once per
basis or orientation. The determinant det(ℓ) is the Euclidean covolume of ℓ
in its own real span, computed using Lebesgue measure in orthonormal
coordinates on that span. The sum may instead be restricted to primitive
sublattices, meaning those for which Λ/ℓ is torsion-free.

The source asks for a functional equation analogous to classical theta
inversion or a direct decay bound. The author clarifies that an exponential
bound in τ for either the full sum or the partial sum over det(ℓ) > C
suffices. The statement below formalizes that decay alternative for both
indexing conventions. The cutoff C is an arbitrary fixed positive real.
An exponential bound means an upper bound A exp(−aτ) for all real τ ≥ T,
for some positive real A, a, and T that may depend on the fixed data.
The sums are taken in the extended nonnegative reals so that such an
upper bound also asserts finiteness in the range where it applies.
-/

namespace OMA.S_mo_279118

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

noncomputable def intrinsicCovolume (L : Submodule ℤ E) : ℝ :=
  let V : Submodule ℝ E := Submodule.span ℝ (L : Set E)
  let coords := (stdOrthonormalBasis ℝ ↥V).toBasis.equivFun
  let L' := L.comap (V.subtype.restrictScalars ℤ)
  ZLattice.covolume (L'.map (coords.toLinearMap.restrictScalars ℤ))
    MeasureTheory.volume

noncomputable def thetaMass (Λ : Submodule ℤ E) (r : ℕ)
    (primitiveOnly : Bool) (includeCovolume : ℝ → Prop) (τ : ℝ) : ENNReal :=
  ∑' L : {S : Submodule ℤ ↥Λ //
      Module.finrank ℤ ↥S = r ∧
      (primitiveOnly = true → Module.IsTorsionFree ℤ (↥Λ ⧸ S)) ∧
      includeCovolume (intrinsicCovolume (S.map Λ.subtype))},
    ENNReal.ofReal (Real.exp (-τ * Real.pi * intrinsicCovolume (L.val.map Λ.subtype) ^ 2))

def HasExponentialDecay (f : ℝ → ENNReal) : Prop :=
  ∃ A a T : ℝ, 0 < A ∧ 0 < a ∧ 0 < T ∧
    ∀ τ : ℝ, T ≤ τ → f τ ≤ ENNReal.ofReal (A * Real.exp (-a * τ))

theorem main :
    ∀ (Λ : Submodule ℤ E) [DiscreteTopology ↥Λ] [IsZLattice ℝ Λ] (r : ℕ),
      1 ≤ r → r ≤ Module.finrank ℤ ↥Λ →
      ∀ primitiveOnly : Bool,
        HasExponentialDecay (thetaMass Λ r primitiveOnly (fun _ => True)) ∨
          (∀ C : ℝ, 0 < C →
            HasExponentialDecay (thetaMass Λ r primitiveOnly (fun d => C < d))) := by
  sorry

end OMA.S_mo_279118
