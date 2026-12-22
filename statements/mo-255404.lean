import Mathlib.MeasureTheory.Constructions.Cylinders
import Mathlib.MeasureTheory.Measure.Real

/-!
# Uniqueness for a one-dimensional lattice spin system by transfer matrices

Source: https://mathoverflow.net/questions/255404
Credit: @kent234535

This supplies a uniqueness result without Dobrushin's method. The model
is the nearest-neighbor zero-field Ising chain on the two-sided integer
lattice. The parameter is the hyperbolic tangent of the finite signed
coupling (and hence is strictly between -1 and 1). The same formula
handles ferromagnetic and antiferromagnetic interactions.

`transfer t n u v` is the n-step entry of the normalized 2 by 2 transfer
matrix. After summing the spins left and right of a prescribed block
inside a larger finite interval, its conditional cylinder probability
has the two endpoint factors and the normalization in `blockWeight`.
The DLR equation averages these four conditional probabilities with the
joint law of the two exterior spins as weights. In particular every DLR
law satisfies `BoundaryBounds`, the two bounds for every interval and
every outer radius used in this statement. The result gives the exact
block probabilities and uniqueness even under just those bounds.
-/

namespace OMA.S_mo_255404

open MeasureTheory Set

abbrev Configuration := ℤ → Bool

noncomputable def sites (a : ℤ) (n : ℕ) : Finset ℤ := Finset.Icc a (a + n)

def block (a : ℤ) (n : ℕ) (s : Configuration) : Set Configuration :=
  cylinder (sites a n) {(sites a n).restrict s}

def sign (s : Bool) : ℝ := if s then 1 else -1

noncomputable def transfer (t : ℝ) (n : ℕ) (u v : Bool) : ℝ := (1 + sign u * sign v * t ^ n) / 2

noncomputable def blockProduct (t : ℝ) (a : ℤ) (n : ℕ) (s : Configuration) : ℝ :=
  ∏ k ∈ Finset.range n, transfer t 1 (s (a + k)) (s (a + k + 1))

noncomputable def blockWeight (t : ℝ) (a : ℤ) (n : ℕ) (s : Configuration) (r : ℕ) (u v : Bool) : ℝ :=
  transfer t (r + 1) u (s a) * blockProduct t a n s *
    transfer t (r + 1) (s (a + n)) v / transfer t (2 * r + n + 2) u v

def BoundaryBounds (t : ℝ) (μ : Measure Configuration) : Prop :=
  ∀ (a : ℤ) (n : ℕ) (s : Configuration) (r : ℕ) (l h : ℝ),
    (∀ u v, l ≤ blockWeight t a n s r u v) →
    (∀ u v, blockWeight t a n s r u v ≤ h) →
    l ≤ μ.real (block a n s) ∧ μ.real (block a n s) ≤ h

theorem main :
    (∀ (t : ℝ) (m n : ℕ) (u v : Bool),
      (∑ w : Bool, transfer t m u w * transfer t n w v) = transfer t (m + n) u v) ∧
    ∀ (t : ℝ), |t| < 1 →
      (∀ (μ : Measure Configuration), BoundaryBounds t μ →
        ∀ a n s, μ.real (block a n s) = blockProduct t a n s / 2) ∧
      (∀ (μ ν : Measure Configuration) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν],
        BoundaryBounds t μ → BoundaryBounds t ν → μ = ν) := by
  sorry

end OMA.S_mo_255404
