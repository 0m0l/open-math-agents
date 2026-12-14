import Mathlib

/-!
# Livshyts's symmetric Ehrhard inequality

Sources: https://arxiv.org/abs/2103.11433 and https://doi.org/10.1090/tran/9177

Conjecture 1 gives an explicit transform F of Gaussian mass. We state its
Minkowski concavity inequality at strictly interior masses, where F is
finite, and take the arbitrary integration reference point to be 1/2.
-/

namespace OMA.S_arxiv_2103_11433

open MeasureTheory Set

abbrev Space (n : ℕ) := Fin n → ℝ

noncomputable def gaussianMass {n : ℕ} (K : Set (Space n)) : ℝ :=
  (Real.sqrt (2 * Real.pi))⁻¹ ^ n *
    ∫ x in K, Real.exp (-(∑ i, (x i) ^ 2) / 2)

/-- The function g_j from the paper, on nonnegative radii. -/
noncomputable def radialDensity (j : ℕ) (r : ℝ) : ℝ :=
  r ^ j * Real.exp (-(r ^ 2) / 2)

noncomputable def radialIntegral (j : ℕ) (r : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..r, radialDensity j s

noncomputable def normalization (j : ℕ) : ℝ :=
  ∫ s in Ioi (0 : ℝ), radialDensity j s

/-- Invert the cumulative radial mass on nonnegative radii. -/
noncomputable def radius (j : ℕ) (a : ℝ) : ℝ :=
  sInf {r : ℝ | 0 ≤ r ∧ normalization j * a ≤ radialIntegral j r}

/-- The pointwise minimum in the exponent of the transform, over cylinder
dimensions k=j+1 for j=0,…,n-1. -/
noncomputable def profile (n : ℕ) (a : ℝ) : ℝ :=
  sInf (Set.range fun j : Fin n =>
    let r := radius j.val a
    normalization j.val * (r ^ 2 - (j.val : ℝ)) / radialDensity (j.val + 1) r)

noncomputable def transform (n : ℕ) (a : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..a, Real.exp (∫ s in (1 / 2 : ℝ)..t, profile n s)

def symmetricConvex {n : ℕ} (K : Set (Space n)) : Prop :=
  Convex ℝ K ∧ IsClosed K ∧ ∀ x ∈ K, -x ∈ K

def mix {n : ℕ} (t : ℝ) (K L : Set (Space n)) : Set (Space n) :=
  {z | ∃ x ∈ K, ∃ y ∈ L, t • x + (1 - t) • y = z}

theorem main : ∀ n : ℕ, 0 < n → ∀ (K L : Set (Space n)) (t : ℝ),
    symmetricConvex K → symmetricConvex L → t ∈ Icc (0 : ℝ) 1 →
    gaussianMass K ∈ Ioo (0 : ℝ) 1 → gaussianMass L ∈ Ioo (0 : ℝ) 1 →
    gaussianMass (mix t K L) ∈ Ioo (0 : ℝ) 1 →
    t * transform n (gaussianMass K) + (1 - t) * transform n (gaussianMass L) ≤
      transform n (gaussianMass (mix t K L)) := by
  sorry

end OMA.S_arxiv_2103_11433
