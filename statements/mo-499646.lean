import Mathlib

/-!
# The central limit theorem for finitely additive probabilities

Source: https://mathoverflow.net/questions/499646
Credit: @romechenko

For a finitely additive probability on the measurable sets, the moments
are defined by real integrals of the tail probabilities. The usual CLT
uses the sum divided by sqrt(n) and the Gaussian cumulative distribution.
The displayed formula in the source instead multiplies by sqrt(n) and
uses a density. Its claimed pointwise limit is excluded separately.
-/

namespace OMA.S_mo_499646

open Filter MeasureTheory
open scoped BigOperators

structure Charge (Ω : Type*) [MeasurableSpace Ω] where
  mass : Set Ω → ℝ
  empty_mass : mass ∅ = 0
  univ_mass : mass Set.univ = 1
  nonnegative : ∀ A : Set Ω, MeasurableSet A → 0 ≤ mass A
  additive : ∀ A B : Set Ω, MeasurableSet A → MeasurableSet B →
    Disjoint A B → mass (A ∪ B) = mass A + mass B

def IsIID {Ω : Type*} [MeasurableSpace Ω] (P : Charge Ω)
    (X : ℕ → Ω → ℝ) : Prop :=
  (∀ i, Measurable (X i)) ∧
  (∀ (i : ℕ) (B : Set ℝ), MeasurableSet B →
    P.mass (X i ⁻¹' B) = P.mass (X 0 ⁻¹' B)) ∧
  ∀ (I : Finset ℕ) (B : ℕ → Set ℝ), (∀ i ∈ I, MeasurableSet (B i)) →
    P.mass (⋂ i ∈ I, X i ⁻¹' B i) = ∏ i ∈ I, P.mass (X i ⁻¹' B i)

noncomputable def mean {Ω : Type*} [MeasurableSpace Ω] (P : Charge Ω)
    (Y : Ω → ℝ) : ℝ :=
  (∫ t in Set.Ioi (0 : ℝ), P.mass {ω | t < Y ω}) -
    ∫ t in Set.Ioi (0 : ℝ), P.mass {ω | Y ω < -t}

def secondTail {Ω : Type*} [MeasurableSpace Ω] (P : Charge Ω)
    (Y : Ω → ℝ) (t : ℝ) : ℝ :=
  2 * t * P.mass {ω | t < |Y ω|}

def partialSum {Ω : Type*} (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ k ∈ Finset.range n, X k ω

noncomputable def gaussianDensity (x : ℝ) : ℝ :=
  Real.exp (-(x ^ 2) / 2) / Real.sqrt (2 * Real.pi)

noncomputable def gaussianCDF (x : ℝ) : ℝ :=
  ∫ t in Set.Iic x, gaussianDensity t

theorem main :
    ∀ (Ω : Type*) [MeasurableSpace Ω] (P : Charge Ω) (X : ℕ → Ω → ℝ),
      IsIID P X →
      IntegrableOn (secondTail P (X 0)) (Set.Ioi (0 : ℝ)) volume →
      (∫ t in Set.Ioi (0 : ℝ), secondTail P (X 0) t) = 1 →
      mean P (X 0) = 0 →
        (∀ r : ℝ, Tendsto
          (fun n : ℕ => P.mass {ω | partialSum X n ω / Real.sqrt n ≤ r})
          atTop (nhds (gaussianCDF r))) ∧
        ¬ (∀ r : ℝ, Tendsto
          (fun n : ℕ => P.mass {ω | Real.sqrt n * partialSum X n ω ≤ r})
          atTop (nhds (gaussianDensity r))) := by
  sorry

end OMA.S_mo_499646
