import Mathlib

/-!
Source: https://mathoverflow.net/questions/375124

The question asks whether one can define the curvature-dimension condition CD(K,N) for metric
measure spaces without assuming completeness, in particular for locally complete spaces.

We use the intrinsic formula of Sturm, On the Geometry of Metric Measure Spaces II,
Definition 1.3 (https://doi.org/10.1007/s11511-006-0003-7), with no completeness assumption.
The parameter K is real and the dimension parameter N is real and at least one. The condition
asks for one optimal coupling and one constant-speed Wasserstein geodesic for each pair of
absolutely continuous probabilities of finite second moment. The same witnesses must work
for all times and all dimensions D at least N. The inequality uses the nonnegative
opposite of Sturm's Rényi entropy, written with an extended nonnegative integral.

The extension is compatible with the complete-space condition: if a metric measure space
embeds isometrically with Borel image, it satisfies the intrinsic formula exactly when the
ambient space with the pushed-forward reference measure satisfies the formula. In particular
this applies to Borel embeddings into a completion. The theorem uses sigma-finite Borel
reference measures, which include locally finite Borel measures on separable metric spaces.
-/

namespace OMA.S_mo_375124

open MeasureTheory Set
open scoped ENNReal

abbrev Time := Set.Icc (0 : ℝ) 1

def P2 {X : Type*} [MetricSpace X] [MeasurableSpace X] (μ : Measure X) : Prop :=
  IsProbabilityMeasure μ ∧ ∃ x : X, MemLp (fun y => dist x y) 2 μ

def Coupling {X : Type*} [MeasurableSpace X] (π : Measure (X × X)) (μ ν : Measure X) :
    Prop :=
  π.map Prod.fst = μ ∧ π.map Prod.snd = ν

noncomputable def cost {X : Type*} [MetricSpace X] [MeasurableSpace X]
    (π : Measure (X × X)) : ℝ≥0∞ :=
  ∫⁻ z, edist z.1 z.2 ^ 2 ∂π

noncomputable def w2sq {X : Type*} [MetricSpace X] [MeasurableSpace X]
    (μ ν : Measure X) : ℝ≥0∞ :=
  ⨅ π : {π : Measure (X × X) // Coupling π μ ν}, cost π.val

noncomputable def tau (K D t r : ℝ) : ℝ≥0∞ :=
  if K * r ^ 2 = 0 then ENNReal.ofReal t
  else if (D - 1) * Real.pi ^ 2 ≤ K * r ^ 2 then ∞
  else if 0 < K * r ^ 2 then
    let u := r * Real.sqrt (K / (D - 1))
    ENNReal.ofReal (t ^ (1 / D) * (Real.sin (t * u) / Real.sin u) ^ (1 - 1 / D))
  else if D = 1 then ENNReal.ofReal t
  else
    let u := r * Real.sqrt (-K / (D - 1))
    ENNReal.ofReal (t ^ (1 / D) * (Real.sinh (t * u) / Real.sinh u) ^ (1 - 1 / D))

noncomputable def invDensity {X : Type*} [MeasurableSpace X]
    (D : ℝ) (μ m : Measure X) (x : X) : ℝ≥0∞ :=
  (μ.rnDeriv m x) ^ (-(1 / D))

noncomputable def renyi {X : Type*} [MeasurableSpace X]
    (D : ℝ) (μ m : Measure X) : ℝ≥0∞ :=
  ∫⁻ x, invDensity D μ m x ∂μ

noncomputable def distortion {X : Type*} [MetricSpace X] [MeasurableSpace X]
    (K D : ℝ) (t : Time) (μ ν m : Measure X) (π : Measure (X × X)) : ℝ≥0∞ :=
  ∫⁻ z, tau K D (1 - t.val) (dist z.1 z.2) * invDensity D μ m z.1 +
    tau K D t.val (dist z.1 z.2) * invDensity D ν m z.2 ∂π

def CD {X : Type*} [MetricSpace X] [MeasurableSpace X]
    (K N : ℝ) (m : Measure X) : Prop :=
  ∀ μ ν : Measure X, P2 μ → P2 ν → μ ≪ m → ν ≪ m →
    ∃ (π : Measure (X × X)) (γ : Time → Measure X),
      Coupling π μ ν ∧ cost π = w2sq μ ν ∧
      γ 0 = μ ∧ γ 1 = ν ∧
      (∀ t, P2 (γ t) ∧ γ t ≪ m) ∧
      (∀ s t, w2sq (γ s) (γ t) = ENNReal.ofReal (dist s.val t.val ^ 2) * w2sq μ ν) ∧
      (∀ t D, N ≤ D → distortion K D t μ ν m π ≤ renyi D (γ t) m)

theorem main :
    ∀ {X Y : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (f : X → Y) (hi : Isometry f) (hf : MeasurableEmbedding f)
    (m : Measure X) [SigmaFinite m] (K N : ℝ) (hN : 1 ≤ N),
    CD K N m ↔ CD K N (m.map f) := by
  sorry

end OMA.S_mo_375124
