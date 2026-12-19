import Mathlib

/-!
# Constructing a Sobolev space containing the differential k-forms of a Riemannian manifold

Source: https://mathoverflow.net/questions/130881, asked by user34072.
Credit: @evnsnclr

For a closed orientable Riemannian manifold, the second-order L² Sobolev completion
of the smooth k-forms contains those forms, and the Hodge Laplacian extends to a
bounded linear map from this completion to the order-zero L² completion.

In the question's final paragraph, closed means compact without boundary.
The opening paragraph supplies orientability. Here orientability is expressed
by the existence of a nowhere-vanishing smooth top form. The section degree k
and manifold dimension n are independent natural numbers. Smooth real forms
are used, as in the question's de Rham setting.

Deane Yang's comment gives the Sobolev completion and the map that loses two
derivatives. We use the first such pair, of orders two and zero, since the
question asks for some Sobolev space. A finite cover by interiors of compact
coordinate subsets gives an equivalent Sobolev norm by taking the local L²
norms of the component derivatives. The chart norms use coordinate Lebesgue
measure and the finite product norm. Compactness within each chart makes
these equivalent to the Riemannian norms. Smooth forms map to their
almost-everywhere classes of local derivatives in the two completions.
See https://mathoverflow.net/questions/130881#comment337191_130881.

The displayed formula Δ = d d* + d* d in the question fixes the sign.
The coordinate formula for d* is the negative metric trace of the covariant
derivative, using the Christoffel symbols of the Levi-Civita connection.
In degree zero the d d* term vanishes.

Numerical control: on a two-torus with metric
exp(2 (0.2 sin x + 0.3 cos y)) times the flat metric, the coordinate formula
for Δ was compared with the formula using d* = −⋆d⋆ on trigonometric forms of
degrees zero, one, and two. Centered differences at four points agreed within
1.2 × 10⁻⁷ in the tested components.

Not stated here: self-adjointness, Hodge decomposition, elliptic regularity,
and the de Rham isomorphism, which motivate the Sobolev-space question.
-/

namespace OMA.S_mo_130881

open scoped Manifold ContDiff ENNReal
open MeasureTheory

abbrev Model (n : ℕ) := Fin n → ℝ

abbrev Form (n k : ℕ) (M : Type*) [TopologicalSpace M] [ChartedSpace (Model n) M] :=
  (p : M) → TangentSpace (𝓘(ℝ, Model n)) p [⋀^Fin k]→L[ℝ] ℝ

abbrev Metric (n : ℕ) (M : Type*) [TopologicalSpace M] [ChartedSpace (Model n) M]
    [IsManifold (𝓘(ℝ, Model n)) ∞ M] :=
  Bundle.ContMDiffRiemannianMetric (𝓘(ℝ, Model n)) ∞ (Model n)
    (TangentSpace (𝓘(ℝ, Model n)) : M → Type)

abbrev Coefficients (n k : ℕ) := Model n → (Fin k → Fin n) → ℝ

section

variable {n k : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [IsManifold (𝓘(ℝ, Model n)) ∞ M]

noncomputable def chartVector (c : M) (x : Model n) (i : Fin n) :
    TangentSpace (𝓘(ℝ, Model n)) ((extChartAt (𝓘(ℝ, Model n)) c).symm x) :=
  tangentCoordChange (𝓘(ℝ, Model n)) c ((extChartAt (𝓘(ℝ, Model n)) c).symm x)
    ((extChartAt (𝓘(ℝ, Model n)) c).symm x) (Pi.single i 1)

noncomputable def formCoefficients (form : Form n k M) (c : M) : Coefficients n k :=
  fun x indices ↦ form ((extChartAt (𝓘(ℝ, Model n)) c).symm x)
    (fun j ↦ chartVector c x (indices j))

def smoothForms (k : ℕ) : Submodule ℝ (Form n k M) where
  carrier := {form | ∀ (c : M) (indices : Fin k → Fin n),
    ContDiffOn ℝ ∞ (fun x ↦ formCoefficients form c x indices)
      (extChartAt (𝓘(ℝ, Model n)) c).target}
  zero_mem' := by
    change ∀ (c : M) (indices : Fin k → Fin n), ContDiffOn ℝ ∞ (fun _ ↦ (0 : ℝ)) _
    exact fun _ _ ↦ contDiffOn_const
  add_mem' := by
    intro form η hform hη c indices
    exact (hform c indices).add (hη c indices)
  smul_mem' := by
    intro a form hform c indices
    exact (hform c indices).const_smul a

noncomputable def metricCoefficients (g : Metric n M) (c : M) (x : Model n) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun i j ↦ g.inner ((extChartAt (𝓘(ℝ, Model n)) c).symm x)
    (chartVector c x i) (chartVector c x j)

structure CompactChartCover (n : ℕ) (M : Type*) [TopologicalSpace M]
    [ChartedSpace (Model n) M] where
  count : ℕ
  center : Fin count → M
  region : Fin count → Set (Model n)
  isCompact_region : ∀ i, IsCompact (region i)
  region_subset_target : ∀ i, region i ⊆ (extChartAt (𝓘(ℝ, Model n)) (center i)).target
  covers : ∀ p : M, ∃ i, p ∈ (extChartAt (𝓘(ℝ, Model n)) (center i)).source ∧
    extChartAt (𝓘(ℝ, Model n)) (center i) p ∈ interior (region i)

end

noncomputable def coordinateDeriv {n : ℕ} (f : Model n → ℝ) (i : Fin n)
    (x : Model n) : ℝ :=
  fderiv ℝ f x (Pi.single i 1)

noncomputable def christoffel {n : ℕ} (g : Model n → Matrix (Fin n) (Fin n) ℝ)
    (x : Model n) (l a b : Fin n) : ℝ :=
  (1 / 2 : ℝ) * ∑ j, (g x)⁻¹ l j *
    (coordinateDeriv (fun y ↦ g y j b) a x + coordinateDeriv (fun y ↦ g y j a) b x -
      coordinateDeriv (fun y ↦ g y a b) j x)

noncomputable def exteriorDerivative {n k : ℕ} (u : Coefficients n k) :
    Coefficients n (k + 1) :=
  fun x indices ↦ ∑ j : Fin (k + 1), (-1 : ℝ) ^ j.val *
    coordinateDeriv (fun y ↦ u y (indices ∘ j.succAbove)) (indices j) x

noncomputable def codifferential {n k : ℕ}
    (g : Model n → Matrix (Fin n) (Fin n) ℝ) (u : Coefficients n (k + 1)) :
    Coefficients n k :=
  fun x indices ↦ -(∑ a, ∑ b,
    let fullIndices : Fin (k + 1) → Fin n := Fin.cons b indices
    (g x)⁻¹ a b * (coordinateDeriv (fun y ↦ u y fullIndices) a x -
      ∑ j, ∑ l, christoffel g x l a (fullIndices j) *
        u x (Function.update fullIndices j l)))

noncomputable def exteriorOfCodifferential {n : ℕ}
    (g : Model n → Matrix (Fin n) (Fin n) ℝ) :
    (k : ℕ) → Coefficients n k → Coefficients n k
  | 0, _ => fun _ _ ↦ 0
  | k + 1, u => exteriorDerivative (codifferential (k := k) g u)

noncomputable def laplaceCoefficients {n k : ℕ}
    (g : Model n → Matrix (Fin n) (Fin n) ℝ) (u : Coefficients n k) :
    Coefficients n k :=
  fun x indices ↦ exteriorOfCodifferential g k u x indices +
    codifferential g (exteriorDerivative u) x indices

section

variable {n k : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [IsManifold (𝓘(ℝ, Model n)) ∞ M]

abbrev ChartJets (C : CompactChartCover n M) (k s : ℕ) :=
  (i : Fin C.count) → (Fin k → Fin n) → (r : Fin (s + 1)) →
    (Fin r.val → Fin n) → Lp ℝ 2 (volume.restrict (C.region i))

def RepresentsJets (C : CompactChartCover n M) {s : ℕ}
    (u : Fin C.count → Coefficients n k) (v : ChartJets C k s) : Prop :=
  ∀ i indices r directions, (v i indices r directions : Model n → ℝ)
    =ᵐ[volume.restrict (C.region i)] fun x ↦
      iteratedFDeriv ℝ r.val (fun y ↦ u i y indices) x (fun j ↦ Pi.single (directions j) 1)

noncomputable def Sobolev (C : CompactChartCover n M) (k s : ℕ) :
    Submodule ℝ (ChartJets C k s) :=
  (Submodule.span ℝ {v | ∃ form : smoothForms (M := M) (n := n) k,
    RepresentsJets C (fun i ↦ formCoefficients form.val (C.center i)) v}).topologicalClosure

end

theorem main :
    ∀ (n k : ℕ) (M : Type*) [TopologicalSpace M] [T2Space M] [CompactSpace M]
      [ChartedSpace (Model n) M] [IsManifold (𝓘(ℝ, Model n)) ∞ M],
      (∃ form : smoothForms (M := M) (n := n) n, ∀ p, form.val p ≠ 0) →
      ∀ g : Metric n M, ∃ C : CompactChartCover n M,
        ∃ (ι₂ : smoothForms (M := M) (n := n) k →ₗ[ℝ] Sobolev C k 2)
          (ι₀ : smoothForms (M := M) (n := n) k →ₗ[ℝ] Sobolev C k 0)
          (Δ : Sobolev C k 2 →L[ℝ] Sobolev C k 0),
          Function.Injective ι₂ ∧ Function.Injective ι₀ ∧
          ∀ form : smoothForms (M := M) (n := n) k,
            RepresentsJets C (fun i ↦ formCoefficients form.val (C.center i)) (ι₂ form).val ∧
            RepresentsJets C (fun i ↦ formCoefficients form.val (C.center i)) (ι₀ form).val ∧
            RepresentsJets C (fun i ↦ laplaceCoefficients (metricCoefficients g (C.center i))
              (formCoefficients form.val (C.center i))) (Δ (ι₂ form)).val := by
  sorry

end OMA.S_mo_130881
