import Mathlib

/-!
# $1$-parameter family of metrics preserving the normal direction

Source: https://mathoverflow.net/questions/446373 (Eduardo Longa, 8 May 2023)
Credit: @sobrien032

> My question is: given $h \in S^2_0(M) \cap E$, does there exist a smooth $1$-parameter family of metrics $g_t$ such that
>
> 1. $g_0 = g$;
>
> 2. $g_t$ has constant volume;
>
> 3. $\frac{\mathrm{d}}{\mathrm{d}t} \big\vert_{t=0} g_t = h$; and
>
> 4. if $h_t := \frac{\mathrm{d}}{\mathrm{d}t} g_t$ and $N_t$ is the outward unit normal to $\partial M$ with respect to the metric $g_t$, then $h_t(N_t, v) = 0$ for all $v$ tangent to $\partial M$ and for all $t$
>
> ?

`main` states the affirmative answer with all four conditions.

Conventions:
* `M` is a compact Hausdorff smooth manifold modelled on the real Euclidean half-space of dimension
  `n ≥ 2`. `NeZero n` supplies the nonzero dimension needed by the half-space model. Smooth means
  `C^∞`. Metrics use Mathlib's `ContMDiffRiemannianMetric` on the tangent bundle. The tensor `h` is a
  smooth section of the bundle of continuous bilinear forms with fiberwise symmetry.
* `gram a x` uses the tangent frame of the preferred chart at `a`, evaluated at `x`. The reference
  measure `μ` is the Riemannian volume of `g`, specified on each chart by its Lebesgue density
  `sqrt(det g)`. It is finite by compactness. `traceTensor` is the trace of `g⁻¹h`. The total volume
  of a metric `G` is computed using its density `sqrt(det G / det g)` relative to `μ`.
* At a boundary point `x`, Mathlib's tangent space is in the preferred chart at `x`. The half-space
  has inward coordinate `0`, so boundary tangent vectors have that coordinate zero. The outward
  unit normal is specified by a negative first coordinate, metric squared length `1`, and metric
  orthogonality to the boundary tangent hyperplane. This specifies a unique vector for each metric.
* The family is jointly smooth in space and time on an open neighbourhood `u` of `0`, as in the
  question's local construction. The metric and boundary conditions are required at every time in
  `u`. Derivatives in time evaluate the bilinear tensor at fixed `x` and fixed tangent vectors. In
  condition 4 the normal is selected using the metric at time `t`, then held fixed when taking the
  derivative at `t`. The boundary conditions are vacuous when the boundary is empty.
* The preliminary three-condition result and its proposed normalization are motivation. The
  declaration states the subsequent question.
-/

open Set MeasureTheory
open Bundle (TotalSpace)
open scoped Manifold ContDiff ENNReal

namespace OMA.S_mo_446373

abbrev Coord (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev I (n : ℕ) [NeZero n] := 𝓡∂ n

section
variable {n : ℕ} [NeZero n] {M : Type*}
  [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (I n) ∞ M]

abbrev TangentForm (x : M) := TangentSpace (I n) x →L[ℝ] TangentSpace (I n) x →L[ℝ] ℝ
abbrev Tensor (M : Type*) [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace n) M]
    [IsManifold (I n) ∞ M] := ∀ x : M, TangentForm (n := n) x
abbrev Form (n : ℕ) := Coord n →L[ℝ] Coord n →L[ℝ] ℝ
abbrev Metric (M : Type*) [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace n) M]
    [IsManifold (I n) ∞ M] :=
  Bundle.ContMDiffRiemannianMetric (I n) ∞ (Coord n) (TangentSpace (I n) : M → Type _)

noncomputable abbrev chartFrame (a x : M) : Coord n →L[ℝ] TangentSpace (I n) x :=
  (trivializationAt (Coord n) (TangentSpace (I n) : M → Type _) a).symmL ℝ x

noncomputable def gram (a x : M) (b : TangentForm (n := n) x) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => b (chartFrame a x (EuclideanSpace.single i 1))
    (chartFrame a x (EuclideanSpace.single j 1))

def SmoothTensor (b : Tensor (n := n) M) : Prop :=
  ContMDiff (I n) ((I n).prod 𝓘(ℝ, Form n)) ∞
    (fun x => TotalSpace.mk' (Form n) x (b x))

def SymmetricTensor (b : Tensor (n := n) M) : Prop := ∀ x v w, b x v w = b x w v

def SmoothFamily (u : Set ℝ) (b : ℝ → Tensor (n := n) M) : Prop :=
  ContMDiffOn (𝓘(ℝ, ℝ).prod (I n)) ((I n).prod 𝓘(ℝ, Form n)) ∞
    (fun p : ℝ × M => TotalSpace.mk' (Form n) p.2 (b p.1 p.2)) (u ×ˢ univ)

noncomputable def traceTensor (g : Metric (n := n) M) (b : Tensor (n := n) M) (x : M) : ℝ :=
  ((gram x x (g.inner x))⁻¹ * gram x x (b x)).trace

noncomputable def density (g : Metric (n := n) M) (b : Tensor (n := n) M) (x : M) : ℝ :=
  Real.sqrt ((gram x x (b x)).det / (gram x x (g.inner x)).det)

noncomputable def relativeVolume [MeasurableSpace M] (μ : Measure M)
    (g : Metric (n := n) M) (b : Tensor (n := n) M) : ℝ := ∫ x, density g b x ∂μ

def IsVolumeMeasure [MeasurableSpace M] (g : Metric (n := n) M) (μ : Measure M) : Prop :=
  ∀ a : M, Measure.map (extChartAt (I n) a) (μ.restrict (extChartAt (I n) a).source) =
    (volume.restrict (extChartAt (I n) a).target).withDensity fun y =>
      let x := (extChartAt (I n) a).symm y
      ENNReal.ofReal (Real.sqrt (gram a x (g.inner x)).det)

def OutwardUnitNormal {x : M} (g : TangentForm (n := n) x) (w : TangentSpace (I n) x) : Prop :=
  (show Coord n from w) 0 < 0 ∧ g w w = 1 ∧
    ∀ v : TangentSpace (I n) x, (show Coord n from v) 0 = 0 → g w v = 0

end

/-- The requested smooth, volume-preserving metric variation with no mixed boundary velocity. -/
theorem main :
    ∀ (n : ℕ), 2 ≤ n → ∀ [NeZero n] (M : Type*) [TopologicalSpace M]
      [T2Space M] [CompactSpace M] [ChartedSpace (EuclideanHalfSpace n) M]
      [IsManifold (I n) ∞ M] [MeasurableSpace M] [BorelSpace M]
      (g : Metric (n := n) M) (μ : Measure M) [IsFiniteMeasure μ],
      IsVolumeMeasure g μ →
      ∀ h : Tensor (n := n) M, SmoothTensor h → SymmetricTensor h →
      (∫ x, traceTensor g h x ∂μ) = 0 →
      (∀ x : M, (I n).IsBoundaryPoint x →
        ∀ w v : TangentSpace (I n) x, OutwardUnitNormal (g.inner x) w →
          (show Coord n from v) 0 = 0 → h x w v = 0) →
      ∃ (u : Set ℝ) (G : ℝ → Tensor (n := n) M),
        IsOpen u ∧ 0 ∈ u ∧ SmoothFamily u G ∧ G 0 = g.inner ∧
        (∀ t ∈ u, ∃ gt : Metric (n := n) M, gt.inner = G t) ∧
        (∀ t ∈ u, relativeVolume μ g (G t) = relativeVolume μ g g.inner) ∧
        (∀ (x : M) (v w : TangentSpace (I n) x), HasDerivAt (fun t => G t x v w) (h x v w) 0) ∧
        ∀ t ∈ u, ∀ x : M, (I n).IsBoundaryPoint x →
          ∀ w v : TangentSpace (I n) x, OutwardUnitNormal (G t x) w →
            (show Coord n from v) 0 = 0 → HasDerivAt (fun s => G s x w v) 0 t := by
  sorry

end OMA.S_mo_446373
