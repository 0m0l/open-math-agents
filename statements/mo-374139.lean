import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Complex.Basic
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Common neighborhoods of convergence for an elliptic Green operator

Source: https://mathoverflow.net/questions/374139/green-operator-of-elliptic-differential-operator-and-radius-of-convergence
Credit: @samuelmichelich (Codex, gpt-6.2-sol)

The Taylor series is centered at the specified point. Convergence on a
neighborhood means absolute convergence there to the local expression for
the section, in the same analytic coordinates and bundle frame for the
input and the output. The Green operator is the inverse on the orthogonal
complement of the kernel, with orthogonality taken in the given metrics.
-/

namespace OMA.S_mo_374139

open Bundle Manifold MeasureTheory Set
open scoped ContDiff Manifold BigOperators

universe u v

noncomputable section

abbrev Coordinates (d : ℕ) := EuclideanSpace ℂ (Fin d)
abbrev RealIndex (d : ℕ) := Fin d × Fin 2

abbrev realModel (d : ℕ) := modelWithCornersSelf ℝ (Coordinates d)
abbrev complexModel (d : ℕ) := modelWithCornersSelf ℂ (Coordinates d)

def realCoordinate {d : ℕ} (z : Coordinates d) (j : RealIndex d) : ℝ :=
  if j.2 = 0 then (z j.1).re else (z j.1).im

def realBasisVector {d : ℕ} (j : RealIndex d) : Coordinates d :=
  EuclideanSpace.single j.1 (if j.2 = 0 then 1 else Complex.I)

def fromRealCoordinates {d : ℕ} (x : EuclideanSpace ℝ (RealIndex d)) : Coordinates d :=
  WithLp.toLp 2 (fun j => (x (j, 0) : ℂ) + (x (j, 1) : ℂ) * Complex.I)

variable {d r : ℕ} {X : Type u} [TopologicalSpace X] [ChartedSpace (Coordinates d) X]
  [IsManifold (realModel d) ω X]

abbrev SmoothMetric (d : ℕ) (X : Type u) [TopologicalSpace X]
    [ChartedSpace (Coordinates d) X] [IsManifold (realModel d) ω X] :=
  ContMDiffRiemannianMetric (realModel d) ∞ (Coordinates d)
    (TangentSpace (realModel d) (M := X))

def metricInChart (g : SmoothMetric d X) (p : X) (z a b : Coordinates d) : ℝ :=
  let inv := (chartAt (Coordinates d) p).symm
  let D := mfderiv (realModel d) (realModel d) inv z
  g.inner (inv z) (D a) (D b)

def kahlerForm (g : SmoothMetric d X) (p : X) (z a b : Coordinates d) : ℝ :=
  metricInChart g p z (Complex.I • a) b

/-- The metric is Hermitian in holomorphic coordinates and its associated
two-form is closed. The cyclic sum is its exterior derivative on constant
coordinate vectors. -/
def IsKahlerMetric (g : SmoothMetric d X) : Prop :=
  ∀ (p : X) (z : Coordinates d), z ∈ (chartAt (Coordinates d) p).target →
    ∀ a b c : Coordinates d,
    metricInChart g p z (Complex.I • a) (Complex.I • b) = metricInChart g p z a b ∧
    (fderiv ℝ (fun w => kahlerForm g p w b c) z) a +
      (fderiv ℝ (fun w => kahlerForm g p w c a) z) b +
      (fderiv ℝ (fun w => kahlerForm g p w a b) z) c = 0

abbrev Core (X : Type u) [TopologicalSpace X] (r : ℕ) (ι : Type v) :=
  VectorBundleCore ℂ X (Coordinates r) ι

variable {ι : Type v}

def localSection (E : Core X r ι) (i : ι) (s : ∀ x, E.Fiber x)
    (x : X) : Coordinates r :=
  (E.localTriv i ⟨x, s x⟩).2

def IsSmoothSection (E : Core X r ι) (s : ∀ x, E.Fiber x) : Prop :=
  ∀ i : ι, ContMDiffOn (realModel d) (realModel r) ∞ (localSection E i s) (E.baseSet i)

abbrev SmoothSection (E : Core X r ι) :=
  { s : ∀ x, E.Fiber x // IsSmoothSection (d := d) E s }

def IsAnalyticBundle (E : Core X r ι) : Prop :=
  ∀ i j : ι,
    ContMDiffOn (realModel d) (modelWithCornersSelf ℝ (Coordinates r →L[ℂ] Coordinates r))
      ω (E.coordChange i j) (E.baseSet i ∩ E.baseSet j)

abbrev HermitianForm (r : ℕ) := Coordinates r →L[ℂ] Coordinates r →L[ℂ] ℂ

/-- The form is stored in the preferred frame and evaluated with complex
conjugation on the coordinates in the second slot. -/
def bundleInner (E : Core X r ι) (h : X → HermitianForm r)
    (x : X) (a b : E.Fiber x) : ℂ :=
  h x a (WithLp.toLp 2 (fun j => star ((show Coordinates r from b) j)))

def IsHermitianMetric (E : Core X r ι) (h : X → HermitianForm r) : Prop :=
  (∀ (x : X) (a b : E.Fiber x), bundleInner E h x a b = star (bundleInner E h x b a)) ∧
  (∀ (x : X) (a : E.Fiber x), a ≠ 0 → 0 < (bundleInner E h x a a).re) ∧
  ∀ (i : ι) (a b : Coordinates r),
    ContMDiffOn (realModel d) (modelWithCornersSelf ℝ ℂ) ∞
      (fun x => bundleInner E h x
        (E.coordChange i (E.indexAt x) x a) (E.coordChange i (E.indexAt x) x b))
      (E.baseSet i)

def chartPiece {k : ℕ} (p : Fin k → X) (i : Fin k) : Set X :=
  (chartAt (Coordinates d) (p i)).source \
    ⋃ j ∈ {j : Fin k | j < i}, (chartAt (Coordinates d) (p j)).source

def l2Inner {k : ℕ} (p : Fin k → X) (g : SmoothMetric d X) (E : Core X r ι)
    (h : X → HermitianForm r) (s t : SmoothSection (d := d) E) : ℂ :=
  ∑ i : Fin k,
    let chart := chartAt (Coordinates d) (p i)
    ∫ z in chart '' chartPiece (d := d) p i,
      let x := chart.symm z
      let G : Matrix (RealIndex d) (RealIndex d) ℝ :=
        fun a b => metricInChart g (p i) z (realBasisVector a) (realBasisVector b)
      (Real.sqrt G.det : ℂ) * bundleInner E h x (s.val x) (t.val x)
      ∂(Measure.map (fromRealCoordinates (d := d)) volume)

abbrev DifferentialCoefficients (d r order : ℕ) :=
  (j : Fin (order + 1)) → (Fin j.val → RealIndex d) →
    Coordinates d → Coordinates r →L[ℂ] Coordinates r

def HasAnalyticEllipticExpression (E : Core X r ι)
    (L : SmoothSection (d := d) E → SmoothSection (d := d) E) : Prop :=
  ∃ order : ℕ, ∀ (p : X) (i : ι),
    let chart := chartAt (Coordinates d) p
    let U := chart '' (chart.source ∩ E.baseSet i)
    ∃ A : DifferentialCoefficients d r order,
      (∀ j a, ContDiffOn ℝ ω (A j a) U) ∧
      (∀ s z, z ∈ U →
        localSection E i (L s).val (chart.symm z) =
          ∑ j : Fin (order + 1), ∑ a : Fin j.val → RealIndex d,
            A j a z ((iteratedFDeriv ℝ j.val (localSection E i s.val ∘ chart.symm) z)
              (fun l => realBasisVector (a l)))) ∧
      (∀ z ∈ U, ∀ ξ : RealIndex d → ℝ, ξ ≠ 0 →
        Function.Bijective (fun b : Coordinates r =>
          ∑ a : Fin order → RealIndex d,
            (∏ l : Fin order, ξ (a l)) • A (Fin.last order) a z b))

def IsGreenOperator {k : ℕ} (p : Fin k → X) (g : SmoothMetric d X)
    (E : Core X r ι) (h : X → HermitianForm r)
    (L G : SmoothSection (d := d) E → SmoothSection (d := d) E) : Prop :=
  ∀ s,
    (∃ t : SmoothSection (d := d) E,
      (∀ x, (L t).val x = 0) ∧
      (∀ x, (L (G s)).val x + t.val x = s.val x)) ∧
    ∀ z : SmoothSection (d := d) E, (∀ x, (L z).val x = 0) →
      l2Inner p g E h (G s) z = 0

def taylorTerm (f : Coordinates d → Coordinates r) (center z : Coordinates d)
    (a : Σ n : ℕ, Fin n → RealIndex d) : Coordinates r :=
  ((∏ j : Fin a.1, realCoordinate (z - center) (a.2 j)) / (a.1.factorial : ℝ)) •
    (iteratedFDeriv ℝ a.1 f center (fun j => realBasisVector (a.2 j)))

def TaylorRepresentsOn (f : Coordinates d → Coordinates r) (center : Coordinates d)
    (U : Set (Coordinates d)) : Prop :=
  ∀ z ∈ U, Summable (fun a => ‖taylorTerm f center z a‖) ∧
    HasSum (fun a => taylorTerm f center z a) (f z)

theorem main :
    ∀ (d r : ℕ) (X : Type u) [TopologicalSpace X] [T2Space X] [CompactSpace X]
      [ChartedSpace (Coordinates d) X] [IsManifold (realModel d) ω X]
      [IsManifold (complexModel d) ω X]
      (g : SmoothMetric d X) (_ : IsKahlerMetric g)
      (ι : Type v) (E : Core X r ι) (_ : IsAnalyticBundle (d := d) E)
      (h : X → HermitianForm r) (_ : IsHermitianMetric (d := d) E h)
      (k : ℕ) (p : Fin k → X)
      (_ : (⋃ i : Fin k, (chartAt (Coordinates d) (p i)).source) = univ)
      (L G : SmoothSection (d := d) E → SmoothSection (d := d) E),
      HasAnalyticEllipticExpression E L →
      (∀ s t, l2Inner p g E h (L s) t = l2Inner p g E h s (L t)) →
      IsGreenOperator p g E h L G →
      ∀ x : X,
        ∃ (chart : OpenPartialHomeomorph X (Coordinates d)) (i : ι)
          (U : Set (Coordinates d)) (frame : Coordinates d → Coordinates r →L[ℂ] Coordinates r),
          x ∈ chart.source ∧ IsOpen U ∧ chart x ∈ U ∧
          U ⊆ chart '' (chart.source ∩ E.baseSet i) ∧
          ContMDiffOn (realModel d) (realModel d) ω chart chart.source ∧
          ContMDiffOn (realModel d) (realModel d) ω chart.symm chart.target ∧
          ContDiffOn ℝ ω frame U ∧ (∀ z ∈ U, Function.Bijective (frame z)) ∧
          ∀ s : SmoothSection (d := d) E,
            TaylorRepresentsOn (fun z => frame z (localSection E i s.val (chart.symm z)))
              (chart x) U →
            TaylorRepresentsOn (fun z => frame z (localSection E i (G s).val (chart.symm z)))
              (chart x) U := by
  sorry

end

end OMA.S_mo_374139
