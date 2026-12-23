import Mathlib

/-!
# Ricci flat metrics on holomorphic vector bundles over Riemann surfaces

Source: https://mathoverflow.net/questions/74792
Credit: @TeranUpchurch

The source (Christopher Beem, MathOverflow 74792; the page has no answers
and no comments) asks: for a complex rank-two bundle over a compact
Riemann surface of genus g > 1, with first Chern class -K for K the
canonical class, and with a unitary connection, what are the necessary
and sufficient conditions on the connection for a Ricci-flat metric near
the zero section to exist inducing the connection on the normal bundle?

Reading choices and limitations, stated openly:

* Question shape. The source names no condition and gives no answer, so
  no named necessary-and-sufficient condition can be quoted. This file
  formalizes the precise existence assertion asked about: for every
  genus g > 1 compact Riemann surface, every such bundle, and every
  unitary connection on it, a Ricci-flat metric near the zero section
  inducing the connection is asserted to exist. A characterization of
  the connections by named equations is not singled out, because the
  source states none; that is the main limitation of this reading.
* Metric means Kahler metric, the Calabi-Yau reading of the source
  context (local geometry of holomorphic curves in Calabi-Yau
  threefolds). Ricci-flat is the vanishing of
  -d dbar log det of the metric in holomorphic coordinates, the
  standard local Ricci form formula for a Kahler metric, together with
  the Kahler symmetry equations. The total space chart coordinates are
  (z, w1, w2) in C^3 over a surface chart.
* First Chern class -K is encoded in transition functions:
  det of the bundle transitions is identified, after multiplication by
  nowhere-zero holomorphic comparison functions on the charts, with
  the derivatives of the chart transition maps. With the frame
  conventions written in the definitions, this is the statement that
  the determinant line bundle is isomorphic to the inverse canonical
  bundle, i.e. c1 = -K as stated in the source. No sign correction is
  imported from elsewhere; the source is taken as written.
* Genus: g is the genus parameter in the source notation Sigma_g,
  with 1 < g. The atlas below is data for a compact connected
  Hausdorff Riemann surface; genus is carried as that parameter and is
  not redefined from homology in Lean. This is a limitation.
* A neighbourhood of the zero section is given chart by chart by a
  positive radius in the fibre coordinate, a tube around w = 0 over
  each chart. Inducing the connection on the normal bundle means:
  at w = 0, the vertical-vertical block of the Chern connection of
  the Kahler metric in the base direction equals the given connection
  form, and its antiholomorphic base component is zero, as it must be
  for a Chern connection in a holomorphic frame. In particular a
  connection induced this way is holomorphic-compatible; that is a
  conclusion of the inducing clause, not an extra hypothesis.
* The unitary connection is given by local forms in the holomorphic
  bundle frames, with the gauge law on overlaps, and a fibrewise
  Hermitian metric with which it is compatible. It is not assumed
  Chern a priori.

Definitions are in holomorphic charts throughout, following the style
of statements/mo-374847.lean and statements/mo-277085.lean.
-/

open scoped Topology

namespace OMA.S_mo_74792

/-- Wirtinger derivative in direction a for a function on C^3 coordinates,
defined from the real Frechet derivative: d/dz_a = (partial_x - i partial_y)/2
in the a-th complex coordinate. -/
noncomputable def wirt3 (f : (Fin 3 → ℂ) → ℂ) (a : Fin 3) (u : Fin 3 → ℂ) : ℂ :=
  (fderiv ℝ f u (Pi.single a (1 : ℂ)) -
    Complex.I * fderiv ℝ f u (Pi.single a Complex.I)) / 2

/-- Conjugate Wirtinger derivative in direction a on C^3 coordinates:
d/dzbar_a = (partial_x + i partial_y)/2 in the a-th complex coordinate. -/
noncomputable def wirt3Bar (f : (Fin 3 → ℂ) → ℂ) (a : Fin 3) (u : Fin 3 → ℂ) : ℂ :=
  (fderiv ℝ f u (Pi.single a (1 : ℂ)) +
    Complex.I * fderiv ℝ f u (Pi.single a Complex.I)) / 2

/-- Wirtinger derivative d/dz for a function of one complex variable,
defined from the real Frechet derivative. -/
noncomputable def wirt1 (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  (fderiv ℝ f z (1 : ℂ) - Complex.I * fderiv ℝ f z Complex.I) / 2

/-- Conjugate Wirtinger derivative d/dzbar for a function of one complex
variable, defined from the real Frechet derivative. -/
noncomputable def wirt1Bar (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  (fderiv ℝ f z (1 : ℂ) + Complex.I * fderiv ℝ f z Complex.I) / 2

/-- The Hermitian pairing from a matrix: sum over a, b of conj(v a) * h a b * w b. -/
noncomputable def innerMat {m : Type*} [Fintype m] (h : Matrix m m ℂ)
    (v w : m → ℂ) : ℂ :=
  ∑ a, ∑ b, star (v a) * (h a b * w b)

/-- Positive definite Hermitian in the sense used here: Hermitian entries
and positive real quadratic form on nonzero vectors. -/
def PosHermitian {m : Type*} [Fintype m] (h : Matrix m m ℂ) : Prop :=
  (∀ a b, star (h b a) = h a b) ∧
    ∀ v : m → ℂ, v ≠ 0 → 0 < (innerMat h v v).re

/-- A holomorphic atlas for a compact Riemann surface of genus g, given by
charts to C with holomorphic transitions. Compactness, connectedness and
the Hausdorff property are ambient instances in the main statement; g is
the genus parameter carried in the notation of the source. -/
structure SurfaceAtlas (g : ℕ) (S ι : Type*) [TopologicalSpace S] where
  chart : ι → OpenPartialHomeomorph S ℂ
  covers : ∀ p : S, ∃ i, p ∈ (chart i).source
  transitionAnalytic : ∀ i j,
    AnalyticOnNhd ℂ (fun z => chart i ((chart j).symm z))
      ((chart j).target ∩ (chart j).symm ⁻¹' (chart i).source)

/-- Derivative of the chart transition from chart j coordinates to chart i
coordinates, at a j-coordinate. This is the transition function of the
inverse canonical bundle with the frame conventions used below. -/
noncomputable def chartTransDeriv {g : ℕ} {S ι : Type*} [TopologicalSpace S]
    (A : SurfaceAtlas g S ι) (i j : ι) (z : ℂ) : ℂ :=
  deriv (fun w => A.chart i ((A.chart j).symm w)) z

/-- A rank-two holomorphic bundle over the surface, presented by
holomorphic C-linear transition maps between frames over the charts.
The argument of transition i j is a coordinate in chart j; it sends
fibre components in frame j to fibre components in frame i. -/
structure HolomorphicRankTwoBundle {g : ℕ} {S ι : Type*} [TopologicalSpace S]
    (A : SurfaceAtlas g S ι) where
  transition : ∀ i j, ℂ → (Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ)
  analytic : ∀ i j,
    AnalyticOnNhd ℂ (transition i j)
      ((A.chart j).target ∩ (A.chart j).symm ⁻¹' (A.chart i).source)
  transitionSelf : ∀ i p, p ∈ (A.chart i).source → ∀ v,
    transition i i (A.chart i p) v = v
  transitionComp : ∀ i j k p, p ∈ (A.chart i).source → p ∈ (A.chart j).source →
    p ∈ (A.chart k).source → ∀ v,
      transition i j (A.chart j p) (transition j k (A.chart k p) v) =
        transition i k (A.chart k p) v

/-- Matrix of a bundle transition in the standard basis of C^2. -/
noncomputable def transitionMatrix {g : ℕ} {S ι : Type*} [TopologicalSpace S]
    {A : SurfaceAtlas g S ι} (E : HolomorphicRankTwoBundle A) (i j : ι) (z : ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun a b => E.transition i j z (Pi.single b (1 : ℂ)) a

/-- Determinant of a bundle transition, the transition function of det E. -/
noncomputable def bundleDet {g : ℕ} {S ι : Type*} [TopologicalSpace S]
    {A : SurfaceAtlas g S ι} (E : HolomorphicRankTwoBundle A) (i j : ι) (z : ℂ) :
    ℂ :=
  (transitionMatrix E i j z).det

/-- First Chern class equals -K: the determinant transitions agree, after
comparison by nowhere-zero holomorphic functions on charts, with the
derivatives of the chart transitions. Frame conventions: a section of
the inverse canonical bundle has components transforming by the chart
transition derivative, and an isomorphism of line bundles is recorded
by the comparison functions lam. -/
def FirstChernEqNegCanonical {g : ℕ} {S ι : Type*} [TopologicalSpace S]
    {A : SurfaceAtlas g S ι} (E : HolomorphicRankTwoBundle A) : Prop :=
  ∃ lam : ∀ i, ℂ → ℂ,
    (∀ i, AnalyticOnNhd ℂ (lam i) (A.chart i).target) ∧
    (∀ i z, z ∈ (A.chart i).target → lam i z ≠ 0) ∧
    ∀ i j p, p ∈ (A.chart i).source → p ∈ (A.chart j).source →
      lam i (A.chart i p) * bundleDet E i j (A.chart j p) =
        chartTransDeriv A i j (A.chart j p) * lam j (A.chart j p)

/-- A unitary connection on the bundle: a Hermitian fibre metric, smooth
in charts and invariant under transitions, local connection forms in the
holomorphic frames satisfying the gauge law on overlaps, and metric
compatibility of the forms with the Hermitian metric. -/
structure UnitaryConnection {g : ℕ} {S ι : Type*} [TopologicalSpace S]
    (A : SurfaceAtlas g S ι) (E : HolomorphicRankTwoBundle A) where
  hermitian : ∀ i, ℂ → Matrix (Fin 2) (Fin 2) ℂ
  hermitianSmooth : ∀ i a b,
    ContDiffOn ℝ (⊤ : ℕ∞) (fun z => hermitian i z a b) (A.chart i).target
  hermitianPos : ∀ i z, z ∈ (A.chart i).target → PosHermitian (hermitian i z)
  hermitianTransform : ∀ i j p, p ∈ (A.chart i).source → p ∈ (A.chart j).source →
    ∀ v, innerMat (hermitian i (A.chart i p)) (E.transition i j (A.chart j p) v)
        (E.transition i j (A.chart j p) v) =
      innerMat (hermitian j (A.chart j p)) v v
  connZ : ∀ i, ℂ → Matrix (Fin 2) (Fin 2) ℂ
  connZbar : ∀ i, ℂ → Matrix (Fin 2) (Fin 2) ℂ
  connZSmooth : ∀ i a b,
    ContDiffOn ℝ (⊤ : ℕ∞) (fun z => connZ i z a b) (A.chart i).target
  connZbarSmooth : ∀ i a b,
    ContDiffOn ℝ (⊤ : ℕ∞) (fun z => connZbar i z a b) (A.chart i).target
  gaugeZ : ∀ i j p, p ∈ (A.chart i).source → p ∈ (A.chart j).source →
    connZ i (A.chart i p) =
      transitionMatrix E i j (A.chart j p) * connZ j (A.chart j p) *
        transitionMatrix E j i (A.chart i p) -
      ((chartTransDeriv A i j (A.chart j p))⁻¹ •
        Matrix.of fun a b => deriv (fun t => transitionMatrix E i j t a b)
          (A.chart j p)) *
        transitionMatrix E j i (A.chart i p)
  gaugeZbar : ∀ i j p, p ∈ (A.chart i).source → p ∈ (A.chart j).source →
    connZbar i (A.chart i p) =
      transitionMatrix E i j (A.chart j p) * connZbar j (A.chart j p) *
        transitionMatrix E j i (A.chart i p)
  unitaryZ : ∀ i z, z ∈ (A.chart i).target →
    Matrix.of (fun a b => wirt1 (fun w => hermitian i w a b) z) =
      Matrix.conjTranspose (connZbar i z) * hermitian i z +
        hermitian i z * connZ i z
  unitaryZbar : ∀ i z, z ∈ (A.chart i).target →
    Matrix.of (fun a b => wirt1Bar (fun w => hermitian i w a b) z) =
      Matrix.conjTranspose (connZ i z) * hermitian i z +
        hermitian i z * connZbar i z

/-- Total space coordinates (z, w) in C^3 from a surface coordinate z and
a fibre coordinate w in C^2. -/
def pointCoord (z : ℂ) (w : Fin 2 → ℂ) : Fin 3 → ℂ :=
  ![z, w 0, w 1]

/-- Jacobian of the total space transition between bundle charts i and j,
at a point p of the surface with fibre coordinate w in frame j. Rows are
the i coordinates (z_i, w_i), columns are the j coordinates. -/
noncomputable def totalJacobian {g : ℕ} {S ι : Type*} [TopologicalSpace S]
    {A : SurfaceAtlas g S ι} (E : HolomorphicRankTwoBundle A) (i j : ι)
    (p : S) (w : Fin 2 → ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun a b =>
    if hb : b = 0 then
      if ha : a = 0 then chartTransDeriv A i j (A.chart j p)
      else ∑ c : Fin 2, deriv (fun t => transitionMatrix E i j t (Fin.pred a ha) c)
          (A.chart j p) * w c
    else if ha : a = 0 then 0
    else transitionMatrix E i j (A.chart j p) (Fin.pred a ha) (Fin.pred b hb)

/-- A Kahler metric on a neighbourhood of the zero section, given in each
bundle chart by a Hermitian metric matrix on coordinates (z, w) in C^3,
positive definite and smooth on the tube where the fibre coordinate is
small, Kahler-symmetric, transforming as a Hermitian tensor under total
space transitions, and Ricci-flat in the sense that the mixed Wirtinger
derivatives of log det vanish. -/
structure KahlerMetricNearZero {g : ℕ} {S ι : Type*} [TopologicalSpace S]
    (A : SurfaceAtlas g S ι) (E : HolomorphicRankTwoBundle A) where
  radius : ι → ℝ
  radiusPos : ∀ i, 0 < radius i
  metric : ∀ i, (Fin 3 → ℂ) → Matrix (Fin 3) (Fin 3) ℂ
  smooth : ∀ i a b, ContDiffOn ℝ (⊤ : ℕ∞) (fun u => metric i u a b)
    {u | u 0 ∈ (A.chart i).target ∧ ‖fun k : Fin 2 => u k.succ‖ < radius i}
  pos : ∀ i u, u 0 ∈ (A.chart i).target →
    ‖fun k : Fin 2 => u k.succ‖ < radius i → PosHermitian (metric i u)
  kahler : ∀ i u, u 0 ∈ (A.chart i).target →
    ‖fun k : Fin 2 => u k.succ‖ < radius i →
    ∀ a b c, wirt3 (fun v => metric i v b c) a u =
      wirt3 (fun v => metric i v a c) b u
  transform : ∀ i j p, p ∈ (A.chart i).source → p ∈ (A.chart j).source →
    ∀ w, ‖w‖ < radius j → ‖E.transition i j (A.chart j p) w‖ < radius i →
    metric i (pointCoord (A.chart i p) (E.transition i j (A.chart j p) w)) =
      Matrix.conjTranspose ((totalJacobian E i j p w)⁻¹) *
        metric j (pointCoord (A.chart j p) w) * (totalJacobian E i j p w)⁻¹
  ricciFlat : ∀ i u, u 0 ∈ (A.chart i).target →
    ‖fun k : Fin 2 => u k.succ‖ < radius i →
    ∀ a b, wirt3 (fun v => wirt3Bar (fun t => Complex.log (metric i t).det) b v)
      a u = 0

/-- The metric induces the given connection on the normal bundle of the
zero section: at w = 0, the antiholomorphic base component of the given
connection vanishes (Chern connection in a holomorphic frame) and the
holomorphic base component equals the vertical-vertical block of
H inverse times the z-derivative of H, the Chern connection coefficients
of the Kahler metric at the zero section. -/
def MetricInducesConnection {g : ℕ} {S ι : Type*} [TopologicalSpace S]
    {A : SurfaceAtlas g S ι} {E : HolomorphicRankTwoBundle A}
    (conn : UnitaryConnection A E) (met : KahlerMetricNearZero A E) : Prop :=
  ∀ i z, z ∈ (A.chart i).target →
    (∀ a b, conn.connZbar i z a b = 0) ∧
    ∀ a b, conn.connZ i z a b =
      (((met.metric i (pointCoord z 0))⁻¹) *
        Matrix.of (fun x y => wirt3 (fun u => met.metric i u x y) 0
          (pointCoord z 0))) a.succ b.succ

/-- For a C^2 bundle over a compact Riemann surface of genus g > 1 with
first Chern class -K, and a unitary connection on it, there exists a
Ricci-flat Kahler metric in a neighbourhood of the zero section which
induces the connection on the normal bundle. See the header for the
reading of the question and its limitations. -/
theorem main :
    ∀ (g : ℕ), 1 < g →
    ∀ (S ι : Type*) [TopologicalSpace S] [T2Space S] [CompactSpace S]
      [ConnectedSpace S],
    ∀ (A : SurfaceAtlas g S ι) (E : HolomorphicRankTwoBundle A),
      FirstChernEqNegCanonical E →
    ∀ (conn : UnitaryConnection A E),
    ∃ met : KahlerMetricNearZero A E, MetricInducesConnection conn met := by
  sorry

end OMA.S_mo_74792
