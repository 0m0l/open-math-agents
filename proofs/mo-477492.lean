import OMAStatements.S_mo_477492
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Analysis.InnerProductSpace.NormDet
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.Bochner.FundThmCalculus
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

namespace Mathoverflow477492

open MeasureTheory Set Filter Metric
open scoped ContDiff ENNReal Topology

/-! ### Section 1: Riemannian metrics, hypersurface area, volume, and De Giorgi perimeter -/

/-- A smooth Riemannian metric tensor on `ℝ^n`, represented in standard Euclidean coordinates as an
entrywise `C^∞` field of symmetric positive-definite `n × n` real matrices. -/
def IsSmoothRiemannianMetric (n : ℕ)
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∀ i j : Fin n, ContDiff ℝ ∞ (fun x => g x i j)) ∧
  ∀ x : EuclideanSpace ℝ (Fin n), (g x).PosDef

/-- Global uniform ellipticity `c₁ ‖v‖² ≤ ⟨v, g(x) v⟩ ≤ c₂ ‖v‖²` on `ℝ^n`, ensuring uniform
bi-Lipschitz equivalence with the Euclidean metric and hence geodesic completeness of `(ℝ^n, g)`. -/
def IsUniformlyEllipticMetric (n : ℕ)
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ ≤ c₂ ∧
    ∀ x v : EuclideanSpace ℝ (Fin n),
      c₁ * ‖v‖ ^ 2 ≤ dotProduct v.ofLp ((g x).mulVec v.ofLp) ∧
      dotProduct v.ofLp ((g x).mulVec v.ofLp) ≤ c₂ * ‖v‖ ^ 2

/-- A metric on `ℝ^n` that coincides with a constant positive scalar multiple `c² I_n` of the flat
Euclidean metric outside a closed Euclidean ball. -/
def IsFlatOutsideCompact (n : ℕ)
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∃ R c : ℝ, 0 ≤ R ∧ 0 < c ∧
    ∀ x : EuclideanSpace ℝ (Fin n), R ≤ ‖x‖ →
      g x = (c ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)

/-- The conformal Riemannian metric `g(x) = φ(x)² I_n` on `ℝ^n` associated with `φ : ℝ^n → ℝ`. -/
def conformalMetric (n : ℕ) (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  (φ x ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)

/-- Induced Riemannian path length `∫_0^1 √⟨γ'(t), g(γ(t)) γ'(t)⟩ dt` of a curve `γ : ℝ → ℝ^n`. -/
noncomputable def riemannianCurveLength (n : ℕ)
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (γ : ℝ → EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∫ t in Icc (0 : ℝ) 1,
    Real.sqrt (dotProduct (deriv γ t).ofLp ((g (γ t)).mulVec (deriv γ t).ofLp))

/-- Induced Riemannian distance on `ℝ^n`, as the infimum of Riemannian lengths of `C¹` curves. -/
noncomputable def riemannianDist (n : ℕ)
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  sInf {L : ℝ | ∃ γ : ℝ → EuclideanSpace ℝ (Fin n),
    ContDiff ℝ 1 γ ∧ γ 0 = x ∧ γ 1 = y ∧ L = riemannianCurveLength n g γ}

/-- A nonempty compact embedded smooth hypersurface without boundary in `ℝ^n`, locally given around
each of its points as a regular zero set of a `C^∞` function. -/
def IsCompactEmbeddedHypersurface (n : ℕ) (P : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  P.Nonempty ∧ IsCompact P ∧
  ∀ x ∈ P, ∃ (U : Set (EuclideanSpace ℝ (Fin n))) (f : EuclideanSpace ℝ (Fin n) → ℝ),
    IsOpen U ∧ x ∈ U ∧ ContDiffOn ℝ ∞ f U ∧ fderiv ℝ f x ≠ 0 ∧
    U ∩ P = {y ∈ U | f y = 0}

/-- A bounded open region `Ω ⊂ ℝ^n` whose topological boundary is the hypersurface `P`. -/
def IsBoundedComplementRegion (n : ℕ) (P Ω : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  IsOpen Ω ∧ Bornology.IsBounded Ω ∧ frontier Ω = P

/-- Strong Jordan-Brouwer enclosure: `Ω` is the unique bounded open region in `ℝ^n` with topological
boundary `P`. -/
def HasUniqueBoundedComplementRegion (n : ℕ) (P Ω : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  IsBoundedComplementRegion n P Ω ∧
  ∀ Ω' : Set (EuclideanSpace ℝ (Fin n)), IsBoundedComplementRegion n P Ω' → Ω' = Ω

/-- Predicate that `ν` is a Euclidean unit normal vector to `P` at `x`. -/
def IsUnitNormalAt (n : ℕ) (P : Set (EuclideanSpace ℝ (Fin n)))
    (x ν : EuclideanSpace ℝ (Fin n)) : Prop :=
  x ∈ P ∧ ‖ν‖ = 1 ∧ ∃ (U : Set (EuclideanSpace ℝ (Fin n))) (f : EuclideanSpace ℝ (Fin n) → ℝ),
    IsOpen U ∧ x ∈ U ∧ ContDiffOn ℝ ∞ f U ∧ U ∩ P = {y ∈ U | f y = 0} ∧
    ∃ c : ℝ, c ≠ 0 ∧ ∀ w : EuclideanSpace ℝ (Fin n), fderiv ℝ f x w = c * inner ℝ ν w

/-- Pointwise Riemannian `(n - 1)`-volume density `√⟨ν, adj(g(x)) ν⟩` of a hypersurface `P` at `x`
with respect to normalized Euclidean `(n - 1)`-dimensional Hausdorff measure. -/
noncomputable def hypersurfaceAreaDensity (n : ℕ)
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (P : Set (EuclideanSpace ℝ (Fin n))) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  sSup {s : ℝ | ∃ ν : EuclideanSpace ℝ (Fin n), IsUnitNormalAt n P x ν ∧
    s = Real.sqrt (dotProduct ν.ofLp ((g x).adjugate.mulVec ν.ofLp))}

/-- The intrinsic Riemannian `(n - 1)`-dimensional volume of a hypersurface `P ⊂ ℝ^n`. -/
noncomputable def riemannianHypersurfaceArea (n : ℕ)
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (P : Set (EuclideanSpace ℝ (Fin n))) : ℝ≥0∞ :=
  ∫⁻ x in P, ENNReal.ofReal (hypersurfaceAreaDensity n g P x)
    ∂(Measure.euclideanHausdorffMeasure (n - 1) : Measure (EuclideanSpace ℝ (Fin n)))

/-- The Riemannian `n`-dimensional volume of a region `Ω ⊂ ℝ^n`. -/
noncomputable def riemannianVolume (n : ℕ)
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) : ℝ≥0∞ :=
  ∫⁻ x in Ω, ENNReal.ofReal (Real.sqrt (g x).det) ∂volume

/-- Standard Euclidean divergence `∑ i, ∂_i X_i(x)` of a vector field `X : ℝ^n → ℝ^n`. -/
noncomputable def euclideanDivergence (n : ℕ)
    (X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i : Fin n, (fderiv ℝ X x (EuclideanSpace.single i 1)).ofLp i

/-- Smooth compactly supported test vector fields `X` on `U ⊆ ℝ^n` with `‖X(x)‖_{g(x)} ≤ 1`. -/
def IsRiemannianSubunitFieldOn (n : ℕ)
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (U : Set (EuclideanSpace ℝ (Fin n)))
    (X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) : Prop :=
  ContDiff ℝ ∞ X ∧ HasCompactSupport X ∧ tsupport X ⊆ U ∧
  ∀ x : EuclideanSpace ℝ (Fin n), dotProduct (X x).ofLp ((g x).mulVec (X x).ofLp) ≤ 1

/-- Relative Riemannian De Giorgi perimeter of `Ω` inside an open set `U ⊆ ℝ^n`. -/
noncomputable def riemannianRelativePerimeter (n : ℕ)
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (Ω U : Set (EuclideanSpace ℝ (Fin n))) : ℝ≥0∞ :=
  ⨆ X ∈ {X | IsRiemannianSubunitFieldOn n g U X},
    ENNReal.ofReal (∫ x in Ω,
      euclideanDivergence n (fun y => Real.sqrt (g y).det • X y) x ∂volume)

/-- Global Riemannian De Giorgi perimeter of a measurable region `Ω ⊆ ℝ^n`. -/
noncomputable def riemannianDeGiorgiPerimeter (n : ℕ)
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) : ℝ≥0∞ :=
  riemannianRelativePerimeter n g Ω univ

/-- A compact embedded smooth hypersurface `P = ∂Ω` is isoperimetric of area `ℓ` and enclosed
volume `A` if it realizes `(ℓ, A)` and maximizes enclosed volume among all compact embedded smooth
hypersurfaces of area at most `ℓ`. -/
def IsIsoperimetricHypersurface (n : ℕ)
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ) (ℓ A : ℝ)
    (P Ω : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  IsCompactEmbeddedHypersurface n P ∧
  IsBoundedComplementRegion n P Ω ∧
  riemannianHypersurfaceArea n g P = ENNReal.ofReal ℓ ∧
  riemannianVolume n g Ω = ENNReal.ofReal A ∧
  ∀ P' Ω' : Set (EuclideanSpace ℝ (Fin n)),
    IsCompactEmbeddedHypersurface n P' →
    IsBoundedComplementRegion n P' Ω' →
    riemannianHypersurfaceArea n g P' ≤ ENNReal.ofReal ℓ →
    riemannianVolume n g Ω' ≤ ENNReal.ofReal A

/-- A bounded measurable set `Ω ⊂ ℝ^n` is Caccioppoli-isoperimetric of perimeter `ℓ` and volume `A`
if it maximizes Riemannian volume among all bounded measurable sets of De Giorgi perimeter `≤ ℓ`. -/
def IsCaccioppoliIsoperimetric (n : ℕ)
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ) (ℓ A : ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  MeasurableSet Ω ∧ Bornology.IsBounded Ω ∧
  riemannianDeGiorgiPerimeter n g Ω = ENNReal.ofReal ℓ ∧
  riemannianVolume n g Ω = ENNReal.ofReal A ∧
  ∀ Ω' : Set (EuclideanSpace ℝ (Fin n)),
    MeasurableSet Ω' → Bornology.IsBounded Ω' →
    riemannianDeGiorgiPerimeter n g Ω' ≤ ENNReal.ofReal ℓ →
    riemannianVolume n g Ω' ≤ ENNReal.ofReal A

/-- The standard unit `d`-sphere `S^d ⊂ ℝ^{d + 1}`. -/
def unitSphere (d : ℕ) : Set (EuclideanSpace ℝ (Fin (d + 1))) :=
  Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1

/-- Predicate that a continuous map `f : X → Y` is nullhomotopic (homotopic to a constant map). -/
def IsNullhomotopicMap {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X → Y) : Prop :=
  ∃ (y₀ : Y) (H : ℝ × X → Y),
    Continuous H ∧ (∀ x : X, H (0, x) = f x) ∧ ∀ x : X, H (1, x) = y₀

/-! ### Section 2: Intrinsic hypersurface density, conformal geometry, and Gauss-Green -/

section

open Real ENNReal intervalIntegral ContinuousLinearMap Finset EuclideanSpace Matrix

private abbrev gg_E (d : ℕ) := EuclideanSpace ℝ (Fin d)

private noncomputable abbrev gg_D {d} := euclideanDivergence d

private noncomputable abbrev gg_u {d} (i : Fin d) : gg_E d := single i 1

private theorem gg_z {α E : Type*} [TopologicalSpace α] [Zero E] {f : α -> E} {x}
  (h : x ∉ tsupport f) : f x = 0 := image_eq_zero_of_notMem_tsupport h

private theorem gg_w {α : Type*} [TopologicalSpace α] {s : Set α} {x} (o : IsOpen s) (m : x ∈ s)
  {p : α -> Prop} (h : ∀ y ∈ s, p y) : ∀ᶠ y in 𝓝 x, p y := mem_of_superset (o.mem_nhds m) h

private theorem gg_f {d} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : gg_E d -> F}
  {x} (h : x ∉ tsupport f) : fderiv ℝ f x = 0 :=
 (EventuallyEq.fderiv_eq (gg_w (isClosed_tsupport f).isOpen_compl h fun _ => gg_z)).trans (by simp)

private theorem gg_r {d} {Z : gg_E d -> gg_E d} {x} (h : x ∉ tsupport Z) : gg_D Z x = 0 := by
 simp[euclideanDivergence,gg_f h]

private theorem gg_q {d} {E F : Type*} [Zero E] [Zero F] {f : gg_E d -> E}
  (c : HasCompactSupport f) {g : gg_E d -> F} (h : ∀ x, f x = 0 -> g x = 0) :
  HasCompactSupport g := c.mono fun _ q e => q (h _ e)

private theorem gg_K {d} {E : Type*} [Zero E] {K : Set (gg_E d)} (c : IsCompact K)
  {f : gg_E d -> E} (h : ∀ x ∉ K, f x = 0) : HasCompactSupport f :=
 .of_support_subset_isCompact c fun _ q => by_contra fun n => q (h _ n)

private theorem gg_s {d} {E F : Type*} [Zero E] [Zero F] {f : gg_E d -> E} {g : gg_E d -> F}
  {s : Set (gg_E d)} (h : tsupport f ⊆ s) (z : ∀ x, f x = 0 -> g x = 0) : tsupport g ⊆ s :=
 (closure_mono fun _ (q : g _ ≠ 0) e => q (z _ e)).trans h

private theorem gg_m {α : Type*} {U P : Set α} {f : α -> ℝ} (h : U ∩ P = {y ∈ U | f y = 0}) {y}
  (u : y ∈ U) : y ∈ P ↔ f y = 0 := by simpa [u] using Set.ext_iff.mp h y

private noncomputable def gg_J {m} : gg_E m × ℝ →L[ℝ] gg_E (m + 1) :=
 let f (p : gg_E m × ℝ) : gg_E (m + 1) := .toLp 2 (Fin.snoc p.1.ofLp p.2)
 let k p i : (f p).ofLp _ = _ := Fin.snoc_castSucc (α := fun _ => ℝ) _ _ i
 let l p : (f p).ofLp _ = _ := Fin.snoc_last (α := fun _ => ℝ) _ _
 LinearMap.toContinuousLinearMap ⟨⟨f, fun p q => PiLp.ext (Fin.lastCases
  ((l _).trans (congrArg₂ (· + ·) (l p).symm (l q).symm)) fun i =>
  (k _ i).trans (congrArg₂ (· + ·) (k p i).symm (k q i).symm))⟩, fun c p => PiLp.ext (Fin.lastCases
  ((l _).trans (congrArg (c * ·) (l p).symm)) fun i =>
  (k _ i).trans (congrArg (c * ·) (k p i).symm))⟩

private noncomputable def gg_I {m} : gg_E (m + 1) →L[ℝ] gg_E m :=
 LinearMap.toContinuousLinearMap ⟨⟨fun y => .toLp 2 (Fin.init y.ofLp), fun _ _ => rfl⟩,
  fun _ _ => rfl⟩

private abbrev gg_l {m} (y : gg_E (m + 1)) := y.ofLp (.last m)

private noncomputable abbrev gg_F {m} (f : gg_E m -> ℝ) (u : gg_E m) := gg_J (u, f u)

private theorem gg_a {m} (u : gg_E m) (s) : gg_I (gg_J (u, s)) = u :=
 PiLp.ext fun _ => Fin.snoc_castSucc (α := fun _ => ℝ) _ _ _

private theorem gg_b {m} (u : gg_E m) (s) : gg_l (gg_J (u, s)) = s :=
 Fin.snoc_last (α := fun _ => ℝ) _ _

private theorem gg_e {m} (y : gg_E (m + 1)) : gg_J (gg_I y, gg_l y) = y :=
 PiLp.ext (congrFun (Fin.snoc_init_self y.ofLp))

private theorem gg_k {m} (u v : gg_E m) (s t) : inner ℝ (gg_J (u, s)) (gg_J (v, t)) =
  inner ℝ u v + s * t := by
 simp[inner_eq_star_dotProduct,dotProduct,Fin.sum_univ_castSucc,gg_J,mul_comm]

private theorem gg_n {m} (v : Fin m -> ℝ) (s) : .toLp 2 ((Fin.last m).insertNth s v) =
  gg_J (.toLp 2 v, s) := by ext i; cases i using Fin.lastCases <;> simp [gg_J]

private noncomputable def gg_g {m} (f : gg_E m -> ℝ) (u : gg_E m) : gg_E m :=
 .toLp 2 fun a => fderiv ℝ f u (gg_u a)

private theorem gg_i {d} (f : gg_E d -> ℝ) (x w) : inner ℝ (gg_g f x) w = fderiv ℝ f x w := by
 conv_rhs=>rw[show w=∑ i,w.ofLp i•gg_u i by ext;simp[Pi.single_apply]]
 simp[map_sum,inner_eq_star_dotProduct,gg_g,dotProduct]

private def gg_t {m} (o : gg_E m) (r a b : ℝ) (f : gg_E m -> ℝ) : Set (gg_E (m + 1)) :=
 {y | gg_I y ∈ ball o r ∧ gg_l y - f (gg_I y) ∈ Ioo a b}

private theorem gg_v {m} {o : gg_E m} {R d : ℝ} (W : 0 < R) (D : 0 < d) {q : gg_E m -> ℝ}
  (Y : ∀ u ∈ ball o R, ContDiffAt ℝ 2 q u ∧ q u ∈ ball (q o) d) :
  ∃ r g, 0 < r ∧ r ≤ d ∧ ContDiff ℝ 2 g ∧ ∀ u ∈ ball o r, g u = q u ∧ |q u - q o| < d := by
 let r:=min (R/2) d;have Q:=lt_min (half_pos W) D;have H:=min_le_left (R/2) d
 let b:ContDiffBump o:=⟨r,3/2*r,Q,by linarith only [Q]⟩;let g:=b*q
 exact⟨r,g,Q,min_le_right _ _,contDiff_iff_contDiffAt.mpr fun u=>(em (u∈ball o R)).elim
  (fun m=>(b.contDiffAt (n:=2)).mul (Y u m).1) fun m =>
  (contDiffAt_const (c:=0)).congr_of_eventuallyEq (gg_w (isClosed_tsupport b).isOpen_compl
   (fun p=>m (closedBall_subset_ball (by change 3/2*r<R;linarith only [H,W])
    (b.tsupport_eq▸p))) fun _ n=>by simp[g,gg_z n]),fun u m =>
  ⟨by simp[g,b.one_of_mem_closedBall (ball_subset_closedBall m)],Real.dist_eq _ _▸mem_ball.mp
   (Y u (ball_subset_ball (H.trans (half_le_self W.le)) m)).2⟩⟩

private theorem gg_y {m} {f : gg_E (m + 1) -> ℝ} {x} (H : ContDiffAt ℝ 2 f x)
  (N : fderiv ℝ f x ≠ 0) : ∃ L : gg_E (m + 1) ≃ₗᵢ[ℝ] gg_E (m + 1),
  (fderiv ℝ (f ∘ (L.toContinuousLinearMap ∘L gg_J)) (gg_I (L.symm x),gg_l (L.symm x)) ∘L
    .inr ℝ _ ℝ).IsInvertible := by
 obtain⟨k,K⟩:∃ i,fderiv ℝ f x (gg_u i)≠0:=by_contra fun h=>N (by ext;rw[← gg_i];simp
  [gg_g,inner_eq_star_dotProduct,dotProduct,fun i=>not_not.mp (not_exists.mp h i)])
 let L:gg_E (m+1) ≃ₗᵢ[ℝ] gg_E (m+1):= .piLpCongrLeft 2 ℝ ℝ (.swap k (.last m))
 let G:=L.toContinuousLinearMap ∘L gg_J;let p:=(gg_I (L.symm x),gg_l (L.symm x))
 have E:G p=x:=(congrArg L (gg_e _)).trans (L.apply_symm_apply x);have Z:(2:WithTop ℕ∞)≠0:=by simp
 refine⟨L,⟨(LinearEquiv.smulOfNeZero ℝ ℝ (fderiv ℝ (f∘G) p (0,1)) (by
  rw[(((show ContDiffAt ℝ 2 f (G p) from E.symm▸H).differentiableAt Z).hasFDerivAt.comp p
    G.hasFDerivAt).fderiv,ContinuousLinearMap.comp_apply,E,show G (0,1)=gg_u k by
    change L (gg_J (0,1))=_;rw[show gg_J ((0:gg_E m),1)=gg_u (.last m) from PiLp.ext
     (Fin.lastCases (by simp[gg_J]) fun i=>by simp[gg_J,i.castSucc_ne_last])]
    simp[L]]
  exact K)).toContinuousLinearEquiv,by ext;simp[G,p,mul_comm]⟩⟩

private theorem gg_p {m} {P : Set (gg_E (m + 1))} {x} (hx : x ∈ P)
  (h : ∃ (U : _) (f : _ -> ℝ), IsOpen U ∧ x ∈ U ∧ ContDiffOn ℝ ∞ f U ∧ fderiv ℝ f x ≠ 0 ∧
    U ∩ P = {y ∈ U | f y = 0}) :
  ∃ (L : gg_E (m + 1) ≃ₗᵢ[ℝ] gg_E (m + 1)) (o : gg_E m) (r d : ℝ) (g : gg_E m -> ℝ),
    0 < r ∧ 0 < d ∧ gg_F g o = L.symm x ∧ x ∈ L.symm ⁻¹' gg_t o r (-d) d g ∧ ContDiff ℝ 2 g ∧
    ∀ z ∈ L.symm ⁻¹' gg_t o r (-d) d g, z ∈ P ↔ gg_l (L.symm z) = g (gg_I (L.symm z)) := by
 rcases h with ⟨U,f,O,X,C,N,A⟩;have Z:(2:WithTop ℕ∞)≠0:=by simp
 have H:=(C.contDiffAt (O.mem_nhds X)).of_le (m:=2) (WithTop.coe_le_coe.mpr le_top)
 obtain⟨L,I⟩:=gg_y H N;let o:=gg_I (L.symm x);let s:=gg_l (L.symm x)
 obtain⟨q,J,M,hq⟩:∃ q:gg_E m->ℝ,q o=s∧ContDiffAt ℝ 2 q o∧∀ᶠ p:gg_E m×ℝ in 𝓝 (o,s),
   f (L (gg_J p))=f x↔q p.1=p.2:=by
  let G:=L.toContinuousLinearMap ∘L gg_J
  have E:G (o,s)=x:=(congrArg L (gg_e _)).trans (L.apply_symm_apply x)
  have F:=(E.symm▸H).comp _ G.contDiff.contDiffAt
  exact⟨_,F.implicitFunction_apply_self Z I,F.contDiffAt_implicitFunction Z I,
   E▸F.eventually_apply_eq_iff_implicitFunction Z I⟩
 have gC:Continuous fun p:gg_E m×ℝ=>L (gg_J p):=L.continuous.comp gg_J.continuous
 obtain⟨e,V,B⟩:=eventually_nhds_iff_ball.mp (inter_mem ((O.preimage gC).mem_nhds
  (show L (gg_J (o,s))∈U by rw[gg_e,L.apply_symm_apply];exact X)) hq)
 let d:=e/2;have D:=half_pos V
 obtain⟨R,W,Y⟩:=eventually_nhds_iff_ball.mp (inter_mem (M.eventually (by simp))
  (M.continuousAt (ball_mem_nhds (q o) D)))
 obtain⟨r,g,Q,h1,h2,S⟩:=gg_v (q:=q) W D Y
 have T:gg_F g o=L.symm x:=by rw[gg_F,(S o (mem_ball_self Q)).1,J,gg_e]
 refine⟨L,o,r,d,g,Q,D,T,by simpa[← T,gg_t,gg_a,gg_b] using⟨Q,D⟩,h2,fun z ⟨m,t⟩=>?_⟩
 obtain⟨e1,e2⟩:=S _ m;rw[e1] at t ⊢;rw[J] at e2;have c:=abs_lt.mp e2
 have p:=B (gg_I (L.symm z),gg_l (L.symm z)) (max_lt ((mem_ball.mp m).trans_le
  (h1.trans (half_le_self V.le))) (abs_lt.mpr (by dsimp only[d] at t c ⊢;exact
   ⟨by linarith only [t.1,c.1],by linarith only [t.2,c.2]⟩)))
 have gZ:L (gg_J (gg_I (L.symm z),gg_l (L.symm z)))=z:=(congrArg L (gg_e _)).trans
  (L.apply_symm_apply z)
 have uZ:z∈U:=gZ▸p.1;have qZ:f _=f x↔q _=_:=p.2;rw[gZ] at qZ
 rw[gg_m A uZ,←(gg_m A X).mp hx,qZ,eq_comm]

/-- Any two Euclidean unit normals to a smooth hypersurface `P` at `x` agree up to sign. -/
theorem isUnitNormalAt_eq_or_eq_neg {n : ℕ} {P : Set (EuclideanSpace ℝ (Fin n))}
    {x ν₁ ν₂ : EuclideanSpace ℝ (Fin n)}
    (h₁ : IsUnitNormalAt n P x ν₁) (h₂ : IsUnitNormalAt n P x ν₂) :
    ν₁ = ν₂ ∨ ν₁ = -ν₂ := by
 rcases n with _ | m;· exact .inl (Subsingleton.elim _ _)
 rcases h₁.2.2 with ⟨U,f,A,B,C,R,_,D,E⟩
 obtain⟨L,o,r,d,g,F,G,H,-,I,J⟩:=gg_p h₁.1 ⟨U,f,A,B,C,
  fun e=>D (by simpa[e,real_inner_self_eq_norm_sq,h₁.2.1] using (E ν₁).symm),R⟩
 let p u:=L (gg_F g u);have K:p o=x:=by simp[p,H]
 have M:HasFDerivAt p _ o:=L.toContinuousLinearMap.hasFDerivAt.comp o (gg_J.hasFDerivAt.comp o
  ((hasFDerivAt_id o).prodMk (I.differentiable (by simp) o).hasFDerivAt))
 let v:=L (gg_J (gg_g g o,-1));have N {w} (h:IsUnitNormalAt (m+1) P x w):w=(-gg_l (L.symm w))•v:=by
  rcases h with ⟨-,-,U,f,O,Q,c,R,a,S,T⟩
  refine L.symm.injective (PiLp.ext (Fin.lastCases (by simp[v,gg_J]) fun j=>?_))
  have z:=congrArg (· (gg_u j)) ((((K.symm▸(c.contDiffAt (O.mem_nhds Q)).differentiableAt
   (by simp)).hasFDerivAt.comp o M).fderiv.symm.trans (EventuallyEq.fderiv_eq (by
    filter_upwards [M.continuousAt (O.mem_nhds (K.symm▸Q)),ball_mem_nhds o F] with u q _
    exact (gg_m R q).mp ((J _ ⟨by simpa[p,gg_a],by simp[p,gg_a,gg_b,G]⟩).mpr
     (by simp[p,gg_a,gg_b]))))).trans (fderiv_const_apply (0:ℝ)))
  simp only[ContinuousLinearMap.comp_apply,ContinuousLinearMap.prod_apply,id_apply,
   _root_.zero_apply,K,T,mul_eq_zero,or_iff_right S] at z
  rw[← L.symm.inner_map_map,show L.symm (L.toContinuousLinearMap _)=_ from
   L.symm_apply_apply _,← gg_e (L.symm w),gg_k,inner_single_right] at z
  simpa[v,gg_J,gg_g,add_eq_zero_iff_eq_neg,
   show (gg_I (L.symm w)).ofLp j=(L.symm w).ofLp j.castSucc from rfl] using z
 have V {w} (h:IsUnitNormalAt (m+1) P x w) : |-gg_l (L.symm w)| * ‖v‖=1 :=
  by simpa only [norm_smul,norm_eq_abs,h.2.1] using (congrArg norm (N h)).symm
 rw[N h₁,N h₂];exact (abs_eq_abs.mp (mul_right_cancel₀ (fun z=>by simpa[z] using V h₁)
  ((V h₁).trans (V h₂).symm))).imp (fun h=>by rw[h]) fun h=>by rw[h,neg_smul]

/-- Every point of a compact embedded smooth hypersurface admits a Euclidean unit normal. -/
theorem exists_isUnitNormalAt_of_hypersurface {n : ℕ} {P : Set (EuclideanSpace ℝ (Fin n))}
    {x : EuclideanSpace ℝ (Fin n)} (hP : IsCompactEmbeddedHypersurface n P) (hx : x ∈ P) :
    ∃ ν : EuclideanSpace ℝ (Fin n), IsUnitNormalAt n P x ν := by
 rcases hP.2.2 x hx with ⟨U,f,hU,xU,hf,ne,UP⟩
 have p:0<‖gg_g f x‖:=norm_pos_iff.mpr fun e=>ne (by ext;simp[← gg_i,e])
 exact⟨‖gg_g f x‖⁻¹•gg_g f x,hx,by simp[norm_smul,inv_mul_cancel₀ p.ne'],U,f,hU,xU,hf,
  UP,_,p.ne',fun _=>by rw[real_inner_smul_left,mul_inv_cancel_left₀ p.ne',gg_i]⟩

/-- At any point admitting a unit normal `ν`, the intrinsic hypersurface area density equals
`√⟨ν, adj(g(x)) ν⟩` independently of the choice of sign `±ν`. -/
theorem hypersurfaceAreaDensity_eq_of_isUnitNormalAt {n : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {P : Set (EuclideanSpace ℝ (Fin n))} {x ν : EuclideanSpace ℝ (Fin n)}
    (hν : IsUnitNormalAt n P x ν) :
    hypersurfaceAreaDensity n g P x =
      Real.sqrt (dotProduct ν.ofLp ((g x).adjugate.mulVec ν.ofLp)) := by
 let q (w:gg_E n):=√(dotProduct w.ofLp ((g x).adjugate.mulVec w.ofLp))
 have e s:(∃ w,IsUnitNormalAt n P x w∧s=q w)->s≤q ν:=fun⟨_,h,l⟩=>(l.trans
  ((isUnitNormalAt_eq_or_eq_neg h hν).elim (fun p=>p▸rfl) fun p=>by
   dsimp only[q];rw[p,WithLp.ofLp_neg,mulVec_neg,neg_dotProduct_neg])).le
 rw[hypersurfaceAreaDensity]
 exact le_antisymm (csSup_le ⟨_,ν,hν,rfl⟩ e) (le_csSup ⟨_,e⟩ ⟨ν,hν,rfl⟩)

private theorem gg_x {d} {Q : Matrix (Fin d) (Fin d) ℝ} (O : Q.transpose * Q = 1) (g) :
  (Q.transpose * g * Q).adjugate = Q.transpose * g.adjugate * Q := by
 have e:Q.adjugate=Q.det•Q.transpose:=by rw[← Q.adjugate.mul_one,← mul_eq_one_comm.mpr O,
  ← Matrix.mul_assoc,Q.adjugate_mul,Matrix.smul_mul,Matrix.one_mul]
 have D:Q.det*Q.det=1:=by
  simpa only [det_mul,det_transpose,det_one] using congrArg Matrix.det O
 simp only[adjugate_mul_distrib,e,← Q.adjugate_transpose,transpose_smul,transpose_transpose,
  Matrix.smul_mul,Matrix.mul_smul,smul_smul,Matrix.mul_assoc,D,one_smul]

/-- Intrinsic Gram-determinant equivalence: for any symmetric positive-definite `n × n` matrix `g`,
unit normal `ν`, and Euclidean orthonormal frame `e` of the tangent hyperplane `νᗮ`, the cofactor
density `√⟨ν, adj(g) ν⟩` equals the intrinsic Riemannian area element `√det(⟨e_a, g e_b⟩)`. -/
theorem hypersurfaceAreaDensity_eq_gram_det {n : ℕ} (hn : 1 ≤ n)
    {g : Matrix (Fin n) (Fin n) ℝ} (hg : g.PosDef)
    {ν : EuclideanSpace ℝ (Fin n)} (hν : ‖ν‖ = 1)
    (e : Fin (n - 1) → EuclideanSpace ℝ (Fin n))
    (he_orth : ∀ a : Fin (n - 1), inner ℝ ν (e a) = 0)
    (he_onb : Orthonormal ℝ e) :
    Real.sqrt (dotProduct ν.ofLp (g.adjugate.mulVec ν.ofLp)) =
      Real.sqrt (Matrix.det fun a b : Fin (n - 1) =>
        dotProduct (e a).ofLp (g.mulVec (e b).ofLp)) := by
 let _:=hg.1;obtain⟨m,rfl⟩:∃ m,n=m+1:=⟨_,(Nat.sub_add_cancel hn).symm⟩
 obtain⟨c,c0,cs⟩:∃ c:Fin (m+1)->gg_E (m+1),c 0=ν∧∀ a,c a.succ=e a :=
  ⟨Fin.cases ν e,rfl,fun _=>rfl⟩
 obtain⟨Q,hQ⟩:∃ Q:Matrix (Fin (m+1)) (Fin (m+1)) ℝ,∀ k j,Q k j=(c j).ofLp k :=
  ⟨fun k j=>(c j).ofLp k,fun _ _=>rfl⟩
 have O:Q.transpose*Q=1:=Matrix.ext fun i j=>by
  rw[mul_apply,one_apply,← show inner ℝ (c i) (c j)=if i=j then 1 else 0 from
   Fin.cases (Fin.cases (by simp only[c0,real_inner_self_eq_norm_sq,hν,one_pow,↓reduceIte])
    fun b=>by simp only[c0,cs,he_orth,if_neg b.succ_ne_zero.symm]) (fun a=>Fin.cases
    (by simp only[c0,cs,real_inner_comm ν,he_orth,if_neg a.succ_ne_zero]) fun b=>by
    simpa only [cs,Fin.succ_inj] using orthonormal_iff_ite.mp he_onb a b) i j]
  simp only[transpose_apply,hQ,inner_eq_star_dotProduct,star_trivial,dotProduct]
  exact sum_congr rfl fun _ _=>mul_comm _ _
 have R (A:Matrix _ _ ℝ) i j:(Q.transpose*A*Q) i j=dotProduct (c i).ofLp (A.mulVec (c j).ofLp):=by
  simp only[mul_apply,transpose_apply,hQ,dotProduct,mulVec,mul_sum,sum_mul,mul_assoc]
  exact sum_comm
 have H:=congrFun₂ (gg_x O g) 0 0
 rw[R,c0,adjugate_fin_succ_eq_det_submatrix,Fin.succAbove_zero,Fin.val_zero,pow_zero,one_mul] at H
 exact congrArg Real.sqrt (H.symm.trans (congrArg Matrix.det (Matrix.ext fun a b=>by
  simp only[submatrix_apply,R,cs])))

private theorem gg_c {n} (f : gg_E n -> ℝ) (x v : gg_E n) :
  dotProduct v.ofLp ((conformalMetric n f x).mulVec v.ofLp) = f x ^ 2 * ‖v‖ ^ 2 := by
 rw[conformalMetric,smul_mulVec,one_mulVec,dotProduct_smul,norm_sq_eq];simp[dotProduct,sq]

private theorem gg_d {n} {f : gg_E n -> ℝ} {x} (h : 0 < f x) :
  √(conformalMetric n f x).det = f x ^ n := by
 rw[conformalMetric,det_smul,Fintype.card_fin,det_one,mul_one,pow_right_comm,
  sqrt_sq (pow_nonneg h.le n)]

/-- A positive smooth conformal factor defines a smooth Riemannian metric on `ℝ^n`. -/
theorem conformalMetric_isSmooth {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hpos : ∀ x, 0 < φ x) :
    IsSmoothRiemannianMetric n (conformalMetric n φ) :=
 ⟨fun _ _ => (hφ.pow 2).mul contDiff_const, fun x => .smul .one (sq_pos_of_pos (hpos x))⟩

/-- Uniform positive two-sided bounds on `φ` yield global uniform ellipticity of `φ² I_n`. -/
theorem conformalMetric_isUniformlyElliptic {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc : c₁ ≤ c₂)
    (hφ : ∀ x, c₁ ≤ φ x ∧ φ x ≤ c₂) :
    IsUniformlyEllipticMetric n (conformalMetric n φ) :=
 ⟨c₁ ^ 2, c₂ ^ 2, sq_pos_of_pos hc₁, pow_le_pow_left₀ hc₁.le hc 2, fun x v => by
  rw [gg_c]; exact ⟨by gcongr; exact (hφ x).1, mul_le_mul_of_nonneg_right
   (pow_le_pow_left₀ (hc₁.le.trans (hφ x).1) (hφ x).2 2) (sq_nonneg _)⟩⟩

/-- A conformal metric with `φ(x) = c > 0` for `‖x‖ ≥ R` is flat outside a compact set. -/
theorem conformalMetric_isFlatOutsideCompact {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {R c : ℝ} (hR : 0 ≤ R) (hc : 0 < c)
    (hφ : ∀ x : EuclideanSpace ℝ (Fin n), R ≤ ‖x‖ → φ x = c) :
    IsFlatOutsideCompact n (conformalMetric n φ) :=
 ⟨R, c, hR, hc, fun x h => by simp [conformalMetric, hφ x h]⟩

/-- Conformal hypersurface area formula `Area_{φ² I_n}(P) = ∫_P φ^{n - 1} dμHE[n - 1]`. -/
theorem conformalMetric_hypersurfaceArea {n : ℕ} (hn : 1 ≤ n)
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} {P : Set (EuclideanSpace ℝ (Fin n))}
    (hP : IsCompactEmbeddedHypersurface n P) (hpos : ∀ x, 0 < φ x) :
    riemannianHypersurfaceArea n (conformalMetric n φ) P =
      ∫⁻ x in P, ENNReal.ofReal (φ x ^ (n - 1))
        ∂(Measure.euclideanHausdorffMeasure (n - 1)) := by
 let _:=hn;refine setLIntegral_congr_fun hP.2.1.isClosed.measurableSet fun x hx=>?_
 obtain⟨w,h⟩:=exists_isUnitNormalAt_of_hypersurface hP hx
 rw[hypersurfaceAreaDensity_eq_of_isUnitNormalAt h,conformalMetric,adjugate_smul,
  Fintype.card_fin,adjugate_one,smul_mulVec,one_mulVec,dotProduct_smul,
  smul_eq_mul,show dotProduct w.ofLp w.ofLp=1 by simpa[dotProduct,sq,h.2.1] using
   (norm_sq_eq w).symm,mul_one,← pow_mul,mul_comm 2,pow_mul,
  sqrt_sq (pow_nonneg (hpos x).le _)]

/-- Conformal `n`-volume formula `Vol_{φ² I_n}(Ω) = ∫_Ω φ^n dx`. -/
theorem conformalMetric_volume {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hpos : ∀ x, 0 < φ x) :
    riemannianVolume n (conformalMetric n φ) Ω =
      ∫⁻ x in Ω, ENNReal.ofReal (φ x ^ n) ∂volume :=
 lintegral_congr fun x => by rw [gg_d (hpos x)]

/-- For positive continuous `φ` and bounded measurable `Ω`, `Vol_{φ² I_n}(Ω)` equals the finite
Bochner integral `ENNReal.ofReal (∫ x in Ω, φ x ^ n)`. -/
theorem conformalMetric_volume_eq_ofReal {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hcont : Continuous φ) (hpos : ∀ x, 0 < φ x)
    (hmeas : MeasurableSet Ω) (hbdd : Bornology.IsBounded Ω) :
    riemannianVolume n (conformalMetric n φ) Ω =
      ENNReal.ofReal (∫ x in Ω, φ x ^ n ∂volume) := by
 let _:=hmeas;exact conformalMetric_volume hpos▸(ofReal_integral_eq_lintegral_ofReal
  (((hcont.pow n).continuousOn.integrableOn_compact hbdd.isCompact_closure).mono_set
   subset_closure) (ae_of_all _ fun x=>pow_nonneg (hpos x).le n)).symm

/-- Any continuous uniformly elliptic Riemannian metric on `ℝ^n` induces a genuine complete metric
`riemannianDist n g`, uniformly bi-Lipschitz equivalent to the standard Euclidean distance. -/
theorem riemannianDist_biLipschitz_and_complete {n : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ} {c₁ c₂ : ℝ}
    (hc₁ : 0 < c₁) (hc : c₁ ≤ c₂)
    (hcont : ∀ i j : Fin n, Continuous fun x => g x i j)
    (hell : ∀ x v : EuclideanSpace ℝ (Fin n),
      c₁ * ‖v‖ ^ 2 ≤ dotProduct v.ofLp ((g x).mulVec v.ofLp) ∧
      dotProduct v.ofLp ((g x).mulVec v.ofLp) ≤ c₂ * ‖v‖ ^ 2) :
    (∀ x y, Real.sqrt c₁ * dist x y ≤ riemannianDist n g x y ∧
      riemannianDist n g x y ≤ Real.sqrt c₂ * dist x y) ∧
    (∀ x y, riemannianDist n g x y = riemannianDist n g y x) ∧
    (∀ x y z, riemannianDist n g x z ≤ riemannianDist n g x y + riemannianDist n g y z) ∧
    (∀ x y, riemannianDist n g x y = 0 ↔ x = y) ∧
    ∀ u : ℕ → EuclideanSpace ℝ (Fin n),
      (∀ ε > 0, ∃ N : ℕ, ∀ p ≥ N, ∀ q ≥ N, riemannianDist n g (u p) (u q) < ε) →
      ∃ x : EuclideanSpace ℝ (Fin n),
        Tendsto (fun k => riemannianDist n g (u k) x) atTop (nhds 0) := by
 let P (p:ℝ->gg_E n) t:=√(dotProduct (deriv p t).ofLp ((g (p t)).mulVec (deriv p t).ofLp))
 have C {p} (h:ContDiff ℝ 1 p):Continuous (P p):=by
  have _:=h.continuous_deriv le_rfl;have _:=h.continuous;unfold P dotProduct mulVec;fun_prop
 have O:=sqrt_pos.mpr hc₁;let D:=riemannianDist n g;let K:=riemannianCurveLength n g
 have I {u:ℝ->ℝ} (h:Continuous u):=h.intervalIntegrable (μ:=volume) 0 1
 have L p:K p=∫ t in (0:ℝ)..1,P p t:=by
  change (∫ t in Set.Icc 0 1,_)=_
  rw[integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo,← integral_Icc_eq_integral_Ioo]
 let S x y:={s | ∃ p,ContDiff ℝ 1 p∧p 0=x∧p 1=y∧s=K p};have B x y:BddBelow (S x y):=⟨0,by
  rintro _ ⟨_,-,-,-,rfl⟩;exact setIntegral_nonneg measurableSet_Icc fun _ _=>by positivity⟩
 have o {c} (h:0≤c) (v:gg_E n):√c*‖v‖=√(c*‖v‖^2):=by
  rw[sqrt_mul h,sqrt_sq (norm_nonneg _)]
 have G x y:∃ s∈S x y,s≤√c₂*dist x y:=by
  let p (t:ℝ):=x+t•(y-x);have h:ContDiff ℝ 1 p:=by fun_prop
  exact⟨_,⟨p,h,by simp[p],by simp[p],rfl⟩,(L p).symm▸(integral_mono_on zero_le_one
   (I (C h)) intervalIntegrable_const fun t _=>show _≤_*dist x y by
    dsimp only[P];rw[(((hasDerivAt_id' t).smul_const _).const_add x).deriv,one_smul,
     dist_eq_norm',o (hc₁.trans_le hc).le];exact sqrt_le_sqrt (hell _ _).2).trans_eq
   (by simp)⟩
 have ne x y:(S x y).Nonempty:=let ⟨s,h,_⟩:=G x y;⟨s,h⟩
 have A x y:√c₁*dist x y≤D x y∧D x y≤√c₂*dist x y:=⟨le_csInf (ne x y) (by
  rintro _ ⟨p,h,rfl,rfl,rfl⟩;have d:=h.continuous_deriv le_rfl;change _≤K p;rw[L]
  refine ((mul_le_mul_of_nonneg_left ?_ O.le).trans_eq
   (intervalIntegral.integral_const_mul _ _).symm).trans (integral_mono_on zero_le_one
    (I (d.norm.const_mul _)) (I (C h)) fun _ _ =>
     (o hc₁.le _).trans_le (sqrt_le_sqrt (hell _ _).1))
  rw[dist_eq_norm',← integral_deriv_eq_sub (fun t _=>h.differentiable one_ne_zero t)
   (d.intervalIntegrable 0 1)];exact norm_integral_le_integral_norm zero_le_one),
  let ⟨_,h,l⟩:=G x y;(csInf_le (B x y) h).trans l⟩
 have M {p r:ℝ->gg_E n} {w:ℝ->ℝ} (hr:ContDiff ℝ 1 r) (hw:ContDiff ℝ 1 w) {t}
   (e:p =ᶠ[𝓝 t] r∘w):P p t=|deriv w t| * P r (w t):=by
  dsimp only[P];rw[e.self_of_nhds,e.deriv_eq.trans (((hr.differentiable one_ne_zero
   _).hasDerivAt.scomp t (hw.differentiable one_ne_zero t).hasDerivAt).deriv)]
  change √(dotProduct (deriv w t•_) ((g _).mulVec (deriv w t•_)))=_
  simp[mulVec_smul,← mul_assoc,← sq,sqrt_mul (sq_nonneg _),sqrt_sq_eq_abs]
 have Q x y:S x y⊆S y x:=by
  rintro _ ⟨p,h,a,b,rfl⟩;let u (t:ℝ):=1-t;have c:ContDiff ℝ 1 u:=by fun_prop
  refine⟨p∘u,h.comp c,by simp[u,b],by simp[u,a],by
   rw[L,L,show (∫ t in (0:ℝ)..1,P p t)=∫ t in (0:ℝ)..1,P p (u t) by simp[u]]
   exact congrArg (∫ t in (0:ℝ)..1, · t) (funext fun t=>show P p (u t)=P (p∘u) t by
    rw[M (p:=p∘u) h c (.refl _ _),show deriv u t=-1 by simp[u]];simp)⟩
 refine⟨A,fun x y=>congrArg sInf ((Q x y).antisymm (Q y x)),
  fun x y z=>le_of_forall_pos_le_add fun e he=>?_,
  fun x y=>⟨fun h=>dist_le_zero.mp (nonpos_of_mul_nonpos_right (h▸(A x y).1) O),
    fun h=>h▸le_antisymm (by simpa using (A x x).2) (by simpa using (A x x).1)⟩,
  fun u Z=>?_⟩
 · have lt a b:=exists_lt_of_csInf_lt (ne a b) (lt_add_of_pos_right _ (half_pos he))
   obtain⟨_,⟨p,X,a0,a1,rfl⟩,lp⟩:=lt x y;obtain⟨_,⟨q,Y,b0,b1,rfl⟩,mq⟩:=lt y z
   let w c (t:ℝ):=smoothTransition (2*(t-c));have _:=smoothTransition.contDiff (n:=1)
   have W c:ContDiff ℝ 1 (w c):=by fun_prop
   have i c t (h:t≤c):w c t=0:=smoothTransition.zero_of_nonpos (by linarith)
   have d c t (h:c+1/2≤t):w c t=1:=smoothTransition.one_of_one_le (by linarith)
   let f t:=p (w 0 t)+q (w (1/2) t)-y;have F:ContDiff ℝ 1 f:=by fun_prop
   have R {r} (h:ContDiff ℝ 1 r) (c:ℝ) (ef:∀ t∈Set.Ioo c (c+1/2),f t=r (w c t)) :
     (∫ t in c..c+1/2,P f t)=K r:=by
    have E:c≤c+1/2:=by linarith
    rw[L,show (∫ t in (0:ℝ)..1,P r t)=∫ t in w c c..w c (c+1/2),P r t by
      rw[i c c le_rfl,d c _ le_rfl],← integral_comp_mul_deriv
      (fun t _=>((W c).differentiable one_ne_zero t).hasDerivAt)
      ((W c).continuous_deriv le_rfl).continuousOn (C h),integral_of_le E,
     integral_of_le E,integral_Ioc_eq_integral_Ioo,integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo fun t m=>(M h (W c) (gg_w isOpen_Ioo m
     ef)).trans (by rw[abs_of_nonneg (show Monotone (w c) from smoothTransition.monotone.comp
      fun _ _ l=>by linarith).deriv_nonneg,mul_comm];rfl)
   have U:=R X 0 fun t m=>by
    dsimp only[f];rw[i (1/2) t (by linarith[m.2]),b0,add_sub_cancel_right]
   have V:=R Y (1/2) fun t m=>by
    dsimp only[f];rw[d 0 t (by linarith[m.1]),a1,add_sub_cancel_left]
   norm_num at U V;have J:K f≤D x y+D y z+e:=by
    have s:=(L f).trans ((integral_add_adjacent_intervals ((C F).intervalIntegrable 0
     (1/2)) ((C F).intervalIntegrable (1/2) 1)).symm.trans (congrArg₂ (·+·) U V))
    dsimp only[D,K] at s lp mq ⊢
    linarith[show sInf (S x y)=riemannianDist n g x y from rfl,
     show sInf (S y z)=riemannianDist n g y z from rfl]
   exact (csInf_le (B x z) ⟨f,F,
    by simp only[f,i 0 0 le_rfl,i (1/2) 0 (by norm_num),a0,b0,add_sub_cancel_right],
    by simp only[f,d 0 1 (by norm_num),d (1/2) 1 (by norm_num),a1,b1,
     add_sub_cancel_left],rfl⟩).trans J
 · obtain⟨x,hx⟩:=cauchySeq_tendsto_of_complete (cauchySeq_iff.mpr fun e he =>
    let ⟨N,h⟩:=Z _ (mul_pos O he)
    ⟨N,fun p a q b=>lt_of_mul_lt_mul_left ((A _ _).1.trans_lt (h p a q b)) O.le⟩)
   exact⟨x,squeeze_zero (fun _=>(mul_nonneg O.le dist_nonneg).trans (A _ _).1)
    (fun _=>(A _ _).2) (by simpa using (tendsto_iff_dist_tendsto_zero.mp hx).const_mul _)⟩

/-- Superadditivity of relative Riemannian De Giorgi perimeter on pairwise disjoint open subsets. -/
theorem riemannianRelativePerimeter_sum_le {n : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {Ω U : Set (EuclideanSpace ℝ (Fin n))} {ι : Type*} (s : Finset ι)
    (V : ι → Set (EuclideanSpace ℝ (Fin n)))
    (hVU : ∀ i ∈ s, V i ⊆ U) (hdisj : (s : Set ι).PairwiseDisjoint V) :
    (∑ i ∈ s, riemannianRelativePerimeter n g Ω (V i)) ≤
      riemannianRelativePerimeter n g Ω U := by
 let S (X:gg_E n->gg_E n) y:=√(g y).det•X y;let F X:=∫ x in Ω,gg_D (S X) x
 let R:=riemannianRelativePerimeter n g Ω
 have O {K L} (h:K⊆L) {X} (c:IsRiemannianSubunitFieldOn n g K X) : .ofReal (F X)≤R L :=
  le_iSup₂_of_le X ⟨c.1,c.2.1,c.2.2.1.trans h,c.2.2.2⟩ le_rfl
 induction s using cons_induction generalizing U with
 | empty=>simp
 | cons a s ha ih =>
  let B:=⋃ i∈s,V i;have A:=mem_cons_self a s (h:=ha);rw[sum_cons]
  refine (add_le_add_right (ih (fun _=>subset_biUnion_of_mem)
   (hdisj.subset (coe_subset.mpr (subset_cons ha)))) _).trans ?_
  have H:B⊆U:=iUnion₂_subset fun _ h=>hVU _ (mem_cons_of_mem h)
  let T W:={X // IsRiemannianSubunitFieldOn n g W X}
  have _ W:Nonempty (T W):=⟨⟨0,contDiff_const, .zero,by simp,by simp⟩⟩
  have E W:riemannianRelativePerimeter n g Ω W=⨆ X:T W, .ofReal (F X.1):=iSup_subtype'
  rw[E (V a),E,iSup_add];refine iSup_le fun⟨X,C⟩=>?_
  rw[add_iSup];refine iSup_le fun⟨Y,G⟩=>?_
  by_cases u:F X≤0;· simpa[ofReal_of_nonpos u] using O H G
  by_cases v:F Y≤0;· simpa[ofReal_of_nonpos v] using O (hVU a A) C
  have J:=Set.disjoint_left.mp ((disjoint_iUnion₂_right.mpr fun i (h:i∈s)=>hdisj A
   (mem_cons_of_mem h) fun e=>ha (e▸h)).mono C.2.2.1 G.2.2.1)
  have b (M N:gg_E n->gg_E n) {x} (h:x∉tsupport N) :
    gg_D (S (M+N)) x=gg_D (S M) x+gg_D (S N) x:=by
   have c {p}:=gg_w (p:=p) (isClosed_tsupport N).isOpen_compl h
   simp[euclideanDivergence,EventuallyEq.fderiv_eq (c fun y q=>show S (M+N) y=S M y by
    simp[S,gg_z q]),EventuallyEq.fderiv_eq (c fun y q=>show S N y=0 by simp[S,gg_z q])]
  have p:=not_le.mp u;have q:=not_le.mp v
  rw[← ofReal_add p.le q.le,← integral_add (.of_integral_ne_zero p.ne')
   (.of_integral_ne_zero q.ne'),← show F (X+Y)=_ from congrArg (∫ x in Ω, · x)
    (funext fun x=>(em (x∈tsupport X)).elim (fun h=>b X Y (J h))
     fun h=>by simpa[add_comm] using b Y X h)]
  exact O .rfl ⟨C.1.add G.1,C.2.1.add G.2.1,(tsupport_add _ _).trans (union_subset
   (C.2.2.1.trans (hVU a A)) (G.2.2.1.trans H)),fun x=>(em (x∈tsupport X)).elim
   (fun h=>by simp[gg_z (J h),C.2.2.2 x]) fun h=>by simp[gg_z h,G.2.2.2 x]⟩

/-- Conformal calibration pairing: for any `Z ∈ C_c^∞(U, ℝ^n)` with `‖Z(x)‖ ≤ φ(x)^{n - 1}`,
the divergence integral `∫_Ω div Z` is bounded above by `Per_{φ² I_n}(Ω; U)`. -/
theorem conformal_div_pairing_le_relativePerimeter {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} {Ω U : Set (EuclideanSpace ℝ (Fin n))}
    (Z : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hφ : ContDiff ℝ ∞ φ) (hpos : ∀ x, 0 < φ x)
    (hZ : ContDiff ℝ ∞ Z) (hsupp : HasCompactSupport Z) (htsupp : tsupport Z ⊆ U)
    (hnorm : ∀ x, ‖Z x‖ ≤ φ x ^ (n - 1)) :
    ENNReal.ofReal (∫ x in Ω, euclideanDivergence n Z x ∂volume) ≤
      riemannianRelativePerimeter n (conformalMetric n φ) Ω U := by
 let X y:=(φ y^n)⁻¹•Z y;have p y:=pow_pos (hpos y) n;have E x (e:Z x=0):X x=0:=by simp[X,e]
 refine le_iSup₂_of_le X ⟨((hφ.pow n).inv fun y=>(p y).ne').smul hZ,gg_q hsupp E,
  gg_s htsupp E,fun x=>?_⟩
  (by simp_rw[gg_d (hpos _),X,smul_smul,mul_inv_cancel₀ (p _).ne',one_smul];rfl)
 rw[gg_c];rcases n with _ | m;· simp[Subsingleton.elim (X x) 0]
 simpa[mul_pow] using pow_le_one₀ (n:=2) (mul_nonneg (hpos x).le (norm_nonneg (X x))) (by
  rw[norm_smul,norm_eq_abs,abs_inv,abs_of_pos (p x),mul_left_comm,inv_mul_le_iff₀ (p x),
   mul_one,pow_succ'];exact mul_le_mul_of_nonneg_left (hnorm x) (hpos x).le)

/-- Lower bound `c^{n - 1} Per_eucl(Ω; U) ≤ Per_{φ² I_n}(Ω; U)` when `φ ≥ c > 0` on `U`. -/
theorem conformal_relativePerimeter_ge_mul_euclidean {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} {Ω U : Set (EuclideanSpace ℝ (Fin n))} {c : ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hpos : ∀ x, 0 < φ x) (hc : 0 < c) (hlow : ∀ x ∈ U, c ≤ φ x) :
    ENNReal.ofReal (c ^ (n - 1)) *
        riemannianRelativePerimeter n (conformalMetric n (fun _ => 1)) Ω U ≤
      riemannianRelativePerimeter n (conformalMetric n φ) Ω U := by
 let k:=c^(n-1);have A:0≤k:=pow_nonneg hc.le _
 simp_rw[riemannianRelativePerimeter,mul_iSup];refine iSup₂_le fun X B=>?_
 let Z:=k•X;simp_rw[gg_d (f:=fun _=>1) zero_lt_one,one_pow,one_smul]
 rw[← ofReal_mul A,← MeasureTheory.integral_const_mul,congrArg (∫ x in Ω, · x) (funext
  fun x=>show _=gg_D Z x by unfold gg_D euclideanDivergence;rw[((B.1.differentiable
   (by simp) x).hasFDerivAt.const_smul k).fderiv,mul_sum];rfl)]
 have E x (e:X x=0):Z x=0:=by simp[Z,e]
 exact conformal_div_pairing_le_relativePerimeter Z hφ hpos (show _ from B.1.const_smul k)
  (gg_q B.2.1 E) (gg_s B.2.2.1 E) fun x =>
  (em (x∈tsupport X)).elim (fun h=>by
   have q:=B.2.2.2 x;rw[gg_c,one_pow,one_mul] at q
   simpa[Z,norm_smul,abs_of_nonneg A] using (mul_le_of_le_one_right A ((sq_le_one_iff₀
    (norm_nonneg _)).mp q)).trans (pow_le_pow_left₀ hc.le (hlow x (B.2.2.1 h)) _))
   fun h=>by simp[Z,gg_z h,pow_nonneg (hpos x).le]

/-- Parametric area formula for normalized Euclidean `(n - 1)`-Hausdorff measure along an injective
`C¹` immersion `Φ : W → ℝ^n` on an open subset `W ⊆ ℝ^{n - 1}`. -/
theorem lintegral_euclideanHausdorffMeasure_openEmbedding {n : ℕ} (hn : 1 ≤ n)
    {W : Set (EuclideanSpace ℝ (Fin (n - 1)))} (hW : IsOpen W)
    {Φ : EuclideanSpace ℝ (Fin (n - 1)) → EuclideanSpace ℝ (Fin n)}
    (hC1 : ContDiffOn ℝ 1 Φ W) (hInj : InjOn Φ W)
    (hImm : ∀ u ∈ W, Function.Injective (fderiv ℝ Φ u))
    (h : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) :
    ∫⁻ x in Φ '' W, h x ∂(Measure.euclideanHausdorffMeasure (n - 1)) =
      ∫⁻ u in W, h (Φ u) * ENNReal.ofReal (Real.sqrt (Matrix.det fun a b : Fin (n - 1) =>
        inner ℝ (fderiv ℝ Φ u (EuclideanSpace.single a 1))
          (fderiv ℝ Φ u (EuclideanSpace.single b 1)))) ∂volume := by
 let _:=hn;let m:=n-1;let D u:=(fderiv ℝ Φ u).toLinearMap;let J u:=(D u).normDet
 have N:=hW.measurableSet;have nd u:J u=√(det fun a b:Fin m =>
   inner ℝ (fderiv ℝ Φ u (gg_u a)) (fderiv ℝ Φ u (gg_u b))):=by
  rw[show J u=√(J u^2) from (sqrt_sq (D u).normDet_nonneg).symm,
   show J u^2=_ from (D u).normDet_sq_eq_det_gram (basisFun _ ℝ)];congr 2;ext
  simp[gram,D]
 have L:ContinuousOn J W:=by
  have cf:=hC1.continuousOn_fderiv_of_isOpen hW le_rfl;rw[funext nd]
  refine continuous_sqrt.comp_continuousOn (by
   simp_rw[det_apply (M:=fun a b:Fin m=>inner ℝ (fderiv ℝ Φ _ (gg_u a)) _)]
   exact continuousOn_finsetSum _ fun _ _ =>
    (continuousOn_finsetProd _ fun _ _=>(cf.clm_apply continuousOn_const).inner
     (cf.clm_apply continuousOn_const)).const_smul _)
 have fc (f g:gg_E m->gg_E n) {T} (q:NNReal) (hg:InjOn g T)
   (hd:∀ u∈T,∀ v∈T,‖f u-f v‖≤q*‖g u-g v‖) :
   μHE[m] (f '' T)≤(q:ℝ≥0∞)^m*μHE[m] (g '' T):=by
  let k z:=f (Function.invFunOn g T z);have iv:=hg.leftInvOn_invFunOn
  rw[show f '' T=k '' (g '' T) by
   rw[← image_comp];exact image_congr fun _ p=>by dsimp only[k,(·∘·)];rw[iv p]]
  simpa[ENNReal.rpow_natCast,Measure.euclideanHausdorffMeasure_def,mul_left_comm] using
   mul_le_mul_right ((LipschitzOnWith.of_dist_le_mul (K:=q) (s:=g '' T) (f:=k) (by
    rintro _ ⟨u,a,rfl⟩ _ ⟨v,b,rfl⟩;simpa[k,iv a,iv b,dist_eq_norm] using hd u a v b)
    ).hausdorffMeasure_image_le m.cast_nonneg) (volume.addHaarScalarFactor _:ℝ≥0∞)
 have E:=hC1.continuousOn.measurableEmbedding N hInj
 have O:=MeasurableEmbedding.subtype_coe N;let R u:=ENNReal.ofReal (J u)
 have ai {S} (Z:MeasurableSet S) (G:S⊆W):μHE[m] (Φ '' S)=∫⁻ u in S,R u:=by
  rcases S.eq_empty_or_nonempty with rfl | ⟨o,ho⟩;· simp
  let P (q:NNReal) T:=μHE[m] (Φ '' T)≤(q:ℝ≥0∞)^(m+1)*(∫⁻ v in T,R v) ∧
   (∫⁻ v in T,R v)≤(q:ℝ≥0∞)^(m+1)*μHE[m] (Φ '' T)
  have gl {q:NNReal} (l:1<(q:ℝ)):P q S:=by
   let j:ℝ:=q;have I:0<j:=zero_lt_one.trans l;have q1:=mul_inv_cancel₀ I.ne'
   have Q:=inv_lt_one_of_one_lt₀ l
   choose d hd using fun u:W=>show ∃ r > 0,∀ T,MeasurableSet T->T⊆ball u.1 r->P q T by
    let A:=D u.1;have kb:=LinearMap.ker_eq_bot.mpr (hImm u.1 u.2)
    obtain⟨K,c,hK⟩:=A.exists_antilipschitzWith kb;have k0:0<(K:ℝ):=c
    have Ap:=A.normDet_nonneg.lt_of_ne' fun e=>A.normDet_eq_zero_iff_ker_ne_bot.mp e kb
    have i:=hW.mem_nhds u.2
    obtain⟨a,ha,sa⟩:=eventually_nhds_iff_ball.mp (((hC1.contDiffAt i).hasStrictFDerivAt
     one_ne_zero).isLittleO.bound (div_pos (sub_pos.mpr Q) k0))
    obtain⟨r,hr,hb⟩:=eventually_nhds_iff_ball.mp (inter_mem (inter_mem (ball_mem_nhds _ ha)
     i) (((L _ u.2).continuousAt i) (Ioo_mem_nhds
     (mul_lt_of_lt_one_left Ap Q) (lt_mul_of_one_lt_left Ap l))))
    refine⟨r,hr,fun T H U=>?_⟩;have t {x} (X:x∈T):=hb _ (U X)
    have ap {x y} (X:x∈T) (Y:y∈T) :
      ‖Φ x - Φ y-A (x-y)‖≤(1-j⁻¹)*‖A (x-y)‖ :=
     ((sa (x,y) (mem_ball.mpr (max_lt (mem_ball.mp (t X).1.1)
      (mem_ball.mp (t Y).1.1)))).trans (mul_le_mul_of_nonneg_left
      (by simpa[dist_eq_norm,map_sub] using hK.le_mul_dist x y) (by positivity))).trans_eq
      (by rw[← mul_assoc,div_mul_cancel₀ _ k0.ne',map_sub])
    have B:μHE[m] (A '' T)=R u.1*volume T:=by
     simpa[finrank_euclideanSpace_fin] using
      A.euclideanHausdorffMeasure_image_eq_normDet_mul_volume T
    refine⟨(fc Φ A q (hImm _ u.2).injOn fun x X y Y=>by
      rw[← map_sub];nlinarith only [ap X Y,I,q1,sq_nonneg (j-1),norm_nonneg (A (x-y)),
       norm_sub_norm_le (Φ x - Φ y) (A (x-y))]).trans ?_,
     ((setLIntegral_mono' H fun _ v=>ofReal_le_ofReal (t v).2.2.le).trans_eq
      (setLIntegral_const T _)).trans ?_⟩
    · rw[B,show R u.1=q* .ofReal (j⁻¹*J u.1) by
       rw[← ofReal_coe_nnreal,← ofReal_mul I.le,← mul_assoc,q1,one_mul],pow_succ,
       mul_assoc,← mul_assoc,← setLIntegral_const]
      exact mul_le_mul_right (setLIntegral_mono' H fun _ v=>ofReal_le_ofReal (t v).2.1.le)
       ((q:ℝ≥0∞)^m*q)
    · rw[ofReal_mul I.le,ofReal_coe_nnreal,mul_assoc,← B,pow_succ',mul_assoc]
      gcongr;exact fc A Φ q (hInj.mono fun _ w=>(t w).1.2) fun x X y Y=>by
       rw[← map_sub,← inv_mul_le_iff₀ I];linarith[ap X Y,
        norm_sub_norm_le (A (x-y)) (Φ x - Φ y),norm_sub_rev (Φ x - Φ y) (A (x-y))]
   obtain⟨C,c,V⟩:=TopologicalSpace.isOpen_iUnion_countable
    (fun u:W=>ball u.1 (d u)) fun _=>isOpen_ball
   have mc {x} (p:x∈S):x∈⋃ u∈C,ball u.1 (d u) :=
    V▸mem_iUnion.mpr ⟨⟨x,G p⟩,mem_ball_self (hd _).1⟩
   obtain⟨g,rfl⟩:=c.exists_eq_range (let ⟨u,p,_⟩:=mem_iUnion₂.mp (mc ho);⟨u,p⟩)
   let B k:=ball (g k).1 (d (g k));let T k:=S∩disjointed B k
   have F k:=Z.inter ((MeasurableSet.disjointed (f:=B) fun _=>measurableSet_ball) k)
   have td:Pairwise (Function.onFun Disjoint T):=
    (disjoint_disjointed B).mono fun _ _ s=>s.mono inter_subset_right inter_subset_right
   have hk k:=(hd (g k)).2 _ (F k) (inter_subset_right.trans (disjointed_subset B k))
   have z k:T k⊆W:=inter_subset_left.trans G
   dsimp only[P];rw[show S=⋃ k,T k by rw[← inter_iUnion,iUnion_disjointed,
      inter_eq_self_of_subset_left fun _ x=>by simpa[B] using mc x],image_iUnion,
    measure_iUnion (fun _ _ s=>(td s).image hInj (z _) (z _)) fun k =>
     (show Φ '' T k=W.domRestrict Φ '' ((↑) ⁻¹' T k) by ext;exact
      ⟨fun⟨u,p,e⟩=>⟨⟨u,z k p⟩,p,e⟩,fun⟨u,p,e⟩=>⟨u,p,e⟩⟩) ▸
     E.measurableSet_image.mpr (measurable_subtype_coe (F k)),
    lintegral_iUnion F td,← ENNReal.tsum_mul_left,← ENNReal.tsum_mul_left]
   exact⟨ENNReal.tsum_le_tsum fun k=>(hk k).1,ENNReal.tsum_le_tsum fun k=>(hk k).2⟩
  have lm {a b:ℝ≥0∞} (p:∀ q:NNReal,1<(q:ℝ)->a≤(q:ℝ≥0∞)^(m+1)*b):a≤b :=
   (eq_or_ne b ⊤).elim (fun e=>by simp[e]) fun hb=>ge_of_tendsto' (x:=atTop)
    (f:=fun k:ℕ=>((1+(k+1:NNReal)⁻¹:NNReal):ℝ≥0∞)^(m+1)*b) (by
     simpa[← ofReal_coe_nnreal] using ENNReal.Tendsto.mul_const
      ((ENNReal.continuous_pow (m+1)).continuousAt.tendsto.comp (tendsto_ofReal
       ((tendsto_const_nhds (x:=1)).add tendsto_one_div_add_atTop_nhds_zero_nat))) (.inr hb))
    fun _=>p _ (by push_cast;exact lt_add_of_pos_right 1 (by positivity))
  exact (lm fun _ q=>(gl q).1).antisymm (lm fun _ q=>(gl q).2)
 rw[← show Measure.map (W.domRestrict Φ) (.comap (↑) (volume.withDensity R)) =
   μHE[m].restrict (Φ '' W) from Measure.ext fun t ht=>by
    let M {s}:=O.measurableSet_image (s:=s).mpr;have d:=hC1.continuousOn.domRestrict.measurable ht
    rw[E.map_apply,Measure.restrict_apply ht,Measure.comap_apply _ Subtype.coe_injective
     (fun _=>M) _ d,withDensity_apply _ (M d),← ai (M d) (by simp)]
    exact congrArg _ (Set.ext fun _=>⟨by rintro⟨_,⟨u,m,rfl⟩,rfl⟩;exact⟨m,u.1,u.2,rfl⟩,
     by rintro⟨m,x,w,rfl⟩;exact⟨x,⟨⟨x,w⟩,m,rfl⟩,rfl⟩⟩),
  E.lintegral_map,show (fun u:W=>h (W.domRestrict Φ u))=fun u=>(h∘Φ) u.1 from rfl,
  ← O.lintegral_map,map_comap_subtype_coe N,show R=ENNReal.ofReal∘J from rfl,
  setLIntegral_withDensity_eq_setLIntegral_mul_non_measurable₀ _
   ((continuous_ofReal.comp_continuousOn L).aemeasurable N) _ N
   (ae_of_all _ fun _=>ofReal_lt_top)]
 exact lintegral_congr fun u=>(mul_comm _ _).trans (congrArg (h (Φ u)* .ofReal ·) (nd u))

private theorem gg_A {m} {V} (hV : IsOpen V) {f : gg_E m -> ℝ} (hf : ContDiff ℝ 2 f)
  (h : gg_E (m + 1) -> ℝ≥0∞) :
  ∫⁻ y in gg_F f '' V, h y ∂μHE[m] = ∫⁻ u in V, h (gg_F f u) * .ofReal √(1 + ‖gg_g f u‖ ^ 2) := by
 have D u:fderiv ℝ (gg_F f) u=_:=(gg_J.hasFDerivAt.comp u
  ((hasFDerivAt_id u).prodMk (hf.differentiable (by simp) u).hasFDerivAt)).fderiv
 refine (lintegral_euclideanHausdorffMeasure_openEmbedding (Nat.le_add_left 1 m) hV
  (gg_J.contDiff.comp (contDiff_id.prodMk (hf.of_le (by simp)))).contDiffOn
  (fun _ _ _ _ e=>by simpa[gg_a] using congrArg gg_I e) (fun u _ _ _ e=>by
   change fderiv ℝ (gg_F f) u _=fderiv ℝ (gg_F f) u _ at e
   rw[D] at e;simpa[gg_a] using congrArg gg_I e) h).trans
  (setLIntegral_congr_fun hV.measurableSet fun u _=>?_)
 let v:=(gg_g f u).ofLp;refine congrArg (fun t=>h _* .ofReal √t)
  ((congrArg Matrix.det (Matrix.ext fun i j=>?_)).trans (show _=1+‖gg_g f u‖^2 by
   rw[det_one_add_replicateCol_mul_replicateRow (ι:=Unit) v v,norm_sq_eq]
   simp[v,dotProduct,sq]))
 change inner ℝ (fderiv ℝ (gg_F f) u _) (fderiv ℝ (gg_F f) u _) =
  (1+replicateCol Unit v*replicateRow Unit v:Matrix _ _ ℝ) i j
 simp only[D,ContinuousLinearMap.comp_apply,ContinuousLinearMap.prod_apply,id_apply,gg_k,
  Matrix.add_apply,one_apply,mul_apply];by_cases e:i=j <;> simp[v,inner_single_left,e,gg_g]

private theorem gg_C {m} {f : gg_E m -> ℝ} (h : ContDiff ℝ 2 f) :
  ContDiff ℝ 1 (gg_g f) ∧ Continuous fun u => √(1 + ‖gg_g f u‖ ^ 2) := by
 have c:ContDiff ℝ 1 (gg_g f):=contDiff_euclidean.mpr fun a=>
  (apply ℝ ℝ (gg_u a)).contDiff.comp (h.fderiv_right (m:=1) le_rfl)
 have:=c.continuous;exact⟨c,continuous_sqrt.comp (by fun_prop)⟩

private theorem gg_B {m} (o : gg_E m) (r : ℝ) {f} (hf : ContDiff ℝ 2 f) :
  μHE[m] (gg_F f '' ball o r) < ⊤ := by
 obtain⟨M,N⟩:=(isCompact_closedBall o r).exists_bound_of_continuousOn (gg_C hf).2.continuousOn
 rw[← setLIntegral_one,gg_A isOpen_ball hf _]
 refine ((setLIntegral_mono' measurableSet_ball fun u m=>?_).trans_eq
  (setLIntegral_const _ (.ofReal M))).trans_lt (mul_lt_top ofReal_lt_top measure_ball_lt_top)
 simpa using ofReal_le_ofReal ((le_abs_self _).trans (N u (ball_subset_closedBall m)))

private theorem gg_o {m} (o : gg_E m) (r a b : ℝ) {f} (hf : ContDiff ℝ 2 f) :
  IsOpen (gg_t o r a b f) := (isOpen_ball.preimage gg_I.continuous).inter (isOpen_Ioo.preimage
  ((proj (𝕜 := ℝ) _).continuous.sub (hf.continuous.comp gg_I.continuous)))

private theorem gg_M {m} {o : gg_E m} {r d : ℝ} (hd : 0 < d)
  {L : gg_E (m + 1) ≃ₗᵢ[ℝ] gg_E (m + 1)} {f P}
  (h : ∀ z ∈ L.symm ⁻¹' gg_t o r (-d) d f, z ∈ P ↔ gg_l (L.symm z) = f (gg_I (L.symm z))) :
  L.symm ⁻¹' gg_t o r (-d) d f ∩ P = L '' (gg_F f '' ball o r) := by
 ext z;exact⟨fun⟨w,p⟩=>⟨_,⟨_,w.1,by rw[gg_F,← (h z w).mp p,gg_e]⟩,L.apply_symm_apply z⟩,
  by rintro⟨_,⟨u,m,rfl⟩,rfl⟩;have w:L (gg_F f u)∈L.symm ⁻¹' gg_t o r (-d) d f:=
      ⟨by simpa[gg_a],by simp[gg_a,gg_b,hd]⟩;exact⟨w,(h _ w).mpr (by simp[gg_a,gg_b])⟩⟩

/-- Every compact embedded smooth hypersurface in `ℝ^n` (`n ≥ 1`) has `n`-dimensional Lebesgue
measure zero. -/
theorem volume_eq_zero_of_hypersurface {n : ℕ} (hn : 1 ≤ n)
    {P : Set (EuclideanSpace ℝ (Fin n))} (hP : IsCompactEmbeddedHypersurface n P) :
    volume P = 0 := by
 obtain⟨m,rfl⟩:∃ m,n=m+1:=⟨_,(Nat.sub_add_cancel hn).symm⟩
 choose W A using fun x:P=>show ∃ W,IsOpen W∧x.1∈W∧volume (W∩P)=0 by
  obtain⟨L,o,r,d,g,-,C,-,B,D,E⟩:=gg_p x.2 (hP.2.2 x.1 x.2)
  refine⟨_,(gg_o o r _ _ D).preimage L.symm.continuous,B,?_⟩
  rw[gg_M C E,← euclideanHausdorffMeasure_eq_volume,L.isometry.euclideanHausdorffMeasure_image]
  exact (Measure.euclideanHausdorffMeasure_zero_or_top m.lt_succ_self _).resolve_right
   (gg_B o r D).ne
 obtain⟨s,F⟩:=hP.2.1.elim_finite_subcover W (fun x=>(A x).1) fun x p =>
  mem_iUnion.mpr ⟨⟨x,p⟩,(A _).2.1⟩
 exact measure_mono_null (t:=⋃ x∈s,W x∩P) (fun _ z=>let ⟨x,a,b⟩:=mem_iUnion₂.mp (F z)
  mem_iUnion₂.mpr ⟨x,a,b,z⟩)
  ((measure_biUnion_null_iff s.countable_toSet).mpr fun x _=>(A x).2.2)

private theorem gg_P {m} (i : Fin (m + 1)) {f : gg_E (m + 1) -> ℝ} (hf : Integrable f) :
  ∫ y, f y = ∫ v : Fin m -> ℝ, ∫ s : ℝ, f (.toLp 2 (i.insertNth s v)) := by
 let e:=(MeasurableEquiv.piFinSuccAbove (fun _=>ℝ) i).symm.trans (.toLp 2 _)
 have p:MeasurePreserving e:=(volume_preserving_piFinSuccAbove (fun _=>ℝ) i).symm.trans
  (volume_preserving_symm_measurableEquiv_toLp _).symm
 exact (p.integral_comp' f).symm.trans
  (integral_prod_symm (f∘e) ((p.integrable_comp_emb e.measurableEmbedding).mpr hf))

private theorem gg_Q {d} {Z : gg_E d -> gg_E d} (hZ : ContDiff ℝ 1 Z)
  (hs : HasCompactSupport Z) : Integrable (gg_D Z) := by
 have cf:=hZ.continuous_fderiv one_ne_zero;exact (continuous_finsetSum _ fun j _=>
  (EuclideanSpace.proj j).continuous.comp
   (cf.clm_apply continuous_const)).integrable_of_hasCompactSupport
  (gg_K hs fun _=>gg_r)

private theorem gg_H {m} {W : gg_E (m + 1) -> gg_E (m + 1)} (O : ContDiff ℝ 1 W)
  (S : HasCompactSupport W) (c : ℝ) :
  ∫ y in {y | c < gg_l y}, gg_D W y = -∫ u, gg_l (W (gg_J (u, c))) := by
 obtain⟨r,A⟩:=S.isBounded.subset_ball 0;let R:=|c|+|r|
 let p i y:=(fderiv ℝ W y (gg_u i)).ofLp i;let H:={y:gg_E (m+1) | c<gg_l y}
 let E (i:Fin (m+1)) v s:gg_E (m+1):= .toLp 2 (i.insertNth s v)
 have C i:Continuous (p i):=(EuclideanSpace.proj i).continuous.comp
  ((O.continuous_fderiv one_ne_zero).clm_apply continuous_const)
 have B {i v t} (h:R≤|t|):E i v t∉tsupport W:=fun q=>(mem_ball_zero_iff.mp
  (A q)).not_ge ((by linarith[le_abs_self r,abs_nonneg c]:r≤|t|).trans
   (by simpa[E] using PiLp.norm_apply_le (E i v t) i))
 have F i v {a} (D:a≤R):∫ s in Ioi a,p i (E i v s)=-(W (E i v a)).ofLp i:=by
  have L:E i v=fun s=>E i v 0+s•gg_u i:=funext fun _=>PiLp.ext
   (i.succAboveCases (by simp[E]) fun _=>by simp[E,Fin.succAbove_ne])
  have G t:HasDerivAt (E i v) (gg_u i) t:=L▸by
   simpa using ((hasDerivAt_id' t).smul_const (gg_u i)).const_add (E i v 0)
  rw[setIntegral_congr_fun measurableSet_Ioi fun t _=>(em (t≤R)).elim
    (fun h=>(indicator_of_mem (s:=Iic R) h fun s=>p i (E i v s)).symm) fun h=>by
     rw[indicator_of_notMem (s:=Iic R) h]
     simp[p,gg_f (B (t:=t) (by linarith[le_abs_self t]))],
   setIntegral_indicator measurableSet_Iic,Ioi_inter_Iic,← integral_of_le D]
  refine (integral_eq_sub_of_hasDerivAt (f:=fun s=>(W (E i v s)).ofLp i) (fun t _ =>
   ((proj (𝕜:=ℝ) i).hasFDerivAt.comp (E i v t)
    (O.differentiable one_ne_zero _).hasFDerivAt).comp_hasDerivAt t (G t))
   (((C i).comp (show Continuous (E i v) by rw[L];fun_prop)).intervalIntegrable _ _)).trans ?_
  simp[gg_z (B (le_abs_self R))]
 have M:MeasurableSet H:=(isOpen_lt continuous_const (proj (𝕜:=ℝ) _).continuous).measurableSet
 have I i:=((C i).integrable_of_hasCompactSupport (μ:=volume)
  (gg_K S fun _ n=>by simp[p,gg_f n])).indicator M
 have J i:∫ y in H,p i y=∫ v,∫ s,H.indicator (p i) (E i v s) :=
  (MeasureTheory.integral_indicator M).symm.trans (gg_P i (I i))
 rw[show gg_D W=fun y=>∑ i,p i y from rfl,integral_finsetSum _ fun i _ =>
  (integrable_indicator_iff M).mp (I i),Fin.sum_univ_castSucc,sum_eq_zero fun j _ =>
   (J j.castSucc).trans (integral_eq_zero_of_ae (ae_of_all _ fun v=>by
    have e s:E j.castSucc v s∈H↔E j.castSucc v 0∈H:=by
     simp[H,E,gg_l,Fin.insertNth_apply_above j.castSucc_lt_last]
    by_cases h:E j.castSucc v 0∈H
    · simp_rw[indicator_of_mem ((e _).mpr h)]
      rw[← setIntegral_eq_integral_of_forall_compl_eq_zero (s:=Ioi (-R)) fun t l=>by
       simp[p,gg_f (B (t:=t) (by linarith[not_lt.mp (show ¬-R<t from l),neg_le_abs t]))],
       F _ _ (by linarith[abs_nonneg c,abs_nonneg r])]
      simp[gg_z (B (abs_neg R▸le_abs_self R))]
    · simp_rw[indicator_of_notMem (mt (e _).mp h)];exact integral_zero _ _)),zero_add,J]
 simp_rw[show ∀ v s,H.indicator (p (.last m)) (E (.last m) v s)=(Ioi c).indicator
   (p (.last m)∘E (.last m) v) s from fun _ s=>by by_cases h:c<s <;> simp[H,E,gg_l,h],
  MeasureTheory.integral_indicator measurableSet_Ioi,Function.comp_apply,
  fun v=>F (.last m) v (a:=c) (by linarith[le_abs_self c,abs_nonneg r]),
  MeasureTheory.integral_neg,E,gg_n]
 exact congrArg Neg.neg ((volume_preserving_symm_measurableEquiv_toLp (Fin m)).symm.integral_comp'
  fun u=>gg_l (W (gg_J (u,c))))

private theorem gg_L {m} {o : gg_E m} {r d : ℝ} {g : gg_E m -> ℝ} (J : ContDiff ℝ 2 g)
  {Z : gg_E (m + 1) -> gg_E (m + 1)} (hZ : ContDiff ℝ ∞ Z) (hs : HasCompactSupport Z)
  (V : tsupport Z ⊆ gg_t o r (-d) d g) : (∫ y in gg_t o r 0 d g, gg_D Z y) =
    ∫ u in ball o r, inner ℝ (Z (gg_F g u)) (gg_J (gg_g g u,-1)) := by
 have iC:=(gg_I (m:=m)).contDiff (n:=1);have o1:(1:WithTop ℕ∞)≤(⊤:ℕ∞):=by simp
 have gf:=(gg_C J).1;let e:gg_E (m+1):=gg_u (.last m);let Q y:=y+g (gg_I y)•e
 let G y:=gg_J (gg_g g (gg_I y),0);let Y y:=Z (Q y)-inner ℝ (Z (Q y)) (G y)•e
 have ie:gg_I e=0:=PiLp.ext fun k=>show e.ofLp _=0 by simp[e,k.castSucc_ne_last]
 have ip y:gg_I (Q y)=gg_I y:=by simp[Q,ie]
 have a:ContDiff ℝ 1 (g∘gg_I):=(J.of_le (by simp)).comp iC
 have D:ContDiff ℝ 1 (Z∘Q):=(hZ.of_le o1).comp (contDiff_id.add (a.smul contDiff_const))
 have Yc:ContDiff ℝ 1 Y:=D.sub ((D.inner ℝ
  (gg_J.contDiff.comp ((gf.comp iC).prodMk (contDiff_const (c:=(0:ℝ)))))).smul contDiff_const)
 have Ys:HasCompactSupport Y:=gg_K (hs.image (f:=fun z=>z-g (gg_I z)•e)
  (continuous_id.sub (a.continuous.smul continuous_const))) fun y n=>by
   simp[Y,gg_z (f:=Z) fun q=>n ⟨Q y,q,by simp[Q,ip]⟩]
 have dv y:gg_D Y y=gg_D Z (Q y):=by
  have p:=(hZ.differentiable (by simp) (Q y)).hasFDerivAt.comp y ((hasFDerivAt_id y).add
   (((J.differentiable (by simp) _).hasFDerivAt.comp y gg_I.hasFDerivAt).smul_const e))
  have dg:=gg_J.hasFDerivAt.comp y (((gf.differentiable one_ne_zero _).hasFDerivAt.comp y
   gg_I.hasFDerivAt).prodMk (hasFDerivAt_const 0 y))
  have b (j:Fin m):gg_I (gg_u j.castSucc)=gg_u j:=PiLp.ext fun _=>show (gg_u _).ofLp _=_ by simp
  have d:fderiv ℝ Y y=_:=(p.sub ((p.inner ℝ dg).smul_const e)).fderiv
  unfold gg_D euclideanDivergence;rw[d]
  simp[Fin.sum_univ_castSucc,ie,b,e,sum_add_distrib,inner_eq_star_dotProduct,dotProduct,gg_g,
   show gg_J ((0:gg_E m),(0:ℝ))=0 from map_zero gg_J];simp[gg_J]
 let H:={y:gg_E (m+1) | 0<gg_l y};have N:=(gg_o o r 0 d J).measurableSet
 have h {S} (mS:MeasurableSet S) {U} (c:ContDiff ℝ 1 U) s:(∫ y in S,gg_D U y)=_ :=
  (MeasureTheory.integral_indicator mS).symm.trans (gg_P (.last m) ((gg_Q c s).indicator mS))
 have b u s:Q (gg_J (u,s))=gg_J (u,g u+s):=by
  rw[← gg_e (Q _),ip,gg_a];simp[Q,e,gg_a,gg_b,add_comm]
 rw[h N (hZ.of_le o1) hs,show (∫ v,_)=∫ y in H,gg_D Y y by
   rw[h (S:=H) (isOpen_lt continuous_const (proj (𝕜:=ℝ) _).continuous).measurableSet Yc Ys]
   refine integral_congr_ae (ae_of_all _ fun v=>(integral_add_left_eq_self _
    (g (.toLp 2 v))).symm.trans (integral_congr_ae (ae_of_all _ fun t=>?_)))
   dsimp only;rw[gg_n,gg_n];by_cases q:gg_J (.toLp 2 v,g (.toLp 2 v)+t)∈tsupport Z
   · rcases V q with⟨a,c⟩;rw[gg_a,mem_ball] at a;rw[gg_a,gg_b,add_sub_cancel_left] at c
     exact if s:0<t then by simp[H,gg_t,gg_a,gg_b,a,c.2,s,dv,b] else by simp[H,gg_t,gg_a,gg_b,s]
   · simp[Set.indicator_apply,dv,b,gg_r q],gg_H Yc Ys 0,← MeasureTheory.integral_neg,
  ← setIntegral_eq_integral_of_forall_compl_eq_zero (s:=ball o r) fun u n=>by
   simp[Y,b,gg_z (f:=Z) (x:=gg_F g u) fun q=>n (by simpa[gg_a] using (V q).1)]]
 refine setIntegral_congr_fun measurableSet_ball fun u _=>?_
 have k w t:inner ℝ w (gg_J (gg_g g u,t))=inner ℝ (gg_I w) (gg_g g u)+gg_l w*t:=
  (congrArg (inner ℝ · _) (gg_e w)).symm.trans (gg_k ..)
 simp only[Y,G,b,add_zero,gg_F,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul,e,gg_l,PiLp.single_apply,
  ↓reduceIte,gg_a,k];ring

private theorem gg_Z {m} {Z : gg_E (m + 1) -> gg_E (m + 1)} (hZ : ContDiff ℝ 1 Z)
  (hs : HasCompactSupport Z) : (∫ y, gg_D Z y) = 0 := by
 obtain⟨r,hr⟩:=hs.isBounded.subset_ball 0
 have nc {y} (h:gg_l y≤-|r|):y∉tsupport Z:=fun q=>(mem_ball_zero_iff.mp (hr q)).not_ge
  ((by linarith[le_abs_self r,neg_le_abs (gg_l y)]:r≤|gg_l y|).trans (PiLp.norm_apply_le y _))
 rw[← setIntegral_eq_integral_of_forall_compl_eq_zero (s:={y | -|r|<gg_l y}) fun _ h =>
  gg_r (nc (not_lt.mp h)),gg_H hZ hs _]
 simp[fun u=>gg_z (nc (y:=gg_J (u,-|r|)) (by simp[gg_b]))]

private noncomputable def gg_R {m} (g : gg_E m -> ℝ) (y : gg_E (m + 1)) :=
 (√(1 + ‖gg_g g (gg_I y)‖ ^ 2))⁻¹ • gg_J (gg_g g (gg_I y), -1)

private theorem gg_S {m} (L : gg_E (m + 1) ≃ₗᵢ[ℝ] gg_E (m + 1)) {o : gg_E m} {r d : ℝ}
  {g : gg_E m -> ℝ} (J : ContDiff ℝ 2 g) (nc : Continuous (gg_R g))
  {E : gg_E (m + 1) -> gg_E (m + 1)} (C : ContDiff ℝ ∞ E) (A : HasCompactSupport E)
  (t : tsupport E ⊆ L.symm ⁻¹' gg_t o r (-d) d g) : ∫ z in L.symm ⁻¹' gg_t o r 0 d g, gg_D E z =
  ∫ z in L '' (gg_F g '' ball o r), inner ℝ (E z) (L (gg_R g (L.symm z))) ∂μHE[m] := by
 let K:=L.symm;let B:=ball o r;let F:=gg_F g;let X:=L.toHomeomorph
 have R u:0<√(1+‖gg_g g u‖^2):=sqrt_pos.mpr (by positivity)
 have le:=X.toMeasurableEquiv.measurableEmbedding
 have tr (T:gg_E (m+1) →ₗ[ℝ] gg_E (m+1)):(∑ i,(T (gg_u i)).ofLp i)=T.trace ℝ _:=by
  simp[LinearMap.trace_eq_matrix_trace ℝ (basisFun _ ℝ).toBasis,trace,Matrix.diag,
   LinearMap.toMatrix_apply]
 let cL:=L.toContinuousLinearMap;let T:=K.toContinuousLinearMap;let Z:=K∘E ∘ L
 have hZ:ContDiff ℝ ∞ Z:=T.contDiff.comp (C.comp cL.contDiff)
 have hs:HasCompactSupport Z:=(A.comp_homeomorph X).comp_left K.map_zero
 let k y:=inner ℝ (Z y) (gg_R g y);let w u:=k (F u)*√(1+‖gg_g g u‖^2)
 have l:Continuous k:=hZ.continuous.inner nc
 rw[← L.image_eq_preimage_symm,L.measurePreserving.setIntegral_image_emb le,
  setIntegral_congr_fun (gg_o o r 0 d J).measurableSet fun u _=>show _=gg_D Z u by
   unfold gg_D euclideanDivergence;rw[show Z=T∘E ∘ cL from rfl,(T.hasFDerivAt.comp u
    ((C.differentiable (by simp) _).hasFDerivAt.comp u cL.hasFDerivAt)).fderiv]
   exact ((tr _).trans ((LinearMap.trace_conj' _ K.toLinearEquiv).trans (tr _).symm)).symm,
  gg_L J hZ hs (gg_s (f:=E ∘ X) (fun u h=>by
   have q:=t (by rwa[tsupport_comp_eq_preimage] at h)
   rwa[Set.mem_preimage,show X u=L u from rfl,L.symm_apply_apply] at q)
   fun _ e=>by simp[Z,show E (L _)=0 from e]),setIntegral_congr_fun measurableSet_ball fun u _=>
   show _=w u by dsimp only[w,k,F,gg_R];rw[gg_a,real_inner_smul_right,mul_comm,← mul_assoc,
    mul_inv_cancel₀ (R u).ne',one_mul]]
 have a (c:ℝ->ℝ) (e:∀ p q,c p*q=c (p*q)):(∫⁻ u in B, .ofReal (c (w u)))=
   ∫⁻ y in F '' B, .ofReal (c (k y)) ∂μHE[m]:=
  (setLIntegral_congr_fun measurableSet_ball fun u _=>by simp[w,F,← e,ofReal_mul' (R u).le]).trans
   (gg_A isOpen_ball J _).symm
 obtain⟨_,hC⟩:=(gg_q hs (g:=k) fun _ n=>by simp[k,n]).exists_bound_of_continuous l
 rw[integral_eq_lintegral_pos_part_sub_lintegral_neg_part (f:=w) ((((l.comp (gg_J.continuous.comp
    (continuous_id.prodMk J.continuous))).mul (gg_C J).2).continuousOn.integrableOn_compact
    (isCompact_closedBall o r)).mono_set ball_subset_closedBall),a (·) fun _ _=>rfl,a (-·) neg_mul,
  ← integral_eq_lintegral_pos_part_sub_lintegral_neg_part (f:=k)
   (Measure.integrableOn_of_bounded (gg_B o r J).ne l.aestronglyMeasurable (ae_of_all _ hC))]
 exact (congrArg _ (funext fun _=>by dsimp only[k];rw[← L.inner_map_map];simp[Z,K])).trans
  ((L.toIsometryEquiv.measurePreserving_euclideanHausdorffMeasure m).setIntegral_image_emb
   le _ _).symm

private theorem gg_N {m} {P Ω : Set (gg_E (m + 1))} (hP : IsCompactEmbeddedHypersurface (m + 1) P)
  (hΩ : IsBoundedComplementRegion (m + 1) P Ω) (x : P) : ∃ (W : _) (N : _ -> gg_E (m + 1)),
  IsOpen W ∧ x.1 ∈ W ∧ μHE[m] (W ∩ P) < ⊤ ∧ Continuous N ∧ (∀ z, ‖N z‖ ≤ 1) ∧
  (∀ z ∈ W ∩ P, (z ∈ interior (closure Ω) -> ‖N z‖ = 0) ∧
    (z ∉ interior (closure Ω) -> ‖N z‖ = 1)) ∧ ∀ Z, ContDiff ℝ ∞ Z -> HasCompactSupport Z ->
    tsupport Z ⊆ W -> (∫ z in Ω, gg_D Z z) = ∫ z in P, inner ℝ (Z z) (N z) ∂μHE[m] := by
 let I:=interior (closure Ω);have om:=hΩ.1.measurableSet;have o1:(1:WithTop ℕ∞)≤(⊤:ℕ∞):=by simp
 have jc:=(gg_J (m:=m)).continuous;have ic:=(gg_I (m:=m)).continuous
 have fr {y} (p:y∈P):y∈frontier Ω:=hΩ.2.2.symm▸p
 have np:∀ᵐ z,z∉P:=compl_mem_ae_iff.mpr (volume_eq_zero_of_hypersurface (Nat.le_add_left 1 m) hP)
 have dl {S T:Set (gg_E (m+1))} (h:Disjoint S T) {z} (a:z∈S):=Set.disjoint_left.mp h a
 obtain⟨L,o,r,d,g,-,hd,-,xW,J,wp⟩:=gg_p x.2 (hP.2.2 x.1 x.2);let K:=L.symm
 let D a b:=K ⁻¹' gg_t o r a b g;let W:=D (-d) d;obtain⟨gf,sC⟩:=gg_C J
 have R u:0<√(1+‖gg_g g u‖^2):=sqrt_pos.mpr (by positivity)
 have nc:Continuous (gg_R g):=((sC.comp ic).inv₀ fun _=>(R _).ne').smul
  (jc.comp ((gf.continuous.comp ic).prodMk continuous_const))
 let M z:=L (gg_R g (K z));have op a b:=(gg_o o r a b J).preimage K.continuous;have nu z:‖M z‖=1:=by
  rw[L.norm_map,gg_R,norm_smul,norm_inv,norm_of_nonneg (R _).le,← sqrt_sq (norm_nonneg (gg_J _)),
   ← real_inner_self_eq_norm_sq (gg_J _),gg_k,real_inner_self_eq_norm_sq]
  simpa[add_comm] using inv_mul_cancel₀ (R _).ne'
 have Wo:=op (-d) d;have sp {z} (w:z∈W) (p:z∉P):z∈D (-d) 0∨z∈D 0 d :=
  (lt_or_gt_of_ne (mt (wp z w).mpr p)).imp (fun l=>⟨w.1,w.2.1,sub_neg.mpr l⟩)
   fun l=>⟨w.1,sub_pos.mpr l,w.2.2⟩
 have ri {S T} (mS:MeasurableSet S) (mT:MeasurableSet T)
   (h:∀ z∈W,z∉P->(z∈S↔z∈T)) {Z} (Zt:tsupport Z⊆W) :
   (∫ z in S,gg_D Z z)=∫ z in T,gg_D Z z:=by
  rw[← MeasureTheory.integral_indicator mS,← MeasureTheory.integral_indicator mT]
  refine integral_congr_ae (np.mono fun z p=>?_);by_cases w:z∈W
  · by_cases a:z∈S <;> simp[a,← h z w p]
  · by_cases a:z∈S <;> by_cases b:z∈T <;> simp[a,b,gg_r fun q=>w (Zt q)]
 have dj {a b} (no:Disjoint (D a b) Ω) (cl:(0:ℝ)∈closure (Ioo a b)) :
   Disjoint (W∩P) I:=Set.disjoint_left.mpr fun z h hi=>by
  let u:=gg_I (K z);let p (t:ℝ):=L (gg_J (u,g u+t))
  obtain⟨t,ti,V⟩:=mem_closure_iff.mp cl _ (isOpen_interior.preimage (L.continuous.comp
   (jc.comp (continuous_const.prodMk (continuous_const.add continuous_id)))))
   (show p 0∈I by simpa[p,u,K,← (wp z h.1).mp h.2,gg_e] using hi)
  have ⟨_,q,k⟩:=mem_closure_iff.mp (interior_subset ti) _ (op a b)
   ⟨by simpa[p,K,gg_a] using h.1.1,by simpa[p,K,gg_a,gg_b] using V⟩;exact dl no q k
 have j a b (ha:-d≤a) (hb:b≤d) (h0:0∉Ioo a b):D a b⊆Ω∨Disjoint (D a b) Ω:=by
  have k:D a b=(fun p:gg_E m × ℝ=>L (gg_J (p.1,g p.1+p.2))) '' (ball o r ×ˢ Ioo a b) :=
   Set.ext fun _=>⟨fun m=>⟨(_,_),m,by simp[K,gg_e]⟩,by rintro⟨_,m,rfl⟩;exact
    ⟨by simpa[K,gg_a] using m.1,by simpa[K,gg_a,gg_b] using m.2⟩⟩
  refine ((k▸((convex_ball o r).isPreconnected.prod (convex_Ioo a b).isPreconnected).image _
   (L.continuous.comp (jc.comp (continuous_fst.prodMk ((J.continuous.comp
    continuous_fst).add continuous_snd)))).continuousOn:IsPreconnected (D a b)
   ).subset_or_subset hΩ.1 isClosed_closure.isOpen_compl
   (disjoint_compl_right.mono_left subset_closure) fun z (m:z∈D a b) =>
    (em (z∈Ω)).imp_right fun (n:z∉Ω) (c:z∈closure Ω) =>
     h0 (by simpa[K,((wp z ⟨m.1,ha.trans_lt m.2.1,m.2.2.trans_le hb⟩).mp
      (hΩ.2.2▸(⟨c,fun i=>n (interior_subset i)⟩:z∈frontier Ω)))] using m.2)).imp id fun h =>
   Set.disjoint_left.mpr fun _ s u=>h s (subset_closure u)
 obtain⟨c,hc,eq⟩:∃ c:ℝ,(c=0∧W⊆I∨|c|=1∧Disjoint (W∩P) I) ∧
   ∀ Z,ContDiff ℝ ∞ Z->HasCompactSupport Z->tsupport Z⊆W →
    (∫ z in Ω,gg_D Z z)=c*∫ z in D 0 d,gg_D Z z:=by
  have e:=(op 0 d).measurableSet
  rcases j 0 d (by linarith) le_rfl (by simp) with pi | po <;>
   rcases j (-d) 0 le_rfl hd.le (by simp) with ni | no
  · exact⟨0, .inl ⟨rfl,interior_maximal (fun y w=>(em _).elim (fun p=>(fr p).1) fun p =>
     subset_closure ((sp w p).elim (ni ·) (pi ·))) Wo⟩,fun _ hZ Zs Zt=>by
     simpa[ri om .univ (fun _ w p=>by simp[(sp w p).elim (ni ·) (pi ·)]) Zt]
      using gg_Z (hZ.of_le o1) Zs⟩
  · exact⟨1, .inr ⟨by simp,dj no (by simp[closure_Ioo (neg_lt_zero.mpr hd).ne,hd.le])⟩,
     fun _ _ _ t=>(ri om e (fun _ w p=>⟨fun u=>(sp w p).resolve_left fun q=>dl no q u,
      fun u=>pi u⟩) t).trans (one_mul _).symm⟩
  · refine⟨-1, .inr ⟨by simp,dj po (by simp[closure_Ioo hd.ne,hd.le])⟩,fun _ hZ Zs Zt=>?_⟩
    have f {T}:=(gg_Q (hZ.of_le o1) Zs).integrableOn (s:=T)
    rw[neg_one_mul,eq_neg_iff_add_eq_zero,← setIntegral_union po.symm e f f,
     ri (om.union e) .univ (fun _ w p=>iff_of_true ((sp w p).imp_left fun q=>ni q) trivial)
      Zt,setIntegral_univ];exact gg_Z (hZ.of_le o1) Zs
  · obtain⟨_,w,u⟩:=mem_closure_iff.mp (fr x.2).1 W Wo xW
    exact ((sp w fun p=>(fr p).2 (hΩ.1.interior_eq.symm▸u)).elim (dl no · u) (dl po · u)).elim
 refine⟨W,c•M,Wo,xW,by rw[gg_M hd wp,L.isometry.euclideanHausdorffMeasure_image];exact gg_B o r J,
  continuous_const.smul (L.continuous.comp (nc.comp K.continuous)),
  fun _=>hc.elim (fun h=>by simp[h.1]) fun h=>by simp[norm_smul,nu,h.1],
  fun z h=>hc.elim (fun⟨e,s⟩=>⟨fun _=>by simp[e],fun n=>(n (s h.1)).elim⟩)
   fun⟨e,s⟩=>⟨fun i=>(dl s h i).elim,fun _=>by simp[norm_smul,nu,e]⟩,fun E C A t=>(eq E C A t).trans
   (by simp_rw[Pi.smul_apply,real_inner_smul_right,MeasureTheory.integral_const_mul]
       rw[gg_S L J nc C A t,← gg_M hd wp,Set.inter_comm,← setIntegral_indicator Wo.measurableSet,
        setIntegral_congr_fun hP.2.1.isClosed.measurableSet fun z _=>(em (z∈W)).elim
         (fun w=>indicator_of_mem w _) fun w=>by
          rw[indicator_of_notMem w,gg_z fun q=>w (t q),inner_zero_left]])⟩

/-- Conformal Gauss-Green and De Giorgi perimeter theorem for compact embedded smooth hypersurfaces
bounding a region `Ω`: the area of `P` is finite, `Per_g(Ω) ≤ Area_g(P)`, and equality holds if and
only if `Ω` is regular open (`Ω = interior (closure Ω)`, i.e. `P` has no two-sided slit sheet). -/
theorem conformal_deGiorgiPerimeter_le_hypersurfaceArea {n : ℕ} (hn : 2 ≤ n)
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : ContDiff ℝ ∞ φ) (hpos : ∀ x, 0 < φ x)
    {P Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hP : IsCompactEmbeddedHypersurface n P) (hΩ : IsBoundedComplementRegion n P Ω) :
    riemannianHypersurfaceArea n (conformalMetric n φ) P < ⊤ ∧
    riemannianDeGiorgiPerimeter n (conformalMetric n φ) Ω ≤
      riemannianHypersurfaceArea n (conformalMetric n φ) P ∧
    (riemannianDeGiorgiPerimeter n (conformalMetric n φ) Ω =
      riemannianHypersurfaceArea n (conformalMetric n φ) P ↔
        Ω = interior (closure Ω)) := by
 obtain⟨m,rfl⟩:∃ m,n=m+1:=⟨_,(Nat.sub_add_cancel (by omega)).symm⟩
 let cm:=conformalMetric (m+1) φ;let I:=interior (closure Ω);let fm z:=φ z^m
 let ha:=riemannianHypersurfaceArea (m+1) cm P;have h1:=Nat.le_add_left 1 m
 let dg:=riemannianDeGiorgiPerimeter (m+1) cm Ω;have om:=hΩ.1.measurableSet
 have Pm:=hP.2.1.isClosed.measurableSet;have f0 z:0≤fm z:=pow_nonneg (hpos z).le m
 have fc:ContDiff ℝ ∞ fm:=hφ.pow m;have _:=smoothTransition.contDiff (n:=(⊤:ℕ∞))
 have jc:=(gg_J (m:=m)).continuous;have mi:=isOpen_interior (s:=closure Ω).measurableSet
 have o1:(1:WithTop ℕ∞)≤(⊤:ℕ∞):=by simp
 have t0:((⊤:ℕ∞):WithTop ℕ∞)≠0:=by simp
 have ae:ha=∫⁻ z in P, .ofReal (fm z) ∂μHE[m]:=conformalMetric_hypersurfaceArea h1 hP hpos
 have fr {y} (p:y∈P):y∈frontier Ω:=hΩ.2.2.symm▸p;have fp {y} (q:y∈frontier Ω):y∈P:=hΩ.2.2▸q
 have ap {O} (hO:IsOpen O) {x} (hx:x∈O∩P):0<μHE[m] (O∩P):=by
  obtain⟨L,o,r,d,g,hr,hd,hy,-,J,wp⟩:=gg_p hx.2 (hP.2.2 x hx.2)
  obtain⟨s,hs,h⟩:=eventually_nhds_iff_ball.mp (inter_mem (ball_mem_nhds o hr)
   ((L.continuous.comp (jc.comp (continuous_id.prodMk J.continuous))).continuousAt
    (hO.mem_nhds (by simpa[hy] using hx.1))))
  refine (((measure_ball_pos volume o hs).trans_le ?_).trans_eq
   (L.isometry.euclideanHausdorffMeasure_image (gg_F g '' ball o s)).symm).trans_le
   (measure_mono (by rintro _ ⟨_,⟨u,k,rfl⟩,rfl⟩;exact⟨(h u k).2,(wp _
    ⟨by simpa[gg_a] using (h u k).1,by simp[gg_a,gg_b,hd]⟩).mpr (by simp[gg_a,gg_b])⟩))
  rw[← setLIntegral_one (gg_F g '' _),gg_A isOpen_ball J _,← setLIntegral_one]
  exact setLIntegral_mono' measurableSet_ball fun _ _ =>
   by simp[one_le_sqrt.mpr (le_add_of_nonneg_right (sq_nonneg _))]
 choose W N Wo xW Wf Nc N1 Np Ng using gg_N hP hΩ
 choose b bt bs bc br b1 using fun x:P =>
  exists_contDiff_tsupport_subset ((Wo x).mem_nhds (xW x))
 have bo x:=isOpen_lt (continuous_const (y:=(1/2:ℝ))) (bc x).continuous
 obtain⟨s,PG⟩:=hP.2.1.elim_finite_subcover _ bo fun x p =>
  mem_iUnion.mpr ⟨⟨x,p⟩,by change (1/2:ℝ)<b ⟨x,p⟩ x;linarith[b1 ⟨x,p⟩]⟩
 let S y:=∑ i:s,b i.1 y;let D y:=S y+1-smoothTransition (2*S y)
 have a x y:0≤b x y:=(br x ⟨y,rfl⟩).1;have l1 y:=smoothTransition.le_one (2*S y)
 have Y y:0<D y:=(sum_nonneg fun i _=>a i.1 y:0≤S y).eq_or_lt.elim
  (fun e=>by dsimp only[D,S];rw[← e];simp) fun _=>by linarith[l1 y]
 have _:ContDiff ℝ ∞ S:= .sum fun i _=>bc i.1;let u (i:s) y:=b i.1 y/D y
 have M i:ContDiff ℝ ∞ (u i):=(bc i.1).div (by unfold D;fun_prop) fun y=>(Y y).ne'
 have un i y:0≤u i y:=div_nonneg (a i.1 y) (Y y).le
 have u1 {y} (hy:y∈⋃ x∈s,{y | 1/2<b x y}):∑ i,u i y=1:=by
  obtain⟨x,j,q⟩:=mem_iUnion₂.mp hy
  have:=q.trans_le (single_le_sum (f:=fun i:s=>b i.1 y) (fun i _=>a i.1 y)
   (mem_univ ⟨x,j⟩))
  rw[← sum_div,show D y=S y by simp[D,smoothTransition.one_of_one_le
   (by linarith:1≤2*S y)],div_self (by linarith)]
 have hs {z} (p:z∈P):∃ i:s,z∈W i.1:=by_contra fun h=>by
  simpa[sum_eq_zero fun i _=>show u i z=0 by simp[u,gg_z fun q=>h ⟨i,bt i.1 q⟩]]
   using u1 (PG p)
 have a:μHE[m] P<⊤:=((measure_mono (t:=⋃ i:s,W i.1∩P) fun _ z =>
  let ⟨i,w⟩:=hs z;mem_iUnion.mpr ⟨i,w,z⟩).trans (measure_iUnion_fintype_le _ _)).trans_lt
  (sum_lt_top.mpr fun i _=>Wf i.1)
 have gs (f:s->gg_E (m+1)->gg_E (m+1)) (h:∀ i,HasCompactSupport (f i)) :
   HasCompactSupport fun x=>∑ i,f i x:=gg_K (isCompact_iUnion h) fun _ n =>
  sum_eq_zero fun i _=>gg_z fun k=>n (mem_iUnion.mpr ⟨i,k⟩)
 have A {g:gg_E (m+1)->ℝ} (J:Continuous g):IntegrableOn g P μHE[m] :=
  let ⟨_,h⟩:=hP.2.1.exists_bound_of_continuousOn J.continuousOn
  Measure.integrableOn_of_bounded a.ne J.aestronglyMeasurable ((ae_restrict_mem Pm).mono h)
 have fn:ha<⊤:=by
  rw[ae,← ofReal_integral_eq_lintegral_ofReal (A fc.continuous) (ae_of_all _ f0)]
  exact ofReal_lt_top
 let V z:=∑ i,u i z•N i.1 z
 have B:Continuous V:=continuous_finsetSum _ fun i _=>(M i).continuous.smul (Nc i.1)
 have Vn z:‖V z‖≤1:=((norm_sum_le _ _).trans (sum_le_sum fun i _=>by
  simpa[norm_smul,abs_of_nonneg (un i z)] using mul_le_of_le_one_right (un i z) (N1 i.1 z)
  )).trans ((sum_div _ _ _).symm.trans_le ((div_le_one (Y z)).mpr (by linarith[l1 z])))
 have GG Z (K:ContDiff ℝ ∞ Z) (H:HasCompactSupport Z) :
   (∫ z in Ω,gg_D Z z)=∫ z in P,inner ℝ (Z z) (V z) ∂μHE[m]:=by
  let F i:=u i•Z;let R z:=Z z - ∑ i,F i z;let Q:=Ω.indicator R
  have C i:=(M i).smul K;have p:ContDiff ℝ ∞ R:=K.sub (.sum fun i _=>C i)
  have j i x (e:b i.1 x=0):F i x=0:=by simp[F,u,e]
  have U i:=gg_q (bs i.1) (j i)
  have f {g:_->gg_E (m+1)} (c:ContDiff ℝ ∞ g) k :=
   (gg_Q (c.of_le o1) k).integrableOn (s:=Ω)
  have l (i:s) (_:i∈Finset.univ):=f (C i) (U i)
  have a z:(z∈Ω∧Q =ᶠ[𝓝 z] R)∨(z∉Ω∧Q =ᶠ[𝓝 z] 0):=(em (z∈Ω)).imp
   (fun o=>⟨o,gg_w hΩ.1 o fun _ q=>indicator_of_mem q _⟩) fun o=>⟨o,
   (em (z∈closure Ω)).elim (fun c=>gg_w (isOpen_biUnion fun x _=>bo x)
    (PG (fp ⟨c,fun q=>o (interior_subset q)⟩)) fun y g =>
     indicator_apply_eq_zero.mpr fun _=>by
      change Z y - ∑ i,u i y•Z y=0;rw[← sum_smul,u1 g,one_smul,sub_self])
    fun c=>gg_w isClosed_closure.isOpen_compl c fun _ q =>
     indicator_of_notMem (fun b=>q (subset_closure b)) _⟩
  rw[show (∫ z in Ω,gg_D Z z)=∑ i,∫ z in Ω,gg_D (F i) z by
    rw[← integral_finsetSum _ l,← sub_eq_zero,
     ← MeasureTheory.integral_sub (f K H) (integrable_finsetSum _ l),
     ← setIntegral_congr_fun om fun z _=>show gg_D R z=_ by
      have d:fderiv ℝ R z=_:=((K.differentiable t0 z).hasFDerivAt.sub
       (.fun_sum fun i _=>((C i).differentiable t0 z).hasFDerivAt)).fderiv
      simp only[gg_D,euclideanDivergence,d,_root_.sub_apply,_root_.sum_apply,PiLp.sub_apply,
       WithLp.ofLp_sum,Finset.sum_apply,sum_sub_distrib];rw[sum_comm],
     ← MeasureTheory.integral_indicator om,show Ω.indicator (gg_D R)=gg_D Q by
      ext z;rcases a z with ⟨o,e⟩ | ⟨o,e⟩ <;> simp[o,euclideanDivergence,e.fderiv_eq]]
    exact gg_Z (contDiff_iff_contDiffAt.mpr fun z=>(a z).elim
     (fun h=>(p.of_le o1).contDiffAt.congr_of_eventuallyEq h.2)
     fun h=>contDiffAt_const.congr_of_eventuallyEq h.2)
     (gg_q (H.sub (gs F U)) (g:=Q) fun _ e=>indicator_apply_eq_zero.mpr fun _=>e),
   sum_congr rfl fun i _=>(Ng i.1 _ (C i) (U i) (gg_s (bt i.1) (j i))).trans
    (setIntegral_congr_fun Pm fun z _=>((real_inner_smul_left ..).trans
     (real_inner_smul_right ..).symm:_=inner ℝ (Z z) ((u i•N i.1) z))),
   ← MeasureTheory.integral_finsetSum _ fun i _ =>
    A (K.continuous.inner ((M i).continuous.smul (Nc i.1)))]
  exact setIntegral_congr_fun Pm fun _ _=>(inner_sum ..).symm
 have v1 {z} (pz:z∈P):(z∈I->‖V z‖=0)∧(z∉I->‖V z‖=1):=by
  obtain⟨i,w⟩:=hs pz;suffices V z=N i.1 z by simpa[this] using Np i.1 z ⟨w,pz⟩
  by_contra ne;let d y:=N i.1 y-V y;have f:=(Nc i.1).sub B
  obtain⟨k,kt,ks,C,kr,k1⟩:=exists_contDiff_tsupport_subset (inter_mem
   ((Wo i.1).mem_nhds w) ((isOpen_lt (continuous_const (y:=(0:ℝ)))
    ((continuous_const (y:=d z)).inner (g:=d) f)).mem_nhds
    (real_inner_self_pos.mpr (sub_ne_zero.mpr (Ne.symm ne)))))
  let q y:=k y•d z;let g y:=inner ℝ (q y) (d y);have p y (m:k y≠0):0<g y:=by
   simpa[g,q,real_inner_smul_left] using
    mul_pos ((kr ⟨y,rfl⟩).1.lt_of_ne' m) (kt (subset_tsupport k m)).2
  have a:ContDiff ℝ ∞ q:=C.smul contDiff_const;have c:HasCompactSupport q:=ks.smul_right
  refine ((integral_pos_iff_support_of_nonneg (fun y=>(eq_or_ne (k y) 0).elim
   (fun e=>by simp[g,q,e]) fun e=>(p y e).le) (A (a.continuous.inner f))).mpr
    ((ap (isOpen_lt continuous_const C.continuous)
     ⟨show (0:ℝ)<k z by linarith,pz⟩).trans_le ((Measure.restrict_apply' Pm).symm ▸
      measure_mono (t:=Function.support g∩P) fun y ⟨l,m⟩=>⟨(p y l.ne').ne',m⟩))).ne'
   ?_
  simpa[g,d,inner_sub_right,MeasureTheory.integral_sub (A (a.continuous.inner (Nc i.1)))
   (A (a.continuous.inner B)),sub_eq_zero] using (Ng i.1 q a c
    ((tsupport_smul_subset_left _ _).trans fun _ l=>(kt l).1)).symm.trans (GG q a c)
 have h:=A (fc.continuous.mul B.norm)
 have j : .ofReal (∫ z in P,fm z*‖V z‖ ∂μHE[m])=∫⁻ z in P \ I, .ofReal (fm z) ∂μHE[m] :=
  (ofReal_integral_eq_lintegral_ofReal h (ae_of_all _ fun z =>
   mul_nonneg (f0 z) (norm_nonneg _))).trans (by
   rw[← lintegral_indicator Pm,← lintegral_indicator (Pm.diff mi)]
   exact lintegral_congr fun z=>(em (z∈P)).elim (fun p=>(em (z∈I)).elim
    (fun q=>by simp[I,p,q,(v1 p).1 q]) fun q=>by simp[I,p,q,(v1 p).2 q])
    fun p=>by simp[p])
 have pe:dg=∫⁻ z in P \ I, .ofReal (fm z) ∂μHE[m]:=le_antisymm (by
   rw[← j];refine iSup₂_le fun X hX=>ofReal_le_ofReal ?_
   let Z y:=φ y^(m+1)•X y;have G:=(hφ.pow (m+1)).smul hX.1
   dsimp only[cm];simp_rw[gg_d (hpos _)]
   rw[GG Z G (gg_q hX.2.1 (g:=Z) fun _ e=>by simp[Z,e])]
   refine setIntegral_mono_on (A (G.continuous.inner B)) h Pm fun z _=>(le_abs_self _).trans
    ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)))
   have q:=hX.2.2.2 z;rw[gg_c,← mul_pow] at q
   simpa[Z,fm,norm_smul,abs_of_pos (hpos z),pow_succ,mul_assoc] using
    mul_le_of_le_one_right (f0 z)
     ((sq_le_one_iff₀ (mul_nonneg (hpos z).le (norm_nonneg _))).mp q)) (by
   let b (k:ℕ):ContDiffBump (0:gg_E (m+1)):=⟨1/(k+2:ℝ),1/(k+1:ℝ),
    by positivity,one_div_lt_one_div_of_lt (by positivity) (by linarith)⟩
   let c k:=(b k).hasCompactSupport_normed (μ:=volume);let a:=lsmul ℝ ℝ (E:=gg_E (m+1))
   let Z (k:ℕ) y:=fm y•convolution ((b k).normed volume) V a volume y
   have G k:ContDiff ℝ ∞ (Z k):=fc.smul
    ((c k).contDiff_convolution_left _ ((b k).contDiff_normed (n:=(⊤:ℕ∞)))
     B.locallyIntegrable)
   have d k y:‖Z k y‖≤fm y:=by
    simpa[Z,norm_smul,abs_of_nonneg (f0 y)] using mul_le_of_le_one_right (f0 y) (by
     simpa using dist_convolution_le (z₀:=(0:gg_E (m+1))) zero_le_one
      (b k).support_normed_eq.subset (b k).nonneg_normed (b k).integral_normed
      B.aestronglyMeasurable fun x _=>by simpa using Vn x)
   have f:HasCompactSupport V:=gs _ fun i=>gg_q (bs i.1) fun _ e=>by simp[u,e]
   rw[← j];refine le_of_tendsto' (tendsto_ofReal (tendsto_integral_of_dominated_convergence fm
     (fun k=>(A ((G k).continuous.inner B)).1) (A fc.continuous)
     (fun k=>ae_of_all _ fun z=>(abs_real_inner_le_norm _ _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) (Vn z)).trans (d k z)))
     ((ae_restrict_mem Pm).mono fun z p =>
      (show inner ℝ (fm z•V z) (V z)=fm z*‖V z‖ by
       by_cases q:z∈I <;> simp[real_inner_smul_left,(v1 p).1,(v1 p).2,q]) ▸
      ((ContDiffBump.convolution_tendsto_right_of_continuous
       tendsto_one_div_add_atTop_nhds_zero_nat B z).const_smul _).inner
       tendsto_const_nhds))) fun k=>?_
   have H:=gg_q ((c k).convolution (μ:=volume) a f) (g:=Z k) fun _ e=>by simp[Z,e]
   exact GG _ (G k) H▸conformal_div_pairing_le_relativePerimeter _ hφ hpos (G k) H
    (by simp) (d k))
 have sp:ha=dg+∫⁻ z in P∩I, .ofReal (fm z) ∂μHE[m]:=by
  rw[ae,pe,← lintegral_union (Pm.inter mi) disjoint_sdiff_inter,Set.sdiff_union_inter]
 change _∧dg≤ha∧(dg=ha↔_);exact⟨fn,sp▸le_self_add,⟨fun e =>
  (interior_maximal subset_closure hΩ.1).antisymm fun z i=>by_contra fun o =>
   ((setLIntegral_pos_iff (μ:=μHE[m]) (s:=P∩I) fc.continuous.measurable.ennreal_ofReal).mpr
    (by simpa[Function.support,fm,pow_pos (hpos _) m,Set.inter_comm] using
      ap isOpen_interior ⟨i,fp ⟨interior_subset i,fun q=>o (interior_subset q)⟩⟩)).ne'
    ((add_right_inj (e.symm▸fn.ne)).mp (by simpa[e] using sp.symm)),
  fun r=>by
   rw[sp,show P∩I=∅ from eq_empty_iff_forall_notMem.mpr fun _ ⟨p,i⟩ =>
    (fr p).2 (hΩ.1.interior_eq.symm▸r▸i)];simp⟩⟩

/-- Two regular open sets in `ℝ^n` whose symmetric difference has zero Lebesgue measure are equal as
point sets and have identical topological boundaries. -/
theorem eq_of_regularOpen_symmDiff_volume_zero {n : ℕ}
    {Ω₁ Ω₂ : Set (EuclideanSpace ℝ (Fin n))}
    (h₁ : IsOpen Ω₁) (h₂ : IsOpen Ω₂)
    (hreg₁ : Ω₁ = interior (closure Ω₁)) (hreg₂ : Ω₂ = interior (closure Ω₂))
    (hnull : volume (symmDiff Ω₁ Ω₂) = 0) :
    Ω₁ = Ω₂ ∧ frontier Ω₁ = frontier Ω₂ := by
 have s {A B:Set (gg_E n)} (o:IsOpen A) (r:B=interior (closure B))
   (z:volume (A \ B)=0):A⊆B:=r▸interior_maximal (sdiff_eq_empty.mp
  (((o.sdiff isClosed_closure).measure_eq_zero_iff volume).mp
   (measure_mono_null (sdiff_subset_sdiff_right subset_closure) z))) o
 have e:=(s h₁ hreg₂ (measure_mono_null subset_union_left hnull)).antisymm
  (s h₂ hreg₁ (measure_mono_null subset_union_right hnull))
 exact⟨e,e▸rfl⟩

end

/-! ### Section 3: Mollification, relative Poincare, and Gagliardo-Nirenberg inequalities -/

private abbrev b1_E (n : ℕ) := EuclideanSpace ℝ (Fin n)

private noncomputable abbrev b1_r := ENNReal.ofReal

private abbrev b1_o {a b : ℝ} := @ENNReal.ofReal_le_ofReal a b

private abbrev b1_f {a b : ℝ} := @ENNReal.ofReal_le_ofReal_iff a b

private noncomputable abbrev b1_v {n : ℕ} (S : Set (b1_E n)) := volume.real S

private noncomputable abbrev b1_1 {n : ℕ} (S : Set (b1_E n)) : b1_E n → ℝ := S.indicator fun _ => 1

private noncomputable def b1_b (n : ℕ) {r : ℝ} (h : 0 < r) : ContDiffBump (0 : b1_E n) :=
  ⟨r / 2, r, half_pos h, half_lt_self h⟩

private noncomputable def b1_m (n : ℕ) {r : ℝ} (h : 0 < r) (S : Set (b1_E n)) : b1_E n → ℝ :=
  convolution ((b1_b n h).normed volume) (b1_1 S) (.lsmul ℝ ℝ) volume

private lemma b1_mp {n : ℕ} {r : ℝ} (h : 0 < r) {S : Set (b1_E n)} (hS : MeasurableSet S) :
    let u := b1_m n h S; ContDiff ℝ ∞ u ∧ (∀ x, 0 ≤ u x ∧ u x ≤ 1) ∧
    ∀ x c, (∀ y ∈ ball x r, b1_1 S y = c) → u x = c := by
  let b := b1_b n h; have l : LocallyIntegrable (b1_1 S) volume :=
    (locallyIntegrable_const 1).indicator hS
  exact ⟨b.hasCompactSupport_normed.contDiff_convolution_left _ b.contDiff_normed l, fun x =>
    ⟨integral_nonneg fun y => mul_nonneg (b.nonneg_normed y) (indicator_nonneg (fun _ _ =>
      zero_le_one) _), (integral_mono (b.hasCompactSupport_normed.convolutionExists_left _
      b.continuous_normed l x) b.integrable_normed fun y => mul_le_of_le_one_right
      (b.nonneg_normed y) (indicator_le_self' (fun _ _ => zero_le_one) _)).trans_eq
      b.integral_normed⟩, fun x _ q => (b.normed_convolution_eq_right fun y m =>
    (q y m).trans (q x (mem_ball_self h)).symm).trans (q x (mem_ball_self h))⟩

private lemma b1_zb {n : ℕ} {r R : ℝ} (h : 0 < r) {S : Set (b1_E n)} (hS : MeasurableSet S)
    (hR : S ⊆ ball 0 R) {x : b1_E n} (hx : R + r ≤ ‖x‖) : b1_m n h S x = 0 :=
  (b1_mp h hS).2.2 x 0 fun z m => indicator_of_notMem (fun s => by
    have d := mem_ball'.1 m; rw [dist_eq_norm] at d
    linarith [norm_le_norm_sub_add x z, mem_ball_zero_iff.1 (hR s)]) _

private lemma b1_oi {X : Type*} [MeasurableSpace X] {m : Measure X} {f : X → ℝ}
    (hf : Integrable f m) (h : ∀ x, 0 ≤ f x) : .ofReal (∫ x, f x ∂m) = ∫⁻ x, b1_r (f x) ∂m :=
  ofReal_integral_eq_lintegral_ofReal hf (.of_forall h)

private lemma b1_ci {n : ℕ} {V : Set (b1_E n)} (hV : Bornology.IsBounded V) {g : b1_E n → ℝ}
    (hg : Continuous g) : IntegrableOn g V volume :=
  (hg.continuousOn.integrableOn_compact hV.isCompact_closure).mono_set subset_closure

private noncomputable def b1_i {m : ℕ} (i : Fin (m + 1)) (p : ℝ × (Fin m → ℝ)) : b1_E (m + 1) :=
  WithLp.toLp 2 (i.insertNth p.1 p.2)

private lemma b1_pa {m : ℕ} (i : Fin (m + 1)) :
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) i).symm
    MeasurePreserving e (.prod volume volume) volume ∧ MeasurableEmbedding e :=
  ⟨(volume_preserving_piFinSuccAbove _ i).symm, MeasurableEquiv.measurableEmbedding _⟩

private lemma b1_im {m : ℕ} (i : Fin (m + 1)) :
    MeasurePreserving (b1_i i) (volume.prod volume) volume ∧ MeasurableEmbedding (b1_i i) :=
  ⟨(PiLp.volume_preserving_toLp _).comp (b1_pa i).1,
    (MeasurableEquiv.toLp 2 _).measurableEmbedding.comp (b1_pa i).2⟩

private lemma b1_pr {n : ℕ} {S U V : Set (b1_E n)} (O : MeasurableSet S) {d r P : ℝ} (hd : 0 < d)
    (hr : 0 < r) (q : r < d) (W : thickening d (closure V) ⊆ U) (h0 : 0 ≤ P)
    (hP : riemannianRelativePerimeter n (conformalMetric n fun _ => 1) S U ≤ b1_r P)
    {F : b1_E n → b1_E n} (A : ContDiff ℝ ∞ F) (T : HasCompactSupport F) (Y : tsupport F ⊆ V)
    (m : ∀ x, ‖F x‖ ≤ 1) : ∫ x, fderiv ℝ (b1_m n hr S) x (F x) ≤ P := by
  let b := b1_b n hr; let k := b.normed volume; have K : HasCompactSupport k :=
    b.hasCompactSupport_normed
  have D : ContDiff ℝ 1 k := b.contDiff_normed; have C := D.continuous_fderiv one_ne_zero
  have l := A.neg.continuous.locallyIntegrable (μ := volume)
  have I : LocallyIntegrable (b1_1 S) volume := (locallyIntegrable_const 1).indicator O
  have N (w z) : -fderiv ℝ k (-w) z = fderiv ℝ k w z := by
    have e := ((D.differentiable one_ne_zero (-w)).hasFDerivAt.comp w (hasFDerivAt_id w).neg
      ).fderiv; rw [show k ∘ _ = k from funext b.normed_neg] at e
    simpa using (congrArg (· z) e).symm
  let v := convolution k (fun x => -F x) (.lsmul ℝ ℝ) volume
  refine (le_of_eq ?_).trans ((b1_f h0).1
    ((conformal_div_pairing_le_relativePerimeter v contDiff_const (fun _ => zero_lt_one)
      (K.contDiff_convolution_left _ b.contDiff_normed l)
      (K.convolution _ T.neg) ((closure_minimal (fun _ hy => by
        obtain ⟨w, hw, z, hz, rfl⟩ := support_convolution_subset_swap _ hy
        rw [b.support_normed_eq, mem_ball_zero_iff] at hz; exact thickening_subset_cthickening r _
          (mem_thickening_iff.2 ⟨w, subset_closure (Y (subset_tsupport _ (neg_ne_zero.1 hw))),
            by simpa [b, b1_b] using hz⟩)) isClosed_cthickening).trans
        ((cthickening_subset_thickening' hd q _).trans W)) fun y => by
      rw [one_pow]; exact (norm_integral_le_integral_norm _).trans ((integral_mono
        (K.convolutionExists_left (.lsmul ℝ ℝ) b.continuous_normed l y).norm b.integrable_normed
        fun z => by simpa [k, norm_smul, abs_of_nonneg (b.nonneg_normed z)] using
          mul_le_of_le_one_right (b.nonneg_normed z) (m _)).trans_eq b.integral_normed)).trans hP))
  have u1 (x) : fderiv ℝ (b1_m n hr S) x (F x) = ∫ y in S, fderiv ℝ k (x - y) (F x) := by
    have e := (K.hasFDerivAt_convolution_left (.lsmul ℝ ℝ) D I x).fderiv
    change fderiv ℝ (b1_m n hr S) x = _ at e; rw [e, convolution, ContinuousLinearMap.integral_apply
      ((K.fderiv ℝ).convolutionExists_left ((ContinuousLinearMap.lsmul ℝ ℝ :
        ℝ →L[ℝ] ℝ →L[ℝ] ℝ).precompL (b1_E n)) C I x),
      ← integral_sub_left_eq_self _ volume x, ← integral_indicator O]; exact integral_congr_ae
      (.of_forall fun y => by dsimp; rw [sub_sub_cancel]; by_cases h : y ∈ S <;> simp [b1_1, h])
  simp_rw [u1, show ∀ y, euclideanDivergence n v y =
      ∫ x, fderiv ℝ k (x - y) (F x) from fun y => by
      simp_rw [show ∀ x, fderiv ℝ k (x - y) (F x) = ∑ i, fderiv ℝ k (x - y) (.single i 1) *
        (F x).ofLp i from fun x => (congrArg (fderiv ℝ k (x - y)) (show F x = ∑ i, (F x).ofLp i •
          .single i 1 by ext; simp [Pi.single_apply])).trans (by simp [map_sum, mul_comm])]
      rw [integral_finsetSum _ fun i _ => show Integrable (fun x => fderiv ℝ k (x - y)
        (.single i 1) * (F x).ofLp i) volume from (((C.comp (continuous_id.sub
        continuous_const)).clm_apply continuous_const).mul ((EuclideanSpace.proj i).continuous.comp
        A.continuous)).integrable_of_hasCompactSupport (T.mono fun _ a h => a (by simp [h]))]
      refine Finset.sum_congr rfl fun i _ => ?_
      change EuclideanSpace.proj i (fderiv ℝ v y (.single i 1)) = _
      let L := (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] b1_E n →L[ℝ] b1_E n).precompL (b1_E n)
      rw [(K.hasFDerivAt_convolution_left (.lsmul ℝ ℝ) D l y).fderiv, convolution,
        ContinuousLinearMap.integral_apply ((K.fderiv ℝ).convolutionExists_left L C l y),
        ← (EuclideanSpace.proj i).integral_comp_comm (show Integrable (fun t => (L (fderiv ℝ k t)
          (-F (y - t))) (.single i 1)) volume from ((K.fderiv ℝ).mono fun _ a h =>
          a (by simp [h])).convolutionExists_left (.lsmul ℝ ℝ) (C.clm_apply continuous_const) l y),
        ← integral_sub_left_eq_self _ volume y]; exact integral_congr_ae (.of_forall fun x => by
        dsimp [L]; rw [sub_sub_cancel, ← neg_sub x y, ← N (x - y)]; simp)]
  have M := ((C.comp (continuous_fst.sub continuous_snd)).clm_apply (A.continuous.comp
    continuous_fst)).aestronglyMeasurable (μ := volume.prod (volume.restrict S))
  have B (x) : Integrable (fun y => ‖fderiv ℝ k (x - y)‖ * ‖F x‖) volume :=
    ((C.integrable_of_hasCompactSupport (K.fderiv ℝ)).norm.comp_sub_left x).mul_const _
  have J (x) : Integrable (fun y => fderiv ℝ k (x - y) (F x)) volume := (B x).mono' ((C.comp
    (continuous_const.sub continuous_id)).clm_apply continuous_const).aestronglyMeasurable
    (.of_forall fun _ => (fderiv ℝ k _).le_opNorm _)
  exact integral_integral_swap ((integrable_prod_iff M).2 ⟨.of_forall fun x =>
    (J x).integrableOn, ((A.continuous.norm.integrable_of_hasCompactSupport T.norm).const_mul
    (∫ z, ‖fderiv ℝ k z‖)).mono' M.norm.integral_prod_right' (.of_forall fun x => by
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]; exact ((setIntegral_mono
        (J x).norm.integrableOn (B x).integrableOn fun _ => (fderiv ℝ k _).le_opNorm _).trans
        (setIntegral_le_integral (B x) (.of_forall fun _ => by positivity))).trans_eq
        (by rw [integral_mul_const, integral_sub_left_eq_self fun z => ‖fderiv ℝ k z‖]))⟩)

private lemma b1_tv {n : ℕ} {V : Set (b1_E n)} (hV : IsOpen V) (B : Bornology.IsBounded V)
    {u : b1_E n → ℝ} (hu : ContDiff ℝ ∞ u) {P : ℝ} (hp : ∀ F : b1_E n → b1_E n, ContDiff ℝ ∞ F →
      HasCompactSupport F → tsupport F ⊆ V → (∀ x, ‖F x‖ ≤ 1) → ∫ x, fderiv ℝ u x (F x) ≤ P) :
    ∫ x in V, ‖fderiv ℝ u x‖ ≤ P := by
  let J := (InnerProductSpace.toDual ℝ (b1_E n)).symm; set G := fun x => J (fderiv ℝ u x)
  have g : ContDiff ℝ ∞ G := J.contDiff.comp (hu.fderiv_right (by simp))
  simp_rw [show ∀ x, ‖fderiv ℝ u x‖ = ‖G x‖ from fun _ => (J.norm_map _).symm]
  have I := b1_ci B g.continuous.norm; obtain ⟨M, hM⟩ :=
    B.isCompact_closure.exists_bound_of_continuousOn g.continuous.norm.continuousOn
  have Z : 0 < max M 1 := lt_max_of_lt_right one_pos; refine le_of_forall_pos_lt_add fun D h1 => ?_
  obtain ⟨K, W, hK, df⟩ := hV.measurableSet.exists_isCompact_sdiff_lt
    (B.measure_lt_top (μ := volume)).ne (ENNReal.ofReal_pos.2 (div_pos h1 Z)).ne'
  suffices ∫ x in K, ‖G x‖ ≤ P by
    have j := hV.measurableSet.diff hK.measurableSet; rw [← union_sdiff_cancel W,
      setIntegral_union disjoint_sdiff_self_right j (I.mono_set W) (I.mono_set sdiff_subset)]
    linarith [(setIntegral_mono_on (I.mono_set sdiff_subset) (integrableOn_const
      (B.subset sdiff_subset).measure_lt_top.ne) j fun x hx => (show ‖G x‖ ≤ M by
        simpa using hM x (subset_closure hx.1)).trans (le_max_left M 1)).trans_lt (by
      rw [setIntegral_const, Measure.real_def, smul_eq_mul, ← lt_div_iff₀ Z]
      exact ENNReal.toReal_lt_of_lt_ofReal df)]
  obtain ⟨d, hd, Q⟩ := hK.exists_thickening_subset_open hV W; have r : 0 < d / 3 := by linarith
  obtain ⟨ec, eb, ev⟩ := b1_mp r (isOpen_thickening (δ := d / 3) (E := K)).measurableSet
  set e := b1_m n r (thickening (d / 3) K); refine le_of_forall_pos_le_add fun Y h2 => ?_
  set a := Y / (b1_v K + 1); have ha : 0 < a := div_pos h2 (by positivity)
  have o (x) : 0 < inner ℝ (G x) (G x) + a ^ 2 :=
    add_pos_of_nonneg_of_pos real_inner_self_nonneg (sq_pos_of_pos ha)
  let s (x) := Real.sqrt (inner ℝ (G x) (G x) + a ^ 2); have v (x) := Real.sqrt_pos.2 (o x)
  have y (x) : ‖G x‖ ≤ s x := Real.le_sqrt_of_sq_le (by
    rw [← real_inner_self_eq_norm_sq]; exact le_add_of_nonneg_right (sq_nonneg a))
  let F (x) := (e x * (s x)⁻¹) • G x; have C : ContDiff ℝ ∞ F := (ec.mul ((((g.inner ℝ g).add
    contDiff_const).sqrt fun x => (o x).ne').inv fun x => (v x).ne')).smul g
  have p : Function.support F ⊆ cthickening (2 * d / 3) K := fun x hx =>
    thickening_subset_cthickening _ _ <| by_contra fun q => hx <| by simp [F, ev x 0 fun z m =>
      indicator_of_notMem (fun t => let ⟨w, hw, _⟩ := mem_thickening_iff.1 t
        q (mem_thickening_iff.2 ⟨w, hw, by linarith [mem_ball'.1 m, dist_triangle x z w]⟩)) _]
  have S : HasCompactSupport F := .of_support_subset_isCompact
    (isCompact_of_isClosed_isBounded isClosed_cthickening hK.isBounded.cthickening) p
  have i : Integrable (fun x => fderiv ℝ u x (F x)) volume := ((hu.continuous_fderiv
    (by simp)).clm_apply C.continuous).integrable_of_hasCompactSupport
    (S.mono fun _ x h => x (by simp [h]))
  have k : IntegrableOn (fun _ => a) K volume := integrableOn_const hK.measure_lt_top.ne
  have f (x) : fderiv ℝ u x (F x) = e x * (s x)⁻¹ * ‖G x‖ ^ 2 := by
    rw [← InnerProductSpace.toDual_symm_apply, inner_smul_right, real_inner_self_eq_norm_sq]
  have l := (setIntegral_mono_on ((I.mono_set W).sub k) i.integrableOn hK.measurableSet
    fun x hx => by
      change ‖G x‖ - a ≤ fderiv ℝ u x (F x); rw [f, ev x 1 fun z m => indicator_of_mem
        (mem_thickening_iff.2 ⟨x, hx, mem_ball.1 m⟩) _, one_mul, inv_mul_eq_div, le_div_iff₀ (v x)]
      nlinarith [show s x ^ 2 = ‖G x‖ ^ 2 + a ^ 2 by
        rw [Real.sq_sqrt (o x).le, real_inner_self_eq_norm_sq], v x, y x,
        (Real.le_sqrt_of_sq_le (le_add_of_nonneg_left real_inner_self_nonneg) : a ≤ s x)]).trans
    ((setIntegral_le_integral i (.of_forall fun x => by
      dsimp only; rw [f]; exact mul_nonneg (mul_nonneg (eb x).1
      (inv_nonneg.2 (v x).le)) (sq_nonneg _))).trans (hp F C S ((closure_minimal p
      isClosed_cthickening).trans ((cthickening_subset_thickening' hd (by linarith) K).trans Q))
    fun x => by rw [norm_smul, Real.norm_of_nonneg (mul_nonneg (eb x).1 (inv_nonneg.2 (v x).le)),
      mul_assoc]; exact (mul_le_of_le_one_right (eb x).1 ((inv_mul_le_one₀ (v x)).2
      (y x))).trans (eb x).2))
  change (∫ x in K, (‖G x‖ - a)) ≤ P at l; rw [integral_sub (I.mono_set W) k, setIntegral_const,
    smul_eq_mul] at l; linarith [(mul_lt_mul_of_pos_right (lt_add_one (b1_v K)) ha).trans_eq
    (mul_div_cancel₀ Y (by positivity))]

private lemma b1_mc {n : ℕ} {S U V : Set (b1_E n)} (hS : MeasurableSet S) (hU : IsOpen U)
    (hV : IsOpen V) (B : Bornology.IsBounded V) (W : closure V ⊆ U) {P e : ℝ} (h0 : 0 ≤ P)
    (hP : riemannianRelativePerimeter n (conformalMetric n fun _ => 1) S U ≤ b1_r P)
    (he : 0 < e) : ∃ (r : ℝ) (h : 0 < r), let u := b1_m n h S; r < 1 ∧ ContDiff ℝ ∞ u ∧
    (∀ x, 0 ≤ u x ∧ u x ≤ 1) ∧ (Bornology.IsBounded S → HasCompactSupport u) ∧
    (∫ x in V, |u x - b1_1 S x| < e) ∧ ∫ x in V, ‖fderiv ℝ u x‖ ≤ P := by
  obtain ⟨d, hd, Q⟩ := B.isCompact_closure.exists_thickening_subset_open hU W
  have f (k : ℕ) : 0 < 1 / ((k : ℝ) + 1) := Nat.one_div_pos_of_nat; have t :=
    tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have l : LocallyIntegrable (b1_1 S) volume := (locallyIntegrable_const 1).indicator hS
  have z := tendsto_integral_of_dominated_convergence (μ := volume.restrict V) (fun _ => (1 : ℝ))
    (fun k => ((b1_mp (f k) hS).1.continuous.aestronglyMeasurable.restrict.sub
      l.aestronglyMeasurable.restrict).norm) (integrableOn_const B.measure_lt_top.ne) (fun k =>
    .of_forall fun x => by
      obtain ⟨a, b⟩ := (b1_mp (f k) hS).2.1 x
      simp only [Pi.sub_apply, Real.norm_eq_abs, abs_abs, abs_le]
      have c : 0 ≤ b1_1 S x ∧ b1_1 S x ≤ 1 := by by_cases h : x ∈ S <;> simp [b1_1, h]
      exact ⟨by linarith, by linarith⟩)
    (ae_restrict_of_ae ((ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
      (φ := fun k => b1_b n (f k)) (K := 2) t (.of_forall fun _ =>
      (mul_div_cancel₀ _ two_ne_zero).ge) l).mono fun _ h => (h.sub_const _).abs))
  simp only [sub_self, abs_zero, integral_zero] at z; obtain ⟨k, p, q⟩ := ((t.eventually
    (gt_mem_nhds (lt_min hd one_pos))).and (z.eventually (gt_mem_nhds he))).exists
  obtain ⟨hc, hb, _⟩ := b1_mp (f k) hS; exact ⟨_, f k, p.trans_le (min_le_right _ _), hc, hb,
    fun g => (b1_b n (f k)).hasCompactSupport_normed.convolution _ (.of_support_subset_isCompact
      g.isCompact_closure fun _ h => subset_closure (by_contra fun m =>
      h (indicator_of_notMem m _))), q, b1_tv hV B hc fun _ =>
      b1_pr hS hd (f k) (p.trans_le (min_le_left _ _)) Q h0 hP⟩

/-- Smooth radial mollification of the indicator of a measurable set `Ω` with finite relative
Euclidean De Giorgi perimeter `≤ P₀` on an open set `U`: on any bounded open `V` with
`closure V ⊆ U`, `1_Ω` is approximated in `L¹(V)` by `C^∞` functions `u : ℝ^n → [0, 1]` satisfying
`∫_V ‖fderiv ℝ u x‖ ≤ P₀`, with compact support whenever `Ω` is bounded. -/
theorem exists_smooth_approx_of_euclideanRelativePerimeter {n : ℕ} (hn : 1 ≤ n)
    {Ω U V : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : MeasurableSet Ω) (hU : IsOpen U) (hV : IsOpen V)
    (hV_bdd : Bornology.IsBounded V) (hVU : closure V ⊆ U)
    {P₀ : ℝ} (hP₀ : 0 ≤ P₀)
    (hP : riemannianRelativePerimeter n (conformalMetric n (fun _ => 1)) Ω U ≤
      ENNReal.ofReal P₀)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ u : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiff ℝ ∞ u ∧
      (∀ x, 0 ≤ u x ∧ u x ≤ 1) ∧
      (Bornology.IsBounded Ω → HasCompactSupport u) ∧
      (∫ x in V, |u x - Ω.indicator (fun _ => (1 : ℝ)) x| ∂volume < ε) ∧
      (∫ x in V, ‖fderiv ℝ u x‖ ∂volume ≤ P₀) := by
  have _ := hn; obtain ⟨_, _, _, h⟩ := b1_mc hΩ hU hV hV_bdd hVU hP₀ hP hε; exact ⟨_, h⟩

private lemma b1_i1 {n : ℕ} {S V K : Set (b1_E n)} (hS : MeasurableSet S)
    (B : Bornology.IsBounded V) (hK : MeasurableSet K) (A : K ⊆ S) (W : K ⊆ V) {u : b1_E n → ℝ}
    (hu : Continuous u) (hb : ∀ x, 0 ≤ u x ∧ u x ≤ 1) {p : ℝ} (hp : 1 ≤ p) :
    b1_v K ≤ (∫ x in K, u x ^ p) + p * ∫ x in V, |u x - b1_1 S x| := by
  have q : 0 < p := zero_lt_one.trans_le hp; have i :=
    (b1_ci B (hu.rpow_const fun _ => Or.inr q.le)).mono_set W
  have j : IntegrableOn (fun x => |u x - b1_1 S x|) V volume :=
    ((b1_ci B hu).sub ((integrableOn_const B.measure_lt_top.ne).indicator hS)).norm
  have z := setIntegral_mono_on (integrableOn_const (B.subset W).measure_lt_top.ne)
    (i.add ((j.mono_set W).const_mul p)) hK fun x hx =>
    show (1 : ℝ) ≤ u x ^ p + p * |u x - b1_1 S x| by
      rw [b1_1, indicator_of_mem (A hx), abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (hb x).2)]
      have h := mul_le_mul_of_nonneg_left (Real.geom_mean_le_arith_mean2_weighted
        (inv_nonneg.2 q.le) (sub_nonneg.2 (inv_le_one_of_one_le₀ hp)) (Real.rpow_nonneg (hb x).1 p)
        zero_le_one (add_sub_cancel _ _)) q.le
      rw [← Real.rpow_mul (hb x).1, mul_inv_cancel₀ q.ne', Real.rpow_one, Real.one_rpow, mul_one,
        mul_one, mul_add, ← mul_assoc, mul_inv_cancel₀ q.ne', mul_sub, mul_one,
        mul_inv_cancel₀ q.ne'] at h; linarith
  rw [setIntegral_const, smul_eq_mul, mul_one] at z
  change b1_v K ≤ ∫ x in K, (u x ^ p + p * |u x - b1_1 S x|) at z
  rw [integral_add i ((j.mono_set W).const_mul p), integral_const_mul] at z
  exact z.trans (add_le_add_right (mul_le_mul_of_nonneg_left (setIntegral_mono_set j
    (.of_forall fun _ => abs_nonneg _) W.eventuallyLE) q.le) _)

private lemma b1_hq (m : ℕ) {k : ℕ} {X : Type*} [MeasurableSpace X] {M : Measure X} {u : X → ℝ≥0∞}
    (U : Measurable u) {v : Fin k → X → ℝ≥0∞} (V : ∀ j, Measurable (v j)) :
    let p : ℝ := ↑(m + 2); let s : ℝ := ↑(m + 1)
    (∫⁻ a, u a ^ p⁻¹ * ∏ j, v j a ^ p⁻¹ ∂M) ^ (m + 2) ≤
      (∫⁻ a, u a ∂M) * (∫⁻ a, ∏ j, v j a ^ s⁻¹ ∂M) ^ (m + 1) := by
  intro p s; set q := p / s
  have S : 0 < s := Nat.cast_pos.2 m.succ_pos; have P : 0 < p := Nat.cast_pos.2 (m + 1).succ_pos
  have C : p.HolderConjugate q := (Real.holderConjugate_iff.2 ⟨(one_lt_div S).2
    (by dsimp [s, p]; push_cast; linarith), by dsimp [q, p, s]; field_simp; push_cast; ring⟩).symm
  rw [← ENNReal.rpow_natCast]; refine (ENNReal.rpow_le_rpow (ENNReal.lintegral_mul_le_Lp_mul_Lq M C
    (U.pow_const _).aemeasurable
    (Finset.measurable_prod _ fun j _ => (V j).pow_const _).aemeasurable) P.le).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ P.le, ← ENNReal.rpow_mul, one_div_mul_cancel P.ne',
    ENNReal.rpow_one, ← ENNReal.rpow_mul, one_div_div, div_mul_cancel₀ _ P.ne',
    ENNReal.rpow_natCast]; exact congrArg₂ _ (lintegral_congr fun _ => by
    rw [← ENNReal.rpow_mul, inv_mul_cancel₀ P.ne', ENNReal.rpow_one]) (congrArg (· ^ _)
    (lintegral_congr fun _ => (ENNReal.prod_rpow_of_nonneg (div_pos P S).le).symm.trans
      (Finset.prod_congr rfl fun _ _ => by
        rw [← ENNReal.rpow_mul, div_eq_mul_inv, inv_mul_cancel_left₀ P.ne'])))

private lemma b1_hl : ∀ d (f : Fin (d + 1) → ℝ → ℝ≥0∞), (∀ j, Measurable (f j)) →
    (∫⁻ a, ∏ j, f j a ^ ((d + 1 : ℕ) : ℝ)⁻¹) ^ (d + 1) ≤ ∏ j, ∫⁻ a, f j a
  | 0, _, _ => by simp
  | m + 1, f, hf => by
      rw [lintegral_congr fun _ => (Fin.prod_univ_castSucc _).trans (mul_comm _ _),
        Fin.prod_univ_castSucc, mul_comm]
      exact (b1_hq m (hf _) fun _ => hf _).trans (mul_le_mul_right (b1_hl m _ fun _ => hf _) _)

private lemma b1_lw : ∀ d (g : Fin (d + 2) → (Fin (d + 1) → ℝ) → ℝ≥0∞), (∀ k, Measurable (g k)) →
    (∫⁻ x : Fin (d + 2) → ℝ, ∏ k, g k (k.removeNth x) ^ ((d + 1 : ℕ) : ℝ)⁻¹) ^ (d + 1) ≤
      ∏ k, ∫⁻ y, g k y
  | 0, g, C => by
      obtain ⟨P, E⟩ := b1_pa (1 : Fin 2); have B : Measurable fun t : ℝ => g 0 fun _ => t :=
        (C 0).comp (measurable_pi_lambda _ fun _ => measurable_id)
      rw [pow_one, ← P.lintegral_comp_emb E, lintegral_congr fun p : ℝ × (Fin 1 → ℝ) =>
        show _ = g 0 (fun _ => p.1) * g 1 p.2 by
          rw [Fin.prod_univ_two]; simp only [zero_add, Nat.cast_one, inv_one, ENNReal.rpow_one]
          congr 2 <;> exact funext fun i => by rw [show i = 0 from Fin.ext (by omega)]; rfl,
        lintegral_prod (fun p : ℝ × (Fin 1 → ℝ) => g 0 (fun _ => p.1) * g 1 p.2)
          ((B.comp measurable_fst).mul ((C 1).comp measurable_snd)).aemeasurable,
        Fin.prod_univ_two]; simp only [lintegral_const_mul _ (C 1)]; rw [lintegral_mul_const _ B,
        show (∫⁻ t : ℝ, g 0 fun _ => t) = ∫⁻ y : Fin 1 → ℝ, g 0 y from
          (volume_preserving_funUnique (Fin 1) ℝ).symm.lintegral_comp_emb
            (MeasurableEquiv.funUnique (Fin 1) ℝ).symm.measurableEmbedding (g 0)]
  | m + 1, g, C => by
      let p : ℝ := ↑(m + 2); have Q : 0 < p := by positivity
      set L := Fin.last (m + 2); set I := Fin.last (m + 1); obtain ⟨P, E⟩ := b1_pa L
      obtain ⟨M, F⟩ := b1_pa I; let G (j : Fin (m + 2)) z := ∫⁻ t, g j.castSucc (I.insertNth t z)
      have H (j) : Measurable (G j) := ((C _).comp F.measurable).lintegral_prod_left'
      rw [← P.lintegral_comp_emb E]; refine ((pow_le_pow_left' ((lintegral_prod_symm _
        (Finset.measurable_prod _ fun k _ => ((C k).comp (measurable_pi_lambda _ fun _ =>
          (measurable_pi_apply _).comp E.measurable)).pow_const _).aemeasurable).trans_le
        (lintegral_mono fun y : Fin (m + 2) → ℝ => show _ ≤ g L y ^ p⁻¹ *
          ∏ j, G j (j.removeNth y) ^ p⁻¹ from ?_)) _).trans (b1_hq m (C L) fun j => (H j).comp
        (measurable_pi_lambda _ fun r => measurable_pi_apply (j.succAbove r)))).trans ?_
      · have A (j : Fin (m + 2)) : Measurable fun t => g j.castSucc (I.insertNth t
          (j.removeNth y)) := (C _).comp (F.measurable.comp (measurable_id.prodMk
          (measurable_const (a := j.removeNth y))))
        change (∫⁻ t, ∏ k, g k (k.removeNth (L.insertNth (α := fun _ => ℝ) t y)) ^ p⁻¹) ≤ _
        rw [lintegral_congr fun t => show _ = g L y ^ p⁻¹ * ∏ j : Fin (m + 2),
          g j.castSucc (I.insertNth t (j.removeNth y)) ^ p⁻¹ by
          rw [Fin.prod_univ_castSucc, mul_comm, L.removeNth_insertNth]; exact congrArg (_ * ·)
            (Finset.prod_congr rfl fun _ _ => congrArg (· ^ p⁻¹) (congrArg _ (funext
              (Fin.lastCases (by simp [L, I, Fin.removeNth]) fun _ => by
                simp [L, I, Fin.removeNth, Fin.castSucc_succAbove_castSucc])))),
          lintegral_const_mul _ (Finset.measurable_prod _ fun j _ => (A j).pow_const _)]
        refine mul_le_mul_right ((le_of_eq ?_).trans ((ENNReal.rpow_le_rpow (b1_hl (m + 1) _ A)
          (inv_nonneg.2 Q.le)).trans_eq (ENNReal.prod_rpow_of_nonneg (inv_nonneg.2 Q.le)).symm)) _
        rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, mul_inv_cancel₀ Q.ne', ENNReal.rpow_one]
      · rw [mul_comm, Fin.prod_univ_castSucc]; exact mul_le_mul_left ((b1_lw m G H).trans_eq
          (Fintype.prod_congr _ _ fun _ => (lintegral_prod_symm _
            ((C _).comp F.measurable).aemeasurable).symm.trans (M.lintegral_comp_emb F _))) _

private lemma b1_ft {a b : ℝ} (h : a ≤ b) {φ df g : ℝ → ℝ} (hd : ∀ t, HasDerivAt φ (df t) t)
    (hf : Continuous df) (hg : Continuous g) (hl : ∀ t, |df t| ≤ g t) :
    |φ b - φ a| ≤ ∫ t in Ioc a b, g t := by
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    (hf.intervalIntegrable _ _), intervalIntegral.integral_of_le h, ← Real.norm_eq_abs]
  exact (norm_integral_le_integral_norm _).trans
    (setIntegral_mono hf.norm.integrableOn_Ioc hg.integrableOn_Ioc hl)

private lemma b1_ry {m : ℕ} {u : b1_E (m + 1) → ℝ} (hu : ContDiff ℝ 1 u) (i : Fin (m + 1))
    (y : Fin m → ℝ) {s a b : ℝ} (hs : |s| = 1) (h : a ≤ b) : let g t := b1_i i (s * t, y)
    b1_r |u (g b) - u (g a)| ≤ ∫⁻ t in Ioc a b, b1_r ‖fderiv ℝ u (g t)‖ := by
  intro g; let v : b1_E (m + 1) := s • .single i 1
  have fe : g = fun t => b1_i i (0, y) + t • v := by
    ext t j; rcases eq_or_ne j i with rfl | q; · simp [g, b1_i, v, mul_comm]
    · obtain ⟨_, rfl⟩ := Fin.exists_succAbove_eq q; simp [g, b1_i, v, q]
  have hc : Continuous g := fe ▸ continuous_const.add (continuous_id.smul continuous_const)
  have hg := (hu.continuous_fderiv one_ne_zero).norm.comp hc
  exact (b1_o (b1_ft h (df := fun t => fderiv ℝ u (g t) v) (fun t => (hu.differentiable one_ne_zero
    _).hasFDerivAt.comp_hasDerivAt t (by
      rw [fe]; simpa using ((hasDerivAt_id t).smul_const v).const_add (b1_i i (0, y))))
    (((hu.continuous_fderiv one_ne_zero).comp hc).clm_apply continuous_const) hg fun t => by
      simpa [v, norm_smul, PiLp.norm_single, hs] using (fderiv ℝ u (g t)).le_opNorm v)).trans_eq
    (b1_oi hg.integrableOn_Ioc fun _ => norm_nonneg _)

/-- Smooth Gagliardo-Nirenberg-Loomis-Whitney inequality on `ℝ^n` (`n ≥ 2`): for every nonnegative
`C¹` compactly supported function `w : ℝ^n → ℝ`,
`∫ w^{n / (n - 1)} ≤ (∫ ‖fderiv ℝ w‖)^{n / (n - 1)}`. -/
theorem gagliardo_nirenberg_smooth {n : ℕ} (hn : 2 ≤ n)
    {w : EuclideanSpace ℝ (Fin n) → ℝ} (hw : ContDiff ℝ 1 w)
    (hsupp : HasCompactSupport w) (hnonneg : ∀ x, 0 ≤ w x) :
    (∫ x, (w x) ^ ((n : ℝ) / ((n : ℝ) - 1)) ∂volume) ≤
      (∫ x, ‖fderiv ℝ w x‖ ∂volume) ^ ((n : ℝ) / ((n : ℝ) - 1)) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hn; let s : ℝ := ↑(d + 1)
  set e := ((d + 2 : ℕ) : ℝ) / (((d + 2 : ℕ) : ℝ) - 1)
  have D : ((d + 2 : ℕ) : ℝ) - 1 = s := by push_cast [s]; ring
  have S : 0 < s := by positivity
  have E : 0 < e := div_pos (by positivity) (D ▸ S)
  have G := (hw.continuous_fderiv one_ne_zero).norm; obtain ⟨R, P, B⟩ :=
    hsupp.isCompact.isBounded.subset_ball_lt 0 0; have I : 0 ≤ ∫ z, ‖fderiv ℝ w z‖ :=
    integral_nonneg fun _ => norm_nonneg _
  refine (b1_f (Real.rpow_nonneg I e)).1 ((ENNReal.rpow_le_rpow_iff S).1 ?_); rw [b1_oi ((
    hw.continuous.rpow_const fun _ =>
    Or.inr E.le).integrable_of_hasCompactSupport (hsupp.mono fun _ x h => x (by simp [h, E.ne'])))
    fun z => Real.rpow_nonneg (hnonneg z) e, ← (PiLp.volume_preserving_toLp
      (Fin (d + 2))).lintegral_comp_emb (MeasurableEquiv.toLp 2 _).measurableEmbedding,
    ENNReal.rpow_natCast]; refine (pow_le_pow_left' (lintegral_mono fun x => ?_) _).trans ((b1_lw d
    (fun k y => ∫⁻ t, b1_r ‖fderiv ℝ w (b1_i k (t, y))‖) fun k =>
    (G.measurable.ennreal_ofReal.comp (b1_im k).2.measurable).lintegral_prod_left').trans_eq ?_)
  · rw [show b1_r (w _ ^ e) = ∏ _ : Fin (d + 2), b1_r (w (WithLp.toLp 2 x)) ^ s⁻¹ by
      rw [b1_r, ← ENNReal.ofReal_rpow_of_nonneg (hnonneg _) E.le, Finset.prod_const,
        Finset.card_fin, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, inv_mul_eq_div, ← D]]
    refine Finset.prod_le_prod' fun k _ => ENNReal.rpow_le_rpow ?_ (inv_nonneg.2 S.le)
    set M := max R |x k|; have h := b1_ry hw k (k.removeNth x) abs_one (a := -M) (b := x k)
      (by linarith [le_max_right R |x k|, neg_abs_le (x k)])
    simp only [one_mul, show b1_i k (x k, k.removeNth x) = WithLp.toLp 2 x by simp [b1_i],
      image_eq_zero_of_notMem_tsupport fun m : b1_i k (-M, k.removeNth x) ∈ tsupport w =>
        (mem_ball_zero_iff.1 (B m)).not_ge (by
          have u := PiLp.norm_apply_le (b1_i k (-M, k.removeNth x)) k
          rw [show ‖(b1_i k (-M, k.removeNth x)).ofLp k‖ = |M| by simp [b1_i]] at u
          have q : 0 < M := P.trans_le (le_max_left _ _); linarith [le_max_left R |x k|,
            abs_of_pos q]),
      sub_zero, abs_of_nonneg (hnonneg _)] at h; exact h.trans (setLIntegral_le_lintegral _ _)
  · simp_rw [show ∀ k, (∫⁻ y, ∫⁻ t, b1_r ‖fderiv ℝ w (b1_i k (t, y))‖) =
      b1_r (∫ z, ‖fderiv ℝ w z‖) from fun k => let ⟨A, F⟩ := b1_im k
      (lintegral_prod_symm _ (G.measurable.ennreal_ofReal.comp F.measurable).aemeasurable
        ).symm.trans ((A.lintegral_comp_emb F _).trans (b1_oi (G.integrable_of_hasCompactSupport
        (hsupp.fderiv ℝ).norm) fun _ => norm_nonneg _).symm)]
    rw [Finset.prod_const, Finset.card_fin, ← ENNReal.ofReal_rpow_of_nonneg I E.le,
      ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, show e * s = ((d + 2 : ℕ) : ℝ) by
        dsimp [e]; rw [D, div_mul_cancel₀ _ S.ne'], ENNReal.rpow_natCast]

/-- Global Euclidean Gagliardo-Nirenberg isoperimetric inequality for bounded Caccioppoli sets in
`ℝ^n` (`n ≥ 2`): `volume.real Ω ≤ P₀^{n / (n - 1)}` whenever `Per_eucl(Ω) ≤ P₀`. -/
theorem euclidean_isoperimetric_inequality {n : ℕ} (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : MeasurableSet Ω) (hbdd : Bornology.IsBounded Ω)
    {P₀ : ℝ} (hP₀ : 0 ≤ P₀)
    (hP : riemannianDeGiorgiPerimeter n (conformalMetric n (fun _ => 1)) Ω ≤
      ENNReal.ofReal P₀) :
    volume.real Ω ≤ P₀ ^ ((n : ℝ) / ((n : ℝ) - 1)) := by
  have n2 : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.2 hn; set p := (n : ℝ) / (n - 1); have o : 1 ≤ p :=
    (one_le_div (by linarith)).2 (by linarith); have q : 0 < p := zero_lt_one.trans_le o
  obtain ⟨R, _, B⟩ := hbdd.subset_ball_lt 0 0
  refine le_of_forall_pos_lt_add fun δ hδ => ?_; obtain ⟨r, hr, _, C, A, F, L, I⟩ :=
    b1_mc (V := ball 0 (R + 2)) hΩ isOpen_univ isOpen_ball isBounded_ball (subset_univ _) hP₀ hP
      (div_pos hδ q); set u := b1_m n hr Ω; have S := F hbdd
  have T : tsupport (fderiv ℝ u) ⊆ ball 0 (R + 2) := (tsupport_fderiv_subset ℝ).trans
    ((closure_minimal (fun x (hx : u x ≠ 0) => mem_closedBall_zero_iff.2 (le_of_not_gt fun h =>
      hx (b1_zb hr hΩ B h.le))) isClosed_closedBall).trans (closedBall_subset_ball (by linarith)))
  linarith [b1_i1 (V := ball 0 (R + 2)) hΩ isBounded_ball hΩ Subset.rfl
    (B.trans (ball_subset_ball (by linarith))) C.continuous A o, (lt_div_iff₀' q).1 L,
    (setIntegral_le_integral (s := Ω) ((C.continuous.rpow_const fun _ =>
      Or.inr q.le).integrable_of_hasCompactSupport (S.mono fun _ x h => x (by simp [h, q.ne'])))
      (.of_forall fun x => Real.rpow_nonneg (A x).1 p)).trans
      ((gagliardo_nirenberg_smooth hn (C.of_le (by simp)) S fun x => (A x).1).trans
        (Real.rpow_le_rpow (integral_nonneg fun _ => norm_nonneg _)
          ((setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
            simp [image_eq_zero_of_notMem_tsupport fun m => hx (T m)]).symm.trans_le I) q.le))]

private lemma b1_ps {n : ℕ} (c : b1_E n) {r : ℝ} (hr : 0 < r) {u : b1_E n → ℝ}
    (hu : ContDiff ℝ 1 u) : let B := ball c r; ∫⁻ x in B, ∫⁻ y in B, b1_r |u x - u y| ≤
    b1_r ((2 : ℝ) ^ (n + 1) * r * ∫ z in B, ‖fderiv ℝ u z‖) * volume B := by
  intro B; let h (z) := 2 * r * ‖fderiv ℝ u z‖; have N (z) : 0 ≤ h z := by positivity
  have H : Continuous h := continuous_const.mul (hu.continuous_fderiv one_ne_zero).norm
  have L {y} {t : ℝ} (hy : y ∈ B) (ht : 0 ≤ t) (h2 : t ≤ 1 / 2) : ∫⁻ x in B,
      b1_r (h ((1 - t) • x + t • y)) ≤ b1_r ((2 : ℝ) ^ n * ∫ z in B, h z) := by
    have P : 0 < 1 - t := by linarith
    let g (w) := B.indicator h (w + t • y); have G : Integrable (fun x => g ((1 - t) • x))
      volume := (((b1_ci isBounded_ball H).integrable_indicator
      measurableSet_ball).comp_add_right _).comp_smul P.ne'
    have S := (volume : Measure (b1_E n)).integral_comp_smul_of_nonneg g (1 - t) (hR := P.le)
    rw [finrank_euclideanSpace_fin, smul_eq_mul, integral_add_right_eq_self (B.indicator h),
      integral_indicator measurableSet_ball] at S
    have I : IntegrableOn (fun x => h ((1 - t) • x + t • y)) B volume := b1_ci isBounded_ball
      (H.comp ((continuous_id.const_smul (1 - t)).add continuous_const))
    rw [← b1_oi I fun _ => N _]; exact b1_o (((setIntegral_mono_on I
      G.integrableOn measurableSet_ball fun x hx => (indicator_of_mem (convex_ball c r hx hy P.le
        ht (sub_add_cancel 1 t)) h).symm.le).trans (setIntegral_le_integral G (.of_forall fun _ =>
      indicator_nonneg (fun _ _ => N _) _))).trans (S.trans_le (mul_le_mul_of_nonneg_right
      (inv_pow (1 - t) n ▸ pow_le_pow_left₀ (inv_nonneg.2 P.le) ((inv_le_iff_one_le_mul₀ P).2
        (by linarith)) n) (integral_nonneg fun _ => N _))))
  let q (p : ℝ × b1_E n × b1_E n) := b1_r (h ((1 - p.1) • p.2.1 + p.1 • p.2.2))
  have M : Measurable q := H.measurable.ennreal_ofReal.comp
    (((continuous_const.sub continuous_fst).smul continuous_snd.fst).add
      (continuous_fst.smul continuous_snd.snd)).measurable
  refine (setLIntegral_mono' measurableSet_ball fun x hx => setLIntegral_mono' measurableSet_ball
    fun y hy => show _ ≤ ∫⁻ t in Ioc (0 : ℝ) 1, q (t, x, y) by
      have X : ‖y - x‖ ≤ 2 * r := by
        rw [← dist_eq_norm]; linarith [dist_triangle y c x, dist_comm c x, mem_ball.1 hx,
          mem_ball.1 hy]
      let f (t : ℝ) := x + t • (y - x); have C : Continuous f :=
        continuous_const.add (continuous_id.smul continuous_const)
      have E (t : ℝ) : f t = (1 - t) • x + t • y := by
        dsimp [f]; rw [sub_smul, one_smul, smul_sub]; abel
      have A := b1_ft zero_le_one (φ := u ∘ f) (df := fun t => fderiv ℝ u (f t) (y - x))
        (fun t => (hu.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt t
          (by simpa [f] using ((hasDerivAt_id t).smul_const (y - x)).const_add x))
        (((hu.continuous_fderiv one_ne_zero).comp C).clm_apply continuous_const) (H.comp C)
        fun _ => by
          rw [← Real.norm_eq_abs]; dsimp [h]; rw [mul_comm (2 * r)]
          exact ((fderiv ℝ u _).le_opNorm _).trans (mul_le_mul_of_nonneg_left X (norm_nonneg _))
      simp only [Function.comp_apply, f, one_smul, zero_smul, add_zero, add_sub_cancel] at A
      rw [abs_sub_comm] at A; exact (b1_o A).trans_eq ((b1_oi (H.comp C).integrableOn_Ioc
        fun _ => N _).trans (lintegral_congr fun t => congrArg (fun z => b1_r (h z)) (E t)))
    ).trans ?_
  refine (le_of_eq ((lintegral_congr fun x => lintegral_lintegral_swap (f := fun y t => q (t, x, y))
    (M.comp (measurable_snd.prodMk (measurable_const.prodMk measurable_fst))).aemeasurable).trans
    (lintegral_lintegral_swap (M.comp (measurable_fst.snd.prodMk
      (measurable_fst.fst.prodMk measurable_snd))).lintegral_prod_right'.aemeasurable))).trans ?_
  refine (setLIntegral_mono (g := fun _ => b1_r ((2 : ℝ) ^ n * ∫ z in B, h z) * volume B)
    measurable_const fun t ht => ?_).trans_eq (by
      rw [setLIntegral_const, Real.volume_Ioc, sub_zero, ENNReal.ofReal_one, mul_one]; dsimp [h]
      rw [integral_const_mul, pow_succ]; congr 2; ring)
  rcases le_total t (1 / 2) with h1 | h2
  · rw [lintegral_lintegral_swap (f := fun x y => q (t, x, y))
      (M.comp (measurable_const.prodMk measurable_id)).aemeasurable]
    exact (setLIntegral_mono measurable_const fun _ hy => L hy ht.1.le h1).trans_eq
      (setLIntegral_const _ _)
  · exact (setLIntegral_mono' measurableSet_ball fun _ hx => (lintegral_congr fun _ => congrArg
      (b1_r ∘ h) (by rw [sub_sub_cancel, add_comm])).trans_le (L hx (sub_nonneg.2 ht.2)
        (by linarith))).trans_eq (setLIntegral_const _ _)

/-- Relative `L¹`-Poincare inequality on a Euclidean ball: for every `n ≥ 1`, there exists `C > 0`
such that for any open ball `B = ball c R` (`R > 0`) and measurable set `Ω` with
`Per_eucl(Ω; B) ≤ P₀`, `min(vol(Ω ∩ B), vol(B \ Ω)) ≤ C · R · P₀`. -/
theorem ball_relative_poincare (n : ℕ) (hn : 1 ≤ n) :
    ∃ C : ℝ, 0 < C ∧ ∀ (c : EuclideanSpace ℝ (Fin n)) (R : ℝ), 0 < R →
      ∀ (Ω : Set (EuclideanSpace ℝ (Fin n))) (P₀ : ℝ),
        MeasurableSet Ω → 0 ≤ P₀ →
        riemannianRelativePerimeter n (conformalMetric n (fun _ => 1)) Ω (Metric.ball c R) ≤
          ENNReal.ofReal P₀ →
        min (volume.real (Ω ∩ Metric.ball c R)) (volume.real (Metric.ball c R \ Ω)) ≤
          C * R * P₀ := by
  have _ := hn; refine ⟨(2 : ℝ) ^ (n + 2), by positivity, fun c R hR Ω P₀ hΩ hP₀ hP => ?_⟩
  have G (r) (hr : 0 < r) (rR : r < R) : min (b1_v (Ω ∩ ball c r)) (b1_v (ball c r \ Ω)) ≤
      (2 : ℝ) ^ (n + 2) * R * P₀ := by
    let B := ball c r; have F : volume B ≠ ⊤ := measure_ball_lt_top.ne
    have vp : 0 < b1_v B := ENNReal.toReal_pos (measure_ball_pos volume c hr).ne' F
    refine le_of_forall_pos_le_add fun δ hδ => ?_
    obtain ⟨_, hr', _, hc, _, _, L, T⟩ := b1_mc (V := B) hΩ isOpen_ball isOpen_ball isBounded_ball
      (closure_ball_subset_closedBall.trans (closedBall_subset_ball rR)) hP₀ hP (half_pos hδ)
    set u := b1_m n hr' Ω; set m := (∫ y in B, u y) / b1_v B
    have I := b1_ci (V := B) isBounded_ball hc.continuous
    have M : IntegrableOn (fun x => |u x - m|) B volume :=
      b1_ci isBounded_ball (hc.continuous.sub continuous_const).norm
    have Q : ∫ x in B, |u x - m| ≤ (2 : ℝ) ^ (n + 1) * R * P₀ := le_of_mul_le_mul_right
      ((b1_f (by positivity)).1 <| by
        rw [← integral_mul_const, b1_oi (M.mul_const _) fun _ => by positivity,
          ENNReal.ofReal_mul (by positivity), b1_v, Measure.real_def, ENNReal.ofReal_toReal F]
        refine ((setLIntegral_mono' measurableSet_ball fun x _ => ?_).trans (b1_ps c hr
          (hc.of_le (by simp)))).trans (mul_le_mul_left (b1_o (mul_le_mul
          (by gcongr) T (integral_nonneg fun _ => norm_nonneg _) (by positivity))) _)
        have X : IntegrableOn (fun _ => u x) B volume := integrableOn_const F; refine (b1_o
          ((le_of_eq (show _ = ‖∫ y in B, (u x - u y)‖ by
            rw [Real.norm_eq_abs, integral_sub X I, setIntegral_const, smul_eq_mul,
              ← Measure.real_def, show |u x - m| * b1_v B = |(u x - m) * b1_v B| by
                rw [abs_mul, abs_of_pos vp], sub_mul, div_mul_cancel₀ _ vp.ne',
              mul_comm (b1_v B)])).trans (norm_integral_le_integral_norm _))).trans_eq
          (b1_oi (X.sub I).norm fun _ => norm_nonneg _)) vp
    have E : IntegrableOn (fun x => |u x - b1_1 Ω x|) B volume := (I.sub ((integrableOn_const
      F).indicator hΩ)).norm; have W : IntegrableOn (fun x => |u x - m| + |u x - b1_1 Ω x|) B
      volume := M.add E
    have D (S) (hS : MeasurableSet S) (SB : S ⊆ B)
        (h : ∀ x ∈ S, 1 / 2 ≤ |u x - m| + |u x - b1_1 Ω x|) :
        b1_v S ≤ (2 : ℝ) ^ (n + 2) * R * P₀ + δ := by
      have q := (setIntegral_mono_on (integrableOn_const (mt (measure_mono_top SB) F))
        (W.mono_set SB) hS h).trans
        (setIntegral_mono_set W (.of_forall fun _ => by positivity) SB.eventuallyLE)
      rw [setIntegral_const, smul_eq_mul, integral_add M E] at q; rw [pow_succ]; linarith
    rcases le_total m (1 / 2) with hm | hm
    · exact (min_le_left _ _).trans (D _ (hΩ.inter measurableSet_ball) inter_subset_right
        fun x hx => by
          rw [b1_1, indicator_of_mem hx.1]; linarith [le_abs_self (u x - m), neg_le_abs (u x - 1)])
    · exact (min_le_right _ _).trans (D _ (measurableSet_ball.diff hΩ) sdiff_subset fun x hx => by
        rw [b1_1, indicator_of_notMem hx.2, sub_zero]
        linarith [neg_le_abs (u x - m), le_abs_self (u x)])
  let f (k : ℕ) := R - 1 / ((k : ℝ) + 1); have ht (A) : Tendsto (fun k => b1_v (ball c (f k) ∩ A))
    atTop (𝓝 (b1_v (ball c R ∩ A))) := by
    have u : (⋃ k, ball c (f k) ∩ A) = ball c R ∩ A := by
      ext x; simp only [mem_iUnion, mem_inter_iff, mem_ball, f]; exact ⟨fun ⟨k, h, q⟩ =>
        ⟨by linarith [Nat.one_div_pos_of_nat (α := ℝ) (n := k)], q⟩, fun ⟨p, q⟩ =>
        let ⟨k, h⟩ := exists_nat_one_div_lt (sub_pos.2 p); ⟨k, by linarith, q⟩⟩
    exact u ▸ (ENNReal.tendsto_toReal (u.symm ▸ ((measure_mono inter_subset_left).trans_lt
      measure_ball_lt_top).ne)).comp (tendsto_measure_iUnion_atTop fun _ _ h =>
      inter_subset_inter_left _ (ball_subset_ball (by dsimp [f]; gcongr)))
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hR
  have le := le_of_tendsto ((ht Ω).min (ht Ωᶜ)) (eventually_atTop.2 ⟨N, fun k hk =>
    inter_comm (ball c _) Ω ▸ G (f k) (sub_pos.2 ((by gcongr : 1 / ((k : ℝ) + 1) ≤ _).trans_lt hN))
      (sub_lt_self _ (by positivity))⟩); rwa [b1_v, b1_v, inter_comm (ball c R) Ω] at le

/-- Relative `L¹`-Poincare inequality for a sequentially overlapping finite chain of open balls
`B_j = ball (q j) R` inside an open set `U`: if `B_j ∩ B_{j + 1}` is nonempty for every `j + 1 < L`
and `K ⊆ ⋃ j, B_j` is measurable, then `min(vol(Ω ∩ K), vol(K \ Ω)) ≤ C · P₀` whenever
`Per_eucl(Ω; U) ≤ P₀`. -/
theorem ball_chain_relative_poincare {n L : ℕ} (hn : 1 ≤ n) (hL : 1 ≤ L)
    (q : Fin L → EuclideanSpace ℝ (Fin n)) {R : ℝ} (hR : 0 < R)
    {U K : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) (hK : MeasurableSet K)
    (hBU : ∀ j : Fin L, Metric.ball (q j) R ⊆ U)
    (hKB : K ⊆ ⋃ j : Fin L, Metric.ball (q j) R)
    (hchain : ∀ j : ℕ, (hj : j + 1 < L) →
      (Metric.ball (q ⟨j, Nat.lt_of_succ_lt hj⟩) R ∩
        Metric.ball (q ⟨j + 1, hj⟩) R).Nonempty) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Ω : Set (EuclideanSpace ℝ (Fin n))) (P₀ : ℝ),
      MeasurableSet Ω → 0 ≤ P₀ →
      riemannianRelativePerimeter n (conformalMetric n (fun _ => 1)) Ω U ≤
        ENNReal.ofReal P₀ →
      min (volume.real (Ω ∩ K)) (volume.real (K \ Ω)) ≤ C * P₀ := by
  have _ := And.intro hU hK; obtain ⟨D, c0, Z⟩ := ball_relative_poincare n hn; let E := D * R
  let B (j : Fin L) := ball (q j) R; have F {j S} (h : S ⊆ B j) : volume S < ⊤ :=
    (measure_mono h).trans_lt measure_ball_lt_top
  have A := (measure_mono hKB).trans_lt ((measure_iUnion_fintype_le volume B).trans_lt
    (ENNReal.sum_lt_top.2 fun _ _ => F Subset.rfl))
  let g (t : ℕ) := if h : t + 1 < L then b1_v (B ⟨t, Nat.lt_of_succ_lt h⟩ ∩ B ⟨t + 1, h⟩) else 1
  let s := insert (1 : ℝ) ((Finset.range L).image g); set a := s.min' (Finset.insert_nonempty _ _)
  have H : 0 < a := (Finset.lt_min'_iff _ _).2 fun _ hx => by
    rcases Finset.mem_insert.1 hx with rfl | hx; · exact one_pos
    · obtain ⟨t, _, rfl⟩ := Finset.mem_image.1 hx; by_cases h : t + 1 < L
      · simp only [g, dif_pos h]; exact ENNReal.toReal_pos ((isOpen_ball.inter
          isOpen_ball).measure_pos volume (hchain t h)).ne' (F inter_subset_left).ne
      · simp [g, h]
  let C := max (L * E) (2 * E * b1_v K / a); refine ⟨C, lt_max_of_lt_left (by positivity),
    fun Ω P₀ hΩ hP₀ hP => ?_⟩
  have M (j) : min (b1_v (Ω ∩ B j)) (b1_v (B j \ Ω)) ≤ E * P₀ := Z (q j) R hR Ω P₀ hΩ hP₀
    ((iSup₂_mono' fun X h => ⟨X, ⟨h.1, h.2.1, h.2.2.1.trans (hBU j), h.2.2.2⟩, le_rfl⟩).trans hP)
  by_cases hb : a ≤ 2 * E * P₀
  · exact ((min_le_left _ _).trans ((measureReal_mono inter_subset_right A.ne).trans
      (by rw [div_mul_eq_mul_div, le_div_iff₀ H]
          nlinarith [measureReal_nonneg (μ := volume) (s := K)]))).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hP₀)
  · have W (S) (hm : ∀ j, min (b1_v (S ∩ B j)) (b1_v (B j \ S)) ≤ E * P₀)
        (h0 : b1_v (S ∩ B ⟨0, hL⟩) ≤ b1_v (B ⟨0, hL⟩ \ S)) : b1_v (S ∩ K) ≤ C * P₀ := by
      have T (t) : ∀ ht : t < L, b1_v (S ∩ B ⟨t, ht⟩) ≤ E * P₀ := by
        induction t with
        | zero => intro ht; simpa only [min_eq_left h0] using hm ⟨0, ht⟩
        | succ k I =>
          intro hk; have c := hm ⟨k + 1, hk⟩
          rcases le_total (b1_v (S ∩ B ⟨k + 1, hk⟩)) (b1_v (B ⟨k + 1, hk⟩ \ S)) with h | h
          · rwa [min_eq_left h] at c
          · rw [min_eq_right h] at c; linarith [I (Nat.lt_of_succ_lt hk), ((s.min'_le _
              (Finset.mem_insert_of_mem (Finset.mem_image_of_mem g (Finset.mem_range.2
                (Nat.lt_of_succ_lt hk))))).trans_eq (dif_pos hk)).trans ((measureReal_mono
              (fun x hx => (em (x ∈ S)).elim (fun m => Or.inl ⟨m, hx.1⟩) fun m => Or.inr ⟨hx.2, m⟩)
              ((measure_union_le _ _).trans_lt (ENNReal.add_lt_top.2 ⟨F inter_subset_right,
                F sdiff_subset⟩)).ne).trans (measureReal_union_le _ _))]
      refine ((show b1_v (S ∩ K) ≤ ∑ j : Fin L, b1_v (S ∩ B j) by
        simp_rw [b1_v, Measure.real]; rw [← ENNReal.toReal_sum fun _ _ =>
          (F inter_subset_right).ne]; exact ENNReal.toReal_mono (ENNReal.sum_lt_top.2 fun _ _ =>
          F inter_subset_right).ne ((measure_mono fun x hx =>
            let ⟨j, hj⟩ := mem_iUnion.1 (hKB hx.2); mem_iUnion.2 ⟨j, hx.1, hj⟩).trans
            (measure_iUnion_fintype_le _ _))).trans
        (Finset.sum_le_sum fun j _ => T j.1 j.2)).trans ?_
      simpa [← mul_assoc] using mul_le_mul_of_nonneg_right (le_max_left _ _) hP₀
    rcases le_total (b1_v (Ω ∩ B ⟨0, hL⟩)) (b1_v (B ⟨0, hL⟩ \ Ω)) with h0 | h0
    · exact (min_le_left _ _).trans (W Ω M h0)
    · exact (min_le_right _ _).trans (show b1_v (K ∩ Ωᶜ) ≤ _ from inter_comm K Ωᶜ ▸ W Ωᶜ
        (fun j => by rw [inter_comm Ωᶜ, Set.sdiff_compl, inter_comm _ Ω, min_comm]; exact M j)
        (by rw [inter_comm Ωᶜ, Set.sdiff_compl, inter_comm _ Ω]; exact h0))

/-- Exterior coordinate-ray Poincare inequality: if an open set `E ⊆ ℝ^n` is outward-closed in
coordinate `i₀` (meaning `x ∈ E` and `|x i₀| ≤ |t|` imply updating coordinate `i₀` of `x` to `t`
stays in `E`), then for every bounded measurable `Ω` with `Per_eucl(Ω; E) ≤ P₀` and every `H > 0`,
`volume.real (Ω ∩ E ∩ {x | |x i₀| < H}) ≤ H * P₀`. -/
theorem exterior_ray_volume_le_perimeter {n : ℕ} (hn : 1 ≤ n) (i₀ : Fin n)
    {E : Set (EuclideanSpace ℝ (Fin n))} (hE : IsOpen E)
    (hout : ∀ x ∈ E, ∀ t : ℝ, |x i₀| ≤ |t| →
      WithLp.toLp 2 (Function.update x.ofLp i₀ t) ∈ E)
    {H : ℝ} (hH : 0 < H)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : MeasurableSet Ω) (hbdd : Bornology.IsBounded Ω)
    {P₀ : ℝ} (hP₀ : 0 ≤ P₀)
    (hP : riemannianRelativePerimeter n (conformalMetric n (fun _ => 1)) Ω E ≤
      ENNReal.ofReal P₀) :
    volume.real (Ω ∩ E ∩ {x : EuclideanSpace ℝ (Fin n) | |x i₀| < H}) ≤ H * P₀ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  let U (p : b1_E (m + 1) × ℝ) : b1_E (m + 1) := WithLp.toLp 2 (Function.update p.1.ofLp i₀ p.2)
  have C : Continuous U := (PiLp.continuous_toLp 2 _).comp <| continuous_pi fun j => by
    rcases eq_or_ne j i₀ with rfl | h; · simpa only [Function.update_self] using continuous_snd
    · exact (show (fun p : b1_E (m + 1) × ℝ => Function.update p.1.ofLp i₀ p.2 j) = _ from
        funext fun _ => Function.update_of_ne h _ _) ▸
        (EuclideanSpace.proj j).continuous.comp continuous_fst
  have J := continuous_abs.comp (EuclideanSpace.proj (𝕜 := ℝ) i₀).continuous; set A :=
    Ω ∩ E ∩ {x : b1_E (m + 1) | |x i₀| < H}
  have O : MeasurableSet A := (hΩ.inter hE.measurableSet).inter
    (isOpen_lt J continuous_const).measurableSet
  have T : volume A < ⊤ := (hbdd.subset fun _ h => h.1.1).measure_lt_top
  obtain ⟨R, _, ΩR⟩ := hbdd.subset_ball_lt H 0; set M := R + 2; have k : H < M := by linarith
  refine le_of_forall_pos_lt_add fun D h1 => ?_; obtain ⟨K, W, hK, df⟩ :=
    O.exists_isCompact_sdiff_lt T.ne (ENNReal.ofReal_pos.2 h1).ne'
  suffices b1_v K ≤ H * P₀ by
    rw [← union_sdiff_cancel W, measureReal_union disjoint_sdiff_self_right
      (O.diff hK.measurableSet) hK.measure_lt_top.ne ((measure_mono sdiff_subset).trans_lt T).ne]
    linarith [show volume.real (A \ K) < D from ENNReal.toReal_lt_of_lt_ofReal df]
  let L := U '' {p ∈ K ×ˢ Icc (-M) M | |p.1 i₀| ≤ |p.2|}
  have S : IsCompact L := ((hK.prod isCompact_Icc).inter_right
    (isClosed_le (J.comp continuous_fst) (continuous_abs.comp continuous_snd))).image C
  obtain ⟨d, hp, pE⟩ := S.exists_cthickening_subset_open hE fun _ ⟨p, h, e⟩ =>
    e ▸ hout p.1 (W h.1.1).1.2 p.2 h.2
  set V := thickening d L; have B := S.isBounded.thickening (δ := d)
  have w (x) (hx : x ∈ K) (t) (a : |x i₀| ≤ |t|) (b : |t| ≤ M) : U (x, t) ∈ V :=
    self_subset_thickening hp L ⟨(x, t), ⟨⟨hx, abs_le.1 b⟩, a⟩, rfl⟩
  refine le_of_forall_pos_lt_add fun N h2 => ?_; obtain ⟨r, hr, r1, hc, hb, _, l1, tv⟩ :=
    b1_mc hΩ hE isOpen_thickening B ((closure_minimal (thickening_subset_cthickening d L)
      isClosed_cthickening).trans pE) hP₀ hP h2
  set u := b1_m (m + 1) hr Ω; have I : ContDiff ℝ 1 u := hc.of_le (by simp)
  have X := (I.continuous_fderiv one_ne_zero).norm; obtain ⟨mp, em⟩ := b1_im i₀
  set G := V.indicator fun z => b1_r ‖fderiv ℝ u z‖; set F := K.indicator fun x => b1_r (u x)
  have Z : Measurable fun a => G (b1_i i₀ a) := (X.measurable.ennreal_ofReal.indicator
    isOpen_thickening.measurableSet).comp em.measurable
  have Y {s} (f : ℝ → ℝ≥0∞) (hs : MeasurableSet s) : ∫⁻ t in s, f (-t) = ∫⁻ t in -s, f t := by
    rw [← lintegral_indicator hs, ← lintegral_indicator hs.neg, ← lintegral_neg_eq_self]
    exact lintegral_congr fun x => by by_cases h : -x ∈ s <;> simp [h]
  have hf (y) {Q : ℝ} (h3 : |Q| = 1) : (∫⁻ s in Ico (0 : ℝ) H, F (b1_i i₀ (Q * s, y))) ≤
      b1_r H * ∫⁻ t in Ioi (0 : ℝ), G (b1_i i₀ (Q * t, y)) :=
    (setLIntegral_mono (g := fun _ => ∫⁻ t in Ioi (0 : ℝ), G (b1_i i₀ (Q * t, y)))
      measurable_const fun s hs => by
        have o {t} (ht : 0 ≤ t) : |Q * t| = t := by rw [abs_mul, h3, one_mul, abs_of_nonneg ht]
        by_cases hm : b1_i i₀ (Q * s, y) ∈ K
        · have h := b1_ry I i₀ y h3 (hs.2.trans k).le
          have c : M ≤ ‖b1_i i₀ (Q * M, y)‖ := by
            simpa [b1_i, h3, abs_of_pos (hH.trans k)] using
              PiLp.norm_apply_le (b1_i i₀ (Q * M, y)) i₀
          dsimp only at h; rw [show u (b1_i i₀ (Q * M, y)) = 0 from b1_zb hr hΩ ΩR (by linarith),
            zero_sub, abs_neg, abs_of_nonneg (hb _).1] at h
          dsimp only [F]; rw [indicator_of_mem hm]; refine (h.trans_eq (setLIntegral_congr_fun
            measurableSet_Ioc fun t ht => (indicator_of_mem (f := fun z => b1_r
              ‖fderiv ℝ u z‖) ?_).symm)).trans (lintegral_mono_set fun _ q => hs.1.trans_lt q.1)
          have t0 := hs.1.trans ht.1.le
          exact (show U (b1_i i₀ (Q * s, y), Q * t) = b1_i i₀ (Q * t, y) by
            ext j; rcases eq_or_ne j i₀ with rfl | q; · simp [U, b1_i]
            · obtain ⟨_, rfl⟩ := Fin.exists_succAbove_eq q; simp [U, b1_i]) ▸ w _ hm (Q * t)
            (by simp [b1_i, o hs.1, o t0, ht.1.le]) ((o t0).symm ▸ ht.2)
        · simp [F, hm]).trans_eq (by rw [setLIntegral_const, Real.volume_Ico, sub_zero, mul_comm])
  have l : ∫ x in K, u x ≤ H * P₀ := (b1_f (by positivity)).1 <| by
    rw [b1_oi (hc.continuous.continuousOn.integrableOn_compact hK) fun x => (hb x).1,
      ← lintegral_indicator hK.measurableSet, ← mp.lintegral_comp_emb em F,
      lintegral_prod_symm (fun a => F (b1_i i₀ a))
      ((hc.continuous.measurable.ennreal_ofReal.indicator hK.measurableSet).comp
        em.measurable).aemeasurable]
    refine (lintegral_mono fun y => show _ ≤ b1_r H * ∫⁻ t, G (b1_i i₀ (t, y)) from ?_).trans ?_
    · have h1 := hf y abs_one; simp only [one_mul] at h1; have h2 := (lintegral_mono_set
        Ioo_subset_Ico_self).trans (hf y ((abs_neg (1 : ℝ)).trans abs_one))
      simp only [neg_one_mul] at h2; rw [Y (fun s => F (b1_i i₀ (s, y))) measurableSet_Ioo,
        Y (fun t => G (b1_i i₀ (t, y))) measurableSet_Ioi, neg_Ioo, neg_Ioi, neg_zero] at h2
      refine ((show _ ≤ (∫⁻ s in Ico (0 : ℝ) H, _) + ∫⁻ s in Ioo (-H) 0, _ by
        rw [← lintegral_union measurableSet_Ioo (disjoint_left.2 fun _ a b => a.1.not_gt b.2),
          ← lintegral_indicator (measurableSet_Ico.union measurableSet_Ioo)]
        refine lintegral_mono fun s => ?_; by_cases hm : b1_i i₀ (s, y) ∈ K
        · obtain ⟨a, b⟩ := abs_lt.1 (show |s| < H by simpa [b1_i] using (W hm).2)
          exact (indicator_of_mem (show s ∈ Ico 0 H ∪ Ioo (-H) 0 from (lt_or_ge s 0).elim
            (fun h => Or.inr ⟨a, h⟩) fun h => Or.inl ⟨h, b⟩) fun t => F (b1_i i₀ (t, y))).ge
        · simp [F, hm]).trans (add_le_add h1 h2)).trans ?_
      rw [← mul_add, ← lintegral_union measurableSet_Iio
        (disjoint_left.2 fun _ (a : _ ∈ Ioi (0 : ℝ)) (b : _ ∈ Iio (0 : ℝ)) => a.out.not_gt b.out)]
      exact mul_le_mul_right (setLIntegral_le_lintegral _ _) _
    · rw [lintegral_const_mul _ Z.lintegral_prod_left', ← lintegral_prod_symm _ Z.aemeasurable,
        mp.lintegral_comp_emb em G, show G = _ from rfl, lintegral_indicator
        isOpen_thickening.measurableSet,
        ← b1_oi (b1_ci B X) fun _ => norm_nonneg _, ← ENNReal.ofReal_mul hH.le]
      exact b1_o (mul_le_mul_of_nonneg_left tv hH.le)
  have v := b1_i1 hΩ B hK.measurableSet (fun _ h => (W h).1.1) (fun x hx =>
    (show U (x, x i₀) = x by ext j; simp [U]) ▸ w x hx _ le_rfl ((W hx).2.trans k).le)
    hc.continuous hb le_rfl; simp only [Real.rpow_one, one_mul] at v
  linarith [show ∫ x in V, |u x - b1_1 Ω x| < N from l1]

private abbrev sph_E (n : ℕ) := EuclideanSpace ℝ (Fin n)

private abbrev sph_I : Set ℝ := Icc 0 1

private abbrev sph_O : Set ℝ := Ioo 0 1

private noncomputable def sph_cl (t : ℝ) : ℝ := max 0 (min 1 t)

private theorem sph_cm (t : ℝ) : sph_cl t ∈ sph_I :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

private theorem sph_cl0 {t : ℝ} (h : t ≤ 0) : sph_cl t = 0 := by
  simp [sph_cl, min_eq_right (h.trans zero_le_one), h]

private theorem sph_cl1 {t : ℝ} (h : 1 ≤ t) : sph_cl t = 1 := by simp [sph_cl, h]

private theorem sph_cc : Continuous sph_cl :=
  continuous_const.max (continuous_const.min continuous_id)

private theorem sph_mem {d : ℕ} {v : sph_E (d + 1)} :
    v ∈ unitSphere d ↔ ‖v‖ = 1 := mem_sphere_zero_iff_norm

private theorem sph_un {d : ℕ} {v : sph_E (d + 1)} (hv : v ≠ 0) : ‖v‖⁻¹ • v ∈ unitSphere d := by
  rw [sph_mem, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]

private theorem sph_nm {d : ℕ} (x : unitSphere d) : ‖x.1‖ = 1 := sph_mem.mp x.2

private theorem sph_nz {d : ℕ} (x : unitSphere d) : x.1 ≠ 0 :=
  norm_ne_zero_iff.mp ((sph_nm x).symm ▸ one_ne_zero)

private theorem sph_ucont {X : Type*} [TopologicalSpace X] {d : ℕ}
    {u : X → sph_E (d + 1)} (hu : Continuous u) (hnz : ∀ x, u x ≠ 0) :
    Continuous (fun x => (⟨‖u x‖⁻¹ • u x, sph_un (hnz x)⟩ : unitSphere d)) :=
  Continuous.subtype_mk ((hu.norm.inv₀ fun x => norm_ne_zero_iff.mpr (hnz x)).smul hu) _

private theorem sph_seg {X : Type*} [TopologicalSpace X] {d : ℕ}
    {u v : X → sph_E (d + 1)} (hu : Continuous u) (hv : Continuous v)
    (hnz : ∀ s ∈ sph_I, ∀ x, (1 - s) • u x + s • v x ≠ 0) :
    ∃ H : ℝ × X → unitSphere d, Continuous H ∧ (∀ t ≤ 0, ∀ x, (H (t, x)).1 = ‖u x‖⁻¹ • u x) ∧
      ∀ t ≥ 1, ∀ x, (H (t, x)).1 = ‖v x‖⁻¹ • v x := by
  let c : ℝ × X → ℝ := fun p => sph_cl p.1
  have hc : Continuous c := sph_cc.comp continuous_fst
  have hw : ∀ p : ℝ × X, (1 - c p) • u p.2 + c p • v p.2 ≠ 0 :=
    fun p => hnz (c p) (sph_cm p.1) p.2
  exact ⟨fun p => ⟨_, sph_un (hw p)⟩, sph_ucont (((continuous_const.sub hc).smul
    (hu.comp continuous_snd)).add (hc.smul (hv.comp continuous_snd))) hw,
    fun _ ht _ => by simp [c, sph_cl0 ht], fun _ ht _ => by simp [c, sph_cl1 ht]⟩

private theorem sph_rad {d : ℕ} (b : unitSphere d) : ∃ toS : sph_E (d + 1) → unitSphere d,
      (∀ x, x ≠ 0 → (toS x).1 = ‖x‖⁻¹ • x) ∧ ∀ x, x ≠ 0 → ContinuousAt toS x := by
  refine ⟨fun y => if hy : y = 0 then b else ⟨‖y‖⁻¹ • y, sph_un hy⟩,
    fun x hx => by dsimp only; rw [dif_neg hx], fun x hx => ?_⟩
  have hu : ContinuousAt (fun y : sph_E (d + 1) => ‖y‖⁻¹ • y) x :=
    (continuousAt_id.norm.inv₀ (norm_ne_zero_iff.mpr hx)).smul continuousAt_id
  refine Topology.IsInducing.subtypeVal.continuousAt_iff.mpr (hu.congr ?_)
  filter_upwards [compl_singleton_mem_nhds hx] with y hy
  dsimp only [Function.comp_apply]; rw [dif_neg (mem_compl_singleton_iff.mp hy)]

private theorem sph_apx {a b : ℕ} {f : sph_E a → sph_E b} (hf : Continuous f)
    {ε : ℝ} (hε : 0 < ε) : ∃ g : sph_E a → sph_E b,
      ContDiff ℝ ∞ g ∧ ∀ x ∈ closedBall 0 1, ‖g x - f x‖ ≤ ε := by
  obtain ⟨δ, hδ, hfδ⟩ := uniformContinuousOn_iff.mp
    ((isCompact_closedBall 0 2).uniformContinuousOn_of_continuous hf.continuousOn) ε hε
  obtain ⟨g, hgc, hgd⟩ := hf.exists_contDiff_dist_le_of_forall_mem_ball_dist_le
    (lt_min zero_lt_one hδ)
  refine ⟨g, hgc, fun x hx => dist_eq_norm (g x) (f x) ▸ hgd x ε fun y hy => ?_⟩
  obtain ⟨h1, h2⟩ := lt_min_iff.mp (mem_ball.mp hy); rw [dist_eq_norm] at h1
  have hyB : y ∈ closedBall 0 2 := mem_closedBall_zero_iff.mpr
    (by linarith [norm_le_insert' y x, mem_closedBall_zero_iff.mp hx])
  exact (hfδ y hyB x (closedBall_subset_closedBall one_le_two hx) h2).le

private theorem sph_det0 {d : ℕ} {L : sph_E (d + 1) →L[ℝ] sph_E (d + 1)}
    (hnb : ¬ Function.Bijective L) : L.det = 0 := by
  let b := (EuclideanSpace.basisFun (Fin (d + 1)) ℝ).toBasis; let e := LinearMap.toMatrix b b
  let f : Module.End ℝ (sph_E (d + 1)) := L; let M := e f
  change LinearMap.det f = 0; rw [← LinearMap.det_toMatrix b]
  refine by_contra fun h => hnb <| (Module.End.isUnit_iff f).mp <| isUnit_iff_exists.mpr
    ⟨e.symm (M.det⁻¹ • M.adjugate), e.injective ?_, e.injective ?_⟩
  · rw [Module.End.mul_eq_comp, LinearMap.toMatrix_comp b b b, e.apply_symm_apply, mul_smul_comm,
      Matrix.mul_adjugate, smul_smul, inv_mul_cancel₀ h, one_smul]
    exact (LinearMap.toMatrix_id b).symm
  · rw [Module.End.mul_eq_comp, LinearMap.toMatrix_comp b b b, e.apply_symm_apply, smul_mul_assoc,
      Matrix.adjugate_mul, smul_smul, inv_mul_cancel₀ h, one_smul]
    exact (LinearMap.toMatrix_id b).symm

/-- Every standard unit sphere `S^d` is nonempty and compact. -/
theorem unitSphere_nonempty_compact (d : ℕ) :
    (unitSphere d).Nonempty ∧ IsCompact (unitSphere d) :=
  ⟨⟨EuclideanSpace.single 0 1, by rw [sph_mem, PiLp.norm_single, norm_one]⟩, isCompact_sphere 0 1⟩

private theorem sph_arc {d : ℕ} (hd : 1 ≤ d) {x : sph_E (d + 1)} (hx : x ∈ unitSphere d) :
    ∃ S ⊆ unitSphere d, IsPreconnected S ∧ EuclideanSpace.single 0 1 ∈ S ∧ x ∈ S := by
  let e₀ : sph_E (d + 1) := EuclideanSpace.single 0 1
  have he0 : ‖e₀‖ = 1 := by rw [PiLp.norm_single, norm_one]
  let c : ℝ := inner ℝ x e₀; let w := x - c • e₀
  have hwe : inner ℝ e₀ w = 0 := by
    rw [real_inner_comm, inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq, he0]; simp [c]
  have ho : ∀ {u : sph_E (d + 1)} (a b : ℝ), ‖u‖ = 1 → inner ℝ e₀ u = 0 →
      ‖a • e₀ + b • u‖ ^ 2 = a ^ 2 + b ^ 2 := fun a b hu h0 => by
    rw [norm_add_sq_real, norm_smul, norm_smul, inner_smul_left, inner_smul_right, h0, he0, hu]
    simp [Real.norm_eq_abs, sq_abs]
  obtain ⟨u, hu1, hu0, huw⟩ : ∃ u, ‖u‖ = 1 ∧ inner ℝ e₀ u = 0 ∧ ‖w‖ • u = w :=
    (eq_or_ne w 0).elim (fun hw => ⟨EuclideanSpace.single ⟨1, by omega⟩ 1,
      by rw [PiLp.norm_single, norm_one], by rw [EuclideanSpace.inner_single_right]; simp [e₀,
        show (⟨1, by omega⟩ : Fin (d + 1)) ≠ 0 from fun h => one_ne_zero (congrArg Fin.val h)],
      by simp [hw]⟩) fun hw => ⟨_, sph_mem.mp (sph_un hw),
        by rw [inner_smul_right, hwe, mul_zero],
        by rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hw), one_smul]⟩
  have hcw : c ^ 2 + ‖w‖ ^ 2 = 1 := by
    simpa [w, huw, add_sub_cancel, sph_mem.mp hx] using (ho c ‖w‖ hu1 hu0).symm
  let γ : ℝ → sph_E (d + 1) := fun t => Real.cos t • e₀ + Real.sin t • u
  refine ⟨γ '' Icc 0 (Real.arccos c), ?_, isPreconnected_Icc.image γ (by unfold γ; fun_prop),
    ⟨0, ⟨le_rfl, Real.arccos_nonneg c⟩, by simp [γ, e₀]⟩, Real.arccos c,
    ⟨Real.arccos_nonneg c, le_rfl⟩, ?_⟩
  · rintro _ ⟨t, _, rfl⟩
    have h2 := (ho (Real.cos t) (Real.sin t) hu1 hu0).trans (Real.cos_sq_add_sin_sq t)
    exact sph_mem.mpr (by nlinarith only [h2, norm_nonneg (γ t)])
  · dsimp only [γ]; rw [Real.cos_arccos (by nlinarith only [hcw, sq_nonneg ‖w‖, sq_nonneg (c + 1)])
      (by nlinarith only [hcw, sq_nonneg ‖w‖, sq_nonneg (c - 1)]), Real.sin_arccos,
      show 1 - c ^ 2 = ‖w‖ ^ 2 by linarith, Real.sqrt_sq (norm_nonneg w), huw, add_sub_cancel]

/-- For every `d ≥ 1`, the standard unit sphere `S^d` is connected. -/
theorem unitSphere_isConnected {d : ℕ} (hd : 1 ≤ d) :
    IsConnected (unitSphere d) :=
  ⟨(unitSphere_nonempty_compact d).1, isPreconnected_of_forall_pair fun _ hx _ hy => by
    obtain ⟨A, hA, pA, a0, ax⟩ := sph_arc hd hx; obtain ⟨B, hB, pB, b0, ay⟩ := sph_arc hd hy
    exact ⟨A ∪ B, union_subset hA hB, Or.inl ax, Or.inr ay, pA.union _ a0 b0 pB⟩⟩

private noncomputable def sph_proj {k m : ℕ} (hkm : k < m) : sph_E (m + 1) →L[ℝ] sph_E (k + 1) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun y =>
        WithLp.toLp 2 fun i : Fin (k + 1) => y.ofLp ⟨i.1, lt_trans i.2 (Nat.succ_lt_succ hkm)⟩
      map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }

private theorem sph_nsurj {k m : ℕ} (hkm : k < m)
    {g : sph_E (k + 1) → sph_E (m + 1)} (hg : ContDiff ℝ ∞ g) (hgz : ∀ x ∈ unitSphere k, g x ≠ 0) :
    ∃ q ∈ unitSphere m, ∀ x : unitSphere k, ‖g x.1‖⁻¹ • g x.1 ≠ q := by
  by_contra hsurj
  let f1 := fun x => ‖g x‖⁻¹ • g x
  let pr := sph_proj hkm
  let Ψ : sph_E (m + 1) → _ := fun y => y.ofLp (Fin.last m) • f1 (‖pr y‖⁻¹ • pr y)
  have hd : ∀ y, pr y ≠ 0 → HasFDerivAt Ψ (fderiv ℝ Ψ y) y := fun y hpy => by
    have u := DifferentiableAt.comp y ((hg.differentiable (by simp)) _)
      (((pr.differentiableAt.norm ℝ hpy).inv (norm_ne_zero_iff.mpr hpy)).smul pr.differentiableAt)
    have n := hgz _ (sph_un hpy)
    exact ((EuclideanSpace.proj (Fin.last m)).differentiableAt.smul
      (((u.norm ℝ n).inv (norm_ne_zero_iff.mpr n)).smul u)).hasFDerivAt
  have hnl : ¬ (Fin.last m).1 < k + 1 := by simp only [Fin.val_last]; omega
  have h0 : ∀ y ∈ {y | pr y ≠ 0}, (fderiv ℝ Ψ y).det = 0 := fun y (hpy : pr y ≠ 0) => by
    let v : sph_E (m + 1) := WithLp.toLp 2 fun j => if j.1 < k + 1 then y.ofLp j else 0
    have hv : v ≠ 0 := fun e => hpy <| by
      ext i; change y.ofLp _ = 0
      simpa [v, i.2] using
        congrArg (fun w : sph_E (m + 1) => w.ofLp ⟨i.1, i.2.trans (Nat.succ_lt_succ hkm)⟩) e
    have hγ : HasDerivAt (fun s : ℝ => y + s • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add y
    have hev : (Ψ ∘ fun s : ℝ => y + s • v) =ᶠ[𝓝 0] fun _ => Ψ y := by
      filter_upwards [Ioi_mem_nhds (by norm_num : (-1 : ℝ) < 0)] with s (hs : -1 < s)
      have s1 : 0 < 1 + s := by linarith
      have pe : pr (y + s • v) = (1 + s) • pr y := by
        ext i; change (y + s • v).ofLp ⟨i.1, _⟩ = (1 + s) * y.ofLp ⟨i.1, _⟩
        simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          v, if_pos i.2]; ring
      have hu : ‖pr (y + s • v)‖⁻¹ • pr (y + s • v) = ‖pr y‖⁻¹ • pr y := by
        rw [pe, norm_smul, Real.norm_of_nonneg s1.le, mul_inv, smul_smul, mul_comm (1 + s)⁻¹,
          inv_mul_cancel_right₀ s1.ne']
      have vl : v.ofLp (Fin.last m) = 0 := if_neg hnl
      simp only [Function.comp_apply, Ψ, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply,
        Pi.smul_apply, vl, smul_zero, add_zero, hu]
    have fv := ((by simpa using hd y hpy : HasFDerivAt Ψ _ (y + (0 : ℝ) • v)).comp_hasDerivAt 0
      hγ).unique ((hasDerivAt_const (0 : ℝ) (Ψ y)).congr_of_eventuallyEq hev)
    exact sph_det0 fun hb => hv (hb.1 (fv.trans (map_zero _).symm))
  have hmk : ∀ (x : unitSphere k) (r : ℝ), r • f1 x.1 ∈ Ψ '' {y | pr y ≠ 0} := fun x r => by
    let y : sph_E (m + 1) := WithLp.toLp 2 fun j =>
      if hj : j.1 < k + 1 then x.1.ofLp ⟨j.1, hj⟩ else if j = Fin.last m then r else 0
    have py : pr y = x.1 := by ext i; exact dif_pos i.2
    have yl : y.ofLp (Fin.last m) = r :=
      (dif_neg (c := (Fin.last m).1 < k + 1) hnl).trans (if_pos rfl)
    exact ⟨y, fun e => sph_nz x (py ▸ e), by simp [Ψ, py, yl, sph_nm x]⟩
  refine (lt_of_lt_of_le (measure_ball_pos volume (0 : sph_E (m + 1)) zero_lt_one)
    (measure_mono fun z _ => ?_)).ne' (addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
      (fun y hy => (hd y hy).hasFDerivWithinAt) h0)
  obtain rfl | hz := eq_or_ne z 0
  · obtain ⟨x0, n0⟩ := (unitSphere_nonempty_compact k).1; exact zero_smul ℝ (f1 x0) ▸ hmk ⟨x0, n0⟩ 0
  · obtain ⟨x, hx⟩ : ∃ x : unitSphere k, f1 x.1 = ‖z‖⁻¹ • z :=
      by_contra fun h => hsurj ⟨_, sph_un hz, fun x e => h ⟨x, e⟩⟩
    exact (show ‖z‖ • f1 x.1 = z by
      rw [hx, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hz), one_smul]) ▸ hmk x ‖z‖

/-- Every continuous map `S^k → S^m` with `0 ≤ k < m` is nullhomotopic. -/
theorem sphere_map_nullhomotopic_of_lt {k m : ℕ} (hkm : k < m)
    (f : unitSphere k → unitSphere m) (hf : Continuous f) :
    IsNullhomotopicMap f := by
  obtain ⟨xb, hxb⟩ := (unitSphere_nonempty_compact k).1
  obtain ⟨toS, hto, htc⟩ := sph_rad ⟨xb, hxb⟩
  have hf₀ : Continuous fun x : sph_E (k + 1) => ‖x‖ • (f (toS x)).1 :=
    continuous_iff_continuousAt.mpr fun x => (eq_or_ne x 0).elim
      (fun hx => continuousAt_iff.mpr fun ε hε => ⟨ε, hε, fun _ hy => by
        simpa [hx, dist_eq_norm, norm_smul, sph_nm] using hy⟩)
      fun hx => continuousAt_id.norm.smul
        ((continuous_subtype_val.comp hf).continuousAt.comp (htc x hx))
  obtain ⟨g, hgc, hgd⟩ := sph_apx hf₀ (by norm_num : (0 : ℝ) < 1 / 2)
  have hc' : ∀ x : unitSphere k, ‖g x.1 - (f x).1‖ ≤ 1 / 2 := fun x => by
    have hts : toS x.1 = x := Subtype.ext (by simp [hto x.1 (sph_nz x), sph_nm x])
    simpa [hts, sph_nm x] using hgd x.1 (mem_closedBall_zero_iff.mpr (sph_nm x).le)
  have hgz : ∀ z ∈ unitSphere k, g z ≠ 0 := fun z hz h0 => by
    have hc := hc' ⟨z, hz⟩; rw [h0, zero_sub, norm_neg, sph_nm] at hc; linarith
  obtain ⟨q, hq, hmiss⟩ := sph_nsurj hkm hgc hgz
  have hgs : Continuous fun x : unitSphere k => g x.1 := hgc.continuous.comp continuous_subtype_val
  obtain ⟨K1, kc1, ka0, ka1⟩ := sph_seg (continuous_subtype_val.comp hf) hgs fun s hs x e => by
    dsimp only [Function.comp_apply] at e; have h : ‖s • (g x.1 - (f x).1)‖ = 1 := by
      rw [show s • (g x.1 - (f x).1) = ((1 - s) • (f x).1 + s • g x.1) - (f x).1 by module,
        e, zero_sub, norm_neg, sph_nm]
    rw [norm_smul, Real.norm_of_nonneg hs.1] at h
    nlinarith only [h, hs.1, hs.2, hc' x, norm_nonneg (g x.1 - (f x).1)]
  let f1 : unitSphere k → unitSphere m := fun x => ⟨_, sph_un (hgz x.1 x.2)⟩
  obtain ⟨K2, kc2, kb0, kb1⟩ := sph_seg
    (continuous_subtype_val.comp (sph_ucont hgs fun x => hgz x.1 x.2))
    (continuous_const (y := -q)) fun s hs x h0 => by
      have he : (1 - s) • (f1 x).1 = s • q := sub_eq_zero.mp (by simpa [sub_eq_add_neg] using h0)
      have hn : 1 - s = s := by
        simpa [norm_smul, abs_of_nonneg hs.1, abs_of_nonneg (sub_nonneg.mpr hs.2), sph_nm,
          sph_mem.mp hq] using congrArg norm he
      rw [show s = 1 / 2 by linarith, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at he
      exact hmiss x (smul_right_injective _ (by norm_num : (1 / 2 : ℝ) ≠ 0) he)
  exact ⟨⟨-q, by rw [sph_mem, norm_neg, sph_mem.mp hq]⟩,
    fun p => if p.1 ≤ 1 / 2 then K1 (2 * p.1, p.2) else K2 (2 * p.1 - 1, p.2),
    Continuous.if_le (kc1.comp ((continuous_const.mul continuous_fst).prodMk continuous_snd))
      (kc2.comp (((continuous_const.mul continuous_fst).sub continuous_const).prodMk
        continuous_snd)) continuous_fst continuous_const (fun p hp => Subtype.ext <| by
        rw [ka1 _ (by linarith), kb0 _ (by linarith)]; dsimp only [Function.comp_apply]
        rw [sph_nm (f1 p.2), inv_one, one_smul]),
    fun _ => Subtype.ext (by
      dsimp only; rw [if_pos (by norm_num), ka0 _ (by norm_num)]
      dsimp only [Function.comp_apply]; rw [sph_nm, inv_one, one_smul]),
    fun _ => Subtype.ext (by dsimp only; rw [if_neg (by norm_num), kb1 _ (by norm_num), norm_neg,
      sph_mem.mp hq, inv_one, one_smul])⟩

private theorem sph_uext {k : ℕ}
    (hnull : IsNullhomotopicMap (id : unitSphere k → unitSphere k)) :
    ∃ F : sph_E (k + 1) → sph_E (k + 1),
      ContDiff ℝ ∞ F ∧ (∀ z, ‖F z‖ = 1) ∧ ∀ z ∈ unitSphere k, F z = z := by
  obtain ⟨y0, H, hHc, hH0, hH1⟩ := hnull; obtain ⟨toS, hto, htc⟩ := sph_rad y0
  let v0 : sph_E (k + 1) → _ := fun z => (H (sph_cl (3 / 2 - 2 * ‖z‖), toS z)).1
  have hrf : ∀ z, 3 / 4 ≤ ‖z‖ → v0 z = ‖z‖⁻¹ • z := fun z hz => by
    dsimp only [v0]; rw [sph_cl0 (by linarith), hH0, id_eq,
      hto z fun e => by rw [e, norm_zero] at hz; linarith]
  have hrc : Continuous v0 := continuous_iff_continuousAt.mpr fun z => by
    by_cases hlt : ‖z‖ < 1 / 4
    · refine (continuousAt_const (y := y0.1)).congr ?_
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hlt] with w (hw : _ < _)
      dsimp only [v0]; rw [sph_cl1 (by linarith), hH1]
    · exact (continuous_subtype_val.comp hHc).continuousAt.comp ((sph_cc.comp
        (continuous_const.sub (continuous_const.mul continuous_norm))).continuousAt.prodMk
          (htc z fun e => hlt (by simp [e])))
  obtain ⟨g, hgc, hgd⟩ := sph_apx hrc (by norm_num : (0 : ℝ) < 1 / 4)
  let β : ℝ → ℝ := fun s => Real.smoothTransition (16 * (s - 7 / 8))
  have hβ0 : ∀ s ≤ 7 / 8, β s = 0 := fun _ hs => Real.smoothTransition.zero_of_nonpos (by linarith)
  have hβ1 : ∀ s ≥ 1, β s = 1 := fun _ hs => Real.smoothTransition.one_of_one_le (by linarith)
  let h : sph_E (k + 1) → _ := fun z => (1 - β ‖z‖) • g z + β ‖z‖ • (‖z‖⁻¹ • z)
  have hhs : ContDiff ℝ ∞ h := contDiff_iff_contDiffAt.mpr fun z => by
    by_cases hz : ‖z‖ < 7 / 8
    · refine hgc.contDiffAt.congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hz] with w hw
      simp [h, hβ0 ‖w‖ hw.le]
    · have hnz : z ≠ 0 := fun h0 => hz (by simp [h0])
      have hn : ContDiffAt ℝ ∞ (norm : sph_E (k + 1) → ℝ) z := contDiffAt_id.norm ℝ hnz
      have hbz := (Real.smoothTransition.contDiff.comp (by fun_prop) :
        ContDiff ℝ ∞ β).contDiffAt.comp z hn
      exact ((contDiffAt_const.sub hbz).smul hgc.contDiffAt).add
        (hbz.smul ((hn.inv (norm_ne_zero_iff.mpr hnz)).smul contDiffAt_id))
  have hnz : ∀ z, h z ≠ 0 := fun z h0 => by
    by_cases hz : ‖z‖ ≤ 1
    · have hgd1 := hgd z (mem_closedBall_zero_iff.mpr hz)
      have hle : ‖h z - v0 z‖ ≤ 1 / 4 := by
        by_cases hc : ‖z‖ ≤ 7 / 8
        · simpa [h, hβ0 ‖z‖ hc] using hgd1
        · have hb0 : 0 ≤ β ‖z‖ := Real.smoothTransition.nonneg _
          have hb1 : β ‖z‖ ≤ 1 := Real.smoothTransition.le_one _
          rw [show h z - v0 z = (1 - β ‖z‖) • (g z - v0 z) by
            simp only [h, ← hrf z (by linarith)]; module, norm_smul,
            Real.norm_of_nonneg (sub_nonneg.mpr hb1)]
          nlinarith only [hb0, hb1, hgd1, norm_nonneg (g z - v0 z)]
      rw [h0, zero_sub, norm_neg, sph_nm] at hle; linarith
    · have hu := sph_un (d := k) (v := z) fun e => by simp [e] at hz
      have he : h z = ‖z‖⁻¹ • z := by simp [h, hβ1 ‖z‖ (not_le.mp hz).le]
      exact one_ne_zero ((sph_mem.mp hu).symm.trans (by rw [← he, h0, norm_zero]))
  exact ⟨fun z => ‖h z‖⁻¹ • h z, contDiff_iff_contDiffAt.mpr fun z =>
    ((hhs.contDiffAt.norm ℝ (hnz z)).inv (norm_ne_zero_iff.mpr (hnz z))).smul hhs.contDiffAt,
    fun z => sph_mem.mp (sph_un (hnz z)), fun z hz => by
      have e : h z = z := by simp [h, sph_mem.mp hz, hβ1 1 le_rfl]
      simp [e, sph_mem.mp hz]⟩

private theorem sph_udet {k : ℕ} {F : sph_E (k + 1) → sph_E (k + 1)}
    (hFd : Differentiable ℝ F) (hFu : ∀ w, ‖F w‖ = 1) (z : sph_E (k + 1)) :
    (fderiv ℝ F z).det = 0 := sph_det0 fun hb => by
  obtain ⟨v, hfv⟩ := hb.2 (F z)
  have hγ : HasDerivAt (fun s : ℝ => F (z + s • v)) (fderiv ℝ F z v) 0 :=
    (by simpa using (hFd z).hasFDerivAt : HasFDerivAt F _ (z + (0 : ℝ) • v)).comp_hasDerivAt 0
      (by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add z)
  have heq := (by simpa [real_inner_self_eq_norm_sq, hFu, show (fderiv ℝ F z) v = F z from hfv]
    using hγ.inner ℝ hγ : HasDerivAt (fun _ : ℝ => (1 : ℝ)) (1 + 1) 0).unique (hasDerivAt_const 0 1)
  linarith

private theorem sph_bimg {k : ℕ} {G : sph_E (k + 1) → sph_E (k + 1)} {L t : ℝ}
    (hGc : Continuous G) (hL : 0 < L) (ht : 0 < t) (hth : t < 1 / 2) (htL : t * L ≤ 1 / 2)
    (hGl : ∀ x ∈ closedBall 0 1, ∀ y ∈ closedBall 0 1, ‖G x - G y‖ ≤ L * ‖x - y‖)
    (hGs : ∀ z ∈ unitSphere k, G z = 0) (hG0 : ‖G 0‖ = 1) :
    InjOn (fun z => z + t • G z) (ball 0 1) ∧ (fun z => z + t • G z) '' ball 0 1 = ball 0 1 := by
  let Ge := fun z => if ‖z‖ ≤ 1 then G z else 0
  have hgl : ∀ x y, t * ‖Ge x - Ge y‖ ≤ (1 / 2) * ‖x - y‖ := fun x y => by
    refine (mul_le_mul_of_nonneg_left ?_ ht.le).trans
      ((mul_assoc t L _).symm ▸ mul_le_mul_of_nonneg_right htL (norm_nonneg _))
    have hs : ∀ {a b}, ‖a‖ ≤ 1 → 1 < ‖b‖ → ‖G a‖ ≤ L * ‖a - b‖ := fun {a b} ha hb => by
      obtain ⟨s, hs, hu⟩ := intermediate_value_Icc zero_le_one
        (by fun_prop : ContinuousOn (fun s : ℝ => ‖(1 - s) • a + s • b‖) _)
        (by simpa using ⟨ha, hb.le⟩)
      have h := hGl a (mem_closedBall_zero_iff.mpr ha) _ (mem_closedBall_zero_iff.mpr hu.le)
      rw [hGs _ (sph_mem.mpr hu), sub_zero, show a - ((1 - s) • a + s • b) = s • (a - b) by module,
        norm_smul, Real.norm_of_nonneg hs.1] at h
      exact h.trans (mul_le_mul_of_nonneg_left
        (by nlinarith only [hs.1, hs.2, norm_nonneg (a - b)]) hL.le)
    dsimp only [Ge]; split_ifs with hx hy hy
    exacts [hGl x (mem_closedBall_zero_iff.mpr hx) y (mem_closedBall_zero_iff.mpr hy),
      by simpa using hs hx (not_le.mp hy), by simpa [norm_sub_rev] using hs hy (not_le.mp hx),
      by simpa using mul_nonneg hL.le (norm_nonneg _)]
  have hij : InjOn (fun z => z + t • G z) (closedBall 0 1) := fun x hx y hy e => by
    have h := hgl x y; simp only [Ge, if_pos (mem_closedBall_zero_iff.mp hx),
      if_pos (mem_closedBall_zero_iff.mp hy)] at h
    rw [← Real.norm_of_nonneg ht.le, ← norm_smul, show t • (G x - G y) = y - x by
      rw [← sub_zero (t • (G x - G y)), ← sub_eq_zero.mpr e]; module, norm_sub_rev] at h
    exact sub_eq_zero.mp (norm_eq_zero.mp (by linarith [norm_nonneg (x - y)]))
  refine ⟨hij.mono ball_subset_closedBall, Subset.antisymm ?_ fun w hw => ?_⟩
  · rintro _ ⟨z, hz, rfl⟩; rw [mem_ball_zero_iff] at hz ⊢; by_contra hge
    have ht1 : t ≤ 1 := by linarith
    obtain ⟨s, hs, hf⟩ := intermediate_value_Icc zero_le_one
      (by fun_prop : ContinuousOn (fun s : ℝ => ‖s • z + t • G (s • z)‖) _)
      (by simpa [norm_smul, abs_of_pos ht, hG0] using ⟨ht1, not_lt.mp hge⟩)
    have hl : ‖s • z‖ < 1 := by
      rw [norm_smul, Real.norm_of_nonneg hs.1]; nlinarith only [hs.1, hs.2, hz, norm_nonneg z]
    exact hl.ne (hij (mem_closedBall_zero_iff.mpr hf.le) (mem_closedBall_zero_iff.mpr hl.le)
      (by simp [hGs _ (sph_mem.mpr hf)]) ▸ hf)
  · let T := fun z => w - t • Ge z
    have hT : ∀ x y, dist (T x) (T y) ≤ (1 / 2) * dist x y := fun x y => by
      simpa [T, dist_eq_norm, sub_sub_sub_cancel_left, ← smul_sub, norm_sub_rev, norm_smul,
        abs_of_pos ht] using hgl x y
    obtain ⟨z, hl⟩ := cauchySeq_tendsto_of_complete <| cauchySeq_of_le_geometric (f := (T^[·] 0))
      (1 / 2) (dist 0 (T 0)) (by norm_num) fun n => by
        induction n with
        | zero => simp
        | succ n ih => simpa [Function.iterate_succ_apply', pow_succ', mul_left_comm (2⁻¹ : ℝ)]
            using (hT (T^[n] 0) (T^[n + 1] 0)).trans (mul_le_mul_of_nonneg_left ih (by norm_num))
    have hf : T z = z := tendsto_nhds_unique (((LipschitzWith.of_dist_le_mul
      (K := ⟨1 / 2, by norm_num⟩) hT).continuous.tendsto z).comp hl)
      (((tendsto_add_atTop_iff_nat 1).mpr hl).congr fun n => Function.iterate_succ_apply' T n 0)
    have hzw : z + t • Ge z = w := sub_add_cancel w (t • Ge z) ▸ (congrArg (· + t • Ge z) hf).symm
    have hz : ‖z‖ < 1 := by_contra fun h => h <| by
      have h0 : Ge z = 0 := by dsimp only [Ge]; split_ifs with m; exacts [hGs z (sph_mem.mpr
        (le_antisymm m (not_lt.mp h))), rfl]
      have hw' := mem_ball_zero_iff.mp hw; rwa [← hzw, h0, smul_zero, add_zero] at hw'
    exact ⟨z, mem_ball_zero_iff.mpr hz, by simpa [Ge, hz.le] using hzw⟩

private theorem sph_dpoly {k : ℕ} {G : sph_E (k + 1) → sph_E (k + 1)}
    (hGc : Continuous (fderiv ℝ G)) : ∃ Q : Polynomial ℝ, ∀ t : ℝ,
      (∫ z in ball 0 1, (ContinuousLinearMap.id ℝ _ + t • fderiv ℝ G z).det) = Q.eval t := by
  let b := (EuclideanSpace.basisFun (Fin (k + 1)) ℝ).toBasis
  let tm : Equiv.Perm (Fin (k + 1)) → Finset (Fin (k + 1)) → _ → ℝ := fun σ S z =>
    ((Equiv.Perm.sign σ : ℤ) : ℝ) * ((∏ i ∈ S, if σ i = i then (1 : ℝ) else 0) *
      ∏ i ∈ Sᶜ, (fderiv ℝ G z (b i)).ofLp (σ i))
  have hit : ∀ σ S, IntegrableOn (tm σ S) (ball 0 1) volume := fun σ S =>
    ((continuous_const.mul (continuous_const.mul (continuous_finsetProd _ fun i _ =>
      (EuclideanSpace.proj (σ i)).continuous.comp
        (hGc.clm_apply continuous_const)))).continuousOn.integrableOn_compact
      (isCompact_closedBall 0 1)).mono_set ball_subset_closedBall
  have hdet : ∀ t z, (ContinuousLinearMap.id ℝ _ + t • fderiv ℝ G z).det =
      ∑ σ, ∑ S, tm σ S z * t ^ Sᶜ.card := fun t z => by
    let Lz : Module.End ℝ (sph_E (k + 1)) :=
      ContinuousLinearMap.id ℝ (sph_E (k + 1)) + t • fderiv ℝ G z
    change LinearMap.det Lz = _; rw [← LinearMap.det_toMatrix b, Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ => ?_
    have he : ∀ i, LinearMap.toMatrix b b Lz (σ i) i =
        (if σ i = i then 1 else 0) + t * (fderiv ℝ G z (b i)).ofLp (σ i) := fun i => by
      rw [LinearMap.toMatrix_apply]; simp [Lz, b, PiLp.single_apply, eq_comm]
    simp_rw [he]; rw [Fintype.prod_add, Units.smul_def, zsmul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun S _ => by
      rw [Finset.prod_mul_distrib, Finset.prod_const]; dsimp only [tm]; ring
  refine ⟨∑ σ, ∑ S, Polynomial.C (∫ z in ball 0 1, tm σ S z) * Polynomial.X ^ Sᶜ.card, fun t => ?_⟩
  simp_rw [hdet t, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X]
  rw [integral_finsetSum _ fun σ _ => integrable_finsetSum _ fun S _ => (hit σ S).mul_const _]
  refine Finset.sum_congr rfl fun σ _ =>
    (integral_finsetSum _ fun S _ => (hit σ S).mul_const _).trans
      (Finset.sum_congr rfl fun S _ => integral_mul_const _ (tm σ S))

/-- By Milnor's analytic Brouwer no-retraction theorem, the identity map of `S^k` (`k ≥ 1`) is not
nullhomotopic. -/
theorem sphere_id_not_nullhomotopic {k : ℕ} (hk : 1 ≤ k) :
    ¬ IsNullhomotopicMap (id : unitSphere k → unitSphere k) := fun hnull => by
  have _ := hk; obtain ⟨F, hFs, hFu, hfp⟩ := sph_uext hnull
  let G := fun z => F z - z
  have hGs : ContDiff ℝ ∞ G := hFs.sub contDiff_id
  have hgf : Continuous (fderiv ℝ G) := hGs.continuous_fderiv (by simp)
  obtain ⟨zM, _, hzM⟩ := (isCompact_closedBall 0 1).exists_isMaxOn
    (nonempty_closedBall.mpr zero_le_one) hgf.norm.continuousOn
  let L : ℝ := ‖fderiv ℝ G zM‖ + 1; have hL : 0 < L := by linarith [norm_nonneg (fderiv ℝ G zM)]
  have hGl : ∀ x ∈ closedBall 0 1, ∀ y ∈ closedBall 0 1, ‖G x - G y‖ ≤ L * ‖x - y‖ :=
    fun x hx y hy => (convex_closedBall 0 1).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => (hGs.differentiable (by simp)) z)
      (fun z hz => by linarith [isMaxOn_iff.mp hzM z hz]) hy hx
  let dA : ℝ → _ → ℝ := fun t z => (ContinuousLinearMap.id ℝ _ + t • fderiv ℝ G z).det
  have hAd : Continuous fun p : ℝ × _ => dA p.1 p.2 := ContinuousLinearMap.continuous_det.comp
    (continuous_const.add (continuous_fst.smul (hgf.comp continuous_snd)))
  obtain ⟨u0, ht₁, hdt₁⟩ := uniformContinuousOn_iff.mp ((isCompact_Icc.prod
    (isCompact_closedBall 0 1)).uniformContinuousOn_of_continuous hAd.continuousOn) (1 / 2)
    (by norm_num)
  obtain ⟨Q, hQ⟩ := sph_dpoly hgf; let q0 : ℝ := min u0 (2 * L + 2)⁻¹
  have hq0 : 0 < q0 := lt_min ht₁ (inv_pos.mpr (by linarith))
  let B : Set (sph_E (k + 1)) := ball 0 1
  have hPt : ∀ t ∈ Ioo (0 : ℝ) q0, Q.eval t = volume.real B := fun t ht => by
    obtain ⟨htt₁, ht2⟩ := lt_min_iff.mp ht.2
    have hm : t * (2 * L + 2) ≤ 1 := inv_mul_cancel₀ (show 2 * L + 2 ≠ 0 by linarith) ▸
      mul_le_mul_of_nonneg_right ht2.le (by linarith)
    have hth : t < 1 / 2 := by nlinarith only [hm, ht.1, hL]
    have hdp : ∀ z ∈ B, 0 < dA t z := fun z hz => by
      have hc := ball_subset_closedBall hz
      have hd := hdt₁ (t, z) ⟨⟨ht.1.le, by linarith⟩, hc⟩ (0, z) ⟨⟨le_rfl, zero_le_one⟩, hc⟩
        (by simpa [Prod.dist_eq, Real.dist_eq, abs_of_pos ht.1, ht₁] using htt₁)
      have h0 : dA 0 z = 1 := by
        dsimp only [dA]; rw [zero_smul ℝ (fderiv ℝ G z), add_zero]
        exact LinearMap.det_id (A := ℝ) (M := sph_E (k + 1))
      linarith [(abs_lt.mp (by rwa [h0, Real.dist_eq] at hd)).1]
    obtain ⟨hij, himg⟩ := sph_bimg hGs.continuous hL ht.1 hth (by linarith [hm, ht.1]) hGl
      (fun z hz => sub_eq_zero.mpr (hfp z hz)) (by simpa [G] using hFu 0)
    have hli := lintegral_abs_det_fderiv_eq_addHaar_image volume measurableSet_ball (fun z _ =>
      ((hasFDerivAt_id z).add (((hGs.differentiable (by simp)) z).hasFDerivAt.const_smul
        t)).hasFDerivWithinAt) hij
    have hnn : 0 ≤ᶠ[ae (volume.restrict B)] dA t :=
      (ae_restrict_mem measurableSet_ball).mono fun z hz => (hdp z hz).le
    have hit : IntegrableOn (dA t) B volume :=
      ((hAd.comp (Continuous.prodMk_right t)).continuousOn.integrableOn_compact
        (isCompact_closedBall 0 1)).mono_set ball_subset_closedBall
    have hof : ENNReal.ofReal (∫ z in B, dA t z) = volume B := by
      change _ = volume ((fun z => z + t • G z) '' ball 0 1) at hli
      rw [himg] at hli; rw [ofReal_integral_eq_lintegral_ofReal hit hnn, ← hli]
      exact setLIntegral_congr_fun measurableSet_ball fun z hz => by rw [abs_of_pos (hdp z hz)]
    simpa [← hQ t, Measure.real, setIntegral_nonneg_of_ae_restrict hnn] using
      congrArg ENNReal.toReal hof
  have hpz := Polynomial.eq_zero_of_infinite_isRoot (p := Q - Polynomial.C (volume.real B))
    ((Ioo_infinite hq0).mono fun t ht => by simp [Polynomial.IsRoot, hPt t ht])
  have hFd := hFs.differentiable (by simp); have hP1 : Q.eval 1 = 0 := by
    rw [← hQ 1, setIntegral_congr_fun measurableSet_ball fun z _ => ?_, integral_zero]
    have hG' : fderiv ℝ G z = fderiv ℝ F z - ContinuousLinearMap.id ℝ _ :=
      ((hFd z).hasFDerivAt.sub (hasFDerivAt_id z)).fderiv
    rw [hG', one_smul, add_sub_cancel]; exact sph_udet hFd hFu z
  have hQ1 : Q.eval 1 = volume.real B :=
    sub_eq_zero.mp (by simpa using congrArg (Polynomial.eval 1) hpz)
  exact (ENNReal.toReal_pos (measure_ball_pos volume (0 : sph_E (k + 1)) zero_lt_one).ne'
    measure_ball_lt_top.ne).ne' (hQ1.symm.trans hP1)

/-- For every `p ≥ 1` and `q ≥ 1` with `p + q = d`, `S^d` is not homeomorphic to `S^p × S^q`. -/
theorem sphere_not_homeo_sphere_prod {d p q : ℕ}
    (hp : 1 ≤ p) (hq : 1 ≤ q) (hpq : p + q = d) :
    ¬ Nonempty (unitSphere d ≃ₜ unitSphere p × unitSphere q) := fun ⟨e⟩ => by
  obtain ⟨b₀, hb₀⟩ := (unitSphere_nonempty_compact q).1
  obtain ⟨z₀, H, hHc, hH0, hH1⟩ := sphere_map_nullhomotopic_of_lt (by omega : p < d)
    (fun x => e.symm (x, ⟨b₀, hb₀⟩)) (e.symm.continuous.comp (by fun_prop))
  exact sphere_id_not_nullhomotopic hp ⟨(e z₀).1, fun p => (e (H p)).1,
    continuous_fst.comp (e.continuous.comp hHc),
    fun x => by simp [hH0 x], fun x => by simp [hH1 x]⟩

/-- Distinct balanced sphere products `S^{p₁} × S^{q₁}` and `S^{p₂} × S^{q₂}` with
`1 ≤ p₁ < p₂ ≤ q₂` and `1 ≤ q₁` are never homeomorphic. -/
theorem sphere_prod_not_homeo_of_lt {p₁ q₁ p₂ q₂ : ℕ}
    (hp₁ : 1 ≤ p₁) (hq₁ : 1 ≤ q₁) (h12 : p₁ < p₂) (h2 : p₂ ≤ q₂) :
    ¬ Nonempty (unitSphere p₁ × unitSphere q₁ ≃ₜ unitSphere p₂ × unitSphere q₂) := fun ⟨e⟩ => by
  have _ := hq₁; obtain ⟨b₀, hb₀⟩ := (unitSphere_nonempty_compact q₁).1
  have he0 : Continuous fun x : unitSphere p₁ => e (x, ⟨b₀, hb₀⟩) :=
    e.continuous.comp (continuous_id.prodMk continuous_const)
  obtain ⟨w1, K1, kc1, ka0, ka1⟩ := sphere_map_nullhomotopic_of_lt h12 _ (continuous_fst.comp he0)
  obtain ⟨w2, K2, kc2, kb0, kb1⟩ :=
    sphere_map_nullhomotopic_of_lt (h12.trans_le h2) _ (continuous_snd.comp he0)
  exact sphere_id_not_nullhomotopic hp₁ ⟨(e.symm (w1, w2)).1, fun p => (e.symm (K1 p, K2 p)).1,
    continuous_fst.comp (e.symm.continuous.comp (kc1.prodMk kc2)),
    fun x => by simp [ka0 x, kb0 x], fun x => by simp [ka1 x, kb1 x]⟩

private theorem sph_cle {E : Type*} [TopologicalSpace E] {a b : ℕ}
    {D₁ : Fin a → Set E} {D₂ : Fin b → Set E} (hd₁ : ∀ i, IsClosed (D₁ i))
    (hd₂ : ∀ j, IsClosed (D₂ j)) (hc₁ : ∀ i, IsConnected (D₁ i)) (hc₂ : ∀ j, IsConnected (D₂ j))
    (h₁ : Pairwise fun i k => Disjoint (D₁ i) (D₁ k))
    (h₂ : Pairwise fun j k => Disjoint (D₂ j) (D₂ k)) (φ : (⋃ i, D₁ i) ≃ₜ (⋃ j, D₂ j)) : a ≤ b := by
  have hmp : ∀ {r s : ℕ} {A : Fin r → Set E} {B : Fin s → Set E}, (∀ i, IsConnected (A i)) →
      (∀ j, IsClosed (B j)) → (Pairwise fun j k => Disjoint (B j) (B k)) →
      ∀ (ψ : (⋃ i, A i) → (⋃ j, B j)), Continuous ψ → ∀ i, ∃ j, ∀ x (hx : x ∈ A i),
        (ψ ⟨x, mem_iUnion.mpr ⟨i, hx⟩⟩).1 ∈ B j := fun {_ _ A B} hA hB hD ψ hψ i => by
    let g : A i → ⋃ j, B j := fun x => ψ ⟨x.1, mem_iUnion.mpr ⟨i, x.2⟩⟩
    obtain ⟨x0, hx0⟩ := (hA i).1; obtain ⟨j, hj⟩ := mem_iUnion.mp (g ⟨x0, hx0⟩).2
    refine ⟨j, fun x hx => by_contra fun hn => ?_⟩
    have hc : ∀ u, g u ∈ Subtype.val ⁻¹' B j ∪ ⋃ k ∈ Finset.univ.erase j, Subtype.val ⁻¹' B k :=
      fun u => by
        obtain ⟨k, m⟩ := mem_iUnion.mp (g u).2
        exact (eq_or_ne k j).elim (fun e => Or.inl (e ▸ m)) fun e =>
          Or.inr (mem_biUnion (Finset.mem_erase.mpr ⟨e, Finset.mem_univ k⟩) m)
    obtain ⟨_, _, p, q⟩ := isPreconnected_closed_iff.mp
      ((isConnected_iff_connectedSpace.mp (hA i)).isPreconnected_univ.image g (hψ.comp
        (Continuous.subtype_mk continuous_subtype_val _)).continuousOn) _ _
      ((hB j).preimage continuous_subtype_val) ((Finset.univ.erase j).finite_toSet.isClosed_biUnion
        fun k _ => (hB k).preimage continuous_subtype_val) (by rintro _ ⟨u, _, rfl⟩; exact hc u)
      ⟨_, mem_image_of_mem g trivial, hj⟩ ⟨_, mem_image_of_mem g trivial, (hc ⟨x, hx⟩).resolve_left
        hn⟩
    obtain ⟨k, hk, hwk⟩ := mem_iUnion₂.mp q
    exact disjoint_left.mp (hD (Finset.mem_erase.mp hk).1.symm) p hwk
  let P : Fin a → Fin b → Prop := fun i j => ∀ x (m : x ∈ D₁ i), (φ ⟨x, mem_iUnion.mpr ⟨i, m⟩⟩).1 ∈
    D₂ j
  let S : Fin a → Finset (Fin b) :=
    fun i => @Finset.filter _ (P i) (fun j => Classical.propDecidable (P i j)) Finset.univ
  have hm : ∀ i j, j ∈ S i ↔ P i j := fun i j =>
    (@Finset.mem_filter _ (P i) (fun l => Classical.propDecidable (P i l)) Finset.univ j).trans
      (and_iff_right (Finset.mem_univ j))
  have hdj : (↑(Finset.univ : Finset (Fin a)) : Set _).PairwiseDisjoint S :=
    fun j1 _ j2 _ hne => Finset.disjoint_left.mpr fun j n1 n2 => hne <| by
      obtain ⟨k, hk⟩ := hmp hc₂ hd₁ h₁ φ.symm φ.symm.continuous j
      have he : ∀ {i}, P i j → i = k := fun {i} hi => by_contra fun ne => by
        obtain ⟨x, m⟩ := (hc₁ i).1
        exact disjoint_left.mp (h₁ ne) m (by simpa [φ.symm_apply_apply] using hk _ (hi x m))
      exact (he ((hm j1 j).mp n1)).trans (he ((hm j2 j).mp n2)).symm
  have hps : ∀ i, 1 ≤ (S i).card := fun i => by
    obtain ⟨j, m⟩ := hmp hc₁ hd₂ h₂ φ φ.continuous i; exact Finset.card_pos.mpr ⟨j, (hm i j).mpr m⟩
  exact (by simpa using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hps i :
    a ≤ ∑ i, (S i).card).trans ((Finset.card_biUnion hdj).symm ▸
      (Finset.card_le_univ _).trans (by simp))

/-- Finite unions of pairwise-disjoint closed connected subsets of differing cardinalities are
never homeomorphic. -/
theorem disjoint_union_connected_not_homeo_of_card_ne {E : Type*} [TopologicalSpace E]
    {r₁ r₂ : ℕ} (hr : r₁ ≠ r₂)
    (C₁ : Fin r₁ → Set E) (C₂ : Fin r₂ → Set E)
    (hcl₁ : ∀ i, IsClosed (C₁ i)) (hcl₂ : ∀ j, IsClosed (C₂ j))
    (hconn₁ : ∀ i, IsConnected (C₁ i)) (hconn₂ : ∀ j, IsConnected (C₂ j))
    (hdisj₁ : Pairwise fun i₁ i₂ => Disjoint (C₁ i₁) (C₁ i₂))
    (hdisj₂ : Pairwise fun j₁ j₂ => Disjoint (C₂ j₁) (C₂ j₂)) :
    ¬ Nonempty ((⋃ i : Fin r₁, C₁ i) ≃ₜ (⋃ j : Fin r₂, C₂ j)) := fun ⟨e⟩ =>
  hr (le_antisymm (sph_cle hcl₁ hcl₂ hconn₁ hconn₂ hdisj₁ hdisj₂ e)
    (sph_cle hcl₂ hcl₁ hconn₂ hconn₁ hdisj₂ hdisj₁ e.symm))

/-- Topological Jordan-Brouwer uniqueness criterion: if `Pᶜ` splits into a disjoint union of a
connected bounded open region `Ω` with `frontier Ω = P` and a connected unbounded open exterior
`U_ext`, then `Ω` is the unique bounded open region in `ℝ^n` with boundary `P`. -/
theorem hasUniqueBoundedComplementRegion_of_connected_compl {n : ℕ}
    {P Ω U_ext : Set (EuclideanSpace ℝ (Fin n))}
    (hP : P.Nonempty) (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hΩ_conn : IsConnected Ω) (hfr : frontier Ω = P)
    (hU_open : IsOpen U_ext) (hU_unbdd : ¬ Bornology.IsBounded U_ext)
    (hU_conn : IsConnected U_ext)
    (hcompl : Pᶜ = Ω ∪ U_ext) (hdisj : Disjoint Ω U_ext) :
    HasUniqueBoundedComplementRegion n P Ω := by
  have _ := hU_open; have _ := hdisj
  refine ⟨⟨hΩ_open, hΩ_bdd, hfr⟩, fun Ω' ⟨ho, hb, hf⟩ => ?_⟩
  have hsp : ∀ V, IsConnected V → V ⊆ Pᶜ → V ⊆ Ω' ∨ Disjoint V Ω' := fun V hVc hVP => by
    have hcv : V ⊆ Ω' ∪ (closure Ω')ᶜ := fun x hxV => (em (x ∈ Ω')).imp id fun hxΩ hxc =>
      hVP hxV (hf ▸ ⟨hxc, ho.interior_eq.symm ▸ hxΩ⟩)
    refine by_contra fun hn => ?_
    obtain ⟨_, _, hz1, hz2⟩ := hVc.2 Ω' (closure Ω')ᶜ ho isClosed_closure.isOpen_compl hcv
      (nonempty_iff_ne_empty.mpr fun e => hn (Or.inr (disjoint_iff_inter_eq_empty.mpr e)))
      (nonempty_iff_ne_empty.mpr fun e => hn (Or.inl fun x hxV => (hcv hxV).resolve_right
        fun hxc => eq_empty_iff_forall_notMem.mp e x ⟨hxV, hxc⟩))
    exact hz2 (subset_closure hz1)
  have hud := (hsp U_ext hU_conn (hcompl.symm ▸ subset_union_right)).resolve_left
    fun hs => hU_unbdd (hb.subset hs)
  have hin : Ω' ⊆ Ω := fun x hx => ((Set.ext_iff.mp hcompl x).mp
    fun hxP => (hf ▸ hxP).2 (ho.interior_eq.symm ▸ hx)).resolve_right
      fun hU => disjoint_left.mp hud hU hx
  refine (hsp Ω hΩ_conn (hcompl.symm ▸ subset_union_left)).elim (Subset.antisymm hin) fun hdj => ?_
  rw [← hf, subset_empty_iff.mp fun x hx => disjoint_left.mp hdj (hin hx) hx, frontier_empty] at hP
  exact False.elim (not_nonempty_empty hP)

private theorem clust_pr : ∀ t : ℕ, ∃ p : Fin t → ℕ, (∀ j, Nat.Prime (p j)) ∧ StrictMono p
  | 0 => ⟨Fin.elim0, fun j => j.elim0, fun j => j.elim0⟩
  | t + 1 => by
    obtain ⟨p, hp, hm⟩ := clust_pr t
    obtain ⟨q, hq, hqp⟩ := Nat.exists_infinite_primes ((∑ j, p j) + 1)
    refine ⟨fun j => if h : j.1 < t then p ⟨j.1, h⟩ else q,
      fun j => by dsimp only; split_ifs with h; exacts [hp _, hqp], fun a b (hab : a.1 < b.1) => ?_⟩
    have ha : a.1 < t := by omega
    dsimp only; rw [dif_pos ha]; split_ifs with hb
    · exact hm (show (⟨a.1, ha⟩ : Fin t) < ⟨b.1, hb⟩ from hab)
    · have := Finset.single_le_sum (fun i _ => Nat.zero_le (p i)) (Finset.mem_univ ⟨a.1, ha⟩); omega

/-- Prime-reciprocal cluster subset-sum lemma: for every `k ≥ 2`, there exist `m` positive weights
`w : Fin m → (0, 1]` and `k` nonempty blocks of pairwise distinct cardinalities (given by `1` and
`k - 1` distinct primes) that are the exact solutions of `∑_{i ∈ S} w_i = 1`. -/
theorem exists_prime_cluster_weights (k : ℕ) (hk : 2 ≤ k) :
    ∃ (m : ℕ) (w : Fin m → ℝ) (blocks : Fin k → Finset (Fin m)),
      (∀ i : Fin m, 0 < w i ∧ w i ≤ 1) ∧
      (∀ a : Fin k, 1 ≤ (blocks a).card) ∧
      Function.Injective (fun a : Fin k => (blocks a).card) ∧
      (∀ a : Fin k, ∑ i ∈ blocks a, w i = 1) ∧
      ∀ S : Finset (Fin m), (∑ i ∈ S, w i = 1) ↔ ∃ a : Fin k, S = blocks a := by
  obtain ⟨t, rfl⟩ : ∃ t, k = t + 1 := ⟨k - 1, by omega⟩
  obtain ⟨p, hp, hmono⟩ := clust_pr t; let sz : Fin (t + 1) → ℕ := Fin.cases 1 p
  have hps : ∀ a, 1 ≤ sz a := Fin.cases le_rfl fun j => (hp j).one_lt.le
  have hij : Function.Injective sz := fun a b hab => by
    rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨i, rfl⟩ <;>
      rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨j, rfl⟩
    exacts [rfl, False.elim ((hp j).one_lt.ne hab), False.elim ((hp i).one_lt.ne' hab),
      congrArg Fin.succ (hmono.injective hab)]
  let m := Fintype.card (Σ a, Fin (sz a)); let e : (Σ a, Fin (sz a)) ≃ Fin m := Fintype.equivFin _
  let w : Fin m → ℝ := fun i => (sz (e.symm i).1 : ℝ)⁻¹
  let bl : Fin (t + 1) → Finset (Fin m) := fun a => Finset.univ.map ⟨fun r => e ⟨a, r⟩,
    fun _ _ h => eq_of_heq (Sigma.mk.inj_iff.mp (e.injective h)).2⟩
  have hc : ∀ a, (bl a).card = sz a := fun a => (Finset.card_map _).trans (Finset.card_fin _)
  have hm : ∀ a i, i ∈ bl a ↔ (e.symm i).1 = a := fun a i => Finset.mem_map.trans
    ⟨fun ⟨r, _, h⟩ => by rw [← (show e ⟨a, r⟩ = i from h), e.symm_apply_apply], fun h => by
      rcases s : e.symm i with ⟨b, r⟩; cases (by simpa [s] using h : b = a)
      exact ⟨r, Finset.mem_univ _, (congrArg e s).symm.trans (e.apply_symm_apply i)⟩⟩
  have hnz : ∀ a, (sz a : ℝ) ≠ 0 := fun a => Nat.cast_ne_zero.mpr (by linarith [hps a])
  have hsm : ∀ (T : Finset (Fin m)) (a), (∀ i ∈ T, i ∈ bl a) →
      ∑ i ∈ T, w i = T.card * (sz a : ℝ)⁻¹ := fun T a hT => by
    rw [Finset.sum_congr rfl fun i hi => congrArg (fun x => (sz x : ℝ)⁻¹) ((hm a i).mp (hT i hi)),
      Finset.sum_const, nsmul_eq_mul]
  have hsb : ∀ a, ∑ i ∈ bl a, w i = 1 := fun a =>
    (hsm _ a fun _ => id).trans (by rw [hc a, mul_inv_cancel₀ (hnz a)])
  refine ⟨m, w, bl, fun _ => ⟨inv_pos.mpr (Nat.cast_pos.mpr (hps _)),
      inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr (hps _))⟩, fun a => (hc a).symm ▸ hps a,
    fun a b h => hij ((hc a).symm.trans (h.trans (hc b))), hsb,
    fun S => ⟨fun hS => ?_, fun ⟨a, ha⟩ => ha ▸ hsb a⟩⟩
  let F : Fin (t + 1) → Finset (Fin m) := fun a => S.filter fun i => (e.symm i).1 = a
  have hFs : ∀ a, F a ⊆ bl a := fun a _ h => (hm a _).mpr (Finset.mem_filter.mp h).2
  let c : Fin (t + 1) → ℕ := fun a => (F a).card
  have hc' : ∀ a, c a ≤ sz a := fun a => hc a ▸ Finset.card_le_card (hFs a)
  have hdc : ∑ a, (c a : ℝ) * (sz a : ℝ)⁻¹ = 1 := by
    rw [← hS, ← Finset.sum_fiberwise_of_maps_to (g := fun i => (e.symm i).1)
      (fun _ _ => Finset.mem_univ _)]
    exact Finset.sum_congr rfl fun a _ => (hsm _ a (hFs a)).symm
  let Q : Fin (t + 1) → ℕ := fun a => ∏ b ∈ Finset.univ.erase a, sz b
  have hPQ : ∀ a, sz a * Q a = ∏ b, sz b := fun a => Finset.mul_prod_erase _ sz (Finset.mem_univ a)
  have hnt : ∑ a, c a * Q a = ∏ b, sz b := Nat.cast_injective (R := ℝ) <| by
    rw [Nat.cast_sum, ← one_mul ((∏ b, sz b : ℕ) : ℝ), ← hdc, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [mul_assoc, ← hPQ a]; push_cast; rw [inv_mul_cancel_left₀ (hnz a)]
  have hfl : ∀ a, c a = 0 ∨ c a = sz a := Fin.cases
    (by have h0 : c 0 ≤ 1 := hc' 0; change c 0 = 0 ∨ c 0 = 1; omega) fun j => by
      have hdP : p j ∣ ∏ b, sz b := ⟨Q j.succ, (hPQ j.succ).symm⟩
      have hdO : p j ∣ ∑ b ∈ Finset.univ.erase j.succ, c b * Q b := Finset.dvd_sum fun b hb =>
        dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem sz
          (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hb).1.symm, Finset.mem_univ _⟩)) _
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j.succ)] at hnt
      refine ((hp j).dvd_mul.mp ((Nat.dvd_add_iff_left hdO).mpr (hnt.symm ▸ hdP))).elim
        (fun d => (Nat.eq_zero_or_pos _).imp id fun h => le_antisymm (hc' _) (Nat.le_of_dvd h d))
        fun d => False.elim ?_
      obtain ⟨b, hb, d'⟩ := ((hp j).prime.dvd_finsetProd_iff _).mp d
      rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨l, rfl⟩
      exacts [(hp j).not_dvd_one d', (Finset.mem_erase.mp hb).1 (congrArg Fin.succ
        (hmono.injective (((hp l).dvd_iff_eq (hp j).ne_one).mp d')))]
  have hPp : 0 < ∏ b, sz b := Finset.prod_pos fun b _ => hps b
  obtain ⟨a, ha⟩ : ∃ a, c a ≠ 0 := by_contra fun h => hPp.ne <|
    (Finset.sum_eq_zero fun b _ => by simp [not_not.mp fun m => h ⟨b, m⟩]).symm.trans hnt
  have ho : ∀ {b}, c b ≠ 0 → b = a := fun {b} hb => by_contra fun hba => by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), ← Finset.add_sum_erase _ _
      (Finset.mem_erase.mpr ⟨hba, Finset.mem_univ b⟩), (hfl a).resolve_left ha,
      (hfl b).resolve_left hb, hPQ a, hPQ b] at hnt; omega
  exact ⟨a, Finset.Subset.antisymm (fun i hi => (hm a i).mpr <| ho
    (Finset.card_pos.mpr ⟨i, show i ∈ F (e.symm i).1 from Finset.mem_filter.mpr ⟨hi, rfl⟩⟩).ne')
    (Finset.eq_of_subset_of_card_le (hFs a) (by rw [hc a, ← (hfl a).resolve_left ha]) ▸
      Finset.filter_subset _ S)⟩

private def curve_arc {X : Type*} [TopologicalSpace X] (α : ℝ → X) : Prop :=
  ContinuousOn α sph_I ∧ InjOn α sph_I ∧ IsOpen (α '' sph_O)

private theorem curve_open {X : Type*} [TopologicalSpace X] [T2Space X]
    {α : ℝ → X} (hα : curve_arc α) {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) : IsOpen (α '' Ioo a b) := by
  by_cases hab : a < b
  · have heq : α '' Ioo a b = (α '' sph_O) \ (α '' Icc 0 a ∪ α '' Icc b 1) := Set.ext fun _ =>
      ⟨by rintro ⟨t, ht, rfl⟩; have m : t ∈ sph_O := ⟨ha.trans_lt ht.1, ht.2.trans_le hb⟩
          refine ⟨⟨t, m, rfl⟩, ?_⟩; rintro (⟨s, hs, e⟩ | ⟨s, hs, e⟩)
          exacts [ht.1.not_ge (hα.2.1 ⟨hs.1, hs.2.trans (hab.le.trans hb)⟩ ⟨m.1.le, m.2.le⟩ e ▸
            hs.2), ht.2.not_ge (hα.2.1 ⟨(ha.trans hab.le).trans hs.1, hs.2⟩ ⟨m.1.le, m.2.le⟩ e ▸
            hs.1)],
       fun ⟨⟨t, ht, hx⟩, hn⟩ => ⟨t, ⟨not_le.mp fun h => hn (Or.inl ⟨t, ⟨ht.1.le, h⟩, hx⟩),
         not_le.mp fun h => hn (Or.inr ⟨t, ⟨h, ht.2.le⟩, hx⟩)⟩, hx⟩⟩
    exact heq ▸ hα.2.2.sdiff ((isCompact_Icc.image_of_continuousOn (hα.1.mono (Icc_subset_Icc_right
      (hab.le.trans hb)))).isClosed.union (isCompact_Icc.image_of_continuousOn
      (hα.1.mono (Icc_subset_Icc_left (ha.trans hab.le)))).isClosed)
  · simp [Ioo_eq_empty hab]

private theorem curve_rev {X : Type*} [TopologicalSpace X] {α : ℝ → X} (hα : curve_arc α) :
    curve_arc (fun t => α (1 - t)) ∧ (fun t => α (1 - t)) '' sph_I = α '' sph_I ∧
      (fun t => α (1 - t)) '' sph_O = α '' sph_O := by
  have hm : ∀ {t : ℝ}, t ∈ sph_I → 1 - t ∈ sph_I := fun h => ⟨sub_nonneg.mpr h.2, sub_le_self 1 h.1⟩
  have hmo : ∀ {t : ℝ}, t ∈ sph_O → 1 - t ∈ sph_O := fun h => ⟨sub_pos.mpr h.2, sub_lt_self 1 h.1⟩
  have hoo : (fun t => α (1 - t)) '' sph_O = α '' sph_O := Set.ext fun _ =>
    ⟨fun ⟨_, h, e⟩ => ⟨_, hmo h, e⟩, fun ⟨_, h, e⟩ => ⟨_, hmo h, by simpa using e⟩⟩
  exact ⟨⟨hα.1.comp (by fun_prop) fun _ => hm,
    fun _ s _ t e => by linarith [hα.2.1 (hm s) (hm t) e], hoo.symm ▸ hα.2.2⟩, Set.ext fun _ =>
      ⟨fun ⟨_, h, e⟩ => ⟨_, hm h, e⟩, fun ⟨_, h, e⟩ => ⟨_, hm h, by simpa using e⟩⟩, hoo⟩

private theorem curve_sub {X : Type*} [TopologicalSpace X] [T2Space X]
    {α : ℝ → X} (hα : curve_arc α) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    curve_arc (fun t => α (a + t * (b - a))) ∧
      (fun t => α (a + t * (b - a))) '' sph_O = α '' Ioo a b := by
  have hp : 0 < b - a := sub_pos.mpr hab
  have hm : ∀ {t}, t ∈ sph_I → a + t * (b - a) ∈ sph_I := fun h =>
    ⟨by nlinarith only [ha, h.1, hp], by nlinarith only [hb, h.2, hp]⟩
  have hoo : (fun t => α (a + t * (b - a))) '' sph_O = α '' Ioo a b := Set.ext fun _ =>
    ⟨fun ⟨t, h, e⟩ => ⟨_, ⟨by nlinarith only [h.1, hp], by nlinarith only [h.2, hp]⟩, e⟩,
     fun ⟨s, h, e⟩ => ⟨(s - a) / (b - a), ⟨div_pos (sub_pos.mpr h.1) hp, (div_lt_one hp).mpr
       (by linarith [h.2])⟩, by dsimp only; rwa [div_mul_cancel₀ _ hp.ne', add_sub_cancel]⟩⟩
  exact ⟨⟨hα.1.comp (by fun_prop) fun _ => hm, fun _ s _ t e => mul_right_cancel₀ hp.ne'
    (add_left_cancel (hα.2.1 (hm s) (hm t) e)), hoo.symm ▸ curve_open hα ha hb⟩, hoo⟩

private theorem curve_clos {X : Type*} [TopologicalSpace X] {γ : ℝ → X} {C : Set X}
    {p q : ℝ} (hγ : ContinuousOn γ (Icc p q)) (hC : IsClosed C) (hpq : p < q)
    (h : ∀ s ∈ Ioo p q, γ s ∈ C) {s : ℝ} (hs : s ∈ Icc p q) : γ s ∈ C :=
  ((hγ.preimage_isClosed_of_isClosed isClosed_Icc hC).closure_subset (closure_mono
    (s := Ioo p q) (t := Icc p q ∩ γ ⁻¹' C) (fun _ r => ⟨Ioo_subset_Icc_self r, h _ r⟩)
    (by rwa [closure_Ioo hpq.ne]))).2

private theorem curve_lift {X : Type*} [TopologicalSpace X] [T2Space X]
    {α φ : ℝ → X} (hα : curve_arc α) (hφ : curve_arc φ) {r0 : ℝ} (s0 : r0 ∈ sph_O)
    (heq : φ r0 = α 1) : ∃ δ ∈ Ioo (0 : ℝ) (1 / 2), ∃ g : ℝ → ℝ,
      ContinuousOn g (Icc (1 - δ) 1) ∧ (∀ t ∈ Icc (1 - δ) 1, g t ∈ sph_I ∧ φ (g t) = α t) ∧
      g 1 = r0 ∧ g (1 - δ) ≠ r0 := by
  obtain ⟨η, hη, hαη⟩ := mem_nhdsWithin_iff.mp
    (hα.1 1 ⟨zero_le_one, le_rfl⟩ (hφ.2.2.mem_nhds ⟨r0, s0, heq⟩))
  let δ := min (1 / 3) (η / 2); have hδ : δ ∈ Ioo (0 : ℝ) (1 / 2) :=
    ⟨lt_min (by norm_num) (half_pos hη), (min_le_left _ _).trans_lt (by norm_num)⟩
  have hsub : Icc (1 - δ) 1 ⊆ sph_I := Icc_subset_Icc_left (by linarith [hδ.2])
  let ep : sph_I ≃ₜ φ '' sph_I := Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (fun t => ⟨φ t.1, t.1, t.2, rfl⟩)
      ⟨fun s t h => Subtype.ext (hφ.2.1 s.2 t.2 (congrArg Subtype.val h)),
        fun ⟨_, t, ht, h⟩ => ⟨⟨t, ht⟩, Subtype.ext h⟩⟩)
    (Continuous.subtype_mk hφ.1.domRestrict _)
  let cl : ℝ → ℝ := fun t => max (1 - δ) (min 1 t)
  have hc' : ∀ t, cl t ∈ Icc (1 - δ) 1 :=
    fun _ => ⟨le_max_left _ _, max_le (sub_le_self 1 hδ.1.le) (min_le_left _ _)⟩
  have hin : ∀ t, α (cl t) ∈ φ '' sph_I := fun t => image_mono Ioo_subset_Icc_self <|
    hαη ⟨mem_ball.mpr (by rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (hc' t).2)]; linarith
      [(hc' t).1, min_le_right (1 / 3) (η / 2)]), hsub (hc' t)⟩
  let g : ℝ → ℝ := fun t => (ep.symm ⟨α (cl t), hin t⟩).1
  have hgm : ∀ t ∈ Icc (1 - δ) 1, g t ∈ sph_I ∧ φ (g t) = α t := fun t ht =>
    ⟨(ep.symm _).2, (congrArg Subtype.val (ep.apply_symm_apply _)).trans
      (congrArg α ((congrArg _ (min_eq_right ht.2)).trans (max_eq_right ht.1)))⟩
  have hd0 : 1 - δ ∈ Icc (1 - δ) 1 := ⟨le_rfl, sub_le_self 1 hδ.1.le⟩
  have h1 : (1 : ℝ) ∈ Icc (1 - δ) 1 := ⟨sub_le_self 1 hδ.1.le, le_rfl⟩
  exact ⟨δ, hδ, g, (continuous_subtype_val.comp (ep.symm.continuous.comp (Continuous.subtype_mk
    ((hα.1.mono hsub).comp_continuous (by unfold cl; fun_prop) hc') _))).continuousOn, hgm,
    hφ.2.1 (hgm 1 h1).1 ⟨s0.1.le, s0.2.le⟩ ((hgm 1 h1).2.trans heq.symm), fun h => hδ.1.ne'
      (by linarith [hα.2.1 (hsub hd0) ⟨zero_le_one, le_rfl⟩ ((hgm _ hd0).2.symm.trans (h ▸ heq))])⟩

private theorem curve_nhd {X : Type*} [TopologicalSpace X] [T2Space X]
    {α β φ : ℝ → X} (hα : curve_arc α) (hβ : curve_arc β) (hφ : curve_arc φ)
    (hj : α 1 = β 0) (hi : ∀ t ∈ Ioo (1 / 2 : ℝ) 1, ∀ s ∈ Ioo (0 : ℝ) (1 / 2), α t ≠ β s)
    (hm : α 1 ∈ φ '' sph_O) : α '' sph_O ∪ {α 1} ∪ β '' sph_O ∈ 𝓝 (α 1) := by
  obtain ⟨r, hr, he⟩ := hm; have hhf : ∀ {γ : ℝ → X}, curve_arc γ → γ 1 = α 1 →
      ∃ u ∈ sph_I, u ≠ r ∧ ∀ s ∈ uIcc u r, φ s ∈ γ '' Ioo (1 / 2) 1 ∪ {α 1} :=
    fun hγ h1 => by
      obtain ⟨δ, hδ, g, hgc, hgm, hg1, hne⟩ := curve_lift hγ hφ hr (he.trans h1.symm)
      refine ⟨g (1 - δ), (hgm _ ⟨le_rfl, sub_le_self 1 hδ.1.le⟩).1, hne, fun s hs => ?_⟩
      have heq := uIcc_of_le (sub_le_self 1 hδ.1.le)
      obtain ⟨t, ht, rfl⟩ := intermediate_value_uIcc (heq.symm ▸ hgc) (hg1.symm ▸ hs)
      rw [heq] at ht; rw [(hgm t ht).2]
      exact (eq_or_ne t 1).elim (fun h => Or.inr (h.symm ▸ h1)) fun h =>
        Or.inl ⟨t, ⟨by linarith [ht.1, hδ.2], lt_of_le_of_ne ht.2 h⟩, rfl⟩
  obtain ⟨u, hu, ne1, kv1⟩ := hhf hα rfl
  obtain ⟨v, hv, ne2, kv2⟩ := hhf (curve_rev hβ).1 (by simp [hj])
  have hno : ∀ c ∈ uIcc u r, c ∈ uIcc v r → c = r := fun c a b =>
    hφ.2.1 ⟨(le_min hu.1 hr.1.le).trans a.1, a.2.trans (max_le hu.2 hr.2.le)⟩
      ⟨hr.1.le, hr.2.le⟩ <| by
        rcases kv1 c a with ⟨t, ht, et⟩ | e1
        · rcases kv2 c b with ⟨s, hs, es⟩ | e2
          exacts [False.elim (hi t ht (1 - s) ⟨sub_pos.mpr hs.2, by linarith [hs.1]⟩
            (et.trans es.symm)), e2.trans he.symm]
        · exact e1.trans he.symm
  have hlo : min u v < r := by_contra fun h => by
    have e := hno (min u v) ⟨min_le_of_right_le (not_lt.mp h), le_max_of_le_left (min_le_left _ _)⟩
      ⟨min_le_of_right_le (not_lt.mp h), le_max_of_le_left (min_le_right _ _)⟩
    exact (min_choice u v).elim (fun m => ne1 (m ▸ e)) fun m => ne2 (m ▸ e)
  have hhi : r < max u v := by_contra fun h => by
    have e := hno (max u v) ⟨min_le_of_left_le (le_max_left _ _), le_max_of_le_right (not_lt.mp h)⟩
      ⟨min_le_of_left_le (le_max_right _ _), le_max_of_le_right (not_lt.mp h)⟩
    exact (max_choice u v).elim (fun m => ne1 (m ▸ e)) fun m => ne2 (m ▸ e)
  refine mem_of_superset ((curve_open hφ (le_min hu.1 hv.1) (max_le hu.2 hv.2)).mem_nhds
    ⟨r, ⟨hlo, hhi⟩, he⟩) ?_
  rintro _ ⟨s, ⟨h1, h2⟩, rfl⟩
  have hm' : s ∈ uIcc u r ∨ s ∈ uIcc v r := (le_total s r).elim
    (fun h => (min_lt_iff.mp h1).imp (fun a => ⟨min_le_of_left_le a.le, le_max_of_le_right h⟩)
      fun a => ⟨min_le_of_left_le a.le, le_max_of_le_right h⟩)
    fun h => (lt_max_iff.mp h2).imp (fun a => ⟨min_le_of_right_le h, le_max_of_le_left a.le⟩)
      fun a => ⟨min_le_of_right_le h, le_max_of_le_left a.le⟩
  exact hm'.elim (fun h => Or.inl ((kv1 s h).imp_left
    fun m => image_mono (Ioo_subset_Ioo_left (by norm_num)) m)) fun h => (kv2 s h).elim
    (fun ⟨t, ht, e⟩ => Or.inr ⟨1 - t, ⟨sub_pos.mpr ht.2, by linarith [ht.1]⟩, e⟩) (Or.inl ∘ Or.inr)

private theorem curve_join {X : Type*} [TopologicalSpace X] [T2Space X]
    {α β φ : ℝ → X} (hα : curve_arc α) (hβ : curve_arc β) (hφ : curve_arc φ)
    (hj : α 1 = β 0) (hi : ∀ t ∈ sph_I, ∀ s ∈ Ioc (0 : ℝ) 1, α t ≠ β s)
    (hm : α 1 ∈ φ '' sph_O) :
    ∃ α', curve_arc α' ∧ α' '' sph_O = α '' sph_O ∪ {α 1} ∪ β '' sph_O := by
  let α' : ℝ → X := fun t => if t ≤ 1 / 2 then α (2 * t) else β (2 * t - 1)
  have hoo : α' '' sph_O = α '' sph_O ∪ {α 1} ∪ β '' sph_O := Set.ext fun _ => ⟨by
    rintro ⟨t, ht, rfl⟩; dsimp only [α']; split_ifs with h
    · exact (eq_or_ne t (1 / 2)).elim (fun e => Or.inl (Or.inr (by norm_num [e]))) fun e =>
        Or.inl (Or.inl ⟨2 * t, ⟨by linarith [ht.1], by linarith [lt_of_le_of_ne h e]⟩, rfl⟩)
    · exact Or.inr ⟨2 * t - 1, ⟨by linarith, by linarith [ht.2]⟩, rfl⟩, by
    rintro ((⟨s, h, rfl⟩ | rfl) | ⟨s, h, rfl⟩)
    exacts [⟨s / 2, ⟨by linarith [h.1], by linarith [h.2]⟩, (if_pos (by linarith [h.2])).trans
      (congrArg α (by ring))⟩, ⟨1 / 2, by norm_num, by norm_num [α']⟩,
      ⟨(s + 1) / 2, ⟨by linarith [h.1], by linarith [h.2]⟩,
        (if_neg (by linarith [h.1])).trans (congrArg β (by ring))⟩]⟩
  have hct : ContinuousOn α' sph_I := (Continuous.if_le
    (hα.1.comp_continuous (sph_cc.comp (by fun_prop : Continuous fun t : ℝ => 2 * t))
      fun _ => sph_cm _)
    (hβ.1.comp_continuous (sph_cc.comp (by fun_prop : Continuous fun t : ℝ => 2 * t - 1))
      fun _ => sph_cm _) continuous_id (continuous_const (y := (1 / 2 : ℝ)))
    fun t (ht : t = 1 / 2) => by
      dsimp only [Function.comp_apply]
      rw [ht, show (2 : ℝ) * (1 / 2) = 1 by norm_num, sub_self, sph_cl1 le_rfl, sph_cl0 le_rfl,
        hj]).continuousOn.congr fun t ht => by
      dsimp only [Function.comp_apply, id_eq, α']; split_ifs with h
      · exact (congrArg α (by rw [sph_cl, min_eq_right (by linarith [h]),
          max_eq_right (by linarith [ht.1])])).symm
      · exact (congrArg β (by rw [sph_cl, min_eq_right (by linarith [ht.2]),
          max_eq_right (by linarith [h])])).symm
  refine ⟨α', ⟨hct, fun s hs t ht e => ?_, isOpen_iff_mem_nhds.mpr ?_⟩, hoo⟩
  · dsimp only [α'] at e; split_ifs at e with s2 t2 t2
    · linarith [hα.2.1 ⟨by linarith [hs.1], by linarith⟩ ⟨by linarith [ht.1], by linarith⟩ e]
    · exact (hi _ ⟨by linarith [hs.1], by linarith⟩ _ ⟨by linarith, by linarith [ht.2]⟩ e).elim
    · exact (hi _ ⟨by linarith [ht.1], by linarith⟩ _ ⟨by linarith, by linarith [hs.2]⟩ e.symm).elim
    · linarith [hβ.2.1 ⟨by linarith, by linarith [hs.2]⟩ ⟨by linarith, by linarith [ht.2]⟩ e]
  · rw [hoo]; rintro _ ((h | rfl) | h)
    exacts [mem_of_superset (hα.2.2.mem_nhds h) fun _ m => Or.inl (Or.inl m), curve_nhd hα hβ hφ hj
      (fun t a s b => hi t ⟨by linarith [a.1], a.2.le⟩ s ⟨b.1, by linarith [b.2]⟩) hm,
      mem_of_superset (hβ.2.2.mem_nhds h) fun _ m => Or.inr m]

private theorem curve_close {X : Type*} [TopologicalSpace X] [T2Space X] [ConnectedSpace X]
    (hch : ∀ x : X, ∃ φ, curve_arc φ ∧ x ∈ φ '' sph_O) {α β : ℝ → X}
    (hα : curve_arc α) (hβ : curve_arc β) (h0 : α 0 = β 0) (h1 : α 1 = β 1)
    (hdj : ∀ s ∈ sph_O, β s ∉ α '' sph_I) : Nonempty (X ≃ₜ unitSphere 1) := by
  have hend : ∀ {a b : ℝ → X}, curve_arc a → curve_arc b → a 1 = b 1 →
      (∀ s ∈ sph_O, b s ∉ a '' sph_I) → a '' sph_I ∪ b '' sph_I ∈ 𝓝 (a 1) :=
    fun {a b} ha hb hab hbd => by
      obtain ⟨φ, hφ, hφ1⟩ := hch (a 1); obtain ⟨hbr, _, hbo⟩ := curve_rev hb
      refine mem_of_superset (curve_nhd ha hbr hφ (by simpa using hab)
        (fun t ht s hs e => hbd (1 - s) ⟨by linarith [hs.2], sub_lt_self 1 hs.1⟩
          ⟨t, ⟨by linarith [ht.1], ht.2.le⟩, e⟩) hφ1) ?_
      rw [hbo]; rintro _ ((h | rfl) | h)
      exacts [Or.inl (image_mono Ioo_subset_Icc_self h), Or.inl ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩,
        Or.inr (image_mono Ioo_subset_Icc_self h)]
  have hio : ∀ {t : ℝ}, t ∈ sph_I → t = 0 ∨ t = 1 ∨ t ∈ sph_O := fun h =>
    (eq_or_ne _ 0).imp_right fun a => (eq_or_ne _ 1).imp_right
      fun b => ⟨lt_of_le_of_ne h.1 a.symm, lt_of_le_of_ne h.2 b⟩
  have h0n : α '' sph_I ∪ β '' sph_I ∈ 𝓝 (α 0) := by
    obtain ⟨ar, ac, _⟩ := curve_rev hα; obtain ⟨br, bc, _⟩ := curve_rev hβ
    simpa [ac, bc] using hend ar br (by simpa using h0) fun s hs h =>
      hdj (1 - s) ⟨sub_pos.mpr hs.2, sub_lt_self 1 hs.1⟩ (ac ▸ h)
  have hSu : α '' sph_I ∪ β '' sph_I = univ := IsClopen.eq_univ
    ⟨(isCompact_Icc.image_of_continuousOn hα.1).isClosed.union
      (isCompact_Icc.image_of_continuousOn hβ.1).isClosed, isOpen_iff_mem_nhds.mpr <| by
        rintro _ (⟨t, h, rfl⟩ | ⟨t, h, rfl⟩) <;> rcases hio h with rfl | rfl | o
        exacts [h0n, hend hα hβ h1 hdj, mem_of_superset (hα.2.2.mem_nhds ⟨t, o, rfl⟩)
          fun _ m => Or.inl (image_mono Ioo_subset_Icc_self m), h0 ▸ h0n, h1 ▸ hend hα hβ h1 hdj,
          mem_of_superset (hβ.2.2.mem_nhds ⟨t, o, rfl⟩)
            fun _ m => Or.inr (image_mono Ioo_subset_Icc_self m)]⟩
    ⟨α 0, Or.inl ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩⟩
  have hsq : ∀ z : unitSphere 1, (z.1.ofLp 0) ^ 2 + (z.1.ofLp 1) ^ 2 = 1 := fun z => by
    have h := congrArg (· ^ 2) (sph_nm z)
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
      Fin.sum_univ_two] at h; simpa [sq_abs] using h
  let τ : unitSphere 1 → ℝ := fun z => (1 - z.1.ofLp 0) / 2
  have hpm : ∀ z, τ z ∈ sph_I := fun z => by
    dsimp only [τ]
    exact ⟨by nlinarith only [hsq z, sq_nonneg (z.1.ofLp 1), sq_nonneg (z.1.ofLp 0 - 1)],
           by nlinarith only [hsq z, sq_nonneg (z.1.ofLp 1), sq_nonneg (z.1.ofLp 0 + 1)]⟩
  let Ψ : unitSphere 1 → X := fun z => if 0 ≤ z.1.ofLp 1 then α (τ z) else β (τ z)
  have hΨc : Continuous Ψ := Continuous.if_le (hα.1.comp_continuous (by unfold τ; fun_prop) hpm)
    (hβ.1.comp_continuous (by unfold τ; fun_prop) hpm) continuous_const
    ((EuclideanSpace.proj 1).continuous.comp continuous_subtype_val) fun z hz => by
      have h02 : (z.1.ofLp 0) ^ 2 = 1 := by have s := hsq z; rw [← hz] at s; linarith
      rcases sq_eq_one_iff.mp h02 with e | e
      exacts [by simpa [τ, e] using h0, by norm_num [τ, e, h1]]
  have hxt : ∀ {u v : unitSphere 1}, τ u = τ v → 0 ≤ u.1.ofLp 1 * v.1.ofLp 1 → u = v :=
    fun {u v} e hp => Subtype.ext <| by
      have e0 : u.1.ofLp 0 = v.1.ofLp 0 := by dsimp only [τ] at e; linarith
      have s1 : (u.1.ofLp 1) ^ 2 = (v.1.ofLp 1) ^ 2 := by
        have s := hsq u; rw [e0] at s; linarith [hsq v]
      ext i; fin_cases i
      · exact e0
      · exact (sq_eq_sq_iff_eq_or_eq_neg.mp s1).elim id fun h => by
          have h0 : v.1.ofLp 1 = 0 := by rw [h] at hp; nlinarith only [hp, sq_nonneg (v.1.ofLp 1)]
          change u.1.ofLp 1 = v.1.ofLp 1; simp [h, h0]
  have hpo : ∀ {z : unitSphere 1}, ¬ 0 ≤ z.1.ofLp 1 → τ z ∈ sph_O := fun {z} h => by
    have hp := sq_pos_of_ne_zero (not_le.mp h).ne; dsimp only [τ]
    exact ⟨by nlinarith only [hsq z, hp, sq_nonneg (z.1.ofLp 0 - 1)],
           by nlinarith only [hsq z, hp, sq_nonneg (z.1.ofLp 0 + 1)]⟩
  have hij : Function.Injective Ψ := fun u v e => by
    dsimp only [Ψ] at e; split_ifs at e with p1 p2 p2
    exacts [hxt (hα.2.1 (hpm u) (hpm v) e) (mul_nonneg p1 p2),
      False.elim (hdj _ (hpo p2) ⟨_, hpm u, e⟩), False.elim (hdj _ (hpo p1) ⟨_, hpm v, e.symm⟩),
      hxt (hβ.2.1 (hpm u) (hpm v) e) (mul_nonneg_of_nonpos_of_nonpos (not_le.mp p1).le
        (not_le.mp p2).le)]
  have hpt : ∀ θ : ℝ, ∃ z : unitSphere 1, τ z = (1 - Real.cos θ) / 2 ∧ z.1.ofLp 1 = Real.sin θ :=
    fun θ => ⟨⟨WithLp.toLp 2 ![Real.cos θ, Real.sin θ], sph_mem.mpr <| by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [sq_abs, Real.cos_sq_add_sin_sq]⟩,
      rfl, rfl⟩
  have hcs : ∀ {t}, t ∈ sph_I → (1 - Real.cos (Real.arccos (1 - 2 * t))) / 2 = t :=
    fun ht => by rw [Real.cos_arccos (by linarith [ht.2]) (by linarith [ht.1])]; ring
  have hup : ∀ {t}, t ∈ sph_I → ∃ z, Ψ z = α t := fun {t} ht => by
    obtain ⟨z, z0, z1⟩ := hpt (Real.arccos (1 - 2 * t))
    exact ⟨z, (if_pos (by rw [z1, Real.sin_arccos]; exact Real.sqrt_nonneg _)).trans
      (congrArg α (z0.trans (hcs ht)))⟩
  have hsurj : Function.Surjective Ψ := fun x => by
    rcases hSu.symm ▸ mem_univ x with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
    · exact hup ht
    · rcases hio ht with rfl | rfl | ho
      exacts [h0 ▸ hup ⟨le_rfl, zero_le_one⟩, h1 ▸ hup ⟨zero_le_one, le_rfl⟩, by
        obtain ⟨z, z0, z1⟩ := hpt (-Real.arccos (1 - 2 * t))
        refine ⟨z, (if_neg ?_).trans (congrArg β (by rw [z0, Real.cos_neg, hcs ht]))⟩
        rw [z1, Real.sin_neg, Real.sin_arccos, not_le, neg_lt_zero, Real.sqrt_pos]
        nlinarith only [ho.1, ho.2]]
  exact ⟨(@Continuous.homeoOfEquivCompactToT2 _ _ _ _
    (isCompact_iff_compactSpace.mp (unitSphere_nonempty_compact 1).2) _
    (Equiv.ofBijective Ψ ⟨hij, hsurj⟩) hΨc).symm⟩

private theorem curve_step {X : Type*} [TopologicalSpace X] [T2Space X] [ConnectedSpace X]
    (hch : ∀ x : X, ∃ φ, curve_arc φ ∧ x ∈ φ '' sph_O) {α γ : ℝ → X}
    (hα : curve_arc α) (hγ : curve_arc γ) {r1 δ : ℝ} (hr1 : r1 ∈ sph_O)
    (hg1' : γ r1 = α 1) (hδ : δ ∈ Ioo (0 : ℝ) (1 / 2)) {g : ℝ → ℝ}
    (hgc : ContinuousOn g (Icc (1 - δ) 1))
    (hgm : ∀ t ∈ Icc (1 - δ) 1, g t ∈ sph_I ∧ γ (g t) = α t)
    (hg1 : g 1 = r1) (ha : g (1 - δ) < r1) :
    Nonempty (X ≃ₜ unitSphere 1) ∨ ∃ α', curve_arc α' ∧ α '' sph_O ∪ γ '' sph_O ⊆ α' '' sph_O := by
  have hd1 : 1 - δ ≤ 1 := sub_le_self 1 hδ.1.le
  have hgle : ∀ t ∈ Icc (1 - δ) 1, g t ≤ r1 := fun t ht => not_lt.mp fun hgt => by
    obtain ⟨τ, hτ, hτe⟩ := intermediate_value_Icc ht.1
      (hgc.mono (Icc_subset_Icc_right ht.2)) ⟨ha.le, hgt.le⟩
    have hτm : τ ∈ Icc (1 - δ) 1 := ⟨hτ.1, hτ.2.trans ht.2⟩
    have hτ1 := hα.2.1 ⟨by linarith [hτ.1, hδ.2], hτm.2⟩ ⟨zero_le_one, le_rfl⟩
      ((hgm τ hτm).2.symm.trans (hτe.symm ▸ hg1'))
    exact hgt.ne' ((congrArg g (le_antisymm ht.2 (hτ1 ▸ hτ.2))).trans hg1)
  have hrt : ∀ s ∈ Ioc r1 1, γ s ∉ α '' Icc (1 - δ) 1 := fun s hs ⟨t, ht, e⟩ => by
    linarith [hγ.2.1 ⟨(hr1.1.trans hs.1).le, hs.2⟩ (hgm t ht).1 (e.symm.trans (hgm t ht).2.symm),
      hgle t ht, hs.1]
  have hmd : ∀ s ∈ Ioo (g (1 - δ)) r1, γ s ∈ α '' sph_O := fun s hs => by
    obtain ⟨t, ht, rfl⟩ := intermediate_value_Icc hd1 hgc (by rw [hg1]; exact ⟨hs.1.le, hs.2.le⟩)
    exact ⟨t, ⟨by linarith [ht.1, hδ.2], lt_of_le_of_ne ht.2 fun h => hs.2.ne (h ▸ hg1)⟩,
      (hgm t ht).2.symm⟩
  let Kp := Icc r1 1 ∩ γ ⁻¹' (α '' Icc 0 (1 - δ))
  by_cases hKn : Kp.Nonempty
  · left
    have hs₂ : sInf Kp ∈ Kp := ((hγ.1.mono (Icc_subset_Icc_left
      hr1.1.le)).preimage_isClosed_of_isClosed isClosed_Icc (isCompact_Icc.image_of_continuousOn
        (hα.1.mono (Icc_subset_Icc_right hd1))).isClosed).csInf_mem hKn ⟨r1, fun _ h => h.1.1⟩
    obtain ⟨q2, ht₂, te⟩ := hs₂.2; have hlt : r1 < sInf Kp := lt_of_le_of_ne hs₂.1.1 fun e => by
      linarith [hα.2.1 ⟨ht₂.1, ht₂.2.trans hd1⟩ ⟨zero_le_one, le_rfl⟩
        (te.trans (e ▸ hg1')), ht₂.2, hδ.1]
    have hdj : ∀ s ∈ Ioo r1 (sInf Kp), γ s ∉ α '' sph_I := fun s hs ⟨t, ht, e⟩ =>
      (le_or_gt t (1 - δ)).elim (fun h => not_le_of_gt hs.2 (csInf_le ⟨r1, fun _ h => h.1.1⟩
        ⟨⟨hs.1.le, hs.2.le.trans hs₂.1.2⟩, t, ⟨ht.1, h⟩, e⟩))
        fun h => hrt s ⟨hs.1, hs.2.le.trans hs₂.1.2⟩ ⟨t, ⟨h.le, ht.2⟩, e⟩
    have hn₂ : γ (sInf Kp) ∉ α '' sph_O := curve_clos
      (hγ.1.mono (Icc_subset_Icc hr1.1.le hs₂.1.2)) hα.2.2.isClosed_compl hlt
      (fun s hs h => hdj s hs (image_mono Ioo_subset_Icc_self h)) ⟨hlt.le, le_rfl⟩
    have tz : q2 = 0 := by_contra fun h =>
      hn₂ ⟨q2, ⟨lt_of_le_of_ne ht₂.1 (Ne.symm h), by linarith [ht₂.2, hδ.1]⟩, te⟩
    obtain ⟨hγs, hgo⟩ := curve_sub hγ hr1.1.le hlt hs₂.1.2
    obtain ⟨hβ, _, hβo⟩ := curve_rev hγs
    exact curve_close hch hα hβ (by simpa [tz] using te) (by simpa using hg1'.symm)
      fun s hs hm => by
        obtain ⟨r, hr, e⟩ : γ (r1 + (1 - s) * (sInf Kp - r1)) ∈ γ '' Ioo r1 (sInf Kp) :=
          hgo ▸ hβo ▸ ⟨s, hs, rfl⟩
        exact hdj r hr (e.symm ▸ hm)
  · right
    let Bn := Icc 0 (g (1 - δ)) ∩ γ ⁻¹' (α '' sph_O)ᶜ
    by_cases hBn : Bn.Nonempty
    · have s0 : sSup Bn ∈ Bn := ((hγ.1.mono (Icc_subset_Icc_right
        (ha.trans hr1.2).le)).preimage_isClosed_of_isClosed isClosed_Icc
          hα.2.2.isClosed_compl).csSup_mem hBn ⟨_, fun _ h => h.1.2⟩
      have hlt : sSup Bn < r1 := s0.1.2.trans_lt ha
      have hsub : Icc (sSup Bn) r1 ⊆ sph_I := Icc_subset_Icc s0.1.1 hr1.2.le
      have hoo : ∀ s ∈ Ioo (sSup Bn) r1, γ s ∈ α '' sph_O := fun s hs =>
        (le_or_gt s (g (1 - δ))).elim (fun h => by_contra fun hn => hs.1.not_ge
          (le_csSup ⟨_, fun _ h => h.1.2⟩ ⟨⟨s0.1.1.trans hs.1.le, h⟩, hn⟩)) fun h =>
          hmd s ⟨h, hs.2⟩
      obtain ⟨t, ht, e⟩ := curve_clos (hγ.1.mono hsub)
        (isCompact_Icc.image_of_continuousOn hα.1).isClosed hlt
        (fun s hs => image_mono Ioo_subset_Icc_self (hoo s hs)) ⟨le_rfl, hlt.le⟩
      have hg0 : γ (sSup Bn) = α 0 := (eq_or_ne t 0).elim (· ▸ e.symm) fun h0 => False.elim <|
        (eq_or_ne t 1).elim (fun h1 => hlt.ne (hγ.2.1 (hsub ⟨le_rfl, hlt.le⟩) ⟨hr1.1.le, hr1.2.le⟩
          (e.symm.trans (h1 ▸ hg1'.symm))))
          fun h1 => s0.2 ⟨t, ⟨lt_of_le_of_ne ht.1 h0.symm, lt_of_le_of_ne ht.2 h1⟩, e⟩
      refine ⟨γ, hγ, union_subset (fun x hx => image_mono (Ioo_subset_Ioo s0.1.1 hr1.2.le)
        (by_contra fun hnx => ?_)) Subset.rfl⟩
      have hcv : α '' sph_O ⊆ γ '' Ioo (sSup Bn) r1 ∪ (γ '' Icc (sSup Bn) r1)ᶜ := fun y hy =>
        (em (y ∈ γ '' Icc (sSup Bn) r1)).elim (fun ⟨s, hs, es⟩ => Or.inl <| es ▸ ⟨s,
          ⟨lt_of_le_of_ne hs.1 fun h => by
            rw [← es, ← h, hg0] at hy; obtain ⟨u, hu, e'⟩ := hy
            exact hu.1.ne' (hα.2.1 ⟨hu.1.le, hu.2.le⟩ ⟨le_rfl, zero_le_one⟩ e'),
           lt_of_le_of_ne hs.2 fun h => by
            rw [← es, h, hg1'] at hy; obtain ⟨u, hu, e'⟩ := hy
            exact hu.2.ne (hα.2.1 ⟨hu.1.le, hu.2.le⟩ ⟨zero_le_one, le_rfl⟩ e')⟩, rfl⟩) Or.inr
      obtain ⟨_, _, h1, h2⟩ := (isPreconnected_Ioo.image α (hα.1.mono Ioo_subset_Icc_self)) _ _
        (curve_open hγ s0.1.1 hr1.2.le)
        (isCompact_Icc.image_of_continuousOn (hγ.1.mono hsub)).isClosed.isOpen_compl hcv
        ⟨_, hoo ((sSup Bn + r1) / 2) ⟨by linarith, by linarith⟩, _, ⟨by linarith, by linarith⟩,
          rfl⟩ ⟨x, hx, (hcv hx).resolve_left hnx⟩
      exact h2 (image_mono Ioo_subset_Icc_self h1)
    · obtain ⟨hβ, hβo⟩ := curve_sub hγ hr1.1.le hr1.2 le_rfl
      obtain ⟨α', hα', ho'⟩ := curve_join hα hβ hγ (by simpa using hg1'.symm) (fun t ht r hr e => by
          have hs : r1 + r * (1 - r1) ∈ Ioc r1 1 :=
            ⟨by nlinarith only [hr.1, hr1.2], by nlinarith only [hr.2, hr1.2]⟩
          exact (le_or_gt t (1 - δ)).elim (fun h => hKn ⟨_, ⟨hs.1.le, hs.2⟩, t, ⟨ht.1, h⟩, e⟩)
            fun h => hrt _ hs ⟨t, ⟨h.le, ht.2⟩, e⟩) ⟨r1, hr1, hg1'⟩
      rw [hβo] at ho'; refine ⟨α', hα', ho'.symm ▸ ?_⟩; rintro x (hx | ⟨s, hs, rfl⟩)
      · exact Or.inl (Or.inl hx)
      · rcases lt_trichotomy s r1 with h | rfl | h
        exacts [Or.inl (Or.inl ((le_or_gt s (g (1 - δ))).elim (fun le => by_contra fun hn =>
          hBn ⟨s, ⟨hs.1.le, le⟩, hn⟩) fun gt => hmd s ⟨gt, h⟩)),
          Or.inl (Or.inr hg1'), Or.inr ⟨s, ⟨h, hs.2⟩, rfl⟩]

private theorem curve_circ {X : Type*} [TopologicalSpace X] [T2Space X]
    [CompactSpace X] [ConnectedSpace X] [Nonempty X]
    (hch : ∀ x : X, ∃ γ, curve_arc γ ∧ x ∈ γ '' sph_O) : Nonempty (X ≃ₜ unitSphere 1) := by
  have hst : ∀ {α γ : ℝ → X}, curve_arc α → curve_arc γ → α 1 ∈ γ '' sph_O →
      Nonempty (X ≃ₜ unitSphere 1) ∨ ∃ α', curve_arc α' ∧ α '' sph_O ∪ γ '' sph_O ⊆ α' '' sph_O :=
    fun {α γ} hα hγ ⟨r1, hr1, hg1'⟩ => by
      obtain ⟨δ, hδ, g, hgc, hgm, hg1, hne⟩ := curve_lift hα hγ hr1 hg1'
      refine (lt_or_gt_of_ne hne).elim (curve_step hch hα hγ hr1 hg1' hδ hgc hgm hg1) fun hgt => ?_
      obtain ⟨hgr, _, hgo⟩ := curve_rev hγ
      exact (curve_step hch hα hgr ⟨sub_pos.mpr hr1.2, sub_lt_self 1 hr1.1⟩
        (by simpa using hg1') hδ (g := fun t => 1 - g t) (continuousOn_const.sub hgc)
        (fun t ht => ⟨⟨sub_nonneg.mpr (hgm t ht).1.2, sub_le_self 1 (hgm t ht).1.1⟩,
          by simpa using (hgm t ht).2⟩) (by simp [hg1]) (sub_lt_sub_left hgt 1)).imp_right
        fun h => by rwa [hgo] at h
  obtain ⟨S, hSc⟩ := isCompact_univ.elim_finite_subcover
    (fun γ : {γ : ℝ → X | curve_arc γ} => γ.1 '' sph_O) (fun γ => γ.2.2.2) fun x _ => by
      obtain ⟨γ, hγ, hx⟩ := hch x; exact mem_iUnion.mpr ⟨⟨γ, hγ⟩, hx⟩
  let e := (Fintype.equivFin S).symm; have hcv : ∀ x, ∃ i, x ∈ (e i).1.1 '' sph_O := fun x => by
    obtain ⟨γ, m, hx⟩ := mem_iUnion₂.mp (hSc (mem_univ x)); exact ⟨e.symm ⟨γ, m⟩, by simpa using hx⟩
  have hn1 : ∀ {α : ℝ → X}, curve_arc α → α 1 ∉ α '' sph_O := fun hα ⟨t, ht, e'⟩ =>
    ht.2.ne (hα.2.1 ⟨ht.1.le, ht.2.le⟩ ⟨zero_le_one, le_rfl⟩ e')
  obtain ⟨x0⟩ := (inferInstance : Nonempty X); obtain ⟨i0, _⟩ := hcv x0
  have hnd : ∀ m ≤ Fintype.card S, Nonempty (X ≃ₜ unitSphere 1) ∨
      ∃ I : Finset (Fin (Fintype.card S)), I.card = m + 1 ∧
        ∃ α, curve_arc α ∧ ∀ i ∈ I, (e i).1.1 '' sph_O ⊆ α '' sph_O := by
    intro m; induction m with
    | zero => exact fun _ => Or.inr ⟨{i0}, rfl, (e i0).1.1, (e i0).1.2,
        fun _ m => (Finset.mem_singleton.mp m).symm ▸ Subset.rfl⟩
    | succ m ih =>
      refine fun hm => (ih (Nat.le_of_succ_le hm)).elim Or.inl fun ⟨I, hIc, α, hα, hIα⟩ => ?_
      obtain ⟨j, hj⟩ := hcv (α 1)
      exact (hst hα (e j).1.2 hj).imp_right fun ⟨α', hα', hs⟩ => ⟨insert j I,
        (Finset.card_insert_of_notMem fun m => hn1 hα (hIα j m hj)).trans (congrArg Nat.succ hIc),
        α', hα', fun i m => (Finset.mem_insert.mp m).elim (fun h => h ▸ subset_union_right.trans hs)
          fun h => (hIα i h).trans (subset_union_left.trans hs)⟩
  refine (hnd (Fintype.card S - 1) (Nat.sub_le _ _)).resolve_right fun ⟨I, hIc, α, hα, hIα⟩ => ?_
  obtain ⟨j, hj⟩ := hcv (α 1); exact hn1 hα (hIα j ((Finset.eq_univ_of_card I
    (by have := i0.2; rw [Fintype.card_fin]; omega)).symm ▸ Finset.mem_univ j) hj)

private theorem curve_chart {P : Set (sph_E 2)} (hP : IsCompactEmbeddedHypersurface 2 P) (x : P) :
    ∃ γ : ℝ → P, curve_arc γ ∧ x ∈ γ '' sph_O := by
  obtain ⟨U, f, hUo, hxU, hfs, hfn, hUP⟩ := hP.2.2 x.1 x.2
  have hmm : ∀ {y}, y ∈ U → (f y = 0 ↔ y ∈ P) := fun hy => ⟨fun h =>
    (hUP.symm ▸ ⟨hy, h⟩ : _ ∈ U ∩ P).2, fun h => (hUP ▸ ⟨hy, h⟩ : _ ∈ {z ∈ U | f z = 0}).2⟩
  let E0 : (ℝ × ℝ) ≃L[ℝ] sph_E 2 := LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p => WithLp.toLp 2 ![p.1, p.2], invFun := fun y => (y.ofLp 0, y.ofLp 1)
      map_add' := fun _ _ => by ext i; fin_cases i <;> simp
      map_smul' := fun _ _ => by ext i; fin_cases i <;> simp
      left_inv := fun _ => rfl, right_inv := fun _ => by ext i; fin_cases i <;> simp }
  obtain ⟨Φ, hcn⟩ : ∃ Φ : (ℝ × ℝ) ≃L[ℝ] _, fderiv ℝ f x.1 (Φ (0, 1)) ≠ 0 :=
    (em (fderiv ℝ f x.1 (E0 (0, 1)) ≠ 0)).elim (fun h => ⟨E0, h⟩) fun h =>
      ⟨(ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).trans E0, fun h0 => hfn <|
        ContinuousLinearMap.ext fun v => by
          have hv : v = v.ofLp 0 • E0 (1, 0) + v.ofLp 1 • E0 (0, 1) := by
            ext i; fin_cases i <;> simp [show E0 (1, 0) = WithLp.toLp 2 ![1, 0] from rfl,
              show E0 (0, 1) = WithLp.toLp 2 ![0, 1] from rfl]
          rw [hv, map_add, map_smul, map_smul, show fderiv ℝ f x.1 (E0 (1, 0)) = 0 from h0,
            not_not.mp h]; simp⟩
  let u := Φ.symm x.1; have hpu : Φ u = x.1 := Φ.apply_symm_apply x.1
  have hfa : ContDiffAt ℝ ∞ f x.1 := hfs.contDiffAt (hUo.mem_nhds hxU)
  have hga : ContDiffAt ℝ ∞ (f ∘ Φ) u :=
    (hpu.symm ▸ hfa : ContDiffAt ℝ ∞ f (Φ u)).comp u Φ.contDiff.contDiffAt
  have hgu : f (Φ u) = 0 := by rw [hpu]; exact (hmm hxU).mpr x.2
  let L : ℝ →L[ℝ] ℝ := fderiv ℝ (f ∘ Φ) u ∘L ContinuousLinearMap.inr ℝ ℝ ℝ
  have hc : L 1 ≠ 0 := by
    have hf' : HasFDerivAt f (fderiv ℝ f x.1) (Φ u) :=
      hpu.symm ▸ (hfa.differentiableAt (by simp)).hasFDerivAt
    simpa [L, (hf'.comp u Φ.hasFDerivAt).fderiv] using hcn
  have hL : ∀ s, L s = s * L 1 := fun s => by simpa using L.map_smul s 1
  have hinv : L.IsInvertible := ⟨LinearEquiv.toContinuousLinearEquiv
    { toFun := L, invFun := fun s => s * (L 1)⁻¹, map_add' := map_add L, map_smul' := map_smul L
      left_inv := fun _ => by dsimp only; rw [hL, mul_inv_cancel_right₀ hc]
      right_inv := fun _ => by dsimp only; rw [hL, inv_mul_cancel_right₀ hc] }, rfl⟩
  let ψ := hga.implicitFunction (by simp) hinv
  have hp0 : ψ u.1 = u.2 := hga.implicitFunction_apply_self (by simp) hinv
  have hpa : ContDiffAt ℝ ∞ ψ u.1 := hga.contDiffAt_implicitFunction (by simp) hinv
  obtain ⟨ε, hε, hbx⟩ := Metric.eventually_nhds_iff.mp <| Eventually.and
    (Φ.continuous.continuousAt.preimage_mem_nhds (hUo.mem_nhds (hpu.symm ▸ hxU)))
    ((hga.eventually_apply_eq_iff_implicitFunction (by simp) hinv).mono
      fun v (h : f (Φ v) = f (Φ u) ↔ ψ v.1 = v.2) => by rw [hgu] at h; exact h)
  have hp1 : ContDiffAt ℝ 1 ψ u.1 := hpa.of_le (by simp)
  have hpe : ∀ᶠ s in 𝓝 u.1, |ψ s - u.2| < ε := by
    simpa [Real.dist_eq, hp0] using tendsto_nhds.mp hpa.continuousAt.tendsto ε hε
  obtain ⟨δ, hδ, hda⟩ := Metric.eventually_nhds_iff.mp <|
    ((hp1.eventually (by simp)).mono fun _ h => h.continuousAt).and hpe
  let r := min ε δ / 2; have hr : 0 < r := half_pos (lt_min hε hδ)
  have hm : r < min ε δ := half_lt_self (lt_min hε hδ)
  let σ : ℝ → ℝ := fun t => u.1 + r * (2 * sph_cl t - 1)
  have sr : ∀ t, |σ t - u.1| ≤ r := fun t => by
    obtain ⟨a, b⟩ := sph_cm t
    simpa [σ, abs_mul, abs_of_pos hr] using
      mul_le_of_le_one_right hr.le (abs_le.mpr ⟨by linarith, by linarith⟩)
  have sd : ∀ t, dist (σ t) u.1 < δ := fun t => by
    rw [Real.dist_eq]; exact (sr t).trans_lt (hm.trans_le (min_le_right ε δ))
  have de : ∀ {a b}, |a - u.1| ≤ r → |b - u.2| < ε → dist (a, b) u < ε := fun h1 h2 => by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    exact max_lt (h1.trans_lt (hm.trans_le (min_le_left ε δ))) h2
  have mP : ∀ t, Φ (σ t, ψ (σ t)) ∈ P := fun t =>
    let h := hbx (de (sr t) (hda (sd t)).2); (hmm h.1).mp (h.2.mpr rfl)
  have on' : ∀ {t}, t ∈ sph_I → σ t = u.1 + r * (2 * t - 1) := fun h => by
    simp [σ, sph_cl, min_eq_right h.2, max_eq_right h.1]
  have sc : Continuous σ :=
    continuous_const.add (continuous_const.mul ((sph_cc.const_mul 2).sub continuous_const))
  let γ : ℝ → P := fun t => ⟨Φ (σ t, ψ (σ t)), mP t⟩
  refine ⟨γ, ⟨(Continuous.subtype_mk (Φ.continuous.comp
    (sc.prodMk (continuous_iff_continuousAt.mpr fun t => (hda (sd t)).1.comp sc.continuousAt)))
    _).continuousOn, fun _ s _ t e => by
      have q := congrArg Prod.fst (Φ.injective (congrArg Subtype.val e))
      rw [on' s, on' t] at q; linarith [mul_left_cancel₀ hr.ne' (add_left_cancel q)], ?_⟩, 1 / 2,
    by norm_num, Subtype.ext (by
      dsimp only [γ]; rw [on' (by norm_num), show u.1 + r * (2 * (1 / 2) - 1) = u.1 by ring,
        hp0, hpu])⟩
  suffices h : γ '' sph_O = Subtype.val ⁻¹'
      (Φ.symm ⁻¹' (Ioo (u.1 - r) (u.1 + r) ×ˢ Ioo (u.2 - ε) (u.2 + ε))) by
    rw [h]
    exact ((isOpen_Ioo.prod isOpen_Ioo).preimage Φ.symm.continuous).preimage continuous_subtype_val
  ext y; refine ⟨?_, fun ⟨h1, h2⟩ => ?_⟩
  · rintro ⟨t, ht, rfl⟩; obtain ⟨a, b⟩ := abs_lt.mp (hda (sd t)).2
    dsimp only [γ]; rw [mem_preimage, mem_preimage, Φ.symm_apply_apply]
    exact ⟨by dsimp only; rw [on' ⟨ht.1.le, ht.2.le⟩]; exact
      ⟨by nlinarith only [ht.1, hr], by nlinarith only [ht.2, hr]⟩,
      by dsimp only; linarith, by dsimp only; linarith⟩
  · let v := Φ.symm y.1; have hv : Φ v = y.1 := Φ.apply_symm_apply y.1
    have d := de (a := (Φ.symm y.1).1) (b := (Φ.symm y.1).2)
      (abs_le.mpr ⟨by linarith [h1.1], by linarith [h1.2]⟩)
      (abs_lt.mpr ⟨by linarith [h2.1], by linarith [h2.2]⟩)
    let t := ((v.1 - u.1) / r + 1) / 2
    have ht : t ∈ sph_O := ⟨by
      dsimp only [t, v]
      linarith [(lt_div_iff₀ hr).mpr (by linarith [h1.1] : -1 * r < (Φ.symm y.1).1 - u.1)], by
      dsimp only [t, v]
      linarith [(div_lt_one hr).mpr (by linarith [h1.2] : (Φ.symm y.1).1 - u.1 < r)]⟩
    exact ⟨t, ht, Subtype.ext (by
      change Φ (σ t, ψ (σ t)) = y.1
      rw [on' ⟨ht.1.le, ht.2.le⟩, show 2 * t - 1 = (v.1 - u.1) / r by dsimp only [t]; ring,
        mul_div_cancel₀ _ hr.ne', add_sub_cancel,
        (hbx d).2.mp (by rw [hv]; exact (hmm (hv ▸ (hbx d).1)).mpr y.2), hv])⟩

/-- Classification of connected compact embedded smooth `1`-dimensional hypersurfaces in `ℝ²`:
every such curve is homeomorphic to the standard unit circle `S¹`. -/
theorem connected_compact_hypersurface_dim2_homeo_circle
    {P : Set (EuclideanSpace ℝ (Fin 2))}
    (hP : IsCompactEmbeddedHypersurface 2 P) (hconn : IsConnected P) :
    Nonempty (P ≃ₜ unitSphere 1) :=
  @curve_circ P _ _ (isCompact_iff_compactSpace.mp hP.2.1)
    (isConnected_iff_connectedSpace.mp hconn) hP.1.to_subtype (curve_chart hP)

/-- Two-dimensional connected obstruction: any two connected compact embedded smooth hypersurfaces
in `ℝ²` are homeomorphic (regardless of Riemannian metric or isoperimetricity). -/
theorem no_connected_nonhomeomorphic_dim2
    {M N : Set (EuclideanSpace ℝ (Fin 2))}
    (hM : IsCompactEmbeddedHypersurface 2 M) (hM_conn : IsConnected M)
    (hN : IsCompactEmbeddedHypersurface 2 N) (hN_conn : IsConnected N) :
    Nonempty (M ≃ₜ N) := by
  obtain ⟨eM⟩ := connected_compact_hypersurface_dim2_homeo_circle hM hM_conn
  obtain ⟨eN⟩ := connected_compact_hypersurface_dim2_homeo_circle hN hN_conn
  exact ⟨eM.trans eN.symm⟩

private abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

private noncomputable abbrev eS {d : ℕ} (i : Fin d) : E d := EuclideanSpace.single i 1

private noncomputable abbrev eD := euclideanDivergence

private noncomputable abbrev sT := Real.smoothTransition

private noncomputable abbrev lI {a b : ℕ} (h : a = b) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finCongr h)

private lemma iC {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ}
    (h : ∀ x, f x = g x) : ∫ x, f x ∂μ = ∫ x, g x ∂μ := integral_congr_ae (ae_of_all _ h)

private abbrev mS := @mem_of_superset

private abbrev eF := @Eventually.of_forall

private lemma nN {r : ℝ} (h : 0 ≤ r) : ‖r‖ = r := Real.norm_of_nonneg h

private structure WellSpec (n : ℕ) where
  p : ℕ
  w : ℝ
  hp : p = 0 ∨ (1 ≤ p ∧ p + 2 ≤ n)
  hw_pos : 0 < w
  hw_le : w ≤ 1

private noncomputable def wellCenter (n : ℕ) (hn : 2 ≤ n) (idx : ℕ) :
    EuclideanSpace ℝ (Fin n) :=
  ((20 : ℝ) * (idx : ℝ)) • EuclideanSpace.single ⟨0, Nat.zero_lt_of_lt hn⟩ (1 : ℝ)

private def wellLastIdx (n : ℕ) (hn : 2 ≤ n) : Fin n :=
  ⟨n - 1, Nat.sub_lt (Nat.zero_lt_of_lt hn) Nat.one_pos⟩

private lemma vL {n p b : ℕ} (_ : p + 2 ≤ n) (h : b < n - 1 - p) : p + 1 + b < n := by omega

private lemma sL {n p k : ℕ} (_ : p + 2 ≤ n) (a : k < n) (b : ¬ k < p + 1) :
    k - (p + 1) < n - 1 - p := by omega

private lemma n1 {n : ℕ} (a : 2 ≤ n) : n - 1 + 1 = n := by omega

private def torProjU {n p : ℕ} (hp : p + 2 ≤ n) (y : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin (p + 1)) :=
  WithLp.toLp 2 fun a : Fin (p + 1) =>
    y.ofLp ⟨a.1, Nat.lt_of_lt_of_le a.2 (Nat.le_of_succ_le hp)⟩

private def torProjV {n p : ℕ} (hp : p + 2 ≤ n) (y : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin (n - 1 - p)) :=
  WithLp.toLp 2 fun b : Fin (n - 1 - p) => y.ofLp ⟨p + 1 + b.1, vL hp b.2⟩

private def torJoin {n p : ℕ} (hp : p + 2 ≤ n)
    (u : EuclideanSpace ℝ (Fin (p + 1))) (v : EuclideanSpace ℝ (Fin (n - 1 - p))) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun k : Fin n =>
    if hk : k.1 < p + 1 then u.ofLp ⟨k.1, hk⟩
    else v.ofLp ⟨k.1 - (p + 1), sL hp k.2 hk⟩

private lemma torProjU_join {n p : ℕ} (hp : p + 2 ≤ n)
    (u : EuclideanSpace ℝ (Fin (p + 1))) (v : EuclideanSpace ℝ (Fin (n - 1 - p))) :
    torProjU hp (torJoin hp u v) = u := by
 ext a; simp only [torProjU, torJoin, dif_pos a.2]

private lemma torProjV_join {n p : ℕ} (hp : p + 2 ≤ n)
    (u : EuclideanSpace ℝ (Fin (p + 1))) (v : EuclideanSpace ℝ (Fin (n - 1 - p))) :
    torProjV hp (torJoin hp u v) = v := by
 ext b; simp only [torProjV, torJoin, dif_neg (show ¬ p + 1 + b.1 < p + 1 by omega),
   Nat.add_sub_cancel_left]

private lemma jP {n p : ℕ} (a : p + 2 ≤ n) (y : E n) :
    torJoin a (torProjU a y) (torProjV a y) = y := by
 ext k; by_cases h : k.1 < p + 1
 · simp only [torJoin, torProjU, dif_pos h]
 · simp only [torJoin, torProjV, dif_neg h, show p + 1 + (k.1 - (p + 1)) = k.1 by omega]

private lemma tI {n p : ℕ} (a : p + 2 ≤ n) (x y : E n) : inner ℝ x y =
    inner ℝ (torProjU a x) (torProjU a y) + inner ℝ (torProjV a x) (torProjV a y) := by
 let e : Fin (p + 1) ⊕ Fin (n - 1 - p) ≃ Fin n := finSumFinEquiv.trans (finCongr (by omega))
 simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
 rw [← e.sum_comp fun k => y.ofLp k * x.ofLp k, Fintype.sum_sum_type]; rfl

private lemma tQ {n p : ℕ} (a : p + 2 ≤ n) (y : E n) :
    ‖y‖ ^ 2 = ‖torProjU a y‖ ^ 2 + ‖torProjV a y‖ ^ 2 := by
 simpa only [real_inner_self_eq_norm_sq] using tI a y y

private lemma jS {n p : ℕ} (a : p + 2 ≤ n) (u : E (p + 1)) (v : E (n - 1 - p)) :
    ‖torJoin a u v‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 := by rw [tQ a, torProjU_join, torProjV_join]

private noncomputable def tU {n p : ℕ} (a : p + 2 ≤ n) : E n →L[ℝ] E (p + 1) :=
  LinearMap.toContinuousLinearMap ⟨⟨torProjU a, fun _ _ => rfl⟩, fun _ _ => rfl⟩

private noncomputable def tV {n p : ℕ} (a : p + 2 ≤ n) : E n →L[ℝ] E (n - 1 - p) :=
  LinearMap.toContinuousLinearMap ⟨⟨torProjV a, fun _ _ => rfl⟩, fun _ _ => rfl⟩

private lemma jL {n p : ℕ} (a : p + 2 ≤ n) :
    (∀ u₁ u₂ v₁ v₂, torJoin a (u₁ + u₂) (v₁ + v₂) = torJoin a u₁ v₁ + torJoin a u₂ v₂) ∧
    ∀ (r : ℝ) u v, torJoin a (r • u) (r • v) = r • torJoin a u v :=
  ⟨fun _ _ _ _ => by ext; dsimp [torJoin]; split_ifs <;> rfl,
   fun _ _ _ => by ext; dsimp [torJoin]; split_ifs <;> rfl⟩

private noncomputable def tJ {n p : ℕ} (a : p + 2 ≤ n) : E (p + 1) × E (n - 1 - p) →L[ℝ] E n :=
  LinearMap.toContinuousLinearMap
    ⟨⟨fun x => torJoin a x.1 x.2, fun _ _ => (jL a).1 _ _ _ _⟩, fun _ _ => (jL a).2 _ _ _⟩

private lemma tM {n p : ℕ} (d : p + 2 ≤ n) :
    MeasurePreserving (tJ d) (volume.prod volume) volume ∧ MeasurableEmbedding (tJ d) := by
 let e : Fin (p + 1) ⊕ Fin (n - 1 - p) ≃ Fin n := finSumFinEquiv.trans (finCongr (by omega))
 refine ⟨(show (tJ d : _ → _) = ((WithLp.toLp 2 ∘ MeasurableEquiv.piCongrLeft (fun _ => ℝ) e) ∘
   (MeasurableEquiv.sumPiEquivProdPi fun _ => ℝ).symm) ∘ Prod.map (WithLp.ofLp (p := 2))
   (WithLp.ofLp (p := 2)) from funext fun ⟨u, v⟩ =>
   PiLp.ext fun k => by
     obtain ⟨s, rfl⟩ := e.surjective k
     change (torJoin d u v).ofLp (e s) = MeasurableEquiv.piCongrLeft (fun _ => ℝ) e (Sum.elim
       u.ofLp v.ofLp) (e s)
     rw [MeasurableEquiv.piCongrLeft_apply_apply]; rcases s with a | b
     · simp [torJoin, e]; omega
     · simp [torJoin, e]; omega) ▸
   (((PiLp.volume_preserving_toLp _).comp (volume_measurePreserving_piCongrLeft _ e)).comp
     (volume_measurePreserving_sumPiEquivProdPi_symm _)).comp ((PiLp.volume_preserving_ofLp _).prod
     (PiLp.volume_preserving_ofLp _)),
   (Homeomorph.mk ⟨tJ d, fun y => (tU d y, tV d y), fun _ => Prod.ext (torProjU_join d _ _)
     (torProjV_join d _ _), jP d⟩ (tJ d).continuous ((tU d).continuous.prodMk (tV
     d).continuous)).measurableEmbedding⟩

private def qJ (q : ℕ) (z : ℝ) (v : E q) : E (q + 1) := WithLp.toLp 2 (Fin.cons z v.ofLp)

private def qD {q : ℕ} (z : E (q + 1)) : E q := WithLp.toLp 2 fun j => z.ofLp j.succ

private lemma dC (q : ℕ) : Continuous (qD (q := q)) :=
  (LinearMap.toContinuousLinearMap (𝕜 := ℝ) ⟨⟨qD, fun _ _ => rfl⟩, fun _ _ => rfl⟩).continuous

private lemma dS {q : ℕ} (z : E (q + 1)) : z.ofLp 0 ^ 2 + ‖qD z‖ ^ 2 = ‖z‖ ^ 2 := by
 simp only [EuclideanSpace.norm_eq, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (Finset.sum_nonneg fun _
   _ => sq_nonneg _), qD]
 exact (Fin.sum_univ_succ (z.ofLp · ^ 2)).symm

private noncomputable def sphereAreaConst (d : ℕ) : ℝ :=
  ((d + 1 : ℕ) : ℝ) * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)

private lemma aP (d : ℕ) : 0 < sphereAreaConst d := mul_pos (Nat.cast_pos.mpr d.succ_pos)
  (ENNReal.toReal_pos (measure_ball_pos volume 0 zero_lt_one).ne' measure_ball_lt_top.ne)

private lemma coord_div_norm_mem_Icc {d : ℕ} (z : EuclideanSpace ℝ (Fin (d + 1))) :
    z.ofLp 0 / ‖z‖ ∈ Icc (-1 : ℝ) 1 := by
 rcases eq_or_lt_of_le (norm_nonneg z) with h | h
 · simp [← h]
 · exact abs_le.mp (by rw [abs_div, abs_of_pos h, div_le_one h]; exact PiLp.norm_apply_le z 0)

private lemma rI {a b : ℝ} (h : 0 < √(a ^ 2 + b ^ 2)) : a / √(a ^ 2 + b ^ 2) ∈ Icc (-1 : ℝ) 1 :=
  abs_le.mp <| by rw [abs_div, abs_of_pos h, div_le_one h, ← Real.sqrt_sq_eq_abs]; exact
    Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg b))

private lemma integrableOn_ball_zero_homog (d : ℕ) {r : ℝ} (_hr : 0 < r)
    {g : ℝ → ℝ} (hg : ContinuousOn g (Icc (-1 : ℝ) 1)) :
    IntegrableOn (fun z : EuclideanSpace ℝ (Fin (d + 1)) => g (z.ofLp 0 / ‖z‖))
      (Metric.ball 0 r) volume := by
 obtain ⟨M, f⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
 have b : AEStronglyMeasurable (fun z : E (d + 1) => g (z.ofLp 0 / ‖z‖)) (volume.restrict ({0}ᶜ ∩
   ball 0 r)) := (hg.comp ((PiLp.continuous_apply 2 _ 0).continuousOn.div
   continuous_norm.continuousOn fun _ h => norm_ne_zero_iff.mpr h.1) fun z _ =>
   coord_div_norm_mem_Icc z).aestronglyMeasurable
   (isOpen_compl_singleton.inter isOpen_ball).measurableSet
 rw [← Measure.restrict_restrict (measurableSet_singleton 0).compl, restrict_compl_singleton
   0] at b
 exact (integrableOn_const (hs := measure_ball_lt_top.ne) (C := M)).mono' b (ae_of_all _ fun z =>
   f _ (coord_div_norm_mem_Icc z))

private lemma pM (d : ℕ) : MeasurePreserving (homeomorphUnitSphereProd (E (d + 1)))
    (volume.comap Subtype.val) ((volume : Measure (E (d + 1))).toSphere.prod (.volumeIoiPow d)) :=
  by simpa [finrank_euclideanSpace] using
      (volume : Measure (E (d + 1))).measurePreserving_homeomorphUnitSphereProd

private lemma pI (d : ℕ) {f : E (d + 1) → ℝ} {G : sphere (0 : E (d + 1)) 1 × Ioi (0 : ℝ) → ℝ}
    (h : ∀ x : ({0}ᶜ : Set (E (d + 1))), f x = G (homeomorphUnitSphereProd _ x)) :
    (∫ x, f x) = ∫ p, G p ∂(volume : Measure (E (d + 1))).toSphere.prod (.volumeIoiPow d) := by
 rw [← (pM d).integral_comp (Homeomorph.measurableEmbedding _) G, ← iC h, integral_subtype_comap
   (measurableSet_singleton _).compl f, restrict_compl_singleton]

private lemma bQ (d : ℕ) (g : ℝ → ℝ) :
    ((d + 1 : ℕ) : ℝ) * (∫ w in ball (0 : E (d + 1)) 1, g (w.ofLp 0 / ‖w‖)) =
      ∫ z, g (z.1.ofLp 0) ∂(volume : Measure (E (d + 1))).toSphere := by
 let u : Ioi (0 : ℝ) := ⟨1, mem_Ioi.mpr zero_lt_one⟩; rw [← integral_indicator measurableSet_ball,
   pI d (G := fun p => g (p.1.1.ofLp 0) * (Iio u).indicator 1 p.2) fun x => by
     by_cases h : ‖x.1‖ < 1 <;> simp [u, h, homeomorphUnitSphereProd_apply_fst_coe, inv_mul_eq_div,
       ← Subtype.coe_lt_coe, homeomorphUnitSphereProd_apply_snd_coe],
   integral_prod_mul (fun z : sphere (0 : E (d + 1)) 1 => g (z.1.ofLp 0)) ((Iio u).indicator 1),
   integral_indicator measurableSet_Iio, Pi.one_def, setIntegral_const, measureReal_def,
   Measure.volumeIoiPow_apply_Iio, one_pow, ENNReal.toReal_ofReal (by positivity), smul_eq_mul,
   mul_one, mul_left_comm, Nat.cast_add, Nat.cast_one, mul_one_div_cancel d.cast_add_one_pos.ne',
   mul_one]

private lemma aO (d : ℕ) (a b : ℝ) : MeasurableSet {z : E d | a < ‖z‖ ∧ ‖z‖ < b} :=
  (isOpen_Ioo.preimage continuous_norm).measurableSet

private lemma aL (d : ℕ) {a b : ℝ} (k : 0 < a)
    {H : ℝ × ℝ → ℝ} (q : ContinuousOn H (Icc a b ×ˢ Icc (-1 : ℝ) 1)) :
    let A := {z : E (d + 1) | a < ‖z‖ ∧ ‖z‖ < b}
    Integrable (A.indicator fun z => H (‖z‖, z.ofLp 0 / ‖z‖) / ‖z‖ ^ d) ∧
    (∫ z in A, H (‖z‖, z.ofLp 0 / ‖z‖) / ‖z‖ ^ d) = ∫ r in Ioo a b,
      ((d + 1 : ℕ) : ℝ) * ∫ w in ball (0 : E (d + 1)) 1, H (r, w.ofLp 0 / ‖w‖) := by
 intro A; let f := A.indicator fun z => H (‖z‖, z.ofLp 0 / ‖z‖) / ‖z‖ ^ d
 let G (p : sphere (0 : E (d + 1)) 1 × Ioi (0 : ℝ)) := (Ioo a b).indicator (fun r => H (r,
   p.1.1.ofLp 0) / r ^ d) p.2.1
 have j (x : ({0}ᶜ : Set (E (d + 1)))) : f x = G (homeomorphUnitSphereProd _ x) := by
   simp [G, f, A, indicator_apply, homeomorphUnitSphereProd_apply_fst_coe,
     homeomorphUnitSphereProd_apply_snd_coe, inv_mul_eq_div]
 have g : Integrable f := ((((q.comp (continuous_norm.continuousOn.prodMk ((PiLp.continuous_apply
   2 _ 0).continuousOn.div continuous_norm.continuousOn fun _ h => (k.trans_le h.1).ne')) fun z h
   => ⟨h, coord_div_norm_mem_Icc z⟩).div (continuous_norm.pow d).continuousOn fun _ h =>
   (pow_pos (k.trans_le h.1)
   d).ne').integrableOn_compact ((isCompact_closedBall 0 b).of_isClosed_subset
   (isClosed_Icc.preimage continuous_norm) fun _ h => mem_closedBall_zero_iff.mpr h.2)).mono_set
   fun _ h => ⟨h.1.le, h.2.le⟩).integrable_indicator (aO _ a b)
 refine ⟨g, ?_⟩
 rw [← integral_indicator (aO _ a b), pI d j, integral_prod_symm G (((pM
   d).integrable_comp_emb (Homeomorph.measurableEmbedding _)).mp
   (((integrableOn_iff_comap_subtypeVal (measurableSet_singleton _).compl).mp
   g.integrableOn).congr (ae_of_all _ j))), Measure.volumeIoiPow,
   integral_withDensity_eq_integral_toReal_smul
     (measurable_subtype_coe.pow_const d).ennreal_ofReal (ae_of_all _ fun _ => by simp)]
 dsimp only [G]; rw [integral_subtype_comap (measurableSet_Ioi (a := (0 : ℝ))) fun r =>
     (ENNReal.ofReal (r ^ d)).toReal • ∫ u : sphere (0 : E (d + 1)) 1, (Ioo
       a b).indicator (fun s => H (s, u.1.ofLp 0) / s ^ d) r ∂volume.toSphere,
   ← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioo]
 refine iC fun r => ?_; by_cases m : r ∈ Ioo a b
 · have p := k.trans m.1; simp only [indicator_of_mem (mem_Ioi.mpr p), indicator_of_mem m,
     ENNReal.toReal_ofReal (pow_nonneg p.le d), integral_div, smul_eq_mul, mul_div_cancel₀
     _ (pow_pos p d).ne']; exact (bQ d fun t => H (r, t)).symm
 · simp [m]

private noncomputable def wellRho {n : ℕ} (hn : 2 ≤ n) (W : WellSpec n) (idx : ℕ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  if h : W.p + 2 ≤ n ∧ 1 ≤ W.p then
    Real.sqrt ((‖torProjU h.1 (x - wellCenter n hn idx)‖ - 3) ^ 2 +
      ‖torProjV h.1 (x - wellCenter n hn idx)‖ ^ 2)
  else
    ‖x - wellCenter n hn idx‖

private noncomputable def wellEta {n : ℕ} (hn : 2 ≤ n) (W : WellSpec n) (idx : ℕ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  if h : W.p + 2 ≤ n ∧ 1 ≤ W.p then
    (‖torProjU h.1 (x - wellCenter n hn idx)‖ - 3) / wellRho hn W idx x
  else
    0

private noncomputable def wellGrad {n : ℕ} (hn : 2 ≤ n) (W : WellSpec n) (idx : ℕ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  if h : W.p + 2 ≤ n ∧ 1 ≤ W.p then
    let y := x - wellCenter n hn idx; let u := torProjU h.1 y
    let v := torProjV h.1 y; let r := wellRho hn W idx x
    torJoin h.1 (((‖u‖ - 3) / (r * ‖u‖)) • u) (r⁻¹ • v)
  else
    (wellRho hn W idx x)⁻¹ • (x - wellCenter n hn idx)

private def wellJac {n : ℕ} (W : WellSpec n) (r η : ℝ) : ℝ :=
  if W.p + 2 ≤ n ∧ 1 ≤ W.p then
    (3 + r * η) ^ W.p * r ^ (n - 1 - W.p)
  else
    r ^ (n - 1)

private noncomputable def wellAngInt {n : ℕ} (W : WellSpec n) (g : ℝ → ℝ) : ℝ :=
  if W.p + 2 ≤ n ∧ 1 ≤ W.p then
    sphereAreaConst W.p * (((n - 1 - W.p + 1 : ℕ) : ℝ) *
      ∫ w in Metric.ball (0 : EuclideanSpace ℝ (Fin (n - 1 - W.p + 1))) 1,
        g (w.ofLp 0 / ‖w‖) ∂volume)
  else
    sphereAreaConst (n - 1) * g 0

private noncomputable def wellOmega {n : ℕ} (W : WellSpec n) : ℝ :=
  if W.p + 2 ≤ n ∧ 1 ≤ W.p then
    sphereAreaConst W.p * sphereAreaConst (n - 1 - W.p)
  else
    sphereAreaConst (n - 1)

private def wellSub {n : ℕ} (hn : 2 ≤ n) (W : WellSpec n) (idx : ℕ) (r : ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {x | wellRho hn W idx x < r}

private def wellSurf {n : ℕ} (hn : 2 ≤ n) (W : WellSpec n) (idx : ℕ) (r : ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {x | wellRho hn W idx x = r}

private def wellAnn {n : ℕ} (hn : 2 ≤ n) (W : WellSpec n) (idx : ℕ) (r₁ r₂ : ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {x | r₁ < wellRho hn W idx x ∧ wellRho hn W idx x < r₂}

private lemma wellRho_continuous {n : ℕ} (hn : 2 ≤ n) (W : WellSpec n) (idx : ℕ) :
    Continuous (wellRho hn W idx) := by
 let s : Continuous fun x : E n => x - wellCenter n hn idx := continuous_id.sub continuous_const
 unfold wellRho; split_ifs with h
 · exact Real.continuous_sqrt.comp ((((((tU h.1).continuous.comp s).norm.sub continuous_const).pow
     2)).add ((((tV h.1).continuous.comp s).norm.pow 2)))
 · exact s.norm

private lemma wellSub_isOpen {n : ℕ} (hn : 2 ≤ n) (W : WellSpec n) (idx : ℕ) (r : ℝ) :
    IsOpen (wellSub hn W idx r) := isOpen_lt (wellRho_continuous hn W idx) continuous_const

private lemma wellAnn_isOpen {n : ℕ} (hn : 2 ≤ n) (W : WellSpec n) (idx : ℕ) (r₁ r₂ : ℝ) :
    IsOpen (wellAnn hn W idx r₁ r₂) := isOpen_Ioo.preimage (wellRho_continuous hn W idx)

private lemma sN {d : ℕ} (z : unitSphere d) : ‖z.1‖ = 1 := mem_sphere_zero_iff_norm.mp z.2

private lemma uP {d : ℕ} {u : E (d + 1)} (h : u ≠ 0) : ‖u‖⁻¹ • u ∈ unitSphere d :=
  mem_sphere_zero_iff_norm.mpr (by simp [norm_smul, norm_ne_zero_iff.mpr h])

private lemma sK {d : ℕ} (h : 1 ≤ d) : ConnectedSpace (unitSphere d) :=
  isConnected_iff_connectedSpace.mp (unitSphere_isConnected h)

private lemma sP (d : ℕ) : CompactSpace (unitSphere d) :=
  isCompact_iff_compactSpace.mp (unitSphere_nonempty_compact d).2

private lemma uN {n p : ℕ} {u : E (p + 1)} {v : E (n - 1 - p)}
    (h : √((‖u‖ - 3) ^ 2 + ‖v‖ ^ 2) < 2) : 1 < ‖u‖ := by
 nlinarith [(Real.sqrt_lt' zero_lt_two).mp h, sq_nonneg (‖u‖ - 1)]

private lemma wellRho_lt_two_norm {n : ℕ} (hn : 2 ≤ n) (W : WellSpec n) (idx : ℕ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : wellRho hn W idx x < 2) :
    ‖x - wellCenter n hn idx‖ < 5 := by
 let y := x - wellCenter n hn idx; unfold wellRho at hx; split_ifs at hx with h
 · nlinarith [(Real.sqrt_lt' zero_lt_two).mp hx, tQ h.1 y, sq_nonneg (‖torProjU h.1 y‖ - 5),
     norm_nonneg y]
 · exact hx.trans (by norm_num)

private lemma wellSub_isBounded {n : ℕ} (hn : 2 ≤ n) (W : WellSpec n) (idx : ℕ)
    {r : ℝ} (hr : r ≤ 2) : Bornology.IsBounded (wellSub hn W idx r) :=
  (isBounded_ball (x := wellCenter n hn idx) (r := 5)).subset fun _ h =>
    mem_ball_iff_norm.mpr (wellRho_lt_two_norm hn W idx (h.trans_le hr))

private lemma wellSub_disjoint {n : ℕ} (hn : 2 ≤ n) (W₁ W₂ : WellSpec n)
    {i j : ℕ} (hij : i ≠ j) {r₁ r₂ : ℝ} (hr₁ : r₁ ≤ 2) (hr₂ : r₂ ≤ 2) :
    Disjoint (wellSub hn W₁ i r₁) (wellSub hn W₂ j r₂) :=
  disjoint_left.mpr fun x h₁ h₂ => by
   have d : (1 : ℝ) ≤ |(i : ℝ) - j| := by
     exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr (mt Int.ofNat_inj.mp hij))
   have c : ‖wellCenter n hn i - wellCenter n hn j‖ = 20 * |(i : ℝ) - j| := by
     simp [wellCenter, ← sub_smul, ← mul_sub, norm_smul]
   have t := norm_sub_le (x - wellCenter n hn j) (x - wellCenter n hn i)
   rw [sub_sub_sub_cancel_left, c] at t
   linarith [wellRho_lt_two_norm hn W₁ i (h₁.trans_le hr₁), wellRho_lt_two_norm hn W₂ j
     (h₂.trans_le hr₂)]

private lemma cL {n : ℕ} (b : 2 ≤ n) (a : ℕ) :
    (wellCenter n b a).ofLp (wellLastIdx n b) = 0 := by
 simp [wellCenter, Fin.ext_iff, wellLastIdx]; omega

private lemma wellRho_last_mono {n : ℕ} (hn : 2 ≤ n) (W : WellSpec n) (idx : ℕ)
    (x : EuclideanSpace ℝ (Fin n)) {t : ℝ} (ht : |x.ofLp (wellLastIdx n hn)| ≤ |t|) :
    wellRho hn W idx x ≤
      wellRho hn W idx (WithLp.toLp 2 (Function.update x.ofLp (wellLastIdx n hn) t)) := by
 let c := wellCenter n hn idx; set j := wellLastIdx n hn
 let x' : E n := WithLp.toLp 2 (Function.update x.ofLp j t)
 have a {d} (f : Fin d → Fin n) : (∑ i, (x.ofLp (f i) - c.ofLp (f i)) ^ 2) ≤ ∑ i, (x'.ofLp (f i) -
   c.ofLp (f i)) ^ 2 :=
   Finset.sum_le_sum fun i _ => by
     by_cases k : f i = j
     · simp only [k, x', c, j, Function.update_self, cL hn idx, sub_zero]; exact sq_le_sq.mpr ht
     · simp only [x', Function.update_of_ne k, le_rfl]
 have sq {d} (z : E d) : ‖z‖ ^ 2 = ∑ i, z.ofLp i ^ 2 := by
   simp [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
 unfold wellRho; split_ifs with h
 · refine Real.sqrt_le_sqrt (add_le_add (le_of_eq (by
     rw [show torProjU h.1 (x' - c) = torProjU h.1 (x - c) from PiLp.ext fun _ =>
       congrArg (· - c.ofLp _) (Function.update_of_ne
         (by simp [Fin.ext_iff, j, wellLastIdx]; omega) _ _)])) (by rw [sq, sq]; exact a _))
 · rw [← Real.sqrt_sq (norm_nonneg (x - c)), ← Real.sqrt_sq (norm_nonneg (x' - c)), sq, sq]
   exact Real.sqrt_le_sqrt (a id)

private lemma wellLast_abs_lt_five {n : ℕ} (hn : 2 ≤ n) (W : WellSpec n) (idx : ℕ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : wellRho hn W idx x < 2) :
    |x.ofLp (wellLastIdx n hn)| < 5 :=
  lt_of_le_of_lt (by simpa [cL hn idx] using
    PiLp.norm_apply_le (x - wellCenter n hn idx) (wellLastIdx n hn))
    (wellRho_lt_two_norm hn W idx hx)

private lemma wellOmega_pos {n : ℕ} (W : WellSpec n) : 0 < wellOmega W := by
 unfold wellOmega; split_ifs; exacts [mul_pos (aP _) (aP _), aP _]

private lemma wellAngInt_const {n : ℕ} (W : WellSpec n) (c : ℝ) :
    wellAngInt W (fun _ => c) = wellOmega W * c := by
 unfold wellAngInt wellOmega; split_ifs
 exacts [by simp only [setIntegral_const, smul_eq_mul, sphereAreaConst]; ring, rfl]

private lemma wellAngInt_mono {n : ℕ} (W : WellSpec n) {g₁ g₂ : ℝ → ℝ}
    (h₁ : ContinuousOn g₁ (Icc (-1 : ℝ) 1)) (h₂ : ContinuousOn g₂ (Icc (-1 : ℝ) 1))
    (hle : ∀ η ∈ Icc (-1 : ℝ) 1, g₁ η ≤ g₂ η) :
    wellAngInt W g₁ ≤ wellAngInt W g₂ := by
 unfold wellAngInt; split_ifs
 · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (setIntegral_mono
     (integrableOn_ball_zero_homog _ zero_lt_one h₁) (integrableOn_ball_zero_homog _ zero_lt_one
       h₂) fun w => hle _ (coord_div_norm_mem_Icc w))
     (Nat.cast_nonneg _)) (aP _).le
 · exact mul_le_mul_of_nonneg_left (hle 0 (by norm_num)) (aP _).le

private lemma wellEta_mem_Icc {n : ℕ} (hn : 2 ≤ n) (W : WellSpec n) (idx : ℕ)
    (x : EuclideanSpace ℝ (Fin n)) : wellEta hn W idx x ∈ Icc (-1 : ℝ) 1 := by
 unfold wellEta; split_ifs with h
 · simp only [wellRho, dif_pos h]
   rcases eq_or_lt_of_le (Real.sqrt_nonneg ((‖torProjU h.1 (x - wellCenter n hn idx)‖ - 3) ^ 2 +
     ‖torProjV h.1 (x - wellCenter n hn idx)‖ ^ 2)) with r | r
   exacts [by simp [← r], rI r]
 · norm_num

private lemma wellJac_pos {n : ℕ} (W : WellSpec n) {r η : ℝ}
    (hr : 0 < r) (hr2 : r ≤ 2) (hη : η ∈ Icc (-1 : ℝ) 1) :
    0 < wellJac W r η := by
 unfold wellJac; split_ifs; exacts [mul_pos (pow_pos (by nlinarith [hη.1]) _) (pow_pos hr _),
   pow_pos hr _]

private lemma jM {n : ℕ} (W : WellSpec n) : ContDiff ℝ ∞ fun p : ℝ × ℝ => wellJac W p.1 p.2 := by
 unfold wellJac; split_ifs
 exacts [((contDiff_const.add (contDiff_fst.mul contDiff_snd)).pow _).mul (contDiff_fst.pow _),
   contDiff_fst.pow _]

private lemma wellJac_bounds {n : ℕ} (W : WellSpec n) {r₁ r₂ : ℝ}
    (hr₁ : 0 < r₁) (hr₂ : r₂ ≤ 2) :
    ∃ j₁ j₂ : ℝ, 0 < j₁ ∧ j₁ ≤ j₂ ∧
      ∀ r ∈ Icc r₁ r₂, ∀ η ∈ Icc (-1 : ℝ) 1, j₁ ≤ wellJac W r η ∧ wellJac W r η ≤ j₂ := by
 by_cases h : r₁ ≤ r₂
 · let S := Icc r₁ r₂ ×ˢ Icc (-1 : ℝ) 1; have f := (jM W).continuous.continuousOn (s := S)
   have K : IsCompact S := isCompact_Icc.prod isCompact_Icc
   have e : S.Nonempty := ⟨(r₁, 0), ⟨le_rfl, h⟩, by norm_num⟩
   obtain ⟨a, d, j⟩ := K.exists_isMinOn e f; obtain ⟨b, g, i⟩ := K.exists_isMaxOn e f
   let l := isMinOn_iff.mp j
   exact ⟨_, _, wellJac_pos W (hr₁.trans_le d.1.1) (d.1.2.trans hr₂) d.2, l b g,
     fun r o η k => ⟨l (r, η) ⟨o, k⟩, isMaxOn_iff.mp i (r, η) ⟨o, k⟩⟩⟩
 · exact ⟨1, 1, zero_lt_one, le_rfl, fun _ r _ _ => absurd (r.1.trans r.2) h⟩

private lemma wellAnn_integral_polar {n : ℕ} (hn : 2 ≤ n) (W : WellSpec n) (idx : ℕ)
    {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr : r₁ ≤ r₂) (hr₂ : r₂ ≤ 2)
    {H : ℝ × ℝ → ℝ} (hH : ContinuousOn H (Icc r₁ r₂ ×ˢ Icc (-1 : ℝ) 1)) :
    ∫ x in wellAnn hn W idx r₁ r₂, H (wellRho hn W idx x, wellEta hn W idx x) /
          wellJac W (wellRho hn W idx x) (wellEta hn W idx x) ∂volume =
      ∫ r in Ioo r₁ r₂, wellAngInt W (fun η => H (r, η)) ∂volume := by
 let c := wellCenter n hn idx; have _ := hr
 have C := measurePreserving_add_right (volume : Measure (E n)) c
 have K := (Homeomorph.addRight c).measurableEmbedding
 rw [← integral_indicator (wellAnn_isOpen hn W idx r₁ r₂).measurableSet]
 by_cases h : W.p + 2 ≤ n ∧ 1 ≤ W.p
 · set q := n - 1 - W.p
   let k (z : ℝ) (v : E q) :=
     let r := √(z ^ 2 + ‖v‖ ^ 2); if r₁ < r ∧ r < r₂ then H (r, z / r) / r ^ q else 0
   let F (p : E (W.p + 1) × E q) := k (‖p.1‖ - 3) p.2 / ‖p.1‖ ^ W.p
   let y (p : E (W.p + 1) × E q) := √((‖p.1‖ - 3) ^ 2 + ‖p.2‖ ^ 2); obtain ⟨P, U⟩ := tM h.1
   rw [← (C.comp P).integral_comp (K.comp U), iC fun ⟨u, v⟩ => (by
     change (wellAnn hn W idx r₁ r₂).indicator _ (torJoin h.1 u v + c) = F (u, v)
     simp only [indicator_apply, wellAnn, mem_ofPred, wellRho, wellEta, wellJac, dif_pos h, if_pos
       h, c, add_sub_cancel_right, torProjU_join, torProjV_join, F, k, q]
     split_ifs with i
     · rw [mul_div_cancel₀ _ (hr₁.trans i.1).ne', add_sub_cancel, div_div, mul_comm (‖u‖ ^ W.p)]
     · exact (zero_div _).symm : _ = F (u, v))]
   have A : Continuous y := Real.continuous_sqrt.comp (((continuous_fst.norm.sub
     continuous_const).pow 2).add (continuous_snd.norm.pow 2))
   have J {p} (u : y p ≤ r₂) : 1 ≤ ‖p.1‖ ∧ p ∈ closedBall 0 5 ×ˢ closedBall 0 2 := by
     have s := (Real.sqrt_le_left zero_le_two).mp (u.trans hr₂)
     have b := abs_le_of_sq_le_sq' (by nlinarith : (‖p.1‖ - 3) ^ 2 ≤ 2 ^ 2) zero_le_two
     exact ⟨by linarith, mem_closedBall_zero_iff.mpr (by linarith),
       mem_closedBall_zero_iff.mpr (by nlinarith [norm_nonneg p.2])⟩
   have V : Integrable F (volume.prod volume) := (show F = {p | r₁ < y p ∧ y p < r₂}.indicator
     (fun p => H (y p, (‖p.1‖ - 3) / y p) / y p ^ q / ‖p.1‖ ^ W.p) from funext fun _ => by
       simp only [F, k, y, indicator_apply, mem_ofPred]
       split_ifs; exacts [rfl, zero_div _]) ▸ ((((((hH.comp
     (A.continuousOn.prodMk ((continuous_fst.norm.sub continuous_const).continuousOn.div
       A.continuousOn fun _ u => (hr₁.trans_le u.1).ne')) fun _ u => ⟨u, rI (hr₁.trans_le
       u.1)⟩).div (A.pow q).continuousOn fun _ u => (pow_pos (hr₁.trans_le u.1) q).ne').div
       (continuous_fst.norm.pow W.p).continuousOn fun _ u => (pow_pos (zero_lt_one.trans_le (J
       u.2).1) W.p).ne').integrableOn_compact
     (((isCompact_closedBall 0 5).prod (isCompact_closedBall 0 2)).of_isClosed_subset
       (isClosed_Icc.preimage A) fun _ u => (J u.2).2)).mono_set
     fun _ u => ⟨u.1.le, u.2.le⟩).integrable_indicator (isOpen_Ioo.preimage A).measurableSet)
   have M (v) : (∫ u, F (u, v)) = sphereAreaConst W.p * ∫ z, k z v := by
     have S : (∫ R in Ioi (0 : ℝ), R ^ W.p * (k (R - 3) v / R ^ W.p)) = ∫ z, k z v := by
       rw [← integral_indicator measurableSet_Ioi, ← integral_sub_right_eq_self (k · v) 3]
       refine iC fun R => ?_; by_cases p : 0 < R
       · simp [mem_Ioi.mpr p, mul_div_cancel₀ _ (pow_pos p W.p).ne']
       · rw [indicator_of_notMem (s := Ioi 0) p, eq_comm]; exact if_neg fun u => by
           nlinarith [(Real.sqrt_lt' zero_lt_two).mp (u.2.trans_le hr₂)]
     simpa [← mul_assoc, sphereAreaConst, S] using
       integral_fun_norm_addHaar (E := E (W.p + 1)) volume fun R => k (R - 3) v / R ^ W.p
   obtain ⟨N, O⟩ := aL q hr₁ hH; let Q : ℝ × E q →L[ℝ] E (q + 1) := LinearMap.toContinuousLinearMap
     ⟨⟨fun p => qJ q p.1 p.2, fun _ _ => PiLp.ext (Fin.cases rfl fun _ => rfl)⟩,
       fun _ _ => PiLp.ext (Fin.cases rfl fun _ => rfl)⟩
   have D : MeasurePreserving Q (volume.prod volume) := (show (Q : _ → _) = (WithLp.toLp 2 ∘
     (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0).symm) ∘ Prod.map id (WithLp.ofLp (p := 2))
     from funext fun _ => PiLp.ext (Fin.cases rfl fun _ => rfl)) ▸
     ((PiLp.volume_preserving_toLp _).comp (volume_preserving_piFinSuccAbove _ 0).symm).comp
       ((MeasurePreserving.id _).prod (PiLp.volume_preserving_ofLp _))
   have G := (Homeomorph.mk ⟨Q, fun z => (z.ofLp 0, qD z), fun _ => rfl,
     fun _ => PiLp.ext (Fin.cases rfl fun _ => rfl)⟩ Q.continuous
     ((PiLp.continuous_apply 2 _ 0).prodMk (dC q))).measurableEmbedding
   have T : (∫ v, ∫ z, k z v) = ∫ w in {w : E (q + 1) | r₁ < ‖w‖ ∧ ‖w‖ < r₂},
       H (‖w‖, w.ofLp 0 / ‖w‖) / ‖w‖ ^ q := by
     rw [← integral_indicator (aO _ r₁ r₂), ← D.integral_comp G]
     refine (iC fun v => iC fun z => ?_).trans
       (integral_prod_symm _ ((D.integrable_comp_emb G).mpr N)).symm
     simp only [Function.comp_apply, k, indicator_apply, mem_ofPred, show ‖Q (z, v)‖ =
       √(z ^ 2 + ‖v‖ ^ 2) by rw [← Real.sqrt_sq (norm_nonneg _), ← dS]; rfl]; rfl
   simp only [integral_prod_symm _ V, iC M, integral_const_mul, T, O, wellAngInt, if_pos h, q]
 · let i := lI (n1 hn)
   rw [← (C.comp i.measurePreserving).integral_comp (K.comp i.toHomeomorph.measurableEmbedding),
     iC fun z => (by simp [c, indicator_apply, wellAnn, wellRho, wellEta, wellJac, dif_neg h,
       if_neg h] : _ = {w : E (n - 1 + 1) | r₁ < ‖w‖ ∧ ‖w‖ < r₂}.indicator (fun w => H (‖w‖, 0) /
         ‖w‖ ^ (n - 1)) z),
     integral_indicator (aO _ r₁ r₂), (aL (n - 1) hr₁ (H := (H ⟨·.1, 0⟩)) (hH.comp
       (continuous_fst.continuousOn.prodMk continuousOn_const) fun _ p => ⟨p.1, by norm_num⟩)).2]
   exact setIntegral_congr_fun measurableSet_Ioo fun _ _ => by
     simp only [wellAngInt, if_neg h, sphereAreaConst, setIntegral_const, smul_eq_mul]; ring

private lemma hasFDerivAt_euclidean_norm {d : ℕ} {z : EuclideanSpace ℝ (Fin d)} (hz : z ≠ 0) :
    HasFDerivAt (fun w : EuclideanSpace ℝ (Fin d) => ‖w‖)
      ((‖z‖⁻¹) • innerSL ℝ z) z := by
 refine (((Real.hasDerivAt_sqrt (sq_pos_of_pos (norm_pos_iff.mpr hz)).ne').comp_hasFDerivAt z
   (hasStrictFDerivAt_norm_sq z).hasFDerivAt).congr_of_eventuallyEq (eF fun w =>
   (Real.sqrt_sq (norm_nonneg w)).symm)).congr_fderiv ?_
 ext; simp only [Real.sqrt_sq (norm_nonneg z), smul_apply, nsmul_eq_mul, Nat.cast_ofNat,
   smul_eq_mul, one_div]; have e := norm_ne_zero_iff.mpr hz; field_simp [e]

private lemma wellRho_hasFDerivAt {n : ℕ} (hn : 2 ≤ n) (W : WellSpec n) (idx : ℕ)
    {x : EuclideanSpace ℝ (Fin n)} (hx0 : 0 < wellRho hn W idx x)
    (hx2 : wellRho hn W idx x < 2) :
    ContDiffAt ℝ ∞ (wellRho hn W idx) x ∧
    ContDiffAt ℝ ∞ (wellEta hn W idx) x ∧
    ContDiffAt ℝ ∞ (wellGrad hn W idx) x ∧
    ‖wellGrad hn W idx x‖ = 1 ∧
    HasFDerivAt (wellRho hn W idx) (innerSL ℝ (wellGrad hn W idx x)) x ∧
    fderiv ℝ (wellEta hn W idx) x (wellGrad hn W idx x) = 0 := by
 let c := wellCenter n hn idx; let R := wellRho hn W idx; let G := wellGrad hn W idx
 have A : HasFDerivAt (· - c) (.id ℝ _) x := (hasFDerivAt_id x).sub_const c
 have o : ContDiff ℝ ∞ fun y : E n => y - c := contDiff_id.sub contDiff_const
 by_cases h : W.p + 2 ≤ n ∧ 1 ≤ W.p
 · let U := tU h.1; let V := tV h.1; set u := U (x - c); set v := V (x - c); set r := R x
   have z : r = √((‖u‖ - 3) ^ 2 + ‖v‖ ^ 2) := dif_pos h
   have q := Real.sqrt_pos.mp (hx0.trans_eq z); have b : r ≠ 0 := hx0.ne'
   have j : ‖u‖ ≠ 0 := by linarith [uN (z.symm.trans_lt hx2)]
   have P : G x = torJoin h.1 (((‖u‖ - 3) / (r * ‖u‖)) • u) (r⁻¹ • v) := dif_pos h
   have H := norm_ne_zero_iff.mp j; have J := U.contDiff.comp o; have F := V.contDiff.comp o
   have e := (contDiffAt_norm ℝ H).comp x J.contDiffAt
   have g : R = fun y => √((‖U (y - c)‖ - 3) ^ 2 + ‖V (y - c)‖ ^ 2) := funext fun _ => dif_pos h
   have k : wellEta hn W idx = fun y => (‖U (y - c)‖ - 3) / R y := funext fun _ => dif_pos h
   have w : ContDiffAt ℝ ∞ R x := g ▸ (Real.contDiffAt_sqrt q.ne').comp x (((e.sub
     contDiffAt_const).pow 2).add ((contDiff_norm_sq ℝ).comp F).contDiffAt)
   have L : ‖G x‖ = 1 := by
     nlinarith [norm_nonneg (G x), show ‖G x‖ ^ 2 = 1 by
       simp only [P, jS, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
       field_simp [b, j]; rw [z, Real.sq_sqrt q.le]]
   have C := (hasFDerivAt_euclidean_norm H).comp x (U.hasFDerivAt.comp x A)
   have N := (hasDerivAt_pow 2 (‖u‖ - 3)).comp_hasFDerivAt x (C.sub_const 3)
   have K : HasFDerivAt R (innerSL ℝ (G x)) x := by
     rw [g]; refine ((Real.hasDerivAt_sqrt q.ne').comp_hasFDerivAt x (N.add
       ((hasStrictFDerivAt_norm_sq v).hasFDerivAt.comp x
         (V.hasFDerivAt.comp x A)))).congr_fderiv ?_
     ext y; simp [P, tI h.1, torProjU_join, torProjV_join, inner_smul_left, smul_eq_mul, ← z,
       show torProjU h.1 y = U y from rfl, show torProjV h.1 y = V y from rfl]; field_simp [b, j]
   have O := ((C.sub_const 3).mul ((hasDerivAt_inv b).comp_hasFDerivAt x
     K)).congr_of_eventuallyEq (eF fun y => (congrFun k y).trans (div_eq_mul_inv _ _))
   refine ⟨w, k ▸ (e.sub contDiffAt_const).div w b, (show wellGrad hn W idx = fun y =>
     tJ h.1 (((‖U (y - c)‖ - 3) / (R y * ‖U (y - c)‖)) • U (y - c), (R y)⁻¹ • V (y - c)) from
     funext fun _ => dif_pos h) ▸ (tJ h.1).contDiff.contDiffAt.comp x ((((e.sub contDiffAt_const
     ).div (w.mul e) (mul_ne_zero b j)).smul J.contDiffAt).prodMk ((w.inv b).smul F.contDiffAt)),
     L, K, ?_⟩
   have M : U (G x) = ((‖u‖ - 3) / (r * ‖u‖)) • u := by
     change torProjU h.1 _ = _; rw [P, torProjU_join]
   rw [O.fderiv]; simp [-map_sub, show wellGrad hn W idx x = G x from rfl, show R x = r from rfl,
     show U (x - c) = u from rfl, M, L, smul_eq_mul]; field_simp [b, j]; ring
 · have g : wellRho hn W idx = (‖· - c‖) := funext fun _ => dif_neg h
   have k : wellEta hn W idx = 0 := funext fun _ => dif_neg h
   have D : wellGrad hn W idx = fun y => ‖y - c‖⁻¹ • (y - c) :=
     funext fun _ => by simp [wellGrad, wellRho, c, dif_neg h]
   have B := norm_ne_zero_iff.mp (hx0.trans_eq (congrFun g x)).ne'
   have e := (contDiffAt_norm ℝ B).comp x o.contDiffAt
   exact ⟨g ▸ e, k ▸ contDiffAt_const, D ▸ (e.inv (norm_ne_zero_iff.mpr B)).smul o.contDiffAt,
     by rw [congrFun D x, norm_smul, norm_inv, norm_norm,
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr B)],
     g ▸ ((hasFDerivAt_euclidean_norm B).comp x A).congr_fderiv (by ext; simp [D]), by simp [k]⟩

private lemma dM {n : ℕ} {f : E n → ℝ} {Y : E n → E n} {x : E n}
    (b : DifferentiableAt ℝ f x) (c : DifferentiableAt ℝ Y x) :
    eD n (fun y => f y • Y y) x = f x * eD n Y x + fderiv ℝ f x (Y x) := by
 change eD n (f • Y) x = _; unfold eD euclideanDivergence
 rw [(b.hasFDerivAt.smul c.hasFDerivAt).fderiv]
 simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, PiLp.add_apply,
   PiLp.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
 exact congrArg _ <| (Finset.sum_congr rfl fun i _ => by
   rw [mul_comm, ← smul_eq_mul, ← map_smul]).trans <| (map_sum (fderiv ℝ f x) _ _).symm.trans <|
   congrArg _ (PiLp.ext fun _ => by rw [WithLp.ofLp_sum]; simp [Pi.single_apply])

private lemma wellRadial_divergence {n : ℕ} (hn : 2 ≤ n) (W : WellSpec n) (idx : ℕ)
    {U : ℝ × ℝ → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hx0 : 0 < wellRho hn W idx x) (hx2 : wellRho hn W idx x < 2)
    (hU : DifferentiableAt ℝ U (wellRho hn W idx x, wellEta hn W idx x)) :
    euclideanDivergence n (fun y =>
      (U (wellRho hn W idx y, wellEta hn W idx y) /
        wellJac W (wellRho hn W idx y) (wellEta hn W idx y)) • wellGrad hn W idx y) x =
      deriv (fun s => U (s, wellEta hn W idx x)) (wellRho hn W idx x) /
        wellJac W (wellRho hn W idx x) (wellEta hn W idx x) := by
 let c := wellCenter n hn idx; let R := wellRho hn W idx; let T := wellEta hn W idx
 let G := wellGrad hn W idx; let J := wellJac W; let M (p : ℝ × ℝ) := p.1 * J p.1 p.2
 have j : HasFDerivAt (· - c) (.id ℝ _) x := (hasFDerivAt_id x).sub_const c
 obtain ⟨_, es, _, gn, rf, eo⟩ := wellRho_hasFDerivAt hn W idx hx0 hx2
 have N := wellJac_pos W hx0 hx2.le (wellEta_mem_Icc hn W idx x); have O := (mul_pos hx0 N).ne'
 have P := (contDiff_fst.mul (jM W)).differentiable (by simp) (R x, T x)
 have H := rf.prodMk (es.differentiableAt (by simp)).hasFDerivAt
 have Q {K : ℝ × ℝ → ℝ} (hK : DifferentiableAt ℝ K (R x, T x)) : fderiv ℝ K (R x, T x) (1, 0) =
   deriv (fun s => K (s, T x)) (R x) := (hK.hasFDerivAt.comp_hasDerivAt (R x) ((hasDerivAt_id (R
   x)).prodMk (hasDerivAt_const (R x) (T x)))).deriv.symm
 have F : HasFDerivAt (fun y => U (R y, T y) / M (R y, T y)) _ x :=
   ((hU.hasFDerivAt.comp x H).mul ((hasDerivAt_inv O).comp_hasFDerivAt x
     (P.hasFDerivAt.comp x H))).congr_of_eventuallyEq (eF fun _ => (div_eq_mul_inv _ _).symm)
 obtain ⟨Y, Yd, V, Yj⟩ : ∃ Y : E n → E n, DifferentiableAt ℝ Y x ∧ (∀ y ∈ wellAnn hn W idx 0 2, Y
   y = R y • G y) ∧ M (R x, T x) * eD n Y x = R x * deriv (fun s => M (s, T x)) (R x) := by
   by_cases h : W.p + 2 ≤ n ∧ 1 ≤ W.p
   · set q := n - 1 - W.p; set z := torProjU h.1 (x - c)
     have C {y} (h2 : R y < 2) : ‖torProjU h.1 (y - c)‖ ≠ 0 :=
       (zero_lt_one.trans (uN (by simpa [R, wellRho, dif_pos h, c] using h2))).ne'
     have r : ‖z‖ ≠ 0 := C hx2; let K (w : E (W.p + 1)) := ‖w‖⁻¹ • w
     have A := (hasDerivAt_inv r).comp_hasFDerivAt z (hasFDerivAt_euclidean_norm
       (norm_ne_zero_iff.mp r))
     let B := (tJ h.1).comp (.inl ℝ _ _); let L := B.comp ((fderiv ℝ K z).comp (tU h.1))
     have I : DifferentiableAt ℝ K z := (A.smul (hasFDerivAt_id z)).differentiableAt
     have S := j.sub ((B.hasFDerivAt.comp x (I.hasFDerivAt.comp x
       ((tU h.1).hasFDerivAt.comp x j))).const_smul (3 : ℝ))
     refine ⟨_, S.differentiableAt, fun y m => ?_, ?_⟩
     · set u := torProjU h.1 (y - c); have X := C m.2; have D := m.1.ne'
       ext k; simp only [Pi.sub_apply, Pi.smul_apply, Function.comp_apply, G, wellGrad, dif_pos
         h, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
       change (y - c).ofLp k - 3 * (torJoin h.1 (‖u‖⁻¹ • u) 0).ofLp k =
         R y * (torJoin h.1 (((‖u‖ - 3) / (R y * ‖u‖)) • u)
           ((R y)⁻¹ • torProjV h.1 (y - c))).ofLp k
       by_cases p : k.1 < W.p + 1
       · simp only [torJoin, dif_pos p, PiLp.smul_apply, smul_eq_mul]
         change u.ofLp ⟨k.1, p⟩ - _ = _; dsimp only [R, u]; field_simp [D, X]
       · have ek : (⟨W.p + 1 + (k.1 - (W.p + 1)), vL h.1 (sL h.1 k.2 p)⟩ : Fin n) = k :=
           Fin.ext (by dsimp only; omega)
         dsimp only [R]; simp only [torJoin, dif_neg p, torProjV, PiLp.smul_apply, PiLp.zero_apply,
           smul_eq_mul, mul_zero, sub_zero, mul_inv_cancel_left₀ D, ek]
     · let e : Fin (W.p + 1) ⊕ Fin q ≃ Fin n := finSumFinEquiv.trans (finCongr (by omega))
       have dT : (∑ k, (L (eS k)).ofLp k) = W.p / ‖z‖ := by
         rw [← e.sum_comp, Fintype.sum_sum_type, add_comm, Finset.sum_eq_zero fun b _ => by
             change (torJoin h.1 _ (0 : E q)).ofLp (e (.inr b)) = 0; simp [torJoin, e]; omega,
           zero_add, show (∑ a, _) = eD _ K z from Finset.sum_congr rfl fun a _ => by
             have Z : tU h.1 (eS (e (.inl a))) = eS a := by
               ext; change (torProjU h.1 _).ofLp _ = _; simp [torProjU, Fin.ext_iff, e]
             change (torJoin h.1 (fderiv ℝ K z (tU h.1 (eS (e (.inl a))))) 0).ofLp _ = _
             rw [Z]; simp [torJoin, e]; omega,
           show eD _ K z = _ from dM A.differentiableAt differentiableAt_id,
           show (fun w : E (W.p + 1) => ‖w‖⁻¹) = (·⁻¹) ∘ norm from rfl, A.fderiv]
         simp [euclideanDivergence, smul_eq_mul]; field_simp [r]; ring
       have g : (fun s => M (s, T x)) = fun s => (3 + s * T x) ^ W.p * s ^ (q + 1) := by
         ext; simp only [M, J, wellJac, if_pos h, q, pow_succ]; ring
       have re : R x * T x = ‖z‖ - 3 := by
         simp [T, wellEta, dif_pos h, z, c, R, mul_div_cancel₀ _ hx0.ne']
       have dJ : HasDerivAt (fun s => (3 + s * T x) ^ W.p * s ^ (q + 1)) _ (R x) :=
         ((hasDerivAt_pow W.p (3 + R x * T x)).comp (R x)
           (((hasDerivAt_id (R x)).mul_const (T x)).const_add 3)).mul
           (hasDerivAt_pow (q + 1) (R x))
       have s : R x ≠ 0 := hx0.ne'
       rw [congrFun g (R x), g, dJ.deriv, show eD n _ x = n - 3 * (W.p / ‖z‖) by
         simpa [euclideanDivergence, S.fderiv, smul_eq_mul, ← Finset.mul_sum, L, eS] using dT]
       change _ = R x * (_ + (3 + R x * T x) ^ W.p * _)
       rw [one_mul, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one,
         show 3 + R x * T x = ‖z‖ by linarith,
         show (n : ℝ) = W.p + q + 1 by exact_mod_cast (show n = W.p + q + 1 by omega),
         show ‖z‖ ^ W.p = ‖z‖ ^ (W.p - 1) * ‖z‖ by rw [← pow_succ, Nat.sub_add_cancel h.2],
         show T x = (‖z‖ - 3) / R x by rw [← re, mul_div_cancel_left₀ _ s], pow_succ (R x) q]
       field_simp [r, s]; ring
   · refine ⟨(· - c), j.differentiableAt,
       fun _ y => by simp [G, wellGrad, dif_neg h, R, c, smul_inv_smul₀ y.1.ne'], ?_⟩
     have g : (fun s => M (s, T x)) = (· ^ n) := by
       ext s; simp [M, J, wellJac, if_neg h, mul_comm s, ← pow_succ, n1 hn]
     have v : eD n (· - c) x = n := by simp [euclideanDivergence, j.fderiv]
     rw [congrFun g (R x), g, (hasDerivAt_pow n (R x)).deriv, v, mul_comm (R x), mul_assoc, ←
       pow_succ, n1 hn]; ring
 have ev : (fun y => (U (R y, T y) / J (R y) (T y)) • G y) =ᶠ[𝓝 x]
     fun y => (U (R y, T y) / M (R y, T y)) • Y y :=
   mS ((wellAnn_isOpen hn W idx 0 2).mem_nhds ⟨hx0, hx2⟩) fun y m => show _ = _ by
     dsimp only; rw [V y m, smul_smul]; congr 1; dsimp only [M, R]; have := m.1.ne'; field_simp
 change eD n _ x = _; unfold eD euclideanDivergence; rw [ev.fderiv_eq]
 change eD n (fun y => (U (R y, T y) / M (R y, T y)) • Y y) x = _
 rw [dM (f := fun y => U (R y, T y) / M (R y, T y)) F.differentiableAt Yd, F.fderiv, V
   x ⟨hx0, hx2⟩, map_smul]
 dsimp only [M, R, T, J, G] at Q P Yj ⊢; rw [mul_assoc] at Yj; have r := hx0.ne'; have p := N.ne'
 simp [gn, eo, smul_eq_mul, Q hU, (Q P).trans (mul_left_cancel₀ r Yj).symm]
 field_simp [r, p]; ring

private lemma xS {n : ℕ} (b : 2 ≤ n) (W : WellSpec n) (a : ℕ) (f : W.p = 0)
    {r : ℝ} (d : 0 < r) :
    let i := lI (n1 b); let c := wellCenter n b a
    (∀ z : unitSphere (n - 1), c + r • i z.1 ∈ wellSurf b W a r) ∧
    (∀ x : wellSurf b W a r, i.symm (r⁻¹ • (x.1 - c)) ∈ unitSphere (n - 1)) ∧
    (∀ z : unitSphere (n - 1), i.symm (r⁻¹ • (c + r • i z.1 - c)) = z.1) ∧
    (∀ x : wellSurf b W a r, c + r • i (i.symm (r⁻¹ • (x.1 - c))) = x.1) := by
 intro i c; have h : ¬ (W.p + 2 ≤ n ∧ 1 ≤ W.p) := by omega
 exact ⟨fun z => by
     change wellRho b W a _ = r; simp [wellRho, dif_neg h, c, norm_smul, abs_of_pos d, sN z],
   fun x => mem_sphere_zero_iff_norm.mpr (by
     have e : wellRho b W a x.1 = r := x.2; rw [wellRho, dif_neg h] at e
     rw [i.symm.norm_map, norm_smul, nN (by positivity), e, inv_mul_cancel₀
       d.ne']),
   fun _ => by simp [inv_smul_smul₀ d.ne'], fun _ => by simp [smul_inv_smul₀ d.ne']⟩

private noncomputable def wellSphereHomeo {n : ℕ} (hn : 2 ≤ n) (W : WellSpec n) (idx : ℕ)
    (hp0 : W.p = 0) {r : ℝ} (hr : 0 < r) :
    unitSphere (n - 1) ≃ₜ wellSurf hn W idx r :=
  let i := lI (n1 hn); let H := xS hn W idx hp0 hr; let c := wellCenter n hn idx
  ⟨⟨fun ξ => ⟨c + r • i ξ.1, H.1 ξ⟩, fun x => ⟨i.symm (r⁻¹ • (x.1 - c)), H.2.1 x⟩,
    fun ξ => Subtype.ext (H.2.2.1 ξ), fun x => Subtype.ext (H.2.2.2 x)⟩,
   (continuous_const.add ((continuous_const (y := r)).smul
     (i.continuous.comp continuous_subtype_val))).subtype_mk H.1,
   (i.symm.continuous.comp ((continuous_const (y := r⁻¹)).smul
     (continuous_subtype_val.sub continuous_const))).subtype_mk H.2.1⟩

private lemma pQ {d : ℕ} {r : ℝ} (a : 0 < r) (b : r < 2) (z : unitSphere d) :
    0 < 3 + r * z.1.ofLp 0 := by
 nlinarith [(abs_le.mp ((PiLp.norm_apply_le z.1 0).trans_eq (sN z))).1]

private lemma mW {n : ℕ} (b : 2 ≤ n) (W : WellSpec n) (a : ℕ) (h : W.p + 2 ≤ n ∧ 1 ≤ W.p)
    {r : ℝ} (c : 0 < r) (e : r < 2) (p : unitSphere W.p × unitSphere (n - 1 - W.p)) :
    wellCenter n b a + torJoin h.1 ((3 + r * p.2.1.ofLp 0) • p.1.1) (r • qD p.2.1) ∈
      wellSurf b W a r := by
 have d := (dS p.2.1).trans (by rw [sN p.2, one_pow])
 simp [wellSurf, wellRho, dif_pos h, torProjU_join, torProjV_join, norm_smul, abs_of_pos (pQ c e
   p.2), abs_of_pos c, sN p.1,
   show (r * p.2.1.ofLp 0) ^ 2 + (r * ‖qD p.2.1‖) ^ 2 = r ^ 2 by nlinarith, Real.sqrt_sq c.le]

private lemma xT {n : ℕ} (z : 2 ≤ n) (W : WellSpec n) (q : ℕ) (h : W.p + 2 ≤ n ∧ 1 ≤ W.p)
    {r : ℝ} (A : 0 < r) (C : r < 2) :
    let F : unitSphere W.p × unitSphere (n - 1 - W.p) → wellSurf z W q r := fun p =>
      ⟨wellCenter n z q + torJoin h.1 ((3 + r * p.2.1.ofLp 0) • p.1.1) (r • qD p.2.1),
        mW z W q h A C p⟩
    Function.Bijective F ∧ Continuous F := by
 intro F
 have k : Continuous fun p : unitSphere W.p × unitSphere (n - 1 - W.p) => p.2.1 :=
   continuous_subtype_val.comp continuous_snd
 refine ⟨⟨?_, ?_⟩, (continuous_const.add ((tJ h.1).continuous.comp (((continuous_const.add
   (continuous_const.mul ((PiLp.continuous_apply 2 _ 0).comp k))).smul
   (continuous_subtype_val.comp continuous_fst)).prodMk ((continuous_const (y := r)).smul ((dC
   _).comp k))))).subtype_mk _⟩
 · rintro ⟨a, c⟩ ⟨b, d⟩ e; have g := add_left_cancel (congrArg Subtype.val e)
   have u := congrArg (torProjU h.1) g; have v := congrArg (torProjV h.1) g
   simp only [torProjU_join, torProjV_join] at u v; have m := congrArg norm u
   simp only [norm_smul, nN (pQ A C _).le, sN, mul_one] at m
   have f := mul_left_cancel₀ A.ne' (by linarith : r * c.1.ofLp 0 = r * d.1.ofLp 0)
   exact Prod.ext (Subtype.ext (smul_right_injective _ (pQ A C d).ne' (f ▸ u))) (Subtype.ext
     (PiLp.ext (Fin.cases f fun j => congrArg (·.ofLp j) (smul_right_injective _ A.ne' v))))
 · rintro ⟨x, hx⟩; let y := x - wellCenter n z q
   set u := torProjU h.1 y; set v := torProjV h.1 y
   have f : √((‖u‖ - 3) ^ 2 + ‖v‖ ^ 2) = r := by simpa [wellSurf, wellRho, dif_pos h] using hx
   have i : 0 < ‖u‖ := zero_lt_one.trans (uN (f.symm ▸ C))
   let w := qJ (n - 1 - W.p) ((‖u‖ - 3) / r) (r⁻¹ • v)
   refine ⟨(⟨_, uP (norm_ne_zero_iff.mp i.ne')⟩, ⟨w, mem_sphere_zero_iff_norm.mpr ?_⟩), Subtype.ext
     ?_⟩
   · have : ‖w‖ ^ 2 = 1 := by
       rw [← dS]; change ((‖u‖ - 3) / r) ^ 2 + ‖r⁻¹ • v‖ ^ 2 = 1
       rw [norm_smul, nN (by positivity)]; field_simp [A.ne']
       rw [← f, Real.sq_sqrt (by positivity)]
     nlinarith [norm_nonneg w]
   · change _ + torJoin h.1 ((3 + r * ((‖u‖ - 3) / r)) • (‖u‖⁻¹ • u)) (r • (r⁻¹ • v)) = x
     simp [mul_div_cancel₀ _ A.ne', smul_inv_smul₀ i.ne', smul_inv_smul₀ A.ne', u, v, jP, y]

private noncomputable def wellTorusHomeo {n : ℕ} (hn : 2 ≤ n) (W : WellSpec n) (idx : ℕ)
    (h : W.p + 2 ≤ n ∧ 1 ≤ W.p) {r : ℝ} (hr : 0 < r) (hr2 : r < 2) :
    unitSphere W.p × unitSphere (n - 1 - W.p) ≃ₜ wellSurf hn W idx r :=
  @Continuous.homeoOfEquivCompactToT2 _ _ _ _ (@instCompactSpaceProd _ _ _ _ (sP W.p) (sP _)) _
    (Equiv.ofBijective _ (xT hn W idx h hr hr2).1) (xT hn W idx h hr hr2).2

private lemma wellSurf_isHypersurface_and_connected {n : ℕ} (hn : 2 ≤ n) (W : WellSpec n)
    (idx : ℕ) {r : ℝ} (hr : 0 < r) (hr2 : r < 2) :
    IsCompactEmbeddedHypersurface n (wellSurf hn W idx r) ∧
    IsConnected (wellSurf hn W idx r) := by
 let R := wellRho hn W idx; let M := wellSurf hn W idx r; have i : IsConnected M := by
   have b {X} [TopologicalSpace X] [ConnectedSpace X] (e : X ≃ₜ M) : IsConnected M := by
     rw [show M = range (Subtype.val ∘ e) by
       rw [range_comp, e.surjective.range_eq, image_univ, Subtype.range_coe]]
     exact isConnected_range (continuous_subtype_val.comp e.continuous)
   by_cases h : W.p + 2 ≤ n ∧ 1 ≤ W.p
   · let _ := sK h.2; let _ := sK (d := n - 1 - W.p) (by omega)
     exact b (wellTorusHomeo hn W idx h hr hr2)
   · let _ := sK (d := n - 1) (by omega)
     exact b (wellSphereHomeo hn W idx (W.hp.resolve_right fun a => h ⟨a.2, a.1⟩) hr)
 refine ⟨⟨i.nonempty, isCompact_of_isClosed_isBounded (isClosed_eq (wellRho_continuous hn W idx)
   continuous_const) ((wellSub_isBounded hn W idx le_rfl).subset fun _ (e : R _ = r) => show R _ <
   2 from e ▸ hr2), fun x (hx : R x = r) => ⟨wellAnn hn W idx (r / 2) 2, (R · - r), wellAnn_isOpen
     hn W idx (r / 2) 2, ⟨(half_lt_self hr).trans_eq hx.symm, hx.trans_lt hr2⟩,
     fun _ y => ((wellRho_hasFDerivAt hn W idx (by linarith [y.1]) y.2).1.sub
       contDiffAt_const).contDiffWithinAt, fun j => ?_,
     by ext; simp [wellSurf, R, sub_eq_zero]⟩⟩, i⟩
 obtain ⟨_, _, _, g, f, _⟩ := wellRho_hasFDerivAt hn W idx (hr.trans_eq hx.symm) (hx.trans_lt hr2)
 simpa [g] using congrArg (· (wellGrad hn W idx x)) ((f.sub_const r).fderiv.symm.trans j)

private lemma wellSub_frontier_and_regularOpen {n : ℕ} (hn : 2 ≤ n) (W : WellSpec n) (idx : ℕ)
    {r : ℝ} (hr : 0 < r) (hr2 : r < 2) :
    IsBoundedComplementRegion n (wellSurf hn W idx r) (wellSub hn W idx r) ∧
    wellSub hn W idx r = interior (closure (wellSub hn W idx r)) := by
 let R := wellRho hn W idx; have j := wellSub_isOpen hn W idx r
 have q {x} (C : R x = r) (o : ℝ) (ho : |o| = 1) {u} (D : 0 < u) :
     ∃ y ∈ ball x u, 0 < o * (R y - r) := by
   let v := wellGrad hn W idx x
   obtain ⟨_, _, _, g, f, _⟩ := wellRho_hasFDerivAt hn W idx (hr.trans_eq C.symm) (C.trans_lt hr2)
   let k (t : ℝ) := x + (t * o) • v; have w : k 0 = x := by simp [k]
   have B : HasDerivAt k (o • v) 0 := by
     simpa [k] using (((hasDerivAt_id (0 : ℝ)).mul_const o).smul_const v).const_add x
   have f' : HasFDerivAt R (innerSL ℝ v) (k 0) := w.symm ▸ f
   have A : HasDerivAt (fun t => o * (R (k t) - r)) 1 0 := (((f'.comp_hasDerivAt 0 B).sub_const
     r).const_mul o).congr_deriv (by simp [v, g, ← sq, ← sq_abs, ho])
   obtain ⟨t, ⟨p, d⟩, b⟩ := Eventually.exists (inter_mem (Ioo_mem_nhdsGT D)
     (((hasDerivAt_iff_tendsto_slope_zero.mp A).mono_left
       (nhdsWithin_mono 0 fun _ => ne_of_gt)).eventually (Ioi_mem_nhds zero_lt_one)))
   simp only [zero_add, w, C, sub_self, mul_zero, sub_zero, smul_eq_mul] at b
   exact ⟨k t, by simpa [k, v, mem_ball_iff_norm, norm_smul, abs_mul, abs_of_pos p, ho, g] using
     d, pos_of_mul_pos_right b (inv_nonneg.mpr p.le)⟩
 have z : closure (wellSub hn W idx r) = {x | R x ≤ r} := Subset.antisymm (closure_minimal
   (fun _ (h : R _ < r) => h.le) (isClosed_le (wellRho_continuous hn W idx) continuous_const))
   fun x (C : R x ≤ r) => C.lt_or_eq.elim (subset_closure ·) fun e =>
     mem_closure_iff.mpr fun _ D => let ⟨y, b, l⟩ := q e (-1) (by norm_num) D
       ⟨y, show R y < r by linarith, by rwa [dist_comm, ← mem_ball]⟩
 refine ⟨⟨j, wellSub_isBounded hn W idx hr2.le, ?_⟩, Subset.antisymm (interior_maximal
   subset_closure j) fun x C => ?_⟩
 · rw [frontier, z, j.interior_eq]; ext
   exact ⟨fun ⟨a, b⟩ => a.antisymm (not_lt.mp b), fun h => ⟨h.le, not_lt.mpr h.ge⟩⟩
 · rw [z] at C; exact (interior_subset (s := {y | R y ≤ r}) C).lt_or_eq.resolve_right fun e =>
     let ⟨_, D, b⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp C)
     let ⟨y, m, g⟩ := q e 1 (by norm_num) D; by linarith [show R y ≤ r from b m]

private lemma xC {d : ℕ} (b : 2 ≤ d) (c : E d) : IsConnected {x : E d | 1 < ‖x - c‖} := by
 let i := lI (n1 b)
 rw [show {x : E d | 1 < ‖x - c‖} = (fun p : E (d - 1 + 1) × ℝ => c + p.2 • i p.1) '' (unitSphere
   (d - 1) ×ˢ Ioi 1) from Set.ext fun x => ⟨fun (hx : 1 < ‖x - c‖) => let p := zero_lt_one.trans hx
     ⟨(‖x - c‖⁻¹ • i.symm (x - c), ‖x - c‖), ⟨i.symm.norm_map (x - c) ▸ uP (by
       rw [ne_eq, LinearIsometryEquiv.map_eq_zero_iff]; exact norm_ne_zero_iff.mp p.ne'), hx⟩,
       by simp [smul_inv_smul₀ p.ne']⟩,
    by rintro ⟨⟨z, t⟩, ⟨hz, ht : 1 < t⟩, rfl⟩
       simpa [norm_smul, sN ⟨z, hz⟩, abs_of_pos (zero_lt_one.trans ht)] using ht⟩]
 exact ((unitSphere_isConnected (d := d - 1) (by omega)).prod isConnected_Ioi).image _
   (continuous_const.add (continuous_snd.smul (i.continuous.comp continuous_fst))).continuousOn

private lemma wellSub_hasUniqueRegion {n : ℕ} (hn : 2 ≤ n) (W : WellSpec n) (idx : ℕ) :
    HasUniqueBoundedComplementRegion n (wellSurf hn W idx 1) (wellSub hn W idx 1) := by
 let c := wellCenter n hn idx; let f := wellRho hn W idx; let U := {x : E n | 1 < f x}
 have o := (wellSub_frontier_and_regularOpen hn W idx zero_lt_one one_lt_two).1
 have A : ¬ Bornology.IsBounded U := fun b => by
   obtain ⟨R, D⟩ := b.subset_ball c; let x := c + max R 5 • eS ⟨0, Nat.zero_lt_of_lt hn⟩
   have : ‖x - c‖ = max R 5 := by
     simp [x, norm_smul, nN (by linarith [le_max_right R 5] : 0 ≤ max R 5)]
   linarith [mem_ball_iff_norm.mp (D (show 1 < f x from by_contra fun h =>
     by linarith [wellRho_lt_two_norm hn W idx (x := x) (by linarith), le_max_right R 5])),
     le_max_left R 5]
 have r : IsConnected (wellSub hn W idx 1) ∧ IsConnected U := by
   by_cases h : W.p + 2 ≤ n ∧ 1 ≤ W.p
   · set q := n - 1 - W.p
     let F (p : E (W.p + 1) × E (q + 1)) := c + tJ h.1 (max (3 + p.2.ofLp 0) 0 • p.1, qD p.2)
     have y : Continuous F := continuous_const.add ((tJ h.1).continuous.comp
       ((((continuous_const.add ((PiLp.continuous_apply 2 _ 0).comp continuous_snd)).max
       continuous_const).smul continuous_fst).prodMk ((dC q).comp continuous_snd)))
     have j := unitSphere_isConnected h.2; obtain ⟨w, C⟩ := j.nonempty
     have im (P : ℝ → Prop) (hP : ∀ z : E (q + 1), P ‖z‖ → P √((max (3 + z.ofLp 0) 0 - 3) ^ 2 + ‖qD
       z‖ ^ 2)) : {x | P (f x)} = F '' (unitSphere W.p ×ˢ {z | P ‖z‖}) := Set.ext fun x =>
       ⟨fun G => by
         set u := torProjU h.1 (x - c); set v := torProjV h.1 (x - c)
         let g := if u = 0 then w else ‖u‖⁻¹ • u; have k : g ∈ unitSphere W.p ∧ ‖u‖ • g = u := by
           dsimp only [g]; split_ifs with e
           exacts [⟨C, by simp [e]⟩, ⟨uP e, smul_inv_smul₀ (by simp [e]) u⟩]
         have B : ‖qJ q (‖u‖ - 3) v‖ = f x := by
           rw [← Real.sqrt_sq (norm_nonneg _), ← dS]; dsimp [f]; rw [wellRho, dif_pos h]; rfl
         refine ⟨(g, qJ q (‖u‖ - 3) v), ⟨k.1, show P ‖qJ q (‖u‖ - 3) v‖ from B.symm ▸ G⟩, ?_⟩
         change c + torJoin h.1 (max (3 + (‖u‖ - 3)) 0 • g) v = x
         rw [add_sub_cancel, max_eq_left (norm_nonneg u), k.2, jP, add_sub_cancel],
        by rintro ⟨⟨g, z⟩, ⟨hg, hz⟩, rfl⟩
           change P (wellRho hn W idx (c + torJoin h.1 _ _))
           simpa [wellRho, dif_pos h, c, torProjU_join, torProjV_join, norm_smul, nN
             (le_max_right _ _), sN ⟨g, hg⟩] using hP z hz⟩
     refine ⟨?_, ?_⟩
     · rw [show wellSub hn W idx 1 = {x | f x < 1} from rfl, im (· < 1) fun z (z1 : ‖z‖ < 1) => by
         rwa [max_eq_left (by linarith [(abs_le.mp (PiLp.norm_apply_le z 0)).1]),
           add_sub_cancel_left, dS, Real.sqrt_sq (norm_nonneg z)]]
       exact (j.prod (by simpa [ball_zero_eq] using
         (convex_ball (0 : E (q + 1)) 1).isConnected ⟨0, by simp⟩)).image F y.continuousOn
     · rw [show U = {x | 1 < f x} from rfl, im (1 < ·) fun z (z1 : 1 < ‖z‖) =>
         (Real.lt_sqrt zero_le_one).mpr (by
           rcases le_or_gt 0 (3 + z.ofLp 0) with p | p
           · rw [max_eq_left p, add_sub_cancel_left, dS]; nlinarith
           · rw [max_eq_right p.le]; nlinarith [sq_nonneg ‖qD z‖])]
       exact (j.prod (by simpa using xC (d := q + 1) (by omega) 0)).image F y.continuousOn
   · exact ⟨by rw [show wellSub hn W idx 1 = ball c 1 by
                 ext; simp [wellSub, wellRho, dif_neg h, c, dist_eq_norm]]
               exact (convex_ball c 1).isConnected ⟨c, by simp⟩,
       by rw [show U = {x | 1 < ‖x - c‖} by ext; simp [U, f, wellRho, dif_neg h, c]]
          exact xC hn c⟩
 exact hasUniqueBoundedComplementRegion_of_connected_compl (wellSurf_isHypersurface_and_connected
   hn W idx zero_lt_one one_lt_two).1.1 o.1 o.2.1 r.1 o.2.2 (isOpen_lt continuous_const
   (wellRho_continuous hn W idx)) A r.2
   (by ext; exact ne_iff_lt_or_gt)
   (disjoint_left.mpr fun _ (a : f _ < 1) (b : 1 < f _) => lt_irrefl _ (b.trans a))

private def eJ {X : Type*} [Dist X] (r : ℝ) : List X → Prop
  | a :: b :: t => dist a b < r ∧ eJ r (b :: t)
  | _ => True

private lemma eG {X : Type*} [Dist X] {r : ℝ} : ∀ {l : List X}, eJ r l →
    ∀ k (h : k + 1 < l.length), dist (l[k]'(Nat.lt_of_succ_lt h)) (l[k + 1]'h) < r
  | [], _, _, h => absurd h (by simp)
  | [_], _, _, h => absurd h (by simp)
  | _ :: _ :: _, ⟨h, _⟩, 0, _ => h
  | _ :: b :: t, ⟨_, ht⟩, k + 1, h => eG (l := b :: t) ht k (Nat.lt_of_succ_lt_succ h)

private lemma eR {X : Type*} [MetricSpace X] [ConnectedSpace X] {r : ℝ} (g : 0 < r)
    (x : X) (ps : List X) : ∃ a t, eJ r (a :: t) ∧ ∀ z ∈ ps, z ∈ a :: t := by
 induction ps with
 | nil => exact ⟨x, [], trivial, by simp⟩
 | cons y ys ih =>
   obtain ⟨a, o, b, c⟩ := ih; let S := {w | ∃ t, eJ r (w :: t) ∧ ∀ z ∈ a :: o, z ∈ w :: t}
   have u : S = univ := IsClopen.eq_univ ⟨isOpen_compl_iff.mp (isOpen_iff.mpr fun z d => ⟨r, g,
     fun w f ⟨t, p, q⟩ =>
       d ⟨w :: t, ⟨by rwa [dist_comm], p⟩, fun _ m => List.mem_cons_of_mem z (q _ m)⟩⟩),
      isOpen_iff.mpr fun z ⟨t, p, q⟩ => ⟨r, g, fun w f => ⟨z :: t, ⟨f, p⟩, fun _ m =>
        List.mem_cons_of_mem w (q _ m)⟩⟩⟩ ⟨a, o, b, fun _ m => m⟩
   obtain ⟨t, p, q⟩ : y ∈ S := u.symm ▸ mem_univ y; exact ⟨y, t, p, fun z d =>
     (List.mem_cons.mp d).elim (fun e => by simp [e]) fun m => q z (c z m)⟩

private lemma wellCore_relative_poincare {n : ℕ} (hn : 2 ≤ n) (W : WellSpec n) (idx : ℕ)
    {r_in : ℝ} (hr0 : 0 < r_in) (hr1 : r_in < 3 / 4) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Ω : Set (EuclideanSpace ℝ (Fin n))) (P₀ : ℝ), MeasurableSet Ω → 0 ≤ P₀ →
      riemannianRelativePerimeter n (conformalMetric n (fun _ => 1)) Ω
          (wellSub hn W idx (3 / 4)) ≤ ENNReal.ofReal P₀ →
      min (volume.real (Ω ∩ wellSub hn W idx r_in))
        (volume.real (wellSub hn W idx r_in \ Ω)) ≤ C * P₀ := by
 let c := wellCenter n hn idx; let S := wellSub hn W idx; by_cases h : W.p + 2 ≤ n ∧ 1 ≤ W.p
 · let r := (3 / 4 - r_in) / 3; have N : 0 < r := div_pos (sub_pos.mpr hr1) (by norm_num)
   obtain ⟨s, K⟩ := (@isCompact_univ _ _ (sP W.p)).elim_finite_subcover (ball · r) (fun _ =>
     isOpen_ball) fun i _ => mem_iUnion.mpr ⟨i, mem_ball_self N⟩
   obtain ⟨o, L⟩ := (unitSphere_nonempty_compact W.p).1
   obtain ⟨a, t, P, H⟩ := @eR _ _ (sK h.2) (1 / 3) (by norm_num) ⟨o, L⟩ s.toList
   let l := a :: t; let z (k) (p : k < l.length) := (l[k]'p).1
   let q (j : Fin l.length) := c + torJoin h.1 ((3 : ℝ) • z j.1 j.2) 0
   have A (y : E n) (w : E (W.p + 1)) : ‖y - (c + torJoin h.1 w 0)‖ ^ 2 =
       ‖torProjU h.1 (y - c) - w‖ ^ 2 + ‖torProjV h.1 (y - c)‖ ^ 2 := by
     rw [sub_add_eq_sub_sub, tQ h.1, show torProjU h.1 _ = _ from (map_sub (tU h.1) _ _).trans
       (congrArg _ (torProjU_join h.1 w 0)), show torProjV h.1 _ = _ from (map_sub (tV h.1) _
       _).trans ((congrArg _ (torProjV_join h.1 w 0)).trans (sub_zero _))]; rfl
   refine ball_chain_relative_poincare (by omega) (Nat.succ_pos _) q (R := 3 / 4) (by norm_num)
     (wellSub_isOpen hn W idx (3 / 4)) (wellSub_isOpen hn W idx r_in).measurableSet
     (fun j x U => ?_) (fun x U => ?_) (fun j f => ?_)
   · let w := (3 : ℝ) • z j.1 j.2; have J : ‖w‖ = 3 := by simp [w, z, norm_smul, sN]
     have := sq_le_sq.mpr ((J ▸ abs_norm_sub_norm_le (torProjU h.1 (x - c)) w).trans
       (le_abs_self _))
     simp only [wellSub, mem_ofPred, wellRho, dif_pos h]
     refine (Real.sqrt_lt' (by norm_num)).mpr ?_
     have : ‖x - q j‖ ^ 2 = _ := A x w; nlinarith [mem_ball_iff_norm.mp U, norm_nonneg (x - q j)]
   · set u := torProjU h.1 (x - c); set v := torProjV h.1 (x - c)
     have sq : (‖u‖ - 3) ^ 2 + ‖v‖ ^ 2 < r_in ^ 2 :=
       (Real.sqrt_lt' hr0).mp (by simpa [S, wellSub, wellRho, dif_pos h, u, v, c] using U)
     have D := abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg ‖v‖] : (‖u‖ - 3) ^ 2 ≤ r_in ^ 2)
       hr0.le
     have F : u ≠ 0 := norm_ne_zero_iff.mp (by linarith [D.1])
     let i : unitSphere W.p := ⟨‖u‖⁻¹ • u, uP F⟩
     obtain ⟨g, M⟩ := mem_iUnion.mp (K (mem_univ i)); obtain ⟨O, G⟩ := mem_iUnion.mp M
     obtain ⟨j, f, rfl⟩ := List.getElem_of_mem (H g (Finset.mem_toList.mpr O))
     let w := (3 : ℝ) • z j f; have Q : ‖u - w‖ ≤ |‖u‖ - 3| + 3 * r := by
       rw [show u - w = (‖u‖ - 3) • i.1 + (3 : ℝ) • (i.1 - z j f) by
         rw [sub_smul, smul_sub, smul_inv_smul₀ (norm_ne_zero_iff.mpr F)]; abel]
       have : ‖i.1 - z j f‖ < r := by simpa [Subtype.dist_eq, dist_eq_norm] using G
       refine (norm_add_le _ _).trans ?_; simp only [norm_smul, Real.norm_eq_abs, sN i, mul_one]
       norm_num; linarith
     refine mem_iUnion.mpr ⟨⟨j, f⟩, mem_ball_iff_norm.mpr ?_⟩
     have : ‖x - q ⟨j, f⟩‖ ^ 2 = ‖u - w‖ ^ 2 + ‖v‖ ^ 2 := A x w
     have : (r_in + 3 * r) ^ 2 = 9 / 16 := by dsimp [r]; ring
     nlinarith [abs_le.mpr D, norm_nonneg (x - q ⟨j, f⟩), norm_nonneg (u - w), sq_abs (‖u‖ - 3)]
   · have mp {a b : E n} (hb : ‖a - b‖ < 1) : (2⁻¹ : ℝ) • (a + b) ∈ ball a (3 / 4) := by
       rw [mem_ball_iff_norm, show (2⁻¹ : ℝ) • (a + b) - a = (2⁻¹ : ℝ) • (b - a) by
         ext; simp; ring, norm_smul, norm_sub_rev]; norm_num; linarith
     have j' := Nat.lt_of_succ_lt f; let B := q ⟨j, j'⟩ - q ⟨j + 1, f⟩
     have s : ‖B‖ ^ 2 = 9 * ‖z j j' - z (j + 1) f‖ ^ 2 := (A _ _).trans (by
       simp [q, torProjU_join, torProjV_join, ← smul_sub, norm_smul]; ring)
     have T : ‖z j j' - z (j + 1) f‖ < 1 / 3 := by
       simpa only [z, Subtype.dist_eq, dist_eq_norm] using eG P j f
     have d : ‖B‖ < 1 := by nlinarith [norm_nonneg B, norm_nonneg (z j j' - z (j + 1) f)]
     exact ⟨_, mp d, add_comm (q ⟨j, j'⟩) (q ⟨j + 1, f⟩) ▸ mp (norm_sub_rev (q _) (q _) ▸ d)⟩
 · exact ball_chain_relative_poincare (by omega) le_rfl (fun _ : Fin 1 => c) (R := 3 / 4)
     (by norm_num) (wellSub_isOpen hn W idx (3 / 4)) (wellSub_isOpen hn W idx r_in).measurableSet
     (fun _ _ U => by simpa [wellSub, wellRho, dif_neg h, c, dist_eq_norm] using U)
     (fun _ U => mem_iUnion.mpr ⟨0, mem_ball_iff_norm.mpr (by
       simpa only [wellSub, mem_ofPred, wellRho, dif_neg h, c] using U.trans hr1)⟩)
     fun _ j => by omega

private lemma kM {n : ℕ} (f : E n → ℝ) {Z : E n → E n} (a : HasCompactSupport Z) :
    HasCompactSupport fun x => f x • Z x :=
  .of_support_subset_isCompact a.isCompact fun _ h => subset_tsupport _ fun e => h (by simp [e])

private lemma d0 {n : ℕ} {Z : E n → E n} {x : E n} (h : Z =ᶠ[nhds x] 0) : eD n Z x = 0 := by
 simp [euclideanDivergence, h.fderiv_eq]

private lemma dI {n : ℕ} {Z : E n → E n} (a : ContDiff ℝ 1 Z) (hs : HasCompactSupport Z) :
    Continuous (eD n Z) ∧ Integrable (eD n Z) := by
 have c : Continuous (eD n Z) := continuous_finsetSum _ fun i _ => (EuclideanSpace.proj
   i).continuous.comp ((a.continuous_fderiv one_ne_zero).clm_apply continuous_const)
 exact ⟨c, c.integrable_of_hasCompactSupport (.of_support_subset_isCompact hs.isCompact fun _ h =>
   by_contra fun m => h (d0 (mS ((isClosed_tsupport Z).isOpen_compl.mem_nhds m) fun _ =>
     image_eq_zero_of_notMem_tsupport)))⟩

private lemma dZ {n : ℕ} {Z : E n → E n} (u : ContDiff ℝ 1 Z) (hs : HasCompactSupport Z) :
    ∫ x, eD n Z x = 0 := by
 cases n with
 | zero => simp [euclideanDivergence]
 | succ d =>
   obtain ⟨R, q⟩ := hs.isCompact.isBounded.subset_ball 0; let B := max R 0 + 1
   have j : 0 < B := by positivity
   have v {x} (_ : B ≤ ‖x‖) : Z x = 0 := by_contra fun h =>
     by linarith [mem_ball_zero_iff.mp (q (subset_tsupport Z h)), le_max_left R 0]
   let L := EuclideanSpace.equiv (Fin (d + 1)) ℝ; let f y := L (Z (L.symm y))
   have g : ContDiff ℝ 1 f := L.contDiff.comp (u.comp L.symm.contDiff)
   have k (i : Fin (d + 1)) (s) (w) (h : |s| = B) : f (i.insertNth s w) i = 0 := by
     dsimp only [f]
     rw [v (by simpa [L, h] using PiLp.norm_apply_le (L.symm (i.insertNth s w)) i), map_zero,
       Pi.zero_apply]
   have b := integral_divergence_of_hasFDerivAt_off_countable (a := fun _ => -B) (b := fun _ => B)
     (fun _ => by linarith) f (fderiv ℝ f) ∅ countable_empty g.continuous.continuousOn
     (fun y _ => (g.differentiable one_ne_zero y).hasFDerivAt) ((continuous_finsetSum _ fun i _ =>
       (continuous_apply i).comp ((g.continuous_fderiv one_ne_zero).clm_apply
         continuous_const)).integrableOn_Icc)
   have r (y) : (∑ i, fderiv ℝ f y (Pi.single i 1) i) = eD (d + 1) Z (L.symm y) :=
     Finset.sum_congr rfl fun _ _ => by
       have p : HasFDerivAt f _ y := L.toContinuousLinearMap.hasFDerivAt.comp y
         ((u.differentiable one_ne_zero _).hasFDerivAt.comp y
           L.symm.toContinuousLinearMap.hasFDerivAt)
       rw [p.fderiv]; rfl
   simp only [k _ B _ (abs_of_pos j), k _ (-B) _ ((abs_neg B).trans (abs_of_pos j)), integral_zero,
     sub_self, Finset.sum_const_zero, r] at b
   rw [← (PiLp.volume_preserving_toLp _).integral_comp L.symm.toHomeomorph.measurableEmbedding, ←
     b, ← integral_indicator measurableSet_Icc]
   refine iC fun y => ?_; by_cases m : y ∈ Icc (fun _ => -B) fun _ => B
   · rw [indicator_of_mem m]; rfl
   · obtain ⟨i, o⟩ : ∃ i, B < |y i| := by
       simpa only [mem_Icc, Pi.le_def, ← forall_and, ← abs_le, not_forall, not_le] using m
     exact (d0 (mS ((isOpen_lt continuous_const continuous_norm).mem_nhds
       (o.trans_le (PiLp.norm_apply_le (L.symm y) i))) fun _ h => v h.le)).trans
       (indicator_of_notMem m _).symm

private lemma s0 {a b s : ℝ} (h : a < b) (hs : s ≤ a) : sT ((s - a) / (b - a)) = 0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))

private lemma s1 {a b s : ℝ} (h : a < b) (hs : b ≤ s) : sT ((s - a) / (b - a)) = 1 :=
  Real.smoothTransition.one_of_one_le ((one_le_div (by linarith)).mpr (by linarith))

private lemma sB (x : ℝ) : 0 ≤ sT x ∧ sT x ≤ 1 :=
  ⟨Real.smoothTransition.nonneg x, Real.smoothTransition.le_one x⟩

private lemma sS (a c : ℝ) : ContDiff ℝ ∞ fun s => sT ((s - a) / c) :=
  Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const c)

private lemma dL {n : ℕ} (U : 2 ≤ n) (W : WellSpec n) (P : ℕ) {r : ℝ} (Q : 0 < r)
    (S : r < 2) {Z : E n → E n} (T : ContDiff ℝ 1 Z) (hs : HasCompactSupport Z) :
    ∃ d : ℝ → ℝ → ℝ, (∀ t ∈ Ioo 0 (r / 2), Continuous (d t) ∧ (∀ s, 0 ≤ d t s) ∧
      ∫ s in Ioo (r - t) r, d t s = 1) ∧ Tendsto (fun t => ∫ x in wellAnn U W P (r - t) r,
        d t (wellRho U W P x) * inner ℝ (wellGrad U W P x) (Z x)) (𝓝[>] 0)
        (𝓝 (∫ x in wellSub U W P r, eD n Z x)) := by
 let R := wellRho U W P; let G := wellGrad U W P; let C := wellRho_continuous U W P
 obtain ⟨N, di⟩ := dI T hs; let B (t s : ℝ) := 1 - sT ((s - (r - t)) / t)
 have q (t) : ContDiff ℝ ∞ (B t) := contDiff_const.sub (sS _ _)
 have k {t s} (e : 0 < t) (h : s ≤ r - t) : B t s = 1 :=
   sub_eq_self.mpr (by simpa using s0 (a := r - t) (b := r) (by linarith) h)
 have p {t s} (e : 0 < t) (h : r ≤ s) : B t s = 0 :=
   sub_eq_zero.mpr (by simpa using (s1 (a := r - t) (b := r) (by linarith) h).symm)
 have j (t s) : 0 ≤ B t s ∧ B t s ≤ 1 := ⟨sub_nonneg.mpr (sB _).2, sub_le_self _ (sB _).1⟩
 have v {t} (e : t ∈ Ioo 0 (r / 2)) : Continuous (-deriv (B t)) ∧ (∀ s, 0 ≤ -deriv (B t) s) ∧ (∫ s
   in Ioo (r - t) r, -deriv (B t) s = 1) ∧ (∫ x, B t (R x) * eD n Z x) =
       ∫ x in wellAnn U W P (r - t) r, -deriv (B t) (R x) * inner ℝ (G x) (Z x) := by
   have H {y} (o : R y < r - t ∨ r < R y) : (fun z => B t (R z)) =ᶠ[𝓝 y] fun _ => B t (R y) :=
     o.elim (fun l => mS ((isOpen_lt C continuous_const).mem_nhds l) fun _ z => (k e.1 (le_of_lt
     z)).trans (k e.1 l.le).symm) fun g => mS ((isOpen_lt continuous_const C).mem_nhds g) fun _ z
     => (p e.1 (le_of_lt z)).trans (p e.1 g.le).symm
   have w : ContDiff ℝ 1 fun y => B t (R y) := contDiff_iff_contDiffAt.mpr fun y => by
     by_cases o : R y < r - t ∨ r < R y
     · exact contDiffAt_const.congr_of_eventuallyEq (H o)
     · exact ((q t).contDiffAt.of_le (by simp)).comp y ((wellRho_hasFDerivAt U W P
         (by linarith [(not_or.mp o).1, e.2]) (by linarith [(not_or.mp o).2])).1.of_le (by simp))
   let A := wellAnn U W P (r - t) r
   have D (y) : eD n (fun z => B t (R z) • Z z) y = B t (R y) * eD n Z y +
       A.indicator (fun z => deriv (B t) (R z) * inner ℝ (G z) (Z z)) y := by
     rw [dM (w.differentiable one_ne_zero y) (T.differentiable one_ne_zero y)]; congr 1
     by_cases O : 0 < R y ∧ R y < 2
     · rw [show (fun z => B t (R z)) = B t ∘ R from rfl,
         (((q t).differentiable (by simp) _).hasDerivAt.comp_hasFDerivAt y (wellRho_hasFDerivAt U
           W P O.1 O.2).2.2.2.2.1).fderiv]
       rw [smul_apply, innerSL_apply_apply, smul_eq_mul]
       by_cases m : y ∈ A; · rw [indicator_of_mem m]
       rw [indicator_of_notMem m]; exact mul_eq_zero_of_left ((not_and_or.mp m).elim
         (fun a => IsLocalMax.deriv_eq_zero <| eF fun s =>
           (j t s).2.trans_eq (k e.1 (not_lt.mp a)).symm)
         fun a => IsLocalMin.deriv_eq_zero <| eF fun s =>
           (p e.1 (not_lt.mp a)).trans_le (j t s).1) _
     · have o : R y < r - t ∨ r < R y := (not_and_or.mp O).imp
         (fun a => (not_lt.mp a).trans_lt (by linarith [e.2])) fun a => S.trans_le (not_lt.mp a)
       simp [(H o).fderiv_eq, show y ∉ A from fun a => o.elim (not_lt.mpr a.1.le) (not_lt.mpr
         a.2.le)]
   have J := kM (fun z => B t (R z)) hs
   have K : Integrable fun y => B t (R y) * eD n Z y := di.bdd_mul
     w.continuous.aestronglyMeasurable (ae_of_all _ fun _ => (nN (j t
     _).1).trans_le (j t _).2)
   have M := (iC D).symm.trans (dZ (w.smul T) J)
   rw [integral_add K (((dI (w.smul T) J).2.sub K).congr (ae_of_all _ fun y =>
     sub_eq_of_eq_add' (D y))), integral_indicator
     (wellAnn_isOpen U W P _ _).measurableSet] at M
   have L := (q t).continuous_deriv (by simp)
   refine ⟨L.neg, fun _ => neg_nonneg.mpr <| Antitone.deriv_nonpos fun _ _ u => sub_le_sub_left
     (Real.smoothTransition.monotone (div_le_div_of_nonneg_right (sub_le_sub_right u _) e.1.le))
     1, ?_, by simp_rw [neg_mul]; rw [integral_neg]; linarith⟩
   rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith [e.1]),
     intervalIntegral.integral_neg, intervalIntegral.integral_eq_sub_of_hasDerivAt
       (fun s _ => ((q t).differentiable (by simp) s).hasDerivAt) (L.intervalIntegrable _ _),
     p e.1 le_rfl, k e.1 le_rfl]; ring
 refine ⟨fun t => -deriv (B t), fun _ h => ⟨(v h).1, (v h).2.1, (v h).2.2.1⟩, ?_⟩
 rw [← integral_indicator (wellSub_isOpen U W P r).measurableSet]
 exact (tendsto_integral_filter_of_dominated_convergence (F := fun t x => B t (R x) * eD n Z x)
   (‖eD n Z ·‖) (eF fun t => (((q t).continuous.comp C).mul
   N).aestronglyMeasurable)
   (eF fun t => ae_of_all _ fun _ => by
     rw [norm_mul, nN (j t _).1]; exact mul_le_of_le_one_left (norm_nonneg _) (j t _).2) di.norm
   (ae_of_all _ fun x => by
     by_cases m : x ∈ wellSub U W P r
     · rw [indicator_of_mem m]; exact tendsto_const_nhds.congr' (mS (Ioo_mem_nhdsGT
         (sub_pos.mpr m)) fun t h => show _ = B t (R x) * _ by
           rw [k h.1 (by linarith [show R x < r from m, h.2]), one_mul])
     · rw [indicator_of_notMem m]; exact tendsto_const_nhds.congr' (mS self_mem_nhdsWithin
         fun t (h : 0 < t) => show 0 = B t (R x) * _ by rw [p h (not_lt.mp m), zero_mul]))).congr'
   (mS (Ioo_mem_nhdsGT (half_pos Q)) fun _ h => (v h).2.2.2)

private lemma wellSub_integral_radial_div {n : ℕ} (hn : 2 ≤ n) (W : WellSpec n) (idx : ℕ)
    {r δ : ℝ} (hδ : 0 < δ) (hr0 : δ < r) (hr2 : r < 2)
    {U : ℝ × ℝ → ℝ} (hU : ContinuousOn U (Icc (r - δ) r ×ˢ Icc (-1 : ℝ) 1))
    {Z : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hZ : ContDiff ℝ 1 Z) (hsupp : HasCompactSupport Z)
    (hZ_eq : ∀ x ∈ wellAnn hn W idx (r - δ) r, Z x = (U (wellRho hn W idx x, wellEta hn W idx x) /
        wellJac W (wellRho hn W idx x) (wellEta hn W idx x)) • wellGrad hn W idx x) :
    ∫ x in wellSub hn W idx r, euclideanDivergence n Z x ∂volume =
      wellAngInt W (fun η => U (r, η)) := by
 obtain ⟨d, M, j⟩ := dL hn W idx (hδ.trans hr0) hr2 hZ hsupp
 refine tendsto_nhds_unique j (Metric.tendsto_nhds.mpr fun y O => ?_)
 let f s := wellAngInt W fun z => U (s, z); have o := wellOmega_pos W; let I := Icc (r - δ) r
 have J := uniformContinuousOn_iff.mp ((isCompact_Icc.prod
   isCompact_Icc).uniformContinuousOn_of_continuous hU)
 have A {u} (m : u ∈ I) : ContinuousOn (fun z => U (u, z)) (Icc (-1) 1) := hU.comp
   (continuousOn_const.prodMk continuousOn_id) fun _ p => ⟨m, p⟩
 have H : ContinuousOn f I := Metric.continuousOn_iff.mpr fun t j v P => by
   let c := v / 2 / wellOmega W; obtain ⟨w, p, h⟩ := J c (div_pos (half_pos P) o)
   refine ⟨w, p, fun s a Q => lt_of_le_of_lt ?_ ((mul_div_cancel₀ _ o.ne').trans_lt
     (half_lt_self P))⟩
   have b {z} (m : z ∈ Icc (-1 : ℝ) 1) :=
     abs_le.mp (h (s, z) ⟨a, m⟩ (t, z) ⟨j, m⟩ (by simpa [Prod.dist_eq, p] using Q)).le
   have G {k} := integrableOn_ball_zero_homog (n - 1 - W.p) zero_lt_one (g := k)
   have g : ContinuousOn (fun z => U (s, z) - U (t, z)) _ := (A a).sub (A j)
   rw [Real.dist_eq, show f s - f t = wellAngInt W fun z => U (s, z) - U (t, z) by
     unfold f wellAngInt; split_ifs; exacts [by rw [integral_sub (G (A a)) (G (A j))]; ring,
       by ring]]
   exact abs_le.mpr
     ⟨by simpa only [wellAngInt_const, mul_neg] using
           wellAngInt_mono W (g₁ := fun _ => -c) continuousOn_const g fun _ m => (b m).1,
      by simpa only [wellAngInt_const] using
           wellAngInt_mono W (g₂ := fun _ => c) g continuousOn_const fun _ m => (b m).2⟩
 obtain ⟨l, L, N⟩ := Metric.continuousOn_iff.mp H r ⟨by linarith, le_rfl⟩ (y / 2) (half_pos O)
 refine mS (Ioo_mem_nhdsGT (lt_min (lt_min hδ (half_pos (hδ.trans hr0))) L)) fun q e => ?_
 have := e.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))
 have := e.2.trans_le (min_le_right _ _)
 obtain ⟨C, D, K⟩ := M q ⟨e.1, e.2.trans_le ((min_le_left _ _).trans (min_le_right _ _))⟩
 have B : Icc (r - q) r ⊆ I := Icc_subset_Icc_left (by linarith)
 have di : IntegrableOn (d q) (Ioo (r - q) r) :=
   C.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
 have F {c : ℝ} : ∫ s in Ioo (r - q) r, d q s * c = c := by rw [integral_mul_const, K, one_mul]
 rw [mem_ofPred_eq, (setIntegral_congr_fun (wellAnn_isOpen hn W idx _ _).measurableSet fun x m =>
     by rw [hZ_eq x ⟨by linarith [m.1], m.2⟩, inner_smul_right, real_inner_self_eq_norm_sq,
          (wellRho_hasFDerivAt hn W idx (by linarith [m.1]) (m.2.trans hr2)).2.2.2.1, one_pow,
          mul_one, mul_div_assoc] : _ = ∫ x in _, (fun p : ℝ × ℝ => d q p.1 * U p)
            (wellRho hn W idx x, wellEta hn W idx x) / _),
   wellAnn_integral_polar hn W idx (H := fun p => d q p.1 * U p) (by linarith) (by linarith [e.1])
     hr2.le ((C.comp continuous_fst).continuousOn.mul (hU.mono (prod_mono B .rfl))),
   setIntegral_congr_fun measurableSet_Ioo fun s _ => (by
     dsimp only [f, wellAngInt]; split_ifs
     exacts [by simp_rw [integral_const_mul]; ring, by ring] : _ = d q s * f s), dist_eq_norm,
   show (∫ s in Ioo (r - q) r, d q s * f s) - f r = ∫ s in Ioo (r - q) r, d q s * (f s - f r) by
     simp_rw [mul_sub]; rw [integral_sub (f := fun s => d q s * f s)
       ((C.continuousOn.mul (H.mono B)).integrableOn_Icc.mono_set Ioo_subset_Icc_self)
       (di.mul_const _), F]]
 refine ((norm_integral_le_of_norm_le (di.mul_const (y / 2)) ((ae_restrict_mem
   measurableSet_Ioo).mono fun s m => ?_)).trans_eq F).trans_lt (half_lt_self O)
 rw [norm_mul, nN (D s), ← dist_eq_norm]; exact mul_le_mul_of_nonneg_left (N _ (B ⟨m.1.le,
   m.2.le⟩) (by rw [Real.dist_eq, abs_of_neg (sub_neg.mpr m.2)]; linarith [m.1])).le (D s)

private lemma wellRadialCutoffField_smooth {n : ℕ} (hn : 2 ≤ n) (W : WellSpec n) (idx : ℕ)
    {a₀ a₁ a₂ b₁ b₂ b₃ : ℝ} (h0 : 0 < a₀) (ha0 : a₀ < a₁) (ha : a₁ < a₂)
    (hab : a₂ < b₁) (hb : b₁ < b₂) (hb3 : b₂ < b₃) (h2 : b₃ < 2)
    {U : ℝ × ℝ → ℝ} (hU : ContDiffOn ℝ ∞ U (Ioo a₀ b₃ ×ˢ Ioo (-2 : ℝ) 2)) :
    let cut : ℝ → ℝ := fun s =>
      Real.smoothTransition ((s - a₁) / (a₂ - a₁)) *
        (1 - Real.smoothTransition ((s - b₁) / (b₂ - b₁)))
    let Z : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun y =>
      if a₀ < wellRho hn W idx y ∧ wellRho hn W idx y < b₃ then
        (cut (wellRho hn W idx y) * U (wellRho hn W idx y, wellEta hn W idx y) /
          wellJac W (wellRho hn W idx y) (wellEta hn W idx y)) • wellGrad hn W idx y
      else 0
    ContDiff ℝ ∞ Z ∧ HasCompactSupport Z ∧ (∀ s, 0 ≤ cut s ∧ cut s ≤ 1) ∧
      (∀ s ∈ Icc a₂ b₁, cut s = 1) ∧
      (∀ s, s ≤ a₁ ∨ b₂ ≤ s → cut s = 0) := by
 intro cut Z; let R := wellRho hn W idx; let _ := hab
 have g (s) (o : s ≤ a₁ ∨ b₂ ≤ s) : cut s = 0 :=
   o.elim (fun h => by simp [cut, s0 ha h]) fun h => by simp [cut, s1 hb h]
 have a {z} (o : R z ≤ a₁ ∨ b₂ ≤ R z) : Z z = 0 := by
   dsimp only [Z]; split_ifs; exacts [by rw [g _ o, zero_mul, zero_div, zero_smul], rfl]
 refine ⟨contDiff_iff_contDiffAt.mpr fun y => ?_, .of_support_subset_isCompact
   (isCompact_closedBall (wellCenter n hn idx) 5) fun y m => mem_closedBall_iff_norm.mpr
   (wellRho_lt_two_norm hn W idx ((by_contra fun h => m (a (.inr (not_lt.mp h))) : R y <
     b₂).trans (hb3.trans h2))).le, fun s => by
     have b := sB ((s - b₁) / (b₂ - b₁))
     exact ⟨mul_nonneg (sB _).1 (by linarith), mul_le_one₀ (sB _).2 (by linarith) (by linarith)⟩,
   fun _ s => by simp [cut, s1 ha s.1, s0 hb s.2], g⟩
 by_cases m : a₀ < R y ∧ R y < b₃
 · obtain ⟨f, k, j, _, _, _⟩ := wellRho_hasFDerivAt hn W idx (h0.trans m.1) (m.2.trans h2)
   have q := wellEta_mem_Icc hn W idx y; have p := f.prodMk k
   exact ((((((sS _ _).mul (contDiff_const.sub (sS _ _))).contDiffAt.comp y f).mul ((hU.contDiffAt
     ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds (show (R y, wellEta hn W idx y) ∈ _ from
       ⟨m, by linarith [q.1], by linarith [q.2]⟩))).comp y p)).div ((jM W).contDiffAt.comp y p)
     (wellJac_pos W (h0.trans m.1) (m.2.trans h2).le q).ne').smul j).congr_of_eventuallyEq
     (mS ((wellAnn_isOpen hn W idx a₀ b₃).mem_nhds m) fun _ z => if_pos z)
 · exact (contDiffAt_const (c := (0 : E n))).congr_of_eventuallyEq <| (not_and_or.mp m).elim
     (fun h => mS ((wellSub_isOpen hn W idx a₁).mem_nhds ((not_lt.mp h).trans_lt ha0)) fun _ z =>
       a (.inl (le_of_lt z))) fun h => mS ((isOpen_lt continuous_const
       (wellRho_continuous hn W idx)).mem_nhds (hb3.trans_le (not_lt.mp h))) fun _ z =>
       a (.inr (le_of_lt z))

private lemma wellSurf_conformal_area_eq {n : ℕ} (hn : 2 ≤ n) (W : WellSpec n) (idx : ℕ)
    {r δ : ℝ} (hδ : 0 < δ) (hr0 : 3 * δ < r) (hr2 : r + 3 * δ < 2)
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : ContDiff ℝ ∞ φ) (hpos : ∀ x, 0 < φ x)
    {a : ℝ × ℝ → ℝ}
    (ha : ContDiffOn ℝ ∞ a (Ioo (r - 3 * δ) (r + 3 * δ) ×ˢ Ioo (-2 : ℝ) 2))
    (ha_pos : ∀ s ∈ Icc (r - 2 * δ) (r + 2 * δ), ∀ η ∈ Icc (-1 : ℝ) 1, 0 < a (s, η))
    (hφ_eq : ∀ x ∈ wellAnn hn W idx (r - 2 * δ) (r + 2 * δ),
      φ x ^ (n - 1) * wellJac W (wellRho hn W idx x) (wellEta hn W idx x) =
        a (wellRho hn W idx x, wellEta hn W idx x)) :
    riemannianHypersurfaceArea n (conformalMetric n φ) (wellSurf hn W idx r) =
      ENNReal.ofReal (wellAngInt W (fun η => a (r, η))) := by
 let R := wellRho hn W idx; let T := wellEta hn W idx; let G := wellGrad hn W idx
 let S := wellSub hn W idx r; let A := wellAnn hn W idx; have g : 0 < r := by linarith
 have h : r < 2 := by linarith
 obtain ⟨o, K⟩ := wellSub_frontier_and_regularOpen hn W idx g h
 rw [← (conformal_deGiorgiPerimeter_le_hypersurfaceArea hn hφ hpos
   (wellSurf_isHypersurface_and_connected hn W idx g h).1 o).2.2.mpr K]
 let k s := sT ((s - (r - 2 * δ)) / (r - δ - (r - 2 * δ))) *
   (1 - sT ((s - (r + δ)) / (r + 2 * δ - (r + δ))))
 let V y := if r - 3 * δ < R y ∧ R y < r + 3 * δ then
   (k (R y) * a (R y, T y) / wellJac W (R y) (T y)) • G y else 0
 obtain ⟨F, u, f, N, O⟩ : ContDiff ℝ ∞ V ∧ HasCompactSupport V ∧
     (∀ s, 0 ≤ k s ∧ k s ≤ 1) ∧ (∀ s ∈ Icc (r - δ) (r + δ), k s = 1) ∧
     (∀ s, s ≤ r - 2 * δ ∨ r + 2 * δ ≤ s → k s = 0) :=
   wellRadialCutoffField_smooth hn W idx (a₀ := r - 3 * δ) (b₃ := r + 3 * δ) (by linarith)
     (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) hr2 ha
 have v : ContDiff ℝ 1 V := F.of_le (by simp)
 have B {x} (p : 0 < R x) (q : R x < 2) : ‖G x‖ = 1 := (wellRho_hasFDerivAt hn W idx p q).2.2.2.1
 have J {y} (m : y ∈ A (r - δ) r) : V y = (a (R y, T y) / wellJac W (R y) (T y)) • G y := by
   dsimp only [V]; rw [if_pos ⟨by linarith [m.1], by linarith [m.2]⟩,
     N _ ⟨m.1.le, by linarith [m.2]⟩, one_mul]
 have H : ∫ x in S, eD n V x = wellAngInt W fun T => a (r, T) := wellSub_integral_radial_div hn W
   idx hδ (by linarith) h (ha.continuousOn.mono (prod_mono (Icc_subset_Ioo (by linarith)
     (by linarith)) (Icc_subset_Ioo (by norm_num) (by norm_num)))) v u fun _ => J
 refine le_antisymm (iSup₂_le fun X Q => ENNReal.ofReal_le_ofReal ?_) (H ▸
   conformal_div_pairing_le_relativePerimeter V hφ hpos F u (subset_univ _) fun y => ?_)
 · let Z y := φ y ^ n • X y
   simp_rw [show ∀ y, √(conformalMetric n φ y).det • X y = Z y from fun y => by
     simp [Z, conformalMetric, show (φ y ^ 2) ^ n = (φ y ^ n) ^ 2 by ring,
       Real.sqrt_sq (pow_nonneg (hpos y).le n)]]
   have w : ContDiff ℝ 1 Z := ((hφ.pow n).smul Q.1).of_le (by simp); have D := kM (φ · ^ n) Q.2.1
   have P (y) : ‖Z y‖ ≤ φ y ^ (n - 1) := by
     have : (φ y * ‖X y‖) ^ 2 ≤ 1 := (le_of_eq (by
       rw [mul_pow, ← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
       simp [conformalMetric, Matrix.smul_mulVec])).trans (Q.2.2.2 y)
     rw [norm_smul, nN (pow_nonneg (hpos y).le n),
       show φ y ^ n = φ y ^ (n - 1) * φ y by rw [← pow_succ, n1 hn], mul_assoc]
     exact mul_le_of_le_one_right (pow_nonneg (hpos y).le _)
       (by nlinarith [hpos y, norm_nonneg (X y)])
   obtain ⟨d, M, L⟩ := dL hn W idx g h (w.sub v) (D.sub u)
   have le : ∫ x in S, eD n (Z - V) x ≤ 0 := le_of_tendsto L <| mS
     (Ioo_mem_nhdsGT (lt_min hδ (half_pos g))) fun t e => setIntegral_nonpos
     (wellAnn_isOpen hn W idx _ _).measurableSet fun x m => mul_nonpos_of_nonneg_of_nonpos
       ((M t ⟨e.1, e.2.trans_le (min_le_right _ _)⟩).2.1 _) <| by
       have _ := e.2.trans_le (min_le_left _ _)
       have z := B (by linarith [m.1]) (by linarith [m.2])
       have j := wellJac_pos W (r := R x) (by linarith [show r - t < R x from m.1])
         (by linarith [show R x < r from m.2]) (wellEta_mem_Icc hn W idx x)
       rw [inner_sub_right, J ⟨by linarith [m.1], m.2⟩, real_inner_smul_right (y := G x)]
       dsimp only [G] at z ⊢; rw [real_inner_self_eq_norm_sq, z, one_pow, mul_one,
         (div_eq_iff j.ne').mpr (hφ_eq x ⟨by linarith [m.1], by linarith [m.2]⟩).symm]
       linarith [(real_inner_le_norm (wellGrad hn W idx x) (Z x)).trans (by simpa [z] using P x)]
   simp_rw [show ∀ x, eD n (Z - V) x = eD n Z x - eD n V x from fun x => by
     simp [euclideanDivergence, fderiv_sub (w.differentiable one_ne_zero x)
       (v.differentiable one_ne_zero x), Finset.sum_sub_distrib]] at le
   linarith [integral_sub (dI w D).2.integrableOn (dI v u).2.integrableOn
     (μ := volume.restrict S), H]
 · dsimp only [V]; split_ifs
   · by_cases m : y ∈ A (r - 2 * δ) (r + 2 * δ)
     · have b := wellEta_mem_Icc hn W idx y; have C := ha_pos _ ⟨m.1.le, m.2.le⟩ _ b
       have j := wellJac_pos W (r := R y) (by linarith [show r - 2 * δ < R y from m.1])
         (by linarith [show R y < r + 2 * δ from m.2]) b
       rw [norm_smul, B (by linarith [m.1]) (by linarith [m.2]), mul_one,
         nN (div_nonneg (mul_nonneg (f _).1 C.le) j.le), div_le_iff₀ j, hφ_eq y m]
       exact mul_le_of_le_one_left C.le (f _).2
     · rw [O _ ((not_and_or.mp m).imp not_lt.mp not_lt.mp), zero_mul, zero_div, zero_smul,
         norm_zero]; exact pow_nonneg (hpos y).le _
   · simpa using pow_nonneg (hpos y).le _

private noncomputable def calChiIn (r : ℝ) : ℝ :=
  Real.smoothTransition ((r - 3 / 4) / (1 / 8))

private noncomputable def calChiOut (r : ℝ) : ℝ :=
  Real.smoothTransition ((r - 5 / 4) / (1 / 12))

private noncomputable def calSigma (t : ℝ) : ℝ :=
  t ^ 3 / Real.sqrt (t ^ 2 + 1)

private lemma calSigma_props :
    ContDiff ℝ ∞ calSigma ∧
    calSigma 0 = 0 ∧
    (∀ t : ℝ, |calSigma t| ≤ t ^ 2) ∧
    (∀ t : ℝ, 0 < t → 0 < calSigma t) ∧
    (∀ t : ℝ, t < 0 → calSigma t < 0) ∧
    (∀ t : ℝ, t ≠ 0 → 0 < |calSigma t|) ∧
    (∀ t : ℝ, |t| ≤ 1 / 2 → 0 < 1 + calSigma t ∧ 1 + calSigma t ≤ 2) ∧
    (∀ t : ℝ, 0 ≤ deriv calSigma t ∧ deriv calSigma t ≤ 3 * t ^ 2) := by
 have p (t:ℝ):0<t^2+1:= by positivity
 have s t:=Real.sqrt_pos.mpr (p t);have a t : |calSigma t| ≤ t^2:= by
  rw [calSigma,abs_div,abs_pow,abs_of_pos (s t),div_le_iff₀ (s t),pow_succ,sq_abs]
  exact mul_le_mul_of_nonneg_left (Real.sqrt_sq_eq_abs t▸Real.sqrt_le_sqrt (by linarith))
   (sq_nonneg t)
 have A t (h:0<t):=div_pos (pow_pos h 3) (s t)
 have B t (h:t<0):=div_neg_of_neg_of_pos (Odd.pow_neg ⟨1,rfl⟩ h) (s t)
 refine ⟨contDiff_iff_contDiffAt.mpr fun t=>(contDiffAt_id.pow 3).div ((Real.contDiffAt_sqrt
  (p t).ne').comp t ((contDiffAt_id.pow 2).add contDiffAt_const))
   (s t).ne',by simp [calSigma],a,A,B,fun t h=>
  abs_pos.mpr ((lt_or_gt_of_ne h).elim (fun u=>(B t u).ne) fun u=>(A t u).ne'),fun t h=>
  by have h1:=abs_le.mp h;have h2:=abs_le.mp (a t)
     exact ⟨by nlinarith only [h1.1,h1.2,h2.1],by nlinarith only [h1.1,h1.2,h2.2]⟩,fun t=>?_⟩
 have d:HasDerivAt calSigma _ t:=(hasDerivAt_pow 3 t).div
  ((Real.hasDerivAt_sqrt (p t).ne').comp t ((hasDerivAt_pow 2 t).add_const 1)) (s t).ne'
 have:=(s t).ne';have:=(p t).ne'
 rw [show deriv calSigma t=t^2*(2*t^2+3)/((t^2+1)*Real.sqrt (t^2+1)) by
  rw [d.deriv];field_simp;rw [Real.sq_sqrt (p t).le];ring]
 have u:1≤Real.sqrt (t^2+1):=Real.one_le_sqrt.mpr (by linarith [sq_nonneg t])
 exact ⟨by positivity,(div_le_iff₀ (mul_pos (p t) (s t))).mpr
  (by nlinarith only [sq_nonneg t,mul_le_mul_of_nonneg_left u (p t).le])⟩

private noncomputable def calLambda (A : ℝ) : ℝ :=
  8 / (7 * A)

private noncomputable def wellA0 {n : ℕ} (W : WellSpec n) : ℝ :=
  W.w / wellOmega W

private noncomputable def wellPsi0 {n : ℕ} (W : WellSpec n) (η : ℝ) : ℝ :=
  (wellA0 W / wellJac W 1 η) ^ ((1 : ℝ) / ((n - 1 : ℕ) : ℝ))

private noncomputable def wellANeck {n : ℕ} (W : WellSpec n) (A r η : ℝ) : ℝ :=
  wellA0 W * (1 + calLambda A * wellPsi0 W η * (r - 1) + 4 * (r - 1) ^ 2)

private noncomputable def wellPhiNeck {n : ℕ} (W : WellSpec n) (A r η : ℝ) : ℝ :=
  (wellANeck W A r η / wellJac W r η) ^ ((1 : ℝ) / ((n - 1 : ℕ) : ℝ))

private noncomputable def wellInvPhi {n : ℕ} (W : WellSpec n) (A B r η : ℝ) : ℝ :=
  (1 - calChiIn r) / B + calChiIn r * (1 - calChiOut r) / wellPhiNeck W A r η +
    calChiOut r / Real.sqrt A

private noncomputable def wellPhiRad {n : ℕ} (W : WellSpec n) (A B r η : ℝ) : ℝ :=
  if r ≤ 3 / 4 then B
  else if 4 / 3 ≤ r then Real.sqrt A
  else (wellInvPhi W A B r η)⁻¹

private noncomputable def wellPhiPt {n : ℕ} (hn : 2 ≤ n) (W : WellSpec n) (idx : ℕ)
    (A B : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  wellPhiRad W A B (wellRho hn W idx x) (wellEta hn W idx x)

private noncomputable def multiWellPhi {n m : ℕ} (hn : 2 ≤ n)
    (wells : Fin m → WellSpec n) (A : ℝ) (B : Fin m → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Real.sqrt A + ∑ i : Fin m, (wellPhiPt hn (wells i) i.1 A (B i) x - Real.sqrt A)

private lemma wellA0_pos {n : ℕ} (W : WellSpec n) : 0 < wellA0 W :=
  div_pos W.hw_pos (wellOmega_pos W)

private lemma rpow_inv_nat_pow {x : ℝ} (hx : 0 ≤ x) {k : ℕ} (hk : 1 ≤ k) :
    (x ^ ((1 : ℝ) / (k : ℝ))) ^ k = x := by
 rw [← Real.rpow_natCast,← Real.rpow_mul hx,one_div_mul_cancel (by positivity),Real.rpow_one]

private lemma c3J {n : ℕ} (W : WellSpec n) : ContDiff ℝ ∞ fun p : ℝ × ℝ => wellJac W p.1 p.2 := by
 unfold wellJac;split_ifs
 · exact ((contDiff_const.add (contDiff_fst.mul contDiff_snd)).pow _).mul (contDiff_fst.pow _)
 · exact contDiff_fst.pow _

private lemma wellJac_continuous {n : ℕ} (W : WellSpec n) :
    Continuous (fun p : ℝ × ℝ => wellJac W p.1 p.2) := by
  exact (c3J W).continuous

private noncomputable def c3T (a d r : ℝ) : ℝ := Real.smoothTransition ((r - a) / d)

private lemma c3P (a d : ℝ) (h : 0 < d) : let f:=c3T a d
  ContDiff ℝ ∞ f ∧ (∀ r,f r∈Icc 0 1) ∧ (∀ r≤a,f r=0) ∧ (∀ r ≥ a+d,f r=1) ∧
   Monotone f := by
 open Real.smoothTransition in exact ⟨Real.smoothTransition.contDiff.comp
  ((contDiff_id.sub contDiff_const).div_const _),
  fun _=>⟨nonneg _,le_one _⟩,
  fun _ _=>zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) h.le),
  fun _ _=>one_of_one_le ((one_le_div h).mpr (by linarith)),
  fun _ _ _=>Real.smoothTransition.monotone (div_le_div_of_nonneg_right (by linarith) h.le)⟩

private lemma c3E {n : ℕ} (W : WellSpec n) (A B r t : ℝ) :
  wellPhiRad W A B r t=(wellInvPhi W A B r t)⁻¹:= by
 have ⟨_,_,C,D,_⟩:=c3P (3/4) (1/8) (by norm_num)
 have ⟨_,_,E,F,_⟩:=c3P (5/4) (1/12) (by norm_num);unfold wellPhiRad wellInvPhi;split_ifs with g
 · rw [show calChiIn r=0 from C r g,show calChiOut r=0 from E r (by linarith)];simp
 · rw [show calChiIn r=1 from D r (by linarith),show calChiOut r=1 from F r (by linarith)];simp
 · rfl

private lemma c3B {n : ℕ} (W : WellSpec n) {A B r t : ℝ} (J : 0 < A) (L : 0 < B)
  (M : 3 / 4 < r → r < 4 / 3 → 0 < wellPhiNeck W A r t) :
  let K:=wellPhiNeck W A r t;let R:=wellPhiRad W A B r t;let s:=Real.sqrt A
  0<wellInvPhi W A B r t∧(∀ {a},0<a->(r<7/8->a≤B) ->
   (3/4<r->r<4/3->a≤K)->(5/4<r->a≤s)->a≤R) ∧
  ∀ {b},(r<7/8->B≤b)->(3/4<r->r<4/3->K≤b) ->
   (5/4<r->s≤b)->R≤b:= by
 have ⟨_,E,zi,G,_⟩:=c3P (3/4) (1/8) (by norm_num);intro K R S;have s:=Real.sqrt_pos.mpr J
 have ⟨_,F,H,oo,_⟩:=c3P (5/4) (1/12) (by norm_num)
 let u:=1-calChiIn r;let v:=calChiIn r*(1-calChiOut r);let w:=calChiOut r
 have N:u+v+w=1:=(le_or_gt r (5/4)).elim
  (fun h=>by have e:calChiOut r=0:=H r h;dsimp [u,v,w];rw [e];ring)
  fun h=>by have e:calChiIn r=1:=G r (by linarith);dsimp [u,v,w];rw [e];ring
 have g {c x y:ℝ}(p:0≤c)(h:c≠0->0<x∧x≤y):c/y≤c/x:=
  if z:c=0 then by simp [z] else div_le_div_of_nonneg_left p (h z).1 (h z).2
 have O (z:u≠0):r<7/8:=lt_of_not_ge fun q=>z (sub_eq_zero.mpr (G r (by linarith)).symm)
 have C (z:v≠0):3/4<r∧r<4/3:=⟨lt_of_not_ge fun q=>z (mul_eq_zero_of_left (zi r q) _),
  lt_of_not_ge fun q=>z (mul_eq_zero_of_right _ (sub_eq_zero.mpr (oo r (by linarith)).symm))⟩
 have P (z:w≠0):5/4<r:=lt_of_not_ge fun q=>z (H r q)
 have d:0≤u:=sub_nonneg.mpr (E r).2;have f:0≤w:=(F r).1
 have e:0≤v:=mul_nonneg (E r).1 (sub_nonneg.mpr (F r).2)
 have D {b}(i:r<7/8->B≤b)(j:3/4<r->r<4/3->K≤b)
   (k:5/4<r->S≤b):0<b∧b⁻¹≤wellInvPhi W A B r t:=
  ⟨if h:r<7/8 then L.trans_le (i h) else if m:5/4<r then s.trans_le (k m)
   else (M (by linarith) (by linarith)).trans_le (j (by linarith) (by linarith)),by
   simpa [wellInvPhi,← add_div,N] using add_le_add (add_le_add (g d fun z=>⟨L,i (O z)⟩)
    (g e fun z=>⟨M (C z).1 (C z).2,j (C z).1 (C z).2⟩)) (g f fun z=>⟨s,k (P z)⟩)⟩
 have q:=D (b:=max (max B K) S) (fun _=>by simp) (fun _ _=>by simp) fun _=>by simp
 have I:=(inv_pos.mpr q.1).trans_le q.2;simp_rw [R,c3E]
 exact ⟨I,fun {a} m i j k=>inv_inv a▸inv_anti₀ I (by
  simpa [wellInvPhi,← add_div,N] using add_le_add (add_le_add (g d fun z=>⟨m,i (O z)⟩)
   (g e fun z=>⟨m,j (C z).1 (C z).2⟩)) (g f fun z=>⟨m,k (P z)⟩)),
  fun i j k=>by have o:=D i j k;simpa using inv_anti₀ (inv_pos.mpr o.1) o.2⟩

private lemma c3A {n : ℕ} (W : WellSpec n) :
  let I:Set ℝ:=Icc (-1) 1;let A:=wellAngInt W
  (∀ {f g},ContinuousOn f I->ContinuousOn g I->A (fun t=>f t+g t)=A f+A g) ∧
  (∀ c g,A (fun t=>c*g t)=c*A g) ∧ ∀ {a b}{H:ℝ × ℝ->ℝ},
   ContinuousOn H (Icc a b×ˢI)->ContinuousOn (fun r=>A fun t=>H (r,t)) (Icc a b) :=
 ⟨fun u v=>by
   unfold wellAngInt;split_ifs
   · rw [integral_add (integrableOn_ball_zero_homog _ one_pos u)
      (integrableOn_ball_zero_homog _ one_pos v)];ring
   · ring,
  fun _ _=>by unfold wellAngInt; split_ifs; (· rw [integral_const_mul]; ring); ring,
  fun h=>by
   have m {d}:=@coord_div_norm_mem_Icc d;unfold wellAngInt;split_ifs
   · have ⟨C,c⟩:=(isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn h
     exact continuousOn_const.mul (continuousOn_const.mul
      (continuousOn_of_dominated (bound:=fun _=>C)
      (fun _ r=>(integrableOn_ball_zero_homog _ one_pos
       (h.comp (Continuous.prodMk_right _).continuousOn fun _ u=>⟨r,u⟩)).aestronglyMeasurable)
      (fun _ r=>.of_forall fun w=>c _ ⟨r,m w⟩) (integrableOn_const (hs:=measure_ball_lt_top.ne))
      (.of_forall fun w=>h.comp (Continuous.prodMk_left _).continuousOn fun _ u=>⟨u,m w⟩)))
   · exact continuousOn_const.mul (h.comp (Continuous.prodMk_left _).continuousOn
      fun _ u=>⟨u,by norm_num⟩)⟩

private lemma c3S {n : ℕ} {S : Set (EuclideanSpace ℝ (Fin n))} {f : _ → ℝ} {C : ℝ}
  (m : MeasurableSet S) (t : volume S < ⊤) (i : IntegrableOn f S volume) (c : ∀ x ∈ S, f x ≤ C) :
  ∫ x in S,f x≤volume.real S*C:= by
 simpa [smul_eq_mul] using setIntegral_mono_on i (integrableOn_const (hs:=t.ne)) m c

private lemma c3L {f : ℝ → ℝ} {a b C : ℝ} (h : a ≤ b) (c : ContinuousOn f (Icc a b))
  (u : ∀ s ∈ Icc a b, f s ≤ C) : ∫ s in a..b,f s≤(b-a)*C:= by
 simpa [smul_eq_mul] using intervalIntegral.integral_mono_on h (c.intervalIntegrable_of_Icc h)
   (intervalIntegrable_const (μ:=volume)) u

private lemma c3D {f : ℝ → ℝ} {a b c : ℝ} (u : a ≤ b) (v : b ≤ c) (h : ContinuousOn f (Icc a c)) :
  ∫ s in a..c,f s=(∫ s in a..b,f s)+∫ s in b..c,f s:=
 (intervalIntegral.integral_add_adjacent_intervals
  ((h.mono (Icc_subset_Icc_right v)).intervalIntegrable_of_Icc u)
  ((h.mono (Icc_subset_Icc_left u)).intervalIntegrable_of_Icc v)).symm

private lemma c3I {f : ℝ → ℝ} {r c C : ℝ} (p : 0 ≤ C) (q : ContinuousOn f (uIcc 1 r))
  (w : ∀ s ∈ uIcc 1 r, |f s - c| ≤ C * |s - 1|) :
  |(∫ s in (1:ℝ)..r,f s)-c*(r-1)| ≤ C*(r-1)^2:= by
 open intervalIntegral in
 rw [show (∫ s in (1:ℝ)..r,f s)-c*(r-1)=∫ s in (1:ℝ)..r,(f s-c) by
  rw [integral_sub q.intervalIntegrable (intervalIntegrable_const (μ:=volume)),
   intervalIntegral.integral_const,smul_eq_mul];ring]
 refine (Real.norm_eq_abs _▸norm_integral_le_of_norm_le_const (C:=C * |r-1|) fun s h=>?_
  ).trans_eq (by rw [mul_assoc,← sq,sq_abs])
 have m:=uIoc_subset_uIcc h;have:=neg_le_abs (r-1);have:=le_abs_self (r-1)
 exact Real.norm_eq_abs _▸(w s m).trans (mul_le_mul_of_nonneg_left (show |s-1| ≤ |r-1| from
  abs_le.mpr ((mem_uIcc.mp m).elim (fun ⟨u,v⟩=>⟨by linarith,by linarith⟩) fun ⟨u,v⟩ =>
   ⟨by linarith,by linarith⟩)) p)

private lemma c3M {n : ℕ} (d : 2 ≤ n) (W : WellSpec n) (i : ℕ) {r} (u : 0 < r) (v : r < 2)
  {f : EuclideanSpace ℝ (Fin n) → ℝ} {T : Set _} (m : MeasurableSet T)
  (h : IntegrableOn f T volume) : let R:=wellRho d W i
  ∫ x in T,f x=(∫ x in T∩wellSub d W i r,f x)+∫ x in T∩{x | r<R x},f x := by
 intro R;rw [← setIntegral_congr_set (measure_mono_null (fun x q=>show R x=r by
  by_contra g;exact q (propext ⟨fun o=>o.elim And.left And.left,fun t =>
   (lt_or_gt_of_ne g).elim (fun o=>Or.inl ⟨t,o⟩) fun o=>Or.inr ⟨t,o⟩⟩))
  (volume_eq_zero_of_hypersurface (by omega) (wellSurf_isHypersurface_and_connected d W i u v).1))]
 exact setIntegral_union (disjoint_left.mpr fun _ p q=>not_lt.mpr (show r<_ from q.2).le p.2)
  (m.inter (isOpen_lt continuous_const (wellRho_continuous d W i)).measurableSet)
  (h.mono_set inter_subset_left) (h.mono_set inter_subset_left)

private lemma c3U {n : ℕ} (d : 2 ≤ n) (W : WellSpec n) (i : ℕ) {a b} (u : 0 < a) (y : a ≤ b)
  (v : b < 2) {f : EuclideanSpace ℝ (Fin n) → ℝ} {T : Set _} (m : MeasurableSet T)
  (h : IntegrableOn f (T ∩ wellSub d W i b) volume) : let S:=wellSub d W i
  ∫ x in T∩S b,f x=(∫ x in T∩S a,f x)+∫ x in T∩wellAnn d W i a b,f x := by
 let S:=wellSub d W i;simpa only [S,inter_assoc,show S b∩S a=_ from inter_eq_right.mpr
  fun _ o=>lt_of_lt_of_le o y,show S b∩{x|a<_}=wellAnn d W i a b from ext fun _ =>
  and_comm] using c3M d W i u (y.trans_lt v) (m.inter (wellSub_isOpen d W i b).measurableSet) h

private lemma c3C (a b d : ℝ) (p : 0 < d) (q : a ≤ b) :
  ∃ f,ContDiff ℝ ∞ f∧(∀ x∈Icc a b,f x=x)∧∀ x,f x∈Ioo (a-d) (b+d):= by
 have ⟨u1,A,B,C,_⟩:=c3P (a-d) d p;have ⟨u2,D,E,F,_⟩:=c3P b d p
 refine ⟨fun x=>a+(x-a)*(c3T (a-d) d x*(1-c3T b d x)),
  contDiff_const.add ((contDiff_id.sub contDiff_const).mul (u1.mul (contDiff_const.sub u2))),
  fun x h=>by simp [C x (by linarith [h.1]),E x h.2],fun x=>?_⟩
 by_cases h:x∈Ioo (a-d) (b+d)
 · have:=mul_nonneg (A x).1 (sub_nonneg.mpr (D x).2)
   have:=mul_le_one₀ (A x).2 (sub_nonneg.mpr (D x).2) (sub_le_self 1 (D x).1)
   rcases le_or_gt a x with g|g<;>exact ⟨by nlinarith [h.1],by nlinarith [h.2]⟩
 · have l:=q.trans_lt (lt_add_of_pos_right b p)
   exact (not_and_or.mp h).elim (fun g=>by simp [B x (not_lt.mp g),p,l]) fun g=>
    by simp [F x (not_lt.mp g),p,l]

private lemma c3F (r : ℝ) {k : ℝ × ℝ → ℝ} (h : ContDiff ℝ ∞ k) :
  ContDiff ℝ ∞ fun p:ℝ × ℝ=>∫ s in r..p.1,k (s,p.2):= by
 open intervalIntegral in
 let P:=ℝ × ℝ;have H (m:ℕ){E:Type}[NormedAddCommGroup E][NormedSpace ℝ E][CompleteSpace E]
   {f:P × ℝ->E}(D:ContDiff ℝ ∞ f):
   ContDiff ℝ m fun p:P=>∫ u in (0:ℝ)..1,f (p,u):= by
  induction m generalizing E with
 |zero=>exact contDiff_zero.mpr (continuous_parametric_intervalIntegral_of_continuous'
     (f:=fun p u=>f (p,u)) D.continuous 0 1)
 |succ _ B=>
    let L:=(ContinuousLinearMap.compL ℝ P (P × ℝ) E).flip (.inl ℝ P ℝ)
    let g q:=L (fderiv ℝ f q)
    have c x:Continuous fun u=>f (x,u):=D.continuous.comp (Continuous.prodMk_right x)
    have A:ContDiff ℝ ∞ g:=L.contDiff.comp (D.fderiv_right (by simp))
    have d p:HasFDerivAt (fun x=>∫ u in (0:ℝ)..1,f (x,u)) (∫ u in (0:ℝ)..1,g (p,u)) p:= by
     have ⟨C,b⟩:=((isCompact_closedBall p 1).prod (isCompact_Icc (a:=(0:ℝ))
      (b:=1))).exists_bound_of_continuousOn A.continuous.continuousOn
     simpa [integral_of_le] using hasFDerivAt_integral_of_dominated_of_fderiv_le
      (F':=fun x u=>g (x,u)) (bound:=fun _=>C) (ball_mem_nhds p one_pos)
      (.of_forall fun x=>(c x).aestronglyMeasurable) (c p).integrableOn_Ioc
      (A.continuous.comp (Continuous.prodMk_right p)).aestronglyMeasurable
      ((ae_restrict_mem measurableSet_Ioc).mono fun _ u _ x=>
       b _ ⟨ball_subset_closedBall x,Ioc_subset_Icc_self u⟩)
      (integrableOn_const (hs:=measure_Ioc_lt_top.ne)) (.of_forall fun u x _=>
       (D.differentiable (by simp) _).hasFDerivAt.comp x
        ((hasFDerivAt_id x).prodMk (hasFDerivAt_const u x)))
    exact contDiff_succ_iff_fderiv.mpr ⟨fun p=>(d p).differentiableAt,by simp,
     (funext fun p=>(d p).fderiv:fderiv ℝ _=_)▸B A⟩
 have e:(fun p:P=>∫ s in r..p.1,k (s,p.2))=fun p=>
   (p.1-r) * ∫ u in (0:ℝ)..1,k ((p.1-r)*u+r,p.2):=funext fun p=>
  if h:p.1-r=0 then by simp [sub_eq_zero.mp h] else by
   simp [integral_comp_mul_add (fun s=>k (s,p.2)) h,h]
 exact e▸(contDiff_fst.sub contDiff_const).mul (contDiff_infty.mpr fun m=>H m
  (h.comp (((((contDiff_fst.comp contDiff_fst).sub contDiff_const).mul contDiff_snd).add
   contDiff_const).prodMk (contDiff_snd.comp contDiff_fst))))

private lemma c3V {n : ℕ} (q : 2 ≤ n) (W : WellSpec n) (i : ℕ) :
  0<volume.real (wellSub q W i (3/4)):= by
 obtain ⟨x,h⟩:(wellSub q W i (3/4)).Nonempty:=if g:W.p+2≤n∧1≤W.p then
  ⟨wellCenter n q i+torJoin g.1 ((3:ℝ)•.single 0 1) 0,by
   simp [wellSub,wellRho,dif_pos g,torProjU_join,torProjV_join,norm_smul]⟩
  else ⟨wellCenter n q i,by simp [wellSub,wellRho,dif_neg g]⟩
 have ⟨d,p,s⟩:=isOpen_iff.mp (wellSub_isOpen q W i _) x h
 exact ENNReal.toReal_pos ((measure_ball_pos volume x p).trans_le (measure_mono s)).ne'
  (wellSub_isBounded q W i (by norm_num)).measure_lt_top.ne

private lemma c3G {α} [MeasurableSpace α] {μ : Measure α} {O S A : Set α} {s f : α → ℝ}
  (u : MeasurableSet O) (v : MeasurableSet S) (w : MeasurableSet A)
  (i : ∀ T, IntegrableOn (fun x => s x * f x) (T ∩ A) μ)
  (h : ∀ x, (x ∈ S → |s x| = -s x) ∧ (x ∉ S → |s x| = s x)) :
  (∫ x in O∩A,s x*f x ∂μ)-(∫ x in S∩A,s x*f x ∂μ) =
    ∫ x in symmDiff O S∩A,|s x| * f x ∂μ:= by
 have p:=u.inter w;have q:=v.inter w
 rw [← integral_indicator p,← integral_indicator q,← integral_sub ((i O).integrable_indicator p)
  ((i S).integrable_indicator q),← integral_indicator ((u.symmDiff v).inter w)]
 refine congrArg (integral μ) (funext fun x=>?_)
 by_cases r:x∈S<;>[have e:=(h x).1 r;have e:=(h x).2 r] <;>
  by_cases a:x∈A<;>by_cases o:x∈O<;>simp [indicator,mem_symmDiff,a,o,r,e]

private lemma c3N {n : ℕ} (hn : 2 ≤ n) (W : WellSpec n) {j1 j2 : ℝ} (jP : 0 < j1) (j0 : j1 ≤ j2)
  (hj : ∀ r ∈ Icc (1 / 2 : ℝ) (3 / 2), ∀ t ∈ Icc (-1 : ℝ) 1, wellJac W r t ∈ Icc j1 j2) :
  let e:ℝ:=1/(n-1:ℕ);let a:=wellA0 W;let I:Set ℝ:=Icc (-1) 1
  let m:=(1/2*a/j2)^e;let B:=max 1 ((3*a/j1)^e)
  let O:Set (ℝ × ℝ):=Ioo (5/8) (3/2)×ˢIoo (-3/2) (3/2)
  ∃ A1 C,1≤A1∧0<C∧0<m∧m≤B∧ContinuousOn (wellPsi0 W) I∧∀ {A},A1≤A ->
   let N:=wellANeck W A;let K:=wellPhiNeck W A;let f r t:=K r t^n*wellJac W r t
   ContDiffOn ℝ ∞ (fun p=>K p.1 p.2) O∧(∀ p∈O,0<K p.1 p.2) ∧
   (∀ {r:ℝ},r∈Icc (3/4) (4/3)->∀ {t},t∈I->1/2*a≤N r t∧K r t∈Icc m B ∧
     (r≤7/8->a≤N r t)∧(5/4≤r->6/5*a≤N r t))∧∀ r∈Icc (7/8:ℝ) (5/4),
    ∀ t∈I,f r t≤C ∧ |f r t-a*wellPsi0 W t| ≤ C * |r-1|:= by
 intro e a I _ B O;let J:=wellJac W;let P:=wellPsi0 W
 let M:Set ℝ:=Icc (7/8) (5/4);have F:0≤e:= by positivity
 have n1:n-1+1=n:= by omega
 have V {x}(h:0<x):=Real.rpow_pos_of_pos h e;have X {x y}(u:0≤x)(v:x≤y):=Real.rpow_le_rpow u v F
 have Z {x y:ℝ}:=le_max_left x y;have G {x y:ℝ}:=le_max_right x y
 have l {x y z:ℝ}(u:y≤z)(v:0≤x):=mul_le_mul_of_nonneg_left u v
 have E:=wellA0_pos W;have Q:=jP.trans_le j0;have S:0<1/2*a:=mul_pos (by norm_num) E
 have hm:=V (div_pos S Q);have hP:=V E
 let T:=(64*a^e)⁻¹;have tP:0<T:=inv_pos.mpr (mul_pos (by norm_num) hP)
 let U:Set ℝ:=Ioo (-3/2) (3/2);have Js:=c3J W
 have R {t}(h:t∈I):t∈U:=⟨by linarith [h.1],by linarith [h.2]⟩
 have i t (h:t∈U):1≤J 1 t∧0<P t∧P t≤a^e:= by
  have j:1≤J 1 t:= by
   unfold J wellJac;split_ifs;exacts [by simpa using one_le_pow₀ (by linarith [h.1]),by simp]
  exact ⟨j,V (div_pos E (by linarith)),X (div_nonneg E.le (by linarith)) (div_le_self E.le j)⟩
 have Jp p (h:p∈O):0<J p.1 p.2:= by
  unfold J wellJac;split_ifs
  · exact mul_pos (pow_pos (by nlinarith only [h.1.1,h.1.2,h.2.1,h.2.2]) _)
     (pow_pos (by linarith [h.1.1]) _)
  · exact pow_pos (by linarith [h.1.1]) _
 have z0:ContDiffOn ℝ ∞ P U:=fun t h=>by
  have j:=one_pos.trans_le (i t h).1
  exact ((contDiffAt_const.div (Js.contDiffAt.comp t (contDiffAt_const.prodMk contDiffAt_id))
   j.ne').rpow_const_of_ne (div_pos E j).ne').contDiffWithinAt
 let k:=n-1-W.p;let H r t:=if W.p+2≤n∧1≤W.p then (W.p:ℝ)*(3+r*t)^(W.p-1)*t*
  r^k+(3+r*t)^W.p*((k:ℝ)*r^(k-1)) else (n-1:ℕ)*r^(n-1-1)
 have Jd r t:HasDerivAt (J · t) (H r t) r:= by
  unfold J wellJac H;split_ifs
  · exact (((((hasDerivAt_id r).mul_const t).const_add 3).pow W.p).mul
     (hasDerivAt_pow k r)).congr_deriv (by dsimp;ring)
  · exact hasDerivAt_pow (n-1) r
 have ⟨D,hD⟩:=(isCompact_Icc.prod isCompact_Icc:IsCompact (M×ˢI)
  ).exists_bound_of_continuousOn (show Continuous fun p:ℝ × ℝ=>H p.1 p.2 by
   unfold H;split_ifs
   · exact (((continuous_const.mul ((continuous_const.add (continuous_fst.mul
       continuous_snd)).pow _)).mul continuous_snd).mul (continuous_fst.pow _)).add
       (((continuous_const.add (continuous_fst.mul continuous_snd)).pow _).mul
       (continuous_const.mul (continuous_fst.pow _)))
   · exact continuous_const.mul (continuous_fst.pow _)).continuousOn
 let d:=(n:ℝ)*e;have np:0≤d:=mul_nonneg n.cast_nonneg F
 let C:=max 1 (max (B^n*j2) (d*B*(a*3)+|1-d| * B^n*max 0 D))
 refine ⟨max 1 (2/T),C,Z,one_pos.trans_le Z,hm,(X (div_nonneg S.le Q.le)
  (div_le_div₀ (by linarith) (by linarith) jP j0)).trans G,
  z0.continuousOn.mono fun _=>R,fun {A} aA=>?_⟩
 intro N K f;have A7:0<7*A:= by linarith [Z.trans aA]
 let L:=calLambda A
 have Lp:0<L:=div_pos (by norm_num) A7;have Lt:L<T:=(div_lt_iff₀ A7).mpr
  (by linarith only [(div_le_iff₀ tP).mp (G.trans aA)])
 have lp t (h:t∈U):0<L*P t∧L*P t≤1/64:= by
  have ⟨u,v⟩:=(i t h).2;exact ⟨mul_pos Lp u,(mul_le_mul Lt.le v u.le tP.le).trans_eq
   (by dsimp [T];rw [mul_inv_rev,mul_comm (a^e)⁻¹,inv_mul_cancel_right₀ hP.ne'];norm_num)⟩
 have mc {c r t}(h:c≤1+L*P t*(r-1)+4*(r-1)^2):c*a≤N r t:=mul_comm c a▸l h E.le
 have ab r (u:5/8≤r)(v:r≤3/2){t}(h:t∈U):N r t∈Icc (1/2*a) (3*a):= by
  have hl:=lp t h
  exact ⟨mc (by nlinarith only [u,v,hl.1,hl.2,sq_nonneg (r-1)]),
   mul_comm 3 a▸l (by nlinarith only [u,v,hl.1,hl.2]) E.le⟩
 have nb {r:ℝ}(o:r∈Icc (3/4) (4/3)){t}(h:t∈I):1/2*a≤N r t ∧
   K r t∈Icc ((1/2*a/j2)^e) B∧(r≤7/8->a≤N r t)∧(5/4≤r->6/5*a≤N r t):= by
  have ⟨r1,r2⟩:=o;have hl:=lp t (R h)
  have ⟨u,w⟩:=ab r (by linarith only [r1]) (by linarith only [r2]) (R h)
  have ⟨g,ju⟩:=hj r ⟨by linarith,by linarith⟩ t h;have v:=jP.trans_le g
  exact ⟨u,⟨X (div_nonneg S.le Q.le) (div_le_div₀ (S.le.trans u) u v ju),
   (X (div_nonneg (S.le.trans u) v.le) (div_le_div₀ (by linarith) w jP g)).trans G⟩,
   fun hr=>le_mul_of_one_le_right E.le (by nlinarith only [r1,hr,hl.1,hl.2,sq_nonneg (r-7/8)]),
   fun hr=>mc (by nlinarith only [r2,hr,hl.1,hl.2,sq_nonneg (r-5/4)])⟩
 have dp p (h:p∈O):=div_pos (S.trans_le (ab p.1 h.1.1.le h.1.2.le h.2).1) (Jp p h)
 have cb r (o:r∈M) t (h:t∈I):f r t≤C∧DifferentiableAt ℝ (f · t) r∧|deriv (f · t) r| ≤ C:= by
  have ⟨r1,r2⟩:=o;have b:=(nb (r:=r) ⟨by linarith,by linarith⟩ h).2.1
  have ⟨lp1,lp2⟩:=lp t (R h);have ⟨g,ju⟩:=hj r ⟨by linarith,by linarith⟩ t h
  have v:=jP.trans_le g;have y:=dp (r,t) ⟨⟨by linarith,by linarith⟩,R h⟩
  let c:=a*(L*P t+8*(r-1));have s:=(hasDerivAt_id r).sub_const 1;have d1:HasDerivAt (N · t) c r:=
   ((((s.const_mul (L*P t)).const_add 1).add ((s.pow 2).const_mul 4)).const_mul a).congr_deriv
    (by dsimp [c];ring)
  let j:=J r t;let w:=H r t;let q:=N r t/j;let z:=q^e;have Y:0≤z:=hm.le.trans b.1
  have e1:z^(n-1)=q:=rpow_inv_nat_pow y.le (by omega)
  have dv:HasDerivAt (f · t) (d*z*c+(1-d)*z^n*w) r:=
   ((((d1.div (Jd r t) v.ne').rpow_const (p:=e) (.inl y.ne')).pow n).mul (Jd r t)).congr_deriv (by
    have:j≠0:=v.ne';have:q≠0:=y.ne'
    change (n:ℝ)*z^(n-1)*((c*j-N r t*w)/j^2*e*q^(e-1))*j+z^n*w=_
    rw [e1,show q^(e-1)=z/q by rw [Real.rpow_sub y,Real.rpow_one],show z^n=z*q by
     rw [← n1,pow_succ',e1],show N r t=q*j from (div_mul_cancel₀ _ v.ne').symm]
    dsimp [d];field_simp;ring)
  refine ⟨(mul_le_mul (pow_le_pow_left₀ Y b.2 n) ju v.le (by positivity)).trans (Z.trans G),
   dv.differentiableAt,?_⟩
  rw [dv.deriv];refine ((abs_add_le _ _).trans (add_le_add ?_ ?_)).trans (G.trans G)
  · rw [abs_mul,abs_of_nonneg (mul_nonneg np Y),abs_mul,abs_of_pos E]
    exact mul_le_mul (l b.2 np) (l (abs_le.mpr ⟨by linarith,by linarith⟩) E.le)
     (by positivity) (by positivity)
  · rw [abs_mul,abs_mul,abs_of_nonneg (pow_nonneg Y n)]
    exact mul_le_mul (l (pow_le_pow_left₀ Y b.2 n) (abs_nonneg _))
     ((Real.norm_eq_abs _▸hD (r,t) ⟨o,h⟩).trans G) (abs_nonneg _) (by positivity)
 refine ⟨fun p h=>by
  have k (c:ℝ):ContDiffAt ℝ ∞ (fun _:ℝ × ℝ=>c) p:=contDiffAt_const;have s:=contDiffAt_fst.sub (k 1)
  exact ((((k _).mul (((k _).add (((k _).mul ((z0.contDiffAt (isOpen_Ioo.mem_nhds h.2)).comp p
   contDiffAt_snd)).mul s)).add ((k _).mul (s.pow 2)))).div Js.contDiffAt
   (Jp p h).ne').rpow_const_of_ne (dp p h).ne').contDiffWithinAt,
  fun p h=>V (dp p h),nb,fun r o t h=>⟨(cb r o t h).1,?_⟩⟩
 have j:=one_pos.trans_le (i t (R h)).1;rw [← show f 1 t=a*P t by
  dsimp [f];rw [show K 1 t=P t by simp [K,wellPhiNeck,wellANeck,P,wellPsi0],
   show P t^n=P t^(n-1)*P t by rw [← n1,pow_succ,n1],
   show P t^(n-1)=a/J 1 t from rpow_inv_nat_pow (div_pos E j).le (by omega),mul_right_comm,
   div_mul_cancel₀ _ j.ne']]
 simpa [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_deriv_le
  (fun s m=>(cb s m t h).2.1) (fun s m=>Real.norm_eq_abs _▸(cb s m t h).2.2)
  (convex_Icc _ _) (by norm_num [M]) o

private lemma c3W {n : ℕ} (J : 2 ≤ n) (W : WellSpec n) (i : ℕ) {A b : ℝ} (p : 0 < A) (d : 0 < b) :
  let O:Set (ℝ × ℝ):=Ioo (5/8) (3/2)×ˢIoo (-3/2) (3/2);let K:=wellPhiNeck W A
  ContDiffOn ℝ ∞ (fun x=>K x.1 x.2) O->(∀ x∈O,0<K x.1 x.2) ->
   ContDiff ℝ ∞ (wellPhiPt J W i A b) ∧
    ContDiffOn ℝ ∞ (fun x=>wellPhiRad W A b x.1 x.2) O:= by
 intro O K B C;have D:IsOpen O:=isOpen_Ioo.prod isOpen_Ioo
 have z:ContDiffOn ℝ ∞ (fun x=>wellPhiRad W A b x.1 x.2) O:=fun x h=>by
  have m a d h:ContDiffAt ℝ ∞ (fun q:ℝ × ℝ=>c3T a d q.1) x:=
   ((c3P a d h).1.comp contDiff_fst).contDiffAt
  have E:=m (3/4) (1/8) (by norm_num);have F:=m (5/4) (1/12) (by norm_num)
  exact ((((((contDiffAt_const.sub E).div_const b).add ((E.mul (contDiffAt_const.sub F)).div
   (B.contDiffAt (D.mem_nhds h)) (C x h).ne')).add (F.div_const _)).inv
   (c3B W p d fun _ _=>C x h).1.ne').congr_of_eventuallyEq
   (.of_forall fun q=>c3E W A b q.1 q.2)).contDiffWithinAt
 refine ⟨contDiff_iff_contDiffAt.mpr fun x=>?_,z⟩
 let R:=wellRho J W i;rcases lt_or_ge (R x) (3/4) with g|g
 · exact contDiffAt_const.congr_of_eventuallyEq (eventually_of_mem
    ((wellSub_isOpen J W i _).mem_nhds g) fun _ (h:_<_)=>if_pos h.le)
 rcases lt_or_ge (4/3) (R x) with I|I
 · exact contDiffAt_const.congr_of_eventuallyEq (eventually_of_mem ((isOpen_lt continuous_const
    (wellRho_continuous J W i)).mem_nhds I) fun y (h:4/3<R y)=>by
     dsimp [wellPhiPt,wellPhiRad];rw [if_neg (by linarith),if_pos h.le])
 have ⟨G,H,_⟩:=wellRho_hasFDerivAt J W i (x:=x) (by linarith) (by linarith)
 have ⟨e1,e2⟩:=wellEta_mem_Icc J W i x;exact (z.contDiffAt (D.mem_nhds ⟨⟨by linarith,
  by linarith⟩,by linarith,by linarith⟩)).comp x (G.prodMk H)

private lemma c3K {n : ℕ} (W : WellSpec n) {f : ℝ → ℝ → ℝ} {E : ℝ → ℝ} {A C : ℝ} (hA : 0 < A)
  (hC : 0 ≤ C) : let I:Set ℝ:=Icc (-1) 1;let M:Set ℝ:=Icc (7/8) (5/4);let G:=wellAngInt W
  ContinuousOn (wellPsi0 W) I->ContinuousOn (fun p=>f p.1 p.2) (M×ˢI) ->
   (∀ r∈M,∀ t∈I,|f r t-wellA0 W*wellPsi0 W t| ≤ C * |r-1|)->calLambda A*C≤1/12*wellA0 W ->
   E 1=W.w*A->(∀ r∈Ioo (7/8:ℝ) (5/4),E r=E (7/8)+∫ s in (7/8)..r,G (f s)) ->
  HasDerivAt (fun r=>wellAngInt W (wellANeck W A r)-calLambda A*E r) 0 1 ∧
   ∀ r∈Icc (15/16:ℝ) (17/16),
    2*W.w*(r-1)^2≤wellAngInt W (wellANeck W A r)-W.w-calLambda A*(E r-W.w*A):= by
 open intervalIntegral in
 intro I M G Z b i j l Q;let a:=wellA0 W;let P:=wellPsi0 W
 let L:=calLambda A;let g s:=G (f s);have H:=wellOmega_pos W
 have O:=wellAngInt_const W;have N {g h}:=@wellAngInt_mono n W g h
 have ⟨m,V,x⟩:=c3A W;have F:(1:ℝ)∈M:= by norm_num [M]
 have y:0<L:=div_pos (by norm_num) (mul_pos (by norm_num) hA)
 have T t (e:t∈I):f 1 t=a*P t:=
  sub_eq_zero.mp (abs_nonpos_iff.mp (by simpa only [sub_self,abs_zero,mul_zero] using i 1 F t e))
 have X r:wellAngInt W (wellANeck W A r)=W.w+L*a*G P*(r-1)+4*W.w*(r-1)^2:= by
  let c:=1+4*(r-1)^2;rw [show wellANeck W A r=fun t=>a*c+L*a*(r-1)*P t from funext
   fun _=>by dsimp [c,wellANeck];ring,m continuousOn_const (Z.const_mul _),O (a*c),V]
  dsimp [a,wellA0];rw [← mul_assoc,mul_div_cancel₀ W.w H.ne'];dsimp [c];ring
 have D:ContinuousOn g M:=x b;have z:=Z.const_mul a;have U s (h:s∈M):ContinuousOn (f s) I:=
  b.comp (Continuous.prodMk_right s).continuousOn fun _ e=>⟨h,e⟩
 have K:=U 1 F;have B:g 1=a*G P:=(le_antisymm
  (N K z fun t e=>(T t e).le) (N z K fun t e=>(T t e).ge)).trans
  (V a P)
 have S:IntervalIntegrable g volume (7/8) 1:=
  (D.mono (uIcc_subset_Icc (by norm_num [M]) F)).intervalIntegrable
 refine ⟨?_,fun r ⟨u,w⟩=>?_⟩
 · have d:=(hasDerivAt_id (1:ℝ)).sub_const 1
   have mn:M∈nhds 1:=Icc_mem_nhds (by norm_num) (by norm_num)
   have d1:=((d.const_mul (L*a*G P)).const_add W.w).add ((d.pow 2).const_mul (4*W.w))
   have d2:=((integral_hasStrictDerivAt_right S ⟨M,mn,D.aestronglyMeasurable measurableSet_Icc⟩
    (D.continuousAt mn)).hasDerivAt.const_add (E (7/8))).congr_of_eventuallyEq (eventually_of_mem
     (Ioo_mem_nhds (by norm_num) (by norm_num)) fun s h=>Q s h)
   simp_rw [X];exact (d1.sub (d2.const_mul L)).congr_deriv (by rw [B];dsimp;ring)
 · have R:=uIcc_subset_Icc F (⟨by linarith,by linarith⟩:r∈M)
   have Y:=c3I (c:=g 1) (mul_nonneg hC H.le) (D.mono R) fun s h=>by
    have k:=R h;have d:=(U s k).sub K;let v:=C * |s-1|
    have e0:G (fun t=>f s t-f 1 t)=g s-g 1:= by
     have o:=m (U s k) (K.const_mul (-1));rw [V] at o
     simpa only [G,g,sub_eq_add_neg,neg_one_mul] using o
    have q t (e:t∈I):=abs_le.mp (by rw [T t e];exact i s k t e : |f s t-f 1 t| ≤ v)
    rw [mul_right_comm,mul_comm _ (wellOmega W),← O v,← e0];exact abs_le.mpr ⟨by
     rw [O];have o:=N continuousOn_const d fun t e=>(q t e).1;rwa [O,mul_neg] at o,
     N d continuousOn_const fun t e=>(q t e).2⟩
   have cw:L*C*wellOmega W≤1/12*W.w:=(mul_le_mul_of_nonneg_right j H.le).trans_eq
    (by dsimp [a,wellA0];rw [mul_assoc,div_mul_cancel₀ W.w H.ne'])
   dsimp [g] at S
   rw [X r,← l,Q r ⟨by linarith,by linarith⟩,Q 1 (by norm_num),add_sub_add_left_eq_sub,
    ← integral_add_adjacent_intervals S (D.mono R).intervalIntegrable,add_sub_cancel_left]
   have s2:=sq_nonneg (r-1)
   have J:=(mul_le_mul_of_nonneg_left ((le_abs_self _).trans (B▸Y)) y.le).trans
    (by simpa only [← mul_assoc] using mul_le_mul_of_nonneg_right cw s2)
   rw [mul_sub,← mul_assoc,← mul_assoc,mul_assoc (1/12:ℝ)] at J;dsimp [g] at J
   rw [mul_assoc 2,mul_assoc 4];dsimp [L] at J ⊢;linarith only [J,mul_nonneg W.hw_pos.le s2]

private lemma c3R {n : ℕ} (hn : 2 ≤ n) (W : WellSpec n) (i : ℕ) {j1 : ℝ} (jP : 0 < j1)
  (hj : ∀ r ∈ Icc (1 / 2 : ℝ) (3 / 2), ∀ t ∈ Icc (-1 : ℝ) 1, j1 ≤ wellJac W r t) :
  let S:=wellSub hn W i;let A:=wellAnn hn W i;let R:=wellRho hn W i
  let E:=wellEta hn W i;let D:=euclideanDivergence n;let J:=wellJac W
  ∃ Dc,0<Dc∧∀ {p:ℝ × ℝ->ℝ}{q}{Y L u r0},11/16<Y->Y<3/4 ->
   0<L->r0∈Ioc (11/16) 1->ContDiffOn ℝ ∞ p (Ioo (5/8) (3/2)×ˢIoo (-3/2) (3/2))
   -> (∀ x,0≤p (R x,E x))->ContDiff ℝ ∞ q->(∀ s∈Icc (5/8:ℝ) (3/2),q s∈Icc 0 2) ->
   let F x:=p (R x,E x);let H r t:=u+L * ∫ s in r0..r,q s*(p (s,t)^n*J s t)
   (∀ r∈Ioo (21/32:ℝ) (17/12),∀ t∈Icc (-1:ℝ) 1,
     |H r t| ≤ (if r∈Icc (3/4) (4/3) then 1 else 1/2)*(p (r,t)^(n-1)*J r t)) ->
   ∃ Z,ContDiff ℝ ∞ Z∧HasCompactSupport Z∧(∀ x,x∉A (1/2) (17/12)->Z x=0) ∧
    (∀ x,‖Z x‖ ≤ F x^(n-1))∧(∀ x∈S (3/4),‖Z x‖ ≤ 1/2*F x^(n-1)) ∧
    (∀ x,4/3<R x -> ‖Z x‖ ≤ 1/2*F x^(n-1))∧Integrable (D Z) ∧
    (∀ T,MeasurableSet T->∫ x in T,D Z x=(∫ x in T∩S Y,D Z x) +
      (L * ∫ x in T∩A Y (4/3),q (R x)*F x^n) + ∫ x in T∩A (4/3) (17/12),D Z x) ∧
    (u=wellA0 W->r0=1->∫ x in S 1,D Z x=W.w) ∧
    (u=0->(∀ s≤r0,q s=0)->∀ x∈S Y,0≤D Z x)∧∀ {x}{M:ℝ},0≤M ->
     R x<17/12->(21/32<R x -> |H (R x) (E x)| ≤ M) ->
     |D Z x| ≤ Dc*M/j1+2*L*F x^n:= by
 open intervalIntegral in
 intro _ _ R E D J;have X:=wellEta_mem_Icc hn W i;have sO:=wellSub_isOpen hn W i
 have aO:=wellAnn_isOpen hn W i;have C {α f U}{P:α->Prop}:=@eventually_of_mem α f U P
 let e1:ℝ:=11/16-21/32;let e2:ℝ:=17/12-4/3;let w s:=c3T (21/32) e1 s*(1-c3T (4/3) e2 s)
 have ⟨s1,_,z1,_,_⟩:=c3P (21/32) e1 (by norm_num);have ⟨s2,_,_,o2,_⟩:=c3P (4/3) e2 (by norm_num)
 have O:ContDiff ℝ ∞ w:=s1.mul (contDiff_const.sub s2);let Ic:=Icc (21/32:ℝ) (17/12)
 have ⟨D0,d0⟩:=(isCompact_Icc:IsCompact Ic).exists_bound_of_continuousOn
  (O.continuous_deriv (by simp)).continuousOn
 let Dc:=max 1 D0;have DP:0<Dc:=one_pos.trans_le (le_max_left _ _)
 have dC r : |deriv w r| ≤ Dc:=if h:r∈Ic then
  (Real.norm_eq_abs _▸d0 r h).trans (le_max_right _ _) else by
  simp [EventuallyEq.deriv_eq (C (isClosed_Icc.isOpen_compl.mem_nhds h) fun t g=>show w t=0
   from (not_and_or.mp g).elim (fun m=>mul_eq_zero_of_left (z1 t (not_le.mp m).le) _) fun m=>
    by simp [w,o2 t (by norm_num;exact (not_le.mp m).le)]),DP.le]
 have ⟨fr,fS,fI,fM⟩:=c3C (41/64) (23/16) (1/64) (by norm_num) (by norm_num)
 have ⟨fe,eS,fE,eM⟩:=c3C (-1) 1 (1/2) (by norm_num) (by norm_num)
 refine ⟨Dc,DP,fun {p q Y L u r0} y1 y2 Lp Q pS G qs qb=>?_⟩
 intro F _ ub;let v s t:=p (s,t)^n*J s t;let k (x:ℝ × ℝ):=q x.1*v (fr x.1) (fe x.2)
 have ks:ContDiff ℝ ∞ k:=(qs.comp contDiff_fst).mul (((pS.pow n).mul
  (c3J W).contDiffOn).comp_contDiff ((fS.comp contDiff_fst).prodMk (eS.comp contDiff_snd)) fun x=>
  ⟨⟨by linarith only [(fM x.1).1],by linarith only [(fM x.1).2]⟩,
   by linarith only [(eM x.2).1],by linarith only [(eM x.2).2]⟩)
 let U (x:ℝ × ℝ):=u+L * ∫ s in r0..x.1,k (s,x.2)
 have o:ContDiff ℝ ∞ U:=contDiff_const.add (contDiff_const.mul (c3F r0 ks))
 let Ia:=Icc (41/64:ℝ) (23/16);let I:=Icc (-1:ℝ) 1
 have ke s (h:s∈Ia) t (e:t∈I):k (s,t)=q s*v s t:= by dsimp [k];rw [fI s h,fE t e]
 have Ue r (h:r∈Ia) t (e:t∈I):U (r,t)=u+L * ∫ s in r0..r,q s*v s t:=congrArg _
  (congrArg _ (integral_congr fun s m=>ke s (uIcc_subset_Icc ⟨by linarith [Q.1],
   by linarith [Q.2]⟩ h m) t e))
 let Z x:=if 41/64<R x∧R x<23/16 then (w (R x)*U (R x,E x)/J (R x) (E x))•wellGrad hn W i x else 0
 obtain ⟨Zs:ContDiff ℝ ∞ Z,Zc:HasCompactSupport Z,N:∀ s,w s∈Icc 0 1,c1:∀ s∈Icc _ _,w s=1,
  c0:∀ s,_->w s=0⟩:=wellRadialCutoffField_smooth hn W i (a₀:=41/64) (a₁:=21/32) (a₂:=11/16)
  (b₁:=4/3) (b₂:=17/12) (b₃:=23/16) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  (by norm_num) (by norm_num) (by norm_num) o.contDiffOn
 have l x (h:R x≤21/32∨17/12≤R x):Z x=0:= by dsimp [Z];split_ifs;exacts [by simp [c0 _ h],rfl]
 have Zn x:‖Z x‖≤(if R x∈Icc (3/4) (4/3) then 1 else 1/2)*F x^(n-1):=
  if h:R x∈Ioo (21/32) (17/12) then by
   have ⟨r1,d⟩:=h;have jp:=jP.trans_le (hj (R x) ⟨by linarith,by linarith⟩ _ (X x))
   dsimp [Z];rw [if_pos ⟨by linarith,by linarith⟩,norm_smul,(wellRho_hasFDerivAt hn
    W i (by linarith) (by linarith)).2.2.2.1,mul_one,Real.norm_eq_abs,
    abs_div,abs_of_pos jp,div_le_iff₀ jp,abs_mul,abs_of_nonneg (N _).1,
    Ue (R x) ⟨by linarith,by linarith⟩ _ (X x)]
   exact ((mul_le_of_le_one_left (abs_nonneg _) (N _).2).trans (ub _ h _ (X x))).trans_eq (by ring)
  else by
   rw [l x ((not_and_or.mp h).imp not_lt.mp not_lt.mp),norm_zero]
   exact mul_nonneg (by split_ifs<;>norm_num) (pow_nonneg (G x) _)
 have j {x}(ev:Z=ᶠ[nhds x] 0):D Z x=0:= by
  unfold D euclideanDivergence;simp [ev.fderiv_eq]
 have dp {x}(K:R x∈Ioo (41/64) (23/16)):
   D Z x=deriv w (R x)*U (R x,E x)/J (R x) (E x)+w (R x)*(L*q (R x)*F x^n):= by
  have ev:Z=ᶠ[nhds x] _:=C ((aO _ _).mem_nhds K) fun _ h=>if_pos h
  have hc:Continuous fun s=>k (s,E x):= by fun_prop
  have V:=((integral_hasStrictDerivAt_right (hc.intervalIntegrable r0 (R x))
   (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt).hasDerivAt.const_mul L).const_add u
  rw [ke _ ⟨K.1.le,K.2.le⟩ _ (X x)] at V;have ⟨r1,d⟩:=K
  rw [show D Z x=deriv (fun s=>w s*U (s,E x)) (R x)/J (R x) (E x) by
    rw [← wellRadial_divergence hn W i (x:=x) (U:=fun y=>w y.1*U y) (by linarith) (by linarith)
     (((O.comp contDiff_fst).mul o).differentiable (by simp) _)]
    unfold D euclideanDivergence;rw [ev.fderiv_eq],show deriv (fun s=>w s*U (s,E x)) (R x)=_ from
    ((O.differentiable (by simp) _).hasDerivAt.mul V).deriv];dsimp [v]
  rw [add_div,mul_div_assoc,mul_div_assoc,mul_div_assoc,mul_div_assoc,mul_div_cancel_right₀ _
   (jP.trans_le (hj (R x) ⟨by linarith,by linarith⟩ _ (X x))).ne'];ring
 have dm {x}(K:R x∈Ioo (11/16) (4/3)):D Z x=L*q (R x)*F x^n:= by
  rw [dp ⟨by linarith [K.1],by linarith [K.2]⟩,c1 _ ⟨K.1.le,K.2.le⟩,
   ((hasDerivAt_const (R x) (1:ℝ)).congr_of_eventuallyEq (C (Ioo_mem_nhds K.1 K.2) fun _ h=>
    c1 _ ⟨h.1.le,h.2.le⟩)).deriv];ring
 have B:Integrable (D Z):=(show Continuous (D Z) by
  have hf:=Zs.continuous_fderiv (by simp);unfold D euclideanDivergence
  exact continuous_finsetSum _ fun j _=>(EuclideanSpace.proj j).continuous.comp
   (hf.clm_apply continuous_const)
  ).integrable_of_hasCompactSupport (.of_support_subset_isCompact Zc.isCompact fun _ K=>by
   by_contra h;exact K (j (C ((isClosed_tsupport Z).isOpen_compl.mem_nhds h)
    fun _=>image_eq_zero_of_notMem_tsupport)))
 refine ⟨Z,Zs,Zc,fun x h=>l x ((not_and_or.mp h).imp (fun u=>by linarith)
   not_lt.mp),fun x=>(Zn x).trans (mul_le_of_le_one_left (pow_nonneg (G x) _)
   (by split_ifs<;>norm_num)),
  fun x (h:R x<_)=>by have g:=Zn x;rwa [if_neg fun m=>not_le.mpr h m.1] at g,
  fun x h=>by have g:=Zn x;rwa [if_neg fun m=>not_le.mpr h m.2] at g,B,
  fun T b=>by
   rw [c3M hn W i (r:=17/12) (by norm_num) (by norm_num) b B.integrableOn,
    show ∫ x in T∩{x|_<R x},D Z x=0 from setIntegral_eq_zero_of_forall_eq_zero fun x K=>
     j (C ((isOpen_lt continuous_const (wellRho_continuous hn W i)).mem_nhds K.2)
      fun y (g:_<_)=>l y (.inr g.le)),add_zero,
    c3U hn W i (a:=4/3) (by norm_num) (by norm_num) (by norm_num) b B.integrableOn,
    c3U hn W i (a:=Y) (by linarith) (by linarith) (by norm_num) b B.integrableOn,
   ← MeasureTheory.integral_const_mul,setIntegral_congr_fun (b.inter
    (aO Y (4/3)).measurableSet) fun _ h=>by rw [dm ⟨y1.trans h.2.1,h.2.2⟩,mul_assoc]],
  fun hu hr=>by
   have c:ContinuousOn (fun t=>w 1*U (1,t)) I:=(continuous_const.mul
    (o.continuous.comp (continuous_const.prodMk continuous_id))).continuousOn
   have g t (e:t∈I):w 1*U (1,t)=wellA0 W:= by
    simp [c1 1 (by norm_num),Ue 1 (by norm_num [Ia]) t e,hu,hr]
   rw [wellSub_integral_radial_div hn W i (r:=1) (δ:=1/4) (U:=fun x=>w x.1*U x) (by norm_num)
    (by norm_num) (by norm_num) ((O.continuous.comp continuous_fst).mul o.continuous).continuousOn
    (Zs.of_le (by simp)) Zc (fun _ h=>if_pos ⟨by linarith [h.1],by linarith [h.2]⟩),
    le_antisymm (wellAngInt_mono W c continuousOn_const fun t e=>(g t e).le)
     (wellAngInt_mono W continuousOn_const c fun t e=>(g t e).ge),
    wellAngInt_const,wellA0,mul_comm,div_mul_cancel₀ W.w (wellOmega_pos W).ne'],
  fun hu hq x (K:R x<Y)=>?_,fun {x M} hM h2 V=>?_⟩
 · rcases lt_or_ge (R x) r0 with h|h
   · refine (j (C ((sO r0).mem_nhds h) fun y (g:R y<r0)=>?_)).ge
     have z:∫ s in r0..R y,k (s,E y)=0:=(integral_congr (g:=fun _=>0) fun s m=>by
      rw [uIcc_of_ge g.le] at m;simp [k,hq s m.2]).trans integral_zero
     dsimp [Z];split_ifs<;>simp [U,hu,z]
   · rw [dm ⟨Q.1.trans_le h,K.trans (by linarith)⟩]
     exact mul_nonneg (mul_nonneg Lp.le
      (qb (R x) ⟨by linarith [Q.1],by linarith⟩).1) (pow_nonneg (G x) n)
 · if h1:21/32<R x then
    have jr:=hj (R x) ⟨by linarith,by linarith⟩ _ (X x)
    have ⟨ql,qu⟩:=qb (R x) ⟨by linarith,by linarith⟩
    have fn:=pow_nonneg (G x) n;have g:=mul_nonneg (mul_nonneg Lp.le ql) fn
    rw [dp ⟨by linarith,by linarith⟩,Ue (R x) ⟨by linarith,by linarith⟩ _ (X x)]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_div,abs_mul,abs_of_pos (jP.trans_le jr)]
      exact div_le_div₀ (mul_nonneg DP.le hM) (mul_le_mul (dC _) (V h1) (abs_nonneg _) DP.le) jP jr
    · rw [abs_of_nonneg (mul_nonneg (N _).1 g)];exact (mul_le_of_le_one_left g (N _).2).trans
       (mul_le_mul_of_nonneg_right (by linarith [mul_le_mul_of_nonneg_left qu Lp.le]) fn)
   else
    have z:D Z x=0:=if g:41/64<R x then by
      have w0:=c0 _ (.inl (not_lt.mp h1));simp [dp ⟨g,by linarith⟩,w0,
       IsLocalMin.deriv_eq_zero (.of_forall fun s=>show w (R x)≤w s from w0.symm▸(N s).1)]
     else j (C ((sO (21/32)).mem_nhds (show R x<21/32 by linarith [not_lt.mp g])) fun y (u:_<_)=>
      l y (.inl u.le))
    have:=G x;rw [z,abs_zero];positivity

private lemma singleWell_calibration_package {n : ℕ} (hn : 2 ≤ n) (W : WellSpec n) (idx : ℕ)
    {κ : ℝ} (hκ : 0 < κ) :
    ∃ (r_in A₀ C_core C_out : ℝ),
      11 / 16 < r_in ∧ r_in < 3 / 4 ∧ 1 ≤ A₀ ∧ 0 < C_core ∧ 0 < C_out ∧
      (∀ (Ω : Set (EuclideanSpace ℝ (Fin n))) (P₀ : ℝ),
        MeasurableSet Ω → 0 ≤ P₀ →
        riemannianRelativePerimeter n (conformalMetric n (fun _ => 1)) Ω
          (wellSub hn W idx (3 / 4)) ≤ ENNReal.ofReal P₀ →
        min (volume.real (Ω ∩ wellSub hn W idx r_in))
          (volume.real (wellSub hn W idx r_in \ Ω)) ≤ C_core * P₀) ∧
      ∀ A ≥ A₀, ∃ B : ℝ, 0 < B ∧
        ContDiff ℝ ∞ (wellPhiPt hn W idx A B) ∧
        (∀ x, 0 < wellPhiPt hn W idx A B x) ∧
        (∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ ≤ c₂ ∧
          ∀ x, c₁ ≤ wellPhiPt hn W idx A B x ∧ wellPhiPt hn W idx A B x ≤ c₂) ∧
        (∀ x, wellRho hn W idx x ≤ 3 / 4 → wellPhiPt hn W idx A B x = B) ∧
        (∀ x, 4 / 3 ≤ wellRho hn W idx x → wellPhiPt hn W idx A B x = Real.sqrt A) ∧
        (∫ x in wellSub hn W idx 1, wellPhiPt hn W idx A B x ^ n = W.w * A) ∧
        (calLambda A * ∫ x in wellAnn hn W idx r_in 1,
          wellPhiPt hn W idx A B x ^ n ≤ κ * wellOmega W) ∧
        (2 * calLambda A * B ^ n * C_core ≤ (1 / 4) * B ^ (n - 1)) ∧
        (∀ r ∈ Icc (7 / 8 : ℝ) (5 / 4),
          (∀ η, wellPhiRad W A B r η = wellPhiNeck W A r η) ∧
          (∀ η ∈ Icc (-1 : ℝ) 1, (1 / 2) * wellA0 W ≤ wellANeck W A r η)) ∧
        (HasDerivAt (fun r =>
          wellAngInt W (fun η => wellANeck W A r η) -
            calLambda A * ∫ x in wellSub hn W idx r, wellPhiPt hn W idx A B x ^ n)
          0 1 ∧
         ∀ r ∈ Icc (15 / 16 : ℝ) (17 / 16),
          2 * W.w * (r - 1) ^ 2 ≤
            (wellAngInt W (fun η => wellANeck W A r η) - W.w) -
              calLambda A * ((∫ x in wellSub hn W idx r, wellPhiPt hn W idx A B x ^ n) -
                W.w * A)) ∧
        (∀ Ω : Set (EuclideanSpace ℝ (Fin n)), MeasurableSet Ω →
          (∃ Z : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
            ContDiff ℝ ∞ Z ∧ HasCompactSupport Z ∧
            (∀ x, x ∉ wellAnn hn W idx (1 / 2) (17 / 12) → Z x = 0) ∧
            (∀ x, ‖Z x‖ ≤ wellPhiPt hn W idx A B x ^ (n - 1)) ∧
            (∀ x ∈ wellSub hn W idx (3 / 4),
              ‖Z x‖ ≤ (1 / 2) * wellPhiPt hn W idx A B x ^ (n - 1)) ∧
            (∀ x, 4 / 3 < wellRho hn W idx x →
              ‖Z x‖ ≤ (1 / 2) * wellPhiPt hn W idx A B x ^ (n - 1)) ∧
            W.w + calLambda A *
              ((∫ x in Ω ∩ wellAnn hn W idx r_in (4 / 3), wellPhiPt hn W idx A B x ^ n) -
               (∫ x in wellAnn hn W idx r_in 1, wellPhiPt hn W idx A B x ^ n)) +
              calLambda A * (∫ x in symmDiff Ω (wellSub hn W idx 1) ∩
                  wellAnn hn W idx r_in (4 / 3),
                |calSigma (wellRho hn W idx x - 1)| * wellPhiPt hn W idx A B x ^ n) -
              (1 / 4) * B ^ (n - 1) * (volume.real (wellSub hn W idx r_in \ Ω) / C_core) -
              C_out * A ^ (-(1 / 2 : ℝ)) * Real.sqrt A ^ (n - 1) *
                volume.real (Ω ∩ wellAnn hn W idx (4 / 3) (17 / 12)) ≤
            ∫ x in Ω, euclideanDivergence n Z x) ∧
          (∃ Z : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
            ContDiff ℝ ∞ Z ∧ HasCompactSupport Z ∧
            (∀ x, x ∉ wellAnn hn W idx (1 / 2) (17 / 12) → Z x = 0) ∧
            (∀ x, ‖Z x‖ ≤ wellPhiPt hn W idx A B x ^ (n - 1)) ∧
            (∀ x ∈ wellSub hn W idx (3 / 4),
              ‖Z x‖ ≤ (1 / 2) * wellPhiPt hn W idx A B x ^ (n - 1)) ∧
            (∀ x, 4 / 3 < wellRho hn W idx x →
              ‖Z x‖ ≤ (1 / 2) * wellPhiPt hn W idx A B x ^ (n - 1)) ∧
            2 * calLambda A * (∫ x in Ω ∩ wellAnn hn W idx r_in (4 / 3),
                wellPhiPt hn W idx A B x ^ n) -
              C_out * A ^ (-(1 / 2 : ℝ)) * Real.sqrt A ^ (n - 1) *
                volume.real (Ω ∩ wellAnn hn W idx (4 / 3) (17 / 12)) ≤
            ∫ x in Ω, euclideanDivergence n Z x)) := by
 open intervalIntegral in
 let V:=wellA0 W;let U:=wellOmega W;let cS:=calSigma
 let S:=wellSub hn W idx;let An:=wellAnn hn W idx;let R:=wellRho hn W idx
 let E:=wellEta hn W idx;let J:=wellJac W;let D:=euclideanDivergence n;let I:Set ℝ:=Icc (-1) 1
 let vr:=volume.real (α:=EuclideanSpace ℝ (Fin n))
 have aM {f g}:=@wellAngInt_mono n W f g;have aC:=wellAngInt_const W
 have mL {a b:ℝ}:=le_max_left a b;have mR {a b:ℝ}:=le_max_right a b
 have nM {a b:ℝ}:=min_le_left a b;have rM {a b:ℝ}:=min_le_right a b
 have qL {x y}(h:x^2≤y):=Real.le_sqrt_of_sq_le h;have p0 {x:ℝ}(h:0≤x):=abs_of_nonneg h
 have dL {a b c:ℝ}(h:0<b):a/b≤c↔a≤c*b:=div_le_iff₀ h
 have dM (a){b:ℝ}(h:b≠0):=div_mul_cancel₀ a h;have pN {x:ℝ}(h:0≤x)(m:ℕ):=pow_nonneg h m
 have mN {a b:ℝ}(u:0≤a)(v:0≤b):=mul_nonneg u v;have sN {a b:ℝ}(h:a≤b):=sub_nonneg.mpr h
 have aR {a b:ℝ}(h:0≤b):a≤a+b:=le_add_of_nonneg_right h
 have u1 {a b:ℝ}(u:0≤a)(v:b≤1):=mul_le_of_le_one_left u v
 have nG {a b:ℝ}(h:¬a≤b):=(not_le.mp h).le;have oP {x:ℝ}(h:1≤x):=one_pos.trans_le h
 have pL {a b:ℝ}(u:0≤a)(v:a≤b):=pow_le_pow_left₀ u v n
 have l {a b c:ℝ}(u:b≤c)(v:0≤a):=mul_le_mul_of_nonneg_left u v
 have G {a b c:ℝ}(u:a≤b)(v:0≤c):=mul_le_mul_of_nonneg_right u v
 have X:=wellEta_mem_Icc hn W idx;have sM r:=(wellSub_isOpen hn W idx r).measurableSet
 have aS a b:=(wellAnn_isOpen hn W idx a b).measurableSet
 have sB {r}(h:r<2):=wellSub_isBounded hn W idx h.le
 have sS {a b}(h:a≤b):S a⊆S b:=fun _ (u:R _<a)=>u.trans_le h
 have aP:0<V:=wellA0_pos W;have hO:0<U:=wellOmega_pos W;have wp:=W.hw_pos
 have ⟨gS,g0,gA,gP,gN,_,g1,_⟩:=calSigma_props;have ⟨_,_,aT⟩:=c3A W
 have Js:=c3J W;let Vc:=vr (S (3/4));have VP:0<Vc:=c3V hn W idx
 obtain ⟨r5,h5,r8,r7,r9,q0,r3,q7,q1,r2,q4,q3,p9,e7,f6,f7,f1,n3,p3⟩:
  (5/8:ℝ)<21/32∧(1/2:ℝ)<5/8∧(21/32:ℝ)≤11/16∧
  (17/12:ℝ)<3/2∧(17/12:ℝ)<2∧(0:ℝ)<21/32∧(21/32:ℝ)≤3/4∧(3/4:ℝ)≤7/8∧(7/8:ℝ)≤1∧(1:ℝ)≤5/4∧
  (5/4:ℝ)≤4/3∧(4/3:ℝ)≤17/12∧(0:ℝ)≤1/12∧(3/4:ℝ)+1/8≤7/8∧(0:ℝ)<6∧(0:ℝ)<16/7∧(0:ℝ)<1/6∧
  (-3/2:ℝ) < -1∧(1:ℝ)<3/2:= by norm_num
 have q8:=r3.trans q7;have q5:=q1.trans r2;have q6:=q4.trans q3;have q9:=r2.trans q6
 have qJ:=q1.trans q9;have qK:=q8.trans q5;have qI:=q7.trans q1
 have mW {r t}(u:21/32≤r)(v:r≤17/12)(e:t∈I):(r,t)∈Ioo (5/8:ℝ) (3/2)×ˢIoo (-3/2) (3/2):=
  ⟨⟨r5.trans_le u,v.trans_lt r7⟩,n3.trans_le e.1,e.2.trans_lt p3⟩
 obtain ⟨_,bi,_,oI:∀ r ≥ _,calChiIn r=1,mi⟩:=c3P (3/4) (1/8) (by norm_num)
 have oi r (h:7/8≤r):calChiIn r=1:=oI r (e7.trans h)
 obtain ⟨_,bo,zo:∀ r≤5/4,calChiOut r=0,_,mo⟩:=c3P (5/4) (1/12) (by norm_num)
 have ⟨j1,Q,jP,j0,hj⟩:=wellJac_bounds W (r₁:=1/2) (r₂:=3/2) one_half_pos (by norm_num)
 have wJ {r}(u:21/32≤r)(v:r≤17/12){t}(e:t∈I):=hj r ⟨(h5.trans r5).le.trans u,v.trans r7.le⟩ t e
 have ⟨Dc,DP,hR⟩:=c3R hn W idx jP fun r o t e=>(hj r o t e).1
 have ⟨A1,Cv,A0,CP,hm,mM,pc,hN⟩:=c3N hn W jP j0 hj;let ex:ℝ:=1/(n-1:ℕ)
 let m0:=(1/2*V/Q)^ex;let M0:=max 1 ((3*V/j1)^ex);have hM:1≤M0:=mL;have M1:=oP hM
 have m1:M0≤M0+1:=aR zero_le_one;have jQ:=jP.trans_le j0;have n2:1≤n-1:=Nat.le_sub_of_add_le hn
 have n9:=one_le_two.trans hn;have n1:=Nat.sub_add_cancel n9
 have sU {a b}{f:_->ℝ}(u:0<a)(v:a≤b)(w:b<2)(h:IntegrableOn f (S b) volume):
   ∫ x in S b,f x=(∫ x in S a,f x)+∫ x in An a b,f x:= by
  simpa only [univ_inter] using c3U hn W idx u v w .univ (by rwa [univ_inter])
 have iS {T}(hT:T⊆S 2){f:_->ℝ}(hf:Continuous f):IntegrableOn f T volume:=
  (hf.continuousOn.integrableOn_compact (isCompact_closedBall (wellCenter n hn idx) 5)).mono_set
   fun x u=>mem_closedBall.mpr (dist_eq_norm x _▸(wellRho_lt_two_norm hn W idx (hT u)).le)
 have aV {a b}(N:0<a)(y:a≤b)(M:b≤2){f:ℝ × ℝ->ℝ}(hf:ContinuousOn f (Icc a b×ˢI)):
   ∫ x in An a b,f (R x,E x)=∫ r in a..b,wellAngInt W fun t=>f (r,t)*J r t:= by
  rw [integral_of_le y,integral_Ioc_eq_integral_Ioo,← wellAnn_integral_polar hn W idx N y M
   (H:=fun p=>f p*J p.1 p.2) (hf.mul Js.continuous.continuousOn)]
  exact setIntegral_congr_fun (aS a b) fun x h=>
   (mul_div_cancel_right₀ _ (wellJac_pos W (N.trans h.1) (h.2.le.trans M) (X x)).ne').symm
 let k0:=min (κ/2) (1/32*V);have kP:0<k0:=lt_min (half_pos hκ) (mul_pos (by norm_num) aP)
 have kK:k0≤κ/2:=nM;have kV:k0≤1/32*V:=rM
 let Ki:=16/7*(W.w/Vc)*Q;have KP:0<Ki:=mul_pos (mul_pos f7 (div_pos wp VP)) jQ
 have QO:=mul_pos hO jQ;obtain ⟨P,dP,P4,P6,PQ⟩:∃ x,0<x∧x≤1/64∧x≤k0/(6*Ki)∧x≤Vc/(4*(U*Q)):=
  ⟨_,lt_min (by norm_num) (lt_min (div_pos kP (mul_pos f6 KP))
   (div_pos VP (mul_pos four_pos QO))),nM,rM.trans nM,rM.trans rM⟩
 let r1:=3/4-2*P;let Y:=3/4-P;let z:=3/4+P;have d0:r1=3/4-2*P∧Y=3/4-P∧z=3/4+P:=⟨rfl,rfl,rfl⟩
 have z0:11/16<r1:= by linarith only [d0.1,P4]
 have z3:Y<3/4:=sub_lt_self _ dP;have z2:r1≤Y:= by linarith only [d0.1,d0.2.1,dP]
 have z1:=r8.trans z0.le;have z4:3/4≤z:=aR dP.le;have z5:z≤7/8:= by linarith only [d0.2.2,P4]
 have z6:=z0.trans_le z2;have z7:=z5.trans q1;have z9:=z3.le.trans z4;have z8:=z2.trans z9
 have ⟨Cc,cP,cQ⟩:=wellCore_relative_poincare hn W idx (q0.trans_le (z1.trans z2)) z3
 let Ms:=M0/calChiIn z;let Um:=V+Ki;let ci:=Dc*Um/j1+Ki/Q;have UP:=add_pos aP KP
 let v9:=2*V+8/21*Q;have v8:0<v9:=add_pos (mul_pos two_pos aP) (mul_pos (by norm_num) jQ)
 let Cu:=v9/j1;let Co:=Dc*Cu+16/7;let Gr:=M0/m0;let Ko:=Gr^(n-1)*Q/j1
 obtain ⟨Br,b0,b2,b3⟩:∃ x,M0+1≤x∧4*ci*Cc≤x∧2*Um/j1≤x:=⟨_,mL,mL.trans mR,mR.trans mR⟩
 refine ⟨Y,max A1 (max ((M0+1)^2) (max (vr (S 1)*M0^n/W.w) (max (2*Vc*Br^n/W.w)
  (max (4*Ms^n*Q/k0) (max (16*Cv/min k0 V) (max ((4*Ko)^2) ((2*Cu)^2))))))),Cc,Co,z6,z3,
  A0.trans mL,cP,add_pos (mul_pos DP (div_pos v8 jP)) f7,cQ,fun A hA=>?_⟩
 have pM {x y z:ℝ}(h:max x y≤z):=max_le_iff.mp h;have ⟨aA,u⟩:=pM hA;have ⟨a1,u⟩:=pM u
 have ⟨a2,u⟩:=pM u;have ⟨a3,u⟩:=pM u;have ⟨a4,u⟩:=pM u;have ⟨a5,u⟩:=pM u;have ⟨a6,a7⟩:=pM u
 let L:=calLambda A;let k:=Real.sqrt A;have Ap:=oP (A0.trans aA)
 let FP:=wellPhiPt hn W idx A;let WR:=wellPhiRad W A;have As:=Real.sqrt_pos.mpr Ap
 have A7:0<7*A:=mul_pos (by norm_num) Ap;have Lp:0<L:=div_pos (by norm_num) A7
 have AM:=m1.trans (qL a1);have L2:=mN zero_le_two Lp.le;have ⟨mS,kp,n0,cB⟩:=hN aA
 have fk r (o:r∈Icc (7/8:ℝ) (5/4)) b t:WR b r t=wellPhiNeck W A r t:= by
  dsimp [WR];rw [c3E W,wellInvPhi,oi r o.1,zo r o.2]
  simp only [sub_self,sub_zero,one_mul,zero_div,zero_add,add_zero,one_div,inv_inv]
 have lE {x c}(h:16*x≤7*c*A):2*L*x≤c:= by
  rw [show 2*L*x=16*x/(7*A) by dsimp [L,calLambda];ring,dL A7];linarith only [h]
 have nB {r t}(u:3/4<r)(v:r<4/3)(e:t∈I):=(n0 ⟨u.le,v.le⟩ e).2.1
 have rb {b}(d:0<b) r {t}(e:t∈I):=c3B W (r:=r) (t:=t) Ap d fun u v=>hm.trans_le (nB u v e).1
 have hr b {r} t (h:4/3≤r):WR b r t=k:= by
  dsimp [WR,wellPhiRad];rw [if_neg (not_le.mpr ((by norm_num:(3/4:ℝ)<4/3).trans_le h)),if_pos h]
 have mP {b}(d:0<b):=lt_min (lt_min d hm) As
 have lo {b}(d:0<b) r {t}(e:t∈I):min (min b m0) k≤WR b r t:=(rb d r e).2.1 (mP d)
  (fun _=>nM.trans nM) (fun u v=>(nM.trans rM).trans (nB u v e).1) fun _=>rM
 have f0 {b}(d:0<b) r {t}(e:t∈I):0≤WR b r t:=(mP d).le.trans (lo d r e)
 have ub {b}(d:0<b) x (K:R x<1):FP b x^n≤max b M0^n:=pL (f0 d _ (X x))
  ((rb d _ (X x)).2.2 (fun _=>mL) (fun u v=>(nB u v (X x)).2.trans mR)
   fun u=>(not_lt.mpr r2 (u.trans K)).elim)
 have pA:=(dL kP).mp a4;have Sm:=sM 1
 have Sf:volume (S 1) < ⊤:=(sB one_lt_two).measure_lt_top;let Bh:=(W.w*A/Vc)^((1:ℝ)/n)
 have Bn:Bh^n=W.w*A/Vc:=rpow_inv_nat_pow (div_pos (mul_pos wp Ap) VP).le n9
 have B1:1≤Bh:=Real.one_le_rpow ((one_le_div VP).mpr (by
  have h1:1≤Br^n:=one_le_pow₀ ((hM.trans m1).trans b0)
  linarith only [l h1 VP.le,(dL wp).mp a3,VP])) (one_div_nonneg.mpr n.cast_nonneg)
 have fi b (d:0<b):IntegrableOn (fun x=>FP b x^n) (S 1) volume:=
  iS (sS one_lt_two.le) ((c3W hn W idx Ap d mS kp).1.continuous.pow n)
 have sl {b C T}(d:0<b)(hT:MeasurableSet T)(ts:T⊆S 1)(h:∀ x∈T,FP b x^n≤C):=
  c3S hT ((measure_mono ts).trans_lt Sf) ((fi b d).mono_set ts) h
 have ⟨B,BI,Bv⟩:=intermediate_value_Icc (f:=fun b=>∫ x in S 1,FP b x^n) B1
  (continuousOn_of_dominated (bound:=fun _=>max Bh M0^n)
   (fun b u=>(fi b (oP u.1)).aestronglyMeasurable) (fun _ u=>(ae_restrict_mem Sm).mono fun x K=>by
    have d:=oP u.1;dsimp [FP,wellPhiPt];rw [p0 (pN (f0 d (R x) (X x)) n)]
    exact (ub d x K).trans (pL (M1.le.trans mR) (max_le_max u.2 le_rfl)))
   (integrableOn_const (hs:=Sf.ne)) ((ae_restrict_mem Sm).mono fun x _ b u=>by
    have d:=oP u.1;have c:ContinuousAt (wellInvPhi W A · (R x) (E x)) b:=
     ((continuousAt_const.div continuousAt_id d.ne').add continuousAt_const).add continuousAt_const
    simp only [FP,wellPhiPt,c3E W];exact (c.inv₀ (rb d _ (X x)).1.ne').continuousWithinAt.pow n))
  ⟨(sl one_pos Sm Subset.rfl fun x K=>(ub one_pos x K).trans_eq (by rw [max_eq_right hM])).trans
   (((dL wp).mp a2).trans_eq (mul_comm _ _)),by
   refine (le_of_eq ?_).trans (setIntegral_mono_set (fi Bh (oP B1))
    (.of_forall fun x=>pN (f0 (oP B1) _ (X x)) n) (sS qI).eventuallyLE)
   rw [setIntegral_congr_fun (sM (3/4)) fun x (u:R x<_)=>show FP Bh x^n=Bh^n from
    congrArg (·^n) (if_pos u.le),setIntegral_const,smul_eq_mul,Bn,mul_div_cancel₀ _ VP.ne']⟩
 have j:=oP BI.1;have cr:0<calChiIn z:=Real.smoothTransition.pos_of_pos (by linarith only [d0.2.2,
  dP])
 have MP:0<Ms:=div_pos M1 cr;have pS s (i:s∈Icc z (5/4)) t (e:t∈I):WR B s t≤Ms:= by
  have pn:=(n0 ⟨z4.trans i.1,i.2.trans q4⟩ e).2.1
  dsimp [WR];rw [c3E W];refine (inv_anti₀ (div_pos cr M1) ?_).trans_eq (inv_div _ _)
  simp only [wellInvPhi,zo s i.2,sub_zero,mul_one,div_eq_mul_inv,zero_mul,add_zero]
  exact (mul_le_mul (mi i.1) (inv_anti₀ (hm.trans_le pn.1) pn.2) (inv_nonneg.mpr M1.le)
   (bi s).1).trans (le_add_of_nonneg_left (mN (sN (bi s).2) (inv_nonneg.mpr j.le)))
 have Bg:Br≤B:= by
  by_contra g;have s1:=sS z7
  have av a b (N:3/4≤a)(y:a≤b)(M:b≤1):vr (An a b)≤(b-a)*(U*Q):= by
   rw [show vr _=∫ _ in _,(1:ℝ) by rw [setIntegral_const,smul_eq_mul,mul_one],
    aV (f:=fun _=>1) (q0.trans_le (r3.trans N)) y (M.trans one_lt_two.le) continuousOn_const]
   simpa only [one_mul] using c3L y (aT Js.continuous.continuousOn) fun r o=>(aM
    (Js.continuous.comp_continuousOn (Continuous.prodMk_right r).continuousOn) continuousOn_const
    fun t e=>
     (wJ (r3.trans (N.trans o.1)) ((o.2.trans M).trans q9) e).2).trans_eq (aC Q)
  have rv:vr (S z)=Vc+vr (An (3/4) z):= by
   simpa only [vr,setIntegral_const,smul_eq_mul,mul_one] using
    sU (q0.trans_le r3) z4 (z7.trans_lt one_lt_two)
    (integrableOn_const (C:=(1:ℝ)) (hs:=((measure_mono s1).trans_lt Sf).ne))
  have bI:=(sl j (sM z) s1 fun x K=>(ub j x (s1 K)).trans (pL (M1.le.trans mR)
   (max_le (nG g) (m1.trans b0)))).trans (G (show vr (S z)
    ≤ 5/4*Vc by
     have h1:=av (3/4) z le_rfl z4 z7;rw [show z-3/4=P by linarith only [d0.2.2]] at h1
     have h2:=(le_div_iff₀ (mul_pos four_pos QO)).mp PQ;rw [← mul_left_comm 4] at h2
     linarith only [rv,h1,h2])
    (pN (j.le.trans (nG g)) n))
  have mI:=(sl j (aS z 1) (fun _ u=>u.2) fun x ⟨u,w⟩=>pL (f0 j _ (X x))
   (pS (R x) ⟨u.le,w.le.trans r2⟩ _ (X x))).trans
   (G ((av z 1 z4 z7 le_rfl).trans (G (by linarith only [z4]:1-z≤1/4) QO.le)) (pN MP.le n))
  have h1:=((G pA hO.le).trans_eq (mul_assoc _ _ _)).trans (l (show k0*U≤1/32*W.w from
   (G kV hO.le).trans_eq (by dsimp [V,U,wellA0];rw [mul_assoc,dM W.w hO.ne'])) Ap.le)
  rw [show 4*Ms^n*Q*U=16*(1/4*(U*Q)*Ms^n) by ring,mul_left_comm A] at h1
  linarith only [Bv,sU (q0.trans_le (r3.trans z4)) z7 one_lt_two (fi B j),bI,mI,(dL wp).mp a3,
   h1,mul_comm A W.w,mul_pos wp Ap]
 have b1:=b2.trans Bg;have bM:=m1.trans (b0.trans Bg)
 have pB:B≤B^(n-1):=le_self_pow₀ BI.1 (Nat.one_pos.trans_le n2).ne'
 have ⟨Fs,rB⟩:=c3W hn W idx Ap j mS kp
 let F:=FP B;let pr:=WR B;let v r t:=pr r t^n*J r t
 have Fp x:0<F x:=(mP j).trans_le (lo j _ (X x))
 have rA r (o:5/4≤r) t (e:t∈I):pr r t≤k:=(rb j r e).2.2
  (fun u=>(not_lt.mpr q5 (o.trans_lt u)).elim) (fun u v=>(nB u v e).2.trans AM) fun _=>le_rfl
 have nL r (o:r∈Icc (3/4:ℝ) (4/3)) t (e:t∈I): wellANeck W A r t≤pr r t^(n-1)*J r t:= by
  have jp:=jP.trans_le (wJ (r3.trans o.1) (o.2.trans q3) e).1
  have b:=n0 o e;have h:=b.2.1;rw [← dM (wellANeck W A r t) jp.ne',
   ← rpow_inv_nat_pow (div_pos ((mul_pos one_half_pos aP).trans_le b.1) jp).le n2]
  exact G (pow_le_pow_left₀ (hm.trans_le h.1).le ((rb j r e).2.1 (hm.trans_le h.1)
   (fun _=>h.2.trans bM) (fun _ _=>le_rfl) fun _=>h.2.trans AM) _) jp.le
 have LB:2*L*B^n≤Ki/Q:=lE (by
  dsimp [Ki];rw [mul_div_cancel_right₀ _ jQ.ne']
  linarith only [pL j.le BI.2,Bn,show 7*(16/7*(W.w/Vc))*A=16*(W.w*A/Vc) by ring])
 have vc:ContinuousOn (fun p=>v p.1 p.2) (Icc (21/32) (17/12)×ˢI):=
  ((rB.continuousOn.pow n).mul Js.continuous.continuousOn).mono fun _ ⟨u,w⟩=>mW u.1 u.2 w
 have vS {a b}(N:21/32≤a)(M:b≤17/12) t (e:t∈I):ContinuousOn (v · t) (Icc a b):=
  vc.comp (Continuous.prodMk_left t).continuousOn fun _ ⟨u,w⟩=>⟨⟨N.trans u,w.trans M⟩,e⟩
 have vn s (u:21/32≤s)(w:s≤17/12) t (e:t∈I):=mN (pN (f0 j s e) n) (jP.trans_le (wJ u w e).1).le
 have vD {s M1}(u:21/32≤s)(w:s≤17/12){t}(e:t∈I)(h:pr s t≤M1):v s t≤M1^n*Q:=
  mul_le_mul (pL (f0 j s e) h) (wJ u w e).2 (jP.trans_le (wJ u w e).1).le
   (pN ((f0 j s e).trans h) n)
 have vb {a b M1}(N:21/32≤a)(y:a≤b)(M:b≤17/12)
   (h:∀ s∈Icc a b,∀ t∈I,v s t≤M1):(∀ t∈I,∫ s in a..b,v s t≤(b-a)*M1) ∧
   ∫ s in a..b,wellAngInt W (v s)≤(b-a)*(U*M1):=⟨fun t e=>c3L y (vS N M t e)
   fun s i=>h s i t e,c3L y ((aT vc).mono (Icc_subset_Icc N M)) fun s i=>
    (aM (vc.comp (Continuous.prodMk_right s).continuousOn fun _ e=>⟨⟨N.trans i.1,i.2.trans M⟩,e⟩)
     continuousOn_const (h s i)).trans_eq (aC M1)⟩
 have vI s (i:s∈Icc (21/32:ℝ) (7/8)) t (e:t∈I):v s t≤B^n*Q:=vD i.1 (i.2.trans qJ) e ((rb j s e).2.2
  (fun _=>le_rfl) (fun u v=>(nB u v e).2.trans bM) fun u=>(not_lt.mpr q5 (u.trans_le i.2)).elim)
 have vP s (i:s∈Icc z (7/8)) t (e:t∈I):v s t≤Ms^n*Q:=
  vD (r3.trans (z4.trans i.1)) (i.2.trans qJ) e (pS s ⟨i.1,i.2.trans q5⟩ t e)
 have kL:2*L*(B^n*Q)≤Ki:= by rw [← mul_assoc];exact (G LB jQ.le).trans_eq (dM Ki jQ.ne')
 have p1:2*L*(3*P*(B^n*Q))≤k0/2:= by
  have u:=(le_div_iff₀ (mul_pos f6 KP)).mp P6;rw [← mul_left_comm 6] at u
  rw [mul_assoc 3,mul_left_comm (2*L),mul_left_comm (2*L)];linarith only [l kL dP.le,u]
 have p2:2*L*((7/8-z)*(Ms^n*Q))≤k0/2:=(l (G (by linarith only [z4] : 7/8-z≤1/8)
  (mN (pN MP.le n) jQ.le)) L2).trans (lE (by linarith only [pA,mul_comm A k0,mul_pos kP Ap]))
 have i7 r (o:r∈Icc r1 (7/8)) t (e:t∈I):2*L * ∫ s in r..(7/8),v s t≤k0:= by
  have c:=vS z1 qJ t e;have e1:=congrArg (2*L * ·) ((c3D o.1 o.2 c).symm.trans (c3D z8 z5 c))
  have h1:=(vb z1 z8 (z7.trans q9) fun s h=>vI s ⟨z1.trans h.1,h.2.trans z5⟩).1 t e
  rw [mul_add,mul_add] at e1;rw [show z-r1=3*P by linarith only [d0.1,d0.2.2]] at h1
  linarith only [p1,p2,e1,l h1 L2,l ((vb (z1.trans z8) z5 qJ vP).1 t e) L2,
   mN L2 (integral_nonneg (μ:=volume) o.1 fun s h=>
    vn s (z1.trans h.1) ((h.2.trans o.2).trans qJ) t e)]
 have LC:L*Cv≤1/12*min k0 V:= by
  have m:=lt_min kP aP;linarith only [lE (x:=Cv) (c:=1/6*min k0 V)
   (by linarith only [(dL m).mp a5,mul_comm A (min k0 V),mN m.le Ap.le])]
 have LV:=LC.trans (l rM p9)
 have vK s (i:s∈Icc (7/8:ℝ) (5/4)) t (e:t∈I):v s t≤Cv:= by
  dsimp [v,pr];rw [fk s i B t];exact (cB s i t e).1
 have nI {a b}(N:7/8≤a)(y:a≤b)(M:b≤5/4) t (e:t∈I):2*L * ∫ s in a..b,v s t≤(b-a)*(1/6*min k0 V):=
  ((l ((vb (q8.trans N) y (M.trans q6) fun s h=>vK s ⟨N.trans h.1,h.2.trans M⟩).1 t e) L2).trans_eq
   (by rw [mul_left_comm (2*L),mul_assoc 2])).trans (l (by linarith only [LC]:2*(L*Cv)≤_) (sN y))
 have aI {a b}(N:21/32≤a)(y:a≤b)(M:b≤5/4):∫ x in An a b,F x^n =
  ∫ s in a..b,wellAngInt W (v s):=aV (q0.trans_le N) y ((M.trans q6).trans r9.le)
  (f:=fun p=>pr p.1 p.2^n) ((rB.continuousOn.pow n).mono fun _ ⟨u,w⟩=>
   mW (N.trans u.1) ((u.2.trans M).trans q6) w)
 let A2:=A^(-(1/2:ℝ));have nH:A2=k⁻¹:= by dsimp [A2];rw [Real.rpow_neg Ap.le,← Real.sqrt_eq_rpow]
 let sK:=A2*k^(n-1);have LA:L*k^n=8/7*sK:= by
  have:=As.ne';dsimp [L,calLambda,sK];rw [nH,← n1,pow_succ',n1,← Real.mul_self_sqrt Ap.le]
  dsimp [k];field_simp
 have i5 r (o:r∈Icc (5/4:ℝ) (4/3)) t (e:t∈I):
   2*L * ∫ s in (5/4)..r,v s t≤1/20*(pr r t^(n-1)*J r t):= by
  have G0:0<Gr:=div_pos M1 hm;have K0:=div_nonneg (mN (pN G0.le (n-1)) jQ.le) jP.le
  have jr:=(wJ (qK.trans o.1) (o.2.trans q3) e).1;let xr:=pr r t^(n-1)*J r t
  have r0:=pN (f0 j r e) (n-1);have x0:=mN r0 (jP.trans_le jr).le
  have hi:=(c3L o.1 (vS qK (o.2.trans q3) t e) (C:=k*(Ko*xr)) fun s ⟨s1,s2⟩=>by
   have ns:=(n0 ⟨(q7.trans q5).trans s1,s2.trans o.2⟩ e).2.1
   have il:wellInvPhi W A B r t≤Gr*wellInvPhi W A B s t:= by
    rw [wellInvPhi,wellInvPhi,oi s (q5.trans s1),oi r (q5.trans o.1)]
    simp only [sub_self,one_mul,div_eq_mul_inv,zero_mul,zero_add];rw [mul_add,mul_left_comm Gr]
    have h:=add_le_add_left (l (inv_anti₀ hm (mM.trans AM)) (sN (mo s2))) (c3T (5/4) (1/12) s*k⁻¹)
    rw [← add_mul,sub_add_cancel] at h;refine (add_le_add
     (l (inv_anti₀ hm (n0 ⟨(q7.trans q5).trans o.1,o.2⟩ e).2.1.1) (sN (bo r).2)) h).trans ?_
    rw [← add_assoc,← add_mul,sub_add_sub_cancel];exact add_le_add (l (show m0⁻¹≤_ by
     rw [show m0⁻¹=Gr*M0⁻¹ by dsimp [Gr];rw [div_eq_mul_inv,mul_right_comm,mul_inv_cancel₀ M1.ne',
      one_mul]];exact l (inv_anti₀ (hm.trans_le ns.1) ns.2) G0.le) (sN (bo s).2))
     (le_mul_of_one_le_left (mN (bo s).1 (inv_nonneg.mpr As.le)) ((one_le_div hm).mpr mM))
   have pl:pr s t≤Gr*pr r t:= by
    dsimp [pr,WR];simpa only [c3E W,mul_inv_rev,mul_left_comm Gr,mul_inv_cancel₀ G0.ne',mul_one]
     using l (inv_anti₀ (rb j r e).1 il) G0.le
   dsimp [v];rw [← n1,pow_succ',mul_assoc];have f1:=f0 j s e
   have js:=wJ (qK.trans s1) ((s2.trans o.2).trans q3) e;have jp:=(jP.trans_le js.1).le
   refine mul_le_mul (rA s s1 t e) ((mul_le_mul (pow_le_pow_left₀ f1 pl _) js.2 jp
    (pN (mN G0.le (f0 j r e)) _)).trans ?_) (mN (pN f1 _) jp) As.le
   rw [mul_pow,mul_right_comm,← dM (Gr^(n-1)*Q) jP.ne',mul_right_comm Ko j1]
   exact (l jr (mN K0 r0)).trans_eq (mul_assoc _ _ _)).trans
   (G (by linarith only [o.2] : r-5/4≤1/12) (mN As.le (mN K0 x0)))
  exact ((l hi L2).trans_eq (by dsimp [xr];ring)).trans (G (lE (x:=1/12*(k*Ko)) (by
   have u:=l (qL a6) As.le;rw [mul_left_comm k] at u
   linarith only [u,Real.mul_self_sqrt Ap.le,Ap])) x0)
 have q2 {q:ℝ->ℝ}(hq:ContDiff ℝ ∞ q)(qb:∀ s∈Icc (5/8:ℝ) (3/2),q s∈Icc 0 2)
   {a b}(N:21/32≤a)(y:a≤b)(M:b≤17/12) t (e:t∈I):
   L * ∫ s in a..b,q s*v s t∈Icc 0 (2*L * ∫ s in a..b,v s t):= by
  have m {s}(h:s∈Icc a b):q s∈Icc 0 2∧0≤v s t:=have u:=N.trans h.1;have w:=h.2.trans M
   ⟨qb s ⟨r5.le.trans u,w.trans r7.le⟩,vn s u w t e⟩
  refine ⟨mN Lp.le (integral_nonneg y fun _ h=>mN (m h).1.1 (m h).2),?_⟩
  have c:=(vS N M t e).mono (uIcc_of_le y).subset
  have hi:=integral_mono_on (μ:=volume) y (hq.continuous.continuousOn.mul c).intervalIntegrable
   (c.intervalIntegrable.const_mul 2) fun _ h=>G (m h).1.2 (m h).2
  rw [intervalIntegral.integral_const_mul] at hi
  exact (l hi Lp.le).trans_eq (by rw [← mul_assoc,mul_comm L])
 have k1:1≤sK:= by
  dsimp [sK];rw [nH,← Nat.sub_add_cancel n2,pow_succ',inv_mul_cancel_left₀ As.ne']
  exact one_le_pow₀ (Real.one_le_sqrt.mpr (A0.trans aA))
 let Cm:=v9*sK;let pQ s:=1+cS (s-1)
 have t1:ContDiff ℝ ∞ pQ:=contDiff_const.add (gS.comp (contDiff_id.sub contDiff_const))
 have y1 s (i:s∈Icc (5/8:ℝ) (3/2)):pQ s∈Icc 0 2:=
  (g1 _ (abs_le.mpr ⟨by linarith only [i.1],by linarith only [i.2]⟩)).imp le_of_lt id
 have ⟨sQ,bq,zq,oq,_⟩:=c3P r1 P dP;let qZ s:=2*c3T r1 P s
 have t0:ContDiff ℝ ∞ qZ:=contDiff_const.mul sQ
 have y0 s:qZ s∈Icc 0 2:=⟨mN zero_le_two (bq s).1,mul_le_of_le_one_right zero_le_two (bq s).2⟩
 have uB r (o:r∈Icc (21/32:ℝ) (5/4)) t (e:t∈I): L * ∫ s in r1..r,qZ s*v s t∈Icc 0 (1/4*V):=
  if g:r≤r1 then by
   rw [(integral_congr (g:=fun _=>0) fun s h=>by
    rw [uIcc_of_ge g] at h;simp only [qZ,zq s h.2,mul_zero,zero_mul]).trans integral_zero,mul_zero]
   exact ⟨le_rfl,mN (by norm_num) aP.le⟩
  else by
   have c:=vS z1 q6 t e;have g':=nG g;have b:=q2 t0 (fun s _=>y0 s) z1 g' (o.2.trans q6) t e
   have e1:=congrArg (2*L * ·) ((c3D g' o.2 c).symm.trans (c3D (z8.trans z5) q5 c))
   rw [mul_add,mul_add] at e1;exact ⟨b.1,b.2.trans ((aR (mN L2 (integral_nonneg o.2 fun s h=>
    vn s (o.1.trans h.1) (h.2.trans q6) t e))).trans ((e1.trans_le (add_le_add
    (i7 r1 ⟨le_rfl,z8.trans z5⟩ t e) (nI le_rfl q5 le_rfl t e))).trans
    ((add_le_add kV (l (l rM f1.le) (sN q5))).trans (by linarith only [aP]))))⟩
 let Am:=An Y (4/3);have mA:=aS Y (4/3);have Km:=sM Y
 refine ⟨B,j,Fs,Fp,⟨_,_,mP j,rM.trans mR,fun x=>⟨lo j _ (X x),
  (rb j _ (X x)).2.2 (fun _=>mL.trans mL) (fun u v=>(nB u v (X x)).2.trans (mR.trans mL))
   fun _=>mR⟩⟩,fun _ h=>if_pos h,fun _=>hr B _,Bv,by
   have wc:=(aT vc).mono (Icc_subset_Icc (z1.trans z2) q9);dsimp at wc
   rw [aI (z1.trans z2) (z9.trans z7) r2,c3D (z9.trans z5) q1 wc,
    c3D z9 z5 (wc.mono (Icc_subset_Icc le_rfl q1))]
   have h1:=(vb (z1.trans z2) z9 (z7.trans q9) fun s h=>
    vI s ⟨(z1.trans z2).trans h.1,h.2.trans z5⟩).2
   rw [show z-Y=2*P by linarith only [d0.2.1,d0.2.2]] at h1
   have h2:=(l (add_le_add (add_le_add h1 (vb (z1.trans z8) z5 qJ vP).2)
    (vb q8 q1 q9 fun s h=>vK s ⟨h.1,h.2.trans r2⟩).2) Lp.le).trans_eq
    (show _=1/3*(2*L*(3*P*(B^n*Q))*U)+1/2*(2*L*((7/8-z)*(Ms^n*Q))*U)+1/8*(L*Cv*U) by ring)
   linarith only [h2,G p1 hO.le,G p2 hO.le,G (LC.trans (l nM p9)) hO.le,G kK hO.le,mul_pos hκ hO],
  by have u:=b1;dsimp [ci] at u;rw [mul_add,add_mul,mul_assoc 4 (Ki/Q)] at u
     linarith only [G LB cP.le,u,pB,mul_pos (div_pos (mul_pos DP UP) jP) cP],
  fun r o=>⟨fk r o B,fun t e=>(n0 ⟨q7.trans o.1,o.2.trans q4⟩ e).1⟩,
  c3K W Ap CP.le pc (vc.mono fun _ ⟨u,w⟩=>⟨⟨q8.trans u.1,u.2.trans q6⟩,w⟩)
   (fun r o t e=>by dsimp [v,pr];rw [fk r o B t];exact (cB r o t e).2)
   LV Bv fun r o=>by
   have w:=(o.2.trans_le q6).trans r9
   rw [sU (f:=fun x=>F x^n) (q0.trans_le q8) o.1.le w (iS (sS w.le) (Fs.continuous.pow n)),
    aI q8 o.1.le o.2.le],fun O mO=>?_⟩
 let fn x:=pr (R x) (E x)^n;let lh (bl:Bool):=if bl then W.w+L*((∫ x in O∩Am,fn x) -
  ∫ x in An Y 1,fn x)+L*(∫ x in symmDiff O (S 1)∩Am,|cS (R x-1)| * fn x) -
  1/4*B^(n-1)*(vr (S Y \ O)/Cc) else 2*L * ∫ x in O∩Am,fn x
 let fp x:=F x^(n-1);have mk (bl:Bool):∃ Z,ContDiff ℝ ∞ Z∧HasCompactSupport Z ∧
  (∀ x,x ∉ An (1/2) (17/12)->Z x=0)∧(∀ x,‖Z x‖≤fp x) ∧
  (∀ x∈S (3/4),‖Z x‖≤1/2*fp x)∧(∀ x,4/3<R x->‖Z x‖≤1/2*fp x) ∧
  lh bl-Co*A2*k^(n-1)*vr (O∩An (4/3) (17/12))≤∫ x in O,D Z x:=?_
 · exact ⟨mk true,mk false⟩
 let r0:=if bl then 1 else r1;let u0:=if bl then V else 0;let q:=if bl then pQ else qZ
 have qs:ContDiff ℝ ∞ q:= by cases bl;exacts [t0,t1]
 have qb s (i:s∈Icc (5/8:ℝ) (3/2)):q s∈Icc 0 2:= by cases bl;exacts [y0 s,y1 s i]
 have o0:r0∈Ioc (11/16) 1:= by cases bl;exacts [⟨z0,z8.trans z7⟩,⟨by dsimp [r0];norm_num,le_rfl⟩]
 let H r t:=u0+L * ∫ s in r0..r,q s*v s t;have ui r (o:r∈Icc (21/32:ℝ) (7/8)) t (e:t∈I):
   |H r t| ≤ if Y≤r then V else Um:= by
  cases bl
  · have p:=uB r ⟨o.1,o.2.trans q5⟩ t e;dsimp [H,u0,r0,q];rw [zero_add,p0 p.1]
    have v4:=p.2.trans (u1 aP.le (by norm_num));split_ifs;exacts [v4,v4.trans (aR KP.le)]
  · dsimp [H,u0,r0,q];rw [integral_symm r,mul_neg]
    have b:=q2 t1 y1 (b:=1) o.1 (o.2.trans q1) q9 t e;rw [c3D o.2 q1 (vS o.1 q9 t e),mul_add] at b
    have ni:=nI le_rfl q1 r2 t e;split_ifs with g
    · rw [p0 (by
       linarith only [b.2,i7 r ⟨z2.trans g,o.2⟩ t e,ni,kV,(rM:min k0 V≤V),aP])]
      exact add_le_of_nonpos_right (neg_nonpos.mpr b.1)
    · have rl:=nG g;rw [c3D rl (z9.trans z5) (vS o.1 qJ t e),mul_add] at b
      have hk:2*L * ∫ s in r..Y,v s t≤Ki:=(l (((vb o.1 rl (z3.le.trans (qI.trans q9)) fun s h=>
       vI s ⟨o.1.trans h.1,h.2.trans (z9.trans z5)⟩).1 t e).trans
       (G (by linarith only [z3,o.1] : Y-r≤1) (mN (pN j.le n) jQ.le))) L2).trans
       (by rw [one_mul];exact kL)
      dsimp [Um];exact abs_le.mpr ⟨by
       linarith only [b.2,hk,i7 Y ⟨z2,z9.trans z5⟩ t e,ni,kV,(rM:min k0 V≤V),aP],
       add_le_add_right ((neg_nonpos.mpr b.1).trans KP.le) V⟩
 have uM r o t e:=(ui r o t e).trans (by split_ifs;exacts [aR KP.le,le_rfl])
 have u5 t (e:t∈I):H (5/4) t∈Icc 0 (17/16*V):= by
  cases bl
  · have p:=uB (5/4) ⟨qK,le_rfl⟩ t e;dsimp [H,u0,r0,q];rw [zero_add]
    exact ⟨p.1,p.2.trans (G (by norm_num) aP.le)⟩
  · have b:=q2 t1 y1 (q8.trans q1) r2 q6 t e;dsimp [H,u0,r0,q];exact ⟨add_nonneg aP.le b.1,
     by linarith only [b.2,nI q1 r2 le_rfl t e,(rM:min k0 V≤V),aP]⟩
 have bo r (o:r∈Icc (4/3:ℝ) (17/12)) t (e:t∈I): |H r t| ≤ Cm:= by
  have r5:=q4.trans o.1;dsimp [H]
  rw [c3D (f:=fun s=>q s*v s t) (b:=5/4) (o0.2.trans r2) r5 (qs.continuous.continuousOn.mul
   (vS (r8.trans o0.1.le) o.2 t e)),mul_add,← add_assoc]
  have b:=q2 qs qb qK r5 o.2 t e;have ob:2*L * ∫ s in (5/4)..r,v s t≤8/21*Q*sK:=(l (((vb qK r5 o.2
   fun s h t e=>vD (qK.trans h.1) (h.2.trans o.2) e
    (rA s h.1 t e)).1 t e).trans (G (by linarith only [o.2] : r-5/4≤1/6)
    (mN (pN As.le n) jQ.le))) L2).trans_eq
   (by rw [show 2*L*(1/6*(k^n*Q))=1/3*Q*(L*k^n) by ring,LA];ring)
  rw [p0 (add_nonneg (u5 t e).1 b.1)];dsimp [Cm,v9];rw [add_mul,mul_assoc 2]
  linarith only [(u5 t e).2,b.2,ob,l k1 aP.le,aP]
 have ⟨Z,Zs,Zc,Z0,Z1,Z2,Z3,zi,sp,Zm,dn,cL⟩:=hR (p:=fun x=>pr x.1 x.2) (u:=u0) z6 z3 Lp
  o0 rB (fun x=>(Fp x).le) qs qb fun r h t e=>by
   have jr:=(wJ h.1.le h.2.le e).1;change |H r t| ≤ _
   split_ifs with m
   · rw [one_mul];rcases le_or_gt r (7/8) with g1|g1
     · refine (ui r ⟨h.1.le,g1⟩ t e).trans ?_;rw [if_pos (z3.le.trans m.1)]
       exact ((n0 m e).2.2.1 g1).trans (nL r m t e)
     rcases le_or_gt r (5/4) with g2|g2
     · refine le_trans ?_ (nL r m t e);cases bl
       · have p:=uB r ⟨h.1.le,g2⟩ t e;dsimp [H,u0,r0,q];rw [zero_add,p0 p.1]
         linarith only [p.2,(n0 m e).1,aP]
       · dsimp [H,u0,r0,q];have sb:=uIcc_subset_Icc ⟨q1,r2⟩ ⟨g1.le,g2⟩
         let v0:=V*wellPsi0 W t;have rm:=c3I (f:=fun s=>pQ s*v s t) (c:=v0) (add_pos CP CP).le
          (t1.continuous.continuousOn.mul ((vS q8 q6 t e).mono sb)) fun s i=>by
           have si:=sb i
           have sa : |cS (s-1)| ≤ |s-1|:=(gA _).trans (by
            rw [← sq_abs,sq];exact u1 (abs_nonneg _)
             (abs_le.mpr ⟨by linarith only [si.1],by linarith only [si.2]⟩))
           dsimp [pQ];rw [add_mul,one_mul,add_sub_right_comm]
           have b2:=(cB s si t e).2;dsimp at b2;rw [← fk s si B t] at b2
           refine (abs_add_le _ _).trans ?_;rw [abs_mul,p0 (vn s (q8.trans si.1) (si.2.trans q6) t
            e),add_mul,mul_comm |cS _|]
           linarith only [b2,mul_le_mul (vK s si t e) sa (abs_nonneg _) CP.le]
         rw [p0 ((le_total 1 r).elim
          (fun w=>add_nonneg aP.le (q2 t1 y1 (q8.trans q1) w (g2.trans q6) t e).1) fun w=>by
          rw [integral_symm r,mul_neg];linarith only [(q2 t1 y1 (q8.trans g1.le) w q9 t e).2,
            (nI g1.le w r2 t e).trans ((u1 (mul_pos f1 (lt_min kP aP)).le
             (by linarith only [g1])).trans (l rM f1.le)),aP])]
         have s2:=sq_nonneg (r-1);have h:=G LV s2
         have rb:=((l ((le_abs_self _).trans rm) Lp.le).trans_eq (by ring)).trans (add_le_add h h)
         rw [mul_sub,show L*(v0*(r-1))=V*(L*wellPsi0 W t*(r-1)) by dsimp [v0];ring,
          mul_assoc (1/12:ℝ)] at rb
         dsimp [wellANeck];rw [mul_add,mul_add,mul_one,mul_left_comm V 4]
         linarith only [rb,mN aP.le s2]
     · dsimp [H];rw [c3D (f:=fun s=>q s*v s t) (b:=5/4) (o0.2.trans r2) g2.le
        (qs.continuous.continuousOn.mul (vS (r8.trans o0.1.le) (m.2.trans q3) t e)),
        mul_add,← add_assoc]
       have b:=q2 qs qb qK g2.le (m.2.trans q3) t e;rw [p0 (add_nonneg (u5 t e).1 b.1)]
       linarith only [(u5 t e).2,b.2,i5 r ⟨g2.le,m.2⟩ t e,(n0 m e).2.2.2 g2.le,nL r m t e,aP]
   · rcases not_and_or.mp m with g|g
     · rw [show pr r t=B from if_pos (nG g)];linarith only
        [uM r ⟨h.1.le,(nG g).trans q7⟩ t e,(dL jP).mp ((b3.trans Bg).trans pB),l jr (pN j.le (n-1))]
     · have g':=nG g;have mP:2*Cm/j1≤k^(n-1):= by
        dsimp [Cm,Cu,sK];rw [← mul_assoc,mul_div_right_comm,mul_div_assoc,← mul_assoc]
        exact u1 (pN As.le _) (by rw [nH,← div_eq_mul_inv,div_le_one As];exact qL a7)
       rw [show pr r t=k from hr B t g']
       linarith only [bo r ⟨g',h.2.le⟩ t e,(dL jP).mp mP,l jr (pN As.le (n-1))]
 have oL:=c3S (mO.inter (aS _ _)) ((sB r9).subset
  fun _ u=>u.2.2).measure_lt_top zi.neg.integrableOn (C:=Co*A2*k^(n-1)) fun x ⟨_,u,w⟩=>
  (neg_le_abs _).trans ((cL (mN v8.le (zero_le_one.trans k1)) w
   fun _=>bo (R x) ⟨u.le,w.le⟩ _ (X x)).trans_eq
   (by dsimp;rw [show pr (R x) (E x)=k from hr B _ u.le,mul_assoc,LA];dsimp [Cm,Co,Cu,v9,sK];ring))
 dsimp at oL;rw [MeasureTheory.integral_neg,mul_comm (vr _)] at oL;refine ⟨Z,Zs,Zc,Z0,Z1,Z2,Z3,?_⟩
 have eO:=sp O mO;dsimp at eO;cases bl
 · dsimp [lh];rw [eO,setIntegral_congr_fun (mO.inter mA) fun x h=>show q (R x)*fn x=2*fn x by
    dsimp [q,qZ];rw [oq (R x) (by linarith only [d0.1,d0.2.1,h.2.1]),mul_one],
    MeasureTheory.integral_const_mul,← mul_assoc,mul_comm L 2]
   linarith only [oL,setIntegral_nonneg (μ:=volume) (mO.inter Km) fun _ h=>
    dn rfl (fun s i=>mul_eq_zero_of_right 2 (zq s i)) _ h.2]
 · have s1:=sp (S 1) Sm;have fc:=Fs.continuous.pow n;let sf x:=cS (R x-1)*fn x
   have gm {T}: IntegrableOn sf (T∩Am) volume:=iS (fun _ h=>h.2.2.trans (q3.trans_lt r9))
    ((gS.continuous.comp ((wellRho_continuous hn W idx).sub continuous_const)).mul fc)
   have eA:S 1∩Am=An Y 1:=ext fun _=>⟨fun ⟨u,w,_⟩=>⟨w,u⟩,fun ⟨u,w⟩=>⟨w,u,w.trans_le (r2.trans q4)⟩⟩
   have me {T}: ∫ x in T∩Am,q (R x)*fn x=(∫ x in T∩Am,fn x)+∫ x in T∩Am,sf x:= by
    simp_rw [show ∀ x,q (R x)*fn x=fn x+sf x from fun _=>by dsimp [q,pQ,sf];rw [add_mul,one_mul]]
    exact integral_add (iS (fun _ h=>h.2.2.trans (q3.trans_lt r9)) fc) gm
   dsimp at s1;rw [Zm rfl rfl,me,mul_add,eA,inter_eq_right.mpr (sS (z3.le.trans qI)),
    eq_empty_iff_forall_notMem.mpr fun x (h:x∈S 1∩An (4/3) _)=>not_lt.mpr (r2.trans q4)
     (h.2.1.trans h.1),setIntegral_empty,add_zero] at s1
   have Kd:(∫ x in S Y,D Z x)-(∫ x in O∩S Y,D Z x)≤1/4*B^(n-1)*(vr (S Y \ O)/Cc):= by
    rw [← setIntegral_sdiff (mO.inter Km) zi.integrableOn inter_subset_right,
     sdiff_inter_self_eq_sdiff]
    refine ((c3S (Km.diff mO) ((sB (z3.trans (qI.trans_lt one_lt_two))).subset
     sdiff_subset).measure_lt_top
     zi.integrableOn (C:=ci) fun x ⟨(K:R x<Y),_⟩=>(le_abs_self _).trans
      ((cL UP.le ((K.trans z3).trans_le (qI.trans q9)) fun h=>
       uM _ ⟨h.le,(K.trans z3).le.trans q7⟩ _ (X x)).trans
      (by dsimp;rw [show pr (R x) (E x)=B from if_pos (K.trans z3).le];exact add_le_add_right LB _))
     ).trans (l ((le_div_iff₀ cP).mpr (show ci*Cc≤1/4*B^(n-1) by linarith only [b1,pB]))
      ENNReal.toReal_nonneg)).trans_eq (by ring)
   have lS:=congrArg (L * ·) (c3G mO Sm mA (fun _=>gm) fun x=>⟨fun (s:R x<1)=>abs_of_neg
    (gN _ (sub_neg.mpr s)),fun s=>p0 ((eq_or_lt_of_le (not_lt.mp s)).elim
     (fun h=>by rw [← h,sub_self];exact g0.ge) fun u=>(gP _ (sub_pos.mpr u)).le)⟩)
   rw [eA,mul_sub] at lS;rw [me,mul_add] at eO
   dsimp [lh];rw [mul_sub];linarith only [s1,eO,oL,Kd,lS]

private abbrev mwE (n : ℕ) := EuclideanSpace ℝ (Fin n)
private lemma mw_disj {n m : ℕ} (hn : 2 ≤ n) (W : Fin m → WellSpec n) {i j : Fin m} (h : i ≠ j) :
  Disjoint (wellSub hn (W i) i.1 2) (wellSub hn (W j) j.1 2) := wellSub_disjoint hn (W i) (W j)
  (Fin.val_ne_of_ne h) le_rfl le_rfl
private lemma mw_oth {n m : ℕ} (hn : 2 ≤ n) (W : Fin m → WellSpec n) {i j : Fin m} (h : j ≠ i) {x :
  mwE n} (hx : wellRho hn (W i) i.1 x < 2) : 2 ≤ wellRho hn (W j) j.1 x := not_lt.mp fun g =>
  disjoint_left.mp (mw_disj hn W h.symm) hx g
private lemma mw_eo {n m : ℕ} (hn : 2 ≤ n) (W : Fin m → WellSpec n) (r : ℝ) : IsOpen {x : mwE n | ∀
  i : Fin m, r < wellRho hn (W i) i.1 x} := by
  simpa only [Set.ofPred_forall] using isOpen_iInter_of_finite fun i => isOpen_lt continuous_const
    (wellRho_continuous hn (W i) i.1)
private lemma mw_cs0 {α β : Type*} [TopologicalSpace α] [T2Space α] [Zero β] {K : Set α}
  (hK : IsCompact K) {f : α → β} (h : ∀ x ∉ K, f x = 0) : HasCompactSupport f :=
  HasCompactSupport.of_support_subset_isCompact hK fun x hx => by_contra fun g => hx (h x g)
private lemma mw_csf {n : ℕ} {β : Type*} [NormedAddCommGroup β] [NormedSpace ℝ β]
    {f : EuclideanSpace ℝ (Fin n) → β} (hf : HasCompactSupport f) :
    HasCompactSupport fun x => fderiv ℝ f x := mw_cs0 hf.isCompact fun x h => by
  have e : f =ᶠ[nhds x] 0 := Filter.mem_of_superset ((isClosed_tsupport f).isOpen_compl.mem_nhds h)
    fun _ => image_eq_zero_of_notMem_tsupport
  simp [e.fderiv_eq]
private lemma mw_di {n : ℕ} {Z : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hZ : ContDiff ℝ ∞ Z) (hcs : HasCompactSupport Z) : Integrable (euclideanDivergence n Z) :=
  (continuous_finsetSum _ fun k _ => (EuclideanSpace.proj k).continuous.comp
    (((ContinuousLinearMap.apply ℝ _ (EuclideanSpace.single k 1)).continuous).comp
      (hZ.continuous_fderiv (by simp)))).integrable_of_hasCompactSupport
    (mw_cs0 (mw_csf hcs).isCompact fun x h => by
      simp [image_eq_zero_of_notMem_tsupport (f := fderiv ℝ Z) h])
private lemma mw_cl {n m : ℕ} (hn : 2 ≤ n) (W : Fin m → WellSpec n) (S : Finset (Fin m)) (hS :
  S.Nonempty) : IsCompactEmbeddedHypersurface n (⋃ i ∈ S, wellSurf hn (W i) i.1 1) ∧
  IsBoundedComplementRegion n (⋃ i ∈ S, wellSurf hn (W i) i.1 1) (⋃ i ∈ S, wellSub hn (W i) i.1 1) ∧
  (⋃ i ∈ S, wellSub hn (W i) i.1 1) = interior (closure (⋃ i ∈ S, wellSub hn (W i) i.1 1)) := by
  let PS := ⋃ i ∈ S, wellSurf hn (W i) i.1 1; let ΩS := ⋃ i ∈ S, wellSub hn (W i) i.1 1
  obtain ⟨i₀, hi₀⟩ := hS; obtain ⟨x₀, hx₀⟩ := (wellSurf_isHypersurface_and_connected hn (W i₀) i₀.1
    one_pos one_lt_two).1.1
  have hPh : IsCompactEmbeddedHypersurface n PS := by
    refine ⟨⟨x₀, mem_biUnion hi₀ hx₀⟩, S.isCompact_biUnion fun i _ =>
      (wellSurf_isHypersurface_and_connected hn (W i) i.1 one_pos one_lt_two).1.2.1, fun x hx => ?_⟩
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hx; obtain ⟨U, f, hUo, hxU, hfc, hfd, hUP⟩ :=
      (wellSurf_isHypersurface_and_connected hn (W i) i.1 one_pos one_lt_two).1.2.2 x hxi
    refine ⟨U ∩ wellSub hn (W i) i.1 2, f, hUo.inter (wellSub_isOpen hn (W i) i.1 2), ⟨hxU, show
      wellRho _ _ _ x < 2 by linarith [show wellRho _ _ _ x = 1 from hxi]⟩, hfc.mono
      inter_subset_left, hfd, Set.ext fun y => ⟨fun ⟨⟨hyU, hy2⟩, hyP⟩ => ?_, fun ⟨⟨hyU, hy2⟩, hfy⟩
      => ⟨⟨hyU, hy2⟩, mem_biUnion hi (show y ∈ U ∩ wellSurf hn (W i) i.1 1 from hUP.symm ▸ ⟨hyU,
      hfy⟩).2⟩⟩⟩
    obtain ⟨j, _, hyj⟩ := mem_iUnion₂.mp hyP; rcases eq_or_ne j i with rfl | hne
    · exact ⟨⟨hyU, hy2⟩, (show y ∈ {z ∈ U | f z = 0} from hUP ▸ ⟨hyU, hyj⟩).2⟩
    · exact absurd (show wellRho _ _ _ y = 1 from hyj) (by linarith [mw_oth hn W hne hy2])
  have hΩo : IsOpen ΩS := isOpen_biUnion fun i _ => wellSub_isOpen hn (W i) i.1 1
  have hcl : closure ΩS = ⋃ i ∈ S, closure (wellSub hn (W i) i.1 1) := by
    simp [ΩS]
  have hcl1 : ∀ (i : Fin m) {y}, y ∈ closure (wellSub hn (W i) i.1 1) → wellRho hn (W i) i.1 y ≤ 1
    := fun i _ hy => closure_minimal (fun _ (h : _ ∈ wellSub hn (W i) i.1 1) => le_of_lt h)
    (isClosed_le (wellRho_continuous hn (W i) i.1) continuous_const) hy
  have hsep : ∀ {i j : Fin m}, i ≠ j → Disjoint (closure (wellSub hn (W i) i.1 1)) (wellSub hn (W j)
    j.1 2) := fun hij => (mw_disj hn W hij).mono_left fun _ h => lt_of_le_of_lt (hcl1 _ h)
    one_lt_two
  have hint : ΩS = interior (closure ΩS) := by
    refine Subset.antisymm (interior_maximal subset_closure hΩo) fun x hx => ?_
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp (hcl ▸ interior_subset hx)
    have h2 : x ∈ wellSub hn (W i) i.1 2 := lt_of_le_of_lt (hcl1 i hxi) one_lt_two
    have hxi' : x ∈ interior (closure (wellSub hn (W i) i.1 1)) := by
      rw [mem_interior_iff_mem_nhds] at hx ⊢
      filter_upwards [hx, (wellSub_isOpen hn (W i) i.1 2).mem_nhds h2] with y hy1 hy2
      obtain ⟨j, _, hyj⟩ := mem_iUnion₂.mp (hcl ▸ hy1)
      exact (eq_or_ne j i).elim (· ▸ hyj) fun h => absurd hy2 (disjoint_left.mp (hsep h) hyj)
    rw [← (wellSub_frontier_and_regularOpen hn (W i) i.1 one_pos one_lt_two).2] at hxi'
    exact mem_biUnion hi hxi'
  refine ⟨hPh, ⟨hΩo, (Bornology.isBounded_biUnion S.finite_toSet).mpr fun i _ => wellSub_isBounded
    hn (W i) i.1 one_lt_two.le, ?_⟩, hint⟩
  rw [frontier, hcl, hΩo.interior_eq]; ext x; refine ⟨fun ⟨hc, hn'⟩ => ?_, fun hP => ?_⟩
  · obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hc
    have hf : x ∈ frontier (wellSub hn (W i) i.1 1) := by
      rw [frontier, (wellSub_isOpen hn (W i) i.1 1).interior_eq]; exact ⟨hxi, fun h => hn'
        (mem_biUnion hi h)⟩
    rw [(wellSub_frontier_and_regularOpen hn (W i) i.1 one_pos one_lt_two).1.2.2] at hf
    exact mem_biUnion hi hf
  · obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hP
    have hf : x ∈ frontier (wellSub hn (W i) i.1 1) := by
      rwa [(wellSub_frontier_and_regularOpen hn (W i) i.1 one_pos one_lt_two).1.2.2]
    refine ⟨mem_biUnion hi hf.1, fun h => ?_⟩
    obtain ⟨j, _, hxj⟩ := mem_iUnion₂.mp h; rcases eq_or_ne j i with rfl | hji
    · rw [frontier, (wellSub_isOpen hn (W j) j.1 1).interior_eq] at hf; exact hf.2 hxj
    · exact disjoint_left.mp (hsep hji.symm) hf.1 (lt_trans (show wellRho hn (W j) j.1 x < 1 from
      hxj) one_lt_two)
private lemma mw_vf {n : ℕ} {φ : mwE n → ℝ} (hφ : ContDiff ℝ ∞ φ) (hp : ∀ x, 0 < φ x) {Ω U : Set
  (mwE n)} {P δ : ℝ} (hδ : 0 < δ) (hP : riemannianRelativePerimeter n (conformalMetric n φ) Ω U =
  ENNReal.ofReal P) : ∃ Z : mwE n → mwE n, ContDiff ℝ ∞ Z ∧ HasCompactSupport Z ∧ tsupport Z ⊆ U ∧
  (∀ x, ‖Z x‖ ≤ φ x ^ (n - 1)) ∧ P - δ ≤ ∫ x in Ω, euclideanDivergence n Z x := by
  by_cases h0 : 0 < P - δ
  · obtain ⟨X, hX, hgt⟩ := lt_biSup_iff.mp (show ENNReal.ofReal (P - δ) <
    riemannianRelativePerimeter n (conformalMetric n φ) Ω U by
      rw [hP]; exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith))
    refine ⟨fun x => φ x ^ n • X x, (hφ.pow n).smul hX.1,
      HasCompactSupport.of_support_subset_isCompact hX.2.1.isCompact fun x hx => subset_tsupport X
      fun e => hx (by simp [e]), (tsupport_smul_subset_right _ _).trans hX.2.2.1, fun x => ?_, ?_⟩
    · have hs := hX.2.2.2 x
      have hd : dotProduct (X x).ofLp ((conformalMetric n φ x).mulVec (X x).ofLp) = φ x ^ 2 * ‖X x‖
        ^ 2 := by
        rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
          Finset.mul_sum]
        simp only [conformalMetric, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct,
          Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs]
        exact Finset.sum_congr rfl fun _ _ => by rw [sq_abs]; ring
      have h1 : φ x * ‖X x‖ ≤ 1 := by
        nlinarith only [hd ▸ hs, (hp x).le, norm_nonneg (X x), sq_nonneg (φ x * ‖X x‖)]
      rw [norm_smul, Real.norm_of_nonneg (pow_nonneg (hp x).le n)]
      cases n with
      | zero => simp [Subsingleton.elim (X x) 0]
      | succ d =>
        simpa only [Nat.add_sub_cancel, pow_succ, mul_assoc] using mul_le_of_le_one_right
          (pow_nonneg (hp x).le d) h1
    · have he : (fun y => Real.sqrt (conformalMetric n φ y).det • X y) = fun y => φ y ^ n • X y :=
      by
        ext y k; simp only [conformalMetric, Matrix.det_smul, Fintype.card_fin, Matrix.det_one,
          mul_one, show (φ y ^ 2) ^ n = (φ y ^ n) ^ 2 by ring, Real.sqrt_sq (pow_nonneg (hp y).le
          n)]
      exact ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg h0.le).mp (he ▸ hgt)).le
  · refine ⟨0, contDiff_const, HasCompactSupport.intro isCompact_empty fun _ _ => rfl, by simp
    [tsupport], fun x => by simp [pow_nonneg (hp x).le], ?_⟩
    simp [euclideanDivergence, euclideanDivergence]; linarith
private lemma mw_gf {n m : ℕ} (hn : 2 ≤ n) (W : Fin m → WellSpec n) (ψ : Fin m → mwE n → ℝ) (hψ : ∀
  i, ContDiff ℝ ∞ (ψ i) ∧ (∀ x, 0 ≤ ψ i x ∧ ψ i x ≤ 1) ∧ (∀ x, wellRho hn (W i) i.1 x ≤ 65 / 48 → ψ
  i x = 1) ∧ (∀ x, 17 / 12 ≤ wellRho hn (W i) i.1 x → ψ i x = 0)) {G : ℝ} (hGp : 0 < G) (hGg : ∀ x,
  ‖fderiv ℝ (fun y => 1 - ∑ i, ψ i y) x‖ ≤ G) {Ω : Set (mwE n)} (hΩ : MeasurableSet Ω) (hbdd :
  Bornology.IsBounded Ω) {P₀ : ℝ} (hP₀ : 0 ≤ P₀) (hPe : riemannianRelativePerimeter n
  (conformalMetric n fun _ => 1) Ω {x | ∀ i, 4 / 3 < wellRho hn (W i) i.1 x} ≤ ENNReal.ofReal P₀)
  (hray : volume.real (Ω ∩ {x | ∀ i, 4 / 3 < wellRho hn (W i) i.1 x} ∩ {x | |x.ofLp (wellLastIdx n
  hn)| < 5}) ≤ 5 * P₀) : volume.real (Ω ∩ {x | ∀ i, 17 / 12 < wellRho hn (W i) i.1 x}) ≤ (1 + 5 * G)
  ^ ((n : ℝ) / ((n : ℝ) - 1)) * P₀ ^ ((n : ℝ) / ((n : ℝ) - 1)) := by
  let ηF : mwE n → ℝ := fun x => 1 - ∑ i, ψ i x
  have hηs : ContDiff ℝ ∞ ηF := contDiff_const.sub (ContDiff.sum fun i _ => (hψ i).1)
  have hη1 : ∀ x, 0 ≤ ηF x ∧ ηF x ≤ 1 := fun x => by
    refine ⟨?_, sub_le_self 1 (Finset.sum_nonneg fun i _ => ((hψ i).2.1 x).1)⟩
    by_cases h : ∃ i, wellRho hn (W i) i.1 x < 17 / 12
    · obtain ⟨i, hi⟩ := h
      rw [show ηF x = 1 - ψ i x by
        dsimp only [ηF]; rw [Finset.sum_eq_single i (fun j _ hji => (hψ j).2.2.2 x (by
            linarith [mw_oth hn W hji (by linarith : wellRho _ _ _ x < 2)]))
          (fun h => absurd (Finset.mem_univ
          i) h)]]; linarith [((hψ i).2.1 x).2]
    · dsimp only [ηF]; rw [Finset.sum_eq_zero fun j _ => (hψ j).2.2.2 x (not_lt.mp fun g => h ⟨j,
      g⟩)]; norm_num
  have hη0 : ∀ x, (∃ i, wellRho hn (W i) i.1 x ≤ 65 / 48) → ηF x = 0 := fun x ⟨i, hi⟩ => by
    dsimp only [ηF]; rw [Finset.sum_eq_single i (fun j _ hji => (hψ j).2.2.2 x (by
        linarith [mw_oth hn W hji (by linarith : wellRho _ _ _ x < 2)]))
      (fun h => absurd (Finset.mem_univ i) h), (hψ
      i).2.2.1 x hi, sub_self]
  have hη5 : ∀ x, 5 ≤ |x.ofLp (wellLastIdx n hn)| → fderiv ℝ ηF x = 0 := fun x hx => by
    have e : ηF =ᶠ[nhds x] fun _ => 1 := by
      filter_upwards [(mw_eo hn W (17 / 12)).mem_nhds fun i => not_le.mp fun h => by
        linarith [wellLast_abs_lt_five hn (W i) i.1 (by linarith)]] with y hy
      dsimp only [ηF]; rw [Finset.sum_eq_zero fun i _ => (hψ i).2.2.2 y (hy i).le, sub_zero]
    rw [e.fderiv_eq]; simp
  let Ee := {x : mwE n | ∀ i, 4 / 3 < wellRho hn (W i) i.1 x}
  let Ef := {x : mwE n | ∀ i, 17 / 12 < wellRho hn (W i) i.1 x}
  have hEfm : MeasurableSet Ef := (mw_eo hn W (17 / 12)).measurableSet
  obtain ⟨R₀, hR₀⟩ := hbdd.subset_ball 0; let R₂ := max R₀ 1 + 1
  let R₁ := R₂ + 2; let V := ball (0 : mwE n) R₁ ∩ {x | ∀ i, 161 / 120 < wellRho hn (W i) i.1 x}
  have hVo : IsOpen V := isOpen_ball.inter (mw_eo hn W (161 / 120))
  have hVU : closure V ⊆ Ee := fun x hx i => lt_of_lt_of_le (by norm_num : (4 / 3 : ℝ) < 161 / 120)
    ((isClosed_le continuous_const (wellRho_continuous hn _ _)).closure_subset_iff.mpr (fun _ h =>
    (h.2 i).le) hx)
  let χR : mwE n → ℝ := fun x => 1 - Real.smoothTransition (‖x‖ ^ 2 - R₂ ^ 2)
  have hχs : ContDiff ℝ ∞ χR := contDiff_const.sub (Real.smoothTransition.contDiff.comp
    ((contDiff_norm_sq ℝ).sub contDiff_const))
  have hχ1 : ∀ x, 0 ≤ χR x ∧ χR x ≤ 1 := fun x => ⟨sub_nonneg.mpr (Real.smoothTransition.le_one _),
    sub_le_self 1 (Real.smoothTransition.nonneg
      _)⟩
  have hR₂p : 1 ≤ R₂ := by dsimp only [R₂]; linarith only [le_max_right R₀ 1]
  have hχ_lo : ∀ x, ‖x‖ < R₂ → χR x = 1 := fun x h => sub_eq_self.mpr
    (Real.smoothTransition.zero_of_nonpos (by nlinarith only [h, norm_nonneg x]))
  have hχ_hi : ∀ x, R₂ + 1 < ‖x‖ → χR x = 0 := fun x h => sub_eq_zero.mpr
    (Real.smoothTransition.one_of_one_le (by nlinarith only [h, hR₂p])).symm
  obtain ⟨K₀, hK₀⟩ := (isCompact_closedBall (0 : mwE n) R₁).exists_bound_of_continuousOn
    (hχs.continuous_fderiv (by simp)).continuousOn
  let Kχ := max K₀ 0 + 1
  have hχg : ∀ x, ηF x ≠ 0 → ‖fderiv ℝ χR x‖ ≤ ({y ∈ V | y ∉ Ω}).indicator (fun _ => Kχ) x := fun x
    he => by
      by_cases hr : R₂ ≤ ‖x‖ ∧ ‖x‖ ≤ R₂ + 1
      · have hxV : x ∈ {y ∈ V | y ∉ Ω} := ⟨⟨by rw [mem_ball, dist_zero_right]; linarith, fun i =>
        not_le.mp fun h => he (hη0 x ⟨i, by linarith⟩)⟩, fun ho => by
            have := hR₀ ho; rw [mem_ball, dist_zero_right] at this; linarith [le_max_left R₀ 1]⟩
        rw [indicator_of_mem hxV]
        exact (hK₀ x (by rw [mem_closedBall, dist_zero_right]; linarith)).trans
          (by dsimp [Kχ]; linarith [le_max_left K₀ 0])
      · have hz : fderiv ℝ χR x = 0 := (not_and_or.mp hr).elim (fun h => by
            have e : χR =ᶠ[nhds x] fun _ => 1 := Filter.mem_of_superset ((isOpen_lt continuous_norm
              continuous_const).mem_nhds (not_le.mp h)) hχ_lo
            simp [e.fderiv_eq])
          (fun h => by
            have e : χR =ᶠ[nhds x] fun _ => 0 := Filter.mem_of_superset ((isOpen_lt continuous_const
              continuous_norm).mem_nhds (not_le.mp h)) hχ_hi
            simp [e.fderiv_eq])
        rw [hz, norm_zero]; exact indicator_nonneg (fun _ _ => by dsimp [Kχ]; positivity) x
  let q := (n : ℝ) / ((n : ℝ) - 1); have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hqp : 0 < q := div_pos (by linarith) (by linarith)
  have hq2 : q ≤ 2 := by dsimp [q]; rw [div_le_iff₀ (by linarith)]; linarith
  have h1 : ∀ δ > 0, volume.real (Ω ∩ Ef) ≤ ((1 + 5 * G) * P₀ + δ) ^ q + δ := fun δ hδ => by
    let ε₁ := min (δ / 2) (δ / (2 * (G + Kχ + 1)))
    obtain ⟨u, hus, hu1, _, hul, hug⟩ := exists_smooth_approx_of_euclideanRelativePerimeter (by
      omega) hΩ (mw_eo hn W (4 / 3)) hVo (isBounded_ball.subset inter_subset_left) hVU hP₀ hPe
      (lt_min (half_pos hδ) (div_pos hδ (by dsimp [Kχ]; positivity)) : 0 < ε₁)
    let w : mwE n → ℝ := fun x => χR x * (ηF x * u x)
    have hws : ContDiff ℝ ∞ w := hχs.mul (hηs.mul hus)
    have hwc : HasCompactSupport w := HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall 0 R₁) fun x hx => by
        rw [mem_closedBall, dist_zero_right]; refine not_lt.mp fun h => hx ?_
        simp [w, hχ_hi x (by linarith)]
    have hw1 : ∀ x, 0 ≤ w x ∧ w x ≤ 1 := fun x => ⟨mul_nonneg (hχ1 x).1 (mul_nonneg (hη1 x).1 (hu1
      x).1), mul_le_one₀ (hχ1 x).2 (mul_nonneg (hη1 x).1 (hu1 x).1) (mul_le_one₀ (hη1 x).2 (hu1 x).1
      (hu1 x).2)⟩
    let S5 := V ∩ {y : mwE n | |y.ofLp (wellLastIdx n hn)| < 5}
    have hS5m : MeasurableSet S5 := hVo.measurableSet.inter (isOpen_lt (EuclideanSpace.proj
      _).continuous.abs continuous_const).measurableSet
    let du : mwE n → ℝ := fun y => |u y - Ω.indicator (fun _ => 1) y|
    have hpt : ∀ x, ‖fderiv ℝ w x‖ ≤ V.indicator (fun y => ‖fderiv ℝ u y‖) x + G * S5.indicator u x
      + Kχ * V.indicator du x := fun x => by
      have fd2 := ((hηs.differentiable (by simp) x).hasFDerivAt.mul (hus.differentiable (by simp)
        x).hasFDerivAt).fderiv
      have fd1 := ((hχs.differentiable (by simp) x).hasFDerivAt.mul (((hηs.differentiable (by simp)
        x).mul (hus.differentiable (by simp) x)).hasFDerivAt)).fderiv
      rw [show fderiv ℝ w x = _ from fd1]; refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_smul, Real.norm_of_nonneg (hχ1 x).1]
        by_cases hxV : x ∈ V
        · rw [fd2]; refine (mul_le_of_le_one_left (norm_nonneg _) (hχ1 x).2).trans ((norm_add_le _
            _).trans (add_le_add ?_ ?_))
          · rw [norm_smul, Real.norm_of_nonneg (hη1 x).1, indicator_of_mem hxV]
            exact mul_le_of_le_one_left (norm_nonneg _) (hη1 x).2
          · rw [norm_smul, Real.norm_of_nonneg (hu1 x).1]
            by_cases h5 : |x.ofLp (wellLastIdx n hn)| < 5
            · rw [indicator_of_mem (show x ∈ S5 from ⟨hxV, h5⟩), mul_comm]
              exact mul_le_mul_of_nonneg_right (hGg x) (hu1 x).1
            · rw [hη5 x (not_lt.mp h5), norm_zero, mul_zero]
              exact mul_nonneg hGp.le (indicator_nonneg (fun y _ => (hu1 y).1) x)
        · have hz : χR x * ‖fderiv ℝ (ηF * u) x‖ = 0 := by
            by_cases hb : ‖x‖ < R₁
            · obtain ⟨i, hi⟩ : ∃ i, wellRho hn (W i) i.1 x ≤ 161 / 120 := by
                by_contra ha; exact hxV ⟨by rwa [mem_ball, dist_zero_right], fun i => not_le.mp fun
                  h => ha ⟨i, h⟩⟩
              have e : ηF * u =ᶠ[nhds x] 0 := by
                filter_upwards [(wellSub_isOpen hn (W i) i.1 (65 / 48)).mem_nhds (by linarith :
                  wellRho _ _ _ x < 65 / 48)] with y hy
                simp [Pi.mul_apply, hη0 y ⟨i, le_of_lt hy⟩]
              simp [e.fderiv_eq]
            · simp [hχ_hi x (by linarith [not_lt.mp hb])]
          rw [hz]; exact add_nonneg (indicator_nonneg (fun _ _ => norm_nonneg _) _) (mul_nonneg
            hGp.le (indicator_nonneg (fun y _ => (hu1 y).1) _))
      · change ‖(ηF x * u x) • fderiv ℝ χR x‖ ≤ _
        rw [norm_smul, Real.norm_of_nonneg (mul_nonneg (hη1 x).1 (hu1 x).1)]; by_cases he : ηF x = 0
        · rw [he, zero_mul, zero_mul]
          exact mul_nonneg (by dsimp [Kχ]; positivity) (indicator_nonneg (fun _ _ => abs_nonneg
            _) _)
        · have hg := hχg x he
          by_cases hs : x ∈ {y ∈ V | y ∉ Ω}
          · rw [indicator_of_mem hs] at hg
            rw [indicator_of_mem hs.1]; dsimp only [du]
            rw [indicator_of_notMem hs.2, sub_zero, abs_of_nonneg (hu1 x).1, mul_comm]
            exact mul_le_mul hg (mul_le_of_le_one_left (hu1 x).1 (hη1 x).2) (mul_nonneg (hη1 x).1
              (hu1 x).1) (by dsimp [Kχ]; positivity)
          · rw [indicator_of_notMem hs] at hg
            rw [le_antisymm hg (norm_nonneg _), mul_zero]
            exact mul_nonneg (by dsimp [Kχ]; positivity) (indicator_nonneg (fun _ _ => abs_nonneg _)
              _)
    have hVf : volume V < ⊤ := lt_of_le_of_lt (measure_mono inter_subset_left) measure_ball_lt_top
    have hVc : V ⊆ closedBall 0 R₁ := inter_subset_left.trans ball_subset_closedBall
    have hVm := hVo.measurableSet; have i1 : Integrable (V.indicator fun y => ‖fderiv ℝ u y‖) :=
      (((hus.continuous_fderiv (by simp)).norm.continuousOn.integrableOn_compact
      (isCompact_closedBall 0 R₁)).mono_set hVc).integrable_indicator hVm
    have iu : IntegrableOn u V := (hus.continuous.continuousOn.integrableOn_compact
      (isCompact_closedBall 0 R₁)).mono_set hVc
    have i2 : Integrable (S5.indicator u) := (iu.mono_set inter_subset_left).integrable_indicator
      hS5m
    have i3v : IntegrableOn du V := (iu.sub ((integrableOn_const (C := (1 : ℝ)) (hs :=
      hVf.ne)).indicator hΩ)).norm
    have i3 : Integrable (V.indicator du) := i3v.integrable_indicator hVm
    have iwg : Integrable fun x => ‖fderiv ℝ w x‖ := (hws.continuous_fderiv (by
      simp)).norm.integrable_of_hasCompactSupport (mw_csf hwc).norm
    have hgi : ∫ x, ‖fderiv ℝ w x‖ ≤ (1 + 5 * G) * P₀ + δ := by
      have h12 : Integrable fun x => V.indicator (fun y => ‖fderiv ℝ u y‖) x + G * S5.indicator u x
        := i1.add (i2.const_mul G)
      have hm := (integral_mono iwg (h12.add (i3.const_mul Kχ)) hpt).trans_eq ((integral_add h12
        (i3.const_mul Kχ)).trans (by
          rw [integral_add i1 (i2.const_mul G), integral_const_mul, integral_const_mul,
            integral_indicator hVm, integral_indicator hS5m, integral_indicator hVm]))
      have h1' : ∫ x in S5, Ω.indicator (fun _ => (1 : ℝ)) x ≤ 5 * P₀ := by
        rw [setIntegral_indicator hΩ, setIntegral_const, smul_eq_mul, mul_one]
        exact (measureReal_mono (show S5 ∩ Ω ⊆ Ω ∩ Ee ∩ {x | |x.ofLp (wellLastIdx n hn)| < 5} from
          fun x hx => ⟨⟨hx.2, hVU (subset_closure hx.1.1)⟩, hx.1.2⟩) (lt_of_le_of_lt (measure_mono
          fun x hx => hR₀ hx.1.1) measure_ball_lt_top).ne).trans hray
      have h2' : (∫ x in S5, u x) - (∫ x in S5, Ω.indicator (fun _ => (1 : ℝ)) x) ≤ ∫ x in V, du x
        := by
        rw [← integral_sub (iu.mono_set inter_subset_left) (((integrableOn_const (C := (1 : ℝ)) (hs
          := hVf.ne)).indicator hΩ).mono_set inter_subset_left)]
        exact (setIntegral_mono_on ((iu.sub ((integrableOn_const (hs := hVf.ne)).indicator
          hΩ)).mono_set inter_subset_left) (i3v.mono_set inter_subset_left) hS5m fun _ _ =>
          le_abs_self _).trans (setIntegral_mono_set i3v (Eventually.of_forall fun _ => abs_nonneg
          _) inter_subset_left.eventuallyLE)
      have hsr : ∫ x in S5, u x ≤ 5 * P₀ + ε₁ := by linarith
      have hd2 : (G + Kχ + 1) * ε₁ ≤ δ / 2 := by
        have hp : 0 < G + Kχ + 1 := by dsimp [Kχ]; positivity
        exact (mul_le_mul_of_nonneg_left (min_le_right _ _) hp.le).trans_eq (by field_simp [hp.ne'])
      have hGsr := mul_le_mul_of_nonneg_left hsr hGp.le
      have hKul := mul_le_mul_of_nonneg_left hul.le (show 0 ≤ Kχ by dsimp [Kχ]; positivity)
      have hε1n : 0 ≤ ε₁ := le_min (by positivity) (by dsimp [Kχ]; positivity)
      linarith [hm, hug, hd2, hGsr, hKul, hε1n]
    have hgn := (gagliardo_nirenberg_smooth hn (hws.of_le (WithTop.coe_le_coe.mpr le_top)) hwc fun x
      => (hw1 x).1).trans (Real.rpow_le_rpow (integral_nonneg fun _ => norm_nonneg _) hgi hqp.le)
    have hsub : Ω ∩ Ef ⊆ V := fun x hx => ⟨ball_subset_ball (by linarith [le_max_left R₀ 1]) (hR₀
      hx.1), fun i => by linarith [hx.2 i]⟩
    have hwon : ∀ x ∈ Ω ∩ Ef, w x = u x := fun x hx => by
      have hr : ‖x‖ < R₀ := by simpa [mem_ball, dist_zero_right] using hR₀ hx.1
      simp [w, hχ_lo x (by linarith [le_max_left R₀ 1]), ηF, fun i => (hψ i).2.2.2 x (hx.2 i).le]
    have hwi : Integrable fun x => w x ^ q := (hws.continuous.rpow_const fun _ => Or.inr
      hqp.le).integrable_of_hasCompactSupport (mw_cs0 hwc.isCompact fun _ h => by
          simp [image_eq_zero_of_notMem_tsupport h, Real.zero_rpow hqp.ne'])
    have hlo : ∫ x in Ω ∩ Ef, u x ^ q ≤ ∫ x, w x ^ q := (setIntegral_congr_fun (hΩ.inter hEfm) fun x
      hx => by simp only [hwon x hx]).symm.trans_le (setIntegral_le_integral hwi
      (Eventually.of_forall fun x => Real.rpow_nonneg (hw1 x).1 _))
    have hff : volume (Ω ∩ Ef) < ⊤ := lt_of_le_of_lt (measure_mono hsub) hVf
    have hiu2 : IntegrableOn (fun x => u x ^ q) (Ω ∩ Ef) := (hwi.integrableOn.mono_set (subset_univ
      _)).congr_fun (fun x hx => by simp only [hwon x hx]) (hΩ.inter hEfm)
    have hdiff : volume.real (Ω ∩ Ef) - ∫ x in Ω ∩ Ef, u x ^ q ≤ 2 * ε₁ := by
      rw [show volume.real (Ω ∩ Ef) = ∫ _ in Ω ∩ Ef, (1 : ℝ) by simp, ← integral_sub
        (integrableOn_const (C := (1 : ℝ)) (hs := hff.ne)) hiu2]
      have h2l : 2 * ∫ x in V, du x ≤ 2 * ε₁ := by linarith [hul]
      refine (setIntegral_mono_on ((integrableOn_const (hs := hff.ne)).sub hiu2) ((i3v.mono_set
        hsub).const_mul 2) (hΩ.inter hEfm) fun x hx => ?_).trans (le_trans ?_ h2l)
      · change 1 - u x ^ q ≤ 2 * |u x - Ω.indicator (fun _ => (1 : ℝ)) x|
        rw [indicator_of_mem hx.1, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hu1 x).2)]
        have hsq : u x ^ 2 ≤ u x ^ q := (Real.rpow_natCast (u x) 2).symm.trans_le
          (Real.rpow_le_rpow_of_exponent_ge' (hu1 x).1 (hu1 x).2 hqp.le hq2)
        nlinarith only [hsq, (hu1 x).1, (hu1 x).2]
      · rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left (setIntegral_mono_set i3v
        (Eventually.of_forall fun _ => abs_nonneg _) hsub.eventuallyLE) zero_le_two
    have hεd : ε₁ ≤ δ / 2 := min_le_left _ _; linarith
  refine le_of_forall_pos_lt_add fun ε hε => ?_
  have hc : ContinuousAt (fun t : ℝ => ((1 + 5 * G) * P₀ + t) ^ q + t) 0 := ((continuousAt_const.add
    continuousAt_id).rpow_const (Or.inr hqp.le)).add continuousAt_id
  obtain ⟨η, hη, hb⟩ := Metric.eventually_nhds_iff.mp (Metric.tendsto_nhds.mp hc ε hε)
  have h2 := hb (y := η / 2) (by rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hη)]; linarith)
  simp only [add_zero, Real.mul_rpow (by positivity : 0 ≤ 1 + 5 * G) hP₀, Real.dist_eq] at h2
  linarith [h1 (η / 2) (half_pos hη), (abs_lt.mp h2).2]
private lemma mw_sc {n : ℕ} (c : ℝ) {F : mwE n → mwE n} (hF : HasCompactSupport F) :
  HasCompactSupport fun x => c • F x := HasCompactSupport.of_support_subset_isCompact hF.isCompact
  fun _ hx => subset_tsupport F fun h => hx (by dsimp only; rw [h, smul_zero])
private lemma mw_dl {n m : ℕ} {Ω : Set (mwE n)} (hΩ : MeasurableSet Ω) {Zi ZK : Fin m → mwE n → mwE
  n} {ZE : mwE n → mwE n} (h1s : ∀ i, ContDiff ℝ ∞ (Zi i)) (h1c : ∀ i, HasCompactSupport (Zi i))
  (h2s : ∀ i, ContDiff ℝ ∞ (ZK i)) (h2c : ∀ i, HasCompactSupport (ZK i)) (h3s : ContDiff ℝ ∞ ZE)
  (h3c : HasCompactSupport ZE) : ∫ x in Ω, euclideanDivergence n (fun y => (∑ i, Zi i y) + (1 / 2 :
  ℝ) • (∑ i, ZK i y) + (1 / 2 : ℝ) • ZE y) x = (∑ i, ∫ x in Ω, euclideanDivergence n (Zi i) x) + (1
  / 2) * (∑ i, ∫ x in Ω, euclideanDivergence n (ZK i) x) + (1 / 2) * (∫ x in Ω, euclideanDivergence
  n ZE x) := by
  have hd : ∀ {F : mwE n → mwE n}, ContDiff ℝ ∞ F → ∀ x, DifferentiableAt ℝ F x := fun hF x =>
    hF.differentiable (by simp) x
  have hsm : ∀ (F : Fin m → mwE n → mwE n), (∀ i, ContDiff ℝ ∞ (F i)) → ∀ x, euclideanDivergence n
    (fun y => ∑ i, F i y) x = ∑ i, euclideanDivergence n (F i) x := fun F hs x => by
      unfold euclideanDivergence; rw [fderiv_fun_sum fun i _ => hd (hs i) x]
      simp only [sum_apply]
      have hk : ∀ k : Fin n, (∑ i, fderiv ℝ (F i) x (EuclideanSpace.single k 1)).ofLp k = ∑ i,
        (fderiv ℝ (F i) x (EuclideanSpace.single k 1)).ofLp k := fun k => by
        simp
      simp_rw [hk]; exact Finset.sum_comm
  have ha : ∀ {F G : mwE n → mwE n}, ContDiff ℝ ∞ F → ContDiff ℝ ∞ G → ∀ x, euclideanDivergence n
    (fun y => F y + (1 / 2 : ℝ) • G y) x = euclideanDivergence n F x + (1 / 2) * euclideanDivergence
    n G x := fun hF hG x => by
    unfold euclideanDivergence
    rw [fderiv_fun_add (hd hF x) (hd (hG.const_smul (1 / 2 : ℝ)) x), fderiv_fun_const_smul (hd hG
      x)]; simp [Finset.sum_add_distrib, Finset.mul_sum]
  have hs1 : ContDiff ℝ ∞ fun y => ∑ i, Zi i y := ContDiff.sum fun i _ => h1s i
  have hs2 : ContDiff ℝ ∞ fun y => ∑ i, ZK i y := ContDiff.sum fun i _ => h2s i
  have hpt : ∀ x, euclideanDivergence n (fun y => (∑ i, Zi i y) + (1 / 2 : ℝ) • (∑ i, ZK i y) + (1 /
    2 : ℝ) • ZE y) x = (∑ i, euclideanDivergence n (Zi i) x) + (1 / 2) * (∑ i, euclideanDivergence n
    (ZK i) x) + (1 / 2) * euclideanDivergence n ZE x := fun x => by rw [ha (hs1.add (hs2.const_smul
    (1 / 2 : ℝ))) h3s x, ha hs1 hs2 x, hsm Zi h1s, hsm ZK h2s]
  have i1 : IntegrableOn (fun x => ∑ i, euclideanDivergence n (Zi i) x) Ω := integrable_finsetSum _
    fun i _ => (mw_di (h1s i) (h1c i)).integrableOn
  have i2 : IntegrableOn (fun x => ∑ i, euclideanDivergence n (ZK i) x) Ω := integrable_finsetSum _
    fun i _ => (mw_di (h2s i) (h2c i)).integrableOn
  have i12 : IntegrableOn (fun x => (∑ i, euclideanDivergence n (Zi i) x) + (1 / 2) * ∑ i,
    euclideanDivergence n (ZK i) x) Ω := i1.add (i2.const_mul _)
  rw [setIntegral_congr_fun hΩ fun x _ => hpt x, integral_add i12 ((mw_di h3s
    h3c).integrableOn.const_mul _), integral_add i1 (i2.const_mul _), integral_const_mul,
    integral_const_mul, integral_finsetSum _ fun i _ => (mw_di (h1s i) (h1c i)).integrableOn,
    integral_finsetSum _ fun i _ => (mw_di (h2s i) (h2c i)).integrableOn]
private lemma mw_1p {n : ℕ} {φ : mwE n → ℝ} (hφs : ContDiff ℝ ∞ φ) (hφp : ∀ x, 0 < φ x) {Ω : Set
  (mwE n)} {Pt : ℝ} (hPt0 : 0 ≤ Pt) (hPt : riemannianRelativePerimeter n (conformalMetric n φ) Ω
  univ ≤ ENNReal.ofReal Pt) {Z : mwE n → mwE n} (hZ : ContDiff ℝ ∞ Z) (hC : HasCompactSupport Z)
  (hnm : ∀ x, ‖Z x‖ ≤ φ x ^ (n - 1)) : ∫ x in Ω, euclideanDivergence n Z x ≤ Pt :=
  (ENNReal.ofReal_le_ofReal_iff hPt0).mp ((conformal_div_pairing_le_relativePerimeter Z hφs hφp hZ
  hC (subset_univ _) hnm).trans hPt)
private lemma mw_fcs {n m : ℕ} {F : Fin m → mwE n → mwE n} (h : ∀ i, HasCompactSupport (F i)) :
  HasCompactSupport fun y => ∑ i, F i y := HasCompactSupport.of_support_subset_isCompact
  (isCompact_iUnion fun i => (h i).isCompact) fun x hx => mem_iUnion.mpr (by
      by_contra ha
      exact hx (Finset.sum_eq_zero fun i _ => image_eq_zero_of_notMem_tsupport fun hi => ha ⟨i,
        hi⟩))
private lemma mw_zp {n m : ℕ} {φ : mwE n → ℝ} (hφs : ContDiff ℝ ∞ φ) (hφp : ∀ x, 0 < φ x) {Ω : Set
  (mwE n)} (hΩ : MeasurableSet Ω) {Pt : ℝ} (hPt0 : 0 ≤ Pt) (hPt : riemannianRelativePerimeter n
  (conformalMetric n φ) Ω univ ≤ ENNReal.ofReal Pt) {Zi ZK : Fin m → mwE n → mwE n} {ZE : mwE n →
  mwE n} (h1s : ∀ i, ContDiff ℝ ∞ (Zi i)) (h1c : ∀ i, HasCompactSupport (Zi i)) (h2s : ∀ i, ContDiff
  ℝ ∞ (ZK i)) (h2c : ∀ i, HasCompactSupport (ZK i)) (h3s : ContDiff ℝ ∞ ZE) (h3c : HasCompactSupport
  ZE) (hnm : ∀ x, ‖(∑ i, Zi i x) + (1 / 2 : ℝ) • (∑ i, ZK i x) + (1 / 2 : ℝ) • ZE x‖ ≤ φ x ^ (n -
  1)) : (∑ i, ∫ x in Ω, euclideanDivergence n (Zi i) x) + (1 / 2) * (∑ i, ∫ x in Ω,
  euclideanDivergence n (ZK i) x) + (1 / 2) * (∫ x in Ω, euclideanDivergence n ZE x) ≤ Pt := (mw_dl
  hΩ h1s h1c h2s h2c h3s h3c).symm.trans_le (mw_1p hφs hφp hPt0 hPt (((ContDiff.sum fun i _ => h1s
  i).add ((ContDiff.sum fun i _ => h2s i).const_smul (1 / 2 : ℝ))).add (h3s.const_smul (1 / 2 : ℝ)))
  (((mw_fcs h1c).add (mw_sc _ (mw_fcs h2c))).add (mw_sc _ h3c)) hnm)
private lemma mw_sp {n m : ℕ} (hn : 2 ≤ n) (W : Fin m → WellSpec n) {A : ℝ} {B : Fin m → ℝ} {φ : mwE
  n → ℝ} (hφs : ContDiff ℝ ∞ φ) (hφp : ∀ x, 0 < φ x) (hφw : ∀ (i : Fin m) x, wellRho hn (W i) i.1 x
  < 2 → φ x = wellPhiPt hn (W i) i.1 A (B i) x) {Ω : Set (mwE n)} (hΩ : MeasurableSet Ω) {Pt : ℝ}
  (hPt0 : 0 ≤ Pt) (hPt : riemannianDeGiorgiPerimeter n (conformalMetric n φ) Ω ≤ ENNReal.ofReal Pt)
  (hKc : ∀ i : Fin m, riemannianRelativePerimeter n (conformalMetric n φ) Ω (wellSub hn (W i) i.1 (3
  / 4)) < ⊤) (hEc : riemannianRelativePerimeter n (conformalMetric n φ) Ω {x | ∀ i : Fin m, 4 / 3 <
  wellRho hn (W i) i.1 x} < ⊤) (Zi : Fin m → mwE n → mwE n) (hZi : ∀ i, ContDiff ℝ ∞ (Zi i) ∧
  HasCompactSupport (Zi i) ∧ (∀ x, x ∉ wellAnn hn (W i) i.1 (1 / 2) (17 / 12) → Zi i x = 0) ∧ (∀ x,
  ‖Zi i x‖ ≤ wellPhiPt hn (W i) i.1 A (B i) x ^ (n - 1)) ∧ (∀ x ∈ wellSub hn (W i) i.1 (3 / 4), ‖Zi
  i x‖ ≤ (1 / 2) * wellPhiPt hn (W i) i.1 A (B i) x ^ (n - 1)) ∧ (∀ x, 4 / 3 < wellRho hn (W i) i.1
  x → ‖Zi i x‖ ≤ (1 / 2) * wellPhiPt hn (W i) i.1 A (B i) x ^ (n - 1))) : (∑ i, ∫ x in Ω,
  euclideanDivergence n (Zi i) x) + (1 / 2) * (∑ i, (riemannianRelativePerimeter n (conformalMetric
  n φ) Ω (wellSub hn (W i) i.1 (3 / 4))).toReal) + (1 / 2) * (riemannianRelativePerimeter n
  (conformalMetric n φ) Ω {x | ∀ i, 4 / 3 < wellRho hn (W i) i.1 x}).toReal ≤ Pt := by
  let g := conformalMetric n φ; let Ee := {x : mwE n | ∀ i, 4 / 3 < wellRho hn (W i) i.1 x}
  let PK : Fin m → ℝ := fun i => (riemannianRelativePerimeter n g Ω (wellSub hn (W i) i.1 (3 /
    4))).toReal
  let PE := (riemannianRelativePerimeter n g Ω Ee).toReal
  refine le_of_forall_pos_lt_add fun ε hε => ?_
  let δ := ε / ((m : ℝ) + 2); have hδ : 0 < δ := div_pos hε (by positivity)
  choose ZK hZK using fun i : Fin m => mw_vf (φ := φ) (Ω := Ω) (U := wellSub hn (W i) i.1 (3 / 4))
    (P := PK i) hφs hφp hδ (by rw [ENNReal.ofReal_toReal (hKc i).ne])
  obtain ⟨ZE, hZEs, hZEc, hZEt, hZEn, hZEi⟩ := mw_vf (φ := φ) (Ω := Ω) (U := Ee) (P := PE) hφs hφp
    hδ (by rw [ENNReal.ofReal_toReal hEc.ne])
  let Zt : mwE n → mwE n := fun x => (∑ i, Zi i x) + (1 / 2 : ℝ) • (∑ i, ZK i x) + (1 / 2 : ℝ) • ZE
    x
  have hnm : ∀ x, ‖Zt x‖ ≤ φ x ^ (n - 1) := fun x => by
    dsimp only [Zt]; by_cases h : ∃ i, wellRho hn (W i) i.1 x < 17 / 12
    · obtain ⟨i, hi⟩ := h
      have h2 : wellRho hn (W i) i.1 x < 2 := by linarith
      rw [Finset.sum_eq_single i (fun j _ hji => (hZi j).2.2.1 x fun g => by
          linarith [mw_oth hn W hji h2, g.2]) (fun h => absurd (Finset.mem_univ i) h),
        Finset.sum_eq_single i (fun j _ hji
        => image_eq_zero_of_notMem_tsupport fun g => by
          have : wellRho hn (W j) j.1 x < 3 / 4 := (hZK j).2.2.1 g
          linarith [mw_oth hn W hji h2])
          (fun h => absurd (Finset.mem_univ i) h)]
      have hφi := hφw i x h2; by_cases hc : wellRho hn (W i) i.1 x < 3 / 4
      · rw [image_eq_zero_of_notMem_tsupport (f := ZE) fun g => by linarith [hZEt g i], smul_zero,
        add_zero]
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
        linarith [hφi ▸ (hZi i).2.2.2.2.1 x hc, (hZK i).2.2.2.1 x]
      · rw [image_eq_zero_of_notMem_tsupport (f := ZK i) fun g => hc ((hZK i).2.2.1 g), smul_zero,
        add_zero]
        by_cases ho : 4 / 3 < wellRho hn (W i) i.1 x
        · refine (norm_add_le _ _).trans ?_
          rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
          linarith [hφi ▸ (hZi i).2.2.2.2.2 x ho, hZEn x]
        · rw [image_eq_zero_of_notMem_tsupport (f := ZE) fun g => ho (hZEt g i), smul_zero,
          add_zero]; exact hφi ▸ (hZi i).2.2.2.1 x
    · rw [Finset.sum_eq_zero fun j _ => (hZi j).2.2.1 x fun g => h ⟨j, g.2⟩, Finset.sum_eq_zero fun
      j _ => image_eq_zero_of_notMem_tsupport fun g => h ⟨j, lt_trans ((hZK j).2.2.1 g) (by
      norm_num)⟩, smul_zero, add_zero, zero_add, norm_smul, Real.norm_of_nonneg (by norm_num)]
      linarith [hZEn x, pow_nonneg (hφp x).le (n - 1)]
  have hle := mw_zp hφs hφp hΩ hPt0 hPt (fun i => (hZi i).1) (fun i => (hZi i).2.1) (fun i => (hZK
    i).1) (fun i => (hZK i).2.1) hZEs hZEc hnm
  have hsK : (∑ i, PK i) - (m : ℝ) * δ ≤ ∑ i, ∫ x in Ω, euclideanDivergence n (ZK i) x := by
    simpa [Finset.sum_sub_distrib] using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => (hZK
      i).2.2.2.2
  have herr : ((1 / 2) * (m : ℝ) + 1 / 2) * δ < ε := (mul_lt_mul_of_pos_right
    (by linarith [Nat.cast_nonneg (α := ℝ) m]) hδ).trans_eq (mul_div_cancel₀ _ (by positivity))
  linarith
private lemma mw_dc {n m : ℕ} (hn : 2 ≤ n) (W : Fin m → WellSpec n) (ri : Fin m → ℝ) (hri : ∀ i, 11
  / 16 < ri i ∧ ri i < 3 / 4) {A : ℝ} (hAp : 0 < A) {φ : mwE n → ℝ} (hφc : Continuous φ) (hφp : ∀ x,
  0 < φ x) (hvi : ∀ i, ∫ x in wellSub hn (W i) i.1 1, φ x ^ n = (W i).w * A) {Ω : Set (mwE n)} (hΩ :
  MeasurableSet Ω) (hbdd : Bornology.IsBounded Ω) (S : Finset (Fin m)) (ws : mwE n → ℝ) (hwm :
  Measurable ws) (hwn : ∀ x, 0 ≤ ws x) (hw1 : ∀ x, ws x ≤ φ x ^ n) (hwa : ∀ (i : Fin m) x, x ∈
  wellAnn hn (W i) i.1 (ri i) (4 / 3) → ws x ≤ |calSigma (wellRho hn (W i) i.1 x - 1)| * φ x ^ n)
  {Pt : ℝ} (hraw : (∑ i ∈ S, (W i).w) + (∑ i ∈ S, calLambda A * ((∫ x in Ω ∩ wellAnn hn (W i) i.1
  (ri i) (4 / 3), φ x ^ n) - (∫ x in wellAnn hn (W i) i.1 (ri i) 1, φ x ^ n))) + (∑ i ∈ S, calLambda
  A * (∫ x in symmDiff Ω (wellSub hn (W i) i.1 1) ∩ wellAnn hn (W i) i.1 (ri i) (4 / 3), |calSigma
  (wellRho hn (W i) i.1 x - 1)| * φ x ^ n)) + (∑ i ∈ Finset.univ \ S, 2 * calLambda A * (∫ x in Ω ∩
  (wellSub hn (W i) i.1 (ri i) ∪ wellAnn hn (W i) i.1 (ri i) (4 / 3)), φ x ^ n)) + 2 * calLambda A *
  (∫ x in Ω ∩ {x | ∀ i, 4 / 3 < wellRho hn (W i) i.1 x}, φ x ^ n) ≤ Pt) : (∫ x in Ω, φ x ^ n) + (∫ x
  in symmDiff Ω (⋃ i ∈ S, wellSub hn (W i) i.1 1), ws x) ≤ (∑ i ∈ S, (W i).w) * A + ((7 * A) / 8) *
  (Pt - ∑ i ∈ S, (W i).w) := by
  let f : mwE n → ℝ := fun x => φ x ^ n; let Ee := {x : mwE n | ∀ i, 4 / 3 < wellRho hn (W i) i.1 x}
  let ΩS := ⋃ i ∈ S, wellSub hn (W i) i.1 1
  let gσ : Fin m → mwE n → ℝ := fun i x => |calSigma (wellRho hn (W i) i.1 x - 1)| * f x
  let A4 := fun i : Fin m => wellAnn hn (W i) i.1 (ri i) (4 / 3)
  let A1 := fun i : Fin m => wellAnn hn (W i) i.1 (ri i) 1
  let W1 := fun i : Fin m => wellSub hn (W i) i.1 1
  let Ui := fun i : Fin m => Ω ∩ (wellSub hn (W i) i.1 (ri i) ∪ A4 i)
  let Di := fun i : Fin m => symmDiff Ω (W1 i) ∩ A4 i
  let Ri := fun (i : Fin m) (x : mwE n) => (Ω ∩ A4 i).indicator f x - (A1 i).indicator f x + (Di
    i).indicator (gσ i) x
  have hSm : MeasurableSet ΩS := S.measurableSet_biUnion fun i _ => (wellSub_isOpen hn (W i) i.1
    1).measurableSet
  have hSb : Bornology.IsBounded ΩS := (Bornology.isBounded_biUnion S.finite_toSet).mpr fun i _ =>
    wellSub_isBounded hn (W i) i.1 one_lt_two.le
  have h0 : volume (⋃ i : Fin m, wellSurf hn (W i) i.1 (ri i) ∪ wellSurf hn (W i) i.1 (4 / 3)) = 0
    := measure_iUnion_null fun i => measure_union_null (volume_eq_zero_of_hypersurface (by omega)
    (wellSurf_isHypersurface_and_connected hn (W i) i.1 (by linarith [(hri i).1]) (by linarith [(hri
    i).2])).1) (volume_eq_zero_of_hypersurface (by omega) (wellSurf_isHypersurface_and_connected hn
    (W i) i.1 (by norm_num) (by norm_num)).1)
  have hpt : ∀ᵐ x, Ω.indicator f x + (symmDiff Ω ΩS).indicator ws x - (∑ i ∈ S, (W1 i).indicator f
    x) ≤ (∑ i ∈ S, Ri i x) + (∑ i ∈ Finset.univ \ S, 2 * (Ui i).indicator f x) + 2 * (Ω ∩
    Ee).indicator f x := by
    filter_upwards [compl_mem_ae_iff.mpr h0] with x hx
    have hne : ∀ i, wellRho hn (W i) i.1 x ≠ ri i ∧ wellRho hn (W i) i.1 x ≠ 4 / 3 := fun i => ⟨fun
      e => hx (mem_iUnion.mpr ⟨i, Or.inl e⟩), fun e => hx (mem_iUnion.mpr ⟨i, Or.inr e⟩)⟩
    have hz : ∀ j, ¬ wellRho hn (W j) j.1 x < 4 / 3 → (W1 j).indicator f x = 0 ∧ Ri j x = 0 ∧ 2 *
      (Ui j).indicator f x = 0 := fun j h => ⟨indicator_of_notMem (fun a : x ∈ W1 j => h (lt_trans
      (show wellRho hn (W j) j.1 x < 1 from a) (by norm_num))) _, by simp only [Ri,
      indicator_of_notMem fun a : x ∈ Ω ∩ A4 j => h a.2.2, indicator_of_notMem fun a : x ∈ A1 j => h
      (lt_trans a.2 (by norm_num)), indicator_of_notMem fun a : x ∈ Di j => h a.2.2]; ring, by rw
      [indicator_of_notMem fun a : x ∈ Ui j => h (a.2.elim (fun b : wellRho _ _ _ x < ri j => by
      linarith [(hri j).2]) (·.2)), mul_zero]⟩
    have hsd : ∀ {p q : Set (mwE n)}, x ∈ symmDiff p q ↔ (x ∈ p ∧ x ∉ q) ∨ (x ∈ q ∧ x ∉ p) := fun {_
      _} => Iff.rfl
    by_cases hex : ∃ i, wellRho hn (W i) i.1 x < 4 / 3
    · obtain ⟨i, hi⟩ := hex
      have hnb : ∀ j ≠ i, ¬ wellRho hn (W j) j.1 x < 4 / 3 := fun j h => not_lt.mpr (by
        linarith [mw_oth hn W h (lt_trans hi (by norm_num))])
      have hS : x ∈ ΩS ↔ i ∈ S ∧ x ∈ W1 i := ⟨fun h => by
        obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.mp h
        exact (eq_or_ne j i).elim (· ▸ ⟨hj, hxj⟩) fun hji => absurd (lt_trans hxj (by norm_num))
          (hnb j hji), fun ⟨a, b⟩ => mem_biUnion a b⟩
      rw [indicator_of_notMem fun h : x ∈ Ω ∩ Ee => not_lt.mpr hi.le (h.2 i), mul_zero, add_zero]
      by_cases his : i ∈ S
      · rw [Finset.sum_eq_single i (fun j _ h => (hz j (hnb j h)).1) (absurd his),
        Finset.sum_eq_single i (fun j _ h => (hz j (hnb j h)).2.1) (absurd his), Finset.sum_eq_zero
        fun j hj => (hz j (hnb j fun e => (Finset.mem_sdiff.mp hj).2 (e ▸ his))).2.2, add_zero]
        dsimp only [Ri]; rcases lt_or_gt_of_ne (hne i).1 with hlt | hgt
        · have hs1 : x ∈ W1 i := lt_trans hlt (by linarith [(hri i).2])
          have hna : x ∉ A4 i := fun h => not_lt.mpr hlt.le h.1
          simp only [indicator_of_mem hs1, indicator_of_notMem fun h : x ∈ Ω ∩ A4 i => hna h.2,
            indicator_of_notMem fun h : x ∈ A1 i => not_lt.mpr hlt.le h.1, indicator_of_notMem fun h
            : x ∈ Di i => hna h.2]
          by_cases ho : x ∈ Ω <;> simp only [ho, indicator_of_mem, indicator_of_notMem,
            not_false_eq_true, hsd, hS, his, hs1, not_true_eq_false, and_self, and_false, or_self,
            false_or] <;> linarith [hwn x, hw1 x]
        · have ha : x ∈ A4 i := ⟨hgt, hi⟩
          have hwax := hwa i x ha; have hgx : 0 ≤ gσ i x := mul_nonneg (abs_nonneg _) (pow_nonneg
            (hφp x).le n)
          by_cases hs1 : x ∈ W1 i <;> by_cases ho : x ∈ Ω <;>
            simp only [Di, Set.mem_inter_iff, hsd, hS, his, hs1, ho, ha, show x ∈ A1 i ↔ x ∈ W1 i
              from ⟨(·.2), (⟨hgt, ·⟩)⟩, and_true, and_false, or_false, false_or, not_true_eq_false,
              not_false_eq_true, indicator_of_mem, indicator_of_notMem] <;> linarith
      · have him : i ∈ Finset.univ \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, his⟩
        have hu : x ∈ wellSub hn (W i) i.1 (ri i) ∪ A4 i := (lt_or_gt_of_ne (hne i).1).imp id (⟨·,
          hi⟩)
        rw [Finset.sum_eq_zero fun j hj => (hz j (hnb j fun e => his (e ▸ hj))).1,
          Finset.sum_eq_zero fun j hj => (hz j (hnb j fun e => his (e ▸ hj))).2.1,
          Finset.sum_eq_single i (fun j _ h => (hz j (hnb j h)).2.2) (absurd him)]
        by_cases ho : x ∈ Ω <;> simp only [Ui, Set.mem_inter_iff, hsd, hS, his, ho, hu, and_self,
          false_and, not_false_eq_true, or_false, indicator_of_mem, indicator_of_notMem] <;>
          linarith [hw1 x]
    · have hE : x ∈ Ee := fun i => lt_of_le_of_ne (not_lt.mp fun h => hex ⟨i, h⟩) (hne i).2.symm
      have hnS : x ∉ ΩS := fun h => by
        obtain ⟨i, _, hi⟩ := mem_iUnion₂.mp h; linarith [hE i, show wellRho _ _ _ x < 1 from hi]
      rw [Finset.sum_eq_zero fun i _ => (hz i (not_lt.mpr (hE i).le)).1, Finset.sum_eq_zero fun i _
        => (hz i (not_lt.mpr (hE i).le)).2.1, Finset.sum_eq_zero fun i _ => (hz i (not_lt.mpr (hE
        i).le)).2.2]
      by_cases ho : x ∈ Ω <;> simp only [Set.mem_inter_iff, hsd, ho, hE, hnS, and_self, false_and,
        not_false_eq_true, or_false, indicator_of_mem, indicator_of_notMem] <;> linarith [hw1 x]
  have hib : ∀ T, MeasurableSet T → Bornology.IsBounded T → Integrable (T.indicator f) := fun T hm
    hb => (((hφc.pow n).continuousOn.integrableOn_compact hb.isCompact_closure).mono_set
    subset_closure).integrable_indicator hm
  have hisd : Integrable ((symmDiff Ω ΩS).indicator ws) := (hib _ (hΩ.symmDiff hSm) ((hbdd.union
    hSb).subset symmDiff_subset_union)).mono' (hwm.indicator (hΩ.symmDiff hSm)).aestronglyMeasurable
    (Eventually.of_forall fun x => by
        by_cases h : x ∈ symmDiff Ω ΩS
        · simp only [indicator_of_mem h, Real.norm_of_nonneg (hwn x)]; exact hw1 x
        · simp [indicator_of_notMem h])
  have hmA : ∀ i b, MeasurableSet (wellAnn hn (W i) i.1 (ri i) b) := fun i b => (wellAnn_isOpen hn
    (W i) i.1 _ b).measurableSet
  have hm1 : ∀ i, MeasurableSet (W1 i) := fun i => (wellSub_isOpen hn (W i) i.1 1).measurableSet
  have hb2 : ∀ i, Bornology.IsBounded (wellSub hn (W i) i.1 2) := fun i => wellSub_isBounded hn (W
    i) i.1 le_rfl
  have hiσ : ∀ i, Integrable ((Di i).indicator (gσ i)) := fun i =>
    ((((calSigma_props.1.continuous.comp ((wellRho_continuous hn (W i) i.1).sub
    continuous_const)).abs.mul (hφc.pow n)).continuousOn.integrableOn_compact (hb2
    i).isCompact_closure).mono_set fun _ h => subset_closure (lt_trans h.2.2 (by
    norm_num))).integrable_indicator ((hΩ.symmDiff (hm1 i)).inter (hmA i _))
  have hmU : ∀ i, MeasurableSet (Ui i) := fun i => hΩ.inter ((wellSub_isOpen hn (W i) i.1 _).union
    (wellAnn_isOpen hn (W i) i.1 _ _)).measurableSet
  have hi1 : ∀ i, Integrable ((Ω ∩ A4 i).indicator f) := fun i => hib _ (hΩ.inter (hmA i _))
    (hbdd.subset inter_subset_left)
  have hi2 : ∀ i, Integrable ((A1 i).indicator f) := fun i => hib _ (hmA i 1) ((hb2 i).subset fun _
    h => lt_trans h.2 one_lt_two)
  have hiR : ∀ i, Integrable (Ri i) := fun i => ((hi1 i).sub (hi2 i)).add (hiσ i)
  have hiD : ∀ i, Integrable fun x => 2 * (Ui i).indicator f x := fun i => (hib _ (hmU i)
    (hbdd.subset inter_subset_left)).const_mul 2
  have hiW : ∀ i, Integrable ((W1 i).indicator f) := fun i => hib _ (hm1 i) (wellSub_isBounded hn (W
    i) i.1 one_lt_two.le)
  have hE := hΩ.inter (mw_eo hn W (4 / 3)).measurableSet
  have hR3 := (hib _ hE (hbdd.subset inter_subset_left)).const_mul 2
  have hL1 : Integrable fun x => Ω.indicator f x + (symmDiff Ω ΩS).indicator ws x := (hib Ω hΩ
    hbdd).add hisd
  have hL2 : Integrable fun x => ∑ i ∈ S, (W1 i).indicator f x := integrable_finsetSum S fun i _ =>
    hiW i
  have hR1 : Integrable fun x => ∑ i ∈ S, Ri i x := integrable_finsetSum S fun i _ => hiR i
  have hR2 : Integrable fun x => ∑ i ∈ Finset.univ \ S, 2 * (Ui i).indicator f x :=
    integrable_finsetSum _ fun i _ => hiD i
  have hR3' : Integrable fun x => 2 * (Ω ∩ Ee).indicator f x := hR3
  have hle := ((integral_sub hL1 hL2).symm.trans_le (integral_mono_ae (hL1.sub hL2) ((hR1.add
    hR2).add hR3') hpt)).trans_eq ((integral_add (hR1.add hR2) hR3').trans
      (congrArg (· + _) (integral_add hR1 hR2)))
  have hRc : ∫ x, ∑ i ∈ S, Ri i x = ∑ i ∈ S, (((∫ x in Ω ∩ A4 i, f x) - (∫ x in A1 i, f x)) +
      ∫ x in Di i, gσ i x) := (integral_finsetSum S fun i _ => hiR i).trans
    (Finset.sum_congr rfl fun i _ => by
      have h12 : Integrable fun x => (Ω ∩ A4 i).indicator f x - (A1 i).indicator f x :=
        (hi1 i).sub (hi2 i)
      exact (integral_add h12 (hiσ i)).trans (congrArg₂ (· + ·) ((integral_sub (hi1 i)
        (hi2 i)).trans (congrArg₂ (· - ·) (integral_indicator (hΩ.inter (hmA i _)))
          (integral_indicator (hmA i 1))))
        (integral_indicator ((hΩ.symmDiff (hm1 i)).inter (hmA i _)))))
  rw [integral_add (hib Ω hΩ hbdd) hisd, integral_indicator hΩ, integral_indicator (hΩ.symmDiff
    hSm), integral_finsetSum S fun i _ => hiW i, Finset.sum_congr rfl fun i _ => (integral_indicator
    (hm1 i)).trans (hvi i), ← Finset.sum_mul, hRc,
    Finset.sum_add_distrib, integral_finsetSum _ fun i _ => hiD i,
    Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ \ S) => (integral_const_mul 2 _).trans (congrArg
      (2 * ·) (integral_indicator (hmU i))),
    integral_const_mul, integral_indicator hE] at hle
  have hmL := mul_le_mul_of_nonneg_left hle (by unfold calLambda; positivity : 0 ≤ calLambda A)
  have hmL' : calLambda A * ((∫ x in Ω, f x) + (∫ x in symmDiff Ω ΩS, ws x) - (∑ i ∈ S, (W i).w) *
    A) ≤ (∑ i ∈ S, calLambda A * ((∫ x in Ω ∩ A4 i, f x) - (∫ x in A1 i, f x))) + (∑ i ∈ S,
    calLambda A * ∫ x in Di i, gσ i x) + (∑ i ∈ Finset.univ \ S, 2 * calLambda A * ∫ x in Ui i, f x)
    + 2 * calLambda A * ∫ x in Ω ∩ Ee, f x := by
    simpa only [mul_add, Finset.mul_sum, ← add_assoc,
      show ∀ t, calLambda A * (2 * t) = 2 * calLambda A * t from fun _ => by ring] using hmL
  have hc := mul_le_mul_of_nonneg_left (show calLambda A * ((∫ x in Ω, f x) + (∫ x in symmDiff Ω ΩS,
    ws x) - (∑ i ∈ S, (W i).w) * A) ≤ Pt - ∑ i ∈ S, (W i).w by
    linarith [hmL', hraw]) (by positivity : 0 ≤ (7 * A) / 8)
  rw [← mul_assoc, show (7 * A) / 8 * calLambda A = 1 by unfold calLambda; field_simp [hAp.ne'],
    one_mul] at hc; linarith
private lemma mw_ea {n m : ℕ} (hn : 2 ≤ n) (W : Fin m → WellSpec n) (Co : Fin m → ℝ) (hCo : ∀ i, 0 <
  Co i) {G A : ℝ} (hGp : 0 < G) (hAp : 0 < A) (hA1 : (40 * (5 * (1 + ∑ i, Co i) + 20)) ^ 2 + 1 ≤ A)
  (hA2 : 40 * (1 + 5 * G) ^ ((n : ℝ) / ((n : ℝ) - 1)) + 1 ≤ A) (ψ : Fin m → mwE n → ℝ) (hψ : ∀ i,
  ContDiff ℝ ∞ (ψ i) ∧ (∀ x, 0 ≤ ψ i x ∧ ψ i x ≤ 1) ∧ (∀ x, wellRho hn (W i) i.1 x ≤ 65 / 48 → ψ i x
  = 1) ∧ (∀ x, 17 / 12 ≤ wellRho hn (W i) i.1 x → ψ i x = 0)) (hGg : ∀ x, ‖fderiv ℝ (fun y => 1 - ∑
  i, ψ i y) x‖ ≤ G) {φ : mwE n → ℝ} (hφe : ∀ x, (∀ i, 4 / 3 ≤ wellRho hn (W i) i.1 x) → φ x =
  Real.sqrt A) {Ω : Set (mwE n)} (hΩ : MeasurableSet Ω) (hbdd : Bornology.IsBounded Ω) {PE : ℝ}
  (hPE0 : 0 ≤ PE) (hPE1 : PE ≤ 1) (hPe : riemannianRelativePerimeter n (conformalMetric n fun _ =>
  1) Ω {x | ∀ i, 4 / 3 < wellRho hn (W i) i.1 x} ≤ ENNReal.ofReal (PE / Real.sqrt A ^ (n - 1))) : (∑
  i, Co i * A ^ (-(1 / 2 : ℝ)) * Real.sqrt A ^ (n - 1) * volume.real (Ω ∩ wellAnn hn (W i) i.1 (4 /
  3) (17 / 12))) + 2 * calLambda A * (∫ x in Ω ∩ {x | ∀ i, 4 / 3 < wellRho hn (W i) i.1 x}, φ x ^ n)
  ≤ (1 / 4) * PE := by
  let Ee := {x : mwE n | ∀ i, 4 / 3 < wellRho hn (W i) i.1 x}
  let Ef := {x : mwE n | ∀ i, 17 / 12 < wellRho hn (W i) i.1 x}; let sA := Real.sqrt A
  have hsA : 0 < sA := Real.sqrt_pos.mpr hAp; let P₀ := PE / sA ^ (n - 1)
  have hP₀ : 0 ≤ P₀ := div_nonneg hPE0 (pow_nonneg hsA.le _)
  have hray : volume.real (Ω ∩ Ee ∩ {x | |x.ofLp (wellLastIdx n hn)| < 5}) ≤ 5 * P₀ :=
    exterior_ray_volume_le_perimeter (by omega) (wellLastIdx n hn) (mw_eo hn W (4 / 3)) (fun x hx _
    ht i => lt_of_lt_of_le (hx i) (wellRho_last_mono hn (W i) i.1 x ht)) (by norm_num) hΩ hbdd hP₀
    hPe
  have hcol : ∑ i, volume.real (Ω ∩ wellAnn hn (W i) i.1 (4 / 3) (17 / 12)) ≤ 5 * P₀ := by
    rw [← measureReal_biUnion_finset (fun i _ j _ h => (mw_disj hn W h).mono (fun _ a => lt_trans
      a.2.2 (by norm_num)) fun _ a => lt_trans a.2.2 (by norm_num)) (fun i _ => hΩ.inter
      (wellAnn_isOpen hn (W i) i.1 _ _).measurableSet) (fun _ _ => (lt_of_le_of_lt (measure_mono
      inter_subset_left) hbdd.measure_lt_top).ne)]
    refine (measureReal_mono (fun x hx => ?_) (lt_of_le_of_lt (measure_mono fun y hy => hy.1.1)
      hbdd.measure_lt_top).ne).trans hray
    obtain ⟨i, _, hi⟩ := mem_iUnion₂.mp hx
    exact ⟨⟨hi.1, fun j => (eq_or_ne j i).elim (· ▸ hi.2.1) fun h => lt_of_lt_of_le (by norm_num)
      (mw_oth hn W h (lt_trans hi.2.2 (by norm_num)))⟩, wellLast_abs_lt_five hn (W i) i.1 (lt_trans
      hi.2.2 (by norm_num))⟩
  let Cm := 1 + ∑ i, Co i; let Cg := (1 + 5 * G) ^ ((n : ℝ) / ((n : ℝ) - 1))
  have hCm : 0 ≤ Cm := add_nonneg zero_le_one (Finset.sum_nonneg fun j _ => (hCo j).le)
  have ht1 : ∑ i, Co i * A ^ (-(1 / 2 : ℝ)) * sA ^ (n - 1) * volume.real (Ω ∩ wellAnn hn (W i) i.1
    (4 / 3) (17 / 12)) ≤ 5 * Cm * A ^ (-(1 / 2 : ℝ)) * PE := by
    calc _ ≤ ∑ i, Cm * A ^ (-(1 / 2 : ℝ)) * sA ^ (n - 1) *
          volume.real (Ω ∩ wellAnn hn (W i) i.1 (4 / 3) (17 / 12)) :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (by
              have := Finset.single_le_sum (fun j _ => (hCo j).le) (Finset.mem_univ i)
              dsimp [Cm]; linarith) (Real.rpow_nonneg hAp.le _))
            (pow_nonneg hsA.le _)) ENNReal.toReal_nonneg
      _ ≤ Cm * A ^ (-(1 / 2 : ℝ)) * sA ^ (n - 1) * (5 * P₀) := by
          rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left hcol (by positivity)
      _ = 5 * Cm * A ^ (-(1 / 2 : ℝ)) * PE := by
          dsimp only [P₀]; field_simp [(pow_pos hsA (n - 1)).ne']
  have hev : volume.real (Ω ∩ Ee) ≤ volume.real (Ω ∩ Ef) + 5 * P₀ := (measureReal_mono (fun x hx =>
    if hf : x ∈ Ef then Or.inl ⟨hx.1, hf⟩ else Or.inr ⟨hx, by
        obtain ⟨i, hi⟩ : ∃ i, wellRho hn (W i) i.1 x ≤ 17 / 12 := by
          by_contra h; exact hf fun i => not_le.mp fun g => h ⟨i, g⟩
        exact wellLast_abs_lt_five hn (W i) i.1 (by linarith)⟩)
      (measure_union_lt_top (lt_of_le_of_lt (measure_mono inter_subset_left) hbdd.measure_lt_top)
        (lt_of_le_of_lt (measure_mono fun y hy => hy.1.1) hbdd.measure_lt_top)).ne).trans
      ((measureReal_union_le _ _).trans (add_le_add_right hray _))
  have hei : ∫ x in Ω ∩ Ee, φ x ^ n = sA ^ n * volume.real (Ω ∩ Ee) := by
    rw [setIntegral_congr_fun (hΩ.inter (mw_eo hn W (4 / 3)).measurableSet) fun x hx => congrArg
      (fun t : ℝ => t ^ n) (hφe x fun i => (hx.2 i).le), setIntegral_const, smul_eq_mul, mul_comm]
  have hsn : sA ^ n = sA * sA ^ (n - 1) := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  have hfv := mw_gf hn W ψ hψ hGp hGg hΩ hbdd hP₀ hPe hray
  have hft : sA ^ n * volume.real (Ω ∩ Ef) ≤ Cg * PE := by
    have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hsp : P₀ ^ ((n : ℝ) / ((n : ℝ) - 1)) = P₀ ^ ((1 : ℝ) / ((n : ℝ) - 1)) * P₀ := by
      rcases eq_or_lt_of_le hP₀ with hp0 | hpp
      · rw [← hp0, Real.zero_rpow (div_pos (by linarith) (by linarith)).ne', mul_zero]
      · conv_rhs => arg 2; rw [← Real.rpow_one P₀]
        rw [← Real.rpow_add hpp]; congr 1; field_simp [show (n : ℝ) - 1 ≠ 0 by linarith]; ring
    have hn1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    have hpi : P₀ ^ ((1 : ℝ) / ((n : ℝ) - 1)) ≤ sA⁻¹ := (Real.rpow_le_rpow hP₀ (show P₀ ≤ (sA ^ (n -
      1))⁻¹ from (div_eq_mul_inv PE _).trans_le (mul_le_of_le_one_left (inv_nonneg.mpr (pow_nonneg
      hsA.le _)) hPE1)) (div_nonneg zero_le_one (by linarith))).trans_eq (by
          rw [Real.inv_rpow (by positivity), ← hn1, ← Real.rpow_natCast sA (n - 1), ← Real.rpow_mul
            hsA.le, mul_one_div_cancel (Nat.cast_ne_zero.mpr (by omega)), Real.rpow_one])
    calc sA ^ n * volume.real (Ω ∩ Ef) ≤ sA ^ n * (Cg * (sA⁻¹ * P₀)) :=
          mul_le_mul_of_nonneg_left ((hsp ▸ hfv).trans (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hpi hP₀) (by positivity))) (pow_nonneg hsA.le n)
      _ = Cg * PE := by rw [hsn]; dsimp only [P₀]; field_simp [hsA.ne', (pow_pos hsA (n - 1)).ne']
  have han : A ^ (-(1 / 2 : ℝ)) = sA⁻¹ := by rw [Real.rpow_neg hAp.le, ← Real.sqrt_eq_rpow]
  have hrt : 2 * calLambda A * (sA ^ n * (5 * P₀)) ≤ 20 * A ^ (-(1 / 2 : ℝ)) * PE := by
    rw [hsn, han]; dsimp only [P₀, calLambda]
    have he : sA / A = sA⁻¹ := by field_simp [hAp.ne', hsA.ne']; exact Real.sq_sqrt hAp.le
    rw [show 2 * (8 / (7 * A)) * (sA * sA ^ (n - 1) * (5 * (PE / sA ^ (n - 1)))) = (80 / 7) * (sA /
      A) * PE by field_simp [(pow_pos hsA (n - 1)).ne', hAp.ne']; ring, he]
    linarith only [mul_nonneg (inv_nonneg.mpr hsA.le) hPE0]
  have hfs : 2 * calLambda A * (Cg * PE) ≤ (1 / 8) * PE := by
    have h1 : 2 * calLambda A * Cg ≤ 1 / 8 := by
      unfold calLambda; rw [show 2 * (8 / (7 * A)) * Cg = 16 * Cg / (7 * A) by ring, div_le_iff₀ (by
        positivity)]; linarith
    linarith only [mul_le_mul_of_nonneg_right h1 hPE0]
  have hcs : (5 * Cm + 20) * A ^ (-(1 / 2 : ℝ)) * PE ≤ (1 / 8) * PE := by
    have hsq := (Real.sqrt_sq (by positivity : 0 ≤ 40 * (5 * Cm + 20))).symm.trans_le
      (Real.sqrt_le_sqrt (by linarith : (40 * (5 * Cm + 20)) ^ 2 ≤ A))
    have h1 : (5 * Cm + 20) * A ^ (-(1 / 2 : ℝ)) ≤ 1 / 8 := by
      rw [han, ← div_eq_mul_inv, div_le_iff₀ hsA]; linarith
    exact mul_le_mul_of_nonneg_right h1 hPE0
  have hL : 0 ≤ 2 * calLambda A := by unfold calLambda; positivity
  linarith [ht1, hrt, hfs, hcs, mul_le_mul_of_nonneg_left hft hL, hei ▸ mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hev (pow_nonneg hsA.le n)) hL]
private lemma mw_psi {n m : ℕ} (hn : 2 ≤ n) (W : Fin m → WellSpec n) :
    ∃ (ψ : Fin m → mwE n → ℝ) (G : ℝ), 0 < G ∧ (∀ i, ContDiff ℝ ∞ (ψ i) ∧
      (∀ x, 0 ≤ ψ i x ∧ ψ i x ≤ 1) ∧ (∀ x, wellRho hn (W i) i.1 x ≤ 65 / 48 → ψ i x = 1) ∧
      (∀ x, 17 / 12 ≤ wellRho hn (W i) i.1 x → ψ i x = 0)) ∧
      (∀ x, 20 * (m : ℝ) + 10 < ‖x‖ → ∀ i, 2 ≤ wellRho hn (W i) i.1 x) ∧
      (∀ x, ‖fderiv ℝ (fun y => 1 - ∑ i, ψ i y) x‖ ≤ G) := by
  let g0 : ℝ → ℝ := fun r => 1 - Real.smoothTransition (16 * (r - 65 / 48))
  let ψ : Fin m → mwE n → ℝ := fun i x => g0 (wellRho hn (W i) i.1 x)
  have h1 : ∀ r ≤ (65 / 48 : ℝ), g0 r = 1 := fun r h => by
    simp [g0, Real.smoothTransition.zero_of_nonpos (by linarith : 16 * (r - 65 / 48) ≤ 0)]
  have h0 : ∀ r, (17 / 12 : ℝ) ≤ r → g0 r = 0 := fun r h => by
    simp [g0, Real.smoothTransition.one_of_one_le (by linarith : (1 : ℝ) ≤ 16 * (r - 65 / 48))]
  have hgs : ContDiff ℝ ∞ g0 := contDiff_const.sub (Real.smoothTransition.contDiff.comp
    (contDiff_const.mul (contDiff_id.sub contDiff_const)))
  have hψ : ∀ i, ContDiff ℝ ∞ (ψ i) ∧ (∀ x, 0 ≤ ψ i x ∧ ψ i x ≤ 1) ∧
      (∀ x, wellRho hn (W i) i.1 x ≤ 65 / 48 → ψ i x = 1) ∧
      (∀ x, 17 / 12 ≤ wellRho hn (W i) i.1 x → ψ i x = 0) := fun i =>
    ⟨contDiff_iff_contDiffAt.mpr fun x => by
      rcases lt_or_ge (wellRho hn (W i) i.1 x) (65 / 48) with a | a
      · exact (contDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq (Filter.mem_of_superset
          ((wellSub_isOpen hn (W i) i.1 (65 / 48)).mem_nhds a) fun _ b => h1 _ (le_of_lt b))
      · rcases lt_or_ge (wellRho hn (W i) i.1 x) (3 / 2) with b | b
        · exact hgs.contDiffAt.comp x (wellRho_hasFDerivAt hn (W i) i.1 (by linarith)
            (lt_trans b (by norm_num))).1
        · exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq (Filter.mem_of_superset
            ((isOpen_lt continuous_const (wellRho_continuous hn (W i) i.1)).mem_nhds
              (by linarith : (17 / 12 : ℝ) < wellRho hn (W i) i.1 x)) fun _ c => h0 _ (le_of_lt c)),
     fun _ => ⟨sub_nonneg.mpr (Real.smoothTransition.le_one _),
       sub_le_self 1 (Real.smoothTransition.nonneg _)⟩, fun _ => h1 _, fun _ => h0 _⟩
  have hfar : ∀ x, 20 * (m : ℝ) + 10 < ‖x‖ → ∀ i, 2 ≤ wellRho hn (W i) i.1 x := fun x hx i =>
    not_lt.mp fun h => by
      have h5 := wellRho_lt_two_norm hn (W i) i.1 h
      have hc : ‖wellCenter n hn i.1‖ = 20 * (i.1 : ℝ) := by
        simp [wellCenter, norm_smul, PiLp.norm_single]
      have hi : (i.1 : ℝ) ≤ m := by exact_mod_cast i.2.le
      linarith [norm_sub_norm_le x (wellCenter n hn i.1)]
  let ηF : mwE n → ℝ := fun y => 1 - ∑ i, ψ i y
  have hcs : HasCompactSupport (fderiv ℝ ηF) := mw_cs0
    (isCompact_closedBall (0 : mwE n) (20 * (m : ℝ) + 10)) fun x h => by
      have e : ηF =ᶠ[nhds x] 1 := Filter.mem_of_superset
        (isClosed_closedBall.isOpen_compl.mem_nhds h) fun y hy => by
          have : 20 * (m : ℝ) + 10 < ‖y‖ := by simpa [mem_closedBall, dist_zero_right] using hy
          simp [ηF, fun i => (hψ i).2.2.2 y (by linarith [hfar y this i])]
      simp [e.fderiv_eq]
  obtain ⟨G₀, hG₀⟩ := hcs.isCompact.exists_bound_of_continuousOn
    ((contDiff_const.sub (ContDiff.sum fun i _ => (hψ i).1) : ContDiff ℝ ∞ ηF).continuous_fderiv
      (by simp)).continuousOn
  refine ⟨ψ, max G₀ 0 + 1, by positivity, hψ, hfar, fun x => ?_⟩
  by_cases h : x ∈ tsupport (fderiv ℝ ηF)
  · exact (hG₀ x h).trans (by linarith [le_max_left G₀ 0])
  · rw [image_eq_zero_of_notMem_tsupport h, norm_zero]; positivity
private lemma mw_war {n : ℕ} (hn : 2 ≤ n) (W : WellSpec n) (idx : ℕ) {A B r : ℝ}
    (hr : r ∈ Icc (15 / 16 : ℝ) (17 / 16)) {φ : mwE n → ℝ} (hφs : ContDiff ℝ ∞ φ)
    (hφp : ∀ x, 0 < φ x) (hφw : ∀ x, wellRho hn W idx x < 2 → φ x = wellPhiPt hn W idx A B x)
    (hnk : ∀ s ∈ Icc (7 / 8 : ℝ) (5 / 4), (∀ η, wellPhiRad W A B s η = wellPhiNeck W A s η) ∧
      ∀ η ∈ Icc (-1 : ℝ) 1, (1 / 2) * wellA0 W ≤ wellANeck W A s η) :
    riemannianHypersurfaceArea n (conformalMetric n φ) (wellSurf hn W idx r) =
      ENNReal.ofReal (wellAngInt W fun η => wellANeck W A r η) ∧
    0 ≤ wellAngInt W fun η => wellANeck W A r η := by
  have hpc : ContinuousOn (wellPsi0 W) (Icc (-1 : ℝ) 1) := (continuousOn_const.div
    (((wellJac_continuous W).comp (continuous_const.prodMk continuous_id)).continuousOn)
    fun _ h => (wellJac_pos W one_pos one_lt_two.le h).ne').rpow_const fun _ _ =>
      Or.inr (by positivity)
  refine ⟨wellSurf_conformal_area_eq hn W idx (r := r) (δ := (1 / 64 : ℝ))
    (a := fun p => wellANeck W A p.1 p.2) (by norm_num)
    (lt_of_lt_of_le (by norm_num : (3 * (1 / 64) : ℝ) < 15 / 16) hr.1) (by linarith [hr.2])
    hφs hφp ?_ (fun s hs η hη => lt_of_lt_of_le (mul_pos (by norm_num : (0 : ℝ) < 1 / 2)
      (wellA0_pos W)) ((hnk s ⟨by linarith [hr.1, hs.1], by linarith [hr.2, hs.2]⟩).2 η hη))
    fun x hx => ?_,
    (show (0 : ℝ) = wellAngInt W fun _ => 0 by simp [wellAngInt_const]).trans_le
      (wellAngInt_mono W continuousOn_const (continuousOn_const.mul ((continuousOn_const.add
        ((continuousOn_const.mul hpc).mul continuousOn_const)).add continuousOn_const))
        fun η hη => le_trans (mul_nonneg (by norm_num) (wellA0_pos W).le)
          ((hnk r ⟨by linarith [hr.1], by linarith [hr.2]⟩).2 η hη))⟩
  · have hjp : ContDiff ℝ ∞ fun p : ℝ × ℝ => wellJac W p.1 p.2 := by
      unfold wellJac; split_ifs
      · exact ((contDiff_const.add (contDiff_fst.mul contDiff_snd)).pow _).mul (contDiff_fst.pow _)
      · exact contDiff_fst.pow _
    have hps : ContDiffOn ℝ ∞ (wellPsi0 W) (Ioo (-2 : ℝ) 2) := fun η hη => by
      have hj : 0 < wellJac W 1 η := by
        unfold wellJac; split_ifs
        · exact mul_pos (pow_pos (by linarith [hη.1]) _) (by norm_num)
        · norm_num
      exact (((contDiffAt_const (c := wellA0 W)).fun_div (hjp.comp (contDiff_const.prodMk
        contDiff_id)).contDiffAt hj.ne').rpow_const_of_ne
        (div_pos (wellA0_pos W) hj).ne').contDiffWithinAt
    exact (contDiffOn_const.mul ((contDiffOn_const.add ((contDiffOn_const.mul
      (hps.comp contDiff_snd.contDiffOn fun _ h => h.2)).mul
      (contDiffOn_fst.sub contDiffOn_const))).add (contDiffOn_const.mul
      ((contDiffOn_fst.sub contDiffOn_const).pow 2))))
  · have hsn : wellRho hn W idx x ∈ Icc (7 / 8 : ℝ) (5 / 4) :=
      ⟨by linarith [hx.1, hr.1], by linarith [hx.2, hr.2]⟩
    have hη := wellEta_mem_Icc hn W idx x
    have hj := wellJac_pos W (r := wellRho hn W idx x)
      (by linarith [hsn.1]) (by linarith [hsn.2]) hη
    rw [hφw x (lt_of_le_of_lt hsn.2 (by norm_num))]; dsimp only [wellPhiPt]
    rw [(hnk _ hsn).1]; unfold wellPhiNeck
    rw [rpow_inv_nat_pow (div_nonneg (le_trans (mul_nonneg (by norm_num) (wellA0_pos W).le)
      ((hnk _ hsn).2 _ hη)) hj.le) (by omega), div_mul_cancel₀ _ hj.ne']
private lemma mw_cal {n m : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m) (W : Fin m → WellSpec n) (hex : ∃ S₀ :
  Finset (Fin m), ∑ i ∈ S₀, (W i).w = 1) : ∃ (φ : mwE n → ℝ) (A : ℝ), let g := conformalMetric n φ
  ContDiff ℝ ∞ φ ∧ (∀ x, 0 < φ x) ∧ 0 < A ∧ IsSmoothRiemannianMetric n g ∧ IsUniformlyEllipticMetric
  n g ∧ IsFlatOutsideCompact n g ∧ (∀ S : Finset (Fin m), ∑ i ∈ S, (W i).w = 1 → S.Nonempty ∧
  IsIsoperimetricHypersurface n g 1 A (⋃ i ∈ S, wellSurf hn (W i) i.1 1) (⋃ i ∈ S, wellSub hn (W i)
  i.1 1) ∧ IsCaccioppoliIsoperimetric n g 1 A (⋃ i ∈ S, wellSub hn (W i) i.1 1)) ∧ (∀ i : Fin m,
  HasDerivAt (fun r => (riemannianHypersurfaceArea n g (wellSurf hn (W i) i.1 r)).toReal - (8 / (7 *
  A)) * (riemannianVolume n g (wellSub hn (W i) i.1 r)).toReal) 0 1 ∧ ∀ r ∈ Icc (15 / 16 : ℝ) (17 /
  16), 2 * (W i).w * (r - 1) ^ 2 ≤ ((riemannianHypersurfaceArea n g (wellSurf hn (W i) i.1
  r)).toReal - (W i).w) - (8 / (7 * A)) * ((riemannianVolume n g (wellSub hn (W i) i.1 r)).toReal -
  (W i).w * A)) ∧ (∃ ws : mwE n → ℝ, Measurable ws ∧ (∀ x, 0 ≤ ws x) ∧ (∀ᵐ x, 0 < ws x) ∧ ∀ Ω,
  MeasurableSet Ω → Bornology.IsBounded Ω → riemannianDeGiorgiPerimeter n g Ω ≤ ENNReal.ofReal 1 →
  riemannianVolume n g Ω ≤ ENNReal.ofReal A ∧ (∃ S : Finset (Fin m), ∑ i ∈ S, (W i).w = 1 ∧ ∫ x in
  symmDiff Ω (⋃ i ∈ S, wellSub hn (W i) i.1 1), ws x ≤ A - (riemannianVolume n g Ω).toReal) ∧
  (riemannianVolume n g Ω = ENNReal.ofReal A → riemannianDeGiorgiPerimeter n g Ω = ENNReal.ofReal 1
  ∧ ∃ S : Finset (Fin m), ∑ i ∈ S, (W i).w = 1 ∧ volume (symmDiff Ω (⋃ i ∈ S, wellSub hn (W i) i.1
  1)) = 0)) ∧ (∀ P Ω, IsCompactEmbeddedHypersurface n P → IsBoundedComplementRegion n P Ω →
  riemannianHypersurfaceArea n g P ≤ ENNReal.ofReal 1 → riemannianVolume n g Ω = ENNReal.ofReal A →
  ∃ S : Finset (Fin m), ∑ i ∈ S, (W i).w = 1 ∧ P = (⋃ i ∈ S, wellSurf hn (W i) i.1 1) ∧ Ω = (⋃ i ∈
  S, wellSub hn (W i) i.1 1)) := by
  obtain ⟨S₀, hS₀⟩ := hex
  let oS : Finset (Finset (Fin m)) := Finset.univ.filter fun S => 1 < ∑ i ∈ S, (W i).w
  let ηo : ℝ := if h : oS.Nonempty then (oS.image fun S => (∑ i ∈ S, (W i).w) - 1).min' (h.image _)
    else 1
  have hηop : 0 < ηo := by
    dsimp only [ηo]; split_ifs with h
    · obtain ⟨S, hS, e⟩ := Finset.mem_image.mp (Finset.min'_mem (oS.image fun S => (∑ i ∈ S, (W
      i).w) - 1) (h.image _))
      have : 1 < ∑ i ∈ S, (W i).w := (Finset.mem_filter.mp hS).2; linarith
    · exact one_pos
  have hηol : ∀ S : Finset (Fin m), 1 < ∑ i ∈ S, (W i).w → 1 + ηo ≤ ∑ i ∈ S, (W i).w := fun S hS =>
    by
      have hm : S ∈ oS := Finset.mem_filter.mpr ⟨Finset.mem_univ S, hS⟩
      have h : ηo ≤ (∑ i ∈ S, (W i).w) - 1 := by
        have ho : oS.Nonempty := ⟨S, hm⟩
        change (if h : oS.Nonempty then _ else _) ≤ _; rw [dif_pos ho]
        exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hm)
      linarith
  let uS : Finset (Finset (Fin m)) := Finset.univ.filter fun S => ∑ i ∈ S, (W i).w < 1
  have hune : uS.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩⟩
  let ηu := (uS.image fun S => 1 - ∑ i ∈ S, (W i).w).min' (hune.image _); have hηup : 0 < ηu := by
    obtain ⟨S, hS, e⟩ := Finset.mem_image.mp (Finset.min'_mem (uS.image fun S => 1 - ∑ i ∈ S, (W
      i).w) (hune.image _))
    have : ∑ i ∈ S, (W i).w < 1 := (Finset.mem_filter.mp hS).2; linarith
  have hηul : ∀ S : Finset (Fin m), ∑ i ∈ S, (W i).w < 1 → ∑ i ∈ S, (W i).w ≤ 1 - ηu := fun S hS =>
    by
      have := Finset.min'_le (uS.image fun T => 1 - ∑ i ∈ T, (W i).w) _ (Finset.mem_image_of_mem _
        (Finset.mem_filter.mpr ⟨Finset.mem_univ S, hS⟩))
      linarith
  choose ri A₀ Cc Co hpk using fun i : Fin m => singleWell_calibration_package hn (W i) i.1 (κ := ηo
    / (2 * (m : ℝ) * wellOmega (W i))) (div_pos hηop (mul_pos (by positivity) (wellOmega_pos (W
    i))))
  let ψc : ℝ → ℝ := fun s => 1 - Real.smoothTransition ((s - 65 / 48) / (1 / 16))
  let ψ : Fin m → mwE n → ℝ := fun i x => if 4 / 3 < wellRho hn (W i) i.1 x ∧ wellRho hn (W i) i.1 x
    < 3 / 2 then ψc (wellRho hn (W i) i.1 x) else if wellRho hn (W i) i.1 x ≤ 4 / 3 then 1 else 0
  obtain ⟨ψ, G, hGp, hψ, hfar, hGg⟩ := mw_psi hn W
  let A : ℝ := max (1 + ∑ i, A₀ i) (max ((40 * (5 * (1 + ∑ i, Co i) + 20)) ^ 2 + 1) (40 * (1 + 5 *
    G) ^ ((n : ℝ) / ((n : ℝ) - 1)) + 1))
  have hA0n : ∀ j, 0 ≤ A₀ j := fun j => le_trans zero_le_one (hpk j).2.2.1
  have hAp : 0 < A := lt_of_lt_of_le one_pos ((le_add_of_nonneg_right (Finset.sum_nonneg fun j _ =>
    hA0n j)).trans (le_max_left _ _))
  have hsA : 0 < Real.sqrt A := Real.sqrt_pos.mpr hAp
  choose B hB using fun i => (hpk i).2.2.2.2.2.2 A ((le_add_of_nonneg_of_le zero_le_one
    (Finset.single_le_sum (fun j _ => hA0n j) (Finset.mem_univ i))).trans (le_max_left _ _))
  let φ := multiWellPhi hn W A B; let g := conformalMetric n φ
  have hφw : ∀ (i : Fin m) x, wellRho hn (W i) i.1 x < 2 → φ x = wellPhiPt hn (W i) i.1 A (B i) x :=
    fun i x hx => by
      dsimp only [φ, multiWellPhi]; rw [Finset.sum_eq_single i (fun j _ hji => by
        rw [(hB j).2.2.2.2.2.1 x (by linarith [mw_oth hn W hji hx]), sub_self])
        (fun h => absurd (Finset.mem_univ i) h)]; ring
  have hφe : ∀ x, (∀ i, 4 / 3 ≤ wellRho hn (W i) i.1 x) → φ x = Real.sqrt A := fun x hx => by
    dsimp only [φ, multiWellPhi]
    rw [Finset.sum_eq_zero fun i _ => sub_eq_zero.mpr ((hB i).2.2.2.2.2.1 x (hx i)), add_zero]
  have hφs : ContDiff ℝ ∞ φ := contDiff_const.add (ContDiff.sum fun i _ => (hB i).2.1.sub
    contDiff_const)
  choose c1i c2i hc1p _ hcb using fun i => (hB i).2.2.2.1
  have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  let c₁ := min (Real.sqrt A) ((Finset.univ.image c1i).min' (hne.image _))
  let c₂ := max (Real.sqrt A) ((Finset.univ.image c2i).max' (hne.image _))
  have hc1 : 0 < c₁ := lt_min hsA (by
    obtain ⟨i, _, e⟩ := Finset.mem_image.mp (Finset.min'_mem _ (hne.image c1i)); exact e ▸ hc1p i)
  have hcbd : ∀ x, c₁ ≤ φ x ∧ φ x ≤ c₂ := fun x => by
    by_cases h : ∃ i, wellRho hn (W i) i.1 x < 4 / 3
    · obtain ⟨i, hi⟩ := h; rw [hφw i x (lt_trans hi (by norm_num))]
      exact ⟨(min_le_right _ _).trans ((Finset.min'_le _ _ (Finset.mem_image_of_mem _
        (Finset.mem_univ i))).trans (hcb i x).1), (hcb i x).2.trans ((Finset.le_max' _ _
        (Finset.mem_image_of_mem _ (Finset.mem_univ i))).trans (le_max_right _ _))⟩
    · rw [hφe x fun i => not_lt.mp fun g => h ⟨i, g⟩]; exact ⟨min_le_left _ _, le_max_left _ _⟩
  have hφp : ∀ x, 0 < φ x := fun x => lt_of_lt_of_le hc1 (hcbd x).1
  have hwar := fun i (r : ℝ) hr =>
    mw_war hn (W i) i.1 (r := r) hr hφs hφp (hφw i) (hB i).2.2.2.2.2.2.2.2.2.1
  have hcav : ∀ S : Finset (Fin m), S.Nonempty → riemannianHypersurfaceArea n g (⋃ i ∈ S, wellSurf
    hn (W i) i.1 1) = ENNReal.ofReal (∑ i ∈ S, (W i).w) ∧ riemannianVolume n g (⋃ i ∈ S, wellSub hn
    (W i) i.1 1) = ENNReal.ofReal ((∑ i ∈ S, (W i).w) * A) := fun S hSn => by
    refine ⟨?_, ?_⟩
    · rw [conformalMetric_hypersurfaceArea (by omega) (mw_cl hn W S hSn).1 hφp,
      lintegral_biUnion_finset (s := S) (t := fun i => wellSurf hn (W i) i.1 1) (fun i _ j _ h =>
      (mw_disj hn W h).mono (fun y (e : wellRho hn (W i) i.1 y = 1) => show wellRho hn (W i) i.1 y <
      2 by
              linarith)
            fun y (e : wellRho hn (W j) j.1 y = 1) => show wellRho hn (W j) j.1 y < 2 by
              linarith) fun i _ =>
          (isClosed_eq (wellRho_continuous hn _ _) continuous_const).measurableSet,
        Finset.sum_congr rfl fun i _ => by
          rw [← conformalMetric_hypersurfaceArea (by omega) (wellSurf_isHypersurface_and_connected
            hn (W i) i.1 one_pos one_lt_two).1 hφp,
            (hwar i 1 (by norm_num)).1, show (fun η => wellANeck
            (W i) A 1 η) = fun _ => wellA0 (W i) by ext; simp [wellANeck], wellAngInt_const, wellA0,
            mul_div_cancel₀ _ (wellOmega_pos (W i)).ne'],
        ← ENNReal.ofReal_sum_of_nonneg fun i _ => (W i).hw_pos.le]
    · rw [conformalMetric_volume hφp, lintegral_biUnion_finset (fun i _ j _ h => wellSub_disjoint hn
      (W i) (W j) (Fin.val_ne_of_ne h) one_lt_two.le one_lt_two.le) fun i _ => (wellSub_isOpen hn _
      _ 1).measurableSet, Finset.sum_congr rfl fun i _ => by
          rw [← conformalMetric_volume hφp, conformalMetric_volume_eq_ofReal hφs.continuous hφp
            (wellSub_isOpen hn _ _ 1).measurableSet (wellSub_isBounded hn _ _ one_lt_two.le),
            setIntegral_congr_fun (wellSub_isOpen hn _ _ 1).measurableSet fun x hx => congrArg (fun
            t : ℝ => t ^ n) (hφw i x (lt_trans hx one_lt_two)), (hB i).2.2.2.2.2.2.1],
        ← ENNReal.ofReal_sum_of_nonneg fun i _ => mul_nonneg (W i).hw_pos.le hAp.le, Finset.sum_mul]
  let wr : mwE n → ℝ := fun x => min 1 ((1 - ∑ i, (wellAnn hn (W i) i.1 (ri i) (4 / 3)).indicator
    (fun _ => (1 : ℝ)) x) + ∑ i, (wellAnn hn (W i) i.1 (ri i) (4 / 3)).indicator (fun y => |calSigma
    (wellRho hn (W i) i.1 y - 1)|) x)
  have hwr_on : ∀ (i : Fin m) x, x ∈ wellAnn hn (W i) i.1 (ri i) (4 / 3) → wr x = min 1 |calSigma
    (wellRho hn (W i) i.1 x - 1)| := fun i x hx => by
    have ho : ∀ j, j ≠ i → x ∉ wellAnn hn (W j) j.1 (ri j) (4 / 3) := fun j h g => by
      linarith [mw_oth hn W h (lt_trans hx.2 (by norm_num)), g.2]
    dsimp only [wr]; rw [Finset.sum_eq_single i (fun j _ h => indicator_of_notMem (ho j h) _) (fun h
      => absurd (Finset.mem_univ i) h), Finset.sum_eq_single i (fun j _ h => indicator_of_notMem (ho
      j h) _) (fun h => absurd (Finset.mem_univ i) h), indicator_of_mem hx, indicator_of_mem hx,
      sub_self, zero_add]
  have hwr_off : ∀ x, (∀ i, x ∉ wellAnn hn (W i) i.1 (ri i) (4 / 3)) → wr x = 1 := fun x hx => by
    dsimp only [wr]; rw [Finset.sum_eq_zero fun i _ => indicator_of_notMem (hx i) _,
      Finset.sum_eq_zero fun i _ => indicator_of_notMem (hx i) _, sub_zero, add_zero, min_self]
  let ws : mwE n → ℝ := fun x => wr x * φ x ^ n; have hwm : Measurable ws := (measurable_const.min
    ((measurable_const.sub (Finset.measurable_sum _ fun i _ => measurable_const.indicator
    (wellAnn_isOpen hn _ _ _ _).measurableSet)).add (Finset.measurable_sum _ fun i _ =>
    (calSigma_props.1.continuous.comp ((wellRho_continuous hn
        _ _).sub
        continuous_const)).abs.measurable.indicator
        (wellAnn_isOpen hn _ _ _ _).measurableSet))).mul (hφs.continuous.pow n).measurable
  have hwn : ∀ x, 0 ≤ ws x := fun x => mul_nonneg (by
    by_cases h : ∃ i, x ∈ wellAnn hn (W i) i.1 (ri i) (4 / 3)
    · obtain ⟨i, hi⟩ := h; rw [hwr_on i x hi]; positivity
    · rw [hwr_off x fun i g => h ⟨i, g⟩]; exact zero_le_one) (pow_nonneg (hφp x).le n)
  have hwap : ∀ᵐ x, 0 < ws x := by
    filter_upwards [compl_mem_ae_iff.mpr (measure_iUnion_null fun i : Fin m =>
      volume_eq_zero_of_hypersurface (by omega) (wellSurf_isHypersurface_and_connected hn (W i) i.1
      one_pos one_lt_two).1)] with x hx
    refine mul_pos ?_ (pow_pos (hφp x) n)
    by_cases h : ∃ i, x ∈ wellAnn hn (W i) i.1 (ri i) (4 / 3)
    · obtain ⟨i, hi⟩ := h; rw [hwr_on i x hi]
      exact lt_min one_pos (calSigma_props.2.2.2.2.2.1 _ (sub_ne_zero.mpr fun e => hx
        (mem_iUnion.mpr ⟨i, e⟩)))
    · rw [hwr_off x fun i g => h ⟨i, g⟩]; exact one_pos
  let Ee := {x : mwE n | ∀ i, 4 / 3 < wellRho hn (W i) i.1 x}
  let cw := min 1 (ηu / 16); have hcwp : 0 < cw := lt_min one_pos (div_pos hηup (by norm_num))
  have hstab : ∀ Ω, MeasurableSet Ω → Bornology.IsBounded Ω → riemannianDeGiorgiPerimeter n g Ω ≤
    ENNReal.ofReal 1 → riemannianVolume n g Ω ≤ ENNReal.ofReal A ∧ (∃ S : Finset (Fin m), ∑ i ∈ S,
    (W i).w = 1 ∧ ∫ x in symmDiff Ω (⋃ i ∈ S, wellSub hn (W i) i.1 1), cw * ws x ≤ A -
    (riemannianVolume n g Ω).toReal) ∧ (riemannianVolume n g Ω = ENNReal.ofReal A →
    riemannianDeGiorgiPerimeter n g Ω = ENNReal.ofReal 1 ∧ ∃ S : Finset (Fin m), ∑ i ∈ S, (W i).w =
    1 ∧ volume (symmDiff Ω (⋃ i ∈ S, wellSub hn (W i) i.1 1)) = 0) := fun Ω hΩ hbdd hPer => by
    let S := Finset.univ.filter fun i : Fin m => (1 / 2) * volume.real (wellSub hn (W i) i.1 (ri i))
      < volume.real (Ω ∩ wellSub hn (W i) i.1 (ri i))
    let Pt := (riemannianDeGiorgiPerimeter n g Ω).toReal
    have hPlt : riemannianDeGiorgiPerimeter n g Ω < ⊤ := lt_of_le_of_lt hPer ENNReal.ofReal_lt_top
    have hP1 : Pt ≤ 1 := by simpa using ENNReal.toReal_mono ENNReal.ofReal_ne_top hPer
    have hsubP : ∀ U, riemannianRelativePerimeter n g Ω U ≤ riemannianDeGiorgiPerimeter n g Ω := fun
      U => by
        have h : (∑ _ ∈ ({0} : Finset ℕ), riemannianRelativePerimeter n g Ω U) ≤
          riemannianRelativePerimeter n g Ω univ := riemannianRelativePerimeter_sum_le ({0} : Finset
          ℕ) (fun _ => U) (fun _ _ => subset_univ _) (by simp [PairwiseDisjoint])
        rwa [Finset.sum_singleton] at h
    have hKc : ∀ i, riemannianRelativePerimeter n g Ω (wellSub hn (W i) i.1 (3 / 4)) < ⊤ := fun i =>
      lt_of_le_of_lt (hsubP _) hPlt
    have hEc : riemannianRelativePerimeter n g Ω Ee < ⊤ := lt_of_le_of_lt (hsubP _) hPlt
    let PK : Fin m → ℝ := fun i => (riemannianRelativePerimeter n g Ω (wellSub hn (W i) i.1 (3 /
      4))).toReal
    let PE := (riemannianRelativePerimeter n g Ω Ee).toReal
    have heuc : ∀ {U c P}, 0 < c → (∀ x ∈ U, c ≤ φ x) → riemannianRelativePerimeter n g Ω U =
      ENNReal.ofReal P → riemannianRelativePerimeter n (conformalMetric n fun _ => 1) Ω U ≤
      ENNReal.ofReal (P / c ^ (n - 1)) := fun {U c P} hc hle he => by
      have hm := conformal_relativePerimeter_ge_mul_euclidean (Ω := Ω) (U := U) hφs hφp hc hle
      rw [he, show P = c ^ (n - 1) * (P / c ^ (n - 1)) from (mul_div_cancel₀ _ (pow_pos hc
        _).ne').symm, ENNReal.ofReal_mul (pow_nonneg hc.le _)] at hm
      exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr (pow_pos hc _)).ne'
        ENNReal.ofReal_ne_top).mp hm
    have hminK : ∀ i, min (volume.real (Ω ∩ wellSub hn (W i) i.1 (ri i))) (volume.real (wellSub hn
      (W i) i.1 (ri i) \ Ω)) ≤ Cc i * (PK i / B i ^ (n - 1)) := fun i => (hpk i).2.2.2.2.2.1 Ω _ hΩ
      (div_nonneg ENNReal.toReal_nonneg (pow_nonneg (hB i).1.le
        _)) (heuc (hB i).1 (fun x hx => by
          exact le_of_eq (((hφw i x (lt_trans hx (by norm_num))).trans ((hB i).2.2.2.2.1 x (le_of_lt
            hx))).symm))
          (ENNReal.ofReal_toReal (hKc i).ne).symm)
    have htotK : ∀ i, volume.real (wellSub hn (W i) i.1 (ri i) \ Ω) + volume.real (Ω ∩ wellSub hn (W
      i) i.1 (ri i)) = volume.real (wellSub hn (W i) i.1 (ri i)) := fun i => by
      have hfi : ∀ T ⊆ wellSub hn (W i) i.1 (ri i), volume T ≠ ⊤ := fun T hT => ((wellSub_isBounded
        hn (W i) i.1 le_rfl).subset fun x hx => lt_trans (show wellRho hn (W i) i.1 x < ri i from hT
        hx) (by linarith [(hpk i).2.1])).measure_lt_top.ne
      rw [inter_comm, ← measureReal_union disjoint_sdiff_inter ((wellSub_isOpen hn _ _
        _).measurableSet.inter
        hΩ) (hfi _ sdiff_subset)
        (hfi _ inter_subset_left), sdiff_union_inter]
    have hex_abs := mw_ea hn W Co (fun i => (hpk i).2.2.2.2.1) hGp hAp ((le_max_left _ _).trans
      (le_max_right _ _)) ((le_max_right _ _).trans (le_max_right _ _)) ψ hψ hGg hφe hΩ hbdd
      ENNReal.toReal_nonneg ((ENNReal.toReal_mono hPlt.ne (hsubP _)).trans hP1) (heuc hsA (fun x hx
      => (hφe x fun i => (hx i).le).ge) (ENNReal.ofReal_toReal hEc.ne).symm)
    have hL0 : 0 ≤ calLambda A := by unfold calLambda; positivity
    let ti : Fin m → ℝ := fun i => if i ∈ S then (W i).w + calLambda A * ((∫ x in Ω ∩ wellAnn hn (W
      i) i.1 (ri i) (4 / 3), φ x ^ n) - (∫ x in wellAnn hn (W i) i.1 (ri i) 1, φ x ^ n)) + calLambda
      A * (∫ x in symmDiff Ω (wellSub hn (W i) i.1 1) ∩ wellAnn hn (W i) i.1 (ri i) (4 / 3),
            |calSigma (wellRho hn (W i) i.1 x - 1)| * φ x ^ n)
      else 2 * calLambda A * (∫ x in Ω ∩ (wellSub hn (W i) i.1 (ri i) ∪ wellAnn hn (W i) i.1 (ri i)
        (4 / 3)), φ x ^ n)
    have hpick : ∀ i, ∃ Z, (ContDiff ℝ ∞ Z ∧ HasCompactSupport Z ∧ (∀ x, x ∉ wellAnn hn (W i) i.1 (1
      / 2) (17 / 12) → Z x = 0) ∧ (∀ x, ‖Z x‖ ≤ wellPhiPt hn (W i) i.1 A (B i) x ^ (n - 1)) ∧ (∀ x ∈
      wellSub hn (W i) i.1 (3 / 4), ‖Z x‖ ≤ (1 / 2) * wellPhiPt hn (W i) i.1 A (B i) x ^ (n - 1)) ∧
      (∀ x, 4 / 3 < wellRho hn (W i) i.1 x → ‖Z x‖ ≤ (1 / 2) * wellPhiPt hn (W i) i.1 A (B i) x ^ (n
      - 1))) ∧ ti i - (1 / 4) * PK i - Co i * A ^ (-(1 / 2 : ℝ)) * Real.sqrt A ^ (n - 1) *
      volume.real (Ω ∩ wellAnn hn (W i) i.1 (4 / 3) (17 / 12)) ≤ ∫ x in Ω, euclideanDivergence n Z x
      := fun i => by
      have hp := (hB i).2.2.2.2.2.2.2.2.2.2.2 Ω hΩ
      have hcg : ∀ T, (∀ x ∈ T, x ∈ wellSub hn (W i) i.1 2) → MeasurableSet T → ∫ x in T, wellPhiPt
        hn (W i) i.1 A (B i) x ^ n = ∫ x in T, φ x ^ n := fun T hT hm => setIntegral_congr_fun hm
        fun x hx => congrArg (fun t : ℝ => t ^ n) (hφw i x (hT x hx)).symm
      by_cases hi : i ∈ S
      · obtain ⟨Z, a, b, c, d, e, f, hg⟩ := hp.1
        refine ⟨Z, ⟨a, b, c, d, e, f⟩, ?_⟩
        dsimp only [ti]; rw [if_pos hi]
        have hc : volume.real (wellSub hn (W i) i.1 (ri i) \ Ω) ≤ Cc i * (PK i / B i ^ (n - 1)) :=
          by
          have := hminK i; rwa [min_eq_right (by linarith [(Finset.mem_filter.mp hi).2, htotK i])]
            at this
        have hpk' : (1 / 4) * B i ^ (n - 1) * (volume.real (wellSub hn (W i) i.1 (ri i) \ Ω) / Cc i)
          ≤ (1 / 4) * PK i := by
          have := mul_le_mul_of_nonneg_left ((div_le_iff₀ (hpk i).2.2.2.1).mpr (mul_comm (Cc i) _ ▸
            hc)) (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4) (pow_nonneg (hB i).1.le (n - 1)))
          rwa [mul_assoc (1 / 4 : ℝ) (B i ^ (n - 1)) (PK i / _), mul_div_cancel₀ _ (pow_pos (hB i).1
            _).ne'] at this
        rw [hcg _ (fun _ h => lt_trans h.2.2 (by norm_num)) (hΩ.inter (wellAnn_isOpen hn _ _ _
              _).measurableSet),
            hcg _ (fun _ h => lt_trans h.2 one_lt_two) (wellAnn_isOpen hn _ _ _ _).measurableSet,
            setIntegral_congr_fun ((hΩ.symmDiff (wellSub_isOpen hn _ _ 1).measurableSet).inter
              (wellAnn_isOpen hn _ _ _
              _).measurableSet) fun x hx => by
              exact congrArg (fun t : ℝ => |calSigma (wellRho hn (W i) i.1 x - 1)| * t ^ n) (hφw i x
                (lt_trans hx.2.2 (by norm_num))).symm] at hg
        linarith
      · obtain ⟨Z, a, b, c, d, e, f, hg⟩ := hp.2
        refine ⟨Z, ⟨a, b, c, d, e, f⟩, ?_⟩
        dsimp only [ti]; rw [if_neg hi]
        have hle := not_lt.mp fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
        have hc : volume.real (Ω ∩ wellSub hn (W i) i.1 (ri i)) ≤ Cc i * (PK i / B i ^ (n - 1)) :=
          by
          have := hminK i; rwa [min_eq_left (by linarith [htotK i])] at this
        have hct : 2 * calLambda A * (∫ x in Ω ∩ wellSub hn (W i) i.1 (ri i), φ x ^ n) ≤ (1 / 4) *
          PK i := by
          rw [setIntegral_congr_fun (hΩ.inter (wellSub_isOpen hn _ _ _).measurableSet) fun x hx =>
            by
              have hxr : wellRho hn (W i) i.1 x < ri i := hx.2
              exact congrArg (fun t : ℝ => t ^ n) ((hφw i x (by linarith [(hpk i).2.1])).trans ((hB
                i).2.2.2.2.1 x (by linarith [(hpk i).2.1]))),
            setIntegral_const, smul_eq_mul, mul_comm (volume.real _)]
          calc 2 * calLambda A * (B i ^ n * volume.real (Ω ∩ wellSub hn (W i) i.1 (ri i)))
              ≤ (2 * calLambda A * B i ^ n * Cc i) * (PK i / B i ^ (n - 1)) := by
                linarith [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hc (pow_nonneg (hB
                  i).1.le n)) (mul_nonneg zero_le_two hL0)]
            _ ≤ (1 / 4) * B i ^ (n - 1) * (PK i / B i ^ (n - 1)) := mul_le_mul_of_nonneg_right (hB
              i).2.2.2.2.2.2.2.2.1 (div_nonneg ENNReal.toReal_nonneg (pow_nonneg (hB i).1.le _))
            _ = (1 / 4) * PK i := by rw [mul_assoc, mul_div_cancel₀ _ (pow_pos (hB i).1 _).ne']
        have hio : IntegrableOn (fun x => φ x ^ n) Ω := ((hφs.continuous.pow
          n).continuousOn.integrableOn_compact hbdd.isCompact_closure).mono_set subset_closure
        rw [inter_union_distrib_left, setIntegral_union (disjoint_left.mpr fun _ p q => not_lt.mpr
          p.2.le q.2.1) (hΩ.inter (wellAnn_isOpen hn _ _ _ _).measurableSet) (hio.mono_set
          inter_subset_left) (hio.mono_set inter_subset_left), mul_add]
        rw [hcg _ (fun _ h => lt_trans h.2.2 (by norm_num)) (hΩ.inter (wellAnn_isOpen hn _ _ _
          _).measurableSet)] at hg
        linarith
    choose Zi hZv hZg using hpick
    have hsp := mw_sp hn W hφs hφp hφw hΩ ENNReal.toReal_nonneg (by rw [ENNReal.ofReal_toReal
      hPlt.ne]) hKc hEc Zi hZv
    have hsg := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hZg i
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum] at hsg
    have hts : ∑ i, ti i = (∑ i ∈ S, (W i).w) + (∑ i ∈ S, calLambda A * ((∫ x in Ω ∩ wellAnn hn (W
      i) i.1 (ri i) (4 / 3), φ x ^ n) - (∫ x in wellAnn hn (W i) i.1 (ri i) 1, φ x ^ n))) + (∑ i ∈
      S, calLambda A * (∫ x in symmDiff Ω (wellSub hn (W i) i.1 1) ∩ wellAnn hn (W i) i.1 (ri i) (4
      / 3), |calSigma (wellRho hn (W i) i.1 x - 1)| * φ x ^ n)) + (∑ i ∈ Finset.univ \ S, 2 *
      calLambda A * (∫ x in Ω ∩ (wellSub hn (W i) i.1 (ri i) ∪ wellAnn hn (W i) i.1 (ri i) (4 / 3)),
      φ x ^ n)) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ S),
        show Finset.univ.filter (· ∈ S) = S by ext; simp,
        show Finset.univ.filter (· ∉ S) = Finset.univ \ S by ext; simp,
        Finset.sum_congr rfl fun i hi => if_pos hi,
        Finset.sum_congr rfl fun i hi => if_neg (Finset.mem_sdiff.mp hi).2]
      simp only [Finset.sum_add_distrib]
    have hraw : (∑ i, ti i) + 2 * calLambda A * (∫ x in Ω ∩ Ee, φ x ^ n) ≤ Pt := by
      linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => (ENNReal.toReal_nonneg : 0 ≤ PK i),
        (ENNReal.toReal_nonneg : 0 ≤ PE)]
    rw [hts] at hraw; have hWS : ∑ i ∈ S, (W i).w ≤ 1 := not_lt.mp fun hgt => by
      have has : ∑ i ∈ S, calLambda A * (∫ x in wellAnn hn (W i) i.1 (ri i) 1, φ x ^ n) ≤ ηo / 2 :=
        ((Finset.sum_le_univ_sum_of_nonneg fun i => mul_nonneg hL0 (setIntegral_nonneg
        (wellAnn_isOpen hn _ _ _ _).measurableSet fun x _ => pow_nonneg (hφp x).le n)).trans
        (Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => show _ ≤ ηo / (2 * (m : ℝ)) by
          have hb := (hB i).2.2.2.2.2.2.2.1
          rw [setIntegral_congr_fun (wellAnn_isOpen hn _ _ _ _).measurableSet fun x hx => congrArg
            (fun t : ℝ => t ^ n) (hφw i x (lt_trans hx.2 one_lt_two)).symm] at hb
          exact hb.trans_eq (by
            have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
            field_simp [(wellOmega_pos (W i)).ne', hm0]))).trans_eq (by
          have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; field_simp [hm0])
      have hss : ∑ i ∈ S, calLambda A * ((∫ x in Ω ∩ wellAnn hn (W i) i.1 (ri i) (4 / 3), φ x ^ n) -
        (∫ x in wellAnn hn (W i) i.1 (ri i) 1, φ x ^ n)) = (∑ i ∈ S, calLambda A * ∫ x in Ω ∩
        wellAnn hn (W i) i.1 (ri i) (4 / 3), φ x ^ n) - (∑ i ∈ S, calLambda A * ∫ x in wellAnn hn (W
        i) i.1 (ri i) 1, φ x ^ n) := by
        simp_rw [mul_sub]; exact Finset.sum_sub_distrib _ _
      have hi0 : ∀ T, MeasurableSet T → 0 ≤ ∫ x in T, φ x ^ n := fun T hm => setIntegral_nonneg hm
        fun x _ => pow_nonneg (hφp x).le n
      have h1n : 0 ≤ ∑ i ∈ S, calLambda A *
          ∫ x in Ω ∩ wellAnn hn (W i) i.1 (ri i) (4 / 3), φ x ^ n :=
        Finset.sum_nonneg fun i _ => mul_nonneg hL0 (hi0 _
          (hΩ.inter (wellAnn_isOpen hn (W i) i.1 (ri i) (4 / 3)).measurableSet))
      have h2n : 0 ≤ ∑ i ∈ S, calLambda A * ∫ x in symmDiff Ω (wellSub hn (W i) i.1 1) ∩
          wellAnn hn (W i) i.1 (ri i) (4 / 3), |calSigma (wellRho hn (W i) i.1 x - 1)| * φ x ^ n :=
        Finset.sum_nonneg fun i _ => mul_nonneg hL0 (setIntegral_nonneg
          ((hΩ.symmDiff (wellSub_isOpen hn (W i) i.1 1).measurableSet).inter
            (wellAnn_isOpen hn (W i) i.1 (ri i) (4 / 3)).measurableSet)
          fun x _ => mul_nonneg (abs_nonneg _) (pow_nonneg (hφp x).le n))
      have h3n : 0 ≤ ∑ i ∈ Finset.univ \ S, 2 * calLambda A * ∫ x in Ω ∩
          (wellSub hn (W i) i.1 (ri i) ∪ wellAnn hn (W i) i.1 (ri i) (4 / 3)), φ x ^ n :=
        Finset.sum_nonneg fun i _ => mul_nonneg (mul_nonneg zero_le_two hL0) (hi0 _ (hΩ.inter
          ((wellSub_isOpen hn (W i) i.1 (ri i)).union
            (wellAnn_isOpen hn (W i) i.1 (ri i) (4 / 3))).measurableSet))
      have h4n := mul_nonneg (mul_nonneg zero_le_two hL0) (hi0 _ (hΩ.inter (mw_eo hn W (4 /
        3)).measurableSet))
      linarith [hηop, hP1, hraw, has, hss, hηol S hgt, h1n, h2n, h3n, h4n]
    have hin : (∫ x in Ω, φ x ^ n) + (∫ x in symmDiff Ω (⋃ i ∈ S, wellSub hn (W i) i.1 1), ws x) +
      ((1 - ∑ i ∈ S, (W i).w) / 8) * A + ((7 * A) / 8) * (1 - Pt) ≤ A := by
      have := mw_dc hn W ri (fun i =>
      ⟨(hpk i).1, (hpk i).2.1⟩) hAp hφs.continuous hφp (fun i => (setIntegral_congr_fun
      (wellSub_isOpen hn _ _ 1).measurableSet fun x hx => congrArg (fun t : ℝ => t ^ n) (hφw i x
      (lt_trans hx one_lt_two))).trans (hB i).2.2.2.2.2.2.1) hΩ hbdd S ws hwm hwn (fun x =>
      mul_le_of_le_one_left (pow_nonneg (hφp x).le n) (min_le_left _ _)) (fun i x hx =>
      mul_le_mul_of_nonneg_right ((hwr_on i x hx).trans_le (min_le_right _ _)) (pow_nonneg (hφp
      x).le n)) hraw; linarith
    have hve := conformalMetric_volume_eq_ofReal hφs.continuous hφp hΩ hbdd
    have hvt : (riemannianVolume n g Ω).toReal = ∫ x in Ω, φ x ^ n := by
      rw [hve, ENNReal.toReal_ofReal (setIntegral_nonneg hΩ fun x _ => pow_nonneg (hφp x).le n)]
    have hmS : ∀ T : Finset (Fin m), MeasurableSet (⋃ i ∈ T, wellSub hn (W i) i.1 1) := fun T =>
      T.measurableSet_biUnion fun i _ => (wellSub_isOpen hn _ _ 1).measurableSet
    have hbS : ∀ T : Finset (Fin m), Bornology.IsBounded (⋃ i ∈ T, wellSub hn (W i) i.1 1) := fun T
      => (Bornology.isBounded_biUnion T.finite_toSet).mpr fun i _ => wellSub_isBounded hn _ _
      one_lt_two.le
    have hwi0 : 0 ≤ ∫ x in symmDiff Ω (⋃ i ∈ S, wellSub hn (W i) i.1 1), ws x := setIntegral_nonneg
      (hΩ.symmDiff (hmS S)) fun x _ => hwn x
    have hP1 : (riemannianDeGiorgiPerimeter n g Ω).toReal ≤ 1 := by
      simpa using ENNReal.toReal_mono ENNReal.ofReal_ne_top hPer
    have hd1 : 0 ≤ ((1 - ∑ i ∈ S, (W i).w) / 8) * A := mul_nonneg (by linarith) hAp.le
    have hd2 : 0 ≤ ((7 * A) / 8) * (1 - (riemannianDeGiorgiPerimeter n g Ω).toReal) := mul_nonneg
      (by positivity) (by linarith)
    refine ⟨hve ▸ ENNReal.ofReal_le_ofReal (by linarith), ?_, fun heq => ?_⟩
    · rcases eq_or_lt_of_le hWS with h1 | hlt
      · refine ⟨S, h1, ?_⟩; rw [hvt, integral_const_mul]
        linarith [mul_le_of_le_one_left hwi0 (min_le_left 1 (ηu / 16))]
      · refine ⟨S₀, hS₀, ?_⟩
        rw [hvt, integral_const_mul]
        have hSne : S₀.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun e => by simp [e] at hS₀
        have hv0 := (hcav S₀ hSne).2
        rw [hS₀, one_mul, conformalMetric_volume_eq_ofReal hφs.continuous hφp (hmS S₀) (hbS S₀)]
          at hv0
        have hv0' : ∫ x in ⋃ i ∈ S₀, wellSub hn (W i) i.1 1, φ x ^ n = A :=
          (ENNReal.ofReal_eq_ofReal_iff (setIntegral_nonneg (hmS S₀) fun x _ => pow_nonneg (hφp
          x).le n) hAp.le).mp hv0
        have hiu : IntegrableOn (fun x => φ x ^ n) (Ω ∪ ⋃ i ∈ S₀, wellSub hn (W i) i.1 1) :=
          ((hφs.continuous.pow n).continuousOn.integrableOn_compact
            (hbdd.union (hbS S₀)).isCompact_closure).mono_set subset_closure
        have hsub : symmDiff Ω (⋃ i ∈ S₀, wellSub hn (W i) i.1 1) ⊆ Ω ∪ ⋃ i ∈ S₀, wellSub hn (W i)
          i.1 1 := fun _ h => h.elim (Or.inl ·.1) (Or.inr ·.1)
        have hle2 : ∫ x in symmDiff Ω (⋃ i ∈ S₀, wellSub hn (W i) i.1 1), ws x ≤ (∫ x in Ω, φ x ^ n)
          + A := ((setIntegral_mono_on ((hiu.mono_set hsub).mono' hwm.aestronglyMeasurable
          (Eventually.of_forall fun x => (Real.norm_of_nonneg (hwn x)).trans_le
          (mul_le_of_le_one_left (pow_nonneg (hφp x).le n) (min_le_left _ _)))) (hiu.mono_set hsub)
          (hΩ.symmDiff (hmS S₀)) fun x _ => mul_le_of_le_one_left (pow_nonneg (hφp x).le n)
          (min_le_left _ _)).trans (setIntegral_mono_set hiu (Eventually.of_forall fun x =>
          pow_nonneg (hφp x).le n) hsub.eventuallyLE)).trans (by
            rw [← union_sdiff_self, setIntegral_union disjoint_sdiff_right ((hmS S₀).diff hΩ)
              (hiu.mono_set subset_union_left) (hiu.mono_set (sdiff_subset.trans
                subset_union_right))]
            have hdle : ∫ x in (⋃ i ∈ S₀, wellSub hn (W i) i.1 1) \ Ω, φ x ^ n ≤
                ∫ x in ⋃ i ∈ S₀, wellSub hn (W i) i.1 1, φ x ^ n :=
              setIntegral_mono_set (hiu.mono_set subset_union_right)
                (Eventually.of_forall fun x => pow_nonneg (hφp x).le n)
                  sdiff_subset.eventuallyLE
            linarith [hdle, hv0'])
        have h0' : 0 ≤ ∫ x in symmDiff Ω (⋃ i ∈ S₀, wellSub hn (W i) i.1 1), ws x :=
          setIntegral_nonneg (hΩ.symmDiff (hmS S₀)) fun x _ => hwn x
        linarith [mul_le_mul (min_le_right 1 (ηu / 16)) (show _ ≤ 2 * A by linarith) h0' (by
          positivity), mul_le_mul_of_nonneg_right (hηul S hlt) hAp.le]
    · have hvA : ∫ x in Ω, φ x ^ n = A := by
        simpa [hvt, ENNReal.toReal_ofReal hAp.le] using congrArg ENNReal.toReal heq
      have hWS1 : ∑ i ∈ S, (W i).w = 1 := le_antisymm hWS (not_lt.mp fun h => by
        linarith only [hin, hvA, hwi0, hd2, mul_pos (sub_pos.mpr h) hAp])
      have hPe1 : (riemannianDeGiorgiPerimeter n g Ω).toReal = 1 := le_antisymm hP1 (not_lt.mp fun h
        => by dsimp only [Pt] at hin
              linarith only [hin, hvA, hwi0, hd1, mul_pos hAp (sub_pos.mpr h)])
      have hae := (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall hwn)
        ((((hφs.continuous.pow n).continuousOn.integrableOn_compact ((hbdd.union (hbS S)).subset
        symmDiff_subset_union).isCompact_closure).mono_set subset_closure).mono'
        hwm.aestronglyMeasurable (Eventually.of_forall fun x => (Real.norm_of_nonneg (hwn
        x)).trans_le (mul_le_of_le_one_left (pow_nonneg (hφp x).le n) (min_le_left _ _))))).mp
        (le_antisymm (by linarith) hwi0)
      refine ⟨by rw [← ENNReal.ofReal_toReal (lt_of_le_of_lt hPer ENNReal.ofReal_lt_top).ne, hPe1],
        S, hWS1, ?_⟩
      have hf : ∀ᵐ _ ∂volume.restrict (symmDiff Ω (⋃ i ∈ S, wellSub hn (W i) i.1 1)), False := by
        filter_upwards [hae, ae_restrict_of_ae hwap] with _ a b; exact b.ne' a
      simpa [ae_iff] using hf
  have huiso : ∀ S : Finset (Fin m), ∑ i ∈ S, (W i).w = 1 → S.Nonempty ∧ IsIsoperimetricHypersurface
    n g 1 A (⋃ i ∈ S, wellSurf hn (W i) i.1 1) (⋃ i ∈ S, wellSub hn (W i) i.1 1) ∧
    IsCaccioppoliIsoperimetric n g 1 A (⋃ i ∈ S, wellSub hn (W i) i.1 1) := fun S h1 => by
    have hSn : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun e => by simp [e] at h1
    obtain ⟨hP, hΩ, hr⟩ := mw_cl hn W S hSn
    obtain ⟨hAr, hVo⟩ := hcav S hSn; rw [h1] at hAr; rw [h1, one_mul] at hVo
    obtain ⟨_, _, hiff⟩ := conformal_deGiorgiPerimeter_le_hypersurfaceArea hn hφs hφp hP hΩ
    exact ⟨hSn, ⟨hP, hΩ, hAr, hVo, fun P' Ω' hP' hΩ' hle => (hstab Ω' hΩ'.1.measurableSet hΩ'.2.1
      ((conformal_deGiorgiPerimeter_le_hypersurfaceArea hn hφs hφp hP' hΩ').2.1.trans hle)).1⟩,
      ⟨hΩ.1.measurableSet, hΩ.2.1, (hiff.mpr hr).trans hAr, hVo, fun Ω' a b c => (hstab Ω' a b
      c).1⟩⟩
  refine ⟨φ, A, hφs, hφp, hAp, conformalMetric_isSmooth hφs hφp, conformalMetric_isUniformlyElliptic
    hc1 ((hcbd 0).1.trans (hcbd 0).2) hcbd, conformalMetric_isFlatOutsideCompact (R := 20 * (m : ℝ)
    + 11) (by positivity) hsA (fun x hx => hφe x fun i => by
      linarith [hfar x (by linarith : 20 * (m : ℝ) + 10 < ‖x‖) i]),
    huiso, fun i => ?_, ⟨fun x => cw * ws x, hwm.const_mul cw, fun x =>
    mul_nonneg hcwp.le (hwn x), hwap.mono fun _ => mul_pos hcwp, hstab⟩, fun P Ω hP hΩ hAr hVo =>
    ?_⟩
  · obtain ⟨hd, hq⟩ := (hB i).2.2.2.2.2.2.2.2.2.2.1
    have hmt : ∀ r ∈ Icc (15 / 16 : ℝ) (17 / 16), (riemannianHypersurfaceArea n g (wellSurf hn (W i)
      i.1 r)).toReal = wellAngInt (W i) (fun η => wellANeck (W i) A r η) ∧ (riemannianVolume n g
      (wellSub hn (W i) i.1 r)).toReal = ∫ x in wellSub hn (W i) i.1 r, wellPhiPt hn (W i) i.1 A (B
      i) x ^ n := fun r hr => by
      refine ⟨?_, ?_⟩
      · rw [(hwar i r hr).1, ENNReal.toReal_ofReal (hwar i r hr).2]
      · rw [conformalMetric_volume_eq_ofReal hφs.continuous hφp (wellSub_isOpen hn _ _
        r).measurableSet (wellSub_isBounded hn _ _ (by linarith [hr.2] : r ≤ 2)),
        setIntegral_congr_fun (wellSub_isOpen hn _ _ r).measurableSet fun x hx => congrArg (fun t :
        ℝ => t ^ n) (hφw i x (lt_trans hx (by linarith [hr.2]))), ENNReal.toReal_ofReal
        (setIntegral_nonneg (wellSub_isOpen hn _ _ r).measurableSet fun x _ => pow_nonneg ((hB
        i).2.2.1 x).le n)]
    refine ⟨hd.congr_of_eventuallyEq ?_, fun r hr => ?_⟩
    · filter_upwards [Icc_mem_nhds (by norm_num : (15 / 16 : ℝ) < 1) (by norm_num : (1 : ℝ) < 17 /
      16)] with r hr
      rw [(hmt r hr).1, (hmt r hr).2]; rfl
    · rw [(hmt r hr).1, (hmt r hr).2]; exact hq r hr
  · obtain ⟨_, hle, hiff⟩ := conformal_deGiorgiPerimeter_le_hypersurfaceArea hn hφs hφp hP hΩ
    obtain ⟨hP1, S, h1, h0⟩ := (hstab Ω hΩ.1.measurableSet hΩ.2.1 (hle.trans hAr)).2.2 hVo
    obtain ⟨_, hΩS, hrS⟩ := mw_cl hn W S (huiso S h1).1
    obtain ⟨he, hf⟩ := eq_of_regularOpen_symmDiff_volume_zero hΩ.1 hΩS.1 (hiff.mp (hP1.trans
      (le_antisymm hAr (hP1 ▸ hle)).symm)) hrS h0
    exact ⟨S, h1, hΩ.2.2.symm.trans (hf.trans hΩS.2.2), he⟩
/-! ### Section 6: Main theorems resolving MathOverflow 477492 and topological generalizations -/
/-- **Theorem 1 (Connected Isoperimetric Topological Non-Uniqueness for `n ≥ 3`)**: For every
`n ≥ 3`, `ℝ^n` admits a smooth, globally uniformly elliptic (hence complete), flat-outside-compact
Riemannian metric with two connected compact embedded smooth hypersurfaces `M ≃ₜ S^{n - 1}` and
`N ≃ₜ S¹ × S^{n - 2}` (hence `¬ Nonempty (M ≃ₜ N)`), each enclosing a unique Jordan-Brouwer
bounded region `ΩM`, `ΩN`, that are simultaneously smooth-isoperimetric and
Caccioppoli-isoperimetric of area `ℓ > 0` and volume `A > 0`, enjoy quantitative weighted `L¹`
stability, and are the unique smooth isoperimetric minimizers of area `≤ ℓ` up to literal
point-set equality. -/
theorem connected_isoperimetric_nonuniqueness (n : ℕ) (hn : 3 ≤ n) :
    ∃ (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
      (M N ΩM ΩN : Set (EuclideanSpace ℝ (Fin n))) (ℓ A : ℝ)
      (w_stab : EuclideanSpace ℝ (Fin n) → ℝ),
      IsSmoothRiemannianMetric n g ∧
      IsUniformlyEllipticMetric n g ∧
      IsFlatOutsideCompact n g ∧
      0 < ℓ ∧ 0 < A ∧
      IsConnected M ∧ IsConnected N ∧
      Nonempty (M ≃ₜ unitSphere (n - 1)) ∧
      Nonempty (N ≃ₜ unitSphere 1 × unitSphere (n - 2)) ∧
      ¬ Nonempty (M ≃ₜ N) ∧
      HasUniqueBoundedComplementRegion n M ΩM ∧
      HasUniqueBoundedComplementRegion n N ΩN ∧
      IsIsoperimetricHypersurface n g ℓ A M ΩM ∧
      IsIsoperimetricHypersurface n g ℓ A N ΩN ∧
      IsCaccioppoliIsoperimetric n g ℓ A ΩM ∧
      IsCaccioppoliIsoperimetric n g ℓ A ΩN ∧
      Measurable w_stab ∧ (∀ᵐ x ∂volume, 0 < w_stab x) ∧
      (∀ Ω : Set (EuclideanSpace ℝ (Fin n)),
        MeasurableSet Ω → Bornology.IsBounded Ω →
        riemannianDeGiorgiPerimeter n g Ω ≤ ENNReal.ofReal ℓ →
        min (∫ x in symmDiff Ω ΩM, w_stab x ∂volume)
            (∫ x in symmDiff Ω ΩN, w_stab x ∂volume) ≤
          A - (riemannianVolume n g Ω).toReal) ∧
      (∀ P Ω : Set (EuclideanSpace ℝ (Fin n)),
        IsCompactEmbeddedHypersurface n P →
        IsBoundedComplementRegion n P Ω →
        riemannianHypersurfaceArea n g P ≤ ENNReal.ofReal ℓ →
        riemannianVolume n g Ω = ENNReal.ofReal A →
        (P = M ∧ Ω = ΩM) ∨ (P = N ∧ Ω = ΩN)) := by
  have hn2 : 2 ≤ n := by omega
  let wells : Fin 2 → WellSpec n := fun i => if i.1 = 0 then ⟨0, 1, Or.inl rfl, zero_lt_one, le_rfl⟩
    else ⟨1, 1, Or.inr ⟨le_rfl, hn⟩, zero_lt_one, le_rfl⟩
  have hsum_iff : ∀ S : Finset (Fin 2), ∑ i ∈ S, (wells i).w = 1 ↔ S = {0} ∨ S = {1} := by
    intro S; have hw1 : ∀ i : Fin 2, (wells i).w = 1 := fun i => by dsimp [wells]; split_ifs <;> rfl
    simp_rw [hw1, Finset.sum_const, nsmul_eq_mul, mul_one]
    refine ⟨fun h => ?_, fun h => by rcases h with rfl | rfl <;> simp⟩
    have hc : S.card = 1 := by exact_mod_cast h
    obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hc
    fin_cases i
    · exact Or.inl rfl
    · exact Or.inr rfl
  obtain ⟨φ, A, _, _, hA, hsm, hell, hflat, hunit, _, ⟨w_stab, hwm, _, hwp, hstab⟩, hrig⟩ := mw_cal
    hn2 (by omega) wells ⟨{0}, (hsum_iff {0}).mpr (Or.inl rfl)⟩
  let M := wellSurf hn2 (wells 0) 0 1; let N := wellSurf hn2 (wells 1) 1 1
  let ΩM := wellSub hn2 (wells 0) 0 1; let ΩN := wellSub hn2 (wells 1) 1 1
  have hM_homeo : M ≃ₜ unitSphere (n - 1) := (wellSphereHomeo hn2 (wells 0) 0 rfl zero_lt_one).symm
  have hN_homeo : N ≃ₜ unitSphere 1 × unitSphere (n - 2) := (wellTorusHomeo hn2 (wells 1) 1 ⟨hn,
    le_rfl⟩ zero_lt_one one_lt_two).symm
  have hnot_homeo : ¬ Nonempty (M ≃ₜ N) := fun ⟨h⟩ => sphere_not_homeo_sphere_prod (d := n - 1) (p
    := 1) (q := n - 2) le_rfl (by omega) (by omega) ⟨hM_homeo.symm.trans (h.trans hN_homeo)⟩
  have hu0 := hunit {0} ((hsum_iff {0}).mpr (Or.inl rfl))
  have hu1 := hunit {1} ((hsum_iff {1}).mpr (Or.inr rfl))
  simp only [Finset.mem_singleton, iUnion_iUnion_eq_left] at hu0 hu1
  refine ⟨conformalMetric n φ, M, N, ΩM, ΩN, 1, A, w_stab, hsm, hell, hflat, zero_lt_one, hA,
    (wellSurf_isHypersurface_and_connected hn2 (wells 0) 0 zero_lt_one one_lt_two).2,
    (wellSurf_isHypersurface_and_connected hn2 (wells 1) 1 zero_lt_one one_lt_two).2, ⟨hM_homeo⟩,
    ⟨hN_homeo⟩, hnot_homeo, wellSub_hasUniqueRegion hn2 (wells 0) 0, wellSub_hasUniqueRegion hn2
    (wells 1) 1, hu0.2.1, hu1.2.1, hu0.2.2, hu1.2.2, hwm, hwp, fun Ω h1 h2 h3 => ?_, fun P Ω h1 h2
    h3 h4 => ?_⟩
  · obtain ⟨S, hS1, hle⟩ := (hstab Ω h1 h2 h3).2.1
    rcases (hsum_iff S).mp hS1 with rfl | rfl
    · simp only [Finset.mem_singleton, iUnion_iUnion_eq_left] at hle
      exact le_trans (min_le_left _ _) hle
    · simp only [Finset.mem_singleton, iUnion_iUnion_eq_left] at hle
      exact le_trans (min_le_right _ _) hle
  · obtain ⟨S, hS1, hPe, hΩe⟩ := hrig P Ω h1 h2 h3 h4
    rcases (hsum_iff S).mp hS1 with rfl | rfl
    · simp only [Finset.mem_singleton, iUnion_iUnion_eq_left] at hPe hΩe
      exact Or.inl ⟨hPe, hΩe⟩
    · simp only [Finset.mem_singleton, iUnion_iUnion_eq_left] at hPe hΩe
      exact Or.inr ⟨hPe, hΩe⟩
/-- **Theorem 2 (Sharp Two-Dimensional Isoperimetric Dichotomy)**: In dimension `n = 2`, any two
connected compact embedded smooth hypersurfaces in `ℝ²` are homeomorphic to `S¹` and hence to each
other; however, `ℝ²` admits a smooth, uniformly elliptic (complete), flat-outside-compact
Riemannian metric with a connected minimizer `M ≃ₜ S¹` and a two-component minimizer
`N = N₁ ∪ N₂` (`N₁, N₂ ≃ₜ S¹` disjoint, hence `¬ Nonempty (M ≃ₜ N)`) that are simultaneously
smooth-isoperimetric, Caccioppoli-isoperimetric, and the unique smooth minimizers of area `≤ ℓ`. -/
private lemma mw_cne {n m : ℕ} (hn : 2 ≤ n) (W : Fin m → WellSpec n) {S₁ S₂ : Finset (Fin m)} (hc :
  S₁.card ≠ S₂.card) : ¬ Nonempty ((⋃ i ∈ S₁, wellSurf hn (W i) i.1 1) ≃ₜ (⋃ i ∈ S₂, wellSurf hn (W
  i) i.1 1)) := by
  let C : ∀ S : Finset (Fin m), Fin S.card → Set (mwE n) := fun S r => wellSurf hn (W
    (S.equivFin.symm r).1) (S.equivFin.symm r).1.1 1
  have hu : ∀ S : Finset (Fin m), (⋃ r, C S r) = ⋃ i ∈ S, wellSurf hn (W i) i.1 1 := fun S => by
    ext x; simp only [mem_iUnion, C]
    exact ⟨fun ⟨r, h⟩ => ⟨_, (S.equivFin.symm r).2, h⟩, fun ⟨i, hi, h⟩ => ⟨S.equivFin ⟨i, hi⟩, by
      simpa using h⟩⟩
  rw [← hu S₁, ← hu S₂]
  have hd : ∀ (S : Finset (Fin m)), Pairwise fun r s => Disjoint (C S r) (C S s) := fun S r s h =>
    (mw_disj hn W fun e => h (S.equivFin.symm.injective (Subtype.ext e))).mono (fun _ (e : wellRho _
    _ _ _ = 1) => show wellRho _ _ _ _ < 2 by linarith) (fun _ (e : wellRho _ _ _ _ = 1) => show
    wellRho _ _ _ _ < 2 by linarith)
  exact disjoint_union_connected_not_homeo_of_card_ne hc (C S₁) (C S₂) (fun _ => isClosed_eq
    (wellRho_continuous hn _ _) continuous_const) (fun _ => isClosed_eq (wellRho_continuous hn _ _)
    continuous_const) (fun _ => (wellSurf_isHypersurface_and_connected hn _ _ one_pos one_lt_two).2)
    (fun _ => (wellSurf_isHypersurface_and_connected hn _ _ one_pos one_lt_two).2) (hd S₁) (hd S₂)

/-- **Sharp two-dimensional isoperimetric dichotomy**: every two connected compact embedded
smooth curves in `ℝ²` are homeomorphic (both homeomorphic to `S¹`), while there exists a smooth,
complete, flat-outside-compact Riemannian metric on `ℝ²` possessing a connected co-minimizer
`M ≅ S¹` and a two-component co-minimizer `N ≅ S¹ ⊔ S¹` that are not homeomorphic and satisfy
global quantitative `L¹` Fraenkel-asymmetry stability. -/
theorem dimension_two_isoperimetric_dichotomy :
    (∀ M N : Set (EuclideanSpace ℝ (Fin 2)),
      IsCompactEmbeddedHypersurface 2 M → IsConnected M →
      IsCompactEmbeddedHypersurface 2 N → IsConnected N →
      Nonempty (M ≃ₜ N)) ∧
    ∃ (g : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ)
      (M N ΩM ΩN : Set (EuclideanSpace ℝ (Fin 2))) (ℓ A : ℝ),
      IsSmoothRiemannianMetric 2 g ∧
      IsUniformlyEllipticMetric 2 g ∧
      IsFlatOutsideCompact 2 g ∧
      0 < ℓ ∧ 0 < A ∧
      IsConnected M ∧ Nonempty (M ≃ₜ unitSphere 1) ∧ ¬ IsConnected N ∧
      ¬ Nonempty (M ≃ₜ N) ∧
      HasUniqueBoundedComplementRegion 2 M ΩM ∧
      IsIsoperimetricHypersurface 2 g ℓ A M ΩM ∧
      IsIsoperimetricHypersurface 2 g ℓ A N ΩN ∧
      IsCaccioppoliIsoperimetric 2 g ℓ A ΩM ∧
      IsCaccioppoliIsoperimetric 2 g ℓ A ΩN ∧
      ∀ P Ω : Set (EuclideanSpace ℝ (Fin 2)),
        IsCompactEmbeddedHypersurface 2 P →
        IsBoundedComplementRegion 2 P Ω →
        riemannianHypersurfaceArea 2 g P ≤ ENNReal.ofReal ℓ →
        riemannianVolume 2 g Ω = ENNReal.ofReal A →
        (P = M ∧ Ω = ΩM) ∨ (P = N ∧ Ω = ΩN) := by
  refine ⟨fun M N hM hMc hN hNc => no_connected_nonhomeomorphic_dim2 hM hMc hN hNc, ?_⟩
  let wells : Fin 3 → WellSpec 2 := fun i => if i.1 = 0 then ⟨0, 1, Or.inl rfl, zero_lt_one, le_rfl⟩
    else ⟨0, 1 / 2, Or.inl rfl, by norm_num, by norm_num⟩
  have hsum_iff : ∀ S : Finset (Fin 3), ∑ i ∈ S, (wells i).w = 1 ↔ S = {0} ∨ S = {1, 2} := by
    intro S
    rw [show ∑ i ∈ S, (wells i).w = ∑ i : Fin 3, if i ∈ S then (wells i).w else 0 by simp,
      Fin.sum_univ_three]
    have hext : ∀ T : Finset (Fin 3), ((0 : Fin 3) ∈ S ↔ (0 : Fin 3) ∈ T) → ((1 : Fin 3) ∈ S ↔ (1 :
      Fin 3) ∈ T) → ((2 : Fin 3) ∈ S ↔ (2 : Fin 3) ∈ T) → S = T := fun T a b c => Finset.ext fun i
      => by fin_cases i <;> assumption
    refine ⟨fun h => ?_, fun h => by
      rcases h with rfl | rfl
      · simp [wells]
      · simp [wells]; norm_num⟩
    by_cases h0 : (0 : Fin 3) ∈ S <;> by_cases h1 : (1 : Fin 3) ∈ S <;>
      by_cases h2 : (2 : Fin 3) ∈ S <;>
      simp only [wells, Fin.val_zero, Fin.val_one, Fin.val_two, h0, h1, h2, if_true, if_false] at h
    · norm_num at h
    · norm_num at h
    · norm_num at h
    · exact Or.inl (hext {0} (by simp [h0]) (by simp [h1]) (by simp [h2]))
    · exact Or.inr (hext {1, 2} (by simp [h0]) (by simp [h1]) (by simp [h2]))
    · norm_num at h
    · norm_num at h
    · norm_num at h
  obtain ⟨φ, A, _, _, hA, hsm, hell, hflat, hunit, _, _, hrig⟩ := mw_cal le_rfl (by omega) wells
    ⟨{0}, (hsum_iff {0}).mpr (Or.inl rfl)⟩
  let M := ⋃ i ∈ ({0} : Finset (Fin 3)), wellSurf le_rfl (wells i) i.1 1
  let ΩM := ⋃ i ∈ ({0} : Finset (Fin 3)), wellSub le_rfl (wells i) i.1 1
  let N := ⋃ i ∈ ({1, 2} : Finset (Fin 3)), wellSurf le_rfl (wells i) i.1 1
  let ΩN := ⋃ i ∈ ({1, 2} : Finset (Fin 3)), wellSub le_rfl (wells i) i.1 1
  have hMeq : M = wellSurf le_rfl (wells 0) 0 1 := by simp [M]
  have hΩMeq : ΩM = wellSub le_rfl (wells 0) 0 1 := by simp [ΩM]
  have hnot_homeo : ¬ Nonempty (M ≃ₜ N) := mw_cne le_rfl wells (by simp)
  have hM_conn : IsConnected M := hMeq ▸ (wellSurf_isHypersurface_and_connected le_rfl (wells 0) 0
    zero_lt_one one_lt_two).2
  have hN_nconn : ¬ IsConnected N := fun hNc => hnot_homeo (no_connected_nonhomeomorphic_dim2 (hunit
    {0} ((hsum_iff {0}).mpr (Or.inl rfl))).2.1.1 hM_conn (hunit {1, 2} ((hsum_iff {1, 2}).mpr
    (Or.inr rfl))).2.1.1 hNc)
  refine ⟨conformalMetric 2 φ, M, N, ΩM, ΩN, 1, A, hsm, hell, hflat, zero_lt_one, hA, hM_conn, ⟨hMeq
    ▸ (wellSphereHomeo le_rfl (wells 0) 0 rfl zero_lt_one).symm⟩, hN_nconn, hnot_homeo, hMeq ▸ hΩMeq
    ▸ wellSub_hasUniqueRegion le_rfl (wells 0) 0, (hunit {0} ((hsum_iff {0}).mpr (Or.inl rfl))).2.1,
    (hunit {1, 2} ((hsum_iff {1, 2}).mpr (Or.inr rfl))).2.1, (hunit {0} ((hsum_iff {0}).mpr (Or.inl
    rfl))).2.2, (hunit {1, 2} ((hsum_iff {1, 2}).mpr (Or.inr rfl))).2.2, fun P Ω h1 h2 h3 h4 => ?_⟩
  obtain ⟨S, hS1, hPe, hΩe⟩ := hrig P Ω h1 h2 h3 h4; rcases (hsum_iff S).mp hS1 with rfl | rfl
  · exact Or.inl ⟨hPe, hΩe⟩
  · exact Or.inr ⟨hPe, hΩe⟩
/-- **Theorem 3 (Complete Resolution of MathOverflow 477492 in All Dimensions `n ≥ 2`)**: For every
`n ≥ 2`, `ℝ^n` admits a smooth, globally uniformly elliptic (hence complete), flat-outside-compact
Riemannian metric with two non-homeomorphic compact embedded smooth hypersurfaces `M` and `N` that
are simultaneously smooth-isoperimetric and Caccioppoli-isoperimetric of area `ℓ > 0` and volume
`A > 0` (both connected with unique Jordan-Brouwer interiors when `n ≥ 3`), and are the sole smooth
isoperimetric minimizers of area `≤ ℓ`. -/
theorem mathoverflow_477492 (n : ℕ) (hn : 2 ≤ n) :
    ∃ (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
      (M N ΩM ΩN : Set (EuclideanSpace ℝ (Fin n))) (ℓ A : ℝ),
      IsSmoothRiemannianMetric n g ∧
      IsUniformlyEllipticMetric n g ∧
      IsFlatOutsideCompact n g ∧
      0 < ℓ ∧ 0 < A ∧
      ¬ Nonempty (M ≃ₜ N) ∧
      IsIsoperimetricHypersurface n g ℓ A M ΩM ∧
      IsIsoperimetricHypersurface n g ℓ A N ΩN ∧
      IsCaccioppoliIsoperimetric n g ℓ A ΩM ∧
      IsCaccioppoliIsoperimetric n g ℓ A ΩN ∧
      (3 ≤ n → IsConnected M ∧ IsConnected N ∧
        HasUniqueBoundedComplementRegion n M ΩM ∧
        HasUniqueBoundedComplementRegion n N ΩN) ∧
      ∀ P Ω : Set (EuclideanSpace ℝ (Fin n)),
        IsCompactEmbeddedHypersurface n P →
        IsBoundedComplementRegion n P Ω →
        riemannianHypersurfaceArea n g P ≤ ENNReal.ofReal ℓ →
        riemannianVolume n g Ω = ENNReal.ofReal A →
        (P = M ∧ Ω = ΩM) ∨ (P = N ∧ Ω = ΩN) := by
  rcases eq_or_lt_of_le hn with rfl | hn3
  · obtain ⟨g, M, N, ΩM, ΩN, ℓ, A, hsm, hell, hfl, hℓ, hA, _, _, _, hnh, _, hiM, hiN, hcM, hcN,
    hrig⟩ := dimension_two_isoperimetric_dichotomy.2
    exact ⟨g, M, N, ΩM, ΩN, ℓ, A, hsm, hell, hfl, hℓ, hA, hnh, hiM, hiN, hcM, hcN, fun h => by
      omega, hrig⟩
  · obtain ⟨g, M, N, ΩM, ΩN, ℓ, A, _, hsm, hell, hfl, hℓ, hA, hcM, hcN, _, _, hnh, huM, huN, hiM,
    hiN, hcM', hcN', _, _, _, hrig⟩ := connected_isoperimetric_nonuniqueness n hn3
    exact ⟨g, M, N, ΩM, ΩN, ℓ, A, hsm, hell, hfl, hℓ, hA, hnh, hiM, hiN, hcM', hcN', fun _ => ⟨hcM,
      hcN, huM, huN⟩, hrig⟩
/-- **Theorem 4 (Simultaneous Connected Sphere-Product Co-Minimizer Family & CMC Stability)**:
For every `n ≥ 3`, `ℝ^n` admits a smooth, uniformly elliptic (complete), flat-outside-compact
Riemannian metric with `⌊(n + 1) / 2⌋` pairwise non-homeomorphic connected compact embedded smooth
hypersurfaces (`Σ 0 ≃ₜ S^{n - 1}` and `Σ j ≃ₜ S^j × S^{n - 1 - j}` for `1 ≤ j ≤ ⌊(n - 1) / 2⌋`),
each enclosing a unique Jordan-Brouwer bounded region `Ω j`, simultaneously smooth-isoperimetric
and Caccioppoli-isoperimetric of area `ℓ = 1` and volume `A > 0`, constant-mean-curvature
stationary and strictly quadratically stable under normal level-set variations, and exhausting all
smooth isoperimetric minimizers of area `≤ 1` up to exact point-set equality. -/
theorem connected_sphere_product_cominimizer_family (n : ℕ) (hn : 3 ≤ n) :
    ∃ (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
      (SigmaFam OmegaFam : Fin ((n + 1) / 2) → Set (EuclideanSpace ℝ (Fin n)))
      (A : ℝ) (SigmaVar OmegaVar : Fin ((n + 1) / 2) → ℝ → Set (EuclideanSpace ℝ (Fin n))),
      IsSmoothRiemannianMetric n g ∧
      IsUniformlyEllipticMetric n g ∧
      IsFlatOutsideCompact n g ∧
      0 < A ∧
      (∀ j : Fin ((n + 1) / 2),
        IsConnected (SigmaFam j) ∧
        HasUniqueBoundedComplementRegion n (SigmaFam j) (OmegaFam j) ∧
        IsIsoperimetricHypersurface n g 1 A (SigmaFam j) (OmegaFam j) ∧
        IsCaccioppoliIsoperimetric n g 1 A (OmegaFam j) ∧
        (j.1 = 0 → Nonempty (SigmaFam j ≃ₜ unitSphere (n - 1))) ∧
        (1 ≤ j.1 → Nonempty (SigmaFam j ≃ₜ unitSphere j.1 × unitSphere (n - 1 - j.1))) ∧
        SigmaVar j 1 = SigmaFam j ∧ OmegaVar j 1 = OmegaFam j ∧
        HasDerivAt (fun r =>
          (riemannianHypersurfaceArea n g (SigmaVar j r)).toReal -
            (8 / (7 * A)) * (riemannianVolume n g (OmegaVar j r)).toReal) 0 1 ∧
        ∀ r ∈ Icc (15 / 16 : ℝ) (17 / 16),
          2 * (r - 1) ^ 2 ≤
            ((riemannianHypersurfaceArea n g (SigmaVar j r)).toReal - 1) -
            (8 / (7 * A)) * ((riemannianVolume n g (OmegaVar j r)).toReal - A)) ∧
      (Pairwise fun j₁ j₂ : Fin ((n + 1) / 2) =>
        ¬ Nonempty (SigmaFam j₁ ≃ₜ SigmaFam j₂)) ∧
      ∀ P Ω : Set (EuclideanSpace ℝ (Fin n)),
        IsCompactEmbeddedHypersurface n P →
        IsBoundedComplementRegion n P Ω →
        riemannianHypersurfaceArea n g P ≤ ENNReal.ofReal 1 →
        (riemannianVolume n g Ω = ENNReal.ofReal A ↔
          ∃ j : Fin ((n + 1) / 2), P = SigmaFam j ∧ Ω = OmegaFam j) := by
  have hn2 : 2 ≤ n := by omega
  let m := (n + 1) / 2; have hm : 1 ≤ m := by omega
  let wells : Fin m → WellSpec n := fun j => ⟨j.1, 1, by
      by_cases h0 : j.1 = 0
      · exact Or.inl h0
      · exact Or.inr ⟨by omega, by have := j.2; omega⟩,
     zero_lt_one, le_rfl⟩
  have hsum_iff : ∀ S : Finset (Fin m), ∑ j ∈ S, (wells j).w = 1 ↔ ∃ j : Fin m, S = {j} := by
    intro S; simp only [wells, Finset.sum_const, nsmul_eq_mul, mul_one]
    exact ⟨fun h => Finset.card_eq_one.mp (by exact_mod_cast h), by rintro ⟨j, rfl⟩; simp⟩
  let j₀ : Fin m := ⟨0, by omega⟩
  obtain ⟨φ, A, _, _, hA, hsm, hell, hflat, hunit, hcmc, _, hrig⟩ := mw_cal hn2 hm wells ⟨{j₀},
    (hsum_iff {j₀}).mpr ⟨j₀, rfl⟩⟩
  let SigmaFam : Fin m → Set (EuclideanSpace ℝ (Fin n)) := fun j => wellSurf hn2 (wells j) j.1 1
  let OmegaFam : Fin m → Set (EuclideanSpace ℝ (Fin n)) := fun j => wellSub hn2 (wells j) j.1 1
  have hhomeo0 : ∀ j : Fin m, j.1 = 0 → Nonempty (SigmaFam j ≃ₜ unitSphere (n - 1)) := fun j h0 =>
    ⟨(wellSphereHomeo hn2 (wells j) j.1 h0 zero_lt_one).symm⟩
  have hhomeo1 : ∀ j : Fin m, 1 ≤ j.1 → Nonempty (SigmaFam j ≃ₜ unitSphere j.1 × unitSphere (n - 1 -
    j.1)) := fun j h1 => ⟨(wellTorusHomeo hn2 (wells j) j.1 ⟨((wells j).hp.resolve_left (show j.1 ≠
    0 by
      omega)).2, h1⟩
      zero_lt_one one_lt_two).symm⟩
  refine ⟨conformalMetric n φ, SigmaFam, OmegaFam, A, (fun j r => wellSurf hn2 (wells j) j.1 r),
    (fun j r => wellSub hn2 (wells j) j.1 r), hsm, hell, hflat, hA, fun j => ?_, fun j₁ j₂ hne =>
    ?_, fun P Ω hP hΩ hle => ?_⟩
  · have huj := hunit {j} ((hsum_iff {j}).mpr ⟨j, rfl⟩)
    simp only [Finset.mem_singleton, iUnion_iUnion_eq_left] at huj; have hcj := hcmc j
    simp only [wells, mul_one, one_mul] at hcj
    exact ⟨(wellSurf_isHypersurface_and_connected hn2 (wells j) j.1 zero_lt_one one_lt_two).2,
      wellSub_hasUniqueRegion hn2 (wells j) j.1, huj.2.1, huj.2.2, hhomeo0 j, hhomeo1 j, rfl, rfl,
      hcj.1, hcj.2⟩
  · have hval_ne : j₁.1 ≠ j₂.1 := Fin.val_ne_of_ne hne
    have hlt_case : ∀ a b : Fin m, a.1 < b.1 → ¬ Nonempty (SigmaFam a ≃ₜ SigmaFam b) := by
      intro a b hab ⟨hab_h⟩; by_cases ha0 : a.1 = 0
      · obtain ⟨ha_s⟩ := hhomeo0 a ha0
        obtain ⟨hb_p⟩ := hhomeo1 b (by omega)
        exact sphere_not_homeo_sphere_prod (d := n - 1) (p := b.1) (q := n - 1 - b.1) (by omega) (by
          have := b.2; omega) (by have := b.2; omega) ⟨ha_s.symm.trans (hab_h.trans hb_p)⟩
      · obtain ⟨ha_p⟩ := hhomeo1 a (by omega)
        obtain ⟨hb_p⟩ := hhomeo1 b (by omega)
        exact sphere_prod_not_homeo_of_lt (p₁ := a.1) (q₁ := n - 1 - a.1) (p₂ := b.1) (q₂ := n - 1 -
          b.1) (by omega) (by have := a.2; omega) hab (by have := b.2; omega) ⟨ha_p.symm.trans
          (hab_h.trans hb_p)⟩
    rcases lt_or_gt_of_ne hval_ne with h | h
    · exact hlt_case j₁ j₂ h
    · exact fun ⟨hh⟩ => hlt_case j₂ j₁ h ⟨hh.symm⟩
  · refine ⟨fun hv => ?_, ?_⟩
    · obtain ⟨S, hS1, hPe, hΩe⟩ := hrig P Ω hP hΩ hle hv
      obtain ⟨j, rfl⟩ := (hsum_iff S).mp hS1
      simp only [Finset.mem_singleton, iUnion_iUnion_eq_left] at hPe hΩe; exact ⟨j, hPe, hΩe⟩
    · rintro ⟨j, rfl, rfl⟩
      have huj := hunit {j} ((hsum_iff {j}).mpr ⟨j, rfl⟩)
      simp only [Finset.mem_singleton, iUnion_iUnion_eq_left] at huj; exact huj.2.1.2.2.2.1
/-- **Theorem 5 (Arbitrary Finite Topological Multiplicity via Prime-Weighted Sphere Clusters)**:
For every dimension `n ≥ 2` and every prescribed finite multiplicity `k ≥ 2`, `ℝ^n` admits a
smooth, uniformly elliptic (complete), flat-outside-compact Riemannian metric possessing exactly
`k` smooth isoperimetric minimizers of area `≤ 1`, all pairwise non-homeomorphic and all
simultaneously smooth-isoperimetric and Caccioppoli-isoperimetric of area `ℓ = 1` and volume
`A > 0`. -/
theorem arbitrary_multiplicity_cluster_cominimizers (n k : ℕ) (hn : 2 ≤ n) (hk : 2 ≤ k) :
    ∃ (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
      (ClusterFam RegionFam : Fin k → Set (EuclideanSpace ℝ (Fin n))) (A : ℝ),
      IsSmoothRiemannianMetric n g ∧
      IsUniformlyEllipticMetric n g ∧
      IsFlatOutsideCompact n g ∧
      0 < A ∧
      (∀ a : Fin k,
        IsIsoperimetricHypersurface n g 1 A (ClusterFam a) (RegionFam a) ∧
        IsCaccioppoliIsoperimetric n g 1 A (RegionFam a)) ∧
      (Pairwise fun a₁ a₂ : Fin k => ¬ Nonempty (ClusterFam a₁ ≃ₜ ClusterFam a₂)) ∧
      ∀ P Ω : Set (EuclideanSpace ℝ (Fin n)),
        IsCompactEmbeddedHypersurface n P →
        IsBoundedComplementRegion n P Ω →
        riemannianHypersurfaceArea n g P ≤ ENNReal.ofReal 1 →
        (riemannianVolume n g Ω = ENNReal.ofReal A ↔
          ∃ a : Fin k, P = ClusterFam a ∧ Ω = RegionFam a) := by
  obtain ⟨m, w, blocks, hw, hcard_pos, hcard_inj, hblock_sum, hsum_iff⟩ :=
    exists_prime_cluster_weights k hk
  let a₀ : Fin k := ⟨0, by omega⟩
  have hm : 1 ≤ m := by
    obtain ⟨i, _⟩ := Finset.card_pos.mp (hcard_pos a₀); have := i.2; omega
  let wells : Fin m → WellSpec n := fun i => ⟨0, w i, Or.inl rfl, (hw i).1, (hw i).2⟩
  obtain ⟨φ, A, _, _, hA, hsm, hell, hflat, hunit, _, _, hrig⟩ := mw_cal hn hm wells ⟨blocks a₀,
    hblock_sum a₀⟩
  let ClusterFam : Fin k → Set (EuclideanSpace ℝ (Fin n)) := fun a => ⋃ i ∈ blocks a, wellSurf hn
    (wells i) i.1 1
  let RegionFam : Fin k → Set (EuclideanSpace ℝ (Fin n)) := fun a => ⋃ i ∈ blocks a, wellSub hn
    (wells i) i.1 1
  refine ⟨conformalMetric n φ, ClusterFam, RegionFam, A, hsm, hell, hflat, hA, fun a => ⟨(hunit
    (blocks a) (hblock_sum a)).2.1, (hunit (blocks a) (hblock_sum a)).2.2⟩, fun a₁ a₂ hne => ?_, fun
    P Ω hP hΩ hle => ?_⟩
  · exact mw_cne hn wells fun h => hne (hcard_inj h)
  · refine ⟨fun hv => ?_, ?_⟩
    · obtain ⟨S, hS1, hPe, hΩe⟩ := hrig P Ω hP hΩ hle hv
      obtain ⟨a, rfl⟩ := (hsum_iff S).mp hS1; exact ⟨a, hPe, hΩe⟩
    · rintro ⟨a, rfl, rfl⟩
      exact (hunit (blocks a) (hblock_sum a)).2.1.2.2.2.1
end Mathoverflow477492

theorem OMA.solution : type_of% @OMA.S_mo_477492.main := by
  intro n hn
  obtain ⟨g, M, N, ΩM, ΩN, ℓ, A, hsm, _, _, hℓ, hA, hnh, hM, hN, _, _, _, _⟩ :=
    Mathoverflow477492.mathoverflow_477492 n hn
  exact ⟨g, M, N, ΩM, ΩN, ℓ, A, hsm, hℓ, hA, hM.1, hN.1, hnh, hM.2.1, hN.2.1,
    hM.2.2.1, hN.2.2.1, hM.2.2.2.1, hN.2.2.2.1,
    fun P Ω hP hΩ hArea => hM.2.2.2.2 P Ω hP hΩ hArea.le⟩
