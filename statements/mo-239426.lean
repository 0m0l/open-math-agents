import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

namespace OMA.S_mo_239426

/-- A symmetric, even, unimodular integral bilinear form on `Z^22` of signature `(3, 19)`,
representing the intersection pairing on the K3 lattice. -/
def IsK3LatticeForm (Q : Matrix (Fin 22) (Fin 22) ℤ) : Prop :=
  Q.IsSymm ∧
  (∀ i : Fin 22, Even (Q i i)) ∧
  IsUnit Q.det ∧
  ∃ (A : Matrix (Fin 22) (Fin 22) ℝ) (d : Fin 22 → ℝ),
    IsUnit A.det ∧
    A.transpose * Q.map (Int.cast : ℤ → ℝ) * A = Matrix.diagonal d ∧
    (Finset.univ.filter (fun i : Fin 22 => 0 < d i)).card = 3 ∧
    (Finset.univ.filter (fun i : Fin 22 => d i < 0)).card = 19

/-- A primitive isotropic vector `f` in the K3 lattice (the elliptic fiber class). -/
def IsPrimitiveIsotropic (Q : Matrix (Fin 22) (Fin 22) ℤ) (f : Fin 22 → ℤ) : Prop :=
  f ≠ 0 ∧
  (∀ (k : ℤ) (w : Fin 22 → ℤ), f = k • w → IsUnit k) ∧
  dotProduct f (Q.mulVec f) = 0

/-- Coercion of an integral K3 lattice vector to `C^2^2`. -/
def intVecToC (v : Fin 22 → ℤ) : Fin 22 → ℂ :=
  fun i => (v i : ℂ)

/-- Coordinatewise complex conjugation on `C^2^2`. -/
def conjVec (v : Fin 22 → ℂ) : Fin 22 → ℂ :=
  fun i => starRingEnd ℂ (v i)

/-- Complex-bilinear extension of the K3 intersection pairing to `C^2^2`. -/
def innerC (Q : Matrix (Fin 22) (Fin 22) ℤ) (u v : Fin 22 → ℂ) : ℂ :=
  dotProduct u ((Q.map (Int.cast : ℤ → ℂ)).mulVec v)

/-- The complex vector space `f^perp (x) C` orthogonal to the fiber class `f`. -/
def fPerpC (Q : Matrix (Fin 22) (Fin 22) ℤ) (f : Fin 22 → ℤ) :
    Submodule ℂ (Fin 22 → ℂ) where
  carrier := {v | innerC Q v (intVecToC f) = 0}
  add_mem' {u v} hu hv :=
    (add_dotProduct u v _).trans ((congrArg₂ (· + ·) hu hv).trans (zero_add 0))
  zero_mem' := zero_dotProduct _
  smul_mem' c {v} hv :=
    (smul_dotProduct c v _).trans ((congrArg (c * ·) hv).trans (mul_zero c))

/-- The period domain `M = {Omega in f^perp (x) C : Omega . Omega = 0, Omega . conj(Omega) >
0}` for elliptic
K3 surfaces with fiber class `f` and holomorphic two-form `Omega`. -/
def periodDomain (Q : Matrix (Fin 22) (Fin 22) ℤ) (f : Fin 22 → ℤ) :
    Set (fPerpC Q f) :=
  {Ω | innerC Q Ω.1 Ω.1 = 0 ∧
    0 < (innerC Q Ω.1 (conjVec Ω.1)).re ∧
    (innerC Q Ω.1 (conjVec Ω.1)).im = 0}

/-- The `22 x 22` integral marking matrix with columns `f`, `s`, and `transBasis 0..19`. -/
def markingMatrix (f s : Fin 22 → ℤ) (transBasis : Fin 20 → Fin 22 → ℤ) :
    Matrix (Fin 22) (Fin 22) ℤ
  | i, ⟨0, _⟩ => f i
  | i, ⟨1, _⟩ => s i
  | i, ⟨n + 2, h⟩ => transBasis ⟨n, Nat.lt_of_add_lt_add_right h⟩ i

/-- A smooth minimal Weierstrass elliptic K3 surface `y^2 = x^3 + g2(t) x + g3(t)`
fibered over `P^1`, smooth over both the affine base `t in C` and `t = infty`, carrying the
nowhere-vanishing holomorphic two-form `Omega = (dx / (2 y)) ^ dt`. -/
structure WeierstrassEllipticK3 where
  g2 : Polynomial ℂ
  g3 : Polynomial ℂ
  deg_g2 : g2.natDegree ≤ 8
  deg_g3 : g3.natDegree ≤ 12
  proper_k3 : 4 < g2.natDegree ∨ 6 < g3.natDegree
  disc_ne_zero : 4 * g2 ^ 3 + 27 * g3 ^ 2 ≠ 0
  smooth_affine : ∀ t x : ℂ,
    x ^ 3 + g2.eval t * x + g3.eval t = 0 →
    3 * x ^ 2 + g2.eval t ≠ 0 ∨
      (Polynomial.derivative g2).eval t * x + (Polynomial.derivative g3).eval t ≠ 0
  smooth_infty : ∀ x : ℂ,
    x ^ 3 + g2.coeff 8 * x + g3.coeff 12 = 0 →
    3 * x ^ 2 + g2.coeff 8 ≠ 0 ∨ g2.coeff 7 * x + g3.coeff 11 ≠ 0

/-- Whether the fiber over `t in C` is singular (vanishing Weierstrass discriminant). -/
def IsSingularAffineFiber (W : WeierstrassEllipticK3) (t : ℂ) : Prop :=
  (4 * W.g2 ^ 3 + 27 * W.g3 ^ 2).eval t = 0

/-- Membership of `p = (x, y) in C^2` in the affine Weierstrass fiber over `t in C`. -/
def OnAffineFiber (W : WeierstrassEllipticK3) (t : ℂ) (p : ℂ × ℂ) : Prop :=
  p.2 ^ 2 = p.1 ^ 3 + W.g2.eval t * p.1 + W.g3.eval t

/-- Evaluation of the fiberwise holomorphic one-form `dx / (2 y) = dy / (3 x^2 + g2(t))`
at a point `p = (x, y)` and tangent vector `dp = (dx, dy)`. -/
noncomputable def fiberFormCoeff (W : WeierstrassEllipticK3) (t : ℂ)
    (p dp : ℂ × ℂ) : ℂ :=
  if p.2 ≠ 0 then dp.1 / (2 * p.2)
  else dp.2 / (3 * p.1 ^ 2 + W.g2.eval t)

/-- Pullback density of the holomorphic two-form `Omega = (dx / (2 y)) ^ dt` along a
fibered real surface `(s, theta) |-> (baseCurve s, fiberMap s theta)`. -/
noncomputable def holoFormPullback (W : WeierstrassEllipticK3)
    (baseCurve : ℝ → ℂ) (fiberMap : ℝ → ℝ → ℂ × ℂ) (s θ : ℝ) : ℂ :=
  fiberFormCoeff W (baseCurve s) (fiberMap s θ) (deriv (fiberMap s) θ) *
    deriv baseCurve s

/-- A closed oriented fibered two-cycle (piecewise-`C^1` torus over a closed loop in the
smooth affine fiber locus) in `W`, parameterized by `[0, 1] x [0, 2pi]`. -/
structure ClosedFiberedCycle (W : WeierstrassEllipticK3) where
  baseLoop : ℝ → ℂ
  fiberMap : ℝ → ℝ → ℂ × ℂ
  partition : Finset ℝ
  base_cont : ContinuousOn baseLoop (Set.Icc 0 1)
  base_closed : baseLoop 0 = baseLoop 1
  base_smooth_locus : ∀ s ∈ Set.Icc 0 1, ¬IsSingularAffineFiber W (baseLoop s)
  base_c1 : ContDiffOn ℝ 1 baseLoop (Set.Ioo 0 1 \ (partition : Set ℝ))
  fiber_cont : ContinuousOn (Function.uncurry fiberMap)
    (Set.Icc 0 1 ×ˢ Set.Icc 0 (2 * Real.pi))
  fiber_closed_base : ∀ θ ∈ Set.Icc 0 (2 * Real.pi), fiberMap 0 θ = fiberMap 1 θ
  fiber_closed_angle : ∀ s ∈ Set.Icc 0 1, fiberMap s 0 = fiberMap s (2 * Real.pi)
  on_fiber : ∀ s ∈ Set.Icc 0 1, ∀ θ ∈ Set.Icc 0 (2 * Real.pi),
    OnAffineFiber W (baseLoop s) (fiberMap s θ)
  fiber_c1 : ContDiffOn ℝ 1 (Function.uncurry fiberMap)
    ((Set.Ioo 0 1 \ (partition : Set ℝ)) ×ˢ Set.univ)
  pullback_integrable : MeasureTheory.IntegrableOn
    (Function.uncurry (holoFormPullback W baseLoop fiberMap))
    (Set.Icc 0 1 ×ˢ Set.Icc 0 (2 * Real.pi)) MeasureTheory.volume

/-- The period integral `int_Gamma Omega` of the holomorphic two-form over a closed two-cycle
`Gamma`. -/
noncomputable def closedCyclePeriod (W : WeierstrassEllipticK3)
    (Γ : ClosedFiberedCycle W) : ℂ :=
  ∫ s in (0 : ℝ)..1, ∫ θ in (0 : ℝ)..(2 * Real.pi),
    holoFormPullback W Γ.baseLoop Γ.fiberMap s θ

/-- Continuous homotopy of two closed fibered two-cycles inside the smooth affine locus
of `W`, preserving the homology class in `H_2(X, Z)`. -/
def AreHomotopicCycles (W : WeierstrassEllipticK3)
    (Γ₁ Γ₂ : ClosedFiberedCycle W) : Prop :=
  ∃ (HBase : ℝ → ℝ → ℂ) (HFiber : ℝ → ℝ → ℝ → ℂ × ℂ),
    ContinuousOn (Function.uncurry HBase) (Set.Icc 0 1 ×ˢ Set.Icc 0 1) ∧
    (∀ τ ∈ Set.Icc 0 1, HBase τ 0 = HBase τ 1) ∧
    (∀ τ ∈ Set.Icc 0 1, ∀ s ∈ Set.Icc 0 1, ¬IsSingularAffineFiber W (HBase τ s)) ∧
    (∀ s ∈ Set.Icc 0 1, HBase 0 s = Γ₁.baseLoop s ∧ HBase 1 s = Γ₂.baseLoop s) ∧
    ContinuousOn (fun p : ℝ × ℝ × ℝ => HFiber p.1 p.2.1 p.2.2)
      (Set.Icc 0 1 ×ˢ (Set.Icc 0 1 ×ˢ Set.Icc 0 (2 * Real.pi))) ∧
    (∀ τ ∈ Set.Icc 0 1, ∀ θ ∈ Set.Icc 0 (2 * Real.pi), HFiber τ 0 θ = HFiber τ 1 θ) ∧
    (∀ τ ∈ Set.Icc 0 1, ∀ s ∈ Set.Icc 0 1, HFiber τ s 0 = HFiber τ s (2 * Real.pi)) ∧
    (∀ τ ∈ Set.Icc 0 1, ∀ s ∈ Set.Icc 0 1, ∀ θ ∈ Set.Icc 0 (2 * Real.pi),
      OnAffineFiber W (HBase τ s) (HFiber τ s θ)) ∧
    (∀ s ∈ Set.Icc 0 1, ∀ θ ∈ Set.Icc 0 (2 * Real.pi),
      HFiber 0 s θ = Γ₁.fiberMap s θ ∧ HFiber 1 s θ = Γ₂.fiberMap s θ)

/-- Complex-oriented four-dimensional transverse intersection determinant of two closed
fibered two-cycles `Gamma_1, Gamma_2` at a parameter pair `((s, theta), (u, psi))`. -/
noncomputable def orientedCrossingDet (W : WeierstrassEllipticK3)
    (Γ₁ Γ₂ : ClosedFiberedCycle W) (p : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ :=
  -((starRingEnd ℂ (deriv Γ₁.baseLoop p.1.1) * deriv Γ₂.baseLoop p.2.1).im *
    (starRingEnd ℂ
        (fiberFormCoeff W (Γ₁.baseLoop p.1.1) (Γ₁.fiberMap p.1.1 p.1.2)
          (deriv (Γ₁.fiberMap p.1.1) p.1.2)) *
      fiberFormCoeff W (Γ₂.baseLoop p.2.1) (Γ₂.fiberMap p.2.1 p.2.2)
        (deriv (Γ₂.fiberMap p.2.1) p.2.2)).im)

/-- The oriented topological intersection pairing `Gamma_1 . Gamma_2 = n` in `W`, witnessed by a
homotopic representative `Gamma_2'` meeting `Gamma_1` transversely at finitely many points. -/
def HasTransverseIntersection (W : WeierstrassEllipticK3)
    (Γ₁ Γ₂ : ClosedFiberedCycle W) (n : ℤ) : Prop :=
  ∃ (Γ₂' : ClosedFiberedCycle W) (S : Finset ((ℝ × ℝ) × (ℝ × ℝ))),
    AreHomotopicCycles W Γ₂ Γ₂' ∧
    (∀ p : (ℝ × ℝ) × (ℝ × ℝ), p ∈ S ↔
      p.1.1 ∈ Set.Ico 0 1 ∧ p.1.2 ∈ Set.Ico 0 (2 * Real.pi) ∧
      p.2.1 ∈ Set.Ico 0 1 ∧ p.2.2 ∈ Set.Ico 0 (2 * Real.pi) ∧
      Γ₁.baseLoop p.1.1 = Γ₂'.baseLoop p.2.1 ∧
      Γ₁.fiberMap p.1.1 p.1.2 = Γ₂'.fiberMap p.2.1 p.2.2) ∧
    (∀ p ∈ S,
      p.1.1 ∈ Set.Ioo 0 1 \ (Γ₁.partition : Set ℝ) ∧
      p.2.1 ∈ Set.Ioo 0 1 \ (Γ₂'.partition : Set ℝ) ∧
      orientedCrossingDet W Γ₁ Γ₂' p ≠ 0) ∧
    (∑ p ∈ S, if 0 < orientedCrossingDet W Γ₁ Γ₂' p then (1 : ℤ) else -1) = n

/-- A holomorphic family of marked smooth Weierstrass elliptic K3 surfaces over a nonempty
open base `base <= C`, with K3 intersection form `Q`, primitive isotropic fiber class `f`,
zero-section class `s` (`s^2 = -2`, `f . s = 1`), twenty closed fibered two-cycles forming
with `f, s` a unimodular basis of `Z^22` and realizing the intersection form on `<f, s>^perp`,
and the resulting holomorphic, projectively injective period map into `periodDomain Q f`. -/
structure MarkedEllipticK3Family where
  Q : Matrix (Fin 22) (Fin 22) ℤ
  f : Fin 22 → ℤ
  s : Fin 22 → ℤ
  transBasis : Fin 20 → Fin 22 → ℤ
  lattice_k3 : IsK3LatticeForm Q
  fiber_isotropic : IsPrimitiveIsotropic Q f
  section_self : dotProduct s (Q.mulVec s) = -2
  fiber_section : dotProduct f (Q.mulVec s) = 1
  trans_perp_fiber : ∀ k : Fin 20, dotProduct f (Q.mulVec (transBasis k)) = 0
  trans_perp_section : ∀ k : Fin 20, dotProduct s (Q.mulVec (transBasis k)) = 0
  marking_unimodular : IsUnit (markingMatrix f s transBasis).det
  base : Set ℂ
  base_open : IsOpen base
  base_nonempty : base.Nonempty
  surface : ℂ → WeierstrassEllipticK3
  g2_holo : ∀ m : ℕ, DifferentiableOn ℂ (fun b => (surface b).g2.coeff m) base
  g3_holo : ∀ m : ℕ, DifferentiableOn ℂ (fun b => (surface b).g3.coeff m) base
  cycles : ∀ b : ℂ, Fin 20 → ClosedFiberedCycle (surface b)
  cycles_base_cont : ∀ k : Fin 20,
    ContinuousOn (fun p : ℂ × ℝ => (cycles p.1 k).baseLoop p.2)
      (base ×ˢ Set.Icc 0 1)
  cycles_fiber_cont : ∀ k : Fin 20,
    ContinuousOn (fun p : ℂ × ℝ × ℝ => (cycles p.1 k).fiberMap p.2.1 p.2.2)
      (base ×ˢ (Set.Icc 0 1 ×ˢ Set.Icc 0 (2 * Real.pi)))
  cycles_intersection : ∀ b ∈ base, ∀ j k : Fin 20,
    HasTransverseIntersection (surface b) (cycles b j) (cycles b k)
      (dotProduct (transBasis j) (Q.mulVec (transBasis k)))
  period : ℂ → fPerpC Q f
  period_mem : ∀ b ∈ base, period b ∈ periodDomain Q f
  period_holo : DifferentiableOn ℂ (fun b => (period b).1) base
  period_proj_inj : ∀ b₁ ∈ base, ∀ b₂ ∈ base, ∀ c : ℂ,
    (period b₁).1 = c • (period b₂).1 → b₁ = b₂
  period_section : ∀ b ∈ base, innerC Q (period b).1 (intVecToC s) = 0
  period_cycles : ∀ b ∈ base, ∀ k : Fin 20,
    innerC Q (period b).1 (intVecToC (transBasis k)) =
      closedCyclePeriod (surface b) (cycles b k)

/-- A cylinder `C` in a Weierstrass elliptic K3 surface `W` lying over a `C^1` embedded path
connecting two distinct singular fibers of `W -> P^1`, with smooth fibers over `(0, 1)`. -/
structure SingularFiberCylinder (W : WeierstrassEllipticK3) where
  basePath : ℝ → ℂ
  fiberMap : ℝ → ℝ → ℂ × ℂ
  base_c1 : ContDiffOn ℝ 1 basePath (Set.Icc 0 1)
  base_inj : Set.InjOn basePath (Set.Icc 0 1)
  start_singular : IsSingularAffineFiber W (basePath 0)
  end_singular : IsSingularAffineFiber W (basePath 1)
  interior_smooth : ∀ s ∈ Set.Ioo 0 1, ¬IsSingularAffineFiber W (basePath s)
  fiber_cont : ContinuousOn (Function.uncurry fiberMap)
    (Set.Icc 0 1 ×ˢ Set.Icc 0 (2 * Real.pi))
  fiber_closed : ∀ s ∈ Set.Icc 0 1, fiberMap s 0 = fiberMap s (2 * Real.pi)
  on_fiber : ∀ s ∈ Set.Icc 0 1, ∀ θ ∈ Set.Icc 0 (2 * Real.pi),
    OnAffineFiber W (basePath s) (fiberMap s θ)
  fiber_c1 : ContDiffOn ℝ 1 (Function.uncurry fiberMap) (Set.Ioo 0 1 ×ˢ Set.univ)
  pullback_integrable : MeasureTheory.IntegrableOn
    (Function.uncurry (holoFormPullback W basePath fiberMap))
    (Set.Icc 0 1 ×ˢ Set.Icc 0 (2 * Real.pi)) MeasureTheory.volume

/-- The open period integral `int_C Omega` of the holomorphic two-form over the cylinder `C`. -/
noncomputable def cylinderPeriod (W : WeierstrassEllipticK3)
    (C : SingularFiberCylinder W) : ℂ :=
  ∫ s in (0 : ℝ)..1, ∫ θ in (0 : ℝ)..(2 * Real.pi),
    holoFormPullback W C.basePath C.fiberMap s θ

/-- A continuously varying local family of cylinders over an open subset `U <= F.base`. -/
def IsContinuousCylinderFamily (F : MarkedEllipticK3Family) (U : Set ℂ)
    (C : ∀ b : ℂ, SingularFiberCylinder (F.surface b)) : Prop :=
  ContinuousOn (fun p : ℂ × ℝ => (C p.1).basePath p.2) (U ×ˢ Set.Icc 0 1) ∧
  ContinuousOn (fun p : ℂ × ℝ × ℝ => (C p.1).fiberMap p.2.1 p.2.2)
    (U ×ˢ (Set.Icc 0 1 ×ˢ Set.Icc 0 (2 * Real.pi)))

/-- Open question (MathOverflow 239426): for every local family of cylinders `C` lying over
paths connecting two distinct singular fibers of marked elliptic K3 surfaces `(X, Omega) ->
P^1`,
is the locally defined open period function `f_C(Omega) = int_C Omega` on the period domain `M`
the restriction of a `C`-linear functional on the ambient vector space `f^perp (x) C`? -/
theorem main :
    ∀ (F : MarkedEllipticK3Family) (U : Set ℂ) (b₀ : ℂ)
      (C : ∀ b : ℂ, SingularFiberCylinder (F.surface b)),
      IsOpen U → U ⊆ F.base → b₀ ∈ U →
      IsContinuousCylinderFamily F U C →
      ∃ (V : Set (fPerpC F.Q F.f)) (f_C : fPerpC F.Q F.f → ℂ)
        (L : fPerpC F.Q F.f →ₗ[ℂ] ℂ) (U₁ : Set ℂ),
        IsOpen V ∧ F.period b₀ ∈ V ∧
        IsOpen U₁ ∧ U₁ ⊆ U ∧ b₀ ∈ U₁ ∧
        (∀ b ∈ U₁, F.period b ∈ V ∧
          f_C (F.period b) = cylinderPeriod (F.surface b) (C b)) ∧
        ∀ Ω ∈ V ∩ periodDomain F.Q F.f, f_C Ω = L Ω := by
  sorry

end OMA.S_mo_239426
