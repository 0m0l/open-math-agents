import Mathlib

/-!
# Energy decay for bacterial chemotaxis with unequal boundary concentrations
Hong and Wang, arXiv:2101.07405, system (1.4) and the published Remark 2.1.
The stationary cell and signal profiles are U and V. The fields are the
integrated cell-density perturbation and the relative signal perturbation.
Different fixed positive concentrations at x=0 and x=1 are allowed.
-/

namespace OMA.S_arxiv_2101_07405

abbrev I := Set.Icc (0 : ℝ) 1

structure Profile (D : ℝ) where
  U : ℝ → ℝ
  V : ℝ → ℝ
  W : ℝ → ℝ
  Vx : ℝ → ℝ
  uCont : Continuous U
  vCont : Continuous V
  wCont : Continuous W
  vxCont : Continuous Vx
  pos : ∀ x ∈ I, 0 < U x ∧ 0 < V x
  inverse : ∀ x ∈ I, W x * U x = 1
  weightD : ∀ x ∈ I, HasDerivAt W (-Vx x * W x) x
  signalD : ∀ x ∈ I, HasDerivAt V (Vx x) x
  signalDD : ∀ x ∈ I, HasDerivAt Vx (U x * V x / D) x

structure Perturbation where
  val : ℝ → ℝ → ℝ
  dx : ℝ → ℝ → ℝ
  dxx : ℝ → ℝ → ℝ
  dt : ℝ → ℝ → ℝ
  c : Continuous (Function.uncurry val)
  cx : Continuous (Function.uncurry dx)
  cxx : Continuous (Function.uncurry dxx)
  ct : Continuous (Function.uncurry dt)
  spaceD : ∀ t x, x ∈ I → HasDerivAt (val t) (dx t x) x
  spaceDD : ∀ t x, x ∈ I → HasDerivAt (dx t) (dxx t x) x
  timeD : ∀ t x, x ∈ I → HasDerivAt (fun s => val s x) (dt t x) t

noncomputable def energy {D : ℝ} (p : Profile D) (f z : Perturbation) (t : ℝ) : ℝ :=
  ∫ x in (0:ℝ)..1, (p.W x * f.val t x ^ 2 + p.V x * z.val t x ^ 2) / 2

/-- In the two equations, s=1 is the nonlinear system and s=0 its linearization.
The coefficients m and K can be taken as a positive lower bound for the three
dissipation weights and an upper bound for the two energy weights respectively. -/
theorem main : ∀ (D T s m K : ℝ) (p : Profile D) (f z : Perturbation)
    (_hD : 0 < D) (_hm : 0 < m) (_hK : 0 < K)
    (_hweights : ∀ x ∈ I, m ≤ p.W x ∧ m ≤ D*p.V x ∧
      m ≤ p.U x*p.V x/2 ∧ p.W x ≤ K ∧ p.V x ≤ K)
    (_hboundary : ∀ t ∈ Set.Icc 0 T, f.val t 0 = 0 ∧ f.val t 1 = 0 ∧
      z.val t 0 = 0 ∧ z.val t 1 = 0)
    (_heq : ∀ t ∈ Set.Icc 0 T, ∀ x ∈ I,
      f.dt t x = f.dxx t x - p.Vx x*f.dx t x -
        (p.U x + s*f.dx t x)*(p.Vx x*z.val t x+p.V x*z.dx t x) ∧
      p.V x*z.dt t x = D*p.V x*z.dxx t x + 2*D*p.Vx x*z.dx t x -
        p.V x*f.dx t x*(1+s*z.val t x))
    (_hsmall : ∀ t ∈ Set.Icc 0 T, ∀ x ∈ I,
      |s*p.W x*f.val t x*p.V x| ≤ m/4 ∧
      |s*p.W x*f.val t x*p.Vx x| ≤ m/4 ∧ |s*p.V x*f.dx t x| ≤ m/4),
    ∀ t ∈ Set.Icc 0 T, energy p f z t ≤
      Real.exp (-(m/K)*t) * energy p f z 0 := by sorry

end OMA.S_arxiv_2101_07405
