import Mathlib

/-!
# Conformal L^p rigidity of Riemannian manifolds with boundary

Source: https://mathoverflow.net/questions/292695

We formalize the question for compact connected oriented `d`-dimensional smooth Riemannian
manifolds with smooth boundary realized as regular sublevel sets `M = {x : φ x ≤ 0} ⊆ ℝ^d`
equipped with smooth symmetric positive-definite metric tensors `g, h`.

For positive-definite metric matrices `G, H`, the oriented conformal linear group is
`CO(G, H) = {λ R | λ > 0, Rᵀ H R = G, det R > 0}`, and the Hilbert–Schmidt norm on
`Hom((ℝ^d, G), (ℝ^d, H))` induced by `G` and `H` is `√(tr(G⁻¹ Aᵀ H A))`.
The conformal `L^p` deviation energy of a smooth immersion `f : M → N` is
`E_p(f) = ∫⁻_{x ∈ M} dist(df_x, CO(g_x, h_{f(x)}))^p * √(det g_x) dx`.

The theorem `main` states the affirmative claim that for all `d ≥ 1`, `p > d`, and all such
compact oriented `d`-dimensional Riemannian manifolds with smooth boundary `(M, g)` and `(N, h)`,
if `inf_{f ∈ F} E_p(f) = 0` over all smooth immersions `f : M → N`, then there exists a smooth
conformal immersion `M → N`. (The companion proof refutes `main` via `d = 4`, `p = 5`,
`M = N = B̄_1(0) ⊂ ℝ^4`, `g(x) = diag(1 + x_2^2, 1, 1, 1)`, and flat `h = I_4`.)
-/

open scoped BigOperators ContDiff ENNReal
open MeasureTheory Matrix

namespace OMA.S_mo_292695

/-- A compact connected smooth codimension-0 submanifold with smooth boundary in `ℝ^d`,
specified as the regular sublevel set `{x | definingFn x ≤ 0}` of a `C^∞` function. -/
structure SmoothCompactDomain (d : ℕ) where
  definingFn : (Fin d → ℝ) → ℝ
  smooth_fn : ContDiff ℝ ∞ definingFn
  reg_bdy : ∀ x, definingFn x = 0 → fderiv ℝ definingFn x ≠ 0
  compact_set : IsCompact {x | definingFn x ≤ 0}
  connected_set : IsConnected {x | definingFn x ≤ 0}
  nonempty_int : {x | definingFn x < 0}.Nonempty

/-- Underlying point set `{x | definingFn x ≤ 0}` of a smooth compact domain. -/
def SmoothCompactDomain.carrier {d : ℕ} (M : SmoothCompactDomain d) : Set (Fin d → ℝ) :=
  {x | M.definingFn x ≤ 0}

/-- A smooth Riemannian metric tensor on `ℝ^d`, represented by a `C^∞` family of symmetric
positive-definite `d × d` real matrices. -/
structure SmoothMetric (d : ℕ) where
  mat : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ
  smooth_mat : ∀ i j, ContDiff ℝ ∞ (fun x => mat x i j)
  posDef : ∀ x, (mat x).PosDef

/-- Orientation-preserving linear isometries from `(ℝ^d, G)` to `(ℝ^d, H)`. -/
def soPair {d : ℕ} (G H : Matrix (Fin d) (Fin d) ℝ) : Set (Matrix (Fin d) (Fin d) ℝ) :=
  {R | R.transpose * H * R = G ∧ 0 < R.det}

/-- Orientation-preserving conformal linear maps `CO(G, H) = {λ R | λ > 0, R ∈ SO(G, H)}`. -/
def coPair {d : ℕ} (G H : Matrix (Fin d) (Fin d) ℝ) : Set (Matrix (Fin d) (Fin d) ℝ) :=
  {B | ∃ (lam : ℝ) (R : Matrix (Fin d) (Fin d) ℝ), 0 < lam ∧ R ∈ soPair G H ∧ B = lam • R}

/-- The metric-induced Hilbert–Schmidt (Frobenius) norm on `Hom((ℝ^d, G), (ℝ^d, H))`. -/
noncomputable def homNorm {d : ℕ} (G H A : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  Real.sqrt ((G⁻¹ * A.transpose * H * A).trace)

/-- Pointwise distance from `A` to `CO(G, H)` in the metric-induced Hilbert–Schmidt norm. -/
noncomputable def distToCO {d : ℕ} (G H A : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  sInf {r : ℝ | ∃ B ∈ coPair G H, r = homNorm G H (A - B)}

/-- Jacobian matrix of `f : (Fin d → ℝ) → (Fin d → ℝ)` at `x` in the standard basis. -/
noncomputable def jacMat {d : ℕ} (f : (Fin d → ℝ) → (Fin d → ℝ)) (x : Fin d → ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  LinearMap.toMatrix (Pi.basisFun ℝ (Fin d)) (Pi.basisFun ℝ (Fin d)) (fderiv ℝ f x).toLinearMap

/-- A smooth (`C^∞`) immersion `f : M → N` between smooth compact `d`-dimensional domains. -/
def IsSmoothImmersion {d : ℕ} (M N : SmoothCompactDomain d)
    (f : (Fin d → ℝ) → (Fin d → ℝ)) : Prop :=
  (∃ U : Set (Fin d → ℝ), IsOpen U ∧ M.carrier ⊆ U ∧ ContDiffOn ℝ ∞ f U) ∧
    Set.MapsTo f M.carrier N.carrier ∧
    ∀ x ∈ M.carrier, (jacMat f x).det ≠ 0

/-- A smooth conformal immersion `f : (M, g) → (N, h)` (with `df_x ∈ CO(g_x, h_{f(x)})`). -/
def IsSmoothConformalImmersion {d : ℕ} (M : SmoothCompactDomain d) (g : SmoothMetric d)
    (N : SmoothCompactDomain d) (h : SmoothMetric d)
    (f : (Fin d → ℝ) → (Fin d → ℝ)) : Prop :=
  IsSmoothImmersion M N f ∧
    ∀ x ∈ M.carrier, jacMat f x ∈ coPair (g.mat x) (h.mat (f x))

/-- The conformal `L^p` deviation energy `∫_M dist(df_x, CO(g_x, h_{f(x)}))^p √(det g_x) dx`,
expressed as an extended nonnegative Lebesgue integral. -/
noncomputable def conformalEnergy {d : ℕ} (M : SmoothCompactDomain d)
    (g h : SmoothMetric d) (p : ℝ) (f : (Fin d → ℝ) → (Fin d → ℝ)) : ℝ≥0∞ :=
  ∫⁻ x in M.carrier,
    ENNReal.ofReal ((distToCO (g.mat x) (h.mat (f x)) (jacMat f x)) ^ p *
      Real.sqrt (g.mat x).det)

/-- Affirmative statement of MO 292695 for compact connected oriented `d`-dimensional smooth
Riemannian manifolds with smooth boundary realized in `ℝ^d`, and `p > d`. -/
theorem main :
    ∀ (d : ℕ) (_hd : 1 ≤ d) (p : ℝ) (_hp : (d : ℝ) < p)
      (M N : SmoothCompactDomain d) (g h : SmoothMetric d),
      sInf {e : ℝ≥0∞ | ∃ f, IsSmoothImmersion M N f ∧ e = conformalEnergy M g h p f} = 0 →
      ∃ f, IsSmoothConformalImmersion M g N h f := by
  sorry

end OMA.S_mo_292695
