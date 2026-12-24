import Mathlib

/-!
# Schrodinger operator with magnetic field: eigenvalues

Source: https://mathoverflow.net/questions/352734 (user152385, 2020; CC BY-SA).

Consider the self-adjoint magnetic Schrödinger operator on $L^2(\mathbb{R}^N)$,
$$
H = -\frac{1}{2}(\nabla - i A)^2 + V,
$$
where $A \in C^\infty(\mathbb{R}^N, \mathbb{R}^N)$, $V \in C^\infty(\mathbb{R}^N)$,
$V \ge 0$, and $V(x) \to \infty$ as $|x| \to \infty$. The question asks whether $H$
has a purely discrete spectrum.

Conventions:
* $\mathbb{R}^N$ is `Fin N → ℝ` equipped with Lebesgue measure `volume` (`1 ≤ N`), and
  $L^2(\mathbb{R}^N) = L^2(\mathbb{R}^N, \mathbb{C})$ is Mathlib's `Lp ℂ 2 volume`.
* $C^\infty$ smoothness is Mathlib `ContDiff ℝ (⊤ : ℕ∞)`.
* $V(x) \to \infty$ as $|x| \to \infty$ is `Tendsto V (cocompact (Fin N → ℝ)) atTop`.
* Magnetic weak derivatives $D_j^A u = (\partial_j - i A_j) u \in L^2(\mathbb{R}^N)$ are
  defined via integration by parts against all smooth compactly supported test functions
  $\varphi \in C_c^\infty(\mathbb{R}^N, \mathbb{C})$.
* The self-adjoint operator $H = -\frac{1}{2}(\nabla - i A)^2 + V$ is realized via its
  closed nonnegative magnetic quadratic form
  $q_{A, V}(u, \varphi) = \frac{1}{2} \sum_{j=0}^{N-1} \langle D_j^A u, D_j^A \varphi \rangle_{L^2} + \langle \sqrt{V} u, \sqrt{V} \varphi \rangle_{L^2}$
  on the magnetic form domain $\{u \in L^2(\mathbb{R}^N) : D_j^A u \in L^2,\; \sqrt{V} u \in L^2\}$
  (by Leinfelder–Simader / Simon, $-\frac{1}{2}(\nabla - i A)^2 + V$ is essentially
  self-adjoint on $C_c^\infty(\mathbb{R}^N)$ for all smooth $A$ and smooth $V \ge 0$, so its
  unique self-adjoint realization coincides with this Friedrichs form operator).
* Purely discrete spectrum is stated via the existence of an $\mathbb{N}$-indexed
  orthonormal `HilbertBasis` of $L^2(\mathbb{R}^N)$ consisting of eigenfunctions of $H$
  whose eigenvalues $\lambda_k \ge 0$ satisfy $\lambda_k \to +\infty$ as $k \to \infty$.
-/

open MeasureTheory Filter Topology

namespace OMA.S_mo_352734

/-- Euclidean space $\mathbb{R}^N$ represented as `Fin N → ℝ`. -/
abbrev RN (N : ℕ) : Type := Fin N → ℝ

/-- The complex Hilbert space $L^2(\mathbb{R}^N, \mathbb{C})$. -/
abbrev L2_RN (N : ℕ) : Type := Lp ℂ 2 (volume : Measure (RN N))

/-- Smooth compactly supported complex-valued test functions $C_c^\infty(\mathbb{R}^N, \mathbb{C})$. -/
def IsTestFun (N : ℕ) (φ : RN N → ℂ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) φ ∧ HasCompactSupport φ

/-- `v` is the `j`-th weak magnetic derivative $D_j^A u = (\partial_j - i A_j) u$ on $\mathbb{R}^N$. -/
def HasMagWeakDeriv {N : ℕ} (A : RN N → RN N) (j : Fin N) (u v : L2_RN N) : Prop :=
  ∀ φ : RN N → ℂ, IsTestFun N φ →
    ∫ x : RN N, (v : RN N → ℂ) x * φ x =
    ∫ x : RN N, (u : RN N → ℂ) x *
      (-fderiv ℝ φ x (Pi.single j 1) - Complex.I * (A x j : ℂ) * φ x)

/-- Canonical choice of $D_j^A u \in L^2(\mathbb{R}^N)$ (or `0` if none exists). -/
noncomputable def magWeakDeriv {N : ℕ} (A : RN N → RN N) (j : Fin N) (u : L2_RN N) : L2_RN N :=
  open Classical in
  if h : ∃ v : L2_RN N, HasMagWeakDeriv A j u v then h.choose else 0

/-- Membership of $\sqrt{V} \cdot u$ in $L^2(\mathbb{R}^N)$. -/
def HasSqrtVMul {N : ℕ} (V : RN N → ℝ) (u : L2_RN N) : Prop :=
  MemLp (fun x : RN N => (Real.sqrt (V x) : ℂ) * (u : RN N → ℂ) x) 2 (volume : Measure (RN N))

/-- Multiplication by $\sqrt{V}$ as an element of $L^2(\mathbb{R}^N)$ (or `0` if not in $L^2$). -/
noncomputable def sqrtVMul {N : ℕ} (V : RN N → ℝ) (u : L2_RN N) : L2_RN N :=
  open Classical in
  if h : HasSqrtVMul V u then h.toLp _ else 0

/-- The magnetic quadratic form domain
$\{u \in L^2(\mathbb{R}^N) : \forall j,\, D_j^A u \in L^2(\mathbb{R}^N) \text{ and } \sqrt{V} u \in L^2(\mathbb{R}^N)\}$. -/
def FormDomain {N : ℕ} (A : RN N → RN N) (V : RN N → ℝ) (u : L2_RN N) : Prop :=
  (∀ j : Fin N, ∃ v : L2_RN N, HasMagWeakDeriv A j u v) ∧ HasSqrtVMul V u

/-- The magnetic Schrödinger sesquilinear form
$q_{A, V}(u, \varphi) = \frac{1}{2} \sum_{j=0}^{N-1} \langle D_j^A u, D_j^A \varphi \rangle_{L^2} + \langle \sqrt{V} u, \sqrt{V} \varphi \rangle_{L^2}$. -/
noncomputable def magForm {N : ℕ} (A : RN N → RN N) (V : RN N → ℝ) (u φ : L2_RN N) : ℂ :=
  (1 / 2 : ℂ) * (∑ j : Fin N, @inner ℂ (L2_RN N) _ (magWeakDeriv A j u) (magWeakDeriv A j φ)) +
    @inner ℂ (L2_RN N) _ (sqrtVMul V u) (sqrtVMul V φ)

/-- The self-adjoint Friedrichs operator $H = -\frac{1}{2}(\nabla - i A)^2 + V$:
`HasMagOp A V u f` holds iff $u \in \operatorname{Dom}(H)$ and $H u = f$. -/
def HasMagOp {N : ℕ} (A : RN N → RN N) (V : RN N → ℝ) (u f : L2_RN N) : Prop :=
  FormDomain A V u ∧ ∀ φ : L2_RN N, FormDomain A V φ → magForm A V u φ = @inner ℂ (L2_RN N) _ f φ

/-- Every magnetic Schrödinger operator $H = -\frac{1}{2}(\nabla - i A)^2 + V$ on $L^2(\mathbb{R}^N)$
($N \ge 1$) with $A \in C^\infty(\mathbb{R}^N, \mathbb{R}^N)$, $V \in C^\infty(\mathbb{R}^N)$,
$V \ge 0$, and $V(x) \to \infty$ as $|x| \to \infty$ has purely discrete spectrum. -/
theorem main :
    ∀ (N : ℕ), 1 ≤ N →
    ∀ (A : RN N → RN N) (V : RN N → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) A →
      ContDiff ℝ (⊤ : ℕ∞) V →
      (∀ x : RN N, 0 ≤ V x) →
      Tendsto V (cocompact (RN N)) atTop →
      ∃ (b : HilbertBasis ℕ ℂ (L2_RN N)) (lam : ℕ → ℝ),
        (∀ k : ℕ, 0 ≤ lam k) ∧
        Tendsto lam atTop atTop ∧
        ∀ k : ℕ, HasMagOp A V (b k) ((lam k : ℂ) • b k) := by
  sorry

end OMA.S_mo_352734
