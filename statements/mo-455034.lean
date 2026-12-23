import Mathlib

/-!
# Approximating $L^p$ functions by eigenfunctions of Laplacian

Source: https://mathoverflow.net/questions/455034 (ze min jiang, 2023; CC BY-SA).

Let $\mathcal{O} \subset \mathbb{R}^N$ be a bounded domain with $C^m$ boundary, where
$m \ge 2$ is an integer, $p \ge 2$, and $m \ge \frac{N(p-2)}{2p}$.
Let $0 > \lambda_0 > \lambda_1 \ge \lambda_2 \ge \cdots$ (with $\lambda_k \to -\infty$)
and $\{\omega_k\}_{k=0}^\infty$ be the eigensystem of the Dirichlet Laplacian $\Delta$ on
$\mathcal{O}$ (an orthonormal basis of $L^2(\mathcal{O})$ and orthogonal basis of
$H_0^1(\mathcal{O})$ consisting of Dirichlet eigenfunctions of $\Delta$ with eigenvalues
$\lambda_k$), and let $P_n v = \sum_{k=0}^{n-1} \langle v, \omega_k \rangle_{L^2} \omega_k$.

MathOverflow 455034 asks whether for every $v \in L^p(\mathcal{O}) \cap H_0^1(\mathcal{O})$,
$P_n v \to v$ in $L^p(\mathcal{O})$ as $n \to \infty$ (and whether $\{\omega_k\}$ is a
Schauder basis of $L^p(\mathcal{O})$, which implies the former). We formalize the weaker
affirmative claim (convergence in $L^p(\mathcal{O})$ for all $v \in L^p(\mathcal{O}) \cap H_0^1(\mathcal{O})$),
so its refutation settles both questions negatively.
-/

open MeasureTheory Filter Topology
open scoped ENNReal

namespace OMA.S_mo_455034

/-- $N$-dimensional Euclidean space $\mathbb{R}^N$ with standard Euclidean norm and Lebesgue measure. -/
abbrev EN (N : ℕ) : Type := EuclideanSpace ℝ (Fin N)

/-- Real-valued Hilbert space $L^2(\mathcal{O}, \mathbb{R})$. -/
abbrev L2Domain {N : ℕ} (O : Set (EN N)) : Type :=
  Lp ℝ 2 (volume.restrict O)

/-- A bounded connected open set $\mathcal{O} \subset \mathbb{R}^N$ with $C^m$ boundary
(defined locally by a $C^m$ submersion $\rho$ with $\mathcal{O} \cap U = \{\rho < 0\}$). -/
def IsBoundedCmDomain (N m : ℕ) (O : Set (EN N)) : Prop :=
  IsOpen O ∧ O.Nonempty ∧ IsConnected O ∧ Bornology.IsBounded O ∧
    ∀ x₀ ∈ frontier O,
      ∃ (U : Set (EN N)) (ρ : EN N → ℝ),
        IsOpen U ∧ x₀ ∈ U ∧ ContDiff ℝ (m : ℕ∞) ρ ∧ fderiv ℝ ρ x₀ ≠ 0 ∧
        ∀ x ∈ U, x ∈ O ↔ ρ x < 0

/-- Smooth compactly supported real-valued test functions $C_c^\infty(\mathcal{O}, \mathbb{R})$. -/
def IsTestFunOn {N : ℕ} (O : Set (EN N)) (φ : EN N → ℝ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ O

/-- `v` is the $j$-th weak partial derivative $\partial_j u$ on $\mathcal{O}$. -/
def HasWeakDerivOn {N : ℕ} (O : Set (EN N)) (j : Fin N) (u v : L2Domain O) : Prop :=
  ∀ φ : EN N → ℝ, IsTestFunOn O φ →
    ∫ x in O, (v : EN N → ℝ) x * φ x =
      - ∫ x in O, (u : EN N → ℝ) x * fderiv ℝ φ x (EuclideanSpace.single j 1)

/-- `g` is the weak gradient $\nabla u \in L^2(\mathcal{O})^N$ of `u` on $\mathcal{O}$. -/
def HasWeakGradOn {N : ℕ} (O : Set (EN N)) (u : L2Domain O) (g : Fin N → L2Domain O) : Prop :=
  ∀ j : Fin N, HasWeakDerivOn O j u (g j)

/-- Canonical weak gradient of `u` on $\mathcal{O}$ (or `0` if none exists). -/
noncomputable def weakGrad {N : ℕ} (O : Set (EN N)) (u : L2Domain O) : Fin N → L2Domain O :=
  open Classical in
  if h : ∃ g : Fin N → L2Domain O, HasWeakGradOn O u g then h.choose else 0

/-- The Dirichlet inner product $\int_{\mathcal{O}} \nabla u \cdot \nabla v\, dx$. -/
noncomputable def dirichletInner {N : ℕ} (O : Set (EN N)) (u v : L2Domain O) : ℝ :=
  ∑ j : Fin N, @inner ℝ (L2Domain O) _ (weakGrad O u j) (weakGrad O v j)

/-- Membership in the Sobolev space $H_0^1(\mathcal{O})$ (closure of $C_c^\infty(\mathcal{O})$ in $H^1(\mathcal{O})$). -/
def InH01 {N : ℕ} (O : Set (EN N)) (u : L2Domain O) : Prop :=
  ∃ g : Fin N → L2Domain O, HasWeakGradOn O u g ∧
    ∀ ε : ℝ, 0 < ε →
      ∃ φ : EN N → ℝ, IsTestFunOn O φ ∧
        (∫ x in O, ((u : EN N → ℝ) x - φ x) ^ 2) +
          ∑ j : Fin N, (∫ x in O, ((g j : EN N → ℝ) x -
            fderiv ℝ φ x (EuclideanSpace.single j 1)) ^ 2) < ε ^ 2

/-- `(lam, ω)` is an eigensystem of the Dirichlet Laplacian $\Delta$ on $\mathcal{O}$:
$0 > \lambda_0 > \lambda_1 \ge \lambda_2 \ge \cdots$ with $\lambda_k \to -\infty$,
`ω` is an orthonormal basis of $L^2(\mathcal{O})$ contained in $H_0^1(\mathcal{O})$, and
each $\omega_k$ satisfies $-\int_{\mathcal{O}} \nabla \omega_k \cdot \nabla v = \lambda_k \int_{\mathcal{O}} \omega_k v$
for all $v \in H_0^1(\mathcal{O})$ (which also makes `ω` an orthogonal basis of $H_0^1(\mathcal{O})$). -/
def IsDirichletEigensystem {N : ℕ} (O : Set (EN N)) (lam : ℕ → ℝ)
    (ω : HilbertBasis ℕ ℝ (L2Domain O)) : Prop :=
  (∀ k : ℕ, lam k < 0) ∧
  lam 1 < lam 0 ∧
  Antitone lam ∧
  Tendsto lam atTop atBot ∧
  (∀ k : ℕ, InH01 O (ω k)) ∧
  (∀ k : ℕ, ∀ v : L2Domain O, InH01 O v →
    dirichletInner O (ω k) v = - lam k * @inner ℝ (L2Domain O) _ (ω k) v)

/-- Finite-dimensional orthogonal projection $P_n v = \sum_{k=0}^{n-1} \langle v, \omega_k \rangle_{L^2} \omega_k$. -/
noncomputable def eigenProj {N : ℕ} {O : Set (EN N)} (ω : HilbertBasis ℕ ℝ (L2Domain O))
    (n : ℕ) (v : L2Domain O) : L2Domain O :=
  ∑ k ∈ Finset.range n, (@inner ℝ (L2Domain O) _ v (ω k)) • ω k

/-- MathOverflow 455034: on a bounded $C^m$ domain $\mathcal{O} \subset \mathbb{R}^N$ with
$m \ge 2$, $p \ge 2$, and $m \ge \frac{N(p-2)}{2p}$, does $P_n v \to v$ in $L^p(\mathcal{O})$
for every $v \in L^p(\mathcal{O}) \cap H_0^1(\mathcal{O})$? -/
theorem main :
    ∀ (N m : ℕ) (p : ℝ) (O : Set (EN N)),
      1 ≤ N →
      2 ≤ m →
      2 ≤ p →
      (N : ℝ) * (p - 2) / (2 * p) ≤ (m : ℝ) →
      IsBoundedCmDomain N m O →
      ∀ (lam : ℕ → ℝ) (ω : HilbertBasis ℕ ℝ (L2Domain O)),
        IsDirichletEigensystem O lam ω →
        ∀ v : L2Domain O,
          InH01 O v →
          MemLp (v : EN N → ℝ) (ENNReal.ofReal p) (volume.restrict O) →
          Tendsto (fun n : ℕ =>
            eLpNorm (fun x : EN N => (eigenProj ω n v : EN N → ℝ) x - (v : EN N → ℝ) x)
              (ENNReal.ofReal p) (volume.restrict O)) atTop (𝓝 0) := by
  sorry

end OMA.S_mo_455034
