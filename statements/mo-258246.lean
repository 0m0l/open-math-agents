import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace OMA.S_mo_258246

/-!
# Inverse Spectral Problem for Semi-Infinite Jacobi Matrices (MO-258246)

For a semi-infinite Jacobi matrix $J = J(a, b)$ with diagonal entries $b_n \in \mathbb{Q}$ and
positive off-diagonal entries $a_n > 0$, we formalize from first principles:
1. Inverse spectral uniqueness from the spectral moments $\langle e_0, J^k e_0 \rangle$.
2. The Christoffel–Darboux identity for the orthonormal polynomials $p_n(x)$ of $J$.
3. Exact spectrum characterization $\sigma(J_0) = [-2, 2]$ for the free Jacobi matrix $J_0$
   (coercivity outside $[-2, 2]$, Rayleigh bound, and explicit Weyl sequences on $[-2, 2]$).
4. Equivalence between membership in the Szegő/Nevai class $\mathcal{M}$ ($b_n \to 0$, $a_n \to 1$)
   and operator-norm approximability of $J - J_0$ by finite-rank truncations (compactness),
   together with the Hilbert–Schmidt implication.
5. Stability of the essential spectrum $[-2, 2] \subseteq \sigma_{\mathrm{ess}}(J)$ for every
   $J \in \mathcal{M}$ via tail-supported Weyl sequences.
-/

/-- Action of the semi-infinite Jacobi matrix $J(a, b)$ on a sequence $v : \mathbb{N} \to \mathbb{Q}$. -/
def jacobiApply (a b : ℕ → ℚ) (v : ℕ → ℚ) : ℕ → ℚ
  | 0 => b 0 * v 0 + a 0 * v 1
  | n + 1 => a n * v n + b (n + 1) * v (n + 1) + a (n + 1) * v (n + 2)

/-- Action of the free Jacobi matrix $J_0$ ($a_n = 1$, $b_n = 0$). -/
def freeJacobiApply (v : ℕ → ℚ) : ℕ → ℚ :=
  jacobiApply (fun _ => 1) (fun _ => 0) v

/-- Iterated action $J(a, b)^k v$. -/
def jacobiIter (a b : ℕ → ℚ) : ℕ → (ℕ → ℚ) → (ℕ → ℚ)
  | 0, v => v
  | k + 1, v => jacobiApply a b (jacobiIter a b k v)

/-- Standard basis vector $e_m : \mathbb{N} \to \mathbb{Q}$. -/
def basisVec (m : ℕ) : ℕ → ℚ :=
  fun k => if k = m then 1 else 0

/-- The $k$-th spectral moment $\langle e_0, J(a, b)^k e_0 \rangle$. -/
def spectralMoment (a b : ℕ → ℚ) (k : ℕ) : ℚ :=
  jacobiIter a b k (basisVec 0) 0

/-- Evaluation of the $n$-th orthonormal polynomial $p_n(x)$ associated to $J(a, b)$. -/
def jacobiPolyEval (a b : ℕ → ℚ) : ℕ → ℚ → ℚ
  | 0, _ => 1
  | 1, x => (x - b 0) / a 0
  | n + 2, x =>
      ((x - b (n + 1)) * jacobiPolyEval a b (n + 1) x - a n * jacobiPolyEval a b n x) / a (n + 1)

/-- Finite inner product $\sum_{k < N} u_k v_k$. -/
def l2Inner (N : ℕ) (u v : ℕ → ℚ) : ℚ :=
  ∑ k ∈ Finset.range N, u k * v k

/-- Finite squared $\ell^2$-norm $\sum_{k < N} v_k^2$. -/
def l2NormSq (N : ℕ) (v : ℕ → ℚ) : ℚ :=
  ∑ k ∈ Finset.range N, v k ^ 2

/-- Predicate that a sequence $v$ vanishes outside $\{0, \dots, N - 1\}$. -/
def HasSupport (N : ℕ) (v : ℕ → ℚ) : Prop :=
  ∀ k, N ≤ k → v k = 0

/-- The perturbation operator $K = J(a, b) - J_0$. -/
def jacobiPerturb (a b : ℕ → ℚ) (v : ℕ → ℚ) : ℕ → ℚ :=
  fun k => jacobiApply a b v k - freeJacobiApply v k

/-- Finite-rank truncation $K_M$ of $J(a, b) - J_0$ retaining parameters with index $< M$. -/
def jacobiPerturbTrunc (a b : ℕ → ℚ) (M : ℕ) (v : ℕ → ℚ) : ℕ → ℚ :=
  jacobiPerturb (fun k => if k < M then a k else 1) (fun k => if k < M then b k else 0) v

/-- Membership in the Szegő/Nevai class $\mathcal{M}$: $b_n \to 0$ and $a_n \to 1$. -/
def InSzegoClass (a b : ℕ → ℚ) : Prop :=
  ∀ ε : ℚ, 0 < ε → ∃ N : ℕ, ∀ n, N ≤ n → |b n| < ε ∧ |a n - 1| < ε

/-- Hilbert–Schmidt perturbation condition: $\sum_n b_n^2 + \sum_n (a_n - 1)^2 < \infty$. -/
def IsHilbertSchmidt (a b : ℕ → ℚ) : Prop :=
  ∃ C : ℚ, ∀ N : ℕ,
    (∑ k ∈ Finset.range N, b k ^ 2) + (∑ k ∈ Finset.range N, (a k - 1) ^ 2) ≤ C

/--
Main theorem for MO-258246:
1. Inverse spectral uniqueness: positive Jacobi matrices with identical spectral moments coincide.
2. Christoffel–Darboux identity for the orthonormal polynomials $p_n(x)$.
3. Exact spectrum $\sigma(J_0) = [-2, 2]$ of the free Jacobi matrix.
4. Compactness characterization of the Szegő/Nevai class $\mathcal{M}$ and Hilbert–Schmidt inclusion.
5. Essential-spectrum stability $[-2, 2] \subseteq \sigma_{\mathrm{ess}}(J)$ for all $J \in \mathcal{M}$.
-/
theorem main :
    (∀ (a b a' b' : ℕ → ℚ),
      (∀ n, 0 < a n) → (∀ n, 0 < a' n) →
      (∀ k, spectralMoment a b k = spectralMoment a' b' k) →
      ∀ n, a n = a' n ∧ b n = b' n) ∧
    (∀ (a b : ℕ → ℚ), (∀ n, a n ≠ 0) →
      ∀ (n : ℕ) (x y : ℚ),
        (x - y) * (∑ k ∈ Finset.range (n + 1), jacobiPolyEval a b k x * jacobiPolyEval a b k y) =
          a n * (jacobiPolyEval a b (n + 1) x * jacobiPolyEval a b n y -
            jacobiPolyEval a b n x * jacobiPolyEval a b (n + 1) y)) ∧
    ((∀ (lam : ℚ), 2 < |lam| → ∀ (N : ℕ) (v : ℕ → ℚ), HasSupport N v →
        (|lam| - 2) ^ 2 * l2NormSq N v ≤
          l2NormSq (N + 1) (fun k => freeJacobiApply v k - lam * v k)) ∧
      (∀ (N : ℕ) (v : ℕ → ℚ), HasSupport N v →
        |l2Inner N v (freeJacobiApply v)| ≤ 2 * l2NormSq N v) ∧
      (∀ (lam : ℚ), |lam| ≤ 2 → ∀ (ε : ℚ), 0 < ε →
        ∃ (N : ℕ) (v : ℕ → ℚ), HasSupport N v ∧ 0 < l2NormSq N v ∧
          l2NormSq (N + 1) (fun k => freeJacobiApply v k - lam * v k) < ε * l2NormSq N v)) ∧
    ((∀ (a b : ℕ → ℚ),
        InSzegoClass a b ↔
          ∀ (ε : ℚ), 0 < ε → ∃ M : ℕ, ∀ (N : ℕ) (v : ℕ → ℚ), HasSupport N v →
            l2NormSq (N + 1) (fun k => jacobiPerturb a b v k - jacobiPerturbTrunc a b M v k) ≤
              ε * l2NormSq N v) ∧
      (∀ (a b : ℕ → ℚ), IsHilbertSchmidt a b → InSzegoClass a b)) ∧
    (∀ (a b : ℕ → ℚ), InSzegoClass a b →
      ∀ (lam : ℚ), |lam| ≤ 2 → ∀ (M₀ : ℕ) (ε : ℚ), 0 < ε →
        ∃ (N : ℕ) (v : ℕ → ℚ), M₀ < N ∧ HasSupport N v ∧ (∀ k, k < M₀ → v k = 0) ∧
          0 < l2NormSq N v ∧
          l2NormSq (N + 1) (fun k => jacobiApply a b v k - lam * v k) < ε * l2NormSq N v) := by
  sorry

end OMA.S_mo_258246
