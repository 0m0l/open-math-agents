import Mathlib

/-!
# Splitting principle for real vector bundles (orthogonal decomposition, Weyl invariants, and multiplicative sequences)

Source: https://mathoverflow.net/questions/347525
Where the claims appear:
- Question (ii) and (iii) (John Roe, Elliptic Operators, Topology and Asymptotic Methods,
  Lemma 2.27): multiplicative sequences `∏_j g(p_1(P_j))` expressed as polynomials in the
  Pontryagin classes, and odd-dimensional invariance when `g(0) = 1`.
- Question comment [3]: real orthogonal splitting of a metrized real vector space of dimension `d`
  into `⌊d / 2⌋` mutually orthogonal `2`-planes (plus a `1`-plane when `d` is odd).
- Question comment [1]: the Weyl-group invariant characterization underlying
  `H^*(BG; ℚ) ↪ H^*(BT; ℚ)` for `G = SO(2n+1)` (hyperoctahedral group `W(B_n)`) and
  `G = SO(2n)` (even-sign hyperoctahedral group `W(D_n)`).
- Question comment [0]: pullback preserves direct sums of rank-`2` subbundles, together with the
  Pontryagin-Euler numerical obstruction showing that a bundle with `p_1 = 0` and `e = 2` (such as
  `TS^{2m}` for `m ≥ 2`, e.g. `TS^8`) cannot split into oriented rank-`2` bundles with those
  total Pontryagin and Euler classes.

Conventions mapped to Mathlib:
- Orthogonal `2`-plane decomposition is stated in `EuclideanSpace ℝ (Fin d)`.
- Pullback preservation is stated for continuous families of symmetric idempotent rank-`2`
  orthogonal projection matrices `Π : Fin k → C(Y, Matrix (Fin d) (Fin d) ℝ)` pulled back along
  `h : C(X, Y)`.
- Polynomial invariants use `MvPolynomial (Fin n) ℚ` and `MvPolynomial.esymm`.
- What is NOT stated here: topological cohomology injectivity `p^* : H^*(X) → H^*(F_E)` and
  `H^*(BG; ℚ) → H^*(BT; ℚ)` (nor the nonexistence of an almost complex structure on `S^8` in
  singular cohomology), as Mathlib does not carry classifying-space cohomology or Pontryagin
  classes of smooth manifolds.

Credit: @yhay81
-/

namespace OMA.S_mo_347525

/-- Action of a signed permutation `(σ, ε)` in the hyperoctahedral Weyl group `W(B_n)` on
`MvPolynomial (Fin n) ℚ`, sending `X i` to `(±1) * X (σ i)`. -/
noncomputable def signedPermHom (n : ℕ) (σ : Equiv.Perm (Fin n)) (ε : Fin n → Bool) :
    MvPolynomial (Fin n) ℚ →ₐ[ℚ] MvPolynomial (Fin n) ℚ :=
  MvPolynomial.aeval fun i =>
    (if ε i then (-1 : ℚ) else 1) • MvPolynomial.X (σ i)

/-- The `k`-th formal Pontryagin polynomial `e_k(x_0^2, ..., x_{n-1}^2)`. -/
noncomputable def pontryaginPoly (n k : ℕ) : MvPolynomial (Fin n) ℚ :=
  MvPolynomial.aeval (fun i : Fin n => MvPolynomial.X i ^ 2) (MvPolynomial.esymm (Fin n) ℚ k)

/-- The formal Euler polynomial `∏_{i} x_i`. -/
noncomputable def eulerPoly (n : ℕ) : MvPolynomial (Fin n) ℚ :=
  ∏ i : Fin n, MvPolynomial.X i

/-- Evaluation homomorphism substituting `X k ↦ pontryaginPoly n (k + 1)`. -/
noncomputable def pontryaginEval (n : ℕ) :
    MvPolynomial (Fin n) ℚ →ₐ[ℚ] MvPolynomial (Fin n) ℚ :=
  MvPolynomial.aeval fun k : Fin n => pontryaginPoly n (k.1 + 1)

/-- `W(B_n)`-invariance: fixed by all permutations and all sign flips. -/
def IsWBInvariant (n : ℕ) (f : MvPolynomial (Fin n) ℚ) : Prop :=
  ∀ (σ : Equiv.Perm (Fin n)) (ε : Fin n → Bool), signedPermHom n σ ε f = f

/-- `W(D_n)`-invariance: fixed by all permutations and all even-parity sign flips. -/
def IsWDInvariant (n : ℕ) (f : MvPolynomial (Fin n) ℚ) : Prop :=
  ∀ (σ : Equiv.Perm (Fin n)) (ε : Fin n → Bool),
    (Finset.univ.filter fun i => ε i = true).card % 2 = 0 → signedPermHom n σ ε f = f

/-- A continuous orthogonal splitting of the trivial bundle `Y × ℝ^d` into `k` rank-`2` subbundles,
represented by pairwise orthogonal symmetric idempotent trace-`2` projections summing to `1`. -/
def IsOrthPlaneSplitting {Y : Type} [TopologicalSpace Y] (d k : ℕ)
    (P : Fin k → C(Y, Matrix (Fin d) (Fin d) ℝ)) : Prop :=
  (∀ j y, (P j y).transpose = P j y) ∧
  (∀ j y, P j y * P j y = P j y) ∧
  (∀ j y, Matrix.trace (P j y) = 2) ∧
  (∀ i j y, i ≠ j → P i y * P j y = 0) ∧
  (∀ y, ∑ j : Fin k, P j y = 1)

theorem main : (∀ d : ℕ, ∃ (P : Fin (d / 2) → Submodule ℝ (EuclideanSpace ℝ (Fin d))) (L : Submodule ℝ (EuclideanSpace ℝ (Fin d))), (∀ j, Module.finrank ℝ (P j) = 2) ∧ (∀ i j, i ≠ j → ∀ u ∈ P i, ∀ v ∈ P j, inner ℝ u v = 0) ∧ (d % 2 = 0 → L = ⊥) ∧ (d % 2 = 1 → Module.finrank ℝ L = 1) ∧ (∀ j, ∀ u ∈ P j, ∀ v ∈ L, inner ℝ u v = 0) ∧ (⨆ j, P j) ⊔ L = ⊤) ∧ (∀ (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] (d k : ℕ) (h : C(X, Y)) (P : Fin k → C(Y, Matrix (Fin d) (Fin d) ℝ)), IsOrthPlaneSplitting d k P → IsOrthPlaneSplitting d k (fun j => (P j).comp h)) ∧ (∀ (n : ℕ) (f : MvPolynomial (Fin n) ℚ), IsWBInvariant n f ↔ ∃ g : MvPolynomial (Fin n) ℚ, f = pontryaginEval n g) ∧ (∀ (n : ℕ) (f : MvPolynomial (Fin n) ℚ), IsWDInvariant n f ↔ ∃ g h : MvPolynomial (Fin n) ℚ, f = pontryaginEval n g + eulerPoly n * pontryaginEval n h) ∧ (∀ (n : ℕ) (g : Polynomial ℚ), (∃ Q : MvPolynomial (Fin n) ℚ, (∏ i : Fin n, Polynomial.aeval (MvPolynomial.X i ^ 2) g) = pontryaginEval n Q) ∧ (g.eval 0 = 1 → ∀ x : Fin n → ℚ, ∏ i : Fin (n + 1), g.eval (Fin.snoc x 0 i ^ 2) = ∏ i : Fin n, g.eval (x i ^ 2))) ∧ (∀ (m : ℕ), 1 ≤ m → ∀ e : Fin m → ℝ, (∑ i : Fin m, e i ^ 2 = 0) → (∏ i : Fin m, e i) ≠ 2) := by sorry

end OMA.S_mo_347525
