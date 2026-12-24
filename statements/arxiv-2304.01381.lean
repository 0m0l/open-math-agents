import Mathlib

/-!
# Open Schubert cell of OG(n, 2n) and Pfaffian-square minor identities

Source: https://arxiv.org/abs/2304.01381 (`main.tex`, Section 5, unnumbered
Example for type $D_n$, $n$ even, illustrating Theorem `\ref{thm:acyclic}`).

The example embeds the orthogonal Grassmannian $OG(n, 2n)$ into the classical
Grassmannian $\mathrm{Gr}(n, 2n)$ inside $V(\omega_1) = F^* \oplus F$ equipped
with the hyperbolic quadratic form $Q(\varphi, x) = \varphi(x)$. Its open cell
is parametrized by skew-symmetric matrices $B \in M_n(R)$ via the graph (column
span) of $\begin{bmatrix} B \\ I_n \end{bmatrix}$ (equivalently
$\begin{bmatrix} I_n & B \end{bmatrix}^\top$ after swapping summands), and the
squares of the Pfaffian Plucker coordinates appear as principal minors of $B$:
for example, $p_1^2 = \det B$, and every $2 \times 2$ principal minor equals
$B_{ij}^2$.

Conventions mapped to Mathlib:
- `R` is any commutative ring with `Invertible (2 : R)` (covering $\mathbb{C}$,
  $\mathbb{R}$, $\mathbb{Q}$, and fields of characteristic $\ne 2$).
- `F^* ⊕ F` is `(Fin n → R) × (Fin n → R)` with `hypQuad (φ, x) = ∑ i, φ i * x i`
  and its symmetric polarization `hypPolar`.
- `graphSub B` is the image of `x ↦ (B.mulVec x, x)`.
- `isComplInl W` expresses `IsCompl W (LinearMap.range (LinearMap.inl ...))`,
  the open Schubert cell condition of being complementary to $F^* \oplus 0$.
- `pfaffian4 B = B 0 1 * B 2 3 - B 0 2 * B 1 3 + B 0 3 * B 1 2`.
- `main` proves:
  1. `graphSub B` is totally isotropic for `hypQuad` iff `graphSub B` is totally
     isotropic for `hypPolar` iff `Bᵀ = -B`;
  2. every submodule `W` complementary to `F^* ⊕ 0` equals `graphSub B` for a
     unique matrix `B : Matrix (Fin n) (Fin n) R`, and is totally isotropic iff
     `Bᵀ = -B` (so the open cell of `OG(n, 2n)` is in bijection with
     skew-symmetric `n × n` matrices);
  3. for every skew-symmetric `n × n` matrix `B`, the diagonal entries vanish,
     every `2 × 2` principal minor equals `(B i j) ^ 2`, and in the case `n = 4`
     the full determinant equals `(pfaffian4 B) ^ 2` (and for `n = 2`,
     `B.det = (B 0 1) ^ 2`);
  4. the even-$D_n$ weight telescoping sum
     $\omega_1 + \sum_{k=1}^{n-3}(\omega_{k+1} - \omega_k) + (\omega_n + \omega_{n-1} - \omega_{n-2}) + (\omega_n - \omega_{n-1}) = 2\omega_n$
     in any additive commutative group.

Not stated: the general higher-$2j$ Pfaffian formula $\det(B_I) = \mathrm{Pf}(B_I)^2$
for all even $n > 4$, the spinor representation $V(\omega_n)$ embedding, or
Theorem `\ref{thm:acyclic}`.

Credit: @yhay81
-/

namespace OMA.S_arxiv_2304_01381

open Matrix BigOperators

/-- Hyperbolic quadratic form $Q(\varphi, x) = \varphi(x)$ on $R^n \oplus R^n$. -/
def hypQuad {R : Type} [CommRing R] {n : ℕ} (v : (Fin n → R) × (Fin n → R)) : R :=
  ∑ i : Fin n, v.1 i * v.2 i

/-- Symmetric polarization of `hypQuad`. -/
def hypPolar {R : Type} [CommRing R] {n : ℕ} (v w : (Fin n → R) × (Fin n → R)) : R :=
  ∑ i : Fin n, (v.1 i * w.2 i + w.1 i * v.2 i)

/-- The linear map `x ↦ (B.mulVec x, x)` parametrizing the open cell. -/
def graphMap {R : Type} [CommRing R] {n : ℕ} (B : Matrix (Fin n) (Fin n) R) :
    (Fin n → R) →ₗ[R] (Fin n → R) × (Fin n → R) :=
  B.mulVecLin.prod LinearMap.id

/-- The graph subspace `{(B x, x) | x ∈ R^n}` inside `R^n × R^n`. -/
def graphSub {R : Type} [CommRing R] {n : ℕ} (B : Matrix (Fin n) (Fin n) R) :
    Submodule R ((Fin n → R) × (Fin n → R)) :=
  LinearMap.range (graphMap B)

/-- The $4 \times 4$ Pfaffian $B_{01} B_{23} - B_{02} B_{13} + B_{03} B_{12}$. -/
def pfaffian4 {R : Type} [CommRing R] (B : Matrix (Fin 4) (Fin 4) R) : R :=
  B 0 1 * B 2 3 - B 0 2 * B 1 3 + B 0 3 * B 1 2

theorem main :
    ∀ (R : Type) [CommRing R] [Invertible (2 : R)],
      (∀ (n : ℕ) (B : Matrix (Fin n) (Fin n) R),
        ((∀ v ∈ graphSub B, hypQuad v = 0) ↔ Bᵀ = -B) ∧
        ((∀ v ∈ graphSub B, ∀ w ∈ graphSub B, hypPolar v w = 0) ↔ Bᵀ = -B)) ∧
      (∀ (n : ℕ) (W : Submodule R ((Fin n → R) × (Fin n → R))),
        IsCompl W (LinearMap.range (LinearMap.inl R (Fin n → R) (Fin n → R))) →
        ∃! B : Matrix (Fin n) (Fin n) R, W = graphSub B) ∧
      (∀ (n : ℕ) (B : Matrix (Fin n) (Fin n) R), Bᵀ = -B →
        (∀ i : Fin n, B i i = 0) ∧
        (∀ i j : Fin n, (B.submatrix ![i, j] ![i, j]).det = (B i j) ^ 2)) ∧
      (∀ B : Matrix (Fin 2) (Fin 2) R, Bᵀ = -B → B.det = (B 0 1) ^ 2) ∧
      (∀ B : Matrix (Fin 4) (Fin 4) R, Bᵀ = -B → B.det = (pfaffian4 B) ^ 2) ∧
      (∀ (A : Type) [AddCommGroup A] (n : ℕ) (_hn : 4 ≤ n) (ω : ℕ → A),
        ω 1 + (∑ k ∈ Finset.Ico 1 (n - 2), (ω (k + 1) - ω k)) +
          (ω n + ω (n - 1) - ω (n - 2)) + (ω n - ω (n - 1)) = 2 • ω n) := by sorry

end OMA.S_arxiv_2304_01381
