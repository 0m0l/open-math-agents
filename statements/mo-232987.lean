import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-!
# Statement of `mo-232987`: Funk–Hecke Theorem on the Complex Sphere

Reference: https://mathoverflow.net/questions/232987

For the unit sphere `S^{2n-1} ⊂ ℂ^n` (`n ≥ 1`), the space of polynomial functions on `S^{2n-1}`
decomposes orthogonally under the unitary group `U(n)` as `⨁_{j, k ≥ 0} H_{j, k}(ℂ^n)`, where
`H_{j, k}(ℂ^n)` consists of complex harmonic polynomials (`∑_{i} ∂_{z_i} ∂_{\bar{z}_i} p = 0`)
homogeneous of bidegree `(j, k)` in `(z, \bar{z})`. In Proposition 5.2 of Frank–Lieb (2012),
integral operators `(T_K Y)(z) = ∫_{S^{2n-1}} K(⟨z, w⟩, \overline{⟨z, w⟩}) Y(w) dσ(w)` with
rotation-invariant kernel `K` are diagonalized by `⨁_{j, k} H_{j, k}` via the complex
Funk–Hecke theorem and Schur's lemma.

Our main theorem formalizes:
1. Exact normalized `U(n)`-invariant spherical integral `sphereInt` on `S^{2n-1}` (all `n ≥ 1`):
   normalization, spherical relation `|z|^2 = 1`, Hermitian inner product positivity, and
   `U(n)` left action preserving bidegree, `|z|^2`, and complex harmonicity.
2. Mutual orthogonality of `H_{j, k}(ℂ^n)` for `(j, k) ≠ (j', k')` and the exact complex
   harmonic decomposition `P = H + |z|^2 Q` (and `P = ∑_r |z|^{2r} H_r`) for all `n ≥ 1`.
3. The Complex Funk–Hecke Theorem for all `n ≥ 1`, `j, k, a, b ≥ 0`, and `Y ∈ H_{j, k}(ℂ^n)`:
   both the exact polynomial identity `T_{ζ^a \bar{ζ}^b}(Y) = λ_{j,k}^{(n)}(a, b) |z|^{2(a-j)} Y`
   and the general kernel eigenvalue identity `(T_K Y)(z) = λ_{j,k}^{(n)}(K) Y(z)` on `S^{2n-1}`.
4. Diagonalization of `T_K` with respect to `⨁_{j, k} H_{j, k}` (Frank–Lieb Prop. 5.2) and
   `U(n)`-invariance of `sphereInt` / `U(n)`-equivariance of `T_K`.
5. Disk polynomials `R_{j,k}^{(n-2)}` and zonal reproducing kernels `Z_{j,k}` on `S^{2n-1}`
   (`n ≥ 2`): harmonicity, dimension formula, reproducing kernel projection
   `λ_{j',k'}^{(n)}(Z_{j,k}) = δ_{(j',k'), (j,k)}`, and the exact disk-polynomial integral
   representation of Funk–Hecke eigenvalues.
6. Abstract complex Schur's lemma (scalar action on irreducible finite-dimensional complex
   representations and intertwiner dichotomy) plus explicit `U(1)` center character separation
   on `H_{j, k}(ℂ^n)`.
7. Concrete complex spheres `S^1 ⊂ ℂ^1` (Fourier diagonalization, vanishing of `H_{j,k}` for
   `j, k ≥ 1`) and `S^3 ⊂ ℂ^2` (`dim H_{j,k} = j + k + 1`, explicit harmonics `Y_{1,1}, Y_{2,2}`,
   Frank–Lieb truncated kernel eigenvalues and eigenvalue monotonicity).
-/

namespace OMA.S_mo_232987

/-- The holomorphic coordinate variable `z_i` in `ℂ[z_1, …, z_n, \bar{z}_1, …, \bar{z}_n]`. -/
noncomputable def zVar {n : ℕ} (i : Fin n) : MvPolynomial (Fin n ⊕ Fin n) ℂ :=
  MvPolynomial.X (Sum.inl i)

/-- The antiholomorphic coordinate variable `\bar{z}_i`. -/
noncomputable def zbarVar {n : ℕ} (i : Fin n) : MvPolynomial (Fin n ⊕ Fin n) ℂ :=
  MvPolynomial.X (Sum.inr i)

/-- The squared Euclidean norm polynomial `|z|^2 = ∑_i z_i \bar{z}_i`. -/
noncomputable def normSqPoly (n : ℕ) : MvPolynomial (Fin n ⊕ Fin n) ℂ :=
  ∑ i : Fin n, zVar i * zbarVar i

/-- Complex conjugation on `ℂ[z, \bar{z}]`: conjugates coefficients and swaps `z_i ↔ \bar{z}_i`. -/
noncomputable def polyConj {n : ℕ} (P : MvPolynomial (Fin n ⊕ Fin n) ℂ) :
    MvPolynomial (Fin n ⊕ Fin n) ℂ :=
  MvPolynomial.rename Sum.swap (MvPolynomial.map (starRingEnd ℂ) P)

/-- Pointwise evaluation of `P(z, \bar{z})` at `z : Fin n → ℂ`. -/
noncomputable def evalAt {n : ℕ} (z : Fin n → ℂ)
    (P : MvPolynomial (Fin n ⊕ Fin n) ℂ) : ℂ :=
  MvPolynomial.eval (Sum.elim z (fun i => starRingEnd ℂ (z i))) P

/-- `IsBidegree j k P` means `P` is homogeneous of degree `j` in `z` and `k` in `\bar{z}`. -/
def IsBidegree {n : ℕ} (j k : ℕ) (P : MvPolynomial (Fin n ⊕ Fin n) ℂ) : Prop :=
  ∀ m ∈ P.support,
    (∑ i : Fin n, m (Sum.inl i)) = j ∧ (∑ i : Fin n, m (Sum.inr i)) = k

/-- The complex Laplacian `Δ_ℂ = ∑_i ∂_{z_i} ∂_{\bar{z}_i}` on `ℂ[z, \bar{z}]`. -/
noncomputable def complexLaplacian {n : ℕ} (P : MvPolynomial (Fin n ⊕ Fin n) ℂ) :
    MvPolynomial (Fin n ⊕ Fin n) ℂ :=
  ∑ i : Fin n, MvPolynomial.pderiv (Sum.inl i) (MvPolynomial.pderiv (Sum.inr i) P)

/-- Bigraded complex spherical harmonics `H_{j, k}(ℂ^n)`: bidegree `(j, k)` and `Δ_ℂ P = 0`. -/
def IsComplexHarmonic {n : ℕ} (j k : ℕ) (P : MvPolynomial (Fin n ⊕ Fin n) ℂ) : Prop :=
  IsBidegree j k P ∧ complexLaplacian P = 0

/-- Exact normalized `U(n)`-invariant spherical integral `∫_{S^{2n-1}} P(z, \bar{z}) dσ(z)`. -/
noncomputable def sphereInt {n : ℕ} (P : MvPolynomial (Fin n ⊕ Fin n) ℂ) : ℂ :=
  ∑ m ∈ P.support,
    P.coeff m *
      if ∀ i : Fin n, m (Sum.inl i) = m (Sum.inr i) then
        (((n - 1).factorial : ℂ) * ∏ i : Fin n, ((m (Sum.inl i)).factorial : ℂ)) /
          (((n - 1 + ∑ i : Fin n, m (Sum.inl i)).factorial : ℂ))
      else 0

/-- The `L^2(S^{2n-1})` Hermitian inner product `⟨P, Q⟩ = ∫_{S^{2n-1}} P \bar{Q} dσ`. -/
noncomputable def sphereInner {n : ℕ} (P Q : MvPolynomial (Fin n ⊕ Fin n) ℂ) : ℂ :=
  sphereInt (P * polyConj Q)

/-- Conjugate transpose of an `n × n` complex matrix. -/
def matConjTrans {n : ℕ} (U : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => starRingEnd ℂ (U j i)

/-- `IsUnitary U` states that `U ∈ U(n)`, i.e. `U^* U = I` and `U U^* = I`. -/
def IsUnitary {n : ℕ} (U : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  matConjTrans U * U = 1 ∧ U * matConjTrans U = 1

/-- Left action of `U ∈ U(n)` on `ℂ[z, \bar{z}]` via `(U · P)(z) = P(U^* z)`. -/
noncomputable def unitaryAct {n : ℕ} (U : Matrix (Fin n) (Fin n) ℂ)
    (P : MvPolynomial (Fin n ⊕ Fin n) ℂ) : MvPolynomial (Fin n ⊕ Fin n) ℂ :=
  MvPolynomial.aeval
    (Sum.elim
      (fun i : Fin n => ∑ l : Fin n, starRingEnd ℂ (U l i) • zVar l)
      (fun i : Fin n => ∑ l : Fin n, U l i • zbarVar l)) P

/-- Coefficient-wise spherical integral in the outer `(w, \bar{w})` variables, returning a
polynomial in the inner `(z, \bar{z})` variables. -/
noncomputable def sphereIntPoly {n : ℕ}
    (F : MvPolynomial (Fin n ⊕ Fin n) (MvPolynomial (Fin n ⊕ Fin n) ℂ)) :
    MvPolynomial (Fin n ⊕ Fin n) ℂ :=
  ∑ m ∈ F.support,
    (if ∀ i : Fin n, m (Sum.inl i) = m (Sum.inr i) then
      (((n - 1).factorial : ℂ) * ∏ i : Fin n, ((m (Sum.inl i)).factorial : ℂ)) /
        (((n - 1 + ∑ i : Fin n, m (Sum.inl i)).factorial : ℂ))
    else 0) • F.coeff m

/-- Monomial Funk–Hecke integral operator
`(T_{ζ^a \bar{ζ}^b} Y)(z) = ∫_{S^{2n-1}} ⟨z, w⟩^a \overline{⟨z, w⟩}^b Y(w) dσ(w)`. -/
noncomputable def funkHeckeMonom {n : ℕ} (a b : ℕ)
    (Y : MvPolynomial (Fin n ⊕ Fin n) ℂ) : MvPolynomial (Fin n ⊕ Fin n) ℂ :=
  let kernel : MvPolynomial (Fin n ⊕ Fin n) (MvPolynomial (Fin n ⊕ Fin n) ℂ) :=
    (∑ i : Fin n, MvPolynomial.C (zVar i) * MvPolynomial.X (Sum.inr i)) ^ a *
    (∑ i : Fin n, MvPolynomial.C (zbarVar i) * MvPolynomial.X (Sum.inl i)) ^ b
  sphereIntPoly (kernel * MvPolynomial.map MvPolynomial.C Y)

/-- General polynomial-kernel Funk–Hecke operator `T_K` for `K(ζ, \bar{ζ}) ∈ ℂ[ζ, \bar{ζ}]`. -/
noncomputable def funkHeckeOp {n : ℕ} (K : MvPolynomial (Fin 2) ℂ)
    (Y : MvPolynomial (Fin n ⊕ Fin n) ℂ) : MvPolynomial (Fin n ⊕ Fin n) ℂ :=
  ∑ m ∈ K.support, K.coeff m • funkHeckeMonom (m 0) (m 1) Y

/-- Exact Funk–Hecke eigenvalue `λ_{j, k}^{(n)}(ζ^a \bar{ζ}^b)` on `H_{j, k}(ℂ^n)`. -/
noncomputable def funkHeckeMonomEig (n j k a b : ℕ) : ℂ :=
  if a + k = b + j ∧ j ≤ a then
    (((n - 1).factorial * a.factorial * b.factorial : ℕ) : ℂ) /
      (((a - j).factorial * (n - 1 + a + k).factorial : ℕ) : ℂ)
  else 0

/-- Exact Funk–Hecke eigenvalue `λ_{j, k}^{(n)}(K)` for a general polynomial kernel `K`. -/
noncomputable def funkHeckeEig (n j k : ℕ) (K : MvPolynomial (Fin 2) ℂ) : ℂ :=
  ∑ m ∈ K.support, K.coeff m * funkHeckeMonomEig n j k (m 0) (m 1)

/-- Dimension of the bigraded complex spherical harmonic space `H_{j, k}(ℂ^n)`. -/
def complexHarmonicDim (n j k : ℕ) : ℕ :=
  Nat.choose (j + n - 1) (n - 1) * Nat.choose (k + n - 1) (n - 1) -
  (if j = 0 ∨ k = 0 then 0 else
    Nat.choose (j + n - 2) (n - 1) * Nat.choose (k + n - 2) (n - 1))

/-- The disk polynomial `R_{j, k}^{(n - 2)}(ζ, \bar{ζ})` in `ℂ[ζ, \bar{ζ}]` (`n ≥ 2`). -/
noncomputable def diskPoly (n j k : ℕ) : MvPolynomial (Fin 2) ℂ :=
  ∑ r ∈ Finset.range (min j k + 1),
    (((-1 : ℤ) ^ r : ℂ) * ((Nat.choose j r * Nat.choose k r : ℕ) : ℂ) /
      ((Nat.choose (j + k + n - 2) r : ℕ) : ℂ)) •
    (MvPolynomial.X 0 ^ (j - r) * MvPolynomial.X 1 ^ (k - r))

/-- Homogenized zonal harmonic `Z_{j, k}(z, e_0) ∈ H_{j, k}(ℂ^n)` at the pole `e_0` (`n ≥ 1`). -/
noncomputable def zonalHarmonic (n j k : ℕ) (hn : 1 ≤ n) :
    MvPolynomial (Fin n ⊕ Fin n) ℂ :=
  let e0 : Fin n := ⟨0, hn⟩
  ∑ r ∈ Finset.range (min j k + 1),
    (((-1 : ℤ) ^ r : ℂ) * ((Nat.choose j r * Nat.choose k r : ℕ) : ℂ) /
      ((Nat.choose (j + k + n - 2) r : ℕ) : ℂ)) •
    (zVar e0 ^ (j - r) * zbarVar e0 ^ (k - r) * normSqPoly n ^ r)

theorem main :
    (∀ (n : ℕ), 1 ≤ n →
      sphereInt (n := n) 1 = 1 ∧
      (∀ P : MvPolynomial (Fin n ⊕ Fin n) ℂ, sphereInt (normSqPoly n * P) = sphereInt P) ∧
      (∀ P Q : MvPolynomial (Fin n ⊕ Fin n) ℂ,
        sphereInner P Q = starRingEnd ℂ (sphereInner Q P)) ∧
      (∀ P : MvPolynomial (Fin n ⊕ Fin n) ℂ, unitaryAct (1 : Matrix (Fin n) (Fin n) ℂ) P = P) ∧
      (∀ (U V : Matrix (Fin n) (Fin n) ℂ) (P : MvPolynomial (Fin n ⊕ Fin n) ℂ),
        unitaryAct (U * V) P = unitaryAct U (unitaryAct V P)) ∧
      (∀ (U : Matrix (Fin n) (Fin n) ℂ), IsUnitary U →
        unitaryAct U (normSqPoly n) = normSqPoly n ∧
        (∀ j k P, IsBidegree j k P → IsBidegree j k (unitaryAct U P)) ∧
        (∀ P, complexLaplacian (unitaryAct U P) = unitaryAct U (complexLaplacian P)))) ∧
    (∀ (n : ℕ), 1 ≤ n →
      (∀ P : MvPolynomial (Fin n ⊕ Fin n) ℂ,
        0 ≤ (sphereInner P P).re ∧ (sphereInner P P).im = 0) ∧
      (∀ j k j' k' (Y Y' : MvPolynomial (Fin n ⊕ Fin n) ℂ),
        IsComplexHarmonic j k Y → IsComplexHarmonic j' k' Y' →
        (j ≠ j' ∨ k ≠ k') → sphereInner Y Y' = 0) ∧
      (∀ j k (P : MvPolynomial (Fin n ⊕ Fin n) ℂ), IsBidegree j k P →
        (∃ H Q : MvPolynomial (Fin n ⊕ Fin n) ℂ,
          IsComplexHarmonic j k H ∧
          (j = 0 ∨ k = 0 → Q = 0) ∧
          (1 ≤ j → 1 ≤ k → IsBidegree (j - 1) (k - 1) Q) ∧
          P = H + normSqPoly n * Q) ∧
        (∀ H₁ H₂ Q₁ Q₂ : MvPolynomial (Fin n ⊕ Fin n) ℂ,
          IsComplexHarmonic j k H₁ → IsComplexHarmonic j k H₂ →
          (j = 0 ∨ k = 0 → Q₁ = 0 ∧ Q₂ = 0) →
          (1 ≤ j → 1 ≤ k → IsBidegree (j - 1) (k - 1) Q₁ ∧ IsBidegree (j - 1) (k - 1) Q₂) →
          H₁ + normSqPoly n * Q₁ = H₂ + normSqPoly n * Q₂ →
          H₁ = H₂ ∧ Q₁ = Q₂))) ∧
    (∀ (n : ℕ), 1 ≤ n →
      (∀ j k a b (Y : MvPolynomial (Fin n ⊕ Fin n) ℂ),
        IsComplexHarmonic j k Y →
        funkHeckeMonom a b Y =
          if a + k = b + j ∧ j ≤ a then
            funkHeckeMonomEig n j k a b • (normSqPoly n ^ (a - j) * Y)
          else 0) ∧
      (∀ j k (K : MvPolynomial (Fin 2) ℂ) (Y : MvPolynomial (Fin n ⊕ Fin n) ℂ)
          (z : Fin n → ℂ),
        IsComplexHarmonic j k Y →
        (∑ i : Fin n, z i * starRingEnd ℂ (z i)) = 1 →
        evalAt z (funkHeckeOp K Y) = funkHeckeEig n j k K * evalAt z Y)) ∧
    (∀ (n : ℕ), 1 ≤ n →
      (∀ (U : Matrix (Fin n) (Fin n) ℂ), IsUnitary U →
        (∀ P : MvPolynomial (Fin n ⊕ Fin n) ℂ, sphereInt (unitaryAct U P) = sphereInt P) ∧
        (∀ (K : MvPolynomial (Fin 2) ℂ) (Y : MvPolynomial (Fin n ⊕ Fin n) ℂ),
          funkHeckeOp K (unitaryAct U Y) = unitaryAct U (funkHeckeOp K Y))) ∧
      (∀ j₁ k₁ j₂ k₂ (K : MvPolynomial (Fin 2) ℂ)
          (Y₁ Y₂ : MvPolynomial (Fin n ⊕ Fin n) ℂ),
        IsComplexHarmonic j₁ k₁ Y₁ → IsComplexHarmonic j₂ k₂ Y₂ →
        sphereInner (funkHeckeOp K Y₁) Y₂ =
          if j₁ = j₂ ∧ k₁ = k₂ then
            funkHeckeEig n j₁ k₁ K * sphereInner Y₁ Y₂
          else 0)) ∧
    (∀ (n : ℕ) (hn2 : 2 ≤ n) (j k : ℕ),
      let hn1 : 1 ≤ n := by omega;
      let e0 : Fin n → ℂ := fun i => if i.val = 0 then 1 else 0;
      let val0 : ℂ := evalAt e0 (zonalHarmonic n j k hn1);
      IsComplexHarmonic j k (zonalHarmonic n j k hn1) ∧
      complexHarmonicDim n j k * (n - 1) =
        (j + k + n - 1) * Nat.choose (j + n - 2) (n - 2) * Nat.choose (k + n - 2) (n - 2) ∧
      val0 = (complexHarmonicDim n j k : ℂ) * funkHeckeMonomEig n j k j k ∧
      val0 ≠ 0 ∧
      (∀ j' k' : ℕ,
        funkHeckeEig n j' k' (((complexHarmonicDim n j k : ℂ) / val0) • diskPoly n j k) =
          if j' = j ∧ k' = k then 1 else 0) ∧
      (∀ a b : ℕ,
        funkHeckeMonomEig n j k a b =
          sphereInt (zVar ⟨0, hn1⟩ ^ a * zbarVar ⟨0, hn1⟩ ^ b *
            polyConj (zonalHarmonic n j k hn1)) / val0)) ∧
    ((∀ {G V : Type} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V] [Nontrivial V]
        (ρ : G → V →ₗ[ℂ] V) (T : V →ₗ[ℂ] V),
        (∀ W : Submodule ℂ V, (∀ g : G, ∀ v ∈ W, ρ g v ∈ W) → W = ⊥ ∨ W = ⊤) →
        (∀ g : G, T.comp (ρ g) = (ρ g).comp T) →
        ∃! c : ℂ, T = c • LinearMap.id) ∧
      (∀ {G V₁ V₂ : Type} [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂]
        (ρ₁ : G → V₁ →ₗ[ℂ] V₁) (ρ₂ : G → V₂ →ₗ[ℂ] V₂) (T : V₁ →ₗ[ℂ] V₂),
        (∀ W : Submodule ℂ V₁, (∀ g : G, ∀ v ∈ W, ρ₁ g v ∈ W) → W = ⊥ ∨ W = ⊤) →
        (∀ W : Submodule ℂ V₂, (∀ g : G, ∀ v ∈ W, ρ₂ g v ∈ W) → W = ⊥ ∨ W = ⊤) →
        (∀ g : G, T.comp (ρ₁ g) = (ρ₂ g).comp T) →
        T = 0 ∨ Function.Bijective T) ∧
      (∀ (n : ℕ) (θ : ℂ) (j k : ℕ) (Y : MvPolynomial (Fin n ⊕ Fin n) ℂ),
        IsBidegree j k Y →
        unitaryAct (θ • (1 : Matrix (Fin n) (Fin n) ℂ)) Y =
          ((starRingEnd ℂ θ) ^ j * θ ^ k) • Y)) ∧
    ((∀ j k (Y : MvPolynomial (Fin 1 ⊕ Fin 1) ℂ),
        1 ≤ j → 1 ≤ k → IsComplexHarmonic j k Y → Y = 0) ∧
      (∀ j a b : ℕ,
        funkHeckeMonomEig 1 j 0 a b = if a = b + j then 1 else 0) ∧
      (∀ j k : ℕ, complexHarmonicDim 2 j k = j + k + 1) ∧
      (let Y11 : MvPolynomial (Fin 2 ⊕ Fin 2) ℂ :=
        zVar ⟨0, by omega⟩ * zbarVar ⟨0, by omega⟩ -
        zVar ⟨1, by omega⟩ * zbarVar ⟨1, by omega⟩;
       let Y22 : MvPolynomial (Fin 2 ⊕ Fin 2) ℂ :=
        zVar ⟨0, by omega⟩ ^ 2 * zbarVar ⟨0, by omega⟩ ^ 2 -
        (4 : ℂ) • (zVar ⟨0, by omega⟩ * zVar ⟨1, by omega⟩ *
          zbarVar ⟨0, by omega⟩ * zbarVar ⟨1, by omega⟩) +
        zVar ⟨1, by omega⟩ ^ 2 * zbarVar ⟨1, by omega⟩ ^ 2;
       IsComplexHarmonic 1 1 Y11 ∧ Y11 ≠ 0 ∧
       IsComplexHarmonic 2 2 Y22 ∧ Y22 ≠ 0) ∧
      (∀ (N j : ℕ),
        let KN : MvPolynomial (Fin 2) ℂ :=
          ∑ a ∈ Finset.range (N + 1), MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ a;
        funkHeckeEig 2 j j KN =
          ∑ a ∈ Finset.Icc j N,
            (((a.factorial * a.factorial : ℕ) : ℂ) /
              (((a - j).factorial * (a + j + 1).factorial : ℕ) : ℂ))) ∧
      (∀ (j a : ℕ),
        0 ≤ (funkHeckeMonomEig 2 j j a a).re ∧
        (funkHeckeMonomEig 2 (j + 1) (j + 1) a a).re ≤ (funkHeckeMonomEig 2 j j a a).re)) := by
  sorry

end OMA.S_mo_232987
