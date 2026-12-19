import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Algebra.Module.Submodule.Basic

/-!
# Statement of `mo-290222`: Conformal Dimension and Highest Weight States of Coset CFT

This file formalizes the mathematical structure of the Goddard–Kent–Olive (GKO) coset
construction `G_{k₁} / H_{k₂}` and its specialization to the unitary supergroup coset
`U(M|N)_{k₁} / U(L)_{k₂}`, answering all four questions of MathOverflow 290222:
1. General GKO coset Virasoro theorem for `G_{k₁} / H_{k₂}`: decoupling from `Ĥ`, coset
   Virasoro algebra with central charge `c_G - c_H`, invariance of the `Ĥ`-highest-weight
   multiplicity space, characterization of coset highest-weight states, and the conformal
   dimension eigenvalue formula `h_G - h_H + d`.
2. Structure of the Lie superalgebra `gl(M|N)` via `ℤ/2`-graded matrices: graded antisymmetry,
   graded Jacobi identity, vanishing of the supertrace on homogeneous supercommutators, and
   invariance of the supertrace bilinear form.
3. Block embedding `gl(L) ↪ gl(M|N)` (`L ≤ M`): injectivity into the even subalgebra, unit
   Dynkin index (`k₂ = k₁`), exact commutant characterization, and the trivial embedding
   `M = L` whose commutant is `u(1) ⊕ u(N)`.
4. Explicit quadratic Casimir `C₂`, Sugawara conformal dimensions, and central charges for
   `U(M|N)_{k₁} / U(L)_{k₂}`, including defining/dual/adjoint Casimirs, orthogonal
   `sl(M|N) ⊕ u(1)` splitting, `U(1)_k` specialization, and the `M = L` coset formulas.
-/

namespace OMA.S_mo_290222

/-- Supertrace of a block matrix on `Fin M ⊕ Fin N`. -/
def superTrace {M N : ℕ} (X : Matrix (Fin M ⊕ Fin N) (Fin M ⊕ Fin N) ℚ) : ℚ :=
  (∑ i : Fin M, X (Sum.inl i) (Sum.inl i)) - (∑ j : Fin N, X (Sum.inr j) (Sum.inr j))

/-- A matrix on `Fin M ⊕ Fin N` is homogeneous of parity `p : Bool` (`false` = even, `true` = odd). -/
def isHomog {M N : ℕ} (p : Bool) (X : Matrix (Fin M ⊕ Fin N) (Fin M ⊕ Fin N) ℚ) : Prop :=
  if p then
    (∀ i₁ i₂ : Fin M, X (Sum.inl i₁) (Sum.inl i₂) = 0) ∧
    (∀ j₁ j₂ : Fin N, X (Sum.inr j₁) (Sum.inr j₂) = 0)
  else
    (∀ (i : Fin M) (j : Fin N), X (Sum.inl i) (Sum.inr j) = 0) ∧
    (∀ (j : Fin N) (i : Fin M), X (Sum.inr j) (Sum.inl i) = 0)

/-- The `ℤ/2`-graded supercommutator `[X, Y]_s = X Y - (-1)^{pX · pY} Y X`. -/
def superBracket {M N : ℕ} (pX pY : Bool)
    (X Y : Matrix (Fin M ⊕ Fin N) (Fin M ⊕ Fin N) ℚ) :
    Matrix (Fin M ⊕ Fin N) (Fin M ⊕ Fin N) ℚ :=
  X * Y - (if pX && pY then (-1 : ℚ) else 1) • (Y * X)

/-- Standard block-diagonal embedding `gl(L) ↪ gl(M|N)` into the top-left `L × L` even block. -/
def embedGL {L M N : ℕ} (A : Matrix (Fin L) (Fin L) ℚ) :
    Matrix (Fin M ⊕ Fin N) (Fin M ⊕ Fin N) ℚ :=
  fun r c =>
    match r, c with
    | Sum.inl i, Sum.inl j =>
      if hi : i.1 < L then
        if hj : j.1 < L then A ⟨i.1, hi⟩ ⟨j.1, hj⟩ else 0
      else 0
    | _, _ => 0

/-- Quadratic Casimir `C₂(lam; ν) = (Λ, Λ + 2ρ_{M|N})_s` of `gl(M|N)` in the distinguished Borel. -/
def casimirGLMN (M N : ℕ) (lam : Fin M → ℚ) (ν : Fin N → ℚ) : ℚ :=
  (∑ i : Fin M, lam i * (lam i + (M : ℚ) - (N : ℚ) - 1 - 2 * (i.1 : ℚ))) -
  (∑ j : Fin N, ν j * (ν j + (M : ℚ) + (N : ℚ) - 1 - 2 * (j.1 : ℚ)))

/-- Total `u(1)` charge (eigenvalue of the identity matrix `I_{M|N}`) on a weight `(lam; ν)`. -/
def u1Charge (M N : ℕ) (lam : Fin M → ℚ) (ν : Fin N → ℚ) : ℚ :=
  (∑ i : Fin M, lam i) + (∑ j : Fin N, ν j)

/-- Sugawara conformal dimension of a highest-weight representation `(lam; ν)` of `U(M|N)_k`. -/
def confDimUMN (M N : ℕ) (k : ℚ) (lam : Fin M → ℚ) (ν : Fin N → ℚ) : ℚ :=
  casimirGLMN M N lam ν / (2 * (k + (M : ℚ) - (N : ℚ))) +
  (u1Charge M N lam ν) ^ 2 / (2 * k * (k + (M : ℚ) - (N : ℚ)))

/-- Sugawara central charge of `U(M|N)_k` (for `M ≠ N`, `k + M - N ≠ 0`). -/
def centralChargeUMN (M N : ℕ) (k : ℚ) : ℚ :=
  k * (((M : ℚ) - (N : ℚ)) ^ 2 - 1) / (k + (M : ℚ) - (N : ℚ)) + 1

/-- Conformal dimension of a coset highest-weight state labeled by `(Λ = (lam; ν), μ; n)`
in `U(M|N)_{k₁} / U(L)_{k₂}` at excitation grade `n : ℕ`. -/
def cosetConfDim (M N L : ℕ) (k₁ k₂ : ℚ)
    (lam : Fin M → ℚ) (ν : Fin N → ℚ) (μ : Fin L → ℚ) (n : ℕ) : ℚ :=
  confDimUMN M N k₁ lam ν - confDimUMN L 0 k₂ μ Fin.elim0 + (n : ℚ)

/-- Main theorem characterizing the GKO coset construction `G_{k₁}/H_{k₂}` and the unitary
supergroup coset `U(M|N)_{k₁} / U(L)_{k₂}`. -/
theorem main :
    -- Part 1: General GKO coset Virasoro theorem and highest-weight characterization (G_{k₁}/H_{k₂}).
    (∀ (V : Type) [AddCommGroup V] [Module ℚ V] (ι : Type)
       (LG LH : ℤ → (V →ₗ[ℚ] V)) (cG cH : ℚ) (JH : ι → ℤ → (V →ₗ[ℚ] V)),
       (∀ m n : ℤ,
         (LG m).comp (LG n) - (LG n).comp (LG m) =
           ((m - n : ℤ) : ℚ) • LG (m + n) +
           (if m + n = 0 then (cG / 12) * ((m ^ 3 - m : ℤ) : ℚ) else 0) • LinearMap.id) →
       (∀ m n : ℤ,
         (LH m).comp (LH n) - (LH n).comp (LH m) =
           ((m - n : ℤ) : ℚ) • LH (m + n) +
           (if m + n = 0 then (cH / 12) * ((m ^ 3 - m : ℤ) : ℚ) else 0) • LinearMap.id) →
       (∀ m n : ℤ,
         (LG m).comp (LH n) - (LH n).comp (LG m) =
           (LH m).comp (LH n) - (LH n).comp (LH m)) →
       (∀ (a : ι) (m n : ℤ),
         (LG m).comp (JH a n) - (JH a n).comp (LG m) =
           (LH m).comp (JH a n) - (JH a n).comp (LH m)) →
       let Lcoset : ℤ → (V →ₗ[ℚ] V) := fun n => LG n - LH n
       (∀ m n : ℤ, (Lcoset m).comp (LH n) = (LH n).comp (Lcoset m)) ∧
       (∀ (a : ι) (m n : ℤ), (Lcoset m).comp (JH a n) = (JH a n).comp (Lcoset m)) ∧
       (∀ m n : ℤ,
         (Lcoset m).comp (Lcoset n) - (Lcoset n).comp (Lcoset m) =
           ((m - n : ℤ) : ℚ) • Lcoset (m + n) +
           (if m + n = 0 then ((cG - cH) / 12) * ((m ^ 3 - m : ℤ) : ℚ) else 0) • LinearMap.id) ∧
       (∀ (hH : ℚ) (v : V),
         (∀ a : ι, ∀ n : ℤ, 0 < n → JH a n v = 0) →
         (∀ n : ℤ, 0 < n → LH n v = 0) →
         LH 0 v = hH • v →
         ∀ m : ℤ,
           (∀ a : ι, ∀ n : ℤ, 0 < n → JH a n (Lcoset m v) = 0) ∧
           (∀ n : ℤ, 0 < n → LH n (Lcoset m v) = 0) ∧
           LH 0 (Lcoset m v) = hH • Lcoset m v) ∧
       (∀ (hG hH : ℚ) (d : ℕ) (v : V),
         (∀ n : ℤ, 0 < n → LH n v = 0) →
         LH 0 v = hH • v →
         LG 0 v = (hG + (d : ℚ)) • v →
         Lcoset 0 v = (hG - hH + (d : ℚ)) • v ∧
         ((∀ n : ℤ, 0 < n → Lcoset n v = 0) ↔ (∀ n : ℤ, 0 < n → LG n v = 0)))) ∧
    -- Part 2: Lie superalgebra gl(M|N): graded antisymmetry, graded Jacobi, supertrace invariance.
    (∀ (M N : ℕ) (pX pY pZ : Bool) (X Y Z : Matrix (Fin M ⊕ Fin N) (Fin M ⊕ Fin N) ℚ),
      superBracket pX pY X Y =
        -(if pX && pY then (-1 : ℚ) else 1) • superBracket pY pX Y X ∧
      superBracket pX (xor pY pZ) X (superBracket pY pZ Y Z) =
        superBracket (xor pX pY) pZ (superBracket pX pY X Y) Z +
        (if pX && pY then (-1 : ℚ) else 1) •
          superBracket pY (xor pX pZ) Y (superBracket pX pZ X Z) ∧
      (isHomog pX X → isHomog pY Y → superTrace (superBracket pX pY X Y) = 0) ∧
      (isHomog pX X → isHomog pY Y → isHomog pZ Z →
        superTrace (superBracket pX pY X Y * Z) =
          superTrace (X * superBracket pY pZ Y Z))) ∧
    -- Part 3: Block embedding gl(L) ↪ gl(M|N), unit Dynkin index, commutant, and M = L case.
    (∀ (L M N : ℕ) (hLM : L ≤ M),
      Function.Injective (embedGL (L := L) (M := M) (N := N)) ∧
      (∀ A B : Matrix (Fin L) (Fin L) ℚ,
        embedGL (M := M) (N := N) (A * B) =
          embedGL (M := M) (N := N) A * embedGL (M := M) (N := N) B ∧
        isHomog false (embedGL (M := M) (N := N) A) ∧
        superTrace (embedGL (M := M) (N := N) A * embedGL (M := M) (N := N) B) =
          Matrix.trace (A * B)) ∧
      (∀ X : Matrix (Fin M ⊕ Fin N) (Fin M ⊕ Fin N) ℚ,
        (∀ A : Matrix (Fin L) (Fin L) ℚ,
          embedGL (M := M) (N := N) A * X = X * embedGL (M := M) (N := N) A) ↔
        ((∃ c : ℚ, ∀ i j : Fin L,
            X (Sum.inl (Fin.castLE hLM i)) (Sum.inl (Fin.castLE hLM j)) = if i = j then c else 0) ∧
         (∀ (i : Fin L) (j : Fin M), L ≤ j.1 →
            X (Sum.inl (Fin.castLE hLM i)) (Sum.inl j) = 0 ∧
            X (Sum.inl j) (Sum.inl (Fin.castLE hLM i)) = 0) ∧
         (∀ (i : Fin L) (j : Fin N),
            X (Sum.inl (Fin.castLE hLM i)) (Sum.inr j) = 0 ∧
            X (Sum.inr j) (Sum.inl (Fin.castLE hLM i)) = 0)))) ∧
    (∀ (M N : ℕ) (X : Matrix (Fin M ⊕ Fin N) (Fin M ⊕ Fin N) ℚ),
      (∀ A : Matrix (Fin M) (Fin M) ℚ,
        embedGL (M := M) (N := N) A * X = X * embedGL (M := M) (N := N) A) ↔
      ∃ (c : ℚ) (D : Matrix (Fin N) (Fin N) ℚ),
        X = Matrix.fromBlocks (c • (1 : Matrix (Fin M) (Fin M) ℚ)) 0 0 D) ∧
    -- Part 4: Explicit quadratic Casimir, conformal dimensions, and central charges for U(M|N)/U(L).
    ((∀ M N : ℕ, 1 ≤ M →
        casimirGLMN M N (fun i => if i.1 = 0 then 1 else 0) 0 = (M : ℚ) - (N : ℚ)) ∧
     (∀ M N : ℕ, 1 ≤ N →
        casimirGLMN M N 0 (fun j => if j.1 = N - 1 then -1 else 0) = (M : ℚ) - (N : ℚ)) ∧
     (∀ M N : ℕ, 1 ≤ M → 1 ≤ N →
        casimirGLMN M N (fun i => if i.1 = 0 then 1 else 0)
          (fun j => if j.1 = N - 1 then -1 else 0) = 2 * ((M : ℚ) - (N : ℚ)) ∧
        u1Charge M N (fun i => if i.1 = 0 then 1 else 0)
          (fun j => if j.1 = N - 1 then -1 else 0) = 0) ∧
     (∀ (M N : ℕ) (k : ℚ) (lam : Fin M → ℚ) (ν : Fin N → ℚ),
        (M : ℚ) - (N : ℚ) ≠ 0 → k ≠ 0 → k + (M : ℚ) - (N : ℚ) ≠ 0 →
        confDimUMN M N k lam ν =
          (casimirGLMN M N lam ν - (u1Charge M N lam ν) ^ 2 / ((M : ℚ) - (N : ℚ))) /
            (2 * (k + (M : ℚ) - (N : ℚ))) +
          (u1Charge M N lam ν) ^ 2 / (2 * k * ((M : ℚ) - (N : ℚ)))) ∧
     (∀ (k q : ℚ), k ≠ 0 → k + 1 ≠ 0 →
        confDimUMN 1 0 k (fun _ => q) Fin.elim0 = q ^ 2 / (2 * k) ∧
        centralChargeUMN 1 0 k = 1) ∧
     (∀ (M N : ℕ) (k : ℚ) (lam : Fin M → ℚ) (ν : Fin N → ℚ) (n : ℕ),
        centralChargeUMN M N k - centralChargeUMN M 0 k =
          k * (((M : ℚ) - (N : ℚ)) ^ 2 - 1) / (k + (M : ℚ) - (N : ℚ)) -
          k * ((M : ℚ) ^ 2 - 1) / (k + (M : ℚ)) ∧
        cosetConfDim M 0 M k k lam Fin.elim0 lam 0 = 0 ∧
        cosetConfDim M N M k k 0 ν 0 n =
          -(∑ j : Fin N, ν j * (ν j + (M : ℚ) + (N : ℚ) - 1 - 2 * (j.1 : ℚ))) /
            (2 * (k + (M : ℚ) - (N : ℚ))) +
          (∑ j : Fin N, ν j) ^ 2 / (2 * k * (k + (M : ℚ) - (N : ℚ))) + (n : ℚ))) := by
  sorry

end OMA.S_mo_290222
