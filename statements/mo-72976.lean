import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Statement of `mo-72976`: Explicit Change of Basis for the Schur–Weyl Basis

Reference: https://mathoverflow.net/questions/72976

Schur–Weyl duality decomposes `(ℝ^k)^{⊗ n}` simultaneously under the diagonal tensor-power
action of `GL_k(ℝ)` (extended to `M_k(ℝ)`) and the factor-permutation action of `S_n`.
Young's seminormal / orthogonal basis `v_S ⊗ v_T` (indexed by pairs of semistandard and
standard Young tableaux of the same shape `λ ⊢ n` with at most `k` rows) is characterized
by the commuting Jucys–Murphy algebra and realized recursively via Clebsch–Gordan transforms.

Our main theorem formalizes:
1. Schur–Weyl commutation and representation properties of `permAction` and `diagAction`.
2. Commutativity and symmetry of the Jucys–Murphy elements `X_m` (characterizing `v_T`).
3. Explicit orthogonal Schur–Weyl change-of-basis matrix for `n = 2` and all `k ≥ 1`,
   simultaneously diagonalizing `S_2` and block-diagonalizing `GL_k` into `Sym^2 ⊕ Λ^2`.
4. Explicit `8 × 8` real orthogonal Schur–Weyl change-of-basis matrix `schurWeylMatrix32`
   for `n = 3, k = 2`: orthogonality, exact Young orthogonal form for `S_3`, and
   simultaneous diagonalization of the Jucys–Murphy elements `X_1, X_2`.
5. Exact `GL_2(ℝ)` block-diagonalization of `schurWeylMatrix32` into `V_{(3)}` and two
   identical copies of `V_{(2,1)} ≅ det ⊗ ℝ^2`.
6. Explicit Young isotypic projectors `E_{(3)}, E_{(2,1)}, E_{(1,1,1)}` for `n = 3` and
   all `k ≥ 1` with exact Weyl × hook-length dimension traces.
7. General `n, k` complete symmetrizer `E_{(n)}` and antisymmetrizer `E_{(1^n)}` projectors,
   their `GL_k`-commutation, and exact binomial dimension traces `C(k+n-1, n)` and `C(k, n)`.
8. General `k = 2` Schur–Weyl dimension identity and explicit recursive Clebsch–Gordan
   orthogonal change of basis `V_{(d+1)} ⊗ V_{(1)} ≅ V_{(d+2)} ⊕ V_{(d)}` intertwining `sl_2`.
-/

namespace OMA.S_mo_72976

open scoped Matrix

/-- The permutation action of `σ ∈ S_n` on the canonical basis `Fin n → Fin k` of
`(ℝ^k)^{⊗ n}`, defined so that `permAction k n (σ * τ) = permAction k n σ * permAction k n τ`. -/
def permAction (k n : ℕ) (σ : Equiv.Perm (Fin n)) :
    Matrix (Fin n → Fin k) (Fin n → Fin k) ℝ :=
  Matrix.of fun I J => if J = fun m => I (σ m) then 1 else 0

/-- The diagonal tensor-power action `g^{⊗ n}` of `g ∈ M_k(ℝ)` on `(ℝ^k)^{⊗ n}`. -/
def diagAction (k n : ℕ) (g : Matrix (Fin k) (Fin k) ℝ) :
    Matrix (Fin n → Fin k) (Fin n → Fin k) ℝ :=
  Matrix.of fun I J => ∏ m : Fin n, g (I m) (J m)

/-- The `m`-th Jucys–Murphy element `X_m = ∑_{j < m} (j m)` acting on `(ℝ^k)^{⊗ n}`. -/
def jucysMurphy (k n : ℕ) (m : Fin n) :
    Matrix (Fin n → Fin k) (Fin n → Fin k) ℝ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin n => j < m), permAction k n (Equiv.swap j m)

/-- The explicit `8 × 8` real orthogonal Schur–Weyl change-of-basis matrix for `(ℝ^2)^{⊗ 3}`,
mapping canonical basis words `I : Fin 3 → Fin 2` to the Young orthogonal basis:
columns `0..3` span `V_{(3)} ⊗ S^{(3)}`, columns `4, 6` span `V_{(2,1)} ⊗ v_{T_1}`,
and columns `5, 7` span `V_{(2,1)} ⊗ v_{T_2}`. -/
noncomputable def schurWeylMatrix32 : Matrix (Fin 3 → Fin 2) (Fin 8) ℝ :=
  Matrix.of fun I c =>
    let a := (I ⟨0, by omega⟩).val
    let b := (I ⟨1, by omega⟩).val
    let d := (I ⟨2, by omega⟩).val
    match c.val with
    | 0 => if a = 0 ∧ b = 0 ∧ d = 0 then 1 else 0
    | 1 => if a + b + d = 1 then 1 / Real.sqrt 3 else 0
    | 2 => if a + b + d = 2 then 1 / Real.sqrt 3 else 0
    | 3 => if a = 1 ∧ b = 1 ∧ d = 1 then 1 else 0
    | 4 =>
      if a = 0 ∧ b = 0 ∧ d = 1 then -2 / Real.sqrt 6
      else if (a = 0 ∧ b = 1 ∧ d = 0) ∨ (a = 1 ∧ b = 0 ∧ d = 0) then 1 / Real.sqrt 6
      else 0
    | 5 =>
      if a = 1 ∧ b = 0 ∧ d = 0 then 1 / Real.sqrt 2
      else if a = 0 ∧ b = 1 ∧ d = 0 then -1 / Real.sqrt 2
      else 0
    | 6 =>
      if a = 1 ∧ b = 1 ∧ d = 0 then 2 / Real.sqrt 6
      else if (a = 1 ∧ b = 0 ∧ d = 1) ∨ (a = 0 ∧ b = 1 ∧ d = 1) then -1 / Real.sqrt 6
      else 0
    | 7 =>
      if a = 1 ∧ b = 0 ∧ d = 1 then 1 / Real.sqrt 2
      else if a = 0 ∧ b = 1 ∧ d = 1 then -1 / Real.sqrt 2
      else 0
    | _ => 0

/-- The complete symmetrizer projector `E_{(n)} = (1 / n!) ∑_{σ ∈ S_n} P(σ)` on `(ℝ^k)^{⊗ n}`. -/
noncomputable def symProjector (k n : ℕ) :
    Matrix (Fin n → Fin k) (Fin n → Fin k) ℝ :=
  ((Nat.factorial n : ℝ)⁻¹) • ∑ σ : Equiv.Perm (Fin n), permAction k n σ

/-- The complete antisymmetrizer projector `E_{(1^n)} = (1 / n!) ∑_{σ ∈ S_n} sgn(σ) P(σ)`
on `(ℝ^k)^{⊗ n}`. -/
noncomputable def altProjector (k n : ℕ) :
    Matrix (Fin n → Fin k) (Fin n → Fin k) ℝ :=
  ((Nat.factorial n : ℝ)⁻¹) •
    ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : ℝ) • permAction k n σ

/-- The Young isotypic projector `E_{(2,1)} = I - E_{(3)} - E_{(1,1,1)}` on `(ℝ^k)^{⊗ 3}`. -/
noncomputable def proj21 (k : ℕ) :
    Matrix (Fin 3 → Fin k) (Fin 3 → Fin k) ℝ :=
  1 - symProjector k 3 - altProjector k 3

/-- The Cartan generator `H` of `sl_2` on the `(d + 1)`-dimensional irreducible representation
`V_{(d)} ≅ Sym^d(ℝ^2)` in the orthonormal weight basis. -/
def sl2H (d : ℕ) : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
  Matrix.of fun i j => if i = j then (d : ℝ) - 2 * (i.val : ℝ) else 0

/-- The raising operator `E` of `sl_2` on `V_{(d)}` in the orthonormal weight basis. -/
noncomputable def sl2E (d : ℕ) : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
  Matrix.of fun i j =>
    if i.val + 1 = j.val then Real.sqrt ((j.val : ℝ) * ((d + 1 - j.val : ℕ) : ℝ)) else 0

/-- The lowering operator `F = Eᵀ` of `sl_2` on `V_{(d)}` in the orthonormal weight basis. -/
noncomputable def sl2F (d : ℕ) : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
  (sl2E d)ᵀ

/-- The tensor-product Lie algebra action `A ⊗ I + I ⊗ B` on `Fin a × Fin b`. -/
def tensorAdd {a b : ℕ} (A : Matrix (Fin a) (Fin a) ℝ) (B : Matrix (Fin b) (Fin b) ℝ) :
    Matrix (Fin a × Fin b) (Fin a × Fin b) ℝ :=
  Matrix.of fun p q =>
    (if p.2 = q.2 then A p.1 q.1 else 0) + (if p.1 = q.1 then B p.2 q.2 else 0)

/-- The block direct sum `A ⊕ B` on `Fin a ⊕ Fin b`. -/
def directSumMat {a b : ℕ} (A : Matrix (Fin a) (Fin a) ℝ) (B : Matrix (Fin b) (Fin b) ℝ) :
    Matrix (Fin a ⊕ Fin b) (Fin a ⊕ Fin b) ℝ :=
  Matrix.of fun x y =>
    match x, y with
    | Sum.inl i, Sum.inl j => A i j
    | Sum.inr i, Sum.inr j => B i j
    | _, _ => 0

theorem main :
    (∀ (k n : ℕ),
      permAction k n 1 = 1 ∧
      (∀ σ τ : Equiv.Perm (Fin n),
        permAction k n (σ * τ) = permAction k n σ * permAction k n τ) ∧
      (∀ σ : Equiv.Perm (Fin n), (permAction k n σ)ᵀ * permAction k n σ = 1) ∧
      diagAction k n 1 = 1 ∧
      (∀ g h : Matrix (Fin k) (Fin k) ℝ,
        diagAction k n (g * h) = diagAction k n g * diagAction k n h) ∧
      (∀ (g : Matrix (Fin k) (Fin k) ℝ) (σ : Equiv.Perm (Fin n)),
        diagAction k n g * permAction k n σ = permAction k n σ * diagAction k n g)) ∧
    (∀ (k n : ℕ) (a b : Fin n) (g : Matrix (Fin k) (Fin k) ℝ),
      (jucysMurphy k n a)ᵀ = jucysMurphy k n a ∧
      jucysMurphy k n a * diagAction k n g = diagAction k n g * jucysMurphy k n a ∧
      jucysMurphy k n a * jucysMurphy k n b = jucysMurphy k n b * jucysMurphy k n a) ∧
    (∀ k : ℕ, 1 ≤ k →
      ∃ U : Matrix (Fin 2 → Fin k) (Fin (k * k)) ℝ,
        Uᵀ * U = 1 ∧ U * Uᵀ = 1 ∧
        (∀ i j : Fin (k * k),
          (Uᵀ * permAction k 2 (Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩) * U) i j =
            if i = j then (if i.val < k * (k + 1) / 2 then 1 else -1) else 0) ∧
        (∀ (g : Matrix (Fin k) (Fin k) ℝ) (i j : Fin (k * k)),
          (i.val < k * (k + 1) / 2 ∧ k * (k + 1) / 2 ≤ j.val) ∨
          (k * (k + 1) / 2 ≤ i.val ∧ j.val < k * (k + 1) / 2) →
          (Uᵀ * diagAction k 2 g * U) i j = 0)) ∧
    (schurWeylMatrix32ᵀ * schurWeylMatrix32 = 1 ∧
      schurWeylMatrix32 * schurWeylMatrix32ᵀ = 1 ∧
      (∀ i j : Fin 8,
        (schurWeylMatrix32ᵀ * permAction 2 3 (Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩) *
            schurWeylMatrix32) i j =
          if i = j then (if i.val = 5 ∨ i.val = 7 then -1 else 1) else 0) ∧
      (∀ i j : Fin 8,
        (schurWeylMatrix32ᵀ * permAction 2 3 (Equiv.swap ⟨1, by omega⟩ ⟨2, by omega⟩) *
            schurWeylMatrix32) i j =
          if i = j then
            (if i.val < 4 then 1 else if i.val = 4 ∨ i.val = 6 then -(1 / 2 : ℝ) else (1 / 2 : ℝ))
          else if (i.val = 4 ∧ j.val = 5) ∨ (i.val = 5 ∧ j.val = 4) ∨
                  (i.val = 6 ∧ j.val = 7) ∨ (i.val = 7 ∧ j.val = 6) then
            Real.sqrt 3 / 2
          else 0) ∧
      (∀ i j : Fin 8,
        (schurWeylMatrix32ᵀ * jucysMurphy 2 3 ⟨2, by omega⟩ * schurWeylMatrix32) i j =
          if i = j then
            (if i.val < 4 then 2 else if i.val = 4 ∨ i.val = 6 then -1 else 1)
          else 0)) ∧
    (∀ g : Matrix (Fin 2) (Fin 2) ℝ,
      let M := schurWeylMatrix32ᵀ * diagAction 2 3 g * schurWeylMatrix32
      (∀ i j : Fin 8,
        ((i.val < 4 ∧ 4 ≤ j.val) ∨ (4 ≤ i.val ∧ j.val < 4) ∨
         ((i.val = 4 ∨ i.val = 6) ∧ (j.val = 5 ∨ j.val = 7)) ∨
         ((i.val = 5 ∨ i.val = 7) ∧ (j.val = 4 ∨ j.val = 6))) →
        M i j = 0) ∧
      M ⟨4, by omega⟩ ⟨4, by omega⟩ = g.det * g ⟨0, by omega⟩ ⟨0, by omega⟩ ∧
      M ⟨4, by omega⟩ ⟨6, by omega⟩ = g.det * g ⟨0, by omega⟩ ⟨1, by omega⟩ ∧
      M ⟨6, by omega⟩ ⟨4, by omega⟩ = g.det * g ⟨1, by omega⟩ ⟨0, by omega⟩ ∧
      M ⟨6, by omega⟩ ⟨6, by omega⟩ = g.det * g ⟨1, by omega⟩ ⟨1, by omega⟩ ∧
      M ⟨5, by omega⟩ ⟨5, by omega⟩ = g.det * g ⟨0, by omega⟩ ⟨0, by omega⟩ ∧
      M ⟨5, by omega⟩ ⟨7, by omega⟩ = g.det * g ⟨0, by omega⟩ ⟨1, by omega⟩ ∧
      M ⟨7, by omega⟩ ⟨5, by omega⟩ = g.det * g ⟨1, by omega⟩ ⟨0, by omega⟩ ∧
      M ⟨7, by omega⟩ ⟨7, by omega⟩ = g.det * g ⟨1, by omega⟩ ⟨1, by omega⟩) ∧
    (∀ (k : ℕ) (g : Matrix (Fin k) (Fin k) ℝ),
      (proj21 k)ᵀ = proj21 k ∧
      proj21 k * proj21 k = proj21 k ∧
      proj21 k * symProjector k 3 = 0 ∧
      proj21 k * altProjector k 3 = 0 ∧
      proj21 k * diagAction k 3 g = diagAction k 3 g * proj21 k ∧
      6 * Matrix.trace (symProjector k 3) = (k : ℝ) * ((k : ℝ) + 1) * ((k : ℝ) + 2) ∧
      3 * Matrix.trace (proj21 k) = 2 * (k : ℝ) * ((k : ℝ) ^ 2 - 1) ∧
      6 * Matrix.trace (altProjector k 3) = (k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2)) ∧
    (∀ (k n : ℕ) (g : Matrix (Fin k) (Fin k) ℝ),
      (symProjector k n)ᵀ = symProjector k n ∧
      symProjector k n * symProjector k n = symProjector k n ∧
      symProjector k n * diagAction k n g = diagAction k n g * symProjector k n ∧
      (altProjector k n)ᵀ = altProjector k n ∧
      altProjector k n * altProjector k n = altProjector k n ∧
      altProjector k n * diagAction k n g = diagAction k n g * altProjector k n ∧
      (2 ≤ n → symProjector k n * altProjector k n = 0) ∧
      (1 ≤ k → Matrix.trace (symProjector k n) = (Nat.choose (k + n - 1) n : ℝ)) ∧
      Matrix.trace (altProjector k n) = (Nat.choose k n : ℝ)) ∧
    ((∀ n : ℕ,
        ∑ j ∈ Finset.range (n / 2 + 1),
          (n - 2 * j + 1) * (Nat.choose n j - if j = 0 then 0 else Nat.choose n (j - 1)) = 2 ^ n) ∧
     (∀ d : ℕ,
        ∃ C : Matrix (Fin (d + 2) × Fin 2) (Fin (d + 3) ⊕ Fin (d + 1)) ℝ,
          Cᵀ * C = 1 ∧ C * Cᵀ = 1 ∧
          Cᵀ * tensorAdd (sl2H (d + 1)) (sl2H 1) * C =
            directSumMat (sl2H (d + 2)) (sl2H d) ∧
          Cᵀ * tensorAdd (sl2E (d + 1)) (sl2E 1) * C =
            directSumMat (sl2E (d + 2)) (sl2E d) ∧
          Cᵀ * tensorAdd (sl2F (d + 1)) (sl2F 1) * C =
            directSumMat (sl2F (d + 2)) (sl2F d))) := by
  sorry

end OMA.S_mo_72976
