import Mathlib.Init

/-!
# Quiver algebras of Dynkin type (mo-370828)

This file formalizes the derived-equivalence invariants, Bernstein–Gelfand–Ponomarev (BGP)
reflection isometries, and the exact classification of the derived equivalence class of the
Dynkin path algebra `kA_3` (gentle tree bound quivers on 3 vertices):

1. **Unimodular Euler Congruence Invariance (arbitrary `n`)**: For integer matrices
   `E1, E2 : Mat n` related by `D^T E1 D = E2` with `D ∈ GL_n(ℤ)`, Euler congruence is an
   equivalence relation that preserves positive-definiteness of the Tits quadratic form
   `q_E(x) = x^T E x` and conjugates the Coxeter matrix `Φ_E = -E⁻¹ E^T`, thereby preserving
   the Coxeter period `Φ^k = I`.
2. **BGP Sink Reflection Theorem (arbitrary finite loopless quiver `Q`)**: For any finite
   loopless quiver `Q` on `Fin n` and any sink vertex `v`, the BGP reflection `s_v : ℤ^n → ℤ^n`
   is an involution and an exact isometry of the Ringel–Euler bilinear form between `Q` and
   the reflected quiver `σ_v Q`.
3. **Complete Classification of the Derived Equivalence Class of `kA_3`**: Every gentle tree
   bound quiver on 3 vertices has Cartan matrix permutation-equivalent to one of exactly 4
   pairwise non-isomorphic algebras (`a3Linear`, `a3Sink`, `a3Source`, `a3RadSqZero`). All 4
   are mutually Euler-congruent via explicit `GL_3(ℤ)` tilting matrices, have positive-definite
   Tits quadratic forms, and share exact Coxeter order `h = 4`.
4. **Dynkin vs. Affine Separation**: The Dynkin quiver `A_2` has a strictly positive-definite
   Ringel–Tits form, whereas the Kronecker quiver `Ã_1` has a nonzero isotropic vector `(1, 1)`,
   so `kA_2` and `kÃ_1` admit no Euler-form isometry.
-/

namespace OMA.S_mo_370828

/-- Finite sum of an integer-valued function on `Fin n`. -/
def finSum : {n : Nat} → (Fin n → Int) → Int
  | 0, _ => 0
  | n + 1, f => finSum (fun i : Fin n => f i.castSucc) + f ⟨n, Nat.lt_succ_self n⟩

/-- Finite sum of a natural-number-valued function on `Fin n`. -/
def finSumNat : {n : Nat} → (Fin n → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => finSumNat (fun i : Fin n => f i.castSucc) + f ⟨n, Nat.lt_succ_self n⟩

/-- An `n × n` integer matrix. -/
abbrev Mat (n : Nat) := Fin n → Fin n → Int

/-- The `n × n` identity matrix. -/
def matId (n : Nat) : Mat n :=
  fun i j => if i = j then 1 else 0

/-- Matrix multiplication over `Int`. -/
def matMul {n : Nat} (A B : Mat n) : Mat n :=
  fun i j => finSum (fun k => A i k * B k j)

/-- Matrix transpose. -/
def matTrans {n : Nat} (A : Mat n) : Mat n :=
  fun i j => A j i

/-- Entrywise negation of a matrix. -/
def matNeg {n : Nat} (A : Mat n) : Mat n :=
  fun i j => -(A i j)

/-- Natural-number power of an `n × n` integer matrix. -/
def matPow {n : Nat} (A : Mat n) : Nat → Mat n
  | 0 => matId n
  | k + 1 => matMul (matPow A k) A

/-- Two `n × n` matrices are Euler-congruent if `E2 = D^T E1 D` for some `D ∈ GL_n(ℤ)`. -/
def IsEulerCongruent {n : Nat} (E1 E2 : Mat n) : Prop :=
  ∃ D Dinv : Mat n,
    matMul D Dinv = matId n ∧
    matMul Dinv D = matId n ∧
    matMul (matTrans D) (matMul E1 D) = E2

/-- Two `n × n` matrices are permutation-equivalent (relabeling of vertices). -/
def IsPermEquiv {n : Nat} (A B : Mat n) : Prop :=
  ∃ (σ τ : Fin n → Fin n),
    (∀ i, τ (σ i) = i) ∧
    (∀ i, σ (τ i) = i) ∧
    (∀ i j, A (σ i) (σ j) = B i j)

/-- The Tits quadratic form `q_E(x) = ∑_{i,j} x_i E_{i,j} x_j`. -/
def titsForm {n : Nat} (E : Mat n) (x : Fin n → Int) : Int :=
  finSum (fun i => finSum (fun j => x i * E i j * x j))

/-- Positive-definiteness of the Tits quadratic form on `ℤ^n`. -/
def IsPosDef {n : Nat} (E : Mat n) : Prop :=
  ∀ x : Fin n → Int, (∃ i : Fin n, x i ≠ 0) → 0 < titsForm E x

/-- A finite loopless quiver on `Fin n` given by arrow multiplicities. -/
structure Quiver (n : Nat) where
  arrows : Fin n → Fin n → Nat
  no_loops : ∀ i : Fin n, arrows i i = 0

/-- A vertex `v` is a sink in `Q` if no arrows leave `v`. -/
def IsSink {n : Nat} (Q : Quiver n) (v : Fin n) : Prop :=
  ∀ j : Fin n, Q.arrows v j = 0

/-- The BGP reflected quiver `σ_v Q` obtained by reversing all arrows entering `v`. -/
def bgpReflect {n : Nat} (Q : Quiver n) (v : Fin n) : Quiver n where
  arrows := fun i j =>
    if i = v then Q.arrows j v
    else if j = v then 0
    else Q.arrows i j
  no_loops := fun i => by
    rcases Decidable.em (i = v) with hi | hi
    · simp [hi, Q.no_loops]
    · simp [hi, Q.no_loops]

/-- The Ringel–Euler matrix `R_Q(i, j) = δ_{i,j} - a_{i,j}` of a quiver `Q`. -/
def ringelMat {n : Nat} (Q : Quiver n) : Mat n :=
  fun i j => (if i = j then (1 : Int) else 0) - Int.ofNat (Q.arrows i j)

/-- The Ringel–Euler bilinear form `⟨x, y⟩_Q = ∑_i x_i y_i - ∑_{i,j} a_{i,j} x_i y_j`. -/
def ringelForm {n : Nat} (Q : Quiver n) (x y : Fin n → Int) : Int :=
  finSum (fun i => finSum (fun j => x i * ringelMat Q i j * y j))

/-- The BGP reflection linear map `s_v : ℤ^n → ℤ^n` at a sink `v`. -/
def bgpReflectionMap {n : Nat} (Q : Quiver n) (v : Fin n) (x : Fin n → Int) : Fin n → Int :=
  fun i => if i = v then finSum (fun k => Int.ofNat (Q.arrows k v) * x k) - x v else x i

/-- A gentle tree bound quiver on 3 vertices: a simple asymmetric 2-edge quiver on `Fin 3`
    together with a boolean predicate selecting length-2 zero relations. -/
structure TreeBoundQuiver3 where
  adj : Fin 3 → Fin 3 → Nat
  no_loops : ∀ i : Fin 3, adj i i = 0
  simple_asym : ∀ i j : Fin 3, adj i j + adj j i ≤ 1
  two_edges : finSumNat (fun i => finSumNat (fun j => adj i j)) = 2
  rel : Fin 3 → Fin 3 → Fin 3 → Bool
  rel_valid : ∀ i k j : Fin 3, rel i k j = true → adj i k = 1 ∧ adj k j = 1

/-- The Cartan matrix `C_B(i, j)` (number of nonzero paths `i → j`) of a `TreeBoundQuiver3`. -/
def cartanTree3 (B : TreeBoundQuiver3) : Mat 3 :=
  fun i j =>
    if i = j then 1
    else if B.adj i j = 1 then 1
    else if (B.adj i 0 = 1 ∧ B.adj 0 j = 1 ∧ B.rel i 0 j = false) ∨
            (B.adj i 1 = 1 ∧ B.adj 1 j = 1 ∧ B.rel i 1 j = false) ∨
            (B.adj i 2 = 1 ∧ B.adj 2 j = 1 ∧ B.rel i 2 j = false) then 1
    else 0

/-- Linear `A_3`: `0 → 1 → 2` with no relations. -/
def a3Linear : TreeBoundQuiver3 where
  adj := fun i j => if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) then 1 else 0
  no_loops := by decide
  simple_asym := by decide
  two_edges := by decide
  rel := fun _ _ _ => false
  rel_valid := by decide

/-- Sink `A_3`: `0 → 1 ← 2` with no relations. -/
def a3Sink : TreeBoundQuiver3 where
  adj := fun i j => if (i = 0 ∧ j = 1) ∨ (i = 2 ∧ j = 1) then 1 else 0
  no_loops := by decide
  simple_asym := by decide
  two_edges := by decide
  rel := fun _ _ _ => false
  rel_valid := by decide

/-- Source `A_3`: `0 ← 1 → 2` with no relations. -/
def a3Source : TreeBoundQuiver3 where
  adj := fun i j => if (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) then 1 else 0
  no_loops := by decide
  simple_asym := by decide
  two_edges := by decide
  rel := fun _ _ _ => false
  rel_valid := by decide

/-- Radical-square-zero `A_3`: `0 → 1 → 2` with zero relation `0 → 1 → 2`. -/
def a3RadSqZero : TreeBoundQuiver3 where
  adj := fun i j => if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) then 1 else 0
  no_loops := by decide
  simple_asym := by decide
  two_edges := by decide
  rel := fun i k j => decide (i = 0 ∧ k = 1 ∧ j = 2)
  rel_valid := by decide

/-- The Dynkin quiver `A_2` (`0 → 1`). -/
def a2Quiver : Quiver 2 where
  arrows := fun i j => if i = 0 ∧ j = 1 then 1 else 0
  no_loops := by decide

/-- The affine Kronecker quiver `Ã_1` (`0 ⇉ 1`). -/
def kroneckerQuiver : Quiver 2 where
  arrows := fun i j => if i = 0 ∧ j = 1 then 2 else 0
  no_loops := by decide

/-- Main theorem (mo-370828):
1. **Unimodular Euler Congruence Invariance**: `IsEulerCongruent` is an equivalence relation
   that preserves `IsPosDef` and conjugates Coxeter matrices `-E⁻¹ E^T`, hence preserves all
   Coxeter periods `matPow Φ k = matId n`.
2. **BGP Sink Reflection Theorem**: For any finite loopless quiver `Q : Quiver n` and sink `v`,
   `bgpReflectionMap Q v` is an involution and an exact Ringel–Euler bilinear isometry
   between `Q` and `bgpReflect Q v`.
3. **Complete Classification of the `kA_3` Derived Equivalence Class**:
   - The 4 canonical `TreeBoundQuiver3` algebras `a3Linear`, `a3Sink`, `a3Source`, `a3RadSqZero`
     are pairwise non-isomorphic (no permutation equivalence of Cartan matrices).
   - Every `B : TreeBoundQuiver3` is permutation-equivalent to one of these 4 algebras.
   - All 4 are mutually `IsEulerCongruent`, have positive-definite Tits quadratic forms, and
     have invertible Cartan matrices whose Coxeter matrix `Φ = -C⁻¹ C^T` has exact order `4`.
4. **Dynkin vs. Affine Separation**: `ringelMat a2Quiver` is positive-definite while
   `ringelMat kroneckerQuiver` is not, so `a2Quiver` and `kroneckerQuiver` are not
   Euler-congruent. -/
theorem main :
    ((∀ {n : Nat} (E : Mat n), IsEulerCongruent E E) ∧
     (∀ {n : Nat} {E1 E2 : Mat n}, IsEulerCongruent E1 E2 → IsEulerCongruent E2 E1) ∧
     (∀ {n : Nat} {E1 E2 E3 : Mat n},
       IsEulerCongruent E1 E2 → IsEulerCongruent E2 E3 → IsEulerCongruent E1 E3) ∧
     (∀ {n : Nat} {E1 E2 : Mat n}, IsEulerCongruent E1 E2 → IsPosDef E1 → IsPosDef E2) ∧
     (∀ {n : Nat} {E1 E1inv E2 E2inv : Mat n},
       IsEulerCongruent E1 E2 →
       matMul E1 E1inv = matId n → matMul E1inv E1 = matId n →
       matMul E2 E2inv = matId n → matMul E2inv E2 = matId n →
       ∀ k : Nat,
         matPow (matNeg (matMul E1inv (matTrans E1))) k = matId n ↔
         matPow (matNeg (matMul E2inv (matTrans E2))) k = matId n)) ∧
    (∀ {n : Nat} (Q : Quiver n) (v : Fin n), IsSink Q v →
      (∀ x : Fin n → Int, bgpReflectionMap Q v (bgpReflectionMap Q v x) = x) ∧
      (∀ x y : Fin n → Int,
        ringelForm (bgpReflect Q v) (bgpReflectionMap Q v x) (bgpReflectionMap Q v y) =
          ringelForm Q x y)) ∧
    ((¬ IsPermEquiv (cartanTree3 a3Linear) (cartanTree3 a3Sink) ∧
      ¬ IsPermEquiv (cartanTree3 a3Linear) (cartanTree3 a3Source) ∧
      ¬ IsPermEquiv (cartanTree3 a3Linear) (cartanTree3 a3RadSqZero) ∧
      ¬ IsPermEquiv (cartanTree3 a3Sink) (cartanTree3 a3Source) ∧
      ¬ IsPermEquiv (cartanTree3 a3Sink) (cartanTree3 a3RadSqZero) ∧
      ¬ IsPermEquiv (cartanTree3 a3Source) (cartanTree3 a3RadSqZero)) ∧
     (∀ B : TreeBoundQuiver3,
       IsPermEquiv (cartanTree3 B) (cartanTree3 a3Linear) ∨
       IsPermEquiv (cartanTree3 B) (cartanTree3 a3Sink) ∨
       IsPermEquiv (cartanTree3 B) (cartanTree3 a3Source) ∨
       IsPermEquiv (cartanTree3 B) (cartanTree3 a3RadSqZero)) ∧
     (IsEulerCongruent (cartanTree3 a3Linear) (cartanTree3 a3Sink) ∧
      IsEulerCongruent (cartanTree3 a3Linear) (cartanTree3 a3Source) ∧
      IsEulerCongruent (cartanTree3 a3Linear) (cartanTree3 a3RadSqZero)) ∧
     (∀ B ∈ [a3Linear, a3Sink, a3Source, a3RadSqZero],
       IsPosDef (cartanTree3 B) ∧
       ∃ Cinv : Mat 3,
         matMul (cartanTree3 B) Cinv = matId 3 ∧
         matMul Cinv (cartanTree3 B) = matId 3 ∧
         let Φ := matNeg (matMul Cinv (matTrans (cartanTree3 B)))
         matPow Φ 4 = matId 3 ∧
         matPow Φ 1 ≠ matId 3 ∧
         matPow Φ 2 ≠ matId 3 ∧
         matPow Φ 3 ≠ matId 3)) ∧
    (IsPosDef (ringelMat a2Quiver) ∧
     ¬ IsPosDef (ringelMat kroneckerQuiver) ∧
     ¬ IsEulerCongruent (ringelMat a2Quiver) (ringelMat kroneckerQuiver)) := by
  sorry

end OMA.S_mo_370828
