/-
Copyright 2026 Open Math Agents Authors. All rights reserved.
Licensed under the Apache License, Version 2.0.
-/

import Mathlib.Algebra.Field.Defs

/-!
# Period Matrices for Real Riemann Surfaces (`mo-101538`)

Formalizes the Comessatti-Silhol-Gross-Harris characterization of period matrices of real Riemann
surfaces of genus `g` and gives the exact criterion for when a period matrix can be normalized to
be purely imaginary (answering MathOverflow 101538):

1. **Symplectic Anti-Involution Characterization**: In a real-adapted symplectic homology basis
   `(A₁, ..., A_g, B₁, ..., B_g)`, an anti-holomorphic involution acts via the `2g × 2g` block
   matrix `M_H = [[I_g, H], [0, -I_g]]`. We prove that `M_H² = I_{2g}` for every `H`, and that
   `M_H` is anti-symplectic (`M_Hᵀ J M_H = -J`) if and only if `H` is symmetric (`Hᵀ = H`).
2. **Real Period Matrix Equation**: For any field `k` with `(2 : k) ≠ 0` (such as `ℝ` or `ℚ`), a
   complex `g × g` period matrix `Z = R + i Y` satisfies the reality equation `Z̄ = -Z + H` if and
   only if `2 R = H` (i.e., `Re(Z) = (1/2) H`). In particular, when `H = 0` (which holds for
   M-curves and real hyperelliptic curves with all branch points real), `Z` is purely imaginary.
3. **Exact Parity Invariant and Purely-Imaginary Criterion**: Under any real-adapted symplectic
   basis change `(A, B) ∈ GL_g(ℤ) × Sym_g(ℤ)`, `H` transforms by `H ↦ A H Aᵀ + 2 B`. We prove
   that evenness (`∀ i j, 2 ∣ H i j`) is an exact invariant of this action, and that `H` can be
   shifted to `0` by a symmetric integral matrix `B` if and only if `H` is symmetric and even.
4. **Explicit Counterexamples (Genus 1 and Genus 2)**: The rhombic genus-1 matrix `H₁ = [[1]]`
   and the genus-2 matrix `H₂ = [[0, 1], [1, 0]]` are symmetric and anti-symplectic, yet cannot
   be transformed to `0` (purely imaginary period matrix) by any `(A, B) ∈ GL_g(ℤ) × Sym_g(ℤ)`.
-/

namespace OMA.S_mo_101538

/-- `n × n` matrices with entries in `R`. -/
abbrev Mat (n : Nat) (R : Type) : Type := Fin n → Fin n → R

/-- Finite sum of an `Int`-valued function over `Fin n`. -/
def finSumInt : {n : Nat} → (Fin n → Int) → Int
  | 0, _ => 0
  | _ + 1, f => finSumInt (fun i => f i.castSucc) + f ⟨_, Nat.lt_succ_self _⟩

/-- Integer matrix multiplication. -/
def matMul {n : Nat} (A B : Mat n Int) : Mat n Int :=
  fun i j => finSumInt fun k => A i k * B k j

/-- Matrix transpose. -/
def matTranspose {n : Nat} {R : Type} (A : Mat n R) : Mat n R :=
  fun i j => A j i

/-- `n × n` integer identity matrix. -/
def matId (n : Nat) : Mat n Int :=
  fun i j => if i = j then 1 else 0

/-- `n × n` integer zero matrix. -/
def matZero (n : Nat) : Mat n Int :=
  fun _ _ => 0

/-- Matrix negation over `Int`. -/
def matNeg {n : Nat} (A : Mat n Int) : Mat n Int :=
  fun i j => -A i j

/-- Matrix addition over `Int`. -/
def matAdd {n : Nat} (A B : Mat n Int) : Mat n Int :=
  fun i j => A i j + B i j

/-- Scalar multiplication of an integer matrix. -/
def matScale {n : Nat} (c : Int) (A : Mat n Int) : Mat n Int :=
  fun i j => c * A i j

/-- Symmetry of a matrix: `Hᵀ = H`. -/
def IsSymmetric {n : Nat} {R : Type} (H : Mat n R) : Prop :=
  ∀ i j, H i j = H j i

/-- Standard `2g × 2g` symplectic form `J = [[0, I_g], [-I_g, 0]]`. -/
def sympJ (g : Nat) : Mat (g + g) Int :=
  fun i j =>
    if i.1 < g then
      if j.1 < g then 0 else if i.1 = j.1 - g then 1 else 0
    else
      if j.1 < g then if i.1 - g = j.1 then -1 else 0 else 0

/-- Real-adapted symplectic involution matrix `M_H = [[I_g, H], [0, -I_g]]`. -/
def realInvMat {g : Nat} (H : Mat g Int) : Mat (g + g) Int :=
  fun i j =>
    if hi : i.1 < g then
      if hj : j.1 < g then
        if i.1 = j.1 then 1 else 0
      else
        H ⟨i.1, hi⟩ ⟨j.1 - g, by omega⟩
    else
      if j.1 < g then
        0
      else
        if i.1 = j.1 then -1 else 0

/-- Complex `g × g` matrix represented by its real and imaginary parts over a field `k`. -/
structure ComplexMat (g : Nat) (k : Type) where
  re : Mat g k
  im : Mat g k

/-- Reality equation `Z̄ = -Z + H` for a period matrix `Z` with real-adapted homology matrix `H`. -/
def IsRealPeriodFor {g : Nat} {k : Type} [Field k] (H : Mat g Int) (Z : ComplexMat g k) : Prop :=
  ∀ i j, Z.re i j = -Z.re i j + (H i j : k)

/-- A period matrix `Z` is purely imaginary if its real part vanishes identically. -/
def IsPurelyImaginary {g : Nat} {k : Type} [Field k] (Z : ComplexMat g k) : Prop :=
  ∀ i j, Z.re i j = 0

/-- Every entry of `H` is even (`H ≡ 0 mod 2`). -/
def IsEvenMat {g : Nat} (H : Mat g Int) : Prop :=
  ∀ i j, ∃ m : Int, H i j = 2 * m

/-- `A ∈ GL_g(ℤ)`: invertible integer matrix. -/
def IsGLInt {g : Nat} (A : Mat g Int) : Prop :=
  ∃ Ainv : Mat g Int, matMul Ainv A = matId g ∧ matMul A Ainv = matId g

/-- Action of a real-adapted symplectic basis change `(A, B) ∈ GL_g(ℤ) × Sym_g(ℤ)` on `H`:
    `H ↦ A H Aᵀ + 2 B`. -/
def sympAct {g : Nat} (A B H : Mat g Int) : Mat g Int :=
  matAdd (matMul (matMul A H) (matTranspose A)) (matScale 2 B)

/-- Genus-1 rhombic real elliptic curve matrix `H₁ = [[1]]`. -/
def rhombicH1 : Mat 1 Int :=
  fun _ _ => 1

/-- Genus-2 non-dividing real curve matrix `H₂ = [[0, 1], [1, 0]]`. -/
def nonDividingH2 : Mat 2 Int :=
  fun i j => if i = j then 0 else 1

/-- Main theorem answering MathOverflow 101538 on period matrices of real Riemann surfaces:
    (1) `M_H` is always an involution and is anti-symplectic iff `H` is symmetric;
    (2) Over any field `k` with `(2 : k) ≠ 0`, `Z̄ = -Z + H` iff `2 Re(Z) = H`, and for `H = 0`
        this holds iff `Z` is purely imaginary;
    (3) Evenness of `H` is invariant under the entire real-adapted symplectic basis-change group
        `GL_g(ℤ) × Sym_g(ℤ)`, and `H` can be shifted to `0` by a symmetric integral matrix iff
        `H` is symmetric and even;
    (4) In both genus 1 (`rhombicH1`) and genus 2 (`nonDividingH2`), there exist symmetric
        anti-symplectic matrices `H` that cannot be transformed to `0` by any `(A, B)` with
        `A ∈ GL_g(ℤ)`. -/
theorem main :
    (∀ (g : Nat) (H : Mat g Int),
      matMul (realInvMat H) (realInvMat H) = matId (g + g) ∧
      (matMul (matMul (matTranspose (realInvMat H)) (sympJ g)) (realInvMat H) =
        matNeg (sympJ g) ↔ IsSymmetric H)) ∧
    (∀ (g : Nat) (k : Type) [Field k], ((2 : Int) : k) ≠ 0 →
      (∀ (H : Mat g Int) (Z : ComplexMat g k),
        IsRealPeriodFor H Z ↔ ∀ i j, ((2 : Int) : k) * Z.re i j = (H i j : k)) ∧
      (∀ Z : ComplexMat g k,
        IsRealPeriodFor (matZero g) Z ↔ IsPurelyImaginary Z)) ∧
    ((∀ (g : Nat) (A B H : Mat g Int), IsGLInt A →
        (IsEvenMat (sympAct A B H) ↔ IsEvenMat H)) ∧
      (∀ (g : Nat) (H : Mat g Int),
        (∃ B : Mat g Int, IsSymmetric B ∧ sympAct (matId g) B H = matZero g) ↔
        (IsSymmetric H ∧ IsEvenMat H))) ∧
    ((IsSymmetric rhombicH1 ∧
        ∀ A B : Mat 1 Int, IsGLInt A → sympAct A B rhombicH1 ≠ matZero 1) ∧
      (IsSymmetric nonDividingH2 ∧
        ∀ A B : Mat 2 Int, IsGLInt A → sympAct A B nonDividingH2 ≠ matZero 2)) := by
  sorry

end OMA.S_mo_101538
