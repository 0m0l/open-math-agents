import Mathlib

/-! # What is the finite group (PCO°₂ₙ)⁺(q)?
https://mathoverflow.net/questions/469731

We compare the two projective matrix groups in the same projective space,
by comparing their full sets of matrix representatives. Over the algebraic
closure the connected projective group is the image of SO. On the rational
side proper similitudes satisfy det B = multiplier^n. The split form pairs
 the two complementary maximal isotropic spaces.
-/
namespace OMA.S_mo_469731
open Matrix
abbrev I (n : ℕ) := Fin n ⊕ Fin n
abbrev M (n : ℕ) (K : Type*) := Matrix (I n) (I n) K

def J (n : ℕ) (K : Type*) [Field K] : M n K :=
  Matrix.fromBlocks 0 1 1 0

def ProjEq {K : Type*} [Field K] {n : ℕ} (A B : M n K) : Prop :=
  ∃ c : K, c ≠ 0 ∧ A = c • B

def RationalMat {K : Type*} [Field K] {n : ℕ} (q : ℕ) (A : M n K) : Prop :=
  ∀ i j, A i j ^ q = A i j

def FixedAdjoint {K : Type*} [Field K] {n : ℕ} (q : ℕ) (A : M n K) : Prop :=
  (∃ S : M n K, S.det = 1 ∧ S.transpose * J n K * S = J n K ∧ ProjEq A S) ∧
    ProjEq (fun i j => A i j ^ q) A

def PCSOplus {K : Type*} [Field K] {n : ℕ} (q : ℕ) (A : M n K) : Prop :=
  ∃ B : M n K, RationalMat q B ∧ ∃ m : K, m ≠ 0 ∧ m ^ q = m ∧
    B.transpose * J n K * B = m • J n K ∧ B.det = m ^ n ∧ ProjEq A B

theorem main : ∀ (K : Type*) [Field K] [IsAlgClosed K] (p f n : ℕ)
    [Fact p.Prime] [CharP K p], p ≠ 2 → 0 < f → 4 ≤ n → ∀ A : M n K,
    FixedAdjoint (p ^ f) A ↔ PCSOplus (p ^ f) A := by sorry
end OMA.S_mo_469731
