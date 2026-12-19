/-
Copyright 2026 Open Math Agents Authors. All rights reserved.
Licensed under the Apache License, Version 2.0.
-/

import Mathlib.Data.Nat.Prime.Basic

/-!
# `mo-322010`: Galois representation of an elliptic curve with CM

Let `E` be an elliptic curve with complex multiplication by an order `O = Z[omega]`
(`omega^2 - delta * omega + phi = 0`, `delta in {0, 1}`, discriminant `Delta = delta^2 - 4 * phi`)
in an imaginary quadratic field `K`, defined over `Q(j(O))`. For an integer `n >= 1`, the mod-`n`
Galois representation `rho_n : G_{Q(j(O))} -> GL_2(Z/nZ)` has image inside the normalizer
`N_{delta, phi}(n)` of the Cartan subgroup `C_{delta, phi}(n) = (O/nO)^x`, generated over
`C_{delta, phi}(n)` by complex conjugation `c_delta`.

This file formalizes the complete characterization of when the image of `rho_n` is an abelian group:
1. Algebraic structure of the Cartan subgroup `C_{delta, phi}(n)` and the conjugation action of
   `c_delta`.
2. Exact criterion for any subgroup `G <= N_{delta, phi}(n)` containing a complex-conjugation
   coset element to be abelian.
3. Exact classification of all `(n, delta, phi)` for which the full normalizer `N_{delta, phi}(n)`
   is abelian.
4. Explicit evaluation at `n = 2` for the Gaussian integers (`Delta = -4`), the order of
   discriminant `-7`, and the Eisenstein integers (`Delta = -3`).
-/

namespace OMA.S_mo_322010

/-- A `2 x 2` integer matrix, representing an element of `M_2(Z/nZ)` modulo `n`. -/
structure Mat2 where
  a11 : Int
  a12 : Int
  a21 : Int
  a22 : Int

/-- Multiplication of `2 x 2` integer matrices. -/
def matMul (A B : Mat2) : Mat2 :=
  ⟨A.a11 * B.a11 + A.a12 * B.a21,
   A.a11 * B.a12 + A.a12 * B.a22,
   A.a21 * B.a11 + A.a22 * B.a21,
   A.a21 * B.a12 + A.a22 * B.a22⟩

/-- The `2 x 2` identity matrix. -/
def matId : Mat2 := ⟨1, 0, 0, 1⟩

/-- Determinant of a `2 x 2` integer matrix. -/
def matDet (A : Mat2) : Int := A.a11 * A.a22 - A.a12 * A.a21

/-- Entrywise congruence of `2 x 2` integer matrices modulo `n`. -/
def MatEqMod (n : Nat) (A B : Mat2) : Prop :=
  (n : Int) ∣ (A.a11 - B.a11) ∧
  (n : Int) ∣ (A.a12 - B.a12) ∧
  (n : Int) ∣ (A.a21 - B.a21) ∧
  (n : Int) ∣ (A.a22 - B.a22)

/-- An integer `d` is a unit modulo `n`. -/
def IsUnitMod (n : Nat) (d : Int) : Prop :=
  ∃ u : Int, (n : Int) ∣ (d * u - 1)

/-- Matrix of multiplication by `a + b * omega` on `O = Z + Z * omega`, where
`omega^2 - delta * omega + phi = 0`. -/
def cartanMat (delta phi a b : Int) : Mat2 :=
  ⟨a, -phi * b, b, a + delta * b⟩

/-- Membership in the mod-`n` Cartan subgroup `C_{delta, phi}(n) <= GL_2(Z/nZ)`. -/
def InCartan (n : Nat) (delta phi : Int) (A : Mat2) : Prop :=
  ∃ a b : Int,
    MatEqMod n A (cartanMat delta phi a b) ∧
    IsUnitMod n (matDet (cartanMat delta phi a b))

/-- Matrix of complex conjugation `1 |-> 1`, `omega |-> delta - omega` in the basis `{1, omega}`. -/
def conjMat (delta : Int) : Mat2 :=
  ⟨1, delta, 0, -1⟩

/-- Membership in the normalizer `N_{delta, phi}(n) = C_{delta, phi}(n) u C_{delta, phi}(n) c_delta`. -/
def InNormalizer (n : Nat) (delta phi : Int) (A : Mat2) : Prop :=
  InCartan n delta phi A ∨
    ∃ C : Mat2, InCartan n delta phi C ∧ MatEqMod n A (matMul C (conjMat delta))

/-- A predicate `G : Mat2 -> Prop` represents a subgroup of `N_{delta, phi}(n)` modulo `n`. -/
def IsSubgroupOfNormalizer (n : Nat) (delta phi : Int) (G : Mat2 → Prop) : Prop :=
  (∀ A B, MatEqMod n A B → G A → G B) ∧
  (∀ A, G A → InNormalizer n delta phi A) ∧
  G matId ∧
  (∀ A B, G A → G B → G (matMul A B)) ∧
  (∀ A, G A → ∃ B, G B ∧ MatEqMod n (matMul A B) matId)

/-- A subset of `M_2(Z/nZ)` is abelian (all pairs commute modulo `n`). -/
def IsAbelianMod (n : Nat) (G : Mat2 → Prop) : Prop :=
  ∀ A B, G A → G B → MatEqMod n (matMul A B) (matMul B A)

/--
Complete characterization of when the mod-`n` Galois representation image of an elliptic curve
with CM by an order `O = Z[omega]` (`omega^2 - delta * omega + phi = 0`, `delta in {0, 1}`)
defined over `Q(j(O))` is abelian:
1. The Cartan subgroup `C_{delta, phi}(n)` is always abelian; complex conjugation `c_delta` is
   an involution conjugating `cartanMat delta phi a b` to `cartanMat delta phi (a + delta * b) (-b)`,
   and commutes with `cartanMat delta phi a b` modulo `n` iff `n | 2b` and `n | delta * b`.
2. Any subgroup `G <= N_{delta, phi}(n)` containing an outer element `C * c_delta`
   (`C in C_{delta, phi}(n)`) is abelian iff every `cartanMat delta phi a b` in `G` satisfies
   `n | 2b` and `n | delta * b`.
3. For all `n >= 1`, `delta in {0, 1}`, and `phi : Int`, the full normalizer `N_{delta, phi}(n)`
   is abelian iff `n = 1` or (`n = 2` and (`delta = 0` or `2 | phi`)).
4. At `n = 2`, `N_{0, 1}(2)` (`Z[i]`) and `N_{1, 2}(2)` (`Delta = -7`) are abelian, whereas
   `N_{1, 1}(2)` (`Z[(1 + sqrt(-3))/2]`, `Delta = -3`) is non-abelian.
-/
theorem main :
    (∀ (n : Nat) (delta phi : Int),
      IsAbelianMod n (InCartan n delta phi) ∧
      MatEqMod n (matMul (conjMat delta) (conjMat delta)) matId ∧
      (∀ a b : Int,
        MatEqMod n
          (matMul (matMul (conjMat delta) (cartanMat delta phi a b)) (conjMat delta))
          (cartanMat delta phi (a + delta * b) (-b))) ∧
      (∀ a b : Int,
        MatEqMod n
          (matMul (cartanMat delta phi a b) (conjMat delta))
          (matMul (conjMat delta) (cartanMat delta phi a b)) ↔
        ((n : Int) ∣ 2 * b ∧ (n : Int) ∣ delta * b))) ∧
    (∀ (n : Nat) (delta phi : Int) (G : Mat2 → Prop),
      IsSubgroupOfNormalizer n delta phi G →
      (∃ C : Mat2, InCartan n delta phi C ∧ G (matMul C (conjMat delta))) →
      (IsAbelianMod n G ↔
        ∀ a b : Int, G (cartanMat delta phi a b) →
          ((n : Int) ∣ 2 * b ∧ (n : Int) ∣ delta * b))) ∧
    (∀ (n : Nat) (delta phi : Int),
      1 ≤ n → (delta = 0 ∨ delta = 1) →
      (IsAbelianMod n (InNormalizer n delta phi) ↔
        (n = 1 ∨ (n = 2 ∧ (delta = 0 ∨ (2 : Int) ∣ phi))))) ∧
    (IsAbelianMod 2 (InNormalizer 2 0 1) ∧
     IsAbelianMod 2 (InNormalizer 2 1 2) ∧
     ¬ IsAbelianMod 2 (InNormalizer 2 1 1)) := by
  sorry

end OMA.S_mo_322010
