import Mathlib.Data.List.Basic

/-!
# Stable Cohomology Ring of SL_n(Z) as an Exterior Hopf Algebra (MO 95088)

By Borel's theorem (1974), the stable real cohomology ring
`V = lim_{n -> ∞} H*(SL(n, Z); R)` is a graded-commutative exterior algebra
generated in odd degrees (`5, 9, 13, ...` for `SL(Z)` via the compact dual `SU/SO`,
and `3, 5, 7, ...` for `SU` / `SL(O_K)` of an imaginary quadratic field).
From the algebraic topology viewpoint (Quillen's plus construction `BSL(Z)^+`
as an infinite loop space, Milnor-Moore / Cartan-Serre structure theorem),
`V` is a connected graded-commutative exterior Hopf algebra whose primitive
elements correspond precisely to the rational homotopy / K-theory generators.

We formalize the exterior Hopf algebra on odd-degree generators over `Z`
with basis indexed by strictly sorted finite lists of generator degrees:
1. Exterior wedge multiplication preserves strict sortedness, adds length and
   cohomological degree, is graded-commutative with Koszul sign `(-1)^(deg I * deg J)`,
   and satisfies the alternating / nilpotency law `e_I ∧ e_I = 0` for `I ≠ []`.
2. Exterior multiplication is associative with unit `[]`.
3. The dual Hopf comultiplication `Δ` is coassociative, and an element `v` is
   primitive (`Δ(v) = v ⊗ 1 + 1 ⊗ v`) if and only if `v` is supported purely
   on single-generator classes (`|I| = 1`).
4. The exterior Poincaré series `∏ (1 + t^d)` yields the exact low-degree stable
   Betti numbers for both the Borel `SL(Z)` spectrum (`d ≡ 1 mod 4`, `d ≥ 5`)
   and the `SU` odd-degree spectrum (`d ≥ 3` odd).
-/

namespace OMA.S_mo_95088

/-- A list of natural numbers is strictly increasing. -/
def StrictlySorted : List Nat → Prop
  | [] => True
  | [_] => True
  | a :: b :: t => a < b ∧ StrictlySorted (b :: t)

/-- Total cohomological degree of a basis monomial `x_{d_1} ∧ ... ∧ x_{d_r}`. -/
def totalDeg : List Nat → Nat
  | [] => 0
  | a :: t => a + totalDeg t

/-- Every generator degree in `I` is odd. -/
def AllOdd (I : List Nat) : Prop :=
  ∀ d, d ∈ I → d % 2 = 1

/-- Exterior wedge multiplication of two strictly sorted basis monomials,
    returning `none` when they share a generator and `some (sign, merged)` otherwise. -/
def extMulBasis : List Nat → List Nat → Option (Int × List Nat)
  | [], J => some (1, J)
  | a :: I', [] => some (1, a :: I')
  | a :: I', b :: J' =>
    if a < b then
      match extMulBasis I' (b :: J') with
      | none => none
      | some (s, K) => some (s, a :: K)
    else if b < a then
      match extMulBasis (a :: I') J' with
      | none => none
      | some (s, K) =>
        some (if (a :: I').length % 2 = 0 then s else -s, b :: K)
    else
      none

/-- Left-lifted exterior multiplication on `Option (Int × List Nat)`. -/
def extMulOpt (x : Option (Int × List Nat)) (K : List Nat) : Option (Int × List Nat) :=
  match x with
  | none => none
  | some (s1, IJ) =>
    match extMulBasis IJ K with
    | none => none
    | some (s2, IJK) => some (s1 * s2, IJK)

/-- Right-lifted exterior multiplication on `Option (Int × List Nat)`. -/
def extMulOptR (I : List Nat) (y : Option (Int × List Nat)) : Option (Int × List Nat) :=
  match y with
  | none => none
  | some (s2, JK) =>
    match extMulBasis I JK with
    | none => none
    | some (s1, IJK) => some (s1 * s2, IJK)

/-- Coefficient of `e_A ⊗ e_B` in the exterior Hopf comultiplication `Δ(v)`. -/
def coprodCoeff (v : List Nat → Int) (A B : List Nat) : Int :=
  match extMulBasis A B with
  | none => 0
  | some (s, K) => s * v K

/-- An element `v` of the exterior Hopf algebra is primitive (`Δ(v) = v ⊗ 1 + 1 ⊗ v`). -/
def IsPrimitive (v : List Nat → Int) : Prop :=
  v [] = 0 ∧
  ∀ A B : List Nat, StrictlySorted A → StrictlySorted B →
    A ≠ [] → B ≠ [] → coprodCoeff v A B = 0

/-- Count of subsets of `ds` whose elements sum to `k` (coefficient of `t^k` in `∏_{d ∈ ds} (1 + t^d)`). -/
def subsetSumCount : List Nat → Nat → Nat
  | [], 0 => 1
  | [], _ + 1 => 0
  | d :: ds, k => subsetSumCount ds k + if d ≤ k then subsetSumCount ds (k - d) else 0

/-- Borel `SL(Z)` generator degrees `d ≡ 1 (mod 4)` with `5 ≤ d ≤ k`. -/
def borelGens (k : Nat) : List Nat :=
  (List.range (k + 1)).filter (fun d => 5 ≤ d && d % 4 == 1)

/-- `SU` odd generator degrees `d ≥ 3` with `d ≤ k`. -/
def oddGens3 (k : Nat) : List Nat :=
  (List.range (k + 1)).filter (fun d => 3 ≤ d && d % 2 == 1)

/-- Stable Betti number `dim H^k(SL(Z); R)` from Borel's exterior algebra `Λ(x_5, x_9, x_13, ...)`. -/
def borelBetti (k : Nat) : Nat :=
  subsetSumCount (borelGens k) k

/-- Stable Betti number `dim H^k(SU; R)` from `Λ(x_3, x_5, x_7, ...)`. -/
def suBetti (k : Nat) : Nat :=
  subsetSumCount (oddGens3 k) k

theorem main :
    (∀ I J : List Nat, StrictlySorted I → StrictlySorted J →
      (∀ s K, extMulBasis I J = some (s, K) →
        StrictlySorted K ∧
        K.length = I.length + J.length ∧
        totalDeg K = totalDeg I + totalDeg J ∧
        (s = 1 ∨ s = -1)) ∧
      (extMulBasis I J = none ↔ extMulBasis J I = none) ∧
      (AllOdd I → AllOdd J → ∀ s K, extMulBasis I J = some (s, K) →
        extMulBasis J I = some (if (totalDeg I * totalDeg J) % 2 = 0 then s else -s, K)) ∧
      (I ≠ [] → extMulBasis I I = none)) ∧
    (∀ I J K : List Nat, StrictlySorted I → StrictlySorted J → StrictlySorted K →
      extMulBasis [] I = some (1, I) ∧
      extMulBasis I [] = some (1, I) ∧
      extMulOpt (extMulBasis I J) K = extMulOptR I (extMulBasis J K)) ∧
    ((∀ v : List Nat → Int,
        IsPrimitive v ↔ ∀ I : List Nat, StrictlySorted I → I.length ≠ 1 → v I = 0) ∧
      (∀ (v : List Nat → Int) (A B C : List Nat),
        StrictlySorted A → StrictlySorted B → StrictlySorted C →
        (match extMulBasis A B with
         | none => 0
         | some (s, AB) => s * coprodCoeff v AB C) =
        (match extMulBasis B C with
         | none => 0
         | some (s, BC) => s * coprodCoeff v A BC))) ∧
    ((borelBetti 0, borelBetti 1, borelBetti 2, borelBetti 3, borelBetti 4,
      borelBetti 5, borelBetti 6, borelBetti 7, borelBetti 8, borelBetti 9,
      borelBetti 10, borelBetti 11, borelBetti 12, borelBetti 13, borelBetti 14) =
      (1, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 1) ∧
     (suBetti 0, suBetti 1, suBetti 2, suBetti 3, suBetti 4, suBetti 5,
      suBetti 6, suBetti 7, suBetti 8, suBetti 9, suBetti 10, suBetti 11, suBetti 12) =
      (1, 0, 0, 1, 0, 1, 0, 1, 1, 1, 1, 1, 2)) := by
  sorry

end OMA.S_mo_95088
