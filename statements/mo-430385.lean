import Mathlib.Init

namespace OMA.S_mo_430385

/-!
# Ogg's Moonshine Classification Extended to Genus 1 (`mo-430385`)

For a prime `p`, let `X_0(p)^+ = \Gamma_0(p)^+ \backslash \mathbb{H}^*` be the quotient of the
modular curve `X_0(p)` by the Atkin-Lehner involution `w_p`.

Ogg (1974) proved that `g(X_0(p)^+) = 0` if and only if `p` belongs to the 15 supersingular
primes `{2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 41, 47, 59, 71}`, which are precisely the
prime divisors of the order of the Monster sporadic simple group `|M|`.

This file formalizes from first principles (over `Mathlib.Init` only):
1. Concrete `2 x 2` integer matrices, the Hecke congruence subgroup `\Gamma_0(p) \subset SL_2(\mathbb{Z})`,
   and the Atkin-Lehner normalizer matrix `W_p = [[0, -1], [p, 0]]` with `W_p^2 = -p I` and
   `W_p \Gamma_0(p) W_p^{-1} = \Gamma_0(p)`.
2. Concrete primitive reduced positive definite binary quadratic forms of negative discriminant
   `-D`, the exact class number `classNumber D = h(-D)`, and the exact Riemann-Hurwitz genus
   formulas for `X_0(p)` and `X_0(p)^+ = X_0(p) / <w_p>`.
3. Complete classification of all primes with `g(X_0(p)^+) = 0` (the 15 Monster primes) and all
   primes with `g(X_0(p)^+) = 1` (the exact finite list of 9 primes
   `{37, 43, 53, 61, 79, 83, 89, 101, 131}`), together with the universal bound
   `g(X_0(p)^+) >= 2` for every prime `p > 131`, showing the list is finite and disjoint from
   the prime divisors of `|M|`.
-/

-- ============================================================================
-- Section 1: Primality, Integer Matrices, \Gamma_0(p), and Atkin-Lehner W_p
-- ============================================================================

/-- Elementary primality predicate on natural numbers. -/
def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

/-- A `2 x 2` integer matrix `[[a, b], [c, d]]`. -/
structure Mat2 where
  a : Int
  b : Int
  c : Int
  d : Int
  deriving DecidableEq

/-- Matrix multiplication for `2 x 2` integer matrices. -/
def matMul (M N : Mat2) : Mat2 :=
  ⟨M.a * N.a + M.b * N.c, M.a * N.b + M.b * N.d,
   M.c * N.a + M.d * N.c, M.c * N.b + M.d * N.d⟩

/-- Scalar multiplication on `2 x 2` integer matrices. -/
def matSmul (s : Int) (M : Mat2) : Mat2 :=
  ⟨s * M.a, s * M.b, s * M.c, s * M.d⟩

/-- The `2 x 2` identity matrix. -/
def matId : Mat2 := ⟨1, 0, 0, 1⟩

/-- Determinant of a `2 x 2` integer matrix. -/
def matDet (M : Mat2) : Int := M.a * M.d - M.b * M.c

/-- Classical adjugate `[[d, -b], [-c, a]]` (equals `M^{-1}` when `det M = 1`). -/
def matAdj (M : Mat2) : Mat2 := ⟨M.d, -M.b, -M.c, M.a⟩

/-- Membership in the Hecke congruence subgroup `\Gamma_0(p) \subset SL_2(\mathbb{Z})`. -/
def InGamma0 (p : Nat) (M : Mat2) : Prop :=
  matDet M = 1 ∧ (p : Int) ∣ M.c

/-- The Atkin-Lehner normalizer matrix `W_p = [[0, -1], [p, 0]]`. -/
def atkinLehner (p : Nat) : Mat2 := ⟨0, -1, (p : Int), 0⟩

-- ============================================================================
-- Section 2: Primitive Reduced Positive Definite Binary Quadratic Forms
-- ============================================================================

/-- Predicate that `(a, b, c)` is a primitive reduced positive definite binary quadratic
    form `a x^2 + b x y + c y^2` of discriminant `b^2 - 4 a c = -D`. -/
def IsReducedForm (D : Nat) (a : Nat) (b : Int) (c : Nat) : Prop :=
  0 < a ∧
  b * b + (D : Int) = 4 * (a : Int) * (c : Int) ∧
  -(a : Int) < b ∧ b ≤ (a : Int) ∧
  a ≤ c ∧
  (a = c → 0 ≤ b) ∧
  Nat.gcd a (Nat.gcd b.natAbs c) = 1

/-- Boolean test for whether `(a, b)` yields a primitive reduced form of discriminant `-D`. -/
def isReducedPairBool (D a : Nat) (b : Int) : Bool :=
  if a = 0 then false
  else
    let num : Int := b * b + (D : Int)
    let den : Int := 4 * (a : Int)
    if num % den ≠ 0 then false
    else
      let c : Nat := (num / den).toNat
      decide (-(a : Int) < b) &&
      decide (b ≤ (a : Int)) &&
      decide (a ≤ c) &&
      decide (a ≠ c ∨ 0 ≤ b) &&
      decide (Nat.gcd a (Nat.gcd b.natAbs c) = 1)

/-- Count of `b` in `(-a, a]` giving a primitive reduced form of discriminant `-D` with leading `a`. -/
def reducedCountForA (D a : Nat) : Nat :=
  ((List.range (2 * a)).filter (fun j : Nat =>
    let b : Int := Int.ofNat j + 1 - Int.ofNat a
    isReducedPairBool D a b)).length

/-- Exact class number `h(-D)`: the number of primitive reduced positive definite binary
    quadratic forms of discriminant `-D` (summing over `1 <= a <= floor(sqrt(D / 3))`). -/
def classNumber (D : Nat) : Nat :=
  let maxA := Nat.sqrt (D / 3)
  ((List.range maxA).map (fun i => reducedCountForA D (i + 1))).foldl (· + ·) 0

-- ============================================================================
-- Section 3: Genus of `X_0(p)` and `X_0(p)^+ = \Gamma_0(p)^+ \backslash \mathbb{H}^*`
-- ============================================================================

/-- Number of elliptic points of order 2 on `X_0(p)` for prime `p >= 5`: `1 + (-1 / p)`. -/
def nu2 (p : Nat) : Nat :=
  if p % 4 = 1 then 2 else 0

/-- Number of elliptic points of order 3 on `X_0(p)` for prime `p >= 5`: `1 + (-3 / p)`. -/
def nu3 (p : Nat) : Nat :=
  if p % 3 = 1 then 2 else 0

/-- Genus of the modular curve `X_0(p)` for prime `p`.
    For `p >= 5`, `12 * genusX0 p = (p + 1) - 3 * nu2 p - 4 * nu3 p`. -/
def genusX0 (p : Nat) : Nat :=
  if p ≤ 3 then 0
  else ((p + 1) - 3 * nu2 p - 4 * nu3 p) / 12

/-- Number of fixed points of the Atkin-Lehner involution `w_p` on `X_0(p)` (Ogg 1974):
    - `2` for `p in {2, 3}`,
    - `h(-4p)` for `p = 1 (mod 4)`,
    - `h(-4p) + h(-p)` for `p = 3 (mod 4)`, `p > 3`. -/
def fixedPointsWp (p : Nat) : Nat :=
  if p ≤ 3 then 2
  else if p % 4 = 1 then classNumber (4 * p)
  else classNumber (4 * p) + classNumber p

/-- Genus of the quotient curve `X_0(p)^+ = \Gamma_0(p)^+ \backslash \mathbb{H}^*` via
    Riemann-Hurwitz for the degree-2 cover `X_0(p) -> X_0(p)^+`:
    `2 * g(X_0(p)) - 2 = 2 * (2 * g(X_0(p)^+) - 2) + F(p)`, i.e.
    `g(X_0(p)^+) = (2 * g(X_0(p)) + 2 - F(p)) / 4`. -/
def genusX0Plus (p : Nat) : Nat :=
  if p ≤ 3 then 0
  else (2 * genusX0 p + 2 - fixedPointsWp p) / 4

-- ============================================================================
-- Section 4: Ogg's 15 Monster Primes & The 9 Genus-1 Primes
-- ============================================================================

/-- Ogg's 15 supersingular primes (the prime divisors of the Monster group order). -/
def oggGenus0Primes : List Nat :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 41, 47, 59, 71]

/-- The complete list of 9 primes `p` for which `X_0(p)^+` has genus 1. -/
def genus1Primes : List Nat :=
  [37, 43, 53, 61, 79, 83, 89, 101, 131]

/-- Exact order of the Monster sporadic simple group `|M|`. -/
def monsterOrder : Nat :=
  2^46 * 3^20 * 5^9 * 7^6 * 11^2 * 13^3 * 17 * 19 * 23 * 29 * 31 * 41 * 47 * 59 * 71

-- ============================================================================
-- Section 5: Main Theorem
-- ============================================================================

/-- Complete first-principles formalization of Ogg's Moonshine genus-0 classification
    and its exact extension to genus-1 modular curves `X_0(p)^+` (`mo-430385`):
    1. `\Gamma_0(p)` is a subgroup of `SL_2(\mathbb{Z})`, and `W_p` satisfies `W_p^2 = -p I`
       and normalizes `\Gamma_0(p)`.
    2. Exact Riemann-Hurwitz genus identity for `X_0(p)` for every prime `p >= 5`, and exact
       Atkin-Lehner double-cover Riemann-Hurwitz identity for every prime `5 <= p <= 131`.
    3. Every primitive reduced form of discriminant `-D` has `1 <= a <= floor(sqrt(D / 3))`
       and is counted by `isReducedPairBool D a b`.
    4. Ogg's Genus-0 Theorem: for every prime `p`,
       `genusX0Plus p = 0 <-> p ∈ oggGenus0Primes <-> p ∣ monsterOrder`.
    5. Complete Genus-1 Classification (`mo-430385`): for every prime `p`,
       `genusX0Plus p = 1 <-> p ∈ genus1Primes` (the exact finite list of 9 primes
       `{37, 43, 53, 61, 79, 83, 89, 101, 131}`); every prime `p > 131` satisfies
       `genusX0Plus p >= 2`; and no genus-1 prime divides `monsterOrder`. -/
theorem main :
    -- Part 1: \Gamma_0(p) is a group normalized by the Atkin-Lehner involution W_p
    (∀ (p : Nat),
      InGamma0 p matId ∧
      (∀ M N : Mat2, InGamma0 p M → InGamma0 p N → InGamma0 p (matMul M N)) ∧
      (∀ M : Mat2, InGamma0 p M → InGamma0 p (matAdj M) ∧ matMul M (matAdj M) = matId) ∧
      matMul (atkinLehner p) (atkinLehner p) = matSmul (-(p : Int)) matId ∧
      (∀ M : Mat2, InGamma0 p M →
        ∃ M' : Mat2, InGamma0 p M' ∧
          matMul (matMul (atkinLehner p) M) (matAdj (atkinLehner p)) = matSmul (p : Int) M')) ∧
    -- Part 2: Exact Riemann-Hurwitz identities for X_0(p) and X_0(p)^+
    ((∀ p : Nat, IsPrime p → 5 ≤ p →
        12 * genusX0 p + 3 * nu2 p + 4 * nu3 p = p + 1) ∧
     (∀ p : Nat, IsPrime p → 5 ≤ p → p ≤ 131 →
        4 * genusX0Plus p + fixedPointsWp p = 2 * genusX0 p + 2)) ∧
    -- Part 3: Soundness & completeness of the reduced-form predicate for classNumber
    (∀ (D a : Nat) (b : Int) (c : Nat),
      IsReducedForm D a b c →
        1 ≤ a ∧ a ≤ Nat.sqrt (D / 3) ∧ isReducedPairBool D a b = true) ∧
    -- Part 4: Ogg's Genus-0 Classification & Monster Group Order Correspondence
    ((∀ p : Nat, IsPrime p → (genusX0Plus p = 0 ↔ p ∈ oggGenus0Primes)) ∧
     (∀ p : Nat, IsPrime p → (p ∣ monsterOrder ↔ p ∈ oggGenus0Primes))) ∧
    -- Part 5: Complete Genus-1 Classification (Exact Finite List of 9 Primes, Disjoint from |M|)
    ((∀ p : Nat, IsPrime p → (genusX0Plus p = 1 ↔ p ∈ genus1Primes)) ∧
     (∀ p : Nat, IsPrime p → 131 < p → 2 ≤ genusX0Plus p) ∧
     (∀ p : Nat, p ∈ genus1Primes → IsPrime p ∧ ¬ (p ∣ monsterOrder)) ∧
     genus1Primes.length = 9) := by
  sorry

end OMA.S_mo_430385
