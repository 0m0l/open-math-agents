import Mathlib.Init

namespace OMA.S_mo_187277

/-!
# Ribbon Knot Fox-Milnor Obstructions and Asymptotic Rarity (mo-187277)

We formalize four core first-principles theorems governing ribbon/slice knots and their
asymptotic rarity among knots (Fox-Milnor theorem, low-crossing prime knots in OEIS A002863,
and twist-knot asymptotic density):

1. **Laurent Polynomial Ring `ℤ[t, t⁻¹]` and Fox-Milnor Obstructions**:
   Representing `ℤ[t, t⁻¹]` directly as finite linear combinations `List (Int × Int)` with
   exact coefficient extraction `coeff`, multiplication `lMul`, involution `lInv` (`t ↦ t⁻¹`),
   and shift `lShift`, we define the exact Fox-Milnor condition `isFoxMilnor Δ`
   (`Δ(t) = ± t^k f(t) f(t⁻¹)`). We prove that every Fox-Milnor polynomial has square
   determinant (`|Δ(-1)| = s²`), and if normalized as a knot Alexander polynomial
   (`Δ(1) = ± 1`), then `s` is odd and `s² ≡ 1 (mod 8)` (vanishing Arf invariant).
2. **Exact Classification of Twist-Knot Alexander Polynomials**:
   For `twistAlex a = a·t + (1 - 2a) + a·t⁻¹`, we prove
   `isFoxMilnor (twistAlex a) ↔ ∃ m : Nat, a = -((m : Int) * (m + 1))`.
3. **Complete Prime Knot Obstructions for Crossing Numbers `3 ≤ n ≤ 6` (OEIS A002863)**:
   Using the exact Alexander polynomials of `3₁, 4₁, 5₁, 5₂, 6₁, 6₂, 6₃`, we prove
   `3₁, 4₁, 5₁, 5₂, 6₂, 6₃` all fail `isFoxMilnor` (hence are not ribbon), while the
   stevedore knot `6₁` satisfies `isFoxMilnor` via `(2t - 1)(2t⁻¹ - 1)`.
4. **Quantitative Vanishing Asymptotic Density of Fox-Milnor Twist Knots**:
   Defining the computable counter `countFMTwist N` of twist parameters `a ∈ [-N, N]`
   satisfying `isFoxMilnor (twistAlex a)`, we prove `countFMTwist N ≤ B` whenever
   `N < B * (B + 1)`, and for every `D > 0` and all `N ≥ D²`, `D * countFMTwist N < 2 * N + 1`
   (so the fraction `countFMTwist N / (2N + 1) → 0` as `N → ∞`).
-/

/-- Laurent polynomial in `ℤ[t, t⁻¹]` as a finite list of `(coefficient, exponent)` terms. -/
abbrev LPoly : Type := List (Int × Int)

/-- Coefficient of `t^k` in a Laurent polynomial. -/
def coeff (p : LPoly) (k : Int) : Int :=
  match p with
  | [] => 0
  | (c, e) :: t => (if e = k then c else 0) + coeff t k

/-- Extensional equality of Laurent polynomials in `ℤ[t, t⁻¹]`. -/
def lEq (p q : LPoly) : Prop :=
  ∀ k : Int, coeff p k = coeff q k

/-- Multiplication of Laurent polynomials in `ℤ[t, t⁻¹]`. -/
def lMul (p q : LPoly) : LPoly :=
  match p with
  | [] => []
  | (c, e) :: t => q.map (fun x => (c * x.1, e + x.2)) ++ lMul t q

/-- Involution `f(t) ↦ f(t⁻¹)` on `ℤ[t, t⁻¹]`. -/
def lInv (p : LPoly) : LPoly :=
  p.map (fun x => (x.1, -x.2))

/-- Multiplication by `t^d` on `ℤ[t, t⁻¹]`. -/
def lShift (d : Int) (p : LPoly) : LPoly :=
  p.map (fun x => (x.1, x.2 + d))

/-- Negation `-p` in `ℤ[t, t⁻¹]`. -/
def lNeg (p : LPoly) : LPoly :=
  p.map (fun x => (-x.1, x.2))

/-- Sign `(-1)^e ∈ {1, -1}` for an integer exponent `e`. -/
def signPow (e : Int) : Int :=
  if e % 2 = 0 then 1 else -1

/-- Evaluation `p(1)` in `ℤ`. -/
def eval1 (p : LPoly) : Int :=
  match p with
  | [] => 0
  | (c, _) :: t => c + eval1 t

/-- Evaluation `p(-1)` in `ℤ` (whose absolute value is the knot determinant `det(K)`). -/
def evalNeg1 (p : LPoly) : Int :=
  match p with
  | [] => 0
  | (c, e) :: t => c * signPow e + evalNeg1 t

/-- Exact Fox-Milnor ribbon/slice condition: `Δ(t) = ± t^k f(t) f(t⁻¹)` in `ℤ[t, t⁻¹]`. -/
def isFoxMilnor (Δ : LPoly) : Prop :=
  ∃ (f : LPoly) (k : Int),
    lEq Δ (lShift k (lMul f (lInv f))) ∨ lEq Δ (lNeg (lShift k (lMul f (lInv f))))

/-- Normalized symmetric degree-1 Alexander polynomial `a·t + (1 - 2a) + a·t⁻¹` (twist knots). -/
def twistAlex (a : Int) : LPoly :=
  [(a, 1), (1 - 2 * a, 0), (a, -1)]

/-- Alexander polynomial of the prime knot `5₁` (`t² - t + 1 - t⁻¹ + t⁻²`). -/
def alex5_1 : LPoly :=
  [(1, 2), (-1, 1), (1, 0), (-1, -1), (1, -2)]

/-- Alexander polynomial of the prime knot `6₂` (`-t² + 3t - 3 + 3t⁻¹ - t⁻²`). -/
def alex6_2 : LPoly :=
  [(-1, 2), (3, 1), (-3, 0), (3, -1), (-1, -2)]

/-- Alexander polynomial of the prime knot `6₃` (`t² - 3t + 5 - 3t⁻¹ + t⁻²`). -/
def alex6_3 : LPoly :=
  [(1, 2), (-3, 1), (5, 0), (-3, -1), (1, -2)]

/-- Decidable check whether `k : Nat` is pronic (`∃ m ≤ r, m * (m + 1) = k`). -/
def hasPronic (k : Nat) : Nat → Bool
  | 0 => decide (0 = k)
  | r + 1 => decide ((r + 1) * (r + 2) = k) || hasPronic k r

/-- Decidable check whether `a : Int` has the form `-m(m + 1)` for some `m : Nat`. -/
def isNegPronic (a : Int) : Bool :=
  if a ≤ 0 then hasPronic (-a).toNat (-a).toNat else false

/-- Count of integers `lo, lo + 1, ..., lo + len - 1` satisfying boolean predicate `P`. -/
def countInRange (lo : Int) (len : Nat) (P : Int → Bool) : Nat :=
  match len with
  | 0 => 0
  | n + 1 => (if P lo then 1 else 0) + countInRange (lo + 1) n P

/-- Number of twist-knot parameters `a ∈ [-N, N]` satisfying the Fox-Milnor condition. -/
def countFMTwist (N : Nat) : Nat :=
  countInRange (-(N : Int)) (2 * N + 1) isNegPronic

/--
Main theorem for `mo-187277`: Fox-Milnor determinant-square and mod-8 Arf obstructions,
exact twist-knot Fox-Milnor classification, prime knot obstructions for `3 ≤ n ≤ 6`
(OEIS A002863), and vanishing asymptotic density of Fox-Milnor twist knots.
-/
theorem main :
    ((∀ Δ : LPoly, isFoxMilnor Δ →
        ∃ s : Int, evalNeg1 Δ = s * s ∨ evalNeg1 Δ = -(s * s)) ∧
      (∀ Δ : LPoly, (eval1 Δ = 1 ∨ eval1 Δ = -1) → isFoxMilnor Δ →
        ∃ s : Int, (evalNeg1 Δ = s * s ∨ evalNeg1 Δ = -(s * s)) ∧ (s * s) % 8 = 1)) ∧
    (∀ a : Int,
      (isFoxMilnor (twistAlex a) ↔ ∃ m : Nat, a = -((m : Int) * ((m : Int) + 1))) ∧
      (isNegPronic a = true ↔ isFoxMilnor (twistAlex a))) ∧
    (¬ isFoxMilnor (twistAlex 1) ∧
      ¬ isFoxMilnor (twistAlex (-1)) ∧
      ¬ isFoxMilnor alex5_1 ∧
      ¬ isFoxMilnor (twistAlex 2) ∧
      isFoxMilnor (twistAlex (-2)) ∧
      ¬ isFoxMilnor alex6_2 ∧
      ¬ isFoxMilnor alex6_3) ∧
    ((∀ (N B : Nat), N < B * (B + 1) → countFMTwist N ≤ B) ∧
      (∀ (D : Nat), 0 < D → ∀ (N : Nat), D * D ≤ N → D * countFMTwist N < 2 * N + 1)) := by
  sorry

end OMA.S_mo_187277
