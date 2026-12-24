import Mathlib.Algebra.Group.Defs

/-!
# Problem mo-468894: Representability of the Moduli Problem of Elliptic Curves with Complex Multiplication

For a fixed imaginary quadratic order `O_D` of negative discriminant `D < 0` (`D ≡ 0, 1 mod 4`),
the moduli problem of elliptic curves with normalized complex multiplication by `O_D` and
level structure is governed by four structural facts formalized below:

1. **Unit group classification and Serre level-`N` rigidity**:
   The unit group `O_D^×` has order 6 (`D = -3`), 4 (`D = -4`), or 2 (`D < -4`).
   Without level structure (`N = 1`) or with full level-2 structure (`N = 2`), the involution
   `[-1] ∈ O_D^×` acts trivially on `E[N]`, so the moduli problem is not rigid (only a stack,
   not representable by a scheme). For every `N ≥ 3`, full level-`N` structure (`Γ(N)`) is
   strictly rigid for every imaginary quadratic order `O_D` (`u ≡ 1 mod N O_D → u = 1`).
   For `Γ_1(N)` (fixing a single `N`-torsion point of exact order `N`), rigidity holds for all
   `N ≥ 4` and all `D < 0`, while `Γ_1(3)` fails rigidity precisely at `D = -3`.

2. **Zero-dimensionality via Gauss reduction and exact class numbers `h(D)`**:
   Every primitive positive-definite reduced binary quadratic form `(a, b, c)` of discriminant
   `D < 0` satisfies `3 a^2 ≤ -D`, yielding finiteness of the class group `Cl(O_D)` and exact
   class numbers `h(D)` (including all 9 Heegner class-number-1 discriminants, class-number-2
   discriminants, and class-number-3 discriminant `D = -23`).

3. **Explicit universal CM elliptic curves over the zero-dimensional moduli scheme**:
   Explicit nonsingular short Weierstrass models `E_{-4}: y^2 = x^3 - x` (`j = 1728`),
   `E_{-3}: y^2 = x^3 + 1` (`j = 0`), and `E_{-7}: y^2 = x^3 - 35x - 98` (`j = -3375`),
   together with normalized algebraic CM endomorphisms `[i](x, y) = (-x, i y)` on `E_{-4}`
   and `[ζ_3](x, y) = (ζ_3 x, y)` on `E_{-3}` over any commutative ring with the corresponding
   roots of unity, plus the explicit geometric 3-torsion inflection point `P = (0, 1)` on `E_{-3}`
   fixed by `[ζ_3]` witnessing non-rigidity of `Γ_1(3)`.

4. **Free-action divisibility and geometric degree of the rigidified CM moduli scheme**:
   Any free action of a finite group `G` on a finite set `X` satisfies `|G| ∣ |X|`, yielding
   exact geometric fiber degrees `h(D) * |GL_2(Z/3Z)| / |O_D^×|` for `M_CM(O_D, Γ(3))`.
-/

namespace OMA.S_mo_468894

-- ============================================================================
-- Part 1: Imaginary Quadratic Orders, Units, and Level-N Rigidity
-- ============================================================================

/-- Valid negative discriminant of an imaginary quadratic order: `D < 0` and `D ≡ 0, 1 (mod 4)`. -/
def IsNegDisc (D : Int) : Prop :=
  D < 0 ∧ (D % 4 = 0 ∨ D % 4 = 1)

/-- Trace of the canonical generator `ω_D` of `O_D = Z[ω_D]`. -/
def discTrace (D : Int) : Int :=
  if D % 4 = 0 then 0 else 1

/-- Norm of the canonical generator `ω_D` of `O_D = Z[ω_D]`. -/
def discNorm (D : Int) : Int :=
  if D % 4 = 0 then (-D) / 4 else (1 - D) / 4

/-- Norm `N_D(x + y ω_D) = x^2 + t x y + n y^2` in `O_D`. -/
def qNorm (D : Int) (u : Int × Int) : Int :=
  u.1 * u.1 + discTrace D * u.1 * u.2 + discNorm D * u.2 * u.2

/-- Multiplication in `O_D = Z[ω_D]` where `ω_D^2 = t ω_D - n`. -/
def qMul (D : Int) (u v : Int × Int) : Int × Int :=
  (u.1 * v.1 - discNorm D * u.2 * v.2,
   u.1 * v.2 + u.2 * v.1 + discTrace D * u.2 * v.2)

/-- Conjugation in `O_D`: `conj(x + y ω_D) = (x + t y) - y ω_D`. -/
def qConj (D : Int) (u : Int × Int) : Int × Int :=
  (u.1 + discTrace D * u.2, -u.2)

/-- An element `u ∈ O_D` is a unit iff its norm is 1 (equivalently `u * conj(u) = 1`). -/
def IsQuadUnit (D : Int) (u : Int × Int) : Prop :=
  qNorm D u = 1

/-- Congruence modulo `N O_D` in `O_D = Z ⊕ Z ω_D`. -/
def qCongrMod (N : Nat) (u v : Int × Int) : Prop :=
  (N : Int) ∣ (u.1 - v.1) ∧ (N : Int) ∣ (u.2 - v.2)

/-- Scalar multiplication by a natural number `k` in `O_D`. -/
def qScale (k : Nat) (v : Int × Int) : Int × Int :=
  ((k : Int) * v.1, (k : Int) * v.2)

/-- Exact additive order `N` of `v ∈ O_D / N O_D`: no `1 ≤ k < N` kills `v` modulo `N O_D`. -/
def HasExactOrderMod (N : Nat) (v : Int × Int) : Prop :=
  1 ≤ N ∧ ∀ k : Nat, 1 ≤ k → k < N → ¬ qCongrMod N (qScale k v) (0, 0)

-- ============================================================================
-- Part 2: Positive-Definite Binary Quadratic Forms and Class Numbers h(D)
-- ============================================================================

/-- Pure structurally recursive Euclidean GCD on `Nat`. -/
def natGcdGo : Nat → Nat → Nat → Nat
  | 0, a, _ => a
  | fuel + 1, a, b =>
    if b = 0 then a else natGcdGo fuel b (a % b)

/-- Pure structurally recursive GCD on `Nat`. -/
def natGcd (a b : Nat) : Nat :=
  natGcdGo (a + b + 1) a b

/-- Pure structurally recursive integer square root on `Nat`. -/
def natSqrtGo (n : Nat) : Nat → Nat → Nat
  | 0, k => k
  | fuel + 1, k =>
    if (k + 1) * (k + 1) ≤ n then natSqrtGo n fuel (k + 1) else k

/-- Floor integer square root on `Nat`. -/
def natSqrt (n : Nat) : Nat :=
  natSqrtGo n n 0

/-- A primitive positive-definite reduced binary quadratic form `(a, b, c)` of discriminant `D`. -/
def IsReducedForm (D a b c : Int) : Prop :=
  0 < a ∧ a ≤ c ∧ -a < b ∧ b ≤ a ∧ (a = c → 0 ≤ b) ∧
  b * b - 4 * a * c = D ∧
  natGcd a.natAbs (natGcd b.natAbs c.natAbs) = 1

/-- Count of primitive reduced forms of discriminant `-dPos` for a fixed `a ≥ 1`. -/
def countReducedForA (dPos a : Nat) : Nat :=
  let fourA := 4 * a
  let rec go (idx acc : Nat) : Nat :=
    match idx with
    | 0 => acc
    | idx' + 1 =>
      -- b ranges over -(a-1), ..., a as idx ranges over 1..2*a
      let bInt : Int := (idx : Int) - (a : Int)
      let bAbs : Nat := bInt.natAbs
      let num : Nat := bAbs * bAbs + dPos
      let addOne : Nat :=
        if num % fourA = 0 then
          let c := num / fourA
          if a ≤ c && (a != c || 0 ≤ bInt) && natGcd a (natGcd bAbs c) = 1 then 1 else 0
        else 0
      go idx' (acc + addOne)
  go (2 * a) 0

/-- Exact class number `h(-dPos)` computed by summing reduced forms over `1 ≤ a ≤ √(dPos / 3)`. -/
def classNumberNegDisc (dPos : Nat) : Nat :=
  let maxA := natSqrt (dPos / 3)
  let rec go (a acc : Nat) : Nat :=
    match a with
    | 0 => acc
    | a' + 1 => go a' (acc + countReducedForA dPos (a' + 1))
  go maxA 0

-- ============================================================================
-- Part 3: Explicit Universal CM Elliptic Curves over Commutative Rings
-- ============================================================================

/-- Minimal self-contained commutative ring with 1. -/
structure CommRingData where
  Carrier : Type
  zero : Carrier
  one : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  mul : Carrier → Carrier → Carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_neg : ∀ a, add a (neg a) = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  one_mul : ∀ a, mul one a = a
  mul_add : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)

/-- Short Weierstrass curve `y^2 = x^3 + A x + B` over a commutative ring `R`. -/
structure ShortWeierstrass (R : CommRingData) where
  A : R.Carrier
  B : R.Carrier

/-- Affine point predicate `y^2 = x^3 + A x + B` on a short Weierstrass curve. -/
def OnShortWeierstrass (R : CommRingData) (E : ShortWeierstrass R) (x y : R.Carrier) : Prop :=
  R.mul y y = R.add (R.add (R.mul (R.mul x x) x) (R.mul E.A x)) E.B

/-- Integer Weierstrass discriminant `Δ = -16 (4 A^3 + 27 B^2)`. -/
def weierstrassDiscInt (A B : Int) : Int :=
  -16 * (4 * A * A * A + 27 * B * B)

/-- Numerator `1728 * 4 * A^3` of the `j`-invariant of `y^2 = x^3 + A x + B`. -/
def weierstrassJNum (A : Int) : Int :=
  1728 * 4 * A * A * A

/-- Denominator `4 * A^3 + 27 * B^2` of the `j`-invariant of `y^2 = x^3 + A x + B`. -/
def weierstrassJDen (A B : Int) : Int :=
  4 * A * A * A + 27 * B * B

-- ============================================================================
-- Part 4: Finite Group Free Actions and Level-3 Moduli Fiber Degrees
-- ============================================================================

/-- Exact cardinality of `GL_2(Z / n Z)` counted over `Fin n × Fin n × Fin n × Fin n`. -/
def gl2Card (n : Nat) : Nat :=
  let rec goA (a acc : Nat) : Nat :=
    match a with
    | 0 => acc
    | a' + 1 =>
      let rec goB (b accB : Nat) : Nat :=
        match b with
        | 0 => accB
        | b' + 1 =>
          let rec goC (c accC : Nat) : Nat :=
            match c with
            | 0 => accC
            | c' + 1 =>
              let rec goD (d accD : Nat) : Nat :=
                match d with
                | 0 => accD
                | d' + 1 =>
                  let det : Int := (a' : Int) * (d' : Int) - (b' : Int) * (c' : Int)
                  let detMod : Nat := (det % (n : Int)).toNat
                  let ok : Nat := if natGcd detMod n = 1 then 1 else 0
                  goD d' (accD + ok)
              goC c' (goD n accC)
          goB b' (goC n accB)
      goA a' (goB n acc)
  goA n 0

-- ============================================================================
-- Main Theorem
-- ============================================================================

/--
Main theorem for `mo-468894`: complete structural characterization of the representability
of the CM elliptic curve moduli problem and its universal CM elliptic curves.
-/
theorem main :
    -- Part 1: Unit group classification and Serre level-N rigidity for all imaginary quadratic orders
    (∀ D : Int, IsNegDisc D →
      (∀ u v : Int × Int, qNorm D (qMul D u v) = qNorm D u * qNorm D v) ∧
      (∀ u : Int × Int, IsQuadUnit D u → qMul D u (qConj D u) = (1, 0)) ∧
      (D < -4 → ∀ u : Int × Int, IsQuadUnit D u ↔ (u = (1, 0) ∨ u = (-1, 0))) ∧
      (D = -4 → ∀ u : Int × Int, IsQuadUnit D u ↔
        (u = (1, 0) ∨ u = (-1, 0) ∨ u = (0, 1) ∨ u = (0, -1))) ∧
      (D = -3 → ∀ u : Int × Int, IsQuadUnit D u ↔
        (u = (1, 0) ∨ u = (-1, 0) ∨ u = (0, 1) ∨ u = (0, -1) ∨ u = (-1, 1) ∨ u = (1, -1))) ∧
      (∀ N : Nat, 3 ≤ N → ∀ u : Int × Int, IsQuadUnit D u → qCongrMod N u (1, 0) → u = (1, 0)) ∧
      (∃ u : Int × Int, IsQuadUnit D u ∧ u ≠ (1, 0) ∧ qCongrMod 2 u (1, 0)) ∧
      (∀ N : Nat, 4 ≤ N → ∀ u v : Int × Int, IsQuadUnit D u → u ≠ (1, 0) →
        qCongrMod N (qMul D u v) v → ¬ HasExactOrderMod N v)) ∧
    -- Sharp Γ_1(3) non-rigidity witness at D = -3
    (∃ u v : Int × Int, IsQuadUnit (-3) u ∧ u ≠ (1, 0) ∧
      qCongrMod 3 (qMul (-3) u v) v ∧ HasExactOrderMod 3 v) ∧
    -- Part 2: Universal Gauss reduction bound (0-dimensionality) and exact class numbers h(D)
    (∀ D a b c : Int, IsReducedForm D a b c → 3 * a * a ≤ -D) ∧
    (classNumberNegDisc 3 = 1 ∧ classNumberNegDisc 4 = 1 ∧ classNumberNegDisc 7 = 1 ∧
     classNumberNegDisc 8 = 1 ∧ classNumberNegDisc 11 = 1 ∧ classNumberNegDisc 19 = 1 ∧
     classNumberNegDisc 43 = 1 ∧ classNumberNegDisc 67 = 1 ∧ classNumberNegDisc 163 = 1 ∧
     classNumberNegDisc 15 = 2 ∧ classNumberNegDisc 20 = 2 ∧ classNumberNegDisc 24 = 2 ∧
     classNumberNegDisc 35 = 2 ∧ classNumberNegDisc 40 = 2 ∧ classNumberNegDisc 23 = 3) ∧
    -- Part 3: Explicit universal CM elliptic curves, normalized CM endomorphisms, and Γ_1(3) witness
    (weierstrassDiscInt (-1) 0 = 64 ∧ weierstrassJNum (-1) = 1728 * weierstrassJDen (-1) 0 ∧
     weierstrassDiscInt 0 1 = -432 ∧ weierstrassJNum 0 = 0 ∧
     weierstrassDiscInt (-35) (-98) = -1404928 ∧
     weierstrassJNum (-35) = (-3375) * weierstrassJDen (-35) (-98)) ∧
    (∀ (R : CommRingData) (i : R.Carrier), R.mul i i = R.neg R.one →
      let E4 : ShortWeierstrass R := ⟨R.neg R.one, R.zero⟩
      let phi : R.Carrier × R.Carrier → R.Carrier × R.Carrier := fun p => (R.neg p.1, R.mul i p.2)
      ∀ x y : R.Carrier, OnShortWeierstrass R E4 x y →
        OnShortWeierstrass R E4 (phi (x, y)).1 (phi (x, y)).2 ∧
        phi (phi (x, y)) = (x, R.neg y)) ∧
    (∀ (R : CommRingData) (z : R.Carrier), R.add (R.add (R.mul z z) z) R.one = R.zero →
      let E3 : ShortWeierstrass R := ⟨R.zero, R.one⟩
      let psi : R.Carrier × R.Carrier → R.Carrier × R.Carrier := fun p => (R.mul z p.1, p.2)
      (∀ x y : R.Carrier, OnShortWeierstrass R E3 x y →
        OnShortWeierstrass R E3 (psi (x, y)).1 (psi (x, y)).2 ∧
        psi (psi (psi (x, y))) = (x, y)) ∧
      (OnShortWeierstrass R E3 R.zero R.one ∧ psi (R.zero, R.one) = (R.zero, R.one))) ∧
    -- Part 4: Universal free-action divisibility and exact level-3 geometric fiber degrees
    (∀ (α β : Type) [DecidableEq α] [DecidableEq β]
      (G : List α) (e : α) (mul : α → α → α) (inv : α → α)
      (X : List β) (act : α → β → β),
      G.Nodup → e ∈ G →
      (∀ g ∈ G, ∀ h ∈ G, mul g h ∈ G) →
      (∀ g ∈ G, inv g ∈ G) →
      (∀ g ∈ G, ∀ h ∈ G, ∀ k ∈ G, mul (mul g h) k = mul g (mul h k)) →
      (∀ g ∈ G, mul e g = g) →
      (∀ g ∈ G, mul (inv g) g = e) →
      X.Nodup →
      (∀ g ∈ G, ∀ x ∈ X, act g x ∈ X) →
      (∀ x ∈ X, act e x = x) →
      (∀ g ∈ G, ∀ h ∈ G, ∀ x ∈ X, act (mul g h) x = act g (act h x)) →
      (∀ g ∈ G, ∀ x ∈ X, act g x = x → g = e) →
      G.length ∣ X.length) ∧
    (gl2Card 3 = 48 ∧
     classNumberNegDisc 3 * (gl2Card 3 / 6) = 8 ∧
     classNumberNegDisc 4 * (gl2Card 3 / 4) = 12 ∧
     classNumberNegDisc 7 * (gl2Card 3 / 2) = 24 ∧
     classNumberNegDisc 15 * (gl2Card 3 / 2) = 48 ∧
     classNumberNegDisc 23 * (gl2Card 3 / 2) = 72) := by
  sorry

end OMA.S_mo_468894
