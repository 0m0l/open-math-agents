import Mathlib.Init

/-!
# Field of Definition of CM Abelian Varieties (MathOverflow 321926)

Formalization of MathOverflow problem `mo-321926`:
Given a CM field `K` and CM type `Φ`, does a CM abelian variety `A'` with CM by a strictly
non-maximal order `O ⊊ O_K` necessarily have a strictly larger minimal field of definition than
a CM abelian variety `A` with CM by the maximal order `O_K` (i.e., `[F' : F] > 1`)?

The answer is **No**, already in dimension `1` (the elliptic curve case explicitly invoked in the
problem): there exist non-isomorphic smooth CM elliptic curves `E` (with CM by `O_K = ℤ[ω]`,
`j(E) = 0`) and `E'` (with CM by the strictly non-maximal conductor-2 order
`O = ℤ[√-3] = ℤ + 2 O_K`, `j(E') = 54000`) **both defined over `ℚ`** (`F = F' = ℚ`, so
`[F' : F] = 1 ≯ 1`), linked by explicit `ℚ`-rational degree-2 isogenies `φ : E → E'` and
`φ̂ : E' → E` satisfying `φ̂ ∘ φ = [2]_E`. Moreover, by Gauss's classification of primitive
positive-definite reduced binary quadratic forms, the ring class number equals the Hilbert class
number (`h(O) = h(O_K) = 1`, hence `[H_O : H_{O_K}] = 1`) in all four classical conductor `> 1`
cases: `(K = ℚ(√-3), f = 2, D = -12)`, `(K = ℚ(√-3), f = 3, D = -27)`,
`(K = ℚ(i), f = 2, D = -16)`, and `(K = ℚ(√-7), f = 2, D = -28)`.
-/

namespace OMA.S_mo_321926

/-- Elements `re + im * √(-3)` of the imaginary quadratic CM field `K = ℚ(√(-3))`. -/
structure QSqrtNeg3 where
  re : Rat
  im : Rat
deriving DecidableEq

/-- Zero element `0` of `K = ℚ(√(-3))`. -/
def kZero : QSqrtNeg3 := ⟨0, 0⟩

/-- Multiplicative identity `1` of `K = ℚ(√(-3))`. -/
def kOne : QSqrtNeg3 := ⟨1, 0⟩

/-- Canonical embedding `ℚ ↪ ℚ(√(-3))`. -/
def kOfRat (q : Rat) : QSqrtNeg3 := ⟨q, 0⟩

/-- Primitive cube root of unity `ω = (-1 + √(-3)) / 2 ∈ O_K`. -/
def kOmega : QSqrtNeg3 := ⟨(-1 : Rat) / 2, (1 : Rat) / 2⟩

/-- Addition in `K = ℚ(√(-3))`. -/
def kAdd (x y : QSqrtNeg3) : QSqrtNeg3 := ⟨x.re + y.re, x.im + y.im⟩

/-- Negation in `K = ℚ(√(-3))`. -/
def kNeg (x : QSqrtNeg3) : QSqrtNeg3 := ⟨-x.re, -x.im⟩

/-- Subtraction in `K = ℚ(√(-3))`. -/
def kSub (x y : QSqrtNeg3) : QSqrtNeg3 := ⟨x.re - y.re, x.im - y.im⟩

/-- Multiplication in `K = ℚ(√(-3))`, using `(√(-3))² = -3`. -/
def kMul (x y : QSqrtNeg3) : QSqrtNeg3 :=
  ⟨x.re * y.re - 3 * x.im * y.im, x.re * y.im + x.im * y.re⟩

/-- Field norm `N_{K/ℚ}(re + im * √(-3)) = re² + 3 im²`. -/
def kNorm (x : QSqrtNeg3) : Rat := x.re * x.re + 3 * x.im * x.im

/-- Multiplicative inverse in `K = ℚ(√(-3))`. -/
def kInv (x : QSqrtNeg3) : QSqrtNeg3 := ⟨x.re / kNorm x, -x.im / kNorm x⟩

/-- Division in `K = ℚ(√(-3))`. -/
def kDiv (x y : QSqrtNeg3) : QSqrtNeg3 := kMul x (kInv y)

/-- Maximal order `O_K = ℤ[ω] = { a + b ω : a, b ∈ ℤ }` of `K = ℚ(√(-3))`. -/
def inMaxOrder (z : QSqrtNeg3) : Prop :=
  ∃ a b : Int, z = kAdd (kOfRat (a : Rat)) (kMul (kOfRat (b : Rat)) kOmega)

/-- Non-maximal conductor-2 order `O = ℤ[√(-3)] = ℤ + 2 O_K` of `K = ℚ(√(-3))`. -/
def inCond2Order (z : QSqrtNeg3) : Prop :=
  ∃ a b : Int, z = ⟨(a : Rat), (b : Rat)⟩

/-- Endomorphism ring `{ α ∈ K : α · L ⊆ L }` of a lattice `L ⊆ K` (complex torus `ℂ / L`). -/
def isLatticeEnd (L : QSqrtNeg3 → Prop) (α : QSqrtNeg3) : Prop :=
  ∀ z, L z → L (kMul α z)

/-- Units of an order `O ⊆ K`: elements `u ∈ O` with a multiplicative inverse `v ∈ O`. -/
def isOrderUnit (O : QSqrtNeg3 → Prop) (u : QSqrtNeg3) : Prop :=
  O u ∧ ∃ v, O v ∧ kMul u v = kOne

/-- Short Weierstrass elliptic curve `y² = x³ + a4 x + a6` defined over `ℚ`. -/
structure ShortWeierstrass where
  a4 : Rat
  a6 : Rat

/-- Smooth elliptic curve `E : y² = x³ + 1` over `ℚ` with CM by `O_K = ℤ[ω]` and `j(E) = 0`. -/
def curveMax : ShortWeierstrass := ⟨0, 1⟩

/-- Smooth elliptic curve `E' : y² = x³ - 15x + 22` over `ℚ` with CM by `O = ℤ[√(-3)]` and `j(E') = 54000`. -/
def curveCond2 : ShortWeierstrass := ⟨-15, 22⟩

/-- Weierstrass discriminant `Δ = -16 (4 a4³ + 27 a6²)`. -/
def disc (C : ShortWeierstrass) : Rat :=
  -16 * (4 * C.a4 * C.a4 * C.a4 + 27 * C.a6 * C.a6)

/-- Modular `j`-invariant `j = 1728 · 4 a4³ / (4 a4³ + 27 a6²)`. -/
def jInv (C : ShortWeierstrass) : Rat :=
  1728 * (4 * C.a4 * C.a4 * C.a4) / (4 * C.a4 * C.a4 * C.a4 + 27 * C.a6 * C.a6)

/-- Affine point condition `y² = x³ + a4 x + a6` over `K = ℚ(√(-3))`. -/
def onCurve (C : ShortWeierstrass) (x y : QSqrtNeg3) : Prop :=
  kMul y y = kAdd (kAdd (kMul (kMul x x) x) (kMul (kOfRat C.a4) x)) (kOfRat C.a6)

/-- Chord-and-tangent slope for elliptic curve addition on `C(K)`. -/
def ecAddSlope (C : ShortWeierstrass) (x1 y1 x2 y2 : QSqrtNeg3) : QSqrtNeg3 :=
  if x1 = x2 then
    kDiv (kAdd (kMul (kOfRat 3) (kMul x1 x1)) (kOfRat C.a4)) (kMul (kOfRat 2) y1)
  else
    kDiv (kSub y2 y1) (kSub x2 x1)

/-- Affine coordinates of `P1 + P2` under the chord-and-tangent elliptic curve group law. -/
def ecAddRaw (C : ShortWeierstrass) (x1 y1 x2 y2 : QSqrtNeg3) : QSqrtNeg3 × QSqrtNeg3 :=
  let lam := ecAddSlope C x1 y1 x2 y2
  let x3 := kSub (kSub (kMul lam lam) x1) x2
  let y3 := kSub (kMul lam (kSub x1 x3)) y1
  (x3, y3)

/-- Complex multiplication automorphism `[ω] : (x, y) ↦ (ω x, y)` on `E : y² = x³ + 1`. -/
def omegaActCoords (x y : QSqrtNeg3) : QSqrtNeg3 × QSqrtNeg3 :=
  (kMul kOmega x, y)

/-- Explicit `ℚ`-rational 2-isogeny `φ : E → E'` with kernel `{O, (-1, 0)}`. -/
def twoIsogCoords (x y : QSqrtNeg3) : QSqrtNeg3 × QSqrtNeg3 :=
  let u := kAdd x kOne
  let X := kAdd x (kDiv (kOfRat 3) u)
  let Y := kMul y (kDiv (kSub (kMul u u) (kOfRat 3)) (kMul u u))
  (X, Y)

/-- Explicit `ℚ`-rational dual 2-isogeny `φ̂ : E' → E` with kernel `{O, (2, 0)}`. -/
def dualTwoIsogCoords (X Y : QSqrtNeg3) : QSqrtNeg3 × QSqrtNeg3 :=
  let U := kSub X (kOfRat 2)
  let x := kSub (kDiv (kSub (kAdd (kMul U U) (kMul (kOfRat 6) U)) (kOfRat 3))
                      (kMul (kOfRat 4) U)) kOne
  let y := kDiv (kMul Y (kAdd (kMul U U) (kOfRat 3))) (kMul (kOfRat 8) (kMul U U))
  (x, y)

/-- Gauss's primitive positive-definite reduced binary quadratic form `a X² + b X Y + c Y²`
    of discriminant `D = b² - 4 a c < 0`, parametrizing `Pic(O_D) ≅ Gal(H_{O_D} / K)`. -/
structure ReducedForm (D : Int) where
  a : Int
  b : Int
  c : Int
  ha : 0 < a
  hdisc : b * b - 4 * a * c = D
  hprim : Nat.gcd (Nat.gcd a.natAbs b.natAbs) c.natAbs = 1
  hlow : -a < b
  hhigh : b ≤ a
  hac : a ≤ c
  htie : a = c → 0 ≤ b

/-- Main theorem disproving the claim of MathOverflow 321926 (`[F' : F] > 1` fails even in
    dimension `1`):
    1. In `K = ℚ(√(-3))`, the lattices `O_K = ℤ[ω]` and `O = ℤ[√(-3)]` have exact endomorphism
       rings `O_K` and `O ⊊ O_K` (strictly non-maximal of index `2`), with unit groups of orders
       `6` and `2` (unit index `3`).
    2. The smooth elliptic curves `E : y² = x³ + 1` (`j(E) = 0`) and `E' : y² = x³ - 15x + 22`
       (`j(E') = 54000`) are both defined over `ℚ` (`[F' : F] = [ℚ : ℚ] = 1`), non-isomorphic
       over `ℚ̄`, with explicit CM automorphism `[ω]` on `E` satisfying `P + [ω]P + [ω]²P = O`,
       and explicit `ℚ`-rational 2-isogenies `φ : E → E'` and `φ̂ : E' → E` satisfying
       `φ̂(φ(P)) = [2]_E(P)`.
    3. Via Gauss's reduced primitive binary quadratic forms, `h(O) = h(O_K) = 1` (hence
       `[H_O : H_{O_K}] = 1`) for all four classical non-maximal conductor `> 1` counterexamples:
       `D = -12, -27` (`K = ℚ(√(-3))`), `D = -16` (`K = ℚ(i)`), and `D = -28` (`K = ℚ(√(-7))`). -/
theorem main :
    ((kMul kOmega kOmega = kNeg (kAdd kOmega kOne) ∧
      kMul (kMul kOmega kOmega) kOmega = kOne ∧
      (∀ x : QSqrtNeg3, x ≠ kZero → kMul x (kInv x) = kOne)) ∧
     (∀ α : QSqrtNeg3, isLatticeEnd inMaxOrder α ↔ inMaxOrder α) ∧
     (∀ α : QSqrtNeg3, isLatticeEnd inCond2Order α ↔ inCond2Order α) ∧
     ((∀ z : QSqrtNeg3, inCond2Order z → inMaxOrder z) ∧
      ¬ inCond2Order kOmega ∧
      (∀ z : QSqrtNeg3, inMaxOrder z → inCond2Order z ∨ inCond2Order (kSub z kOmega))) ∧
     ((∀ u : QSqrtNeg3, isOrderUnit inMaxOrder u ↔
        u = kOne ∨ u = kNeg kOne ∨ u = kOmega ∨ u = kNeg kOmega ∨
        u = kMul kOmega kOmega ∨ u = kNeg (kMul kOmega kOmega)) ∧
      (∀ u : QSqrtNeg3, isOrderUnit inCond2Order u ↔ u = kOne ∨ u = kNeg kOne))) ∧
    ((disc curveMax = -432 ∧ disc curveMax ≠ 0 ∧ jInv curveMax = 0 ∧
      disc curveCond2 = 6912 ∧ disc curveCond2 ≠ 0 ∧ jInv curveCond2 = 54000 ∧
      jInv curveMax ≠ jInv curveCond2) ∧
     (∀ x y : QSqrtNeg3, onCurve curveMax x y →
        onCurve curveMax (omegaActCoords x y).1 (omegaActCoords x y).2 ∧
        ecAddRaw curveMax x y (omegaActCoords x y).1 (omegaActCoords x y).2 =
          (kMul (kMul kOmega kOmega) x, kNeg y)) ∧
     (onCurve curveMax (kNeg kOne) kZero ∧
      onCurve curveCond2 (kOfRat 2) kZero ∧
      (∀ x y : QSqrtNeg3, onCurve curveMax x y → kAdd x kOne ≠ kZero →
        onCurve curveCond2 (twoIsogCoords x y).1 (twoIsogCoords x y).2) ∧
      (∀ X Y : QSqrtNeg3, onCurve curveCond2 X Y → kSub X (kOfRat 2) ≠ kZero →
        onCurve curveMax (dualTwoIsogCoords X Y).1 (dualTwoIsogCoords X Y).2) ∧
      (∀ x y : QSqrtNeg3, onCurve curveMax x y → kAdd x kOne ≠ kZero → y ≠ kZero →
        dualTwoIsogCoords (twoIsogCoords x y).1 (twoIsogCoords x y).2 =
          ecAddRaw curveMax x y x y))) ∧
    (((∃ f : ReducedForm (-3), f.a = 1 ∧ f.b = 1 ∧ f.c = 1) ∧
      (∀ f : ReducedForm (-3), f.a = 1 ∧ f.b = 1 ∧ f.c = 1)) ∧
     ((∃ f : ReducedForm (-12), f.a = 1 ∧ f.b = 0 ∧ f.c = 3) ∧
      (∀ f : ReducedForm (-12), f.a = 1 ∧ f.b = 0 ∧ f.c = 3)) ∧
     ((∃ f : ReducedForm (-27), f.a = 1 ∧ f.b = 1 ∧ f.c = 7) ∧
      (∀ f : ReducedForm (-27), f.a = 1 ∧ f.b = 1 ∧ f.c = 7)) ∧
     ((∃ f : ReducedForm (-4), f.a = 1 ∧ f.b = 0 ∧ f.c = 1) ∧
      (∀ f : ReducedForm (-4), f.a = 1 ∧ f.b = 0 ∧ f.c = 1)) ∧
     ((∃ f : ReducedForm (-16), f.a = 1 ∧ f.b = 0 ∧ f.c = 4) ∧
      (∀ f : ReducedForm (-16), f.a = 1 ∧ f.b = 0 ∧ f.c = 4)) ∧
     ((∃ f : ReducedForm (-7), f.a = 1 ∧ f.b = 1 ∧ f.c = 2) ∧
      (∀ f : ReducedForm (-7), f.a = 1 ∧ f.b = 1 ∧ f.c = 2)) ∧
     ((∃ f : ReducedForm (-28), f.a = 1 ∧ f.b = 0 ∧ f.c = 7) ∧
      (∀ f : ReducedForm (-28), f.a = 1 ∧ f.b = 0 ∧ f.c = 7))) := by
  sorry

end OMA.S_mo_321926
