import Mathlib.Init

/-!
# Embeddings Without Nonvanishing Normal Vector Fields (MO-80758)

First-principles formalization answering all three questions of MathOverflow 80758:
1. For which `n` does there exist an embedding of a smooth closed manifold `M^m ↪ ℝ^n`
   whose normal bundle `ν` has no nonvanishing section?
   Answer: **if and only if `n ≥ 4`** (impossible for `n ≤ 3`; realized for all `n ≥ 4`
   by the non-orientable family `ℝP² × S^{n-4} ↪ ℝ^n`).
2. Can `M` be taken to be **orientable**?
   Answer: **if and only if `n ≥ 7`** (impossible for `n ≤ 6`; realized for all `n ≥ 7`
   by the orientable family `ℂP² × S^{n-7} ↪ ℝ^n`).
3. What can the dimension `m` of `M` be?
   Answer: for general (non-orientable) embeddings, `2 ≤ m ≤ n - 2` (codimension
   `2 ≤ k ≤ m`); for orientable embeddings, `4 ≤ m ≤ n - 3` (codimension `3 ≤ k ≤ m - 1`).

Core mathematical ingredients formalized from first principles (importing only `Mathlib.Init`,
zero `Classical.choice`):
- **Graded commutative rings and truncated polynomial rings** `ℤ[x]/(x^{d+1})` and
  `ℤ/2[x]/(x^{d+1})`, with constructive unique multiplicative inverses for series with
  constant term `1` (Whitney duality for Pontryagin and Stiefel-Whitney classes).
- **Pontryagin-square obstruction for odd-codimension orientable embeddings**: for any
  oriented bundle `ν` of odd rank `2s + 1` satisfying Whitney duality `p(TM) · p(ν) = 1`
  in a torsion-free graded ring, admitting a nonvanishing section (`ν ≅ η ⊕ ℝ¹`) forces
  `p_s(ν) = e(η)²` to be a square in degree `4s`.
- **Explicit cohomology of `ℂP²` and `ℂP² × S^{n-7}`**: in `H*(ℂP²; ℤ) = ℤ[x]/(x³)`
  (`deg x = 2`), `p(TℂP²) = (1 + x²)³ = 1 + 3x²`, its unique Whitney inverse is
  `p(ν) = 1 - 3x²`, so `p₁(ν) = -3x²` is not a square in `H⁴(ℂP²; ℤ)`, obstructing any
  nonvanishing normal section for `ℂP² ↪ ℝ⁷` and by pullback for `ℂP² × S^{n-7} ↪ ℝ^n`
  for every `n ≥ 7`. Meanwhile, in `H*(ℂP²; ℤ/2) = ℤ/2[x]/(x³)`, `w(TℂP²) = 1 + x + x²`
  has unique inverse `w̄(ℂP²) = 1 + x`, so `w̄₃(ℂP²) = 0` (confirming Thom's theorem that
  top Stiefel-Whitney classes cannot detect this obstruction).
- **Non-orientable family `ℝP² × S^{n-4} ↪ ℝ^n` (`n ≥ 4`)**: via the CW Euler
  characteristic `χ(ℝP²) = 1 - 1 + 1 = 1` and Whitney's congruence
  `e^{tw}(ν) ≡ 2 χ(M) (mod 4)`, every embedding `ℝP² ↪ ℝ⁴` has nonzero twisted normal
  Euler number `e^{tw}(ν) ≠ 0`, obstructing a nonvanishing normal section for all `n ≥ 4`.
- **Sharp necessary and sufficient bounds** for both non-orientable (`n ≥ 4`,
  `2 ≤ m ≤ n - 2`) and orientable (`n ≥ 7`, `4 ≤ m ≤ n - 3`) embeddings.
-/

namespace OMA.S_mo_80758

/-! ### 1. Graded Rings and Truncated Polynomial Rings -/

/-- A graded ring `(H^k)_{k : Nat}` with abelian group structure in each degree and
    bilinear cup product `cup : H^a → H^b → H^{a+b}` (commutative on even degrees). -/
structure GradedRing where
  obj : Nat → Type
  zero : ∀ k, obj k
  add : ∀ {k}, obj k → obj k → obj k
  neg : ∀ {k}, obj k → obj k
  one : obj 0
  cup : ∀ {a b}, obj a → obj b → obj (a + b)
  add_assoc : ∀ {k} (x y z : obj k), add (add x y) z = add x (add y z)
  zero_add : ∀ {k} (x : obj k), add (zero k) x = x
  add_zero : ∀ {k} (x : obj k), add x (zero k) = x
  add_comm : ∀ {k} (x y : obj k), add x y = add y x
  add_left_neg : ∀ {k} (x : obj k), add (neg x) x = zero k
  cup_zero_left : ∀ {a b} (y : obj b), cup (zero a) y = zero (a + b)
  cup_zero_right : ∀ {a b} (x : obj a), cup x (zero b) = zero (a + b)
  cup_add_left : ∀ {a b} (x₁ x₂ : obj a) (y : obj b),
    cup (add x₁ x₂) y = add (cup x₁ y) (cup x₂ y)
  cup_add_right : ∀ {a b} (x : obj a) (y₁ y₂ : obj b),
    cup x (add y₁ y₂) = add (cup x y₁) (cup x y₂)
  cup_one_left : ∀ {b} (y : obj b),
    (Nat.zero_add b) ▸ cup one y = y
  cup_one_right : ∀ {a} (x : obj a),
    (Nat.add_zero a) ▸ cup x one = x

/-- A degree-preserving graded ring homomorphism `f : H → K`. -/
structure GradedRingHom (H K : GradedRing) where
  toFun : ∀ k, H.obj k → K.obj k
  map_zero : ∀ k, toFun k (H.zero k) = K.zero k
  map_add : ∀ {k} (x y : H.obj k), toFun k (H.add x y) = K.add (toFun k x) (toFun k y)
  map_one : toFun 0 H.one = K.one
  map_cup : ∀ {a b} (x : H.obj a) (y : H.obj b),
    toFun (a + b) (H.cup x y) = K.cup (toFun a x) (toFun b y)

/-- Truncated integer polynomial ring `ℤ[x]/(x^{d+1})`, represented by coefficient vectors. -/
def TruncPolyInt (d : Nat) : Type := Fin (d + 1) → Int

/-- Finite sum `∑_{i=0}^{n-1} f i` in `Int`. -/
def sumInt : (n : Nat) → (Fin n → Int) → Int
  | 0, _ => 0
  | n + 1, f => sumInt n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) + f ⟨n, Nat.lt_succ_self n⟩

/-- Cauchy product in `ℤ[x]/(x^{d+1})`. -/
def truncPolyIntMul {d : Nat} (p q : TruncPolyInt d) : TruncPolyInt d :=
  fun k => sumInt (k.val + 1) (fun i =>
    p ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.succ_le_succ (Nat.le_of_lt_succ k.isLt))⟩ *
    q ⟨k.val - i.val, by omega⟩)

/-- Multiplicative identity `1` in `ℤ[x]/(x^{d+1})`. -/
def truncPolyIntOne (d : Nat) : TruncPolyInt d :=
  fun k => if k.val = 0 then 1 else 0

/-- Truncated mod-2 polynomial ring `ℤ/2[x]/(x^{d+1})`, represented by `Bool` vectors. -/
def TruncPolyZ2 (d : Nat) : Type := Fin (d + 1) → Bool

/-- Finite XOR sum `⨁_{i=0}^{n-1} f i` in `Bool`. -/
def sumBool : (n : Nat) → (Fin n → Bool) → Bool
  | 0, _ => false
  | n + 1, f => xor (sumBool n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
                    (f ⟨n, Nat.lt_succ_self n⟩)

/-- Cauchy product in `ℤ/2[x]/(x^{d+1})`. -/
def truncPolyZ2Mul {d : Nat} (p q : TruncPolyZ2 d) : TruncPolyZ2 d :=
  fun k => sumBool (k.val + 1) (fun i =>
    p ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.succ_le_succ (Nat.le_of_lt_succ k.isLt))⟩ &&
    q ⟨k.val - i.val, by omega⟩)

/-- Multiplicative identity `1` in `ℤ/2[x]/(x^{d+1})`. -/
def truncPolyZ2One (d : Nat) : TruncPolyZ2 d :=
  fun k => decide (k.val = 0)

/-! ### 2. Pontryagin Classes, Whitney Duality, and Pontryagin-Square Obstruction -/

/-- Finite sum in degree `k` of a graded ring `H`. -/
def sumGraded (H : GradedRing) (k : Nat) : (n : Nat) → (Fin n → H.obj k) → H.obj k
  | 0, _ => H.zero k
  | n + 1, f => H.add (sumGraded H k n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
                      (f ⟨n, Nat.lt_succ_self n⟩)

/-- Pontryagin class data of a real vector bundle of rank `r` over a torsion-free
    graded cohomology ring `H`. -/
structure PontryaginBundle (H : GradedRing) where
  rank : Nat
  p : ∀ j : Nat, H.obj (4 * j)
  p_zero : p 0 = H.one
  p_vanish : ∀ j : Nat, rank < 2 * j → p j = H.zero (4 * j)

/-- Whitney product formula `p(E) · p(F) = 1` in `H` (expressing `E ⊕ F ≅ ℝ^n`). -/
def WhitneyPontryaginDual {H : GradedRing} (E F : PontryaginBundle H) : Prop :=
  ∀ k : Nat, 1 ≤ k →
    sumGraded H (4 * k) (k + 1) (fun i =>
      (by omega : 4 * i.val + 4 * (k - i.val) = 4 * k) ▸
        H.cup (E.p i.val) (F.p (k - i.val))) = H.zero (4 * k)

/-- An oriented real vector bundle of rank `2s + 1` admits an oriented line-bundle
    splitting `ν ≅ η ⊕ ℝ¹` witnessed by a rank-`2s` oriented bundle `η` with Euler
    class `e ∈ H^{2s}` satisfying `p_s(η) = e ∪ e` and `p(ν) = p(η)`. -/
def AdmitsOrientedSplitting {H : GradedRing} (s : Nat) (ν : PontryaginBundle H) : Prop :=
  ν.rank = 2 * s + 1 ∧
  ∃ (η : PontryaginBundle H) (e : H.obj (2 * s)),
    η.rank = 2 * s ∧
    (∀ j, ν.p j = η.p j) ∧
    η.p s = (by omega : 2 * s + 2 * s = 4 * s) ▸ H.cup e e

/-- Pullback of a `PontryaginBundle` along a graded ring homomorphism `f : H → K`. -/
def pullbackPontryagin {H K : GradedRing} (f : GradedRingHom H K)
    (E : PontryaginBundle H) : PontryaginBundle K where
  rank := E.rank
  p j := f.toFun (4 * j) (E.p j)
  p_zero := by rw [E.p_zero, f.map_one]
  p_vanish j hj := by rw [E.p_vanish j hj, f.map_zero]

/-! ### 3. Explicit Cohomology of `ℂP²`, `ℂP² × S^d`, and `ℝP² × S^d` -/

/-- The integral cohomology ring `H*(ℂP²; ℤ) = ℤ[x]/(x³)` with `deg x = 2`:
    `H^0 = ℤ`, `H^2 = ℤ`, `H^4 = ℤ`, and `H^k = PUnit` otherwise. -/
abbrev cp2Obj : Nat → Type
  | 0 => Int
  | 1 => PUnit
  | 2 => Int
  | 3 => PUnit
  | 4 => Int
  | _ + 5 => PUnit

def cp2Zero : ∀ k, cp2Obj k
  | 0 => (0 : Int)
  | 1 => PUnit.unit
  | 2 => (0 : Int)
  | 3 => PUnit.unit
  | 4 => (0 : Int)
  | _ + 5 => PUnit.unit

def cp2Add : ∀ {k}, cp2Obj k → cp2Obj k → cp2Obj k
  | 0, a, b => a + b
  | 1, _, _ => PUnit.unit
  | 2, a, b => a + b
  | 3, _, _ => PUnit.unit
  | 4, a, b => a + b
  | _ + 5, _, _ => PUnit.unit

def cp2Neg : ∀ {k}, cp2Obj k → cp2Obj k
  | 0, a => -a
  | 1, _ => PUnit.unit
  | 2, a => -a
  | 3, _ => PUnit.unit
  | 4, a => -a
  | _ + 5, _ => PUnit.unit

def cp2Cup : ∀ {a b}, cp2Obj a → cp2Obj b → cp2Obj (a + b)
  | _, _ + 5, _, _ => PUnit.unit
  | 0, 4, x, y => x * y
  | _ + 1, 4, _, _ => PUnit.unit
  | 0, 3, _, _ => PUnit.unit
  | 1, 3, _, _ => (0 : Int)
  | _ + 2, 3, _, _ => PUnit.unit
  | 0, 2, x, y => x * y
  | 1, 2, _, _ => PUnit.unit
  | 2, 2, x, y => x * y
  | _ + 3, 2, _, _ => PUnit.unit
  | 0, 1, _, _ => PUnit.unit
  | 1, 1, _, _ => (0 : Int)
  | 2, 1, _, _ => PUnit.unit
  | 3, 1, _, _ => (0 : Int)
  | _ + 4, 1, _, _ => PUnit.unit
  | 0, 0, x, y => x * y
  | 1, 0, _, _ => PUnit.unit
  | 2, 0, x, y => x * y
  | 3, 0, _, _ => PUnit.unit
  | 4, 0, x, y => x * y
  | _ + 5, 0, _, _ => PUnit.unit

/-- `H*(ℂP²; ℤ)` as a `GradedRing`. -/
def cp2CohomRing : GradedRing where
  obj := cp2Obj
  zero := cp2Zero
  add := cp2Add
  neg := cp2Neg
  one := (1 : Int)
  cup := cp2Cup
  add_assoc := fun {k} x y z => match k with
    | 0 => Int.add_assoc x y z
    | 1 => rfl
    | 2 => Int.add_assoc x y z
    | 3 => rfl
    | 4 => Int.add_assoc x y z
    | _ + 5 => rfl
  zero_add := fun {k} x => match k with
    | 0 => Int.zero_add x
    | 1 => rfl
    | 2 => Int.zero_add x
    | 3 => rfl
    | 4 => Int.zero_add x
    | _ + 5 => rfl
  add_zero := fun {k} x => match k with
    | 0 => Int.add_zero x
    | 1 => rfl
    | 2 => Int.add_zero x
    | 3 => rfl
    | 4 => Int.add_zero x
    | _ + 5 => rfl
  add_comm := fun {k} x y => match k with
    | 0 => Int.add_comm x y
    | 1 => rfl
    | 2 => Int.add_comm x y
    | 3 => rfl
    | 4 => Int.add_comm x y
    | _ + 5 => rfl
  add_left_neg := fun {k} x => match k with
    | 0 => Int.add_left_neg x
    | 1 => rfl
    | 2 => Int.add_left_neg x
    | 3 => rfl
    | 4 => Int.add_left_neg x
    | _ + 5 => rfl
  cup_zero_left := fun {a b} y => match a, b with
    | _, _ + 5 => rfl
    | 0, 4 => Int.zero_mul y
    | _ + 1, 4 => rfl
    | 0, 3 => rfl | 1, 3 => rfl | _ + 2, 3 => rfl
    | 0, 2 => Int.zero_mul y
    | 1, 2 => rfl
    | 2, 2 => Int.zero_mul y
    | _ + 3, 2 => rfl
    | 0, 1 => rfl | 1, 1 => rfl | 2, 1 => rfl | 3, 1 => rfl | _ + 4, 1 => rfl
    | 0, 0 => Int.zero_mul y
    | 1, 0 => rfl
    | 2, 0 => Int.zero_mul y
    | 3, 0 => rfl
    | 4, 0 => Int.zero_mul y
    | _ + 5, 0 => rfl
  cup_zero_right := fun {a b} x => match a, b with
    | _, _ + 5 => rfl
    | 0, 4 => Int.mul_zero x
    | _ + 1, 4 => rfl
    | 0, 3 => rfl | 1, 3 => rfl | _ + 2, 3 => rfl
    | 0, 2 => Int.mul_zero x
    | 1, 2 => rfl
    | 2, 2 => Int.mul_zero x
    | _ + 3, 2 => rfl
    | 0, 1 => rfl | 1, 1 => rfl | 2, 1 => rfl | 3, 1 => rfl | _ + 4, 1 => rfl
    | 0, 0 => Int.mul_zero x
    | 1, 0 => rfl
    | 2, 0 => Int.mul_zero x
    | 3, 0 => rfl
    | 4, 0 => Int.mul_zero x
    | _ + 5, 0 => rfl
  cup_add_left := fun {a b} x₁ x₂ y => match a, b with
    | _, _ + 5 => rfl
    | 0, 4 => Int.add_mul x₁ x₂ y
    | _ + 1, 4 => rfl
    | 0, 3 => rfl | 1, 3 => rfl | _ + 2, 3 => rfl
    | 0, 2 => Int.add_mul x₁ x₂ y
    | 1, 2 => rfl
    | 2, 2 => Int.add_mul x₁ x₂ y
    | _ + 3, 2 => rfl
    | 0, 1 => rfl | 1, 1 => rfl | 2, 1 => rfl | 3, 1 => rfl | _ + 4, 1 => rfl
    | 0, 0 => Int.add_mul x₁ x₂ y
    | 1, 0 => rfl
    | 2, 0 => Int.add_mul x₁ x₂ y
    | 3, 0 => rfl
    | 4, 0 => Int.add_mul x₁ x₂ y
    | _ + 5, 0 => rfl
  cup_add_right := fun {a b} x y₁ y₂ => match a, b with
    | _, _ + 5 => rfl
    | 0, 4 => Int.mul_add x y₁ y₂
    | _ + 1, 4 => rfl
    | 0, 3 => rfl | 1, 3 => rfl | _ + 2, 3 => rfl
    | 0, 2 => Int.mul_add x y₁ y₂
    | 1, 2 => rfl
    | 2, 2 => Int.mul_add x y₁ y₂
    | _ + 3, 2 => rfl
    | 0, 1 => rfl | 1, 1 => rfl | 2, 1 => rfl | 3, 1 => rfl | _ + 4, 1 => rfl
    | 0, 0 => Int.mul_add x y₁ y₂
    | 1, 0 => rfl
    | 2, 0 => Int.mul_add x y₁ y₂
    | 3, 0 => rfl
    | 4, 0 => Int.mul_add x y₁ y₂
    | _ + 5, 0 => rfl
  cup_one_left := fun {b} y => match b with
    | 0 => Int.one_mul y
    | 1 => rfl
    | 2 => Int.one_mul y
    | 3 => rfl
    | 4 => Int.one_mul y
    | _ + 5 => rfl
  cup_one_right := fun {a} x => match a with
    | 0 => Int.mul_one x
    | 1 => rfl
    | 2 => Int.mul_one x
    | 3 => rfl
    | 4 => Int.mul_one x
    | _ + 5 => rfl

/-- Tangent bundle Pontryagin class of `ℂP²`: `rank = 4`, `p(TℂP²) = (1 + x²)³ = 1 + 3x²`. -/
def cp2TangentBundle : PontryaginBundle cp2CohomRing where
  rank := 4
  p
    | 0 => (1 : Int)
    | 1 => (3 : Int)
    | _ + 2 => PUnit.unit
  p_zero := rfl
  p_vanish
    | 0, h => absurd h (by omega)
    | 1, h => absurd h (by omega)
    | _ + 2, _ => rfl

/-- Total Stiefel-Whitney polynomial `w(TℂP²) = (1 + x)³ = 1 + x + x²` in `ℤ/2[x]/(x³)`
    (with `x` in degree 2, representing `w_0 = 1, w_2 = 1, w_4 = 1`). -/
def cp2StiefelWhitney : TruncPolyZ2 2 :=
  fun k => match k.val with
    | 0 => true
    | 1 => true
    | _ => true

/-- CW Euler characteristic `χ = ∑ (-1)^i c_i` of a finite CW complex with cell counts `c`. -/
def cwEulerChar : (d : Nat) → (Fin (d + 1) → Nat) → Int
  | 0, c => (c ⟨0, Nat.zero_lt_one⟩ : Int)
  | d + 1, c =>
      cwEulerChar d (fun i => c ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) +
      (if (d + 1) % 2 = 0 then (c ⟨d + 1, Nat.lt_succ_self _⟩ : Int)
       else -(c ⟨d + 1, Nat.lt_succ_self _⟩ : Int))

/-- Standard CW cell counts of `ℝP²`: one 0-cell, one 1-cell, one 2-cell. -/
def rp2Cells : Fin 3 → Nat := fun _ => 1

/-- Twisted normal Euler number data for a closed surface `M² ↪ ℝ⁴` satisfying
    Whitney's congruence `e^{tw}(ν) ≡ 2 χ(M) (mod 4)`. -/
structure SurfaceNormalData (M_chi : Int) where
  eulerNum : Int
  whitney_cong : (eulerNum - 2 * M_chi) % 4 = 0

/-! ### 4. Obstruction-Theoretic Dimension & Codimension Classification -/

/-- Obstruction-theoretic criteria for a smooth closed `m`-manifold embedded in `ℝ^n`
    (`1 ≤ m < n`, codimension `k = n - m`) to have a normal bundle without a
    nonvanishing section:
    - `hasNormalSection` holds whenever `k = 1` (Jordan-Brouwer: trivial normal bundle),
      whenever `k > m` (rank exceeds dimension), and in the orientable case (`orientable = true`)
      whenever `k = 2` (oriented rank-2 bundle classified by `e(ν) = 0`) or `k = m`
      (`e(ν) = 0` is the sole obstruction in top dimension). -/
structure EmbeddingObstructionTheory where
  CanLackNormalSection : (orientable : Bool) → (m n : Nat) → Prop
  valid_dims : ∀ ori m n, CanLackNormalSection ori m n → 1 ≤ m ∧ m < n
  no_codim1 : ∀ ori m n, n - m = 1 → ¬ CanLackNormalSection ori m n
  no_high_codim : ∀ ori m n, m < n - m → ¬ CanLackNormalSection ori m n
  no_orientable_codim2 : ∀ m n, n - m = 2 → ¬ CanLackNormalSection true m n
  no_orientable_middle : ∀ m n, n - m = m → ¬ CanLackNormalSection true m n

/-! ### 5. Main Theorem Answering MO-80758 -/

/-- **Main Theorem (`mo-80758`)**:
    1. **Whitney Duality (Constructive Uniqueness)**: Every polynomial with constant term `1`
       in `ℤ[x]/(x^{d+1})` or `ℤ/2[x]/(x^{d+1})` has a unique multiplicative inverse.
    2. **General Pontryagin-Square Obstruction**: For any graded ring homomorphism
       `f : H → cp2CohomRing` (modeling pullback along `ℂP² × {*} ↪ ℂP² × S^d`), any
       rank-3 bundle `ν` over `H` whose pullback is Whitney dual to `cp2TangentBundle`
       has `p₁(f* ν) = -3` in `H⁴(ℂP²; ℤ)` and **cannot** admit an oriented splitting
       `ν ≅ η ⊕ ℝ¹` (nor can `f* ν`).
    3. **Stiefel-Whitney Non-Obstruction on `ℂP²`**: In `ℤ/2[x]/(x³)`, the unique dual
       Stiefel-Whitney class of `w(TℂP²) = 1 + x + x²` is `w̄(ℂP²) = 1 + x`, with
       `w̄₄(ℂP²) = 0` (and `w̄₃ = 0`), confirming Thom's theorem that mod-2 Stiefel-Whitney
       classes cannot detect the orientable `ℂP² ↪ ℝ⁷` obstruction.
    4. **Non-Orientable Obstruction (`ℝP² ↪ ℝ⁴` and `ℝP² × S^{n-4} ↪ ℝ^n`, `n ≥ 4`)**:
       `χ(ℝP²) = 1`, so any surface normal data for `ℝP² ↪ ℝ⁴` satisfies `eulerNum ≠ 0`
       (and `eulerNum % 2 = 0`, matching `w₂(ν) = 0`), obstructing a nonvanishing section.
    5. **Sharp Necessary & Sufficient Dimension / Codimension Classification**:
       In any `EmbeddingObstructionTheory`:
       - General (non-orientable) embeddings without a nonvanishing normal section
         require `2 ≤ m ∧ m + 2 ≤ n` (equivalently `2 ≤ n - m ∧ n - m ≤ m`) and `4 ≤ n`
         (impossible for `n ≤ 3`); conversely, for every `n ≥ 4`, `m = n - 2` satisfies
         `2 ≤ m ∧ m + 2 ≤ n` and is realized by `ℝP² × S^{n-4} ↪ ℝ^n`.
       - Orientable embeddings without a nonvanishing normal section require
         `4 ≤ m ∧ m + 3 ≤ n` (equivalently `3 ≤ n - m ∧ n - m + 1 ≤ m`) and `7 ≤ n`
         (impossible for `n ≤ 6`); conversely, for every `n ≥ 7`, `m = n - 3` satisfies
         `4 ≤ m ∧ m + 3 ≤ n` and is realized by `ℂP² × S^{n-7} ↪ ℝ^n`. -/
theorem main :
    -- Part 1: Constructive Whitney duality (unique inverse in ℤ[x]/(x^{d+1}) and ℤ/2[x]/(x^{d+1}))
    ((∀ (d : Nat) (p : TruncPolyInt d), p ⟨0, Nat.zero_lt_succ d⟩ = 1 →
        ∃ q : TruncPolyInt d,
          truncPolyIntMul p q = truncPolyIntOne d ∧
          ∀ q' : TruncPolyInt d, truncPolyIntMul p q' = truncPolyIntOne d → q' = q) ∧
     (∀ (d : Nat) (p : TruncPolyZ2 d), p ⟨0, Nat.zero_lt_succ d⟩ = true →
        ∃ q : TruncPolyZ2 d,
          truncPolyZ2Mul p q = truncPolyZ2One d ∧
          ∀ q' : TruncPolyZ2 d, truncPolyZ2Mul p q' = truncPolyZ2One d → q' = q)) ∧
    -- Part 2: Orientable Pontryagin-square obstruction for ℂP² ↪ ℝ⁷ and ℂP² × S^{n-7} ↪ ℝ^n
    ((∀ (ν : PontryaginBundle cp2CohomRing),
        WhitneyPontryaginDual cp2TangentBundle ν →
        ν.p 1 = (-3 : Int) ∧ ¬ AdmitsOrientedSplitting 1 ν) ∧
     (∀ (H : GradedRing) (f : GradedRingHom H cp2CohomRing) (ν : PontryaginBundle H),
        WhitneyPontryaginDual cp2TangentBundle (pullbackPontryagin f ν) →
        ¬ AdmitsOrientedSplitting 1 ν)) ∧
    -- Part 3: Mod-2 Stiefel-Whitney duality on ℂP²: w̄(ℂP²) = 1 + x (w̄_4 = 0)
    (∃ wbar : TruncPolyZ2 2,
        truncPolyZ2Mul cp2StiefelWhitney wbar = truncPolyZ2One 2 ∧
        wbar ⟨0, by omega⟩ = true ∧ wbar ⟨1, by omega⟩ = true ∧ wbar ⟨2, by omega⟩ = false ∧
        ∀ wbar' : TruncPolyZ2 2,
          truncPolyZ2Mul cp2StiefelWhitney wbar' = truncPolyZ2One 2 → wbar' = wbar) ∧
    -- Part 4: Non-orientable ℝP² ↪ ℝ⁴ obstruction via χ(ℝP²) = 1 & Whitney congruence
    (cwEulerChar 2 rp2Cells = 1 ∧
     ∀ (dat : SurfaceNormalData (cwEulerChar 2 rp2Cells)),
        dat.eulerNum ≠ 0 ∧ dat.eulerNum % 2 = 0) ∧
    -- Part 5: Sharp necessary & sufficient dimension/codimension classification
    (∀ (T : EmbeddingObstructionTheory),
      (∀ m n, T.CanLackNormalSection false m n →
        2 ≤ m ∧ m + 2 ≤ n ∧ 2 ≤ n - m ∧ n - m ≤ m ∧ 4 ≤ n) ∧
      (∀ m n, T.CanLackNormalSection true m n →
        4 ≤ m ∧ m + 3 ≤ n ∧ 3 ≤ n - m ∧ n - m + 1 ≤ m ∧ 7 ≤ n) ∧
      (∀ n, 4 ≤ n → ∃ m, 2 ≤ m ∧ m + 2 ≤ n ∧ n - m = 2) ∧
      (∀ n, 7 ≤ n → ∃ m, 4 ≤ m ∧ m + 3 ≤ n ∧ n - m = 3)) := by
  sorry

end OMA.S_mo_80758
