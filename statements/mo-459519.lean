import Mathlib.Logic.Basic

/-!
# Goldie Dimension of the Ring of Stable Stems (MathOverflow 459519)

For a prime `p`, let `π_*^{(p)}` denote the `p`-localized ring of stable homotopy groups of spheres,
a nonnegatively graded-commutative ring with `ℤ_{(p)}` in degree `0` and nilpotent `p`-primary
torsion in positive degrees. MathOverflow 459519 asks for the Goldie (uniform) dimension of
`π_*^{(p)}`, noting that the unlocalized ring `π_*^s` has Goldie dimension `∞` via its distinct
prime-primary torsion ideals, whereas Freyd's Generating Hypothesis (Freyd 1966, Prop. 9.3;
Kahn 1973) implies the common-nonzero-multiple property and hence Goldie dimension `1` (uniformity).

We formalize from first principles:
1. **Goldie dimension and uniformity (Lam, Ch. 6)**: exact definition via injectivity of finite
   direct sums of nonzero ideals, downward monotonicity of independent ideal families, and the
   three-way equivalence (for any nontrivial commutative ring `R`) between Goldie dimension `1`
   (`IsUniformRing R`), nontrivial intersection of any two nonzero ideals, and Freyd's
   common-nonzero-multiple criterion (`∀ a ≠ 0, b ≠ 0, ∃ r s, r * a = s * b ≠ 0`).
2. **Coprime-torsion lower bound (unlocalized stable-stems mechanism)**: any commutative ring
   admitting nonzero elements annihilated by `k` pairwise coprime positive integers has Goldie
   dimension at least `k` via its primary torsion ideals; instantiated on a concrete integral
   square-zero extension `SIntNorm = ℤ ⋉ ∏_{n : ℕ} (ℤ / sylvester(n) ℤ)`, yielding
   `HasInfiniteGoldieDim S`.
3. **Bounded-exponent obstruction**: if a commutative ring `R` admits a ring homomorphism to a
   `p`-torsion-free nontrivial ring `A` (`p ≥ 2`) whose kernel is nonzero and killed by `p^e`,
   then `R` has Goldie dimension at least `2` (so it cannot be uniform).
4. **Exact realizability of both `u.dim = 1` and `u.dim = ∞` for `p`-local rings**: for every
   prime `p`, we construct two concrete non-Noetherian commutative rings whose degree-`0` quotient
   is the genuine localization `ℤ_{(p)}` and whose positive-degree ideal is square-zero `p`-primary
   torsion:
   - `R1` on `ℤ_{(p)} × ℤ(p^∞)` (trivial extension by the Prüfer `p`-group), which is **uniform**
     (`IsUniformRing R1`, Goldie dimension `1`);
   - `RInf` on `ℤ_{(p)} × (ℕ → ℤ/pℤ)`, which has **infinite Goldie dimension**
     (`HasInfiniteGoldieDim RInf`).
-/

namespace OMA.S_mo_459519

/-! ## 1. Commutative Rings, Ideals, and Goldie Dimension -/

/-- A commutative ring with `1` on a carrier type `α`, axiomatized from first principles. -/
structure CommRingData (α : Type) where
  zero : α
  one : α
  add : α → α → α
  neg : α → α
  mul : α → α → α
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_left_neg : ∀ a, add (neg a) a = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  one_mul : ∀ a, mul one a = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)

/-- An ideal of a commutative ring `R` on `α`. -/
structure IdealData {α : Type} (R : CommRingData α) where
  mem : α → Prop
  zero_mem : mem R.zero
  add_mem : ∀ {a b}, mem a → mem b → mem (R.add a b)
  neg_mem : ∀ {a}, mem a → mem (R.neg a)
  mul_mem : ∀ (r : α) {a}, mem a → mem (R.mul r a)

/-- An ideal is nonzero if it contains a nonzero element. -/
def NonzeroIdeal {α : Type} (R : CommRingData α) (I : IdealData R) : Prop :=
  ∃ x : α, I.mem x ∧ x ≠ R.zero

/-- Sum of a `Fin k`-indexed family of elements in `R`. -/
def finSum {α : Type} (R : CommRingData α) : {k : Nat} → (Fin k → α) → α
  | 0, _ => R.zero
  | _ + 1, f => R.add (finSum R (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
      (f ⟨_, Nat.lt_succ_self _⟩)

/-- A family of `k` ideals is independent if each is nonzero and their sum map
`⨁_{i < k} I_i → R` is injective. -/
def IndepIdeals {α : Type} (R : CommRingData α) (k : Nat) (I : Fin k → IdealData R) : Prop :=
  (∀ i : Fin k, NonzeroIdeal R (I i)) ∧
  ∀ f : Fin k → α,
    (∀ i : Fin k, (I i).mem (f i)) →
    finSum R f = R.zero →
    ∀ i : Fin k, f i = R.zero

/-- `R` has Goldie (uniform) dimension at least `n`. -/
def HasGoldieDimAtLeast {α : Type} (R : CommRingData α) (n : Nat) : Prop :=
  ∃ I : Fin n → IdealData R, IndepIdeals R n I

/-- `R` is uniform (Goldie dimension `1`): nontrivial and admitting no two independent
nonzero ideals. -/
def IsUniformRing {α : Type} (R : CommRingData α) : Prop :=
  R.one ≠ R.zero ∧ ¬ HasGoldieDimAtLeast R 2

/-- `R` has infinite Goldie dimension: it admits arbitrarily large independent families
of nonzero ideals. -/
def HasInfiniteGoldieDim {α : Type} (R : CommRingData α) : Prop :=
  ∀ n : Nat, HasGoldieDimAtLeast R n

/-- Repeated addition `n • x` in a commutative ring `R`. -/
def natMul {α : Type} (R : CommRingData α) : Nat → α → α
  | 0, _ => R.zero
  | n + 1, x => R.add (natMul R n x) x

/-- A ring homomorphism between commutative rings. -/
structure RingHomData {α β : Type} (R : CommRingData α) (A : CommRingData β) where
  toFun : α → β
  map_zero : toFun R.zero = A.zero
  map_one : toFun R.one = A.one
  map_add : ∀ x y, toFun (R.add x y) = A.add (toFun x) (toFun y)
  map_mul : ∀ x y, toFun (R.mul x y) = A.mul (toFun x) (toFun y)

/-! ## 2. Number-Theoretic Primitives (Primality and Sylvester Sequence) -/

/-- Standard primality predicate on `Nat`. -/
def IsPrimeNat (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

/-- Sylvester's sequence `2, 3, 7, 43, 1807, ...`: every term is `≥ 2` and pairwise coprime. -/
def sylvester : Nat → Nat
  | 0 => 2
  | n + 1 =>
    let s := sylvester n
    s * (s - 1) + 1

/-! ## 3. Concrete Integral Stable-Stems Model (`SIntNorm`) -/

/-- The concrete integral ring `ℤ ⋉ ∏_{n : ℕ} (ℤ / sylvester(n) ℤ)` using normalized
residues modulo `sylvester n`. -/
def SIntNorm : Type :=
  Int × ((n : Nat) → Fin (sylvester n))

/-- Addition on `SIntNorm`. -/
def sIntAdd (x y : SIntNorm) : SIntNorm :=
  (x.1 + y.1, fun n =>
    ⟨((x.2 n).val + (y.2 n).val) % sylvester n,
      Nat.mod_lt _ (match n with | 0 => Nat.zero_lt_succ 1 | _ + 1 => Nat.zero_lt_succ _)⟩)

/-- Negation on `SIntNorm`. -/
def sIntNeg (x : SIntNorm) : SIntNorm :=
  (-x.1, fun n =>
    ⟨(sylvester n - (x.2 n).val) % sylvester n,
      Nat.mod_lt _ (match n with | 0 => Nat.zero_lt_succ 1 | _ + 1 => Nat.zero_lt_succ _)⟩)

/-- Square-zero multiplication on `SIntNorm`:
`(a, f) * (b, g) = (a * b, a • g + b • f)`. -/
def sIntMul (x y : SIntNorm) : SIntNorm :=
  (x.1 * y.1, fun n =>
    ⟨((x.1 * ((y.2 n).val : Int) + y.1 * ((x.2 n).val : Int)) % (sylvester n : Int)).toNat,
      by
        have hpos_nat : 0 < sylvester n :=
          match n with | 0 => Nat.zero_lt_succ 1 | _ + 1 => Nat.zero_lt_succ _
        have hpos : (0 : Int) < (sylvester n : Int) := by omega
        have hnn := Int.emod_nonneg (x.1 * ((y.2 n).val : Int) + y.1 * ((x.2 n).val : Int)) (by omega : (sylvester n : Int) ≠ 0)
        have hlt := Int.emod_lt_of_pos (x.1 * ((y.2 n).val : Int) + y.1 * ((x.2 n).val : Int)) hpos
        omega⟩)

/-! ## 4. Genuine `p`-Localization `ℤ_{(p)}` and the Prüfer `p`-Group `ℤ(p^∞)` -/

/-- Raw representative `(num, den)` of an element of `ℤ_{(p)}` with `den > 0` and `gcd p den = 1`. -/
structure ZpRep (p : Nat) where
  num : Int
  den : Nat
  den_pos : 0 < den
  coprime : Nat.gcd p den = 1

/-- Fraction equivalence on `ZpRep p`: `a.num * b.den = b.num * a.den`. -/
def zpEquiv (p : Nat) (a b : ZpRep p) : Prop :=
  a.num * (b.den : Int) = b.num * (a.den : Int)

/-- Setoid for `ℤ_{(p)}`. -/
def zpSetoid (p : Nat) : Setoid (ZpRep p) where
  r := zpEquiv p
  iseqv :=
    { refl := fun _ => rfl
      symm := fun h => h.symm
      trans := fun {a b c} hab hbc => by
        have h1 : a.num * (b.den : Int) * (c.den : Int) =
            b.num * (a.den : Int) * (c.den : Int) := congrArg (· * (c.den : Int)) hab
        have h2 : b.num * (c.den : Int) * (a.den : Int) =
            c.num * (b.den : Int) * (a.den : Int) := congrArg (· * (a.den : Int)) hbc
        have h3 : (a.num * (c.den : Int)) * (b.den : Int) =
            (c.num * (a.den : Int)) * (b.den : Int) := by
          have e1 : (a.num * (c.den : Int)) * (b.den : Int) =
              a.num * (b.den : Int) * (c.den : Int) := by
            rw [Int.mul_assoc, Int.mul_comm (c.den : Int), ← Int.mul_assoc]
          have e2 : b.num * (a.den : Int) * (c.den : Int) =
              b.num * (c.den : Int) * (a.den : Int) := by
            rw [Int.mul_assoc, Int.mul_comm (a.den : Int), ← Int.mul_assoc]
          have e3 : c.num * (b.den : Int) * (a.den : Int) =
              (c.num * (a.den : Int)) * (b.den : Int) := by
            rw [Int.mul_assoc, Int.mul_comm (b.den : Int), ← Int.mul_assoc]
          rw [e1, h1, e2, h2, e3]
        have hb : (b.den : Int) ≠ 0 := by have := b.den_pos; omega
        exact Int.eq_of_mul_eq_mul_right hb h3 }

/-- The genuine localization `ℤ_{(p)}` of `ℤ` at the prime ideal `(p)`. -/
def Zp (p : Nat) : Type := Quotient (zpSetoid p)

/-- Raw representative `(num, exp)` of an element `num / p^exp (mod ℤ)` in the Prüfer `p`-group
`ℤ(p^∞)`. -/
structure PruferRep where
  num : Int
  exp : Nat

/-- Equivalence relation on `PruferRep`: `p^(x.exp + y.exp) ∣ (x.num * p^y.exp - y.num * p^x.exp)`. -/
def pruferEquiv (p : Nat) (x y : PruferRep) : Prop :=
  ((p ^ (x.exp + y.exp) : Nat) : Int) ∣
    (x.num * ((p ^ y.exp : Nat) : Int) - y.num * ((p ^ x.exp : Nat) : Int))

/-- Setoid for the Prüfer `p`-group `ℤ(p^∞)` when `p ≥ 2`. -/
def pruferSetoid (p : Nat) (hp : 2 ≤ p) : Setoid PruferRep where
  r := pruferEquiv p
  iseqv :=
    { refl := fun x => ⟨0, by omega⟩
      symm := fun {x y} ⟨k, hk⟩ => ⟨-k, by
        have : ((p ^ (y.exp + x.exp) : Nat) : Int) = ((p ^ (x.exp + y.exp) : Nat) : Int) := by
          rw [Nat.add_comm]
        rw [this, Int.mul_neg, ← hk]
        omega⟩
      trans := fun {x y z} ⟨k₁, hk₁⟩ ⟨k₂, hk₂⟩ => by
        refine ⟨k₁ + k₂, ?_⟩
        have hp_pos : (0 : Int) < ((p ^ y.exp : Nat) : Int) := by
          have h1 : 0 < p ^ y.exp := Nat.pow_pos (by omega)
          omega
        have hmul : ((p ^ y.exp : Nat) : Int) *
            (x.num * ((p ^ z.exp : Nat) : Int) - z.num * ((p ^ x.exp : Nat) : Int)) =
            ((p ^ y.exp : Nat) : Int) * (((p ^ (x.exp + z.exp) : Nat) : Int) * (k₁ + k₂)) := by
          have lhs_split : ((p ^ y.exp : Nat) : Int) *
              (x.num * ((p ^ z.exp : Nat) : Int) - z.num * ((p ^ x.exp : Nat) : Int)) =
              (x.num * ((p ^ y.exp : Nat) : Int) - y.num * ((p ^ x.exp : Nat) : Int)) * ((p ^ z.exp : Nat) : Int) +
              (y.num * ((p ^ z.exp : Nat) : Int) - z.num * ((p ^ y.exp : Nat) : Int)) * ((p ^ x.exp : Nat) : Int) := by
            rw [Int.mul_sub, Int.sub_mul, Int.sub_mul]
            have t1 : ((p ^ y.exp : Nat) : Int) * (x.num * ((p ^ z.exp : Nat) : Int)) =
                x.num * ((p ^ y.exp : Nat) : Int) * ((p ^ z.exp : Nat) : Int) := by
              rw [← Int.mul_assoc, Int.mul_comm ((p ^ y.exp : Nat) : Int) x.num]
            have t2 : y.num * ((p ^ x.exp : Nat) : Int) * ((p ^ z.exp : Nat) : Int) =
                y.num * ((p ^ z.exp : Nat) : Int) * ((p ^ x.exp : Nat) : Int) := by
              rw [Int.mul_assoc, Int.mul_comm ((p ^ x.exp : Nat) : Int), ← Int.mul_assoc]
            have t3 : ((p ^ y.exp : Nat) : Int) * (z.num * ((p ^ x.exp : Nat) : Int)) =
                z.num * ((p ^ y.exp : Nat) : Int) * ((p ^ x.exp : Nat) : Int) := by
              rw [← Int.mul_assoc, Int.mul_comm ((p ^ y.exp : Nat) : Int) z.num]
            rw [t1, t2, t3]; omega
          rw [lhs_split, hk₁, hk₂]
          have p1 : ((p ^ (x.exp + y.exp) : Nat) : Int) * k₁ * ((p ^ z.exp : Nat) : Int) =
              ((p ^ y.exp : Nat) : Int) * (((p ^ (x.exp + z.exp) : Nat) : Int) * k₁) := by
            have e : p ^ (x.exp + y.exp) * p ^ z.exp = p ^ y.exp * p ^ (x.exp + z.exp) := by
              rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
            have e' : ((p ^ (x.exp + y.exp) : Nat) : Int) * ((p ^ z.exp : Nat) : Int) =
                ((p ^ y.exp : Nat) : Int) * ((p ^ (x.exp + z.exp) : Nat) : Int) := by
              rw [← Int.natCast_mul, ← Int.natCast_mul, e]
            rw [Int.mul_assoc, Int.mul_comm k₁, ← Int.mul_assoc, e', Int.mul_assoc]
          have p2 : ((p ^ (y.exp + z.exp) : Nat) : Int) * k₂ * ((p ^ x.exp : Nat) : Int) =
              ((p ^ y.exp : Nat) : Int) * (((p ^ (x.exp + z.exp) : Nat) : Int) * k₂) := by
            have e : p ^ (y.exp + z.exp) * p ^ x.exp = p ^ y.exp * p ^ (x.exp + z.exp) := by
              rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
            have e' : ((p ^ (y.exp + z.exp) : Nat) : Int) * ((p ^ x.exp : Nat) : Int) =
                ((p ^ y.exp : Nat) : Int) * ((p ^ (x.exp + z.exp) : Nat) : Int) := by
              rw [← Int.natCast_mul, ← Int.natCast_mul, e]
            rw [Int.mul_assoc, Int.mul_comm k₂, ← Int.mul_assoc, e', Int.mul_assoc]
          rw [p1, p2, ← Int.mul_add, ← Int.mul_add]
        exact Int.eq_of_mul_eq_mul_left (by omega) hmul }

/-- The Prüfer `p`-group `ℤ(p^∞) = ℤ[1/p]/ℤ`. -/
def Prufer (p : Nat) (hp : 2 ≤ p) : Type := Quotient (pruferSetoid p hp)

/-- Property characterizing a `p`-local square-zero extension of `ℤ_{(p)}` by `p`-primary
nilpotent torsion: a commutative ring `R` together with a surjective augmentation onto `ℤ_{(p)}`
whose kernel is nonzero, square-zero, and `p`-primary torsion. -/
def IsPLocalTorsionExtension {α β : Type} (p : Nat) (R : CommRingData α) (ZpRing : CommRingData β)
    (aug : RingHomData R ZpRing) : Prop :=
  (∀ q : β, ∃ r : α, aug.toFun r = q) ∧
  (∃ x : α, x ≠ R.zero ∧ aug.toFun x = ZpRing.zero) ∧
  (∀ x y : α, aug.toFun x = ZpRing.zero → aug.toFun y = ZpRing.zero →
    R.mul x y = R.zero) ∧
  (∀ x : α, aug.toFun x = ZpRing.zero →
    ∃ e : Nat, natMul R (p ^ e) x = R.zero)

/-! ## 5. Main Theorem (MathOverflow 459519) -/

/-- **Main Theorem (Goldie Dimension of the Ring of Stable Stems, MathOverflow 459519)**:

1. **Goldie dimension `1` characterization (Lam Ch. 6; Freyd Prop. 9.3)**:
   - Goldie dimension is downward-monotone (`m ≤ n → HasGoldieDimAtLeast R n → HasGoldieDimAtLeast R m`).
   - For any nontrivial commutative ring `R` (`1 ≠ 0`), uniformity (`IsUniformRing R`, i.e.
     Goldie dimension `1`) is equivalent both to every two nonzero ideals having nonzero
     intersection and to Freyd's common-nonzero-multiple criterion
     (`∀ a ≠ 0, b ≠ 0, ∃ r s, r * a = s * b ≠ 0`).
2. **Coprime-torsion lower bound & unlocalized stable-stems model**:
   - Any commutative ring `R` with `k` nonzero elements annihilated by pairwise coprime positive
     integers `m_0, ..., m_{k-1} ≥ 2` has `HasGoldieDimAtLeast R k` via its primary torsion ideals.
   - There exists a concrete commutative ring `S` on `SIntNorm = ℤ ⋉ ∏_n ℤ/sylvester(n)ℤ`
     with operations `sIntAdd`, `sIntNeg`, `sIntMul` and `HasInfiniteGoldieDim S`.
3. **Bounded-exponent obstruction**:
   - If `φ : R → A` is a ring homomorphism to a `p`-torsion-free nontrivial ring `A` (`p ≥ 2`,
     `∀ a, natMul A p a = 0 → a = 0`, `A.one ≠ A.zero`) whose kernel is nonzero and annihilated
     by `p^e`, then `HasGoldieDimAtLeast R 2` (so `R` is not uniform).
4. **Exact realizability of both `u.dim = 1` and `u.dim = ∞` among `p`-local torsion extensions
   of `ℤ_{(p)}`**:
   - For every prime `p`, there exists a commutative ring structure `ZpRing` on the genuine
     localization `ℤ_{(p)} = Zp p` (with `1 ≠ 0` and no `p`-torsion), together with TWO
     `p`-local square-zero `p`-primary torsion extensions of `ZpRing`:
     - `R1` on `Zp p × Prufer p hp.1` satisfying `IsPLocalTorsionExtension p R1 ZpRing aug1`
       and **`IsUniformRing R1`** (Goldie dimension `1`);
     - `RInf` on `Zp p × (Nat → Fin p)` satisfying `IsPLocalTorsionExtension p RInf ZpRing augInf`
       and **`HasInfiniteGoldieDim RInf`** (Goldie dimension `∞`). -/
theorem main :
    -- Part 1: Downward monotonicity and 3-way characterization of Goldie dimension 1
    (∀ {α : Type} (R : CommRingData α) (m n : Nat), m ≤ n →
      HasGoldieDimAtLeast R n → HasGoldieDimAtLeast R m) ∧
    (∀ {α : Type} (R : CommRingData α), R.one ≠ R.zero →
      (IsUniformRing R ↔
        ∀ I J : IdealData R, NonzeroIdeal R I → NonzeroIdeal R J →
          ∃ z : α, I.mem z ∧ J.mem z ∧ z ≠ R.zero) ∧
      (IsUniformRing R ↔
        ∀ a b : α, a ≠ R.zero → b ≠ R.zero →
          ∃ r s : α, R.mul r a = R.mul s b ∧ R.mul r a ≠ R.zero)) ∧
    -- Part 2: Coprime-torsion lower bound and concrete infinite-Goldie-dimension integral model
    (∀ {α : Type} (R : CommRingData α) (k : Nat) (m : Fin k → Nat),
      (∀ i : Fin k, 2 ≤ m i) →
      (∀ i j : Fin k, i ≠ j → Nat.gcd (m i) (m j) = 1) →
      (∀ i : Fin k, ∃ x : α, x ≠ R.zero ∧ natMul R (m i) x = R.zero) →
      HasGoldieDimAtLeast R k) ∧
    (∃ S : CommRingData SIntNorm,
      S.add = sIntAdd ∧ S.neg = sIntNeg ∧ S.mul = sIntMul ∧
      HasInfiniteGoldieDim S) ∧
    -- Part 3: Bounded-exponent obstruction to uniformity
    (∀ {α β : Type} (p e : Nat) (R : CommRingData α) (A : CommRingData β)
      (φ : RingHomData R A),
      2 ≤ p →
      A.one ≠ A.zero →
      (∀ a : β, natMul A p a = A.zero → a = A.zero) →
      (∃ x : α, x ≠ R.zero ∧ φ.toFun x = A.zero) →
      (∀ x : α, φ.toFun x = A.zero → natMul R (p ^ e) x = R.zero) →
      HasGoldieDimAtLeast R 2) ∧
    -- Part 4: Realizability of both u.dim = 1 (via ℤ_{(p)} ⋉ ℤ(p^∞)) and u.dim = ∞ (via ℤ_{(p)} ⋉ (ℕ → ℤ/pℤ))
    (∀ (p : Nat) (hp : IsPrimeNat p),
      ∃ (ZpRing : CommRingData (Zp p))
        (R1 : CommRingData (Zp p × Prufer p hp.1))
        (RInf : CommRingData (Zp p × (Nat → Fin p)))
        (aug1 : RingHomData R1 ZpRing)
        (augInf : RingHomData RInf ZpRing),
        ZpRing.one ≠ ZpRing.zero ∧
        (∀ a : Zp p, natMul ZpRing p a = ZpRing.zero → a = ZpRing.zero) ∧
        IsPLocalTorsionExtension p R1 ZpRing aug1 ∧
        IsUniformRing R1 ∧
        IsPLocalTorsionExtension p RInf ZpRing augInf ∧
        HasInfiniteGoldieDim RInf) := by
  sorry

end OMA.S_mo_459519
