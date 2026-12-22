import Mathlib.Logic.Basic

/-!
# Problem mo-330158: If Omega f is an E_*-equivalence, then is Omega^2 f an E_*-equivalence?

We formalize pointed simplicial sets, the Kan loop space functor `Omega` (and iterated loop
space `Omega^2`), Eilenberg-MacLane simplicial sets `K(A, 0)`, `K(A, 1)`, `K(A, 2)` via
normalized simplicial cocycles, ordinary simplicial homology `H_n(X; R)` over any commutative
ring `R`, and `2(p^h - 1)`-periodic `F_p`-homology (modeling the coefficient periodicity of
Morava `K`-theory `K(h)`).

The main theorem establishes:
1. Strict loop-space isomorphisms `Omega K(A, 2) ≅ K(A, 1)` and `Omega^2 K(A, 2) ≅ K(A, 0)`
   for every abelian group `A`.
2. A general disproof over every nontrivial commutative ring `R` in which some integer `q >= 2`
   is invertible: the canonical map `f : K(Z/qZ, 2) -> *` has `Omega f` an `H_*(-; R)`-equivalence
   while `Omega^2 f` is not an `H_*(-; R)`-equivalence.
3. Concrete counterexamples for rational homology `H_*(-; Q)` (a PID, showing the Serre
   spectral sequence argument fails without simple connectivity of `Omega X`) and mod-`p`
   homology `H_*(-; Z/pZ)` for every `p >= 2`.
4. Concrete counterexamples for `2(p^h - 1)`-periodic `F_p`-homology for every `p >= 2` and
   height `h >= 1`.
5. Positive contrast for integral homology `H_*(-; Z)`: on `f : K(A, 2) -> *`, `Omega f` is an
   `H_*(-; Z)`-equivalence iff `A` is trivial iff `Omega^2 f` is an `H_*(-; Z)`-equivalence.
-/

namespace OMA.S_mo_330158

/-! ## Section 1: Abelian Groups and Commutative Rings -/

/-- First-principles abelian group structure. -/
structure AbGroupData where
  carrier : Type
  zero : carrier
  add : carrier → carrier → carrier
  neg : carrier → carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_zero : ∀ a, add a zero = a
  add_left_neg : ∀ a, add (neg a) a = zero
  add_comm : ∀ a b, add a b = add b a

/-- Cyclic abelian group `Z / qZ` for `q > 0`. -/
def zmodAb (q : Nat) (hq : 0 < q) : AbGroupData where
  carrier := Fin q
  zero := ⟨0, hq⟩
  add a b := ⟨(a.val + b.val) % q, Nat.mod_lt _ hq⟩
  neg a := ⟨(q - a.val % q) % q, Nat.mod_lt _ hq⟩
  add_assoc a b c := by
    apply Fin.ext
    change ((a.val + b.val) % q + c.val) % q = (a.val + (b.val + c.val) % q) % q
    rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]
  zero_add a := by
    apply Fin.ext
    simp [Nat.mod_eq_of_lt a.isLt]
  add_zero a := by
    apply Fin.ext
    simp [Nat.mod_eq_of_lt a.isLt]
  add_left_neg a := by
    apply Fin.ext
    have hlt : a.val < q := a.isLt
    rw [Nat.mod_eq_of_lt hlt]
    change ((q - a.val) % q + a.val) % q = 0
    cases ha : a.val with
    | zero => simp
    | succ k =>
      have hk : q - (k + 1) < q := by omega
      rw [Nat.mod_eq_of_lt hk]
      have hsum : q - (k + 1) + (k + 1) = q := by omega
      rw [hsum, Nat.mod_self]
  add_comm a b := by
    apply Fin.ext
    simp [Nat.add_comm]

/-- First-principles commutative ring with unity. -/
structure CommRingData where
  carrier : Type
  zero : carrier
  one : carrier
  add : carrier → carrier → carrier
  neg : carrier → carrier
  mul : carrier → carrier → carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_zero : ∀ a, add a zero = a
  add_left_neg : ∀ a, add (neg a) a = zero
  add_comm : ∀ a b, add a b = add b a
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  mul_comm : ∀ a b, mul a b = mul b a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)

/-- Ring nontriviality (`1 != 0`). -/
def CommRingData.Nontrivial (R : CommRingData) : Prop :=
  R.one ≠ R.zero

/-- Natural number cast into a commutative ring. -/
def CommRingData.natCast (R : CommRingData) : Nat → R.carrier
  | 0 => R.zero
  | n + 1 => R.add (R.natCast n) R.one

/-- Multiplicative invertibility in a commutative ring. -/
def CommRingData.IsUnit (R : CommRingData) (x : R.carrier) : Prop :=
  ∃ y : R.carrier, R.mul x y = R.one

/-- The ring of integers `Z`. -/
def intRing : CommRingData where
  carrier := Int
  zero := 0
  one := 1
  add := Int.add
  neg := Int.neg
  mul := Int.mul
  add_assoc := Int.add_assoc
  zero_add := Int.zero_add
  add_zero := Int.add_zero
  add_left_neg := Int.add_left_neg
  add_comm := Int.add_comm
  mul_assoc := Int.mul_assoc
  one_mul := Int.one_mul
  mul_one := Int.mul_one
  mul_comm := Int.mul_comm
  left_distrib := Int.mul_add

/-- Equivalence relation on pairs `(num, den - 1)` defining the rational numbers `Q`. -/
def RatRel (a b : Int × Nat) : Prop :=
  a.1 * Int.ofNat (b.2 + 1) = b.1 * Int.ofNat (a.2 + 1)

/-- The field of rational numbers `Q` as a quotient of `Int × Nat`. -/
def RatQ : Type := Quot RatRel

/-- Addition on `RatQ`. -/
def ratAdd : RatQ → RatQ → RatQ :=
  Quot.lift
    (fun a => Quot.lift
      (fun b => Quot.mk RatRel
        (a.1 * Int.ofNat (b.2 + 1) + b.1 * Int.ofNat (a.2 + 1),
         (a.2 + 1) * (b.2 + 1) - 1))
      (by
        intro b₁ b₂ hb
        apply Quot.sound
        have h1 : ((a.2 + 1) * (b₁.2 + 1) - 1) + 1 = (a.2 + 1) * (b₁.2 + 1) := by
          have : 0 < (a.2 + 1) * (b₁.2 + 1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
          omega
        have h2 : ((a.2 + 1) * (b₂.2 + 1) - 1) + 1 = (a.2 + 1) * (b₂.2 + 1) := by
          have : 0 < (a.2 + 1) * (b₂.2 + 1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
          omega
        have hmul : ∀ m k : Nat, Int.ofNat (m * k) = Int.ofNat m * Int.ofNat k :=
          fun _ _ => rfl
        change (a.1 * Int.ofNat (b₁.2 + 1) + b₁.1 * Int.ofNat (a.2 + 1)) *
            Int.ofNat (((a.2 + 1) * (b₂.2 + 1) - 1) + 1) =
          (a.1 * Int.ofNat (b₂.2 + 1) + b₂.1 * Int.ofNat (a.2 + 1)) *
            Int.ofNat (((a.2 + 1) * (b₁.2 + 1) - 1) + 1)
        rw [h1, h2, hmul, hmul, Int.add_mul, Int.add_mul]
        have hb' : b₁.1 * Int.ofNat (b₂.2 + 1) = b₂.1 * Int.ofNat (b₁.2 + 1) := hb
        have t1 : a.1 * Int.ofNat (b₁.2 + 1) * (Int.ofNat (a.2 + 1) * Int.ofNat (b₂.2 + 1)) =
            a.1 * Int.ofNat (b₂.2 + 1) * (Int.ofNat (a.2 + 1) * Int.ofNat (b₁.2 + 1)) := by
          simp only [Int.mul_assoc]
          congr 1
          rw [Int.mul_left_comm (Int.ofNat (b₁.2 + 1)), Int.mul_left_comm (Int.ofNat (b₂.2 + 1))]
          congr 1
          exact Int.mul_comm _ _
        have t2 : b₁.1 * Int.ofNat (a.2 + 1) * (Int.ofNat (a.2 + 1) * Int.ofNat (b₂.2 + 1)) =
            b₂.1 * Int.ofNat (a.2 + 1) * (Int.ofNat (a.2 + 1) * Int.ofNat (b₁.2 + 1)) := by
          have s1 : b₁.1 * Int.ofNat (a.2 + 1) * (Int.ofNat (a.2 + 1) * Int.ofNat (b₂.2 + 1)) =
              (b₁.1 * Int.ofNat (b₂.2 + 1)) * (Int.ofNat (a.2 + 1) * Int.ofNat (a.2 + 1)) := by
            rw [Int.mul_assoc b₁.1, Int.mul_comm (Int.ofNat (a.2 + 1)) (Int.ofNat (b₂.2 + 1)),
              ← Int.mul_assoc (Int.ofNat (a.2 + 1)), Int.mul_comm (Int.ofNat (a.2 + 1)) (Int.ofNat (b₂.2 + 1)),
              Int.mul_assoc (Int.ofNat (b₂.2 + 1)), ← Int.mul_assoc b₁.1]
          have s2 : b₂.1 * Int.ofNat (a.2 + 1) * (Int.ofNat (a.2 + 1) * Int.ofNat (b₁.2 + 1)) =
              (b₂.1 * Int.ofNat (b₁.2 + 1)) * (Int.ofNat (a.2 + 1) * Int.ofNat (a.2 + 1)) := by
            rw [Int.mul_assoc b₂.1, Int.mul_comm (Int.ofNat (a.2 + 1)) (Int.ofNat (b₁.2 + 1)),
              ← Int.mul_assoc (Int.ofNat (a.2 + 1)), Int.mul_comm (Int.ofNat (a.2 + 1)) (Int.ofNat (b₁.2 + 1)),
              Int.mul_assoc (Int.ofNat (b₁.2 + 1)), ← Int.mul_assoc b₂.1]
          rw [s1, s2, hb']
        rw [t1, t2]))
    (by
      intro a₁ a₂ ha
      funext y
      refine @Quot.ind _ _ (fun q => _ = _) (fun b => ?_) y
      apply Quot.sound
      have h1 : ((a₁.2 + 1) * (b.2 + 1) - 1) + 1 = (a₁.2 + 1) * (b.2 + 1) := by
        have : 0 < (a₁.2 + 1) * (b.2 + 1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
        omega
      have h2 : ((a₂.2 + 1) * (b.2 + 1) - 1) + 1 = (a₂.2 + 1) * (b.2 + 1) := by
        have : 0 < (a₂.2 + 1) * (b.2 + 1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
        omega
      have hmul : ∀ m k : Nat, Int.ofNat (m * k) = Int.ofNat m * Int.ofNat k :=
        fun _ _ => rfl
      change (a₁.1 * Int.ofNat (b.2 + 1) + b.1 * Int.ofNat (a₁.2 + 1)) *
          Int.ofNat (((a₂.2 + 1) * (b.2 + 1) - 1) + 1) =
        (a₂.1 * Int.ofNat (b.2 + 1) + b.1 * Int.ofNat (a₂.2 + 1)) *
          Int.ofNat (((a₁.2 + 1) * (b.2 + 1) - 1) + 1)
      rw [h1, h2, hmul, hmul, Int.add_mul, Int.add_mul]
      have ha' : a₁.1 * Int.ofNat (a₂.2 + 1) = a₂.1 * Int.ofNat (a₁.2 + 1) := ha
      have t1 : a₁.1 * Int.ofNat (b.2 + 1) * (Int.ofNat (a₂.2 + 1) * Int.ofNat (b.2 + 1)) =
          a₂.1 * Int.ofNat (b.2 + 1) * (Int.ofNat (a₁.2 + 1) * Int.ofNat (b.2 + 1)) := by
        have s1 : a₁.1 * Int.ofNat (b.2 + 1) * (Int.ofNat (a₂.2 + 1) * Int.ofNat (b.2 + 1)) =
            (a₁.1 * Int.ofNat (a₂.2 + 1)) * (Int.ofNat (b.2 + 1) * Int.ofNat (b.2 + 1)) := by
          simp only [Int.mul_assoc]
          rw [Int.mul_left_comm (Int.ofNat (b.2 + 1))]
        have s2 : a₂.1 * Int.ofNat (b.2 + 1) * (Int.ofNat (a₁.2 + 1) * Int.ofNat (b.2 + 1)) =
            (a₂.1 * Int.ofNat (a₁.2 + 1)) * (Int.ofNat (b.2 + 1) * Int.ofNat (b.2 + 1)) := by
          simp only [Int.mul_assoc]
          rw [Int.mul_left_comm (Int.ofNat (b.2 + 1))]
        rw [s1, s2, ha']
      have t2 : b.1 * Int.ofNat (a₁.2 + 1) * (Int.ofNat (a₂.2 + 1) * Int.ofNat (b.2 + 1)) =
          b.1 * Int.ofNat (a₂.2 + 1) * (Int.ofNat (a₁.2 + 1) * Int.ofNat (b.2 + 1)) := by
        simp only [Int.mul_assoc]
        congr 1
        rw [Int.mul_left_comm (Int.ofNat (a₁.2 + 1))]
      rw [t1, t2])

/-- Negation on `RatQ`. -/
def ratNeg : RatQ → RatQ :=
  Quot.lift (fun a => Quot.mk RatRel (-a.1, a.2)) (by
    intro a₁ a₂ ha
    apply Quot.sound
    change (-a₁.1) * Int.ofNat (a₂.2 + 1) = (-a₂.1) * Int.ofNat (a₁.2 + 1)
    rw [Int.neg_mul, Int.neg_mul, ha])

/-- Multiplication on `RatQ`. -/
def ratMul : RatQ → RatQ → RatQ :=
  Quot.lift
    (fun a => Quot.lift
      (fun b => Quot.mk RatRel (a.1 * b.1, (a.2 + 1) * (b.2 + 1) - 1))
      (by
        intro b₁ b₂ hb
        apply Quot.sound
        have h1 : ((a.2 + 1) * (b₁.2 + 1) - 1) + 1 = (a.2 + 1) * (b₁.2 + 1) := by
          have : 0 < (a.2 + 1) * (b₁.2 + 1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
          omega
        have h2 : ((a.2 + 1) * (b₂.2 + 1) - 1) + 1 = (a.2 + 1) * (b₂.2 + 1) := by
          have : 0 < (a.2 + 1) * (b₂.2 + 1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
          omega
        have hmul : ∀ m k : Nat, Int.ofNat (m * k) = Int.ofNat m * Int.ofNat k :=
          fun _ _ => rfl
        change (a.1 * b₁.1) * Int.ofNat (((a.2 + 1) * (b₂.2 + 1) - 1) + 1) =
          (a.1 * b₂.1) * Int.ofNat (((a.2 + 1) * (b₁.2 + 1) - 1) + 1)
        rw [h1, h2, hmul, hmul]
        have hb' : b₁.1 * Int.ofNat (b₂.2 + 1) = b₂.1 * Int.ofNat (b₁.2 + 1) := hb
        simp only [Int.mul_assoc]
        congr 1
        rw [Int.mul_left_comm b₁.1, Int.mul_left_comm b₂.1, hb']))
    (by
      intro a₁ a₂ ha
      funext y
      refine @Quot.ind _ _ (fun q => _ = _) (fun b => ?_) y
      apply Quot.sound
      have h1 : ((a₁.2 + 1) * (b.2 + 1) - 1) + 1 = (a₁.2 + 1) * (b.2 + 1) := by
        have : 0 < (a₁.2 + 1) * (b.2 + 1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
        omega
      have h2 : ((a₂.2 + 1) * (b.2 + 1) - 1) + 1 = (a₂.2 + 1) * (b.2 + 1) := by
        have : 0 < (a₂.2 + 1) * (b.2 + 1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
        omega
      have hmul : ∀ m k : Nat, Int.ofNat (m * k) = Int.ofNat m * Int.ofNat k :=
        fun _ _ => rfl
      change (a₁.1 * b.1) * Int.ofNat (((a₂.2 + 1) * (b.2 + 1) - 1) + 1) =
        (a₂.1 * b.1) * Int.ofNat (((a₁.2 + 1) * (b.2 + 1) - 1) + 1)
      rw [h1, h2, hmul, hmul]
      have ha' : a₁.1 * Int.ofNat (a₂.2 + 1) = a₂.1 * Int.ofNat (a₁.2 + 1) := ha
      have s1 : a₁.1 * b.1 * (Int.ofNat (a₂.2 + 1) * Int.ofNat (b.2 + 1)) =
          (a₁.1 * Int.ofNat (a₂.2 + 1)) * (b.1 * Int.ofNat (b.2 + 1)) := by
        simp only [Int.mul_assoc]; rw [Int.mul_left_comm b.1]
      have s2 : a₂.1 * b.1 * (Int.ofNat (a₁.2 + 1) * Int.ofNat (b.2 + 1)) =
          (a₂.1 * Int.ofNat (a₁.2 + 1)) * (b.1 * Int.ofNat (b.2 + 1)) := by
        simp only [Int.mul_assoc]; rw [Int.mul_left_comm b.1]
      rw [s1, s2, ha'])

/-- The commutative ring of rational numbers `Q`. -/
def ratRing : CommRingData where
  carrier := RatQ
  zero := Quot.mk RatRel (0, 0)
  one := Quot.mk RatRel (1, 0)
  add := ratAdd
  neg := ratNeg
  mul := ratMul
  add_assoc x y z := by
    refine @Quot.ind _ _ (fun a => ratAdd (ratAdd a y) z = ratAdd a (ratAdd y z)) (fun a => ?_) x
    refine @Quot.ind _ _ (fun b => ratAdd (ratAdd (Quot.mk RatRel a) b) z =
      ratAdd (Quot.mk RatRel a) (ratAdd b z)) (fun b => ?_) y
    refine @Quot.ind _ _ (fun c => ratAdd (ratAdd (Quot.mk RatRel a) (Quot.mk RatRel b)) c =
      ratAdd (Quot.mk RatRel a) (ratAdd (Quot.mk RatRel b) c)) (fun c => ?_) z
    apply Quot.sound
    have hab : ((a.2 + 1) * (b.2 + 1) - 1) + 1 = (a.2 + 1) * (b.2 + 1) := by
      have : 0 < (a.2 + 1) * (b.2 + 1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _); omega
    have hbc : ((b.2 + 1) * (c.2 + 1) - 1) + 1 = (b.2 + 1) * (c.2 + 1) := by
      have : 0 < (b.2 + 1) * (c.2 + 1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _); omega
    have h1 : (((a.2 + 1) * (b.2 + 1)) * (c.2 + 1) - 1) + 1 =
        (a.2 + 1) * (b.2 + 1) * (c.2 + 1) := by
      have : 0 < (a.2 + 1) * (b.2 + 1) * (c.2 + 1) :=
        Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)) (Nat.succ_pos _); omega
    have h2 : ((a.2 + 1) * ((b.2 + 1) * (c.2 + 1)) - 1) + 1 =
        (a.2 + 1) * ((b.2 + 1) * (c.2 + 1)) := by
      have : 0 < (a.2 + 1) * ((b.2 + 1) * (c.2 + 1)) :=
        Nat.mul_pos (Nat.succ_pos _) (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)); omega
    have hmul : ∀ m k : Nat, Int.ofNat (m * k) = Int.ofNat m * Int.ofNat k := fun _ _ => rfl
    change ((a.1 * Int.ofNat (b.2 + 1) + b.1 * Int.ofNat (a.2 + 1)) * Int.ofNat (c.2 + 1) +
        c.1 * Int.ofNat (((a.2 + 1) * (b.2 + 1) - 1) + 1)) *
        Int.ofNat (((a.2 + 1) * ((b.2 + 1) * (c.2 + 1) - 1 + 1) - 1) + 1) =
      (a.1 * Int.ofNat (((b.2 + 1) * (c.2 + 1) - 1) + 1) +
        (b.1 * Int.ofNat (c.2 + 1) + c.1 * Int.ofNat (b.2 + 1)) * Int.ofNat (a.2 + 1)) *
        Int.ofNat ((((a.2 + 1) * (b.2 + 1) - 1 + 1) * (c.2 + 1) - 1) + 1)
    rw [hab, hbc, h1, h2]
    have hd : (a.2 + 1) * ((b.2 + 1) * (c.2 + 1)) = (a.2 + 1) * (b.2 + 1) * (c.2 + 1) :=
      (Nat.mul_assoc _ _ _).symm
    rw [hd]
    congr 1
    rw [hmul, hmul]
    simp only [Int.add_mul, Int.add_assoc, Int.mul_assoc]
    congr 1
    congr 1
    · congr 1; exact Int.mul_comm _ _
    · congr 1; exact Int.mul_comm _ _
  zero_add x := by
    refine @Quot.ind _ _ (fun a => ratAdd (Quot.mk RatRel (0, 0)) a = a) (fun a => ?_) x
    apply Quot.sound
    change (0 * Int.ofNat (a.2 + 1) + a.1 * Int.ofNat (0 + 1)) * Int.ofNat (a.2 + 1) =
      a.1 * Int.ofNat (((0 + 1) * (a.2 + 1) - 1) + 1)
    have h1 : ((0 + 1) * (a.2 + 1) - 1) + 1 = a.2 + 1 := by omega
    rw [h1]; simp
  add_zero x := by
    refine @Quot.ind _ _ (fun a => ratAdd a (Quot.mk RatRel (0, 0)) = a) (fun a => ?_) x
    apply Quot.sound
    change (a.1 * Int.ofNat (0 + 1) + 0 * Int.ofNat (a.2 + 1)) * Int.ofNat (a.2 + 1) =
      a.1 * Int.ofNat (((a.2 + 1) * (0 + 1) - 1) + 1)
    have h1 : ((a.2 + 1) * (0 + 1) - 1) + 1 = a.2 + 1 := by omega
    rw [h1]; simp
  add_left_neg x := by
    refine @Quot.ind _ _ (fun a => ratAdd (ratNeg a) a = Quot.mk RatRel (0, 0)) (fun a => ?_) x
    apply Quot.sound
    change ((-a.1) * Int.ofNat (a.2 + 1) + a.1 * Int.ofNat (a.2 + 1)) * Int.ofNat (0 + 1) =
      0 * Int.ofNat (((a.2 + 1) * (a.2 + 1) - 1) + 1)
    rw [Int.neg_mul, Int.add_left_neg]; simp
  add_comm x y := by
    refine @Quot.ind _ _ (fun a => ratAdd a y = ratAdd y a) (fun a => ?_) x
    refine @Quot.ind _ _ (fun b => ratAdd (Quot.mk RatRel a) b = ratAdd b (Quot.mk RatRel a)) (fun b => ?_) y
    apply Quot.sound
    have h1 : ((a.2 + 1) * (b.2 + 1) - 1) + 1 = (a.2 + 1) * (b.2 + 1) := by
      have : 0 < (a.2 + 1) * (b.2 + 1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _); omega
    have h2 : ((b.2 + 1) * (a.2 + 1) - 1) + 1 = (b.2 + 1) * (a.2 + 1) := by
      have : 0 < (b.2 + 1) * (a.2 + 1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _); omega
    change (a.1 * Int.ofNat (b.2 + 1) + b.1 * Int.ofNat (a.2 + 1)) * Int.ofNat (((b.2 + 1) * (a.2 + 1) - 1) + 1) =
      (b.1 * Int.ofNat (a.2 + 1) + a.1 * Int.ofNat (b.2 + 1)) * Int.ofNat (((a.2 + 1) * (b.2 + 1) - 1) + 1)
    rw [h1, h2, Nat.mul_comm (b.2 + 1), Int.add_comm]
  mul_assoc x y z := by
    refine @Quot.ind _ _ (fun a => ratMul (ratMul a y) z = ratMul a (ratMul y z)) (fun a => ?_) x
    refine @Quot.ind _ _ (fun b => ratMul (ratMul (Quot.mk RatRel a) b) z =
      ratMul (Quot.mk RatRel a) (ratMul b z)) (fun b => ?_) y
    refine @Quot.ind _ _ (fun c => ratMul (ratMul (Quot.mk RatRel a) (Quot.mk RatRel b)) c =
      ratMul (Quot.mk RatRel a) (ratMul (Quot.mk RatRel b) c)) (fun c => ?_) z
    apply Quot.sound
    have hab : ((a.2 + 1) * (b.2 + 1) - 1) + 1 = (a.2 + 1) * (b.2 + 1) := by
      have : 0 < (a.2 + 1) * (b.2 + 1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _); omega
    have hbc : ((b.2 + 1) * (c.2 + 1) - 1) + 1 = (b.2 + 1) * (c.2 + 1) := by
      have : 0 < (b.2 + 1) * (c.2 + 1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _); omega
    have h1 : (((a.2 + 1) * (b.2 + 1)) * (c.2 + 1) - 1) + 1 =
        (a.2 + 1) * (b.2 + 1) * (c.2 + 1) := by
      have : 0 < (a.2 + 1) * (b.2 + 1) * (c.2 + 1) :=
        Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)) (Nat.succ_pos _); omega
    have h2 : ((a.2 + 1) * ((b.2 + 1) * (c.2 + 1)) - 1) + 1 =
        (a.2 + 1) * ((b.2 + 1) * (c.2 + 1)) := by
      have : 0 < (a.2 + 1) * ((b.2 + 1) * (c.2 + 1)) :=
        Nat.mul_pos (Nat.succ_pos _) (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)); omega
    change (a.1 * b.1 * c.1) * Int.ofNat (((a.2 + 1) * ((b.2 + 1) * (c.2 + 1) - 1 + 1) - 1) + 1) =
      (a.1 * (b.1 * c.1)) * Int.ofNat ((((a.2 + 1) * (b.2 + 1) - 1 + 1) * (c.2 + 1) - 1) + 1)
    rw [hab, hbc, h1, h2, Nat.mul_assoc, Int.mul_assoc a.1 b.1 c.1]
  one_mul x := by
    refine @Quot.ind _ _ (fun a => ratMul (Quot.mk RatRel (1, 0)) a = a) (fun a => ?_) x
    apply Quot.sound
    change (1 * a.1) * Int.ofNat (a.2 + 1) = a.1 * Int.ofNat (((0 + 1) * (a.2 + 1) - 1) + 1)
    have h1 : ((0 + 1) * (a.2 + 1) - 1) + 1 = a.2 + 1 := by omega
    rw [h1]; simp
  mul_one x := by
    refine @Quot.ind _ _ (fun a => ratMul a (Quot.mk RatRel (1, 0)) = a) (fun a => ?_) x
    apply Quot.sound
    change (a.1 * 1) * Int.ofNat (a.2 + 1) = a.1 * Int.ofNat (((a.2 + 1) * (0 + 1) - 1) + 1)
    have h1 : ((a.2 + 1) * (0 + 1) - 1) + 1 = a.2 + 1 := by omega
    rw [h1]; simp
  mul_comm x y := by
    refine @Quot.ind _ _ (fun a => ratMul a y = ratMul y a) (fun a => ?_) x
    refine @Quot.ind _ _ (fun b => ratMul (Quot.mk RatRel a) b = ratMul b (Quot.mk RatRel a)) (fun b => ?_) y
    apply Quot.sound
    have h1 : ((a.2 + 1) * (b.2 + 1) - 1) + 1 = (a.2 + 1) * (b.2 + 1) := by
      have : 0 < (a.2 + 1) * (b.2 + 1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _); omega
    have h2 : ((b.2 + 1) * (a.2 + 1) - 1) + 1 = (b.2 + 1) * (a.2 + 1) := by
      have : 0 < (b.2 + 1) * (a.2 + 1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _); omega
    change (a.1 * b.1) * Int.ofNat (((b.2 + 1) * (a.2 + 1) - 1) + 1) =
      (b.1 * a.1) * Int.ofNat (((a.2 + 1) * (b.2 + 1) - 1) + 1)
    rw [h1, h2, Nat.mul_comm (b.2 + 1), Int.mul_comm a.1]
  left_distrib x y z := by
    refine @Quot.ind _ _ (fun a => ratMul a (ratAdd y z) = ratAdd (ratMul a y) (ratMul a z)) (fun a => ?_) x
    refine @Quot.ind _ _ (fun b => ratMul (Quot.mk RatRel a) (ratAdd b z) =
      ratAdd (ratMul (Quot.mk RatRel a) b) (ratMul (Quot.mk RatRel a) z)) (fun b => ?_) y
    refine @Quot.ind _ _ (fun c => ratMul (Quot.mk RatRel a) (ratAdd (Quot.mk RatRel b) c) =
      ratAdd (ratMul (Quot.mk RatRel a) (Quot.mk RatRel b)) (ratMul (Quot.mk RatRel a) c)) (fun c => ?_) z
    apply Quot.sound
    have hab : ((a.2 + 1) * (b.2 + 1) - 1) + 1 = (a.2 + 1) * (b.2 + 1) := by
      have : 0 < (a.2 + 1) * (b.2 + 1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _); omega
    have hac : ((a.2 + 1) * (c.2 + 1) - 1) + 1 = (a.2 + 1) * (c.2 + 1) := by
      have : 0 < (a.2 + 1) * (c.2 + 1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _); omega
    have hbc : ((b.2 + 1) * (c.2 + 1) - 1) + 1 = (b.2 + 1) * (c.2 + 1) := by
      have : 0 < (b.2 + 1) * (c.2 + 1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _); omega
    have h1 : ((a.2 + 1) * ((b.2 + 1) * (c.2 + 1)) - 1) + 1 =
        (a.2 + 1) * ((b.2 + 1) * (c.2 + 1)) := by
      have : 0 < (a.2 + 1) * ((b.2 + 1) * (c.2 + 1)) :=
        Nat.mul_pos (Nat.succ_pos _) (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)); omega
    have h2 : (((a.2 + 1) * (b.2 + 1)) * ((a.2 + 1) * (c.2 + 1)) - 1) + 1 =
        ((a.2 + 1) * (b.2 + 1)) * ((a.2 + 1) * (c.2 + 1)) := by
      have : 0 < ((a.2 + 1) * (b.2 + 1)) * ((a.2 + 1) * (c.2 + 1)) :=
        Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))
          (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)); omega
    have hmul : ∀ m k : Nat, Int.ofNat (m * k) = Int.ofNat m * Int.ofNat k := fun _ _ => rfl
    change (a.1 * (b.1 * Int.ofNat (c.2 + 1) + c.1 * Int.ofNat (b.2 + 1))) *
        Int.ofNat ((((a.2 + 1) * (b.2 + 1) - 1 + 1) * ((a.2 + 1) * (c.2 + 1) - 1 + 1) - 1) + 1) =
      (a.1 * b.1 * Int.ofNat (((a.2 + 1) * (c.2 + 1) - 1) + 1) +
        a.1 * c.1 * Int.ofNat (((a.2 + 1) * (b.2 + 1) - 1) + 1)) *
        Int.ofNat (((a.2 + 1) * ((b.2 + 1) * (c.2 + 1) - 1 + 1) - 1) + 1)
    rw [hab, hac, hbc, h1, h2]
    simp only [hmul, Int.mul_add, Int.add_mul, Int.mul_assoc]
    congr 1
    · congr 1; congr 1
      rw [Int.mul_left_comm (Int.ofNat (c.2 + 1)) (Int.ofNat (a.2 + 1))]
      congr 1; congr 1
      rw [Int.mul_left_comm (Int.ofNat (b.2 + 1)) (Int.ofNat (a.2 + 1))]
    · congr 1; congr 1
      rw [Int.mul_left_comm (Int.ofNat (b.2 + 1)) (Int.ofNat (a.2 + 1))]
      congr 1; congr 1
      rw [Int.mul_left_comm (Int.ofNat (b.2 + 1)) (Int.ofNat (a.2 + 1))]

/-- The commutative ring `Z / pZ` for `p > 1`. -/
def zmodRing (p : Nat) (hp : 1 < p) : CommRingData where
  carrier := Fin p
  zero := ⟨0, by omega⟩
  one := ⟨1, hp⟩
  add a b := ⟨(a.val + b.val) % p, Nat.mod_lt _ (by omega)⟩
  neg a := ⟨(p - a.val % p) % p, Nat.mod_lt _ (by omega)⟩
  mul a b := ⟨(a.val * b.val) % p, Nat.mod_lt _ (by omega)⟩
  add_assoc a b c := by
    apply Fin.ext
    change ((a.val + b.val) % p + c.val) % p = (a.val + (b.val + c.val) % p) % p
    rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]
  zero_add a := by
    apply Fin.ext; simp [Nat.mod_eq_of_lt a.isLt]
  add_zero a := by
    apply Fin.ext; simp [Nat.mod_eq_of_lt a.isLt]
  add_left_neg a := by
    apply Fin.ext
    have hlt : a.val < p := a.isLt
    rw [Nat.mod_eq_of_lt hlt]
    change ((p - a.val) % p + a.val) % p = 0
    cases ha : a.val with
    | zero => simp
    | succ k =>
      have hk : p - (k + 1) < p := by omega
      rw [Nat.mod_eq_of_lt hk]
      have hsum : p - (k + 1) + (k + 1) = p := by omega
      rw [hsum, Nat.mod_self]
  add_comm a b := by
    apply Fin.ext; simp [Nat.add_comm]
  mul_assoc a b c := by
    apply Fin.ext
    change ((a.val * b.val) % p * c.val) % p = (a.val * ((b.val * c.val) % p)) % p
    rw [Nat.mod_mul_mod, Nat.mul_mod_mod, Nat.mul_assoc]
  one_mul a := by
    apply Fin.ext; simp [Nat.mod_eq_of_lt a.isLt]
  mul_one a := by
    apply Fin.ext; simp [Nat.mod_eq_of_lt a.isLt]
  mul_comm a b := by
    apply Fin.ext; simp [Nat.mul_comm]
  left_distrib a b c := by
    apply Fin.ext
    change (a.val * ((b.val + c.val) % p)) % p = ((a.val * b.val) % p + (a.val * c.val) % p) % p
    rw [Nat.mul_mod_mod, Nat.mul_add, Nat.add_mod]

/-! ## Section 2: Pointed Simplicial Sets and Kan Loop Space -/

/-- Cosimplicial coface map `delta_i : Fin (n + 1) -> Fin (n + 2)` skipping `i`. -/
def finDelta {n : Nat} (i : Fin (n + 2)) (j : Fin (n + 1)) : Fin (n + 2) :=
  if j.val < i.val then ⟨j.val, by omega⟩ else ⟨j.val + 1, by omega⟩

/-- Cosimplicial codegeneracy map `sigma_i : Fin (n + 2) -> Fin (n + 1)` collapsing `i, i+1`. -/
def finSigma {n : Nat} (i : Fin (n + 1)) (j : Fin (n + 2)) : Fin (n + 1) :=
  if h : j.val ≤ i.val then ⟨j.val, by have := i.isLt; omega⟩ else ⟨j.val - 1, by omega⟩

/-- First-principles pointed simplicial set with all five simplicial identities. -/
structure PointedSSet where
  obj : Nat → Type
  face : ∀ {n : Nat}, Fin (n + 2) → obj (n + 1) → obj n
  degen : ∀ {n : Nat}, Fin (n + 1) → obj n → obj (n + 1)
  pt : obj 0
  face_face : ∀ {n : Nat} (i : Fin (n + 2)) (j : Fin (n + 3)), i.val < j.val →
    ∀ x : obj (n + 2),
      face i (face j x) = face ⟨j.val - 1, by omega⟩ (face ⟨i.val, by omega⟩ x)
  degen_degen : ∀ {n : Nat} (i j : Fin (n + 1)), i.val ≤ j.val →
    ∀ x : obj n,
      degen ⟨i.val, by omega⟩ (degen j x) = degen ⟨j.val + 1, by omega⟩ (degen i x)
  face_degen_lt : ∀ {n : Nat} (i : Fin (n + 3)) (j : Fin (n + 2)) (_ : i.val < j.val),
    ∀ x : obj (n + 1),
      face i (degen j x) = degen ⟨j.val - 1, by omega⟩ (face ⟨i.val, by have := j.isLt; omega⟩ x)
  face_degen_eq : ∀ {n : Nat} (i : Fin (n + 2)) (j : Fin (n + 1)),
    (i.val = j.val ∨ i.val = j.val + 1) →
    ∀ x : obj n, face i (degen j x) = x
  face_degen_gt : ∀ {n : Nat} (i : Fin (n + 3)) (j : Fin (n + 2)) (_ : j.val + 1 < i.val),
    ∀ x : obj (n + 1),
      face i (degen j x) = degen ⟨j.val, by have := i.isLt; omega⟩ (face ⟨i.val - 1, by omega⟩ x)

/-- Degenerate basepoint `n`-simplex `s_0^n(*)`. -/
def PointedSSet.ptAt (X : PointedSSet) : (n : Nat) → X.obj n
  | 0 => X.pt
  | n + 1 => X.degen ⟨0, Nat.succ_pos n⟩ (X.ptAt n)

/-- Morphism of pointed simplicial sets. -/
structure PointedSSetMap (X Y : PointedSSet) where
  map : ∀ n : Nat, X.obj n → Y.obj n
  map_face : ∀ {n : Nat} (i : Fin (n + 2)) (x : X.obj (n + 1)),
    map n (X.face i x) = Y.face i (map (n + 1) x)
  map_degen : ∀ {n : Nat} (i : Fin (n + 1)) (x : X.obj n),
    map (n + 1) (X.degen i x) = Y.degen i (map n x)
  map_pt : map 0 X.pt = Y.pt

/-- Strict isomorphism of pointed simplicial sets. -/
structure PointedSSetIso (X Y : PointedSSet) where
  toFun : PointedSSetMap X Y
  invFun : PointedSSetMap Y X
  left_inv : ∀ n x, invFun.map n (toFun.map n x) = x
  right_inv : ∀ n y, toFun.map n (invFun.map n y) = y

/-- The terminal one-point simplicial set `*`. -/
def ptSSet : PointedSSet where
  obj _ := Unit
  face _ _ := ()
  degen _ _ := ()
  pt := ()
  face_face _ _ _ _ := rfl
  degen_degen _ _ _ _ := rfl
  face_degen_lt _ _ _ _ := rfl
  face_degen_eq _ _ _ _ := rfl
  face_degen_gt _ _ _ _ := rfl

/-- Unique pointed map to the terminal simplicial set `*`. -/
def terminalMap (X : PointedSSet) : PointedSSetMap X ptSSet where
  map _ _ := ()
  map_face _ _ := rfl
  map_degen _ _ := rfl
  map_pt := rfl

/-- Kan simplicial loop space `Omega X`: `(Omega X)_n = { x in X_{n+1} | d_0 x = *_n }`
with shifted face maps `d_i^Omega = d_{i+1}` and degeneracies `s_i^Omega = s_{i+1}`. -/
def loopSpace (X : PointedSSet) : PointedSSet :=
  let face_ptAt : ∀ (n : Nat) (i : Fin (n + 2)), X.face i (X.ptAt (n + 1)) = X.ptAt n := by
    intro n
    induction n with
    | zero =>
      intro i
      apply X.face_degen_eq i ⟨0, by omega⟩
      have hi : i.val < 2 := i.isLt
      omega
    | succ k ih =>
      intro i
      by_cases h : i.val ≤ 1
      · apply X.face_degen_eq i ⟨0, Nat.succ_pos (k + 1)⟩
        dsimp only; omega
      · have hgt : (0 : Nat) + 1 < i.val := by omega
        change X.face i (X.degen ⟨0, Nat.succ_pos (k + 1)⟩ (X.ptAt (k + 1))) =
          X.degen ⟨0, Nat.succ_pos k⟩ (X.ptAt k)
        rw [X.face_degen_gt i ⟨0, Nat.succ_pos (k + 1)⟩ hgt (X.ptAt (k + 1))]
        rw [ih ⟨i.val - 1, by omega⟩]
  let degen_ptAt : ∀ (n : Nat) (i : Fin (n + 1)), X.degen i (X.ptAt n) = X.ptAt (n + 1) := by
    intro n
    induction n with
    | zero =>
      intro i
      have hi : i = ⟨0, Nat.succ_pos 0⟩ := Fin.ext (by omega)
      rw [hi]; rfl
    | succ k ih =>
      intro i
      cases hi : i.val with
      | zero =>
        have h0 : i = ⟨0, Nat.succ_pos (k + 1)⟩ := Fin.ext hi
        rw [h0]; rfl
      | succ m =>
        have hle : (0 : Nat) ≤ m := Nat.zero_le m
        have heq : i = ⟨m + 1, by omega⟩ := Fin.ext hi
        rw [heq]
        change X.degen ⟨m + 1, by omega⟩ (X.degen ⟨0, Nat.succ_pos k⟩ (X.ptAt k)) =
          X.degen ⟨0, Nat.succ_pos (k + 1)⟩ (X.ptAt (k + 1))
        rw [← X.degen_degen ⟨0, Nat.succ_pos k⟩ ⟨m, by omega⟩ hle (X.ptAt k)]
        rw [ih ⟨m, by omega⟩]
  { obj := fun n => { x : X.obj (n + 1) // X.face ⟨0, Nat.succ_pos (n + 1)⟩ x = X.ptAt n }
    face := fun {n} i x =>
      ⟨X.face ⟨i.val + 1, by omega⟩ x.1, by
        have hff := X.face_face ⟨0, Nat.succ_pos (n + 1)⟩ ⟨i.val + 1, by omega⟩ (Nat.succ_pos i.val) x.1
        rw [hff]
        have hx : X.face ⟨(0 : Nat), by omega⟩ x.1 = X.ptAt (n + 1) := x.2
        rw [hx, face_ptAt]⟩
    degen := fun {n} i x =>
      ⟨X.degen ⟨i.val + 1, by omega⟩ x.1, by
        have hfd := X.face_degen_lt ⟨0, Nat.succ_pos (n + 2)⟩ ⟨i.val + 1, by omega⟩ (Nat.succ_pos i.val) x.1
        rw [hfd]
        have hx : X.face ⟨(0 : Nat), by omega⟩ x.1 = X.ptAt n := x.2
        rw [hx, degen_ptAt]⟩
    pt := ⟨X.ptAt 1, face_ptAt 0 ⟨0, by omega⟩⟩
    face_face := fun {n} i j hij x => by
      apply Subtype.ext
      dsimp only
      have h := X.face_face ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩
        (show i.val + 1 < j.val + 1 by omega) x.1
      rw [h]; congr 1; apply Fin.ext; dsimp only; omega
    degen_degen := fun {n} i j hij x => by
      apply Subtype.ext
      dsimp only
      exact X.degen_degen ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩
        (show i.val + 1 ≤ j.val + 1 by omega) x.1
    face_degen_lt := fun {n} i j hij x => by
      apply Subtype.ext
      dsimp only
      have h := X.face_degen_lt ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩
        (show i.val + 1 < j.val + 1 by omega) x.1
      rw [h]; congr 1; apply Fin.ext; dsimp only; omega
    face_degen_eq := fun {n} i j hij x => by
      apply Subtype.ext
      dsimp only
      exact X.face_degen_eq ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩
        (Or.elim hij (fun h => Or.inl (by dsimp only; omega))
          (fun h => Or.inr (by dsimp only; omega))) x.1
    face_degen_gt := fun {n} i j hij x => by
      apply Subtype.ext
      dsimp only
      have h := X.face_degen_gt ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩
        (show (j.val + 1) + 1 < i.val + 1 by omega) x.1
      rw [h]; congr 1; congr 1; apply Fin.ext; dsimp only; omega }

/-- Functorial action `Omega f : Omega X -> Omega Y` of a pointed simplicial map. -/
def loopMap {X Y : PointedSSet} (f : PointedSSetMap X Y) :
    PointedSSetMap (loopSpace X) (loopSpace Y) :=
  let map_ptAt : ∀ n : Nat, f.map n (X.ptAt n) = Y.ptAt n := by
    intro n
    induction n with
    | zero => exact f.map_pt
    | succ k ih =>
      change f.map (k + 1) (X.degen ⟨0, Nat.succ_pos k⟩ (X.ptAt k)) =
        Y.degen ⟨0, Nat.succ_pos k⟩ (Y.ptAt k)
      rw [f.map_degen, ih]
  { map := fun n x =>
      ⟨f.map (n + 1) x.1, by
        rw [← f.map_face, x.2, map_ptAt]⟩
    map_face := fun i x => by
      apply Subtype.ext
      exact f.map_face ⟨i.val + 1, by omega⟩ x.1
    map_degen := fun i x => by
      apply Subtype.ext
      exact f.map_degen ⟨i.val + 1, by omega⟩ x.1
    map_pt := by
      apply Subtype.ext
      exact map_ptAt 1 }

/-- Double loop space `Omega^2 X`. -/
def loopSpace2 (X : PointedSSet) : PointedSSet :=
  loopSpace (loopSpace X)

/-- Double loop map `Omega^2 f : Omega^2 X -> Omega^2 Y`. -/
def loopMap2 {X Y : PointedSSet} (f : PointedSSetMap X Y) :
    PointedSSetMap (loopSpace2 X) (loopSpace2 Y) :=
  loopMap (loopMap f)

/-! ## Section 3: Eilenberg-MacLane Simplicial Sets K(A, 0), K(A, 1), K(A, 2) -/

/-- Eilenberg-MacLane simplicial set `K(A, 0)` (constant simplicial set on `A`). -/
def K0 (A : AbGroupData) : PointedSSet where
  obj _ := A.carrier
  face _ a := a
  degen _ a := a
  pt := A.zero
  face_face _ _ _ _ := rfl
  degen_degen _ _ _ _ := rfl
  face_degen_lt _ _ _ _ := rfl
  face_degen_eq _ _ _ _ := rfl
  face_degen_gt _ _ _ _ := rfl

/-- Normalized 1-cocycle on `Delta^n` with values in `A`. -/
structure Cocycle1 (A : AbGroupData) (n : Nat) where
  val : Fin (n + 1) → Fin (n + 1) → A.carrier
  diag : ∀ i, val i i = A.zero
  cocycle : ∀ i j k : Fin (n + 1), i.val ≤ j.val → j.val ≤ k.val →
    A.add (val i j) (val j k) = val i k
  nonmono : ∀ i j : Fin (n + 1), j.val < i.val → val i j = A.zero

/-- Eilenberg-MacLane simplicial set `K(A, 1)` of normalized 1-cocycles. -/
def K1 (A : AbGroupData) : PointedSSet :=
  let hdm : ∀ {n} (i : Fin (n + 2)) {a b : Fin (n + 1)}, a.val ≤ b.val →
      (finDelta i a).val ≤ (finDelta i b).val := by
    intro n i a b hab; simp only [finDelta]; split <;> split <;> dsimp only <;> omega
  let hsm : ∀ {n} (i : Fin (n + 1)) {a b : Fin (n + 2)}, a.val ≤ b.val →
      (finSigma i a).val ≤ (finSigma i b).val := by
    intro n i a b hab; simp only [finSigma]; split <;> split <;> dsimp only <;> omega
  let hdd : ∀ {n} (i : Fin (n + 2)) (j : Fin (n + 3)), i.val < j.val → ∀ u : Fin (n + 1),
      finDelta j (finDelta i u) =
        finDelta ⟨i.val, by omega⟩ (finDelta ⟨j.val - 1, by omega⟩ u) := by
    intro n i j hij u
    apply Fin.ext
    simp only [finDelta]
    split <;> dsimp only
    all_goals try (split <;> dsimp only)
    all_goals try (split <;> dsimp only)
    all_goals try (split <;> dsimp only)
    all_goals omega
  let hss : ∀ {n} (i j : Fin (n + 1)), i.val ≤ j.val → ∀ u : Fin (n + 3),
      finSigma j (finSigma ⟨i.val, by omega⟩ u) =
        finSigma i (finSigma ⟨j.val + 1, by omega⟩ u) := by
    intro n i j hij u
    apply Fin.ext
    simp only [finSigma]
    split <;> dsimp only
    all_goals try (split <;> dsimp only)
    all_goals try (split <;> dsimp only)
    all_goals try (split <;> dsimp only)
    all_goals omega
  let hlt : ∀ {n} (i : Fin (n + 3)) (j : Fin (n + 2)) (_ : i.val < j.val), ∀ u : Fin (n + 2),
      finSigma j (finDelta i u) =
        finDelta ⟨i.val, by have := j.isLt; omega⟩ (finSigma ⟨j.val - 1, by omega⟩ u) := by
    intro n i j hij u
    apply Fin.ext
    simp only [finSigma, finDelta]
    split <;> dsimp only
    all_goals try (split <;> dsimp only)
    all_goals try (split <;> dsimp only)
    all_goals try (split <;> dsimp only)
    all_goals omega
  let heq : ∀ {n} (i : Fin (n + 2)) (j : Fin (n + 1)),
      (i.val = j.val ∨ i.val = j.val + 1) → ∀ u : Fin (n + 1),
      finSigma j (finDelta i u) = u := by
    intro n i j hij u
    apply Fin.ext
    simp only [finSigma, finDelta]
    split <;> dsimp only
    all_goals try (split <;> dsimp only)
    all_goals omega
  let hgt : ∀ {n} (i : Fin (n + 3)) (j : Fin (n + 2)) (_ : j.val + 1 < i.val), ∀ u : Fin (n + 2),
      finSigma j (finDelta i u) =
        finDelta ⟨i.val - 1, by omega⟩ (finSigma ⟨j.val, by have := i.isLt; omega⟩ u) := by
    intro n i j hij u
    apply Fin.ext
    simp only [finSigma, finDelta]
    split <;> dsimp only
    all_goals try (split <;> dsimp only)
    all_goals try (split <;> dsimp only)
    all_goals try (split <;> dsimp only)
    all_goals omega
  { obj := fun n => Cocycle1 A n
    face := fun {n} k c =>
      { val := fun i j => c.val (finDelta k i) (finDelta k j)
        diag := fun i => c.diag _
        cocycle := fun i j l hij hjl => c.cocycle _ _ _ (hdm k hij) (hdm k hjl)
        nonmono := fun i j hji =>
          c.nonmono _ _ (by simp only [finDelta]; split <;> split <;> dsimp only <;> omega) }
    degen := fun {n} k c =>
      { val := fun i j => c.val (finSigma k i) (finSigma k j)
        diag := fun i => c.diag _
        cocycle := fun i j l hij hjl => c.cocycle _ _ _ (hsm k hij) (hsm k hjl)
        nonmono := fun i j hji => by
          by_cases h : finSigma k i = finSigma k j
          · rw [h]; exact c.diag _
          · apply c.nonmono
            have hle := hsm k (Nat.le_of_lt hji)
            have hne : (finSigma k i).val ≠ (finSigma k j).val := fun e => h (Fin.ext e)
            omega }
    pt :=
      { val := fun _ _ => A.zero
        diag := fun _ => rfl
        cocycle := fun _ _ _ _ _ => A.zero_add A.zero
        nonmono := fun _ _ _ => rfl }
    face_face := fun i j hij c => by
      cases c; congr 1; funext u v; dsimp only; rw [hdd i j hij u, hdd i j hij v]
    degen_degen := fun i j hij c => by
      cases c; congr 1; funext u v; dsimp only; rw [hss i j hij u, hss i j hij v]
    face_degen_lt := fun i j hij c => by
      cases c; congr 1; funext u v; dsimp only; rw [hlt i j hij u, hlt i j hij v]
    face_degen_eq := fun i j hij c => by
      cases c; congr 1; funext u v; dsimp only; rw [heq i j hij u, heq i j hij v]
    face_degen_gt := fun i j hij c => by
      cases c; congr 1; funext u v; dsimp only; rw [hgt i j hij u, hgt i j hij v] }

/-- Normalized 2-cocycle on `Delta^n` with values in `A`. -/
structure Cocycle2 (A : AbGroupData) (n : Nat) where
  val : Fin (n + 1) → Fin (n + 1) → Fin (n + 1) → A.carrier
  degen1 : ∀ i j, val i i j = A.zero
  degen2 : ∀ i j, val i j j = A.zero
  cocycle : ∀ i j k l : Fin (n + 1), i.val ≤ j.val → j.val ≤ k.val → k.val ≤ l.val →
    A.add (val j k l) (val i j l) = A.add (val i k l) (val i j k)
  nonmono : ∀ i j k : Fin (n + 1), (j.val < i.val ∨ k.val < j.val) → val i j k = A.zero

/-- Eilenberg-MacLane simplicial set `K(A, 2)` of normalized 2-cocycles. -/
def K2 (A : AbGroupData) : PointedSSet :=
  let hdm : ∀ {n} (i : Fin (n + 2)) {a b : Fin (n + 1)}, a.val ≤ b.val →
      (finDelta i a).val ≤ (finDelta i b).val := by
    intro n i a b hab; simp only [finDelta]; split <;> split <;> dsimp only <;> omega
  let hsm : ∀ {n} (i : Fin (n + 1)) {a b : Fin (n + 2)}, a.val ≤ b.val →
      (finSigma i a).val ≤ (finSigma i b).val := by
    intro n i a b hab; simp only [finSigma]; split <;> split <;> dsimp only <;> omega
  let hdd : ∀ {n} (i : Fin (n + 2)) (j : Fin (n + 3)), i.val < j.val → ∀ u : Fin (n + 1),
      finDelta j (finDelta i u) =
        finDelta ⟨i.val, by omega⟩ (finDelta ⟨j.val - 1, by omega⟩ u) := by
    intro n i j hij u
    apply Fin.ext
    simp only [finDelta]
    split <;> dsimp only
    all_goals try (split <;> dsimp only)
    all_goals try (split <;> dsimp only)
    all_goals try (split <;> dsimp only)
    all_goals omega
  let hss : ∀ {n} (i j : Fin (n + 1)), i.val ≤ j.val → ∀ u : Fin (n + 3),
      finSigma j (finSigma ⟨i.val, by omega⟩ u) =
        finSigma i (finSigma ⟨j.val + 1, by omega⟩ u) := by
    intro n i j hij u
    apply Fin.ext
    simp only [finSigma]
    split <;> dsimp only
    all_goals try (split <;> dsimp only)
    all_goals try (split <;> dsimp only)
    all_goals try (split <;> dsimp only)
    all_goals omega
  let hlt : ∀ {n} (i : Fin (n + 3)) (j : Fin (n + 2)) (_ : i.val < j.val), ∀ u : Fin (n + 2),
      finSigma j (finDelta i u) =
        finDelta ⟨i.val, by have := j.isLt; omega⟩ (finSigma ⟨j.val - 1, by omega⟩ u) := by
    intro n i j hij u
    apply Fin.ext
    simp only [finSigma, finDelta]
    split <;> dsimp only
    all_goals try (split <;> dsimp only)
    all_goals try (split <;> dsimp only)
    all_goals try (split <;> dsimp only)
    all_goals omega
  let heq : ∀ {n} (i : Fin (n + 2)) (j : Fin (n + 1)),
      (i.val = j.val ∨ i.val = j.val + 1) → ∀ u : Fin (n + 1),
      finSigma j (finDelta i u) = u := by
    intro n i j hij u
    apply Fin.ext
    simp only [finSigma, finDelta]
    split <;> dsimp only
    all_goals try (split <;> dsimp only)
    all_goals omega
  let hgt : ∀ {n} (i : Fin (n + 3)) (j : Fin (n + 2)) (_ : j.val + 1 < i.val), ∀ u : Fin (n + 2),
      finSigma j (finDelta i u) =
        finDelta ⟨i.val - 1, by omega⟩ (finSigma ⟨j.val, by have := i.isLt; omega⟩ u) := by
    intro n i j hij u
    apply Fin.ext
    simp only [finSigma, finDelta]
    split <;> dsimp only
    all_goals try (split <;> dsimp only)
    all_goals try (split <;> dsimp only)
    all_goals try (split <;> dsimp only)
    all_goals omega
  { obj := fun n => Cocycle2 A n
    face := fun {n} m c =>
      { val := fun i j k => c.val (finDelta m i) (finDelta m j) (finDelta m k)
        degen1 := fun i j => c.degen1 _ _
        degen2 := fun i j => c.degen2 _ _
        cocycle := fun i j k l hij hjk hkl =>
          c.cocycle _ _ _ _ (hdm m hij) (hdm m hjk) (hdm m hkl)
        nonmono := fun i j k h =>
          c.nonmono _ _ _ (by
            rcases h with h1 | h2
            · left; simp only [finDelta]; split <;> split <;> dsimp only <;> omega
            · right; simp only [finDelta]; split <;> split <;> dsimp only <;> omega) }
    degen := fun {n} m c =>
      { val := fun i j k => c.val (finSigma m i) (finSigma m j) (finSigma m k)
        degen1 := fun i j => c.degen1 _ _
        degen2 := fun i j => c.degen2 _ _
        cocycle := fun i j k l hij hjk hkl =>
          c.cocycle _ _ _ _ (hsm m hij) (hsm m hjk) (hsm m hkl)
        nonmono := fun i j k h => by
          rcases h with h1 | h2
          · by_cases h' : finSigma m i = finSigma m j
            · rw [h']; exact c.degen1 _ _
            · apply c.nonmono; left
              have hle := hsm m (Nat.le_of_lt h1)
              have hne : (finSigma m i).val ≠ (finSigma m j).val := fun e => h' (Fin.ext e)
              omega
          · by_cases h' : finSigma m j = finSigma m k
            · rw [h']; exact c.degen2 _ _
            · apply c.nonmono; right
              have hle := hsm m (Nat.le_of_lt h2)
              have hne : (finSigma m j).val ≠ (finSigma m k).val := fun e => h' (Fin.ext e)
              omega }
    pt :=
      { val := fun _ _ _ => A.zero
        degen1 := fun _ _ => rfl
        degen2 := fun _ _ => rfl
        cocycle := fun _ _ _ _ _ _ _ => rfl
        nonmono := fun _ _ _ _ => rfl }
    face_face := fun i j hij c => by
      cases c; congr 1; funext u v w; dsimp only; rw [hdd i j hij u, hdd i j hij v, hdd i j hij w]
    degen_degen := fun i j hij c => by
      cases c; congr 1; funext u v w; dsimp only; rw [hss i j hij u, hss i j hij v, hss i j hij w]
    face_degen_lt := fun i j hij c => by
      cases c; congr 1; funext u v w; dsimp only; rw [hlt i j hij u, hlt i j hij v, hlt i j hij w]
    face_degen_eq := fun i j hij c => by
      cases c; congr 1; funext u v w; dsimp only; rw [heq i j hij u, heq i j hij v, heq i j hij w]
    face_degen_gt := fun i j hij c => by
      cases c; congr 1; funext u v w; dsimp only; rw [hgt i j hij u, hgt i j hij v, hgt i j hij w] }

/-! ## Section 4: Free R-Modules, Simplicial Chain Complex, and Homology H_n(X; R) -/

/-- Formal `R`-linear combinations of elements of `alpha`. -/
inductive FreeExpr (R : CommRingData) (α : Type) : Type
  | zero : FreeExpr R α
  | single : R.carrier → α → FreeExpr R α
  | add : FreeExpr R α → FreeExpr R α → FreeExpr R α
  | neg : FreeExpr R α → FreeExpr R α
  | smul : R.carrier → FreeExpr R α → FreeExpr R α

/-- Equivalence relation generating the free `R`-module on `alpha`. -/
inductive FreeRel (R : CommRingData) (α : Type) : FreeExpr R α → FreeExpr R α → Prop
  | refl : ∀ x, FreeRel R α x x
  | symm : ∀ {x y}, FreeRel R α x y → FreeRel R α y x
  | trans : ∀ {x y z}, FreeRel R α x y → FreeRel R α y z → FreeRel R α x z
  | add_congr : ∀ {x₁ x₂ y₁ y₂}, FreeRel R α x₁ x₂ → FreeRel R α y₁ y₂ →
      FreeRel R α (.add x₁ y₁) (.add x₂ y₂)
  | neg_congr : ∀ {x y}, FreeRel R α x y → FreeRel R α (.neg x) (.neg y)
  | smul_congr : ∀ r {x y}, FreeRel R α x y → FreeRel R α (.smul r x) (.smul r y)
  | add_assoc : ∀ x y z, FreeRel R α (.add (.add x y) z) (.add x (.add y z))
  | zero_add : ∀ x, FreeRel R α (.add .zero x) x
  | add_zero : ∀ x, FreeRel R α (.add x .zero) x
  | add_left_neg : ∀ x, FreeRel R α (.add (.neg x) x) .zero
  | add_comm : ∀ x y, FreeRel R α (.add x y) (.add y x)
  | single_zero : ∀ a, FreeRel R α (.single R.zero a) .zero
  | single_add : ∀ r s a, FreeRel R α (.single (R.add r s) a) (.add (.single r a) (.single s a))
  | smul_single : ∀ r s a, FreeRel R α (.smul r (.single s a)) (.single (R.mul r s) a)
  | smul_zero : ∀ r, FreeRel R α (.smul r .zero) .zero
  | smul_add : ∀ r x y, FreeRel R α (.smul r (.add x y)) (.add (.smul r x) (.smul r y))
  | smul_neg : ∀ r x, FreeRel R α (.smul r (.neg x)) (.neg (.smul r x))
  | one_smul : ∀ x, FreeRel R α (.smul R.one x) x
  | mul_smul : ∀ r s x, FreeRel R α (.smul (R.mul r s) x) (.smul r (.smul s x))
  | add_smul : ∀ r s x, FreeRel R α (.smul (R.add r s) x) (.add (.smul r x) (.smul s x))

/-- The free `R`-module on `alpha`. -/
def FreeMod (R : CommRingData) (α : Type) : Type :=
  Quot (FreeRel R α)

/-- Zero element of `FreeMod R alpha`. -/
def FreeMod.zero (R : CommRingData) (α : Type) : FreeMod R α :=
  Quot.mk (FreeRel R α) .zero

/-- Basis generator `r * [a]` in `FreeMod R alpha`. -/
def FreeMod.single {R : CommRingData} {α : Type} (r : R.carrier) (a : α) : FreeMod R α :=
  Quot.mk (FreeRel R α) (.single r a)

/-- Addition in `FreeMod R alpha`. -/
def FreeMod.add {R : CommRingData} {α : Type} : FreeMod R α → FreeMod R α → FreeMod R α :=
  Quot.lift
    (fun x => Quot.lift (fun y => Quot.mk (FreeRel R α) (.add x y))
      (fun _ _ hy => Quot.sound (FreeRel.add_congr (FreeRel.refl x) hy)))
    (fun x₁ x₂ hx => funext fun y =>
      @Quot.ind _ _ (fun q =>
        Quot.lift (fun y' => Quot.mk (FreeRel R α) (.add x₁ y'))
          (fun _ _ hy => Quot.sound (FreeRel.add_congr (FreeRel.refl x₁) hy)) q =
        Quot.lift (fun y' => Quot.mk (FreeRel R α) (.add x₂ y'))
          (fun _ _ hy => Quot.sound (FreeRel.add_congr (FreeRel.refl x₂) hy)) q)
        (fun y' => Quot.sound (FreeRel.add_congr hx (FreeRel.refl y'))) y)

/-- Negation in `FreeMod R alpha`. -/
def FreeMod.neg {R : CommRingData} {α : Type} : FreeMod R α → FreeMod R α :=
  Quot.lift (fun x => Quot.mk (FreeRel R α) (.neg x))
    (fun _ _ hx => Quot.sound (FreeRel.neg_congr hx))

/-- Scalar multiplication in `FreeMod R alpha`. -/
def FreeMod.smul {R : CommRingData} {α : Type} (r : R.carrier) : FreeMod R α → FreeMod R α :=
  Quot.lift (fun x => Quot.mk (FreeRel R α) (.smul r x))
    (fun _ _ hx => Quot.sound (FreeRel.smul_congr r hx))

/-- Subtraction in `FreeMod R alpha`. -/
def FreeMod.sub {R : CommRingData} {α : Type} (x y : FreeMod R α) : FreeMod R α :=
  FreeMod.add x (FreeMod.neg y)

/-- Raw functorial map on `FreeExpr`. -/
def FreeExpr.map {R : CommRingData} {α β : Type} (g : α → β) : FreeExpr R α → FreeExpr R β
  | .zero => .zero
  | .single r a => .single r (g a)
  | .add x y => .add (x.map g) (y.map g)
  | .neg x => .neg (x.map g)
  | .smul r x => .smul r (x.map g)

/-- Functorial `R`-linear map `FreeMod.map g : FreeMod R alpha -> FreeMod R beta`. -/
def FreeMod.map {R : CommRingData} {α β : Type} (g : α → β) : FreeMod R α → FreeMod R β :=
  Quot.lift (fun x => Quot.mk (FreeRel R β) (x.map g)) (by
    intro x y h
    induction h with
    | refl _ => rfl
    | symm _ ih => exact ih.symm
    | trans _ _ ih1 ih2 => exact ih1.trans ih2
    | add_congr _ _ ih1 ih2 =>
      exact congrArg₂ FreeMod.add ih1 ih2
    | neg_congr _ ih =>
      exact congrArg FreeMod.neg ih
    | smul_congr r _ ih =>
      exact congrArg (FreeMod.smul r) ih
    | add_assoc _ _ _ => exact Quot.sound (FreeRel.add_assoc _ _ _)
    | zero_add _ => exact Quot.sound (FreeRel.zero_add _)
    | add_zero _ => exact Quot.sound (FreeRel.add_zero _)
    | add_left_neg _ => exact Quot.sound (FreeRel.add_left_neg _)
    | add_comm _ _ => exact Quot.sound (FreeRel.add_comm _ _)
    | single_zero _ => exact Quot.sound (FreeRel.single_zero _)
    | single_add _ _ _ => exact Quot.sound (FreeRel.single_add _ _ _)
    | smul_single _ _ _ => exact Quot.sound (FreeRel.smul_single _ _ _)
    | smul_zero _ => exact Quot.sound (FreeRel.smul_zero _)
    | smul_add _ _ _ => exact Quot.sound (FreeRel.smul_add _ _ _)
    | smul_neg _ _ => exact Quot.sound (FreeRel.smul_neg _ _)
    | one_smul _ => exact Quot.sound (FreeRel.one_smul _)
    | mul_smul _ _ _ => exact Quot.sound (FreeRel.mul_smul _ _ _)
    | add_smul _ _ _ => exact Quot.sound (FreeRel.add_smul _ _ _))

/-- Finite sum in `FreeMod R alpha` indexed by `Fin n`. -/
def freeSum {R : CommRingData} {α : Type} : {n : Nat} → (Fin n → FreeMod R α) → FreeMod R α
  | 0, _ => FreeMod.zero R α
  | _ + 1, f => FreeMod.add (freeSum (fun i => f i.castSucc)) (f (Fin.last _))

/-- Alternating sign `(-1)^k` in `R`. -/
def altSign (R : CommRingData) (k : Nat) : R.carrier :=
  if k % 2 = 0 then R.one else R.neg R.one

/-- The `n`-th simplicial chain module `C_n(X; R) = FreeMod R (X_n)`. -/
def Chain (R : CommRingData) (X : PointedSSet) (n : Nat) : Type :=
  FreeMod R (X.obj n)

/-- Simplicial boundary operator `d_n : C_{n+1}(X; R) -> C_n(X; R)` given by
`d_n = sum_{i=0}^{n+1} (-1)^i (d_i)_*`. -/
def bdry (R : CommRingData) (X : PointedSSet) (n : Nat) :
    Chain R X (n + 1) → Chain R X n :=
  fun c => freeSum (fun i : Fin (n + 2) =>
    FreeMod.smul (altSign R i.val) (FreeMod.map (X.face i) c))

/-- Induced chain map `f_* : C_n(X; R) -> C_n(Y; R)`. -/
def chainMap (R : CommRingData) {X Y : PointedSSet} (f : PointedSSetMap X Y) (n : Nat) :
    Chain R X n → Chain R Y n :=
  FreeMod.map (f.map n)

/-- `n`-cycles of `X` with coefficients in `R`. -/
def IsCycle (R : CommRingData) (X : PointedSSet) : (n : Nat) → Chain R X n → Prop
  | 0, _ => True
  | k + 1, c => bdry R X k c = FreeMod.zero R (X.obj k)

/-- Subtype of `n`-cycles. -/
def Cycle (R : CommRingData) (X : PointedSSet) (n : Nat) : Type :=
  { c : Chain R X n // IsCycle R X n c }

/-- Homologous `n`-cycles: `c₁ - c₂ ∈ im(bdry_n)`. -/
def Homologous (R : CommRingData) (X : PointedSSet) (n : Nat)
    (c₁ c₂ : Cycle R X n) : Prop :=
  ∃ b : Chain R X (n + 1), FreeMod.sub c₁.1 c₂.1 = bdry R X n b

/-- `n`-th simplicial homology `H_n(X; R) = Z_n(X; R) / B_n(X; R)`. -/
def Homology (R : CommRingData) (X : PointedSSet) (n : Nat) : Type :=
  Quot (Homologous R X n)

/-- Zero class in `H_n(X; R)`. -/
def homologyZero (R : CommRingData) (X : PointedSSet) (n : Nat) : Homology R X n :=
  Quot.mk (Homologous R X n) ⟨FreeMod.zero R (X.obj n), by
    cases n with
    | zero => trivial
    | succ k =>
      change freeSum (fun i : Fin (k + 2) =>
        FreeMod.smul (altSign R i.val) (FreeMod.zero R (X.obj k))) = FreeMod.zero R (X.obj k)
      have h0 : ∀ m (g : Fin m → FreeMod R (X.obj k)),
          (∀ i, g i = FreeMod.zero R (X.obj k)) → freeSum g = FreeMod.zero R (X.obj k) := by
        intro m
        induction m with
        | zero => intro _ _; rfl
        | succ m ih =>
          intro g hg
          change FreeMod.add (freeSum (fun i => g i.castSucc)) (g (Fin.last m)) = _
          rw [ih (fun i => g i.castSucc) (fun i => hg i.castSucc), hg (Fin.last m)]
          exact Quot.sound (FreeRel.zero_add .zero)
      apply h0
      intro i
      exact Quot.sound (FreeRel.smul_zero _)⟩

/-- Induced map on homology `H_n(f; R) : H_n(X; R) -> H_n(Y; R)`. -/
def homologyMap (R : CommRingData) {X Y : PointedSSet} (f : PointedSSetMap X Y) (n : Nat) :
    Homology R X n → Homology R Y n :=
  let hmap_add : ∀ {α β : Type} (g : α → β) (x y : FreeMod R α),
      FreeMod.map g (FreeMod.add x y) = FreeMod.add (FreeMod.map g x) (FreeMod.map g y) := by
    intro α β g x y
    refine @Quot.ind _ _ (fun a => FreeMod.map g (FreeMod.add a y) =
      FreeMod.add (FreeMod.map g a) (FreeMod.map g y)) (fun a => ?_) x
    refine @Quot.ind _ _ (fun b => FreeMod.map g (FreeMod.add (Quot.mk (FreeRel R α) a) b) =
      FreeMod.add (FreeMod.map g (Quot.mk (FreeRel R α) a)) (FreeMod.map g b)) (fun _ => rfl) y
  let hmap_smul : ∀ {α β : Type} (g : α → β) (r : R.carrier) (x : FreeMod R α),
      FreeMod.map g (FreeMod.smul r x) = FreeMod.smul r (FreeMod.map g x) := by
    intro α β g r x
    refine @Quot.ind _ _ (fun a => FreeMod.map g (FreeMod.smul r a) =
      FreeMod.smul r (FreeMod.map g a)) (fun _ => rfl) x
  let hmap_sum : ∀ {α β : Type} (g : α → β) {m : Nat} (s : Fin m → FreeMod R α),
      FreeMod.map g (freeSum s) = freeSum (fun i => FreeMod.map g (s i)) := by
    intro α β g m
    induction m with
    | zero => intro _; rfl
    | succ m ih =>
      intro s
      change FreeMod.map g (FreeMod.add (freeSum (fun i => s i.castSucc)) (s (Fin.last m))) = _
      rw [hmap_add, ih]
      rfl
  let hnat : ∀ (k : Nat) (c : Chain R X (k + 1)),
      chainMap R f k (bdry R X k c) = bdry R Y k (chainMap R f (k + 1) c) := by
    intro k c
    simp only [chainMap, bdry, hmap_sum]
    congr 1
    funext i
    rw [hmap_smul]
    congr 1
    refine @Quot.ind _ _ (fun a => FreeMod.map (f.map k) (FreeMod.map (X.face i) a) =
      FreeMod.map (Y.face i) (FreeMod.map (f.map (k + 1)) a)) (fun a => ?_) c
    change Quot.mk (FreeRel R (Y.obj k)) ((a.map (X.face i)).map (f.map k)) =
      Quot.mk (FreeRel R (Y.obj k)) ((a.map (f.map (k + 1))).map (Y.face i))
    congr 1
    induction a with
    | zero => rfl
    | single r x => simp only [FreeExpr.map, f.map_face]
    | add x y ih1 ih2 => simp only [FreeExpr.map, ih1, ih2]
    | neg x ih => simp only [FreeExpr.map, ih]
    | smul r x ih => simp only [FreeExpr.map, ih]
  Quot.lift
    (fun z => Quot.mk (Homologous R Y n) ⟨chainMap R f n z.1, by
      cases n with
      | zero => trivial
      | succ k =>
        change bdry R Y k (chainMap R f (k + 1) z.1) = FreeMod.zero R (Y.obj k)
        rw [← hnat k z.1, z.2]
        rfl⟩)
    (by
      intro z₁ z₂ ⟨b, hb⟩
      apply Quot.sound
      refine ⟨chainMap R f (n + 1) b, ?_⟩
      change FreeMod.sub (chainMap R f n z₁.1) (chainMap R f n z₂.1) =
        bdry R Y n (chainMap R f (n + 1) b)
      rw [← hnat n b, ← hb]
      have hsub : ∀ x y : FreeMod R (X.obj n),
          FreeMod.sub (FreeMod.map (f.map n) x) (FreeMod.map (f.map n) y) =
            FreeMod.map (f.map n) (FreeMod.sub x y) := by
        intro x y
        refine @Quot.ind _ _ (fun a => FreeMod.sub (FreeMod.map (f.map n) a) (FreeMod.map (f.map n) y) =
          FreeMod.map (f.map n) (FreeMod.sub a y)) (fun a => ?_) x
        refine @Quot.ind _ _ (fun b => FreeMod.sub (FreeMod.map (f.map n) (Quot.mk _ a)) (FreeMod.map (f.map n) b) =
          FreeMod.map (f.map n) (FreeMod.sub (Quot.mk _ a) b)) (fun _ => rfl) y
      exact hsub z₁.1 z₂.1)

/-- Bijectivity predicate for maps between types. -/
def IsBijective {α β : Type} (φ : α → β) : Prop :=
  (∀ x y, φ x = φ y → x = y) ∧ (∀ y, ∃ x, φ x = y)

/-- A pointed simplicial map is an `HR`-equivalence if it induces bijections on `H_n(-; R)`
for all `n : Nat`. -/
def IsHREquiv (R : CommRingData) {X Y : PointedSSet} (f : PointedSSetMap X Y) : Prop :=
  ∀ n : Nat, IsBijective (homologyMap R f n)

/-! ## Section 5: 2(p^h - 1)-Periodic F_p-Homology (Morava-Type Periodicity) -/

/-- Non-negative residue `n mod d` in `Nat` for `n : Int` and `d > 0`. -/
def intModNat (n : Int) (d : Nat) : Nat :=
  (n % Int.ofNat d).toNat

/-- `2(p^h - 1)`-periodic `F_p`-homology in degree `n : Int`:
`E_n(X) = direct sum_{k : Nat} H_{r + k * d}(X; Z/pZ)` where `d = 2 * (p^h - 1)` and
`r = n mod d`, represented as finitely supported sequences in `k : Nat`. -/
def PeriodicHomology (p : Nat) (hp : 1 < p) (h : Nat) (X : PointedSSet) (n : Int) : Type :=
  { seq : (k : Nat) → Homology (zmodRing p hp) X (intModNat n (2 * (p ^ h - 1)) + k * (2 * (p ^ h - 1))) //
    ∃ N : Nat, ∀ k : Nat, N ≤ k →
      seq k = homologyZero (zmodRing p hp) X (intModNat n (2 * (p ^ h - 1)) + k * (2 * (p ^ h - 1))) }

/-- Induced map on `2(p^h - 1)`-periodic `F_p`-homology. -/
def periodicHomologyMap (p : Nat) (hp : 1 < p) (h : Nat) {X Y : PointedSSet}
    (f : PointedSSetMap X Y) (n : Int) :
    PeriodicHomology p hp h X n → PeriodicHomology p hp h Y n :=
  fun s =>
    ⟨fun k => homologyMap (zmodRing p hp) f _ (s.1 k), by
      rcases s.2 with ⟨N, hN⟩
      refine ⟨N, fun k hk => ?_⟩
      dsimp only
      rw [hN k hk]
      rfl⟩

/-- A pointed simplicial map is a `2(p^h - 1)`-periodic `F_p`-homology equivalence if it induces
bijections in all integer degrees `n : Int`. -/
def IsPeriodicEquiv (p : Nat) (hp : 1 < p) (h : Nat) {X Y : PointedSSet}
    (f : PointedSSetMap X Y) : Prop :=
  ∀ n : Int, IsBijective (periodicHomologyMap p hp h f n)

/-! ## Section 6: Main Theorem -/

/-- Main theorem resolving mo-330158:
1. Strict loop-space identifications `Omega K(A, 2) ≅ K(A, 1)` and `Omega^2 K(A, 2) ≅ K(A, 0)`.
2. General counterexample over any nontrivial commutative ring `R` with an invertible `q >= 2`:
   `Omega (K(Z/qZ, 2) -> *)` is an `HR`-equivalence, while `Omega^2 (K(Z/qZ, 2) -> *)` is not.
3. Concrete counterexamples over `Q` (a PID) and over `Z/pZ` for every `p >= 2`.
4. Concrete counterexamples for `2(p^h - 1)`-periodic `F_p`-homology for every `p >= 2`, `h >= 1`.
5. Positive contrast for integral homology `H_*(-; Z)` on `K(A, 2) -> *`. -/
theorem main :
    (∀ A : AbGroupData,
      Nonempty (PointedSSetIso (loopSpace (K2 A)) (K1 A)) ∧
      Nonempty (PointedSSetIso (loopSpace2 (K2 A)) (K0 A))) ∧
    (∀ (R : CommRingData), R.Nontrivial →
      ∀ (q : Nat) (hq : 2 ≤ q), R.IsUnit (R.natCast q) →
        IsHREquiv R (loopMap (terminalMap (K2 (zmodAb q (by omega))))) ∧
        ¬ IsHREquiv R (loopMap2 (terminalMap (K2 (zmodAb q (by omega)))))) ∧
    ((∃ (X Y : PointedSSet) (f : PointedSSetMap X Y),
        IsHREquiv ratRing (loopMap f) ∧ ¬ IsHREquiv ratRing (loopMap2 f)) ∧
     (∀ (p : Nat) (hp : 1 < p),
        ∃ (X Y : PointedSSet) (f : PointedSSetMap X Y),
          IsHREquiv (zmodRing p hp) (loopMap f) ∧
          ¬ IsHREquiv (zmodRing p hp) (loopMap2 f))) ∧
    (∀ (p : Nat) (hp : 1 < p) (h : Nat), 1 ≤ h →
      ∃ (X Y : PointedSSet) (f : PointedSSetMap X Y),
        IsPeriodicEquiv p hp h (loopMap f) ∧
        ¬ IsPeriodicEquiv p hp h (loopMap2 f)) ∧
    (∀ A : AbGroupData,
      (IsHREquiv intRing (loopMap (terminalMap (K2 A))) ↔ ∀ a : A.carrier, a = A.zero) ∧
      (IsHREquiv intRing (loopMap2 (terminalMap (K2 A))) ↔ ∀ a : A.carrier, a = A.zero)) := by
  sorry

end OMA.S_mo_330158
