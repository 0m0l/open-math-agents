import Mathlib.Init

/-!
# Algebraic consequences of an odd homogeneous unit

Source: https://mathoverflow.net/questions/417873

This answers the question about further consequences and extra conditions
for triviality at the level of the graded homotopy ring. An R-linear
one-fold suspension equivalence supplies mutually inverse homogeneous
classes in degrees 1 and -1 by evaluating the maps on the free generator.
The theorem starts with the resulting graded unit. It proves that an odd
unit forces addition to have exponent dividing two, that a degree-one unit
identifies every degree with degree zero, and that either one-sided bound
on degrees forces vanishing in the presence of a unit of nonzero degree.

The Laurent examples and coalgebra computations are algebraic. No
realization of these models by spectra or identification of their operations
with the topological Steenrod action is claimed.
-/

namespace OMA.S_mo_417873

structure GradedCommRing where
  G : Int → Type
  zero : ∀ n, G n
  add : ∀ {n}, G n → G n → G n
  neg : ∀ {n}, G n → G n
  one : G 0
  mul : ∀ {m n}, G m → G n → G (m + n)
  add_assoc : ∀ {n} (x y z : G n), add (add x y) z = add x (add y z)
  zero_add : ∀ {n} (x : G n), add (zero n) x = x
  add_zero : ∀ {n} (x : G n), add x (zero n) = x
  add_comm : ∀ {n} (x y : G n), add x y = add y x
  add_left_neg : ∀ {n} (x : G n), add (neg x) x = zero n
  mul_assoc : ∀ {l m n} (x : G l) (y : G m) (z : G n),
    (Int.add_assoc l m n) ▸ mul (mul x y) z = mul x (mul y z)
  one_mul : ∀ {n} (x : G n), (Int.zero_add n) ▸ mul one x = x
  mul_one : ∀ {n} (x : G n), (Int.add_zero n) ▸ mul x one = x
  left_distrib : ∀ {m n} (x : G m) (y z : G n),
    mul x (add y z) = add (mul x y) (mul x z)
  right_distrib : ∀ {m n} (x y : G m) (z : G n),
    mul (add x y) z = add (mul x z) (mul y z)
  mul_comm_graded : ∀ {m n} (x : G m) (y : G n),
    mul x y = (Int.add_comm n m) ▸ (if (m * n) % 2 == 0 then mul y x else neg (mul y x))

def IsOdd (d : Int) : Prop := d % 2 ≠ 0

structure GradedUnit (R : GradedCommRing) (d : Int) where
  val : R.G d
  inv : R.G (-d)
  mul_inv : (Int.add_right_neg d) ▸ R.mul val inv = R.one
  inv_mul : (Int.add_left_neg d) ▸ R.mul inv val = R.one

def IsCharTwo (R : GradedCommRing) : Prop :=
  ∀ (n : Int) (x : R.G n), R.add x x = R.zero n

def IsStrictlyComm (R : GradedCommRing) : Prop :=
  ∀ {m n : Int} (x : R.G m) (y : R.G n), R.mul x y = (Int.add_comm n m) ▸ R.mul y x

def IsTrivial (R : GradedCommRing) : Prop :=
  ∀ (n : Int) (x : R.G n), x = R.zero n

def IsBoundedBelow (R : GradedCommRing) : Prop :=
  ∃ N : Int, ∀ n : Int, n < N → ∀ x : R.G n, x = R.zero n

def IsBoundedAbove (R : GradedCommRing) : Prop :=
  ∃ M : Int, ∀ n : Int, M < n → ∀ x : R.G n, x = R.zero n

def TwoIsUnit (R : GradedCommRing) : Prop :=
  ∃ w : R.G 0, R.mul (R.add R.one R.one) w = R.one

def natPowUnit (R : GradedCommRing) (u : GradedUnit R 1) : (k : Nat) → R.G (Int.ofNat k)
  | 0 => R.one
  | k + 1 => R.mul (natPowUnit R u k) u.val

def negSuccPowUnit (R : GradedCommRing) (u : GradedUnit R 1) : (k : Nat) → R.G (Int.negSucc k)
  | 0 => u.inv
  | k + 1 => R.mul (negSuccPowUnit R u k) u.inv

def intPowUnit (R : GradedCommRing) (u : GradedUnit R 1) : (n : Int) → R.G n
  | Int.ofNat k => natPowUnit R u k
  | Int.negSucc k => negSuccPowUnit R u k

def shiftFromZero (R : GradedCommRing) (u : GradedUnit R 1) (n : Int) (x : R.G 0) : R.G n :=
  (Int.zero_add n) ▸ R.mul x (intPowUnit R u n)

def shiftToZero (R : GradedCommRing) (u : GradedUnit R 1) (n : Int) (x : R.G n) : R.G 0 :=
  (Int.add_right_neg n) ▸ R.mul x (intPowUnit R u (-n))

def binomNatMod2 : Nat → Nat → Bool
  | _, 0 => true
  | 0, _ + 1 => false
  | n + 1, k + 1 => xor (binomNatMod2 n k) (binomNatMod2 n (k + 1))

def binomIntMod2 : Int → Nat → Bool
  | Int.ofNat m, k => binomNatMod2 m k
  | Int.negSucc m, k => binomNatMod2 (m + k) k

def foldXor : Nat → (Nat → Bool) → Bool
  | 0, _ => false
  | n + 1, f => xor (foldXor n f) (f n)

def laurentF2 : GradedCommRing where
  G _ := Bool
  zero _ := false
  add := xor
  neg := id
  one := true
  mul := and
  add_assoc x y z := by cases x <;> cases y <;> cases z <;> rfl
  zero_add x := by cases x <;> rfl
  add_zero x := by cases x <;> rfl
  add_comm x y := by cases x <;> cases y <;> rfl
  add_left_neg x := by cases x <;> rfl
  mul_assoc {l m n} x y z := by
    have hcast : ∀ {a b : Int} (e : a = b) (v : Bool),
        (e ▸ v : (fun _ : Int => Bool) b) = v := fun e v => by cases e; rfl
    rw [hcast (Int.add_assoc l m n)]
    cases x <;> cases y <;> cases z <;> rfl
  one_mul {n} x := by
    have hcast : ∀ {a b : Int} (e : a = b) (v : Bool),
        (e ▸ v : (fun _ : Int => Bool) b) = v := fun e v => by cases e; rfl
    rw [hcast (Int.zero_add n)]
    cases x <;> rfl
  mul_one {n} x := by
    have hcast : ∀ {a b : Int} (e : a = b) (v : Bool),
        (e ▸ v : (fun _ : Int => Bool) b) = v := fun e v => by cases e; rfl
    rw [hcast (Int.add_zero n)]
    cases x <;> rfl
  left_distrib x y z := by cases x <;> cases y <;> cases z <;> rfl
  right_distrib x y z := by cases x <;> cases y <;> cases z <;> rfl
  mul_comm_graded {m n} x y := by
    have hcast : ∀ {a b : Int} (e : a = b) (v : Bool),
        (e ▸ v : (fun _ : Int => Bool) b) = v := fun e v => by cases e; rfl
    rw [hcast (Int.add_comm n m)]
    by_cases hp : ((m * n) % 2 == 0) = true
    · simp only [hp, ite_true]
      cases x <;> cases y <;> rfl
    · simp only [hp, id]
      cases x <;> cases y <;> rfl

def laurentUnit : GradedUnit laurentF2 1 where
  val := true
  inv := true
  mul_inv := rfl
  inv_mul := rfl

def tateSq (k : Nat) {n : Int} (x : laurentF2.G n) : laurentF2.G (n + Int.ofNat k) :=
  x && binomIntMod2 n k

def cob5Carrier (n : Int) : Type :=
  { b : Bool // b = true → n % 5 = 0 }

def cob5Zero (n : Int) : cob5Carrier n :=
  ⟨false, fun h => Bool.noConfusion h⟩

def cob5Add {n : Int} (x y : cob5Carrier n) : cob5Carrier n :=
  ⟨xor x.val y.val, fun h => by
    cases hx : x.val <;> cases hy : y.val <;> simp [hx, hy] at h
    · exact y.property hy
    · exact x.property hx⟩

def cob5Mul {m n : Int} (x : cob5Carrier m) (y : cob5Carrier n) : cob5Carrier (m + n) :=
  ⟨x.val && y.val, fun h => by
    cases hx : x.val <;> cases hy : y.val <;> simp [hx, hy] at h
    have hm := x.property hx
    have hn := y.property hy
    omega⟩

def cobordism5Loc : GradedCommRing where
  G := cob5Carrier
  zero := cob5Zero
  add := cob5Add
  neg := id
  one := ⟨true, fun _ => rfl⟩
  mul := cob5Mul
  add_assoc x y z := Subtype.ext (by
    dsimp [cob5Add]; cases x.val <;> cases y.val <;> cases z.val <;> rfl)
  zero_add x := Subtype.ext (by dsimp [cob5Add, cob5Zero]; cases x.val <;> rfl)
  add_zero x := Subtype.ext (by dsimp [cob5Add, cob5Zero]; cases x.val <;> rfl)
  add_comm x y := Subtype.ext (by dsimp [cob5Add]; cases x.val <;> cases y.val <;> rfl)
  add_left_neg x := Subtype.ext (by dsimp [cob5Add, cob5Zero, id]; cases x.val <;> rfl)
  mul_assoc {l m n} x y z := Subtype.ext (by
    have hcast : ∀ {a b : Int} (e : a = b) (v : cob5Carrier a),
        (e ▸ v : cob5Carrier b).val = v.val := fun e v => by cases e; rfl
    rw [hcast (Int.add_assoc l m n)]
    dsimp [cob5Mul]
    cases x.val <;> cases y.val <;> cases z.val <;> rfl)
  one_mul {n} x := Subtype.ext (by
    have hcast : ∀ {a b : Int} (e : a = b) (v : cob5Carrier a),
        (e ▸ v : cob5Carrier b).val = v.val := fun e v => by cases e; rfl
    rw [hcast (Int.zero_add n)]
    dsimp [cob5Mul]
    cases x.val <;> rfl)
  mul_one {n} x := Subtype.ext (by
    have hcast : ∀ {a b : Int} (e : a = b) (v : cob5Carrier a),
        (e ▸ v : cob5Carrier b).val = v.val := fun e v => by cases e; rfl
    rw [hcast (Int.add_zero n)]
    dsimp [cob5Mul]
    cases x.val <;> rfl)
  left_distrib x y z := Subtype.ext (by
    dsimp [cob5Mul, cob5Add]
    cases x.val <;> cases y.val <;> cases z.val <;> rfl)
  right_distrib x y z := Subtype.ext (by
    dsimp [cob5Mul, cob5Add]
    cases x.val <;> cases y.val <;> cases z.val <;> rfl)
  mul_comm_graded {m n} x y := Subtype.ext (by
    have hcast : ∀ {a b : Int} (e : a = b) (v : cob5Carrier a),
        (e ▸ v : cob5Carrier b).val = v.val := fun e v => by cases e; rfl
    rw [hcast (Int.add_comm n m)]
    by_cases hp : ((m * n) % 2 == 0) = true
    · simp only [hp, ite_true]
      dsimp [cob5Mul]
      cases x.val <;> cases y.val <;> rfl
    · simp only [hp, id]
      dsimp [cob5Mul]
      cases x.val <;> cases y.val <;> rfl)

def cobordism5Unit : GradedUnit cobordism5Loc 5 where
  val := (⟨true, fun _ => rfl⟩ : cob5Carrier 5)
  inv := (⟨true, fun _ => rfl⟩ : cob5Carrier (-5))
  mul_inv := rfl
  inv_mul := rfl

structure F2Vec where
  V : Type
  zero : V
  add : V → V → V
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  zero_add : ∀ x, add zero x = x
  add_zero : ∀ x, add x zero = x
  add_comm : ∀ x y, add x y = add y x
  add_self : ∀ x, add x x = zero

def foldAddF2 (M : F2Vec) : Nat → (Nat → M.V) → M.V
  | 0, _ => M.zero
  | n + 1, f => M.add (foldAddF2 M n f) (f n)

def degreeF2Vec (R : GradedCommRing) (h2 : IsCharTwo R) (n : Int) : F2Vec where
  V := R.G n
  zero := R.zero n
  add := R.add
  add_assoc := R.add_assoc
  zero_add := R.zero_add
  add_zero := R.add_zero
  add_comm := R.add_comm
  add_self := h2 n

def A1Coalg (M : F2Vec) : Type := Nat → M.V

def coact1 (M : F2Vec) (f : A1Coalg M) (a b : Nat) : M.V :=
  if binomNatMod2 (a + b) a then f (a + b) else M.zero

def counit1 (M : F2Vec) (f : A1Coalg M) : M.V := f 0

def incl1 (M : F2Vec) (m : M.V) : A1Coalg M :=
  fun a => if a == 0 then m else M.zero

def IsPrimitive1 (M : F2Vec) (f : A1Coalg M) : Prop :=
  ∀ a b : Nat, coact1 M f a b = (if a == 0 then f b else M.zero)

def Cobar (M : F2Vec) (s : Nat) : Type := (Fin (s + 1) → Nat) → M.V

def mergeIdx {s : Nat} (i : Fin (s + 1)) (x : Fin (s + 2) → Nat) (j : Fin (s + 1)) : Nat :=
  if h : j.val < i.val then
    x ⟨j.val, by omega⟩
  else if j.val = i.val then
    x ⟨i.val, by omega⟩ + x ⟨i.val + 1, by omega⟩
  else
    x ⟨j.val + 1, by omega⟩

def snocZero {s : Nat} (x : Fin (s + 1) → Nat) (j : Fin (s + 2)) : Nat :=
  if h : j.val < s + 1 then x ⟨j.val, h⟩ else 0

def cobarDiff (M : F2Vec) (s : Nat) (c : Cobar M s) : Cobar M (s + 1) :=
  fun x =>
    let term0 := if x ⟨0, by omega⟩ == 0 then c (fun j => x ⟨j.val + 1, by omega⟩) else M.zero
    let merges := foldAddF2 M (s + 1) (fun i =>
      if h : i < s + 1 then
        let fi : Fin (s + 1) := ⟨i, h⟩
        let a := x ⟨i, by omega⟩
        let b := x ⟨i + 1, by omega⟩
        if binomNatMod2 (a + b) a then c (mergeIdx fi x) else M.zero
      else M.zero)
    M.add term0 merges

def cobarHomotopy (M : F2Vec) (s : Nat) (c : Cobar M (s + 1)) : Cobar M s :=
  fun x => c (snocZero x)

def trinomMod2 (r s t : Nat) : Bool :=
  binomNatMod2 (r + s + t) r && binomNatMod2 (s + t) s

def A2Coalg (M : F2Vec) : Type := Nat → Nat → M.V

def coact2 (M : F2Vec) (f : A2Coalg M) (a1 b1 a2 b2 : Nat) : M.V :=
  foldAddF2 M (min (a1 / 2) a2 + 1) (fun s =>
    if binomNatMod2 (a1 + a2 - 3 * s) (a1 - 2 * s) && trinomMod2 b1 s b2 then
      f (a1 + a2 - 3 * s) (b1 + b2 + s)
    else M.zero)

def incl2 (M : F2Vec) (m : M.V) : A2Coalg M :=
  fun a b => if a == 0 && b == 0 then m else M.zero

def IsPrimitive2 (M : F2Vec) (f : A2Coalg M) : Prop :=
  ∀ a1 b1 a2 b2 : Nat, coact2 M f a1 b1 a2 b2 = (if a1 == 0 && b1 == 0 then f a2 b2 else M.zero)

def xi2Basis (M : F2Vec) (m : M.V) : A2Coalg M :=
  fun a b => if a == 0 && b == 1 then m else M.zero

theorem main :

    (∀ (R : GradedCommRing) (d : Int), IsOdd d → GradedUnit R d →
      IsCharTwo R ∧ IsStrictlyComm R) ∧
    (∀ (R : GradedCommRing) (u : GradedUnit R 1) (n : Int),
      (∀ x : R.G 0, shiftToZero R u n (shiftFromZero R u n x) = x) ∧
      (∀ y : R.G n, shiftFromZero R u n (shiftToZero R u n y) = y) ∧
      (∀ x y : R.G 0, shiftFromZero R u n (R.add x y) =
        R.add (shiftFromZero R u n x) (shiftFromZero R u n y))) ∧

    (¬ IsTrivial laurentF2 ∧
      IsOdd 1 ∧
      (∀ (n : Int) (x : laurentF2.G n),
        (Int.add_zero n) ▸ tateSq 0 x = x) ∧
      (∀ (k : Nat), k > 0 → tateSq k laurentF2.one = false) ∧
      (∀ (a b : Int) (k : Nat) (x : laurentF2.G a) (y : laurentF2.G b),
        tateSq k (laurentF2.mul x y) =
          foldXor (k + 1) (fun i =>
            tateSq i x && tateSq (k - i) y)) ∧
      (tateSq 1 (laurentUnit.val) = true ∧
        (∀ k : Nat, tateSq (k + 2) (laurentUnit.val) = false) ∧
        (∀ k : Nat, tateSq k (laurentUnit.inv) = true))) ∧
    (¬ IsTrivial cobordism5Loc ∧
      IsOdd 5 ∧
      (cobordism5Unit.val ≠ cobordism5Loc.zero 5) ∧
      (∀ x : cobordism5Loc.G 1, x = cobordism5Loc.zero 1)) ∧

    (∀ (R : GradedCommRing) (h2 : IsCharTwo R) (deg : Int),
      let M := degreeF2Vec R h2 deg

      (∀ (f : A1Coalg M) (a b c : Nat),
        (if binomNatMod2 (a + b) a then coact1 M f (a + b) c else M.zero) =
        (if binomNatMod2 (b + c) b then coact1 M f a (b + c) else M.zero)) ∧
      (∀ (f : A1Coalg M) (a : Nat),
        coact1 M f 0 a = f a ∧ coact1 M f a 0 = f a) ∧

      (∀ m : M.V, IsPrimitive1 M (incl1 M m) ∧ counit1 M (incl1 M m) = m) ∧
      (∀ f : A1Coalg M, IsPrimitive1 M f → incl1 M (counit1 M f) = f) ∧

      (∀ (s : Nat) (c : Cobar M (s + 1)) (x : Fin (s + 2) → Nat),
        M.add (cobarDiff M s (cobarHomotopy M s c) x)
              (cobarHomotopy M (s + 1) (cobarDiff M (s + 1) c) x) = c x) ∧
      (∀ (s : Nat) (c : Cobar M (s + 1)),
        (∀ x, cobarDiff M (s + 1) c x = M.zero) →
        ∀ x, cobarDiff M s (cobarHomotopy M s c) x = c x) ∧

      (∀ (f : A2Coalg M) (a b : Nat),
        coact2 M f 0 0 a b = f a b ∧ coact2 M f a b 0 0 = f a b) ∧
      (∀ (m : M.V) (a1 b1 a2 b2 : Nat),
        coact2 M (xi2Basis M m) a1 b1 a2 b2 =
          if (a1 == 0 && b1 == 1 && a2 == 0 && b2 == 0) ||
             (a1 == 2 && b1 == 0 && a2 == 1 && b2 == 0) ||
             (a1 == 0 && b1 == 0 && a2 == 0 && b2 == 1)
          then m else M.zero) ∧
      (∀ (f : A2Coalg M), IsPrimitive2 M f ↔ f = incl2 M (f 0 0))) ∧

    (∀ (R : GradedCommRing) (d : Int), IsOdd d → GradedUnit R d → TwoIsUnit R → IsTrivial R) ∧
    (∀ (R : GradedCommRing) (d : Int), d ≠ 0 → GradedUnit R d → IsBoundedBelow R → IsTrivial R) ∧
    (∀ (R : GradedCommRing) (d : Int), d ≠ 0 → GradedUnit R d → IsBoundedAbove R → IsTrivial R) := by
  sorry

end OMA.S_mo_417873
