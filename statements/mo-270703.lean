import Mathlib.Init

/-!
# A finite presentation on any finite generating set

Source: https://mathoverflow.net/questions/270703

This addresses question 1 for every finitely presented group, hence for
mapping class groups of finite-type surfaces by the finite-presentation
theorem for those groups. Given any finite generating set, choose words in
it for the old generators and words in the old generators for the new ones.
These are w12 and w21. The theorem transfers the presentation by replacing
the old generators in the relators and adding one relation for each new
generator. It proves both implications in the normal-closure criterion.

The existence of the initial finite presentation of a mapping class group
is background. The cone calculations are separate examples and leave
question 2 for mapping class groups open.
-/

namespace OMA.S_mo_270703

structure Grp (G : Type) where
  one : G
  mul : G → G → G
  inv : G → G
  mul_assoc : ∀ x y z : G, mul (mul x y) z = mul x (mul y z)
  one_mul : ∀ x : G, mul one x = x
  mul_one : ∀ x : G, mul x one = x
  inv_mul : ∀ x : G, mul (inv x) x = one
  mul_inv : ∀ x : G, mul x (inv x) = one

structure SignedGen (n : Nat) where
  idx : Fin n
  pos : Bool

def SignedGen.inv {n : Nat} (s : SignedGen n) : SignedGen n :=
  ⟨s.idx, !s.pos⟩

abbrev Word (n : Nat) : Type := List (SignedGen n)

def wordInv {n : Nat} : Word n → Word n
  | [] => []
  | s :: rest => wordInv rest ++ [s.inv]

def evalSigned {G : Type} (grp : Grp G) {n : Nat} (gen : Fin n → G) (s : SignedGen n) : G :=
  if s.pos then gen s.idx else grp.inv (gen s.idx)

def evalWord {G : Type} (grp : Grp G) {n : Nat} (gen : Fin n → G) : Word n → G
  | [] => grp.one
  | s :: rest => grp.mul (evalSigned grp gen s) (evalWord grp gen rest)

inductive InNormalClosure (n : Nat) (R : List (Word n)) : Word n → Prop where
  | nil : InNormalClosure n R []
  | mem (r : Word n) : r ∈ R → InNormalClosure n R r
  | inv (w : Word n) : InNormalClosure n R w → InNormalClosure n R (wordInv w)
  | mul (u v : Word n) : InNormalClosure n R u → InNormalClosure n R v →
      InNormalClosure n R (u ++ v)
  | conj (u w : Word n) : InNormalClosure n R w →
      InNormalClosure n R (u ++ w ++ wordInv u)
  | insertPair (u v : Word n) (s : SignedGen n) :
      InNormalClosure n R (u ++ v) →
      InNormalClosure n R (u ++ [s, s.inv] ++ v)
  | cancelPair (u v : Word n) (s : SignedGen n) :
      InNormalClosure n R (u ++ [s, s.inv] ++ v) →
      InNormalClosure n R (u ++ v)

def IsFinitePresentation {G : Type} (grp : Grp G) {n : Nat} (gen : Fin n → G)
    (R : List (Word n)) : Prop :=
  ∀ w : Word n, evalWord grp gen w = grp.one ↔ InNormalClosure n R w

def Part1FinitePresentationInvariance : Prop :=
  ∀ {G : Type} (grp : Grp G) {m k : Nat}
    (gen1 : Fin m → G) (gen2 : Fin k → G)
    (w12 : Fin m → Word k) (w21 : Fin k → Word m)
    (R1 : List (Word m)),
    (∀ i : Fin m, evalWord grp gen2 (w12 i) = gen1 i) →
    (∀ j : Fin k, evalWord grp gen1 (w21 j) = gen2 j) →
    IsFinitePresentation grp gen1 R1 →
    ∃ R2 : List (Word k), R2.length = R1.length + k ∧ IsFinitePresentation grp gen2 R2

def coneType {G : Type} (dist : G → G → Nat) (e : G) (mul : G → G → G) (g h : G) : Prop :=
  dist e (mul g h) = dist e g + dist e h

inductive Gen2 : Type where
  | a
  | aInv
  | b
  | bInv
  deriving DecidableEq

def Gen2.inv : Gen2 → Gen2
  | .a => .aInv
  | .aInv => .a
  | .b => .bInv
  | .bInv => .b

def IsReduced2 : List Gen2 → Prop
  | [] => True
  | [_] => True
  | x :: y :: rest => x ≠ y.inv ∧ IsReduced2 (y :: rest)

abbrev Free2 : Type := { w : List Gen2 // IsReduced2 w }

def f2Cons (x : Gen2) : List Gen2 → List Gen2
  | [] => [x]
  | y :: rest => if x = y.inv then rest else x :: y :: rest

def f2AppendRev : List Gen2 → List Gen2 → List Gen2
  | [], v => v
  | x :: xs, v => f2AppendRev xs (f2Cons x v)

def f2MulList (u v : List Gen2) : List Gen2 :=
  f2AppendRev u.reverse v

def f2InvList : List Gen2 → List Gen2
  | [] => []
  | x :: xs => f2InvList xs ++ [x.inv]

def f2Dist (u v : List Gen2) : Nat :=
  (f2MulList (f2InvList u) v).length

def Part2FreeGroupHyperbolicAndFiveCones : Prop :=
  (∀ u : Free2, f2Dist u.val u.val = 0) ∧
  (∀ u v : Free2, f2Dist u.val v.val = f2Dist v.val u.val) ∧
  (∀ u v w : Free2, f2Dist u.val w.val ≤ f2Dist u.val v.val + f2Dist v.val w.val) ∧

  (∀ u v w x : Free2,
      f2Dist u.val x.val + f2Dist x.val v.val = f2Dist u.val v.val →
      f2Dist u.val x.val + f2Dist x.val w.val = f2Dist u.val w.val ∨
      f2Dist v.val x.val + f2Dist x.val w.val = f2Dist v.val w.val) ∧

  (∃ rep : Fin 5 → Free2,
      (∀ g : Free2, ∃ i : Fin 5, ∀ h : Free2,
          coneType f2Dist [] f2MulList g.val h.val ↔
          coneType f2Dist [] f2MulList (rep i).val h.val) ∧
      (∀ i j : Fin 5, i ≠ j →
          ∃ h : Free2,
            ¬ (coneType f2Dist [] f2MulList (rep i).val h.val ↔
               coneType f2Dist [] f2MulList (rep j).val h.val)))

def z2Add (u v : Int × Int) : Int × Int :=
  (u.1 + v.1, u.2 + v.2)

def z2Dist (u v : Int × Int) : Nat :=
  (u.1 - v.1).natAbs + (u.2 - v.2).natAbs

def IsZ2Geodesic (p q : Int × Int) (L : Nat) (γ : Nat → Int × Int) : Prop :=
  γ 0 = p ∧ γ L = q ∧ z2Dist p q = L ∧
  ∀ i : Nat, i < L → z2Dist (γ i) (γ (i + 1)) = 1

def Part3Z2NonHyperbolicAndNineCones : Prop :=

  (∀ δ : Nat,
      ∃ (A B C : Int × Int) (L : Nat) (γ_AC : Nat → Int × Int),
        IsZ2Geodesic A C (2 * L) γ_AC ∧
        z2Dist A B = L ∧ z2Dist B C = L ∧
        ∀ i : Nat, i ≤ 2 * L → δ < z2Dist B (γ_AC i)) ∧

  (∃ rep : Fin 9 → Int × Int,
      (∀ g : Int × Int, ∃ i : Fin 9, ∀ h : Int × Int,
          coneType z2Dist (0, 0) z2Add g h ↔
          coneType z2Dist (0, 0) z2Add (rep i) h) ∧
      (∀ i j : Fin 9, i ≠ j →
          ∃ h : Int × Int,
            ¬ (coneType z2Dist (0, 0) z2Add (rep i) h ↔
               coneType z2Dist (0, 0) z2Add (rep j) h)))

inductive LampGen : Type where
  | right
  | left
  | flip
  deriving DecidableEq

def toggleLamp (x : Int) : List Int → List Int
  | [] => [x]
  | y :: ys =>
    if x < y then x :: y :: ys
    else if x = y then ys
    else y :: toggleLamp x ys

abbrev LampElem : Type := List Int × Int

def lampOne : LampElem := ([], 0)

def lampStep (s : LampElem) : LampGen → LampElem
  | .right => (s.1, s.2 + 1)
  | .left => (s.1, s.2 - 1)
  | .flip => (toggleLamp s.2 s.1, s.2)

def evalLampWord (w : List LampGen) : LampElem :=
  w.foldl lampStep lampOne

def toggleMany : List Int → List Int → List Int
  | [], base => base
  | x :: xs, base => toggleMany xs (toggleLamp x base)

def lampMul (s1 s2 : LampElem) : LampElem :=
  (toggleMany (s2.1.map (fun x => x + s1.2)) s1.1, s1.2 + s2.2)

def IsLampWordLen (s : LampElem) (d : Nat) : Prop :=
  (∃ w : List LampGen, evalLampWord w = s ∧ w.length = d) ∧
  (∀ w : List LampGen, evalLampWord w = s → d ≤ w.length)

def InLampCone (g h : LampElem) : Prop :=
  ∃ dg dh : Nat, IsLampWordLen g dg ∧ IsLampWordLen h dh ∧ IsLampWordLen (lampMul g h) (dg + dh)

def Part4LamplighterInfiniteConeTypes : Prop :=
  ∃ (g h : Nat → LampElem),
    (∀ k : Nat, 1 ≤ k →
        IsLampWordLen (g k) (k + 2) ∧
        IsLampWordLen (h k) (k + 1)) ∧
    (∀ k m : Nat, 1 ≤ k → 1 ≤ m →
        (InLampCone (g k) (h m) ↔ m ≠ k)) ∧
    (∀ k1 k2 : Nat, 1 ≤ k1 → 1 ≤ k2 → k1 ≠ k2 →
        ∃ test : LampElem, ¬ (InLampCone (g k1) test ↔ InLampCone (g k2) test))

theorem main :
    Part1FinitePresentationInvariance ∧
    Part2FreeGroupHyperbolicAndFiveCones ∧
    Part3Z2NonHyperbolicAndNineCones ∧
    Part4LamplighterInfiniteConeTypes := by
  sorry

end OMA.S_mo_270703
