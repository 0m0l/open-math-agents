import Mathlib.Init

-- Equivalence of the Verschiebung and Katz-Mazur derivation definitions
-- of the Hasse invariant for 1-dimensional formal group laws in characteristic p.

namespace OMA.S_mo_236276

structure CommRingS where
  E : Type
  zero : E
  one : E
  add : E → E → E
  neg : E → E
  mul : E → E → E
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_zero : ∀ a, add a zero = a
  add_comm : ∀ a b, add a b = add b a
  add_neg : ∀ a, add a (neg a) = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  mul_comm : ∀ a b, mul a b = mul b a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  right_distrib : ∀ a b c, mul (add a b) c = add (mul a c) (mul b c)

def NatPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d, d ∣ p → d = 1 ∨ d = p

def natCastR (R : CommRingS) : Nat → R.E
  | 0 => R.zero
  | n + 1 => R.add (natCastR R n) R.one

def powR (R : CommRingS) (x : R.E) : Nat → R.E
  | 0 => R.one
  | n + 1 => R.mul (powR R x n) x

def sumNat (R : CommRingS) : Nat → (Nat → R.E) → R.E
  | 0, _ => R.zero
  | n + 1, f => R.add (sumNat R n f) (f n)

abbrev FPS (R : CommRingS) : Type := Nat → R.E

def zeroFPS (R : CommRingS) : FPS R := fun _ => R.zero

def oneFPS (R : CommRingS) : FPS R := fun n => if n = 0 then R.one else R.zero

def varT (R : CommRingS) : FPS R := fun n => if n = 1 then R.one else R.zero

def smulFPS (R : CommRingS) (c : R.E) (f : FPS R) : FPS R :=
  fun n => R.mul c (f n)

def mulFPS (R : CommRingS) (f g : FPS R) : FPS R :=
  fun n => sumNat R (n + 1) (fun i => R.mul (f i) (g (n - i)))

def powFPS (R : CommRingS) (f : FPS R) : Nat → FPS R
  | 0 => oneFPS R
  | k + 1 => mulFPS R (powFPS R f k) f

def derivFPS (R : CommRingS) (f : FPS R) : FPS R :=
  fun n => R.mul (natCastR R (n + 1)) (f (n + 1))

abbrev FPS2 (R : CommRingS) : Type := Nat → Nat → R.E

def eval2 (R : CommRingS) (F : FPS2 R) (g h : FPS R) : FPS R :=
  fun n =>
    sumNat R (n + 1) (fun i =>
      sumNat R (n + 1 - i) (fun j =>
        R.mul (F i j) (mulFPS R (powFPS R g i) (powFPS R h j) n)))

abbrev FPS3 (R : CommRingS) : Type := Nat → Nat → Nat → R.E

def oneFPS3 (R : CommRingS) : FPS3 R :=
  fun i j k => if i = 0 ∧ j = 0 ∧ k = 0 then R.one else R.zero

def varX3 (R : CommRingS) : FPS3 R :=
  fun i j k => if i = 1 ∧ j = 0 ∧ k = 0 then R.one else R.zero

def varY3 (R : CommRingS) : FPS3 R :=
  fun i j k => if i = 0 ∧ j = 1 ∧ k = 0 then R.one else R.zero

def varZ3 (R : CommRingS) : FPS3 R :=
  fun i j k => if i = 0 ∧ j = 0 ∧ k = 1 then R.one else R.zero

def mulFPS3 (R : CommRingS) (f g : FPS3 R) : FPS3 R :=
  fun a b c =>
    sumNat R (a + 1) (fun i =>
      sumNat R (b + 1) (fun j =>
        sumNat R (c + 1) (fun k =>
          R.mul (f i j k) (g (a - i) (b - j) (c - k)))))

def powFPS3 (R : CommRingS) (f : FPS3 R) : Nat → FPS3 R
  | 0 => oneFPS3 R
  | k + 1 => mulFPS3 R (powFPS3 R f k) f

def eval2In3 (R : CommRingS) (F : FPS2 R) (g h : FPS3 R) : FPS3 R :=
  fun a b c =>
    sumNat R (a + b + c + 1) (fun i =>
      sumNat R (a + b + c + 1 - i) (fun j =>
        R.mul (F i j) (mulFPS3 R (powFPS3 R g i) (powFPS3 R h j) a b c)))

structure FormalGroupLaw (R : CommRingS) where
  F : FPS2 R
  unit_right : ∀ i, F i 0 = if i = 1 then R.one else R.zero
  unit_left : ∀ j, F 0 j = if j = 1 then R.one else R.zero
  comm : ∀ i j, F i j = F j i
  assoc :
    eval2In3 R F (eval2In3 R F (varX3 R) (varY3 R)) (varZ3 R) =
    eval2In3 R F (varX3 R) (eval2In3 R F (varY3 R) (varZ3 R))

def invDiffUnit {R : CommRingS} (G : FormalGroupLaw R) : FPS R :=
  fun i => G.F i 1

def invDeriv {R : CommRingS} (G : FormalGroupLaw R) (f : FPS R) : FPS R :=
  mulFPS R (invDiffUnit G) (derivFPS R f)

def iterDeriv {R : CommRingS} (G : FormalGroupLaw R) : Nat → FPS R → FPS R
  | 0, f => f
  | k + 1, f => invDeriv G (iterDeriv G k f)

def iterScaledDeriv {R : CommRingS} (G : FormalGroupLaw R) (lam : R.E) : Nat → FPS R → FPS R
  | 0, f => f
  | k + 1, f => smulFPS R lam (invDeriv G (iterScaledDeriv G lam k f))

def mulBy {R : CommRingS} (G : FormalGroupLaw R) : Nat → FPS R
  | 0 => zeroFPS R
  | m + 1 => eval2 R G.F (mulBy G m) (varT R)

def hasseVerschiebung {R : CommRingS} (G : FormalGroupLaw R) (p : Nat) : R.E :=
  mulBy G p p

def hasseKM {R : CommRingS} (G : FormalGroupLaw R) (p : Nat) : R.E :=
  iterDeriv G p (varT R) 0

theorem main :
    (∀ (p : Nat), NatPrime p →
      ∀ (R : CommRingS), natCastR R p = R.zero →
      ∀ (G : FormalGroupLaw R),
        (∃ V : FPS R,
          V 0 = R.zero ∧
          (∀ n, mulBy G p n = if p ∣ n then V (n / p) else R.zero) ∧
          V 1 = hasseVerschiebung G p) ∧
        (∀ f : FPS R,
          iterDeriv G p f = smulFPS R (hasseKM G p) (invDeriv G f)) ∧
        hasseVerschiebung G p = hasseKM G p ∧
        (∀ (lam : R.E) (f : FPS R),
          iterScaledDeriv G lam p f =
            smulFPS R (R.mul (powR R lam (p - 1)) (hasseVerschiebung G p))
              (smulFPS R lam (invDeriv G f)))) ∧
    (∀ (p : Nat), NatPrime p →
      ∃ (R : CommRingS) (Gord Gss : FormalGroupLaw R),
        natCastR R p = R.zero ∧
        R.one ≠ R.zero ∧
        hasseVerschiebung Gord p = R.one ∧
        hasseKM Gord p = R.one ∧
        hasseVerschiebung Gss p = R.zero ∧
        hasseKM Gss p = R.zero) := by
  sorry

end OMA.S_mo_236276
