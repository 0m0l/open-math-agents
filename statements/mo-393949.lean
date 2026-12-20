import Mathlib.Init

/-!
MO 393949, finite-field question. An exhaustive (not fast) addition
table algorithm for an arbitrary smooth projective curve, using divisor
arithmetic and Riemann–Roch spaces, with no group invariants as input.

Choose B of degree m ≥ g, e.g. a large multiple of a hyperplane section.
List effective rational divisors of degree m: enumerate the closed points
of degrees ≤ m via Frobenius orbits over the finite extensions of degrees
1 through m and take the finite weighted partitions. Finite fields have
trivial Brauer group, so rational degree-zero divisors modulo principal
ones give J(k). Translate by B. The two actual table operations below
consult only that list and the Boolean test dim L(D)>0.

The abstract divisor interface states the elementary rules used: an
effective divisor of degree zero is zero, L(D) has a nonzero element
exactly when D is linearly equivalent to an effective divisor, and the
Riemann–Roch lower bound in degree ≥ g. We derive the equality test,
coverage and termination/correctness of first-match lookup for addition.
Duplicate labels are identified by the proved equality test.
-/

namespace OMA.S_mo_393949

structure Divisors (D : Type) where
  zero : D
  plus : D → D → D
  sub : D → D → D
  deg : D → Int
  eff : D → Prop
  equiv : D → D → Prop
  test : D → Bool
  genus : Int
  degPlus : ∀ x y, deg (plus x y) = deg x + deg y
  degSub : ∀ x y, deg (sub x y) = deg x - deg y
  eff0 : ∀ e, eff e → deg e = 0 → e = zero
  effZero : eff zero
  degZero : deg zero = 0
  eq0 : ∀ x y, equiv (sub x y) zero ↔ equiv x y
  sections : ∀ d, test d = true ↔ ∃ e, eff e ∧ deg e = deg d ∧ equiv d e
  rr : ∀ d, genus ≤ deg d → test d = true

variable {D : Type}

def reduceDiv (X : Divisors D) (d : D) : List D → Option D
  | [] => none
  | e :: l => if X.test (X.sub d e) then some e else reduceDiv X d l

def addLabel (X : Divisors D) (B : D) (l : List D) (a b : D) :=
  reduceDiv X (X.sub (X.plus a b) B) l

theorem main : ∀ (D : Type) (X : Divisors D) (B : D) (l : List D),
    X.genus ≤ X.deg B →
    (∀ e, e ∈ l ↔ X.eff e ∧ X.deg e = X.deg B) →
    (∀ x y, X.deg x = X.deg y →
      (X.test (X.sub x y) = true ↔ X.equiv x y)) ∧
    (∀ d, X.deg d = 0 → ∃ e, e ∈ l ∧ reduceDiv X (X.plus d B) l = some e ∧
      X.equiv (X.plus d B) e) ∧
    (∀ a b, a ∈ l → b ∈ l → ∃ e, e ∈ l ∧ addLabel X B l a b = some e ∧
      X.equiv (X.sub (X.plus a b) B) e) := by
  sorry

end OMA.S_mo_393949
