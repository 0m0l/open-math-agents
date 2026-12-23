import Mathlib.Init

/-!
MO 496324, Questions 1 and 2. Choose the metric upstairs by pullback.
Use harmonic representatives on the quotient and their pullbacks for
the invariant parameters, as in the question. The assertion is for
these compatible Kuranishi charts, not arbitrary coordinate changes.

Work on a sufficiently small common parameter neighbourhood T. A and B
are spaces of tangent-valued (0,1) and (0,2) forms. The Green operator
G and harmonic projection H are specified by the Hodge decomposition
and uniqueness on the orthogonal complement. D includes the constant
and sign multiplying the formal adjoint. The standard Kuranishi implicit
function theorem supplies the small solution and local uniqueness.
Only local differential operators (bracket, Laplacian L, adjoint)
commute with pullback by hypothesis, since the covering is locally
isometric and holomorphic. No naturality of H, G or the solution is
postulated. We prove equality of the maps, not just of their zero sets.
-/

namespace OMA.S_mo_496324

structure Chart (T A B : Type) where
  zero : B
  add : A → A → A
  sub : B → B → B
  L : B → B
  H : B → B
  G : B → B
  D : B → A
  bracket : A → A → B
  param : T → A
  small : A → Prop
  sol : T → A
  harm : ∀ x, L (H x) = zero
  perp : ∀ x, H (L x) = zero
  split : ∀ x, L (G x) = sub x (H x)
  normG : ∀ x, H (G x) = zero
  project : ∀ x y, L y = zero → (∃ z, L z = sub x y) → H x = y
  uniqueG : ∀ x y, L x = L y → H x = zero → H y = zero → x = y
  inBall : ∀ t, small (sol t)
  fix : ∀ t, sol t = add (param t) (D (G (bracket (sol t) (sol t))))
  unique : ∀ t x, small x → x = add (param t) (D (G (bracket x x))) → sol t = x

variable {T A B : Type}

def quad (C : Chart T A B) (s t : T) := C.H (C.bracket (C.param s) (C.param t))

def kur (C : Chart T A B) (t : T) := C.H (C.bracket (C.sol t) (C.sol t))

theorem main : ∀ {T A B U V : Type} (Y : Chart T A B) (X : Chart T U V)
    (p : A → U) (q : B → V),
    (∀ x y, q x = q y → x = y) →
    q Y.zero = X.zero →
    (∀ x y, p (Y.add x y) = X.add (p x) (p y)) →
    (∀ x y, q (Y.sub x y) = X.sub (q x) (q y)) →
    (∀ x, q (Y.L x) = X.L (q x)) →
    (∀ x, p (Y.D x) = X.D (q x)) →
    (∀ x y, q (Y.bracket x y) = X.bracket (p x) (p y)) →
    (∀ t, p (Y.param t) = X.param t) →
    (∀ x, Y.small x → X.small (p x)) →
    (∀ s t, quad X s t = q (quad Y s t)) ∧
    (∀ t, kur X t = q (kur Y t)) ∧
    (∀ t, kur X t = X.zero ↔ kur Y t = Y.zero) ∧
    (∀ t, quad X t t = X.zero ↔ quad Y t t = Y.zero) := by
  sorry

end OMA.S_mo_496324
