import Mathlib.Init

/-!
MO 233870, second question (Lemma 1). Instead of assuming a local
action on points, differentiate twice on smooth functions. F denotes
smooth functions, the vectors act as derivations, and P, Q, R denote
pullbacks by the complete flows of X, Y and Z. B(t) is the derivation
for Ad(exp(tX))Y; the sign in its ODE is the anti-homomorphism
convention for a left action. Thus Z=B(1) from differentiating the
given Lie group identity. Time T is the real line; neg is negation.

Jet u v means u is a smooth curve with derivative v. The only rules
used are the product rule for composing a smooth curve with a flow
(or with B), differentiation of the adjoint representation, and
constancy for zero derivative. These apply to smooth function-valued
curves by evaluating at each point. No flow conjugacy law or local
action is assumed. Equality of pullbacks on every function separates
points. The same proof works at every time t, including large times.
-/

namespace OMA.S_mo_233870

structure Calculus (T F : Type) where
  o : T
  neg : T → T
  zero : F
  add : F → F → F
  minus : F → F
  cancel : ∀ x, add x (minus x) = zero
  cancelRev : ∀ x, add (minus x) x = zero
  assoc : ∀ x y z, add (add x y) z = add x (add y z)
  left : ∀ x, add zero x = x
  right : ∀ x, add x zero = x
  jet : (T → F) → (T → F) → Prop
  const : ∀ x, jet (fun _ => x) (fun _ => zero)
  flat : ∀ u v, jet u v → (∀ t, v t = zero) → ∀ t, u t = u o

structure Flow {T F : Type} (C : Calculus T F) (X : F → F) where
  atT : T → F → F
  start : ∀ f, atT C.o f = f
  inv : ∀ t f, atT (C.neg t) (atT t f) = f
  inv' : ∀ t f, atT t (atT (C.neg t) f) = f
  zero : ∀ t, atT t C.zero = C.zero
  forward : ∀ u v, C.jet u v →
    C.jet (fun t => atT t (u t)) (fun t => atT t (C.add (X (u t)) (v t)))
  backward : ∀ f, C.jet (fun t => atT (C.neg t) f)
    (fun t => C.minus (X (atT (C.neg t) f)))

theorem main : ∀ {T F : Type} (C : Calculus T F) (X Y : F → F)
    (P : Flow C X) (Q : Flow C Y) (B : T → F → F),
    B C.o = Y →
    (∀ u v, C.jet u v →
      C.jet (fun t => B t (u t)) (fun t =>
        C.add (C.add (C.minus (X (B t (u t)))) (B t (X (u t)))) (B t (v t)))) →
    (∀ t f, B t (C.minus f) = C.minus (B t f)) →
    (∀ t f, P.atT t (C.minus f) = C.minus (P.atT t f)) →
    (∀ t u v, C.jet u v → C.jet (fun s => P.atT t (u s)) (fun s => P.atT t (v s))) →
    ∀ t (R : Flow C (B t)) s f,
      R.atT s f = P.atT (C.neg t) (Q.atT s (P.atT t f)) := by
  sorry

end OMA.S_mo_233870
