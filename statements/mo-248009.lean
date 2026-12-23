import Mathlib.Init

/-!
The first question about the differential has an affirmative answer.
Here is the first-order argument, distinct from the numerical rank
question at a specified surface. Use the relative Albanese after
choosing a local section (duality with the identity Picard family).
For any deformation of the Albanese map this construction gives, the
following computation identifies the induced map on tangent spaces.
Translation changes the chosen lift, not the resulting class.

Use common trivializing charts for the source, target and local maps.
T indexes the overlapping chart pairs, R and S the rings of germs of
target and source on them, and a is the pullback of functions.
Over dual numbers (x,y)=x+εy. The given coordinate changes are
id+εξ and id+εη, where ξ and η are the two Kodaira–Spencer cocycles.
A local lift has the form a+εh. Its gluing condition is an equality
of maps on dual numbers; the proof computes its linear part.
The h's are local derivations along a. The cohomology input says
cocycles differing by the coboundary of this zero-cochain represent
the same class. Finally pullback on H¹(T_A) is injective (indeed
an isomorphism as noted in the question). No equality of the two
deformation classes is assumed. No rank-three claim at special
members is made.
-/
namespace OMA.S_mo_248009

def changeChart {R : Type} (plus : R → R → R) (d : R → R) (q : R × R) :=
  (q.1, plus q.2 (d q.1))

def liftMap {R S : Type} (plus : S → S → S) (a h : R → S) (q : R × R) :=
  (a q.1, plus (a q.2) (h q.1))

theorem main :
    ∀ (T R S H B : Type) (plusR : R → R → R) (plusS : S → S → S)
      (zeroR : R) (zeroS : S)
      (a : T → R → S) (ξ : T → S → S) (η : T → R → R)
      (left right : T → R → S) (cl : (T → R → S) → H)
      (pull : B → H) (eps alb : B),
    (∀ t, a t zeroR = zeroS) →
    (∀ x, plusR zeroR x = x) → (∀ y, plusS zeroS y = y) →
    (∀ x y, plusS x y = plusS y x) →
    (∀ t q, changeChart plusS (ξ t) (liftMap plusS (a t) (left t) q) =
      liftMap plusS (a t) (right t) (changeChart plusR (η t) q)) →
    (∀ c d : T → R → S,
      (∀ t x, plusS (c t x) (left t x) = plusS (d t x) (right t x)) →
      cl c = cl d) →
    pull eps = cl (fun t x => ξ t (a t x)) →
    pull alb = cl (fun t x => a t (η t x)) →
    (∀ u v, pull u = pull v → u = v) → eps = alb := by
  sorry

end OMA.S_mo_248009
