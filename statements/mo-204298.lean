import Mathlib.Init

/-!
No. In the free profinite group choose a profinite unit u equal
to 7 modulo 60 (take component 7 away from 7 and component 1 at 7),
and v its inverse, 43 modulo 60. Fix y and send
  x ↦ (x^u y)^v y^(−v).
By freeness this defines a continuous endomorphism. The first part
verifies an explicit two-sided inverse word using only the power laws
and right cancellation, so this really gives a profinite automorphism.
The second part computes the action on the abelianization.

By Nielsen's theorem a discrete rank-two automorphism takes [x,y] to
a conjugate of it or its inverse. The condition persists on taking
closures, since conjugacy classes in a profinite group are compact,
and is independent of the inner representative. In particular, under
any fixed finite specialization where the original commutator cubed
is 1 the transformed commutator cubed must still be 1. We disprove
this directly on five letters. X is a transposition, Y a four-cycle,
XY a five-cycle, so u acts on X by exponent 1 and v acts on XY,Y by
exponent 3. Thus the displayed class is outside even the whole closure
of the discrete outer automorphism group, hence outside the image of
its congruence kernel.
-/
namespace OMA.S_mo_204298

def word {G : Type} (m : G → G → G) (i U V : G → G) (x y : G) :=
  m (V (m (U x) y)) (i (V y))
def undo {G : Type} (m : G → G → G) (i U V : G → G) (x y : G) :=
  V (m (U (m x (V y))) (i y))

abbrev PermWord := Fin 5 → Fin 5
def X : PermWord := fun j => if j = 3 then 4 else if j = 4 then 3 else j
def Y : PermWord
  | 0 => 1
  | 1 => 2
  | 2 => 3
  | 3 => 0
  | _ => 4
def it (f : PermWord) : Nat → PermWord
  | 0 => id
  | n+1 => f ∘ it f n

def Z := it (X ∘ Y) 3 ∘ Y
def Zi := it Y 3 ∘ it (X ∘ Y) 2
def comm (x xi : PermWord) := x ∘ Y ∘ xi ∘ it Y 3

theorem main :
    (∀ (G : Type) (m : G → G → G) (i U V : G → G),
      (∀ a b, m (m a b) (i b) = a) →
      (∀ a b, m (m a (i b)) b = a) →
      (∀ a, U (V a) = a) → (∀ a, V (U a) = a) →
      ∀ x y, undo m i U V (word m i U V x y) y = x ∧
        word m i U V (undo m i U V x y) y = x) ∧
    (∀ (A : Type) (add : A → A → A) (neg U V : A → A),
      (∀ a b, add (add a b) (neg b) = a) →
      (∀ a b, V (add a b) = add (V a) (V b)) →
      (∀ a, V (U a) = a) → ∀ x y, word add neg U V x y = x) ∧
    (∀ a, X (X a) = a ∧ it Y 4 a = a ∧ it (X ∘ Y) 5 a = a ∧
      Z (Zi a) = a ∧ Zi (Z a) = a ∧ it (comm X X) 3 a = a) ∧
    ¬ (∀ a, it (comm Z Zi) 3 a = a) := by
  sorry

end OMA.S_mo_204298
