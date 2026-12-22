import Mathlib.Algebra.Group.Defs

/-!
# When is the alternate pullback a bivariant operation?

Source: https://mathoverflow.net/questions/217558

For X → Y → Z fix the common test diagrams over Z. Index i consists of
a test T → Z and a cycle degree; the systems A, B, C are the Chow groups
of T, Y ×_Z T and X ×_Z T with the appropriate degree shifts absorbed
in B and C. The tests include every proper pushforward, flat pullback,
and refined Gysin map, in the direction of its action on cycles.
The argument works for arbitrary systems of these diagrams.

The proposed operation is postcomposition on each test group by the
chosen maps from B to C, i.e. a left bivariant product. The theorem
gives the exact necessary and sufficient compatibility conditions for
this prescription to work universally. Necessity is detected by taking
Z = Y and the identity class, so it cannot be avoided by checking only
the incoming class. Flat pullbacks or refined Gysin orientations may
be used when available, with their degree shifts. The construction
requires this choice of compatible operations, unlike base change in
the target. No Chow pullback along an arbitrary map is postulated.
-/

namespace OMA.S_mo_217558

inductive Kind where
  | properPush
  | flatPull
  | refinedGysin

structure Tests where
  I : Type
  arrow : Kind → I → I → Type

structure Cycles (T : Tests) where
  group : T.I → Type
  ab : ∀ i, AddCommGroup (group i)
  op : ∀ {k i j}, T.arrow k i j → group i → group j

def addCycle {T : Tests} (A : Cycles T) (i : T.I) (x y : A.group i) : A.group i :=
  let _ : AddCommGroup (A.group i) := A.ab i
  x + y

abbrev Family {T : Tests} (A B : Cycles T) :=
  ∀ i, A.group i → B.group i

def compatible {T : Tests} {A B : Cycles T} (c : Family A B) : Prop :=
  (∀ (i : T.I) (x y : A.group i),
    c i (addCycle A i x y) = addCycle B i (c i x) (c i y)) ∧
  (∀ (k : Kind) (i j : T.I) (e : T.arrow k i j) (x : A.group i),
    c j (A.op e x) = B.op e (c i x))

def alternate {T : Tests} {A B C : Cycles T} (u : Family B C) (c : Family A B) :
    Family A C := fun i x => u i (c i x)

theorem main :
    ∀ (T : Tests) (B C : Cycles T) (u : Family B C),
      (compatible u ↔
        ∀ (A : Cycles T) (c : Family A B), compatible c → compatible (alternate u c)) ∧
      (∀ (A D : Cycles T) (v : Family C D) (c : Family A B),
        alternate v (alternate u c) = alternate (alternate v u) c) ∧
      (∀ (A : Cycles T) (c : Family A B) (i : T.I) (x : A.group i),
        alternate u c i x = u i (c i x)) := by
  sorry

end OMA.S_mo_217558
