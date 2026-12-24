import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
MO 466118, third question: how does the normalized resolving map detect finite type?
Work on generators of the free spaces, so a functional is a function on the basis.
Number the double points, retaining the order on the remaining points after a
resolution. The only relation used is that resolving two different points in their
disjoint balls commutes. This gives a theorem for any such family, including the
resolution faces in the question. An invariant of ordinary knots pulls back to this
numbered description; averaging over all points is unchanged by renumbering.
The conclusion includes a local criterion: vanishing of the averaged difference
at the next level actually forces every individual crossing difference to vanish
on the image of the iterated map.
-/

namespace OMA.S_mo_466118

structure CubicalSet where
  Cell : Nat → Type
  face : (n : Nat) → Fin (n + 1) → Bool → Cell (n + 1) → Cell n
  face_comm :
    ∀ (n i j : Nat) (hi : i < n + 1) (hj : j < n + 2),
      i < j → ∀ (ε δ : Bool) (c : Cell (n + 2)),
        face n ⟨i, hi⟩ ε (face (n + 1) ⟨j, hj⟩ δ c) =
        face n ⟨j - 1, by omega⟩ δ (face (n + 1) ⟨i, by omega⟩ ε c)

variable {K : Type} [Field K]

/-- Skein extension, using the first remaining point at each step. -/
def vassExt (C : CubicalSet) (v : C.Cell 0 → K) : (n : Nat) → C.Cell n → K
  | 0, c => v c
  | n + 1, c =>
      vassExt C v n (C.face n ⟨0, Nat.zero_lt_succ n⟩ true c) -
      vassExt C v n (C.face n ⟨0, Nat.zero_lt_succ n⟩ false c)

def IsFiniteType (C : CubicalSet) (n : Nat) (v : C.Cell 0 → K) : Prop :=
  ∀ c, vassExt C v (n+1) c = 0

def resolvingDual (C : CubicalSet) {n : Nat} (φ : C.Cell n → K) (c : C.Cell (n+1)) : K :=
  (∑ i : Fin (n+1), (φ (C.face n i true c) - φ (C.face n i false c))) / ((n+1 : Nat) : K)

def iterateDual (C : CubicalSet) (v : C.Cell 0 → K) : (n : Nat) → C.Cell n → K
  | 0 => v
  | n+1 => resolvingDual C (iterateDual C v n)

theorem main : ∀ {K : Type} [Field K] [CharZero K] (C : CubicalSet) (v : C.Cell 0 → K) (n : Nat),
    iterateDual C v n = vassExt C v n ∧
    (IsFiniteType C n v ↔ ∀ c, iterateDual C v (n+1) c = 0) ∧
    (IsFiniteType C n v ↔ ∀ (c : C.Cell (n+1)) (i : Fin (n+1)),
        iterateDual C v n (C.face n i true c) = iterateDual C v n (C.face n i false c)) := by
  sorry

end OMA.S_mo_466118
