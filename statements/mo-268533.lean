import Mathlib.Init

/-!
MO 268533. The proposed crossing-by-crossing lift on a fixed branched
cover of the disk need not exist, even for a braid closing to a knot.

Use three sheets with consecutive meridian transpositions (01),(12),(01).
A positive exchange makes the Hurwitz move (a,b) ↦ (aba⁻¹,a).
The word σ₁³ σ₂³ fixes the tuple exactly, so it lifts fixing the fiber
over the boundary basepoint (ordinary monodromy classification off the
branch points, then fill the punctures). Its strand permutation is a
3-cycle. But σ₁ by itself does not lift: a lift induces a bijection of
the sheets intertwining all three meridians by path lifting, and even an
injective intertwiner is impossible. One must track the changing cover
between exchanges. This is an obstruction to the proposed method, not
an identification of a knot type in a general ambient manifold.
-/

namespace OMA.S_mo_268533

inductive Sheet where
  | a | b | c

open Sheet

def p : Sheet → Sheet
  | a => b | b => a | c => c

def q : Sheet → Sheet
  | a => a | b => c | c => b

abbrev PermTuple := (Sheet → Sheet) × (Sheet → Sheet) × (Sheet → Sheet)

def left (v : PermTuple) : PermTuple :=
  (fun i => v.1 (v.2.1 (v.1 i)), v.1, v.2.2)

def right (v : PermTuple) : PermTuple :=
  (v.1, fun i => v.2.1 (v.2.2 (v.2.1 i)), v.2.1)

def colors : PermTuple := (p,q,p)

def intertwines (f : Sheet → Sheet) (v : PermTuple) : Prop :=
  (∀ i, f (p i) = v.1 (f i)) ∧
  (∀ i, f (q i) = v.2.1 (f i)) ∧
  (∀ i, f (p i) = v.2.2 (f i))

def braid (i : Sheet) := q (q (q (p (p (p i)))))

theorem main :
    (∀ i, p (p i) = i ∧ q (q i) = i) ∧
    (braid a = c ∧ braid c = b ∧ braid b = a) ∧
    right (right (right (left (left (left colors))))) = colors ∧
    ¬ ∃ f : Sheet → Sheet, (∀ i j, f i = f j → i = j) ∧ intertwines f (left colors) := by
  sorry

end OMA.S_mo_268533
