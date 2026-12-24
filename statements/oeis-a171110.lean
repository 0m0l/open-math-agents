import Mathlib

/-!
# OEIS A171110 at degrees 8, 9, and 10

Source: https://oeis.org/A171110

The genus-two Gromov–Witten invariants of the complex projective plane in degrees
8, 9, and 10 are respectively 346860150644700, 1301798459308709880, and
6383405726993645784000.

We use the enumerative characterization of the point invariants as counts of
irreducible degree-d plane curves of geometric genus two through 3d+1 general
points. See Belorousski and Pandharipande, *A descendent relation in genus 2*,
https://arxiv.org/abs/math/9803072, Sections 3.1 and 3.5.

We compute these counts using Caporaso and Harris, *Counting plane curves of any
genus*, https://arxiv.org/abs/alg-geom/9608025, Theorem 1.1. The two terms in that
recurrence either fix a free contact or remove the distinguished line. We index
the relative counts by the number r of general points off the line. If b is the
vector of free contacts, the cogenus is d(d+1)/2 + sum b - r. Both terms in the
recurrence decrease r by one. The degree-zero count at r = 0 is the empty curve.

The unrestricted relative count includes reducible curves. To recover the
irreducible count, subtract the contribution obtained by choosing the degree and
the point set of the irreducible component through the first general point.
Each component meets its own full number of point constraints. For a component
through j of the r points including the first, there are choose(r-1,j-1) choices.
-/

namespace OMA.S_oeis_a171110

/-- Entry i counts contacts of order i+1. In degree d there are d entries. -/
abbrev Contacts := List ℕ

/-- The sum of the contact orders, with repetitions. -/
def contactWeight (k : ℕ) : Contacts → ℕ
  | [] => 0
  | a :: as => k * a + contactWeight (k + 1) as

/-- The binomial coefficient, evaluated as a falling factorial divided by a factorial. -/
def choose (n k : ℕ) : ℕ := n.descFactorial k / k.factorial

/-- Choose a subvector of fixed contacts, together with its binomial multiplicity. -/
def fixedChoices : Contacts → List (Contacts × ℕ)
  | [] => [([], 1)]
  | a :: as =>
    let tails := fixedChoices as
    (List.range (a + 1)).flatMap fun j =>
      tails.map fun (xs, c) => (j :: xs, choose a j * c)

/-- Enumerate the contact vectors of the given total weight in the given slots. -/
def freeChoices : ℕ → ℕ → ℕ → List Contacts
  | 0, _, w => if w = 0 then [[]] else []
  | n + 1, k, w =>
    (List.range (w / k + 1)).flatMap fun j =>
      (freeChoices n (k + 1) (w - k * j)).map (j :: ·)

/-- The factor for adding new free contacts to the inherited free contacts. -/
def freeFactor (k : ℕ) : Contacts → Contacts → ℕ
  | b :: bs, g :: gs => k ^ g * choose (b + g) b * freeFactor (k + 1) bs gs
  | _, _ => 1

/-- Move one free contact in slot i to the fixed contacts. -/
def fixContact (a b : Contacts) (i : ℕ) : Contacts × Contacts :=
  (a.modify i (· + 1), b.modify i (· - 1))

/-- The degree and the fixed and free contacts of a relative count. -/
structure RelativeInput where
  degree : ℕ
  fixed : Contacts
  free : Contacts
  deriving DecidableEq

/-- The possible range of r follows from the bounds on the number of nodes. -/
def rangeOK (r : ℕ) (s : RelativeInput) : Bool :=
  decide (s.degree + s.free.sum ≤ r ∧ r ≤ s.degree * (s.degree + 1) / 2 + s.free.sum)

/-- Each summand gives its multiplicity and the data with one fewer point. -/
def relativeTerms (s : RelativeInput) : List (ℕ × RelativeInput) :=
  let ⟨d, a, b⟩ := s
  let fixedTerms := (List.range d).filterMap fun i =>
    if b[i]?.getD 0 = 0 then none
    else
      let (a', b') := fixContact a b i
      some (i + 1, ⟨d, a', b'⟩)
  let w := contactWeight 1 b
  let lineTerms :=
    if d ≤ w then []
    else
      let oldFree := b.take (d - 1)
      (fixedChoices (a.take (d - 1))).flatMap fun (a', c) =>
        let used := contactWeight 1 a' + w
        if d ≤ used then []
        else
          (freeChoices (d - 1) 1 (d - 1 - used)).map fun extra =>
            (c * freeFactor 1 oldFree extra,
              ⟨d - 1, a', List.zipWith (· + ·) oldFree extra⟩)
  fixedTerms ++ lineTerms

/-- Relative Severi degree indexed by point constraints and relative input. -/
def relative : ℕ → RelativeInput → ℕ
  | 0, s => if s.degree = 0 then 1 else 0
  | r + 1, s =>
    if rangeOK (r + 1) s then
      ((relativeTerms s).map fun (m, s') => m * relative r s').sum
    else 0

def absoluteInput (d : ℕ) : RelativeInput :=
  ⟨d, List.replicate d 0, if d = 0 then [] else d :: List.replicate (d - 1) 0⟩

/-- Count all curves through r general points, allowing reducible curves. -/
def total (d r : ℕ) : ℕ := relative r (absoluteInput d)

/-- A split specifies the degree and number of points of the component through
the first point. The two slots store each number minus one. -/
def properSplits (d r : ℕ) : List (Fin (d - 1) × Fin (r - 1)) :=
  (List.finRange (d - 1)).flatMap fun i =>
    (List.finRange (r - 1)).map fun j => (i, j)

/-- The irreducible degree-d count with the prescribed number of points. -/
def irreducible (d r : ℕ) : ℕ :=
  if r = 0 then 0
  else
    total d r - ((properSplits d r).map fun (i, j) =>
      let other := total (d - (i.val + 1)) (r - (j.val + 1))
      if other = 0 then 0
      else choose (r - 1) j.val * irreducible (i.val + 1) (j.val + 1) * other).sum
termination_by r
decreasing_by
  have hj := j.isLt
  omega

/-- The genus-two point invariant in degree d. -/
def a171110 (d : ℕ) : ℕ := irreducible d (3 * d + 1)

theorem main :
    a171110 8 = 346860150644700 ∧
    a171110 9 = 1301798459308709880 ∧
    a171110 10 = 6383405726993645784000 := by
  sorry

end OMA.S_oeis_a171110
