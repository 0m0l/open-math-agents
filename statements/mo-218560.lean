import Mathlib.Data.Nat.Basic
import Mathlib.Tactic.NormNum

/-!
# MathOverflow 218560
Source: https://mathoverflow.net/questions/218560
Credit: @agi2029

Scope. The question proposes a strong map from a cyclic (alternating) oriented matroid of
rank 5, realized on the trigonometric moment curve, to the oriented matroid of planar points on
a hypotrochoid, and asks whether the obstruction to realizable extensions extends to arbitrary
extensions. The picture in the post gives no coordinates, so this statement does NOT treat the
hypotrochoid. It treats a concrete nine point version of the same shape. Labels are 0 to 8.
The source is the alternating oriented matroid of rank 5 on them (its topes are the sign vectors
with at most 4 sign changes; it is realized by points on the moment curve). The target is the
oriented matroid of rank 3 of the planar points (swapIx i, 32^i), where swapIx swaps 0 1, 2 3,
4 5, 6 7 and fixes 8. This lifts the adjacent swaps of the rank 4 to rank 2 counterexample of
Wu (arXiv:1803.06825, sections 2.1 and 3) to rank 5 and rank 3; no originality is claimed.

The theorem has three parts, all finite computations on sign data.
(1) verifiedSigns: no three of the points are collinear, and tripleSign is the orientation
sign of every sorted triple (exact integer arithmetic), so the target is uniform.
(2) allFit: for each line through two of the points, all four ways of moving the line off those
two points give a sign vector with at most 4 sign changes. So every tope of the target is a tope
of the source and, by Proposition 1 of Wu (target uniform), the identity is a strong map from
source to target.
(3) No s satisfies Intermediate. A factorization into an extension followed by a contraction
would give a rank 4 oriented matroid on the same labels between source and target. Its
chirotope signs s on increasing 4-subsets (zeros filled by +) would satisfy two clauses.
First clause: the cocircuit through any three labels is a covector of the source, so the
insertion signs of three further labels cannot alternate. Second clause: the circuit on any
five labels is orthogonal to the target cocircuit through a chosen pair, so the three
corresponding sign products cannot alternate.

Not in Lean, argued on paper: oriented matroid theory itself (Mathlib has none), that the
topes of the target are exactly the completions checked in (2), that tope inclusion gives the
strong map, that any factorization yields such a rank 4 intermediate, and the derivation of the
two clauses. The clauses were also tested on random integer linear
factorizations of the same source (no violation in 1,100 examples). So the content is: this
nine point strong map between realizable oriented matroids, of corank 2, is not factorizable.
It is not claimed that the hypotrochoid of the post itself works.
-/

namespace OMA.S_mo_218560

/- Labels 0 through 8. The planar points have coordinates
   (swapIx i, 32^i). The sign below is for a sorted triple. -/
def swapIx (i : ℕ) := if i = 8 then 8 else i ^^^ 1

def tripleSign (a b c : ℕ) : Bool :=
  if c < a then decide (swapIx c < swapIx a)
  else if c < b then decide (swapIx a < swapIx c)
  else decide (swapIx a < swapIx b)

def changes : List Bool → ℕ
  | [] | [_] => 0
  | a::b::t => (if a = b then 0 else 1) + changes (b::t)

def fits (a b : ℕ) (u v : Bool) : Bool :=
  decide (changes ((List.range 9).map fun i =>
    if i = a then u else if i = b then v else
      if a < i ∧ i < b then !(tripleSign a b i) else tripleSign a b i) ≤ 4)

def allFit : Bool := (List.range 9).all fun a => (List.range 9).all fun b =>
  if a < b then fits a b false false && fits a b false true &&
    fits a b true false && fits a b true true else true

abbrev Signs4 := ℕ → ℕ → ℕ → ℕ → Bool

def ins4 (s : Signs4) (a b c i : ℕ) :=
  if i < a then s i a b c else if i < b then s a i b c
  else if i < c then s a b i c else s a b c i

def insPair (s : Signs4) (a b i j : ℕ) :=
  if i < a then ins4 s i a b j else if i < b then ins4 s a i b j else ins4 s a b i j

def noABA (x y z : Bool) : Prop := x ≠ z ∨ x = y

abbrev separate (a b c i j k : ℕ) : Prop :=
  a < b ∧ b < c ∧ c < 9 ∧ i < j ∧ j < k ∧ k < 9 ∧
  a ≠ i ∧ a ≠ j ∧ a ≠ k ∧ b ≠ i ∧ b ≠ j ∧ b ≠ k ∧ c ≠ i ∧ c ≠ j ∧ c ≠ k

def flipWhen (x y : Bool) := if y then !x else x

def Intermediate (s : Signs4) : Prop :=
  (∀ a b c i j k, separate a b c i j k →
    noABA (ins4 s a b c i) (ins4 s a b c j) (ins4 s a b c k)) ∧
  (∀ a b i j k, a < b ∧ b < 9 ∧ i < j ∧ j < k ∧ k < 9 ∧
    a ≠ i ∧ a ≠ j ∧ a ≠ k ∧ b ≠ i ∧ b ≠ j ∧ b ≠ k →
    noABA (flipWhen (insPair s a b j k) (tripleSign a b i))
      (flipWhen (insPair s a b i k) (tripleSign a b j))
      (flipWhen (insPair s a b i j) (tripleSign a b k)))

def verifiedSigns : Bool :=
  (List.range 9).all fun i => (List.range 9).all fun j => (List.range 9).all fun k =>
    if i < j ∧ j < k then
      let x := fun t => (swapIx t : ℤ)
      let y := fun t : ℕ => (32:ℤ)^t
      let d := (x j - x i)*(y k - y i) - (x k - x i)*(y j - y i)
      decide (d ≠ 0) && (decide (0 < d) == tripleSign i j k)
    else true

theorem main : verifiedSigns = true ∧ allFit = true ∧ ¬ ∃ s, Intermediate s := by
  sorry

end OMA.S_mo_218560
