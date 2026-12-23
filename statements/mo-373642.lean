import Mathlib.Init

/-!
Both answers are negative for arbitrary homogeneous algebra generators.
Use the usual Hopf presentation of H*(SO(15);F₂): the odd generators
1,3,5,7,9,11,13 (labels are degrees) are primitive; their truncation
exponents are respectively 16,8,4,4,2,2,2 since x_i²=x_{2i} below
15 and zero otherwise. This standard computation of SO cohomology is
the background input. The coproduct is induced by group multiplication.

Use y₇=x₇+x₁⁷ and y₁₃=x₁₃+x₁x₃x₉, leaving all others unchanged.
This is triangular, self-inverse and preserves the truncations:
(x₁⁷)⁴=0 and (x₁x₃x₉)²=0. Thus a change of homogeneous generators
even in the truncated polynomial presentation is allowed. It is not
claimed that the particular standard primitive generators mix.

A word is a sorted product. Lists of words are sums over F₂; the
coefficient of a word is its multiplicity mod 2. Splitting each
primitive letter left or right implements the coproduct algebra map.
Subwords retain their order. Mixed terms of these two coproducts use
only unchanged generators; the singleton summands contribute solely
to the two ends. Hence the reported mixed coefficients are also
coefficients in the new basis and in the reduced coproduct.
-/
namespace OMA.S_mo_373642

def a : List Nat := [1,1,1,1,1,1,1]
def b : List Nat := [1,3,9]
def y7 : List (List Nat) := [[7],a]
def y13 : List (List Nat) := [[13],b]

def coeff (u : List Nat) (p : List (List Nat)) :=
  (p.filter (fun m => decide (m = u))).length % 2

def admissible (u : List Nat) : Bool :=
  [(1,16),(3,8),(5,4),(7,4),(9,2),(11,2),(13,2)].all
    (fun ij => decide (u.count ij.1 < ij.2))

def splitWord : List Nat → List (List Nat × List Nat)
  | [] => [([],[])]
  | i :: w => (splitWord w).flatMap fun z =>
      [(i :: z.1,z.2),(z.1,i :: z.2)]

def mixed (p : List (List Nat)) (left right : List Nat) :=
  ((p.flatMap splitWord).filter (fun z => decide (z = (left,right)))).length % 2

theorem main :
    (∀ u : List Nat, coeff u (y7 ++ [a]) = coeff u [[7]] ∧
      coeff u (y13 ++ [b]) = coeff u [[13]]) ∧
    a.sum = 7 ∧ b.sum = 13 ∧
    admissible a = true ∧ admissible b = true ∧
    admissible (a ++ a ++ a ++ a) = false ∧ admissible (b ++ b) = false ∧
    mixed y7 [1,1,1] [1,1,1,1] = 1 ∧
    mixed y13 [1,3] [9] = 1 := by
  sorry

end OMA.S_mo_373642
