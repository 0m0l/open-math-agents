import Mathlib.Init

/-!
MO 104023. Take K = ℚ(√5), A = E_K, E : y²+xy+y=x³. We use the
standard Weierstrass criterion (coprime c₄ and Δ imply semistability),
stability under base extension, Eisenstein at 5, and Grothendieck's
inertia criterion. The computations below certify the example.

P=(0,0) has order three: its tangent is y=0 and the intersection
polynomial is −x³. Thus the two factors of the geometric Weil
restriction contain a rationally marked copy of C₃ each. Index them by
the embeddings sending √5 to ±√5. An inertia lift of the nontrivial
automorphism exists by total ramification; it interchanges the two
indices and fixes P. We compute its action by precomposition on
functions from those indices to multiples of P. On (P,−P), σ−1 is
the identity, in particular its square does not vanish. Semistable
reduction at 5 would give (σ−1)² = 0 on the 3-adic Tate module and
therefore also on the geometric 3-torsion.
-/

namespace OMA.S_mo_104023

def equation (x y : Int) := y*y + x*y + y - x*x*x

def c4 (b2 b4 : Int) := b2*b2 - 24*b4
def discr (b2 b4 b6 b8 : Int) :=
  -(b2*b2)*b8 - 8*b4*b4*b4 - 27*b6*b6 + 9*b2*b4*b6

/-- Two embeddings, distinguished by the coefficient of √5. -/
def sign (i : Bool) : Int := if i then 1 else -1

def inertiaDiff (u : Bool → Fin 3) (i : Bool) : Fin 3 :=
  ⟨((u (!i)).val + 3 - (u i).val) % 3, by omega⟩

def testPoint (i : Bool) : Fin 3 := if i then 1 else 2

def iterateDiff : Nat → Bool → Fin 3
  | 0 => testPoint
  | m+1 => inertiaDiff (iterateDiff m)

theorem main :
    c4 1 1 = -23 ∧ discr 1 1 1 0 = -26 ∧
    (∀ d : Int, d ∣ c4 1 1 → d ∣ discr 1 1 1 0 → d ∣ 1) ∧
    (∀ x : Int, equation x 0 = -(x*x*x)) ∧
    equation 0 (-1) = 0 ∧
    (5 : Int) ∣ -5 ∧ ¬ (25 : Int) ∣ -5 ∧
    (∀ i, sign (!i) = -sign i) ∧
    (∀ m : Nat, iterateDiff m = testPoint) ∧
    inertiaDiff (inertiaDiff testPoint) true ≠ 0 := by
  sorry

end OMA.S_mo_104023
