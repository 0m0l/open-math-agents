import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Algebra.Group.Units.Basic
import Mathlib.Logic.Equiv.Basic

/-!
Source: https://mathoverflow.net/questions/283322
Credit: @Kay0k1

Questions 1 and 3, in the geometric cycle presentation of K-homology.
Use K-theory coefficients: R is K^0 of the target, indices are mapped
spin-c manifolds (including bordisms), K i is K^0 of the source and
pull i is pullback from the target. The admissible boundary pairs and
even vector bundle modifications are geometric data; their restriction
and sphere projection maps commute with pullback. The modification
coefficient is multiplied by its Bott class.

On formal sums impose coefficient additivity, bordism and modification,
and allow relations inside sums. We verify descent through this generated
relation, and exhibit the inverse permutation for every unit, hence for
every line bundle with inverse its dual. This is the cycle argument,
not the comparison with analytic K-homology, the construction of K^0
or an identification of the individual Dirac classes.
-/

namespace OMA.S_mo_283322

structure Data (R : Type) [CommRing R] where
  I : Type
  K : I → Type
  ring : ∀ i, CommRing (K i)
  pull : ∀ i, letI := ring i; R →+* K i
  cycle : I → Prop

variable {R : Type} [CommRing R] (D : Data R)

instance (i : D.I) : CommRing (D.K i) := D.ring i

structure Over (i j : D.I) where
  res : D.K i →+* D.K j
  natural : ∀ a, res (D.pull i a) = D.pull j a

structure Geometry where
  bord : ∀ w i j, Over D w i → Over D w j → Prop
  sphere : ∀ i j, Over D i j → D.K j → Prop

inductive SumCycle
  | gen (i : D.I) (h : D.cycle i) (x : D.K i)
  | plus (s t : SumCycle)

open SumCycle

inductive Move (G : Geometry D) : SumCycle D → SumCycle D → Prop
  | add (i) (h : D.cycle i) (x y : D.K i) :
      Move G (gen i h (x+y)) (plus (gen i h x) (gen i h y))
  | boundary (w i j) (hi : D.cycle i) (hj : D.cycle j)
      (l : Over D w i) (r : Over D w j) (b : G.bord w i j l r) (x : D.K w) :
      Move G (gen i hi (l.res x)) (gen j hj (r.res x))
  | modify (i j) (hi : D.cycle i) (hj : D.cycle j)
      (p : Over D i j) (beta : D.K j) (s : G.sphere i j p beta) (x : D.K i) :
      Move G (gen i hi x) (gen j hj (p.res x * beta))
  | swap (x y) : Move G (plus x y) (plus y x)
  | assoc (x y z) : Move G (plus (plus x y) z) (plus x (plus y z))
  | left {x y} (z) : Move G x y → Move G (plus x z) (plus y z)
  | right {x y} (z) : Move G x y → Move G (plus z x) (plus z y)

def twist (a : R) : SumCycle D → SumCycle D
  | gen i h x => gen i h (D.pull i a * x)
  | plus s t => plus (twist a s) (twist a t)

theorem main :
    ∀ (A : Type) [CommRing A] (C : Data A) (G : Geometry C),
      (∀ a : A, ∀ x y, Quot.mk (Move C G) x = Quot.mk (Move C G) y →
        Quot.mk (Move C G) (twist C a x) = Quot.mk (Move C G) (twist C a y)) ∧
      ∀ u : Aˣ, ∃ e : Equiv.Perm (Quot (Move C G)),
        (∀ x, e (Quot.mk _ x) = Quot.mk _ (twist C (u : A) x)) ∧
        (∀ x, e.symm (Quot.mk _ x) = Quot.mk _ (twist C (↑u⁻¹ : A) x)) := by
  sorry

end OMA.S_mo_283322
