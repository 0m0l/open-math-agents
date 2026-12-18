import Mathlib.Analysis.Normed.Algebra.Basic
import Mathlib.Topology.Connected.PathConnected

/-!
# An algebraic elementary relation for Karoubi's K^{p,q}

Source: https://mathoverflow.net/questions/479486
Credit: @samuelkahessay

See Karoubi, K-Theory: An Introduction, II.2.13 and III.4.11, III.4.15
(https://web.ma.utexas.edu/users/abhishek/files/k-theory/karoubi.pdf).
In the forgetful-functor presentation, a triple (E,E,u) is elementary
when u is joined to 1 through automorphisms of the forgotten object.
In the gradation presentation one kills (E,a,b) when a and b are
homotopic through involutions anticommuting with the Clifford generators.

We give an algebraic replacement for BOTH of these rules. Apply the first
criterion in the endomorphism algebra of the forgotten object (morphisms
respect its remaining Clifford action). Apply the second in End(E) in the
original category with G the images of the p+q Clifford generators.
There is no restriction on G, and complex categories use real scalars by
restriction. Isomorphisms, direct sums and stabilization stay unchanged,
so substituting the criteria gives the same relations and the same group.

The replacement uses finite chains and only split exact sequences
0 → E → E → 0 with the middle arrow a real linear pencil. It makes sense
without a topology on a real-linear category. This answers how to remove
topology from the presentation, without claiming every real-linear category
admits Banach norms or that ordinary split additivity alone suffices.
-/

namespace OMA.S_mo_479486

variable {A : Type*} [Ring A] [Algebra ℝ A]

def Gradations (G : Set A) : Set A :=
  {a | a * a = 1 ∧ ∀ g ∈ G, a * g = -(g * a)}

/-- Invertibility is precisely split exactness of the indicated two-term
complex. The interval restriction is algebraic over the real numbers. -/
def SplitPencil (a b : A) : Prop :=
  ∀ t : ℝ, 0 ≤ t → t ≤ 1 → IsUnit ((1 - t) • a + t • b)

def ByExactSequences (S : Set A) (a b : S) : Prop :=
  Relation.EqvGen (fun x y : S => SplitPencil (x : A) (y : A)) a b

theorem main : ∀ (A : Type*) [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A],
    (∀ a b : {x : A // IsUnit x}, Joined a b ↔ ByExactSequences {x | IsUnit x} a b) ∧
    (∀ (G : Set A) (a b : Gradations G), Joined a b ↔ ByExactSequences (Gradations G) a b) := by
  sorry

end OMA.S_mo_479486
