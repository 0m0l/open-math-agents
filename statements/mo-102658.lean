import Mathlib.Init

/-!
An explicit (large) bound for the component-count question, over an
algebraically closed field. Count geometric components. For P(t)=dt+1-g
choose the Gotzmann number r = d + (d-1)(d-2)/2 - g: the expansion has
d linear summands t+1-i, 0≤i<d, and the remaining summands are ones.
Put N=dim S_r, q=N-P(r), R=dim S_{r+1}. The empty case needs no bound.

Use the classical Gotzmann construction: in the Grassmannian of q-planes
in S_r require rank(S₁ I_r) ≤ R-P(r+1). In each identity-minor chart
the multiplication matrix is affine-linear in q(N-q) variables, so
one can use equations of degree ≤ D=R+1. There are at most 2^N charts.
The number of global components is at most the sum over charts.

Here is the degree argument giving an explicit bound independent of
the number of equations. A cut forest records intersections on one
affine chart. A component already satisfying all equations is a leaf.
Otherwise intersect with one equation not vanishing identically: the
dimension drops by one and affine Bézout bounds the sum of degrees
by D times the parent's degree (the empty intersection is allowed).
Siblings are joined by the forest rule. This records only the local
Bézout inequalities. Repeated or redundant components overcount, which
is harmless. We bound the entire forest starting at affine space.
-/
namespace OMA.S_mo_102658

inductive Forest (D : Nat) : Nat → Nat → Nat → Prop where
  | empty (m : Nat) : Forest D m 0 0
  | leaf (m δ : Nat) : 0 < δ → Forest D m δ 1
  | split {m a b h k} : Forest D m a h → Forest D m b k →
      Forest D m (a+b) (h+k)
  | cut {m a b k} : b ≤ a*D → Forest D m b k → Forest D (m+1) a k

def total (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => total f n + f n

theorem main : ∀ N q R n c : Nat, ∀ f : Nat → Nat,
    n ≤ 2^N → c ≤ total f n →
    (∀ i, i < n → Forest (R+1) (q*(N-q)) 1 (f i)) →
    c ≤ 2^N * (R+1)^(q*(N-q)) := by
  sorry
end OMA.S_mo_102658
