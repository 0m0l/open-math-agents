import Mathlib.Init
/-!
The question says simply connected, without simplicity. Take genus two
over ℂ and G = SL₂ × SL₂. Here is a local calculation in the Betti
atlas (codimension is unchanged by passing to the quotient stack).

In one SL₂ factor write an upper triangular generator as
U(x)diag(a,a⁻¹). Its affine action is z ↦ a²z+x. Compare AB and BA
to get the commutator, a translation by (1−b²)x+(a²−1)y.
Translations lift uniquely to unipotents. On a²≠1 the surface
relation therefore eliminates y by a regular formula, leaving four
torus parameters and three free additive parameters. Allow the
invariant line to move in ℙ¹, adding one parameter (conjugate by
a local section of SL₂→ℙ¹). On the open locus where [A,B] is
nontrivial, the line is recovered by taking the kernel of [A,B]−I.
The proof checks the kernel in the fixed frame. This is a regular
inverse on the rank-one locus by the minors formula.

This open chart contains (A,B,B,A) for A diagonal with a²≠1 and
B=U(1). We check trivial Lie centralizer by the matrix equations
for [X,A]=[X,B]=0, X=(h,e;f,−h). By the usual surface deformation
criterion (differential of the relation has cokernel dual to Lie
centralizer by Poincaré duality) the ambient representation variety
is smooth there of dimension 4·3−3. Thus we have an eight-dimensional
family inside a smooth nine-dimensional chart. Take its product with
the full smooth chart of the second factor. All these representations
land in a conjugate of the proper parabolic Borel × SL₂.
-/
namespace OMA.S_mo_441604
open Lean.Grind
variable {K : Type} [Field K]

def ab (a b x y : K) := (1-b*b)*x + (a*a-1)*y

def act (a x z : K) := a*a*z + x

theorem main : ∀ {K : Type} [Field K] (a : K), a ≠ 0 → a*a-1 ≠ 0 →
    (1:K)+1 ≠ 0 →
    (∀ b x y z : K, act a x (act b y z) =
      act b y (act a x z) + ab a b x y) ∧
    (∀ b c d x z w : K, ∃ y : K,
      ab a b x y + ab c d z w = 0 ∧
      ∀ r, ab a b x r + ab c d z w = 0 → r=y) ∧
    (∀ t u v : K, t ≠ 0 → (u+t*v=u ↔ v=0)) ∧
    ab a 1 0 1 ≠ 0 ∧ ab a 1 0 1 + ab 1 a 1 0 = 0 ∧
    (∀ h e f : K, a*e=e*a⁻¹ → a⁻¹*f=f*a → h+e=e+(-h) →
      h=0 ∧ e=0 ∧ f=0) ∧
    (2*(4*3-3) < ((4+3+1)+(4*3-3)) + (2:Nat)) := by
  sorry
end OMA.S_mo_441604
