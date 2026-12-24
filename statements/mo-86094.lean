import Mathlib.Algebra.Group.Hom.Basic

/-!
Source: https://mathoverflow.net/questions/86094
Credit: @Kay0k1

Relative weak Lefschetz comparison in a fixed degree i. For either pair
(P,Y) or (X,preimage Y), compress its long exact cohomology sequence to
0 → L → H → R → 0, with L the cokernel of restriction in degree i-1,
H relative cohomology in degree i, and R the kernel in degree i.
The vertical arrows l, f, r are pullbacks. Coefficients may be arbitrary
abelian groups, in particular mod ell with ell prime to the characteristic.

An exact test for f to be an isomorphism is injectivity on L, surjectivity
on R, and bijectivity of the snake obstruction from ker r to coker l.
The latter is expressed on representatives: every lower left element has
a unique upper right value obtained by lifting its image through f.
This permits cancellation of two nonzero defects at the endpoint. The
criterion applies degree by degree, not a geometric vanishing assertion
for all local complete intersections.
-/
namespace OMA.S_mo_86094

def Row {L H R : Type} [AddCommGroup L] [AddCommGroup H] [AddCommGroup R]
    (a : L →+ H) (b : H →+ R) : Prop :=
  Function.Injective a ∧ Function.Surjective b ∧ ∀ x, b x = 0 ↔ ∃ y, a y = x

theorem main :
    ∀ (L H R M K T : Type) [AddCommGroup L] [AddCommGroup H] [AddCommGroup R]
      [AddCommGroup M] [AddCommGroup K] [AddCommGroup T]
      (a : L →+ H) (b : H →+ R) (c : M →+ K) (d : K →+ T)
      (l : L →+ M) (f : H →+ K) (r : R →+ T),
      Row a b → Row c d → (∀ x, f (a x) = c (l x)) → (∀ y, d (f y) = r (b y)) →
      (Function.Bijective f ↔ Function.Injective l ∧ Function.Surjective r ∧
        ∀ m, ∃! z, ∃ y, b y = z ∧ f y = c m) := by
  sorry

end OMA.S_mo_86094
