import Mathlib

/-!
# Ring structure on cohomology of groups

MathOverflow question by mayer_vietoris.
https://mathoverflow.net/questions/243061

If a finite group acts on a ring by ring maps, the ordinary cup product gives its group
cohomology a graded ring structure. This states the resolution of the asker's follow-up
about a coefficient ring on which the group acts nontrivially. Denis Nardin's comment
specifies that the action is by ring maps and may be trivial or nontrivial.
https://mathoverflow.net/questions/243061#comment599287_243061

The finite group and the usual cohomology are as in the opening sentences. We use
Mathlib's inhomogeneous cochains for the underlying additive G-module over the
integers, lifted to the universe of the group and coefficients. The grading runs over
all natural degrees, including the degree zero discussed in Denis Nardin's comment.
We take the rings and ring maps in that comment to be unital.
The multiplication is the usual cup product referred to in the question, using
the ordered product of the first block of group elements to act on the second
cochain's value. The unit is represented by the constant degree-zero cochain 1.

Not stated here: The exterior product with two arbitrary coefficient modules is
an intermediate construction in the comments. Graded commutativity for trivial
integer and field coefficients is background from the question.

Controls: For the cyclic group of order two acting on three copies of the field of two
elements by swapping the last two factors, exhaustive enumeration gave 4, 2, and 2
classes in degrees 0, 1, and 2. In total degree at most 2 the cochain products were
cocycles and agreed modulo boundaries for equivalent inputs. Degree-zero multiplication
agreed with multiplication in the fixed ring. The constant cochain 1 acted as a unit
and the nonzero degree-one class had nonzero square.
-/

namespace OMA.S_mo_243061

universe u

variable {G A : Type u} [Group G] [Ring A] [MulSemiringAction G A]

abbrev coefficientRep (G A : Type u) [Group G] [Ring A] [MulSemiringAction G A] :
    Rep (ULift.{u} ℤ) G :=
  Rep.of (X := A) {
    toFun g := {
      toFun a := g • a
      map_add' := smul_add g
      map_smul' := fun r a => by
        change g • (r.down • a) = r.down • (g • a)
        exact smul_comm g r.down a
    }
    map_one' := by
      ext a
      exact one_smul G a
    map_mul' := by
      intro g h
      ext a
      exact mul_smul g h a
  }

def cupCochain {p q : ℕ} (f : (Fin p → G) → A) (h : (Fin q → G) → A) :
    (Fin (p + q) → G) → A :=
  fun g =>
    let front := fun i : Fin p => g (Fin.castAdd q i)
    let back := fun j : Fin q => g (Fin.natAdd p j)
    f front * ((List.ofFn front).prod • h back)

theorem main : ∀ (G A : Type u) [Group G] [Finite G] [Ring A] [MulSemiringAction G A],
    let V := coefficientRep G A
    let H : ℕ → Type u := fun n => groupCohomology V n
    ∃ S : DirectSum.GRing H,
      letI : DirectSum.GRing H := S
      (∃ z : groupCohomology.cocycles V 0,
        (∀ g, groupCohomology.iCocycles V 0 z g = (1 : A)) ∧
        groupCohomology.π V 0 z = GradedMonoid.GOne.one (A := H)) ∧
      (∀ (p q : ℕ) (x : groupCohomology.cocycles V p)
          (y : groupCohomology.cocycles V q),
        ∃ z : groupCohomology.cocycles V (p + q),
          (∀ g, groupCohomology.iCocycles V (p + q) z g =
            cupCochain (G := G) (A := A) (groupCohomology.iCocycles V p x)
              (groupCohomology.iCocycles V q y) g) ∧
          groupCohomology.π V (p + q) z =
            GradedMonoid.GMul.mul (A := H)
              (groupCohomology.π V p x) (groupCohomology.π V q y)) := by
  sorry

end OMA.S_mo_243061
