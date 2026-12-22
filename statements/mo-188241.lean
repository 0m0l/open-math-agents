import Mathlib

/-!
# Most finite groups are Galois groups over the rationals

Source https://mathoverflow.net/questions/188241.

The post asks whether, as x tends to infinity, a proportion exceeding one half of
all groups of order at most x, counted up to isomorphism, are Galois groups of
number fields over the rationals. We read this as: for all sufficiently large x,
more than half of these isomorphism classes are realized.

A finite group of order n is represented by a group law on `Fin n`, and two laws
are identified when they are isomorphic, so each isomorphism class of groups of
order n is counted exactly once. Orders run from 1 to x.

A class is realized when some group law in it is isomorphic to the Galois group
of a finite Galois intermediate field of an algebraic closure of the rationals.
Every number field that is Galois over the rationals embeds into this algebraic
closure, so this is the same as being the Galois group of a finite Galois
extension of the rationals.

The comparison is between finite cardinals: the number of classes is less than
twice the number of realized classes.
-/

namespace OMA.S_mo_188241

def Isomorphic {n : ℕ} (a b : Group (Fin n)) : Prop :=
  Nonempty (@MulEquiv (Fin n) (Fin n) a.toMul b.toMul)

abbrev GroupClass (n : ℕ) := Quot (Isomorphic (n := n))

def IsRealized {n : ℕ} (c : GroupClass n) : Prop :=
  ∃ (law : Group (Fin n)) (K : IntermediateField ℚ (AlgebraicClosure ℚ)),
    Quot.mk Isomorphic law = c ∧
      letI := law
      FiniteDimensional ℚ K ∧ IsGalois ℚ K ∧ Nonempty ((K ≃ₐ[ℚ] K) ≃* Fin n)

abbrev ClassesUpTo (x : ℕ) := Σ n : Fin x, GroupClass (n.val + 1)

theorem main :
    ∀ᶠ x in Filter.atTop,
      Cardinal.mk (ClassesUpTo x) <
        2 * Cardinal.mk {c : ClassesUpTo x // IsRealized c.2} := by
  sorry

end OMA.S_mo_188241
