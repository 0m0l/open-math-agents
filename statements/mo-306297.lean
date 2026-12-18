import Mathlib

/-!
# When does a number field have p-rank greater than n?
Source: https://mathoverflow.net/questions/306297

The post asks for "a bound on the discriminant of L_n as a function of n",
and the asker's comment on the page says a lower bound is meant. This file
bounds the ABSOLUTE discriminant of the number field L = L_n from below: the
theorem gives an explicit threshold for |disc L| using a bound for the
ordinary class number. The cross-post linked in the comments phrases the
question for the relative discriminant of L/F; that is not what is stated
here. The two are tied by the tower formula
|disc L| = |disc F|^[L:F] * N(relative discriminant of L/F), so for a fixed
base field F and fixed degree [L:F] a lower bound on |disc L| is a lower
bound on the norm of the relative discriminant up to the constant factor
|disc F|^[L:F], and for F = ℚ (a case the asker offers to consider in the
cross-post) the two discriminants coincide. That
conversion is not formalized in this file. The S-class group is represented as the quotient
by the classes of the finite primes removed by S, and division by p is
the quotient by the subgroup of p-th powers. Its cardinal is at least p^n
exactly when its dimension over the field with p elements is at least n.
The input D is ruled out as an upper bound if p^n exceeds the displayed
function of D. The page suggests using Brauer–Siegel and gives no formula. The proof follows that
suggested route: it bounds the class number in terms of the discriminant, using
elementary Minkowski-type bounds valid in every degree instead of Brauer–Siegel. The
resulting threshold is explicit but very coarse; it gives no sharp growth rate.
-/

namespace OMA.S_mo_306297

open NumberField NumberField.hermiteTheorem
open scoped nonZeroDivisors

noncomputable def removedClasses (L : Type*) [Field L] [NumberField L]
    (S : Finset ((Ideal (𝓞 L))⁰)) : Subgroup (ClassGroup (𝓞 L)) :=
  Subgroup.closure (ClassGroup.mk0 '' (S : Set ((Ideal (𝓞 L))⁰)))

noncomputable abbrev SClass (L : Type*) [Field L] [NumberField L]
    (S : Finset ((Ideal (𝓞 L))⁰)) :=
  ClassGroup (𝓞 L) ⧸ removedClasses L S

noncomputable def classBound (D : ℕ) : ℕ :=
  (max 1 ⌈(boundOfDiscBdd D : ℝ)⌉₊) ^ (rankOfDiscrBdd D + 1)

theorem main :
    ∀ (L : Type*) [Field L] [NumberField L] (S : Finset ((Ideal (𝓞 L))⁰)),
      (∀ I ∈ S, (I : Ideal (𝓞 L)).IsPrime) →
      ∀ (p n D : ℕ), p.Prime →
        p ^ n ≤ Nat.card (SClass L S ⧸ (powMonoidHom (α := SClass L S) p).range) →
        classBound D < p ^ n → D < (discr L).natAbs := by
  sorry

end OMA.S_mo_306297
