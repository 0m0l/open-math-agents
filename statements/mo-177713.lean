import Mathlib

/-!
Source: https://mathoverflow.net/questions/177713

The question asks why Lurie's product criterion does not establish left completeness
of the unbounded derived category of every Grothendieck abelian category. In the
follow-up comment the author gives the premise to test: “since we are working with
a Grothendieck category, taking products is exact”.

We formalize that premise for the countable products used in the argument.
Products preserve kernels, so exactness here is equivalent to the assertion that
a countable product of epimorphisms is an epimorphism. The claim is about
products in the original Grothendieck abelian category.
-/

namespace OMA.S_mo_177713

open CategoryTheory Limits

theorem main :
    ∀ (A : Type 1) [Category.{0} A] [Abelian A] [IsGrothendieckAbelian.{0} A]
      {X Y : ℕ → A} (f : ∀ n, X n ⟶ Y n),
      (∀ n, Epi (f n)) → Epi (CategoryTheory.Limits.Pi.map f) := by
  sorry

end OMA.S_mo_177713
