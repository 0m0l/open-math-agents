import Mathlib.FieldTheory.AbsoluteGaloisGroup
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.NumberTheory.ModularForms.Basic
import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
import Mathlib.RepresentationTheory.Basic

/-!
# MO 354488. Weight three for a singular abelian surface over ℚ

Fix an ℓ-adic coefficient field K. Let V and W be geometric H² of A and
its Kummer K3 respectively, D and E the spans of geometric divisor classes.
Use the blow-up formula at A[2] to write H² of the blow-up as V × U,
with U spanned by exceptional divisors. They need not be individually
defined over ℚ. The map from the blow-up to the Kummer surface is the
quotient by the lifted involution. Its trace and pullback compose to 2
in either order: the other composite is 1 + involution, and [-1] acts
by +1 on the exterior square, preserving each exceptional divisor.

We take these standard cohomology formulas, functoriality on divisor
classes and the Betti numbers as inputs. The two quotient actions are
specified on representatives. For a positive level N, use the principal
congruence subgroup to allow arbitrary nebentypus. The predicate attached
can impose all the newform and Deligne correspondence conditions. The
only modularity input is the rank-20 K3 theorem given in the question.
-/

open CongruenceSubgroup

namespace OMA.S_mo_354488

abbrev G := Field.absoluteGaloisGroup ℚ

def weightThree {K M : Type} [Field K] [AddCommGroup M] [Module K M]
    (attached : ∀ N : ℕ, CuspForm Γ(N) 3 → Representation K G (Fin 2 → K) → Prop)
    (t : Representation K G M) : Prop :=
  ∃ (N : ℕ) (f : CuspForm Γ(N) 3) (ρ : Representation K G (Fin 2 → K)),
    0 < N ∧ f ≠ 0 ∧ attached N f ρ ∧
    ∃ e : (Fin 2 → K) ≃ₗ[K] M, ∀ g x, e (ρ g x) = t g (e x)

theorem main : ∀ (K : Type) [Field K] [CharZero K]
    (V U W : Type) [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup U] [Module K U]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    (D : Submodule K V) (E : Submodule K W)
    (pull : W →ₗ[K] V × U) (push : V × U →ₗ[K] W)
    (a : Representation K G V) (b : Representation K G W)
    (t : Representation K G (V ⧸ D)) (s : Representation K G (W ⧸ E))
    (attached : ∀ N : ℕ, CuspForm Γ(N) 3 → Representation K G (Fin 2 → K) → Prop),
    Module.finrank K V = 6 → Module.finrank K W = 22 → Module.finrank K D = 4 →
    (∀ w, push (pull w) = (2 : K) • w) →
    (∀ p, pull (push p) = (2 : K) • p) →
    (∀ w, w ∈ E → (pull w).1 ∈ D) →
    (∀ p : V × U, p.1 ∈ D → push p ∈ E) →
    (∀ g w, (pull (b g w)).1 = a g (pull w).1) →
    (∀ g v, t g (D.mkQ v) = D.mkQ (a g v)) →
    (∀ g w, s g (E.mkQ w) = E.mkQ (b g w)) →
    (Module.finrank K E = 20 → weightThree attached s) →
    Module.finrank K E = 20 ∧ Module.finrank K (V ⧸ D) = 2 ∧
    (∃ i : (W ⧸ E) ≃ₗ[K] (V ⧸ D),
      (∀ w, i (E.mkQ w) = D.mkQ (pull w).1) ∧ ∀ g x, i (s g x) = t g (i x)) ∧
    weightThree attached t := by
  sorry

end OMA.S_mo_354488
