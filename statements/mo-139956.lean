import Mathlib.Algebra.DualNumber
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Finiteness.Defs

/-!
# MathOverflow 139956 — Fibers of a flat morphism over a non-reduced base point

Over a non-reduced zero-dimensional Noetherian base `y = Spec A` with `A = k[ε]/(ε²)` (`DualNumber k`),
a finite flat surjective (hence projective) family `f : X = Spec B → y` need NOT be isomorphic to
the trivial product `g⁻¹(y_red) ×_k y`, even though its reduction modulo `ε` agrees with the
reduction of the trivial family.

Concretely, taking `B = A[t]/(t² - ε)` (`AdjoinRoot (X² - C ε)`):
1. `B` is a free `A`-module of finite rank `2` (hence finite and flat over `A`).
2. Its reduced fiber `B / (ε) ≅ k[t]/(t²)` (`DualNumber k`) agrees with that of the trivial
   family `A[t]/(t²)` (`DualNumber A`).
3. For every field `k`, there is no `A`-algebra isomorphism `B ≃ₐ[A] DualNumber A`, because `ε`
   admits a square root in `B` but not in `DualNumber A`.
-/

namespace OMA.S_mo_139956

/-- The defining polynomial `t² - ε` over `A = k[ε]/(ε²)`. -/
noncomputable def defPoly (k : Type) [CommRing k] : Polynomial (DualNumber k) :=
  Polynomial.X ^ 2 - Polynomial.C (DualNumber.eps : DualNumber k)

/-- The coordinate ring `B = A[t]/(t² - ε)` of the nontrivial flat finite deformation over
`y = Spec (k[ε]/(ε²))`. -/
abbrev DefRing (k : Type) [CommRing k] : Type :=
  AdjoinRoot (defPoly k)

/-- For every field `k`, the family `Spec (DefRing k) → Spec (DualNumber k)` is finite and flat
(in fact free), its special fiber modulo `ε` is isomorphic to `k[t]/(t²) = DualNumber k` (the same
as the trivial family `DualNumber (DualNumber k)`), yet `DefRing k` is NOT isomorphic to
`DualNumber (DualNumber k)` as a `DualNumber k`-algebra. -/
theorem main :
    ∀ (k : Type) [Field k],
      Module.Free (DualNumber k) (DefRing k) ∧
      Module.Flat (DualNumber k) (DefRing k) ∧
      Module.Finite (DualNumber k) (DefRing k) ∧
      Nonempty ((DefRing k ⧸ Ideal.span ({algebraMap (DualNumber k) (DefRing k) DualNumber.eps} : Set (DefRing k))) ≃+* DualNumber k) ∧
      IsEmpty (DefRing k ≃ₐ[DualNumber k] DualNumber (DualNumber k)) := by
  sorry

end OMA.S_mo_139956
