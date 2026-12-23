import Mathlib

/-!
# Separable algebras over separably closed (strictly Henselian) local rings
Source: https://mathoverflow.net/questions/404972

The asker calls a local ring separably closed if every unramifiable monic polynomial has a simple
root; by the result of Wraith they quote, these are exactly the strictly Henselian local rings,
i.e. Henselian local rings with separably closed residue field (`HenselianLocalRing A` and
`IsSepClosed (ResidueField A)` below). A separably closed field has no nontrivial separable
extensions, and the asker asks whether, analogously, (injective) separable algebras over a
separably closed local ring are isomorphisms.

Taken literally this fails already over a separably closed field (`k → k × k` is injective and
separable), so the analogue of a separable field extension must be connected: no idempotents
other than `0` and `1`. It also fails without finiteness (a localization such as `A → Frac A` is
separable). For finite algebras the answer is yes, with exactly the asker's injectivity
hypothesis and no flatness assumption:

Theorem. Let `A` be a strictly Henselian local ring and `B` a commutative `A`-algebra which is
finite as an `A`-module and separable, i.e. (Auslander–Goldman) `B` has a separability idempotent:
an element `e ∈ B ⊗_A B` with `μ(e) = 1` (`μ` the multiplication map) and `(b ⊗ 1) e = (1 ⊗ b) e`
for all `b ∈ B`. If `A → B` is injective and `0`, `1` are the only idempotents of `B`, then
`A → B` is an isomorphism.

(Classical, cf. EGA IV 18.8 and Stacks 04GG/04GL for finite étale algebras over strictly Henselian
local rings.)
-/

open scoped TensorProduct

namespace OMA.S_mo_404972

theorem main : ∀ (A B : Type) [CommRing A] [HenselianLocalRing A]
    [IsSepClosed (IsLocalRing.ResidueField A)] [CommRing B] [Algebra A B] [Module.Finite A B],
    (∃ e : B ⊗[A] B, Algebra.TensorProduct.lmul' (S := B) A e = 1 ∧
      ∀ b : B, (b ⊗ₜ[A] (1 : B)) * e = ((1 : B) ⊗ₜ[A] b) * e) →
    Function.Injective (algebraMap A B) →
    (∀ e : B, IsIdempotentElem e → e = 0 ∨ e = 1) →
    Function.Bijective (algebraMap A B) := by
  sorry

end OMA.S_mo_404972
