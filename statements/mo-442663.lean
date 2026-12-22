import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Group.Prod
import Mathlib.RingTheory.Bialgebra.MonoidAlgebra

namespace OMA.S_mo_442663

/-!
# Bialgebra data of an ordered monoid

Source: https://mathoverflow.net/questions/442663

Scope: the first explicitly numbered question. It asks for a bialgebra, or
additional structure on the monoid bialgebra `k[M]`, which remembers the ordering
on `M`. We take the monoid bialgebra of comparable pairs with its two endpoint
maps and ask whether the original order is exactly recovered from their fibers
on group-like elements. The assertion is for every partially ordered monoid with
weakly monotone multiplication.
-/

variable {M : Type*} [Monoid M] [PartialOrder M]

/-- Multiplication is monotone in both arguments. -/
def OrderCompatible (M : Type*) [Monoid M] [PartialOrder M] : Prop :=
  ∀ ⦃a b c d : M⦄, a ≤ b → c ≤ d → a * c ≤ b * d

/-- The submonoid of ordered pairs, with componentwise multiplication. -/
def orderArrows (h : OrderCompatible M) : Submonoid (M × M) where
  carrier := {p | p.1 ≤ p.2}
  one_mem' := le_refl (1 : M)
  mul_mem' := fun ha hb => h ha hb

/-- Linearization of the first endpoint as a bialgebra homomorphism. -/
noncomputable def orderSource (k : Type*) [Field k] (h : OrderCompatible M) :
    MonoidAlgebra k (orderArrows h) →ₐc[k] MonoidAlgebra k M :=
  MonoidAlgebra.mapDomainBialgHom k ((MonoidHom.fst M M).comp (orderArrows h).subtype)

/-- Linearization of the second endpoint as a bialgebra homomorphism. -/
noncomputable def orderTarget (k : Type*) [Field k] (h : OrderCompatible M) :
    MonoidAlgebra k (orderArrows h) →ₐc[k] MonoidAlgebra k M :=
  MonoidAlgebra.mapDomainBialgHom k ((MonoidHom.snd M M).comp (orderArrows h).subtype)

theorem main :
    ∀ (k M : Type*) [Field k] [Monoid M] [PartialOrder M]
      (h : OrderCompatible M) (m n : M),
      m ≤ n ↔ ∃! g : MonoidAlgebra k (orderArrows h),
        IsGroupLikeElem k g ∧
        orderSource k h g = MonoidAlgebra.single m 1 ∧
        orderTarget k h g = MonoidAlgebra.single n 1 := by
  sorry

end OMA.S_mo_442663
