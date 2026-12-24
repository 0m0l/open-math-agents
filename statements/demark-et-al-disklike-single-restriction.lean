import Mathlib

namespace OMA.S_demark_et_al_disklike_single_restriction

universe u

structure TransferSystem (G : Type u) [Group G] where
  rel : Subgroup G → Subgroup G → Prop
  refines : ∀ {K H}, rel K H → K ≤ H
  refl : ∀ H, rel H H
  conj : ∀ (g : G) {K H}, rel K H →
    rel (K.map (MulAut.conj g).toMonoidHom) (H.map (MulAut.conj g).toMonoidHom)
  restrict : ∀ {K H L}, rel K H → L ≤ H → rel (K ⊓ L) L
  trans : ∀ {L K H}, rel L K → rel K H → rel L H

variable {G : Type u} [Group G]

/-- A disklike transfer system is the smallest transfer system containing
some collection of transfers with target the whole group. -/
def IsDisklike (O : TransferSystem G) : Prop :=
  ∃ S : Set (Subgroup G), (∀ K ∈ S, O.rel K ⊤) ∧
    ∀ T : TransferSystem G, (∀ K ∈ S, T.rel K ⊤) →
      ∀ ⦃K H⦄, O.rel K H → T.rel K H

/-- Compatibility of an additive and a multiplicative transfer system. -/
def Compatible (Oa Om : TransferSystem G) : Prop :=
  (∀ ⦃K H⦄, Om.rel K H → Oa.rel K H) ∧
  ∀ ⦃K J H⦄, J ≤ H → Om.rel K H → Oa.rel (K ⊓ J) K → Oa.rel J H

/-- The largest compatible transfer system contains exactly the transfers
that belong to some compatible transfer system. -/
def M (O : TransferSystem G) (K H : Subgroup G) : Prop :=
  ∃ T : TransferSystem G, Compatible O T ∧ T.rel K H

/-- DeMark et al.'s single-restriction conjecture for disklike transfer systems. -/
theorem main : ∀ {G : Type u} [Group G] [Finite G] (O : TransferSystem G),
    IsDisklike O → ∀ ⦃K H : Subgroup G⦄, O.rel K H →
      (M O K H ↔ ∀ J : Subgroup G, J < H → O.rel (K ⊓ J) K → O.rel J H) := by
  sorry

end OMA.S_demark_et_al_disklike_single_restriction
