import Mathlib

namespace OMA.S_mo_127744

/-- Generalization of the group embedding of symmetric varieties: for any groups `G, G'`
and group homomorphisms `α₁, α₂ : G →* G'`, let `H` be the equalizer subgroup
`{h : G | α₁ h = α₂ h}`. Then there exists an injective `(α₁, α₂)`-equivariant map
`f : G ⧸ H → G'` with `f (QuotientGroup.mk 1) = 1` satisfying
`f (g • q) = α₁ g * f q * (α₂ g)⁻¹`. -/
theorem main :
    ∀ (G G' : Type) [Group G] [Group G'] (α₁ α₂ : G →* G'),
      let H : Subgroup G :=
        { carrier := {h : G | α₁ h = α₂ h}
          mul_mem' := fun {a b} ha hb => by
            change α₁ (a * b) = α₂ (a * b)
            rw [map_mul, map_mul]
            exact congrArg₂ (· * ·) ha hb
          one_mem' := by
            change α₁ 1 = α₂ 1
            rw [map_one, map_one]
          inv_mem' := fun {a} ha => by
            change α₁ a⁻¹ = α₂ a⁻¹
            rw [map_inv, map_inv]
            exact congrArg Inv.inv ha }
      ∃ f : G ⧸ H → G',
        Function.Injective f ∧
        f (QuotientGroup.mk 1) = 1 ∧
        ∀ (g : G) (q : G ⧸ H), f (g • q) = α₁ g * f q * (α₂ g)⁻¹ := by
  sorry

end OMA.S_mo_127744
