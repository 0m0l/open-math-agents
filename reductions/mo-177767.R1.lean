import OMAStatements.S_mo_177767

/-!
Credit: @bigdegenenergy.

A duality acts by conjugation on the group of order-preserving automorphisms.
The special case is detected on a two-element quotient of that group: if
conjugation preserves its character and the square of the duality has nonzero
character, changing the duality by any automorphism cannot change this value.
The remaining group construction asks for one duality and such a character;
the character can be sought using only order-preserving automorphisms.
-/

namespace OMA.R_mo_177767_R1

/-- A binary character fixed by conjugation detects the obstruction to an
involutive order-reversing isomorphism. The conjugate in the formula is
`d⁻¹ ∘ a ∘ d`, and all character values are written additively. -/
def H1 : Prop :=
  ∀ (α : Type) [PartialOrder α] (d : α ≃o αᵒᵈ) (χ : (α ≃o α) → ZMod 2),
    (∀ a b : α ≃o α, χ (a.trans b) = χ a + χ b) →
    (∀ a : α ≃o α, χ ((d.trans a.dual).trans d.symm) = χ a) →
    χ ((d.trans d.dual).trans (OrderIso.dualDual α).symm) ≠ 0 →
    ∀ e : α ≃o αᵒᵈ, ¬ ∀ x : α,
      OrderDual.ofDual (e (OrderDual.ofDual (e x))) = x

/-- The open construction: exhibit a subgroup lattice with a duality whose
square survives in a duality-invariant quotient of its automorphism group of
order two. This does not quantify over competing dualities. -/
def H2 : Prop :=
  ∃ (G : Type) (_ : Group G) (d : Subgroup G ≃o (Subgroup G)ᵒᵈ)
    (χ : (Subgroup G ≃o Subgroup G) → ZMod 2),
    (∀ a b : Subgroup G ≃o Subgroup G, χ (a.trans b) = χ a + χ b) ∧
    (∀ a : Subgroup G ≃o Subgroup G,
      χ ((d.trans a.dual).trans d.symm) = χ a) ∧
    χ ((d.trans d.dual).trans (OrderIso.dualDual (Subgroup G)).symm) ≠ 0

/-- Writing `e = d ∘ a`, express its square as `d² ∘ (d⁻¹ ∘ a ∘ d) ∘ a`.
The last two factors have equal character and hence cancel in `ZMod 2`. -/
theorem parity_obstruction : H1 := by
  intro α _ d χ hadd hconj hnonzero e he
  have htwo : ∀ z : ZMod 2, z + z = 0 := by decide
  have hzero : χ (OrderIso.refl α) = 0 := by
    have hid : (OrderIso.refl α).trans (OrderIso.refl α) = OrderIso.refl α := by
      apply OrderIso.ext
      funext x
      rfl
    have h := hadd (OrderIso.refl α) (OrderIso.refl α)
    rw [hid, htwo] at h
    exact h
  let a : α ≃o α := e.trans d.symm
  let c : α ≃o α := (d.trans a.dual).trans d.symm
  let sd : α ≃o α := (d.trans d.dual).trans (OrderIso.dualDual α).symm
  let se : α ≃o α := (e.trans e.dual).trans (OrderIso.dualDual α).symm
  have ha (x : α) : d (a x) = e x := d.apply_symm_apply (e x)
  have hsquare : se = (a.trans c).trans sd := by
    apply OrderIso.ext
    funext x
    change e (OrderDual.ofDual (e x)) = d (OrderDual.ofDual
      (d (d.symm (OrderDual.toDual (a (OrderDual.ofDual (d (a x))))))))
    rw [d.apply_symm_apply, OrderDual.ofDual_toDual, ha, ha]
  have hinvol : se = OrderIso.refl α := by
    apply OrderIso.ext
    exact funext he
  have hc : χ c = χ a := hconj a
  apply hnonzero
  change χ sd = 0
  calc
    χ sd = χ a + χ c + χ sd := by rw [hc, htwo, zero_add]
    _ = χ ((a.trans c).trans sd) := by rw [hadd, hadd]
    _ = χ (OrderIso.refl α) := by rw [← hsquare, hinvol]
    _ = 0 := hzero

theorem main : H1 → H2 → type_of% @OMA.S_mo_177767.main := by
  intro h1 h2
  obtain ⟨G, hG, d, χ, hadd, hconj, hnonzero⟩ := h2
  let : Group G := hG
  exact ⟨G, hG, ⟨⟨d⟩, h1 (Subgroup G) d χ hadd hconj hnonzero⟩⟩

end OMA.R_mo_177767_R1
