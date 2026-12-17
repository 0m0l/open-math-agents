import OMAStatements.S_mo_357764

/-!
# Proof for MO 357764

Unfolds `certifies` and `lt_sSup_iff` / `le_sSup` to show directly that the strict
superlevel set of the pointwise Hölder exponent equals the union of all nondegenerate
subintervals `[a, b] ⊆ [0, 1]` on which `f` is `α`-Hölder with `r < α`.
-/

open Set
open scoped NNReal ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_357764.main := by
  intro f _ r
  ext x
  simp only [mem_ofPred_eq, mem_iUnion, exists_prop]
  constructor
  · intro hx
    rw [lt_sSup_iff] at hx
    obtain ⟨s, ⟨α, rfl, a, b, ha, hab, hb, hxab, C, hHold⟩, hrα⟩ := hx
    exact ⟨a, b, ⟨ha, hab, hb, α, C, hrα, hHold⟩, hxab⟩
  · rintro ⟨a, b, ⟨ha, hab, hb, α, C, hrα, hHold⟩, hxab⟩
    refine lt_of_lt_of_le hrα (le_sSup ?_)
    exact ⟨α, rfl, a, b, ha, hab, hb, hxab, C, hHold⟩
