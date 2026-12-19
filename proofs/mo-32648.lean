import OMAStatements.S_mo_32648
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_32648.main := by
  intro G _ p hp χ hχ f F hfF hF g
  haveI := Fact.mk hp
  have hpow : OMA.S_mo_32648.Powers G p ≤ (Abelianization.lift χ).ker := by
    rintro _ ⟨x, rfl⟩
    rw [MonoidHom.mem_ker, powMonoidHom_apply, map_pow]
    have h := pow_card_eq_one (G := Multiplicative (ZMod p)) (x := Abelianization.lift χ x)
    simpa [ZMod.card] using h
  have hq : ∀ g, QuotientGroup.lift (OMA.S_mo_32648.Powers G p) (Abelianization.lift χ) hpow
      (OMA.S_mo_32648.q G p g) = χ g := fun g => by
    simp [OMA.S_mo_32648.q]
  have key : ∀ g, OMA.S_mo_32648.q G p g ∈ χ.ker.map (OMA.S_mo_32648.q G p) ↔ g ∈ χ.ker := by
    intro g
    constructor
    · rintro ⟨k, hk, hkg⟩
      have hk' : χ k = 1 := hk
      rw [MonoidHom.mem_ker, ← hq g, ← hkg, hq k, hk']
    · exact fun h => Subgroup.mem_map_of_mem _ h
  rw [← key (f g), hfF g, ← key g]
  have h3 : F (OMA.S_mo_32648.q G p g) ∈ (χ.ker.map (OMA.S_mo_32648.q G p)).map F.toMonoidHom ↔
      OMA.S_mo_32648.q G p g ∈ χ.ker.map (OMA.S_mo_32648.q G p) := by
    rw [Subgroup.mem_map_equiv, MulEquiv.symm_apply_apply]
  rwa [hF] at h3
