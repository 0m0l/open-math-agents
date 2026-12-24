import Mathlib

namespace OMA.S_mo_389267

def torsionSubmodule (R M : Type) [CommRing R] [IsDomain R] [AddCommGroup M] [Module R M] :
    Submodule R M where
  carrier := {m : M | ∃ r : R, r ≠ 0 ∧ r • m = 0}
  add_mem' := by
    rintro a b ⟨r, hr, ha⟩ ⟨s, hs, hb⟩
    refine ⟨r * s, mul_ne_zero hr hs, ?_⟩
    rw [smul_add, mul_smul, mul_smul, smul_comm r s a, ha, smul_zero, zero_add, hb, smul_zero]
  zero_mem' := ⟨1, one_ne_zero, smul_zero 1⟩
  smul_mem' := by
    rintro c a ⟨r, hr, ha⟩
    exact ⟨r, hr, by rw [smul_comm, ha, smul_zero]⟩

def saturation {R G : Type} [CommRing R] [IsDomain R] [AddCommGroup G] [Module R G]
    (F : Submodule R G) : Submodule R G :=
  LinearMap.ker ((torsionSubmodule R (G ⧸ F)).mkQ.comp F.mkQ)

theorem main :
    ∀ (R G : Type) [CommRing R] [IsDomain R] [AddCommGroup G] [Module R G] (F : Submodule R G),
      (∀ g : G, g ∈ saturation F ↔ ∃ r : R, r ≠ 0 ∧ r • g ∈ F) ∧
      F ≤ saturation F ∧
      torsionSubmodule R (G ⧸ saturation F) = ⊥ ∧
      (∀ H : Submodule R G, F ≤ H → torsionSubmodule R (G ⧸ H) = ⊥ → saturation F ≤ H) := by
  sorry

end OMA.S_mo_389267
