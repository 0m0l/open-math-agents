import OMAStatements.S_mo_335356
import Mathlib

open OMA.S_mo_335356 UniformSpace

theorem OMA.solution : type_of% @OMA.S_mo_335356.main := by
  intro K L Γ _ _ _ _ _ _ _ s w hw he a
  ext t
  constructor
  · rintro ⟨f, hf, rfl⟩
    let u : Valuation L Γ := (Valued.extensionValuation (K := K)).comap f
    have hu : u.comap (algebraMap K L) = Valued.v := by
      ext k
      simp only [u, Valuation.comap_apply, hf, Valued.extensionValuation_apply_coe]
    obtain ⟨i, hi⟩ := (hw u).mp hu
    exact ⟨i, by show w i a = _; rw [← hi]; rfl⟩
  · rintro ⟨i, rfl⟩
    obtain ⟨e, he1, he2⟩ := he i
    letI := Valued.mk' (w i)
    refine ⟨e.toRingHom.comp (UniformSpace.Completion.coeRingHom), ?_, ?_⟩
    · intro k
      exact he1 k
    · show Valued.extensionValuation (e (a : Completion L)) = w i a
      rw [he2]
      exact Valued.extensionValuation_apply_coe a
