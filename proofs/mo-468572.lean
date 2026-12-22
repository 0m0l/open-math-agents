import OMAStatements.S_mo_468572
import Mathlib

/-!
Part 1 is WeakDual.CharacterSpace.mem_spectrum_iff_exists (Gelfand-Mazur), transported along the
equivalence between characters and algebra homomorphisms to ℂ. Part 2: a maximal ideal I gives the
character I.toCharacterSpace, whose kernel contains I and is maximal, hence equals I; characters
with equal kernels are equal (CharacterSpace.ext_ker); conversely kernels of characters are maximal.
-/

open WeakDual in
theorem OMA.solution : type_of% @OMA.S_mo_468572.main := by
  intro A _ _ _
  refine ⟨fun x z => ⟨fun h => ?_, ?_⟩, fun I => ⟨fun hI => ?_, ?_⟩⟩
  · obtain ⟨f, hf⟩ := CharacterSpace.mem_spectrum_iff_exists.1 h
    exact ⟨CharacterSpace.equivAlgHom f, hf⟩
  · rintro ⟨φ, rfl⟩
    exact AlgHom.apply_mem_spectrum φ x
  · have hle : I ≤ RingHom.ker I.toCharacterSpace := fun a ha =>
      (RingHom.mem_ker).2 (I.toCharacterSpace_apply_eq_zero_of_mem ha)
    have h1 : RingHom.ker I.toCharacterSpace = I :=
      (hI.eq_of_le (WeakDual.ker_isMaximal _).ne_top hle).symm
    refine ⟨I.toCharacterSpace, h1, fun ψ hψ => CharacterSpace.ext_ker ?_⟩
    rw [hψ, h1]
  · rintro ⟨φ, hφ, -⟩
    rw [← hφ]
    exact WeakDual.ker_isMaximal φ
