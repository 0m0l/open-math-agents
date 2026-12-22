import OMAStatements.S_mo_401643
import Mathlib

-- Problem: mo-401643
-- Upstream: https://mathoverflow.net/questions/401643
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux401643

open CategoryTheory OMA.S_mo_401643

theorem exists_hom (A B : FOneAlg.{v}) : Nonempty (A ⟶ B) ∨ Nonempty (B ⟶ A) := by
  classical
  have key : ∀ A B : FOneAlg.{v}, (0 : B.carrier) = 1 → Nonempty (A ⟶ B) := by
    intro A B hB
    have hsub : ∀ x y : B.carrier, x = y := fun x y => by
      rw [← mul_one x, ← mul_one y, ← hB]; simp
    exact ⟨({ toFun := fun _ => 0, map_zero' := rfl, map_one' := hB,
              map_mul' := fun _ _ => hsub _ _ } : A.carrier →*₀ B.carrier)⟩
  by_cases hB : (0 : B.carrier) = 1
  · exact Or.inl (key A B hB)
  · by_cases hA : (0 : A.carrier) = 1
    · exact Or.inr (key B A hA)
    · left
      have h0 : ¬ IsUnit (0 : A.carrier) := isUnit_zero_iff.not.mpr hA
      refine ⟨({ toFun := fun x => if IsUnit x then 1 else 0, map_zero' := ?_,
                 map_one' := by simp, map_mul' := ?_ } : A.carrier →*₀ B.carrier)⟩
      · simp [h0]
      · intro x y
        simp only [IsUnit.mul_iff]
        split_ifs <;> simp_all

theorem no23 (f : ULift.{u} (ZMod 2) →+* ULift.{u} (ZMod 3)) : False := by
  let g : ZMod 2 →+* ZMod 3 :=
    (ULift.ringEquiv.toRingHom).comp (f.comp ULift.ringEquiv.symm.toRingHom)
  have h : g (1 + 1) = 1 + 1 := by rw [map_add, map_one]
  have h2 : (1 + 1 : ZMod 2) = 0 := by decide
  rw [h2, map_zero] at h
  revert h; decide

theorem no32 (f : ULift.{u} (ZMod 3) →+* ULift.{u} (ZMod 2)) : False := by
  let g : ZMod 3 →+* ZMod 2 :=
    (ULift.ringEquiv.toRingHom).comp (f.comp ULift.ringEquiv.symm.toRingHom)
  have h : g (1 + 1 + 1) = 1 + 1 + 1 := by rw [map_add, map_add, map_one]
  have h2 : (1 + 1 + 1 : ZMod 3) = 0 := by decide
  rw [h2, map_zero] at h
  revert h; decide

end OMA.Aux401643

open CategoryTheory OMA.Aux401643 in
theorem OMA.solution : type_of% @OMA.S_mo_401643.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨F, ⟨hF⟩⟩
    rcases exists_hom (F.obj (RingCat.of (ULift (ZMod 2)))) (F.obj (RingCat.of (ULift (ZMod 3))))
      with h | h
    · obtain ⟨g⟩ := h
      exact no23 (hF.preimage g).hom
    · obtain ⟨g⟩ := h
      exact no32 (hF.preimage g).hom
  · rintro ⟨F, ⟨hF⟩⟩
    rcases exists_hom (F.obj (SemiRingCat.of (ULift (ZMod 2))))
      (F.obj (SemiRingCat.of (ULift (ZMod 3)))) with h | h
    · obtain ⟨g⟩ := h
      exact no23 (hF.preimage g).hom
    · obtain ⟨g⟩ := h
      exact no32 (hF.preimage g).hom
  · rintro ⟨F, ⟨hF⟩⟩
    rcases exists_hom (F.obj (CommRingCat.of (ULift (ZMod 2))))
      (F.obj (CommRingCat.of (ULift (ZMod 3)))) with h | h
    · obtain ⟨g⟩ := h
      exact no23 (hF.preimage g).hom
    · obtain ⟨g⟩ := h
      exact no32 (hF.preimage g).hom
  · rintro ⟨F, ⟨hF⟩⟩
    rcases exists_hom (F.obj (CommSemiRingCat.of (ULift (ZMod 2))))
      (F.obj (CommSemiRingCat.of (ULift (ZMod 3)))) with h | h
    · obtain ⟨g⟩ := h
      exact no23 (hF.preimage g).hom
    · obtain ⟨g⟩ := h
      exact no32 (hF.preimage g).hom
