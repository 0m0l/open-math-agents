import OMAStatements.S_mo_235569
import Mathlib.Algebra.Group.Units.Basic

namespace OMA.S_mo_235569.Solution

private lemma part1 {A : Type} [Ring A] (α β : A ≃+* A) :
    (∃ f : A ≃+ A,
        (∀ a x : A, f (a * x) = a * f x) ∧
        (∀ x b : A, f (x * α b) = f x * β b)) ↔
      (∃ u : Aˣ, ∀ b : A, β b = (↑u⁻¹ : A) * α b * (u : A)) := by
  constructor
  · rintro ⟨f, hl, hr⟩
    have h1 : f.symm 1 * f 1 = 1 := by
      rw [← hl (f.symm 1) 1, mul_one, f.apply_symm_apply]
    have h2 : f 1 * f.symm 1 = 1 := f.injective (by
      rw [hl (f 1) (f.symm 1), f.apply_symm_apply, mul_one])
    refine ⟨⟨f 1, f.symm 1, h2, h1⟩, fun b => ?_⟩
    change β b = f.symm 1 * α b * f 1
    have h : α b * f 1 = f 1 * β b := by
      rw [← hl, mul_one, ← hr, one_mul]
    rw [mul_assoc, h, ← mul_assoc, h1, one_mul]
  · rintro ⟨u, hu⟩
    refine ⟨{
      toFun := fun x => x * (u : A)
      invFun := fun x => x * (↑u⁻¹ : A)
      left_inv := fun x => Units.mul_inv_cancel_right x u
      right_inv := fun x => Units.inv_mul_cancel_right x u
      map_add' := fun x y => add_mul x y (u : A)
    }, fun a x => ?_, fun x b => ?_⟩
    · exact mul_assoc a x (u : A)
    · change x * α b * (u : A) = x * (u : A) * β b
      rw [hu b, ← mul_assoc, ← mul_assoc, Units.mul_inv_cancel_right]

end OMA.S_mo_235569.Solution

theorem OMA.solution : type_of% @OMA.S_mo_235569.main := by
  intro A _ α β
  refine ⟨OMA.S_mo_235569.Solution.part1 α β, ?_, ?_⟩
  · simpa using OMA.S_mo_235569.Solution.part1 (RingEquiv.refl A) α
  · refine ⟨fun x c y => ?_, fun a x y => ?_, fun x y b => ?_, fun M _ B hB => ?_⟩
    · dsimp; rw [map_mul, mul_assoc]
    · dsimp; rw [mul_assoc]
    · dsimp; rw [map_mul, mul_assoc]
    · refine ⟨(B 1).comp α.symm.toAddEquiv.toAddMonoidHom, fun x y => ?_, fun g hg => ?_⟩
      · dsimp
        rw [map_mul, α.symm_apply_apply]
        have h := hB 1 (α.symm x) y
        rw [one_mul, α.apply_symm_apply] at h
        exact h.symm
      · ext z
        have h := hg 1 (α.symm z)
        dsimp at h ⊢
        rw [one_mul, α.apply_symm_apply] at h
        exact h
