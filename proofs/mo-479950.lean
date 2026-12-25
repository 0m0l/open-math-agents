import OMAStatements.S_mo_479950
import Mathlib

open OMA.S_mo_479950

theorem OMA.solution : type_of% @OMA.S_mo_479950.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro X A B _ _ _ f p1 p2 hinj hcomp hexact
    refine ⟨(AddMonoidHom.ker_eq_bot_iff f).mpr hinj, ?_⟩
    ext a
    simp only [AddMonoidHom.mem_range, AddMonoidHom.mem_ker, AddMonoidHom.sub_apply, sub_eq_zero]
    exact ⟨by rintro ⟨x, rfl⟩; exact hcomp x, hexact a⟩
  · intro U X Y u f hsurj hdesc
    let g : X → Y := fun x => f (hsurj x).choose
    have hg : ∀ a : U, g (u a) = f a := fun a =>
      hdesc (hsurj (u a)).choose a (hsurj (u a)).choose_spec
    refine ⟨g, hg, fun g' hg' => funext fun x => ?_⟩
    obtain ⟨a, rfl⟩ := hsurj x
    exact (hg' a).trans (hg a).symm
  · intro G _ n hn g hcoc
    have hdiag : ∀ i : Fin n, g i i = 1 := fun i => by
      have h := hcoc i i i
      exact mul_left_cancel (h.trans (mul_one (g i i)).symm)
    have hinv : ∀ i j : Fin n, g j i = (g i j)⁻¹ := fun i j =>
      eq_inv_of_mul_eq_one_right ((hcoc i j i).trans (hdiag i))
    let i0 : Fin n := ⟨0, hn⟩
    refine ⟨hdiag, hinv, ⟨fun i => g i0 i, fun i j => ?_⟩⟩
    have h := hcoc i0 i j
    change g i j = (g i0 i)⁻¹ * g i0 j
    rw [← h, ← mul_assoc, inv_mul_cancel, one_mul]
  · refine ⟨fun i j => if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 2 then 1 else 0, ?_⟩
    rintro ⟨h, hh⟩
    have h01 : (1 : ℤ) = h 1 - h 0 := by simpa using hh 0 1
    have h12 : (1 : ℤ) = h 2 - h 1 := by simpa using hh 1 2
    have h02 : (0 : ℤ) = h 2 - h 0 := by simpa using hh 0 2
    omega
