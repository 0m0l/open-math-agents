import OMAStatements.S_mo_407270
import Mathlib

open CategoryTheory

namespace OMA.P_mo_407270
open OMA.S_mo_407270

noncomputable def eq0 (A : LocalData) : loops A ≃* (H0 A)ˣ :=
  (Aut.unitsEndEquivAut (SingleObj.star (H0 A))).symm.trans
    (Units.mapEquiv (SingleObj.toEnd (H0 A)).symm)

lemma eq0_val (A : LocalData) (p : loops A) : ((eq0 A p : (H0 A)ˣ) : H0 A) = underlying A p := rfl

lemma mem_bd (A : LocalData) (x : A.Z) : cls A x = 0 ↔ ∃ h, A.d h = x := by
  rw [Ideal.Quotient.eq_zero_iff_mem]
  rfl

end OMA.P_mo_407270

open OMA.S_mo_407270 OMA.P_mo_407270 in
theorem OMA.solution : type_of% @OMA.S_mo_407270.main := by
  refine ⟨fun A => ⟨eq0 A, fun a => ?_⟩, fun A B f hiff hsurj => ?_⟩
  · constructor
    · rintro ⟨p, hp⟩
      set u := eq0 A p
      obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective ((u⁻¹ : (H0 A)ˣ) : H0 A)
      have e1 : ∃ h, A.d h = a * b - 1 := by
        rw [← mem_bd, map_sub, map_mul, map_one, ← hp]
        change (u : H0 A) * Ideal.Quotient.mk _ b - 1 = 0
        rw [hb, Units.mul_inv, sub_self]
      have e2 : ∃ k, A.d k = b * a - 1 := by
        rw [← mem_bd, map_sub, map_mul, map_one, ← hp]
        change Ideal.Quotient.mk _ b * (u : H0 A) - 1 = 0
        rw [hb, Units.inv_mul, sub_self]
      obtain ⟨h, hh⟩ := e1
      obtain ⟨k, hk⟩ := e2
      exact ⟨b, h, k, hh, hk⟩
    · rintro ⟨b, h, k, hh, hk⟩
      have h1 : cls A a * cls A b = 1 := by
        have := (mem_bd A (a * b - 1)).mpr ⟨h, hh⟩
        rwa [map_sub, map_mul, map_one, sub_eq_zero] at this
      have h2 : cls A b * cls A a = 1 := by
        have := (mem_bd A (b * a - 1)).mpr ⟨k, hk⟩
        rwa [map_sub, map_mul, map_one, sub_eq_zero] at this
      let U : (H0 A)ˣ := ⟨cls A a, cls A b, h1, h2⟩
      exact ⟨(eq0 A).symm U, by rw [MulEquiv.apply_symm_apply]⟩
  · let g : H0 A →+* H0 B := Ideal.Quotient.lift (boundaries A)
      ((Ideal.Quotient.mk (boundaries B)).comp f) (fun x hx => by
        rw [RingHom.comp_apply, mem_bd]
        exact (hiff x).mp hx)
    have hg : ∀ x, g (cls A x) = cls B (f x) := fun x => Ideal.Quotient.lift_mk _ _ _
    have hinj : Function.Injective g := by
      rw [injective_iff_map_eq_zero]
      intro y hy
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
      rw [hg, mem_bd] at hy
      exact (mem_bd A x).mpr ((hiff x).mpr hy)
    have hsur : Function.Surjective g := by
      intro y
      obtain ⟨y0, rfl⟩ := Ideal.Quotient.mk_surjective y
      obtain ⟨x, h, hh⟩ := hsurj y0
      refine ⟨cls A x, ?_⟩
      rw [hg]
      have : cls B (y0 - f x) = 0 := (mem_bd B _).mpr ⟨h, hh⟩
      rw [map_sub, sub_eq_zero] at this
      exact this.symm
    let G : H0 A ≃+* H0 B := RingEquiv.ofBijective g ⟨hinj, hsur⟩
    refine ⟨(eq0 A).trans ((Units.mapEquiv G.toMulEquiv).trans (eq0 B).symm), fun p a hp => ?_⟩
    rw [← eq0_val, MulEquiv.trans_apply, MulEquiv.trans_apply, MulEquiv.apply_symm_apply]
    change G ((eq0 A p : (H0 A)ˣ) : H0 A) = _
    rw [eq0_val, hp]
    exact hg a
