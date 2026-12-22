import OMAStatements.S_mo_178624
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_178624.main := by
  intro A _ G _
  classical
  let p : A →+* G 0 := GradedRing.projZeroRingHom' G
  have hs : Function.Surjective p := GradedRing.projZeroRingHom'_surjective G
  have hid : ∀ x : G 0, p x = x := GradedRing.projZeroRingHom'_apply_coe G
  have hpos : ∀ n > 0, ∀ x ∈ G n, p x = 0 := by
    intro n hn x hx
    apply Subtype.ext
    rw [GradedRing.coe_projZeroRingHom'_apply, GradedRing.projZeroRingHom_apply]
    rw [DirectSum.decompose_of_mem_ne G hx (Nat.pos_iff_ne_zero.mp hn)]
    rfl
  refine ⟨p, hs, hid, hpos, ?_, ⟨RingHom.quotientKerEquivOfSurjective hs⟩, ?_⟩
  · intro x
    constructor
    · intro h
      apply Subtype.ext
      have := congrArg Subtype.val h
      rw [GradedRing.coe_projZeroRingHom'_apply, GradedRing.projZeroRingHom_apply] at this
      exact this
    · intro h
      apply Subtype.ext
      rw [GradedRing.coe_projZeroRingHom'_apply, GradedRing.projZeroRingHom_apply]
      exact congrArg Subtype.val h
  · letI := Module.compHom (G 0) p
    refine ⟨fun a x => rfl, ?_, ?_⟩
    · intro n m a ha x hx hnm
      by_cases hn : n = 0
      · have hx0 : x = 0 := hx (by omega)
        rw [hx0, smul_zero]
      · show p a * x = 0
        rw [hpos n (Nat.pos_of_ne_zero hn) a ha, zero_mul]
    · haveI : RingHomSurjective p := ⟨hs⟩
      let l : G 0 →ₛₗ[p] G 0 :=
        { toFun := id
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      exact l.isSemisimpleModule_iff_of_bijective Function.bijective_id
