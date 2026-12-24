import OMAStatements.S_mo_208746
import Mathlib

open OMA.S_mo_208746 in
theorem OMA.solution : type_of% @OMA.S_mo_208746.main := by
  intro G _ _ d hd
  constructor
  · rintro ⟨E, _, _, π, -, -, k, hk, ρ, g, v, hv⟩
    have hk0 : k ≠ 0 := by
      rintro rfl
      exact hv (Subsingleton.elim _ _)
    omega
  · intro hd1
    let χ : G × Equiv.Perm (Fin 3) →* ℂ :=
      (Units.coeHom ℂ).comp ((Units.map (Int.castRingHom ℂ).toMonoidHom).comp
        ((Equiv.Perm.sign).comp (MonoidHom.snd _ _)))
    let ρ : Representation ℂ (G × Equiv.Perm (Fin 3)) (Fin 1 → ℂ) :=
      (Algebra.lsmul ℂ ℂ (Fin 1 → ℂ)).toRingHom.toMonoidHom.comp χ
    refine ⟨G × Equiv.Perm (Fin 3), inferInstance, inferInstance, MonoidHom.fst _ _,
      fun g => ⟨(g, 1), rfl⟩, ?_, 1, hd1, ρ, ((1 : G), Equiv.swap 0 1), fun _ => 1, ?_⟩
    · intro h
      have hmem : ((1 : G), Equiv.swap (0 : Fin 3) 1) ∈ (MonoidHom.fst G (Equiv.Perm (Fin 3))).ker := by
        rw [MonoidHom.mem_ker]
        rfl
      have hc := Subgroup.mem_center_iff.mp (h hmem) ((1 : G), Equiv.swap (1 : Fin 3) 2)
      have h2 := congrArg Prod.snd hc
      simp only [Prod.snd_mul] at h2
      revert h2
      decide
    · intro h
      have h0 := congrFun h 0
      simp [ρ, χ] at h0
      norm_num at h0
