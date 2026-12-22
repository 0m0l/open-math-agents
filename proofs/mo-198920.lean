import OMAStatements.S_mo_198920
import Mathlib

-- Problem: mo-198920
-- Upstream: https://mathoverflow.net/questions/198920
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_198920

theorem OMA.solution : type_of% @OMA.S_mo_198920.main := by
  have fast (A B C : Type) [Group A] [Group B] [Group C] [Subsingleton C]
      (α : A →* B) (β : B →* C) : IsFast α β ↔ ∀ a, α a = 1 := by
    constructor
    · intro h a
      change a ∈ α.ker
      rw [← show (β.comp α).ker = α.ker from h]
      exact MonoidHom.mem_ker.mpr (Subsingleton.elim _ _)
    · intro h
      unfold IsFast
      ext a
      exact iff_of_true (MonoidHom.mem_ker.mpr (Subsingleton.elim _ _))
        (MonoidHom.mem_ker.mpr (h a))
  refine ⟨fast, ?_, ?_⟩
  · intro A B C _ _ _ _ α β
    unfold IsSlow
    constructor
    · intro h b
      have hb : β b ∈ β.range := ⟨b, rfl⟩
      rw [← h] at hb
      obtain ⟨a, ha⟩ := hb
      rw [← ha, Subsingleton.elim a 1, map_one]
    · intro h
      apply le_antisymm
      · rintro _ ⟨a, rfl⟩
        exact ⟨α a, rfl⟩
      · rintro _ ⟨b, rfl⟩
        exact ⟨1, by rw [map_one, h b]⟩
  · let G := Equiv.Perm (Fin 3)
    let f : G →* Abelianization G := Abelianization.of
    refine ⟨f.ker, G, inferInstance, inferInstance, f.ker.subtype, ?_, ?_⟩
    · apply (fast _ _ _ _ _).mpr
      have he : Abelianization.map f.ker.subtype = 1 := by
        apply Abelianization.hom_ext
        ext x
        rw [MonoidHom.comp_apply, Abelianization.map_of]
        exact x.property
      rw [he]
      exact fun _ => rfl
    · intro h
      let x : G := Equiv.swap 0 1
      let y : G := Equiv.swap 1 2
      have hm : x * y * (y * x)⁻¹ ∈ f.ker := by
        rw [MonoidHom.mem_ker, map_mul, map_inv, map_mul, map_mul, mul_comm (f x),
          mul_inv_cancel]
      have he : x * y * (y * x)⁻¹ = 1 := (fast _ _ _ _ _).mp h ⟨_, hm⟩
      have hn := mul_inv_eq_one.mp he
      have bad : (x * y) (0 : Fin 3) = (y * x) (0 : Fin 3) := congrArg (fun p : G => p 0) hn
      revert bad
      decide
