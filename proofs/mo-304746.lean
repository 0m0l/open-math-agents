import OMAStatements.S_mo_304746
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_304746.main := by
  refine ⟨fun K A _ _ _ B E F G _ _ _ _ _ _ _ _ _ _ _ _ => ⟨?_, ?_, ?_⟩, fun K _ => ?_⟩
  · intro f b x
    simp
  · intro b x; simp
  · intro f g hf hg b x
    simp [hf b x, hg b]
  · let swap12 : (K × K × K) →ₗ[K] (K × K × K) :=
      { toFun := fun x => (x.2.1, x.1, x.2.2)
        map_add' := by intro x y; rfl
        map_smul' := by intro c x; rfl }
    let swap13 : (K × K × K) →ₗ[K] (K × K × K) :=
      { toFun := fun x => (x.2.2, x.2.1, x.1)
        map_add' := by intro x y; rfl
        map_smul' := by intro c x; rfl }
    refine ⟨AlgHom.equalizer (AlgHom.fst K K (K × K)) ((AlgHom.fst K K K).comp (AlgHom.snd K K (K × K))), ⟨swap12, ?_, ?_⟩, ⟨swap13, ?_⟩⟩
    · rintro ⟨b, hb⟩ x
      rw [AlgHom.mem_equalizer] at hb
      obtain ⟨b1, b2, b3⟩ := b
      obtain ⟨x1, x2, x3⟩ := x
      change b1 = b2 at hb
      subst hb
      simp [swap12]
    · intro h
      have := congrArg Prod.fst (h (1, 0, 0) (0, 1, 0))
      simp [swap12] at this
    · intro h
      have := congrArg Prod.fst (h ⟨(1, 1, 0), by simp [AlgHom.mem_equalizer]⟩ (0, 0, 1))
      simp [swap13] at this
