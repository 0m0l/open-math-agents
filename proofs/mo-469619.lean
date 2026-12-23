import OMAStatements.S_mo_469619

open OMA.S_mo_469619
open CategoryTheory
open scoped MonoidalCategory

theorem OMA.solution : type_of% @OMA.S_mo_469619.main := by
  intro B _ _ _ _ T h
  obtain ⟨_, F, m, e, hb⟩ := h
  letI : F.Monoidal := m
  letI : F.IsEquivalence := e
  let X : Parity := ⟨1⟩
  have hh := hb X X
  have he : (β_ X X).hom = 𝟙 (X ⊗ X) := by
    apply F.map_injective
    rw [F.map_id]
    apply (cancel_epi (Functor.LaxMonoidal.μ F X X)).mp
    simpa using hh
  have hv := congrArg (fun f : ParityHom (X ⊗ X) (X ⊗ X) => f.value) he
  change (1 : ZMod 2) * 1 = 0 at hv
  exact (by decide : (1 : ZMod 2) * 1 ≠ 0) hv
