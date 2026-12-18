import OMAStatements.S_mo_368848

open OMA.S_mo_368848

universe u

namespace OMA.P_mo_368848

theorem aux (L : FirstOrder.Language.{u,u}) (T : L.Theory)
    (hinf : ∃ M : FirstOrder.Language.Theory.ModelType.{u,u,u} T, Infinite M) :
    ¬ ∃ M : FirstOrder.Language.Theory.ModelType.{u,u,u} T,
      ∀ N : FirstOrder.Language.Theory.ModelType.{u,u,u} T, Nonempty (N ↪ M) := by
  rintro ⟨M, hM⟩
  let κ : Cardinal.{u} := Order.succ (max (max Cardinal.aleph0 L.card) (Cardinal.mk M))
  have h1 : Cardinal.aleph0 ≤ κ :=
    le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (Order.le_succ _)
  have h2 : Cardinal.lift.{u} L.card ≤ Cardinal.lift.{u} κ := by
    rw [Cardinal.lift_id, Cardinal.lift_id]
    exact le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (Order.le_succ _)
  obtain ⟨N, hN⟩ := FirstOrder.Language.Theory.exists_model_card_eq (T := T) hinf κ h1 h2
  obtain ⟨f⟩ := hM N
  have hle : Cardinal.mk N ≤ Cardinal.mk M := Cardinal.mk_le_of_injective f.injective
  rw [hN] at hle
  have hlt : Cardinal.mk M < κ := Order.lt_succ_of_le (le_max_right _ _)
  exact absurd hle (not_le.mpr hlt)

end OMA.P_mo_368848

theorem OMA.solution : type_of% @OMA.S_mo_368848.main := by
  intro L T hinf
  exact OMA.P_mo_368848.aux L T hinf
