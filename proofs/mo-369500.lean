import OMAStatements.S_mo_369500

open scoped BigOperators
open OMA.S_mo_369500 (Elementary)

namespace OMA.Mo369500

private def elementaryCongr {p : ℕ} {G H : Type} [Group G] [Group H]
    (e : G ≃* H) : Elementary p G ≃ Elementary p H :=
  e.mapSubgroup.toEquiv.subtypeEquiv fun A =>
    ⟨fun ⟨f⟩ => ⟨(e.subgroupMap A).symm.trans f⟩,
      fun ⟨f⟩ => ⟨(e.subgroupMap A).trans f⟩⟩

private noncomputable def elementaryIn {p : ℕ} {G : Type} [Group G] (H : Subgroup G) :
    Elementary p H ≃ {A : Elementary p G // A.1 ≤ H} where
  toFun A :=
    ⟨⟨A.1.map H.subtype, A.2.map fun f =>
      (A.1.equivMapOfInjective H.subtype H.subtype_injective).symm.trans f⟩,
      Subgroup.map_subtype_le A.1⟩
  invFun A := ⟨A.1.1.subgroupOf H, A.1.2.map fun f =>
    (Subgroup.subgroupOfEquivOfLe A.2).trans f⟩
  left_inv A := Subtype.ext ((Subgroup.MapSubtype.orderIso H).left_inv A.1)
  right_inv A := Subtype.ext (Subtype.ext (Subgroup.map_subgroupOf_eq_of_le A.2))

end OMA.Mo369500

open OMA.Mo369500 in
theorem OMA.solution : type_of% @OMA.S_mo_369500.main := by
  intro p _ G _ _ P
  let _ : Fintype (Elementary p G) := Fintype.ofFinite _
  rw [← Nat.card_prod, ← Nat.card_sigma]
  symm
  let swap : (Σ A : Elementary p G, {Q : Sylow p G // A.1 ≤ (Q : Subgroup G)}) ≃
      (Σ Q : Sylow p G, {A : Elementary p G // A.1 ≤ (Q : Subgroup G)}) :=
    { toFun := fun ⟨A, Q, h⟩ => ⟨Q, A, h⟩
      invFun := fun ⟨Q, A, h⟩ => ⟨A, Q, h⟩
      left_inv := fun ⟨_, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _⟩ => rfl }
  exact Nat.card_congr (swap.trans (Equiv.sigmaEquivProdOfEquiv fun Q =>
    (elementaryIn (Q : Subgroup G)).symm.trans (elementaryCongr (Q.equiv P))))
