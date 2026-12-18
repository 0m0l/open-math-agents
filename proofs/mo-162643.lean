import OMAStatements.S_mo_162643

open OMA.S_mo_162643

theorem OMA.solution : type_of% @OMA.S_mo_162643.main := by
  intro G _ _ H K _ hK _ hIso hSimple
  letI : IsSimpleGroup G := hSimple
  obtain ⟨φ, _⟩ := hIso
  have hCore : K.normalCore = ⊥ := by
    rcases Subgroup.Normal.eq_bot_or_eq_top
      (inferInstance : K.normalCore.Normal) with h | h
    · exact h
    · have hle : K.normalCore ≤ K := K.normalCore_le
      rw [h] at hle
      exact False.elim ((not_le_of_gt hK) hle)
  let e : (G ⧸ K.normalCore) ≃* G :=
    (QuotientGroup.quotientMulEquivOfEq hCore).trans QuotientGroup.quotientBot
  let q := QuotientGroup.mk' (H.subgroupOf K).normalCore
  have hq : Function.Surjective q := QuotientGroup.mk'_surjective _
  have hcard : Nat.card G ≤ Nat.card K :=
    Nat.card_le_card_of_surjective (fun k : K => e (φ (q k)))
      (e.surjective.comp (φ.surjective.comp hq))
  have hsurj : Function.Surjective (fun k : K => (k : G)) :=
    (Function.Injective.bijective_of_nat_card_le
      (f := fun k : K => (k : G)) Subtype.val_injective hcard).2
  refine hK.ne (top_unique ?_)
  intro g _
  obtain ⟨k, hk⟩ := hsurj g
  change (k : G) = g at hk
  rw [← hk]
  exact k.property
