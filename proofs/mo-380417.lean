import OMAStatements.S_mo_380417
import Mathlib

/-!
The centralizer lies in the normalizer. The preimage of H under this inclusion is precisely H in the centralizer, giving injectivity on quotients.
-/

theorem OMA.solution : type_of% @OMA.S_mo_380417.main := by
  intro G _ H h C N
  have hc : H ≤ C := fun a ha b hb => h b hb a ha
  have hn : C ≤ N := Subgroup.centralizer_le_normalizer _
  have nc : (H.subgroupOf C).Normal := Subgroup.normal_subgroupOf_of_le_normalizer hn
  have nn : (H.subgroupOf N).Normal := Subgroup.normal_subgroupOf_of_le_normalizer le_rfl
  refine ⟨hc, hn, nc, nn, nc, nn, QuotientGroup.map _ _ (Subgroup.inclusion hn)
    (fun _ hx => hx), ?_⟩
  apply (injective_iff_map_eq_one _).mpr
  intro x
  induction x using QuotientGroup.induction_on with
  | _ x =>
    intro hx
    exact (QuotientGroup.eq_one_iff (N := H.subgroupOf C) x).mpr
      ((QuotientGroup.eq_one_iff (N := H.subgroupOf N) (Subgroup.inclusion hn x)).mp hx)
