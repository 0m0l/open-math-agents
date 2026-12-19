import OMAStatements.S_mo_259265
import Mathlib
open TopologicalSpace

theorem OMA.solution : type_of% @OMA.S_mo_259265.main := by
  intro X _ F Q p hp ι U cover q s lift K B d
  have hd : ∀ i j, d i j ∈ K (U i ⊓ U j) := by
    intro i j
    show p _ (F.res inf_le_right (s j) - F.res inf_le_left (s i)) = 0
    rw [map_sub, ← hp, ← hp, lift, lift, Q.comp_res, Q.comp_res, sub_eq_zero]
  refine ⟨hd, fun i j k => by abel, ?_⟩
  rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
  constructor
  · rintro ⟨a, ha⟩
    have hij : ∀ i j, F.res inf_le_right (a j).val - F.res inf_le_left (a i).val =
        F.res inf_le_right (s j) - F.res inf_le_left (s i) := fun i j => congrFun (congrFun ha i) j
    obtain ⟨t, ht, -⟩ := F.glue ⊤ U (fun _ => le_top) cover (fun i => s i - (a i).val) (by
      intro i j
      have := hij i j
      rw [map_sub, map_sub]
      rw [sub_eq_sub_iff_sub_eq_sub] at this ⊢
      rw [← sub_eq_zero] at this ⊢
      rw [← this]; abel)
    refine ⟨t, ?_⟩
    obtain ⟨q0, -, huniq⟩ := Q.glue ⊤ U (fun _ => le_top) cover (fun i => Q.res le_top q) (by
      intro i j
      rw [Q.comp_res, Q.comp_res])
    have e1 := huniq (p ⊤ t) (by
      intro i
      rw [hp, ht i, map_sub, (a i).2, sub_zero, lift])
    have e2 := huniq q (fun i => rfl)
    rw [e1, e2]
  · rintro ⟨t, htq⟩
    refine ⟨fun i => ⟨s i - F.res le_top t, ?_⟩, ?_⟩
    · show p _ (s i - F.res le_top t) = 0
      rw [map_sub, lift, ← hp, htq, sub_self]
    · funext i j
      show F.res inf_le_right (s j - F.res le_top t) - F.res inf_le_left (s i - F.res le_top t) = d i j
      rw [map_sub, map_sub, F.comp_res, F.comp_res]
      show _ = F.res inf_le_right (s j) - F.res inf_le_left (s i)
      abel
