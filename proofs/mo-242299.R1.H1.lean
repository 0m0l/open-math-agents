import OMAReductions.R_mo_242299_R1
import Mathlib

namespace MO242299Normal

theorem corr (G : Type) [Group G] [Finite G] (H : Subgroup G) (hH : H.Normal) :
    ∃ (Γ : Type) (_ : Group Γ), Nat.card Γ = H.index ∧
      Nat.card {K : Subgroup G // H ≤ K} ≤ Nat.card (Subgroup Γ) := by
  have hN : H.Normal := hH
  refine ⟨G ⧸ H, inferInstance, rfl, ?_⟩
  apply Nat.card_le_card_of_injective
    (fun K : {K : Subgroup G // H ≤ K} => K.1.map (QuotientGroup.mk' H))
  intro K L h
  apply Subtype.ext
  have h2 := congrArg (Subgroup.comap (QuotientGroup.mk' H)) h
  simp only [Subgroup.comap_map_eq, QuotientGroup.ker_mk'] at h2
  rwa [sup_eq_left.mpr K.2, sup_eq_left.mpr L.2] at h2

end MO242299Normal

open MO242299Normal in
theorem OMA.solution : OMA.R_mo_242299_R1.H1 := by
  exact fun G _ _ H hH => corr G H hH
