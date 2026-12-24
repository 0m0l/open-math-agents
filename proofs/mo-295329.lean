import OMAStatements.S_mo_295329
import Mathlib.GroupTheory.GroupAction.Blocks

open OMA.S_mo_295329
open scoped Pointwise

theorem OMA.solution : type_of% @OMA.S_mo_295329.main := by
  intro G Ω _ _ _ _ _ B hB h
  have hcoe (g : G) : (↑(B.image (g • ·)) : Set Ω) = g • (B : Set Ω) := by
    rw [Finset.coe_image]
    rfl
  have hblock : MulAction.IsBlock G (B : Set Ω) := by
    apply MulAction.isBlock_iff_smul_eq_or_disjoint.mpr
    intro g
    simpa only [← hcoe g, Finset.coe_inj, Finset.disjoint_coe] using h g
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x
    obtain ⟨b, hb⟩ := hB
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G b x
    exact ⟨g, Finset.mem_image.mpr ⟨b, hb, hg⟩⟩
  · intro g k
    apply or_iff_not_imp_left.mpr
    intro hne
    apply Finset.disjoint_coe.mp
    rw [hcoe, hcoe]
    apply hblock
    intro heq
    exact hne (Finset.coe_injective ((hcoe g).trans (heq.trans (hcoe k).symm)))
  · intro g
    exact Finset.card_image_of_injective B (MulAction.injective g)
  · simpa only [Set.ncard_coe_finset, Nat.card_eq_fintype_card] using
      hblock.ncard_dvd_card (Finset.coe_nonempty.mpr hB)
