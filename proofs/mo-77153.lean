import OMAStatements.S_mo_77153
import Mathlib
-- Credit: @pankajarm


theorem zmod4_unit3 : IsUnit (3 : ZMod 4) := ⟨⟨3, 3, by decide, by decide⟩, rfl⟩

instance zmod4Local : IsLocalRing (ZMod 4) := by
  have : Fact (1 < 4) := ⟨by norm_num⟩
  apply IsLocalRing.of_isUnit_or_isUnit_one_sub_self
  intro a
  fin_cases a
  · right; exact (show (1 : ZMod 4) - 0 = 1 by decide) ▸ isUnit_one
  · left; exact isUnit_one
  · right; exact (show (3 : ZMod 4) = 1 - 2 by decide) ▸ zmod4_unit3
  · left; exact zmod4_unit3

instance zmod4Hens : HenselianLocalRing (ZMod 4) where
  is_henselian f hf a₀ h₁ h₂ :=
    HenselianRing.is_henselian (R := ZMod 4) (I := IsLocalRing.maximalIdeal (ZMod 4)) f hf a₀ h₁
      (h₂.map _)

theorem zmod4_two_ne : (2 : ZMod 4) ≠ 0 := by decide

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_77153.main) := by
  intro h
  obtain ⟨s, -⟩ := h (ZMod 4) (ZMod 4)
  have h2 : (2 : ZMod 4) ∈ nilradical (ZMod 4) := mem_nilradical.mpr ⟨2, by decide⟩
  have : (Ideal.Quotient.mk (nilradical (ZMod 4)) 2) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr h2
  have e := congrArg s this
  rw [map_ofNat, map_ofNat, map_zero] at e
  exact zmod4_two_ne e
