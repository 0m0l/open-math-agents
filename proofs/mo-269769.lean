import OMAStatements.S_mo_269769
import Mathlib

open Pointwise in
theorem OMA.solution : type_of% @OMA.S_mo_269769.main := by
  intro E _ _ _ A B hA hB hAn hBn
  constructor
  · intro h
    obtain ⟨f, u, hu0, hu⟩ :=
      geometric_hahn_banach_point_closed (hA.sub hB).closure isClosed_closure h
    simp only [map_zero] at hu0
    have key : ∀ a ∈ A, ∀ b ∈ B, -f a + u < -f b := fun a ha b hb => by
      have := hu (a - b) (subset_closure (Set.sub_mem_sub ha hb))
      rw [map_sub] at this; linarith
    obtain ⟨b0, hb0⟩ := hBn
    obtain ⟨a0, ha0⟩ := hAn
    have hbdd : BddAbove ((fun a => -f a) '' A) :=
      ⟨-f b0 - u, by rintro _ ⟨a, ha, rfl⟩; linarith [key a ha b0 hb0]⟩
    refine ⟨-f, sSup ((fun a => -f a) '' A), u, ?_, hu0,
      fun a ha => le_csSup hbdd ⟨a, ha, rfl⟩, fun b hb => ?_⟩
    · intro hf
      have := key a0 ha0 b0 hb0
      rw [neg_eq_zero] at hf
      rw [hf] at this
      simp at this; linarith
    · have : sSup ((fun a => -f a) '' A) ≤ -f b - u :=
        csSup_le ⟨_, ⟨a0, ha0, rfl⟩⟩ (by rintro _ ⟨a, ha, rfl⟩; linarith [key a ha b hb])
      simp only [ContinuousLinearMap.neg_apply]; linarith
  · rintro ⟨f, c, ε, _, hε, hA', hB'⟩ h0
    have hsub : closure (A - B) ⊆ {z | f z ≤ -ε} :=
      closure_minimal (by
        rintro _ ⟨a, ha, b, hb, rfl⟩
        simp only [Set.mem_setOf_eq, map_sub]; linarith [hA' a ha, hB' b hb])
        (isClosed_le f.continuous continuous_const)
    have := hsub h0
    simp only [Set.mem_setOf_eq, map_zero] at this; linarith
