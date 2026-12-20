import OMAReductions.R_mo_260431_R1
import Mathlib.Tactic.Linarith

open OMA.S_mo_260431 Set

/-!
Agent: codex
Model: gpt-6.2-astra
-/

theorem OMA.solution : OMA.R_mo_260431_R1.H1 := by
  classical
  let P : Finset ℝ := {0, 1 / 2, 1}
  refine ⟨P, ?_, ?_, ?_⟩
  · dsimp [P]
    norm_num
  · intro x hx
    simp only [P, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> norm_num
  · intro Q hQ
    have hsub (x : ℝ) (hx : x ∈ Q) : x = 0 ∨ x = 1 / 2 ∨ x = 1 := by
      simpa only [P, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] using hQ hx
    have build (s : Set ℝ) (hs : s ∈ D)
        (h0 : (0 : ℝ) ∈ s ↔ 0 ∈ Q)
        (hm : (1 / 2 : ℝ) ∈ s ↔ 1 / 2 ∈ Q)
        (h1 : (1 : ℝ) ∈ s ↔ 1 ∈ Q) : ∃ s ∈ D, s ∩ (P : Set ℝ) = Q := by
      refine ⟨s, hs, ?_⟩
      ext x
      constructor
      · intro hx
        have hxP : x = 0 ∨ x = 1 / 2 ∨ x = 1 := by
          simpa only [P, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] using hx.2
        rcases hxP with rfl | rfl | rfl
        · exact h0.mp hx.1
        · exact hm.mp hx.1
        · exact h1.mp hx.1
      · intro hx
        refine ⟨?_, hQ hx⟩
        rcases hsub x hx with rfl | rfl | rfl
        · exact h0.mpr hx
        · exact hm.mpr hx
        · exact h1.mpr hx
    have icc (a b : ℝ) (ha : 0 ≤ a) (hb : b ≤ 1) : Icc a b ∈ D :=
      ⟨fun _ hx => ⟨ha.trans hx.1, hx.2.trans hb⟩, Or.inl ordConnected_Icc⟩
    have single (a : ℝ) (ha : 0 ≤ a) (hb : a ≤ 1) : ({a} : Set ℝ) ∈ D :=
      ⟨by simpa using (show a ∈ Icc (0 : ℝ) 1 from ⟨ha, hb⟩),
        Or.inl ordConnected_singleton⟩
    have gap : (Icc (0 : ℝ) 1 \ {1 / 2}) ∈ D := by
      refine ⟨sdiff_subset, Or.inr ?_⟩
      have he : Icc (0 : ℝ) 1 \ (Icc 0 1 \ {1 / 2}) = {1 / 2} := by
        ext x
        simp only [mem_sdiff, mem_Icc, mem_singleton_iff]
        constructor
        · intro hx
          by_contra hn
          exact hx.2 ⟨hx.1, hn⟩
        · intro hx
          subst x
          norm_num
      rw [he]
      exact ordConnected_singleton
    simp only [one_div] at *
    by_cases h0 : (0 : ℝ) ∈ Q <;>
      by_cases hm : ((2 : ℝ)⁻¹) ∈ Q <;>
      by_cases h1 : (1 : ℝ) ∈ Q
    · apply build (Icc 0 1) (icc 0 1 (by norm_num) (by norm_num)) <;>
        simp [mem_Icc, mem_sdiff, mem_singleton_iff, h0, hm, h1, one_div] <;> norm_num <;> linarith
    · apply build (Icc 0 (1 / 2)) (icc _ _ (by norm_num) (by norm_num)) <;>
        simp [mem_Icc, mem_sdiff, mem_singleton_iff, h0, hm, h1, one_div] <;> norm_num <;> linarith
    · apply build _ gap <;> simp [mem_Icc, mem_sdiff, mem_singleton_iff, h0, hm, h1, one_div] <;> norm_num <;> linarith
    · apply build {0} (single 0 (by norm_num) (by norm_num)) <;>
        simp [mem_Icc, mem_sdiff, mem_singleton_iff, h0, hm, h1, one_div] <;> norm_num <;> linarith
    · apply build (Icc (1 / 2) 1) (icc _ _ (by norm_num) (by norm_num)) <;>
        simp [mem_Icc, mem_sdiff, mem_singleton_iff, h0, hm, h1, one_div] <;> norm_num <;> linarith
    · apply build {1 / 2} (single _ (by norm_num) (by norm_num)) <;>
        simp [mem_Icc, mem_sdiff, mem_singleton_iff, h0, hm, h1, one_div] <;> norm_num <;> linarith
    · apply build {1} (single 1 (by norm_num) (by norm_num)) <;>
        simp [mem_Icc, mem_sdiff, mem_singleton_iff, h0, hm, h1, one_div] <;> norm_num <;> linarith
    · have he : (∅ : Set ℝ) ∈ D :=
        ⟨empty_subset _, Or.inl ordConnected_empty⟩
      apply build ∅ he <;> simp [mem_Icc, mem_sdiff, mem_singleton_iff, h0, hm, h1, one_div] <;> norm_num <;> linarith
