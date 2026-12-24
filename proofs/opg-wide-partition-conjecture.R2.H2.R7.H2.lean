import OMAReductions.R_opg_wide_partition_conjecture_R2_H2_R7
import Mathlib

-- Credit: @longvvy

open OMA.S_opg_wide_partition_conjecture

theorem OMA.solution : OMA.R_opg_wide_partition_conjecture_R2_H2_R7.H2 := by
  intro n lam a ha2 hcount _hsimple hsmall hw
  rcases hsmall with ⟨b, hb_mem, hba⟩
  have hb_pos : 0 < b := lam.parts_pos hb_mem
  have ha_eq : a = 2 := by omega
  have hb_eq : b = 1 := by omega
  subst ha_eq
  subst hb_eq
  exfalso
  let μ : Multiset ℕ := {2, 2, 1}
  have hμ_le : μ ≤ lam.parts := by
    rw [Multiset.le_iff_count]
    intro x
    have h1 : 1 ≤ lam.parts.count 1 := Multiset.count_pos.mpr hb_mem
    by_cases hx2 : x = 2
    · subst hx2
      have hc : μ.count 2 = 2 := by decide
      omega
    · by_cases hx1 : x = 1
      · subst hx1
        have hc : μ.count 1 = 1 := by decide
        omega
      · have hc : μ.count x = 0 := by
          simp [μ, hx1, hx2]
        omega
  have hdom : ((conjugate μ).take 1).sum ≤ ((sortedParts μ).take 1).sum := hw μ hμ_le 1
  have hconj : ((conjugate μ).take 1).sum = 3 := by decide
  have hsort : ((sortedParts μ).take 1).sum ≤ 2 := by
    rcases h : sortedParts μ with _ | ⟨x, t⟩
    · simp
    · have hx : x ∈ μ := by
        have hx' : x ∈ sortedParts μ := by rw [h]; simp
        rwa [sortedParts, Multiset.mem_sort] at hx'
      simp only [List.take_succ_cons, List.take_zero, List.sum_cons, List.sum_nil, add_zero]
      have hxle : x ≤ 2 := by
        dsimp only [μ] at hx
        simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hx
        omega
      exact hxle
  omega
