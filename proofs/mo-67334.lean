import OMAStatements.S_mo_67334
import Mathlib

open OMA.S_mo_67334 Finset

private lemma twice (F : Finset (Finset ℕ)) (hs : ∀ b ∈ F, b.card = 5 ∧ b ⊆ V) (hc : CoversPairs F) (x : ℕ) (hx : x ∈ V) : 2 ≤ (F.filter (x ∈ ·)).card := by
  by_contra! h
  have hu := Finset.card_le_one.mp (show (F.filter (x ∈ ·)).card ≤ 1 by omega)
  obtain ⟨z,hz,hne⟩ : ∃ z ∈ V, x ≠ z := by
    by_cases he : x = 1
    · exact ⟨2, by decide, by omega⟩
    · exact ⟨1, by decide, he⟩
  obtain ⟨b,hb,xb,_⟩ := hc x hx z hz hne
  have sub : V ⊆ b := by
    intro y hy
    by_cases e : x = y
    · simpa [← e] using xb
    obtain ⟨c,hc',xc,yc⟩ := hc x hx y hy e
    obtain rfl := hu c (mem_filter.mpr ⟨hc',xc⟩) b (mem_filter.mpr ⟨hb,xb⟩)
    exact yc
  have := card_le_card sub
  have hv : V.card = 8 := by decide
  have := (hs b hb).1
  omega

theorem OMA.solution : type_of% @OMA.S_mo_67334.main := by
  refine ⟨by decide, by unfold CoversPairs; decide, ?_, by unfold CoversPairs; decide⟩
  intro F hs hc
  have H := sum_le_sum (fun x hx => twice F hs hc x hx)
  simp only [card_filter] at H
  rw [sum_comm] at H
  have E : (∑ b ∈ F, ∑ x ∈ V, if x ∈ b then 1 else 0) = F.card * 5 := by
    calc
      _ = ∑ b ∈ F, 5 := by
        apply sum_congr rfl
        intro b hb
        rw [← card_filter, filter_mem_eq_inter, inter_eq_right.mpr (hs b hb).2, (hs b hb).1]
      _ = _ := by simp
  rw [E] at H
  have hv : V.card = 8 := by decide
  simp [hv] at H
  omega
