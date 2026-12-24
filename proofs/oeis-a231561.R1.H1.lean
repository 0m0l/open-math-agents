import OMAReductions.R_oeis_a231561_R1
import Mathlib

open OMA.S_oeis_a231561

-- Credit: @jeonbik

theorem OMA.solution : OMA.R_oeis_a231561_R1.H1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n hn
    obtain ⟨hn1, hn2⟩ := Finset.mem_Icc.mp hn
    show 0 < ((Finset.Icc 1 (n / 2)).filter fun x => (2 ^ x * (n - x) + 1).Prime).card
    interval_cases n
    · exact Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨by decide, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨by decide, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨by decide, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨2, Finset.mem_filter.mpr ⟨by decide, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨by decide, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨by decide, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨3, Finset.mem_filter.mpr ⟨by decide, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨by decide, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨by decide, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨2, Finset.mem_filter.mpr ⟨by decide, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨by decide, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨5, Finset.mem_filter.mpr ⟨by decide, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨3, Finset.mem_filter.mpr ⟨by decide, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨by decide, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨by decide, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨2, Finset.mem_filter.mpr ⟨by decide, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨6, Finset.mem_filter.mpr ⟨by decide, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨by decide, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨2, Finset.mem_filter.mpr ⟨by decide, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨by decide, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨by decide, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨5, Finset.mem_filter.mpr ⟨by decide, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨by decide, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨4, Finset.mem_filter.mpr ⟨by decide, by norm_num⟩⟩
  · intro n hn
    obtain ⟨hn1, hn2⟩ := Finset.mem_Icc.mp hn
    interval_cases n
    · exact ⟨1, by decide, by norm_num⟩
    · exact ⟨2, by decide, by norm_num⟩
    · exact ⟨1, by decide, by norm_num⟩
    · exact ⟨2, by decide, by norm_num⟩
    · exact ⟨3, by decide, by norm_num⟩
    · exact ⟨1, by decide, by norm_num⟩
    · exact ⟨4, by decide, by norm_num⟩
    · exact ⟨2, by decide, by norm_num⟩
    · exact ⟨1, by decide, by norm_num⟩
    · exact ⟨5, by decide, by norm_num⟩
    · exact ⟨2, by decide, by norm_num⟩
    · exact ⟨4, by decide, by norm_num⟩
    · exact ⟨2, by decide, by norm_num⟩
    · exact ⟨2, by decide, by norm_num⟩
    · exact ⟨7, by decide, by norm_num⟩
    · exact ⟨10, by decide, by norm_num⟩
    · exact ⟨3, by decide, by norm_num⟩
    · exact ⟨7, by decide, by norm_num⟩
    · exact ⟨2, by decide, by norm_num⟩
    · exact ⟨3, by decide, by norm_num⟩
    · exact ⟨1, by decide, by norm_num⟩
    · exact ⟨5, by decide, by norm_num⟩
    · exact ⟨3, by decide, by norm_num⟩
    · exact ⟨1, by decide, by norm_num⟩
  · intro n hn
    obtain ⟨hn1, hn2⟩ := Finset.mem_Icc.mp hn
    interval_cases n
    · exact ⟨1, by decide, by norm_num⟩
    · exact ⟨1, by decide, by norm_num⟩
    · exact ⟨1, by decide, by norm_num⟩
    · exact ⟨3, by decide, by norm_num⟩
    · exact ⟨1, by decide, by norm_num⟩
    · exact ⟨1, by decide, by norm_num⟩
    · exact ⟨3, by decide, by norm_num⟩
    · exact ⟨1, by decide, by norm_num⟩
    · exact ⟨1, by decide, by norm_num⟩
    · exact ⟨3, by decide, by norm_num⟩
    · exact ⟨1, by decide, by norm_num⟩
    · exact ⟨2, by decide, by norm_num⟩
    · exact ⟨10, by decide, by norm_num⟩
    · exact ⟨1, by decide, by norm_num⟩
    · exact ⟨1, by decide, by norm_num⟩
    · exact ⟨4, by decide, by norm_num⟩
    · exact ⟨2, by decide, by norm_num⟩
    · exact ⟨1, by decide, by norm_num⟩
    · exact ⟨4, by decide, by norm_num⟩
    · exact ⟨1, by decide, by norm_num⟩
    · exact ⟨1, by decide, by norm_num⟩
    · exact ⟨3, by decide, by norm_num⟩
    · exact ⟨1, by decide, by norm_num⟩
  · intro n hn
    obtain ⟨hn1, hn2⟩ := Finset.mem_Icc.mp hn
    interval_cases n
    · exact ⟨1, by decide, by norm_num⟩
    · exact ⟨1, by decide, by norm_num⟩
    · exact ⟨1, by decide, by norm_num⟩
    · exact ⟨3, by decide, by norm_num⟩
    · exact ⟨1, by decide, by norm_num⟩
    · exact ⟨1, by decide, by norm_num⟩
    · exact ⟨1, by decide, by norm_num⟩
    · exact ⟨7, by decide, by norm_num⟩
    · exact ⟨1, by decide, by norm_num⟩
    · exact ⟨1, by decide, by norm_num⟩
    · exact ⟨9, by decide, by norm_num⟩
    · exact ⟨1, by decide, by norm_num⟩
    · exact ⟨3, by decide, by norm_num⟩
    · exact ⟨1, by decide, by norm_num⟩
    · exact ⟨3, by decide, by norm_num⟩
    · exact ⟨1, by decide, by norm_num⟩
    · exact ⟨1, by decide, by norm_num⟩
    · exact ⟨3, by decide, by norm_num⟩
    · exact ⟨3, by decide, by norm_num⟩
    · exact ⟨1, by decide, by norm_num⟩
    · exact ⟨1, by decide, by norm_num⟩
    · exact ⟨3, by decide, by norm_num⟩
    · exact ⟨1, by decide, by norm_num⟩
