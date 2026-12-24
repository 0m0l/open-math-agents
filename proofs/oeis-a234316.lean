import OMAStatements.S_oeis_a234316
open Finset

open OMA.S_oeis_a234316

theorem OMA.solution : type_of% @OMA.S_oeis_a234316.main := by
  intro hG n hn
  obtain ⟨p, q, hp, hq, hpq⟩ := hG n hn
  unfold row
  rw [length_sort]
  refine card_pos.mpr ?_
  by_cases hle : p ≤ q
  · refine ⟨q, mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, hq, ?_⟩⟩
    have : 2 * n - q = p := by omega
    rwa [this]
  · refine ⟨p, mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, hp, ?_⟩⟩
    have : 2 * n - p = q := by omega
    rwa [this]
