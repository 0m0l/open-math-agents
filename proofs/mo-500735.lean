import OMAStatements.S_mo_500735
import Mathlib
open Finset

open OMA.S_mo_500735

theorem OMA.solution : type_of% @OMA.S_mo_500735.main := by
  classical
  intro G _ _ k hk
  unfold chowlaSize
  rw [Finset.le_sup_iff (show (⊥ : ℕ) < k from hk)]
  constructor
  · rintro ⟨s, _, h⟩
    split_ifs at h with hs
    · apply h.trans
      apply card_le_card
      intro x hx
      exact mem_filter.mpr ⟨mem_univ _, lt_of_le_of_lt h (hs.2 x hx)⟩
    · omega
  · intro h
    obtain ⟨s, hs, hc⟩ := exists_subset_card_eq h
    have hgood : Chowla s := ⟨card_pos.mp (hc ▸ hk), fun x hx => by
      rw [hc]
      exact (mem_filter.mp (hs hx)).2⟩
    exact ⟨s, mem_univ _, by simp [hgood, hc]⟩

