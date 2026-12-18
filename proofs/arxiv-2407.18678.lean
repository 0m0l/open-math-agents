import OMAStatements.S_arxiv_2407_18678
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2407_18678.main := by
  intro a r ha hr
  classical
  have hex : ∃ s : ℕ, 4 * r < ((s : ℤ) + 1) ^ 2 * (4 * a - 1) := by
    refine ⟨(4 * r).toNat, ?_⟩
    have h1 := Int.self_le_toNat (4 * r)
    have h2 : (0 : ℤ) ≤ ((4 * r).toNat : ℤ) := Int.natCast_nonneg _
    nlinarith
  set s := Nat.find hex with hsdef
  have hs : 4 * r < ((s : ℤ) + 1) ^ 2 * (4 * a - 1) := Nat.find_spec hex
  have hs_ge : 8 * a - 1 ≤ (s : ℤ) := by
    by_contra h
    push_neg at h
    have h0 : (0 : ℤ) ≤ (s : ℤ) := Int.natCast_nonneg _
    have h3 : ((s : ℤ) + 1) ^ 2 ≤ (8 * a - 1) ^ 2 := by nlinarith
    nlinarith
  have hs_pos : 0 < s := by
    have : (0 : ℤ) < (s : ℤ) := by linarith
    exact_mod_cast this
  obtain ⟨t, ht⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
  have hmin : ¬ (4 * r < ((t : ℤ) + 1) ^ 2 * (4 * a - 1)) := Nat.find_min hex (by omega)
  push_neg at hmin
  have hst : ((t : ℤ) + 1) = (s : ℤ) := by rw [ht]; push_cast; ring
  rw [hst] at hmin
  refine ⟨s, hs_pos, ?_, ?_⟩
  · nlinarith
  · nlinarith
