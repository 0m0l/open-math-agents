import OMAStatements.S_oeis_a397307
import Mathlib

open OMA.S_oeis_a397307 in
theorem OMA.solution : type_of% @OMA.S_oeis_a397307.main := by
  intro n _
  classical
  unfold a exponents primeRepresentations
  apply Finset.card_bij (fun k _ => n - 2 ^ k)
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢
    obtain ⟨hk1, hk2, hp⟩ := hk
    have := hp.pos
    exact ⟨Nat.sub_lt_succ _ _, hp, k, hk1, hk2, by omega⟩
  · intro k1 hk1 k2 hk2 h
    simp only [Finset.mem_filter, Finset.mem_range] at hk1 hk2
    have := hk1.2.2.pos
    have := hk2.2.2.pos
    exact Nat.pow_right_injective le_rfl (by omega : 2 ^ k1 = 2 ^ k2)
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_range] at hp
    obtain ⟨_, hp, k, hk, hk1, hpk⟩ := hp
    refine ⟨k, ?_, by omega⟩
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨hk, hk1, by rwa [show n - 2 ^ k = p by omega]⟩
