import OMAStatements.S_mo_215773
import Mathlib
open OMA.S_mo_215773 Finset
private lemma onehot {α : Type*} [Fintype α] [DecidableEq α] (z : α → ℤ) (h : ∀ t, 0 ≤ z t ∧ z t ≤ 1) (hs : ∑ t, z t = 1) : ∃ s, ∀ t, z t = if s = t then 1 else 0 := by
  have he : ∃ s, z s ≠ 0 := by
    by_contra! H
    simp_all
  obtain ⟨s,hz⟩ := he
  refine ⟨s, fun t => ?_⟩
  split_ifs with ht
  · grind
  · have hh : ({s,t} : Finset α) ⊆ univ := subset_univ _
    have H := sum_le_sum_of_subset_of_nonneg (f := z) hh (fun i _ _ => (h i).1)
    grind

theorem OMA.solution : type_of% @OMA.S_mo_215773.main := by
  intro n hn a b rhs X Y
  constructor
  · rintro ⟨s,hs⟩
    choose k hk using hs
    refine ⟨fun i t => if s i = t then 1 else 0, fun i j t u => if s i = t then (if s j = u then 1 else 0) else 0, k, ?_, ?_, ?_, ?_⟩
    · grind
    · simp
    · grind
    · simp_all
  · rintro ⟨z,w,k,hz,hs,hw,hk⟩
    choose s h using fun i => onehot (z i) (hz i) (hs i)
    have W (i j : Fin n) (t : C i) (u : C j) : w i j t u = if s i = t then (if s j = u then 1 else 0) else 0 := by grind
    refine ⟨s, fun i => ⟨k i, ?_⟩⟩
    simp_all
