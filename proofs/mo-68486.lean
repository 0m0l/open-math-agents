import OMAStatements.S_mo_68486
open Finset List

open OMA.S_mo_68486

theorem OMA.solution : type_of% @OMA.S_mo_68486.main := by
  intro b base k
  induction k with
  | zero =>
    intro ps
    by_cases h : base.Pairwise compatible <;> simp [search, h, rows, length_eq_zero_iff] <;> aesop
  | succ k ih =>
    intro ps
    have append_rows (qs : List (Perm b)) (p : Perm b) :
        rows base (qs ++ [p]) = rows base qs ++ block base p := by
      simp [rows, append_assoc]
    simp only [search, mem_biUnion, mem_image, Finset.mem_filter, Finset.mem_univ, true_and, ih]
    constructor
    · rintro ⟨qs, ⟨hlen, hprev⟩, p, hp, rfl⟩
      exact ⟨by simp [hlen], by rw [append_rows, pairwise_append]; exact ⟨hprev, hp⟩⟩
    · rintro ⟨hlen, hvalid⟩
      induction ps using reverseRecOn with
      | nil => simp at hlen
      | append_singleton qs p _ =>
        rw [append_rows, pairwise_append] at hvalid
        exact ⟨qs, ⟨by simpa using hlen, hvalid.1⟩, p, hvalid.2, rfl⟩
