import OMAStatements.S_mo_123340
import Mathlib

-- Problem: Simplicial localisation and infinity categories
-- Credit: @kent234535

open OMA.S_mo_123340

private theorem source_le_target (e : Edge) : source e ≤ target e := by
  induction e with
  | nil => decide
  | cons n rest ih =>
      change rest.length + 1 ≤ n.val + (rest.map Subtype.val).sum
      change rest.length ≤ (rest.map Subtype.val).sum at ih
      have hn := n.property
      omega

theorem OMA.solution : type_of% @OMA.S_mo_123340.main := by
  refine ⟨[⟨2, by decide⟩], [⟨1, by decide⟩], rfl, ?_⟩
  rintro ⟨t, h1, h2⟩
  change d1 t = [1] at h1
  change d2 t = [2] at h2
  cases t with
  | nil => contradiction
  | cons word rest =>
      change target word.val :: d1 rest = [1] at h1
      change source word.val :: d2 rest = [2] at h2
      have ht := (List.cons.inj h1).1
      have hs := (List.cons.inj h2).1
      have h := source_le_target word.val
      omega
