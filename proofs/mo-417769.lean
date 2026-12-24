import OMAStatements.S_mo_417769
import Mathlib
open SimpleGraph OMA.S_mo_417769

theorem OMA.solution : type_of% @OMA.S_mo_417769.main := by
  rintro ⟨E, agree, inv⟩
  let S := fromRel fun x _ : ℕ => x = 0
  have w (x : ℕ) : ∃ p : S.Walk x 0, p.length ≤ 1 := by
    rcases eq_or_ne x 0 with rfl | h
    exacts [⟨.nil, by simp⟩, ⟨.cons (by simp [S, h]) .nil, by simp⟩]
  have sc : S.Connected := ⟨fun x y => ⟨(w x).choose.append (w y).choose.reverse⟩⟩
  obtain ⟨p, inj, adj⟩ := (agree _ S sc).1 ((inv _ _ S ⊤ sc connected_top (.refl _) ⟨2, fun x y => by
    obtain ⟨p, hp⟩ := w x
    obtain ⟨q, hq⟩ := w y
    have := dist_le (p.append q.reverse)
    have : (⊤ : SimpleGraph ℕ).dist x y ≤ 1 := by
      rcases eq_or_ne x y with rfl | h
      exacts [by simp, (dist_eq_one_iff_adj.2 h).le]
    simp at *
    omega⟩).2 ((agree _ ⊤ connected_top).2 ⟨id, Function.injective_id, fun n => by simp⟩))
  simp [S] at adj
  rcases (adj 0).2 with h | h <;> rcases (adj 2).2 with j | j <;> have := inj (h.trans j.symm) <;> omega
