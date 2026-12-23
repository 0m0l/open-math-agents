import OMAStatements.S_mo_428078
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_428078.main := by
  intro n hn
  by_contra h
  refine hn.not_ge ((Set.encard_le_encard (t := (fun x : ℕ × ℕ => n - x.1 ^ x.2) '' _ ∪ (fun x : ℕ × ℕ => x.1 ^ x.2 - n) '' _) ?_).trans
    ((Set.encard_union_le _ _).trans (add_le_add (Set.encard_image_le _ _) (Set.encard_image_le _ _))))
  rintro r ⟨a, b, ha, hb, hr, p, q, hp, hq, h1, h2⟩
  have := hp.two_le.trans (Nat.le_self_pow ha.ne' p)
  have e1 : n = r + p ^ a := by zify; linarith
  have e2 : n + r = q ^ b := by zify; linarith
  rcases (show 2 ≤ a ∨ a = 1 by omega) with ha2 | rfl
  · exact .inl ⟨(p, a), ⟨hp, ha, by omega, Real.le_sqrt_of_sq_le (by exact_mod_cast (Nat.pow_le_pow_right hp.pos ha2).trans (by omega : p ^ a ≤ n))⟩, by simp only; omega⟩
  rcases (show 2 ≤ b ∨ b = 1 by omega) with hb2 | rfl
  · exact .inr ⟨(q, b), ⟨hq, hb, by omega, by omega, Real.le_sqrt_of_sq_le (by exact_mod_cast (Nat.pow_le_pow_right hq.pos hb2).trans (by omega : q ^ b ≤ 2 * n))⟩, by simp only; omega⟩
  exact (h ⟨r, hr, p, q, hp, hq, h1, h2⟩).elim
