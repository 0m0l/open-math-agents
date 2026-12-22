import OMAStatements.S_mo_206554
import Mathlib

open OMA.S_mo_206554

private def E0 : Finset (Fin 3 × Fin 3 × Fin 3) :=
  {(0, 0, 0), (0, 1, 1), (0, 2, 2), (1, 0, 0), (1, 1, 1), (1, 2, 2),
   (2, 0, 1), (2, 1, 2), (2, 2, 0)}

theorem OMA.solution : type_of% @OMA.S_mo_206554.main := by
  refine ⟨3, E0, by unfold IsDegRegular; decide, ?_⟩
  rintro ⟨M, hM, hx, hy, hz⟩
  have pk (x : Fin 3) : ∃ e ∈ M, e.1 = x := by
    obtain ⟨e, he⟩ := Finset.card_pos.1 (by rw [hx x]; decide)
    exact ⟨e, (Finset.mem_filter.1 he).1, (Finset.mem_filter.1 he).2⟩
  obtain ⟨e0, h0, x0⟩ := pk 0; obtain ⟨e1, h1, x1⟩ := pk 1; obtain ⟨e2, h2, x2⟩ := pk 2
  have uq {p : Fin 3 × Fin 3 × Fin 3 → Fin 3} (hp : ∀ v, (M.filter fun e => p e = v).card = 1)
      {a b} (ha : a ∈ M) (hb : b ∈ M) (h : p a = p b) : a.1 = b.1 :=
    congrArg Prod.fst <| Finset.card_le_one.1 (hp (p a)).le
      a (Finset.mem_filter.2 ⟨ha, rfl⟩) b (Finset.mem_filter.2 ⟨hb, h.symm⟩)
  rcases (by decide : ∀ a ∈ E0, ∀ b ∈ E0, ∀ c ∈ E0, a.1 = 0 → b.1 = 1 → c.1 = 2 →
      (a.2.1 = b.2.1 ∨ a.2.1 = c.2.1 ∨ b.2.1 = c.2.1) ∨
      (a.2.2 = b.2.2 ∨ a.2.2 = c.2.2 ∨ b.2.2 = c.2.2))
      e0 (hM h0) e1 (hM h1) e2 (hM h2) x0 x1 x2 with (h | h | h) | (h | h | h)
  · exact absurd (x0.symm.trans ((uq hy h0 h1 h).trans x1)) (by decide)
  · exact absurd (x0.symm.trans ((uq hy h0 h2 h).trans x2)) (by decide)
  · exact absurd (x1.symm.trans ((uq hy h1 h2 h).trans x2)) (by decide)
  · exact absurd (x0.symm.trans ((uq hz h0 h1 h).trans x1)) (by decide)
  · exact absurd (x0.symm.trans ((uq hz h0 h2 h).trans x2)) (by decide)
  · exact absurd (x1.symm.trans ((uq hz h1 h2 h).trans x2)) (by decide)
