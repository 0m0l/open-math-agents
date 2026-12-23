import OMAStatements.S_mo_335717
open OMA.S_mo_335717
-- Choose a square root s x of f x once (choose), then build all lifts as anonymous constructors.
theorem OMA.solution : type_of% @OMA.S_mo_335717.main := fun f => by
  choose s hs using fun x => IsAlgClosed.exists_pow_nat_eq (f x) two_pos
  refine ⟨Set.ext fun ⟨w, r⟩ => ⟨fun ⟨⟨⟨a, b⟩, h⟩, e⟩ => ?_, fun e => ⟨⟨(w, s w), hs w⟩, ?_⟩⟩, fun x hx => ⟨⟨(x, s x), hs x⟩, ⟨(x, -s x), by simp [hs]⟩, rfl, rfl, fun h => hx ?_, by simp [visual], fun ⟨⟨a, b⟩, h⟩ e => ?_⟩, fun x hx => ⟨⟨(x, 0), by simp [hx]⟩, rfl, fun ⟨⟨a, b⟩, h⟩ e => ?_⟩⟩
  · cases e
    simp [← h]
  · simpa [visual, ← hs, eq_comm] using e
  · simpa [← hs, CharZero.eq_neg_self_iff] using congrArg (·.1.2) h
  · cases e
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 (h.trans (hs a).symm) with rfl | rfl
    exacts [.inl rfl, .inr rfl]
  · cases e
    exact Subtype.ext (by simpa [hx] using h)
