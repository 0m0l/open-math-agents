import OMAStatements.S_mo_143629
import Mathlib
-- Credit: @pankajarm

theorem aux : ∀ w : List Bool, (Even w.length ∧ ∀ (k : ℕ) (h : 2 * k + 1 < w.length), w[2 * k + 1] = false) → ∃ L : List (List Bool), w = L.flatten ∧ ∀ y ∈ L, y ∈ OMA.S_mo_143629.baseLang
  | [], _ => ⟨[], by simp⟩
  | [_], h => by simpa using h.1
  | a :: b :: t, h => by
    have hb := h.2 0 (by simp)
    obtain ⟨L, hL, hy⟩ := aux t ⟨by simpa [Nat.even_add_one] using h.1, fun k hk => by
      simpa [show 2 * (k + 1) + 1 = 2 * k + 1 + 1 + 1 by omega] using h.2 (k + 1) (by simp; omega)⟩
    refine ⟨[a, b] :: L, by simp_all, ?_⟩
    simp only [List.mem_cons]
    rintro y (rfl | hy')
    · subst hb
      cases a
      exacts [Or.inr rfl, Or.inl rfl]
    · exact hy y hy'

theorem OMA.solution : type_of% @OMA.S_mo_143629.main := by
  intro w
  rw [OMA.S_mo_143629.R0, Language.mem_kstar]
  refine ⟨?_, aux w⟩
  rintro ⟨L, rfl, hL⟩
  revert hL
  induction L with
  | nil => simp
  | cons y L ih =>
    intro hL
    obtain ⟨he, hk⟩ := ih fun z hz => hL z (by simp [hz])
    rcases hL y (by simp) with rfl | rfl <;>
    exact ⟨by simpa [Nat.even_add_one] using he, fun k hk' => by
      rcases k with _ | k
      · simp
      · simpa [show 2 * (k + 1) + 1 = 2 * k + 1 + 1 + 1 by omega] using hk k (by simp [-List.length_flatten] at hk'; omega)⟩
