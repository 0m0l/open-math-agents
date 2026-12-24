import OMAStatements.S_mo_90770
import Mathlib
namespace OMA_H_O
open OMA.S_mo_90770
lemma two (a : ZMod 2) : a = 0 ∨ a = 1 := by revert a; decide
lemma o2 : (1 : ZMod 2) + 1 = 0 := by decide

lemma key {A : Type} [AddCommGroup A] {t : A} {q : A → ZMod 2} (h : Extension t q)
    {x : A} (hx : q x = 1) (hxx : x + x = 0) (z : A) : z + z = 0 := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := h
  rcases two (q z) with hz | hz
  · rcases (h3 z).1 hz with rfl | rfl
    · simp
    · exact h1
  · have h5 : q (z + x) = 0 := by rw [h2, hz, hx, o2]
    have h6 : (z + x) + (z + x) = 0 := by
      rcases (h3 _).1 h5 with h | h
      · rw [h]; simp
      · rw [h]; exact h1
    have h7 : (z + x) + (z + x) = (z + z) + (x + x) := by abel
    rw [h7, hxx, add_zero] at h6
    exact h6

lemma splitIff {A : Type} [AddCommGroup A] {t : A} {q : A → ZMod 2} (h : Extension t q) :
    Split q ↔ ∀ x : A, x + x = 0 := by
  constructor
  · rintro ⟨s, hs, hq⟩
    have a0 : s 0 = 0 := by
      have := hs 0 0
      rw [add_zero] at this
      exact left_eq_add.1 this
    have a1 : s 1 + s 1 = 0 := by rw [← hs, o2, a0]
    exact key h (hq 1) a1
  · intro hall
    obtain ⟨h0, h1, h2, h3, x, hx⟩ := h
    have q0 : q 0 = 0 := (h3 0).2 (Or.inl rfl)
    have ne : (1 : ZMod 2) ≠ 0 := by decide
    refine ⟨fun a => if a = 0 then 0 else x, ?_, ?_⟩
    · intro a b
      rcases two a with rfl | rfl <;> rcases two b with rfl | rfl <;> simp [o2, hall]
    · intro a
      rcases two a with rfl | rfl <;> simp [q0, hx]
end OMA_H_O
open OMA.S_mo_90770 OMA_H_O in
theorem OMA.solution : type_of% @OMA.S_mo_90770.main := by
  refine ⟨?_, ⟨fun x => (x.val : ZMod 2), ⟨by decide, by decide, by decide, by decide, by decide⟩, ?_⟩,
    ⟨by decide, by decide, by decide, by decide, by decide⟩, ⟨fun a => (a, 0), by decide, by decide⟩⟩
  · intro A _ t q h
    refine ⟨splitIff h, ?_, ?_⟩
    · intro hn x hx
      have hk : x + x ≠ 0 := fun hxx => hn ((splitIff h).2 (key h hx hxx))
      obtain ⟨h0, h1, h2, h3, h4⟩ := h
      have hxt : x + x = t :=
        ((h3 _).1 (by rw [h2, hx, o2])).resolve_left hk
      refine ⟨hxt, fun y => ?_⟩
      rcases two (q y) with hy | hy
      · rcases (h3 y).1 hy with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inr (Or.inl (h.trans hxt.symm)))
      · rcases (h3 (y + x)).1 (by rw [h2, hx, hy, o2]) with h | h
        · refine Or.inr (Or.inr (Or.inr ?_))
          apply add_right_cancel (b := x)
          rw [h, add_assoc (x + x), hxt, h1]
        · exact Or.inr (Or.inl (add_right_cancel (h.trans hxt.symm)))
    · intro hall hs
      obtain ⟨x, hx⟩ := h.2.2.2.2
      exact h.1 ((hall x hx).1.symm.trans ((splitIff h).1 hs x))
  · intro hs
    have := (splitIff (t := (2 : ZMod 4)) ⟨by decide, by decide, by decide, by decide, by decide⟩).1 hs 1
    revert this; decide
