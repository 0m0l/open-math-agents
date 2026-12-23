import OMAStatements.S_mo_393949
import Mathlib

namespace OMA.P_mo_393949
open OMA.S_mo_393949

theorem reduce_spec {D : Type} (X : Divisors D) (x : D) :
    ∀ l : List D, (∃ e ∈ l, X.test (X.sub x e) = true) →
      ∃ e ∈ l, reduceDiv X x l = some e ∧ X.test (X.sub x e) = true := by
  intro l
  induction l with
  | nil => intro h; simp at h
  | cons a l ih =>
    intro h
    by_cases ha : X.test (X.sub x a) = true
    · exact ⟨a, by simp, by simp [reduceDiv, ha], ha⟩
    · have h' : ∃ e ∈ l, X.test (X.sub x e) = true := by
        obtain ⟨e, he, hte⟩ := h
        rcases List.mem_cons.mp he with rfl | he
        · exact absurd hte ha
        · exact ⟨e, he, hte⟩
      obtain ⟨e, he, hr, hte⟩ := ih h'
      refine ⟨e, List.mem_cons_of_mem _ he, ?_, hte⟩
      simp [reduceDiv, ha, hr]

end OMA.P_mo_393949

/-- The equality test follows from `eff0` and `eq0`; Riemann–Roch in degree `deg B ≥ g` provides an
effective representative in the list, so first-match lookup succeeds and returns an equivalent label. -/
theorem OMA.solution : type_of% @OMA.S_mo_393949.main := by
  intro D X B l hg hl
  have p1 : ∀ x y, X.deg x = X.deg y → (X.test (X.sub x y) = true ↔ X.equiv x y) := by
    intro x y hxy
    rw [X.sections, ← X.eq0]
    constructor
    · rintro ⟨e, he, hde, heq⟩
      have : e = X.zero := X.eff0 e he (by rw [hde, X.degSub, hxy]; ring)
      rw [← this]; exact heq
    · intro h
      exact ⟨X.zero, X.effZero, by rw [X.degZero, X.degSub, hxy]; ring, h⟩
  have gen : ∀ x, X.deg x = X.deg B → ∃ e, e ∈ l ∧ OMA.S_mo_393949.reduceDiv X x l = some e ∧
      X.equiv x e := by
    intro x hx
    have ht := X.rr x (by rw [hx]; exact hg)
    obtain ⟨e0, he0, hd0, heq0⟩ := (X.sections x).mp ht
    have hmem : e0 ∈ l := (hl e0).mpr ⟨he0, by rw [hd0, hx]⟩
    obtain ⟨e, he, hr, hte⟩ := OMA.P_mo_393949.reduce_spec X x l
      ⟨e0, hmem, (p1 x e0 (by rw [hd0])).mpr heq0⟩
    have hde : X.deg e = X.deg B := ((hl e).mp he).2
    exact ⟨e, he, hr, (p1 x e (by rw [hde, hx])).mp hte⟩
  refine ⟨p1, ?_, ?_⟩
  · intro d hd
    exact gen _ (by rw [X.degPlus, hd]; ring)
  · intro a b ha hb
    have hda := ((hl a).mp ha).2
    have hdb := ((hl b).mp hb).2
    exact gen _ (by rw [X.degSub, X.degPlus, hda, hdb]; ring)
