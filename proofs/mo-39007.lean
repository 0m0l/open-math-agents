import OMAStatements.S_mo_39007
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_39007.main := by
  classical
  intro K _ d
  constructor
  · rintro ⟨⟨a, b⟩, h1, h2⟩ ⟨⟨a', b'⟩, h1', h2'⟩ h
    simp only at h1 h2 h1' h2' h
    have ha : ∀ j i, a j i = a' j i := by
      intro j i
      by_cases hi : i < 0
      · rw [(h1 j i hi).1, (h1' j i hi).1]
      · by_cases hd : i + 2*(j:ℤ) ≤ d
        · exact congrFun h ⟨(j, i), ⟨not_lt.mp hi, hd⟩⟩
        · rw [h2, h2', (h1 j _ (by omega)).2, (h1' j _ (by omega)).2]
    have hb : ∀ j i, b j i = b' j i := by
      intro j i
      have e := h2 j (d - 2*(j:ℤ) - i)
      have e' := h2' j (d - 2*(j:ℤ) - i)
      rw [sub_sub_cancel] at e e'
      rw [← e, ← e', ha]
    have ea : a = a' := by funext j i; exact ha j i
    have eb : b = b' := by funext j i; exact hb j i
    subst ea eb
    rfl
  · intro f
    let a : ℕ → ℤ → K := fun j i =>
      if h : 0 ≤ i ∧ i + 2*(j:ℤ) ≤ d then f ⟨(j, i), h⟩ else 0
    refine ⟨⟨(a, fun j i => a j (d - 2*(j:ℤ) - i)), ?_, ?_⟩, ?_⟩
    · intro j i hi
      exact ⟨dif_neg (by omega), dif_neg (by omega)⟩
    · intro j i
      show a j i = a j (d - 2*(j:ℤ) - (d - 2*(j:ℤ) - i))
      rw [sub_sub_cancel]
    · funext t
      exact dif_pos t.2
