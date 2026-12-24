import OMAStatements.S_mo_134169
import Mathlib

namespace OMA_H_S

theorem a {K : Type} [Field K] (α β q ε : K) :
    (α + β = ε * (q + 1) ∧ α * β = ε ^ 2 * q) ↔
      ((α = ε ∧ β = ε * q) ∨ (α = ε * q ∧ β = ε)) := by
  constructor
  · rintro ⟨h1, h2⟩
    have h : (α - ε) * (α - ε * q) = 0 := by linear_combination α * h1 - h2
    rcases mul_eq_zero.1 h with h | h
    · have ha := sub_eq_zero.1 h
      exact Or.inl ⟨ha, by linear_combination h1 - ha⟩
    · have ha := sub_eq_zero.1 h
      exact Or.inr ⟨ha, by linear_combination h1 - ha⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> constructor <;> ring

end OMA_H_S

theorem OMA.solution : type_of% @OMA.S_mo_134169.main := by
  refine ⟨fun K _ α β q ε => OMA_H_S.a α β q ε, ?_, ?_, ?_⟩
  · intro K _ α β ε h1 h2
    rcases (OMA_H_S.a α β 1 ε).1 ⟨h1, h2⟩ with ⟨x, y⟩ | ⟨x, y⟩ <;> simp_all
  · intro K _ α β q ε h1 h2 hne
    rcases (OMA_H_S.a α β q ε).1 ⟨h1, h2⟩ with ⟨x, y⟩ | ⟨x, y⟩
    · refine ⟨?_, Or.inr (by rw [x, y, mul_comm])⟩
      rintro rfl
      exact hne (by rw [x, y, mul_one])
    · refine ⟨?_, Or.inl (by rw [x, y, mul_comm])⟩
      rintro rfl
      exact hne (by rw [x, y, mul_one])
  · intro p q _ hq α β ε hε hne ⟨h1, h2⟩
    have hq1 : (q : ZMod p) = 1 := by
      have := (ZMod.natCast_eq_natCast_iff q 1 p).2 hq
      simpa using this
    have hε2 : ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> ring
    rw [hq1] at h1 h2
    rcases (OMA_H_S.a α β 1 ε).1 ⟨h1, by rw [hε2, one_mul]; exact h2⟩ with ⟨x, y⟩ | ⟨x, y⟩ <;> simp_all
