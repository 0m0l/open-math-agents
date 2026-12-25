import OMAStatements.S_mo_134169
import Mathlib

namespace OMA_H_S

theorem a {K : Type} [Field K] (α β q ε : K) :
    (α + β = ε * (q + 1) ∧ α * β = ε ^ 2 * q) ↔
      ((α = ε ∧ β = ε * q) ∨ (α = ε * q ∧ β = ε)) := by
  constructor
  · rintro ⟨h1, h2⟩
    rcases mul_eq_zero.1 (by linear_combination α * h1 - h2 : (α - ε) * (α - ε * q) = 0)
      with h | h <;> [left; right] <;> exact ⟨sub_eq_zero.1 h, by linear_combination h1 - h⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> constructor <;> ring

end OMA_H_S

theorem OMA.solution : type_of% @OMA.S_mo_134169.main := by
  refine ⟨fun K _ => OMA_H_S.a, fun K _ α β ε h1 h2 => ?_, fun K _ α β q ε h1 h2 hne => ?_,
    fun p q _ hq α β ε hε hne ⟨h1, h2⟩ => ?_⟩
  · rcases (OMA_H_S.a α β 1 ε).1 ⟨h1, h2⟩ with ⟨x, y⟩ | ⟨x, y⟩ <;> simp_all
  · rcases (OMA_H_S.a α β q ε).1 ⟨h1, h2⟩ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      exact ⟨by rintro rfl; simp at hne, by simp [mul_comm]⟩
  · rw [(ZMod.natCast_eq_natCast_iff q 1 p).2 hq, Nat.cast_one] at h1 h2
    rcases (OMA_H_S.a α β 1 ε).1 ⟨h1, by rcases hε with rfl | rfl <;> simpa using h2⟩
      with ⟨x, y⟩ | ⟨x, y⟩ <;> simp_all
