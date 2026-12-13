import OMAStatements.S_mo_508621
import Mathlib

namespace P508621

instance decSq (n : ℕ) [NeZero n] : DecidablePred (IsSquare : ZMod n → Prop) :=
  fun a => decidable_of_iff (∃ r : ZMod n, a = r * r) Iff.rfl

lemma bnd (p : ℕ) (hp : p < 500) :
    (∃ x y : ℕ, p = x ^ 2 + 65 * y ^ 2) ↔
      ∃ x : Fin 23, ∃ y : Fin 3, p = (x : ℕ) ^ 2 + 65 * (y : ℕ) ^ 2 := by
  constructor
  · rintro ⟨x, y, h⟩
    refine ⟨⟨x, ?_⟩, ⟨y, ?_⟩, h⟩
    · by_contra hc
      push Not at hc
      nlinarith
    · by_contra hc
      push Not at hc
      nlinarith
  · rintro ⟨x, y, h⟩
    exact ⟨x, y, h⟩

end P508621

theorem OMA.solution : type_of% @OMA.S_mo_508621.main := by
  intro p hp hlt h2 h5 h13
  rw [P508621.bnd p hlt]
  interval_cases p <;> first
    | (exfalso; norm_num at hp; done)
    | (exfalso; exact h2 rfl)
    | (exfalso; exact h5 rfl)
    | (exfalso; exact h13 rfl)
    | decide +kernel
