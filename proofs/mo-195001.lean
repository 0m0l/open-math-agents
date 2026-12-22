import OMAStatements.S_mo_195001
import Mathlib.Tactic

open OMA.S_mo_195001

namespace OMA.P_mo_195001

theorem wind_injective {T : Type} [AddCommGroup T] (k : ℕ) :
    Function.Injective (wind (T := T) k) := by
  intro s t h
  have h₁ : s + s = t + t := congrArg Prod.fst h
  have h₂ : k • (s + s) + s = k • (t + t) + t := congrArg Prod.snd h
  rw [h₁] at h₂
  exact add_left_cancel h₂

theorem wind_neg {T : Type} [AddCommGroup T] (k : ℕ) (t : T) :
    wind k (-t) = (-(wind k t).1, -(wind k t).2) := by
  simp [wind, neg_add, add_comm]

theorem continuant_eval (n : ℕ) : continuant n = (n : ℤ) + 1 := by
  induction n using Nat.twoStepInduction with
  | zero => rfl
  | one => rfl
  | more n ih₀ ih₁ =>
    rw [continuant, ih₀, ih₁]
    push_cast
    ring

end OMA.P_mo_195001

open OMA.P_mo_195001

theorem OMA.solution : type_of% @OMA.S_mo_195001.main := by
  intro k hk
  constructor
  · intro T inst
    refine ⟨?_, ?_, ?_⟩
    · intro s t
      unfold same
      rw [← wind_neg]
      constructor
      · rintro (h | h)
        · exact Or.inl (wind_injective k h)
        · exact Or.inr (wind_injective k h)
      · rintro (rfl | rfl)
        · exact Or.inl rfl
        · exact Or.inr rfl
    · intro t
      rw [← wind_neg]
      constructor
      · intro h
        calc
          t + t = -t + t := congrArg (fun x => x + t) (wind_injective k h)
          _ = 0 := neg_add_cancel t
      · intro h
        have e : t = -t := add_right_cancel (show t + t = -t + t by simpa using h)
        exact congrArg (wind k) e
    · intro H hH p
      constructor
      · rintro ⟨t, _, h | h⟩
        · exact ⟨t, h⟩
        · exact ⟨-t, h.trans (wind_neg k t).symm⟩
      · rintro ⟨t, rfl⟩
        rcases hH t with h | h
        · exact ⟨t, h, Or.inl rfl⟩
        · refine ⟨-t, h, Or.inr ?_⟩
          simpa only [neg_neg] using wind_neg k (-t)
  · rw [continuant_eval]
    push_cast
    have hk' : (1 : ℤ) ≤ (k : ℤ) := by exact_mod_cast hk
    exact ⟨rfl, by omega⟩
