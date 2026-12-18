import OMAStatements.S_mo_449617
import Mathlib

namespace OMA.W273

open OMA.S_mo_449617

def VV (n m : ℕ) : Fin m → ℕ × ℕ → Prop :=
  fun t w => w.1 ≤ n - 3 ∨ (w.1 = n - 2 ∧ w.2.testBit t.1 = true)

theorem mem00 (n m : ℕ) : ((0, 0) : ℕ × ℕ) ∈ lanternSet n m := by
  left
  simp

theorem aux2 : type_of% @OMA.S_mo_449617.main := by
  intro n m hn hm
  refine ⟨.imp (.imp (.var ⟨0, hm⟩) .bot) .bot, VV n m, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have h1 := h (fun _ _ => False) (by intro a w _ w' _ _ h; exact h) (0, 0) (mem00 n m)
    exact h1 (0, 0) (mem00 n m) (Or.inl rfl) (fun w' _ _ hp => hp)
  · intro a w hw w' hw' hle hv
    rcases hle with rfl | hlt
    · exact hv
    · left
      have hlt' : w'.1 < w.1 := hlt
      rcases hv with hv | ⟨hv, _⟩ <;> omega
  · intro x y hx hy hxy
    by_contra hcon
    push Not at hcon
    apply hxy
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i < m
    · have h1 := hcon ⟨i, hi⟩
      have h2 : ¬ (n - 2 ≤ n - 3) := by omega
      simp only [VV, h2, false_or, true_and] at h1
      cases hx' : x.testBit i <;> cases hy' : y.testBit i <;> simp [hx', hy'] at h1 ⊢
    · have hp : 2 ^ m ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
      have hpos : 0 < 2 ^ m := by positivity
      rw [Nat.testBit_eq_false_of_lt (by omega), Nat.testBit_eq_false_of_lt (by omega)]
  · intro i j _ hi t
    exact Or.inl hi
  · intro t hv
    rcases hv with hv | ⟨hv, _⟩ <;> simp at hv <;> omega
  · intro w hw w' hw' hle hneg
    by_cases h0 : w'.1 = 0
    · exact hneg w' hw' (Or.inl rfl) (Or.inl (by omega))
    · exact hneg (0, 0) (mem00 n m) (Or.inr (by show (0 : ℕ) < w'.1; omega)) (Or.inl (by simp))

end OMA.W273

theorem OMA.solution : type_of% @OMA.S_mo_449617.main := OMA.W273.aux2
