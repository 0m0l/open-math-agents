import OMAStatements.S_oeis_a090049
import Mathlib

open Nat List
namespace OMA.Helpers

open OMA.S_oeis_a090049

theorem not_block_full (m : ℕ) (hm : m ≠ 0) :
    ¬ zeroBlock (digits 2 m) (digits 2 m).length := by
  rintro ⟨before, after, h⟩
  have hl := congrArg length h
  simp only [length_append, length_replicate] at hl
  have hb : before = [] := eq_nil_of_length_eq_zero (by omega)
  have ha : after = [] := eq_nil_of_length_eq_zero (by omega)
  subst hb ha
  simp only [nil_append, append_nil] at h
  have hall : ∀ x ∈ digits 2 m, x = 0 := by
    intro x hx
    rw [h] at hx
    exact eq_of_mem_replicate hx
  exact getLast_digit_ne_zero 2 hm (hall _ (getLast_mem _))

end OMA.Helpers

open OMA.Helpers in
theorem OMA.solution : type_of% @OMA.S_oeis_a090049.main := by
  classical
  refine ⟨?_, ?_⟩
  · intro n e hn hdvd
    obtain ⟨c, rfl⟩ := hdvd
    have hc : 0 < c := by
      rcases Nat.eq_zero_or_pos c with h | h
      · subst h; simp at hn
      · exact h
    unfold OMA.S_oeis_a090049.a
    rw [if_neg hn]
    have hpow : (2 ^ e * c) ^ 3 = 2 ^ (3 * e) * c ^ 3 := by ring
    have hd : digits 2 ((2 ^ e * c) ^ 3) = replicate (3 * e) 0 ++ digits 2 (c ^ 3) := by
      rw [hpow]
      exact digits_base_pow_mul (by norm_num) (by positivity)
    apply le_findGreatest
    · rw [hd, length_append, length_replicate]
      omega
    · exact ⟨[], digits 2 (c ^ 3), by rw [hd, nil_append]⟩
  · intro n k hn
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · have : n = 0 := by simpa using hn
      subst this
      simp [OMA.S_oeis_a090049.a]
    · simp only [hk, iff_true]
      rcases Nat.eq_zero_or_pos n with rfl | hn0
      · simp [OMA.S_oeis_a090049.a]
        omega
      · have hne : n ≠ 0 := by omega
        unfold OMA.S_oeis_a090049.a
        rw [if_neg hne]
        have hn3 : n ^ 3 ≠ 0 := by positivity
        have hlen : (digits 2 (n ^ 3)).length ≤ 3 * k := by
          rw [digits_length_le_iff (by norm_num)]
          calc n ^ 3 < (2 ^ k) ^ 3 := Nat.pow_lt_pow_left hn (by norm_num)
            _ = 2 ^ (3 * k) := by ring
        refine lt_of_lt_of_le (lt_of_le_of_ne (findGreatest_le _) ?_) hlen
        intro heq
        have hL : (digits 2 (n ^ 3)).length ≠ 0 := by
          simp [digits_ne_nil_iff_ne_zero.mpr hn3]
        exact not_block_full _ hn3 (findGreatest_of_ne_zero heq hL)
