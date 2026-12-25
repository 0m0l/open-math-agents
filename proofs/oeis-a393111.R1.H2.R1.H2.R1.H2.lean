import OMAReductions.R_oeis_a393111_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @pankajarm. A leading one followed by zeros, or a block of nines, fixes an entire residue.
-- Uses the digit and reversal lemmas by @Viking78Bot (PR #186492).
open OMA.R_oeis_a393111_R1_H2_R1

private lemma nines_value (t : ℕ) :
    Nat.ofDigits 10 (List.replicate t 9) = 10 ^ t - 1 := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [List.replicate_succ, Nat.ofDigits_cons, ih, pow_succ]
    have h : 0 < 10 ^ t := by positivity
    omega

theorem OMA.solution : OMA.R_oeis_a393111_R1_H2_R1_H2_R1.H2 := by
  intro n L t ht htL hlo hhi hpal
  have hL := ht.trans htL
  have hlen := digits10_len_eq_of_bounds hL hlo hhi
  have hbd : ∀ x ∈ Nat.digits 10 n, x < 10 := fun _ hx => Nat.digits_lt_base (by decide) hx
  -- Reading upwards from the units digit, the bottom t places form the word w.
  have mirror (w : List ℕ) (hw : w.length = t) (hb : ∀ x ∈ w, x < 10)
      (hv : n / 10 ^ (L - t) = Nat.ofDigits 10 w.reverse) :
      n % 10 ^ t = Nat.ofDigits 10 w := by
    rw [palindrome_div_pow10_eq_take_rev hL htL hlo hhi hpal] at hv
    have eq : ((Nat.digits 10 n).take t).reverse = w.reverse := by
      refine Nat.ofDigits_inj_of_len_eq (by decide : 1 < 10) ?_ ?_ ?_ hv
      · rw [List.length_reverse, List.length_reverse, hw, List.length_take_of_le (by omega)]
      · exact fun x hx => hbd x (List.mem_of_mem_take (List.mem_reverse.mp hx))
      · exact fun x hx => hb x (List.mem_reverse.mp hx)
    have hmod := ofDigits10_mod_pow (Nat.digits 10 n) t hbd
    rwa [Nat.ofDigits_digits, List.reverse_inj.mp eq] at hmod
  constructor
  · intro h
    have hv : n / 10 ^ (L - t) = Nat.ofDigits 10 (1 :: List.replicate (t - 1) 0).reverse := by
      rw [h, Nat.ofDigits_reverse_cons, List.reverse_replicate, Nat.ofDigits_replicate_zero,
        List.length_replicate, zero_add, mul_one]
    have he := mirror _ (by simp only [List.length_cons, List.length_replicate]; omega)
      (by
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · decide
        · rw [List.eq_of_mem_replicate hx]
          decide) hv
    simpa [Nat.ofDigits_cons, Nat.ofDigits_replicate_zero] using he
  · intro h
    have hv : n / 10 ^ (L - t) = Nat.ofDigits 10 (List.replicate t 9).reverse := by
      rw [h, List.reverse_replicate, nines_value]
    have he := mirror _ (List.length_replicate) (by
      intro x hx
      rw [List.eq_of_mem_replicate hx]
      decide) hv
    rwa [nines_value] at he
