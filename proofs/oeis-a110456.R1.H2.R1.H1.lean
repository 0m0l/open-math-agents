import OMAReductions.R_oeis_a110456_R1_H2_R1
import Mathlib

open OMA.S_oeis_a110456

private lemma digits10_len_le_self : ∀ x : ℕ, (Nat.digits 10 x).length ≤ x
  | 0 => by simp
  | x + 1 => by
      rw [Nat.digits_def' (by decide : 1 < 10) (Nat.succ_pos x), List.length_cons]
      have ih := digits10_len_le_self (x.succ / 10)
      change (Nat.digits 10 (x.succ / 10)).length + 1 ≤ x.succ
      omega

private lemma foldl_concat_lt :
    ∀ (l : List ℕ) (acc A : ℕ), acc < 10 ^ A → (∀ x ∈ l, 0 < x) →
      l.foldl (fun u x => u * 10 ^ (Nat.digits 10 x).length + x) acc < 10 ^ (A + l.sum)
  | [], acc, A, hacc, _ => by simpa using hacc
  | x :: xs, acc, A, hacc, hpos => by
      have hlen_le : (Nat.digits 10 x).length ≤ x := digits10_len_le_self x
      have hx_lt_len : x < 10 ^ (Nat.digits 10 x).length :=
        Nat.lt_base_pow_length_digits (b := 10) (m := x) (by decide)
      have hstep : acc * 10 ^ (Nat.digits 10 x).length + x < 10 ^ (A + x) := by
        have h1 : acc * 10 ^ (Nat.digits 10 x).length + x < (acc + 1) * 10 ^ (Nat.digits 10 x).length := by
          linarith
        have h2 : (acc + 1) * 10 ^ (Nat.digits 10 x).length ≤ 10 ^ A * 10 ^ x :=
          Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by decide : 0 < 10) hlen_le)
        exact lt_of_lt_of_le h1 (by simpa [pow_add] using h2)
      simpa [List.foldl_cons, List.sum_cons, add_assoc] using
        foldl_concat_lt xs _ (A + x) hstep (fun y hy => hpos y (by simp [hy]))

private lemma a_pos_of_witness (n q : ℕ) (l : List ℕ)
    (hp : q.Prime) (hnd : l.Nodup) (hpos : ∀ x ∈ l, 0 < x) (hsum : l.sum = n) (hcat : concat l = q) :
    a n ≠ 0 := by
  have hbdd : BddAbove {r : ℕ | r.Prime ∧ ∃ m : List ℕ, m.Nodup ∧ (∀ x ∈ m, 0 < x) ∧ m.sum = n ∧ concat m = r} := by
    refine ⟨10 ^ n, ?_⟩
    rintro r ⟨_, m, _, hm_pos, hm_sum, rfl⟩
    have hlt := foldl_concat_lt m 0 0 (by simp) hm_pos
    unfold concat
    rw [zero_add, hm_sum] at hlt
    exact le_of_lt hlt
  have hle : q ≤ a n := le_csSup hbdd ⟨hp, l, hnd, hpos, hsum, hcat⟩
  have hq_pos := hp.pos
  omega

theorem OMA.solution : OMA.R_oeis_a110456_R1_H2_R1.H1 := by
  intro n hn1 hle ha0
  rcases (by omega :
      n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨
      n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 ∨ n = 15 ∨ n = 16) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · left; rfl
  · exact absurd ha0 (a_pos_of_witness 2 2 [2] (by norm_num) (by decide) (by decide) (by decide) (by decide))
  · exact absurd ha0 (a_pos_of_witness 3 3 [3] (by norm_num) (by decide) (by decide) (by decide) (by decide))
  · exact absurd ha0 (a_pos_of_witness 4 13 [1, 3] (by norm_num) (by decide) (by decide) (by decide) (by decide))
  · exact absurd ha0 (a_pos_of_witness 5 23 [2, 3] (by norm_num) (by decide) (by decide) (by decide) (by decide))
  · right; exact ⟨⟨2, rfl⟩, by decide⟩
  · exact absurd ha0 (a_pos_of_witness 7 7 [7] (by norm_num) (by decide) (by decide) (by decide) (by decide))
  · exact absurd ha0 (a_pos_of_witness 8 53 [5, 3] (by norm_num) (by decide) (by decide) (by decide) (by decide))
  · right; exact ⟨⟨3, rfl⟩, by decide⟩
  · exact absurd ha0 (a_pos_of_witness 10 73 [7, 3] (by norm_num) (by decide) (by decide) (by decide) (by decide))
  · exact absurd ha0 (a_pos_of_witness 11 11 [11] (by norm_num) (by decide) (by decide) (by decide) (by decide))
  · right; exact ⟨⟨4, rfl⟩, by decide⟩
  · exact absurd ha0 (a_pos_of_witness 13 13 [13] (by norm_num) (by decide) (by decide) (by decide) (by decide))
  · exact absurd ha0 (a_pos_of_witness 14 113 [11, 3] (by norm_num) (by decide) (by decide) (by decide) (by decide))
  · right; exact ⟨⟨5, rfl⟩, by decide⟩
  · exact absurd ha0 (a_pos_of_witness 16 313 [3, 13] (by norm_num) (by decide) (by decide) (by decide) (by decide))
