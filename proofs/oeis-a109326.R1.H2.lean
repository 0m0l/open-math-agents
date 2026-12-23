import OMAReductions.R_oeis_a109326_R1
import Mathlib

/-!
# Lower bound for the greedy palindrome representation count (OEIS A109326)

We prove `OMA.R_oeis_a109326_R1.H2`: for every `n > 2` and every positive integer `m` with
`numPal m = n`, we have `(∑ k ∈ Finset.range (n - 2), 10 ^ (2 ^ k + 1)) + n - 82 ≤ m`.

1. Palindromes: if `10 ^ h ≤ B < 10 ^ (h + 2)` then some `r < 10 ^ (h + 1)` makes
   `r + 10 ^ (h + 1) * B` a palindrome (mirror the digits of `B`, sharing the middle digit when
   `B` has `h + 2` digits).
2. Gap bound, by induction on `h`: every `x ≤ 10 ^ (2 * h + 1)` has `step x < 2 * 10 ^ h`
   (`h = 0` by `decide`; for `h + 1` take `B = x / 10 ^ (h + 1) - 1` in 1 when `10 ^ h ≤ B`,
   otherwise `x < 10 ^ (2 * h + 1) + 10 ^ (h + 1)` and the bound for `h` at
   `min x (10 ^ (2 * h + 1))`, with monotonicity of `lp`, suffices).
3. Induction on `n = j + 3`: if `numPal m = n + 1` then `numPal (step m) = n`, so `step m` is at
   least the bound for `n`, which exceeds `2 * 10 ^ (2 ^ j)`; by 2, `m > 10 ^ (2 ^ (j + 1) + 1)`,
   hence `lp m ≥ 10 ^ (2 ^ (j + 1) + 1) + 1` (a palindrome) and `m = lp m + step m` gives the bound.
-/

open OMA.S_oeis_a109326

namespace A109326H2Proof

lemma le_sub {p x : ℕ} (hp : IsPal p) (hpx : p ≤ x) : step x ≤ x - p := by
  have : p ≤ lp x := Nat.le_findGreatest hpx hp
  unfold step
  omega

lemma ex (m : ℕ) : ∃ k, step^[k] m = 0 := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    rcases m.eq_zero_or_pos with rfl | hm
    · exact ⟨0, rfl⟩
    obtain ⟨k, hk⟩ := ih (step m) (by have := le_sub (by decide : IsPal 1) hm; omega)
    exact ⟨k + 1, hk⟩

lemma pal {h B : ℕ} (h1 : 10 ^ h ≤ B) (h2 : B < 10 ^ (h + 2)) :
    ∃ r < 10 ^ (h + 1), IsPal (r + 10 ^ (h + 1) * B) := by
  have hB : B ≠ 0 := ((pow_pos (by norm_num) h).trans_le h1).ne'
  have l1 := (Nat.lt_digits_length_iff (by norm_num) B).2 h1
  have l2 := (Nat.digits_length_le_iff (by norm_num) B).2 h2
  have hl : ∀ x ∈ Nat.digits 10 B, x < 10 := fun _ => Nat.digits_lt_base (by norm_num)
  have hz : ∀ h', (Nat.digits 10 B).getLast h' ≠ 0 := fun _ => Nat.getLast_digit_ne_zero 10 hB
  have hne : Nat.digits 10 B ≠ [] := Nat.digits_ne_nil_iff_ne_zero.2 hB
  rw [← Nat.ofDigits_digits 10 B]
  generalize Nat.digits 10 B = E at *
  obtain ⟨j, hj, e⟩ : ∃ j ≤ 1, h + 1 = E.length - j := ⟨E.length - (h + 1), by omega, by omega⟩
  have hl' : ∀ x ∈ (E.drop j).reverse ++ E, x < 10 := by
    simp only [List.mem_append, List.mem_reverse]
    rintro x (hx | hx)
    exacts [hl x (List.mem_of_mem_drop hx), hl x hx]
  rw [e]
  refine ⟨_, (Nat.ofDigits_lt_base_pow_length (by norm_num)
    fun x hx => hl' x (List.mem_append_left _ hx)).trans_eq (by simp), ?_⟩
  rw [← List.length_drop, ← List.length_reverse, ← Nat.ofDigits_append, IsPal,
    Nat.digits_ofDigits _ (by norm_num) _ hl']
  · interval_cases j <;> cases E <;> simp
  · intro hx
    rw [List.getLast_append_of_ne_nil hx hne]
    exact hz hne

lemma gap (h : ℕ) : ∀ x ≤ 10 ^ (2 * h + 1), step x < 2 * 10 ^ h := by
  induction h with
  | zero => decide
  | succ h ih =>
    intro x hx
    have e1 := Nat.div_add_mod x (10 ^ (h + 1))
    have e2 := Nat.mod_lt x (pow_pos (by norm_num : 0 < 10) (h + 1))
    have e3 := pow_succ 10 h
    have e4 : x / 10 ^ (h + 1) ≤ 10 ^ (h + 2) := Nat.div_le_of_le_mul (hx.trans_eq (by ring))
    by_cases hB : 10 ^ h < x / 10 ^ (h + 1)
    · obtain ⟨B, e⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : x / 10 ^ (h + 1) ≠ 0)
      rw [e, mul_add_one] at e1
      obtain ⟨r, hr, hp⟩ := pal (by omega : 10 ^ h ≤ B) (by omega)
      have := le_sub (x := x) hp (by omega)
      omega
    · have := ih _ (min_le_right x (10 ^ (2 * h + 1)))
      have : lp (min x (10 ^ (2 * h + 1))) ≤ lp x :=
        Nat.findGreatest_mono_right IsPal (min_le_left _ _)
      have : 10 ^ (h + 1) * (x / 10 ^ (h + 1)) ≤ 10 ^ (2 * h + 1) :=
        (Nat.mul_le_mul_left _ (not_lt.1 hB)).trans_eq (by ring)
      unfold step at *
      omega

lemma pal1 (d : ℕ) : IsPal (10 ^ (d + 1) + 1) := by
  rw [IsPal, pow_succ', add_comm, Nat.digits_add 10 (by norm_num) 1 _ (by norm_num) (by simp),
    ← mul_one (10 ^ d), Nat.digits_base_pow_mul (by norm_num) one_pos]
  simp

lemma main (j : ℕ) : ∀ m, 0 < m → numPal m = j + 3 →
    (∑ k ∈ Finset.range (j + 1), 10 ^ (2 ^ k + 1)) + (j + 3) - 82 ≤ m := by
  induction j with
  | zero =>
    intro m hm h3
    by_contra h
    have : numPal m ≤ 2 :=
      Nat.sInf_le ((by decide : ∀ m < 21, step (step m) = 0) m (by simp at h; omega))
    omega
  | succ j ih =>
    intro m hm hn
    have e1 : numPal (step m) + 1 = numPal m := Nat.sInf_add (p := (step^[·] m = 0)) <|
      le_csInf (ex m) fun b hb => Nat.pos_of_ne_zero (by rintro rfl; exact hm.ne' hb)
    have e2 : step m ≠ 0 := fun h => by
      rw [h, show numPal 0 = 0 from Nat.sInf_eq_zero.2 (.inl rfl)] at e1
      omega
    have e3 := ih _ (Nat.pos_of_ne_zero e2) (by omega)
    have e4 := Finset.single_le_sum (f := fun k => 10 ^ (2 ^ k + 1)) (fun _ _ => Nat.zero_le _)
      (Finset.self_mem_range_succ j)
    have e5 := Nat.le_self_pow (by positivity : 2 ^ j ≠ 0) 10
    have e6 := gap (2 ^ j) m
    have e7 : 10 ^ (2 * 2 ^ j + 1) + 1 ≤ m → 10 ^ (2 * 2 ^ j + 1) + 1 ≤ lp m :=
      (Nat.le_findGreatest · (pal1 _))
    rw [Finset.sum_range_succ, pow_succ' 2 j]
    rw [pow_succ] at e4
    unfold step at *
    omega

end A109326H2Proof

theorem OMA.solution : OMA.R_oeis_a109326_R1.H2 := by
  intro n hn m hm
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 3 := ⟨n - 3, by omega⟩
  exact A109326H2Proof.main j m hm.1 hm.2
