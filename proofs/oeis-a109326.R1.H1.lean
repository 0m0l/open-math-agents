import OMAReductions.R_oeis_a109326_R1

-- Credit: @nixhound
-- Shortens the first solver's proof by using the upper half to identify each palindrome.
-- The two relevant upper halves are a power of ten and its successor.

namespace OMA.S_oeis_a109326

private lemma palindrome_pow (k : ℕ) : IsPal (10 ^ k + 1) := by
  cases k with
  | zero => decide
  | succ k =>
    have H := Nat.digits_append_zeroes_append_digits (b:=10) (k:=k) (n:=1) (m:=1)
      (by decide) (by decide)
    norm_num [Nat.digits_one] at H
    rw [add_comm, IsPal, Nat.add_comm k 1]
    simp [← H]

private lemma reversed_power (k : ℕ) :
    Nat.ofDigits 10 ((Nat.digits 10 (10 ^ k)).reverse) = 1 := by
  have H := Nat.digits_base_pow_mul (b:=10) (m:=1) (k:=k) (by decide) (by decide)
  rw [Nat.mul_one] at H
  rw [H, show Nat.digits 10 1 = [1] by decide, List.reverse_append, List.reverse_singleton,
    List.reverse_replicate, Nat.ofDigits_append_replicate_zero, Nat.ofDigits_singleton]

private lemma dropDigits (n h : ℕ) :
    (Nat.digits 10 n).drop h = Nat.digits 10 (n / 10 ^ h) := by
  induction h generalizing n with
  | zero => simp
  | succ h ih =>
    obtain rfl | hn := Nat.eq_zero_or_pos n
    · simp
    rw [Nat.digits_def' (by decide) hn, List.drop_succ_cons, ih, Nat.div_div_eq_div_mul, pow_succ']

-- An even-length palindrome is reconstructed from its upper half.
private lemma mirror (q h : ℕ) (H : IsPal q) (hl : (Nat.digits 10 q).length = 2 * h) :
    q = Nat.ofDigits 10 (Nat.digits 10 (q / 10 ^ h)).reverse + 10 ^ h * (q / 10 ^ h) := by
  have ht : (Nat.digits 10 q).take h = ((Nat.digits 10 q).drop h).reverse := by
    conv_lhs => rw [H, List.take_reverse]
    rw [hl, show 2 * h-h=h by omega]
  have A := Nat.ofDigits_append (b:=10) (l1:=(Nat.digits 10 q).take h) (l2:=(Nat.digits 10 q).drop h)
  rw [List.take_append_drop, Nat.ofDigits_digits, List.length_take, hl, Nat.min_eq_left (by omega),
    ht, dropDigits, Nat.ofDigits_digits] at A
  exact A

-- Only two upper halves occur in this interval. Their reflected values are the endpoints.
private lemma lp_pow_gap {x k : ℕ} (hlo : 10 ^ (2 * k + 1) + 1 ≤ x)
    (hhi : x < 10 ^ (2 * k + 1) + 1 + 11 * 10 ^ k) : lp x = 10 ^ (2 * k + 1) + 1 := by
  rw [lp, Nat.findGreatest_eq_iff]
  refine ⟨hlo, fun _ => palindrome_pow _, ?_⟩
  intro q hq hqx hpal
  let t := 10 ^ k
  have ht : 1 ≤ t := Nat.one_le_pow _ _ (by decide)
  have A : 10 ^ (2 * k + 1) = 10 * t * t := by simp [t, two_mul, pow_add]; ring
  have B : 10 ^ (2 * (k + 1)) = 100 * t * t := by simp [t, two_mul, pow_add]; ring
  have D : 10 ^ (k + 1) = 10 * t := by rw [pow_succ']
  change x < 10 ^ (2 * k + 1) + 1 + 11 * t at hhi
  rw [A] at hhi hq
  have hl : (Nat.digits 10 q).length = 2 * (k + 1) := by
    have low := (Nat.lt_digits_length_iff (b:=10) (k:=2 * k + 1) (by decide) q).mpr (by omega)
    have high := (Nat.digits_length_le_iff (b:=10) (k:=2 * (k + 1)) (by decide) q).mpr (by
      rw [B]; nlinarith [Nat.le_mul_self t])
    omega
  have H := mirror q (k + 1) hpal hl
  have hdiv1 : t ≤ q / 10 ^ (k + 1) := by
    rw [Nat.le_div_iff_mul_le (by positivity), D]; nlinarith
  have hdiv2 : q / 10 ^ (k + 1) < t + 2 := by
    rw [Nat.div_lt_iff_lt_mul (by positivity), D]; nlinarith
  rcases (show q / 10 ^ (k + 1) = t ∨ q / 10 ^ (k + 1) = t + 1 by omega) with hs | hs
  · rw [hs, reversed_power, D] at H
    nlinarith
  · rw [hs, ← palindrome_pow k, Nat.ofDigits_digits, D] at H
    change q = t + 1 + 10 * t * (t + 1) at H
    nlinarith

-- Index zero corresponds to three greedy steps.
private def candidate : ℕ → ℕ
  | 0 => 21
  | j + 1 => 10 ^ (2 ^ (j + 1) + 1) + 1 + candidate j

private lemma candidate_pos (j : ℕ) : 0 < candidate j := by cases j <;> simp [candidate]

private lemma candidate_lt_gap (j : ℕ) : candidate j < 11 * 10 ^ (2 ^ j) := by
  induction j with
  | zero => decide
  | succ j ih =>
    cases j with
    | zero => decide
    | succ k =>
      let b := 10 ^ (2 ^ (k + 1))
      have htwo : 2 ≤ 2 ^ (k + 1) := by
        apply Nat.le_self_pow (by omega)
      have hb : 100 ≤ b := (Nat.pow_le_pow_right (n := 10) (by decide) htwo)
      have hs : 10 ^ (2 ^ ((k + 1) + 1)) = b * b := by
        rw [pow_succ 2, Nat.mul_two, pow_add]
      change 10 ^ (2 ^ ((k + 1) + 1) + 1) + 1 + candidate (k + 1) < _
      rw [pow_succ 10, hs]
      change candidate (k + 1) < 11 * b at ih
      nlinarith [Nat.mul_le_mul_right b (show 12 ≤ b by omega)]

private lemma candidate_add_eq_sum (j : ℕ) :
    candidate j + 82 = (∑ k ∈ Finset.range (j + 1), 10 ^ (2 ^ k + 1)) + (j + 3) := by
  induction j with
  | zero => decide
  | succ j ih =>
    rw [candidate, Finset.sum_range_succ]
    omega

private lemma formula_eq_candidate (j : ℕ) :
    (∑ k ∈ Finset.range ((j + 3)-2), 10 ^ (2 ^ k + 1)) + (j + 3) - 82 = candidate j := by
  rw [show j + 3-2 = j + 1 by omega, ← candidate_add_eq_sum]
  omega

private lemma step_next (j : ℕ) : step (candidate (j + 1)) = candidate j := by
  have he : 2 ^ (j + 1) = 2 * 2 ^ j := pow_succ' _ _
  have hx : candidate (j + 1) = 10 ^ (2 * 2 ^ j + 1) + 1 + candidate j := by rw [candidate, he]
  have hg := lp_pow_gap (x:=candidate (j + 1)) (k:=2 ^ j) (by omega) (by have := candidate_lt_gap j; omega)
  rw [step,hg,hx]
  omega

-- Minimality is a statement about the first zero on this one orbit.
private lemma first_zero (j : ℕ) : IsLeast {k : ℕ | step^[k] (candidate j) = 0} (j + 3) := by
  induction j with
  | zero =>
    refine ⟨by decide, fun k hk => ?_⟩
    by_contra! h
    change step^[k] 21 = 0 at hk
    interval_cases k <;> revert hk <;> decide
  | succ j ih =>
    refine ⟨?_, fun k hk => ?_⟩
    · change step^[j + 3 + 1] (candidate (j + 1)) = 0
      rw [Function.iterate_succ_apply, step_next]
      exact ih.1
    · cases k with
      | zero => exact False.elim ((candidate_pos _).ne' hk)
      | succ k =>
        apply Nat.succ_le_succ
        exact ih.2 (by simpa only [Set.mem_ofPred_eq, Function.iterate_succ_apply, step_next] using hk)

end OMA.S_oeis_a109326

open OMA.S_oeis_a109326 in
theorem OMA.solution : OMA.R_oeis_a109326_R1.H1 := by
  intro n hn
  obtain ⟨j,rfl⟩ : ∃ j, n = j + 3 := ⟨n-3,by omega⟩
  rw [formula_eq_candidate]
  exact ⟨candidate_pos j, (first_zero j).csInf_eq⟩

