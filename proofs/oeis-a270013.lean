import OMAStatements.S_oeis_a270013

/-!
# OEIS A270013

Source: https://oeis.org/A270013 (OEIS Foundation, CC BY-SA 4.0).
Robert Price submitted the sequence and Colin Barker conjectured the formulas.
The comparison sequence is https://oeis.org/A270009, also submitted by Robert Price.
The upstream Lean statement was submitted by @jleguina.
The generating function argument adapts the coefficient proof for
https://oeis.org/A273767 by @grp06.
Proof: @grp06.
-/

namespace OMA.S_oeis_a270013

open PowerSeries

private theorem state_specializes (t : ℕ) (p : ℤ × ℤ) : state t p = stateOf 7 t p := by
  induction t generalizing p with
  | zero => rfl
  | succ t ih => simp only [state, stateOf, rule, ruleOf, ih]

private abbrev seed (p : ℤ × ℤ) := decide (p = (0, 0))

-- All three initial updates depend on the same five tests for the origin.
set_option maxHeartbeats 1200000 in
private theorem initial (p : ℤ × ℤ) :
    stateOf 7 1 p = true ∧ stateOf 5 1 p = !seed p ∧
    ruleOf 5 (!seed p) ((nbrs p).countP fun q => !seed q) = false := by
  obtain ⟨x,y⟩ := p
  by_cases h : x = 0 <;> by_cases i : x + 1 = 0 <;> by_cases j : x - 1 = 0 <;>
    by_cases k : y = 0 <;> by_cases l : y + 1 = 0 <;> by_cases m : y - 1 = 0
  all_goals first | omega |
    simp only [stateOf, seed, nbrs, List.countP_cons, List.countP_nil, Prod.mk.injEq,
      h, i, j, k, l, m, true_and, and_true, false_and, and_false, decide_true, decide_false]
      <;> decide +kernel

private def profile (t : ℕ) (_ : ℤ × ℤ) := decide (t % 2 = 1)

private theorem step {r t : ℕ} (hr : r = 5 ∨ r = 7)
    (ht : stateOf r t = profile t) : stateOf r (t+1) = profile (t+1) := by
  funext p
  rw [stateOf, ht]
  rcases hr with rfl | rfl <;> by_cases h : t % 2 = 1 <;>
    simp (disch := omega) only [profile, h, decide_true, decide_false, nbrs,
      List.countP_cons, List.countP_nil, show (t+1)%2 = 1 ↔ ¬ t%2 = 1 by omega, not_true_eq_false,
      not_false_eq_true] <;> decide +kernel

private theorem seven (t : ℕ) (ht : 0 < t) : stateOf 7 t = profile t := by
  induction t with
  | zero => omega
  | succ t ih =>
    by_cases h : t = 0
    · subst t
      exact funext fun p => (initial p).1
    · exact step (Or.inr rfl) (ih (by omega))

private theorem five (t : ℕ) (ht : 1 < t) : stateOf 5 t = profile t := by
  induction t with
  | zero => omega
  | succ t ih =>
    by_cases h : t = 1
    · subst t
      funext p
      rw [stateOf, show stateOf 5 1 = _ from funext fun q => (initial q).2.1]
      exact (initial p).2.2
    · exact step (Or.inl rfl) (ih (by omega))

private def window (t : ℕ) : ℕ :=
  ∑ x ∈ Finset.range (2*t+1), ∑ y ∈ Finset.range (2*t+1),
    if state t ((x : ℤ)-t, (y : ℤ)-t) then 1 else 0

private theorem window_pos (t : ℕ) (ht : 0 < t) :
    window t = if t%2 = 1 then (2*t+1)^2 else 0 := by
  by_cases h : t%2 = 1 <;> simp [window, state_specializes, seven t ht, profile, h, pow_two]

private theorem small_zero : a 0 = 8 := by
  change (window 1 : ℤ) - (window 0 : ℤ) = 8
  rw [window_pos 1 (by decide), show window 0 = 1 by decide +kernel]
  decide

private theorem form (R : Type*) [CommRing R] (n : ℕ) (hn : 0 < n) :
    (a n : R) = if n%2 = 1 then -(2*(n:R)+1)^2 else (2*(n:R)+3)^2 := by
  change ((↑(window (n+1)) - ↑(window n) : ℤ) : R) = _
  rw [window_pos (n+1) (by omega), window_pos n hn]
  by_cases h : n%2 = 1 <;> simp (disch := omega) only [if_pos, if_neg] <;> push_cast <;> ring

private theorem recurrence (R : Type*) [CommRing R] (n : ℕ) (hn : 5 < n) :
    (a n : R) = -(a (n-1) : R) + 2*a (n-2) + 2*a (n-3) - a (n-4) - a (n-5) := by
  by_cases h : n%2 = 1 <;>
    simp (disch := omega) only [form R, if_pos, if_neg, Nat.cast_sub] <;> push_cast <;> ring

set_option maxHeartbeats 1000000 in
private theorem generating :
    A = (8 - X + 24 * X ^ 2 + 2 * X ^ 3 - X ^ 5) * ((1 - X) ^ 2 * (1 + X) ^ 3)⁻¹ := by
  let D : ℚ⟦X⟧ := (1 - X) ^ 2 * (1 + X) ^ 3
  let N : ℚ⟦X⟧ := 8 - X + 24 * X ^ 2 + 2 * X ^ 3 - X ^ 5
  change A = N * D⁻¹
  have hD : A * D = A + A * X ^ 1 - C 2 * (A * X ^ 2) - C 2 * (A * X ^ 3) +
      A * X ^ 4 + A * X ^ 5 := by
    simp only [D, map_ofNat, pow_one]
    ring
  have hN : N = C 8 - C 1 * X ^ 1 + C 24 * X ^ 2 + C 2 * X ^ 3 - C 1 * X ^ 5 := by
    simp only [N, map_ofNat, map_one, one_mul, pow_one]
  have hprod : A * D = N := by
    apply PowerSeries.ext
    intro n
    rw [hD, hN]
    simp only [map_sub, map_add, coeff_C_mul_X_pow]
    simp only [coeff_C_mul, coeff_mul_X_pow', coeff_C, A, coeff_mk]
    by_cases hn : n < 6
    · interval_cases n <;> norm_num [small_zero] <;> simp (disch := decide) only [form ℚ] <;> norm_num
    · simp (disch := omega) only [if_pos, if_neg, mul_zero, add_zero, sub_zero]
      linarith only [recurrence ℚ n (by omega)]
  rw [← hprod, mul_assoc, PowerSeries.mul_inv_cancel D (by simp [D]), mul_one]

end OMA.S_oeis_a270013

open OMA.S_oeis_a270013 in
theorem OMA.solution : type_of% @OMA.S_oeis_a270013.main := by
  refine ⟨?_, ?_, ?_, ?_, recurrence ℤ, generating⟩
  · intro n hn
    rw [form ℚ n hn]
    rcases Nat.even_or_odd n with h | h
    · rw [h.neg_one_pow]
      obtain ⟨k, hk⟩ := h
      simp (disch := omega) only [if_neg] <;> ring
    · rw [h.neg_one_pow]
      obtain ⟨k, hk⟩ := h
      simp (disch := omega) only [if_pos] <;> ring
  · intro n hn
    simp (disch := omega) only [a, aOf, state_specializes, seven, five]
  all_goals
    rintro n hn ⟨k, hk⟩
    rw [form ℚ n hn]
    simp (disch := omega) only [if_pos, if_neg] <;> ring
