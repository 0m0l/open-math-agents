import OMAStatements.S_oeis_a267359
import Mathlib

open OMA.S_oeis_a267359 PowerSeries

private theorem rule : ∀ l c r : Bool,
    ruleOut 125 l c r = (!r || (c && !l) || (!c && l)) := by decide

/-- Even rows are ON at `-(t - 6)` and on `-t .. -(t - 4)` (nonpositive positions only); odd rows
are OFF on `-(t - 2) .. -(t - 4)` and at `-t` (negative positions only). -/
private theorem pat (t : ℕ) : ∀ i : ℤ, cell 125 t i =
    decide ((t % 2 = 0 ∧ i ≤ 0 ∧ (-i = (t : ℤ) - 6 ∨ ((t : ℤ) - 4 ≤ -i ∧ -i ≤ (t : ℤ)))) ∨
      (t % 2 = 1 ∧ ¬ (i ≤ -1 ∧ (((t : ℤ) - 4 ≤ -i ∧ -i ≤ (t : ℤ) - 2) ∨ -i = (t : ℤ))))) := by
  induction t with
  | zero =>
    intro i
    show decide (i = 0) = _
    rw [Bool.eq_iff_iff]
    push_cast
    simp only [decide_eq_true_eq, true_and, false_and, or_false]
    omega
  | succ t ih =>
    intro i
    show ruleOut 125 (cell 125 t (i - 1)) (cell 125 t i) (cell 125 t (i + 1)) = _
    rw [rule, ih, ih, ih, Bool.eq_iff_iff]
    simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
      decide_eq_false_iff_not]
    push_cast
    omega

private theorem geom (m : ℕ) : 9 * ∑ j ∈ Finset.range m, (10 : ℤ) ^ j = 10 ^ m - 1 := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, mul_add, ih, pow_succ]; ring

private theorem full (n : ℕ) :
    9 * ∑ j ∈ Finset.range (2 * n + 1), (10 : ℤ) ^ (2 * n - j) = 10 ^ (2 * n + 1) - 1 := by
  rw [← geom (2 * n + 1), ← Finset.sum_range_reflect]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  have := Finset.mem_range.mp hj
  congr 1
  omega

/-- Even rows from 6 on read `1111101` followed by zeros. -/
private theorem evenRow (s : ℕ) : a (2 * s + 6) = 1111101 * 10 ^ (4 * s + 6) := by
  unfold a
  have h : ∀ j ∈ Finset.range (2 * (2 * s + 6) + 1),
      (if cell 125 (2 * s + 6) ((j : ℤ) - ((2 * s + 6 : ℕ) : ℤ)) then
        (10 : ℤ) ^ (2 * (2 * s + 6) - j) else 0) =
        (if j = 0 then (10 : ℤ) ^ (4 * s + 12) else 0) + (if j = 1 then (10 : ℤ) ^ (4 * s + 11) else 0)
          + (if j = 2 then (10 : ℤ) ^ (4 * s + 10) else 0) + (if j = 3 then (10 : ℤ) ^ (4 * s + 9) else 0)
          + (if j = 4 then (10 : ℤ) ^ (4 * s + 8) else 0) + (if j = 6 then (10 : ℤ) ^ (4 * s + 6) else 0) := by
    intro j _
    rw [pat]
    simp only [decide_eq_true_eq]
    split_ifs <;> first
      | omega
      | (simp only [add_zero, zero_add]; congr 1; omega)
  rw [Finset.sum_congr rfl h]
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_range]
  split_ifs <;> first
    | omega
    | ring

/-- Odd rows from 5 on read `0100011...1`. -/
private theorem oddRow (s : ℕ) : 9 * a (2 * s + 5) = 9001 * 10 ^ (4 * s + 6) - 1 := by
  unfold a
  have h : ∀ j ∈ Finset.range (2 * (2 * s + 5) + 1),
      (if cell 125 (2 * s + 5) ((j : ℤ) - ((2 * s + 5 : ℕ) : ℤ)) then
        (10 : ℤ) ^ (2 * (2 * s + 5) - j) else 0) =
        (10 : ℤ) ^ (2 * (2 * s + 5) - j) -
        ((if j = 0 then (10 : ℤ) ^ (4 * s + 10) else 0) + (if j = 2 then (10 : ℤ) ^ (4 * s + 8) else 0)
          + (if j = 3 then (10 : ℤ) ^ (4 * s + 7) else 0) + (if j = 4 then (10 : ℤ) ^ (4 * s + 6) else 0)) := by
    intro j _
    apply eq_sub_of_add_eq
    rw [pat]
    simp only [decide_eq_true_eq]
    split_ifs <;> first
      | omega
      | (simp only [add_zero, zero_add]; done)
      | (simp only [add_zero, zero_add]; congr 1; omega)
  rw [Finset.sum_congr rfl h, Finset.sum_sub_distrib, mul_sub, full]
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_range]
  split_ifs <;> first
    | omega
    | ring

private theorem small : a 0 = 1 ∧ a 1 = 11 ∧ a 2 = 11100 ∧ a 3 = 101111 ∧ a 4 = 111110000 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
  · unfold a
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, pat]
    simp

private theorem rowRec (m : ℕ) : a (m + 9) = 10001 * a (m + 7) - 10000 * a (m + 5) := by
  rcases Nat.even_or_odd' m with ⟨s, hs | hs⟩
  · subst hs
    have h1 := oddRow (s + 2)
    have h2 := oddRow (s + 1)
    have h3 := oddRow s
    rw [show 2 * (s + 2) + 5 = 2 * s + 9 by ring, show 4 * (s + 2) + 6 = (4 * s + 6) + 8 by ring,
      pow_add] at h1
    rw [show 2 * (s + 1) + 5 = 2 * s + 7 by ring, show 4 * (s + 1) + 6 = (4 * s + 6) + 4 by ring,
      pow_add] at h2
    linarith
  · subst hs
    have h1 := evenRow (s + 2)
    have h2 := evenRow (s + 1)
    have h3 := evenRow s
    rw [show 2 * (s + 2) + 6 = 2 * s + 1 + 9 by ring, show 4 * (s + 2) + 6 = (4 * s + 6) + 8 by ring,
      pow_add] at h1
    rw [show 2 * (s + 1) + 6 = 2 * s + 1 + 7 by ring, show 4 * (s + 1) + 6 = (4 * s + 6) + 4 by ring,
      pow_add] at h2
    rw [show 2 * s + 6 = 2 * s + 1 + 5 by ring] at h3
    linarith

theorem OMA.solution : type_of% @OMA.S_oeis_a267359.main := by
  have recurrence (n : ℕ) (hn : 9 ≤ n) :
      (a n : ℚ) = 10001 * a (n - 2) - 10000 * a (n - 4) := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 9 := ⟨n - 9, by omega⟩
    exact_mod_cast rowRec m
  refine ⟨recurrence, ?_⟩
  let f := PowerSeries.mk (fun n => (a n : ℚ))
  change f * _ = _
  rw [show f * ((1 - X) * (1 + X) * (1 - 100 * X) * (1 + 100 * X)) =
    f - 10001 * (f * X ^ 2) + 10000 * (f * X ^ 4) by ring]
  have scale (n k : ℕ) [k.AtLeastTwo] (p : ℚ⟦X⟧) :
      coeff n (OfNat.ofNat k * p) = (OfNat.ofNat k : ℚ) * coeff n p := by
    rw [← map_ofNat (C (R := ℚ)) k, coeff_C_mul]
  ext n
  simp only [map_add, map_sub, scale, coeff_mul_X_pow', coeff_X_pow, coeff_X,
    coeff_one, f, coeff_mk]
  by_cases hn : 9 ≤ n
  · simp (disch := omega) only [if_pos, if_neg]
    linarith [recurrence n hn]
  · obtain ⟨v0, v1, v2, v3, v4⟩ := small
    have v5 := oddRow 0
    have v6 := evenRow 0
    have v7 := oddRow 1
    have v8 := evenRow 1
    norm_num at v5 v6 v7 v8
    interval_cases n <;> norm_num [*] <;> norm_cast
