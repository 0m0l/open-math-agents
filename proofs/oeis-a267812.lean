import OMAStatements.S_oeis_a267812
import Mathlib

open OMA.S_oeis_a267812 PowerSeries

theorem OMA.a267812_rule : ∀ l c r : Bool,
    ruleOut 217 l c r = ((l && c) || (!c && !r) || (c && r)) := by decide

theorem OMA.a267812_s1 (i : ℤ) : cell 217 1 i = decide (¬ (i = -1 ∨ i = 0)) := by
  show ruleOut 217 (cell 217 0 (i - 1)) (cell 217 0 i) (cell 217 0 (i + 1)) = _
  rw [OMA.a267812_rule]
  show ((decide (i - 1 = 0) && decide (i = 0)) || (!decide (i = 0) && !decide (i + 1 = 0)) ||
    (decide (i = 0) && decide (i + 1 = 0))) = _
  rw [Bool.eq_iff_iff]
  simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    decide_eq_false_iff_not]
  omega

theorem OMA.a267812_s2 (t : ℕ) : ∀ i : ℤ, cell 217 (t + 2) i = decide (¬ (i = 0)) := by
  induction t with
  | zero =>
    intro i
    show ruleOut 217 (cell 217 1 (i - 1)) (cell 217 1 i) (cell 217 1 (i + 1)) = _
    rw [OMA.a267812_rule, OMA.a267812_s1, OMA.a267812_s1, OMA.a267812_s1, Bool.eq_iff_iff]
    simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
      decide_eq_false_iff_not]
    omega
  | succ t ih =>
    intro i
    show ruleOut 217 (cell 217 (t + 2) (i - 1)) (cell 217 (t + 2) i) (cell 217 (t + 2) (i + 1)) = _
    rw [OMA.a267812_rule, ih, ih, ih, Bool.eq_iff_iff]
    simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
      decide_eq_false_iff_not]
    omega

theorem OMA.a267812_geom (m : ℕ) : ∑ j ∈ Finset.range m, (2 : ℤ) ^ j = 2 ^ m - 1 := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring

theorem OMA.a267812_full (n : ℕ) :
    ∑ j ∈ Finset.range (2 * n + 1), (2 : ℤ) ^ (2 * n - j) = 2 ^ (2 * n + 1) - 1 := by
  rw [← OMA.a267812_geom (2 * n + 1), ← Finset.sum_range_reflect]
  apply Finset.sum_congr rfl
  intro j hj
  have := Finset.mem_range.mp hj
  congr 1
  omega

theorem OMA.a267812_val (t : ℕ) : a (t + 2) = 2 ^ (2 * (t + 2) + 1) - 1 - 2 ^ (t + 2) := by
  unfold a
  have h : ∀ j ∈ Finset.range (2 * (t + 2) + 1),
      (if cell 217 (t + 2) ((j : ℤ) - ((t + 2 : ℕ) : ℤ)) then (2 : ℤ) ^ (2 * (t + 2) - j) else 0) =
        (2 : ℤ) ^ (2 * (t + 2) - j) - (if j = t + 2 then (2 : ℤ) ^ (2 * (t + 2) - j) else 0) := by
    intro j _
    rw [OMA.a267812_s2]
    by_cases hj : j = t + 2
    · subst hj; simp
    · have h0 : ¬ ((j : ℤ) - ((t : ℤ) + 2) = 0) := by omega
      simp [h0, hj]
  rw [Finset.sum_congr rfl h, Finset.sum_sub_distrib, OMA.a267812_full, Finset.sum_ite_eq']
  have hm : t + 2 ∈ Finset.range (2 * (t + 2) + 1) := Finset.mem_range.mpr (by omega)
  rw [if_pos hm]
  have e : 2 * (t + 2) - (t + 2) = t + 2 := by omega
  rw [e]

theorem OMA.a267812_rec (m : ℕ) :
    a (m + 5) = 7 * a (m + 4) - 14 * a (m + 3) + 8 * a (m + 2) := by
  rw [show m + 5 = (m + 3) + 2 by ring, show m + 4 = (m + 2) + 2 by ring,
    show m + 3 = (m + 1) + 2 by ring, OMA.a267812_val, OMA.a267812_val, OMA.a267812_val,
    OMA.a267812_val]
  ring

theorem OMA.solution : type_of% @OMA.S_oeis_a267812.main := by
  have v : a 0 = 1 ∧ a 1 = 1 ∧ a 2 = 27 ∧ a 3 = 119 ∧ a 4 = 495 := by decide +kernel
  obtain ⟨v0, v1, v2, v3, v4⟩ := v
  have hr : ∀ m, (a (m + 5) : ℚ) = 7 * a (m + 4) - 14 * a (m + 3) + 8 * a (m + 2) := fun m => by
    exact_mod_cast OMA.a267812_rec m
  refine ⟨fun n hn => ?_, ?_⟩
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
    simp only [show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega,
      show m + 5 - 3 = m + 2 by omega]
    exact hr m
  · have e : ((1 - X) * (1 - 2 * X) * (1 - 4 * X) : ℚ⟦X⟧) =
        1 - X ^ 1 * C 7 + X ^ 2 * C 14 - X ^ 3 * C 8 := by
      simp only [map_ofNat]; ring
    have f : (1 - 6 * X + 34 * X ^ 2 - 64 * X ^ 3 + 32 * X ^ 4 : ℚ⟦X⟧) =
        1 - C 6 * X ^ 1 + C 34 * X ^ 2 - C 64 * X ^ 3 + C 32 * X ^ 4 := by
      simp only [map_ofNat]; ring
    rw [e, f]
    ext n
    simp only [mul_add, mul_sub, ← mul_assoc, mul_one, map_add, map_sub, coeff_mul_C, coeff_C_mul,
      coeff_mul_X_pow', coeff_X_pow, coeff_mk, coeff_one]
    rcases n.lt_or_ge 5 with h | h
    · interval_cases n <;> simp [v0, v1, v2, v3, v4] <;> norm_num
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
      simp (disch := omega) [show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega,
        show m + 5 - 3 = m + 2 by omega] <;> linarith [hr m]
