import OMAStatements.S_oeis_a294413
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.NumberTheory.Real.GoldenRatio

/-! Shorter proof of `oeis-a294413`.

Replaces the Finset pigeonhole counting and strong induction with a single
ordinary induction showing `a (i + 1) ≥ a i + 2`, `3 * n ≤ a n`, and
`b n ≤ 2 * n + 2` (since consecutive `b` values cannot skip two integers
without forcing consecutive `a` values to differ by 1). Then `(n + 1)^2 ≤ 4 * a n`
and `|a (n + 1) - φ * a n| ≤ 6 * n + 18` hold for all `n`, yielding the limit
directly via `squeeze_zero_norm`. -/

open OMA.S_oeis_a294413 Filter Real

theorem OMA.solution : type_of% @OMA.S_oeis_a294413.main := by
  intro a b h
  have H : ∀ n : ℕ, (∀ i ≤ n, a i + 2 ≤ a (i + 1)) ∧ 3 * n ≤ a n ∧
      3 * (n + 1) ≤ a (n + 1) ∧ b n ≤ 2 * n + 2 ∧ b (n + 1) ≤ 2 * n + 4 := by
    intro n
    induction n with
    | zero =>
      refine ⟨fun i hi => by simp [Nat.eq_zero_of_le_zero hi, h.a_zero, h.a_one],
        by omega, by rw [h.a_one], by rw [h.b_zero], by rw [h.b_one]⟩
    | succ n ih =>
      obtain ⟨hgap, ha0, ha1, hb0, hb1⟩ := ih
      have hrec : (a (n + 1 + 1) : ℤ) = a (n + 1) + a n - b (n + 1) + 6 := h.recurrence n
      have hstep : a (n + 1) + 3 ≤ a (n + 1 + 1) := by
        cases n with
        | zero => simp [h.a_zero, h.a_one, h.b_one] at hrec ⊢; omega
        | succ m => omega
      have hgap' : ∀ i ≤ n + 1, a i + 2 ≤ a (i + 1) := fun i hi => by
        rcases eq_or_lt_of_le hi with rfl | hlt
        · omega
        · exact hgap i (by omega)
      have hb2 : b (n + 1 + 1) ≤ 2 * (n + 1) + 4 := by
        by_contra hgt
        have mem_a : ∀ d, 1 ≤ d → d ≤ 2 → ∃ i, a i = b (n + 1) + d := fun d hd1 hd2 => by
          rcases h.cover (b (n + 1) + d) (by omega) with ha | ⟨j, hj⟩
          · exact ha
          · exfalso
            by_cases hjn : j ≤ n + 1
            · have := h.strict_b.monotone hjn; omega
            · have := h.strict_b.monotone (show n + 1 + 1 ≤ j by omega); omega
        obtain ⟨i, hi⟩ := mem_a 1 le_rfl (by omega)
        obtain ⟨j, hj⟩ := mem_a 2 (by omega) le_rfl
        have hij : i + 1 ≤ j := h.strict_a.lt_iff_lt.mp (by omega)
        have hin : i ≤ n + 1 := by
          by_contra hge
          have := h.strict_a.monotone (show n + 1 + 1 ≤ i by omega); omega
        have := hgap' i hin
        have := h.strict_a.monotone hij
        omega
      exact ⟨hgap', ha1, by omega, hb1, hb2⟩
  have hφ : 1 < goldenRatio ∧ goldenRatio < 5 / 3 :=
    ⟨one_lt_goldenRatio, by nlinarith [goldenRatio_sq, one_lt_goldenRatio]⟩
  have hbound : ∀ n : ℕ, ((n + 1 : ℝ) ^ 2 ≤ 4 * a n) ∧ ((n + 2 : ℝ) ^ 2 ≤ 4 * a (n + 1)) ∧
      |(a (n + 1) : ℝ) - goldenRatio * a n| ≤ 6 * n + 18 := by
    intro n
    induction n with
    | zero =>
      refine ⟨by rw [h.a_zero]; norm_num, by rw [h.a_one]; norm_num, ?_⟩
      rw [h.a_zero, h.a_one, abs_le]
      push_cast
      constructor <;> linarith [hφ.1, hφ.2]
    | succ n ih =>
      have hrec : (a (n + 2) : ℝ) = a (n + 1) + a n - b (n + 1) + 6 := by
        exact_mod_cast h.recurrence n
      have ha_step : (a (n + 1) : ℝ) + n + 2 ≤ a (n + 2) := by
        have := (H n).2.1
        have := (H n).2.2.2.2
        have := h.recurrence n
        exact_mod_cast (show a (n + 1) + n + 2 ≤ a (n + 2) by omega)
      have hb_le : (b (n + 1) : ℝ) ≤ 2 * n + 4 := by exact_mod_cast (H n).2.2.2.2
      refine ⟨by push_cast; linarith [ih.2.1], by push_cast; nlinarith [ih.2.1, ha_step], ?_⟩
      have hd : (a (n + 2) : ℝ) - goldenRatio * a (n + 1) =
          (1 - goldenRatio) * ((a (n + 1) : ℝ) - goldenRatio * a n) + (6 - b (n + 1)) := by
        rw [hrec]; nlinarith [goldenRatio_sq]
      rw [hd]
      have h1 : |1 - goldenRatio| ≤ 2 / 3 := by rw [abs_le]; constructor <;> linarith [hφ.1, hφ.2]
      have h2 : |(6 : ℝ) - b (n + 1)| ≤ 2 * n + 6 := by
        rw [abs_le]; constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (b (n + 1))]
      have h3 := (abs_add_le _ _).trans (add_le_add
        ((abs_mul _ _).le.trans (mul_le_mul h1 ih.2.2 (abs_nonneg _) (by norm_num))) h2)
      push_cast
      linarith
  change Tendsto (fun n : ℕ => (a (n + 1) : ℝ) / a n) atTop (nhds goldenRatio)
  refine tendsto_sub_nhds_zero_iff.mp (squeeze_zero_norm (fun n => ?_)
    ((tendsto_const_div_atTop_nhds_zero_nat 72).comp (tendsto_add_atTop_nat 1)))
  have ha_pos : (0 : ℝ) < a n := by nlinarith [(hbound n).1, Nat.cast_nonneg (α := ℝ) n]
  rw [Real.norm_eq_abs,
    show (a (n + 1) : ℝ) / a n - goldenRatio = ((a (n + 1) : ℝ) - goldenRatio * a n) / a n by
      field_simp,
    abs_div, abs_of_pos ha_pos]
  simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
  rw [div_le_div_iff₀ ha_pos (by positivity)]
  nlinarith [(hbound n).1, (hbound n).2.2, Nat.cast_nonneg (α := ℝ) n]
