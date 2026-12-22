import OMAStatements.S_mo_445289
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Algebra.BigOperators.Intervals

open OMA.S_mo_445289 Filter Asymptotics

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_445289.main) := by
  intro h
  let χ : DirichletCharacter ℂ 1 := 1
  have hχ (n : ℕ) : χ (n : ZMod 1) = 1 := by
    rw [Subsingleton.elim (n : ZMod 1) 1, map_one]
  let a (n : ℕ) : ℂ := (ArithmeticFunction.moebius n : ℂ)
  have ha (n : ℕ) : ‖a n‖ ≤ 1 := by
    dsimp [a]
    rw [Complex.norm_intCast]
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := n)
  let m (n : ℕ) := M n χ
  have hm0 : m 0 = 0 := by simp [m, M]
  have hms (n : ℕ) : m (n+1) = m n + a (n+1) := by
    simp only [m, M, hχ, mul_one, a]
    rw [Finset.sum_Icc_succ_top (by omega)]
  have hm (n : ℕ) : ‖m n‖ ≤ n := by
    induction n with
    | zero => simp [hm0]
    | succ n ih =>
      rw [hms]
      exact_mod_cast (show ‖m n + a (n+1)‖ ≤ (n : ℝ) + 1 from
        (norm_add_le _ _).trans (add_le_add ih (ha _)))
  let A (n : ℕ) : ℂ := m n / (n : ℂ)
  have hA0 : A 0 = 0 := by simp [A]
  have hA (n : ℕ) : ‖A n‖ ≤ 1 := by
    by_cases hn : n = 0
    · simp [hn, hA0]
    · change ‖m n / (n : ℂ)‖ ≤ 1
      rw [norm_div, Complex.norm_natCast, div_le_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero hn), one_mul]
      exact hm n
  have hAm (n : ℕ) : A n * (n : ℂ) = m n := by
    by_cases hn : n = 0
    · simp [hn, hm0]
    · exact div_mul_cancel₀ _ (by exact_mod_cast hn)
  have hD (n : ℕ) : A (n+1) - A n = (a (n+1) - A n) / ((n+1 : ℕ) : ℂ) := by
    have hn : ((n+1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    apply (eq_div_iff hn).2
    rw [sub_mul, hAm, hms, Nat.cast_add, Nat.cast_one, mul_add, hAm]
    ring
  have hDn (n : ℕ) : ‖A (n+1) - A n‖ ≤ 2 / ((n+1 : ℕ) : ℝ) := by
    rw [hD, norm_div, Complex.norm_natCast]
    gcongr
    exact (norm_sub_le _ _).trans (by linarith [ha (n+1), hA n])
  let F (n : ℕ) : ℂ := ∑ k ∈ Finset.Icc 1 n, (-1 : ℂ) ^ (k-1) * A k
  have hFs (n : ℕ) : F (n+1) = F n + (-1 : ℂ)^n * A (n+1) := by
    simp only [F]
    rw [Finset.sum_Icc_succ_top (by omega)]
    simp
  let G (n : ℕ) : ℂ := F n + (-1 : ℂ)^n * A n / 2
  have hGs (n : ℕ) : G (n+1) = G n + (-1 : ℂ)^n * (A (n+1) - A n) / 2 := by
    dsimp only [G]
    rw [hFs, pow_succ]
    ring
  have hg (n : ℕ) : ‖G n‖ ≤ (harmonic n : ℝ) := by
    induction n with
    | zero => simp [G, F, hA0]
    | succ n ih =>
      rw [hGs, harmonic_succ, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast]
      refine (norm_add_le _ _).trans (add_le_add ih ?_)
      rw [norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Complex.norm_two]
      calc
        _ ≤ (2 / ((n+1 : ℕ) : ℝ)) / 2 := by gcongr; exact hDn n
        _ = _ := by ring
  have hf (n : ℕ) : ‖F n‖ ≤ (harmonic n : ℝ) + 1 := by
    have he : F n = G n - (-1 : ℂ)^n * A n / 2 := by dsimp [G]; ring
    rw [he]
    refine (norm_sub_le _ _).trans (add_le_add (hg n) ?_)
    rw [norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Complex.norm_two]
    linarith [hA n]
  have hfx (x : ℝ) (hx : 1 ≤ x) : ‖f x χ‖ ≤ 2 + Real.log x := by
    have he : f x χ = F ⌊x⌋₊ := by
      simp only [f, F, hχ, map_one, mul_one, A, m, mul_div_assoc]
    rw [he]
    linarith [hf ⌊x⌋₊, harmonic_floor_le_one_add_log x hx]
  obtain ⟨c, hc, hh⟩ := h 1 (by decide) χ DirichletCharacter.isPrimitive_one_level_one (1/4) (by norm_num)
  have hpow : (1 : ℝ)/2 - 1/4 = 1/4 := by norm_num
  rw [hpow] at hh
  have hl := isLittleO_log_rpow_atTop (r := (1:ℝ)/4) (by norm_num)
  have hk : (fun _ : ℝ => (2:ℝ)) =o[atTop] (fun x : ℝ => x ^ ((1:ℝ)/4)) :=
    (isLittleO_const_id_atTop (2:ℝ)).comp_tendsto (tendsto_rpow_atTop (by norm_num))
  have hb := (hk.add hl).bound (show 0 < c/2 by positivity)
  apply hh
  filter_upwards [hb, eventually_ge_atTop (1:ℝ)] with x hx hx1
  have hp : 0 < x ^ ((1:ℝ)/4) := Real.rpow_pos_of_pos (by linarith) _
  have hl0 : 0 ≤ Real.log x := Real.log_nonneg hx1
  change ‖(2:ℝ) + Real.log x‖ ≤ _ at hx
  rw [Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg hp.le] at hx
  exact not_le.mpr (lt_of_le_of_lt (hfx x hx1) (by nlinarith))
