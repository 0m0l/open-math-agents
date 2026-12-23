import OMAStatements.S_mo_322819
import Mathlib

namespace MO322819

open OMA.S_mo_322819

lemma abel (a : ℕ → ℂ) (z : ℂ) (N : ℕ) :
    (1 - z) * ∑ j ∈ Finset.range N, a j * z ^ (j + 1) =
      a 0 * z - a N * z ^ (N + 1) + ∑ j ∈ Finset.range N, (a (j + 1) - a j) * z ^ (j + 2) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, mul_add, ih]
    ring

lemma normB (a : ℕ → ℂ) (z : ℂ) (hz : ‖z‖ = 1) (N : ℕ) :
    ‖1 - z‖ * ‖∑ j ∈ Finset.range N, a j * z ^ (j + 1)‖ ≤
      ‖a 0‖ + ‖a N‖ + ∑ j ∈ Finset.range N, ‖a (j + 1) - a j‖ := by
  rw [← norm_mul, abel]
  have h1 : ‖a 0 * z‖ = ‖a 0‖ := by rw [norm_mul, hz, mul_one]
  have h2 : ‖a N * z ^ (N + 1)‖ = ‖a N‖ := by rw [norm_mul, norm_pow, hz, one_pow, mul_one]
  have h3 : ‖∑ j ∈ Finset.range N, (a (j + 1) - a j) * z ^ (j + 2)‖ ≤
      ∑ j ∈ Finset.range N, ‖a (j + 1) - a j‖ := by
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [norm_mul, norm_pow, hz, one_pow, mul_one]
  calc _ ≤ ‖a 0 * z - a N * z ^ (N + 1)‖ + ‖∑ j ∈ Finset.range N, (a (j + 1) - a j) * z ^ (j + 2)‖ :=
        norm_add_le _ _
    _ ≤ (‖a 0 * z‖ + ‖a N * z ^ (N + 1)‖) + ∑ j ∈ Finset.range N, ‖a (j + 1) - a j‖ :=
        add_le_add (norm_sub_le _ _) h3
    _ = _ := by rw [h1, h2]

lemma phase_norm (α : ℝ) : ‖phase α‖ = 1 := by
  unfold phase
  exact Complex.norm_exp_I_mul_ofReal _

lemma sin_lb (t : ℝ) (h1 : -(1 / 2) ≤ t) (h2 : t ≤ 1 / 2) :
    2 * |t| ≤ |Real.sin (Real.pi * t)| := by
  have hpi := Real.pi_pos
  rcases le_total 0 t with h | h
  · have := Real.mul_le_sin (x := Real.pi * t) (by positivity) (by nlinarith)
    have e : 2 / Real.pi * (Real.pi * t) = 2 * t := by field_simp
    rw [abs_of_nonneg h]
    calc 2 * t = _ := e.symm
      _ ≤ _ := this
      _ ≤ _ := le_abs_self _
  · have := Real.mul_le_sin (x := Real.pi * (-t)) (by nlinarith) (by nlinarith)
    have e : 2 / Real.pi * (Real.pi * (-t)) = 2 * (-t) := by field_simp
    rw [abs_of_nonpos h]
    rw [mul_neg, Real.sin_neg] at this
    rw [mul_neg] at e
    calc 2 * (-t) = _ := e.symm
      _ ≤ - Real.sin (Real.pi * t) := this
      _ ≤ _ := neg_le_abs _

lemma phase_lb (α : ℝ) : 4 * distanceToInt α ≤ ‖1 - phase α‖ := by
  unfold distanceToInt phase
  rw [norm_sub_rev, Complex.norm_exp_I_mul_ofReal_sub_one]
  set m : ℤ := ⌊α + 1 / 2⌋ with hm
  have h1 : (m : ℝ) ≤ α + 1 / 2 := Int.floor_le _
  have h2 : α + 1 / 2 < m + 1 := Int.lt_floor_add_one _
  have e : 2 * Real.pi * α / 2 = Real.pi * (α - m) + m * Real.pi := by ring
  rw [e, Real.sin_add_int_mul_pi]
  have := sin_lb (α - m) (by linarith) (by linarith)
  simp only [Real.norm_eq_abs, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul, abs_two]
  linarith

theorem sol : type_of% @OMA.S_mo_322819.main := by
  intro w hw hdec
  obtain ⟨M0, hM0⟩ := hdec 0
  have hM0' : ∀ x, ‖w x‖ ≤ M0 := by intro x; simpa using hM0 x
  have hM0nn : 0 ≤ M0 := (norm_nonneg _).trans (hM0' 0)
  have hd : Continuous (deriv w) := hw.continuous_deriv le_top
  obtain ⟨M1, hM1⟩ :=
    (isCompact_Icc (a := (0 : ℝ)) (b := 2)).exists_bound_of_continuousOn hd.continuousOn
  have hM1nn : 0 ≤ M1 := (norm_nonneg _).trans (hM1 0 (by simp))
  refine ⟨2 * M0 + M1 + 1, by positivity, ?_⟩
  intro α X hX
  have hD : 0 ≤ distanceToInt α := abs_nonneg _
  have hNX : ((⌊X⌋₊ : ℕ) : ℝ) ≤ X := Nat.floor_le hX.le
  have triv : ‖∑ j ∈ Finset.range ⌊X⌋₊, w (((j : ℝ) + 1) / X) * phase α ^ (j + 1)‖ ≤
      (2 * M0 + M1 + 1) * X := by
    calc _ ≤ ∑ j ∈ Finset.range ⌊X⌋₊, ‖w (((j : ℝ) + 1) / X) * phase α ^ (j + 1)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ j ∈ Finset.range ⌊X⌋₊, M0 := Finset.sum_le_sum (fun j _ => by
          rw [norm_mul, norm_pow, phase_norm, one_pow, mul_one]; exact hM0' _)
      _ = ⌊X⌋₊ * M0 := by simp
      _ ≤ X * M0 := by gcongr
      _ ≤ _ := by nlinarith
  by_cases h0 : distanceToInt α = 0
  · rw [if_pos h0]; exact triv
  · rw [if_neg h0]
    have hDpos : 0 < distanceToInt α := lt_of_le_of_ne hD (Ne.symm h0)
    have second : ‖∑ j ∈ Finset.range ⌊X⌋₊, w (((j : ℝ) + 1) / X) * phase α ^ (j + 1)‖ ≤
        (2 * M0 + M1 + 1) * (distanceToInt α)⁻¹ := by
      rcases Nat.eq_zero_or_pos ⌊X⌋₊ with hN0 | hNpos
      · rw [hN0, Finset.sum_range_zero, norm_zero]; positivity
      · have hX1 : 1 ≤ X := Nat.floor_pos.1 hNpos
        have key := normB (fun j => w (((j : ℝ) + 1) / X)) (phase α) (phase_norm α) ⌊X⌋₊
        beta_reduce at key
        have hdiff : ∀ j ∈ Finset.range ⌊X⌋₊,
            ‖w ((((j + 1 : ℕ) : ℝ) + 1) / X) - w (((j : ℝ) + 1) / X)‖ ≤ M1 * (1 / X) := by
          intro j hj
          have hj' : (j : ℝ) + 1 ≤ ⌊X⌋₊ := by exact_mod_cast Finset.mem_range.1 hj
          have := Convex.norm_image_sub_le_of_norm_deriv_le (f := w) (s := Set.Icc 0 2)
            (x := ((j : ℝ) + 1) / X) (y := (((j + 1 : ℕ) : ℝ) + 1) / X)
            (fun x _ => (hw.differentiable (by simp)).differentiableAt) hM1 (convex_Icc 0 2)
            ⟨by positivity, by rw [div_le_iff₀ hX]; linarith⟩
            ⟨by positivity, by rw [div_le_iff₀ hX]; push_cast; linarith⟩
          refine this.trans (le_of_eq ?_)
          congr 1
          rw [Real.norm_eq_abs, ← sub_div]
          push_cast
          rw [abs_of_nonneg (by ring_nf; positivity)]
          ring
        have hsum : ∑ j ∈ Finset.range ⌊X⌋₊,
            ‖w ((((j + 1 : ℕ) : ℝ) + 1) / X) - w (((j : ℝ) + 1) / X)‖ ≤ M1 := by
          calc _ ≤ ∑ j ∈ Finset.range ⌊X⌋₊, M1 * (1 / X) := Finset.sum_le_sum hdiff
            _ = ⌊X⌋₊ * (M1 * (1 / X)) := by simp
            _ ≤ X * (M1 * (1 / X)) := by gcongr
            _ = M1 := by field_simp
        have hlb := phase_lb α
        have h4 : 4 * distanceToInt α *
            ‖∑ j ∈ Finset.range ⌊X⌋₊, w (((j : ℝ) + 1) / X) * phase α ^ (j + 1)‖ ≤
            2 * M0 + M1 := by
          calc _ ≤ ‖1 - phase α‖ *
                ‖∑ j ∈ Finset.range ⌊X⌋₊, w (((j : ℝ) + 1) / X) * phase α ^ (j + 1)‖ := by
                gcongr
            _ ≤ _ := key
            _ ≤ M0 + M0 + M1 := add_le_add (add_le_add (hM0' _) (hM0' _)) hsum
            _ = _ := by ring
        rw [← div_eq_mul_inv, le_div_iff₀ hDpos]
        nlinarith [norm_nonneg (∑ j ∈ Finset.range ⌊X⌋₊, w (((j : ℝ) + 1) / X) * phase α ^ (j + 1))]
    rcases min_choice X (distanceToInt α)⁻¹ with h | h <;> rw [h]
    · exact triv
    · exact second

end MO322819

theorem OMA.solution : type_of% @OMA.S_mo_322819.main := MO322819.sol
