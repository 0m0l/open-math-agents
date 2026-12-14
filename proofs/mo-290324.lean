import OMAStatements.S_mo_290324

open scoped BigOperators
open OMA.S_mo_290324

private lemma integral_cos_pow_two_pi (d : ℕ) :
    (∫ φ in (0 : ℝ)..2 * Real.pi, Real.cos φ ^ d) = cosineMoment d := by
  induction d using Nat.strongRecOn with
  | ind d ih =>
    match d with
    | 0 =>
      simp [cosineMoment]
    | 1 =>
      simp [cosineMoment]
    | n + 2 =>
      rw [integral_cos_pow]
      simp only [Real.sin_two_pi, mul_zero, Real.sin_zero, sub_self, zero_div, zero_add]
      rw [ih n (by omega)]
      dsimp only [cosineMoment]
      have hmod : (n + 2) % 2 = n % 2 := by omega
      rw [hmod]
      split_ifs with heven
      · have hdiv : (n + 2) / 2 = n / 2 + 1 := by omega
        rw [hdiv, Finset.prod_range_succ]
        have hn : (2 : ℝ) * (n / 2 : ℕ) = (n : ℝ) := by
          exact_mod_cast (by omega : 2 * (n / 2) = n)
        rw [hn]
        ring
      · ring

theorem OMA.solution : type_of% @OMA.S_mo_290324.main := by
  intro a b hb1 hb0
  let coeff (ij : ℕ × ℕ) : ℝ :=
    ((-1) ^ ij.1 * a ^ (2 * ij.1 + 1) / (Nat.factorial (2 * ij.1 + 1) : ℝ)) * (-b) ^ ij.2
  let F (ij : ℕ × ℕ) (φ : ℝ) : ℝ := coeff ij * Real.cos φ ^ (2 * ij.1 + 1 + ij.2)
  let bound (ij : ℕ × ℕ) (_ : ℝ) : ℝ :=
    (|a| ^ (2 * ij.1 + 1) / (Nat.factorial (2 * ij.1 + 1) : ℝ)) * (-b) ^ ij.2
  have hnb_pos : 0 < -b := by linarith
  have hsum_sin_abs : Summable (fun i : ℕ => |a| ^ (2 * i + 1) / (Nat.factorial (2 * i + 1) : ℝ)) := by
    have hinj : Function.Injective (fun i : ℕ => 2 * i + 1) := fun i j h => by
      dsimp only at h
      omega
    exact (Real.summable_pow_div_factorial |a|).comp_injective hinj
  have hsum_geom : Summable (fun j : ℕ => (-b) ^ j) :=
    summable_geometric_of_lt_one hnb_pos.le (by linarith)
  have hbound_sum : Summable (fun ij : ℕ × ℕ => bound ij 0) :=
    hsum_sin_abs.mul_of_nonneg hsum_geom (fun _ => by positivity) (fun _ => by positivity)
  have hF_bound : ∀ (ij : ℕ × ℕ) (φ : ℝ), ‖F ij φ‖ ≤ bound ij φ := by
    intro ij φ
    dsimp only [F, coeff, bound]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
      one_mul, abs_pow, Nat.abs_cast, abs_pow, abs_of_pos hnb_pos, abs_pow]
    have hcos : |Real.cos φ| ^ (2 * ij.1 + 1 + ij.2) ≤ 1 :=
      pow_le_one₀ (abs_nonneg _) (Real.abs_cos_le_one φ)
    calc
      |a| ^ (2 * ij.1 + 1) / (Nat.factorial (2 * ij.1 + 1) : ℝ) * (-b) ^ ij.2 *
          |Real.cos φ| ^ (2 * ij.1 + 1 + ij.2)
          ≤ |a| ^ (2 * ij.1 + 1) / (Nat.factorial (2 * ij.1 + 1) : ℝ) * (-b) ^ ij.2 * 1 := by
            gcongr
      _ = |a| ^ (2 * ij.1 + 1) / (Nat.factorial (2 * ij.1 + 1) : ℝ) * (-b) ^ ij.2 := mul_one _
  have hlim : ∀ φ : ℝ,
      HasSum (fun ij : ℕ × ℕ => F ij φ) (Real.sin (a * Real.cos φ) / (1 + b * Real.cos φ)) := by
    intro φ
    have hsin : HasSum (fun i : ℕ =>
        (-1) ^ i * (a * Real.cos φ) ^ (2 * i + 1) / (Nat.factorial (2 * i + 1) : ℝ))
        (Real.sin (a * Real.cos φ)) :=
      Real.hasSum_sin (a * Real.cos φ)
    have hnorm : ‖-b * Real.cos φ‖ < 1 := by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by linarith : 0 < -b)]
      have h1 : |Real.cos φ| ≤ 1 := Real.abs_cos_le_one φ
      nlinarith
    have hgeom : HasSum (fun j : ℕ => (-b * Real.cos φ) ^ j) (1 + b * Real.cos φ)⁻¹ := by
      have h := hasSum_geometric_of_norm_lt_one hnorm
      have heq : 1 - -b * Real.cos φ = 1 + b * Real.cos φ := by ring
      rwa [heq] at h
    have hprod_sum : Summable (fun ij : ℕ × ℕ =>
        ((-1) ^ ij.1 * (a * Real.cos φ) ^ (2 * ij.1 + 1) / (Nat.factorial (2 * ij.1 + 1) : ℝ)) *
          (-b * Real.cos φ) ^ ij.2) := by
      refine Summable.of_norm_bounded (g := fun ij => bound ij 0) hbound_sum ?_
      intro ij
      have heq :
          ((-1) ^ ij.1 * (a * Real.cos φ) ^ (2 * ij.1 + 1) / (Nat.factorial (2 * ij.1 + 1) : ℝ)) *
            (-b * Real.cos φ) ^ ij.2 = F ij φ := by
        dsimp only [F, coeff]
        rw [mul_pow, mul_pow, pow_add]
        ring
      rw [heq]
      exact hF_bound ij φ
    have hmul := hsin.mul hgeom hprod_sum
    rw [div_eq_mul_inv]
    refine hmul.congr_fun ?_
    intro ij
    dsimp only [F, coeff]
    rw [mul_pow, mul_pow, pow_add]
    ring
  have hswap := intervalIntegral.hasSum_integral_of_dominated_convergence
    (μ := MeasureTheory.volume) (a := (0 : ℝ)) (b := 2 * Real.pi)
    bound
    (fun ij => (by dsimp only [F]; fun_prop : Continuous (F ij)).aestronglyMeasurable)
    (fun ij => Filter.Eventually.of_forall fun φ _ => hF_bound ij φ)
    (Filter.Eventually.of_forall fun _ _ => hbound_sum)
    (by simpa [bound] using intervalIntegrable_const (c := ∑' n : ℕ × ℕ, bound n 0))
    (Filter.Eventually.of_forall fun φ _ => hlim φ)
  refine hswap.congr_fun ?_
  intro ij
  dsimp only [F, coeff]
  rw [intervalIntegral.integral_const_mul, integral_cos_pow_two_pi]
