import OMAStatements.S_mo_230163

/-!
Credit: @bigdegenenergy.

H1 evaluates the two-mode mean square exactly, including coalescing frequencies.
For the full product, each subset A contributes a mode with frequency λ_A, the sum
of its log primes. The square expands into ordered pairwise interference terms.
The diagonal contributes exactly 2^R T. The two-mode formula bounds each real
interference integral from above by 1 / max (1/T) |λ_A - λ_B|.
H2 is the remaining arithmetic bound on the sum of these positive weights at
T = 3^R. Unlike the original mean square it involves no oscillatory cancellation.
-/

namespace OMA.R_mo_230163_R1

open scoped BigOperators ComplexConjugate
open MeasureTheory

/-- Exact mean-square formula for the sum of two unit-amplitude modes. -/
def H1 : Prop :=
  ∀ a b T : ℝ,
    (∫ t in (0 : ℝ)..T,
      ‖Complex.exp (((t * a : ℝ) : ℂ) * Complex.I) +
        Complex.exp (((t * b : ℝ) : ℂ) * Complex.I)‖ ^ 2) =
      2 * T + 2 * (if a = b then T else Real.sin (T * (a - b)) / (a - b))

/-- Truncated reciprocal-spacing bound over distinct ordered pairs of prime subsets. -/
def H2 : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∃ R₀ : ℕ, ∀ R : ℕ, R₀ ≤ R →
    (∑ A ∈ (Finset.range R).powerset, ∑ B ∈ ((Finset.range R).powerset.erase A),
      (max ((3 : ℝ) ^ R)⁻¹
        |(∑ j ∈ A, Real.log (Nat.nth Nat.Prime j : ℝ)) -
          (∑ j ∈ B, Real.log (Nat.nth Nat.Prime j : ℝ))|)⁻¹) ≤ K * (6 : ℝ) ^ R

section

private lemma mode_cross (t a b : ℝ) :
    (Complex.exp (((t * a : ℝ) : ℂ) * Complex.I) *
      conj (Complex.exp (((t * b : ℝ) : ℂ) * Complex.I))).re = Real.cos (t * (a - b)) := by
  rw [← Complex.exp_conj, ← Complex.exp_add]
  convert Complex.exp_ofReal_mul_I_re (t * (a - b)) using 3
  push_cast
  simp
  ring

private lemma two_mode_split (a b T : ℝ) :
    (∫ t in (0 : ℝ)..T,
      ‖Complex.exp (((t * a : ℝ) : ℂ) * Complex.I) +
        Complex.exp (((t * b : ℝ) : ℂ) * Complex.I)‖ ^ 2) =
      2 * T + 2 * ∫ t in (0 : ℝ)..T, Real.cos (t * (a - b)) := by
  have h (t : ℝ) :
      ‖Complex.exp (((t * a : ℝ) : ℂ) * Complex.I) +
        Complex.exp (((t * b : ℝ) : ℂ) * Complex.I)‖ ^ 2 =
        2 + 2 * Real.cos (t * (a - b)) := by
    rw [Complex.sq_norm, Complex.normSq_add, mode_cross, ← Complex.sq_norm,
      ← Complex.sq_norm, Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I]
    ring
  simp_rw [h]
  have hc : Continuous (fun t : ℝ => Real.cos (t * (a - b))) :=
    Real.continuous_cos.comp (continuous_id.mul continuous_const)
  have hconst : IntervalIntegrable (fun _ : ℝ => (2 : ℝ)) volume 0 T :=
    continuous_const.intervalIntegrable _ _
  have hmul : IntervalIntegrable (fun t : ℝ => 2 * Real.cos (t * (a - b))) volume 0 T :=
    (continuous_const.mul hc).intervalIntegrable _ _
  rw [intervalIntegral.integral_add hconst hmul, intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul]
  simp [mul_comm]

/-- The two-frequency special case is unconditional. -/
theorem two_mode_identity : H1 := by
  intro a b T
  rw [two_mode_split]
  by_cases hab : a = b
  · simp [hab]
  · rw [if_neg hab, intervalIntegral.integral_comp_mul_right Real.cos (sub_ne_zero.mpr hab),
      integral_cos]
    simp [div_eq_mul_inv, mul_comm]

private lemma kernel_le (h₁ : H1) (T d : ℝ) (hT : 0 < T) :
    (∫ t in (0 : ℝ)..T, Real.cos (t * d)) ≤ (max T⁻¹ |d|)⁻¹ := by
  have hcos : Continuous (fun t : ℝ => Real.cos (t * d)) :=
    Real.continuous_cos.comp (continuous_id.mul continuous_const)
  have htime : (∫ t in (0 : ℝ)..T, Real.cos (t * d)) ≤ T := by
    calc
      _ ≤ ∫ _ in (0 : ℝ)..T, (1 : ℝ) :=
        intervalIntegral.integral_mono_on hT.le (hcos.intervalIntegrable _ _)
          (continuous_const.intervalIntegrable _ _) (fun t _ => Real.cos_le_one _)
      _ = _ := by simp
  rcases le_total |d| T⁻¹ with h | h
  · simpa [max_eq_left h] using htime
  · rw [max_eq_right h]
    have hd : d ≠ 0 := by
      intro hz
      have hp := inv_pos.mpr hT
      simp [hz] at h
      linarith
    have hval := h₁ d 0 T
    rw [two_mode_split, sub_zero, if_neg hd] at hval
    have hvalue : (∫ t in (0 : ℝ)..T, Real.cos (t * d)) = Real.sin (T * d) / d := by
      linarith
    calc
      _ = Real.sin (T * d) / d := hvalue
      _ ≤ |Real.sin (T * d) / d| := le_abs_self _
      _ ≤ |d|⁻¹ := by
        rw [abs_div, ← one_div]
        exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (abs_nonneg _)

private lemma mode_expansion (R : ℕ) (t : ℝ) :
    OMA.S_mo_230163.P R t = ∑ A ∈ (Finset.range R).powerset,
      Complex.exp (((t * ∑ j ∈ A, Real.log (Nat.nth Nat.Prime j : ℝ) : ℝ) : ℂ) * Complex.I) := by
  classical
  unfold OMA.S_mo_230163.P
  rw [Finset.prod_one_add]
  apply Finset.sum_congr rfl
  intro A _
  rw [← Complex.exp_sum]
  congr 1
  push_cast
  rw [Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  ring

private lemma norm_modes (s : Finset (Finset ℕ)) (l : Finset ℕ → ℝ) (t : ℝ) :
    ‖∑ A ∈ s, Complex.exp (((t * l A : ℝ) : ℂ) * Complex.I)‖ ^ 2 =
      ∑ A ∈ s, ∑ B ∈ s, Real.cos (t * (l A - l B)) := by
  let z : Finset ℕ → ℂ := fun A => Complex.exp (((t * l A : ℝ) : ℂ) * Complex.I)
  change ‖∑ A ∈ s, z A‖ ^ 2 = _
  calc
    _ = ((∑ A ∈ s, z A) * conj (∑ B ∈ s, z B)).re := by
      rw [Complex.mul_conj, Complex.ofReal_re, Complex.sq_norm]
    _ = (∑ A ∈ s, ∑ B ∈ s, z A * conj (z B)).re := by
      rw [map_sum, Finset.sum_mul]
      simp_rw [Finset.mul_sum]
    _ = _ := by
      change Complex.reAddGroupHom (∑ A ∈ s, ∑ B ∈ s, z A * conj (z B)) = _
      simp_rw [map_sum]
      apply Finset.sum_congr rfl
      intro A _
      apply Finset.sum_congr rfl
      intro B _
      exact mode_cross t (l A) (l B)

theorem main : H1 → H2 → type_of% @OMA.S_mo_230163.main := by
  classical
  intro h₁ h₂
  obtain ⟨K, hK, R₀, hR₀⟩ := h₂
  refine ⟨3, by norm_num, 1 + K, by linarith, R₀, ?_⟩
  intro R hR
  let s := (Finset.range R).powerset
  let l : Finset ℕ → ℝ := fun A => ∑ j ∈ A, Real.log (Nat.nth Nat.Prime j : ℝ)
  let T : ℝ := 3 ^ R
  have hT : 0 < T := by dsimp [T]; positivity
  change OMA.S_mo_230163.energy R T ≤ (1 + K) * (2 : ℝ) ^ R * T
  have hc (A B : Finset ℕ) : Continuous (fun t : ℝ => Real.cos (t * (l A - l B))) :=
    Real.continuous_cos.comp (continuous_id.mul continuous_const)
  have hexp (t : ℝ) : ‖OMA.S_mo_230163.P R t‖ ^ 2 =
      ∑ A ∈ s, ∑ B ∈ s, Real.cos (t * (l A - l B)) := by
    rw [mode_expansion]
    exact norm_modes s l t
  unfold OMA.S_mo_230163.energy
  simp_rw [hexp]
  rw [intervalIntegral.integral_finsetSum (fun A _ =>
    (continuous_finsetSum s (fun B _ => hc A B)).intervalIntegrable _ _)]
  simp_rw [intervalIntegral.integral_finsetSum (fun B (_ : B ∈ s) => (hc _ B).intervalIntegrable _ _)]
  have hcard : (s.card : ℝ) = (2 : ℝ) ^ R := by
    simp [s, Finset.card_powerset]
  calc
    _ ≤ ∑ A ∈ s, (T + ∑ B ∈ s.erase A, (max T⁻¹ |l A - l B|)⁻¹) := by
      apply Finset.sum_le_sum
      intro A hA
      rw [← Finset.add_sum_erase s _ hA]
      apply add_le_add
      · simp
      · exact Finset.sum_le_sum (fun B _ => kernel_le h₁ T (l A - l B) hT)
    _ = (2 : ℝ) ^ R * T + ∑ A ∈ s, ∑ B ∈ s.erase A, (max T⁻¹ |l A - l B|)⁻¹ := by
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hcard]
    _ ≤ (2 : ℝ) ^ R * T + K * (6 : ℝ) ^ R :=
      add_le_add_right (hR₀ R hR) _
    _ = _ := by
      dsimp [T]
      rw [show (6 : ℝ) = 2 * 3 by norm_num, mul_pow]
      ring

end

end OMA.R_mo_230163_R1
