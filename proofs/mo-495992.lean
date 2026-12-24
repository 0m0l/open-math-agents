import OMAStatements.S_mo_495992
import Mathlib

open Real Complex
open OMA.S_mo_495992

private lemma cpow_pos_real_add (a : ℝ) (ha : 0 < a) (x y : ℂ) :
    (a : ℂ) ^ (x + y) = (a : ℂ) ^ x * (a : ℂ) ^ y :=
  Complex.cpow_add x y (Complex.ofReal_ne_zero.mpr ha.ne')

private lemma gammaR_mul_gammaR_add_one (s : ℂ) :
    gammaR s * gammaR (s + 1) = gammaC s := by
  unfold gammaR gammaC
  have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
  have h2_pos : (0 : ℝ) < 2 := by norm_num
  have hdup : Complex.Gamma (s / 2) * Complex.Gamma (s / 2 + 1 / 2) =
      Complex.Gamma s * (2 : ℂ) ^ (1 - s) * (Real.pi : ℂ) ^ (1 / 2 : ℂ) := by
    have h := Complex.Gamma_mul_Gamma_add_half (s / 2)
    have h2s : 2 * (s / 2) = s := by ring
    rw [h2s] at h
    have hsqrt : (Real.sqrt Real.pi : ℂ) = (Real.pi : ℂ) ^ (1 / 2 : ℂ) := by
      rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow Real.pi_pos.le]; norm_num
    rw [hsqrt] at h
    exact h
  have hs1 : (s + 1) / 2 = s / 2 + 1 / 2 := by ring
  rw [hs1]
  calc (Real.pi : ℂ) ^ (-s / 2) * Complex.Gamma (s / 2) *
        ((Real.pi : ℂ) ^ (-(s + 1) / 2) * Complex.Gamma (s / 2 + 1 / 2))
      = ((Real.pi : ℂ) ^ (-s / 2) * (Real.pi : ℂ) ^ (-(s + 1) / 2)) *
          (Complex.Gamma (s / 2) * Complex.Gamma (s / 2 + 1 / 2)) := by ring
    _ = (Real.pi : ℂ) ^ (-s - 1 / 2) *
          (Complex.Gamma s * (2 : ℂ) ^ (1 - s) * (Real.pi : ℂ) ^ (1 / 2 : ℂ)) := by
          rw [← cpow_pos_real_add Real.pi hpi_pos, hdup]
          congr 2; ring
    _ = ((Real.pi : ℂ) ^ (-s - 1 / 2) * (Real.pi : ℂ) ^ (1 / 2 : ℂ)) *
          (2 : ℂ) ^ (1 - s) * Complex.Gamma s := by ring
    _ = (Real.pi : ℂ) ^ (-s) * ((2 : ℂ) ^ (1 : ℂ) * (2 : ℂ) ^ (-s)) * Complex.Gamma s := by
          rw [← cpow_pos_real_add Real.pi hpi_pos]
          have h1 : (2 : ℂ) ^ (1 - s) = (2 : ℂ) ^ (1 : ℂ) * (2 : ℂ) ^ (-s) := by
            have := cpow_pos_real_add 2 h2_pos 1 (-s)
            simpa [sub_eq_add_neg] using this
          rw [h1]; congr 2; ring
    _ = 2 * ((2 * Real.pi : ℝ) : ℂ) ^ (-s) * Complex.Gamma s := by
          rw [Complex.cpow_one]
          have hmul : ((2 * Real.pi : ℝ) : ℂ) ^ (-s) = (2 : ℂ) ^ (-s) * (Real.pi : ℂ) ^ (-s) := by
            rw [Complex.ofReal_mul, Complex.ofReal_ofNat]
            exact Complex.mul_cpow_ofReal_nonneg h2_pos.le hpi_pos.le (-s)
          rw [hmul]; ring

private lemma Gamma_add_nat_eq_prod (z : ℂ) (n : ℕ) (hz : ∀ j : ℕ, z ≠ -(j : ℂ)) :
    Complex.Gamma (z + (n : ℂ)) = (∏ j ∈ Finset.range n, (z + (j : ℂ))) * Complex.Gamma z := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hzn : z + (n : ℂ) ≠ 0 := by
      intro h0
      exact hz n (eq_neg_of_add_eq_zero_left h0)
    have hstep : z + ((n + 1 : ℕ) : ℂ) = (z + (n : ℂ)) + 1 := by push_cast; ring
    rw [hstep, Complex.Gamma_add_one _ hzn, ih, Finset.prod_range_succ]
    ring

theorem OMA.solution : type_of% @OMA.S_mo_495992.main := by
  refine ⟨gammaR_mul_gammaR_add_one, ?_, ?_, ?_, ?_, ?_⟩
  · -- 2. Match Luo's Asai completed factor
    intro k s
    unfold asaiGamma
    rw [mul_assoc, gammaR_mul_gammaR_add_one]
    unfold gammaC
    have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
    have hpow : ((2 * Real.pi : ℝ) : ℂ) ^ (-(s + ((k : ℂ) - 1))) * ((2 * Real.pi : ℝ) : ℂ) ^ (-s) =
        ((2 * Real.pi : ℝ) : ℂ) ^ (1 - (k : ℂ)) * ((2 * Real.pi : ℝ) : ℂ) ^ (-2 * s) := by
      rw [← cpow_pos_real_add _ h2pi_pos, ← cpow_pos_real_add _ h2pi_pos]
      congr 1; ring
    calc 2 * ((2 * Real.pi : ℝ) : ℂ) ^ (-(s + ((k : ℂ) - 1))) * Complex.Gamma (s + ((k : ℂ) - 1)) *
          (2 * ((2 * Real.pi : ℝ) : ℂ) ^ (-s) * Complex.Gamma s)
        = 4 * (((2 * Real.pi : ℝ) : ℂ) ^ (-(s + ((k : ℂ) - 1))) * ((2 * Real.pi : ℝ) : ℂ) ^ (-s)) *
            Complex.Gamma (s + ((k : ℂ) - 1)) * Complex.Gamma s := by ring
      _ = 4 * (((2 * Real.pi : ℝ) : ℂ) ^ (1 - (k : ℂ)) * ((2 * Real.pi : ℝ) : ℂ) ^ (-2 * s)) *
            Complex.Gamma (s + ((k : ℂ) - 1)) * Complex.Gamma s := by rw [hpow]
      _ = 4 * ((2 * Real.pi : ℝ) : ℂ) ^ (1 - (k : ℂ)) * ((2 * Real.pi : ℝ) : ℂ) ^ (-2 * s) *
            Complex.Gamma (s + (k : ℂ) - 1) * Complex.Gamma s := by
          have : s + ((k : ℂ) - 1) = s + (k : ℂ) - 1 := by ring
          rw [this]; ring
  · -- 3. Hodge tensor-product recipe
    intro k l hk hl s
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, zero_add]
    unfold asaiRankinGamma
    have h1_nn : 0 ≤ (k : ℝ) - 1 + ((l : ℝ) - 1) / 2 := by
      have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
      have hl' : (2 : ℝ) ≤ l := by exact_mod_cast hl
      linarith
    have h2_eq : |-((k : ℝ) - 1) + ((l : ℝ) - 1) / 2| = |(2 * (k : ℝ) - (l : ℝ) - 1) / 2| := by
      rw [← abs_neg]
      congr 1; ring
    have h3_nn : 0 ≤ ((l : ℝ) - 1) / 2 := by
      have hl' : (2 : ℝ) ≤ l := by exact_mod_cast hl
      linarith
    rw [abs_of_nonneg h1_nn, h2_eq, abs_of_nonneg h3_nn]
    have hc1 : (((k : ℝ) - 1 + ((l : ℝ) - 1) / 2 : ℝ) : ℂ) = (2 * (k : ℂ) + (l : ℂ) - 3) / 2 := by
      push_cast; ring
    have hc3 : ((((l : ℝ) - 1) / 2 : ℝ) : ℂ) = ((l : ℂ) - 1) / 2 := by
      push_cast; ring
    rw [hc1, hc3]; ring
  · -- 4. Equal weight l = k ≥ 2
    intro k hk
    have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
    refine ⟨?_, ?_, ?_⟩
    · intro s
      unfold asaiRankinGamma
      have h1 : (2 * (k : ℂ) + (k : ℂ) - 3) / 2 = (3 * (k : ℂ) - 3) / 2 := by ring
      have h2 : |(2 * (k : ℝ) - (k : ℝ) - 1) / 2| = ((k : ℝ) - 1) / 2 := by
        rw [abs_of_nonneg (by linarith : 0 ≤ (2 * (k : ℝ) - (k : ℝ) - 1) / 2)]; ring
      rw [h1, h2]
      have h2c : ((((k : ℝ) - 1) / 2 : ℝ) : ℂ) = ((k : ℂ) - 1) / 2 := by push_cast; ring
      rw [h2c]; ring
    · intro s hs
      have heq : s + ((k : ℂ) - 1) / 2 = (s - ((k : ℂ) - 1) / 2) + ((k - 1 : ℕ) : ℂ) := by
        have hkm : ((k - 1 : ℕ) : ℂ) = (k : ℂ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
        rw [hkm]; ring
      rw [heq]
      exact Gamma_add_nat_eq_prod _ (k - 1) hs
    · rintro ⟨c, hc⟩
      have hpoly : ∀ s : ℂ, 0 < s.re → (∀ j : ℕ, s - ((k : ℂ) - 1) / 2 ≠ -(j : ℂ)) →
          c * opGuessGamma k s = trueRankinGamma k s := fun s hs _ ↦ hc s hs
      -- Evaluate at s₁ = (k + 1)/2 and s₂ = (k + 3)/2 where all Gamma arguments are strictly positive integers/half-integers!
      let s₁ : ℂ := ((k : ℂ) + 1) / 2
      let s₂ : ℂ := ((k : ℂ) + 3) / 2
      have hs₁_re : 0 < s₁.re := by
        have : s₁.re = ((k : ℝ) + 1) / 2 := by simp [s₁]
        rw [this]; linarith
      have hs₂_re : 0 < s₂.re := by
        have : s₂.re = ((k : ℝ) + 3) / 2 := by simp [s₂]
        rw [this]; linarith
      have hs₁_ne : ∀ j : ℕ, s₁ - ((k : ℂ) - 1) / 2 ≠ -(j : ℂ) := fun j h ↦ by
        have h1 : s₁ - ((k : ℂ) - 1) / 2 = 1 := by simp only [s₁]; ring
        rw [h1] at h
        have hr := congr_arg Complex.re h
        simp at hr; linarith [Nat.cast_nonneg (α := ℝ) j]
      have hs₂_ne : ∀ j : ℕ, s₂ - ((k : ℂ) - 1) / 2 ≠ -(j : ℂ) := fun j h ↦ by
        have h1 : s₂ - ((k : ℂ) - 1) / 2 = 2 := by simp only [s₂]; ring
        rw [h1] at h
        have hr := congr_arg Complex.re h
        simp at hr; linarith [Nat.cast_nonneg (α := ℝ) j]
      have hGamma_pos_real : ∀ x : ℝ, 0 < x → Complex.Gamma (x : ℂ) ≠ 0 := fun x hx ↦ by
        rw [Complex.Gamma_ofReal]
        exact Complex.ofReal_ne_zero.mpr (Real.Gamma_pos_of_pos hx).ne'
      have hratio : ∀ (s : ℂ), 0 < s.re → (∀ j : ℕ, s - ((k : ℂ) - 1) / 2 ≠ -(j : ℂ)) →
          Complex.Gamma (s + (3 * (k : ℂ) - 3) / 2) ≠ 0 →
          Complex.Gamma (s + ((k : ℂ) - 1) / 2) ≠ 0 →
          Complex.Gamma (s - ((k : ℂ) - 1) / 2) ≠ 0 →
          c = ∏ j ∈ Finset.range (k - 1), (s - ((k : ℂ) - 1) / 2 + (j : ℂ)) := by
        intro s hs hne hG1 hG2 hG3
        have hEq := hc s hs
        unfold opGuessGamma trueRankinGamma at hEq
        have hstep : s + ((k : ℂ) - 1) / 2 = (s - ((k : ℂ) - 1) / 2) + ((k - 1 : ℕ) : ℂ) := by
          rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]; ring
        have hGr := Gamma_add_nat_eq_prod (s - ((k : ℂ) - 1) / 2) (k - 1) hne
        rw [← hstep] at hGr
        have hGprod : Complex.Gamma (s + (3 * (k : ℂ) - 3) / 2) *
            Complex.Gamma (s + ((k : ℂ) - 1) / 2) ^ 2 *
            Complex.Gamma (s - ((k : ℂ) - 1) / 2) ≠ 0 :=
          mul_ne_zero (mul_ne_zero hG1 (pow_ne_zero 2 hG2)) hG3
        have hEq' : c * (Complex.Gamma (s + (3 * (k : ℂ) - 3) / 2) *
              Complex.Gamma (s + ((k : ℂ) - 1) / 2) ^ 2 *
              Complex.Gamma (s - ((k : ℂ) - 1) / 2)) =
            (∏ j ∈ Finset.range (k - 1), (s - ((k : ℂ) - 1) / 2 + (j : ℂ))) *
              (Complex.Gamma (s + (3 * (k : ℂ) - 3) / 2) *
                Complex.Gamma (s + ((k : ℂ) - 1) / 2) ^ 2 *
                Complex.Gamma (s - ((k : ℂ) - 1) / 2)) := by
          calc _ = Complex.Gamma (s + (3 * (k : ℂ) - 3) / 2) * Complex.Gamma (s + ((k : ℂ) - 1) / 2) ^ 3 := hEq
            _ = Complex.Gamma (s + (3 * (k : ℂ) - 3) / 2) * Complex.Gamma (s + ((k : ℂ) - 1) / 2) ^ 2 * Complex.Gamma (s + ((k : ℂ) - 1) / 2) := by ring
            _ = _ := by rw [hGr]; ring
        exact mul_right_cancel₀ hGprod hEq'
      have hc1 : c = ∏ j ∈ Finset.range (k - 1), ((1 : ℂ) + (j : ℂ)) := by
        have h1 := hratio s₁ hs₁_re hs₁_ne
          (by have : s₁ + (3 * (k : ℂ) - 3) / 2 = (((2 * (k : ℝ) - 1) : ℝ) : ℂ) := by simp only [s₁]; push_cast; ring
              rw [this]; exact hGamma_pos_real _ (by linarith))
          (by have : s₁ + ((k : ℂ) - 1) / 2 = (((k : ℝ) : ℝ) : ℂ) := by simp only [s₁]; push_cast; ring
              rw [this]; exact hGamma_pos_real _ (by linarith))
          (by have : s₁ - ((k : ℂ) - 1) / 2 = ((1 : ℝ) : ℂ) := by simp only [s₁]; push_cast; ring
              rw [this]; exact hGamma_pos_real _ one_pos)
        rw [h1]; refine Finset.prod_congr rfl fun j _ ↦ ?_; simp only [s₁]; ring
      have hc2 : c = ∏ j ∈ Finset.range (k - 1), ((2 : ℂ) + (j : ℂ)) := by
        have h2 := hratio s₂ hs₂_re hs₂_ne
          (by have : s₂ + (3 * (k : ℂ) - 3) / 2 = (((2 * (k : ℝ)) : ℝ) : ℂ) := by simp only [s₂]; push_cast; ring
              rw [this]; exact hGamma_pos_real _ (by linarith))
          (by have : s₂ + ((k : ℂ) - 1) / 2 = (((k : ℝ) + 1 : ℝ) : ℂ) := by simp only [s₂]; push_cast; ring
              rw [this]; exact hGamma_pos_real _ (by linarith))
          (by have : s₂ - ((k : ℂ) - 1) / 2 = ((2 : ℝ) : ℂ) := by simp only [s₂]; push_cast; ring
              rw [this]; exact hGamma_pos_real _ (by norm_num))
        rw [h2]; refine Finset.prod_congr rfl fun j _ ↦ ?_; simp only [s₂]; ring
      have hpr_eq : (∏ j ∈ Finset.range (k - 1), ((1 : ℝ) + (j : ℝ))) =
          ∏ j ∈ Finset.range (k - 1), ((2 : ℝ) + (j : ℝ)) := by
        have := hc1.symm.trans hc2
        exact_mod_cast this
      have hlt : (∏ j ∈ Finset.range (k - 1), ((1 : ℝ) + (j : ℝ))) <
          ∏ j ∈ Finset.range (k - 1), ((2 : ℝ) + (j : ℝ)) := by
        apply Finset.prod_lt_prod_of_nonempty
        · intro j _; positivity
        · intro j _; linarith
        · exact Finset.nonempty_range_iff.mpr (by omega)
      linarith
  · -- 5. Conductor scaling k^8 vs k^4
    intro k hk
    have hk' : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    unfold condAs condG condAsaiG
    refine ⟨by nlinarith, ?_, ?_, ?_, ?_⟩
    · have h1 : ((k : ℝ) + 1) ^ 2 / 4 ≤ (k : ℝ) ^ 2 := by nlinarith
      have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg (k : ℝ))
      linarith [show (k : ℝ) ^ 2 * (k : ℝ) ^ 2 = (k : ℝ) ^ 4 by ring]
    · have h1 : (k : ℝ) ^ 2 ≤ ((3 * (k : ℝ) - 1) / 2) ^ 2 := by nlinarith
      have hsq : 4 * (k : ℝ) ≤ ((k : ℝ) + 1) ^ 2 := by nlinarith
      have hcube : (4 * (k : ℝ)) ^ 3 ≤ (((k : ℝ) + 1) ^ 2) ^ 3 :=
        pow_le_pow_left₀ (by positivity) hsq 3
      have h3 : (k : ℝ) ^ 2 < ((k : ℝ) + 1) ^ 6 / 64 := by
        have heq1 : (4 * (k : ℝ)) ^ 3 = 64 * (k : ℝ) ^ 3 := by ring
        have heq2 : (((k : ℝ) + 1) ^ 2) ^ 3 = ((k : ℝ) + 1) ^ 6 := by ring
        have hk3 : (k : ℝ) ^ 2 < (k : ℝ) ^ 3 := by nlinarith [sq_pos_of_pos (by linarith : (0 : ℝ) < k)]
        linarith
      have hmul : (k : ℝ) ^ 2 * (k : ℝ) ^ 2 < ((3 * (k : ℝ) - 1) / 2) ^ 2 * (((k : ℝ) + 1) ^ 6 / 64) := by
        calc (k : ℝ) ^ 2 * (k : ℝ) ^ 2
            ≤ ((3 * (k : ℝ) - 1) / 2) ^ 2 * (k : ℝ) ^ 2 := mul_le_mul_of_nonneg_right h1 (by positivity)
          _ < ((3 * (k : ℝ) - 1) / 2) ^ 2 * (((k : ℝ) + 1) ^ 6 / 64) := mul_lt_mul_of_pos_left h3 (sq_pos_of_pos (by linarith))
      have heq4 : (k : ℝ) ^ 2 * (k : ℝ) ^ 2 = (k : ℝ) ^ 4 := by ring
      linarith
    · have ha : (k : ℝ) ≤ (3 * (k : ℝ) - 1) / 2 := by linarith
      have hb : (k : ℝ) ≤ (k : ℝ) + 1 := by linarith
      have ha2 : (k : ℝ) ^ 2 ≤ ((3 * (k : ℝ) - 1) / 2) ^ 2 := by nlinarith
      have hb6 : (k : ℝ) ^ 6 ≤ ((k : ℝ) + 1) ^ 6 := pow_le_pow_left₀ (by linarith) hb 6
      have := mul_le_mul ha2 hb6 (by positivity) (by positivity)
      have heq : (k : ℝ) ^ 2 * (k : ℝ) ^ 6 = (k : ℝ) ^ 8 := by ring
      linarith
    · have ha : (3 * (k : ℝ) - 1) / 2 ≤ 2 * (k : ℝ) := by linarith
      have hb : (k : ℝ) + 1 ≤ 2 * (k : ℝ) := by linarith
      have ha2 : ((3 * (k : ℝ) - 1) / 2) ^ 2 ≤ (2 * (k : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (by linarith) ha 2
      have hb6 : ((k : ℝ) + 1) ^ 6 ≤ (2 * (k : ℝ)) ^ 6 :=
        pow_le_pow_left₀ (by linarith) hb 6
      have := mul_le_mul ha2 hb6 (by positivity) (by positivity)
      have heq : (2 * (k : ℝ)) ^ 2 * (2 * (k : ℝ)) ^ 6 = 256 * (k : ℝ) ^ 8 := by ring
      have hk8_nn : 0 ≤ (k : ℝ) ^ 8 := by positivity
      linarith
  · -- 6. Palindromicity of degree-8 Euler polynomial
    intro α₁ β₁ α₂ β₂ α β X h1 h2 h3 hX
    unfold eulerPoly8
    have hfac : ∀ a b : ℂ, a * b = 1 → X * (1 - a * X⁻¹) = -(a * (1 - b * X)) := fun a b hab ↦ by
      field_simp [hX]
      linear_combination -X * hab
    have hp : ∀ u₁ v₁ u₂ v₂ u v : ℂ, u₁ * v₁ = 1 → u₂ * v₂ = 1 → u * v = 1 →
        (u₁ * u₂ * u) * (v₁ * v₂ * v) = 1 := fun u₁ v₁ u₂ v₂ u v a b c ↦ by
      linear_combination (u₂ * u * v₂ * v) * a + (u * v) * b + c
    have ha1 := hfac (α₁ * α₂ * α) (β₁ * β₂ * β) (hp _ _ _ _ _ _ h1 h2 h3)
    have ha2 := hfac (α₁ * α₂ * β) (β₁ * β₂ * α) (hp _ _ _ _ _ _ h1 h2 (by rw [mul_comm]; exact h3))
    have ha3 := hfac (α₁ * β₂ * α) (β₁ * α₂ * β) (hp _ _ _ _ _ _ h1 (by rw [mul_comm]; exact h2) h3)
    have ha4 := hfac (α₁ * β₂ * β) (β₁ * α₂ * α) (hp _ _ _ _ _ _ h1 (by rw [mul_comm]; exact h2) (by rw [mul_comm]; exact h3))
    have hb1 := hfac (β₁ * α₂ * α) (α₁ * β₂ * β) (hp _ _ _ _ _ _ (by rw [mul_comm]; exact h1) h2 h3)
    have hb2 := hfac (β₁ * α₂ * β) (α₁ * β₂ * α) (hp _ _ _ _ _ _ (by rw [mul_comm]; exact h1) h2 (by rw [mul_comm]; exact h3))
    have hb3 := hfac (β₁ * β₂ * α) (α₁ * α₂ * β) (hp _ _ _ _ _ _ (by rw [mul_comm]; exact h1) (by rw [mul_comm]; exact h2) h3)
    have hb4 := hfac (β₁ * β₂ * β) (α₁ * α₂ * α) (hp _ _ _ _ _ _ (by rw [mul_comm]; exact h1) (by rw [mul_comm]; exact h2) (by rw [mul_comm]; exact h3))
    have hprod1 : (α₁ * α₂ * α) * (α₁ * α₂ * β) * (α₁ * β₂ * α) * (α₁ * β₂ * β) *
        (β₁ * α₂ * α) * (β₁ * α₂ * β) * (β₁ * β₂ * α) * (β₁ * β₂ * β) = 1 := by
      calc _ = (α₁ * β₁) ^ 4 * (α₂ * β₂) ^ 4 * (α * β) ^ 4 := by ring
        _ = 1 := by rw [h1, h2, h3]; norm_num
    calc X ^ 8 * ((1 - α₁ * α₂ * α * X⁻¹) * (1 - α₁ * α₂ * β * X⁻¹) *
            (1 - α₁ * β₂ * α * X⁻¹) * (1 - α₁ * β₂ * β * X⁻¹) *
            (1 - β₁ * α₂ * α * X⁻¹) * (1 - β₁ * α₂ * β * X⁻¹) *
            (1 - β₁ * β₂ * α * X⁻¹) * (1 - β₁ * β₂ * β * X⁻¹))
        = (X * (1 - α₁ * α₂ * α * X⁻¹)) * (X * (1 - α₁ * α₂ * β * X⁻¹)) *
          (X * (1 - α₁ * β₂ * α * X⁻¹)) * (X * (1 - α₁ * β₂ * β * X⁻¹)) *
          (X * (1 - β₁ * α₂ * α * X⁻¹)) * (X * (1 - β₁ * α₂ * β * X⁻¹)) *
          (X * (1 - β₁ * β₂ * α * X⁻¹)) * (X * (1 - β₁ * β₂ * β * X⁻¹)) := by ring
      _ = (-(α₁ * α₂ * α * (1 - β₁ * β₂ * β * X))) *
          (-(α₁ * α₂ * β * (1 - β₁ * β₂ * α * X))) *
          (-(α₁ * β₂ * α * (1 - β₁ * α₂ * β * X))) *
          (-(α₁ * β₂ * β * (1 - β₁ * α₂ * α * X))) *
          (-(β₁ * α₂ * α * (1 - α₁ * β₂ * β * X))) *
          (-(β₁ * α₂ * β * (1 - α₁ * β₂ * α * X))) *
          (-(β₁ * β₂ * α * (1 - α₁ * α₂ * β * X))) *
          (-(β₁ * β₂ * β * (1 - α₁ * α₂ * α * X))) := by
          rw [ha1, ha2, ha3, ha4, hb1, hb2, hb3, hb4]
      _ = ((α₁ * α₂ * α) * (α₁ * α₂ * β) * (α₁ * β₂ * α) * (α₁ * β₂ * β) *
            (β₁ * α₂ * α) * (β₁ * α₂ * β) * (β₁ * β₂ * α) * (β₁ * β₂ * β)) *
          ((1 - α₁ * α₂ * α * X) * (1 - α₁ * α₂ * β * X) *
            (1 - α₁ * β₂ * α * X) * (1 - α₁ * β₂ * β * X) *
            (1 - β₁ * α₂ * α * X) * (1 - β₁ * α₂ * β * X) *
            (1 - β₁ * β₂ * α * X) * (1 - β₁ * β₂ * β * X)) := by ring
      _ = _ := by rw [hprod1, one_mul]
