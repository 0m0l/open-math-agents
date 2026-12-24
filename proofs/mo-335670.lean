import OMAStatements.S_mo_335670
import Mathlib

/-!
# Proof of MathOverflow 335670: Divisor-function twisted L-series and Ramanujan-Petersson majorant

1. Define `chiAF χ : ArithmeticFunction ℂ` by `chiAF χ n = χ n` for `n ≠ 0` and `0` at `n = 0`.
   By complete multiplicativity of `χ`, `(chiAF χ * chiAF χ) n = (n.divisors.card : ℂ) * χ n`.
2. Since `(s - 1 / 2).re = s.re - 1 / 2 > 1`, `LSeriesSummable (chiAF χ) (s - 1 / 2)` follows
   from `DirichletCharacter.LSeriesSummable_of_one_lt_re`.
3. `ArithmeticFunction.LSeries_mul'` and `ArithmeticFunction.LSeriesSummable_mul` yield both the
   exact squared identity `LSeries (τ · χ) (s - 1 / 2) = LSeries χ (s - 1 / 2) ^ 2` and
   summability.
4. For any `a : ℕ → ℂ` with `‖a n‖ ≤ √n * τ(n)`, every term of `LSeries (a · χ) s` is bounded
   in norm by `τ(n) * (n ^ (s.re - 1 / 2))⁻¹`; summing via `norm_tsum_le_tsum_norm` and applying
   `ArithmeticFunction.LSeries_mul'` to `ζ * ζ` yields the squared zeta majorant.
-/

namespace OMA.P_mo_335670

private noncomputable def chiAF {N : ℕ} (χ : DirichletCharacter ℂ N) : ArithmeticFunction ℂ :=
  ⟨fun n ↦ if n = 0 then 0 else χ n, by simp⟩

private lemma card_divisorsAntidiagonal_eq (n : ℕ) :
    n.divisorsAntidiagonal.card = n.divisors.card := by
  refine Finset.card_bij (fun x _ ↦ x.1) ?_ ?_ ?_
  · intro x hx
    rw [Nat.mem_divisorsAntidiagonal] at hx
    rw [Nat.mem_divisors]
    exact ⟨⟨x.2, hx.1.symm⟩, hx.2⟩
  · intro x hx y hy hxy
    rw [Nat.mem_divisorsAntidiagonal] at hx hy
    have h1 : x.1 ≠ 0 := fun h ↦ hx.2 (by rw [← hx.1, h, zero_mul])
    have h2 : x.2 = y.2 := by
      apply Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero h1)
      rw [hx.1, hxy, hy.1]
    exact Prod.ext hxy h2
  · intro d hd
    rw [Nat.mem_divisors] at hd
    refine ⟨(d, n / d), ?_, rfl⟩
    rw [Nat.mem_divisorsAntidiagonal]
    exact ⟨Nat.mul_div_cancel' hd.1, hd.2⟩

private lemma chiAF_mul_self {N : ℕ} (χ : DirichletCharacter ℂ N) (n : ℕ) :
    (chiAF χ * chiAF χ) n = (n.divisors.card : ℂ) * χ n := by
  by_cases hn : n = 0
  · subst hn; simp
  · rw [ArithmeticFunction.mul_apply]
    have hterm : ∀ x ∈ n.divisorsAntidiagonal, chiAF χ x.1 * chiAF χ x.2 = χ n := by
      intro x hx
      rw [Nat.mem_divisorsAntidiagonal] at hx
      have h1 : x.1 ≠ 0 := fun h ↦ hn (by rw [← hx.1, h, zero_mul])
      have h2 : x.2 ≠ 0 := fun h ↦ hn (by rw [← hx.1, h, mul_zero])
      simp only [chiAF, ArithmeticFunction.coe_mk, h1, h2, ↓reduceIte]
      rw [← map_mul, ← Nat.cast_mul, hx.1]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, card_divisorsAntidiagonal_eq]

private lemma zeta_mul_zeta_eq (n : ℕ) :
    ((ArithmeticFunction.zeta : ArithmeticFunction ℂ) *
      (ArithmeticFunction.zeta : ArithmeticFunction ℂ)) n = (n.divisors.card : ℂ) := by
  by_cases hn : n = 0
  · subst hn; simp
  · rw [ArithmeticFunction.mul_apply]
    have hterm : ∀ x ∈ n.divisorsAntidiagonal,
        (ArithmeticFunction.zeta : ArithmeticFunction ℂ) x.1 *
          (ArithmeticFunction.zeta : ArithmeticFunction ℂ) x.2 = 1 := by
      intro x hx
      rw [Nat.mem_divisorsAntidiagonal] at hx
      have h1 : x.1 ≠ 0 := fun h ↦ hn (by rw [← hx.1, h, zero_mul])
      have h2 : x.2 ≠ 0 := fun h ↦ hn (by rw [← hx.1, h, mul_zero])
      simp [ArithmeticFunction.zeta_apply, h1, h2]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one,
        card_divisorsAntidiagonal_eq]

private lemma norm_dirichletChar_le_one {N : ℕ} (χ : DirichletCharacter ℂ N) (n : ℕ) :
    ‖χ n‖ ≤ 1 := by
  by_cases h : IsUnit (n : ZMod N)
  · rcases h with ⟨u, hu⟩
    rw [← hu]
    have hfin : IsOfFinOrder u := isOfFinOrder_of_finite u
    rcases hfin.exists_pow_eq_one with ⟨k, hk, hpow⟩
    have hcp : (χ u) ^ k = 1 := by
      rw [← map_pow, ← Units.val_pow_eq_pow_val, hpow]; simp
    have hn : ‖χ u‖ ^ k = 1 := by rw [← norm_pow, hcp, norm_one]
    by_contra hlt
    push Not at hlt
    have : 1 < ‖χ u‖ ^ k := one_lt_pow₀ hlt (Nat.pos_iff_ne_zero.mp hk)
    linarith
  · rw [MulChar.map_nonunit χ h, norm_zero]; norm_num

private lemma lseries_eq_of_pos {f g : ℕ → ℂ} (h : ∀ n, n ≠ 0 → f n = g n) (s : ℂ) :
    LSeries f s = LSeries g s := by
  unfold LSeries
  congr 1; ext n
  by_cases hn : n = 0
  · subst hn; simp [LSeries.term]
  · simp [LSeries.term, hn, h n hn]

private lemma lseriesSummable_congr {f g : ℕ → ℂ} (h : ∀ n, n ≠ 0 → f n = g n) (s : ℂ) :
    LSeriesSummable f s ↔ LSeriesSummable g s := by
  unfold LSeriesSummable
  refine summable_congr fun n ↦ ?_
  by_cases hn : n = 0
  · subst hn; simp [LSeries.term]
  · simp [LSeries.term, hn, h n hn]

end OMA.P_mo_335670

theorem OMA.solution : type_of% @OMA.S_mo_335670.main := by
  intro N _hN χ s hs
  have hs' : 1 < (s - 1 / 2).re := by
    simp only [Complex.sub_re, Complex.div_ofNat_re, Complex.one_re]
    linarith
  have hχs : LSeriesSummable (fun n : ℕ ↦ χ n) (s - 1 / 2) :=
    DirichletCharacter.LSeriesSummable_of_one_lt_re χ hs'
  have hfs : LSeriesSummable (fun n : ℕ ↦ OMA.P_mo_335670.chiAF χ n) (s - 1 / 2) :=
    (OMA.P_mo_335670.lseriesSummable_congr
      (fun n hn ↦ by simp [OMA.P_mo_335670.chiAF, hn]) _).mpr hχs
  have hfeq : LSeries (fun n : ℕ ↦ OMA.P_mo_335670.chiAF χ n) (s - 1 / 2) =
      LSeries (fun n : ℕ ↦ χ n) (s - 1 / 2) :=
    OMA.P_mo_335670.lseries_eq_of_pos (fun n hn ↦ by simp [OMA.P_mo_335670.chiAF, hn]) _
  have hprod_sum : LSeriesSummable (fun n : ℕ ↦ (n.divisors.card : ℂ) * χ n) (s - 1 / 2) := by
    refine (OMA.P_mo_335670.lseriesSummable_congr
      (fun n _ ↦ OMA.P_mo_335670.chiAF_mul_self χ n) _).mp
      (ArithmeticFunction.LSeriesSummable_mul hfs hfs)
  have hprod_eq : LSeries (fun n : ℕ ↦ (n.divisors.card : ℂ) * χ n) (s - 1 / 2) =
      (LSeries (fun n : ℕ ↦ χ n) (s - 1 / 2)) ^ 2 := by
    rw [sq, ← hfeq, ← ArithmeticFunction.LSeries_mul' hfs hfs]
    exact OMA.P_mo_335670.lseries_eq_of_pos
      (fun n _ ↦ (OMA.P_mo_335670.chiAF_mul_self χ n).symm) _
  refine ⟨hprod_sum, hprod_eq, fun a ha ↦ ?_⟩
  have hσ : 1 < s.re - 1 / 2 := by linarith
  have hσ_ne : s.re - 1 / 2 ≠ 0 := by linarith
  have h1s : LSeriesSummable (fun _ : ℕ ↦ (1 : ℂ)) ((s.re - 1 / 2 : ℝ) : ℂ) :=
    LSeriesSummable_of_bounded_of_one_lt_re (m := 1) (fun _ _ ↦ by simp) (by simpa using hσ)
  have hζs : LSeriesSummable (fun n : ℕ ↦ (ArithmeticFunction.zeta : ArithmeticFunction ℂ) n)
      ((s.re - 1 / 2 : ℝ) : ℂ) :=
    (OMA.P_mo_335670.lseriesSummable_congr
      (fun n hn ↦ by simp [ArithmeticFunction.zeta_apply, hn]) _).mpr h1s
  have hdiv_sum : LSeriesSummable (fun n : ℕ ↦ (n.divisors.card : ℂ)) ((s.re - 1 / 2 : ℝ) : ℂ) :=
    (OMA.P_mo_335670.lseriesSummable_congr
      (fun n _ ↦ OMA.P_mo_335670.zeta_mul_zeta_eq n) _).mp
      (ArithmeticFunction.LSeriesSummable_mul hζs hζs)
  have hdiv_real_sum : Summable (fun n : ℕ ↦ (n.divisors.card : ℝ) * ((n : ℝ) ^ (s.re - 1 / 2))⁻¹) := by
    refine hdiv_sum.norm.congr fun n ↦ ?_
    by_cases hn : n = 0
    · subst hn; simp [LSeries.term]
    · have hnp : (0 : ℝ) < n := by positivity
      simp only [LSeries.term, hn, ↓reduceIte, div_eq_mul_inv, norm_mul, Complex.norm_natCast,
        norm_inv]
      congr 2
      rw [show (n : ℂ) = ((n : ℝ) : ℂ) by simp, Complex.norm_cpow_eq_rpow_re_of_pos hnp]
      simp
  have hbound : ∀ n : ℕ, ‖LSeries.term (fun k ↦ a k * χ k) s n‖ ≤
      (n.divisors.card : ℝ) * ((n : ℝ) ^ (s.re - 1 / 2))⁻¹ := fun n ↦ by
    by_cases hn : n = 0
    · subst hn; simp [LSeries.term]
    · have hnp : (0 : ℝ) < n := by positivity
      simp only [LSeries.term, hn, ↓reduceIte, norm_div, norm_mul]
      have hdenom : ‖(n : ℂ) ^ s‖ = (n : ℝ) ^ s.re := by
        rw [show (n : ℂ) = ((n : ℝ) : ℂ) by simp, Complex.norm_cpow_eq_rpow_re_of_pos hnp]
      rw [hdenom]
      have hnum : ‖a n‖ * ‖χ n‖ ≤ Real.sqrt n * n.divisors.card := by
        calc ‖a n‖ * ‖χ n‖ ≤ (Real.sqrt n * n.divisors.card) * 1 :=
              mul_le_mul (ha n) (OMA.P_mo_335670.norm_dirichletChar_le_one χ n)
                (norm_nonneg _) (by positivity)
          _ = Real.sqrt n * n.divisors.card := mul_one _
      calc ‖a n‖ * ‖χ n‖ / (n : ℝ) ^ s.re
          ≤ (Real.sqrt n * n.divisors.card) / (n : ℝ) ^ s.re :=
            div_le_div_of_nonneg_right hnum (by positivity)
        _ = (n.divisors.card : ℝ) * ((n : ℝ) ^ (s.re - 1 / 2))⁻¹ := by
            rw [Real.sqrt_eq_rpow, mul_comm ((n : ℝ) ^ (1 / 2 : ℝ)), mul_div_assoc]
            congr 1
            rw [Real.rpow_sub hnp, inv_div]
  have has : LSeriesSummable (fun n : ℕ ↦ a n * χ n) s :=
    Summable.of_norm_bounded hdiv_real_sum hbound
  refine ⟨has, ?_⟩
  have hzeta_eq : LSeries (fun n : ℕ ↦ (n.divisors.card : ℂ)) ((s.re - 1 / 2 : ℝ) : ℂ) =
      (LSeries (fun _ : ℕ ↦ (1 : ℂ)) ((s.re - 1 / 2 : ℝ) : ℂ)) ^ 2 := by
    have hζ_eq : LSeries (fun n : ℕ ↦ (ArithmeticFunction.zeta : ArithmeticFunction ℂ) n)
        ((s.re - 1 / 2 : ℝ) : ℂ) = LSeries (fun _ : ℕ ↦ (1 : ℂ)) ((s.re - 1 / 2 : ℝ) : ℂ) :=
      OMA.P_mo_335670.lseries_eq_of_pos (fun n hn ↦ by simp [ArithmeticFunction.zeta_apply, hn]) _
    rw [sq, ← hζ_eq, ← ArithmeticFunction.LSeries_mul' hζs hζs]
    exact OMA.P_mo_335670.lseries_eq_of_pos
      (fun n _ ↦ (OMA.P_mo_335670.zeta_mul_zeta_eq n).symm) _
  have hreal_eq : (∑' n : ℕ, (n.divisors.card : ℝ) * ((n : ℝ) ^ (s.re - 1 / 2))⁻¹) =
      (∑' n : ℕ, ((n : ℝ) ^ (s.re - 1 / 2))⁻¹) ^ 2 := by
    have hL : (LSeries (fun n : ℕ ↦ (n.divisors.card : ℂ)) ((s.re - 1 / 2 : ℝ) : ℂ)).re =
        ∑' n : ℕ, (n.divisors.card : ℝ) * ((n : ℝ) ^ (s.re - 1 / 2))⁻¹ := by
      unfold LSeries
      rw [Complex.re_tsum hdiv_sum]
      congr 1; ext n
      by_cases hn : n = 0
      · subst hn; simp [LSeries.term]
      · simp only [LSeries.term, hn, ↓reduceIte, div_eq_mul_inv]
        rw [show (n : ℂ) = ((n : ℝ) : ℂ) by simp, ← Complex.ofReal_cpow (by positivity),
            ← Complex.ofReal_inv, ← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.ofReal_re]
    have hR : LSeries (fun _ : ℕ ↦ (1 : ℂ)) ((s.re - 1 / 2 : ℝ) : ℂ) =
        ((∑' n : ℕ, ((n : ℝ) ^ (s.re - 1 / 2))⁻¹ : ℝ) : ℂ) := by
      unfold LSeries
      rw [Complex.ofReal_tsum]
      congr 1; ext n
      by_cases hn : n = 0
      · subst hn
        simp only [LSeries.term, ↓reduceIte, Nat.cast_zero, Real.zero_rpow hσ_ne, inv_zero,
          Complex.ofReal_zero]
      · simp only [LSeries.term, hn, ↓reduceIte, one_div]
        rw [show (n : ℂ) = ((n : ℝ) : ℂ) by simp, ← Complex.ofReal_cpow (by positivity),
            ← Complex.ofReal_inv]
    rw [← hL, hzeta_eq, hR, ← Complex.ofReal_pow, Complex.ofReal_re]
  calc ‖LSeries (fun n : ℕ ↦ a n * χ n) s‖
      ≤ ∑' n : ℕ, ‖LSeries.term (fun k ↦ a k * χ k) s n‖ := norm_tsum_le_tsum_norm has.norm
    _ ≤ ∑' n : ℕ, (n.divisors.card : ℝ) * ((n : ℝ) ^ (s.re - 1 / 2))⁻¹ :=
        has.norm.tsum_le_tsum hbound hdiv_real_sum
    _ = (∑' n : ℕ, ((n : ℝ) ^ (s.re - 1 / 2))⁻¹) ^ 2 := hreal_eq
