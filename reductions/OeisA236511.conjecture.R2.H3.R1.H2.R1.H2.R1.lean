import OMAReductions.R_OeisA236511_conjecture_R2_H3_R1_H2_R1
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

-- Credit: @Pampasgras
/- Draft reduction of OeisA236511.conjecture.R2.H3.R1.H2.R1.H2.
   (Replace `TargetH2` with `OMA.R_OeisA236511_conjecture_R2_H3_R1_H2_R1.H2` and add
    `import OMAReductions.R_OeisA236511_conjecture_R2_H3_R1_H2_R1` once PR #325235 merges.) -/

namespace OMA.R_OeisA236511_conjecture_R2_H3_R1_H2_R1_H2_R1

open scoped Classical

private theorem five_fourths_le_log_seven_halves : (5 / 4 : ℝ) ≤ Real.log (7 / 2) := by
  rw [Real.le_log_iff_exp_le (by norm_num)]
  have hexp : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have h1 : Real.exp (5 / 4 : ℝ) ^ 4 = Real.exp 5 := by
    rw [← Real.exp_nat_mul]; norm_num
  have h2 : Real.exp 5 = Real.exp 1 ^ 5 := by
    rw [← Real.exp_nat_mul]; norm_num
  have h3 : Real.exp 1 ^ 5 < (7 / 2 : ℝ) ^ 4 := by
    have hpos : (0 : ℝ) ≤ Real.exp 1 := (Real.exp_pos 1).le
    have hpow : Real.exp 1 ^ 5 < (2.7182818286 : ℝ) ^ 5 :=
      pow_lt_pow_left₀ hexp hpos (by norm_num)
    linarith [show (2.7182818286 : ℝ) ^ 5 < (7 / 2 : ℝ) ^ 4 by norm_num]
  have h4 : Real.exp (5 / 4 : ℝ) ^ 4 < (7 / 2 : ℝ) ^ 4 := by linarith
  by_contra hlt
  push Not at hlt
  have h5 : (7 / 2 : ℝ) ^ 4 ≤ Real.exp (5 / 4 : ℝ) ^ 4 :=
    pow_le_pow_left₀ (by norm_num) hlt.le 4
  linarith

private theorem totient_five_mul {r : ℕ} (hr : r.Prime) (hr30 : r % 30 = 1) :
    (5 * r).totient = 4 * (r - 1) := by
  have hr2 := hr.two_le
  have hcop : Nat.Coprime 5 r := (Nat.coprime_of_lt_prime (by decide) (by omega) hr).symm
  rw [Nat.totient_mul hcop, Nat.totient_prime (by decide : Nat.Prime 5), Nat.totient_prime hr]

private theorem isUnit_c {r c : ℕ} (hr : r.Prime) (hc5 : c % 5 = 3) (hcr : 0 < c % r) :
    IsUnit (c : ZMod (5 * r)) := by
  have : NeZero (5 * r) := ⟨by have := hr.pos; omega⟩
  rw [ZMod.isUnit_iff_coprime]
  have h5 : Nat.Coprime c 5 := by
    rw [Nat.coprime_comm]
    exact (Nat.Prime.coprime_iff_not_dvd (by decide)).mpr (by omega)
  have hr' : Nat.Coprime c r := by
    rw [Nat.coprime_comm]
    exact hr.coprime_iff_not_dvd.mpr (fun hd => by have := Nat.mod_eq_zero_of_dvd hd; omega)
  exact h5.mul_right hr'

private theorem theta_le_psi_mod (r c N : ℕ) :
    ∑ p ∈ (Finset.Icc 1 N).filter (fun p => p.Prime ∧ p % (5 * r) = c), Real.log (p : ℝ) ≤
      ∑ n ∈ (Finset.Icc 1 N).filter (fun n => n % (5 * r) = c),
        ArithmeticFunction.vonMangoldt n := by
  have hsub : (Finset.Icc 1 N).filter (fun p => p.Prime ∧ p % (5 * r) = c) ⊆
      (Finset.Icc 1 N).filter (fun n => n % (5 * r) = c) := by
    intro p hp
    simp only [Finset.mem_filter] at hp ⊢
    exact ⟨hp.1, hp.2.2⟩
  calc ∑ p ∈ (Finset.Icc 1 N).filter (fun p => p.Prime ∧ p % (5 * r) = c), Real.log (p : ℝ)
      = ∑ p ∈ (Finset.Icc 1 N).filter (fun p => p.Prime ∧ p % (5 * r) = c),
          ArithmeticFunction.vonMangoldt p := by
        apply Finset.sum_congr rfl
        intro p hp
        simp only [Finset.mem_filter] at hp
        exact (ArithmeticFunction.vonMangoldt_apply_prime hp.2.1).symm
    _ ≤ ∑ n ∈ (Finset.Icc 1 N).filter (fun n => n % (5 * r) = c),
          ArithmeticFunction.vonMangoldt n :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub
          (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)

private theorem principal_term_re_le (m N : ℕ) (c : ZMod m) (hc : IsUnit c) :
    (((1 : DirichletCharacter ℂ m) c⁻¹ *
      ∑ n ∈ Finset.Icc 1 N, (1 : DirichletCharacter ℂ m) n *
        (ArithmeticFunction.vonMangoldt n : ℂ))).re ≤
      ∑ n ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt n := by
  have hcinv : IsUnit c⁻¹ := isUnit_iff_exists_inv.mpr ⟨c, by rw [mul_comm, ZMod.mul_inv_of_unit c hc]⟩
  rw [MulChar.one_apply hcinv, one_mul, Complex.re_sum]
  apply Finset.sum_le_sum
  intro n _
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  by_cases hu : IsUnit (n : ZMod m)
  · rw [MulChar.one_apply hu, Complex.one_re, one_mul]
  · rw [MulChar.map_nonunit _ hu, Complex.zero_re, zero_mul]
    exact ArithmeticFunction.vonMangoldt_nonneg

/-- Elementary Chebyshev upper bound on ψ(N) for N ≥ 2^24. -/
def H1 : Prop := ∀ N : ℕ, 2 ^ 24 ≤ N →
  ∑ n ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt n ≤ (112 / 100 : ℝ) * N

/-- Non-principal Dirichlet character sum upper bound mod 5*r for r ≥ 271. -/
def H2 : Prop := ∀ r : ℕ, 271 ≤ r → r.Prime → r % 30 = 1 →
  ∀ c : ℕ, c < 5 * r → c % 5 = 3 → 0 < c % r →
  ∀ N : ℕ, 2 ^ ((r + 8) / 10) / 6 ≤ N → N ≤ 14 * 2 ^ ((r + 8) / 10) →
    (∑ χ ∈ ({1}ᶜ : Finset (DirichletCharacter ℂ (5 * r))),
      χ (c : ZMod (5 * r))⁻¹ *
        ∑ n ∈ Finset.Icc 1 N, χ n * (ArithmeticFunction.vonMangoldt n : ℂ)).re
      ≤ (13 / 100 : ℝ) * N

theorem main : H1 → H2 → OMA.R_OeisA236511_conjecture_R2_H3_R1_H2_R1.H2 := by
  intro h1 h2 r hr271 hr hr30 c hclt hc5 hcr N hNlo hNhi
  have : NeZero (5 * r) := ⟨by have := hr.pos; omega⟩
  have hphi : (5 * r).totient = 4 * (r - 1) := totient_five_mul hr hr30
  have hc_unit : IsUnit (c : ZMod (5 * r)) := isUnit_c hr hc5 hcr
  have hN24 : 2 ^ 24 ≤ N := by
    have h27 : 2 ^ 27 ≤ 2 ^ ((r + 8) / 10) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  set S := (Finset.Icc 1 N).filter (fun p => p.Prime ∧ p % (5 * r) = c)
  set P := ∏ p ∈ S, p
  have hP_pos : 0 < P := Finset.prod_pos (fun p hp => (Finset.mem_filter.mp hp).2.1.pos)
  have hlogP : Real.log (P : ℝ) = ∑ p ∈ S, Real.log (p : ℝ) := by
    rw [Nat.cast_prod, Real.log_prod]
    intro p hp
    exact Nat.cast_ne_zero.mpr (Finset.mem_filter.mp hp).2.1.ne_zero
  -- Character orthogonality identity
  have horth : ((5 * r).totient : ℝ) *
      ∑ n ∈ (Finset.Icc 1 N).filter (fun n => n % (5 * r) = c),
        ArithmeticFunction.vonMangoldt n =
      (∑ χ : DirichletCharacter ℂ (5 * r),
        χ (c : ZMod (5 * r))⁻¹ *
          ∑ n ∈ Finset.Icc 1 N, χ n * (ArithmeticFunction.vonMangoldt n : ℂ)).re := by
    have hC : ((5 * r).totient : ℂ) *
        ∑ n ∈ (Finset.Icc 1 N).filter (fun n => n % (5 * r) = c),
          (ArithmeticFunction.vonMangoldt n : ℂ) =
        ∑ χ : DirichletCharacter ℂ (5 * r),
          χ (c : ZMod (5 * r))⁻¹ *
            ∑ n ∈ Finset.Icc 1 N, χ n * (ArithmeticFunction.vonMangoldt n : ℂ) := by
      calc ((5 * r).totient : ℂ) *
            ∑ n ∈ (Finset.Icc 1 N).filter (fun n => n % (5 * r) = c),
              (ArithmeticFunction.vonMangoldt n : ℂ)
          = ∑ n ∈ (Finset.Icc 1 N).filter (fun n => n % (5 * r) = c),
              ((5 * r).totient : ℂ) * (ArithmeticFunction.vonMangoldt n : ℂ) := by
            rw [Finset.mul_sum]
        _ = ∑ n ∈ Finset.Icc 1 N,
              (if (c : ZMod (5 * r)) = (n : ZMod (5 * r)) then ((5 * r).totient : ℂ) else 0) *
                (ArithmeticFunction.vonMangoldt n : ℂ) := by
            rw [Finset.sum_filter]
            apply Finset.sum_congr rfl
            intro n _
            have hiff : n % (5 * r) = c ↔ (c : ZMod (5 * r)) = (n : ZMod (5 * r)) := by
              rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hclt, eq_comm]
            by_cases h1' : n % (5 * r) = c
            · rw [if_pos h1', if_pos (hiff.mp h1')]
            · rw [if_neg h1', if_neg (mt hiff.mpr h1'), zero_mul]
        _ = ∑ n ∈ Finset.Icc 1 N,
              (∑ χ : DirichletCharacter ℂ (5 * r), χ (c : ZMod (5 * r))⁻¹ * χ n) *
                (ArithmeticFunction.vonMangoldt n : ℂ) := by
            apply Finset.sum_congr rfl
            intro n _
            rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ hc_unit (n : ZMod (5 * r))]
        _ = ∑ n ∈ Finset.Icc 1 N,
              ∑ χ : DirichletCharacter ℂ (5 * r),
                χ (c : ZMod (5 * r))⁻¹ * (χ n * (ArithmeticFunction.vonMangoldt n : ℂ)) := by
            apply Finset.sum_congr rfl
            intro n _
            rw [Finset.sum_mul]
            apply Finset.sum_congr rfl
            intro χ _
            ring
        _ = ∑ χ : DirichletCharacter ℂ (5 * r),
              ∑ n ∈ Finset.Icc 1 N,
                χ (c : ZMod (5 * r))⁻¹ * (χ n * (ArithmeticFunction.vonMangoldt n : ℂ)) :=
            Finset.sum_comm
        _ = ∑ χ : DirichletCharacter ℂ (5 * r),
              χ (c : ZMod (5 * r))⁻¹ *
                ∑ n ∈ Finset.Icc 1 N, χ n * (ArithmeticFunction.vonMangoldt n : ℂ) := by
            apply Finset.sum_congr rfl
            intro χ _
            rw [Finset.mul_sum]
    have hre := congrArg Complex.re hC
    rw [← hre]
    simp [Complex.mul_re, Complex.re_sum]
  -- Split off principal character χ = 1
  have hsplit : (∑ χ : DirichletCharacter ℂ (5 * r),
        χ (c : ZMod (5 * r))⁻¹ *
          ∑ n ∈ Finset.Icc 1 N, χ n * (ArithmeticFunction.vonMangoldt n : ℂ)).re ≤
      (125 / 100 : ℝ) * N := by
    rw [Fintype.sum_eq_add_sum_compl 1, Complex.add_re]
    have hp1 := principal_term_re_le (5 * r) N (c : ZMod (5 * r)) hc_unit
    have hpsi := h1 N hN24
    have hnonp := h2 r hr271 hr hr30 c hclt hc5 hcr N hNlo hNhi
    have hnonp' : (∑ i ∈ ({1}ᶜ : Finset (DirichletCharacter ℂ (5 * r))), i (c : ZMod (5 * r))⁻¹ * ∑ n ∈ Finset.Icc 1 N, i n * (ArithmeticFunction.vonMangoldt n : ℂ)).re ≤ (13 / 100 : ℝ) * N := by
      convert hnonp
    linarith
  -- Combine into log inequality
  have htheta_bound : ((4 * (r - 1) : ℕ) : ℝ) * Real.log (P : ℝ) ≤ (5 / 4 : ℝ) * N := by
    have hle1 : Real.log (P : ℝ) ≤
        ∑ n ∈ (Finset.Icc 1 N).filter (fun n => n % (5 * r) = c),
          ArithmeticFunction.vonMangoldt n := by
      rw [hlogP]; exact theta_le_psi_mod r c N
    have hphi_cast : ((5 * r).totient : ℝ) = ((4 * (r - 1) : ℕ) : ℝ) := by
      exact_mod_cast hphi
    have hmul : ((4 * (r - 1) : ℕ) : ℝ) * Real.log (P : ℝ) ≤
        ((5 * r).totient : ℝ) *
          ∑ n ∈ (Finset.Icc 1 N).filter (fun n => n % (5 * r) = c),
            ArithmeticFunction.vonMangoldt n := by
      rw [hphi_cast]
      exact mul_le_mul_of_nonneg_left hle1 (Nat.cast_nonneg _)
    linarith
  -- Exponentiate back to ℕ inequality
  have hlog_ineq : Real.log ((2 ^ N * P ^ (4 * (r - 1)) : ℕ) : ℝ) ≤ Real.log ((7 ^ N : ℕ) : ℝ) := by
    have hlog72 : (5 / 4 : ℝ) ≤ Real.log 7 - Real.log 2 := by
      have := five_fourths_le_log_seven_halves
      rwa [Real.log_div (by norm_num) (by norm_num)] at this
    push_cast
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow]
    have hN_nonneg : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    have hmul_log : (5 / 4 : ℝ) * (N : ℝ) ≤ (Real.log 7 - Real.log 2) * (N : ℝ) :=
      mul_le_mul_of_nonneg_right hlog72 hN_nonneg
    linarith
  have hreal : ((2 ^ N * P ^ (4 * (r - 1)) : ℕ) : ℝ) ≤ ((7 ^ N : ℕ) : ℝ) := by
    exact (Real.log_le_log_iff (by positivity) (by positivity)).mp hlog_ineq
  exact_mod_cast hreal

end OMA.R_OeisA236511_conjecture_R2_H3_R1_H2_R1_H2_R1
