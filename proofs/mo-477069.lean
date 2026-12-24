import OMAStatements.S_mo_477069
import Mathlib

open Complex DirichletCharacter ArithmeticFunction
open OMA.S_mo_477069

private lemma zetaMul_prime_pow_eval {N : ℕ} (χ : DirichletCharacter ℂ N)
    {p r : ℕ} (hp : p.Prime) :
    χ.zetaMul (p ^ r) = ∑ i ∈ Finset.range (r + 1), (χ p) ^ i := by
  simp only [DirichletCharacter.zetaMul, ArithmeticFunction.coe_zeta_mul_apply,
    Nat.sum_divisors_prime_pow hp]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change toArithmeticFunction (fun x ↦ χ (x : ZMod N)) (p ^ i) = (χ p) ^ i
  simp [toArithmeticFunction, hp.ne_zero]

private lemma zetaMul_eq_natCast {N : ℕ} {χ : DirichletCharacter ℂ N} (hχ : χ ^ 2 = 1) (n : ℕ) :
    ∃ m : ℕ, χ.zetaMul n = (m : ℂ) := by
  rcases eq_or_ne n 0 with rfl | hn
  · exact ⟨0, by simp [ArithmeticFunction.map_zero]⟩
  · have hfac := χ.isMultiplicative_zetaMul.multiplicative_factorization χ.zetaMul hn
    have hprime : ∀ p ∈ n.primeFactors, ∃ m : ℕ, χ.zetaMul (p ^ n.factorization p) = (m : ℂ) := by
      intro p hp
      have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
      rw [zetaMul_prime_pow_eval χ hpp]
      rcases MulChar.isQuadratic_iff_sq_eq_one.mpr hχ p with h0 | h1 | hm1
      · refine ⟨1, ?_⟩
        rw [h0, Finset.sum_range_succ']; simp
      · refine ⟨n.factorization p + 1, ?_⟩
        simp [h1]
      · rw [hm1, neg_one_geom_sum]
        split_ifs
        · exact ⟨0, by simp⟩
        · exact ⟨1, by simp⟩
    choose mf hmf using hprime
    refine ⟨∏ p ∈ n.primeFactors.attach, mf p.1 p.2, ?_⟩
    rw [hfac, Finsupp.prod, Nat.support_factorization, Nat.cast_prod,
      ← Finset.prod_attach n.primeFactors]
    exact Finset.prod_congr rfl fun p _ ↦ hmf p.1 p.2

private lemma zetaMul_sq_ge_one {N : ℕ} {χ : DirichletCharacter ℂ N} (hχ : χ ^ 2 = 1)
    {m : ℕ} (hm : 1 ≤ m) :
    ∃ c : ℕ, 1 ≤ c ∧ χ.zetaMul (m ^ 2) = (c : ℂ) := by
  have hm0 : m ^ 2 ≠ 0 := pow_ne_zero 2 (by omega)
  have hfac := χ.isMultiplicative_zetaMul.multiplicative_factorization χ.zetaMul hm0
  have hprime : ∀ p ∈ (m ^ 2).primeFactors,
      ∃ c : ℕ, 1 ≤ c ∧ χ.zetaMul (p ^ (m ^ 2).factorization p) = (c : ℂ) := by
    intro p hp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hev : _root_.Even ((m ^ 2).factorization p) := by
      rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
      exact ⟨m.factorization p, by ring⟩
    rw [zetaMul_prime_pow_eval χ hpp]
    rcases MulChar.isQuadratic_iff_sq_eq_one.mpr hχ p with h0 | h1 | hm1
    · refine ⟨1, le_rfl, ?_⟩
      rw [h0, Finset.sum_range_succ']; simp
    · refine ⟨(m ^ 2).factorization p + 1, by omega, ?_⟩
      simp [h1]
    · rw [hm1, neg_one_geom_sum]
      have hne_ev : ¬ _root_.Even ((m ^ 2).factorization p + 1) :=
        Nat.not_even_iff_odd.mpr hev.add_one
      exact ⟨1, le_rfl, by simp⟩
  choose cf hcf using hprime
  refine ⟨∏ p ∈ (m ^ 2).primeFactors.attach, cf p.1 p.2, ?_, ?_⟩
  · exact Finset.one_le_prod' fun p _ ↦ (hcf p.1 p.2).1
  · rw [hfac, Finsupp.prod, Nat.support_factorization, Nat.cast_prod,
      ← Finset.prod_attach (m ^ 2).primeFactors]
    exact Finset.prod_congr rfl fun p _ ↦ (hcf p.1 p.2).2

private lemma zetaMul_LSeries_eq {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    {s : ℂ} (hs : 1 < s.re) :
    LSeries χ.zetaMul s = riemannZeta s * LFunction χ s := by
  have hsum_1 : LSeriesSummable (fun n ↦ (ArithmeticFunction.zeta : ArithmeticFunction ℂ) n) s :=
    LSeriesSummable_zeta_iff.mpr hs
  have hsum_χ : LSeriesSummable (fun n ↦ toArithmeticFunction (fun x ↦ χ (x : ZMod N)) n) s :=
    LSeriesSummable_of_bounded_of_one_lt_re (m := 1) (fun n hn ↦ by
      change ‖if n = 0 then (0 : ℂ) else χ (n : ZMod N)‖ ≤ 1
      simpa only [hn, ↓reduceIte] using DirichletCharacter.norm_le_one χ _) hs
  have hmul := ArithmeticFunction.LSeries_mul' hsum_1 hsum_χ
  have h1 : LSeries (fun n ↦ (ArithmeticFunction.zeta : ArithmeticFunction ℂ) n) s = riemannZeta s := by
    rw [← LSeries_one_eq_riemannZeta hs]
    exact LSeries_congr (fun {n} hn ↦ by simp [ArithmeticFunction.zeta_apply, hn]) s
  have h2 : LSeries (fun n ↦ toArithmeticFunction (fun x ↦ χ (x : ZMod N)) n) s = LFunction χ s := by
    rw [DirichletCharacter.LFunction_eq_LSeries χ hs]
    exact LSeries_congr (fun {n} hn ↦ by simp [toArithmeticFunction, hn]) s
  calc LSeries χ.zetaMul s
      = LSeries (fun n ↦ (ArithmeticFunction.zeta : ArithmeticFunction ℂ) n) s *
          LSeries (fun n ↦ toArithmeticFunction (fun x ↦ χ (x : ZMod N)) n) s := hmul
    _ = riemannZeta s * LFunction χ s := by rw [h1, h2]

theorem OMA.solution : type_of% @OMA.S_mo_477069.main := by
  refine ⟨?_, ?_⟩
  · -- Part 1: discriminant condition comparison (d = 24 and d = 5)
    have hsq6 : Squarefree (6 : ℕ) := by
      intro x hx
      have hle : x ≤ 6 := Nat.le_of_dvd (by norm_num) (dvd_trans ⟨x, by ring⟩ hx)
      interval_cases x <;> simp_all
    have hv24 : padicValNat 2 24 = 3 := by
      have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      rw [show (24 : ℕ) = 2 ^ 3 * 3 by norm_num,
        padicValNat.mul (by norm_num) (by norm_num),
        padicValNat.prime_pow,
        padicValNat.eq_zero_of_not_dvd (by norm_num : ¬ (2 ∣ 3))]
    have hv5 : padicValNat 2 5 = 0 := by
      have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      exact padicValNat.eq_zero_of_not_dvd (by norm_num : ¬ (2 ∣ 5))
    refine ⟨?_, ?_, ?_, ?_⟩
    · right; exact ⟨by norm_num, by simpa using hsq6, by norm_num⟩
    · rintro ⟨_, _, _, hmod⟩
      have := hmod (by omega)
      rw [hv24] at this; norm_num at this
    · refine ⟨by norm_num, ?_, ?_, ?_⟩
      · intro p hp hp2 hd
        have hle : p ^ 2 ≤ 5 := Nat.le_of_dvd (by norm_num) hd
        have hp_le : p ≤ 2 := by nlinarith
        have := hp.two_le; omega
      · left; exact hv5
      · intro h0; omega
    · rintro (⟨_, h3⟩ | ⟨h4, _, _⟩) <;> norm_num at *
  · -- Part 2: zetaMul factorization, prime powers, positivity, lower bound, nonvanishing
    intro N _ χ
    refine ⟨χ.isMultiplicative_zetaMul, ?_, ?_, ?_⟩
    · intro s hs
      exact ⟨χ.LSeriesSummable_zetaMul hs, zetaMul_LSeries_eq χ hs⟩
    · intro hχ
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro p r hp
        refine ⟨?_, ?_, ?_⟩
        · intro h1; rw [zetaMul_prime_pow_eval χ hp]; simp [h1]
        · intro hm1
          rw [zetaMul_prime_pow_eval χ hp, hm1, neg_one_geom_sum]
          by_cases hr : _root_.Even r
          · simp [hr, Nat.not_even_iff_odd.mpr hr.add_one]
          · have hodd : _root_.Odd r := Nat.not_even_iff_odd.mp hr
            simp [hr, hodd.add_one]
        · intro h0
          rw [zetaMul_prime_pow_eval χ hp, h0, Finset.sum_range_succ']; simp
      · exact fun n ↦ zetaMul_eq_natCast hχ n
      · exact fun m hm ↦ zetaMul_sq_ge_one hχ hm
      · intro σ hσ
        have hs1 : 1 < (σ : ℂ).re := by simpa using hσ
        have hs2 : 1 < ((2 * σ : ℝ) : ℂ).re := by simp; linarith
        have hsum_v : LSeriesSummable χ.zetaMul (σ : ℂ) := χ.LSeriesSummable_zetaMul hs1
        rw [← zetaMul_LSeries_eq χ hs1, ← LSeries_one_eq_riemannZeta hs2]
        have hsum_v_re : Summable (fun n : ℕ ↦ (LSeries.term χ.zetaMul (σ : ℂ) n).re) :=
          Complex.reCLM.summable hsum_v
        have hsum_2_re : Summable (fun m : ℕ ↦ (LSeries.term 1 ((2 * σ : ℝ) : ℂ) m).re) :=
          Complex.reCLM.summable (LSeriesSummable_one_iff.mpr hs2)
        have hre_v : (LSeries χ.zetaMul (σ : ℂ)).re = ∑' n : ℕ, (LSeries.term χ.zetaMul (σ : ℂ) n).re :=
          Complex.reCLM.map_tsum hsum_v
        have hre_2 : (LSeries 1 ((2 * σ : ℝ) : ℂ)).re = ∑' m : ℕ, (LSeries.term 1 ((2 * σ : ℝ) : ℂ) m).re :=
          Complex.reCLM.map_tsum (LSeriesSummable_one_iff.mpr hs2)
        rw [hre_v, hre_2]
        have hv_nonneg : ∀ n : ℕ, 0 ≤ (LSeries.term χ.zetaMul (σ : ℂ) n).re := by
          intro n
          by_cases hn : n = 0
          · subst hn; simp [LSeries.term]
          · obtain ⟨c, hc⟩ := zetaMul_eq_natCast hχ n
            simp only [LSeries.term_of_ne_zero hn, hc]
            have hcpow : ((n : ℂ) ^ (σ : ℂ)) = (((n : ℝ) ^ σ : ℝ) : ℂ) :=
              (Complex.ofReal_cpow (Nat.cast_nonneg n) σ).symm
            rw [hcpow]
            have : (c : ℂ) / (((n : ℝ) ^ σ : ℝ) : ℂ) = (((c : ℝ) / (n : ℝ) ^ σ : ℝ) : ℂ) := by push_cast; rfl
            rw [this, Complex.ofReal_re]
            positivity
        have hle_term : ∀ m : ℕ, (LSeries.term 1 ((2 * σ : ℝ) : ℂ) m).re ≤
            (LSeries.term χ.zetaMul (σ : ℂ) (m ^ 2)).re := by
          intro m
          by_cases hm : m = 0
          · subst hm; simp [LSeries.term]
          · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm
            have hm2 : m ^ 2 ≠ 0 := pow_ne_zero 2 hm
            obtain ⟨c, hc1, hc⟩ := zetaMul_sq_ge_one hχ hm1
            simp only [LSeries.term_of_ne_zero hm, LSeries.term_of_ne_zero hm2, Pi.one_apply, hc]
            have h1c : (m : ℂ) ^ ((2 * σ : ℝ) : ℂ) = (((m : ℝ) ^ (2 * σ) : ℝ) : ℂ) :=
              (Complex.ofReal_cpow (Nat.cast_nonneg m) (2 * σ)).symm
            have h2c : ((m ^ 2 : ℕ) : ℂ) ^ (σ : ℂ) = ((((m ^ 2 : ℕ) : ℝ) ^ σ : ℝ) : ℂ) :=
              (Complex.ofReal_cpow (Nat.cast_nonneg (m ^ 2)) σ).symm
            have hpow_eq : ((m ^ 2 : ℕ) : ℝ) ^ σ = (m : ℝ) ^ (2 * σ) := by
              rw [Nat.cast_pow, ← Real.rpow_natCast (m : ℝ) 2, ← Real.rpow_mul (Nat.cast_nonneg m)]
              norm_num
            rw [h1c, h2c, hpow_eq]
            have hl : (1 : ℂ) / (((m : ℝ) ^ (2 * σ) : ℝ) : ℂ) = ((1 / (m : ℝ) ^ (2 * σ) : ℝ) : ℂ) := by push_cast; rfl
            have hr : (c : ℂ) / (((m : ℝ) ^ (2 * σ) : ℝ) : ℂ) = (((c : ℝ) / (m : ℝ) ^ (2 * σ) : ℝ) : ℂ) := by push_cast; rfl
            rw [hl, hr, Complex.ofReal_re, Complex.ofReal_re]
            have hpos : 0 ≤ (m : ℝ) ^ (2 * σ) := by positivity
            exact div_le_div_of_nonneg_right (by exact_mod_cast hc1) hpos
        have hinj : Function.Injective (fun m : ℕ ↦ m ^ 2) := fun a b hab ↦ by nlinarith
        calc ∑' m : ℕ, (LSeries.term 1 ((2 * σ : ℝ) : ℂ) m).re
            ≤ ∑' m : ℕ, (LSeries.term χ.zetaMul (σ : ℂ) (m ^ 2)).re :=
              hsum_2_re.tsum_le_tsum hle_term (hsum_v_re.comp_injective hinj)
          _ ≤ ∑' n : ℕ, (LSeries.term χ.zetaMul (σ : ℂ) n).re :=
              (hsum_v_re.comp_injective hinj).tsum_le_tsum_of_inj (fun m ↦ m ^ 2) hinj
                (fun n _ ↦ hv_nonneg n) (fun _ ↦ le_rfl) hsum_v_re
    · intro hne
      exact DirichletCharacter.LFunction_apply_one_ne_zero hne
