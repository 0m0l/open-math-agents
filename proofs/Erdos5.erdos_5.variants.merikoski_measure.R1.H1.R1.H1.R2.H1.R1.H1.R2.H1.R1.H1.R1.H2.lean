import OMAReductions.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1_H1_R2_H1_R1_H1_R2_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1_H1_R2_H1_R1_H1_R2_H1_R1_H1_R1_H2

open Filter Real Finset
open scoped Topology BigOperators

lemma char_eq_prim {q : ℕ} (χ : DirichletCharacter ℂ q) (k : ℕ) :
    χ (k : ZMod q) =
      if Nat.Coprime k q then χ.primitiveCharacter (k : ZMod χ.conductor) else 0 := by
  by_cases h : Nat.Coprime k q
  · rw [if_pos h]
    have hc : IsCoprime (k : ℤ) (q : ℤ) := Nat.isCoprime_iff_coprime.mpr h
    have := χ.primitiveCharacter_apply_of_isCoprime hc
    simpa using this.symm
  · rw [if_neg h]
    exact MulChar.map_nonunit χ (fun hu => h ((ZMod.isUnit_iff_coprime k q).mp hu))

lemma diff_le {q : ℕ} (χ : DirichletCharacter ℂ q) (n : ℕ) :
    ‖(∑ k ∈ Finset.Icc 1 n, χ (k : ZMod q) * (ArithmeticFunction.vonMangoldt k : ℂ)) -
      ∑ k ∈ Finset.Icc 1 n, χ.primitiveCharacter (k : ZMod χ.conductor) *
        (ArithmeticFunction.vonMangoldt k : ℂ)‖ ≤
      ∑ k ∈ (Finset.Icc 1 n).filter (fun k => ¬ Nat.Coprime k q),
        ArithmeticFunction.vonMangoldt k := by
  rw [← Finset.sum_sub_distrib, Finset.sum_filter]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [char_eq_prim χ k]
  have hΛ : 0 ≤ ArithmeticFunction.vonMangoldt k := ArithmeticFunction.vonMangoldt_nonneg
  by_cases h : Nat.Coprime k q
  · rw [if_pos h, if_neg (not_not.mpr h), sub_self, norm_zero]
  · rw [if_neg h, if_pos h, zero_mul, zero_sub, norm_neg, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg hΛ]
    have h1 := DirichletCharacter.norm_le_one χ.primitiveCharacter (k : ZMod χ.conductor)
    nlinarith

lemma bad_sum_le {q : ℕ} (hq : 1 ≤ q) (n : ℕ) :
    ∑ k ∈ (Finset.Icc 1 n).filter (fun k => ¬ Nat.Coprime k q),
        ArithmeticFunction.vonMangoldt k ≤ (Nat.log 2 n : ℝ) * Real.log (q : ℝ) := by
  set s := (Finset.Icc 1 n).filter (fun k => ¬ Nat.Coprime k q)
  set J := Nat.log 2 n
  have hsub : s.filter (fun k => ArithmeticFunction.vonMangoldt k ≠ 0) ⊆ (q ^ J).divisors := by
    intro k hk
    simp only [s, Finset.mem_filter, Finset.mem_Icc] at hk
    obtain ⟨⟨⟨_, hkn⟩, hcop⟩, hne⟩ := hk
    obtain ⟨p, j, hp, hj, rfl⟩ :=
      (isPrimePow_nat_iff _).mp (ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hne)
    have hpq : p ∣ q := by
      by_contra hpq
      exact hcop (Nat.Coprime.pow_left j ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpq))
    have h2j : 2 ^ j ≤ n := le_trans (Nat.pow_le_pow_left hp.two_le j) hkn
    have hjJ : j ≤ J := Nat.le_log_of_pow_le (by norm_num) h2j
    rw [Nat.mem_divisors]
    refine ⟨(pow_dvd_pow_of_dvd hpq j).trans (pow_dvd_pow q hjJ), ?_⟩
    exact pow_ne_zero _ (by omega)
  calc ∑ k ∈ s, ArithmeticFunction.vonMangoldt k
      = ∑ k ∈ s.filter (fun k => ArithmeticFunction.vonMangoldt k ≠ 0),
          ArithmeticFunction.vonMangoldt k := (Finset.sum_filter_ne_zero _).symm
    _ ≤ ∑ k ∈ (q ^ J).divisors, ArithmeticFunction.vonMangoldt k :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub
          (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
    _ = Real.log ((q ^ J : ℕ) : ℝ) := ArithmeticFunction.vonMangoldt_sum
    _ = (J : ℝ) * Real.log (q : ℝ) := by rw [Nat.cast_pow, Real.log_pow]

lemma analytic (c₁ c₂ : ℝ) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    ∀ᶠ X : ℕ in Filter.atTop,
      ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.exp (c₁ * Real.sqrt (Real.log (X : ℝ))) →
        ∀ n : ℕ, (X : ℝ) ^ (1 / 20 : ℝ) / 2 ≤ (n : ℝ) → n ≤ 3 * X →
          (Nat.log 2 n : ℝ) * Real.log (q : ℝ) ≤
            (n : ℝ) / 2 * Real.exp (-c₂ * Real.sqrt (Real.log (X : ℝ))) := by
  have hu : Tendsto (fun X : ℕ => Real.sqrt (Real.log (X : ℝ))) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hL : Tendsto (fun X : ℕ => Real.log (X : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [OMA.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1_H1_R2_H1_R1_H1_R2.poly_exp_sqrt_absorb
      3 one_pos (12 * c₁),
    hu.eventually_ge_atTop (20 * (1 + c₂)), hL.eventually_ge_atTop 2,
    eventually_ge_atTop 1] with X habs hubig hL2 hX1
  intro q hq hqle n hnlo hnhi
  set L := Real.log (X : ℝ)
  set u := Real.sqrt L
  have hXpos : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hL0 : 0 ≤ L := by linarith
  have hu2 : u ^ 2 = L := Real.sq_sqrt hL0
  have hu0 : 0 ≤ u := Real.sqrt_nonneg L
  have hnpos : (0 : ℝ) < n := by
    have : (0 : ℝ) < (X : ℝ) ^ (1 / 20 : ℝ) / 2 := by positivity
    linarith
  have hn0 : n ≠ 0 := by
    intro h; rw [h] at hnpos; simp at hnpos
  -- J * log 2 ≤ log n
  set J := Nat.log 2 n
  have hJ : (J : ℝ) * Real.log 2 ≤ Real.log (n : ℝ) := by
    have h2J : 2 ^ J ≤ n := Nat.pow_log_le_self 2 hn0
    have h2JR : (2 : ℝ) ^ J ≤ (n : ℝ) := by exact_mod_cast h2J
    have := Real.log_le_log (by positivity) h2JR
    rwa [Real.log_pow] at this
  have hlog2 : 0.69 < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have hlogn : Real.log (n : ℝ) ≤ 2 * L := by
    have h3 : (n : ℝ) ≤ 3 * (X : ℝ) := by exact_mod_cast hnhi
    have := Real.log_le_log hnpos h3
    rw [Real.log_mul (by norm_num) hXpos.ne'] at this
    have hl3 : Real.log 3 ≤ 2 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)
      linarith
    linarith
  have hJle : (J : ℝ) ≤ 3 * L := by
    have hJ0 : (0 : ℝ) ≤ J := Nat.cast_nonneg _
    nlinarith
  have hlogq0 : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast hq)
  have hlogq : Real.log (q : ℝ) ≤ c₁ * u := by
    have hqpos : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
    have := Real.log_le_log hqpos hqle
    rwa [Real.log_exp] at this
  have hlhs : (J : ℝ) * Real.log (q : ℝ) ≤ 3 * c₁ * u ^ 3 := by
    have := mul_le_mul hJle hlogq hlogq0 (by positivity)
    rw [← hu2] at this
    nlinarith
  -- 12 c₁ u^3 ≤ exp u
  have habs' : 12 * c₁ * u ^ 3 ≤ Real.exp u := by simpa using habs
  -- exp u ≤ exp(u^2/20) * exp(-c₂ u)
  have hexp : Real.exp u ≤ Real.exp (L / 20) * Real.exp (-c₂ * u) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    rw [← hu2]
    nlinarith
  have hXr : (X : ℝ) ^ (1 / 20 : ℝ) = Real.exp (L / 20) := by
    rw [Real.rpow_def_of_pos hXpos]
    congr 1
    ring
  have hE : Real.exp (L / 20) ≤ 2 * (n : ℝ) := by
    rw [← hXr]; linarith
  have hpos : 0 < Real.exp (-c₂ * u) := Real.exp_pos _
  calc (J : ℝ) * Real.log (q : ℝ) ≤ 3 * c₁ * u ^ 3 := hlhs
    _ ≤ Real.exp u / 4 := by linarith
    _ ≤ Real.exp (L / 20) * Real.exp (-c₂ * u) / 4 := by linarith
    _ ≤ (2 * (n : ℝ)) * Real.exp (-c₂ * u) / 4 := by nlinarith
    _ = (n : ℝ) / 2 * Real.exp (-c₂ * u) := by ring

end OMA.P_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1_H1_R2_H1_R1_H1_R2_H1_R1_H1_R1_H2

open OMA.P_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1_H1_R2_H1_R1_H1_R2_H1_R1_H1_R1_H2 in
theorem OMA.solution :
    OMA.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1_H1_R2_H1_R1_H1_R2_H1_R1_H1_R1.H2 := by
  intro c₁ c₂ hc₁ hc₂
  filter_upwards [analytic c₁ c₂ hc₁ hc₂] with X hX
  intro q hq hqle χ n hnlo hnhi
  exact (diff_le χ n).trans ((bad_sum_le hq n).trans (hX q hq hqle n hnlo hnhi))
