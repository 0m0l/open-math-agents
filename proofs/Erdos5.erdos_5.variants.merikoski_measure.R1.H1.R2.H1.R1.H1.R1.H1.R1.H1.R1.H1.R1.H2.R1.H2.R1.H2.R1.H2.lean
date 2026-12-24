import OMAReductions.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2

open Real Complex
open scoped ArithmeticFunction.vonMangoldt

lemma sum_log_primeFactors_le (d : ℕ) (hd : d ≠ 0) :
    ∑ p ∈ d.primeFactors, Real.log (p : ℝ) ≤ Real.log (d : ℝ) := by
  have hne : ∀ p ∈ d.primeFactors, (p : ℝ) ≠ 0 := fun p hp =>
    Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero
  rw [← Real.log_prod hne]
  have hle : ∏ p ∈ d.primeFactors, p ≤ d := Nat.le_of_dvd (Nat.pos_of_ne_zero hd)
    (Nat.prod_primeFactors_dvd d)
  have hpos : 0 < ∏ p ∈ d.primeFactors, p :=
    Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
  apply Real.log_le_log
  · rw [← Nat.cast_prod]
    exact_mod_cast hpos
  · rw [← Nat.cast_prod]
    exact_mod_cast hle

set_option maxHeartbeats 1000000 in
theorem correction (d : ℕ) [NeZero d] (s : ℂ) (hs : 1 < s.re) :
    (LSeries (fun n : ℕ => (1 : DirichletCharacter ℂ d) (n : ZMod d) * (Λ n : ℂ)) s).re ≤
      (LSeries (fun n : ℕ => (Λ n : ℂ)) s).re + Real.log (d : ℝ) := by
  set f : ℕ → ℂ := fun n : ℕ => (1 : DirichletCharacter ℂ d) (n : ZMod d) * (Λ n : ℂ) with hfdef
  set g : ℕ → ℂ := fun n : ℕ => (Λ n : ℂ) with hgdef
  have hg : LSeriesSummable g s := ArithmeticFunction.LSeriesSummable_vonMangoldt hs
  have hf : LSeriesSummable f s := DirichletCharacter.LSeriesSummable_mul (1 : DirichletCharacter ℂ d) hg
  set D : ℕ → ℂ := g - f with hDdef
  have hDval : ∀ n : ℕ, D n = if IsUnit (n : ZMod d) then 0 else (Λ n : ℂ) := by
    intro n
    by_cases hu : IsUnit (n : ZMod d)
    · simp [hDdef, hfdef, hgdef, MulChar.one_apply hu, hu]
    · simp [hDdef, hfdef, hgdef, MulChar.map_nonunit _ hu, hu]
  set F : ℕ → ℝ := fun n => ‖LSeries.term D s n‖ with hFdef
  have hF0 : ∀ n, 0 ≤ F n := fun n => norm_nonneg _
  -- the reindexing map
  let φ : d.primeFactors × ℕ → ℕ := fun x => (x.1 : ℕ) ^ (x.2 + 1)
  have hφ : Function.Injective φ := by
    rintro ⟨⟨p, hp⟩, k⟩ ⟨⟨q, hq⟩, m⟩ h
    have h' : p ^ (k + 1) = q ^ (m + 1) := h
    obtain ⟨h1, h2⟩ := Nat.Prime.pow_inj (Nat.prime_of_mem_primeFactors hp)
      (Nat.prime_of_mem_primeFactors hq) h'
    subst h1; subst h2; rfl
  have hsupp : ∀ n, n ∉ Set.range φ → F n = 0 := by
    intro n hn
    by_contra hne
    have hn0 : n ≠ 0 := by
      rintro rfl
      exact hne (by simp [hFdef])
    have hD0 : D n ≠ 0 := by
      intro h0
      exact hne (by simp [hFdef, LSeries.term, hn0, h0])
    rw [hDval] at hD0
    by_cases hu : IsUnit (n : ZMod d)
    · simp [hu] at hD0
    · simp only [hu, if_false, ne_eq, Complex.ofReal_eq_zero] at hD0
      obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff n).mp
        (ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hD0)
      have hnc : ¬ Nat.Coprime (p ^ k) d := fun hc => hu ((ZMod.isUnit_iff_coprime _ _).mpr hc)
      have hpd : p ∣ d := by
        by_contra hnd
        exact hnc (Nat.Coprime.pow_left k ((Nat.Prime.coprime_iff_not_dvd hp).mpr hnd))
      have hmem : p ∈ d.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpd, NeZero.ne d⟩
      apply hn
      refine ⟨(⟨p, hmem⟩, k - 1), ?_⟩
      show p ^ (k - 1 + 1) = p ^ k
      congr 1
      omega
  -- pointwise bound
  set B : d.primeFactors × ℕ → ℝ := fun x => Real.log ((x.1 : ℕ) : ℝ) * ((1 / 2 : ℝ) * (1 / 2 : ℝ) ^ x.2)
    with hBdef
  have hbound : ∀ x, F (φ x) ≤ B x := by
    rintro ⟨⟨p, hp⟩, k⟩
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hn0 : p ^ (k + 1) ≠ 0 := pow_ne_zero _ hpp.ne_zero
    have hΛ : Λ (p ^ (k + 1)) = Real.log (p : ℝ) := by
      rw [ArithmeticFunction.vonMangoldt_apply_pow (Nat.succ_ne_zero k),
        ArithmeticFunction.vonMangoldt_apply_prime hpp]
    have hlogp : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hpp.one_lt.le)
    have hDn : ‖D (p ^ (k + 1))‖ ≤ Real.log (p : ℝ) := by
      rw [hDval]
      split_ifs
      · simpa using hlogp
      · rw [hΛ, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlogp]
    have hFn : F (p ^ (k + 1)) = ‖D (p ^ (k + 1))‖ / ((p ^ (k + 1) : ℕ) : ℝ) ^ s.re := by
      simp only [hFdef]
      rw [LSeries.norm_term_eq, if_neg hn0]
    show F (p ^ (k + 1)) ≤ Real.log (p : ℝ) * ((1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k)
    rw [hFn]
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpp.two_le
    have hN1 : (1 : ℝ) ≤ ((p ^ (k + 1) : ℕ) : ℝ) := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn0
    have hrp : ((p ^ (k + 1) : ℕ) : ℝ) ≤ ((p ^ (k + 1) : ℕ) : ℝ) ^ s.re := by
      calc ((p ^ (k + 1) : ℕ) : ℝ) = ((p ^ (k + 1) : ℕ) : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hN1 hs.le
    have h2p : (2 : ℝ) ^ (k + 1) ≤ ((p ^ (k + 1) : ℕ) : ℝ) := by
      push_cast
      exact pow_le_pow_left₀ (by norm_num) hp2 _
    have hpos2 : (0 : ℝ) < (2 : ℝ) ^ (k + 1) := by positivity
    have hden : (2 : ℝ) ^ (k + 1) ≤ ((p ^ (k + 1) : ℕ) : ℝ) ^ s.re := h2p.trans hrp
    have hhalf : (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k = 1 / (2 : ℝ) ^ (k + 1) := by
      rw [pow_succ, one_div_pow, one_div, one_div, one_div, mul_inv]
      ring
    rw [hhalf, mul_one_div]
    calc ‖D (p ^ (k + 1))‖ / ((p ^ (k + 1) : ℕ) : ℝ) ^ s.re
        ≤ Real.log (p : ℝ) / ((p ^ (k + 1) : ℕ) : ℝ) ^ s.re :=
          div_le_div_of_nonneg_right hDn (by positivity)
      _ ≤ Real.log (p : ℝ) / (2 : ℝ) ^ (k + 1) := div_le_div_of_nonneg_left hlogp hpos2 hden
  -- summability and value of B
  have hsA : Summable fun x : d.primeFactors => ‖Real.log ((x : ℕ) : ℝ)‖ := Summable.of_finite
  have hsG : Summable fun k : ℕ => ‖(1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k‖ := by
    have := (summable_geometric_two).mul_left (1 / 2 : ℝ)
    refine this.congr fun k => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hBsum : Summable B := summable_mul_of_summable_norm hsA hsG
  have hBval : ∑' x, B x ≤ Real.log (d : ℝ) := by
    rw [hBdef, ← tsum_mul_tsum_of_summable_norm hsA hsG, tsum_mul_left, tsum_geometric_two,
      tsum_fintype, Finset.sum_coe_sort d.primeFactors (fun p => Real.log (p : ℝ))]
    have := sum_log_primeFactors_le d (NeZero.ne d)
    linarith
  have hFφ : Summable (F ∘ φ) := Summable.of_nonneg_of_le (fun x => hF0 _) hbound hBsum
  have hFs : Summable F := (hφ.summable_iff hsupp).mp hFφ
  have hFt : ∑' n, F n ≤ Real.log (d : ℝ) := by
    have e : ∑' x, F (φ x) = ∑' n, F n := hφ.tsum_eq (by
      intro n hn
      by_contra hr
      exact hn (hsupp n hr))
    rw [← e]
    exact (hFφ.tsum_le_tsum hbound hBsum).trans hBval
  have hsub : LSeries D s = LSeries g s - LSeries f s := LSeries_sub hg hf
  have hnorm : ‖LSeries D s‖ ≤ ∑' n, F n := norm_tsum_le_tsum_norm hFs
  have hre : -(LSeries D s).re ≤ ‖LSeries D s‖ := by
    have := Complex.abs_re_le_norm (LSeries D s)
    linarith [neg_abs_le (LSeries D s).re]
  rw [hsub, Complex.sub_re] at hre
  rw [hsub] at hnorm
  linarith

end OMA.P_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2

theorem OMA.solution : OMA.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro d _ s hs
  exact OMA.P_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2.correction d s hs
