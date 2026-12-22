import OMAReductions.R_oeis_a062964_R2

-- Step oeis-a062964.R2.H1: hypothesis H1 of reduction oeis-a062964.R2
-- Credit: @pankajarm
-- maha2: BBP integral representation and finite geometric remainder bound

namespace OMA.P_oeis_a062964_R2_H1

open OMA.S_oeis_a062964

private noncomputable def bbpPoly (u : ℝ) : ℝ :=
  4 - 2 * u ^ 3 - u ^ 4 - u ^ 5

private noncomputable def bbpIntegrand (u : ℝ) : ℝ :=
  16 * bbpPoly u / (16 - u ^ 8)

private noncomputable def bbpAntideriv (u : ℝ) : ℝ :=
  2 * Real.log (2 - u ^ 2) - 2 * Real.log (u ^ 2 - 2 * u + 2) + 4 * Real.arctan (u - 1)

private noncomputable def bbpTerm (k : ℕ) : ℝ :=
  (120 * ((k : ℝ) + 1) ^ 2 - 89 * ((k : ℝ) + 1) + 16) /
    (512 * ((k : ℝ) + 1) ^ 4 - 1024 * ((k : ℝ) + 1) ^ 3 +
      712 * ((k : ℝ) + 1) ^ 2 - 206 * ((k : ℝ) + 1) + 21)

private lemma bbpPoly_nonneg {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) : 0 ≤ bbpPoly u := by
  have hfact : bbpPoly u = (1 - u) * (4 + 4 * u + 4 * u ^ 2 + 2 * u ^ 3 + u ^ 4) := by
    unfold bbpPoly
    ring
  rw [hfact]
  have h1 : 0 ≤ 1 - u := by linarith
  have h2 : 0 ≤ 4 + 4 * u + 4 * u ^ 2 + 2 * u ^ 3 + u ^ 4 := by positivity
  exact mul_nonneg h1 h2

private lemma bbpPoly_le_four {u : ℝ} (hu0 : 0 ≤ u) : bbpPoly u ≤ 4 := by
  unfold bbpPoly
  have h1 : 0 ≤ 2 * u ^ 3 + u ^ 4 + u ^ 5 := by positivity
  linarith

private lemma denom_ge_fifteen {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) : 15 ≤ 16 - u ^ 8 := by
  have h : u ^ 8 ≤ 1 := pow_le_one₀ hu0 hu1
  linarith

private lemma bbpTerm_eq_partial (k : ℕ) :
    bbpTerm k = 4 / (8 * (k : ℝ) + 1) - 2 / (8 * (k : ℝ) + 4) -
      1 / (8 * (k : ℝ) + 5) - 1 / (8 * (k : ℝ) + 6) := by
  unfold bbpTerm
  have h1 : (8 * (k : ℝ) + 1) ≠ 0 := by positivity
  have h4 : (8 * (k : ℝ) + 4) ≠ 0 := by positivity
  have h5 : (8 * (k : ℝ) + 5) ≠ 0 := by positivity
  have h6 : (8 * (k : ℝ) + 6) ≠ 0 := by positivity
  have hd : 512 * ((k : ℝ) + 1) ^ 4 - 1024 * ((k : ℝ) + 1) ^ 3 +
      712 * ((k : ℝ) + 1) ^ 2 - 206 * ((k : ℝ) + 1) + 21 =
      (8 * (k : ℝ) + 1) * (2 * (k : ℝ) + 1) * (8 * (k : ℝ) + 5) * (4 * (k : ℝ) + 3) := by
    ring
  have hd0 : 512 * ((k : ℝ) + 1) ^ 4 - 1024 * ((k : ℝ) + 1) ^ 3 +
      712 * ((k : ℝ) + 1) ^ 2 - 206 * ((k : ℝ) + 1) + 21 ≠ 0 := by
    rw [hd]
    positivity
  rw [div_sub_div _ _ h1 h4,
    div_sub_div _ _ (mul_ne_zero h1 h4) h5,
    div_sub_div _ _ (mul_ne_zero (mul_ne_zero h1 h4) h5) h6,
    div_eq_div_iff hd0 (mul_ne_zero (mul_ne_zero (mul_ne_zero h1 h4) h5) h6)]
  ring

private lemma integral_pow_zero_one (m : ℕ) :
    ∫ u in (0 : ℝ)..1, u ^ m = 1 / ((m : ℝ) + 1) := by
  rw [integral_pow]
  have hm : m + 1 ≠ 0 := Nat.succ_ne_zero m
  rw [one_pow, zero_pow hm, sub_zero]

private lemma bbpTerm_div_pow_eq_integral (k : ℕ) :
    bbpTerm k / (16 : ℝ) ^ k =
      ∫ u in (0 : ℝ)..1, bbpPoly u * (u ^ 8 / 16) ^ k := by
  have hfun : (fun u : ℝ => bbpPoly u * (u ^ 8 / 16) ^ k) =
      fun u : ℝ =>
        (4 / (16 : ℝ) ^ k) * u ^ (8 * k) -
        (2 / (16 : ℝ) ^ k) * u ^ (8 * k + 3) -
        (1 / (16 : ℝ) ^ k) * u ^ (8 * k + 4) -
        (1 / (16 : ℝ) ^ k) * u ^ (8 * k + 5) := by
    ext u
    unfold bbpPoly
    rw [div_pow, ← pow_mul]
    ring
  rw [hfun]
  have hi0 : IntervalIntegrable (fun u : ℝ => (4 / (16 : ℝ) ^ k) * u ^ (8 * k))
      MeasureTheory.volume 0 1 := (by fun_prop : Continuous _).intervalIntegrable 0 1
  have hi3 : IntervalIntegrable (fun u : ℝ => (2 / (16 : ℝ) ^ k) * u ^ (8 * k + 3))
      MeasureTheory.volume 0 1 := (by fun_prop : Continuous _).intervalIntegrable 0 1
  have hi4 : IntervalIntegrable (fun u : ℝ => (1 / (16 : ℝ) ^ k) * u ^ (8 * k + 4))
      MeasureTheory.volume 0 1 := (by fun_prop : Continuous _).intervalIntegrable 0 1
  have hi5 : IntervalIntegrable (fun u : ℝ => (1 / (16 : ℝ) ^ k) * u ^ (8 * k + 5))
      MeasureTheory.volume 0 1 := (by fun_prop : Continuous _).intervalIntegrable 0 1
  rw [intervalIntegral.integral_sub ((hi0.sub hi3).sub hi4) hi5,
      intervalIntegral.integral_sub (hi0.sub hi3) hi4,
      intervalIntegral.integral_sub hi0 hi3,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul,
      integral_pow_zero_one, integral_pow_zero_one,
      integral_pow_zero_one, integral_pow_zero_one,
      bbpTerm_eq_partial]
  push_cast
  ring

private lemma x_cast_eq_sum_succ (m : ℕ) :
    (x (m + 1) : ℝ) = (16 : ℝ) ^ m * ∑ k ∈ Finset.range (m + 1), bbpTerm k / (16 : ℝ) ^ k := by
  induction m with
  | zero =>
    simp [x, bbpTerm]
  | succ m ih =>
    have hstep : (x (m + 1 + 1) : ℝ) = 16 * (x (m + 1) : ℝ) + bbpTerm (m + 1) := by
      simp only [x, bbpTerm]
      push_cast
      ring
    have h16 : (16 : ℝ) ^ (m + 1) ≠ 0 := by positivity
    rw [Finset.sum_range_succ _ (m + 1), mul_add, mul_div_cancel₀ _ h16, pow_succ', mul_assoc,
      hstep, ih]

private lemma hasDerivAt_bbpAntideriv {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    HasDerivAt bbpAntideriv (bbpIntegrand u) u := by
  have h1pos : 2 - u ^ 2 ≠ 0 := by nlinarith
  have h2pos : u ^ 2 - 2 * u + 2 ≠ 0 := by nlinarith
  have hd1 : HasDerivAt (fun t : ℝ => 2 - t ^ 2) (-2 * u) u :=
    ((hasDerivAt_const u (2 : ℝ)).sub (hasDerivAt_pow 2 u)).congr_deriv (by norm_num)
  have hdlog1 : HasDerivAt (fun t : ℝ => 2 * Real.log (2 - t ^ 2))
      (2 * (-2 * u / (2 - u ^ 2))) u :=
    (hd1.log h1pos).const_mul 2
  have hd2 : HasDerivAt (fun t : ℝ => t ^ 2 - 2 * t + 2) (2 * u - 2) u :=
    (((hasDerivAt_pow 2 u).sub ((hasDerivAt_id u).const_mul 2)).add_const (2 : ℝ)).congr_deriv
      (by norm_num)
  have hdlog2 : HasDerivAt (fun t : ℝ => 2 * Real.log (t ^ 2 - 2 * t + 2))
      (2 * ((2 * u - 2) / (u ^ 2 - 2 * u + 2))) u :=
    (hd2.log h2pos).const_mul 2
  have hd3 : HasDerivAt (fun t : ℝ => 4 * Real.arctan (t - 1))
      (4 * (1 / (1 + (u - 1) ^ 2))) u := by
    have hsub : HasDerivAt (fun t : ℝ => t - 1) 1 u := by
      simpa using (hasDerivAt_id u).sub_const (1 : ℝ)
    have hat : HasDerivAt (fun t : ℝ => Real.arctan (t - 1)) (1 / (1 + (u - 1) ^ 2)) u := by
      have h := (Real.hasDerivAt_arctan (u - 1)).comp u hsub
      simpa [Function.comp_def, mul_one, one_div] using h
    exact hat.const_mul 4
  have hcomb : HasDerivAt bbpAntideriv
      (2 * (-2 * u / (2 - u ^ 2)) - 2 * ((2 * u - 2) / (u ^ 2 - 2 * u + 2)) +
        4 * (1 / (1 + (u - 1) ^ 2))) u :=
    (hdlog1.sub hdlog2).add hd3
  have heq : 2 * (-2 * u / (2 - u ^ 2)) - 2 * ((2 * u - 2) / (u ^ 2 - 2 * u + 2)) +
      4 * (1 / (1 + (u - 1) ^ 2)) = bbpIntegrand u := by
    unfold bbpIntegrand bbpPoly
    have hd16 : 16 - u ^ 8 ≠ 0 := by
      have := denom_ge_fifteen hu0 hu1
      linarith
    have hsq : 1 + (u - 1) ^ 2 = u ^ 2 - 2 * u + 2 := by ring
    rw [hsq, ← mul_div_assoc, ← mul_div_assoc, ← mul_div_assoc,
      div_sub_div _ _ h1pos h2pos,
      div_add_div _ _ (mul_ne_zero h1pos h2pos) h2pos,
      div_eq_div_iff (mul_ne_zero (mul_ne_zero h1pos h2pos) h2pos) hd16]
    ring
  rw [← heq]
  exact hcomb

private lemma integral_bbpIntegrand_eq_pi :
    ∫ u in (0 : ℝ)..1, bbpIntegrand u = Real.pi := by
  have hcont : ContinuousOn bbpIntegrand (Set.Icc 0 1) := by
    unfold bbpIntegrand bbpPoly
    refine ContinuousOn.div ?_ ?_ ?_
    · fun_prop
    · fun_prop
    · intro u hu
      have := denom_ge_fifteen hu.1 hu.2
      linarith
  have hint : IntervalIntegrable bbpIntegrand MeasureTheory.volume 0 1 :=
    hcont.intervalIntegrable_of_Icc (by norm_num)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u hu => by
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hu
      exact hasDerivAt_bbpAntideriv hu.1 hu.2)
    hint
  rw [hftc]
  unfold bbpAntideriv
  norm_num [Real.arctan_zero, Real.arctan_neg, Real.arctan_one]
  ring

private lemma tail_integral_eq (n : ℕ) (hn : 1 ≤ n) :
    Real.pi * (16 : ℝ) ^ (n - 1) - (x n : ℝ) =
      ∫ u in (0 : ℝ)..1, u ^ (8 * n) * bbpPoly u / (16 - u ^ 8) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  clear hn
  rw [Nat.add_sub_cancel, x_cast_eq_sum_succ m, ← integral_bbpIntegrand_eq_pi,
    mul_comm _ ((16 : ℝ) ^ m)]
  have hsum_int :
      ∑ k ∈ Finset.range (m + 1), bbpTerm k / (16 : ℝ) ^ k =
        ∫ u in (0 : ℝ)..1, ∑ k ∈ Finset.range (m + 1), bbpPoly u * (u ^ 8 / 16) ^ k := by
    have h1 : ∀ k ∈ Finset.range (m + 1),
        IntervalIntegrable (fun u : ℝ => bbpPoly u * (u ^ 8 / 16) ^ k) MeasureTheory.volume 0 1 := by
      intro k _
      unfold bbpPoly
      exact (by fun_prop : Continuous _).intervalIntegrable 0 1
    rw [intervalIntegral.integral_finsetSum h1]
    exact Finset.sum_congr rfl fun k _ => bbpTerm_div_pow_eq_integral k
  rw [hsum_int, ← mul_sub]
  have hint1 : IntervalIntegrable bbpIntegrand MeasureTheory.volume 0 1 := by
    refine (ContinuousOn.div ?_ ?_ ?_).intervalIntegrable_of_Icc (by norm_num)
    · unfold bbpPoly; fun_prop
    · fun_prop
    · intro u hu; have := denom_ge_fifteen hu.1 hu.2; linarith
  have hint2 : IntervalIntegrable
      (fun u : ℝ => ∑ k ∈ Finset.range (m + 1), bbpPoly u * (u ^ 8 / 16) ^ k)
      MeasureTheory.volume 0 1 := by
    have hc : Continuous (fun u : ℝ => ∑ k ∈ Finset.range (m + 1), bbpPoly u * (u ^ 8 / 16) ^ k) := by
      unfold bbpPoly
      fun_prop
    exact hc.intervalIntegrable 0 1
  rw [← intervalIntegral.integral_sub hint1 hint2, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro u hu
  dsimp only
  rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hu
  have hden : 16 - u ^ 8 ≠ 0 := by have := denom_ge_fifteen hu.1 hu.2; linarith
  have hrne : u ^ 8 / 16 ≠ 1 := by
    have hle : u ^ 8 ≤ 1 := pow_le_one₀ hu.1 hu.2
    linarith
  rw [← Finset.mul_sum, geom_sum_eq hrne]
  have hterm : (16 : ℝ) ^ m * (u ^ 8 / 16) ^ (m + 1) = u ^ (8 * (m + 1)) / 16 := by
    have h16m : (16 : ℝ) ^ m ≠ 0 := by positivity
    rw [div_pow, ← pow_mul, pow_succ', ← div_div, mul_comm ((16 : ℝ) ^ m),
      div_mul_cancel₀ _ h16m]
  have hgeom : (16 : ℝ) ^ m * (((u ^ 8 / 16) ^ (m + 1) - 1) / (u ^ 8 / 16 - 1)) =
      (16 * (16 : ℝ) ^ m - u ^ (8 * (m + 1))) / (16 - u ^ 8) := by
    have hsub : u ^ 8 / 16 - 1 ≠ 0 := sub_ne_zero.mpr hrne
    rw [← mul_div_assoc, mul_sub, mul_one, hterm, div_eq_div_iff hsub hden]
    ring
  unfold bbpIntegrand
  rw [mul_sub, ← mul_assoc, mul_comm ((16 : ℝ) ^ m) (bbpPoly u), mul_assoc (bbpPoly u),
    hgeom, ← mul_div_assoc, ← mul_div_assoc, ← sub_div]
  congr 1
  ring

private lemma tail_pos (n : ℕ) :
    0 < ∫ u in (0 : ℝ)..1, u ^ (8 * n) * bbpPoly u / (16 - u ^ 8) := by
  have hcont : ContinuousOn (fun u : ℝ => u ^ (8 * n) * bbpPoly u / (16 - u ^ 8)) (Set.Icc 0 1) := by
    refine ContinuousOn.div ?_ ?_ ?_
    · unfold bbpPoly; fun_prop
    · fun_prop
    · intro u hu; have := denom_ge_fifteen hu.1 hu.2; linarith
  apply intervalIntegral.integral_pos (by norm_num : (0 : ℝ) < 1) hcont
  · intro u hu
    have hnum : 0 ≤ u ^ (8 * n) * bbpPoly u :=
      mul_nonneg (pow_nonneg hu.1.le _) (bbpPoly_nonneg hu.1.le hu.2)
    have hden : 0 < 16 - u ^ 8 := by have := denom_ge_fifteen hu.1.le hu.2; linarith
    exact div_nonneg hnum hden.le
  · refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
    have hp : (0 : ℝ) < (1 / 2 : ℝ) ^ (8 * n) := by positivity
    have hpoly : (0 : ℝ) < bbpPoly (1 / 2) := by unfold bbpPoly; norm_num
    have hden : (0 : ℝ) < 16 - (1 / 2 : ℝ) ^ 8 := by norm_num
    exact div_pos (mul_pos hp hpoly) hden

private lemma tail_lt_one_div_sixteen (n : ℕ) (hn : 1 ≤ n) :
    (∫ u in (0 : ℝ)..1, u ^ (8 * n) * bbpPoly u / (16 - u ^ 8)) < 1 / 16 := by
  have hint1 : IntervalIntegrable
      (fun u : ℝ => u ^ (8 * n) * bbpPoly u / (16 - u ^ 8)) MeasureTheory.volume 0 1 := by
    refine (ContinuousOn.div ?_ ?_ ?_).intervalIntegrable_of_Icc (by norm_num)
    · unfold bbpPoly; fun_prop
    · fun_prop
    · intro u hu; have := denom_ge_fifteen hu.1 hu.2; linarith
  have hint2 : IntervalIntegrable
      (fun u : ℝ => (4 / 15 : ℝ) * u ^ (8 * n)) MeasureTheory.volume 0 1 :=
    (by fun_prop : Continuous _).intervalIntegrable 0 1
  have hle : (∫ u in (0 : ℝ)..1, u ^ (8 * n) * bbpPoly u / (16 - u ^ 8)) ≤
      ∫ u in (0 : ℝ)..1, (4 / 15 : ℝ) * u ^ (8 * n) := by
    apply intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1) hint1 hint2
    intro u hu
    have hnum : u ^ (8 * n) * bbpPoly u ≤ u ^ (8 * n) * 4 :=
      mul_le_mul_of_nonneg_left (bbpPoly_le_four hu.1) (pow_nonneg hu.1 _)
    have hnum0 : 0 ≤ u ^ (8 * n) * bbpPoly u :=
      mul_nonneg (pow_nonneg hu.1 _) (bbpPoly_nonneg hu.1 hu.2)
    have hden : (15 : ℝ) ≤ 16 - u ^ 8 := denom_ge_fifteen hu.1 hu.2
    have hstep1 : u ^ (8 * n) * bbpPoly u / (16 - u ^ 8) ≤ u ^ (8 * n) * 4 / 15 := by
      calc
        u ^ (8 * n) * bbpPoly u / (16 - u ^ 8)
            ≤ u ^ (8 * n) * bbpPoly u / 15 :=
              div_le_div_of_nonneg_left hnum0 (by norm_num) hden
        _ ≤ u ^ (8 * n) * 4 / 15 :=
              div_le_div_of_nonneg_right hnum (by norm_num)
    linarith
  rw [intervalIntegral.integral_const_mul, integral_pow_zero_one] at hle
  have hn' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hpos : (0 : ℝ) < (8 * (n : ℝ) + 1) := by positivity
  have hbound : (4 / 15 : ℝ) * (1 / ((8 * n : ℕ) + 1 : ℝ)) < 1 / 16 := by
    push_cast
    rw [div_mul_div_comm, mul_one, div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  exact lt_of_le_of_lt hle hbound

end OMA.P_oeis_a062964_R2_H1

theorem OMA.solution : OMA.R_oeis_a062964_R2.H1 := by
  intro n hn
  have h1 : 1 ≤ n := by omega
  rw [OMA.P_oeis_a062964_R2_H1.tail_integral_eq n h1]
  exact ⟨OMA.P_oeis_a062964_R2_H1.tail_pos n,
    OMA.P_oeis_a062964_R2_H1.tail_lt_one_div_sixteen n h1⟩
