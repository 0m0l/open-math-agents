import OMAStatements.S_oeis_a374334

/-!
At position n, the omitted BBP tail is within 21/(256 n^5) below
8/(32 n^2 + 28 n - 3). The first hypothesis excludes fractional parts
below this interval. The second tests the finite rational prefix only
when the fractional part lies inside it.
-/

namespace OMA.R_oeis_a374334_R1
open OMA.S_oeis_a374334 (r x)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a062964.R2.H1.lean (via LTS Wiki)
-- The integral proof is by @pankajarm. It is applied here to a rational
-- Horner prefix specified by its initial value and recursion.
private theorem coarse_remainder (raw : ℕ → ℚ) (hz : raw 0 = 0)
    (hs : ∀ k, raw (k+1) = 16*raw k+r (k+1)) (n : ℕ) (hn : 1 ≤ n) :
    0 < Real.pi*16^(n-1) - (raw n : ℝ) ∧ Real.pi*16^(n-1) - (raw n : ℝ) < 1/16 := by
  let bbpPoly (u : ℝ) : ℝ :=
    4 - 2 * u ^ 3 - u ^ 4 - u ^ 5

  let bbpIntegrand (u : ℝ) : ℝ :=
    16 * bbpPoly u / (16 - u ^ 8)

  let bbpAntideriv (u : ℝ) : ℝ :=
    2 * Real.log (2 - u ^ 2) - 2 * Real.log (u ^ 2 - 2 * u + 2) + 4 * Real.arctan (u - 1)

  let bbpTerm (k : ℕ) : ℝ :=
    (120 * ((k : ℝ) + 1) ^ 2 - 89 * ((k : ℝ) + 1) + 16) /
      (512 * ((k : ℝ) + 1) ^ 4 - 1024 * ((k : ℝ) + 1) ^ 3 +
        712 * ((k : ℝ) + 1) ^ 2 - 206 * ((k : ℝ) + 1) + 21)

  have bbpPoly_nonneg {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) : 0 ≤ bbpPoly u := by
    have hfact : bbpPoly u = (1 - u) * (4 + 4 * u + 4 * u ^ 2 + 2 * u ^ 3 + u ^ 4) := by
      unfold bbpPoly
      ring
    rw [hfact]
    have h1 : 0 ≤ 1 - u := by linarith
    have h2 : 0 ≤ 4 + 4 * u + 4 * u ^ 2 + 2 * u ^ 3 + u ^ 4 := by positivity
    exact mul_nonneg h1 h2

  have bbpPoly_le_four {u : ℝ} (hu0 : 0 ≤ u) : bbpPoly u ≤ 4 := by
    unfold bbpPoly
    have h1 : 0 ≤ 2 * u ^ 3 + u ^ 4 + u ^ 5 := by positivity
    linarith

  have denom_ge_fifteen {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) : 15 ≤ 16 - u ^ 8 := by
    have h : u ^ 8 ≤ 1 := pow_le_one₀ hu0 hu1
    linarith

  have bbpTerm_eq_partial (k : ℕ) :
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

  have integral_pow_zero_one (m : ℕ) :
      ∫ u in (0 : ℝ)..1, u ^ m = 1 / ((m : ℝ) + 1) := by
    rw [integral_pow]
    have hm : m + 1 ≠ 0 := Nat.succ_ne_zero m
    rw [one_pow, zero_pow hm, sub_zero]

  have bbpTerm_div_pow_eq_integral (k : ℕ) :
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

  have x_cast_eq_sum_succ (m : ℕ) :
      (raw (m + 1) : ℝ) = (16 : ℝ) ^ m * ∑ k ∈ Finset.range (m + 1), bbpTerm k / (16 : ℝ) ^ k := by
    induction m with
    | zero =>
      simp [hs, hz, bbpTerm, r]
    | succ m ih =>
      have hstep : (raw (m + 1 + 1) : ℝ) = 16 * (raw (m + 1) : ℝ) + bbpTerm (m + 1) := by
        simp only [hs, bbpTerm, r, Nat.cast_add, Nat.cast_one]
        push_cast
        ring
      have h16 : (16 : ℝ) ^ (m + 1) ≠ 0 := by positivity
      rw [Finset.sum_range_succ _ (m + 1), mul_add, mul_div_cancel₀ _ h16, pow_succ', mul_assoc,
        hstep, ih]

  have hasDerivAt_bbpAntideriv {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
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

  have integral_bbpIntegrand_eq_pi :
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

  have tail_integral_eq (n : ℕ) (hn : 1 ≤ n) :
      Real.pi * (16 : ℝ) ^ (n - 1) - (raw n : ℝ) =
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

  have tail_pos (n : ℕ) :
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

  have tail_lt_one_div_sixteen (n : ℕ) (hn : 1 ≤ n) :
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

  rw [tail_integral_eq n hn]
  exact ⟨tail_pos n, tail_lt_one_div_sixteen n hn⟩

private lemma compare {d : ℕ → ℝ} {K : ℝ} (bound : ∀ i, d i ≤ K)
    (step : ∀ i, 16 * d i ≤ d (i+1)) (j : ℕ) : d j ≤ 0 := by
  by_contra! h
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (K / d j) (by norm_num : 1 < (16:ℝ))
  have grow (i : ℕ) : 16^i * d j ≤ d (j+i) := by
    induction i with
    | zero => simp
    | succ i ih =>
      calc
        16^(i+1) * d j = 16*(16^i*d j) := by ring
        _ ≤ 16*d (j+i) := by linarith
        _ ≤ _ := step (j+i)
  exact (not_lt_of_ge ((grow k).trans (bound _))) ((div_lt_iff₀ h).mp hk)

private theorem sharp_enclosure (T : ℕ → ℝ) (bounded : ∀ j, 0 ≤ T j ∧ T j ≤ 1)
    (recur : ∀ j : ℕ, T j =
      (120*(j:ℝ)^2+391*j+318)/(512*(j:ℝ)^4+3072*(j:ℝ)^3+6856*(j:ℝ)^2+6738*j+2457)
        + T (j+1)/16) (j : ℕ) :
    let u := 8/(32*(j:ℝ)^2+92*j+57)
    u - 21/(256*((j:ℝ)+1)^5) ≤ T j ∧ T j ≤ u := by
  /- At index j = n-1 this is 8/(32 n² + 28 n - 3). -/
  let upper (j : ℝ) : ℝ := 8 / (32*j^2 + 92*j + 57)

  let width (j : ℝ) : ℝ := 21 / (256*(j+1)^5)

  /- The rational BBP summand r(n+1), with j = n-1. -/
  let term (j : ℝ) : ℝ :=
    (120*j^2 + 391*j + 318) / (512*j^4 + 3072*j^3 + 6856*j^2 + 6738*j + 2457)

  have upper_step (j : ℝ) (hj : 0 ≤ j) :
      term j + upper (j+1)/16 ≤ upper j := by
    rw [← sub_nonneg]
    unfold upper term
    field_simp
    ring_nf
    positivity

  have lower_step (j : ℝ) (hj : 0 ≤ j) :
      upper j - width j ≤ term j + (upper (j+1)-width (j+1))/16 := by
    rw [← sub_nonneg]
    unfold upper term width
    field_simp
    ring_nf
    positivity

  change upper j - width j ≤ T j ∧ T j ≤ upper j
  change ∀ j : ℕ, T j = term j + T (j+1)/16 at recur
  have hu (i : ℕ) : 0 ≤ upper i := by unfold upper; positivity
  have hu' (i : ℕ) : upper i ≤ 1 := by
    unfold upper
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith [sq_nonneg (i:ℝ), Nat.cast_nonneg (α := ℝ) i]
  have hw (i : ℕ) : 0 ≤ width i := by unfold width; positivity
  constructor
  · apply sub_nonpos.mp
    apply compare (d := fun i => upper i - width i - T i) (K := 1) _ _ j
    · intro i
      linarith [(bounded i).1, hw i, hu' i]
    · intro i
      have h := lower_step (i : ℝ) (by positivity)
      push_cast
      linarith [recur i]
  · apply sub_nonpos.mp
    apply compare (d := fun i => T i - upper i) (K := 1) _ _ j
    · intro i
      linarith [(bounded i).2, hu i]
    · intro i
      have h := upper_step (i : ℝ) (by positivity)
      push_cast
      linarith [recur i]

private lemma same_mod (raw : ℕ → ℚ) (hz0 : raw 0 = 0)
    (hs : ∀ k, raw (k+1) = 16*raw k+r (k+1)) (n : ℕ) : ∃ z : ℤ, raw n = x n + z := by
  induction n with
  | zero => exact ⟨0, by simp [x,hz0]⟩
  | succ n ih =>
    obtain ⟨z, hz⟩ := ih
    refine ⟨16*z + ⌊16*x n+r (n+1)⌋, ?_⟩
    rw [hs]
    change 16*raw n + r (n+1) = Int.fract (16*x n+r (n+1)) + _
    rw [hz, Int.fract]
    push_cast
    simp only [r, Nat.cast_add, Nat.cast_one]
    ring

private lemma digit_range (j : ℕ) : 0 ≤ ⌊16*x (j+1)⌋ ∧ ⌊16*x (j+1)⌋ < 16 := by
  change 0 ≤ ⌊16*Int.fract _⌋ ∧ ⌊16*Int.fract _⌋ < 16
  constructor
  · exact Int.floor_nonneg.mpr (mul_nonneg (by norm_num) (Int.fract_nonneg _))
  · apply Int.floor_lt.mpr
    norm_num only [Int.cast_ofNat]
    linarith [Int.fract_lt_one (16*x j+r (j+1))]


/-- The two tests are also necessary. The rational prefix test in H2 is
exactly the condition that subtracting the omitted tail preserves the floor. -/
private theorem digit_criteria (j : ℕ) :
    let n := j+1
    let u := 8/(32*(n:ℝ)^2+28*n-3)
    let f := Int.fract ((16:ℝ)^n*Real.pi)
    let q : ℚ := 16 * (List.range n).foldl (fun v i => 16*v + r (i+1)) 0
    (⌊16*x n⌋ = ⌊(16:ℝ)^n*Real.pi⌋ % 16) ↔
      u - 21/(256*(n:ℝ)^5) ≤ f ∧ (f < u → (⌊(16:ℝ)^n*Real.pi⌋ : ℚ) ≤ q) := by
  let raw (n : ℕ) : ℚ := (List.range n).foldl (fun v i => 16*v+r (i+1)) 0
  have hs (k : ℕ) : raw (k+1) = 16*raw k+r (k+1) := by
    simp [raw, List.range_succ, List.foldl_append]
  let T (k : ℕ) := 16*(Real.pi*(16:ℝ)^k-(raw (k+1) : ℝ))
  have bound (k : ℕ) : 0 ≤ T k ∧ T k ≤ 1 := by
    have h := coarse_remainder raw rfl hs (k+1) (by omega)
    simp only [Nat.add_sub_cancel] at h
    dsimp [T]
    constructor <;> linarith [h.1,h.2]
  have step (k : ℕ) : T k =
      (120*(k:ℝ)^2+391*k+318)/(512*(k:ℝ)^4+3072*(k:ℝ)^3+6856*(k:ℝ)^2+6738*k+2457)
      + T (k+1)/16 := by
    dsimp only [T]
    rw [hs (k+1)]
    unfold r
    push_cast
    rw [pow_succ]
    ring_nf
  let u := 8/(32*(((j+1:ℕ):ℝ))^2+28*(j+1:ℕ)-3)
  let y := (16:ℝ)^(j+1)*Real.pi
  let q : ℚ := 16*raw (j+1)
  change (⌊16*x (j+1)⌋ = ⌊y⌋ % 16) ↔
    u - 21/(256*((j+1:ℕ):ℝ)^5) ≤ Int.fract y ∧ (Int.fract y < u → (⌊y⌋ : ℚ) ≤ q)
  have he := sharp_enclosure T bound step j
  have eqU : u = 8/(32*(j:ℝ)^2+92*j+57) := by dsimp [u]; push_cast; ring_nf
  change _ ∧ _ at he
  rw [← eqU] at he
  have hsum : (q:ℝ) + T j = y := by dsimp [q,T,y]; push_cast; rw [pow_succ]; ring
  have floors : (⌊q⌋ = ⌊y⌋) ↔ (⌊16*x (j+1)⌋ = ⌊y⌋ % 16) := by
    obtain ⟨z, hz⟩ := same_mod raw rfl hs (j+1)
    have hq : q = 16*x (j+1)+(16*z : ℤ) := by dsimp [q]; rw [hz]; push_cast; ring
    have hr := digit_range j
    have hbelow : ⌊q⌋ ≤ ⌊y⌋ := by
      rw [← Rat.floor_cast (α := ℝ)]
      apply Int.floor_mono
      linarith [(bound j).1]
    have habove : ⌊y⌋ ≤ ⌊q⌋ + 1 := by
      rw [← Rat.floor_cast (α := ℝ), ← Int.floor_add_one]
      apply Int.floor_mono
      linarith [(bound j).2]
    rw [hq, Int.floor_add_intCast] at hbelow habove ⊢
    omega
  have hcrit : (⌊q⌋ = ⌊y⌋) ↔ (⌊y⌋ : ℚ) ≤ q := by
    constructor
    · intro h
      rw [← h]
      exact Int.floor_le q
    · intro h
      apply le_antisymm
      · rw [← Rat.floor_cast (α := ℝ)]
        apply Int.floor_mono
        linarith [(bound j).1]
      · exact Int.le_floor.mpr h
  rw [← floors, hcrit]
  constructor
  · intro h
    have hR : (⌊y⌋ : ℝ) ≤ (q:ℝ) := by exact_mod_cast h
    constructor
    · rw [Int.fract]
      push_cast
      linarith [he.1]
    · exact fun _ => h
  · rintro ⟨_, h⟩
    by_cases hsmall : Int.fract y < u
    · exact h hsmall
    · have hh := le_of_not_gt hsmall
      rw [Int.fract] at hh
      have hR : (⌊y⌋ : ℝ) ≤ (q:ℝ) := by linarith [he.2]
      exact_mod_cast hR

/-- Global lower separation of the scaled fractional part. -/
def H1 : Prop := ∀ n : ℕ, 1 ≤ n →
    8 / (32*(n:ℝ)^2+28*n-3) - 21 / (256*(n:ℝ)^5) ≤ Int.fract ((16:ℝ)^n*Real.pi)

/-- In the remaining narrow interval, the unrounded rational prefix reaches
the integer part of the scaled value of pi. -/
def H2 : Prop := ∀ n : ℕ, 1 ≤ n →
    let u : ℝ := 8 / (32*(n:ℝ)^2+28*n-3)
    let f := Int.fract ((16:ℝ)^n*Real.pi)
    u - 21 / (256*(n:ℝ)^5) ≤ f → f < u →
    (⌊(16:ℝ)^n*Real.pi⌋ : ℚ) ≤
      16 * (List.range n).foldl (fun v i => 16*v + r (i+1)) 0

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a374334.main := by
  intro hl hc n hn
  obtain ⟨j, rfl⟩ : ∃ j, n = j+1 := ⟨n-1, by omega⟩
  exact (digit_criteria j).2 ⟨hl _ hn, hc _ hn (hl _ hn)⟩

end OMA.R_oeis_a374334_R1
