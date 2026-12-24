import OMAReductions.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1_H1_R2_H1_R1_H1_R2_H1_R1

open Filter Real Finset
open scoped BigOperators

private lemma psi_nat_eq_sum_Icc (n : ℕ) :
    Chebyshev.psi (n : ℝ) = ∑ k ∈ Finset.Icc 1 n, ArithmeticFunction.vonMangoldt k := by
  unfold Chebyshev.psi
  rw [Nat.floor_natCast]
  rfl

private lemma card_primeFactors_le_self (q : ℕ) (hq : 1 ≤ q) :
    q.primeFactors.card ≤ q := by
  have hsub : q.primeFactors ⊆ Finset.Icc 1 q := by
    intro p hp
    rw [Nat.mem_primeFactors] at hp
    rw [Finset.mem_Icc]
    exact ⟨hp.1.one_le, Nat.le_of_dvd (by omega) hp.2.1⟩
  calc q.primeFactors.card ≤ (Finset.Icc 1 q).card := Finset.card_le_card hsub
    _ = q := by simp

private lemma natLog_two_le_two_mul_log (n : ℕ) (hn : 1 ≤ n) :
    (Nat.log 2 n : ℝ) ≤ 2 * Real.log (n : ℝ) := by
  have hpow : (2 : ℕ) ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (by omega)
  have hpowR : ((2 : ℝ) ^ Nat.log 2 n) ≤ (n : ℝ) := by exact_mod_cast hpow
  have hlog : Real.log ((2 : ℝ) ^ Nat.log 2 n) ≤ Real.log (n : ℝ) :=
    Real.log_le_log (by positivity) hpowR
  rw [Real.log_pow] at hlog
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    linarith [Real.log_two_gt_d9]
  have hnonneg : (0 : ℝ) ≤ (Nat.log 2 n : ℝ) := Nat.cast_nonneg _
  nlinarith

private lemma coprime_vonMangoldt_sub_psi_bound (q n : ℕ) (hq : 1 ≤ q) (hn : 1 ≤ n) :
    |(∑ k ∈ (Finset.Icc 1 n).filter (fun k => Nat.Coprime k q),
        ArithmeticFunction.vonMangoldt k) - Chebyshev.psi (n : ℝ)| ≤
      2 * (q : ℝ) * (Real.log (n : ℝ)) ^ 2 := by
  rw [psi_nat_eq_sum_Icc]
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 n)
    (fun k => Nat.Coprime k q) (fun k => ArithmeticFunction.vonMangoldt k)
  set S : Finset ℕ := (Finset.Icc 1 n).filter (fun k => ¬ Nat.Coprime k q)
  have hdiff :
      (∑ k ∈ (Finset.Icc 1 n).filter (fun k => Nat.Coprime k q),
          ArithmeticFunction.vonMangoldt k) -
        ∑ k ∈ Finset.Icc 1 n, ArithmeticFunction.vonMangoldt k =
      -∑ k ∈ S, ArithmeticFunction.vonMangoldt k := by
    linarith
  rw [hdiff, abs_neg, abs_of_nonneg (Finset.sum_nonneg fun k _ => ArithmeticFunction.vonMangoldt_nonneg)]
  set S' : Finset ℕ := S.filter IsPrimePow
  have hsum_eq :
      ∑ k ∈ S, ArithmeticFunction.vonMangoldt k =
        ∑ k ∈ S', ArithmeticFunction.vonMangoldt k := by
    symm
    apply Finset.sum_filter_of_ne
    intro k _ hne
    exact not_not.mp ((ArithmeticFunction.vonMangoldt_eq_zero_iff).not.mp hne)
  rw [hsum_eq]
  set T : Finset ℕ :=
    (q.primeFactors ×ˢ Finset.Icc 1 (Nat.log 2 n)).image (fun pm => pm.1 ^ pm.2)
  have hsub : S' ⊆ T := by
    intro k hk
    simp only [S', S, Finset.mem_filter, Finset.mem_Icc] at hk
    rcases hk with ⟨⟨⟨hk1, hkn⟩, hnc⟩, hpp⟩
    rw [isPrimePow_nat_iff] at hpp
    rcases hpp with ⟨p, m, hp, hm, rfl⟩
    have hncp : ¬ Nat.Coprime p q := fun hc => hnc (hc.pow_left m)
    have hpdvd : p ∣ q := by
      by_contra hndvd
      exact hncp ((hp.coprime_iff_not_dvd).mpr hndvd)
    have hp_mem : p ∈ q.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hp, hpdvd, by omega⟩
    have hm_le : m ≤ Nat.log 2 n := by
      apply Nat.le_log_of_pow_le (by norm_num)
      calc 2 ^ m ≤ p ^ m := Nat.pow_le_pow_left hp.two_le m
        _ ≤ n := hkn
    refine Finset.mem_image.mpr ⟨(p, m), ?_, rfl⟩
    exact Finset.mem_product.mpr ⟨hp_mem, Finset.mem_Icc.mpr ⟨hm, hm_le⟩⟩
  have hcard : (S'.card : ℝ) ≤ (q : ℝ) * (Nat.log 2 n : ℝ) := by
    have hc : S'.card ≤ q * Nat.log 2 n := calc
      S'.card ≤ T.card := Finset.card_le_card hsub
      _ ≤ (q.primeFactors ×ˢ Finset.Icc 1 (Nat.log 2 n)).card := Finset.card_image_le
      _ = q.primeFactors.card * (Finset.Icc 1 (Nat.log 2 n)).card := Finset.card_product _ _
      _ = q.primeFactors.card * Nat.log 2 n := by simp
      _ ≤ q * Nat.log 2 n := Nat.mul_le_mul_right _ (card_primeFactors_le_self q hq)
    exact_mod_cast hc
  have hlog_nonneg : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  have hterm : ∀ k ∈ S', ArithmeticFunction.vonMangoldt k ≤ Real.log (n : ℝ) := by
    intro k hk
    simp only [S', S, Finset.mem_filter, Finset.mem_Icc] at hk
    have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
    have hkle : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hk.1.1.2
    exact (ArithmeticFunction.vonMangoldt_le_log).trans (Real.log_le_log hkpos hkle)
  have hsum_le : ∑ k ∈ S', ArithmeticFunction.vonMangoldt k ≤ (S'.card : ℝ) * Real.log (n : ℝ) := by
    calc ∑ k ∈ S', ArithmeticFunction.vonMangoldt k
        ≤ ∑ _k ∈ S', Real.log (n : ℝ) := Finset.sum_le_sum hterm
      _ = (S'.card : ℝ) * Real.log (n : ℝ) := by simp
  have hlog2 := natLog_two_le_two_mul_log n hn
  have hq0 : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
  calc ∑ k ∈ S', ArithmeticFunction.vonMangoldt k
      ≤ (S'.card : ℝ) * Real.log (n : ℝ) := hsum_le
    _ ≤ ((q : ℝ) * (Nat.log 2 n : ℝ)) * Real.log (n : ℝ) :=
        mul_le_mul_of_nonneg_right hcard hlog_nonneg
    _ ≤ ((q : ℝ) * (2 * Real.log (n : ℝ))) * Real.log (n : ℝ) := by
        apply mul_le_mul_of_nonneg_right _ hlog_nonneg
        exact mul_le_mul_of_nonneg_left hlog2 hq0
    _ = 2 * (q : ℝ) * (Real.log (n : ℝ)) ^ 2 := by ring

theorem OMA.solution :
    OMA.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1_H1_R2_H1_R1_H1_R2_H1_R1.H2 := by
  intro c₁ c₂ hc₁ hc₂
  set c : ℝ := c₁ + c₂
  have hc : 0 < c := add_pos hc₁ hc₂
  set U : ℝ := max (40 * c) 3000
  have hU1 : 40 * c ≤ U := le_max_left _ _
  have hU2 : 3000 ≤ U := le_max_right _ _
  have hU0 : 0 ≤ U := by linarith
  set X₀ : ℕ := Nat.ceil (Real.exp (U ^ 2)) + 100
  rw [Filter.eventually_atTop]
  refine ⟨X₀, fun X hX q hq hqle n hnlo hnhi => ?_⟩
  have hX_ge_exp : Real.exp (U ^ 2) ≤ (X : ℝ) := by
    have h1 : (Nat.ceil (Real.exp (U ^ 2)) : ℝ) ≤ (X : ℝ) := by
      exact_mod_cast (show Nat.ceil (Real.exp (U ^ 2)) ≤ X by omega)
    exact (Nat.le_ceil _).trans h1
  have hXpos : (0 : ℝ) < (X : ℝ) := lt_of_lt_of_le (Real.exp_pos _) hX_ge_exp
  have hlogX_ge : U ^ 2 ≤ Real.log (X : ℝ) := by
    have := Real.log_le_log (Real.exp_pos _) hX_ge_exp
    rwa [Real.log_exp] at this
  have hlogX_nonneg : 0 ≤ Real.log (X : ℝ) := le_trans (sq_nonneg U) hlogX_ge
  set u : ℝ := Real.sqrt (Real.log (X : ℝ))
  have hu_sq : u ^ 2 = Real.log (X : ℝ) := Real.sq_sqrt hlogX_nonneg
  have hu_ge_U : U ≤ u := by
    rw [← Real.sqrt_sq hU0]
    exact Real.sqrt_le_sqrt hlogX_ge
  have hu_ge_c : 40 * c ≤ u := le_trans hU1 hu_ge_U
  have hu_ge_3000 : 3000 ≤ u := le_trans hU2 hu_ge_U
  have hrpow : (X : ℝ) ^ (1 / 20 : ℝ) = Real.exp (u ^ 2 / 20) := by
    rw [Real.rpow_def_of_pos hXpos, hu_sq]
    ring_nf
  have hexp_ge_4 : 4 ≤ Real.exp (u ^ 2 / 20) := by
    have h1 : u ^ 2 / 20 + 1 ≤ Real.exp (u ^ 2 / 20) := Real.add_one_le_exp _
    nlinarith
  have hn_ge_2 : (2 : ℝ) ≤ (n : ℝ) := by
    rw [hrpow] at hnlo
    linarith
  have hn1 : 1 ≤ n := by
    have : (1 : ℝ) ≤ (n : ℝ) := by linarith
    exact_mod_cast this
  have hbound := coprime_vonMangoldt_sub_psi_bound q n hq hn1
  have hlogn_le : Real.log (n : ℝ) ≤ 2 * u ^ 2 := by
    have hn_le_3X : (n : ℝ) ≤ 3 * (X : ℝ) := by exact_mod_cast hnhi
    have hlog3_le : Real.log 3 ≤ 3 := by
      have h3 : (3 : ℝ) ≤ Real.exp 3 := by
        have := Real.add_one_le_exp (3 : ℝ)
        linarith
      have := Real.log_le_log (by positivity) h3
      rwa [Real.log_exp] at this
    calc Real.log (n : ℝ) ≤ Real.log (3 * (X : ℝ)) :=
          Real.log_le_log (by exact_mod_cast (show 0 < n by omega)) hn_le_3X
      _ = Real.log 3 + Real.log (X : ℝ) := Real.log_mul (by norm_num) (ne_of_gt hXpos)
      _ = Real.log 3 + u ^ 2 := by rw [hu_sq]
      _ ≤ 2 * u ^ 2 := by nlinarith
  have hlogn_nonneg : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn1)
  have hlogn_sq : (Real.log (n : ℝ)) ^ 2 ≤ 4 * u ^ 4 := by
    have := sq_le_sq' (by linarith) hlogn_le
    nlinarith
  have hdiff_ge : u ^ 2 / 40 ≤ u ^ 2 / 20 - c * u := by nlinarith
  have hexp_poly : 16 * u ^ 4 ≤ Real.exp (u ^ 2 / 40) := by
    have htaylor := Real.pow_div_factorial_le_exp (u ^ 2 / 40) (by positivity) 3
    have hfac : (Nat.factorial 3 : ℝ) = 6 := by norm_num [Nat.factorial]
    rw [hfac] at htaylor
    have hu2 : 9000000 ≤ u ^ 2 := by nlinarith
    have hstep : 16 * u ^ 4 ≤ (u ^ 2 / 40) ^ 3 / 6 := by
      have hu4 : 0 ≤ u ^ 4 := by positivity
      nlinarith
    exact hstep.trans htaylor
  have hexp_main : 16 * u ^ 4 * Real.exp (c * u) ≤ Real.exp (u ^ 2 / 20) := by
    have h1 : Real.exp (u ^ 2 / 40) ≤ Real.exp (u ^ 2 / 20 - c * u) :=
      Real.exp_le_exp.mpr hdiff_ge
    have h2 : 16 * u ^ 4 ≤ Real.exp (u ^ 2 / 20 - c * u) := hexp_poly.trans h1
    have h3 := mul_le_mul_of_nonneg_right h2 (Real.exp_pos (c * u)).le
    rwa [← Real.exp_add, sub_add_cancel] at h3
  have hq0 : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
  have hstep1 : 2 * (q : ℝ) * (Real.log (n : ℝ)) ^ 2 ≤ 8 * u ^ 4 * Real.exp (c₁ * u) := by
    have ha : 2 * (q : ℝ) * (Real.log (n : ℝ)) ^ 2 ≤ 2 * Real.exp (c₁ * u) * (4 * u ^ 4) := by
      have h1 : (q : ℝ) * (Real.log (n : ℝ)) ^ 2 ≤ Real.exp (c₁ * u) * (4 * u ^ 4) :=
        mul_le_mul hqle hlogn_sq (sq_nonneg _) (Real.exp_pos _).le
      linarith
    linarith
  have hstep2 : 8 * u ^ 4 * Real.exp (c₁ * u) ≤ (n : ℝ) * Real.exp (-c₂ * u) := by
    have hmul : 8 * u ^ 4 * Real.exp (c₁ * u) * Real.exp (c₂ * u) ≤ (n : ℝ) := by
      have hcombine : 8 * u ^ 4 * Real.exp (c₁ * u) * Real.exp (c₂ * u) =
          8 * u ^ 4 * Real.exp (c * u) := by
        rw [mul_assoc, ← Real.exp_add]
        congr 2
        simp only [c]
        ring
      rw [hcombine]
      rw [hrpow] at hnlo
      linarith
    have hpos := Real.exp_pos (c₂ * u)
    have hneg : -c₂ * u = -(c₂ * u) := by ring
    rw [hneg, Real.exp_neg]
    exact (le_mul_inv_iff₀ hpos).mpr hmul
  exact hbound.trans (hstep1.trans hstep2)
