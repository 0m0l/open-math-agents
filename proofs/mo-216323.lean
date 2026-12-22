import OMAStatements.S_mo_216323

open OMA.S_mo_216323

namespace OMA.P_mo_216323

open Complex Filter Topology
open scoped BigOperators

-- Helper 1: norm and power identities for (n : ℂ) ^ (-s)

lemma norm_natCast_cpow_neg (n : ℕ) (hn : n ≠ 0) (s : ℂ) :
    ‖(n : ℂ) ^ (-s)‖ = (n : ℝ) ^ (-s.re) := by
  have hpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hpos, Complex.neg_re]

lemma prime_cpow_neg_norm_lt_one (p : Nat.Primes) {s : ℂ} (hs : 0 < s.re) :
    ‖(p : ℂ) ^ (-s)‖ < 1 := by
  rw [norm_natCast_cpow_neg p p.prop.ne_zero s]
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast p.prop.one_lt
  exact Real.rpow_lt_one_of_one_lt_of_neg hp1 (neg_lt_zero.mpr hs)

lemma natCast_cpow_mul_nat (n : ℕ) (hn : n ≠ 0) (w : ℂ) (k : ℕ) :
    (n : ℂ) ^ ((k : ℂ) * w) = ((n : ℂ) ^ w) ^ k := by
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  rw [Complex.cpow_def_of_ne_zero hn', Complex.cpow_def_of_ne_zero hn', ← Complex.exp_nat_mul]
  congr 1
  ring

-- Helper 2: logTerm and zetaLog identities and analyticity

lemma logTerm_eq (p : Nat.Primes) {m : ℕ} (hm : 1 ≤ m) {s : ℂ} (hs : 0 < s.re) :
    logTerm p m s = -Complex.log (1 - (p : ℂ) ^ (-((m : ℂ) * s))) := by
  have hms : 0 < ((m : ℂ) * s).re := by
    rw [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero]
    exact mul_pos (Nat.cast_pos.mpr hm) hs
  have hlt : ‖(p : ℂ) ^ (-((m : ℂ) * s))‖ < 1 := prime_cpow_neg_norm_lt_one p hms
  have hsum := Complex.hasSum_taylorSeries_neg_log' hlt
  have heq : (fun k : ℕ => ((p : ℂ) ^ (-((m : ℂ) * s))) ^ (k + 1) / ((k : ℂ) + 1)) =
      (fun k : ℕ => (p : ℂ) ^ (-((m : ℂ) * ((k : ℂ) + 1) * s)) / ((k : ℂ) + 1)) := by
    funext k
    congr 1
    rw [← natCast_cpow_mul_nat p p.prop.ne_zero (-((m : ℂ) * s)) (k + 1)]
    congr 1
    push_cast
    ring
  rw [heq] at hsum
  exact hsum.tsum_eq

lemma zetaLog_eq_tsum_neg_log {w : ℂ} (hw : 0 < w.re) :
    zetaLog w = ∑' p : Nat.Primes, -Complex.log (1 - (p : ℂ) ^ (-w)) := by
  unfold zetaLog
  congr 1
  funext p
  have h := logTerm_eq p le_rfl hw
  simpa [logTerm] using h

lemma zetaLog_mul_eq_tsum_logTerm {m : ℕ} (hm : 1 ≤ m) {s : ℂ} (hs : 0 < s.re) :
    zetaLog ((m : ℂ) * s) = ∑' p : Nat.Primes, logTerm p m s := by
  unfold zetaLog logTerm
  congr 1
  funext p
  congr 1
  funext k
  congr 1
  congr 1
  ring

lemma exp_zetaLog_eq_riemannZeta {w : ℂ} (hw : 1 < w.re) :
    Complex.exp (zetaLog w) = riemannZeta w := by
  rw [zetaLog_eq_tsum_neg_log (zero_lt_one.trans hw)]
  exact riemannZeta_eulerProduct_exp_log hw

lemma summable_primes_rpow_neg {σ : ℝ} (hσ : 1 < σ) :
    Summable (fun p : Nat.Primes => (p : ℝ) ^ (-σ)) := by
  have hnat : Summable (fun n : ℕ => ((n : ℝ) ^ σ)⁻¹) := Real.summable_nat_rpow_inv.mpr hσ
  have hnat' : Summable (fun n : ℕ => (n : ℝ) ^ (-σ)) := by
    convert hnat using 1
    funext n
    rw [Real.rpow_neg (Nat.cast_nonneg n)]
  exact hnat'.comp_injective Subtype.coe_injective

lemma norm_log_one_sub_le {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) :
    ‖Complex.log (1 - z)‖ ≤ 2 * ‖z‖ := by
  have hlt : ‖z‖ < 1 := lt_of_le_of_lt hz (by norm_num)
  have hsum := Complex.hasSum_taylorSeries_neg_log' hlt
  have hnorm_sum : Summable (fun k : ℕ => ‖z‖ ^ (k + 1)) := by
    have h := (summable_geometric_of_lt_one (norm_nonneg z) hlt).mul_left ‖z‖
    exact h.congr fun k => (pow_succ' ‖z‖ k).symm
  have hle : ∀ k : ℕ, ‖z ^ (k + 1) / ((k : ℂ) + 1)‖ ≤ ‖z‖ ^ (k + 1) := by
    intro k
    rw [norm_div, norm_pow]
    have h1 : (1 : ℝ) ≤ ‖(k : ℂ) + 1‖ := by
      rw [← Nat.cast_add_one, Complex.norm_natCast]
      exact_mod_cast Nat.succ_pos k
    exact div_le_self (pow_nonneg (norm_nonneg z) _) h1
  have h1 : ‖-Complex.log (1 - z)‖ ≤ ∑' k : ℕ, ‖z‖ ^ (k + 1) := by
    rw [← hsum.tsum_eq]
    exact norm_tsum_le_tsum_norm (hnorm_sum.of_nonneg_of_le (fun _ => norm_nonneg _) hle)
      |>.trans (Summable.tsum_le_tsum hle
        (hnorm_sum.of_nonneg_of_le (fun _ => norm_nonneg _) hle) hnorm_sum)
  rw [norm_neg] at h1
  have hgeom : ∑' k : ℕ, ‖z‖ ^ (k + 1) = ‖z‖ * (1 - ‖z‖)⁻¹ := by
    have : (fun k : ℕ => ‖z‖ ^ (k + 1)) = (fun k : ℕ => ‖z‖ * ‖z‖ ^ k) := by
      funext k; rw [pow_succ']
    rw [this, tsum_mul_left, tsum_geometric_of_lt_one (norm_nonneg z) hlt]
  rw [hgeom] at h1
  have hinv : (1 - ‖z‖)⁻¹ ≤ 2 := by
    have hpos : (1 / 2 : ℝ) ≤ 1 - ‖z‖ := by linarith
    have hinv' := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) hpos
    simpa using hinv'
  calc ‖Complex.log (1 - z)‖ ≤ ‖z‖ * (1 - ‖z‖)⁻¹ := h1
    _ ≤ ‖z‖ * 2 := mul_le_mul_of_nonneg_left hinv (norm_nonneg z)
    _ = 2 * ‖z‖ := mul_comm _ _

lemma differentiableAt_natCast_cpow_neg (n : ℕ) (hn : n ≠ 0) (s : ℂ) :
    DifferentiableAt ℂ (fun w : ℂ => (n : ℂ) ^ (-w)) s := by
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have heq : (fun w : ℂ => (n : ℂ) ^ (-w)) = fun w => Complex.exp (Complex.log (n : ℂ) * (-w)) := by
    funext w
    rw [Complex.cpow_def_of_ne_zero hn']
  rw [heq]
  exact ((differentiableAt_id.neg).const_mul _).cexp

lemma one_sub_mem_slitPlane {z : ℂ} (hz : ‖z‖ < 1) : 1 - z ∈ Complex.slitPlane := by
  left
  rw [Complex.sub_re, Complex.one_re]
  have := Complex.re_le_norm z
  linarith

lemma one_add_mem_slitPlane {z : ℂ} (hz : ‖z‖ < 1) : 1 + z ∈ Complex.slitPlane := by
  left
  rw [Complex.add_re, Complex.one_re]
  have := Complex.neg_re z ▸ Complex.re_le_norm (-z)
  rw [norm_neg] at this
  linarith

lemma analyticAt_clog {w : ℂ} (hw : w ∈ Complex.slitPlane) : AnalyticAt ℂ Complex.log w :=
  DifferentiableOn.analyticOnNhd
    (fun z hz => (Complex.differentiableAt_log hz).differentiableWithinAt)
    Complex.isOpen_slitPlane w hw

lemma analyticOnNhd_zetaLog : AnalyticOnNhd ℂ zetaLog {w : ℂ | 1 < w.re} := by
  intro w0 hw0
  have hw0' : 1 < w0.re := hw0
  obtain ⟨σ, h1σ, hσw⟩ := exists_between hw0'
  set U : Set ℂ := {w : ℂ | σ < w.re}
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hw0U : w0 ∈ U := hσw
  have hdiff : DifferentiableOn ℂ (fun w => ∑' p : Nat.Primes, -Complex.log (1 - (p : ℂ) ^ (-w))) U := by
    refine Complex.differentiableOn_tsum_of_summable_norm
      ((summable_primes_rpow_neg h1σ).mul_left 2) ?_ hU_open ?_
    · intro p w hw
      have hw' : σ < w.re := hw
      have hwpos : 0 < w.re := by linarith
      have hlt : ‖(p : ℂ) ^ (-w)‖ < 1 := prime_cpow_neg_norm_lt_one p hwpos
      have hd1 : DifferentiableAt ℂ (fun s => 1 - (p : ℂ) ^ (-s)) w :=
        (differentiableAt_const (1 : ℂ)).fun_sub (differentiableAt_natCast_cpow_neg p p.prop.ne_zero w)
      exact (hd1.clog (one_sub_mem_slitPlane hlt)).neg.differentiableWithinAt
    · intro p w hw
      have hw' : σ < w.re := hw
      rw [norm_neg]
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast p.prop.two_le
      have hp1 : (1 : ℝ) ≤ (p : ℝ) := by linarith
      have hle1 : ‖(p : ℂ) ^ (-w)‖ ≤ (p : ℝ) ^ (-σ) := by
        rw [norm_natCast_cpow_neg p p.prop.ne_zero w]
        exact Real.rpow_le_rpow_of_exponent_le hp1 (neg_le_neg (le_of_lt hw'))
      have hle2 : (p : ℝ) ^ (-σ) ≤ 1 / 2 := by
        calc (p : ℝ) ^ (-σ) ≤ (p : ℝ) ^ (-(1 : ℝ)) :=
              Real.rpow_le_rpow_of_exponent_le hp1 (by linarith)
          _ = ((p : ℝ))⁻¹ := Real.rpow_neg_one (p : ℝ)
          _ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hp2
          _ = 1 / 2 := (one_div (2 : ℝ)).symm
      exact (norm_log_one_sub_le (hle1.trans hle2)).trans (mul_le_mul_of_nonneg_left hle1 (by norm_num))
  have hana : AnalyticAt ℂ (fun w => ∑' p : Nat.Primes, -Complex.log (1 - (p : ℂ) ^ (-w))) w0 :=
    (hdiff.analyticOnNhd hU_open) w0 hw0U
  refine hana.congr ?_
  filter_upwards [hU_open.mem_nhds hw0U] with w hw
  have hw' : σ < w.re := hw
  exact (zetaLog_eq_tsum_neg_log (by linarith)).symm

-- Helper 3: Conjunct 1 (F_term bounds, summability, Euler product, analyticity)

lemma pow_cardDistinctFactors_le_rpow (z : ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, n ≠ 0 →
      ‖z‖ ^ (ArithmeticFunction.cardDistinctFactors n) ≤ C * (n : ℝ) ^ ε := by
  set B : ℝ := max 1 ‖z‖
  have hB1 : 1 ≤ B := le_max_left 1 ‖z‖
  have hB0 : 0 ≤ B := by linarith
  have hBz : ‖z‖ ≤ B := le_max_right 1 ‖z‖
  obtain ⟨M, hM⟩ := exists_nat_gt (B ^ ε⁻¹)
  refine ⟨B ^ M, pow_nonneg hB0 M, fun n hn => ?_⟩
  have hcard : ArithmeticFunction.cardDistinctFactors n = n.primeFactors.card := rfl
  rw [hcard]
  have hstep1 : ‖z‖ ^ n.primeFactors.card ≤ ∏ _p ∈ n.primeFactors, B := by
    rw [Finset.prod_const]
    exact pow_le_pow_left₀ (norm_nonneg z) hBz _
  have hsplit : ∏ _p ∈ n.primeFactors, B =
      (∏ _p ∈ n.primeFactors.filter (· < M), B) *
      (∏ _p ∈ n.primeFactors.filter (fun p => ¬ p < M), B) := by
    rw [Finset.prod_filter_mul_prod_filter_not]
  have hlow : ∏ _p ∈ n.primeFactors.filter (· < M), B ≤ B ^ M := by
    rw [Finset.prod_const]
    have hsub : n.primeFactors.filter (· < M) ⊆ Finset.range M := by
      intro p hp
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
    exact pow_le_pow_right₀ hB1 ((Finset.card_le_card hsub).trans_eq (Finset.card_range M))
  have hhigh : ∏ _p ∈ n.primeFactors.filter (fun p => ¬ p < M), B ≤
      ∏ p ∈ n.primeFactors, (p : ℝ) ^ ε := by
    have h1 : ∏ _p ∈ n.primeFactors.filter (fun p => ¬ p < M), B ≤
        ∏ p ∈ n.primeFactors.filter (fun p => ¬ p < M), (p : ℝ) ^ ε := by
      refine Finset.prod_le_prod (fun _ _ => hB0) (fun p hp => ?_)
      have hpM : M ≤ p := Nat.le_of_not_lt (Finset.mem_filter.mp hp).2
      have hBp : B ^ ε⁻¹ ≤ (p : ℝ) := le_trans (le_of_lt hM) (by exact_mod_cast hpM)
      have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hB0 _) hBp (le_of_lt hε)
      rwa [← Real.rpow_mul hB0, inv_mul_cancel₀ hε.ne', Real.rpow_one] at hpow
    have h2 : ∏ p ∈ n.primeFactors.filter (fun p => ¬ p < M), (p : ℝ) ^ ε ≤
        ∏ p ∈ n.primeFactors, (p : ℝ) ^ ε := by
      rw [← Finset.prod_filter_mul_prod_filter_not n.primeFactors (fun p => ¬ p < M)]
      have hge1 : 1 ≤ ∏ p ∈ n.primeFactors.filter (fun p => ¬ ¬ p < M), (p : ℝ) ^ ε :=
        Finset.one_le_prod fun p hp =>
          Real.one_le_rpow
            (by exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).one_lt.le)
            (le_of_lt hε)
      exact le_mul_of_one_le_right
        (Finset.prod_nonneg fun p _ => Real.rpow_nonneg (Nat.cast_nonneg p) _) hge1
    exact h1.trans h2
  have hprod_le_n : ∏ p ∈ n.primeFactors, (p : ℝ) ^ ε ≤ (n : ℝ) ^ ε := by
    rw [Real.finsetProd_rpow n.primeFactors (fun p => (p : ℝ)) (fun p _ => Nat.cast_nonneg p)]
    have hdiv : (∏ p ∈ n.primeFactors, p) ∣ n := Nat.prod_primeFactors_dvd n
    have hle : (∏ p ∈ n.primeFactors, p) ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdiv
    have hle' : (∏ p ∈ n.primeFactors, (p : ℝ)) ≤ (n : ℝ) := by
      rw [← Nat.cast_prod]
      exact_mod_cast hle
    exact Real.rpow_le_rpow (Finset.prod_nonneg fun p _ => Nat.cast_nonneg p) hle' (le_of_lt hε)
  calc ‖z‖ ^ n.primeFactors.card ≤
      (∏ _p ∈ n.primeFactors.filter (· < M), B) *
      (∏ _p ∈ n.primeFactors.filter (fun p => ¬ p < M), B) := by rw [← hsplit]; exact hstep1
    _ ≤ B ^ M * (∏ p ∈ n.primeFactors, (p : ℝ) ^ ε) :=
      mul_le_mul hlow hhigh (Finset.prod_nonneg fun _ _ => hB0) (pow_nonneg hB0 M)
    _ ≤ B ^ M * (n : ℝ) ^ ε :=
      mul_le_mul_of_nonneg_left hprod_le_n (pow_nonneg hB0 M)

lemma norm_F_term_le (z s : ℂ) (n : ℕ) :
    ‖F_term z s n‖ ≤ if n = 0 then 0 else
      ‖z‖ ^ (ArithmeticFunction.cardDistinctFactors n) * (n : ℝ) ^ (-s.re) := by
  unfold F_term
  split_ifs with hn
  · simp
  · rw [norm_mul, norm_mul, norm_pow, norm_natCast_cpow_neg n hn s, Complex.norm_natCast]
    have hmu : ((ArithmeticFunction.moebius n).natAbs : ℝ) ≤ 1 := by
      have h1 : (ArithmeticFunction.moebius n).natAbs ≤ 1 := by
        by_cases hsq : Squarefree n
        · rw [ArithmeticFunction.moebius_apply_of_squarefree hsq]; simp
        · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]; simp
      exact_mod_cast h1
    calc ((ArithmeticFunction.moebius n).natAbs : ℝ) *
          ‖z‖ ^ ArithmeticFunction.cardDistinctFactors n * (n : ℝ) ^ (-s.re)
        ≤ 1 * ‖z‖ ^ ArithmeticFunction.cardDistinctFactors n * (n : ℝ) ^ (-s.re) := by
          gcongr
      _ = ‖z‖ ^ ArithmeticFunction.cardDistinctFactors n * (n : ℝ) ^ (-s.re) := by ring

lemma summable_norm_F_term_uniform (z : ℂ) {σ : ℝ} (hσ : 1 < σ) :
    ∃ u : ℕ → ℝ, Summable u ∧ ∀ s : ℂ, σ ≤ s.re → ∀ n : ℕ, ‖F_term z s n‖ ≤ u n := by
  let ε : ℝ := (σ - 1) / 2
  have hε : 0 < ε := by simp only [ε]; linarith
  obtain ⟨C, hC0, hC⟩ := pow_cardDistinctFactors_le_rpow z hε
  refine ⟨fun n => C * ((n : ℝ) ^ (σ - ε))⁻¹, ?_, ?_⟩
  · have hgt : 1 < σ - ε := by simp only [ε]; linarith
    exact (Real.summable_nat_rpow_inv.mpr hgt).mul_left C
  · intro s hs n
    by_cases hn : n = 0
    · subst hn
      simp only [F_term, ↓reduceIte, norm_zero]
      exact mul_nonneg hC0 (inv_nonneg.mpr (Real.rpow_nonneg (Nat.cast_nonneg 0) _))
    · have h1 := norm_F_term_le z s n
      rw [if_neg hn] at h1
      have hpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
      calc ‖F_term z s n‖ ≤ ‖z‖ ^ ArithmeticFunction.cardDistinctFactors n * (n : ℝ) ^ (-s.re) := h1
        _ ≤ (C * (n : ℝ) ^ ε) * (n : ℝ) ^ (-σ) := by
            apply mul_le_mul (hC n hn)
              (Real.rpow_le_rpow_of_exponent_le hn1 (neg_le_neg hs))
              (Real.rpow_nonneg (le_of_lt hpos) _)
              (mul_nonneg hC0 (Real.rpow_nonneg (le_of_lt hpos) _))
        _ = C * ((n : ℝ) ^ ε * (n : ℝ) ^ (-σ)) := mul_assoc _ _ _
        _ = C * (n : ℝ) ^ (ε + (-σ)) := by rw [← Real.rpow_add hpos]
        _ = C * (n : ℝ) ^ (-(σ - ε)) := by congr 2; ring
        _ = C * ((n : ℝ) ^ (σ - ε))⁻¹ := by rw [Real.rpow_neg (le_of_lt hpos)]

lemma F_term_one (z s : ℂ) : F_term z s 1 = 1 := by
  simp [F_term, ArithmeticFunction.cardDistinctFactors_apply]

lemma F_term_mul_coprime (z s : ℂ) {m n : ℕ} (h : m.Coprime n) :
    F_term z s (m * n) = F_term z s m * F_term z s n := by
  by_cases hm : m = 0
  · subst hm; simp [F_term]
  by_cases hn : n = 0
  · subst hn; simp [F_term]
  have hmn : m * n ≠ 0 := mul_ne_zero hm hn
  simp only [F_term, if_neg hm, if_neg hn, if_neg hmn]
  rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime h, Int.natAbs_mul,
    Nat.cast_mul, ArithmeticFunction.cardDistinctFactors_mul h, pow_add, Nat.cast_mul]
  have hcpow : ((m : ℂ) * (n : ℂ)) ^ (-s) = (m : ℂ) ^ (-s) * (n : ℂ) ^ (-s) := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_natCast]
    exact Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg m) (Nat.cast_nonneg n) (-s)
  rw [hcpow]
  ring

lemma tsum_F_term_prime_pow (z s : ℂ) (p : Nat.Primes) :
    ∑' k : ℕ, F_term z s ((p : ℕ) ^ k) = 1 + z * (p : ℂ) ^ (-s) := by
  have hzero : ∀ k : ℕ, 2 ≤ k → F_term z s ((p : ℕ) ^ k) = 0 := by
    intro k hk
    have hpk : (p : ℕ) ^ k ≠ 0 := pow_ne_zero k p.prop.ne_zero
    simp only [F_term, if_neg hpk]
    rw [ArithmeticFunction.moebius_apply_prime_pow p.prop (by omega)]
    rw [if_neg (by omega)]
    simp
  rw [tsum_eq_sum (s := {0, 1}) (fun k hk => hzero k (by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    omega))]
  rw [Finset.sum_pair (by decide)]
  rw [pow_zero, F_term_one, pow_one]
  congr 1
  simp only [F_term, if_neg p.prop.ne_zero, ArithmeticFunction.moebius_apply_prime p.prop]
  have hcdf : ArithmeticFunction.cardDistinctFactors (p : ℕ) = 1 :=
    ArithmeticFunction.cardDistinctFactors_apply_prime p.prop
  rw [hcdf, pow_one]
  simp

lemma conjunct1 (z : ℂ) :
    AnalyticOnNhd ℂ (F z) {s : ℂ | 1 < s.re} ∧
      ∀ s : ℂ, 1 < s.re → Summable (F_term z s) ∧
        HasProd (fun p : Nat.Primes => 1 + z * (p : ℂ) ^ (-s)) (F z s) := by
  constructor
  · intro s0 hs0
    have hs0' : 1 < s0.re := hs0
    obtain ⟨σ, h1σ, hσs⟩ := exists_between hs0'
    obtain ⟨u, hu, hle⟩ := summable_norm_F_term_uniform z h1σ
    set U : Set ℂ := {s : ℂ | σ < s.re}
    have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
    have hdiff : DifferentiableOn ℂ (F z) U := by
      refine Complex.differentiableOn_tsum_of_summable_norm hu ?_ hU_open ?_
      · intro n s _
        by_cases hn : n = 0
        · subst hn
          have : (fun w => F_term z w 0) = fun _ => 0 := by funext w; simp [F_term]
          rw [this]
          exact differentiableAt_const _ |>.differentiableWithinAt
        · have : (fun w => F_term z w n) =
              fun w => ((ArithmeticFunction.moebius n).natAbs : ℂ) *
                z ^ (ArithmeticFunction.cardDistinctFactors n) * (n : ℂ) ^ (-w) := by
            funext w; simp [F_term, hn]
          rw [this]
          exact ((differentiableAt_natCast_cpow_neg n hn s).const_mul _).differentiableWithinAt
      · intro n s hs
        exact hle s (le_of_lt hs) n
    exact (hdiff.analyticOnNhd hU_open) s0 hσs
  · intro s hs
    obtain ⟨u, hu, hle⟩ := summable_norm_F_term_uniform z hs
    have hsum_norm : Summable (fun n => ‖F_term z s n‖) :=
      hu.of_nonneg_of_le (fun _ => norm_nonneg _) (hle s le_rfl)
    refine ⟨hsum_norm.of_norm, ?_⟩
    have hep := EulerProduct.eulerProduct_hasProd (F_term_one z s)
      (fun h => F_term_mul_coprime z s h) hsum_norm (by simp [F_term])
    convert hep using 1
    · funext p
      exact (tsum_F_term_prime_pow z s p).symm
    · rfl

-- Helper 4: Mobius inversion identity for c m z

lemma sum_mul_c_eq {n : ℕ} (hn : 1 ≤ n) (z : ℂ) :
    ∑ m ∈ n.divisors, (m : ℂ) * c m z = (-1 : ℂ) ^ (n + 1) * z ^ n := by
  have h1 : ∀ m ∈ n.divisors, (m : ℂ) * c m z =
      ∑ x ∈ m.divisorsAntidiagonal,
        (ArithmeticFunction.moebius x.1 : ℂ) * (-1 : ℂ) ^ (x.2 + 1) * z ^ x.2 := by
    intro m hm
    have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_of_mem_divisors hm).ne'
    unfold c
    rw [mul_inv_cancel_left₀ hm0]
  rw [Finset.sum_congr rfl h1]
  -- Express as ArithmeticFunction convolution: (zeta * (moebius * f)) n = f n
  let f : ArithmeticFunction ℂ :=
    { toFun := fun k => if k = 0 then 0 else (-1 : ℂ) ^ (k + 1) * z ^ k
      map_zero' := if_pos rfl }
  have hconv : ((ArithmeticFunction.zeta : ArithmeticFunction ℂ) *
      ((ArithmeticFunction.moebius : ArithmeticFunction ℂ) * f)) n = f n := by
    rw [← mul_assoc, ArithmeticFunction.coe_zeta_mul_coe_moebius, one_mul]
  have hn0 : n ≠ 0 := by omega
  have hf_n : f n = (-1 : ℂ) ^ (n + 1) * z ^ n := by
    simp [f, hn0]
  rw [← hf_n, ← hconv]
  rw [ArithmeticFunction.mul_apply]
  have hzeta : ∀ x ∈ n.divisorsAntidiagonal,
      (ArithmeticFunction.zeta : ArithmeticFunction ℂ) x.1 = 1 := by
    intro x hx
    have hx1 : x.1 ≠ 0 := by
      have hmul := (Nat.mem_divisorsAntidiagonal.mp hx).1
      intro h0; rw [h0, zero_mul] at hmul; exact hn0 hmul.symm
    simp [ArithmeticFunction.zeta_apply, hx1]
  trans ∑ x ∈ n.divisorsAntidiagonal,
      ((ArithmeticFunction.moebius : ArithmeticFunction ℂ) * f) x.2
  · symm
    rw [Nat.sum_divisorsAntidiagonal' (fun _ b => ((ArithmeticFunction.moebius : ArithmeticFunction ℂ) * f) b)]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [ArithmeticFunction.mul_apply]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hx2 : x.2 ≠ 0 := by
      have hmul := (Nat.mem_divisorsAntidiagonal.mp hx).1
      intro h0; rw [h0, mul_zero] at hmul
      exact (Nat.pos_of_mem_divisors hm).ne' hmul.symm
    simp [f, hx2, mul_assoc]
  · refine Finset.sum_congr rfl fun x hx => ?_
    rw [hzeta x hx, one_mul]

-- Helper 5: Local remainder estimate for H_factor

noncomputable def localLog (N : ℕ) (z X : ℂ) : ℂ :=
  Complex.log (1 + z * X) + ∑ m ∈ Finset.Icc 1 N, c m z * Complex.log (1 - X ^ m)

lemma localLog_finite_cancel (N : ℕ) (z X : ℂ) :
    (∑ n ∈ Finset.Icc 1 N, (-1 : ℂ) ^ (n + 1) * z ^ n * X ^ n / (n : ℂ)) -
      ∑ m ∈ Finset.Icc 1 N, c m z *
        ∑ j ∈ Finset.Icc 1 (N / m), X ^ (m * j) / (j : ℂ) = 0 := by
  rw [sub_eq_zero]
  trans ∑ m ∈ Finset.Icc 1 N, ∑ j ∈ Finset.Icc 1 (N / m), c m z * (X ^ (m * j) / (j : ℂ))
  · -- Rewrite LHS using sum_mul_c_eq
    have hlhs : ∑ n ∈ Finset.Icc 1 N, (-1 : ℂ) ^ (n + 1) * z ^ n * X ^ n / (n : ℂ) =
        ∑ n ∈ Finset.Icc 1 N, ∑ m ∈ n.divisors, (m : ℂ) * c m z * X ^ n / (n : ℂ) := by
      refine Finset.sum_congr rfl fun n hn => ?_
      rw [← sum_mul_c_eq (Finset.mem_Icc.mp hn).1 z]
      rw [Finset.sum_mul, Finset.sum_div]
    rw [hlhs]
    -- Reindex sigma pairs (n, m) with n ∈ Icc 1 N, m ∈ n.divisors  <->  (m, j) with m ∈ Icc 1 N, j ∈ Icc 1 (N/m)
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij (fun p _ => ⟨p.2, p.1 / p.2⟩) ?_ ?_ ?_ ?_
    · intro ⟨n, m⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hp ⊢
      obtain ⟨⟨hn1, hnN⟩, ⟨hmn, hn0⟩⟩ := hp
      have hm_pos : 0 < m := Nat.pos_of_dvd_of_pos hmn (by omega)
      have hm_le_n : m ≤ n := Nat.le_of_dvd (by omega) hmn
      refine ⟨⟨hm_pos, hm_le_n.trans hnN⟩, ?_, Nat.div_le_div_right hnN⟩
      exact Nat.div_pos hm_le_n hm_pos
    · intro ⟨n1, m1⟩ hp1 ⟨n2, m2⟩ hp2 heq
      simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
      obtain ⟨rfl, hdiv⟩ := heq
      simp only [Finset.mem_sigma, Nat.mem_divisors] at hp1 hp2
      have hn1 : m1 * (n1 / m1) = n1 := Nat.mul_div_cancel' hp1.2.1
      have hn2 : m1 * (n2 / m1) = n2 := Nat.mul_div_cancel' hp2.2.1
      congr 1
      rw [← hn1, ← hn2, hdiv]
    · intro ⟨m, j⟩ hq
      simp only [Finset.mem_sigma, Finset.mem_Icc] at hq
      obtain ⟨⟨hm1, hmN⟩, ⟨hj1, hjN⟩⟩ := hq
      refine ⟨⟨m * j, m⟩, ?_, ?_⟩
      · simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors]
        refine ⟨⟨Nat.mul_pos hm1 hj1, ?_⟩, dvd_mul_right m j, (Nat.mul_pos hm1 hj1).ne'⟩
        exact (Nat.mul_le_mul_left m hjN).trans (Nat.mul_div_le N m)
      · simp only [Sigma.mk.inj_iff, heq_eq_eq, true_and]
        exact Nat.mul_div_cancel_left j hm1
    · intro ⟨n, m⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hp
      obtain ⟨⟨hn1, _⟩, ⟨hmn, _⟩⟩ := hp
      have hm_pos : 0 < m := Nat.pos_of_dvd_of_pos hmn (by omega)
      have hmul : m * (n / m) = n := Nat.mul_div_cancel' hmn
      have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
      have hj0 : ((n / m : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr
        (Nat.div_pos (Nat.le_of_dvd (by omega) hmn) hm_pos).ne'
      have hn_cast : (n : ℂ) = (m : ℂ) * ((n / m : ℕ) : ℂ) := by exact_mod_cast hmul.symm
      rw [hmul, hn_cast]
      field_simp
  · refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.mul_sum]

lemma norm_tsum_pow_div_tail_le {w : ℂ} (hw : ‖w‖ ≤ 1 / 2) (K : ℕ) :
    ‖∑' k : ℕ, w ^ (k + K + 1) / ((k + K + 1 : ℕ) : ℂ)‖ ≤ 2 * ‖w‖ ^ (K + 1) := by
  have hlt : ‖w‖ < 1 := lt_of_le_of_lt hw (by norm_num)
  have hgeom : Summable (fun k : ℕ => ‖w‖ ^ (K + 1) * ‖w‖ ^ k) :=
    (summable_geometric_of_lt_one (norm_nonneg w) hlt).mul_left _
  have hle : ∀ k : ℕ, ‖w ^ (k + K + 1) / ((k + K + 1 : ℕ) : ℂ)‖ ≤ ‖w‖ ^ (K + 1) * ‖w‖ ^ k := by
    intro k
    rw [norm_div, norm_pow, Complex.norm_natCast]
    have h1 : (1 : ℝ) ≤ ((k + K + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos (k + K)
    calc ‖w‖ ^ (k + K + 1) / ((k + K + 1 : ℕ) : ℝ) ≤ ‖w‖ ^ (k + K + 1) :=
          div_le_self (pow_nonneg (norm_nonneg w) _) h1
      _ = ‖w‖ ^ (K + 1) * ‖w‖ ^ k := by rw [← pow_add]; congr 1; omega
  have hsum_norm : Summable (fun k : ℕ => ‖w ^ (k + K + 1) / ((k + K + 1 : ℕ) : ℂ)‖) :=
    hgeom.of_nonneg_of_le (fun _ => norm_nonneg _) hle
  have h1 : ‖∑' k : ℕ, w ^ (k + K + 1) / ((k + K + 1 : ℕ) : ℂ)‖ ≤
      ∑' k : ℕ, ‖w‖ ^ (K + 1) * ‖w‖ ^ k :=
    (norm_tsum_le_tsum_norm hsum_norm).trans (Summable.tsum_le_tsum hle hsum_norm hgeom)
  rw [tsum_mul_left, tsum_geometric_of_lt_one (norm_nonneg w) hlt] at h1
  have hinv : (1 - ‖w‖)⁻¹ ≤ 2 := by
    have hpos : (1 / 2 : ℝ) ≤ 1 - ‖w‖ := by linarith
    simpa using inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) hpos
  calc ‖∑' k : ℕ, w ^ (k + K + 1) / ((k + K + 1 : ℕ) : ℂ)‖
      ≤ ‖w‖ ^ (K + 1) * (1 - ‖w‖)⁻¹ := h1
    _ ≤ ‖w‖ ^ (K + 1) * 2 := mul_le_mul_of_nonneg_left hinv (pow_nonneg (norm_nonneg w) _)
    _ = 2 * ‖w‖ ^ (K + 1) := mul_comm _ _

lemma neg_log_one_sub_split {w : ℂ} (hw : ‖w‖ < 1) (K : ℕ) :
    -Complex.log (1 - w) =
      (∑ j ∈ Finset.Icc 1 K, w ^ j / (j : ℂ)) +
        ∑' k : ℕ, w ^ (k + K + 1) / ((k + K + 1 : ℕ) : ℂ) := by
  have hsum := Complex.hasSum_taylorSeries_neg_log' hw
  rw [← hsum.tsum_eq]
  rw [← hsum.summable.sum_add_tsum_nat_add K]
  congr 1
  · symm
    refine Finset.sum_bij (fun j _ => j - 1) ?_ ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_Icc, Finset.mem_range] at hj ⊢
      omega
    · intro j1 hj1 j2 hj2 heq
      simp only [Finset.mem_Icc] at hj1 hj2
      omega
    · intro k hk
      simp only [Finset.mem_range] at hk
      exact ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro j hj
      simp only [Finset.mem_Icc] at hj
      have hj1 : j - 1 + 1 = j := by omega
      have hj2 : ((j - 1 : ℕ) : ℂ) + 1 = (j : ℂ) := by exact_mod_cast hj1
      rw [hj1, hj2]
  · congr 1
    funext k
    push_cast
    ring_nf

lemma log_one_add_split {w : ℂ} (hw : ‖w‖ < 1) (K : ℕ) :
    Complex.log (1 + w) =
      (∑ j ∈ Finset.Icc 1 K, (-1 : ℂ) ^ (j + 1) * w ^ j / (j : ℂ)) -
        ∑' k : ℕ, (-w) ^ (k + K + 1) / ((k + K + 1 : ℕ) : ℂ) := by
  have h := neg_log_one_sub_split (w := -w) (by simpa using hw) K
  rw [sub_neg_eq_add] at h
  have hneg : Complex.log (1 + w) =
      -(∑ j ∈ Finset.Icc 1 K, (-w) ^ j / (j : ℂ)) -
        ∑' k : ℕ, (-w) ^ (k + K + 1) / ((k + K + 1 : ℕ) : ℂ) := by
    linear_combination -h
  rw [hneg]
  congr 1
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [neg_eq_neg_one_mul w, mul_pow, pow_succ]
  ring

lemma norm_localLog_le (N : ℕ) (z : ℂ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X : ℂ, ‖X‖ ≤ min (1 / 2) (1 / (2 * (1 + ‖z‖))) →
      ‖localLog N z X‖ ≤ C * ‖X‖ ^ (N + 1) := by
  set C : ℝ := 2 * ‖z‖ ^ (N + 1) + ∑ m ∈ Finset.Icc 1 N, ‖c m z‖ * 2
  refine ⟨C, ?_, fun X hX => ?_⟩
  · apply add_nonneg
    · exact mul_nonneg (by norm_num) (pow_nonneg (norm_nonneg z) _)
    · exact Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (by norm_num)
  have hXhalf : ‖X‖ ≤ 1 / 2 := hX.trans (min_le_left _ _)
  have hX1 : ‖X‖ < 1 := lt_of_le_of_lt hXhalf (by norm_num)
  have hzX_le : ‖z * X‖ ≤ 1 / 2 := by
    rw [norm_mul]
    have h1 : ‖X‖ ≤ 1 / (2 * (1 + ‖z‖)) := hX.trans (min_le_right _ _)
    have hpos : (0 : ℝ) < 1 + ‖z‖ := by linarith [norm_nonneg z]
    calc ‖z‖ * ‖X‖ ≤ ‖z‖ * (1 / (2 * (1 + ‖z‖))) :=
          mul_le_mul_of_nonneg_left h1 (norm_nonneg z)
      _ ≤ (1 + ‖z‖) * (1 / (2 * (1 + ‖z‖))) := by
          apply mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = 1 / 2 := by field_simp
  have hzX1 : ‖z * X‖ < 1 := lt_of_le_of_lt hzX_le (by norm_num)
  have hlog1 := log_one_add_split hzX1 N
  have hlogm : ∀ m ∈ Finset.Icc 1 N,
      c m z * Complex.log (1 - X ^ m) =
        -(c m z * ∑ j ∈ Finset.Icc 1 (N / m), X ^ (m * j) / (j : ℂ)) -
          c m z * ∑' k : ℕ, (X ^ m) ^ (k + N / m + 1) / ((k + N / m + 1 : ℕ) : ℂ) := by
    intro m hm
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hXm_lt : ‖X ^ m‖ < 1 := by
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg X) hX1 (by omega)
    have h := neg_log_one_sub_split hXm_lt (N / m)
    have hpow : ∀ j, (X ^ m) ^ j = X ^ (m * j) := fun j => (pow_mul X m j).symm
    simp_rw [hpow] at h
    have hneg : Complex.log (1 - X ^ m) =
        -(∑ j ∈ Finset.Icc 1 (N / m), X ^ (m * j) / (j : ℂ)) -
          ∑' k : ℕ, (X ^ m) ^ (k + N / m + 1) / ((k + N / m + 1 : ℕ) : ℂ) := by
      simp_rw [hpow]
      linear_combination -h
    rw [hneg]
    ring
  have hrew : localLog N z X =
      -(∑' k : ℕ, (-(z * X)) ^ (k + N + 1) / ((k + N + 1 : ℕ) : ℂ)) -
        ∑ m ∈ Finset.Icc 1 N,
          c m z * ∑' k : ℕ, (X ^ m) ^ (k + N / m + 1) / ((k + N / m + 1 : ℕ) : ℂ) := by
    unfold localLog
    rw [hlog1, Finset.sum_congr rfl hlogm]
    rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib]
    have hcancel := localLog_finite_cancel N z X
    have hpowz : (∑ n ∈ Finset.Icc 1 N, (-1 : ℂ) ^ (n + 1) * (z * X) ^ n / (n : ℂ)) =
        ∑ n ∈ Finset.Icc 1 N, (-1 : ℂ) ^ (n + 1) * z ^ n * X ^ n / (n : ℂ) := by
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [mul_pow]; ring
    rw [hpowz]
    linear_combination hcancel
  rw [hrew]
  calc ‖-(∑' k : ℕ, (-(z * X)) ^ (k + N + 1) / ((k + N + 1 : ℕ) : ℂ)) -
          ∑ m ∈ Finset.Icc 1 N,
            c m z * ∑' k : ℕ, (X ^ m) ^ (k + N / m + 1) / ((k + N / m + 1 : ℕ) : ℂ)‖
      ≤ ‖-(∑' k : ℕ, (-(z * X)) ^ (k + N + 1) / ((k + N + 1 : ℕ) : ℂ))‖ +
          ‖∑ m ∈ Finset.Icc 1 N,
            c m z * ∑' k : ℕ, (X ^ m) ^ (k + N / m + 1) / ((k + N / m + 1 : ℕ) : ℂ)‖ :=
        norm_sub_le _ _
    _ ≤ 2 * ‖z‖ ^ (N + 1) * ‖X‖ ^ (N + 1) +
          ∑ m ∈ Finset.Icc 1 N, ‖c m z‖ * (2 * ‖X‖ ^ (N + 1)) := by
        apply add_le_add
        · rw [norm_neg]
          have h := norm_tsum_pow_div_tail_le (w := -(z * X)) (by simpa using hzX_le) N
          rw [norm_neg, norm_mul, mul_pow] at h
          linarith
        · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m hm => ?_)
          rw [norm_mul]
          apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
          have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
          have hXm_le : ‖X ^ m‖ ≤ 1 / 2 := by
            rw [norm_pow]
            calc ‖X‖ ^ m ≤ ‖X‖ ^ 1 := pow_le_pow_of_le_one (norm_nonneg X) (le_of_lt hX1) hm1
              _ = ‖X‖ := pow_one _
              _ ≤ 1 / 2 := hXhalf
          have h := norm_tsum_pow_div_tail_le hXm_le (N / m)
          rw [norm_pow, ← pow_mul] at h
          have hexp : N + 1 ≤ m * (N / m + 1) := by
            have := Nat.lt_div_mul_add (a := N) (b := m) (by omega)
            linarith [mul_comm m (N / m + 1)]
          exact h.trans (mul_le_mul_of_nonneg_left
            (pow_le_pow_of_le_one (norm_nonneg X) (le_of_lt hX1) hexp) (by norm_num))
    _ = C * ‖X‖ ^ (N + 1) := by
        simp only [C]
        rw [add_mul, Finset.sum_mul]
        congr 1
        refine Finset.sum_congr rfl fun m _ => ?_
        ring

lemma H_factor_eq_exp_localLog (N : ℕ) (z s : ℂ) (p : Nat.Primes)
    (hs : 0 < s.re) (hzX : ‖z * (p : ℂ) ^ (-s)‖ < 1) :
    H_factor N z s p = Complex.exp (localLog N z ((p : ℂ) ^ (-s))) := by
  unfold H_factor localLog
  rw [Complex.exp_add, Complex.exp_sum]
  have h1 : 1 + z * (p : ℂ) ^ (-s) ≠ 0 := by
    intro h0
    have heq : z * (p : ℂ) ^ (-s) = -1 := eq_neg_of_add_eq_zero_right h0
    rw [heq, norm_neg, norm_one] at hzX
    exact lt_irrefl 1 hzX
  rw [Complex.exp_log h1]
  congr 1
  refine Finset.prod_congr rfl fun m hm => ?_
  rw [logTerm_eq p (Finset.mem_Icc.mp hm).1 hs]
  congr 1
  have hpow : ((p : ℂ) ^ (-s)) ^ m = (p : ℂ) ^ (-((m : ℂ) * s)) := by
    rw [← natCast_cpow_mul_nat p p.prop.ne_zero (-s) m]
    congr 1
    ring
  rw [hpow]
  ring

lemma H_factor_differentiableAt (N : ℕ) (z : ℂ) (p : Nat.Primes) {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ (fun w => H_factor N z w p) s := by
  have heq : (fun w => H_factor N z w p) =ᶠ[𝓝 s]
      fun w => (1 + z * (p : ℂ) ^ (-w)) *
        ∏ m ∈ Finset.Icc 1 N, Complex.exp (c m z * Complex.log (1 - (p : ℂ) ^ (-((m : ℂ) * w)))) := by
    have hopen : IsOpen {w : ℂ | 0 < w.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hopen.mem_nhds hs] with w hw
    unfold H_factor
    congr 1
    refine Finset.prod_congr rfl fun m hm => ?_
    rw [logTerm_eq p (Finset.mem_Icc.mp hm).1 hw]
    congr 1
    ring
  rw [heq.differentiableAt_iff]
  apply DifferentiableAt.mul
  · exact (differentiableAt_const (1 : ℂ)).fun_add ((differentiableAt_natCast_cpow_neg p p.prop.ne_zero s).const_mul z)
  · refine DifferentiableAt.fun_finset_prod fun m hm => ?_
    have hms : 0 < ((m : ℂ) * s).re := by
      rw [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero]
      exact mul_pos (Nat.cast_pos.mpr (Finset.mem_Icc.mp hm).1) hs
    have hlt : ‖(p : ℂ) ^ (-((m : ℂ) * s))‖ < 1 := prime_cpow_neg_norm_lt_one p hms
    have h1 : DifferentiableAt ℂ (fun w : ℂ => (p : ℂ) ^ (-((m : ℂ) * w))) s := by
      have : (fun w : ℂ => (p : ℂ) ^ (-((m : ℂ) * w))) =
          (fun w : ℂ => (p : ℂ) ^ (-w)) ∘ (fun w : ℂ => (m : ℂ) * w) := rfl
      rw [this]
      exact (differentiableAt_natCast_cpow_neg p p.prop.ne_zero ((m : ℂ) * s)).comp s
        (differentiableAt_id.const_mul (m : ℂ))
    have h2 : DifferentiableAt ℂ (fun w => 1 - (p : ℂ) ^ (-((m : ℂ) * w))) s :=
      (differentiableAt_const (1 : ℂ)).fun_sub h1
    have h3 : DifferentiableAt ℂ (fun w => Complex.log (1 - (p : ℂ) ^ (-((m : ℂ) * w)))) s :=
      h2.clog (one_sub_mem_slitPlane hlt)
    exact (h3.const_mul _).cexp

-- Tail decomposition of H N z on {s | σ < s.re} for any σ > 1 / (N + 1)

lemma H_tail_decomp {N : ℕ} (hN : 1 ≤ N) (z : ℂ) {σ : ℝ}
    (hσ : (1 : ℝ) / ((N : ℝ) + 1) < σ) :
    ∃ (S : Finset Nat.Primes),
      (∀ s : ℂ, σ < s.re →
        HasProd (H_factor N z s)
          ((∏ p ∈ S, H_factor N z s p) *
            Complex.exp (∑' p : {p : Nat.Primes // p ∉ S}, localLog N z ((p : ℂ) ^ (-s))))) ∧
      DifferentiableOn ℂ (fun s =>
        ∑' p : {p : Nat.Primes // p ∉ S}, localLog N z ((p : ℂ) ^ (-s)))
        {s : ℂ | σ < s.re} := by
  have hσ_pos : 0 < σ := lt_trans (by positivity) hσ
  set r0 : ℝ := min (1 / 2) (1 / (2 * (1 + ‖z‖)))
  have hr0_pos : 0 < r0 := by
    apply lt_min (by norm_num)
    positivity
  obtain ⟨P, hP⟩ := exists_nat_gt (r0 ^ (-σ⁻¹))
  let S : Finset Nat.Primes :=
    (Finset.range (P + 1)).attach.filterMap
      (fun x => if h : Nat.Prime x.1 then some ⟨x.1, h⟩ else none)
      (by
        intro a b c ha hb
        split_ifs at ha hb with ha' hb'
        · exact Subtype.ext (congrArg (fun x : Nat.Primes => (x : ℕ)) ((Option.some.inj ha).trans (Option.some.inj hb).symm))
        · cases hb
        · cases ha
        · cases ha)
  have hnotS : ∀ p : Nat.Primes, p ∉ S → P < (p : ℕ) := by
    intro p hp
    by_contra hle
    push_neg at hle
    apply hp
    simp only [S, Finset.mem_filterMap, Finset.mem_attach, true_and]
    refine ⟨⟨p.1, Finset.mem_range.mpr (Nat.lt_succ_of_le hle)⟩, ?_⟩
    rw [dif_pos p.2]
    rfl
  have hX_le : ∀ (p : Nat.Primes), p ∉ S → ∀ s : ℂ, σ < s.re →
      ‖(p : ℂ) ^ (-s)‖ ≤ r0 := by
    intro p hp s hs
    have hpP : P < (p : ℕ) := hnotS p hp
    have hp_gt : r0 ^ (-σ⁻¹) < (p : ℝ) := lt_trans hP (by exact_mod_cast hpP)
    have h1 : (p : ℝ) ^ (-σ) ≤ r0 := by
      have hpow := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hr0_pos _)
        (le_of_lt hp_gt) (neg_nonpos.mpr (le_of_lt hσ_pos))
      rwa [← Real.rpow_mul (le_of_lt hr0_pos), neg_mul_neg, inv_mul_cancel₀ hσ_pos.ne',
        Real.rpow_one] at hpow
    rw [norm_natCast_cpow_neg p p.prop.ne_zero s]
    have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast p.prop.one_lt.le
    exact (Real.rpow_le_rpow_of_exponent_le hp1 (neg_le_neg (le_of_lt hs))).trans h1
  obtain ⟨C, hC0, hC⟩ := norm_localLog_le N z
  have hNσ : 1 < ((N : ℝ) + 1) * σ := by
    have hpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    rwa [div_lt_iff₀ hpos, mul_comm] at hσ
  have hsum_u : Summable (fun p : {p : Nat.Primes // p ∉ S} =>
      C * ((p : Nat.Primes) : ℝ) ^ (-(((N : ℝ) + 1) * σ))) := by
    have h1 := (summable_primes_rpow_neg hNσ).mul_left C
    exact h1.comp_injective Subtype.coe_injective
  have hbound : ∀ (p : {p : Nat.Primes // p ∉ S}) (s : ℂ), σ < s.re →
      ‖localLog N z ((p.1 : ℂ) ^ (-s))‖ ≤ C * ((p.1 : ℕ) : ℝ) ^ (-(((N : ℝ) + 1) * σ)) := by
    intro p s hs
    have hX := hX_le p.1 p.2 s hs
    have h1 := hC ((p.1 : ℂ) ^ (-s)) hX
    have hp1 : (1 : ℝ) ≤ (p.1 : ℝ) := by exact_mod_cast p.1.prop.one_lt.le
    have h2 : ‖(p.1 : ℂ) ^ (-s)‖ ^ (N + 1) ≤ ((p.1 : ℕ) : ℝ) ^ (-(((N : ℝ) + 1) * σ)) := by
      rw [norm_natCast_cpow_neg p.1 p.1.prop.ne_zero s]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
      apply Real.rpow_le_rpow_of_exponent_le hp1
      push_cast
      nlinarith
    exact h1.trans (mul_le_mul_of_nonneg_left h2 hC0)
  refine ⟨S, ?_, ?_⟩
  · intro s hs
    have hsum_tail : Summable (fun p : {p : Nat.Primes // p ∉ S} =>
        localLog N z ((p.1 : ℂ) ^ (-s))) :=
      (hsum_u.of_nonneg_of_le (fun _ => norm_nonneg _) (fun p => hbound p s hs)).of_norm
    have hprod_tail : HasProd (fun p : {p : Nat.Primes // p ∉ S} =>
        H_factor N z s p.1)
        (Complex.exp (∑' p : {p : Nat.Primes // p ∉ S}, localLog N z ((p.1 : ℂ) ^ (-s)))) := by
      have hcexp := hsum_tail.hasSum.cexp
      convert hcexp using 1
      funext p
      have hX := hX_le p.1 p.2 s hs
      have hzX : ‖z * (p.1 : ℂ) ^ (-s)‖ < 1 := by
        rw [norm_mul]
        have h1 : ‖(p.1 : ℂ) ^ (-s)‖ ≤ 1 / (2 * (1 + ‖z‖)) := hX.trans (min_le_right _ _)
        have hpos : (0 : ℝ) < 1 + ‖z‖ := by linarith [norm_nonneg z]
        calc ‖z‖ * ‖(p.1 : ℂ) ^ (-s)‖ ≤ ‖z‖ * (1 / (2 * (1 + ‖z‖))) :=
              mul_le_mul_of_nonneg_left h1 (norm_nonneg z)
          _ ≤ (1 + ‖z‖) * (1 / (2 * (1 + ‖z‖))) := by
              apply mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          _ = 1 / 2 := by field_simp
          _ < 1 := by norm_num
      exact H_factor_eq_exp_localLog N z s p.1 (lt_trans hσ_pos hs) hzX
    exact (S.hasProd (H_factor N z s)).mul_compl hprod_tail
  · have hU_open : IsOpen {s : ℂ | σ < s.re} := isOpen_lt continuous_const Complex.continuous_re
    refine Complex.differentiableOn_tsum_of_summable_norm hsum_u ?_ hU_open ?_
    · intro p s hs
      have hX := hX_le p.1 p.2 s hs
      have hXhalf : ‖(p.1 : ℂ) ^ (-s)‖ ≤ 1 / 2 := hX.trans (min_le_left _ _)
      have hX1 : ‖(p.1 : ℂ) ^ (-s)‖ < 1 := lt_of_le_of_lt hXhalf (by norm_num)
      have hzX : ‖z * (p.1 : ℂ) ^ (-s)‖ < 1 := by
        rw [norm_mul]
        have h1 : ‖(p.1 : ℂ) ^ (-s)‖ ≤ 1 / (2 * (1 + ‖z‖)) := hX.trans (min_le_right _ _)
        have hpos : (0 : ℝ) < 1 + ‖z‖ := by linarith [norm_nonneg z]
        calc ‖z‖ * ‖(p.1 : ℂ) ^ (-s)‖ ≤ ‖z‖ * (1 / (2 * (1 + ‖z‖))) :=
              mul_le_mul_of_nonneg_left h1 (norm_nonneg z)
          _ ≤ (1 + ‖z‖) * (1 / (2 * (1 + ‖z‖))) := by
              apply mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          _ = 1 / 2 := by field_simp
          _ < 1 := by norm_num
      have hd_pow : DifferentiableAt ℂ (fun w => (p.1 : ℂ) ^ (-w)) s :=
        differentiableAt_natCast_cpow_neg p.1 p.1.prop.ne_zero s
      have hd1 : DifferentiableAt ℂ (fun w => Complex.log (1 + z * (p.1 : ℂ) ^ (-w))) s :=
        ((differentiableAt_const (1 : ℂ)).fun_add (hd_pow.const_mul z)).clog (one_add_mem_slitPlane hzX)
      have hd2 : DifferentiableAt ℂ (fun w => ∑ m ∈ Finset.Icc 1 N,
          c m z * Complex.log (1 - ((p.1 : ℂ) ^ (-w)) ^ m)) s := by
        refine DifferentiableAt.fun_sum fun m hm => ?_
        have hXm : ‖((p.1 : ℂ) ^ (-s)) ^ m‖ < 1 := by
          rw [norm_pow]
          exact pow_lt_one₀ (norm_nonneg _) hX1 (by have := (Finset.mem_Icc.mp hm).1; omega)
        exact (((differentiableAt_const (1 : ℂ)).fun_sub (hd_pow.pow m)).clog (one_sub_mem_slitPlane hXm)).const_mul _
      exact (hd1.fun_add hd2).differentiableWithinAt
    · intro p s hs
      exact hbound p s hs

lemma conjunct2 {N : ℕ} (hN : 1 ≤ N) (z : ℂ) :
    AnalyticOnNhd ℂ (H N z) {s : ℂ | (1 : ℝ) / ((N : ℝ) + 1) < s.re} ∧
    (∀ s : ℂ, (1 : ℝ) / ((N : ℝ) + 1) < s.re → HasProd (H_factor N z s) (H N z s)) ∧
    (∀ s : ℂ, 1 < s.re →
      F z s = H N z s * ∏ m ∈ Finset.Icc 1 N, Complex.exp (c m z * zetaLog ((m : ℂ) * s))) := by
  have hprod : ∀ s : ℂ, (1 : ℝ) / ((N : ℝ) + 1) < s.re → HasProd (H_factor N z s) (H N z s) := by
    intro s hs
    obtain ⟨σ, h1σ, hσs⟩ := exists_between hs
    obtain ⟨S, hS, _⟩ := H_tail_decomp hN z h1σ
    have hp := hS s hσs
    unfold H
    rwa [hp.tprod_eq]
  refine ⟨?_, hprod, ?_⟩
  · intro s0 hs0
    have hs0' : (1 : ℝ) / ((N : ℝ) + 1) < s0.re := hs0
    obtain ⟨σ, h1σ, hσs⟩ := exists_between hs0'
    obtain ⟨S, hS, hdiff_tail⟩ := H_tail_decomp hN z h1σ
    set U : Set ℂ := {s : ℂ | σ < s.re}
    have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
    have hσ_pos : 0 < σ := lt_trans (by positivity) h1σ
    have hdiff_H : DifferentiableOn ℂ (fun s =>
        (∏ p ∈ S, H_factor N z s p) *
          Complex.exp (∑' p : {p : Nat.Primes // p ∉ S}, localLog N z ((p : ℂ) ^ (-s)))) U := by
      apply DifferentiableOn.mul
      · intro s hs
        exact (DifferentiableAt.fun_finset_prod fun p _ =>
          H_factor_differentiableAt N z p (lt_trans hσ_pos hs)).differentiableWithinAt
      · exact hdiff_tail.cexp
    have hana := (hdiff_H.analyticOnNhd hU_open) s0 hσs
    refine hana.congr ?_
    filter_upwards [hU_open.mem_nhds hσs] with s hs
    exact (hS s hs).tprod_eq.symm
  · intro s hs
    have hhs_pos : 0 < s.re := zero_lt_one.trans hs
    have hF_prod : HasProd (fun p : Nat.Primes => 1 + z * (p : ℂ) ^ (-s)) (F z s) :=
      ((conjunct1 z).2 s hs).2
    have hterm_prod : ∀ m ∈ Finset.Icc 1 N,
        HasProd (fun p : Nat.Primes => Complex.exp (-c m z * logTerm p m s))
          (Complex.exp (-c m z * zetaLog ((m : ℂ) * s))) := by
      intro m hm
      have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
      have hms : 1 < ((m : ℂ) * s).re := by
        rw [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero]
        calc (1 : ℝ) = 1 * 1 := by ring
          _ < (m : ℝ) * s.re := by
              have hm1' : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
              nlinarith
      have hsum_log_norm : Summable (fun p : Nat.Primes => ‖logTerm p m s‖) := by
        have hsum_p := (summable_primes_rpow_neg hms).mul_left 2
        refine hsum_p.of_nonneg_of_le (fun _ => norm_nonneg _) fun p => ?_
        rw [logTerm_eq p hm1 hhs_pos, norm_neg]
        have hle1 : ‖(p : ℂ) ^ (-((m : ℂ) * s))‖ = (p : ℝ) ^ (-((m : ℂ) * s).re) :=
          norm_natCast_cpow_neg p p.prop.ne_zero _
        have hle2 : ‖(p : ℂ) ^ (-((m : ℂ) * s))‖ ≤ 1 / 2 := by
          rw [hle1]
          have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast p.prop.two_le
          have hp1 : (1 : ℝ) ≤ (p : ℝ) := by linarith
          calc (p : ℝ) ^ (-((m : ℂ) * s).re) ≤ (p : ℝ) ^ (-(1 : ℝ)) :=
                Real.rpow_le_rpow_of_exponent_le hp1 (by linarith)
            _ = ((p : ℝ))⁻¹ := Real.rpow_neg_one _
            _ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hp2
            _ = 1 / 2 := (one_div (2 : ℝ)).symm
        exact (norm_log_one_sub_le hle2).trans (by rw [hle1])
      have hsum_log : Summable (fun p : Nat.Primes => logTerm p m s) := hsum_log_norm.of_norm
      have hhas := (hsum_log.hasSum.mul_left (-c m z)).cexp
      rw [← zetaLog_mul_eq_tsum_logTerm hm1 hhs_pos] at hhas
      exact hhas
    have hprod_fin : HasProd (fun p : Nat.Primes =>
        ∏ m ∈ Finset.Icc 1 N, Complex.exp (-c m z * logTerm p m s))
        (∏ m ∈ Finset.Icc 1 N, Complex.exp (-c m z * zetaLog ((m : ℂ) * s))) :=
      hasProd_prod fun m hm => hterm_prod m hm
    have hH_prod : HasProd (H_factor N z s)
        (F z s * ∏ m ∈ Finset.Icc 1 N, Complex.exp (-c m z * zetaLog ((m : ℂ) * s))) :=
      hF_prod.mul hprod_fin
    have hHeq : H N z s =
        F z s * ∏ m ∈ Finset.Icc 1 N, Complex.exp (-c m z * zetaLog ((m : ℂ) * s)) :=
      hH_prod.tprod_eq
    rw [hHeq, mul_assoc, ← Finset.prod_mul_distrib]
    have hone : (∏ m ∈ Finset.Icc 1 N,
        Complex.exp (-c m z * zetaLog ((m : ℂ) * s)) *
          Complex.exp (c m z * zetaLog ((m : ℂ) * s))) = 1 := by
      refine Finset.prod_eq_one fun m _ => ?_
      rw [← Complex.exp_add]
      simp
    rw [hone, mul_one]

-- Helper 6: Conjunct 4 (Gauss congruence for integrality of c m k)

lemma pow_prime_dvd_sub_pow {p : ℕ} (hp : p.Prime) {k : ℕ} (hk : 1 ≤ k) {x y : ℤ}
    (h : ((p : ℤ) ^ k) ∣ (x - y)) : ((p : ℤ) ^ (k + 1)) ∣ (x ^ p - y ^ p) := by
  obtain ⟨t, ht⟩ := h
  have hx : x = (p : ℤ) ^ k * t + y := by linarith
  rw [hx, add_pow]
  rw [Finset.sum_range_succ', pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one,
    mul_one, add_sub_cancel_right]
  refine Finset.dvd_sum fun j _ => ?_
  by_cases hj : j = 0
  · subst hj
    simp only [zero_add, Nat.choose_one_right, pow_one, mul_pow]
    have : (p : ℤ) ^ (k + 1) = (p : ℤ) ^ k * (p : ℤ) := pow_succ (p : ℤ) k
    rw [this]
    refine ⟨t * y ^ (p - 1), ?_⟩
    ring
  · have hj2 : 2 ≤ j + 1 := by omega
    have hpow : k + 1 ≤ k * (j + 1) := by nlinarith
    rw [mul_pow, ← pow_mul]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow (p : ℤ) hpow) _) _) _

lemma prime_pow_dvd_pow_sub_pow {p : ℕ} (hp : p.Prime) (e : ℕ) (he : 1 ≤ e) (b : ℤ) :
    ((p : ℤ) ^ e) ∣ (b ^ (p ^ e) - b ^ (p ^ (e - 1))) := by
  induction e with
  | zero => omega
  | succ e ih =>
    cases e with
    | zero =>
      simp only [zero_add, pow_one, pow_zero, Nat.sub_self]
      have hmod : (b ^ p : ZMod p) = (b : ZMod p) := by
        haveI : Fact p.Prime := ⟨hp⟩
        exact ZMod.pow_card (b : ZMod p)
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [hmod, sub_self]
    | succ e =>
      have hprev := ih (Nat.succ_pos e)
      have hstep := pow_prime_dvd_sub_pow hp (Nat.succ_pos e) hprev
      simpa only [← pow_mul, ← pow_succ, Nat.succ_sub_one] using hstep

lemma dvd_sum_moebius_pow (a : ℤ) {m : ℕ} (hm : 1 ≤ m) :
    (m : ℤ) ∣ ∑ d ∈ m.divisors, (ArithmeticFunction.moebius d : ℤ) * a ^ (m / d) := by
  set S : ℤ := ∑ d ∈ m.divisors, (ArithmeticFunction.moebius d : ℤ) * a ^ (m / d)
  have hpp : ∀ p ∈ m.primeFactors, ((p : ℤ) ^ (m.factorization p)) ∣ S := by
    intro p hp
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    set e : ℕ := m.factorization p
    have he : 1 ≤ e := Nat.Prime.factorization_pos_of_dvd hp_prime (by omega)
      (Nat.dvd_of_mem_primeFactors hp)
    have hpe_dvd : p ^ e ∣ m := Nat.ordProj_dvd m p
    set r : ℕ := m / p ^ e
    have hm_eq : m = p ^ e * r := (Nat.mul_div_cancel' hpe_dvd).symm
    have hcop : (p ^ e).Coprime r := by
      apply Nat.Coprime.pow_left
      rw [hp_prime.coprime_iff_not_dvd]
      intro hpr
      have h1 : p ^ (e + 1) ∣ m := by
        rw [hm_eq, pow_succ]
        exact mul_dvd_mul_left (p ^ e) hpr
      have h2 := Nat.Prime.pow_dvd_iff_le_factorization hp_prime (by omega : m ≠ 0) |>.mp h1
      omega
    have hdiv_prod : S = ∑ x ∈ (p ^ e).divisors ×ˢ r.divisors,
        (ArithmeticFunction.moebius (x.1 * x.2) : ℤ) * a ^ (m / (x.1 * x.2)) := by
      unfold S
      rw [hm_eq, hcop.divisors_mul, Finset.sum_map]
      simpa using Finset.sum_attach ((p ^ e).divisors ×ˢ r.divisors)
        (fun x => (ArithmeticFunction.moebius (x.1 * x.2) : ℤ) * a ^ (p ^ e * r / (x.1 * x.2)))
    rw [hdiv_prod, Finset.sum_product_right]
    refine Finset.dvd_sum fun d2 hd2 => ?_
    have hd2_dvd : d2 ∣ r := Nat.dvd_of_mem_divisors hd2
    have hcop_d2 : ∀ d1 ∈ (p ^ e).divisors, d1.Coprime d2 := fun d1 hd1 =>
      hcop.coprime_dvd_left (Nat.dvd_of_mem_divisors hd1) |>.coprime_dvd_right hd2_dvd
    have hmu_split : ∑ d1 ∈ (p ^ e).divisors,
        (ArithmeticFunction.moebius (d1 * d2) : ℤ) * a ^ (m / (d1 * d2)) =
        (ArithmeticFunction.moebius d2 : ℤ) *
          ∑ d1 ∈ (p ^ e).divisors,
            (ArithmeticFunction.moebius d1 : ℤ) * a ^ (m / (d1 * d2)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d1 hd1 => ?_
      rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime (hcop_d2 d1 hd1)]
      ring
    rw [hmu_split]
    apply dvd_mul_of_dvd_right
    rw [Nat.divisors_prime_pow hp_prime, Finset.sum_map]
    simp only [Function.Embedding.coeFn_mk]
    have hzero : ∀ j ∈ Finset.range (e + 1), j ∉ ({0, 1} : Finset ℕ) →
        (ArithmeticFunction.moebius (p ^ j) : ℤ) * a ^ (m / (p ^ j * d2)) = 0 := by
      intro j _ hj
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      rw [ArithmeticFunction.moebius_apply_prime_pow hp_prime hj.1, if_neg hj.2, zero_mul]
    rw [← Finset.sum_subset (s₁ := {0, 1}) (by
      intro j hj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      simp only [Finset.mem_range]
      omega) hzero]
    rw [Finset.sum_pair (by decide)]
    rw [pow_zero, pow_one, ArithmeticFunction.moebius_apply_one,
      ArithmeticFunction.moebius_apply_prime hp_prime]
    have hdiv0 : m / (1 * d2) = (r / d2) * p ^ e := by
      rw [one_mul, hm_eq, Nat.mul_div_assoc _ hd2_dvd, mul_comm]
    have hdiv1 : m / (p * d2) = (r / d2) * p ^ (e - 1) := by
      have hpe : p ^ e = p * p ^ (e - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel he, pow_succ']
      have hm_rew : m = p * (p ^ (e - 1) * r) := by rw [hm_eq, hpe, mul_assoc]
      rw [hm_rew, Nat.mul_div_mul_left _ _ hp_prime.pos, Nat.mul_div_assoc _ hd2_dvd, mul_comm]
    rw [hdiv0, hdiv1, pow_mul, pow_mul, one_mul, neg_one_mul, ← sub_eq_add_neg]
    exact prime_pow_dvd_pow_sub_pow hp_prime e he (a ^ (r / d2))
  have hprod_eq : (m : ℤ) = ∏ p ∈ m.primeFactors, (p : ℤ) ^ (m.factorization p) := by
    have := Nat.factorization_prod_pow_eq_self (by omega : m ≠ 0)
    have h2 : (∏ p ∈ m.primeFactors, p ^ m.factorization p : ℕ) = m := by
      simpa [Finsupp.prod, Nat.support_factorization] using this
    exact_mod_cast h2.symm
  rw [hprod_eq]
  refine Finset.prod_dvd_of_coprime ?_ hpp
  intro p hp q hq hpq
  have hp' := Nat.prime_of_mem_primeFactors hp
  have hq' := Nat.prime_of_mem_primeFactors hq
  have hnat : (p ^ m.factorization p).Coprime (q ^ m.factorization q) :=
    ((Nat.coprime_primes hp' hq').mpr hpq).pow _ _
  have := hnat.isCoprime
  simpa [Nat.cast_pow] using this

lemma c_int_isInt (k : ℤ) {m : ℕ} (hm : 1 ≤ m) :
    ∃ d : ℤ, c m (k : ℂ) = (d : ℂ) := by
  have hdvd := dvd_sum_moebius_pow (-k) hm
  obtain ⟨q, hq⟩ := hdvd
  refine ⟨-q, ?_⟩
  unfold c
  have hsum : ∑ x ∈ m.divisorsAntidiagonal,
      (ArithmeticFunction.moebius x.1 : ℂ) * (-1 : ℂ) ^ (x.2 + 1) * (k : ℂ) ^ x.2 =
      -((∑ d ∈ m.divisors, (ArithmeticFunction.moebius d : ℤ) * (-k) ^ (m / d) : ℤ) : ℂ) := by
    push_cast
    rw [← Finset.sum_neg_distrib]
    rw [Nat.sum_divisorsAntidiagonal (fun d1 d2 =>
      (ArithmeticFunction.moebius d1 : ℂ) * (-1 : ℂ) ^ (d2 + 1) * (k : ℂ) ^ d2)]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [neg_eq_neg_one_mul (k : ℂ), mul_pow, pow_succ]
    ring
  rw [hsum, hq]
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  push_cast
  field_simp

lemma analyticAt_riemannZeta {w : ℂ} (hw : w ≠ 1) : AnalyticAt ℂ riemannZeta w := by
  have hopen : IsOpen ({1}ᶜ : Set ℂ) := isOpen_compl_singleton
  have hdiff : DifferentiableOn ℂ riemannZeta {1}ᶜ :=
    fun s hs => (differentiableAt_riemannZeta hs).differentiableWithinAt
  exact (hdiff.analyticOnNhd hopen) w hw

lemma conjunct4 (k : ℤ) :
    (∀ m : ℕ, 1 ≤ m → ∃ d : ℤ, c m (k : ℂ) = (d : ℂ)) ∧
    (∀ (N : ℕ), 1 ≤ N → ∀ d : ℕ → ℤ,
      (∀ m ∈ Finset.Icc 1 N, c m (k : ℂ) = (d m : ℂ)) →
      AnalyticOnNhd ℂ
        (fun s => H N (k : ℂ) s * ∏ m ∈ Finset.Icc 1 N, riemannZeta ((m : ℂ) * s) ^ (d m))
        {s : ℂ | (1 : ℝ) / ((N : ℝ) + 1) < s.re ∧
          ∀ m ∈ Finset.Icc 1 N, c m (k : ℂ) ≠ 0 →
            (m : ℂ) * s ≠ 1 ∧ riemannZeta ((m : ℂ) * s) ≠ 0} ∧
      ∀ s : ℂ, 1 < s.re →
        F (k : ℂ) s =
          H N (k : ℂ) s * ∏ m ∈ Finset.Icc 1 N, riemannZeta ((m : ℂ) * s) ^ (d m)) := by
  refine ⟨fun m hm => c_int_isInt k hm, fun N hN d hd => ⟨?_, ?_⟩⟩
  · intro s hs
    apply AnalyticAt.mul
    · exact (conjunct2 hN (k : ℂ)).1 s hs.1
    · refine Finset.analyticAt_fun_prod _ fun m hm => ?_
      by_cases hcm : c m (k : ℂ) = 0
      · have hdm : d m = 0 := by
          have := hd m hm
          rw [hcm] at this
          exact_mod_cast this.symm
        rw [hdm]
        simp only [zpow_zero]
        exact analyticAt_const
      · obtain ⟨hne1, hnez⟩ := hs.2 m hm hcm
        have hcomp : AnalyticAt ℂ (fun w => riemannZeta ((m : ℂ) * w)) s :=
          (analyticAt_riemannZeta hne1).comp (analyticAt_const.mul analyticAt_id)
        exact hcomp.zpow hnez
  · intro s hs
    rw [(conjunct2 hN (k : ℂ)).2.2 s hs]
    congr 1
    refine Finset.prod_congr rfl fun m hm => ?_
    rw [hd m hm, Complex.exp_int_mul]
    have hms : 1 < ((m : ℂ) * s).re := by
      rw [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero]
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hm).1
      nlinarith
    rw [exp_zetaLog_eq_riemannZeta hms]

-- Helper 7: Conjunct 5 (specializations F 1, F 0, F (-1))

lemma c_one_eq (z : ℂ) : c 1 z = z := by
  simp [c, Nat.divisorsAntidiagonal_one]

lemma c_two_eq (z : ℂ) : c 2 z = -(z ^ 2 + z) / 2 := by
  have hd : (2 : ℕ).divisorsAntidiagonal = {(1, 2), (2, 1)} := by decide
  unfold c
  rw [hd, Finset.sum_pair (by decide)]
  simp only [ArithmeticFunction.moebius_apply_one,
    ArithmeticFunction.moebius_apply_prime Nat.prime_two]
  ring

lemma conjunct5 (s : ℂ) (hs : 1 < s.re) :
    F 1 s = riemannZeta s / riemannZeta (2 * s) ∧
    F 0 s = 1 ∧
    F (-1) s = (riemannZeta s)⁻¹ := by
  have hs0 : 0 < s.re := zero_lt_one.trans hs
  refine ⟨?_, ?_, ?_⟩
  · have h4 := ((conjunct4 1).2 2 (by norm_num) (fun m => if m = 1 then 1 else -1) (by
      intro m hm
      have : m = 1 ∨ m = 2 := by
        have := Finset.mem_Icc.mp hm; omega
      rcases this with rfl | rfl
      · simp [c_one_eq]
      · simp [c_two_eq])).2 s hs
    have hH1 : H 2 1 s = 1 := by
      unfold H
      have hfac : ∀ p : Nat.Primes, H_factor 2 1 s p = 1 := by
        intro p
        unfold H_factor
        have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
        rw [hIcc, Finset.prod_pair (by decide)]
        rw [c_one_eq, c_two_eq, logTerm_eq p le_rfl hs0, logTerm_eq p (by norm_num) hs0]
        have h1lt : ‖(p : ℂ) ^ (-s)‖ < 1 := prime_cpow_neg_norm_lt_one p hs0
        have h2lt : ‖(p : ℂ) ^ (-((2 : ℂ) * s))‖ < 1 := by
          apply prime_cpow_neg_norm_lt_one p
          rw [Complex.mul_re]; simp; linarith
        have hne1 : 1 - (p : ℂ) ^ (-s) ≠ 0 := by
          intro h0; have := sub_eq_zero.mp h0; rw [← this, norm_one] at h1lt; exact lt_irrefl 1 h1lt
        have hne2 : 1 - (p : ℂ) ^ (-((2 : ℂ) * s)) ≠ 0 := by
          intro h0; have := sub_eq_zero.mp h0; rw [← this, norm_one] at h2lt; exact lt_irrefl 1 h2lt
        have hsq : ((p : ℂ) ^ (-s)) ^ 2 = (p : ℂ) ^ (-((2 : ℂ) * s)) := by
          rw [← natCast_cpow_mul_nat p p.prop.ne_zero (-s) 2]; congr 1; ring
        have hval : -(((1 : ℂ) ^ 2 + 1) / 2) = -1 := by norm_num
        have hval2 : -((1 : ℂ) ^ 2 + 1) / 2 = -1 := by norm_num
        rw [hval2]
        simp only [one_mul, neg_mul, neg_neg, mul_neg, Nat.cast_one, Nat.cast_ofNat,
          Complex.exp_neg, Complex.exp_log hne1, Complex.exp_log hne2]
        have hdiff : (1 + (p : ℂ) ^ (-s)) * (1 - (p : ℂ) ^ (-s)) = 1 - (p : ℂ) ^ (-((2 : ℂ) * s)) := by
          rw [← hsq]; ring
        rw [← mul_assoc, hdiff, mul_inv_cancel₀ hne2]
      simp [hfac]
    have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
    rw [Int.cast_one, hH1, one_mul, hIcc, Finset.prod_pair (by decide)] at h4
    simpa [div_eq_mul_inv] using h4
  · unfold F
    rw [tsum_eq_single 1]
    · exact F_term_one 0 s
    · intro n hn
      by_cases hn0 : n = 0
      · subst hn0; simp [F_term]
      · simp only [F_term, if_neg hn0]
        have hpos : 0 < ArithmeticFunction.cardDistinctFactors n := by
          rw [ArithmeticFunction.cardDistinctFactors_apply]
          exact Finset.card_pos.mpr (Nat.nonempty_primeFactors.mpr (by omega))
        rw [zero_pow hpos.ne', mul_zero, zero_mul]
  · have h4 := ((conjunct4 (-1)).2 1 le_rfl (fun _ => -1) (by
      intro m hm
      have : m = 1 := by have := Finset.mem_Icc.mp hm; omega
      subst this; simp [c_one_eq])).2 s hs
    have hH1 : H 1 (-1) s = 1 := by
      unfold H
      have hfac : ∀ p : Nat.Primes, H_factor 1 (-1) s p = 1 := by
        intro p
        unfold H_factor
        rw [Finset.Icc_self, Finset.prod_singleton, c_one_eq, logTerm_eq p le_rfl hs0]
        have h1lt : ‖(p : ℂ) ^ (-s)‖ < 1 := prime_cpow_neg_norm_lt_one p hs0
        have hne1 : 1 - (p : ℂ) ^ (-s) ≠ 0 := by
          intro h0; have := sub_eq_zero.mp h0; rw [← this, norm_one] at h1lt; exact lt_irrefl 1 h1lt
        simp only [neg_mul, one_mul, neg_neg, Nat.cast_one, Complex.exp_neg, Complex.exp_log hne1]
        rw [← sub_eq_add_neg, mul_inv_cancel₀ hne1]
      simp [hfac]
    rw [Int.cast_neg, Int.cast_one, hH1, one_mul, Finset.Icc_self, Finset.prod_singleton] at h4
    simpa using h4

-- Helper 8: Local uniqueness of continuous logarithms with matching exp

lemma eq_on_ball_of_exp_eq {U : Set ℂ} (hU : IsConnected U) {f g : ℂ → ℂ}
    (hf : ContinuousOn f U) (hg : ContinuousOn g U)
    (hexp : ∀ s ∈ U, Complex.exp (f s) = Complex.exp (g s))
    {s0 : ℂ} (hs0 : s0 ∈ U) (heq0 : f s0 = g s0) :
    ∀ s ∈ U, f s = g s := by
  have hdiff_cont : ContinuousOn (fun s => (f s - g s) / (2 * Real.pi * Complex.I)) U :=
    (hf.sub hg).div_const _
  have hpi : (2 : ℂ) * Real.pi * Complex.I ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hint : ∀ s ∈ U, ∃ n : ℤ, (f s - g s) / (2 * Real.pi * Complex.I) = (n : ℂ) := by
    intro s hs
    have h1 : Complex.exp (f s - g s) = 1 := by
      rw [Complex.exp_sub, hexp s hs, div_self (Complex.exp_ne_zero _)]
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp h1
    refine ⟨n, ?_⟩
    rw [hn, mul_div_cancel_right₀ _ hpi]
  -- Connectedness: the set {s ∈ U | f s = g s} is clopen in U
  have hclosed : IsClosed {w : ℂ | w = 0} := isClosed_singleton
  have hopen_zero : IsOpen (Metric.ball (0 : ℂ) (1 / 2)) := Metric.isOpen_ball
  have hset_eq : {s ∈ U | f s = g s} =
      U ∩ (fun s => (f s - g s) / (2 * Real.pi * Complex.I)) ⁻¹' Metric.ball 0 (1 / 2) := by
    ext s
    constructor
    · rintro ⟨hsU, hfg⟩
      refine ⟨hsU, ?_⟩
      simp [hfg]
    · rintro ⟨hsU, hball⟩
      refine ⟨hsU, ?_⟩
      obtain ⟨n, hn⟩ := hint s hsU
      rw [Set.mem_preimage, Metric.mem_ball, dist_zero_right, hn, Complex.norm_intCast] at hball
      have hn0 : n = 0 := by
        have hlt : |(n : ℝ)| < 1 := lt_trans hball (by norm_num)
        have hlt' : |n| < 1 := by exact_mod_cast hlt
        have habs := abs_lt.mp hlt'
        omega
      subst hn0
      simp only [Int.cast_zero, div_eq_zero_iff, hpi, or_false] at hn
      exact sub_eq_zero.mp hn
  have hpre_open : IsOpen (Subtype.val ⁻¹' {s ∈ U | f s = g s} : Set U) := by
    have hcont : Continuous (fun x : U => (f x.1 - g x.1) / (2 * Real.pi * Complex.I)) :=
      hdiff_cont.restrict
    have hsub : (Subtype.val ⁻¹' {s ∈ U | f s = g s} : Set U) =
        (fun x : U => (f x.1 - g x.1) / (2 * Real.pi * Complex.I)) ⁻¹' Metric.ball 0 (1 / 2) := by
      ext ⟨s, hs⟩
      change s ∈ {s ∈ U | f s = g s} ↔ _
      rw [hset_eq]
      simp [hs]
    rw [hsub]
    exact hopen_zero.preimage hcont
  have hpre_closed : IsClosed (Subtype.val ⁻¹' {s ∈ U | f s = g s} : Set U) := by
    have hcont : Continuous (fun x : U => f x.1 - g x.1) := (hf.sub hg).restrict
    have hsub : (Subtype.val ⁻¹' {s ∈ U | f s = g s} : Set U) =
        (fun x : U => f x.1 - g x.1) ⁻¹' {0} := by
      ext ⟨s, hs⟩
      change s ∈ {s ∈ U | f s = g s} ↔ f s - g s = 0
      simp [hs, sub_eq_zero]
    rw [hsub]
    exact isClosed_singleton.preimage hcont
  haveI : PreconnectedSpace U := isPreconnected_iff_preconnectedSpace.mp hU.isPreconnected
  have hclopen : IsClopen (Subtype.val ⁻¹' {s ∈ U | f s = g s} : Set U) :=
    ⟨hpre_closed, hpre_open⟩
  have hne : (Subtype.val ⁻¹' {s ∈ U | f s = g s} : Set U).Nonempty :=
    ⟨⟨s0, hs0⟩, ⟨hs0, heq0⟩⟩
  have huniv : (Subtype.val ⁻¹' {s ∈ U | f s = g s} : Set U) = Set.univ :=
    hclopen.eq_univ hne
  intro s hs
  have : (⟨s, hs⟩ : U) ∈ (Subtype.val ⁻¹' {s ∈ U | f s = g s} : Set U) := by
    rw [huniv]; trivial
  exact this.2

-- Helper 9: Conjunct 6 (Pathwise analytic continuation)

lemma conjunct6 (z : ℂ) (γ : ℝ → ℂ)
    (hγ : ContinuousOn γ (Set.Icc 0 1))
    (hγ0 : 1 < (γ 0).re)
    (hγ_avoid : ∀ t ∈ Set.Icc 0 1, 0 < (γ t).re ∧
      ∀ m : ℕ, 1 ≤ m → c m z ≠ 0 → (m : ℂ) * γ t ≠ 1 ∧ riemannZeta ((m : ℂ) * γ t) ≠ 0) :
    ∃ (k : ℕ) (_ : 1 ≤ k) (t : Fin (k + 1) → ℝ) (U : Fin k → Set ℂ) (g : Fin k → ℂ → ℂ),
      t 0 = 0 ∧ t ⟨k, Nat.lt_succ_self k⟩ = 1 ∧ StrictMono t ∧
      (∀ i : Fin k, IsOpen (U i) ∧
        γ '' Set.Icc (t i.castSucc) (t i.succ) ⊆ U i ∧
        AnalyticOnNhd ℂ (g i) (U i)) ∧
      (∀ᶠ s in nhds (γ 0), g ⟨0, by omega⟩ s = F z s) ∧
      (∀ (i : ℕ) (hi : i + 1 < k),
        ∀ᶠ s in nhds (γ (t ⟨i + 1, by omega⟩)),
          g ⟨i, by omega⟩ s = g ⟨i + 1, hi⟩ s) := by
  -- Step 1: positive lower bound on (γ t).re on [0, 1]
  have hre_cont : ContinuousOn (fun u => (γ u).re) (Set.Icc 0 1) :=
    Complex.continuous_re.comp_continuousOn hγ
  obtain ⟨tmin, htmin_mem, htmin_le⟩ :=
    isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr zero_le_one) hre_cont
  have hmin_pos : 0 < (γ tmin).re := (hγ_avoid tmin htmin_mem).1
  obtain ⟨N, hN_gt⟩ := exists_nat_gt ((γ tmin).re)⁻¹
  let N1 : ℕ := max 1 N
  have hN1 : 1 ≤ N1 := le_max_left 1 N
  have hN1_bound : (1 : ℝ) / ((N1 : ℝ) + 1) < (γ tmin).re := by
    have h1 : ((γ tmin).re)⁻¹ < (N1 : ℝ) + 1 := by
      calc ((γ tmin).re)⁻¹ < (N : ℝ) := hN_gt
        _ ≤ (N1 : ℝ) := by exact_mod_cast le_max_right 1 N
        _ < (N1 : ℝ) + 1 := lt_add_one _
    rw [one_div]
    have hpos : (0 : ℝ) < (N1 : ℝ) + 1 := by positivity
    exact (inv_lt_comm₀ hmin_pos hpos).mp h1
  let M : Finset ℕ := (Finset.Icc 1 N1).filter (fun m => c m z ≠ 0)
  -- Step 2: For each τ ∈ [0, 1], pick a ball around γ τ where H N1 z is analytic and ζ(ms) stays in a disk around ζ(m γ τ)
  have hball_exists : ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∃ r : ℝ, 0 < r ∧
      (∀ s ∈ Metric.ball (γ τ) r, (1 : ℝ) / ((N1 : ℝ) + 1) < s.re) ∧
      (∀ m ∈ M, ∀ s ∈ Metric.ball (γ τ) r,
        (m : ℂ) * s ≠ 1 ∧
        ‖riemannZeta ((m : ℂ) * s) - riemannZeta ((m : ℂ) * γ τ)‖ <
          ‖riemannZeta ((m : ℂ) * γ τ)‖) := by
    intro τ hτ
    have hre_τ : (1 : ℝ) / ((N1 : ℝ) + 1) < (γ τ).re :=
      lt_of_lt_of_le hN1_bound (htmin_le hτ)
    have hopen1 : IsOpen {s : ℂ | (1 : ℝ) / ((N1 : ℝ) + 1) < s.re} :=
      isOpen_lt continuous_const Complex.continuous_re
    have hopen2 : ∀ m ∈ M, {s : ℂ | (m : ℂ) * s ≠ 1 ∧
        ‖riemannZeta ((m : ℂ) * s) - riemannZeta ((m : ℂ) * γ τ)‖ <
          ‖riemannZeta ((m : ℂ) * γ τ)‖} ∈ 𝓝 (γ τ) := by
      intro m hm
      have hm1 : 1 ≤ m := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1
      have hcm : c m z ≠ 0 := (Finset.mem_filter.mp hm).2
      obtain ⟨hne1, hnez⟩ := (hγ_avoid τ hτ).2 m hm1 hcm
      have h1 : {s : ℂ | (m : ℂ) * s ≠ 1} ∈ 𝓝 (γ τ) := by
        exact (isOpen_ne.preimage (continuous_const.mul continuous_id)).mem_nhds hne1
      have hcont : ContinuousAt (fun s : ℂ => riemannZeta ((m : ℂ) * s)) (γ τ) :=
        (analyticAt_riemannZeta hne1).continuousAt.comp (continuousAt_const.mul continuousAt_id)
      have h2 : {s : ℂ | ‖riemannZeta ((m : ℂ) * s) - riemannZeta ((m : ℂ) * γ τ)‖ <
          ‖riemannZeta ((m : ℂ) * γ τ)‖} ∈ 𝓝 (γ τ) := by
        have hball : Metric.ball (riemannZeta ((m : ℂ) * γ τ)) ‖riemannZeta ((m : ℂ) * γ τ)‖ ∈
            𝓝 (riemannZeta ((m : ℂ) * γ τ)) :=
          Metric.ball_mem_nhds _ (norm_pos_iff.mpr hnez)
        simpa only [Set.preimage, Metric.mem_ball, dist_eq_norm] using hcont.preimage_mem_nhds hball
      exact Filter.inter_mem h1 h2
    have hmem : {s : ℂ | (1 : ℝ) / ((N1 : ℝ) + 1) < s.re} ∩
        ⋂ m ∈ M, {s : ℂ | (m : ℂ) * s ≠ 1 ∧
          ‖riemannZeta ((m : ℂ) * s) - riemannZeta ((m : ℂ) * γ τ)‖ <
            ‖riemannZeta ((m : ℂ) * γ τ)‖} ∈ 𝓝 (γ τ) :=
      Filter.inter_mem (hopen1.mem_nhds hre_τ) ((Filter.biInter_finset_mem M).mpr hopen2)
    obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp hmem
    refine ⟨r, hr, fun s hs => (hsub hs).1, fun m hm s hs => ?_⟩
    have := (hsub hs).2
    simp only [Set.mem_iInter] at this
    exact this m hm
  -- Step 3: Use uniform continuity of γ on [0, 1] and Lebesgue number lemma to partition [0, 1]
  choose rad hrad_pos hrad_re hrad_zeta using hball_exists
  have hcov_open : ∀ τ : Set.Icc (0 : ℝ) 1,
      ∃ V : Set ℝ, IsOpen V ∧ (τ : ℝ) ∈ V ∧
        ∀ u ∈ V ∩ Set.Icc 0 1, γ u ∈ Metric.ball (γ τ) (rad τ τ.2) := by
    intro τ
    have hcont : ContinuousWithinAt γ (Set.Icc 0 1) (τ : ℝ) := hγ τ τ.2
    have hmem : γ ⁻¹' Metric.ball (γ τ) (rad τ τ.2) ∈ 𝓝[Set.Icc 0 1] (τ : ℝ) :=
      hcont (Metric.ball_mem_nhds _ (hrad_pos τ τ.2))
    rw [mem_nhdsWithin] at hmem
    obtain ⟨V, hVopen, hτV, hVsub⟩ := hmem
    exact ⟨V, hVopen, hτV, fun u hu => hVsub hu⟩
  choose V hVopen hVmem hVsub using hcov_open
  obtain ⟨δ, hδ_pos, hleb⟩ := lebesgue_number_lemma_of_metric isCompact_Icc hVopen
    (fun u hu => Set.mem_iUnion.mpr ⟨⟨u, hu⟩, hVmem ⟨u, hu⟩⟩)
  obtain ⟨k, hk_gt⟩ := exists_nat_gt (2 / δ)
  let k1 : ℕ := max 1 k
  have hk1 : 1 ≤ k1 := le_max_left 1 k
  have hk1_pos : (0 : ℝ) < (k1 : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hk1
  let t : Fin (k1 + 1) → ℝ := fun i => (i : ℝ) / (k1 : ℝ)
  have ht0 : t 0 = 0 := by simp [t]
  have htk : t ⟨k1, Nat.lt_succ_self k1⟩ = 1 := by simp [t, div_self hk1_pos.ne']
  have ht_mono : StrictMono t := fun i j hij =>
    div_lt_div_of_pos_right (by exact_mod_cast hij) hk1_pos
  have hstep_cover : ∀ i : Fin k1, ∃ τ : Set.Icc (0 : ℝ) 1,
      γ '' Set.Icc (t i.castSucc) (t i.succ) ⊆ Metric.ball (γ τ) (rad τ τ.2) := by
    intro i
    have hsub_ball : Set.Icc (t i.castSucc) (t i.succ) ⊆ Metric.ball (t i.castSucc) δ := by
      intro u hu
      rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hu.1)]
      have hlen : t i.succ - t i.castSucc = 1 / (k1 : ℝ) := by
        simp only [t, Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
        ring
      have h1k : 1 / (k1 : ℝ) < δ := by
        have hk_le : (k : ℝ) ≤ (k1 : ℝ) := by exact_mod_cast le_max_right 1 k
        have h2 : 2 / δ < (k1 : ℝ) := lt_of_lt_of_le hk_gt hk_le
        rw [div_lt_iff₀ hδ_pos] at h2
        rw [div_lt_iff₀ hk1_pos]
        linarith
      linarith [hu.2]
    have hti_mem : t i.castSucc ∈ Set.Icc (0 : ℝ) 1 := by
      constructor
      · positivity
      · rw [div_le_one hk1_pos]; exact_mod_cast le_of_lt i.isLt
    obtain ⟨τ, hτ⟩ := hleb (t i.castSucc) hti_mem
    refine ⟨τ, ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    have hu01 : u ∈ Set.Icc (0 : ℝ) 1 := by
      constructor
      · exact le_trans hti_mem.1 hu.1
      · refine le_trans hu.2 ?_
        rw [div_le_one hk1_pos]
        exact_mod_cast Nat.succ_le_of_lt i.isLt
    exact hVsub τ u ⟨hτ (hsub_ball hu), hu01⟩
  choose τ hτ_sub using hstep_cover
  let U : Fin k1 → Set ℂ := fun i => Metric.ball (γ (τ i)) (rad (τ i) (τ i).2)
  -- Step 4: Construct local branches of log(riemannZeta(m * s)) inductively
  let rawLog : Fin k1 → ℕ → ℂ → ℂ := fun i m s =>
    Complex.log (riemannZeta ((m : ℂ) * s) / riemannZeta ((m : ℂ) * γ (τ i)))
  have hraw_slit : ∀ (i : Fin k1) (m : ℕ), m ∈ M → ∀ s ∈ U i,
      riemannZeta ((m : ℂ) * s) / riemannZeta ((m : ℂ) * γ (τ i)) ∈ Complex.slitPlane := by
    intro i m hm s hs
    have hlt := (hrad_zeta (τ i) (τ i).2 m hm s hs).2
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1
    have hnez : riemannZeta ((m : ℂ) * γ (τ i)) ≠ 0 :=
      ((hγ_avoid (τ i) (τ i).2).2 m hm1 (Finset.mem_filter.mp hm).2).2
    have hnorm : ‖1 - riemannZeta ((m : ℂ) * s) / riemannZeta ((m : ℂ) * γ (τ i))‖ < 1 := by
      rw [one_sub_div hnez, norm_div, norm_sub_rev]
      exact (div_lt_one (norm_pos_iff.mpr hnez)).mpr hlt
    have heq : riemannZeta ((m : ℂ) * s) / riemannZeta ((m : ℂ) * γ (τ i)) =
        1 - (1 - riemannZeta ((m : ℂ) * s) / riemannZeta ((m : ℂ) * γ (τ i))) := by ring
    rw [heq]
    exact one_sub_mem_slitPlane hnorm
  have hraw_ana : ∀ (i : Fin k1) (m : ℕ), m ∈ M → AnalyticOnNhd ℂ (rawLog i m) (U i) := by
    intro i m hm s hs
    have hne1 := (hrad_zeta (τ i) (τ i).2 m hm s hs).1
    have hcomp : AnalyticAt ℂ (fun w => riemannZeta ((m : ℂ) * w) / riemannZeta ((m : ℂ) * γ (τ i))) s :=
      ((analyticAt_riemannZeta hne1).comp (analyticAt_const.mul analyticAt_id)).div analyticAt_const
        (((hγ_avoid (τ i) (τ i).2).2 m (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1
          (Finset.mem_filter.mp hm).2).2)
    have hlog : AnalyticAt ℂ Complex.log (riemannZeta ((m : ℂ) * s) / riemannZeta ((m : ℂ) * γ (τ i))) :=
      analyticAt_clog (hraw_slit i m hm s hs)
    exact AnalyticAt.comp (g := Complex.log)
      (f := fun w => riemannZeta ((m : ℂ) * w) / riemannZeta ((m : ℂ) * γ (τ i))) hlog hcomp
  have hraw_exp : ∀ (i : Fin k1) (m : ℕ), m ∈ M → ∀ s ∈ U i,
      Complex.exp (rawLog i m s) =
        riemannZeta ((m : ℂ) * s) / riemannZeta ((m : ℂ) * γ (τ i)) := by
    intro i m hm s hs
    exact Complex.exp_log (Complex.slitPlane_ne_zero (hraw_slit i m hm s hs))
  -- Define constants a i m by recursion on i : ℕ
  let a : ℕ → ℕ → ℂ := fun i m =>
    Nat.recOn i
      (zetaLog ((m : ℂ) * γ 0) - rawLog ⟨0, hk1⟩ m (γ 0))
      (fun j prev =>
        if hj : j + 1 < k1 then
          prev + rawLog ⟨j, Nat.lt_of_succ_lt hj⟩ m (γ (t ⟨j + 1, by omega⟩)) -
            rawLog ⟨j + 1, hj⟩ m (γ (t ⟨j + 1, by omega⟩))
        else 0)
  let L : Fin k1 → ℕ → ℂ → ℂ := fun i m s => a i.1 m + rawLog i m s
  have hL_exp : ∀ (i : Fin k1) (m : ℕ), m ∈ M → ∀ s ∈ U i,
      Complex.exp (L i m s) = riemannZeta ((m : ℂ) * s) := by
    intro ⟨i, hi⟩ m hm
    induction i with
    | zero =>
      intro s hs
      have hγ0_mem : γ 0 ∈ U ⟨0, hi⟩ := by
        rw [← ht0]
        exact hτ_sub ⟨0, hi⟩ ⟨t 0, ⟨le_rfl, le_of_lt (ht_mono (by simp [Fin.lt_def]))⟩, rfl⟩
      have hm1 : 1 ≤ m := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1
      have hmγ0 : 1 < ((m : ℂ) * γ 0).re := by
        rw [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero]
        have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
        nlinarith
      have hnez : riemannZeta ((m : ℂ) * γ (τ ⟨0, hi⟩)) ≠ 0 :=
        ((hγ_avoid (τ ⟨0, hi⟩) (τ ⟨0, hi⟩).2).2 m hm1 (Finset.mem_filter.mp hm).2).2
      have hnez0 : riemannZeta ((m : ℂ) * γ 0) ≠ 0 :=
        ((hγ_avoid 0 (Set.left_mem_Icc.mpr zero_le_one)).2 m hm1 (Finset.mem_filter.mp hm).2).2
      have ha0 : a 0 m = zetaLog ((m : ℂ) * γ 0) - rawLog ⟨0, hk1⟩ m (γ 0) := rfl
      simp only [L, ha0, Complex.exp_add, Complex.exp_sub]
      rw [exp_zetaLog_eq_riemannZeta hmγ0, hraw_exp ⟨0, hi⟩ m hm (γ 0) hγ0_mem,
        hraw_exp ⟨0, hi⟩ m hm s hs]
      field_simp
    | succ j ih =>
      intro s hs
      have hj : j < k1 := Nat.lt_of_succ_lt hi
      have hpt_prev : γ (t ⟨j + 1, by omega⟩) ∈ U ⟨j, hj⟩ :=
        hτ_sub ⟨j, hj⟩ ⟨t ⟨j + 1, by omega⟩, ⟨le_of_lt (ht_mono (by simp [Fin.lt_def])), le_rfl⟩, rfl⟩
      have hpt_next : γ (t ⟨j + 1, by omega⟩) ∈ U ⟨j + 1, hi⟩ :=
        hτ_sub ⟨j + 1, hi⟩ ⟨t ⟨j + 1, by omega⟩, ⟨le_rfl, le_of_lt (ht_mono (by simp [Fin.lt_def]))⟩, rfl⟩
      have hm1 : 1 ≤ m := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1
      have hnez : riemannZeta ((m : ℂ) * γ (τ ⟨j + 1, hi⟩)) ≠ 0 :=
        ((hγ_avoid (τ ⟨j + 1, hi⟩) (τ ⟨j + 1, hi⟩).2).2 m hm1 (Finset.mem_filter.mp hm).2).2
      have ht_mem : t ⟨j + 1, by omega⟩ ∈ Set.Icc (0 : ℝ) 1 := by
        constructor
        · positivity
        · rw [div_le_one hk1_pos]; exact_mod_cast le_of_lt hi
      have hnez_pt : riemannZeta ((m : ℂ) * γ (t ⟨j + 1, by omega⟩)) ≠ 0 :=
        ((hγ_avoid _ ht_mem).2 m hm1 (Finset.mem_filter.mp hm).2).2
      have hprev_exp := ih hj (γ (t ⟨j + 1, by omega⟩)) hpt_prev
      simp only [L, a, dif_pos hi, Complex.exp_add, Complex.exp_sub] at hprev_exp ⊢
      rw [hprev_exp, hraw_exp ⟨j + 1, hi⟩ m hm _ hpt_next, hraw_exp ⟨j + 1, hi⟩ m hm s hs]
      field_simp
  let g : Fin k1 → ℂ → ℂ := fun i s =>
    H N1 z s * ∏ m ∈ M, Complex.exp (c m z * L i m s)
  refine ⟨k1, hk1, t, U, g, ht0, htk, ht_mono, ?_, ?_, ?_⟩
  · intro i
    refine ⟨Metric.isOpen_ball, hτ_sub i, ?_⟩
    intro s hs
    apply AnalyticAt.mul
    · exact (conjunct2 hN1 z).1 s (hrad_re (τ i) (τ i).2 s hs)
    · refine Finset.analyticAt_fun_prod _ fun m hm => ?_
      exact (analyticAt_const.mul (analyticAt_const.add (hraw_ana i m hm s hs))).cexp'
  · -- Near γ 0, g 0 s = F z s
    have hγ0_mem : γ 0 ∈ U ⟨0, hk1⟩ := by
      rw [← ht0]
      exact hτ_sub ⟨0, hk1⟩ ⟨t 0, ⟨le_rfl, le_of_lt (ht_mono (by simp [Fin.lt_def]))⟩, rfl⟩
    have hopen : IsOpen (U ⟨0, hk1⟩ ∩ {s : ℂ | 1 < s.re}) :=
      Metric.isOpen_ball.inter (isOpen_lt continuous_const Complex.continuous_re)
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp (hopen.mem_nhds ⟨hγ0_mem, hγ0⟩)
    filter_upwards [Metric.ball_mem_nhds (γ 0) hr_pos] with s hs
    have hs_mem := hr_sub hs
    have hF_eq := (conjunct2 hN1 z).2.2 s hs_mem.2
    rw [hF_eq]
    dsimp only [g]
    congr 1
    symm
    rw [← Finset.prod_filter_of_ne (p := fun m => c m z ≠ 0) (by
      intro m _ hne h0; exact hne (by simp [h0]))]
    symm
    refine Finset.prod_congr rfl fun m hm => ?_
    congr 2
    have hconn : IsConnected (Metric.ball (γ 0) r) := (convex_ball (γ 0) r).isConnected
      (Metric.nonempty_ball.mpr hr_pos)
    have hL_cont : ContinuousOn (L ⟨0, hk1⟩ m) (Metric.ball (γ 0) r) :=
      (continuousOn_const.add ((hraw_ana ⟨0, hk1⟩ m hm).continuousOn.mono
        (fun w hw => (hr_sub hw).1)))
    have hZ_cont : ContinuousOn (fun w => zetaLog ((m : ℂ) * w)) (Metric.ball (γ 0) r) := by
      intro w hw
      have hm1 : 1 ≤ m := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1
      have hmw : 1 < ((m : ℂ) * w).re := by
        rw [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero]
        have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
        have hwre : 1 < w.re := (hr_sub hw).2
        nlinarith
      exact ((analyticOnNhd_zetaLog _ hmw).continuousAt.comp
        (continuousAt_const.mul continuousAt_id)).continuousWithinAt
    refine eq_on_ball_of_exp_eq hconn hL_cont hZ_cont ?_ (Metric.mem_ball_self hr_pos) ?_ s hs
    · intro w hw
      have hm1 : 1 ≤ m := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1
      have hmw : 1 < ((m : ℂ) * w).re := by
        rw [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero]
        have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
        have hwre : 1 < w.re := (hr_sub hw).2
        nlinarith
      rw [hL_exp ⟨0, hk1⟩ m hm w (hr_sub hw).1, exp_zetaLog_eq_riemannZeta hmw]
    · simp [L, a]
  · -- At transitions γ(t_{i+1}), g i = g (i + 1) on a neighborhood
    intro i hi
    have hpt_prev : γ (t ⟨i + 1, by omega⟩) ∈ U ⟨i, Nat.lt_of_succ_lt hi⟩ :=
      hτ_sub ⟨i, Nat.lt_of_succ_lt hi⟩
        ⟨t ⟨i + 1, by omega⟩, ⟨le_of_lt (ht_mono (by simp [Fin.lt_def])), le_rfl⟩, rfl⟩
    have hpt_next : γ (t ⟨i + 1, by omega⟩) ∈ U ⟨i + 1, hi⟩ :=
      hτ_sub ⟨i + 1, hi⟩
        ⟨t ⟨i + 1, by omega⟩, ⟨le_rfl, le_of_lt (ht_mono (by simp [Fin.lt_def]))⟩, rfl⟩
    have hopen : IsOpen (U ⟨i, Nat.lt_of_succ_lt hi⟩ ∩ U ⟨i + 1, hi⟩) :=
      Metric.isOpen_ball.inter Metric.isOpen_ball
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp (hopen.mem_nhds ⟨hpt_prev, hpt_next⟩)
    filter_upwards [Metric.ball_mem_nhds (γ (t ⟨i + 1, by omega⟩)) hr_pos] with s hs
    dsimp only [g]
    congr 1
    refine Finset.prod_congr rfl fun m hm => ?_
    congr 2
    have hconn : IsConnected (Metric.ball (γ (t ⟨i + 1, by omega⟩)) r) :=
      (convex_ball _ r).isConnected (Metric.nonempty_ball.mpr hr_pos)
    have hL1 : ContinuousOn (L ⟨i, Nat.lt_of_succ_lt hi⟩ m) (Metric.ball (γ (t ⟨i + 1, by omega⟩)) r) :=
      continuousOn_const.add ((hraw_ana ⟨i, Nat.lt_of_succ_lt hi⟩ m hm).continuousOn.mono
        (fun w hw => (hr_sub hw).1))
    have hL2 : ContinuousOn (L ⟨i + 1, hi⟩ m) (Metric.ball (γ (t ⟨i + 1, by omega⟩)) r) :=
      continuousOn_const.add ((hraw_ana ⟨i + 1, hi⟩ m hm).continuousOn.mono
        (fun w hw => (hr_sub hw).2))
    refine eq_on_ball_of_exp_eq hconn hL1 hL2 ?_ (Metric.mem_ball_self hr_pos) ?_ s hs
    · intro w hw
      rw [hL_exp ⟨i, Nat.lt_of_succ_lt hi⟩ m hm w (hr_sub hw).1,
        hL_exp ⟨i + 1, hi⟩ m hm w (hr_sub hw).2]
    · simp only [L, a, dif_pos hi]
      ring

-- Helper 10: Conjunct 7 (Branch point and monodromy at s = 1)

lemma H_one_ne_zero {z : ℂ} (hz : z ∉ Set.range (Int.cast : ℤ → ℂ)) :
    H 1 z 1 ≠ 0 := by
  obtain ⟨S, hS, _⟩ := H_tail_decomp le_rfl z (σ := 3 / 4) (by norm_num)
  have h1 : (3 / 4 : ℝ) < (1 : ℂ).re := by norm_num
  have hp := hS 1 h1
  unfold H
  rw [hp.tprod_eq]
  apply mul_ne_zero _ (Complex.exp_ne_zero _)
  rw [Finset.prod_ne_zero_iff]
  intro p _
  unfold H_factor
  apply mul_ne_zero _ (Finset.prod_ne_zero_iff.mpr fun _ _ => Complex.exp_ne_zero _)
  intro h0
  apply hz
  refine ⟨-(p : ℤ), ?_⟩
  have hcpow : (p : ℂ) ^ (-(1 : ℂ)) = ((p : ℂ))⁻¹ := Complex.cpow_neg_one (p : ℂ)
  rw [hcpow] at h0
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr p.prop.ne_zero
  have hmul : (1 + z * ((p : ℂ))⁻¹) * (p : ℂ) = 0 := by rw [h0, zero_mul]
  rw [add_mul, one_mul, inv_mul_cancel_right₀ hp0] at hmul
  push_cast
  linear_combination -(eq_neg_of_add_eq_zero_right hmul)

lemma zetaLog_real_im {x : ℝ} (hx : 1 < x) : (zetaLog (x : ℂ)).im = 0 := by
  have hx0 : 0 < ((x : ℂ)).re := by simpa using zero_lt_one.trans hx
  rw [zetaLog_eq_tsum_neg_log hx0]
  have hsum_norm : Summable (fun p : Nat.Primes => ‖-Complex.log (1 - (p : ℂ) ^ (-(x : ℂ)))‖) := by
    have hsum_p := (summable_primes_rpow_neg hx).mul_left 2
    refine hsum_p.of_nonneg_of_le (fun _ => norm_nonneg _) fun p => ?_
    rw [norm_neg]
    have hle1 : ‖(p : ℂ) ^ (-(x : ℂ))‖ = (p : ℝ) ^ (-x) := by
      simpa using norm_natCast_cpow_neg p p.prop.ne_zero (x : ℂ)
    have hle2 : ‖(p : ℂ) ^ (-(x : ℂ))‖ ≤ 1 / 2 := by
      rw [hle1]
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast p.prop.two_le
      have hp1 : (1 : ℝ) ≤ (p : ℝ) := by linarith
      calc (p : ℝ) ^ (-x) ≤ (p : ℝ) ^ (-(1 : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le hp1 (by linarith)
        _ = ((p : ℝ))⁻¹ := Real.rpow_neg_one _
        _ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hp2
        _ = 1 / 2 := (one_div (2 : ℝ)).symm
    exact (norm_log_one_sub_le hle2).trans (by rw [hle1])
  have hsum : Summable (fun p : Nat.Primes => -Complex.log (1 - (p : ℂ) ^ (-(x : ℂ)))) :=
    hsum_norm.of_norm
  rw [Complex.im_tsum hsum]
  have hzero : (fun p : Nat.Primes => (-Complex.log (1 - (p : ℂ) ^ (-(x : ℂ)))).im) = fun _ => 0 := by
    funext p
    rw [Complex.neg_im, neg_eq_zero]
    have hpos_p : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr p.prop.pos
    have hcpow : (p : ℂ) ^ (-(x : ℂ)) = (((p : ℝ) ^ (-x) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_neg, Complex.ofReal_cpow (le_of_lt hpos_p)]
    rw [hcpow, ← Complex.ofReal_one, ← Complex.ofReal_sub]
    have hlt1 : (p : ℝ) ^ (-x) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast p.prop.one_lt) (by linarith)
    rw [← Complex.ofReal_log (by linarith : (0 : ℝ) ≤ 1 - (p : ℝ) ^ (-x)), Complex.ofReal_im]
  rw [hzero, tsum_zero]

lemma log_eq_log_neg_add_pi_I {w : ℂ} (hw : 0 < w.im) :
    Complex.log w = Complex.log (-w) + Real.pi * Complex.I := by
  have hne : w ≠ 0 := fun h => by simp [h] at hw
  have harg : Complex.arg (-w) = Complex.arg w - Real.pi := by
    rw [Complex.arg_neg_eq_arg_sub_pi_of_im_pos hw]
  rw [Complex.log, Complex.log, norm_neg, harg]
  push_cast
  ring

lemma log_neg_eq_log_add_pi_I {w : ℂ} (hw : w.im < 0) :
    Complex.log (-w) = Complex.log w + Real.pi * Complex.I := by
  have hpos : 0 < (-w).im := by simp [hw]
  have h := log_eq_log_neg_add_pi_I hpos
  rwa [neg_neg] at h

lemma conjunct7 {z : ℂ} (hz : z ∉ Set.range (Int.cast : ℤ → ℂ)) :
    ∃ (δ : ℝ) (G : ℂ → ℂ), 0 < δ ∧ δ < 1 / 2 ∧
      AnalyticOnNhd ℂ G (Metric.ball 1 δ) ∧ G 1 ≠ 0 ∧
      (∀ s ∈ Metric.ball 1 δ, 1 < s.re → F z s = (s - 1) ^ (-z) * G s) ∧
      let r : ℝ := δ / 2
      let γ : ℝ → ℂ := fun t => 1 + (r : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (t : ℂ))
      ∃ (k : ℕ) (hk : 1 ≤ k) (t : Fin (k + 1) → ℝ) (U : Fin k → Set ℂ) (g : Fin k → ℂ → ℂ),
        t 0 = 0 ∧ t ⟨k, Nat.lt_succ_self k⟩ = 1 ∧ StrictMono t ∧
        (∀ i : Fin k, IsOpen (U i) ∧
          γ '' Set.Icc (t i.castSucc) (t i.succ) ⊆ U i ∧
          AnalyticOnNhd ℂ (g i) (U i)) ∧
        (∀ᶠ s in nhds (γ 0), g ⟨0, by omega⟩ s = F z s) ∧
        (∀ (i : ℕ) (hi : i + 1 < k),
          ∀ᶠ s in nhds (γ (t ⟨i + 1, by omega⟩)),
            g ⟨i, by omega⟩ s = g ⟨i + 1, hi⟩ s) ∧
        (∀ᶠ s in nhds (γ 0),
          g ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ s =
            Complex.exp (-2 * Real.pi * Complex.I * z) * F z s) ∧
        Complex.exp (-2 * Real.pi * Complex.I * z) ≠ 1 := by
  -- Removable singularity of (s - 1) * riemannZeta s at s = 1
  let h : ℂ → ℂ := Function.update (fun s => (s - 1) * riemannZeta s) 1 1
  have hh_lim : limUnder (𝓝[≠] (1 : ℂ)) (fun s => (s - 1) * riemannZeta s) = 1 :=
    riemannZeta_residue_one.limUnder_eq
  have hh_diff : DifferentiableOn ℂ h Set.univ := by
    have hdiff_compl : DifferentiableOn ℂ (fun s => (s - 1) * riemannZeta s) (Set.univ \ {1}) := by
      intro s hs
      exact ((differentiableAt_id.sub (differentiableAt_const _)).mul
        (differentiableAt_riemannZeta hs.2)).differentiableWithinAt
    have hlim_sub : Tendsto
        (fun s => (s - 1) * riemannZeta s - ((1 : ℂ) - 1) * riemannZeta 1)
        (𝓝[≠] (1 : ℂ)) (𝓝 (1 - ((1 : ℂ) - 1) * riemannZeta 1)) :=
      riemannZeta_residue_one.sub tendsto_const_nhds
    have ho : (fun s => (s - 1) * riemannZeta s - ((1 : ℂ) - 1) * riemannZeta 1)
        =o[𝓝[≠] (1 : ℂ)] fun s => (s - 1)⁻¹ :=
      hlim_sub.norm.isBoundedUnder_le.isLittleO_sub_self_inv
    have h1 := Complex.differentiableOn_update_limUnder_of_isLittleO Filter.univ_mem hdiff_compl ho
    rwa [hh_lim] at h1
  have hh_ana : AnalyticOnNhd ℂ h Set.univ := hh_diff.analyticOnNhd isOpen_univ
  have hh1 : h 1 = 1 := Function.update_self 1 1 _
  have hcont1 : ContinuousAt h 1 := (hh_ana 1 (Set.mem_univ 1)).continuousAt
  have hmem_ball : h ⁻¹' Metric.ball 1 1 ∈ 𝓝 (1 : ℂ) := by
    have hball : Metric.ball (1 : ℂ) 1 ∈ 𝓝 (h 1) := by
      rw [hh1]; exact Metric.ball_mem_nhds 1 zero_lt_one
    exact hcont1 hball
  obtain ⟨δ0, hδ0_pos, hδ0_sub⟩ := Metric.mem_nhds_iff.mp hmem_ball
  let δ : ℝ := min (δ0 / 2) (1 / 4)
  have hδ_pos : 0 < δ := lt_min (half_pos hδ0_pos) (by norm_num)
  have hδ_lt_half : δ < 1 / 2 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hδ_lt_δ0 : δ < δ0 := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ0_pos)
  have hh_slit : ∀ s ∈ Metric.ball (1 : ℂ) δ, h s ∈ Complex.slitPlane := by
    intro s hs
    have h1 : h s ∈ Metric.ball 1 1 := hδ0_sub (Metric.ball_subset_ball (le_of_lt hδ_lt_δ0) hs)
    rw [Metric.mem_ball, dist_eq_norm] at h1
    have heq : h s = 1 - (1 - h s) := by ring
    rw [heq]
    exact one_sub_mem_slitPlane (by rwa [norm_sub_rev])
  let G : ℂ → ℂ := fun s => H 1 z s * Complex.exp (z * Complex.log (h s))
  have hG_ana : AnalyticOnNhd ℂ G (Metric.ball 1 δ) := by
    intro s hs
    apply AnalyticAt.mul
    · have hre : (1 : ℝ) / ((1 : ℕ) + 1 : ℝ) < s.re := by
        rw [Metric.mem_ball, dist_eq_norm] at hs
        have habs : |s.re - 1| ≤ ‖s - 1‖ := by
          simpa using Complex.abs_re_le_norm (s - 1)
        have hlt : |s.re - 1| < 1 / 2 := lt_of_le_of_lt habs (lt_trans hs hδ_lt_half)
        rw [abs_lt] at hlt
        norm_num
        linarith
      exact (conjunct2 le_rfl z).1 s hre
    · have hlog : AnalyticAt ℂ Complex.log (h s) := analyticAt_clog (hh_slit s hs)
      exact (analyticAt_const.mul (hlog.comp (hh_ana s (Set.mem_univ s)))).cexp'
  have hG1_ne : G 1 ≠ 0 := by
    simp only [G, hh1, Complex.log_one, mul_zero, Complex.exp_zero, mul_one]
    exact H_one_ne_zero hz
  have hF_eq_G : ∀ s ∈ Metric.ball (1 : ℂ) δ, 1 < s.re → F z s = (s - 1) ^ (-z) * G s := by
    -- Prove zetaLog s = -Complex.log (s - 1) + Complex.log (h s) on V = ball 1 δ ∩ {1 < s.re}
    let V : Set ℂ := Metric.ball (1 : ℂ) δ ∩ {s : ℂ | 1 < s.re}
    have hV_conn : IsConnected V := by
      refine (Convex.inter (convex_ball (1 : ℂ) δ) ?_).isConnected ?_
      · exact convex_halfSpace_re_gt 1
      · refine ⟨(1 + δ / 2 : ℝ), ?_, ?_⟩
        · rw [Metric.mem_ball, dist_eq_norm]
          have : ((1 + δ / 2 : ℝ) : ℂ) - 1 = ((δ / 2 : ℝ) : ℂ) := by push_cast; ring
          rw [this, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
          linarith
        · simp [hδ_pos]
    have hlog_eq : ∀ s ∈ V, zetaLog s = -Complex.log (s - 1) + Complex.log (h s) := by
      have hf_cont : ContinuousOn zetaLog V :=
        analyticOnNhd_zetaLog.continuousOn.mono Set.inter_subset_right
      have hg_cont : ContinuousOn (fun s => -Complex.log (s - 1) + Complex.log (h s)) V := by
        apply ContinuousOn.add
        · refine ContinuousOn.neg ?_
          intro s hs
          have hs2 : 1 < s.re := hs.2
          have hslit : s - 1 ∈ Complex.slitPlane := by
            left; rw [Complex.sub_re, Complex.one_re]; linarith
          exact (ContinuousAt.comp (g := Complex.log) (f := fun w : ℂ => w - 1)
            (analyticAt_clog hslit).continuousAt (continuousAt_id.sub continuousAt_const)).continuousWithinAt
        · intro s hs
          exact ((analyticAt_clog (hh_slit s hs.1)).continuousAt.comp
            (hh_ana s (Set.mem_univ s)).continuousAt).continuousWithinAt
      have hexp : ∀ s ∈ V, Complex.exp (zetaLog s) =
          Complex.exp (-Complex.log (s - 1) + Complex.log (h s)) := by
        intro s hs
        rw [exp_zetaLog_eq_riemannZeta hs.2, Complex.exp_add, Complex.exp_neg]
        have hs1 : s - 1 ≠ 0 := by
          intro h0
          have h := sub_eq_zero.mp h0
          have hs2 : 1 < s.re := hs.2
          rw [h, Complex.one_re] at hs2
          exact lt_irrefl 1 hs2
        have hs_ne1 : s ≠ 1 := sub_ne_zero.mp hs1
        rw [Complex.exp_log hs1, Complex.exp_log (Complex.slitPlane_ne_zero (hh_slit s hs.1))]
        simp only [h, Function.update_of_ne hs_ne1]
        field_simp
      set x0 : ℝ := 1 + δ / 2
      have hx0_mem : (x0 : ℂ) ∈ V := by
        refine ⟨?_, ?_⟩
        · rw [Metric.mem_ball, dist_eq_norm]
          have : (x0 : ℂ) - 1 = ((δ / 2 : ℝ) : ℂ) := by simp [x0]
          rw [this, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
          linarith
        · simp [x0, hδ_pos]
      have heq0 : zetaLog (x0 : ℂ) = -Complex.log ((x0 : ℂ) - 1) + Complex.log (h (x0 : ℂ)) := by
        have h1 : Complex.exp (zetaLog (x0 : ℂ) - (-Complex.log ((x0 : ℂ) - 1) + Complex.log (h (x0 : ℂ)))) = 1 := by
          rw [Complex.exp_sub, hexp (x0 : ℂ) hx0_mem, div_self (Complex.exp_ne_zero _)]
        obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp h1
        have him_z : (zetaLog (x0 : ℂ)).im = 0 := zetaLog_real_im (by simp [x0, hδ_pos])
        have him_l1 : (Complex.log ((x0 : ℂ) - 1)).im = 0 := by
          have : (x0 : ℂ) - 1 = ((δ / 2 : ℝ) : ℂ) := by simp [x0]
          rw [this, ← Complex.ofReal_log (by linarith : (0 : ℝ) ≤ δ / 2), Complex.ofReal_im]
        have him_l2 : (Complex.log (h (x0 : ℂ))).im = 0 := by
          have hx0_ne1 : (x0 : ℂ) ≠ 1 := by
            intro h0; have := congrArg Complex.re h0; simp [x0] at this; linarith
          have hhx0 : h (x0 : ℂ) = ((δ / 2 : ℝ) : ℂ) * riemannZeta (x0 : ℂ) := by
            dsimp only [h]
            rw [Function.update_of_ne hx0_ne1]
            simp [x0]
          have hzeta_eq : riemannZeta (x0 : ℂ) = ((Real.exp (zetaLog (x0 : ℂ)).re : ℝ) : ℂ) := by
            rw [← exp_zetaLog_eq_riemannZeta (by simp [x0, hδ_pos]), Complex.ofReal_exp]
            congr 1
            exact Complex.ext rfl (by simp [him_z])
          rw [hhx0, hzeta_eq, ← Complex.ofReal_mul]
          rw [← Complex.ofReal_log (mul_nonneg (by linarith) (le_of_lt (Real.exp_pos _))),
            Complex.ofReal_im]
        have him := congrArg Complex.im hn
        simp only [Complex.sub_im, Complex.add_im, Complex.neg_im, him_z, him_l1, him_l2,
          sub_zero, neg_zero, add_zero, Complex.mul_im, Complex.intCast_re, Complex.intCast_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
          mul_zero, mul_one, zero_mul, add_zero, sub_zero, Complex.re_ofNat, Complex.im_ofNat] at him
        have hn0 : (n : ℝ) = 0 := by
          simp only [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, Complex.ofReal_re,
            Complex.ofReal_im, mul_zero, sub_zero] at him
          have hpi0 : (2 : ℝ) * Real.pi ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
          exact (mul_eq_zero.mp him.symm).resolve_right hpi0
        have hn0' : n = 0 := by exact_mod_cast hn0
        subst hn0'
        simp only [Int.cast_zero, zero_mul] at hn
        exact sub_eq_zero.mp hn
      exact eq_on_ball_of_exp_eq hV_conn hf_cont hg_cont hexp hx0_mem heq0
    intro s hs1 hs2
    have hF1 := (conjunct2 le_rfl z).2.2 s hs2
    rw [Finset.Icc_self, Finset.prod_singleton, c_one_eq, Nat.cast_one, one_mul] at hF1
    rw [hF1, hlog_eq s ⟨hs1, hs2⟩]
    have hs_ne0 : s - 1 ≠ 0 := by
      intro h0; have := sub_eq_zero.mp h0; rw [this, Complex.one_re] at hs2; exact lt_irrefl 1 hs2
    dsimp only [G]
    rw [Complex.cpow_def_of_ne_zero hs_ne0]
    rw [mul_add, Complex.exp_add]
    ring_nf
  -- Monodromy around s = 1 with k = 3
  refine ⟨δ, G, hδ_pos, hδ_lt_half, hG_ana, hG1_ne, hF_eq_G, ?_⟩
  let r : ℝ := δ / 2
  have hr_pos : 0 < r := half_pos hδ_pos
  have hr_lt : r < δ := half_lt_self hδ_pos
  let γ : ℝ → ℂ := fun t => 1 + (r : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (t : ℂ))
  let t : Fin 4 → ℝ := ![0, 1 / 3, 2 / 3, 1]
  let U : Fin 3 → Set ℂ := ![
    Metric.ball 1 δ ∩ {s : ℂ | s - 1 ∈ Complex.slitPlane},
    Metric.ball 1 δ ∩ {s : ℂ | -(s - 1) ∈ Complex.slitPlane},
    Metric.ball 1 δ ∩ {s : ℂ | s - 1 ∈ Complex.slitPlane}]
  let g : Fin 3 → ℂ → ℂ := ![
    fun s => Complex.exp (-z * Complex.log (s - 1)) * G s,
    fun s => Complex.exp (-z * (Complex.log (-(s - 1)) + Real.pi * Complex.I)) * G s,
    fun s => Complex.exp (-z * (Complex.log (s - 1) + 2 * Real.pi * Complex.I)) * G s]
  have hγ_ball : ∀ u : ℝ, γ u ∈ Metric.ball (1 : ℂ) δ := by
    intro u
    rw [Metric.mem_ball, dist_eq_norm]
    have hsub : γ u - 1 = (r : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (u : ℂ)) := by
      simp [γ]
    rw [hsub, norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hr_pos)]
    have hexp_norm : ‖Complex.exp (2 * Real.pi * Complex.I * (u : ℂ))‖ = 1 := by
      have : 2 * Real.pi * Complex.I * (u : ℂ) = ((2 * Real.pi * u : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [this, Complex.norm_exp_ofReal_mul_I]
    rw [hexp_norm, mul_one]
    exact hr_lt
  have hγ_re_im : ∀ u : ℝ,
      (γ u - 1).re = r * Real.cos (2 * Real.pi * u) ∧
      (γ u - 1).im = r * Real.sin (2 * Real.pi * u) := by
    intro u
    have hsub : γ u - 1 = (r : ℂ) * Complex.exp (((2 * Real.pi * u : ℝ) : ℂ) * Complex.I) := by
      simp only [γ, add_sub_cancel_left]
      congr 2; push_cast; ring
    rw [hsub, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    constructor <;> ring
  refine ⟨3, by omega, t, U, g, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- StrictMono t
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp [t] at hab ⊢ <;> norm_num
  · -- IsOpen (U i), γ '' [t_i, t_{i+1}] ⊆ U i, AnalyticOnNhd ℂ (g i) (U i)
    intro i
    fin_cases i
    · refine ⟨Metric.isOpen_ball.inter (Complex.isOpen_slitPlane.preimage (continuous_id.sub continuous_const)), ?_, ?_⟩
      · rintro _ ⟨u, hu, rfl⟩
        refine ⟨hγ_ball u, ?_⟩
        change u ∈ Set.Icc (0 : ℝ) (1 / 3) at hu
        by_cases hu0 : u = 0
        · subst hu0
          left
          rw [(hγ_re_im 0).1]
          simp [hr_pos]
        · right
          rw [(hγ_re_im u).2]
          have hu_pos : 0 < u := lt_of_le_of_ne hu.1 (Ne.symm hu0)
          have hsin : 0 < Real.sin (2 * Real.pi * u) :=
            Real.sin_pos_of_pos_of_lt_pi (by nlinarith [Real.pi_pos, hu_pos])
              (by nlinarith [Real.pi_pos, hu.2])
          exact (mul_pos hr_pos hsin).ne'
      · intro s hs
        apply AnalyticAt.mul _ (hG_ana s hs.1)
        have hlog : AnalyticAt ℂ Complex.log (s - 1) := analyticAt_clog hs.2
        have hsub : AnalyticAt ℂ (fun w : ℂ => w - 1) s := analyticAt_id.sub analyticAt_const
        have hcomp : AnalyticAt ℂ (fun w : ℂ => Complex.log (w - 1)) s :=
          AnalyticAt.comp (g := Complex.log) (f := fun w : ℂ => w - 1) hlog hsub
        exact (analyticAt_const.mul hcomp).cexp'
    · refine ⟨Metric.isOpen_ball.inter (Complex.isOpen_slitPlane.preimage (continuous_id.sub continuous_const).neg), ?_, ?_⟩
      · rintro _ ⟨u, hu, rfl⟩
        refine ⟨hγ_ball u, ?_⟩
        change u ∈ Set.Icc (1 / 3 : ℝ) (2 / 3) at hu
        by_cases hu_half : u = 1 / 2
        · subst hu_half
          left
          rw [Complex.neg_re, (hγ_re_im (1 / 2)).1]
          have : 2 * Real.pi * (1 / 2 : ℝ) = Real.pi := by ring
          rw [this, Real.cos_pi]
          linarith
        · right
          rw [Complex.neg_im, (hγ_re_im u).2, neg_ne_zero]
          rcases lt_or_gt_of_ne hu_half with hlt | hgt
          · have hsin : 0 < Real.sin (2 * Real.pi * u) :=
              Real.sin_pos_of_pos_of_lt_pi (by nlinarith [Real.pi_pos, hu.1])
                (by nlinarith [Real.pi_pos])
            exact (mul_pos hr_pos hsin).ne'
          · have hsin : Real.sin (2 * Real.pi * u) < 0 := by
              have h := Real.sin_pos_of_pos_of_lt_pi (x := 2 * Real.pi * u - Real.pi)
                (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos, hu.2])
              rw [Real.sin_sub_pi] at h
              linarith
            exact (mul_neg_of_pos_of_neg hr_pos hsin).ne
      · intro s hs
        apply AnalyticAt.mul _ (hG_ana s hs.1)
        have hlog : AnalyticAt ℂ Complex.log (-(s - 1)) := analyticAt_clog hs.2
        have hsub : AnalyticAt ℂ (fun w : ℂ => -(w - 1)) s := (analyticAt_id.sub analyticAt_const).neg
        have hcomp : AnalyticAt ℂ (fun w : ℂ => Complex.log (-(w - 1))) s :=
          AnalyticAt.comp (g := Complex.log) (f := fun w : ℂ => -(w - 1)) hlog hsub
        exact (analyticAt_const.mul (hcomp.add analyticAt_const)).cexp'
    · refine ⟨Metric.isOpen_ball.inter (Complex.isOpen_slitPlane.preimage (continuous_id.sub continuous_const)), ?_, ?_⟩
      · rintro _ ⟨u, hu, rfl⟩
        refine ⟨hγ_ball u, ?_⟩
        change u ∈ Set.Icc (2 / 3 : ℝ) 1 at hu
        by_cases hu1 : u = 1
        · subst hu1
          left
          rw [(hγ_re_im 1).1]
          simp [hr_pos]
        · right
          rw [(hγ_re_im u).2]
          have hsin : Real.sin (2 * Real.pi * u) < 0 := by
            have h := Real.sin_pos_of_pos_of_lt_pi (x := 2 * Real.pi * u - Real.pi)
              (by nlinarith [Real.pi_pos, hu.1]) (by nlinarith [Real.pi_pos, lt_of_le_of_ne hu.2 hu1])
            rw [Real.sin_sub_pi] at h
            linarith
          exact (mul_neg_of_pos_of_neg hr_pos hsin).ne
      · intro s hs
        apply AnalyticAt.mul _ (hG_ana s hs.1)
        have hlog : AnalyticAt ℂ Complex.log (s - 1) := analyticAt_clog hs.2
        have hsub : AnalyticAt ℂ (fun w : ℂ => w - 1) s := analyticAt_id.sub analyticAt_const
        have hcomp : AnalyticAt ℂ (fun w : ℂ => Complex.log (w - 1)) s :=
          AnalyticAt.comp (g := Complex.log) (f := fun w : ℂ => w - 1) hlog hsub
        exact (analyticAt_const.mul (hcomp.add analyticAt_const)).cexp'
  · -- Near γ 0, g 0 s = F z s
    have hγ0_re : 1 < (γ 0).re := by
      have h := (hγ_re_im 0).1; simp at h; linarith
    have hopen : IsOpen (Metric.ball (1 : ℂ) δ ∩ {s : ℂ | 1 < s.re}) :=
      Metric.isOpen_ball.inter (isOpen_lt continuous_const Complex.continuous_re)
    filter_upwards [hopen.mem_nhds ⟨hγ_ball 0, hγ0_re⟩] with s hs
    have hs1 : s - 1 ≠ 0 := by
      intro h0
      have h := sub_eq_zero.mp h0
      have hs2 : 1 < s.re := hs.2
      rw [h, Complex.one_re] at hs2
      exact lt_irrefl 1 hs2
    change Complex.exp (-z * Complex.log (s - 1)) * G s = F z s
    rw [hF_eq_G s hs.1 hs.2, Complex.cpow_def_of_ne_zero hs1]
    congr 2
    ring
  · -- Transitions at i = 0 (u = 1/3) and i = 1 (u = 2/3)
    intro i hi
    have hi_cases : i = 0 ∨ i = 1 := by omega
    rcases hi_cases with rfl | rfl
    · have him_pos : 0 < (γ (t 1) - 1).im := by
        rw [(hγ_re_im (t 1)).2]
        have hsin : 0 < Real.sin (2 * Real.pi * (1 / 3 : ℝ)) :=
          Real.sin_pos_of_pos_of_lt_pi (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
        exact mul_pos hr_pos hsin
      have hopen : IsOpen {s : ℂ | 0 < (s - 1).im} :=
        isOpen_lt continuous_const (Complex.continuous_im.comp (continuous_id.sub continuous_const))
      filter_upwards [hopen.mem_nhds him_pos] with s hs
      change Complex.exp (-z * Complex.log (s - 1)) * G s =
        Complex.exp (-z * (Complex.log (-(s - 1)) + Real.pi * Complex.I)) * G s
      rw [log_eq_log_neg_add_pi_I hs]
    · have him_neg : (γ (t 2) - 1).im < 0 := by
        rw [(hγ_re_im (t 2)).2]
        have hsin : Real.sin (2 * Real.pi * (2 / 3 : ℝ)) < 0 := by
          have h := Real.sin_pos_of_pos_of_lt_pi (x := 2 * Real.pi * (2 / 3 : ℝ) - Real.pi)
            (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
          rw [Real.sin_sub_pi] at h
          linarith
        exact mul_neg_of_pos_of_neg hr_pos hsin
      have hopen : IsOpen {s : ℂ | (s - 1).im < 0} :=
        isOpen_lt (Complex.continuous_im.comp (continuous_id.sub continuous_const)) continuous_const
      filter_upwards [hopen.mem_nhds him_neg] with s hs
      change Complex.exp (-z * (Complex.log (-(s - 1)) + Real.pi * Complex.I)) * G s =
        Complex.exp (-z * (Complex.log (s - 1) + 2 * Real.pi * Complex.I)) * G s
      rw [log_neg_eq_log_add_pi_I hs]
      congr 2
      ring
  · -- Monodromy at γ 0: g 2 s = exp(-2π i z) * F z s
    have hγ0_re : 1 < (γ 0).re := by
      have h := (hγ_re_im 0).1; simp at h; linarith
    have hopen : IsOpen (Metric.ball (1 : ℂ) δ ∩ {s : ℂ | 1 < s.re}) :=
      Metric.isOpen_ball.inter (isOpen_lt continuous_const Complex.continuous_re)
    filter_upwards [hopen.mem_nhds ⟨hγ_ball 0, hγ0_re⟩] with s hs
    have hs1 : s - 1 ≠ 0 := by
      intro h0
      have h := sub_eq_zero.mp h0
      have hs2 : 1 < s.re := hs.2
      rw [h, Complex.one_re] at hs2
      exact lt_irrefl 1 hs2
    change Complex.exp (-z * (Complex.log (s - 1) + 2 * Real.pi * Complex.I)) * G s = _
    rw [hF_eq_G s hs.1 hs.2, Complex.cpow_def_of_ne_zero hs1]
    have hexp : Complex.exp (-z * (Complex.log (s - 1) + 2 * Real.pi * Complex.I)) =
        Complex.exp (-2 * Real.pi * Complex.I * z) * Complex.exp (Complex.log (s - 1) * -z) := by
      rw [← Complex.exp_add]; congr 1; ring
    rw [hexp, mul_assoc]
  · -- exp(-2π i z) ≠ 1
    intro h1
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp h1
    apply hz
    refine ⟨-n, ?_⟩
    have hpi : (2 : ℂ) * Real.pi * Complex.I ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have h2 : (-z - (n : ℂ)) * (2 * Real.pi * Complex.I) = 0 := by
      linear_combination hn
    have h3 : -z - (n : ℂ) = 0 := (mul_eq_zero.mp h2).resolve_right hpi
    push_cast
    linear_combination h3

end OMA.P_mo_216323

theorem OMA.solution : type_of% @OMA.S_mo_216323.main := by
  refine ⟨OMA.P_mo_216323.conjunct1,
    fun N hN z => OMA.P_mo_216323.conjunct2 hN z,
    ⟨OMA.P_mo_216323.analyticOnNhd_zetaLog, fun w hw => OMA.P_mo_216323.exp_zetaLog_eq_riemannZeta hw⟩,
    OMA.P_mo_216323.conjunct4,
    OMA.P_mo_216323.conjunct5,
    OMA.P_mo_216323.conjunct6,
    fun z hz => OMA.P_mo_216323.conjunct7 hz⟩
