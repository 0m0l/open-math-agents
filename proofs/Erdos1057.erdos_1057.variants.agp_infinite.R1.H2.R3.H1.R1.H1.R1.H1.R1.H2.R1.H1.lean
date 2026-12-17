import OMAReductions.R_Erdos1057_erdos_1057_variants_agp_infinite_R1_H2_R3_H1_R1_H1_R1_H1_R1_H2_R1

/-!
Step of `Erdos1057.erdos_1057.variants.agp_infinite.R1.H2.R3.H1.R1.H1.R1.H1.R1.H2.R1` (the parity-system count): `H1`, detection at every representative zero: the detector at the representative is at least `Q_R·log D/400`.

Attribution: the mathematics and the Lean code are the work of the GitHub user jdb19937,
repository https://github.com/jdb19937/carmichael (commit 90765b6f, `Representatives.rep_detect_QR_of_good` and its dependencies),
used with the author permission; flattened into one file by the submitter. The constant `Ctau = 2 ^ (2 ^ 800)` of the
author code is replaced by the parameter `Ct` of the statement, whose two hypotheses are the only
properties of `Ctau` the proofs use.
-/
section
namespace Carmichael
namespace Detector
open Finset ArithmeticFunction
open scoped Real ArithmeticFunction.Moebius
noncomputable def Rpar (D : ℝ) : ℝ := D ^ (1/100 : ℝ)
noncomputable def M0par (D : ℝ) : ℝ := D ^ (3/5 : ℝ)
noncomputable def z1par (D : ℝ) : ℝ := D ^ (31/50 : ℝ)
noncomputable def z2par (D : ℝ) : ℝ := D ^ (63/100 : ℝ)
noncomputable def Xpar (D : ℝ) : ℝ := D ^ (6/5 : ℝ)
noncomputable def Lambda0 (D σ C6 : ℝ) : ℝ :=
  Real.log (Real.log D) + (6/5) * ((1 - σ) * Real.log D) + C6
lemma posLog_of_le_one {x : ℝ} (h0 : 0 ≤ x) (hx : x ≤ 1) : Real.posLog x = 0 := by
  simp only [Real.posLog, max_eq_left_iff]
  exact Real.log_nonpos h0 hx
lemma posLog_of_one_le {x : ℝ} (hx : 1 ≤ x) : Real.posLog x = Real.log x := by
  simp only [Real.posLog, max_eq_right_iff]
  exact Real.log_nonneg hx
lemma posLog_mul_le {x c : ℝ} (hx : 0 ≤ x) (hc : 1 ≤ c) :
    Real.posLog (x * c) ≤ Real.posLog x + Real.log c := by
  rcases le_or_gt (x * c) 1 with h | h
  · rw [posLog_of_le_one (by positivity) h]
    exact add_nonneg Real.posLog_nonneg (Real.log_nonneg hc)
  · have hx0 : 0 < x := by
      rcases hx.lt_or_eq with h0 | h0
      · exact h0
      · exfalso; rw [← h0, zero_mul] at h; exact absurd h (by norm_num)
    rw [posLog_of_one_le h.le, Real.log_mul (ne_of_gt hx0) (by linarith)]
    have hlx : Real.log x ≤ Real.posLog x := by
      simp only [Real.posLog]
      exact le_max_right _ _
    linarith
lemma squarefree_prod_primes {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    Squarefree (∏ p ∈ S, p) := by
  have h0 : (∏ p ∈ S, p) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p hp => (hS p hp).ne_zero
  rw [Nat.squarefree_iff_factorization_le_one h0]
  intro q
  rw [Nat.factorization_prod fun p hp => (hS p hp).ne_zero, Finset.sum_apply']
  calc ∑ p ∈ S, p.factorization q = ∑ p ∈ S, if p = q then 1 else 0 := by
        refine Finset.sum_congr rfl fun p hp => ?_
        rw [(hS p hp).factorization, Finsupp.single_apply]
      _ ≤ 1 := by rw [Finset.sum_ite_eq']; split <;> simp
lemma sf_dvd_radical {δ n : ℕ} (hδ : Squarefree δ) (hdvd : δ ∣ n) (hn : n ≠ 0) :
    δ ∣ ∏ p ∈ n.primeFactors, p := by
  conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hδ]
  exact Finset.prod_dvd_prod_of_subset _ _ _ (Nat.primeFactors_mono hdvd hn)
lemma sum_divisors_ite_squarefree_prod {R : Type*} [CommSemiring R] {n : ℕ} (hn : n ≠ 0)
    (gp : ℕ → R) :
    ∑ δ ∈ n.divisors, (if Squarefree δ then ∏ p ∈ δ.primeFactors, gp p else 0)
      = ∏ p ∈ n.primeFactors, (1 + gp p) := by
  classical
  have hprimes : ∀ p ∈ n.primeFactors, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
  have hsf : Squarefree (∏ p ∈ n.primeFactors, p) := squarefree_prod_primes hprimes
  have hdvd : (∏ p ∈ n.primeFactors, p) ∣ n := Nat.prod_primeFactors_dvd n
  have hpf : (∏ p ∈ n.primeFactors, p).primeFactors = n.primeFactors :=
    Nat.primeFactors_prod hprimes
  have h1 : ∑ δ ∈ n.divisors, (if Squarefree δ then ∏ p ∈ δ.primeFactors, gp p else 0)
      = ∑ δ ∈ (∏ p ∈ n.primeFactors, p).divisors,
          (if Squarefree δ then ∏ p ∈ δ.primeFactors, gp p else 0) := by
    refine (Finset.sum_subset (Nat.divisors_subset_of_dvd hn hdvd) ?_).symm
    intro δ hδ hδ'
    rw [if_neg]
    intro hsfδ
    exact hδ' (Nat.mem_divisors.mpr
      ⟨sf_dvd_radical hsfδ (Nat.mem_divisors.mp hδ).1 hn, hsf.ne_zero⟩)
  have h2 : ∀ δ ∈ (∏ p ∈ n.primeFactors, p).divisors,
      (if Squarefree δ then ∏ p ∈ δ.primeFactors, gp p else 0)
        = ArithmeticFunction.prodPrimeFactors gp δ := by
    intro δ hδ
    have hδsf : Squarefree δ :=
      Squarefree.squarefree_of_dvd (Nat.mem_divisors.mp hδ).1 hsf
    rw [if_pos hδsf, ← ArithmeticFunction.prodPrimeFactors_apply hδsf.ne_zero]
  rw [h1, Finset.sum_congr rfl h2,
    ← ArithmeticFunction.IsMultiplicative.prodPrimeFactors_one_add_of_squarefree
      (ArithmeticFunction.IsMultiplicative.prodPrimeFactors gp) hsf, hpf]
  refine Finset.prod_congr rfl fun p hp => ?_
  have hp' : p.Prime := Nat.prime_of_mem_primeFactors hp
  rw [ArithmeticFunction.prodPrimeFactors_apply hp'.ne_zero, hp'.primeFactors,
    Finset.prod_singleton]
noncomputable def bvLam (z1 z2 : ℝ) (δ : ℕ) : ℝ :=
  (μ δ : ℝ) * (Real.posLog (z2 / δ) - Real.posLog (z1 / δ)) / Real.log (z2 / z1)
noncomputable def bvA (z1 z2 : ℝ) (n : ℕ) : ℝ := ∑ δ ∈ n.divisors, bvLam z1 z2 δ
lemma bvLam_eq_moebius {z1 z2 : ℝ} (hz1 : 1 ≤ z1) (hz12 : z1 < z2) {δ : ℕ}
    (hδ0 : δ ≠ 0) (hδ : (δ : ℝ) ≤ z1) : bvLam z1 z2 δ = (μ δ : ℝ) := by
  have hδ1 : (1 : ℝ) ≤ (δ : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hδ0
  have hδpos : (0 : ℝ) < δ := by linarith
  have h1 : (1 : ℝ) ≤ z1 / δ := (one_le_div hδpos).mpr hδ
  have h2 : (1 : ℝ) ≤ z2 / δ := (one_le_div hδpos).mpr (by linarith)
  have hne : Real.log z2 - Real.log z1 ≠ 0 :=
    sub_ne_zero.mpr (ne_of_gt (Real.log_lt_log (by linarith) hz12))
  have hz1' : z1 ≠ 0 := by linarith
  have hz2' : z2 ≠ 0 := by linarith
  rw [bvLam, posLog_of_one_le h2, posLog_of_one_le h1,
    Real.log_div hz2' (ne_of_gt hδpos),
    Real.log_div hz1' (ne_of_gt hδpos),
    Real.log_div hz2' hz1']
  have hsimp : Real.log z2 - Real.log δ - (Real.log z1 - Real.log δ)
      = Real.log z2 - Real.log z1 := by ring
  rw [hsimp]
  field_simp
lemma bvLam_eq_zero {z1 z2 : ℝ} (hz1 : 0 < z1) (hz12 : z1 ≤ z2) {δ : ℕ}
    (hδ : z2 ≤ (δ : ℝ)) : bvLam z1 z2 δ = 0 := by
  have hδpos : (0 : ℝ) < δ := lt_of_lt_of_le (lt_of_lt_of_le hz1 hz12) hδ
  have h1 : z1 / δ ≤ 1 := (div_le_one hδpos).mpr (le_trans hz12 hδ)
  have h2 : z2 / δ ≤ 1 := (div_le_one hδpos).mpr hδ
  rw [bvLam, posLog_of_le_one (div_nonneg hz1.le hδpos.le) h1,
    posLog_of_le_one (div_nonneg (by linarith) hδpos.le) h2]
  simp
lemma abs_bvLam_le_one {z1 z2 : ℝ} (hz1 : 0 < z1) (hz12 : z1 < z2) (δ : ℕ) :
    |bvLam z1 z2 δ| ≤ 1 := by
  rcases Nat.eq_zero_or_pos δ with rfl | hδpos
  · simp [bvLam]
  have hδR : (0 : ℝ) < δ := by exact_mod_cast hδpos
  have hlogpos : 0 < Real.log (z2 / z1) := Real.log_pos ((one_lt_div hz1).mpr hz12)
  have hz1' : z1 ≠ 0 := ne_of_gt hz1
  have hδ' : (δ : ℝ) ≠ 0 := ne_of_gt hδR
  have hmono : Real.posLog (z1 / δ) ≤ Real.posLog (z2 / δ) :=
    Real.posLog_le_posLog (div_nonneg hz1.le hδR.le) (by gcongr)
  have hupper : Real.posLog (z2 / δ) ≤ Real.posLog (z1 / δ) + Real.log (z2 / z1) := by
    have h : z2 / (δ : ℝ) = z1 / δ * (z2 / z1) := by
      field_simp
    rw [h]
    exact posLog_mul_le (div_nonneg hz1.le hδR.le) (le_of_lt ((one_lt_div hz1).mpr hz12))
  rw [bvLam, abs_div, abs_of_pos hlogpos, div_le_one hlogpos, abs_mul]
  have h1 : |(μ δ : ℝ)| ≤ 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one
  have h2 : |Real.posLog (z2 / δ) - Real.posLog (z1 / δ)| ≤ Real.log (z2 / z1) := by
    rw [abs_of_nonneg (by linarith)]
    linarith
  calc |(μ δ : ℝ)| * |Real.posLog (z2 / δ) - Real.posLog (z1 / δ)|
      ≤ 1 * Real.log (z2 / z1) := mul_le_mul h1 h2 (abs_nonneg _) one_pos.le
    _ = Real.log (z2 / z1) := one_mul _
lemma bvA_one {z1 z2 : ℝ} (hz1 : 1 ≤ z1) (hz12 : z1 < z2) : bvA z1 z2 1 = 1 := by
  rw [bvA, Nat.divisors_one, Finset.sum_singleton,
    bvLam_eq_moebius hz1 hz12 one_ne_zero (by exact_mod_cast hz1)]
  simp
lemma bvA_eq_zero {z1 z2 : ℝ} (hz1 : 1 ≤ z1) (hz12 : z1 < z2) {n : ℕ} (hn1 : 1 < n)
    (hn : (n : ℝ) ≤ z1) : bvA z1 z2 n = 0 := by
  have hn0 : n ≠ 0 := by omega
  have h1 : ∀ δ ∈ n.divisors, bvLam z1 z2 δ = (μ δ : ℝ) := by
    intro δ hδ
    obtain ⟨hdvd, -⟩ := Nat.mem_divisors.mp hδ
    have hδ0 : δ ≠ 0 := by
      rintro rfl
      exact hn0 (Nat.eq_zero_of_zero_dvd hdvd)
    refine bvLam_eq_moebius hz1 hz12 hδ0 ?_
    calc (δ : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.le_of_dvd (by omega) hdvd
      _ ≤ z1 := hn
  rw [bvA, Finset.sum_congr rfl h1]
  have h2 : (∑ δ ∈ n.divisors, μ δ) = (0 : ℤ) := by
    have h := (ArithmeticFunction.coe_mul_zeta_apply (f := μ) (x := n)).symm
    rwa [ArithmeticFunction.moebius_mul_coe_zeta,
      ArithmeticFunction.one_apply_ne (show n ≠ 1 by omega)] at h
  rw [← Int.cast_sum, h2, Int.cast_zero]
noncomputable def fmp (n : ℕ) : ℝ := (μ n : ℝ) * (n.totient : ℝ)
noncomputable def psi (r n : ℕ) : ℝ := fmp (Nat.gcd r n)
@[simp] lemma fmp_one : fmp 1 = 1 := by simp [fmp]
lemma fmp_prime {p : ℕ} (hp : p.Prime) : fmp p = -((p : ℝ) - 1) := by
  rw [fmp, ArithmeticFunction.moebius_apply_prime hp, Nat.totient_prime hp,
    Nat.cast_sub hp.one_lt.le]
  push_cast
  ring
noncomputable def phiA : ArithmeticFunction ℝ := ⟨fun n => (n.totient : ℝ), by simp⟩
lemma phiA_apply (n : ℕ) : phiA n = (n.totient : ℝ) := rfl
lemma phiA_mult : phiA.IsMultiplicative := by
  refine ⟨by simp [phiA_apply], fun {m n} h => ?_⟩
  simp only [phiA_apply]
  rw [Nat.totient_mul h]
  push_cast
  ring
noncomputable def fmpA : ArithmeticFunction ℝ :=
  ArithmeticFunction.pmul (μ : ArithmeticFunction ℝ) phiA
lemma fmpA_apply (n : ℕ) : fmpA n = fmp n := by
  simp [fmpA, fmp, ArithmeticFunction.pmul_apply, ArithmeticFunction.intCoe_apply, phiA_apply]
lemma fmpA_mult : fmpA.IsMultiplicative :=
  ArithmeticFunction.isMultiplicative_moebius.intCast.pmul phiA_mult
lemma fmp_mul_coprime {a b : ℕ} (h : a.Coprime b) : fmp (a * b) = fmp a * fmp b := by
  rw [← fmpA_apply, ← fmpA_apply, ← fmpA_apply]
  exact fmpA_mult.map_mul_of_coprime h
lemma fmp_prod_primeFactors {m : ℕ} (hm : Squarefree m) :
    fmp m = ∏ p ∈ m.primeFactors, fmp p := by
  conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hm]
  rw [← fmpA_apply,
    ArithmeticFunction.IsMultiplicative.map_prod_of_subset_primeFactors fmpA_mult m _
      Finset.Subset.rfl]
  exact Finset.prod_congr rfl fun p _ => fmpA_apply p
lemma abs_fmp_le_totient (n : ℕ) : |fmp n| ≤ (n.totient : ℝ) := by
  rw [fmp, abs_mul]
  have h1 : |(μ n : ℝ)| ≤ 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one
  calc |(μ n : ℝ)| * |(n.totient : ℝ)| ≤ 1 * |(n.totient : ℝ)| :=
        mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
    _ = (n.totient : ℝ) := by rw [one_mul, abs_of_nonneg (by positivity)]
lemma abs_psi_le {r : ℕ} (hr : r ≠ 0) (n : ℕ) : |psi r n| ≤ (r : ℝ) := by
  refine (abs_fmp_le_totient _).trans ?_
  have h1 : (Nat.gcd r n).totient ≤ Nat.gcd r n := Nat.totient_le _
  have h2 : Nat.gcd r n ≤ r := Nat.gcd_le_left n (Nat.pos_of_ne_zero hr)
  exact_mod_cast h1.trans h2
open scoped Classical in
noncomputable def Rset (N : ℕ) (R : ℝ) : Finset ℕ :=
  (Finset.Icc 1 ⌊R⌋₊).filter fun r => Squarefree r ∧ r.Coprime N
noncomputable def Pfun (N : ℕ) (R : ℝ) (n : ℕ) : ℝ := ∑ r ∈ Rset N R, psi r n / r
noncomputable def P1 (N : ℕ) (R : ℝ) : ℝ := ∑ r ∈ Rset N R, (r : ℝ)⁻¹
lemma mem_Rset {N : ℕ} {R : ℝ} {r : ℕ} :
    r ∈ Rset N R ↔ (1 ≤ r ∧ r ≤ ⌊R⌋₊) ∧ Squarefree r ∧ r.Coprime N := by
  classical
  simp [Rset, Finset.mem_filter, Finset.mem_Icc]
lemma Pfun_one (N : ℕ) (R : ℝ) : Pfun N R 1 = P1 N R := by
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [psi, Nat.gcd_one_right, fmp_one, one_div]
lemma P1_nonneg (N : ℕ) (R : ℝ) : 0 ≤ P1 N R :=
  Finset.sum_nonneg fun r _ => by positivity
lemma card_Rset_le (N : ℕ) (R : ℝ) : (Rset N R).card ≤ ⌊R⌋₊ := by
  classical
  calc (Rset N R).card ≤ (Finset.Icc 1 ⌊R⌋₊).card := Finset.card_filter_le _ _
    _ = ⌊R⌋₊ := by rw [Nat.card_Icc]; omega
lemma abs_Pfun_le (N : ℕ) (R : ℝ) (n : ℕ) : |Pfun N R n| ≤ (⌊R⌋₊ : ℝ) := by
  calc |Pfun N R n| ≤ ∑ r ∈ Rset N R, |psi r n / r| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ r ∈ Rset N R, 1 := by
        refine Finset.sum_le_sum fun r hr => ?_
        have hr1 : 1 ≤ r := (mem_Rset.mp hr).1.1
        have hrR : (0 : ℝ) < r := by exact_mod_cast hr1
        rw [abs_div, abs_of_pos hrR, div_le_one hrR]
        exact abs_psi_le (by omega) n
    _ = (Rset N R).card := by simp
    _ ≤ (⌊R⌋₊ : ℝ) := by exact_mod_cast card_Rset_le N R
noncomputable def tOf (δ r : ℕ) : ℕ :=
  ∏ p ∈ r.primeFactors.filter (fun p => ¬ p ∣ δ), p
lemma tOf_primes {δ r : ℕ} :
    ∀ p ∈ r.primeFactors.filter (fun p => ¬ p ∣ δ), p.Prime :=
  fun _ hp => Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
lemma squarefree_tOf (δ r : ℕ) : Squarefree (tOf δ r) :=
  squarefree_prod_primes tOf_primes
lemma tOf_ne_zero (δ r : ℕ) : tOf δ r ≠ 0 := (squarefree_tOf δ r).ne_zero
lemma tOf_primeFactors (δ r : ℕ) :
    (tOf δ r).primeFactors = r.primeFactors.filter (fun p => ¬ p ∣ δ) :=
  Nat.primeFactors_prod tOf_primes
lemma coprime_tOf_left (δ r : ℕ) : Nat.Coprime δ (tOf δ r) := by
  refine Nat.Coprime.prod_right fun p hp => ?_
  obtain ⟨hp1, hp2⟩ := Finset.mem_filter.mp hp
  exact (((Nat.prime_of_mem_primeFactors hp1).coprime_iff_not_dvd).mpr hp2).symm
lemma coprime_gcd_gcd_tOf (r δ m : ℕ) :
    (Nat.gcd r δ).Coprime (Nat.gcd (tOf δ r) m) :=
  Nat.Coprime.coprime_dvd_right (Nat.gcd_dvd_left _ _)
    (Nat.Coprime.coprime_dvd_left (Nat.gcd_dvd_right r δ) (coprime_tOf_left δ r))
lemma gcd_mul_split {r : ℕ} (hr : Squarefree r) {δ m : ℕ} (hδ : δ ≠ 0) (hm : m ≠ 0) :
    Nat.gcd r (δ * m) = Nat.gcd r δ * Nat.gcd (tOf δ r) m := by
  have hcop := coprime_gcd_gcd_tOf r δ m
  have h1 : Squarefree (Nat.gcd r (δ * m)) :=
    Squarefree.squarefree_of_dvd (Nat.gcd_dvd_left _ _) hr
  have hgl : Squarefree (Nat.gcd r δ) :=
    Squarefree.squarefree_of_dvd (Nat.gcd_dvd_left _ _) hr
  have hgr : Squarefree (Nat.gcd (tOf δ r) m) :=
    Squarefree.squarefree_of_dvd (Nat.gcd_dvd_left _ _) (squarefree_tOf δ r)
  have h2 : Squarefree (Nat.gcd r δ * Nat.gcd (tOf δ r) m) :=
    (Nat.squarefree_mul hcop).mpr ⟨hgl, hgr⟩
  have hpf : (Nat.gcd r (δ * m)).primeFactors
      = (Nat.gcd r δ * Nat.gcd (tOf δ r) m).primeFactors := by
    rw [Nat.primeFactors_gcd hr.ne_zero (mul_ne_zero hδ hm), Nat.primeFactors_mul hδ hm,
      Nat.Coprime.primeFactors_mul hcop, Nat.primeFactors_gcd hr.ne_zero hδ,
      Nat.primeFactors_gcd (tOf_ne_zero δ r) hm, tOf_primeFactors]
    ext p
    simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ⟨hpr, hpδ | hpm⟩
      · exact Or.inl ⟨hpr, hpδ⟩
      · by_cases hdvd : p ∣ δ
        · exact Or.inl ⟨hpr, Nat.mem_primeFactors.mpr
            ⟨Nat.prime_of_mem_primeFactors hpr, hdvd, hδ⟩⟩
        · exact Or.inr ⟨⟨hpr, hdvd⟩, hpm⟩
    · rintro (⟨hpr, hpδ⟩ | ⟨⟨hpr, -⟩, hpm⟩)
      · exact ⟨hpr, Or.inl hpδ⟩
      · exact ⟨hpr, Or.inr hpm⟩
  calc Nat.gcd r (δ * m) = ∏ p ∈ (Nat.gcd r (δ * m)).primeFactors, p :=
        (Nat.prod_primeFactors_of_squarefree h1).symm
    _ = ∏ p ∈ (Nat.gcd r δ * Nat.gcd (tOf δ r) m).primeFactors, p := by rw [hpf]
    _ = Nat.gcd r δ * Nat.gcd (tOf δ r) m := Nat.prod_primeFactors_of_squarefree h2
lemma psi_mul_split {r : ℕ} (hr : Squarefree r) {δ m : ℕ} (hδ : δ ≠ 0) (hm : m ≠ 0) :
    psi r (δ * m) = fmp (Nat.gcd r δ) * psi (tOf δ r) m := by
  rw [psi, psi, gcd_mul_split hr hδ hm, fmp_mul_coprime (coprime_gcd_gcd_tOf r δ m)]
noncomputable def Gker (t e : ℕ) : ℝ :=
  if e ∣ t then ∏ p ∈ e.primeFactors, (fmp p - 1) else 0
lemma psi_eq_sum_Gker {t m : ℕ} (ht : Squarefree t) (hm : m ≠ 0) :
    psi t m = ∑ e ∈ m.divisors, Gker t e := by
  classical
  have hg : Nat.gcd t m ∣ m := Nat.gcd_dvd_right t m
  have hg_sf : Squarefree (Nat.gcd t m) :=
    Squarefree.squarefree_of_dvd (Nat.gcd_dvd_left t m) ht
  have hg0 : Nat.gcd t m ≠ 0 := Nat.gcd_ne_zero_left ht.ne_zero
  have hstep1 : ∀ e ∈ m.divisors, Gker t e
      = if e ∣ Nat.gcd t m then ∏ p ∈ e.primeFactors, (fmp p - 1) else 0 := by
    intro e he
    have hem : e ∣ m := (Nat.mem_divisors.mp he).1
    rw [Gker]
    by_cases h : e ∣ t
    · rw [if_pos h, if_pos (Nat.dvd_gcd h hem)]
    · rw [if_neg h, if_neg (fun hc => h (hc.trans (Nat.gcd_dvd_left t m)))]
  symm
  calc ∑ e ∈ m.divisors, Gker t e
      = ∑ e ∈ m.divisors, if e ∣ Nat.gcd t m then ∏ p ∈ e.primeFactors, (fmp p - 1) else 0 :=
        Finset.sum_congr rfl hstep1
    _ = ∑ e ∈ m.divisors.filter (fun e => e ∣ Nat.gcd t m),
          ∏ p ∈ e.primeFactors, (fmp p - 1) := (Finset.sum_filter _ _).symm
    _ = ∑ e ∈ (Nat.gcd t m).divisors, ∏ p ∈ e.primeFactors, (fmp p - 1) := by
        rw [Nat.divisors_filter_dvd_of_dvd hm hg]
    _ = ∑ e ∈ (Nat.gcd t m).divisors,
          if Squarefree e then ∏ p ∈ e.primeFactors, (fmp p - 1) else 0 :=
        Finset.sum_congr rfl fun e he =>
          (if_pos (Squarefree.squarefree_of_dvd (Nat.mem_divisors.mp he).1 hg_sf)).symm
    _ = ∏ p ∈ (Nat.gcd t m).primeFactors, (1 + (fmp p - 1)) :=
        sum_divisors_ite_squarefree_prod hg0 _
    _ = ∏ p ∈ (Nat.gcd t m).primeFactors, fmp p :=
        Finset.prod_congr rfl fun p _ => by ring
    _ = psi t m := by rw [psi, fmp_prod_primeFactors hg_sf]
section LSeriesFactorisation
variable {N : ℕ} [NeZero N]
noncomputable def eulerT (χ : DirichletCharacter ℂ N) (s : ℂ) (t : ℕ) : ℂ :=
  ∏ p ∈ t.primeFactors, (1 + ((fmp p - 1 : ℝ) : ℂ) * χ p * (p : ℂ) ^ (-s))
lemma natCast_prod_cpow (S : Finset ℕ) (w : ℂ) :
    ((∏ p ∈ S, p : ℕ) : ℂ) ^ w = ∏ p ∈ S, ((p : ℕ) : ℂ) ^ w := by
  classical
  induction S using Finset.cons_induction with
  | empty => simp
  | cons a S ha ih =>
      rw [Finset.prod_cons, Finset.prod_cons, Nat.cast_mul,
        Complex.natCast_mul_natCast_cpow, ih]
omit [NeZero N] in
lemma Gker_char_term_eq_zero {t : ℕ} (ht : t ≠ 0) (χ : DirichletCharacter ℂ N) (s : ℂ) :
    ∀ e ∉ t.divisors,
      LSeries.term (fun e => ((Gker t e : ℝ) : ℂ) * χ e) s e = 0 := by
  intro e he
  rcases eq_or_ne e 0 with rfl | he0
  · exact LSeries.term_zero _ _
  · rw [LSeries.term_of_ne_zero he0]
    have h : ¬ e ∣ t := fun hd => he (Nat.mem_divisors.mpr ⟨hd, ht⟩)
    rw [Gker, if_neg h]
    simp
omit [NeZero N] in
lemma LSeriesSummable_Gker_char {t : ℕ} (ht : t ≠ 0) (χ : DirichletCharacter ℂ N) (s : ℂ) :
    LSeriesSummable (fun e => ((Gker t e : ℝ) : ℂ) * χ e) s :=
  summable_of_ne_finset_zero (Gker_char_term_eq_zero ht χ s)
omit [NeZero N] in
lemma LSeries_Gker_char {t : ℕ} (ht : Squarefree t) (χ : DirichletCharacter ℂ N) (s : ℂ) :
    LSeries (fun e => ((Gker t e : ℝ) : ℂ) * χ e) s = eulerT χ s t := by
  classical
  rw [LSeries, tsum_eq_sum (Gker_char_term_eq_zero ht.ne_zero χ s)]
  have hterm : ∀ e ∈ t.divisors,
      LSeries.term (fun e => ((Gker t e : ℝ) : ℂ) * χ e) s e
        = if Squarefree e then
            ∏ p ∈ e.primeFactors, (((fmp p - 1 : ℝ) : ℂ) * χ p * (p : ℂ) ^ (-s))
          else 0 := by
    intro e he
    obtain ⟨het, ht0⟩ := Nat.mem_divisors.mp he
    have he0 : e ≠ 0 := by
      rintro rfl
      exact ht0 (Nat.eq_zero_of_zero_dvd het)
    have hesf : Squarefree e := Squarefree.squarefree_of_dvd het ht
    have hχ : χ (e : ℕ) = ∏ p ∈ e.primeFactors, χ p := by
      conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hesf]
      rw [Nat.cast_prod, map_prod]
    have hpow : ((e : ℕ) : ℂ) ^ (-s) = ∏ p ∈ e.primeFactors, ((p : ℕ) : ℂ) ^ (-s) := by
      conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hesf]
      exact natCast_prod_cpow _ _
    rw [LSeries.term_of_ne_zero he0, if_pos hesf, Gker, if_pos het, div_eq_mul_inv,
      ← Complex.cpow_neg, hχ, hpow, Complex.ofReal_prod, ← Finset.prod_mul_distrib,
      ← Finset.prod_mul_distrib]
  rw [Finset.sum_congr rfl hterm, sum_divisors_ite_squarefree_prod ht.ne_zero _, eulerT]
omit [NeZero N] in
lemma LSeriesSummable_char_psi {t : ℕ} (ht : t ≠ 0) (χ : DirichletCharacter ℂ N) {s : ℂ}
    (hs : 1 < s.re) : LSeriesSummable (fun k => χ k * ((psi t k : ℝ) : ℂ)) s := by
  refine LSeriesSummable_of_bounded_of_one_lt_re (m := (t : ℝ)) (fun n _ => ?_) hs
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  calc ‖χ (n : ZMod N)‖ * |psi t n| ≤ 1 * (t : ℝ) :=
        mul_le_mul (χ.norm_le_one _) (abs_psi_le ht n) (abs_nonneg _) one_pos.le
    _ = (t : ℝ) := one_mul _
lemma LSeries_char_psi_eq {t : ℕ} (ht : Squarefree t) (χ : DirichletCharacter ℂ N) {s : ℂ}
    (hs : 1 < s.re) :
    LSeries (fun k => χ k * ((psi t k : ℝ) : ℂ)) s = eulerT χ s t * χ.LFunction s := by
  have hχsum : LSeriesSummable (fun n : ℕ => (χ n : ℂ)) s :=
    DirichletCharacter.LSeriesSummable_of_one_lt_re χ hs
  have hconv : LSeries (fun k => χ k * ((psi t k : ℝ) : ℂ)) s
      = LSeries (LSeries.convolution (fun e => ((Gker t e : ℝ) : ℂ) * χ e) (fun n : ℕ => (χ n : ℂ))) s := by
    refine LSeries_congr (fun {n} hn => ?_) s
    simp only [LSeries.convolution_def]
    rw [Nat.sum_divisorsAntidiagonal (fun a b => (((Gker t a : ℝ) : ℂ) * χ a) * χ b)]
    have h1 : ∀ a ∈ n.divisors,
        (((Gker t a : ℝ) : ℂ) * χ a) * χ ((n / a : ℕ)) = ((Gker t a : ℝ) : ℂ) * χ n := by
      intro a ha
      have hdvd := (Nat.mem_divisors.mp ha).1
      rw [mul_assoc]
      congr 1
      rw [← map_mul, ← Nat.cast_mul, Nat.mul_div_cancel' hdvd]
    rw [Finset.sum_congr rfl h1, ← Finset.sum_mul, psi_eq_sum_Gker ht hn]
    push_cast
    ring
  rw [hconv, LSeries_convolution' (LSeriesSummable_Gker_char ht.ne_zero χ s) hχsum,
    LSeries_Gker_char ht χ s, DirichletCharacter.LFunction_eq_LSeries χ hs]
lemma LSeriesSummable_pointMass (δ : ℕ) (c : ℂ) (s : ℂ) :
    LSeriesSummable (fun m => if m = δ then c else 0) s := by
  refine summable_of_ne_finset_zero (s := {δ}) fun m hm => ?_
  have hmδ : m ≠ δ := by simpa using hm
  rcases eq_or_ne m 0 with rfl | h0
  · exact LSeries.term_zero _ _
  · rw [LSeries.term_of_ne_zero h0, if_neg hmδ, zero_div]
lemma LSeries_pointMass {δ : ℕ} (hδ : δ ≠ 0) (c : ℂ) (s : ℂ) :
    LSeries (fun m => if m = δ then c else 0) s = c * (δ : ℂ) ^ (-s) := by
  rw [LSeries, tsum_eq_single δ ?_]
  · rw [LSeries.term_of_ne_zero hδ, if_pos rfl, Complex.cpow_neg, div_eq_mul_inv]
  · intro m hmδ
    rcases eq_or_ne m 0 with rfl | h0
    · exact LSeries.term_zero _ _
    · rw [LSeries.term_of_ne_zero h0, if_neg hmδ, zero_div]
lemma pointMass_convolution {δ : ℕ} (c : ℂ) (G : ℕ → ℂ) {n : ℕ} (hn : n ≠ 0) :
    (LSeries.convolution (fun m => if m = δ then c else 0) G) n
      = if δ ∣ n then c * G (n / δ) else 0 := by
  classical
  simp only [LSeries.convolution_def]
  rw [Nat.sum_divisorsAntidiagonal (fun a b => (if a = δ then c else 0) * G b)]
  have h1 : ∀ a ∈ n.divisors,
      (if a = δ then c else 0) * G (n / a) = if a = δ then c * G (n / a) else 0 := by
    intro a _
    split <;> simp
  rw [Finset.sum_congr rfl h1, Finset.sum_ite_eq' n.divisors δ (fun a => c * G (n / a))]
  by_cases h : δ ∣ n
  · rw [if_pos (Nat.mem_divisors.mpr ⟨h, hn⟩), if_pos h]
  · rw [if_neg (fun hc => h (Nat.mem_divisors.mp hc).1), if_neg h]
noncomputable def Mr (χ : DirichletCharacter ℂ N) (z1 z2 : ℝ) (r : ℕ) (s : ℂ) : ℂ :=
  ∑ δ ∈ Finset.Icc 1 ⌊z2⌋₊,
    ((bvLam z1 z2 δ * fmp (Nat.gcd r δ) : ℝ) : ℂ) * χ δ * (δ : ℂ) ^ (-s)
      * eulerT χ s (tOf δ r)
omit [NeZero N] in
lemma bvA_psi_char_eq_sum {r : ℕ} (hr : Squarefree r) {z1 z2 : ℝ} (hz1 : 0 < z1)
    (hz12 : z1 ≤ z2) (χ : DirichletCharacter ℂ N) {n : ℕ} (hn : n ≠ 0) :
    ((bvA z1 z2 n * psi r n : ℝ) : ℂ) * χ n
      = ∑ δ ∈ Finset.Icc 1 ⌊z2⌋₊, ((bvLam z1 z2 δ * fmp (Nat.gcd r δ) : ℝ) : ℂ)
          * (LSeries.convolution (fun m => if m = δ then χ δ else 0)
              (fun k => χ k * ((psi (tOf δ r) k : ℝ) : ℂ))) n := by
  classical
  have hz2 : 0 ≤ z2 := le_trans hz1.le hz12
  have hstep : ∀ δ ∈ Finset.Icc 1 ⌊z2⌋₊,
      ((bvLam z1 z2 δ * fmp (Nat.gcd r δ) : ℝ) : ℂ)
        * (LSeries.convolution (fun m => if m = δ then χ δ else 0)
            (fun k => χ k * ((psi (tOf δ r) k : ℝ) : ℂ))) n
      = if δ ∣ n then ((bvLam z1 z2 δ * fmp (Nat.gcd r δ) : ℝ) : ℂ) * χ n
          * ((psi (tOf δ r) (n / δ) : ℝ) : ℂ) else 0 := by
    intro δ hδ
    rw [pointMass_convolution (χ δ) _ hn]
    by_cases h : δ ∣ n
    · rw [if_pos h, if_pos h]
      have hmul : χ (δ : ℕ) * χ ((n / δ : ℕ)) = χ n := by
        rw [← map_mul, ← Nat.cast_mul, Nat.mul_div_cancel' h]
      rw [← hmul]
      ring
    · rw [if_neg h, if_neg h, mul_zero]
  rw [Finset.sum_congr rfl hstep]
  have hre : (bvA z1 z2 n * psi r n : ℝ)
      = ∑ δ ∈ n.divisors, bvLam z1 z2 δ * fmp (Nat.gcd r δ) * psi (tOf δ r) (n / δ) := by
    rw [bvA, Finset.sum_mul]
    refine Finset.sum_congr rfl fun δ hδ => ?_
    have hdvd := (Nat.mem_divisors.mp hδ).1
    have hδ0 : δ ≠ 0 := by
      rintro rfl
      exact hn (Nat.eq_zero_of_zero_dvd hdvd)
    have hm0 : n / δ ≠ 0 := by
      have := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdvd) (Nat.pos_of_ne_zero hδ0)
      omega
    have hsplit : psi r n = fmp (Nat.gcd r δ) * psi (tOf δ r) (n / δ) := by
      conv_lhs => rw [show n = δ * (n / δ) from (Nat.mul_div_cancel' hdvd).symm]
      exact psi_mul_split hr hδ0 hm0
    rw [hsplit]
    ring
  have hLHS : ((bvA z1 z2 n * psi r n : ℝ) : ℂ) * χ n
      = ∑ δ ∈ n.divisors, ((bvLam z1 z2 δ * fmp (Nat.gcd r δ) : ℝ) : ℂ) * χ n
          * ((psi (tOf δ r) (n / δ) : ℝ) : ℂ) := by
    rw [hre]
    push_cast
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun δ _ => by ring
  rw [hLHS]
  have htail : ∀ δ ∈ n.divisors, δ ∉ n.divisors ∩ Finset.Icc 1 ⌊z2⌋₊ →
      ((bvLam z1 z2 δ * fmp (Nat.gcd r δ) : ℝ) : ℂ) * χ n
        * ((psi (tOf δ r) (n / δ) : ℝ) : ℂ) = 0 := by
    intro δ hδ hδ'
    have hδ1 : 1 ≤ δ := Nat.pos_of_mem_divisors hδ
    have hgt : ⌊z2⌋₊ < δ := by
      by_contra hle
      exact hδ' (Finset.mem_inter.mpr ⟨hδ, Finset.mem_Icc.mpr ⟨hδ1, by omega⟩⟩)
    have hz2δ : z2 ≤ (δ : ℝ) := le_of_lt ((Nat.floor_lt hz2).mp hgt)
    rw [bvLam_eq_zero hz1 hz12 hz2δ]
    simp
  have hleft : ∑ δ ∈ n.divisors, ((bvLam z1 z2 δ * fmp (Nat.gcd r δ) : ℝ) : ℂ) * χ n
      * ((psi (tOf δ r) (n / δ) : ℝ) : ℂ)
    = ∑ δ ∈ n.divisors ∩ Finset.Icc 1 ⌊z2⌋₊,
        ((bvLam z1 z2 δ * fmp (Nat.gcd r δ) : ℝ) : ℂ) * χ n
          * ((psi (tOf δ r) (n / δ) : ℝ) : ℂ) :=
    (Finset.sum_subset Finset.inter_subset_left htail).symm
  have hright : ∑ δ ∈ Finset.Icc 1 ⌊z2⌋₊,
      (if δ ∣ n then ((bvLam z1 z2 δ * fmp (Nat.gcd r δ) : ℝ) : ℂ) * χ n
        * ((psi (tOf δ r) (n / δ) : ℝ) : ℂ) else 0)
    = ∑ δ ∈ n.divisors ∩ Finset.Icc 1 ⌊z2⌋₊,
        ((bvLam z1 z2 δ * fmp (Nat.gcd r δ) : ℝ) : ℂ) * χ n
          * ((psi (tOf δ r) (n / δ) : ℝ) : ℂ) := by
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun δ _ => rfl
    ext δ
    simp only [Finset.mem_filter, Finset.mem_inter, Finset.mem_Icc, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨⟨h3, hn⟩, h1, h2⟩
    · rintro ⟨⟨h1, -⟩, h2, h3⟩
      exact ⟨⟨h2, h3⟩, h1⟩
  rw [hleft, hright]
theorem LSeries_bvA_psi_eq_LFunction_mul_Mr {r : ℕ} (hr : Squarefree r) {z1 z2 : ℝ}
    (hz1 : 0 < z1) (hz12 : z1 ≤ z2) (χ : DirichletCharacter ℂ N) {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n => ((bvA z1 z2 n * psi r n : ℝ) : ℂ) * χ n) s
      = χ.LFunction s * Mr χ z1 z2 r s := by
  classical
  have hterm : ∀ n : ℕ,
      LSeries.term (fun n => ((bvA z1 z2 n * psi r n : ℝ) : ℂ) * χ n) s n
        = ∑ δ ∈ Finset.Icc 1 ⌊z2⌋₊, ((bvLam z1 z2 δ * fmp (Nat.gcd r δ) : ℝ) : ℂ)
            * LSeries.term (LSeries.convolution (fun m => if m = δ then χ δ else 0)
                (fun k => χ k * ((psi (tOf δ r) k : ℝ) : ℂ))) s n := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · rw [LSeries.term_of_ne_zero hn, bvA_psi_char_eq_sum hr hz1 hz12 χ hn, Finset.sum_div]
      refine Finset.sum_congr rfl fun δ _ => ?_
      rw [LSeries.term_of_ne_zero hn, mul_div_assoc]
  have hsummand : ∀ δ ∈ Finset.Icc 1 ⌊z2⌋₊,
      Summable (fun n => ((bvLam z1 z2 δ * fmp (Nat.gcd r δ) : ℝ) : ℂ)
        * LSeries.term (LSeries.convolution (fun m => if m = δ then χ δ else 0)
            (fun k => χ k * ((psi (tOf δ r) k : ℝ) : ℂ))) s n) := by
    intro δ _
    exact ((LSeriesSummable_pointMass δ (χ δ) s).convolution
      (LSeriesSummable_char_psi (tOf_ne_zero δ r) χ hs)).mul_left _
  rw [LSeries, tsum_congr hterm, Summable.tsum_finsetSum hsummand]
  have hpiece : ∀ δ ∈ Finset.Icc 1 ⌊z2⌋₊,
      (∑' n, ((bvLam z1 z2 δ * fmp (Nat.gcd r δ) : ℝ) : ℂ)
        * LSeries.term (LSeries.convolution (fun m => if m = δ then χ δ else 0)
            (fun k => χ k * ((psi (tOf δ r) k : ℝ) : ℂ))) s n)
      = ((bvLam z1 z2 δ * fmp (Nat.gcd r δ) : ℝ) : ℂ)
          * (χ δ * (δ : ℂ) ^ (-s) * (eulerT χ s (tOf δ r) * χ.LFunction s)) := by
    intro δ hδ
    have hδ0 : δ ≠ 0 := by
      have := (Finset.mem_Icc.mp hδ).1
      omega
    rw [tsum_mul_left]
    congr 1
    calc ∑' n, LSeries.term (LSeries.convolution (fun m => if m = δ then χ δ else 0)
            (fun k => χ k * ((psi (tOf δ r) k : ℝ) : ℂ))) s n
        = LSeries (LSeries.convolution (fun m => if m = δ then χ δ else 0)
            (fun k => χ k * ((psi (tOf δ r) k : ℝ) : ℂ))) s := rfl
      _ = LSeries (fun m => if m = δ then χ δ else 0) s
            * LSeries (fun k => χ k * ((psi (tOf δ r) k : ℝ) : ℂ)) s :=
          LSeries_convolution' (LSeriesSummable_pointMass δ (χ δ) s)
            (LSeriesSummable_char_psi (tOf_ne_zero δ r) χ hs)
      _ = χ δ * (δ : ℂ) ^ (-s) * (eulerT χ s (tOf δ r) * χ.LFunction s) := by
          rw [LSeries_pointMass hδ0 (χ δ) s, LSeries_char_psi_eq (squarefree_tOf δ r) χ hs]
  rw [Finset.sum_congr rfl hpiece, Mr, Finset.mul_sum]
  exact Finset.sum_congr rfl fun δ _ => by ring
omit [NeZero N] in
lemma norm_eulerT_le (χ : DirichletCharacter ℂ N) {s : ℂ} (hs : 0 ≤ s.re) (t : ℕ) :
    ‖eulerT χ s t‖ ≤ ∏ p ∈ t.primeFactors, ((p : ℝ) + 1) := by
  rw [eulerT]
  refine (Finset.norm_prod_le _ _).trans
    (Finset.prod_le_prod (fun p _ => norm_nonneg _) fun p hp => ?_)
  have hp' := Nat.prime_of_mem_primeFactors hp
  have hfactor : ‖((fmp p - 1 : ℝ) : ℂ) * χ p * (p : ℂ) ^ (-s)‖ ≤ (p : ℝ) := by
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have h1 : |fmp p - 1| = (p : ℝ) := by
      rw [fmp_prime hp', show -((p : ℝ) - 1) - 1 = -(p : ℝ) from by ring, abs_neg,
        abs_of_nonneg (by positivity)]
    have h2 : ‖χ (p : ZMod N)‖ ≤ 1 := χ.norm_le_one _
    have h3 : ‖((p : ℕ) : ℂ) ^ (-s)‖ ≤ 1 := by
      rw [Complex.norm_natCast_cpow_of_pos hp'.pos]
      refine Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hp'.one_lt.le) ?_
      simp [hs]
    rw [h1]
    calc (p : ℝ) * ‖χ (p : ZMod N)‖ * ‖((p : ℕ) : ℂ) ^ (-s)‖
        ≤ (p : ℝ) * 1 * 1 := by gcongr
      _ = (p : ℝ) := by ring
  calc ‖1 + ((fmp p - 1 : ℝ) : ℂ) * χ p * (p : ℂ) ^ (-s)‖
      ≤ ‖(1 : ℂ)‖ + ‖((fmp p - 1 : ℝ) : ℂ) * χ p * (p : ℂ) ^ (-s)‖ := norm_add_le _ _
    _ ≤ 1 + (p : ℝ) := by rw [norm_one]; linarith
    _ = (p : ℝ) + 1 := by ring
lemma prod_primeFactors_add_one_le {r : ℕ} (hr : Squarefree r) :
    ∏ p ∈ r.primeFactors, ((p : ℝ) + 1) ≤ (r : ℝ) ^ 2 := by
  have h4 : ∏ p ∈ r.primeFactors, (p : ℝ) = (r : ℝ) := by
    rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hr]
  calc ∏ p ∈ r.primeFactors, ((p : ℝ) + 1)
      ≤ ∏ p ∈ r.primeFactors, (2 * (p : ℝ)) := by
        refine Finset.prod_le_prod (fun p _ => by positivity) fun p hp => ?_
        have h : (1 : ℝ) ≤ (p : ℝ) := by
          exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt.le
        linarith
    _ = (∏ p ∈ r.primeFactors, (2 : ℝ)) * ∏ p ∈ r.primeFactors, (p : ℝ) :=
        Finset.prod_mul_distrib
    _ ≤ (∏ p ∈ r.primeFactors, (p : ℝ)) * ∏ p ∈ r.primeFactors, (p : ℝ) := by
        refine mul_le_mul_of_nonneg_right
          (Finset.prod_le_prod (fun p _ => by norm_num) fun p hp => ?_)
          (Finset.prod_nonneg fun p _ => by positivity)
        exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    _ = (r : ℝ) ^ 2 := by rw [h4]; ring
omit [NeZero N] in
theorem norm_Mr_le {r : ℕ} (hr : Squarefree r) {z1 z2 : ℝ} (hz1 : 0 < z1) (hz12 : z1 < z2)
    (χ : DirichletCharacter ℂ N) {s : ℂ} (hs : 0 ≤ s.re) :
    ‖Mr χ z1 z2 r s‖ ≤ z2 * (r : ℝ) ^ 3 := by
  have hr1 : 1 ≤ r := Nat.one_le_iff_ne_zero.mpr hr.ne_zero
  have hrR : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
  have hz2 : 0 ≤ z2 := by linarith
  have hterm : ∀ δ ∈ Finset.Icc 1 ⌊z2⌋₊,
      ‖((bvLam z1 z2 δ * fmp (Nat.gcd r δ) : ℝ) : ℂ) * χ δ * (δ : ℂ) ^ (-s)
          * eulerT χ s (tOf δ r)‖ ≤ (r : ℝ) ^ 3 := by
    intro δ hδ
    have hδ1 : 1 ≤ δ := (Finset.mem_Icc.mp hδ).1
    have h1 : ‖((bvLam z1 z2 δ * fmp (Nat.gcd r δ) : ℝ) : ℂ)‖ ≤ (r : ℝ) := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_mul]
      calc |bvLam z1 z2 δ| * |fmp (Nat.gcd r δ)| ≤ 1 * (r : ℝ) :=
            mul_le_mul (abs_bvLam_le_one hz1 hz12 δ) (abs_psi_le hr.ne_zero δ)
              (abs_nonneg _) one_pos.le
        _ = (r : ℝ) := one_mul _
    have h2 : ‖χ ((δ : ℕ) : ZMod N)‖ ≤ 1 := χ.norm_le_one _
    have h3 : ‖((δ : ℕ) : ℂ) ^ (-s)‖ ≤ 1 := by
      rw [Complex.norm_natCast_cpow_of_pos (by omega)]
      exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hδ1) (by simp [hs])
    have h4 : ‖eulerT χ s (tOf δ r)‖ ≤ (r : ℝ) ^ 2 := by
      refine (norm_eulerT_le χ hs _).trans (le_trans ?_ (prod_primeFactors_add_one_le hr))
      have hsubset : (tOf δ r).primeFactors ⊆ r.primeFactors := by
        rw [tOf_primeFactors]
        exact Finset.filter_subset _ _
      have hone : (1 : ℝ) ≤ ∏ p ∈ r.primeFactors \ (tOf δ r).primeFactors, ((p : ℝ) + 1) := by
        calc (1 : ℝ) = ∏ _p ∈ r.primeFactors \ (tOf δ r).primeFactors, (1 : ℝ) :=
              Finset.prod_const_one.symm
          _ ≤ ∏ p ∈ r.primeFactors \ (tOf δ r).primeFactors, ((p : ℝ) + 1) := by
              refine Finset.prod_le_prod (fun p _ => zero_le_one) fun p hp => ?_
              have h : (1 : ℝ) ≤ (p : ℝ) := by
                exact_mod_cast
                  (Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hp).1).one_lt.le
              linarith
      calc ∏ p ∈ (tOf δ r).primeFactors, ((p : ℝ) + 1)
          ≤ (∏ p ∈ r.primeFactors \ (tOf δ r).primeFactors, ((p : ℝ) + 1))
            * ∏ p ∈ (tOf δ r).primeFactors, ((p : ℝ) + 1) :=
            le_mul_of_one_le_left (Finset.prod_nonneg fun p _ => by positivity) hone
        _ = ∏ p ∈ r.primeFactors, ((p : ℝ) + 1) := Finset.prod_sdiff hsubset
    rw [norm_mul, norm_mul, norm_mul]
    calc ‖((bvLam z1 z2 δ * fmp (Nat.gcd r δ) : ℝ) : ℂ)‖ * ‖χ ((δ : ℕ) : ZMod N)‖
          * ‖((δ : ℕ) : ℂ) ^ (-s)‖ * ‖eulerT χ s (tOf δ r)‖
        ≤ (r : ℝ) * 1 * 1 * (r : ℝ) ^ 2 := by
          refine mul_le_mul (mul_le_mul (mul_le_mul h1 h2 (norm_nonneg _) (by linarith))
            h3 (norm_nonneg _) (by positivity)) h4 (norm_nonneg _) (by positivity)
      _ = (r : ℝ) ^ 3 := by ring
  calc ‖Mr χ z1 z2 r s‖
      ≤ ∑ δ ∈ Finset.Icc 1 ⌊z2⌋₊,
          ‖((bvLam z1 z2 δ * fmp (Nat.gcd r δ) : ℝ) : ℂ) * χ δ * (δ : ℂ) ^ (-s)
            * eulerT χ s (tOf δ r)‖ := norm_sum_le _ _
    _ ≤ ∑ _δ ∈ Finset.Icc 1 ⌊z2⌋₊, (r : ℝ) ^ 3 := Finset.sum_le_sum hterm
    _ = (⌊z2⌋₊ : ℝ) * (r : ℝ) ^ 3 := by
        rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
        norm_num
    _ ≤ z2 * (r : ℝ) ^ 3 := by
        refine mul_le_mul_of_nonneg_right (Nat.floor_le hz2) (by positivity)
lemma sum_Icc_inv_le (K : ℕ) :
    ∑ k ∈ Finset.Icc 1 K, ((k : ℝ))⁻¹ ≤ 1 + Real.log K := by
  have h1 : ∑ k ∈ Finset.Icc 1 K, ((k : ℝ))⁻¹ = ((harmonic K : ℚ) : ℝ) := by
    induction K with
    | zero => simp [harmonic_zero]
    | succ n ih =>
        rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1), ih, harmonic_succ]
        push_cast
        ring
  rw [h1]
  exact harmonic_le_one_add_log K
lemma sum_inv_multiples_le {r M : ℕ} (hr : 1 ≤ r) {z2 : ℝ} (hM : (M : ℝ) ≤ z2)
    (hz2 : 1 ≤ z2) :
    ∑ δ ∈ (Finset.Icc 1 M).filter (fun δ => r ∣ δ), ((δ : ℝ))⁻¹
      ≤ (r : ℝ)⁻¹ * (1 + Real.log z2) := by
  classical
  have hr0 : r ≠ 0 := by omega
  have hreindex : ∑ δ ∈ (Finset.Icc 1 M).filter (fun δ => r ∣ δ), ((δ : ℝ))⁻¹
      = ∑ k ∈ Finset.Icc 1 (M / r), ((r * k : ℕ) : ℝ)⁻¹ := by
    refine Finset.sum_nbij' (i := fun δ => δ / r) (j := fun k => r * k) ?_ ?_ ?_ ?_ ?_
    · intro δ hδ
      obtain ⟨hδI, hdvd⟩ := Finset.mem_filter.mp hδ
      obtain ⟨hδ1, hδM⟩ := Finset.mem_Icc.mp hδI
      refine Finset.mem_Icc.mpr ⟨?_, Nat.div_le_div_right hδM⟩
      rw [Nat.one_le_div_iff (by omega)]
      exact Nat.le_of_dvd (by omega) hdvd
    · intro k hk
      obtain ⟨hk1, hkM⟩ := Finset.mem_Icc.mp hk
      have hkr : k * r ≤ M := (Nat.le_div_iff_mul_le (by omega : 0 < r)).mp hkM
      have hrk : r * k ≤ M := by rwa [Nat.mul_comm r k]
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, hrk⟩, dvd_mul_right r k⟩
      exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
    · intro δ hδ
      exact Nat.mul_div_cancel' (Finset.mem_filter.mp hδ).2
    · intro k _
      exact Nat.mul_div_cancel_left k (by omega)
    · intro δ hδ
      rw [Nat.mul_div_cancel' (Finset.mem_filter.mp hδ).2]
  rw [hreindex]
  have hsplit : ∑ k ∈ Finset.Icc 1 (M / r), ((r * k : ℕ) : ℝ)⁻¹
      = (r : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 (M / r), ((k : ℝ))⁻¹ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    push_cast
    rw [mul_inv]
  rw [hsplit]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (sum_Icc_inv_le (M / r)).trans ?_
  have hlog : Real.log (M / r : ℕ) ≤ Real.log z2 := by
    rcases Nat.eq_zero_or_pos (M / r) with h0 | hpos
    · rw [h0]
      simp only [Nat.cast_zero, Real.log_zero]
      exact Real.log_nonneg hz2
    · refine Real.log_le_log (by exact_mod_cast hpos) ?_
      calc ((M / r : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast Nat.div_le_self M r
        _ ≤ z2 := hM
  linarith
omit [NeZero N] in
theorem norm_Mr_one_principal_le {r : ℕ} (hr : Squarefree r) (hrN : r.Coprime N)
    {z1 z2 : ℝ} (hz1 : 0 < z1) (hz12 : z1 < z2) (hz2 : 1 ≤ z2) :
    ‖Mr (1 : DirichletCharacter ℂ N) z1 z2 r 1‖
      ≤ ((r.totient : ℝ) / r) * (1 + Real.log z2) := by
  classical
  have hr1 : 1 ≤ r := Nat.one_le_iff_ne_zero.mpr hr.ne_zero
  have hrR : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
  have heuler0 : ∀ δ : ℕ, ¬ r ∣ δ →
      eulerT (1 : DirichletCharacter ℂ N) 1 (tOf δ r) = 0 := by
    intro δ hnd
    have hex : ∃ p ∈ r.primeFactors, ¬ p ∣ δ := by
      by_contra hcon
      push Not at hcon
      apply hnd
      calc r = ∏ p ∈ r.primeFactors, p := (Nat.prod_primeFactors_of_squarefree hr).symm
        _ ∣ δ := Finset.prod_primes_dvd δ
            (fun p hp => (Nat.prime_of_mem_primeFactors hp).prime) hcon
    obtain ⟨p, hpr, hpδ⟩ := hex
    have hp' := Nat.prime_of_mem_primeFactors hpr
    refine Finset.prod_eq_zero (i := p) ?_ ?_
    · rw [tOf_primeFactors, Finset.mem_filter]
      exact ⟨hpr, hpδ⟩
    · have hpN : IsUnit ((p : ℕ) : ZMod N) := by
        rw [ZMod.isUnit_iff_coprime]
        exact Nat.Coprime.coprime_dvd_left (Nat.dvd_of_mem_primeFactors hpr) hrN
      rw [MulChar.one_apply hpN, fmp_prime hp',
        show ((-((p : ℝ) - 1) - 1 : ℝ) : ℂ) = -((p : ℕ) : ℂ) from by push_cast; ring]
      have hp0 : ((p : ℕ) : ℂ) ≠ 0 := by exact_mod_cast hp'.ne_zero
      rw [Complex.cpow_neg_one]
      field_simp
      norm_num
  have htOf_one : ∀ δ : ℕ, r ∣ δ → tOf δ r = 1 := by
    intro δ hdvd
    rw [tOf]
    have hempty : r.primeFactors.filter (fun p => ¬ p ∣ δ) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro p hp
      simp only [not_not]
      exact (Nat.dvd_of_mem_primeFactors hp).trans hdvd
    rw [hempty, Finset.prod_empty]
  have hterm : ∀ δ ∈ Finset.Icc 1 ⌊z2⌋₊,
      ‖((bvLam z1 z2 δ * fmp (Nat.gcd r δ) : ℝ) : ℂ) * (1 : DirichletCharacter ℂ N) δ
          * (δ : ℂ) ^ (-(1 : ℂ)) * eulerT (1 : DirichletCharacter ℂ N) 1 (tOf δ r)‖
        ≤ if r ∣ δ then (r.totient : ℝ) * ((δ : ℝ))⁻¹ else 0 := by
    intro δ hδ
    have hδ1 : 1 ≤ δ := (Finset.mem_Icc.mp hδ).1
    by_cases h : r ∣ δ
    · rw [if_pos h, htOf_one δ h,
        show eulerT (1 : DirichletCharacter ℂ N) 1 1 = 1 from by simp [eulerT], mul_one,
        Nat.gcd_eq_left h, norm_mul, norm_mul]
      have h1 : ‖((bvLam z1 z2 δ * fmp r : ℝ) : ℂ)‖ ≤ (r.totient : ℝ) := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_mul]
        calc |bvLam z1 z2 δ| * |fmp r| ≤ 1 * (r.totient : ℝ) :=
              mul_le_mul (abs_bvLam_le_one hz1 hz12 δ) (abs_fmp_le_totient r)
                (abs_nonneg _) one_pos.le
          _ = (r.totient : ℝ) := one_mul _
      have h2 : ‖(1 : DirichletCharacter ℂ N) ((δ : ℕ) : ZMod N)‖ ≤ 1 :=
        (1 : DirichletCharacter ℂ N).norm_le_one _
      have h3 : ‖((δ : ℕ) : ℂ) ^ (-(1 : ℂ))‖ = ((δ : ℝ))⁻¹ := by
        rw [Complex.norm_natCast_cpow_of_pos (by omega)]
        norm_num [Real.rpow_neg_one]
      rw [h3]
      calc ‖((bvLam z1 z2 δ * fmp r : ℝ) : ℂ)‖ * ‖(1 : DirichletCharacter ℂ N) ((δ:ℕ) : ZMod N)‖
            * ((δ : ℝ))⁻¹
          ≤ (r.totient : ℝ) * 1 * ((δ : ℝ))⁻¹ := by
            refine mul_le_mul_of_nonneg_right
              (mul_le_mul h1 h2 (norm_nonneg _) (by positivity)) (by positivity)
        _ = (r.totient : ℝ) * ((δ : ℝ))⁻¹ := by ring
    · rw [if_neg h, heuler0 δ h, mul_zero, norm_zero]
  calc ‖Mr (1 : DirichletCharacter ℂ N) z1 z2 r 1‖
      ≤ ∑ δ ∈ Finset.Icc 1 ⌊z2⌋₊,
          ‖((bvLam z1 z2 δ * fmp (Nat.gcd r δ) : ℝ) : ℂ) * (1 : DirichletCharacter ℂ N) δ
            * (δ : ℂ) ^ (-(1 : ℂ)) * eulerT (1 : DirichletCharacter ℂ N) 1 (tOf δ r)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ δ ∈ Finset.Icc 1 ⌊z2⌋₊, (if r ∣ δ then (r.totient : ℝ) * ((δ : ℝ))⁻¹ else 0) :=
        Finset.sum_le_sum hterm
    _ = (r.totient : ℝ) * ∑ δ ∈ (Finset.Icc 1 ⌊z2⌋₊).filter (fun δ => r ∣ δ), ((δ : ℝ))⁻¹ := by
        rw [← Finset.sum_filter, Finset.mul_sum]
    _ ≤ (r.totient : ℝ) * ((r : ℝ)⁻¹ * (1 + Real.log z2)) := by
        refine mul_le_mul_of_nonneg_left
          (sum_inv_multiples_le hr1 (Nat.floor_le (by linarith)) hz2) (by positivity)
    _ = ((r.totient : ℝ) / r) * (1 + Real.log z2) := by ring
omit [NeZero N] in
theorem sum_inv_mul_norm_Mr_one_le {z1 z2 : ℝ} (R : ℝ)
    (hz1 : 0 < z1) (hz12 : z1 < z2) (hz2 : 1 ≤ z2) :
    ∑ r ∈ Rset N R, (r : ℝ)⁻¹ * ‖Mr (1 : DirichletCharacter ℂ N) z1 z2 r 1‖
      ≤ (∑ r ∈ Rset N R, (r.totient : ℝ) / (r : ℝ) ^ 2) * (1 + Real.log z2) := by
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun r hrs => ?_
  obtain ⟨⟨hr1, -⟩, hrsf, hrcop⟩ := mem_Rset.mp hrs
  have hrR : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr1
  calc (r : ℝ)⁻¹ * ‖Mr (1 : DirichletCharacter ℂ N) z1 z2 r 1‖
      ≤ (r : ℝ)⁻¹ * (((r.totient : ℝ) / r) * (1 + Real.log z2)) :=
        mul_le_mul_of_nonneg_left (norm_Mr_one_principal_le hrsf hrcop hz1 hz12 hz2)
          (by positivity)
    _ = (r.totient : ℝ) / (r : ℝ) ^ 2 * (1 + Real.log z2) := by
        field_simp
end LSeriesFactorisation
noncomputable def Fdet {N : ℕ} (χ : DirichletCharacter ℂ N) (z1 z2 R X : ℝ) (ρ : ℂ) : ℂ :=
  ∑' n : ℕ, if z1 < (n : ℝ) then
    ((bvA z1 z2 n * Pfun N R n * Real.exp (-(n : ℝ) / X) : ℝ) : ℂ) * χ n * (n : ℂ) ^ (-ρ)
  else 0
lemma abs_bvA_le {z1 z2 : ℝ} (hz1 : 0 < z1) (hz12 : z1 < z2) (n : ℕ) :
    |bvA z1 z2 n| ≤ (n : ℝ) := by
  calc |bvA z1 z2 n| ≤ ∑ δ ∈ n.divisors, |bvLam z1 z2 δ| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _δ ∈ n.divisors, 1 :=
        Finset.sum_le_sum fun δ _ => abs_bvLam_le_one hz1 hz12 δ
    _ = (n.divisors.card : ℝ) := by simp
    _ ≤ (n : ℝ) := by
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · simp
        · have hsub : n.divisors ⊆ Finset.Icc 1 n := fun d hd =>
            Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd,
              Nat.le_of_dvd hn (Nat.mem_divisors.mp hd).1⟩
          have hcard := Finset.card_le_card hsub
          rw [Nat.card_Icc, Nat.add_sub_cancel] at hcard
          exact_mod_cast hcard
set_option maxHeartbeats 4000000 in
lemma summable_fdetTerm {N : ℕ} (χ : DirichletCharacter ℂ N) {z1 z2 R X : ℝ}
    (hz1 : 0 < z1) (hz12 : z1 < z2) (hX : 0 < X) {ρ : ℂ} (hρ : 0 ≤ ρ.re) :
    Summable (fun n : ℕ => if z1 < (n : ℝ) then
      ((bvA z1 z2 n * Pfun N R n * Real.exp (-(n : ℝ) / X) : ℝ) : ℂ) * χ n * (n : ℂ) ^ (-ρ)
    else 0) := by
  have hq1 : |Real.exp (-1 / X)| < 1 := by
    rw [abs_of_pos (Real.exp_pos _), Real.exp_lt_one_iff, neg_div]
    have h0 : (0 : ℝ) < 1 / X := one_div_pos.mpr hX
    linarith
  have hsum : Summable (fun n : ℕ => (⌊R⌋₊ : ℝ) * ((n : ℝ) ^ (1 : ℕ)
      * Real.exp (-1 / X) ^ n)) :=
    (summable_pow_mul_geometric_of_norm_lt_one 1 (by rwa [Real.norm_eq_abs])).mul_left _
  refine Summable.of_norm_bounded hsum ?_
  intro n
  by_cases h : z1 < (n : ℝ)
  · rw [if_pos h]
    have hn1 : 1 ≤ n := by
      rcases Nat.eq_zero_or_pos n with rfl | h1
      · rw [Nat.cast_zero] at h
        linarith
      · exact h1
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have h1 : |bvA z1 z2 n * Pfun N R n * Real.exp (-(n : ℝ) / X)|
        ≤ (n : ℝ) * (⌊R⌋₊ : ℝ) * Real.exp (-1 / X) ^ n := by
      rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
      have hexp : Real.exp (-(n : ℝ) / X) = Real.exp (-1 / X) ^ n := by
        rw [← Real.exp_nat_mul]
        congr 1
        field_simp
      rw [hexp]
      refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (Real.exp_pos _).le n)
      exact mul_le_mul (abs_bvA_le hz1 hz12 n) (abs_Pfun_le N R n) (abs_nonneg _)
        (Nat.cast_nonneg n)
    have h2 : ‖χ ((n : ℕ) : ZMod N)‖ ≤ 1 := χ.norm_le_one _
    have h3 : ‖((n : ℕ) : ℂ) ^ (-ρ)‖ ≤ 1 := by
      rw [Complex.norm_natCast_cpow_of_pos (by omega)]
      exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn1) (by simp [hρ])
    calc |bvA z1 z2 n * Pfun N R n * Real.exp (-(n : ℝ) / X)| * ‖χ ((n : ℕ) : ZMod N)‖
          * ‖((n : ℕ) : ℂ) ^ (-ρ)‖
        ≤ ((n : ℝ) * (⌊R⌋₊ : ℝ) * Real.exp (-1 / X) ^ n) * 1 * 1 := by
          have hb0 : (0 : ℝ) ≤ (n : ℝ) * (⌊R⌋₊ : ℝ) * Real.exp (-1 / X) ^ n :=
            mul_nonneg (mul_nonneg (Nat.cast_nonneg n) (Nat.cast_nonneg _))
              (pow_nonneg (Real.exp_pos _).le n)
          exact mul_le_mul (mul_le_mul h1 h2 (norm_nonneg _) hb0) h3 (norm_nonneg _)
            (mul_nonneg hb0 zero_le_one)
      _ = (⌊R⌋₊ : ℝ) * ((n : ℝ) ^ (1 : ℕ) * Real.exp (-1 / X) ^ n) := by ring
  · rw [if_neg h, norm_zero]
    exact mul_nonneg (Nat.cast_nonneg _)
      (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (pow_nonneg (Real.exp_pos _).le _))
open scoped Classical in
noncomputable def Epole {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    (z1 z2 R X : ℝ) (ρ : ℂ) : ℂ :=
  if χ = 1 then
    Complex.Gamma (1 - ρ) * (X : ℂ) ^ ((1 : ℂ) - ρ) * ((N.totient : ℂ) / N)
      * ∑ r ∈ Rset N R, ((r : ℂ))⁻¹ * Mr χ z1 z2 r 1
  else 0
lemma Epole_eq_zero {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1)
    (z1 z2 R X : ℝ) (ρ : ℂ) : Epole χ z1 z2 R X ρ = 0 := by
  rw [Epole, if_neg hχ]
def DetectionEstimate {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    (z1 z2 R X : ℝ) (ρ : ℂ) : Prop :=
  ‖Fdet χ z1 z2 R X ρ + ((Real.exp (-1 / X) * P1 N R : ℝ) : ℂ)
      - Epole χ z1 z2 R X ρ‖ ≤ P1 N R / 8
end Detector
end Carmichael
end
section
namespace Carmichael
open Complex Finset Filter Set
open scoped Real Topology
section RealLemmas
lemma exp_abs_le_two_mul_cosh (x : ℝ) : Real.exp |x| ≤ 2 * Real.cosh x := by
  rcases abs_cases x with ⟨h, _⟩ | ⟨h, _⟩ <;>
    rw [h, Real.cosh_eq] <;>
    [linarith [(Real.exp_pos (-x)).le]; linarith [(Real.exp_pos x).le]]
lemma norm_sin_le_exp (z : ℂ) : ‖Complex.sin z‖ ≤ Real.exp |z.im| := by
  rw [Complex.sin_eq]
  calc ‖Complex.sin z.re * Complex.cosh z.im + Complex.cos z.re * Complex.sinh z.im * I‖
      ≤ ‖Complex.sin z.re * Complex.cosh z.im‖ +
        ‖Complex.cos z.re * Complex.sinh z.im * I‖ := norm_add_le _ _
    _ = ‖((Real.sin z.re * Real.cosh z.im : ℝ) : ℂ)‖ +
        ‖((Real.cos z.re * Real.sinh z.im : ℝ) : ℂ) * I‖ := by
        rw [← Complex.ofReal_sin, ← Complex.ofReal_cosh, ← Complex.ofReal_cos,
          ← Complex.ofReal_sinh, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
    _ = |Real.sin z.re * Real.cosh z.im| + |Real.cos z.re * Real.sinh z.im| := by
        rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs]
    _ = |Real.sin z.re| * |Real.cosh z.im| + |Real.cos z.re| * |Real.sinh z.im| := by
        rw [abs_mul, abs_mul]
    _ ≤ 1 * Real.cosh |z.im| + 1 * Real.sinh |z.im| := by
        rw [abs_of_pos (Real.cosh_pos _)]
        gcongr
        · exact Real.abs_sin_le_one _
        · rw [Real.cosh_abs]
        · exact Real.abs_cos_le_one _
        · rw [Real.abs_sinh]
    _ = Real.exp |z.im| := by rw [one_mul, one_mul, Real.cosh_add_sinh]
lemma norm_Gamma_le_Gamma_re {z : ℂ} (hz : 0 < z.re) :
    ‖Complex.Gamma z‖ ≤ Real.Gamma z.re := by
  rw [Complex.Gamma_eq_integral hz, Real.Gamma_eq_integral hz, Complex.GammaIntegral]
  refine (MeasureTheory.norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Real.abs_exp,
    Complex.norm_cpow_eq_rpow_re_of_pos hx, Complex.sub_re, Complex.one_re]
lemma Real_Gamma_le_two {x : ℝ} (h1 : 1 ≤ x) (h2 : x ≤ 2) : Real.Gamma x ≤ 2 := by
  have hint1 : MeasureTheory.IntegrableOn
      (fun t : ℝ => Real.exp (-t) * t ^ ((1:ℝ) - 1)) (Ioi 0) :=
    Real.GammaIntegral_convergent one_pos
  have hint2 : MeasureTheory.IntegrableOn
      (fun t : ℝ => Real.exp (-t) * t ^ ((2:ℝ) - 1)) (Ioi 0) :=
    Real.GammaIntegral_convergent two_pos
  have hx0 : 0 < x := by linarith
  rw [Real.Gamma_eq_integral hx0]
  have step : ∫ t in Ioi (0:ℝ), Real.exp (-t) * t ^ (x - 1) ≤
      ∫ t in Ioi (0:ℝ), (Real.exp (-t) * t ^ ((1:ℝ) - 1) +
        Real.exp (-t) * t ^ ((2:ℝ) - 1)) := by
    refine MeasureTheory.setIntegral_mono_on (Real.GammaIntegral_convergent hx0)
      (hint1.add hint2) measurableSet_Ioi fun t ht => ?_
    have ht0 : (0:ℝ) < t := ht
    have hbound : t ^ (x - 1) ≤ t ^ ((1:ℝ) - 1) + t ^ ((2:ℝ) - 1) := by
      rcases le_or_gt t 1 with h | h
      · have : t ^ (x - 1) ≤ (1:ℝ) := Real.rpow_le_one ht0.le h (by linarith)
        have h0 : t ^ ((1:ℝ) - 1) = 1 := by norm_num
        have h1' : (0:ℝ) ≤ t ^ ((2:ℝ) - 1) := Real.rpow_nonneg ht0.le _
        linarith
      · have : t ^ (x - 1) ≤ t ^ ((2:ℝ) - 1) :=
          Real.rpow_le_rpow_of_exponent_le h.le (by linarith)
        have h1' : (0:ℝ) ≤ t ^ ((1:ℝ) - 1) := Real.rpow_nonneg ht0.le _
        linarith
    have := mul_le_mul_of_nonneg_left hbound (Real.exp_nonneg (-t))
    linarith [this]
  calc ∫ t in Ioi (0:ℝ), Real.exp (-t) * t ^ (x - 1)
      ≤ ∫ t in Ioi (0:ℝ), (Real.exp (-t) * t ^ ((1:ℝ) - 1) +
          Real.exp (-t) * t ^ ((2:ℝ) - 1)) := step
    _ = (∫ t in Ioi (0:ℝ), Real.exp (-t) * t ^ ((1:ℝ) - 1)) +
        ∫ t in Ioi (0:ℝ), Real.exp (-t) * t ^ ((2:ℝ) - 1) :=
      MeasureTheory.integral_add hint1 hint2
    _ = Real.Gamma 1 + Real.Gamma 2 := by
      rw [← Real.Gamma_eq_integral one_pos, ← Real.Gamma_eq_integral two_pos]
    _ = 2 := by rw [Real.Gamma_one, Real.Gamma_two]; norm_num
lemma Real_Gamma_le_four {x : ℝ} (h1 : 1/2 ≤ x) (h2 : x ≤ 3/2) : Real.Gamma x ≤ 4 := by
  rcases le_or_gt 1 x with h | h
  · linarith [Real_Gamma_le_two h (by linarith)]
  · have hx0 : 0 < x := by linarith
    have hΓ1 : Real.Gamma (x + 1) ≤ 2 := Real_Gamma_le_two (by linarith) (by linarith)
    have hΓ2 : Real.Gamma (x + 1) = x * Real.Gamma x := Real.Gamma_add_one hx0.ne'
    have hpos : 0 < Real.Gamma x := Real.Gamma_pos_of_pos hx0
    nlinarith
lemma rpow_mvt {σ : ℝ} (hσ : 0 < σ) {x : ℝ} (hx : 1 ≤ x) :
    σ * (x + 1) ^ (-σ - 1) ≤ x ^ (-σ) - (x + 1) ^ (-σ) := by
  have hx0 : (0:ℝ) < x := lt_of_lt_of_le one_pos hx
  have hderiv : ∀ y ∈ Ioo x (x + 1),
      HasDerivAt (fun y : ℝ => -(y ^ (-σ))) (σ * y ^ (-σ - 1)) y := by
    intro y hy
    have hy0 : y ≠ 0 := by nlinarith [hy.1]
    have h0 := (Real.hasDerivAt_rpow_const (p := -σ) (x := y) (Or.inl hy0)).neg
    rw [show -(-σ * y ^ (-σ - 1)) = σ * y ^ (-σ - 1) from by ring] at h0
    exact h0
  have hcont : ContinuousOn (fun y : ℝ => -(y ^ (-σ))) (Icc x (x + 1)) := by
    intro y hy
    have hy0 : y ≠ 0 := by nlinarith [hy.1]
    exact ((Real.hasDerivAt_rpow_const (p := -σ) (Or.inl hy0)).neg).continuousAt.continuousWithinAt
  obtain ⟨c, hc, hc'⟩ := exists_hasDerivAt_eq_slope (fun y : ℝ => -(y ^ (-σ)))
    (fun y => σ * y ^ (-σ - 1)) (by linarith : x < x + 1) hcont hderiv
  have hcx : 0 < c := lt_trans hx0 hc.1
  have hmono : (x + 1) ^ (-σ - 1) ≤ c ^ (-σ - 1) :=
    Real.rpow_le_rpow_of_nonpos hcx hc.2.le (by linarith)
  have heq : σ * c ^ (-σ - 1) = x ^ (-σ) - (x + 1) ^ (-σ) := by
    rw [hc']
    have : x + 1 - x = 1 := by ring
    rw [this, div_one]
    ring
  nlinarith [hmono, hσ.le]
private lemma sum_range_rpow_aux {σ : ℝ} (hσ : 0 < σ) (K : ℕ) :
    σ * ∑ k ∈ range (K + 2), (k : ℝ) ^ (-σ - 1) ≤ σ + 1 - ((K : ℝ) + 1) ^ (-σ) := by
  induction K with
  | zero =>
      have h0 : ((0:ℕ) : ℝ) ^ (-σ - 1) = 0 := by
        rw [Nat.cast_zero]; exact Real.zero_rpow (ne_of_lt (by linarith))
      have h1 : ((1:ℕ) : ℝ) ^ (-σ - 1) = 1 := by rw [Nat.cast_one]; exact Real.one_rpow _
      rw [show (0:ℕ) + 2 = 2 from rfl, Finset.sum_range_succ, Finset.sum_range_one, h0, h1]
      norm_num [Real.one_rpow]
  | succ K ih =>
      rw [show K + 1 + 2 = (K + 2) + 1 from rfl, Finset.sum_range_succ, mul_add]
      have hmvt := rpow_mvt hσ (x := (K : ℝ) + 1)
        (by have := Nat.cast_nonneg (α := ℝ) K; linarith)
      have hcast : ((K + 2 : ℕ) : ℝ) = ((K : ℝ) + 1) + 1 := by push_cast; ring
      have hcast2 : ((K + 1 : ℕ) : ℝ) = (K : ℝ) + 1 := by push_cast; ring
      rw [hcast, hcast2]
      linarith
lemma sum_range_rpow_le {σ : ℝ} (hσ : 0 < σ) (K : ℕ) :
    ∑ k ∈ range K, (k : ℝ) ^ (-σ - 1) ≤ 1 + 1 / σ := by
  have hmono : ∑ k ∈ range K, (k : ℝ) ^ (-σ - 1) ≤
      ∑ k ∈ range (K + 2), (k : ℝ) ^ (-σ - 1) := by
    have hsub : range K ⊆ range (K + 2) := fun x hx =>
      Finset.mem_range.mpr (by have := Finset.mem_range.mp hx; omega)
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub
      fun k _ _ => Real.rpow_nonneg (Nat.cast_nonneg k) _
  have haux := sum_range_rpow_aux hσ K
  have hpow : (0:ℝ) ≤ ((K : ℝ) + 1) ^ (-σ) := Real.rpow_nonneg (by positivity) _
  have h2 : σ * ∑ k ∈ range (K + 2), (k : ℝ) ^ (-σ - 1) ≤ σ + 1 := by linarith
  have h3 : σ * ∑ k ∈ range K, (k : ℝ) ^ (-σ - 1) ≤ σ + 1 :=
    le_trans (mul_le_mul_of_nonneg_left hmono hσ.le) h2
  have h4 : ∑ k ∈ range K, (k : ℝ) ^ (-σ - 1) ≤ (σ + 1) / σ :=
    (le_div_iff₀' hσ).mpr h3
  calc ∑ k ∈ range K, (k : ℝ) ^ (-σ - 1) ≤ (σ + 1) / σ := h4
    _ = 1 + 1 / σ := by rw [add_div, div_self hσ.ne']
lemma norm_cpow_sub_cpow_le {s : ℂ} (hs : 0 < s.re) {k : ℕ} (hk : 1 ≤ k) :
    ‖((k : ℕ) : ℂ) ^ (-s) - ((k + 1 : ℕ) : ℂ) ^ (-s)‖ ≤ ‖s‖ * (k : ℝ) ^ (-s.re - 1) := by
  have hk0 : (0:ℝ) < (k : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hk
  have hsne : -s ≠ 0 := by
    simp only [ne_eq, neg_eq_zero]
    intro h; rw [h] at hs; simp at hs
  have hIcc : Convex ℝ (Icc (k:ℝ) ((k:ℝ) + 1)) := convex_Icc _ _
  have hderiv : ∀ y ∈ Icc (k:ℝ) ((k:ℝ) + 1),
      HasDerivWithinAt (fun y : ℝ => ((y : ℝ) : ℂ) ^ (-s))
        ((-s) * ((y : ℝ) : ℂ) ^ (-s - 1)) (Icc (k:ℝ) ((k:ℝ) + 1)) y := by
    intro y hy
    have hy0 : y ≠ 0 := by have := hy.1; nlinarith
    exact (hasDerivAt_ofReal_cpow_const hy0 hsne).hasDerivWithinAt
  have hbound : ∀ y ∈ Icc (k:ℝ) ((k:ℝ) + 1),
      ‖(-s) * ((y : ℝ) : ℂ) ^ (-s - 1)‖ ≤ ‖s‖ * (k : ℝ) ^ (-s.re - 1) := by
    intro y hy
    have hy0 : (0:ℝ) < y := lt_of_lt_of_le hk0 hy.1
    rw [norm_mul, norm_neg, Complex.norm_cpow_eq_rpow_re_of_pos hy0]
    have hre : (-s - 1).re = -s.re - 1 := by simp
    rw [hre]
    gcongr ‖s‖ * ?_
    exact Real.rpow_le_rpow_of_nonpos hk0 hy.1 (by linarith)
  have hx : (k:ℝ) ∈ Icc (k:ℝ) ((k:ℝ) + 1) := ⟨le_refl _, by linarith⟩
  have hy : (k:ℝ) + 1 ∈ Icc (k:ℝ) ((k:ℝ) + 1) := ⟨by linarith, le_refl _⟩
  have key := hIcc.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound hx hy
  have hcast : (((k:ℝ) + 1 : ℝ) : ℂ) = ((k + 1 : ℕ) : ℂ) := by push_cast; ring
  have hcast2 : (((k:ℝ) : ℝ) : ℂ) = ((k : ℕ) : ℂ) := by push_cast; ring
  calc ‖((k : ℕ) : ℂ) ^ (-s) - ((k + 1 : ℕ) : ℂ) ^ (-s)‖
      = ‖(((k:ℝ) + 1 : ℝ) : ℂ) ^ (-s) - (((k:ℝ) : ℝ) : ℂ) ^ (-s)‖ := by
        rw [hcast, hcast2, norm_sub_rev]
    _ ≤ ‖s‖ * (k : ℝ) ^ (-s.re - 1) * ‖((k:ℝ) + 1) - (k:ℝ)‖ := key
    _ = ‖s‖ * (k : ℝ) ^ (-s.re - 1) := by norm_num
end RealLemmas
section CharSum
variable {N : ℕ} [NeZero N]
noncomputable def charSum (χ : DirichletCharacter ℂ N) (n : ℕ) : ℂ :=
  ∑ k ∈ range n, χ (k : ZMod N)
private lemma sum_range_zmod (φ : ZMod N → ℂ) :
    ∑ j ∈ range N, φ ((j : ℕ) : ZMod N) = ∑ x : ZMod N, φ x := by
  refine Finset.sum_nbij' (i := fun j => ((j : ℕ) : ZMod N)) (j := fun x => x.val)
    (fun a _ => Finset.mem_univ _)
    (fun x _ => Finset.mem_range.mpr (ZMod.val_lt x))
    (fun a ha => ?_) (fun x _ => ZMod.natCast_zmod_val x) (fun a _ => rfl)
  have := Finset.mem_range.mp ha
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt this]
private lemma charSum_add_period (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) (n : ℕ) :
    charSum χ (n + N) = charSum χ n := by
  unfold charSum
  have hcast : ∀ j : ℕ, ((n + j : ℕ) : ZMod N) = ((n : ℕ) : ZMod N) + ((j : ℕ) : ZMod N) := by
    intro j; push_cast; ring
  have htail : ∑ i ∈ Finset.Ico n (n + N), χ ((i : ℕ) : ZMod N) = 0 := by
    rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
    have h1 : ∑ j ∈ range N, χ ((n + j : ℕ) : ZMod N)
        = ∑ x : ZMod N, χ (((n : ℕ) : ZMod N) + x) := by
      rw [← sum_range_zmod (fun x => χ (((n : ℕ) : ZMod N) + x))]
      exact Finset.sum_congr rfl fun j _ => by rw [hcast]
    have h2 : ∑ x : ZMod N, χ (((n : ℕ) : ZMod N) + x) = ∑ x : ZMod N, χ x :=
      Fintype.sum_equiv (Equiv.addLeft ((n : ℕ) : ZMod N)) _ _ fun x => rfl
    rw [h1, h2, χ.sum_eq_zero_of_ne_one hχ]
  have hsplit : ∑ k ∈ range (n + N), χ ((k : ℕ) : ZMod N)
      = (∑ k ∈ range n, χ ((k : ℕ) : ZMod N))
        + ∑ i ∈ Finset.Ico n (n + N), χ ((i : ℕ) : ZMod N) := by
    rw [Finset.range_eq_Ico, Finset.range_eq_Ico]
    exact (Finset.sum_Ico_consecutive _ (Nat.zero_le n) (Nat.le_add_right n N)).symm
  rw [hsplit, htail, add_zero]
private lemma charSum_mod (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) (n : ℕ) :
    charSum χ n = charSum χ (n % N) := by
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases lt_or_ge n N with h | h
    · rw [Nat.mod_eq_of_lt h]
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + N := ⟨n - N, by omega⟩
      rw [charSum_add_period χ hχ, ih m (by omega), Nat.add_mod_right]
lemma norm_charSum_le (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) (n : ℕ) :
    ‖charSum χ n‖ ≤ N := by
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  rw [charSum_mod χ hχ]
  calc ‖∑ k ∈ range (n % N), χ ((k : ℕ) : ZMod N)‖
      ≤ ∑ k ∈ range (n % N), ‖χ ((k : ℕ) : ZMod N)‖ := norm_sum_le _ _
    _ ≤ ∑ _k ∈ range (n % N), (1:ℝ) := Finset.sum_le_sum fun k _ => χ.norm_le_one _
    _ = (n % N : ℕ) := by simp
    _ ≤ N := by exact_mod_cast (Nat.mod_lt n hN).le
private lemma char_zero_val (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) :
    χ ((0 : ℕ) : ZMod N) = 0 := by
  have hN1 : N ≠ 1 := fun h => hχ (χ.level_one' h)
  have hN : 1 < N := by
    have := NeZero.ne N; omega
  have : Fact (1 < N) := ⟨hN⟩
  have : ¬IsUnit ((0 : ℕ) : ZMod N) := by
    rw [Nat.cast_zero]
    exact not_isUnit_zero
  exact χ.map_nonunit this
end CharSum
section Abel
variable {N : ℕ} [NeZero N]
noncomputable def Aterm (χ : DirichletCharacter ℂ N) (s : ℂ) (k : ℕ) : ℂ :=
  charSum χ (k + 1) * (((k : ℕ) : ℂ) ^ (-s) - ((k + 1 : ℕ) : ℂ) ^ (-s))
noncomputable def Afun (χ : DirichletCharacter ℂ N) (s : ℂ) : ℂ :=
  ∑' k, Aterm χ s k
omit [NeZero N] in
private lemma abel_identity_m1 (χ : DirichletCharacter ℂ N) (s : ℂ) (M : ℕ) :
    ∑ k ∈ range (M + 1), χ ((k : ℕ) : ZMod N) * ((k : ℕ) : ℂ) ^ (-s)
      = (∑ k ∈ range M, Aterm χ s k) + charSum χ (M + 1) * ((M : ℕ) : ℂ) ^ (-s) := by
  induction M with
  | zero => simp [Aterm, charSum]
  | succ M ih =>
      rw [Finset.sum_range_succ, ih, Finset.sum_range_succ (f := Aterm χ s)]
      have hcs : charSum χ (M + 2) = charSum χ (M + 1) + χ ((M + 1 : ℕ) : ZMod N) := by
        unfold charSum; rw [Finset.sum_range_succ]
      rw [Aterm, hcs]
      ring
private lemma norm_Aterm_le (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) {s : ℂ}
    (hs : 0 < s.re) (k : ℕ) :
    ‖Aterm χ s k‖ ≤ (N : ℝ) * ‖s‖ * (k : ℝ) ^ (-s.re - 1) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have h0 : charSum χ 1 = 0 := by
      unfold charSum; rw [Finset.sum_range_one, char_zero_val χ hχ]
    rw [Aterm, h0, zero_mul, norm_zero, Nat.cast_zero,
      Real.zero_rpow (ne_of_lt (by linarith) : -s.re - 1 ≠ 0), mul_zero]
  · rw [Aterm, norm_mul]
    have h1 := norm_charSum_le χ hχ (k + 1)
    have h2 := norm_cpow_sub_cpow_le hs hk
    calc ‖charSum χ (k + 1)‖ * ‖((k : ℕ) : ℂ) ^ (-s) - ((k + 1 : ℕ) : ℂ) ^ (-s)‖
        ≤ (N : ℝ) * (‖s‖ * (k : ℝ) ^ (-s.re - 1)) := by
          exact mul_le_mul h1 h2 (norm_nonneg _) (Nat.cast_nonneg N)
      _ = (N : ℝ) * ‖s‖ * (k : ℝ) ^ (-s.re - 1) := by ring
private lemma summable_majorant {s : ℂ} (hs : 0 < s.re) (c : ℝ) :
    Summable fun k : ℕ => c * (k : ℝ) ^ (-s.re - 1) :=
  (Real.summable_nat_rpow.mpr (by linarith)).mul_left c
private lemma summable_norm_Aterm (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) {s : ℂ}
    (hs : 0 < s.re) : Summable fun k => ‖Aterm χ s k‖ :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (norm_Aterm_le χ hχ hs)
    (summable_majorant hs _)
private lemma norm_Afun_le (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) {s : ℂ}
    (hs : 0 < s.re) : ‖Afun χ s‖ ≤ (N : ℝ) * ‖s‖ * (1 + 1 / s.re) := by
  have hsum := summable_norm_Aterm χ hχ hs
  calc ‖Afun χ s‖ ≤ ∑' k, ‖Aterm χ s k‖ := norm_tsum_le_tsum_norm hsum
    _ ≤ ∑' k : ℕ, (N : ℝ) * ‖s‖ * (k : ℝ) ^ (-s.re - 1) :=
        hsum.tsum_le_tsum (norm_Aterm_le χ hχ hs) (summable_majorant hs _)
    _ = (N : ℝ) * ‖s‖ * ∑' k : ℕ, (k : ℝ) ^ (-s.re - 1) := tsum_mul_left
    _ ≤ (N : ℝ) * ‖s‖ * (1 + 1 / s.re) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity : (0:ℝ) ≤ (N:ℝ) * ‖s‖)
        exact Real.tsum_le_of_sum_range_le
          (fun k => Real.rpow_nonneg (Nat.cast_nonneg k) _) (sum_range_rpow_le hs)
private lemma LSeries_eq_Afun (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) {s : ℂ}
    (hs : 1 < s.re) : LSeries (χ ·) s = Afun χ s := by
  have hs0 : 0 < s.re := lt_trans one_pos hs
  have hsne : s ≠ 0 := fun h => by rw [h] at hs0; simp at hs0
  have hsum : LSeriesSummable (χ ·) s := χ.LSeriesSummable_of_one_lt_re hs
  have hterm : ∀ k : ℕ, LSeries.term (χ ·) s k = χ ((k : ℕ) : ZMod N) * ((k : ℕ) : ℂ) ^ (-s) := by
    intro k
    rcases eq_or_ne k 0 with rfl | hk
    · rw [LSeries.term_zero]
      have h0 : ((0:ℕ) : ℂ) = 0 := Nat.cast_zero
      rw [h0, Complex.zero_cpow (neg_ne_zero.mpr hsne), mul_zero]
    · rw [LSeries.term_of_ne_zero hk, Complex.cpow_neg, div_eq_mul_inv]
  have h1 : Tendsto (fun M => ∑ k ∈ range M, LSeries.term (χ ·) s k) atTop
      (𝓝 (LSeries (χ ·) s)) := hsum.hasSum.tendsto_sum_nat
  have h2 : Tendsto (fun M => ∑ k ∈ range (M + 1), χ ((k : ℕ) : ZMod N) * ((k : ℕ) : ℂ) ^ (-s))
      atTop (𝓝 (LSeries (χ ·) s)) := by
    have := (tendsto_add_atTop_iff_nat 1).mpr h1
    refine this.congr fun M => Finset.sum_congr rfl fun k _ => hterm k
  have h3 : Tendsto (fun M => (∑ k ∈ range M, Aterm χ s k) +
      charSum χ (M + 1) * ((M : ℕ) : ℂ) ^ (-s)) atTop (𝓝 (LSeries (χ ·) s)) := by
    refine h2.congr fun M => ?_
    exact abel_identity_m1 χ s M
  have h4 : Tendsto (fun M => ∑ k ∈ range M, Aterm χ s k) atTop (𝓝 (Afun χ s)) :=
    ((summable_norm_Aterm χ hχ hs0).of_norm).hasSum.tendsto_sum_nat
  have h5 : Tendsto (fun M => charSum χ (M + 1) * ((M : ℕ) : ℂ) ^ (-s)) atTop (𝓝 0) := by
    have hb : ∀ M : ℕ, ‖charSum χ (M + 1) * ((M : ℕ) : ℂ) ^ (-s)‖
        ≤ (N : ℝ) * (M : ℝ) ^ (-s.re) := by
      intro M
      rcases Nat.eq_zero_or_pos M with rfl | hM
      · have h0 : ((0:ℕ) : ℂ) = 0 := Nat.cast_zero
        rw [h0, Complex.zero_cpow (neg_ne_zero.mpr hsne), mul_zero, norm_zero,
          Nat.cast_zero, Real.zero_rpow (ne_of_lt (by linarith) : -s.re ≠ 0), mul_zero]
      · rw [norm_mul]
        have hM0 : (0:ℝ) < (M:ℝ) := by exact_mod_cast hM
        have hnn : ‖((M : ℕ) : ℂ) ^ (-s)‖ = (M : ℝ) ^ (-s.re) := by
          rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hM0, Complex.neg_re]
        rw [hnn]
        exact mul_le_mul_of_nonneg_right (norm_charSum_le χ hχ (M + 1))
          (Real.rpow_nonneg hM0.le _)
    have htend : Tendsto (fun M : ℕ => (N : ℝ) * (M : ℝ) ^ (-s.re)) atTop (𝓝 0) := by
      have hbase : Tendsto (fun x : ℝ => x ^ (-s.re)) atTop (𝓝 0) := tendsto_rpow_neg_atTop hs0
      have := (hbase.comp tendsto_natCast_atTop_atTop).const_mul (N : ℝ)
      simpa using this
    exact squeeze_zero_norm hb htend
  have := h4.add h5
  rw [add_zero] at this
  exact tendsto_nhds_unique h3 this
private lemma differentiableOn_Afun (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) :
    DifferentiableOn ℂ (Afun χ) {s : ℂ | 0 < s.re} := by
  intro s₀ hs₀
  have hσ : 0 < s₀.re := hs₀
  set r : ℝ := s₀.re / 2 with hr
  have hrpos : 0 < r := by positivity
  suffices h : DifferentiableOn ℂ (Afun χ) (Metric.ball s₀ r) by
    exact (h.differentiableAt (Metric.ball_mem_nhds s₀ hrpos)).differentiableWithinAt
  have hre : ∀ w ∈ Metric.ball s₀ r, r ≤ w.re := by
    intro w hw
    rw [Metric.mem_ball, Complex.dist_eq] at hw
    have h1 : |(w - s₀).re| ≤ ‖w - s₀‖ := Complex.abs_re_le_norm _
    have h2 : |(w - s₀).re| < r := lt_of_le_of_lt h1 hw
    rw [Complex.sub_re, abs_lt] at h2
    have := h2.1
    linarith [h2.1]
  have hnorm : ∀ w ∈ Metric.ball s₀ r, ‖w‖ ≤ ‖s₀‖ + r := by
    intro w hw
    rw [Metric.mem_ball, Complex.dist_eq] at hw
    calc ‖w‖ = ‖s₀ + (w - s₀)‖ := by ring_nf
      _ ≤ ‖s₀‖ + ‖w - s₀‖ := norm_add_le _ _
      _ ≤ ‖s₀‖ + r := by linarith
  refine differentiableOn_tsum_of_summable_norm
    (u := fun k : ℕ => (N : ℝ) * (‖s₀‖ + r) * (k : ℝ) ^ (-r - 1))
    ?_ ?_ Metric.isOpen_ball ?_
  · exact ((Real.summable_nat_rpow.mpr (by linarith)).mul_left _)
  · intro k
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · have h0 : (fun s : ℂ => Aterm χ s 0) = fun _ => 0 := by
        funext w
        have : charSum χ 1 = 0 := by
          unfold charSum; rw [Finset.sum_range_one, char_zero_val χ hχ]
        rw [Aterm, this, zero_mul]
      rw [h0]
      exact differentiableOn_const 0
    · have hk0 : ((k : ℕ) : ℂ) ≠ 0 := by
        exact_mod_cast Nat.pos_iff_ne_zero.mp hk
      have hk1 : ((k + 1 : ℕ) : ℂ) ≠ 0 := by
        exact_mod_cast Nat.succ_ne_zero k
      have hneg : Differentiable ℂ (fun s : ℂ => -s) := differentiable_id.neg
      have hd : Differentiable ℂ (fun s : ℂ => Aterm χ s k) := by
        unfold Aterm
        exact ((hneg.const_cpow (Or.inl hk0)).sub
          (hneg.const_cpow (Or.inl hk1))).const_mul _
      exact hd.differentiableOn
  · intro k w hw
    have hwre : 0 < w.re := lt_of_lt_of_le hrpos (hre w hw)
    calc ‖Aterm χ w k‖ ≤ (N : ℝ) * ‖w‖ * (k : ℝ) ^ (-w.re - 1) := norm_Aterm_le χ hχ hwre k
      _ ≤ (N : ℝ) * (‖s₀‖ + r) * (k : ℝ) ^ (-r - 1) := by
          rcases Nat.eq_zero_or_pos k with rfl | hk
          · rw [Nat.cast_zero, Real.zero_rpow (ne_of_lt (by linarith) : -w.re - 1 ≠ 0),
              Real.zero_rpow (ne_of_lt (by linarith) : -r - 1 ≠ 0), mul_zero, mul_zero]
          · have hk1 : (1:ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
            have hrw : (k : ℝ) ^ (-w.re - 1) ≤ (k : ℝ) ^ (-r - 1) :=
              Real.rpow_le_rpow_of_exponent_le hk1 (by linarith [hre w hw])
            have h1 : (0:ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
            have h2 : ‖w‖ ≤ ‖s₀‖ + r := hnorm w hw
            have h3 : (0:ℝ) ≤ (k : ℝ) ^ (-w.re - 1) := Real.rpow_nonneg (by positivity) _
            have h4 : (0:ℝ) ≤ ‖s₀‖ + r := by positivity
            calc (N : ℝ) * ‖w‖ * (k : ℝ) ^ (-w.re - 1)
                = (N : ℝ) * (‖w‖ * (k : ℝ) ^ (-w.re - 1)) := by ring
              _ ≤ (N : ℝ) * ((‖s₀‖ + r) * (k : ℝ) ^ (-r - 1)) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul h2 hrw h3 h4) h1
              _ = (N : ℝ) * (‖s₀‖ + r) * (k : ℝ) ^ (-r - 1) := by ring
private lemma LFunction_eqOn_Afun (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) :
    Set.EqOn (DirichletCharacter.LFunction χ) (Afun χ) {s : ℂ | 0 < s.re} := by
  have hopen : IsOpen {s : ℂ | 0 < s.re} := by
    have : {s : ℂ | 0 < s.re} = Complex.re ⁻¹' (Set.Ioi 0) := rfl
    rw [this]
    exact isOpen_Ioi.preimage Complex.continuous_re
  refine AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (𝕜 := ℂ)
    (f := DirichletCharacter.LFunction χ) (g := Afun χ) (z₀ := (2 : ℂ)) ?_ ?_ ?_ ?_ ?_
  · exact ((DirichletCharacter.differentiable_LFunction hχ).differentiableOn).analyticOnNhd hopen
  · exact (differentiableOn_Afun χ hχ).analyticOnNhd hopen
  · exact (convex_halfSpace_re_gt 0).isPreconnected
  · show (0:ℝ) < (2:ℂ).re
    norm_num
  · have hmem : {s : ℂ | 1 < s.re} ∈ 𝓝 (2 : ℂ) := by
      have : IsOpen {s : ℂ | 1 < s.re} := by
        have : {s : ℂ | 1 < s.re} = Complex.re ⁻¹' (Set.Ioi 1) := rfl
        rw [this]
        exact isOpen_Ioi.preimage Complex.continuous_re
      refine this.mem_nhds ?_
      show (1:ℝ) < (2:ℂ).re
      norm_num
    filter_upwards [hmem] with z hz
    rw [DirichletCharacter.LFunction_eq_LSeries χ hz, LSeries_eq_Afun χ hχ hz]
theorem norm_LFunction_le_of_re_pos (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) {s : ℂ}
    (hs : 0 < s.re) :
    ‖DirichletCharacter.LFunction χ s‖ ≤ (N : ℝ) * ‖s‖ * (1 + 1 / s.re) := by
  rw [LFunction_eqOn_Afun χ hχ (by exact hs : s ∈ {s : ℂ | 0 < s.re})]
  exact norm_Afun_le χ hχ hs
theorem norm_LFunction_le_of_one_quarter_le_re (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1)
    {s : ℂ} (hs : 1/4 ≤ s.re) :
    ‖DirichletCharacter.LFunction χ s‖ ≤ 5 * (N : ℝ) * (2 + ‖s‖) := by
  have hs0 : 0 < s.re := lt_of_lt_of_le (by norm_num) hs
  have h1 : 1 + 1 / s.re ≤ 5 := by
    have : 1 / s.re ≤ 4 := by
      rw [div_le_iff₀ hs0]; linarith
    linarith
  have hN0 : (0:ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  calc ‖DirichletCharacter.LFunction χ s‖ ≤ (N : ℝ) * ‖s‖ * (1 + 1 / s.re) :=
        norm_LFunction_le_of_re_pos χ hχ hs0
    _ ≤ (N : ℝ) * (2 + ‖s‖) * 5 := by
        have hb : (0:ℝ) ≤ 1 + 1 / s.re := by positivity
        have hs2 : ‖s‖ ≤ 2 + ‖s‖ := by linarith [norm_nonneg s]
        nlinarith [norm_nonneg s, mul_nonneg hN0 (norm_nonneg s)]
    _ = 5 * (N : ℝ) * (2 + ‖s‖) := by ring
end Abel
section TwoLine
variable {N : ℕ} [NeZero N]
private lemma sum_inv_sq_tail_le (K : ℕ) :
    ∑ j ∈ range K, (((j : ℝ) + 2) ^ 2)⁻¹ ≤ 2/3 - ((K : ℝ) + 3/2)⁻¹ := by
  induction K with
  | zero => norm_num
  | succ K ih =>
      rw [Finset.sum_range_succ]
      have h1 : (0:ℝ) < (K : ℝ) + 3/2 := by positivity
      have h2 : (0:ℝ) < (K : ℝ) + 5/2 := by positivity
      have h3 : (0:ℝ) < ((K : ℝ) + 2) ^ 2 := by positivity
      have key : (((K : ℝ) + 2) ^ 2)⁻¹ ≤ ((K : ℝ) + 3/2)⁻¹ - ((K : ℝ) + 5/2)⁻¹ := by
        have heq : ((K : ℝ) + 3/2)⁻¹ - ((K : ℝ) + 5/2)⁻¹
            = (((K : ℝ) + 3/2) * ((K : ℝ) + 5/2))⁻¹ := by
          field_simp
          ring
        rw [heq]
        gcongr
        nlinarith
      have hcast : ((K + 1 : ℕ) : ℝ) = (K : ℝ) + 1 := by push_cast; ring
      rw [hcast]
      have : ((K : ℝ) + 1) + 3/2 = (K : ℝ) + 5/2 := by ring
      rw [this]
      linarith
private lemma summable_inv_sq_shift :
    Summable fun j : ℕ => (((j : ℝ) + 2) ^ 2)⁻¹ := by
  have h := (Real.summable_nat_rpow (p := (-2:ℝ))).mpr (by norm_num)
  have h2 := (summable_nat_add_iff (f := fun n : ℕ => ((n : ℝ)) ^ ((-2):ℝ)) 2).mpr h
  refine h2.congr fun j => ?_
  have hj : (0:ℝ) < (j : ℝ) + 2 := by positivity
  have hcast : ((j + 2 : ℕ) : ℝ) = (j : ℝ) + 2 := by push_cast; ring
  rw [hcast, Real.rpow_neg hj.le, Real.rpow_two]
theorem one_third_le_norm_LFunction_of_two_le_re (χ : DirichletCharacter ℂ N) {s : ℂ}
    (hs : 2 ≤ s.re) : 1/3 ≤ ‖DirichletCharacter.LFunction χ s‖ := by
  have hs1 : 1 < s.re := by linarith
  rw [DirichletCharacter.LFunction_eq_LSeries χ hs1]
  have hsum : LSeriesSummable (χ ·) s := χ.LSeriesSummable_of_one_lt_re hs1
  have hsum1 : Summable fun n => LSeries.term (χ ·) s (n + 1) :=
    (summable_nat_add_iff 1).mpr hsum
  have hsum2 : Summable fun n => LSeries.term (χ ·) s (n + 2) := by
    have := (summable_nat_add_iff 2).mpr hsum
    exact this
  have hsplit : LSeries (χ ·) s = LSeries.term (χ ·) s 0 + (LSeries.term (χ ·) s 1 +
      ∑' n, LSeries.term (χ ·) s (n + 2)) := by
    rw [LSeries, hsum.tsum_eq_zero_add, hsum1.tsum_eq_zero_add]
  have hterm0 : LSeries.term (χ ·) s 0 = 0 := LSeries.term_zero _ _
  have hterm1 : LSeries.term (χ ·) s 1 = 1 := by
    rw [LSeries.term_of_ne_zero one_ne_zero]
    norm_num
  have htail : ‖∑' n, LSeries.term (χ ·) s (n + 2)‖ ≤ 2/3 := by
    have hbound : ∀ n : ℕ, ‖LSeries.term (χ ·) s (n + 2)‖ ≤ (((n : ℝ) + 2) ^ 2)⁻¹ := by
      intro n
      rw [LSeries.term_of_ne_zero (by omega : n + 2 ≠ 0), norm_div]
      have hpos : (0:ℝ) < ((n + 2 : ℕ) : ℝ) := by positivity
      have hnorm : ‖((n + 2 : ℕ) : ℂ) ^ s‖ = ((n + 2 : ℕ) : ℝ) ^ s.re := by
        rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hpos]
      rw [hnorm]
      have hchi : ‖χ (((n + 2 : ℕ)) : ZMod N)‖ ≤ 1 := χ.norm_le_one _
      have hden : (((n : ℝ) + 2) ^ 2) ≤ ((n + 2 : ℕ) : ℝ) ^ s.re := by
        have hcast : ((n + 2 : ℕ) : ℝ) = (n : ℝ) + 2 := by push_cast; ring
        rw [hcast]
        calc ((n : ℝ) + 2) ^ 2 = ((n : ℝ) + 2) ^ ((2:ℕ) : ℝ) := by
              rw [Real.rpow_natCast]
          _ ≤ ((n : ℝ) + 2) ^ s.re := by
              apply Real.rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α := ℝ) n])
              exact_mod_cast hs
      have hden0 : (0:ℝ) < ((n : ℝ) + 2) ^ 2 := by positivity
      calc ‖χ (((n + 2 : ℕ)) : ZMod N)‖ / ((n + 2 : ℕ) : ℝ) ^ s.re
          ≤ 1 / (((n : ℝ) + 2) ^ 2) := div_le_div₀ zero_le_one hchi hden0 hden
        _ = (((n : ℝ) + 2) ^ 2)⁻¹ := one_div _
    have hsumnorm : Summable fun n => ‖LSeries.term (χ ·) s (n + 2)‖ :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hbound summable_inv_sq_shift
    calc ‖∑' n, LSeries.term (χ ·) s (n + 2)‖ ≤ ∑' n, ‖LSeries.term (χ ·) s (n + 2)‖ :=
          norm_tsum_le_tsum_norm hsumnorm
      _ ≤ ∑' n : ℕ, (((n : ℝ) + 2) ^ 2)⁻¹ :=
          hsumnorm.tsum_le_tsum hbound summable_inv_sq_shift
      _ ≤ 2/3 := by
          apply Real.tsum_le_of_sum_range_le (fun n => by positivity)
          intro K
          have := sum_inv_sq_tail_le K
          have h0 : (0:ℝ) < ((K : ℝ) + 3/2)⁻¹ := by positivity
          linarith
  rw [hsplit, hterm0, hterm1, zero_add]
  set R := ∑' n, LSeries.term (χ ·) s (n + 2)
  have := norm_add_le (1 + R) (-R)
  simp only [add_neg_cancel_right, norm_neg] at this
  have h1 : ‖(1:ℂ)‖ = 1 := norm_one
  rw [h1] at this
  linarith
end TwoLine
section PLStrip
lemma norm_Gamma_sq_of_re_half {w : ℂ} (hw : w.re = 1/2) :
    ‖Complex.Gamma w‖ ^ 2 = π / Real.cosh (π * w.im) := by
  have hconj : (starRingEnd ℂ) w = 1 - w := by
    apply Complex.ext
    · simp [hw]; norm_num
    · simp
  have h1 : Complex.Gamma w * Complex.Gamma (1 - w) = ↑π / Complex.sin (↑π * w) :=
    Complex.Gamma_mul_Gamma_one_sub w
  rw [← hconj, Complex.Gamma_conj] at h1
  have hsin : Complex.sin (↑π * w) = ↑(Real.cosh (π * w.im)) := by
    have hw' : (↑π * w) = ↑(π/2) + ↑(π * w.im) * I := by
      apply Complex.ext
      · simp [Complex.mul_re, hw]; ring
      · simp [Complex.mul_im, hw]
    rw [hw', Complex.sin_add]
    have h2 : Complex.sin ↑(π/2) = 1 := by
      rw [← Complex.ofReal_sin, Real.sin_pi_div_two, Complex.ofReal_one]
    have h3 : Complex.cos ↑(π/2) = 0 := by
      rw [← Complex.ofReal_cos, Real.cos_pi_div_two, Complex.ofReal_zero]
    rw [h2, h3, Complex.cos_mul_I, Complex.ofReal_cosh]
    ring
  rw [hsin] at h1
  have h2 : Complex.Gamma w * (starRingEnd ℂ) (Complex.Gamma w)
      = ↑(‖Complex.Gamma w‖ ^ 2) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [h2, ← Complex.ofReal_div] at h1
  exact_mod_cast h1
private lemma im_pi_mul (a : ℝ) (z : ℂ) : (↑π * (z + ↑a) / 2).im = π * z.im / 2 := by
  have h : ↑π * (z + ↑a) / 2 = ↑(π/2) * (z + ↑a) := by
    push_cast; ring
  rw [h, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_im,
    Complex.ofReal_im, add_zero, zero_mul, add_zero]
  ring
private lemma norm_sin_pi_mul_le (a : ℝ) (z : ℂ) :
    ‖Complex.sin (↑π * (z + ↑a) / 2)‖ ≤ Real.exp (π * |z.im| / 2) := by
  refine (norm_sin_le_exp _).trans (le_of_eq ?_)
  rw [im_pi_mul, abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos (by norm_num : (0:ℝ) < 2)]
lemma norm_Gamma_one_sub_mul_sin_le (a : ℝ) {s : ℂ}
    (h1 : -(1/2 : ℝ) ≤ s.re) (h2 : s.re ≤ 1/2) :
    ‖Complex.Gamma (1 - s) * Complex.sin (↑π * (s + ↑a) / 2)‖ ≤ 3 * (2 + ‖s‖) := by
  set F : ℂ → ℂ :=
    fun z => Complex.Gamma (1 - z) * Complex.sin (↑π * (z + ↑a) / 2) / (2 - z) with hF
  have hden_ne : ∀ z : ℂ, z.re < 1 → (2 : ℂ) - z ≠ 0 := by
    intro z hz h
    have : ((2:ℂ) - z).re = 0 := by rw [h]; simp
    rw [Complex.sub_re] at this
    norm_num at this
    linarith [this]
  have hden_ge : ∀ z : ℂ, z.re ≤ 1/2 → (3/2 : ℝ) ≤ ‖(2:ℂ) - z‖ := by
    intro z hz
    have h1' : ((2:ℂ) - z).re = 2 - z.re := by simp
    calc (3/2 : ℝ) ≤ 2 - z.re := by linarith
      _ ≤ |((2:ℂ) - z).re| := by rw [h1']; exact le_abs_self _
      _ ≤ ‖(2:ℂ) - z‖ := Complex.abs_re_le_norm _
  have hΓbound : ∀ z : ℂ, -(1/2 : ℝ) ≤ z.re → z.re ≤ 1/2 →
      ‖Complex.Gamma (1 - z)‖ ≤ 4 := by
    intro z hza hzb
    have hre : (1 - z : ℂ).re = 1 - z.re := by simp
    have hpos : 0 < (1 - z : ℂ).re := by rw [hre]; linarith
    refine (norm_Gamma_le_Gamma_re hpos).trans ?_
    rw [hre]
    exact Real_Gamma_le_four (by linarith) (by linarith)
  have main : ‖F s‖ ≤ 3 := by
    apply PhragmenLindelof.vertical_strip (a := -(1/2 : ℝ)) (b := (1/2 : ℝ)) (C := 3)
    · have hdiff : DifferentiableOn ℂ F {z : ℂ | z.re < 1} := by
        intro z hz
        have hz1 : z.re < 1 := hz
        have hΓ : DifferentiableAt ℂ (fun w : ℂ => Complex.Gamma (1 - w)) z := by
          have hne : ∀ m : ℕ, 1 - z ≠ -m := by
            intro m h
            have := congrArg Complex.re h
            simp at this
            have hm : (0:ℝ) ≤ (m:ℝ) := Nat.cast_nonneg m
            linarith
          exact (Complex.differentiableAt_Gamma _ hne).comp z (by fun_prop)
        have hsin : DifferentiableAt ℂ (fun w : ℂ => Complex.sin (↑π * (w + ↑a) / 2)) z := by
          apply Complex.differentiable_sin.differentiableAt.comp
          fun_prop
        exact ((hΓ.mul hsin).div (by fun_prop) (hden_ne z hz1)).differentiableWithinAt
      apply DifferentiableOn.diffContOnCl
      refine hdiff.mono ?_
      have hsub : closure (Complex.re ⁻¹' (Set.Ioo (-(1/2:ℝ)) (1/2)))
          ⊆ Complex.re ⁻¹' (Set.Icc (-(1/2:ℝ)) (1/2)) :=
        closure_minimal (Set.preimage_mono Set.Ioo_subset_Icc_self)
          (isClosed_Icc.preimage Complex.continuous_re)
      refine hsub.trans ?_
      intro z hz
      have := hz.2
      show z.re < 1
      linarith
    · refine ⟨π/2, ?_, 5, ?_⟩
      · rw [show (1/2 : ℝ) - -(1/2) = 1 by norm_num, div_one]
        linarith [Real.pi_pos]
      · rw [Asymptotics.isBigO_iff]
        refine ⟨1, ?_⟩
        rw [Filter.eventually_inf_principal]
        apply Filter.Eventually.of_forall
        intro z hz
        have hz1 : -(1/2:ℝ) < z.re := hz.1
        have hz2 : z.re < 1/2 := hz.2
        have hFle : ‖F z‖ ≤ 3 * Real.exp (π/2 * |z.im|) := by
          rw [hF]
          simp only []
          rw [norm_div, norm_mul]
          have hd := hden_ge z hz2.le
          have hnum : ‖Complex.Gamma (1 - z)‖ * ‖Complex.sin (↑π * (z + ↑a) / 2)‖
              ≤ 4 * Real.exp (π/2 * |z.im|) := by
            have h1' := hΓbound z hz1.le hz2.le
            have h2' := norm_sin_pi_mul_le a z
            have h3' : Real.exp (π * |z.im| / 2) = Real.exp (π/2 * |z.im|) := by ring_nf
            rw [h3'] at h2'
            nlinarith [norm_nonneg (Complex.Gamma (1 - z)),
              norm_nonneg (Complex.sin (↑π * (z + ↑a) / 2)), Real.exp_pos (π/2 * |z.im|)]
          rw [div_le_iff₀ (lt_of_lt_of_le (by norm_num) hd)]
          nlinarith [Real.exp_pos (π/2 * |z.im|)]
        have hexp : 3 * Real.exp (π/2 * |z.im|) ≤
            Real.exp (5 * Real.exp (π/2 * |z.im|)) := by
          set y := Real.exp (π/2 * |z.im|) with hy
          have hy1 : 1 ≤ y := Real.one_le_exp (by positivity)
          have h3 : (3:ℝ) ≤ Real.exp 2 := by
            have := Real.add_one_le_exp (2:ℝ)
            linarith
          calc 3 * y ≤ Real.exp 2 * y := by nlinarith
            _ = Real.exp (2 + π/2 * |z.im|) := by
                rw [Real.exp_add, hy]
            _ ≤ Real.exp (5 * y) := by
                apply Real.exp_le_exp.mpr
                have h5 := Real.add_one_le_exp (π/2 * |z.im|)
                rw [← hy] at h5
                linarith [hy1]
        rw [one_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact hFle.trans hexp
    · intro z hz
      set t := z.im with ht
      have h1z : (1 : ℂ) - z = ((1/2 : ℂ) + (-t : ℝ) * I) + 1 := by
        apply Complex.ext
        · simp [hz]; norm_num
        · simp [ht]
      have hw : ((1/2 : ℂ) + (-t : ℝ) * I).re = 1/2 := by simp
      have hwne : (1/2 : ℂ) + (-t : ℝ) * I ≠ 0 := by
        intro h
        have := congrArg Complex.re h
        rw [hw] at this
        norm_num at this
      have hΓrec : Complex.Gamma (1 - z)
          = ((1/2 : ℂ) + (-t : ℝ) * I) * Complex.Gamma ((1/2 : ℂ) + (-t : ℝ) * I) := by
        rw [h1z, Complex.Gamma_add_one _ hwne]
      have hΓsq : ‖Complex.Gamma ((1/2 : ℂ) + (-t : ℝ) * I)‖ ^ 2
          = π / Real.cosh (π * t) := by
        rw [norm_Gamma_sq_of_re_half hw]
        have him : ((1/2 : ℂ) + (-t : ℝ) * I).im = -t := by simp
        rw [him, mul_neg, Real.cosh_neg]
      have hwsq : ‖(1/2 : ℂ) + (-t : ℝ) * I‖ ^ 2 = 1/4 + t^2 := by
        rw [← Complex.normSq_eq_norm_sq]
        rw [show (1/2 : ℂ) + (-t : ℝ) * I = ((1/2 : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * I by push_cast; rfl]
        rw [Complex.normSq_add_mul_I]
        ring
      have hdsq : ‖(2:ℂ) - z‖ ^ 2 = 25/4 + t^2 := by
        rw [← Complex.normSq_eq_norm_sq]
        have : (2:ℂ) - z = ((5/2 : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * I := by
          apply Complex.ext
          · simp [hz]; norm_num
          · simp [ht]
        rw [this, Complex.normSq_add_mul_I]
        ring
      have hsin := norm_sin_pi_mul_le a z
      have hcosh := exp_abs_le_two_mul_cosh (π * t)
      have habs : |π * t| = π * |t| := by
        rw [abs_mul, abs_of_pos Real.pi_pos]
      rw [habs] at hcosh
      have hcoshpos : 0 < Real.cosh (π * t) := Real.cosh_pos _
      have hsinexp : ‖Complex.sin (↑π * (z + ↑a) / 2)‖ ^ 2 ≤ Real.exp (π * |t|) := by
        have h := hsin
        have h2 : Real.exp (π * |t| / 2) ^ 2 = Real.exp (π * |t|) := by
          rw [sq, ← Real.exp_add]
          congr 1
          ring
        nlinarith [norm_nonneg (Complex.sin (↑π * (z + ↑a) / 2)), Real.exp_pos (π * |t| / 2)]
      rw [hF]
      simp only []
      rw [norm_div, norm_mul, hΓrec, norm_mul]
      rw [div_le_iff₀ (lt_of_lt_of_le (by norm_num) (hden_ge z (by rw [hz]; norm_num)))]
      have hsq : (‖(1/2 : ℂ) + (-t : ℝ) * I‖ * ‖Complex.Gamma ((1/2 : ℂ) + (-t : ℝ) * I)‖ *
          ‖Complex.sin (↑π * (z + ↑a) / 2)‖) ^ 2 ≤ (3 * ‖(2:ℂ) - z‖) ^ 2 := by
        have expand : (‖(1/2 : ℂ) + (-t : ℝ) * I‖ * ‖Complex.Gamma ((1/2 : ℂ) + (-t : ℝ) * I)‖ *
            ‖Complex.sin (↑π * (z + ↑a) / 2)‖) ^ 2
            = (1/4 + t^2) * (π / Real.cosh (π * t)) *
              ‖Complex.sin (↑π * (z + ↑a) / 2)‖ ^ 2 := by
          rw [mul_pow, mul_pow, hwsq, hΓsq]
        rw [expand, mul_pow, hdsq]
        have hπ4 : π ≤ 4 := Real.pi_le_four
        have hcosh' : Real.exp (π * |t|) / Real.cosh (π * t) ≤ 2 := by
          rw [div_le_iff₀ hcoshpos]; linarith
        have hkey : (π / Real.cosh (π * t)) * ‖Complex.sin (↑π * (z + ↑a) / 2)‖ ^ 2 ≤ 2 * π := by
          have h1' : (π / Real.cosh (π * t)) * ‖Complex.sin (↑π * (z + ↑a) / 2)‖ ^ 2
              ≤ (π / Real.cosh (π * t)) * Real.exp (π * |t|) := by
            apply mul_le_mul_of_nonneg_left hsinexp (by positivity)
          have h2' : (π / Real.cosh (π * t)) * Real.exp (π * |t|)
              = π * (Real.exp (π * |t|) / Real.cosh (π * t)) := by ring
          rw [h2'] at h1'
          have h3' : π * (Real.exp (π * |t|) / Real.cosh (π * t)) ≤ π * 2 :=
            mul_le_mul_of_nonneg_left hcosh' Real.pi_pos.le
          linarith
        have hsinsq : 0 ≤ ‖Complex.sin (↑π * (z + ↑a) / 2)‖ ^ 2 := sq_nonneg _
        nlinarith [Real.pi_pos, sq_nonneg t]
      have h3z : (0:ℝ) ≤ 3 * ‖(2:ℂ) - z‖ := by positivity
      nlinarith [hsq, norm_nonneg ((1/2 : ℂ) + (-t : ℝ) * I),
        norm_nonneg (Complex.Gamma ((1/2 : ℂ) + (-t : ℝ) * I)),
        norm_nonneg (Complex.sin (↑π * (z + ↑a) / 2)),
        mul_nonneg (mul_nonneg (norm_nonneg ((1/2 : ℂ) + (-t : ℝ) * I))
          (norm_nonneg (Complex.Gamma ((1/2 : ℂ) + (-t : ℝ) * I))))
          (norm_nonneg (Complex.sin (↑π * (z + ↑a) / 2)))]
    · intro z hz
      set t := z.im with ht
      have h1z : ((1 : ℂ) - z).re = 1/2 := by simp [hz]; norm_num
      have hΓsq : ‖Complex.Gamma (1 - z)‖ ^ 2 = π / Real.cosh (π * t) := by
        rw [norm_Gamma_sq_of_re_half h1z]
        have him : ((1:ℂ) - z).im = -t := by simp [ht]
        rw [him, mul_neg, Real.cosh_neg]
      have hsin := norm_sin_pi_mul_le a z
      have hcosh := exp_abs_le_two_mul_cosh (π * t)
      have habs : |π * t| = π * |t| := by rw [abs_mul, abs_of_pos Real.pi_pos]
      rw [habs] at hcosh
      have hcoshpos : 0 < Real.cosh (π * t) := Real.cosh_pos _
      have hsinexp : ‖Complex.sin (↑π * (z + ↑a) / 2)‖ ^ 2 ≤ Real.exp (π * |t|) := by
        have h2 : Real.exp (π * |t| / 2) ^ 2 = Real.exp (π * |t|) := by
          rw [sq, ← Real.exp_add]
          congr 1
          ring
        nlinarith [norm_nonneg (Complex.sin (↑π * (z + ↑a) / 2)), Real.exp_pos (π * |t| / 2)]
      rw [hF]
      simp only []
      rw [norm_div, norm_mul]
      rw [div_le_iff₀ (lt_of_lt_of_le (by norm_num) (hden_ge z (by rw [hz])))]
      have hd := hden_ge z (by rw [hz])
      have hsq : (‖Complex.Gamma (1 - z)‖ * ‖Complex.sin (↑π * (z + ↑a) / 2)‖) ^ 2
          ≤ 2 * π := by
        rw [mul_pow, hΓsq]
        have hπ4 : π ≤ 4 := Real.pi_le_four
        have h1' : (π / Real.cosh (π * t)) * ‖Complex.sin (↑π * (z + ↑a) / 2)‖ ^ 2
            ≤ (π / Real.cosh (π * t)) * Real.exp (π * |t|) :=
          mul_le_mul_of_nonneg_left hsinexp (by positivity)
        have hcosh' : Real.exp (π * |t|) / Real.cosh (π * t) ≤ 2 := by
          rw [div_le_iff₀ hcoshpos]; linarith
        have h2' : (π / Real.cosh (π * t)) * Real.exp (π * |t|)
            = π * (Real.exp (π * |t|) / Real.cosh (π * t)) := by ring
        rw [h2'] at h1'
        have h3' : π * (Real.exp (π * |t|) / Real.cosh (π * t)) ≤ π * 2 :=
          mul_le_mul_of_nonneg_left hcosh' Real.pi_pos.le
        linarith
      have hπ4 : π ≤ 4 := Real.pi_le_four
      nlinarith [norm_nonneg (Complex.Gamma (1 - z)),
        norm_nonneg (Complex.sin (↑π * (z + ↑a) / 2)),
        mul_nonneg (norm_nonneg (Complex.Gamma (1 - z)))
          (norm_nonneg (Complex.sin (↑π * (z + ↑a) / 2))), Real.pi_pos]
    · exact h1
    · exact h2
  have hne : (2:ℂ) - s ≠ 0 := hden_ne s (by linarith)
  have hFs : ‖Complex.Gamma (1 - s) * Complex.sin (↑π * (s + ↑a) / 2)‖
      = ‖F s‖ * ‖(2:ℂ) - s‖ := by
    rw [hF]
    simp only []
    rw [norm_div, div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hne)]
  rw [hFs]
  have hle : ‖(2:ℂ) - s‖ ≤ 2 + ‖s‖ := by
    calc ‖(2:ℂ) - s‖ ≤ ‖(2:ℂ)‖ + ‖s‖ := norm_sub_le _ _
      _ = 2 + ‖s‖ := by norm_num
  calc ‖F s‖ * ‖(2:ℂ) - s‖ ≤ 3 * ‖(2:ℂ) - s‖ :=
        mul_le_mul_of_nonneg_right main (norm_nonneg _)
    _ ≤ 3 * (2 + ‖s‖) := by linarith
end PLStrip
section LeftStrip
variable {N : ℕ} [NeZero N]
omit [NeZero N] in
private lemma inv_mul_neg_one_m1 (χ : DirichletCharacter ℂ N) :
    χ (-1) * χ⁻¹ (-1) = 1 := by
  have h : (χ * χ⁻¹) (-1) = 1 := by
    rw [mul_inv_cancel]
    exact MulChar.one_apply isUnit_one.neg
  rwa [MulChar.mul_apply] at h
omit [NeZero N] in
private lemma even_inv_m1 {χ : DirichletCharacter ℂ N} (h : χ.Even) : (χ⁻¹).Even := by
  have := inv_mul_neg_one_m1 χ
  rw [h] at this
  rwa [one_mul] at this
omit [NeZero N] in
private lemma odd_inv_m1 {χ : DirichletCharacter ℂ N} (h : χ.Odd) : (χ⁻¹).Odd := by
  have hmul := inv_mul_neg_one_m1 χ
  rw [h] at hmul
  show χ⁻¹ (-1) = -1
  linear_combination -hmul
private lemma norm_gaussSum_le (χ : DirichletCharacter ℂ N) :
    ‖gaussSum χ ZMod.stdAddChar‖ ≤ N := by
  rw [gaussSum]
  calc ‖∑ a : ZMod N, χ a * ZMod.stdAddChar a‖
      ≤ ∑ a : ZMod N, ‖χ a * ZMod.stdAddChar a‖ := norm_sum_le _ _
    _ ≤ ∑ _a : ZMod N, (1:ℝ) := by
        refine Finset.sum_le_sum fun x _ => ?_
        rw [norm_mul]
        have h1 := χ.norm_le_one x
        have h2 : ‖ZMod.stdAddChar (N := N) x‖ = 1 := by
          rw [ZMod.stdAddChar_apply]
          exact Circle.norm_coe _
        rw [h2, mul_one]
        exact h1
    _ = N := by
        rw [Finset.sum_const, Finset.card_univ, ZMod.card]
        simp
private lemma norm_rootNumber_le (χ : DirichletCharacter ℂ N) :
    ‖DirichletCharacter.rootNumber χ‖ ≤ N := by
  classical
  have hN1 : (1:ℝ) ≤ (N:ℝ) := by
    have := Nat.pos_of_ne_zero (NeZero.ne N)
    exact_mod_cast this
  rw [DirichletCharacter.rootNumber]
  rw [norm_div, norm_div]
  have hI : ∀ b : ℕ, ‖(I : ℂ) ^ b‖ = 1 := fun b => by
    rw [norm_pow, Complex.norm_I, one_pow]
  have hNhalf : ‖((N : ℂ)) ^ ((1:ℂ)/2)‖ = (N:ℝ) ^ ((1:ℝ)/2) := by
    rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos (by linarith)]
    norm_num
  have h1 : (1:ℝ) ≤ (N:ℝ) ^ ((1:ℝ)/2) := Real.one_le_rpow hN1 (by norm_num)
  rw [hI, div_one, hNhalf]
  calc ‖gaussSum χ ZMod.stdAddChar‖ / (N:ℝ) ^ ((1:ℝ)/2)
      ≤ ‖gaussSum χ ZMod.stdAddChar‖ / 1 := by
        apply div_le_div_of_nonneg_left (norm_nonneg _) (by norm_num) h1
    _ = ‖gaussSum χ ZMod.stdAddChar‖ := div_one _
    _ ≤ N := norm_gaussSum_le χ
private lemma one_sub_ne_neg_nat_m1 {s : ℂ} (hs : s.re ≤ 1/2) :
    ∀ n : ℕ, (1:ℂ) - s ≠ -n := by
  intro n h
  have := congrArg Complex.re h
  simp only [Complex.sub_re, Complex.one_re, Complex.neg_re, Complex.natCast_re] at this
  have hn : (0:ℝ) ≤ (n:ℝ) := Nat.cast_nonneg n
  linarith
private lemma LFunction_left_even_m1 {χ : DirichletCharacter ℂ N} (hχp : χ.IsPrimitive)
    (hχ : χ ≠ 1) (hE : χ.Even) {s : ℂ} (hs : s.re ≤ 1/2) :
    DirichletCharacter.LFunction χ s
      = (N:ℂ) ^ ((1:ℂ)/2 - s) * DirichletCharacter.rootNumber χ *
        (Complex.Gammaℂ (1 - s) * Complex.sin (↑π * s / 2)) *
        DirichletCharacter.LFunction χ⁻¹ (1 - s) := by
  have hN : N ≠ 1 := fun h => hχ (χ.level_one' h)
  have hre1s : 0 < (1 - s : ℂ).re := by
    rw [Complex.sub_re, Complex.one_re]; linarith
  have hEinv : (χ⁻¹).Even := even_inv_m1 hE
  have hΓne : Complex.Gammaℝ (1 - s) ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos hre1s
  have hΛinv : DirichletCharacter.completedLFunction χ⁻¹ (1 - s)
      = DirichletCharacter.LFunction χ⁻¹ (1 - s) * Complex.Gammaℝ (1 - s) := by
    have h := DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ⁻¹ (1 - s) (Or.inr hN)
    rw [hEinv.gammaFactor_def] at h
    rw [h, div_mul_cancel₀ _ hΓne]
  have hFE : DirichletCharacter.completedLFunction χ s
      = (N:ℂ) ^ ((1:ℂ)/2 - s) * DirichletCharacter.rootNumber χ *
        DirichletCharacter.completedLFunction χ⁻¹ (1 - s) := by
    have h := hχp.completedLFunction_one_sub (1 - s)
    rw [sub_sub_cancel] at h
    rw [show ((1:ℂ) - s - 1/2) = (1:ℂ)/2 - s from by ring] at h
    exact h
  have hrefl : (Complex.Gammaℝ s)⁻¹
      = Complex.Gammaℂ (1 - s) * Complex.sin (↑π * s / 2) * (Complex.Gammaℝ (1 - s))⁻¹ := by
    have h := Complex.inv_Gammaℝ_one_sub (s := 1 - s) (one_sub_ne_neg_nat_m1 hs)
    rw [sub_sub_cancel] at h
    rw [h]
    congr 2
    rw [show ↑π * (1 - s) / 2 = ↑π/2 - ↑π * s / 2 from by ring, Complex.cos_pi_div_two_sub]
  have hL : DirichletCharacter.LFunction χ s
      = DirichletCharacter.completedLFunction χ s * (Complex.Gammaℝ s)⁻¹ := by
    rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ s (Or.inr hN),
      hE.gammaFactor_def, div_eq_mul_inv]
  rw [hL, hFE, hΛinv, hrefl]
  field_simp
private lemma LFunction_left_odd_m1 {χ : DirichletCharacter ℂ N} (hχp : χ.IsPrimitive)
    (hχ : χ ≠ 1) (hO : χ.Odd) {s : ℂ} (hs : s.re ≤ 1/2) :
    DirichletCharacter.LFunction χ s
      = (N:ℂ) ^ ((1:ℂ)/2 - s) * DirichletCharacter.rootNumber χ *
        (Complex.Gammaℂ (1 - s) * Complex.cos (↑π * s / 2)) *
        DirichletCharacter.LFunction χ⁻¹ (1 - s) := by
  have hN : N ≠ 1 := fun h => hχ (χ.level_one' h)
  have hre2s : 0 < ((1 - s : ℂ) + 1).re := by
    rw [Complex.add_re, Complex.sub_re, Complex.one_re]; linarith
  have hOinv : (χ⁻¹).Odd := odd_inv_m1 hO
  have hΓne : Complex.Gammaℝ ((1 - s) + 1) ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos hre2s
  have hΛinv : DirichletCharacter.completedLFunction χ⁻¹ (1 - s)
      = DirichletCharacter.LFunction χ⁻¹ (1 - s) * Complex.Gammaℝ ((1 - s) + 1) := by
    have h := DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ⁻¹ (1 - s) (Or.inr hN)
    rw [hOinv.gammaFactor_def] at h
    rw [h, div_mul_cancel₀ _ hΓne]
  have hFE : DirichletCharacter.completedLFunction χ s
      = (N:ℂ) ^ ((1:ℂ)/2 - s) * DirichletCharacter.rootNumber χ *
        DirichletCharacter.completedLFunction χ⁻¹ (1 - s) := by
    have h := hχp.completedLFunction_one_sub (1 - s)
    rw [sub_sub_cancel] at h
    rw [show ((1:ℂ) - s - 1/2) = (1:ℂ)/2 - s from by ring] at h
    exact h
  have hrefl : (Complex.Gammaℝ (s + 1))⁻¹
      = Complex.Gammaℂ (1 - s) * Complex.cos (↑π * s / 2) * (Complex.Gammaℝ ((1 - s) + 1))⁻¹ := by
    have h := Complex.inv_Gammaℝ_two_sub (s := 1 - s) (one_sub_ne_neg_nat_m1 hs)
    rw [show (2:ℂ) - (1 - s) = s + 1 from by ring] at h
    rw [h]
    congr 2
    rw [show ↑π * (1 - s) / 2 = ↑π/2 - ↑π * s / 2 from by ring, Complex.sin_pi_div_two_sub]
  have hL : DirichletCharacter.LFunction χ s
      = DirichletCharacter.completedLFunction χ s * (Complex.Gammaℝ (s + 1))⁻¹ := by
    rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ s (Or.inr hN),
      hO.gammaFactor_def, div_eq_mul_inv]
  rw [hL, hFE, hΛinv, hrefl]
  field_simp
private lemma norm_GammaC_mul_trig_le {s : ℂ} (h1 : -(1/2 : ℝ) ≤ s.re) (h2 : s.re ≤ 1/2)
    {T : ℂ} (hT : T = Complex.sin (↑π * s / 2) ∨ T = Complex.cos (↑π * s / 2)) :
    ‖Complex.Gammaℂ (1 - s) * T‖ ≤ 6 * (2 + ‖s‖) := by
  have hstrip : ‖Complex.Gamma (1 - s) * T‖ ≤ 3 * (2 + ‖s‖) := by
    rcases hT with rfl | rfl
    · have := norm_Gamma_one_sub_mul_sin_le 0 h1 h2
      rw [show ((0:ℝ):ℂ) = 0 from by norm_num, add_zero] at this
      exact this
    · have := norm_Gamma_one_sub_mul_sin_le 1 h1 h2
      rw [show ↑π * (s + ((1:ℝ):ℂ)) / 2 = ↑π/2 - -(↑π * s / 2) from by push_cast; ring,
        Complex.sin_pi_div_two_sub, Complex.cos_neg] at this
      exact this
  have hpow : ‖((2:ℂ) * ↑π) ^ (-(1 - s))‖ ≤ 1 := by
    rw [show ((2:ℂ) * ↑π) = (((2 * π : ℝ)):ℂ) from by push_cast; ring,
      Complex.norm_cpow_eq_rpow_re_of_pos (by positivity)]
    apply Real.rpow_le_one_of_one_le_of_nonpos
    · nlinarith [Real.two_le_pi]
    · rw [Complex.neg_re, Complex.sub_re, Complex.one_re]
      linarith
  have hexpand : Complex.Gammaℂ (1 - s) * T
      = 2 * (((2:ℂ) * ↑π) ^ (-(1 - s))) * (Complex.Gamma (1 - s) * T) := by
    rw [Complex.Gammaℂ_def]
    ring
  rw [hexpand, norm_mul, norm_mul]
  have h2' : ‖(2:ℂ)‖ = 2 := by norm_num
  rw [h2']
  calc 2 * ‖((2:ℂ) * ↑π) ^ (-(1 - s))‖ * ‖Complex.Gamma (1 - s) * T‖
      ≤ 2 * 1 * (3 * (2 + ‖s‖)) := by
        apply mul_le_mul
        · apply mul_le_mul_of_nonneg_left hpow (by norm_num)
        · exact hstrip
        · exact norm_nonneg _
        · norm_num
    _ = 6 * (2 + ‖s‖) := by ring
theorem norm_LFunction_le_left_strip {χ : DirichletCharacter ℂ N} (hχp : χ.IsPrimitive)
    (hχ : χ ≠ 1) {s : ℂ} (h1 : -(1/2 : ℝ) ≤ s.re) (h2 : s.re ≤ 1/2) :
    ‖DirichletCharacter.LFunction χ s‖ ≤ 18 * (N:ℝ)^3 * (2 + ‖s‖)^2 := by
  have hN1 : (1:ℝ) ≤ (N:ℝ) := by
    have := Nat.pos_of_ne_zero (NeZero.ne N)
    exact_mod_cast this
  have hNpos : (0:ℝ) < (N:ℝ) := by linarith
  have hb1 : ‖(N:ℂ) ^ ((1:ℂ)/2 - s)‖ ≤ (N:ℝ) := by
    rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hNpos]
    calc (N:ℝ) ^ ((1:ℂ)/2 - s).re ≤ (N:ℝ) ^ (1:ℝ) := by
          apply Real.rpow_le_rpow_of_exponent_le hN1
          rw [Complex.sub_re]
          norm_num
          linarith
      _ = (N:ℝ) := Real.rpow_one _
  have hb2 := norm_rootNumber_le χ
  have hb4 : ‖DirichletCharacter.LFunction χ⁻¹ (1 - s)‖ ≤ 3 * (N:ℝ) * (2 + ‖s‖) := by
    have hinv1 : χ⁻¹ ≠ 1 := fun h => hχ (inv_eq_one.mp h)
    have hre : 0 < (1 - s : ℂ).re := by
      rw [Complex.sub_re, Complex.one_re]; linarith
    have hre' : (1 - s : ℂ).re = 1 - s.re := by
      rw [Complex.sub_re, Complex.one_re]
    have h := norm_LFunction_le_of_re_pos χ⁻¹ hinv1 hre
    have hfrac : 1 + 1 / (1 - s : ℂ).re ≤ 3 := by
      rw [hre']
      have hpos : (0:ℝ) < 1 - s.re := by linarith
      have : 1 / (1 - s.re) ≤ 2 := by
        rw [div_le_iff₀ hpos]; linarith
      linarith
    have hnorm1s : ‖(1 - s : ℂ)‖ ≤ 2 + ‖s‖ := by
      calc ‖(1 - s : ℂ)‖ ≤ ‖(1:ℂ)‖ + ‖s‖ := norm_sub_le _ _
        _ = 1 + ‖s‖ := by rw [norm_one]
        _ ≤ 2 + ‖s‖ := by linarith
    calc ‖DirichletCharacter.LFunction χ⁻¹ (1 - s)‖
        ≤ (N:ℝ) * ‖(1 - s : ℂ)‖ * (1 + 1 / (1 - s : ℂ).re) := h
      _ ≤ (N:ℝ) * (2 + ‖s‖) * 3 := by
          have hfr0 : (0:ℝ) ≤ 1 + 1 / (1 - s : ℂ).re := by
            rw [hre']
            have : (0:ℝ) < 1 - s.re := by linarith
            positivity
          have := mul_le_mul (mul_le_mul_of_nonneg_left hnorm1s hNpos.le) hfrac hfr0
            (by positivity : (0:ℝ) ≤ (N:ℝ) * (2 + ‖s‖))
          linarith [this]
      _ = 3 * (N:ℝ) * (2 + ‖s‖) := by ring
  have hfinal : ∀ T : ℂ, (T = Complex.sin (↑π * s / 2) ∨ T = Complex.cos (↑π * s / 2)) →
      ‖(N:ℂ) ^ ((1:ℂ)/2 - s) * DirichletCharacter.rootNumber χ *
        (Complex.Gammaℂ (1 - s) * T) * DirichletCharacter.LFunction χ⁻¹ (1 - s)‖
      ≤ 18 * (N:ℝ)^3 * (2 + ‖s‖)^2 := by
    intro T hT
    have hb3 := norm_GammaC_mul_trig_le h1 h2 hT
    rw [norm_mul, norm_mul, norm_mul]
    have hnn : (0:ℝ) ≤ 2 + ‖s‖ := by positivity
    calc ‖(N:ℂ) ^ ((1:ℂ)/2 - s)‖ * ‖DirichletCharacter.rootNumber χ‖ *
        ‖Complex.Gammaℂ (1 - s) * T‖ * ‖DirichletCharacter.LFunction χ⁻¹ (1 - s)‖
        ≤ (N:ℝ) * (N:ℝ) * (6 * (2 + ‖s‖)) * (3 * (N:ℝ) * (2 + ‖s‖)) := by
          gcongr
      _ = 18 * (N:ℝ)^3 * (2 + ‖s‖)^2 := by ring
  rcases χ.even_or_odd with hE | hO
  · rw [LFunction_left_even_m1 hχp hχ hE h2]
    exact hfinal _ (Or.inl rfl)
  · rw [LFunction_left_odd_m1 hχp hχ hO h2]
    exact hfinal _ (Or.inr rfl)
theorem norm_LFunction_le_of_neg_half_le_re {χ : DirichletCharacter ℂ N}
    (hχp : χ.IsPrimitive) (hχ : χ ≠ 1) {s : ℂ} (hs : -(1/2 : ℝ) ≤ s.re) :
    ‖DirichletCharacter.LFunction χ s‖ ≤ 18 * ((N:ℝ) * (2 + ‖s‖))^3 := by
  have hN1 : (1:ℝ) ≤ (N:ℝ) := by
    have := Nat.pos_of_ne_zero (NeZero.ne N)
    exact_mod_cast this
  have hb : (1:ℝ) ≤ 2 + ‖s‖ := by linarith [norm_nonneg s]
  have hbN : (1:ℝ) ≤ (N:ℝ) * (2 + ‖s‖) := by nlinarith
  have hN0 : (0:ℝ) ≤ (N:ℝ) := by linarith
  have hb0 : (0:ℝ) ≤ 2 + ‖s‖ := by linarith
  rcases le_or_gt s.re (1/2) with h | h
  · have hstrip := norm_LFunction_le_left_strip hχp hχ hs h
    calc ‖DirichletCharacter.LFunction χ s‖ ≤ 18 * (N:ℝ)^3 * (2 + ‖s‖)^2 := hstrip
      _ ≤ 18 * (N:ℝ)^3 * (2 + ‖s‖)^3 := by
          have hle : (2 + ‖s‖)^2 ≤ (2 + ‖s‖)^3 := pow_le_pow_right₀ hb (by norm_num)
          have hN3 : (0:ℝ) ≤ (N:ℝ)^3 := by positivity
          nlinarith
      _ = 18 * ((N:ℝ) * (2 + ‖s‖))^3 := by rw [mul_pow]; ring
  · have h4 : (1/4 : ℝ) ≤ s.re := by linarith
    have hq := norm_LFunction_le_of_one_quarter_le_re χ hχ h4
    have hx1 : (1:ℝ) ≤ ((N:ℝ) * (2 + ‖s‖))^2 := one_le_pow₀ hbN
    have hx0 : (0:ℝ) ≤ (N:ℝ) * (2 + ‖s‖) := by linarith
    calc ‖DirichletCharacter.LFunction χ s‖ ≤ 5 * (N:ℝ) * (2 + ‖s‖) := hq
      _ = 5 * ((N:ℝ) * (2 + ‖s‖)) := by ring
      _ ≤ 18 * (((N:ℝ) * (2 + ‖s‖)) * ((N:ℝ) * (2 + ‖s‖))^2) := by nlinarith
      _ = 18 * ((N:ℝ) * (2 + ‖s‖))^3 := by ring
end LeftStrip
end Carmichael
end
section
namespace Carmichael
open Complex Finset Filter Set
open scoped Real Topology
section Helpers
set_option maxHeartbeats 2000000 in
private lemma le_of_sq_le_sq' {A B : ℝ} (_hA : 0 ≤ A) (hB : 0 ≤ B) (h : A ^ 2 ≤ B ^ 2) :
    A ≤ B := by nlinarith
set_option maxHeartbeats 2000000 in
private lemma exp_one_le_three_m2 : Real.exp 1 ≤ 3 := Real.exp_one_lt_three.le
set_option maxHeartbeats 2000000 in
private lemma exp_four_le_m2 : Real.exp 4 ≤ 81 := by
  have h1 : Real.exp 1 ≤ 3 := exp_one_le_three_m2
  have h0 : (0:ℝ) ≤ Real.exp 1 := (Real.exp_pos 1).le
  have h2 : Real.exp 1 * Real.exp 1 ≤ 9 := by nlinarith
  have h02 : (0:ℝ) ≤ Real.exp 1 * Real.exp 1 := by positivity
  have h4 : Real.exp 4 = Real.exp 1 * Real.exp 1 * (Real.exp 1 * Real.exp 1) := by
    rw [← Real.exp_add, ← Real.exp_add]; norm_num
  calc Real.exp 4 = Real.exp 1 * Real.exp 1 * (Real.exp 1 * Real.exp 1) := h4
    _ ≤ 9 * 9 := mul_le_mul h2 h2 h02 (by norm_num)
    _ = 81 := by norm_num
set_option maxHeartbeats 2000000 in
private lemma one_add_abs_mul_exp_neg_sq_le_m2 (v : ℝ) : (1 + |v|) * Real.exp (-v ^ 2) ≤ 3 := by
  have h1 : 1 + |v| ≤ Real.exp |v| := by
    have := Real.add_one_le_exp |v|; linarith
  have h2 : (1 + |v|) * Real.exp (-v ^ 2) ≤ Real.exp |v| * Real.exp (-v ^ 2) :=
    mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
  have h3 : Real.exp |v| * Real.exp (-v ^ 2) = Real.exp (|v| + -v ^ 2) := by
    rw [← Real.exp_add]
  have h4 : |v| + -v ^ 2 ≤ 1 := by
    nlinarith [sq_abs v, sq_nonneg (|v| - 1/2)]
  calc (1 + |v|) * Real.exp (-v ^ 2) ≤ Real.exp (|v| + -v ^ 2) := by rw [← h3]; exact h2
    _ ≤ Real.exp 1 := Real.exp_le_exp.mpr h4
    _ ≤ 3 := exp_one_le_three_m2
set_option maxHeartbeats 2000000 in
private lemma norm_exp_sq_sub_m2 (z w : ℂ) :
    ‖Complex.exp ((z - w) ^ 2)‖ = Real.exp ((z.re - w.re) ^ 2 - (z.im - w.im) ^ 2) := by
  rw [Complex.norm_exp]
  congr 1
  rw [sq, Complex.mul_re, Complex.sub_re, Complex.sub_im]
  ring
set_option maxHeartbeats 2000000 in
private lemma norm_exp_mul_ofReal_m2 (u : ℂ) (c : ℝ) :
    ‖Complex.exp (u * (c : ℂ))‖ = Real.exp (u.re * c) := by
  rw [Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero]
set_option maxHeartbeats 2000000 in
private lemma two_add_abs_le_m2 (y y₀ : ℝ) : 2 + |y| ≤ (2 + |y₀|) * (1 + |y - y₀|) := by
  have hy : y = y₀ + (y - y₀) := by ring
  have h1 : |y| ≤ |y₀| + |y - y₀| := by
    calc |y| = |y₀ + (y - y₀)| := by rw [← hy]
      _ ≤ |y₀| + |y - y₀| := abs_add_le _ _
  nlinarith [abs_nonneg y₀, abs_nonneg (y - y₀),
    mul_nonneg (abs_nonneg y₀) (abs_nonneg (y - y₀))]
end Helpers
section GaussModulus
variable {N : ℕ} [NeZero N]
set_option maxHeartbeats 2000000 in
private lemma conj_stdAddChar (x : ZMod N) :
    (starRingEnd ℂ) (ZMod.stdAddChar x) = ZMod.stdAddChar (-x) := by
  have h : ‖ZMod.stdAddChar (N := N) x‖ = 1 := by
    rw [ZMod.stdAddChar_apply]
    exact Circle.norm_coe _
  rw [AddChar.map_neg_eq_inv, Complex.inv_eq_conj h]
set_option maxHeartbeats 2000000 in
omit [NeZero N] in
private lemma char_mul_conj_of_isUnit {χ : DirichletCharacter ℂ N} {x : ZMod N}
    (hx : IsUnit x) : χ x * (starRingEnd ℂ) (χ x) = 1 := by
  have h : ‖χ x‖ = 1 := by
    have := χ.unit_norm_eq_one hx.unit
    rwa [IsUnit.unit_spec] at this
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, h]
  norm_num
set_option maxHeartbeats 2000000 in
private lemma sum_char_mul_conj_eq (χ : DirichletCharacter ℂ N) :
    ∑ x : ZMod N, χ⁻¹ x * (starRingEnd ℂ) (χ⁻¹ x)
      = ∑ x : ZMod N, χ x * (starRingEnd ℂ) (χ x) := by
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : IsUnit x
  · rw [char_mul_conj_of_isUnit hx, char_mul_conj_of_isUnit hx]
  · rw [MulChar.map_nonunit χ hx, MulChar.map_nonunit χ⁻¹ hx]
set_option maxHeartbeats 2000000 in
private lemma sum_char_mul_conj_ne_zero (χ : DirichletCharacter ℂ N) :
    ∑ x : ZMod N, χ x * (starRingEnd ℂ) (χ x) ≠ 0 := by
  have hre : ∀ x : ZMod N, χ x * (starRingEnd ℂ) (χ x) = ((‖χ x‖ ^ 2 : ℝ) : ℂ) := by
    intro x
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hcast : ∑ x : ZMod N, χ x * (starRingEnd ℂ) (χ x)
      = ((∑ x : ZMod N, ‖χ x‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun x _ => hre x
  rw [hcast]
  have h1 : ‖χ (1 : ZMod N)‖ ^ 2 = 1 := by
    rw [map_one]
    norm_num
  have h2 : ‖χ (1 : ZMod N)‖ ^ 2 ≤ ∑ x : ZMod N, ‖χ x‖ ^ 2 :=
    Finset.single_le_sum (fun x _ => sq_nonneg ‖χ x‖) (Finset.mem_univ 1)
  rw [h1] at h2
  exact Complex.ofReal_ne_zero.mpr (by linarith)
set_option maxHeartbeats 2000000 in
lemma gaussSum_mul_conj {χ : DirichletCharacter ℂ N} (hχp : χ.IsPrimitive) :
    gaussSum χ ZMod.stdAddChar * (starRingEnd ℂ) (gaussSum χ ZMod.stdAddChar) = (N : ℂ) := by
  have hexpand : ∀ a : ZMod N,
      gaussSum χ (ZMod.stdAddChar.mulShift a) *
          (starRingEnd ℂ) (gaussSum χ (ZMod.stdAddChar.mulShift a))
        = ∑ x : ZMod N, ∑ y : ZMod N,
            χ x * (starRingEnd ℂ) (χ y) * ZMod.stdAddChar (a * (x - y)) := by
    intro a
    simp only [gaussSum]
    rw [map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    simp only [AddChar.mulShift_apply]
    rw [map_mul (starRingEnd ℂ) (χ y) (ZMod.stdAddChar (a * y)), conj_stdAddChar]
    have he : ZMod.stdAddChar (a * x) * ZMod.stdAddChar (-(a * y))
        = ZMod.stdAddChar (a * (x - y)) := by
      rw [← AddChar.map_add_eq_mul]
      congr 1
      ring
    calc χ x * ZMod.stdAddChar (a * x) *
          ((starRingEnd ℂ) (χ y) * ZMod.stdAddChar (-(a * y)))
        = χ x * (starRingEnd ℂ) (χ y) *
            (ZMod.stdAddChar (a * x) * ZMod.stdAddChar (-(a * y))) := by ring
      _ = χ x * (starRingEnd ℂ) (χ y) * ZMod.stdAddChar (a * (x - y)) := by rw [he]
  have hway2 : ∑ a : ZMod N,
      gaussSum χ (ZMod.stdAddChar.mulShift a) *
          (starRingEnd ℂ) (gaussSum χ (ZMod.stdAddChar.mulShift a))
        = (N : ℂ) * ∑ x : ZMod N, χ x * (starRingEnd ℂ) (χ x) := by
    have horth : ∀ w : ZMod N,
        ∑ a : ZMod N, ZMod.stdAddChar (a * w) = if w = 0 then (N : ℂ) else 0 := by
      intro w
      have h := AddChar.sum_mulShift w (ZMod.isPrimitive_stdAddChar N)
      rw [ZMod.card] at h
      push_cast at h
      exact h
    have hswap : ∀ x : ZMod N,
        ∑ a : ZMod N, ∑ y : ZMod N,
            χ x * (starRingEnd ℂ) (χ y) * ZMod.stdAddChar (a * (x - y))
          = ∑ y : ZMod N, χ x * (starRingEnd ℂ) (χ y) *
              ∑ a : ZMod N, ZMod.stdAddChar (a * (x - y)) := by
      intro x
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun y _ => by rw [Finset.mul_sum]
    have hcollapse : ∀ x : ZMod N,
        ∑ y : ZMod N, χ x * (starRingEnd ℂ) (χ y) *
            (if x - y = 0 then (N : ℂ) else 0)
          = χ x * (starRingEnd ℂ) (χ x) * (N : ℂ) := by
      intro x
      rw [Finset.sum_eq_single x]
      · rw [if_pos (sub_self x)]
      · intro y _ hyx
        rw [if_neg (sub_ne_zero.mpr (Ne.symm hyx)), mul_zero]
      · intro h
        exact absurd (Finset.mem_univ x) h
    calc ∑ a : ZMod N,
        gaussSum χ (ZMod.stdAddChar.mulShift a) *
          (starRingEnd ℂ) (gaussSum χ (ZMod.stdAddChar.mulShift a))
        = ∑ a : ZMod N, ∑ x : ZMod N, ∑ y : ZMod N,
            χ x * (starRingEnd ℂ) (χ y) * ZMod.stdAddChar (a * (x - y)) :=
          Finset.sum_congr rfl fun a _ => hexpand a
      _ = ∑ x : ZMod N, ∑ a : ZMod N, ∑ y : ZMod N,
            χ x * (starRingEnd ℂ) (χ y) * ZMod.stdAddChar (a * (x - y)) :=
          Finset.sum_comm
      _ = ∑ x : ZMod N, ∑ y : ZMod N, χ x * (starRingEnd ℂ) (χ y) *
            ∑ a : ZMod N, ZMod.stdAddChar (a * (x - y)) :=
          Finset.sum_congr rfl fun x _ => hswap x
      _ = ∑ x : ZMod N, ∑ y : ZMod N, χ x * (starRingEnd ℂ) (χ y) *
            (if x - y = 0 then (N : ℂ) else 0) :=
          Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by
            rw [horth (x - y)]
      _ = ∑ x : ZMod N, χ x * (starRingEnd ℂ) (χ x) * (N : ℂ) :=
          Finset.sum_congr rfl fun x _ => hcollapse x
      _ = (N : ℂ) * ∑ x : ZMod N, χ x * (starRingEnd ℂ) (χ x) := by
          rw [← Finset.sum_mul]
          ring
  have hway1 : ∑ a : ZMod N,
      gaussSum χ (ZMod.stdAddChar.mulShift a) *
          (starRingEnd ℂ) (gaussSum χ (ZMod.stdAddChar.mulShift a))
        = (∑ a : ZMod N, χ⁻¹ a * (starRingEnd ℂ) (χ⁻¹ a)) *
            (gaussSum χ ZMod.stdAddChar * (starRingEnd ℂ) (gaussSum χ ZMod.stdAddChar)) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [gaussSum_mulShift_of_isPrimitive ZMod.stdAddChar hχp a, map_mul]
    ring
  have hkey : (∑ x : ZMod N, χ x * (starRingEnd ℂ) (χ x)) *
      (gaussSum χ ZMod.stdAddChar * (starRingEnd ℂ) (gaussSum χ ZMod.stdAddChar))
      = (∑ x : ZMod N, χ x * (starRingEnd ℂ) (χ x)) * (N : ℂ) := by
    rw [← sum_char_mul_conj_eq χ, ← hway1, hway2, sum_char_mul_conj_eq χ]
    ring
  exact mul_left_cancel₀ (sum_char_mul_conj_ne_zero χ) hkey
set_option maxHeartbeats 2000000 in
lemma norm_gaussSum_sq {χ : DirichletCharacter ℂ N} (hχp : χ.IsPrimitive) :
    ‖gaussSum χ ZMod.stdAddChar‖ ^ 2 = (N : ℝ) := by
  have h := gaussSum_mul_conj hχp
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq] at h
  exact_mod_cast h
set_option maxHeartbeats 2000000 in
lemma norm_rootNumber_eq_one {χ : DirichletCharacter ℂ N} (hχp : χ.IsPrimitive) :
    ‖DirichletCharacter.rootNumber χ‖ = 1 := by
  classical
  have hN1 : (1:ℝ) ≤ (N:ℝ) := by
    have := Nat.pos_of_ne_zero (NeZero.ne N)
    exact_mod_cast this
  have hNpos : (0:ℝ) < (N:ℝ) := by linarith
  have hg : ‖gaussSum χ ZMod.stdAddChar‖ = (N : ℝ) ^ ((1:ℝ)/2) := by
    have hsq : ‖gaussSum χ ZMod.stdAddChar‖ ^ 2 = ((N:ℝ) ^ ((1:ℝ)/2)) ^ 2 := by
      rw [norm_gaussSum_sq hχp]
      rw [← Real.rpow_natCast ((N:ℝ) ^ ((1:ℝ)/2)) 2, ← Real.rpow_mul hNpos.le]
      norm_num
    have h1 : (0:ℝ) ≤ (N:ℝ) ^ ((1:ℝ)/2) := Real.rpow_nonneg hNpos.le _
    exact le_antisymm (le_of_sq_le_sq' (norm_nonneg _) h1 hsq.le)
      (le_of_sq_le_sq' h1 (norm_nonneg _) hsq.ge)
  rw [DirichletCharacter.rootNumber, norm_div, norm_div]
  have hI : ∀ b : ℕ, ‖(I : ℂ) ^ b‖ = 1 := fun b => by
    rw [norm_pow, Complex.norm_I, one_pow]
  have hNhalf : ‖((N : ℂ)) ^ ((1:ℂ)/2)‖ = (N:ℝ) ^ ((1:ℝ)/2) := by
    rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hNpos]
    norm_num
  have hpos : (0:ℝ) < (N:ℝ) ^ ((1:ℝ)/2) := Real.rpow_pos_of_pos hNpos _
  rw [hI, div_one, hNhalf, hg, div_self hpos.ne']
end GaussModulus
section RightEdge
variable {N : ℕ} [NeZero N]
set_option maxHeartbeats 2000000 in
lemma norm_LFunction_le_of_one_lt_re (χ : DirichletCharacter ℂ N) {z : ℂ} (hz : 1 < z.re) :
    ‖DirichletCharacter.LFunction χ z‖ ≤ 1 + 1 / (z.re - 1) := by
  rw [DirichletCharacter.LFunction_eq_LSeries χ hz]
  have hbound : ∀ n : ℕ, ‖LSeries.term (χ ·) z n‖ ≤ (n : ℝ) ^ (-z.re) := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [LSeries.term_zero, norm_zero, Nat.cast_zero,
        Real.zero_rpow (ne_of_lt (by linarith : -z.re < 0))]
    · rw [LSeries.term_of_ne_zero (Nat.pos_iff_ne_zero.mp hn), norm_div]
      have hn0 : (0:ℝ) < (n : ℝ) := by exact_mod_cast hn
      have hnorm : ‖((n : ℕ) : ℂ) ^ z‖ = (n : ℝ) ^ z.re := by
        rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn0]
      rw [hnorm, Real.rpow_neg hn0.le, div_eq_mul_inv]
      have h1 := χ.norm_le_one ((n : ℕ) : ZMod N)
      have h2 : (0:ℝ) ≤ ((n : ℝ) ^ z.re)⁻¹ := by positivity
      calc ‖χ ((n : ℕ) : ZMod N)‖ * ((n : ℝ) ^ z.re)⁻¹
          ≤ 1 * ((n : ℝ) ^ z.re)⁻¹ := mul_le_mul_of_nonneg_right h1 h2
        _ = ((n : ℝ) ^ z.re)⁻¹ := one_mul _
  have hmaj : Summable (fun n : ℕ => (n : ℝ) ^ (-z.re)) :=
    Real.summable_nat_rpow.mpr (by linarith)
  have hsumnorm : Summable fun n : ℕ => ‖LSeries.term (χ ·) z n‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hbound hmaj
  have htsum : ∑' n : ℕ, (n : ℝ) ^ (-z.re) ≤ 1 + 1 / (z.re - 1) := by
    apply Real.tsum_le_of_sum_range_le (fun n => Real.rpow_nonneg (Nat.cast_nonneg n) _)
    intro K
    have h := sum_range_rpow_le (σ := z.re - 1) (by linarith) K
    calc ∑ k ∈ range K, (k : ℝ) ^ (-z.re)
        = ∑ k ∈ range K, (k : ℝ) ^ (-(z.re - 1) - 1) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          congr 1
          ring
      _ ≤ 1 + 1 / (z.re - 1) := h
  calc ‖LSeries (χ ·) z‖ ≤ ∑' n, ‖LSeries.term (χ ·) z n‖ := norm_tsum_le_tsum_norm hsumnorm
    _ ≤ ∑' n : ℕ, (n : ℝ) ^ (-z.re) := hsumnorm.tsum_le_tsum hbound hmaj
    _ ≤ 1 + 1 / (z.re - 1) := htsum
end RightEdge
section GammaLineOne
set_option maxHeartbeats 2000000 in
lemma norm_Gamma_sq_of_re_one {v : ℝ} (hv : v ≠ 0) :
    ‖Complex.Gamma (1 + (v : ℂ) * I)‖ ^ 2 = π * v / Real.sinh (π * v) := by
  have hvC : (v : ℂ) * I ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr hv) Complex.I_ne_zero
  have hconj : (starRingEnd ℂ) (1 + (v : ℂ) * I) = 1 - (v : ℂ) * I := by
    rw [map_add, map_one, map_mul, Complex.conj_ofReal, Complex.conj_I]
    ring
  have hmul : Complex.Gamma (1 + (v : ℂ) * I) *
      (starRingEnd ℂ) (Complex.Gamma (1 + (v : ℂ) * I))
      = ((‖Complex.Gamma (1 + (v : ℂ) * I)‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hGconj : (starRingEnd ℂ) (Complex.Gamma (1 + (v : ℂ) * I))
      = Complex.Gamma (1 - (v : ℂ) * I) := by
    rw [← Complex.Gamma_conj, hconj]
  have hΓ1 : Complex.Gamma (1 + (v : ℂ) * I)
      = ((v : ℂ) * I) * Complex.Gamma ((v : ℂ) * I) := by
    rw [show (1 : ℂ) + (v : ℂ) * I = ((v : ℂ) * I) + 1 from by ring,
      Complex.Gamma_add_one _ hvC]
  have hrefl : Complex.Gamma ((v : ℂ) * I) * Complex.Gamma (1 - (v : ℂ) * I)
      = ↑π / Complex.sin (↑π * ((v : ℂ) * I)) := Complex.Gamma_mul_Gamma_one_sub _
  have hsin : Complex.sin (↑π * ((v : ℂ) * I)) = ((Real.sinh (π * v) : ℝ) : ℂ) * I := by
    rw [show ↑π * ((v : ℂ) * I) = ((π * v : ℝ) : ℂ) * I from by push_cast; ring,
      Complex.sin_mul_I, ← Complex.ofReal_sinh]
  have hsinh0 : Real.sinh (π * v) ≠ 0 := by
    intro h
    have h2 : π * v = 0 := Real.sinh_eq_zero.mp h
    rcases mul_eq_zero.mp h2 with h3 | h3
    · exact Real.pi_ne_zero h3
    · exact hv h3
  have hchain : ((‖Complex.Gamma (1 + (v : ℂ) * I)‖ ^ 2 : ℝ) : ℂ)
      = ((π * v / Real.sinh (π * v) : ℝ) : ℂ) := by
    rw [← hmul, hGconj, hΓ1, mul_assoc, hrefl, hsin]
    have hI : (I : ℂ) ≠ 0 := Complex.I_ne_zero
    have hs : ((Real.sinh (π * v) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsinh0
    push_cast
    field_simp
  exact_mod_cast hchain
set_option maxHeartbeats 2000000 in
private lemma norm_sin_pi_shift_le (a : ℝ) (z : ℂ) :
    ‖Complex.sin (↑π * (z + ↑a) / 2)‖ ≤ Real.exp (π * |z.im| / 2) := by
  refine (norm_sin_le_exp _).trans (le_of_eq ?_)
  congr 1
  have h2 : ↑π * (z + ↑a) / 2 = ↑(π / 2) * (z + ↑a) := by push_cast; ring
  rw [h2, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_im,
    Complex.ofReal_im, add_zero, zero_mul, add_zero]
  rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < π / 2)]
  ring
set_option maxHeartbeats 2000000 in
lemma norm_Gamma_one_sub_mul_sin_line_zero (a : ℝ) {z : ℂ} (hz : z.re = 0) :
    ‖Complex.Gamma (1 - z) * Complex.sin (↑π * (z + ↑a) / 2)‖
      ≤ 3 * (2 + |z.im|) ^ ((1:ℝ)/2) := by
  have hy0 : (0:ℝ) ≤ |z.im| := abs_nonneg _
  have hrpow1 : (1:ℝ) ≤ (2 + |z.im|) ^ ((1:ℝ)/2) :=
    Real.one_le_rpow (by linarith) (by norm_num)
  have hrpow0 : (0:ℝ) ≤ (2 + |z.im|) ^ ((1:ℝ)/2) := by linarith
  rcases eq_or_ne z.im 0 with hy | hy
  ·
    have h1z : (1 : ℂ) - z = 1 := by
      apply Complex.ext
      · simp [hz]
      · simp [hy]
    rw [h1z, Complex.Gamma_one, one_mul]
    calc ‖Complex.sin (↑π * (z + ↑a) / 2)‖ ≤ Real.exp (π * |z.im| / 2) :=
          norm_sin_pi_shift_le a z
      _ = 1 := by rw [hy]; simp
      _ ≤ 3 * (2 + |z.im|) ^ ((1:ℝ)/2) := by nlinarith
  ·
    have h1z : (1 : ℂ) - z = 1 + ((-z.im : ℝ) : ℂ) * I := by
      apply Complex.ext
      · simp [hz]
      · simp
    have hΓsq : ‖Complex.Gamma (1 - z)‖ ^ 2 = π * z.im / Real.sinh (π * z.im) := by
      rw [h1z, norm_Gamma_sq_of_re_one (neg_ne_zero.mpr hy)]
      rw [mul_neg, Real.sinh_neg, neg_div_neg_eq]
    have hu0 : 0 < |z.im| := abs_pos.mpr hy
    have huval : π * z.im / Real.sinh (π * z.im) = π * |z.im| / Real.sinh (π * |z.im|) := by
      rcases abs_cases z.im with ⟨h1, _⟩ | ⟨h1, _⟩
      · rw [h1]
      · rw [h1, mul_neg, Real.sinh_neg, neg_div_neg_eq]
    have hkey : π * |z.im| * Real.exp (π * |z.im|)
        ≤ (1 + 2 * (π * |z.im|)) * Real.sinh (π * |z.im|) := by
      set X : ℝ := π * |z.im| with hX
      have hX0 : 0 < X := by positivity
      set A : ℝ := Real.exp X with hA
      have hA0 : 0 < A := Real.exp_pos X
      have hE : 1 + 2 * X ≤ A * A := by
        have h1 : 1 + 2 * X ≤ Real.exp (2 * X) := by
          have := Real.add_one_le_exp (2 * X); linarith
        have h2 : Real.exp (2 * X) = A * A := by
          rw [hA, ← Real.exp_add]; congr 1; ring
        rw [h2] at h1
        exact h1
      have hgoal2 : 2 * X * (A * A) ≤ (1 + 2 * X) * (A * A - 1) := by nlinarith
      have hsinh' : Real.sinh X = (A * A - 1) / (2 * A) := by
        rw [Real.sinh_eq, Real.exp_neg, ← hA]
        field_simp
      rw [hsinh']
      rw [show X * A = (2 * X * (A * A)) / (2 * A) from by field_simp]
      calc (2 * X * (A * A)) / (2 * A) ≤ ((1 + 2 * X) * (A * A - 1)) / (2 * A) := by
            gcongr
      _ = (1 + 2 * X) * ((A * A - 1) / (2 * A)) := by ring
    have hsinh0 : 0 < Real.sinh (π * |z.im|) := by
      rw [Real.sinh_pos_iff]
      positivity
    have hsin := norm_sin_pi_shift_le a z
    have hsin2 : ‖Complex.sin (↑π * (z + ↑a) / 2)‖ ^ 2 ≤ Real.exp (π * |z.im|) := by
      have h2 : Real.exp (π * |z.im| / 2) ^ 2 = Real.exp (π * |z.im|) := by
        rw [sq, ← Real.exp_add]
        congr 1
        ring
      nlinarith [norm_nonneg (Complex.sin (↑π * (z + ↑a) / 2)),
        Real.exp_pos (π * |z.im| / 2)]
    have hsq : (‖Complex.Gamma (1 - z)‖ * ‖Complex.sin (↑π * (z + ↑a) / 2)‖) ^ 2
        ≤ 1 + 2 * (π * |z.im|) := by
      rw [mul_pow, hΓsq, huval]
      have h1 : π * |z.im| / Real.sinh (π * |z.im|) *
          ‖Complex.sin (↑π * (z + ↑a) / 2)‖ ^ 2
          ≤ π * |z.im| / Real.sinh (π * |z.im|) * Real.exp (π * |z.im|) :=
        mul_le_mul_of_nonneg_left hsin2 (by positivity)
      have h2 : π * |z.im| / Real.sinh (π * |z.im|) * Real.exp (π * |z.im|)
          ≤ 1 + 2 * (π * |z.im|) := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hsinh0]
        linarith [hkey]
      linarith
    have hfin : (3 * (2 + |z.im|) ^ ((1:ℝ)/2)) ^ 2 = 9 * (2 + |z.im|) := by
      rw [mul_pow]
      have h1 : ((2 + |z.im|) ^ ((1:ℝ)/2)) ^ 2 = 2 + |z.im| := by
        rw [← Real.rpow_natCast ((2 + |z.im|) ^ ((1:ℝ)/2)) 2,
          ← Real.rpow_mul (by linarith : (0:ℝ) ≤ 2 + |z.im|)]
        norm_num
      rw [h1]
      norm_num
    have hle : 1 + 2 * (π * |z.im|) ≤ 9 * (2 + |z.im|) := by
      nlinarith [Real.pi_le_four, hu0]
    rw [norm_mul]
    apply le_of_sq_le_sq' (by positivity) (by positivity)
    calc (‖Complex.Gamma (1 - z)‖ * ‖Complex.sin (↑π * (z + ↑a) / 2)‖) ^ 2
        ≤ 1 + 2 * (π * |z.im|) := hsq
      _ ≤ 9 * (2 + |z.im|) := hle
      _ = (3 * (2 + |z.im|) ^ ((1:ℝ)/2)) ^ 2 := hfin.symm
end GammaLineOne
section Growth
set_option maxHeartbeats 2000000 in
private lemma isBigO_double_exp_m2 {P : ℝ} (hP : 1 ≤ P) {f : ℂ → ℂ} {S : Set ℂ}
    (hf : ∀ z ∈ S, ‖f z‖ ≤ P * (4 + |z.im|) ^ 3) :
    f =O[comap (_root_.abs ∘ Complex.im) atTop ⊓ 𝓟 S]
      (fun z : ℂ => Real.exp ((Real.log P + 12) * Real.exp |z.im|)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨1, ?_⟩
  rw [Filter.eventually_inf_principal]
  apply Filter.Eventually.of_forall
  intro z hz
  rw [one_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  refine (hf z hz).trans ?_
  have hu0 : (0:ℝ) ≤ |z.im| := abs_nonneg _
  have hP0 : (0:ℝ) < P := by linarith
  have hlogP : 0 ≤ Real.log P := Real.log_nonneg hP
  have h4u : (0:ℝ) < 4 + |z.im| := by linarith
  have hlog : Real.log (4 + |z.im|) ≤ 3 + |z.im| := by
    have := Real.log_le_sub_one_of_pos h4u
    linarith
  have hexpu : 1 ≤ Real.exp |z.im| := Real.one_le_exp hu0
  have huexp : |z.im| ≤ Real.exp |z.im| := by
    have := Real.add_one_le_exp |z.im|
    linarith
  have heq : P * (4 + |z.im|) ^ 3
      = Real.exp (Real.log P + 3 * Real.log (4 + |z.im|)) := by
    rw [Real.exp_add, Real.exp_log hP0]
    congr 1
    rw [show (3:ℝ) * Real.log (4 + |z.im|) = ((3:ℕ) : ℝ) * Real.log (4 + |z.im|) from
      by norm_num, ← Real.log_pow, Real.exp_log (by positivity)]
  rw [heq]
  apply Real.exp_le_exp.mpr
  nlinarith [mul_nonneg hlogP (sub_nonneg.mpr hexpu)]
end Growth
section GammaInterp
set_option maxHeartbeats 2000000 in
lemma norm_Gamma_one_sub_mul_sin_interp (a : ℝ) {w : ℂ}
    (h1 : -(1/2 : ℝ) ≤ w.re) (h2 : w.re ≤ 0) :
    ‖Complex.Gamma (1 - w) * Complex.sin (↑π * (w + ↑a) / 2)‖
      ≤ 34 * (2 + |w.im|) ^ ((1:ℝ)/2 - w.re) := by
  set q : ℝ := 2 + |w.im| with hqdef
  have hq2 : (2:ℝ) ≤ q := by
    rw [hqdef]
    linarith [abs_nonneg w.im]
  have hq0 : (0:ℝ) < q := by linarith
  have hq1 : (1:ℝ) ≤ q := by linarith
  have hlogq : (0:ℝ) ≤ Real.log q := Real.log_nonneg hq1
  have hqq : q * q ^ (-(1/2 : ℝ)) = q ^ ((1:ℝ)/2) := by
    nth_rewrite 1 [← Real.rpow_one q]
    rw [← Real.rpow_add hq0]
    norm_num
  set G : ℂ → ℂ := fun z => Complex.Gamma (1 - z) * Complex.sin (↑π * (z + ↑a) / 2) *
    (Complex.exp ((z - w) ^ 2) * Complex.exp (z * (Real.log q : ℂ))) with hG
  have hnormG : ∀ z : ℂ, ‖G z‖
      = ‖Complex.Gamma (1 - z) * Complex.sin (↑π * (z + ↑a) / 2)‖ *
        (Real.exp ((z.re - w.re) ^ 2 - (z.im - w.im) ^ 2) *
          Real.exp (z.re * Real.log q)) := by
    intro z
    rw [hG]
    simp only []
    rw [norm_mul,
      norm_mul (Complex.exp ((z - w) ^ 2)) (Complex.exp (z * (Real.log q : ℂ))),
      norm_exp_sq_sub_m2, norm_exp_mul_ofReal_m2]
  have hgaussE : ∀ x y : ℝ, (x - w.re) ^ 2 ≤ 1 →
      Real.exp ((x - w.re) ^ 2 - (y - w.im) ^ 2)
        ≤ 3 * Real.exp (-(y - w.im) ^ 2) := by
    intro x y hre
    rw [show (x - w.re) ^ 2 - (y - w.im) ^ 2
        = (x - w.re) ^ 2 + -(y - w.im) ^ 2 from by ring, Real.exp_add]
    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    calc Real.exp ((x - w.re) ^ 2) ≤ Real.exp 1 := Real.exp_le_exp.mpr hre
      _ ≤ 3 := exp_one_le_three_m2
  have main : ‖G w‖ ≤ 34 * q ^ ((1:ℝ)/2) := by
    apply PhragmenLindelof.vertical_strip (a := -(1/2 : ℝ)) (b := (0:ℝ))
      (C := 34 * q ^ ((1:ℝ)/2))
    · have hdiff : DifferentiableOn ℂ G {z : ℂ | z.re < 1} := by
        intro z hz
        have hz1 : z.re < 1 := hz
        have hΓ : DifferentiableAt ℂ (fun x : ℂ => Complex.Gamma (1 - x)) z := by
          have hne : ∀ m : ℕ, 1 - z ≠ -m := by
            intro m h
            have := congrArg Complex.re h
            simp at this
            have hm : (0:ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
            linarith
          exact (Complex.differentiableAt_Gamma _ hne).comp z (by fun_prop)
        have hsin : DifferentiableAt ℂ (fun x : ℂ => Complex.sin (↑π * (x + ↑a) / 2)) z := by
          apply Complex.differentiable_sin.differentiableAt.comp
          fun_prop
        have hexp1 : DifferentiableAt ℂ (fun x : ℂ => Complex.exp ((x - w) ^ 2)) z := by
          apply Complex.differentiable_exp.differentiableAt.comp
          fun_prop
        have hexp2 : DifferentiableAt ℂ
            (fun x : ℂ => Complex.exp (x * (Real.log q : ℂ))) z := by
          apply Complex.differentiable_exp.differentiableAt.comp
          fun_prop
        exact ((hΓ.mul hsin).mul (hexp1.mul hexp2)).differentiableWithinAt
      apply DifferentiableOn.diffContOnCl
      refine hdiff.mono ?_
      have hsub : closure (Complex.re ⁻¹' (Set.Ioo (-(1/2:ℝ)) 0))
          ⊆ Complex.re ⁻¹' (Set.Icc (-(1/2:ℝ)) 0) :=
        closure_minimal (Set.preimage_mono Set.Ioo_subset_Icc_self)
          (isClosed_Icc.preimage Complex.continuous_re)
      refine hsub.trans ?_
      intro z hz
      have := hz.2
      show z.re < 1
      linarith
    · refine ⟨1, ?_, Real.log 9 + 12, ?_⟩
      · rw [show (0:ℝ) - -(1/2) = 1/2 from by norm_num, lt_div_iff₀ (by norm_num : (0:ℝ) < 1/2)]
        nlinarith [Real.pi_gt_three]
      · have hb : ∀ z ∈ Complex.re ⁻¹' (Set.Ioo (-(1/2:ℝ)) 0),
            ‖G z‖ ≤ 9 * (4 + |z.im|) ^ 3 := by
          intro z hz
          have hz1 : -(1/2:ℝ) < z.re := hz.1
          have hz2 : z.re < 0 := hz.2
          rw [hnormG z]
          have hF : ‖Complex.Gamma (1 - z) * Complex.sin (↑π * (z + ↑a) / 2)‖
              ≤ 3 * (2 + ‖z‖) := norm_Gamma_one_sub_mul_sin_le a hz1.le (by linarith)
          have hE1 : Real.exp ((z.re - w.re) ^ 2 - (z.im - w.im) ^ 2) ≤ 3 := by
            calc Real.exp ((z.re - w.re) ^ 2 - (z.im - w.im) ^ 2) ≤ Real.exp 1 := by
                  apply Real.exp_le_exp.mpr
                  nlinarith [sq_nonneg (z.im - w.im)]
              _ ≤ 3 := exp_one_le_three_m2
          have hE2 : Real.exp (z.re * Real.log q) ≤ 1 := by
            rw [show (1:ℝ) = Real.exp 0 from Real.exp_zero.symm]
            apply Real.exp_le_exp.mpr
            exact mul_nonpos_iff.mpr (Or.inr ⟨hz2.le, hlogq⟩)
          have hzn : 2 + ‖z‖ ≤ 4 + |z.im| := by
            have h := Complex.norm_le_abs_re_add_abs_im z
            have h2 : |z.re| ≤ 2 := by
              rw [abs_le]
              constructor <;> linarith
            linarith
          have hcube : (4:ℝ) + |z.im| ≤ (4 + |z.im|) ^ 3 := by
            have h1 : (1:ℝ) ≤ 4 + |z.im| := by linarith [abs_nonneg z.im]
            calc (4:ℝ) + |z.im| = (4 + |z.im|) ^ 1 := (pow_one _).symm
              _ ≤ (4 + |z.im|) ^ 3 := pow_le_pow_right₀ h1 (by norm_num)
          calc ‖Complex.Gamma (1 - z) * Complex.sin (↑π * (z + ↑a) / 2)‖ *
              (Real.exp ((z.re - w.re) ^ 2 - (z.im - w.im) ^ 2) *
                Real.exp (z.re * Real.log q))
              ≤ (3 * (2 + ‖z‖)) * (3 * 1) := by
                apply mul_le_mul hF _ (by positivity) (by positivity)
                exact mul_le_mul hE1 hE2 (Real.exp_pos _).le (by norm_num)
            _ = 9 * (2 + ‖z‖) := by ring
            _ ≤ 9 * (4 + |z.im|) := by linarith
            _ ≤ 9 * (4 + |z.im|) ^ 3 := by linarith
        simpa only [one_mul] using isBigO_double_exp_m2 (by norm_num : (1:ℝ) ≤ 9) hb
    · intro z hz
      rw [hnormG z, hz]
      have hpow : Real.exp (-(1/2) * Real.log q) = q ^ (-(1/2 : ℝ)) := by
        rw [Real.rpow_def_of_pos hq0, mul_comm]
      rw [hpow]
      have hF : ‖Complex.Gamma (1 - z) * Complex.sin (↑π * (z + ↑a) / 2)‖
          ≤ (15/4) * (q * (1 + |z.im - w.im|)) := by
        have hFs := norm_Gamma_one_sub_mul_sin_le a hz.symm.le
          (by rw [hz]; norm_num : z.re ≤ 1/2)
        have hzn : ‖z‖ ≤ 1/2 + |z.im| := by
          have h := Complex.norm_le_abs_re_add_abs_im z
          rw [hz] at h
          have h2 : |(-(1/2) : ℝ)| = 1/2 := by norm_num
          rw [h2] at h
          exact h
        calc ‖Complex.Gamma (1 - z) * Complex.sin (↑π * (z + ↑a) / 2)‖
            ≤ 3 * (2 + ‖z‖) := hFs
          _ ≤ 3 * (2 + (1/2 + |z.im|)) := by linarith
          _ ≤ (15/4) * (2 + |z.im|) := by nlinarith [abs_nonneg z.im]
          _ ≤ (15/4) * (q * (1 + |z.im - w.im|)) := by
              apply mul_le_mul_of_nonneg_left _ (by norm_num)
              rw [hqdef]
              exact two_add_abs_le_m2 z.im w.im
      have hE1 : Real.exp ((-(1/2) - w.re) ^ 2 - (z.im - w.im) ^ 2)
          ≤ 3 * Real.exp (-(z.im - w.im) ^ 2) :=
        hgaussE (-(1/2)) z.im (by nlinarith)
      calc ‖Complex.Gamma (1 - z) * Complex.sin (↑π * (z + ↑a) / 2)‖ *
          (Real.exp ((-(1/2) - w.re) ^ 2 - (z.im - w.im) ^ 2) * q ^ (-(1/2 : ℝ)))
          ≤ ((15/4) * (q * (1 + |z.im - w.im|))) *
              ((3 * Real.exp (-(z.im - w.im) ^ 2)) * q ^ (-(1/2 : ℝ))) := by
            apply mul_le_mul hF _ (by positivity) (by positivity)
            exact mul_le_mul_of_nonneg_right hE1 (Real.rpow_nonneg hq0.le _)
        _ = (45/4) * ((1 + |z.im - w.im|) * Real.exp (-(z.im - w.im) ^ 2)) *
              (q * q ^ (-(1/2 : ℝ))) := by ring
        _ ≤ (45/4) * 3 * (q * q ^ (-(1/2 : ℝ))) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            exact mul_le_mul_of_nonneg_left (one_add_abs_mul_exp_neg_sq_le_m2 _) (by norm_num)
        _ = (135/4) * q ^ ((1:ℝ)/2) := by rw [hqq]; ring
        _ ≤ 34 * q ^ ((1:ℝ)/2) := by
            apply mul_le_mul_of_nonneg_right (by norm_num) (Real.rpow_nonneg hq0.le _)
    · intro z hz
      rw [hnormG z, hz, zero_mul, Real.exp_zero, mul_one]
      have hF := norm_Gamma_one_sub_mul_sin_line_zero a hz
      have hchain : (2 + |z.im|) ^ ((1:ℝ)/2)
          ≤ q ^ ((1:ℝ)/2) * (1 + |z.im - w.im|) := by
        calc (2 + |z.im|) ^ ((1:ℝ)/2)
            ≤ (q * (1 + |z.im - w.im|)) ^ ((1:ℝ)/2) := by
              apply Real.rpow_le_rpow (by positivity) _ (by norm_num)
              rw [hqdef]
              exact two_add_abs_le_m2 z.im w.im
          _ = q ^ ((1:ℝ)/2) * (1 + |z.im - w.im|) ^ ((1:ℝ)/2) :=
              Real.mul_rpow hq0.le (by positivity)
          _ ≤ q ^ ((1:ℝ)/2) * (1 + |z.im - w.im|) := by
              have h1v : (1:ℝ) ≤ 1 + |z.im - w.im| := by linarith [abs_nonneg (z.im - w.im)]
              have h2v : (1 + |z.im - w.im|) ^ ((1:ℝ)/2) ≤ (1 + |z.im - w.im|) ^ (1:ℝ) :=
                Real.rpow_le_rpow_of_exponent_le h1v (by norm_num)
              rw [Real.rpow_one] at h2v
              exact mul_le_mul_of_nonneg_left h2v (Real.rpow_nonneg hq0.le _)
      have hE1 : Real.exp ((0 - w.re) ^ 2 - (z.im - w.im) ^ 2)
          ≤ 3 * Real.exp (-(z.im - w.im) ^ 2) :=
        hgaussE 0 z.im (by nlinarith)
      calc ‖Complex.Gamma (1 - z) * Complex.sin (↑π * (z + ↑a) / 2)‖ *
          Real.exp ((0 - w.re) ^ 2 - (z.im - w.im) ^ 2)
          ≤ (3 * (q ^ ((1:ℝ)/2) * (1 + |z.im - w.im|))) *
              (3 * Real.exp (-(z.im - w.im) ^ 2)) := by
            apply mul_le_mul _ hE1 (Real.exp_pos _).le (by positivity)
            exact hF.trans (mul_le_mul_of_nonneg_left hchain (by norm_num))
        _ = 9 * q ^ ((1:ℝ)/2) *
              ((1 + |z.im - w.im|) * Real.exp (-(z.im - w.im) ^ 2)) := by ring
        _ ≤ 9 * q ^ ((1:ℝ)/2) * 3 := by
            apply mul_le_mul_of_nonneg_left (one_add_abs_mul_exp_neg_sq_le_m2 _) (by positivity)
        _ = 27 * q ^ ((1:ℝ)/2) := by ring
        _ ≤ 34 * q ^ ((1:ℝ)/2) := by
            apply mul_le_mul_of_nonneg_right (by norm_num) (Real.rpow_nonneg hq0.le _)
    · exact h1
    · exact h2
  have hqw : Real.exp (w.re * Real.log q) = q ^ w.re := by
    rw [Real.rpow_def_of_pos hq0, mul_comm]
  have hGw : ‖G w‖ = ‖Complex.Gamma (1 - w) * Complex.sin (↑π * (w + ↑a) / 2)‖ *
      q ^ w.re := by
    rw [hnormG w, show (w.re - w.re) ^ 2 - (w.im - w.im) ^ 2 = 0 from by ring,
      Real.exp_zero, one_mul, hqw]
  rw [hGw] at main
  have hqw0 : (0:ℝ) < q ^ w.re := Real.rpow_pos_of_pos hq0 _
  have hle : ‖Complex.Gamma (1 - w) * Complex.sin (↑π * (w + ↑a) / 2)‖ * q ^ w.re
      ≤ (34 * (2 + |w.im|) ^ ((1:ℝ)/2 - w.re)) * q ^ w.re := by
    rw [mul_assoc, ← hqdef, ← Real.rpow_add hq0,
      show (1:ℝ)/2 - w.re + w.re = 1/2 from by ring]
    exact main
  exact le_of_mul_le_mul_right hle hqw0
end GammaInterp
section LeftEdge
variable {N : ℕ} [NeZero N]
set_option maxHeartbeats 2000000 in
private lemma norm_GammaC_mul_trig_interp {z : ℂ} (h1 : -(1/2 : ℝ) ≤ z.re) (h2 : z.re ≤ 0)
    {T : ℂ} (hT : T = Complex.sin (↑π * z / 2) ∨ T = Complex.cos (↑π * z / 2)) :
    ‖Complex.Gammaℂ (1 - z) * T‖ ≤ 12 * (2 + |z.im|) ^ ((1:ℝ)/2 - z.re) := by
  have hπ : (0:ℝ) < π := Real.pi_pos
  have hrp : (0:ℝ) ≤ (2 + |z.im|) ^ ((1:ℝ)/2 - z.re) :=
    Real.rpow_nonneg (by positivity) _
  have hstrip : ‖Complex.Gamma (1 - z) * T‖ ≤ 34 * (2 + |z.im|) ^ ((1:ℝ)/2 - z.re) := by
    rcases hT with rfl | rfl
    · have h := norm_Gamma_one_sub_mul_sin_interp 0 h1 h2
      rw [show ((0:ℝ) : ℂ) = 0 from by norm_num, add_zero] at h
      exact h
    · have h := norm_Gamma_one_sub_mul_sin_interp 1 h1 h2
      rw [show ↑π * (z + ((1:ℝ) : ℂ)) / 2 = ↑π/2 - -(↑π * z / 2) from by push_cast; ring,
        Complex.sin_pi_div_two_sub, Complex.cos_neg] at h
      exact h
  have hpow : ‖((2:ℂ) * ↑π) ^ (-(1 - z))‖ ≤ (2*π)⁻¹ := by
    rw [show ((2:ℂ) * ↑π) = (((2 * π : ℝ)) : ℂ) from by push_cast; ring,
      Complex.norm_cpow_eq_rpow_re_of_pos (by positivity)]
    have h2π : (1:ℝ) ≤ 2*π := by nlinarith [Real.two_le_pi]
    have hre : (-(1-z)).re ≤ -1 := by
      simp only [Complex.neg_re, Complex.sub_re, Complex.one_re]
      linarith
    calc (2*π) ^ (-(1-z)).re ≤ (2*π) ^ (-1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le h2π hre
      _ = (2*π)⁻¹ := Real.rpow_neg_one _
  have hexpand : Complex.Gammaℂ (1 - z) * T
      = 2 * (((2:ℂ) * ↑π) ^ (-(1 - z))) * (Complex.Gamma (1 - z) * T) := by
    rw [Complex.Gammaℂ_def]
    ring
  rw [hexpand, norm_mul, norm_mul, show ‖(2:ℂ)‖ = 2 from by norm_num]
  calc 2 * ‖((2:ℂ) * ↑π) ^ (-(1 - z))‖ * ‖Complex.Gamma (1 - z) * T‖
      ≤ 2 * (2*π)⁻¹ * (34 * (2 + |z.im|) ^ ((1:ℝ)/2 - z.re)) := by
        apply mul_le_mul _ hstrip (norm_nonneg _) (by positivity)
        exact mul_le_mul_of_nonneg_left hpow (by norm_num)
    _ = (34/π) * (2 + |z.im|) ^ ((1:ℝ)/2 - z.re) := by
        field_simp
    _ ≤ 12 * (2 + |z.im|) ^ ((1:ℝ)/2 - z.re) := by
        apply mul_le_mul_of_nonneg_right _ hrp
        rw [div_le_iff₀ hπ]
        nlinarith [Real.pi_gt_three]
set_option maxHeartbeats 2000000 in
omit [NeZero N] in
private lemma inv_mul_neg_one_m2 (χ : DirichletCharacter ℂ N) :
    χ (-1) * χ⁻¹ (-1) = 1 := by
  have h : (χ * χ⁻¹) (-1) = 1 := by
    rw [mul_inv_cancel]
    exact MulChar.one_apply isUnit_one.neg
  rwa [MulChar.mul_apply] at h
set_option maxHeartbeats 2000000 in
omit [NeZero N] in
private lemma even_inv_m2 {χ : DirichletCharacter ℂ N} (h : χ.Even) : (χ⁻¹).Even := by
  have := inv_mul_neg_one_m2 χ
  rw [h] at this
  rwa [one_mul] at this
set_option maxHeartbeats 2000000 in
omit [NeZero N] in
private lemma odd_inv_m2 {χ : DirichletCharacter ℂ N} (h : χ.Odd) : (χ⁻¹).Odd := by
  have hmul := inv_mul_neg_one_m2 χ
  rw [h] at hmul
  show χ⁻¹ (-1) = -1
  linear_combination -hmul
set_option maxHeartbeats 2000000 in
private lemma one_sub_ne_neg_nat_m2 {s : ℂ} (hs : s.re ≤ 1/2) :
    ∀ n : ℕ, (1:ℂ) - s ≠ -n := by
  intro n h
  have := congrArg Complex.re h
  simp only [Complex.sub_re, Complex.one_re, Complex.neg_re, Complex.natCast_re] at this
  have hn : (0:ℝ) ≤ (n:ℝ) := Nat.cast_nonneg n
  linarith
set_option maxHeartbeats 2000000 in
private lemma LFunction_left_even_m2 {χ : DirichletCharacter ℂ N} (hχp : χ.IsPrimitive)
    (hχ : χ ≠ 1) (hE : χ.Even) {s : ℂ} (hs : s.re ≤ 1/2) :
    DirichletCharacter.LFunction χ s
      = (N:ℂ) ^ ((1:ℂ)/2 - s) * DirichletCharacter.rootNumber χ *
        (Complex.Gammaℂ (1 - s) * Complex.sin (↑π * s / 2)) *
        DirichletCharacter.LFunction χ⁻¹ (1 - s) := by
  have hN : N ≠ 1 := fun h => hχ (χ.level_one' h)
  have hre1s : 0 < (1 - s : ℂ).re := by
    rw [Complex.sub_re, Complex.one_re]; linarith
  have hEinv : (χ⁻¹).Even := even_inv_m2 hE
  have hΓne : Complex.Gammaℝ (1 - s) ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos hre1s
  have hΛinv : DirichletCharacter.completedLFunction χ⁻¹ (1 - s)
      = DirichletCharacter.LFunction χ⁻¹ (1 - s) * Complex.Gammaℝ (1 - s) := by
    have h := DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ⁻¹ (1 - s) (Or.inr hN)
    rw [hEinv.gammaFactor_def] at h
    rw [h, div_mul_cancel₀ _ hΓne]
  have hFE : DirichletCharacter.completedLFunction χ s
      = (N:ℂ) ^ ((1:ℂ)/2 - s) * DirichletCharacter.rootNumber χ *
        DirichletCharacter.completedLFunction χ⁻¹ (1 - s) := by
    have h := hχp.completedLFunction_one_sub (1 - s)
    rw [sub_sub_cancel] at h
    rw [show ((1:ℂ) - s - 1/2) = (1:ℂ)/2 - s from by ring] at h
    exact h
  have hrefl : (Complex.Gammaℝ s)⁻¹
      = Complex.Gammaℂ (1 - s) * Complex.sin (↑π * s / 2) * (Complex.Gammaℝ (1 - s))⁻¹ := by
    have h := Complex.inv_Gammaℝ_one_sub (s := 1 - s) (one_sub_ne_neg_nat_m2 hs)
    rw [sub_sub_cancel] at h
    rw [h]
    congr 2
    rw [show ↑π * (1 - s) / 2 = ↑π/2 - ↑π * s / 2 from by ring, Complex.cos_pi_div_two_sub]
  have hL : DirichletCharacter.LFunction χ s
      = DirichletCharacter.completedLFunction χ s * (Complex.Gammaℝ s)⁻¹ := by
    rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ s (Or.inr hN),
      hE.gammaFactor_def, div_eq_mul_inv]
  rw [hL, hFE, hΛinv, hrefl]
  field_simp
set_option maxHeartbeats 2000000 in
private lemma LFunction_left_odd_m2 {χ : DirichletCharacter ℂ N} (hχp : χ.IsPrimitive)
    (hχ : χ ≠ 1) (hO : χ.Odd) {s : ℂ} (hs : s.re ≤ 1/2) :
    DirichletCharacter.LFunction χ s
      = (N:ℂ) ^ ((1:ℂ)/2 - s) * DirichletCharacter.rootNumber χ *
        (Complex.Gammaℂ (1 - s) * Complex.cos (↑π * s / 2)) *
        DirichletCharacter.LFunction χ⁻¹ (1 - s) := by
  have hN : N ≠ 1 := fun h => hχ (χ.level_one' h)
  have hre2s : 0 < ((1 - s : ℂ) + 1).re := by
    rw [Complex.add_re, Complex.sub_re, Complex.one_re]; linarith
  have hOinv : (χ⁻¹).Odd := odd_inv_m2 hO
  have hΓne : Complex.Gammaℝ ((1 - s) + 1) ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos hre2s
  have hΛinv : DirichletCharacter.completedLFunction χ⁻¹ (1 - s)
      = DirichletCharacter.LFunction χ⁻¹ (1 - s) * Complex.Gammaℝ ((1 - s) + 1) := by
    have h := DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ⁻¹ (1 - s) (Or.inr hN)
    rw [hOinv.gammaFactor_def] at h
    rw [h, div_mul_cancel₀ _ hΓne]
  have hFE : DirichletCharacter.completedLFunction χ s
      = (N:ℂ) ^ ((1:ℂ)/2 - s) * DirichletCharacter.rootNumber χ *
        DirichletCharacter.completedLFunction χ⁻¹ (1 - s) := by
    have h := hχp.completedLFunction_one_sub (1 - s)
    rw [sub_sub_cancel] at h
    rw [show ((1:ℂ) - s - 1/2) = (1:ℂ)/2 - s from by ring] at h
    exact h
  have hrefl : (Complex.Gammaℝ (s + 1))⁻¹
      = Complex.Gammaℂ (1 - s) * Complex.cos (↑π * s / 2) *
        (Complex.Gammaℝ ((1 - s) + 1))⁻¹ := by
    have h := Complex.inv_Gammaℝ_two_sub (s := 1 - s) (one_sub_ne_neg_nat_m2 hs)
    rw [show (2:ℂ) - (1 - s) = s + 1 from by ring] at h
    rw [h]
    congr 2
    rw [show ↑π * (1 - s) / 2 = ↑π/2 - ↑π * s / 2 from by ring, Complex.sin_pi_div_two_sub]
  have hL : DirichletCharacter.LFunction χ s
      = DirichletCharacter.completedLFunction χ s * (Complex.Gammaℝ (s + 1))⁻¹ := by
    rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ s (Or.inr hN),
      hO.gammaFactor_def, div_eq_mul_inv]
  rw [hL, hFE, hΛinv, hrefl]
  field_simp
set_option maxHeartbeats 2000000 in
lemma norm_LFunction_le_left_edge {χ : DirichletCharacter ℂ N}
    (hχp : χ.IsPrimitive) (hχ : χ ≠ 1) {z : ℂ} (h1 : -(1/2 : ℝ) ≤ z.re) (h2 : z.re < 0) :
    ‖DirichletCharacter.LFunction χ z‖
      ≤ 12 * (1 + 1/(-z.re)) * ((N:ℝ) * (2 + |z.im|)) ^ ((1:ℝ)/2 - z.re) := by
  have hN1 : (1:ℝ) ≤ (N:ℝ) := by
    have := Nat.pos_of_ne_zero (NeZero.ne N)
    exact_mod_cast this
  have hNpos : (0:ℝ) < (N:ℝ) := by linarith
  have hb1 : ‖(N:ℂ) ^ ((1:ℂ)/2 - z)‖ = (N:ℝ) ^ ((1:ℝ)/2 - z.re) := by
    rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hNpos]
    congr 1
    rw [show ((1:ℂ)/2) = (((1:ℝ)/2 : ℝ) : ℂ) from by norm_num,
      Complex.sub_re, Complex.ofReal_re]
  have hb2 : ‖DirichletCharacter.rootNumber χ‖ = 1 := norm_rootNumber_eq_one hχp
  have hb4 : ‖DirichletCharacter.LFunction χ⁻¹ (1 - z)‖ ≤ 1 + 1/(-z.re) := by
    have hinv1 : χ⁻¹ ≠ 1 := fun h => hχ (inv_eq_one.mp h)
    have hre : 1 < (1 - z : ℂ).re := by
      rw [Complex.sub_re, Complex.one_re]; linarith
    have h := norm_LFunction_le_of_one_lt_re χ⁻¹ hre
    have heq : (1 - z : ℂ).re - 1 = -z.re := by
      rw [Complex.sub_re, Complex.one_re]; ring
    rwa [heq] at h
  have hfrac0 : (0:ℝ) ≤ 1 + 1/(-z.re) := by
    have hpos : 0 < -z.re := by linarith
    positivity
  have hmulrp : ((N:ℝ) * (2 + |z.im|)) ^ ((1:ℝ)/2 - z.re)
      = (N:ℝ) ^ ((1:ℝ)/2 - z.re) * (2 + |z.im|) ^ ((1:ℝ)/2 - z.re) :=
    Real.mul_rpow hNpos.le (by positivity)
  have hNrp0 : (0:ℝ) ≤ (N:ℝ) ^ ((1:ℝ)/2 - z.re) := Real.rpow_nonneg hNpos.le _
  have hfinal : ∀ T : ℂ, (T = Complex.sin (↑π * z / 2) ∨ T = Complex.cos (↑π * z / 2)) →
      ‖(N:ℂ) ^ ((1:ℂ)/2 - z) * DirichletCharacter.rootNumber χ *
        (Complex.Gammaℂ (1 - z) * T) * DirichletCharacter.LFunction χ⁻¹ (1 - z)‖
      ≤ 12 * (1 + 1/(-z.re)) * ((N:ℝ) * (2 + |z.im|)) ^ ((1:ℝ)/2 - z.re) := by
    intro T hT
    have hb3 := norm_GammaC_mul_trig_interp h1 h2.le hT
    rw [norm_mul, norm_mul, norm_mul, hb1, hb2, mul_one, hmulrp]
    calc (N:ℝ) ^ ((1:ℝ)/2 - z.re) * ‖Complex.Gammaℂ (1 - z) * T‖ *
        ‖DirichletCharacter.LFunction χ⁻¹ (1 - z)‖
        ≤ (N:ℝ) ^ ((1:ℝ)/2 - z.re) * (12 * (2 + |z.im|) ^ ((1:ℝ)/2 - z.re)) *
            (1 + 1/(-z.re)) := by
          apply mul_le_mul _ hb4 (norm_nonneg _) (by positivity)
          exact mul_le_mul_of_nonneg_left hb3 hNrp0
      _ = 12 * (1 + 1/(-z.re)) *
            ((N:ℝ) ^ ((1:ℝ)/2 - z.re) * (2 + |z.im|) ^ ((1:ℝ)/2 - z.re)) := by ring
  rcases χ.even_or_odd with hE | hO
  · rw [LFunction_left_even_m2 hχp hχ hE (by linarith : z.re ≤ 1/2)]
    exact hfinal _ (Or.inl rfl)
  · rw [LFunction_left_odd_m2 hχp hχ hO (by linarith : z.re ≤ 1/2)]
    exact hfinal _ (Or.inr rfl)
end LeftEdge
section Convexity
variable {N : ℕ} [NeZero N]
set_option maxHeartbeats 2000000 in
theorem norm_LFunction_le_convexity' {χ : DirichletCharacter ℂ N}
    (hχp : χ.IsPrimitive) (hχ : χ ≠ 1) {s : ℂ}
    (hσ1 : 1/200 ≤ s.re) (hσ2 : s.re ≤ 2) :
    ‖DirichletCharacter.LFunction χ s‖
      ≤ 100000 * ((N:ℝ) * (|s.im| + 2)) ^ (max ((1 - s.re)/2) 0)
          * Real.log ((N:ℝ) * (|s.im| + 3)) := by
  have hN1 : (1:ℝ) ≤ (N:ℝ) := by
    have := Nat.pos_of_ne_zero (NeZero.ne N)
    exact_mod_cast this
  set D : ℝ := (N:ℝ) * (|s.im| + 2) with hDdef
  set M : ℝ := (N:ℝ) * (|s.im| + 3) with hMdef
  have habs : (0:ℝ) ≤ |s.im| := abs_nonneg _
  have hD1 : (1:ℝ) ≤ D := by rw [hDdef]; nlinarith
  have hD0 : (0:ℝ) < D := by linarith
  have hM3 : (3:ℝ) ≤ M := by rw [hMdef]; nlinarith
  have hM0 : (0:ℝ) < M := by linarith
  have hDM : D ≤ M := by rw [hDdef, hMdef]; nlinarith
  have hlogM1 : (1:ℝ) ≤ Real.log M := by
    rw [Real.le_log_iff_exp_le hM0]
    linarith [exp_one_le_three_m2]
  set L : ℝ := 1 + Real.log M with hLdef
  have hL2 : (2:ℝ) ≤ L := by rw [hLdef]; linarith
  have hL0 : (0:ℝ) < L := by linarith
  have h1L0 : (0:ℝ) < 1 + L := by linarith
  have hiL : (1:ℝ)/L ≤ 1/2 := by
    rw [div_le_iff₀ hL0]
    linarith
  have hiL0 : (0:ℝ) < 1/L := by positivity
  have hlogD : Real.log D ≤ L := by
    have h := Real.log_le_log hD0 hDM
    rw [hLdef]
    linarith
  have hD3 : D ^ ((1:ℝ)/L) ≤ 3 := by
    rw [Real.rpow_def_of_pos hD0]
    calc Real.exp (Real.log D * (1/L)) ≤ Real.exp 1 := by
          apply Real.exp_le_exp.mpr
          rw [mul_one_div, div_le_one hL0]
          exact hlogD
      _ ≤ 3 := exp_one_le_three_m2
  have hmaxE0 : (0:ℝ) ≤ max ((1 - s.re)/2) 0 := le_max_right _ _
  have hDmax0 : (0:ℝ) ≤ D ^ (max ((1 - s.re)/2) 0) := Real.rpow_nonneg hD0.le _
  have hDmax1 : (1:ℝ) ≤ D ^ (max ((1 - s.re)/2) 0) := Real.one_le_rpow hD1 hmaxE0
  set σR : ℝ := 1 + 1/L with hσRdef
  have hσR1 : 1 < σR := by rw [hσRdef]; linarith
  have hσR32 : σR ≤ 3/2 := by rw [hσRdef]; linarith
  set σL : ℝ := -(1/L) with hσLdef
  have hσLhalf : -(1/2 : ℝ) ≤ σL := by rw [hσLdef]; linarith
  have hσL0 : σL < 0 := by rw [hσLdef]; linarith
  set W : ℝ := σR - σL with hWdef
  have hW : W = 1 + 2/L := by
    rw [hWdef, hσRdef, hσLdef]
    ring
  have hiL2 : (2:ℝ)/L ≤ 1 := by
    rw [div_le_iff₀ hL0]
    linarith
  have hW1 : 1 ≤ W := by
    have h2L0 : (0:ℝ) < 2/L := div_pos two_pos hL0
    rw [hW]
    linarith
  have hW2 : W ≤ 2 := by rw [hW]; linarith
  have hW0 : (0:ℝ) < W := by linarith
  have h1L3logM : 1 + L ≤ 3 * Real.log M := by rw [hLdef]; linarith
  rcases le_or_gt s.re σR with hcase | hcase
  ·
    set b : ℝ := 108 * D ^ ((1:ℝ)/2) with hbdef
    have hDhalf1 : (1:ℝ) ≤ D ^ ((1:ℝ)/2) := Real.one_le_rpow hD1 (by norm_num)
    have hDhalf0 : (0:ℝ) < D ^ ((1:ℝ)/2) := by linarith
    have hb1 : (1:ℝ) ≤ b := by rw [hbdef]; nlinarith
    have hb0 : (0:ℝ) < b := by linarith
    set c : ℝ := Real.log b / W with hcdef
    have hc0 : (0:ℝ) ≤ c := div_nonneg (Real.log_nonneg hb1) hW0.le
    set K : ℂ → ℂ := fun z =>
      DirichletCharacter.LFunction χ z * Complex.exp ((z - s) ^ 2) *
        Complex.exp ((z - (σR : ℂ)) * (c : ℂ)) with hKdef
    have hnormK : ∀ z : ℂ, ‖K z‖ = ‖DirichletCharacter.LFunction χ z‖ *
        Real.exp ((z.re - s.re) ^ 2 - (z.im - s.im) ^ 2) *
        Real.exp ((z.re - σR) * c) := by
      intro z
      rw [hKdef]
      simp only []
      rw [norm_mul, norm_mul, norm_exp_sq_sub_m2, norm_exp_mul_ofReal_m2,
        Complex.sub_re, Complex.ofReal_re]
    have hright : ∀ z : ℂ, z.re = σR → ‖K z‖ ≤ 81 * (1 + L) := by
      intro z hz
      rw [hnormK z, hz, sub_self, zero_mul, Real.exp_zero, mul_one]
      have hLz : ‖DirichletCharacter.LFunction χ z‖ ≤ 1 + L := by
        have h := norm_LFunction_le_of_one_lt_re χ (z := z) (by rw [hz]; exact hσR1)
        rw [hz, show σR - 1 = 1/L from by rw [hσRdef]; ring, one_div_one_div] at h
        exact h
      have hgauss : Real.exp ((σR - s.re) ^ 2 - (z.im - s.im) ^ 2) ≤ 81 := by
        calc Real.exp ((σR - s.re) ^ 2 - (z.im - s.im) ^ 2) ≤ Real.exp 4 := by
              apply Real.exp_le_exp.mpr
              nlinarith [sq_nonneg (z.im - s.im)]
          _ ≤ 81 := exp_four_le_m2
      calc ‖DirichletCharacter.LFunction χ z‖ *
          Real.exp ((σR - s.re) ^ 2 - (z.im - s.im) ^ 2)
          ≤ (1 + L) * 81 := mul_le_mul hLz hgauss (Real.exp_pos _).le h1L0.le
        _ = 81 * (1 + L) := by ring
    have hcancel : 108 * D ^ ((1:ℝ)/2) * b⁻¹ = 1 := by
      rw [← hbdef]
      exact mul_inv_cancel₀ hb0.ne'
    have hleft : ∀ z : ℂ, z.re = σL → ‖K z‖ ≤ 81 * (1 + L) := by
      intro z hz
      rw [hnormK z, hz]
      have hnorm2 : Real.exp ((σL - σR) * c) = b⁻¹ := by
        have h1 : (σL - σR) * c = -Real.log b := by
          rw [hcdef, show σL - σR = -W from by rw [hWdef]; ring]
          field_simp
        rw [h1, Real.exp_neg, Real.exp_log hb0]
      rw [hnorm2]
      have hL1b : ‖DirichletCharacter.LFunction χ z‖
          ≤ 12 * (1 + L) * (D ^ ((1:ℝ)/2) * D ^ ((1:ℝ)/L) * (1 + |z.im - s.im|)) := by
        have h := norm_LFunction_le_left_edge hχp hχ (z := z)
          (by rw [hz]; exact hσLhalf) (by rw [hz]; exact hσL0)
        rw [hz, show 1 + 1/(-σL) = 1 + L from by
          rw [hσLdef, neg_neg, one_div_one_div, hLdef]] at h
        have hE : (1:ℝ)/2 - σL = 1/2 + 1/L := by rw [hσLdef]; ring
        have hbase : ((N:ℝ) * (2 + |z.im|)) ^ ((1:ℝ)/2 - σL)
            ≤ D ^ ((1:ℝ)/2) * D ^ ((1:ℝ)/L) * (1 + |z.im - s.im|) := by
          have hstep1 : (N:ℝ) * (2 + |z.im|) ≤ D * (1 + |z.im - s.im|) := by
            have h3 := mul_le_mul_of_nonneg_left (two_add_abs_le_m2 z.im s.im)
              (by linarith : (0:ℝ) ≤ (N:ℝ))
            calc (N:ℝ) * (2 + |z.im|)
                ≤ (N:ℝ) * ((2 + |s.im|) * (1 + |z.im - s.im|)) := h3
              _ = D * (1 + |z.im - s.im|) := by rw [hDdef]; ring
          have hexp0 : (0:ℝ) ≤ (1:ℝ)/2 - σL := by rw [hE]; positivity
          have hexple : (1:ℝ)/2 - σL ≤ 1 := by rw [hE]; linarith
          calc ((N:ℝ) * (2 + |z.im|)) ^ ((1:ℝ)/2 - σL)
              ≤ (D * (1 + |z.im - s.im|)) ^ ((1:ℝ)/2 - σL) :=
                Real.rpow_le_rpow (by positivity) hstep1 hexp0
            _ = D ^ ((1:ℝ)/2 - σL) * (1 + |z.im - s.im|) ^ ((1:ℝ)/2 - σL) :=
                Real.mul_rpow hD0.le (by positivity)
            _ ≤ D ^ ((1:ℝ)/2 - σL) * (1 + |z.im - s.im|) := by
                have h1v : (1:ℝ) ≤ 1 + |z.im - s.im| := by
                  linarith [abs_nonneg (z.im - s.im)]
                have h2v : (1 + |z.im - s.im|) ^ ((1:ℝ)/2 - σL)
                    ≤ (1 + |z.im - s.im|) ^ (1:ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le h1v hexple
                rw [Real.rpow_one] at h2v
                exact mul_le_mul_of_nonneg_left h2v (Real.rpow_nonneg hD0.le _)
            _ = D ^ ((1:ℝ)/2) * D ^ ((1:ℝ)/L) * (1 + |z.im - s.im|) := by
                rw [hE, Real.rpow_add hD0]
        calc ‖DirichletCharacter.LFunction χ z‖
            ≤ 12 * (1 + L) * (((N:ℝ) * (2 + |z.im|)) ^ ((1:ℝ)/2 - σL)) := h
          _ ≤ 12 * (1 + L) * (D ^ ((1:ℝ)/2) * D ^ ((1:ℝ)/L) * (1 + |z.im - s.im|)) := by
              apply mul_le_mul_of_nonneg_left hbase
              nlinarith
      have hgauss : Real.exp ((σL - s.re) ^ 2 - (z.im - s.im) ^ 2)
          ≤ 81 * Real.exp (-(z.im - s.im) ^ 2) := by
        rw [show (σL - s.re) ^ 2 - (z.im - s.im) ^ 2
            = (σL - s.re) ^ 2 + -(z.im - s.im) ^ 2 from by ring, Real.exp_add]
        apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
        calc Real.exp ((σL - s.re) ^ 2) ≤ Real.exp 4 := by
              apply Real.exp_le_exp.mpr
              nlinarith
          _ ≤ 81 := exp_four_le_m2
      have hA0 : (0:ℝ) ≤ 12 * 81 * (1 + L) * D ^ ((1:ℝ)/2) := by
        have := hDhalf0.le
        nlinarith
      calc ‖DirichletCharacter.LFunction χ z‖ *
          Real.exp ((σL - s.re) ^ 2 - (z.im - s.im) ^ 2) * b⁻¹
          ≤ (12 * (1 + L) * (D ^ ((1:ℝ)/2) * D ^ ((1:ℝ)/L) * (1 + |z.im - s.im|))) *
              (81 * Real.exp (-(z.im - s.im) ^ 2)) * b⁻¹ := by
            apply mul_le_mul_of_nonneg_right _ (inv_nonneg.mpr hb0.le)
            apply mul_le_mul hL1b hgauss (Real.exp_pos _).le
            have h0a : (0:ℝ) ≤ D ^ ((1:ℝ)/L) := Real.rpow_nonneg hD0.le _
            have h0b : (0:ℝ) ≤ 1 + |z.im - s.im| := by
              linarith [abs_nonneg (z.im - s.im)]
            nlinarith [hDhalf0.le, mul_nonneg (mul_nonneg hDhalf0.le h0a) h0b]
        _ = 12 * 81 * (1 + L) * D ^ ((1:ℝ)/2) * (D ^ ((1:ℝ)/L)) *
              ((1 + |z.im - s.im|) * Real.exp (-(z.im - s.im) ^ 2)) * b⁻¹ := by ring
        _ ≤ 12 * 81 * (1 + L) * D ^ ((1:ℝ)/2) * 3 * 3 * b⁻¹ := by
            apply mul_le_mul_of_nonneg_right _ (inv_nonneg.mpr hb0.le)
            apply mul_le_mul (mul_le_mul_of_nonneg_left hD3 hA0)
              (one_add_abs_mul_exp_neg_sq_le_m2 _) (by positivity)
            nlinarith
        _ = 81 * (1 + L) * (108 * D ^ ((1:ℝ)/2) * b⁻¹) := by ring
        _ = 81 * (1 + L) := by rw [hcancel, mul_one]
    have hN3 : (1:ℝ) ≤ (N:ℝ) ^ 3 := one_le_pow₀ hN1
    have hP1 : (1:ℝ) ≤ 1458 * (N:ℝ) ^ 3 := by nlinarith
    have hgrowth : ∀ z ∈ Complex.re ⁻¹' (Set.Ioo σL σR),
        ‖K z‖ ≤ (1458 * (N:ℝ) ^ 3) * (4 + |z.im|) ^ 3 := by
      intro z hz
      have hz1 : σL < z.re := hz.1
      have hz2 : z.re < σR := hz.2
      rw [hnormK z]
      have hLb : ‖DirichletCharacter.LFunction χ z‖ ≤ 18 * ((N:ℝ) * (2 + ‖z‖)) ^ 3 :=
        norm_LFunction_le_of_neg_half_le_re hχp hχ (by linarith)
      have hgauss : Real.exp ((z.re - s.re) ^ 2 - (z.im - s.im) ^ 2) ≤ 81 := by
        calc Real.exp ((z.re - s.re) ^ 2 - (z.im - s.im) ^ 2) ≤ Real.exp 4 := by
              apply Real.exp_le_exp.mpr
              nlinarith [sq_nonneg (z.im - s.im)]
          _ ≤ 81 := exp_four_le_m2
      have hnorm1 : Real.exp ((z.re - σR) * c) ≤ 1 := by
        rw [show (1:ℝ) = Real.exp 0 from Real.exp_zero.symm]
        apply Real.exp_le_exp.mpr
        exact mul_nonpos_iff.mpr (Or.inr ⟨by linarith, hc0⟩)
      have hzb : (N:ℝ) * (2 + ‖z‖) ≤ (N:ℝ) * (4 + |z.im|) := by
        have h := Complex.norm_le_abs_re_add_abs_im z
        have h2 : |z.re| ≤ 2 := by
          rw [abs_le]
          constructor <;> linarith
        have h3 : 2 + ‖z‖ ≤ 4 + |z.im| := by linarith
        exact mul_le_mul_of_nonneg_left h3 (by linarith)
      have hcube : ((N:ℝ) * (2 + ‖z‖)) ^ 3 ≤ ((N:ℝ) * (4 + |z.im|)) ^ 3 :=
        pow_le_pow_left₀ (by positivity) hzb 3
      calc ‖DirichletCharacter.LFunction χ z‖ *
          Real.exp ((z.re - s.re) ^ 2 - (z.im - s.im) ^ 2) *
          Real.exp ((z.re - σR) * c)
          ≤ (18 * ((N:ℝ) * (2 + ‖z‖)) ^ 3) * 81 * 1 := by
            apply mul_le_mul _ hnorm1 (Real.exp_pos _).le (by positivity)
            exact mul_le_mul hLb hgauss (Real.exp_pos _).le (by positivity)
        _ = 1458 * ((N:ℝ) * (2 + ‖z‖)) ^ 3 := by ring
        _ ≤ 1458 * ((N:ℝ) * (4 + |z.im|)) ^ 3 := by linarith
        _ = (1458 * (N:ℝ) ^ 3) * (4 + |z.im|) ^ 3 := by rw [mul_pow]; ring
    have main : ‖K s‖ ≤ 81 * (1 + L) := by
      apply PhragmenLindelof.vertical_strip (a := σL) (b := σR) (C := 81 * (1 + L))
      · have hKd : Differentiable ℂ K := by
          apply Differentiable.mul
          · apply Differentiable.mul
            · exact DirichletCharacter.differentiable_LFunction hχ
            · apply Complex.differentiable_exp.comp
              fun_prop
          · apply Complex.differentiable_exp.comp
            fun_prop
        exact hKd.diffContOnCl
      · refine ⟨1, ?_, Real.log (1458 * (N:ℝ) ^ 3) + 12, ?_⟩
        · rw [← hWdef, lt_div_iff₀ hW0]
          nlinarith [Real.pi_gt_three]
        · simpa only [one_mul] using isBigO_double_exp_m2 hP1 hgrowth
      · exact hleft
      · exact hright
      · linarith
      · exact hcase
    have hKs : ‖K s‖ = ‖DirichletCharacter.LFunction χ s‖ *
        Real.exp ((s.re - σR) * c) := by
      rw [hnormK s, show (s.re - s.re) ^ 2 - (s.im - s.im) ^ 2 = 0 from by ring,
        Real.exp_zero, mul_one]
    have hLs : ‖DirichletCharacter.LFunction χ s‖
        = ‖K s‖ * Real.exp ((σR - s.re) * c) := by
      rw [hKs, mul_assoc, ← Real.exp_add,
        show (s.re - σR) * c + (σR - s.re) * c = 0 from by ring,
        Real.exp_zero, mul_one]
    set θ : ℝ := (σR - s.re) / W with hθdef
    have hθ0 : (0:ℝ) ≤ θ := div_nonneg (by linarith) hW0.le
    have hθ1 : θ ≤ 1 := by
      rw [hθdef, div_le_one hW0]
      linarith
    have hbθ : Real.exp ((σR - s.re) * c) = b ^ θ := by
      rw [Real.rpow_def_of_pos hb0]
      congr 1
      rw [hcdef, hθdef]
      ring
    have hθhalf : θ/2 ≤ max ((1 - s.re)/2) 0 + 1/L := by
      have hexpand : θ/2 = (σR - s.re) / (W * 2) := by
        rw [hθdef, div_div]
      rcases le_total s.re 1 with hσle | hσge
      · rw [max_eq_left (by linarith : (0:ℝ) ≤ (1 - s.re)/2), hexpand,
          div_le_iff₀ (by linarith : (0:ℝ) < W * 2), hσRdef, hW]
        nlinarith [mul_nonneg hiL0.le (by linarith : (0:ℝ) ≤ 1 - s.re),
          sq_nonneg (1/L)]
      · rw [max_eq_right (by linarith : (1 - s.re)/2 ≤ 0), zero_add, hexpand,
          div_le_iff₀ (by linarith : (0:ℝ) < W * 2), hσRdef, hW]
        nlinarith [sq_nonneg (1/L)]
    have hbθle : b ^ θ ≤ 324 * D ^ (max ((1 - s.re)/2) 0) := by
      have h108 : (108:ℝ) ^ θ ≤ 108 := by
        calc (108:ℝ) ^ θ ≤ (108:ℝ) ^ (1:ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) hθ1
          _ = 108 := Real.rpow_one _
      have hsplit : b ^ θ = 108 ^ θ * (D ^ ((1:ℝ)/2)) ^ θ := by
        rw [hbdef, Real.mul_rpow (by norm_num) (Real.rpow_nonneg hD0.le _)]
      have hDθ : (D ^ ((1:ℝ)/2)) ^ θ = D ^ (θ/2) := by
        rw [← Real.rpow_mul hD0.le]
        congr 1
        ring
      calc b ^ θ = 108 ^ θ * (D ^ ((1:ℝ)/2)) ^ θ := hsplit
        _ ≤ 108 * D ^ (θ/2) := by
            rw [hDθ]
            exact mul_le_mul_of_nonneg_right h108 (Real.rpow_nonneg hD0.le _)
        _ ≤ 108 * D ^ (max ((1 - s.re)/2) 0 + 1/L) := by
            apply mul_le_mul_of_nonneg_left _ (by norm_num)
            exact Real.rpow_le_rpow_of_exponent_le hD1 hθhalf
        _ = 108 * (D ^ (max ((1 - s.re)/2) 0) * D ^ ((1:ℝ)/L)) := by
            rw [Real.rpow_add hD0]
        _ ≤ 108 * (D ^ (max ((1 - s.re)/2) 0) * 3) := by
            apply mul_le_mul_of_nonneg_left _ (by norm_num)
            exact mul_le_mul_of_nonneg_left hD3 hDmax0
        _ = 324 * D ^ (max ((1 - s.re)/2) 0) := by ring
    calc ‖DirichletCharacter.LFunction χ s‖
        = ‖K s‖ * Real.exp ((σR - s.re) * c) := hLs
      _ ≤ (81 * (1 + L)) * (324 * D ^ (max ((1 - s.re)/2) 0)) := by
          apply mul_le_mul main _ (Real.exp_pos _).le (by positivity)
          rw [hbθ]
          exact hbθle
      _ = 26244 * (1 + L) * D ^ (max ((1 - s.re)/2) 0) := by ring
      _ ≤ 26244 * (3 * Real.log M) * D ^ (max ((1 - s.re)/2) 0) := by
          apply mul_le_mul_of_nonneg_right _ hDmax0
          apply mul_le_mul_of_nonneg_left h1L3logM (by norm_num)
      _ = 78732 * D ^ (max ((1 - s.re)/2) 0) * Real.log M := by ring
      _ ≤ 100000 * D ^ (max ((1 - s.re)/2) 0) * Real.log M := by
          nlinarith [mul_nonneg hDmax0 (by linarith : (0:ℝ) ≤ Real.log M)]
  ·
    have hσgt1 : 1 < s.re := lt_trans hσR1 hcase
    have h := norm_LFunction_le_of_one_lt_re χ hσgt1
    have h2 : 1/(s.re - 1) ≤ L := by
      rw [div_le_iff₀ (by linarith : (0:ℝ) < s.re - 1)]
      have h3 : 1/L ≤ s.re - 1 := by
        have : σR - 1 = 1/L := by rw [hσRdef]; ring
        linarith
      calc (1:ℝ) = L * (1/L) := by field_simp
        _ ≤ L * (s.re - 1) := mul_le_mul_of_nonneg_left h3 hL0.le
    have hDlog : Real.log M ≤ D ^ (max ((1 - s.re)/2) 0) * Real.log M := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hDmax1)
        (by linarith : (0:ℝ) ≤ Real.log M)]
    calc ‖DirichletCharacter.LFunction χ s‖ ≤ 1 + 1/(s.re - 1) := h
      _ ≤ 1 + L := by linarith
      _ ≤ 3 * Real.log M := h1L3logM
      _ ≤ 100000 * (D ^ (max ((1 - s.re)/2) 0) * Real.log M) := by nlinarith
      _ = 100000 * D ^ (max ((1 - s.re)/2) 0) * Real.log M := by ring
end Convexity
end Carmichael
end
section
namespace Carmichael
open Complex Finset
open scoped Real
namespace Detector
private lemma le_of_sq_le_sq'' {A B : ℝ} (hB : 0 ≤ B) (h : A ^ 2 ≤ B ^ 2) : A ≤ B := by
  nlinarith
lemma abs_sinh_im_le_norm_sin (w : ℂ) : |Real.sinh w.im| ≤ ‖Complex.sin w‖ := by
  have hsq : Real.sinh w.im ^ 2 ≤ ‖Complex.sin w‖ ^ 2 := by
    have hre : (Complex.sin w).re = Real.sin w.re * Real.cosh w.im := by
      rw [Complex.sin_eq]
      simp [Complex.add_re, Complex.mul_re, ← Complex.ofReal_sin, ← Complex.ofReal_cosh,
        ← Complex.ofReal_cos, ← Complex.ofReal_sinh]
    have him : (Complex.sin w).im = Real.cos w.re * Real.sinh w.im := by
      rw [Complex.sin_eq]
      simp [Complex.add_im, Complex.mul_im, ← Complex.ofReal_sin, ← Complex.ofReal_cosh,
        ← Complex.ofReal_cos, ← Complex.ofReal_sinh]
    have hn : ‖Complex.sin w‖ ^ 2 = (Complex.sin w).re ^ 2 + (Complex.sin w).im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    rw [hn, hre, him]
    have hpyth : Real.sin w.re ^ 2 + Real.cos w.re ^ 2 = 1 := Real.sin_sq_add_cos_sq _
    have hcosh : Real.sinh w.im ^ 2 ≤ Real.cosh w.im ^ 2 := by
      nlinarith [Real.cosh_sq_sub_sinh_sq w.im]
    nlinarith [sq_nonneg (Real.sin w.re), sq_nonneg (Real.cos w.re),
      sq_nonneg (Real.sinh w.im)]
  exact le_of_sq_le_sq'' (norm_nonneg _) (by rwa [sq_abs])
lemma norm_Gamma_le_exp_neg_im_mid {z : ℂ} (h1 : 1/2 ≤ z.re) (h2 : z.re ≤ 3/2)
    (hy : 1/2 ≤ |z.im|) : ‖Complex.Gamma z‖ ≤ 30 * Real.exp (-|z.im|) := by
  set u : ℝ := |z.im| with hu
  have hu0 : (1:ℝ)/2 ≤ u := hy
  have hs1 : -(1/2 : ℝ) ≤ (1 - z).re := by simp only [Complex.sub_re, Complex.one_re]; linarith
  have hs2 : (1 - z).re ≤ 1/2 := by simp only [Complex.sub_re, Complex.one_re]; linarith
  have hstrip := Carmichael.norm_Gamma_one_sub_mul_sin_le 0 hs1 hs2
  rw [show (1 : ℂ) - (1 - z) = z from by ring] at hstrip
  set w : ℂ := (↑π * ((1 - z) + ↑(0:ℝ)) / 2) with hwdef
  have him : |w.im| = π * u / 2 := by
    have h : w = ((π/2 : ℝ) : ℂ) * (1 - z) := by rw [hwdef]; push_cast; ring
    rw [h, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_im,
      Complex.one_im, zero_mul, add_zero, zero_sub, abs_mul, abs_neg,
      abs_of_pos (by positivity : (0:ℝ) < π/2), ← hu]
    ring
  have hsinlow : Real.sinh (π * u / 2) ≤ ‖Complex.sin w‖ := by
    have h := abs_sinh_im_le_norm_sin w
    rwa [Real.abs_sinh, him] at h
  have hnorm1z : ‖1 - z‖ ≤ 1/2 + u := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    have hre : |(1 - z).re| ≤ 1/2 := by
      rw [Complex.sub_re, Complex.one_re, abs_le]; constructor <;> linarith
    have him2 : |(1 - z).im| = u := by
      rw [Complex.sub_im, Complex.one_im, zero_sub, abs_neg, hu]
    linarith [him2.le, him2.ge]
  have hΓ0 : (0:ℝ) ≤ ‖Complex.Gamma z‖ := norm_nonneg _
  have hkey : ‖Complex.Gamma z‖ * Real.sinh (π * u / 2) ≤ 3 * (5/2 + u) := by
    calc ‖Complex.Gamma z‖ * Real.sinh (π * u / 2)
        ≤ ‖Complex.Gamma z‖ * ‖Complex.sin w‖ :=
          mul_le_mul_of_nonneg_left hsinlow hΓ0
      _ = ‖Complex.Gamma z * Complex.sin w‖ := (norm_mul _ _).symm
      _ ≤ 3 * (2 + ‖1 - z‖) := hstrip
      _ ≤ 3 * (5/2 + u) := by linarith
  have hpi : (3:ℝ) ≤ π := by linarith [Real.pi_gt_three]
  have hmono : Real.sinh (3 * u / 2) ≤ Real.sinh (π * u / 2) :=
    Real.sinh_le_sinh.mpr (by nlinarith)
  have hE0 : (0:ℝ) < Real.exp (3 * u / 2) := Real.exp_pos _
  have hlow : (1/4 : ℝ) * Real.exp (3 * u / 2) ≤ Real.sinh (3 * u / 2) := by
    rw [Real.sinh_eq]
    have h1 : Real.exp (-(3 * u / 2)) = (Real.exp (3 * u / 2))⁻¹ := Real.exp_neg _
    have h2 : (2:ℝ) ≤ Real.exp (3 * u) := by
      have ha : (3:ℝ)/2 ≤ 3 * u := by linarith
      have hb : Real.exp (3/2 : ℝ) ≤ Real.exp (3 * u) := Real.exp_le_exp.mpr ha
      have hc : (1:ℝ) + 3/2 ≤ Real.exp (3/2 : ℝ) := by
        have := Real.add_one_le_exp (3/2 : ℝ); linarith
      linarith
    have h3 : Real.exp (3 * u) = Real.exp (3 * u / 2) * Real.exp (3 * u / 2) := by
      rw [← Real.exp_add]; ring_nf
    have hinv : (Real.exp (3 * u / 2))⁻¹ ≤ (1:ℝ)/2 * Real.exp (3 * u / 2) := by
      rw [inv_le_iff_one_le_mul₀ hE0]
      nlinarith
    rw [h1]; linarith
  have hexpsplit : Real.exp (3 * u / 2) = Real.exp u * Real.exp (u/2) := by
    rw [← Real.exp_add]; ring_nf
  have hhalf : (1:ℝ) + u/2 ≤ Real.exp (u/2) := by
    have := Real.add_one_le_exp (u/2); linarith
  have hEu : (0:ℝ) < Real.exp u := Real.exp_pos _
  have hfinal : ‖Complex.Gamma z‖ * Real.exp u ≤ 30 := by
    have h1 : ‖Complex.Gamma z‖ * ((1/4 : ℝ) * (Real.exp u * (1 + u/2)))
        ≤ 3 * (5/2 + u) := by
      refine le_trans (mul_le_mul_of_nonneg_left ?_ hΓ0) hkey
      calc (1/4 : ℝ) * (Real.exp u * (1 + u/2))
          ≤ (1/4 : ℝ) * (Real.exp u * Real.exp (u/2)) := by
            have : Real.exp u * (1 + u/2) ≤ Real.exp u * Real.exp (u/2) :=
              mul_le_mul_of_nonneg_left hhalf hEu.le
            linarith
        _ = (1/4 : ℝ) * Real.exp (3 * u / 2) := by rw [hexpsplit]
        _ ≤ Real.sinh (3 * u / 2) := hlow
        _ ≤ Real.sinh (π * u / 2) := hmono
    nlinarith [mul_nonneg hΓ0 hEu.le]
  calc ‖Complex.Gamma z‖ = (‖Complex.Gamma z‖ * Real.exp u) * (Real.exp u)⁻¹ := by
        field_simp
    _ ≤ 30 * (Real.exp u)⁻¹ := mul_le_mul_of_nonneg_right hfinal (by positivity)
    _ = 30 * Real.exp (-u) := by rw [Real.exp_neg]
theorem norm_Gamma_le_exp_neg_im (z : ℂ) (h0 : 0 ≤ z.re) (h1 : z.re ≤ 1)
    (hy : 1/2 ≤ |z.im|) : ‖Complex.Gamma z‖ ≤ 60 * Real.exp (-|z.im|) := by
  have hexp : (0:ℝ) < Real.exp (-|z.im|) := Real.exp_pos _
  rcases le_or_gt (1/2 : ℝ) z.re with hhalf | hhalf
  · have := norm_Gamma_le_exp_neg_im_mid hhalf (by linarith) hy
    linarith
  ·
    have hz0 : z ≠ 0 := by
      intro h
      rw [h] at hy
      simp at hy
      linarith
    have hzn : ‖z‖ ≠ 0 := by simpa using hz0
    have hshift : Complex.Gamma (z + 1) = z * Complex.Gamma z :=
      Complex.Gamma_add_one z hz0
    have hre1 : (1/2 : ℝ) ≤ (z + 1).re := by
      rw [Complex.add_re, Complex.one_re]; linarith
    have hre2 : (z + 1).re ≤ 3/2 := by
      rw [Complex.add_re, Complex.one_re]; linarith
    have him : (z + 1).im = z.im := by rw [Complex.add_im, Complex.one_im, add_zero]
    have hmid : ‖Complex.Gamma (z + 1)‖ ≤ 30 * Real.exp (-|z.im|) := by
      have := norm_Gamma_le_exp_neg_im_mid hre1 hre2 (by rwa [him])
      rwa [him] at this
    have hznorm : (1/2 : ℝ) ≤ ‖z‖ := le_trans hy (Complex.abs_im_le_norm z)
    have hprod : ‖z‖ * ‖Complex.Gamma z‖ ≤ 30 * Real.exp (-|z.im|) := by
      rw [← norm_mul, ← hshift]; exact hmid
    have hG0 : (0:ℝ) ≤ ‖Complex.Gamma z‖ := norm_nonneg _
    nlinarith
theorem sum_totient_div_sq_le_P1 (N : ℕ) (R : ℝ) :
    ∑ r ∈ Rset N R, (r.totient : ℝ) / (r : ℝ) ^ 2 ≤ P1 N R := by
  refine Finset.sum_le_sum fun r hr => ?_
  obtain ⟨⟨hr1, -⟩, -, -⟩ := mem_Rset.mp hr
  have hrR : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr1
  have hφ : (r.totient : ℝ) ≤ (r : ℝ) := by exact_mod_cast Nat.totient_le r
  have hrne : (r : ℝ) ≠ 0 := ne_of_gt hrR
  calc (r.totient : ℝ) / (r : ℝ) ^ 2 ≤ (r : ℝ) / (r : ℝ) ^ 2 := by
        gcongr
    _ = (r : ℝ)⁻¹ := by field_simp
set_option maxHeartbeats 2000000 in
theorem norm_Epole_le' {N : ℕ} [NeZero N] {D σ : ℝ} (hD1 : 1 < D)
    (hL : 200 ≤ Real.log D) (hσ1 : σ ≤ 1) (hσ0 : 0 ≤ σ)
    {CΓ' : ℝ} (hCΓ' : 1 ≤ CΓ')
    (hGamma : ∀ z : ℂ, 0 ≤ z.re → z.re ≤ 1 → 1/2 ≤ |z.im| →
      ‖Complex.Gamma z‖ ≤ CΓ' * Real.exp (-|z.im|))
    {ρ : ℂ} (hβ : σ ≤ ρ.re) (hβ1 : ρ.re ≤ 1)
    (hγ : Lambda0 D σ (Real.log (3200 * Real.exp 1 * CΓ')) ≤ |ρ.im|) :
    ‖Epole (1 : DirichletCharacter ℂ N) (z1par D) (z2par D) (Rpar D) (Xpar D) ρ‖
      ≤ P1 N (Rpar D) / 8 := by
  have hD0 : (0 : ℝ) < D := by linarith
  set L := Real.log D with hLdef
  have hL0 : (0 : ℝ) < L := by rw [hLdef]; linarith
  set lam := (1 - σ) * L with hlamdef
  have hlam0 : 0 ≤ lam := by
    rw [hlamdef]
    have : 0 ≤ 1 - σ := by linarith
    positivity
  have hNpos : (0 : ℝ) < (N : ℝ) := by
    have := Nat.pos_of_ne_zero (NeZero.ne N)
    exact_mod_cast this
  have hφ0 : (0 : ℝ) ≤ (N.totient : ℝ) / N := by positivity
  have hφ1 : (N.totient : ℝ) / N ≤ 1 := by
    rw [div_le_one hNpos]
    exact_mod_cast Nat.totient_le N
  have hP0 : (0 : ℝ) ≤ P1 N (Rpar D) := P1_nonneg N (Rpar D)
  have hz1pos : 0 < z1par D := Real.rpow_pos_of_pos hD0 _
  have hz12 : z1par D < z2par D := by
    rw [z1par, z2par]
    exact Real.rpow_lt_rpow_of_exponent_lt hD1 (by norm_num)
  have hz2ge1 : 1 ≤ z2par D := by
    rw [z2par]
    calc (1 : ℝ) = D ^ (0 : ℝ) := (Real.rpow_zero D).symm
      _ ≤ D ^ (63/100 : ℝ) := Real.rpow_le_rpow_of_exponent_le hD1.le (by norm_num)
  have hlogz2 : Real.log (z2par D) = 63 / 100 * L := by
    rw [z2par, Real.log_rpow hD0]
  have hΓ : ‖Complex.Gamma (1 - ρ)‖ ≤ CΓ' * Real.exp (-|ρ.im|) := by
    have him : |(1 - ρ).im| = |ρ.im| := by
      simp [Complex.sub_im, Complex.one_im]
    have hC6pos : (0 : ℝ) ≤ Real.log (3200 * Real.exp 1 * CΓ') := by
      refine Real.log_nonneg ?_
      have := Real.exp_pos (1 : ℝ)
      nlinarith [Real.add_one_le_exp (1 : ℝ)]
    have hloglog : (1 : ℝ) ≤ Real.log L := by
      rw [Real.le_log_iff_exp_le hL0]
      have := Real.exp_one_lt_d9
      linarith
    have him2 : 1/2 ≤ |ρ.im| := by
      have h1 : Real.log (Real.log D) + (6/5) * ((1 - σ) * Real.log D)
          + Real.log (3200 * Real.exp 1 * CΓ') ≤ |ρ.im| := hγ
      have h2 : 0 ≤ (6/5) * ((1 - σ) * Real.log D) := by
        rw [← hLdef]
        rw [show (6/5) * ((1 - σ) * L) = (6/5) * lam from by rw [hlamdef]]
        positivity
      rw [← hLdef] at h1
      linarith
    have := hGamma (1 - ρ) (by simp [Complex.sub_re]; linarith)
      (by simp [Complex.sub_re]; linarith) (by rwa [him])
    rwa [him] at this
  have hXpos : 0 < Xpar D := Real.rpow_pos_of_pos hD0 _
  have hXnorm : ‖((Xpar D : ℝ) : ℂ) ^ ((1 : ℂ) - ρ)‖ ≤ Real.exp (6/5 * lam) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hXpos]
    have hre : ((1 : ℂ) - ρ).re = 1 - ρ.re := by simp [Complex.sub_re]
    rw [hre]
    have hX1 : 1 ≤ Xpar D := by
      rw [Xpar]
      calc (1 : ℝ) = D ^ (0 : ℝ) := (Real.rpow_zero D).symm
        _ ≤ D ^ (6/5 : ℝ) := Real.rpow_le_rpow_of_exponent_le hD1.le (by norm_num)
    calc Xpar D ^ (1 - ρ.re) ≤ Xpar D ^ (1 - σ) :=
          Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
      _ = Real.exp (6/5 * lam) := by
          rw [Xpar, ← Real.rpow_mul hD0.le, Real.rpow_def_of_pos hD0]
          congr 1
          rw [hlamdef, ← hLdef]
          ring
  have hMr : ‖∑ r ∈ Rset N (Rpar D),
        ((r : ℂ))⁻¹ * Mr (1 : DirichletCharacter ℂ N) (z1par D) (z2par D) r 1‖
      ≤ P1 N (Rpar D) * (1 + 63/100 * L) := by
    calc ‖∑ r ∈ Rset N (Rpar D),
          ((r : ℂ))⁻¹ * Mr (1 : DirichletCharacter ℂ N) (z1par D) (z2par D) r 1‖
        ≤ ∑ r ∈ Rset N (Rpar D),
            (r : ℝ)⁻¹ * ‖Mr (1 : DirichletCharacter ℂ N) (z1par D) (z2par D) r 1‖ := by
          refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun r _ => ?_))
          rw [norm_mul, norm_inv, Complex.norm_natCast]
      _ ≤ (∑ r ∈ Rset N (Rpar D), (r.totient : ℝ) / (r : ℝ) ^ 2)
            * (1 + Real.log (z2par D)) :=
          sum_inv_mul_norm_Mr_one_le (Rpar D) hz1pos hz12 hz2ge1
      _ ≤ P1 N (Rpar D) * (1 + 63/100 * L) := by
          rw [hlogz2]
          refine mul_le_mul_of_nonneg_right (sum_totient_div_sq_le_P1 N (Rpar D)) ?_
          positivity
  have hKpos : (0 : ℝ) < 3200 * Real.exp 1 * CΓ' := by
    have := Real.exp_pos (1 : ℝ)
    nlinarith
  have hexpγ : Real.exp (-|ρ.im|)
      ≤ (L * Real.exp (6/5 * lam) * (3200 * Real.exp 1 * CΓ'))⁻¹ := by
    have hΛ : Real.exp (Lambda0 D σ (Real.log (3200 * Real.exp 1 * CΓ')))
        = L * Real.exp (6/5 * lam) * (3200 * Real.exp 1 * CΓ') := by
      rw [Lambda0, Real.exp_add, Real.exp_add, ← hLdef, Real.exp_log hL0,
        Real.exp_log hKpos]
    calc Real.exp (-|ρ.im|) = (Real.exp |ρ.im|)⁻¹ := Real.exp_neg _
      _ ≤ (Real.exp (Lambda0 D σ (Real.log (3200 * Real.exp 1 * CΓ'))))⁻¹ := by
          gcongr
      _ = _ := by rw [hΛ]
  rw [Epole, if_pos rfl, norm_mul, norm_mul, norm_mul]
  have hφnorm : ‖((N.totient : ℂ) / N)‖ = (N.totient : ℝ) / N := by
    rw [norm_div, Complex.norm_natCast, Complex.norm_natCast]
  rw [hφnorm]
  have hE : (0 : ℝ) < Real.exp (6/5 * lam) := Real.exp_pos _
  have hCΓ'0 : (0 : ℝ) < CΓ' := by linarith
  have h0b1 : (0 : ℝ) ≤ CΓ' * Real.exp (-|ρ.im|) := by positivity
  have h0b2 : (0 : ℝ) ≤ CΓ' * Real.exp (-|ρ.im|) * Real.exp (6/5 * lam) := by positivity
  have h0b3 : (0 : ℝ) ≤ CΓ' * Real.exp (-|ρ.im|) * Real.exp (6/5 * lam) * 1 := by
    positivity
  have hstep1 : ‖Complex.Gamma (1 - ρ)‖ * ‖((Xpar D : ℝ) : ℂ) ^ ((1 : ℂ) - ρ)‖
      * ((N.totient : ℝ) / N)
      * ‖∑ r ∈ Rset N (Rpar D),
          ((r : ℂ))⁻¹ * Mr (1 : DirichletCharacter ℂ N) (z1par D) (z2par D) r 1‖
      ≤ CΓ' * Real.exp (-|ρ.im|) * Real.exp (6/5 * lam) * 1
        * (P1 N (Rpar D) * (1 + 63/100 * L)) :=
    mul_le_mul
      (mul_le_mul
        (mul_le_mul hΓ hXnorm (norm_nonneg _) h0b1)
        hφ1 hφ0 h0b2)
      hMr (norm_nonneg _) h0b3
  refine hstep1.trans ?_
  have hb : CΓ' * Real.exp (-|ρ.im|)
      ≤ CΓ' * (L * Real.exp (6/5 * lam) * (3200 * Real.exp 1 * CΓ'))⁻¹ :=
    mul_le_mul_of_nonneg_left hexpγ hCΓ'0.le
  have hinv0 : (0 : ℝ) ≤ (L * Real.exp (6/5 * lam) * (3200 * Real.exp 1 * CΓ'))⁻¹ := by
    positivity
  have hlast : (1 + 63/100 * L) / (3200 * Real.exp 1 * L) ≤ 1/8 := by
    have he2 : (2 : ℝ) ≤ Real.exp 1 := by
      nlinarith [Real.add_one_le_exp (1/2 : ℝ), Real.exp_pos (1/2 : ℝ),
        Real.exp_add (1/2 : ℝ) (1/2 : ℝ)]
    rw [div_le_iff₀ (by positivity : (0:ℝ) < 3200 * Real.exp 1 * L)]
    nlinarith [hL0, hL, he2]
  calc CΓ' * Real.exp (-|ρ.im|) * Real.exp (6/5 * lam) * 1
        * (P1 N (Rpar D) * (1 + 63/100 * L))
      ≤ CΓ' * (L * Real.exp (6/5 * lam) * (3200 * Real.exp 1 * CΓ'))⁻¹
        * Real.exp (6/5 * lam) * 1 * (P1 N (Rpar D) * (1 + 63/100 * L)) := by
        have hnn : (0 : ℝ) ≤ Real.exp (6/5 * lam) * 1
            * (P1 N (Rpar D) * (1 + 63/100 * L)) := by positivity
        nlinarith [hb, hnn]
    _ = P1 N (Rpar D) * ((1 + 63/100 * L) / (3200 * Real.exp 1 * L)) := by
        field_simp
    _ ≤ P1 N (Rpar D) * (1/8) := mul_le_mul_of_nonneg_left hlast hP0
    _ = P1 N (Rpar D) / 8 := by ring
private lemma sum_le_mul_sum_of_split {s A B : Finset ℕ} {u v w : ℕ → ℝ}
    (hu : ∀ a, 0 ≤ u a) (hv : ∀ b, 0 ≤ v b) (g : ℕ → ℕ × ℕ)
    (hmem : ∀ n ∈ s, (g n).1 ∈ A ∧ (g n).2 ∈ B)
    (hval : ∀ n ∈ s, w n = u (g n).1 * v (g n).2)
    (hinj : ∀ x ∈ s, ∀ y ∈ s, g x = g y → x = y) :
    ∑ n ∈ s, w n ≤ (∑ a ∈ A, u a) * ∑ b ∈ B, v b := by
  classical
  calc ∑ n ∈ s, w n = ∑ n ∈ s, u (g n).1 * v (g n).2 := Finset.sum_congr rfl hval
    _ = ∑ p ∈ s.image g, u p.1 * v p.2 :=
        (Finset.sum_image (f := fun p : ℕ × ℕ => u p.1 * v p.2) hinj).symm
    _ ≤ ∑ p ∈ A ×ˢ B, u p.1 * v p.2 := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_
          (fun p _ _ => mul_nonneg (hu _) (hv _))
        intro p hp
        obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hp
        exact Finset.mem_product.mpr (hmem n hn)
    _ = (∑ a ∈ A, u a) * ∑ b ∈ B, v b := by
        rw [Finset.sum_product, Finset.sum_mul]
        exact Finset.sum_congr rfl fun a _ => by simp [Finset.mul_sum]
private lemma sum_inv_sq_Icc_le (M : ℕ) :
    ∑ k ∈ Finset.Icc 1 M, ((k : ℝ) ^ 2)⁻¹ ≤ 2 := by
  rcases Nat.eq_zero_or_pos M with hM | hM
  · subst hM; simp
  · have key : ∀ m : ℕ, 1 ≤ m → ∑ k ∈ Finset.Icc 1 m, ((k : ℝ) ^ 2)⁻¹ ≤ 2 - 1/(m : ℝ) := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base => norm_num
      | succ n hn ih =>
        rw [Finset.sum_Icc_succ_top (by omega)]
        have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
        have hn1 : (0 : ℝ) < ((n : ℝ) + 1) := by linarith
        have hstep : (((n : ℕ) + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
        rw [hstep]
        have hkey : (((n : ℝ) + 1) ^ 2)⁻¹ ≤ 1/(n : ℝ) - 1/((n : ℝ) + 1) := by
          rw [div_sub_div _ _ (ne_of_gt hn0) (ne_of_gt hn1)]
          rw [inv_le_iff_one_le_mul₀ (by positivity)]
          field_simp
          nlinarith
        linarith
    have h1 : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
    have := key M hM
    have h2 : (0 : ℝ) < 1/(M : ℝ) := by positivity
    linarith
private lemma harmonic_eq_sum_Icc_m3 (M : ℕ) :
    ((harmonic M : ℚ) : ℝ) = ∑ n ∈ Finset.Icc 1 M, (n : ℝ)⁻¹ := by
  induction M with
  | zero => simp
  | succ m ih =>
    rw [harmonic_succ, Finset.sum_Icc_succ_top (by omega)]
    push_cast
    rw [← ih]
private lemma sum_inv_Icc_le_sq_mul_squarefree (M : ℕ) :
    ∑ n ∈ Finset.Icc 1 M, (n : ℝ)⁻¹
      ≤ (∑ k ∈ Finset.Icc 1 M, ((k : ℝ) ^ 2)⁻¹)
        * ∑ r ∈ (Finset.Icc 1 M).filter (fun r => Squarefree r), (r : ℝ)⁻¹ := by
  classical
  have hchoice : ∀ n : ℕ, ∃ p : ℕ × ℕ, p.1 ^ 2 * p.2 = n ∧ Squarefree p.2 := by
    intro n
    obtain ⟨a, b, hab, ha⟩ := Nat.sq_mul_squarefree n
    exact ⟨(b, a), hab, ha⟩
  choose g hg1 hg2 using hchoice
  refine sum_le_mul_sum_of_split (u := fun k : ℕ => ((k : ℝ) ^ 2)⁻¹)
    (v := fun r : ℕ => (r : ℝ)⁻¹) (fun a => by positivity) (fun b => by positivity)
    g ?_ ?_ ?_
  · intro n hn
    obtain ⟨hn1, hn2⟩ := Finset.mem_Icc.mp hn
    have hg1n : (g n).1 ^ 2 * (g n).2 = n := hg1 n
    have hg2n : Squarefree (g n).2 := hg2 n
    set k := (g n).1 with hkdef
    set r := (g n).2 with hrdef
    clear_value k r
    have hn0 : 0 < n := hn1
    have hrne : r ≠ 0 := hg2n.ne_zero
    have hkne : k ≠ 0 := by
      intro h
      rw [h] at hg1n
      simp at hg1n
      omega
    have hd1 : k ∣ n := ⟨k * r, by rw [← hg1n]; ring⟩
    have hd2 : r ∣ n := ⟨k ^ 2, by rw [← hg1n]; ring⟩
    exact ⟨Finset.mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr hkne,
      le_trans (Nat.le_of_dvd hn0 hd1) hn2⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr hrne,
        le_trans (Nat.le_of_dvd hn0 hd2) hn2⟩, hg2n⟩⟩
  · intro n _
    have h : ((g n).1 : ℝ) ^ 2 * ((g n).2 : ℝ) = (n : ℝ) := by
      have hc := congrArg (fun m : ℕ => (m : ℝ)) (hg1 n)
      push_cast at hc
      exact hc
    rw [← h, mul_inv]
  · intro x _ y _ h
    rw [← hg1 x, ← hg1 y, h]
open scoped Classical in
private lemma exists_split_coprime (N : ℕ) (hN : N ≠ 0) : ∀ r : ℕ, ∃ p : ℕ × ℕ,
    Squarefree r → (p.1 * p.2 = r ∧ p.1 ∣ N ∧ Squarefree p.1 ∧ Squarefree p.2 ∧
      p.2.Coprime N) := by
  classical
  intro r
  by_cases hr : Squarefree r
  · refine ⟨(∏ p ∈ r.primeFactors.filter (fun p => p ∣ N), p,
      ∏ p ∈ r.primeFactors.filter (fun p => ¬ p ∣ N), p), fun _ => ⟨?_, ?_, ?_, ?_, ?_⟩⟩
    · simpa using
        (Finset.prod_filter_mul_prod_filter_not r.primeFactors (fun p => p ∣ N)
          (fun p => p)).trans (Nat.prod_primeFactors_of_squarefree hr)
    · refine dvd_trans ?_ (Nat.prod_primeFactors_dvd N)
      refine Finset.prod_dvd_prod_of_subset (r.primeFactors.filter (fun p => p ∣ N))
        N.primeFactors (fun p : ℕ => p) ?_
      intro p hp
      obtain ⟨hp1, hp2⟩ := Finset.mem_filter.mp hp
      exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp1, hp2, hN⟩
    · exact squarefree_prod_primes fun p hp =>
        Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
    · exact squarefree_prod_primes fun p hp =>
        Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
    · show (∏ p ∈ r.primeFactors.filter (fun p => ¬ p ∣ N), p).Coprime N
      refine Nat.Coprime.prod_left ?_
      intro p hp
      obtain ⟨hp1, hp2⟩ := Finset.mem_filter.mp hp
      exact (Nat.Prime.coprime_iff_not_dvd (Nat.prime_of_mem_primeFactors hp1)).mpr hp2
  · exact ⟨(1, 1), fun h => absurd h hr⟩
open scoped Classical in
private lemma sum_inv_squarefree_le_split (N M : ℕ) (hN : N ≠ 0) :
    ∑ r ∈ (Finset.Icc 1 M).filter (fun r => Squarefree r), (r : ℝ)⁻¹
      ≤ (∑ a ∈ N.divisors.filter (fun a => Squarefree a), (a : ℝ)⁻¹)
        * ∑ b ∈ (Finset.Icc 1 M).filter (fun b => Squarefree b ∧ b.Coprime N),
            (b : ℝ)⁻¹ := by
  classical
  choose g hg using exists_split_coprime N hN
  refine sum_le_mul_sum_of_split (u := fun a : ℕ => (a : ℝ)⁻¹)
    (v := fun b : ℕ => (b : ℝ)⁻¹) (fun a => by positivity) (fun b => by positivity)
    g ?_ ?_ ?_
  · intro r hr
    obtain ⟨hrI, hrsf⟩ := Finset.mem_filter.mp hr
    obtain ⟨hr1, hr2⟩ := Finset.mem_Icc.mp hrI
    obtain ⟨hab, hdvdN, hsfa, hsfb, hcop⟩ := hg r hrsf
    set a := (g r).1 with hadef
    set b := (g r).2 with hbdef
    clear_value a b
    have hb0 : b ≠ 0 := hsfb.ne_zero
    have hbdvd : b ∣ r := ⟨a, by rw [← hab]; ring⟩
    exact ⟨Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdvdN, hN⟩, hsfa⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
        ⟨Nat.one_le_iff_ne_zero.mpr hb0, le_trans (Nat.le_of_dvd hr1 hbdvd) hr2⟩,
        hsfb, hcop⟩⟩
  · intro r hr
    obtain ⟨-, hrsf⟩ := Finset.mem_filter.mp hr
    obtain ⟨hab, -⟩ := hg r hrsf
    have h : ((g r).1 : ℝ) * ((g r).2 : ℝ) = (r : ℝ) := by
      have hc := congrArg (fun m : ℕ => (m : ℝ)) hab
      push_cast at hc
      exact hc
    rw [← h, mul_inv]
  · intro x hx y hy h
    obtain ⟨-, hxsf⟩ := Finset.mem_filter.mp hx
    obtain ⟨-, hysf⟩ := Finset.mem_filter.mp hy
    obtain ⟨habx, -⟩ := hg x hxsf
    obtain ⟨haby, -⟩ := hg y hysf
    rw [← habx, ← haby, h]
open scoped Classical in
private lemma sum_inv_squarefree_divisors_le (N : ℕ) (hN : N ≠ 0) :
    ∑ a ∈ N.divisors.filter (fun a => Squarefree a), (a : ℝ)⁻¹
      ≤ (N : ℝ) / (N.totient : ℝ) := by
  classical
  set P : ℝ := ∏ p ∈ N.primeFactors, (p : ℝ) with hPdef
  set Pm : ℝ := ∏ p ∈ N.primeFactors, ((p : ℝ) - 1) with hPmdef
  set Pp : ℝ := ∏ p ∈ N.primeFactors, ((p : ℝ) + 1) with hPpdef
  have hp2 : ∀ p ∈ N.primeFactors, (2 : ℝ) ≤ (p : ℝ) := by
    intro p hp
    exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
  have hPpos : (0 : ℝ) < P := by
    rw [hPdef]
    exact Finset.prod_pos fun p hp => by linarith [hp2 p hp]
  have hPmpos : (0 : ℝ) < Pm := by
    rw [hPmdef]
    exact Finset.prod_pos fun p hp => by linarith [hp2 p hp]
  have hφpos : (0 : ℝ) < (N.totient : ℝ) := by
    have := Nat.totient_pos.mpr (Nat.pos_of_ne_zero hN)
    exact_mod_cast this
  have hEuler : ∑ a ∈ N.divisors.filter (fun a => Squarefree a), (a : ℝ)⁻¹
      = ∏ p ∈ N.primeFactors, (1 + (p : ℝ)⁻¹) := by
    rw [← sum_divisors_ite_squarefree_prod hN (fun p => (p : ℝ)⁻¹), Finset.sum_filter]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases hsf : Squarefree a
    · rw [if_pos hsf, if_pos hsf, Finset.prod_inv_distrib]
      congr 1
      have h : ((∏ p ∈ a.primeFactors, p : ℕ) : ℝ) = (a : ℝ) := by
        exact_mod_cast congrArg (fun m : ℕ => (m : ℝ))
          (Nat.prod_primeFactors_of_squarefree hsf)
      rw [← h, Nat.cast_prod]
    · rw [if_neg hsf, if_neg hsf]
  have hprod : ∏ p ∈ N.primeFactors, (1 + (p : ℝ)⁻¹) = Pp / P := by
    rw [hPpdef, hPdef, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hp0 : (0 : ℝ) < (p : ℝ) := by linarith [hp2 p hp]
    field_simp
  have hid : (N.totient : ℝ) * P = (N : ℝ) * Pm := by
    have hnat := Nat.totient_mul_prod_primeFactors N
    have hc := congrArg (fun m : ℕ => (m : ℝ)) hnat
    simp only [Nat.cast_mul, Nat.cast_prod] at hc
    rw [hPdef, hPmdef]
    rw [hc]
    congr 1
    refine Finset.prod_congr rfl fun p hp => ?_
    have h1 : 1 ≤ p := (Nat.prime_of_mem_primeFactors hp).one_lt.le
    rw [Nat.cast_sub h1, Nat.cast_one]
  have hPmPp : Pm * Pp ≤ P * P := by
    rw [hPmdef, hPpdef, hPdef, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod (fun p hp => by nlinarith [hp2 p hp]) ?_
    intro p hp
    nlinarith [hp2 p hp]
  rw [hEuler, hprod, div_le_div_iff₀ hPpos hφpos]
  nlinarith [hPmPp, hPmpos, hPpos, hφpos, hid, mul_pos hPpos hφpos]
noncomputable def qR (N : ℕ) (R : ℝ) : ℕ :=
  ∏ p ∈ N.primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ R), p
noncomputable def QR (N : ℕ) (R : ℝ) : ℝ := ((qR N R).totient : ℝ) / (qR N R : ℝ)
lemma qR_squarefree (N : ℕ) (R : ℝ) : Squarefree (qR N R) := by
  rw [qR]
  exact squarefree_prod_primes fun p hp =>
    Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
lemma qR_ne_zero (N : ℕ) (R : ℝ) : qR N R ≠ 0 := (qR_squarefree N R).ne_zero
lemma qR_pos (N : ℕ) (R : ℝ) : 0 < qR N R := Nat.pos_of_ne_zero (qR_ne_zero N R)
lemma qR_dvd (N : ℕ) (R : ℝ) : qR N R ∣ N := by
  refine dvd_trans ?_ (Nat.prod_primeFactors_dvd N)
  rw [qR]
  exact Finset.prod_dvd_prod_of_subset _ _ (fun p : ℕ => p) (Finset.filter_subset _ _)
lemma coprime_qR_iff {N : ℕ} (hN : N ≠ 0) {R : ℝ} {b : ℕ} (hb0 : b ≠ 0)
    (hb : (b : ℝ) ≤ R) : b.Coprime (qR N R) ↔ b.Coprime N := by
  constructor
  · intro h
    have h' : Nat.gcd b (qR N R) = 1 := h
    by_contra hcon
    have hne : Nat.gcd b N ≠ 1 := hcon
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
    have hpb : p ∣ b := hpd.trans (Nat.gcd_dvd_left _ _)
    have hpN : p ∣ N := hpd.trans (Nat.gcd_dvd_right _ _)
    have hple : (p : ℝ) ≤ R := by
      have hpleb : p ≤ b := Nat.le_of_dvd (Nat.pos_of_ne_zero hb0) hpb
      have : (p : ℝ) ≤ (b : ℝ) := by exact_mod_cast hpleb
      linarith
    have hmem : p ∈ N.primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ R) :=
      Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp, hpN, hN⟩, hple⟩
    have hpq : p ∣ qR N R := by
      rw [qR]; exact Finset.dvd_prod_of_mem (fun p : ℕ => p) hmem
    have hdg : p ∣ Nat.gcd b (qR N R) := Nat.dvd_gcd hpb hpq
    rw [h'] at hdg
    exact hp.one_lt.ne' (Nat.dvd_one.mp hdg)
  · intro h
    exact Nat.Coprime.coprime_dvd_right (qR_dvd N R) h
theorem P1_lower_log_QR (N : ℕ) [NeZero N] {R : ℝ} (hR : 0 ≤ R) :
    (1/2) * QR N R * Real.log R ≤ P1 N R := by
  classical
  have hN : N ≠ 0 := NeZero.ne N
  have hqne : qR N R ≠ 0 := qR_ne_zero N R
  have hqr : (0 : ℝ) < (qR N R : ℝ) := by exact_mod_cast qR_pos N R
  have hφq : (0 : ℝ) < ((qR N R).totient : ℝ) := by
    have := Nat.totient_pos.mpr (qR_pos N R); exact_mod_cast this
  have hqne' : (qR N R : ℝ) ≠ 0 := ne_of_gt hqr
  have hφne : ((qR N R).totient : ℝ) ≠ 0 := ne_of_gt hφq
  have hP0 : (0 : ℝ) ≤ P1 N R := P1_nonneg N R
  have hble : ∀ b : ℕ, b ≤ ⌊R⌋₊ → (b : ℝ) ≤ R := by
    intro b hb
    have h1 : (b : ℝ) ≤ (⌊R⌋₊ : ℝ) := by exact_mod_cast hb
    exact h1.trans (Nat.floor_le hR)
  have hSFnn : (0 : ℝ) ≤
      ∑ r ∈ (Finset.Icc 1 ⌊R⌋₊).filter (fun r => Squarefree r), (r : ℝ)⁻¹ :=
    Finset.sum_nonneg fun r _ => by positivity
  have hRsetq : (Finset.Icc 1 ⌊R⌋₊).filter (fun b => Squarefree b ∧ b.Coprime (qR N R))
      = Rset N R := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_Icc, mem_Rset]
    constructor
    · rintro ⟨⟨hb1, hb2⟩, hsf, hcop⟩
      exact ⟨⟨hb1, hb2⟩, hsf, (coprime_qR_iff hN (by omega) (hble b hb2)).mp hcop⟩
    · rintro ⟨⟨hb1, hb2⟩, hsf, hcop⟩
      exact ⟨⟨hb1, hb2⟩, hsf, (coprime_qR_iff hN (by omega) (hble b hb2)).mpr hcop⟩
  have h1 : Real.log R ≤ ∑ n ∈ Finset.Icc 1 ⌊R⌋₊, (n : ℝ)⁻¹ := by
    rw [← harmonic_eq_sum_Icc_m3]
    exact log_le_harmonic_floor R hR
  have h2 : ∑ n ∈ Finset.Icc 1 ⌊R⌋₊, (n : ℝ)⁻¹
      ≤ 2 * ∑ r ∈ (Finset.Icc 1 ⌊R⌋₊).filter (fun r => Squarefree r), (r : ℝ)⁻¹ := by
    refine (sum_inv_Icc_le_sq_mul_squarefree ⌊R⌋₊).trans ?_
    exact mul_le_mul_of_nonneg_right (sum_inv_sq_Icc_le ⌊R⌋₊) hSFnn
  have h3 : ∑ r ∈ (Finset.Icc 1 ⌊R⌋₊).filter (fun r => Squarefree r), (r : ℝ)⁻¹
      ≤ ((qR N R : ℝ) / ((qR N R).totient : ℝ)) * P1 N R := by
    refine (sum_inv_squarefree_le_split (qR N R) ⌊R⌋₊ hqne).trans ?_
    rw [hRsetq]
    exact mul_le_mul_of_nonneg_right (sum_inv_squarefree_divisors_le _ hqne) hP0
  have hfin : Real.log R ≤ 2 * ((qR N R : ℝ) / ((qR N R).totient : ℝ)) * P1 N R := by
    have := mul_le_mul_of_nonneg_left h3 (by norm_num : (0:ℝ) ≤ 2)
    linarith
  have hc0 : (0 : ℝ) ≤ 1/2 * (((qR N R).totient : ℝ) / (qR N R : ℝ)) := by positivity
  have hkey := mul_le_mul_of_nonneg_left hfin hc0
  have hsimp : 1/2 * (((qR N R).totient : ℝ) / (qR N R : ℝ))
      * (2 * ((qR N R : ℝ) / ((qR N R).totient : ℝ)) * P1 N R) = P1 N R := by
    field_simp
  rw [QR]
  linarith [hkey, hsimp.le, hsimp.ge]
theorem P1_lower_QR (N : ℕ) [NeZero N] {D : ℝ} (hD : 0 < D) :
    (1/200) * QR N (Rpar D) * Real.log D ≤ P1 N (Rpar D) := by
  have hR0 : (0 : ℝ) ≤ Rpar D := (Real.rpow_pos_of_pos hD _).le
  have hlog : Real.log (Rpar D) = Real.log D / 100 := by
    rw [Rpar, Real.log_rpow hD]; ring
  have h := P1_lower_log_QR N hR0
  rw [hlog] at h
  calc (1/200) * QR N (Rpar D) * Real.log D
      = 1/2 * QR N (Rpar D) * (Real.log D / 100) := by ring
    _ ≤ P1 N (Rpar D) := h
end Detector
end Carmichael
end
section
namespace Carmichael
open Complex
open scoped Real
namespace GammaStrip
def CGamma : ℝ := 5184
private lemma le_of_sq_le_sq₀ {A B : ℝ} (hB : 0 ≤ B) (h : A ^ 2 ≤ B ^ 2) : A ≤ B := by
  nlinarith
lemma norm_sin_sq (w : ℂ) :
    ‖Complex.sin w‖ ^ 2 = Real.sin w.re ^ 2 + Real.sinh w.im ^ 2 := by
  have hre : (Complex.sin w).re = Real.sin w.re * Real.cosh w.im := by
    rw [Complex.sin_eq]
    simp [Complex.add_re, Complex.mul_re, ← Complex.ofReal_sin, ← Complex.ofReal_cosh,
      ← Complex.ofReal_cos, ← Complex.ofReal_sinh]
  have him : (Complex.sin w).im = Real.cos w.re * Real.sinh w.im := by
    rw [Complex.sin_eq]
    simp [Complex.add_im, Complex.mul_im, ← Complex.ofReal_sin, ← Complex.ofReal_cosh,
      ← Complex.ofReal_cos, ← Complex.ofReal_sinh]
  have hn : ‖Complex.sin w‖ ^ 2 = (Complex.sin w).re ^ 2 + (Complex.sin w).im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  rw [hn, hre, him]
  linear_combination (Real.sin w.re ^ 2) * Real.cosh_sq_sub_sinh_sq w.im
    + (Real.sinh w.im ^ 2) * Real.sin_sq_add_cos_sq w.re
lemma abs_sin_re_le_norm_sin (w : ℂ) : |Real.sin w.re| ≤ ‖Complex.sin w‖ :=
  le_of_sq_le_sq₀ (norm_nonneg _) (by
    rw [sq_abs, norm_sin_sq]; nlinarith [sq_nonneg (Real.sinh w.im)])
lemma abs_sinh_im_le_norm_sin (w : ℂ) : |Real.sinh w.im| ≤ ‖Complex.sin w‖ :=
  le_of_sq_le_sq₀ (norm_nonneg _) (by
    rw [sq_abs, norm_sin_sq]; nlinarith [sq_nonneg (Real.sin w.re)])
private lemma cos_eq_sin_sub (w : ℂ) :
    Complex.cos w = Complex.sin ((↑π / 2 : ℂ) - w) := (Complex.sin_pi_div_two_sub w).symm
lemma abs_cos_re_le_norm_cos (w : ℂ) : |Real.cos w.re| ≤ ‖Complex.cos w‖ := by
  have h := abs_sin_re_le_norm_sin ((↑π / 2 : ℂ) - w)
  rw [← cos_eq_sin_sub w] at h
  have hre : ((↑π / 2 : ℂ) - w).re = π / 2 - w.re := by
    simp [Complex.sub_re]
  rw [hre, Real.sin_pi_div_two_sub] at h
  exact h
lemma abs_sinh_im_le_norm_cos (w : ℂ) : |Real.sinh w.im| ≤ ‖Complex.cos w‖ := by
  have h := abs_sinh_im_le_norm_sin ((↑π / 2 : ℂ) - w)
  rw [← cos_eq_sin_sub w] at h
  have him : ((↑π / 2 : ℂ) - w).im = -w.im := by
    simp [Complex.sub_im]
  rw [him, Real.sinh_neg, abs_neg] at h
  exact h
lemma norm_Gamma_one_sub_mul_cos_le {s : ℂ} (h1 : -(1/2 : ℝ) ≤ s.re) (h2 : s.re ≤ 1/2) :
    ‖Complex.Gamma (1 - s) * Complex.cos (↑π * s / 2)‖ ≤ 3 * (2 + ‖s‖) := by
  have h := Carmichael.norm_Gamma_one_sub_mul_sin_le 1 h1 h2
  rw [show (↑π * (s + ((1:ℝ):ℂ)) / 2) = ↑π/2 - -(↑π * s / 2) from by push_cast; ring,
    Complex.sin_pi_div_two_sub, Complex.cos_neg] at h
  exact h
set_option maxHeartbeats 1000000 in
theorem norm_Gamma_mid (z : ℂ) (h1 : (1:ℝ)/2 ≤ z.re) (h2 : z.re ≤ 3/2) :
    ‖Complex.Gamma z‖ ≤ 12 * (5/2 + |z.im|) * Real.exp (-(3/2) * |z.im|) := by
  set u : ℝ := |z.im| with hu
  have hu0 : (0:ℝ) ≤ u := abs_nonneg _
  have hpi1 : (3:ℝ) ≤ π := by linarith [Real.pi_gt_three]
  have hpi2 : π ≤ 3.15 := by linarith [Real.pi_lt_d2]
  set s : ℂ := 1 - z with hsdef
  have hsre : s.re = 1 - z.re := by rw [hsdef]; simp [Complex.sub_re]
  have hsim : s.im = -z.im := by rw [hsdef]; simp [Complex.sub_im]
  have hs1 : -(1/2 : ℝ) ≤ s.re := by rw [hsre]; linarith
  have hs2 : s.re ≤ 1/2 := by rw [hsre]; linarith
  have hstrip := norm_Gamma_one_sub_mul_cos_le hs1 hs2
  rw [show (1:ℂ) - s = z from by rw [hsdef]; ring] at hstrip
  set w : ℂ := (↑π * s / 2) with hwdef
  have hwval : w = ((π/2 : ℝ) : ℂ) * s := by rw [hwdef]; push_cast; ring
  have hwre : w.re = (π/2) * s.re := by
    rw [hwval, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]; ring
  have hwim : w.im = (π/2) * s.im := by
    rw [hwval, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]; ring
  have hwre_abs : |w.re| ≤ 0.7875 := by
    rw [hwre, abs_mul, abs_of_pos (by linarith : (0:ℝ) < π/2)]
    have : |s.re| ≤ 1/2 := by rw [abs_le]; constructor <;> linarith
    nlinarith [abs_nonneg s.re]
  have hcosre : (0.68 : ℝ) ≤ Real.cos w.re := by
    have hb := Real.one_sub_sq_div_two_le_cos (x := w.re)
    nlinarith [abs_nonneg w.re, sq_abs w.re]
  have hA : (0.68 : ℝ) ≤ ‖Complex.cos w‖ := by
    have h := abs_cos_re_le_norm_cos w
    rw [abs_of_nonneg (by linarith : (0:ℝ) ≤ Real.cos w.re)] at h
    linarith
  have hwim_abs : |w.im| = π * u / 2 := by
    rw [hwim, hsim, abs_mul, abs_neg, abs_of_pos (by linarith : (0:ℝ) < π/2), ← hu]
    ring
  have hB : Real.sinh (π * u / 2) ≤ ‖Complex.cos w‖ := by
    have h := abs_sinh_im_le_norm_cos w
    rwa [Real.abs_sinh, hwim_abs] at h
  have hB' : Real.sinh (3 * u / 2) ≤ ‖Complex.cos w‖ := by
    refine le_trans (Real.sinh_le_sinh.mpr ?_) hB
    nlinarith
  have hsinh_low : (Real.exp (3 * u / 2) - 1) / 2 ≤ Real.sinh (3 * u / 2) := by
    rw [Real.sinh_eq]
    have h1 : Real.exp (-(3 * u / 2)) ≤ 1 := by
      rw [Real.exp_le_one_iff]; linarith
    linarith
  have hE : (0:ℝ) < Real.exp (3 * u / 2) := Real.exp_pos _
  have hcos_low : Real.exp (3 * u / 2) / 4 ≤ ‖Complex.cos w‖ := by
    linarith [hA, hB', hsinh_low]
  have hnorm_s : ‖s‖ ≤ 1/2 + u := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    have hre : |s.re| ≤ 1/2 := by rw [hsre, abs_le]; constructor <;> linarith
    have him : |s.im| = u := by rw [hsim, abs_neg, hu]
    linarith
  have hG0 : (0:ℝ) ≤ ‖Complex.Gamma z‖ := norm_nonneg _
  have hkey : ‖Complex.Gamma z‖ * ‖Complex.cos w‖ ≤ 3 * (5/2 + u) := by
    rw [← norm_mul]
    exact hstrip.trans (by linarith)
  have hfinal : ‖Complex.Gamma z‖ * Real.exp (3 * u / 2) ≤ 12 * (5/2 + u) := by
    nlinarith [hkey, hcos_low, hG0]
  calc ‖Complex.Gamma z‖
      = (‖Complex.Gamma z‖ * Real.exp (3 * u / 2)) * (Real.exp (3 * u / 2))⁻¹ := by
        field_simp
    _ ≤ (12 * (5/2 + u)) * (Real.exp (3 * u / 2))⁻¹ :=
        mul_le_mul_of_nonneg_right hfinal (by positivity)
    _ = 12 * (5/2 + u) * Real.exp (-(3/2) * u) := by
        rw [← Real.exp_neg]; ring_nf
private lemma poly_le_exp_half (u : ℝ) (hu : 0 ≤ u) :
    12 * (2 + u) * (1 + u) * (5/2 + u) ≤ 2592 * Real.exp (u/2) := by
  have h6 : (1:ℝ) + u/6 ≤ Real.exp (u/6) := by linarith [Real.add_one_le_exp (u/6)]
  have hpos : (0:ℝ) ≤ 1 + u/6 := by linarith
  have hE : (0:ℝ) < Real.exp (u/6) := Real.exp_pos _
  have hsq : (1 + u/6) * (1 + u/6) ≤ Real.exp (u/6) * Real.exp (u/6) :=
    mul_le_mul h6 h6 hpos hE.le
  have hcube : (1 + u/6) * (1 + u/6) * (1 + u/6)
      ≤ Real.exp (u/6) * Real.exp (u/6) * Real.exp (u/6) :=
    mul_le_mul hsq h6 hpos (by positivity)
  have hexp : Real.exp (u/6) * Real.exp (u/6) * Real.exp (u/6) = Real.exp (u/2) := by
    rw [← Real.exp_add, ← Real.exp_add]; ring_nf
  rw [← hexp]
  nlinarith [hcube, hu]
private lemma norm_Gamma_mid_at (z : ℂ) (h1 : (1:ℝ)/2 ≤ z.re) (h2 : z.re ≤ 3/2)
    (u : ℝ) (hueq : |z.im| = u) :
    ‖Complex.Gamma z‖ ≤ 12 * (5/2 + u) * Real.exp (-(3/2) * u) := by
  rw [← hueq]; exact norm_Gamma_mid z h1 h2
private lemma Gamma_eq_shift (z : ℂ) (hz : z - 1 ≠ 0) :
    Complex.Gamma z = (z - 1) * Complex.Gamma (z - 1) := by
  have h := Complex.Gamma_add_one (z - 1) hz
  rwa [sub_add_cancel] at h
set_option maxHeartbeats 1000000 in
theorem norm_Gamma_right (z : ℂ) (h1 : (1:ℝ)/2 ≤ z.re) (h2 : z.re ≤ 3) :
    ‖Complex.Gamma z‖ ≤ 2592 * Real.exp (-|z.im|) := by
  set u : ℝ := |z.im| with hu
  have hu0 : (0:ℝ) ≤ u := abs_nonneg _
  have hu2 : (0:ℝ) ≤ u ^ 2 := sq_nonneg u
  have hu3 : (0:ℝ) ≤ u ^ 3 := by positivity
  have hE0 : (0:ℝ) < Real.exp (-(3/2) * u) := Real.exp_pos _
  set P : ℝ := 12 * (2 + u) * (1 + u) * (5/2 + u) with hPdef
  have hP0 : (0:ℝ) ≤ P := by rw [hPdef]; positivity
  have hmain : ‖Complex.Gamma z‖ ≤ P * Real.exp (-(3/2) * u) := by
    rcases le_or_gt z.re (3/2 : ℝ) with hA | hA
    · have h := norm_Gamma_mid_at z h1 hA u rfl
      have hfac : 12 * (5/2 + u) ≤ P := by rw [hPdef]; nlinarith [hu0, hu2, hu3]
      calc ‖Complex.Gamma z‖ ≤ 12 * (5/2 + u) * Real.exp (-(3/2) * u) := h
        _ ≤ P * Real.exp (-(3/2) * u) := mul_le_mul_of_nonneg_right hfac hE0.le
    rcases le_or_gt z.re (5/2 : ℝ) with hB | hB
    ·
      have hre1 : (z - 1).re = z.re - 1 := by simp [Complex.sub_re]
      have him1 : (z - 1).im = z.im := by simp [Complex.sub_im]
      have hne : z - 1 ≠ 0 := by
        intro h
        rw [h] at hre1
        simp at hre1
        linarith
      have hb := norm_Gamma_mid_at (z - 1) (by rw [hre1]; linarith) (by rw [hre1]; linarith)
        u (by rw [him1, hu])
      have hnz : ‖z - 1‖ ≤ 3/2 + u := by
        refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
        have hr : |(z - 1).re| ≤ 3/2 := by rw [hre1, abs_le]; constructor <;> linarith
        have hi : |(z - 1).im| = u := by rw [him1, hu]
        linarith
      have hfac : (3/2 + u) * (12 * (5/2 + u)) ≤ P := by rw [hPdef]; nlinarith [hu0, hu2, hu3]
      calc ‖Complex.Gamma z‖ = ‖z - 1‖ * ‖Complex.Gamma (z - 1)‖ := by
            rw [← norm_mul, ← Gamma_eq_shift z hne]
        _ ≤ (3/2 + u) * (12 * (5/2 + u) * Real.exp (-(3/2) * u)) := by
            refine mul_le_mul hnz hb (norm_nonneg _) (by linarith)
        _ = ((3/2 + u) * (12 * (5/2 + u))) * Real.exp (-(3/2) * u) := by ring
        _ ≤ P * Real.exp (-(3/2) * u) := mul_le_mul_of_nonneg_right hfac hE0.le
    ·
      have hre1 : (z - 1).re = z.re - 1 := by simp [Complex.sub_re]
      have him1 : (z - 1).im = z.im := by simp [Complex.sub_im]
      have hre2 : (z - 1 - 1).re = z.re - 2 := by simp [Complex.sub_re]; ring
      have him2 : (z - 1 - 1).im = z.im := by simp [Complex.sub_im]
      have hne1 : z - 1 ≠ 0 := by
        intro h; rw [h] at hre1; simp at hre1; linarith
      have hne2 : (z - 1) - 1 ≠ 0 := by
        intro h; rw [h] at hre2; simp at hre2; linarith
      have hb := norm_Gamma_mid_at (z - 1 - 1) (by rw [hre2]; linarith)
        (by rw [hre2]; linarith) u (by rw [him2, hu])
      have hn1 : ‖z - 1‖ ≤ 2 + u := by
        refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
        have hr : |(z - 1).re| ≤ 2 := by rw [hre1, abs_le]; constructor <;> linarith
        have hi : |(z - 1).im| = u := by rw [him1, hu]
        linarith
      have hn2 : ‖z - 1 - 1‖ ≤ 1 + u := by
        refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
        have hr : |(z - 1 - 1).re| ≤ 1 := by rw [hre2, abs_le]; constructor <;> linarith
        have hi : |(z - 1 - 1).im| = u := by rw [him2, hu]
        linarith
      have hfac : (2 + u) * ((1 + u) * (12 * (5/2 + u))) ≤ P := by rw [hPdef]; nlinarith [hu0, hu2, hu3]
      have hstep : ‖Complex.Gamma (z - 1)‖
          ≤ (1 + u) * (12 * (5/2 + u) * Real.exp (-(3/2) * u)) := by
        calc ‖Complex.Gamma (z - 1)‖ = ‖z - 1 - 1‖ * ‖Complex.Gamma (z - 1 - 1)‖ := by
              rw [← norm_mul, ← Gamma_eq_shift (z - 1) hne2]
          _ ≤ (1 + u) * (12 * (5/2 + u) * Real.exp (-(3/2) * u)) :=
              mul_le_mul hn2 hb (norm_nonneg _) (by linarith)
      calc ‖Complex.Gamma z‖ = ‖z - 1‖ * ‖Complex.Gamma (z - 1)‖ := by
            rw [← norm_mul, ← Gamma_eq_shift z hne1]
        _ ≤ (2 + u) * ((1 + u) * (12 * (5/2 + u) * Real.exp (-(3/2) * u))) := by
            refine mul_le_mul hn1 hstep (norm_nonneg _) (by linarith)
        _ = ((2 + u) * ((1 + u) * (12 * (5/2 + u)))) * Real.exp (-(3/2) * u) := by ring
        _ ≤ P * Real.exp (-(3/2) * u) := mul_le_mul_of_nonneg_right hfac hE0.le
  have hEh : (0:ℝ) < Real.exp (u/2) := Real.exp_pos _
  have hEn : (0:ℝ) < Real.exp (-(u/2)) := Real.exp_pos _
  have heq : Real.exp (-(u/2)) * Real.exp (u/2) = 1 := by
    rw [← Real.exp_add]; simp
  have hPabs : P * Real.exp (-(u/2)) ≤ 2592 := by
    have hpoly : P ≤ 2592 * Real.exp (u/2) := by rw [hPdef]; exact poly_le_exp_half u hu0
    nlinarith [hpoly, hEn, heq]
  have hsplit : Real.exp (-(3/2) * u) = Real.exp (-(u/2)) * Real.exp (-u) := by
    rw [← Real.exp_add]; ring_nf
  calc ‖Complex.Gamma z‖ ≤ P * Real.exp (-(3/2) * u) := hmain
    _ = (P * Real.exp (-(u/2))) * Real.exp (-u) := by rw [hsplit]; ring
    _ ≤ 2592 * Real.exp (-u) := mul_le_mul_of_nonneg_right hPabs (Real.exp_pos _).le
lemma CGamma_def : CGamma = 5184 := rfl
lemma CGamma_pos : 0 < CGamma := by rw [CGamma_def]; norm_num
private lemma inv_mul_le_two_mul_add_inv {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hab : 1 ≤ a + b) : (a * b)⁻¹ ≤ 2 * (a⁻¹ + b⁻¹) := by
  have hai : (0:ℝ) < a⁻¹ := by positivity
  have hbi : (0:ℝ) < b⁻¹ := by positivity
  rw [mul_inv]
  rcases le_or_gt (1/2 : ℝ) a with h | h
  · have h2 : a⁻¹ ≤ 2 := by
      have hc : a⁻¹ * a = 1 := inv_mul_cancel₀ ha.ne'
      nlinarith
    nlinarith
  · have hb2 : (1:ℝ)/2 ≤ b := by linarith
    have h2 : b⁻¹ ≤ 2 := by
      have hc : b⁻¹ * b = 1 := inv_mul_cancel₀ hb.ne'
      nlinarith
    nlinarith
private lemma Gamma_zero' : Complex.Gamma 0 = 0 := by simp
private lemma Gamma_neg_one' : Complex.Gamma (-1) = 0 := by
  have h := Complex.Gamma_neg_nat_eq_zero 1
  norm_num at h
  exact h
set_option maxHeartbeats 1000000 in
theorem norm_Gamma_strip (z : ℂ) (h1 : -(101/100 : ℝ) ≤ z.re) (h2 : z.re ≤ 3) :
    ‖Complex.Gamma z‖ ≤ CGamma * (‖z‖⁻¹ + ‖z + 1‖⁻¹ + 1) * Real.exp (-|z.im|) := by
  rw [CGamma_def]
  have hia : (0:ℝ) ≤ ‖z‖⁻¹ := by positivity
  have hib : (0:ℝ) ≤ ‖z + 1‖⁻¹ := by positivity
  have hexp0 : (0:ℝ) < Real.exp (-|z.im|) := Real.exp_pos _
  rcases le_or_gt (1/2 : ℝ) z.re with hR | hL
  · calc ‖Complex.Gamma z‖ ≤ 2592 * Real.exp (-|z.im|) := norm_Gamma_right z hR h2
      _ ≤ 5184 * (‖z‖⁻¹ + ‖z + 1‖⁻¹ + 1) * Real.exp (-|z.im|) := by
          have hc : (2592:ℝ) ≤ 5184 * (‖z‖⁻¹ + ‖z + 1‖⁻¹ + 1) := by linarith
          exact mul_le_mul_of_nonneg_right hc hexp0.le
  · by_cases hz0 : z = 0
    · rw [hz0, Gamma_zero', norm_zero]
      positivity
    by_cases hz1 : z = -1
    · rw [hz1, Gamma_neg_one', norm_zero]
      positivity
    have hz1ne : z + 1 ≠ 0 := fun h => hz1 (by linear_combination h)
    have hnz : (0:ℝ) < ‖z‖ := norm_pos_iff.mpr hz0
    have hnz1 : (0:ℝ) < ‖z + 1‖ := norm_pos_iff.mpr hz1ne
    have hstep1 : Complex.Gamma (z + 1) = z * Complex.Gamma z := Complex.Gamma_add_one z hz0
    have hstep2 : Complex.Gamma (z + 2) = (z + 1) * Complex.Gamma (z + 1) := by
      have h := Complex.Gamma_add_one (z + 1) hz1ne
      rw [show z + 1 + 1 = z + 2 from by ring] at h
      exact h
    have hprod : Complex.Gamma (z + 2) = (z + 1) * z * Complex.Gamma z := by
      rw [hstep2, hstep1]; ring
    have hre2 : (z + 2).re = z.re + 2 := by simp [Complex.add_re]
    have him2 : (z + 2).im = z.im := by simp [Complex.add_im]
    have hb := norm_Gamma_right (z + 2) (by rw [hre2]; linarith) (by rw [hre2]; linarith)
    rw [him2] at hb
    have hG : ‖Complex.Gamma z‖ * (‖z‖ * ‖z + 1‖) ≤ 2592 * Real.exp (-|z.im|) := by
      calc ‖Complex.Gamma z‖ * (‖z‖ * ‖z + 1‖)
          = ‖(z + 1) * z * Complex.Gamma z‖ := by
            rw [norm_mul, norm_mul]; ring
        _ = ‖Complex.Gamma (z + 2)‖ := by rw [hprod]
        _ ≤ 2592 * Real.exp (-|z.im|) := hb
    have hsum : (1:ℝ) ≤ ‖z‖ + ‖z + 1‖ := by
      have h := norm_sub_le (z + 1) z
      rw [show z + 1 - z = (1:ℂ) from by ring, norm_one] at h
      linarith
    have hkey := inv_mul_le_two_mul_add_inv hnz hnz1 hsum
    have hA0 : (0:ℝ) < ‖z‖ * ‖z + 1‖ := by positivity
    calc ‖Complex.Gamma z‖
        = (‖Complex.Gamma z‖ * (‖z‖ * ‖z + 1‖)) * (‖z‖ * ‖z + 1‖)⁻¹ := by
          field_simp
      _ ≤ (2592 * Real.exp (-|z.im|)) * (‖z‖ * ‖z + 1‖)⁻¹ :=
          mul_le_mul_of_nonneg_right hG (by positivity)
      _ ≤ (2592 * Real.exp (-|z.im|)) * (2 * (‖z‖⁻¹ + ‖z + 1‖⁻¹)) :=
          mul_le_mul_of_nonneg_left hkey (by positivity)
      _ ≤ 5184 * (‖z‖⁻¹ + ‖z + 1‖⁻¹ + 1) * Real.exp (-|z.im|) := by
          nlinarith [hexp0.le, hia, hib]
theorem norm_Gamma_le_of_dist (z : ℂ) (h1 : -(101/100 : ℝ) ≤ z.re) (h2 : z.re ≤ 3)
    (h3 : 1/100 ≤ ‖z‖) (h4 : 1/100 ≤ ‖z + 1‖) :
    ‖Complex.Gamma z‖ ≤ 201 * CGamma * Real.exp (-|z.im|) := by
  have hnz : (0:ℝ) < ‖z‖ := by linarith
  have hnz1 : (0:ℝ) < ‖z + 1‖ := by linarith
  have hia : ‖z‖⁻¹ ≤ 100 := by
    have hc : ‖z‖⁻¹ * ‖z‖ = 1 := inv_mul_cancel₀ hnz.ne'
    have : (0:ℝ) < ‖z‖⁻¹ := by positivity
    nlinarith
  have hib : ‖z + 1‖⁻¹ ≤ 100 := by
    have hc : ‖z + 1‖⁻¹ * ‖z + 1‖ = 1 := inv_mul_cancel₀ hnz1.ne'
    have : (0:ℝ) < ‖z + 1‖⁻¹ := by positivity
    nlinarith
  have hexp0 : (0:ℝ) < Real.exp (-|z.im|) := Real.exp_pos _
  refine (norm_Gamma_strip z h1 h2).trans ?_
  have hc : CGamma * (‖z‖⁻¹ + ‖z + 1‖⁻¹ + 1) ≤ 201 * CGamma := by
    have := CGamma_pos
    nlinarith
  exact mul_le_mul_of_nonneg_right hc hexp0.le
open MeasureTheory in
private lemma integrable_exp_neg_abs_half :
    Integrable (fun u : ℝ => Real.exp (-(1/2) * |u|)) := by
  rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0:ℝ))]
  refine IntegrableOn.union ?_ ?_
  · refine (integrableOn_exp_mul_Iic (a := 1/2) (by norm_num) 0).congr_fun ?_ measurableSet_Iic
    intro x hx
    simp only [Set.mem_Iic] at hx
    show Real.exp (1/2 * x) = Real.exp (-(1/2) * |x|)
    rw [abs_of_nonpos hx]
    congr 1
    ring
  · refine (integrableOn_exp_mul_Ioi (a := -(1/2)) (by norm_num) 0).congr_fun ?_
      measurableSet_Ioi
    intro x hx
    simp only [Set.mem_Ioi] at hx
    show Real.exp (-(1/2) * x) = Real.exp (-(1/2) * |x|)
    rw [abs_of_pos hx]
open MeasureTheory in
private lemma integral_exp_neg_abs_half : ∫ u : ℝ, Real.exp (-(1/2) * |u|) = 4 := by
  have h := integral_comp_abs (f := fun t : ℝ => Real.exp (-(1/2) * t))
  rw [integral_exp_mul_Ioi (by norm_num : (-(1/2):ℝ) < 0) 0] at h
  rw [h]
  norm_num
private lemma weight_le (t : ℝ) (ht : 0 ≤ t) :
    (1 + t) ^ 2 * Real.exp (-t) ≤ 8 * Real.exp (-(1/2) * t) := by
  have h6 : (1:ℝ) + t/6 ≤ Real.exp (t/6) := by linarith [Real.add_one_le_exp (t/6)]
  have hpos : (0:ℝ) ≤ 1 + t/6 := by linarith
  have hE : (0:ℝ) < Real.exp (t/6) := Real.exp_pos _
  have hsq : (1 + t/6) * (1 + t/6) ≤ Real.exp (t/6) * Real.exp (t/6) :=
    mul_le_mul h6 h6 hpos hE.le
  have hcube : (1 + t/6) * (1 + t/6) * (1 + t/6)
      ≤ Real.exp (t/6) * Real.exp (t/6) * Real.exp (t/6) :=
    mul_le_mul hsq h6 hpos (by positivity)
  have hexp : Real.exp (t/6) * Real.exp (t/6) * Real.exp (t/6) = Real.exp (t/2) := by
    rw [← Real.exp_add, ← Real.exp_add]; ring_nf
  have hkey : (1 + t) ^ 2 ≤ 8 * Real.exp (t/2) := by
    rw [← hexp]
    nlinarith [hcube, ht, mul_nonneg ht (sq_nonneg (t - 4.5))]
  have hsplit : Real.exp (-t) = Real.exp (-(1/2) * t) * Real.exp (-(t/2)) := by
    rw [← Real.exp_add]; ring_nf
  have hinv : Real.exp (t/2) * Real.exp (-(t/2)) = 1 := by
    rw [← Real.exp_add]; simp
  have hEn : (0:ℝ) < Real.exp (-(t/2)) := Real.exp_pos _
  calc (1 + t) ^ 2 * Real.exp (-t)
      = ((1 + t) ^ 2 * Real.exp (-(t/2))) * Real.exp (-(1/2) * t) := by rw [hsplit]; ring
    _ ≤ 8 * Real.exp (-(1/2) * t) := by
        have h8 : (1 + t) ^ 2 * Real.exp (-(t/2)) ≤ 8 := by nlinarith [hkey, hEn, hinv]
        exact mul_le_mul_of_nonneg_right h8 (Real.exp_pos _).le
private lemma line_ne_neg_nat {x₀ : ℝ} (h1 : -(101/100 : ℝ) ≤ x₀)
    (h3 : 1/100 ≤ |x₀|) (h4 : 1/100 ≤ |x₀ + 1|) (u : ℝ) (m : ℕ) :
    ((x₀ : ℂ) + (u : ℂ) * Complex.I) ≠ -(m : ℂ) := by
  intro hm
  have hre : x₀ = -(m : ℝ) := by
    have := congrArg Complex.re hm
    simpa using this
  match m with
  | 0 => rw [show ((0:ℕ):ℝ) = 0 from by norm_num] at hre; rw [hre] at h3; norm_num at h3
  | 1 => rw [show ((1:ℕ):ℝ) = 1 from by norm_num] at hre; rw [hre] at h4; norm_num at h4
  | (n+2) =>
    have hn : (0:ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have : ((n + 2 : ℕ) : ℝ) = (n : ℝ) + 2 := by push_cast; ring
    rw [this] at hre
    linarith
open MeasureTheory in
private lemma continuous_Gamma_line {x₀ : ℝ} (h1 : -(101/100 : ℝ) ≤ x₀)
    (h3 : 1/100 ≤ |x₀|) (h4 : 1/100 ≤ |x₀ + 1|) :
    Continuous (fun u : ℝ => Complex.Gamma ((x₀ : ℂ) + (u : ℂ) * Complex.I)) := by
  refine continuous_iff_continuousAt.mpr fun u => ?_
  have hinner : Continuous (fun u : ℝ => ((x₀ : ℂ) + (u : ℂ) * Complex.I)) := by fun_prop
  have hΓ : ContinuousAt Complex.Gamma ((x₀ : ℂ) + (u : ℂ) * Complex.I) :=
    (Complex.differentiableAt_Gamma _ (line_ne_neg_nat h1 h3 h4 u)).continuousAt
  exact ContinuousAt.comp (f := fun u : ℝ => ((x₀ : ℂ) + (u : ℂ) * Complex.I)) hΓ
    hinner.continuousAt
private lemma line_ptwise {x₀ : ℝ} (h1 : -(101/100 : ℝ) ≤ x₀) (h2 : x₀ ≤ 3)
    (h3 : 1/100 ≤ |x₀|) (h4 : 1/100 ≤ |x₀ + 1|) (u : ℝ) :
    ‖Complex.Gamma ((x₀ : ℂ) + (u : ℂ) * Complex.I)‖ * (1 + |u|) ^ 2
      ≤ (8 * (201 * CGamma)) * Real.exp (-(1/2) * |u|) := by
  have hCpos := CGamma_pos
  have hzre : ((x₀ : ℂ) + (u : ℂ) * Complex.I).re = x₀ := by simp
  have hzim : ((x₀ : ℂ) + (u : ℂ) * Complex.I).im = u := by simp
  have hnz : 1/100 ≤ ‖(x₀ : ℂ) + (u : ℂ) * Complex.I‖ := by
    have h := Complex.abs_re_le_norm ((x₀ : ℂ) + (u : ℂ) * Complex.I)
    rw [hzre] at h; linarith
  have hz1re : ((x₀ : ℂ) + (u : ℂ) * Complex.I + 1).re = x₀ + 1 := by
    rw [Complex.add_re, hzre]; simp
  have hnz1 : 1/100 ≤ ‖(x₀ : ℂ) + (u : ℂ) * Complex.I + 1‖ := by
    have h := Complex.abs_re_le_norm ((x₀ : ℂ) + (u : ℂ) * Complex.I + 1)
    rw [hz1re] at h; linarith
  have hg := norm_Gamma_le_of_dist ((x₀ : ℂ) + (u : ℂ) * Complex.I)
    (by rw [hzre]; linarith) (by rw [hzre]; linarith) hnz hnz1
  rw [hzim] at hg
  have hw := weight_le |u| (abs_nonneg u)
  have hK0 : (0:ℝ) ≤ 201 * CGamma := by linarith
  calc ‖Complex.Gamma ((x₀ : ℂ) + (u : ℂ) * Complex.I)‖ * (1 + |u|) ^ 2
      ≤ (201 * CGamma * Real.exp (-|u|)) * (1 + |u|) ^ 2 :=
        mul_le_mul_of_nonneg_right hg (by positivity)
    _ = (201 * CGamma) * ((1 + |u|) ^ 2 * Real.exp (-|u|)) := by ring
    _ ≤ (201 * CGamma) * (8 * Real.exp (-(1/2) * |u|)) :=
        mul_le_mul_of_nonneg_left hw hK0
    _ = (8 * (201 * CGamma)) * Real.exp (-(1/2) * |u|) := by ring
open MeasureTheory in
theorem integrable_norm_Gamma_line {x₀ : ℝ} (h1 : -(101/100 : ℝ) ≤ x₀) (h2 : x₀ ≤ 3)
    (h3 : 1/100 ≤ |x₀|) (h4 : 1/100 ≤ |x₀ + 1|) :
    Integrable (fun u : ℝ =>
      ‖Complex.Gamma ((x₀ : ℂ) + (u : ℂ) * Complex.I)‖ * (1 + |u|) ^ 2) := by
  have hcont : Continuous (fun u : ℝ =>
      ‖Complex.Gamma ((x₀ : ℂ) + (u : ℂ) * Complex.I)‖ * (1 + |u|) ^ 2) :=
    ((continuous_Gamma_line h1 h3 h4).norm).mul (by fun_prop)
  refine Integrable.mono' (g := fun u : ℝ => (8 * (201 * CGamma)) * Real.exp (-(1/2) * |u|))
    (integrable_exp_neg_abs_half.const_mul _) hcont.aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall fun u => ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact line_ptwise h1 h2 h3 h4 u
open MeasureTheory in
theorem integral_norm_Gamma_line_le {x₀ : ℝ} (h1 : -(101/100 : ℝ) ≤ x₀) (h2 : x₀ ≤ 3)
    (h3 : 1/100 ≤ |x₀|) (h4 : 1/100 ≤ |x₀ + 1|) :
    ∫ u : ℝ, ‖Complex.Gamma ((x₀ : ℂ) + (u : ℂ) * Complex.I)‖ * (1 + |u|) ^ 2
      ≤ 6432 * CGamma := by
  have hbound := integral_mono_of_nonneg
    (f := fun u : ℝ => ‖Complex.Gamma ((x₀ : ℂ) + (u : ℂ) * Complex.I)‖ * (1 + |u|) ^ 2)
    (g := fun u : ℝ => (8 * (201 * CGamma)) * Real.exp (-(1/2) * |u|))
    (Filter.Eventually.of_forall fun u => by positivity)
    (integrable_exp_neg_abs_half.const_mul _)
    (Filter.Eventually.of_forall fun u => line_ptwise h1 h2 h3 h4 u)
  refine hbound.trans ?_
  rw [integral_const_mul, integral_exp_neg_abs_half]
  rw [CGamma_def]
  norm_num
end GammaStrip
end Carmichael
end
section
namespace Carmichael
open Complex Set intervalIntegral
open scoped Real Topology Interval
section Helpers
lemma re_coord (x t : ℝ) : ((x : ℂ) + t * I).re = x := by simp
lemma im_coord (x t : ℝ) : ((x : ℂ) + t * I).im = t := by simp
end Helpers
section RectInt
noncomputable def rectInt (f : ℂ → ℂ) (z w : ℂ) : ℂ :=
  (∫ x : ℝ in z.re..w.re, f (x + z.im * I)) - (∫ x : ℝ in z.re..w.re, f (x + w.im * I)) +
    I • (∫ y : ℝ in z.im..w.im, f (w.re + y * I)) -
    I • (∫ y : ℝ in z.im..w.im, f (z.re + y * I))
theorem rectInt_eq_zero {f : ℂ → ℂ} {z w : ℂ} (s : Set ℂ) (hs : s.Countable)
    (Hc : ContinuousOn f ([[z.re, w.re]] ×ℂ [[z.im, w.im]]))
    (Hd : ∀ x ∈ (Set.Ioo (min z.re w.re) (max z.re w.re) ×ℂ
        Set.Ioo (min z.im w.im) (max z.im w.im)) \ s,
      DifferentiableAt ℂ f x) :
    rectInt f z w = 0 :=
  Complex.integral_boundary_rect_eq_zero_of_differentiable_on_off_countable f z w s hs Hc Hd
def rectFrame (z w : ℂ) : Set ℂ :=
  {s | (s.re ∈ [[z.re, w.re]] ∧ (s.im = z.im ∨ s.im = w.im)) ∨
       (s.im ∈ [[z.im, w.im]] ∧ (s.re = z.re ∨ s.re = w.re))}
lemma mem_rectFrame_horiz {z w : ℂ} {x t : ℝ} (hx : x ∈ [[z.re, w.re]])
    (ht : t = z.im ∨ t = w.im) : ((x : ℂ) + t * I) ∈ rectFrame z w := by
  left
  refine ⟨?_, ?_⟩
  · rwa [re_coord]
  · rw [im_coord]; exact ht
lemma mem_rectFrame_vert {z w : ℂ} {x t : ℝ} (ht : t ∈ [[z.im, w.im]])
    (hx : x = z.re ∨ x = w.re) : ((x : ℂ) + t * I) ∈ rectFrame z w := by
  right
  refine ⟨?_, ?_⟩
  · rwa [im_coord]
  · rw [re_coord]; exact hx
lemma rectFrame_subset (z w : ℂ) :
    rectFrame z w ⊆ [[z.re, w.re]] ×ℂ [[z.im, w.im]] := by
  rintro s hs
  rw [Complex.mem_reProdIm]
  rcases hs with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩
  · exact ⟨h1, h2 ▸ left_mem_uIcc⟩
  · exact ⟨h1, h2 ▸ right_mem_uIcc⟩
  · exact ⟨h2 ▸ left_mem_uIcc, h1⟩
  · exact ⟨h2 ▸ right_mem_uIcc, h1⟩
lemma continuousOn_horiz {f : ℂ → ℂ} {z w : ℂ} (hf : ContinuousOn f (rectFrame z w))
    {t : ℝ} (ht : t = z.im ∨ t = w.im) :
    ContinuousOn (fun x : ℝ => f ((x : ℂ) + t * I)) [[z.re, w.re]] := by
  apply hf.comp ((Complex.continuous_ofReal.add continuous_const).continuousOn)
  intro x hx
  exact mem_rectFrame_horiz hx ht
lemma continuousOn_vert {f : ℂ → ℂ} {z w : ℂ} (hf : ContinuousOn f (rectFrame z w))
    {x : ℝ} (hx : x = z.re ∨ x = w.re) :
    ContinuousOn (fun t : ℝ => f ((x : ℂ) + t * I)) [[z.im, w.im]] := by
  apply hf.comp
  · exact (continuous_const.add ((Complex.continuous_ofReal.mul continuous_const))).continuousOn
  · intro t ht
    exact mem_rectFrame_vert ht hx
lemma intervalIntegrable_horiz {f : ℂ → ℂ} {z w : ℂ} (hf : ContinuousOn f (rectFrame z w))
    {t : ℝ} (ht : t = z.im ∨ t = w.im) :
    IntervalIntegrable (fun x : ℝ => f ((x : ℂ) + t * I)) MeasureTheory.volume z.re w.re :=
  (continuousOn_horiz hf ht).intervalIntegrable
lemma intervalIntegrable_vert {f : ℂ → ℂ} {z w : ℂ} (hf : ContinuousOn f (rectFrame z w))
    {x : ℝ} (hx : x = z.re ∨ x = w.re) :
    IntervalIntegrable (fun t : ℝ => f ((x : ℂ) + t * I)) MeasureTheory.volume z.im w.im :=
  (continuousOn_vert hf hx).intervalIntegrable
theorem rectInt_congr {f g : ℂ → ℂ} {z w : ℂ} (h : ∀ s ∈ rectFrame z w, f s = g s) :
    rectInt f z w = rectInt g z w := by
  unfold rectInt
  rw [intervalIntegral.integral_congr (g := fun x : ℝ => g ((x : ℂ) + z.im * I))
      (fun x hx => h _ (mem_rectFrame_horiz hx (Or.inl rfl))),
    intervalIntegral.integral_congr (g := fun x : ℝ => g ((x : ℂ) + w.im * I))
      (fun x hx => h _ (mem_rectFrame_horiz hx (Or.inr rfl))),
    intervalIntegral.integral_congr (g := fun y : ℝ => g ((w.re : ℂ) + y * I))
      (fun y hy => h _ (mem_rectFrame_vert hy (Or.inr rfl))),
    intervalIntegral.integral_congr (g := fun y : ℝ => g ((z.re : ℂ) + y * I))
      (fun y hy => h _ (mem_rectFrame_vert hy (Or.inl rfl)))]
theorem rectInt_const_mul (c : ℂ) (f : ℂ → ℂ) (z w : ℂ) :
    rectInt (fun s => c * f s) z w = c * rectInt f z w := by
  unfold rectInt
  simp only [intervalIntegral.integral_const_mul, smul_eq_mul]
  ring
theorem rectInt_add {f g : ℂ → ℂ} {z w : ℂ} (hf : ContinuousOn f (rectFrame z w))
    (hg : ContinuousOn g (rectFrame z w)) :
    rectInt (fun s => f s + g s) z w = rectInt f z w + rectInt g z w := by
  unfold rectInt
  rw [intervalIntegral.integral_add (intervalIntegrable_horiz hf (Or.inl rfl))
      (intervalIntegrable_horiz hg (Or.inl rfl)),
    intervalIntegral.integral_add (intervalIntegrable_horiz hf (Or.inr rfl))
      (intervalIntegrable_horiz hg (Or.inr rfl)),
    intervalIntegral.integral_add (intervalIntegrable_vert hf (Or.inr rfl))
      (intervalIntegrable_vert hg (Or.inr rfl)),
    intervalIntegral.integral_add (intervalIntegrable_vert hf (Or.inl rfl))
      (intervalIntegrable_vert hg (Or.inl rfl))]
  simp only [smul_eq_mul]
  ring
end RectInt
section Winding
lemma log_sub_log_neg_of_im_pos {v : ℂ} (hv : 0 < v.im) :
    Complex.log v - Complex.log (-v) = π * I := by
  apply Complex.ext
  · rw [Complex.sub_re, Complex.log_re, Complex.log_re, norm_neg, sub_self]
    simp [Complex.mul_re]
  · rw [Complex.sub_im, Complex.log_im, Complex.log_im,
      Complex.arg_neg_eq_arg_sub_pi_of_im_pos hv]
    simp [Complex.mul_im]
lemma log_neg_sub_log_of_im_neg {v : ℂ} (hv : v.im < 0) :
    Complex.log (-v) - Complex.log v = π * I := by
  apply Complex.ext
  · rw [Complex.sub_re, Complex.log_re, Complex.log_re, norm_neg, sub_self]
    simp [Complex.mul_re]
  · rw [Complex.sub_im, Complex.log_im, Complex.log_im,
      Complex.arg_neg_eq_arg_add_pi_of_im_neg hv]
    simp [Complex.mul_im]
lemma integral_horiz_inv {p : ℂ} {t : ℝ} (ht : t ≠ p.im) (a b : ℝ) :
    (∫ x : ℝ in a..b, ((x : ℂ) + t * I - p)⁻¹) =
      Complex.log ((b : ℂ) + t * I - p) - Complex.log ((a : ℂ) + t * I - p) := by
  have him : ∀ x : ℝ, ((x : ℂ) + t * I - p).im ≠ 0 := by
    intro x
    rw [Complex.sub_im, im_coord]
    exact sub_ne_zero.mpr ht
  have hne : ∀ x : ℝ, ((x : ℂ) + t * I - p) ≠ 0 := fun x h => him x (by rw [h]; rfl)
  have hderiv : ∀ x ∈ [[a, b]],
      HasDerivAt (fun x : ℝ => Complex.log ((x : ℂ) + t * I - p))
        (((x : ℂ) + t * I - p)⁻¹) x := by
    intro x _
    have h1 : HasDerivAt (fun s : ℂ => s + (t * I - p)) 1 (x : ℂ) :=
      (hasDerivAt_id _).add_const _
    have h2 : ((x : ℂ) + (t * I - p)) ∈ Complex.slitPlane := by
      rw [Complex.mem_slitPlane_iff]
      right
      have := him x
      rwa [sub_eq_add_neg, add_assoc, ← sub_eq_add_neg (t * I : ℂ) p] at this
    have h3 := (h1.clog h2).comp_ofReal (z := x)
    have h4 : (fun y : ℝ => Complex.log ((y : ℂ) + (t * I - p))) =
        fun y : ℝ => Complex.log ((y : ℂ) + t * I - p) := by
      funext y
      rw [add_sub_assoc]
    rw [h4] at h3
    simpa [one_div, add_sub_assoc] using h3
  have hcont : Continuous fun x : ℝ => ((x : ℂ) + t * I - p)⁻¹ := by
    apply Continuous.inv₀
    · exact (Complex.continuous_ofReal.add continuous_const).sub continuous_const
    · exact hne
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)
lemma integral_vert_inv_right {p : ℂ} {x : ℝ} (hx : p.re < x) (t₁ t₂ : ℝ) :
    (∫ y : ℝ in t₁..t₂, I * ((x : ℂ) + y * I - p)⁻¹) =
      Complex.log ((x : ℂ) + t₂ * I - p) - Complex.log ((x : ℂ) + t₁ * I - p) := by
  have hre : ∀ y : ℝ, ((x : ℂ) + y * I - p).re = x - p.re := by
    intro y
    rw [Complex.sub_re, re_coord]
  have hne : ∀ y : ℝ, ((x : ℂ) + y * I - p) ≠ 0 := by
    intro y h
    have := hre y
    rw [h] at this
    simp at this
    linarith
  have hderiv : ∀ y ∈ [[t₁, t₂]],
      HasDerivAt (fun y : ℝ => Complex.log ((x : ℂ) + y * I - p))
        (I * ((x : ℂ) + y * I - p)⁻¹) y := by
    intro y _
    have h1 : HasDerivAt (fun s : ℂ => (x : ℂ) + s * I - p) I (y : ℂ) := by
      simpa using (((hasDerivAt_id (y : ℂ)).mul_const I).const_add (x : ℂ)).sub_const p
    have h2 : ((x : ℂ) + (y : ℂ) * I - p) ∈ Complex.slitPlane := by
      rw [Complex.mem_slitPlane_iff]
      left
      rw [hre y]
      linarith
    have h3 := (h1.clog h2).comp_ofReal (z := y)
    simpa [div_eq_mul_inv] using h3
  have hcont : Continuous fun y : ℝ => I * ((x : ℂ) + y * I - p)⁻¹ := by
    apply continuous_const.mul
    apply Continuous.inv₀
    · exact (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).sub
        continuous_const
    · exact hne
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)
lemma integral_vert_inv_left {p : ℂ} {x : ℝ} (hx : x < p.re) (t₁ t₂ : ℝ) :
    (∫ y : ℝ in t₁..t₂, I * ((x : ℂ) + y * I - p)⁻¹) =
      Complex.log (p - ((x : ℂ) + t₂ * I)) - Complex.log (p - ((x : ℂ) + t₁ * I)) := by
  have hre : ∀ y : ℝ, (p - ((x : ℂ) + y * I)).re = p.re - x := by
    intro y
    rw [Complex.sub_re, re_coord]
  have hne : ∀ y : ℝ, (p - ((x : ℂ) + y * I)) ≠ 0 := by
    intro y h
    have := hre y
    rw [h] at this
    simp at this
    linarith
  have hint : ∀ y : ℝ, I * ((x : ℂ) + y * I - p)⁻¹ = -I / (p - ((x : ℂ) + y * I)) := by
    intro y
    have h1 : ((x : ℂ) + y * I - p) = -(p - ((x : ℂ) + y * I)) := by ring
    rw [h1, inv_neg, div_eq_mul_inv]
    ring
  have hderiv : ∀ y ∈ [[t₁, t₂]],
      HasDerivAt (fun y : ℝ => Complex.log (p - ((x : ℂ) + y * I)))
        (-I / (p - ((x : ℂ) + y * I))) y := by
    intro y _
    have h1 : HasDerivAt (fun s : ℂ => p - ((x : ℂ) + s * I)) (-I) (y : ℂ) := by
      simpa using (((hasDerivAt_id (y : ℂ)).mul_const I).const_add (x : ℂ)).const_sub p
    have h2 : (p - ((x : ℂ) + (y : ℂ) * I)) ∈ Complex.slitPlane := by
      rw [Complex.mem_slitPlane_iff]
      left
      rw [hre y]
      linarith
    exact (h1.clog h2).comp_ofReal (z := y)
  have hcont : Continuous fun y : ℝ => -I / (p - ((x : ℂ) + y * I)) := by
    apply continuous_const.div
    · exact continuous_const.sub
        (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))
    · exact hne
  rw [intervalIntegral.integral_congr (g := fun y : ℝ => -I / (p - ((x : ℂ) + y * I)))
    (fun y _ => hint y)]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)
theorem rectInt_inv_sub_pole {z w p : ℂ} (h1 : z.re < p.re) (h2 : p.re < w.re)
    (h3 : z.im < p.im) (h4 : p.im < w.im) :
    rectInt (fun s => (s - p)⁻¹) z w = 2 * π * I := by
  unfold rectInt
  rw [show (∫ x : ℝ in z.re..w.re, ((x : ℂ) + z.im * I - p)⁻¹) =
      Complex.log ((w.re : ℂ) + z.im * I - p) - Complex.log ((z.re : ℂ) + z.im * I - p) from
    integral_horiz_inv h3.ne z.re w.re,
    show (∫ x : ℝ in z.re..w.re, ((x : ℂ) + w.im * I - p)⁻¹) =
      Complex.log ((w.re : ℂ) + w.im * I - p) - Complex.log ((z.re : ℂ) + w.im * I - p) from
    integral_horiz_inv h4.ne' z.re w.re]
  rw [smul_eq_mul, smul_eq_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul,
    integral_vert_inv_right h2 z.im w.im, integral_vert_inv_left h1 z.im w.im]
  have e₂ : p - ((z.re : ℂ) + w.im * I) = -((z.re : ℂ) + w.im * I - p) := by ring
  have e₁ : p - ((z.re : ℂ) + z.im * I) = -((z.re : ℂ) + z.im * I - p) := by ring
  rw [e₁, e₂]
  have hA : Complex.log ((z.re : ℂ) + w.im * I - p) -
      Complex.log (-((z.re : ℂ) + w.im * I - p)) = π * I := by
    apply log_sub_log_neg_of_im_pos
    rw [Complex.sub_im, im_coord]
    linarith
  have hB : Complex.log (-((z.re : ℂ) + z.im * I - p)) -
      Complex.log ((z.re : ℂ) + z.im * I - p) = π * I := by
    apply log_neg_sub_log_of_im_neg
    rw [Complex.sub_im, im_coord]
    linarith
  linear_combination hA + hB
end Winding
section CauchyFormula
lemma notMem_rectFrame {z w p : ℂ} (h1 : z.re < p.re) (h2 : p.re < w.re)
    (h3 : z.im < p.im) (h4 : p.im < w.im) : p ∉ rectFrame z w := by
  rintro (⟨-, h | h⟩ | ⟨-, h | h⟩)
  · exact absurd h h3.ne'
  · exact absurd h h4.ne
  · exact absurd h h1.ne'
  · exact absurd h h2.ne
end CauchyFormula
section PerronKernel
noncomputable def perronIntegrand (u c t : ℝ) : ℂ :=
  (u : ℂ) ^ ((c : ℂ) + t * I) / ((c : ℂ) + t * I)
noncomputable def perronKernel (u c T : ℝ) : ℂ :=
  (1 / (2 * π) : ℝ) • ∫ t : ℝ in (-T)..T, perronIntegrand u c t
end PerronKernel
end Carmichael
end
section
namespace Carmichael
open Complex Finset Filter Set
open scoped Real Topology
section EulerFactors
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
lemma norm_prod_euler_factors_le {N : ℕ} {s : ℂ} (hσ : 0 ≤ s.re) (c : ℕ → ℂ)
    (hc : ∀ p ∈ N.primeFactors, ‖c p‖ ≤ 1) :
    ‖∏ p ∈ N.primeFactors, (1 - c p * (p : ℂ) ^ (-s))‖ ≤ 2 ^ N.primeFactors.card := by
  rw [norm_prod]
  have hterm : ∀ p ∈ N.primeFactors, ‖1 - c p * (p : ℂ) ^ (-s)‖ ≤ 2 := by
    intro p hp
    have hp2 : 2 ≤ p := (Nat.prime_of_mem_primeFactors hp).two_le
    have hp0 : 0 < p := by omega
    have hcpow : ‖(p : ℂ) ^ (-s)‖ = (p : ℝ) ^ (-s.re) := by
      rw [Complex.norm_natCast_cpow_of_pos hp0, Complex.neg_re]
    have hple : (p : ℝ) ^ (-s.re) ≤ 1 := by
      apply Real.rpow_le_one_of_one_le_of_nonpos
      · exact_mod_cast Nat.one_le_of_lt hp2
      · linarith
    calc ‖1 - c p * (p : ℂ) ^ (-s)‖ ≤ ‖(1 : ℂ)‖ + ‖c p * (p : ℂ) ^ (-s)‖ :=
          norm_sub_le _ _
      _ = 1 + ‖c p‖ * ‖(p : ℂ) ^ (-s)‖ := by rw [norm_one, norm_mul]
      _ ≤ 1 + 1 * 1 := by
          have h1 := hc p hp
          have h2 : ‖c p‖ * ‖(p : ℂ) ^ (-s)‖ ≤ 1 * 1 := by
            apply mul_le_mul h1 _ (norm_nonneg _) zero_le_one
            rw [hcpow]
            exact hple
          linarith
      _ = 2 := by norm_num
  calc ∏ p ∈ N.primeFactors, ‖1 - c p * (p : ℂ) ^ (-s)‖
      ≤ ∏ _p ∈ N.primeFactors, (2 : ℝ) :=
        Finset.prod_le_prod (fun p _ => norm_nonneg _) hterm
    _ = 2 ^ N.primeFactors.card := Finset.prod_const 2
end EulerFactors
section DivisorBound
end DivisorBound
section Imprimitive
variable {N : ℕ} [NeZero N]
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
lemma LFunction_eq_primitive_mul_prod {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1) (s : ℂ) :
    have : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
    DirichletCharacter.LFunction χ s
      = DirichletCharacter.LFunction χ.primitiveCharacter s *
          ∏ p ∈ N.primeFactors, (1 - χ.primitiveCharacter p * (p : ℂ) ^ (-s)) := by
  have : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have hχ' : χ.primitiveCharacter ≠ 1 := by
    intro h
    apply hχ
    rw [← χ.changeLevel_primitiveCharacter, h, DirichletCharacter.changeLevel_one]
  have h := DirichletCharacter.LFunction_changeLevel χ.conductor_dvd_level
    χ.primitiveCharacter (Or.inl hχ') (s := s)
  rwa [χ.changeLevel_primitiveCharacter] at h
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
theorem norm_LFunction_le_convexity_nonprincipal {χ : DirichletCharacter ℂ N}
    (hχ : χ ≠ 1) {s : ℂ} (hσ1 : 1/200 ≤ s.re) (hσ2 : s.re ≤ 2) :
    ‖DirichletCharacter.LFunction χ s‖
      ≤ 100000 * 2 ^ N.primeFactors.card
          * ((N:ℝ) * (|s.im| + 2)) ^ (max ((1 - s.re)/2) 0)
          * Real.log ((N:ℝ) * (|s.im| + 3)) := by
  have : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have hχ' : χ.primitiveCharacter ≠ 1 := by
    intro h
    apply hχ
    rw [← χ.changeLevel_primitiveCharacter, h, DirichletCharacter.changeLevel_one]
  have hNpos : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hN1 : (1:ℝ) ≤ (N:ℝ) := by exact_mod_cast hNpos
  have habs : (0:ℝ) ≤ |s.im| := abs_nonneg _
  have hdN : (χ.conductor : ℝ) ≤ (N:ℝ) := by
    exact_mod_cast Nat.le_of_dvd hNpos χ.conductor_dvd_level
  have hd1 : (1:ℝ) ≤ (χ.conductor : ℝ) := by
    have := Nat.pos_of_ne_zero χ.conductor_ne_zero
    exact_mod_cast this
  have hprim := norm_LFunction_le_convexity' χ.primitiveCharacter_isPrimitive hχ' hσ1 hσ2
  have hmax0 : (0:ℝ) ≤ max ((1 - s.re)/2) 0 := le_max_right _ _
  have hbase2 : (0:ℝ) < (χ.conductor : ℝ) * (|s.im| + 2) := by positivity
  have hbase2' : (χ.conductor : ℝ) * (|s.im| + 2) ≤ (N:ℝ) * (|s.im| + 2) := by
    apply mul_le_mul_of_nonneg_right hdN (by linarith)
  have hDpow : ((χ.conductor : ℝ) * (|s.im| + 2)) ^ (max ((1 - s.re)/2) 0)
      ≤ ((N:ℝ) * (|s.im| + 2)) ^ (max ((1 - s.re)/2) 0) :=
    Real.rpow_le_rpow hbase2.le hbase2' hmax0
  have hlog : Real.log ((χ.conductor : ℝ) * (|s.im| + 3))
      ≤ Real.log ((N:ℝ) * (|s.im| + 3)) := by
    apply Real.log_le_log (by positivity)
    apply mul_le_mul_of_nonneg_right hdN (by linarith)
  have hlog0 : (0:ℝ) ≤ Real.log ((χ.conductor : ℝ) * (|s.im| + 3)) := by
    apply Real.log_nonneg
    nlinarith
  have hDpow0 : (0:ℝ) ≤ ((χ.conductor : ℝ) * (|s.im| + 2)) ^ (max ((1 - s.re)/2) 0) :=
    Real.rpow_nonneg hbase2.le _
  have hDpowN0 : (0:ℝ) ≤ ((N:ℝ) * (|s.im| + 2)) ^ (max ((1 - s.re)/2) 0) :=
    Real.rpow_nonneg (by positivity) _
  have hlogN0 : (0:ℝ) ≤ Real.log ((N:ℝ) * (|s.im| + 3)) := hlog0.trans hlog
  have hprimN : ‖DirichletCharacter.LFunction χ.primitiveCharacter s‖
      ≤ 100000 * ((N:ℝ) * (|s.im| + 2)) ^ (max ((1 - s.re)/2) 0)
          * Real.log ((N:ℝ) * (|s.im| + 3)) := by
    calc ‖DirichletCharacter.LFunction χ.primitiveCharacter s‖
        ≤ 100000 * ((χ.conductor : ℝ) * (|s.im| + 2)) ^ (max ((1 - s.re)/2) 0)
            * Real.log ((χ.conductor : ℝ) * (|s.im| + 3)) := hprim
      _ ≤ 100000 * ((N:ℝ) * (|s.im| + 2)) ^ (max ((1 - s.re)/2) 0)
            * Real.log ((N:ℝ) * (|s.im| + 3)) := by
          apply mul_le_mul
          · exact mul_le_mul_of_nonneg_left hDpow (by norm_num)
          · exact hlog
          · exact hlog0
          · positivity
  have hprod : ‖∏ p ∈ N.primeFactors, (1 - χ.primitiveCharacter p * (p : ℂ) ^ (-s))‖
      ≤ 2 ^ N.primeFactors.card := by
    apply norm_prod_euler_factors_le (by linarith : (0:ℝ) ≤ s.re)
    intro p _
    exact χ.primitiveCharacter.norm_le_one _
  rw [LFunction_eq_primitive_mul_prod hχ s, norm_mul]
  calc ‖DirichletCharacter.LFunction χ.primitiveCharacter s‖ *
      ‖∏ p ∈ N.primeFactors, (1 - χ.primitiveCharacter p * (p : ℂ) ^ (-s))‖
      ≤ (100000 * ((N:ℝ) * (|s.im| + 2)) ^ (max ((1 - s.re)/2) 0)
          * Real.log ((N:ℝ) * (|s.im| + 3))) * 2 ^ N.primeFactors.card := by
        apply mul_le_mul hprimN hprod (norm_nonneg _) (by positivity)
    _ = 100000 * 2 ^ N.primeFactors.card
          * ((N:ℝ) * (|s.im| + 2)) ^ (max ((1 - s.re)/2) 0)
          * Real.log ((N:ℝ) * (|s.im| + 3)) := by ring
end Imprimitive
section ZetaRep
open MeasureTheory intervalIntegral
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private noncomputable def saw (t : ℝ) : ℝ := Int.fract t - 1/2
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private noncomputable def qpoly (y : ℝ) : ℝ := (y^2 - y)/2
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private noncomputable def sawInt (t : ℝ) : ℝ := qpoly (Int.fract t)
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private lemma abs_saw_le (t : ℝ) : |saw t| ≤ 1/2 := by
  have h1 := Int.fract_nonneg t
  have h2 := Int.fract_lt_one t
  rw [saw, abs_le]
  constructor <;> nlinarith
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private lemma abs_sawInt_le (t : ℝ) : |sawInt t| ≤ 1/8 := by
  have h1 := Int.fract_nonneg t
  have h2 := Int.fract_lt_one t
  rw [sawInt, qpoly, abs_le]
  constructor <;> nlinarith [sq_nonneg (Int.fract t - 1/2)]
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private lemma sawInt_intCast (n : ℤ) : sawInt (n : ℝ) = 0 := by
  rw [sawInt, Int.fract_intCast, qpoly]
  norm_num
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private lemma continuous_qpoly : Continuous qpoly := by
  unfold qpoly
  fun_prop
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private lemma continuous_sawInt : Continuous sawInt := by
  rw [continuous_iff_continuousAt]
  intro x
  rcases eq_or_ne ((⌊x⌋ : ℤ) : ℝ) x with hx | hx
  ·
    set n : ℤ := ⌊x⌋ with hn
    have hleft : Tendsto sawInt (𝓝[<] ((n : ℤ) : ℝ)) (𝓝 0) := by
      have h1 : Tendsto Int.fract (𝓝[<] ((n : ℤ) : ℝ)) (𝓝 1) := tendsto_fract_left' n
      have h2 := (continuous_qpoly.tendsto 1).comp h1
      have h3 : qpoly 1 = 0 := by rw [qpoly]; norm_num
      rw [h3] at h2
      exact h2.congr (fun y => rfl)
    have hright : Tendsto sawInt (𝓝[≥] ((n : ℤ) : ℝ)) (𝓝 0) := by
      have h1 : Tendsto Int.fract (𝓝[≥] ((n : ℤ) : ℝ)) (𝓝 0) := tendsto_fract_right' n
      have h2 := (continuous_qpoly.tendsto 0).comp h1
      have h3 : qpoly 0 = 0 := by rw [qpoly]; norm_num
      rw [h3] at h2
      exact h2.congr (fun y => rfl)
    have hcomb : Tendsto sawInt (𝓝 ((n : ℤ) : ℝ)) (𝓝 0) := by
      rw [← nhdsLT_sup_nhdsGE ((n : ℤ) : ℝ)]
      exact hleft.sup hright
    rw [← hx]
    show Tendsto sawInt (𝓝 ((n : ℤ) : ℝ)) (𝓝 (sawInt ((n : ℤ) : ℝ)))
    rw [sawInt_intCast n]
    exact hcomb
  ·
    have h1 : ContinuousAt Int.fract x := continuousAt_fract (Ne.symm hx)
    exact continuous_qpoly.continuousAt.comp h1
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private lemma hasDerivWithinAt_sawInt (x : ℝ) :
    HasDerivWithinAt sawInt (saw x) (Ioi x) x := by
  set n : ℤ := ⌊x⌋ with hn
  set q : ℝ → ℝ := fun t => ((t - (n : ℝ))^2 - (t - (n : ℝ)))/2 with hq
  have hqd : HasDerivAt q (x - (n : ℝ) - 1/2) x := by
    rw [hq]
    have h1 : HasDerivAt (fun t : ℝ => t - (n : ℝ)) 1 x := (hasDerivAt_id x).sub_const _
    have h3 := ((h1.pow 2).sub h1).div_const 2
    have hv : ((2:ℕ) * (x - (n : ℝ)) ^ 1 * 1 - 1) / 2 = x - (n : ℝ) - 1/2 := by
      push_cast
      ring
    rw [← hv]
    exact h3
  have hev : sawInt =ᶠ[𝓝[>] x] q := by
    have hmem : Iio ((n : ℝ) + 1) ∈ 𝓝[>] x :=
      nhdsWithin_le_nhds (Iio_mem_nhds (Int.lt_floor_add_one x))
    filter_upwards [hmem, self_mem_nhdsWithin] with t ht1 ht2
    have hfloor : ⌊t⌋ = n := by
      rw [Int.floor_eq_iff]
      exact ⟨le_trans (Int.floor_le x) (le_of_lt ht2), by exact_mod_cast ht1⟩
    rw [sawInt, qpoly, ← Int.self_sub_floor, hfloor, hq]
  have hx0 : sawInt x = q x := by
    rw [sawInt, qpoly, ← Int.self_sub_floor, ← hn, hq]
  have hval : saw x = x - (n : ℝ) - 1/2 := by
    rw [saw, ← Int.self_sub_floor, ← hn]
  rw [hval]
  exact (hqd.hasDerivWithinAt).congr_of_eventuallyEq hev hx0
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private lemma aestronglyMeasurable_cpow_Ioi (c : ℂ) :
    AEStronglyMeasurable (fun t : ℝ => (t : ℂ) ^ c)
      (volume.restrict (Ioi (1:ℝ))) := by
  apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioi
  intro t ht
  have ht0 : (0:ℝ) < t := lt_trans zero_lt_one ht
  rcases eq_or_ne c 0 with rfl | hc
  · simp only [Complex.cpow_zero]
    exact continuousWithinAt_const
  · exact ((hasDerivAt_ofReal_cpow_const ht0.ne' hc).differentiableAt.continuousAt).continuousWithinAt
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private lemma norm_ofReal_mul_cpow {f : ℝ → ℝ} {t : ℝ} (ht : 0 < t) (c : ℂ) :
    ‖((f t : ℝ) : ℂ) * (t : ℂ) ^ c‖ = |f t| * t ^ c.re := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
    Complex.norm_cpow_eq_rpow_re_of_pos ht]
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private lemma aestronglyMeasurable_saw_mul (c : ℂ) :
    AEStronglyMeasurable (fun t : ℝ => ((saw t : ℝ) : ℂ) * (t : ℂ) ^ c)
      (volume.restrict (Ioi (1:ℝ))) := by
  apply AEStronglyMeasurable.mul _ (aestronglyMeasurable_cpow_Ioi c)
  apply Measurable.aestronglyMeasurable
  apply Complex.measurable_ofReal.comp
  exact (measurable_fract.sub measurable_const)
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private lemma aestronglyMeasurable_sawInt_mul (c : ℂ) :
    AEStronglyMeasurable (fun t : ℝ => ((sawInt t : ℝ) : ℂ) * (t : ℂ) ^ c)
      (volume.restrict (Ioi (1:ℝ))) := by
  apply AEStronglyMeasurable.mul _ (aestronglyMeasurable_cpow_Ioi c)
  exact (Complex.continuous_ofReal.comp continuous_sawInt).aestronglyMeasurable
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private lemma integrableOn_saw_mul {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (fun t : ℝ => ((saw t : ℝ) : ℂ) * (t : ℂ) ^ (-s-1)) (Ioi 1) := by
  apply Integrable.mono' ((integrableOn_Ioi_rpow_of_lt
    (by linarith : -s.re - 1 < -1) zero_lt_one).const_mul (1/2 : ℝ))
    (aestronglyMeasurable_saw_mul _)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht0 : (0:ℝ) < t := lt_trans zero_lt_one ht
  rw [norm_ofReal_mul_cpow ht0]
  have hre : (-s-1).re = -s.re - 1 := by
    simp [Complex.sub_re, Complex.neg_re]
  rw [hre]
  apply mul_le_mul_of_nonneg_right (abs_saw_le t) (Real.rpow_nonneg ht0.le _)
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private lemma integrableOn_sawInt_mul {s : ℂ} (hs : -1 < s.re) :
    IntegrableOn (fun t : ℝ => ((sawInt t : ℝ) : ℂ) * (t : ℂ) ^ (-s-2)) (Ioi 1) := by
  apply Integrable.mono' ((integrableOn_Ioi_rpow_of_lt
    (by linarith : -s.re - 2 < -1) zero_lt_one).const_mul (1/8 : ℝ))
    (aestronglyMeasurable_sawInt_mul _)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht0 : (0:ℝ) < t := lt_trans zero_lt_one ht
  rw [norm_ofReal_mul_cpow ht0]
  have hre : (-s-2).re = -s.re - 2 := by
    simp [Complex.sub_re, Complex.neg_re]
  rw [hre]
  apply mul_le_mul_of_nonneg_right (abs_sawInt_le t) (Real.rpow_nonneg ht0.le _)
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private lemma zeta_eq_sub_saw_integral {s : ℂ} (hs : 1 < s.re) :
    riemannZeta s = s/(s-1) - 1/2
      - s * ∫ t in Ioi (1:ℝ), ((saw t : ℝ) : ℂ) * (t : ℂ) ^ (-s-1) := by
  have hs0 : s ≠ 0 := by
    intro h
    rw [h] at hs
    simp at hs
    linarith
  have hs1 : s - 1 ≠ 0 := by
    intro h
    have : s = 1 := by linear_combination h
    rw [this] at hs
    simp at hs
  have hO : (fun n : ℕ => ∑ k ∈ Icc 1 n, ‖(1 : ℕ → ℂ) k‖) =O[atTop]
      (fun n : ℕ => (n : ℝ) ^ (1 : ℝ)) := by
    apply Asymptotics.isBigO_of_le atTop
    intro n
    have h1 : ∑ k ∈ Icc 1 n, ‖(1 : ℕ → ℂ) k‖ = (n : ℝ) := by
      simp [Nat.card_Icc]
    rw [h1, Real.rpow_one]
  have base := LSeries_eq_mul_integral' (1 : ℕ → ℂ) (by norm_num : (0:ℝ) ≤ 1) hs hO
  rw [← LSeries_one_eq_riemannZeta hs, base]
  have hptwise : ∀ t ∈ Ioi (1:ℝ),
      (∑ k ∈ Icc 1 ⌊t⌋₊, (1 : ℕ → ℂ) k) * (t : ℂ) ^ (-(s+1))
        = (t : ℂ) ^ (-s) - (1/2 : ℂ) * (t : ℂ) ^ (-s-1)
            - ((saw t : ℝ) : ℂ) * (t : ℂ) ^ (-s-1) := by
    intro t ht
    have ht1 : (1:ℝ) < t := ht
    have ht0 : (0:ℝ) < t := lt_trans zero_lt_one ht1
    have htC : (t : ℂ) ≠ 0 := by
      exact_mod_cast ne_of_gt ht0
    have hsum2 : (∑ k ∈ Icc 1 ⌊t⌋₊, (1 : ℕ → ℂ) k) = ((⌊t⌋₊ : ℕ) : ℂ) := by
      simp [Nat.card_Icc]
    have hfl : ((⌊t⌋₊ : ℕ) : ℝ) = t - Int.fract t := by
      have h1 : ((⌊t⌋₊ : ℕ) : ℤ) = ⌊t⌋ := Int.natCast_floor_eq_floor (le_of_lt ht0)
      have h2 : ((⌊t⌋₊ : ℕ) : ℝ) = ((⌊t⌋ : ℤ) : ℝ) := by
        exact_mod_cast congrArg (fun z : ℤ => (z : ℝ)) h1
      rw [h2, ← Int.self_sub_fract]
    have hflC : ((⌊t⌋₊ : ℕ) : ℂ) = (t : ℂ) - (1/2 : ℂ) - ((saw t : ℝ) : ℂ) := by
      have h3 : ((⌊t⌋₊ : ℕ) : ℂ) = (((⌊t⌋₊ : ℕ) : ℝ) : ℂ) := by push_cast; ring
      rw [h3, hfl, saw]
      push_cast
      ring
    have hexp : -(s+1) = -s-1 := by ring
    have hcpow : (t : ℂ) * (t : ℂ) ^ (-s-1) = (t : ℂ) ^ (-s) := by
      have h4 : (t : ℂ) ^ (-s) = (t : ℂ) ^ (-s-1) * (t : ℂ) ^ (1:ℂ) := by
        rw [← Complex.cpow_add _ _ htC]
        congr 1
        ring
      rw [h4, Complex.cpow_one]
      exact mul_comm ((t : ℂ)) ((t : ℂ) ^ (-s-1))
    rw [hsum2, hexp, hflC]
    calc ((t : ℂ) - 1/2 - ((saw t : ℝ) : ℂ)) * (t : ℂ) ^ (-s-1)
        = (t : ℂ) * (t : ℂ) ^ (-s-1) - (1/2 : ℂ) * (t : ℂ) ^ (-s-1)
            - ((saw t : ℝ) : ℂ) * (t : ℂ) ^ (-s-1) := by ring
      _ = (t : ℂ) ^ (-s) - (1/2 : ℂ) * (t : ℂ) ^ (-s-1)
            - ((saw t : ℝ) : ℂ) * (t : ℂ) ^ (-s-1) := by rw [hcpow]
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hptwise]
  have hI1 : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (-s)) (Ioi 1) :=
    integrableOn_Ioi_cpow_of_lt (by simp only [Complex.neg_re]; linarith) zero_lt_one
  have hI2 : IntegrableOn (fun t : ℝ => (1/2 : ℂ) * (t : ℂ) ^ (-s-1)) (Ioi 1) := by
    apply Integrable.const_mul
    exact integrableOn_Ioi_cpow_of_lt
      (by simp only [Complex.sub_re, Complex.neg_re, Complex.one_re]; linarith) zero_lt_one
  have hI3 : IntegrableOn (fun t : ℝ => ((saw t : ℝ) : ℂ) * (t : ℂ) ^ (-s-1)) (Ioi 1) :=
    integrableOn_saw_mul (by linarith)
  have hsubint : IntegrableOn
      (fun x : ℝ => (x : ℂ) ^ (-s) - (1/2 : ℂ) * (x : ℂ) ^ (-s-1)) (Ioi 1) := hI1.sub hI2
  have hsplit1 : (∫ x in Ioi (1:ℝ),
        ((x : ℂ) ^ (-s) - (1/2 : ℂ) * (x : ℂ) ^ (-s-1) - ((saw x : ℝ) : ℂ) * (x : ℂ) ^ (-s-1)))
      = (∫ x in Ioi (1:ℝ), ((x : ℂ) ^ (-s) - (1/2 : ℂ) * (x : ℂ) ^ (-s-1)))
        - ∫ x in Ioi (1:ℝ), ((saw x : ℝ) : ℂ) * (x : ℂ) ^ (-s-1) :=
    MeasureTheory.integral_sub hsubint hI3
  have hsplit2 : (∫ x in Ioi (1:ℝ), ((x : ℂ) ^ (-s) - (1/2 : ℂ) * (x : ℂ) ^ (-s-1)))
      = (∫ x in Ioi (1:ℝ), (x : ℂ) ^ (-s))
        - ∫ x in Ioi (1:ℝ), (1/2 : ℂ) * (x : ℂ) ^ (-s-1) :=
    MeasureTheory.integral_sub hI1 hI2
  rw [hsplit1, hsplit2, MeasureTheory.integral_const_mul]
  have hval1 : (∫ t in Ioi (1:ℝ), (t : ℂ) ^ (-s)) = 1/(s-1) := by
    rw [integral_Ioi_cpow_of_lt (by simp only [Complex.neg_re]; linarith) zero_lt_one]
    rw [Complex.ofReal_one, Complex.one_cpow]
    have h5 : -s + 1 ≠ 0 := by
      intro h
      apply hs1
      linear_combination -h
    field_simp
    ring
  have hval2 : (∫ t in Ioi (1:ℝ), (t : ℂ) ^ (-s-1)) = 1/s := by
    rw [integral_Ioi_cpow_of_lt
      (by simp only [Complex.sub_re, Complex.neg_re, Complex.one_re]; linarith) zero_lt_one]
    rw [Complex.ofReal_one, Complex.one_cpow]
    have h6 : -s - 1 + 1 = -s := by ring
    rw [h6]
    field_simp
  rw [hval1, hval2]
  field_simp
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private lemma saw_integral_eq_sawInt {s : ℂ} (hs : 1 < s.re) :
    (∫ t in Ioi (1:ℝ), ((saw t : ℝ) : ℂ) * (t : ℂ) ^ (-s-1))
      = (s+1) * ∫ t in Ioi (1:ℝ), ((sawInt t : ℝ) : ℂ) * (t : ℂ) ^ (-s-2) := by
  set g : ℝ → ℂ := fun t => ((sawInt t : ℝ) : ℂ) * (t : ℂ) ^ (-s-1) with hg
  set g' : ℝ → ℂ := fun t => ((saw t : ℝ) : ℂ) * (t : ℂ) ^ (-s-1)
    + ((sawInt t : ℝ) : ℂ) * ((-s-1) * (t : ℂ) ^ (-s-2)) with hg'
  have hr0 : (-s-1 : ℂ) ≠ 0 := by
    intro h
    have : (-s-1 : ℂ).re = 0 := by rw [h]; simp
    simp only [Complex.sub_re, Complex.neg_re, Complex.one_re] at this
    linarith
  have hIoi : IntegrableOn g' (Ioi (1:ℝ)) := by
    apply MeasureTheory.Integrable.add
    · exact integrableOn_saw_mul (by linarith)
    · have h7 : IntegrableOn
          (fun t : ℝ => (-s-1) * (((sawInt t : ℝ) : ℂ) * (t : ℂ) ^ (-s-2)))
          (Ioi (1:ℝ)) := (integrableOn_sawInt_mul (by linarith)).const_mul _
      apply h7.congr_fun _ measurableSet_Ioi
      intro t _
      ring
  have hFTC : ∀ T : ℝ, 1 ≤ T → (∫ t in (1:ℝ)..T, g' t) = g T := by
    intro T hT
    have hcont : ContinuousOn g (Icc 1 T) := by
      apply ContinuousOn.mul
      · exact (Complex.continuous_ofReal.comp continuous_sawInt).continuousOn
      · intro t ht
        have ht0 : (0:ℝ) < t := lt_of_lt_of_le zero_lt_one ht.1
        exact ((hasDerivAt_ofReal_cpow_const ht0.ne' hr0).differentiableAt.continuousAt).continuousWithinAt
    have hderiv : ∀ t ∈ Ioo (1:ℝ) T, HasDerivWithinAt g (g' t) (Ioi t) t := by
      intro t ht
      have ht0 : (0:ℝ) < t := lt_trans zero_lt_one ht.1
      have h1 : HasDerivWithinAt (fun u : ℝ => ((sawInt u : ℝ) : ℂ)) ((saw t : ℝ) : ℂ)
          (Ioi t) t := (hasDerivWithinAt_sawInt t).ofReal_comp
      have h2 : HasDerivWithinAt (fun u : ℝ => (u : ℂ) ^ (-s-1))
          ((-s-1) * (t : ℂ) ^ (-s-2)) (Ioi t) t := by
        have h3 := (hasDerivAt_ofReal_cpow_const ht0.ne' hr0).hasDerivWithinAt
          (s := Ioi t)
        have h4 : (-s-1-1 : ℂ) = -s-2 := by ring
        rwa [h4] at h3
      exact h1.mul h2
    have hint : IntervalIntegrable g' MeasureTheory.volume 1 T := by
      apply MeasureTheory.IntegrableOn.intervalIntegrable
      rw [uIcc_of_le hT]
      apply hIoi.mono_set_ae
      rw [MeasureTheory.ae_le_set]
      have h8 : Icc (1:ℝ) T \ Ioi 1 ⊆ {1} := by
        intro x hx
        have h8a : (1:ℝ) ≤ x := hx.1.1
        have h8b : ¬ (1:ℝ) < x := hx.2
        have h8c : x = 1 := le_antisymm (not_lt.mp h8b) h8a
        simp [h8c]
      exact MeasureTheory.measure_mono_null h8 (MeasureTheory.measure_singleton 1)
    have h9 := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hT hcont hderiv hint
    rw [h9]
    have h10 : g 1 = 0 := by
      rw [hg]
      have h11 : sawInt (1:ℝ) = 0 := by
        have := sawInt_intCast 1
        simpa using this
      simp [h11]
    rw [h10, sub_zero]
  have hglim : Tendsto (fun T : ℝ => g T) atTop (𝓝 0) := by
    apply squeeze_zero_norm' (a := fun T => (1/8 : ℝ) * T ^ (-s.re - 1))
    · filter_upwards [eventually_ge_atTop (1:ℝ)] with T hT
      have hT0 : (0:ℝ) < T := lt_of_lt_of_le zero_lt_one hT
      rw [hg]
      have h12 := norm_ofReal_mul_cpow (f := sawInt) hT0 (-s-1)
      simp only [] at h12 ⊢
      rw [h12]
      have hre : (-s-1 : ℂ).re = -s.re - 1 := by
        simp [Complex.sub_re, Complex.neg_re]
      rw [hre]
      exact mul_le_mul_of_nonneg_right (abs_sawInt_le T) (Real.rpow_nonneg hT0.le _)
    · have h13 : Tendsto (fun T : ℝ => T ^ (-(s.re + 1))) atTop (𝓝 0) :=
        tendsto_rpow_neg_atTop (by linarith)
      have h14 := h13.const_mul (1/8 : ℝ)
      rw [mul_zero] at h14
      apply h14.congr
      intro T
      congr 1
      ring_nf
  have hlim1 : Tendsto (fun T : ℝ => ∫ t in (1:ℝ)..T, g' t) atTop
      (𝓝 (∫ t in Ioi (1:ℝ), g' t)) :=
    MeasureTheory.intervalIntegral_tendsto_integral_Ioi 1 hIoi tendsto_id
  have hlim2 : Tendsto (fun T : ℝ => ∫ t in (1:ℝ)..T, g' t) atTop (𝓝 0) := by
    apply hglim.congr'
    filter_upwards [eventually_ge_atTop (1:ℝ)] with T hT
    exact (hFTC T hT).symm
  have hzero : (∫ t in Ioi (1:ℝ), g' t) = 0 := tendsto_nhds_unique hlim1 hlim2
  have hsplit : (∫ t in Ioi (1:ℝ), g' t)
      = (∫ t in Ioi (1:ℝ), ((saw t : ℝ) : ℂ) * (t : ℂ) ^ (-s-1))
        + (-s-1) * ∫ t in Ioi (1:ℝ), ((sawInt t : ℝ) : ℂ) * (t : ℂ) ^ (-s-2) := by
    rw [hg']
    rw [MeasureTheory.integral_add (integrableOn_saw_mul (by linarith)) _]
    · congr 1
      have h15 : (fun t : ℝ => ((sawInt t : ℝ) : ℂ) * ((-s-1) * (t : ℂ) ^ (-s-2)))
          = fun t : ℝ => (-s-1) * (((sawInt t : ℝ) : ℂ) * (t : ℂ) ^ (-s-2)) := by
        funext t
        ring
      rw [h15, MeasureTheory.integral_const_mul]
    · have h7 : IntegrableOn
          (fun t : ℝ => (-s-1) * (((sawInt t : ℝ) : ℂ) * (t : ℂ) ^ (-s-2)))
          (Ioi (1:ℝ)) := (integrableOn_sawInt_mul (by linarith)).const_mul _
      apply h7.congr_fun _ measurableSet_Ioi
      intro t _
      ring
  rw [hsplit] at hzero
  linear_combination hzero
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private noncomputable def Kint (s : ℂ) : ℂ :=
  ∫ t in Ioi (1:ℝ), ((sawInt t : ℝ) : ℂ) * (t : ℂ) ^ (-s-2)
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private lemma differentiableAt_Kint {s₀ : ℂ} (hs₀ : -1 < s₀.re) :
    DifferentiableAt ℂ Kint s₀ := by
  set r : ℝ := (s₀.re + 1)/2 with hr
  have hr0 : 0 < r := by rw [hr]; linarith
  set ρ : ℝ := s₀.re - r with hρ
  have hρ1 : -1 < ρ := by rw [hρ, hr]; linarith
  set δ : ℝ := (ρ + 1)/2 with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  have hexp : δ - ρ - 2 < -1 := by rw [hδ]; linarith
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun (z : ℂ) (t : ℝ) => ((sawInt t : ℝ) : ℂ) * (t : ℂ) ^ (-z-2))
    (F' := fun (z : ℂ) (t : ℝ) =>
      ((sawInt t : ℝ) : ℂ) * (-((Real.log t : ℝ) : ℂ) * (t : ℂ) ^ (-z-2)))
    (μ := MeasureTheory.volume.restrict (Ioi (1:ℝ)))
    (x₀ := s₀)
    (bound := fun t => (1/(8*δ)) * t ^ (δ - ρ - 2))
    (s := Metric.ball s₀ r)
    (Metric.ball_mem_nhds s₀ hr0)
    (Eventually.of_forall (fun z => aestronglyMeasurable_sawInt_mul _))
    (integrableOn_sawInt_mul hs₀)
    ?_ ?_ ?_ ?_
  · exact key.2.differentiableAt
  ·
    apply AEStronglyMeasurable.mul
      ((Complex.continuous_ofReal.comp continuous_sawInt).aestronglyMeasurable)
    apply AEStronglyMeasurable.mul
    · exact ((Complex.measurable_ofReal.comp Real.measurable_log).neg).aestronglyMeasurable
    · exact aestronglyMeasurable_cpow_Ioi _
  ·
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t ht
    intro z hz
    have ht1 : (1:ℝ) < t := ht
    have ht0 : (0:ℝ) < t := lt_trans zero_lt_one ht1
    have hzre : ρ ≤ z.re := by
      have h1 : |z.re - s₀.re| ≤ ‖z - s₀‖ := by
        rw [show z.re - s₀.re = (z - s₀).re from by simp [Complex.sub_re]]
        exact Complex.abs_re_le_norm _
      have h2 : ‖z - s₀‖ < r := by
        rw [← dist_eq_norm]
        exact Metric.mem_ball.mp hz
      have h3 := abs_le.mp (le_of_lt (lt_of_le_of_lt h1 h2))
      rw [hρ]
      linarith [h3.1]
    have hlogpos : (0:ℝ) ≤ Real.log t := Real.log_nonneg ht1.le
    have hnorm : ‖((sawInt t : ℝ) : ℂ) * (-((Real.log t : ℝ) : ℂ) * (t : ℂ) ^ (-z-2))‖
        = |sawInt t| * (Real.log t * t ^ ((-z-2).re)) := by
      rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, Complex.norm_cpow_eq_rpow_re_of_pos ht0,
        abs_of_nonneg hlogpos]
    rw [hnorm]
    have hre2 : (-z-2 : ℂ).re = -z.re - 2 := by
      simp [Complex.sub_re, Complex.neg_re]
    rw [hre2]
    have hb1 : t ^ (-z.re - 2) ≤ t ^ (-ρ - 2) :=
      Real.rpow_le_rpow_of_exponent_le ht1.le (by linarith)
    have hb2 : Real.log t ≤ t ^ δ / δ := by
      have h4 : Real.log (t ^ δ) ≤ t ^ δ - 1 :=
        Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos ht0 _)
      rw [Real.log_rpow ht0] at h4
      have h5 : δ * Real.log t ≤ t ^ δ := by linarith
      rw [le_div_iff₀ hδ0, mul_comm]
      exact h5
    calc |sawInt t| * (Real.log t * t ^ (-z.re - 2))
        ≤ (1/8) * (Real.log t * t ^ (-z.re - 2)) := by
          apply mul_le_mul_of_nonneg_right (abs_sawInt_le t)
          exact mul_nonneg hlogpos (Real.rpow_nonneg ht0.le _)
      _ ≤ (1/8) * ((t ^ δ / δ) * t ^ (-ρ - 2)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          apply mul_le_mul hb2 hb1 (Real.rpow_nonneg ht0.le _)
          positivity
      _ = (1/(8*δ)) * t ^ (δ - ρ - 2) := by
          rw [show δ - ρ - 2 = δ + (-ρ - 2) from by ring, Real.rpow_add ht0]
          field_simp
  ·
    exact (integrableOn_Ioi_rpow_of_lt hexp zero_lt_one).const_mul _
  ·
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t ht
    intro z _
    have ht1 : (1:ℝ) < t := ht
    have ht0 : (0:ℝ) < t := lt_trans zero_lt_one ht1
    have htC : (t : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt ht0
    have h1 : HasDerivAt (fun w : ℂ => -w-2) (-1) z := by
      have := ((hasDerivAt_id z).neg).sub_const (2:ℂ)
      simpa using this
    have h2 : HasDerivAt (fun w : ℂ => (t : ℂ) ^ w)
        ((t : ℂ) ^ (-z-2) * Complex.log (t : ℂ) * 1) (-z-2) :=
      (hasDerivAt_id (-z-2)).const_cpow (Or.inl htC)
    have h3 := (h2.comp z h1)
    have h4 := h3.const_mul ((sawInt t : ℝ) : ℂ)
    have hlog : Complex.log ((t : ℝ) : ℂ) = ((Real.log t : ℝ) : ℂ) :=
      (Complex.ofReal_log ht0.le).symm
    have h5 : HasDerivAt (fun w : ℂ => ((sawInt t : ℝ) : ℂ) * (t : ℂ) ^ (-w-2))
        (((sawInt t : ℝ) : ℂ) * ((t : ℂ) ^ (-z-2) * Complex.log ((t : ℝ) : ℂ) * 1 * -1))
        z := h4
    rw [hlog] at h5
    have hval : ((sawInt t : ℝ) : ℂ) * ((t : ℂ) ^ (-z-2) * ((Real.log t : ℝ) : ℂ) * 1 * -1)
        = ((sawInt t : ℝ) : ℂ) * (-((Real.log t : ℝ) : ℂ) * (t : ℂ) ^ (-z-2)) := by
      ring
    rw [hval] at h5
    exact h5
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private lemma zeta0_eq_Kint {s : ℂ} (hs : -1 < s.re) :
    riemannZeta₀ s = 1/2 - s*(s+1)*Kint s := by
  set U : Set ℂ := {z : ℂ | -1 < z.re} with hU
  have hUopen : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hUpre : IsPreconnected U := (convex_halfSpace_re_gt (-1)).isPreconnected
  have h2U : (2:ℂ) ∈ U := by
    show (-1:ℝ) < (2:ℂ).re
    norm_num
  have hf : AnalyticOnNhd ℂ riemannZeta₀ U :=
    DifferentiableOn.analyticOnNhd differentiable_riemannZeta₀.differentiableOn hUopen
  have hg : AnalyticOnNhd ℂ (fun z => 1/2 - z*(z+1)*Kint z) U := by
    apply DifferentiableOn.analyticOnNhd _ hUopen
    intro z hz
    apply DifferentiableAt.differentiableWithinAt
    apply DifferentiableAt.const_sub
    exact (differentiableAt_id.mul (differentiableAt_id.add_const 1)).mul
      (differentiableAt_Kint hz)
  have hev : riemannZeta₀ =ᶠ[𝓝 (2:ℂ)] (fun z => 1/2 - z*(z+1)*Kint z) := by
    have hopen2 : {z : ℂ | 1 < z.re} ∈ 𝓝 (2:ℂ) := by
      apply (isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      norm_num
    filter_upwards [hopen2] with z hz
    have hz1 : z ≠ 1 := by
      intro h
      have h1 : (1:ℝ) < (1:ℂ).re := by rw [← h]; exact hz
      rw [Complex.one_re] at h1
      linarith
    have hz1' : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
    have hzeta0 : riemannZeta₀ z = riemannZeta z - (z-1)⁻¹ := by
      rw [riemannZeta_eq_inv_sub_add hz1]
      ring
    rw [hzeta0, zeta_eq_sub_saw_integral hz, saw_integral_eq_sawInt hz]
    simp only [Kint]
    field_simp
    ring
  exact (hf.eqOn_of_preconnected_of_eventuallyEq hg hUpre h2U hev) hs
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
lemma norm_riemannZeta₀_le {z : ℂ} (hz : -(1/2:ℝ) ≤ z.re) :
    ‖riemannZeta₀ z‖ ≤ 1/2 + ‖z‖ * ‖z+1‖ / 4 := by
  have h1 : -1 < z.re := by linarith
  rw [zeta0_eq_Kint h1]
  have hK : ‖Kint z‖ ≤ 1/4 := by
    have hb : ∀ᵐ t ∂(MeasureTheory.volume.restrict (Ioi (1:ℝ))),
        ‖((sawInt t : ℝ) : ℂ) * (t : ℂ) ^ (-z-2)‖ ≤ (1/8) * t ^ (-(3/2) : ℝ) := by
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t ht
      have ht1 : (1:ℝ) < t := ht
      have ht0 : (0:ℝ) < t := lt_trans zero_lt_one ht1
      rw [norm_ofReal_mul_cpow ht0]
      have hre2 : (-z-2 : ℂ).re = -z.re - 2 := by
        simp [Complex.sub_re, Complex.neg_re]
      rw [hre2]
      have hb1 : t ^ (-z.re - 2) ≤ t ^ (-(3/2) : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le ht1.le (by linarith)
      calc |sawInt t| * t ^ (-z.re - 2)
          ≤ (1/8) * t ^ (-z.re - 2) :=
            mul_le_mul_of_nonneg_right (abs_sawInt_le t) (Real.rpow_nonneg ht0.le _)
        _ ≤ (1/8) * t ^ (-(3/2) : ℝ) := by
            apply mul_le_mul_of_nonneg_left hb1 (by norm_num)
    have hint : MeasureTheory.Integrable (fun t : ℝ => (1/8 : ℝ) * t ^ (-(3/2) : ℝ))
        (MeasureTheory.volume.restrict (Ioi (1:ℝ))) :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one).const_mul _
    have h2 := MeasureTheory.norm_integral_le_of_norm_le hint hb
    have h3 : (∫ t in Ioi (1:ℝ), (1/8 : ℝ) * t ^ (-(3/2) : ℝ)) = 1/4 := by
      rw [MeasureTheory.integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) zero_lt_one]
      norm_num
    rw [Kint]
    calc ‖∫ t in Ioi (1:ℝ), ((sawInt t : ℝ) : ℂ) * (t : ℂ) ^ (-z-2)‖
        ≤ ∫ t in Ioi (1:ℝ), (1/8 : ℝ) * t ^ (-(3/2) : ℝ) := h2
      _ = 1/4 := h3
  have hhalf : ‖(1/2 : ℂ)‖ = 1/2 := by
    rw [show (1/2 : ℂ) = ((1/2 : ℝ) : ℂ) from by norm_num, Complex.norm_real]
    norm_num
  calc ‖(1/2 : ℂ) - z*(z+1)*Kint z‖
      ≤ ‖(1/2 : ℂ)‖ + ‖z*(z+1)*Kint z‖ := norm_sub_le _ _
    _ = 1/2 + ‖z‖ * ‖z+1‖ * ‖Kint z‖ := by
        rw [hhalf, norm_mul, norm_mul]
    _ ≤ 1/2 + ‖z‖ * ‖z+1‖ * (1/4) := by
        have h4 : ‖z‖ * ‖z+1‖ * ‖Kint z‖ ≤ ‖z‖ * ‖z+1‖ * (1/4) :=
          mul_le_mul_of_nonneg_left hK (by positivity)
        linarith
    _ = 1/2 + ‖z‖ * ‖z+1‖ / 4 := by ring
end ZetaRep
section ZetaHelpers
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private lemma exp_one_le_three_m6 : Real.exp 1 ≤ 3 := Real.exp_one_lt_three.le
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private lemma exp_four_le_m6 : Real.exp 4 ≤ 81 := by
  have h1 : Real.exp 1 ≤ 3 := exp_one_le_three_m6
  have h0 : (0:ℝ) ≤ Real.exp 1 := (Real.exp_pos 1).le
  have h2 : Real.exp 1 * Real.exp 1 ≤ 9 := by nlinarith
  have h02 : (0:ℝ) ≤ Real.exp 1 * Real.exp 1 := by positivity
  have h4 : Real.exp 4 = Real.exp 1 * Real.exp 1 * (Real.exp 1 * Real.exp 1) := by
    rw [← Real.exp_add, ← Real.exp_add]; norm_num
  calc Real.exp 4 = Real.exp 1 * Real.exp 1 * (Real.exp 1 * Real.exp 1) := h4
    _ ≤ 9 * 9 := mul_le_mul h2 h2 h02 (by norm_num)
    _ = 81 := by norm_num
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private lemma one_add_abs_mul_exp_neg_sq_le_m6 (v : ℝ) : (1 + |v|) * Real.exp (-v ^ 2) ≤ 3 := by
  have h1 : 1 + |v| ≤ Real.exp |v| := by
    have := Real.add_one_le_exp |v|; linarith
  have h2 : (1 + |v|) * Real.exp (-v ^ 2) ≤ Real.exp |v| * Real.exp (-v ^ 2) :=
    mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
  have h3 : Real.exp |v| * Real.exp (-v ^ 2) = Real.exp (|v| + -v ^ 2) := by
    rw [← Real.exp_add]
  have h4 : |v| + -v ^ 2 ≤ 1 := by
    nlinarith [sq_abs v, sq_nonneg (|v| - 1/2)]
  calc (1 + |v|) * Real.exp (-v ^ 2) ≤ Real.exp (|v| + -v ^ 2) := by rw [← h3]; exact h2
    _ ≤ Real.exp 1 := Real.exp_le_exp.mpr h4
    _ ≤ 3 := exp_one_le_three_m6
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private lemma norm_exp_sq_sub_m6 (z w : ℂ) :
    ‖Complex.exp ((z - w) ^ 2)‖ = Real.exp ((z.re - w.re) ^ 2 - (z.im - w.im) ^ 2) := by
  rw [Complex.norm_exp]
  congr 1
  rw [sq, Complex.mul_re, Complex.sub_re, Complex.sub_im]
  ring
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private lemma norm_exp_mul_ofReal_m6 (u : ℂ) (c : ℝ) :
    ‖Complex.exp (u * (c : ℂ))‖ = Real.exp (u.re * c) := by
  rw [Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero]
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private lemma two_add_abs_le_m6 (y y₀ : ℝ) : 2 + |y| ≤ (2 + |y₀|) * (1 + |y - y₀|) := by
  have hy : y = y₀ + (y - y₀) := by ring
  have h1 : |y| ≤ |y₀| + |y - y₀| := by
    calc |y| = |y₀ + (y - y₀)| := by rw [← hy]
      _ ≤ |y₀| + |y - y₀| := abs_add_le _ _
  nlinarith [abs_nonneg y₀, abs_nonneg (y - y₀),
    mul_nonneg (abs_nonneg y₀) (abs_nonneg (y - y₀))]
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private lemma isBigO_double_exp_m6 {P : ℝ} (hP : 1 ≤ P) {f : ℂ → ℂ} {S : Set ℂ}
    (hf : ∀ z ∈ S, ‖f z‖ ≤ P * (4 + |z.im|) ^ 3) :
    f =O[comap (_root_.abs ∘ Complex.im) atTop ⊓ 𝓟 S]
      (fun z : ℂ => Real.exp ((Real.log P + 12) * Real.exp |z.im|)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨1, ?_⟩
  rw [Filter.eventually_inf_principal]
  apply Filter.Eventually.of_forall
  intro z hz
  rw [one_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  refine (hf z hz).trans ?_
  have hu0 : (0:ℝ) ≤ |z.im| := abs_nonneg _
  have hP0 : (0:ℝ) < P := by linarith
  have hlogP : 0 ≤ Real.log P := Real.log_nonneg hP
  have h4u : (0:ℝ) < 4 + |z.im| := by linarith
  have hlog : Real.log (4 + |z.im|) ≤ 3 + |z.im| := by
    have := Real.log_le_sub_one_of_pos h4u
    linarith
  have hexpu : 1 ≤ Real.exp |z.im| := Real.one_le_exp hu0
  have huexp : |z.im| ≤ Real.exp |z.im| := by
    have := Real.add_one_le_exp |z.im|
    linarith
  have heq : P * (4 + |z.im|) ^ 3
      = Real.exp (Real.log P + 3 * Real.log (4 + |z.im|)) := by
    rw [Real.exp_add, Real.exp_log hP0]
    congr 1
    rw [show (3:ℝ) * Real.log (4 + |z.im|) = ((3:ℕ) : ℝ) * Real.log (4 + |z.im|) from
      by norm_num, ← Real.log_pow, Real.exp_log (by positivity)]
  rw [heq]
  apply Real.exp_le_exp.mpr
  nlinarith [mul_nonneg hlogP (sub_nonneg.mpr hexpu)]
end ZetaHelpers
section ZetaEdges
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private lemma norm_zeta_le_of_one_lt_re {z : ℂ} (hz : 1 < z.re) :
    ‖riemannZeta z‖ ≤ 1 + 1 / (z.re - 1) := by
  have h := norm_LFunction_le_of_one_lt_re (N := 1) (1 : DirichletCharacter ℂ 1) hz
  rwa [DirichletCharacter.LFunction_modOne_eq] at h
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private lemma norm_zeta_le_left_edge {z : ℂ} (h1 : -(1/2:ℝ) ≤ z.re) (h2 : z.re < 0) :
    ‖riemannZeta z‖ ≤ 12 * (1 + 1/(-z.re)) * (2 + |z.im|) ^ ((1:ℝ)/2 - z.re) := by
  have hz0 : z ≠ 0 := by
    intro h
    rw [h] at h2
    simp at h2
  have hs1 : ∀ n : ℕ, (1 - z : ℂ) ≠ -(n : ℂ) := by
    intro n h
    have hre := congrArg Complex.re h
    simp only [Complex.sub_re, Complex.one_re, Complex.neg_re, Complex.natCast_re] at hre
    have hn : (0:ℝ) ≤ (n:ℝ) := Nat.cast_nonneg n
    linarith
  have hs2 : (1 - z : ℂ) ≠ 1 := by
    intro h
    apply hz0
    linear_combination -h
  have hFE := riemannZeta_one_sub hs1 hs2
  have hz' : (1 : ℂ) - (1 - z) = z := by ring
  rw [hz'] at hFE
  have hcos : Complex.cos (↑π * (1 - z) / 2) = Complex.sin (↑π * (z + (0:ℝ)) / 2) := by
    rw [show (↑π * (1 - z) / 2 : ℂ) = ↑π/2 - ↑π * (z + (0:ℝ))/2 from by push_cast; ring]
    exact Complex.cos_pi_div_two_sub _
  rw [hcos] at hFE
  rw [hFE]
  have hnorm : ‖(2 : ℂ) * (2 * ↑π) ^ (-(1 - z)) * Complex.Gamma (1 - z) *
      Complex.sin (↑π * (z + (0:ℝ)) / 2) * riemannZeta (1 - z)‖
      = 2 * ‖(2 * (π:ℂ)) ^ (-(1 - z))‖ *
          ‖Complex.Gamma (1 - z) * Complex.sin (↑π * (z + (0:ℝ)) / 2)‖ *
          ‖riemannZeta (1 - z)‖ := by
    simp only [norm_mul, Complex.norm_ofNat]
    ring
  rw [hnorm]
  have hpi0 : (0:ℝ) < 2 * π := by positivity
  have h2pi : ‖(2 * (π:ℂ)) ^ (-(1 - z))‖ ≤ 1/6 := by
    have hbase : (2 * (π:ℂ)) = (((2 * π : ℝ)) : ℂ) := by push_cast; ring
    rw [hbase, Complex.norm_cpow_eq_rpow_re_of_pos hpi0]
    have hre : (-(1 - z)).re = z.re - 1 := by
      simp [Complex.sub_re]
    rw [hre]
    have hexple : z.re - 1 ≤ -1 := by linarith
    have h6pi : (6:ℝ) ≤ 2 * π := by nlinarith [Real.pi_gt_three]
    calc (2*π) ^ (z.re - 1) ≤ (2*π) ^ (-1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) hexple
      _ = 1/(2*π) := by
          rw [Real.rpow_neg_one]
          ring
      _ ≤ 1/6 := by
          apply div_le_div_of_nonneg_left (by norm_num) (by norm_num) h6pi
  have hΓ := norm_Gamma_one_sub_mul_sin_interp (0:ℝ) h1 h2.le
  have hζ : ‖riemannZeta (1 - z)‖ ≤ 1 + 1/(-z.re) := by
    have hre1 : (1:ℝ) < (1 - z).re := by
      simp only [Complex.sub_re, Complex.one_re]
      linarith
    have h := norm_zeta_le_of_one_lt_re hre1
    have hre2 : (1 - z).re - 1 = -z.re := by
      simp [Complex.sub_re, Complex.one_re]
    rwa [hre2] at h
  have hq0 : (0:ℝ) ≤ (2 + |z.im|) ^ ((1:ℝ)/2 - z.re) :=
    Real.rpow_nonneg (by linarith [abs_nonneg z.im]) _
  have hL0 : (0:ℝ) ≤ 1 + 1/(-z.re) := by
    have : (0:ℝ) < -z.re := by linarith
    positivity
  calc 2 * ‖(2 * (π:ℂ)) ^ (-(1 - z))‖ *
      ‖Complex.Gamma (1 - z) * Complex.sin (↑π * (z + (0:ℝ)) / 2)‖ *
      ‖riemannZeta (1 - z)‖
      ≤ 2 * (1/6) * (34 * (2 + |z.im|) ^ ((1:ℝ)/2 - z.re)) * (1 + 1/(-z.re)) := by
        apply mul_le_mul _ hζ (norm_nonneg _) (by positivity)
        apply mul_le_mul _ hΓ (norm_nonneg _) (by positivity)
        apply mul_le_mul_of_nonneg_left h2pi (by norm_num)
    _ = (34/3) * (1 + 1/(-z.re)) * (2 + |z.im|) ^ ((1:ℝ)/2 - z.re) := by ring
    _ ≤ 12 * (1 + 1/(-z.re)) * (2 + |z.im|) ^ ((1:ℝ)/2 - z.re) := by
        apply mul_le_mul_of_nonneg_right _ hq0
        apply mul_le_mul_of_nonneg_right (by norm_num) hL0
end ZetaEdges
section ZetaConvexity
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
theorem norm_riemannZeta₀_le_convexity {s : ℂ}
    (hσ1 : 1/200 ≤ s.re) (hσ2 : s.re ≤ 2) :
    ‖riemannZeta₀ s‖
      ≤ 200000 * (|s.im| + 2) ^ (max ((1 - s.re)/2) 0) * Real.log (|s.im| + 3) := by
  set D : ℝ := |s.im| + 2 with hDdef
  set M : ℝ := |s.im| + 3 with hMdef
  have habs : (0:ℝ) ≤ |s.im| := abs_nonneg _
  have hD1 : (1:ℝ) ≤ D := by rw [hDdef]; linarith
  have hD0 : (0:ℝ) < D := by linarith
  have hM3 : (3:ℝ) ≤ M := by rw [hMdef]; linarith
  have hM0 : (0:ℝ) < M := by linarith
  have hDM : D ≤ M := by rw [hDdef, hMdef]; linarith
  have hlogM1 : (1:ℝ) ≤ Real.log M := by
    rw [Real.le_log_iff_exp_le hM0]
    linarith [exp_one_le_three_m6]
  set L : ℝ := 1 + Real.log M with hLdef
  have hL2 : (2:ℝ) ≤ L := by rw [hLdef]; linarith
  have hL0 : (0:ℝ) < L := by linarith
  have h1L0 : (0:ℝ) < 1 + L := by linarith
  have hiL : (1:ℝ)/L ≤ 1/2 := by
    rw [div_le_iff₀ hL0]
    linarith
  have hiL0 : (0:ℝ) < 1/L := by positivity
  have hlogD : Real.log D ≤ L := by
    have h := Real.log_le_log hD0 hDM
    rw [hLdef]
    linarith
  have hD3 : D ^ ((1:ℝ)/L) ≤ 3 := by
    rw [Real.rpow_def_of_pos hD0]
    calc Real.exp (Real.log D * (1/L)) ≤ Real.exp 1 := by
          apply Real.exp_le_exp.mpr
          rw [mul_one_div, div_le_one hL0]
          exact hlogD
      _ ≤ 3 := exp_one_le_three_m6
  have hmaxE0 : (0:ℝ) ≤ max ((1 - s.re)/2) 0 := le_max_right _ _
  have hDmax0 : (0:ℝ) ≤ D ^ (max ((1 - s.re)/2) 0) := Real.rpow_nonneg hD0.le _
  have hDmax1 : (1:ℝ) ≤ D ^ (max ((1 - s.re)/2) 0) := Real.one_le_rpow hD1 hmaxE0
  set σR : ℝ := 1 + 1/L with hσRdef
  have hσR1 : 1 < σR := by rw [hσRdef]; linarith
  have hσR32 : σR ≤ 3/2 := by rw [hσRdef]; linarith
  set σL : ℝ := -(1/L) with hσLdef
  have hσLhalf : -(1/2 : ℝ) ≤ σL := by rw [hσLdef]; linarith
  have hσL0 : σL < 0 := by rw [hσLdef]; linarith
  set W : ℝ := σR - σL with hWdef
  have hW : W = 1 + 2/L := by
    rw [hWdef, hσRdef, hσLdef]
    ring
  have hiL2 : (2:ℝ)/L ≤ 1 := by
    rw [div_le_iff₀ hL0]
    linarith
  have hW1 : 1 ≤ W := by
    have h2L0 : (0:ℝ) < 2/L := div_pos two_pos hL0
    rw [hW]
    linarith
  have hW2 : W ≤ 2 := by rw [hW]; linarith
  have hW0 : (0:ℝ) < W := by linarith
  have h1L3logM : 1 + L ≤ 3 * Real.log M := by rw [hLdef]; linarith
  have hpole : ∀ z : ℂ, z.re ≠ 1 → riemannZeta₀ z = riemannZeta z - (z-1)⁻¹ := by
    intro z hz
    have hz1 : z ≠ 1 := by
      intro h
      apply hz
      rw [h, Complex.one_re]
    rw [riemannZeta_eq_inv_sub_add hz1]
    ring
  rcases le_or_gt s.re σR with hcase | hcase
  ·
    set b : ℝ := 117 * D ^ ((1:ℝ)/2) with hbdef
    have hDhalf1 : (1:ℝ) ≤ D ^ ((1:ℝ)/2) := Real.one_le_rpow hD1 (by norm_num)
    have hDhalf0 : (0:ℝ) < D ^ ((1:ℝ)/2) := by linarith
    have hb1 : (1:ℝ) ≤ b := by rw [hbdef]; nlinarith
    have hb0 : (0:ℝ) < b := by linarith
    set c : ℝ := Real.log b / W with hcdef
    have hc0 : (0:ℝ) ≤ c := div_nonneg (Real.log_nonneg hb1) hW0.le
    set K : ℂ → ℂ := fun z =>
      riemannZeta₀ z * Complex.exp ((z - s) ^ 2) *
        Complex.exp ((z - (σR : ℂ)) * (c : ℂ)) with hKdef
    have hnormK : ∀ z : ℂ, ‖K z‖ = ‖riemannZeta₀ z‖ *
        Real.exp ((z.re - s.re) ^ 2 - (z.im - s.im) ^ 2) *
        Real.exp ((z.re - σR) * c) := by
      intro z
      rw [hKdef]
      simp only []
      rw [norm_mul, norm_mul, norm_exp_sq_sub_m6, norm_exp_mul_ofReal_m6,
        Complex.sub_re, Complex.ofReal_re]
    have hright : ∀ z : ℂ, z.re = σR → ‖K z‖ ≤ 162 * (1 + L) := by
      intro z hz
      rw [hnormK z, hz, sub_self, zero_mul, Real.exp_zero, mul_one]
      have hζ0z : ‖riemannZeta₀ z‖ ≤ 1 + 2*L := by
        rw [hpole z (by rw [hz]; linarith)]
        have hζz : ‖riemannZeta z‖ ≤ 1 + L := by
          have h := norm_zeta_le_of_one_lt_re (z := z) (by rw [hz]; exact hσR1)
          rw [hz, show σR - 1 = 1/L from by rw [hσRdef]; ring, one_div_one_div] at h
          exact h
        have hinv : ‖(z-1)⁻¹‖ ≤ L := by
          rw [norm_inv]
          have hre : (z-1).re = 1/L := by
            rw [Complex.sub_re, Complex.one_re, hz, hσRdef]
            ring
          have hn : 1/L ≤ ‖z-1‖ := by
            calc 1/L = (z-1).re := hre.symm
              _ ≤ |(z-1).re| := le_abs_self _
              _ ≤ ‖z-1‖ := Complex.abs_re_le_norm _
          have hn0 : (0:ℝ) < ‖z-1‖ := lt_of_lt_of_le hiL0 hn
          rw [inv_le_comm₀ hn0 hL0] at *
          · calc L⁻¹ = 1/L := (one_div L).symm
              _ ≤ ‖z-1‖ := hn
        calc ‖riemannZeta z - (z-1)⁻¹‖ ≤ ‖riemannZeta z‖ + ‖(z-1)⁻¹‖ := norm_sub_le _ _
          _ ≤ (1 + L) + L := add_le_add hζz hinv
          _ = 1 + 2*L := by ring
      have hgauss : Real.exp ((σR - s.re) ^ 2 - (z.im - s.im) ^ 2) ≤ 81 := by
        calc Real.exp ((σR - s.re) ^ 2 - (z.im - s.im) ^ 2) ≤ Real.exp 4 := by
              apply Real.exp_le_exp.mpr
              nlinarith [sq_nonneg (z.im - s.im)]
          _ ≤ 81 := exp_four_le_m6
      calc ‖riemannZeta₀ z‖ * Real.exp ((σR - s.re) ^ 2 - (z.im - s.im) ^ 2)
          ≤ (1 + 2*L) * 81 := by
            apply mul_le_mul hζ0z hgauss (Real.exp_pos _).le
            linarith
        _ ≤ 162 * (1 + L) := by nlinarith
    have hcancel : 117 * D ^ ((1:ℝ)/2) * b⁻¹ = 1 := by
      rw [← hbdef]
      exact mul_inv_cancel₀ hb0.ne'
    have hleft : ∀ z : ℂ, z.re = σL → ‖K z‖ ≤ 162 * (1 + L) := by
      intro z hz
      rw [hnormK z, hz]
      have hnorm2 : Real.exp ((σL - σR) * c) = b⁻¹ := by
        have h1 : (σL - σR) * c = -Real.log b := by
          rw [hcdef, show σL - σR = -W from by rw [hWdef]; ring]
          field_simp
        rw [h1, Real.exp_neg, Real.exp_log hb0]
      rw [hnorm2]
      have hζ0b : ‖riemannZeta₀ z‖
          ≤ 13 * (1 + L) * (D ^ ((1:ℝ)/2) * D ^ ((1:ℝ)/L) * (1 + |z.im - s.im|)) := by
        have hq1 : (1:ℝ) ≤ (2 + |z.im|) ^ ((1:ℝ)/2 - σL) := by
          apply Real.one_le_rpow (by linarith [abs_nonneg z.im])
          rw [hσLdef]
          linarith [hiL0]
        have hζz : ‖riemannZeta z‖ ≤ 12 * (1 + L) * (2 + |z.im|) ^ ((1:ℝ)/2 - σL) := by
          have h := norm_zeta_le_left_edge (z := z)
            (by rw [hz]; exact hσLhalf) (by rw [hz]; exact hσL0)
          rw [hz, show 1 + 1/(-σL) = 1 + L from by
            rw [hσLdef, neg_neg, one_div_one_div, hLdef]] at h
          exact h
        have hinv : ‖(z-1)⁻¹‖ ≤ 1 := by
          rw [norm_inv]
          have hre : (z-1).re = σL - 1 := by
            rw [Complex.sub_re, Complex.one_re, hz]
          have hn : (1:ℝ) ≤ ‖z-1‖ := by
            calc (1:ℝ) ≤ 1 - σL := by linarith
              _ = |(z-1).re| := by
                  rw [hre, abs_of_nonpos (by linarith)]
                  ring
              _ ≤ ‖z-1‖ := Complex.abs_re_le_norm _
          exact inv_le_one_of_one_le₀ hn
        have hζ0z : ‖riemannZeta₀ z‖ ≤ 13 * (1 + L) * (2 + |z.im|) ^ ((1:ℝ)/2 - σL) := by
          rw [hpole z (by rw [hz]; linarith)]
          calc ‖riemannZeta z - (z-1)⁻¹‖ ≤ ‖riemannZeta z‖ + ‖(z-1)⁻¹‖ := norm_sub_le _ _
            _ ≤ 12 * (1 + L) * (2 + |z.im|) ^ ((1:ℝ)/2 - σL) + 1 := add_le_add hζz hinv
            _ ≤ 12 * (1 + L) * (2 + |z.im|) ^ ((1:ℝ)/2 - σL)
                + (1 + L) * (2 + |z.im|) ^ ((1:ℝ)/2 - σL) := by
                nlinarith [hq1, h1L0]
            _ = 13 * (1 + L) * (2 + |z.im|) ^ ((1:ℝ)/2 - σL) := by ring
        have hE : (1:ℝ)/2 - σL = 1/2 + 1/L := by rw [hσLdef]; ring
        have hbase : (2 + |z.im|) ^ ((1:ℝ)/2 - σL)
            ≤ D ^ ((1:ℝ)/2) * D ^ ((1:ℝ)/L) * (1 + |z.im - s.im|) := by
          have hstep1 : 2 + |z.im| ≤ D * (1 + |z.im - s.im|) := by
            calc 2 + |z.im| ≤ (2 + |s.im|) * (1 + |z.im - s.im|) := two_add_abs_le_m6 z.im s.im
              _ = D * (1 + |z.im - s.im|) := by rw [hDdef]; ring
          have hexp0 : (0:ℝ) ≤ (1:ℝ)/2 - σL := by rw [hE]; positivity
          have hexple : (1:ℝ)/2 - σL ≤ 1 := by rw [hE]; linarith
          calc (2 + |z.im|) ^ ((1:ℝ)/2 - σL)
              ≤ (D * (1 + |z.im - s.im|)) ^ ((1:ℝ)/2 - σL) :=
                Real.rpow_le_rpow (by positivity) hstep1 hexp0
            _ = D ^ ((1:ℝ)/2 - σL) * (1 + |z.im - s.im|) ^ ((1:ℝ)/2 - σL) :=
                Real.mul_rpow hD0.le (by positivity)
            _ ≤ D ^ ((1:ℝ)/2 - σL) * (1 + |z.im - s.im|) := by
                have h1v : (1:ℝ) ≤ 1 + |z.im - s.im| := by
                  linarith [abs_nonneg (z.im - s.im)]
                have h2v : (1 + |z.im - s.im|) ^ ((1:ℝ)/2 - σL)
                    ≤ (1 + |z.im - s.im|) ^ (1:ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le h1v hexple
                rw [Real.rpow_one] at h2v
                exact mul_le_mul_of_nonneg_left h2v (Real.rpow_nonneg hD0.le _)
            _ = D ^ ((1:ℝ)/2) * D ^ ((1:ℝ)/L) * (1 + |z.im - s.im|) := by
                rw [hE, Real.rpow_add hD0]
        calc ‖riemannZeta₀ z‖
            ≤ 13 * (1 + L) * ((2 + |z.im|) ^ ((1:ℝ)/2 - σL)) := hζ0z
          _ ≤ 13 * (1 + L) * (D ^ ((1:ℝ)/2) * D ^ ((1:ℝ)/L) * (1 + |z.im - s.im|)) := by
              apply mul_le_mul_of_nonneg_left hbase
              nlinarith
      have hgauss : Real.exp ((σL - s.re) ^ 2 - (z.im - s.im) ^ 2)
          ≤ 81 * Real.exp (-(z.im - s.im) ^ 2) := by
        rw [show (σL - s.re) ^ 2 - (z.im - s.im) ^ 2
            = (σL - s.re) ^ 2 + -(z.im - s.im) ^ 2 from by ring, Real.exp_add]
        apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
        calc Real.exp ((σL - s.re) ^ 2) ≤ Real.exp 4 := by
              apply Real.exp_le_exp.mpr
              nlinarith
          _ ≤ 81 := exp_four_le_m6
      have hA0 : (0:ℝ) ≤ 13 * 81 * (1 + L) * D ^ ((1:ℝ)/2) := by
        nlinarith
      calc ‖riemannZeta₀ z‖ *
          Real.exp ((σL - s.re) ^ 2 - (z.im - s.im) ^ 2) * b⁻¹
          ≤ (13 * (1 + L) * (D ^ ((1:ℝ)/2) * D ^ ((1:ℝ)/L) * (1 + |z.im - s.im|))) *
              (81 * Real.exp (-(z.im - s.im) ^ 2)) * b⁻¹ := by
            apply mul_le_mul_of_nonneg_right _ (inv_nonneg.mpr hb0.le)
            apply mul_le_mul hζ0b hgauss (Real.exp_pos _).le
            have h0a : (0:ℝ) ≤ D ^ ((1:ℝ)/L) := Real.rpow_nonneg hD0.le _
            have h0b : (0:ℝ) ≤ 1 + |z.im - s.im| := by
              linarith [abs_nonneg (z.im - s.im)]
            nlinarith [hDhalf0.le, mul_nonneg (mul_nonneg hDhalf0.le h0a) h0b]
        _ = 13 * 81 * (1 + L) * D ^ ((1:ℝ)/2) * (D ^ ((1:ℝ)/L)) *
              ((1 + |z.im - s.im|) * Real.exp (-(z.im - s.im) ^ 2)) * b⁻¹ := by ring
        _ ≤ 13 * 81 * (1 + L) * D ^ ((1:ℝ)/2) * 3 * 3 * b⁻¹ := by
            apply mul_le_mul_of_nonneg_right _ (inv_nonneg.mpr hb0.le)
            apply mul_le_mul (mul_le_mul_of_nonneg_left hD3 hA0)
              (one_add_abs_mul_exp_neg_sq_le_m6 _) (by positivity)
            nlinarith
        _ = 81 * (1 + L) * (117 * D ^ ((1:ℝ)/2) * b⁻¹) := by ring
        _ = 81 * (1 + L) := by rw [hcancel, mul_one]
        _ ≤ 162 * (1 + L) := by nlinarith
    have hgrowth : ∀ z ∈ Complex.re ⁻¹' (Set.Ioo σL σR),
        ‖K z‖ ≤ (81 : ℝ) * (4 + |z.im|) ^ 3 := by
      intro z hz
      have hz1 : σL < z.re := hz.1
      have hz2 : z.re < σR := hz.2
      rw [hnormK z]
      have hζ0z : ‖riemannZeta₀ z‖ ≤ (4 + |z.im|) ^ 3 := by
        have h := norm_riemannZeta₀_le (z := z) (by linarith)
        have hz3 : ‖z‖ ≤ 4 + |z.im| := by
          have h1 := Complex.norm_le_abs_re_add_abs_im z
          have h2 : |z.re| ≤ 2 := by
            rw [abs_le]
            constructor <;> linarith
          linarith
        have hz4 : ‖z+1‖ ≤ 4 + |z.im| := by
          have h1 := Complex.norm_le_abs_re_add_abs_im (z+1)
          have h2 : |(z+1).re| ≤ 3 := by
            rw [Complex.add_re, Complex.one_re, abs_le]
            constructor <;> linarith
          have h3 : (z+1).im = z.im := by
            rw [Complex.add_im, Complex.one_im, add_zero]
          rw [h3] at h1
          linarith
        have h4u : (0:ℝ) < 4 + |z.im| := by positivity
        have hsq : ‖z‖ * ‖z+1‖ ≤ (4 + |z.im|)^2 := by
          calc ‖z‖ * ‖z+1‖ ≤ (4 + |z.im|) * (4 + |z.im|) :=
                mul_le_mul hz3 hz4 (norm_nonneg _) h4u.le
            _ = (4 + |z.im|)^2 := (sq _).symm
        have hcube : (4 + |z.im|)^2 ≤ (4 + |z.im|)^3 := by
          have h1 : (1:ℝ) ≤ 4 + |z.im| := by linarith [abs_nonneg z.im]
          calc (4 + |z.im|)^2 = (4 + |z.im|)^2 * 1 := (mul_one _).symm
            _ ≤ (4 + |z.im|)^2 * (4 + |z.im|) := by nlinarith
            _ = (4 + |z.im|)^3 := by ring
        calc ‖riemannZeta₀ z‖ ≤ 1/2 + ‖z‖ * ‖z+1‖ / 4 := h
          _ ≤ 1/2 + (4 + |z.im|)^2 / 4 := by linarith
          _ ≤ (4 + |z.im|)^2 := by nlinarith [sq_nonneg (4 + |z.im|), h4u]
          _ ≤ (4 + |z.im|)^3 := hcube
      have hgauss : Real.exp ((z.re - s.re) ^ 2 - (z.im - s.im) ^ 2) ≤ 81 := by
        calc Real.exp ((z.re - s.re) ^ 2 - (z.im - s.im) ^ 2) ≤ Real.exp 4 := by
              apply Real.exp_le_exp.mpr
              nlinarith [sq_nonneg (z.im - s.im)]
          _ ≤ 81 := exp_four_le_m6
      have hnorm1 : Real.exp ((z.re - σR) * c) ≤ 1 := by
        rw [show (1:ℝ) = Real.exp 0 from Real.exp_zero.symm]
        apply Real.exp_le_exp.mpr
        exact mul_nonpos_iff.mpr (Or.inr ⟨by linarith, hc0⟩)
      calc ‖riemannZeta₀ z‖ *
          Real.exp ((z.re - s.re) ^ 2 - (z.im - s.im) ^ 2) *
          Real.exp ((z.re - σR) * c)
          ≤ ((4 + |z.im|) ^ 3) * 81 * 1 := by
            apply mul_le_mul _ hnorm1 (Real.exp_pos _).le (by positivity)
            exact mul_le_mul hζ0z hgauss (Real.exp_pos _).le (by positivity)
        _ = 81 * (4 + |z.im|) ^ 3 := by ring
    have main : ‖K s‖ ≤ 162 * (1 + L) := by
      apply PhragmenLindelof.vertical_strip (a := σL) (b := σR) (C := 162 * (1 + L))
      · have hKd : Differentiable ℂ K := by
          apply Differentiable.mul
          · apply Differentiable.mul
            · exact differentiable_riemannZeta₀
            · apply Complex.differentiable_exp.comp
              fun_prop
          · apply Complex.differentiable_exp.comp
            fun_prop
        exact hKd.diffContOnCl
      · refine ⟨1, ?_, Real.log 81 + 12, ?_⟩
        · rw [← hWdef, lt_div_iff₀ hW0]
          nlinarith [Real.pi_gt_three]
        · simpa only [one_mul] using isBigO_double_exp_m6 (by norm_num : (1:ℝ) ≤ 81) hgrowth
      · exact hleft
      · exact hright
      · linarith
      · exact hcase
    have hKs : ‖K s‖ = ‖riemannZeta₀ s‖ * Real.exp ((s.re - σR) * c) := by
      rw [hnormK s, show (s.re - s.re) ^ 2 - (s.im - s.im) ^ 2 = 0 from by ring,
        Real.exp_zero, mul_one]
    have hζ0s : ‖riemannZeta₀ s‖ = ‖K s‖ * Real.exp ((σR - s.re) * c) := by
      rw [hKs, mul_assoc, ← Real.exp_add,
        show (s.re - σR) * c + (σR - s.re) * c = 0 from by ring,
        Real.exp_zero, mul_one]
    set θ : ℝ := (σR - s.re) / W with hθdef
    have hθ0 : (0:ℝ) ≤ θ := div_nonneg (by linarith) hW0.le
    have hθ1 : θ ≤ 1 := by
      rw [hθdef, div_le_one hW0]
      linarith
    have hbθ : Real.exp ((σR - s.re) * c) = b ^ θ := by
      rw [Real.rpow_def_of_pos hb0]
      congr 1
      rw [hcdef, hθdef]
      ring
    have hθhalf : θ/2 ≤ max ((1 - s.re)/2) 0 + 1/L := by
      have hexpand : θ/2 = (σR - s.re) / (W * 2) := by
        rw [hθdef, div_div]
      rcases le_total s.re 1 with hσle | hσge
      · rw [max_eq_left (by linarith : (0:ℝ) ≤ (1 - s.re)/2), hexpand,
          div_le_iff₀ (by linarith : (0:ℝ) < W * 2), hσRdef, hW]
        nlinarith [mul_nonneg hiL0.le (by linarith : (0:ℝ) ≤ 1 - s.re),
          sq_nonneg (1/L)]
      · rw [max_eq_right (by linarith : (1 - s.re)/2 ≤ 0), zero_add, hexpand,
          div_le_iff₀ (by linarith : (0:ℝ) < W * 2), hσRdef, hW]
        nlinarith [sq_nonneg (1/L)]
    have hbθle : b ^ θ ≤ 351 * D ^ (max ((1 - s.re)/2) 0) := by
      have h117 : (117:ℝ) ^ θ ≤ 117 := by
        calc (117:ℝ) ^ θ ≤ (117:ℝ) ^ (1:ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) hθ1
          _ = 117 := Real.rpow_one _
      have hsplit : b ^ θ = 117 ^ θ * (D ^ ((1:ℝ)/2)) ^ θ := by
        rw [hbdef, Real.mul_rpow (by norm_num) (Real.rpow_nonneg hD0.le _)]
      have hDθ : (D ^ ((1:ℝ)/2)) ^ θ = D ^ (θ/2) := by
        rw [← Real.rpow_mul hD0.le]
        congr 1
        ring
      calc b ^ θ = 117 ^ θ * (D ^ ((1:ℝ)/2)) ^ θ := hsplit
        _ ≤ 117 * D ^ (θ/2) := by
            rw [hDθ]
            exact mul_le_mul_of_nonneg_right h117 (Real.rpow_nonneg hD0.le _)
        _ ≤ 117 * D ^ (max ((1 - s.re)/2) 0 + 1/L) := by
            apply mul_le_mul_of_nonneg_left _ (by norm_num)
            exact Real.rpow_le_rpow_of_exponent_le hD1 hθhalf
        _ = 117 * (D ^ (max ((1 - s.re)/2) 0) * D ^ ((1:ℝ)/L)) := by
            rw [Real.rpow_add hD0]
        _ ≤ 117 * (D ^ (max ((1 - s.re)/2) 0) * 3) := by
            apply mul_le_mul_of_nonneg_left _ (by norm_num)
            exact mul_le_mul_of_nonneg_left hD3 hDmax0
        _ = 351 * D ^ (max ((1 - s.re)/2) 0) := by ring
    calc ‖riemannZeta₀ s‖
        = ‖K s‖ * Real.exp ((σR - s.re) * c) := hζ0s
      _ ≤ (162 * (1 + L)) * (351 * D ^ (max ((1 - s.re)/2) 0)) := by
          apply mul_le_mul main _ (Real.exp_pos _).le (by positivity)
          rw [hbθ]
          exact hbθle
      _ = 56862 * (1 + L) * D ^ (max ((1 - s.re)/2) 0) := by ring
      _ ≤ 56862 * (3 * Real.log M) * D ^ (max ((1 - s.re)/2) 0) := by
          apply mul_le_mul_of_nonneg_right _ hDmax0
          apply mul_le_mul_of_nonneg_left h1L3logM (by norm_num)
      _ = 170586 * D ^ (max ((1 - s.re)/2) 0) * Real.log M := by ring
      _ ≤ 200000 * D ^ (max ((1 - s.re)/2) 0) * Real.log M := by
          nlinarith [mul_nonneg hDmax0 (by linarith : (0:ℝ) ≤ Real.log M)]
  ·
    have hσgt1 : 1 < s.re := lt_trans hσR1 hcase
    have hζ0s : ‖riemannZeta₀ s‖ ≤ 1 + 2*L := by
      rw [hpole s (by linarith)]
      have hζs : ‖riemannZeta s‖ ≤ 1 + L := by
        have h := norm_zeta_le_of_one_lt_re hσgt1
        have h2 : 1/(s.re - 1) ≤ L := by
          rw [div_le_iff₀ (by linarith : (0:ℝ) < s.re - 1)]
          have h3 : 1/L ≤ s.re - 1 := by
            have h4 : σR - 1 = 1/L := by rw [hσRdef]; ring
            linarith
          calc (1:ℝ) = L * (1/L) := by field_simp
            _ ≤ L * (s.re - 1) := mul_le_mul_of_nonneg_left h3 hL0.le
        linarith
      have hinv : ‖(s-1)⁻¹‖ ≤ L := by
        rw [norm_inv]
        have hre : 1/L ≤ (s-1).re := by
          rw [Complex.sub_re, Complex.one_re]
          have h4 : σR - 1 = 1/L := by rw [hσRdef]; ring
          linarith
        have hn : 1/L ≤ ‖s-1‖ := by
          calc 1/L ≤ (s-1).re := hre
            _ ≤ |(s-1).re| := le_abs_self _
            _ ≤ ‖s-1‖ := Complex.abs_re_le_norm _
        have hn0 : (0:ℝ) < ‖s-1‖ := lt_of_lt_of_le hiL0 hn
        rw [inv_le_comm₀ hn0 hL0]
        calc L⁻¹ = 1/L := (one_div L).symm
          _ ≤ ‖s-1‖ := hn
      calc ‖riemannZeta s - (s-1)⁻¹‖ ≤ ‖riemannZeta s‖ + ‖(s-1)⁻¹‖ := norm_sub_le _ _
        _ ≤ (1 + L) + L := add_le_add hζs hinv
        _ = 1 + 2*L := by ring
    have hlogm0 : (0:ℝ) ≤ Real.log M := by linarith
    calc ‖riemannZeta₀ s‖ ≤ 1 + 2*L := hζ0s
      _ ≤ 6 * Real.log M := by rw [hLdef]; linarith
      _ ≤ 200000 * (D ^ (max ((1 - s.re)/2) 0) * Real.log M) := by nlinarith
      _ = 200000 * D ^ (max ((1 - s.re)/2) 0) * Real.log M := by ring
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
theorem norm_riemannZeta_le_convexity {s : ℂ} (hσ1 : 1/200 ≤ s.re) (hσ2 : s.re ≤ 2) :
    ‖riemannZeta s‖
      ≤ 200000 * (|s.im| + 2) ^ (max ((1 - s.re)/2) 0) * Real.log (|s.im| + 3)
        + 200000 / ‖s - 1‖ := by
  rcases eq_or_ne s 1 with rfl | hs1
  ·
    have hLHS : ‖riemannZeta 1‖ ≤ 8 := by
      have hlogC : Complex.log (4 * (π:ℂ)) = ((Real.log (4*π) : ℝ) : ℂ) := by
        rw [show (4 * (π:ℂ)) = ((4*π : ℝ) : ℂ) from by push_cast; ring]
        exact (Complex.ofReal_log (by positivity)).symm
      rw [riemannZeta_one, hlogC, ← Complex.ofReal_sub, norm_div, Complex.norm_real,
        Real.norm_eq_abs]
      have hγu : Real.eulerMascheroniConstant < 2/3 :=
        Real.eulerMascheroniConstant_lt_two_thirds
      have hγl : (1:ℝ)/2 < Real.eulerMascheroniConstant :=
        Real.one_half_lt_eulerMascheroniConstant
      have hπ4 : π ≤ 4 := Real.pi_le_four
      have hπ3 : 3 < π := Real.pi_gt_three
      have hl0 : (0:ℝ) ≤ Real.log (4*π) := Real.log_nonneg (by nlinarith)
      have hlu : Real.log (4*π) ≤ 15 := by
        have := Real.log_le_sub_one_of_pos (show (0:ℝ) < 4*π by positivity)
        nlinarith
      have habs8 : |Real.eulerMascheroniConstant - Real.log (4*π)| ≤ 16 := by
        rw [abs_le]
        constructor <;> nlinarith
      have h2 : ‖(2:ℂ)‖ = 2 := by norm_num
      rw [h2]
      linarith
    have hRHS : (8:ℝ) ≤ 200000 * (|(1:ℂ).im| + 2) ^ (max ((1 - (1:ℂ).re)/2) 0)
        * Real.log (|(1:ℂ).im| + 3) + 200000 / ‖(1:ℂ) - 1‖ := by
      simp only [Complex.one_im, Complex.one_re, abs_zero, zero_add]
      have hmax : max ((1 - (1:ℝ))/2) 0 = 0 := by norm_num
      rw [hmax, Real.rpow_zero, sub_self, norm_zero, div_zero, add_zero, mul_one]
      have hlog : (1:ℝ) ≤ Real.log 3 := by
        rw [Real.le_log_iff_exp_le (by norm_num)]
        linarith [exp_one_le_three_m6]
      linarith
    linarith [hLHS, hRHS]
  ·
    have hd := norm_riemannZeta₀_le_convexity hσ1 hσ2
    have hs10 : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
    have hn0 : (0:ℝ) < ‖s - 1‖ := norm_pos_iff.mpr hs10
    calc ‖riemannZeta s‖ = ‖(s-1)⁻¹ + riemannZeta₀ s‖ := by
          rw [← riemannZeta_eq_inv_sub_add hs1]
      _ ≤ ‖(s-1)⁻¹‖ + ‖riemannZeta₀ s‖ := norm_add_le _ _
      _ = 1/‖s-1‖ + ‖riemannZeta₀ s‖ := by rw [norm_inv, one_div]
      _ ≤ 200000/‖s-1‖ + 200000 * (|s.im| + 2) ^ (max ((1 - s.re)/2) 0)
            * Real.log (|s.im| + 3) := by
          apply add_le_add _ hd
          gcongr
          norm_num
      _ = 200000 * (|s.im| + 2) ^ (max ((1 - s.re)/2) 0) * Real.log (|s.im| + 3)
            + 200000 / ‖s-1‖ := by ring
end ZetaConvexity
section Principal
variable {N : ℕ} [NeZero N]
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
theorem norm_LFunctionTrivChar_le_convexity {s : ℂ} (hs : s ≠ 1)
    (hσ1 : 1/200 ≤ s.re) (hσ2 : s.re ≤ 2) :
    ‖DirichletCharacter.LFunction (1 : DirichletCharacter ℂ N) s‖
      ≤ 200000 * 2 ^ N.primeFactors.card *
          (((N:ℝ) * (|s.im| + 2)) ^ (max ((1 - s.re)/2) 0)
              * Real.log ((N:ℝ) * (|s.im| + 3)) + 1 / ‖s - 1‖) := by
  have hN1 : (1:ℝ) ≤ (N:ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have habs : (0:ℝ) ≤ |s.im| := abs_nonneg _
  have hfac := DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta (N := N) hs
  have hLerw : DirichletCharacter.LFunction (1 : DirichletCharacter ℂ N) s
      = (∏ p ∈ N.primeFactors, (1 - (p:ℂ) ^ (-s))) * riemannZeta s := hfac
  rw [hLerw, norm_mul]
  have hprod : ‖∏ p ∈ N.primeFactors, (1 - (p:ℂ) ^ (-s))‖ ≤ 2 ^ N.primeFactors.card := by
    have hcongr : (∏ p ∈ N.primeFactors, (1 - (p:ℂ) ^ (-s)))
        = ∏ p ∈ N.primeFactors, (1 - (1:ℂ) * (p:ℂ) ^ (-s)) := by
      apply Finset.prod_congr rfl
      intro p _
      rw [one_mul]
    rw [hcongr]
    apply norm_prod_euler_factors_le (by linarith : (0:ℝ) ≤ s.re)
    intro p _
    rw [norm_one]
  have hmax0 : (0:ℝ) ≤ max ((1 - s.re)/2) 0 := le_max_right _ _
  have hDle : (|s.im| + 2) ^ (max ((1 - s.re)/2) 0)
      ≤ ((N:ℝ) * (|s.im| + 2)) ^ (max ((1 - s.re)/2) 0) := by
    apply Real.rpow_le_rpow (by linarith) _ hmax0
    nlinarith
  have hlogle : Real.log (|s.im| + 3) ≤ Real.log ((N:ℝ) * (|s.im| + 3)) := by
    apply Real.log_le_log (by linarith)
    nlinarith
  have hlog0 : (0:ℝ) ≤ Real.log (|s.im| + 3) := by
    apply Real.log_nonneg
    linarith
  have hDpow0 : (0:ℝ) ≤ (|s.im| + 2) ^ (max ((1 - s.re)/2) 0) :=
    Real.rpow_nonneg (by linarith) _
  have hζ : ‖riemannZeta s‖
      ≤ 200000 * (((N:ℝ) * (|s.im| + 2)) ^ (max ((1 - s.re)/2) 0)
          * Real.log ((N:ℝ) * (|s.im| + 3)) + 1 / ‖s - 1‖) := by
    have h := norm_riemannZeta_le_convexity hσ1 hσ2
    have hmono : 200000 * (|s.im| + 2) ^ (max ((1 - s.re)/2) 0) * Real.log (|s.im| + 3)
        ≤ 200000 * (((N:ℝ) * (|s.im| + 2)) ^ (max ((1 - s.re)/2) 0)
            * Real.log ((N:ℝ) * (|s.im| + 3))) := by
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply mul_le_mul hDle hlogle hlog0 (Real.rpow_nonneg (by nlinarith) _)
    have hpole : (200000:ℝ) / ‖s - 1‖ = 200000 * (1 / ‖s - 1‖) := by ring
    calc ‖riemannZeta s‖
        ≤ 200000 * (|s.im| + 2) ^ (max ((1 - s.re)/2) 0) * Real.log (|s.im| + 3)
          + 200000 / ‖s - 1‖ := h
      _ ≤ 200000 * (((N:ℝ) * (|s.im| + 2)) ^ (max ((1 - s.re)/2) 0)
            * Real.log ((N:ℝ) * (|s.im| + 3))) + 200000 * (1 / ‖s - 1‖) := by
          rw [← hpole]
          exact add_le_add hmono le_rfl
      _ = 200000 * (((N:ℝ) * (|s.im| + 2)) ^ (max ((1 - s.re)/2) 0)
            * Real.log ((N:ℝ) * (|s.im| + 3)) + 1 / ‖s - 1‖) := by ring
  have hRHS0 : (0:ℝ) ≤ ((N:ℝ) * (|s.im| + 2)) ^ (max ((1 - s.re)/2) 0)
      * Real.log ((N:ℝ) * (|s.im| + 3)) + 1 / ‖s - 1‖ := by
    apply add_nonneg
    · exact mul_nonneg (Real.rpow_nonneg (by nlinarith) _) (hlog0.trans hlogle)
    · positivity
  calc ‖∏ p ∈ N.primeFactors, (1 - (p:ℂ) ^ (-s))‖ * ‖riemannZeta s‖
      ≤ (2 ^ N.primeFactors.card : ℝ) *
          (200000 * (((N:ℝ) * (|s.im| + 2)) ^ (max ((1 - s.re)/2) 0)
              * Real.log ((N:ℝ) * (|s.im| + 3)) + 1 / ‖s - 1‖)) := by
        apply mul_le_mul hprod hζ (norm_nonneg _) (by positivity)
    _ = 200000 * 2 ^ N.primeFactors.card *
          (((N:ℝ) * (|s.im| + 2)) ^ (max ((1 - s.re)/2) 0)
              * Real.log ((N:ℝ) * (|s.im| + 3)) + 1 / ‖s - 1‖) := by ring
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
theorem norm_LFunction_le_convexity_all (χ : DirichletCharacter ℂ N) {s : ℂ}
    (h : χ ≠ 1 ∨ s ≠ 1) (hσ1 : 1/200 ≤ s.re) (hσ2 : s.re ≤ 2) :
    ‖DirichletCharacter.LFunction χ s‖
      ≤ 200000 * 2 ^ N.primeFactors.card *
          (((N:ℝ) * (|s.im| + 2)) ^ (max ((1 - s.re)/2) 0)
              * Real.log ((N:ℝ) * (|s.im| + 3)) + 1 / ‖s - 1‖) := by
  rcases eq_or_ne χ 1 with rfl | hχ
  · exact norm_LFunctionTrivChar_le_convexity
      (h.resolve_left (fun h' => h' rfl)) hσ1 hσ2
  · have hnp := norm_LFunction_le_convexity_nonprincipal hχ hσ1 hσ2
    have hN1 : (1:ℝ) ≤ (N:ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
    have habs : (0:ℝ) ≤ |s.im| := abs_nonneg _
    have hpow0 : (0:ℝ) ≤ ((N:ℝ) * (|s.im| + 2)) ^ (max ((1 - s.re)/2) 0) :=
      Real.rpow_nonneg (by nlinarith) _
    have hlog0 : (0:ℝ) ≤ Real.log ((N:ℝ) * (|s.im| + 3)) := by
      apply Real.log_nonneg
      nlinarith
    have hpole0 : (0:ℝ) ≤ 1 / ‖s - 1‖ := by positivity
    have h2ω : (0:ℝ) ≤ (2:ℝ) ^ N.primeFactors.card := by positivity
    calc ‖DirichletCharacter.LFunction χ s‖
        ≤ 100000 * 2 ^ N.primeFactors.card
            * ((N:ℝ) * (|s.im| + 2)) ^ (max ((1 - s.re)/2) 0)
            * Real.log ((N:ℝ) * (|s.im| + 3)) := hnp
      _ ≤ 200000 * 2 ^ N.primeFactors.card *
            (((N:ℝ) * (|s.im| + 2)) ^ (max ((1 - s.re)/2) 0)
                * Real.log ((N:ℝ) * (|s.im| + 3)) + 1 / ‖s - 1‖) := by
          nlinarith [mul_nonneg (mul_nonneg h2ω hpow0) hlog0,
            mul_nonneg h2ω hpole0]
end Principal
end Carmichael
end
section
namespace Carmichael
open Complex MeasureTheory
open scoped Real
namespace DetectionShift
noncomputable def expNeg : ℝ → ℂ := fun x => ((Real.exp (-x) : ℝ) : ℂ)
lemma mellin_expNeg {s : ℂ} (hs : 0 < s.re) : mellin expNeg s = Complex.Gamma s := by
  have h : mellin expNeg s = Complex.GammaIntegral s :=
    (congrFun Complex.GammaIntegral_eq_mellin s).symm
  rw [h, Complex.Gamma_eq_integral hs]
lemma mellinConvergent_expNeg {c : ℝ} (hc : 0 < c) :
    MellinConvergent expNeg (c : ℂ) := by
  have h := Complex.GammaIntegral_convergent (s := (c : ℂ)) (by simpa using hc)
  refine h.congr_fun ?_ measurableSet_Ioi
  intro x hx
  simp only [expNeg, smul_eq_mul]
  ring
lemma continuous_Gamma_line' {c : ℝ} (hc : 0 < c) :
    Continuous (fun u : ℝ => Complex.Gamma ((c : ℂ) + (u : ℂ) * Complex.I)) := by
  refine continuous_iff_continuousAt.mpr fun u => ?_
  have hinner : Continuous (fun u : ℝ => ((c : ℂ) + (u : ℂ) * Complex.I)) := by fun_prop
  have hne : ∀ n : ℕ, ((c : ℂ) + (u : ℂ) * Complex.I) ≠ -n := by
    intro n hcontra
    have := congrArg Complex.re hcontra
    simp at this
    linarith [Nat.cast_nonneg (α := ℝ) n]
  exact ContinuousAt.comp (f := fun u : ℝ => ((c : ℂ) + (u : ℂ) * Complex.I))
    (Complex.differentiableAt_Gamma _ hne).continuousAt hinner.continuousAt
lemma integrable_Gamma_line {c : ℝ} (hc1 : 1/100 ≤ c) (hc2 : c ≤ 3) :
    Integrable (fun u : ℝ => Complex.Gamma ((c : ℂ) + (u : ℂ) * Complex.I)) := by
  have hc0 : (0 : ℝ) < c := by linarith
  have h1 : -(101/100 : ℝ) ≤ c := by linarith
  have h3 : (1:ℝ)/100 ≤ |c| := by rwa [abs_of_pos hc0]
  have h4 : (1:ℝ)/100 ≤ |c + 1| := by rw [abs_of_pos (by linarith)]; linarith
  refine Integrable.mono' (GammaStrip.integrable_norm_Gamma_line h1 hc2 h3 h4)
    (continuous_Gamma_line' hc0).aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall fun u => ?_
  have : (1 : ℝ) ≤ (1 + |u|) ^ 2 := by nlinarith [abs_nonneg u]
  nlinarith [norm_nonneg (Complex.Gamma ((c : ℂ) + (u : ℂ) * Complex.I))]
lemma verticalIntegrable_mellin_expNeg {c : ℝ} (hc1 : 1/100 ≤ c) (hc2 : c ≤ 3) :
    Complex.VerticalIntegrable (mellin expNeg) c := by
  have hc0 : (0 : ℝ) < c := by linarith
  refine (integrable_Gamma_line hc1 hc2).congr ?_
  refine Filter.Eventually.of_forall fun u => ?_
  refine (mellin_expNeg ?_).symm
  simp [hc0]
theorem integral_Gamma_cpow_line {c : ℝ} (hc1 : 1/100 ≤ c) (hc2 : c ≤ 3) {y : ℝ} (hy : 0 < y) :
    ∫ u : ℝ, (y : ℂ) ^ (-((c : ℂ) + (u : ℂ) * Complex.I))
        * Complex.Gamma ((c : ℂ) + (u : ℂ) * Complex.I)
      = ((2 * π : ℝ) : ℂ) * ((Real.exp (-y) : ℝ) : ℂ) := by
  have hc0 : (0 : ℝ) < c := by linarith
  have hcont : Continuous expNeg := by
    unfold expNeg
    fun_prop
  have hkey : mellinInv c (mellin expNeg) y = expNeg y :=
    mellinInv_mellin_eq c expNeg hy (mellinConvergent_expNeg hc0)
      (verticalIntegrable_mellin_expNeg hc1 hc2) hcont.continuousAt
  rw [mellinInv] at hkey
  have hrw : ∀ u : ℝ, (y : ℂ) ^ (-((c : ℂ) + (u : ℂ) * Complex.I))
      • mellin expNeg ((c : ℂ) + (u : ℂ) * Complex.I)
      = (y : ℂ) ^ (-((c : ℂ) + (u : ℂ) * Complex.I))
        * Complex.Gamma ((c : ℂ) + (u : ℂ) * Complex.I) := by
    intro u
    rw [smul_eq_mul, mellin_expNeg (by simp [hc0])]
  simp only [hrw] at hkey
  set J : ℂ := ∫ u : ℝ, (y : ℂ) ^ (-((c : ℂ) + (u : ℂ) * Complex.I))
      * Complex.Gamma ((c : ℂ) + (u : ℂ) * Complex.I) with hJ
  have hπ : (0 : ℝ) < 2 * π := by positivity
  have h2 : ((2 * π : ℝ) : ℂ) * (((1 : ℝ) / (2 * π) : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, show (2 * π) * (1 / (2 * π)) = 1 from by field_simp]
    norm_num
  calc J = (((2 * π : ℝ) : ℂ) * (((1 : ℝ) / (2 * π) : ℝ) : ℂ)) * J := by rw [h2, one_mul]
    _ = ((2 * π : ℝ) : ℂ) * ((((1 : ℝ) / (2 * π) : ℝ) : ℂ) * J) := by ring
    _ = ((2 * π : ℝ) : ℂ) * ((Real.exp (-y) : ℝ) : ℂ) := by
        have hsm : (((1 : ℝ) / (2 * π) : ℝ) : ℂ) * J = ((1 : ℝ) / (2 * π)) • J :=
          Complex.real_smul.symm
        rw [hsm, hkey]
        rfl
open Detector
noncomputable def eps2 : ℝ := 1/100
noncomputable def ectrInt {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    (z1 z2 X : ℝ) (r : ℕ) (ρ : ℂ) (c u : ℝ) : ℂ :=
  Complex.Gamma ((c : ℂ) + (u : ℂ) * Complex.I)
    * (X : ℂ) ^ ((c : ℂ) + (u : ℂ) * Complex.I)
    * DirichletCharacter.LFunction χ (ρ + ((c : ℂ) + (u : ℂ) * Complex.I))
    * Mr χ z1 z2 r (ρ + ((c : ℂ) + (u : ℂ) * Complex.I))
noncomputable def Ectr {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    (z1 z2 R X : ℝ) (ρ : ℂ) : ℂ :=
  (((1 / (2 * π) : ℝ)) : ℂ) * ∑ r ∈ Rset N R, ((r : ℂ))⁻¹ *
    ∫ u : ℝ, ectrInt χ z1 z2 X r ρ (eps2 - ρ.re) u
lemma one_le_P1 (N : ℕ) {R : ℝ} (hR : 1 ≤ R) : 1 ≤ P1 N R := by
  have h1 : (1 : ℕ) ∈ Rset N R := by
    refine mem_Rset.mpr ⟨⟨le_rfl, ?_⟩, squarefree_one, Nat.coprime_one_left N⟩
    exact Nat.le_floor (by exact_mod_cast hR)
  have := Finset.single_le_sum (f := fun r : ℕ => ((r : ℝ))⁻¹)
    (fun r _ => by positivity) h1
  simpa [P1] using this
lemma sum_inv_mul_cube_le (N : ℕ) {R : ℝ} (hR : 1 ≤ R) :
    ∑ r ∈ Rset N R, (r : ℝ)⁻¹ * (r : ℝ) ^ 3 ≤ R ^ 3 := by
  have hstep : ∀ r ∈ Rset N R, (r : ℝ)⁻¹ * (r : ℝ) ^ 3 ≤ R ^ 2 := by
    intro r hrs
    obtain ⟨⟨hr1, hrfloor⟩, -, -⟩ := mem_Rset.mp hrs
    have hrR : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
    have hrne : (r : ℝ) ≠ 0 := by linarith
    have hrleR : (r : ℝ) ≤ R := by
      calc (r : ℝ) ≤ (⌊R⌋₊ : ℝ) := by exact_mod_cast hrfloor
        _ ≤ R := Nat.floor_le (by linarith)
    have : (r : ℝ)⁻¹ * (r : ℝ) ^ 3 = (r : ℝ) ^ 2 := by field_simp
    rw [this]
    nlinarith
  calc ∑ r ∈ Rset N R, (r : ℝ)⁻¹ * (r : ℝ) ^ 3
      ≤ ∑ _r ∈ Rset N R, R ^ 2 := Finset.sum_le_sum hstep
    _ = ((Rset N R).card : ℝ) * R ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ R * R ^ 2 := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        calc ((Rset N R).card : ℝ) ≤ (⌊R⌋₊ : ℝ) := by exact_mod_cast card_Rset_le N R
          _ ≤ R := Nat.floor_le (by linarith)
    _ = R ^ 3 := by ring
lemma two_pow_card_primeFactors_le_Ctau_mul (Ct : ℝ) (hCt1 : 1 ≤ Ct) (hPW : ∀ m : ℕ, m ≠ 0 → (2 : ℝ) ^ m.primeFactors.card ≤ Ct * (m : ℝ) ^ ((1 : ℝ) / 800)) {N : ℕ} [NeZero N] {D : ℝ}
    (hND : (N : ℝ) ≤ D) :
    (2 : ℝ) ^ N.primeFactors.card ≤ Ct * D ^ (1/800 : ℝ) := by
  refine (hPW N (NeZero.ne N)).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (lt_of_lt_of_le one_pos hCt1).le
  exact Real.rpow_le_rpow (Nat.cast_nonneg _) hND (by norm_num)
lemma norm_LFunction_shifted_le (Ct : ℝ) (hCt1 : 1 ≤ Ct) (hPW : ∀ m : ℕ, m ≠ 0 → (2 : ℝ) ^ m.primeFactors.card ≤ Ct * (m : ℝ) ^ ((1 : ℝ) / 800)) {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    {D : ℝ} (hD1 : 1 < D) (hLD : 200 ≤ Real.log D)
    {ρ : ℂ} {c : ℝ} (hc : ρ.re + c = 1/100)
    (hDN : (N : ℝ) * (|ρ.im| + 2) ≤ D) (u : ℝ) :
    ‖DirichletCharacter.LFunction χ (ρ + ((c : ℂ) + (u : ℂ) * Complex.I))‖
      ≤ 600000 * Ct * D ^ (397/800 : ℝ) * Real.log D * (1 + |u|) ^ 2 := by
  have hD0 : (0 : ℝ) < D := by linarith
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by
    have := Nat.pos_of_ne_zero (NeZero.ne N)
    exact_mod_cast this
  set s : ℂ := ρ + ((c : ℂ) + (u : ℂ) * Complex.I) with hs
  have hsre : s.re = 1/100 := by
    simp only [hs, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      Complex.I_im, Complex.ofReal_im]
    linarith [hc]
  have hsim : s.im = ρ.im + u := by
    simp only [hs, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re,
      Complex.I_im, Complex.ofReal_re]
    ring
  have hs1 : s ≠ 1 := by
    intro h
    have := congrArg Complex.re h
    rw [hsre] at this
    norm_num at this
  have hconv := norm_LFunction_le_convexity_all χ (s := s) (Or.inr hs1)
    (by rw [hsre]; norm_num) (by rw [hsre]; norm_num)
  rw [hsre] at hconv
  have hmax : max ((1 - (1:ℝ)/100)/2) 0 = 99/200 := by
    rw [max_eq_left (by norm_num)]; norm_num
  rw [hmax] at hconv
  refine hconv.trans ?_
  have hu0 : (0 : ℝ) ≤ |u| := abs_nonneg u
  have hu1 : (1 : ℝ) ≤ 1 + |u| := by linarith
  have habs : |s.im| ≤ |ρ.im| + |u| := by rw [hsim]; exact abs_add_le _ _
  have hρ0 : (0 : ℝ) ≤ |ρ.im| := abs_nonneg _
  have hpole : 1 / ‖s - 1‖ ≤ 2 := by
    have h1 : (99/100 : ℝ) ≤ ‖s - 1‖ := by
      have := Complex.abs_re_le_norm (s - 1)
      rw [Complex.sub_re, hsre, Complex.one_re] at this
      rw [abs_of_neg (by norm_num)] at this
      linarith
    rw [div_le_iff₀ (by linarith)]
    linarith
  have hbase : (N : ℝ) * (|s.im| + 2) ≤ D * (1 + |u|) := by
    have h1 : (N : ℝ) * (|s.im| + 2) ≤ (N : ℝ) * ((|ρ.im| + 2) * (1 + |u|)) := by
      refine mul_le_mul_of_nonneg_left ?_ (by linarith)
      nlinarith
    calc (N : ℝ) * (|s.im| + 2) ≤ (N : ℝ) * ((|ρ.im| + 2) * (1 + |u|)) := h1
      _ = ((N : ℝ) * (|ρ.im| + 2)) * (1 + |u|) := by ring
      _ ≤ D * (1 + |u|) := by nlinarith
  have hbase0 : (0 : ℝ) ≤ (N : ℝ) * (|s.im| + 2) := by positivity
  have hpow : ((N : ℝ) * (|s.im| + 2)) ^ (99/200 : ℝ) ≤ D ^ (99/200 : ℝ) * (1 + |u|) := by
    calc ((N : ℝ) * (|s.im| + 2)) ^ (99/200 : ℝ) ≤ (D * (1 + |u|)) ^ (99/200 : ℝ) :=
          Real.rpow_le_rpow hbase0 hbase (by norm_num)
      _ = D ^ (99/200 : ℝ) * (1 + |u|) ^ (99/200 : ℝ) :=
          Real.mul_rpow hD0.le (by linarith)
      _ ≤ D ^ (99/200 : ℝ) * (1 + |u|) ^ (1 : ℝ) := by
          refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hD0.le _)
          exact Real.rpow_le_rpow_of_exponent_le hu1 (by norm_num)
      _ = D ^ (99/200 : ℝ) * (1 + |u|) := by rw [Real.rpow_one]
  have hND : (N : ℝ) ≤ D := by nlinarith
  have hlogbase : (N : ℝ) * (|s.im| + 3) ≤ 2 * D * (1 + |u|) := by
    have h1 : (N : ℝ) * (|s.im| + 3) = (N : ℝ) * (|s.im| + 2) + (N : ℝ) := by ring
    have h2 : (N : ℝ) ≤ D * (1 + |u|) := by nlinarith
    rw [h1]
    linarith [hbase]
  have hlog : Real.log ((N : ℝ) * (|s.im| + 3)) ≤ 2 * Real.log D * (1 + |u|) := by
    have hpos : (0 : ℝ) < (N : ℝ) * (|s.im| + 3) := by positivity
    have h1 : Real.log ((N : ℝ) * (|s.im| + 3)) ≤ Real.log (2 * D * (1 + |u|)) :=
      Real.log_le_log hpos hlogbase
    have h2 : Real.log (2 * D * (1 + |u|))
        = Real.log 2 + Real.log D + Real.log (1 + |u|) := by
      rw [Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by norm_num) (by positivity)]
    have h3 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (x := (2:ℝ)) (by norm_num)
      linarith
    have h4 : Real.log (1 + |u|) ≤ |u| := by
      have := Real.log_le_sub_one_of_pos (x := 1 + |u|) (by linarith)
      linarith
    have h5 : (1 : ℝ) ≤ Real.log D := by linarith
    nlinarith
  have hL0 : (0 : ℝ) ≤ Real.log ((N : ℝ) * (|s.im| + 3)) := by
    refine Real.log_nonneg ?_
    nlinarith
  have hAnn : (0 : ℝ) ≤ D ^ (99/200 : ℝ) := Real.rpow_nonneg hD0.le _
  have hA1 : (1 : ℝ) ≤ D ^ (99/200 : ℝ) := by
    calc (1 : ℝ) = D ^ (0 : ℝ) := (Real.rpow_zero D).symm
      _ ≤ D ^ (99/200 : ℝ) := Real.rpow_le_rpow_of_exponent_le hD1.le (by norm_num)
  have hlognn : (0 : ℝ) ≤ Real.log D := by linarith
  have hsq1 : (1 : ℝ) ≤ (1 + |u|) ^ 2 := by nlinarith
  have hmain : ((N : ℝ) * (|s.im| + 2)) ^ (99/200 : ℝ) * Real.log ((N : ℝ) * (|s.im| + 3))
      ≤ 2 * D ^ (99/200 : ℝ) * Real.log D * (1 + |u|) ^ 2 := by
    calc ((N : ℝ) * (|s.im| + 2)) ^ (99/200 : ℝ) * Real.log ((N : ℝ) * (|s.im| + 3))
        ≤ (D ^ (99/200 : ℝ) * (1 + |u|)) * (2 * Real.log D * (1 + |u|)) :=
          mul_le_mul hpow hlog hL0 (by positivity)
      _ = 2 * D ^ (99/200 : ℝ) * Real.log D * (1 + |u|) ^ 2 := by ring
  have hinner : ((N : ℝ) * (|s.im| + 2)) ^ (99/200 : ℝ) * Real.log ((N : ℝ) * (|s.im| + 3))
      + 1 / ‖s - 1‖ ≤ 3 * D ^ (99/200 : ℝ) * Real.log D * (1 + |u|) ^ 2 := by
    have h2 : (2 : ℝ) ≤ D ^ (99/200 : ℝ) * Real.log D * (1 + |u|) ^ 2 := by
      have : (200 : ℝ) ≤ D ^ (99/200 : ℝ) * Real.log D * (1 + |u|) ^ 2 := by
        calc (200 : ℝ) = 1 * 200 * 1 := by norm_num
          _ ≤ D ^ (99/200 : ℝ) * Real.log D * (1 + |u|) ^ 2 := by gcongr
      linarith
    linarith
  have hω : (2 : ℝ) ^ N.primeFactors.card ≤ Ct * D ^ (1/800 : ℝ) :=
    two_pow_card_primeFactors_le_Ctau_mul (Ct := Ct) (hCt1 := hCt1) (hPW := hPW) hND
  have hin0 : (0 : ℝ) ≤ ((N : ℝ) * (|s.im| + 2)) ^ (99/200 : ℝ)
      * Real.log ((N : ℝ) * (|s.im| + 3)) + 1 / ‖s - 1‖ := by positivity
  have hexp : D ^ (1/800 : ℝ) * D ^ (99/200 : ℝ) = D ^ (397/800 : ℝ) := by
    rw [← Real.rpow_add hD0]; norm_num
  calc 200000 * (2 : ℝ) ^ N.primeFactors.card
        * (((N : ℝ) * (|s.im| + 2)) ^ (99/200 : ℝ) * Real.log ((N : ℝ) * (|s.im| + 3))
          + 1 / ‖s - 1‖)
      ≤ 200000 * (Ct * D ^ (1/800 : ℝ))
        * (3 * D ^ (99/200 : ℝ) * Real.log D * (1 + |u|) ^ 2) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left hω (by norm_num)) hinner hin0 ?_
        have := (lt_of_lt_of_le one_pos hCt1)
        positivity
    _ = 600000 * Ct * (D ^ (1/800 : ℝ) * D ^ (99/200 : ℝ)) * Real.log D * (1 + |u|) ^ 2 := by
        ring
    _ = 600000 * Ct * D ^ (397/800 : ℝ) * Real.log D * (1 + |u|) ^ 2 := by rw [hexp]
lemma norm_ectrInt_le (Ct : ℝ) (hCt1 : 1 ≤ Ct) (hPW : ∀ m : ℕ, m ≠ 0 → (2 : ℝ) ^ m.primeFactors.card ≤ Ct * (m : ℝ) ^ ((1 : ℝ) / 800)) {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    {D : ℝ} (hD1 : 1 < D) (hLD : 200 ≤ Real.log D)
    {ρ : ℂ} {c : ℝ} (hc : ρ.re + c = 1/100)
    (hDN : (N : ℝ) * (|ρ.im| + 2) ≤ D) {r : ℕ} (hr : Squarefree r) (u : ℝ) :
    ‖ectrInt χ (z1par D) (z2par D) (Xpar D) r ρ c u‖
      ≤ (Xpar D ^ c * (600000 * Ct * D ^ (397/800 : ℝ) * Real.log D)
          * (z2par D * (r : ℝ) ^ 3))
        * (‖Complex.Gamma ((c : ℂ) + (u : ℂ) * Complex.I)‖ * (1 + |u|) ^ 2) := by
  have hD0 : (0 : ℝ) < D := by linarith
  have hX0 : (0 : ℝ) < Xpar D := Real.rpow_pos_of_pos hD0 _
  have hz10 : (0 : ℝ) < z1par D := Real.rpow_pos_of_pos hD0 _
  have hz12 : z1par D < z2par D := by
    rw [z1par, z2par]
    exact Real.rpow_lt_rpow_left_iff hD1 |>.mpr (by norm_num)
  have hz20 : (0 : ℝ) < z2par D := Real.rpow_pos_of_pos hD0 _
  have hre : (ρ + ((c : ℂ) + (u : ℂ) * Complex.I)).re = 1/100 := by
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      Complex.I_im, Complex.ofReal_im]
    linarith [hc]
  have hXn : ‖(Xpar D : ℂ) ^ ((c : ℂ) + (u : ℂ) * Complex.I)‖ = Xpar D ^ c := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hX0]
    congr 1
    simp
  have hLn := norm_LFunction_shifted_le (Ct := Ct) (hCt1 := hCt1) (hPW := hPW) χ hD1 hLD hc hDN u
  have hMn : ‖Mr χ (z1par D) (z2par D) r (ρ + ((c : ℂ) + (u : ℂ) * Complex.I))‖
      ≤ z2par D * (r : ℝ) ^ 3 :=
    norm_Mr_le hr hz10 hz12 χ (by rw [hre]; norm_num)
  rw [ectrInt, norm_mul, norm_mul, norm_mul, hXn]
  have hCt := (lt_of_lt_of_le one_pos hCt1)
  have hA0 : (0 : ℝ) ≤ 600000 * Ct * D ^ (397/800 : ℝ) * Real.log D := by
    have : (0 : ℝ) ≤ Real.log D := by linarith
    have h2 : (0 : ℝ) ≤ D ^ (397/800 : ℝ) := Real.rpow_nonneg hD0.le _
    positivity
  have hXc0 : (0 : ℝ) ≤ Xpar D ^ c := Real.rpow_nonneg hX0.le _
  have hM0 : (0 : ℝ) ≤ z2par D * (r : ℝ) ^ 3 := by positivity
  have hG0 : (0 : ℝ) ≤ ‖Complex.Gamma ((c : ℂ) + (u : ℂ) * Complex.I)‖ := norm_nonneg _
  calc ‖Complex.Gamma ((c : ℂ) + (u : ℂ) * Complex.I)‖ * Xpar D ^ c
        * ‖DirichletCharacter.LFunction χ (ρ + ((c : ℂ) + (u : ℂ) * Complex.I))‖
        * ‖Mr χ (z1par D) (z2par D) r (ρ + ((c : ℂ) + (u : ℂ) * Complex.I))‖
      ≤ ‖Complex.Gamma ((c : ℂ) + (u : ℂ) * Complex.I)‖ * Xpar D ^ c
        * (600000 * Ct * D ^ (397/800 : ℝ) * Real.log D * (1 + |u|) ^ 2)
        * (z2par D * (r : ℝ) ^ 3) := by
        have hstep : ‖Complex.Gamma ((c : ℂ) + (u : ℂ) * Complex.I)‖ * Xpar D ^ c
            * ‖DirichletCharacter.LFunction χ (ρ + ((c : ℂ) + (u : ℂ) * Complex.I))‖
            ≤ ‖Complex.Gamma ((c : ℂ) + (u : ℂ) * Complex.I)‖ * Xpar D ^ c
              * (600000 * Ct * D ^ (397/800 : ℝ) * Real.log D * (1 + |u|) ^ 2) :=
          mul_le_mul_of_nonneg_left hLn (by positivity)
        exact mul_le_mul hstep hMn (norm_nonneg _) (by positivity)
    _ = (Xpar D ^ c * (600000 * Ct * D ^ (397/800 : ℝ) * Real.log D)
          * (z2par D * (r : ℝ) ^ 3))
        * (‖Complex.Gamma ((c : ℂ) + (u : ℂ) * Complex.I)‖ * (1 + |u|) ^ 2) := by ring
lemma norm_integral_ectrInt_le (Ct : ℝ) (hCt1 : 1 ≤ Ct) (hPW : ∀ m : ℕ, m ≠ 0 → (2 : ℝ) ^ m.primeFactors.card ≤ Ct * (m : ℝ) ^ ((1 : ℝ) / 800)) {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    {D : ℝ} (hD1 : 1 < D) (hLD : 200 ≤ Real.log D)
    {ρ : ℂ} {c : ℝ} (hc : ρ.re + c = 1/100)
    (hc1 : -(99/100 : ℝ) ≤ c) (hc2 : c ≤ -(98/100 : ℝ))
    (hDN : (N : ℝ) * (|ρ.im| + 2) ≤ D) {r : ℕ} (hr : Squarefree r) :
    ‖∫ u : ℝ, ectrInt χ (z1par D) (z2par D) (Xpar D) r ρ c u‖
      ≤ (Xpar D ^ c * (600000 * Ct * D ^ (397/800 : ℝ) * Real.log D) * z2par D
          * (6432 * GammaStrip.CGamma)) * (r : ℝ) ^ 3 := by
  have hD0 : (0 : ℝ) < D := by linarith
  have h1 : -(101/100 : ℝ) ≤ c := by linarith
  have h2 : c ≤ 3 := by linarith
  have h3 : (1:ℝ)/100 ≤ |c| := by rw [abs_of_nonpos (by linarith)]; linarith
  have h4 : (1:ℝ)/100 ≤ |c + 1| := by rw [abs_of_nonneg (by linarith)]; linarith
  have hGint := GammaStrip.integrable_norm_Gamma_line h1 h2 h3 h4
  have hGle := GammaStrip.integral_norm_Gamma_line_le h1 h2 h3 h4
  set K : ℝ := Xpar D ^ c * (600000 * Ct * D ^ (397/800 : ℝ) * Real.log D)
      * (z2par D * (r : ℝ) ^ 3) with hKdef
  have hCt := (lt_of_lt_of_le one_pos hCt1)
  have hK0 : (0 : ℝ) ≤ K := by
    have hXc0 : (0 : ℝ) ≤ Xpar D ^ c := Real.rpow_nonneg (Real.rpow_pos_of_pos hD0 _).le _
    have hA0 : (0 : ℝ) ≤ 600000 * Ct * D ^ (397/800 : ℝ) * Real.log D := by
      have hl : (0 : ℝ) ≤ Real.log D := by linarith
      have h2' : (0 : ℝ) ≤ D ^ (397/800 : ℝ) := Real.rpow_nonneg hD0.le _
      positivity
    have hz0 : (0 : ℝ) ≤ z2par D * (r : ℝ) ^ 3 := by
      have : (0 : ℝ) ≤ z2par D := (Real.rpow_pos_of_pos hD0 _).le
      positivity
    rw [hKdef]; positivity
  calc ‖∫ u : ℝ, ectrInt χ (z1par D) (z2par D) (Xpar D) r ρ c u‖
      ≤ ∫ u : ℝ, ‖ectrInt χ (z1par D) (z2par D) (Xpar D) r ρ c u‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ u : ℝ, K * (‖Complex.Gamma ((c : ℂ) + (u : ℂ) * Complex.I)‖ * (1 + |u|) ^ 2) := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun u => norm_nonneg _)
          (hGint.const_mul K) (Filter.Eventually.of_forall fun u => ?_)
        exact norm_ectrInt_le (Ct := Ct) (hCt1 := hCt1) (hPW := hPW) χ hD1 hLD hc hDN hr u
    _ = K * ∫ u : ℝ, ‖Complex.Gamma ((c : ℂ) + (u : ℂ) * Complex.I)‖ * (1 + |u|) ^ 2 :=
        integral_const_mul _ _
    _ ≤ K * (6432 * GammaStrip.CGamma) := mul_le_mul_of_nonneg_left hGle hK0
    _ = (Xpar D ^ c * (600000 * Ct * D ^ (397/800 : ℝ) * Real.log D) * z2par D
          * (6432 * GammaStrip.CGamma)) * (r : ℝ) ^ 3 := by rw [hKdef]; ring
theorem norm_Ectr_le (Ct : ℝ) (hCt1 : 1 ≤ Ct) (hPW : ∀ m : ℕ, m ≠ 0 → (2 : ℝ) ^ m.primeFactors.card ≤ Ct * (m : ℝ) ^ ((1 : ℝ) / 800)) {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    {D : ℝ} (hD1 : 1 < D) (hLD : 200 ≤ Real.log D)
    {ρ : ℂ} (hβ : 99/100 ≤ ρ.re) (hβ1 : ρ.re ≤ 1)
    (hDN : (N : ℝ) * (|ρ.im| + 2) ≤ D)
    (hT1 : 2 * 10 ^ 14 * Ct * Real.log D ≤ D ^ (79/4000 : ℝ)) :
    ‖Ectr χ (z1par D) (z2par D) (Rpar D) (Xpar D) ρ‖ ≤ P1 N (Rpar D) / 8 := by
  have hD0 : (0 : ℝ) < D := by linarith
  have hlog0 : (0 : ℝ) ≤ Real.log D := by linarith
  have hCt := (lt_of_lt_of_le one_pos hCt1)
  set c : ℝ := eps2 - ρ.re with hcdef
  have hc : ρ.re + c = 1/100 := by rw [hcdef, eps2]; ring
  have hc1 : -(99/100 : ℝ) ≤ c := by rw [hcdef, eps2]; linarith
  have hc2 : c ≤ -(98/100 : ℝ) := by rw [hcdef, eps2]; linarith
  have hR1 : (1 : ℝ) ≤ Rpar D := by
    rw [Rpar]
    calc (1 : ℝ) = D ^ (0 : ℝ) := (Real.rpow_zero D).symm
      _ ≤ D ^ (1/100 : ℝ) := Real.rpow_le_rpow_of_exponent_le hD1.le (by norm_num)
  set Kmain : ℝ := Xpar D ^ c * (600000 * Ct * D ^ (397/800 : ℝ) * Real.log D) * z2par D
      * (6432 * GammaStrip.CGamma) with hKmain
  have hXc0 : (0 : ℝ) ≤ Xpar D ^ c := Real.rpow_nonneg (Real.rpow_pos_of_pos hD0 _).le _
  have hz20 : (0 : ℝ) ≤ z2par D := (Real.rpow_pos_of_pos hD0 _).le
  have hA0 : (0 : ℝ) ≤ 600000 * Ct * D ^ (397/800 : ℝ) * Real.log D := by
    have h2' : (0 : ℝ) ≤ D ^ (397/800 : ℝ) := Real.rpow_nonneg hD0.le _
    positivity
  have hCG0 : (0 : ℝ) ≤ 6432 * GammaStrip.CGamma := by
    rw [GammaStrip.CGamma_def]; norm_num
  have hKmain0 : (0 : ℝ) ≤ Kmain := by rw [hKmain]; positivity
  have hsum : ∑ r ∈ Rset N (Rpar D), (r : ℝ)⁻¹
      * ‖∫ u : ℝ, ectrInt χ (z1par D) (z2par D) (Xpar D) r ρ c u‖
      ≤ Kmain * Rpar D ^ 3 := by
    have hstep : ∀ r ∈ Rset N (Rpar D), (r : ℝ)⁻¹
        * ‖∫ u : ℝ, ectrInt χ (z1par D) (z2par D) (Xpar D) r ρ c u‖
        ≤ (r : ℝ)⁻¹ * (Kmain * (r : ℝ) ^ 3) := by
      intro r hrs
      obtain ⟨-, hrsf, -⟩ := mem_Rset.mp hrs
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact norm_integral_ectrInt_le (Ct := Ct) (hCt1 := hCt1) (hPW := hPW) χ hD1 hLD hc hc1 hc2 hDN hrsf
    refine (Finset.sum_le_sum hstep).trans ?_
    have hfac : ∑ r ∈ Rset N (Rpar D), (r : ℝ)⁻¹ * (Kmain * (r : ℝ) ^ 3)
        = Kmain * ∑ r ∈ Rset N (Rpar D), (r : ℝ)⁻¹ * (r : ℝ) ^ 3 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun r _ => by ring
    rw [hfac]
    exact mul_le_mul_of_nonneg_left (sum_inv_mul_cube_le N hR1) hKmain0
  have hEnorm : ‖Ectr χ (z1par D) (z2par D) (Rpar D) (Xpar D) ρ‖ ≤ Kmain * Rpar D ^ 3 := by
    have hπ : (0 : ℝ) < 2 * π := by positivity
    have h2π : (1 : ℝ) / (2 * π) ≤ 1 := by
      rw [div_le_one hπ]
      nlinarith [Real.pi_gt_three]
    have hsplit : ‖Ectr χ (z1par D) (z2par D) (Rpar D) (Xpar D) ρ‖
        = (1 / (2 * π)) * ‖∑ r ∈ Rset N (Rpar D), ((r : ℂ))⁻¹ *
            ∫ u : ℝ, ectrInt χ (z1par D) (z2par D) (Xpar D) r ρ c u‖ := by
      rw [Ectr, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by positivity)]
    rw [hsplit]
    have hnrm : ‖∑ r ∈ Rset N (Rpar D), ((r : ℂ))⁻¹ *
        ∫ u : ℝ, ectrInt χ (z1par D) (z2par D) (Xpar D) r ρ c u‖
        ≤ ∑ r ∈ Rset N (Rpar D), (r : ℝ)⁻¹
          * ‖∫ u : ℝ, ectrInt χ (z1par D) (z2par D) (Xpar D) r ρ c u‖ := by
      refine (norm_sum_le _ _).trans (le_of_eq ?_)
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [norm_mul, norm_inv, Complex.norm_natCast]
    have hRR : (0 : ℝ) ≤ Kmain * Rpar D ^ 3 := by positivity
    calc (1 / (2 * π)) * ‖∑ r ∈ Rset N (Rpar D), ((r : ℂ))⁻¹ *
            ∫ u : ℝ, ectrInt χ (z1par D) (z2par D) (Xpar D) r ρ c u‖
        ≤ (1 / (2 * π)) * (Kmain * Rpar D ^ 3) :=
          mul_le_mul_of_nonneg_left (hnrm.trans hsum) (by positivity)
      _ ≤ 1 * (Kmain * Rpar D ^ 3) := mul_le_mul_of_nonneg_right h2π hRR
      _ = Kmain * Rpar D ^ 3 := one_mul _
  refine hEnorm.trans ?_
  have hXc : Xpar D ^ c ≤ D ^ (-147/125 : ℝ) := by
    rw [Xpar, ← Real.rpow_mul hD0.le]
    exact Real.rpow_le_rpow_of_exponent_le hD1.le (by linarith)
  have hR3 : Rpar D ^ 3 = D ^ (3/100 : ℝ) := by
    rw [Rpar, ← Real.rpow_natCast (D ^ (1/100 : ℝ)) 3, ← Real.rpow_mul hD0.le]
    norm_num
  have hz2e : z2par D = D ^ (63/100 : ℝ) := rfl
  have hprod : D ^ (-147/125 : ℝ) * D ^ (397/800 : ℝ) * D ^ (63/100 : ℝ) * D ^ (3/100 : ℝ)
      = D ^ (-79/4000 : ℝ) := by
    rw [← Real.rpow_add hD0, ← Real.rpow_add hD0, ← Real.rpow_add hD0]
    norm_num
  have hnn : (0 : ℝ) ≤ (600000 * Ct * D ^ (397/800 : ℝ) * Real.log D) * D ^ (63/100 : ℝ)
      * (6432 * GammaStrip.CGamma) * D ^ (3/100 : ℝ) := by
    have : (0 : ℝ) ≤ D ^ (63/100 : ℝ) := Real.rpow_nonneg hD0.le _
    have h3 : (0 : ℝ) ≤ D ^ (3/100 : ℝ) := Real.rpow_nonneg hD0.le _
    positivity
  have hstep1 : Kmain * Rpar D ^ 3
      = Xpar D ^ c * ((600000 * Ct * D ^ (397/800 : ℝ) * Real.log D) * D ^ (63/100 : ℝ)
          * (6432 * GammaStrip.CGamma) * D ^ (3/100 : ℝ)) := by
    rw [hKmain, hR3, hz2e]; ring
  have hstep2 : Kmain * Rpar D ^ 3
      ≤ D ^ (-147/125 : ℝ) * ((600000 * Ct * D ^ (397/800 : ℝ) * Real.log D)
          * D ^ (63/100 : ℝ) * (6432 * GammaStrip.CGamma) * D ^ (3/100 : ℝ)) := by
    rw [hstep1]
    exact mul_le_mul_of_nonneg_right hXc hnn
  have hstep3 : D ^ (-147/125 : ℝ) * ((600000 * Ct * D ^ (397/800 : ℝ) * Real.log D)
        * D ^ (63/100 : ℝ) * (6432 * GammaStrip.CGamma) * D ^ (3/100 : ℝ))
      = 20006092800000 * Ct * Real.log D * D ^ (-79/4000 : ℝ) := by
    rw [GammaStrip.CGamma_def, ← hprod]; ring
  refine hstep2.trans (le_of_eq hstep3 |>.trans ?_)
  have hQ0 : (0 : ℝ) < D ^ (79/4000 : ℝ) := Real.rpow_pos_of_pos hD0 _
  have hneg : D ^ (-79/4000 : ℝ) = (D ^ (79/4000 : ℝ))⁻¹ := by
    rw [show (-79/4000 : ℝ) = -(79/4000 : ℝ) from by norm_num, Real.rpow_neg hD0.le]
  have hfin : 20006092800000 * Ct * Real.log D * D ^ (-79/4000 : ℝ) ≤ 1/8 := by
    rw [hneg]
    have hs : 20006092800000 * Ct * Real.log D ≤ (D ^ (79/4000 : ℝ)) / 8 := by
      nlinarith [hT1, hlog0, mul_nonneg hCt.le hlog0]
    calc 20006092800000 * Ct * Real.log D * (D ^ (79/4000 : ℝ))⁻¹
        ≤ ((D ^ (79/4000 : ℝ)) / 8) * (D ^ (79/4000 : ℝ))⁻¹ :=
          mul_le_mul_of_nonneg_right hs (by positivity)
      _ = 1/8 := by field_simp
  refine hfin.trans ?_
  have := one_le_P1 N hR1
  linarith
lemma differentiable_cpow_neg {a : ℕ} (ha : a ≠ 0) :
    Differentiable ℂ (fun s : ℂ => ((a : ℕ) : ℂ) ^ (-s)) := by
  have ha0 : ((a : ℕ) : ℂ) ≠ 0 := by exact_mod_cast ha
  exact fun s => (differentiableAt_id.neg).const_cpow (Or.inl ha0)
lemma differentiable_eulerT {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (t : ℕ) :
    Differentiable ℂ (fun s : ℂ => eulerT χ s t) := by
  unfold eulerT
  refine Differentiable.fun_finsetProd ?_
  intro p hp
  have hp0 : p ≠ 0 := (Nat.pos_of_mem_primeFactors hp).ne'
  exact (differentiable_const 1).add
    ((differentiable_const _).mul (differentiable_cpow_neg hp0))
lemma differentiable_Mr {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (z1 z2 : ℝ)
    (r : ℕ) : Differentiable ℂ (fun s : ℂ => Mr χ z1 z2 r s) := by
  unfold Mr
  refine Differentiable.fun_sum ?_
  intro δ hδ
  have hδ0 : δ ≠ 0 := by
    have := (Finset.mem_Icc.mp hδ).1
    omega
  exact (((differentiable_const _).mul (differentiable_cpow_neg hδ0)).mul
    (differentiable_eulerT χ _))
noncomputable def Hfun {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    (z1 z2 X : ℝ) (r : ℕ) (ρ : ℂ) (w : ℂ) : ℂ :=
  (X : ℂ) ^ w * DirichletCharacter.LFunction χ (ρ + w) * Mr χ z1 z2 r (ρ + w)
noncomputable def Ghat {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    (z1 z2 X : ℝ) (r : ℕ) (ρ : ℂ) (w : ℂ) : ℂ :=
  Complex.Gamma (w + 1) * dslope (Hfun χ z1 z2 X r ρ) 0 w
lemma differentiableAt_Hfun {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    {X : ℝ} (hX : 0 < X) (z1 z2 : ℝ) (r : ℕ) (ρ : ℂ) {w : ℂ} (hw : ρ + w ≠ 1 ∨ χ ≠ 1) :
    DifferentiableAt ℂ (Hfun χ z1 z2 X r ρ) w := by
  have hX0 : (X : ℂ) ≠ 0 := by exact_mod_cast hX.ne'
  have h1 : DifferentiableAt ℂ (fun w : ℂ => (X : ℂ) ^ w) w :=
    differentiableAt_id.const_cpow (Or.inl hX0)
  have h2 : DifferentiableAt ℂ (fun w : ℂ => DirichletCharacter.LFunction χ (ρ + w)) w :=
    (DirichletCharacter.differentiableAt_LFunction χ (ρ + w) hw).comp w
      ((differentiableAt_const ρ).add differentiableAt_id)
  have h3 : DifferentiableAt ℂ (fun w : ℂ => Mr χ z1 z2 r (ρ + w)) w :=
    ((differentiable_Mr χ z1 z2 r) (ρ + w)).comp w
      ((differentiableAt_const ρ).add differentiableAt_id)
  exact (h1.mul h2).mul h3
lemma differentiableAt_dslope_Hfun {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    {X : ℝ} (hX : 0 < X) (z1 z2 : ℝ) (r : ℕ) {ρ : ℂ} (hρ : ρ ≠ 1 ∨ χ ≠ 1)
    {w : ℂ} (hw : ρ + w ≠ 1 ∨ χ ≠ 1) :
    DifferentiableAt ℂ (dslope (Hfun χ z1 z2 X r ρ) 0) w := by
  rcases eq_or_ne w 0 with rfl | hw0
  · set s : Set ℂ := {v | ρ + v ≠ 1 ∨ χ ≠ 1} with hs
    have hopen : IsOpen s := by
      rcases eq_or_ne χ 1 with hχ | hχ
      · have heq : s = {v : ℂ | ρ + v ≠ 1} := by ext v; simp [hs, hχ]
        rw [heq]
        exact isOpen_ne_fun (continuous_const.add continuous_id) continuous_const
      · have : s = Set.univ := by ext v; simp [hs, hχ]
        rw [this]; exact isOpen_univ
    have hmem : s ∈ nhds (0 : ℂ) := hopen.mem_nhds (by simpa [hs] using hρ)
    have h := (Complex.differentiableOn_dslope (f := Hfun χ z1 z2 X r ρ) (s := s) (c := 0)
      hmem).mpr (fun v hv => (differentiableAt_Hfun χ hX z1 z2 r ρ hv).differentiableWithinAt)
    exact h.differentiableAt hmem
  · exact (differentiableAt_dslope_of_ne hw0).mpr (differentiableAt_Hfun χ hX z1 z2 r ρ hw)
lemma differentiableAt_Ghat {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    {X : ℝ} (hX : 0 < X) (z1 z2 : ℝ) (r : ℕ) {ρ : ℂ} (hρ : ρ ≠ 1 ∨ χ ≠ 1)
    {w : ℂ} (hw : -1 < w.re) (hw' : ρ + w ≠ 1 ∨ χ ≠ 1) :
    DifferentiableAt ℂ (Ghat χ z1 z2 X r ρ) w := by
  have hne : ∀ n : ℕ, w + 1 ≠ -n := by
    intro n hcontra
    have := congrArg Complex.re hcontra
    simp at this
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hΓ : DifferentiableAt ℂ (fun z : ℂ => Complex.Gamma (z + 1)) w :=
    (Complex.differentiableAt_Gamma _ hne).comp w (differentiableAt_id.add_const 1)
  exact hΓ.mul (differentiableAt_dslope_Hfun χ hX z1 z2 r hρ hw')
lemma Ghat_eq_of_ne {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (z1 z2 X : ℝ) (r : ℕ)
    {ρ : ℂ} (hρ : Hfun χ z1 z2 X r ρ 0 = 0) {w : ℂ} (hw : w ≠ 0) :
    Ghat χ z1 z2 X r ρ w = Complex.Gamma w * Hfun χ z1 z2 X r ρ w := by
  rw [Ghat, dslope_of_ne _ hw, slope_def_field, hρ, sub_zero, sub_zero,
    Complex.Gamma_add_one w hw]
  field_simp
lemma Hfun_zero_of_LFunction_eq_zero {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    (z1 z2 X : ℝ) (r : ℕ) {ρ : ℂ} (hρ : DirichletCharacter.LFunction χ ρ = 0) :
    Hfun χ z1 z2 X r ρ 0 = 0 := by
  rw [Hfun, add_zero, hρ]
  simp
lemma prod_one_sub_inv_eq_totient_div (N : ℕ) [NeZero N] :
    ∏ p ∈ N.primeFactors, (1 - (p : ℂ)⁻¹) = (N.totient : ℂ) / N := by
  have h := Nat.totient_eq_mul_prod_factors N
  have h' : ((N.totient : ℚ) : ℂ)
      = (((N : ℚ) * ∏ p ∈ N.primeFactors, (1 - (p : ℚ)⁻¹) : ℚ) : ℂ) := by rw [h]
  push_cast at h'
  have hN : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  rw [h']
  field_simp
lemma LFunctionTrivChar₁_of_ne (N : ℕ) [NeZero N] {s : ℂ} (hs : s ≠ 1) :
    DirichletCharacter.LFunctionTrivChar₁ N s
      = (s - 1) * DirichletCharacter.LFunction (1 : DirichletCharacter ℂ N) s := by
  simp only [DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne hs]
lemma LFunctionTrivChar₁_one (N : ℕ) [NeZero N] :
    DirichletCharacter.LFunctionTrivChar₁ N 1 = (N.totient : ℂ) / N := by
  simp only [DirichletCharacter.LFunctionTrivChar₁, Function.update_self]
  exact prod_one_sub_inv_eq_totient_div N
noncomputable def Hone (N : ℕ) [NeZero N] (z1 z2 X : ℝ) (r : ℕ) (ρ : ℂ) (w : ℂ) : ℂ :=
  (X : ℂ) ^ w * DirichletCharacter.LFunctionTrivChar₁ N (ρ + w)
    * Mr (1 : DirichletCharacter ℂ N) z1 z2 r (ρ + w)
noncomputable def Gone (N : ℕ) [NeZero N] (z1 z2 X : ℝ) (r : ℕ) (ρ : ℂ) (w : ℂ) : ℂ :=
  Complex.Gamma (w + 1) * dslope (Hone N z1 z2 X r ρ) 0 w
lemma differentiable_Hone (N : ℕ) [NeZero N] (z1 z2 : ℝ) {X : ℝ} (hX : 0 < X) (r : ℕ)
    (ρ : ℂ) : Differentiable ℂ (Hone N z1 z2 X r ρ) := by
  have hX0 : (X : ℂ) ≠ 0 := by exact_mod_cast hX.ne'
  have h1 : Differentiable ℂ (fun w : ℂ => (X : ℂ) ^ w) := fun w =>
    differentiableAt_id.const_cpow (Or.inl hX0)
  have h2 : Differentiable ℂ (fun w : ℂ => DirichletCharacter.LFunctionTrivChar₁ N (ρ + w)) :=
    (DirichletCharacter.differentiable_LFunctionTrivChar₁ N).comp
      ((differentiable_const ρ).add (differentiable_id (𝕜 := ℂ)))
  have h3 : Differentiable ℂ (fun w : ℂ => Mr (1 : DirichletCharacter ℂ N) z1 z2 r (ρ + w)) :=
    (differentiable_Mr _ z1 z2 r).comp ((differentiable_const ρ).add (differentiable_id (𝕜 := ℂ)))
  exact (h1.mul h2).mul h3
lemma Hone_eq_of_ne (N : ℕ) [NeZero N] (z1 z2 X : ℝ) (r : ℕ) (ρ : ℂ) {w : ℂ}
    (hw : ρ + w ≠ 1) :
    Hone N z1 z2 X r ρ w = (ρ + w - 1) * Hfun (1 : DirichletCharacter ℂ N) z1 z2 X r ρ w := by
  rw [Hone, Hfun, LFunctionTrivChar₁_of_ne N hw]; ring
lemma Hone_zero (N : ℕ) [NeZero N] (z1 z2 X : ℝ) (r : ℕ) {ρ : ℂ} (hρ : ρ ≠ 1)
    (hLρ : DirichletCharacter.LFunction (1 : DirichletCharacter ℂ N) ρ = 0) :
    Hone N z1 z2 X r ρ 0 = 0 := by
  rw [Hone, add_zero, LFunctionTrivChar₁_of_ne N hρ, hLρ]; simp
lemma Hone_at_pole (N : ℕ) [NeZero N] (z1 z2 X : ℝ) (r : ℕ) (ρ : ℂ) :
    Hone N z1 z2 X r ρ (1 - ρ)
      = (X : ℂ) ^ ((1 : ℂ) - ρ) * ((N.totient : ℂ) / N)
          * Mr (1 : DirichletCharacter ℂ N) z1 z2 r 1 := by
  rw [Hone, show ρ + (1 - ρ) = 1 from by ring, LFunctionTrivChar₁_one]
lemma differentiableAt_Gone (N : ℕ) [NeZero N] (z1 z2 : ℝ) {X : ℝ} (hX : 0 < X) (r : ℕ)
    (ρ : ℂ) {w : ℂ} (hw : -1 < w.re) : DifferentiableAt ℂ (Gone N z1 z2 X r ρ) w := by
  have hne : ∀ n : ℕ, w + 1 ≠ -n := by
    intro n hcontra
    have := congrArg Complex.re hcontra
    simp at this
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hΓ : DifferentiableAt ℂ (fun z : ℂ => Complex.Gamma (z + 1)) w :=
    (Complex.differentiableAt_Gamma _ hne).comp w (differentiableAt_id.add_const 1)
  have hd : Differentiable ℂ (dslope (Hone N z1 z2 X r ρ) 0) := by
    have h := (Complex.differentiableOn_dslope (f := Hone N z1 z2 X r ρ)
      (s := (Set.univ : Set ℂ)) (c := 0) Filter.univ_mem).mpr
        (differentiable_Hone N z1 z2 hX r ρ).differentiableOn
    intro v
    exact h.differentiableAt Filter.univ_mem
  exact hΓ.mul (hd w)
lemma Gone_eq_of_ne (N : ℕ) [NeZero N] (z1 z2 X : ℝ) (r : ℕ) {ρ : ℂ}
    (hH0 : Hone N z1 z2 X r ρ 0 = 0) {w : ℂ} (hw : w ≠ 0) :
    Gone N z1 z2 X r ρ w = Complex.Gamma w * Hone N z1 z2 X r ρ w := by
  rw [Gone, dslope_of_ne _ hw, slope_def_field, hH0, sub_zero, sub_zero,
    Complex.Gamma_add_one w hw]
  field_simp
lemma ofReal_div_cpow {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (w : ℂ) :
    ((a / b : ℝ) : ℂ) ^ w = (a : ℂ) ^ w / (b : ℂ) ^ w := by
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast (div_pos ha hb).ne'),
    Complex.cpow_def_of_ne_zero (by exact_mod_cast ha.ne'),
    Complex.cpow_def_of_ne_zero (by exact_mod_cast hb.ne'), ← Complex.exp_sub]
  congr 1
  rw [← Complex.ofReal_log (div_pos ha hb).le, ← Complex.ofReal_log ha.le,
    ← Complex.ofReal_log hb.le, Real.log_div ha.ne' hb.ne']
  push_cast
  ring
lemma ectrInt_eq_Gamma_mul_Hfun {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    (z1 z2 X : ℝ) (r : ℕ) (ρ : ℂ) (c u : ℝ) :
    ectrInt χ z1 z2 X r ρ c u
      = Complex.Gamma ((c : ℂ) + (u : ℂ) * Complex.I)
        * Hfun χ z1 z2 X r ρ ((c : ℂ) + (u : ℂ) * Complex.I) := by
  rw [ectrInt, Hfun]; ring
noncomputable def Fterm {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    (z1 z2 X : ℝ) (r : ℕ) (ρ : ℂ) (n : ℕ) (u : ℝ) : ℂ :=
  ((bvA z1 z2 n * psi r n : ℝ) : ℂ) * χ n * (n : ℂ) ^ (-ρ)
    * (((n : ℝ) / X : ℝ) : ℂ) ^ (-((3 : ℂ) + (u : ℂ) * Complex.I))
    * Complex.Gamma ((3 : ℂ) + (u : ℂ) * Complex.I)
noncomputable def Sterm {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    (z1 z2 X : ℝ) (r : ℕ) (ρ : ℂ) (n : ℕ) : ℂ :=
  ((bvA z1 z2 n * psi r n : ℝ) : ℂ) * χ n
    * ((Real.exp (-(n : ℝ) / X) : ℝ) : ℂ) * (n : ℂ) ^ (-ρ)
lemma bvA_zero (z1 z2 : ℝ) : bvA z1 z2 0 = 0 := by simp [bvA]
lemma Fterm_zero {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    (z1 z2 X : ℝ) (r : ℕ) (ρ : ℂ) (u : ℝ) :
    Fterm χ z1 z2 X r ρ 0 u = 0 := by
  simp [Fterm, bvA_zero]
lemma Sterm_zero {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    (z1 z2 X : ℝ) (r : ℕ) (ρ : ℂ) :
    Sterm χ z1 z2 X r ρ 0 = 0 := by
  simp [Sterm, bvA_zero]
lemma norm_Fterm_le {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    {z1 z2 X : ℝ} (hz1 : 0 < z1) (hz12 : z1 < z2) (hX : 0 < X) {r : ℕ} (hr : r ≠ 0)
    {ρ : ℂ} (hβ : 0 ≤ ρ.re) (n : ℕ) (u : ℝ) :
    ‖Fterm χ z1 z2 X r ρ n u‖
      ≤ ((r : ℝ) * X ^ 3 * ((n : ℝ) ^ 2)⁻¹)
        * ‖Complex.Gamma ((3 : ℂ) + (u : ℂ) * Complex.I)‖ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [Fterm, bvA_zero]
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  rw [Fterm, norm_mul, norm_mul, norm_mul, norm_mul]
  have h1 : ‖((bvA z1 z2 n * psi r n : ℝ) : ℂ)‖ ≤ (n : ℝ) * r := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (abs_bvA_le hz1 hz12 n) (abs_psi_le hr n) (abs_nonneg _)
      (le_trans zero_le_one hn1)
  have h2 : ‖χ ((n : ℕ) : ZMod N)‖ ≤ 1 := χ.norm_le_one _
  have h3 : ‖((n : ℕ) : ℂ) ^ (-ρ)‖ ≤ 1 := by
    rw [Complex.norm_natCast_cpow_of_pos hn]
    exact Real.rpow_le_one_of_one_le_of_nonpos hn1 (by simp [hβ])
  have h4 : ‖(((n : ℝ) / X : ℝ) : ℂ) ^ (-((3 : ℂ) + (u : ℂ) * Complex.I))‖
      = X ^ 3 * ((n : ℝ) ^ 2)⁻¹ * (n : ℝ)⁻¹ := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (by positivity)]
    have hre : (-((3 : ℂ) + (u : ℂ) * Complex.I)).re = -3 := by simp
    rw [hre, Real.rpow_neg (by positivity), show (3 : ℝ) = ((3 : ℕ) : ℝ) from by norm_num,
      Real.rpow_natCast, div_pow]
    field_simp
  have hnn : (0 : ℝ) ≤ (n : ℝ) * r := by positivity
  calc ‖((bvA z1 z2 n * psi r n : ℝ) : ℂ)‖ * ‖χ ((n : ℕ) : ZMod N)‖
        * ‖((n : ℕ) : ℂ) ^ (-ρ)‖
        * ‖(((n : ℝ) / X : ℝ) : ℂ) ^ (-((3 : ℂ) + (u : ℂ) * Complex.I))‖
        * ‖Complex.Gamma ((3 : ℂ) + (u : ℂ) * Complex.I)‖
      ≤ ((n : ℝ) * r) * 1 * 1 * (X ^ 3 * ((n : ℝ) ^ 2)⁻¹ * (n : ℝ)⁻¹)
        * ‖Complex.Gamma ((3 : ℂ) + (u : ℂ) * Complex.I)‖ := by
        rw [h4]
        gcongr
    _ = ((r : ℝ) * X ^ 3 * ((n : ℝ) ^ 2)⁻¹)
        * ‖Complex.Gamma ((3 : ℂ) + (u : ℂ) * Complex.I)‖ := by
        have hne : (n : ℝ) ≠ 0 := hn0.ne'
        field_simp
lemma integral_Gamma_cpow_line_three {y : ℝ} (hy : 0 < y) :
    ∫ u : ℝ, (y : ℂ) ^ (-((3 : ℂ) + (u : ℂ) * Complex.I))
        * Complex.Gamma ((3 : ℂ) + (u : ℂ) * Complex.I)
      = ((2 * π : ℝ) : ℂ) * ((Real.exp (-y) : ℝ) : ℂ) := by
  have h := integral_Gamma_cpow_line (c := 3) (by norm_num) (by norm_num) hy
  simpa only [Complex.ofReal_ofNat] using h
lemma continuous_Fterm {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    (z1 z2 : ℝ) {X : ℝ} (hX : 0 < X) (r : ℕ) (ρ : ℂ) (n : ℕ) :
    Continuous (fun u : ℝ => Fterm χ z1 z2 X r ρ n u) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa [Fterm, bvA_zero] using continuous_const
  have hy : (0 : ℝ) < (n : ℝ) / X := by
    have : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    positivity
  have hyc : (((n : ℝ) / X : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
  have hG : Continuous (fun u : ℝ => Complex.Gamma ((3 : ℂ) + (u : ℂ) * Complex.I)) := by
    have := continuous_Gamma_line' (c := 3) (by norm_num)
    simpa using this
  have hc : Continuous (fun u : ℝ =>
      (((n : ℝ) / X : ℝ) : ℂ) ^ (-((3 : ℂ) + (u : ℂ) * Complex.I))) := by
    have hinner : Continuous (fun u : ℝ => -((3 : ℂ) + (u : ℂ) * Complex.I)) := by fun_prop
    exact hinner.const_cpow (Or.inl hyc)
  unfold Fterm
  exact (((continuous_const.mul continuous_const).mul continuous_const).mul hc).mul hG
lemma integrable_Fterm {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    {z1 z2 X : ℝ} (hz1 : 0 < z1) (hz12 : z1 < z2) (hX : 0 < X) {r : ℕ} (hr : r ≠ 0)
    {ρ : ℂ} (hβ : 0 ≤ ρ.re) (n : ℕ) :
    Integrable (fun u : ℝ => Fterm χ z1 z2 X r ρ n u) := by
  have hΓ : Integrable (fun u : ℝ => ‖Complex.Gamma ((3 : ℂ) + (u : ℂ) * Complex.I)‖) := by
    have := (integrable_Gamma_line (c := 3) (by norm_num) le_rfl).norm
    simpa using this
  refine Integrable.mono' (hΓ.const_mul ((r : ℝ) * X ^ 3 * ((n : ℝ) ^ 2)⁻¹))
    (continuous_Fterm χ z1 z2 hX r ρ n).aestronglyMeasurable
    (Filter.Eventually.of_forall fun u => ?_)
  exact norm_Fterm_le χ hz1 hz12 hX hr hβ n u
lemma integral_Fterm {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    (z1 z2 : ℝ) {X : ℝ} (hX : 0 < X) (r : ℕ) (ρ : ℂ) {n : ℕ} (hn : 0 < n) :
    ∫ u : ℝ, Fterm χ z1 z2 X r ρ n u
      = ((2 * π : ℝ) : ℂ) * Sterm χ z1 z2 X r ρ n := by
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hy : (0 : ℝ) < (n : ℝ) / X := by positivity
  set K : ℂ := ((bvA z1 z2 n * psi r n : ℝ) : ℂ) * χ n * (n : ℂ) ^ (-ρ) with hK
  have hrw : ∀ u : ℝ, Fterm χ z1 z2 X r ρ n u
      = K * ((((n : ℝ) / X : ℝ) : ℂ) ^ (-((3 : ℂ) + (u : ℂ) * Complex.I))
        * Complex.Gamma ((3 : ℂ) + (u : ℂ) * Complex.I)) := by
    intro u; rw [Fterm, hK]; ring
  simp only [hrw]
  rw [integral_const_mul, integral_Gamma_cpow_line_three hy]
  rw [hK, Sterm]
  have hexp : ((Real.exp (-((n : ℝ) / X)) : ℝ) : ℂ)
      = ((Real.exp (-(n : ℝ) / X) : ℝ) : ℂ) := by
    congr 2
    ring
  rw [hexp]
  ring
lemma Fterm_eq_term {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    (z1 z2 : ℝ) {X : ℝ} (hX : 0 < X) (r : ℕ) (ρ : ℂ) (u : ℝ) (n : ℕ) :
    Fterm χ z1 z2 X r ρ n u
      = (Complex.Gamma ((3 : ℂ) + (u : ℂ) * Complex.I)
          * (X : ℂ) ^ ((3 : ℂ) + (u : ℂ) * Complex.I))
        * LSeries.term (fun m => ((bvA z1 z2 m * psi r m : ℝ) : ℂ) * χ m)
            (ρ + ((3 : ℂ) + (u : ℂ) * Complex.I)) n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [Fterm_zero, LSeries.term_zero, mul_zero]
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hnc : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hXc : (X : ℂ) ≠ 0 := by exact_mod_cast hX.ne'
  have hpn : ∀ y : ℂ, (n : ℂ) ^ y ≠ 0 := fun y => by
    rw [Complex.cpow_def_of_ne_zero hnc]; exact Complex.exp_ne_zero _
  have hpX : ∀ y : ℂ, (X : ℂ) ^ y ≠ 0 := fun y => by
    rw [Complex.cpow_def_of_ne_zero hXc]; exact Complex.exp_ne_zero _
  have hsplit2 : (n : ℂ) ^ (ρ + ((3 : ℂ) + (u : ℂ) * Complex.I))
      = (n : ℂ) ^ ρ * (n : ℂ) ^ ((3 : ℂ) + (u : ℂ) * Complex.I) :=
    Complex.cpow_add _ _ hnc
  rw [LSeries.term_of_ne_zero (by omega : n ≠ 0), Fterm, ofReal_div_cpow hn0 hX,
    show (((n : ℕ) : ℝ) : ℂ) = ((n : ℕ) : ℂ) from by push_cast; ring,
    Complex.cpow_neg, Complex.cpow_neg, Complex.cpow_neg, hsplit2,
    div_eq_mul_inv, div_eq_mul_inv, inv_inv, mul_inv]
  ring
lemma tsum_Fterm {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    {z1 z2 X : ℝ} (hz1 : 0 < z1) (hz12 : z1 ≤ z2) (hX : 0 < X)
    {r : ℕ} (hr : Squarefree r) {ρ : ℂ} (hβ : 0 ≤ ρ.re) (u : ℝ) :
    ∑' n : ℕ, Fterm χ z1 z2 X r ρ n u = ectrInt χ z1 z2 X r ρ 3 u := by
  simp only [Fterm_eq_term χ z1 z2 hX r ρ u]
  rw [tsum_mul_left]
  have hs : 1 < (ρ + ((3 : ℂ) + (u : ℂ) * Complex.I)).re := by
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      Complex.I_im, Complex.ofReal_im]
    norm_num
    linarith
  have hL : ∑' n : ℕ, LSeries.term (fun m => ((bvA z1 z2 m * psi r m : ℝ) : ℂ) * χ m)
      (ρ + ((3 : ℂ) + (u : ℂ) * Complex.I)) n
      = χ.LFunction (ρ + ((3 : ℂ) + (u : ℂ) * Complex.I))
        * Mr χ z1 z2 r (ρ + ((3 : ℂ) + (u : ℂ) * Complex.I)) :=
    LSeries_bvA_psi_eq_LFunction_mul_Mr hr hz1 hz12 χ hs
  rw [hL, ectrInt]
  norm_num
  ring
theorem anchor_identity {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    {z1 z2 X : ℝ} (hz1 : 0 < z1) (hz12 : z1 < z2) (hX : 0 < X)
    {r : ℕ} (hr : Squarefree r) {ρ : ℂ} (hβ : 0 ≤ ρ.re) :
    ∑' n : ℕ, Sterm χ z1 z2 X r ρ n
      = (((1 / (2 * π) : ℝ)) : ℂ) * ∫ u : ℝ, ectrInt χ z1 z2 X r ρ 3 u := by
  have hr0 : r ≠ 0 := hr.ne_zero
  have hΓnorm : Integrable (fun u : ℝ => ‖Complex.Gamma ((3 : ℂ) + (u : ℂ) * Complex.I)‖) := by
    have := (integrable_Gamma_line (c := 3) (by norm_num) le_rfl).norm
    simpa using this
  set CG : ℝ := ∫ u : ℝ, ‖Complex.Gamma ((3 : ℂ) + (u : ℂ) * Complex.I)‖ with hCG
  have hCG0 : 0 ≤ CG := integral_nonneg fun u => norm_nonneg _
  have hbnd : ∀ n : ℕ, ∫ u : ℝ, ‖Fterm χ z1 z2 X r ρ n u‖
      ≤ ((r : ℝ) * X ^ 3 * ((n : ℝ) ^ 2)⁻¹) * CG := by
    intro n
    have hmaj : Integrable (fun u : ℝ => ((r : ℝ) * X ^ 3 * ((n : ℝ) ^ 2)⁻¹)
        * ‖Complex.Gamma ((3 : ℂ) + (u : ℂ) * Complex.I)‖) := hΓnorm.const_mul _
    calc ∫ u : ℝ, ‖Fterm χ z1 z2 X r ρ n u‖
        ≤ ∫ u : ℝ, ((r : ℝ) * X ^ 3 * ((n : ℝ) ^ 2)⁻¹)
            * ‖Complex.Gamma ((3 : ℂ) + (u : ℂ) * Complex.I)‖ :=
          integral_mono_of_nonneg (Filter.Eventually.of_forall fun u => norm_nonneg _) hmaj
            (Filter.Eventually.of_forall fun u => norm_Fterm_le χ hz1 hz12 hX hr0 hβ n u)
      _ = ((r : ℝ) * X ^ 3 * ((n : ℝ) ^ 2)⁻¹) * CG := integral_const_mul _ _
  have hsummable : Summable fun n : ℕ => ∫ u : ℝ, ‖Fterm χ z1 z2 X r ρ n u‖ := by
    refine Summable.of_nonneg_of_le
      (fun n => integral_nonneg fun u => norm_nonneg _) hbnd ?_
    have hb : Summable (fun n : ℕ => ((n : ℝ) ^ 2)⁻¹) := by
      simp
    have := (hb.mul_left ((r : ℝ) * X ^ 3)).mul_right CG
    refine this.congr fun n => ?_
    ring
  have hswap : ∑' n : ℕ, (∫ u : ℝ, Fterm χ z1 z2 X r ρ n u)
      = ∫ u : ℝ, ∑' n : ℕ, Fterm χ z1 z2 X r ρ n u :=
    integral_tsum_of_summable_integral_norm
      (fun n => integrable_Fterm χ hz1 hz12 hX hr0 hβ n) hsummable
  have hinner : ∀ u : ℝ, ∑' n : ℕ, Fterm χ z1 z2 X r ρ n u = ectrInt χ z1 z2 X r ρ 3 u :=
    fun u => tsum_Fterm χ hz1 hz12.le hX hr hβ u
  simp only [hinner] at hswap
  have hval : ∀ n : ℕ, (∫ u : ℝ, Fterm χ z1 z2 X r ρ n u)
      = ((2 * π : ℝ) : ℂ) * Sterm χ z1 z2 X r ρ n := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [Fterm_zero, Sterm_zero]
    · exact integral_Fterm χ z1 z2 hX r ρ hn
  simp only [hval, tsum_mul_left] at hswap
  have hπ : (0 : ℝ) < 2 * π := by positivity
  have hne : ((2 * π : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hπ.ne'
  rw [← hswap]
  rw [show (((1 / (2 * π) : ℝ)) : ℂ) = (((2 * π : ℝ) : ℂ))⁻¹ from by
    rw [Complex.ofReal_div, Complex.ofReal_one, one_div]]
  field_simp
lemma norm_LFunction_strip_le {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) {s : ℂ}
    (hs : 99/100 ≤ ‖s - 1‖) (h1 : 1/100 ≤ s.re) :
    ‖DirichletCharacter.LFunction χ s‖
      ≤ 600000 * 2 ^ N.primeFactors.card
        * (((N : ℝ) * (|s.im| + 2)) ^ (1/2 : ℝ) * Real.log ((N : ℝ) * (|s.im| + 3))) := by
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by
    have := Nat.pos_of_ne_zero (NeZero.ne N)
    exact_mod_cast this
  have ha : (0 : ℝ) ≤ |s.im| := abs_nonneg _
  have hb2 : (2 : ℝ) ≤ (N : ℝ) * (|s.im| + 2) := by nlinarith
  have hb3 : (3 : ℝ) ≤ (N : ℝ) * (|s.im| + 3) := by nlinarith
  have hlog1 : (1 : ℝ) ≤ Real.log ((N : ℝ) * (|s.im| + 3)) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have : Real.exp 1 ≤ 3 := Real.exp_one_lt_three.le
    linarith
  have hpow1 : (1 : ℝ) ≤ ((N : ℝ) * (|s.im| + 2)) ^ (1/2 : ℝ) := by
    calc (1 : ℝ) = (1 : ℝ) ^ (1/2 : ℝ) := (Real.one_rpow _).symm
      _ ≤ ((N : ℝ) * (|s.im| + 2)) ^ (1/2 : ℝ) :=
          Real.rpow_le_rpow zero_le_one (by linarith) (by norm_num)
  have hω1 : (1 : ℝ) ≤ (2 : ℝ) ^ N.primeFactors.card := one_le_pow₀ (by norm_num)
  have hP1 : (1 : ℝ) ≤ ((N : ℝ) * (|s.im| + 2)) ^ (1/2 : ℝ)
      * Real.log ((N : ℝ) * (|s.im| + 3)) := by nlinarith
  rcases le_or_gt s.re 2 with h | h
  · have hs1 : s ≠ 1 := by
      intro h; rw [h, sub_self, norm_zero] at hs; norm_num at hs
    refine (norm_LFunction_le_convexity_all χ (Or.inr hs1) (by linarith) h).trans ?_
    have hexp : max ((1 - s.re)/2) 0 ≤ (1/2 : ℝ) := by
      refine max_le ?_ (by norm_num)
      linarith
    have hmono : ((N : ℝ) * (|s.im| + 2)) ^ (max ((1 - s.re)/2) 0)
        ≤ ((N : ℝ) * (|s.im| + 2)) ^ (1/2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) hexp
    have hL0 : (0 : ℝ) ≤ Real.log ((N : ℝ) * (|s.im| + 3)) := by linarith
    have h0 : (0 : ℝ) ≤ ((N : ℝ) * (|s.im| + 2)) ^ (max ((1 - s.re)/2) 0) :=
      Real.rpow_nonneg (by linarith) _
    have hpole : 1 / ‖s - 1‖ ≤ 2 := by
      rw [div_le_iff₀ (by linarith)]
      linarith
    have hin : ((N : ℝ) * (|s.im| + 2)) ^ (max ((1 - s.re)/2) 0)
        * Real.log ((N : ℝ) * (|s.im| + 3)) + 1 / ‖s - 1‖
        ≤ 3 * (((N : ℝ) * (|s.im| + 2)) ^ (1/2 : ℝ) * Real.log ((N : ℝ) * (|s.im| + 3))) := by
      have := mul_le_mul_of_nonneg_right hmono hL0
      linarith
    calc 200000 * (2 : ℝ) ^ N.primeFactors.card
          * (((N : ℝ) * (|s.im| + 2)) ^ (max ((1 - s.re)/2) 0)
            * Real.log ((N : ℝ) * (|s.im| + 3)) + 1 / ‖s - 1‖)
        ≤ 200000 * (2 : ℝ) ^ N.primeFactors.card
          * (3 * (((N : ℝ) * (|s.im| + 2)) ^ (1/2 : ℝ)
            * Real.log ((N : ℝ) * (|s.im| + 3)))) :=
          mul_le_mul_of_nonneg_left hin (by positivity)
      _ = 600000 * 2 ^ N.primeFactors.card
          * (((N : ℝ) * (|s.im| + 2)) ^ (1/2 : ℝ) * Real.log ((N : ℝ) * (|s.im| + 3))) := by
          ring
  · refine (norm_LFunction_le_of_one_lt_re χ (by linarith)).trans ?_
    have h1' : (1 : ℝ) / (s.re - 1) ≤ 1 := by
      rw [div_le_one (by linarith)]
      linarith
    nlinarith
lemma norm_Hfun_le {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    {z1 z2 X : ℝ} (hz1 : 0 < z1) (hz12 : z1 < z2)
    (hX1 : 1 ≤ X) {r : ℕ} (hr : Squarefree r) {ρ : ℂ}
    {w : ℂ} (hw1 : eps2 - ρ.re ≤ w.re) (hw2 : w.re ≤ 3) (hw3 : 99/100 ≤ ‖ρ + w - 1‖) :
    ‖Hfun χ z1 z2 X r ρ w‖
      ≤ (X ^ 3 * (600000 * 2 ^ N.primeFactors.card * ((N : ℝ) * (|ρ.im| + 3)) ^ 2)
          * (z2 * (r : ℝ) ^ 3)) * (1 + |w.im|) ^ 2 := by
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by
    have := Nat.pos_of_ne_zero (NeZero.ne N)
    exact_mod_cast this
  have hX0 : (0 : ℝ) < X := by linarith
  have hv0 : (0 : ℝ) ≤ |w.im| := abs_nonneg _
  have hv1 : (1 : ℝ) ≤ 1 + |w.im| := by linarith
  have hγ0 : (0 : ℝ) ≤ |ρ.im| := abs_nonneg _
  set A0 : ℝ := (N : ℝ) * (|ρ.im| + 3) with hA0
  have hA3 : (3 : ℝ) ≤ A0 := by rw [hA0]; nlinarith
  have hA0' : (0 : ℝ) ≤ A0 := by linarith
  have hre : (ρ + w).re = ρ.re + w.re := by simp
  have him : (ρ + w).im = ρ.im + w.im := by simp
  have hlow : 1/100 ≤ (ρ + w).re := by rw [hre]; rw [eps2] at hw1; linarith
  have hXn : ‖(X : ℂ) ^ w‖ ≤ X ^ 3 := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hX0,
      show (X : ℝ) ^ (3 : ℕ) = X ^ ((3 : ℕ) : ℝ) from (Real.rpow_natCast X 3).symm]
    exact Real.rpow_le_rpow_of_exponent_le hX1 (by exact_mod_cast hw2)
  have hMn : ‖Mr χ z1 z2 r (ρ + w)‖ ≤ z2 * (r : ℝ) ^ 3 :=
    norm_Mr_le hr hz1 hz12 χ (by linarith)
  have habs : |(ρ + w).im| ≤ |ρ.im| + |w.im| := by rw [him]; exact abs_add_le _ _
  have hbase2 : (N : ℝ) * (|(ρ + w).im| + 2) ≤ A0 * (1 + |w.im|) := by
    have h1 : (N : ℝ) * (|(ρ + w).im| + 2) ≤ (N : ℝ) * ((|ρ.im| + 3) * (1 + |w.im|)) := by
      refine mul_le_mul_of_nonneg_left ?_ (by linarith)
      nlinarith
    rw [hA0]; linarith [h1]
  have hbase3 : (N : ℝ) * (|(ρ + w).im| + 3) ≤ A0 * (1 + |w.im|) := by
    have h1 : (N : ℝ) * (|(ρ + w).im| + 3) ≤ (N : ℝ) * ((|ρ.im| + 3) * (1 + |w.im|)) := by
      refine mul_le_mul_of_nonneg_left ?_ (by linarith)
      nlinarith
    rw [hA0]; linarith [h1]
  have hA1 : (1 : ℝ) ≤ A0 * (1 + |w.im|) := by nlinarith
  have hpow : ((N : ℝ) * (|(ρ + w).im| + 2)) ^ (1/2 : ℝ) ≤ A0 * (1 + |w.im|) := by
    calc ((N : ℝ) * (|(ρ + w).im| + 2)) ^ (1/2 : ℝ)
        ≤ (A0 * (1 + |w.im|)) ^ (1/2 : ℝ) :=
          Real.rpow_le_rpow (by positivity) hbase2 (by norm_num)
      _ ≤ (A0 * (1 + |w.im|)) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hA1 (by norm_num)
      _ = A0 * (1 + |w.im|) := Real.rpow_one _
  have hlogb : Real.log ((N : ℝ) * (|(ρ + w).im| + 3)) ≤ A0 * (1 + |w.im|) := by
    have h1 : Real.log ((N : ℝ) * (|(ρ + w).im| + 3)) ≤ Real.log (A0 * (1 + |w.im|)) :=
      Real.log_le_log (by positivity) hbase3
    have h2 : Real.log (A0 * (1 + |w.im|)) ≤ A0 * (1 + |w.im|) - 1 :=
      Real.log_le_sub_one_of_pos (by linarith)
    linarith
  have hLn : ‖DirichletCharacter.LFunction χ (ρ + w)‖
      ≤ 600000 * 2 ^ N.primeFactors.card * A0 ^ 2 * (1 + |w.im|) ^ 2 := by
    refine (norm_LFunction_strip_le χ hw3 hlow).trans ?_
    have hl0 : (0 : ℝ) ≤ Real.log ((N : ℝ) * (|(ρ + w).im| + 3)) := by
      refine Real.log_nonneg ?_
      nlinarith [abs_nonneg (ρ + w).im]
    have hprod : ((N : ℝ) * (|(ρ + w).im| + 2)) ^ (1/2 : ℝ)
        * Real.log ((N : ℝ) * (|(ρ + w).im| + 3)) ≤ A0 ^ 2 * (1 + |w.im|) ^ 2 := by
      calc ((N : ℝ) * (|(ρ + w).im| + 2)) ^ (1/2 : ℝ)
            * Real.log ((N : ℝ) * (|(ρ + w).im| + 3))
          ≤ (A0 * (1 + |w.im|)) * (A0 * (1 + |w.im|)) :=
            mul_le_mul hpow hlogb hl0 (by positivity)
        _ = A0 ^ 2 * (1 + |w.im|) ^ 2 := by ring
    calc 600000 * (2 : ℝ) ^ N.primeFactors.card
          * (((N : ℝ) * (|(ρ + w).im| + 2)) ^ (1/2 : ℝ)
            * Real.log ((N : ℝ) * (|(ρ + w).im| + 3)))
        ≤ 600000 * (2 : ℝ) ^ N.primeFactors.card * (A0 ^ 2 * (1 + |w.im|) ^ 2) :=
          mul_le_mul_of_nonneg_left hprod (by positivity)
      _ = 600000 * 2 ^ N.primeFactors.card * A0 ^ 2 * (1 + |w.im|) ^ 2 := by ring
  have h1 : (0 : ℝ) ≤ X ^ 3 := by positivity
  have h2 : (0 : ℝ) ≤ 600000 * 2 ^ N.primeFactors.card * A0 ^ 2 * (1 + |w.im|) ^ 2 := by
    positivity
  have h3 : (0 : ℝ) ≤ z2 * (r : ℝ) ^ 3 := by
    have : (0 : ℝ) ≤ z2 := by linarith
    positivity
  rw [Hfun, norm_mul, norm_mul]
  calc ‖(X : ℂ) ^ w‖ * ‖DirichletCharacter.LFunction χ (ρ + w)‖ * ‖Mr χ z1 z2 r (ρ + w)‖
      ≤ X ^ 3 * (600000 * 2 ^ N.primeFactors.card * A0 ^ 2 * (1 + |w.im|) ^ 2)
        * (z2 * (r : ℝ) ^ 3) := by
        refine mul_le_mul (mul_le_mul hXn hLn (norm_nonneg _) h1) hMn (norm_nonneg _) ?_
        positivity
    _ = (X ^ 3 * (600000 * 2 ^ N.primeFactors.card * A0 ^ 2) * (z2 * (r : ℝ) ^ 3))
        * (1 + |w.im|) ^ 2 := by ring
lemma norm_Ghat_le {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    {z1 z2 X : ℝ} (hz1 : 0 < z1) (hz12 : z1 < z2)
    (hX1 : 1 ≤ X) {r : ℕ} (hr : Squarefree r) {ρ : ℂ} (hβ1 : ρ.re ≤ 1)
    (hLρ : DirichletCharacter.LFunction χ ρ = 0)
    {w : ℂ} (hw1 : eps2 - ρ.re ≤ w.re) (hw2 : w.re ≤ 3)
    (hn1 : 1/100 ≤ ‖w‖) (hn2 : 1/100 ≤ ‖w + 1‖) (hw3 : 99/100 ≤ ‖ρ + w - 1‖) :
    ‖Ghat χ z1 z2 X r ρ w‖
      ≤ (201 * GammaStrip.CGamma
          * (X ^ 3 * (600000 * 2 ^ N.primeFactors.card * ((N : ℝ) * (|ρ.im| + 3)) ^ 2)
            * (z2 * (r : ℝ) ^ 3)))
        * ((1 + |w.im|) ^ 2 * Real.exp (-|w.im|)) := by
  have hwne : w ≠ 0 := by
    intro h
    rw [h] at hn1
    simp at hn1
    linarith
  have hre1 : -(101/100 : ℝ) ≤ w.re := by rw [eps2] at hw1; linarith
  have hΓ : ‖Complex.Gamma w‖ ≤ 201 * GammaStrip.CGamma * Real.exp (-|w.im|) :=
    GammaStrip.norm_Gamma_le_of_dist w hre1 hw2 hn1 hn2
  have hH := norm_Hfun_le χ hz1 hz12 hX1 hr hw1 hw2 hw3
  rw [Ghat_eq_of_ne χ z1 z2 X r (Hfun_zero_of_LFunction_eq_zero χ z1 z2 X r hLρ) hwne, norm_mul]
  have h1 : (0 : ℝ) ≤ 201 * GammaStrip.CGamma * Real.exp (-|w.im|) := by
    rw [GammaStrip.CGamma_def]; positivity
  have h2 : (0 : ℝ) ≤ X ^ 3 * (600000 * 2 ^ N.primeFactors.card * ((N : ℝ) * (|ρ.im| + 3)) ^ 2)
      * (z2 * (r : ℝ) ^ 3) := by
    have hz20 : (0 : ℝ) ≤ z2 := by linarith
    have hX0 : (0 : ℝ) ≤ X := by linarith
    positivity
  calc ‖Complex.Gamma w‖ * ‖Hfun χ z1 z2 X r ρ w‖
      ≤ (201 * GammaStrip.CGamma * Real.exp (-|w.im|))
        * ((X ^ 3 * (600000 * 2 ^ N.primeFactors.card * ((N : ℝ) * (|ρ.im| + 3)) ^ 2)
          * (z2 * (r : ℝ) ^ 3)) * (1 + |w.im|) ^ 2) := mul_le_mul hΓ hH (norm_nonneg _) h1
    _ = (201 * GammaStrip.CGamma
          * (X ^ 3 * (600000 * 2 ^ N.primeFactors.card * ((N : ℝ) * (|ρ.im| + 3)) ^ 2)
            * (z2 * (r : ℝ) ^ 3)))
        * ((1 + |w.im|) ^ 2 * Real.exp (-|w.im|)) := by ring
lemma continuous_Ghat_line {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    {X : ℝ} (hX : 0 < X) (z1 z2 : ℝ) (r : ℕ) {ρ : ℂ} (hρ : ρ ≠ 1 ∨ χ ≠ 1)
    {a : ℝ} (ha : -1 < a) (ha' : ρ.re + a ≠ 1) :
    Continuous (fun u : ℝ => Ghat χ z1 z2 X r ρ ((a : ℂ) + (u : ℂ) * Complex.I)) := by
  refine continuous_iff_continuousAt.mpr fun u => ?_
  have hinner : Continuous (fun u : ℝ => ((a : ℂ) + (u : ℂ) * Complex.I)) := by fun_prop
  have hre : (((a : ℂ) + (u : ℂ) * Complex.I)).re = a := by simp
  have hne : ρ + ((a : ℂ) + (u : ℂ) * Complex.I) ≠ 1 := by
    intro h
    have := congrArg Complex.re h
    simp only [Complex.add_re, hre, Complex.one_re] at this
    exact ha' this
  exact ContinuousAt.comp (f := fun u : ℝ => ((a : ℂ) + (u : ℂ) * Complex.I))
    (differentiableAt_Ghat χ hX z1 z2 r hρ (by rw [hre]; exact ha) (Or.inl hne)).continuousAt
    hinner.continuousAt
lemma integrable_Ghat_line {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    {z1 z2 X : ℝ} (hz1 : 0 < z1) (hz12 : z1 < z2)
    (hX1 : 1 ≤ X) {r : ℕ} (hr : Squarefree r) {ρ : ℂ} (hβ1 : ρ.re ≤ 1)
    (hρ : ρ ≠ 1 ∨ χ ≠ 1) (hLρ : DirichletCharacter.LFunction χ ρ = 0)
    {a : ℝ} (ha1 : eps2 - ρ.re ≤ a) (ha2 : a ≤ 3) (ha3 : 1/100 ≤ |a|) (ha4 : 1/100 ≤ |a + 1|)
    (ha5 : 99/100 ≤ |ρ.re + a - 1|) :
    Integrable (fun u : ℝ => Ghat χ z1 z2 X r ρ ((a : ℂ) + (u : ℂ) * Complex.I)) := by
  have hX0 : (0 : ℝ) < X := by linarith
  have hane : -1 < a := by rw [eps2] at ha1; linarith
  have ha' : ρ.re + a ≠ 1 := by
    intro h; rw [h, sub_self, abs_zero] at ha5; norm_num at ha5
  have hre1 : -(101/100 : ℝ) ≤ a := by linarith
  have hGint := GammaStrip.integrable_norm_Gamma_line hre1 ha2 ha3 ha4
  set CH : ℝ := X ^ 3 * (600000 * 2 ^ N.primeFactors.card * ((N : ℝ) * (|ρ.im| + 3)) ^ 2)
    * (z2 * (r : ℝ) ^ 3) with hCH
  refine Integrable.mono' (hGint.const_mul CH)
    (continuous_Ghat_line χ hX0 z1 z2 r hρ hane ha').aestronglyMeasurable
    (Filter.Eventually.of_forall fun u => ?_)
  have hre : (((a : ℂ) + (u : ℂ) * Complex.I)).re = a := by simp
  have him : (((a : ℂ) + (u : ℂ) * Complex.I)).im = u := by simp
  have hwne : ((a : ℂ) + (u : ℂ) * Complex.I) ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    rw [hre] at this
    rw [this] at ha3
    simp at ha3
    linarith
  have hw3 : 99/100 ≤ ‖ρ + ((a : ℂ) + (u : ℂ) * Complex.I) - 1‖ := by
    have := Complex.abs_re_le_norm (ρ + ((a : ℂ) + (u : ℂ) * Complex.I) - 1)
    simp only [Complex.sub_re, Complex.add_re, hre, Complex.one_re] at this
    linarith
  rw [Ghat_eq_of_ne χ z1 z2 X r (Hfun_zero_of_LFunction_eq_zero χ z1 z2 X r hLρ) hwne, norm_mul]
  have hH := norm_Hfun_le χ hz1 hz12 hX1 hr (w := (a : ℂ) + (u : ℂ) * Complex.I)
    (by rw [hre]; exact ha1) (by rw [hre]; exact ha2) hw3
  rw [him] at hH
  have hG0 : (0 : ℝ) ≤ ‖Complex.Gamma ((a : ℂ) + (u : ℂ) * Complex.I)‖ := norm_nonneg _
  calc ‖Complex.Gamma ((a : ℂ) + (u : ℂ) * Complex.I)‖
        * ‖Hfun χ z1 z2 X r ρ ((a : ℂ) + (u : ℂ) * Complex.I)‖
      ≤ ‖Complex.Gamma ((a : ℂ) + (u : ℂ) * Complex.I)‖ * (CH * (1 + |u|) ^ 2) :=
        mul_le_mul_of_nonneg_left hH hG0
    _ = CH * (‖Complex.Gamma ((a : ℂ) + (u : ℂ) * Complex.I)‖ * (1 + |u|) ^ 2) := by ring
theorem rectInt_cauchy_on {f : ℂ → ℂ} {z w p : ℂ}
    (hf : ∀ x ∈ Set.uIcc z.re w.re ×ℂ Set.uIcc z.im w.im, DifferentiableAt ℂ f x)
    (h1 : z.re < p.re) (h2 : p.re < w.re) (h3 : z.im < p.im) (h4 : p.im < w.im) :
    rectInt (fun s => f s / (s - p)) z w = 2 * π * Complex.I * f p := by
  have hpf : p ∉ rectFrame z w := notMem_rectFrame h1 h2 h3 h4
  have hne : ∀ s ∈ rectFrame z w, s ≠ p := fun s hs h => hpf (h ▸ hs)
  have hrect_nhds : (Set.uIcc z.re w.re ×ℂ Set.uIcc z.im w.im) ∈ nhds p := by
    have hopen : IsOpen (Set.Ioo z.re w.re ×ℂ Set.Ioo z.im w.im) :=
      isOpen_Ioo.reProdIm isOpen_Ioo
    refine Filter.mem_of_superset (hopen.mem_nhds ?_) ?_
    · exact Complex.mem_reProdIm.mpr ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
    · intro x hx
      rw [Complex.mem_reProdIm] at hx ⊢
      rw [Set.uIcc_of_le (h1.le.trans h2.le), Set.uIcc_of_le (h3.le.trans h4.le)]
      exact ⟨Set.Ioo_subset_Icc_self hx.1, Set.Ioo_subset_Icc_self hx.2⟩
  have key : ∀ s ∈ rectFrame z w, f s / (s - p) = f p * (s - p)⁻¹ + dslope f p s := by
    intro s hs
    rw [dslope_of_ne f (hne s hs), slope_def_field]
    have h0 : s - p ≠ 0 := sub_ne_zero.mpr (hne s hs)
    field_simp
    ring
  have cont1 : ContinuousOn (fun s : ℂ => f p * (s - p)⁻¹) (rectFrame z w) := by
    apply continuousOn_const.mul
    apply ContinuousOn.inv₀ ((continuousOn_id.sub continuousOn_const))
    intro s hs
    exact sub_ne_zero.mpr (hne s hs)
  have hpmem : p ∈ Set.uIcc z.re w.re ×ℂ Set.uIcc z.im w.im := mem_of_mem_nhds hrect_nhds
  have cont2full : ContinuousOn (dslope f p) (Set.uIcc z.re w.re ×ℂ Set.uIcc z.im w.im) := by
    rw [continuousOn_dslope hrect_nhds]
    exact ⟨fun x hx => (hf x hx).continuousAt.continuousWithinAt, hf p hpmem⟩
  have cont2 : ContinuousOn (dslope f p) (rectFrame z w) :=
    cont2full.mono (rectFrame_subset z w)
  have hds0 : rectInt (dslope f p) z w = 0 := by
    apply rectInt_eq_zero {p} (Set.countable_singleton p)
    · exact cont2full
    · intro x hx
      have hxp : x ≠ p := by
        intro h
        exact hx.2 (h ▸ rfl)
      have hxmem : x ∈ Set.uIcc z.re w.re ×ℂ Set.uIcc z.im w.im := by
        have hx1 := hx.1
        rw [Complex.mem_reProdIm] at hx1 ⊢
        rw [min_eq_left (h1.le.trans h2.le), max_eq_right (h1.le.trans h2.le),
          min_eq_left (h3.le.trans h4.le), max_eq_right (h3.le.trans h4.le)] at hx1
        rw [Set.uIcc_of_le (h1.le.trans h2.le), Set.uIcc_of_le (h3.le.trans h4.le)]
        exact ⟨Set.Ioo_subset_Icc_self hx1.1, Set.Ioo_subset_Icc_self hx1.2⟩
      exact (differentiableAt_dslope_of_ne hxp).mpr (hf x hxmem)
  rw [rectInt_congr key, rectInt_add cont1 cont2, hds0, add_zero,
    rectInt_const_mul, rectInt_inv_sub_pole h1 h2 h3 h4]
  ring
lemma rectInt_coord (f : ℂ → ℂ) (a b T₁ T₂ : ℝ) :
    rectInt f ((a : ℂ) + (T₁ : ℂ) * Complex.I) ((b : ℂ) + (T₂ : ℂ) * Complex.I)
      = (∫ x : ℝ in a..b, f ((x : ℂ) + (T₁ : ℂ) * Complex.I))
        - (∫ x : ℝ in a..b, f ((x : ℂ) + (T₂ : ℂ) * Complex.I))
        + Complex.I • (∫ y : ℝ in T₁..T₂, f ((b : ℂ) + (y : ℂ) * Complex.I))
        - Complex.I • (∫ y : ℝ in T₁..T₂, f ((a : ℂ) + (y : ℂ) * Complex.I)) := by
  simp [rectInt]
open Filter Topology in
theorem shift_lines_residue {f : ℂ → ℂ} {a b T₀ : ℝ} {K : ℂ}
    (hrect : ∀ T : ℝ, T₀ ≤ T →
      rectInt f ((a : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)
        ((b : ℂ) + ((T : ℝ) : ℂ) * Complex.I) = K)
    (hia : Integrable (fun u : ℝ => f ((a : ℂ) + (u : ℂ) * Complex.I)))
    (hib : Integrable (fun u : ℝ => f ((b : ℂ) + (u : ℂ) * Complex.I)))
    (htop : Tendsto (fun T : ℝ => ∫ x in a..b, f ((x : ℂ) + ((T : ℝ) : ℂ) * Complex.I))
      atTop (𝓝 0))
    (hbot : Tendsto (fun T : ℝ => ∫ x in a..b, f ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I))
      atTop (𝓝 0)) :
    (∫ u : ℝ, f ((b : ℂ) + (u : ℂ) * Complex.I))
      - (∫ u : ℝ, f ((a : ℂ) + (u : ℂ) * Complex.I)) = -Complex.I * K := by
  have hrect' : ∀ T : ℝ, T₀ ≤ T →
      (∫ x in a..b, f ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I))
        - (∫ x in a..b, f ((x : ℂ) + ((T : ℝ) : ℂ) * Complex.I))
        + Complex.I • (∫ y in (-T)..T, f ((b : ℂ) + (y : ℂ) * Complex.I))
        - Complex.I • (∫ y in (-T)..T, f ((a : ℂ) + (y : ℂ) * Complex.I)) = K := by
    intro T hT
    have h := hrect T hT
    rwa [rectInt_coord] at h
  have hL : Tendsto (fun T : ℝ => ∫ y in (-T)..T, f ((a : ℂ) + (y : ℂ) * Complex.I))
      atTop (𝓝 (∫ u : ℝ, f ((a : ℂ) + (u : ℂ) * Complex.I))) :=
    intervalIntegral_tendsto_integral hia tendsto_neg_atTop_atBot tendsto_id
  have hR : Tendsto (fun T : ℝ => ∫ y in (-T)..T, f ((b : ℂ) + (y : ℂ) * Complex.I))
      atTop (𝓝 (∫ u : ℝ, f ((b : ℂ) + (u : ℂ) * Complex.I))) :=
    intervalIntegral_tendsto_integral hib tendsto_neg_atTop_atBot tendsto_id
  have hcomb : Tendsto (fun T : ℝ =>
      (∫ x in a..b, f ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I))
        - (∫ x in a..b, f ((x : ℂ) + ((T : ℝ) : ℂ) * Complex.I))
        + Complex.I • (∫ y in (-T)..T, f ((b : ℂ) + (y : ℂ) * Complex.I))
        - Complex.I • (∫ y in (-T)..T, f ((a : ℂ) + (y : ℂ) * Complex.I)))
      atTop (𝓝 (0 - 0 + Complex.I • (∫ u : ℝ, f ((b : ℂ) + (u : ℂ) * Complex.I))
        - Complex.I • (∫ u : ℝ, f ((a : ℂ) + (u : ℂ) * Complex.I)))) :=
    ((hbot.sub htop).add (hR.const_smul Complex.I)).sub (hL.const_smul Complex.I)
  have hconst : Tendsto (fun _ : ℝ => K) atTop (𝓝 K) := tendsto_const_nhds
  have hlim := tendsto_nhds_unique
    (hcomb.congr' (by filter_upwards [eventually_ge_atTop T₀] with T hT using hrect' T hT))
    hconst
  simp only [smul_eq_mul, sub_zero] at hlim
  set R := ∫ u : ℝ, f ((b : ℂ) + (u : ℂ) * Complex.I)
  set L := ∫ u : ℝ, f ((a : ℂ) + (u : ℂ) * Complex.I)
  have hIK : Complex.I * (R - L) = K := by rw [mul_sub]; linear_combination hlim
  calc R - L = -Complex.I * (Complex.I * (R - L)) := by
        rw [← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul]
    _ = -Complex.I * K := by rw [hIK]
open Filter Topology in
theorem shift_lines {f : ℂ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hdiff : ∀ w : ℂ, a ≤ w.re → w.re ≤ b → DifferentiableAt ℂ f w)
    (hia : Integrable (fun u : ℝ => f ((a : ℂ) + (u : ℂ) * Complex.I)))
    (hib : Integrable (fun u : ℝ => f ((b : ℂ) + (u : ℂ) * Complex.I)))
    (htop : Tendsto (fun T : ℝ => ∫ x in a..b, f ((x : ℂ) + ((T : ℝ) : ℂ) * Complex.I))
      atTop (𝓝 0))
    (hbot : Tendsto (fun T : ℝ => ∫ x in a..b, f ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I))
      atTop (𝓝 0)) :
    ∫ u : ℝ, f ((a : ℂ) + (u : ℂ) * Complex.I)
      = ∫ u : ℝ, f ((b : ℂ) + (u : ℂ) * Complex.I) := by
  have hrect : ∀ T : ℝ, (0 : ℝ) ≤ T →
      rectInt f ((a : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)
        ((b : ℂ) + ((T : ℝ) : ℂ) * Complex.I) = 0 := by
    intro T _
    set z : ℂ := (a : ℂ) + ((-T : ℝ) : ℂ) * Complex.I with hz
    set w : ℂ := (b : ℂ) + ((T : ℝ) : ℂ) * Complex.I with hw
    have hzre : z.re = a := by rw [hz]; simp
    have hwre : w.re = b := by rw [hw]; simp
    have hmemre : ∀ x : ℂ, x.re ∈ Set.uIcc a b → a ≤ x.re ∧ x.re ≤ b := by
      intro x hx
      rw [Set.uIcc_of_le hab] at hx
      exact ⟨hx.1, hx.2⟩
    refine rectInt_eq_zero ∅ Set.countable_empty ?_ ?_
    · intro x hx
      rw [hzre, hwre] at hx
      have hx' := (Complex.mem_reProdIm.mp hx).1
      obtain ⟨h1, h2⟩ := hmemre x hx'
      exact (hdiff x h1 h2).continuousAt.continuousWithinAt
    · intro x hx
      have hx1 := (Complex.mem_reProdIm.mp hx.1).1
      rw [hzre, hwre, min_eq_left hab, max_eq_right hab] at hx1
      exact hdiff x hx1.1.le hx1.2.le
  have h := shift_lines_residue hrect hia hib htop hbot
  rw [mul_zero, sub_eq_zero] at h
  exact h.symm
open Filter Topology in
lemma tendsto_one_add_sq_mul_exp_neg :
    Tendsto (fun T : ℝ => (1 + T) ^ 2 * Real.exp (-T)) atTop (𝓝 0) := by
  have hbase : Tendsto (fun x : ℝ => x ^ 2 * Real.exp (-x)) atTop (𝓝 0) :=
    Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2
  have hshift : Tendsto (fun T : ℝ => 1 + T) atTop atTop :=
    tendsto_atTop_add_const_left _ 1 tendsto_id
  have hcomp : Tendsto (fun T : ℝ => (1 + T) ^ 2 * Real.exp (-(1 + T))) atTop (𝓝 0) :=
    hbase.comp hshift
  have hmul : Tendsto (fun T : ℝ => Real.exp 1 * ((1 + T) ^ 2 * Real.exp (-(1 + T))))
      atTop (𝓝 0) := by
    simpa using hcomp.const_mul (Real.exp 1)
  refine hmul.congr fun T => ?_
  have hexp : Real.exp 1 * Real.exp (-(1 + T)) = Real.exp (-T) := by
    rw [← Real.exp_add]; congr 1; ring
  calc Real.exp 1 * ((1 + T) ^ 2 * Real.exp (-(1 + T)))
      = (1 + T) ^ 2 * (Real.exp 1 * Real.exp (-(1 + T))) := by ring
    _ = (1 + T) ^ 2 * Real.exp (-T) := by rw [hexp]
lemma norm_integral_Ghat_horiz_le {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    {z1 z2 X : ℝ} (hz1 : 0 < z1) (hz12 : z1 < z2)
    (hX1 : 1 ≤ X) {r : ℕ} (hr : Squarefree r) {ρ : ℂ} (hβ : 99/100 ≤ ρ.re) (hβ1 : ρ.re ≤ 1)
    (hLρ : DirichletCharacter.LFunction χ ρ = 0)
    {T : ℝ} (hT : |ρ.im| + 1 ≤ T) {v : ℝ} (hv : v = T ∨ v = -T) :
    ‖∫ x in (eps2 - ρ.re)..(3 : ℝ), Ghat χ z1 z2 X r ρ ((x : ℂ) + (v : ℂ) * Complex.I)‖
      ≤ ((201 * GammaStrip.CGamma
          * (X ^ 3 * (600000 * 2 ^ N.primeFactors.card * ((N : ℝ) * (|ρ.im| + 3)) ^ 2)
            * (z2 * (r : ℝ) ^ 3))) * ((1 + T) ^ 2 * Real.exp (-T)))
        * |(3 : ℝ) - (eps2 - ρ.re)| := by
  have hab : eps2 - ρ.re ≤ (3 : ℝ) := by rw [eps2]; linarith
  have hT1 : 1 ≤ T := by linarith [abs_nonneg ρ.im]
  refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx => ?_
  rw [Set.uIoc_of_le hab] at hx
  have hxre : ((x : ℂ) + (v : ℂ) * Complex.I).re = x := by simp
  have hxim : ((x : ℂ) + (v : ℂ) * Complex.I).im = v := by simp
  have habsv : |v| = T := by
    rcases hv with rfl | rfl
    · exact abs_of_nonneg (by linarith)
    · rw [abs_neg]; exact abs_of_nonneg (by linarith)
  have hnorm1 : (1 : ℝ) ≤ ‖(x : ℂ) + (v : ℂ) * Complex.I‖ := by
    have := Complex.abs_im_le_norm ((x : ℂ) + (v : ℂ) * Complex.I)
    rw [hxim, habsv] at this
    linarith
  have hnorm2 : (1 : ℝ) ≤ ‖((x : ℂ) + (v : ℂ) * Complex.I) + 1‖ := by
    have := Complex.abs_im_le_norm (((x : ℂ) + (v : ℂ) * Complex.I) + 1)
    simp only [Complex.add_im, Complex.one_im, add_zero, hxim] at this
    rw [habsv] at this
    linarith
  have hw3 : 99/100 ≤ ‖ρ + ((x : ℂ) + (v : ℂ) * Complex.I) - 1‖ := by
    have hle := Complex.abs_im_le_norm (ρ + ((x : ℂ) + (v : ℂ) * Complex.I) - 1)
    simp only [Complex.sub_im, Complex.add_im, hxim, Complex.one_im, sub_zero] at hle
    have h := abs_sub_abs_le_abs_sub v (-ρ.im)
    rw [abs_neg, sub_neg_eq_add, habsv] at h
    have h3 : |ρ.im + v| = |v + ρ.im| := by rw [add_comm]
    linarith
  have hbd := norm_Ghat_le χ hz1 hz12 hX1 hr hβ1 hLρ
    (w := (x : ℂ) + (v : ℂ) * Complex.I)
    (by rw [hxre]; exact hx.1.le) (by rw [hxre]; exact hx.2)
    (by linarith) (by linarith) hw3
  rw [hxim, habsv] at hbd
  exact hbd
open Filter Topology in
lemma tendsto_Ghat_horiz {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    {z1 z2 X : ℝ} (hz1 : 0 < z1) (hz12 : z1 < z2)
    (hX1 : 1 ≤ X) {r : ℕ} (hr : Squarefree r) {ρ : ℂ} (hβ : 99/100 ≤ ρ.re) (hβ1 : ρ.re ≤ 1)
    (hLρ : DirichletCharacter.LFunction χ ρ = 0) :
    Tendsto (fun T : ℝ => ∫ x in (eps2 - ρ.re)..(3 : ℝ),
        Ghat χ z1 z2 X r ρ ((x : ℂ) + ((T : ℝ) : ℂ) * Complex.I)) atTop (𝓝 0)
    ∧ Tendsto (fun T : ℝ => ∫ x in (eps2 - ρ.re)..(3 : ℝ),
        Ghat χ z1 z2 X r ρ ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)) atTop (𝓝 0) := by
  set KK : ℝ := 201 * GammaStrip.CGamma
      * (X ^ 3 * (600000 * 2 ^ N.primeFactors.card * ((N : ℝ) * (|ρ.im| + 3)) ^ 2)
        * (z2 * (r : ℝ) ^ 3)) with hKK
  have hlim0 : Tendsto (fun T : ℝ => (KK * ((1 + T) ^ 2 * Real.exp (-T)))
      * |(3 : ℝ) - (eps2 - ρ.re)|) atTop (𝓝 0) := by
    have := (tendsto_one_add_sq_mul_exp_neg.const_mul KK).mul_const |(3 : ℝ) - (eps2 - ρ.re)|
    simpa using this
  constructor
  · refine squeeze_zero_norm' ?_ hlim0
    filter_upwards [eventually_ge_atTop (|ρ.im| + 1)] with T hT
    exact norm_integral_Ghat_horiz_le χ hz1 hz12 hX1 hr hβ hβ1 hLρ hT (Or.inl rfl)
  · refine squeeze_zero_norm' ?_ hlim0
    filter_upwards [eventually_ge_atTop (|ρ.im| + 1)] with T hT
    exact norm_integral_Ghat_horiz_le χ hz1 hz12 hX1 hr hβ hβ1 hLρ hT (Or.inr rfl)
theorem rectInt_Ghat_principal {N : ℕ} [NeZero N] (z1 z2 : ℝ) {X : ℝ} (hX : 0 < X) (r : ℕ)
    {ρ : ℂ} (hβ : 99/100 ≤ ρ.re) (hβ1 : ρ.re ≤ 1) (hρ1 : ρ ≠ 1)
    (hLρ : DirichletCharacter.LFunction (1 : DirichletCharacter ℂ N) ρ = 0)
    {T : ℝ} (hT : |ρ.im| + 1 ≤ T) :
    rectInt (Ghat (1 : DirichletCharacter ℂ N) z1 z2 X r ρ)
        (((eps2 - ρ.re : ℝ) : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)
        (((3 : ℝ) : ℂ) + ((T : ℝ) : ℂ) * Complex.I)
      = 2 * π * Complex.I * (Complex.Gamma (1 - ρ) * (X : ℂ) ^ ((1 : ℂ) - ρ)
          * ((N.totient : ℂ) / N) * Mr (1 : DirichletCharacter ℂ N) z1 z2 r 1) := by
  set c : ℝ := eps2 - ρ.re with hcdef
  have hc1 : -(99/100 : ℝ) ≤ c := by rw [hcdef, eps2]; linarith [hβ1]
  have hc2 : c ≤ -(98/100 : ℝ) := by rw [hcdef, eps2]; linarith [hβ]
  set z : ℂ := (c : ℂ) + ((-T : ℝ) : ℂ) * Complex.I with hz
  set w : ℂ := ((3 : ℝ) : ℂ) + ((T : ℝ) : ℂ) * Complex.I with hw
  set p : ℂ := 1 - ρ with hp
  have hzre : z.re = c := by rw [hz]; simp
  have hzim : z.im = -T := by rw [hz]; simp
  have hwre : w.re = 3 := by rw [hw]; simp
  have hwim : w.im = T := by rw [hw]; simp
  have hpre : p.re = 1 - ρ.re := by rw [hp]; simp
  have hpim : p.im = -ρ.im := by rw [hp]; simp
  have hγ : |ρ.im| < T := by linarith
  have h1 : z.re < p.re := by rw [hzre, hpre]; linarith
  have h2 : p.re < w.re := by rw [hpre, hwre]; linarith
  have h3 : z.im < p.im := by rw [hzim, hpim]; linarith [le_abs_self ρ.im]
  have h4 : p.im < w.im := by rw [hpim, hwim]; linarith [neg_le_abs ρ.im]
  have h1' : z.re < (0 : ℂ).re := by rw [hzre]; simp; linarith
  have h2' : (0 : ℂ).re < w.re := by rw [hwre]; simp
  have h3' : z.im < (0 : ℂ).im := by rw [hzim]; simp; linarith [abs_nonneg ρ.im]
  have h4' : (0 : ℂ).im < w.im := by rw [hwim]; simp; linarith [abs_nonneg ρ.im]
  have hp0 : p ∉ rectFrame z w := notMem_rectFrame h1 h2 h3 h4
  have h00 : (0 : ℂ) ∉ rectFrame z w := notMem_rectFrame h1' h2' h3' h4'
  have hH0 : Hfun (1 : DirichletCharacter ℂ N) z1 z2 X r ρ 0 = 0 :=
    Hfun_zero_of_LFunction_eq_zero _ z1 z2 X r hLρ
  have hH10 : Hone N z1 z2 X r ρ 0 = 0 := Hone_zero N z1 z2 X r hρ1 hLρ
  have hpne : p ≠ 0 := by
    intro h; apply hρ1; rw [hp] at h; linear_combination -h
  have key : ∀ s ∈ rectFrame z w, Ghat (1 : DirichletCharacter ℂ N) z1 z2 X r ρ s
      = Gone N z1 z2 X r ρ s / (s - p) := by
    intro s hs
    have hs0 : s ≠ 0 := fun h => h00 (h ▸ hs)
    have hsp : s ≠ p := fun h => hp0 (h ▸ hs)
    have hsp' : ρ + s ≠ 1 := by
      intro h; apply hsp; rw [hp]; linear_combination h
    have hspne : s - p ≠ 0 := sub_ne_zero.mpr hsp
    rw [Ghat_eq_of_ne _ z1 z2 X r hH0 hs0, Gone_eq_of_ne N z1 z2 X r hH10 hs0,
      Hone_eq_of_ne N z1 z2 X r ρ hsp', show ρ + s - 1 = s - p from by rw [hp]; ring]
    field_simp
  rw [rectInt_congr key]
  have hdiff : ∀ x ∈ Set.uIcc z.re w.re ×ℂ Set.uIcc z.im w.im,
      DifferentiableAt ℂ (Gone N z1 z2 X r ρ) x := by
    intro x hx
    rw [Complex.mem_reProdIm, Set.uIcc_of_le (h1.le.trans h2.le)] at hx
    have hxre : z.re ≤ x.re := hx.1.1
    rw [hzre] at hxre
    exact differentiableAt_Gone N z1 z2 hX r ρ (by linarith)
  rw [rectInt_cauchy_on hdiff h1 h2 h3 h4, Gone_eq_of_ne N z1 z2 X r hH10 hpne, hp,
    Hone_at_pole]
  ring
open Filter Topology in
theorem Ghat_line_shift {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1)
    {z1 z2 X : ℝ} (hz1 : 0 < z1) (hz12 : z1 < z2)
    (hX1 : 1 ≤ X) {r : ℕ} (hr : Squarefree r) {ρ : ℂ} (hβ : 99/100 ≤ ρ.re) (hβ1 : ρ.re ≤ 1)
    (hLρ : DirichletCharacter.LFunction χ ρ = 0) :
    ∫ u : ℝ, Ghat χ z1 z2 X r ρ (((eps2 - ρ.re : ℝ) : ℂ) + (u : ℂ) * Complex.I)
      = ∫ u : ℝ, Ghat χ z1 z2 X r ρ (((3 : ℝ) : ℂ) + (u : ℂ) * Complex.I) := by
  have hX0 : (0 : ℝ) < X := by linarith
  have hc1 : -(99/100 : ℝ) ≤ eps2 - ρ.re := by rw [eps2]; linarith
  have hc2 : eps2 - ρ.re ≤ -(98/100 : ℝ) := by rw [eps2]; linarith
  have hab : eps2 - ρ.re ≤ (3 : ℝ) := by linarith
  obtain ⟨htop, hbot⟩ := tendsto_Ghat_horiz χ hz1 hz12 hX1 hr hβ hβ1 hLρ
  refine shift_lines hab ?_ ?_ ?_ htop hbot
  · intro w h1 _
    exact differentiableAt_Ghat χ hX0 z1 z2 r (Or.inr hχ) (by linarith) (Or.inr hχ)
  · exact integrable_Ghat_line χ hz1 hz12 hX1 hr hβ1 (Or.inr hχ) hLρ le_rfl hab
      (by rw [abs_of_nonpos (by linarith)]; linarith)
      (by rw [abs_of_nonneg (by linarith)]; linarith)
      (by rw [eps2, abs_of_nonpos (by linarith)]; linarith)
  · exact integrable_Ghat_line χ hz1 hz12 hX1 hr hβ1 (Or.inr hχ) hLρ hab le_rfl
      (by rw [abs_of_nonneg (by norm_num)]; norm_num)
      (by rw [abs_of_nonneg (by norm_num)]; norm_num)
      (by rw [abs_of_nonneg (by linarith)]; linarith)
open Filter Topology in
theorem Ghat_line_shift_principal {N : ℕ} [NeZero N]
    {z1 z2 X : ℝ} (hz1 : 0 < z1) (hz12 : z1 < z2)
    (hX1 : 1 ≤ X) {r : ℕ} (hr : Squarefree r) {ρ : ℂ} (hβ : 99/100 ≤ ρ.re) (hβ1 : ρ.re ≤ 1)
    (hρ1 : ρ ≠ 1)
    (hLρ : DirichletCharacter.LFunction (1 : DirichletCharacter ℂ N) ρ = 0) :
    ∫ u : ℝ, Ghat (1 : DirichletCharacter ℂ N) z1 z2 X r ρ
        (((3 : ℝ) : ℂ) + (u : ℂ) * Complex.I)
      = (∫ u : ℝ, Ghat (1 : DirichletCharacter ℂ N) z1 z2 X r ρ
          (((eps2 - ρ.re : ℝ) : ℂ) + (u : ℂ) * Complex.I))
        + 2 * (π : ℂ) * (Complex.Gamma (1 - ρ) * (X : ℂ) ^ ((1 : ℂ) - ρ)
          * ((N.totient : ℂ) / N) * Mr (1 : DirichletCharacter ℂ N) z1 z2 r 1) := by
  have hX0 : (0 : ℝ) < X := by linarith
  have hc1 : -(99/100 : ℝ) ≤ eps2 - ρ.re := by rw [eps2]; linarith
  have hc2 : eps2 - ρ.re ≤ -(98/100 : ℝ) := by rw [eps2]; linarith
  have hab : eps2 - ρ.re ≤ (3 : ℝ) := by linarith
  obtain ⟨htop, hbot⟩ :=
    tendsto_Ghat_horiz (1 : DirichletCharacter ℂ N) hz1 hz12 hX1 hr hβ hβ1 hLρ
  set c₀ : ℂ := Complex.Gamma (1 - ρ) * (X : ℂ) ^ ((1 : ℂ) - ρ)
    * ((N.totient : ℂ) / N) * Mr (1 : DirichletCharacter ℂ N) z1 z2 r 1 with hc₀
  have hrect : ∀ T : ℝ, |ρ.im| + 1 ≤ T →
      rectInt (Ghat (1 : DirichletCharacter ℂ N) z1 z2 X r ρ)
        (((eps2 - ρ.re : ℝ) : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)
        (((3 : ℝ) : ℂ) + ((T : ℝ) : ℂ) * Complex.I) = 2 * π * Complex.I * c₀ :=
    fun T hT => rectInt_Ghat_principal z1 z2 hX0 r hβ hβ1 hρ1 hLρ hT
  have hia := integrable_Ghat_line (1 : DirichletCharacter ℂ N) hz1 hz12 hX1 hr hβ1
    (Or.inl hρ1) hLρ le_rfl hab
    (by rw [abs_of_nonpos (by linarith)]; linarith)
    (by rw [abs_of_nonneg (by linarith)]; linarith)
    (by rw [eps2, abs_of_nonpos (by linarith)]; linarith)
  have hib := integrable_Ghat_line (1 : DirichletCharacter ℂ N) hz1 hz12 hX1 hr hβ1
    (Or.inl hρ1) hLρ hab le_rfl
    (by rw [abs_of_nonneg (by norm_num)]; norm_num)
    (by rw [abs_of_nonneg (by norm_num)]; norm_num)
    (by rw [abs_of_nonneg (by linarith)]; linarith)
  have h := shift_lines_residue hrect hia hib htop hbot
  have hI : -Complex.I * (2 * π * Complex.I * c₀) = 2 * (π : ℂ) * c₀ := by
    linear_combination (-(2 * (π : ℂ) * c₀)) * Complex.I_mul_I
  rw [hI] at h
  linear_combination h
set_option maxHeartbeats 4000000 in
lemma summable_Sterm {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    {z1 z2 X : ℝ} (hz1 : 0 < z1) (hz12 : z1 < z2) (hX : 0 < X)
    {r : ℕ} (hr : r ≠ 0) {ρ : ℂ} (hρ : 0 ≤ ρ.re) :
    Summable (fun n : ℕ => Sterm χ z1 z2 X r ρ n) := by
  have hq1 : |Real.exp (-1 / X)| < 1 := by
    rw [abs_of_pos (Real.exp_pos _), Real.exp_lt_one_iff, neg_div]
    have h0 : (0 : ℝ) < 1 / X := one_div_pos.mpr hX
    linarith
  have hsum : Summable (fun n : ℕ => (r : ℝ) * ((n : ℝ) ^ (1 : ℕ)
      * Real.exp (-1 / X) ^ n)) :=
    (summable_pow_mul_geometric_of_norm_lt_one 1 (by rwa [Real.norm_eq_abs])).mul_left _
  refine Summable.of_norm_bounded hsum ?_
  intro n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [Sterm_zero, norm_zero]
    simp
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  rw [Sterm, norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    Complex.norm_real, Real.norm_eq_abs]
  have h1 : |bvA z1 z2 n * psi r n| ≤ (n : ℝ) * r := by
    rw [abs_mul]
    exact mul_le_mul (abs_bvA_le hz1 hz12 n) (abs_psi_le hr n) (abs_nonneg _)
      (by linarith)
  have h2 : ‖χ ((n : ℕ) : ZMod N)‖ ≤ 1 := χ.norm_le_one _
  have h3 : ‖((n : ℕ) : ℂ) ^ (-ρ)‖ ≤ 1 := by
    rw [Complex.norm_natCast_cpow_of_pos hn]
    exact Real.rpow_le_one_of_one_le_of_nonpos hn1 (by simp [hρ])
  have hexp : |Real.exp (-(n : ℝ) / X)| = Real.exp (-1 / X) ^ n := by
    rw [abs_of_pos (Real.exp_pos _), ← Real.exp_nat_mul]
    congr 1
    field_simp
  rw [hexp]
  have hE0 : (0 : ℝ) ≤ Real.exp (-1 / X) ^ n := pow_nonneg (Real.exp_pos _).le n
  calc |bvA z1 z2 n * psi r n| * ‖χ ((n : ℕ) : ZMod N)‖ * Real.exp (-1 / X) ^ n
        * ‖((n : ℕ) : ℂ) ^ (-ρ)‖
      ≤ ((n : ℝ) * r) * 1 * Real.exp (-1 / X) ^ n * 1 := by
        gcongr
    _ = (r : ℝ) * ((n : ℝ) ^ (1 : ℕ) * Real.exp (-1 / X) ^ n) := by ring
lemma ofReal_Pfun (N : ℕ) (R : ℝ) (n : ℕ) :
    ((Pfun N R n : ℝ) : ℂ) = ∑ r ∈ Rset N R, ((r : ℂ))⁻¹ * ((psi r n : ℝ) : ℂ) := by
  rw [Pfun, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Complex.ofReal_div, Complex.ofReal_natCast, div_eq_inv_mul]
lemma sum_Rset_Sterm {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    (z1 z2 R X : ℝ) (ρ : ℂ) (n : ℕ) :
    ∑ r ∈ Rset N R, ((r : ℂ))⁻¹ * Sterm χ z1 z2 X r ρ n
      = ((bvA z1 z2 n * Pfun N R n * Real.exp (-(n : ℝ) / X) : ℝ) : ℂ) * χ n
        * (n : ℂ) ^ (-ρ) := by
  set Q : ℂ := ((bvA z1 z2 n : ℝ) : ℂ) * χ n * ((Real.exp (-(n : ℝ) / X) : ℝ) : ℂ)
      * (n : ℂ) ^ (-ρ) with hQ
  calc ∑ r ∈ Rset N R, ((r : ℂ))⁻¹ * Sterm χ z1 z2 X r ρ n
      = ∑ r ∈ Rset N R, (((r : ℂ))⁻¹ * ((psi r n : ℝ) : ℂ)) * Q := by
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Sterm, hQ, Complex.ofReal_mul]
        ring
    _ = (∑ r ∈ Rset N R, ((r : ℂ))⁻¹ * ((psi r n : ℝ) : ℂ)) * Q := (Finset.sum_mul _ _ _).symm
    _ = ((bvA z1 z2 n * Pfun N R n * Real.exp (-(n : ℝ) / X) : ℝ) : ℂ) * χ n
        * (n : ℂ) ^ (-ρ) := by
        rw [← ofReal_Pfun, hQ, Complex.ofReal_mul, Complex.ofReal_mul]
        ring
lemma tsum_detector_split {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    {z1 z2 R X : ℝ} (hz1 : 1 ≤ z1) (hz12 : z1 < z2) (hX : 0 < X) {ρ : ℂ} (hρ : 0 ≤ ρ.re) :
    ∑' n : ℕ, ((bvA z1 z2 n * Pfun N R n * Real.exp (-(n : ℝ) / X) : ℝ) : ℂ) * χ n
        * (n : ℂ) ^ (-ρ)
      = Fdet χ z1 z2 R X ρ + ((Real.exp (-1 / X) * P1 N R : ℝ) : ℂ) := by
  have hz10 : (0 : ℝ) < z1 := by linarith
  set f1 : ℕ → ℂ := fun n => if z1 < (n : ℝ) then
      ((bvA z1 z2 n * Pfun N R n * Real.exp (-(n : ℝ) / X) : ℝ) : ℂ) * χ n * (n : ℂ) ^ (-ρ)
    else 0 with hf1
  set f2 : ℕ → ℂ := fun n => if n = 1 then ((Real.exp (-1 / X) * P1 N R : ℝ) : ℂ) else 0
    with hf2
  have hsplit : ∀ n : ℕ,
      ((bvA z1 z2 n * Pfun N R n * Real.exp (-(n : ℝ) / X) : ℝ) : ℂ) * χ n * (n : ℂ) ^ (-ρ)
      = f1 n + f2 n := by
    intro n
    simp only [hf1, hf2]
    by_cases hgt : z1 < (n : ℝ)
    · have hn1 : n ≠ 1 := by
        intro h
        rw [h] at hgt
        norm_num at hgt
        linarith
      rw [if_pos hgt, if_neg hn1, add_zero]
    · rw [if_neg hgt, zero_add]
      push Not at hgt
      match n with
      | 0 => simp [bvA_zero]
      | 1 =>
          rw [if_pos rfl, bvA_one hz1 hz12, Pfun_one]
          simp only [Nat.cast_one, map_one, Complex.one_cpow, mul_one]
          push_cast
          ring
      | (k + 2) =>
          have hn0 : 1 < k + 2 := by omega
          rw [if_neg (by omega), bvA_eq_zero hz1 hz12 hn0 hgt]
          simp
  have hsum1 : Summable f1 := summable_fdetTerm χ hz10 hz12 hX hρ
  have hsum2 : Summable f2 := by
    refine summable_of_ne_finset_zero (s := {1}) fun n hn => ?_
    have hne : n ≠ 1 := by simpa using hn
    simp only [hf2, if_neg hne]
  calc ∑' n : ℕ, ((bvA z1 z2 n * Pfun N R n * Real.exp (-(n : ℝ) / X) : ℝ) : ℂ) * χ n
        * (n : ℂ) ^ (-ρ)
      = ∑' n : ℕ, (f1 n + f2 n) := tsum_congr hsplit
    _ = (∑' n : ℕ, f1 n) + ∑' n : ℕ, f2 n := hsum1.tsum_add hsum2
    _ = Fdet χ z1 z2 R X ρ + ((Real.exp (-1 / X) * P1 N R : ℝ) : ℂ) := by
        congr 1
        simp only [hf2]
        exact tsum_ite_eq 1 _
lemma ectrInt_line_eq_Ghat {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    (z1 z2 X : ℝ) (r : ℕ) {ρ : ℂ} (hLρ : DirichletCharacter.LFunction χ ρ = 0)
    {c : ℝ} (hc : c ≠ 0) :
    (fun u : ℝ => ectrInt χ z1 z2 X r ρ c u)
      = fun u : ℝ => Ghat χ z1 z2 X r ρ ((c : ℂ) + (u : ℂ) * Complex.I) := by
  have hH0 : Hfun χ z1 z2 X r ρ 0 = 0 :=
    Hfun_zero_of_LFunction_eq_zero χ z1 z2 X r hLρ
  funext u
  have hw : (c : ℂ) + (u : ℂ) * Complex.I ≠ 0 := by
    intro hcontra
    have hre := congrArg Complex.re hcontra
    simp at hre
    exact hc hre
  rw [ectrInt_eq_Gamma_mul_Hfun, ← Ghat_eq_of_ne χ z1 z2 X r hH0 hw]
lemma eps2_sub_re_ne_zero {ρ : ℂ} (hβ : 99/100 ≤ ρ.re) : eps2 - ρ.re ≠ 0 := by
  have hlt : eps2 - ρ.re < 0 := by rw [eps2]; linarith
  exact ne_of_lt hlt
lemma tsum_Sterm_eq_integral_shift {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (hχ : χ ≠ 1) {z1 z2 X : ℝ} (hz1 : 0 < z1) (hz12 : z1 < z2)
    (hX1 : 1 ≤ X) {r : ℕ} (hr : Squarefree r) {ρ : ℂ} (hβ : 99/100 ≤ ρ.re)
    (hβ1 : ρ.re ≤ 1) (hLρ : DirichletCharacter.LFunction χ ρ = 0) :
    ∑' n : ℕ, Sterm χ z1 z2 X r ρ n
      = (((1 / (2 * π) : ℝ)) : ℂ)
          * ∫ u : ℝ, ectrInt χ z1 z2 X r ρ (eps2 - ρ.re) u := by
  have hX0 : (0 : ℝ) < X := by linarith
  calc ∑' n : ℕ, Sterm χ z1 z2 X r ρ n
      = (((1 / (2 * π) : ℝ)) : ℂ) * ∫ u : ℝ, ectrInt χ z1 z2 X r ρ 3 u :=
        anchor_identity χ hz1 hz12 hX0 hr (by linarith)
    _ = (((1 / (2 * π) : ℝ)) : ℂ)
          * ∫ u : ℝ, Ghat χ z1 z2 X r ρ (((3 : ℝ) : ℂ) + (u : ℂ) * Complex.I) := by
        rw [ectrInt_line_eq_Ghat χ z1 z2 X r hLρ (by norm_num : (3 : ℝ) ≠ 0)]
    _ = (((1 / (2 * π) : ℝ)) : ℂ)
          * ∫ u : ℝ, Ghat χ z1 z2 X r ρ (((eps2 - ρ.re : ℝ) : ℂ) + (u : ℂ) * Complex.I) := by
        rw [← Ghat_line_shift hχ hz1 hz12 hX1 hr hβ hβ1 hLρ]
    _ = (((1 / (2 * π) : ℝ)) : ℂ)
          * ∫ u : ℝ, ectrInt χ z1 z2 X r ρ (eps2 - ρ.re) u := by
        rw [ectrInt_line_eq_Ghat χ z1 z2 X r hLρ (eps2_sub_re_ne_zero hβ)]
lemma tsum_Sterm_eq_integral_shift_principal {N : ℕ} [NeZero N]
    {z1 z2 X : ℝ} (hz1 : 0 < z1) (hz12 : z1 < z2)
    (hX1 : 1 ≤ X) {r : ℕ} (hr : Squarefree r) {ρ : ℂ} (hβ : 99/100 ≤ ρ.re)
    (hβ1 : ρ.re ≤ 1) (hρ1 : ρ ≠ 1)
    (hLρ : DirichletCharacter.LFunction (1 : DirichletCharacter ℂ N) ρ = 0) :
    ∑' n : ℕ, Sterm (1 : DirichletCharacter ℂ N) z1 z2 X r ρ n
      = (((1 / (2 * π) : ℝ)) : ℂ)
          * (∫ u : ℝ, ectrInt (1 : DirichletCharacter ℂ N) z1 z2 X r ρ (eps2 - ρ.re) u)
        + Complex.Gamma (1 - ρ) * (X : ℂ) ^ ((1 : ℂ) - ρ) * ((N.totient : ℂ) / N)
          * Mr (1 : DirichletCharacter ℂ N) z1 z2 r 1 := by
  have hX0 : (0 : ℝ) < X := by linarith
  have hπ0 : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hπ : (((1 / (2 * π) : ℝ)) : ℂ) * (2 * (π : ℂ)) = 1 := by
    push_cast
    field_simp
  calc ∑' n : ℕ, Sterm (1 : DirichletCharacter ℂ N) z1 z2 X r ρ n
      = (((1 / (2 * π) : ℝ)) : ℂ)
          * ∫ u : ℝ, ectrInt (1 : DirichletCharacter ℂ N) z1 z2 X r ρ 3 u :=
        anchor_identity _ hz1 hz12 hX0 hr (by linarith)
    _ = (((1 / (2 * π) : ℝ)) : ℂ)
          * ∫ u : ℝ, Ghat (1 : DirichletCharacter ℂ N) z1 z2 X r ρ
              (((3 : ℝ) : ℂ) + (u : ℂ) * Complex.I) := by
        rw [ectrInt_line_eq_Ghat _ z1 z2 X r hLρ (by norm_num : (3 : ℝ) ≠ 0)]
    _ = (((1 / (2 * π) : ℝ)) : ℂ)
          * ((∫ u : ℝ, Ghat (1 : DirichletCharacter ℂ N) z1 z2 X r ρ
              (((eps2 - ρ.re : ℝ) : ℂ) + (u : ℂ) * Complex.I))
            + 2 * (π : ℂ) * (Complex.Gamma (1 - ρ) * (X : ℂ) ^ ((1 : ℂ) - ρ)
              * ((N.totient : ℂ) / N) * Mr (1 : DirichletCharacter ℂ N) z1 z2 r 1)) := by
        rw [Ghat_line_shift_principal hz1 hz12 hX1 hr hβ hβ1 hρ1 hLρ]
    _ = (((1 / (2 * π) : ℝ)) : ℂ)
          * (∫ u : ℝ, ectrInt (1 : DirichletCharacter ℂ N) z1 z2 X r ρ (eps2 - ρ.re) u)
        + Complex.Gamma (1 - ρ) * (X : ℂ) ^ ((1 : ℂ) - ρ) * ((N.totient : ℂ) / N)
          * Mr (1 : DirichletCharacter ℂ N) z1 z2 r 1 := by
        rw [ectrInt_line_eq_Ghat _ z1 z2 X r hLρ (eps2_sub_re_ne_zero hβ), mul_add,
          ← mul_assoc, hπ, one_mul]
theorem detection_identity_all {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    {D : ℝ} (hD1 : 1 < D)
    {ρ : ℂ} (hβ : 99/100 ≤ ρ.re) (hβ1 : ρ.re ≤ 1) (hρ1 : χ = 1 → ρ ≠ 1)
    (hLρ : DirichletCharacter.LFunction χ ρ = 0) :
    Fdet χ (z1par D) (z2par D) (Rpar D) (Xpar D) ρ
        + ((Real.exp (-1 / Xpar D) * P1 N (Rpar D) : ℝ) : ℂ)
      = Ectr χ (z1par D) (z2par D) (Rpar D) (Xpar D) ρ
        + Epole χ (z1par D) (z2par D) (Rpar D) (Xpar D) ρ := by
  have hD0 : (0 : ℝ) < D := by linarith
  have hz1pos : 0 < z1par D := Real.rpow_pos_of_pos hD0 _
  have hz11 : 1 ≤ z1par D := by
    rw [z1par]
    calc (1 : ℝ) = D ^ (0 : ℝ) := (Real.rpow_zero D).symm
      _ ≤ D ^ (31/50 : ℝ) := Real.rpow_le_rpow_of_exponent_le hD1.le (by norm_num)
  have hz12 : z1par D < z2par D := by
    rw [z1par, z2par]
    exact Real.rpow_lt_rpow_of_exponent_lt hD1 (by norm_num)
  have hX1 : 1 ≤ Xpar D := by
    rw [Xpar]
    calc (1 : ℝ) = D ^ (0 : ℝ) := (Real.rpow_zero D).symm
      _ ≤ D ^ (6/5 : ℝ) := Real.rpow_le_rpow_of_exponent_le hD1.le (by norm_num)
  have hX0 : (0 : ℝ) < Xpar D := by linarith
  have hρ0 : (0 : ℝ) ≤ ρ.re := by linarith
  have hsummable : ∀ r ∈ Rset N (Rpar D),
      Summable (fun n : ℕ => ((r : ℂ))⁻¹ * Sterm χ (z1par D) (z2par D) (Xpar D) r ρ n) := by
    intro r hrmem
    obtain ⟨⟨hr1, -⟩, -, -⟩ := mem_Rset.mp hrmem
    exact (summable_Sterm χ hz1pos hz12 hX0 (by omega) hρ0).mul_left _
  have hpre : Fdet χ (z1par D) (z2par D) (Rpar D) (Xpar D) ρ
        + ((Real.exp (-1 / Xpar D) * P1 N (Rpar D) : ℝ) : ℂ)
      = ∑ r ∈ Rset N (Rpar D),
          ∑' n : ℕ, ((r : ℂ))⁻¹ * Sterm χ (z1par D) (z2par D) (Xpar D) r ρ n := by
    calc Fdet χ (z1par D) (z2par D) (Rpar D) (Xpar D) ρ
          + ((Real.exp (-1 / Xpar D) * P1 N (Rpar D) : ℝ) : ℂ)
        = ∑' n : ℕ, ((bvA (z1par D) (z2par D) n * Pfun N (Rpar D) n
              * Real.exp (-(n : ℝ) / Xpar D) : ℝ) : ℂ) * χ n * (n : ℂ) ^ (-ρ) :=
          (tsum_detector_split χ hz11 hz12 hX0 hρ0).symm
      _ = ∑' n : ℕ, ∑ r ∈ Rset N (Rpar D),
            ((r : ℂ))⁻¹ * Sterm χ (z1par D) (z2par D) (Xpar D) r ρ n :=
          tsum_congr fun n =>
            (sum_Rset_Sterm χ (z1par D) (z2par D) (Rpar D) (Xpar D) ρ n).symm
      _ = ∑ r ∈ Rset N (Rpar D),
            ∑' n : ℕ, ((r : ℂ))⁻¹ * Sterm χ (z1par D) (z2par D) (Xpar D) r ρ n :=
          Summable.tsum_finsetSum hsummable
  rw [hpre]
  by_cases hχ : χ = 1
  · subst hχ
    have hρ1' : ρ ≠ 1 := hρ1 rfl
    calc ∑ r ∈ Rset N (Rpar D),
          ∑' n : ℕ, ((r : ℂ))⁻¹ * Sterm (1 : DirichletCharacter ℂ N) (z1par D) (z2par D)
            (Xpar D) r ρ n
        = ∑ r ∈ Rset N (Rpar D), (((r : ℂ))⁻¹
            * ((((1 / (2 * π) : ℝ)) : ℂ)
              * ∫ u : ℝ, ectrInt (1 : DirichletCharacter ℂ N) (z1par D) (z2par D) (Xpar D)
                  r ρ (eps2 - ρ.re) u)
            + ((r : ℂ))⁻¹ * (Complex.Gamma (1 - ρ) * (Xpar D : ℂ) ^ ((1 : ℂ) - ρ)
              * ((N.totient : ℂ) / N)
              * Mr (1 : DirichletCharacter ℂ N) (z1par D) (z2par D) r 1)) := by
          refine Finset.sum_congr rfl fun r hrmem => ?_
          obtain ⟨-, hsq, -⟩ := mem_Rset.mp hrmem
          rw [tsum_mul_left,
            tsum_Sterm_eq_integral_shift_principal hz1pos hz12 hX1 hsq hβ hβ1 hρ1' hLρ,
            mul_add]
      _ = Ectr (1 : DirichletCharacter ℂ N) (z1par D) (z2par D) (Rpar D) (Xpar D) ρ
          + Epole (1 : DirichletCharacter ℂ N) (z1par D) (z2par D) (Rpar D) (Xpar D) ρ := by
          rw [Finset.sum_add_distrib, Ectr, Epole, if_pos rfl, Finset.mul_sum, Finset.mul_sum]
          congr 1
          · exact Finset.sum_congr rfl fun r _ => by ring
          · exact Finset.sum_congr rfl fun r _ => by ring
  · calc ∑ r ∈ Rset N (Rpar D),
          ∑' n : ℕ, ((r : ℂ))⁻¹ * Sterm χ (z1par D) (z2par D) (Xpar D) r ρ n
        = ∑ r ∈ Rset N (Rpar D), ((r : ℂ))⁻¹
            * ((((1 / (2 * π) : ℝ)) : ℂ)
              * ∫ u : ℝ, ectrInt χ (z1par D) (z2par D) (Xpar D) r ρ (eps2 - ρ.re) u) := by
          refine Finset.sum_congr rfl fun r hrmem => ?_
          obtain ⟨-, hsq, -⟩ := mem_Rset.mp hrmem
          rw [tsum_mul_left,
            tsum_Sterm_eq_integral_shift hχ hz1pos hz12 hX1 hsq hβ hβ1 hLρ]
      _ = Ectr χ (z1par D) (z2par D) (Rpar D) (Xpar D) ρ := by
          rw [Ectr, Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ => ?_
          ring
      _ = Ectr χ (z1par D) (z2par D) (Rpar D) (Xpar D) ρ
          + Epole χ (z1par D) (z2par D) (Rpar D) (Xpar D) ρ := by
          rw [Epole_eq_zero hχ, add_zero]
theorem detection_estimate_all (Ct : ℝ) (hCt1 : 1 ≤ Ct) (hPW : ∀ m : ℕ, m ≠ 0 → (2 : ℝ) ^ m.primeFactors.card ≤ Ct * (m : ℝ) ^ ((1 : ℝ) / 800)) {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    {D : ℝ} (hD1 : 1 < D)
    (hLD : 200 ≤ Real.log D) {ρ : ℂ} (hβ : 99/100 ≤ ρ.re) (hβ1 : ρ.re ≤ 1)
    (hDN : (N : ℝ) * (|ρ.im| + 2) ≤ D)
    (hT1 : 2 * 10 ^ 14 * Ct * Real.log D ≤ D ^ (79/4000 : ℝ))
    (hρ1 : χ = 1 → ρ ≠ 1)
    (hLρ : DirichletCharacter.LFunction χ ρ = 0) :
    DetectionEstimate χ (z1par D) (z2par D) (Rpar D) (Xpar D) ρ := by
  rw [DetectionEstimate, detection_identity_all χ hD1 hβ hβ1 hρ1 hLρ, add_sub_cancel_right]
  exact norm_Ectr_le (Ct := Ct) (hCt1 := hCt1) (hPW := hPW) χ hD1 hLD hβ hβ1 hDN hT1
end DetectionShift
end Carmichael
end
section
namespace Carmichael
namespace GramFunction
open Complex MeasureTheory Detector DetectionShift
open scoped Real ComplexConjugate
end GramFunction
end Carmichael
end
section
namespace Carmichael
open Complex Finset Filter Set Metric
open scoped Topology
section Helpers
lemma norm_le_abs_re_add_abs_im (z : ℂ) : ‖z‖ ≤ |z.re| + |z.im| := by
  calc ‖z‖ = ‖(z.re : ℂ) + z.im * I‖ := by rw [Complex.re_add_im]
    _ ≤ ‖(z.re : ℂ)‖ + ‖(z.im : ℂ) * I‖ := norm_add_le _ _
    _ = |z.re| + |z.im| := by simp
end Helpers
section Generic
theorem finite_zeros_inter_compact {f : ℂ → ℂ} (hf : Differentiable ℂ f) {w : ℂ}
    (hw : f w ≠ 0) {S : Set ℂ} (hS : IsCompact S) : {s ∈ S | f s = 0}.Finite := by
  have hA : AnalyticOnNhd ℂ f Set.univ := fun z _ => hf.analyticAt z
  have hcod : f ⁻¹' {0}ᶜ ∈ Filter.codiscrete ℂ := hA.preimage_zero_mem_codiscrete hw
  obtain ⟨hopen, hdiscrete⟩ := mem_codiscrete'.mp hcod
  rw [Set.preimage_compl, compl_compl] at hdiscrete
  rw [Set.preimage_compl] at hopen
  have hzc : IsClosed (f ⁻¹' {0}) := by
    rw [← compl_compl (f ⁻¹' {0})]
    exact hopen.isClosed_compl
  have hset : {s ∈ S | f s = 0} = S ∩ f ⁻¹' {0} := by
    ext s; simp
  rw [hset]
  exact (hS.inter_right hzc).finite (hdiscrete.mono Set.inter_subset_right)
end Generic
section ZeroBox
variable {N : ℕ} [NeZero N]
lemma isCompact_box (σ T : ℝ) :
    IsCompact {s : ℂ | σ ≤ s.re ∧ s.re ≤ 1 ∧ |s.im| ≤ T} := by
  have hclosed : IsClosed {s : ℂ | σ ≤ s.re ∧ s.re ≤ 1 ∧ |s.im| ≤ T} := by
    have h1 : IsClosed {s : ℂ | σ ≤ s.re} := isClosed_le continuous_const Complex.continuous_re
    have h2 : IsClosed {s : ℂ | s.re ≤ 1} := isClosed_le Complex.continuous_re continuous_const
    have h3 : IsClosed {s : ℂ | |s.im| ≤ T} :=
      isClosed_le (continuous_abs.comp Complex.continuous_im) continuous_const
    have : {s : ℂ | σ ≤ s.re ∧ s.re ≤ 1 ∧ |s.im| ≤ T}
        = {s : ℂ | σ ≤ s.re} ∩ ({s : ℂ | s.re ≤ 1} ∩ {s : ℂ | |s.im| ≤ T}) := by
      ext s; simp
    rw [this]
    exact h1.inter (h2.inter h3)
  refine IsCompact.of_isClosed_subset (isCompact_closedBall (0:ℂ) (|σ| + 1 + |T|))
    hclosed ?_
  intro s hs
  obtain ⟨h1, h2, h3⟩ := hs
  simp only [mem_closedBall, dist_zero_right]
  have hre : |s.re| ≤ |σ| + 1 := by
    rcases abs_cases σ with ⟨hσ, _⟩ | ⟨hσ, _⟩ <;> rcases abs_cases s.re with ⟨hr, _⟩ | ⟨hr, _⟩ <;>
      linarith
  have him : |s.im| ≤ |T| := le_trans h3 (le_abs_self T)
  linarith [norm_le_abs_re_add_abs_im s]
def LZerosBox (χ : DirichletCharacter ℂ N) (σ T : ℝ) : Set ℂ :=
  {s : ℂ | σ ≤ s.re ∧ s.re ≤ 1 ∧ |s.im| ≤ T ∧ s ≠ 1 ∧ DirichletCharacter.LFunction χ s = 0}
noncomputable def eulerFactor (N : ℕ) (s : ℂ) : ℂ :=
  ∏ p ∈ N.primeFactors, (1 - (p : ℂ) ^ (-s))
lemma differentiable_eulerFactor (N : ℕ) : Differentiable ℂ (eulerFactor N) := by
  have heq : eulerFactor N = ∏ p ∈ N.primeFactors, fun s : ℂ => (1 - (p : ℂ) ^ (-s)) := by
    funext s
    rw [eulerFactor, Finset.prod_apply]
  rw [heq]
  apply Differentiable.finsetProd
  intro p _
  have hp0 : ((p : ℕ) : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.prime_of_mem_primeFactors ‹p ∈ N.primeFactors›).ne_zero
  exact (differentiable_const 1).sub ((differentiable_id.neg).const_cpow (Or.inl hp0))
lemma eulerFactor_ne_zero {N : ℕ} {s : ℂ} (hs : 0 < s.re) : eulerFactor N s ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro p hp
  have hp2 : 2 ≤ p := (Nat.prime_of_mem_primeFactors hp).two_le
  have hp0 : (0:ℝ) < (p:ℝ) := by positivity
  have hnorm : ‖(p : ℂ) ^ (-s)‖ < 1 := by
    rw [show ((p:ℕ):ℂ) = ((p:ℝ):ℂ) by push_cast; rfl,
      Complex.norm_cpow_eq_rpow_re_of_pos hp0]
    apply Real.rpow_lt_one_of_one_lt_of_neg
    · exact_mod_cast hp2.trans_lt' one_lt_two
    · simpa using hs
  intro h
  rw [sub_eq_zero] at h
  rw [← h] at hnorm
  simp at hnorm
theorem finite_LZerosBox (χ : DirichletCharacter ℂ N) (σ T : ℝ) :
    (LZerosBox χ σ T).Finite := by
  have hbox := isCompact_box σ T
  by_cases hχ : χ = 1
  ·
    subst hχ
    have hE : {s ∈ {s : ℂ | σ ≤ s.re ∧ s.re ≤ 1 ∧ |s.im| ≤ T} | eulerFactor N s = 0}.Finite :=
      finite_zeros_inter_compact (differentiable_eulerFactor N)
        (w := 2) (eulerFactor_ne_zero (by norm_num)) hbox
    have hZ : ({s : ℂ | σ ≤ s.re ∧ s.re ≤ 1 ∧ |s.im| ≤ T} ∩ riemannZetaZeros).Finite :=
      hbox.inter_riemannZetaZeros_finite
    apply (hE.union hZ).subset
    rintro s ⟨h1, h2, h3, h4, h5⟩
    have hLs : eulerFactor N s * riemannZeta s = 0 := by
      rw [eulerFactor, ← DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta h4]
      exact h5
    rcases mul_eq_zero.mp hLs with h | h
    · exact Or.inl ⟨⟨h1, h2, h3⟩, h⟩
    · exact Or.inr ⟨⟨h1, h2, h3⟩, h⟩
  ·
    have hL2 : DirichletCharacter.LFunction χ 2 ≠ 0 := by
      intro h
      have := one_third_le_norm_LFunction_of_two_le_re χ (s := 2) (by norm_num)
      rw [h, norm_zero] at this
      linarith
    apply (finite_zeros_inter_compact (DirichletCharacter.differentiable_LFunction hχ)
      hL2 hbox).subset
    rintro s ⟨h1, h2, h3, _, h5⟩
    exact ⟨⟨h1, h2, h3⟩, h5⟩
noncomputable def zeroFinset (χ : DirichletCharacter ℂ N) (σ T : ℝ) : Finset ℂ :=
  (finite_LZerosBox χ σ T).toFinset
@[simp] lemma mem_zeroFinset {χ : DirichletCharacter ℂ N} {σ T : ℝ} {ρ : ℂ} :
    ρ ∈ zeroFinset χ σ T ↔
      σ ≤ ρ.re ∧ ρ.re ≤ 1 ∧ |ρ.im| ≤ T ∧ ρ ≠ 1 ∧ DirichletCharacter.LFunction χ ρ = 0 := by
  rw [zeroFinset, Set.Finite.mem_toFinset]
  rfl
end ZeroBox
section Eta
end Eta
section Disks
end Disks
section BoxCount
end BoxCount
section Interface
end Interface
end Carmichael
end
section
namespace Carmichael
open Complex Finset Filter Set Metric
open scoped Topology
section Helpers
end Helpers
section ZeroDisk
variable {N : ℕ} [NeZero N]
end ZeroDisk
section Factorization
variable {N : ℕ} [NeZero N]
end Factorization
section AnalyticLog
end AnalyticLog
section BCSchwarz
end BCSchwarz
section Landau
variable {N : ℕ} [NeZero N]
end Landau
section GoodLine
variable {N : ℕ} [NeZero N]
end GoodLine
end Carmichael
end
section
open Complex Finset Metric Filter Carmichael
open ArithmeticFunction (vonMangoldt)
open scoped Classical
namespace Census
end Census
end
section
open Complex Finset Metric
open ArithmeticFunction (vonMangoldt)
open scoped Classical
namespace Carmichael
noncomputable section
section Series
variable {N : ℕ} [NeZero N]
end Series
end
end Carmichael
end
section
namespace Carmichael
open Complex Finset Set Metric intervalIntegral MeasureTheory Filter
open scoped Real Topology Interval
namespace EF
section Elementary
end Elementary
section IntegralHelpers
end IntegralHelpers
section Pigeonhole
end Pigeonhole
section SeriesSide
variable {N : ℕ}
section KerErrBounds
variable {y c T : ℝ}
end KerErrBounds
end SeriesSide
section Interchange
open scoped ArithmeticFunction
variable {N : ℕ} [NeZero N]
lemma ofReal_div_cpow {y : ℝ} (hy : 0 < y) {n : ℕ} (hn : 1 ≤ n) (s : ℂ) :
    (((y / n : ℝ)) : ℂ) ^ s = (y : ℂ) ^ s / (n : ℂ) ^ s := by
  have hn0 : (0:ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hnc : ((n : ℝ) : ℂ) = (n : ℂ) := by push_cast; rfl
  have key : (((y / n : ℝ)) : ℂ) ^ s * (n : ℂ) ^ s = (y : ℂ) ^ s := by
    rw [← hnc, ← Complex.mul_cpow_ofReal_nonneg (by positivity) hn0.le]
    congr 2
    push_cast
    rw [div_mul_cancel₀]
    exact_mod_cast hn0.ne'
  have hne : (n : ℂ) ^ s ≠ 0 := by
    intro h
    rcases (Complex.cpow_eq_zero_iff _ _).mp h with ⟨h1, _⟩
    have : (n : ℂ) ≠ 0 := by exact_mod_cast hn0.ne'
    exact this h1
  field_simp [hne] at key ⊢
  linear_combination key
end Interchange
section GenericDisk
namespace DiskData
variable {f : ℂ → ℂ} {A : ℝ}
end DiskData
end GenericDisk
section RectResidue
end RectResidue
section Strip
end Strip
section Chain
end Chain
section BoxZeros
end BoxZeros
section WeightLemma
end WeightLemma
section SigmaPigeonhole
end SigmaPigeonhole
section LeftEdge
end LeftEdge
section Conjugation
end Conjugation
section HorizEdge
end HorizEdge
section RightEdge
open scoped ArithmeticFunction
variable {N : ℕ} [NeZero N]
end RightEdge
section Instances
variable {N : ℕ} [NeZero N]
end Instances
section Toolkit
end Toolkit
section AssemblyNeOne
variable {N : ℕ} [NeZero N]
end AssemblyNeOne
section GFun
end GFun
section EtaZeta
end EtaZeta
section SinBound
end SinBound
section AssemblyZeta
end AssemblyZeta
section Combined
open scoped Classical
end Combined
end EF
end Carmichael
end
section
namespace Carmichael
namespace Representatives
open Complex Finset Metric
open scoped Classical
noncomputable section
variable {d : ℕ} [NeZero d]
lemma two_le_scale {t : ℝ} (ht : 0 ≤ t) : (2 : ℝ) ≤ (d : ℝ) * (t + 2) := by
  have hd : (1 : ℝ) ≤ (d : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne d)
  nlinarith
def idx (d : ℕ) (t : ℝ) (ρ : ℂ) : ℕ := ⌊(ρ.im + t) * Real.log ((d : ℝ) * (t + 2))⌋₊
def Qpar (d : ℕ) (t : ℝ) : ℕ := ⌊2 * t * Real.log ((d : ℝ) * (t + 2))⌋₊
def cell (χ : DirichletCharacter ℂ d) (σ t : ℝ) (good : ℂ → Prop) (m : ℕ) : Finset ℂ :=
  (zeroFinset χ σ t).filter (fun ρ : ℂ => good ρ ∧ idx d t ρ = m)
def rep (χ : DirichletCharacter ℂ d) (σ t : ℝ) (good : ℂ → Prop) (m : ℕ) : ℂ :=
  if h : (cell χ σ t good m).Nonempty then h.choose else 0
def repIndex (σ t : ℝ) (𝒳 : Finset (DirichletCharacter ℂ d)) (good : ℂ → Prop)
    (par : ℕ) : Finset (DirichletCharacter ℂ d × ℕ) :=
  (𝒳 ×ˢ Finset.range (Qpar d t + 1)).filter
    (fun p => (cell p.1 σ t good p.2).Nonempty ∧ p.2 % 2 = par)
lemma mem_cell {χ : DirichletCharacter ℂ d} {σ t : ℝ} {good : ℂ → Prop} {m : ℕ} {ρ : ℂ} :
    ρ ∈ cell χ σ t good m ↔ ρ ∈ zeroFinset χ σ t ∧ good ρ ∧ idx d t ρ = m := by
  rw [cell, Finset.mem_filter]
lemma rep_mem_cell {χ : DirichletCharacter ℂ d} {σ t : ℝ} {good : ℂ → Prop} {m : ℕ}
    (h : (cell χ σ t good m).Nonempty) : rep χ σ t good m ∈ cell χ σ t good m := by
  rw [rep, dif_pos h]
  exact h.choose_spec
lemma mem_repIndex {σ t : ℝ} {𝒳 : Finset (DirichletCharacter ℂ d)} {good : ℂ → Prop}
    {par : ℕ} {p : DirichletCharacter ℂ d × ℕ} :
    p ∈ repIndex σ t 𝒳 good par ↔
      p.1 ∈ 𝒳 ∧ p.2 ≤ Qpar d t ∧ (cell p.1 σ t good p.2).Nonempty ∧ p.2 % 2 = par := by
  rw [repIndex, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Nat.lt_succ_iff]
  tauto
lemma rep_mem_cell_of_mem {σ t : ℝ} {𝒳 : Finset (DirichletCharacter ℂ d)} {good : ℂ → Prop}
    {par : ℕ} {p : DirichletCharacter ℂ d × ℕ} (hp : p ∈ repIndex σ t 𝒳 good par) :
    rep p.1 σ t good p.2 ∈ cell p.1 σ t good p.2 :=
  rep_mem_cell (mem_repIndex.mp hp).2.2.1
lemma rep_mem_zeroFinset {σ t : ℝ} {𝒳 : Finset (DirichletCharacter ℂ d)} {good : ℂ → Prop}
    {par : ℕ} {p : DirichletCharacter ℂ d × ℕ} (hp : p ∈ repIndex σ t 𝒳 good par) :
    rep p.1 σ t good p.2 ∈ zeroFinset p.1 σ t :=
  (mem_cell.mp (rep_mem_cell_of_mem hp)).1
lemma good_rep {σ t : ℝ} {𝒳 : Finset (DirichletCharacter ℂ d)} {good : ℂ → Prop}
    {par : ℕ} {p : DirichletCharacter ℂ d × ℕ} (hp : p ∈ repIndex σ t 𝒳 good par) :
    good (rep p.1 σ t good p.2) :=
  (mem_cell.mp (rep_mem_cell_of_mem hp)).2.1
open Detector in
theorem norm_Fdet_ge_half_P1 {N : ℕ} [NeZero N] {D σ : ℝ} (hD1 : 1 < D)
    (hL : 200 ≤ Real.log D) (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1)
    {χ : DirichletCharacter ℂ N} {ρ : ℂ} (hβ : σ ≤ ρ.re) (hβ1 : ρ.re ≤ 1)
    (hγ : χ = 1 → Lambda0 D σ (Real.log (3200 * Real.exp 1 * 60)) ≤ |ρ.im|)
    (hdet : DetectionEstimate χ (z1par D) (z2par D) (Rpar D) (Xpar D) ρ) :
    P1 N (Rpar D) / 2 ≤ ‖Fdet χ (z1par D) (z2par D) (Rpar D) (Xpar D) ρ‖ := by
  have hD0 : (0 : ℝ) < D := by linarith
  have hP0 : 0 ≤ P1 N (Rpar D) := P1_nonneg N (Rpar D)
  have hEp : ‖Epole χ (z1par D) (z2par D) (Rpar D) (Xpar D) ρ‖
      ≤ P1 N (Rpar D) / 8 := by
    by_cases h1 : χ = 1
    · subst h1
      exact norm_Epole_le' hD1 hL hσ1 hσ0 (by norm_num)
        (fun z hz0 hz1 hz2 => norm_Gamma_le_exp_neg_im z hz0 hz1 hz2) hβ hβ1 (hγ rfl)
    · rw [Epole_eq_zero h1, norm_zero]
      linarith only [hP0]
  have hdet' : ‖Fdet χ (z1par D) (z2par D) (Rpar D) (Xpar D) ρ
      + ((Real.exp (-1 / Xpar D) * P1 N (Rpar D) : ℝ) : ℂ)
      - Epole χ (z1par D) (z2par D) (Rpar D) (Xpar D) ρ‖
      ≤ P1 N (Rpar D) / 8 := hdet
  have hX4 : (4 : ℝ) ≤ Xpar D := by
    have hD4 : (4 : ℝ) ≤ D := by
      have h1 : Real.exp 200 ≤ Real.exp (Real.log D) := Real.exp_le_exp.mpr hL
      rw [Real.exp_log hD0] at h1
      have h2 : (201 : ℝ) ≤ Real.exp 200 := by
        have := Real.add_one_le_exp (200 : ℝ)
        linarith
      linarith
    calc (4 : ℝ) ≤ D := hD4
      _ = D ^ (1 : ℝ) := (Real.rpow_one D).symm
      _ ≤ D ^ (6/5 : ℝ) := Real.rpow_le_rpow_of_exponent_le hD1.le (by norm_num)
  have hexp : (3/4 : ℝ) ≤ Real.exp (-1 / Xpar D) := by
    have h1 : -1 / Xpar D + 1 ≤ Real.exp (-1 / Xpar D) := Real.add_one_le_exp _
    have h2 : 1 / Xpar D ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hX4
    have h3 : -1 / Xpar D = -(1 / Xpar D) := by ring
    linarith
  have hc : ‖((Real.exp (-1 / Xpar D) * P1 N (Rpar D) : ℝ) : ℂ)‖
      = Real.exp (-1 / Xpar D) * P1 N (Rpar D) := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
    exact mul_nonneg (Real.exp_pos _).le hP0
  set F := Fdet χ (z1par D) (z2par D) (Rpar D) (Xpar D) ρ with hFdef
  set E := Epole χ (z1par D) (z2par D) (Rpar D) (Xpar D) ρ with hEdef
  set c := ((Real.exp (-1 / Xpar D) * P1 N (Rpar D) : ℝ) : ℂ) with hcdef
  have htri : ‖c‖ ≤ ‖F + c - E‖ + ‖F‖ + ‖E‖ := by
    calc ‖c‖ = ‖((F + c - E) - F) + E‖ := by
          rw [show ((F + c - E) - F) + E = c from by ring]
      _ ≤ ‖(F + c - E) - F‖ + ‖E‖ := norm_add_le _ _
      _ ≤ (‖F + c - E‖ + ‖F‖) + ‖E‖ := add_le_add (norm_sub_le _ _) le_rfl
  have h34 : (3/4 : ℝ) * P1 N (Rpar D)
      ≤ Real.exp (-1 / Xpar D) * P1 N (Rpar D) :=
    mul_le_mul_of_nonneg_right hexp hP0
  linarith only [htri, hc, h34, hdet', hEp]
open Detector DetectionShift in
theorem rep_detect_QR (Ct : ℝ) (hCt1 : 1 ≤ Ct) (hPW : ∀ m : ℕ, m ≠ 0 → (2 : ℝ) ^ m.primeFactors.card ≤ Ct * (m : ℝ) ^ ((1 : ℝ) / 800)) {σ t : ℝ} (hσ : 99/100 ≤ σ) (hσ1 : σ ≤ 1) (ht : 0 ≤ t)
    (hLD : 200 ≤ Real.log ((d : ℝ) * (t + 2)))
    (hT1 : 2 * 10 ^ 14 * Ct * Real.log ((d : ℝ) * (t + 2))
      ≤ ((d : ℝ) * (t + 2)) ^ (79/4000 : ℝ))
    {𝒳 : Finset (DirichletCharacter ℂ d)} {good : ℂ → Prop} {par : ℕ}
    {p : DirichletCharacter ℂ d × ℕ} (hp : p ∈ repIndex σ t 𝒳 good par)
    (hγ : p.1 = 1 → Lambda0 ((d : ℝ) * (t + 2)) σ (Real.log (3200 * Real.exp 1 * 60))
      ≤ |(rep p.1 σ t good p.2).im|) :
    (1/400) * QR d (Rpar ((d : ℝ) * (t + 2))) * Real.log ((d : ℝ) * (t + 2))
      ≤ ‖Fdet p.1 (z1par ((d : ℝ) * (t + 2))) (z2par ((d : ℝ) * (t + 2)))
          (Rpar ((d : ℝ) * (t + 2))) (Xpar ((d : ℝ) * (t + 2))) (rep p.1 σ t good p.2)‖ := by
  have hD1 : (1 : ℝ) < (d : ℝ) * (t + 2) := by linarith [two_le_scale (d := d) ht]
  have hD0 : (0 : ℝ) < (d : ℝ) * (t + 2) := by linarith
  obtain ⟨hβ, hβ1, him, hne1, hLρ⟩ := mem_zeroFinset.mp (rep_mem_zeroFinset hp)
  have hDN : (d : ℝ) * (|(rep p.1 σ t good p.2).im| + 2) ≤ (d : ℝ) * (t + 2) := by
    have hd : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
    exact mul_le_mul_of_nonneg_left (by linarith) hd
  have hdet := detection_estimate_all (Ct := Ct) (hCt1 := hCt1) (hPW := hPW) p.1 hD1 hLD (le_trans hσ hβ) hβ1 hDN hT1
    (fun _ => hne1) hLρ
  have hhalf := norm_Fdet_ge_half_P1 hD1 hLD (by linarith) hσ1 hβ hβ1 hγ hdet
  have hP1 := P1_lower_QR d hD0
  linarith
open Detector DetectionShift in
theorem rep_detect_QR_of_good (Ct : ℝ) (hCt1 : 1 ≤ Ct) (hPW : ∀ m : ℕ, m ≠ 0 → (2 : ℝ) ^ m.primeFactors.card ≤ Ct * (m : ℝ) ^ ((1 : ℝ) / 800)) {σ t : ℝ} (hσ : 99/100 ≤ σ) (hσ1 : σ ≤ 1) (ht : 0 ≤ t)
    (hLD : 200 ≤ Real.log ((d : ℝ) * (t + 2)))
    (hT1 : 2 * 10 ^ 14 * Ct * Real.log ((d : ℝ) * (t + 2))
      ≤ ((d : ℝ) * (t + 2)) ^ (79/4000 : ℝ))
    {𝒳 : Finset (DirichletCharacter ℂ d)} {good : ℂ → Prop}
    (hgood : ∀ χ ∈ 𝒳, χ = 1 → ∀ ρ : ℂ, good ρ →
      Lambda0 ((d : ℝ) * (t + 2)) σ (Real.log (3200 * Real.exp 1 * 60)) ≤ |ρ.im|)
    {par : ℕ} {p : DirichletCharacter ℂ d × ℕ} (hp : p ∈ repIndex σ t 𝒳 good par) :
    (1/400) * QR d (Rpar ((d : ℝ) * (t + 2))) * Real.log ((d : ℝ) * (t + 2))
      ≤ ‖Fdet p.1 (z1par ((d : ℝ) * (t + 2))) (z2par ((d : ℝ) * (t + 2)))
          (Rpar ((d : ℝ) * (t + 2))) (Xpar ((d : ℝ) * (t + 2))) (rep p.1 σ t good p.2)‖ :=
  rep_detect_QR (Ct := Ct) (hCt1 := hCt1) (hPW := hPW) hσ hσ1 ht hLD hT1 hp
    (fun h1 => hgood p.1 (mem_repIndex.mp hp).1 h1 _ (good_rep hp))
end
end Representatives
end Carmichael
end
section
namespace Carmichael
namespace BVL2
open Finset ArithmeticFunction
open scoped Real ArithmeticFunction.Moebius
section Frozen
open Detector
end Frozen
section FrozenStar
open Detector
end FrozenStar
section SigmaExtension
end SigmaExtension
section SigmaMain
end SigmaMain
section Diagonalisation
open Detector
end Diagonalisation
section UncondStar
open Detector
end UncondStar
end BVL2
end Carmichael
end
section
namespace Carmichael
end Carmichael
end
section
namespace Carmichael
open Complex Set
end Carmichael
end
section
namespace Carmichael
namespace ZetaZeroFree
open Complex Finset Metric
open ArithmeticFunction (vonMangoldt)
open scoped Classical ArithmeticFunction
end ZetaZeroFree
open ZetaZeroFree
end Carmichael
end
section
section
open Finset Interval MeasureTheory
variable {𝕜 : Type*} [RCLike 𝕜] {f : ℝ → 𝕜} {a b : ℝ}
end
end
section
namespace Mertens
open Real Finset Filter Asymptotics
open ArithmeticFunction hiding log
end Mertens
end
section
namespace Carmichael
namespace ZeroDensity
open Complex Finset Detector DetectionShift GramFunction Representatives
open scoped Classical Real ComplexConjugate
noncomputable section
section ParitySystem
variable {d : ℕ} [NeZero d]
end ParitySystem
section Mertens
open ArithmeticFunction
end Mertens
end
end ZeroDensity
end Carmichael
end
theorem OMA.solution : OMA.R_Erdos1057_erdos_1057_variants_agp_infinite_R1_H2_R3_H1_R1_H1_R1_H1_R1_H2_R1.H1 :=
  fun Ct hCt1 hPW {d} _ {σ t} => Carmichael.Representatives.rep_detect_QR_of_good (d := d) (Ct := Ct) (hCt1 := hCt1) (hPW := hPW) (σ := σ) (t := t)
