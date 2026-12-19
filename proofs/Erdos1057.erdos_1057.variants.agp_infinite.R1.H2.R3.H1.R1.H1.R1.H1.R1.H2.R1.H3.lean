import OMAReductions.R_Erdos1057_erdos_1057_variants_agp_infinite_R1_H2_R3_H1_R1_H1_R1_H1_R1_H2_R1

/-!
Step of `Erdos1057.erdos_1057.variants.agp_infinite.R1.H2.R3.H1.R1.H1.R1.H1.R1.H2.R1` (the parity-system count): `H3`, the bound on one row of the Gram matrix of a parity system.

Attribution: the mathematics and the Lean code are the work of the GitHub user jdb19937,
repository https://github.com/jdb19937/carmichael (commit 90765b6f, `ZeroDensity.gram_row_le` and its dependencies),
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
noncomputable def Xpar (D : ℝ) : ℝ := D ^ (6/5 : ℝ)
noncomputable def ellpar (D : ℝ) : ℝ := (1/100) * Real.log D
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
noncomputable def fmp (n : ℕ) : ℝ := (μ n : ℝ) * (n.totient : ℝ)
noncomputable def psi (r n : ℕ) : ℝ := fmp (Nat.gcd r n)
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
lemma fmp_prod_primeFactors {m : ℕ} (hm : Squarefree m) :
    fmp m = ∏ p ∈ m.primeFactors, fmp p := by
  conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hm]
  rw [← fmpA_apply,
    ArithmeticFunction.IsMultiplicative.map_prod_of_subset_primeFactors fmpA_mult m _
      Finset.Subset.rfl]
  exact Finset.prod_congr rfl fun p _ => fmpA_apply p
lemma totient_squarefree_prod {r : ℕ} (hr : Squarefree r) :
    (r.totient : ℝ) = ∏ p ∈ r.primeFactors, ((p : ℝ) - 1) := by
  conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hr]
  rw [← phiA_apply,
    ArithmeticFunction.IsMultiplicative.map_prod_of_subset_primeFactors phiA_mult r _
      Finset.Subset.rfl]
  refine Finset.prod_congr rfl fun p hp => ?_
  have hp' := Nat.prime_of_mem_primeFactors hp
  rw [phiA_apply, Nat.totient_prime hp', Nat.cast_sub hp'.one_lt.le, Nat.cast_one]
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
noncomputable def hPrime (r r' p : ℕ) : ℝ :=
  (if p ∣ r then fmp p else 1) * (if p ∣ r' then fmp p else 1) - 1
noncomputable def hBV (r r' δ : ℕ) : ℝ :=
  if Squarefree δ then ∏ p ∈ δ.primeFactors, hPrime r r' p else 0
lemma psi_eq_prod {r n : ℕ} (hr : Squarefree r) (hn : n ≠ 0) :
    psi r n = ∏ p ∈ n.primeFactors, (if p ∣ r then fmp p else 1) := by
  classical
  have hgcd_sf : Squarefree (Nat.gcd r n) :=
    Squarefree.squarefree_of_dvd (Nat.gcd_dvd_left r n) hr
  have hset : n.primeFactors.filter (fun p => p ∣ r) = r.primeFactors ∩ n.primeFactors := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_inter, Nat.mem_primeFactors]
    constructor
    · rintro ⟨⟨hp, hpn, -⟩, hpr⟩
      exact ⟨⟨hp, hpr, hr.ne_zero⟩, hp, hpn, hn⟩
    · rintro ⟨⟨hp, hpr, -⟩, -, hpn, -⟩
      exact ⟨⟨hp, hpn, hn⟩, hpr⟩
  rw [psi, fmp_prod_primeFactors hgcd_sf, Nat.primeFactors_gcd hr.ne_zero hn, ← hset,
    Finset.prod_filter]
theorem psi_mul_psi_eq_sum_hBV {r r' n : ℕ} (hr : Squarefree r) (hr' : Squarefree r')
    (hn : n ≠ 0) :
    psi r n * psi r' n = ∑ δ ∈ n.divisors, hBV r r' δ := by
  simp only [hBV]
  rw [sum_divisors_ite_squarefree_prod hn (hPrime r r'), psi_eq_prod hr hn,
    psi_eq_prod hr' hn, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun p _ => by rw [hPrime]; ring
theorem sum_hBV_div_eq {r r' : ℕ} (hr : Squarefree r) (hr' : Squarefree r') :
    ∑ δ ∈ (r * r').divisors, hBV r r' δ / δ
      = if r = r' then (r.totient : ℝ) else 0 := by
  classical
  have hr0 : r ≠ 0 := hr.ne_zero
  have hr'0 : r' ≠ 0 := hr'.ne_zero
  have hrr'0 : r * r' ≠ 0 := mul_ne_zero hr0 hr'0
  have hterm : ∀ δ ∈ (r * r').divisors, hBV r r' δ / δ
      = if Squarefree δ then ∏ p ∈ δ.primeFactors, (hPrime r r' p / p) else 0 := by
    intro δ hδ
    rw [hBV]
    split_ifs with hsf
    · rw [Finset.prod_div_distrib]
      congr 1
      rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hsf]
    · exact zero_div _
  rw [Finset.sum_congr rfl hterm, sum_divisors_ite_squarefree_prod hrr'0,
    Nat.primeFactors_mul hr0 hr'0]
  by_cases heq : r = r'
  · subst heq
    rw [if_pos rfl, Finset.union_self, totient_squarefree_prod hr]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hp' := Nat.prime_of_mem_primeFactors hp
    have hpr : p ∣ r := Nat.dvd_of_mem_primeFactors hp
    have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp'.ne_zero
    rw [hPrime, if_pos hpr, fmp_prime hp']
    field_simp
    ring
  · rw [if_neg heq]
    have hne : r.primeFactors ≠ r'.primeFactors := by
      intro h
      apply heq
      rw [← Nat.prod_primeFactors_of_squarefree hr, ← Nat.prod_primeFactors_of_squarefree hr', h]
    obtain ⟨p, hp⟩ := Finset.symmDiff_nonempty.mpr hne
    rw [Finset.mem_symmDiff] at hp
    have hzero : ∀ q ∈ r.primeFactors ∪ r'.primeFactors,
        (q ∈ r.primeFactors ∧ q ∉ r'.primeFactors) ∨
          (q ∈ r'.primeFactors ∧ q ∉ r.primeFactors) →
        1 + hPrime r r' q / q = 0 := by
      intro q _ hq
      have hq' : q.Prime := by
        rcases hq with ⟨h1, -⟩ | ⟨h1, -⟩ <;> exact Nat.prime_of_mem_primeFactors h1
      have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast hq'.ne_zero
      rcases hq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hqr : q ∣ r := Nat.dvd_of_mem_primeFactors h1
        have hqr' : ¬ q ∣ r' := fun hd => h2 (Nat.mem_primeFactors.mpr ⟨hq', hd, hr'0⟩)
        rw [hPrime, if_pos hqr, if_neg hqr', fmp_prime hq', mul_one]
        field_simp
        ring
      · have hqr' : q ∣ r' := Nat.dvd_of_mem_primeFactors h1
        have hqr : ¬ q ∣ r := fun hd => h2 (Nat.mem_primeFactors.mpr ⟨hq', hd, hr0⟩)
        rw [hPrime, if_neg hqr, if_pos hqr', fmp_prime hq', one_mul]
        field_simp
        ring
    rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Finset.prod_eq_zero (Finset.mem_union_left _ h1)
        (hzero p (Finset.mem_union_left _ h1) (Or.inl ⟨h1, h2⟩))
    · exact Finset.prod_eq_zero (Finset.mem_union_right _ h1)
        (hzero p (Finset.mem_union_right _ h1) (Or.inr ⟨h1, h2⟩))
theorem sum_abs_hBV_le {r r' : ℕ} (hr : Squarefree r) (hr' : Squarefree r') :
    ∑ δ ∈ (r * r').divisors, |hBV r r' δ|
      ≤ (∏ p ∈ r.primeFactors, ((p : ℝ) + 1)) * ∏ p ∈ r'.primeFactors, ((p : ℝ) + 1) := by
  classical
  have hr0 : r ≠ 0 := hr.ne_zero
  have hr'0 : r' ≠ 0 := hr'.ne_zero
  have hrr'0 : r * r' ≠ 0 := mul_ne_zero hr0 hr'0
  have habs : ∀ δ, |hBV r r' δ|
      = if Squarefree δ then ∏ p ∈ δ.primeFactors, |hPrime r r' p| else 0 := by
    intro δ
    rw [hBV, apply_ite abs, abs_zero, Finset.abs_prod]
  rw [Finset.sum_congr rfl fun δ _ => habs δ, sum_divisors_ite_squarefree_prod hrr'0,
    Nat.primeFactors_mul hr0 hr'0]
  have hsub : r.primeFactors ∩ r'.primeFactors ⊆ r.primeFactors ∪ r'.primeFactors :=
    Finset.inter_subset_union
  have hUI : ∀ p ∈ (r.primeFactors ∪ r'.primeFactors) \ (r.primeFactors ∩ r'.primeFactors),
      1 + |hPrime r r' p| = (p : ℝ) + 1 := by
    intro p hp
    rw [Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter, not_and_or] at hp
    obtain ⟨hmem, hnot⟩ := hp
    have hp' : p.Prime := by
      rcases hmem with h | h <;> exact Nat.prime_of_mem_primeFactors h
    have hval : hPrime r r' p = -(p : ℝ) := by
      rcases hmem with h | h
      · have hpr : p ∣ r := Nat.dvd_of_mem_primeFactors h
        have hpr' : ¬ p ∣ r' := by
          intro hd
          rcases hnot with hn | hn
          · exact hn (Nat.mem_primeFactors.mpr ⟨hp', hpr, hr0⟩)
          · exact hn (Nat.mem_primeFactors.mpr ⟨hp', hd, hr'0⟩)
        rw [hPrime, if_pos hpr, if_neg hpr', fmp_prime hp', mul_one]
        ring
      · have hpr' : p ∣ r' := Nat.dvd_of_mem_primeFactors h
        have hpr : ¬ p ∣ r := by
          intro hd
          rcases hnot with hn | hn
          · exact hn (Nat.mem_primeFactors.mpr ⟨hp', hd, hr0⟩)
          · exact hn (Nat.mem_primeFactors.mpr ⟨hp', hpr', hr'0⟩)
        rw [hPrime, if_neg hpr, if_pos hpr', fmp_prime hp', one_mul]
        ring
    rw [hval, abs_neg, abs_of_nonneg (by positivity)]
    ring
  have hI : ∀ p ∈ r.primeFactors ∩ r'.primeFactors,
      1 + |hPrime r r' p| ≤ ((p : ℝ) + 1) * ((p : ℝ) + 1) := by
    intro p hp
    rw [Finset.mem_inter] at hp
    have hp' : p.Prime := Nat.prime_of_mem_primeFactors hp.1
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp'.two_le
    have hpr : p ∣ r := Nat.dvd_of_mem_primeFactors hp.1
    have hpr' : p ∣ r' := Nat.dvd_of_mem_primeFactors hp.2
    have hval : hPrime r r' p = ((p : ℝ) - 1) ^ 2 - 1 := by
      rw [hPrime, if_pos hpr, if_pos hpr', fmp_prime hp']
      ring
    rw [hval, abs_of_nonneg (by nlinarith)]
    nlinarith
  calc ∏ p ∈ r.primeFactors ∪ r'.primeFactors, (1 + |hPrime r r' p|)
      = (∏ p ∈ (r.primeFactors ∪ r'.primeFactors) \ (r.primeFactors ∩ r'.primeFactors),
          (1 + |hPrime r r' p|))
        * ∏ p ∈ r.primeFactors ∩ r'.primeFactors, (1 + |hPrime r r' p|) :=
        (Finset.prod_sdiff hsub).symm
    _ ≤ (∏ p ∈ (r.primeFactors ∪ r'.primeFactors) \ (r.primeFactors ∩ r'.primeFactors),
          ((p : ℝ) + 1))
        * ∏ p ∈ r.primeFactors ∩ r'.primeFactors, (((p : ℝ) + 1) * ((p : ℝ) + 1)) := by
        exact mul_le_mul (le_of_eq (Finset.prod_congr rfl hUI))
          (Finset.prod_le_prod (fun p _ => by positivity) hI)
          (Finset.prod_nonneg fun p _ => by positivity)
          (Finset.prod_nonneg fun p _ => by positivity)
    _ = ((∏ p ∈ (r.primeFactors ∪ r'.primeFactors) \ (r.primeFactors ∩ r'.primeFactors),
          ((p : ℝ) + 1))
        * ∏ p ∈ r.primeFactors ∩ r'.primeFactors, ((p : ℝ) + 1))
        * ∏ p ∈ r.primeFactors ∩ r'.primeFactors, ((p : ℝ) + 1) := by
        rw [Finset.prod_mul_distrib]
        ring
    _ = ((∏ p ∈ r.primeFactors ∪ r'.primeFactors, ((p : ℝ) + 1))
        * ∏ p ∈ r.primeFactors ∩ r'.primeFactors, ((p : ℝ) + 1)) := by
        rw [Finset.prod_sdiff hsub]
    _ = _ := Finset.prod_union_inter
section LSeriesFactorisation
variable {N : ℕ} [NeZero N]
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
end LSeriesFactorisation
noncomputable def Wwin (M0 X ell : ℝ) (n : ℕ) : ℝ :=
  (1 / ell) * (∫ η in Real.log X..(Real.log X + ell), Real.exp (-(n : ℝ) / Real.exp η))
    - (1 / ell) * (∫ ξ in Real.log M0..(Real.log M0 + ell), Real.exp (-(n : ℝ) / Real.exp ξ))
noncomputable def bMaj (N : ℕ) (R M0 X ell : ℝ) (n : ℕ) : ℝ :=
  (n : ℝ)⁻¹ * (Pfun N R n) ^ 2 * Wwin M0 X ell n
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
noncomputable def qR (N : ℕ) (R : ℝ) : ℕ :=
  ∏ p ∈ N.primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ R), p
noncomputable def QR (N : ℕ) (R : ℝ) : ℝ := ((qR N R).totient : ℝ) / (qR N R : ℝ)
noncomputable def primesLe (R : ℝ) : Finset ℕ := (Finset.Icc 1 ⌊R⌋₊).filter Nat.Prime
noncomputable def MertensProd (R : ℝ) : ℝ := ∏ p ∈ primesLe R, (1 - (p : ℝ)⁻¹)⁻¹
lemma qR_squarefree (N : ℕ) (R : ℝ) : Squarefree (qR N R) := by
  rw [qR]
  exact squarefree_prod_primes fun p hp =>
    Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
lemma qR_ne_zero (N : ℕ) (R : ℝ) : qR N R ≠ 0 := (qR_squarefree N R).ne_zero
lemma qR_pos (N : ℕ) (R : ℝ) : 0 < qR N R := Nat.pos_of_ne_zero (qR_ne_zero N R)
lemma qR_primeFactors (N : ℕ) (R : ℝ) :
    (qR N R).primeFactors = N.primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ R) := by
  rw [qR]
  exact Nat.primeFactors_prod fun p hp =>
    Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
lemma qR_dvd (N : ℕ) (R : ℝ) : qR N R ∣ N := by
  refine dvd_trans ?_ (Nat.prod_primeFactors_dvd N)
  rw [qR]
  exact Finset.prod_dvd_prod_of_subset _ _ (fun p : ℕ => p) (Finset.filter_subset _ _)
private lemma inv_prime_le_half {p : ℕ} (hp : (2 : ℝ) ≤ (p : ℝ)) :
    0 < (p : ℝ)⁻¹ ∧ (p : ℝ)⁻¹ ≤ 1/2 := by
  have hp0 : (0 : ℝ) < (p : ℝ) := by linarith
  have hinv : (p : ℝ)⁻¹ * (p : ℝ) = 1 := inv_mul_cancel₀ hp0.ne'
  have hipos : (0 : ℝ) < (p : ℝ)⁻¹ := by positivity
  refine ⟨hipos, ?_⟩
  nlinarith
private lemma totient_div_eq_prod (n : ℕ) (hn : n ≠ 0) :
    (n.totient : ℝ) / (n : ℝ) = ∏ p ∈ n.primeFactors, (1 - (p : ℝ)⁻¹) := by
  have hp2 : ∀ p ∈ n.primeFactors, (2 : ℝ) ≤ (p : ℝ) := by
    intro p hp
    exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
  set P : ℝ := ∏ p ∈ n.primeFactors, (p : ℝ) with hPdef
  set Pm : ℝ := ∏ p ∈ n.primeFactors, ((p : ℝ) - 1) with hPmdef
  have hPpos : (0 : ℝ) < P := by
    rw [hPdef]; exact Finset.prod_pos fun p hp => by linarith [hp2 p hp]
  have hn0 : (0 : ℝ) < (n : ℝ) := by
    have := Nat.pos_of_ne_zero hn; exact_mod_cast this
  have hid : (n.totient : ℝ) * P = (n : ℝ) * Pm := by
    have hnat := Nat.totient_mul_prod_primeFactors n
    have hc := congrArg (fun m : ℕ => (m : ℝ)) hnat
    simp only [Nat.cast_mul, Nat.cast_prod] at hc
    rw [hPdef, hPmdef, hc]
    congr 1
    refine Finset.prod_congr rfl fun p hp => ?_
    have h1 : 1 ≤ p := (Nat.prime_of_mem_primeFactors hp).one_lt.le
    rw [Nat.cast_sub h1, Nat.cast_one]
  have hprod : ∏ p ∈ n.primeFactors, (1 - (p : ℝ)⁻¹) = Pm / P := by
    rw [hPmdef, hPdef, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hp0 : (0 : ℝ) < (p : ℝ) := by linarith [hp2 p hp]
    field_simp
  rw [hprod, div_eq_div_iff hn0.ne' hPpos.ne']
  linear_combination hid
lemma QR_eq_prod (N : ℕ) (R : ℝ) :
    QR N R = ∏ p ∈ N.primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ R), (1 - (p : ℝ)⁻¹) := by
  rw [QR, totient_div_eq_prod _ (qR_ne_zero N R), qR_primeFactors]
private lemma prod_le_prod_subset_of_le_one {s t : Finset ℕ} (h : s ⊆ t) (f : ℕ → ℝ)
    (h0 : ∀ p ∈ t, 0 ≤ f p) (h1 : ∀ p ∈ t, f p ≤ 1) :
    ∏ p ∈ t, f p ≤ ∏ p ∈ s, f p := by
  classical
  rw [← Finset.prod_sdiff h]
  have hA : (0 : ℝ) ≤ ∏ p ∈ t \ s, f p :=
    Finset.prod_nonneg fun p hp => h0 p (Finset.mem_sdiff.mp hp).1
  have hA1 : ∏ p ∈ t \ s, f p ≤ 1 :=
    Finset.prod_le_one (fun p hp => h0 p (Finset.mem_sdiff.mp hp).1)
      (fun p hp => h1 p (Finset.mem_sdiff.mp hp).1)
  have hB : (0 : ℝ) ≤ ∏ p ∈ s, f p := Finset.prod_nonneg fun p hp => h0 p (h hp)
  nlinarith
lemma QR_pos (N : ℕ) (R : ℝ) : 0 < QR N R := by
  rw [QR]
  have h1 : (0 : ℝ) < ((qR N R).totient : ℝ) := by
    have := Nat.totient_pos.mpr (qR_pos N R); exact_mod_cast this
  have h2 : (0 : ℝ) < ((qR N R : ℕ) : ℝ) := by
    have := qR_pos N R; exact_mod_cast this
  positivity
theorem totient_div_le_QR (N : ℕ) (hN : N ≠ 0) (R : ℝ) :
    (N.totient : ℝ) / (N : ℝ) ≤ QR N R := by
  rw [totient_div_eq_prod N hN, QR_eq_prod]
  refine prod_le_prod_subset_of_le_one (Finset.filter_subset _ _) _ ?_ ?_ <;>
    · intro p hp
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by
        exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
      obtain ⟨h1, h2⟩ := inv_prime_le_half hp2
      linarith
lemma mem_primesLe {R : ℝ} {p : ℕ} : p ∈ primesLe R ↔ p.Prime ∧ p ≤ ⌊R⌋₊ := by
  rw [primesLe, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨-, h2⟩, hp⟩; exact ⟨hp, h2⟩
  · rintro ⟨hp, h2⟩; exact ⟨⟨hp.one_lt.le, h2⟩, hp⟩
private lemma sum_inv_le_prod_of_primeFactors_subset {s S : Finset ℕ}
    (hsf : ∀ r ∈ s, Squarefree r) (hsub : ∀ r ∈ s, r.primeFactors ⊆ S) :
    ∑ r ∈ s, (r : ℝ)⁻¹ ≤ ∏ p ∈ S, (1 + (p : ℝ)⁻¹) := by
  classical
  have hinj : ∀ x ∈ s, ∀ y ∈ s, x.primeFactors = y.primeFactors → x = y := by
    intro x hx y hy h
    rw [← Nat.prod_primeFactors_of_squarefree (hsf x hx),
      ← Nat.prod_primeFactors_of_squarefree (hsf y hy), h]
  have hval : ∀ r ∈ s, (r : ℝ)⁻¹ = ∏ p ∈ r.primeFactors, (p : ℝ)⁻¹ := by
    intro r hr
    have hc : ((∏ p ∈ r.primeFactors, p : ℕ) : ℝ) = (r : ℝ) := by
      exact_mod_cast congrArg (fun m : ℕ => (m : ℝ))
        (Nat.prod_primeFactors_of_squarefree (hsf r hr))
    rw [← hc, Nat.cast_prod, ← Finset.prod_inv_distrib]
  calc ∑ r ∈ s, (r : ℝ)⁻¹ = ∑ r ∈ s, ∏ p ∈ r.primeFactors, (p : ℝ)⁻¹ :=
        Finset.sum_congr rfl hval
    _ = ∑ t ∈ s.image Nat.primeFactors, ∏ p ∈ t, (p : ℝ)⁻¹ := by
        rw [Finset.sum_image hinj]
    _ ≤ ∑ t ∈ S.powerset, ∏ p ∈ t, (p : ℝ)⁻¹ := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_
          (fun t _ _ => Finset.prod_nonneg fun p _ => by positivity)
        intro t ht
        obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp ht
        exact Finset.mem_powerset.mpr (hsub r hr)
    _ = ∏ p ∈ S, ((p : ℝ)⁻¹ + 1) := by
        rw [Finset.prod_add]
        exact Finset.sum_congr rfl fun t _ => by simp
    _ = ∏ p ∈ S, (1 + (p : ℝ)⁻¹) := Finset.prod_congr rfl fun p _ => by ring
private lemma prod_one_add_le_prod_inv_one_sub {S : Finset ℕ}
    (hS : ∀ p ∈ S, p.Prime) :
    ∏ p ∈ S, (1 + (p : ℝ)⁻¹) ≤ ∏ p ∈ S, (1 - (p : ℝ)⁻¹)⁻¹ := by
  refine Finset.prod_le_prod (fun p hp => ?_) (fun p hp => ?_)
  · have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hS p hp).two_le
    obtain ⟨h1, h2⟩ := inv_prime_le_half hp2
    linarith
  · have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hS p hp).two_le
    obtain ⟨h1, h2⟩ := inv_prime_le_half hp2
    have hden : (0 : ℝ) < 1 - (p : ℝ)⁻¹ := by linarith
    have hmul : (1 - (p : ℝ)⁻¹) * (1 - (p : ℝ)⁻¹)⁻¹ = 1 := mul_inv_cancel₀ hden.ne'
    have hinvpos : (0 : ℝ) < (1 - (p : ℝ)⁻¹)⁻¹ := by positivity
    nlinarith [hmul, hinvpos, hden, h1, h2]
lemma primesLe_filter_dvd_qR (N : ℕ) (R : ℝ) :
    (primesLe R).filter (fun p => p ∣ qR N R) = (qR N R).primeFactors := by
  classical
  ext p
  rw [Finset.mem_filter, Nat.mem_primeFactors]
  constructor
  · rintro ⟨hp, hd⟩
    exact ⟨(mem_primesLe.mp hp).1, hd, qR_ne_zero N R⟩
  · rintro ⟨hp, hd, -⟩
    refine ⟨mem_primesLe.mpr ⟨hp, ?_⟩, hd⟩
    have hmem : p ∈ N.primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ R) := by
      rw [← qR_primeFactors N R]
      exact Nat.mem_primeFactors.mpr ⟨hp, hd, qR_ne_zero N R⟩
    exact Nat.le_floor (Finset.mem_filter.mp hmem).2
set_option maxHeartbeats 1000000 in
theorem P1_le_QR_mul_MertensProd (N : ℕ) [NeZero N] (R : ℝ) :
    P1 N R ≤ QR N R * MertensProd R := by
  classical
  have hN : N ≠ 0 := NeZero.ne N
  have hsub : ∀ r ∈ Rset N R,
      r.primeFactors ⊆ (primesLe R).filter (fun p => ¬ p ∣ qR N R) := by
    intro r hr p hp
    obtain ⟨⟨hr1, hr2⟩, hrsf, hrcop⟩ := mem_Rset.mp hr
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hpr : p ∣ r := Nat.dvd_of_mem_primeFactors hp
    have hple : p ≤ ⌊R⌋₊ := le_trans (Nat.le_of_dvd (by omega) hpr) hr2
    refine Finset.mem_filter.mpr ⟨mem_primesLe.mpr ⟨hpp, hple⟩, ?_⟩
    intro hdq
    have hpN : p ∣ N := hdq.trans (qR_dvd N R)
    have hdg : p ∣ Nat.gcd r N := Nat.dvd_gcd hpr hpN
    have hg : Nat.gcd r N = 1 := hrcop
    rw [hg] at hdg
    exact hpp.one_lt.ne' (Nat.dvd_one.mp hdg)
  have hSprime : ∀ p ∈ (primesLe R).filter (fun p => ¬ p ∣ qR N R), p.Prime :=
    fun p hp => (mem_primesLe.mp (Finset.mem_filter.mp hp).1).1
  have hstep1 : P1 N R ≤ ∏ p ∈ (primesLe R).filter (fun p => ¬ p ∣ qR N R),
      (1 + (p : ℝ)⁻¹) := by
    rw [P1]
    exact sum_inv_le_prod_of_primeFactors_subset
      (fun r hr => (mem_Rset.mp hr).2.1) hsub
  have hstep2 := prod_one_add_le_prod_inv_one_sub hSprime
  have hsplit : MertensProd R
      = (∏ p ∈ (primesLe R).filter (fun p => p ∣ qR N R), (1 - (p : ℝ)⁻¹)⁻¹)
        * ∏ p ∈ (primesLe R).filter (fun p => ¬ p ∣ qR N R), (1 - (p : ℝ)⁻¹)⁻¹ := by
    rw [MertensProd]
    exact (Finset.prod_filter_mul_prod_filter_not (primesLe R)
      (fun p => p ∣ qR N R) _).symm
  have hQRT : QR N R
      = ∏ p ∈ (primesLe R).filter (fun p => p ∣ qR N R), (1 - (p : ℝ)⁻¹) := by
    rw [primesLe_filter_dvd_qR, qR_primeFactors]
    exact QR_eq_prod N R
  have hTcancel : (∏ p ∈ (primesLe R).filter (fun p => p ∣ qR N R), (1 - (p : ℝ)⁻¹))
      * (∏ p ∈ (primesLe R).filter (fun p => p ∣ qR N R), (1 - (p : ℝ)⁻¹)⁻¹) = 1 := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun p hp => ?_
    have hpp : p.Prime := (mem_primesLe.mp (Finset.mem_filter.mp hp).1).1
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpp.two_le
    obtain ⟨h1, h2⟩ := inv_prime_le_half hp2
    exact mul_inv_cancel₀ (by linarith)
  have hstep3 : QR N R * MertensProd R
      = ∏ p ∈ (primesLe R).filter (fun p => ¬ p ∣ qR N R), (1 - (p : ℝ)⁻¹)⁻¹ := by
    rw [hsplit, hQRT, ← mul_assoc, hTcancel, one_mul]
  linarith [hstep1, hstep2, hstep3.le, hstep3.ge]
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
private lemma norm_Gamma_mid_le_41 {w : ℂ} (h1 : (1:ℝ)/2 ≤ w.re) (h2 : w.re ≤ 3/2)
    (hu : |w.im| ≤ 7/8) : ‖Complex.Gamma w‖ ≤ 41 := by
  have h := norm_Gamma_mid w h1 h2
  have hu0 : (0:ℝ) ≤ |w.im| := abs_nonneg _
  have he : Real.exp (-(3/2) * |w.im|) ≤ 1 := by
    rw [Real.exp_le_one_iff]; nlinarith
  have h0 : (0:ℝ) ≤ 12 * (5/2 + |w.im|) := by positivity
  nlinarith
private lemma norm_Gamma_ball_le {w : ℂ} (hw : w ∈ Metric.ball (1:ℂ) (7/8)) :
    ‖Complex.Gamma w‖ ≤ 328 := by
  rw [Metric.mem_ball, dist_eq_norm] at hw
  have hre : |(w - 1).re| ≤ ‖w - 1‖ := Complex.abs_re_le_norm _
  have him : |(w - 1).im| ≤ ‖w - 1‖ := Complex.abs_im_le_norm _
  have hre' : (w - 1).re = w.re - 1 := by simp [Complex.sub_re]
  have him' : (w - 1).im = w.im := by simp [Complex.sub_im]
  rw [hre'] at hre
  rw [him'] at him
  have hrl : (1:ℝ)/8 < w.re := by
    have := abs_lt.mp (lt_of_le_of_lt hre hw); linarith [this.1]
  have hrr : w.re < 15/8 := by
    have := abs_lt.mp (lt_of_le_of_lt hre hw); linarith [this.2]
  have hiu : |w.im| ≤ 7/8 := le_of_lt (lt_of_le_of_lt him hw)
  rcases le_or_gt (1/2 : ℝ) w.re with hA | hA
  · rcases le_or_gt w.re (3/2 : ℝ) with hB | hB
    · linarith [norm_Gamma_mid_le_41 hA hB hiu]
    ·
      have hne : w - 1 ≠ 0 := by
        intro h
        have : (w - 1).re = 0 := by rw [h]; simp
        rw [hre'] at this; linarith
      have hre1 : (w - 1).re = w.re - 1 := hre'
      have hb := norm_Gamma_mid_le_41 (w := w - 1) (by rw [hre1]; linarith)
        (by rw [hre1]; linarith) (by rw [him']; exact hiu)
      have hnw : ‖w - 1‖ ≤ 7/8 := hw.le
      calc ‖Complex.Gamma w‖ = ‖w - 1‖ * ‖Complex.Gamma (w - 1)‖ := by
            rw [← norm_mul, ← Gamma_eq_shift w hne]
        _ ≤ (7/8) * 41 := mul_le_mul hnw hb (norm_nonneg _) (by norm_num)
        _ ≤ 328 := by norm_num
  ·
    have hwne : w ≠ 0 := by
      intro h
      have : w.re = 0 := by rw [h]; simp
      linarith
    have hre1 : (w + 1).re = w.re + 1 := by simp [Complex.add_re]
    have him1 : (w + 1).im = w.im := by simp [Complex.add_im]
    have hb := norm_Gamma_mid_le_41 (w := w + 1) (by rw [hre1]; linarith)
      (by rw [hre1]; linarith) (by rw [him1]; exact hiu)
    have hnw : (1:ℝ)/8 ≤ ‖w‖ := by
      have := Complex.abs_re_le_norm w
      have h2 : w.re ≤ |w.re| := le_abs_self _
      linarith
    have hkey : ‖w‖ * ‖Complex.Gamma w‖ ≤ 41 := by
      rw [← norm_mul, ← Complex.Gamma_add_one w hwne]; exact hb
    nlinarith [norm_nonneg (Complex.Gamma w), hnw, hkey]
private lemma differentiableOn_Gamma_ball :
    DifferentiableOn ℂ Complex.Gamma (Metric.ball (1:ℂ) (7/8)) := by
  intro w hw
  rw [Metric.mem_ball, dist_eq_norm] at hw
  have hre : |(w - 1).re| ≤ ‖w - 1‖ := Complex.abs_re_le_norm _
  have hre' : (w - 1).re = w.re - 1 := by simp [Complex.sub_re]
  rw [hre'] at hre
  have hrl : (1:ℝ)/8 < w.re := by
    have := abs_lt.mp (lt_of_le_of_lt hre hw); linarith [this.1]
  refine (Complex.differentiableAt_Gamma w ?_).differentiableWithinAt
  intro m heq
  have : w.re = -(m : ℝ) := by rw [heq]; simp
  have hm : (0:ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  linarith
private lemma mapsTo_Gamma_ball : Set.MapsTo Complex.Gamma (Metric.ball (1:ℂ) (7/8))
    (Metric.closedBall (Complex.Gamma 1) 400) := by
  intro w hw
  rw [Metric.mem_closedBall, dist_eq_norm, Complex.Gamma_one]
  calc ‖Complex.Gamma w - 1‖ ≤ ‖Complex.Gamma w‖ + ‖(1:ℂ)‖ := norm_sub_le _ _
    _ ≤ 328 + 1 := by rw [norm_one]; linarith [norm_Gamma_ball_le hw]
    _ ≤ 400 := by norm_num
theorem norm_Gamma_sub_inv_le (z : ℂ) (hz : z ≠ 0) (h1 : ‖z‖ ≤ 3/4)
    (_h2 : -(1/2 : ℝ) ≤ z.re) : ‖Complex.Gamma z - z⁻¹‖ ≤ CGamma := by
  have hmem : z + 1 ∈ Metric.ball (1:ℂ) (7/8) := by
    rw [Metric.mem_ball, dist_eq_norm, show z + 1 - 1 = z from by ring]
    linarith
  have hd := Complex.norm_dslope_le_div_of_mapsTo_ball differentiableOn_Gamma_ball
    mapsTo_Gamma_ball hmem
  have hne : z + 1 ≠ 1 := fun h => hz (by linear_combination h)
  rw [dslope_of_ne _ hne, slope_def_field, show z + 1 - 1 = z from by ring,
    Complex.Gamma_one] at hd
  have hΓ : Complex.Gamma (z + 1) = z * Complex.Gamma z := Complex.Gamma_add_one z hz
  have hkey : Complex.Gamma z - z⁻¹ = (Complex.Gamma (z + 1) - 1) / z := by
    rw [hΓ]; field_simp
  rw [hkey]
  refine hd.trans ?_
  rw [CGamma_def]; norm_num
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
lemma two_pow_card_primeFactors_le_Ctau_mul (Ct : ℝ) (hCt1 : 1 ≤ Ct) (hPW : ∀ m : ℕ, m ≠ 0 → (2 : ℝ) ^ m.primeFactors.card ≤ Ct * (m : ℝ) ^ ((1 : ℝ) / 800)) {N : ℕ} [NeZero N] {D : ℝ}
    (hND : (N : ℝ) ≤ D) :
    (2 : ℝ) ^ N.primeFactors.card ≤ Ct * D ^ (1/800 : ℝ) := by
  refine (hPW N (NeZero.ne N)).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (lt_of_lt_of_le one_pos hCt1).le
  exact Real.rpow_le_rpow (Nat.cast_nonneg _) hND (by norm_num)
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
end DetectionShift
end Carmichael
end
section
namespace Carmichael
namespace GramFunction
open Complex MeasureTheory Detector DetectionShift
open scoped Real ComplexConjugate
lemma norm_exp_sub_one_le_of_re_nonpos {z : ℂ} (hz : z.re ≤ 0) :
    ‖Complex.exp z - 1‖ ≤ ‖z‖ := by
  rcases eq_or_ne z 0 with rfl | hz0
  · simp
  have hint : ∫ t in (0 : ℝ)..1, Complex.exp (z * t)
      = (Complex.exp (z * 1) - Complex.exp (z * 0)) / z := integral_exp_mul_complex hz0
  have hbd : ‖∫ t in (0 : ℝ)..1, Complex.exp (z * t)‖ ≤ 1 * |(1 : ℝ) - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => ?_
    rw [Set.uIoc_of_le zero_le_one] at ht
    rw [Complex.norm_exp]
    have hre : (z * (t : ℂ)).re = z.re * t := by simp
    rw [hre]
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hz ht.1.le)
  rw [hint, mul_one, mul_zero, Complex.exp_zero, norm_div] at hbd
  rw [div_le_iff₀ (norm_pos_iff.mpr hz0)] at hbd
  simpa using hbd
lemma exp_neg_half_le_two_div {u : ℝ} (hu : 0 < u) : Real.exp (-u / 2) ≤ 2 / u := by
  have h := Real.add_one_le_exp (u / 2)
  have hpos := Real.exp_pos (u / 2)
  have hneg : Real.exp (-u / 2) = (Real.exp (u / 2))⁻¹ := by
    rw [← Real.exp_neg]; congr 1; ring
  rw [hneg, inv_eq_one_div, div_le_div_iff₀ hpos hu]
  nlinarith
lemma exp_three_eighths_le_two : Real.exp (3 / 8) ≤ 2 := by
  have h1 : Real.exp (3 / 8) ≤ Real.exp (1 / 2) := Real.exp_le_exp.mpr (by norm_num)
  have h2 : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by
    rw [← Real.exp_nat_mul]; norm_num
  have h3 : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have h4 : Real.exp (1 / 2) ≤ 2 := by nlinarith [Real.exp_pos (1 / 2)]
  linarith
noncomputable def avgExp (a ell : ℝ) (w : ℂ) : ℂ :=
  ((1 / ell : ℝ) : ℂ) * ∫ η in a..(a + ell), Complex.exp (w * (η : ℂ))
noncomputable def Kker (M0 X ell : ℝ) (w : ℂ) : ℂ :=
  avgExp (Real.log X) ell w - avgExp (Real.log M0) ell w
noncomputable def G1 (M0 X ell : ℝ) (w : ℂ) : ℂ :=
  Complex.Gamma (w + 1) * dslope (Kker M0 X ell) 0 w
lemma continuous_exp_mul_ofReal (w : ℂ) :
    Continuous fun η : ℝ => Complex.exp (w * (η : ℂ)) := by fun_prop
lemma intervalIntegrable_exp_mul_ofReal (w : ℂ) (a b : ℝ) :
    IntervalIntegrable (fun η : ℝ => Complex.exp (w * (η : ℂ))) volume a b :=
  (continuous_exp_mul_ofReal w).intervalIntegrable a b
lemma norm_exp_mul_ofReal (w : ℂ) (η : ℝ) :
    ‖Complex.exp (w * (η : ℂ))‖ = Real.exp (w.re * η) := by
  rw [Complex.norm_exp]; simp
lemma avgExp_eq_of_ne {a ell : ℝ} {w : ℂ} (hw : w ≠ 0) :
    avgExp a ell w
      = ((1 / ell : ℝ) : ℂ) * ((Complex.exp (w * ((a + ell : ℝ) : ℂ))
          - Complex.exp (w * (a : ℂ))) / w) := by
  rw [avgExp, integral_exp_mul_complex hw]
lemma avgExp_zero (a : ℝ) {ell : ℝ} (hell : 0 < ell) : avgExp a ell 0 = 1 := by
  simp only [avgExp, zero_mul, Complex.exp_zero, intervalIntegral.integral_const,
    add_sub_cancel_left, Complex.real_smul, mul_one]
  rw [← Complex.ofReal_mul]
  have : (1 / ell) * ell = 1 := by field_simp
  rw [this, Complex.ofReal_one]
lemma hasDerivAt_avgExp (a ell : ℝ) (w₀ : ℂ) :
    HasDerivAt (avgExp a ell)
      (((1 / ell : ℝ) : ℂ) * ∫ η in a..(a + ell), (η : ℂ) * Complex.exp (w₀ * (η : ℂ))) w₀ := by
  have hball : Metric.ball w₀ 1 ∈ nhds w₀ := Metric.ball_mem_nhds w₀ one_pos
  set bound : ℝ → ℝ := fun η => |η| * Real.exp (|η| * (‖w₀‖ + 1)) with hbound
  have hcont_bound : Continuous bound := by
    simp only [hbound]; fun_prop
  have key := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun w η => Complex.exp (w * (η : ℂ)))
    (F' := fun w η => (η : ℂ) * Complex.exp (w * (η : ℂ)))
    (x₀ := w₀) (a := a) (b := a + ell) (μ := volume) (bound := bound) hball
    (Filter.Eventually.of_forall fun w =>
      (continuous_exp_mul_ofReal w).aestronglyMeasurable)
    (intervalIntegrable_exp_mul_ofReal w₀ a (a + ell))
    (by
      have : Continuous fun η : ℝ => (η : ℂ) * Complex.exp (w₀ * (η : ℂ)) := by fun_prop
      exact this.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun η _ w hw => by
      rw [norm_mul, norm_exp_mul_ofReal, Complex.norm_real, Real.norm_eq_abs, hbound]
      simp only
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      refine Real.exp_le_exp.mpr ?_
      have h1 : w.re * η ≤ |w.re| * |η| := by
        rw [← abs_mul]; exact le_abs_self _
      have h2 : |w.re| ≤ ‖w‖ := Complex.abs_re_le_norm w
      have h3 : ‖w‖ ≤ ‖w₀‖ + 1 := by
        rw [Metric.mem_ball, dist_eq_norm] at hw
        calc ‖w‖ = ‖(w - w₀) + w₀‖ := by rw [sub_add_cancel]
          _ ≤ ‖w - w₀‖ + ‖w₀‖ := norm_add_le _ _
          _ ≤ ‖w₀‖ + 1 := by linarith
      calc w.re * η ≤ |w.re| * |η| := h1
        _ ≤ (‖w₀‖ + 1) * |η| := by
            refine mul_le_mul_of_nonneg_right (h2.trans h3) (abs_nonneg _)
        _ = |η| * (‖w₀‖ + 1) := by ring)
    (hcont_bound.intervalIntegrable _ _)
    (Filter.Eventually.of_forall fun η _ w _hw => by
      have h := (Complex.hasDerivAt_exp (w * (η : ℂ))).comp w
        ((hasDerivAt_id w).mul_const (η : ℂ))
      simp only [Function.comp_def, id, one_mul] at h
      exact h.congr_deriv (mul_comm _ _))
  exact key.2.const_mul (((1 / ell : ℝ) : ℂ))
lemma differentiable_avgExp (a ell : ℝ) : Differentiable ℂ (avgExp a ell) :=
  fun w => (hasDerivAt_avgExp a ell w).differentiableAt
lemma deriv_avgExp_zero (a : ℝ) {ell : ℝ} (hell : 0 < ell) :
    deriv (avgExp a ell) 0 = ((a + ell / 2 : ℝ) : ℂ) := by
  rw [(hasDerivAt_avgExp a ell 0).deriv]
  simp only [zero_mul, Complex.exp_zero, mul_one]
  rw [intervalIntegral.integral_ofReal, integral_id, ← Complex.ofReal_mul]
  congr 1
  field_simp
  ring
lemma hasDerivAt_avgExp_zero (a : ℝ) {ell : ℝ} (hell : 0 < ell) :
    HasDerivAt (avgExp a ell) ((a + ell / 2 : ℝ) : ℂ) 0 := by
  rw [← deriv_avgExp_zero a hell]
  exact (differentiable_avgExp a ell 0).hasDerivAt
lemma differentiable_Kker (M0 X ell : ℝ) : Differentiable ℂ (Kker M0 X ell) :=
  (differentiable_avgExp _ _).sub (differentiable_avgExp _ _)
lemma Kker_zero (M0 X : ℝ) {ell : ℝ} (hell : 0 < ell) : Kker M0 X ell 0 = 0 := by
  unfold Kker
  rw [avgExp_zero _ hell, avgExp_zero _ hell, sub_self]
lemma deriv_Kker_zero (M0 X : ℝ) {ell : ℝ} (hell : 0 < ell) :
    deriv (Kker M0 X ell) 0 = ((Real.log X - Real.log M0 : ℝ) : ℂ) := by
  show deriv (avgExp (Real.log X) ell - avgExp (Real.log M0) ell) 0 = _
  rw [((hasDerivAt_avgExp_zero (Real.log X) hell).sub
    (hasDerivAt_avgExp_zero (Real.log M0) hell)).deriv, ← Complex.ofReal_sub]
  congr 1; ring
lemma dslope_Kker_zero (M0 X : ℝ) {ell : ℝ} (hell : 0 < ell) :
    dslope (Kker M0 X ell) 0 0 = ((Real.log X - Real.log M0 : ℝ) : ℂ) := by
  rw [dslope_same, deriv_Kker_zero _ _ hell]
lemma dslope_Kker_of_ne (M0 X : ℝ) {ell : ℝ} (hell : 0 < ell) {w : ℂ} (hw : w ≠ 0) :
    dslope (Kker M0 X ell) 0 w = Kker M0 X ell w / w := by
  rw [dslope_of_ne _ hw, slope_def_field, Kker_zero _ _ hell, sub_zero, sub_zero]
lemma G1_zero (M0 X : ℝ) {ell : ℝ} (hell : 0 < ell) :
    G1 M0 X ell 0 = ((Real.log X - Real.log M0 : ℝ) : ℂ) := by
  rw [G1, zero_add, Complex.Gamma_one, one_mul, dslope_Kker_zero _ _ hell]
lemma G1_eq_of_ne (M0 X : ℝ) {ell : ℝ} (hell : 0 < ell) {w : ℂ} (hw : w ≠ 0) :
    G1 M0 X ell w = Complex.Gamma w * Kker M0 X ell w := by
  rw [G1, Complex.Gamma_add_one w hw, dslope_Kker_of_ne _ _ hell hw]
  field_simp
lemma differentiableAt_G1 (M0 X ell : ℝ) {w : ℂ} (hw : -1 < w.re) :
    DifferentiableAt ℂ (G1 M0 X ell) w := by
  have hne : ∀ n : ℕ, w + 1 ≠ -n := by
    intro n hcontra
    have := congrArg Complex.re hcontra
    simp at this
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hΓ : DifferentiableAt ℂ (fun z : ℂ => Complex.Gamma (z + 1)) w :=
    (Complex.differentiableAt_Gamma _ hne).comp w (differentiableAt_id.add_const 1)
  refine hΓ.mul ?_
  have hd : DifferentiableOn ℂ (dslope (Kker M0 X ell) 0) Set.univ :=
    (Complex.differentiableOn_dslope Filter.univ_mem).mpr
      (differentiable_Kker M0 X ell).differentiableOn
  exact (hd w (Set.mem_univ _)).differentiableAt Filter.univ_mem
lemma norm_avgExp_le_of_re_nonpos {a ell : ℝ} (_ha : 0 ≤ a) (hell : 0 < ell) {w : ℂ}
    (hw : w.re ≤ 0) : ‖avgExp a ell w‖ ≤ Real.exp (a * w.re) := by
  have hbd : ‖∫ η in a..(a + ell), Complex.exp (w * (η : ℂ))‖
      ≤ Real.exp (a * w.re) * |(a + ell) - a| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun η hη => ?_
    rw [Set.uIoc_of_le (by linarith)] at hη
    rw [norm_exp_mul_ofReal]
    exact Real.exp_le_exp.mpr (by nlinarith [hη.1])
  rw [avgExp, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  rw [add_sub_cancel_left, abs_of_pos hell] at hbd
  calc 1 / ell * ‖∫ η in a..(a + ell), Complex.exp (w * (η : ℂ))‖
      ≤ 1 / ell * (Real.exp (a * w.re) * ell) := by gcongr
    _ = Real.exp (a * w.re) := by field_simp
lemma norm_avgExp_le_of_re_le_one {a ell : ℝ} (ha : 0 ≤ a) (hell : 0 < ell) {w : ℂ}
    (hw : w.re ≤ 1) : ‖avgExp a ell w‖ ≤ Real.exp (a + ell) := by
  have hbd : ‖∫ η in a..(a + ell), Complex.exp (w * (η : ℂ))‖
      ≤ Real.exp (a + ell) * |(a + ell) - a| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun η hη => ?_
    rw [Set.uIoc_of_le (by linarith)] at hη
    rw [norm_exp_mul_ofReal]
    refine Real.exp_le_exp.mpr ?_
    have hη0 : 0 ≤ η := by linarith [hη.1]
    nlinarith [hη.2]
  rw [avgExp, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  rw [add_sub_cancel_left, abs_of_pos hell] at hbd
  calc 1 / ell * ‖∫ η in a..(a + ell), Complex.exp (w * (η : ℂ))‖
      ≤ 1 / ell * (Real.exp (a + ell) * ell) := by gcongr
    _ = Real.exp (a + ell) := by field_simp
lemma norm_avgExp_sub_one_le {a ell : ℝ} (ha : 0 ≤ a) (hell : 0 < ell) {w : ℂ}
    (hw : w.re ≤ 0) : ‖avgExp a ell w - 1‖ ≤ (a + ell) * ‖w‖ := by
  have hone : (1 : ℂ) = ((1 / ell : ℝ) : ℂ) * ∫ η in a..(a + ell), (1 : ℂ) := by
    rw [intervalIntegral.integral_const, add_sub_cancel_left, Complex.real_smul, mul_one,
      ← Complex.ofReal_mul]
    have : (1 / ell) * ell = 1 := by field_simp
    rw [this, Complex.ofReal_one]
  rw [avgExp, hone, ← mul_sub, ← intervalIntegral.integral_sub
    (intervalIntegrable_exp_mul_ofReal w a (a + ell)) intervalIntegrable_const]
  have hbd : ‖∫ η in a..(a + ell), (Complex.exp (w * (η : ℂ)) - 1)‖
      ≤ ((a + ell) * ‖w‖) * |(a + ell) - a| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun η hη => ?_
    rw [Set.uIoc_of_le (by linarith)] at hη
    have hre : (w * (η : ℂ)).re ≤ 0 := by
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
      exact mul_nonpos_of_nonpos_of_nonneg hw (by linarith [hη.1])
    calc ‖Complex.exp (w * (η : ℂ)) - 1‖ ≤ ‖w * (η : ℂ)‖ :=
          norm_exp_sub_one_le_of_re_nonpos hre
      _ = ‖w‖ * |η| := by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ ‖w‖ * (a + ell) := by
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          rw [abs_of_nonneg (by linarith [hη.1])]
          exact hη.2
      _ = (a + ell) * ‖w‖ := by ring
  rw [add_sub_cancel_left, abs_of_pos hell] at hbd
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  calc 1 / ell * ‖∫ η in a..(a + ell), (Complex.exp (w * (η : ℂ)) - 1)‖
      ≤ 1 / ell * (((a + ell) * ‖w‖) * ell) := by gcongr
    _ = (a + ell) * ‖w‖ := by field_simp
lemma norm_avgExp_le_div {a ell : ℝ} (ha : 0 ≤ a) (hell : 0 < ell) {w : ℂ}
    (hw : w.re ≤ 0) (hw0 : w ≠ 0) : ‖avgExp a ell w‖ ≤ 2 / (ell * ‖w‖) := by
  rw [avgExp_eq_of_ne hw0, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by positivity), norm_div]
  have hw0' : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  have h1 : ‖Complex.exp (w * ((a + ell : ℝ) : ℂ))‖ ≤ 1 := by
    rw [norm_exp_mul_ofReal]
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hw (by linarith))
  have h2 : ‖Complex.exp (w * (a : ℂ))‖ ≤ 1 := by
    rw [norm_exp_mul_ofReal]
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hw ha)
  have h3 : ‖Complex.exp (w * ((a + ell : ℝ) : ℂ)) - Complex.exp (w * (a : ℂ))‖ ≤ 2 := by
    calc _ ≤ ‖Complex.exp (w * ((a + ell : ℝ) : ℂ))‖ + ‖Complex.exp (w * (a : ℂ))‖ :=
          norm_sub_le _ _
      _ ≤ 2 := by linarith
  calc 1 / ell * (‖Complex.exp (w * ((a + ell : ℝ) : ℂ)) - Complex.exp (w * (a : ℂ))‖ / ‖w‖)
      ≤ 1 / ell * (2 / ‖w‖) := by gcongr
    _ = 2 / (ell * ‖w‖) := by field_simp
lemma norm_Kker_le_of_re_nonpos {M0 X ell : ℝ} (hM0 : 0 ≤ Real.log M0) (hX : 0 ≤ Real.log X)
    (hell : 0 < ell) {w : ℂ} (hw : w.re ≤ 0) :
    ‖Kker M0 X ell w‖ ≤ Real.exp (Real.log X * w.re) + Real.exp (Real.log M0 * w.re) :=
  (norm_sub_le _ _).trans (add_le_add (norm_avgExp_le_of_re_nonpos hX hell hw)
    (norm_avgExp_le_of_re_nonpos hM0 hell hw))
lemma norm_Kker_le_two {M0 X ell : ℝ} (hM0 : 0 ≤ Real.log M0) (hX : 0 ≤ Real.log X)
    (hell : 0 < ell) {w : ℂ} (hw : w.re ≤ 0) : ‖Kker M0 X ell w‖ ≤ 2 := by
  refine (norm_Kker_le_of_re_nonpos hM0 hX hell hw).trans ?_
  have h1 : Real.exp (Real.log X * w.re) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hX hw)
  have h2 : Real.exp (Real.log M0 * w.re) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hM0 hw)
  linarith
lemma norm_Kker_le_of_re_le_one {M0 X ell : ℝ} (hM0 : 0 ≤ Real.log M0) (hX : 0 ≤ Real.log X)
    (hell : 0 < ell) {w : ℂ} (hw : w.re ≤ 1) :
    ‖Kker M0 X ell w‖ ≤ Real.exp (Real.log X + ell) + Real.exp (Real.log M0 + ell) :=
  (norm_sub_le _ _).trans (add_le_add (norm_avgExp_le_of_re_le_one hX hell hw)
    (norm_avgExp_le_of_re_le_one hM0 hell hw))
lemma norm_Kker_le_slope {M0 X ell : ℝ} (hM0 : 0 ≤ Real.log M0) (hX : 0 ≤ Real.log X)
    (hell : 0 < ell) {w : ℂ} (hw : w.re ≤ 0) :
    ‖Kker M0 X ell w‖ ≤ (Real.log X + Real.log M0 + 2 * ell) * ‖w‖ := by
  have h : Kker M0 X ell w = (avgExp (Real.log X) ell w - 1) - (avgExp (Real.log M0) ell w - 1) := by
    rw [Kker]; ring
  rw [h]
  refine (norm_sub_le _ _).trans ?_
  have h1 := norm_avgExp_sub_one_le hX hell hw
  have h2 := norm_avgExp_sub_one_le hM0 hell hw
  nlinarith [norm_nonneg w]
lemma norm_Kker_le_div {M0 X ell : ℝ} (hM0 : 0 ≤ Real.log M0) (hX : 0 ≤ Real.log X)
    (hell : 0 < ell) {w : ℂ} (hw : w.re ≤ 0) (hw0 : w ≠ 0) :
    ‖Kker M0 X ell w‖ ≤ 4 / (ell * ‖w‖) := by
  refine (norm_sub_le _ _).trans ?_
  have h1 := norm_avgExp_le_div hX hell hw hw0
  have h2 := norm_avgExp_le_div hM0 hell hw hw0
  have : 4 / (ell * ‖w‖) = 2 / (ell * ‖w‖) + 2 / (ell * ‖w‖) := by ring
  linarith
def C7 : ℝ := 1608 * (1 + GammaStrip.CGamma)
lemma C7_def : C7 = 1608 * (1 + GammaStrip.CGamma) := rfl
lemma C7_pos : 0 < C7 := by rw [C7_def, GammaStrip.CGamma_def]; norm_num
theorem G1_bounds {M0 X ell L : ℝ} (hM0 : 0 ≤ Real.log M0) (hMX : Real.log M0 ≤ Real.log X)
    (hell : 0 < ell) (hL : 1 ≤ L) (hsum : Real.log X + Real.log M0 + 2 * ell ≤ 5 / 2 * L)
    {z : ℂ} (hz0 : -(1 / 50) ≤ z.re) (hz1 : z.re ≤ 0) :
    ‖G1 M0 X ell z‖ ≤ C7 * Real.exp (-|z.im| / 2) * L
    ∧ |z.im| * ‖G1 M0 X ell z‖ ≤ C7 * Real.exp (-|z.im| / 2)
    ∧ z.im ^ 2 * ell * ‖G1 M0 X ell z‖ ≤ 4 * C7 * Real.exp (-|z.im| / 2) := by
  have hX : 0 ≤ Real.log X := hM0.trans hMX
  have hCΓ : 0 < GammaStrip.CGamma := GammaStrip.CGamma_pos
  have hC7 := C7_pos
  have hexp_pos : 0 < Real.exp (-|z.im| / 2) := Real.exp_pos _
  have hexp_le : Real.exp (-|z.im| / 2) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by have := abs_nonneg z.im; linarith)
  have hθz : |z.im| ≤ ‖z‖ := Complex.abs_im_le_norm z
  have hθ0 : 0 ≤ |z.im| := abs_nonneg _
  have hsq : z.im ^ 2 = |z.im| ^ 2 := (sq_abs _).symm
  rcases eq_or_ne z 0 with rfl | hz
  ·
    rw [G1_zero _ _ hell]
    simp only [Complex.zero_im, abs_zero, neg_zero, zero_div, Real.exp_zero, mul_one,
      zero_mul, Complex.norm_real, Real.norm_eq_abs, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow]
    have hC7L : 5 / 2 * L ≤ C7 * L :=
      mul_le_mul_of_nonneg_right (by rw [C7_def]; linarith) (by linarith)
    refine ⟨?_, by positivity, by positivity⟩
    rw [abs_le]
    constructor <;> nlinarith
  have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz
  rw [G1_eq_of_ne _ _ hell hz, norm_mul]
  have hK1 := norm_Kker_le_two hM0 hX hell hz1
  have hK2 := norm_Kker_le_div hM0 hX hell hz1 hz
  have hK3 := norm_Kker_le_slope hM0 hX hell hz1
  have hK3' : ‖Kker M0 X ell z‖ ≤ 5 / 2 * L * ‖z‖ := by
    refine hK3.trans ?_
    exact mul_le_mul_of_nonneg_right hsum hzn.le
  have hKnn : 0 ≤ ‖Kker M0 X ell z‖ := norm_nonneg _
  rcases le_or_gt ‖z‖ (3 / 4) with hsmall | hbig
  ·
    have hΓ : ‖Complex.Gamma z‖ ≤ ‖z‖⁻¹ + GammaStrip.CGamma := by
      have h := GammaStrip.norm_Gamma_sub_inv_le z hz hsmall (by linarith)
      calc ‖Complex.Gamma z‖ = ‖(Complex.Gamma z - z⁻¹) + z⁻¹‖ := by ring_nf
        _ ≤ ‖Complex.Gamma z - z⁻¹‖ + ‖z⁻¹‖ := norm_add_le _ _
        _ ≤ GammaStrip.CGamma + ‖z‖⁻¹ := by rw [norm_inv]; linarith
        _ = ‖z‖⁻¹ + GammaStrip.CGamma := by ring
    have hΓz : ‖Complex.Gamma z‖ * ‖z‖ ≤ 1 + GammaStrip.CGamma := by
      calc ‖Complex.Gamma z‖ * ‖z‖ ≤ (‖z‖⁻¹ + GammaStrip.CGamma) * ‖z‖ :=
            mul_le_mul_of_nonneg_right hΓ hzn.le
        _ = 1 + GammaStrip.CGamma * ‖z‖ := by field_simp
        _ ≤ 1 + GammaStrip.CGamma := by nlinarith
    have hcomp : 1 ≤ 2 * Real.exp (-|z.im| / 2) := by
      have h1 : Real.exp (-(3 / 8)) ≤ Real.exp (-|z.im| / 2) :=
        Real.exp_le_exp.mpr (by linarith)
      have h2 : Real.exp (-(3 / 8)) * Real.exp (3 / 8) = 1 := by
        rw [← Real.exp_add]; norm_num
      have h3 := exp_three_eighths_le_two
      nlinarith [Real.exp_pos (3 / 8), Real.exp_pos (-(3 / 8))]
    have hΓnn : 0 ≤ ‖Complex.Gamma z‖ := norm_nonneg _
    refine ⟨?_, ?_, ?_⟩
    ·
      calc ‖Complex.Gamma z‖ * ‖Kker M0 X ell z‖
          ≤ ‖Complex.Gamma z‖ * (5 / 2 * L * ‖z‖) := mul_le_mul_of_nonneg_left hK3' hΓnn
        _ = 5 / 2 * L * (‖Complex.Gamma z‖ * ‖z‖) := by ring
        _ ≤ 5 / 2 * L * (1 + GammaStrip.CGamma) := by gcongr
        _ = 5 / 2 * ((1 + GammaStrip.CGamma) * L) * 1 := by ring
        _ ≤ 5 / 2 * ((1 + GammaStrip.CGamma) * L) * (2 * Real.exp (-|z.im| / 2)) := by
            gcongr
        _ ≤ C7 * Real.exp (-|z.im| / 2) * L := by
            have hL0 : 0 ≤ L := by linarith
            rw [C7_def]; nlinarith [mul_nonneg (mul_nonneg hCΓ.le hL0) hexp_pos.le,
              mul_nonneg hL0 hexp_pos.le]
    ·
      calc |z.im| * (‖Complex.Gamma z‖ * ‖Kker M0 X ell z‖)
          ≤ ‖z‖ * (‖Complex.Gamma z‖ * 2) := by gcongr
        _ = 2 * (‖Complex.Gamma z‖ * ‖z‖) := by ring
        _ ≤ 2 * (1 + GammaStrip.CGamma) := by gcongr
        _ = (1 + GammaStrip.CGamma) * 1 * 2 := by ring
        _ ≤ (1 + GammaStrip.CGamma) * (2 * Real.exp (-|z.im| / 2)) * 2 := by gcongr
        _ ≤ C7 * Real.exp (-|z.im| / 2) := by rw [C7_def]; nlinarith
    ·
      have hK2' : ‖Kker M0 X ell z‖ * (ell * ‖z‖) ≤ 4 := by
        rw [le_div_iff₀ (by positivity)] at hK2; exact hK2
      calc z.im ^ 2 * ell * (‖Complex.Gamma z‖ * ‖Kker M0 X ell z‖)
          = |z.im| ^ 2 * ell * (‖Complex.Gamma z‖ * ‖Kker M0 X ell z‖) := by rw [hsq]
        _ ≤ ‖z‖ ^ 2 * ell * (‖Complex.Gamma z‖ * ‖Kker M0 X ell z‖) := by gcongr
        _ = (‖Complex.Gamma z‖ * ‖z‖) * (‖Kker M0 X ell z‖ * (ell * ‖z‖)) := by ring
        _ ≤ (1 + GammaStrip.CGamma) * 4 := by gcongr
        _ = (1 + GammaStrip.CGamma) * 1 * 4 := by ring
        _ ≤ (1 + GammaStrip.CGamma) * (2 * Real.exp (-|z.im| / 2)) * 4 := by gcongr
        _ ≤ 4 * C7 * Real.exp (-|z.im| / 2) := by rw [C7_def]; nlinarith
  ·
    have hθ : 1 / 2 ≤ |z.im| := by
      have h1 : ‖z‖ ≤ |z.re| + |z.im| := by
        have := Complex.norm_le_abs_re_add_abs_im z
        exact this
      have h2 : |z.re| ≤ 1 / 50 := abs_le.mpr ⟨by linarith, by linarith⟩
      linarith
    have hθpos : 0 < |z.im| := by linarith
    have hΓ : ‖Complex.Gamma z‖ ≤ 201 * GammaStrip.CGamma * Real.exp (-|z.im|) := by
      refine GammaStrip.norm_Gamma_le_of_dist z (by linarith) (by linarith) (by linarith) ?_
      have := Complex.abs_re_le_norm (z + 1)
      rw [Complex.add_re, Complex.one_re] at this
      have h2 : 49 / 50 ≤ |z.re + 1| := by rw [abs_of_nonneg (by linarith)]; linarith
      linarith
    have hsplit : Real.exp (-|z.im|) = Real.exp (-|z.im| / 2) * Real.exp (-|z.im| / 2) := by
      rw [← Real.exp_add]; congr 1; ring
    have hspare : Real.exp (-|z.im| / 2) ≤ 2 / |z.im| := exp_neg_half_le_two_div hθpos
    have hspare' : Real.exp (-|z.im| / 2) * |z.im| ≤ 2 := by
      rw [le_div_iff₀ hθpos] at hspare; exact hspare
    have hΓnn : 0 ≤ ‖Complex.Gamma z‖ := norm_nonneg _
    have hΓ' : ‖Complex.Gamma z‖ ≤ 201 * GammaStrip.CGamma * Real.exp (-|z.im| / 2) := by
      refine hΓ.trans ?_
      rw [hsplit]
      have : 201 * GammaStrip.CGamma * (Real.exp (-|z.im| / 2) * Real.exp (-|z.im| / 2))
          ≤ 201 * GammaStrip.CGamma * (Real.exp (-|z.im| / 2) * 1) := by gcongr
      linarith
    refine ⟨?_, ?_, ?_⟩
    ·
      calc ‖Complex.Gamma z‖ * ‖Kker M0 X ell z‖
          ≤ (201 * GammaStrip.CGamma * Real.exp (-|z.im| / 2)) * 2 := by gcongr
        _ = 402 * GammaStrip.CGamma * Real.exp (-|z.im| / 2) * 1 := by ring
        _ ≤ C7 * Real.exp (-|z.im| / 2) * L := by
            have h1 : 402 * GammaStrip.CGamma ≤ C7 := by rw [C7_def]; linarith
            gcongr
    ·
      calc |z.im| * (‖Complex.Gamma z‖ * ‖Kker M0 X ell z‖)
          ≤ |z.im| * ((201 * GammaStrip.CGamma * Real.exp (-|z.im|)) * 2) := by gcongr
        _ = 402 * GammaStrip.CGamma * (Real.exp (-|z.im| / 2) * |z.im|)
              * Real.exp (-|z.im| / 2) := by rw [hsplit]; ring
        _ ≤ 402 * GammaStrip.CGamma * 2 * Real.exp (-|z.im| / 2) := by gcongr
        _ ≤ C7 * Real.exp (-|z.im| / 2) := by
            have h1 : 402 * GammaStrip.CGamma * 2 ≤ C7 := by rw [C7_def]; linarith
            gcongr
    ·
      have hK2' : ‖Kker M0 X ell z‖ * (ell * ‖z‖) ≤ 4 := by
        rw [le_div_iff₀ (by positivity)] at hK2; exact hK2
      have hθz2 : |z.im| ^ 2 ≤ |z.im| * ‖z‖ := by nlinarith
      calc z.im ^ 2 * ell * (‖Complex.Gamma z‖ * ‖Kker M0 X ell z‖)
          = |z.im| ^ 2 * ell * (‖Complex.Gamma z‖ * ‖Kker M0 X ell z‖) := by rw [hsq]
        _ ≤ (|z.im| * ‖z‖) * ell * ((201 * GammaStrip.CGamma * Real.exp (-|z.im|))
              * ‖Kker M0 X ell z‖) := by gcongr
        _ = 201 * GammaStrip.CGamma * (Real.exp (-|z.im| / 2) * |z.im|)
              * (‖Kker M0 X ell z‖ * (ell * ‖z‖)) * Real.exp (-|z.im| / 2) := by
            rw [hsplit]; ring
        _ ≤ 201 * GammaStrip.CGamma * 2 * 4 * Real.exp (-|z.im| / 2) := by gcongr
        _ ≤ 4 * C7 * Real.exp (-|z.im| / 2) := by
            have h1 : 201 * GammaStrip.CGamma * 2 * 4 ≤ 4 * C7 := by rw [C7_def]; linarith
            gcongr
noncomputable def Bgen {N : ℕ} (b : ℕ → ℝ) (χ : DirichletCharacter ℂ N) (s : ℂ) : ℂ :=
  ∑' n : ℕ, ((b n : ℝ) : ℂ) * χ n * (n : ℂ) ^ (-s)
lemma hBV_eq_zero_of_not_dvd {r r' δ : ℕ} (h : ¬ δ ∣ r * r') : hBV r r' δ = 0 := by
  unfold hBV
  split_ifs with hsf
  · by_contra hne
    apply h
    have hall : ∀ p ∈ δ.primeFactors, p ∣ r * r' := by
      intro p hp
      by_contra hpd
      apply hne
      refine Finset.prod_eq_zero hp ?_
      have hpr : ¬ p ∣ r := fun hh => hpd (dvd_mul_of_dvd_left hh _)
      have hpr' : ¬ p ∣ r' := fun hh => hpd (dvd_mul_of_dvd_right hh _)
      simp [hPrime, hpr, hpr']
    rw [← Nat.prod_primeFactors_of_squarefree hsf]
    exact Finset.prod_primes_dvd _ (fun p hp => (Nat.prime_of_mem_primeFactors hp).prime) hall
  · rfl
lemma sum_divisors_hBV_eq {r r' n : ℕ} (hn : n ≠ 0) (hrr : r * r' ≠ 0) (g : ℕ → ℂ) :
    ∑ δ ∈ n.divisors, (hBV r r' δ : ℂ) * g δ
      = ∑ δ ∈ (r * r').divisors, if δ ∣ n then (hBV r r' δ : ℂ) * g δ else 0 := by
  classical
  rw [← Finset.sum_filter]
  have hset : (r * r').divisors.filter (fun δ => δ ∣ n)
      = n.divisors.filter (fun δ => δ ∣ r * r') := by
    ext δ
    simp only [Finset.mem_filter, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨h1, -⟩, h2⟩; exact ⟨⟨h2, hn⟩, h1⟩
    · rintro ⟨⟨h1, -⟩, h2⟩; exact ⟨⟨h2, hrr⟩, h1⟩
  rw [hset]
  symm
  refine Finset.sum_subset (Finset.filter_subset _ _) fun δ hδ hδ' => ?_
  have : ¬ δ ∣ r * r' := by
    intro hd
    exact hδ' (Finset.mem_filter.mpr ⟨hδ, hd⟩)
  rw [hBV_eq_zero_of_not_dvd this, Complex.ofReal_zero, zero_mul]
noncomputable def Mh (N : ℕ) (R : ℝ) (χ : DirichletCharacter ℂ N) (s : ℂ) : ℂ :=
  ∑ r ∈ Rset N R, ∑ r' ∈ Rset N R, ((r : ℂ) * (r' : ℂ))⁻¹
    * ∑ δ ∈ (r * r').divisors, (hBV r r' δ : ℂ) * χ δ * (δ : ℂ) ^ (-s)
noncomputable def Hmass (N : ℕ) (R : ℝ) : ℝ :=
  ∑ r ∈ Rset N R, ∑ r' ∈ Rset N R, ((r : ℝ) * (r' : ℝ))⁻¹
    * ∑ δ ∈ (r * r').divisors, |hBV r r' δ|
lemma Hmass_nonneg (N : ℕ) (R : ℝ) : 0 ≤ Hmass N R :=
  Finset.sum_nonneg fun r _ => Finset.sum_nonneg fun r' _ =>
    mul_nonneg (by positivity) (Finset.sum_nonneg fun δ _ => abs_nonneg _)
lemma differentiable_Mh (N : ℕ) (R : ℝ) (χ : DirichletCharacter ℂ N) :
    Differentiable ℂ (Mh N R χ) := by
  unfold Mh
  refine Differentiable.fun_sum fun r _ => Differentiable.fun_sum fun r' _ => ?_
  refine Differentiable.const_mul (Differentiable.fun_sum fun δ hδ => ?_) _
  have hδ0 : (δ : ℂ) ≠ 0 := by
    have := Nat.pos_of_mem_divisors hδ
    exact_mod_cast this.ne'
  exact (differentiable_const _).mul (differentiable_neg.const_cpow (Or.inl hδ0))
lemma norm_Mh_le (N : ℕ) (R : ℝ) (χ : DirichletCharacter ℂ N) {s : ℂ} (hs : 0 ≤ s.re) :
    ‖Mh N R χ s‖ ≤ Hmass N R := by
  unfold Mh Hmass
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ => ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r' _ => ?_)
  rw [norm_mul, norm_inv, ← Complex.ofReal_natCast, ← Complex.ofReal_natCast,
    ← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun δ hδ => ?_)
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hδ : 0 < δ := Nat.pos_of_mem_divisors hδ
  have h1 : ‖χ δ‖ ≤ 1 := χ.norm_le_one _
  have h2 : ‖(δ : ℂ) ^ (-s)‖ ≤ 1 := by
    rw [Complex.norm_natCast_cpow_of_pos hδ]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hδ) (by simp [hs])
  calc |hBV r r' δ| * ‖χ δ‖ * ‖(δ : ℂ) ^ (-s)‖ ≤ |hBV r r' δ| * 1 * 1 := by
        gcongr
    _ = |hBV r r' δ| := by ring
lemma Hmass_le_sq (N : ℕ) (R : ℝ) :
    Hmass N R ≤ (∑ r ∈ Rset N R, (r : ℝ)⁻¹ * ∏ p ∈ r.primeFactors, ((p : ℝ) + 1)) ^ 2 := by
  rw [sq, Finset.sum_mul_sum]
  unfold Hmass
  refine Finset.sum_le_sum fun r hr => Finset.sum_le_sum fun r' hr' => ?_
  have hsr : Squarefree r := (mem_Rset.mp hr).2.1
  have hsr' : Squarefree r' := (mem_Rset.mp hr').2.1
  have h := sum_abs_hBV_le hsr hsr'
  have h0 : 0 ≤ ((r : ℝ) * (r' : ℝ))⁻¹ := by positivity
  calc ((r : ℝ) * (r' : ℝ))⁻¹ * ∑ δ ∈ (r * r').divisors, |hBV r r' δ|
      ≤ ((r : ℝ) * (r' : ℝ))⁻¹ * ((∏ p ∈ r.primeFactors, ((p : ℝ) + 1))
          * ∏ p ∈ r'.primeFactors, ((p : ℝ) + 1)) := mul_le_mul_of_nonneg_left h h0
    _ = (r : ℝ)⁻¹ * (∏ p ∈ r.primeFactors, ((p : ℝ) + 1))
          * ((r' : ℝ)⁻¹ * ∏ p ∈ r'.primeFactors, ((p : ℝ) + 1)) := by
        rw [mul_inv]; ring
lemma prod_primeFactors_add_one_le_two_pow_mul {r : ℕ} (hr : Squarefree r) :
    ∏ p ∈ r.primeFactors, ((p : ℝ) + 1) ≤ 2 ^ r.primeFactors.card * (r : ℝ) := by
  have h4 : ∏ p ∈ r.primeFactors, (p : ℝ) = (r : ℝ) := by
    rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hr]
  calc ∏ p ∈ r.primeFactors, ((p : ℝ) + 1)
      ≤ ∏ p ∈ r.primeFactors, (2 * (p : ℝ)) := by
        refine Finset.prod_le_prod (fun p _ => by positivity) fun p hp => ?_
        have : (1 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt.le
        linarith
    _ = 2 ^ r.primeFactors.card * (r : ℝ) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, h4]
theorem Hmass_le (Ct : ℝ) (hCt1 : 1 ≤ Ct) (hPW : ∀ m : ℕ, m ≠ 0 → (2 : ℝ) ^ m.primeFactors.card ≤ Ct * (m : ℝ) ^ ((1 : ℝ) / 800)) (N : ℕ) {R : ℝ} (hR : 1 ≤ R) :
    Hmass N R ≤ Ct ^ 2 * R ^ (801 / 400 : ℝ) := by
  have hR0 : 0 < R := by linarith
  have hsum : ∑ r ∈ Rset N R, (r : ℝ)⁻¹ * ∏ p ∈ r.primeFactors, ((p : ℝ) + 1)
      ≤ Ct * R ^ (801 / 800 : ℝ) := by
    calc ∑ r ∈ Rset N R, (r : ℝ)⁻¹ * ∏ p ∈ r.primeFactors, ((p : ℝ) + 1)
        ≤ ∑ _r ∈ Rset N R, Ct * R ^ (1 / 800 : ℝ) := by
          refine Finset.sum_le_sum fun r hr => ?_
          obtain ⟨⟨hr1, hrR⟩, hsf, -⟩ := mem_Rset.mp hr
          have hr0 : (0 : ℝ) < r := by exact_mod_cast hr1
          have hrR' : (r : ℝ) ≤ R := by
            calc (r : ℝ) ≤ (⌊R⌋₊ : ℝ) := by exact_mod_cast hrR
              _ ≤ R := Nat.floor_le hR0.le
          calc (r : ℝ)⁻¹ * ∏ p ∈ r.primeFactors, ((p : ℝ) + 1)
              ≤ (r : ℝ)⁻¹ * (2 ^ r.primeFactors.card * (r : ℝ)) :=
                mul_le_mul_of_nonneg_left (prod_primeFactors_add_one_le_two_pow_mul hsf)
                  (by positivity)
            _ = 2 ^ r.primeFactors.card := by field_simp
            _ ≤ Ct * (r : ℝ) ^ ((1 : ℝ) / 800) := hPW r (by omega)
            _ ≤ Ct * R ^ (1 / 800 : ℝ) := by
                refine mul_le_mul_of_nonneg_left ?_ (lt_of_lt_of_le one_pos hCt1).le
                exact Real.rpow_le_rpow hr0.le hrR' (by norm_num)
      _ = (Rset N R).card * (Ct * R ^ (1 / 800 : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ R * (Ct * R ^ (1 / 800 : ℝ)) := by
          refine mul_le_mul_of_nonneg_right ?_ (by have := (lt_of_lt_of_le one_pos hCt1); positivity)
          calc ((Rset N R).card : ℝ) ≤ (⌊R⌋₊ : ℝ) := by exact_mod_cast card_Rset_le N R
            _ ≤ R := Nat.floor_le hR0.le
      _ = Ct * R ^ (801 / 800 : ℝ) := by
          rw [show R ^ (801 / 800 : ℝ) = R ^ (1 : ℝ) * R ^ (1 / 800 : ℝ) from by
            rw [← Real.rpow_add hR0]; norm_num, Real.rpow_one]
          ring
  have h0 : 0 ≤ ∑ r ∈ Rset N R, (r : ℝ)⁻¹ * ∏ p ∈ r.primeFactors, ((p : ℝ) + 1) :=
    Finset.sum_nonneg fun r _ => mul_nonneg (by positivity)
      (Finset.prod_nonneg fun p _ => by positivity)
  calc Hmass N R ≤ (∑ r ∈ Rset N R, (r : ℝ)⁻¹ * ∏ p ∈ r.primeFactors, ((p : ℝ) + 1)) ^ 2 :=
        Hmass_le_sq N R
    _ ≤ (Ct * R ^ (801 / 800 : ℝ)) ^ 2 := pow_le_pow_left₀ h0 hsum 2
    _ = Ct ^ 2 * R ^ (801 / 400 : ℝ) := by
        rw [mul_pow, ← Real.rpow_natCast (R ^ (801 / 800 : ℝ)) 2, ← Real.rpow_mul hR0.le]
        norm_num
lemma LFunction_eq_tsum {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) {s : ℂ}
    (hs : 1 < s.re) :
    χ.LFunction s = ∑' n : ℕ, χ n * (n : ℂ) ^ (-s) := by
  rw [DirichletCharacter.LFunction_eq_LSeries χ hs, LSeries]
  refine tsum_congr fun n => ?_
  have hs0 : s ≠ 0 := by
    intro h; rw [h] at hs; norm_num at hs
  rw [LSeries.term_of_ne_zero' hs0, Complex.cpow_neg, div_eq_mul_inv]
lemma summable_char_cpow {N : ℕ} (χ : DirichletCharacter ℂ N) {s : ℂ} (hs : 1 < s.re) :
    Summable fun n : ℕ => χ n * (n : ℂ) ^ (-s) := by
  have h := DirichletCharacter.LSeriesSummable_of_one_lt_re χ hs
  have hs0 : s ≠ 0 := by
    intro h; rw [h] at hs; norm_num at hs
  refine h.congr fun n => ?_
  rw [LSeries.term_of_ne_zero' hs0, Complex.cpow_neg, div_eq_mul_inv]
lemma tsum_multiples_char_cpow {N : ℕ} (χ : DirichletCharacter ℂ N) (s : ℂ)
    {δ : ℕ} (hδ : δ ≠ 0) :
    ∑' n : ℕ, (if δ ∣ n then χ n * (n : ℂ) ^ (-s) else 0)
      = χ δ * (δ : ℂ) ^ (-s) * ∑' m : ℕ, χ m * (m : ℂ) ^ (-s) := by
  rw [← tsum_mul_left]
  have hinj : Function.Injective (fun m : ℕ => δ * m) := mul_right_injective₀ hδ
  rw [← hinj.tsum_eq (f := fun n : ℕ => if δ ∣ n then χ n * (n : ℂ) ^ (-s) else 0)]
  · refine tsum_congr fun m => ?_
    simp only [dvd_mul_right, if_true, Nat.cast_mul, map_mul,
      Complex.natCast_mul_natCast_cpow]
    ring
  · intro n hn
    simp only [Function.mem_support, ne_eq, ite_eq_right_iff, Classical.not_imp] at hn
    obtain ⟨k, hk⟩ := hn.1
    exact ⟨k, hk.symm⟩
lemma summable_ite_dvd {N : ℕ} (χ : DirichletCharacter ℂ N) {s : ℂ} (hs : 1 < s.re) (δ : ℕ) :
    Summable fun n : ℕ => (if δ ∣ n then χ n * (n : ℂ) ^ (-s) else 0) := by
  refine Summable.of_norm_bounded (summable_char_cpow χ hs).norm fun n => ?_
  split_ifs
  · exact le_rfl
  · rw [norm_zero]; exact norm_nonneg _
lemma Pfun_sq_term_eq (N : ℕ) (R : ℝ) (χ : DirichletCharacter ℂ N) (s : ℂ) {n : ℕ}
    (hn : n ≠ 0) :
    ((Pfun N R n : ℝ) : ℂ) ^ 2 * χ n * (n : ℂ) ^ (-s)
      = ∑ r ∈ Rset N R, ∑ r' ∈ Rset N R, ((r : ℂ) * (r' : ℂ))⁻¹
          * ∑ δ ∈ (r * r').divisors,
              (if δ ∣ n then (hBV r r' δ : ℂ) * (χ n * (n : ℂ) ^ (-s)) else 0) := by
  have hP : ((Pfun N R n : ℝ) : ℂ) ^ 2
      = ∑ r ∈ Rset N R, ∑ r' ∈ Rset N R, ((r : ℂ) * (r' : ℂ))⁻¹
          * ∑ δ ∈ n.divisors, (hBV r r' δ : ℂ) := by
    rw [sq, Pfun, Complex.ofReal_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun r hr => Finset.sum_congr rfl fun r' hr' => ?_
    have hsr : Squarefree r := (mem_Rset.mp hr).2.1
    have hsr' : Squarefree r' := (mem_Rset.mp hr').2.1
    rw [← Complex.ofReal_mul]
    have : psi r n / r * (psi r' n / r') = (psi r n * psi r' n) / (r * r') := by
      rw [div_mul_div_comm]
    rw [this, psi_mul_psi_eq_sum_hBV hsr hsr' hn, Complex.ofReal_div, Complex.ofReal_sum,
      div_eq_inv_mul, Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_natCast]
  rw [hP, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun r hr => ?_
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun r' hr' => ?_
  have hr0 : r ≠ 0 := (mem_Rset.mp hr).2.1.ne_zero
  have hr0' : r' ≠ 0 := (mem_Rset.mp hr').2.1.ne_zero
  rw [mul_assoc, mul_assoc, Finset.sum_mul,
    sum_divisors_hBV_eq hn (mul_ne_zero hr0 hr0') (fun δ => χ n * (n : ℂ) ^ (-s))]
theorem tsum_Pfun_sq_eq_Mh_mul_LFunction (N : ℕ) [NeZero N] (R : ℝ)
    (χ : DirichletCharacter ℂ N) {s : ℂ} (hs : 1 < s.re) :
    ∑' n : ℕ, ((Pfun N R n : ℝ) : ℂ) ^ 2 * χ n * (n : ℂ) ^ (-s)
      = Mh N R χ s * χ.LFunction s := by
  have hs0 : s ≠ 0 := by
    intro h; rw [h] at hs; norm_num at hs
  have hterm : ∀ n : ℕ, ((Pfun N R n : ℝ) : ℂ) ^ 2 * χ n * (n : ℂ) ^ (-s)
      = ∑ r ∈ Rset N R, ∑ r' ∈ Rset N R, ((r : ℂ) * (r' : ℂ))⁻¹
          * ∑ δ ∈ (r * r').divisors,
              (hBV r r' δ : ℂ) * (if δ ∣ n then χ n * (n : ℂ) ^ (-s) else 0) := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · simp [Complex.zero_cpow (neg_ne_zero.mpr hs0)]
    · rw [Pfun_sq_term_eq N R χ s hn]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun r' _ => ?_
      congr 1
      refine Finset.sum_congr rfl fun δ _ => ?_
      split_ifs <;> simp
  simp_rw [hterm]
  have hsumδ : ∀ (r r' : ℕ), ∀ δ ∈ (r * r').divisors,
      Summable fun n : ℕ => (hBV r r' δ : ℂ) * (if δ ∣ n then χ n * (n : ℂ) ^ (-s) else 0) :=
    fun r r' δ _ => (summable_ite_dvd χ hs δ).mul_left _
  rw [Summable.tsum_finsetSum fun r _ => summable_sum fun r' _ =>
    (summable_sum (hsumδ r r')).mul_left _, Mh, Finset.sum_mul]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Summable.tsum_finsetSum fun r' _ => (summable_sum (hsumδ r r')).mul_left _,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun r' _ => ?_
  rw [tsum_mul_left, Summable.tsum_finsetSum (hsumδ r r'), mul_assoc, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun δ hδ => ?_
  have hδ0 : δ ≠ 0 := (Nat.pos_of_mem_divisors hδ).ne'
  rw [tsum_mul_left, tsum_multiples_char_cpow χ s hδ0, LFunction_eq_tsum χ hs]
  ring
noncomputable def PhiR (N : ℕ) (R : ℝ) : ℝ :=
  ∑ r ∈ Rset N R, (r.totient : ℝ) / (r : ℝ) ^ 2
lemma PhiR_nonneg (N : ℕ) (R : ℝ) : 0 ≤ PhiR N R :=
  Finset.sum_nonneg fun r _ => by positivity
lemma PhiR_le_P1 (N : ℕ) (R : ℝ) : PhiR N R ≤ P1 N R := sum_totient_div_sq_le_P1 N R
lemma principal_apply_of_dvd {N : ℕ} {r r' δ : ℕ} (hr : r.Coprime N) (hr' : r'.Coprime N)
    (hδ : δ ∣ r * r') : (1 : DirichletCharacter ℂ N) δ = 1 := by
  have hcop : δ.Coprime N := Nat.Coprime.coprime_dvd_left hδ (Nat.Coprime.mul_left hr hr')
  exact MulChar.one_apply ((ZMod.isUnit_iff_coprime δ N).mpr hcop)
theorem Mh_one_principal (N : ℕ) (R : ℝ) :
    Mh N R (1 : DirichletCharacter ℂ N) 1 = ((PhiR N R : ℝ) : ℂ) := by
  classical
  unfold Mh PhiR
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun r hr => ?_
  obtain ⟨⟨hr1, -⟩, hsr, hrN⟩ := mem_Rset.mp hr
  have hinner : ∀ r' ∈ Rset N R,
      ∑ δ ∈ (r * r').divisors, (hBV r r' δ : ℂ) * (1 : DirichletCharacter ℂ N) δ
          * (δ : ℂ) ^ (-(1 : ℂ))
        = if r = r' then (r.totient : ℂ) else 0 := by
    intro r' hr'
    obtain ⟨-, hsr', hrN'⟩ := mem_Rset.mp hr'
    have h := sum_hBV_div_eq hsr hsr'
    have hc : ((∑ δ ∈ (r * r').divisors, hBV r r' δ / δ : ℝ) : ℂ)
        = ((if r = r' then (r.totient : ℝ) else 0 : ℝ) : ℂ) := by rw [h]
    rw [Complex.ofReal_sum] at hc
    have hc' : ∑ δ ∈ (r * r').divisors, (hBV r r' δ : ℂ) * (1 : DirichletCharacter ℂ N) δ
        * (δ : ℂ) ^ (-(1 : ℂ)) = ∑ δ ∈ (r * r').divisors, ((hBV r r' δ / δ : ℝ) : ℂ) := by
      refine Finset.sum_congr rfl fun δ hδ => ?_
      rw [principal_apply_of_dvd hrN hrN' (Nat.dvd_of_mem_divisors hδ), mul_one,
        Complex.cpow_neg_one, Complex.ofReal_div, div_eq_mul_inv, Complex.ofReal_natCast]
    rw [hc', hc]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl fun r' hr' => by rw [hinner r' hr']]
  simp_rw [mul_ite, mul_zero]
  rw [Finset.sum_ite_eq (Rset N R) r (fun r' => ((r : ℂ) * (r' : ℂ))⁻¹ * (r.totient : ℂ)),
    if_pos hr]
  push_cast
  have : (r : ℂ) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
  field_simp
lemma intervalIntegral_integral_swap {f : ℝ → ℝ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hf : Continuous (Function.uncurry f)) {g : ℝ → ℝ} (hg : Integrable g)
    (hbound : ∀ η ∈ Set.Icc a b, ∀ u, ‖f η u‖ ≤ g u) :
    ∫ η in a..b, ∫ u, f η u = ∫ u, ∫ η in a..b, f η u := by
  rw [intervalIntegral.integral_of_le hab]
  simp_rw [intervalIntegral.integral_of_le hab]
  refine MeasureTheory.integral_integral_swap ?_
  have hprod : (volume.restrict (Set.Ioc a b)).prod (volume : Measure ℝ)
      = (volume.prod volume).restrict (Set.Ioc a b ×ˢ Set.univ) := by
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  have hmeas : AEStronglyMeasurable (Function.uncurry f)
      ((volume.restrict (Set.Ioc a b)).prod volume) := hf.aestronglyMeasurable
  refine Integrable.mono' (g := fun z : ℝ × ℝ => (1 : ℝ) * g z.2) ?_ hmeas ?_
  · have h1 : Integrable (fun _ : ℝ => (1 : ℝ)) (volume.restrict (Set.Ioc a b)) :=
      integrableOn_const (μ := (volume : Measure ℝ)) (s := Set.Ioc a b) (C := (1 : ℝ))
        measure_Ioc_lt_top.ne
    exact Integrable.mul_prod (μ := volume.restrict (Set.Ioc a b)) (ν := volume) h1 hg
  · rw [hprod, ae_restrict_iff' (measurableSet_Ioc.prod MeasurableSet.univ)]
    refine Filter.Eventually.of_forall fun z hz => ?_
    rw [one_mul]
    exact hbound z.1 (Set.Ioc_subset_Icc_self hz.1) z.2
lemma ofReal_div_exp_cpow_neg {n : ℕ} (hn : 0 < n) (η : ℝ) (w : ℂ) :
    (((n : ℝ) / Real.exp η : ℝ) : ℂ) ^ (-w) = (n : ℂ) ^ (-w) * Complex.exp (w * (η : ℂ)) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [ofReal_div_cpow hn' (Real.exp_pos η), Complex.ofReal_exp,
    Complex.cpow_def_of_ne_zero (Complex.exp_ne_zero _),
    Complex.log_exp (by simp; linarith [Real.pi_pos]) (by simp; linarith [Real.pi_pos]),
    Complex.ofReal_natCast]
  rw [show (η : ℂ) * -w = -(w * (η : ℂ)) from by ring, Complex.exp_neg, div_eq_mul_inv, inv_inv]
lemma continuous_Gamma_line_pos {c : ℝ} (hc : 0 < c) :
    Continuous fun u : ℝ => Complex.Gamma ((c : ℂ) + (u : ℂ) * Complex.I) :=
  continuous_Gamma_line' hc
theorem avg_window_eq_integral {c : ℝ} (hc1 : 1 / 100 ≤ c) (hc2 : c ≤ 3) {n : ℕ} (hn : 0 < n)
    (a : ℝ) {ell : ℝ} (hell : 0 < ell) :
    ((((1 / ell) * ∫ η in a..(a + ell), Real.exp (-(n : ℝ) / Real.exp η) : ℝ)) : ℂ)
      = ((1 / (2 * π) : ℝ) : ℂ) * ∫ u : ℝ,
          Complex.Gamma ((c : ℂ) + (u : ℂ) * Complex.I)
            * (n : ℂ) ^ (-((c : ℂ) + (u : ℂ) * Complex.I))
            * avgExp a ell ((c : ℂ) + (u : ℂ) * Complex.I) := by
  have hc0 : 0 < c := by linarith
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hπ : (0 : ℝ) < 2 * π := by positivity
  have hpt : ∀ η : ℝ, ((Real.exp (-(n : ℝ) / Real.exp η) : ℝ) : ℂ)
      = ((1 / (2 * π) : ℝ) : ℂ) * ∫ u : ℝ,
          Complex.Gamma ((c : ℂ) + (u : ℂ) * Complex.I)
            * (n : ℂ) ^ (-((c : ℂ) + (u : ℂ) * Complex.I))
            * Complex.exp (((c : ℂ) + (u : ℂ) * Complex.I) * (η : ℂ)) := by
    intro η
    have hy : (0 : ℝ) < (n : ℝ) / Real.exp η := by positivity
    have h := integral_Gamma_cpow_line hc1 hc2 hy
    have hrw : ∀ u : ℝ, (((n : ℝ) / Real.exp η : ℝ) : ℂ) ^ (-((c : ℂ) + (u : ℂ) * Complex.I))
        * Complex.Gamma ((c : ℂ) + (u : ℂ) * Complex.I)
        = Complex.Gamma ((c : ℂ) + (u : ℂ) * Complex.I)
            * (n : ℂ) ^ (-((c : ℂ) + (u : ℂ) * Complex.I))
            * Complex.exp (((c : ℂ) + (u : ℂ) * Complex.I) * (η : ℂ)) := by
      intro u
      rw [ofReal_div_exp_cpow_neg hn]
      ring
    simp only [hrw] at h
    rw [h, ← mul_assoc, ← Complex.ofReal_mul, show (1 / (2 * π)) * (2 * π) = (1 : ℝ) from by
      field_simp, Complex.ofReal_one, one_mul, neg_div]
  set F : ℝ → ℝ → ℂ := fun η u =>
    Complex.Gamma ((c : ℂ) + (u : ℂ) * Complex.I)
      * (n : ℂ) ^ (-((c : ℂ) + (u : ℂ) * Complex.I))
      * Complex.exp (((c : ℂ) + (u : ℂ) * Complex.I) * (η : ℂ)) with hF
  have hcont : Continuous (Function.uncurry F) := by
    have h1 : Continuous fun z : ℝ × ℝ => Complex.Gamma ((c : ℂ) + (z.2 : ℂ) * Complex.I) :=
      (continuous_Gamma_line_pos hc0).comp continuous_snd
    have h2 : Continuous fun z : ℝ × ℝ => (n : ℂ) ^ (-((c : ℂ) + (z.2 : ℂ) * Complex.I)) := by
      refine Continuous.const_cpow (by fun_prop) (Or.inl ?_)
      exact_mod_cast hn.ne'
    have h3 : Continuous fun z : ℝ × ℝ =>
        Complex.exp (((c : ℂ) + (z.2 : ℂ) * Complex.I) * (z.1 : ℂ)) := by fun_prop
    exact (h1.mul h2).mul h3
  set g : ℝ → ℝ := fun u => ‖Complex.Gamma ((c : ℂ) + (u : ℂ) * Complex.I)‖
    * Real.exp (c * (|a| + ell)) with hg
  have hgint : Integrable g := (integrable_Gamma_line hc1 hc2).norm.mul_const _
  have hbound : ∀ η ∈ Set.Icc a (a + ell), ∀ u, ‖F η u‖ ≤ g u := by
    intro η hη u
    simp only [hF, hg]
    rw [norm_mul, norm_mul, norm_exp_mul_ofReal, Complex.norm_natCast_cpow_of_pos hn]
    have hre : ((c : ℂ) + (u : ℂ) * Complex.I).re = c := by simp
    have hre' : (-((c : ℂ) + (u : ℂ) * Complex.I)).re = -c := by simp
    rw [hre, hre']
    have h1 : (n : ℝ) ^ (-c) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn) (by linarith)
    have h2 : Real.exp (c * η) ≤ Real.exp (c * (|a| + ell)) := by
      refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ hc0.le)
      linarith [hη.2, le_abs_self a]
    have h0 : 0 ≤ ‖Complex.Gamma ((c : ℂ) + (u : ℂ) * Complex.I)‖ := norm_nonneg _
    calc ‖Complex.Gamma ((c : ℂ) + (u : ℂ) * Complex.I)‖ * (n : ℝ) ^ (-c) * Real.exp (c * η)
        ≤ ‖Complex.Gamma ((c : ℂ) + (u : ℂ) * Complex.I)‖ * 1 * Real.exp (c * (|a| + ell)) := by
          gcongr
      _ = _ := by ring
  rw [Complex.ofReal_mul, ← intervalIntegral.integral_ofReal]
  simp_rw [hpt]
  rw [intervalIntegral.integral_const_mul]
  have hswap := intervalIntegral_integral_swap (f := F) (by linarith) hcont hgint hbound
  simp only [hF] at hswap
  rw [hswap]
  have hRHS : ∀ u : ℝ, Complex.Gamma ((c : ℂ) + (u : ℂ) * Complex.I)
      * (n : ℂ) ^ (-((c : ℂ) + (u : ℂ) * Complex.I))
      * avgExp a ell ((c : ℂ) + (u : ℂ) * Complex.I)
      = ((1 / ell : ℝ) : ℂ) * ∫ η in a..(a + ell),
          Complex.Gamma ((c : ℂ) + (u : ℂ) * Complex.I)
            * (n : ℂ) ^ (-((c : ℂ) + (u : ℂ) * Complex.I))
            * Complex.exp (((c : ℂ) + (u : ℂ) * Complex.I) * (η : ℂ)) := by
    intro u
    simp only [avgExp]
    rw [intervalIntegral.integral_const_mul]
    ring
  simp_rw [hRHS]
  rw [MeasureTheory.integral_const_mul]
  ring
theorem Wwin_eq_integral (M0 X : ℝ) {ell : ℝ} (hell : 0 < ell)
    {c : ℝ} (hc1 : 1 / 100 ≤ c) (hc2 : c ≤ 3) {n : ℕ} (hn : 0 < n) :
    ((Wwin M0 X ell n : ℝ) : ℂ)
      = ((1 / (2 * π) : ℝ) : ℂ) * ∫ u : ℝ,
          Complex.Gamma ((c : ℂ) + (u : ℂ) * Complex.I)
            * (n : ℂ) ^ (-((c : ℂ) + (u : ℂ) * Complex.I))
            * Kker M0 X ell ((c : ℂ) + (u : ℂ) * Complex.I) := by
  have hc0 : 0 < c := by linarith
  rw [Wwin, Complex.ofReal_sub, avg_window_eq_integral hc1 hc2 hn (Real.log X) hell,
    avg_window_eq_integral hc1 hc2 hn (Real.log M0) hell, ← mul_sub]
  congr 1
  have hint : ∀ a : ℝ, Integrable fun u : ℝ =>
      Complex.Gamma ((c : ℂ) + (u : ℂ) * Complex.I)
        * (n : ℂ) ^ (-((c : ℂ) + (u : ℂ) * Complex.I))
        * avgExp a ell ((c : ℂ) + (u : ℂ) * Complex.I) := by
    intro a
    have hcont : Continuous fun u : ℝ =>
        Complex.Gamma ((c : ℂ) + (u : ℂ) * Complex.I)
          * (n : ℂ) ^ (-((c : ℂ) + (u : ℂ) * Complex.I))
          * avgExp a ell ((c : ℂ) + (u : ℂ) * Complex.I) := by
      refine ((continuous_Gamma_line_pos hc0).mul ?_).mul ?_
      · refine Continuous.const_cpow (by fun_prop) (Or.inl ?_)
        exact_mod_cast hn.ne'
      · exact (differentiable_avgExp a ell).continuous.comp (by fun_prop)
    refine Integrable.mono' ((integrable_Gamma_line hc1 hc2).norm.mul_const
      (Real.exp (3 * (|a| + ell)))) hcont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun u => ?_)
    rw [norm_mul, norm_mul, Complex.norm_natCast_cpow_of_pos hn]
    have hre' : (-((c : ℂ) + (u : ℂ) * Complex.I)).re = -c := by simp
    rw [hre']
    have h1 : (n : ℝ) ^ (-c) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn) (by linarith)
    have h2 : ‖avgExp a ell ((c : ℂ) + (u : ℂ) * Complex.I)‖ ≤ Real.exp (3 * (|a| + ell)) := by
      have hbd : ‖∫ η in a..(a + ell), Complex.exp (((c : ℂ) + (u : ℂ) * Complex.I) * (η : ℂ))‖
          ≤ Real.exp (3 * (|a| + ell)) * |(a + ell) - a| := by
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun η hη => ?_
        rw [Set.uIoc_of_le (by linarith)] at hη
        rw [norm_exp_mul_ofReal]
        have hre : ((c : ℂ) + (u : ℂ) * Complex.I).re = c := by simp
        rw [hre]
        refine Real.exp_le_exp.mpr ?_
        have hη1 : η ≤ |a| + ell := by linarith [hη.2, le_abs_self a]
        have hη2 : -(|a| + ell) ≤ η := by linarith [hη.1, neg_abs_le a]
        nlinarith [mul_le_mul_of_nonneg_left hη1 hc0.le, abs_nonneg a]
      rw [avgExp, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
      rw [add_sub_cancel_left, abs_of_pos hell] at hbd
      calc 1 / ell * ‖∫ η in a..(a + ell),
              Complex.exp (((c : ℂ) + (u : ℂ) * Complex.I) * (η : ℂ))‖
          ≤ 1 / ell * (Real.exp (3 * (|a| + ell)) * ell) := by gcongr
        _ = Real.exp (3 * (|a| + ell)) := by field_simp
    have h0 : 0 ≤ ‖Complex.Gamma ((c : ℂ) + (u : ℂ) * Complex.I)‖ := norm_nonneg _
    calc ‖Complex.Gamma ((c : ℂ) + (u : ℂ) * Complex.I)‖ * (n : ℝ) ^ (-c)
          * ‖avgExp a ell ((c : ℂ) + (u : ℂ) * Complex.I)‖
        ≤ ‖Complex.Gamma ((c : ℂ) + (u : ℂ) * Complex.I)‖ * 1 * Real.exp (3 * (|a| + ell)) := by
          gcongr
      _ = _ := by ring
  rw [← integral_sub (hint _) (hint _)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  simp only [Kker]
  ring
noncomputable def Bgram (N : ℕ) (R M0 X ell : ℝ) (χ : DirichletCharacter ℂ N) (𝔰 : ℂ) : ℂ :=
  Bgen (bMaj N R M0 X ell) χ 𝔰
noncomputable def gramInt (N : ℕ) [NeZero N] (R M0 X ell : ℝ) (χ : DirichletCharacter ℂ N)
    (𝔰 : ℂ) (c u : ℝ) : ℂ :=
  Complex.Gamma ((c : ℂ) + (u : ℂ) * Complex.I) * Kker M0 X ell ((c : ℂ) + (u : ℂ) * Complex.I)
    * Mh N R χ (1 + 𝔰 + ((c : ℂ) + (u : ℂ) * Complex.I))
    * χ.LFunction (1 + 𝔰 + ((c : ℂ) + (u : ℂ) * Complex.I))
noncomputable def Brem (N : ℕ) [NeZero N] (R M0 X ell : ℝ) (χ : DirichletCharacter ℂ N)
    (𝔰 : ℂ) : ℂ :=
  ((1 / (2 * π) : ℝ) : ℂ) * ∫ u : ℝ, gramInt N R M0 X ell χ 𝔰 (-(99 / 100)) u
noncomputable def Gfull (N : ℕ) [NeZero N] (R M0 X ell : ℝ) (χ : DirichletCharacter ℂ N)
    (𝔰 : ℂ) (w : ℂ) : ℂ :=
  G1 M0 X ell w * Mh N R χ (1 + 𝔰 + w) * χ.LFunction (1 + 𝔰 + w)
lemma gramInt_eq_Gfull (N : ℕ) [NeZero N] (R M0 X : ℝ) {ell : ℝ} (hell : 0 < ell)
    (χ : DirichletCharacter ℂ N) (𝔰 : ℂ) {c : ℝ} (hc : c ≠ 0) (u : ℝ) :
    gramInt N R M0 X ell χ 𝔰 c u = Gfull N R M0 X ell χ 𝔰 ((c : ℂ) + (u : ℂ) * Complex.I) := by
  have hw : (c : ℂ) + (u : ℂ) * Complex.I ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
    exact hc this
  rw [gramInt, Gfull, G1_eq_of_ne _ _ hell hw]
lemma bMaj_zero (N : ℕ) (R M0 X ell : ℝ) : bMaj N R M0 X ell 0 = 0 := by
  simp [bMaj]
noncomputable def Tanc (N : ℕ) (R M0 X ell : ℝ) (χ : DirichletCharacter ℂ N) (𝔰 : ℂ) (n : ℕ)
    (u : ℝ) : ℂ :=
  Complex.Gamma (1 + (u : ℂ) * Complex.I) * Kker M0 X ell (1 + (u : ℂ) * Complex.I)
    * (((Pfun N R n : ℝ) : ℂ) ^ 2 * χ n * (n : ℂ) ^ (-(1 + 𝔰 + (1 + (u : ℂ) * Complex.I))))
lemma Tanc_zero (N : ℕ) (R M0 X ell : ℝ) (χ : DirichletCharacter ℂ N) {𝔰 : ℂ} (hx : 0 ≤ 𝔰.re)
    (u : ℝ) : Tanc N R M0 X ell χ 𝔰 0 u = 0 := by
  have hne : -(1 + 𝔰 + (1 + (u : ℂ) * Complex.I)) ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
    linarith
  have h0 : ((0 : ℕ) : ℂ) ^ (-(1 + 𝔰 + (1 + (u : ℂ) * Complex.I))) = 0 := by
    simp only [Nat.cast_zero]
    exact Complex.zero_cpow hne
  rw [Tanc, h0]
  simp
lemma bMaj_term_eq_integral (N : ℕ) (R M0 X : ℝ) {ell : ℝ} (hell : 0 < ell)
    (χ : DirichletCharacter ℂ N) {𝔰 : ℂ} (hx : 0 ≤ 𝔰.re) (n : ℕ) :
    ((bMaj N R M0 X ell n : ℝ) : ℂ) * χ n * (n : ℂ) ^ (-𝔰)
      = ((1 / (2 * π) : ℝ) : ℂ) * ∫ u : ℝ, Tanc N R M0 X ell χ 𝔰 n u := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [bMaj_zero, Tanc_zero N R M0 X ell χ hx]
  have hnc : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hW := Wwin_eq_integral M0 X hell (c := 1) (by norm_num) (by norm_num) hn
  simp only [Complex.ofReal_one] at hW
  rw [bMaj, Complex.ofReal_mul, Complex.ofReal_mul, hW, Complex.ofReal_inv, Complex.ofReal_natCast,
    Complex.ofReal_pow]
  have hpow : ∀ u : ℝ, (n : ℂ)⁻¹ * (n : ℂ) ^ (-𝔰) * (n : ℂ) ^ (-(1 + (u : ℂ) * Complex.I))
      = (n : ℂ) ^ (-(1 + 𝔰 + (1 + (u : ℂ) * Complex.I))) := by
    intro u
    rw [show -(1 + 𝔰 + (1 + (u : ℂ) * Complex.I))
        = (-1) + (-𝔰) + (-(1 + (u : ℂ) * Complex.I)) from by ring,
      Complex.cpow_add _ _ hnc, Complex.cpow_add _ _ hnc, Complex.cpow_neg_one]
  have hrw : ∀ u : ℝ, Tanc N R M0 X ell χ 𝔰 n u
      = ((n : ℂ)⁻¹ * ((Pfun N R n : ℝ) : ℂ) ^ 2 * χ n * (n : ℂ) ^ (-𝔰))
        * (Complex.Gamma (1 + (u : ℂ) * Complex.I) * (n : ℂ) ^ (-(1 + (u : ℂ) * Complex.I))
          * Kker M0 X ell (1 + (u : ℂ) * Complex.I)) := by
    intro u
    rw [Tanc, ← hpow u]
    ring
  simp_rw [hrw]
  rw [integral_const_mul]
  ring
lemma norm_Tanc_le (N : ℕ) (R M0 X : ℝ) {ell : ℝ} (hM0 : 0 ≤ Real.log M0)
    (hX : 0 ≤ Real.log X) (hell : 0 < ell) (χ : DirichletCharacter ℂ N) {𝔰 : ℂ} (hx : 0 ≤ 𝔰.re)
    (n : ℕ) (u : ℝ) :
    ‖Tanc N R M0 X ell χ 𝔰 n u‖
      ≤ ((Real.exp (Real.log X + ell) + Real.exp (Real.log M0 + ell)) * (⌊R⌋₊ : ℝ) ^ 2
          * ((n : ℝ) ^ 2)⁻¹) * ‖Complex.Gamma (1 + (u : ℂ) * Complex.I)‖ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [Tanc_zero N R M0 X ell χ hx, norm_zero]; positivity
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  rw [Tanc, norm_mul, norm_mul, norm_mul, norm_mul, norm_pow, Complex.norm_real,
    Real.norm_eq_abs, Complex.norm_natCast_cpow_of_pos hn]
  have hre : (-(1 + 𝔰 + (1 + (u : ℂ) * Complex.I))).re = -(2 + 𝔰.re) := by simp; ring
  rw [hre]
  have hK : ‖Kker M0 X ell (1 + (u : ℂ) * Complex.I)‖
      ≤ Real.exp (Real.log X + ell) + Real.exp (Real.log M0 + ell) :=
    norm_Kker_le_of_re_le_one hM0 hX hell (by simp)
  have hP : |Pfun N R n| ^ 2 ≤ (⌊R⌋₊ : ℝ) ^ 2 :=
    pow_le_pow_left₀ (abs_nonneg _) (abs_Pfun_le N R n) 2
  have hχ : ‖χ n‖ ≤ 1 := χ.norm_le_one _
  have hpow : (n : ℝ) ^ (-(2 + 𝔰.re)) ≤ ((n : ℝ) ^ 2)⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_neg (by linarith)]
    refine Real.rpow_le_rpow_of_exponent_le hn' ?_
    push_cast; linarith
  have h0 : 0 ≤ ‖Complex.Gamma (1 + (u : ℂ) * Complex.I)‖ := norm_nonneg _
  calc ‖Complex.Gamma (1 + (u : ℂ) * Complex.I)‖ * ‖Kker M0 X ell (1 + (u : ℂ) * Complex.I)‖
        * (|Pfun N R n| ^ 2 * ‖χ n‖ * (n : ℝ) ^ (-(2 + 𝔰.re)))
      ≤ ‖Complex.Gamma (1 + (u : ℂ) * Complex.I)‖
        * (Real.exp (Real.log X + ell) + Real.exp (Real.log M0 + ell))
        * ((⌊R⌋₊ : ℝ) ^ 2 * 1 * ((n : ℝ) ^ 2)⁻¹) := by gcongr
    _ = _ := by ring
lemma continuous_Tanc (N : ℕ) (R M0 X ell : ℝ) (χ : DirichletCharacter ℂ N) {𝔰 : ℂ}
    (hx : 0 ≤ 𝔰.re) (n : ℕ) : Continuous fun u : ℝ => Tanc N R M0 X ell χ 𝔰 n u := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [Tanc_zero N R M0 X ell χ hx]; exact continuous_const
  have hnc : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hΓ : Continuous fun u : ℝ => Complex.Gamma (1 + (u : ℂ) * Complex.I) := by
    have h1 : Continuous fun u : ℝ => Complex.Gamma (((1 : ℝ) : ℂ) + (u : ℂ) * Complex.I) :=
      continuous_Gamma_line_pos one_pos
    simpa using h1
  have hK : Continuous fun u : ℝ => Kker M0 X ell (1 + (u : ℂ) * Complex.I) :=
    (differentiable_Kker M0 X ell).continuous.comp (by fun_prop)
  have hc : Continuous fun u : ℝ => (n : ℂ) ^ (-(1 + 𝔰 + (1 + (u : ℂ) * Complex.I))) :=
    Continuous.const_cpow (by fun_prop) (Or.inl hnc)
  unfold Tanc
  exact (hΓ.mul hK).mul ((continuous_const.mul continuous_const).mul hc)
lemma integrable_Tanc (N : ℕ) (R M0 X : ℝ) {ell : ℝ} (hM0 : 0 ≤ Real.log M0)
    (hX : 0 ≤ Real.log X) (hell : 0 < ell) (χ : DirichletCharacter ℂ N) {𝔰 : ℂ} (hx : 0 ≤ 𝔰.re)
    (n : ℕ) : Integrable fun u : ℝ => Tanc N R M0 X ell χ 𝔰 n u := by
  have hΓ : Integrable fun u : ℝ => ‖Complex.Gamma (1 + (u : ℂ) * Complex.I)‖ := by
    have h1 : Integrable fun u : ℝ => Complex.Gamma (((1 : ℝ) : ℂ) + (u : ℂ) * Complex.I) :=
      integrable_Gamma_line (by norm_num) (by norm_num)
    simpa using h1.norm
  refine Integrable.mono' (hΓ.const_mul _) (continuous_Tanc N R M0 X ell χ hx n).aestronglyMeasurable
    (Filter.Eventually.of_forall fun u => norm_Tanc_le N R M0 X hM0 hX hell χ hx n u)
lemma tsum_Tanc (N : ℕ) [NeZero N] (R M0 X ell : ℝ) (χ : DirichletCharacter ℂ N) {𝔰 : ℂ}
    (hx : 0 ≤ 𝔰.re) (u : ℝ) :
    ∑' n : ℕ, Tanc N R M0 X ell χ 𝔰 n u = gramInt N R M0 X ell χ 𝔰 1 u := by
  unfold Tanc
  rw [tsum_mul_left]
  have hs : 1 < (1 + 𝔰 + (1 + (u : ℂ) * Complex.I)).re := by simp; linarith
  rw [tsum_Pfun_sq_eq_Mh_mul_LFunction N R χ hs, gramInt]
  simp only [Complex.ofReal_one]
  ring
theorem Bgram_eq_integral_anchor (N : ℕ) [NeZero N] (R M0 X : ℝ) {ell : ℝ}
    (hM0 : 0 ≤ Real.log M0) (hX : 0 ≤ Real.log X) (hell : 0 < ell)
    (χ : DirichletCharacter ℂ N) {𝔰 : ℂ} (hx : 0 ≤ 𝔰.re) :
    Bgram N R M0 X ell χ 𝔰 = ((1 / (2 * π) : ℝ) : ℂ) * ∫ u : ℝ, gramInt N R M0 X ell χ 𝔰 1 u := by
  rw [Bgram, Bgen]
  simp_rw [bMaj_term_eq_integral N R M0 X hell χ hx]
  rw [tsum_mul_left]
  congr 1
  have hΓ : Integrable fun u : ℝ => ‖Complex.Gamma (1 + (u : ℂ) * Complex.I)‖ := by
    have h1 : Integrable fun u : ℝ => Complex.Gamma (((1 : ℝ) : ℂ) + (u : ℂ) * Complex.I) :=
      integrable_Gamma_line (by norm_num) (by norm_num)
    simpa using h1.norm
  set CG : ℝ := ∫ u : ℝ, ‖Complex.Gamma (1 + (u : ℂ) * Complex.I)‖ with hCG
  set KB : ℝ := (Real.exp (Real.log X + ell) + Real.exp (Real.log M0 + ell)) * (⌊R⌋₊ : ℝ) ^ 2
    with hKB
  have hbnd : ∀ n : ℕ, ∫ u : ℝ, ‖Tanc N R M0 X ell χ 𝔰 n u‖ ≤ (KB * ((n : ℝ) ^ 2)⁻¹) * CG := by
    intro n
    calc ∫ u : ℝ, ‖Tanc N R M0 X ell χ 𝔰 n u‖
        ≤ ∫ u : ℝ, (KB * ((n : ℝ) ^ 2)⁻¹) * ‖Complex.Gamma (1 + (u : ℂ) * Complex.I)‖ :=
          integral_mono_of_nonneg (Filter.Eventually.of_forall fun u => norm_nonneg _)
            (hΓ.const_mul _)
            (Filter.Eventually.of_forall fun u => norm_Tanc_le N R M0 X hM0 hX hell χ hx n u)
      _ = (KB * ((n : ℝ) ^ 2)⁻¹) * CG := integral_const_mul _ _
  have hsummable : Summable fun n : ℕ => ∫ u : ℝ, ‖Tanc N R M0 X ell χ 𝔰 n u‖ := by
    refine Summable.of_nonneg_of_le (fun n => integral_nonneg fun u => norm_nonneg _) hbnd ?_
    have hb : Summable (fun n : ℕ => ((n : ℝ) ^ 2)⁻¹) := Real.summable_nat_pow_inv.mpr one_lt_two
    exact (hb.mul_left KB).mul_right CG
  rw [integral_tsum_of_summable_integral_norm
    (fun n => integrable_Tanc N R M0 X hM0 hX hell χ hx n) hsummable]
  exact integral_congr_ae (Filter.Eventually.of_forall fun u => tsum_Tanc N R M0 X ell χ hx u)
lemma norm_LFunction_crude {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) {s : ℂ}
    (h1 : 1 / 100 ≤ s.re) (hs1 : 97 / 100 ≤ ‖s - 1‖) :
    ‖χ.LFunction s‖ ≤ 600000 * 2 ^ N.primeFactors.card * ((N : ℝ) * (|s.im| + 3)) ^ 2 := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have ht0 : 0 ≤ |s.im| := abs_nonneg _
  have hbase : (1 : ℝ) ≤ (N : ℝ) * (|s.im| + 3) := by nlinarith
  have hbase2 : (0 : ℝ) ≤ (N : ℝ) * (|s.im| + 2) := by positivity
  have hB : Real.log ((N : ℝ) * (|s.im| + 3)) ≤ (N : ℝ) * (|s.im| + 3) := by
    have := Real.log_le_sub_one_of_pos (by positivity : 0 < (N : ℝ) * (|s.im| + 3)); linarith
  have hlog0 : 0 ≤ Real.log ((N : ℝ) * (|s.im| + 3)) := Real.log_nonneg hbase
  have h2ω : (1 : ℝ) ≤ 2 ^ N.primeFactors.card := one_le_pow₀ (by norm_num)
  have hsq : 1 ≤ ((N : ℝ) * (|s.im| + 3)) ^ 2 := one_le_pow₀ hbase
  have hmono : ∀ e : ℝ, e ≤ 1 → ((N : ℝ) * (|s.im| + 2)) ^ e ≤ (N : ℝ) * (|s.im| + 3) := by
    intro e he
    calc ((N : ℝ) * (|s.im| + 2)) ^ e ≤ ((N : ℝ) * (|s.im| + 2)) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by nlinarith) he
      _ = (N : ℝ) * (|s.im| + 2) := Real.rpow_one _
      _ ≤ (N : ℝ) * (|s.im| + 3) := by nlinarith
  rcases le_or_gt s.re 2 with hle | hgt
  · have hs1' : s ≠ 1 := by
      intro h; rw [h, sub_self, norm_zero] at hs1; norm_num at hs1
    have h := norm_LFunction_le_convexity_all χ (Or.inr hs1') (by linarith) hle
    refine h.trans ?_
    have hA := hmono (max ((1 - s.re) / 2) 0) (max_le (by linarith) (by norm_num))
    have hC : 1 / ‖s - 1‖ ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
    have hAB : ((N : ℝ) * (|s.im| + 2)) ^ (max ((1 - s.re) / 2) 0)
        * Real.log ((N : ℝ) * (|s.im| + 3)) ≤ ((N : ℝ) * (|s.im| + 3)) ^ 2 := by
      rw [sq]; exact mul_le_mul hA hB hlog0 (by linarith)
    calc 200000 * 2 ^ N.primeFactors.card
          * (((N : ℝ) * (|s.im| + 2)) ^ (max ((1 - s.re) / 2) 0)
              * Real.log ((N : ℝ) * (|s.im| + 3)) + 1 / ‖s - 1‖)
        ≤ 200000 * 2 ^ N.primeFactors.card * (((N : ℝ) * (|s.im| + 3)) ^ 2 + 2) := by
          gcongr
      _ ≤ 600000 * 2 ^ N.primeFactors.card * ((N : ℝ) * (|s.im| + 3)) ^ 2 := by
          nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ 2 ^ N.primeFactors.card) (by linarith : (0:ℝ) ≤ ((N : ℝ) * (|s.im| + 3)) ^ 2 - 1)]
  · have hs99 : 99 / 100 ≤ ‖s - 1‖ := by
      have := Complex.abs_re_le_norm (s - 1)
      rw [Complex.sub_re, Complex.one_re, abs_of_pos (by linarith)] at this
      linarith
    have h := norm_LFunction_strip_le χ hs99 h1
    refine h.trans ?_
    have hA := hmono (1 / 2) (by norm_num)
    have hAB : ((N : ℝ) * (|s.im| + 2)) ^ (1 / 2 : ℝ) * Real.log ((N : ℝ) * (|s.im| + 3))
        ≤ ((N : ℝ) * (|s.im| + 3)) ^ 2 := by
      rw [sq]; exact mul_le_mul hA hB hlog0 (by linarith)
    gcongr
noncomputable def Kbig (N : ℕ) (R M0 X ell : ℝ) (𝔰 : ℂ) : ℝ :=
  (Real.exp (Real.log X + ell) + Real.exp (Real.log M0 + ell)) * Hmass N R
    * (600000 * 2 ^ N.primeFactors.card * ((N : ℝ) * (|𝔰.im| + 3)) ^ 2)
lemma Kbig_nonneg (N : ℕ) (R M0 X ell : ℝ) (𝔰 : ℂ) : 0 ≤ Kbig N R M0 X ell 𝔰 := by
  unfold Kbig
  have := Hmass_nonneg N R
  positivity
lemma differentiableAt_Gfull (N : ℕ) [NeZero N] (R M0 X ell : ℝ) (χ : DirichletCharacter ℂ N)
    (𝔰 : ℂ) {w : ℂ} (hw : -1 < w.re) (hL : 1 + 𝔰 + w ≠ 1 ∨ χ ≠ 1) :
    DifferentiableAt ℂ (Gfull N R M0 X ell χ 𝔰) w := by
  have hlin : DifferentiableAt ℂ (fun w : ℂ => 1 + 𝔰 + w) w := by fun_prop
  have hM : DifferentiableAt ℂ (fun w : ℂ => Mh N R χ (1 + 𝔰 + w)) w :=
    (differentiable_Mh N R χ (1 + 𝔰 + w)).comp w hlin
  have hL' : DifferentiableAt ℂ (fun w : ℂ => χ.LFunction (1 + 𝔰 + w)) w :=
    (DirichletCharacter.differentiableAt_LFunction χ (1 + 𝔰 + w) hL).comp w hlin
  exact ((differentiableAt_G1 M0 X ell hw).mul hM).mul hL'
lemma norm_Gfull_le (N : ℕ) [NeZero N] (R M0 X : ℝ) {ell : ℝ} (hM0 : 0 ≤ Real.log M0)
    (hX : 0 ≤ Real.log X) (hell : 0 < ell) (χ : DirichletCharacter ℂ N) {𝔰 : ℂ} (hx : 0 ≤ 𝔰.re)
    {w : ℂ} (hw0 : w ≠ 0) (hw1 : -(99 / 100) ≤ w.re) (hw2 : w.re ≤ 1)
    (hdist : 97 / 100 ≤ ‖𝔰 + w‖) :
    ‖Gfull N R M0 X ell χ 𝔰 w‖ ≤ ‖Complex.Gamma w‖ * Kbig N R M0 X ell 𝔰 * (1 + |w.im|) ^ 2 := by
  rw [Gfull, G1_eq_of_ne _ _ hell hw0, norm_mul, norm_mul, norm_mul, Kbig]
  have hK := norm_Kker_le_of_re_le_one hM0 hX hell hw2
  have hsre : (1 + 𝔰 + w).re = 1 + 𝔰.re + w.re := by simp
  have hsim : (1 + 𝔰 + w).im = 𝔰.im + w.im := by simp
  have hM := norm_Mh_le N R χ (s := 1 + 𝔰 + w) (by rw [hsre]; linarith)
  have hL := norm_LFunction_crude χ (s := 1 + 𝔰 + w) (by rw [hsre]; linarith)
    (by rw [show 1 + 𝔰 + w - 1 = 𝔰 + w from by ring]; exact hdist)
  rw [hsim] at hL
  have hθv : |𝔰.im + w.im| + 3 ≤ (|𝔰.im| + 3) * (1 + |w.im|) := by
    have h1 := abs_add_le 𝔰.im w.im
    nlinarith [abs_nonneg 𝔰.im, abs_nonneg w.im]
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have hL' : ‖χ.LFunction (1 + 𝔰 + w)‖
      ≤ 600000 * 2 ^ N.primeFactors.card * ((N : ℝ) * (|𝔰.im| + 3)) ^ 2 * (1 + |w.im|) ^ 2 := by
    refine hL.trans ?_
    rw [mul_assoc (600000 * (2 : ℝ) ^ N.primeFactors.card), ← mul_pow]
    refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ 2) (by positivity)
    calc (N : ℝ) * (|𝔰.im + w.im| + 3) ≤ (N : ℝ) * ((|𝔰.im| + 3) * (1 + |w.im|)) :=
          mul_le_mul_of_nonneg_left hθv hN0
      _ = (N : ℝ) * (|𝔰.im| + 3) * (1 + |w.im|) := by ring
  have hΓ0 : 0 ≤ ‖Complex.Gamma w‖ := norm_nonneg _
  have hHm := Hmass_nonneg N R
  calc ‖Complex.Gamma w‖ * ‖Kker M0 X ell w‖ * ‖Mh N R χ (1 + 𝔰 + w)‖
        * ‖χ.LFunction (1 + 𝔰 + w)‖
      ≤ ‖Complex.Gamma w‖ * (Real.exp (Real.log X + ell) + Real.exp (Real.log M0 + ell))
        * Hmass N R
        * (600000 * 2 ^ N.primeFactors.card * ((N : ℝ) * (|𝔰.im| + 3)) ^ 2
          * (1 + |w.im|) ^ 2) := by gcongr
    _ = _ := by ring
lemma integrable_gramInt_line (N : ℕ) [NeZero N] (R M0 X : ℝ) {ell : ℝ} (hM0 : 0 ≤ Real.log M0)
    (hX : 0 ≤ Real.log X) (hell : 0 < ell) (χ : DirichletCharacter ℂ N) {𝔰 : ℂ} (hx : 0 ≤ 𝔰.re)
    {c : ℝ} (hc1 : -(99 / 100) ≤ c) (hc2 : c ≤ 1) (hc3 : 1 / 100 ≤ |c|) (hc4 : 1 / 100 ≤ |c + 1|)
    (hdist : ∀ u : ℝ, 97 / 100 ≤ ‖𝔰 + ((c : ℂ) + (u : ℂ) * Complex.I)‖) :
    Integrable fun u : ℝ => gramInt N R M0 X ell χ 𝔰 c u := by
  have hc0 : c ≠ 0 := by
    intro h; rw [h, abs_zero] at hc3; norm_num at hc3
  have hw0 : ∀ u : ℝ, (c : ℂ) + (u : ℂ) * Complex.I ≠ 0 := by
    intro u h
    have := congrArg Complex.re h
    simp at this
    exact hc0 this
  have hwre : ∀ u : ℝ, ((c : ℂ) + (u : ℂ) * Complex.I).re = c := by intro u; simp
  have hwim : ∀ u : ℝ, ((c : ℂ) + (u : ℂ) * Complex.I).im = u := by intro u; simp
  have hpole : ∀ u : ℝ, 1 + 𝔰 + ((c : ℂ) + (u : ℂ) * Complex.I) ≠ 1 := by
    intro u h
    have h' : 𝔰 + ((c : ℂ) + (u : ℂ) * Complex.I) = 0 := by linear_combination h
    have := hdist u
    rw [h', norm_zero] at this
    norm_num at this
  have hcont : Continuous fun u : ℝ => gramInt N R M0 X ell χ 𝔰 c u := by
    simp_rw [gramInt_eq_Gfull N R M0 X hell χ 𝔰 hc0]
    refine continuous_iff_continuousAt.mpr fun u => ?_
    have hline : Continuous fun u : ℝ => (c : ℂ) + (u : ℂ) * Complex.I := by fun_prop
    exact ContinuousAt.comp (f := fun u : ℝ => (c : ℂ) + (u : ℂ) * Complex.I)
      (differentiableAt_Gfull N R M0 X ell χ 𝔰 (by rw [hwre]; linarith)
        (Or.inl (hpole u))).continuousAt hline.continuousAt
  refine Integrable.mono' ((GammaStrip.integrable_norm_Gamma_line (by linarith) (by linarith)
    hc3 hc4).mul_const (Kbig N R M0 X ell 𝔰)) hcont.aestronglyMeasurable
    (Filter.Eventually.of_forall fun u => ?_)
  rw [gramInt_eq_Gfull N R M0 X hell χ 𝔰 hc0]
  have := norm_Gfull_le N R M0 X hM0 hX hell χ hx (hw0 u) (by rw [hwre]; exact hc1)
    (by rw [hwre]; exact hc2) (hdist u)
  rw [hwim] at this
  linarith
lemma norm_integral_Gfull_horiz_le (N : ℕ) [NeZero N] (R M0 X : ℝ) {ell : ℝ}
    (hM0 : 0 ≤ Real.log M0) (hX : 0 ≤ Real.log X) (hell : 0 < ell)
    (χ : DirichletCharacter ℂ N) {𝔰 : ℂ} (hx : 0 ≤ 𝔰.re)
    {T : ℝ} (hT : |𝔰.im| + 1 ≤ T) {v : ℝ} (hv : v = T ∨ v = -T) :
    ‖∫ x in (-(99 / 100) : ℝ)..1, Gfull N R M0 X ell χ 𝔰 ((x : ℂ) + (v : ℂ) * Complex.I)‖
      ≤ ((201 * GammaStrip.CGamma * Kbig N R M0 X ell 𝔰) * ((1 + T) ^ 2 * Real.exp (-T)))
        * |(1 : ℝ) - (-(99 / 100))| := by
  have hT1 : 1 ≤ T := by linarith [abs_nonneg 𝔰.im]
  refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx' => ?_
  rw [Set.uIoc_of_le (by norm_num)] at hx'
  have hxre : ((x : ℂ) + (v : ℂ) * Complex.I).re = x := by simp
  have hxim : ((x : ℂ) + (v : ℂ) * Complex.I).im = v := by simp
  have habsv : |v| = T := by
    rcases hv with rfl | rfl
    · exact abs_of_nonneg (by linarith)
    · rw [abs_neg]; exact abs_of_nonneg (by linarith)
  have hw0 : (x : ℂ) + (v : ℂ) * Complex.I ≠ 0 := by
    intro h
    have := congrArg Complex.im h
    rw [hxim] at this
    simp at this
    rw [this, abs_zero] at habsv
    linarith
  have hnorm1 : (1 : ℝ) ≤ ‖(x : ℂ) + (v : ℂ) * Complex.I‖ := by
    have := Complex.abs_im_le_norm ((x : ℂ) + (v : ℂ) * Complex.I)
    rw [hxim, habsv] at this
    linarith
  have hnorm2 : (1 : ℝ) ≤ ‖((x : ℂ) + (v : ℂ) * Complex.I) + 1‖ := by
    have := Complex.abs_im_le_norm (((x : ℂ) + (v : ℂ) * Complex.I) + 1)
    simp only [Complex.add_im, Complex.one_im, add_zero, hxim] at this
    rw [habsv] at this
    linarith
  have hdist : 97 / 100 ≤ ‖𝔰 + ((x : ℂ) + (v : ℂ) * Complex.I)‖ := by
    have hle := Complex.abs_im_le_norm (𝔰 + ((x : ℂ) + (v : ℂ) * Complex.I))
    simp only [Complex.add_im, hxim] at hle
    have h := abs_sub_abs_le_abs_sub v (-𝔰.im)
    rw [abs_neg, sub_neg_eq_add, habsv] at h
    have h3 : |𝔰.im + v| = |v + 𝔰.im| := by rw [add_comm]
    linarith
  have hΓ : ‖Complex.Gamma ((x : ℂ) + (v : ℂ) * Complex.I)‖
      ≤ 201 * GammaStrip.CGamma * Real.exp (-T) := by
    have := GammaStrip.norm_Gamma_le_of_dist ((x : ℂ) + (v : ℂ) * Complex.I)
      (by rw [hxre]; linarith [hx'.1]) (by rw [hxre]; linarith [hx'.2])
      (by linarith) (by linarith)
    rwa [hxim, habsv] at this
  have hbd := norm_Gfull_le N R M0 X hM0 hX hell χ hx hw0 (by rw [hxre]; exact hx'.1.le)
    (by rw [hxre]; exact hx'.2) hdist
  rw [hxim, habsv] at hbd
  refine hbd.trans ?_
  have hK := Kbig_nonneg N R M0 X ell 𝔰
  calc ‖Complex.Gamma ((x : ℂ) + (v : ℂ) * Complex.I)‖ * Kbig N R M0 X ell 𝔰 * (1 + T) ^ 2
      ≤ (201 * GammaStrip.CGamma * Real.exp (-T)) * Kbig N R M0 X ell 𝔰 * (1 + T) ^ 2 := by
        gcongr
    _ = _ := by ring
open Filter Topology in
lemma tendsto_Gfull_horiz (N : ℕ) [NeZero N] (R M0 X : ℝ) {ell : ℝ}
    (hM0 : 0 ≤ Real.log M0) (hX : 0 ≤ Real.log X) (hell : 0 < ell)
    (χ : DirichletCharacter ℂ N) {𝔰 : ℂ} (hx : 0 ≤ 𝔰.re) :
    Tendsto (fun T : ℝ => ∫ x in (-(99 / 100) : ℝ)..1,
        Gfull N R M0 X ell χ 𝔰 ((x : ℂ) + ((T : ℝ) : ℂ) * Complex.I)) atTop (𝓝 0)
    ∧ Tendsto (fun T : ℝ => ∫ x in (-(99 / 100) : ℝ)..1,
        Gfull N R M0 X ell χ 𝔰 ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)) atTop (𝓝 0) := by
  set KK : ℝ := 201 * GammaStrip.CGamma * Kbig N R M0 X ell 𝔰 with hKK
  have hlim0 : Tendsto (fun T : ℝ => (KK * ((1 + T) ^ 2 * Real.exp (-T)))
      * |(1 : ℝ) - (-(99 / 100))|) atTop (𝓝 0) := by
    have := (tendsto_one_add_sq_mul_exp_neg.const_mul KK).mul_const |(1 : ℝ) - (-(99 / 100))|
    simpa using this
  constructor
  · refine squeeze_zero_norm' ?_ hlim0
    filter_upwards [eventually_ge_atTop (|𝔰.im| + 1)] with T hT
    exact norm_integral_Gfull_horiz_le N R M0 X hM0 hX hell χ hx hT (Or.inl rfl)
  · refine squeeze_zero_norm' ?_ hlim0
    filter_upwards [eventually_ge_atTop (|𝔰.im| + 1)] with T hT
    exact norm_integral_Gfull_horiz_le N R M0 X hM0 hX hell χ hx hT (Or.inr rfl)
lemma dist_pole_line {𝔰 : ℂ} (hx0 : 0 ≤ 𝔰.re) (hx1 : 𝔰.re ≤ 1 / 50) {c : ℝ}
    (hc : c = 1 ∨ c = -(99 / 100)) (u : ℝ) :
    97 / 100 ≤ ‖𝔰 + ((c : ℂ) + (u : ℂ) * Complex.I)‖ := by
  have h := Complex.abs_re_le_norm (𝔰 + ((c : ℂ) + (u : ℂ) * Complex.I))
  have hre : (𝔰 + ((c : ℂ) + (u : ℂ) * Complex.I)).re = 𝔰.re + c := by simp
  rw [hre] at h
  rcases hc with rfl | rfl
  · rw [abs_of_pos (by linarith)] at h; linarith
  · rw [abs_of_neg (by linarith)] at h; linarith
theorem gramInt_line_shift (N : ℕ) [NeZero N] (R M0 X : ℝ) {ell : ℝ} (hM0 : 0 ≤ Real.log M0)
    (hX : 0 ≤ Real.log X) (hell : 0 < ell) {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1)
    {𝔰 : ℂ} (hx0 : 0 ≤ 𝔰.re) (hx1 : 𝔰.re ≤ 1 / 50) :
    ∫ u : ℝ, gramInt N R M0 X ell χ 𝔰 (-(99 / 100)) u
      = ∫ u : ℝ, gramInt N R M0 X ell χ 𝔰 1 u := by
  have hab : (-(99 / 100) : ℝ) ≤ 1 := by norm_num
  obtain ⟨htop, hbot⟩ := tendsto_Gfull_horiz N R M0 X hM0 hX hell χ hx0
  have hia := integrable_gramInt_line N R M0 X hM0 hX hell χ hx0 (c := -(99 / 100)) le_rfl hab
    (by rw [abs_of_neg (by norm_num)]; norm_num) (by rw [abs_of_pos (by norm_num)]; norm_num)
    (dist_pole_line hx0 hx1 (Or.inr rfl))
  have hib := integrable_gramInt_line N R M0 X hM0 hX hell χ hx0 (c := 1) hab le_rfl
    (by rw [abs_of_pos (by norm_num)]; norm_num) (by rw [abs_of_pos (by norm_num)]; norm_num)
    (dist_pole_line hx0 hx1 (Or.inl rfl))
  simp_rw [gramInt_eq_Gfull N R M0 X hell χ 𝔰 (by norm_num : (-(99 / 100) : ℝ) ≠ 0)] at hia ⊢
  simp_rw [gramInt_eq_Gfull N R M0 X hell χ 𝔰 (by norm_num : (1 : ℝ) ≠ 0)] at hib ⊢
  have h := shift_lines (f := Gfull N R M0 X ell χ 𝔰) hab ?_ hia hib htop hbot
  · simpa using h
  · intro w h1 _
    exact differentiableAt_Gfull N R M0 X ell χ 𝔰 (by linarith) (Or.inr hχ)
noncomputable def Hfull (N : ℕ) [NeZero N] (R M0 X ell : ℝ) (𝔰 : ℂ) (w : ℂ) : ℂ :=
  G1 M0 X ell w * Mh N R (1 : DirichletCharacter ℂ N) (1 + 𝔰 + w)
    * DirichletCharacter.LFunctionTrivChar₁ N (1 + 𝔰 + w)
lemma differentiableAt_Hfull (N : ℕ) [NeZero N] (R M0 X ell : ℝ) (𝔰 : ℂ) {w : ℂ}
    (hw : -1 < w.re) : DifferentiableAt ℂ (Hfull N R M0 X ell 𝔰) w := by
  have hlin : DifferentiableAt ℂ (fun w : ℂ => 1 + 𝔰 + w) w := by fun_prop
  have hM : DifferentiableAt ℂ (fun w : ℂ => Mh N R (1 : DirichletCharacter ℂ N) (1 + 𝔰 + w)) w :=
    (differentiable_Mh N R _ (1 + 𝔰 + w)).comp w hlin
  have hL : DifferentiableAt ℂ (fun w : ℂ => DirichletCharacter.LFunctionTrivChar₁ N (1 + 𝔰 + w))
      w :=
    (DirichletCharacter.differentiable_LFunctionTrivChar₁ N (1 + 𝔰 + w)).comp w hlin
  exact ((differentiableAt_G1 M0 X ell hw).mul hM).mul hL
lemma Gfull_eq_Hfull_div (N : ℕ) [NeZero N] (R M0 X ell : ℝ) (𝔰 : ℂ) {w : ℂ} (hw : w ≠ -𝔰) :
    Gfull N R M0 X ell (1 : DirichletCharacter ℂ N) 𝔰 w
      = Hfull N R M0 X ell 𝔰 w / (w - (-𝔰)) := by
  have hne : 1 + 𝔰 + w ≠ 1 := by
    intro h; apply hw; linear_combination h
  rw [Gfull, Hfull, LFunctionTrivChar₁_of_ne N hne, show 1 + 𝔰 + w - 1 = w - (-𝔰) from by ring]
  have : w - (-𝔰) ≠ 0 := sub_ne_zero.mpr hw
  field_simp
lemma Hfull_at_pole (N : ℕ) [NeZero N] (R M0 X ell : ℝ) (𝔰 : ℂ) :
    Hfull N R M0 X ell 𝔰 (-𝔰)
      = G1 M0 X ell (-𝔰) * ((PhiR N R : ℝ) : ℂ) * ((N.totient : ℂ) / N) := by
  rw [Hfull, show 1 + 𝔰 + -𝔰 = 1 from by ring, Mh_one_principal, LFunctionTrivChar₁_one]
theorem rectInt_Gfull_principal (N : ℕ) [NeZero N] (R M0 X ell : ℝ) {𝔰 : ℂ} (hx0 : 0 ≤ 𝔰.re)
    (hx1 : 𝔰.re ≤ 1 / 50) {T : ℝ} (hT : |𝔰.im| + 1 ≤ T) :
    rectInt (Gfull N R M0 X ell (1 : DirichletCharacter ℂ N) 𝔰)
        (((-(99 / 100) : ℝ) : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)
        (((1 : ℝ) : ℂ) + ((T : ℝ) : ℂ) * Complex.I)
      = 2 * π * Complex.I * Hfull N R M0 X ell 𝔰 (-𝔰) := by
  set z : ℂ := ((-(99 / 100) : ℝ) : ℂ) + ((-T : ℝ) : ℂ) * Complex.I with hz
  set w : ℂ := ((1 : ℝ) : ℂ) + ((T : ℝ) : ℂ) * Complex.I with hw
  set p : ℂ := -𝔰 with hp
  have hzre : z.re = -(99 / 100) := by rw [hz]; simp
  have hzim : z.im = -T := by rw [hz]; simp
  have hwre : w.re = 1 := by rw [hw]; simp
  have hwim : w.im = T := by rw [hw]; simp
  have hpre : p.re = -𝔰.re := by rw [hp]; simp
  have hpim : p.im = -𝔰.im := by rw [hp]; simp
  have h1 : z.re < p.re := by rw [hzre, hpre]; linarith
  have h2 : p.re < w.re := by rw [hpre, hwre]; linarith
  have h3 : z.im < p.im := by rw [hzim, hpim]; linarith [le_abs_self 𝔰.im]
  have h4 : p.im < w.im := by rw [hpim, hwim]; linarith [neg_le_abs 𝔰.im]
  have hp0 : p ∉ rectFrame z w := notMem_rectFrame h1 h2 h3 h4
  have key : ∀ s ∈ rectFrame z w, Gfull N R M0 X ell (1 : DirichletCharacter ℂ N) 𝔰 s
      = Hfull N R M0 X ell 𝔰 s / (s - p) := by
    intro s hs
    have hsp : s ≠ p := fun h => hp0 (h ▸ hs)
    exact Gfull_eq_Hfull_div N R M0 X ell 𝔰 hsp
  rw [rectInt_congr key]
  have hdiff : ∀ x ∈ Set.uIcc z.re w.re ×ℂ Set.uIcc z.im w.im,
      DifferentiableAt ℂ (Hfull N R M0 X ell 𝔰) x := by
    intro x hx
    rw [Complex.mem_reProdIm, Set.uIcc_of_le (h1.le.trans h2.le)] at hx
    have hxre : z.re ≤ x.re := hx.1.1
    rw [hzre] at hxre
    exact differentiableAt_Hfull N R M0 X ell 𝔰 (by linarith)
  rw [rectInt_cauchy_on hdiff h1 h2 h3 h4]
open Filter Topology in
theorem gramInt_line_shift_principal (N : ℕ) [NeZero N] (R M0 X : ℝ) {ell : ℝ}
    (hM0 : 0 ≤ Real.log M0) (hX : 0 ≤ Real.log X) (hell : 0 < ell)
    {𝔰 : ℂ} (hx0 : 0 ≤ 𝔰.re) (hx1 : 𝔰.re ≤ 1 / 50) :
    ∫ u : ℝ, gramInt N R M0 X ell (1 : DirichletCharacter ℂ N) 𝔰 1 u
      = (∫ u : ℝ, gramInt N R M0 X ell (1 : DirichletCharacter ℂ N) 𝔰 (-(99 / 100)) u)
        + 2 * (π : ℂ) * Hfull N R M0 X ell 𝔰 (-𝔰) := by
  have hab : (-(99 / 100) : ℝ) ≤ 1 := by norm_num
  obtain ⟨htop, hbot⟩ := tendsto_Gfull_horiz N R M0 X hM0 hX hell (1 : DirichletCharacter ℂ N) hx0
  have hia := integrable_gramInt_line N R M0 X hM0 hX hell (1 : DirichletCharacter ℂ N) hx0
    (c := -(99 / 100)) le_rfl hab
    (by rw [abs_of_neg (by norm_num)]; norm_num) (by rw [abs_of_pos (by norm_num)]; norm_num)
    (dist_pole_line hx0 hx1 (Or.inr rfl))
  have hib := integrable_gramInt_line N R M0 X hM0 hX hell (1 : DirichletCharacter ℂ N) hx0
    (c := 1) hab le_rfl
    (by rw [abs_of_pos (by norm_num)]; norm_num) (by rw [abs_of_pos (by norm_num)]; norm_num)
    (dist_pole_line hx0 hx1 (Or.inl rfl))
  simp_rw [gramInt_eq_Gfull N R M0 X hell (1 : DirichletCharacter ℂ N) 𝔰
    (by norm_num : (-(99 / 100) : ℝ) ≠ 0)] at hia ⊢
  simp_rw [gramInt_eq_Gfull N R M0 X hell (1 : DirichletCharacter ℂ N) 𝔰
    (by norm_num : (1 : ℝ) ≠ 0)] at hib ⊢
  set c₀ : ℂ := Hfull N R M0 X ell 𝔰 (-𝔰) with hc₀
  have hrect : ∀ T : ℝ, |𝔰.im| + 1 ≤ T →
      rectInt (Gfull N R M0 X ell (1 : DirichletCharacter ℂ N) 𝔰)
        (((-(99 / 100) : ℝ) : ℂ) + ((-T : ℝ) : ℂ) * Complex.I)
        (((1 : ℝ) : ℂ) + ((T : ℝ) : ℂ) * Complex.I) = 2 * π * Complex.I * c₀ :=
    fun T hT => rectInt_Gfull_principal N R M0 X ell hx0 hx1 hT
  have h := shift_lines_residue hrect hia hib htop hbot
  have hI : -Complex.I * (2 * π * Complex.I * c₀) = 2 * (π : ℂ) * c₀ := by
    linear_combination (-(2 * (π : ℂ) * c₀)) * Complex.I_mul_I
  rw [hI] at h
  simp only [Complex.ofReal_one] at h ⊢
  linear_combination h
open scoped Classical in
theorem Bgram_eq_main_add_rem (N : ℕ) [NeZero N] (R M0 X : ℝ) {ell : ℝ}
    (hM0 : 0 ≤ Real.log M0) (hX : 0 ≤ Real.log X) (hell : 0 < ell)
    (χ : DirichletCharacter ℂ N) {𝔰 : ℂ} (hx0 : 0 ≤ 𝔰.re) (hx1 : 𝔰.re ≤ 1 / 50) :
    Bgram N R M0 X ell χ 𝔰
      = (if χ = 1 then ((N.totient : ℂ) / N) * ((PhiR N R : ℝ) : ℂ) * G1 M0 X ell (-𝔰) else 0)
        + Brem N R M0 X ell χ 𝔰 := by
  rw [Bgram_eq_integral_anchor N R M0 X hM0 hX hell χ hx0, Brem]
  have hπ : ((1 / (2 * π) : ℝ) : ℂ) * (2 * (π : ℂ)) = 1 := by
    rw [show (2 * (π : ℂ)) = ((2 * π : ℝ) : ℂ) from by push_cast; ring, ← Complex.ofReal_mul]
    have : (1 / (2 * π)) * (2 * π) = (1 : ℝ) := by field_simp
    rw [this, Complex.ofReal_one]
  split_ifs with hχ
  · subst hχ
    rw [gramInt_line_shift_principal N R M0 X hM0 hX hell hx0 hx1, mul_add, Hfull_at_pole]
    linear_combination (G1 M0 X ell (-𝔰) * ((PhiR N R : ℝ) : ℂ) * ((N.totient : ℂ) / N)) * hπ
  · rw [gramInt_line_shift N R M0 X hM0 hX hell hχ hx0 hx1, zero_add]
lemma log_M0par {D : ℝ} (hD : 0 < D) : Real.log (M0par D) = 3 / 5 * Real.log D := by
  rw [M0par, Real.log_rpow hD]
lemma log_Xpar {D : ℝ} (hD : 0 < D) : Real.log (Xpar D) = 6 / 5 * Real.log D := by
  rw [Xpar, Real.log_rpow hD]
lemma log_Rpar {D : ℝ} (hD : 0 < D) : Real.log (Rpar D) = 1 / 100 * Real.log D := by
  rw [Rpar, Real.log_rpow hD]
lemma ellpar_pos {D : ℝ} (hD : 1 < D) : 0 < ellpar D := by
  rw [ellpar]; have := Real.log_pos hD; positivity
theorem G1_bounds_frozen {D : ℝ} (hD : 1 < D) (hL : 1 ≤ Real.log D) {𝔰 : ℂ} (hx0 : 0 ≤ 𝔰.re)
    (hx1 : 𝔰.re ≤ 1 / 50) :
    ‖G1 (M0par D) (Xpar D) (ellpar D) (-𝔰)‖ ≤ C7 * Real.exp (-|𝔰.im| / 2) * Real.log D
    ∧ |𝔰.im| * ‖G1 (M0par D) (Xpar D) (ellpar D) (-𝔰)‖ ≤ C7 * Real.exp (-|𝔰.im| / 2)
    ∧ 𝔰.im ^ 2 * ellpar D * ‖G1 (M0par D) (Xpar D) (ellpar D) (-𝔰)‖
        ≤ 4 * C7 * Real.exp (-|𝔰.im| / 2) := by
  have hD0 : 0 < D := by linarith
  have hM0 : 0 ≤ Real.log (M0par D) := by rw [log_M0par hD0]; linarith
  have hMX : Real.log (M0par D) ≤ Real.log (Xpar D) := by
    rw [log_M0par hD0, log_Xpar hD0]; linarith
  have hsum : Real.log (Xpar D) + Real.log (M0par D) + 2 * ellpar D ≤ 5 / 2 * Real.log D := by
    rw [log_M0par hD0, log_Xpar hD0, ellpar]; linarith
  have h := G1_bounds hM0 hMX (ellpar_pos hD) hL hsum (z := -𝔰)
    (by rw [Complex.neg_re]; linarith) (by rw [Complex.neg_re]; linarith)
  simpa only [Complex.neg_im, abs_neg, neg_sq] using h
lemma norm_LFunction_left_line_le (Ct : ℝ) (hCt1 : 1 ≤ Ct) (hPW : ∀ m : ℕ, m ≠ 0 → (2 : ℝ) ^ m.primeFactors.card ≤ Ct * (m : ℝ) ^ ((1 : ℝ) / 800)) {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    {D : ℝ} (hD1 : 1 < D) (hLD : 2 ≤ Real.log D) {θ : ℝ}
    (hθ : (N : ℝ) * (|θ| + 2) ≤ 2 * D) {s : ℂ} (hs1 : 1 / 100 ≤ s.re) (hs2 : s.re ≤ 3 / 100)
    {u : ℝ} (hsim : s.im = θ + u) :
    ‖χ.LFunction s‖ ≤ 1200000 * Ct * D ^ (397 / 800 : ℝ) * Real.log D * (1 + |u|) ^ 2 := by
  have hD0 : (0 : ℝ) < D := by linarith
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hu0 : (0 : ℝ) ≤ |u| := abs_nonneg u
  have hu1 : (1 : ℝ) ≤ 1 + |u| := by linarith
  have hθ0 : (0 : ℝ) ≤ |θ| := abs_nonneg θ
  have hs1' : s ≠ 1 := by
    intro h; rw [h] at hs2; norm_num at hs2
  have hconv := norm_LFunction_le_convexity_all χ (Or.inr hs1') (by linarith) (by linarith)
  refine hconv.trans ?_
  have habs : |s.im| ≤ |θ| + |u| := by rw [hsim]; exact abs_add_le _ _
  have hpole : 1 / ‖s - 1‖ ≤ 2 := by
    have h1 : (97 / 100 : ℝ) ≤ ‖s - 1‖ := by
      have := Complex.abs_re_le_norm (s - 1)
      rw [Complex.sub_re, Complex.one_re, abs_of_neg (by linarith)] at this
      linarith
    rw [div_le_iff₀ (by linarith)]
    linarith
  have hbase : (N : ℝ) * (|s.im| + 2) ≤ 2 * D * (1 + |u|) := by
    calc (N : ℝ) * (|s.im| + 2) ≤ (N : ℝ) * ((|θ| + 2) * (1 + |u|)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by linarith)
          nlinarith
      _ = ((N : ℝ) * (|θ| + 2)) * (1 + |u|) := by ring
      _ ≤ 2 * D * (1 + |u|) := by nlinarith
  have hbase0 : (0 : ℝ) ≤ (N : ℝ) * (|s.im| + 2) := by positivity
  have hbase1 : (1 : ℝ) ≤ (N : ℝ) * (|s.im| + 2) := by nlinarith [abs_nonneg s.im]
  have hmax : max ((1 - s.re) / 2) 0 ≤ 99 / 200 := max_le (by linarith) (by norm_num)
  have hpow : ((N : ℝ) * (|s.im| + 2)) ^ (max ((1 - s.re) / 2) 0)
      ≤ 2 * D ^ (99 / 200 : ℝ) * (1 + |u|) := by
    calc ((N : ℝ) * (|s.im| + 2)) ^ (max ((1 - s.re) / 2) 0)
        ≤ ((N : ℝ) * (|s.im| + 2)) ^ (99 / 200 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hbase1 hmax
      _ ≤ (2 * D * (1 + |u|)) ^ (99 / 200 : ℝ) := Real.rpow_le_rpow hbase0 hbase (by norm_num)
      _ = (2 : ℝ) ^ (99 / 200 : ℝ) * D ^ (99 / 200 : ℝ) * (1 + |u|) ^ (99 / 200 : ℝ) := by
          rw [Real.mul_rpow (by positivity) (by linarith), Real.mul_rpow (by norm_num) hD0.le]
      _ ≤ 2 * D ^ (99 / 200 : ℝ) * (1 + |u|) := by
          have h2 : (2 : ℝ) ^ (99 / 200 : ℝ) ≤ 2 := by
            calc (2 : ℝ) ^ (99 / 200 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
              _ = 2 := Real.rpow_one 2
          have h3 : (1 + |u|) ^ (99 / 200 : ℝ) ≤ 1 + |u| := by
            calc (1 + |u|) ^ (99 / 200 : ℝ) ≤ (1 + |u|) ^ (1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le hu1 (by norm_num)
              _ = 1 + |u| := Real.rpow_one _
          have hDn : (0 : ℝ) ≤ D ^ (99 / 200 : ℝ) := Real.rpow_nonneg hD0.le _
          exact mul_le_mul (mul_le_mul h2 le_rfl hDn (by norm_num)) h3 (by positivity)
            (by positivity)
  have hND : (N : ℝ) ≤ D := by nlinarith
  have hlogbase : (N : ℝ) * (|s.im| + 3) ≤ 3 * D * (1 + |u|) := by
    have h1 : (N : ℝ) * (|s.im| + 3) = (N : ℝ) * (|s.im| + 2) + (N : ℝ) := by ring
    have h2 : (N : ℝ) ≤ D * (1 + |u|) := by nlinarith
    rw [h1]; linarith
  have hlog : Real.log ((N : ℝ) * (|s.im| + 3)) ≤ 2 * Real.log D * (1 + |u|) := by
    have hpos : (0 : ℝ) < (N : ℝ) * (|s.im| + 3) := by positivity
    have h1 : Real.log ((N : ℝ) * (|s.im| + 3)) ≤ Real.log (3 * D * (1 + |u|)) :=
      Real.log_le_log hpos hlogbase
    have h2 : Real.log (3 * D * (1 + |u|))
        = Real.log 3 + Real.log D + Real.log (1 + |u|) := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity)]
    have h3 : Real.log 3 ≤ 2 := by
      have := Real.log_le_sub_one_of_pos (x := (3 : ℝ)) (by norm_num); linarith
    have h4 : Real.log (1 + |u|) ≤ |u| := by
      have := Real.log_le_sub_one_of_pos (x := 1 + |u|) (by linarith); linarith
    nlinarith
  have hL0 : (0 : ℝ) ≤ Real.log ((N : ℝ) * (|s.im| + 3)) := Real.log_nonneg (by nlinarith)
  have hDn : (0 : ℝ) ≤ D ^ (99 / 200 : ℝ) := Real.rpow_nonneg hD0.le _
  have hD1' : (1 : ℝ) ≤ D ^ (99 / 200 : ℝ) := by
    calc (1 : ℝ) = D ^ (0 : ℝ) := (Real.rpow_zero D).symm
      _ ≤ D ^ (99 / 200 : ℝ) := Real.rpow_le_rpow_of_exponent_le hD1.le (by norm_num)
  have hsq1 : (1 : ℝ) ≤ (1 + |u|) ^ 2 := one_le_pow₀ hu1
  have hmain : ((N : ℝ) * (|s.im| + 2)) ^ (max ((1 - s.re) / 2) 0)
      * Real.log ((N : ℝ) * (|s.im| + 3))
      ≤ 4 * D ^ (99 / 200 : ℝ) * Real.log D * (1 + |u|) ^ 2 := by
    calc ((N : ℝ) * (|s.im| + 2)) ^ (max ((1 - s.re) / 2) 0)
          * Real.log ((N : ℝ) * (|s.im| + 3))
        ≤ (2 * D ^ (99 / 200 : ℝ) * (1 + |u|)) * (2 * Real.log D * (1 + |u|)) :=
          mul_le_mul hpow hlog hL0 (by positivity)
      _ = 4 * D ^ (99 / 200 : ℝ) * Real.log D * (1 + |u|) ^ 2 := by ring
  have hinner : ((N : ℝ) * (|s.im| + 2)) ^ (max ((1 - s.re) / 2) 0)
      * Real.log ((N : ℝ) * (|s.im| + 3)) + 1 / ‖s - 1‖
      ≤ 6 * D ^ (99 / 200 : ℝ) * Real.log D * (1 + |u|) ^ 2 := by
    have h2 : (2 : ℝ) ≤ 2 * (D ^ (99 / 200 : ℝ) * Real.log D * (1 + |u|) ^ 2) := by
      have : (1 : ℝ) ≤ D ^ (99 / 200 : ℝ) * Real.log D * (1 + |u|) ^ 2 := by
        calc (1 : ℝ) = 1 * 1 * 1 := by norm_num
          _ ≤ D ^ (99 / 200 : ℝ) * Real.log D * (1 + |u|) ^ 2 := by gcongr; linarith
      linarith
    linarith
  have hω : (2 : ℝ) ^ N.primeFactors.card ≤ Ct * D ^ (1 / 800 : ℝ) :=
    two_pow_card_primeFactors_le_Ctau_mul (Ct := Ct) (hCt1 := hCt1) (hPW := hPW) hND
  have hin0 : (0 : ℝ) ≤ ((N : ℝ) * (|s.im| + 2)) ^ (max ((1 - s.re) / 2) 0)
      * Real.log ((N : ℝ) * (|s.im| + 3)) + 1 / ‖s - 1‖ := by positivity
  have hexp : D ^ (1 / 800 : ℝ) * D ^ (99 / 200 : ℝ) = D ^ (397 / 800 : ℝ) := by
    rw [← Real.rpow_add hD0]; norm_num
  calc 200000 * (2 : ℝ) ^ N.primeFactors.card
        * (((N : ℝ) * (|s.im| + 2)) ^ (max ((1 - s.re) / 2) 0)
            * Real.log ((N : ℝ) * (|s.im| + 3)) + 1 / ‖s - 1‖)
      ≤ 200000 * (Ct * D ^ (1 / 800 : ℝ))
        * (6 * D ^ (99 / 200 : ℝ) * Real.log D * (1 + |u|) ^ 2) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left hω (by norm_num)) hinner hin0 ?_
        have := (lt_of_lt_of_le one_pos hCt1)
        positivity
    _ = 1200000 * Ct * (D ^ (1 / 800 : ℝ) * D ^ (99 / 200 : ℝ)) * Real.log D
          * (1 + |u|) ^ 2 := by ring
    _ = 1200000 * Ct * D ^ (397 / 800 : ℝ) * Real.log D * (1 + |u|) ^ 2 := by rw [hexp]
lemma norm_gramInt_left_le (Ct : ℝ) (hCt1 : 1 ≤ Ct) (hPW : ∀ m : ℕ, m ≠ 0 → (2 : ℝ) ^ m.primeFactors.card ≤ Ct * (m : ℝ) ^ ((1 : ℝ) / 800)) (N : ℕ) [NeZero N] {D : ℝ} (hD1 : 1 < D) (hLD : 2 ≤ Real.log D)
    (χ : DirichletCharacter ℂ N) {𝔰 : ℂ} (hx0 : 0 ≤ 𝔰.re) (hx1 : 𝔰.re ≤ 1 / 50)
    (hθ : (N : ℝ) * (|𝔰.im| + 2) ≤ 2 * D) (u : ℝ) :
    ‖gramInt N (Rpar D) (M0par D) (Xpar D) (ellpar D) χ 𝔰 (-(99 / 100)) u‖
      ≤ (2 * (M0par D) ^ (-(99 / 100) : ℝ) * (Ct ^ 2 * (Rpar D) ^ (801 / 400 : ℝ))
          * (1200000 * Ct * D ^ (397 / 800 : ℝ) * Real.log D))
        * (‖Complex.Gamma (((-(99 / 100) : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖ * (1 + |u|) ^ 2) := by
  have hD0 : (0 : ℝ) < D := by linarith
  have hM0pos : 0 < M0par D := Real.rpow_pos_of_pos hD0 _
  have hM0 : 0 ≤ Real.log (M0par D) := by rw [log_M0par hD0]; linarith
  have hX : 0 ≤ Real.log (Xpar D) := by rw [log_Xpar hD0]; linarith
  have hMX : Real.log (M0par D) ≤ Real.log (Xpar D) := by
    rw [log_M0par hD0, log_Xpar hD0]; linarith
  have hell := ellpar_pos hD1
  have hR1 : 1 ≤ Rpar D := Real.one_le_rpow hD1.le (by norm_num)
  set w : ℂ := ((-(99 / 100) : ℝ) : ℂ) + (u : ℂ) * Complex.I with hw
  have hwre : w.re = -(99 / 100) := by rw [hw]; simp
  have hwim : w.im = u := by rw [hw]; simp
  have hsre : (1 + 𝔰 + w).re = 𝔰.re + 1 / 100 := by simp [hw]; ring
  have hsim : (1 + 𝔰 + w).im = 𝔰.im + u := by simp [hw]
  rw [gramInt, norm_mul, norm_mul, norm_mul]
  have hK : ‖Kker (M0par D) (Xpar D) (ellpar D) w‖ ≤ 2 * (M0par D) ^ (-(99 / 100) : ℝ) := by
    have h := norm_Kker_le_of_re_nonpos hM0 hX hell (w := w) (by rw [hwre]; norm_num)
    rw [hwre] at h
    have h1 : Real.exp (Real.log (Xpar D) * -(99 / 100))
        ≤ Real.exp (Real.log (M0par D) * -(99 / 100)) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have h2 : Real.exp (Real.log (M0par D) * -(99 / 100)) = (M0par D) ^ (-(99 / 100) : ℝ) := by
      rw [Real.rpow_def_of_pos hM0pos]
    linarith
  have hM : ‖Mh N (Rpar D) χ (1 + 𝔰 + w)‖ ≤ Ct ^ 2 * (Rpar D) ^ (801 / 400 : ℝ) :=
    (norm_Mh_le N (Rpar D) χ (by rw [hsre]; linarith)).trans (Hmass_le (Ct := Ct) (hCt1 := hCt1) (hPW := hPW) N hR1)
  have hL : ‖χ.LFunction (1 + 𝔰 + w)‖
      ≤ 1200000 * Ct * D ^ (397 / 800 : ℝ) * Real.log D * (1 + |u|) ^ 2 :=
    norm_LFunction_left_line_le (Ct := Ct) (hCt1 := hCt1) (hPW := hPW) χ hD1 hLD hθ (by rw [hsre]; linarith) (by rw [hsre]; linarith) hsim
  have hΓ0 : 0 ≤ ‖Complex.Gamma w‖ := norm_nonneg _
  have hC : 0 < Ct := (lt_of_lt_of_le one_pos hCt1)
  calc ‖Complex.Gamma w‖ * ‖Kker (M0par D) (Xpar D) (ellpar D) w‖ * ‖Mh N (Rpar D) χ (1 + 𝔰 + w)‖
        * ‖χ.LFunction (1 + 𝔰 + w)‖
      ≤ ‖Complex.Gamma w‖ * (2 * (M0par D) ^ (-(99 / 100) : ℝ))
        * (Ct ^ 2 * (Rpar D) ^ (801 / 400 : ℝ))
        * (1200000 * Ct * D ^ (397 / 800 : ℝ) * Real.log D * (1 + |u|) ^ 2) := by gcongr
    _ = _ := by ring
theorem norm_Brem_le (Ct : ℝ) (hCt1 : 1 ≤ Ct) (hPW : ∀ m : ℕ, m ≠ 0 → (2 : ℝ) ^ m.primeFactors.card ≤ Ct * (m : ℝ) ^ ((1 : ℝ) / 800)) (N : ℕ) [NeZero N] {D : ℝ} (hD1 : 1 < D) (hLD : 2 ≤ Real.log D)
    (χ : DirichletCharacter ℂ N) {𝔰 : ℂ} (hx0 : 0 ≤ 𝔰.re) (hx1 : 𝔰.re ≤ 1 / 50)
    (hθ : (N : ℝ) * (|𝔰.im| + 2) ≤ 2 * D) :
    ‖Brem N (Rpar D) (M0par D) (Xpar D) (ellpar D) χ 𝔰‖
      ≤ (6432 * 2 * 1200000 * GammaStrip.CGamma * Ct ^ 3) * D ^ (20651 / 40000 : ℝ) * Real.log D * (M0par D) ^ (-(99 / 100) : ℝ) := by
  have hD0 : (0 : ℝ) < D := by linarith
  have hM0pos : 0 < M0par D := Real.rpow_pos_of_pos hD0 _
  have hC : 0 < Ct := (lt_of_lt_of_le one_pos hCt1)
  have hCΓ : 0 < GammaStrip.CGamma := GammaStrip.CGamma_pos
  set KL : ℝ := 2 * (M0par D) ^ (-(99 / 100) : ℝ) * (Ct ^ 2 * (Rpar D) ^ (801 / 400 : ℝ))
    * (1200000 * Ct * D ^ (397 / 800 : ℝ) * Real.log D) with hKL
  have hKL0 : 0 ≤ KL := by
    rw [hKL]
    have h1 : 0 ≤ Real.log D := by linarith
    have h2 : 0 ≤ (M0par D) ^ (-(99 / 100) : ℝ) := Real.rpow_nonneg hM0pos.le _
    have h3 : 0 ≤ (Rpar D) ^ (801 / 400 : ℝ) := Real.rpow_nonneg (Real.rpow_pos_of_pos hD0 _).le _
    have h4 : 0 ≤ D ^ (397 / 800 : ℝ) := Real.rpow_nonneg hD0.le _
    positivity
  have hΓint := GammaStrip.integrable_norm_Gamma_line (x₀ := -(99 / 100)) (by norm_num)
    (by norm_num) (by rw [abs_of_neg (by norm_num)]; norm_num)
    (by rw [abs_of_pos (by norm_num)]; norm_num)
  have hint : ‖∫ u : ℝ, gramInt N (Rpar D) (M0par D) (Xpar D) (ellpar D) χ 𝔰 (-(99 / 100)) u‖
      ≤ ∫ u : ℝ, KL * (‖Complex.Gamma (((-(99 / 100) : ℝ) : ℂ) + (u : ℂ) * Complex.I)‖
          * (1 + |u|) ^ 2) := by
    refine norm_integral_le_of_norm_le (hΓint.const_mul KL)
      (Filter.Eventually.of_forall fun u => ?_)
    exact norm_gramInt_left_le (Ct := Ct) (hCt1 := hCt1) (hPW := hPW) N hD1 hLD χ hx0 hx1 hθ u
  have hΓmom := GammaStrip.integral_norm_Gamma_line_le (x₀ := -(99 / 100)) (by norm_num)
    (by norm_num) (by rw [abs_of_neg (by norm_num)]; norm_num)
    (by rw [abs_of_pos (by norm_num)]; norm_num)
  rw [integral_const_mul] at hint
  have hπ : (1 / (2 * π)) ≤ (1 : ℝ) := by
    rw [div_le_one (by positivity)]; linarith [Real.pi_gt_three]
  have hπ0 : (0 : ℝ) < 1 / (2 * π) := by positivity
  rw [Brem, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hπ0]
  have hRD : (Rpar D) ^ (801 / 400 : ℝ) = D ^ (801 / 40000 : ℝ) := by
    rw [Rpar, ← Real.rpow_mul hD0.le]; norm_num
  have hexp : D ^ (801 / 40000 : ℝ) * D ^ (397 / 800 : ℝ) = D ^ (20651 / 40000 : ℝ) := by
    rw [← Real.rpow_add hD0]; norm_num
  have hlog0 : 0 ≤ Real.log D := by linarith
  have hM0n : 0 ≤ (M0par D) ^ (-(99 / 100) : ℝ) := Real.rpow_nonneg hM0pos.le _
  calc 1 / (2 * π) * ‖∫ u : ℝ, gramInt N (Rpar D) (M0par D) (Xpar D) (ellpar D) χ 𝔰 (-(99 / 100)) u‖
      ≤ 1 * (KL * (6432 * GammaStrip.CGamma)) := by
        refine mul_le_mul hπ (hint.trans (mul_le_mul_of_nonneg_left hΓmom hKL0)) (norm_nonneg _)
          zero_le_one
    _ = (6432 * 2 * 1200000 * GammaStrip.CGamma * Ct ^ 3) * (D ^ (801 / 40000 : ℝ) * D ^ (397 / 800 : ℝ)) * Real.log D
          * (M0par D) ^ (-(99 / 100) : ℝ) := by
        rw [hKL, hRD]; ring
    _ = _ := by rw [hexp]
theorem norm_Brem_le' (Ct : ℝ) (hCt1 : 1 ≤ Ct) (hPW : ∀ m : ℕ, m ≠ 0 → (2 : ℝ) ^ m.primeFactors.card ≤ Ct * (m : ℝ) ^ ((1 : ℝ) / 800)) (N : ℕ) [NeZero N] {D : ℝ} (hD1 : 1 < D) (hLD : 2 ≤ Real.log D)
    (χ : DirichletCharacter ℂ N) {𝔰 : ℂ} (hx0 : 0 ≤ 𝔰.re) (hx1 : 𝔰.re ≤ 1 / 50)
    (hθ : (N : ℝ) * (|𝔰.im| + 2) ≤ 2 * D) :
    ‖Brem N (Rpar D) (M0par D) (Xpar D) (ellpar D) χ 𝔰‖
      ≤ (6432 * 2 * 1200000 * GammaStrip.CGamma * Ct ^ 3) * (Real.log D) ^ 3 * D ^ (-(7 / 100) : ℝ) := by
  have hD0 : (0 : ℝ) < D := by linarith
  refine (norm_Brem_le (Ct := Ct) (hCt1 := hCt1) (hPW := hPW) N hD1 hLD χ hx0 hx1 hθ).trans ?_
  have hM0 : (M0par D) ^ (-(99 / 100) : ℝ) = D ^ (-(594 / 1000) : ℝ) := by
    rw [M0par, ← Real.rpow_mul hD0.le]; norm_num
  have hexp : D ^ (20651 / 40000 : ℝ) * D ^ (-(594 / 1000) : ℝ) = D ^ (-(3109 / 40000) : ℝ) := by
    rw [← Real.rpow_add hD0]; norm_num
  have hle : D ^ (-(3109 / 40000) : ℝ) ≤ D ^ (-(7 / 100) : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hD1.le (by norm_num)
  have hlog1 : 1 ≤ Real.log D := by linarith
  have hlog3 : Real.log D ≤ (Real.log D) ^ 3 := by
    calc Real.log D = Real.log D * 1 * 1 := by ring
      _ ≤ Real.log D * Real.log D * Real.log D := by gcongr
      _ = (Real.log D) ^ 3 := by ring
  have hC := (mul_pos (by norm_num [GammaStrip.CGamma]) (pow_pos (lt_of_lt_of_le one_pos hCt1) 3) : (0 : ℝ) < 6432 * 2 * 1200000 * GammaStrip.CGamma * Ct ^ 3)
  calc (6432 * 2 * 1200000 * GammaStrip.CGamma * Ct ^ 3) * D ^ (20651 / 40000 : ℝ) * Real.log D * (M0par D) ^ (-(99 / 100) : ℝ)
      = (6432 * 2 * 1200000 * GammaStrip.CGamma * Ct ^ 3) * Real.log D * (D ^ (20651 / 40000 : ℝ) * D ^ (-(594 / 1000) : ℝ)) := by
        rw [hM0]; ring
    _ = (6432 * 2 * 1200000 * GammaStrip.CGamma * Ct ^ 3) * Real.log D * D ^ (-(3109 / 40000) : ℝ) := by rw [hexp]
    _ ≤ (6432 * 2 * 1200000 * GammaStrip.CGamma * Ct ^ 3) * (Real.log D) ^ 3 * D ^ (-(7 / 100) : ℝ) := by gcongr
lemma sum_Ioc_inv_sq_le {K : ℕ} (hK : 1 ≤ K) : ∀ M : ℕ, K ≤ M →
    ∑ m ∈ Finset.Ioc K M, ((m : ℝ) ^ 2)⁻¹ ≤ (K : ℝ)⁻¹ - (M : ℝ)⁻¹ := by
  intro M hM
  induction M, hM using Nat.le_induction with
  | base => simp
  | succ M hKM ih =>
    rw [Finset.sum_Ioc_succ_top hKM]
    have hM0 : (0 : ℝ) < M := by exact_mod_cast (lt_of_lt_of_le (by omega) hKM)
    have hM1 : (0 : ℝ) < (M : ℝ) + 1 := by linarith
    have h : (((M + 1 : ℕ) : ℝ) ^ 2)⁻¹ ≤ (M : ℝ)⁻¹ - ((M + 1 : ℕ) : ℝ)⁻¹ := by
      push_cast
      have e : (M : ℝ)⁻¹ - ((M : ℝ) + 1)⁻¹ = ((M : ℝ) * ((M : ℝ) + 1))⁻¹ := by
        field_simp
        ring
      rw [e]
      exact inv_anti₀ (by positivity) (by nlinarith)
    linarith
noncomputable def binWeight (m : ℕ) : ℝ :=
  if m = 0 then 1 else if m ≤ 400 then (m : ℝ)⁻¹ else 400 * ((m : ℝ) ^ 2)⁻¹
lemma binWeight_nonneg (m : ℕ) : 0 ≤ binWeight m := by
  unfold binWeight; split_ifs <;> positivity
lemma sum_binWeight_le (M : ℕ) : ∑ m ∈ Finset.Icc 1 M, binWeight m ≤ 2 + Real.log 400 := by
  have hsplit : ∀ M' : ℕ, 400 ≤ M' → ∑ m ∈ Finset.Icc 1 M', binWeight m
      = ∑ m ∈ Finset.Icc (1 : ℕ) 400, binWeight m + ∑ m ∈ Finset.Ioc (400 : ℕ) M', binWeight m := by
    intro M' hM'
    have h1 : ∀ K : ℕ, Finset.Icc (1 : ℕ) K = Finset.Ioc 0 K := by
      intro K; ext m; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
    rw [h1, h1, Finset.sum_Ioc_consecutive _ (by omega) hM']
  have hhead : ∑ m ∈ Finset.Icc (1 : ℕ) 400, binWeight m ≤ 1 + Real.log 400 := by
    calc ∑ m ∈ Finset.Icc (1 : ℕ) 400, binWeight m
        = ∑ m ∈ Finset.Icc (1 : ℕ) 400, ((m : ℝ))⁻¹ := by
          refine Finset.sum_congr rfl fun m hm => ?_
          rw [Finset.mem_Icc] at hm
          unfold binWeight
          rw [if_neg (by omega), if_pos hm.2]
      _ ≤ 1 + Real.log ((400 : ℕ) : ℝ) := Detector.sum_Icc_inv_le 400
      _ = 1 + Real.log 400 := by norm_num
  have htail : ∀ M' : ℕ, 400 ≤ M' → ∑ m ∈ Finset.Ioc (400 : ℕ) M', binWeight m ≤ 1 := by
    intro M' hM'
    calc ∑ m ∈ Finset.Ioc (400 : ℕ) M', binWeight m
        = ∑ m ∈ Finset.Ioc (400 : ℕ) M', 400 * ((m : ℝ) ^ 2)⁻¹ := by
          refine Finset.sum_congr rfl fun m hm => ?_
          rw [Finset.mem_Ioc] at hm
          unfold binWeight
          rw [if_neg (by omega), if_neg (by omega)]
      _ = 400 * ∑ m ∈ Finset.Ioc (400 : ℕ) M', ((m : ℝ) ^ 2)⁻¹ := by rw [Finset.mul_sum]
      _ ≤ 400 * (((400 : ℕ) : ℝ)⁻¹ - (M' : ℝ)⁻¹) := by
          gcongr
          exact sum_Ioc_inv_sq_le (by norm_num) M' hM'
      _ ≤ 1 := by
          have : (0 : ℝ) ≤ (M' : ℝ)⁻¹ := by positivity
          push_cast
          linarith
  rcases le_or_gt 400 M with hM | hM
  · rw [hsplit M hM]
    linarith [htail M hM]
  · calc ∑ m ∈ Finset.Icc 1 M, binWeight m ≤ ∑ m ∈ Finset.Icc (1 : ℕ) 400, binWeight m := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun m _ _ => binWeight_nonneg m
          intro m hm
          simp only [Finset.mem_Icc] at hm ⊢
          omega
      _ ≤ 1 + Real.log 400 := hhead
      _ ≤ 2 + Real.log 400 := by linarith
noncomputable def C9 (CM : ℝ) : ℝ := CM * C7 * (5 + 2 * Real.log 400)
lemma norm_G1_le_binWeight {D : ℝ} (hD : 1 < D) (hL : 1 ≤ Real.log D) {𝔰 : ℂ}
    (hx0 : 0 ≤ 𝔰.re) (hx1 : 𝔰.re ≤ 1 / 50) :
    ‖G1 (M0par D) (Xpar D) (ellpar D) (-𝔰)‖
      ≤ C7 * Real.log D * binWeight ⌊|𝔰.im| * Real.log D⌋₊ := by
  obtain ⟨h1, h2, h3⟩ := G1_bounds_frozen hD hL hx0 hx1
  have hexp : Real.exp (-|𝔰.im| / 2) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by have := abs_nonneg 𝔰.im; linarith)
  have hC7 := C7_pos
  have hG0 : 0 ≤ ‖G1 (M0par D) (Xpar D) (ellpar D) (-𝔰)‖ := norm_nonneg _
  have hL0 : 0 < Real.log D := by linarith
  set m := ⌊|𝔰.im| * Real.log D⌋₊ with hm
  unfold binWeight
  split_ifs with hm0 hm400
  ·
    calc ‖G1 (M0par D) (Xpar D) (ellpar D) (-𝔰)‖ ≤ C7 * Real.exp (-|𝔰.im| / 2) * Real.log D := h1
      _ ≤ C7 * 1 * Real.log D := by gcongr
      _ = C7 * Real.log D * 1 := by ring
  ·
    have hmθ : (m : ℝ) ≤ |𝔰.im| * Real.log D := Nat.floor_le (by positivity)
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hm0
    have hθpos : 0 < |𝔰.im| := by
      rcases (abs_nonneg 𝔰.im).lt_or_eq with h | h
      · exact h
      · rw [← h, zero_mul] at hmθ; linarith
    have hbd : |𝔰.im| * ‖G1 (M0par D) (Xpar D) (ellpar D) (-𝔰)‖ ≤ C7 := by
      calc |𝔰.im| * ‖G1 (M0par D) (Xpar D) (ellpar D) (-𝔰)‖ ≤ C7 * Real.exp (-|𝔰.im| / 2) := h2
        _ ≤ C7 * 1 := by gcongr
        _ = C7 := by ring
    rw [← le_div_iff₀' hθpos] at hbd
    refine hbd.trans ?_
    rw [div_le_iff₀ hθpos]
    have hq : 1 ≤ |𝔰.im| * Real.log D / (m : ℝ) := by
      rw [le_div_iff₀ (by positivity)]; linarith
    calc C7 = C7 * 1 := by ring
      _ ≤ C7 * (|𝔰.im| * Real.log D / (m : ℝ)) := by gcongr
      _ = C7 * Real.log D * (m : ℝ)⁻¹ * |𝔰.im| := by field_simp
  ·
    have hmθ : (m : ℝ) ≤ |𝔰.im| * Real.log D := Nat.floor_le (by positivity)
    have hm1 : (400 : ℝ) < m := by exact_mod_cast (not_le.mp hm400)
    have hθpos : 0 < |𝔰.im| := by
      rcases (abs_nonneg 𝔰.im).lt_or_eq with h | h
      · exact h
      · rw [← h, zero_mul] at hmθ; linarith
    have hθ2 : 0 < 𝔰.im ^ 2 := by rw [← sq_abs]; positivity
    have hbd : 𝔰.im ^ 2 * ellpar D * ‖G1 (M0par D) (Xpar D) (ellpar D) (-𝔰)‖ ≤ 4 * C7 := by
      calc 𝔰.im ^ 2 * ellpar D * ‖G1 (M0par D) (Xpar D) (ellpar D) (-𝔰)‖
          ≤ 4 * C7 * Real.exp (-|𝔰.im| / 2) := h3
        _ ≤ 4 * C7 * 1 := by gcongr
        _ = 4 * C7 := by ring
    have hm2 : (m : ℝ) ^ 2 ≤ 𝔰.im ^ 2 * (Real.log D) ^ 2 := by
      rw [← sq_abs 𝔰.im, ← mul_pow]
      exact pow_le_pow_left₀ (by positivity) hmθ 2
    have hm0' : (0 : ℝ) < (m : ℝ) ^ 2 := by positivity
    have key : ‖G1 (M0par D) (Xpar D) (ellpar D) (-𝔰)‖ * (𝔰.im ^ 2 * Real.log D)
        ≤ 400 * C7 := by
      have e : 𝔰.im ^ 2 * ellpar D * ‖G1 (M0par D) (Xpar D) (ellpar D) (-𝔰)‖
          = (‖G1 (M0par D) (Xpar D) (ellpar D) (-𝔰)‖ * (𝔰.im ^ 2 * Real.log D)) / 100 := by
        rw [ellpar]; ring
      rw [e] at hbd
      linarith
    rw [← le_div_iff₀ (by positivity)] at key
    refine key.trans ?_
    rw [div_le_iff₀ (by positivity)]
    have hq : 1 ≤ 𝔰.im ^ 2 * (Real.log D) ^ 2 / (m : ℝ) ^ 2 := by
      rw [le_div_iff₀ hm0']; linarith
    calc 400 * C7 = 400 * C7 * 1 := by ring
      _ ≤ 400 * C7 * (𝔰.im ^ 2 * (Real.log D) ^ 2 / (m : ℝ) ^ 2) := by gcongr
      _ = C7 * Real.log D * (400 * ((m : ℝ) ^ 2)⁻¹) * (𝔰.im ^ 2 * Real.log D) := by
          field_simp
open scoped Classical in
theorem row_sum_le (N : ℕ) [NeZero N] {D : ℝ} (hD : 1 < D) (hL : 1 ≤ Real.log D)
    {ι : Type*} (S : Finset ι) (j : ι) (𝔰 : ι → ℂ)
    (hre : ∀ k ∈ S, 0 ≤ (𝔰 k).re ∧ (𝔰 k).re ≤ 1 / 50)
    (hdiag : ∀ k ∈ S, k ≠ j → 1 / Real.log D ≤ |(𝔰 k).im|)
    (hbin : ∀ m : ℕ, 1 ≤ m →
      (S.filter fun k => (m : ℝ) / Real.log D ≤ |(𝔰 k).im|
        ∧ |(𝔰 k).im| < ((m : ℝ) + 1) / Real.log D).card ≤ 2)
    {CM : ℝ} (hMertens : MertensProd (Rpar D) ≤ CM * Real.log (Rpar D)) :
    ∑ k ∈ S, ‖((N.totient : ℂ) / N) * ((PhiR N (Rpar D) : ℝ) : ℂ)
        * G1 (M0par D) (Xpar D) (ellpar D) (-(𝔰 k))‖
      ≤ C9 CM * (QR N (Rpar D)) ^ 2 * (1 / 100) * (Real.log D) ^ 2 := by
  have hD0 : (0 : ℝ) < D := by linarith
  have hL0 : 0 < Real.log D := by linarith
  have hC7 := C7_pos
  set g : ι → ℕ := fun k => ⌊|(𝔰 k).im| * Real.log D⌋₊ with hg
  have hterm : ∀ k ∈ S, ‖G1 (M0par D) (Xpar D) (ellpar D) (-(𝔰 k))‖
      ≤ C7 * Real.log D * binWeight (g k) := fun k hk =>
    norm_G1_le_binWeight hD hL (hre k hk).1 (hre k hk).2
  have hfib : ∀ m : ℕ, (S.filter fun k => g k = m).card ≤ (if m = 0 then 1 else 2) := by
    intro m
    split_ifs with hm0
    · subst hm0
      rw [Finset.card_le_one]
      intro a ha b hb
      simp only [Finset.mem_filter] at ha hb
      have hlt : ∀ k ∈ S, g k = 0 → k = j := by
        intro k hk hk0
        by_contra hkj
        have h1 := hdiag k hk hkj
        have h2 : |(𝔰 k).im| * Real.log D < 1 := by
          have := (Nat.floor_eq_zero.mp hk0)
          exact_mod_cast this
        rw [div_le_iff₀ hL0] at h1
        linarith
      rw [hlt a ha.1 ha.2, hlt b hb.1 hb.2]
    · refine le_trans (le_of_eq ?_) (hbin m (Nat.one_le_iff_ne_zero.mpr hm0))
      congr 1
      ext k
      simp only [Finset.mem_filter, hg]
      constructor
      · rintro ⟨hk, hfl⟩
        rw [Nat.floor_eq_iff (by positivity)] at hfl
        refine ⟨hk, ?_, ?_⟩
        · rw [div_le_iff₀ hL0]; exact hfl.1
        · rw [lt_div_iff₀ hL0]; exact hfl.2
      · rintro ⟨hk, h1, h2⟩
        refine ⟨hk, ?_⟩
        rw [Nat.floor_eq_iff (by positivity)]
        rw [div_le_iff₀ hL0] at h1
        rw [lt_div_iff₀ hL0] at h2
        exact ⟨h1, h2⟩
  have hrow : ∑ k ∈ S, binWeight (g k) ≤ 5 + 2 * Real.log 400 := by
    set t := S.image g with ht
    have hmaps : ∀ k ∈ S, g k ∈ t := fun k hk => Finset.mem_image_of_mem g hk
    rw [← Finset.sum_fiberwise_of_maps_to hmaps (fun k => binWeight (g k))]
    have hin : ∀ m ∈ t, ∑ k ∈ S.filter (fun k => g k = m), binWeight (g k)
        = (S.filter fun k => g k = m).card * binWeight m := by
      intro m _
      rw [Finset.sum_congr rfl (fun k hk => by rw [(Finset.mem_filter.mp hk).2]),
        Finset.sum_const, nsmul_eq_mul]
    rw [Finset.sum_congr rfl hin]
    set M := t.sup id with hM
    have htsub : t ⊆ Finset.range (M + 1) := by
      intro m hm
      rw [Finset.mem_range, Nat.lt_succ_iff]
      exact Finset.le_sup (f := id) hm
    calc ∑ m ∈ t, ((S.filter fun k => g k = m).card : ℝ) * binWeight m
        ≤ ∑ m ∈ t, (if m = 0 then 1 else 2 : ℝ) * binWeight m := by
          refine Finset.sum_le_sum fun m _ => ?_
          refine mul_le_mul_of_nonneg_right ?_ (binWeight_nonneg m)
          have := hfib m
          split_ifs at this ⊢ <;> exact_mod_cast this
      _ ≤ ∑ m ∈ Finset.range (M + 1), (if m = 0 then 1 else 2 : ℝ) * binWeight m := by
          refine Finset.sum_le_sum_of_subset_of_nonneg htsub fun m _ _ => ?_
          split_ifs <;> linarith [binWeight_nonneg m]
      _ = 1 + 2 * ∑ m ∈ Finset.Icc 1 M, binWeight m := by
          rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega), Finset.mul_sum]
          have h0 : (if (0 : ℕ) = 0 then (1 : ℝ) else 2) * binWeight 0 = 1 := by
            simp [binWeight]
          have hIco : Finset.Ico 1 (M + 1) = Finset.Icc 1 M := by
            ext m; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
          rw [h0, hIco]
          congr 1
          refine Finset.sum_congr rfl fun m hm => ?_
          rw [Finset.mem_Icc] at hm
          rw [if_neg (by omega)]
      _ ≤ 1 + 2 * (2 + Real.log 400) := by
          have := sum_binWeight_le M; linarith
      _ = 5 + 2 * Real.log 400 := by ring
  have hφ : (N.totient : ℝ) / N ≤ QR N (Rpar D) := totient_div_le_QR N (NeZero.ne N) _
  have hΦ : PhiR N (Rpar D) ≤ QR N (Rpar D) * (CM * (1 / 100 * Real.log D)) := by
    calc PhiR N (Rpar D) ≤ P1 N (Rpar D) := PhiR_le_P1 N _
      _ ≤ QR N (Rpar D) * MertensProd (Rpar D) := P1_le_QR_mul_MertensProd N _
      _ ≤ QR N (Rpar D) * (CM * Real.log (Rpar D)) :=
          mul_le_mul_of_nonneg_left hMertens (QR_pos N _).le
      _ = QR N (Rpar D) * (CM * (1 / 100 * Real.log D)) := by rw [log_Rpar hD0]
  have hQ0 : 0 ≤ QR N (Rpar D) := (QR_pos N _).le
  have hφ0 : 0 ≤ (N.totient : ℝ) / N := by positivity
  have hΦ0 : 0 ≤ PhiR N (Rpar D) := PhiR_nonneg N _
  have hCM : 0 ≤ CM := by
    have hMp : 0 < MertensProd (Rpar D) := by
      unfold MertensProd
      refine Finset.prod_pos fun p hp => ?_
      have hp2 : 2 ≤ p := (Finset.mem_filter.mp hp).2.two_le
      have : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hp2)
      exact inv_pos.mpr (by linarith)
    have hlogR : 0 < Real.log (Rpar D) := by rw [log_Rpar hD0]; positivity
    by_contra h
    push Not at h
    nlinarith
  have hpre : ((N.totient : ℝ) / N) * PhiR N (Rpar D)
      ≤ (QR N (Rpar D)) ^ 2 * (CM * (1 / 100 * Real.log D)) := by
    calc ((N.totient : ℝ) / N) * PhiR N (Rpar D)
        ≤ QR N (Rpar D) * (QR N (Rpar D) * (CM * (1 / 100 * Real.log D))) :=
          mul_le_mul hφ hΦ hΦ0 hQ0
      _ = _ := by ring
  calc ∑ k ∈ S, ‖((N.totient : ℂ) / N) * ((PhiR N (Rpar D) : ℝ) : ℂ)
        * G1 (M0par D) (Xpar D) (ellpar D) (-(𝔰 k))‖
      = ∑ k ∈ S, ((N.totient : ℝ) / N) * PhiR N (Rpar D)
          * ‖G1 (M0par D) (Xpar D) (ellpar D) (-(𝔰 k))‖ := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hΦ0,
          show ((N.totient : ℂ) / N) = (((N.totient : ℝ) / N : ℝ) : ℂ) from by push_cast; rfl,
          Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hφ0]
    _ ≤ ∑ k ∈ S, ((N.totient : ℝ) / N) * PhiR N (Rpar D) * (C7 * Real.log D * binWeight (g k)) := by
        refine Finset.sum_le_sum fun k hk => ?_
        exact mul_le_mul_of_nonneg_left (hterm k hk) (by positivity)
    _ = ((N.totient : ℝ) / N) * PhiR N (Rpar D) * (C7 * Real.log D)
          * ∑ k ∈ S, binWeight (g k) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
    _ ≤ ((QR N (Rpar D)) ^ 2 * (CM * (1 / 100 * Real.log D))) * (C7 * Real.log D)
          * (5 + 2 * Real.log 400) := by
        have h400 : 0 ≤ 5 + 2 * Real.log 400 := by
          have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 400); linarith
        have hsum0 : 0 ≤ ∑ k ∈ S, binWeight (g k) :=
          Finset.sum_nonneg fun k _ => binWeight_nonneg _
        gcongr
    _ = C9 CM * (QR N (Rpar D)) ^ 2 * (1 / 100) * (Real.log D) ^ 2 := by
        rw [C9]; ring
open scoped Classical in
theorem Bgram_eq_main_add_rem_frozen (N : ℕ) [NeZero N] {D : ℝ} (hD : 1 < D)
    (χ : DirichletCharacter ℂ N) {𝔰 : ℂ} (hx0 : 0 ≤ 𝔰.re) (hx1 : 𝔰.re ≤ 1 / 50) :
    Bgram N (Rpar D) (M0par D) (Xpar D) (ellpar D) χ 𝔰
      = (if χ = 1 then ((N.totient : ℂ) / N) * ((PhiR N (Rpar D) : ℝ) : ℂ)
            * G1 (M0par D) (Xpar D) (ellpar D) (-𝔰) else 0)
        + Brem N (Rpar D) (M0par D) (Xpar D) (ellpar D) χ 𝔰 := by
  have hD0 : 0 < D := by linarith
  have hL : 0 ≤ Real.log D := Real.log_nonneg hD.le
  exact Bgram_eq_main_add_rem N (Rpar D) (M0par D) (Xpar D)
    (by rw [log_M0par hD0]; linarith) (by rw [log_Xpar hD0]; linarith) (ellpar_pos hD) χ hx0 hx1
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
lemma log_scale_pos {t : ℝ} (ht : 0 ≤ t) : 0 < Real.log ((d : ℝ) * (t + 2)) :=
  Real.log_pos (by linarith [two_le_scale (d := d) ht])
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
lemma idx_rep {σ t : ℝ} {𝒳 : Finset (DirichletCharacter ℂ d)} {good : ℂ → Prop}
    {par : ℕ} {p : DirichletCharacter ℂ d × ℕ} (hp : p ∈ repIndex σ t 𝒳 good par) :
    idx d t (rep p.1 σ t good p.2) = p.2 :=
  (mem_cell.mp (rep_mem_cell_of_mem hp)).2.2
lemma idx_bounds {t : ℝ} (ht : 0 ≤ t) {ρ : ℂ} (hρ : |ρ.im| ≤ t) :
    ((idx d t ρ : ℕ) : ℝ) ≤ (ρ.im + t) * Real.log ((d : ℝ) * (t + 2))
      ∧ (ρ.im + t) * Real.log ((d : ℝ) * (t + 2)) < (idx d t ρ : ℕ) + 1 := by
  have h𝓛 : 0 < Real.log ((d : ℝ) * (t + 2)) := log_scale_pos (d := d) ht
  have h0 : 0 ≤ (ρ.im + t) * Real.log ((d : ℝ) * (t + 2)) := by
    have := (abs_le.mp hρ).1
    exact mul_nonneg (by linarith) h𝓛.le
  exact ⟨Nat.floor_le h0, Nat.lt_floor_add_one _⟩
lemma delta_lt_im_sub_of_idx_add_two_le {t : ℝ} (ht : 0 ≤ t) {ρ ρ' : ℂ}
    (hρ : |ρ.im| ≤ t) (hρ' : |ρ'.im| ≤ t) (h : idx d t ρ + 2 ≤ idx d t ρ') :
    1 / Real.log ((d : ℝ) * (t + 2)) < ρ'.im - ρ.im := by
  have h𝓛 : 0 < Real.log ((d : ℝ) * (t + 2)) := log_scale_pos (d := d) ht
  obtain ⟨h1, h2⟩ := idx_bounds (d := d) ht hρ
  obtain ⟨h3, h4⟩ := idx_bounds (d := d) ht hρ'
  have hcast : ((idx d t ρ : ℕ) : ℝ) + 2 ≤ ((idx d t ρ' : ℕ) : ℝ) := by exact_mod_cast h
  rw [div_lt_iff₀ h𝓛]
  linarith
lemma abs_im_rep_le {σ t : ℝ} {𝒳 : Finset (DirichletCharacter ℂ d)} {good : ℂ → Prop}
    {par : ℕ} {p : DirichletCharacter ℂ d × ℕ} (hp : p ∈ repIndex σ t 𝒳 good par) :
    |(rep p.1 σ t good p.2).im| ≤ t :=
  (mem_zeroFinset.mp (rep_mem_zeroFinset hp)).2.2.1
theorem rep_spacing {σ t : ℝ} (ht : 0 ≤ t) {𝒳 : Finset (DirichletCharacter ℂ d)}
    {good : ℂ → Prop} {par : ℕ} {p q : DirichletCharacter ℂ d × ℕ}
    (hp : p ∈ repIndex σ t 𝒳 good par) (hq : q ∈ repIndex σ t 𝒳 good par)
    (hχ : p.1 = q.1) (hne : p ≠ q) :
    1 / Real.log ((d : ℝ) * (t + 2))
      ≤ |(rep p.1 σ t good p.2).im - (rep q.1 σ t good q.2).im| := by
  have hp' := mem_repIndex.mp hp
  have hq' := mem_repIndex.mp hq
  have hm : p.2 ≠ q.2 := fun h => hne (Prod.ext hχ h)
  have hpar : p.2 % 2 = q.2 % 2 := by rw [hp'.2.2.2, hq'.2.2.2]
  have hρp := abs_im_rep_le hp
  have hρq := abs_im_rep_le hq
  have hip := idx_rep hp
  have hiq := idx_rep hq
  rcases lt_or_gt_of_ne hm with h | h
  · have h2 : idx d t (rep p.1 σ t good p.2) + 2 ≤ idx d t (rep q.1 σ t good q.2) := by
      rw [hip, hiq]; omega
    have h3 := delta_lt_im_sub_of_idx_add_two_le (d := d) ht hρp hρq h2
    rw [abs_sub_comm]
    exact le_trans h3.le (le_abs_self _)
  · have h2 : idx d t (rep q.1 σ t good q.2) + 2 ≤ idx d t (rep p.1 σ t good p.2) := by
      rw [hip, hiq]; omega
    have h3 := delta_lt_im_sub_of_idx_add_two_le (d := d) ht hρq hρp h2
    exact le_trans h3.le (le_abs_self _)
theorem rep_band_card_le {σ t : ℝ} (ht : 0 ≤ t) {𝒳 : Finset (DirichletCharacter ℂ d)}
    {good : ℂ → Prop} {par : ℕ} {p : DirichletCharacter ℂ d × ℕ}
    (hp : p ∈ repIndex σ t 𝒳 good par) (m : ℕ) :
    ((repIndex σ t 𝒳 good par).filter (fun q => q.1 = p.1 ∧
        (m : ℝ) * (1 / Real.log ((d : ℝ) * (t + 2)))
          ≤ |(rep q.1 σ t good q.2).im - (rep p.1 σ t good p.2).im| ∧
        |(rep q.1 σ t good q.2).im - (rep p.1 σ t good p.2).im|
          < ((m : ℝ) + 1) * (1 / Real.log ((d : ℝ) * (t + 2))))).card ≤ 2 := by
  have h𝓛 : 0 < Real.log ((d : ℝ) * (t + 2)) := log_scale_pos (d := d) ht
  have hp' := mem_repIndex.mp hp
  have hρp := abs_im_rep_le hp
  obtain ⟨b1, b2⟩ := idx_bounds (d := d) ht hρp
  rw [idx_rep hp] at b1 b2
  have key : ∀ q ∈ (repIndex σ t 𝒳 good par).filter (fun q => q.1 = p.1 ∧
        (m : ℝ) * (1 / Real.log ((d : ℝ) * (t + 2)))
          ≤ |(rep q.1 σ t good q.2).im - (rep p.1 σ t good p.2).im| ∧
        |(rep q.1 σ t good q.2).im - (rep p.1 σ t good p.2).im|
          < ((m : ℝ) + 1) * (1 / Real.log ((d : ℝ) * (t + 2)))),
      q = (p.1, p.2 + (m + m % 2)) ∨ q = (p.1, p.2 - (m + m % 2)) := by
    intro q hq
    rw [Finset.mem_filter] at hq
    obtain ⟨hqI, hχ, hlo, hhi⟩ := hq
    have hq' := mem_repIndex.mp hqI
    have hρq := abs_im_rep_le hqI
    obtain ⟨a1, a2⟩ := idx_bounds (d := d) ht hρq
    rw [idx_rep hqI] at a1 a2
    have hpar : q.2 % 2 = p.2 % 2 := by rw [hq'.2.2.2, hp'.2.2.2]
    have hcancel : 1 / Real.log ((d : ℝ) * (t + 2)) * Real.log ((d : ℝ) * (t + 2)) = 1 :=
      one_div_mul_cancel h𝓛.ne'
    have e1 : (m : ℝ) ≤ |(rep q.1 σ t good q.2).im - (rep p.1 σ t good p.2).im|
        * Real.log ((d : ℝ) * (t + 2)) := by
      have := mul_le_mul_of_nonneg_right hlo h𝓛.le
      rwa [mul_assoc, hcancel, mul_one] at this
    have e2 : |(rep q.1 σ t good q.2).im - (rep p.1 σ t good p.2).im|
        * Real.log ((d : ℝ) * (t + 2)) < (m : ℝ) + 1 := by
      have := mul_lt_mul_of_pos_right hhi h𝓛
      rwa [mul_assoc, hcancel, mul_one] at this
    rcases le_or_gt 0 ((rep q.1 σ t good q.2).im - (rep p.1 σ t good p.2).im) with hd | hd
    · rw [abs_of_nonneg hd] at e1 e2
      have i1 : ((q.2 : ℤ) : ℝ) - ((p.2 : ℤ) : ℝ) < ((m : ℤ) : ℝ) + 2 := by
        push_cast; linarith
      have i2 : ((m : ℤ) : ℝ) - 1 < ((q.2 : ℤ) : ℝ) - ((p.2 : ℤ) : ℝ) := by
        push_cast; linarith
      have i1' : (q.2 : ℤ) - (p.2 : ℤ) < (m : ℤ) + 2 := by exact_mod_cast i1
      have i2' : (m : ℤ) - 1 < (q.2 : ℤ) - (p.2 : ℤ) := by exact_mod_cast i2
      left
      refine Prod.ext hχ ?_
      show q.2 = p.2 + (m + m % 2)
      omega
    · rw [abs_of_neg hd] at e1 e2
      have i1 : ((p.2 : ℤ) : ℝ) - ((q.2 : ℤ) : ℝ) < ((m : ℤ) : ℝ) + 2 := by
        push_cast; linarith
      have i2 : ((m : ℤ) : ℝ) - 1 < ((p.2 : ℤ) : ℝ) - ((q.2 : ℤ) : ℝ) := by
        push_cast; linarith
      have i1' : (p.2 : ℤ) - (q.2 : ℤ) < (m : ℤ) + 2 := by exact_mod_cast i1
      have i2' : (m : ℤ) - 1 < (p.2 : ℤ) - (q.2 : ℤ) := by exact_mod_cast i2
      right
      refine Prod.ext hχ ?_
      show q.2 = p.2 - (m + m % 2)
      omega
  have hsub : (repIndex σ t 𝒳 good par).filter (fun q => q.1 = p.1 ∧
        (m : ℝ) * (1 / Real.log ((d : ℝ) * (t + 2)))
          ≤ |(rep q.1 σ t good q.2).im - (rep p.1 σ t good p.2).im| ∧
        |(rep q.1 σ t good q.2).im - (rep p.1 σ t good p.2).im|
          < ((m : ℝ) + 1) * (1 / Real.log ((d : ℝ) * (t + 2))))
      ⊆ ({(p.1, p.2 + (m + m % 2)), (p.1, p.2 - (m + m % 2))} :
          Finset (DirichletCharacter ℂ d × ℕ)) := by
    intro q hq
    rw [Finset.mem_insert, Finset.mem_singleton]
    exact key q hq
  exact le_trans (Finset.card_le_card hsub) Finset.card_le_two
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
def gramArg (σ t : ℝ) (good : ℂ → Prop) (p q : DirichletCharacter ℂ d × ℕ) : ℂ :=
  (rep p.1 σ t good p.2 - σ) + conj (rep q.1 σ t good q.2 - σ)
lemma gramArg_re (σ t : ℝ) (good : ℂ → Prop) (p q : DirichletCharacter ℂ d × ℕ) :
    (gramArg σ t good p q).re = ((rep p.1 σ t good p.2).re - σ) + ((rep q.1 σ t good q.2).re - σ) := by
  simp [gramArg]
lemma gramArg_im (σ t : ℝ) (good : ℂ → Prop) (p q : DirichletCharacter ℂ d × ℕ) :
    (gramArg σ t good p q).im = (rep p.1 σ t good p.2).im - (rep q.1 σ t good q.2).im := by
  simp [gramArg]; ring
lemma gramArg_re_bounds {σ t : ℝ} (hσ : 99 / 100 ≤ σ) {𝒳 : Finset (DirichletCharacter ℂ d)}
    {good : ℂ → Prop} {par : ℕ} {p q : DirichletCharacter ℂ d × ℕ}
    (hp : p ∈ repIndex σ t 𝒳 good par) (hq : q ∈ repIndex σ t 𝒳 good par) :
    0 ≤ (gramArg σ t good p q).re ∧ (gramArg σ t good p q).re ≤ 1 / 50 := by
  rw [gramArg_re]
  have h1 := mem_zeroFinset.mp (rep_mem_zeroFinset hp)
  have h2 := mem_zeroFinset.mp (rep_mem_zeroFinset hq)
  constructor <;> linarith [h1.1, h1.2.1, h2.1, h2.2.1]
lemma gramArg_height {σ t : ℝ} {𝒳 : Finset (DirichletCharacter ℂ d)}
    {good : ℂ → Prop} {par : ℕ} {p q : DirichletCharacter ℂ d × ℕ}
    (hp : p ∈ repIndex σ t 𝒳 good par) (hq : q ∈ repIndex σ t 𝒳 good par) :
    (d : ℝ) * (|(gramArg σ t good p q).im| + 2) ≤ 2 * ((d : ℝ) * (t + 2)) := by
  rw [gramArg_im]
  have h1 := abs_im_rep_le hp
  have h2 := abs_im_rep_le hq
  have h3 : |(rep p.1 σ t good p.2).im - (rep q.1 σ t good q.2).im| ≤ 2 * t := by
    calc |(rep p.1 σ t good p.2).im - (rep q.1 σ t good q.2).im|
        ≤ |(rep p.1 σ t good p.2).im| + |(rep q.1 σ t good q.2).im| := abs_sub _ _
      _ ≤ 2 * t := by linarith
  have hd : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  nlinarith
set_option maxHeartbeats 1000000 in
theorem gram_row_le (Ct : ℝ) (hCt1 : 1 ≤ Ct) (hPW : ∀ m : ℕ, m ≠ 0 → (2 : ℝ) ^ m.primeFactors.card ≤ Ct * (m : ℝ) ^ ((1 : ℝ) / 800)) {σ t : ℝ} (hσ : 99 / 100 ≤ σ) (ht : 0 ≤ t)
    (hLD : 2 ≤ Real.log ((d : ℝ) * (t + 2)))
    {𝒳 : Finset (DirichletCharacter ℂ d)} {good : ℂ → Prop} {par : ℕ}
    {CM : ℝ} (hMertens : MertensProd (Rpar ((d : ℝ) * (t + 2)))
      ≤ CM * Real.log (Rpar ((d : ℝ) * (t + 2))))
    {p : DirichletCharacter ℂ d × ℕ} (hp : p ∈ repIndex σ t 𝒳 good par) :
    ∑ q ∈ repIndex σ t 𝒳 good par,
        ‖Bgram d (Rpar ((d : ℝ) * (t + 2))) (M0par ((d : ℝ) * (t + 2)))
          (Xpar ((d : ℝ) * (t + 2))) (ellpar ((d : ℝ) * (t + 2)))
          (p.1 * (q.1)⁻¹) (gramArg σ t good p q)‖
      ≤ C9 CM * (QR d (Rpar ((d : ℝ) * (t + 2)))) ^ 2 * (1 / 100)
          * (Real.log ((d : ℝ) * (t + 2))) ^ 2
        + ((repIndex σ t 𝒳 good par).card : ℝ)
          * ((6432 * 2 * 1200000 * GammaStrip.CGamma * Ct ^ 3) * (Real.log ((d : ℝ) * (t + 2))) ^ 3
              * ((d : ℝ) * (t + 2)) ^ (-(7 / 100) : ℝ)) := by
  set D : ℝ := (d : ℝ) * (t + 2) with hDdef
  set S := repIndex σ t 𝒳 good par with hSdef
  have hD1 : 1 < D := by
    have := two_le_scale (d := d) ht; linarith
  have hL1 : 1 ≤ Real.log D := by linarith
  set crem : ℝ := (6432 * 2 * 1200000 * GammaStrip.CGamma * Ct ^ 3) * (Real.log D) ^ 3 * D ^ (-(7 / 100) : ℝ) with hcrem
  set main : DirichletCharacter ℂ d × ℕ → ℝ := fun q =>
    ‖((d.totient : ℂ) / d) * ((PhiR d (Rpar D) : ℝ) : ℂ)
      * G1 (M0par D) (Xpar D) (ellpar D) (-(gramArg σ t good p q))‖ with hmain
  have hterm : ∀ q ∈ S,
      ‖Bgram d (Rpar D) (M0par D) (Xpar D) (ellpar D) (p.1 * (q.1)⁻¹) (gramArg σ t good p q)‖
        ≤ (if q.1 = p.1 then main q else 0) + crem := by
    intro q hq
    obtain ⟨hre0, hre1⟩ := gramArg_re_bounds hσ hp hq
    have hθ := gramArg_height hp hq
    rw [Bgram_eq_main_add_rem_frozen d hD1 (p.1 * (q.1)⁻¹) hre0 hre1]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · by_cases h : q.1 = p.1
      · have h' : p.1 * (q.1)⁻¹ = 1 := mul_inv_eq_one.mpr h.symm
        rw [if_pos h', if_pos h]
      · have h' : ¬ p.1 * (q.1)⁻¹ = 1 := fun h'' => h (mul_inv_eq_one.mp h'').symm
        simp only [h, h', if_false, norm_zero, le_refl]
    · exact norm_Brem_le' (Ct := Ct) (hCt1 := hCt1) (hPW := hPW) d hD1 hLD _ hre0 hre1 hθ
  have hrow : ∑ q ∈ S.filter (fun q => q.1 = p.1), main q
      ≤ C9 CM * (QR d (Rpar D)) ^ 2 * (1 / 100) * (Real.log D) ^ 2 := by
    refine row_sum_le d hD1 hL1 (S.filter (fun q => q.1 = p.1)) p (gramArg σ t good p)
      ?_ ?_ ?_ hMertens
    · intro q hq
      exact gramArg_re_bounds hσ hp (mem_filter.mp hq).1
    · intro q hq hne
      obtain ⟨hqS, hχ⟩ := mem_filter.mp hq
      rw [gramArg_im]
      exact rep_spacing ht hp hqS hχ.symm (Ne.symm hne)
    · intro m _
      refine le_trans (card_le_card ?_) (rep_band_card_le ht hp m)
      intro q hq
      simp only [mem_filter] at hq ⊢
      obtain ⟨⟨hqS, hχ⟩, h1, h2⟩ := hq
      rw [gramArg_im] at h1 h2
      refine ⟨hqS, hχ, ?_, ?_⟩
      · rw [abs_sub_comm, ← div_eq_mul_one_div]; exact h1
      · rw [abs_sub_comm, ← div_eq_mul_one_div]; exact h2
  calc ∑ q ∈ S, ‖Bgram d (Rpar D) (M0par D) (Xpar D) (ellpar D) (p.1 * (q.1)⁻¹)
          (gramArg σ t good p q)‖
      ≤ ∑ q ∈ S, ((if q.1 = p.1 then main q else 0) + crem) := sum_le_sum hterm
    _ = ∑ q ∈ S.filter (fun q => q.1 = p.1), main q + (S.card : ℝ) * crem := by
        rw [sum_add_distrib, sum_const, nsmul_eq_mul, sum_filter]
    _ ≤ C9 CM * (QR d (Rpar D)) ^ 2 * (1 / 100) * (Real.log D) ^ 2 + (S.card : ℝ) * crem :=
        add_le_add hrow le_rfl
end ParitySystem
section Mertens
open ArithmeticFunction
end Mertens
end
end ZeroDensity
end Carmichael
end
theorem OMA.solution : OMA.R_Erdos1057_erdos_1057_variants_agp_infinite_R1_H2_R3_H1_R1_H1_R1_H1_R1_H2_R1.H3 :=
  fun Ct hCt1 hPW {d} _ {σ t} => Carmichael.ZeroDensity.gram_row_le (d := d) (Ct := Ct) (hCt1 := hCt1) (hPW := hPW) (σ := σ) (t := t)
