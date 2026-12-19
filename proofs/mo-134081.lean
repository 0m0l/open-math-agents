import OMAStatements.S_mo_134081

/- References:
Sylvain Julien, Would the following conjectures imply Cramér’s conjecture?, 2013, https://mathoverflow.net/questions/134081
Dimitris Koukoulopoulos, The Distribution of Prime Numbers, 2019, Corollary 21.3 on the Selberg sieve, https://dms.umontreal.ca/~koukoulo/documents/publications/primes.pdf#page=229
Open Math Agents, proofs/erdos-1054.lean, Chebyshev and shifted-prime sieve bounds, 2026, https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/erdos-1054.lean
-/

namespace OMA.CentralPrimeSieve

open Filter Finset BigOperators
open scoped Topology Classical


private lemma harmonic_lower_bound (Y : ℕ) (hY : 1 ≤ Y) :
    Real.log (Y : ℝ) ≤ ∑ k ∈ Finset.Icc 1 Y, (1 : ℝ) / (k : ℝ) := by
  have hstrong : Real.log ((Y + 1 : ℕ) : ℝ) ≤ ∑ k ∈ Finset.Icc 1 Y, (1 : ℝ) / (k : ℝ) := by
    induction Y, hY using Nat.le_induction with
    | base =>
      simp only [Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, div_one]
      have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (2 : ℝ) by norm_num)
      norm_num at h ⊢; linarith
    | succ m hm ih =>
      have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : m + 1 ∉ Finset.Icc 1 m := by simp
      rw [hIcc, Finset.sum_insert hnot]
      have hm1 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hm2 : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hstep : Real.log ((m + 2 : ℕ) : ℝ) - Real.log ((m + 1 : ℕ) : ℝ) ≤
          1 / ((m + 1 : ℕ) : ℝ) := by
        rw [← Real.log_div hm2.ne' hm1.ne']
        have h := Real.log_le_sub_one_of_pos (div_pos hm2 hm1)
        have heq : ((m + 2 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ) - 1 = 1 / ((m + 1 : ℕ) : ℝ) := by
          field_simp; push_cast; ring
        linarith
      linarith
  have hle : Real.log (Y : ℝ) ≤ Real.log ((Y + 1 : ℕ) : ℝ) := by
    apply Real.log_le_log (Nat.cast_pos.mpr (by omega))
    exact_mod_cast Nat.le_succ Y
  linarith

private lemma harmonic_upper_bound (z : ℕ) (hz : 1 ≤ z) :
    ∑ k ∈ Finset.Icc 1 z, (1 : ℝ) / (k : ℝ) ≤ Real.log (z : ℝ) + 1 := by
  induction z, hz using Nat.le_induction with
  | base =>
    simp
  | succ m hm ih =>
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : m + 1 ∉ Finset.Icc 1 m := by simp
    rw [hIcc, Finset.sum_insert hnot]
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hstep : 1 / ((m + 1 : ℕ) : ℝ) ≤ Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) := by
      have h := Real.log_le_sub_one_of_pos (div_pos hm_pos hm1_pos)
      rw [Real.log_div hm_pos.ne' hm1_pos.ne'] at h
      have heq : (m : ℝ) / ((m + 1 : ℕ) : ℝ) - 1 = -(1 / ((m + 1 : ℕ) : ℝ)) := by
        field_simp; push_cast; ring
      linarith
    linarith

private lemma card_multiples_Icc_le (M L : ℕ) (hL : 1 ≤ L) :
    (((Finset.Icc 1 M).filter (fun m => L ∣ m)).card : ℝ) ≤ (M : ℝ) / (L : ℝ) := by
  have hle : ((Finset.Icc 1 M).filter (fun m => L ∣ m)).card ≤ M / L := by
    have hinj : Set.InjOn (fun m => m / L)
        (((Finset.Icc 1 M).filter (fun m => L ∣ m) : Finset ℕ) : Set ℕ) := by
      intro a ha b hb hab
      dsimp only at hab
      simp only [Finset.mem_coe, Finset.mem_filter] at ha hb
      calc a = L * (a / L) := (Nat.mul_div_cancel' ha.2).symm
        _ = L * (b / L) := by rw [hab]
        _ = b := Nat.mul_div_cancel' hb.2
    have hsub : ((Finset.Icc 1 M).filter (fun m => L ∣ m)).image (fun m => m / L) ⊆
        Finset.Icc 1 (M / L) := by
      intro k hk
      rcases Finset.mem_image.mp hk with ⟨m, hm, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_Icc] at hm
      rw [Finset.mem_Icc]
      exact ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hm.2) (by omega), Nat.div_le_div_right hm.1.2⟩
    calc ((Finset.Icc 1 M).filter (fun m => L ∣ m)).card
      _ = (((Finset.Icc 1 M).filter (fun m => L ∣ m)).image (fun m => m / L)).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.Icc 1 (M / L)).card := Finset.card_le_card hsub
      _ = M / L := by simp
  have hcast : (((Finset.Icc 1 M).filter (fun m => L ∣ m)).card : ℝ) ≤ ((M / L : ℕ) : ℝ) := by
    exact_mod_cast hle
  have hdiv : ((M / L : ℕ) : ℝ) ≤ (M : ℝ) / (L : ℝ) := by
    rw [le_div_iff₀ (Nat.cast_pos.mpr (by omega))]
    exact_mod_cast Nat.div_mul_le_self M L
  linarith

private lemma eq_prod_primeFactors_pow {n : ℕ} (hn : n ≠ 0) :
    n = ∏ p ∈ n.primeFactors, p ^ (n.factorization p) := by
  have h := Nat.prod_factorization_pow_eq_self hn
  conv_lhs => rw [← h]
  change ∏ p ∈ n.factorization.support, p ^ (n.factorization p) = _
  rw [Nat.support_factorization]

private lemma rad_dvd_self {n : ℕ} (hn : n ≠ 0) :
    (∏ p ∈ n.primeFactors, p) ∣ n := by
  conv_rhs => rw [eq_prod_primeFactors_pow hn]
  apply Finset.prod_dvd_prod_of_dvd
  intro q hq
  have h1 : 1 ≤ n.factorization q :=
    Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Nat.support_factorization n ▸ hq))
  exact dvd_pow_self q (by omega)

private lemma rad_squarefree (n : ℕ) : Squarefree (∏ p ∈ n.primeFactors, p) := by
  rw [Nat.squarefree_iff_prime_squarefree]
  intro p hp hpp
  rcases (hp.prime.dvd_finsetProd_iff _).mp (dvd_trans (dvd_mul_left p p) hpp) with ⟨q, hq, hpq⟩
  have hpeq : p = q := (Nat.prime_dvd_prime_iff_eq hp (Nat.prime_of_mem_primeFactors hq)).mp hpq
  subst hpeq
  have hsplit : (∏ x ∈ n.primeFactors, x) = p * ∏ x ∈ n.primeFactors.erase p, x :=
    (Finset.mul_prod_erase n.primeFactors id hq).symm
  rw [hsplit] at hpp
  have hprest : p ∣ ∏ x ∈ n.primeFactors.erase p, x := (Nat.mul_dvd_mul_iff_left hp.pos).mp hpp
  rcases (hp.prime.dvd_finsetProd_iff _).mp hprest with ⟨q2, hq2, hpq2⟩
  have := (Nat.prime_dvd_prime_iff_eq hp
    (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hq2))).mp hpq2
  exact (Finset.mem_erase.mp hq2).1 this.symm

private lemma rad_primeFactors_eq (n : ℕ) :
    (∏ q ∈ n.primeFactors, q).primeFactors = n.primeFactors := by
  ext p
  have hne : (∏ q ∈ n.primeFactors, q) ≠ 0 :=
    (Finset.prod_pos fun q hq => (Nat.prime_of_mem_primeFactors hq).pos).ne'
  rw [Nat.mem_primeFactors]
  constructor
  · rintro ⟨hp, hdvd, _⟩
    rcases (hp.prime.dvd_finsetProd_iff _).mp hdvd with ⟨q, hq, hpq⟩
    exact ((Nat.prime_dvd_prime_iff_eq hp (Nat.prime_of_mem_primeFactors hq)).mp hpq) ▸ hq
  · intro hp
    exact ⟨Nat.prime_of_mem_primeFactors hp, Finset.dvd_prod_of_mem _ hp, hne⟩

private def primesUpTo (n : ℕ) : Finset ℕ := (Finset.range (n + 1)).filter Nat.Prime

private lemma theta_le (n : ℕ) :
    ∑ p ∈ primesUpTo n, Real.log (p : ℝ) ≤ (n : ℝ) * Real.log 4 := by
  have hprim : primorial n = ∏ p ∈ primesUpTo n, p := rfl
  have hle : (∏ p ∈ primesUpTo n, p : ℕ) ≤ 4 ^ n := hprim ▸ primorial_le_four_pow n
  have hprod_pos : (0 : ℝ) < (∏ p ∈ primesUpTo n, (p : ℝ)) :=
    Finset.prod_pos fun p hp => Nat.cast_pos.mpr (Finset.mem_filter.mp hp).2.pos
  have hle_real : (∏ p ∈ primesUpTo n, (p : ℝ)) ≤ (4 : ℝ) ^ n := by
    rw [← Nat.cast_prod]; exact_mod_cast hle
  calc ∑ p ∈ primesUpTo n, Real.log (p : ℝ)
    _ = Real.log (∏ p ∈ primesUpTo n, (p : ℝ)) := by
        rw [Real.log_prod (fun p hp => (Nat.cast_pos.mpr (Finset.mem_filter.mp hp).2.pos).ne')]
    _ ≤ Real.log ((4 : ℝ) ^ n) := Real.log_le_log hprod_pos hle_real
    _ = (n : ℝ) * Real.log 4 := by rw [Real.log_pow]

private lemma log_four_bounds : 1.386 < Real.log 4 ∧ Real.log 4 < 1.387 := by
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
  rw [h4]
  constructor <;> linarith [Real.log_two_gt_d9, Real.log_two_lt_d9]

private lemma log_le_four_fourth_root (n : ℕ) (hn : 1 ≤ n) :
    Real.log (n : ℝ) ≤ 4 * ((Nat.sqrt (Nat.sqrt n) + 1 : ℕ) : ℝ) := by
  set s := Nat.sqrt (Nat.sqrt n)
  have h1 : n < (Nat.sqrt n + 1) ^ 2 := by
    have := Nat.lt_succ_sqrt n; nlinarith
  have h2 : Nat.sqrt n < (s + 1) ^ 2 := by
    have := Nat.lt_succ_sqrt (Nat.sqrt n); nlinarith
  have h3 : n < (s + 1) ^ 4 := by
    have : Nat.sqrt n + 1 ≤ (s + 1) ^ 2 := h2
    calc n < (Nat.sqrt n + 1) ^ 2 := h1
      _ ≤ ((s + 1) ^ 2) ^ 2 := Nat.pow_le_pow_left this 2
      _ = (s + 1) ^ 4 := by ring
  have h3R : (n : ℝ) < ((s + 1 : ℕ) : ℝ) ^ 4 := by exact_mod_cast h3
  have hs_pos : (0 : ℝ) < ((s + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos s)
  calc Real.log (n : ℝ) ≤ Real.log (((s + 1 : ℕ) : ℝ) ^ 4) :=
        Real.log_le_log (Nat.cast_pos.mpr hn) h3R.le
    _ = 4 * Real.log ((s + 1 : ℕ) : ℝ) := by rw [Real.log_pow]; norm_num
    _ ≤ 4 * (((s + 1 : ℕ) : ℝ) - 1) :=
        mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hs_pos) (by norm_num)
    _ ≤ 4 * ((s + 1 : ℕ) : ℝ) := by linarith

private lemma pi_upper (n : ℕ) (hn : 2 ^ 20 ≤ n) :
    ((primesUpTo n).card : ℝ) ≤ 3 * (n : ℝ) / Real.log (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  set r := Nat.sqrt n
  have hsplit : (primesUpTo n).card =
      ((primesUpTo n).filter (fun p => p ≤ r)).card +
      ((primesUpTo n).filter (fun p => ¬ (p ≤ r))).card := by
    rw [Finset.card_filter_add_card_filter_not]
  have hlow : (((primesUpTo n).filter (fun p => p ≤ r)).card : ℝ) ≤ (r : ℝ) := by
    have hsub : (primesUpTo n).filter (fun p => p ≤ r) ⊆ Finset.Icc 1 r := by
      intro p hp
      simp only [primesUpTo, Finset.mem_filter, Finset.mem_Icc] at hp ⊢
      exact ⟨hp.1.2.pos, hp.2⟩
    exact_mod_cast le_trans (Finset.card_le_card hsub) (by simp)
  have hhigh : (((primesUpTo n).filter (fun p => ¬ (p ≤ r))).card : ℝ) * (Real.log (n : ℝ) / 2) ≤
      (n : ℝ) * Real.log 4 := by
    calc (((primesUpTo n).filter (fun p => ¬ (p ≤ r))).card : ℝ) * (Real.log (n : ℝ) / 2)
      _ = ∑ _p ∈ (primesUpTo n).filter (fun p => ¬ (p ≤ r)), (Real.log (n : ℝ) / 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ p ∈ (primesUpTo n).filter (fun p => ¬ (p ≤ r)), Real.log (p : ℝ) := by
          apply Finset.sum_le_sum; intro p hp
          simp only [Finset.mem_filter] at hp
          have hrp : r + 1 ≤ p := by omega
          have hn_lt_p2 : n < p ^ 2 := by
            have := Nat.lt_succ_sqrt n
            calc n < (r + 1) * (r + 1) := this
              _ ≤ p * p := Nat.mul_le_mul hrp hrp
              _ = p ^ 2 := (sq p).symm
          have hlog2 : Real.log (n : ℝ) ≤ 2 * Real.log (p : ℝ) := by
            calc Real.log (n : ℝ) ≤ Real.log ((p : ℝ) ^ 2) :=
                  Real.log_le_log hn_pos (by exact_mod_cast hn_lt_p2.le)
              _ = 2 * Real.log (p : ℝ) := by rw [Real.log_pow]; norm_num
          linarith
      _ ≤ ∑ p ∈ primesUpTo n, Real.log (p : ℝ) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          intro p hp _
          exact Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hp).2.one_lt.le)
      _ ≤ (n : ℝ) * Real.log 4 := theta_le n
  have hhigh' : (((primesUpTo n).filter (fun p => ¬ (p ≤ r))).card : ℝ) ≤
      2 * Real.log 4 * (n : ℝ) / Real.log (n : ℝ) := by
    rw [le_div_iff₀ hlog_pos]; linarith
  have hr_log : (r : ℝ) * Real.log (n : ℝ) ≤ 0.2 * (n : ℝ) := by
    set s := Nat.sqrt r
    have hs_ge : 32 ≤ s := by
      have hr_ge : 1024 ≤ r := by rw [Nat.le_sqrt]; omega
      rw [Nat.le_sqrt]; omega
    have hs2_le_r : s ^ 2 ≤ r := by have := Nat.sqrt_le r; nlinarith
    have hr2_le_n : r ^ 2 ≤ n := by have := Nat.sqrt_le n; nlinarith
    have hlog_bd : Real.log (n : ℝ) ≤ 4 * ((s + 1 : ℕ) : ℝ) := log_le_four_fourth_root n (by omega)
    have hr_s : (r : ℝ) * (4 * ((s + 1 : ℕ) : ℝ)) ≤ 0.2 * (n : ℝ) := by
      have hnat : 20 * (r * (s + 1)) ≤ n := by
        have h1 : 20 * (s + 1) ≤ r := by
          have : 20 * (s + 1) ≤ s ^ 2 := by nlinarith
          exact le_trans this hs2_le_r
        calc 20 * (r * (s + 1)) = r * (20 * (s + 1)) := by ring
          _ ≤ r * r := Nat.mul_le_mul_left r h1
          _ = r ^ 2 := (sq r).symm
          _ ≤ n := hr2_le_n
      have hreal : (20 : ℝ) * ((r : ℝ) * ((s + 1 : ℕ) : ℝ)) ≤ (n : ℝ) := by exact_mod_cast hnat
      linarith
    have h1 := mul_le_mul_of_nonneg_left hlog_bd (Nat.cast_nonneg r)
    linarith
  have hr_le : (r : ℝ) ≤ 0.2 * (n : ℝ) / Real.log (n : ℝ) := by
    rw [le_div_iff₀ hlog_pos]; exact hr_log
  have hcast : ((primesUpTo n).card : ℝ) =
      (((primesUpTo n).filter (fun p => p ≤ r)).card : ℝ) +
      (((primesUpTo n).filter (fun p => ¬ (p ≤ r))).card : ℝ) := by
    exact_mod_cast hsplit
  have hcoeff : 0.2 + 2 * Real.log 4 ≤ 3 := by linarith [log_four_bounds.2]
  calc ((primesUpTo n).card : ℝ)
    _ ≤ (r : ℝ) + 2 * Real.log 4 * (n : ℝ) / Real.log (n : ℝ) := by linarith
    _ ≤ 0.2 * (n : ℝ) / Real.log (n : ℝ) + 2 * Real.log 4 * (n : ℝ) / Real.log (n : ℝ) := by linarith
    _ = (0.2 + 2 * Real.log 4) * (n : ℝ) / Real.log (n : ℝ) := by ring
    _ ≤ 3 * (n : ℝ) / Real.log (n : ℝ) := by
        apply div_le_div_of_nonneg_right _ hlog_pos.le
        exact mul_le_mul_of_nonneg_right hcoeff hn_pos.le

private lemma pi_lower (n : ℕ) (hn : 2 ^ 20 ≤ n) :
    0.6 * (n : ℝ) / Real.log (n : ℝ) ≤ ((primesUpTo n).card : ℝ) := by
  set m := n / 2
  have hm4 : 4 ≤ m := by omega
  have h2m_le : 2 * m ≤ n := by omega
  have hcb_pos : 0 < m.centralBinom := Nat.centralBinom_pos m
  have h4m : 4 ^ m < m * m.centralBinom := Nat.four_pow_lt_mul_centralBinom m hm4
  have hcb_le : m.centralBinom ≤ n ^ (primesUpTo n).card := by
    have hsub : m.centralBinom.primeFactors ⊆ primesUpTo n := by
      intro p hp
      rw [Nat.mem_primeFactors] at hp
      simp only [primesUpTo, Finset.mem_filter, Finset.mem_range]
      refine ⟨?_, hp.1⟩
      have hdvd_fac : p ∣ (2 * m).factorial := by
        have hch := Nat.choose_mul_factorial_mul_factorial (show m ≤ 2 * m by omega)
        have hcb_dvd : m.centralBinom ∣ (2 * m).factorial := ⟨m.factorial * (2 * m - m).factorial, by
          unfold Nat.centralBinom; linarith⟩
        exact dvd_trans hp.2.1 hcb_dvd
      have hple : p ≤ 2 * m := (hp.1.dvd_factorial).mp hdvd_fac
      omega
    calc m.centralBinom
      _ = ∏ p ∈ m.centralBinom.primeFactors, p ^ (m.centralBinom.factorization p) :=
          eq_prod_primeFactors_pow hcb_pos.ne'
      _ ≤ ∏ _p ∈ m.centralBinom.primeFactors, n := by
          apply Finset.prod_le_prod'
          intro p _
          unfold Nat.centralBinom
          exact le_trans (Nat.pow_factorization_choose_le (by omega)) h2m_le
      _ = n ^ m.centralBinom.primeFactors.card := by rw [Finset.prod_const]
      _ ≤ n ^ (primesUpTo n).card := Nat.pow_le_pow_right (by omega) (Finset.card_le_card hsub)
  have hkey_nat : 4 ^ m ≤ m * n ^ (primesUpTo n).card :=
    le_trans h4m.le (Nat.mul_le_mul_left m hcb_le)
  have hkey_real : (4 : ℝ) ^ m ≤ (m : ℝ) * (n : ℝ) ^ (primesUpTo n).card := by
    exact_mod_cast hkey_nat
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hlog_ineq : (m : ℝ) * Real.log 4 ≤ Real.log (m : ℝ) + ((primesUpTo n).card : ℝ) * Real.log (n : ℝ) := by
    have h := Real.log_le_log (by positivity : (0 : ℝ) < (4 : ℝ) ^ m) hkey_real
    rw [Real.log_pow, Real.log_mul hm_pos.ne' (pow_pos hn_pos _).ne', Real.log_pow] at h
    exact h
  have hlog_m : Real.log (m : ℝ) ≤ 0.01 * (n : ℝ) := by
    have h1 := log_le_four_fourth_root m (by omega)
    set s := Nat.sqrt (Nat.sqrt m)
    have hs4 : s ^ 4 ≤ m := by
      have ha : s ^ 2 ≤ Nat.sqrt m := by have := Nat.sqrt_le (Nat.sqrt m); nlinarith
      have hb : (Nat.sqrt m) ^ 2 ≤ m := by have := Nat.sqrt_le m; nlinarith
      calc s ^ 4 = (s ^ 2) ^ 2 := by ring
        _ ≤ (Nat.sqrt m) ^ 2 := Nat.pow_le_pow_left ha 2
        _ ≤ m := hb
    have hs_ge : 20 ≤ s := by
      have : 400 ≤ Nat.sqrt m := by rw [Nat.le_sqrt]; omega
      rw [Nat.le_sqrt]; omega
    have hnat : 400 * (s + 1) ≤ n := by
      have hsq : 400 ≤ s ^ 2 := by nlinarith
      have hmul1 : s + 1 ≤ s ^ 2 := by nlinarith
      have : 400 * (s + 1) ≤ s ^ 4 := by
        calc 400 * (s + 1) ≤ s ^ 2 * s ^ 2 := Nat.mul_le_mul hsq hmul1
          _ = s ^ 4 := by ring
      omega
    have hreal : (400 : ℝ) * ((s + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnat
    linarith
  have hm_ge : 0.49 * (n : ℝ) ≤ (m : ℝ) := by
    have : 49 * n ≤ 100 * m := by omega
    have hreal : (49 : ℝ) * (n : ℝ) ≤ 100 * (m : ℝ) := by exact_mod_cast this
    linarith
  rw [div_le_iff₀ hlog_pos]
  nlinarith [log_four_bounds.1]

private lemma primeFactors_lcm_eq {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (Nat.lcm a b).primeFactors = a.primeFactors ∪ b.primeFactors := by
  ext p
  simp only [Finset.mem_union, Nat.mem_primeFactors, Nat.lcm_ne_zero ha hb, ha, hb,
    ne_eq, not_false_eq_true, and_true]
  constructor
  · rintro ⟨hp, hdvd⟩
    have hmul : p ∣ a * b := by
      rw [← Nat.gcd_mul_lcm a b]; exact dvd_mul_of_dvd_right hdvd _
    rcases hp.dvd_mul.mp hmul with h | h
    · exact Or.inl ⟨hp, h⟩
    · exact Or.inr ⟨hp, h⟩
  · rintro (⟨hp, h⟩ | ⟨hp, h⟩)
    · exact ⟨hp, dvd_trans h (Nat.dvd_lcm_left a b)⟩
    · exact ⟨hp, dvd_trans h (Nat.dvd_lcm_right a b)⟩

private lemma squarefree_lcm {a b : ℕ} (ha : Squarefree a) (hb : Squarefree b) :
    Squarefree (Nat.lcm a b) := by
  rw [Nat.squarefree_iff_prime_squarefree]
  intro p hp hpp
  have ha0 : a ≠ 0 := ha.ne_zero
  have hb0 : b ≠ 0 := hb.ne_zero
  have hlcm_ne : Nat.lcm a b ≠ 0 := Nat.lcm_ne_zero ha0 hb0
  have hfac : 2 ≤ (Nat.lcm a b).factorization p := by
    have := (Nat.factorization_le_iff_dvd (pow_ne_zero 2 hp.ne_zero) hlcm_ne).mpr (by simpa [sq] using hpp)
    simpa [hp.factorization_pow] using this p
  have hfac_lcm : (Nat.lcm a b).factorization p = max (a.factorization p) (b.factorization p) := by
    have h1 := Nat.factorization_lcm ha0 hb0
    exact congrFun (congrArg DFunLike.coe h1) p
  rw [hfac_lcm] at hfac
  rcases le_max_iff.mp hfac with ha2 | hb2
  · have : p * p ∣ a := by
      rw [← sq, ← Nat.factorization_le_iff_dvd (pow_ne_zero 2 hp.ne_zero) ha0]
      intro q
      by_cases hqp : q = p
      · subst hqp; simpa [hp.factorization_pow] using ha2
      · simp [hp.factorization_pow, hqp]
    exact hp.not_isUnit (ha p this)
  · have : p * p ∣ b := by
      rw [← sq, ← Nat.factorization_le_iff_dvd (pow_ne_zero 2 hp.ne_zero) hb0]
      intro q
      by_cases hqp : q = p
      · subst hqp; simpa [hp.factorization_pow] using hb2
      · simp [hp.factorization_pow, hqp]
    exact hp.not_isUnit (hb p this)

private lemma sum_divisors_of_prime_prod (S : Finset ℕ) (hS : ∀ q ∈ S, q.Prime)
    (F : ℕ → ℝ) (hF1 : F 1 = 1)
    (hFmul : ∀ a b, a ≠ 0 → b ≠ 0 → a.Coprime b → F (a * b) = F a * F b) :
    ∑ k ∈ (∏ q ∈ S, q).divisors, F k = ∏ q ∈ S, (1 + F q) := by
  induction S using Finset.induction_on with
  | empty => simp [hF1]
  | insert p s hps ih =>
    have hp : p.Prime := hS p (Finset.mem_insert_self p s)
    have hs : ∀ q ∈ s, q.Prime := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    set m := ∏ q ∈ s, q
    have hcop : p.Coprime m := by
      refine (hp.coprime_iff_not_dvd).mpr fun hdvd => ?_
      rcases (hp.prime.dvd_finsetProd_iff _).mp hdvd with ⟨q, hqs, hpq⟩
      exact hps ((Nat.prime_dvd_prime_iff_eq hp (hs q hqs)).mp hpq ▸ hqs)
    have hdiv_eq : (p * m).divisors = m.divisors ∪ m.divisors.image (fun k => p * k) := by
      ext d
      rw [Nat.divisors_mul, Finset.mem_mul, Finset.mem_union, Finset.mem_image]
      constructor
      · rintro ⟨a, ha, b, hb, rfl⟩
        rw [Nat.mem_divisors] at ha
        rcases (Nat.dvd_prime hp).mp ha.1 with rfl | rfl
        · left; simpa using hb
        · right; exact ⟨b, hb, rfl⟩
      · rintro (hd | ⟨k, hk, rfl⟩)
        · exact ⟨1, Nat.one_mem_divisors.mpr hp.ne_zero, d, hd, one_mul d⟩
        · exact ⟨p, Nat.mem_divisors.mpr ⟨dvd_rfl, hp.ne_zero⟩, k, hk, rfl⟩
    have hdisj : Disjoint m.divisors (m.divisors.image (fun k => p * k)) := by
      rw [Finset.disjoint_left]
      intro d hdm hdim
      rcases Finset.mem_image.mp hdim with ⟨k, _, rfl⟩
      have hpm : p ∣ m := dvd_trans (dvd_mul_right p k) (Nat.dvd_of_mem_divisors hdm)
      exact hp.not_dvd_one (hcop.dvd_of_dvd_mul_left (by simpa using hpm))
    rw [Finset.prod_insert hps, Finset.prod_insert hps, hdiv_eq, Finset.sum_union hdisj]
    have himg : ∑ k ∈ m.divisors.image (fun k => p * k), F k = F p * ∑ k ∈ m.divisors, F k := by
      rw [Finset.sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hp.pos h)]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro k hk
      have hk0 : k ≠ 0 := (Nat.pos_of_mem_divisors hk).ne'
      have hcopk : p.Coprime k := hcop.coprime_dvd_right (Nat.dvd_of_mem_divisors hk)
      exact hFmul p k hp.ne_zero hk0 hcopk
    rw [himg, ih hs]; ring

private lemma sum_divisors_of_squarefree {d : ℕ} (hd : Squarefree d)
    (F : ℕ → ℝ) (hF1 : F 1 = 1)
    (hFmul : ∀ a b, a ≠ 0 → b ≠ 0 → a.Coprime b → F (a * b) = F a * F b) :
    ∑ k ∈ d.divisors, F k = ∏ q ∈ d.primeFactors, (1 + F q) := by
  have hprod := Nat.prod_primeFactors_of_squarefree hd
  conv_lhs => rw [← hprod]
  exact sum_divisors_of_prime_prod d.primeFactors
    (fun q hq => Nat.prime_of_mem_primeFactors hq) F hF1 hFmul

private def muSq (d : ℕ) : ℝ := (-1 : ℝ) ^ d.primeFactors.card

private lemma muSq_one : muSq 1 = 1 := by simp [muSq]

private lemma muSq_sq (d : ℕ) : (muSq d) ^ 2 = 1 := by
  unfold muSq
  rw [← pow_mul, mul_comm _ 2, pow_mul]
  norm_num

private lemma muSq_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hcop : a.Coprime b) :
    muSq (a * b) = muSq a * muSq b := by
  simp only [muSq, Nat.primeFactors_mul ha hb]
  have hdisj : Disjoint a.primeFactors b.primeFactors := by
    rw [Finset.disjoint_left]
    intro p hpa hpb
    have hp := Nat.prime_of_mem_primeFactors hpa
    exact hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hpa) (Nat.dvd_of_mem_primeFactors hpb))
  rw [Finset.card_union_of_disjoint hdisj, pow_add]

private lemma sum_divisors_muSq {m : ℕ} (hm : Squarefree m) :
    ∑ k ∈ m.divisors, muSq k = if m = 1 then 1 else 0 := by
  rw [sum_divisors_of_squarefree hm muSq muSq_one (fun _ _ ha hb hc => muSq_mul ha hb hc)]
  by_cases hm1 : m = 1
  · subst hm1; simp
  · rw [if_neg hm1]
    have hne : m.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr (by
      have := hm.ne_zero; omega)
    rcases hne with ⟨q, hq⟩
    apply Finset.prod_eq_zero hq
    have hqp := Nat.prime_of_mem_primeFactors hq
    simp [muSq, hqp.primeFactors]

private lemma div_totient_eq_prod {n : ℕ} (hn : n ≠ 0) :
    (n : ℝ) / (n.totient : ℝ) = ∏ q ∈ n.primeFactors, (q : ℝ) / ((q : ℝ) - 1) := by
  have h1 : (n : ℝ) = ∏ q ∈ n.primeFactors, (q : ℝ) ^ (n.factorization q) := by
    simp_rw [← Nat.cast_pow]; rw [← Nat.cast_prod]; exact_mod_cast eq_prod_primeFactors_pow hn
  have h2 : (n.totient : ℝ) =
      ∏ q ∈ n.primeFactors, ((q : ℝ) ^ (n.factorization q - 1) * ((q : ℝ) - 1)) := by
    have hnat : n.totient = ∏ q ∈ n.primeFactors, (q ^ (n.factorization q - 1) * (q - 1)) := by
      rw [Nat.totient_eq_prod_factorization hn]
      change ∏ q ∈ n.factorization.support, q ^ (n.factorization q - 1) * (q - 1) = _
      rw [Nat.support_factorization]
    rw [hnat, Nat.cast_prod]
    apply Finset.prod_congr rfl; intro q hq
    have hq1 : 1 ≤ q := (Nat.prime_of_mem_primeFactors hq).pos
    push_cast [Nat.cast_sub hq1]; rfl
  rw [h1, h2, ← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl; intro q hq
  have hqp := Nat.prime_of_mem_primeFactors hq
  have hk : 1 ≤ n.factorization q :=
    Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Nat.support_factorization n ▸ hq))
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hqp.pos
  have hpow : (q : ℝ) ^ (n.factorization q) = (q : ℝ) ^ (n.factorization q - 1) * (q : ℝ) := by
    rw [← pow_succ, Nat.sub_add_cancel hk]
  rw [hpow, mul_div_mul_left _ _ (pow_pos hq_pos _).ne']

private def rho (h d : ℕ) : ℕ :=
  ∏ q ∈ d.primeFactors, if q ∣ h then 1 else 2

private noncomputable def gFn (h d : ℕ) : ℝ := (rho h d : ℝ) / (d : ℝ)

private noncomputable def hFn (h d : ℕ) : ℝ :=
  ∏ q ∈ d.primeFactors, ((q : ℝ) - (if q ∣ h then 1 else 2)) / (if q ∣ h then 1 else 2)

private def SqFree (z : ℕ) : Finset ℕ := (Finset.Icc 1 z).filter Squarefree

private lemma rho_one (h : ℕ) : rho h 1 = 1 := by simp [rho]

private lemma rho_pos (h d : ℕ) : 0 < rho h d := by
  unfold rho
  apply Finset.prod_pos; intro q _; split_ifs <;> norm_num

private lemma rho_lcm_mul_gcd {h a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    rho h (Nat.lcm a b) * rho h (Nat.gcd a b) = rho h a * rho h b := by
  unfold rho
  rw [primeFactors_lcm_eq ha hb, Nat.primeFactors_gcd ha hb]
  exact Finset.prod_union_inter

private lemma rho_le_card_divisors {h d : ℕ} (hd : Squarefree d) :
    rho h d ≤ d.divisors.card := by
  rw [Nat.card_divisors hd.ne_zero]
  unfold rho
  apply Finset.prod_le_prod'
  intro q hq
  have h1 : 1 ≤ d.factorization q :=
    Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Nat.support_factorization d ▸ hq))
  split_ifs <;> omega

private lemma rho_lcm_le_mul {h a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    rho h (Nat.lcm a b) ≤ rho h a * rho h b := by
  have h1 := rho_lcm_mul_gcd (h := h) ha hb
  have h2 := rho_pos h (Nat.gcd a b)
  nlinarith

private lemma hFn_one (h : ℕ) : hFn h 1 = 1 := by simp [hFn]

private lemma hFn_prime {h q : ℕ} (hq : q.Prime) :
    hFn h q = ((q : ℝ) - (if q ∣ h then 1 else 2)) / (if q ∣ h then 1 else 2) := by
  simp [hFn, hq.primeFactors]

private lemma hFn_pos {h : ℕ} (hEven : Even h) (d : ℕ) : 0 < hFn h d := by
  unfold hFn
  apply Finset.prod_pos; intro q hq
  have hqp := Nat.prime_of_mem_primeFactors hq
  have h2h : 2 ∣ h := even_iff_two_dvd.mp hEven
  split_ifs with hqh
  · have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hqp.two_le
    linarith
  · have hq3 : 3 ≤ q := by
      have hne2 : q ≠ 2 := fun h2 => hqh (h2 ▸ h2h)
      have := hqp.two_le; omega
    have : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq3
    linarith

private lemma hFn_mul_coprime {h a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hcop : a.Coprime b) :
    hFn h (a * b) = hFn h a * hFn h b := by
  unfold hFn
  rw [Nat.primeFactors_mul ha hb, Finset.prod_union]
  rw [Finset.disjoint_left]
  intro p hpa hpb
  have hp := Nat.prime_of_mem_primeFactors hpa
  exact hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hpa)
    (Nat.dvd_of_mem_primeFactors hpb))

private lemma gFn_one (h : ℕ) : gFn h 1 = 1 := by simp [gFn, rho_one]

private lemma gFn_pos {h d : ℕ} (hd : d ≠ 0) : 0 < gFn h d := by
  unfold gFn
  exact div_pos (Nat.cast_pos.mpr (rho_pos h d)) (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd))

private lemma gFn_lcm_eq {h a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    gFn h (Nat.lcm a b) = gFn h a * gFn h b / gFn h (Nat.gcd a b) := by
  unfold gFn
  have hrho : (rho h (Nat.lcm a b) : ℝ) * (rho h (Nat.gcd a b) : ℝ) =
      (rho h a : ℝ) * (rho h b : ℝ) := by exact_mod_cast rho_lcm_mul_gcd ha hb
  have hmul : (Nat.gcd a b : ℝ) * (Nat.lcm a b : ℝ) = (a : ℝ) * (b : ℝ) := by
    exact_mod_cast Nat.gcd_mul_lcm a b
  have haR : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ha
  have hbR : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb
  have hgR : (Nat.gcd a b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.gcd_ne_zero_left ha)
  have hlR : (Nat.lcm a b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.lcm_ne_zero ha hb)
  have hrg : (rho h (Nat.gcd a b) : ℝ) ≠ 0 := (Nat.cast_pos.mpr (rho_pos h _)).ne'
  field_simp
  linear_combination (a : ℝ) * (b : ℝ) * hrho - (rho h a : ℝ) * (rho h b : ℝ) * hmul

private lemma inv_gFn_eq_sum_hFn {h d : ℕ} (hd : Squarefree d) :
    1 / gFn h d = ∑ r ∈ d.divisors, hFn h r := by
  rw [sum_divisors_of_squarefree hd (hFn h) (hFn_one h)
    (fun _ _ ha hb hc => hFn_mul_coprime ha hb hc)]
  conv_lhs => unfold gFn rho
  rw [one_div, inv_div]
  have hd_prod : (d : ℝ) = ∏ q ∈ d.primeFactors, (q : ℝ) := by
    rw [← Nat.cast_prod]; exact_mod_cast (Nat.prod_primeFactors_of_squarefree hd).symm
  rw [hd_prod, Nat.cast_prod, ← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl; intro q hq
  have hqp := Nat.prime_of_mem_primeFactors hq
  rw [hFn_prime hqp]
  split_ifs
  · simp
  · simp; ring

private lemma inv_gFn_hFn_eq_sum_inv_hFn {h : ℕ} (hEven : Even h) {d : ℕ} (hd : Squarefree d) :
    1 / (gFn h d * hFn h d) = ∑ k ∈ d.divisors, 1 / hFn h k := by
  have hmul : ∀ a b, a ≠ 0 → b ≠ 0 → a.Coprime b →
      1 / hFn h (a * b) = (1 / hFn h a) * (1 / hFn h b) := by
    intro a b ha hb hc; rw [hFn_mul_coprime ha hb hc]; ring
  rw [sum_divisors_of_squarefree hd (fun k => 1 / hFn h k) (by simp [hFn_one]) hmul]
  conv_lhs => unfold gFn rho hFn
  have hd_prod : (d : ℝ) = ∏ q ∈ d.primeFactors, (q : ℝ) := by
    rw [← Nat.cast_prod]; exact_mod_cast (Nat.prod_primeFactors_of_squarefree hd).symm
  rw [hd_prod, Nat.cast_prod, ← Finset.prod_div_distrib, ← Finset.prod_mul_distrib,
      one_div, ← Finset.prod_inv_distrib]
  apply Finset.prod_congr rfl; intro q hq
  have hqp := Nat.prime_of_mem_primeFactors hq
  rw [hFn_prime hqp]
  have h2h : 2 ∣ h := even_iff_two_dvd.mp hEven
  split_ifs with hqh
  · have hq1 : (q : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hqp.two_le
      linarith
    have hq0 : (q : ℝ) ≠ 0 := (Nat.cast_pos.mpr hqp.pos).ne'
    field_simp; ring
  · have hq3 : 3 ≤ q := by
      have hne2 : q ≠ 2 := fun h2 => hqh (h2 ▸ h2h)
      have := hqp.two_le; omega
    have hq2 : (q : ℝ) - 2 ≠ 0 := by
      have : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq3
      linarith
    have hq0 : (q : ℝ) ≠ 0 := (Nat.cast_pos.mpr hqp.pos).ne'
    field_simp; ring

private lemma zmod_card_quad_solutions_prod (h : ℕ) (S : Finset ℕ) (hS : ∀ q ∈ S, q.Prime) :
    ∀ (D : ℕ) [NeZero D], ∏ q ∈ S, q = D →
      (Finset.univ.filter (fun a : ZMod D => a * (a + (h : ZMod D)) = 0)).card =
        ∏ q ∈ S, if q ∣ h then 1 else 2 := by
  induction S using Finset.induction_on with
  | empty =>
    intro D _ hD
    rw [Finset.prod_empty] at hD ⊢
    subst hD
    have huniv : Finset.univ.filter (fun a : ZMod 1 => a * (a + (h : ZMod 1)) = 0) = {0} := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun _ => Subsingleton.elim a 0, fun _ => Subsingleton.elim _ _⟩
    rw [huniv, Finset.card_singleton]
  | insert p s hps ih =>
    intro D _ hD
    have hp : p.Prime := hS p (Finset.mem_insert_self p s)
    have hs : ∀ q ∈ s, q.Prime := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    set m := ∏ q ∈ s, q
    have hm_pos : 0 < m := Finset.prod_pos fun q hq => (hs q hq).pos
    have : NeZero p := ⟨hp.ne_zero⟩
    have : NeZero m := ⟨hm_pos.ne'⟩
    have hcop : p.Coprime m := by
      refine (hp.coprime_iff_not_dvd).mpr fun hdvd => ?_
      rcases (hp.prime.dvd_finsetProd_iff _).mp hdvd with ⟨q, hqs, hpq⟩
      exact hps ((Nat.prime_dvd_prime_iff_eq hp (hs q hqs)).mp hpq ▸ hqs)
    rw [Finset.prod_insert hps] at hD ⊢
    subst hD
    let e := ZMod.chineseRemainder hcop
    have hmul_card : (Finset.univ.filter (fun a : ZMod (p * m) => a * (a + (h : ZMod (p * m))) = 0)).card =
        (Finset.univ.filter (fun a : ZMod p => a * (a + (h : ZMod p)) = 0)).card *
        (Finset.univ.filter (fun b : ZMod m => b * (b + (h : ZMod m)) = 0)).card := by
      rw [← Finset.card_product]
      apply Finset.card_bij (fun a _ => e a)
      · intro a ha
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product] at ha ⊢
        have hmap : e (a * (a + (h : ZMod (p * m)))) = 0 := by rw [ha, map_zero]
        rw [map_mul, map_add, map_natCast] at hmap
        exact ⟨congrArg Prod.fst hmap, congrArg Prod.snd hmap⟩
      · intro a1 _ a2 _ h1; exact e.injective h1
      · intro x hx
        simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hx
        refine ⟨e.symm x, ?_, e.apply_symm_apply x⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        apply e.injective
        rw [map_mul, map_add, map_natCast, map_zero, e.apply_symm_apply]
        exact Prod.ext hx.1 hx.2
    rw [hmul_card, ih hs m rfl]
    congr 1
    have : Fact p.Prime := ⟨hp⟩
    by_cases hph : p ∣ h
    · rw [if_pos hph]
      have hh0 : (h : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff h p).mpr hph
      have hset : Finset.univ.filter (fun a : ZMod p => a * (a + (h : ZMod p)) = 0) = {0} := by
        ext a; simp [hh0]
      rw [hset, Finset.card_singleton]
    · rw [if_neg hph]
      have hhne : (h : ZMod p) ≠ 0 := mt (ZMod.natCast_eq_zero_iff h p).mp hph
      have hne : (0 : ZMod p) ≠ -(h : ZMod p) := fun h0 => hhne (neg_eq_zero.mp h0.symm)
      have hset : Finset.univ.filter (fun a : ZMod p => a * (a + (h : ZMod p)) = 0) =
          {0, -(h : ZMod p)} := by
        ext a
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, mul_eq_zero, add_eq_zero_iff_eq_neg]
      rw [hset, Finset.card_pair hne]

private lemma zmod_card_quad_solutions {h D : ℕ} (hD : Squarefree D) [NeZero D] :
    (Finset.univ.filter (fun a : ZMod D => a * (a + (h : ZMod D)) = 0)).card = rho h D :=
  zmod_card_quad_solutions_prod h D.primeFactors
    (fun _q hq => Nat.prime_of_mem_primeFactors hq) D (Nat.prod_primeFactors_of_squarefree hD)

private lemma crt_decomp_solutions (h D x : ℕ) [NeZero D] :
    ((Finset.Icc 1 x).filter (fun n : ℕ => D ∣ n * (n + h))).card =
      ∑ r ∈ Finset.univ.filter (fun a : ZMod D => a * (a + (h : ZMod D)) = 0),
        ((Finset.Icc 1 x).filter (fun n : ℕ => (n : ZMod D) = r)).card := by
  set R : Finset (ZMod D) := Finset.univ.filter (fun a : ZMod D => a * (a + (h : ZMod D)) = 0)
  have hdisj : (R : Set (ZMod D)).PairwiseDisjoint
      (fun r => (Finset.Icc 1 x).filter (fun n : ℕ => (n : ZMod D) = r)) := by
    intro r1 _ r2 _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro n h1 h2
    simp only [Finset.mem_filter] at h1 h2
    exact hne (h1.2.symm.trans h2.2)
  rw [← Finset.card_biUnion hdisj]
  congr 1
  ext n
  simp only [Finset.mem_filter, Finset.mem_biUnion, R, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hn, hdvd⟩
    refine ⟨(n : ZMod D), ?_, hn, rfl⟩
    have h0 : ((n * (n + h) : ℕ) : ZMod D) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
    simpa [Nat.cast_mul, Nat.cast_add] using h0
  · rintro ⟨r, hr, hn, rfl⟩
    refine ⟨hn, (ZMod.natCast_eq_zero_iff _ _).mp ?_⟩
    simpa [Nat.cast_mul, Nat.cast_add] using hr

private lemma crt_count_solutions_bounds (h D x : ℕ) (hD : Squarefree D) :
    (x : ℝ) * gFn h D - (rho h D : ℝ) ≤
      (((Finset.Icc 1 x).filter (fun n : ℕ => D ∣ n * (n + h))).card : ℝ) ∧
    (((Finset.Icc 1 x).filter (fun n : ℕ => D ∣ n * (n + h))).card : ℝ) ≤
      (x : ℝ) * gFn h D + (rho h D : ℝ) := by
  have hD_pos : 0 < D := Nat.pos_of_ne_zero hD.ne_zero
  have : NeZero D := ⟨hD.ne_zero⟩
  set R : Finset (ZMod D) := Finset.univ.filter (fun a : ZMod D => a * (a + (h : ZMod D)) = 0)
  have hR_card : R.card = rho h D := zmod_card_quad_solutions hD
  have hdecomp := crt_decomp_solutions h D x
  constructor
  · -- Lower bound
    have hfib_low : ∀ r : ZMod D,
        x / D ≤ ((Finset.Icc 1 x).filter (fun n : ℕ => (n : ZMod D) = r)).card := by
      intro r
      let b0 : ℕ := if r.val = 0 then D else r.val
      have hb0_pos : 1 ≤ b0 := by
        dsimp only [b0]; split_ifs with h0; exact hD_pos; omega
      have hb0_le : b0 ≤ D := by
        dsimp only [b0]; split_ifs with h0; exact le_rfl; exact le_of_lt (ZMod.val_lt r)
      have hb0_cast : (b0 : ZMod D) = r := by
        dsimp only [b0]; split_ifs with h0
        · rw [ZMod.natCast_self]; exact ((ZMod.val_eq_zero r).mp h0).symm
        · exact ZMod.natCast_zmod_val r
      let g : ℕ → ℕ := fun q => q * D + b0
      have hinj : Set.InjOn g (Finset.range (x / D) : Set ℕ) := by
        intro q1 _ q2 _ heq; dsimp only [g] at heq
        exact Nat.eq_of_mul_eq_mul_right hD_pos (by omega)
      have hsub : (Finset.range (x / D)).image g ⊆ (Finset.Icc 1 x).filter (fun n : ℕ => (n : ZMod D) = r) := by
        intro n hn
        rcases Finset.mem_image.mp hn with ⟨q, hq, rfl⟩
        rw [Finset.mem_range] at hq
        simp only [Finset.mem_filter, Finset.mem_Icc, g]
        refine ⟨⟨by omega, ?_⟩, ?_⟩
        · have : (q + 1) * D ≤ (x / D) * D := Nat.mul_le_mul_right D hq
          have := Nat.div_mul_le_self x D
          nlinarith
        · rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, zero_add, hb0_cast]
      calc x / D = (Finset.range (x / D)).card := (Finset.card_range _).symm
        _ = ((Finset.range (x / D)).image g).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ ((Finset.Icc 1 x).filter (fun n : ℕ => (n : ZMod D) = r)).card := Finset.card_le_card hsub
    have hnat_ge : rho h D * (x / D) ≤ ((Finset.Icc 1 x).filter (fun n : ℕ => D ∣ n * (n + h))).card := by
      rw [hdecomp]
      calc rho h D * (x / D) = R.card * (x / D) := by rw [hR_card]
        _ = ∑ _r ∈ R, (x / D) := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ r ∈ R, ((Finset.Icc 1 x).filter (fun n : ℕ => (n : ZMod D) = r)).card :=
            Finset.sum_le_sum fun r _ => hfib_low r
    have hcast : (rho h D : ℝ) * ((x / D : ℕ) : ℝ) ≤
        (((Finset.Icc 1 x).filter (fun n : ℕ => D ∣ n * (n + h))).card : ℝ) := by exact_mod_cast hnat_ge
    have hfl : (x : ℝ) / (D : ℝ) - 1 ≤ ((x / D : ℕ) : ℝ) := by
      have h1 : x < (x / D + 1) * D := by
        have := Nat.div_add_mod x D; have := Nat.mod_lt x hD_pos; nlinarith
      have h1R : (x : ℝ) < (((x / D : ℕ) : ℝ) + 1) * (D : ℝ) := by exact_mod_cast h1
      rw [sub_le_iff_le_add, div_le_iff₀ (Nat.cast_pos.mpr hD_pos)]; linarith
    have hmul := mul_le_mul_of_nonneg_left hfl (Nat.cast_nonneg (rho h D))
    have hrew : (rho h D : ℝ) * ((x : ℝ) / (D : ℝ) - 1) = (x : ℝ) * gFn h D - (rho h D : ℝ) := by
      unfold gFn; ring
    linarith
  · -- Upper bound
    have hfib_upp : ∀ r : ZMod D,
        ((Finset.Icc 1 x).filter (fun n : ℕ => (n : ZMod D) = r)).card ≤ x / D + 1 := by
      intro r
      set F : Finset ℕ := (Finset.Icc 1 x).filter (fun n : ℕ => (n : ZMod D) = r)
      have hinj : Set.InjOn (fun n => (n - 1) / D) (F : Set ℕ) := by
        intro a ha b hb hq
        dsimp only at hq
        simp only [Finset.mem_coe, F, Finset.mem_filter, Finset.mem_Icc] at ha hb
        have h1 : (a - 1) % D = (b - 1) % D := by
          have ha1 : a = (a - 1) + 1 := (Nat.sub_add_cancel ha.1.1).symm
          have hb1 : b = (b - 1) + 1 := (Nat.sub_add_cancel hb.1.1).symm
          have hca : ((a - 1 : ℕ) : ZMod D) = ((b - 1 : ℕ) : ZMod D) := by
            have : ((a - 1 : ℕ) : ZMod D) + 1 = ((b - 1 : ℕ) : ZMod D) + 1 := by
              have := ha.2.trans hb.2.symm
              rw [ha1, hb1] at this; simpa [Nat.cast_add] using this
            exact add_right_cancel this
          exact (ZMod.natCast_eq_natCast_iff' (a - 1) (b - 1) D).mp hca
        have e1 := Nat.div_add_mod (a - 1) D
        have e2 := Nat.div_add_mod (b - 1) D
        have hmul : D * ((a - 1) / D) = D * ((b - 1) / D) := congrArg (D * ·) hq
        have ha1 : 1 ≤ a := ha.1.1
        have hb1 : 1 ≤ b := hb.1.1
        omega
      have hsub : F.image (fun n => (n - 1) / D) ⊆ Finset.range (x / D + 1) := by
        intro k hk
        rcases Finset.mem_image.mp hk with ⟨n, hn, rfl⟩
        simp only [F, Finset.mem_filter, Finset.mem_Icc] at hn
        rw [Finset.mem_range]
        exact Nat.lt_succ_of_le (Nat.div_le_div_right (by omega))
      calc F.card = (F.image (fun n => (n - 1) / D)).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.range (x / D + 1)).card := Finset.card_le_card hsub
        _ = x / D + 1 := Finset.card_range _
    have hnat_le : ((Finset.Icc 1 x).filter (fun n : ℕ => D ∣ n * (n + h))).card ≤
        rho h D * (x / D + 1) := by
      rw [hdecomp]
      calc ∑ r ∈ R, ((Finset.Icc 1 x).filter (fun n : ℕ => (n : ZMod D) = r)).card
        _ ≤ ∑ _r ∈ R, (x / D + 1) := Finset.sum_le_sum fun r _ => hfib_upp r
        _ = R.card * (x / D + 1) := by rw [Finset.sum_const, smul_eq_mul]
        _ = rho h D * (x / D + 1) := by rw [hR_card]
    have hcast : (((Finset.Icc 1 x).filter (fun n : ℕ => D ∣ n * (n + h))).card : ℝ) ≤
        (rho h D : ℝ) * (((x / D : ℕ) : ℝ) + 1) := by exact_mod_cast hnat_le
    have hdiv : ((x / D : ℕ) : ℝ) ≤ (x : ℝ) / (D : ℝ) := by
      rw [le_div_iff₀ (Nat.cast_pos.mpr hD_pos)]
      exact_mod_cast Nat.div_mul_le_self x D
    calc (((Finset.Icc 1 x).filter (fun n : ℕ => D ∣ n * (n + h))).card : ℝ)
      _ ≤ (rho h D : ℝ) * (((x / D : ℕ) : ℝ) + 1) := hcast
      _ ≤ (rho h D : ℝ) * ((x : ℝ) / (D : ℝ) + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
      _ = (x : ℝ) * gFn h D + (rho h D : ℝ) := by unfold gFn; ring

private lemma geom_sum_inv_le (q : ℝ) (hq : 1 < q) (Y : ℕ) :
    ∑ e ∈ Finset.range (Y + 1), (1 / q) ^ e ≤ q / (q - 1) := by
  have hq0 : 0 < q := by linarith
  have h1q : (1 / q) ≠ 1 := by
    intro h; rw [div_eq_one_iff_eq hq0.ne'] at h; linarith
  rw [geom_sum_eq h1q]
  have hpos : 0 < 1 - 1 / q := by rw [sub_pos, div_lt_one hq0]; exact hq
  have hneg : 1 / q - 1 ≠ 0 := by linarith
  have hpow : 0 ≤ (1 / q) ^ (Y + 1) := by positivity
  have hrew : ((1 / q) ^ (Y + 1) - 1) / (1 / q - 1) = (1 - (1 / q) ^ (Y + 1)) / (1 - 1 / q) := by
    rw [div_eq_div_iff hneg hpos.ne']; ring
  rw [hrew]
  calc (1 - (1 / q) ^ (Y + 1)) / (1 - 1 / q)
    _ ≤ 1 / (1 - 1 / q) := div_le_div_of_nonneg_right (by linarith) hpos.le
    _ = q / (q - 1) := by
        rw [div_eq_div_iff hpos.ne' (by linarith : q - 1 ≠ 0)]; field_simp

private lemma arith_geom_sum_le (q : ℝ) (hq : 2 < q) (z : ℕ) :
    ∑ e ∈ Finset.Icc 1 z, ((e : ℝ) + 1) / q ^ e ≤ (2 * q - 1) / (q - 1) ^ 2 := by
  have hq0 : 0 < q := by linarith
  have hq1 : 0 < q - 1 := by linarith
  have hexact : ∀ m : ℕ, ∑ e ∈ Finset.Icc 1 m, ((e : ℝ) + 1) / q ^ e =
      (2 * q - 1) / (q - 1) ^ 2 -
        (((m : ℝ) + 2) * q - ((m : ℝ) + 1)) / (q ^ m * (q - 1) ^ 2) := by
    intro m
    induction m with
    | zero =>
      simp only [show Finset.Icc 1 0 = ∅ by decide, Finset.sum_empty, Nat.cast_zero, pow_zero,
        one_mul]
      ring
    | succ k ih =>
      have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : k + 1 ∉ Finset.Icc 1 k := by simp
      rw [hIcc, Finset.sum_insert hnot, ih]
      have hqk : q ^ k ≠ 0 := (pow_pos hq0 k).ne'
      have hqk1 : q ^ (k + 1) = q ^ k * q := pow_succ q k
      have hq12 : (q - 1) ^ 2 ≠ 0 := (sq_pos_of_pos hq1).ne'
      rw [hqk1]; push_cast
      field_simp
      ring
  rw [hexact z]
  have hrem_nn : 0 ≤ (((z : ℝ) + 2) * q - ((z : ℝ) + 1)) / (q ^ z * (q - 1) ^ 2) := by
    apply div_nonneg
    · nlinarith [Nat.cast_nonneg (α := ℝ) z]
    · positivity
  linarith

private lemma selberg_G_step1 (h Y : ℕ) (hh : 0 < h) (hY : 2 ≤ Y) :
    Real.log (Y : ℝ) ≤
      (∑ k ∈ (Finset.Icc 1 Y).filter (fun k => k.Coprime h), (1 : ℝ) / (k : ℝ)) *
        ((h : ℝ) / (h.totient : ℝ)) := by
  set Ch := (Finset.Icc 1 Y).filter (fun k => k.Coprime h)
  set Sh := ∑ k ∈ Ch, (1 : ℝ) / (k : ℝ)
  set Uh := (Finset.Icc 1 Y).filter (fun u => u.primeFactors ⊆ h.primeFactors)
  have hharm : Real.log (Y : ℝ) ≤ ∑ m ∈ Finset.Icc 1 Y, (1 : ℝ) / (m : ℝ) :=
    harmonic_lower_bound Y (by omega)
  have hfac_prod : ∑ m ∈ Finset.Icc 1 Y, (1 : ℝ) / (m : ℝ) ≤
      Sh * ∑ u ∈ Uh, (1 : ℝ) / (u : ℝ) := by
    let splitU : ℕ → ℕ := fun m =>
      ∏ q ∈ m.primeFactors ∩ h.primeFactors, q ^ (m.factorization q)
    let splitK : ℕ → ℕ := fun m =>
      ∏ q ∈ m.primeFactors \ h.primeFactors, q ^ (m.factorization q)
    have hsplit_eq : ∀ m ∈ Finset.Icc 1 Y, splitK m * splitU m = m := by
      intro m hm
      have hm0 : m ≠ 0 := by rw [Finset.mem_Icc] at hm; omega
      have hdisj : Disjoint (m.primeFactors \ h.primeFactors) (m.primeFactors ∩ h.primeFactors) :=
        Finset.sdiff_disjoint.mono_right Finset.inter_subset_right
      have hunion : (m.primeFactors \ h.primeFactors) ∪ (m.primeFactors ∩ h.primeFactors) =
          m.primeFactors := Finset.sdiff_union_inter _ _
      simp only [splitK, splitU, ← Finset.prod_union hdisj, hunion]
      exact (eq_prod_primeFactors_pow hm0).symm
    have hmem : ∀ m ∈ Finset.Icc 1 Y, (splitK m, splitU m) ∈ Ch ×ˢ Uh := by
      intro m hm
      have hmY : m ≤ Y := (Finset.mem_Icc.mp hm).2
      have hku := hsplit_eq m hm
      have hk_pos : 1 ≤ splitK m := Finset.prod_pos fun q hq =>
        pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hq).1).pos _
      have hu_pos : 1 ≤ splitU m := Finset.prod_pos fun q hq =>
        pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_inter.mp hq).1).pos _
      have hk_le : splitK m ≤ Y := by
        have : splitK m ≤ splitK m * splitU m := Nat.le_mul_of_pos_right _ hu_pos
        omega
      have hu_le : splitU m ≤ Y := by
        have : splitU m ≤ splitK m * splitU m := Nat.le_mul_of_pos_left _ hk_pos
        omega
      have hk_cop : (splitK m).Coprime h := by
        rw [Nat.coprime_iff_gcd_eq_one]
        by_contra hne
        obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hne
        have hpk : p ∣ splitK m := dvd_trans hpdvd (Nat.gcd_dvd_left _ _)
        have hph : p ∣ h := dvd_trans hpdvd (Nat.gcd_dvd_right _ _)
        rcases (hp.prime.dvd_finsetProd_iff _).mp hpk with ⟨q, hq, hpq⟩
        have hqp := Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hq).1
        have hp_eq_q : p = q :=
          (Nat.prime_dvd_prime_iff_eq hp hqp).mp (hp.dvd_of_dvd_pow hpq)
        exact (Finset.mem_sdiff.mp hq).2 (hp_eq_q ▸ Nat.mem_primeFactors.mpr ⟨hp, hph, hh.ne'⟩)
      have hu_pf : (splitU m).primeFactors ⊆ h.primeFactors := by
        intro p hp
        have hpp := Nat.prime_of_mem_primeFactors hp
        have hpdvd := Nat.dvd_of_mem_primeFactors hp
        rcases (hpp.prime.dvd_finsetProd_iff _).mp hpdvd with ⟨q, hq, hpq⟩
        have hqp := Nat.prime_of_mem_primeFactors (Finset.mem_inter.mp hq).1
        have hp_eq_q : p = q :=
          (Nat.prime_dvd_prime_iff_eq hpp hqp).mp (hpp.dvd_of_dvd_pow hpq)
        exact hp_eq_q ▸ (Finset.mem_inter.mp hq).2
      simp only [Finset.mem_product, Ch, Uh, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨⟨hk_pos, hk_le⟩, hk_cop⟩, ⟨⟨hu_pos, hu_le⟩, hu_pf⟩⟩
    have hinj : ∀ m1 ∈ Finset.Icc 1 Y, ∀ m2 ∈ Finset.Icc 1 Y,
        (splitK m1, splitU m1) = (splitK m2, splitU m2) → m1 = m2 := by
      intro m1 hm1 m2 hm2 heq
      rw [Prod.mk.injEq] at heq
      rw [← hsplit_eq m1 hm1, ← hsplit_eq m2 hm2, heq.1, heq.2]
    let Fp : ℕ × ℕ → ℝ := fun p => (1 : ℝ) / ((p.1 : ℝ) * (p.2 : ℝ))
    have hprod_sum : Sh * ∑ u ∈ Uh, (1 : ℝ) / (u : ℝ) = ∑ p ∈ Ch ×ˢ Uh, Fp p := by
      rw [Finset.sum_product]
      simp only [Sh, Fp]
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl; intro k _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro u _; ring
    rw [hprod_sum]
    calc ∑ m ∈ Finset.Icc 1 Y, (1 : ℝ) / (m : ℝ)
      _ = ∑ m ∈ Finset.Icc 1 Y, Fp (splitK m, splitU m) := by
          apply Finset.sum_congr rfl; intro m hm
          dsimp only [Fp]
          conv_lhs => rw [← hsplit_eq m hm]
          push_cast; rfl
      _ = ∑ p ∈ (Finset.Icc 1 Y).image (fun m => (splitK m, splitU m)), Fp p :=
          (Finset.sum_image (f := Fp) hinj).symm
      _ ≤ ∑ p ∈ Ch ×ˢ Uh, Fp p := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro p hp
            rcases Finset.mem_image.mp hp with ⟨m, hm, rfl⟩
            exact hmem m hm
          · intro _ _ _; dsimp only [Fp]; positivity
  have hUh_le : ∑ u ∈ Uh, (1 : ℝ) / (u : ℝ) ≤ (h : ℝ) / (h.totient : ℝ) := by
    rw [div_totient_eq_prod hh.ne']
    let P := h.primeFactors
    let E := P.pi (fun _ => Finset.range (Y + 1))
    let enc : ℕ → ∀ q ∈ P, ℕ := fun u q _ => u.factorization q
    have hu_eq : ∀ u ∈ Uh, u = ∏ q ∈ P, q ^ (u.factorization q) := by
      intro u hu
      simp only [Uh, Finset.mem_filter, Finset.mem_Icc] at hu
      conv_lhs => rw [eq_prod_primeFactors_pow (by omega : u ≠ 0)]
      apply Finset.prod_subset hu.2
      intro q _ hqu
      have : u.factorization q = 0 :=
        Finsupp.notMem_support_iff.mp (Nat.support_factorization u ▸ hqu)
      simp [this]
    have henc_mem : ∀ u ∈ Uh, enc u ∈ E := by
      intro u hu
      simp only [Uh, Finset.mem_filter, Finset.mem_Icc] at hu
      rw [Finset.mem_pi]; intro q hq; rw [Finset.mem_range]
      have hqp := Nat.prime_of_mem_primeFactors hq
      have hpow_le : q ^ (u.factorization q) ≤ u :=
        Nat.le_of_dvd (by omega) (Nat.ordProj_dvd u q)
      have hlt : u.factorization q < 2 ^ (u.factorization q) :=
        Nat.lt_two_pow_self (n := u.factorization q)
      have h2q : 2 ^ (u.factorization q) ≤ q ^ (u.factorization q) :=
        Nat.pow_le_pow_left hqp.two_le _
      have huY : u ≤ Y := hu.1.2
      dsimp only [enc]
      omega
    have henc_val : ∀ u ∈ Uh,
        (1 : ℝ) / (u : ℝ) = ∏ q ∈ P.attach, (1 / (q.1 : ℝ)) ^ (enc u q.1 q.2) := by
      intro u hu
      have hprodR : (u : ℝ) = ∏ q ∈ P.attach, (q.1 : ℝ) ^ (enc u q.1 q.2) := by
        dsimp only [enc]
        rw [Finset.prod_attach P (fun q => (q : ℝ) ^ (u.factorization q))]
        simp_rw [← Nat.cast_pow]; rw [← Nat.cast_prod]
        exact_mod_cast hu_eq u hu
      rw [hprodR, one_div, ← Finset.prod_inv_distrib]
      apply Finset.prod_congr rfl; intro q _
      rw [one_div, inv_pow]
    have henc_inj : ∀ u1 ∈ Uh, ∀ u2 ∈ Uh, enc u1 = enc u2 → u1 = u2 := by
      intro u1 hu1 u2 hu2 heq
      rw [hu_eq u1 hu1, hu_eq u2 hu2]
      apply Finset.prod_congr rfl; intro q hq
      have := congrFun (congrFun heq q) hq
      simp only [enc] at this
      rw [this]
    let Fe : (∀ q ∈ P, ℕ) → ℝ := fun f => ∏ q ∈ P.attach, (1 / (q.1 : ℝ)) ^ (f q.1 q.2)
    calc ∑ u ∈ Uh, (1 : ℝ) / (u : ℝ)
      _ = ∑ u ∈ Uh, Fe (enc u) := Finset.sum_congr rfl henc_val
      _ = ∑ f ∈ Uh.image enc, Fe f := (Finset.sum_image (f := Fe) henc_inj).symm
      _ ≤ ∑ f ∈ E, Fe f := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro f hf
            rcases Finset.mem_image.mp hf with ⟨u, hu, rfl⟩
            exact henc_mem u hu
          · intro _ _ _; dsimp only [Fe]; exact Finset.prod_nonneg (fun _ _ => by positivity)
      _ = ∏ q ∈ P, ∑ e ∈ Finset.range (Y + 1), (1 / (q : ℝ)) ^ e := by
          rw [Finset.prod_sum]
      _ ≤ ∏ q ∈ P, (q : ℝ) / ((q : ℝ) - 1) := by
          apply Finset.prod_le_prod
          · intro _ _; exact Finset.sum_nonneg (fun _ _ => by positivity)
          · intro q hq
            have hq1 : (1 : ℝ) < (q : ℝ) := by
              exact_mod_cast (Nat.prime_of_mem_primeFactors hq).one_lt
            exact geom_sum_inv_le (q : ℝ) hq1 Y
  have hSh_nn : 0 ≤ Sh := Finset.sum_nonneg (fun _ _ => by positivity)
  exact le_trans hharm (le_trans hfac_prod (mul_le_mul_of_nonneg_left hUh_le hSh_nn))

private lemma selberg_G_step2 (h z : ℕ) (hEven : Even h) :
    (∑ k ∈ (Finset.Icc 1 (Nat.sqrt z)).filter (fun k => k.Coprime h), (1 : ℝ) / (k : ℝ)) ^ 2 ≤
      ∑ r ∈ SqFree z, 1 / hFn h r := by
  set Y := Nat.sqrt z
  have hY2_le : Y * Y ≤ z := Nat.sqrt_le z
  set Ch := (Finset.Icc 1 Y).filter (fun k => k.Coprime h)
  set Sh := ∑ k ∈ Ch, (1 : ℝ) / (k : ℝ)
  set Cz := (Finset.Icc 1 z).filter (fun n => n.Coprime h)
  have hSh2_le : Sh ^ 2 ≤ ∑ n ∈ Cz, (n.divisors.card : ℝ) / (n : ℝ) := by
    have hprod_eq : Sh ^ 2 = ∑ p ∈ Ch ×ˢ Ch, (1 : ℝ) / ((p.1 * p.2 : ℕ) : ℝ) := by
      rw [sq, Finset.sum_product]
      simp only [Sh]
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl; intro a _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro b _; push_cast; ring
    rw [hprod_eq]
    have hmaps : ∀ p ∈ Ch ×ˢ Ch, p.1 * p.2 ∈ Cz := by
      intro p hp
      simp only [Finset.mem_product, Ch, Cz, Finset.mem_filter, Finset.mem_Icc] at hp ⊢
      exact ⟨⟨Nat.mul_pos hp.1.1.1 hp.2.1.1, le_trans (Nat.mul_le_mul hp.1.1.2 hp.2.1.2) hY2_le⟩,
        hp.1.2.mul_left hp.2.2⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    apply Finset.sum_le_sum; intro n hn
    have hcongr : ∑ p ∈ (Ch ×ˢ Ch).filter (fun p => p.1 * p.2 = n),
        (1 : ℝ) / ((p.1 * p.2 : ℕ) : ℝ) =
        (((Ch ×ˢ Ch).filter (fun p => p.1 * p.2 = n)).card : ℝ) / (n : ℝ) := by
      rw [Finset.sum_congr rfl (fun p hp => by rw [(Finset.mem_filter.mp hp).2])]
      rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
    rw [hcongr]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
    have hcard : ((Ch ×ˢ Ch).filter (fun p => p.1 * p.2 = n)).card ≤ n.divisors.card := by
      have hinj : Set.InjOn Prod.fst
          (((Ch ×ˢ Ch).filter (fun p => p.1 * p.2 = n) : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
        intro p1 hp1 p2 hp2 hfst
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Ch, Finset.mem_Icc] at hp1 hp2
        ext
        · exact hfst
        · have hmul : p1.1 * p1.2 = p1.1 * p2.2 := by rw [hp1.2, hfst, hp2.2]
          exact Nat.eq_of_mul_eq_mul_left hp1.1.1.1.1 hmul
      have hsub : ((Ch ×ˢ Ch).filter (fun p => p.1 * p.2 = n)).image Prod.fst ⊆ n.divisors := by
        intro d hd
        rcases Finset.mem_image.mp hd with ⟨p, hp, rfl⟩
        simp only [Finset.mem_filter] at hp
        simp only [Cz, Finset.mem_filter, Finset.mem_Icc] at hn
        exact Nat.mem_divisors.mpr ⟨⟨p.2, hp.2.symm⟩, by omega⟩
      calc ((Ch ×ˢ Ch).filter (fun p => p.1 * p.2 = n)).card
        _ = (((Ch ×ˢ Ch).filter (fun p => p.1 * p.2 = n)).image Prod.fst).card :=
            (Finset.card_image_of_injOn hinj).symm
        _ ≤ n.divisors.card := Finset.card_le_card hsub
    exact_mod_cast hcard
  let rad : ℕ → ℕ := fun n => ∏ q ∈ n.primeFactors, q
  set SqCop := (SqFree z).filter (fun r => r.Coprime h)
  have hrad_maps : ∀ n ∈ Cz, rad n ∈ SqCop := by
    intro n hn
    simp only [Cz, SqCop, SqFree, Finset.mem_filter, Finset.mem_Icc] at hn ⊢
    have hrad_pos : 1 ≤ rad n := Finset.prod_pos fun q hq => (Nat.prime_of_mem_primeFactors hq).pos
    have hrad_dvd : rad n ∣ n := rad_dvd_self (by omega)
    have hrad_le : rad n ≤ z := le_trans (Nat.le_of_dvd (by omega) hrad_dvd) hn.1.2
    exact ⟨⟨⟨hrad_pos, hrad_le⟩, rad_squarefree n⟩, hn.2.coprime_dvd_left hrad_dvd⟩
  have hfiber_le : ∀ r ∈ SqCop,
      ∑ n ∈ Cz.filter (fun n => rad n = r), (n.divisors.card : ℝ) / (n : ℝ) ≤ 1 / hFn h r := by
    intro r hr
    simp only [SqCop, SqFree, Finset.mem_filter, Finset.mem_Icc] at hr
    let P := r.primeFactors
    let E := P.pi (fun _ => Finset.Icc 1 z)
    let enc : ℕ → ∀ q ∈ P, ℕ := fun n q _ => n.factorization q
    set F := Cz.filter (fun n => rad n = r)
    have hpf_eq : ∀ n ∈ F, n.primeFactors = P := by
      intro n hn
      simp only [F, Cz, Finset.mem_filter, Finset.mem_Icc] at hn
      have hrad_eq : (∏ q ∈ n.primeFactors, q) = r := hn.2
      rw [← rad_primeFactors_eq n, hrad_eq]
    have henc_mem : ∀ n ∈ F, enc n ∈ E := by
      intro n hn
      have hnF := hn
      simp only [F, Cz, Finset.mem_filter, Finset.mem_Icc] at hnF
      rw [Finset.mem_pi]; intro q hq; rw [Finset.mem_Icc]
      have hqn : q ∈ n.primeFactors := (hpf_eq n hn).symm ▸ hq
      have hqp := Nat.prime_of_mem_primeFactors hqn
      have h1 : 1 ≤ n.factorization q :=
        Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Nat.support_factorization n ▸ hqn))
      have hpow : q ^ (n.factorization q) ≤ n :=
        Nat.le_of_dvd (by omega) (Nat.ordProj_dvd n q)
      have hlt : n.factorization q < 2 ^ (n.factorization q) :=
        Nat.lt_two_pow_self (n := n.factorization q)
      have h2q : 2 ^ (n.factorization q) ≤ q ^ (n.factorization q) :=
        Nat.pow_le_pow_left hqp.two_le _
      have hnz : n ≤ z := hnF.1.1.2
      dsimp only [enc]
      exact ⟨h1, by omega⟩
    have henc_inj : ∀ n1 ∈ F, ∀ n2 ∈ F, enc n1 = enc n2 → n1 = n2 := by
      intro n1 hn1 n2 hn2 heq
      have h10 : n1 ≠ 0 := by simp only [F, Cz, Finset.mem_filter, Finset.mem_Icc] at hn1; omega
      have h20 : n2 ≠ 0 := by simp only [F, Cz, Finset.mem_filter, Finset.mem_Icc] at hn2; omega
      rw [eq_prod_primeFactors_pow h10, eq_prod_primeFactors_pow h20, hpf_eq n1 hn1, hpf_eq n2 hn2]
      apply Finset.prod_congr rfl; intro q hq
      have := congrFun (congrFun heq q) hq
      simp only [enc] at this
      rw [this]
    let Fe : (∀ q ∈ P, ℕ) → ℝ := fun f =>
      ∏ q ∈ P.attach, (((f q.1 q.2 : ℝ) + 1) / (q.1 : ℝ) ^ (f q.1 q.2))
    have henc_val : ∀ n ∈ F, (n.divisors.card : ℝ) / (n : ℝ) = Fe (enc n) := by
      intro n hn
      have hn0 : n ≠ 0 := by simp only [F, Cz, Finset.mem_filter, Finset.mem_Icc] at hn; omega
      have hpf := hpf_eq n hn
      dsimp only [Fe, enc]
      have hnum : (n.divisors.card : ℝ) = ∏ q ∈ P.attach, ((n.factorization q.1 : ℝ) + 1) := by
        rw [Finset.prod_attach P (fun q => ((n.factorization q : ℝ) + 1)), Nat.card_divisors hn0, hpf, Nat.cast_prod]
        apply Finset.prod_congr rfl; intro q _; push_cast; rfl
      have hden : (n : ℝ) = ∏ q ∈ P.attach, (q.1 : ℝ) ^ (n.factorization q.1) := by
        rw [Finset.prod_attach P (fun q => (q : ℝ) ^ (n.factorization q))]
        simp_rw [← Nat.cast_pow]; rw [← Nat.cast_prod]
        have hnat := eq_prod_primeFactors_pow hn0
        rw [hpf] at hnat
        exact_mod_cast hnat
      rw [hnum, hden, ← Finset.prod_div_distrib]
    calc ∑ n ∈ F, (n.divisors.card : ℝ) / (n : ℝ)
      _ = ∑ n ∈ F, Fe (enc n) := Finset.sum_congr rfl henc_val
      _ = ∑ f ∈ F.image enc, Fe f := (Finset.sum_image (f := Fe) henc_inj).symm
      _ ≤ ∑ f ∈ E, Fe f := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro f hf
            rcases Finset.mem_image.mp hf with ⟨n, hn, rfl⟩
            exact henc_mem n hn
          · intro _ _ _; dsimp only [Fe]; exact Finset.prod_nonneg (fun _ _ => by positivity)
      _ = ∏ q ∈ P, ∑ e ∈ Finset.Icc 1 z, ((e : ℝ) + 1) / (q : ℝ) ^ e := by
          rw [Finset.prod_sum]
      _ ≤ ∏ q ∈ P, 2 / ((q : ℝ) - 2) := by
          apply Finset.prod_le_prod
          · intro _ _; exact Finset.sum_nonneg (fun _ _ => by positivity)
          · intro q hq
            have hqp := Nat.prime_of_mem_primeFactors hq
            have hq_not_dvd : ¬ q ∣ h := fun hqh =>
              hqp.not_dvd_one (hr.2.gcd_eq_one ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hq) hqh)
            have hq3 : 3 ≤ q := by
              have h2h := even_iff_two_dvd.mp hEven
              have hne2 : q ≠ 2 := fun h2 => hq_not_dvd (h2 ▸ h2h)
              have := hqp.two_le; omega
            have hqR : (2 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 2 < q)
            have h1 := arith_geom_sum_le (q : ℝ) hqR z
            have h2 : (2 * (q : ℝ) - 1) / ((q : ℝ) - 1) ^ 2 ≤ 2 / ((q : ℝ) - 2) := by
              rw [div_le_div_iff₀ (sq_pos_of_pos (by linarith)) (by linarith)]
              nlinarith
            linarith
      _ = 1 / hFn h r := by
          unfold hFn
          rw [one_div, ← Finset.prod_inv_distrib]
          apply Finset.prod_congr rfl; intro q hq
          have hqp := Nat.prime_of_mem_primeFactors hq
          have hq_not_dvd : ¬ q ∣ h := fun hqh =>
            hqp.not_dvd_one (hr.2.gcd_eq_one ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hq) hqh)
          rw [if_neg hq_not_dvd, inv_div]
  calc Sh ^ 2 ≤ ∑ n ∈ Cz, (n.divisors.card : ℝ) / (n : ℝ) := hSh2_le
    _ = ∑ r ∈ SqCop, ∑ n ∈ Cz.filter (fun n => rad n = r), (n.divisors.card : ℝ) / (n : ℝ) :=
        (Finset.sum_fiberwise_of_maps_to hrad_maps _).symm
    _ ≤ ∑ r ∈ SqCop, 1 / hFn h r := Finset.sum_le_sum hfiber_le
    _ ≤ ∑ r ∈ SqFree z, 1 / hFn h r :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun r _ _ => (div_pos one_pos (hFn_pos hEven r)).le)

private lemma selberg_G_lower_bound (h z : ℕ) (hh : 0 < h) (hEven : Even h) (hz : 4 ≤ z) :
    ((h.totient : ℝ) / (h : ℝ)) ^ 2 * (Real.log ((Nat.sqrt z : ℕ) : ℝ)) ^ 2 ≤
      ∑ r ∈ SqFree z, 1 / hFn h r := by
  set Y := Nat.sqrt z
  have hY2 : 2 ≤ Y := by rw [Nat.le_sqrt]; omega
  set Sh := ∑ k ∈ (Finset.Icc 1 Y).filter (fun k => k.Coprime h), (1 : ℝ) / (k : ℝ)
  have hStep1 := selberg_G_step1 h Y hh hY2
  have hStep2 := selberg_G_step2 h z hEven
  have hht_pos : 0 < (h.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hh)
  have hh_pos : 0 < (h : ℝ) := Nat.cast_pos.mpr hh
  have hlogY_nn : 0 ≤ Real.log (Y : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ Y))
  have hSh_ge : ((h.totient : ℝ) / (h : ℝ)) * Real.log (Y : ℝ) ≤ Sh := by
    have hmul := mul_le_mul_of_nonneg_left hStep1 (div_nonneg hht_pos.le hh_pos.le)
    have hcancel : ((h.totient : ℝ) / (h : ℝ)) * (Sh * ((h : ℝ) / (h.totient : ℝ))) = Sh := by
      field_simp
    linarith [hcancel]
  have hsq : (((h.totient : ℝ) / (h : ℝ)) * Real.log (Y : ℝ)) ^ 2 ≤ Sh ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg (div_nonneg hht_pos.le hh_pos.le) hlogY_nn) hSh_ge 2
  calc ((h.totient : ℝ) / (h : ℝ)) ^ 2 * (Real.log (Y : ℝ)) ^ 2
    _ = (((h.totient : ℝ) / (h : ℝ)) * Real.log (Y : ℝ)) ^ 2 := by ring
    _ ≤ Sh ^ 2 := hsq
    _ ≤ ∑ r ∈ SqFree z, 1 / hFn h r := hStep2

private noncomputable def selbergG (h z : ℕ) : ℝ := ∑ r ∈ SqFree z, 1 / hFn h r

private noncomputable def selbergLam (h z d : ℕ) : ℝ :=
  if d ∈ SqFree z then
    (muSq d / (gFn h d * selbergG h z)) * ∑ r ∈ (SqFree z).filter (fun r => d ∣ r), 1 / hFn h r
  else 0

private lemma selbergG_pos {h z : ℕ} (hEven : Even h) (hz : 1 ≤ z) : 0 < selbergG h z := by
  have h1_mem : 1 ∈ SqFree z := by
    simp only [SqFree, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨le_rfl, hz⟩, squarefree_one⟩
  have h1 : 0 < 1 / hFn h 1 := div_pos one_pos (hFn_pos hEven 1)
  have hle : 1 / hFn h 1 ≤ selbergG h z :=
    Finset.single_le_sum (fun r _ => (div_pos one_pos (hFn_pos hEven r)).le) h1_mem
  linarith

private lemma selbergLam_one {h z : ℕ} (hEven : Even h) (hz : 1 ≤ z) : selbergLam h z 1 = 1 := by
  have h1_mem : 1 ∈ SqFree z := by
    simp only [SqFree, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨le_rfl, hz⟩, squarefree_one⟩
  have hG_pos := selbergG_pos hEven hz
  simp only [selbergLam, if_pos h1_mem, muSq_one, gFn_one, one_mul, one_dvd, Finset.filter_true]
  change 1 / selbergG h z * selbergG h z = 1
  exact one_div_mul_cancel hG_pos.ne'

private lemma selbergLam_abs_le_one {h z : ℕ} (hEven : Even h) (hz : 1 ≤ z)
    {d : ℕ} (hd : d ∈ SqFree z) : |selbergLam h z d| ≤ 1 := by
  have hd' := hd
  simp only [SqFree, Finset.mem_filter, Finset.mem_Icc] at hd'
  have hG_pos := selbergG_pos hEven hz
  simp only [selbergLam, if_pos hd]
  have hmu_abs : |muSq d| = 1 := by simp [muSq]
  have hg_pos : 0 < gFn h d := gFn_pos (by omega)
  have hsum_nn : 0 ≤ ∑ r ∈ (SqFree z).filter (fun r => d ∣ r), 1 / hFn h r :=
    Finset.sum_nonneg fun r _ => (div_pos one_pos (hFn_pos hEven r)).le
  rw [abs_mul, abs_div, hmu_abs, abs_of_pos (mul_pos hg_pos hG_pos), abs_of_nonneg hsum_nn]
  have hfactor : ∑ r ∈ (SqFree z).filter (fun r => d ∣ r), 1 / hFn h r =
      (1 / hFn h d) * ∑ m ∈ (SqFree (z / d)).filter (fun m => m.Coprime d), 1 / hFn h m := by
    rw [Finset.mul_sum]
    apply Finset.sum_bij (fun r _ => r / d)
    · intro r hr
      simp only [Finset.mem_filter, SqFree, Finset.mem_Icc] at hr ⊢
      have hdm : d * (r / d) = r := Nat.mul_div_cancel' hr.2
      have hm1 : 1 ≤ r / d := Nat.div_pos (Nat.le_of_dvd (by omega) hr.2) (by omega)
      have hmle : r / d ≤ z / d := Nat.div_le_div_right hr.1.1.2
      have hmsq : Squarefree (r / d) := hr.1.2.squarefree_of_dvd ⟨d, by linarith [hdm]⟩
      have hmcop : (r / d).Coprime d := by
        rw [Nat.coprime_iff_gcd_eq_one]
        by_contra hne
        obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hne
        exact hp.not_isUnit (hr.1.2 p (hdm ▸ Nat.mul_dvd_mul
          (dvd_trans hpdvd (Nat.gcd_dvd_right _ _)) (dvd_trans hpdvd (Nat.gcd_dvd_left _ _))))
      exact ⟨⟨⟨hm1, hmle⟩, hmsq⟩, hmcop⟩
    · intro r1 hr1 r2 hr2 hq
      simp only [Finset.mem_filter] at hr1 hr2
      rw [← Nat.mul_div_cancel' hr1.2, ← Nat.mul_div_cancel' hr2.2, hq]
    · intro m hm
      simp only [Finset.mem_filter, SqFree, Finset.mem_Icc] at hm
      refine ⟨d * m, ?_, Nat.mul_div_cancel_left m (by omega)⟩
      simp only [Finset.mem_filter, SqFree, Finset.mem_Icc]
      have hdm_le : d * m ≤ z :=
        le_trans (Nat.mul_le_mul_left d hm.1.1.2) (Nat.mul_div_le z d)
      have hdm_sq : Squarefree (d * m) :=
        (Nat.squarefree_mul hm.2.symm).mpr ⟨hd'.2, hm.1.2⟩
      exact ⟨⟨⟨Nat.mul_pos (by omega) hm.1.1.1, hdm_le⟩, hdm_sq⟩, dvd_mul_right d m⟩
    · intro r hr
      simp only [Finset.mem_filter, SqFree, Finset.mem_Icc] at hr
      have hdm : d * (r / d) = r := Nat.mul_div_cancel' hr.2
      have hm0 : r / d ≠ 0 := (Nat.div_pos (Nat.le_of_dvd (by omega) hr.2) (by omega)).ne'
      have hmcop : d.Coprime (r / d) := by
        rw [Nat.coprime_iff_gcd_eq_one]
        by_contra hne
        obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hne
        exact hp.not_isUnit (hr.1.2 p (hdm ▸ Nat.mul_dvd_mul
          (dvd_trans hpdvd (Nat.gcd_dvd_left _ _)) (dvd_trans hpdvd (Nat.gcd_dvd_right _ _))))
      conv_lhs => rw [← hdm, hFn_mul_coprime (by omega) hm0 hmcop]
      ring
  rw [hfactor, show 1 / (gFn h d * selbergG h z) * ((1 / hFn h d) *
      ∑ m ∈ (SqFree (z / d)).filter (fun m => m.Coprime d), 1 / hFn h m) =
      ((1 / (gFn h d * hFn h d)) *
      ∑ m ∈ (SqFree (z / d)).filter (fun m => m.Coprime d), 1 / hFn h m) / selbergG h z by ring]
  rw [div_le_one hG_pos, inv_gFn_hFn_eq_sum_inv_hFn hEven hd'.2]
  set S2 := (SqFree (z / d)).filter (fun m => m.Coprime d)
  rw [Finset.sum_mul]
  have hprod_sum : ∑ k ∈ d.divisors, (1 / hFn h k) * ∑ m ∈ S2, 1 / hFn h m =
      ∑ p ∈ d.divisors ×ˢ S2, 1 / hFn h (p.1 * p.2) := by
    rw [Finset.sum_product]
    apply Finset.sum_congr rfl; intro k hk
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro m hm
    simp only [S2, Finset.mem_filter, SqFree, Finset.mem_Icc] at hm
    have hk0 : k ≠ 0 := (Nat.pos_of_mem_divisors hk).ne'
    have hm0 : m ≠ 0 := by omega
    have hcop : k.Coprime m := hm.2.symm.coprime_dvd_left (Nat.dvd_of_mem_divisors hk)
    rw [hFn_mul_coprime hk0 hm0 hcop]; ring
  rw [hprod_sum]
  have hinj : ∀ p1 ∈ d.divisors ×ˢ S2, ∀ p2 ∈ d.divisors ×ˢ S2, p1.1 * p1.2 = p2.1 * p2.2 → p1 = p2 := by
    intro p1 hp1 p2 hp2 heq
    simp only [Finset.mem_product, S2, Finset.mem_filter, SqFree, Finset.mem_Icc] at hp1 hp2
    have h1d : p1.1 ∣ d := Nat.dvd_of_mem_divisors hp1.1
    have h2d : p2.1 ∣ d := Nat.dvd_of_mem_divisors hp2.1
    have hk1 : p1.1 = Nat.gcd (p1.1 * p1.2) d := by
      rw [Nat.Coprime.gcd_mul_right_cancel p1.1 hp1.2.2, Nat.gcd_eq_left h1d]
    have hk2 : p2.1 = Nat.gcd (p2.1 * p2.2) d := by
      rw [Nat.Coprime.gcd_mul_right_cancel p2.1 hp2.2.2, Nat.gcd_eq_left h2d]
    have hfst : p1.1 = p2.1 := by rw [hk1, hk2, heq]
    ext
    · exact hfst
    · rw [hfst] at heq
      exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_mem_divisors hp2.1) heq
  have hsub : (d.divisors ×ˢ S2).image (fun p => p.1 * p.2) ⊆ SqFree z := by
    intro r hr
    rcases Finset.mem_image.mp hr with ⟨p, hp, rfl⟩
    simp only [Finset.mem_product, S2, Finset.mem_filter, SqFree, Finset.mem_Icc] at hp ⊢
    have h1d := Nat.dvd_of_mem_divisors hp.1
    have hk_le : p.1 ≤ d := Nat.le_of_dvd (by omega) h1d
    have hkm_le : p.1 * p.2 ≤ z :=
      le_trans (Nat.mul_le_mul hk_le hp.2.1.1.2) (Nat.mul_div_le z d)
    have hk_sq : Squarefree p.1 := hd'.2.squarefree_of_dvd h1d
    have hcop : p.1.Coprime p.2 := hp.2.2.symm.coprime_dvd_left h1d
    exact ⟨⟨Nat.mul_pos (Nat.pos_of_mem_divisors hp.1) hp.2.1.1.1, hkm_le⟩,
      (Nat.squarefree_mul hcop).mpr ⟨hk_sq, hp.2.1.2⟩⟩
  calc ∑ p ∈ d.divisors ×ˢ S2, 1 / hFn h (p.1 * p.2)
    _ = ∑ r ∈ (d.divisors ×ˢ S2).image (fun p => p.1 * p.2), 1 / hFn h r :=
        (Finset.sum_image (f := fun r => 1 / hFn h r) hinj).symm
    _ ≤ selbergG h z := Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun r _ _ => (div_pos one_pos (hFn_pos hEven r)).le)

private lemma selberg_main_quad {h z : ℕ} (hEven : Even h) (hz : 1 ≤ z) :
    ∑ d1 ∈ SqFree z, ∑ d2 ∈ SqFree z,
      selbergLam h z d1 * selbergLam h z d2 * gFn h (Nat.lcm d1 d2) = 1 / selbergG h z := by
  have hG_pos := selbergG_pos hEven hz
  have h1 : ∑ d1 ∈ SqFree z, ∑ d2 ∈ SqFree z,
      selbergLam h z d1 * selbergLam h z d2 * gFn h (Nat.lcm d1 d2) =
      ∑ r ∈ SqFree z, hFn h r *
        (∑ d ∈ (SqFree z).filter (fun d => r ∣ d), selbergLam h z d * gFn h d) ^ 2 := by
    have hexp : ∀ d1 ∈ SqFree z, ∀ d2 ∈ SqFree z,
        selbergLam h z d1 * selbergLam h z d2 * gFn h (Nat.lcm d1 d2) =
        ∑ r ∈ SqFree z, if r ∣ d1 ∧ r ∣ d2 then
          hFn h r * (selbergLam h z d1 * gFn h d1) * (selbergLam h z d2 * gFn h d2) else 0 := by
      intro d1 hd1 d2 hd2
      simp only [SqFree, Finset.mem_filter, Finset.mem_Icc] at hd1 hd2
      rw [gFn_lcm_eq (by omega) (by omega)]
      have hgcd_sq : Squarefree (Nat.gcd d1 d2) := hd1.2.squarefree_of_dvd (Nat.gcd_dvd_left _ _)
      have hinv := inv_gFn_eq_sum_hFn (h := h) hgcd_sq
      have hfilt : (SqFree z).filter (fun r => r ∣ d1 ∧ r ∣ d2) = (Nat.gcd d1 d2).divisors := by
        ext r
        simp only [Finset.mem_filter, SqFree, Finset.mem_Icc, Nat.mem_divisors,
          Nat.dvd_gcd_iff, ne_eq, Nat.gcd_ne_zero_left (by omega : d1 ≠ 0), not_false_eq_true, and_true]
        constructor
        · exact fun h => h.2
        · rintro ⟨hr1, hr2⟩
          refine ⟨⟨⟨Nat.pos_of_dvd_of_pos hr1 (by omega),
            le_trans (Nat.le_of_dvd (by omega) hr1) hd1.1.2⟩,
            hd1.2.squarefree_of_dvd hr1⟩, hr1, hr2⟩
      rw [← Finset.sum_filter, hfilt, ← Finset.sum_mul, ← Finset.sum_mul, ← hinv]
      ring
    calc ∑ d1 ∈ SqFree z, ∑ d2 ∈ SqFree z,
          selbergLam h z d1 * selbergLam h z d2 * gFn h (Nat.lcm d1 d2)
      _ = ∑ d1 ∈ SqFree z, ∑ d2 ∈ SqFree z, ∑ r ∈ SqFree z,
            if r ∣ d1 ∧ r ∣ d2 then
              hFn h r * (selbergLam h z d1 * gFn h d1) * (selbergLam h z d2 * gFn h d2) else 0 :=
          Finset.sum_congr rfl fun d1 hd1 => Finset.sum_congr rfl fun d2 hd2 => hexp d1 hd1 d2 hd2
      _ = ∑ r ∈ SqFree z, ∑ d1 ∈ SqFree z, ∑ d2 ∈ SqFree z,
            if r ∣ d1 ∧ r ∣ d2 then
              hFn h r * (selbergLam h z d1 * gFn h d1) * (selbergLam h z d2 * gFn h d2) else 0 := by
          rw [Finset.sum_comm]
          trans ∑ d2 ∈ SqFree z, ∑ r ∈ SqFree z, ∑ d1 ∈ SqFree z,
              if r ∣ d1 ∧ r ∣ d2 then
                hFn h r * (selbergLam h z d1 * gFn h d1) * (selbergLam h z d2 * gFn h d2) else 0
          · apply Finset.sum_congr rfl; intro d2 _; exact Finset.sum_comm
          · rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro r _; exact Finset.sum_comm
      _ = ∑ r ∈ SqFree z, hFn h r *
            (∑ d ∈ (SqFree z).filter (fun d => r ∣ d), selbergLam h z d * gFn h d) ^ 2 := by
          apply Finset.sum_congr rfl; intro r _
          simp only [sq, Finset.sum_filter]
          rw [Finset.sum_mul, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro d1 _
          rw [Finset.mul_sum, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro d2 _
          by_cases h1 : r ∣ d1 <;> by_cases h2 : r ∣ d2 <;> simp [h1, h2]; ring
  rw [h1]
  have hinner : ∀ r ∈ SqFree z,
      ∑ d ∈ (SqFree z).filter (fun d => r ∣ d), selbergLam h z d * gFn h d =
        muSq r / (selbergG h z * hFn h r) := by
    intro r hr
    have hr' := hr
    simp only [SqFree, Finset.mem_filter, Finset.mem_Icc] at hr'
    have hterm : ∀ d ∈ (SqFree z).filter (fun d => r ∣ d),
        selbergLam h z d * gFn h d =
          (1 / selbergG h z) * (muSq d * ∑ u ∈ (SqFree z).filter (fun u => d ∣ u), 1 / hFn h u) := by
      intro d hd
      have hd_mem := (Finset.mem_filter.mp hd).1
      have hd0 : d ≠ 0 := by
        simp only [SqFree, Finset.mem_filter, Finset.mem_Icc] at hd_mem; omega
      simp only [selbergLam, if_pos hd_mem]
      have hgne := (gFn_pos (h := h) hd0).ne'
      field_simp
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    have hswap : ∑ d ∈ (SqFree z).filter (fun d => r ∣ d),
        muSq d * ∑ u ∈ (SqFree z).filter (fun u => d ∣ u), 1 / hFn h u =
        ∑ u ∈ (SqFree z).filter (fun u => r ∣ u),
          (1 / hFn h u) * ∑ d ∈ (SqFree z).filter (fun d => r ∣ d ∧ d ∣ u), muSq d := by
      have hL : ∑ d ∈ (SqFree z).filter (fun d => r ∣ d),
          muSq d * ∑ u ∈ (SqFree z).filter (fun u => d ∣ u), 1 / hFn h u =
          ∑ d ∈ SqFree z, ∑ u ∈ SqFree z, if r ∣ d ∧ d ∣ u then muSq d * (1 / hFn h u) else 0 := by
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl; intro d _
        by_cases hrd : r ∣ d
        · rw [if_pos hrd, Finset.mul_sum, Finset.sum_filter]
          apply Finset.sum_congr rfl; intro u _
          by_cases hdu : d ∣ u <;> simp [hrd, hdu]
        · rw [if_neg hrd, Finset.sum_eq_zero]
          intro u _; simp [hrd]
      have hR : ∑ u ∈ (SqFree z).filter (fun u => r ∣ u),
          (1 / hFn h u) * ∑ d ∈ (SqFree z).filter (fun d => r ∣ d ∧ d ∣ u), muSq d =
          ∑ u ∈ SqFree z, ∑ d ∈ SqFree z, if r ∣ d ∧ d ∣ u then muSq d * (1 / hFn h u) else 0 := by
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl; intro u _
        by_cases hru : r ∣ u
        · rw [if_pos hru, Finset.mul_sum, Finset.sum_filter]
          apply Finset.sum_congr rfl; intro d _
          by_cases h1 : r ∣ d ∧ d ∣ u
          · simp [h1, mul_comm]
          · simp [h1]
        · rw [if_neg hru, Finset.sum_eq_zero]
          intro d _
          have hnot : ¬ (r ∣ d ∧ d ∣ u) := fun ⟨a, b⟩ => hru (dvd_trans a b)
          simp [hnot]
      rw [hL, hR, Finset.sum_comm]
    rw [hswap]
    have hmob : ∀ u ∈ (SqFree z).filter (fun u => r ∣ u),
        ∑ d ∈ (SqFree z).filter (fun d => r ∣ d ∧ d ∣ u), muSq d =
        if u = r then muSq r else 0 := by
      intro u hu
      simp only [Finset.mem_filter, SqFree, Finset.mem_Icc] at hu
      set m := u / r
      have hrm : r * m = u := Nat.mul_div_cancel' hu.2
      have hm0 : m ≠ 0 := (Nat.div_pos (Nat.le_of_dvd (by omega) hu.2) (by omega)).ne'
      have hmsq : Squarefree m := hu.1.2.squarefree_of_dvd ⟨r, by linarith [hrm]⟩
      have hrcop : r.Coprime m := by
        rw [Nat.coprime_iff_gcd_eq_one]
        by_contra hne
        obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hne
        exact hp.not_isUnit (hu.1.2 p (hrm ▸ Nat.mul_dvd_mul
          (dvd_trans hpdvd (Nat.gcd_dvd_left _ _)) (dvd_trans hpdvd (Nat.gcd_dvd_right _ _))))
      have hsum_eq : ∑ d ∈ (SqFree z).filter (fun d => r ∣ d ∧ d ∣ u), muSq d =
          muSq r * ∑ k ∈ m.divisors, muSq k := by
        rw [Finset.mul_sum]
        apply Finset.sum_bij (fun d _ => d / r)
        · intro d hd
          simp only [Finset.mem_filter] at hd
          refine Nat.mem_divisors.mpr ⟨?_, hm0⟩
          have hd_eq : r * (d / r) = d := Nat.mul_div_cancel' hd.2.1
          have : r * (d / r) ∣ r * m := by rw [hd_eq, hrm]; exact hd.2.2
          exact (Nat.mul_dvd_mul_iff_left (show 0 < r by omega)).mp this
        · intro d1 hd1 d2 hd2 hq
          simp only [Finset.mem_filter] at hd1 hd2
          rw [← Nat.mul_div_cancel' hd1.2.1, ← Nat.mul_div_cancel' hd2.2.1, hq]
        · intro k hk
          have hkm := Nat.dvd_of_mem_divisors hk
          have hk_pos := Nat.pos_of_mem_divisors hk
          refine ⟨r * k, ?_, Nat.mul_div_cancel_left k (by omega)⟩
          simp only [Finset.mem_filter, SqFree, Finset.mem_Icc]
          have hrk_dvd : r * k ∣ u := hrm ▸ Nat.mul_dvd_mul_left r hkm
          exact ⟨⟨⟨Nat.mul_pos (by omega) hk_pos,
            le_trans (Nat.le_of_dvd (by omega) hrk_dvd) hu.1.1.2⟩,
            hu.1.2.squarefree_of_dvd hrk_dvd⟩, dvd_mul_right r k, hrk_dvd⟩
        · intro d hd
          simp only [Finset.mem_filter] at hd
          have hd_eq : r * (d / r) = d := Nat.mul_div_cancel' hd.2.1
          have hk_dvd : d / r ∣ m :=
            (Nat.mul_dvd_mul_iff_left (show 0 < r by omega)).mp (by rw [hd_eq, hrm]; exact hd.2.2)
          have hk0 : d / r ≠ 0 := (Nat.pos_of_dvd_of_pos hk_dvd (Nat.pos_of_ne_zero hm0)).ne'
          have hcop_k : r.Coprime (d / r) := hrcop.coprime_dvd_right hk_dvd
          conv_lhs => rw [← hd_eq, muSq_mul (by omega) hk0 hcop_k]
      rw [hsum_eq, sum_divisors_muSq hmsq]
      by_cases hur : u = r
      · have hm1 : m = 1 := by subst hur; exact Nat.div_self (by omega)
        simp [hur, hm1]
      · have hm1 : m ≠ 1 := fun h1 => hur (by rw [← hrm, h1, mul_one])
        simp [hur, hm1]
    rw [Finset.sum_congr rfl (fun u hu => by rw [hmob u hu])]
    have hsingle : ∑ u ∈ (SqFree z).filter (fun u => r ∣ u),
        (1 / hFn h u) * (if u = r then muSq r else 0) = (1 / hFn h r) * muSq r := by
      rw [Finset.sum_eq_single r]
      · simp
      · intro u _ hne; simp [hne]
      · intro hnot; exfalso; exact hnot (Finset.mem_filter.mpr ⟨hr, dvd_rfl⟩)
    rw [hsingle]; ring
  calc ∑ r ∈ SqFree z, hFn h r *
        (∑ d ∈ (SqFree z).filter (fun d => r ∣ d), selbergLam h z d * gFn h d) ^ 2
    _ = ∑ r ∈ SqFree z, hFn h r * (muSq r / (selbergG h z * hFn h r)) ^ 2 :=
        Finset.sum_congr rfl fun r hr => by rw [hinner r hr]
    _ = (1 / (selbergG h z) ^ 2) * ∑ r ∈ SqFree z, 1 / hFn h r := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro r _
        have hpos := (hFn_pos hEven r).ne'
        have hGne := hG_pos.ne'
        have hmu2 := muSq_sq r
        rw [div_pow, hmu2]; field_simp
    _ = 1 / selbergG h z := by
        change (1 / (selbergG h z) ^ 2) * selbergG h z = 1 / selbergG h z
        field_simp

private lemma selberg_err_bound (h z : ℕ) (hz : 1 ≤ z) :
    ∑ d1 ∈ SqFree z, ∑ d2 ∈ SqFree z, (rho h (Nat.lcm d1 d2) : ℝ) ≤
      (z : ℝ) ^ 2 * (Real.log (z : ℝ) + 1) ^ 2 := by
  have h1 : ∑ d1 ∈ SqFree z, ∑ d2 ∈ SqFree z, (rho h (Nat.lcm d1 d2) : ℝ) ≤
      (∑ d ∈ Finset.Icc 1 z, (d.divisors.card : ℝ)) ^ 2 := by
    calc ∑ d1 ∈ SqFree z, ∑ d2 ∈ SqFree z, (rho h (Nat.lcm d1 d2) : ℝ)
      _ ≤ ∑ d1 ∈ SqFree z, ∑ d2 ∈ SqFree z, (rho h d1 : ℝ) * (rho h d2 : ℝ) := by
          apply Finset.sum_le_sum; intro d1 hd1
          apply Finset.sum_le_sum; intro d2 hd2
          have hd10 : d1 ≠ 0 := (Finset.mem_filter.mp hd1).2.ne_zero
          have hd20 : d2 ≠ 0 := (Finset.mem_filter.mp hd2).2.ne_zero
          exact_mod_cast rho_lcm_le_mul (h := h) hd10 hd20
      _ = (∑ d ∈ SqFree z, (rho h d : ℝ)) ^ 2 := by
          rw [sq, Finset.sum_mul]; apply Finset.sum_congr rfl; intro d1 _; rw [Finset.mul_sum]
      _ ≤ (∑ d ∈ Finset.Icc 1 z, (d.divisors.card : ℝ)) ^ 2 := by
          apply pow_le_pow_left₀ (Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _))
          calc ∑ d ∈ SqFree z, (rho h d : ℝ)
            _ ≤ ∑ d ∈ SqFree z, (d.divisors.card : ℝ) :=
                Finset.sum_le_sum fun d hd => by exact_mod_cast rho_le_card_divisors (Finset.mem_filter.mp hd).2
            _ ≤ ∑ d ∈ Finset.Icc 1 z, (d.divisors.card : ℝ) :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                  (fun _ _ _ => Nat.cast_nonneg _)
  have hdiv_sum : ∑ d ∈ Finset.Icc 1 z, (d.divisors.card : ℝ) ≤
      (z : ℝ) * (Real.log (z : ℝ) + 1) := by
    have hcount : ∑ d ∈ Finset.Icc 1 z, (d.divisors.card : ℝ) =
        ∑ a ∈ Finset.Icc 1 z, (((Finset.Icc 1 z).filter (fun d => a ∣ d)).card : ℝ) := by
      have h1 : ∀ d ∈ Finset.Icc 1 z, (d.divisors.card : ℝ) =
          ∑ a ∈ Finset.Icc 1 z, if a ∣ d then (1 : ℝ) else 0 := by
        intro d hd
        rw [Finset.mem_Icc] at hd
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        congr 1; congr 1; ext a
        have hd0 : d ≠ 0 := by omega
        simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors, hd0, ne_eq,
          not_false_eq_true, and_true]
        exact ⟨fun h => ⟨⟨Nat.pos_of_dvd_of_pos h (by omega), le_trans (Nat.le_of_dvd (by omega) h) hd.2⟩, h⟩,
          fun h => h.2⟩
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      apply Finset.sum_congr rfl; intro a _
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hcount]
    calc ∑ a ∈ Finset.Icc 1 z, (((Finset.Icc 1 z).filter (fun d => a ∣ d)).card : ℝ)
      _ ≤ ∑ a ∈ Finset.Icc 1 z, (z : ℝ) / (a : ℝ) := by
          apply Finset.sum_le_sum; intro a ha
          exact card_multiples_Icc_le z a (Finset.mem_Icc.mp ha).1
      _ = (z : ℝ) * ∑ a ∈ Finset.Icc 1 z, (1 : ℝ) / (a : ℝ) := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro a _; ring
      _ ≤ (z : ℝ) * (Real.log (z : ℝ) + 1) :=
          mul_le_mul_of_nonneg_left (harmonic_upper_bound z hz) (Nat.cast_nonneg z)
  calc ∑ d1 ∈ SqFree z, ∑ d2 ∈ SqFree z, (rho h (Nat.lcm d1 d2) : ℝ)
    _ ≤ (∑ d ∈ Finset.Icc 1 z, (d.divisors.card : ℝ)) ^ 2 := h1
    _ ≤ ((z : ℝ) * (Real.log (z : ℝ) + 1)) ^ 2 :=
        pow_le_pow_left₀ (Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)) hdiv_sum 2
    _ = (z : ℝ) ^ 2 * (Real.log (z : ℝ) + 1) ^ 2 := by ring

private lemma selberg_roots_log (x : ℕ) (hx : 1000000 ^ 4 ≤ x) :
    let z := Nat.sqrt (Nat.sqrt x)
    let Y := Nat.sqrt z
    let W := Nat.sqrt Y
    1000000 ≤ z ∧ 1000 ≤ Y ∧ 31 ≤ W ∧ z ^ 4 ≤ x ∧ Y ^ 2 ≤ z ∧ W ^ 2 ≤ Y ∧ 2 ≤ x ∧
      Real.log (x : ℝ) / 10 ≤ Real.log (Y : ℝ) ∧ Real.log (x : ℝ) ≤ 24 * (W : ℝ) := by
  intro z Y W
  have hz_ge : 1000000 ≤ z := by
    have h1 : 1000000 ^ 2 ≤ Nat.sqrt x := by
      rw [Nat.le_sqrt]
      calc 1000000 ^ 2 * 1000000 ^ 2 = 1000000 ^ 4 := by ring
        _ ≤ x := hx
    rw [Nat.le_sqrt]
    calc 1000000 * 1000000 = 1000000 ^ 2 := by ring
      _ ≤ Nat.sqrt x := h1
  have hY_ge : 1000 ≤ Y := by
    rw [Nat.le_sqrt]; exact le_trans (by norm_num) hz_ge
  have hW_ge : 31 ≤ W := by
    rw [Nat.le_sqrt]; exact le_trans (by norm_num) hY_ge
  have hz4_le : z ^ 4 ≤ x := by
    have ha : z ^ 2 ≤ Nat.sqrt x := by have := Nat.sqrt_le (Nat.sqrt x); nlinarith
    have hb : (Nat.sqrt x) ^ 2 ≤ x := by have := Nat.sqrt_le x; nlinarith
    calc z ^ 4 = (z ^ 2) ^ 2 := by ring
      _ ≤ (Nat.sqrt x) ^ 2 := Nat.pow_le_pow_left ha 2
      _ ≤ x := hb
  have hx_ge_2 : 2 ≤ x := by
    have : 2 ≤ z ^ 4 := by
      calc 2 ≤ 1000000 := by norm_num
        _ ≤ z := hz_ge
        _ ≤ z ^ 4 := le_self_pow₀ (by omega) (by norm_num)
    omega
  clear hx
  have hY2_le : Y ^ 2 ≤ z := by have := Nat.sqrt_le z; nlinarith
  have hW2_le : W ^ 2 ≤ Y := by have := Nat.sqrt_le Y; nlinarith
  have hx_lt_Y10 : x < Y ^ 10 := by
    have h1 : x < (Nat.sqrt x + 1) ^ 2 := by have := Nat.lt_succ_sqrt x; nlinarith
    have h2 : Nat.sqrt x + 1 ≤ (z + 1) ^ 2 := by have := Nat.lt_succ_sqrt (Nat.sqrt x); nlinarith
    have h3 : z + 1 ≤ (Y + 1) ^ 2 := by have := Nat.lt_succ_sqrt z; nlinarith
    have hx_lt_z4 : x < (z + 1) ^ 4 :=
      lt_of_lt_of_le h1 (by calc (Nat.sqrt x + 1) ^ 2 ≤ ((z + 1) ^ 2) ^ 2 := Nat.pow_le_pow_left h2 2
        _ = (z + 1) ^ 4 := by ring)
    have hY1_le : Y + 1 ≤ 2 * Y := by omega
    calc x < (z + 1) ^ 4 := hx_lt_z4
      _ ≤ ((Y + 1) ^ 2) ^ 4 := Nat.pow_le_pow_left h3 4
      _ = (Y + 1) ^ 8 := by ring
      _ ≤ (2 * Y) ^ 8 := Nat.pow_le_pow_left hY1_le 8
      _ = 256 * Y ^ 8 := by ring
      _ ≤ Y ^ 2 * Y ^ 8 := Nat.mul_le_mul_right _ (by nlinarith)
      _ = Y ^ 10 := by ring
  have hY_lt_W2 : Y < 2 * W ^ 2 := by
    have h1 : Y < (W + 1) ^ 2 := by have := Nat.lt_succ_sqrt Y; nlinarith
    nlinarith
  have hx_lt_W24 : x < W ^ 24 := by
    have hW4 : 1024 ≤ W ^ 4 := by
      have : 32 ≤ W ^ 2 := by nlinarith
      calc 1024 = 32 * 32 := by norm_num
        _ ≤ W ^ 2 * W ^ 2 := Nat.mul_le_mul this this
        _ = W ^ 4 := by ring
    calc x < Y ^ 10 := hx_lt_Y10
      _ ≤ (2 * W ^ 2) ^ 10 := Nat.pow_le_pow_left hY_lt_W2.le 10
      _ = 1024 * W ^ 20 := by ring
      _ ≤ W ^ 4 * W ^ 20 := Nat.mul_le_mul_right _ hW4
      _ = W ^ 24 := by ring
  have hlogY_ge : Real.log (x : ℝ) / 10 ≤ Real.log (Y : ℝ) := by
    have h := Real.log_le_log (Nat.cast_pos.mpr (by omega))
      (by exact_mod_cast hx_lt_Y10.le : (x : ℝ) ≤ (Y : ℝ) ^ 10)
    rw [Real.log_pow] at h; norm_num at h; linarith
  have hlogx_le_W : Real.log (x : ℝ) ≤ 24 * (W : ℝ) := by
    have h := Real.log_le_log (Nat.cast_pos.mpr (by omega))
      (by exact_mod_cast hx_lt_W24.le : (x : ℝ) ≤ (W : ℝ) ^ 24)
    rw [Real.log_pow] at h
    have hWlog := Real.log_le_sub_one_of_pos (Nat.cast_pos.mpr (by omega : 0 < W))
    norm_num at h; linarith
  exact ⟨hz_ge, hY_ge, hW_ge, hz4_le, hY2_le, hW2_le, hx_ge_2, hlogY_ge, hlogx_le_W⟩

private lemma selberg_roots_err (x z Y W : ℕ)
    (hz_ge : 1000000 ≤ z) (hY_ge : 1000 ≤ Y) (hW_ge : 31 ≤ W)
    (hz4_le : z ^ 4 ≤ x) (hY2_le : Y ^ 2 ≤ z) (hW2_le : W ^ 2 ≤ Y)
    (hx_ge_2 : 2 ≤ x) (hlogx_le_W : Real.log (x : ℝ) ≤ 24 * (W : ℝ)) :
    (z : ℝ) ≤ (x : ℝ) / (Real.log (x : ℝ)) ^ 2 ∧
      (z : ℝ) ^ 2 * (Real.log (z : ℝ) + 1) ^ 2 ≤ (x : ℝ) / (Real.log (x : ℝ)) ^ 2 := by
  have hlogx_pos : 0 < Real.log (x : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < x))
  constructor
  · rw [le_div_iff₀ (sq_pos_of_pos hlogx_pos)]
    have hlog2 : (Real.log (x : ℝ)) ^ 2 ≤ (24 * (W : ℝ)) ^ 2 :=
      pow_le_pow_left₀ hlogx_pos.le hlogx_le_W 2
    have hnat : z * (576 * W ^ 2) ≤ x := by
      have h1 : 576 * W ^ 2 ≤ z := by
        have : 576 * W ^ 2 ≤ 576 * Y := Nat.mul_le_mul_left 576 hW2_le
        have : 576 * Y ≤ Y ^ 2 := by nlinarith
        omega
      have hz2_le_z4 : z ^ 2 ≤ z ^ 4 := by
        have : 1 ≤ z ^ 2 := by nlinarith
        calc z ^ 2 = z ^ 2 * 1 := (mul_one _).symm
          _ ≤ z ^ 2 * z ^ 2 := Nat.mul_le_mul_left _ this
          _ = z ^ 4 := by ring
      calc z * (576 * W ^ 2) ≤ z * z := Nat.mul_le_mul_left z h1
        _ = z ^ 2 := (sq z).symm
        _ ≤ z ^ 4 := hz2_le_z4
        _ ≤ x := hz4_le
    have hreal : (z : ℝ) * (576 * (W : ℝ) ^ 2) ≤ (x : ℝ) := by exact_mod_cast hnat
    have hmul := mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg z)
    nlinarith
  · rw [le_div_iff₀ (sq_pos_of_pos hlogx_pos)]
    have hzx : z ≤ x := by
      have : z ≤ z ^ 4 := le_self_pow₀ (by omega) (by norm_num)
      omega
    have hlogz_le : Real.log (z : ℝ) ≤ Real.log (x : ℝ) :=
      Real.log_le_log (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast hzx)
    have hlog_add : Real.log (x : ℝ) + 1 ≤ 25 * (W : ℝ) := by
      have hW1 : (1 : ℝ) ≤ (W : ℝ) := by exact_mod_cast (by omega : 1 ≤ W)
      linarith
    have hlog4 : (Real.log (z : ℝ) + 1) ^ 2 * (Real.log (x : ℝ)) ^ 2 ≤ (25 * (W : ℝ)) ^ 4 := by
      have hlogz_nn : 0 ≤ Real.log (z : ℝ) :=
        Real.log_nonneg (show (1 : ℝ) ≤ (z : ℝ) by exact_mod_cast (by omega : 1 ≤ z))
      have h1 : (Real.log (z : ℝ) + 1) ^ 2 ≤ (25 * (W : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (by linarith) (by linarith) 2
      have h2 : (Real.log (x : ℝ)) ^ 2 ≤ (25 * (W : ℝ)) ^ 2 :=
        pow_le_pow_left₀ hlogx_pos.le (by linarith) 2
      have := mul_le_mul h1 h2 (sq_nonneg _) (sq_nonneg _)
      linarith [show (25 * (W : ℝ)) ^ 2 * (25 * (W : ℝ)) ^ 2 = (25 * (W : ℝ)) ^ 4 by ring]
    have hnat : z ^ 2 * (390625 * W ^ 4) ≤ x := by
      have hW4 : W ^ 4 ≤ Y ^ 2 := by
        calc W ^ 4 = (W ^ 2) ^ 2 := by ring
          _ ≤ Y ^ 2 := Nat.pow_le_pow_left hW2_le 2
      have h390 : 390625 * Y ^ 2 ≤ z ^ 2 := by
        have hY4 : Y ^ 4 ≤ z ^ 2 := by
          calc Y ^ 4 = (Y ^ 2) ^ 2 := by ring
            _ ≤ z ^ 2 := Nat.pow_le_pow_left hY2_le 2
        have hY2_big : 390625 ≤ Y ^ 2 := by nlinarith
        calc 390625 * Y ^ 2 ≤ Y ^ 2 * Y ^ 2 := Nat.mul_le_mul_right _ hY2_big
          _ = Y ^ 4 := by ring
          _ ≤ z ^ 2 := hY4
      calc z ^ 2 * (390625 * W ^ 4) ≤ z ^ 2 * (390625 * Y ^ 2) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hW4)
        _ ≤ z ^ 2 * z ^ 2 := Nat.mul_le_mul_left _ h390
        _ = z ^ 4 := by ring
        _ ≤ x := hz4_le
    have hreal : (z : ℝ) ^ 2 * (390625 * (W : ℝ) ^ 4) ≤ (x : ℝ) := by exact_mod_cast hnat
    have hmul := mul_le_mul_of_nonneg_left hlog4 (sq_nonneg (z : ℝ))
    have hpow25 : (25 * (W : ℝ)) ^ 4 = 390625 * (W : ℝ) ^ 4 := by ring
    linarith [hpow25]

private lemma selberg_sieve_upper (x h z : ℕ) (hz : 1 ≤ z) (hEven : Even h) :
    (((Finset.Icc 1 x).filter (fun p => p.Prime ∧ (p + h).Prime)).card : ℝ) ≤
      (z : ℝ) + (x : ℝ) / selbergG h z + (z : ℝ) ^ 2 * (Real.log (z : ℝ) + 1) ^ 2 := by
  set P := (Finset.Icc 1 x).filter (fun p => p.Prime ∧ (p + h).Prime)
  set P1 := P.filter (fun p => p ≤ z)
  set P2 := P.filter (fun p => ¬ (p ≤ z))
  have hP_split : (P.card : ℝ) = (P1.card : ℝ) + (P2.card : ℝ) := by
    exact_mod_cast (Finset.card_filter_add_card_filter_not (s := P) (p := fun p => p ≤ z)).symm
  have hP1_le : (P1.card : ℝ) ≤ (z : ℝ) := by
    have hsub : P1 ⊆ Finset.Icc 1 z := fun p hp => by
      simp only [P1, P, Finset.mem_filter, Finset.mem_Icc] at hp ⊢
      exact ⟨hp.1.1.1, hp.2⟩
    exact_mod_cast le_trans (Finset.card_le_card hsub) (by simp)
  have hP2_le : (P2.card : ℝ) ≤
      ∑ n ∈ Finset.Icc 1 x, (∑ d ∈ (SqFree z).filter (fun d => d ∣ n * (n + h)), selbergLam h z d) ^ 2 := by
    have hsub : P2 ⊆ Finset.Icc 1 x := fun p hp => (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
    calc (P2.card : ℝ) = ∑ _p ∈ P2, (1 : ℝ) := by simp
      _ = ∑ p ∈ P2, (∑ d ∈ (SqFree z).filter (fun d => d ∣ p * (p + h)), selbergLam h z d) ^ 2 := by
          apply Finset.sum_congr rfl; intro p hp
          simp only [P2, P, Finset.mem_filter, Finset.mem_Icc] at hp
          have honly1 : (SqFree z).filter (fun d => d ∣ p * (p + h)) = {1} := by
            ext d
            simp only [Finset.mem_filter, SqFree, Finset.mem_Icc, Finset.mem_singleton]
            constructor
            · rintro ⟨⟨⟨hd1, hdz⟩, _⟩, hdvd⟩
              by_contra hne1
              obtain ⟨q, hqp, hqd⟩ := Nat.exists_prime_and_dvd hne1
              have hq_le : q ≤ z := le_trans (Nat.le_of_dvd (by omega) hqd) hdz
              rcases hqp.dvd_mul.mp (dvd_trans hqd hdvd) with hq1 | hq2
              · have : q = p := (Nat.prime_dvd_prime_iff_eq hqp hp.1.2.1).mp hq1; omega
              · have : q = p + h := (Nat.prime_dvd_prime_iff_eq hqp hp.1.2.2).mp hq2; omega
            · rintro rfl
              exact ⟨⟨⟨le_rfl, hz⟩, squarefree_one⟩, one_dvd _⟩
          rw [honly1, Finset.sum_singleton, selbergLam_one hEven hz]; norm_num
      _ ≤ ∑ n ∈ Finset.Icc 1 x,
            (∑ d ∈ (SqFree z).filter (fun d => d ∣ n * (n + h)), selbergLam h z d) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)
  have hexpand : ∑ n ∈ Finset.Icc 1 x,
      (∑ d ∈ (SqFree z).filter (fun d => d ∣ n * (n + h)), selbergLam h z d) ^ 2 =
      ∑ d1 ∈ SqFree z, ∑ d2 ∈ SqFree z,
        selbergLam h z d1 * selbergLam h z d2 *
          (((Finset.Icc 1 x).filter (fun n => Nat.lcm d1 d2 ∣ n * (n + h))).card : ℝ) := by
    have h1 : ∀ n ∈ Finset.Icc 1 x,
        (∑ d ∈ (SqFree z).filter (fun d => d ∣ n * (n + h)), selbergLam h z d) ^ 2 =
        ∑ d1 ∈ SqFree z, ∑ d2 ∈ SqFree z,
          if Nat.lcm d1 d2 ∣ n * (n + h) then selbergLam h z d1 * selbergLam h z d2 else 0 := by
      intro n _
      simp only [sq, Finset.sum_filter]
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl; intro d1 _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro d2 _
      by_cases h1 : d1 ∣ n * (n + h) <;> by_cases h2 : d2 ∣ n * (n + h) <;>
        simp [Nat.lcm_dvd_iff, h1, h2]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    apply Finset.sum_congr rfl; intro d1 _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro d2 _
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hsieve_le : ∑ d1 ∈ SqFree z, ∑ d2 ∈ SqFree z,
      selbergLam h z d1 * selbergLam h z d2 *
        (((Finset.Icc 1 x).filter (fun n => Nat.lcm d1 d2 ∣ n * (n + h))).card : ℝ) ≤
      (x : ℝ) / selbergG h z +
        ∑ d1 ∈ SqFree z, ∑ d2 ∈ SqFree z, (rho h (Nat.lcm d1 d2) : ℝ) := by
    have hstep : ∀ d1 ∈ SqFree z, ∀ d2 ∈ SqFree z,
        selbergLam h z d1 * selbergLam h z d2 *
          (((Finset.Icc 1 x).filter (fun n => Nat.lcm d1 d2 ∣ n * (n + h))).card : ℝ) ≤
        selbergLam h z d1 * selbergLam h z d2 * ((x : ℝ) * gFn h (Nat.lcm d1 d2)) +
          (rho h (Nat.lcm d1 d2) : ℝ) := by
      intro d1 hd1 d2 hd2
      have hlcm_sq := squarefree_lcm (Finset.mem_filter.mp hd1).2 (Finset.mem_filter.mp hd2).2
      have hbds := crt_count_solutions_bounds h (Nat.lcm d1 d2) x hlcm_sq
      set C := (((Finset.Icc 1 x).filter (fun n => Nat.lcm d1 d2 ∣ n * (n + h))).card : ℝ)
      set M := (x : ℝ) * gFn h (Nat.lcm d1 d2)
      set E := (rho h (Nat.lcm d1 d2) : ℝ)
      have hdiff : |C - M| ≤ E := abs_le.mpr ⟨by linarith [hbds.1], by linarith [hbds.2]⟩
      have hlam_prod : |selbergLam h z d1 * selbergLam h z d2| ≤ 1 := by
        rw [abs_mul]
        calc |selbergLam h z d1| * |selbergLam h z d2| ≤ 1 * 1 :=
              mul_le_mul (selbergLam_abs_le_one hEven hz hd1)
                (selbergLam_abs_le_one hEven hz hd2) (abs_nonneg _) zero_le_one
          _ = 1 := one_mul 1
      have hbound : selbergLam h z d1 * selbergLam h z d2 * (C - M) ≤ E := by
        calc selbergLam h z d1 * selbergLam h z d2 * (C - M)
          _ ≤ |selbergLam h z d1 * selbergLam h z d2 * (C - M)| := le_abs_self _
          _ = |selbergLam h z d1 * selbergLam h z d2| * |C - M| := abs_mul _ _
          _ ≤ 1 * E := mul_le_mul hlam_prod hdiff (abs_nonneg _) zero_le_one
          _ = E := one_mul E
      linarith
    calc ∑ d1 ∈ SqFree z, ∑ d2 ∈ SqFree z,
          selbergLam h z d1 * selbergLam h z d2 *
            (((Finset.Icc 1 x).filter (fun n => Nat.lcm d1 d2 ∣ n * (n + h))).card : ℝ)
      _ ≤ ∑ d1 ∈ SqFree z, ∑ d2 ∈ SqFree z,
            (selbergLam h z d1 * selbergLam h z d2 * ((x : ℝ) * gFn h (Nat.lcm d1 d2)) +
              (rho h (Nat.lcm d1 d2) : ℝ)) :=
          Finset.sum_le_sum fun d1 hd1 => Finset.sum_le_sum fun d2 hd2 => hstep d1 hd1 d2 hd2
      _ = (x : ℝ) * (∑ d1 ∈ SqFree z, ∑ d2 ∈ SqFree z,
            selbergLam h z d1 * selbergLam h z d2 * gFn h (Nat.lcm d1 d2)) +
          ∑ d1 ∈ SqFree z, ∑ d2 ∈ SqFree z, (rho h (Nat.lcm d1 d2) : ℝ) := by
          simp_rw [Finset.sum_add_distrib]
          congr 1
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro d1 _
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro d2 _; ring
      _ = (x : ℝ) / selbergG h z +
          ∑ d1 ∈ SqFree z, ∑ d2 ∈ SqFree z, (rho h (Nat.lcm d1 d2) : ℝ) := by
          rw [selberg_main_quad hEven hz]; ring
  have herr_le := selberg_err_bound h z hz
  linarith

private lemma selberg_shifted_primes (x h : ℕ) (hx : 1000000 ^ 4 ≤ x) (hh : 0 < h) (hEven : Even h) :
    (((Finset.Icc 1 x).filter (fun p => p.Prime ∧ (p + h).Prime)).card : ℝ) ≤
      200 * (x : ℝ) / (Real.log (x : ℝ)) ^ 2 * ((h : ℝ) / (h.totient : ℝ)) ^ 2 := by
  set z := Nat.sqrt (Nat.sqrt x)
  set Y := Nat.sqrt z
  set W := Nat.sqrt Y
  obtain ⟨hz_ge, hY_ge, hW_ge, hz4_le, hY2_le, hW2_le, hx_ge_2, hlogY_ge, hlogx_le_W⟩ :=
    selberg_roots_log x hx
  clear hx
  obtain ⟨hz_le_main, herr_le_main⟩ :=
    selberg_roots_err x z Y W hz_ge hY_ge hW_ge hz4_le hY2_le hW2_le hx_ge_2 hlogx_le_W
  have hsieve := selberg_sieve_upper x h z (by omega) hEven
  have hlogx_pos : 0 < Real.log (x : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < x))
  have hht_pos : 0 < (h.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hh)
  have hh_pos : 0 < (h : ℝ) := Nat.cast_pos.mpr hh
  have hratio_ge1 : (1 : ℝ) ≤ (h : ℝ) / (h.totient : ℝ) := by
    rw [one_le_div hht_pos]; exact_mod_cast Nat.totient_le h
  have hG_lb : ((h.totient : ℝ) / (h : ℝ)) ^ 2 * (Real.log (Y : ℝ)) ^ 2 ≤ selbergG h z :=
    selberg_G_lower_bound h z hh hEven (by omega)
  have hmain_le : (x : ℝ) / selbergG h z ≤
      100 * (x : ℝ) / (Real.log (x : ℝ)) ^ 2 * ((h : ℝ) / (h.totient : ℝ)) ^ 2 := by
    have h1 : ((h.totient : ℝ) / (h : ℝ)) ^ 2 * (Real.log (x : ℝ) / 10) ^ 2 ≤ selbergG h z := by
      have hsq : (Real.log (x : ℝ) / 10) ^ 2 ≤ (Real.log (Y : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hlogY_ge 2
      have := mul_le_mul_of_nonneg_left hsq (sq_nonneg ((h.totient : ℝ) / (h : ℝ)))
      linarith
    have hden_pos : 0 < ((h.totient : ℝ) / (h : ℝ)) ^ 2 * (Real.log (x : ℝ) / 10) ^ 2 := by positivity
    calc (x : ℝ) / selbergG h z
      _ ≤ (x : ℝ) / (((h.totient : ℝ) / (h : ℝ)) ^ 2 * (Real.log (x : ℝ) / 10) ^ 2) :=
          div_le_div_of_nonneg_left (Nat.cast_nonneg x) hden_pos h1
      _ = 100 * (x : ℝ) / (Real.log (x : ℝ)) ^ 2 * ((h : ℝ) / (h.totient : ℝ)) ^ 2 := by
          field_simp; ring
  have hsq_ratio_ge1 : (1 : ℝ) ≤ ((h : ℝ) / (h.totient : ℝ)) ^ 2 := by nlinarith
  have hxlog_nn : 0 ≤ (x : ℝ) / (Real.log (x : ℝ)) ^ 2 := by positivity
  have h2_le : 2 * ((x : ℝ) / (Real.log (x : ℝ)) ^ 2) ≤
      100 * (x : ℝ) / (Real.log (x : ℝ)) ^ 2 * ((h : ℝ) / (h.totient : ℝ)) ^ 2 := by
    have := mul_le_mul_of_nonneg_left hsq_ratio_ge1 hxlog_nn
    linarith [show 100 * (x : ℝ) / (Real.log (x : ℝ)) ^ 2 * ((h : ℝ) / (h.totient : ℝ)) ^ 2 =
      100 * ((x : ℝ) / (Real.log (x : ℝ)) ^ 2 * ((h : ℝ) / (h.totient : ℝ)) ^ 2) by ring]
  have h200 : 100 * (x : ℝ) / (Real.log (x : ℝ)) ^ 2 * ((h : ℝ) / (h.totient : ℝ)) ^ 2 +
      100 * (x : ℝ) / (Real.log (x : ℝ)) ^ 2 * ((h : ℝ) / (h.totient : ℝ)) ^ 2 =
      200 * (x : ℝ) / (Real.log (x : ℝ)) ^ 2 * ((h : ℝ) / (h.totient : ℝ)) ^ 2 := by ring
  linarith [hsieve, hmain_le, hz_le_main, herr_le_main, h2_le, h200]

end OMA.CentralPrimeSieve

namespace OMA.CentralPrimeDensity

open Filter Finset OMA.S_mo_134081
open scoped Topology

private lemma smallRadius (G : Goldbach) {n : ℕ} (hn : 2 ≤ n) :
    r₀ n ≤ n - 2 ∧ (n - r₀ n).Prime ∧ (n + r₀ n).Prime :=
  Nat.sInf_mem (G n hn)

private lemma prime_sigma {n : ℕ} (hp : n.Prime) : σ n = 0 := by
  have hr : r₀ n = 0 := Nat.eq_zero_of_le_zero (Nat.sInf_le (by simpa using
    (show 0 ≤ n - 2 ∧ (n - 0).Prime ∧ (n + 0).Prime from ⟨Nat.zero_le _, by simpa, by simpa⟩)))
  simp [σ, ρ, hr]

private lemma icc_prime_eq (x : ℕ) : (Finset.Icc 1 x).filter Nat.Prime = x.primesLE := by
  rw [Nat.primesLE_eq_filter_Ioc_zero]
  ext p
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
  constructor <;> rintro ⟨⟨hl, hu⟩, hp⟩ <;> exact ⟨⟨by omega, hu⟩, hp⟩

private lemma prime_card_Ioc (a b : ℕ) (hab : a ≤ b) :
    ((Finset.Ioc a b).filter Nat.Prime).card = b.primeCounting - a.primeCounting := by
  have hsub : a.primesLE ⊆ b.primesLE := by
    simp only [Nat.primesLE_eq_filter_Ioc_zero]
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_Ioc] at hp ⊢
    exact ⟨⟨hp.1.1, hp.1.2.trans hab⟩, hp.2⟩
  have heq : (Finset.Ioc a b).filter Nat.Prime = b.primesLE \ a.primesLE := by
    rw [Nat.primesLE_eq_filter_Ioc_zero b, Nat.primesLE_eq_filter_Ioc_zero a]
    ext p
    simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_sdiff]
    constructor
    · intro h
      exact ⟨⟨⟨by omega, h.1.2⟩, h.2⟩, fun hn => by omega⟩
    · rintro ⟨⟨⟨hp, hp'⟩, hpr⟩, h⟩
      exact ⟨⟨by by_contra! hpa; exact h ⟨⟨hp, hpa⟩, hpr⟩, hp'⟩, hpr⟩
  rw [heq, Finset.card_sdiff_of_subset hsub, Nat.primesLE_card_eq_primeCounting,
    Nat.primesLE_card_eq_primeCounting]

private lemma prime_card_Icc (a b : ℕ) (hab : a ≤ b) (ha : a.Prime) :
    ((Finset.Icc a b).filter Nat.Prime).card = b.primeCounting - a.primeCounting + 1 := by
  have heq : (Finset.Icc a b).filter Nat.Prime = insert a ((Finset.Ioc a b).filter Nat.Prime) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioc]
    constructor
    · intro h
      by_cases hpa : p = a
      · exact Or.inl hpa
      · exact Or.inr ⟨⟨by omega, h.1.2⟩, h.2⟩
    · rintro (rfl | h)
      · exact ⟨⟨le_rfl, hab⟩, ha⟩
      · exact ⟨⟨h.1.1.le, h.1.2⟩, h.2⟩
  rw [heq, Finset.card_insert_of_notMem (by simp), prime_card_Ioc a b hab]

private lemma radius_data (G : Goldbach) {n : ℕ} (hn : 2 ≤ n) (hp : ¬n.Prime) :
    0 < r₀ n ∧ r₀ n ≤ n ∧ 0 < k₀ n ∧ k₀ n ≤ 2 * r₀ n := by
  obtain ⟨hr, ha, hb⟩ := smallRadius G hn
  have hrpos : 0 < r₀ n := by
    by_contra! h
    have he : r₀ n = 0 := by omega
    exact hp (by simpa [he] using ha)
  have hlt : n - r₀ n < n + r₀ n := by omega
  rw [k₀, ← prime_card_Ioc _ _ hlt.le]
  refine ⟨hrpos, by omega, ?_, ?_⟩
  · apply Finset.card_pos.mpr
    exact ⟨n + r₀ n, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hlt, le_rfl⟩, hb⟩⟩
  · have hh := Finset.card_filter_le (s := Finset.Ioc (n - r₀ n) (n + r₀ n)) (p := Nat.Prime)
    rw [Nat.card_Ioc] at hh
    omega

private lemma one_lt_log {n : ℕ} (hn : 3 ≤ n) : 1 < Real.log (n : ℝ) := by
  have h3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  exact (Real.lt_log_iff_exp_lt (by positivity)).mpr (Real.exp_one_lt_d9.trans_le (by linarith))

private lemma sigma_nonneg (G : Goldbach) {n : ℕ} (hn : 3 ≤ n) : 0 ≤ σ n := by
  by_cases hp : n.Prime
  · simp [prime_sigma hp]
  obtain ⟨_, _, hk, hkr⟩ := radius_data G (by omega) hp
  have hkR : (0 : ℝ) < k₀ n := by exact_mod_cast hk
  have hkrR : (k₀ n : ℝ) ≤ 2 * (r₀ n : ℝ) := by exact_mod_cast hkr
  have hρ : 1 ≤ ρ n := (one_le_div hkR).mpr hkrR
  exact div_nonneg (Real.log_nonneg hρ) (Real.log_nonneg (one_lt_log hn).le)

private lemma sigma_liminf_zero (G : Goldbach) :
    liminf (fun n => (σ n : EReal)) atTop = 0 := by
  apply le_antisymm
  · refine liminf_le_of_frequently_le (frequently_atTop.mpr fun N => ?_) ?_
    · obtain ⟨p, hpN, hp⟩ := Nat.exists_infinite_primes N
      exact ⟨p, hpN, by simp [prime_sigma hp]⟩
    · exact ⟨⊥, Filter.Eventually.of_forall fun _ => bot_le⟩
  · refine le_liminf_of_le ?_ ?_
    · exact ⟨⊤, fun b hb => le_top⟩
    · filter_upwards [eventually_ge_atTop 3] with n hn
      exact_mod_cast sigma_nonneg G hn

private def shortPrimes (x H : ℕ) : Finset ℕ :=
  (Finset.Icc 1 H).biUnion fun d => (Finset.Icc 1 x).filter fun p => p.Prime ∧ (p + d).Prime

private lemma mem_shortPrimes {x H p : ℕ} :
    p ∈ shortPrimes x H ↔
      1 ≤ p ∧ p ≤ x ∧ p.Prime ∧ ∃ d : ℕ, 1 ≤ d ∧ d ≤ H ∧ (p + d).Prime := by
  simp only [shortPrimes, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter]
  grind

private lemma local_short_primes {x H a b : ℕ} (ha : a.Prime) (hab : a ≤ b) (hbx : b ≤ x)
    (hH : 0 < H) (hdense : 2 * (b - a) ≤ H * (b.primeCounting - a.primeCounting)) :
    b - a ≤ H * ((shortPrimes x H).filter fun p => p ∈ Finset.Icc a b).card := by
  classical
  let P := (Finset.Icc a b).filter Nat.Prime
  let M := (shortPrimes x H).filter fun p => p ∈ Finset.Icc a b
  have hsub : M ⊆ P := by
    intro p hp
    obtain ⟨hm, hi⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨hi, (mem_shortPrimes.mp hm).2.2.1⟩
  have hsplit := Finset.card_sdiff_add_card_eq_card hsub
  have hmiss : (P \ M).card ≤ (b - a) / H + 1 := by
    rw [← Finset.card_range ((b - a) / H + 1)]
    apply Finset.card_le_card_of_injOn (fun p => (p - a) / H)
    · intro p hp
      have hp' := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).1).2
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega)))
    · suffices aux : ∀ p ∈ P \ M, ∀ q ∈ P \ M, p < q → (p - a) / H ≠ (q - a) / H by
        intro p hp q hq heq
        rcases lt_trichotomy p q with hpq | rfl | hqp
        · exact (aux p hp q hq hpq heq).elim
        · rfl
        · exact (aux q hq p hp hqp heq.symm).elim
      intro p hp q hq hpq heq
      obtain ⟨hpP, hpM⟩ := Finset.mem_sdiff.mp hp
      obtain ⟨hpab, hpprime⟩ := Finset.mem_filter.mp hpP
      obtain ⟨hpa, hpb⟩ := Finset.mem_Icc.mp hpab
      obtain ⟨hqab, hqprime⟩ := Finset.mem_filter.mp (Finset.mem_sdiff.mp hq).1
      have hd1 := Nat.div_mul_le_self (p - a) H
      have hd2 := Nat.lt_div_mul_add (a := q - a) hH
      rw [← heq] at hd2
      have hqa := (Finset.mem_Icc.mp hqab).1
      have hgap : q - p ≤ H := by omega
      apply hpM
      refine Finset.mem_filter.mpr ⟨mem_shortPrimes.mpr
        ⟨hpprime.pos, hpb.trans hbx, hpprime, q - p, by omega, hgap, ?_⟩, hpab⟩
      rwa [show p + (q-p) = q by omega]
  have hP : P.card = b.primeCounting - a.primeCounting + 1 := prime_card_Icc a b hab ha
  have hc : b.primeCounting - a.primeCounting ≤ (b - a) / H + M.card := by omega
  have hh := Nat.mul_le_mul_left H hc
  have hdiv := Nat.div_mul_le_self (b - a) H
  rw [Nat.mul_add, Nat.mul_comm H ((b - a) / H)] at hh
  change b - a ≤ H * M.card
  omega

private lemma card_centers_le (C M : Finset ℕ) (r : ℕ → ℕ) (H : ℕ)
    (h : ∀ n ∈ C, 0 < r n ∧
      r n ≤ H * (M.filter (fun p => p ∈ Finset.Icc (n - r n) (n + r n))).card) :
    C.card ≤ 7 * (H * M.card) := by
  classical
  revert M
  refine Finset.strongInductionOn C ?_
  intro C ih M h
  by_cases hc : C.Nonempty
  · obtain ⟨c, hc, hmax⟩ := C.exists_max_image r hc
    let large := Finset.Icc (c - 3 * r c) (c + 3 * r c)
    let localM := M.filter fun p => p ∈ Finset.Icc (c - r c) (c + r c)
    have hcL : c ∈ large := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hss : C \ large ⊂ C :=
      Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset, fun he => (Finset.mem_sdiff.mp
        (show c ∈ C \ large by rwa [he])).2 hcL⟩
    have hrec := ih (C \ large) hss (M \ localM) ?_
    · have hlocal := (h c hc).2
      change r c ≤ H * localM.card at hlocal
      have hlarge : large.card ≤ 7 * r c := by
        have hpos := (h c hc).1
        change (Finset.Icc (c - 3 * r c) (c + 3 * r c)).card ≤ 7 * r c
        rw [Nat.card_Icc]
        omega
      have hsplit := Finset.card_sdiff_add_card_eq_card
        (show C ∩ large ⊆ C from Finset.inter_subset_left)
      have heq : C \ (C ∩ large) = C \ large := by
        ext p
        simp only [Finset.mem_sdiff, Finset.mem_inter]
        tauto
      rw [heq] at hsplit
      have hpart := Finset.card_le_card (show C ∩ large ⊆ large from Finset.inter_subset_right)
      have hm := Finset.card_sdiff_add_card_eq_card
        (show localM ⊆ M from Finset.filter_subset _ _)
      have hm' := congrArg (H * ·) hm
      rw [Nat.mul_add] at hm'
      omega
    · intro n hn
      obtain ⟨hnC, hnL⟩ := Finset.mem_sdiff.mp hn
      refine ⟨(h n hnC).1, ?_⟩
      have heq : (M \ localM).filter (fun p => p ∈ Finset.Icc (n - r n) (n + r n)) =
          M.filter (fun p => p ∈ Finset.Icc (n - r n) (n + r n)) := by
        have hrc := hmax n hnC
        change ¬ n ∈ Finset.Icc (c - 3 * r c) (c + 3 * r c) at hnL
        simp only [Finset.mem_Icc] at hnL
        ext p
        simp only [Finset.mem_filter, Finset.mem_sdiff]
        constructor
        · tauto
        · rintro ⟨hpM, hp⟩
          refine ⟨⟨hpM, ?_⟩, hp⟩
          intro hpl
          have hpc := Finset.mem_Icc.mp (Finset.mem_filter.mp hpl).2
          have hpn := Finset.mem_Icc.mp hp
          omega
      rw [heq]
      exact (h n hnC).2
  · have he : C = ∅ := Finset.not_nonempty_iff_eq_empty.mp hc
    simp [he]

end OMA.CentralPrimeDensity

namespace OMA.CentralPrimeDensity

open Filter Finset OMA.S_mo_134081 OMA.CentralPrimeSieve
open scoped Topology Classical

private lemma count_short_primes {x H : ℕ} (hx : 1000000 ^ 4 ≤ x)
    (hlog : Real.log (x : ℝ) ^ 2 ≤ x) :
    ((shortPrimes x H).card : ℝ) ≤ 200 * (x : ℝ) / Real.log (x : ℝ) ^ 2 * (H : ℝ) ^ 3 := by
  have hx1 : (1 : ℝ) < x := by exact_mod_cast (show 1 < x by omega)
  have hlogpos := Real.log_pos hx1
  have hpair : ∀ d ∈ Finset.Icc 1 H,
      (((Finset.Icc 1 x).filter (fun p => p.Prime ∧ (p + d).Prime)).card : ℝ) ≤
      200 * (x : ℝ) / Real.log (x : ℝ) ^ 2 * (H : ℝ) ^ 2 := by
    intro d hd
    have hdpos : 0 < d := (Finset.mem_Icc.mp hd).1
    have hH : (1 : ℝ) ≤ H := by exact_mod_cast ((Finset.mem_Icc.mp hd).1.trans (Finset.mem_Icc.mp hd).2)
    by_cases hdEven : Even d
    · refine (selberg_shifted_primes x d hx hdpos hdEven).trans ?_
      have hd1 : (1 : ℝ) ≤ d.totient := by
        exact_mod_cast (Nat.totient_pos.mpr hdpos)
      have hratio : (d : ℝ) / (d.totient : ℝ) ≤ H := by
        apply (div_le_iff₀ (by linarith)).mpr
        calc
          (d : ℝ) ≤ H := by exact_mod_cast (Finset.mem_Icc.mp hd).2
          _ ≤ (H : ℝ) * (d.totient : ℝ) := by
            simpa using (mul_le_mul_of_nonneg_left hd1 (by positivity : (0 : ℝ) ≤ H))
      gcongr
    · have he : ∀ p, p.Prime → (p + d).Prime → p = 2 := by
        intro p hp hp'
        by_contra hne
        have hodd := hp.odd_of_ne_two hne
        have hodd' : Odd (p + d) := hp'.odd_of_ne_two (by have := hp.two_le; omega)
        apply hdEven
        obtain ⟨a, ha⟩ := hodd
        obtain ⟨b, hb⟩ := hodd'
        exact ⟨b-a, by omega⟩
      have hc : ((Finset.Icc 1 x).filter (fun p => p.Prime ∧ (p + d).Prime)).card ≤ 1 := by
        simpa using (Finset.card_le_card (t := {2}) (by
          intro p hp
          exact Finset.mem_singleton.mpr (he p (Finset.mem_filter.mp hp).2.1 (Finset.mem_filter.mp hp).2.2)))
      have hxlog : (1 : ℝ) ≤ 200 * (x : ℝ) / Real.log (x : ℝ) ^ 2 := by
        rw [le_div_iff₀ (sq_pos_of_pos hlogpos)]
        linarith
      have hsq : (1 : ℝ) ≤ (H : ℝ) ^ 2 := by nlinarith
      exact (show (((Finset.Icc 1 x).filter (fun p => p.Prime ∧ (p + d).Prime)).card : ℝ) ≤ 1 by
        exact_mod_cast hc).trans (by
          simpa using (mul_le_mul hxlog hsq (by norm_num) (by positivity)))
  calc
    ((shortPrimes x H).card : ℝ) ≤
        ∑ d ∈ Finset.Icc 1 H, (((Finset.Icc 1 x).filter (fun p => p.Prime ∧ (p+d).Prime)).card : ℝ) := by
      exact_mod_cast (Finset.card_biUnion_le (s := Finset.Icc 1 H)
        (t := fun d => (Finset.Icc 1 x).filter (fun p => p.Prime ∧ (p+d).Prime)))
    _ ≤ ∑ _d ∈ Finset.Icc 1 H, 200 * (x : ℝ) / Real.log (x : ℝ) ^ 2 * (H : ℝ) ^ 2 :=
      Finset.sum_le_sum hpair
    _ = 200 * (x : ℝ) / Real.log (x : ℝ) ^ 2 * (H : ℝ) ^ 3 := by
      have hc : (Finset.Icc 1 H).card = H := by rw [Nat.card_Icc]; omega
      rw [Finset.sum_const, hc, nsmul_eq_mul]
      ring

private noncomputable def smallComposite (x : ℕ) : Finset ℕ :=
  (Finset.Icc 3 x).filter (fun n => ¬ n.Prime ∧ σ n ≤ 1 / 8)

private lemma upper_radius_average (G : Goldbach) {n x : ℕ} (hn : n ∈ smallComposite x) :
    ρ n ≤ Real.log (x : ℝ) ^ (1 / 8 : ℝ) := by
  obtain ⟨hnI, hnP, hnσ⟩ := Finset.mem_filter.mp hn
  obtain ⟨hn3, hnx⟩ := Finset.mem_Icc.mp hnI
  obtain ⟨hr, _, hk, _⟩ := radius_data G (by omega) hnP
  have hρ : 0 < ρ n := by
    unfold ρ
    exact div_pos (mul_pos (by norm_num) (by exact_mod_cast hr)) (by exact_mod_cast hk)
  have hlogn := one_lt_log hn3
  have hloglog : 0 < Real.log (Real.log (n : ℝ)) := Real.log_pos hlogn
  have hnlog : Real.log (ρ n) ≤ (1 / 8 : ℝ) * Real.log (Real.log (n : ℝ)) :=
    (div_le_iff₀ hloglog).mp hnσ
  rw [← Real.log_rpow (by linarith : 0 < Real.log (n : ℝ))] at hnlog
  have hnR : (n : ℝ) ≤ x := by exact_mod_cast hnx
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  exact ((Real.log_le_log_iff hρ (Real.rpow_pos_of_pos (by linarith) _)).mp hnlog).trans
    (Real.rpow_le_rpow (by linarith) (Real.log_le_log hnpos hnR) (by norm_num))

private lemma small_composite_bound (G : Goldbach) :
    ∀ c : ℝ, 0 < c → ∀ᶠ x : ℕ in atTop,
      ((smallComposite x).card : ℝ) * Real.log (x : ℝ) ≤ c * (x : ℝ) := by
  intro c hc
  let U : ℕ → ℝ := fun x => Real.log (x : ℝ) ^ (1 / 8 : ℝ)
  have hlogTop : Tendsto (fun x : ℕ => Real.log (x : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hU : Tendsto U atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 8)).comp hlogTop
  have hlogSquare : ∀ᶠ y : ℝ in atTop, Real.log y ^ 2 ≤ y := by
    filter_upwards [((Real.isLittleO_pow_log_id_atTop (n := 2)).def
        (c := 1) (by norm_num)), eventually_ge_atTop (0 : ℝ)] with y hy hy0
    change ‖Real.log y ^ 2‖ ≤ (1 : ℝ) * ‖y‖ at hy
    simpa only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (Real.log y)),
      abs_of_nonneg hy0, one_mul] using hy
  obtain ⟨Y, hY⟩ := eventually_atTop.mp hlogSquare
  filter_upwards [eventually_ge_atTop (1000000 ^ 4 : ℕ), eventually_ge_atTop ⌈Y⌉₊,
    (tendsto_atTop.mp hU) 1, (tendsto_atTop.mp hU) (716800 / c)] with x hx hxY hu1 huC
  let H := 2 * ⌈U x⌉₊
  have hHlow : 2 * U x ≤ (H : ℝ) := by
    dsimp [H]
    push_cast
    exact mul_le_mul_of_nonneg_left (Nat.le_ceil _) (by norm_num)
  have hHhigh : (H : ℝ) ≤ 4 * U x := by
    have hceil := Nat.ceil_lt_add_one (show 0 ≤ U x by linarith)
    dsimp [H]
    push_cast
    linarith
  have hHpos : 0 < H := by
    have : (0 : ℝ) < H := by linarith
    exact_mod_cast this
  have hlocal : ∀ n ∈ smallComposite x, 0 < r₀ n ∧
      r₀ n ≤ H * ((shortPrimes (2*x) H).filter
        (fun p => p ∈ Finset.Icc (n - r₀ n) (n + r₀ n))).card := by
    intro n hn
    obtain ⟨hnI, hnP, _⟩ := Finset.mem_filter.mp hn
    obtain ⟨hn3, hnx⟩ := Finset.mem_Icc.mp hnI
    obtain ⟨hr, hrl, hk, _⟩ := radius_data G (by omega) hnP
    obtain ⟨_, ha, _⟩ := smallRadius G (by omega : 2 ≤ n)
    have hρ := upper_radius_average G hn
    have hkR : (0 : ℝ) < k₀ n := by exact_mod_cast hk
    have hρ' : (2 * (r₀ n : ℝ)) / (k₀ n : ℝ) ≤ (H : ℝ) / 2 := by
      change ρ n ≤ _
      exact hρ.trans (by dsimp [U] at hHlow; linarith)
    have h2rR := (div_le_iff₀ hkR).mp hρ'
    have h2r : 2 * (2 * r₀ n) ≤ H * k₀ n := by
      exact_mod_cast (show 2 * (2 * (r₀ n : ℝ)) ≤ (H : ℝ) * (k₀ n : ℝ) by linarith)
    have hdense : 2 * ((n + r₀ n) - (n - r₀ n)) ≤ H * ((n + r₀ n).primeCounting -
        (n - r₀ n).primeCounting) := by
      rw [show n + r₀ n - (n - r₀ n) = 2 * r₀ n by omega, ← k₀]
      exact h2r
    have hm := local_short_primes ha (show n - r₀ n ≤ n + r₀ n by omega)
      (show n + r₀ n ≤ 2*x by omega) hHpos hdense
    exact ⟨hr, (show r₀ n ≤ (n + r₀ n) - (n - r₀ n) by omega).trans hm⟩
  have hgeom := card_centers_le (smallComposite x) (shortPrimes (2*x) H) r₀ H hlocal
  have hgeomR : ((smallComposite x).card : ℝ) ≤
      7 * ((H : ℝ) * ((shortPrimes (2*x) H).card : ℝ)) := by exact_mod_cast hgeom
  have hxR : (0 : ℝ) < x := by exact_mod_cast (show 0 < x by omega)
  have hlogx := one_lt_log (show 3 ≤ x by omega)
  have hlog2x : Real.log (x : ℝ) ≤ Real.log ((2*x : ℕ) : ℝ) :=
    Real.log_le_log hxR (by exact_mod_cast (show x ≤ 2*x by omega))
  have hlogs : Real.log ((2*x : ℕ) : ℝ) ^ 2 ≤ ((2*x : ℕ) : ℝ) :=
    hY _ ((Nat.le_ceil Y).trans (by exact_mod_cast (show ⌈Y⌉₊ ≤ 2*x by omega)))
  have hs := count_short_primes (show 1000000 ^ 4 ≤ 2*x by omega) hlogs (H := H)
  have hs' : ((shortPrimes (2*x) H).card : ℝ) ≤
      400 * (x : ℝ) / (Real.log (x : ℝ)) ^ 2 * (H : ℝ) ^ 3 := by
    refine hs.trans ?_
    push_cast
    rw [show (200 : ℝ) * (2 * x) = 400 * x by ring]
    gcongr
    linarith
  have hcombine : ((smallComposite x).card : ℝ) ≤
      2800 * (x : ℝ) / Real.log (x : ℝ) ^ 2 * (H : ℝ) ^ 4 := by
    refine hgeomR.trans ?_
    calc
      7 * ((H : ℝ) * ((shortPrimes (2*x) H).card : ℝ)) ≤
          7 * ((H : ℝ) * (400 * (x : ℝ) / Real.log (x : ℝ) ^ 2 * (H : ℝ) ^ 3)) := by gcongr
      _ = _ := by ring
  have hU8 : (U x) ^ 8 = Real.log (x : ℝ) := by
    dsimp [U]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith : 0 ≤ Real.log (x : ℝ))]
    norm_num
  have hH4 : (H : ℝ) ^ 4 ≤ 256 * (U x) ^ 4 := by
    calc
      (H : ℝ) ^ 4 ≤ (4 * U x) ^ 4 := by gcongr
      _ = _ := by ring
  have hlogpos : 0 < Real.log (x : ℝ) := by linarith
  have hu4 : U x ≤ (U x) ^ 4 := by
    have H1 : 1 ≤ (U x) ^ 3 := one_le_pow₀ hu1
    calc
      U x = U x * 1 := by ring
      _ ≤ U x * (U x) ^ 3 := by gcongr
      _ = _ := by ring
  have hcoeff : 2800 * (H : ℝ) ^ 4 ≤ c * Real.log (x : ℝ) := by
    have huC' : 716800 ≤ c * (U x) ^ 4 :=
      by simpa [mul_comm] using (div_le_iff₀ hc).mp (huC.trans hu4)
    calc
      2800 * (H : ℝ) ^ 4 ≤ 2800 * (256 * (U x) ^ 4) := by gcongr
      _ = 716800 * (U x) ^ 4 := by ring
      _ ≤ (c * (U x) ^ 4) * (U x) ^ 4 := by gcongr
      _ = c * Real.log (x : ℝ) := by rw [← hU8]; ring
  have hmain : ((smallComposite x).card : ℝ) ≤ c * (x : ℝ) / Real.log (x : ℝ) := by
    refine hcombine.trans ?_
    calc
      2800 * (x : ℝ) / Real.log (x : ℝ) ^ 2 * (H : ℝ) ^ 4 =
          (2800 * (H : ℝ) ^ 4) * (x : ℝ) / Real.log (x : ℝ) ^ 2 := by ring
      _ ≤ (c * Real.log (x : ℝ)) * (x : ℝ) / Real.log (x : ℝ) ^ 2 := by gcongr
      _ = _ := by field_simp
  exact (le_div_iff₀ hlogpos).mp hmain

end OMA.CentralPrimeDensity

namespace OMA.CentralPrimeDensity

open Filter Finset OMA.S_mo_134081 OMA.CentralPrimeSieve
open scoped Topology Classical

private lemma prime_bounds (x : ℕ) (hx : 2 ^ 20 ≤ x) :
    0.6 * (x : ℝ) ≤ (x.primeCounting : ℝ) * Real.log (x : ℝ) ∧
      (x.primeCounting : ℝ) * Real.log (x : ℝ) ≤ 3 * (x : ℝ) := by
  have he : primesUpTo x = x.primesLE := by
    rw [← icc_prime_eq]
    ext p
    simp only [primesUpTo, Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
    constructor
    · rintro ⟨hp, hprime⟩
      exact ⟨⟨hprime.pos, by omega⟩, hprime⟩
    · rintro ⟨⟨_, hp⟩, hprime⟩
      exact ⟨by omega, hprime⟩
  have hlog : 0 < Real.log (x : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < x by omega))
  have hlo := pi_lower x hx
  have hhi := pi_upper x hx
  rw [he, Nat.primesLE_card_eq_primeCounting] at hlo hhi
  exact ⟨(div_le_iff₀ hlog).mp hlo, (le_div_iff₀ hlog).mp hhi⟩

private lemma sigma_limsup_lower (G : Goldbach) {b : ℝ}
    (hb : limsup (fun n => (σ n : EReal)) atTop = b) : 1 / 8 ≤ b := by
  by_contra! hb'
  have hbE : (b : EReal) < ((1 / 8 : ℝ) : EReal) := EReal.coe_lt_coe_iff.mpr hb'
  have hev := eventually_lt_of_limsup_lt (hb.trans_lt hbE)
    (show IsBoundedUnder (· ≤ ·) atTop (fun n => (σ n : EReal)) from
      ⟨⊤, Eventually.of_forall fun _ => le_top⟩)
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  let m := max N 3
  have hlarge : ∀ᶠ x : ℕ in atTop, 9 ≤ Real.log (x : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 9
  obtain ⟨x, hx, hxm, hlog, hsmall⟩ := ((eventually_ge_atTop (2 ^ 20 : ℕ)).and
    ((eventually_ge_atTop (2 * m)).and (hlarge.and (small_composite_bound G 1 zero_lt_one)))).exists
  have hsub : Finset.Icc m x ⊆ x.primesLE ∪ smallComposite x := by
    intro n hn
    obtain ⟨hnm, hnx⟩ := Finset.mem_Icc.mp hn
    have hn3 : 3 ≤ n := (le_max_right _ _).trans hnm
    by_cases hp : n.Prime
    · exact Finset.mem_union_left _ (Nat.mem_primesLE.mpr ⟨hnx, hp⟩)
    · apply Finset.mem_union_right
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hn3, hnx⟩, hp,
        (EReal.coe_lt_coe_iff.mp (hN n ((le_max_left _ _).trans hnm))).le⟩
  have hcard := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  rw [Nat.primesLE_card_eq_primeCounting, Nat.card_Icc] at hcard
  have hxle : x ≤ 2 * (x.primeCounting + (smallComposite x).card) := by omega
  have hxR : 0 < (x : ℝ) := by exact_mod_cast (show 0 < x by omega)
  have hxleR : (x : ℝ) ≤ 2 * ((x.primeCounting : ℝ) + ((smallComposite x).card : ℝ)) := by
    exact_mod_cast hxle
  have h9 := mul_le_mul_of_nonneg_left hlog hxR.le
  have hxlog := mul_le_mul_of_nonneg_right hxleR (show 0 ≤ Real.log (x : ℝ) by linarith)
  linarith [(prime_bounds x hx).2]

private noncomputable def band (ε : ℝ) (x : ℕ) (s : ℝ) : Finset ℕ :=
  haveI := Classical.decPred (fun n : ℕ => σ n ∈ Set.Ioo (s - ε) (s + ε))
  (Finset.Icc 1 x).filter fun n => σ n ∈ Set.Ioo (s - ε) (s + ε)

private lemma mem_band {ε : ℝ} {x : ℕ} {s : ℝ} {n : ℕ} :
    n ∈ band ε x s ↔ n ∈ Finset.Icc 1 x ∧ σ n ∈ Set.Ioo (s - ε) (s + ε) := by
  letI := Classical.decPred (fun n : ℕ => σ n ∈ Set.Ioo (s - ε) (s + ε))
  exact Finset.mem_filter

private lemma delta_eq (ε : ℝ) (x : ℕ) (s : ℝ) :
    δ ε x s = ((band ε x s).card : ℝ) / (x : ℝ) := rfl

private lemma prime_band {ε : ℝ} (hε : 0 < ε) (x : ℕ) :
    x.primeCounting ≤ (band ε x 0).card := by
  rw [← Nat.primesLE_card_eq_primeCounting, ← icc_prime_eq]
  apply Finset.card_le_card
  intro n hn
  obtain ⟨hI, hp⟩ := Finset.mem_filter.mp hn
  apply mem_band.mpr
  refine ⟨hI, ?_⟩
  rw [prime_sigma hp]
  constructor <;> linarith

private lemma band_subset_small {ε : ℝ} (hε : ε < 1 / 64) (x : ℕ) :
    band ε x (1 / 32) ⊆ smallComposite x := by
  intro n hn
  obtain ⟨hI, hσ⟩ := mem_band.mp hn
  obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hI
  have hs : 0 < σ n := lt_trans (by linarith) hσ.1
  have hn3 : 3 ≤ n := by
    by_contra! h
    have hn12 : n = 1 ∨ n = 2 := by omega
    have hz : σ n = 0 := by
      rcases hn12 with rfl | rfl
      · simp [σ]
      · exact prime_sigma Nat.prime_two
    linarith
  exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hn3, hhi⟩,
    fun hp => (ne_of_gt hs) (prime_sigma hp), by linarith [hσ.2]⟩

private lemma density_incompatible (G : Goldbach) {b : ℝ}
    (hb : limsup (fun n => (σ n : EReal)) atTop = b)
    (hS : SymmetricDensityConjecture 0 b) (hI : IncreasingDensityConjecture 0 b) :
    False := by
  have hbl := sigma_limsup_lower G hb
  let s : ℝ := 1 / 32
  have hs : s ∈ Set.Ioo (0 : ℝ) b := ⟨by dsimp [s]; norm_num, by dsimp [s]; linarith⟩
  obtain ⟨LS, hSL, hS1⟩ := hS s hs
  obtain ⟨LI, l, hIL, hIl, hl⟩ := hI 0 s le_rfl hs.1.le (by dsimp [s]; linarith)
  have hLS : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), (1 / 2 : ℝ) ≤ LS ε :=
    hS1.eventually_const_le (by norm_num)
  have hLI : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), LI ε < 2 :=
    hIl.eventually_lt_const (by linarith)
  have hsmall : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), ε ∈ Set.Ioo (0 : ℝ) (1 / 64) :=
    Ioo_mem_nhdsGT (by norm_num)
  obtain ⟨ε, hε, hSε, hLSε, hIε, hLIε⟩ :=
    (hsmall.and (hSL.and (hLS.and (hIL.and hLI)))).exists
  have hSx := hSε.eventually_const_le (show (1 / 4 : ℝ) < LS ε by linarith)
  have hIx := hIε.eventually_lt_const hLIε
  obtain ⟨x, hx, hsmallx, hSx, hIx⟩ := ((eventually_ge_atTop (2 ^ 20 : ℕ)).and
    ((small_composite_bound G (1 / 10) (by norm_num)).and (hSx.and hIx))).exists
  have hpos : 0 < δ ε x s := by
    have hnn : 0 ≤ δ ε x s := by rw [delta_eq]; positivity
    have hne : δ ε x s ≠ 0 := by
      intro he
      rw [he, zero_div] at hSx
      norm_num at hSx
    exact lt_of_le_of_ne hnn hne.symm
  have hlog : 0 < Real.log (x : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < x by omega))
  have hsC : ((band ε x s).card : ℝ) ≤ ((smallComposite x).card : ℝ) :=
    by exact_mod_cast Finset.card_le_card (band_subset_small hε.2 x)
  have hpC : (x.primeCounting : ℝ) ≤ ((band ε x 0).card : ℝ) :=
    by exact_mod_cast prime_band hε.1 x
  have hslog := mul_le_mul_of_nonneg_right hsC hlog.le
  have hplog := mul_le_mul_of_nonneg_right hpC hlog.le
  have hxR : 0 ≤ (x : ℝ) := Nat.cast_nonneg _
  have hscaled : (2 * ((band ε x s).card : ℝ)) * Real.log (x : ℝ) ≤
      ((band ε x 0).card : ℝ) * Real.log (x : ℝ) := by
    linarith [(prime_bounds x hx).1]
  have hcounts := le_of_mul_le_mul_right hscaled hlog
  have hδ : 2 * δ ε x s ≤ δ ε x 0 := by
    simp only [delta_eq, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right hcounts hxR
  have hquot : (2 : ℝ) ≤ δ ε x 0 / δ ε x s :=
    (le_div_iff₀ hpos).mpr hδ
  exact (not_lt_of_ge hquot) hIx

end OMA.CentralPrimeDensity

open OMA.S_mo_134081 OMA.CentralPrimeDensity Filter in
theorem OMA.solution : type_of% @OMA.S_mo_134081.main := by
  intro G _ h
  obtain ⟨a, b, ha, hb, hS, hI⟩ := h
  have haE : (a : EReal) = 0 := ha.symm.trans (sigma_liminf_zero G)
  have ha0 : a = 0 := by exact_mod_cast haE
  subst a
  exact (density_incompatible G hb hS hI).elim
