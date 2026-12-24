import OMAReductions.R_Erdos5_erdos_5_variants_hildebrand_maier_measure_R2_H1_R1
import Mathlib

/-!
# Proof of R2.H1.R1.H2 for Erdős Problem 5 (Hildebrand–Maier shifted window)

Constructs the shifted reduced-residue window `[c, c + w)` inside `[0, 2q)` for
large primorials `q = primorial z` via a fixed density-killing prime set `P_kill`
and an unweighted CRT second-moment sieve on subintervals.
-/

namespace OMA.P_Erdos5_R2_H1_R1_H2

open Finset Filter Real
open scoped Topology Classical

/- ## Block 1: Two-sided `φ(primorial z) / primorial z` bounds -/

private lemma totient_prod_primes_div (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    (((∏ p ∈ P, p).totient : ℕ) : ℝ) / ((∏ p ∈ P, p : ℕ) : ℝ) =
      ∏ p ∈ P, (1 - 1 / (p : ℝ)) := by
  classical
  induction P using Finset.induction_on with
  | empty => simp
  | insert q P hq ih =>
    have hqP : q.Prime := hP q (Finset.mem_insert_self q P)
    have hP' : ∀ p ∈ P, p.Prime := fun p hp => hP p (Finset.mem_insert_of_mem hp)
    have hcop : q.Coprime (∏ p ∈ P, p) := by
      refine Nat.Coprime.prod_right fun p hp => ?_
      exact (Nat.coprime_primes hqP (hP' p hp)).mpr (fun h => hq (h ▸ hp))
    rw [Finset.prod_insert hq, Nat.totient_mul hcop, Nat.totient_prime hqP, Finset.prod_insert hq]
    rw [Nat.cast_mul, Nat.cast_mul, mul_div_mul_comm, ih hP']
    congr 1
    have hqpos : (0 : ℝ) < q := by exact_mod_cast hqP.pos
    rw [Nat.cast_sub hqP.one_le, Nat.cast_one]
    field_simp

private lemma totient_primorial_div (z : ℕ) :
    ((primorial z).totient : ℝ) / (primorial z : ℝ) =
      ∏ p ∈ z.primesLE, (1 - 1 / (p : ℝ)) := by
  rw [primorial_eq_prod_primesLE]
  exact totient_prod_primes_div z.primesLE (fun p hp => Nat.prime_of_mem_primesLE hp)

private lemma geom_sum_le_inv_one_sub {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) (n : ℕ) :
    ∑ k ∈ Finset.range n, x ^ k ≤ (1 - x)⁻¹ := by
  have hpos : 0 < 1 - x := sub_pos.mpr hx1
  rw [← one_div, le_div_iff₀ hpos]
  have hm := geom_sum_mul x n
  have h1 : (∑ k ∈ Finset.range n, x ^ k) * (1 - x) = 1 - x ^ n := by linarith
  rw [h1]
  have : 0 ≤ x ^ n := pow_nonneg hx0 n
  linarith

private lemma sum_image_le_sum {α β : Type*} [DecidableEq β] (T : Finset α) (f : α → β)
    (g : β → ℝ) (hg : ∀ b, 0 ≤ g b) :
    ∑ b ∈ T.image f, g b ≤ ∑ a ∈ T, g (f a) := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert a T ha ih =>
    rw [Finset.image_insert, Finset.sum_insert ha]
    by_cases h : f a ∈ T.image f
    · rw [Finset.insert_eq_of_mem h]
      linarith [hg (f a)]
    · rw [Finset.sum_insert h]
      linarith

private lemma sum_Icc_filter_inv_le_prod_geom (z : ℕ) (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    ∑ n ∈ (Finset.Icc 1 z).filter (fun n => n.primeFactors ⊆ P), (1 / (n : ℝ)) ≤
      ∏ p ∈ P, ∑ k ∈ Finset.range (z + 1), (1 / (p : ℝ)) ^ k := by
  induction P using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    have hsub : (Finset.Icc 1 z).filter (fun n => n.primeFactors ⊆ ∅) ⊆ {1} := by
      intro n hn
      obtain ⟨hn_Icc, hn_pf⟩ := Finset.mem_filter.mp hn
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn_Icc).1
      rw [Finset.subset_empty] at hn_pf
      have heq : n = 1 := by
        rw [← Nat.prod_factorization_pow_eq_self (by omega : n ≠ 0), Finsupp.prod,
          Nat.support_factorization, hn_pf, Finset.prod_empty]
      exact Finset.mem_singleton.mpr heq
    calc ∑ n ∈ (Finset.Icc 1 z).filter (fun n => n.primeFactors ⊆ ∅), (1 / (n : ℝ))
        ≤ ∑ n ∈ ({1} : Finset ℕ), (1 / (n : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ = 1 := by norm_num
  | insert q P hq ih =>
    have hqP : q.Prime := hP q (Finset.mem_insert_self q P)
    have hP' : ∀ p ∈ P, p.Prime := fun p hp => hP p (Finset.mem_insert_of_mem hp)
    have ih' := ih hP'
    let S_P := (Finset.Icc 1 z).filter (fun m => m.primeFactors ⊆ P)
    let S_qP := (Finset.Icc 1 z).filter (fun n => n.primeFactors ⊆ insert q P)
    let T := Finset.range (z + 1) ×ˢ S_P
    let f (km : ℕ × ℕ) : ℕ := q ^ km.1 * km.2
    have hsub : S_qP ⊆ T.image f := by
      intro n hn
      obtain ⟨hn_Icc, hn_pf⟩ := Finset.mem_filter.mp hn
      obtain ⟨hn1, hnz⟩ := Finset.mem_Icc.mp hn_Icc
      let k := n.factorization q
      let m := n / q ^ k
      have hdvd : q ^ k ∣ n := Nat.ordProj_dvd n q
      have hmul : q ^ k * m = n := Nat.mul_div_cancel' hdvd
      have hk_le : k ≤ z := by
        have h1 : q ^ k ≤ z := (Nat.le_of_dvd (by omega) hdvd).trans hnz
        have h2 : 2 ^ k ≤ q ^ k := Nat.pow_le_pow_left hqP.two_le k
        have hlt : k < 2 ^ k := Nat.lt_two_pow_self
        exact Nat.le_of_lt (hlt.trans_le (h2.trans h1))
      have hm_pos : 1 ≤ m :=
        Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) (pow_pos hqP.pos k)
      have hm_le : m ≤ z := (Nat.div_le_self n (q ^ k)).trans hnz
      have hm_ndvd : ¬ q ∣ m := by
        intro hqm
        have hpow_dvd : q ^ (k + 1) ∣ n := by
          rw [pow_succ, ← hmul]
          exact mul_dvd_mul_left (q ^ k) hqm
        have hle := (hqP.pow_dvd_iff_le_factorization (by omega)).mp hpow_dvd
        omega
      have hm_pf : m.primeFactors ⊆ P := by
        intro p hp
        have hpp := Nat.prime_of_mem_primeFactors hp
        have hpm : p ∣ m := Nat.dvd_of_mem_primeFactors hp
        have hpn : p ∣ n := hpm.trans (dvd_mul_left m (q ^ k) |>.trans hmul.dvd)
        have hp_in := hn_pf (Nat.mem_primeFactors.mpr ⟨hpp, hpn, by omega⟩)
        rcases Finset.mem_insert.mp hp_in with rfl | hpP
        · exact (hm_ndvd hpm).elim
        · exact hpP
      exact Finset.mem_image.mpr ⟨(k, m),
        Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hk_le),
          Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm_pos, hm_le⟩, hm_pf⟩⟩, hmul⟩
    calc ∑ n ∈ S_qP, (1 / (n : ℝ))
        ≤ ∑ n ∈ T.image f, (1 / (n : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ ≤ ∑ km ∈ T, (1 / ((f km : ℕ) : ℝ)) := sum_image_le_sum T f _ (fun _ => by positivity)
      _ = (∑ k ∈ Finset.range (z + 1), (1 / (q : ℝ)) ^ k) * (∑ m ∈ S_P, (1 / (m : ℝ))) := by
          rw [Finset.sum_product, Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ => ?_
          dsimp [f]
          push_cast
          ring
      _ ≤ (∑ k ∈ Finset.range (z + 1), (1 / (q : ℝ)) ^ k) *
            ∏ p ∈ P, ∑ k ∈ Finset.range (z + 1), (1 / (p : ℝ)) ^ k :=
          mul_le_mul_of_nonneg_left ih' (Finset.sum_nonneg fun _ _ => by positivity)
      _ = ∏ p ∈ insert q P, ∑ k ∈ Finset.range (z + 1), (1 / (p : ℝ)) ^ k := by
          rw [Finset.prod_insert hq]

private lemma totient_primorial_div_le {z : ℕ} (hz : 2 ≤ z) :
    ((primorial z).totient : ℝ) / (primorial z : ℝ) ≤ 1 / Real.log (z : ℝ) := by
  rw [totient_primorial_div]
  have hprod_pos : 0 < ∏ p ∈ z.primesLE, (1 - 1 / (p : ℝ)) := by
    refine Finset.prod_pos fun p hp => ?_
    have hp1 : (1 : ℝ) < p := by exact_mod_cast (Nat.prime_of_mem_primesLE hp).one_lt
    exact sub_pos.mpr ((div_lt_one (by linarith)).mpr hp1)
  have hlogz : 0 < Real.log (z : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < z))
  suffices hinv : Real.log (z : ℝ) ≤ (∏ p ∈ z.primesLE, (1 - 1 / (p : ℝ)))⁻¹ by
    rw [le_div_iff₀ hlogz]
    have hmul := mul_le_mul_of_nonneg_right hinv hprod_pos.le
    rw [inv_mul_cancel₀ hprod_pos.ne'] at hmul
    simpa [mul_comm] using hmul
  have hgeom : ∏ p ∈ z.primesLE, (∑ k ∈ Finset.range (z + 1), (1 / (p : ℝ)) ^ k) ≤
      (∏ p ∈ z.primesLE, (1 - 1 / (p : ℝ)))⁻¹ := by
    rw [← Finset.prod_inv_distrib]
    refine Finset.prod_le_prod (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity) ?_
    intro p hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primesLE hp).two_le
    exact geom_sum_le_inv_one_sub (by positivity) ((div_lt_one (by linarith)).mpr (by linarith)) (z + 1)
  have hfilt : (Finset.Icc 1 z).filter (fun n => n.primeFactors ⊆ z.primesLE) = Finset.Icc 1 z := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_Icc, and_iff_left_iff_imp]
    intro ⟨hn1, hnz⟩ p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    exact Nat.mem_primesLE.mpr
      ⟨(Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp)).trans hnz, hpp⟩
  have hharm : ∑ n ∈ Finset.Icc 1 z, (1 / (n : ℝ)) ≤
      ∏ p ∈ z.primesLE, (∑ k ∈ Finset.range (z + 1), (1 / (p : ℝ)) ^ k) := by
    rw [← hfilt]
    exact sum_Icc_filter_inv_le_prod_geom z z.primesLE (fun p hp => Nat.prime_of_mem_primesLE hp)
  have hlog_le : Real.log (z : ℝ) ≤ ∑ n ∈ Finset.Icc 1 z, (1 / (n : ℝ)) := by
    have h1 : Real.log (z : ℝ) ≤ Real.log ((z + 1 : ℕ) : ℝ) :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < z)) (by exact_mod_cast Nat.le_succ z)
    have h2 : Real.log ((z + 1 : ℕ) : ℝ) ≤ (harmonic z : ℝ) := log_add_one_le_harmonic z
    have h3 : (harmonic z : ℝ) = ∑ n ∈ Finset.Icc 1 z, (1 / (n : ℝ)) := by
      simp [harmonic_eq_sum_Icc, one_div]
    linarith
  exact hlog_le.trans (hharm.trans hgeom)

private lemma log_factorial_eq_sum_primesLE (n : ℕ) :
    Real.log (n.factorial : ℝ) =
      ∑ p ∈ Nat.primesLE n, ((n.factorial).factorization p : ℝ) * Real.log p := by
  rw [Real.log_nat_eq_sum_factorization, Finsupp.sum]
  apply Finset.sum_subset
  · intro p hp
    rw [Nat.support_factorization] at hp
    rw [Nat.mem_primesLE]
    have hpp := Nat.prime_of_mem_primeFactors hp
    exact ⟨(hpp.dvd_factorial).mp (Nat.dvd_of_mem_primeFactors hp), hpp⟩
  · intro p _ hp
    rw [Finsupp.notMem_support_iff] at hp
    simp [hp]

private lemma div_le_factorization_factorial {p : ℕ} (hp : p.Prime) (n : ℕ) :
    n / p ≤ (n.factorial).factorization p := by
  rw [Nat.factorization_factorial hp (b := n + 1) (Nat.lt_succ_of_le (Nat.log_le_self p n))]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have h1 : 1 ∈ Finset.Ico 1 (n + 1) := by rw [Finset.mem_Ico]; omega
    have := Finset.single_le_sum (f := fun i => n / p ^ i) (fun i _ => Nat.zero_le _) h1
    simpa using this

private lemma mertens_first_upper_explicit (n : ℕ) (hn : 1 ≤ n) :
    ∑ p ∈ Nat.primesLE n, Real.log p / p ≤ Real.log n + Real.log 4 := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : Real.log (n.factorial : ℝ) ≤ n * Real.log n := by
    rw [← Real.log_pow]
    apply Real.log_le_log
    · exact_mod_cast Nat.factorial_pos n
    · exact_mod_cast Nat.factorial_le_pow n
  have h2 : ∑ p ∈ Nat.primesLE n, ((n : ℝ) / p - 1) * Real.log p
      ≤ Real.log (n.factorial : ℝ) := by
    rw [log_factorial_eq_sum_primesLE]
    apply Finset.sum_le_sum
    intro p hp
    have hpp := Nat.prime_of_mem_primesLE hp
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hpp.pos
    have hlog : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hpp.one_le)
    apply mul_le_mul_of_nonneg_right _ hlog
    have h3 : ((n / p : ℕ) : ℝ) ≤ ((n.factorial).factorization p : ℝ) := by
      exact_mod_cast div_le_factorization_factorial hpp n
    have h4 : (n : ℝ) < ((n / p : ℕ) : ℝ) * p + p := by
      exact_mod_cast Nat.lt_div_mul_add hpp.pos
    have h5 : (n : ℝ) / p < ((n / p : ℕ) : ℝ) + 1 := by
      rw [div_lt_iff₀ hp0]; linarith
    linarith
  have h6 : ∑ p ∈ Nat.primesLE n, ((n : ℝ) / p - 1) * Real.log p
      = n * ∑ p ∈ Nat.primesLE n, Real.log p / p - ∑ p ∈ Nat.primesLE n, Real.log p := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ => by ring
  have h7 : ∑ p ∈ Nat.primesLE n, Real.log p ≤ Real.log 4 * n := by
    rw [← Chebyshev.theta_eq_sum_primesLE_log]
    exact Chebyshev.theta_le_log4_mul_x (by positivity)
  have h8 : n * ∑ p ∈ Nat.primesLE n, Real.log p / p ≤ n * (Real.log n + Real.log 4) := by
    linarith
  exact le_of_mul_le_mul_left h8 hn0

private lemma primesLE_sum_succ (f : ℕ → ℝ) (n : ℕ) :
    ∑ p ∈ Nat.primesLE (n + 1), f p
      = ∑ p ∈ Nat.primesLE n, f p + if (n + 1).Prime then f (n + 1) else 0 := by
  rw [Nat.primesLE_succ]
  split_ifs with h
  · rw [Finset.sum_insert (Nat.notMem_primesLE n)]; ring
  · simp

private lemma mertens_sum_by_parts (n : ℕ) (hn : 2 ≤ n) :
    ∑ p ∈ Nat.primesLE n, (1 : ℝ) / p
      = (∑ p ∈ Nat.primesLE n, Real.log p / p) * (1 / Real.log (n : ℝ))
        + ∑ m ∈ Finset.Ico 2 n, (∑ p ∈ Nat.primesLE m, Real.log p / p)
            * (1 / Real.log (m : ℝ) - 1 / Real.log ((m + 1 : ℕ) : ℝ)) := by
  induction n, hn using Nat.le_induction with
  | base =>
    have h2 : Nat.primesLE 2 = {2} := by decide
    have hl : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
    simp [h2]
    field_simp
  | succ n hn ih =>
    rw [primesLE_sum_succ, primesLE_sum_succ, Finset.sum_Ico_succ_top hn, ih]
    have hx : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hl : Real.log ((n + 1 : ℕ) : ℝ) ≠ 0 := by
      have h1 : (1 : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 < n + 1)
      exact (Real.log_pos h1).ne'
    split_ifs with hp
    · have e : (∑ p ∈ Nat.primesLE n, Real.log p / p
            + Real.log ((n + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) * (1 / Real.log ((n + 1 : ℕ) : ℝ))
          = (∑ p ∈ Nat.primesLE n, Real.log p / p) * (1 / Real.log ((n + 1 : ℕ) : ℝ))
            + 1 / ((n + 1 : ℕ) : ℝ) := by
        field_simp
      rw [e]; ring
    · ring

private lemma sum_one_div_primesLE_le {z : ℕ} (hz : 2 ≤ z) :
    ∑ p ∈ z.primesLE, (1 : ℝ) / p ≤ Real.log (Real.log (z : ℝ)) + 6 := by
  rw [mertens_sum_by_parts z hz]
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogz : 0 < Real.log (z : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < z))
  have hlog4_eq : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
  have hfirst : (∑ p ∈ Nat.primesLE z, Real.log p / p) * (1 / Real.log (z : ℝ)) ≤ 3 := by
    have hu := mertens_first_upper_explicit z (by omega)
    have hm1 := mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ 1 / Real.log (z : ℝ))
    have hlog2z : Real.log 2 ≤ Real.log (z : ℝ) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hz)
    have hdiv : Real.log 4 / Real.log (z : ℝ) ≤ 2 := by
      rw [hlog4_eq, div_le_iff₀ hlogz]
      linarith
    have hdiv1 : (Real.log (z : ℝ) + Real.log 4) * (1 / Real.log (z : ℝ)) =
        1 + Real.log 4 / Real.log (z : ℝ) := by
      field_simp
    linarith
  have hsec : ∑ m ∈ Finset.Ico 2 z, (∑ p ∈ Nat.primesLE m, Real.log p / p) *
      (1 / Real.log (m : ℝ) - 1 / Real.log ((m + 1 : ℕ) : ℝ)) ≤
      Real.log (Real.log (z : ℝ)) - Real.log (Real.log 2) + 2 := by
    have hterm : ∀ m ∈ Finset.Ico 2 z,
        (∑ p ∈ Nat.primesLE m, Real.log p / p) *
          (1 / Real.log (m : ℝ) - 1 / Real.log ((m + 1 : ℕ) : ℝ)) ≤
          (Real.log (Real.log ((m + 1 : ℕ) : ℝ)) - Real.log (Real.log (m : ℝ))) +
            Real.log 4 * (1 / Real.log (m : ℝ) - 1 / Real.log ((m + 1 : ℕ) : ℝ)) := by
      intro m hm
      rw [Finset.mem_Ico] at hm
      have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm.1
      have hu : 0 < Real.log (m : ℝ) := Real.log_pos (by linarith)
      have hv : 0 < Real.log ((m + 1 : ℕ) : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < m + 1))
      have huv : Real.log (m : ℝ) ≤ Real.log ((m + 1 : ℕ) : ℝ) :=
        Real.log_le_log (by linarith) (by exact_mod_cast Nat.le_succ m)
      have hdiff_nn : 0 ≤ 1 / Real.log (m : ℝ) - 1 / Real.log ((m + 1 : ℕ) : ℝ) :=
        sub_nonneg.mpr (one_div_le_one_div_of_le hu huv)
      have hmert := mertens_first_upper_explicit m (by omega)
      have hmul := mul_le_mul_of_nonneg_right hmert hdiff_nn
      have hlogstep : Real.log (m : ℝ) * (1 / Real.log (m : ℝ) - 1 / Real.log ((m + 1 : ℕ) : ℝ)) ≤
          Real.log (Real.log ((m + 1 : ℕ) : ℝ)) - Real.log (Real.log (m : ℝ)) := by
        have h1 := Real.one_sub_inv_le_log_of_pos (show 0 < Real.log ((m + 1 : ℕ) : ℝ) / Real.log (m : ℝ) by positivity)
        rw [Real.log_div hv.ne' hu.ne'] at h1
        have h2 : Real.log (m : ℝ) * (1 / Real.log (m : ℝ) - 1 / Real.log ((m + 1 : ℕ) : ℝ)) =
            1 - (Real.log ((m + 1 : ℕ) : ℝ) / Real.log (m : ℝ))⁻¹ := by
          field_simp
        linarith
      linarith [show (Real.log (m : ℝ) + Real.log 4) *
          (1 / Real.log (m : ℝ) - 1 / Real.log ((m + 1 : ℕ) : ℝ)) =
          Real.log (m : ℝ) * (1 / Real.log (m : ℝ) - 1 / Real.log ((m + 1 : ℕ) : ℝ)) +
          Real.log 4 * (1 / Real.log (m : ℝ) - 1 / Real.log ((m + 1 : ℕ) : ℝ)) by ring]
    calc ∑ m ∈ Finset.Ico 2 z, (∑ p ∈ Nat.primesLE m, Real.log p / p) *
          (1 / Real.log (m : ℝ) - 1 / Real.log ((m + 1 : ℕ) : ℝ))
        ≤ ∑ m ∈ Finset.Ico 2 z,
            ((Real.log (Real.log ((m + 1 : ℕ) : ℝ)) - Real.log (Real.log (m : ℝ))) +
              Real.log 4 * (1 / Real.log (m : ℝ) - 1 / Real.log ((m + 1 : ℕ) : ℝ))) :=
          Finset.sum_le_sum hterm
      _ = (∑ m ∈ Finset.Ico 2 z,
              (Real.log (Real.log ((m + 1 : ℕ) : ℝ)) - Real.log (Real.log (m : ℝ)))) +
            Real.log 4 * ∑ m ∈ Finset.Ico 2 z,
              (1 / Real.log (m : ℝ) - 1 / Real.log ((m + 1 : ℕ) : ℝ)) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ = (Real.log (Real.log (z : ℝ)) - Real.log (Real.log 2)) +
            Real.log 4 * (1 / Real.log 2 - 1 / Real.log (z : ℝ)) := by
          congr 1
          · rw [Finset.sum_Ico_eq_sum_range]
            have hsub := Finset.sum_range_sub (fun k : ℕ => Real.log (Real.log ((2 + k : ℕ) : ℝ))) (z - 2)
            simpa [Nat.add_sub_of_le hz, Nat.add_assoc] using hsub
          · congr 1
            rw [Finset.sum_Ico_eq_sum_range]
            have hsub := Finset.sum_range_sub' (fun k : ℕ => 1 / Real.log ((2 + k : ℕ) : ℝ)) (z - 2)
            simpa [Nat.add_sub_of_le hz, Nat.add_assoc] using hsub
      _ ≤ Real.log (Real.log (z : ℝ)) - Real.log (Real.log 2) + 2 := by
          have hlog4_pos : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
          have h1 : Real.log 4 * (1 / Real.log (z : ℝ)) ≥ 0 := by positivity
          have h2 : Real.log 4 * (1 / Real.log 2) = 2 := by rw [hlog4_eq]; field_simp
          have h3 : Real.log 4 * (1 / Real.log 2 - 1 / Real.log (z : ℝ)) =
              Real.log 4 * (1 / Real.log 2) - Real.log 4 * (1 / Real.log (z : ℝ)) := by ring
          linarith
  have hloglog2 : -Real.log (Real.log 2) ≤ 1 := by
    have hlt : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hl : Real.log (1 / 2 : ℝ) < Real.log (Real.log 2) := Real.log_lt_log (by norm_num) hlt
    rw [one_div, Real.log_inv] at hl
    linarith [Real.log_two_lt_d9]
  linarith

private lemma sum_two_div_sq_primesLE_le (z : ℕ) :
    ∑ p ∈ z.primesLE, (2 : ℝ) / (p : ℝ) ^ 2 ≤ 2 := by
  by_cases hz : 2 ≤ z
  · have hsub : z.primesLE ⊆ Finset.Icc 2 z := by
      rw [Nat.primesLE_eq_filter_Icc_two]
      exact Finset.filter_subset _ _
    have h1 : ∑ p ∈ z.primesLE, (2 : ℝ) / (p : ℝ) ^ 2 ≤
        2 * ∑ m ∈ Finset.Icc 2 z, (1 / ((m : ℝ) - 1) - 1 / (m : ℝ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum_of_subset_of_nonneg hsub ?_ |>.trans (Finset.sum_le_sum ?_)
      · intro m _ _
        positivity
      · intro m hm
        rw [Finset.mem_Icc] at hm
        have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm.1
        have hm0 : (m : ℝ) ≠ 0 := by linarith
        have hm1 : (m : ℝ) - 1 ≠ 0 := by linarith
        have heq : 2 * (1 / ((m : ℝ) - 1) - 1 / (m : ℝ)) = 2 / ((m : ℝ) * ((m : ℝ) - 1)) := by
          field_simp [hm0, hm1]; ring
        rw [heq]
        have hmpos : 0 < (m : ℝ) * ((m : ℝ) - 1) := mul_pos (by linarith) (by linarith)
        apply div_le_div_of_nonneg_left (by norm_num) hmpos
        nlinarith
    have h2 : ∑ m ∈ Finset.Icc 2 z, (1 / ((m : ℝ) - 1) - 1 / (m : ℝ)) = 1 - 1 / (z : ℝ) := by
      have hIco : Finset.Icc 2 z = Finset.Ico 2 (z + 1) := rfl
      rw [hIco, Finset.sum_Ico_eq_sum_range]
      have hsub' := Finset.sum_range_sub' (fun k : ℕ => 1 / (((1 + k : ℕ) : ℝ))) (z + 1 - 2)
      have hcongr : ∑ k ∈ Finset.range (z + 1 - 2),
          (1 / (((2 + k : ℕ) : ℝ) - 1) - 1 / ((2 + k : ℕ) : ℝ)) =
          ∑ k ∈ Finset.range (z + 1 - 2),
            (1 / ((1 + k : ℕ) : ℝ) - 1 / ((1 + (k + 1) : ℕ) : ℝ)) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        have e1 : (((2 + k : ℕ) : ℝ) - 1) = ((1 + k : ℕ) : ℝ) := by push_cast; ring
        have e2 : (2 + k : ℕ) = 1 + (k + 1) := by omega
        rw [e1, e2]
      rw [hcongr, hsub']
      have e3 : 1 + (z + 1 - 2) = z := by omega
      rw [e3]
      norm_num
    rw [h2] at h1
    have h3 : (0 : ℝ) ≤ 1 / (z : ℝ) := by positivity
    linarith
  · have hemp : z.primesLE = ∅ := by
      ext p
      simp only [Nat.mem_primesLE, Finset.notMem_empty, iff_false, not_and]
      intro hp1 hp2
      have := hp2.two_le
      omega
    simp [hemp]

private lemma exp_neg_le_one_sub {x : ℝ} (_hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.exp (-(x + 2 * x ^ 2)) ≤ 1 - x := by
  have hpoly : 1 ≤ (1 - x) * (1 + x + 2 * x ^ 2) := by
    have e : (1 - x) * (1 + x + 2 * x ^ 2) = 1 + x ^ 2 * (1 - 2 * x) := by ring
    rw [e]
    have hnn : 0 ≤ x ^ 2 * (1 - 2 * x) := mul_nonneg (sq_nonneg x) (by linarith)
    linarith
  have hexp : 1 + x + 2 * x ^ 2 ≤ Real.exp (x + 2 * x ^ 2) := by
    linarith [Real.add_one_le_exp (x + 2 * x ^ 2)]
  have h1x : 0 < 1 - x := by linarith
  have hmul : 1 ≤ (1 - x) * Real.exp (x + 2 * x ^ 2) :=
    hpoly.trans (mul_le_mul_of_nonneg_left hexp h1x.le)
  rw [Real.exp_neg, ← one_div, div_le_iff₀ (Real.exp_pos _)]
  linarith [mul_comm (1 - x) (Real.exp (x + 2 * x ^ 2))]

private lemma totient_primorial_div_ge {z : ℕ} (hz : 2 ≤ z) :
    Real.exp (-8) / Real.log (z : ℝ) ≤ ((primorial z).totient : ℝ) / (primorial z : ℝ) := by
  rw [totient_primorial_div]
  have hlogz : 0 < Real.log (z : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < z))
  have hprod : Real.exp (-(∑ p ∈ z.primesLE, (1 / (p : ℝ) + 2 / (p : ℝ) ^ 2))) ≤
      ∏ p ∈ z.primesLE, (1 - 1 / (p : ℝ)) := by
    rw [← Finset.sum_neg_distrib, Real.exp_sum]
    refine Finset.prod_le_prod (fun _ _ => (Real.exp_pos _).le) fun p hp => ?_
    have hpp := Nat.prime_of_mem_primesLE hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpp.two_le
    have hx0 : 0 ≤ (1 : ℝ) / p := by positivity
    have hx1 : (1 : ℝ) / p ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
    have heq : -(1 / (p : ℝ) + 2 * (1 / (p : ℝ)) ^ 2) = -(1 / (p : ℝ) + 2 / (p : ℝ) ^ 2) := by
      ring
    rw [← heq]
    exact exp_neg_le_one_sub hx0 hx1
  have hsum : ∑ p ∈ z.primesLE, (1 / (p : ℝ) + 2 / (p : ℝ) ^ 2) ≤
      Real.log (Real.log (z : ℝ)) + 8 := by
    rw [Finset.sum_add_distrib]
    have h1 := sum_one_div_primesLE_le hz
    have h2 := sum_two_div_sq_primesLE_le z
    simp only [one_div] at h1 ⊢
    linarith
  have hexp_le : Real.exp (-8) / Real.log (z : ℝ) ≤
      Real.exp (-(∑ p ∈ z.primesLE, (1 / (p : ℝ) + 2 / (p : ℝ) ^ 2))) := by
    have heq : Real.exp (-8) / Real.log (z : ℝ) =
        Real.exp (-(Real.log (Real.log (z : ℝ)) + 8)) := by
      rw [show -(Real.log (Real.log (z : ℝ)) + 8) = -8 - Real.log (Real.log (z : ℝ)) by ring,
        Real.exp_sub, Real.exp_log hlogz]
    rw [heq]
    exact Real.exp_le_exp.mpr (by linarith)
  exact hexp_le.trans hprod

/- ## Block 2: Fixed density-killing prime set `P_kill` -/

private lemma one_sub_two_div_le_exp {p : ℕ} (hp : 3 ≤ p) :
    ((p : ℝ) - 2) / ((p : ℝ) - 1) ≤ Real.exp (-(1 / (p : ℝ))) := by
  have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast hp
  have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
  have h1 : ((p : ℝ) - 2) / ((p : ℝ) - 1) = 1 - 1 / ((p : ℝ) - 1) := by
    field_simp [hp1]; ring
  have h2 : 1 - 1 / ((p : ℝ) - 1) ≤ 1 - 1 / (p : ℝ) := by
    have : 1 / (p : ℝ) ≤ 1 / ((p : ℝ) - 1) :=
      one_div_le_one_div_of_le (by linarith) (by linarith)
    linarith
  have h3 : 1 - 1 / (p : ℝ) ≤ Real.exp (-(1 / (p : ℝ))) := by
    linarith [Real.add_one_le_exp (-(1 / (p : ℝ)))]
  linarith

private lemma one_sub_two_div_ge_half {p : ℕ} (hp : 3 ≤ p) :
    (1 / 2 : ℝ) ≤ ((p : ℝ) - 2) / ((p : ℝ) - 1) := by
  have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast hp
  rw [le_div_iff₀ (by linarith)]
  linarith

private lemma exists_kill_primes {C T : ℝ} (hC : 0 < C)
    (hT : max 100 (max (100 * C) (128 * C ^ 3)) ≤ T) :
    let K := max 8 ⌈T * C / 2⌉₊
    ∃ Y : ℕ, K < Y ∧
      let P_kill := (Nat.primesLE Y).filter (K < ·)
      let δ := ∏ p ∈ P_kill, ((p : ℝ) - 2) / ((p : ℝ) - 1)
      P_kill.Nonempty ∧ 32 * C ^ 3 / T ≤ δ ∧ δ ≤ 64 * C ^ 3 / T := by
  intro K
  have hT100 : 100 ≤ T := (le_max_left _ _).trans hT
  have hT_C3 : 128 * C ^ 3 ≤ T := ((le_max_right _ _).trans (le_max_right _ _)).trans hT
  have hTpos : 0 < T := by linarith
  let ε : ℝ := 64 * C ^ 3 / T
  have hεpos : 0 < ε := by positivity
  have hεhalf : ε ≤ 1 / 2 := by
    dsimp [ε]
    rw [div_le_iff₀ hTpos]
    linarith
  let f (Y : ℕ) : ℝ :=
    ∏ p ∈ (Nat.primesLE Y).filter (K < ·), ((p : ℝ) - 2) / ((p : ℝ) - 1)
  have hstep_lt : ∀ m : ℕ, m < (4 ^ (m.primesBelow.card + 1)).succ := by
    intro m
    by_contra! hm
    have hsub : (4 ^ (m.primesBelow.card + 1)).succ.primesBelow ⊆ m.primesBelow := by
      intro p hp
      rw [Nat.mem_primesBelow] at hp ⊢
      exact ⟨hp.1.trans_le hm, hp.2⟩
    have hemp : (4 ^ (m.primesBelow.card + 1)).succ.primesBelow \ m.primesBelow = ∅ :=
      Finset.sdiff_eq_empty_iff_subset.mpr hsub
    have hsum := one_half_le_sum_primes_ge_one_div m
    rw [hemp, Finset.sum_empty] at hsum
    linarith
  let seq : ℕ → ℕ := Nat.rec (K + 1) (fun _ m => (4 ^ (m.primesBelow.card + 1)).succ)
  have hseq_mono : ∀ n : ℕ, K + 1 ≤ seq n ∧ seq n < seq (n + 1) := by
    intro n
    induction n with
    | zero => exact ⟨le_rfl, hstep_lt (K + 1)⟩
    | succ n ih => exact ⟨ih.1.trans ih.2.le, hstep_lt (seq (n + 1))⟩
  have hseq_sum : ∀ n : ℕ, (n : ℝ) / 2 ≤
      ∑ p ∈ (seq n).primesBelow \ (K + 1).primesBelow, (1 / (p : ℝ)) := by
    intro n
    induction n with
    | zero => simp [seq]
    | succ n ih =>
      have hk_le : (K + 1).primesBelow ⊆ (seq n).primesBelow := by
        intro p hp
        rw [Nat.mem_primesBelow] at hp ⊢
        exact ⟨hp.1.trans_le (hseq_mono n).1, hp.2⟩
      have hsn_le : (seq n).primesBelow ⊆ (seq (n + 1)).primesBelow := by
        intro p hp
        rw [Nat.mem_primesBelow] at hp ⊢
        exact ⟨hp.1.trans (hseq_mono n).2, hp.2⟩
      have hunion : (seq (n + 1)).primesBelow \ (K + 1).primesBelow =
          ((seq n).primesBelow \ (K + 1).primesBelow) ∪
            ((seq (n + 1)).primesBelow \ (seq n).primesBelow) := by
        ext p
        simp only [Finset.mem_sdiff, Finset.mem_union]
        constructor
        · rintro ⟨h1, h2⟩
          by_cases h3 : p ∈ (seq n).primesBelow
          · exact Or.inl ⟨h3, h2⟩
          · exact Or.inr ⟨h1, h3⟩
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
          · exact ⟨hsn_le h1, h2⟩
          · exact ⟨h1, fun h3 => h2 (hk_le h3)⟩
      have hdisj : Disjoint ((seq n).primesBelow \ (K + 1).primesBelow)
          ((seq (n + 1)).primesBelow \ (seq n).primesBelow) := by
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        exact (Finset.mem_sdiff.mp hp2).2 (Finset.mem_sdiff.mp hp1).1
      rw [hunion, Finset.sum_union hdisj]
      have h12 := one_half_le_sum_primes_ge_one_div (seq n)
      change 1 / 2 ≤ ∑ p ∈ (seq (n + 1)).primesBelow \ (seq n).primesBelow, (1 / (p : ℝ)) at h12
      push_cast
      linarith
  have hex_lt : ∃ Y : ℕ, f Y < ε := by
    let N : ℕ := ⌈2 / ε⌉₊ + 1
    refine ⟨seq N, ?_⟩
    have hsub : (seq N).primesBelow \ (K + 1).primesBelow ⊆
        (Nat.primesLE (seq N)).filter (K < ·) := by
      intro p hp
      obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp hp
      rw [Nat.mem_primesBelow] at h1
      rw [Finset.mem_filter, Nat.mem_primesLE]
      refine ⟨⟨h1.1.le, h1.2⟩, ?_⟩
      by_contra! hle
      exact h2 (Nat.mem_primesBelow.mpr ⟨by omega, h1.2⟩)
    have hprod_le : f (seq N) ≤
        Real.exp (-(∑ p ∈ (Nat.primesLE (seq N)).filter (K < ·), (1 / (p : ℝ)))) := by
      dsimp [f]
      rw [← Finset.sum_neg_distrib, Real.exp_sum]
      refine Finset.prod_le_prod (fun p hp => ?_) (fun p hp => ?_)
      · rw [Finset.mem_filter, Nat.mem_primesLE] at hp
        have hK8 : 8 ≤ K := le_max_left _ _
        have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast (by omega : 3 ≤ p)
        exact div_nonneg (by linarith) (by linarith)
      · rw [Finset.mem_filter, Nat.mem_primesLE] at hp
        have hK8 : 8 ≤ K := le_max_left _ _
        exact one_sub_two_div_le_exp (by omega)
    have hsum_ge : (N : ℝ) / 2 ≤ ∑ p ∈ (Nat.primesLE (seq N)).filter (K < ·), (1 / (p : ℝ)) :=
      (hseq_sum N).trans (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity)
    have hexp_bound : Real.exp (-(∑ p ∈ (Nat.primesLE (seq N)).filter (K < ·), (1 / (p : ℝ)))) ≤
        Real.exp (-((N : ℝ) / 2)) := Real.exp_le_exp.mpr (by linarith)
    have hinv : Real.exp (-((N : ℝ) / 2)) ≤ 1 / (1 + (N : ℝ) / 2) := by
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ (by positivity) (by linarith [Real.add_one_le_exp ((N : ℝ) / 2)])
    have hN : 2 / ε < (N : ℝ) := by
      have hceil : 2 / ε ≤ (⌈2 / ε⌉₊ : ℝ) := Nat.le_ceil _
      dsimp [N]
      push_cast
      linarith
    have hlt : 1 / (1 + (N : ℝ) / 2) < ε := by
      rw [div_lt_iff₀ (by positivity)]
      have : 1 < (N : ℝ) / 2 * ε := by
        have := mul_lt_mul_of_pos_right hN hεpos
        have e : (2 / ε) * ε = 2 := by field_simp
        linarith
      linarith
    exact (hprod_le.trans hexp_bound).trans_lt (hinv.trans_lt hlt)
  classical
  let Y := Nat.find hex_lt
  have hY_lt : f Y < ε := Nat.find_spec hex_lt
  have hK_lt_Y : K < Y := by
    by_contra! hle
    have hsub : (Nat.primesLE Y).filter (K < ·) = ∅ := by
      ext p
      simp only [Finset.mem_filter, Nat.mem_primesLE, Finset.notMem_empty, iff_false]
      omega
    have hf1 : f Y = 1 := by simp [f, hsub]
    linarith
  obtain ⟨Y', hY'⟩ : ∃ Y', Y = Y' + 1 := ⟨Y - 1, by omega⟩
  have hY'_ge : ε ≤ f Y' := by
    by_contra! hlt
    exact Nat.find_min hex_lt (show Y' < Y by omega) hlt
  have hY_prime : Y.Prime := by
    by_contra hnp
    have heq : (Nat.primesLE Y).filter (K < ·) = (Nat.primesLE Y').filter (K < ·) := by
      rw [hY', Nat.primesLE_succ]
      have hnp' : ¬ (Y' + 1).Prime := by simpa [← hY'] using hnp
      simp [hnp']
    have hf_eq : f Y = f Y' := by simp [f, heq]
    linarith
  have hf_rec : f Y = (((Y : ℝ) - 2) / ((Y : ℝ) - 1)) * f Y' := by
    dsimp [f]
    have hfilt : (Nat.primesLE Y).filter (K < ·) =
        insert Y ((Nat.primesLE Y').filter (K < ·)) := by
      rw [hY', Nat.primesLE_succ]
      simp only [← hY', hY_prime, ↓reduceIte]
      rw [Finset.filter_insert, if_pos hK_lt_Y]
    have hnotmem : Y ∉ (Nat.primesLE Y').filter (K < ·) := by
      intro h
      rw [Finset.mem_filter, Nat.mem_primesLE] at h
      omega
    rw [hfilt, Finset.prod_insert hnotmem]
  have hY3 : 3 ≤ Y := by
    have : 8 ≤ K := le_max_left _ _
    omega
  have hf_lo : (1 / 2 : ℝ) * ε ≤ f Y := by
    rw [hf_rec]
    have hfY'_nn : 0 ≤ f Y' := hεpos.le.trans hY'_ge
    calc (1 / 2 : ℝ) * ε
        ≤ (1 / 2 : ℝ) * f Y' := mul_le_mul_of_nonneg_left hY'_ge (by norm_num)
      _ ≤ (((Y : ℝ) - 2) / ((Y : ℝ) - 1)) * f Y' :=
          mul_le_mul_of_nonneg_right (one_sub_two_div_ge_half hY3) hfY'_nn
  have hne : ((Nat.primesLE Y).filter (K < ·)).Nonempty :=
    ⟨Y, Finset.mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨le_rfl, hY_prime⟩, hK_lt_Y⟩⟩
  refine ⟨Y, hK_lt_Y, hne, ?_, hY_lt.le⟩
  dsimp [ε, f] at hf_lo
  have e : (1 / 2 : ℝ) * (64 * C ^ 3 / T) = 32 * C ^ 3 / T := by ring
  rwa [e] at hf_lo

/- ## Block 3: CRT shift `c < primorial z` and pigeonhole lower bound -/

private lemma exists_unique_bad_residue {p j : ℕ} (hp : p.Prime) (hnd : ¬ p ∣ j) :
    ((Finset.univ : Finset (Fin (p - 1))).filter
      (fun x : Fin (p - 1) => ¬ p ∣ j + (x.1 + 1))).card = p - 2 := by
  have hp2 : 2 ≤ p := hp.two_le
  have hpos : 0 < j % p := Nat.pos_of_ne_zero (fun h => hnd (Nat.dvd_of_mod_eq_zero h))
  have hlt : j % p < p := Nat.mod_lt j hp.pos
  let x₀ : Fin (p - 1) := ⟨p - j % p - 1, by omega⟩
  have hx₀ : p ∣ j + (x₀.1 + 1) := by
    have e1 : x₀.1 + 1 = p - j % p := by dsimp [x₀]; omega
    have e2 : j + (p - j % p) = (j / p + 1) * p := by
      have hdiv := Nat.div_add_mod j p
      rw [Nat.add_mul, one_mul, mul_comm (j / p) p]
      omega
    rw [e1, e2]
    exact dvd_mul_left p _
  have huniq : ∀ x : Fin (p - 1), p ∣ j + (x.1 + 1) → x = x₀ := by
    intro x hx
    ext
    rcases le_or_gt x.1 x₀.1 with hle | hlt'
    · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
      have hdvd : p ∣ d := by
        have e : j + (x₀.1 + 1) = (j + (x.1 + 1)) + d := by omega
        rw [e] at hx₀
        exact (Nat.dvd_add_right hx).mp hx₀
      have hd0 : d = 0 := Nat.eq_zero_of_dvd_of_lt hdvd (by omega)
      omega
    · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hlt'.le
      have hdvd : p ∣ d := by
        have e : j + (x.1 + 1) = (j + (x₀.1 + 1)) + d := by omega
        rw [e] at hx
        exact (Nat.dvd_add_right hx₀).mp hx
      have hd0 : d = 0 := Nat.eq_zero_of_dvd_of_lt hdvd (by omega)
      omega
  have hfilt : (Finset.univ : Finset (Fin (p - 1))).filter
      (fun x : Fin (p - 1) => ¬ p ∣ j + (x.1 + 1)) = (Finset.univ : Finset (Fin (p - 1))).erase x₀ := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq]
    constructor
    · intro h
      exact ⟨fun hx => h (hx ▸ hx₀), trivial⟩
    · rintro ⟨h, _⟩ hdvd
      exact h (huniq x hdvd)
  rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ x₀), Finset.card_univ, Fintype.card_fin]
  omega

private lemma z_sq_le_primorial {z : ℕ} (hz48 : 48 ≤ z)
    (htheta : (z : ℝ) / 2 ≤ Chebyshev.theta (z : ℝ)) :
    z ^ 2 ≤ primorial z := by
  have htheta' : (z : ℝ) / 2 ≤ Real.log (primorial z : ℝ) := by
    rwa [Chebyshev.theta_eq_log_primorial, Nat.floor_natCast] at htheta
  have hpow : ((z : ℝ) / 2) ^ 3 / (Nat.factorial 3 : ℝ) ≤ Real.exp ((z : ℝ) / 2) :=
    Real.pow_div_factorial_le_exp ((z : ℝ) / 2) (by positivity) 3
  have hzR : (48 : ℝ) ≤ z := by exact_mod_cast hz48
  have hsq : (z : ℝ) ^ 2 ≤ ((z : ℝ) / 2) ^ 3 / (Nat.factorial 3 : ℝ) := by
    have e : ((z : ℝ) / 2) ^ 3 / (Nat.factorial 3 : ℝ) = (z : ℝ) ^ 3 / 48 := by
      norm_num [Nat.factorial]; ring
    rw [e, le_div_iff₀ (by norm_num)]
    nlinarith [sq_nonneg (z : ℝ)]
  have hqpos : (0 : ℝ) < primorial z := by exact_mod_cast primorial_pos z
  have hreal : ((z ^ 2 : ℕ) : ℝ) ≤ (primorial z : ℝ) := by
    push_cast
    calc (z : ℝ) ^ 2
        ≤ Real.exp ((z : ℝ) / 2) := hsq.trans hpow
      _ ≤ Real.exp (Real.log (primorial z : ℝ)) := Real.exp_le_exp.mpr htheta'
      _ = primorial z := Real.exp_log hqpos
  exact_mod_cast hreal

private lemma crt_shift_and_lower {C T : ℝ} {K Y : ℕ} {P_kill : Finset ℕ} {δ : ℝ}
    (hC : 0 < C) (hC1 : 1 ≤ C) (hTC : 100 * C ≤ T)
    (_hK8 : 8 ≤ K) (hK_ge : T * C / 2 ≤ K) (_hKY : K < Y)
    (hP_def : P_kill = (Nat.primesLE Y).filter (K < ·))
    (hδ_eq : δ = ∏ p ∈ P_kill, ((p : ℝ) - 2) / ((p : ℝ) - 1))
    (hδ_lo : 32 * C ^ 3 / T ≤ δ)
    {z R : ℕ} (hz48 : 48 ≤ z) (hKz : K ≤ z) (hYz : Y ≤ z)
    (hzR : z ≤ R) (hlogR : (z : ℝ) / C ≤ Real.log (R : ℝ))
    (hL_le : Real.log ((R * primorial z : ℕ) : ℝ) ≤ C * z)
    (htheta : (z : ℝ) / 2 ≤ Chebyshev.theta (z : ℝ))
    (hpi_lo : ∀ x : ℝ, (z : ℝ) ≤ x → x / (2 * Real.log x) ≤ (Nat.primeCounting ⌊x⌋₊ : ℝ))
    (hpi_hi : (Nat.primeCounting z : ℝ) ≤ 2 * (z : ℝ) / Real.log (z : ℝ)) :
    let q := primorial z
    let Q_kill := ∏ p ∈ P_kill, p
    let w := ⌊(T / 2) * Real.log ((R * q : ℕ) : ℝ)⌋₊
    let W := (q.totient : ℝ) / q * Real.log (R : ℝ)
    ∃ c : ℕ, c < q ∧ (q / Q_kill) ∣ c ∧ (∀ p ∈ P_kill, ¬ p ∣ c) ∧
      w ≤ q ∧ w ≤ z ^ 2 ∧ w ≤ K * z ∧ (w : ℝ) ≤ (T / 2) * Real.log ((R * q : ℕ) : ℝ) ∧
      (T / 2) * Real.log ((R * q : ℕ) : ℝ) - 1 < (w : ℝ) ∧ c + w ≤ 2 * q ∧
      2 * C * W ≤ (((Finset.Ico c (c + w)).filter (fun a => a.Coprime q)).card : ℝ) := by
  intro q Q_kill w W
  set L : ℝ := Real.log ((R * q : ℕ) : ℝ)
  have hq : 0 < q := primorial_pos z
  have hq_sq_le : z ^ 2 ≤ q := z_sq_le_primorial hz48 htheta
  have hR2 : 2 ≤ R := by omega
  have hL_ge : Real.log (R : ℝ) ≤ L :=
    Real.log_le_log (by exact_mod_cast (by omega : 0 < R)) (by exact_mod_cast Nat.le_mul_of_pos_right R hq)
  have hTpos : 0 < T := by linarith
  have hw_real : (w : ℝ) ≤ (T / 2) * L :=
    Nat.floor_le (mul_nonneg (by positivity) (Real.log_natCast_nonneg _))
  have hw_lt : (T / 2) * L - 1 < (w : ℝ) := by
    have := Nat.lt_floor_add_one ((T / 2) * L)
    change (T / 2) * L < (w : ℝ) + 1 at this
    linarith
  have hw_Kz : w ≤ K * z := by
    have h1 : (w : ℝ) ≤ ((K * z : ℕ) : ℝ) := by
      push_cast
      calc (w : ℝ) ≤ (T / 2) * L := hw_real
        _ ≤ (T / 2) * (C * z) := mul_le_mul_of_nonneg_left hL_le (by positivity)
        _ = (T * C / 2) * z := by ring
        _ ≤ (K : ℝ) * z := mul_le_mul_of_nonneg_right hK_ge (Nat.cast_nonneg z)
    exact_mod_cast h1
  have hw_z2 : w ≤ z ^ 2 := hw_Kz.trans (by rw [sq]; exact Nat.mul_le_mul_right z hKz)
  have hw_q : w ≤ q := hw_z2.trans hq_sq_le
  have hL_zC : (z : ℝ) / C ≤ L := hlogR.trans hL_ge
  have hTL_ge : (50 : ℝ) * z ≤ (T / 2) * L := by
    have h1 : (50 : ℝ) * C ≤ T / 2 := by linarith
    calc (50 : ℝ) * z = (50 * C) * (z / C) := by field_simp
      _ ≤ (T / 2) * L := mul_le_mul h1 hL_zC (by positivity) (by positivity)
  have hw_gt_z : z < w := by
    have hzR48 : (48 : ℝ) ≤ z := by exact_mod_cast hz48
    have h1 : (z : ℝ) + 1 < (T / 2) * L := by linarith
    have h3 : (z : ℝ) < w := by linarith
    exact_mod_cast h3
  have hw_sub_lo : (49 / 100 : ℝ) * T * L ≤ ((w - 1 : ℕ) : ℝ) := by
    have hzR48 : (48 : ℝ) ≤ z := by exact_mod_cast hz48
    have h2 : (2 : ℝ) ≤ (1 / 100 : ℝ) * (T / 2 * L) := by nlinarith
    have hw1 : 1 ≤ w := by omega
    rw [Nat.cast_sub hw1, Nat.cast_one]
    linarith
  have hP_sub : P_kill ⊆ z.primesLE := by
    intro p hp
    rw [hP_def] at hp
    rw [Finset.mem_filter, Nat.mem_primesLE] at hp
    exact Nat.mem_primesLE.mpr ⟨hp.1.1.trans hYz, hp.1.2⟩
  have hP_prop : ∀ p ∈ P_kill, p.Prime ∧ K < p ∧ p ≤ Y := by
    intro p hp
    rw [hP_def, Finset.mem_filter, Nat.mem_primesLE] at hp
    exact ⟨hp.1.2, hp.2, hp.1.1⟩
  have hQ_kill_pos : 0 < Q_kill := Finset.prod_pos fun p hp => (hP_prop p hp).1.pos
  have hQ_kill_dvd : Q_kill ∣ q := by
    change Q_kill ∣ primorial z
    rw [primorial_eq_prod_primesLE]
    exact Finset.prod_dvd_prod_of_subset _ _ _ hP_sub
  let J_primes := (Finset.Ioo z w).filter Nat.Prime
  have hJ_primes_eq : J_primes = (w - 1).primesLE \ z.primesLE := by
    ext p
    simp only [J_primes, Finset.mem_filter, Finset.mem_Ioo, Finset.mem_sdiff, Nat.mem_primesLE]
    by_cases hp : p.Prime
    · simp [hp]; omega
    · simp [hp]
  have hJ_primes_card : (J_primes.card : ℝ) =
      (Nat.primeCounting (w - 1) : ℝ) - (Nat.primeCounting z : ℝ) := by
    rw [hJ_primes_eq, Finset.card_sdiff]
    have hsub : z.primesLE ⊆ (w - 1).primesLE := Nat.primesLE_mono (by omega)
    rw [Finset.inter_eq_left.mpr hsub, Nat.primesLE_card_eq_primeCounting,
      Nat.primesLE_card_eq_primeCounting, Nat.cast_sub (Nat.monotone_primeCounting (by omega))]
  have hlogz_pos : 0 < Real.log (z : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < z))
  have hpi_w_lo : (49 / 400 : ℝ) * T * L / Real.log (z : ℝ) ≤ (Nat.primeCounting (w - 1) : ℝ) := by
    have hw1_ge : (z : ℝ) ≤ ((w - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : z ≤ w - 1)
    have hpi := hpi_lo ((w - 1 : ℕ) : ℝ) hw1_ge
    rw [Nat.floor_natCast] at hpi
    have hw1_pos : (0 : ℝ) < ((w - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < w - 1)
    have hw1_z2 : ((w - 1 : ℕ) : ℝ) ≤ (z : ℝ) ^ 2 := by
      exact_mod_cast (show w - 1 ≤ z ^ 2 by omega)
    have hlogw1_le : Real.log ((w - 1 : ℕ) : ℝ) ≤ 2 * Real.log (z : ℝ) := by
      have h1 := Real.log_le_log hw1_pos hw1_z2
      rwa [Real.log_pow, Nat.cast_ofNat] at h1
    have hlogw1_pos : 0 < Real.log ((w - 1 : ℕ) : ℝ) :=
      hlogz_pos.trans_le (Real.log_le_log (by exact_mod_cast (by omega : 0 < z)) hw1_ge)
    have hdiv : ((w - 1 : ℕ) : ℝ) / (4 * Real.log (z : ℝ)) ≤
        ((w - 1 : ℕ) : ℝ) / (2 * Real.log ((w - 1 : ℕ) : ℝ)) := by
      apply div_le_div_of_nonneg_left hw1_pos.le (mul_pos (by norm_num) hlogw1_pos)
      linarith only [hlogw1_le]
    have hdiv2 : (49 / 400 : ℝ) * T * L / Real.log (z : ℝ) ≤
        ((w - 1 : ℕ) : ℝ) / (4 * Real.log (z : ℝ)) := by
      have e : (49 / 400 : ℝ) * T * L / Real.log (z : ℝ) =
          ((49 / 100 : ℝ) * T * L) / (4 * Real.log (z : ℝ)) := by ring
      rw [e]
      exact div_le_div_of_nonneg_right hw_sub_lo (by positivity)
    exact hdiv2.trans (hdiv.trans hpi)
  have hpi_z_hi : (Nat.primeCounting z : ℝ) ≤ (1 / 50 : ℝ) * T * L / Real.log (z : ℝ) := by
    refine hpi_hi.trans ?_
    apply div_le_div_of_nonneg_right _ hlogz_pos.le
    calc 2 * (z : ℝ) ≤ 2 * (C * L) := by
          have := mul_le_mul_of_nonneg_left hL_zC hC.le
          have e : C * ((z : ℝ) / C) = z := by field_simp
          linarith
      _ ≤ (1 / 50 : ℝ) * T * L := by
          have hL_nn : 0 ≤ L := Real.log_natCast_nonneg _
          nlinarith
  have hJ_primes_lo : (1 / 10 : ℝ) * T * L / Real.log (z : ℝ) ≤ (J_primes.card : ℝ) := by
    rw [hJ_primes_card]
    have h1 : (49 / 400 : ℝ) * T * L / Real.log (z : ℝ) -
        (1 / 50 : ℝ) * T * L / Real.log (z : ℝ) ≤
        (Nat.primeCounting (w - 1) : ℝ) - (Nat.primeCounting z : ℝ) := by linarith
    have h2 : (1 / 10 : ℝ) * T * L / Real.log (z : ℝ) ≤
        (49 / 400 : ℝ) * T * L / Real.log (z : ℝ) - (1 / 50 : ℝ) * T * L / Real.log (z : ℝ) := by
      have hTL_nn : 0 ≤ T * L / Real.log (z : ℝ) :=
        div_nonneg (mul_nonneg hTpos.le (Real.log_natCast_nonneg _)) hlogz_pos.le
      have e : (49 / 400 : ℝ) * T * L / Real.log (z : ℝ) - (1 / 50 : ℝ) * T * L / Real.log (z : ℝ) -
          (1 / 10 : ℝ) * T * L / Real.log (z : ℝ) = (1 / 400 : ℝ) * (T * L / Real.log (z : ℝ)) := by ring
      linarith
    exact h2.trans h1
  let R_space := (p : P_kill) → Fin (p.1 - 1)
  have hR_ne : Nonempty R_space := ⟨fun p => ⟨0, by have := (hP_prop p p.2).1.two_le; omega⟩⟩
  let J_good (r : R_space) : Finset ℕ :=
    J_primes.filter (fun j => ∀ p : P_kill, ¬ p.1 ∣ j + ((r p).1 + 1))
  have hsum_good : ∑ r : R_space, (J_good r).card =
      J_primes.card * ∏ p ∈ P_kill, (p - 2) := by
    have h1 : ∑ r : R_space, (J_good r).card =
        ∑ j ∈ J_primes, ∑ r : R_space,
          if (∀ p : P_kill, ¬ p.1 ∣ j + ((r p).1 + 1)) then 1 else 0 := by
      simp only [J_good, Finset.card_filter]
      exact Finset.sum_comm
    have h2 : J_primes.card * ∏ p ∈ P_kill, (p - 2) =
        ∑ _j ∈ J_primes, ∏ p ∈ P_kill, (p - 2) := by
      simp [Finset.sum_const, smul_eq_mul]
    rw [h1, h2]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj_mem := Finset.mem_filter.mp hj
    have hj_prime : j.Prime := hj_mem.2
    have hzj : z < j := (Finset.mem_Ioo.mp hj_mem.1).1
    let good_res (p : P_kill) : Finset (Fin (p.1 - 1)) :=
      Finset.univ.filter (fun x : Fin (p.1 - 1) => ¬ p.1 ∣ j + (x.1 + 1))
    have hcard_res : ∀ p : P_kill, (good_res p).card = p.1 - 2 := by
      intro p
      have hpp := (hP_prop p.1 p.2).1
      have hp_lt_j : p.1 < j := ((hP_prop p.1 p.2).2.2.trans hYz).trans_lt hzj
      have hnd : ¬ p.1 ∣ j := fun hd => by
        have := (Nat.prime_dvd_prime_iff_eq hpp hj_prime).mp hd
        omega
      exact exists_unique_bad_residue hpp hnd
    have hfib : (∑ r : R_space, if (∀ p : P_kill, ¬ p.1 ∣ j + ((r p).1 + 1)) then 1 else 0) =
        (Fintype.piFinset good_res).card := by
      rw [← Finset.card_filter]
      congr 1
      ext r
      rw [Finset.mem_filter, Fintype.mem_piFinset]
      simp only [Finset.mem_univ, true_and, good_res, Finset.mem_filter]
    rw [hfib, Fintype.card_piFinset]
    simp_rw [hcard_res]
    exact Finset.prod_coe_sort P_kill (fun p => p - 2)
  obtain ⟨r₀, _, hr₀_max⟩ := Finset.exists_max_image (Finset.univ : Finset R_space)
    (fun r => (J_good r).card) Finset.univ_nonempty
  have hpigeon : J_primes.card * (∏ p ∈ P_kill, (p - 2)) ≤
      (Fintype.card R_space) * (J_good r₀).card := by
    rw [← hsum_good]
    calc ∑ r : R_space, (J_good r).card
        ≤ ∑ _r : R_space, (J_good r₀).card := Finset.sum_le_sum fun r _ => hr₀_max r (Finset.mem_univ r)
      _ = (Fintype.card R_space) * (J_good r₀).card := by simp [Finset.sum_const]
  have hR_card : Fintype.card R_space = ∏ p ∈ P_kill, (p - 1) := by
    rw [Fintype.card_pi]
    simp_rw [Fintype.card_fin]
    exact Finset.prod_coe_sort P_kill (fun p => p - 1)
  have hR_pos : (0 : ℝ) < (∏ p ∈ P_kill, ((p : ℝ) - 1)) := by
    refine Finset.prod_pos fun p hp => ?_
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (hP_prop p hp).1.two_le
    linarith
  have hJ_good_lo : δ * (J_primes.card : ℝ) ≤ ((J_good r₀).card : ℝ) := by
    have hpigR : (J_primes.card : ℝ) * (∏ p ∈ P_kill, ((p : ℝ) - 2)) ≤
        (∏ p ∈ P_kill, ((p : ℝ) - 1)) * ((J_good r₀).card : ℝ) := by
      have hcast : ((J_primes.card * (∏ p ∈ P_kill, (p - 2)) : ℕ) : ℝ) ≤
          (((Fintype.card R_space) * (J_good r₀).card : ℕ) : ℝ) := by exact_mod_cast hpigeon
      rw [hR_card] at hcast
      push_cast at hcast
      have e1 : (∏ p ∈ P_kill, ((p - 2 : ℕ) : ℝ)) = ∏ p ∈ P_kill, ((p : ℝ) - 2) := by
        refine Finset.prod_congr rfl fun p hp => ?_
        have := (hP_prop p hp).1.two_le
        rw [Nat.cast_sub this]; norm_num
      have e2 : (∏ p ∈ P_kill, ((p - 1 : ℕ) : ℝ)) = ∏ p ∈ P_kill, ((p : ℝ) - 1) := by
        refine Finset.prod_congr rfl fun p hp => ?_
        have := (hP_prop p hp).1.one_le
        rw [Nat.cast_sub this]; norm_num
      rwa [e1, e2] at hcast
    rw [hδ_eq, Finset.prod_div_distrib]
    rw [div_mul_eq_mul_div, div_le_iff₀ hR_pos]
    linarith
  let a_fn : ℕ → ℕ := fun p => if hp : p ∈ P_kill then (r₀ ⟨p, hp⟩).1 + 1 else 0
  have hs_nz : ∀ p ∈ P_kill, (id p) ≠ 0 := fun p hp => (hP_prop p hp).1.ne_zero
  have hpp : Set.Pairwise (P_kill : Set ℕ) (fun x y => Nat.Coprime (id x) (id y)) := by
    intro p hp p' hp' hne
    exact (Nat.coprime_primes (hP_prop p hp).1 (hP_prop p' hp').1).mpr hne
  let c₁ := Nat.chineseRemainderOfFinset a_fn id P_kill hs_nz hpp
  have hq_split : Q_kill * (q / Q_kill) = q := Nat.mul_div_cancel' hQ_kill_dvd
  have hcop_q : Q_kill.Coprime (q / Q_kill) :=
    Nat.coprime_of_squarefree_mul (hq_split.symm ▸ squarefree_primorial z)
  let c_crt := Nat.chineseRemainder hcop_q c₁.1 0
  let c := c_crt.1
  have hc_lt : c < q := by
    rw [← hq_split]
    exact Nat.chineseRemainder_lt_mul hcop_q c₁.1 0 hQ_kill_pos.ne'
      (Nat.div_pos (Nat.le_of_dvd hq hQ_kill_dvd) hQ_kill_pos).ne'
  have hc_mod_rest : (q / Q_kill) ∣ c := Nat.modEq_zero_iff_dvd.mp c_crt.2.2
  have hc_mod_p : ∀ (p : ℕ) (hp : p ∈ P_kill), c ≡ (r₀ ⟨p, hp⟩).1 + 1 [MOD p] := by
    intro p hp
    have h1 : c ≡ c₁.1 [MOD p] := c_crt.2.1.of_dvd (Finset.dvd_prod_of_mem id hp)
    have h2 : c₁.1 ≡ a_fn p [MOD p] := c₁.2 p hp
    have h3 : a_fn p = (r₀ ⟨p, hp⟩).1 + 1 := dif_pos hp
    exact h1.trans (h3 ▸ h2)
  have hc_ndvd_p : ∀ p ∈ P_kill, ¬ p ∣ c := by
    intro p hp hdvd
    have hmod := hc_mod_p p hp
    have hmod0 : c ≡ 0 [MOD p] := Nat.modEq_zero_iff_dvd.mpr hdvd
    have h0 := hmod0.symm.trans hmod
    have hd : p ∣ (r₀ ⟨p, hp⟩).1 + 1 := Nat.modEq_zero_iff_dvd.mp h0.symm
    have hlt : (r₀ ⟨p, hp⟩).1 < p - 1 := (r₀ ⟨p, hp⟩).2
    have hp2 := (hP_prop p hp).1.two_le
    have hle := Nat.le_of_dvd (by omega) hd
    omega
  have hrest_eq : q / Q_kill = ∏ p ∈ z.primesLE \ P_kill, p := by
    have hprod := Finset.prod_sdiff hP_sub (f := id)
    change (∏ p ∈ z.primesLE \ P_kill, p) * Q_kill = q at hprod
    rw [mul_comm] at hprod
    exact (Nat.eq_div_of_mul_eq_right hQ_kill_pos.ne' hprod).symm
  have hgood_into : (J_good r₀).image (fun j => c + j) ⊆
      (Finset.Ico c (c + w)).filter (fun a => a.Coprime q) := by
    intro b hb
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨hj_pr, hj_good⟩ := Finset.mem_filter.mp hj
    obtain ⟨hj_Ioo, hj_prime⟩ := Finset.mem_filter.mp hj_pr
    obtain ⟨hzj, hjw⟩ := Finset.mem_Ioo.mp hj_Ioo
    refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨Nat.le_add_right c j, by omega⟩, ?_⟩
    rw [Nat.coprime_comm]
    refine Nat.coprime_of_dvd fun p hp hpd_q hpd_cj => ?_
    have hpz : p ≤ z := hp.dvd_primorial_iff.mp hpd_q
    by_cases hpK : p ∈ P_kill
    · have hmod : c + j ≡ ((r₀ ⟨p, hpK⟩).1 + 1) + j [MOD p] := (hc_mod_p p hpK).add_right j
      have hdvd : p ∣ j + ((r₀ ⟨p, hpK⟩).1 + 1) := by
        rw [add_comm j _]
        exact (Nat.ModEq.dvd_iff hmod dvd_rfl).mp hpd_cj
      exact hj_good ⟨p, hpK⟩ hdvd
    · have hpmem : p ∈ z.primesLE \ P_kill :=
        Finset.mem_sdiff.mpr ⟨Nat.mem_primesLE.mpr ⟨hpz, hp⟩, hpK⟩
      have hpc : p ∣ c := (hrest_eq ▸ Finset.dvd_prod_of_mem id hpmem).trans hc_mod_rest
      have hpj : p ∣ j := (Nat.dvd_add_right hpc).mp hpd_cj
      have heq := (Nat.prime_dvd_prime_iff_eq hp hj_prime).mp hpj
      omega
  have hinj_c : Function.Injective (fun j => c + j) := fun x y h => Nat.add_left_cancel h
  have hS_ge_good : ((J_good r₀).card : ℝ) ≤
      (((Finset.Ico c (c + w)).filter (fun a => a.Coprime q)).card : ℝ) := by
    exact_mod_cast (Finset.card_image_of_injective (J_good r₀) hinj_c).symm.le.trans
      (Finset.card_le_card hgood_into)
  have hW_le : W ≤ L / Real.log (z : ℝ) := by
    dsimp [W]
    calc ((q.totient : ℝ) / q) * Real.log (R : ℝ)
        ≤ (1 / Real.log (z : ℝ)) * L :=
          mul_le_mul (totient_primorial_div_le (by omega)) hL_ge (Real.log_natCast_nonneg _)
            (by positivity)
      _ = L / Real.log (z : ℝ) := by ring
  have h2CW : 2 * C * W ≤ ((J_good r₀).card : ℝ) := by
    have h1C2 : 1 ≤ C ^ 2 := by
      have : 1 * 1 ≤ C * C := mul_le_mul hC1 hC1 zero_le_one hC.le
      linarith only [this, show C * C = C ^ 2 by ring]
    have hC_C3 : C ≤ C ^ 3 := by
      have : C * 1 ≤ C * C ^ 2 := mul_le_mul_of_nonneg_left h1C2 hC.le
      linarith only [this, show C * C ^ 2 = C ^ 3 by ring]
    have hL_nn : 0 ≤ L := Real.log_natCast_nonneg _
    have hLz_nn : 0 ≤ L / Real.log (z : ℝ) := div_nonneg hL_nn hlogz_pos.le
    calc 2 * C * W
        ≤ 2 * C * (L / Real.log (z : ℝ)) := mul_le_mul_of_nonneg_left hW_le (by linarith only [hC])
      _ ≤ 2 * C ^ 3 * (L / Real.log (z : ℝ)) := by
          have := mul_le_mul_of_nonneg_right hC_C3 hLz_nn
          linarith only [this]
      _ ≤ (32 * C ^ 3 / T) * ((1 / 10 : ℝ) * T * L / Real.log (z : ℝ)) := by
          have e : (32 * C ^ 3 / T) * ((1 / 10 : ℝ) * T * L / Real.log (z : ℝ)) =
              (32 / 10 : ℝ) * C ^ 3 * (L / Real.log (z : ℝ)) := by
            field_simp [hTpos.ne', hlogz_pos.ne']
          rw [e]
          have hnn : 0 ≤ C ^ 3 * (L / Real.log (z : ℝ)) := mul_nonneg (pow_nonneg hC.le 3) hLz_nn
          linarith only [hnn]
      _ ≤ δ * (J_primes.card : ℝ) :=
          mul_le_mul hδ_lo hJ_primes_lo (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hTpos.le) hL_nn) hlogz_pos.le)
            (le_trans (div_nonneg (mul_nonneg (by norm_num) (pow_nonneg hC.le 3)) hTpos.le) hδ_lo)
      _ ≤ ((J_good r₀).card : ℝ) := hJ_good_lo
  have hcw : c + w ≤ 2 * q := (Nat.add_le_add hc_lt.le hw_q).trans_eq (two_mul q).symm
  exact ⟨c, hc_lt, hc_mod_rest, hc_ndvd_p, hw_q, hw_z2, hw_Kz, hw_real, hw_lt, hcw,
    h2CW.trans hS_ge_good⟩

/- ## Block 5a: Unweighted CRT second-moment sieve (adapted from R2.H2) -/

private def bad (c p : ℕ) : Finset ℕ :=
  (Finset.range p).filter (fun r => p ∣ r ∨ p ∣ c + r)

private def rho (c p : ℕ) : ℕ := (bad c p).card
private def mult (c d : ℕ) : ℕ := ∏ p ∈ d.primeFactors, rho c p
private noncomputable def localVal (c p r : ℕ) : ℝ :=
  (rho c p : ℝ) / p - (if r ∈ bad c p then 1 else 0)
private noncomputable def K_sieve (c d n : ℕ) : ℝ :=
  ∏ p ∈ d.primeFactors, localVal c p (n % p)

private lemma bad_subset (c : ℕ) {p : ℕ} : bad c p ⊆ Finset.range p :=
  Finset.filter_subset _ _

private lemma val_bound (c : ℕ) {p : ℕ} (hp : p.Prime) (r : ℕ) : |localVal c p r| ≤ 1 := by
  have h : (rho c p : ℝ) / (p : ℝ) ≤ 1 := (div_le_one (by exact_mod_cast hp.pos)).2 (by
    exact_mod_cast (Finset.card_le_card (bad_subset c)).trans_eq (Finset.card_range p))
  unfold localVal
  split_ifs <;> rw [abs_le] <;> constructor <;> linarith [show (0 : ℝ) ≤ (rho c p : ℝ) / p by positivity]

private lemma K_bound (c d n : ℕ) : |K_sieve c d n| ≤ 1 := by
  rw [K_sieve, Finset.abs_prod]
  exact Finset.prod_le_one (fun _ _ => abs_nonneg _)
    (fun p hp => val_bound c (Nat.prime_of_mem_primeFactors hp) _)

private lemma K_sifted (c : ℕ) {d n : ℕ} (hd : Squarefree d)
    (no : ∀ p ∈ d.primeFactors, n % p ∉ bad c p) :
    K_sieve c d n = (mult c d : ℝ) / (d : ℝ) := by
  unfold K_sieve mult
  push_cast
  calc
    _ = ∏ p ∈ d.primeFactors, ((rho c p : ℝ) / p) := by
      refine Finset.prod_congr rfl fun p hp => ?_
      simp [localVal, no p hp]
    _ = _ := by
      rw [Finset.prod_div_distrib]
      congr 1
      rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hd]

private lemma crt_sum (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime) (start : ℕ)
    (g : ℕ → ℕ → ℝ) :
    ∑ i ∈ Finset.range (∏ p ∈ P, p), ∏ p ∈ P, g p ((start + i) % p) =
      ∏ p ∈ P, ∑ j ∈ Finset.range p, g p j := by
  classical
  let a (p : P) := p.val
  have hne (p : P) : a p ≠ 0 := (hp _ p.prop).ne_zero
  let (p : P) : NeZero (a p) := ⟨hne p⟩
  let m := ∏ p : P, a p
  have : NeZero m := ⟨Finset.prod_ne_zero_iff.mpr (fun p _ => hne p)⟩
  let e := ZMod.prodEquivPi a (fun i j hij => (Nat.coprime_primes (hp _ i.prop) (hp _ j.prop)).mpr
    (fun eq => hij (Subtype.ext eq)))
  let shift := Equiv.addLeft (start : ZMod m)
  let F (v : (p : P) → ZMod (a p)) := ∏ p, g p.val (v p).val
  have aux (q : ℕ) [NeZero q] (i : Fin q) : ZMod.finEquiv q i = (i.val : ZMod q) := by
    cases q with
    | zero => exact (NeZero.ne 0 rfl).elim
    | succ q => apply Fin.ext; exact (Nat.mod_eq_of_lt i.isLt).symm
  have eqg (i : Fin m) : F (e (shift (ZMod.finEquiv m i))) = ∏ p ∈ P, g p ((start + i.val) % p) := by
    change (∏ p : P, g p.val ((e ((start : ZMod m) + ZMod.finEquiv m i)) p).val) = _
    rw [aux, ← Nat.cast_add, map_natCast]
    change (∏ p : P, g p.val (((start + i.val : ℕ) : ZMod (a p)).val)) = _
    simp only [ZMod.val_natCast]
    exact Finset.prod_coe_sort P (fun p => g p ((start + i.val) % p))
  have hm : m = ∏ p ∈ P, p := Finset.prod_coe_sort P id
  rw [← hm, ← Fin.sum_univ_eq_sum_range]
  calc
    _ = ∑ i : Fin m, F (e (shift (ZMod.finEquiv m i))) := Finset.sum_congr rfl (fun i _ => (eqg i).symm)
    _ = ∑ v, F v := Equiv.sum_comp (((ZMod.finEquiv m).toEquiv.trans shift).trans e.toEquiv) F
    _ = ∏ p : P, ∑ j : ZMod (a p), g p.val j.val :=
        (Fintype.prod_sum (fun (p : P) (j : ZMod (a p)) => g p.val j.val)).symm
    _ = ∏ p : P, ∑ j ∈ Finset.range p.val, g p.val j := by
      refine Finset.prod_congr rfl fun p _ => ?_
      rw [← Fin.sum_univ_eq_sum_range]
      symm
      calc
        _ = ∑ i : Fin (a p), g p.val (ZMod.finEquiv (a p) i).val := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [aux, ZMod.val_natCast, Nat.mod_eq_of_lt i.isLt]
        _ = _ := Equiv.sum_comp (ZMod.finEquiv (a p)).toEquiv (fun j => g p.val j.val)
    _ = _ := Finset.prod_coe_sort P (fun p => ∑ j ∈ Finset.range p, g p j)

private noncomputable def cell (c d p r : ℕ) : ℝ :=
  if p ∈ d.primeFactors then localVal c p r else 1

private lemma K_extend (c : ℕ) {d : ℕ} {P : Finset ℕ} (h : d.primeFactors ⊆ P) (n : ℕ) :
    K_sieve c d n = ∏ p ∈ P, cell c d p (n % p) := by
  calc
    _ = ∏ p ∈ d.primeFactors, cell c d p (n % p) :=
      Finset.prod_congr rfl fun p hp => by simp [cell, hp]
    _ = _ := Finset.prod_subset h (fun p _ hp => by simp [cell, hp])

private lemma indicators (c : ℕ) {p : ℕ} (x : ℝ) :
    (∑ r ∈ Finset.range p, if r ∈ bad c p then x else 0) = (rho c p : ℝ) * x := by
  rw [← Finset.sum_filter]
  have eq : (Finset.range p).filter (· ∈ bad c p) = bad c p := by
    ext r
    simp only [Finset.mem_filter]
    exact and_iff_right_of_imp (fun h => bad_subset c h)
  simp [eq, rho]

private lemma local_zero (c : ℕ) {p : ℕ} (hp : 0 < p) :
    ∑ r ∈ Finset.range p, localVal c p r = 0 := by
  simp only [localVal, Finset.sum_sub_distrib, indicators c, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul]
  have h : (0 : ℝ) < p := by exact_mod_cast hp
  field_simp
  ring

private lemma local_sq (c : ℕ) {p : ℕ} (hp : 0 < p) :
    ∑ r ∈ Finset.range p, localVal c p r * localVal c p r ≤ (rho c p : ℝ) := by
  let a := (rho c p : ℝ) / p
  have e (r : ℕ) : localVal c p r * localVal c p r =
      a ^ 2 + (if r ∈ bad c p then 1 - 2 * a else 0) := by
    unfold localVal; dsimp [a]; split_ifs <;> ring
  simp_rw [e]
  rw [Finset.sum_add_distrib, indicators c]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  dsimp [a]
  have h : (0 : ℝ) < p := by exact_mod_cast hp
  field_simp
  nlinarith [sq_nonneg (rho c p : ℝ), mul_nonneg h.le (sq_nonneg (rho c p : ℝ))]

private def period (d e : ℕ) : ℕ := ∏ p ∈ d.primeFactors ∪ e.primeFactors, p

private lemma period_property {d e : ℕ} (hd : Squarefree d) (he : Squarefree e) :
    0 < period d e ∧ period d e ≤ d * e := by
  let P := d.primeFactors ∪ e.primeFactors
  have pp (p) (hp : p ∈ P) : p.Prime :=
    (Finset.mem_union.mp hp).elim Nat.prime_of_mem_primeFactors Nat.prime_of_mem_primeFactors
  have h1 : 0 < period d e := Finset.prod_pos (fun p hp => (pp p hp).pos)
  have h2 : 0 < ∏ p ∈ d.primeFactors ∩ e.primeFactors, p :=
    Finset.prod_pos (fun p hp => (Nat.prime_of_mem_primeFactors (Finset.mem_inter.mp hp).1).pos)
  refine ⟨h1, ?_⟩
  calc
    _ ≤ period d e * (∏ p ∈ d.primeFactors ∩ e.primeFactors, p) := Nat.le_mul_of_pos_right _ h2
    _ = d * e := by
      rw [period, Finset.prod_union_inter, Nat.prod_primeFactors_of_squarefree hd,
        Nat.prod_primeFactors_of_squarefree he]

private lemma block_sieve (c : ℕ) {d e : ℕ} (hd : Squarefree d) (he : Squarefree e) (start : ℕ) :
    ∑ i ∈ Finset.range (period d e), K_sieve c d (start + i) * K_sieve c e (start + i) ≤
      if d = e then (mult c d : ℝ) else 0 := by
  let P := d.primeFactors ∪ e.primeFactors
  have pp (p) (hp : p ∈ P) : p.Prime :=
    (Finset.mem_union.mp hp).elim Nat.prime_of_mem_primeFactors Nat.prime_of_mem_primeFactors
  let g (p r : ℕ) := cell c d p r * cell c e p r
  have ec (n : ℕ) : K_sieve c d n * K_sieve c e n = ∏ p ∈ P, g p (n % p) := by
    rw [K_extend c (P := P) Finset.subset_union_left,
      K_extend c (d := e) (P := P) Finset.subset_union_right, ← Finset.prod_mul_distrib]
  simp_rw [ec]
  change ∑ i ∈ Finset.range (∏ p ∈ P, p), _ ≤ _
  rw [crt_sum P pp start g]
  by_cases eq : d = e
  · subst e
    rw [if_pos rfl]
    change _ ≤ ((∏ p ∈ d.primeFactors, rho c p : ℕ) : ℝ)
    push_cast
    dsimp [P]
    rw [Finset.union_idempotent]
    refine Finset.prod_le_prod (fun p _ => Finset.sum_nonneg fun i _ => mul_self_nonneg _) ?_
    intro p hp
    simpa only [g, cell, if_pos hp] using local_sq c (Nat.prime_of_mem_primeFactors hp).pos
  · rw [if_neg eq]
    apply le_of_eq
    apply Finset.prod_eq_zero_iff.mpr
    have neq : d.primeFactors ≠ e.primeFactors := by
      intro hp
      have := congrArg (fun x : Finset ℕ => ∏ p ∈ x, p) hp
      simp [Nat.prod_primeFactors_of_squarefree hd, Nat.prod_primeFactors_of_squarefree he] at this
      contradiction
    obtain ⟨p, hp⟩ := Finset.ext_iff.not.mp neq |> Classical.not_forall.mp
    by_cases hpd : p ∈ d.primeFactors
    · have hpe : p ∉ e.primeFactors := by tauto
      have hm : p ∈ P := Finset.mem_union_left _ hpd
      refine ⟨p, hm, ?_⟩
      simpa only [g, cell, if_pos hpd, if_neg hpe, mul_one] using local_zero c (pp p hm).pos
    · have hpe : p ∈ e.primeFactors := by tauto
      have hm : p ∈ P := Finset.mem_union_right _ hpe
      refine ⟨p, hm, ?_⟩
      simpa only [g, cell, if_neg hpd, if_pos hpe, one_mul] using local_zero c (pp p hm).pos

private lemma interval_corr (c : ℕ) {d e : ℕ} (hd : Squarefree d) (he : Squarefree e) (start h : ℕ) :
    ∑ i ∈ Finset.range h, K_sieve c d (start + i) * K_sieve c e (start + i) ≤
      (if d = e then (h : ℝ) * mult c d / d else 0) + d * e := by
  let m := period d e
  have hm := (period_property hd he).1
  have hm0 : 0 < m := hm
  have hblocks (b : ℕ) :
      ∑ i ∈ Finset.range (b * m), K_sieve c d (start + i) * K_sieve c e (start + i) ≤
        (b : ℝ) * (if d = e then (mult c d : ℝ) else 0) := by
    induction b with
    | zero => simp
    | succ b ih =>
      rw [Nat.succ_mul, Finset.sum_range_add, Nat.cast_succ, add_mul, one_mul]
      apply add_le_add ih
      simpa [Nat.add_assoc] using block_sieve c hd he (start + b * m)
  have hrest (b r : ℕ) :
      ∑ i ∈ Finset.range r, K_sieve c d (start + (b + i)) * K_sieve c e (start + (b + i)) ≤ r := by
    calc
      _ ≤ ∑ i ∈ Finset.range r, (1 : ℝ) := Finset.sum_le_sum fun i _ =>
        (le_abs_self _).trans (by
          rw [abs_mul]
          exact (mul_le_mul (K_bound c d _) (K_bound c e _) (abs_nonneg _) zero_le_one).trans_eq
            (one_mul _))
      _ = _ := by simp
  have hx : h / m * m + h % m = h := Nat.div_add_mod' h m
  conv_lhs => rw [← hx, Finset.sum_range_add]
  have H := add_le_add (hblocks (h / m)) (hrest (h / m * m) (h % m))
  apply H.trans
  have hr : ((h % m : ℕ) : ℝ) ≤ (d : ℝ) * e := by
    exact_mod_cast (Nat.mod_lt h hm0).le.trans (period_property hd he).2
  apply add_le_add _ hr
  by_cases eq : d = e
  · subst e
    have hdm : m = d := by simp [m, period, Nat.prod_primeFactors_of_squarefree hd]
    simp only [if_true, hdm]
    rw [le_div_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero hd.ne_zero : (0 : ℝ) < d)]
    have hd' : ((h / d : ℕ) : ℝ) * d ≤ h := by exact_mod_cast Nat.div_mul_le_self h d
    nlinarith [mul_le_mul_of_nonneg_right hd' (Nat.cast_nonneg (mult c d) : (0 : ℝ) ≤ _)]
  · simp [eq]

private def divisorsTo (Q : ℕ) : Finset ℕ := (Finset.Icc 1 Q).filter Squarefree
private noncomputable def mass (c Q : ℕ) : ℝ :=
  ∑ d ∈ divisorsTo Q, (mult c d : ℝ) / (d : ℝ)
private noncomputable def kernel (c Q n : ℕ) : ℝ :=
  ∑ d ∈ divisorsTo Q, K_sieve c d n

private lemma energy_sieve (c start h Q : ℕ) :
    ∑ i ∈ Finset.range h, kernel c Q (start + i) ^ 2 ≤ h * mass c Q + (Q : ℝ) ^ 4 := by
  let D := divisorsTo Q
  have hd (d : ℕ) (hd_mem : d ∈ D) : d ≤ Q ∧ Squarefree d := by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hd_mem
    exact ⟨(Finset.mem_Icc.mp h1).2, h2⟩
  have hcard : D.card ≤ Q := (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq
    (show (Finset.Icc 1 Q).card = Q by simp)
  have hsum (i : ℕ) : kernel c Q (start + i) ^ 2 =
      ∑ d ∈ D, ∑ e ∈ D, K_sieve c d (start + i) * K_sieve c e (start + i) := by
    simp [kernel, D, pow_two, Finset.mul_sum, mul_comm]
  simp_rw [hsum]
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ d ∈ D, ∑ e ∈ D, ((if d = e then (h : ℝ) * mult c d / d else 0) + (Q : ℝ) ^ 2) := by
      refine Finset.sum_le_sum fun d hD => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun e hE => ?_
      refine (interval_corr c (hd d hD).2 (hd e hE).2 start h).trans ?_
      refine add_le_add le_rfl ?_
      exact_mod_cast (Nat.mul_le_mul (hd d hD).1 (hd e hE).1).trans_eq (pow_two Q).symm
    _ = h * mass c Q + (D.card : ℝ) ^ 2 * Q ^ 2 := by
      simp [Finset.sum_add_distrib, mass, ← Finset.mul_sum, div_eq_mul_inv, D, mul_assoc, pow_two]
    _ ≤ _ := by
      apply add_le_add le_rfl
      calc
        _ ≤ (Q : ℝ) ^ 2 * Q ^ 2 := by gcongr
        _ = _ := by ring

private lemma sifted_interval_card_le {c start len Q : ℕ} (hQ1 : 1 ≤ Q) (hQ4 : Q ^ 4 ≤ len)
    (P : Finset ℕ) (hsub : P ⊆ Finset.range len)
    (hsifted : ∀ i ∈ P, ∀ p : ℕ, p.Prime → p ≤ Q → (start + i) % p ∉ bad c p) :
    (P.card : ℝ) * mass c Q ≤ 2 * (len : ℝ) := by
  have hm1 : 1 ≤ mass c Q := by
    have h1mem : 1 ∈ divisorsTo Q := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hQ1⟩, by simp⟩
    have eq1 : (mult c 1 : ℝ) / (1 : ℝ) = 1 := by simp [mult]
    rw [← eq1]
    simpa only [Nat.cast_one, mass] using
      Finset.single_le_sum (f := fun d : ℕ => (mult c d : ℝ) / (d : ℝ))
        (fun d _ => by positivity) h1mem
  have cap : (P.card : ℝ) * (mass c Q) ^ 2 ≤ (len : ℝ) * mass c Q + (Q : ℝ) ^ 4 := by
    calc (P.card : ℝ) * (mass c Q) ^ 2
        = ∑ i ∈ P, kernel c Q (start + i) ^ 2 := by
          have hsame (i : ℕ) (hi : i ∈ P) : kernel c Q (start + i) = mass c Q := by
            refine Finset.sum_congr rfl fun d hd => ?_
            obtain ⟨hb, hsf⟩ := Finset.mem_filter.mp hd
            apply K_sifted c hsf
            intro p hp
            exact hsifted i hi p (Nat.prime_of_mem_primeFactors hp)
              ((Nat.le_of_dvd (Nat.pos_of_ne_zero hsf.ne_zero)
                (Nat.dvd_of_mem_primeFactors hp)).trans (Finset.mem_Icc.mp hb).2)
          rw [Finset.sum_congr rfl (fun i hi => congrArg (· ^ 2) (hsame i hi))]
          simp
      _ ≤ ∑ i ∈ Finset.range len, kernel c Q (start + i) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)
      _ ≤ _ := energy_sieve c start len Q
  apply le_of_mul_le_mul_right _ (by linarith : 0 < mass c Q)
  have hQ4' : (Q : ℝ) ^ 4 ≤ (len : ℝ) := by exact_mod_cast hQ4
  nlinarith [mul_le_mul_of_nonneg_left hm1 (Nat.cast_nonneg len : (0 : ℝ) ≤ len)]

/- ## Block 5b: Lower bound on `mass c Q` -/

private lemma weierstrass_prod_ge (S : Finset ℕ) (x : ℕ → ℝ)
    (hx : ∀ p ∈ S, 0 ≤ x p ∧ x p ≤ 1) :
    1 - ∑ p ∈ S, x p ≤ ∏ p ∈ S, (1 - x p) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    have ha0 := (hx a (Finset.mem_insert_self a S)).1
    have ha1 := (hx a (Finset.mem_insert_self a S)).2
    have hS : ∀ p ∈ S, 0 ≤ x p ∧ x p ≤ 1 := fun p hp => hx p (Finset.mem_insert_of_mem hp)
    have ih' := ih hS
    have hsum_nn : 0 ≤ ∑ p ∈ S, x p := Finset.sum_nonneg fun p hp => (hS p hp).1
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have h1 : 1 - (x a + ∑ p ∈ S, x p) ≤ (1 - x a) * (1 - ∑ p ∈ S, x p) := by
      have : 0 ≤ x a * ∑ p ∈ S, x p := mul_nonneg ha0 hsum_nn
      linarith [show (1 - x a) * (1 - ∑ p ∈ S, x p) =
        1 - (x a + ∑ p ∈ S, x p) + x a * ∑ p ∈ S, x p by ring]
    exact h1.trans (mul_le_mul_of_nonneg_left ih' (by linarith))

private lemma bad_card_eq {c p : ℕ} (hp : p.Prime) :
    rho c p = if p ∣ c then 1 else 2 := by
  dsimp [rho, bad]
  by_cases hpc : p ∣ c
  · have hfilt : (Finset.range p).filter (fun r => p ∣ r ∨ p ∣ c + r) = {0} := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
      constructor
      · rintro ⟨hr, h | h⟩
        · exact Nat.eq_zero_of_dvd_of_lt h hr
        · exact Nat.eq_zero_of_dvd_of_lt ((Nat.dvd_add_right hpc).mp h) hr
      · rintro rfl
        exact ⟨hp.pos, Or.inl (dvd_zero p)⟩
    rw [if_pos hpc, hfilt, Finset.card_singleton]
  · let r₁ := (p - c % p) % p
    have hr₁_lt : r₁ < p := Nat.mod_lt _ hp.pos
    have hcm_pos : 0 < c % p := Nat.pos_of_ne_zero (fun h => hpc (Nat.dvd_of_mod_eq_zero h))
    have hcm_lt : c % p < p := Nat.mod_lt c hp.pos
    have hr₁_eq : r₁ = p - c % p := Nat.mod_eq_of_lt (by omega)
    have hr₁_ne : r₁ ≠ 0 := by omega
    have hr₁_dvd : p ∣ c + r₁ := by
      have hdiv := Nat.div_add_mod c p
      have e : c + r₁ = (c / p + 1) * p := by
        rw [Nat.add_mul, one_mul, mul_comm (c / p) p]
        omega
      rw [e]
      exact dvd_mul_left p _
    have hfilt : (Finset.range p).filter (fun r => p ∣ r ∨ p ∣ c + r) = {0, r₁} := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hr, h | h⟩
        · exact Or.inl (Nat.eq_zero_of_dvd_of_lt h hr)
        · right
          rcases le_or_gt r r₁ with hle | hgt
          · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
            have hdvd : p ∣ d := by
              have e : c + r₁ = (c + r) + d := by omega
              rw [e] at hr₁_dvd
              exact (Nat.dvd_add_right h).mp hr₁_dvd
            have hd0 : d = 0 := Nat.eq_zero_of_dvd_of_lt hdvd (by omega)
            omega
          · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hgt.le
            have hdvd : p ∣ d := by
              have e : c + r = (c + r₁) + d := by omega
              rw [e] at h
              exact (Nat.dvd_add_right hr₁_dvd).mp h
            have hd0 : d = 0 := Nat.eq_zero_of_dvd_of_lt hdvd (by omega)
            omega
      · rintro (rfl | rfl)
        · exact ⟨hp.pos, Or.inl (dvd_zero p)⟩
        · exact ⟨hr₁_lt, Or.inr hr₁_dvd⟩
    rw [if_neg hpc, hfilt, Finset.card_pair hr₁_ne.symm]

private lemma sum_divisors_two_prod (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    ∑ d ∈ (∏ p ∈ P, p).divisors, (∏ _p ∈ d.primeFactors, (2 : ℝ)) / (d : ℝ) =
      ∏ p ∈ P, (1 + 2 / (p : ℝ)) := by
  induction P using Finset.induction_on with
  | empty => simp
  | insert q P hq ih =>
    have hqP : q.Prime := hP q (Finset.mem_insert_self q P)
    have hP' : ∀ p ∈ P, p.Prime := fun p hp => hP p (Finset.mem_insert_of_mem hp)
    let Q' := ∏ p ∈ P, p
    have hQ'_pos : 0 < Q' := Finset.prod_pos fun p hp => (hP' p hp).pos
    have hcop : q.Coprime Q' := by
      refine Nat.Coprime.prod_right fun p hp => ?_
      exact (Nat.coprime_primes hqP (hP' p hp)).mpr (fun h => hq (h ▸ hp))
    have hdiv_eq : (q * Q').divisors = Q'.divisors ∪ Q'.divisors.image (q * ·) := by
      ext e
      constructor
      · intro he
        obtain ⟨he_dvd, he_nz⟩ := Nat.mem_divisors.mp he
        by_cases hqe : q ∣ e
        · obtain ⟨d, rfl⟩ := hqe
          exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨d,
            Nat.mem_divisors.mpr ⟨(Nat.mul_dvd_mul_iff_left hqP.pos).mp he_dvd, hQ'_pos.ne'⟩, rfl⟩)
        · have hcop_qe : q.Coprime e := hqP.coprime_iff_not_dvd.mpr hqe
          exact Finset.mem_union_left _ (Nat.mem_divisors.mpr
            ⟨hcop_qe.symm.dvd_of_dvd_mul_left he_dvd, hQ'_pos.ne'⟩)
      · intro he
        rcases Finset.mem_union.mp he with he1 | he2
        · have hd := (Nat.mem_divisors.mp he1).1
          exact Nat.mem_divisors.mpr ⟨hd.trans (dvd_mul_left Q' q),
            mul_ne_zero hqP.ne_zero hQ'_pos.ne'⟩
        · obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp he2
          exact Nat.mem_divisors.mpr ⟨mul_dvd_mul_left q (Nat.mem_divisors.mp hd).1,
            mul_ne_zero hqP.ne_zero hQ'_pos.ne'⟩
    have hdisj : Disjoint Q'.divisors (Q'.divisors.image (q * ·)) := by
      rw [Finset.disjoint_left]
      intro e he1 he2
      obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp he2
      have hdvdQ : q * d ∣ Q' := (Nat.mem_divisors.mp he1).1
      exact hqP.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd (dvd_refl q) ((dvd_mul_right q d).trans hdvdQ))
    have hinj : Function.Injective (q * ·) := fun a b h => Nat.eq_of_mul_eq_mul_left hqP.pos h
    have hterm_mul : ∀ d ∈ Q'.divisors,
        (∏ _p ∈ (q * d).primeFactors, (2 : ℝ)) / ((q * d : ℕ) : ℝ) =
          (2 / (q : ℝ)) * ((∏ _p ∈ d.primeFactors, (2 : ℝ)) / (d : ℝ)) := by
      intro d hd
      have hd_dvd : d ∣ Q' := (Nat.mem_divisors.mp hd).1
      have hd_pos : 0 < d := Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hQ'_pos.ne' hd_dvd)
      have hnd_qd : ¬ q ∣ d := fun hqd =>
        hqP.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd (dvd_refl q) (hqd.trans hd_dvd))
      have hqd_nmem : q ∉ d.primeFactors := fun h => hnd_qd (Nat.dvd_of_mem_primeFactors h)
      have hq_pf : q.primeFactors = {q} := by
        ext p
        rw [Nat.mem_primeFactors, Finset.mem_singleton]
        constructor
        · rintro ⟨hpp, hpd, _⟩
          exact (Nat.prime_dvd_prime_iff_eq hpp hqP).mp hpd
        · rintro rfl
          exact ⟨hqP, dvd_refl _, hqP.ne_zero⟩
      have hpf_eq : (q * d).primeFactors = insert q d.primeFactors := by
        rw [Nat.primeFactors_mul hqP.ne_zero hd_pos.ne', hq_pf, Finset.singleton_union]
      rw [hpf_eq, Finset.prod_insert hqd_nmem, Nat.cast_mul]
      ring
    rw [Finset.prod_insert hq]
    change ∑ d ∈ (q * Q').divisors, (∏ _p ∈ d.primeFactors, (2 : ℝ)) / (d : ℝ) = _
    rw [hdiv_eq, Finset.sum_union hdisj, Finset.sum_image hinj.injOn]
    have hsum2 : ∑ d ∈ Q'.divisors, (∏ _p ∈ (q * d).primeFactors, (2 : ℝ)) / ((q * d : ℕ) : ℝ) =
        (2 / (q : ℝ)) * ∑ d ∈ Q'.divisors, (∏ _p ∈ d.primeFactors, (2 : ℝ)) / (d : ℝ) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl hterm_mul
    rw [hsum2, ← one_add_mul, ih hP', Finset.prod_insert hq]

private lemma sum_Icc_sqfree_coprime_inv_ge (Q_kill X : ℕ) :
    (1 / 2 : ℝ) * ∑ m ∈ (Finset.Icc 1 X).filter (fun m => m.Coprime Q_kill), (1 / (m : ℝ)) ≤
      ∑ d₂ ∈ (Finset.Icc 1 X).filter (fun d => Squarefree d ∧ d.Coprime Q_kill), (1 / (d₂ : ℝ)) := by
  let I_cop := (Finset.Icc 1 X).filter (fun m => m.Coprime Q_kill)
  let D₂ := (Finset.Icc 1 X).filter (fun d => Squarefree d ∧ d.Coprime Q_kill)
  choose a b eqn sf using Nat.sq_mul_squarefree
  let pair (m : ℕ) := (b m, a m)
  have hinj : Function.Injective pair := by
    intro n m h
    have eb : b n = b m := congrArg Prod.fst h
    have ea : a n = a m := congrArg Prod.snd h
    rw [← eqn n, eb, ea, eqn m]
  have hsub : I_cop.image pair ⊆ Finset.Icc 1 X ×ˢ D₂ := by
    intro u hu
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨hm_Icc, hm_cop⟩ := Finset.mem_filter.mp hm
    obtain ⟨hm1, hmX⟩ := Finset.mem_Icc.mp hm_Icc
    have he := eqn m
    have ha : 0 < a m := by by_contra! hz; simp [Nat.eq_zero_of_le_zero hz] at he; omega
    have hb : 0 < b m := by by_contra! hz; simp [Nat.eq_zero_of_le_zero hz] at he; omega
    have ha_dvd : a m ∣ m := ⟨b m ^ 2, by linarith⟩
    have hb_dvd : b m ∣ m := ⟨b m * a m, by
      calc m = b m ^ 2 * a m := he.symm
        _ = b m * (b m * a m) := by ring⟩
    have ha_le : a m ≤ X := (Nat.le_of_dvd (by omega) ha_dvd).trans hmX
    have hb_le : b m ≤ X := (Nat.le_of_dvd (by omega) hb_dvd).trans hmX
    have ha_cop : (a m).Coprime Q_kill := hm_cop.coprime_dvd_left ha_dvd
    exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hb, hb_le⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨ha, ha_le⟩, sf m, ha_cop⟩⟩
  let wt (u : ℕ × ℕ) : ℝ := (1 / (u.1 : ℝ) ^ 2) * (1 / (u.2 : ℝ))
  have hsq_sum : ∑ i ∈ Finset.Icc 1 X, (1 / (i : ℝ) ^ 2) ≤ 2 := by
    by_cases hX1 : 1 ≤ X
    · have hsplit : Finset.Icc 1 X = insert 1 (Finset.Icc 2 X) := by
        ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : (1 : ℕ) ∉ Finset.Icc 2 X := by simp
      rw [hsplit, Finset.sum_insert hnot, show (1 : ℝ) / ((1 : ℕ) : ℝ) ^ 2 = 1 by norm_num]
      by_cases hX2 : 2 ≤ X
      · have h1 : ∑ i ∈ Finset.Icc 2 X, (1 / (i : ℝ) ^ 2) ≤
            ∑ i ∈ Finset.Icc 2 X, (1 / ((i : ℝ) - 1) - 1 / (i : ℝ)) := by
          refine Finset.sum_le_sum fun i hi => ?_
          rw [Finset.mem_Icc] at hi
          have hi2 : (2 : ℝ) ≤ i := by exact_mod_cast hi.1
          have hi0 : (i : ℝ) ≠ 0 := by linarith
          have hi1 : (i : ℝ) - 1 ≠ 0 := by linarith
          have hipos : 0 < (i : ℝ) * ((i : ℝ) - 1) := mul_pos (by linarith) (by linarith)
          have heq : 1 / ((i : ℝ) - 1) - 1 / (i : ℝ) = 1 / ((i : ℝ) * ((i : ℝ) - 1)) := by
            field_simp [hi0, hi1]; ring
          rw [heq]
          apply one_div_le_one_div_of_le hipos
          nlinarith
        have h2 : ∑ i ∈ Finset.Icc 2 X, (1 / ((i : ℝ) - 1) - 1 / (i : ℝ)) = 1 - 1 / (X : ℝ) := by
          have hIco : Finset.Icc 2 X = Finset.Ico 2 (X + 1) := rfl
          rw [hIco, Finset.sum_Ico_eq_sum_range]
          have hsub' := Finset.sum_range_sub' (fun k : ℕ => 1 / ((1 + k : ℕ) : ℝ)) (X + 1 - 2)
          have hcongr : ∑ k ∈ Finset.range (X + 1 - 2),
              (1 / (((2 + k : ℕ) : ℝ) - 1) - 1 / ((2 + k : ℕ) : ℝ)) =
              ∑ k ∈ Finset.range (X + 1 - 2),
                (1 / ((1 + k : ℕ) : ℝ) - 1 / ((1 + (k + 1) : ℕ) : ℝ)) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            have e1 : (((2 + k : ℕ) : ℝ) - 1) = ((1 + k : ℕ) : ℝ) := by push_cast; ring
            have e2 : (2 + k : ℕ) = 1 + (k + 1) := by omega
            rw [e1, e2]
          rw [hcongr, hsub']
          have e3 : 1 + (X + 1 - 2) = X := by omega
          rw [e3]
          norm_num
        have hXpos : (0 : ℝ) ≤ 1 / (X : ℝ) := by positivity
        linarith
      · have hemp : Finset.Icc 2 X = ∅ := by
          ext i; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
        simp [hemp]
    · have hemp : Finset.Icc 1 X = ∅ := by
        ext i; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
      simp [hemp]
  have hcalc : ∑ m ∈ I_cop, (1 / (m : ℝ)) ≤ 2 * ∑ d₂ ∈ D₂, (1 / (d₂ : ℝ)) := by
    calc ∑ m ∈ I_cop, (1 / (m : ℝ))
        = ∑ m ∈ I_cop, wt (pair m) := by
          refine Finset.sum_congr rfl fun m _ => ?_
          dsimp [wt, pair]
          have heR : (b m : ℝ) ^ 2 * (a m : ℝ) = (m : ℝ) := by exact_mod_cast eqn m
          rw [← heR]
          ring
      _ = ∑ u ∈ I_cop.image pair, wt u := (Finset.sum_image hinj.injOn).symm
      _ ≤ ∑ u ∈ Finset.Icc 1 X ×ˢ D₂, wt u :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by dsimp [wt]; positivity)
      _ = (∑ i ∈ Finset.Icc 1 X, (1 / (i : ℝ) ^ 2)) * (∑ d₂ ∈ D₂, (1 / (d₂ : ℝ))) := by
          rw [Finset.sum_product, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
      _ ≤ 2 * ∑ d₂ ∈ D₂, (1 / (d₂ : ℝ)) :=
          mul_le_mul_of_nonneg_right hsq_sum (Finset.sum_nonneg fun _ _ => by positivity)
  linarith

private lemma sum_Icc_coprime_inv_ge_harmonic (P_kill : Finset ℕ)
    (hP_prime : ∀ p ∈ P_kill, p.Prime)
    {X : ℕ} (hB1 : 1 ≤ X / (∏ p ∈ P_kill, p))
    (hQ_gt1 : 1 < ∏ p ∈ P_kill, p) :
    let Q_kill := ∏ p ∈ P_kill, p
    let B := X / Q_kill
    (∏ p ∈ P_kill, (1 - 1 / (p : ℝ))) * Real.log (B : ℝ) ≤
      ∑ m ∈ (Finset.Icc 1 X).filter (fun m => m.Coprime Q_kill), (1 / (m : ℝ)) := by
  intro Q_kill B
  let I_cop := (Finset.Icc 1 X).filter (fun m => m.Coprime Q_kill)
  let R_cop := (Finset.range Q_kill).filter (fun r => Q_kill.Coprime r)
  have hR_card : R_cop.card = Q_kill.totient := (Nat.totient_eq_card_coprime Q_kill).symm
  let map_br (br : ℕ × ℕ) : ℕ := br.1 * Q_kill + br.2
  have hr_ge1 : ∀ r ∈ R_cop, 1 ≤ r := by
    intro r hr
    have hr_cop := (Finset.mem_filter.mp hr).2
    by_contra! hr0
    have : r = 0 := by omega
    rw [this, Nat.coprime_zero_right] at hr_cop
    omega
  have hmap_sub : (Finset.range B ×ˢ R_cop).image map_br ⊆ I_cop := by
    intro m hm
    obtain ⟨⟨b, r⟩, hbr, rfl⟩ := Finset.mem_image.mp hm
    obtain ⟨hb, hr⟩ := Finset.mem_product.mp hbr
    have hbB : b < B := Finset.mem_range.mp hb
    have hrQ : r < Q_kill := Finset.mem_range.mp (Finset.mem_filter.mp hr).1
    have hr_cop := (Finset.mem_filter.mp hr).2
    have hr1 : 1 ≤ r := hr_ge1 r hr
    have hm_le : b * Q_kill + r ≤ X := by
      calc b * Q_kill + r ≤ b * Q_kill + Q_kill := by omega
        _ = (b + 1) * Q_kill := by rw [Nat.add_mul, one_mul]
        _ ≤ B * Q_kill := Nat.mul_le_mul_right Q_kill hbB
        _ ≤ X := Nat.div_mul_le_self X Q_kill
    have hm_cop : (b * Q_kill + r).Coprime Q_kill := by
      rw [add_comm (b * Q_kill) r, Nat.coprime_add_mul_right_left]
      exact hr_cop.symm
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_trans hr1 (Nat.le_add_left r _), hm_le⟩, hm_cop⟩
  have hmap_inj : Set.InjOn map_br ((Finset.range B ×ˢ R_cop : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
    rintro ⟨b₁, r₁⟩ h1 ⟨b₂, r₂⟩ h2 heq
    have h1' := Finset.mem_product.mp (Finset.mem_coe.mp h1)
    have h2' := Finset.mem_product.mp (Finset.mem_coe.mp h2)
    have hr₁ : r₁ < Q_kill := Finset.mem_range.mp (Finset.mem_filter.mp h1'.2).1
    have hr₂ : r₂ < Q_kill := Finset.mem_range.mp (Finset.mem_filter.mp h2'.2).1
    dsimp [map_br] at heq
    rcases lt_trichotomy b₁ b₂ with hlt | rfl | hgt
    · have : (b₁ + 1) * Q_kill ≤ b₂ * Q_kill := Nat.mul_le_mul_right Q_kill hlt
      rw [Nat.add_mul, one_mul] at this
      omega
    · exact Prod.ext rfl (by omega)
    · have : (b₂ + 1) * Q_kill ≤ b₁ * Q_kill := Nat.mul_le_mul_right Q_kill hgt
      rw [Nat.add_mul, one_mul] at this
      omega
  have htot_eq : ((Q_kill.totient : ℝ) / Q_kill) = ∏ p ∈ P_kill, (1 - 1 / (p : ℝ)) :=
    totient_prod_primes_div P_kill hP_prime
  have hharm_B : Real.log (B : ℝ) ≤ ∑ b ∈ Finset.range B, (1 / ((b + 1 : ℕ) : ℝ)) := by
    have h1 : Real.log (B : ℝ) ≤ Real.log ((B + 1 : ℕ) : ℝ) :=
      Real.log_le_log (by exact_mod_cast hB1) (by exact_mod_cast Nat.le_succ B)
    have h2 : Real.log ((B + 1 : ℕ) : ℝ) ≤ (harmonic B : ℝ) := log_add_one_le_harmonic B
    have h3 : (harmonic B : ℝ) = ∑ b ∈ Finset.range B, (1 / ((b + 1 : ℕ) : ℝ)) := by
      rw [harmonic_eq_sum_Icc, Rat.cast_sum]
      rw [show Finset.Icc 1 B = Finset.Ico 1 (B + 1) by rfl, Finset.sum_Ico_eq_sum_range]
      simp [Nat.add_comm 1, one_div]
    linarith
  calc (∏ p ∈ P_kill, (1 - 1 / (p : ℝ))) * Real.log (B : ℝ)
      ≤ ((Q_kill.totient : ℝ) / Q_kill) * ∑ b ∈ Finset.range B, (1 / ((b + 1 : ℕ) : ℝ)) := by
        rw [htot_eq]
        refine mul_le_mul_of_nonneg_left hharm_B (Finset.prod_nonneg fun p hp => ?_)
        have hp1 : (1 : ℝ) < p := by exact_mod_cast (hP_prime p hp).one_lt
        exact sub_nonneg.mpr ((div_lt_one (by linarith)).mpr hp1).le
    _ = ∑ b ∈ Finset.range B, ∑ _r ∈ R_cop, (1 / (((b + 1) * Q_kill : ℕ) : ℝ)) := by
        rw [← hR_card, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_const, nsmul_eq_mul]
        push_cast
        simp only [one_div, mul_inv]
        ring
    _ ≤ ∑ b ∈ Finset.range B, ∑ r ∈ R_cop, (1 / ((b * Q_kill + r : ℕ) : ℝ)) := by
        refine Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun r hr => ?_
        have hr_lt : r < Q_kill := Finset.mem_range.mp (Finset.mem_filter.mp hr).1
        have hr1 : 1 ≤ r := hr_ge1 r hr
        apply one_div_le_one_div_of_le (by exact_mod_cast (by omega : 0 < b * Q_kill + r))
        exact_mod_cast (show b * Q_kill + r ≤ (b + 1) * Q_kill by rw [Nat.add_mul, one_mul]; omega)
    _ = ∑ br ∈ Finset.range B ×ˢ R_cop, (1 / ((map_br br : ℕ) : ℝ)) :=
        (Finset.sum_product (Finset.range B) R_cop (fun br => 1 / ((map_br br : ℕ) : ℝ))).symm
    _ = ∑ m ∈ (Finset.range B ×ˢ R_cop).image map_br, (1 / (m : ℝ)) := by
        symm
        exact Finset.sum_image (f := fun m : ℕ => (1 / (m : ℝ))) hmap_inj
    _ ≤ ∑ m ∈ I_cop, (1 / (m : ℝ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg hmap_sub fun _ _ _ => by positivity

private lemma mass_lower_bound {c z Q Y K : ℕ} {P_kill : Finset ℕ} {δ : ℝ}
    (hK8 : 8 ≤ K) (hKY : K < Y) (hQz : Q ≤ z)
    (hP_def : P_kill = (Nat.primesLE Y).filter (K < ·))
    (hP_ne : P_kill.Nonempty)
    (hδ_eq : δ = ∏ p ∈ P_kill, ((p : ℝ) - 2) / ((p : ℝ) - 1))
    (hc_rest : ∀ p ∈ z.primesLE \ P_kill, p ∣ c)
    (hc_kill : ∀ p ∈ P_kill, ¬ p ∣ c)
    (hB1 : 1 ≤ Q / (∏ p ∈ P_kill, p) / (∏ p ∈ P_kill, p)) :
    let Q_kill := ∏ p ∈ P_kill, p
    let B := Q / Q_kill / Q_kill
    (1 / 4 : ℝ) * δ⁻¹ * Real.log (B : ℝ) ≤ mass c Q := by
  intro Q_kill B
  have hP_prop : ∀ p ∈ P_kill, p.Prime ∧ K < p ∧ p ≤ Y := by
    intro p hp
    rw [hP_def, Finset.mem_filter, Nat.mem_primesLE] at hp
    exact ⟨hp.1.2, hp.2, hp.1.1⟩
  have hQ_kill_pos : 0 < Q_kill := Finset.prod_pos fun p hp => (hP_prop p hp).1.pos
  have hQ_kill_gt1 : 1 < Q_kill := by
    obtain ⟨p₀, hp₀⟩ := hP_ne
    have hp₀_9 : 9 ≤ p₀ := by have := (hP_prop p₀ hp₀).2.1; omega
    have hdvd : p₀ ∣ Q_kill := Finset.dvd_prod_of_mem id hp₀
    have := Nat.le_of_dvd hQ_kill_pos hdvd
    omega
  have hQ_kill_sf : Squarefree Q_kill := by
    refine Finset.squarefree_prod_of_pairwise_isCoprime (fun p hp q hq hpq => ?_)
      (fun p hp => (hP_prop p hp).1.squarefree)
    change IsRelPrime p q
    rw [← Nat.coprime_iff_isRelPrime]
    exact (Nat.coprime_primes (hP_prop p hp).1 (hP_prop q hq).1).mpr hpq
  have hQ_kill_pf : Q_kill.primeFactors = P_kill :=
    Nat.primeFactors_prod (fun p hp => (hP_prop p hp).1)
  let X := Q / Q_kill
  have hB1' : 1 ≤ X / Q_kill := hB1
  have hX1 : 1 ≤ X := by
    by_contra! hX0
    have hX_zero : X = 0 := Nat.lt_one_iff.mp hX0
    have hB0 : (Q / Q_kill) / Q_kill = 0 := by
      change X / Q_kill = 0
      rw [hX_zero, Nat.zero_div]
    exact absurd hB1' (by rw [hB0]; decide)
  let D₁ := Q_kill.divisors
  let D₂ := (Finset.Icc 1 X).filter (fun d => Squarefree d ∧ d.Coprime Q_kill)
  have hpair_mem : ∀ p ∈ D₁ ×ˢ D₂, p.1 * p.2 ∈ divisorsTo Q := by
    rintro ⟨d₁, d₂⟩ hp
    obtain ⟨hd₁, hd₂⟩ := Finset.mem_product.mp hp
    obtain ⟨hd₁_dvd, _⟩ := Nat.mem_divisors.mp hd₁
    obtain ⟨hd₂_Icc, hd₂_sf, hd₂_cop⟩ := Finset.mem_filter.mp hd₂
    obtain ⟨hd₂_1, hd₂_X⟩ := Finset.mem_Icc.mp hd₂_Icc
    have hd₁_pos : 0 < d₁ := Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hQ_kill_pos.ne' hd₁_dvd)
    have hd₁_le : d₁ ≤ Q_kill := Nat.le_of_dvd hQ_kill_pos hd₁_dvd
    have hd₁_sf : Squarefree d₁ := hQ_kill_sf.squarefree_of_dvd hd₁_dvd
    have hcop : d₁.Coprime d₂ := hd₂_cop.symm.coprime_dvd_left hd₁_dvd
    have hsf : Squarefree (d₁ * d₂) := (Nat.squarefree_mul hcop).mpr ⟨hd₁_sf, hd₂_sf⟩
    have hle : d₁ * d₂ ≤ Q :=
      (Nat.mul_le_mul hd₁_le hd₂_X).trans (Nat.mul_div_le Q Q_kill)
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hd₁_pos hd₂_1, hle⟩, hsf⟩
  have hpair_inj : Set.InjOn (fun p : ℕ × ℕ => p.1 * p.2) ((D₁ ×ˢ D₂ : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
    rintro ⟨d₁, d₂⟩ h1 ⟨e₁, e₂⟩ h2 heq
    have gcd_eq (a b : ℕ) (ha : a ∈ D₁) (hb : b ∈ D₂) : (a * b).gcd Q_kill = a := by
      have ha_dvd : a ∣ Q_kill := (Nat.mem_divisors.mp ha).1
      have hb_cop : b.Coprime Q_kill := (Finset.mem_filter.mp hb).2.2
      have hgcd_cop : ((a * b).gcd Q_kill).Coprime b :=
        hb_cop.symm.coprime_dvd_left (Nat.gcd_dvd_right (a * b) Q_kill)
      exact Nat.dvd_antisymm
        (hgcd_cop.dvd_of_dvd_mul_right (Nat.gcd_dvd_left (a * b) Q_kill))
        (Nat.dvd_gcd (dvd_mul_right a b) ha_dvd)
    have h1' := Finset.mem_product.mp (Finset.mem_coe.mp h1)
    have h2' := Finset.mem_product.mp (Finset.mem_coe.mp h2)
    have hd₁_eq : d₁ = e₁ := by
      have := congrArg (fun n => n.gcd Q_kill) heq
      dsimp only at this
      rwa [gcd_eq d₁ d₂ h1'.1 h1'.2, gcd_eq e₁ e₂ h2'.1 h2'.2] at this
    have hd₁_pos : 0 < d₁ :=
      Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hQ_kill_pos.ne' (Nat.mem_divisors.mp h1'.1).1)
    have hd₂_eq : d₂ = e₂ := by
      rw [← hd₁_eq] at heq
      exact Nat.eq_of_mul_eq_mul_left hd₁_pos heq
    exact Prod.ext hd₁_eq hd₂_eq
  have hmult_val : ∀ p ∈ D₁ ×ˢ D₂,
      (mult c (p.1 * p.2) : ℝ) / ((p.1 * p.2 : ℕ) : ℝ) =
        ((∏ _p ∈ p.1.primeFactors, (2 : ℝ)) / (p.1 : ℝ)) * (1 / (p.2 : ℝ)) := by
    rintro ⟨d₁, d₂⟩ hp
    obtain ⟨hd₁, hd₂⟩ := Finset.mem_product.mp hp
    have hd₁_dvd := (Nat.mem_divisors.mp hd₁).1
    obtain ⟨hd₂_Icc, _, hd₂_cop⟩ := Finset.mem_filter.mp hd₂
    have hcop : d₁.Coprime d₂ := hd₂_cop.symm.coprime_dvd_left hd₁_dvd
    have hpf : (d₁ * d₂).primeFactors = d₁.primeFactors ∪ d₂.primeFactors :=
      Nat.primeFactors_mul (ne_zero_of_dvd_ne_zero hQ_kill_pos.ne' hd₁_dvd)
        (by have := (Finset.mem_Icc.mp hd₂_Icc).1; omega)
    have hdisj : Disjoint d₁.primeFactors d₂.primeFactors := hcop.disjoint_primeFactors
    have hmult1 : mult c d₁ = ∏ _p ∈ d₁.primeFactors, 2 := by
      refine Finset.prod_congr rfl fun p hp_mem => ?_
      have hpp := Nat.prime_of_mem_primeFactors hp_mem
      have hpK : p ∈ P_kill := by
        rw [← hQ_kill_pf]
        exact Nat.mem_primeFactors.mpr
          ⟨hpp, (Nat.dvd_of_mem_primeFactors hp_mem).trans hd₁_dvd, hQ_kill_pos.ne'⟩
      rw [bad_card_eq hpp, if_neg (hc_kill p hpK)]
    have hmult2 : mult c d₂ = 1 := by
      rw [mult]
      refine Finset.prod_eq_one fun p hp_mem => ?_
      have hpp := Nat.prime_of_mem_primeFactors hp_mem
      have hpd₂ : p ∣ d₂ := Nat.dvd_of_mem_primeFactors hp_mem
      have hp_not_K : p ∉ P_kill := fun h =>
        hpp.not_dvd_one (hd₂_cop.gcd_eq_one ▸ Nat.dvd_gcd hpd₂ (Finset.dvd_prod_of_mem id h))
      have hpz : p ≤ z := (Nat.le_of_dvd (by have := (Finset.mem_Icc.mp hd₂_Icc).1; omega) hpd₂).trans
        ((Finset.mem_Icc.mp hd₂_Icc).2.trans ((Nat.div_le_self Q Q_kill).trans hQz))
      have hpmem : p ∈ z.primesLE \ P_kill :=
        Finset.mem_sdiff.mpr ⟨Nat.mem_primesLE.mpr ⟨hpz, hpp⟩, hp_not_K⟩
      rw [bad_card_eq hpp, if_pos (hc_rest p hpmem)]
    have hmult_prod : mult c (d₁ * d₂) = mult c d₁ * mult c d₂ := by
      rw [mult, hpf, Finset.prod_union hdisj]
      rfl
    rw [hmult_prod, hmult1, hmult2, mul_one, Nat.cast_prod, Nat.cast_mul]
    simp only [Nat.cast_ofNat]
    ring
  have hmass_prod : (∑ d₁ ∈ D₁, (∏ _p ∈ d₁.primeFactors, (2 : ℝ)) / (d₁ : ℝ)) *
      (∑ d₂ ∈ D₂, (1 / (d₂ : ℝ))) ≤ mass c Q := by
    calc (∑ d₁ ∈ D₁, (∏ _p ∈ d₁.primeFactors, (2 : ℝ)) / (d₁ : ℝ)) *
          (∑ d₂ ∈ D₂, (1 / (d₂ : ℝ)))
        = ∑ p ∈ D₁ ×ˢ D₂, ((∏ _p ∈ p.1.primeFactors, (2 : ℝ)) / (p.1 : ℝ)) * (1 / (p.2 : ℝ)) := by
          rw [Finset.sum_product, Finset.sum_mul]
          refine Finset.sum_congr rfl fun d₁ _ => ?_
          rw [Finset.mul_sum]
      _ = ∑ p ∈ D₁ ×ˢ D₂, (mult c (p.1 * p.2) : ℝ) / ((p.1 * p.2 : ℕ) : ℝ) :=
          Finset.sum_congr rfl fun p hp => (hmult_val p hp).symm
      _ = ∑ m ∈ (D₁ ×ˢ D₂).image (fun p => p.1 * p.2), (mult c m : ℝ) / (m : ℝ) :=
          (Finset.sum_image (f := fun m => (mult c m : ℝ) / (m : ℝ)) hpair_inj).symm
      _ ≤ mass c Q := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun m hm => ?_) (fun _ _ _ => by positivity)
          obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hm
          exact hpair_mem p hp
  have hD₁_eq : ∑ d₁ ∈ D₁, (∏ _p ∈ d₁.primeFactors, (2 : ℝ)) / (d₁ : ℝ) =
      ∏ p ∈ P_kill, (1 + 2 / (p : ℝ)) :=
    sum_divisors_two_prod P_kill (fun p hp => (hP_prop p hp).1)
  have hD₂_ge := sum_Icc_sqfree_coprime_inv_ge Q_kill X
  have hI_cop_ge := sum_Icc_coprime_inv_ge_harmonic P_kill (fun p hp => (hP_prop p hp).1) hB1' hQ_kill_gt1
  have hprod_err : (1 / 2 : ℝ) ≤ ∏ p ∈ P_kill, (1 - 4 / (p : ℝ) ^ 2) := by
    have hweier := weierstrass_prod_ge P_kill (fun p => 4 / (p : ℝ) ^ 2) (fun p hp => by
      have hp9 : (9 : ℝ) ≤ p := by exact_mod_cast (show 9 ≤ p by have := (hP_prop p hp).2.1; omega)
      refine ⟨by positivity, ?_⟩
      rw [div_le_one (by positivity)]
      nlinarith)
    have hP_Icc : P_kill ⊆ Finset.Icc 9 Y := fun p hp =>
      Finset.mem_Icc.mpr ⟨by have := (hP_prop p hp).2.1; omega, (hP_prop p hp).2.2⟩
    have hsum_err : ∑ p ∈ P_kill, (4 / (p : ℝ) ^ 2) ≤ 1 / 2 := by
      calc ∑ p ∈ P_kill, (4 / (p : ℝ) ^ 2)
          ≤ ∑ m ∈ Finset.Icc 9 Y, (4 / (m : ℝ) ^ 2) :=
            Finset.sum_le_sum_of_subset_of_nonneg hP_Icc fun _ _ _ => by positivity
        _ ≤ ∑ m ∈ Finset.Icc 9 Y, 4 * (1 / ((m : ℝ) - 1) - 1 / (m : ℝ)) := by
            refine Finset.sum_le_sum fun m hm => ?_
            have hm9 : (9 : ℝ) ≤ m := by exact_mod_cast (Finset.mem_Icc.mp hm).1
            have hm0 : (m : ℝ) ≠ 0 := by linarith
            have hm1 : (m : ℝ) - 1 ≠ 0 := by linarith
            have hmpos : 0 < (m : ℝ) * ((m : ℝ) - 1) := mul_pos (by linarith) (by linarith)
            have heq : 4 * (1 / ((m : ℝ) - 1) - 1 / (m : ℝ)) = 4 / ((m : ℝ) * ((m : ℝ) - 1)) := by
              field_simp [hm0, hm1]; ring
            rw [heq]
            apply div_le_div_of_nonneg_left (by norm_num) hmpos
            nlinarith
        _ = 4 * (1 / 8 - 1 / (Y : ℝ)) := by
            rw [← Finset.mul_sum]
            congr 1
            have h9Y : 9 ≤ Y := by omega
            have hIco : Finset.Icc 9 Y = Finset.Ico 9 (Y + 1) := rfl
            rw [hIco, Finset.sum_Ico_eq_sum_range]
            have hsub' := Finset.sum_range_sub' (fun k : ℕ => 1 / ((8 + k : ℕ) : ℝ)) (Y + 1 - 9)
            have hcongr : ∑ k ∈ Finset.range (Y + 1 - 9),
                (1 / (((9 + k : ℕ) : ℝ) - 1) - 1 / ((9 + k : ℕ) : ℝ)) =
                ∑ k ∈ Finset.range (Y + 1 - 9),
                  (1 / ((8 + k : ℕ) : ℝ) - 1 / ((8 + (k + 1) : ℕ) : ℝ)) := by
              refine Finset.sum_congr rfl fun k _ => ?_
              have e1 : (((9 + k : ℕ) : ℝ) - 1) = ((8 + k : ℕ) : ℝ) := by push_cast; ring
              have e2 : (9 + k : ℕ) = 8 + (k + 1) := by omega
              rw [e1, e2]
            rw [hcongr, hsub']
            have e3 : 8 + (Y + 1 - 9) = Y := by omega
            rw [e3]
            norm_num
        _ ≤ 1 / 2 := by
            have : (0 : ℝ) ≤ 1 / (Y : ℝ) := by positivity
            linarith
    linarith
  have hprod_id : (∏ p ∈ P_kill, (1 + 2 / (p : ℝ))) * (∏ p ∈ P_kill, (1 - 1 / (p : ℝ))) =
      δ⁻¹ * ∏ p ∈ P_kill, (1 - 4 / (p : ℝ) ^ 2) := by
    rw [hδ_eq, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hp9 : (9 : ℝ) ≤ p := by exact_mod_cast (show 9 ≤ p by have := (hP_prop p hp).2.1; omega)
    have hp0 : (p : ℝ) ≠ 0 := by linarith
    have hp2 : (p : ℝ) - 2 ≠ 0 := by linarith
    have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
    rw [inv_div]
    field_simp [hp0, hp2, hp1]
    ring
  have hδ_pos : 0 < δ := by
    rw [hδ_eq]
    refine Finset.prod_pos fun p hp => ?_
    have hp9 : (9 : ℝ) ≤ p := by exact_mod_cast (show 9 ≤ p by have := (hP_prop p hp).2.1; omega)
    exact div_pos (by linarith) (by linarith)
  have hlogB_nn : 0 ≤ Real.log (B : ℝ) := Real.log_natCast_nonneg B
  have hD₁_nn : 0 ≤ ∑ d₁ ∈ D₁, (∏ _p ∈ d₁.primeFactors, (2 : ℝ)) / (d₁ : ℝ) :=
    Finset.sum_nonneg fun _ _ => by positivity
  calc (1 / 4 : ℝ) * δ⁻¹ * Real.log (B : ℝ)
      = (1 / 2 : ℝ) * (δ⁻¹ * (1 / 2 : ℝ)) * Real.log (B : ℝ) := by ring
    _ ≤ (1 / 2 : ℝ) * (δ⁻¹ * ∏ p ∈ P_kill, (1 - 4 / (p : ℝ) ^ 2)) * Real.log (B : ℝ) := by
        have h1 : δ⁻¹ * (1 / 2 : ℝ) ≤ δ⁻¹ * ∏ p ∈ P_kill, (1 - 4 / (p : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left hprod_err (by positivity)
        nlinarith only [h1, hlogB_nn]
    _ = (∏ p ∈ P_kill, (1 + 2 / (p : ℝ))) *
          ((1 / 2 : ℝ) * ((∏ p ∈ P_kill, (1 - 1 / (p : ℝ))) * Real.log (B : ℝ))) := by
        rw [← hprod_id]; ring
    _ ≤ (∑ d₁ ∈ D₁, (∏ _p ∈ d₁.primeFactors, (2 : ℝ)) / (d₁ : ℝ)) * (∑ d₂ ∈ D₂, (1 / (d₂ : ℝ))) := by
        rw [hD₁_eq]
        refine mul_le_mul_of_nonneg_left ?_ ?_
        · exact (mul_le_mul_of_nonneg_left hI_cop_ge (by norm_num)).trans hD₂_ge
        · rw [← hD₁_eq]; exact hD₁_nn
    _ ≤ mass c Q := hmass_prod

/- ## Block 4 & Block 6: Smooth/sifted split and subinterval bound -/

private lemma smooth_card_le (P : Finset ℕ) (hP : ∀ p ∈ P, 2 ≤ p) (N : ℕ) :
    ((Finset.Icc 1 N).filter (fun n => n.primeFactors ⊆ P)).card ≤ (Nat.log 2 N + 1) ^ P.card := by
  induction P using Finset.induction_on with
  | empty =>
    simp only [Finset.card_empty, pow_zero]
    have hsub : (Finset.Icc 1 N).filter (fun n => n.primeFactors ⊆ ∅) ⊆ {1} := by
      intro n hn
      obtain ⟨hn_Icc, hn_pf⟩ := Finset.mem_filter.mp hn
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn_Icc).1
      rw [Finset.subset_empty] at hn_pf
      have heq : n = 1 := by
        rw [← Nat.prod_factorization_pow_eq_self (by omega : n ≠ 0), Finsupp.prod,
          Nat.support_factorization, hn_pf, Finset.prod_empty]
      exact Finset.mem_singleton.mpr heq
    exact (Finset.card_le_card hsub).trans_eq (Finset.card_singleton 1)
  | insert q P hq ih =>
    have hq2 : 2 ≤ q := hP q (Finset.mem_insert_self q P)
    have ih' := ih (fun p hp => hP p (Finset.mem_insert_of_mem hp))
    rw [Finset.card_insert_of_notMem hq, pow_succ']
    let S_P := (Finset.Icc 1 N).filter (fun m => m.primeFactors ⊆ P)
    let S_qP := (Finset.Icc 1 N).filter (fun n => n.primeFactors ⊆ insert q P)
    let pair (n : ℕ) := (n.factorization q, n / q ^ (n.factorization q))
    have hinto : ∀ n ∈ S_qP, pair n ∈ Finset.range (Nat.log 2 N + 1) ×ˢ S_P := by
      intro n hn
      obtain ⟨hn_Icc, hn_pf⟩ := Finset.mem_filter.mp hn
      obtain ⟨hn1, hnN⟩ := Finset.mem_Icc.mp hn_Icc
      let k := n.factorization q
      let m := n / q ^ k
      have hdvd : q ^ k ∣ n := Nat.ordProj_dvd n q
      have hmul : q ^ k * m = n := Nat.mul_div_cancel' hdvd
      have hk_le : k ≤ Nat.log 2 N := by
        have h1 : 2 ^ k ≤ N := (Nat.pow_le_pow_left hq2 k).trans ((Nat.le_of_dvd (by omega) hdvd).trans hnN)
        exact Nat.le_log_of_pow_le (by decide) h1
      have hm_pos : 1 ≤ m :=
        Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) (pow_pos (by omega : 0 < q) k)
      have hm_le : m ≤ N := (Nat.div_le_self n (q ^ k)).trans hnN
      have hm_pf : m.primeFactors ⊆ P := by
        intro p hp
        have hpp := Nat.prime_of_mem_primeFactors hp
        have hpm : p ∣ m := Nat.dvd_of_mem_primeFactors hp
        have hpn : p ∣ n := hpm.trans ((dvd_mul_left m (q ^ k)).trans hmul.dvd)
        have hp_in := hn_pf (Nat.mem_primeFactors.mpr ⟨hpp, hpn, by omega⟩)
        rcases Finset.mem_insert.mp hp_in with rfl | hpP
        · have hq_prime : p.Prime := hpp
          have hpow : p ^ (k + 1) ∣ n := by rw [pow_succ, ← hmul]; exact mul_dvd_mul_left (p ^ k) hpm
          have hle := (hq_prime.pow_dvd_iff_le_factorization (by omega)).mp hpow
          omega
        · exact hpP
      exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hk_le),
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm_pos, hm_le⟩, hm_pf⟩⟩
    have hinj : Set.InjOn pair (S_qP : Set ℕ) := by
      intro a ha b hb hab
      have ha1 : 1 ≤ a := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).1).1
      have hb1 : 1 ≤ b := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).1).1
      have hk : a.factorization q = b.factorization q := congrArg Prod.fst hab
      have hm : a / q ^ (a.factorization q) = b / q ^ (b.factorization q) := congrArg Prod.snd hab
      have ea : q ^ (a.factorization q) * (a / q ^ (a.factorization q)) = a :=
        Nat.mul_div_cancel' (Nat.ordProj_dvd a q)
      have eb : q ^ (b.factorization q) * (b / q ^ (b.factorization q)) = b :=
        Nat.mul_div_cancel' (Nat.ordProj_dvd b q)
      rw [hk] at hm
      calc a = q ^ (a.factorization q) * (a / q ^ (a.factorization q)) := ea.symm
        _ = q ^ (b.factorization q) * (b / q ^ (b.factorization q)) := by rw [hk, hm]
        _ = b := eb
    calc S_qP.card
        ≤ (Finset.range (Nat.log 2 N + 1) ×ˢ S_P).card :=
          Finset.card_le_card_of_injOn pair hinto hinj
      _ = (Nat.log 2 N + 1) * S_P.card := by rw [Finset.card_product, Finset.card_range]
      _ ≤ (Nat.log 2 N + 1) * (Nat.log 2 N + 1) ^ P.card := Nat.mul_le_mul_left _ ih'

private lemma subinterval_bound {C T : ℝ} {K Y : ℕ} {P_kill : Finset ℕ} {δ : ℝ}
    (hC : 0 < C) (hT100 : 100 ≤ T) (hK8 : 8 ≤ K) (hKY : K < Y)
    (hP_def : P_kill = (Nat.primesLE Y).filter (K < ·))
    (hP_ne : P_kill.Nonempty)
    (hδ_eq : δ = ∏ p ∈ P_kill, ((p : ℝ) - 2) / ((p : ℝ) - 1))
    (hδ_hi : δ ≤ 64 * C ^ 3 / T)
    (M₀ : ℕ) (hM₀ : 0 < M₀) :
    ∃ Z_sub : ℕ, ∀ z R c w : ℕ,
      let q := primorial z
      let Q_kill := ∏ p ∈ P_kill, p
      let L := Real.log ((R * q : ℕ) : ℝ)
      let W := (q.totient : ℝ) / q * Real.log (R : ℝ)
      let S := (Finset.Ico c (c + w)).filter (fun b => b.Coprime q)
      Z_sub ≤ z → 48 ≤ z → K ≤ z → Y ≤ z → z ≤ R →
      (z : ℝ) / C ≤ Real.log (R : ℝ) → L ≤ C * z →
      c < q → (q / Q_kill) ∣ c → (∀ p ∈ P_kill, ¬ p ∣ c) →
      w ≤ K * z → w ≤ z ^ 2 → (w : ℝ) ≤ (T / 2) * L → (T / 2) * L - 1 < (w : ℝ) →
      ∀ a : ℕ,
        ((S.filter (fun b => a ≤ b ∧ b < a + ⌈(T / (M₀ : ℝ)) * L⌉₊)).card : ℝ) * (M₀ : ℝ) ≤
          (1 + 6400 * C ^ 5 * Real.exp 13) * W := by
  let Q_kill := ∏ p ∈ P_kill, p
  let c₀ : ℝ := T / (4 * (M₀ : ℝ) * C)
  have hc₀_pos : 0 < c₀ := by positivity
  let M₁ : ℕ := max 1 ⌈16 * (Q_kill : ℝ) ^ 8 / c₀⌉₊
  let ε_sm : ℝ := 1 / ((4 : ℝ) ^ Y * (M₀ : ℝ) * C * Real.exp 8)
  have hε_sm_pos : 0 < ε_sm := by positivity
  have h_sm_o := (Real.isLittleO_pow_log_id_atTop (n := Y + 1)).bound hε_sm_pos
  obtain ⟨X_sm, hX_sm⟩ := eventually_atTop.mp h_sm_o
  let Z_sub := max (max ⌈3 / c₀⌉₊ ⌈((M₁ : ℝ) * (Q_kill : ℝ) ^ 2) ^ 4 / c₀⌉₊) (max 1 ⌈X_sm⌉₊)
  refine ⟨Z_sub, fun z R c w hZ hz48 hKz hYz hzR hlogR hL_le hc_lt hc_rest_dvd hc_kill hw_Kz hw_z2 hw_real hw_lt a => ?_⟩
  set q := primorial z
  set L := Real.log ((R * q : ℕ) : ℝ)
  set W := (q.totient : ℝ) / q * Real.log (R : ℝ)
  set S := (Finset.Ico c (c + w)).filter (fun b => b.Coprime q)
  have hP_prop : ∀ p ∈ P_kill, p.Prime ∧ K < p ∧ p ≤ Y := by
    intro p hp
    rw [hP_def, Finset.mem_filter, Nat.mem_primesLE] at hp
    exact ⟨hp.1.2, hp.2, hp.1.1⟩
  have hP_sub : P_kill ⊆ z.primesLE := fun p hp =>
    Nat.mem_primesLE.mpr ⟨(hP_prop p hp).2.2.trans hYz, (hP_prop p hp).1⟩
  have hQ_kill_pos : 0 < Q_kill := Finset.prod_pos fun p hp => (hP_prop p hp).1.pos
  have hq : 0 < q := primorial_pos z
  have hR2 : 2 ≤ R := by omega
  have hL_ge : Real.log (R : ℝ) ≤ L :=
    Real.log_le_log (by exact_mod_cast (by omega : 0 < R)) (by exact_mod_cast Nat.le_mul_of_pos_right R hq)
  have hzpos : (0 : ℝ) < z := by exact_mod_cast (by omega : 0 < z)
  have hC1 : 1 ≤ C := by
    have h1 : (z : ℝ) / C ≤ C * z := hlogR.trans (hL_ge.trans hL_le)
    have h2 : 1 ≤ C ^ 2 := by
      have : (z : ℝ) ≤ C ^ 2 * z := by
        have := mul_le_mul_of_nonneg_left h1 hC.le
        have e : C * ((z : ℝ) / C) = z := by field_simp
        nlinarith
      nlinarith
    nlinarith
  have hL_zC : (z : ℝ) / C ≤ L := hlogR.trans hL_ge
  have hrest_eq : q / Q_kill = ∏ p ∈ z.primesLE \ P_kill, p := by
    have hprod := Finset.prod_sdiff hP_sub (f := id)
    change (∏ p ∈ z.primesLE \ P_kill, p) * Q_kill = q at hprod
    rw [mul_comm] at hprod
    exact (Nat.eq_div_of_mul_eq_right hQ_kill_pos.ne' hprod).symm
  have hc_rest : ∀ p ∈ z.primesLE \ P_kill, p ∣ c := fun p hp =>
    (hrest_eq ▸ Finset.dvd_prod_of_mem id hp).trans hc_rest_dvd
  have hS_sub : S ⊆ Finset.Ico c (c + w) := Finset.filter_subset _ _
  let h := ⌈(T / (M₀ : ℝ)) * L⌉₊
  obtain ⟨u, hcu, huw, hclip⟩ :=
    OMA.R_Erdos5_erdos_5_variants_hildebrand_maier_measure_R2_H1_R1.clipped_count_le_interior S c w h a hS_sub
  let start := u - c
  let len := min h w
  have hstart_len : start + len ≤ w := by dsimp [start, len]; omega
  let J_sub := (Finset.Ico start (start + len)).filter (fun j => (c + j).Coprime q)
  have hclip_J : (S.filter (fun b => u ≤ b ∧ b < u + len)).card ≤ J_sub.card := by
    apply Finset.card_le_card_of_injOn (fun b => b - c)
    · intro b hb
      obtain ⟨hbS, hbu, hbu_len⟩ := Finset.mem_filter.mp hb
      have hbc : c ≤ b := hcu.trans hbu
      have hbc_eq : c + (b - c) = b := Nat.add_sub_cancel' hbc
      dsimp only [start]
      refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩
      rw [hbc_eq]
      exact (Finset.mem_filter.mp hbS).2
    · intro b₁ hb₁ b₂ hb₂ heq
      have hb₁_c : c ≤ b₁ := hcu.trans (Finset.mem_filter.mp hb₁).2.1
      have hb₂_c : c ≤ b₂ := hcu.trans (Finset.mem_filter.mp hb₂).2.1
      dsimp at heq
      omega
  let J_smooth := J_sub.filter (fun j => j.primeFactors ⊆ P_kill)
  let J_sift := J_sub \ J_smooth
  have hJ_split : J_sub.card ≤ J_smooth.card + J_sift.card := by
    have hsub : J_sub ⊆ J_smooth ∪ J_sift := fun j hj => by
      by_cases hs : j ∈ J_smooth
      · exact Finset.mem_union_left _ hs
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hj, hs⟩)
    exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  -- Smooth bound
  have h0_nmem : 0 ∉ J_sub := by
    intro h0
    have hc_cop : c.Coprime q := by simpa using (Finset.mem_filter.mp h0).2
    have h2_mem : 2 ∈ z.primesLE \ P_kill := by
      refine Finset.mem_sdiff.mpr ⟨Nat.mem_primesLE.mpr ⟨by omega, Nat.prime_two⟩, ?_⟩
      intro h2K
      have := (hP_prop 2 h2K).2.1
      omega
    have h2c : 2 ∣ c := hc_rest 2 h2_mem
    have h2q : 2 ∣ q := Nat.prime_two.dvd_primorial_iff.mpr (by omega)
    exact Nat.Prime.not_dvd_one Nat.prime_two (hc_cop.gcd_eq_one ▸ Nat.dvd_gcd h2c h2q)
  have hsmooth_sub : J_smooth ⊆ (Finset.Icc 1 (K * z)).filter (fun j => j.primeFactors ⊆ P_kill) := by
    intro j hj
    obtain ⟨hj_sub, hj_pf⟩ := Finset.mem_filter.mp hj
    have hj0 : j ≠ 0 := fun h => h0_nmem (h ▸ hj_sub)
    have hj_lt : j < start + len := (Finset.mem_Ico.mp (Finset.mem_filter.mp hj_sub).1).2
    have hj_le : j ≤ K * z := hj_lt.le.trans (hstart_len.trans hw_Kz)
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hj_le⟩, hj_pf⟩
  have hsmooth_card : J_smooth.card ≤ (Nat.log 2 (K * z) + 1) ^ Y := by
    have h1 := (Finset.card_le_card hsmooth_sub).trans
      (smooth_card_le P_kill (fun p hp => (hP_prop p hp).1.two_le) (K * z))
    have hP_card : P_kill.card ≤ Y := by
      have hsub : P_kill ⊆ Finset.Icc 1 Y := fun p hp =>
        Finset.mem_Icc.mpr ⟨(hP_prop p hp).1.one_le, (hP_prop p hp).2.2⟩
      exact (Finset.card_le_card hsub).trans_eq (by simp)
    exact h1.trans (Nat.pow_le_pow_right (Nat.succ_pos _) hP_card)
  have hlogz_pos : 0 < Real.log (z : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < z))
  have hsmooth_W : (J_smooth.card : ℝ) * (M₀ : ℝ) ≤ W := by
    have h1 : (Nat.log 2 (K * z) + 1 : ℝ) ≤ 4 * Real.log (z : ℝ) := by
      have hpow : (2 : ℝ) ^ (Nat.log 2 (K * z)) ≤ ((K * z : ℕ) : ℝ) := by
        exact_mod_cast Nat.pow_log_le_self 2 (by positivity : K * z ≠ 0)
      have hlog_pow := Real.log_le_log (by positivity) hpow
      rw [Real.log_pow, Nat.cast_mul] at hlog_pow
      have hlog_Kz : Real.log ((K : ℝ) * z) ≤ 2 * Real.log (z : ℝ) := by
        have hKpos : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
        rw [Real.log_mul hKpos.ne' hzpos.ne']
        have : Real.log (K : ℝ) ≤ Real.log (z : ℝ) :=
          Real.log_le_log hKpos (by exact_mod_cast hKz)
        linarith only [this]
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hlog2_gt : (2 / 3 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
      have hlogz_gt1 : 1 ≤ Real.log (z : ℝ) := by
        rw [Real.le_log_iff_exp_le hzpos]
        have : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
        have hz3 : (3 : ℝ) ≤ (z : ℝ) := by exact_mod_cast (by omega : 3 ≤ z)
        linarith only [this, hz3]
      have h2 : (Nat.log 2 (K * z) : ℝ) * Real.log 2 ≤ 2 * Real.log (z : ℝ) := hlog_pow.trans hlog_Kz
      have h3 : (Nat.log 2 (K * z) : ℝ) * (2 / 3) ≤ (Nat.log 2 (K * z) : ℝ) * Real.log 2 :=
        mul_le_mul_of_nonneg_left hlog2_gt (Nat.cast_nonneg _)
      linarith
    have hX_ge : X_sm ≤ (z : ℝ) := by
      have : ⌈X_sm⌉₊ ≤ z := ((le_max_right 1 ⌈X_sm⌉₊).trans (le_max_right _ _)).trans hZ
      exact (Nat.le_ceil X_sm).trans (by exact_mod_cast this)
    have hsm_bound := hX_sm (z : ℝ) hX_ge
    simp only [id_eq, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hlogz_pos.le _),
      abs_of_nonneg hzpos.le] at hsm_bound
    have hpow_le : ((Nat.log 2 (K * z) + 1 : ℕ) : ℝ) ^ Y ≤ 4 ^ Y * Real.log (z : ℝ) ^ Y := by
      push_cast
      have := pow_le_pow_left₀ (by positivity : 0 ≤ (Nat.log 2 (K * z) : ℝ) + 1) h1 Y
      simpa [mul_pow] using this
    have hmul_log : (J_smooth.card : ℝ) * Real.log (z : ℝ) ≤
        4 ^ Y * Real.log (z : ℝ) ^ (Y + 1) := by
      calc (J_smooth.card : ℝ) * Real.log (z : ℝ)
          ≤ ((Nat.log 2 (K * z) + 1 : ℕ) : ℝ) ^ Y * Real.log (z : ℝ) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hsmooth_card) hlogz_pos.le
        _ ≤ (4 ^ Y * Real.log (z : ℝ) ^ Y) * Real.log (z : ℝ) :=
            mul_le_mul_of_nonneg_right hpow_le hlogz_pos.le
        _ = 4 ^ Y * Real.log (z : ℝ) ^ (Y + 1) := by rw [pow_succ]; ring
    have h4Y : (J_smooth.card : ℝ) * Real.log (z : ℝ) ≤ (z : ℝ) / ((M₀ : ℝ) * C * Real.exp 8) := by
      calc (J_smooth.card : ℝ) * Real.log (z : ℝ)
          ≤ 4 ^ Y * (ε_sm * (z : ℝ)) := by
            have h4Y_nn : 0 ≤ (4 : ℝ) ^ Y := by positivity
            exact hmul_log.trans (mul_le_mul_of_nonneg_left hsm_bound h4Y_nn)
        _ = (z : ℝ) / ((M₀ : ℝ) * C * Real.exp 8) := by
            dsimp [ε_sm]
            have hM₀_ne : (M₀ : ℝ) ≠ 0 := by positivity
            have h4_ne : (4 : ℝ) ^ Y ≠ 0 := by positivity
            field_simp [h4_ne, hM₀_ne, hC.ne']
    have hW_lo : Real.exp (-8) / Real.log (z : ℝ) * ((z : ℝ) / C) ≤ W := by
      dsimp [W]
      exact mul_le_mul (totient_primorial_div_ge (by omega)) hlogR (by positivity) (by positivity)
    calc (J_smooth.card : ℝ) * (M₀ : ℝ)
        ≤ ((z : ℝ) / ((M₀ : ℝ) * C * Real.exp 8) / Real.log (z : ℝ)) * (M₀ : ℝ) := by
          refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg M₀)
          rw [div_div, le_div_iff₀ (mul_pos (mul_pos (mul_pos (by exact_mod_cast hM₀) hC) (Real.exp_pos 8)) hlogz_pos)]
          have e : (J_smooth.card : ℝ) * (((M₀ : ℝ) * C * Real.exp 8) * Real.log (z : ℝ)) =
              ((J_smooth.card : ℝ) * Real.log (z : ℝ)) * ((M₀ : ℝ) * C * Real.exp 8) := by ring
          rw [e]
          have h1 := mul_le_mul_of_nonneg_right h4Y (by positivity : 0 ≤ (M₀ : ℝ) * C * Real.exp 8)
          have hne : (M₀ : ℝ) * C * Real.exp 8 ≠ 0 := by positivity
          rwa [div_mul_cancel₀ _ hne] at h1
      _ = Real.exp (-8) / Real.log (z : ℝ) * ((z : ℝ) / C) := by
          rw [Real.exp_neg]
          have hM₀_ne : (M₀ : ℝ) ≠ 0 := by positivity
          field_simp [hM₀_ne, hC.ne', hlogz_pos.ne']
      _ ≤ W := hW_lo
  -- Sifted bound
  have hcz3 : 3 ≤ c₀ * (z : ℝ) := by
    have : ⌈3 / c₀⌉₊ ≤ z := ((le_max_left _ _).trans (le_max_left _ _)).trans hZ
    have h1 : 3 / c₀ ≤ (z : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast this)
    linarith only [(div_le_iff₀ hc₀_pos).mp h1]
  have hlen_lo : c₀ * (z : ℝ) ≤ (len : ℝ) := by
    have hh_ge : c₀ * (z : ℝ) ≤ (h : ℝ) := by
      have hceil : (T / (M₀ : ℝ)) * L ≤ (h : ℝ) := Nat.le_ceil _
      have h1 : c₀ * (z : ℝ) ≤ (T / (M₀ : ℝ)) * L := by
        calc c₀ * (z : ℝ) = (T / (4 * (M₀ : ℝ))) * ((z : ℝ) / C) := by dsimp [c₀]; ring
          _ ≤ (T / (M₀ : ℝ)) * L := by
              refine mul_le_mul ?_ hL_zC (by positivity) (by positivity)
              apply div_le_div_of_nonneg_left (by linarith only [hT100]) (by exact_mod_cast hM₀)
              linarith only [show (0 : ℝ) ≤ M₀ by positivity]
      exact h1.trans hceil
    have hw_ge : c₀ * (z : ℝ) ≤ (w : ℝ) := by
      have hM1 : (1 : ℝ) ≤ (M₀ : ℝ) := by exact_mod_cast hM₀
      have h1 : 2 * (c₀ * (z : ℝ)) ≤ (T / 2) * L := by
        calc 2 * (c₀ * (z : ℝ)) = (T / (2 * (M₀ : ℝ))) * ((z : ℝ) / C) := by dsimp [c₀]; ring
          _ ≤ (T / 2) * L := by
              refine mul_le_mul ?_ hL_zC (by positivity) (by positivity)
              apply div_le_div_of_nonneg_left (by linarith only [hT100]) (by positivity)
              linarith only [hM1]
      linarith only [h1, hw_lt, hcz3]
    dsimp [len]
    rw [Nat.cast_min]
    exact le_min hh_ge hw_ge
  have hlen_hi : (len : ℝ) ≤ (11 / 10 : ℝ) * (T / (M₀ : ℝ)) * L := by
    have h1 : (len : ℝ) ≤ (h : ℝ) := by exact_mod_cast min_le_left h w
    have h2 : (h : ℝ) < (T / (M₀ : ℝ)) * L + 1 := Nat.ceil_lt_add_one (by positivity)
    have h3 : (10 : ℝ) ≤ (T / (M₀ : ℝ)) * L := by
      have : 4 * (c₀ * (z : ℝ)) ≤ (T / (M₀ : ℝ)) * L := by
        calc 4 * (c₀ * (z : ℝ)) = (T / (M₀ : ℝ)) * ((z : ℝ) / C) := by dsimp [c₀]; ring
          _ ≤ (T / (M₀ : ℝ)) * L := mul_le_mul_of_nonneg_left hL_zC (by positivity)
      linarith only [hcz3, this]
    linarith only [h1, h2, h3]
  let Q := Nat.nthRoot 4 len
  have hlen_ge3 : 3 ≤ len := by
    have : (3 : ℝ) ≤ (len : ℝ) := hcz3.trans hlen_lo
    exact_mod_cast this
  have hQ1 : 1 ≤ Q := (Nat.le_nthRoot_iff (by decide : (4 : ℕ) ≠ 0)).2 (by simpa using (show 1 ≤ len by omega))
  have hQ4 : Q ^ 4 ≤ len := Nat.pow_nthRoot_le (.inl (by decide : (4 : ℕ) ≠ 0))
  have hQ_lt : len < (Q + 1) ^ 4 := Nat.lt_pow_nthRoot_add_one (by decide : (4 : ℕ) ≠ 0) len
  have hQz : Q ≤ z := by
    have h1 : Q ^ 4 ≤ z ^ 2 := hQ4.trans ((min_le_right h w).trans hw_z2)
    by_contra! hgt
    have h2 : z + 1 ≤ Q := hgt
    have h3 : z ^ 2 < Q ^ 2 := Nat.pow_lt_pow_left hgt (by decide)
    have h4 : Q ^ 2 ≤ Q ^ 4 := Nat.pow_le_pow_right hQ1 (by decide)
    omega
  let B := Q / Q_kill / Q_kill
  have hM₁_le_B : M₁ ≤ B := by
    have hlen_M1 : ((M₁ * Q_kill ^ 2) ^ 4 : ℝ) ≤ (len : ℝ) := by
      have hz_M1 : ⌈((M₁ : ℝ) * (Q_kill : ℝ) ^ 2) ^ 4 / c₀⌉₊ ≤ z :=
        ((le_max_right _ _).trans (le_max_left _ _)).trans hZ
      have h1 : ((M₁ : ℝ) * (Q_kill : ℝ) ^ 2) ^ 4 / c₀ ≤ (z : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast hz_M1)
      have h2 : ((M₁ : ℝ) * (Q_kill : ℝ) ^ 2) ^ 4 ≤ c₀ * (z : ℝ) := by
        linarith only [(div_le_iff₀ hc₀_pos).mp h1]
      have h3 := h2.trans hlen_lo
      exact_mod_cast h3
    have hlen_M1_nat : (M₁ * Q_kill ^ 2) ^ 4 ≤ len := by exact_mod_cast hlen_M1
    by_contra! hB_lt
    have hB_le : B + 1 ≤ M₁ := hB_lt
    have hQ_ub : Q + 1 ≤ (B + 1) * Q_kill ^ 2 := by
      let X := Q / Q_kill
      have hq1 : Q < (X + 1) * Q_kill := by
        rw [Nat.add_mul, one_mul]
        exact Nat.lt_div_mul_add hQ_kill_pos
      have hx1 : X < (B + 1) * Q_kill := by
        rw [Nat.add_mul, one_mul]
        exact Nat.lt_div_mul_add hQ_kill_pos
      have hx2 : X + 1 ≤ (B + 1) * Q_kill := hx1
      have hq2 : Q < (B + 1) * Q_kill ^ 2 := by
        calc Q < (X + 1) * Q_kill := hq1
          _ ≤ ((B + 1) * Q_kill) * Q_kill := Nat.mul_le_mul_right Q_kill hx2
          _ = (B + 1) * Q_kill ^ 2 := by ring
      omega
    have h4 : (Q + 1) ^ 4 ≤ (M₁ * Q_kill ^ 2) ^ 4 :=
      Nat.pow_le_pow_left (hQ_ub.trans (Nat.mul_le_mul_right _ hB_le)) 4
    omega
  have hB1 : 1 ≤ B := (le_max_left _ _).trans hM₁_le_B
  have hlogB_ge : (1 / 5 : ℝ) * Real.log (z : ℝ) ≤ Real.log (B : ℝ) := by
    have hQ_ub : Q + 1 ≤ 2 * B * Q_kill ^ 2 := by
      let X := Q / Q_kill
      have hq1 : Q < (X + 1) * Q_kill := by
        rw [Nat.add_mul, one_mul]
        exact Nat.lt_div_mul_add hQ_kill_pos
      have hx1 : X < (B + 1) * Q_kill := by
        rw [Nat.add_mul, one_mul]
        exact Nat.lt_div_mul_add hQ_kill_pos
      have hB2 : B + 1 ≤ 2 * B := by omega
      have hq2 : Q < (2 * B * Q_kill) * Q_kill := by
        calc Q < (X + 1) * Q_kill := hq1
          _ ≤ ((B + 1) * Q_kill) * Q_kill := Nat.mul_le_mul_right Q_kill hx1
          _ ≤ ((2 * B) * Q_kill) * Q_kill := Nat.mul_le_mul_right Q_kill (Nat.mul_le_mul_right Q_kill hB2)
      rw [mul_assoc, ← pow_two] at hq2
      omega
    have hlen_lt_B : (len : ℝ) < 16 * (Q_kill : ℝ) ^ 8 * (B : ℝ) ^ 4 := by
      have h1 : len < (2 * B * Q_kill ^ 2) ^ 4 := hQ_lt.trans_le (Nat.pow_le_pow_left hQ_ub 4)
      have h2 : (len : ℝ) < ((2 * B * Q_kill ^ 2 : ℕ) : ℝ) ^ 4 := by exact_mod_cast h1
      push_cast at h2
      linarith only [h2, show ((2 : ℝ) * B * Q_kill ^ 2) ^ 4 = 16 * (Q_kill : ℝ) ^ 8 * (B : ℝ) ^ 4 by ring]
    have hc₀B : 16 * (Q_kill : ℝ) ^ 8 ≤ c₀ * (B : ℝ) := by
      have h1 : 16 * (Q_kill : ℝ) ^ 8 / c₀ ≤ (M₁ : ℝ) := by
        have hm1 : ⌈16 * (Q_kill : ℝ) ^ 8 / c₀⌉₊ ≤ M₁ := le_max_right 1 _
        have hm2 : (⌈16 * (Q_kill : ℝ) ^ 8 / c₀⌉₊ : ℝ) ≤ (M₁ : ℝ) := by exact_mod_cast hm1
        exact (Nat.le_ceil _).trans hm2
      have h2 : 16 * (Q_kill : ℝ) ^ 8 ≤ c₀ * (M₁ : ℝ) := by
        linarith only [(div_le_iff₀ hc₀_pos).mp h1]
      have h3 : (M₁ : ℝ) ≤ (B : ℝ) := by exact_mod_cast hM₁_le_B
      exact h2.trans (mul_le_mul_of_nonneg_left h3 hc₀_pos.le)
    have hz_le_B5 : (z : ℝ) ≤ (B : ℝ) ^ 5 := by
      have h1 : c₀ * (z : ℝ) * (B : ℝ) < (16 * (Q_kill : ℝ) ^ 8 * (B : ℝ) ^ 4) * (B : ℝ) := by
        have hBpos : (0 : ℝ) < B := by exact_mod_cast hB1
        exact mul_lt_mul_of_pos_right (hlen_lo.trans_lt hlen_lt_B) hBpos
      have h2 : 16 * (Q_kill : ℝ) ^ 8 * (z : ℝ) ≤ c₀ * (B : ℝ) * (z : ℝ) :=
        mul_le_mul_of_nonneg_right hc₀B hzpos.le
      have h3 : 16 * (Q_kill : ℝ) ^ 8 * (z : ℝ) ≤ 16 * (Q_kill : ℝ) ^ 8 * (B : ℝ) ^ 5 := by
        linarith only [h1, h2,
          show (16 * (Q_kill : ℝ) ^ 8 * (B : ℝ) ^ 4) * (B : ℝ) = 16 * (Q_kill : ℝ) ^ 8 * (B : ℝ) ^ 5 by ring,
          show c₀ * (z : ℝ) * (B : ℝ) = c₀ * (B : ℝ) * (z : ℝ) by ring]
      have hpos16 : (0 : ℝ) < 16 * (Q_kill : ℝ) ^ 8 := by positivity
      exact le_of_mul_le_mul_left h3 hpos16
    have hlog := Real.log_le_log hzpos hz_le_B5
    rw [Real.log_pow, Nat.cast_ofNat] at hlog
    linarith only [hlog]
  let P_sift := (Finset.range len).filter (fun i => start + i ∈ J_sift)
  have hP_sift_card : J_sift.card ≤ P_sift.card := by
    apply Finset.card_le_card_of_injOn (fun j => j - start)
    · intro j hj
      have hj_sub := (Finset.mem_sdiff.mp hj).1
      have hj_Ico := Finset.mem_Ico.mp (Finset.mem_filter.mp hj_sub).1
      have he : start + (j - start) = j := Nat.add_sub_cancel' hj_Ico.1
      dsimp only [start]
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by rwa [he]⟩
    · intro j₁ hj₁ j₂ hj₂ heq
      have h1 := (Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_coe.mp hj₁)).1).1).1
      have h2 := (Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_coe.mp hj₂)).1).1).1
      dsimp at heq
      omega
  have hsifted : ∀ i ∈ P_sift, ∀ p : ℕ, p.Prime → p ≤ Q → (start + i) % p ∉ bad c p := by
    intro i hi p hpp hpQ hbad
    have hj_sift : start + i ∈ J_sift := (Finset.mem_filter.mp hi).2
    obtain ⟨hj_sub, hj_nsmooth⟩ := Finset.mem_sdiff.mp hj_sift
    have hj_cop : (c + (start + i)).Coprime q := (Finset.mem_filter.mp hj_sub).2
    have hpz : p ≤ z := hpQ.trans hQz
    have hpq : p ∣ q := hpp.dvd_primorial_iff.mpr hpz
    have hnd_cj : ¬ p ∣ c + (start + i) := fun hd =>
      hpp.not_dvd_one (hj_cop.gcd_eq_one ▸ Nat.dvd_gcd hd hpq)
    have hnd_j : ¬ p ∣ start + i := by
      by_cases hpK : p ∈ P_kill
      · intro hpj
        let j := start + i
        change p ∣ j at hpj
        have hj_lt_w : j < K * z := ((Finset.mem_Ico.mp (Finset.mem_filter.mp hj_sub).1).2).trans_le
          (hstart_len.trans hw_Kz)
        have hKp : K < p := (hP_prop p hpK).2.1
        have hjp_lt : j / p < z := by
          have h1 : p * (j / p) = j := Nat.mul_div_cancel' hpj
          have h2 : p * (j / p) < p * z := by
            calc p * (j / p) = j := h1
              _ < K * z := hj_lt_w
              _ ≤ p * z := Nat.mul_le_mul_right z hKp.le
          exact Nat.lt_of_mul_lt_mul_left h2
        have hj_pos : 0 < j := by
          by_contra! hj0
          have : j = 0 := by omega
          exact h0_nmem (this ▸ hj_sub)
        have hjp_pos : 0 < j / p := Nat.div_pos (Nat.le_of_dvd hj_pos hpj) hpp.pos
        have hj_pf_sub : j.primeFactors ⊆ P_kill := by
          intro r hr
          have hrp := Nat.prime_of_mem_primeFactors hr
          have hrj : r ∣ j := Nat.dvd_of_mem_primeFactors hr
          rw [← Nat.mul_div_cancel' hpj] at hrj
          rcases (hrp.dvd_mul.mp hrj) with hr_p | hr_jp
          · rwa [(Nat.prime_dvd_prime_iff_eq hrp hpp).mp hr_p]
          · have hrz : r ≤ z := (Nat.le_of_dvd hjp_pos hr_jp).trans hjp_lt.le
            by_contra hrK
            have hrmem : r ∈ z.primesLE \ P_kill :=
              Finset.mem_sdiff.mpr ⟨Nat.mem_primesLE.mpr ⟨hrz, hrp⟩, hrK⟩
            have hrc : r ∣ c := hc_rest r hrmem
            have hrcj : r ∣ c + j := dvd_add hrc (Nat.dvd_of_mem_primeFactors hr)
            have hrq : r ∣ q := hrp.dvd_primorial_iff.mpr hrz
            exact hrp.not_dvd_one (hj_cop.gcd_eq_one ▸ Nat.dvd_gcd hrcj hrq)
        exact hj_nsmooth (Finset.mem_filter.mpr ⟨hj_sub, hj_pf_sub⟩)
      · have hpmem : p ∈ z.primesLE \ P_kill :=
          Finset.mem_sdiff.mpr ⟨Nat.mem_primesLE.mpr ⟨hpz, hpp⟩, hpK⟩
        have hpc : p ∣ c := hc_rest p hpmem
        intro hpj
        exact hnd_cj (dvd_add hpc hpj)
    rw [bad, Finset.mem_filter] at hbad
    rcases hbad.2 with h1 | h2
    · exact hnd_j ((Nat.ModEq.dvd_iff (Nat.mod_modEq (start + i) p) dvd_rfl).mp h1)
    · have hmod : c + (start + i) % p ≡ c + (start + i) [MOD p] :=
        (Nat.mod_modEq (start + i) p).add_left c
      exact hnd_cj ((Nat.ModEq.dvd_iff hmod dvd_rfl).mp h2)
  have hsift_ineq := sifted_interval_card_le hQ1 hQ4 P_sift (Finset.filter_subset _ _) hsifted
  have hmass_ge := mass_lower_bound hK8 hKY hQz hP_def hP_ne hδ_eq hc_rest hc_kill hB1
  have hmass_lo : (1 / 20 : ℝ) * δ⁻¹ * Real.log (z : ℝ) ≤ mass c Q := by
    have hδ_pos : 0 < δ := by
      rw [hδ_eq]
      refine Finset.prod_pos fun p hp => ?_
      have hp9 : (9 : ℝ) ≤ p := by exact_mod_cast (show 9 ≤ p by have := (hP_prop p hp).2.1; omega)
      exact div_pos (by linarith) (by linarith)
    calc (1 / 20 : ℝ) * δ⁻¹ * Real.log (z : ℝ)
        = (1 / 4 : ℝ) * δ⁻¹ * ((1 / 5 : ℝ) * Real.log (z : ℝ)) := by ring
      _ ≤ (1 / 4 : ℝ) * δ⁻¹ * Real.log (B : ℝ) :=
          mul_le_mul_of_nonneg_left hlogB_ge (by positivity)
      _ ≤ mass c Q := hmass_ge
  have hδ_pos : 0 < δ := by
    rw [hδ_eq]
    refine Finset.prod_pos fun p hp => ?_
    have hp9 : (9 : ℝ) ≤ p := by exact_mod_cast (show 9 ≤ p by have := (hP_prop p hp).2.1; omega)
    exact div_pos (by linarith) (by linarith)
  have hJ_sift_bound : (J_sift.card : ℝ) * (M₀ : ℝ) ≤ 6400 * C ^ 5 * Real.exp 13 * W := by
    have h1 : (J_sift.card : ℝ) * ((1 / 20 : ℝ) * δ⁻¹ * Real.log (z : ℝ)) ≤ 2 * (len : ℝ) := by
      calc (J_sift.card : ℝ) * ((1 / 20 : ℝ) * δ⁻¹ * Real.log (z : ℝ))
          ≤ (P_sift.card : ℝ) * ((1 / 20 : ℝ) * δ⁻¹ * Real.log (z : ℝ)) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hP_sift_card) (by positivity)
        _ ≤ (P_sift.card : ℝ) * mass c Q :=
            mul_le_mul_of_nonneg_left hmass_lo (Nat.cast_nonneg _)
        _ ≤ 2 * (len : ℝ) := hsift_ineq
    have h2 : (J_sift.card : ℝ) ≤ 40 * δ * (len : ℝ) / Real.log (z : ℝ) := by
      rw [le_div_iff₀ hlogz_pos]
      have hmul := mul_le_mul_of_nonneg_right h1 hδ_pos.le
      have e1 : (J_sift.card : ℝ) * ((1 / 20 : ℝ) * δ⁻¹ * Real.log (z : ℝ)) * δ =
          (1 / 20 : ℝ) * ((J_sift.card : ℝ) * Real.log (z : ℝ)) := by
        field_simp [hδ_pos.ne']
      rw [e1] at hmul
      linarith only [hmul]
    have h3 : (J_sift.card : ℝ) * (M₀ : ℝ) ≤
        40 * (64 * C ^ 3 / T) * ((11 / 10 : ℝ) * (T / (M₀ : ℝ)) * L) / Real.log (z : ℝ) * (M₀ : ℝ) := by
      have hM₀_nn : (0 : ℝ) ≤ M₀ := Nat.cast_nonneg M₀
      refine mul_le_mul_of_nonneg_right (h2.trans ?_) hM₀_nn
      apply div_le_div_of_nonneg_right _ hlogz_pos.le
      exact mul_le_mul (mul_le_mul_of_nonneg_left hδ_hi (by norm_num)) hlen_hi
        (Nat.cast_nonneg _) (by positivity)
    have h4 : 40 * (64 * C ^ 3 / T) * ((11 / 10 : ℝ) * (T / (M₀ : ℝ)) * L) /
        Real.log (z : ℝ) * (M₀ : ℝ) = 2816 * C ^ 3 * L / Real.log (z : ℝ) := by
      have hT_ne : T ≠ 0 := by linarith only [hT100]
      have hM₀_ne : (M₀ : ℝ) ≠ 0 := by positivity
      field_simp [hT_ne, hM₀_ne, hlogz_pos.ne']
      ring
    rw [h4] at h3
    have hL_C2R : L ≤ C ^ 2 * Real.log (R : ℝ) := by
      have hz_CR : (z : ℝ) ≤ C * Real.log (R : ℝ) := by linarith only [(div_le_iff₀ hC).mp hlogR]
      calc L ≤ C * (z : ℝ) := hL_le
        _ ≤ C * (C * Real.log (R : ℝ)) := mul_le_mul_of_nonneg_left hz_CR hC.le
        _ = C ^ 2 * Real.log (R : ℝ) := by ring
    have hlog_inv : 1 / Real.log (z : ℝ) ≤ Real.exp 8 * ((q.totient : ℝ) / q) := by
      have hge := totient_primorial_div_ge (by omega : 2 ≤ z)
      rw [Real.exp_neg] at hge
      have hmul := mul_le_mul_of_nonneg_left hge (Real.exp_pos 8).le
      have e : Real.exp 8 * ((Real.exp 8)⁻¹ / Real.log (z : ℝ)) = 1 / Real.log (z : ℝ) := by
        field_simp [(Real.exp_pos 8).ne']
      linarith only [hmul, e]
    have h5 : 2816 * C ^ 3 * L / Real.log (z : ℝ) ≤ 2816 * C ^ 5 * Real.exp 8 * W := by
      have hR_nn : 0 ≤ Real.log (R : ℝ) := Real.log_natCast_nonneg R
      calc 2816 * C ^ 3 * L / Real.log (z : ℝ)
          ≤ 2816 * C ^ 3 * (C ^ 2 * Real.log (R : ℝ)) * (1 / Real.log (z : ℝ)) := by
            rw [mul_one_div]
            exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hL_C2R (by positivity))
              hlogz_pos.le
        _ ≤ 2816 * C ^ 3 * (C ^ 2 * Real.log (R : ℝ)) * (Real.exp 8 * ((q.totient : ℝ) / q)) :=
            mul_le_mul_of_nonneg_left hlog_inv (by positivity)
        _ = 2816 * C ^ 5 * Real.exp 8 * W := by dsimp [W]; ring
    have h6 : 2816 * C ^ 5 * Real.exp 8 * W ≤ 6400 * C ^ 5 * Real.exp 13 * W := by
      have hW_nn : 0 ≤ W := by
        dsimp [W]
        exact mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Real.log_natCast_nonneg _)
      have hexp8_13 : Real.exp 8 ≤ Real.exp 13 := Real.exp_le_exp.mpr (by norm_num)
      have hC5_nn : 0 ≤ C ^ 5 := by positivity
      have hCW_nn : 0 ≤ C ^ 5 * W := mul_nonneg hC5_nn hW_nn
      have h1 : 2816 * Real.exp 8 ≤ 6400 * Real.exp 13 := by linarith only [hexp8_13, Real.exp_pos 8]
      have h2 := mul_le_mul_of_nonneg_right h1 hCW_nn
      linarith only [h2, show (2816 * Real.exp 8) * (C ^ 5 * W) = 2816 * C ^ 5 * Real.exp 8 * W by ring,
        show (6400 * Real.exp 13) * (C ^ 5 * W) = 6400 * C ^ 5 * Real.exp 13 * W by ring]
    exact h3.trans (h5.trans h6)
  have hM₀_nn : (0 : ℝ) ≤ M₀ := Nat.cast_nonneg M₀
  have hfinal : ((S.filter (fun b => a ≤ b ∧ b < a + h)).card : ℝ) * (M₀ : ℝ) ≤
      ((J_smooth.card : ℝ) * (M₀ : ℝ)) + ((J_sift.card : ℝ) * (M₀ : ℝ)) := by
    have hcard : (S.filter (fun b => a ≤ b ∧ b < a + h)).card ≤ J_smooth.card + J_sift.card :=
      hclip.trans (hclip_J.trans hJ_split)
    have hcardR : ((S.filter (fun b => a ≤ b ∧ b < a + h)).card : ℝ) ≤
        (J_smooth.card : ℝ) + (J_sift.card : ℝ) := by exact_mod_cast hcard
    have h1 := mul_le_mul_of_nonneg_right hcardR hM₀_nn
    linarith only [h1]
  linarith only [hsmooth_W, hJ_sift_bound, hfinal,
    show (1 + 6400 * C ^ 5 * Real.exp 13) * W = W + 6400 * C ^ 5 * Real.exp 13 * W by ring]

end OMA.P_Erdos5_R2_H1_R1_H2

theorem OMA.solution :
    OMA.R_Erdos5_erdos_5_variants_hildebrand_maier_measure_R2_H1_R1.H2 := by
  classical
  open Filter Real in
  intro C hC
  refine ⟨1 + 6400 * C ^ 5 * Real.exp 13, by positivity, ?_⟩
  rw [Filter.eventually_atTop]
  refine ⟨max 100 (max (100 * C) (128 * C ^ 3)), fun T hT => ?_⟩
  have hT100 : 100 ≤ T := (le_max_left _ _).trans hT
  have hTC : 100 * C ≤ T := ((le_max_left _ _).trans (le_max_right _ _)).trans hT
  let K := max 8 ⌈T * C / 2⌉₊
  have hK8 : 8 ≤ K := le_max_left _ _
  have hK_ge : T * C / 2 ≤ (K : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right 8 ⌈T * C / 2⌉₊))
  obtain ⟨Y, hKY, hP_ne, hδ_lo, hδ_hi⟩ := OMA.P_Erdos5_R2_H1_R1_H2.exists_kill_primes hC hT
  let P_kill := (Nat.primesLE Y).filter (K < ·)
  let δ := ∏ p ∈ P_kill, ((p : ℝ) - 2) / ((p : ℝ) - 1)
  obtain ⟨X_theta, hX_theta⟩ :=
    Filter.eventually_atTop.mp OMA.R_Erdos5_erdos_5_variants_hildebrand_maier_measure_R2_H1_R1.eventually_theta_ge_half
  obtain ⟨X_pi_lo, hX_pi_lo⟩ :=
    Filter.eventually_atTop.mp OMA.R_Erdos5_erdos_5_variants_hildebrand_maier_measure_R2_H1_R1.pi_lower
  have hlog4_lt2 : Real.log 4 < 2 := by
    have : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
    linarith [Real.log_two_lt_d9]
  obtain ⟨X_pi_hi, hX_pi_hi⟩ :=
    Filter.eventually_atTop.mp (Chebyshev.eventually_primeCounting_le (show 0 < 2 - Real.log 4 by linarith))
  obtain ⟨Z_one, hZ_one⟩ := OMA.P_Erdos5_R2_H1_R1_H2.subinterval_bound
    hC hT100 hK8 hKY rfl hP_ne rfl hδ_hi 1 Nat.one_pos
  intro M hM
  obtain ⟨Z_M, hZ_M⟩ := OMA.P_Erdos5_R2_H1_R1_H2.subinterval_bound
    hC hT100 hK8 hKY rfl hP_ne rfl hδ_hi M hM
  let Z_base := max (max 48 (max K Y))
    (max (Nat.ceil X_theta) (max (Nat.ceil X_pi_lo) (Nat.ceil X_pi_hi)))
  refine ⟨max Z_base (max Z_one Z_M), fun z R hZ hz2 hzR hlogR hL_le => ?_⟩
  have hZ_base : Z_base ≤ z := (le_max_left _ _).trans hZ
  have hZ_one_le : Z_one ≤ z := ((le_max_left _ _).trans (le_max_right _ _)).trans hZ
  have hZ_M_le : Z_M ≤ z := ((le_max_right _ _).trans (le_max_right _ _)).trans hZ
  have hz48 : 48 ≤ z := (le_max_left _ _).trans ((le_max_left _ _).trans hZ_base)
  have hKz : K ≤ z := ((le_max_left _ _).trans (le_max_right _ _)).trans ((le_max_left _ _).trans hZ_base)
  have hYz : Y ≤ z := ((le_max_right _ _).trans (le_max_right _ _)).trans ((le_max_left _ _).trans hZ_base)
  have htheta : (z : ℝ) / 2 ≤ Chebyshev.theta (z : ℝ) := by
    have : ⌈X_theta⌉₊ ≤ z := (le_max_left _ _).trans ((le_max_right _ _).trans hZ_base)
    exact hX_theta (z : ℝ) ((Nat.le_ceil _).trans (by exact_mod_cast this))
  have hpi_lo : ∀ x : ℝ, (z : ℝ) ≤ x → x / (2 * Real.log x) ≤ (Nat.primeCounting ⌊x⌋₊ : ℝ) := by
    intro x hx
    have : ⌈X_pi_lo⌉₊ ≤ z := ((le_max_left _ _).trans (le_max_right _ _)).trans ((le_max_right _ _).trans hZ_base)
    have hz_lo : X_pi_lo ≤ (z : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast this)
    exact hX_pi_lo x (hz_lo.trans hx)
  have hpi_hi : (Nat.primeCounting z : ℝ) ≤ 2 * (z : ℝ) / Real.log (z : ℝ) := by
    have : ⌈X_pi_hi⌉₊ ≤ z := ((le_max_right _ _).trans (le_max_right _ _)).trans ((le_max_right _ _).trans hZ_base)
    have h1 := hX_pi_hi (z : ℝ) ((Nat.le_ceil _).trans (by exact_mod_cast this))
    rw [Nat.floor_natCast] at h1
    have h2 : Real.log 4 + (2 - Real.log 4) = 2 := by ring
    rwa [h2] at h1
  have hq : 0 < primorial z := primorial_pos z
  have hL_ge : Real.log (R : ℝ) ≤ Real.log ((R * primorial z : ℕ) : ℝ) :=
    Real.log_le_log (by exact_mod_cast (by omega : 0 < R)) (by exact_mod_cast Nat.le_mul_of_pos_right R hq)
  have hC1 : 1 ≤ C := by
    have h1 : (z : ℝ) / C ≤ C * z := hlogR.trans (hL_ge.trans hL_le)
    have hzpos : (0 : ℝ) < z := by exact_mod_cast (by omega : 0 < z)
    have h2 : 1 ≤ C ^ 2 := by
      have := mul_le_mul_of_nonneg_left h1 hC.le
      have e : C * ((z : ℝ) / C) = z := by field_simp
      nlinarith
    nlinarith
  obtain ⟨c, hc_lt, hc_rest, hc_kill, hw_q, hw_z2, hw_Kz, hw_real, hw_lt, hcw, h2CW⟩ :=
    OMA.P_Erdos5_R2_H1_R1_H2.crt_shift_and_lower hC hC1 hTC hK8 hK_ge hKY rfl rfl hδ_lo
      hz48 hKz hYz hzR hlogR hL_le htheta hpi_lo hpi_hi
  refine ⟨c, ⌊(T / 2) * Real.log ((R * primorial z : ℕ) : ℝ)⌋₊,
    hw_q, hw_z2, hw_real, hcw, h2CW, ?_, ?_⟩
  · have h_one := hZ_one z R c ⌊(T / 2) * Real.log ((R * primorial z : ℕ) : ℝ)⌋₊
      hZ_one_le hz48 hKz hYz hzR hlogR hL_le hc_lt hc_rest hc_kill hw_Kz hw_z2 hw_real hw_lt c
    have hw_le_ceil : ⌊(T / 2) * Real.log ((R * primorial z : ℕ) : ℝ)⌋₊ ≤
        ⌈(T / ((1 : ℕ) : ℝ)) * Real.log ((R * primorial z : ℕ) : ℝ)⌉₊ := by
      have hL_nn : 0 ≤ Real.log ((R * primorial z : ℕ) : ℝ) := Real.log_natCast_nonneg _
      have h1 : ((⌊(T / 2) * Real.log ((R * primorial z : ℕ) : ℝ)⌋₊ : ℕ) : ℝ) ≤
          (T / ((1 : ℕ) : ℝ)) * Real.log ((R * primorial z : ℕ) : ℝ) := by
        rw [Nat.cast_one]
        calc ((⌊(T / 2) * Real.log ((R * primorial z : ℕ) : ℝ)⌋₊ : ℕ) : ℝ)
            ≤ (T / 2) * Real.log ((R * primorial z : ℕ) : ℝ) := hw_real
          _ ≤ (T / 1) * Real.log ((R * primorial z : ℕ) : ℝ) := by
              nlinarith
      exact_mod_cast h1.trans (Nat.le_ceil _)
    have hS_eq : ((Finset.Ico c (c + ⌊(T / 2) * Real.log ((R * primorial z : ℕ) : ℝ)⌋₊)).filter
        (fun a => a.Coprime (primorial z))).filter
        (fun b => c ≤ b ∧ b < c + ⌈(T / ((1 : ℕ) : ℝ)) * Real.log ((R * primorial z : ℕ) : ℝ)⌉₊) =
        (Finset.Ico c (c + ⌊(T / 2) * Real.log ((R * primorial z : ℕ) : ℝ)⌋₊)).filter
        (fun a => a.Coprime (primorial z)) := by
      ext b
      simp only [Finset.mem_filter, Finset.mem_Ico]
      omega
    rw [hS_eq, Nat.cast_one, mul_one] at h_one
    exact h_one
  · intro a
    exact hZ_M z R c ⌊(T / 2) * Real.log ((R * primorial z : ℕ) : ℝ)⌋₊
      hZ_M_le hz48 hKz hYz hzR hlogR hL_le hc_lt hc_rest hc_kill hw_Kz hw_z2 hw_real hw_lt a
