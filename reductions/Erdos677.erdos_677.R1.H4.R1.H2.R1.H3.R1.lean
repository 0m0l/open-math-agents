import OMAReductions.R_Erdos677_erdos_677_R1_H4_R1_H2_R1
import Mathlib

-- Reduction Erdos677.erdos_677.R1.H4.R1.H2.R1.H3.R1 (v3) of step Erdos677.erdos_677.R1.H4.R1.H2.R1.H3
-- Credit: Ethan Cheung (@Ethan-prog-netizen)
-- Target pin: FormalConjectures commit 9097e2f90e66d2f6244209cb1c07f7120d17ec53, Lean 4.33.1
-- Open Frontier < 200 kB child reduction targeting OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R1.H3
-- Reduces H3 directly to m < 2^220 via the sharpened elementary Selberg-sieve certificate (proving m >= 2^170).

namespace OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R1_H3_R1

open Finset Nat

-- =============================================================================
-- SECTION 1: ELEMENTARY LOG SERIES AND SHARPENED SELBERG UPPER-BOUND SIEVE
-- =============================================================================

private lemma mem_sqfSet {z r : ℕ} :
    r ∈ (open Classical in (Finset.Icc 1 z).filter Squarefree) ↔ 1 ≤ r ∧ r ≤ z ∧ Squarefree r := by
  classical
  simp [Finset.mem_filter, Finset.mem_Icc, and_assoc]

private lemma squarefree_pos_of_mem_sqfSet {z r : ℕ}
    (hr : r ∈ (open Classical in (Finset.Icc 1 z).filter Squarefree)) : 0 < r := by
  have h := (mem_sqfSet.mp hr).1
  omega

private lemma squarefree_mul_of_coprime {a b : ℕ} (ha : Squarefree a) (hb : Squarefree b)
    (hab : Nat.Coprime a b) : Squarefree (a * b) := by
  intro x hx
  rw [Nat.isUnit_iff]
  by_contra hx1
  obtain ⟨p, hp, hpx⟩ := Nat.exists_prime_and_dvd hx1
  have hpp : p * p ∣ a * b := dvd_trans (mul_dvd_mul hpx hpx) hx
  have hp_ab : p ∣ a * b := dvd_trans (dvd_mul_left p p) hpp
  rcases hp.dvd_mul.mp hp_ab with hpa | hpb
  · have hcop_pb : Nat.Coprime p b := by
      refine hp.coprime_iff_not_dvd.mpr fun hpb => ?_
      have hpd : p ∣ Nat.gcd a b := Nat.dvd_gcd hpa hpb
      rw [hab.gcd_eq_one] at hpd
      exact hp.not_dvd_one hpd
    have hcop_ppb : Nat.Coprime (p * p) b := hcop_pb.mul_left hcop_pb
    have hppa : p * p ∣ a := hcop_ppb.dvd_of_dvd_mul_right hpp
    exact hp.ne_one (Nat.isUnit_iff.mp (ha p hppa))
  · have hcop_pa : Nat.Coprime p a := by
      refine hp.coprime_iff_not_dvd.mpr fun hpa => ?_
      have hpd : p ∣ Nat.gcd a b := Nat.dvd_gcd hpa hpb
      rw [hab.gcd_eq_one] at hpd
      exact hp.not_dvd_one hpd
    have hcop_ppa : Nat.Coprime (p * p) a := hcop_pa.mul_left hcop_pa
    have hppb : p * p ∣ b := hcop_ppa.dvd_of_dvd_mul_left hpp
    exact hp.ne_one (Nat.isUnit_iff.mp (hb p hppb))

private lemma squarefree_of_dvd {a b : ℕ} (hb : Squarefree b) (hab : a ∣ b) : Squarefree a :=
  fun x hx => hb x (dvd_trans hx hab)

private lemma coprime_of_squarefree_mul {a b : ℕ} (hab : Squarefree (a * b)) : Nat.Coprime a b := by
  by_contra hnc
  have hg1 : Nat.gcd a b ≠ 1 := hnc
  obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hg1
  have hpa : p ∣ a := dvd_trans hpg (Nat.gcd_dvd_left a b)
  have hpb : p ∣ b := dvd_trans hpg (Nat.gcd_dvd_right a b)
  exact hp.ne_one (Nat.isUnit_iff.mp (hab p (mul_dvd_mul hpa hpb)))


private lemma mu_one :
    (open Classical in if Squarefree (1 : ℕ) then (-1 : ℤ) ^ (1 : ℕ).primeFactors.card else 0) = 1 := by
  classical
  simp [squarefree_one, Nat.primeFactors_one]

private lemma mu_prime {p : ℕ} (hp : p.Prime) :
    (open Classical in if Squarefree p then (-1 : ℤ) ^ p.primeFactors.card else 0) = -1 := by
  classical
  have hsq : Squarefree p := hp.squarefree
  simp [hsq, hp.primeFactors]

private lemma mu_sq_of_squarefree {n : ℕ} (hn : Squarefree n) :
    ((open Classical in if Squarefree n then (-1 : ℤ) ^ n.primeFactors.card else 0 : ℤ) : ℝ) ^ 2 = 1 := by
  classical
  have hmu : ((open Classical in if Squarefree n then (-1 : ℤ) ^ n.primeFactors.card else 0 : ℤ) : ℝ) =
      (-1 : ℝ) ^ n.primeFactors.card := by
    simp [hn]
  rw [hmu, ← pow_mul, mul_comm, pow_mul]
  norm_num

private lemma mu_mul_of_coprime {a b : ℕ} (ha : Squarefree a) (hb : Squarefree b)
    (hab : Nat.Coprime a b) :
    (open Classical in if Squarefree (a * b) then (-1 : ℤ) ^ (a * b).primeFactors.card else 0) =
      (open Classical in if Squarefree a then (-1 : ℤ) ^ a.primeFactors.card else 0) *
      (open Classical in if Squarefree b then (-1 : ℤ) ^ b.primeFactors.card else 0) := by
  classical
  have ha0 : a ≠ 0 := ha.ne_zero
  have hb0 : b ≠ 0 := hb.ne_zero
  have hsq : Squarefree (a * b) := squarefree_mul_of_coprime ha hb hab
  have hpf : (a * b).primeFactors = a.primeFactors ∪ b.primeFactors :=
    Nat.primeFactors_mul ha0 hb0
  have hdisj : Disjoint a.primeFactors b.primeFactors := by
    refine Finset.disjoint_left.mpr fun p hpa hpb => ?_
    have hp : p.Prime := Nat.prime_of_mem_primeFactors hpa
    have hd1 : p ∣ a := Nat.dvd_of_mem_primeFactors hpa
    have hd2 : p ∣ b := Nat.dvd_of_mem_primeFactors hpb
    have hdg : p ∣ Nat.gcd a b := Nat.dvd_gcd hd1 hd2
    rw [hab.gcd_eq_one] at hdg
    exact hp.not_dvd_one hdg
  simp only [ha, hb, hsq, ↓reduceIte, hpf, Finset.card_union_of_disjoint hdisj, pow_add]

private lemma divisors_eq_union_mul_prime {p m1 : ℕ} (hp : p.Prime) (hm1 : m1 ≠ 0)
    (hcop : Nat.Coprime p m1) :
    (p * m1).divisors = m1.divisors ∪ m1.divisors.image (fun d => p * d) := by
  ext d
  simp only [Nat.mem_divisors, Finset.mem_union, Finset.mem_image, mul_ne_zero_iff,
    hp.ne_zero, hm1, not_false_eq_true, and_true, ne_eq]
  constructor
  · intro hd
    by_cases hpd : p ∣ d
    · right
      obtain ⟨d1, rfl⟩ := hpd
      refine ⟨d1, ?_, rfl⟩
      exact (Nat.mul_dvd_mul_iff_left hp.pos).mp hd
    · left
      have hcop_pd : Nat.Coprime p d := hp.coprime_iff_not_dvd.mpr hpd
      exact hcop_pd.symm.dvd_of_dvd_mul_left hd
  · rintro (hd | ⟨d1, hd1, rfl⟩)
    · exact dvd_mul_of_dvd_right hd p
    · exact mul_dvd_mul_left p hd1

private lemma disjoint_divisors_mul_prime {p m1 : ℕ} (hp : p.Prime) (hcop : Nat.Coprime p m1) :
    Disjoint m1.divisors (m1.divisors.image (fun d => p * d)) := by
  refine Finset.disjoint_left.mpr fun d hd1 hd2 => ?_
  simp only [Finset.mem_image] at hd2
  obtain ⟨u, _, rfl⟩ := hd2
  have hd_m1 : p * u ∣ m1 := (Nat.mem_divisors.mp hd1).1
  have hpm1 : p ∣ m1 := dvd_trans (dvd_mul_right p u) hd_m1
  have hpg : p ∣ Nat.gcd p m1 := Nat.dvd_gcd dvd_rfl hpm1
  rw [hcop.gcd_eq_one] at hpg
  exact hp.not_dvd_one hpg


private lemma sum_divisors_mu {m : ℕ} (hm : Squarefree m) :
    ∑ d ∈ m.divisors,
      (open Classical in if Squarefree d then (-1 : ℤ) ^ d.primeFactors.card else 0) =
      if m = 1 then 1 else 0 := by
  let mu : ℕ → ℤ := fun n => open Classical in if Squarefree n then (-1 : ℤ) ^ n.primeFactors.card else 0
  change ∑ d ∈ m.divisors, mu d = if m = 1 then 1 else 0
  by_cases hm1 : m = 1
  · subst hm1
    have hmu1 : mu 1 = 1 := mu_one
    simp [hmu1]
  · simp only [hm1, ↓reduceIte]
    obtain ⟨p, hp, hpm⟩ := Nat.exists_prime_and_dvd hm1
    obtain ⟨m1, rfl⟩ := hpm
    have hm1_ne : m1 ≠ 0 := right_ne_zero_of_mul hm.ne_zero
    have hcop : Nat.Coprime p m1 := coprime_of_squarefree_mul hm
    have hsq1 : Squarefree m1 := squarefree_of_dvd hm (dvd_mul_left m1 p)
    rw [divisors_eq_union_mul_prime hp hm1_ne hcop]
    rw [Finset.sum_union (disjoint_divisors_mul_prime hp hcop)]
    rw [Finset.sum_image (fun x _ y _ hxy => Nat.eq_of_mul_eq_mul_left hp.pos hxy)]
    have hneg : ∑ d ∈ m1.divisors, mu (p * d) = - ∑ d ∈ m1.divisors, mu d := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun d hd => ?_
      have hd_m1 : d ∣ m1 := (Nat.mem_divisors.mp hd).1
      have hsqd : Squarefree d := squarefree_of_dvd hsq1 hd_m1
      have hcop_pd : Nat.Coprime p d := hcop.coprime_dvd_right hd_m1
      have hmul : mu (p * d) = mu p * mu d := mu_mul_of_coprime hp.squarefree hsqd hcop_pd
      have hmup : mu p = -1 := mu_prime hp
      rw [hmul, hmup]
      ring
    rw [hneg, add_neg_cancel]


private lemma geom_sum_inv_prime_le {p N : ℕ} (hp : p.Prime) :
    ∑ e ∈ Finset.Icc 1 N, (1 : ℝ) / ((p : ℝ) ^ e) ≤ 1 / ((p - 1 : ℕ) : ℝ) := by
  have hp_ge2 : 2 ≤ p := hp.two_le
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hp1_pos : (0 : ℝ) < ((p - 1 : ℕ) : ℝ) := by
    exact_mod_cast (show 0 < p - 1 by omega)
  have hp1_eq : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
    exact_mod_cast Nat.cast_sub (show 1 ≤ p by omega)
  rw [le_div_iff₀ hp1_pos]
  have htel : ∀ M : ℕ,
      (∑ e ∈ Finset.Icc 1 M, (1 : ℝ) / ((p : ℝ) ^ e)) * ((p : ℝ) - 1) =
        1 - 1 / ((p : ℝ) ^ M) := by
    intro M
    induction M with
    | zero => simp
    | succ M ih =>
      have hset : Finset.Icc 1 (M + 1) = insert (M + 1) (Finset.Icc 1 M) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnotmem : M + 1 ∉ Finset.Icc 1 M := by
        simp only [Finset.mem_Icc]
        omega
      rw [hset, Finset.sum_insert hnotmem, add_mul, ih]
      have hpM_ne : (p : ℝ) ^ M ≠ 0 := pow_ne_zero M (ne_of_gt hp_pos)
      rw [pow_succ]
      field_simp [hpM_ne, ne_of_gt hp_pos]
      ring
  rw [hp1_eq, htel N]
  have hnonneg : (0 : ℝ) ≤ 1 / ((p : ℝ) ^ N) := by positivity
  linarith

private lemma nat_mul_div_cancel_of_dvd {a b : ℕ} (h : a ∣ b) : a * (b / a) = b := by
  obtain ⟨k, rfl⟩ := h
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp
  · rw [Nat.mul_div_cancel_left k ha]

private lemma sum_same_rad_le_inv_totient (d N : ℕ) (hd : Squarefree d) :
    ∑ n ∈ (open Classical in (Finset.Icc 1 N).filter (fun n => ∀ p : ℕ, p.Prime → (p ∣ n ↔ p ∣ d))),
      (1 : ℝ) / (n : ℝ) ≤ (1 : ℝ) / (d.totient : ℝ) := by
  classical
  induction d using Nat.strong_induction_on with
  | h d ih =>
    by_cases hd1 : d = 1
    · subst hd1
      have hsub : (Finset.Icc 1 N).filter
          (fun n => ∀ p : ℕ, p.Prime → (p ∣ n ↔ p ∣ 1)) ⊆ {1} := by
        intro n hn
        simp only [Finset.mem_filter, Finset.mem_Icc] at hn
        rw [Finset.mem_singleton]
        by_contra hn1
        obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd hn1
        have hp1 : p ∣ 1 := (hn.2 p hp).mp hpn
        exact hp.not_dvd_one hp1
      calc
        ∑ n ∈ (Finset.Icc 1 N).filter (fun n => ∀ p : ℕ, p.Prime → (p ∣ n ↔ p ∣ 1)),
            (1 : ℝ) / (n : ℝ)
          ≤ ∑ n ∈ ({1} : Finset ℕ), (1 : ℝ) / (n : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
        _ = (1 : ℝ) / ((1 : ℕ).totient : ℝ) := by simp
    · obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hd1
      obtain ⟨d1, rfl⟩ := hpd
      have hd1_ne : d1 ≠ 0 := right_ne_zero_of_mul hd.ne_zero
      have hd1_pos : 0 < d1 := Nat.pos_of_ne_zero hd1_ne
      have hcop : Nat.Coprime p d1 := coprime_of_squarefree_mul hd
      have hsq1 : Squarefree d1 := squarefree_of_dvd hd (dvd_mul_left d1 p)
      have hd1_lt : d1 < p * d1 := lt_mul_of_one_lt_left hd1_pos hp.one_lt
      have hih := ih d1 hd1_lt hsq1
      set S0 := (Finset.Icc 1 N).filter (fun n => ∀ q : ℕ, q.Prime → (q ∣ n ↔ q ∣ p * d1))
      set S1 := (Finset.Icc 1 N).filter (fun m => ∀ q : ℕ, q.Prime → (q ∣ m ↔ q ∣ d1))
      have hmap : ∀ n ∈ S0,
          (n.factorization p, n / p ^ n.factorization p) ∈ (Finset.Icc 1 N) ×ˢ S1 := by
        intro n hn
        simp only [S0, Finset.mem_filter, Finset.mem_Icc] at hn
        have hn_pos : 0 < n := by omega
        have hn0 : n ≠ 0 := Nat.ne_of_gt hn_pos
        have hpn : p ∣ n := (hn.2 p hp).mpr (dvd_mul_right p d1)
        set e := n.factorization p
        have he_ge1 : 1 ≤ e := by
          have : 0 < e := hp.factorization_pos_of_dvd hn0 hpn
          omega
        have hpe_dvd : p ^ e ∣ n := Nat.ordProj_dvd n p
        have hpe_le : p ^ e ≤ n := Nat.le_of_dvd hn_pos hpe_dvd
        have he_le_N : e ≤ N := by
          have h1 : e < 2 ^ e := Nat.lt_two_pow_self
          have h2 : 2 ^ e ≤ p ^ e := Nat.pow_le_pow_left hp.two_le e
          omega
        set m := n / p ^ e
        have hmul : p ^ e * m = n := nat_mul_div_cancel_of_dvd hpe_dvd
        have hm_pos : 0 < m := Nat.pos_of_mul_pos_left (hmul ▸ hn_pos)
        have hm_le_N : m ≤ N := by
          have hpe_ge1 : 1 ≤ p ^ e := Nat.pow_pos hp.pos
          have : m ≤ p ^ e * m := Nat.le_mul_of_pos_left m hpe_ge1
          omega
        have hpm_not : ¬ p ∣ m := by
          intro hpm
          have hpe1 : p ^ (e + 1) ∣ n := by
            rw [← hmul, pow_succ]
            exact mul_dvd_mul_left (p ^ e) hpm
          have hle1 : e + 1 ≤ e := (hp.pow_dvd_iff_le_factorization hn0).mp hpe1
          omega
        have hm_rad : ∀ q : ℕ, q.Prime → (q ∣ m ↔ q ∣ d1) := by
          intro q hq
          by_cases hqp : q = p
          · subst hqp
            constructor
            · intro hpm
              exact absurd hpm hpm_not
            · intro hpd1
              have hpg : q ∣ Nat.gcd q d1 := Nat.dvd_gcd dvd_rfl hpd1
              rw [hcop.gcd_eq_one] at hpg
              exact absurd hpg hp.not_dvd_one
          · constructor
            · intro hqm
              have hqn : q ∣ n := by
                rw [← hmul]
                exact dvd_mul_of_dvd_right hqm (p ^ e)
              have hqpd1 : q ∣ p * d1 := (hn.2 q hq).mp hqn
              rcases hq.dvd_mul.mp hqpd1 with hqp_dvd | hqd1
              · have := (Nat.prime_dvd_prime_iff_eq hq hp).mp hqp_dvd
                exact absurd this hqp
              · exact hqd1
            · intro hqd1
              have hqn : q ∣ n := (hn.2 q hq).mpr (dvd_mul_of_dvd_right hqd1 p)
              rw [← hmul] at hqn
              rcases hq.dvd_mul.mp hqn with hqpe | hqm
              · have hqp_dvd : q ∣ p := hq.dvd_of_dvd_pow hqpe
                have := (Nat.prime_dvd_prime_iff_eq hq hp).mp hqp_dvd
                exact absurd this hqp
              · exact hqm
        simp only [Finset.mem_product, Finset.mem_Icc, S1, Finset.mem_filter]
        exact ⟨⟨he_ge1, he_le_N⟩, ⟨⟨hm_pos, hm_le_N⟩, hm_rad⟩⟩
      have hinj : Set.InjOn (fun n : ℕ => (n.factorization p, n / p ^ n.factorization p)) S0 := by
        intro n1 hn1 n2 hn2 heq
        simp only [Prod.mk.injEq] at heq
        have h1 : p ^ n1.factorization p * (n1 / p ^ n1.factorization p) = n1 :=
          nat_mul_div_cancel_of_dvd (Nat.ordProj_dvd n1 p)
        have h2 : p ^ n2.factorization p * (n2 / p ^ n2.factorization p) = n2 :=
          nat_mul_div_cancel_of_dvd (Nat.ordProj_dvd n2 p)
        have h12 : p ^ n1.factorization p * (n1 / p ^ n1.factorization p) =
            p ^ n2.factorization p * (n2 / p ^ n2.factorization p) :=
          congrArg₂ (fun a b => p ^ a * b) heq.1 heq.2
        rw [← h1, ← h2, h12]
      have hsum_le :
          ∑ n ∈ S0, (1 : ℝ) / (n : ℝ) ≤
            ∑ em ∈ (Finset.Icc 1 N) ×ˢ S1, (1 : ℝ) / (((p : ℝ) ^ em.1) * (em.2 : ℝ)) := by
        have hterm :
            ∑ n ∈ S0, (1 : ℝ) / (n : ℝ) =
              ∑ n ∈ S0,
                (1 : ℝ) / (((p : ℝ) ^ n.factorization p) * ((n / p ^ n.factorization p : ℕ) : ℝ)) := by
          refine Finset.sum_congr rfl fun n _ => ?_
          have hmul : p ^ n.factorization p * (n / p ^ n.factorization p) = n :=
            nat_mul_div_cancel_of_dvd (Nat.ordProj_dvd n p)
          have hcast : ((p : ℝ) ^ n.factorization p) * ((n / p ^ n.factorization p : ℕ) : ℝ) =
              (n : ℝ) := by
            exact_mod_cast hmul
          rw [hcast]
        rw [hterm]
        rw [← Finset.sum_image (f := fun em : ℕ × ℕ =>
          (1 : ℝ) / (((p : ℝ) ^ em.1) * (em.2 : ℝ))) hinj]
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
        intro x hx
        simp only [Finset.mem_image] at hx
        obtain ⟨n, hn, rfl⟩ := hx
        exact hmap n hn
      have hprod_sum :
          ∑ em ∈ (Finset.Icc 1 N) ×ˢ S1, (1 : ℝ) / (((p : ℝ) ^ em.1) * (em.2 : ℝ)) =
            (∑ e ∈ Finset.Icc 1 N, (1 : ℝ) / ((p : ℝ) ^ e)) *
              (∑ m ∈ S1, (1 : ℝ) / (m : ℝ)) := by
        rw [Finset.sum_product, Finset.sum_mul]
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        ring
      have h1_le : ∑ e ∈ Finset.Icc 1 N, (1 : ℝ) / ((p : ℝ) ^ e) ≤ 1 / ((p - 1 : ℕ) : ℝ) :=
        geom_sum_inv_prime_le hp
      have hS1_nn : 0 ≤ ∑ m ∈ S1, (1 : ℝ) / (m : ℝ) :=
        Finset.sum_nonneg fun _ _ => by positivity
      have hinvp_nn : (0 : ℝ) ≤ 1 / ((p - 1 : ℕ) : ℝ) := by positivity
      calc
        ∑ n ∈ S0, (1 : ℝ) / (n : ℝ)
          ≤ (∑ e ∈ Finset.Icc 1 N, (1 : ℝ) / ((p : ℝ) ^ e)) * (∑ m ∈ S1, (1 : ℝ) / (m : ℝ)) := by
            rw [← hprod_sum]; exact hsum_le
        _ ≤ (1 / ((p - 1 : ℕ) : ℝ)) * (1 / (d1.totient : ℝ)) :=
            mul_le_mul h1_le hih hS1_nn hinvp_nn
        _ = (1 : ℝ) / ((p * d1).totient : ℝ) := by
            rw [Nat.totient_mul hcop, Nat.totient_prime hp]
            push_cast
            ring


private lemma radical_mem_sqfSet {z n : ℕ} (hn1 : 1 ≤ n) (hnz : n ≤ z) :
    (∏ p ∈ n.primeFactors, p) ∈ (open Classical in (Finset.Icc 1 z).filter Squarefree) := by
  have hn0 : n ≠ 0 := by omega
  set r := ∏ p ∈ n.primeFactors, p
  have hr_dvd : r ∣ n := Nat.prod_primeFactors_dvd n
  have hr_pos : 0 < r := Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
  have hr_le : r ≤ n := Nat.le_of_dvd (by omega) hr_dvd
  have hr_sqf : Squarefree r := by
    intro x hx
    rw [Nat.isUnit_iff]
    by_contra hx1
    obtain ⟨p, hp, hpx⟩ := Nat.exists_prime_and_dvd hx1
    have hpp : p * p ∣ r := dvd_trans (mul_dvd_mul hpx hpx) hx
    have hpr : p ∣ r := dvd_trans (dvd_mul_left p p) hpp
    have hp_mem : p ∈ n.primeFactors := by
      have hpn : p ∣ n := dvd_trans hpr hr_dvd
      exact Nat.mem_primeFactors.mpr ⟨hp, hpn, hn0⟩
    have hr_split : r = p * ∏ q ∈ n.primeFactors.erase p, q :=
      (Finset.mul_prod_erase n.primeFactors id hp_mem).symm
    rw [hr_split] at hpp
    have hp_rest : p ∣ ∏ q ∈ n.primeFactors.erase p, q :=
      (Nat.mul_dvd_mul_iff_left hp.pos).mp hpp
    have hex : ∃ q ∈ n.primeFactors.erase p, p ∣ q :=
      Prime.exists_mem_finset_dvd hp.prime hp_rest
    obtain ⟨q, hq_mem, hpq⟩ := hex
    have hq_ne : q ≠ p := (Finset.mem_erase.mp hq_mem).1
    have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp hq_mem).2
    have hpeq : p = q := (Nat.prime_dvd_prime_iff_eq hp hq_prime).mp hpq
    exact hq_ne hpeq.symm
  exact mem_sqfSet.mpr ⟨hr_pos, le_trans hr_le hnz, hr_sqf⟩


private lemma prime_dvd_radical_iff {n p : ℕ} (hn0 : n ≠ 0) (hp : p.Prime) :
    p ∣ (∏ q ∈ n.primeFactors, q) ↔ p ∣ n := by
  constructor
  · intro h
    exact dvd_trans h (Nat.prod_primeFactors_dvd n)
  · intro hpn
    exact Finset.dvd_prod_of_mem id (Nat.mem_primeFactors.mpr ⟨hp, hpn, hn0⟩)


private lemma selbergG_pos {z : ℕ} (hz : 1 ≤ z) :
    0 < ∑ r ∈ (open Classical in (Finset.Icc 1 z).filter Squarefree), (1 : ℝ) / (r.totient : ℝ) := by
  let sqfSet : ℕ → Finset ℕ := fun z => open Classical in (Finset.Icc 1 z).filter Squarefree
  let selbergG : ℕ → ℝ := fun z => ∑ r ∈ sqfSet z, (1 : ℝ) / (r.totient : ℝ)
  change 0 < selbergG z
  have h1 : (1 : ℕ) ∈ sqfSet z := mem_sqfSet.mpr ⟨le_rfl, hz, squarefree_one⟩
  have hterm : (0 : ℝ) < (1 : ℝ) / ((1 : ℕ).totient : ℝ) := by simp
  have hle : (1 : ℝ) / ((1 : ℕ).totient : ℝ) ≤ selbergG z := by
    dsimp [selbergG]
    exact Finset.single_le_sum (f := fun r => (1 : ℝ) / (r.totient : ℝ)) (fun r _ => by positivity) h1
  linarith


private lemma selbergLambda_one {z : ℕ} (hz : 1 ≤ z) :
    let mu : ℕ → ℤ := fun n => open Classical in if Squarefree n then (-1 : ℤ) ^ n.primeFactors.card else 0
    let sqfSet : ℕ → Finset ℕ := fun z => open Classical in (Finset.Icc 1 z).filter Squarefree
    let selbergG : ℕ → ℝ := fun z => ∑ r ∈ sqfSet z, (1 : ℝ) / (r.totient : ℝ)
    let selbergY : ℕ → ℕ → ℝ := fun z r => (mu r : ℝ) / ((r.totient : ℝ) * selbergG z)
    let selbergLambda : ℕ → ℕ → ℝ := fun z d =>
      (d : ℝ) * ∑ r ∈ (sqfSet z).filter (fun r => d ∣ r), (mu (r / d) : ℝ) * selbergY z r
    selbergLambda z 1 = 1 := by
  intro mu sqfSet selbergG selbergY selbergLambda
  have hGpos : 0 < selbergG z := selbergG_pos hz
  dsimp only [selbergLambda, selbergY]
  have hfilt : (sqfSet z).filter (fun r => 1 ∣ r) = sqfSet z := by
    ext r
    simp
  rw [hfilt]
  simp only [Nat.cast_one, one_mul, Nat.div_one]
  have hsum :
      ∑ r ∈ sqfSet z, (mu r : ℝ) * ((mu r : ℝ) / ((r.totient : ℝ) * selbergG z)) =
        (∑ r ∈ sqfSet z, (1 : ℝ) / (r.totient : ℝ)) / selbergG z := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hsq : Squarefree r := (mem_sqfSet.mp hr).2.2
    have hmu2 : (mu r : ℝ) ^ 2 = 1 := mu_sq_of_squarefree hsq
    calc
      (mu r : ℝ) * ((mu r : ℝ) / ((r.totient : ℝ) * selbergG z))
        = ((mu r : ℝ) ^ 2) / ((r.totient : ℝ) * selbergG z) := by ring
      _ = 1 / ((r.totient : ℝ) * selbergG z) := by rw [hmu2]
      _ = (1 / (r.totient : ℝ)) / selbergG z := by ring
  rw [hsum]
  exact div_self (ne_of_gt hGpos)


private lemma selberg_mobius_inversion {z s : ℕ}
    (hs : s ∈ (open Classical in (Finset.Icc 1 z).filter Squarefree)) :
    let mu : ℕ → ℤ := fun n => open Classical in if Squarefree n then (-1 : ℤ) ^ n.primeFactors.card else 0
    let sqfSet : ℕ → Finset ℕ := fun z => open Classical in (Finset.Icc 1 z).filter Squarefree
    let selbergG : ℕ → ℝ := fun z => ∑ r ∈ sqfSet z, (1 : ℝ) / (r.totient : ℝ)
    let selbergY : ℕ → ℕ → ℝ := fun z r => (mu r : ℝ) / ((r.totient : ℝ) * selbergG z)
    let selbergLambda : ℕ → ℕ → ℝ := fun z d =>
      (d : ℝ) * ∑ r ∈ (sqfSet z).filter (fun r => d ∣ r), (mu (r / d) : ℝ) * selbergY z r
    ∑ d ∈ (sqfSet z).filter (fun d => s ∣ d), selbergLambda z d / (d : ℝ) = selbergY z s := by
  intro mu sqfSet selbergG selbergY selbergLambda
  classical
  have hinner :
      ∑ d ∈ (sqfSet z).filter (fun d => s ∣ d), selbergLambda z d / (d : ℝ) =
        ∑ d ∈ (sqfSet z).filter (fun d => s ∣ d),
          ∑ r ∈ (sqfSet z).filter (fun r => d ∣ r), (mu (r / d) : ℝ) * selbergY z r := by
    refine Finset.sum_congr rfl fun d hd => ?_
    have hd_pos : 0 < d := squarefree_pos_of_mem_sqfSet (Finset.mem_filter.mp hd).1
    have hd_ne : (d : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hd_pos)
    dsimp only [selbergLambda]
    rw [mul_div_cancel_left₀ _ hd_ne]
  rw [hinner]
  have hswap :
      ∑ d ∈ (sqfSet z).filter (fun d => s ∣ d),
        ∑ r ∈ (sqfSet z).filter (fun r => d ∣ r), (mu (r / d) : ℝ) * selbergY z r =
      ∑ r ∈ (sqfSet z).filter (fun r => s ∣ r),
        (∑ d ∈ (sqfSet z).filter (fun d => s ∣ d ∧ d ∣ r), (mu (r / d) : ℝ)) * selbergY z r := by
    have h1 :
        ∑ d ∈ (sqfSet z).filter (fun d => s ∣ d),
          ∑ r ∈ (sqfSet z).filter (fun r => d ∣ r), (mu (r / d) : ℝ) * selbergY z r =
        ∑ d ∈ sqfSet z, ∑ r ∈ sqfSet z,
          if s ∣ d ∧ d ∣ r then (mu (r / d) : ℝ) * selbergY z r else 0 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun d _ => ?_
      by_cases hsd : s ∣ d
      · rw [if_pos hsd, Finset.sum_filter]
        refine Finset.sum_congr rfl fun r _ => by simp [hsd]
      · rw [if_neg hsd]
        symm
        exact Finset.sum_eq_zero fun r _ => by simp [hsd]
    have h2 :
        ∑ r ∈ (sqfSet z).filter (fun r => s ∣ r),
          (∑ d ∈ (sqfSet z).filter (fun d => s ∣ d ∧ d ∣ r), (mu (r / d) : ℝ)) * selbergY z r =
        ∑ r ∈ sqfSet z, ∑ d ∈ sqfSet z,
          if s ∣ d ∧ d ∣ r then (mu (r / d) : ℝ) * selbergY z r else 0 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun r _ => ?_
      by_cases hsr : s ∣ r
      · rw [if_pos hsr, Finset.sum_mul, Finset.sum_filter]
      · simp only [hsr, ↓reduceIte]
        symm
        refine Finset.sum_eq_zero fun d _ => ?_
        have hnot : ¬ (s ∣ d ∧ d ∣ r) := fun h => hsr (dvd_trans h.1 h.2)
        simp [hnot]
    rw [h1, Finset.sum_comm, ← h2]
  rw [hswap]
  have hcol :
      ∀ r ∈ (sqfSet z).filter (fun r => s ∣ r),
        ∑ d ∈ (sqfSet z).filter (fun d => s ∣ d ∧ d ∣ r), (mu (r / d) : ℝ) =
          if s = r then 1 else 0 := by
    intro r hr
    simp only [Finset.mem_filter] at hr
    have hr_info := mem_sqfSet.mp hr.1
    have hs_pos : 0 < s := squarefree_pos_of_mem_sqfSet hs
    obtain ⟨m, rfl⟩ := hr.2
    have hm_pos : 0 < m := Nat.pos_of_mul_pos_left (by omega : 0 < s * m)
    have hm_sqf : Squarefree m := squarefree_of_dvd hr_info.2.2 (dvd_mul_left m s)
    have hmap_eq :
        (sqfSet z).filter (fun d => s ∣ d ∧ d ∣ s * m) = m.divisors.image (fun q => s * (m / q)) := by
      ext d
      simp only [Finset.mem_filter, Finset.mem_image, Nat.mem_divisors]
      constructor
      · rintro ⟨_, ⟨t, rfl⟩, htsm⟩
        have htm : t ∣ m := (Nat.mul_dvd_mul_iff_left hs_pos).mp htsm
        refine ⟨m / t, ⟨Nat.div_dvd_of_dvd htm, Nat.ne_of_gt hm_pos⟩, ?_⟩
        rw [Nat.div_div_self htm (Nat.ne_of_gt hm_pos)]
      · rintro ⟨q, ⟨hqm, _⟩, rfl⟩
        have ht_dvd : m / q ∣ m := Nat.div_dvd_of_dvd hqm
        have hd_dvd : s * (m / q) ∣ s * m := mul_dvd_mul_left s ht_dvd
        have hd_pos : 1 ≤ s * (m / q) := by
          have : 0 < m / q := Nat.div_pos (Nat.le_of_dvd hm_pos hqm) (Nat.pos_of_dvd_of_pos hqm hm_pos)
          exact Nat.mul_pos hs_pos this
        have hd_le : s * (m / q) ≤ z :=
          le_trans (Nat.le_of_dvd (by omega) hd_dvd) hr_info.2.1
        have hd_sqf : Squarefree (s * (m / q)) := squarefree_of_dvd hr_info.2.2 hd_dvd
        exact ⟨mem_sqfSet.mpr ⟨hd_pos, hd_le, hd_sqf⟩, dvd_mul_right s (m / q), hd_dvd⟩
    have hinj : Set.InjOn (fun q : ℕ => s * (m / q)) m.divisors := by
      intro q1 hq1 q2 hq2 heq
      have h1 : m / q1 = m / q2 := Nat.eq_of_mul_eq_mul_left hs_pos heq
      have hq1_dvd : q1 ∣ m := (Nat.mem_divisors.mp hq1).1
      have hq2_dvd : q2 ∣ m := (Nat.mem_divisors.mp hq2).1
      have he1 := Nat.div_div_self hq1_dvd (Nat.ne_of_gt hm_pos)
      have he2 := Nat.div_div_self hq2_dvd (Nat.ne_of_gt hm_pos)
      rw [← he1, ← he2, h1]
    rw [hmap_eq, Finset.sum_image hinj]
    have hcongr :
        ∑ q ∈ m.divisors, (mu (s * m / (s * (m / q))) : ℝ) = ∑ q ∈ m.divisors, (mu q : ℝ) := by
      refine Finset.sum_congr rfl fun q hq => ?_
      have hqm : q ∣ m := (Nat.mem_divisors.mp hq).1
      rw [Nat.mul_div_mul_left m (m / q) hs_pos, Nat.div_div_self hqm (Nat.ne_of_gt hm_pos)]
    rw [hcongr]
    have hsum_int : ∑ q ∈ m.divisors, mu q = if m = 1 then 1 else 0 := sum_divisors_mu hm_sqf
    have hcast : ∑ q ∈ m.divisors, (mu q : ℝ) = ((∑ q ∈ m.divisors, mu q : ℤ) : ℝ) := by
      push_cast; rfl
    rw [hcast, hsum_int]
    have hiff : s = s * m ↔ m = 1 := by
      constructor
      · intro h
        exact Nat.eq_of_mul_eq_mul_left hs_pos (by simpa using h.symm)
      · intro h
        simp [h]
    by_cases hm1 : m = 1
    · rw [if_pos hm1, if_pos (hiff.mpr hm1)]; norm_num
    · have hne : s ≠ s * m := fun h => hm1 (hiff.mp h)
      rw [if_neg hm1, if_neg hne]; norm_num
  have hsum_eq :
      ∑ r ∈ (sqfSet z).filter (fun r => s ∣ r),
        (∑ d ∈ (sqfSet z).filter (fun d => s ∣ d ∧ d ∣ r), (mu (r / d) : ℝ)) * selbergY z r =
      ∑ r ∈ (sqfSet z).filter (fun r => s ∣ r), (if s = r then selbergY z r else 0) := by
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [hcol r hr]
    split_ifs <;> ring
  rw [hsum_eq, Finset.sum_ite_eq]
  have hs_mem : s ∈ (sqfSet z).filter (fun r => s ∣ r) :=
    Finset.mem_filter.mpr ⟨hs, dvd_rfl⟩
  simp [hs_mem]


private lemma selberg_quadratic_form {z : ℕ} (hz : 1 ≤ z) :
    let mu : ℕ → ℤ := fun n => open Classical in if Squarefree n then (-1 : ℤ) ^ n.primeFactors.card else 0
    let sqfSet : ℕ → Finset ℕ := fun z => open Classical in (Finset.Icc 1 z).filter Squarefree
    let selbergG : ℕ → ℝ := fun z => ∑ r ∈ sqfSet z, (1 : ℝ) / (r.totient : ℝ)
    let selbergY : ℕ → ℕ → ℝ := fun z r => (mu r : ℝ) / ((r.totient : ℝ) * selbergG z)
    let selbergLambda : ℕ → ℕ → ℝ := fun z d =>
      (d : ℝ) * ∑ r ∈ (sqfSet z).filter (fun r => d ∣ r), (mu (r / d) : ℝ) * selbergY z r
    ∑ d ∈ sqfSet z, ∑ e ∈ sqfSet z,
      selbergLambda z d * selbergLambda z e / ((Nat.lcm d e : ℕ) : ℝ) =
      1 / selbergG z := by
  intro mu sqfSet selbergG selbergY selbergLambda
  classical
  have hGpos : 0 < selbergG z := selbergG_pos hz
  have hlcm_id : ∀ d ∈ sqfSet z, ∀ e ∈ sqfSet z,
      (1 : ℝ) / ((Nat.lcm d e : ℕ) : ℝ) =
        (∑ s ∈ (sqfSet z).filter (fun s => s ∣ d ∧ s ∣ e), (s.totient : ℝ)) /
          ((d : ℝ) * (e : ℝ)) := by
    intro d hd e he
    have hd_pos : 0 < d := squarefree_pos_of_mem_sqfSet hd
    have he_pos : 0 < e := squarefree_pos_of_mem_sqfSet he
    have hd_info := mem_sqfSet.mp hd
    have hmul : Nat.gcd d e * Nat.lcm d e = d * e := Nat.gcd_mul_lcm d e
    have hdiv_eq : (sqfSet z).filter (fun s => s ∣ d ∧ s ∣ e) = (Nat.gcd d e).divisors := by
      ext s
      simp only [Finset.mem_filter, Nat.mem_divisors]
      constructor
      · rintro ⟨hs, hsd, hse⟩
        exact ⟨Nat.dvd_gcd hsd hse, Nat.ne_of_gt (Nat.gcd_pos_of_pos_left e hd_pos)⟩
      · rintro ⟨hsg, _⟩
        have hsd : s ∣ d := dvd_trans hsg (Nat.gcd_dvd_left d e)
        have hse : s ∣ e := dvd_trans hsg (Nat.gcd_dvd_right d e)
        have hs_pos : 1 ≤ s := Nat.pos_of_dvd_of_pos hsd hd_pos
        have hs_le : s ≤ z := le_trans (Nat.le_of_dvd hd_pos hsd) hd_info.2.1
        have hs_sqf : Squarefree s := squarefree_of_dvd hd_info.2.2 hsd
        exact ⟨mem_sqfSet.mpr ⟨hs_pos, hs_le, hs_sqf⟩, hsd, hse⟩
    rw [hdiv_eq]
    have htot : ∑ s ∈ (Nat.gcd d e).divisors, (s.totient : ℝ) = (Nat.gcd d e : ℝ) := by
      exact_mod_cast Nat.sum_totient (Nat.gcd d e)
    rw [htot]
    have hlcm_pos : (0 : ℝ) < ((Nat.lcm d e : ℕ) : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero (Nat.lcm_ne_zero (Nat.ne_of_gt hd_pos) (Nat.ne_of_gt he_pos))
    have hde_pos : (0 : ℝ) < (d : ℝ) * (e : ℝ) := by positivity
    rw [div_eq_div_iff (ne_of_gt hlcm_pos) (ne_of_gt hde_pos)]
    have hcast : (Nat.gcd d e : ℝ) * ((Nat.lcm d e : ℕ) : ℝ) = (d : ℝ) * (e : ℝ) := by
      exact_mod_cast hmul
    linarith
  have hdiag :
      ∑ d ∈ sqfSet z, ∑ e ∈ sqfSet z,
        selbergLambda z d * selbergLambda z e / ((Nat.lcm d e : ℕ) : ℝ) =
      ∑ s ∈ sqfSet z, (s.totient : ℝ) *
        (∑ d ∈ (sqfSet z).filter (fun d => s ∣ d), selbergLambda z d / (d : ℝ)) ^ 2 := by
    have hstep1 :
        ∑ d ∈ sqfSet z, ∑ e ∈ sqfSet z,
          selbergLambda z d * selbergLambda z e / ((Nat.lcm d e : ℕ) : ℝ) =
        ∑ d ∈ sqfSet z, ∑ e ∈ sqfSet z, ∑ s ∈ sqfSet z,
          if s ∣ d ∧ s ∣ e then
            (s.totient : ℝ) * (selbergLambda z d / (d : ℝ)) * (selbergLambda z e / (e : ℝ))
          else 0 := by
      refine Finset.sum_congr rfl fun d hd => Finset.sum_congr rfl fun e he => ?_
      rw [div_eq_mul_one_div, hlcm_id d hd e he, Finset.sum_div, Finset.mul_sum,
        ← Finset.sum_filter]
      refine Finset.sum_congr rfl fun s _ => ?_
      ring
    rw [hstep1]
    have hswap1 :
        ∑ d ∈ sqfSet z, ∑ e ∈ sqfSet z, ∑ s ∈ sqfSet z,
          (if s ∣ d ∧ s ∣ e then
            (s.totient : ℝ) * (selbergLambda z d / (d : ℝ)) * (selbergLambda z e / (e : ℝ))
          else 0) =
        ∑ s ∈ sqfSet z, ∑ d ∈ sqfSet z, ∑ e ∈ sqfSet z,
          (if s ∣ d ∧ s ∣ e then
            (s.totient : ℝ) * (selbergLambda z d / (d : ℝ)) * (selbergLambda z e / (e : ℝ))
          else 0) := by
      calc
        ∑ d ∈ sqfSet z, ∑ e ∈ sqfSet z, ∑ s ∈ sqfSet z, _
          = ∑ d ∈ sqfSet z, ∑ s ∈ sqfSet z, ∑ e ∈ sqfSet z, _ := by
            refine Finset.sum_congr rfl fun d _ => Finset.sum_comm
        _ = ∑ s ∈ sqfSet z, ∑ d ∈ sqfSet z, ∑ e ∈ sqfSet z, _ := Finset.sum_comm
    rw [hswap1]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [sq, Finset.sum_mul, Finset.mul_sum]
    have hfilt :
        ∑ d ∈ sqfSet z, ∑ e ∈ sqfSet z,
          (if s ∣ d ∧ s ∣ e then
            (s.totient : ℝ) * (selbergLambda z d / (d : ℝ)) * (selbergLambda z e / (e : ℝ))
          else 0) =
        ∑ d ∈ (sqfSet z).filter (fun d => s ∣ d),
          ∑ e ∈ (sqfSet z).filter (fun e => s ∣ e),
            (s.totient : ℝ) * (selbergLambda z d / (d : ℝ)) * (selbergLambda z e / (e : ℝ)) := by
      symm
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun d _ => ?_
      by_cases hsd : s ∣ d
      · rw [if_pos hsd, Finset.sum_filter]
        refine Finset.sum_congr rfl fun e _ => by simp [hsd]
      · rw [if_neg hsd]
        symm
        exact Finset.sum_eq_zero fun e _ => by simp [hsd]
    rw [hfilt]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    ring
  rw [hdiag]
  have hsub :
      ∑ s ∈ sqfSet z, (s.totient : ℝ) *
        (∑ d ∈ (sqfSet z).filter (fun d => s ∣ d), selbergLambda z d / (d : ℝ)) ^ 2 =
      ∑ s ∈ sqfSet z, (s.totient : ℝ) * (selbergY z s) ^ 2 := by
    refine Finset.sum_congr rfl fun s hs => ?_
    have hmob : ∑ d ∈ (sqfSet z).filter (fun d => s ∣ d), selbergLambda z d / (d : ℝ) = selbergY z s :=
      selberg_mobius_inversion hs
    rw [hmob]
  rw [hsub]
  have heval :
      ∑ s ∈ sqfSet z, (s.totient : ℝ) * (selbergY z s) ^ 2 =
        (∑ s ∈ sqfSet z, (1 : ℝ) / (s.totient : ℝ)) / (selbergG z) ^ 2 := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun s hs => ?_
    have hs_pos : 0 < s := squarefree_pos_of_mem_sqfSet hs
    have hts_ne : (s.totient : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.ne_of_gt (Nat.totient_pos.mpr hs_pos))
    have hmu2 : (mu s : ℝ) ^ 2 = 1 := mu_sq_of_squarefree (mem_sqfSet.mp hs).2.2
    dsimp only [selbergY]
    calc
      (s.totient : ℝ) * ((mu s : ℝ) / ((s.totient : ℝ) * selbergG z)) ^ 2
        = (s.totient : ℝ) * (mu s : ℝ) ^ 2 / ((s.totient : ℝ) ^ 2 * (selbergG z) ^ 2) := by ring
      _ = (s.totient : ℝ) * 1 / ((s.totient : ℝ) ^ 2 * (selbergG z) ^ 2) := by rw [hmu2]
      _ = (1 / (s.totient : ℝ)) / (selbergG z) ^ 2 := by field_simp [hts_ne]
  rw [heval]
  change selbergG z / (selbergG z) ^ 2 = 1 / selbergG z
  field_simp [ne_of_gt hGpos]


private lemma count_multiples_Ioc_int_error {a h : ℝ} (hh : 0 ≤ h) {q : ℕ} (hq : 0 < q) :
    |((#{n ∈ Finset.Ioc ⌊a⌋ ⌊a + h⌋ | (q : ℤ) ∣ n} : ℝ) - h / (q : ℝ))| ≤ 1 := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hq_zpos : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hq
  set S := Finset.Ioc ⌊a / (q : ℝ)⌋ ⌊(a + h) / (q : ℝ)⌋
  have hset :
      (Finset.Ioc ⌊a⌋ ⌊a + h⌋).filter (fun n => (q : ℤ) ∣ n) = S.image (fun t => (q : ℤ) * t) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_image, S]
    constructor
    · rintro ⟨⟨h1, h2⟩, ⟨t, rfl⟩⟩
      refine ⟨t, ⟨?_, ?_⟩, rfl⟩
      · rw [Int.floor_lt] at h1 ⊢
        rw [div_lt_iff₀ hq_pos]
        have : a < (q : ℝ) * (t : ℝ) := by
          have := h1
          push_cast at this
          exact this
        linarith
      · rw [Int.le_floor] at h2 ⊢
        rw [le_div_iff₀ hq_pos]
        have : (q : ℝ) * (t : ℝ) ≤ a + h := by
          have := h2
          push_cast at this
          exact this
        linarith
    · rintro ⟨t, ⟨h1, h2⟩, rfl⟩
      refine ⟨⟨?_, ?_⟩, dvd_mul_right (q : ℤ) t⟩
      · rw [Int.floor_lt] at h1 ⊢
        rw [div_lt_iff₀ hq_pos] at h1
        push_cast
        linarith
      · rw [Int.le_floor] at h2 ⊢
        rw [le_div_iff₀ hq_pos] at h2
        push_cast
        linarith
  have hinj : Set.InjOn (fun t : ℤ => (q : ℤ) * t) S := by
    intro t1 _ t2 _ h12
    exact mul_left_cancel₀ (ne_of_gt hq_zpos) h12
  have hcard : #{n ∈ Finset.Ioc ⌊a⌋ ⌊a + h⌋ | (q : ℤ) ∣ n} = S.card := by
    rw [hset, Finset.card_image_of_injOn hinj]
  have hle_fl : ⌊a / (q : ℝ)⌋ ≤ ⌊(a + h) / (q : ℝ)⌋ := by
    apply Int.floor_mono
    exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hq_pos)
  have hcard_real : (S.card : ℝ) = (⌊(a + h) / (q : ℝ)⌋ : ℝ) - (⌊a / (q : ℝ)⌋ : ℝ) := by
    dsimp [S]
    rw [Int.card_Ioc]
    have hnn : 0 ≤ ⌊(a + h) / (q : ℝ)⌋ - ⌊a / (q : ℝ)⌋ := by omega
    have hcast : (((⌊(a + h) / (q : ℝ)⌋ - ⌊a / (q : ℝ)⌋).toNat : ℤ) : ℝ) =
        ((⌊(a + h) / (q : ℝ)⌋ - ⌊a / (q : ℝ)⌋ : ℤ) : ℝ) := by
      rw [Int.toNat_of_nonneg hnn]
    rw [← Int.cast_natCast, hcast]
    push_cast
    rfl
  rw [hcard, hcard_real]
  have h1 := Int.sub_one_lt_floor ((a + h) / (q : ℝ))
  have h2 := Int.floor_le ((a + h) / (q : ℝ))
  have h3 := Int.sub_one_lt_floor (a / (q : ℝ))
  have h4 := Int.floor_le (a / (q : ℝ))
  have hdiff : (a + h) / (q : ℝ) - a / (q : ℝ) = h / (q : ℝ) := by ring
  rw [abs_le]
  constructor <;> linarith


private lemma log_lower_le_real_log (x : ℚ) (hx : 1 ≤ x) :
    ((2 * ∑ i ∈ Finset.range 8, ((x - 1) / (x + 1)) ^ (2 * i + 1) / (2 * i + 1 : ℚ) : ℚ) : ℝ) ≤
      Real.log (x : ℝ) := by
  let log_lower : ℚ → ℚ := fun x =>
    2 * ∑ i ∈ Finset.range 8, ((x - 1) / (x + 1)) ^ (2 * i + 1) / (2 * i + 1 : ℚ)
  change (log_lower x : ℝ) ≤ Real.log (x : ℝ)
  let f : ℝ → ℝ := fun u =>
    Real.log (1 + u) - Real.log (1 - u) -
      2 * ∑ i ∈ Finset.range 8, u ^ (2 * i + 1) / ((2 * i + 1 : ℕ) : ℝ)
  have hf_deriv : ∀ u ∈ Set.Ioo (-1 : ℝ) 1,
      HasDerivAt f (2 * u ^ 16 / (1 - u ^ 2)) u := by
    intro u hu
    have h1u : 1 + u ≠ 0 := by linarith [hu.1]
    have h2u : 1 - u ≠ 0 := by linarith [hu.2]
    have hd1 : HasDerivAt (fun t : ℝ => Real.log (1 + t)) (1 / (1 + u)) u := by
      have h := (hasDerivAt_id u).const_add 1
      simpa using h.log h1u
    have hd2 : HasDerivAt (fun t : ℝ => Real.log (1 - t)) ((-1) / (1 - u)) u := by
      have h := (hasDerivAt_id u).const_sub 1
      simpa using h.log h2u
    have hd3 :
        HasDerivAt (fun t : ℝ => ∑ i ∈ Finset.range 8, t ^ (2 * i + 1) / ((2 * i + 1 : ℕ) : ℝ))
          (∑ i ∈ Finset.range 8, u ^ (2 * i)) u := by
      have hterm : ∀ i ∈ Finset.range 8,
          HasDerivAt (fun t : ℝ => t ^ (2 * i + 1) / ((2 * i + 1 : ℕ) : ℝ)) (u ^ (2 * i)) u := by
        intro i _
        have hp := hasDerivAt_pow (2 * i + 1) u
        have hdiv := hp.div_const ((2 * i + 1 : ℕ) : ℝ)
        have hne : ((2 * i + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        have hval_i : ((2 * i + 1 : ℕ) : ℝ) * u ^ (2 * i) / ((2 * i + 1 : ℕ) : ℝ) = u ^ (2 * i) :=
          mul_div_cancel_left₀ _ hne
        rwa [Nat.add_sub_cancel, hval_i] at hdiv
      exact HasDerivAt.fun_sum hterm
    have hd_all := (hd1.sub hd2).sub (hd3.const_mul 2)
    have hval :
        1 / (1 + u) - (-1) / (1 - u) - 2 * ∑ i ∈ Finset.range 8, u ^ (2 * i) =
          2 * u ^ 16 / (1 - u ^ 2) := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
      have h12 : 1 - u ^ 2 ≠ 0 := by
        have : (1 - u) * (1 + u) = 1 - u ^ 2 := by ring
        rw [← this]
        exact mul_ne_zero h2u h1u
      field_simp [h1u, h2u, h12]
      ring
    rwa [hval] at hd_all
  have hf_cont : ContinuousOn f (Set.Ico 0 1) := by
    intro u hu
    exact (hf_deriv u ⟨by linarith [hu.1], hu.2⟩).continuousAt.continuousWithinAt
  have hf_diff : DifferentiableOn ℝ f (interior (Set.Ico 0 1)) := by
    intro u hu
    have hmem := interior_subset hu
    exact (hf_deriv u ⟨by linarith [hmem.1], hmem.2⟩).differentiableAt.differentiableWithinAt
  have hf_nonneg : ∀ u ∈ interior (Set.Ico 0 1), 0 ≤ deriv f u := by
    intro u hu
    have hmem := interior_subset hu
    rw [(hf_deriv u ⟨by linarith [hmem.1], hmem.2⟩).deriv]
    have hden : 0 < 1 - u ^ 2 := by nlinarith [hmem.1, hmem.2]
    exact div_nonneg (by positivity) (le_of_lt hden)
  have hmono : MonotoneOn f (Set.Ico 0 1) :=
    monotoneOn_of_deriv_nonneg (convex_Ico 0 1) hf_cont hf_diff hf_nonneg
  have hxR : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
  set u : ℝ := ((x : ℝ) - 1) / ((x : ℝ) + 1)
  have hu_nn : 0 ≤ u := div_nonneg (by linarith) (by linarith)
  have hu_lt : u < 1 := by
    rw [div_lt_one (by linarith)]
    linarith
  have hf0_le := hmono (show (0 : ℝ) ∈ Set.Ico 0 1 by simp) ⟨hu_nn, hu_lt⟩ hu_nn
  have hf0 : f 0 = 0 := by
    simp [f]
  have hlog_eq : Real.log (1 + u) - Real.log (1 - u) = Real.log (x : ℝ) := by
    have h1u : 0 < 1 + u := by linarith
    have h2u : 0 < 1 - u := by linarith
    rw [← Real.log_div (ne_of_gt h1u) (ne_of_gt h2u)]
    congr 1
    dsimp [u]
    have hx1_ne : (x : ℝ) + 1 ≠ 0 := by linarith
    field_simp [hx1_ne]
    ring
  have hcast :
      (log_lower x : ℝ) =
        2 * ∑ i ∈ Finset.range 8, u ^ (2 * i + 1) / ((2 * i + 1 : ℕ) : ℝ) := by
    dsimp only [log_lower]
    push_cast
    rfl
  rw [hf0] at hf0_le
  dsimp [f] at hf0_le
  rw [hlog_eq, ← hcast] at hf0_le
  linarith


private lemma log_lower2_le_real_log (x : ℚ) (hx : 1 ≤ x) :
    ((2 * ∑ i ∈ Finset.range 2, ((x - 1) / (x + 1)) ^ (2 * i + 1) / (2 * i + 1 : ℚ) : ℚ) : ℝ) ≤
      Real.log (x : ℝ) := by
  have hsub : Finset.range 2 ⊆ Finset.range 8 := by decide
  have hu_nn : (0 : ℚ) ≤ (x - 1) / (x + 1) := div_nonneg (by linarith) (by linarith)
  have hsum_le :
      (2 * ∑ i ∈ Finset.range 2, ((x - 1) / (x + 1)) ^ (2 * i + 1) / (2 * i + 1 : ℚ)) ≤
        (2 * ∑ i ∈ Finset.range 8, ((x - 1) / (x + 1)) ^ (2 * i + 1) / (2 * i + 1 : ℚ)) := by
    have hs : (∑ i ∈ Finset.range 2, ((x - 1) / (x + 1)) ^ (2 * i + 1) / (2 * i + 1 : ℚ)) ≤
        (∑ i ∈ Finset.range 8, ((x - 1) / (x + 1)) ^ (2 * i + 1) / (2 * i + 1 : ℚ)) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ =>
        div_nonneg (pow_nonneg hu_nn _) (by positivity)
    linarith
  have hcast :
      ((2 * ∑ i ∈ Finset.range 2, ((x - 1) / (x + 1)) ^ (2 * i + 1) / (2 * i + 1 : ℚ) : ℚ) : ℝ) ≤
        ((2 * ∑ i ∈ Finset.range 8, ((x - 1) / (x + 1)) ^ (2 * i + 1) / (2 * i + 1 : ℚ) : ℚ) : ℝ) := by
    exact_mod_cast hsum_le
  exact le_trans hcast (log_lower_le_real_log x hx)



private lemma log_upper_ge_real_log (x : ℚ) (hx : 1 ≤ x) :
    Real.log (x : ℝ) ≤
      ((2 * (((x - 1) / (x + 1)) +
        ((x - 1) / (x + 1)) ^ 3 / 3 +
        ((x - 1) / (x + 1)) ^ 5 / 5 +
        ((x - 1) / (x + 1)) ^ 7 / (7 * (1 - ((x - 1) / (x + 1)) ^ 2))) : ℚ) : ℝ) := by
  let g : ℝ → ℝ := fun u =>
    2 * (u + u ^ 3 / 3 + u ^ 5 / 5 + u ^ 7 / (7 * (1 - u ^ 2))) -
      (Real.log (1 + u) - Real.log (1 - u))
  have hg_deriv : ∀ u ∈ Set.Ioo (-1 : ℝ) 1,
      HasDerivAt g (4 * u ^ 8 / (7 * (1 - u ^ 2) ^ 2)) u := by
    intro u hu
    have h1u : 1 + u ≠ 0 := by linarith [hu.1]
    have h2u : 1 - u ≠ 0 := by linarith [hu.2]
    have h12 : 1 - u ^ 2 ≠ 0 := by
      have : (1 - u) * (1 + u) = 1 - u ^ 2 := by ring
      rw [← this]; exact mul_ne_zero h2u h1u
    have hd1 : HasDerivAt (fun t : ℝ => Real.log (1 + t)) (1 / (1 + u)) u := by
      simpa using ((hasDerivAt_id u).const_add 1).log h1u
    have hd2 : HasDerivAt (fun t : ℝ => Real.log (1 - t)) ((-1) / (1 - u)) u := by
      simpa using ((hasDerivAt_id u).const_sub 1).log h2u
    have hd_p1 : HasDerivAt (fun t : ℝ => t + t ^ 3 / 3 + t ^ 5 / 5) (1 + u ^ 2 + u ^ 4) u := by
      have h_3 : HasDerivAt (fun t : ℝ => t ^ 3 / 3) (u ^ 2) u := by
        simpa [mul_div_cancel_left₀ _ (by norm_num : (3 : ℝ) ≠ 0)] using
          (hasDerivAt_pow 3 u).div_const (3 : ℝ)
      have h_5 : HasDerivAt (fun t : ℝ => t ^ 5 / 5) (u ^ 4) u := by
        simpa [mul_div_cancel_left₀ _ (by norm_num : (5 : ℝ) ≠ 0)] using
          (hasDerivAt_pow 5 u).div_const (5 : ℝ)
      exact ((hasDerivAt_id u).add h_3).add h_5
    have hd_den : HasDerivAt (fun t : ℝ => 7 * (1 - t ^ 2)) (-(14 * u)) u := by
      have hsq : HasDerivAt (fun t : ℝ => t ^ 2) (2 * u) u := by simpa using hasDerivAt_pow 2 u
      have hsub : HasDerivAt (fun t : ℝ => 1 - t ^ 2) (-(2 * u)) u := by
        have h1 := (hasDerivAt_const u (1 : ℝ)).sub hsq
        rwa [zero_sub] at h1
      have hmul := hsub.const_mul (7 : ℝ)
      have hval7 : (7 : ℝ) * -(2 * u) = -(14 * u) := by ring
      rwa [hval7] at hmul
    have hd_tail :
        HasDerivAt (fun t : ℝ => t ^ 7 / (7 * (1 - t ^ 2)))
          ((7 * u ^ 6 * (7 * (1 - u ^ 2)) - u ^ 7 * (-(14 * u))) / (7 * (1 - u ^ 2)) ^ 2) u := by
      have hnum : HasDerivAt (fun t : ℝ => t ^ 7) (7 * u ^ 6) u := by simpa using hasDerivAt_pow 7 u
      exact hnum.div hd_den (mul_ne_zero (by norm_num) h12)
    have hd_all := ((hd_p1.add hd_tail).const_mul 2).sub (hd1.sub hd2)
    have hval :
        2 * (1 + u ^ 2 + u ^ 4 +
          (7 * u ^ 6 * (7 * (1 - u ^ 2)) - u ^ 7 * (-(14 * u))) / (7 * (1 - u ^ 2)) ^ 2) -
          (1 / (1 + u) - (-1) / (1 - u)) =
        4 * u ^ 8 / (7 * (1 - u ^ 2) ^ 2) := by
      field_simp [h1u, h2u, h12]; ring
    rwa [hval] at hd_all
  have hg_cont : ContinuousOn g (Set.Ico 0 1) := fun u hu =>
    (hg_deriv u ⟨by linarith [hu.1], hu.2⟩).continuousAt.continuousWithinAt
  have hg_diff : DifferentiableOn ℝ g (interior (Set.Ico 0 1)) := fun u hu =>
    (hg_deriv u ⟨by linarith [(interior_subset hu).1], (interior_subset hu).2⟩).differentiableAt.differentiableWithinAt
  have hg_nonneg : ∀ u ∈ interior (Set.Ico 0 1), 0 ≤ deriv g u := by
    intro u hu
    rw [(hg_deriv u ⟨by linarith [(interior_subset hu).1], (interior_subset hu).2⟩).deriv]
    positivity
  have hmono : MonotoneOn g (Set.Ico 0 1) :=
    monotoneOn_of_deriv_nonneg (convex_Ico 0 1) hg_cont hg_diff hg_nonneg
  have hxR : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
  set u : ℝ := ((x : ℝ) - 1) / ((x : ℝ) + 1)
  have hu_nn : 0 ≤ u := div_nonneg (by linarith) (by linarith)
  have hu_lt : u < 1 := by rw [div_lt_one (by linarith)]; linarith
  have hg0_le := hmono (show (0 : ℝ) ∈ Set.Ico 0 1 by simp) ⟨hu_nn, hu_lt⟩ hu_nn
  have hg0 : g 0 = 0 := by simp [g]
  have hlog_eq : Real.log (1 + u) - Real.log (1 - u) = Real.log (x : ℝ) := by
    have h1u : 0 < 1 + u := by linarith
    have h2u : 0 < 1 - u := by linarith
    rw [← Real.log_div (ne_of_gt h1u) (ne_of_gt h2u)]
    congr 1; dsimp [u]
    have hx1_ne : (x : ℝ) + 1 ≠ 0 := by linarith
    field_simp [hx1_ne]; ring
  have hcast :
      ((2 * (((x - 1) / (x + 1)) +
        ((x - 1) / (x + 1)) ^ 3 / 3 +
        ((x - 1) / (x + 1)) ^ 5 / 5 +
        ((x - 1) / (x + 1)) ^ 7 / (7 * (1 - ((x - 1) / (x + 1)) ^ 2))) : ℚ) : ℝ) =
      2 * (u + u ^ 3 / 3 + u ^ 5 / 5 + u ^ 7 / (7 * (1 - u ^ 2))) := by
    push_cast; rfl
  rw [hg0] at hg0_le; dsimp [g] at hg0_le; rw [hlog_eq, ← hcast] at hg0_le; linarith

private lemma log_gt_of_lower (x q : ℚ) (hx : 1 ≤ x)
    (h : q < 2 * ∑ i ∈ Finset.range 8, ((x - 1) / (x + 1)) ^ (2 * i + 1) / (2 * i + 1 : ℚ)) :
    (q : ℝ) < Real.log (x : ℝ) :=
  lt_of_lt_of_le (by exact_mod_cast h) (log_lower_le_real_log x hx)

private lemma log_lt_of_upper (x q : ℚ) (hx : 1 ≤ x)
    (h : 2 * (((x - 1) / (x + 1)) + ((x - 1) / (x + 1)) ^ 3 / 3 +
      ((x - 1) / (x + 1)) ^ 5 / 5 +
      ((x - 1) / (x + 1)) ^ 7 / (7 * (1 - ((x - 1) / (x + 1)) ^ 2))) < q) :
    Real.log (x : ℝ) < (q : ℝ) :=
  lt_of_le_of_lt (log_upper_ge_real_log x hx) (by exact_mod_cast h)

private lemma log_two_gt_693147 : (693147 / 1000000 : ℝ) < Real.log (2 : ℝ) := by
  simpa using log_gt_of_lower 2 (693147 / 1000000) (by norm_num) (by decide +kernel)

private lemma log_two_lt_6932 : Real.log (2 : ℝ) < (6932 / 10000 : ℝ) := by
  simpa using log_lt_of_upper 2 (6932 / 10000) (by norm_num) (by decide +kernel)

private lemma log_three_lt_10987 : Real.log (3 : ℝ) < (10987 / 10000 : ℝ) := by
  have h32 : Real.log ((3 / 2 : ℚ) : ℝ) < (4055 / 10000 : ℝ) := by
    simpa using log_lt_of_upper (3 / 2) (4055 / 10000) (by norm_num) (by decide +kernel)
  have h3 : (3 : ℝ) = 2 * ((3 / 2 : ℚ) : ℝ) := by push_cast; norm_num
  rw [h3, Real.log_mul (by norm_num) (by push_cast; norm_num)]
  linarith [log_two_lt_6932, h32]

private lemma log_six_lt_1792 : Real.log (6 : ℝ) < (1792 / 1000 : ℝ) := by
  have h6 : (6 : ℝ) = 2 * 3 := by norm_num
  rw [h6, Real.log_mul (by norm_num) (by norm_num)]
  linarith [log_two_lt_6932, log_three_lt_10987]

private lemma log_twelve_lt_2486 : Real.log ((12 : ℕ) : ℝ) < (2486 / 1000 : ℝ) := by
  have h12 : ((12 : ℕ) : ℝ) = (2 : ℝ) ^ 2 * 3 := by norm_num
  rw [h12, Real.log_mul (by positivity) (by norm_num), Real.log_pow]
  push_cast; linarith [log_two_lt_6932, log_three_lt_10987]

private lemma log_42_lt_3738 : Real.log ((42 : ℕ) : ℝ) < (3738 / 1000 : ℝ) := by
  have h21 : Real.log ((21 / 16 : ℚ) : ℝ) < (272 / 1000 : ℝ) := by
    simpa using log_lt_of_upper (21 / 16) (272 / 1000) (by norm_num) (by decide +kernel)
  have h42 : ((42 : ℕ) : ℝ) = (2 : ℝ) ^ 5 * ((21 / 16 : ℚ) : ℝ) := by push_cast; norm_num
  rw [h42, Real.log_mul (by positivity) (by push_cast; norm_num), Real.log_pow]
  push_cast; linarith [log_two_lt_6932, h21]

private lemma log_324_lt_5782 : Real.log ((324 : ℕ) : ℝ) < (5782 / 1000 : ℝ) := by
  have h324 : ((324 : ℕ) : ℝ) = (2 : ℝ) ^ 2 * (3 : ℝ) ^ 4 := by norm_num
  rw [h324, Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
  push_cast; linarith [log_two_lt_6932, log_three_lt_10987]

private lemma log_32000_lt_10375 : Real.log ((32000 : ℕ) : ℝ) < (10375 / 1000 : ℝ) := by
  have h125 : Real.log ((125 / 64 : ℚ) : ℝ) < (6695 / 10000 : ℝ) := by
    simpa using log_lt_of_upper (125 / 64) (6695 / 10000) (by norm_num) (by decide +kernel)
  have h32000 : ((32000 : ℕ) : ℝ) = (2 : ℝ) ^ 14 * ((125 / 64 : ℚ) : ℝ) := by push_cast; norm_num
  rw [h32000, Real.log_mul (by positivity) (by push_cast; norm_num), Real.log_pow]
  push_cast; linarith [log_two_lt_6932, h125]

private lemma log_112_gt_4718 : (4718 / 1000 : ℝ) < Real.log (112 : ℝ) := by
  have h74 : (559118 / 1000000 : ℝ) < Real.log ((7 / 4 : ℚ) : ℝ) := by
    simpa using log_gt_of_lower (7 / 4) (559118 / 1000000) (by norm_num) (by decide +kernel)
  have h112 : (112 : ℝ) = (2 : ℝ) ^ 6 * ((7 / 4 : ℚ) : ℝ) := by push_cast; norm_num
  rw [h112, Real.log_mul (by positivity) (by push_cast; norm_num), Real.log_pow]
  push_cast; linarith [log_two_gt_693147, h74]

private lemma log_114_gt_4736 : (4736 / 1000 : ℝ) < Real.log (114 : ℝ) := by
  have h57 : (577118 / 1000000 : ℝ) < Real.log ((57 / 32 : ℚ) : ℝ) := by
    simpa using log_gt_of_lower (57 / 32) (577118 / 1000000) (by norm_num) (by decide +kernel)
  have h114 : (114 : ℝ) = (2 : ℝ) ^ 6 * ((57 / 32 : ℚ) : ℝ) := by push_cast; norm_num
  rw [h114, Real.log_mul (by positivity) (by push_cast; norm_num), Real.log_pow]
  push_cast; linarith [log_two_gt_693147, h57]

private lemma log_500_div_251_gt_689 : (689 / 1000 : ℝ) < Real.log ((500 / 251 : ℚ) : ℝ) := by
  simpa using log_gt_of_lower (500 / 251) (689 / 1000) (by norm_num) (by decide +kernel)

private lemma harmonic_ge_log_add_533 {z : ℕ} (hz : 11 ≤ z) :
    Real.log (z : ℝ) + 533 / 1000 ≤ ∑ i ∈ Finset.Icc 1 z, (1 : ℝ) / (i : ℝ) := by
  have hico : ∀ n : ℕ, 12 ≤ n →
      Real.log (n : ℝ) + 533 / 1000 ≤ ∑ i ∈ Finset.Ico 1 n, (1 : ℝ) / (i : ℝ) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base =>
      have hsum : ∑ i ∈ (Finset.Ico 1 12 : Finset ℕ), (1 : ℝ) / (i : ℝ) = 83711 / 27720 := by
        have hset : (Finset.Ico 1 12 : Finset ℕ) = {1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11} := by decide
        rw [hset]; norm_num
      linarith [log_twelve_lt_2486]
    | succ n hn ih =>
      have hn1 : 1 ≤ n := by omega
      have hstep : Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ) ≤ (1 : ℝ) / (n : ℝ) := by
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
        have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
        rw [← Real.log_div (ne_of_gt hn1_pos) (ne_of_gt hn_pos)]
        have hle := Real.log_le_sub_one_of_pos (div_pos hn1_pos hn_pos)
        have heq : ((n + 1 : ℕ) : ℝ) / (n : ℝ) - 1 = (1 : ℝ) / (n : ℝ) := by
          push_cast; field_simp [ne_of_gt hn_pos]; ring
        linarith
      have hset : Finset.Ico 1 (n + 1) = insert n (Finset.Ico 1 n) := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      have hnm : n ∉ Finset.Ico 1 n := by simp only [Finset.mem_Ico]; omega
      rw [hset, Finset.sum_insert hnm]; linarith
  have h1 := hico (z + 1) (by omega)
  have hico_eq : Finset.Ico 1 (z + 1) = Finset.Icc 1 z := by
    ext x; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
  rw [hico_eq] at h1
  have hlog_le : Real.log (z : ℝ) ≤ Real.log ((z + 1 : ℕ) : ℝ) :=
    Real.log_le_log (by exact_mod_cast (show 0 < z by omega))
      (by exact_mod_cast (show z ≤ z + 1 by omega))
  linarith

private lemma harmonic_Ioc_ge_log {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    Real.log (((b + 1 : ℕ) : ℝ) / ((a + 1 : ℕ) : ℝ)) ≤
      ∑ j ∈ Finset.Ioc a b, (1 : ℝ) / (j : ℝ) := by
  induction b, hab using Nat.le_induction with
  | base =>
    have ha1_pos : (0 : ℝ) < ((a + 1 : ℕ) : ℝ) := by positivity
    rw [div_self (ne_of_gt ha1_pos), Real.log_one]; simp
  | succ b hab ih =>
    have hb1_pos : (0 : ℝ) < ((b + 1 : ℕ) : ℝ) := by positivity
    have hb2_pos : (0 : ℝ) < ((b + 2 : ℕ) : ℝ) := by positivity
    have ha1_pos : (0 : ℝ) < ((a + 1 : ℕ) : ℝ) := by positivity
    have hstep :
        Real.log (((b + 2 : ℕ) : ℝ) / ((a + 1 : ℕ) : ℝ)) -
          Real.log (((b + 1 : ℕ) : ℝ) / ((a + 1 : ℕ) : ℝ)) ≤
          (1 : ℝ) / ((b + 1 : ℕ) : ℝ) := by
      rw [Real.log_div (ne_of_gt hb2_pos) (ne_of_gt ha1_pos),
        Real.log_div (ne_of_gt hb1_pos) (ne_of_gt ha1_pos)]
      have hdiff :
          Real.log ((b + 2 : ℕ) : ℝ) - Real.log ((a + 1 : ℕ) : ℝ) -
            (Real.log ((b + 1 : ℕ) : ℝ) - Real.log ((a + 1 : ℕ) : ℝ)) =
          Real.log (((b + 2 : ℕ) : ℝ) / ((b + 1 : ℕ) : ℝ)) := by
        rw [Real.log_div (ne_of_gt hb2_pos) (ne_of_gt hb1_pos)]; ring
      rw [hdiff]
      have hle := Real.log_le_sub_one_of_pos (div_pos hb2_pos hb1_pos)
      have heq : ((b + 2 : ℕ) : ℝ) / ((b + 1 : ℕ) : ℝ) - 1 = (1 : ℝ) / ((b + 1 : ℕ) : ℝ) := by
        push_cast; field_simp [ne_of_gt hb1_pos]; ring
      linarith
    have hset : Finset.Ioc a (b + 1) = insert (b + 1) (Finset.Ioc a b) := by
      ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
    have hnm : b + 1 ∉ Finset.Ioc a b := by simp only [Finset.mem_Ioc]; omega
    rw [hset, Finset.sum_insert hnm]; linarith

private lemma primeFactors_mul_two_pow {c j : ℕ} (hc : 1 ≤ c) (hj : 1 ≤ j) :
    (2 ^ (c + 1) * j).primeFactors = (2 * j).primeFactors := by
  ext p; simp only [Nat.mem_primeFactors]
  constructor
  · rintro ⟨hp, hdvd, _⟩
    refine ⟨hp, ?_, by omega⟩
    rcases hp.dvd_mul.mp hdvd with h1 | h2
    · exact dvd_mul_of_dvd_left (hp.dvd_of_dvd_pow h1) j
    · exact dvd_mul_of_dvd_right h2 2
  · rintro ⟨hp, hdvd, _⟩
    refine ⟨hp, ?_, by positivity⟩
    rcases hp.dvd_mul.mp hdvd with h1 | h2
    · exact dvd_mul_of_dvd_left (dvd_pow h1 (by omega)) j
    · exact dvd_mul_of_dvd_right h2 (2 ^ (c + 1))

private lemma selbergG_ge_log_add_866 {z : ℕ} (hz : 1000 ≤ z) :
    Real.log (z : ℝ) + 866 / 1000 ≤
      ∑ r ∈ (open Classical in (Finset.Icc 1 z).filter Squarefree), (1 : ℝ) / (r.totient : ℝ) := by
  let sqfSet : ℕ → Finset ℕ := fun z => open Classical in (Finset.Icc 1 z).filter Squarefree
  let selbergG : ℕ → ℝ := fun z => ∑ r ∈ sqfSet z, (1 : ℝ) / (r.totient : ℝ)
  change Real.log (z : ℝ) + 866 / 1000 ≤ selbergG z
  classical
  set J2 := Finset.Ioc (z / 4) (z / 2)
  set A0 := Finset.Icc 1 z
  set A1 := J2.image (fun j => 4 * j)
  set A2 := J2.image (fun j => 8 * j)
  set A3 := J2.image (fun j => 16 * j)
  set A4 := J2.image (fun j => 32 * j)
  set A5 := J2.image (fun j => 64 * j)
  set A := A0 ∪ (A1 ∪ (A2 ∪ (A3 ∪ (A4 ∪ A5))))
  have hbounds_A : ∀ n ∈ A, 1 ≤ n ∧ n ≤ 32 * z := by
    intro n hn
    simp only [A, A0, A1, A2, A3, A4, A5, J2, Finset.mem_union, Finset.mem_Icc,
      Finset.mem_image, Finset.mem_Ioc] at hn
    rcases hn with h | ⟨j, ⟨_, _⟩, rfl⟩ | ⟨j, ⟨_, _⟩, rfl⟩ | ⟨j, ⟨_, _⟩, rfl⟩ |
      ⟨j, ⟨_, _⟩, rfl⟩ | ⟨j, ⟨_, _⟩, rfl⟩ <;> omega
  have hmaps : ∀ n ∈ A, (∏ p ∈ n.primeFactors, p) ∈ sqfSet z := by
    intro n hn
    simp only [A, A0, A1, A2, A3, A4, A5, J2, Finset.mem_union, Finset.mem_Icc,
      Finset.mem_image, Finset.mem_Ioc] at hn
    rcases hn with ⟨h1, h2⟩ | ⟨j, ⟨hj1, hj2⟩, rfl⟩ | ⟨j, ⟨hj1, hj2⟩, rfl⟩ |
      ⟨j, ⟨hj1, hj2⟩, rfl⟩ | ⟨j, ⟨hj1, hj2⟩, rfl⟩ | ⟨j, ⟨hj1, hj2⟩, rfl⟩
    · exact radical_mem_sqfSet h1 h2
    · rw [show (4 * j).primeFactors = (2 * j).primeFactors by
        simpa using primeFactors_mul_two_pow (c := 1) (by omega) (by omega)]
      exact radical_mem_sqfSet (by omega) (by omega)
    · rw [show (8 * j).primeFactors = (2 * j).primeFactors by
        simpa using primeFactors_mul_two_pow (c := 2) (by omega) (by omega)]
      exact radical_mem_sqfSet (by omega) (by omega)
    · rw [show (16 * j).primeFactors = (2 * j).primeFactors by
        simpa using primeFactors_mul_two_pow (c := 3) (by omega) (by omega)]
      exact radical_mem_sqfSet (by omega) (by omega)
    · rw [show (32 * j).primeFactors = (2 * j).primeFactors by
        simpa using primeFactors_mul_two_pow (c := 4) (by omega) (by omega)]
      exact radical_mem_sqfSet (by omega) (by omega)
    · rw [show (64 * j).primeFactors = (2 * j).primeFactors by
        simpa using primeFactors_mul_two_pow (c := 5) (by omega) (by omega)]
      exact radical_mem_sqfSet (by omega) (by omega)
  have hA_le_G : ∑ n ∈ A, (1 : ℝ) / (n : ℝ) ≤ selbergG z := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]; dsimp only [selbergG]
    refine Finset.sum_le_sum fun r hr => ?_
    have hr_sqf : Squarefree r := (mem_sqfSet.mp hr).2.2
    have hsub :
        A.filter (fun n => (∏ p ∈ n.primeFactors, p) = r) ⊆
          (Finset.Icc 1 (32 * z)).filter (fun n => ∀ p : ℕ, p.Prime → (p ∣ n ↔ p ∣ r)) := by
      intro n hn
      simp only [Finset.mem_filter, Finset.mem_Icc] at hn ⊢
      have hnb := hbounds_A n hn.1
      refine ⟨hnb, fun p hp => ?_⟩
      rw [← hn.2]; exact (prime_dvd_radical_iff (by omega) hp).symm
    exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity))
      (sum_same_rad_le_inv_totient r (32 * z) hr_sqf)
  have hd0 : Disjoint A0 (A1 ∪ (A2 ∪ (A3 ∪ (A4 ∪ A5)))) := by
    refine Finset.disjoint_left.mpr fun n hn0 hn1 => ?_
    simp only [A0, A1, A2, A3, A4, A5, J2, Finset.mem_Icc, Finset.mem_union,
      Finset.mem_image, Finset.mem_Ioc] at hn0 hn1
    rcases hn1 with ⟨j, ⟨_, _⟩, rfl⟩ | ⟨j, ⟨_, _⟩, rfl⟩ | ⟨j, ⟨_, _⟩, rfl⟩ |
      ⟨j, ⟨_, _⟩, rfl⟩ | ⟨j, ⟨_, _⟩, rfl⟩ <;> omega
  have hd1 : Disjoint A1 (A2 ∪ (A3 ∪ (A4 ∪ A5))) := by
    refine Finset.disjoint_left.mpr fun n hn0 hn1 => ?_
    simp only [A1, A2, A3, A4, A5, J2, Finset.mem_union, Finset.mem_image, Finset.mem_Ioc] at hn0 hn1
    obtain ⟨j0, ⟨_, _⟩, rfl⟩ := hn0
    rcases hn1 with ⟨j, ⟨_, _⟩, h⟩ | ⟨j, ⟨_, _⟩, h⟩ | ⟨j, ⟨_, _⟩, h⟩ | ⟨j, ⟨_, _⟩, h⟩ <;> omega
  have hd2 : Disjoint A2 (A3 ∪ (A4 ∪ A5)) := by
    refine Finset.disjoint_left.mpr fun n hn0 hn1 => ?_
    simp only [A2, A3, A4, A5, J2, Finset.mem_union, Finset.mem_image, Finset.mem_Ioc] at hn0 hn1
    obtain ⟨j0, ⟨_, _⟩, rfl⟩ := hn0
    rcases hn1 with ⟨j, ⟨_, _⟩, h⟩ | ⟨j, ⟨_, _⟩, h⟩ | ⟨j, ⟨_, _⟩, h⟩ <;> omega
  have hd3 : Disjoint A3 (A4 ∪ A5) := by
    refine Finset.disjoint_left.mpr fun n hn0 hn1 => ?_
    simp only [A3, A4, A5, J2, Finset.mem_union, Finset.mem_image, Finset.mem_Ioc] at hn0 hn1
    obtain ⟨j0, ⟨_, _⟩, rfl⟩ := hn0
    rcases hn1 with ⟨j, ⟨_, _⟩, h⟩ | ⟨j, ⟨_, _⟩, h⟩ <;> omega
  have hd4 : Disjoint A4 A5 := by
    refine Finset.disjoint_left.mpr fun n hn0 hn1 => ?_
    simp only [A4, A5, J2, Finset.mem_image, Finset.mem_Ioc] at hn0 hn1
    obtain ⟨j0, ⟨_, _⟩, rfl⟩ := hn0; obtain ⟨j, ⟨_, _⟩, h⟩ := hn1; omega
  have hsum_img : ∀ c : ℕ, 0 < c →
      ∑ n ∈ J2.image (fun j => c * j), (1 : ℝ) / (n : ℝ) =
        ((1 : ℝ) / (c : ℝ)) * ∑ j ∈ J2, (1 : ℝ) / (j : ℝ) := by
    intro c hc
    have hinj : Set.InjOn (fun j : ℕ => c * j) J2 := fun x _ y _ hxy => Nat.eq_of_mul_eq_mul_left hc hxy
    rw [Finset.sum_image hinj, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_; push_cast; ring
  have hA_eq :
      ∑ n ∈ A, (1 : ℝ) / (n : ℝ) =
        (∑ i ∈ Finset.Icc 1 z, (1 : ℝ) / (i : ℝ)) +
        (31 / 64 : ℝ) * ∑ j ∈ J2, (1 : ℝ) / (j : ℝ) := by
    dsimp only [A]
    rw [Finset.sum_union hd0, Finset.sum_union hd1, Finset.sum_union hd2,
      Finset.sum_union hd3, Finset.sum_union hd4]
    dsimp only [A0, A1, A2, A3, A4, A5]
    rw [hsum_img 4 (by omega), hsum_img 8 (by omega), hsum_img 16 (by omega),
      hsum_img 32 (by omega), hsum_img 64 (by omega)]
    push_cast; ring
  have hH0 : Real.log (z : ℝ) + 533 / 1000 ≤ ∑ i ∈ Finset.Icc 1 z, (1 : ℝ) / (i : ℝ) :=
    harmonic_ge_log_add_533 (by omega)
  have hJ2_ge : (689 / 1000 : ℝ) ≤ ∑ j ∈ J2, (1 : ℝ) / (j : ℝ) := by
    have h1 := harmonic_Ioc_ge_log (a := z / 4) (b := z / 2) (by omega) (by omega)
    have hfrac_le : ((500 / 251 : ℚ) : ℝ) ≤ (((z / 2 + 1 : ℕ) : ℝ) / ((z / 4 + 1 : ℕ) : ℝ)) := by
      have hden_pos : (0 : ℝ) < ((z / 4 + 1 : ℕ) : ℝ) := by positivity
      rw [le_div_iff₀ hden_pos]
      have hR : (500 : ℝ) * ((z / 4 + 1 : ℕ) : ℝ) ≤ (251 : ℝ) * ((z / 2 + 1 : ℕ) : ℝ) := by
        exact_mod_cast (show 500 * (z / 4 + 1) ≤ 251 * (z / 2 + 1) by omega)
      push_cast at hR ⊢; linarith
    have hlog_le : Real.log ((500 / 251 : ℚ) : ℝ) ≤
        Real.log (((z / 2 + 1 : ℕ) : ℝ) / ((z / 4 + 1 : ℕ) : ℝ)) :=
      Real.log_le_log (by push_cast; norm_num) hfrac_le
    linarith [log_500_div_251_gt_689]
  linarith

private lemma prod_primeFactors_eq_of_squarefree {a : ℕ} (ha : Squarefree a) :
    ∏ p ∈ a.primeFactors, p = a := by
  induction a using Nat.strong_induction_on with
  | h a ih =>
    by_cases ha1 : a = 1
    · subst ha1; simp [Nat.primeFactors_one]
    · obtain ⟨p, hp, ⟨a1, rfl⟩⟩ := Nat.exists_prime_and_dvd ha1
      have ha1_ne : a1 ≠ 0 := right_ne_zero_of_mul ha.ne_zero
      have ha1_pos : 0 < a1 := Nat.pos_of_ne_zero ha1_ne
      have hcop : Nat.Coprime p a1 := coprime_of_squarefree_mul ha
      have hsq1 : Squarefree a1 := squarefree_of_dvd ha (dvd_mul_left a1 p)
      have hdisj : Disjoint p.primeFactors a1.primeFactors := by
        refine Finset.disjoint_left.mpr fun q hqp hqa1 => ?_
        have hq : q.Prime := Nat.prime_of_mem_primeFactors hqp
        have hqg : q ∣ Nat.gcd p a1 := Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hqp) (Nat.dvd_of_mem_primeFactors hqa1)
        rw [hcop.gcd_eq_one] at hqg; exact hq.not_dvd_one hqg
      rw [Nat.primeFactors_mul hp.ne_zero ha1_ne, Finset.prod_union hdisj, hp.primeFactors,
        Finset.prod_singleton, ih a1 (lt_mul_of_one_lt_left ha1_pos hp.one_lt) hsq1]

private lemma sum_powerset_prod (S : Finset ℕ) (g : ℕ → ℝ) :
    ∑ T ∈ S.powerset, ∏ p ∈ T, g p = ∏ p ∈ S, (1 + g p) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hdisj : Disjoint s.powerset (s.powerset.image (insert a)) := by
      refine Finset.disjoint_left.mpr fun T hT1 hT2 => ?_
      simp only [Finset.mem_powerset, Finset.mem_image] at hT1 hT2
      obtain ⟨U, _, rfl⟩ := hT2; exact ha (hT1 (Finset.mem_insert_self a U))
    have hinj : Set.InjOn (insert a) (s.powerset : Set (Finset ℕ)) := by
      intro U hU V hV hUV
      simp only [Finset.mem_coe, Finset.mem_powerset] at hU hV
      have he1 : (insert a U).erase a = U := Finset.erase_insert (fun h => ha (hU h))
      have he2 : (insert a V).erase a = V := Finset.erase_insert (fun h => ha (hV h))
      rw [← he1, ← he2, hUV]
    rw [Finset.powerset_insert, Finset.sum_union hdisj, Finset.sum_image hinj,
      Finset.prod_insert ha, ← ih]
    have hsum_img : ∑ T ∈ s.powerset, ∏ p ∈ insert a T, g p =
        g a * ∑ T ∈ s.powerset, ∏ p ∈ T, g p := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun T hT => Finset.prod_insert (fun h => ha (Finset.mem_powerset.mp hT h))
    rw [hsum_img]; ring

private lemma sum_divisors_id_div_totient {r : ℕ} (hr : Squarefree r) :
    ∑ d ∈ r.divisors, (d : ℝ) / (r.totient : ℝ) =
      ∑ a ∈ r.divisors, ((2 : ℝ) ^ a.primeFactors.card) / (a.totient : ℝ) := by
  induction r using Nat.strong_induction_on with
  | h r ih =>
    by_cases hr1 : r = 1
    · subst hr1; simp [Nat.primeFactors_one]
    · obtain ⟨p, hp, ⟨r1, rfl⟩⟩ := Nat.exists_prime_and_dvd hr1
      have hr1_ne : r1 ≠ 0 := right_ne_zero_of_mul hr.ne_zero
      have hr1_pos : 0 < r1 := Nat.pos_of_ne_zero hr1_ne
      have hcop : Nat.Coprime p r1 := coprime_of_squarefree_mul hr
      have hsq1 : Squarefree r1 := squarefree_of_dvd hr (dvd_mul_left r1 p)
      have hih := ih r1 (lt_mul_of_one_lt_left hr1_pos hp.one_lt) hsq1
      have hp_ge2 : 2 ≤ p := hp.two_le
      have hp1_ne : ((p - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show p - 1 ≠ 0 by omega)
      have hp1_cast : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by exact_mod_cast Nat.cast_sub (show 1 ≤ p by omega)
      have hlhs :
          ∑ d ∈ (p * r1).divisors, (d : ℝ) / ((p * r1).totient : ℝ) =
            ((1 + (p : ℝ)) / ((p - 1 : ℕ) : ℝ)) * ∑ d ∈ r1.divisors, (d : ℝ) / (r1.totient : ℝ) := by
        rw [divisors_eq_union_mul_prime hp hr1_ne hcop,
          Finset.sum_union (disjoint_divisors_mul_prime hp hcop),
          Finset.sum_image (fun x _ y _ hxy => Nat.eq_of_mul_eq_mul_left hp.pos hxy),
          Nat.totient_mul hcop, Nat.totient_prime hp, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun d _ => ?_; push_cast; ring
      have hrhs :
          ∑ a ∈ (p * r1).divisors, ((2 : ℝ) ^ a.primeFactors.card) / (a.totient : ℝ) =
            (1 + 2 / ((p - 1 : ℕ) : ℝ)) * ∑ a ∈ r1.divisors, ((2 : ℝ) ^ a.primeFactors.card) / (a.totient : ℝ) := by
        rw [divisors_eq_union_mul_prime hp hr1_ne hcop,
          Finset.sum_union (disjoint_divisors_mul_prime hp hcop),
          Finset.sum_image (fun x _ y _ hxy => Nat.eq_of_mul_eq_mul_left hp.pos hxy),
          Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a ha => ?_
        have ha_r1 : a ∣ r1 := (Nat.mem_divisors.mp ha).1
        have ha_ne : a ≠ 0 := Nat.ne_of_gt (Nat.pos_of_dvd_of_pos ha_r1 hr1_pos)
        have hcop_pa : Nat.Coprime p a := hcop.coprime_dvd_right ha_r1
        have hdisj : Disjoint p.primeFactors a.primeFactors := by
          refine Finset.disjoint_left.mpr fun q hqp hqa => ?_
          have hq : q.Prime := Nat.prime_of_mem_primeFactors hqp
          have hqg : q ∣ Nat.gcd p a := Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hqp) (Nat.dvd_of_mem_primeFactors hqa)
          rw [hcop_pa.gcd_eq_one] at hqg; exact hq.not_dvd_one hqg
        rw [Nat.primeFactors_mul hp.ne_zero ha_ne, Finset.card_union_of_disjoint hdisj,
          hp.primeFactors, Finset.card_singleton, pow_add, pow_one,
          Nat.totient_mul hcop_pa, Nat.totient_prime hp]
        push_cast; ring
      rw [hlhs, hrhs, hih]; congr 1
      rw [hp1_cast] at hp1_ne ⊢; field_simp [hp1_ne]; ring

private lemma two_pow_div_mul_totient_eq_prod {a : ℕ} (ha : Squarefree a) :
    ((2 : ℝ) ^ a.primeFactors.card) / ((a : ℝ) * (a.totient : ℝ)) =
      ∏ p ∈ a.primeFactors, (2 : ℝ) / ((p : ℝ) * ((p - 1 : ℕ) : ℝ)) := by
  induction a using Nat.strong_induction_on with
  | h a ih =>
    by_cases ha1 : a = 1
    · subst ha1; simp [Nat.primeFactors_one]
    · obtain ⟨p, hp, ⟨a1, rfl⟩⟩ := Nat.exists_prime_and_dvd ha1
      have ha1_ne : a1 ≠ 0 := right_ne_zero_of_mul ha.ne_zero
      have ha1_pos : 0 < a1 := Nat.pos_of_ne_zero ha1_ne
      have hcop : Nat.Coprime p a1 := coprime_of_squarefree_mul ha
      have hsq1 : Squarefree a1 := squarefree_of_dvd ha (dvd_mul_left a1 p)
      have hdisj : Disjoint p.primeFactors a1.primeFactors := by
        refine Finset.disjoint_left.mpr fun q hqp hqa1 => ?_
        have hq : q.Prime := Nat.prime_of_mem_primeFactors hqp
        have hqg : q ∣ Nat.gcd p a1 := Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hqp) (Nat.dvd_of_mem_primeFactors hqa1)
        rw [hcop.gcd_eq_one] at hqg; exact hq.not_dvd_one hqg
      rw [Nat.primeFactors_mul hp.ne_zero ha1_ne, Finset.card_union_of_disjoint hdisj,
        Finset.prod_union hdisj, hp.primeFactors, Finset.card_singleton, Finset.prod_singleton,
        pow_add, pow_one, Nat.totient_mul hcop, Nat.totient_prime hp,
        ← ih a1 (lt_mul_of_one_lt_left ha1_pos hp.one_lt) hsq1]
      push_cast; ring

private lemma sum_telescope_inv_mul_sub (z : ℕ) :
    ∑ n ∈ Finset.Icc 17 z, (2 : ℝ) / ((n : ℝ) * ((n - 1 : ℕ) : ℝ)) ≤ 1 / 8 := by
  by_cases hz : z < 17
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]; norm_num
  · have htel : ∀ m : ℕ, 17 ≤ m →
        ∑ n ∈ Finset.Icc 17 m, (2 : ℝ) / ((n : ℝ) * ((n - 1 : ℕ) : ℝ)) = 1 / 8 - 2 / (m : ℝ) := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base =>
        have h17 : Finset.Icc 17 17 = {17} := by decide
        rw [h17, Finset.sum_singleton]; norm_num
      | succ m hm ih =>
        have hset : Finset.Icc 17 (m + 1) = insert (m + 1) (Finset.Icc 17 m) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnm : m + 1 ∉ Finset.Icc 17 m := by simp only [Finset.mem_Icc]; omega
        rw [hset, Finset.sum_insert hnm, ih]
        have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
        have hm1_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        have hsub_eq : ((m + 1 - 1 : ℕ) : ℝ) = (m : ℝ) := by
          have : m + 1 - 1 = m := by omega
          rw [this]
        rw [hsub_eq]; push_cast at hm1_ne ⊢; field_simp [hm_ne, hm1_ne]; ring
    rw [htel z (by omega)]
    have hnn : (0 : ℝ) ≤ 2 / (z : ℝ) := by positivity
    linarith

private lemma exp_one_eighth_le : Real.exp (1 / 8 : ℝ) ≤ (80 / 79 : ℝ) ^ 10 := by
  have h1 : (79 / 80 : ℝ) ≤ Real.exp (-(1 / 80 : ℝ)) := by linarith [Real.add_one_le_exp (-(1 / 80 : ℝ))]
  have hpow : (79 / 80 : ℝ) ^ 10 ≤ (Real.exp (-(1 / 80 : ℝ))) ^ 10 := pow_le_pow_left₀ (by norm_num) h1 10
  have hexp : (Real.exp (-(1 / 80 : ℝ))) ^ 10 = Real.exp (-(1 / 8 : ℝ)) := by
    rw [← Real.exp_nat_mul]; congr 1; norm_num
  rw [hexp, Real.exp_neg] at hpow
  have hmul : (79 / 80 : ℝ) ^ 10 * Real.exp (1 / 8 : ℝ) ≤ 1 := by
    have hpos : (0 : ℝ) < Real.exp (1 / 8 : ℝ) := Real.exp_pos _
    have h := mul_le_mul_of_nonneg_right hpow (le_of_lt hpos)
    rwa [inv_mul_cancel₀ (ne_of_gt hpos)] at h
  have hinv : (80 / 79 : ℝ) ^ 10 * ((79 / 80 : ℝ) ^ 10 * Real.exp (1 / 8 : ℝ)) = Real.exp (1 / 8 : ℝ) := by ring
  have h2 := mul_le_mul_of_nonneg_left hmul (show (0 : ℝ) ≤ (80 / 79 : ℝ) ^ 10 by positivity)
  linarith

private lemma sum_sqf_two_pow_div_mul_totient_le (z : ℕ) :
    ∑ a ∈ (open Classical in (Finset.Icc 1 z).filter Squarefree),
      ((2 : ℝ) ^ a.primeFactors.card) / ((a : ℝ) * (a.totient : ℝ)) ≤ 18 / 5 := by
  let sqfSet : ℕ → Finset ℕ := fun z => open Classical in (Finset.Icc 1 z).filter Squarefree
  change ∑ a ∈ sqfSet z, ((2 : ℝ) ^ a.primeFactors.card) / ((a : ℝ) * (a.totient : ℝ)) ≤ 18 / 5
  classical
  let g : ℕ → ℝ := fun p => (2 : ℝ) / ((p : ℝ) * ((p - 1 : ℕ) : ℝ))
  set Pz := (Finset.Icc 1 z).filter Nat.Prime
  have hterm :
      ∑ a ∈ sqfSet z, ((2 : ℝ) ^ a.primeFactors.card) / ((a : ℝ) * (a.totient : ℝ)) =
        ∑ a ∈ sqfSet z, ∏ p ∈ a.primeFactors, g p :=
    Finset.sum_congr rfl fun a ha => two_pow_div_mul_totient_eq_prod (mem_sqfSet.mp ha).2.2
  have hinj : Set.InjOn (fun a : ℕ => a.primeFactors) (sqfSet z) := by
    intro a ha b hb hab
    dsimp only at hab
    rw [← prod_primeFactors_eq_of_squarefree (mem_sqfSet.mp ha).2.2,
      ← prod_primeFactors_eq_of_squarefree (mem_sqfSet.mp hb).2.2, hab]
  have hsub_pow : (sqfSet z).image (fun a => a.primeFactors) ⊆ Pz.powerset := by
    intro T hT
    simp only [Finset.mem_image, Finset.mem_powerset] at hT ⊢
    obtain ⟨a, ha, rfl⟩ := hT
    intro p hp
    have ha_info := mem_sqfSet.mp ha
    have hp_pr : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp_le : p ≤ z := le_trans (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp)) ha_info.2.1
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp_pr.pos, hp_le⟩, hp_pr⟩
  have hle_prod : ∑ a ∈ sqfSet z, ∏ p ∈ a.primeFactors, g p ≤ ∏ p ∈ Pz, (1 + g p) := by
    rw [← Finset.sum_image (f := fun T : Finset ℕ => ∏ p ∈ T, g p) hinj]
    exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub_pow fun T _ _ =>
      Finset.prod_nonneg fun p _ => by dsimp [g]; positivity) (le_of_eq (sum_powerset_prod Pz g))
  set Plo := Pz.filter (fun p => p ≤ 13)
  set Phi := Pz.filter (fun p => ¬ p ≤ 13)
  have hsplit : Pz = Plo ∪ Phi := by ext p; simp only [Plo, Phi, Finset.mem_union, Finset.mem_filter]; tauto
  have hdisj_lh : Disjoint Plo Phi := Finset.disjoint_left.mpr fun p h1 h2 =>
    (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  have hPlo_sub : Plo ⊆ ({2, 3, 5, 7, 11, 13} : Finset ℕ) := by
    intro p hp
    simp only [Plo, Pz, Finset.mem_filter, Finset.mem_Icc] at hp
    have hp_pr : p.Prime := hp.1.2
    have h0 : p ≠ 0 := hp_pr.ne_zero
    have h1 : p ≠ 1 := hp_pr.ne_one
    have h4 : p ≠ 4 := fun h => by subst h; exact absurd hp_pr (by decide)
    have h6 : p ≠ 6 := fun h => by subst h; exact absurd hp_pr (by decide)
    have h8 : p ≠ 8 := fun h => by subst h; exact absurd hp_pr (by decide)
    have h9 : p ≠ 9 := fun h => by subst h; exact absurd hp_pr (by decide)
    have h10 : p ≠ 10 := fun h => by subst h; exact absurd hp_pr (by decide)
    have h12 : p ≠ 12 := fun h => by subst h; exact absurd hp_pr (by decide)
    simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  have hPlo_le : ∏ p ∈ Plo, (1 + g p) ≤ ∏ p ∈ ({2, 3, 5, 7, 11, 13} : Finset ℕ), (1 + g p) := by
    rw [← Finset.prod_sdiff hPlo_sub]
    refine le_mul_of_one_le_left (Finset.prod_nonneg fun p _ => by dsimp [g]; positivity) ?_
    calc
      (1 : ℝ) = ∏ _p ∈ ({2, 3, 5, 7, 11, 13} : Finset ℕ) \ Plo, (1 : ℝ) := by simp
      _ ≤ ∏ p ∈ ({2, 3, 5, 7, 11, 13} : Finset ℕ) \ Plo, (1 + g p) :=
        Finset.prod_le_prod (fun _ _ => by norm_num) fun p _ => by
          have hnn : 0 ≤ g p := by dsimp [g]; positivity
          linarith
  have hPhi_sub : Phi ⊆ Finset.Icc 17 z := by
    intro p hp
    simp only [Phi, Pz, Finset.mem_filter, Finset.mem_Icc] at hp ⊢
    have hp_pr : p.Prime := hp.1.2
    have h14 : p ≠ 14 := fun h => by subst h; exact absurd hp_pr (by decide)
    have h15 : p ≠ 15 := fun h => by subst h; exact absurd hp_pr (by decide)
    have h16 : p ≠ 16 := fun h => by subst h; exact absurd hp_pr (by decide)
    omega
  have hPhi_le : ∏ p ∈ Phi, (1 + g p) ≤ (80 / 79 : ℝ) ^ 10 := by
    have h1 : ∏ p ∈ Phi, (1 + g p) ≤ ∏ p ∈ Phi, Real.exp (g p) :=
      Finset.prod_le_prod (fun p _ => by dsimp [g]; positivity) fun p _ => by
        linarith [Real.add_one_le_exp (g p)]
    rw [← Real.exp_sum] at h1
    have hsum_le : ∑ p ∈ Phi, g p ≤ 1 / 8 :=
      le_trans (Finset.sum_le_sum_of_subset_of_nonneg hPhi_sub fun n _ _ => by dsimp [g]; positivity)
        (sum_telescope_inv_mul_sub z)
    exact le_trans h1 (le_trans (Real.exp_le_exp.mpr hsum_le) exp_one_eighth_le)
  have hnum_fin : (∏ p ∈ ({2, 3, 5, 7, 11, 13} : Finset ℕ), (1 + g p)) * (80 / 79 : ℝ) ^ 10 ≤ 18 / 5 := by
    dsimp [g]; norm_num
  have hPhi_nn : 0 ≤ ∏ p ∈ Phi, (1 + g p) := Finset.prod_nonneg fun p _ => by dsimp [g]; positivity
  have hprod_split : ∏ p ∈ Pz, (1 + g p) = (∏ p ∈ Plo, (1 + g p)) * (∏ p ∈ Phi, (1 + g p)) := by
    conv_lhs => rw [hsplit]
    exact Finset.prod_union hdisj_lh
  calc
    ∑ a ∈ sqfSet z, ((2 : ℝ) ^ a.primeFactors.card) / ((a : ℝ) * (a.totient : ℝ))
      = ∑ a ∈ sqfSet z, ∏ p ∈ a.primeFactors, g p := hterm
    _ ≤ ∏ p ∈ Pz, (1 + g p) := hle_prod
    _ = (∏ p ∈ Plo, (1 + g p)) * (∏ p ∈ Phi, (1 + g p)) := hprod_split
    _ ≤ (∏ p ∈ ({2, 3, 5, 7, 11, 13} : Finset ℕ), (1 + g p)) * (80 / 79 : ℝ) ^ 10 :=
        mul_le_mul hPlo_le hPhi_le hPhi_nn (by dsimp [g]; norm_num)
    _ ≤ 18 / 5 := hnum_fin

private lemma selbergLambda_abs_eq {z d : ℕ} (hz : 1 ≤ z)
    (hd : d ∈ (open Classical in (Finset.Icc 1 z).filter Squarefree)) :
    let mu : ℕ → ℤ := fun n => open Classical in if Squarefree n then (-1 : ℤ) ^ n.primeFactors.card else 0
    let sqfSet : ℕ → Finset ℕ := fun z => open Classical in (Finset.Icc 1 z).filter Squarefree
    let selbergG : ℕ → ℝ := fun z => ∑ r ∈ sqfSet z, (1 : ℝ) / (r.totient : ℝ)
    let selbergY : ℕ → ℕ → ℝ := fun z r => (mu r : ℝ) / ((r.totient : ℝ) * selbergG z)
    let selbergLambda : ℕ → ℕ → ℝ := fun z d =>
      (d : ℝ) * ∑ r ∈ (sqfSet z).filter (fun r => d ∣ r), (mu (r / d) : ℝ) * selbergY z r
    |selbergLambda z d| =
      (1 / selbergG z) * ∑ r ∈ (sqfSet z).filter (fun r => d ∣ r), (d : ℝ) / (r.totient : ℝ) := by
  intro mu sqfSet selbergG selbergY selbergLambda
  classical
  have hGpos : 0 < selbergG z := selbergG_pos hz
  have hd_pos : 0 < d := squarefree_pos_of_mem_sqfSet hd
  have hd_sqf : Squarefree d := (mem_sqfSet.mp hd).2.2
  have hsum_eq :
      selbergLambda z d =
        (mu d : ℝ) * ((1 / selbergG z) *
          ∑ r ∈ (sqfSet z).filter (fun r => d ∣ r), (d : ℝ) / (r.totient : ℝ)) := by
    dsimp only [selbergLambda, selbergY]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r hr => ?_
    simp only [Finset.mem_filter] at hr
    obtain ⟨t, rfl⟩ := hr.2
    have hr_sqf : Squarefree (d * t) := (mem_sqfSet.mp hr.1).2.2
    have hcop : Nat.Coprime d t := coprime_of_squarefree_mul hr_sqf
    have ht_sqf : Squarefree t := squarefree_of_dvd hr_sqf (dvd_mul_left t d)
    have hmumul : mu (d * t) = mu d * mu t := mu_mul_of_coprime hd_sqf ht_sqf hcop
    have hmut2 : (mu t : ℝ) ^ 2 = 1 := mu_sq_of_squarefree ht_sqf
    rw [Nat.mul_div_cancel_left t hd_pos, hmumul]; push_cast
    calc
      (d : ℝ) * ((mu t : ℝ) * (((mu d : ℝ) * (mu t : ℝ)) / (((d * t).totient : ℝ) * selbergG z)))
        = (mu d : ℝ) * ((mu t : ℝ) ^ 2) * ((1 / selbergG z) * ((d : ℝ) / ((d * t).totient : ℝ))) := by ring
      _ = (mu d : ℝ) * 1 * ((1 / selbergG z) * ((d : ℝ) / ((d * t).totient : ℝ))) := by rw [hmut2]
      _ = (mu d : ℝ) * ((1 / selbergG z) * ((d : ℝ) / ((d * t).totient : ℝ))) := by ring
  have hmu_abs : |(mu d : ℝ)| = 1 := by
    have hsq : |(mu d : ℝ)| ^ 2 = 1 := by rw [sq_abs]; exact mu_sq_of_squarefree hd_sqf
    nlinarith [abs_nonneg (mu d : ℝ)]
  have hnn : 0 ≤ (1 / selbergG z) * ∑ r ∈ (sqfSet z).filter (fun r => d ∣ r), (d : ℝ) / (r.totient : ℝ) :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity)
  rw [hsum_eq, abs_mul, hmu_abs, one_mul, abs_of_nonneg hnn]

private lemma selbergLambda_sum_abs_le {z : ℕ} (hz : 1 ≤ z) :
    let mu : ℕ → ℤ := fun n => open Classical in if Squarefree n then (-1 : ℤ) ^ n.primeFactors.card else 0
    let sqfSet : ℕ → Finset ℕ := fun z => open Classical in (Finset.Icc 1 z).filter Squarefree
    let selbergG : ℕ → ℝ := fun z => ∑ r ∈ sqfSet z, (1 : ℝ) / (r.totient : ℝ)
    let selbergY : ℕ → ℕ → ℝ := fun z r => (mu r : ℝ) / ((r.totient : ℝ) * selbergG z)
    let selbergLambda : ℕ → ℕ → ℝ := fun z d =>
      (d : ℝ) * ∑ r ∈ (sqfSet z).filter (fun r => d ∣ r), (mu (r / d) : ℝ) * selbergY z r
    ∑ d ∈ sqfSet z, |selbergLambda z d| ≤ ((18 / 5 : ℝ) * (z : ℝ)) / selbergG z := by
  intro mu sqfSet selbergG selbergY selbergLambda
  classical
  have hGpos : 0 < selbergG z := selbergG_pos hz
  have hfilt_div : ∀ r ∈ sqfSet z, (sqfSet z).filter (fun d => d ∣ r) = r.divisors := by
    intro r hr; ext d; simp only [Finset.mem_filter, Nat.mem_divisors]
    have hr_info := mem_sqfSet.mp hr
    constructor
    · rintro ⟨_, hdr⟩; exact ⟨hdr, by omega⟩
    · rintro ⟨hdr, _⟩
      exact ⟨mem_sqfSet.mpr ⟨Nat.pos_of_dvd_of_pos hdr (by omega),
        le_trans (Nat.le_of_dvd (by omega) hdr) hr_info.2.1, squarefree_of_dvd hr_info.2.2 hdr⟩, hdr⟩
  have hstep1 :
      ∑ d ∈ sqfSet z, |selbergLambda z d| =
        (1 / selbergG z) *
          ∑ d ∈ sqfSet z, ∑ r ∈ (sqfSet z).filter (fun r => d ∣ r), (d : ℝ) / (r.totient : ℝ) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun d hd => selbergLambda_abs_eq hz hd
  have hswap1 :
      ∑ d ∈ sqfSet z, ∑ r ∈ (sqfSet z).filter (fun r => d ∣ r), (d : ℝ) / (r.totient : ℝ) =
        ∑ r ∈ sqfSet z, ∑ d ∈ r.divisors, (d : ℝ) / (r.totient : ℝ) := by
    have h1 :
        ∑ d ∈ sqfSet z, ∑ r ∈ (sqfSet z).filter (fun r => d ∣ r), (d : ℝ) / (r.totient : ℝ) =
          ∑ d ∈ sqfSet z, ∑ r ∈ sqfSet z, if d ∣ r then (d : ℝ) / (r.totient : ℝ) else 0 :=
      Finset.sum_congr rfl fun d _ => Finset.sum_filter _ _
    rw [h1, Finset.sum_comm]
    exact Finset.sum_congr rfl fun r hr => by rw [← Finset.sum_filter, hfilt_div r hr]
  have hstep2 :
      ∑ r ∈ sqfSet z, ∑ d ∈ r.divisors, (d : ℝ) / (r.totient : ℝ) =
        ∑ r ∈ sqfSet z, ∑ a ∈ r.divisors, ((2 : ℝ) ^ a.primeFactors.card) / (a.totient : ℝ) :=
    Finset.sum_congr rfl fun r hr => sum_divisors_id_div_totient (mem_sqfSet.mp hr).2.2
  have hswap2 :
      ∑ r ∈ sqfSet z, ∑ a ∈ r.divisors, ((2 : ℝ) ^ a.primeFactors.card) / (a.totient : ℝ) =
        ∑ a ∈ sqfSet z,
          ((#{r ∈ sqfSet z | a ∣ r} : ℝ) * (((2 : ℝ) ^ a.primeFactors.card) / (a.totient : ℝ))) := by
    have h1 :
        ∑ r ∈ sqfSet z, ∑ a ∈ r.divisors, ((2 : ℝ) ^ a.primeFactors.card) / (a.totient : ℝ) =
          ∑ r ∈ sqfSet z, ∑ a ∈ sqfSet z,
            if a ∣ r then ((2 : ℝ) ^ a.primeFactors.card) / (a.totient : ℝ) else 0 :=
      Finset.sum_congr rfl fun r hr => by rw [← Finset.sum_filter, hfilt_div r hr]
    rw [h1, Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => by rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hcard_le : ∀ a ∈ sqfSet z, (#{r ∈ sqfSet z | a ∣ r} : ℝ) ≤ (z : ℝ) / (a : ℝ) := by
    intro a ha
    have ha_pos : 0 < a := squarefree_pos_of_mem_sqfSet ha
    have hsub : (sqfSet z).filter (fun r => a ∣ r) ⊆ (Finset.Icc 1 (z / a)).image (fun b => a * b) := by
      intro r hr
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_Icc] at hr ⊢
      obtain ⟨b, rfl⟩ := hr.2
      have hr_info := mem_sqfSet.mp hr.1
      exact ⟨b, ⟨Nat.pos_of_mul_pos_left (by omega : 0 < a * b),
        (Nat.le_div_iff_mul_le ha_pos).mpr (by rw [mul_comm]; exact hr_info.2.1)⟩, rfl⟩
    have hnat : #{r ∈ sqfSet z | a ∣ r} ≤ z / a := by
      calc
        #{r ∈ sqfSet z | a ∣ r} ≤ ((Finset.Icc 1 (z / a)).image (fun b => a * b)).card := Finset.card_le_card hsub
        _ ≤ (Finset.Icc 1 (z / a)).card := Finset.card_image_le
        _ = z / a := by simp only [Nat.card_Icc, Nat.add_sub_cancel]
    have hdiv : ((z / a : ℕ) : ℝ) ≤ (z : ℝ) / (a : ℝ) := by
      rw [le_div_iff₀ (by exact_mod_cast ha_pos : (0 : ℝ) < (a : ℝ))]
      exact_mod_cast Nat.div_mul_le_self z a
    exact le_trans (by exact_mod_cast hnat) hdiv
  have hinner_le :
      ∑ a ∈ sqfSet z,
          ((#{r ∈ sqfSet z | a ∣ r} : ℝ) * (((2 : ℝ) ^ a.primeFactors.card) / (a.totient : ℝ))) ≤
        (18 / 5 : ℝ) * (z : ℝ) := by
    calc
      ∑ a ∈ sqfSet z,
          ((#{r ∈ sqfSet z | a ∣ r} : ℝ) * (((2 : ℝ) ^ a.primeFactors.card) / (a.totient : ℝ)))
        ≤ ∑ a ∈ sqfSet z, (((z : ℝ) / (a : ℝ)) * (((2 : ℝ) ^ a.primeFactors.card) / (a.totient : ℝ))) :=
          Finset.sum_le_sum fun a ha => mul_le_mul_of_nonneg_right (hcard_le a ha) (by positivity)
      _ = (z : ℝ) * ∑ a ∈ sqfSet z, ((2 : ℝ) ^ a.primeFactors.card) / ((a : ℝ) * (a.totient : ℝ)) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => ?_; ring
      _ ≤ (z : ℝ) * (18 / 5 : ℝ) :=
          mul_le_mul_of_nonneg_left (sum_sqf_two_pow_div_mul_totient_le z) (Nat.cast_nonneg z)
      _ = (18 / 5 : ℝ) * (z : ℝ) := by ring
  rw [hstep1, hswap1, hstep2, hswap2]
  have hmul := mul_le_mul_of_nonneg_left hinner_le (show (0 : ℝ) ≤ 1 / selbergG z by positivity)
  have hrew : (1 / selbergG z) * ((18 / 5 : ℝ) * (z : ℝ)) = ((18 / 5 : ℝ) * (z : ℝ)) / selbergG z := by ring
  linarith

private theorem selberg_sieve_interval_card_sharp (z : ℕ) (hz : 1000 ≤ z) (a h : ℝ) (hh : 0 ≤ h) :
    ((open Classical in
      ((Finset.Ioc ⌊a⌋ ⌊a + h⌋).filter
        (fun n => ∀ p : ℕ, p.Prime → p ≤ z → ¬ ((p : ℤ) ∣ n))).card) : ℝ) ≤
      h / (Real.log (z : ℝ) + 866 / 1000) +
        ((18 / 5 : ℝ) * (z : ℝ) / (Real.log (z : ℝ) + 866 / 1000)) ^ 2 := by
  let mu : ℕ → ℤ := fun n => open Classical in if Squarefree n then (-1 : ℤ) ^ n.primeFactors.card else 0
  let sqfSet : ℕ → Finset ℕ := fun z => open Classical in (Finset.Icc 1 z).filter Squarefree
  let selbergG : ℕ → ℝ := fun z => ∑ r ∈ sqfSet z, (1 : ℝ) / (r.totient : ℝ)
  let selbergY : ℕ → ℕ → ℝ := fun z r => (mu r : ℝ) / ((r.totient : ℝ) * selbergG z)
  let selbergLambda : ℕ → ℕ → ℝ := fun z d =>
    (d : ℝ) * ∑ r ∈ (sqfSet z).filter (fun r => d ∣ r), (mu (r / d) : ℝ) * selbergY z r
  let siftedIntSet : ℝ → ℝ → ℕ → Finset ℤ := fun a h z =>
    open Classical in
    (Finset.Ioc ⌊a⌋ ⌊a + h⌋).filter (fun n => ∀ p : ℕ, p.Prime → p ≤ z → ¬ ((p : ℤ) ∣ n))
  change ((siftedIntSet a h z).card : ℝ) ≤
    h / (Real.log (z : ℝ) + 866 / 1000) +
      ((18 / 5 : ℝ) * (z : ℝ) / (Real.log (z : ℝ) + 866 / 1000)) ^ 2
  classical
  have hz1 : 1 ≤ z := by omega
  have hGpos : 0 < selbergG z := selbergG_pos hz1
  have hlogz_pos : 0 < Real.log (z : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < z by omega))
  have hden_pos : 0 < Real.log (z : ℝ) + 866 / 1000 := by linarith
  have hG_ge : Real.log (z : ℝ) + 866 / 1000 ≤ selbergG z := selbergG_ge_log_add_866 hz
  have hsift_eq_one : ∀ n ∈ siftedIntSet a h z,
      (∑ d ∈ (sqfSet z).filter (fun d : ℕ => (d : ℤ) ∣ n), selbergLambda z d) = 1 := by
    intro n hn
    simp only [siftedIntSet, Finset.mem_filter] at hn
    have hfilt_eq : (sqfSet z).filter (fun d : ℕ => (d : ℤ) ∣ n) = {1} := by
      ext d; simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hd, hdn⟩
        have hd_info := mem_sqfSet.mp hd
        by_contra hd1
        obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hd1
        exact hn.2 p hp (le_trans (Nat.le_of_dvd (by omega) hpd) hd_info.2.1)
          (dvd_trans (Int.natCast_dvd_natCast.mpr hpd) hdn)
      · rintro rfl; exact ⟨mem_sqfSet.mpr ⟨le_rfl, hz1, squarefree_one⟩, by simp⟩
    rw [hfilt_eq, Finset.sum_singleton]; exact selbergLambda_one hz1
  have hcard_le_sum :
      ((siftedIntSet a h z).card : ℝ) ≤
        ∑ n ∈ Finset.Ioc ⌊a⌋ ⌊a + h⌋,
          (∑ d ∈ (sqfSet z).filter (fun d : ℕ => (d : ℤ) ∣ n), selbergLambda z d) ^ 2 := by
    have hcard_eq :
        ((siftedIntSet a h z).card : ℝ) =
          ∑ n ∈ siftedIntSet a h z,
            (∑ d ∈ (sqfSet z).filter (fun d : ℕ => (d : ℤ) ∣ n), selbergLambda z d) ^ 2 := by
      calc
        ((siftedIntSet a h z).card : ℝ) = ∑ _n ∈ siftedIntSet a h z, (1 : ℝ) := by simp
        _ = ∑ n ∈ siftedIntSet a h z,
              (∑ d ∈ (sqfSet z).filter (fun d : ℕ => (d : ℤ) ∣ n), selbergLambda z d) ^ 2 :=
            Finset.sum_congr rfl fun n hn => by rw [hsift_eq_one n hn]; norm_num
    rw [hcard_eq]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => sq_nonneg _)
  have hexpand :
      ∑ n ∈ Finset.Ioc ⌊a⌋ ⌊a + h⌋,
        (∑ d ∈ (sqfSet z).filter (fun d : ℕ => (d : ℤ) ∣ n), selbergLambda z d) ^ 2 =
      ∑ d ∈ sqfSet z, ∑ e ∈ sqfSet z,
        selbergLambda z d * selbergLambda z e *
          (#{n ∈ Finset.Ioc ⌊a⌋ ⌊a + h⌋ | ((Nat.lcm d e : ℕ) : ℤ) ∣ n} : ℝ) := by
    have h1 :
        ∑ n ∈ Finset.Ioc ⌊a⌋ ⌊a + h⌋,
          (∑ d ∈ (sqfSet z).filter (fun d : ℕ => (d : ℤ) ∣ n), selbergLambda z d) ^ 2 =
        ∑ n ∈ Finset.Ioc ⌊a⌋ ⌊a + h⌋, ∑ d ∈ sqfSet z, ∑ e ∈ sqfSet z,
          if ((Nat.lcm d e : ℕ) : ℤ) ∣ n then selbergLambda z d * selbergLambda z e else 0 := by
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [sq, Finset.sum_mul, Finset.sum_filter]
      refine Finset.sum_congr rfl fun d hd => ?_
      by_cases hdn : (d : ℤ) ∣ n
      · rw [if_pos hdn, Finset.mul_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl fun e he => ?_
        have hlcm_iff : ((Nat.lcm d e : ℕ) : ℤ) ∣ n ↔ (d : ℤ) ∣ n ∧ (e : ℤ) ∣ n := by
          constructor
          · intro h; exact ⟨dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.dvd_lcm_left d e)) h,
              dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.dvd_lcm_right d e)) h⟩
          · rintro ⟨h1, h2⟩; exact Int.natCast_dvd.mpr (Nat.lcm_dvd (Int.natCast_dvd.mp h1) (Int.natCast_dvd.mp h2))
        by_cases hen : (e : ℤ) ∣ n
        · simp [hdn, hen, hlcm_iff.mpr ⟨hdn, hen⟩]
        · have hnl : ¬ ((Nat.lcm d e : ℕ) : ℤ) ∣ n := fun h => hen (hlcm_iff.mp h).2
          simp [hdn, hen, hnl]
      · have hzero :
            ∑ e ∈ sqfSet z,
              (if ((Nat.lcm d e : ℕ) : ℤ) ∣ n then selbergLambda z d * selbergLambda z e else 0) = 0 :=
          Finset.sum_eq_zero fun e _ => by
            have hnl : ¬ ((Nat.lcm d e : ℕ) : ℤ) ∣ n := fun h =>
              hdn (dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.dvd_lcm_left d e)) h)
            simp [hnl]
        simp [hdn, hzero]
    rw [h1]
    calc
      ∑ n ∈ Finset.Ioc ⌊a⌋ ⌊a + h⌋, ∑ d ∈ sqfSet z, ∑ e ∈ sqfSet z,
          (if ((Nat.lcm d e : ℕ) : ℤ) ∣ n then selbergLambda z d * selbergLambda z e else 0)
        = ∑ d ∈ sqfSet z, ∑ n ∈ Finset.Ioc ⌊a⌋ ⌊a + h⌋, ∑ e ∈ sqfSet z,
            (if ((Nat.lcm d e : ℕ) : ℤ) ∣ n then selbergLambda z d * selbergLambda z e else 0) := Finset.sum_comm
      _ = ∑ d ∈ sqfSet z, ∑ e ∈ sqfSet z, ∑ n ∈ Finset.Ioc ⌊a⌋ ⌊a + h⌋,
            (if ((Nat.lcm d e : ℕ) : ℤ) ∣ n then selbergLambda z d * selbergLambda z e else 0) :=
          Finset.sum_congr rfl fun d _ => Finset.sum_comm
      _ = ∑ d ∈ sqfSet z, ∑ e ∈ sqfSet z,
            selbergLambda z d * selbergLambda z e *
              (#{n ∈ Finset.Ioc ⌊a⌋ ⌊a + h⌋ | ((Nat.lcm d e : ℕ) : ℤ) ∣ n} : ℝ) :=
          Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun e _ => by
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hsplit :
      ∑ d ∈ sqfSet z, ∑ e ∈ sqfSet z,
        selbergLambda z d * selbergLambda z e *
          (#{n ∈ Finset.Ioc ⌊a⌋ ⌊a + h⌋ | ((Nat.lcm d e : ℕ) : ℤ) ∣ n} : ℝ) =
      h * (∑ d ∈ sqfSet z, ∑ e ∈ sqfSet z,
            selbergLambda z d * selbergLambda z e / ((Nat.lcm d e : ℕ) : ℝ)) +
      ∑ d ∈ sqfSet z, ∑ e ∈ sqfSet z,
        selbergLambda z d * selbergLambda z e *
          ((#{n ∈ Finset.Ioc ⌊a⌋ ⌊a + h⌋ | ((Nat.lcm d e : ℕ) : ℤ) ∣ n} : ℝ) -
            h / ((Nat.lcm d e : ℕ) : ℝ)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_; ring
  have hrem :
      ∑ d ∈ sqfSet z, ∑ e ∈ sqfSet z,
        selbergLambda z d * selbergLambda z e *
          ((#{n ∈ Finset.Ioc ⌊a⌋ ⌊a + h⌋ | ((Nat.lcm d e : ℕ) : ℤ) ∣ n} : ℝ) -
            h / ((Nat.lcm d e : ℕ) : ℝ)) ≤
        ((18 / 5 : ℝ) * (z : ℝ) / (Real.log (z : ℝ) + 866 / 1000)) ^ 2 := by
    have hterm_le : ∀ d ∈ sqfSet z, ∀ e ∈ sqfSet z,
        selbergLambda z d * selbergLambda z e *
          ((#{n ∈ Finset.Ioc ⌊a⌋ ⌊a + h⌋ | ((Nat.lcm d e : ℕ) : ℤ) ∣ n} : ℝ) -
            h / ((Nat.lcm d e : ℕ) : ℝ)) ≤
          |selbergLambda z d| * |selbergLambda z e| := by
      intro d hd e he
      have hlcm_pos : 0 < Nat.lcm d e := Nat.pos_of_ne_zero (Nat.lcm_ne_zero
        (Nat.ne_of_gt (squarefree_pos_of_mem_sqfSet hd)) (Nat.ne_of_gt (squarefree_pos_of_mem_sqfSet he)))
      have herr := count_multiples_Ioc_int_error (a := a) hh hlcm_pos
      have habs :
          |selbergLambda z d * selbergLambda z e *
            ((#{n ∈ Finset.Ioc ⌊a⌋ ⌊a + h⌋ | ((Nat.lcm d e : ℕ) : ℤ) ∣ n} : ℝ) -
              h / ((Nat.lcm d e : ℕ) : ℝ))| ≤ |selbergLambda z d| * |selbergLambda z e| := by
        rw [abs_mul, abs_mul]
        have hnn : 0 ≤ |selbergLambda z d| * |selbergLambda z e| := by positivity
        nlinarith
      exact le_trans (le_abs_self _) habs
    have hsum_abs_le :
        ∑ d ∈ sqfSet z, |selbergLambda z d| ≤
          (18 / 5 : ℝ) * (z : ℝ) / (Real.log (z : ℝ) + 866 / 1000) :=
      le_trans (selbergLambda_sum_abs_le hz1) (div_le_div_of_nonneg_left (by positivity) hden_pos hG_ge)
    calc
      ∑ d ∈ sqfSet z, ∑ e ∈ sqfSet z,
          selbergLambda z d * selbergLambda z e *
            ((#{n ∈ Finset.Ioc ⌊a⌋ ⌊a + h⌋ | ((Nat.lcm d e : ℕ) : ℤ) ∣ n} : ℝ) -
              h / ((Nat.lcm d e : ℕ) : ℝ))
        ≤ ∑ d ∈ sqfSet z, ∑ e ∈ sqfSet z, |selbergLambda z d| * |selbergLambda z e| :=
          Finset.sum_le_sum fun d hd => Finset.sum_le_sum fun e he => hterm_le d hd e he
      _ = (∑ d ∈ sqfSet z, |selbergLambda z d|) ^ 2 := by
          rw [sq, Finset.sum_mul]; exact Finset.sum_congr rfl fun d _ => (Finset.mul_sum _ _ _).symm
      _ ≤ ((18 / 5 : ℝ) * (z : ℝ) / (Real.log (z : ℝ) + 866 / 1000)) ^ 2 :=
          pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => abs_nonneg _) hsum_abs_le 2
  have hmain : h / selbergG z ≤ h / (Real.log (z : ℝ) + 866 / 1000) :=
    div_le_div_of_nonneg_left hh hden_pos hG_ge
  calc
    ((siftedIntSet a h z).card : ℝ)
      ≤ ∑ n ∈ Finset.Ioc ⌊a⌋ ⌊a + h⌋,
          (∑ d ∈ (sqfSet z).filter (fun d : ℕ => (d : ℤ) ∣ n), selbergLambda z d) ^ 2 := hcard_le_sum
    _ = h * (1 / selbergG z) +
          ∑ d ∈ sqfSet z, ∑ e ∈ sqfSet z,
            selbergLambda z d * selbergLambda z e *
              ((#{n ∈ Finset.Ioc ⌊a⌋ ⌊a + h⌋ | ((Nat.lcm d e : ℕ) : ℤ) ∣ n} : ℝ) -
                h / ((Nat.lcm d e : ℕ) : ℝ)) := by
        rw [hexpand, hsplit, selberg_quadratic_form hz1]
    _ ≤ h / (Real.log (z : ℝ) + 866 / 1000) +
          ((18 / 5 : ℝ) * (z : ℝ) / (Real.log (z : ℝ) + 866 / 1000)) ^ 2 := by
        have hmul_eq : h * (1 / selbergG z) = h / selbergG z := by ring
        linarith

-- =============================================================================
-- SECTION 2: 474-ITEM TWO-REGIME RATIONAL CERTIFICATE (q=16 ON [30,42), q=1 ON [42,324))
-- =============================================================================

private def log2FloorM (num den : ℕ) : ℕ :=
  let a := num - den
  let b := num + den
  (2000000 * a) / b + (2000000 * a ^ 3) / (3 * b ^ 3)

private def sumRange (f : ℕ → ℕ) (a : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => f a + sumRange f (a + 1) n

private lemma sumRange_eq_sum_Ico (f : ℕ → ℕ) : ∀ (n a : ℕ),
    sumRange f a n = ∑ j ∈ Finset.Ico a (a + n), f j
  | 0, a => by simp [sumRange]
  | n + 1, a => by
    rw [sumRange, sumRange_eq_sum_Ico f n (a + 1)]
    have hset : Finset.Ico a (a + (n + 1)) = insert a (Finset.Ico (a + 1) (a + 1 + n)) := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    have hnm : a ∉ Finset.Ico (a + 1) (a + 1 + n) := by simp [Finset.mem_Ico]
    rw [hset, Finset.sum_insert hnm]

private lemma sumRange_eq_sum_Icc (f : ℕ → ℕ) {lo hi : ℕ} (hle : lo ≤ hi + 1) :
    sumRange f lo (hi + 1 - lo) = ∑ j ∈ Finset.Icc lo hi, f j := by
  rw [sumRange_eq_sum_Ico]
  congr 1; ext x; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega

private def allRange (P : ℕ → Bool) (a : ℕ) : ℕ → Bool
  | 0 => true
  | n + 1 => P a && allRange P (a + 1) n

private lemma allRange_sound {P : ℕ → Bool} : ∀ {n a : ℕ},
    allRange P a n = true → ∀ x, a ≤ x → x < a + n → P x = true
  | 0, _, _, _, h1, h2 => by omega
  | n + 1, a, h, x, h1, h2 => by
    unfold allRange at h
    rw [Bool.and_eq_true] at h
    by_cases hxa : x = a
    · subst hxa; exact h.1
    · exact allRange_sound h.2 x (by omega) (by omega)

private def certR1Term (s j : ℕ) : ℕ :=
  min ((1000000 + j - 1) / j)
    (min (6000000 - (1000000 * s) / (16 * j))
      ((1000000 * (s + 17) + 16 * j - 1) / (16 * j) - 2000000))

private def certR1Sum (s : ℕ) : ℕ :=
  ∑ j ∈ Finset.Icc (s / 96 + 1) ((s + 16) / 32), certR1Term s j

private def certR1B (s : ℕ) : ℕ := if s < 496 then 4 else 5

private def certR1Check (s : ℕ) : Bool :=
  let lo := s / 96 + 1
  let hi := (s + 16) / 32
  let tot := sumRange (certR1Term s) lo (hi + 1 - lo)
  let b := certR1B s
  let p2 := if s < 496 then 16 else 32
  decide (21067 * 1000000 + 21037 * tot <
    10000 * (b * 693147 + log2FloorM (s + 16) (16 * p2) + s * log2FloorM (s + 16) s / 16))

private def certR2Term (t j : ℕ) : ℕ :=
  min ((1000000 + j - 1) / j)
    (min (6000000 - (1000000 * t) / j)
      ((1000000 * (t + 2) + j - 1) / j - 2000000))

private def certR2Sum (t : ℕ) : ℕ :=
  ∑ j ∈ Finset.Icc (t / 6 + 1) ((t + 1) / 2), certR2Term t j

private def certR2B (t : ℕ) : ℕ :=
  if t < 63 then 5 else if t < 127 then 6 else if t < 255 then 7 else 8

private def certR2Check (t : ℕ) : Bool :=
  let lo := t / 6 + 1
  let hi := (t + 1) / 2
  let tot := sumRange (certR2Term t) lo (hi + 1 - lo)
  let b := certR2B t
  let p2 := if t < 63 then 32 else if t < 127 then 64 else if t < 255 then 128 else 256
  decide (22730 * 1000000 + 21059 * tot <
    10000 * (b * 693147 + log2FloorM (t + 1) p2 + t * log2FloorM (t + 1) t))

private lemma cert_r1_fast_all : allRange certR1Check 480 192 = true := by decide +kernel
private lemma cert_r2_fast_all : allRange certR2Check 42 282 = true := by decide +kernel

private lemma cert_r1_nat_all (s : ℕ) (hs_lo : 480 ≤ s) (hs_hi : s ≤ 671) :
    21067 * 1000000 + 21037 * certR1Sum s <
      10000 * (certR1B s * 693147 +
        log2FloorM (s + 16) (16 * 2 ^ certR1B s) +
        s * log2FloorM (s + 16) s / 16) := by
  have hchk := allRange_sound cert_r1_fast_all s hs_lo (by omega)
  unfold certR1Check at hchk
  rw [decide_eq_true_eq] at hchk
  have hsum : sumRange (certR1Term s) (s / 96 + 1) ((s + 16) / 32 + 1 - (s / 96 + 1)) = certR1Sum s :=
    sumRange_eq_sum_Icc (certR1Term s) (by omega)
  have hp2 : (if s < 496 then 16 else 32) = 2 ^ certR1B s := by
    unfold certR1B; split_ifs <;> norm_num
  simpa only [hsum, hp2] using hchk

private lemma cert_r2_nat_all (t : ℕ) (ht_lo : 42 ≤ t) (ht_hi : t ≤ 323) :
    22730 * 1000000 + 21059 * certR2Sum t <
      10000 * (certR2B t * 693147 +
        log2FloorM (t + 1) (2 ^ certR2B t) +
        t * log2FloorM (t + 1) t) := by
  have hchk := allRange_sound cert_r2_fast_all t ht_lo (by omega)
  unfold certR2Check at hchk
  rw [decide_eq_true_eq] at hchk
  have hsum : sumRange (certR2Term t) (t / 6 + 1) ((t + 1) / 2 + 1 - (t / 6 + 1)) = certR2Sum t :=
    sumRange_eq_sum_Icc (certR2Term t) (by omega)
  have hp2 : (if t < 63 then 32 else if t < 127 then 64 else if t < 255 then 128 else 256) = 2 ^ certR2B t := by
    unfold certR2B; split_ifs <;> norm_num
  simpa only [hsum, hp2] using hchk

private lemma log2FloorM_le_real_log {num den : ℕ} (hd : 0 < den) (hle : den ≤ num) :
    (log2FloorM num den : ℝ) / 1000000 ≤ Real.log ((num : ℝ) / (den : ℝ)) := by
  have hq : (1 : ℚ) ≤ (num : ℚ) / (den : ℚ) := by
    rw [le_div_iff₀ (by exact_mod_cast hd), one_mul]; exact_mod_cast hle
  have hlog2 := log_lower2_le_real_log ((num : ℚ) / (den : ℚ)) hq
  have hcast : (((num : ℚ) / (den : ℚ) : ℚ) : ℝ) = (num : ℝ) / (den : ℝ) := by push_cast; rfl
  rw [hcast] at hlog2
  refine le_trans ?_ hlog2
  set a : ℕ := num - den
  set b : ℕ := num + den
  have hb_pos : 0 < b := by omega
  have hb_posR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb_pos
  have ha_eq : (a : ℝ) = (num : ℝ) - (den : ℝ) := by
    dsimp [a]; rw [Nat.cast_sub hle]
  have hb_eq : (b : ℝ) = (num : ℝ) + (den : ℝ) := by
    dsimp [b]; push_cast; ring
  have h1 : (((2000000 * a) / b : ℕ) : ℝ) ≤ 2000000 * (a : ℝ) / (b : ℝ) := by
    rw [le_div_iff₀ hb_posR]; exact_mod_cast Nat.div_mul_le_self (2000000 * a) b
  have h2 : (((2000000 * a ^ 3) / (3 * b ^ 3) : ℕ) : ℝ) ≤ 2000000 * (a : ℝ) ^ 3 / (3 * (b : ℝ) ^ 3) := by
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < 3 * (b : ℝ) ^ 3)]
    exact_mod_cast Nat.div_mul_le_self (2000000 * a ^ 3) (3 * b ^ 3)
  have hsum_eq :
      ((2 * ∑ i ∈ Finset.range 2,
          ((((num : ℚ) / (den : ℚ) - 1) / ((num : ℚ) / (den : ℚ) + 1)) ^ (2 * i + 1) /
            (2 * i + 1 : ℚ)) : ℚ) : ℝ) =
        2 * ((a : ℝ) / (b : ℝ)) + 2 * ((a : ℝ) / (b : ℝ)) ^ 3 / 3 := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    push_cast
    have hd_ne : (den : ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast hd)
    have hb_ne : (b : ℝ) ≠ 0 := ne_of_gt hb_posR
    have hu : ((num : ℝ) / (den : ℝ) - 1) / ((num : ℝ) / (den : ℝ) + 1) = (a : ℝ) / (b : ℝ) := by
      rw [ha_eq, hb_eq]; field_simp [hd_ne, hb_ne]
    rw [hu]; ring
  rw [hsum_eq]
  unfold log2FloorM
  push_cast
  have hgoal :
      (2000000 * (a : ℝ) / (b : ℝ) + 2000000 * (a : ℝ) ^ 3 / (3 * (b : ℝ) ^ 3)) / 1000000 =
        2 * ((a : ℝ) / (b : ℝ)) + 2 * ((a : ℝ) / (b : ℝ)) ^ 3 / 3 := by
    field_simp [ne_of_gt hb_posR]; ring
  linarith

private lemma real_div_le_ceil_div {a b : ℕ} (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) ≤ (((a + b - 1) / b : ℕ) : ℝ) := by
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  rw [div_le_iff₀ hbR]
  have hnat : a ≤ ((a + b - 1) / b) * b := by
    have h1 := Nat.div_add_mod (a + b - 1) b
    have h2 := Nat.mod_lt (a + b - 1) hb
    rw [mul_comm] at h1; omega
  exact_mod_cast hnat

private lemma floor_div_le_real_div {a b : ℕ} (hb : 0 < b) :
    ((a / b : ℕ) : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  rw [le_div_iff₀ hbR]
  exact_mod_cast Nat.div_mul_le_self a b

private lemma certR1Term_ge (s j : ℕ) (hj : 0 < j) :
    max (0 : ℝ) (min ((1 : ℝ) / (j : ℝ))
      (min (6 - (s : ℝ) / (16 * (j : ℝ))) (((s + 17 : ℕ) : ℝ) / (16 * (j : ℝ)) - 2))) ≤
      (certR1Term s j : ℝ) / 1000000 := by
  refine max_le (div_nonneg (Nat.cast_nonneg _) (by norm_num)) ?_
  unfold certR1Term
  rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 1000000), Nat.cast_min, Nat.cast_min]
  refine le_min ?_ (le_min ?_ ?_)
  · refine le_trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (by norm_num)) ?_
    have h := real_div_le_ceil_div (a := 1000000) (b := j) hj
    have heq : (1 : ℝ) / (j : ℝ) * 1000000 = ((1000000 : ℕ) : ℝ) / (j : ℝ) := by push_cast; ring
    linarith
  · refine le_trans (mul_le_mul_of_nonneg_right (le_trans (min_le_right _ _) (min_le_left _ _)) (by norm_num)) ?_
    have h := floor_div_le_real_div (a := 1000000 * s) (b := 16 * j) (by omega)
    have hsub : (6000000 : ℝ) - ((1000000 * s / (16 * j) : ℕ) : ℝ) ≤
        ((6000000 - 1000000 * s / (16 * j) : ℕ) : ℝ) := by
      by_cases hle : 1000000 * s / (16 * j) ≤ 6000000
      · rw [Nat.cast_sub hle]; norm_num
      · have hlt : (6000000 : ℝ) ≤ ((1000000 * s / (16 * j) : ℕ) : ℝ) := by exact_mod_cast (by omega)
        linarith [Nat.cast_nonneg (α := ℝ) (6000000 - 1000000 * s / (16 * j))]
    have heq : ((1000000 * s : ℕ) : ℝ) / ((16 * j : ℕ) : ℝ) = (s : ℝ) / (16 * (j : ℝ)) * 1000000 := by
      push_cast; ring
    rw [heq] at h; linarith
  · refine le_trans (mul_le_mul_of_nonneg_right (le_trans (min_le_right _ _) (min_le_right _ _)) (by norm_num)) ?_
    have h := real_div_le_ceil_div (a := 1000000 * (s + 17)) (b := 16 * j) (by omega)
    have hsub : ((((1000000 * (s + 17) + 16 * j - 1) / (16 * j) : ℕ) : ℝ) - 2000000) ≤
        (((1000000 * (s + 17) + 16 * j - 1) / (16 * j) - 2000000 : ℕ) : ℝ) := by
      by_cases hle : 2000000 ≤ (1000000 * (s + 17) + 16 * j - 1) / (16 * j)
      · rw [Nat.cast_sub hle]; norm_num
      · have hlt : (((1000000 * (s + 17) + 16 * j - 1) / (16 * j) : ℕ) : ℝ) ≤ 2000000 := by
          exact_mod_cast (by omega)
        linarith [Nat.cast_nonneg (α := ℝ) ((1000000 * (s + 17) + 16 * j - 1) / (16 * j) - 2000000)]
    have heq : ((1000000 * (s + 17) : ℕ) : ℝ) / ((16 * j : ℕ) : ℝ) =
        ((s + 17 : ℕ) : ℝ) / (16 * (j : ℝ)) * 1000000 := by
      push_cast; ring
    rw [heq] at h; linarith

private lemma certR2Term_ge (t j : ℕ) (hj : 0 < j) :
    max (0 : ℝ) (min ((1 : ℝ) / (j : ℝ))
      (min (6 - (t : ℝ) / (j : ℝ)) (((t + 2 : ℕ) : ℝ) / (j : ℝ) - 2))) ≤
      (certR2Term t j : ℝ) / 1000000 := by
  refine max_le (div_nonneg (Nat.cast_nonneg _) (by norm_num)) ?_
  unfold certR2Term
  rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 1000000), Nat.cast_min, Nat.cast_min]
  refine le_min ?_ (le_min ?_ ?_)
  · refine le_trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (by norm_num)) ?_
    have h := real_div_le_ceil_div (a := 1000000) (b := j) hj
    have heq : (1 : ℝ) / (j : ℝ) * 1000000 = ((1000000 : ℕ) : ℝ) / (j : ℝ) := by push_cast; ring
    linarith
  · refine le_trans (mul_le_mul_of_nonneg_right (le_trans (min_le_right _ _) (min_le_left _ _)) (by norm_num)) ?_
    have h := floor_div_le_real_div (a := 1000000 * t) (b := j) hj
    have hsub : (6000000 : ℝ) - ((1000000 * t / j : ℕ) : ℝ) ≤
        ((6000000 - 1000000 * t / j : ℕ) : ℝ) := by
      by_cases hle : 1000000 * t / j ≤ 6000000
      · rw [Nat.cast_sub hle]; norm_num
      · have hlt : (6000000 : ℝ) ≤ ((1000000 * t / j : ℕ) : ℝ) := by exact_mod_cast (by omega)
        linarith [Nat.cast_nonneg (α := ℝ) (6000000 - 1000000 * t / j)]
    have heq : ((1000000 * t : ℕ) : ℝ) / (j : ℝ) = (t : ℝ) / (j : ℝ) * 1000000 := by
      push_cast; ring
    rw [heq] at h; linarith
  · refine le_trans (mul_le_mul_of_nonneg_right (le_trans (min_le_right _ _) (min_le_right _ _)) (by norm_num)) ?_
    have h := real_div_le_ceil_div (a := 1000000 * (t + 2)) (b := j) hj
    have hsub : ((((1000000 * (t + 2) + j - 1) / j : ℕ) : ℝ) - 2000000) ≤
        (((1000000 * (t + 2) + j - 1) / j - 2000000 : ℕ) : ℝ) := by
      by_cases hle : 2000000 ≤ (1000000 * (t + 2) + j - 1) / j
      · rw [Nat.cast_sub hle]; norm_num
      · have hlt : (((1000000 * (t + 2) + j - 1) / j : ℕ) : ℝ) ≤ 2000000 := by
          exact_mod_cast (by omega)
        linarith [Nat.cast_nonneg (α := ℝ) ((1000000 * (t + 2) + j - 1) / j - 2000000)]
    have heq : ((1000000 * (t + 2) : ℕ) : ℝ) / (j : ℝ) =
        ((t + 2 : ℕ) : ℝ) / (j : ℝ) * 1000000 := by
      push_cast; ring
    rw [heq] at h; linarith

private lemma selberg_log_cert_r1_real (s : ℕ) (hs_lo : 480 ≤ s) (hs_hi : s ≤ 671) :
    (21067 : ℝ) / 10000 +
      ((21037 : ℝ) / 10000) *
        ∑ j ∈ (Finset.Icc (s / 96 + 1) ((s + 16) / 32) : Finset ℕ),
          max (0 : ℝ) (min ((1 : ℝ) / (j : ℝ))
            (min (6 - (s : ℝ) / (16 * (j : ℝ))) (((s + 17 : ℕ) : ℝ) / (16 * (j : ℝ)) - 2))) <
      (((s : ℝ) / 16 + 1) * Real.log ((s : ℝ) / 16 + 1) - ((s : ℝ) / 16) * Real.log ((s : ℝ) / 16)) := by
  set b := certR1B s
  have hnat := cert_r1_nat_all s hs_lo hs_hi
  have hsum_le :
      ∑ j ∈ (Finset.Icc (s / 96 + 1) ((s + 16) / 32) : Finset ℕ),
        max (0 : ℝ) (min ((1 : ℝ) / (j : ℝ))
          (min (6 - (s : ℝ) / (16 * (j : ℝ))) (((s + 17 : ℕ) : ℝ) / (16 * (j : ℝ)) - 2))) ≤
        (certR1Sum s : ℝ) / 1000000 := by
    unfold certR1Sum
    rw [Nat.cast_sum, Finset.sum_div]
    refine Finset.sum_le_sum fun j hj => ?_
    have hj_pos : 0 < j := by have := (Finset.mem_Icc.mp hj).1; omega
    exact certR1Term_ge s j hj_pos
  have hb_mul_le : 16 * 2 ^ b ≤ s + 16 := by dsimp [b, certR1B]; split_ifs <;> omega
  have hlog2 : (693147 : ℝ) / 1000000 ≤ Real.log (2 : ℝ) := le_of_lt log_two_gt_693147
  have hlogq : (log2FloorM (s + 16) (16 * 2 ^ b) : ℝ) / 1000000 ≤
      Real.log (((s + 16 : ℕ) : ℝ) / (16 * (2 : ℝ) ^ b)) := by
    simpa using log2FloorM_le_real_log (by positivity : 0 < 16 * 2 ^ b) hb_mul_le
  have hlogstep : (log2FloorM (s + 16) s : ℝ) / 1000000 ≤
      Real.log (((s + 16 : ℕ) : ℝ) / (s : ℝ)) :=
    log2FloorM_le_real_log (by omega) (by omega)
  have hdiv16 : ((s * log2FloorM (s + 16) s / 16 : ℕ) : ℝ) / 1000000 ≤
      ((s : ℝ) / 16) * ((log2FloorM (s + 16) s : ℝ) / 1000000) := by
    have h1 := floor_div_le_real_div (a := s * log2FloorM (s + 16) s) (b := 16) (by omega)
    push_cast at h1; linarith
  have ha_eq : (s : ℝ) / 16 + 1 = ((s + 16 : ℕ) : ℝ) / 16 := by push_cast; ring
  have hlog_split1 :
      Real.log ((s : ℝ) / 16 + 1) =
        (b : ℝ) * Real.log (2 : ℝ) + Real.log (((s + 16 : ℕ) : ℝ) / (16 * (2 : ℝ) ^ b)) := by
    rw [ha_eq]
    have hnum_pos : (0 : ℝ) < ((s + 16 : ℕ) : ℝ) := by positivity
    have hden_pos : (0 : ℝ) < 16 * (2 : ℝ) ^ b := by positivity
    have h2b_pos : (0 : ℝ) < (2 : ℝ) ^ b := by positivity
    rw [Real.log_div (ne_of_gt hnum_pos) (ne_of_gt hden_pos),
      Real.log_div (ne_of_gt hnum_pos) (by norm_num),
      Real.log_mul (by norm_num) (ne_of_gt h2b_pos), Real.log_pow]
    ring
  have hlog_split2 :
      Real.log (((s + 16 : ℕ) : ℝ) / (s : ℝ)) = Real.log ((s : ℝ) / 16 + 1) - Real.log ((s : ℝ) / 16) := by
    rw [ha_eq]
    have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (show 0 < s by omega)
    have hs16_pos : (0 : ℝ) < ((s + 16 : ℕ) : ℝ) := by positivity
    rw [Real.log_div (ne_of_gt hs16_pos) (ne_of_gt hs_pos),
      Real.log_div (ne_of_gt hs16_pos) (by norm_num), Real.log_div (ne_of_gt hs_pos) (by norm_num)]
    ring
  have hnatR :
      (21067 : ℝ) / 10000 + ((21037 : ℝ) / 10000) * ((certR1Sum s : ℝ) / 1000000) <
        (b : ℝ) * ((693147 : ℝ) / 1000000) +
        (log2FloorM (s + 16) (16 * 2 ^ b) : ℝ) / 1000000 +
        ((s * log2FloorM (s + 16) s / 16 : ℕ) : ℝ) / 1000000 := by
    have hR : ((21067 * 1000000 + 21037 * certR1Sum s : ℕ) : ℝ) <
        ((10000 * (b * 693147 + log2FloorM (s + 16) (16 * 2 ^ b) +
          s * log2FloorM (s + 16) s / 16) : ℕ) : ℝ) := by exact_mod_cast hnat
    push_cast at hR; linarith
  have hm1 := mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg b)
  have hm2 := mul_le_mul_of_nonneg_left hlogstep (show (0 : ℝ) ≤ (s : ℝ) / 16 by positivity)
  rw [hlog_split2, mul_sub] at hm2
  have hdist : ((s : ℝ) / 16 + 1) * Real.log ((s : ℝ) / 16 + 1) =
      Real.log ((s : ℝ) / 16 + 1) + ((s : ℝ) / 16) * Real.log ((s : ℝ) / 16 + 1) := by ring
  linarith

private lemma selberg_log_cert_r2_real (t : ℕ) (ht_lo : 42 ≤ t) (ht_hi : t ≤ 323) :
    (2273 : ℝ) / 1000 +
      ((21059 : ℝ) / 10000) *
        ∑ j ∈ (Finset.Icc (t / 6 + 1) ((t + 1) / 2) : Finset ℕ),
          max (0 : ℝ) (min ((1 : ℝ) / (j : ℝ))
            (min (6 - (t : ℝ) / (j : ℝ)) (((t + 2 : ℕ) : ℝ) / (j : ℝ) - 2))) <
      (((t : ℝ) + 1) * Real.log ((t : ℝ) + 1) - (t : ℝ) * Real.log (t : ℝ)) := by
  set b := certR2B t
  have hnat := cert_r2_nat_all t ht_lo ht_hi
  have hsum_le :
      ∑ j ∈ (Finset.Icc (t / 6 + 1) ((t + 1) / 2) : Finset ℕ),
        max (0 : ℝ) (min ((1 : ℝ) / (j : ℝ))
          (min (6 - (t : ℝ) / (j : ℝ)) (((t + 2 : ℕ) : ℝ) / (j : ℝ) - 2))) ≤
        (certR2Sum t : ℝ) / 1000000 := by
    unfold certR2Sum
    rw [Nat.cast_sum, Finset.sum_div]
    refine Finset.sum_le_sum fun j hj => ?_
    have hj_pos : 0 < j := by have := (Finset.mem_Icc.mp hj).1; omega
    exact certR2Term_ge t j hj_pos
  have hlog2 : (693147 : ℝ) / 1000000 ≤ Real.log (2 : ℝ) := le_of_lt log_two_gt_693147
  have hlogq : (log2FloorM (t + 1) (2 ^ b) : ℝ) / 1000000 ≤
      Real.log (((t + 1 : ℕ) : ℝ) / (2 : ℝ) ^ b) := by
    simpa using log2FloorM_le_real_log (by positivity : 0 < 2 ^ b) (by dsimp [b, certR2B]; split_ifs <;> omega : 2 ^ b ≤ t + 1)
  have hlogstep : (log2FloorM (t + 1) t : ℝ) / 1000000 ≤
      Real.log (((t + 1 : ℕ) : ℝ) / (t : ℝ)) :=
    log2FloorM_le_real_log (by omega) (by omega)
  have ht1_eq : ((t + 1 : ℕ) : ℝ) = (t : ℝ) + 1 := by push_cast; ring
  have hlog_split1 :
      Real.log ((t : ℝ) + 1) = (b : ℝ) * Real.log (2 : ℝ) + Real.log (((t + 1 : ℕ) : ℝ) / (2 : ℝ) ^ b) := by
    rw [← ht1_eq, Real.log_div (by positivity) (by positivity), Real.log_pow]; ring
  have hlog_split2 :
      Real.log (((t + 1 : ℕ) : ℝ) / (t : ℝ)) = Real.log ((t : ℝ) + 1) - Real.log (t : ℝ) := by
    have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (show 0 < t by omega)
    rw [Real.log_div (by positivity) (ne_of_gt ht_pos), ht1_eq]
  have hnatR :
      (2273 : ℝ) / 1000 + ((21059 : ℝ) / 10000) * ((certR2Sum t : ℝ) / 1000000) <
        (b : ℝ) * ((693147 : ℝ) / 1000000) +
        (log2FloorM (t + 1) (2 ^ b) : ℝ) / 1000000 +
        (t : ℝ) * ((log2FloorM (t + 1) t : ℝ) / 1000000) := by
    have hR : ((22730 * 1000000 + 21059 * certR2Sum t : ℕ) : ℝ) <
        ((10000 * (b * 693147 + log2FloorM (t + 1) (2 ^ b) + t * log2FloorM (t + 1) t) : ℕ) : ℝ) := by
      exact_mod_cast hnat
    push_cast at hR; linarith
  have hm1 := mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg b)
  have hm2 := mul_le_mul_of_nonneg_left hlogstep (Nat.cast_nonneg t)
  rw [hlog_split2, mul_sub] at hm2
  have hdist : ((t : ℝ) + 1) * Real.log ((t : ℝ) + 1) =
      Real.log ((t : ℝ) + 1) + (t : ℝ) * Real.log ((t : ℝ) + 1) := by ring
  linarith

-- =============================================================================
-- SECTION 3: BINOMIAL / LCM FACTORIZATION, TIGHT STIRLING, AND CAPPED SIFTED SUM
-- =============================================================================

private lemma mem_Ioc_pos {s k x : ℕ} (hx : x ∈ Finset.Ioc s (s + k)) : 0 < x := by
  simp only [Finset.mem_Ioc] at hx
  omega

private lemma lcmInterval_pos (s k : ℕ) : 0 < Finset.lcmInterval s k := by
  unfold Finset.lcmInterval
  rw [Nat.pos_iff_ne_zero]
  intro h0
  obtain ⟨x, hx, hx0⟩ := (Finset.lcm_eq_zero_iff (s := Finset.Ioc s (s + k)) (f := id)).mp h0
  exact Nat.ne_of_gt (mem_Ioc_pos hx) (by simpa using hx0)

private lemma factorization_lcmInterval (s k p : ℕ) :
    (Finset.lcmInterval s k).factorization p =
      (Finset.Ioc s (s + k)).sup (fun a => a.factorization p) := by
  unfold Finset.lcmInterval
  exact Finset.factorization_lcm (fun a ha => Nat.ne_of_gt (mem_Ioc_pos ha)) p

private lemma factorization_lcmInterval_zero (N p : ℕ) (hN : 0 < N) (hp : p.Prime) :
    (Finset.lcmInterval 0 N).factorization p = Nat.log p N := by
  rw [factorization_lcmInterval 0 N p]
  apply le_antisymm
  · refine Finset.sup_le fun a ha => ?_
    have ha_pos : 0 < a := mem_Ioc_pos ha
    have haN : a ≤ N := by
      have hmem := (Finset.mem_Ioc.mp ha).2
      simpa using hmem
    have hpow_le : p ^ a.factorization p ≤ a :=
      Nat.le_of_dvd ha_pos (Nat.ordProj_dvd a p)
    exact (Nat.le_log_of_pow_le hp.one_lt hpow_le).trans (Nat.log_mono_right haN)
  · have hpow : p ^ Nat.log p N ≤ N := Nat.pow_log_le_self p (Nat.ne_of_gt hN)
    have hmem : p ^ Nat.log p N ∈ Finset.Ioc 0 (0 + N) := by
      simp [Finset.mem_Ioc, Nat.pow_pos hp.pos, hpow]
    have hfac : (p ^ Nat.log p N).factorization p = Nat.log p N := by
      rw [Nat.factorization_pow, Finsupp.smul_apply, hp.factorization_self]
      exact nsmul_one _
    exact Finset.le_sup_of_le hmem (le_of_eq hfac.symm)

private lemma factorial_mul_choose_eq_prod_Ioc (m k : ℕ) :
    k.factorial * Nat.choose (m + k) k = ∏ x ∈ Finset.Ioc m (m + k), x := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hset : Finset.Ioc m (m + (k + 1)) = insert (m + k + 1) (Finset.Ioc m (m + k)) := by
      ext x
      simp only [Finset.mem_Ioc, Finset.mem_insert]
      omega
    have hnm : m + k + 1 ∉ Finset.Ioc m (m + k) := by
      simp only [Finset.mem_Ioc]
      omega
    rw [hset, Finset.prod_insert hnm, ← ih]
    have hch : (m + k + 1) * Nat.choose (m + k) k =
        Nat.choose (m + k + 1) (k + 1) * (k + 1) := Nat.add_one_mul_choose_eq (m + k) k
    rw [Nat.factorial_succ]
    have hadd : m + (k + 1) = m + k + 1 := by omega
    rw [hadd]
    calc
      (k + 1) * k.factorial * Nat.choose (m + k + 1) (k + 1)
        = k.factorial * (Nat.choose (m + k + 1) (k + 1) * (k + 1)) := by ring
      _ = k.factorial * ((m + k + 1) * Nat.choose (m + k) k) := by rw [← hch]
      _ = (m + k + 1) * (k.factorial * Nat.choose (m + k) k) := by ring

private lemma factorial_eq_prod_Ioc (k : ℕ) :
    k.factorial = ∏ x ∈ Finset.Ioc 0 (0 + k), x := by
  simpa using factorial_mul_choose_eq_prod_Ioc 0 k

private lemma powerCount_eq_div_sub (s k q : ℕ) :
    #{x ∈ Finset.Ioc s (s + k) | q ∣ x} = (s + k) / q - s / q := by
  have hsplit : Finset.Ioc 0 (s + k) = Finset.Ioc 0 s ∪ Finset.Ioc s (s + k) := by
    ext x
    simp only [Finset.mem_Ioc, Finset.mem_union]
    omega
  have hdisj : Disjoint (Finset.Ioc 0 s) (Finset.Ioc s (s + k)) := by
    refine Finset.disjoint_left.mpr fun x hx hy => ?_
    simp only [Finset.mem_Ioc] at hx hy
    omega
  have hcard :
      #{x ∈ Finset.Ioc 0 (s + k) | q ∣ x} =
        #{x ∈ Finset.Ioc 0 s | q ∣ x} + #{x ∈ Finset.Ioc s (s + k) | q ∣ x} := by
    rw [← Finset.card_union_of_disjoint
      (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
    congr 1
    ext x
    simp only [Finset.mem_filter, Finset.mem_union, hsplit]
    tauto
  have h1 : #{x ∈ Finset.Ioc 0 (s + k) | q ∣ x} = (s + k) / q :=
    Ioc_filter_dvd_card_eq_div (s + k) q
  have h2 : #{x ∈ Finset.Ioc 0 s | q ∣ x} = s / q :=
    Ioc_filter_dvd_card_eq_div s q
  omega

/-- Every prime-power exponent in `Nat.choose (m + k) k` is bounded by the exponent
in `Finset.lcmInterval m k`. -/
private lemma choose_factorization_le_lcmInterval (m k p : ℕ) (hp : p.Prime) :
    (Nat.choose (m + k) k).factorization p ≤ (Finset.lcmInterval m k).factorization p := by
  set B := m + k + 1
  have hlt_pow : ∀ a : ℕ, a ≤ m + k → a < p ^ B := by
    intro a ha
    have h1 : a < 2 ^ a := Nat.lt_two_pow_self
    have h2 : 2 ^ a ≤ 2 ^ B := Nat.pow_le_pow_right (by omega) (by omega)
    have h3 : 2 ^ B ≤ p ^ B := Nat.pow_le_pow_left hp.two_le B
    omega
  have hfac_prod : ∀ s : ℕ, s ≤ m →
      (∏ x ∈ Finset.Ioc s (s + k), x).factorization p =
        ∑ r ∈ Finset.Ico 1 B, #{x ∈ Finset.Ioc s (s + k) | p ^ r ∣ x} := by
    intro s hs
    have hprod := Nat.factorization_prod (S := Finset.Ioc s (s + k)) (g := id)
      (fun a ha => Nat.ne_of_gt (mem_Ioc_pos ha))
    have hfp := congrArg (fun f => f p) hprod
    simp only [Finsupp.finsetSum_apply, id_eq] at hfp
    rw [hfp]
    have hsum :
        ∑ a ∈ Finset.Ioc s (s + k), a.factorization p =
          ∑ a ∈ Finset.Ioc s (s + k), ∑ r ∈ Finset.Ico 1 B, if p ^ r ∣ a then 1 else 0 := by
      refine Finset.sum_congr rfl fun a ha => ?_
      have ha_le : a ≤ m + k := by
        have := (Finset.mem_Ioc.mp ha).2
        omega
      have hc := Nat.factorization_eq_card_pow_dvd_of_lt hp (mem_Ioc_pos ha) (hlt_pow a ha_le)
      simpa [Finset.sum_boole] using hc
    rw [hsum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp [Finset.sum_boole]
  have hch_pos : 0 < Nat.choose (m + k) k := Nat.choose_pos (by omega)
  have hfac_eq :
      k.factorial.factorization p + (Nat.choose (m + k) k).factorization p =
        (∏ x ∈ Finset.Ioc m (m + k), x).factorization p := by
    rw [← factorial_mul_choose_eq_prod_Ioc m k,
      Nat.factorization_mul (Nat.factorial_ne_zero k) (Nat.ne_of_gt hch_pos),
      Finsupp.add_apply]
  rw [factorial_eq_prod_Ioc k, hfac_prod 0 (Nat.zero_le m), hfac_prod m le_rfl] at hfac_eq
  set v := (Finset.lcmInterval m k).factorization p
  have hstep : ∀ r ∈ Finset.Ico 1 B,
      #{x ∈ Finset.Ioc m (m + k) | p ^ r ∣ x} ≤
        #{x ∈ Finset.Ioc 0 (0 + k) | p ^ r ∣ x} + (if r ≤ v then 1 else 0) := by
    intro r _
    rw [powerCount_eq_div_sub m k (p ^ r), powerCount_eq_div_sub 0 k (p ^ r)]
    simp only [zero_add, Nat.zero_div, Nat.sub_zero]
    by_cases hrv : r ≤ v
    · simp only [hrv, ↓reduceIte]
      set q := p ^ r
      have hq : 0 < q := Nat.pow_pos hp.pos
      have hm_eq : q * (m / q) + m % q = m := Nat.div_add_mod m q
      have hk_eq : q * (k / q) + k % q = k := Nat.div_add_mod k q
      have hm_mod : m % q < q := Nat.mod_lt m hq
      have hk_mod : k % q < q := Nat.mod_lt k hq
      have hhi : m + k < (m / q + k / q + 2) * q := by
        have : (m / q + k / q + 2) * q = q * (m / q) + q * (k / q) + q + q := by ring
        omega
      have hdiv : (m + k) / q < m / q + k / q + 2 := (Nat.div_lt_iff_lt_mul hq).mpr hhi
      have hdiv' : (m + k) / p ^ r ≤ k / p ^ r + 1 + m / p ^ r := by
        change (m + k) / q ≤ k / q + 1 + m / q
        omega
      exact Nat.sub_le_iff_le_add.mpr hdiv'
    · simp only [hrv, ↓reduceIte, add_zero]
      have hzero : #{x ∈ Finset.Ioc m (m + k) | p ^ r ∣ x} = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro a ha hdvd
        have ha0 : a ≠ 0 := Nat.ne_of_gt (mem_Ioc_pos ha)
        have hle_a : r ≤ a.factorization p := (hp.pow_dvd_iff_le_factorization ha0).mp hdvd
        have hle_v : r ≤ v := by
          dsimp [v]
          rw [factorization_lcmInterval m k p]
          exact Finset.le_sup_of_le ha hle_a
        exact hrv hle_v
      rw [powerCount_eq_div_sub m k (p ^ r)] at hzero
      rw [hzero]
      exact Nat.zero_le _
  have hsum_le := Finset.sum_le_sum hstep
  rw [Finset.sum_add_distrib] at hsum_le
  have hind_le : (∑ r ∈ Finset.Ico 1 B, if r ≤ v then 1 else 0) ≤ v := by
    rw [Finset.sum_boole]
    have hsub : (Finset.Ico 1 B).filter (fun r => r ≤ v) ⊆ Finset.Icc 1 v := by
      intro r hr
      simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_Icc] at hr ⊢
      omega
    calc
      ((Finset.Ico 1 B).filter (fun r => r ≤ v)).card ≤ (Finset.Icc 1 v).card :=
        Finset.card_le_card hsub
      _ = v := by rw [Nat.card_Icc]; omega
  omega

/-- Elementary upper bound `Real.log (k!) <= (k + 1) * Real.log (k + 1) - k`. -/
private lemma log_factorial_le (k : ℕ) :
    Real.log (k.factorial : ℝ) ≤ ((k + 1 : ℕ) : ℝ) * Real.log ((k + 1 : ℕ) : ℝ) - (k : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep :
        Real.log ((k + 1 : ℕ) : ℝ) ≤
          ((k + 2 : ℕ) : ℝ) * Real.log ((k + 2 : ℕ) : ℝ) -
            ((k + 1 : ℕ) : ℝ) * Real.log ((k + 1 : ℕ) : ℝ) - 1 := by
      have hk1 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      have hk2 : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by positivity
      have hdiv_pos : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ) := div_pos hk2 hk1
      have hlog := Real.one_sub_inv_le_log_of_pos hdiv_pos
      rw [Real.log_div (ne_of_gt hk2) (ne_of_gt hk1)] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog (le_of_lt hk2)
      have hsimp : ((k + 2 : ℕ) : ℝ) * (1 - (((k + 2 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ))⁻¹) = 1 := by
        push_cast
        field_simp [ne_of_gt hk1, ne_of_gt hk2]
        ring
      rw [hsimp, mul_sub] at hmul
      have hcast : ((k + 2 : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
      have hmul_eq : ((k + 2 : ℕ) : ℝ) * Real.log ((k + 1 : ℕ) : ℝ) =
          ((k + 1 : ℕ) : ℝ) * Real.log ((k + 1 : ℕ) : ℝ) + Real.log ((k + 1 : ℕ) : ℝ) := by
        rw [hcast]; ring
      linarith
    rw [Nat.factorial_succ, Nat.cast_mul,
      Real.log_mul (by positivity) (by exact_mod_cast Nat.factorial_ne_zero k)]
    have hk_cast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
    linarith


private lemma sum_log_Ioc_ge (m k : ℕ) (hm : 1 ≤ m) :
    ((m + k : ℕ) : ℝ) * Real.log ((m + k : ℕ) : ℝ) - (m : ℝ) * Real.log (m : ℝ) - (k : ℝ) ≤
      ∑ x ∈ Finset.Ioc m (m + k), Real.log (x : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hset : Finset.Ioc m (m + (k + 1)) = insert (m + k + 1) (Finset.Ioc m (m + k)) := by
      ext x
      simp only [Finset.mem_Ioc, Finset.mem_insert]
      omega
    have hnm : m + k + 1 ∉ Finset.Ioc m (m + k) := by
      simp only [Finset.mem_Ioc]
      omega
    have hstep :
        ((m + (k + 1) : ℕ) : ℝ) * Real.log ((m + (k + 1) : ℕ) : ℝ) -
          ((m + k : ℕ) : ℝ) * Real.log ((m + k : ℕ) : ℝ) - 1 ≤
        Real.log ((m + k + 1 : ℕ) : ℝ) := by
      have hmk_pos : (0 : ℝ) < ((m + k : ℕ) : ℝ) := by exact_mod_cast (show 0 < m + k by omega)
      have hmk1_pos : (0 : ℝ) < ((m + k + 1 : ℕ) : ℝ) := by positivity
      have hdiv_pos : (0 : ℝ) < ((m + k + 1 : ℕ) : ℝ) / ((m + k : ℕ) : ℝ) :=
        div_pos hmk1_pos hmk_pos
      have hlog := Real.log_le_sub_one_of_pos hdiv_pos
      rw [Real.log_div (ne_of_gt hmk1_pos) (ne_of_gt hmk_pos)] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog (le_of_lt hmk_pos)
      have hsimp :
          ((m + k : ℕ) : ℝ) * (((m + k + 1 : ℕ) : ℝ) / ((m + k : ℕ) : ℝ) - 1) = 1 := by
        push_cast
        field_simp [ne_of_gt hmk_pos]
        ring
      rw [hsimp, mul_sub] at hmul
      have hcast1 : ((m + (k + 1) : ℕ) : ℝ) = ((m + k + 1 : ℕ) : ℝ) := by push_cast; ring
      have hcast2 : ((m + k + 1 : ℕ) : ℝ) = ((m + k : ℕ) : ℝ) + 1 := by push_cast; ring
      rw [hcast1]
      have hmul_eq : ((m + k + 1 : ℕ) : ℝ) * Real.log ((m + k + 1 : ℕ) : ℝ) =
          ((m + k : ℕ) : ℝ) * Real.log ((m + k + 1 : ℕ) : ℝ) + Real.log ((m + k + 1 : ℕ) : ℝ) := by
        rw [hcast2]; ring
      linarith
    rw [hset, Finset.sum_insert hnm]
    have hk_cast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
    rw [hk_cast]
    linarith

private lemma stirling_slope_mono {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (a + 1) * Real.log (a + 1) - a * Real.log a ≤
      (b + 1) * Real.log (b + 1) - b * Real.log b := by
  let g : ℝ → ℝ := fun x => (x + 1) * Real.log (x + 1) - x * Real.log x
  change g a ≤ g b
  have hg_deriv : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt g (Real.log (x + 1) - Real.log x) x := by
    intro x hx
    have hx_ne : x ≠ 0 := ne_of_gt hx
    have hx1_ne : x + 1 ≠ 0 := by linarith [Set.mem_Ioi.mp hx]
    have hd1 : HasDerivAt (fun t : ℝ => (t + 1) * Real.log (t + 1)) (Real.log (x + 1) + 1) x := by
      have ha1 : HasDerivAt (fun t : ℝ => t + 1) 1 x := (hasDerivAt_id x).add_const 1
      have hlog1 : HasDerivAt (fun t : ℝ => Real.log (t + 1)) (1 / (x + 1)) x := by
        simpa using ha1.log hx1_ne
      have hmul := ha1.mul hlog1
      have hval : 1 * Real.log (x + 1) + (x + 1) * (1 / (x + 1)) = Real.log (x + 1) + 1 := by
        field_simp [hx1_ne]
      rwa [hval] at hmul
    have hd2 : HasDerivAt (fun t : ℝ => t * Real.log t) (Real.log x + 1) x := by
      have hid : HasDerivAt (fun t : ℝ => t) 1 x := hasDerivAt_id x
      have hlog0 : HasDerivAt (fun t : ℝ => Real.log t) (1 / x) x := by simpa using (hasDerivAt_id x).log hx_ne
      have hmul := hid.mul hlog0
      have hval : 1 * Real.log x + x * (1 / x) = Real.log x + 1 := by
        field_simp [hx_ne]
      rwa [hval] at hmul
    have hsub := hd1.sub hd2
    have hval : (Real.log (x + 1) + 1) - (Real.log x + 1) = Real.log (x + 1) - Real.log x := by ring
    rwa [hval] at hsub
  have hg_cont : ContinuousOn g (Set.Ioi 0) := fun x hx =>
    (hg_deriv x hx).continuousAt.continuousWithinAt
  have hg_diff : DifferentiableOn ℝ g (interior (Set.Ioi 0)) := fun x hx =>
    (hg_deriv x (interior_subset hx)).differentiableAt.differentiableWithinAt
  have hg_nn : ∀ x ∈ interior (Set.Ioi 0), 0 ≤ deriv g x := by
    intro x hx
    have hx0 : 0 < x := interior_subset hx
    rw [(hg_deriv x hx0).deriv]
    have hle : Real.log x ≤ Real.log (x + 1) := Real.log_le_log hx0 (by linarith)
    linarith
  exact monotoneOn_of_deriv_nonneg (convex_Ioi 0) hg_cont hg_diff hg_nn ha (lt_of_lt_of_le ha hab) hab

private lemma log_choose_ge_stirling_sharp {m k : ℕ} {a_lo : ℝ}
    (hk : 1 ≤ k) (hm : 1 ≤ m) (ha_pos : 0 < a_lo) (ha_le : a_lo ≤ (m : ℝ) / (k : ℝ)) :
    (k : ℝ) * ((a_lo + 1) * Real.log (a_lo + 1) - a_lo * Real.log a_lo) -
      (Real.log ((k + 1 : ℕ) : ℝ) + 1) ≤
      Real.log (Nat.choose (m + k) k : ℝ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hch_pos : (0 : ℝ) < (Nat.choose (m + k) k : ℝ) :=
    by exact_mod_cast Nat.choose_pos (by omega)
  have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have hmul_eq :
      Real.log (k.factorial : ℝ) + Real.log (Nat.choose (m + k) k : ℝ) =
        ∑ x ∈ Finset.Ioc m (m + k), Real.log (x : ℝ) := by
    rw [← Real.log_mul (ne_of_gt hfac_pos) (ne_of_gt hch_pos)]
    have hprod_eq : ((k.factorial * Nat.choose (m + k) k : ℕ) : ℝ) =
        ∏ x ∈ Finset.Ioc m (m + k), (x : ℝ) := by
      rw [← Nat.cast_prod]
      exact_mod_cast factorial_mul_choose_eq_prod_Ioc m k
    rw [← Nat.cast_mul, hprod_eq]
    exact Real.log_prod (fun x hx => by
      have hx_pos : 0 < x := mem_Ioc_pos hx
      positivity)
  have hsum_ge := sum_log_Ioc_ge m k hm
  have hfac_ub := log_factorial_le k
  have hlog_diff :
      (k : ℝ) * (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)) ≤ 1 := by
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    rw [← Real.log_div (ne_of_gt hk1_pos) (ne_of_gt hk_pos)]
    have hle := Real.log_le_sub_one_of_pos (div_pos hk1_pos hk_pos)
    have hmul := mul_le_mul_of_nonneg_left hle (le_of_lt hk_pos)
    have hsimp : (k : ℝ) * (((k + 1 : ℕ) : ℝ) / (k : ℝ) - 1) = 1 := by
      push_cast
      field_simp [ne_of_gt hk_pos]
      ring
    linarith
  set α : ℝ := (m : ℝ) / (k : ℝ)
  have hα_pos : 0 < α := div_pos hm_pos hk_pos
  have hα1 : α + 1 = ((m + k : ℕ) : ℝ) / (k : ℝ) := by
    dsimp [α]
    push_cast
    field_simp [ne_of_gt hk_pos]
  have halg :
      ((m + k : ℕ) : ℝ) * Real.log ((m + k : ℕ) : ℝ) - (m : ℝ) * Real.log (m : ℝ) -
        (k : ℝ) * Real.log (k : ℝ) =
      (k : ℝ) * ((α + 1) * Real.log (α + 1) - α * Real.log α) := by
    have hmk_pos : (0 : ℝ) < ((m + k : ℕ) : ℝ) := by positivity
    rw [hα1, Real.log_div (ne_of_gt hmk_pos) (ne_of_gt hk_pos)]
    dsimp [α]
    rw [Real.log_div (ne_of_gt hm_pos) (ne_of_gt hk_pos)]
    push_cast
    field_simp [ne_of_gt hk_pos]
    ring
  have hmono :
      (a_lo + 1) * Real.log (a_lo + 1) - a_lo * Real.log a_lo ≤
        (α + 1) * Real.log (α + 1) - α * Real.log α :=
    stirling_slope_mono ha_pos ha_le
  have hmul_mono := mul_le_mul_of_nonneg_left hmono (le_of_lt hk_pos)
  have hk1_cast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
  rw [hk1_cast, add_mul, one_mul] at hfac_ub
  rw [hk1_cast, mul_sub] at hlog_diff
  rw [hk1_cast]
  linarith

/-- Express `Real.log n` as the prime-factorization sum `∑ p ∈ n.primeFactors, v_p(n) * log p`. -/
private lemma real_log_eq_sum_factorization {n : ℕ} (hn : 0 < n) :
    Real.log (n : ℝ) = ∑ p ∈ n.primeFactors, (n.factorization p : ℝ) * Real.log (p : ℝ) := by
  have hprod : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n :=
    Nat.factorization_prod_pow_eq_self (Nat.ne_of_gt hn)
  have hcast : ((∏ p ∈ n.primeFactors, p ^ n.factorization p : ℕ) : ℝ) = (n : ℝ) := by
    exact_mod_cast hprod
  rw [← hcast, Nat.cast_prod]
  rw [Real.log_prod (fun p hp => by
    have hpp : 0 < p := (Nat.prime_of_mem_primeFactors hp).pos
    positivity)]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Nat.cast_pow, Real.log_pow]

/-- Splitting `Real.log (Finset.lcmInterval m k)` under `6k`-smoothness into
prime powers `<= 2k`, higher prime powers `r >= 2`, and primes `2k < p <= 6k`. -/
private lemma log_lcmInterval_split_6k_smooth {m k : ℕ} (hk : 2 ≤ k)
    (hsmooth : ∀ p r : ℕ, p.Prime → 1 ≤ r → p ^ r ∣ Finset.lcmInterval m k → p ^ r ≤ 6 * k) :
    Real.log ((Finset.lcmInterval m k : ℕ) : ℝ) ≤
      Real.log ((Finset.lcmInterval 0 (2 * k) : ℕ) : ℝ) +
        ((Nat.sqrt (6 * k) + 1 : ℕ) : ℝ) * Real.log ((6 * k : ℕ) : ℝ) +
        (#{p ∈ Finset.Ioc (2 * k) (6 * k) | p.Prime ∧ p ∣ Finset.lcmInterval m k} : ℝ) *
          Real.log ((6 * k : ℕ) : ℝ) := by
  classical
  set L := Finset.lcmInterval m k
  set L0 := Finset.lcmInterval 0 (2 * k)
  have hL_pos : 0 < L := lcmInterval_pos m k
  have hL0_pos : 0 < L0 := lcmInterval_pos 0 (2 * k)
  have h6k_ge1 : (1 : ℝ) ≤ ((6 * k : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ 6 * k by omega)
  have hlog6k_nn : 0 ≤ Real.log ((6 * k : ℕ) : ℝ) := Real.log_nonneg h6k_ge1
  rw [real_log_eq_sum_factorization hL_pos, real_log_eq_sum_factorization hL0_pos]
  set P1 := L.primeFactors.filter (fun p => p ^ L.factorization p ≤ 2 * k)
  set P2 := L.primeFactors.filter (fun p => 2 * k < p ^ L.factorization p ∧ p ≤ 2 * k)
  set P3 := L.primeFactors.filter (fun p => 2 * k < p ^ L.factorization p ∧ 2 * k < p)
  have hpart :
      ∑ p ∈ L.primeFactors, (L.factorization p : ℝ) * Real.log (p : ℝ) =
        (∑ p ∈ P1, (L.factorization p : ℝ) * Real.log (p : ℝ)) +
        (∑ p ∈ P2, (L.factorization p : ℝ) * Real.log (p : ℝ)) +
        (∑ p ∈ P3, (L.factorization p : ℝ) * Real.log (p : ℝ)) := by
    have hsplit1 := (Finset.sum_filter_add_sum_filter_not L.primeFactors
      (fun p => p ^ L.factorization p ≤ 2 * k)
      (fun p => (L.factorization p : ℝ) * Real.log (p : ℝ))).symm
    have hsplit2 := (Finset.sum_filter_add_sum_filter_not
      (L.primeFactors.filter (fun p => ¬ p ^ L.factorization p ≤ 2 * k))
      (fun p => p ≤ 2 * k)
      (fun p => (L.factorization p : ℝ) * Real.log (p : ℝ))).symm
    have hP2_eq :
        (L.primeFactors.filter (fun p => ¬ p ^ L.factorization p ≤ 2 * k)).filter (fun p => p ≤ 2 * k) =
          P2 := by
      ext p; simp only [P2, Finset.mem_filter, not_le]; tauto
    have hP3_eq :
        (L.primeFactors.filter (fun p => ¬ p ^ L.factorization p ≤ 2 * k)).filter (fun p => ¬ p ≤ 2 * k) =
          P3 := by
      ext p; simp only [P3, Finset.mem_filter, not_le]; tauto
    rw [hsplit1, hsplit2, hP2_eq, hP3_eq, add_assoc]
  rw [hpart]
  have h1 : ∑ p ∈ P1, (L.factorization p : ℝ) * Real.log (p : ℝ) ≤
      ∑ p ∈ L0.primeFactors, (L0.factorization p : ℝ) * Real.log (p : ℝ) := by
    have hsub : P1 ⊆ L0.primeFactors := by
      intro p hp
      simp only [P1, Finset.mem_filter] at hp
      have hpr : p.Prime := Nat.prime_of_mem_primeFactors hp.1
      have hpd : p ∣ L := Nat.dvd_of_mem_primeFactors hp.1
      have hv_ge1 : 1 ≤ L.factorization p := by
        have := hpr.factorization_pos_of_dvd (Nat.ne_of_gt hL_pos) hpd
        omega
      have hp_le : p ≤ 2 * k := by
        have : p ^ 1 ≤ p ^ L.factorization p := Nat.pow_le_pow_right hpr.pos hv_ge1
        simpa using le_trans this hp.2
      have hmem_Ioc : p ∈ Finset.Ioc 0 (0 + 2 * k) := by
        simp [Finset.mem_Ioc, hpr.pos, hp_le]
      exact Nat.mem_primeFactors.mpr ⟨hpr, Finset.dvd_lcm hmem_Ioc, Nat.ne_of_gt hL0_pos⟩
    calc
      ∑ p ∈ P1, (L.factorization p : ℝ) * Real.log (p : ℝ)
        ≤ ∑ p ∈ P1, (L0.factorization p : ℝ) * Real.log (p : ℝ) := by
          refine Finset.sum_le_sum fun p hp => ?_
          simp only [P1, Finset.mem_filter] at hp
          have hpr : p.Prime := Nat.prime_of_mem_primeFactors hp.1
          have hlog_nn : 0 ≤ Real.log (p : ℝ) :=
            Real.log_nonneg (by exact_mod_cast hpr.one_lt.le)
          have hv_le : L.factorization p ≤ L0.factorization p := by
            rw [factorization_lcmInterval_zero (2 * k) p (by omega) hpr]
            exact Nat.le_log_of_pow_le hpr.one_lt hp.2
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hv_le) hlog_nn
      _ ≤ ∑ p ∈ L0.primeFactors, (L0.factorization p : ℝ) * Real.log (p : ℝ) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun p hp _ => ?_
          have hpr : p.Prime := Nat.prime_of_mem_primeFactors hp
          have hlog_nn : 0 ≤ Real.log (p : ℝ) :=
            Real.log_nonneg (by exact_mod_cast hpr.one_lt.le)
          exact mul_nonneg (Nat.cast_nonneg _) hlog_nn
  have h2 : ∑ p ∈ P2, (L.factorization p : ℝ) * Real.log (p : ℝ) ≤
      ((Nat.sqrt (6 * k) + 1 : ℕ) : ℝ) * Real.log ((6 * k : ℕ) : ℝ) := by
    have hsub : P2 ⊆ Finset.Icc 0 (Nat.sqrt (6 * k)) := by
      intro p hp
      simp only [P2, Finset.mem_filter] at hp
      have hpr : p.Prime := Nat.prime_of_mem_primeFactors hp.1
      have hpd : p ∣ L := Nat.dvd_of_mem_primeFactors hp.1
      have hv_ge1 : 1 ≤ L.factorization p := by
        have := hpr.factorization_pos_of_dvd (Nat.ne_of_gt hL_pos) hpd
        omega
      have hv_ge2 : 2 ≤ L.factorization p := by
        by_contra hlt
        have hv1 : L.factorization p = 1 := by omega
        rw [hv1, pow_one] at hp
        omega
      have hpow_le : p ^ L.factorization p ≤ 6 * k :=
        hsmooth p (L.factorization p) hpr hv_ge1 (Nat.ordProj_dvd L p)
      have hp2_le : p * p ≤ 6 * k := by
        have : p ^ 2 ≤ p ^ L.factorization p := Nat.pow_le_pow_right hpr.pos hv_ge2
        have : p * p = p ^ 2 := by ring
        omega
      simp only [Finset.mem_Icc]
      exact ⟨Nat.zero_le p, Nat.le_sqrt.mpr hp2_le⟩
    have hterm : ∀ p ∈ P2, (L.factorization p : ℝ) * Real.log (p : ℝ) ≤ Real.log ((6 * k : ℕ) : ℝ) := by
      intro p hp
      simp only [P2, Finset.mem_filter] at hp
      have hpr : p.Prime := Nat.prime_of_mem_primeFactors hp.1
      have hpd : p ∣ L := Nat.dvd_of_mem_primeFactors hp.1
      have hv_ge1 : 1 ≤ L.factorization p := by
        have := hpr.factorization_pos_of_dvd (Nat.ne_of_gt hL_pos) hpd
        omega
      have hpow_le : p ^ L.factorization p ≤ 6 * k :=
        hsmooth p (L.factorization p) hpr hv_ge1 (Nat.ordProj_dvd L p)
      rw [← Real.log_pow]
      have hpos : (0 : ℝ) < (p : ℝ) ^ L.factorization p := by
        have : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpr.pos
        positivity
      exact Real.log_le_log hpos (by exact_mod_cast hpow_le)
    calc
      ∑ p ∈ P2, (L.factorization p : ℝ) * Real.log (p : ℝ)
        ≤ ∑ _p ∈ P2, Real.log ((6 * k : ℕ) : ℝ) := Finset.sum_le_sum hterm
      _ = (P2.card : ℝ) * Real.log ((6 * k : ℕ) : ℝ) := by simp
      _ ≤ ((Nat.sqrt (6 * k) + 1 : ℕ) : ℝ) * Real.log ((6 * k : ℕ) : ℝ) := by
          have hcard : P2.card ≤ Nat.sqrt (6 * k) + 1 := by
            calc
              P2.card ≤ (Finset.Icc 0 (Nat.sqrt (6 * k))).card := Finset.card_le_card hsub
              _ = Nat.sqrt (6 * k) + 1 := by rw [Nat.card_Icc]; omega
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hlog6k_nn
  have h3 : ∑ p ∈ P3, (L.factorization p : ℝ) * Real.log (p : ℝ) ≤
      (#{p ∈ Finset.Ioc (2 * k) (6 * k) | p.Prime ∧ p ∣ L} : ℝ) * Real.log ((6 * k : ℕ) : ℝ) := by
    have hsub : P3 ⊆ (Finset.Ioc (2 * k) (6 * k)).filter (fun p => p.Prime ∧ p ∣ L) := by
      intro p hp
      simp only [P3, Finset.mem_filter] at hp
      have hpr : p.Prime := Nat.prime_of_mem_primeFactors hp.1
      have hpd : p ∣ L := Nat.dvd_of_mem_primeFactors hp.1
      have hp_le : p ≤ 6 * k := by
        simpa using hsmooth p 1 hpr le_rfl (by simpa using hpd)
      simp only [Finset.mem_filter, Finset.mem_Ioc]
      exact ⟨⟨hp.2.2, hp_le⟩, hpr, hpd⟩
    have hterm : ∀ p ∈ P3, (L.factorization p : ℝ) * Real.log (p : ℝ) ≤ Real.log ((6 * k : ℕ) : ℝ) := by
      intro p hp
      simp only [P3, Finset.mem_filter] at hp
      have hpr : p.Prime := Nat.prime_of_mem_primeFactors hp.1
      have hpd : p ∣ L := Nat.dvd_of_mem_primeFactors hp.1
      have hv_ge1 : 1 ≤ L.factorization p := by
        have := hpr.factorization_pos_of_dvd (Nat.ne_of_gt hL_pos) hpd
        omega
      have hpow_le : p ^ L.factorization p ≤ 6 * k :=
        hsmooth p (L.factorization p) hpr hv_ge1 (Nat.ordProj_dvd L p)
      rw [← Real.log_pow]
      have hpos : (0 : ℝ) < (p : ℝ) ^ L.factorization p := by
        have : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpr.pos
        positivity
      exact Real.log_le_log hpos (by exact_mod_cast hpow_le)
    calc
      ∑ p ∈ P3, (L.factorization p : ℝ) * Real.log (p : ℝ)
        ≤ ∑ _p ∈ P3, Real.log ((6 * k : ℕ) : ℝ) := Finset.sum_le_sum hterm
      _ = (P3.card : ℝ) * Real.log ((6 * k : ℕ) : ℝ) := by simp
      _ ≤ (#{p ∈ Finset.Ioc (2 * k) (6 * k) | p.Prime ∧ p ∣ L} : ℝ) * Real.log ((6 * k : ℕ) : ℝ) := by
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub) hlog6k_nn
  linarith


private lemma large_prime_count_le_sifted_sum_capped {m k z j_lo j_hi : ℕ}
    {a_lo a_hi : ℝ}
    (hk : 1 ≤ k) (hz : 1000 ≤ z) (hz_le : z ≤ 2 * k)
    (ha_lo : a_lo * (k : ℝ) ≤ (m : ℝ))
    (ha_hi : (m : ℝ) ≤ a_hi * (k : ℝ))
    (hj_range : ∀ p j : ℕ, 2 * k < p → p ≤ 6 * k → m < p * j → p * j ≤ m + k →
      j_lo ≤ j ∧ j ≤ j_hi) :
    (#{p ∈ Finset.Ioc (2 * k) (6 * k) | p.Prime ∧ p ∣ Finset.lcmInterval m k} : ℝ) ≤
      ∑ j ∈ Finset.Icc j_lo j_hi,
        (((k : ℝ) * max (0 : ℝ) (min ((1 : ℝ) / (j : ℝ))
            (min (6 - a_lo / (j : ℝ)) ((a_hi + 1) / (j : ℝ) - 2)))) /
            (Real.log (z : ℝ) + 866 / 1000) +
          ((18 / 5 : ℝ) * (z : ℝ) / (Real.log (z : ℝ) + 866 / 1000)) ^ 2) := by
  let siftedIntSet : ℝ → ℝ → ℕ → Finset ℤ := fun a h z =>
    open Classical in
    (Finset.Ioc ⌊a⌋ ⌊a + h⌋).filter (fun n => ∀ p : ℕ, p.Prime → p ≤ z → ¬ ((p : ℤ) ∣ n))
  classical
  set J := Finset.Icc j_lo j_hi
  set P := (Finset.Ioc (2 * k) (6 * k)).filter (fun p => p.Prime ∧ p ∣ Finset.lcmInterval m k)
  let aJ : ℕ → ℝ := fun j => max ((m : ℝ) / (j : ℝ)) ((2 * k : ℕ) : ℝ)
  let bJ : ℕ → ℝ := fun j => min (((m + k : ℕ) : ℝ) / (j : ℝ)) ((6 * k : ℕ) : ℝ)
  let hJ : ℕ → ℝ := fun j => max (0 : ℝ) (bJ j - aJ j)
  have hsub : P.image (fun p : ℕ => (p : ℤ)) ⊆
      J.biUnion (fun j => siftedIntSet (aJ j) (hJ j) z) := by
    intro pz hpz
    simp only [Finset.mem_image, P, Finset.mem_filter, Finset.mem_Ioc] at hpz
    obtain ⟨p, ⟨⟨hp_gt, hp_le⟩, hp_prime, hp_dvd⟩, rfl⟩ := hpz
    have hv_ge1 : 1 ≤ (Finset.lcmInterval m k).factorization p := by
      have := hp_prime.factorization_pos_of_dvd (Nat.ne_of_gt (lcmInterval_pos m k)) hp_dvd; omega
    rw [factorization_lcmInterval m k p] at hv_ge1
    have hne : (Finset.Ioc m (m + k)).Nonempty := ⟨m + 1, by simp [Finset.mem_Ioc]; omega⟩
    obtain ⟨x, hx_mem, hx_eq⟩ := Finset.exists_mem_eq_sup (Finset.Ioc m (m + k)) hne (fun a => a.factorization p)
    have hpx : p ∣ x := by
      rw [hx_eq] at hv_ge1
      exact (hp_prime.dvd_iff_one_le_factorization (Nat.ne_of_gt (mem_Ioc_pos hx_mem))).mpr hv_ge1
    obtain ⟨j, hj_eq⟩ := hpx
    have hx_bounds := Finset.mem_Ioc.mp hx_mem
    have hmj : m < p * j := by omega
    have hmkj : p * j ≤ m + k := by omega
    have hj_mem : j ∈ J := Finset.mem_Icc.mpr (hj_range p j hp_gt hp_le hmj hmkj)
    have hj_pos : (0 : ℝ) < (j : ℝ) := by
      exact_mod_cast (Nat.pos_of_mul_pos_left (hj_eq ▸ mem_Ioc_pos hx_mem))
    refine Finset.mem_biUnion.mpr ⟨j, hj_mem, ?_⟩
    simp only [siftedIntSet, Finset.mem_filter, Finset.mem_Ioc]
    have hp_gt_aJ : aJ j < (p : ℝ) :=
      max_lt ((div_lt_iff₀ hj_pos).mpr (by exact_mod_cast hmj)) (by exact_mod_cast hp_gt)
    have hp_le_bJ : (p : ℝ) ≤ bJ j :=
      le_min ((le_div_iff₀ hj_pos).mpr (by exact_mod_cast hmkj)) (by exact_mod_cast hp_le)
    have hb_le_ah : bJ j ≤ aJ j + hJ j := by dsimp only [hJ]; linarith [le_max_right (0 : ℝ) (bJ j - aJ j)]
    refine ⟨⟨Int.floor_lt.mpr (by exact_mod_cast hp_gt_aJ),
      Int.le_floor.mpr (by exact_mod_cast le_trans hp_le_bJ hb_le_ah)⟩, ?_⟩
    intro q hq hqz hqp
    have hq_eq : q = p := (Nat.prime_dvd_prime_iff_eq hq hp_prime).mp (Int.natCast_dvd_natCast.mp hqp)
    omega
  have hcard_le : P.card ≤ ∑ j ∈ J, (siftedIntSet (aJ j) (hJ j) z).card := by
    calc
      P.card = (P.image (fun p : ℕ => (p : ℤ))).card := (Finset.card_image_of_injective P Int.ofNat_injective).symm
      _ ≤ (J.biUnion (fun j => siftedIntSet (aJ j) (hJ j) z)).card := Finset.card_le_card hsub
      _ ≤ ∑ j ∈ J, (siftedIntSet (aJ j) (hJ j) z).card := Finset.card_biUnion_le
  have hlogz_pos : 0 < Real.log (z : ℝ) + 866 / 1000 := by
    have := Real.log_pos (by exact_mod_cast (show 1 < z by omega) : (1 : ℝ) < (z : ℝ)); linarith
  have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  calc
    (P.card : ℝ)
      ≤ ∑ j ∈ J, ((siftedIntSet (aJ j) (hJ j) z).card : ℝ) := by exact_mod_cast hcard_le
    _ ≤ ∑ j ∈ J, (hJ j / (Real.log (z : ℝ) + 866 / 1000) +
          ((18 / 5 : ℝ) * (z : ℝ) / (Real.log (z : ℝ) + 866 / 1000)) ^ 2) :=
        Finset.sum_le_sum fun j _ => selberg_sieve_interval_card_sharp z hz (aJ j) (hJ j) (le_max_left _ _)
    _ ≤ ∑ j ∈ J,
          (((k : ℝ) * max (0 : ℝ) (min ((1 : ℝ) / (j : ℝ))
              (min (6 - a_lo / (j : ℝ)) ((a_hi + 1) / (j : ℝ) - 2)))) /
              (Real.log (z : ℝ) + 866 / 1000) +
            ((18 / 5 : ℝ) * (z : ℝ) / (Real.log (z : ℝ) + 866 / 1000)) ^ 2) := by
        refine Finset.sum_le_sum fun j hj => ?_
        have hhj_le :
            hJ j ≤ (k : ℝ) * max (0 : ℝ) (min ((1 : ℝ) / (j : ℝ))
              (min (6 - a_lo / (j : ℝ)) ((a_hi + 1) / (j : ℝ) - 2))) := by
          dsimp only [hJ]
          refine max_le (mul_nonneg hk_nn (le_max_left _ _)) ?_
          refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_right _ _) hk_nn)
          have hmul_min : ∀ x y : ℝ, (k : ℝ) * min x y = min ((k : ℝ) * x) ((k : ℝ) * y) := by
            intro x y; rcases le_total x y with h | h
            · rw [min_eq_left h, min_eq_left (mul_le_mul_of_nonneg_left h hk_nn)]
            · rw [min_eq_right h, min_eq_right (mul_le_mul_of_nonneg_left h hk_nn)]
          rw [hmul_min, hmul_min]
          refine le_min ?_ (le_min ?_ ?_)
          · have h1 : bJ j ≤ ((m + k : ℕ) : ℝ) / (j : ℝ) := min_le_left _ _
            have h2 : (m : ℝ) / (j : ℝ) ≤ aJ j := le_max_left _ _
            have hsub_eq : ((m + k : ℕ) : ℝ) / (j : ℝ) - (m : ℝ) / (j : ℝ) = (k : ℝ) * ((1 : ℝ) / (j : ℝ)) := by
              push_cast; ring
            linarith
          · have h1 : bJ j ≤ ((6 * k : ℕ) : ℝ) := min_le_right _ _
            have h2 : (m : ℝ) / (j : ℝ) ≤ aJ j := le_max_left _ _
            have h3 : a_lo * (k : ℝ) / (j : ℝ) ≤ (m : ℝ) / (j : ℝ) :=
              div_le_div_of_nonneg_right ha_lo (Nat.cast_nonneg j)
            have h6k : ((6 * k : ℕ) : ℝ) = 6 * (k : ℝ) := by push_cast; ring
            have hmul_eq : (k : ℝ) * (6 - a_lo / (j : ℝ)) = 6 * (k : ℝ) - a_lo * (k : ℝ) / (j : ℝ) := by ring
            linarith
          · have h1 : bJ j ≤ ((m + k : ℕ) : ℝ) / (j : ℝ) := min_le_left _ _
            have h2 : ((2 * k : ℕ) : ℝ) ≤ aJ j := le_max_right _ _
            have h3 : ((m + k : ℕ) : ℝ) / (j : ℝ) ≤ ((a_hi + 1) * (k : ℝ)) / (j : ℝ) :=
              div_le_div_of_nonneg_right (by push_cast; linarith) (Nat.cast_nonneg j)
            have h2k : ((2 * k : ℕ) : ℝ) = 2 * (k : ℝ) := by push_cast; ring
            have hmul_eq : (k : ℝ) * ((a_hi + 1) / (j : ℝ) - 2) = ((a_hi + 1) * (k : ℝ)) / (j : ℝ) - 2 * (k : ℝ) := by ring
            linarith
        linarith [div_le_div_of_nonneg_right hhj_le (le_of_lt hlogz_pos)]

-- =============================================================================
-- SECTION 4: SHARPENED ANALYTIC THRESHOLD (m >= 2 ^ 170, 30k <= m < 324k)
-- =============================================================================

private lemma exp_ge_pow_ten_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    (x / 10) ^ 10 ≤ Real.exp x := by
  have hpow : (x / 10) ^ 10 ≤ (Real.exp (x / 10)) ^ 10 :=
    pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (x / 10)]) 10
  have hexp10 : (Real.exp (x / 10)) ^ 10 = Real.exp x := by rw [← Real.exp_nat_mul]; congr 1; ring
  linarith

private lemma k_pos_of_pow_170_le_m_lt_324k {k m : ℕ}
    (hm : 2 ^ 170 ≤ m) (hm324 : m < 324 * k) : 0 < k := by
  by_contra hk0
  have hkeq : k = 0 := by omega
  subst hkeq; simp at hm324

private lemma log_k_ge_112_of_pow_170_le_m_lt_324k {k m : ℕ}
    (hm : 2 ^ 170 ≤ m) (hm324 : m < 324 * k) : (112 : ℝ) ≤ Real.log (k : ℝ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast k_pos_of_pow_170_le_m_lt_324k hm hm324
  have hpow_le : (2 : ℝ) ^ 170 ≤ ((324 : ℕ) : ℝ) * (k : ℝ) := by
    exact_mod_cast le_trans hm (Nat.le_of_lt hm324)
  have hlog := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ 170) hpow_le
  rw [Real.log_pow, Real.log_mul (by positivity) (ne_of_gt hk_pos)] at hlog
  push_cast at hlog; linarith [log_two_gt_693147, log_324_lt_5782]

private lemma log_k_ge_114_of_pow_170_le_m_lt_42k {k m : ℕ}
    (hm : 2 ^ 170 ≤ m) (hm42 : m < 42 * k) : (114 : ℝ) ≤ Real.log (k : ℝ) := by
  have hk_pos_nat : 0 < k := by
    by_contra hk0; have hkeq : k = 0 := by omega
    subst hkeq; simp at hm42
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk_pos_nat
  have hpow_le : (2 : ℝ) ^ 170 ≤ ((42 : ℕ) : ℝ) * (k : ℝ) := by
    exact_mod_cast le_trans hm (Nat.le_of_lt hm42)
  have hlog := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ 170) hpow_le
  rw [Real.log_pow, Real.log_mul (by positivity) (ne_of_gt hk_pos)] at hlog
  push_cast at hlog; linarith [log_two_gt_693147, log_42_lt_3738]

private lemma two_le_k_of_log_ge_112 {k : ℕ} (hk_pos : 0 < k) (hL : (112 : ℝ) ≤ Real.log (k : ℝ)) :
    2 ≤ k := by
  by_contra hlt; have hk1 : k = 1 := by omega
  subst hk1; simp at hL; linarith

/-- Core analytic estimates at `L = Real.log k >= 112`, with logarithmically boosted sieve level
`z = Nat.floor (Real.sqrt (k * L / 32000))`. -/
private lemma selberg_z_core_bounds {k : ℕ} (hk_pos_nat : 0 < k)
    (hL_ge : (112 : ℝ) ≤ Real.log (k : ℝ)) :
    let L : ℝ := Real.log (k : ℝ)
    let z : ℕ := Nat.floor (Real.sqrt ((k : ℝ) * L / 32000))
    1000 ≤ z ∧
    z ≤ 2 * k ∧
    (1 / 2 : ℝ) * L - 1965 / 1000 ≤ Real.log (z : ℝ) + 866 / 1000 ∧
    ((114 : ℝ) ≤ L → (1 / 2 : ℝ) * L - 1956 / 1000 ≤ Real.log (z : ℝ) + 866 / 1000) ∧
    (z : ℝ) ^ 2 ≤ (k : ℝ) * L / 32000 ∧
    ((Nat.sqrt (6 * k) + 1 : ℕ) : ℝ) * Real.log ((6 * k : ℕ) : ℝ) ≤ (k : ℝ) / 10000 ∧
    Real.log ((k + 1 : ℕ) : ℝ) + 1 ≤ (k : ℝ) / 10000 := by
  dsimp only
  set L : ℝ := Real.log (k : ℝ)
  set z : ℕ := Nat.floor (Real.sqrt ((k : ℝ) * L / 32000))
  have hL_pos : 0 < L := by linarith
  have hk_ge2 : 2 ≤ k := two_le_k_of_log_ge_112 hk_pos_nat hL_ge
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk_pos_nat
  have hexp_L : Real.exp L = (k : ℝ) := Real.exp_log hk_pos
  have hL9_ge : (112 : ℝ) ^ 9 ≤ L ^ 9 := pow_le_pow_left₀ (by norm_num) hL_ge 9
  have hL10_ge : (112 : ℝ) ^ 10 ≤ L ^ 10 := pow_le_pow_left₀ (by norm_num) hL_ge 10
  have hk_ge_big : (32000000000 : ℝ) ≤ (k : ℝ) * L := by
    have h10 := exp_ge_pow_ten_of_nonneg (le_of_lt hL_pos); rw [hexp_L] at h10
    have hpow10 : (L / 10) ^ 10 = L ^ 10 / (10 : ℝ) ^ 10 := by ring
    have hnum : (32000000000 : ℝ) * (10 : ℝ) ^ 10 ≤ (112 : ℝ) ^ 10 * 112 := by norm_num
    have hL11_ge : (112 : ℝ) ^ 10 * 112 ≤ L ^ 10 * L := mul_le_mul hL10_ge hL_ge (by norm_num) (by positivity)
    have hdiv : (32000000000 : ℝ) ≤ (L ^ 10 / (10 : ℝ) ^ 10) * L := by
      have hrew : (L ^ 10 / (10 : ℝ) ^ 10) * L = (L ^ 10 * L) / (10 : ℝ) ^ 10 := by ring
      rw [hrew, le_div_iff₀ (by norm_num : (0 : ℝ) < (10 : ℝ) ^ 10)]; linarith
    linarith [mul_le_mul_of_nonneg_right h10 (le_of_lt hL_pos)]
  have hrealz_ge : (1000 : ℝ) ≤ Real.sqrt ((k : ℝ) * L / 32000) := by
    rw [Real.le_sqrt (by norm_num) (by positivity), le_div_iff₀ (by norm_num : (0 : ℝ) < 32000)]; linarith
  have hz_ge_1000 : 1000 ≤ z := Nat.le_floor (by exact_mod_cast hrealz_ge)
  have hz_le_real : (z : ℝ) ≤ Real.sqrt ((k : ℝ) * L / 32000) := Nat.floor_le (by positivity)
  have hz_le_2k : z ≤ 2 * k := by
    have hL_le_k : L ≤ (k : ℝ) := by linarith [Real.log_le_sub_one_of_pos hk_pos]
    have h1 : (z : ℝ) ≤ (2 * k : ℝ) := by
      have hdiv_le : (k : ℝ) * L / 32000 ≤ (k : ℝ) ^ 2 := by
        rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 32000)]; nlinarith
      have hsq_le : Real.sqrt ((k : ℝ) * L / 32000) ≤ Real.sqrt ((k : ℝ) ^ 2) := Real.sqrt_le_sqrt hdiv_le
      rw [Real.sqrt_sq (le_of_lt hk_pos)] at hsq_le; linarith
    exact_mod_cast h1
  have hz_ge_frac : (999 / 1000 : ℝ) * Real.sqrt ((k : ℝ) * L / 32000) ≤ (z : ℝ) := by
    linarith [Nat.lt_floor_add_one (Real.sqrt ((k : ℝ) * L / 32000))]
  have hlogz_raw :
      (1 / 2 : ℝ) * L + (1 / 2 : ℝ) * Real.log L - 10375 / 2000 - 1 / 500 ≤ Real.log (z : ℝ) := by
    have hsqrt_pos : 0 < Real.sqrt ((k : ℝ) * L / 32000) := by positivity
    have hraw := Real.log_le_log (by positivity : 0 < (999 / 1000 : ℝ) * Real.sqrt ((k : ℝ) * L / 32000)) hz_ge_frac
    rw [Real.log_mul (by norm_num) (ne_of_gt hsqrt_pos), Real.log_sqrt (by positivity),
      Real.log_div (show ((k : ℝ) * L) ≠ 0 by positivity) (by norm_num : (32000 : ℝ) ≠ 0),
      Real.log_mul (ne_of_gt hk_pos) (ne_of_gt hL_pos)] at hraw
    have hlog_frac : -(1 / 500 : ℝ) ≤ Real.log (999 / 1000 : ℝ) := by
      have hinv : Real.log (999 / 1000 : ℝ) = -Real.log (1000 / 999 : ℝ) := by rw [← Real.log_inv]; congr 1; norm_num
      rw [hinv]; linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1000 / 999 by norm_num)]
    have h32000 : Real.log (32000 : ℝ) < 10375 / 1000 := by simpa using log_32000_lt_10375
    linarith
  have hlogz_ge_112 : (1 / 2 : ℝ) * L - 1965 / 1000 ≤ Real.log (z : ℝ) + 866 / 1000 := by
    have hlogL := le_trans (le_of_lt log_112_gt_4718) (Real.log_le_log (by norm_num) hL_ge)
    linarith
  have hlogz_ge_114 : (114 : ℝ) ≤ L → (1 / 2 : ℝ) * L - 1956 / 1000 ≤ Real.log (z : ℝ) + 866 / 1000 := by
    intro hL114
    have hlogL := le_trans (le_of_lt log_114_gt_4736) (Real.log_le_log (by norm_num) hL114)
    linarith
  have hz_sq : (z : ℝ) ^ 2 ≤ (k : ℝ) * L / 32000 := by
    have h := pow_le_pow_left₀ (Nat.cast_nonneg z) hz_le_real 2
    rwa [Real.sq_sqrt (by positivity)] at h
  have hlog6k_2L : Real.log ((6 * k : ℕ) : ℝ) ≤ 2 * L := by
    rw [Nat.cast_mul, Real.log_mul (by norm_num) (ne_of_gt hk_pos)]
    have h6cast : ((6 : ℕ) : ℝ) = 6 := by norm_num
    rw [h6cast]; linarith [log_six_lt_1792]
  have hlog6k_nn : 0 ≤ Real.log ((6 * k : ℕ) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ 6 * k by omega))
  have herr2 :
      ((Nat.sqrt (6 * k) + 1 : ℕ) : ℝ) * Real.log ((6 * k : ℕ) : ℝ) ≤ (k : ℝ) / 10000 := by
    have hsq_le : ((Nat.sqrt (6 * k) + 1 : ℕ) : ℝ) ≤ 4 * Real.sqrt (k : ℝ) := by
      have h1 : (Nat.sqrt (6 * k) : ℝ) ≤ Real.sqrt (6 * (k : ℝ)) :=
        Real.le_sqrt_of_sq_le (by rw [sq]; exact_mod_cast Nat.sqrt_le (6 * k))
      have h2 : Real.sqrt (6 * (k : ℝ)) ≤ 3 * Real.sqrt (k : ℝ) := by
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 6)]
        exact mul_le_mul_of_nonneg_right (by rw [Real.sqrt_le_left (by norm_num)]; norm_num) (Real.sqrt_nonneg _)
      have h3 : (1 : ℝ) ≤ Real.sqrt (k : ℝ) := by
        rw [Real.le_sqrt (by norm_num) (le_of_lt hk_pos)]; exact_mod_cast (show 1 ≤ k by omega)
      push_cast; linarith
    have hmul := mul_le_mul hsq_le hlog6k_2L hlog6k_nn (by positivity)
    have hsqrt_eq : Real.sqrt (k : ℝ) = Real.exp (L / 2) := by
      rw [Real.sqrt_eq_iff_mul_self_eq (le_of_lt hk_pos) (le_of_lt (Real.exp_pos (L / 2))), ← Real.exp_add]
      have hhalf : L / 2 + L / 2 = L := by ring
      rw [hhalf]; exact hexp_L.symm
    have hsqrt_ge : 80000 * L ≤ Real.sqrt (k : ℝ) := by
      rw [hsqrt_eq]
      have h10 := exp_ge_pow_ten_of_nonneg (show 0 ≤ L / 2 by linarith)
      have hpow10 : (L / 2 / 10) ^ 10 = L ^ 9 * L / (20 : ℝ) ^ 10 := by ring
      have hnum : (80000 : ℝ) * (20 : ℝ) ^ 10 ≤ (112 : ℝ) ^ 9 := by norm_num
      have hmul2 := mul_le_mul_of_nonneg_right (le_trans hnum hL9_ge) (le_of_lt hL_pos)
      have hdiv : 80000 * L ≤ L ^ 9 * L / (20 : ℝ) ^ 10 := by
        rw [le_div_iff₀ (by norm_num : (0 : ℝ) < (20 : ℝ) ^ 10)]; linarith
      linarith
    have hfin : 4 * Real.sqrt (k : ℝ) * (2 * L) ≤ (k : ℝ) / 10000 := by
      have hmul_sq := mul_le_mul_of_nonneg_left hsqrt_ge (Real.sqrt_nonneg (k : ℝ))
      rw [Real.mul_self_sqrt (le_of_lt hk_pos)] at hmul_sq
      linarith
    linarith
  have herr3 : Real.log ((k + 1 : ℕ) : ℝ) + 1 ≤ (k : ℝ) / 10000 := by
    have hlog_k1 : Real.log ((k + 1 : ℕ) : ℝ) ≤ 2 * L :=
      le_trans (Real.log_le_log (by positivity) (by exact_mod_cast (show k + 1 ≤ 6 * k by omega))) hlog6k_2L
    have hk_ge_L : 80000 * L ≤ (k : ℝ) := by
      have h10 := exp_ge_pow_ten_of_nonneg (le_of_lt hL_pos); rw [hexp_L] at h10
      have hpow10 : (L / 10) ^ 10 = L ^ 9 * L / (10 : ℝ) ^ 10 := by ring
      have hnum : (80000 : ℝ) * (10 : ℝ) ^ 10 ≤ (112 : ℝ) ^ 9 := by norm_num
      have hmul2 := mul_le_mul_of_nonneg_right (le_trans hnum hL9_ge) (le_of_lt hL_pos)
      have hdiv : 80000 * L ≤ L ^ 9 * L / (10 : ℝ) ^ 10 := by
        rw [le_div_iff₀ (by norm_num : (0 : ℝ) < (10 : ℝ) ^ 10)]; linarith
      linarith
    linarith
  exact ⟨hz_ge_1000, hz_le_2k, hlogz_ge_112, hlogz_ge_114, hz_sq, herr2, herr3⟩

private lemma log_choose_le_lcmInterval {m k : ℕ} :
    Real.log (Nat.choose (m + k) k : ℝ) ≤ Real.log ((Finset.lcmInterval m k : ℕ) : ℝ) := by
  have hch_pos : 0 < Nat.choose (m + k) k := Nat.choose_pos (by omega)
  have hLm_pos : 0 < Finset.lcmInterval m k := lcmInterval_pos m k
  rw [real_log_eq_sum_factorization hch_pos, real_log_eq_sum_factorization hLm_pos]
  have hsub : (Nat.choose (m + k) k).primeFactors ⊆ (Finset.lcmInterval m k).primeFactors := by
    intro p hp
    have hpr : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hpd : p ∣ Nat.choose (m + k) k := Nat.dvd_of_mem_primeFactors hp
    have hv_pos : 0 < (Nat.choose (m + k) k).factorization p :=
      hpr.factorization_pos_of_dvd (Nat.ne_of_gt hch_pos) hpd
    have hv_le := choose_factorization_le_lcmInterval m k p hpr
    have hpl : p ∣ Finset.lcmInterval m k :=
      (hpr.dvd_iff_one_le_factorization (Nat.ne_of_gt hLm_pos)).mpr (by omega)
    exact Nat.mem_primeFactors.mpr ⟨hpr, hpl, Nat.ne_of_gt hLm_pos⟩
  calc
    ∑ p ∈ (Nat.choose (m + k) k).primeFactors,
        ((Nat.choose (m + k) k).factorization p : ℝ) * Real.log (p : ℝ)
      ≤ ∑ p ∈ (Nat.choose (m + k) k).primeFactors,
          ((Finset.lcmInterval m k).factorization p : ℝ) * Real.log (p : ℝ) := by
        refine Finset.sum_le_sum fun p hp => ?_
        have hpr : p.Prime := Nat.prime_of_mem_primeFactors hp
        have hlog_nn : 0 ≤ Real.log (p : ℝ) :=
          Real.log_nonneg (by exact_mod_cast hpr.one_lt.le)
        exact mul_le_mul_of_nonneg_right
          (by exact_mod_cast choose_factorization_le_lcmInterval m k p hpr) hlog_nn
    _ ≤ ∑ p ∈ (Finset.lcmInterval m k).primeFactors,
          ((Finset.lcmInterval m k).factorization p : ℝ) * Real.log (p : ℝ) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun p hp _ => ?_
        have hpr : p.Prime := Nat.prime_of_mem_primeFactors hp
        have hlog_nn : 0 ≤ Real.log (p : ℝ) :=
          Real.log_nonneg (by exact_mod_cast hpr.one_lt.le)
        exact mul_nonneg (Nat.cast_nonneg _) hlog_nn


set_option maxHeartbeats 800000 in
private theorem no_6k_smooth_30k_to_324k_ge_2_pow_170 {k m : ℕ}
    (hm_ge : 2 ^ 170 ≤ m) (hm_lo : 30 * k ≤ m) (hm_hi : m < 324 * k)
    (hpsi : Real.log ((Finset.lcmInterval 0 (2 * k) : ℕ) : ℝ) ≤ (26 / 25 : ℝ) * ((2 * k : ℕ) : ℝ))
    (hsmooth : ∀ p r : ℕ, p.Prime → 1 ≤ r → p ^ r ∣ Finset.lcmInterval m k → p ^ r ≤ 6 * k) :
    False := by
  have hk_pos_nat : 0 < k := k_pos_of_pow_170_le_m_lt_324k hm_ge hm_hi
  have hL_ge112 : (112 : ℝ) ≤ Real.log (k : ℝ) := log_k_ge_112_of_pow_170_le_m_lt_324k hm_ge hm_hi
  obtain ⟨hz_ge_1000, hz_le_2k, hlogz_ge_112, hlogz_ge_114, hz_sq, herr2, herr3⟩ :=
    selberg_z_core_bounds hk_pos_nat hL_ge112
  set L : ℝ := Real.log (k : ℝ)
  set z : ℕ := Nat.floor (Real.sqrt ((k : ℝ) * L / 32000))
  have hL_pos : 0 < L := by linarith
  have hk_ge2 : 2 ≤ k := two_le_k_of_log_ge_112 hk_pos_nat hL_ge112
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk_pos_nat
  have hm_pos : 1 ≤ m := by clear hm_ge; omega
  have hlogz_den_pos : 0 < Real.log (z : ℝ) + 866 / 1000 := by linarith
  have hlog6k_le : Real.log ((6 * k : ℕ) : ℝ) ≤ L + 1792 / 1000 := by
    rw [Nat.cast_mul, Real.log_mul (by norm_num) (ne_of_gt hk_pos)]
    have h6cast : ((6 : ℕ) : ℝ) = 6 := by norm_num
    rw [h6cast]; linarith [log_six_lt_1792]
  have hlog6k_nn : 0 ≤ Real.log ((6 * k : ℕ) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ 6 * k by clear hm_ge; omega))
  have hchoose_le_lcm := log_choose_le_lcmInterval (m := m) (k := k)
  have hsplit := log_lcmInterval_split_6k_smooth hk_ge2 hsmooth
  have hpsi_cast : Real.log ((Finset.lcmInterval 0 (2 * k) : ℕ) : ℝ) ≤ (208 : ℝ) / 100 * (k : ℝ) := by
    have h1 : (26 / 25 : ℝ) * ((2 * k : ℕ) : ℝ) = (208 : ℝ) / 100 * (k : ℝ) := by push_cast; ring
    linarith
  have hrem_term :
      ((18 / 5 : ℝ) * (z : ℝ) / (Real.log (z : ℝ) + 866 / 1000)) ^ 2 * Real.log ((6 * k : ℕ) : ℝ) ≤
      (324 / 800000 : ℝ) * (k : ℝ) *
        ((L / (Real.log (z : ℝ) + 866 / 1000)) *
          (Real.log ((6 * k : ℕ) : ℝ) / (Real.log (z : ℝ) + 866 / 1000))) := by
    have hrew :
        ((18 / 5 : ℝ) * (z : ℝ) / (Real.log (z : ℝ) + 866 / 1000)) ^ 2 * Real.log ((6 * k : ℕ) : ℝ) =
        (324 / 25 : ℝ) * (z : ℝ) ^ 2 * (Real.log ((6 * k : ℕ) : ℝ) / (Real.log (z : ℝ) + 866 / 1000) ^ 2) := by
      field_simp [ne_of_gt hlogz_den_pos]; ring
    rw [hrew]
    have hmul := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hz_sq (by norm_num : (0 : ℝ) ≤ 324 / 25))
      (div_nonneg hlog6k_nn (sq_nonneg (Real.log (z : ℝ) + 866 / 1000)))
    have hrhs_eq :
        (324 / 25 : ℝ) * ((k : ℝ) * L / 32000) *
          (Real.log ((6 * k : ℕ) : ℝ) / (Real.log (z : ℝ) + 866 / 1000) ^ 2) =
        (324 / 800000 : ℝ) * (k : ℝ) *
          ((L / (Real.log (z : ℝ) + 866 / 1000)) *
            (Real.log ((6 * k : ℕ) : ℝ) / (Real.log (z : ℝ) + 866 / 1000))) := by
      field_simp [ne_of_gt hlogz_den_pos]; ring
    linarith
  by_cases hm42 : m < 42 * k
  · -- Regime 1: 30 * k <= m < 42 * k (q = 16, s in [480, 671], L >= 114)
    have hL_ge114 : (114 : ℝ) ≤ L := log_k_ge_114_of_pow_170_le_m_lt_42k hm_ge hm42
    have hlogz_ge1 : (1 / 2 : ℝ) * L - 1956 / 1000 ≤ Real.log (z : ℝ) + 866 / 1000 := hlogz_ge_114 hL_ge114
    clear hm_ge
    set s := (16 * m) / k
    have hs_lo : 480 ≤ s := (Nat.le_div_iff_mul_le hk_pos_nat).mpr (by omega)
    have hs_hi : s ≤ 671 := by
      have hlt : (16 * m) / k < 672 := (Nat.div_lt_iff_lt_mul hk_pos_nat).mpr (by omega); omega
    have hsm_lo : s * k ≤ 16 * m := Nat.div_mul_le_self (16 * m) k
    have hsm_hi : 16 * m < (s + 1) * k := by
      dsimp [s]; rw [add_mul, one_mul]
      have h1 := Nat.div_add_mod (16 * m) k; have h2 := Nat.mod_lt (16 * m) hk_pos_nat
      rw [mul_comm] at h1; omega
    have ha_lo_mul : ((s : ℝ) / 16) * (k : ℝ) ≤ (m : ℝ) := by
      have hR : (s : ℝ) * (k : ℝ) ≤ 16 * (m : ℝ) := by exact_mod_cast hsm_lo
      linarith
    have ha_hi_mul : (m : ℝ) ≤ (((s + 1 : ℕ) : ℝ) / 16) * (k : ℝ) := by
      have hR : 16 * (m : ℝ) ≤ ((s + 1 : ℕ) : ℝ) * (k : ℝ) := by exact_mod_cast (Nat.le_of_lt hsm_hi)
      linarith
    have hstirling := log_choose_ge_stirling_sharp (show 1 ≤ k by omega) hm_pos
      (by positivity : (0 : ℝ) < (s : ℝ) / 16) ((le_div_iff₀ hk_pos).mpr ha_lo_mul)
    have hj_range : ∀ p j : ℕ, 2 * k < p → p ≤ 6 * k → m < p * j → p * j ≤ m + k →
        s / 96 + 1 ≤ j ∧ j ≤ (s + 16) / 32 := by
      intro p j hp_gt hp_le hmj hmkj
      constructor
      · have h3 : s * k < (96 * j) * k := by linarith [Nat.mul_le_mul_right j hp_le]
        have h4 : s < 96 * j := Nat.lt_of_mul_lt_mul_right h3; omega
      · have hj_pos_nat : 0 < j := Nat.pos_of_mul_pos_left (lt_trans (by omega) hmj)
        have h1 : (2 * k) * j < p * j := Nat.mul_lt_mul_of_pos_right hp_gt hj_pos_nat
        have h3 : (32 * j) * k < (s + 17) * k := by nlinarith
        have h4 : 32 * j < s + 17 := Nat.lt_of_mul_lt_mul_right h3; omega
    have hsieve := large_prime_count_le_sifted_sum_capped
      (a_lo := (s : ℝ) / 16) (a_hi := ((s + 1 : ℕ) : ℝ) / 16)
      (show 1 ≤ k by omega) hz_ge_1000 hz_le_2k ha_lo_mul ha_hi_mul hj_range
    set J := Finset.Icc (s / 96 + 1) ((s + 16) / 32)
    have hJ_card : (J.card : ℝ) ≤ 15 := by exact_mod_cast (show J.card ≤ 15 by dsimp [J]; rw [Nat.card_Icc]; omega)
    have hratio_le : Real.log ((6 * k : ℕ) : ℝ) / (Real.log (z : ℝ) + 866 / 1000) ≤ (21037 : ℝ) / 10000 := by
      rw [div_le_iff₀ hlogz_den_pos]; linarith
    have hQ1_le : L / (Real.log (z : ℝ) + 866 / 1000) ≤ (259 : ℝ) / 125 := by
      rw [div_le_iff₀ hlogz_den_pos]; linarith
    have hsum_eq :
        ∑ j ∈ J, max (0 : ℝ) (min ((1 : ℝ) / (j : ℝ))
          (min (6 - ((s : ℝ) / 16) / (j : ℝ)) (((((s + 1 : ℕ) : ℝ) / 16) + 1) / (j : ℝ) - 2))) =
        ∑ j ∈ J, max (0 : ℝ) (min ((1 : ℝ) / (j : ℝ))
          (min (6 - (s : ℝ) / (16 * (j : ℝ))) (((s + 17 : ℕ) : ℝ) / (16 * (j : ℝ)) - 2))) := by
      refine Finset.sum_congr rfl fun j _ => ?_; congr 1; congr 1; congr 1
      · ring
      · push_cast; ring
    have hsieve_mul :
        (#{p ∈ Finset.Ioc (2 * k) (6 * k) | p.Prime ∧ p ∣ Finset.lcmInterval m k} : ℝ) *
          Real.log ((6 * k : ℕ) : ℝ) ≤
        (k : ℝ) * ((21037 : ℝ) / 10000 *
          ∑ j ∈ J, max (0 : ℝ) (min ((1 : ℝ) / (j : ℝ))
            (min (6 - (s : ℝ) / (16 * (j : ℝ))) (((s + 17 : ℕ) : ℝ) / (16 * (j : ℝ)) - 2)))) +
        15 * (((18 / 5 : ℝ) * (z : ℝ) / (Real.log (z : ℝ) + 866 / 1000)) ^ 2 *
          Real.log ((6 * k : ℕ) : ℝ)) := by
      have h1 := mul_le_mul_of_nonneg_right hsieve hlog6k_nn
      have hexp :
          (∑ j ∈ J,
            (((k : ℝ) * max (0 : ℝ) (min ((1 : ℝ) / (j : ℝ))
                (min (6 - ((s : ℝ) / 16) / (j : ℝ)) (((((s + 1 : ℕ) : ℝ) / 16) + 1) / (j : ℝ) - 2)))) /
                (Real.log (z : ℝ) + 866 / 1000) +
              ((18 / 5 : ℝ) * (z : ℝ) / (Real.log (z : ℝ) + 866 / 1000)) ^ 2)) *
              Real.log ((6 * k : ℕ) : ℝ) =
          (k : ℝ) * ((Real.log ((6 * k : ℕ) : ℝ) / (Real.log (z : ℝ) + 866 / 1000)) *
            ∑ j ∈ J, max (0 : ℝ) (min ((1 : ℝ) / (j : ℝ))
              (min (6 - ((s : ℝ) / 16) / (j : ℝ)) (((((s + 1 : ℕ) : ℝ) / 16) + 1) / (j : ℝ) - 2)))) +
          (J.card : ℝ) * (((18 / 5 : ℝ) * (z : ℝ) / (Real.log (z : ℝ) + 866 / 1000)) ^ 2 *
            Real.log ((6 * k : ℕ) : ℝ)) := by
        rw [Finset.sum_add_distrib, add_mul, Finset.sum_const, nsmul_eq_mul]
        congr 1
        · rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_; ring
        · ring
      rw [hexp, hsum_eq] at h1
      have hsumJ_nn : 0 ≤ ∑ j ∈ J, max (0 : ℝ) (min ((1 : ℝ) / (j : ℝ))
          (min (6 - (s : ℝ) / (16 * (j : ℝ))) (((s + 17 : ℕ) : ℝ) / (16 * (j : ℝ)) - 2))) :=
        Finset.sum_nonneg fun _ _ => le_max_left _ _
      have ht1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hratio_le hsumJ_nn) (le_of_lt hk_pos)
      have ht2 := mul_le_mul_of_nonneg_right hJ_card
        (mul_nonneg (sq_nonneg ((18 / 5 : ℝ) * (z : ℝ) / (Real.log (z : ℝ) + 866 / 1000))) hlog6k_nn)
      linarith
    have herr1 :
        15 * (((18 / 5 : ℝ) * (z : ℝ) / (Real.log (z : ℝ) + 866 / 1000)) ^ 2 *
          Real.log ((6 * k : ℕ) : ℝ)) ≤ (265 / 10000 : ℝ) * (k : ℝ) := by
      have hprod_le := mul_le_mul hQ1_le hratio_le (div_nonneg hlog6k_nn (le_of_lt hlogz_den_pos)) (by norm_num)
      have hmul2 := mul_le_mul_of_nonneg_left hprod_le (show (0 : ℝ) ≤ (324 / 800000 : ℝ) * (k : ℝ) by positivity)
      linarith
    have hcomb :
        (k : ℝ) * (((s : ℝ) / 16 + 1) * Real.log ((s : ℝ) / 16 + 1) - ((s : ℝ) / 16) * Real.log ((s : ℝ) / 16)) ≤
          (k : ℝ) * ((21067 : ℝ) / 10000 +
            ((21037 : ℝ) / 10000) *
              ∑ j ∈ J, max (0 : ℝ) (min ((1 : ℝ) / (j : ℝ))
                (min (6 - (s : ℝ) / (16 * (j : ℝ))) (((s + 17 : ℕ) : ℝ) / (16 * (j : ℝ)) - 2)))) := by
      rw [mul_add]; linarith
    linarith [le_of_mul_le_mul_left hcomb hk_pos, selberg_log_cert_r1_real s hs_lo hs_hi]
  · -- Regime 2: 42 * k <= m < 324 * k (q = 1, t in [42, 323], L >= 112)
    clear hm_ge
    have hm42_ge : 42 * k ≤ m := Nat.le_of_not_lt hm42
    set t := m / k
    have ht_lo : 42 ≤ t := (Nat.le_div_iff_mul_le hk_pos_nat).mpr (by omega)
    have ht_hi : t ≤ 323 := by
      have hlt : m / k < 324 := (Nat.div_lt_iff_lt_mul hk_pos_nat).mpr (by omega); omega
    have htm_lo : t * k ≤ m := Nat.div_mul_le_self m k
    have htm_hi : m < (t + 1) * k := by
      dsimp [t]; rw [add_mul, one_mul]
      have h1 := Nat.div_add_mod m k; have h2 := Nat.mod_lt m hk_pos_nat
      rw [mul_comm] at h1; omega
    have ha_lo_mul : (t : ℝ) * (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast htm_lo
    have ha_hi_mul : (m : ℝ) ≤ ((t + 1 : ℕ) : ℝ) * (k : ℝ) := by exact_mod_cast (Nat.le_of_lt htm_hi)
    have hstirling := log_choose_ge_stirling_sharp (show 1 ≤ k by omega) hm_pos
      (by exact_mod_cast (show 0 < t by omega) : (0 : ℝ) < (t : ℝ)) ((le_div_iff₀ hk_pos).mpr ha_lo_mul)
    have hj_range : ∀ p j : ℕ, 2 * k < p → p ≤ 6 * k → m < p * j → p * j ≤ m + k →
        t / 6 + 1 ≤ j ∧ j ≤ (t + 1) / 2 := by
      intro p j hp_gt hp_le hmj hmkj
      constructor
      · have h3 : t * k < (6 * j) * k := by linarith [Nat.mul_le_mul_right j hp_le]
        have h4 : t < 6 * j := Nat.lt_of_mul_lt_mul_right h3; omega
      · have hj_pos_nat : 0 < j := Nat.pos_of_mul_pos_left (lt_trans (by omega) hmj)
        have h1 : (2 * k) * j < p * j := Nat.mul_lt_mul_of_pos_right hp_gt hj_pos_nat
        have h3 : (2 * j) * k < (t + 2) * k := by nlinarith
        have h4 : 2 * j < t + 2 := Nat.lt_of_mul_lt_mul_right h3; omega
    have hsieve := large_prime_count_le_sifted_sum_capped
      (a_lo := (t : ℝ)) (a_hi := ((t + 1 : ℕ) : ℝ))
      (show 1 ≤ k by omega) hz_ge_1000 hz_le_2k ha_lo_mul ha_hi_mul hj_range
    set J := Finset.Icc (t / 6 + 1) ((t + 1) / 2)
    have hJ_card : (J.card : ℝ) ≤ 109 := by exact_mod_cast (show J.card ≤ 109 by dsimp [J]; rw [Nat.card_Icc]; omega)
    have hratio_le : Real.log ((6 * k : ℕ) : ℝ) / (Real.log (z : ℝ) + 866 / 1000) ≤ (21059 : ℝ) / 10000 := by
      rw [div_le_iff₀ hlogz_den_pos]; linarith
    have hQ2_le : L / (Real.log (z : ℝ) + 866 / 1000) ≤ (2073 : ℝ) / 1000 := by
      rw [div_le_iff₀ hlogz_den_pos]; linarith
    have hsum_eq :
        ∑ j ∈ J, max (0 : ℝ) (min ((1 : ℝ) / (j : ℝ))
          (min (6 - (t : ℝ) / (j : ℝ)) ((((t + 1 : ℕ) : ℝ) + 1) / (j : ℝ) - 2))) =
        ∑ j ∈ J, max (0 : ℝ) (min ((1 : ℝ) / (j : ℝ))
          (min (6 - (t : ℝ) / (j : ℝ)) (((t + 2 : ℕ) : ℝ) / (j : ℝ) - 2))) := by
      refine Finset.sum_congr rfl fun j _ => ?_; congr 1; congr 1; congr 1; push_cast; ring
    have hsieve_mul :
        (#{p ∈ Finset.Ioc (2 * k) (6 * k) | p.Prime ∧ p ∣ Finset.lcmInterval m k} : ℝ) *
          Real.log ((6 * k : ℕ) : ℝ) ≤
        (k : ℝ) * ((21059 : ℝ) / 10000 *
          ∑ j ∈ J, max (0 : ℝ) (min ((1 : ℝ) / (j : ℝ))
            (min (6 - (t : ℝ) / (j : ℝ)) (((t + 2 : ℕ) : ℝ) / (j : ℝ) - 2)))) +
        109 * (((18 / 5 : ℝ) * (z : ℝ) / (Real.log (z : ℝ) + 866 / 1000)) ^ 2 *
          Real.log ((6 * k : ℕ) : ℝ)) := by
      have h1 := mul_le_mul_of_nonneg_right hsieve hlog6k_nn
      have hexp :
          (∑ j ∈ J,
            (((k : ℝ) * max (0 : ℝ) (min ((1 : ℝ) / (j : ℝ))
                (min (6 - (t : ℝ) / (j : ℝ)) ((((t + 1 : ℕ) : ℝ) + 1) / (j : ℝ) - 2)))) /
                (Real.log (z : ℝ) + 866 / 1000) +
              ((18 / 5 : ℝ) * (z : ℝ) / (Real.log (z : ℝ) + 866 / 1000)) ^ 2)) *
              Real.log ((6 * k : ℕ) : ℝ) =
          (k : ℝ) * ((Real.log ((6 * k : ℕ) : ℝ) / (Real.log (z : ℝ) + 866 / 1000)) *
            ∑ j ∈ J, max (0 : ℝ) (min ((1 : ℝ) / (j : ℝ))
              (min (6 - (t : ℝ) / (j : ℝ)) ((((t + 1 : ℕ) : ℝ) + 1) / (j : ℝ) - 2)))) +
          (J.card : ℝ) * (((18 / 5 : ℝ) * (z : ℝ) / (Real.log (z : ℝ) + 866 / 1000)) ^ 2 *
            Real.log ((6 * k : ℕ) : ℝ)) := by
        rw [Finset.sum_add_distrib, add_mul, Finset.sum_const, nsmul_eq_mul]
        congr 1
        · rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_; ring
        · ring
      rw [hexp, hsum_eq] at h1
      have hsumJ_nn : 0 ≤ ∑ j ∈ J, max (0 : ℝ) (min ((1 : ℝ) / (j : ℝ))
          (min (6 - (t : ℝ) / (j : ℝ)) (((t + 2 : ℕ) : ℝ) / (j : ℝ) - 2))) :=
        Finset.sum_nonneg fun _ _ => le_max_left _ _
      have ht1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hratio_le hsumJ_nn) (le_of_lt hk_pos)
      have ht2 := mul_le_mul_of_nonneg_right hJ_card
        (mul_nonneg (sq_nonneg ((18 / 5 : ℝ) * (z : ℝ) / (Real.log (z : ℝ) + 866 / 1000))) hlog6k_nn)
      linarith
    have herr1 :
        109 * (((18 / 5 : ℝ) * (z : ℝ) / (Real.log (z : ℝ) + 866 / 1000)) ^ 2 *
          Real.log ((6 * k : ℕ) : ℝ)) ≤ (1928 / 10000 : ℝ) * (k : ℝ) := by
      have hprod_le := mul_le_mul hQ2_le hratio_le (div_nonneg hlog6k_nn (le_of_lt hlogz_den_pos)) (by norm_num)
      have hmul2 := mul_le_mul_of_nonneg_left hprod_le (show (0 : ℝ) ≤ (324 / 800000 : ℝ) * (k : ℝ) by positivity)
      linarith
    have hcomb :
        (k : ℝ) * (((t : ℝ) + 1) * Real.log ((t : ℝ) + 1) - (t : ℝ) * Real.log (t : ℝ)) ≤
          (k : ℝ) * ((2273 : ℝ) / 1000 +
            ((21059 : ℝ) / 10000) *
              ∑ j ∈ J, max (0 : ℝ) (min ((1 : ℝ) / (j : ℝ))
                (min (6 - (t : ℝ) / (j : ℝ)) (((t + 2 : ℕ) : ℝ) / (j : ℝ) - 2)))) := by
      rw [mul_add]; linarith
    linarith [le_of_mul_le_mul_left hcomb hk_pos, selberg_log_cert_r2_real t ht_lo ht_hi]

-- =============================================================================
-- SECTION 5: PRIME-POWER SHIFT BOUND AND DIRECT H3 CLOSURE (m >= 2 ^ 170)
-- =============================================================================

/-- Any prime power `p ^ r` dividing `Finset.lcmInterval m k = Finset.lcmInterval n k`
    with `n + k ≤ m` satisfies `p ^ r ≤ m - n + k - 1`. -/
private lemma prime_pow_dvd_lcmInterval_le_shift {m n k p r : ℕ}
    (hk : 1 ≤ k) (hsep : n + k ≤ m)
    (heq : Finset.lcmInterval m k = Finset.lcmInterval n k)
    (hp : p.Prime) (hdvd : p ^ r ∣ Finset.lcmInterval m k) :
    p ^ r ≤ m - n + k - 1 := by
  have hr_le_m : r ≤ (Finset.lcmInterval m k).factorization p :=
    (hp.pow_dvd_iff_le_factorization (Nat.ne_of_gt (lcmInterval_pos m k))).mp hdvd
  have hr_le_n : r ≤ (Finset.lcmInterval n k).factorization p := by
    rw [← heq]
    exact hr_le_m
  have hne_m : (Finset.Ioc m (m + k)).Nonempty :=
    ⟨m + 1, Finset.mem_Ioc.mpr ⟨by omega, by omega⟩⟩
  have hne_n : (Finset.Ioc n (n + k)).Nonempty :=
    ⟨n + 1, Finset.mem_Ioc.mpr ⟨by omega, by omega⟩⟩
  obtain ⟨a, ha_mem, ha_sup⟩ :=
    Finset.exists_mem_eq_sup (Finset.Ioc m (m + k)) hne_m (fun x => x.factorization p)
  obtain ⟨b, hb_mem, hb_sup⟩ :=
    Finset.exists_mem_eq_sup (Finset.Ioc n (n + k)) hne_n (fun x => x.factorization p)
  have ha_ge : r ≤ a.factorization p := by
    rw [← ha_sup, ← factorization_lcmInterval m k p]
    exact hr_le_m
  have hb_ge : r ≤ b.factorization p := by
    rw [← hb_sup, ← factorization_lcmInterval n k p]
    exact hr_le_n
  have ha_dvd : p ^ r ∣ a :=
    (hp.pow_dvd_iff_le_factorization (Nat.ne_of_gt (mem_Ioc_pos ha_mem))).mpr ha_ge
  have hb_dvd : p ^ r ∣ b :=
    (hp.pow_dvd_iff_le_factorization (Nat.ne_of_gt (mem_Ioc_pos hb_mem))).mpr hb_ge
  have hsub_dvd : p ^ r ∣ a - b := Nat.dvd_sub ha_dvd hb_dvd
  have ha_bounds := Finset.mem_Ioc.mp ha_mem
  have hb_bounds := Finset.mem_Ioc.mp hb_mem
  have hsub_pos : 0 < a - b := by omega
  have hle_sub : p ^ r ≤ a - b := Nat.le_of_dvd hsub_pos hsub_dvd
  omega


/-- Direct H3 narrow-gap closure for `2 ^ 170 <= m`, `30 * k <= m < 324 * k`,
`m - n <= 5 * k + 1`, under Rosser-Schoenfeld `ψ(2k) <= (26 / 25) * (2k)`. -/
private theorem h3_large_m_narrow_gap_closure_ge_2_pow_170 {k m n : ℕ}
    (hk131 : 131072 ≤ k) (hsep : n + k ≤ m)
    (hm_ge : 2 ^ 170 ≤ m) (hm_lo : 30 * k ≤ m) (hm_hi : m < 324 * k)
    (hgap : m - n ≤ 5 * k + 1)
    (hpsi : Real.log ((Finset.lcmInterval 0 (2 * k) : ℕ) : ℝ) ≤ (26 / 25 : ℝ) * ((2 * k : ℕ) : ℝ)) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k := by
  intro heq
  have hk_pos : 1 ≤ k := by clear hm_ge; omega
  have hshift6k : m - n + k - 1 ≤ 6 * k := by clear hm_ge; omega
  have h6k : ∀ p r : ℕ, p.Prime → 1 ≤ r → p ^ r ∣ Finset.lcmInterval m k → p ^ r ≤ 6 * k := by
    intro p r hp _hr hdvd
    exact le_trans (prime_pow_dvd_lcmInterval_le_shift hk_pos hsep heq hp hdvd) hshift6k
  exact no_6k_smooth_30k_to_324k_ge_2_pow_170 hm_ge hm_lo hm_hi hpsi h6k

private lemma pow_211_le_k_of_pow_220_le_m_lt_324k {k m : ℕ}
    (hm : 2 ^ 220 ≤ m) (hm324 : m < 324 * k) : 2 ^ 211 ≤ k := by
  have hadd : 9 + 211 = 220 := by decide
  have hsplit : 2 ^ 9 * 2 ^ 211 = 2 ^ 220 := by rw [← pow_add, hadd]
  have h324 : 324 * k ≤ 2 ^ 9 * k := Nat.mul_le_mul_right k (by decide)
  have hmul : 2 ^ 9 * 2 ^ 211 ≤ 2 ^ 9 * k :=
    le_trans (le_of_eq hsplit) (le_trans hm (le_trans (Nat.le_of_lt hm324) h324))
  exact Nat.le_of_mul_le_mul_left hmul (by decide)

private theorem h3_large_m_narrow_gap_closure_ge_2_pow_220 {k m n : ℕ}
    (hk131 : 131072 ≤ k) (hsep : n + k ≤ m)
    (hm_ge : 2 ^ 220 ≤ m) (hm_lo : 30 * k ≤ m) (hm_hi : m < 324 * k)
    (hgap : m - n ≤ 5 * k + 1)
    (hpsi : Real.log ((Finset.lcmInterval 0 (2 * k) : ℕ) : ℝ) ≤ (26 / 25 : ℝ) * ((2 * k : ℕ) : ℝ)) :
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k :=
  h3_large_m_narrow_gap_closure_ge_2_pow_170 hk131 hsep
    (le_trans (Nat.pow_le_pow_right (by decide) (by decide)) hm_ge) hm_lo hm_hi hgap hpsi

-- =============================================================================
-- SECTION 6: PUBLIC OPEN FRONTIER REDUCTION HYPOTHESES AND MAIN THEOREM
-- =============================================================================

def H1 : Prop :=
  ∀ k m n : ℕ, 131072 ≤ k → n + k ≤ m → m < 324 * k →
    (m < 30 * k ∨ m < 2 ^ 220) →
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k

def H2 : Prop :=
  ∀ k m n : ℕ, 131072 ≤ k → n + k ≤ m → 2 ^ 220 ≤ m → 30 * k ≤ m → m < 324 * k →
    5 * k + 1 < m - n →
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k

def H3 : Prop :=
  ∀ k : ℕ, 2 ^ 211 ≤ k →
    Real.log ((Finset.lcmInterval 0 (2 * k) : ℕ) : ℝ) ≤ (26 / 25 : ℝ) * ((2 * k : ℕ) : ℝ)

theorem main : H1 → H2 → H3 → OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R1.H3 := by
  intro h1 h2 h3
  unfold OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R1.H3
  intro k m n hk131 hsep hm324 heq
  by_cases hm30 : m < 30 * k
  · exact h1 k m n hk131 hsep hm324 (Or.inl hm30) heq
  · have hm_lo : 30 * k ≤ m := Nat.le_of_not_lt hm30
    by_cases hm_lt : m < 2 ^ 220
    · exact h1 k m n hk131 hsep hm324 (Or.inr hm_lt) heq
    · have hm_ge : 2 ^ 220 ≤ m := Nat.le_of_not_lt hm_lt
      by_cases hgap : 5 * k + 1 < m - n
      · exact h2 k m n hk131 hsep hm_ge hm_lo hm324 hgap heq
      · have hle_gap : m - n ≤ 5 * k + 1 := Nat.le_of_not_lt hgap
        have hk_ge : 2 ^ 211 ≤ k := pow_211_le_k_of_pow_220_le_m_lt_324k hm_ge hm324
        exact h3_large_m_narrow_gap_closure_ge_2_pow_220 hk131 hsep hm_ge hm_lo hm324 hle_gap
          (h3 k hk_ge) heq

end OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R1_H3_R1
