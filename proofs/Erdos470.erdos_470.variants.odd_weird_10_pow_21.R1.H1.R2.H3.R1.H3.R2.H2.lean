import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2

/-!
Odd primitive abundant multiples of 3 with 8 prime factors, v_3(n) = 1, and ¬5∣n, ¬7∣n.

If `n` has 8 distinct prime factors, `v_3(n) = 1`, and `5, 7 ∤ n`, then the seven
primes other than `3` are at least `11, 13, 17, 19, 23, 29, 31`. Multiplying the
geometric-series bounds gives `abundancyIndex n < (4/3) * ∏ p/(p-1) < 2`,
contradicting `n.Abundant`.
-/

namespace OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2.LateEight

private noncomputable def factorRatio (n p : ℕ) : ℚ :=
  (∑ i ∈ Finset.range (n.factorization p + 1), (p : ℚ) ^ i) / (p : ℚ) ^ n.factorization p

private noncomputable def ratLim (q : ℕ) : ℚ :=
  (q : ℚ) / ((q : ℚ) - 1)

private lemma abundancyIndex_eq_prod {n : ℕ} (hn : n ≠ 0) :
    n.abundancyIndex = ∏ p ∈ n.primeFactors, factorRatio n p := by
  have hsigma :=
    ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul (k := 1) hn
  rw [ArithmeticFunction.sigma_one_apply] at hsigma
  simp only [mul_one] at hsigma
  have hpow := Nat.prod_primeFactors_pow_factorization hn
  rw [Nat.abundancyIndex, hsigma]
  conv_lhs =>
    arg 2
    rw [hpow]
  simp only [factorRatio, Nat.cast_prod, Nat.cast_sum, Nat.cast_pow, ← Finset.prod_div_distrib]

private lemma factorRatio_nonneg (n p : ℕ) : 0 ≤ factorRatio n p := by
  unfold factorRatio
  positivity

private lemma factorRatio_le {n p q : ℕ} (hq : 1 < q) (hqp : q ≤ p) :
    factorRatio n p ≤ ratLim q := by
  unfold factorRatio ratLim
  have hq' : (1 : ℚ) < q := by exact_mod_cast hq
  have hp' : (1 : ℚ) < p := by exact_mod_cast (hq.trans_le hqp)
  have hqp' : (q : ℚ) ≤ p := by exact_mod_cast hqp
  have hq1 : (0 : ℚ) < q - 1 := sub_pos.mpr hq'
  have hp1 : (0 : ℚ) < p - 1 := sub_pos.mpr hp'
  have hpow : (0 : ℚ) < (p : ℚ) ^ n.factorization p := by positivity
  calc
    (∑ i ∈ Finset.range (n.factorization p + 1), (p : ℚ) ^ i) / (p : ℚ) ^ n.factorization p
      ≤ (p : ℚ) / ((p : ℚ) - 1) := by
        rw [div_le_div_iff₀ hpow hp1, geom_sum_mul, pow_succ]
        linarith
    _ ≤ (q : ℚ) / ((q : ℚ) - 1) := by
        rw [div_le_div_iff₀ hp1 hq1]
        linarith

private lemma prime_ge_of_gt {a b p : ℕ} (hp : p.Prime) (ha : a < p)
    (hb : ∀ x ∈ Finset.Ioo a b, ¬ x.Prime) : b ≤ p := by
  by_contra! h
  exact hb p (Finset.mem_Ioo.mpr ⟨ha, h⟩) hp

private lemma step_gt {a b : ℕ} {t : List ℕ} (h : (a :: b :: t).Pairwise (· < ·)) :
    a < b ∧ (b :: t).Pairwise (· < ·) := by
  rw [List.pairwise_cons] at h
  exact ⟨h.1 b (by simp), h.2⟩

private lemma step_mul {n p q : ℕ} {rhs bnd : ℚ} (hq : 1 < q) (hqp : q ≤ p)
    (h : 0 ≤ rhs ∧ rhs ≤ bnd) :
    0 ≤ factorRatio n p * rhs ∧ factorRatio n p * rhs ≤ ratLim q * bnd := by
  have hp : 0 ≤ factorRatio n p := factorRatio_nonneg n p
  have hle : factorRatio n p ≤ ratLim q := factorRatio_le hq hqp
  exact ⟨mul_nonneg hp h.1, mul_le_mul hle h.2 h.1 (hp.trans hle)⟩

private lemma list_eq_seven {α : Type*} :
    ∀ {L : List α}, L.length = 7 →
      ∃ p0 p1 p2 p3 p4 p5 p6, L = [p0, p1, p2, p3, p4, p5, p6]
  | [p0, p1, p2, p3, p4, p5, p6], _ => ⟨p0, p1, p2, p3, p4, p5, p6, rfl⟩
  | [], h => by simp only [List.length_nil] at h; omega
  | [_], h => by simp only [List.length_cons, List.length_nil] at h; omega
  | [_, _], h => by simp only [List.length_cons, List.length_nil] at h; omega
  | [_, _, _], h => by simp only [List.length_cons, List.length_nil] at h; omega
  | [_, _, _, _], h => by simp only [List.length_cons, List.length_nil] at h; omega
  | [_, _, _, _, _], h => by simp only [List.length_cons, List.length_nil] at h; omega
  | [_, _, _, _, _, _], h => by simp only [List.length_cons, List.length_nil] at h; omega
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _, h => by simp only [List.length_cons] at h; omega

theorem h2Case :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2.H2 := by
  intro n _ ho ha _ h3 hcard hfac3 h5 h7
  have hn : n ≠ 0 := ha.pos.ne'
  have h3mem : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h3, hn⟩
  let S := n.primeFactors.erase 3
  let L := S.sort (· ≤ ·)
  have hprod : n.abundancyIndex = factorRatio n 3 * (L.map (factorRatio n)).prod := by
    rw [abundancyIndex_eq_prod hn, ← Finset.insert_erase h3mem,
      Finset.prod_insert (Finset.notMem_erase 3 n.primeFactors)]
    congr 1
    rw [← List.prod_toFinset _ (Finset.sort_nodup _ _), Finset.sort_toFinset]
  have hf3 : factorRatio n 3 = (4 : ℚ) / 3 := by
    unfold factorRatio
    rw [hfac3]
    norm_num [Finset.sum_range_succ, Finset.sum_range_zero]
  have hmem : ∀ p ∈ L, p.Prime ∧ 11 ≤ p := by
    intro p hp
    have hps : p ∈ S := by simpa [L] using hp
    have ⟨hp3, hpf⟩ := Finset.mem_erase.mp hps
    have hprime := Nat.prime_of_mem_primeFactors hpf
    have hdvd := Nat.dvd_of_mem_primeFactors hpf
    have hp5 : p ≠ 5 := fun h => h5 (h ▸ hdvd)
    have hp7 : p ≠ 7 := fun h => h7 (h ▸ hdvd)
    have hp9 : p ≠ 9 := by rintro rfl; exact absurd hprime (by decide)
    have h1 : 1 < p := hprime.one_lt
    obtain ⟨k, hk⟩ := ho.of_dvd_nat hdvd
    exact ⟨hprime, by omega⟩
  have hpair : L.Pairwise (· < ·) := List.sortedLT_iff_pairwise.mp (Finset.sortedLT_sort S)
  have hlen : L.length = 7 := by
    rw [Finset.length_sort, Finset.card_erase_of_mem h3mem, hcard]
  obtain ⟨p0, p1, p2, p3, p4, p5, p6, hL⟩ := list_eq_seven hlen
  rw [hL] at hprod hmem hpair
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, hf3] at hprod
  obtain ⟨h01, t1⟩ := step_gt hpair
  obtain ⟨h12, t2⟩ := step_gt t1
  obtain ⟨h23, t3⟩ := step_gt t2
  obtain ⟨h34, t4⟩ := step_gt t3
  obtain ⟨h45, t5⟩ := step_gt t4
  obtain ⟨h56, _⟩ := step_gt t5
  obtain ⟨pr0, q0⟩ := hmem p0 (by simp)
  obtain ⟨pr1, _⟩ := hmem p1 (by simp)
  obtain ⟨pr2, _⟩ := hmem p2 (by simp)
  obtain ⟨pr3, _⟩ := hmem p3 (by simp)
  obtain ⟨pr4, _⟩ := hmem p4 (by simp)
  obtain ⟨pr5, _⟩ := hmem p5 (by simp)
  obtain ⟨pr6, _⟩ := hmem p6 (by simp)
  have q1 : 13 ≤ p1 := prime_ge_of_gt pr1 (by omega : 11 < p1) (by decide)
  have q2 : 17 ≤ p2 := prime_ge_of_gt pr2 (by omega : 13 < p2) (by decide)
  have q3 : 19 ≤ p3 := prime_ge_of_gt pr3 (by omega : 17 < p3) (by decide)
  have q4 : 23 ≤ p4 := prime_ge_of_gt pr4 (by omega : 19 < p4) (by decide)
  have q5 : 29 ≤ p5 := prime_ge_of_gt pr5 (by omega : 23 < p5) (by decide)
  have q6 : 31 ≤ p6 := prime_ge_of_gt pr6 (by omega : 29 < p6) (by decide)
  have s6 : 0 ≤ factorRatio n p6 ∧ factorRatio n p6 ≤ ratLim 31 :=
    ⟨factorRatio_nonneg n p6, factorRatio_le (by decide) q6⟩
  have s5 := step_mul (n := n) (by decide) q5 s6
  have s4 := step_mul (n := n) (by decide) q4 s5
  have s3 := step_mul (n := n) (by decide) q3 s4
  have s2 := step_mul (n := n) (by decide) q2 s3
  have s1 := step_mul (n := n) (by decide) q1 s2
  have s0 := step_mul (n := n) (by decide) q0 s1
  have hlt : (4 : ℚ) / 3 * (ratLim 11 * (ratLim 13 * (ratLim 17 * (ratLim 19 *
      (ratLim 23 * (ratLim 29 * ratLim 31)))))) < 2 := by
    norm_num [ratLim]
  have hab2 : 2 < n.abundancyIndex := Nat.abundant_iff_two_lt_abundancyIndex.mp ha
  exfalso
  linarith [s0.2]

end OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2.LateEight

theorem OMA.solution :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2.H2 :=
  OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2.LateEight.h2Case
