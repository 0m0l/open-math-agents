import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R2

/-!
# Proof of Step H1 for `Erdos470.erdos_470.variants.odd_weird_10_pow_21.R2`

We prove the unconditional Euler-product non-abundancy theorem across all four prime-support
families for odd `n < 10 ^ 21`:
1. Multiplicative prime-power geometric envelope (`prod_primeFactors_sum_divisors_le`):
   `(∏ p ∈ n.primeFactors, (p - 1)) * (∑ d ∈ n.divisors, d) ≤ (∏ p ∈ n.primeFactors, p) * n`.
2. Monotone `Finset` exchange inequality (`euler_envelope_of_rough`): for any reference `Finset`
   `P` of integers in `[2, B]` and any prime support `S` with `S.card ≤ P.card` whose elements
   outside `P` satisfy `B ≤ p`,
   `(∏ p ∈ S, p) * (∏ q ∈ P, (q - 1)) ≤ (∏ q ∈ P, q) * (∏ p ∈ S, (p - 1))`.
3. Product cardinality cap (`card_le_of_prod_lt`): for `P_15 = {7, 11, ..., 61}`, any `S` whose
   elements outside `P_15` satisfy `61 ≤ p` with `∏ p ∈ S, p < 10 ^ 21` has `S.card ≤ 14` since
   `∏ q ∈ P_15, q = 3909612711980232366109 > 10 ^ 21`.
-/

namespace OMA.Erdos470R2H1

private lemma prime_pow_sum_divisors_le {p : ℕ} (hp : p.Prime) (e : ℕ) :
    (p - 1) * (∑ d ∈ (p ^ e).divisors, d) ≤ p * p ^ e := by
  rw [Nat.divisors_prime_pow hp, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk]
  have hp1 : 1 ≤ p := hp.pos
  have hid : (p - 1) * (∑ i ∈ Finset.range (e + 1), p ^ i) + 1 = p * p ^ e := by
    induction e with
    | zero =>
      simp
      omega
    | succ k ih =>
      rw [Finset.sum_range_succ, mul_add]
      have hsub : (p - 1) * p ^ (k + 1) + p ^ (k + 1) = p * p ^ (k + 1) := by
        zify [hp1]
        ring
      have hpow : p * p ^ k = p ^ (k + 1) := by ring
      omega
  omega

private lemma sum_divisors_prod_prime_powers (S : Finset ℕ) (e : ℕ → ℕ)
    (hp : ∀ p ∈ S, p.Prime) :
    ∑ d ∈ (∏ p ∈ S, p ^ e p).divisors, d = ∏ p ∈ S, (∑ d ∈ (p ^ e p).divisors, d) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert p T hpT ih =>
    have hp_p : p.Prime := hp p (Finset.mem_insert_self p T)
    have hpT' : ∀ q ∈ T, q.Prime := fun q hq => hp q (Finset.mem_insert_of_mem hq)
    have hcop : (p ^ e p).Coprime (∏ q ∈ T, q ^ e q) := by
      refine Nat.Coprime.prod_right (fun q hq => ?_)
      have hne : p ≠ q := fun h => hpT (h ▸ hq)
      exact (((Nat.coprime_primes hp_p (hpT' q hq)).2 hne).pow_left _).pow_right _
    rw [Finset.prod_insert hpT, Finset.prod_insert hpT,
      Nat.Coprime.sum_divisors_mul hcop, ih hpT']

private lemma prod_primeFactors_sum_divisors_le {n : ℕ} (hn0 : n ≠ 0) :
    (∏ p ∈ n.primeFactors, (p - 1)) * (∑ d ∈ n.divisors, d) ≤
      (∏ p ∈ n.primeFactors, p) * n := by
  let S := n.primeFactors
  let e := n.factorization
  have hfact : ∏ p ∈ S, p ^ e p = n := (Nat.prod_primeFactors_pow_factorization hn0).symm
  have hpS : ∀ p ∈ S, p.Prime := fun _ hp => Nat.prime_of_mem_primeFactors hp
  have hsig : ∑ d ∈ n.divisors, d = ∏ p ∈ S, (∑ d ∈ (p ^ e p).divisors, d) := by
    conv_lhs => rw [← hfact]
    exact sum_divisors_prod_prime_powers S e hpS
  rw [hsig, ← Finset.prod_mul_distrib]
  calc
    ∏ p ∈ S, ((p - 1) * ∑ d ∈ (p ^ e p).divisors, d)
      ≤ ∏ p ∈ S, (p * p ^ e p) :=
        Finset.prod_le_prod' (fun p hp => prime_pow_sum_divisors_le (hpS p hp) (e p))
    _ = (∏ p ∈ S, p) * n := by rw [Finset.prod_mul_distrib, hfact]

private lemma euler_envelope_of_rough {S P : Finset ℕ} {B : ℕ}
    (hB : 2 ≤ B)
    (hP_ub : ∀ q ∈ P, q ≤ B)
    (hP_lb : ∀ q ∈ P, 2 ≤ q)
    (hS_rough : ∀ p ∈ S \ P, B ≤ p)
    (hcard : S.card ≤ P.card) :
    (∏ p ∈ S, p) * (∏ q ∈ P, (q - 1)) ≤ (∏ q ∈ P, q) * (∏ p ∈ S, (p - 1)) := by
  classical
  let A := S ∩ P
  let C := S \ P
  let D := P \ A
  have hAS : A ⊆ S := Finset.inter_subset_left
  have hAP : A ⊆ P := Finset.inter_subset_right
  have hSA_eq : S \ A = C := by ext x; simp [A, C]
  have hcard_S : C.card + A.card = S.card := by
    rw [← hSA_eq]
    exact Finset.card_sdiff_add_card_eq_card hAS
  have hcard_P : D.card + A.card = P.card := Finset.card_sdiff_add_card_eq_card hAP
  have hr_le_t : C.card ≤ D.card := by omega
  -- Step 1: on C, (B - 1) * p ≤ B * (p - 1)
  have hC_step : (B - 1) ^ C.card * (∏ p ∈ C, p) ≤ B ^ C.card * (∏ p ∈ C, (p - 1)) := by
    rw [← Finset.prod_const, ← Finset.prod_const, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod' (fun p hp => ?_)
    have hBp : B ≤ p := hS_rough p hp
    zify [show 1 ≤ B by omega, show 1 ≤ p by omega]
    nlinarith
  -- Multiply Step 1 by B ^ (D.card - C.card)
  have hpow_B : B ^ (D.card - C.card) * B ^ C.card = B ^ D.card := by
    rw [← pow_add, Nat.sub_add_cancel hr_le_t]
  have hC_scaled :
      (B ^ (D.card - C.card) * (B - 1) ^ C.card) * (∏ p ∈ C, p) ≤
        B ^ D.card * (∏ p ∈ C, (p - 1)) := by
    calc
      (B ^ (D.card - C.card) * (B - 1) ^ C.card) * (∏ p ∈ C, p)
        = B ^ (D.card - C.card) * ((B - 1) ^ C.card * (∏ p ∈ C, p)) := by ring
      _ ≤ B ^ (D.card - C.card) * (B ^ C.card * (∏ p ∈ C, (p - 1))) :=
          Nat.mul_le_mul_left _ hC_step
      _ = (B ^ (D.card - C.card) * B ^ C.card) * (∏ p ∈ C, (p - 1)) := by ring
      _ = B ^ D.card * (∏ p ∈ C, (p - 1)) := by rw [hpow_B]
  -- Step 2: on D = P \ A, B * (q - 1) ≤ (B - 1) * q
  have hD_step : B ^ D.card * (∏ q ∈ D, (q - 1)) ≤ (B - 1) ^ D.card * (∏ q ∈ D, q) := by
    rw [← Finset.prod_const, ← Finset.prod_const, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod' (fun q hq => ?_)
    have hqP : q ∈ P := (Finset.mem_sdiff.mp hq).1
    have hqB : q ≤ B := hP_ub q hqP
    have hq2 : 2 ≤ q := hP_lb q hqP
    zify [show 1 ≤ B by omega, show 1 ≤ q by omega]
    nlinarith
  have hBm1_le_B : (B - 1) ^ D.card ≤ B ^ (D.card - C.card) * (B - 1) ^ C.card := by
    have hsplit : (B - 1) ^ D.card = (B - 1) ^ (D.card - C.card) * (B - 1) ^ C.card := by
      rw [← pow_add, Nat.sub_add_cancel hr_le_t]
    rw [hsplit]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _)
  have hD_scaled :
      B ^ D.card * (∏ q ∈ D, (q - 1)) ≤
        (B ^ (D.card - C.card) * (B - 1) ^ C.card) * (∏ q ∈ D, q) :=
    hD_step.trans (Nat.mul_le_mul_right _ hBm1_le_B)
  -- Combine C and D, then multiply by A
  let K := B ^ (D.card - C.card) * (B - 1) ^ C.card
  have hK_pos : 0 < K := Nat.mul_pos (pow_pos (by omega) _) (pow_pos (by omega) _)
  have hCD :
      K * ((∏ p ∈ C, p) * (∏ q ∈ D, (q - 1))) ≤
        K * ((∏ q ∈ D, q) * (∏ p ∈ C, (p - 1))) := by
    calc
      K * ((∏ p ∈ C, p) * (∏ q ∈ D, (q - 1)))
        = (K * ∏ p ∈ C, p) * (∏ q ∈ D, (q - 1)) := by ring
      _ ≤ (B ^ D.card * ∏ p ∈ C, (p - 1)) * (∏ q ∈ D, (q - 1)) :=
          Nat.mul_le_mul_right _ hC_scaled
      _ = (B ^ D.card * ∏ q ∈ D, (q - 1)) * (∏ p ∈ C, (p - 1)) := by ring
      _ ≤ (K * ∏ q ∈ D, q) * (∏ p ∈ C, (p - 1)) :=
          Nat.mul_le_mul_right _ hD_scaled
      _ = K * ((∏ q ∈ D, q) * (∏ p ∈ C, (p - 1))) := by ring
  have hCD_clean := Nat.le_of_mul_le_mul_left hCD hK_pos
  have hS_prod : (∏ p ∈ C, p) * (∏ p ∈ A, p) = ∏ p ∈ S, p := by
    rw [← hSA_eq]
    exact Finset.prod_sdiff hAS
  have hS_m1 : (∏ p ∈ C, (p - 1)) * (∏ p ∈ A, (p - 1)) = ∏ p ∈ S, (p - 1) := by
    rw [← hSA_eq]
    exact Finset.prod_sdiff hAS
  have hP_prod : (∏ q ∈ D, q) * (∏ p ∈ A, p) = ∏ q ∈ P, q := Finset.prod_sdiff hAP
  have hP_m1 : (∏ q ∈ D, (q - 1)) * (∏ p ∈ A, (p - 1)) = ∏ q ∈ P, (q - 1) :=
    Finset.prod_sdiff hAP
  calc
    (∏ p ∈ S, p) * (∏ q ∈ P, (q - 1))
      = ((∏ p ∈ C, p) * (∏ q ∈ D, (q - 1))) * ((∏ p ∈ A, p) * (∏ p ∈ A, (p - 1))) := by
          rw [← hS_prod, ← hP_m1]; ring
    _ ≤ ((∏ q ∈ D, q) * (∏ p ∈ C, (p - 1))) * ((∏ p ∈ A, p) * (∏ p ∈ A, (p - 1))) :=
          Nat.mul_le_mul_right _ hCD_clean
    _ = (∏ q ∈ P, q) * (∏ p ∈ S, (p - 1)) := by
          rw [← hP_prod, ← hS_m1]; ring

private lemma not_abundant_of_envelope {n : ℕ} (hn0 : n ≠ 0) {P : Finset ℕ} {B : ℕ}
    (hB : 2 ≤ B)
    (hP_ub : ∀ q ∈ P, q ≤ B)
    (hP_lb : ∀ q ∈ P, 2 ≤ q)
    (hrough : ∀ p ∈ n.primeFactors \ P, B ≤ p)
    (hcard : n.primeFactors.card ≤ P.card)
    (hstrict : (∏ q ∈ P, q) < 2 * (∏ q ∈ P, (q - 1))) :
    ¬ n.Abundant := by
  rw [Nat.abundant_iff_sum_divisors]
  intro hab
  let S := n.primeFactors
  have hnpos : 0 < n := Nat.pos_of_ne_zero hn0
  have hprod_S_m1_pos : 0 < ∏ p ∈ S, (p - 1) := by
    refine Finset.prod_pos (fun p hp => ?_)
    have hp2 := (Nat.prime_of_mem_primeFactors hp).two_le
    omega
  have hprod_P_m1_pos : 0 < ∏ q ∈ P, (q - 1) := by
    refine Finset.prod_pos (fun q hq => ?_)
    have hq2 := hP_lb q hq
    omega
  have h1 := prod_primeFactors_sum_divisors_le hn0
  have h2 := euler_envelope_of_rough hB hP_ub hP_lb hrough hcard
  have hmul1 :
      (∏ q ∈ P, (q - 1)) * ((∏ p ∈ S, (p - 1)) * (2 * n)) <
        (∏ q ∈ P, (q - 1)) * ((∏ p ∈ S, (p - 1)) * (∑ d ∈ n.divisors, d)) :=
    Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left hab hprod_S_m1_pos) hprod_P_m1_pos
  have hmul2 :
      (∏ q ∈ P, (q - 1)) * ((∏ p ∈ S, (p - 1)) * (∑ d ∈ n.divisors, d)) ≤
        (∏ q ∈ P, q) * (∏ p ∈ S, (p - 1)) * n := by
    calc
      (∏ q ∈ P, (q - 1)) * ((∏ p ∈ S, (p - 1)) * (∑ d ∈ n.divisors, d))
        ≤ (∏ q ∈ P, (q - 1)) * ((∏ p ∈ S, p) * n) := Nat.mul_le_mul_left _ h1
      _ = ((∏ p ∈ S, p) * (∏ q ∈ P, (q - 1))) * n := by ring
      _ ≤ ((∏ q ∈ P, q) * (∏ p ∈ S, (p - 1))) * n := Nat.mul_le_mul_right n h2
  have hmul3 :
      ((∏ q ∈ P, q) * (∏ p ∈ S, (p - 1))) * n <
        (2 * (∏ q ∈ P, (q - 1))) * (∏ p ∈ S, (p - 1)) * n := by
    exact Nat.mul_lt_mul_of_pos_right
      (Nat.mul_lt_mul_of_pos_right hstrict hprod_S_m1_pos) hnpos
  have hring_eq :
      (2 * (∏ q ∈ P, (q - 1))) * (∏ p ∈ S, (p - 1)) * n =
        (∏ q ∈ P, (q - 1)) * ((∏ p ∈ S, (p - 1)) * (2 * n)) := by ring
  omega

private def P14 : Finset ℕ := {7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59}
private def P15 : Finset ℕ := {7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61}
private def P6 : Finset ℕ := {5, 7, 11, 13, 17, 19}
private def P2 : Finset ℕ := {3, 5}
private def P3 : Finset ℕ := {3, 7, 11}

private lemma card_le_14_of_no35 {n : ℕ} (hn0 : n ≠ 0) (hn : n < 10 ^ 21)
    (hodd : Odd n) (h3 : ¬ 3 ∣ n) (h5 : ¬ 5 ∣ n) :
    n.primeFactors.card ≤ 14 := by
  have hP15_card : P15.card = 15 := by decide
  have hP15_ub : ∀ q ∈ P15, q ≤ 61 := by decide
  have hP15_rough : ∀ p ∈ Finset.range 61, p.Prime → p ≠ 2 → p ≠ 3 → p ≠ 5 → p ∈ P15 := by decide
  have hP15_big : 10 ^ 21 ≤ ∏ q ∈ P15, q := by decide
  classical
  let S := n.primeFactors
  by_contra! hgt
  change 14 < S.card at hgt
  have h15 : 15 ≤ S.card := by omega
  let A := S ∩ P15
  let C := S \ P15
  let D := P15 \ A
  have hAS : A ⊆ S := Finset.inter_subset_left
  have hAP : A ⊆ P15 := Finset.inter_subset_right
  have hSA_eq : S \ A = C := by ext x; simp [A, C]
  have hcard_S : C.card + A.card = S.card := hSA_eq ▸ Finset.card_sdiff_add_card_eq_card hAS
  have hcard_P : D.card + A.card = P15.card := Finset.card_sdiff_add_card_eq_card hAP
  have ht_le_r : D.card ≤ C.card := by omega
  have hD_le : ∏ q ∈ D, q ≤ 61 ^ D.card := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod' (fun q hq => hP15_ub q (Finset.mem_sdiff.mp hq).1)
  have hC_ge : 61 ^ C.card ≤ ∏ p ∈ C, p := by
    rw [← Finset.prod_const]
    refine Finset.prod_le_prod' (fun p hp => ?_)
    obtain ⟨hpS, hp_not⟩ := Finset.mem_sdiff.mp hp
    have hp_prime := Nat.prime_of_mem_primeFactors hpS
    have hpdvd := Nat.dvd_of_mem_primeFactors hpS
    have hp_ne2 : p ≠ 2 := by
      rintro rfl
      obtain ⟨k, hk⟩ := hodd
      omega
    have hp_ne3 : p ≠ 3 := fun h => h3 (h ▸ hpdvd)
    have hp_ne5 : p ≠ 5 := fun h => h5 (h ▸ hpdvd)
    by_contra! hlt
    exact hp_not (hP15_rough p (Finset.mem_range.mpr hlt) hp_prime hp_ne2 hp_ne3 hp_ne5)
  have hpow_le : 61 ^ D.card ≤ 61 ^ C.card := pow_le_pow_right₀ (by decide) ht_le_r
  have hP15_le_S : ∏ q ∈ P15, q ≤ ∏ p ∈ S, p := by
    calc
      ∏ q ∈ P15, q = (∏ q ∈ D, q) * (∏ p ∈ A, p) := (Finset.prod_sdiff hAP).symm
      _ ≤ (∏ p ∈ C, p) * (∏ p ∈ A, p) :=
          Nat.mul_le_mul_right _ (hD_le.trans (hpow_le.trans hC_ge))
      _ = ∏ p ∈ S, p := by rw [← hSA_eq]; exact Finset.prod_sdiff hAS
  have hS_dvd_n : (∏ p ∈ S, p) ∣ n := Nat.prod_primeFactors_dvd n
  have hS_le_n : ∏ p ∈ S, p ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hS_dvd_n
  omega

end OMA.Erdos470R2H1

open OMA.Erdos470R2H1

theorem OMA.solution :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R2.H1 := by
  intro n hn hodd hcases
  have hn0 : n ≠ 0 := by
    rintro rfl
    simp at hodd
  have hnot2 : ∀ p ∈ n.primeFactors, p ≠ 2 := by
    intro p hp rfl
    have h2 : 2 ∣ n := Nat.dvd_of_mem_primeFactors hp
    obtain ⟨k, hk⟩ := hodd
    omega
  rcases hcases with ⟨h3, h5⟩ | ⟨h3, hc6⟩ | hc2 | ⟨h5, hc3⟩
  · have hc14 : n.primeFactors.card ≤ P14.card := by
      have hc := card_le_14_of_no35 hn0 hn hodd h3 h5
      have hp14 : P14.card = 14 := by decide
      omega
    have hdec : ∀ p ∈ Finset.range 61, p.Prime → p ≠ 2 → p ≠ 3 → p ≠ 5 → p ∈ P14 := by decide
    refine not_abundant_of_envelope hn0 (B := 61) (by decide)
      (by decide) (by decide) ?_ hc14 (by decide)
    intro p hp
    obtain ⟨hpS, hp_not⟩ := Finset.mem_sdiff.mp hp
    have hpdvd := Nat.dvd_of_mem_primeFactors hpS
    by_contra! hlt
    exact hp_not (hdec p (Finset.mem_range.mpr hlt) (Nat.prime_of_mem_primeFactors hpS)
      (hnot2 p hpS) (fun h => h3 (h ▸ hpdvd)) (fun h => h5 (h ▸ hpdvd)))
  · have hc : n.primeFactors.card ≤ P6.card := by
      have hp6 : P6.card = 6 := by decide
      omega
    have hdec : ∀ p ∈ Finset.range 23, p.Prime → p ≠ 2 → p ≠ 3 → p ∈ P6 := by decide
    refine not_abundant_of_envelope hn0 (B := 23) (by decide)
      (by decide) (by decide) ?_ hc (by decide)
    intro p hp
    obtain ⟨hpS, hp_not⟩ := Finset.mem_sdiff.mp hp
    have hpdvd := Nat.dvd_of_mem_primeFactors hpS
    by_contra! hlt
    exact hp_not (hdec p (Finset.mem_range.mpr hlt) (Nat.prime_of_mem_primeFactors hpS)
      (hnot2 p hpS) (fun h => h3 (h ▸ hpdvd)))
  · have hc : n.primeFactors.card ≤ P2.card := by
      have hp2 : P2.card = 2 := by decide
      omega
    have hdec : ∀ p ∈ Finset.range 7, p.Prime → p ≠ 2 → p ∈ P2 := by decide
    refine not_abundant_of_envelope hn0 (B := 7) (by decide)
      (by decide) (by decide) ?_ hc (by decide)
    intro p hp
    obtain ⟨hpS, hp_not⟩ := Finset.mem_sdiff.mp hp
    by_contra! hlt
    exact hp_not (hdec p (Finset.mem_range.mpr hlt) (Nat.prime_of_mem_primeFactors hpS)
      (hnot2 p hpS))
  · have hc : n.primeFactors.card ≤ P3.card := by
      have hp3 : P3.card = 3 := by decide
      omega
    have hdec : ∀ p ∈ Finset.range 13, p.Prime → p ≠ 2 → p ≠ 5 → p ∈ P3 := by decide
    refine not_abundant_of_envelope hn0 (B := 13) (by decide)
      (by decide) (by decide) ?_ hc (by decide)
    intro p hp
    obtain ⟨hpS, hp_not⟩ := Finset.mem_sdiff.mp hp
    have hpdvd := Nat.dvd_of_mem_primeFactors hpS
    by_contra! hlt
    exact hp_not (hdec p (Finset.mem_range.mpr hlt) (Nat.prime_of_mem_primeFactors hpS)
      (hnot2 p hpS) (fun h => h5 (h ▸ hpdvd)))
