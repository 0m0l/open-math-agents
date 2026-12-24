import OMAReductions.R_oeis_a353639_R1

/-! Joint bounds for the odd prime support in the two power-of-two
multiplier ranges. Adapted from the same author's A229110 Euler-product
formalization (#311767), using a shared finite-prime comparison lemma. -/

namespace OMA.R_oeis_a353639_R1_H2_R1
open OMA.S_oeis_a353639
open scoped BigOperators

private theorem geometric_abundancy_bound (p e : ℕ) (hp : 2 ≤ p) :
    (∑ i ∈ Finset.range (e + 1), (p : ℚ) ^ i) ≤
      (p : ℚ) ^ e * ((p : ℚ) / ((p : ℚ) - 1)) := by
  have hq : (1 : ℚ) < p := by exact_mod_cast (show 1 < p by omega)
  have hne : (p : ℚ) - 1 ≠ 0 := ne_of_gt (sub_pos.mpr hq)
  induction e with
  | zero =>
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, one_mul]
    apply (le_div_iff₀ (sub_pos.mpr hq)).mpr
    linarith
  | succ e ih =>
    rw [Finset.sum_range_succ]
    calc
      (∑ i ∈ Finset.range (e + 1), (p : ℚ) ^ i) + (p : ℚ) ^ (e + 1) ≤
          (p : ℚ) ^ e * ((p : ℚ) / ((p : ℚ) - 1)) + (p : ℚ) ^ (e + 1) :=
        by simpa only [add_comm] using add_le_add_right ih ((p : ℚ) ^ (e + 1))
      _ = (p : ℚ) ^ (e + 1) * ((p : ℚ) / ((p : ℚ) - 1)) := by
        rw [pow_succ]
        field_simp [hne]
        ring


private theorem sigma_euler_bound (n : ℕ) (hn : n ≠ 0) :
    ((ArithmeticFunction.sigma 1 n : ℕ) : ℚ) ≤
      (n : ℚ) * ∏ p ∈ n.primeFactors, (p : ℚ) / ((p : ℚ) - 1) := by
  have hfac : (∏ p ∈ n.primeFactors, p ^ n.factorization p) = n := by
    simpa only [Finsupp.prod, Nat.support_factorization] using
      Nat.prod_factorization_pow_eq_self hn
  have hfacQ : (∏ p ∈ n.primeFactors, (p : ℚ) ^ n.factorization p) = (n : ℚ) := by
    exact_mod_cast hfac
  have hs : ((ArithmeticFunction.sigma 1 n : ℕ) : ℚ) =
      ∏ p ∈ n.primeFactors, ∑ i ∈ Finset.range (n.factorization p + 1), (p : ℚ) ^ i := by
    rw [ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hn]
    simp only [mul_one, Nat.cast_prod, Nat.cast_sum, Nat.cast_pow]
  rw [hs]
  calc
    (∏ p ∈ n.primeFactors, ∑ i ∈ Finset.range (n.factorization p + 1), (p : ℚ) ^ i) ≤
        ∏ p ∈ n.primeFactors, (p : ℚ) ^ n.factorization p *
          ((p : ℚ) / ((p : ℚ) - 1)) := by
      apply Finset.prod_le_prod
      · intro p hp
        positivity
      · intro p hp
        exact geometric_abundancy_bound p _ (Nat.prime_of_mem_primeFactors hp).two_le
    _ = _ := by rw [Finset.prod_mul_distrib, hfacQ]



private lemma support_bound (F J : Finset ℕ) (cap cut : ℕ)
    (hprime : ∀ p ∈ F, Nat.Prime p) (htwo : ∀ p ∈ F, p ≠ 2) (hcap : F.card ≤ cap)
    (hcut : 1 < cut)
    (hsmall : ∀ p : ℕ, Nat.Prime p → p ≠ 2 → p < cut → p ∈ J)
    (hJ : ∀ j ∈ J, 3 ≤ j ∧ j ≤ cut) :
    (∏ p ∈ F, (p : ℚ) / ((p : ℚ) - 1)) ≤
      ((cut : ℚ) / ((cut : ℚ) - 1)) ^ cap *
        ∏ j ∈ J, ((j : ℚ) / ((j : ℚ) - 1)) / ((cut : ℚ) / ((cut : ℚ) - 1)) := by
  have hcutpos : (0 : ℚ) < (cut : ℚ) - 1 := by
    exact sub_pos.mpr (by exact_mod_cast hcut)
  have hge : ∀ p : ℕ, Nat.Prime p → p ≠ 2 → p ∉ J → cut ≤ p := by
    intro p hp h2 hJp
    by_contra h
    exact hJp (hsmall p hp h2 (by omega))
  have hratio : ∀ p : ℕ, cut ≤ p → (p : ℚ) / ((p : ℚ) - 1) ≤ cut / ((cut : ℚ) - 1) := by
    intro p h
    have hp79 : (cut : ℚ) ≤ p := by exact_mod_cast h
    rw [div_le_div_iff₀ (by linarith : (0 : ℚ) < (p : ℚ) - 1) hcutpos]
    nlinarith
  set q : ℚ := cut / ((cut : ℚ) - 1) with hq
  have hq1 : (1 : ℚ) ≤ q := by rw [hq, le_div_iff₀ hcutpos, one_mul]; linarith
  have hqpos : (0 : ℚ) < q := zero_lt_one.trans_le hq1
  have hJsmall : ∀ j ∈ J, (1 : ℚ) ≤ ((j : ℚ) / ((j : ℚ) - 1)) / q := by
    intro j hj
    obtain ⟨hj3,hjl⟩ := hJ j hj
    have h1 : (1 : ℚ) < j := by exact_mod_cast (show 1 < j by omega)
    have h79 : (j : ℚ) ≤ cut := by exact_mod_cast hjl
    apply (le_div_iff₀ hqpos).mpr
    rw [one_mul,hq,div_le_div_iff₀ (hcutpos) (by linarith : 0 < (j : ℚ)-1)]
    nlinarith
  have hpoint : ∀ p ∈ F, (p : ℚ) / ((p : ℚ) - 1) ≤
      q * ∏ j ∈ J, (if j = p then ((j : ℚ) / ((j : ℚ) - 1)) / q else 1) := by
    intro p hpF
    by_cases hpJ : p ∈ J
    · rw [Finset.prod_ite_eq', if_pos hpJ]
      have hq' : q * (((p : ℚ) / ((p : ℚ) - 1)) / q) = (p : ℚ) / ((p : ℚ) - 1) := by
        field_simp
      rw [hq']
    · rw [Finset.prod_ite_eq', if_neg hpJ, mul_one]
      exact hratio p (hge p (hprime p hpF) (htwo p hpF) hpJ)
  have hF1 : (∏ p ∈ F, (p : ℚ) / ((p : ℚ) - 1)) ≤
      q ^ F.card * ∏ j ∈ J, (if j ∈ F then ((j : ℚ) / ((j : ℚ) - 1)) / q else 1) := by
    calc (∏ p ∈ F, (p : ℚ) / ((p : ℚ) - 1))
        ≤ ∏ p ∈ F,
            (q * ∏ j ∈ J, (if j = p then ((j : ℚ) / ((j : ℚ) - 1)) / q else 1)) :=
          Finset.prod_le_prod
            (fun p hpF => by
              have hp2 : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast (hprime p hpF).two_le
              exact div_nonneg (by linarith) (by linarith))
            hpoint
      _ = q ^ F.card *
            ∏ p ∈ F, ∏ j ∈ J, (if j = p then ((j : ℚ) / ((j : ℚ) - 1)) / q else 1) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const]
      _ = q ^ F.card *
            ∏ j ∈ J, (if j ∈ F then ((j : ℚ) / ((j : ℚ) - 1)) / q else 1) := by
          rw [Finset.prod_comm]
          simp only [Finset.prod_ite_eq]
  have hJbound : (∏ j ∈ J, (if j ∈ F then ((j : ℚ) / ((j : ℚ) - 1)) / q else 1)) ≤
      ∏ j ∈ J, ((j : ℚ) / ((j : ℚ) - 1)) / q := by
    apply Finset.prod_le_prod
    · intro j hj
      split_ifs with h
      · linarith [hJsmall j hj]
      · exact zero_le_one
    · intro j hj
      split_ifs with h
      · exact le_rfl
      · exact hJsmall j hj
  have hpow : q ^ F.card ≤ q ^ cap := pow_le_pow_right₀ hq1 hcap
  have hnonneg : 0 ≤ ∏ j ∈ J, (if j ∈ F then ((j : ℚ) / ((j : ℚ) - 1)) / q else 1) :=
    Finset.prod_nonneg (fun j hj => by split_ifs <;> first | linarith [hJsmall j hj] | exact zero_le_one)
  exact hF1.trans (mul_le_mul hpow hJbound hnonneg (by positivity))

set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
private lemma below_four (F : Finset ℕ) (hprime : ∀ p ∈ F, Nat.Prime p)
    (htwo : ∀ p ∈ F, p ≠ 2) (hcard : F.card ≤ 20) :
    (∏ p ∈ F, (p : ℚ) / ((p : ℚ) - 1)) < 4 := by
  let L : List ℕ := [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73]
  let J : Finset ℕ := L.toFinset
  have hFinite : ∀ x : Fin 79, x.val.Prime → x.val ≠ 2 → x.val ∈ J := by
    decide +kernel
  have hSmall (p : ℕ) (hp : Nat.Prime p) (h2 : p ≠ 2) (hlt : p < 79) : p ∈ J :=
    hFinite ⟨p,hlt⟩ hp h2
  have hJ : ∀ j ∈ J, 3 ≤ j ∧ j ≤ 79 := by decide +kernel
  apply (support_bound F J 20 79 hprime htwo hcard (by decide) hSmall hJ).trans_lt
  change _ * (L.toFinset.prod _) < _
  rw [List.prod_toFinset _ (show L.Nodup by decide +kernel)]
  norm_num [L, List.prod_cons, List.prod_nil]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
private lemma below_eight (F : Finset ℕ) (hprime : ∀ p ∈ F, Nat.Prime p)
    (htwo : ∀ p ∈ F, p ≠ 2) (hcard : F.card ≤ 165) :
    (∏ p ∈ F, (p : ℚ) / ((p : ℚ) - 1)) < 8 := by
  let L : List ℕ := [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233]
  let J : Finset ℕ := L.toFinset
  have hFinite : ∀ x : Fin 239, x.val.Prime → x.val ≠ 2 → x.val ∈ J := by
    decide +kernel
  have hSmall (p : ℕ) (hp : Nat.Prime p) (h2 : p ≠ 2) (hlt : p < 239) : p ∈ J :=
    hFinite ⟨p,hlt⟩ hp h2
  have hJ : ∀ j ∈ J, 3 ≤ j ∧ j ≤ 239 := by decide +kernel
  apply (support_bound F J 165 239 hprime htwo hcard (by decide) hSmall hJ).trans_lt
  change _ * (L.toFinset.prod _) < _
  rw [List.prod_toFinset _ (show L.Nodup by decide +kernel)]
  norm_num [L, List.prod_cons, List.prod_nil]

/-- The multiplier four still requires at least 21 distinct odd primes. -/
def H1 : Prop :=
  ∀ n : ℕ, Odd n → 21 ≤ n.primeFactors.card → sigma n ≠ 4 * n

/-- Higher power-of-two multipliers still require at least 166 odd primes. -/
def H2 : Prop :=
  ∀ n e : ℕ, Odd n → 166 ≤ n.primeFactors.card → 3 ≤ e → sigma n ≠ 2 ^ e * n

theorem main : H1 → H2 → OMA.R_oeis_a353639_R1.H2 := by
  intro h1 h2 n e ho _ he hs
  have hn : n ≠ 0 := by rintro rfl; norm_num at ho
  have hnQ : (0 : ℚ) < n := by exact_mod_cast (Nat.pos_of_ne_zero hn)
  have hsig : sigma n = ArithmeticFunction.sigma 1 n := by
    rw [ArithmeticFunction.sigma_one_apply]
    rfl
  have hp (p : ℕ) (h : p ∈ n.primeFactors) : Nat.Prime p := Nat.prime_of_mem_primeFactors h
  have htwo (p : ℕ) (h : p ∈ n.primeFactors) : p ≠ 2 :=
    fun heq => ho.not_two_dvd_nat (heq ▸ Nat.dvd_of_mem_primeFactors h)
  have hprod : (2 : ℚ) ^ e ≤ ∏ p ∈ n.primeFactors, (p : ℚ) / ((p : ℚ) - 1) := by
    have h := sigma_euler_bound n hn
    rw [← hsig, hs, Nat.cast_mul, Nat.cast_pow] at h
    norm_num only [Nat.cast_ofNat] at h
    exact le_of_mul_le_mul_right (by simpa only [mul_comm] using h) hnQ
  by_cases he2 : e = 2
  · subst e
    by_cases hc : 21 ≤ n.primeFactors.card
    · exact h1 n ho hc (by norm_num at hs ⊢; exact hs)
    · have h := hprod.trans_lt (below_four _ hp htwo (by omega))
      norm_num at h
  · have he3 : 3 ≤ e := by omega
    by_cases hc : 166 ≤ n.primeFactors.card
    · exact h2 n e ho hc he3 hs
    · have h := hprod.trans_lt (below_eight _ hp htwo (by omega))
      have hge : (8 : ℚ) ≤ 2 ^ e := by
        have hpw := pow_le_pow_right₀ (show (1 : ℚ) ≤ 2 by decide) he3
        norm_num at hpw ⊢
        exact hpw
      exact (not_lt_of_ge hge) h

end OMA.R_oeis_a353639_R1_H2_R1
