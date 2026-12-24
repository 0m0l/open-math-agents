import OMAReductions.R_oeis_a229110_R2

/-!
For odd multiplier at least four, refine the Euler product argument in
the merged R2 reduction to twenty distinct prime factors. In both branches
the largest prime in an odd multiperfect number is supplied by a smaller
repeated prime through its geometric divisor sum.
-/

namespace OMA.R_oeis_a229110_R2_H2_R1
open OMA.S_oeis_a229110 OMA.R_oeis_a229110_R2
open scoped BigOperators
open Finset
set_option maxRecDepth 3000 in
private lemma twenty_prime_product (F : Finset ℕ) (hprime : ∀ p ∈ F, Nat.Prime p)
    (htwo : ∀ p ∈ F, p ≠ 2) (hcard : F.card ≤ 20) :
    (∏ p ∈ F, (p : ℚ) / ((p : ℚ) - 1)) < 4 := by
  obtain ⟨J, hJ⟩ : ∃ J : Finset ℕ, J = {3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73} := ⟨_, rfl⟩
  have hJcard : J.card = 20 := by rw [hJ]; simp
  have hsmall : ∀ p : ℕ, Nat.Prime p → p ≠ 2 → p < 79 → p ∈ J := by
    have hFinite : ∀ x : Fin 79, x.val.Prime → x.val ≠ 2 → x.val ∈ J := by
      rw [hJ]
      decide +kernel
    intro p hp h2 hl
    exact hFinite ⟨p,hl⟩ hp h2
  have hge : ∀ p : ℕ, Nat.Prime p → p ≠ 2 → p ∉ J → 79 ≤ p := by
    intro p hp h2 hJp
    by_contra h
    exact hJp (hsmall p hp h2 (by omega))
  have hratio : ∀ p : ℕ, 79 ≤ p → (p : ℚ) / ((p : ℚ) - 1) ≤ 79 / 78 := by
    intro p h
    have hp79 : (79 : ℚ) ≤ p := by exact_mod_cast h
    rw [div_le_iff₀ (by linarith : (0 : ℚ) < (p : ℚ) - 1)]
    nlinarith
  set q : ℚ := 79 / 78 with hq
  have hq1 : (1 : ℚ) ≤ q := by norm_num [hq]
  have hq0 : q ≠ 0 := by norm_num [hq]
  have hqpos : (0 : ℚ) < q := by norm_num [hq]
  have hJsmall : ∀ j ∈ J, (1 : ℚ) ≤ ((j : ℚ) / ((j : ℚ) - 1)) / q := by
    intro j hj
    have hjl : j ≤ 79 := by
      rw [hJ] at hj
      simp only [Finset.mem_insert,Finset.mem_singleton] at hj
      omega
    have hj3 : 3 ≤ j := by
      rw [hJ] at hj
      simp only [Finset.mem_insert,Finset.mem_singleton] at hj
      omega
    have h1 : (1 : ℚ) < j := by exact_mod_cast (show 1 < j by omega)
    have h79 : (j : ℚ) ≤ 79 := by exact_mod_cast hjl
    apply (le_div_iff₀ hqpos).mpr
    rw [one_mul,hq,div_le_div_iff₀ (by norm_num : 0 < (78 : ℚ)) (by linarith : 0 < (j : ℚ)-1)]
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
  have hpow : q ^ F.card ≤ q ^ 20 := pow_le_pow_right₀ hq1 hcard
  have hnum : q ^ 20 * (∏ j ∈ J, ((j : ℚ) / ((j : ℚ) - 1)) / q) < 4 := by
    have hsplit : (∏ j ∈ J, ((j : ℚ) / ((j : ℚ) - 1)) / q) =
        (∏ j ∈ J, (j : ℚ) / ((j : ℚ) - 1)) / q ^ 20 := by
      rw [Finset.prod_div_distrib, Finset.prod_const, hJcard]
    rw [hsplit]
    have hpos : (0 : ℚ) < q ^ 20 := pow_pos hqpos _
    rw [mul_div_cancel₀ _ (ne_of_gt hpos)]
    rw [hJ]
    norm_num [Finset.prod_insert]
  calc (∏ p ∈ F, (p : ℚ) / ((p : ℚ) - 1))
      ≤ q ^ F.card * ∏ j ∈ J, (if j ∈ F then ((j : ℚ) / ((j : ℚ) - 1)) / q else 1) := hF1
    _ ≤ q ^ 20 * (∏ j ∈ J, ((j : ℚ) / ((j : ℚ) - 1)) / q) :=
        mul_le_mul hpow hJbound
          (Finset.prod_nonneg
            (fun j hj => by
              split_ifs with h
              · linarith [hJsmall j hj]
              · exact zero_le_one))
          (le_of_lt (pow_pos hqpos 20))
    _ < 4 := hnum


private theorem geom_mod_self (q e : ℕ) (_hq : q.Prime) :
    (∑ i ∈ range (e+1), q^i) ≡ 1 [MOD q] := by
  rw [sum_range_succ',pow_zero]
  have hz : q ∣ ∑ j ∈ range e, q^(j+1) := by
    apply dvd_sum
    intro j hj
    exact dvd_pow_self q (by omega)
  have hmod := Nat.modEq_zero_iff_dvd.mpr hz
  simpa only [add_zero,zero_add] using hmod.add (Nat.ModEq.refl 1)

private theorem top_prime_has_smaller_witness {n q : ℕ} (hodd : Odd n)
    (hqm : q ∈ n.primeFactors)
    (hmax : ∀ p ∈ n.primeFactors, p ≤ q)
    (hdiv : n ∣ ArithmeticFunction.sigma 1 n) :
    ∃ p ∈ n.primeFactors, p < q ∧ 2 ≤ n.factorization p ∧
      q ∣ ∑ i ∈ range (n.factorization p+1), p^i := by
  obtain ⟨hq,hqd,hn⟩ := Nat.mem_primeFactors.mp hqm
  have hqs := dvd_trans hqd hdiv
  rw [ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hn] at hqs
  simp only [Nat.mul_one] at hqs
  obtain ⟨p,hpm,hp⟩ := (hq.prime.dvd_finsetProd_iff _).mp hqs
  have hne : p ≠ q := by
    intro he
    subst p
    have h0 := Nat.modEq_zero_iff_dvd.mpr hp
    have h1 := geom_mod_self q (n.factorization q) hq
    exact hq.not_dvd_one (Nat.modEq_zero_iff_dvd.mp (h1.symm.trans h0))
  have hlt := lt_of_le_of_ne (hmax p hpm) hne
  refine ⟨p,hpm,hlt,?_ ,hp⟩
  obtain ⟨pp,pd,_⟩ := Nat.mem_primeFactors.mp hpm
  have hepos := pp.factorization_pos_of_dvd hn pd
  by_contra! he
  have he1 : n.factorization p = 1 := by omega
  rw [he1] at hp
  simp only [Nat.reduceAdd,sum_range_succ,sum_range_zero,zero_add,pow_zero,pow_one] at hp
  have oddp : Odd p := by
    obtain ⟨x,h⟩ := hodd
    obtain ⟨k,hk⟩ := pd
    have h' : p*k % 2 = 1 := by rw [←hk,h];omega
    rw [Nat.mul_mod] at h'
    refine ⟨p/2,?_⟩
    have r : p%2 = 0 ∨ p%2 = 1 := by omega
    rcases r with hh|hh
    · simp [hh] at h'
    · omega
  have oddq : Odd q := by
    apply hq.odd_of_ne_two
    intro h
    rw [h] at hqd
    exact hodd.not_two_dvd_nat hqd
  obtain ⟨i,hi⟩ := oddp
  obtain ⟨j,hj⟩ := oddq
  have hb : 1+p < q := by omega
  exact (Nat.not_dvd_of_pos_of_lt (by omega) hb) hp

private theorem odd_twenty_sigma_bound (n : ℕ) (hn : Odd n) (hc : n.primeFactors.card ≤ 20) :
    sigmaFun n < 4*n := by
  have hn0 : n ≠ 0 := by rintro rfl; norm_num at hn
  have hprod := twenty_prime_product n.primeFactors
    (fun p hp => Nat.prime_of_mem_primeFactors hp)
    (fun p hp he => hn.not_two_dvd_nat (he ▸ Nat.dvd_of_mem_primeFactors hp)) hc
  have hnQ : (0 : ℚ) < n := by exact_mod_cast (Nat.pos_of_ne_zero hn0)
  have h := (sigma_euler_bound n hn0).trans_lt (mul_lt_mul_of_pos_left hprod hnQ)
  have hQ : ((ArithmeticFunction.sigma 1 n : ℕ) : ℚ) < 4 * (n : ℚ) := by
    simpa only [mul_comm] using h
  rw [registered_sigma_eq n hn0]
  exact_mod_cast hQ

/-- Odd triperfect numbers must contain a smaller repeated supplier of the largest prime. -/
def H1 : Prop := ∀ n q p : ℕ, Odd n → 8 ≤ n.primeFactors.card →
    q ∈ n.primeFactors → (∀ l ∈ n.primeFactors, l ≤ q) →
    p ∈ n.primeFactors → p < q → 2 ≤ n.factorization p →
    q ∣ (∑ i ∈ range (n.factorization p+1), p^i) →
    sigmaFun n ≠ 3*n

/-- An odd multiperfect number of index at least four needs at least 21 primes. -/
def H2 : Prop := ∀ n k q p : ℕ, Odd n → 4 ≤ k → 21 ≤ n.primeFactors.card →
    q ∈ n.primeFactors → (∀ l ∈ n.primeFactors, l ≤ q) →
    p ∈ n.primeFactors → p < q → 2 ≤ n.factorization p →
    q ∣ (∑ i ∈ range (n.factorization p+1), p^i) →
    sigmaFun n ≠ k*n

theorem main : H1 → H2 → OMA.R_oeis_a229110_R2.H2 := by
  intro h1 h2 n k ho hk hc hSig
  have hn0 : n ≠ 0 := by rintro rfl; norm_num at ho
  have hne : n.primeFactors.Nonempty := Finset.card_pos.mp (by omega)
  let q := n.primeFactors.max' hne
  have hq : q ∈ n.primeFactors := Finset.max'_mem _ _
  have hm (p : ℕ) (hp : p ∈ n.primeFactors) : p ≤ q := Finset.le_max' _ _ hp
  have hdiv : n ∣ ArithmeticFunction.sigma 1 n := by
    rw [←registered_sigma_eq n hn0,hSig,Nat.mul_comm]; exact dvd_mul_right _ _
  obtain ⟨p,hp,hpq,hpe,hsum⟩ := top_prime_has_smaller_witness ho hq hm hdiv
  by_cases h3 : k = 3
  · subst k
    exact h1 n q p ho hc hq hm hp hpq hpe hsum hSig
  · have h4 : 4 ≤ k := by omega
    by_cases h20 : n.primeFactors.card ≤ 20
    · have hlt := odd_twenty_sigma_bound n ho h20
      rw [hSig] at hlt
      exact (Nat.not_lt_of_ge (Nat.mul_le_mul_right n h4)) hlt
    · exact h2 n k q p ho h4 (by omega) hq hm hp hpq hpe hsum hSig

end OMA.R_oeis_a229110_R2_H2_R1
