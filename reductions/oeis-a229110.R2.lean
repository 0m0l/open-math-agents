import OMAStatements.S_oeis_a229110
import Mathlib
import Mathlib.Tactic

/-!
Reduction oeis-a229110.R2 of A229110: sum of non-divisors of `n` modulo `n`.

The statement of A229110 is proved here for every even `n` and for every odd `n`
with at most seven distinct prime factors: for such `n` the abundancy index is
`sigma(n)/n < 3`, so `n | sigma(n)` is impossible (which is what `a(n) = 0`
means for odd `n`).  What is left is exactly: no odd perfect number (`H1`, the
odd perfect number problem) and no odd `k`-perfect number with `k ≥ 3` and at
least eight distinct prime factors (`H2`).  `H2` is strictly weaker than the
corresponding hypothesis of `oeis-a229110.R1`, which needs only six distinct
prime factors (this file uses the sharper Euler product bound over the seven
smallest odd primes: `3/2 · 5/4 · 7/6 · 11/10 · 13/12 · 17/16 · 19/18 < 3`).
-/

namespace OMA.R_oeis_a229110_R2

open scoped BigOperators

/-- There is no odd perfect number. -/
def H1 : Prop := ∀ n : ℕ, Odd n → OMA.S_oeis_a229110.sigmaFun n ≠ 2 * n

/-- No odd `k`-perfect number with `k ≥ 3` has eight distinct prime factors. -/
def H2 : Prop := ∀ n k : ℕ, Odd n → 3 ≤ k → 8 ≤ n.primeFactors.card →
  OMA.S_oeis_a229110.sigmaFun n ≠ k * n

lemma sum_Icc_two (n : ℕ) : 2 * (Finset.Icc 1 n).sum (fun k => k) = n * (n + 1) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (by omega), mul_add, ih]
    ring


lemma sigma_le (n : ℕ) :
    OMA.S_oeis_a229110.sigmaFun n ≤ (Finset.Icc 1 n).sum (fun k => k) := by
  unfold OMA.S_oeis_a229110.sigmaFun
  exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)


lemma sigma_big (n : ℕ) (hn : 1 < n) : n + 1 ≤ OMA.S_oeis_a229110.sigmaFun n := by
  unfold OMA.S_oeis_a229110.sigmaFun
  have hsub : ({1, n} : Finset ℕ) ⊆ (Finset.Icc 1 n).filter (fun d => n % d = 0) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · simp; omega
    · simp; omega
  have h := Finset.sum_le_sum_of_subset (f := fun k : ℕ => k) hsub
  rw [Finset.sum_pair (by omega)] at h
  omega


lemma arith (n S σ : ℕ) (hn : 1 ≤ n) (hS : 2 * S = n * (n + 1)) (hle : σ ≤ S)
    (hodd : Odd n → 1 < n → ¬ n ∣ σ) :
    (S - σ) % n = 0 ↔ n = 1 ∨ ∃ k : ℕ, 2 * σ = (2 * k + 1) * n := by
  rcases Nat.even_or_odd n with he | ho
  · obtain ⟨j, hj⟩ := he
    have hj2 : n = 2 * j := by omega
    subst hj2
    have hS' : S = j * (2 * j + 1) := by nlinarith
    constructor
    · intro h
      right
      obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero h
      have hq' : S = 2 * j * q + σ := by omega
      have hqj : q ≤ j := by
        by_contra hc
        have : j + 1 ≤ q := by omega
        have h1 : 2 * j * (j + 1) ≤ 2 * j * q := Nat.mul_le_mul_left _ this
        nlinarith
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hqj
      refine ⟨d, ?_⟩
      nlinarith
    · rintro (h | ⟨k, hk⟩)
      · omega
      · rcases le_total j k with hjk | hkj
        · have : S ≤ σ := by nlinarith
          have : S - σ = 0 := by omega
          rw [this]; simp
        · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkj
          have : S - σ = 2 * (k + d) * d := by
            apply Nat.sub_eq_of_eq_add
            nlinarith
          rw [this, Nat.mul_mod_right]
  · by_cases h1 : n = 1
    · subst h1
      constructor
      · intro _
        left
        rfl
      · intro _
        exact Nat.mod_one _
    · have hgt : 1 < n := by omega
      have hnd := hodd ho hgt
      obtain ⟨j, hj⟩ := ho
      have hSd : n ∣ S := by
        refine ⟨j + 1, ?_⟩
        subst hj
        nlinarith
      constructor
      · intro h
        exfalso
        apply hnd
        have hd : n ∣ S - σ := Nat.dvd_of_mod_eq_zero h
        have h3 : n ∣ (S - σ) + σ := by rwa [Nat.sub_add_cancel hle]
        exact (Nat.dvd_add_right hd).mp h3
      · rintro (h | ⟨k, hk⟩)
        · exact absurd h h1
        · exfalso
          apply hnd
          have hd : n ∣ 2 * σ := ⟨2 * k + 1, by rw [hk]; ring⟩
          have hc : Nat.Coprime n 2 := by
            rw [Nat.coprime_comm]
            exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by omega)
          exact hc.dvd_of_dvd_mul_left hd


theorem geometric_abundancy_bound (p e : ℕ) (hp : 2 ≤ p) :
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


theorem sigma_euler_bound (n : ℕ) (hn : n ≠ 0) :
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


theorem registered_sigma_eq (n : ℕ) (hn : n ≠ 0) :
    OMA.S_oeis_a229110.sigmaFun n = ArithmeticFunction.sigma 1 n := by
  have hf : (Finset.Icc 1 n).filter (fun d => n % d = 0) = n.divisors := by
    ext d
    constructor
    · intro hd
      obtain ⟨hI, hm⟩ := Finset.mem_filter.mp hd
      exact Nat.mem_divisors.mpr ⟨Nat.dvd_of_mod_eq_zero hm, hn⟩
    · intro hd
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
        ⟨Nat.pos_of_mem_divisors hd, Nat.divisor_le hd⟩, ?_⟩
      exact Nat.mod_eq_zero_of_dvd (Nat.dvd_of_mem_divisors hd)
  unfold OMA.S_oeis_a229110.sigmaFun
  rw [hf, ArithmeticFunction.sigma_one_apply]


/-- The Euler product of an odd number with at most seven distinct prime
factors is smaller than `3`. -/
lemma seven_prime_product (F : Finset ℕ) (hprime : ∀ p ∈ F, Nat.Prime p)
    (htwo : ∀ p ∈ F, p ≠ 2) (hcard : F.card ≤ 7) :
    (∏ p ∈ F, (p : ℚ) / ((p : ℚ) - 1)) < 3 := by
  obtain ⟨J, hJ⟩ : ∃ J : Finset ℕ, J = {3, 5, 7, 11, 13, 17, 19} := ⟨_, rfl⟩
  have hJcard : J.card = 7 := by rw [hJ]; simp
  have hmem : ∀ p : ℕ, p ∈ J ↔
      p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13 ∨ p = 17 ∨ p = 19 := by
    intro p; rw [hJ]; simp
  have hsmall : ∀ p : ℕ, Nat.Prime p → p ≠ 2 → p < 23 → p ∈ J := by
    intro p hp h2 hlt
    have h2le : 2 ≤ p := hp.two_le
    have h3le : 3 ≤ p := by omega
    interval_cases p <;> first | (simp [hmem]; done) | (norm_num at hp)
  have hge : ∀ p : ℕ, Nat.Prime p → p ≠ 2 → p ∉ J → 23 ≤ p := by
    intro p hp h2 hJp
    by_contra h
    exact hJp (hsmall p hp h2 (by omega))
  have hratio : ∀ p : ℕ, 23 ≤ p → (p : ℚ) / ((p : ℚ) - 1) ≤ 23 / 22 := by
    intro p h
    have hp23 : (23 : ℚ) ≤ p := by exact_mod_cast h
    rw [div_le_iff₀ (by linarith : (0 : ℚ) < (p : ℚ) - 1)]
    nlinarith
  set q : ℚ := 23 / 22 with hq
  have hq1 : (1 : ℚ) ≤ q := by norm_num [hq]
  have hq0 : q ≠ 0 := by norm_num [hq]
  have hqpos : (0 : ℚ) < q := by norm_num [hq]
  have hJsmall : ∀ j ∈ J, (1 : ℚ) ≤ ((j : ℚ) / ((j : ℚ) - 1)) / q := by
    intro j hj
    have hj' : j = 3 ∨ j = 5 ∨ j = 7 ∨ j = 11 ∨ j = 13 ∨ j = 17 ∨ j = 19 := (hmem j).mp hj
    rcases hj' with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [hq]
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
  have hpow : q ^ F.card ≤ q ^ 7 := pow_le_pow_right₀ hq1 hcard
  have hnum : q ^ 7 * (∏ j ∈ J, ((j : ℚ) / ((j : ℚ) - 1)) / q) < 3 := by
    have hsplit : (∏ j ∈ J, ((j : ℚ) / ((j : ℚ) - 1)) / q) =
        (∏ j ∈ J, (j : ℚ) / ((j : ℚ) - 1)) / q ^ 7 := by
      rw [Finset.prod_div_distrib, Finset.prod_const, hJcard]
    rw [hsplit]
    have hpos : (0 : ℚ) < q ^ 7 := pow_pos hqpos _
    rw [mul_div_cancel₀ _ (ne_of_gt hpos)]
    rw [hJ]
    norm_num [Finset.prod_insert]
  calc (∏ p ∈ F, (p : ℚ) / ((p : ℚ) - 1))
      ≤ q ^ F.card * ∏ j ∈ J, (if j ∈ F then ((j : ℚ) / ((j : ℚ) - 1)) / q else 1) := hF1
    _ ≤ q ^ 7 * (∏ j ∈ J, ((j : ℚ) / ((j : ℚ) - 1)) / q) :=
        mul_le_mul hpow hJbound
          (Finset.prod_nonneg
            (fun j hj => by
              split_ifs with h
              · linarith [hJsmall j hj]
              · exact zero_le_one))
          (le_of_lt (pow_pos hqpos 7))
    _ < 3 := hnum

theorem odd_seven_sigma_bound (n : ℕ) (hn : Odd n) (hc : n.primeFactors.card ≤ 7) :
    OMA.S_oeis_a229110.sigmaFun n < 3 * n := by
  have hn0 : n ≠ 0 := by rintro rfl; norm_num at hn
  have hprod := seven_prime_product n.primeFactors
    (fun p hp => Nat.prime_of_mem_primeFactors hp)
    (fun p hp he => hn.not_two_dvd_nat (he ▸ (Nat.dvd_of_mem_primeFactors hp))) hc
  have hnQ : (0 : ℚ) < n := by exact_mod_cast (Nat.pos_of_ne_zero hn0)
  have h := (sigma_euler_bound n hn0).trans_lt (mul_lt_mul_of_pos_left hprod hnQ)
  have hQ : ((ArithmeticFunction.sigma 1 n : ℕ) : ℚ) < 3 * (n : ℚ) := by
    simpa only [mul_comm] using h
  rw [registered_sigma_eq n hn0]
  exact_mod_cast hQ

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a229110.main := by
  intro h1 h2 n hn
  unfold OMA.S_oeis_a229110.a229110 OMA.S_oeis_a229110.antisigmaFun
    OMA.S_oeis_a229110.Hemiperfect
  refine arith n _ _ hn (sum_Icc_two n) (sigma_le n) ?_
  intro ho hgt hdvd
  obtain ⟨c, hc⟩ := hdvd
  have hb := sigma_big n hgt
  rcases Nat.lt_or_ge c 3 with hc3 | hc3
  · interval_cases c
    · omega
    · omega
    · exact h1 n ho (by rw [hc]; ring)
  · by_cases hcard : n.primeFactors.card ≤ 7
    · have hs := odd_seven_sigma_bound n ho hcard
      have h3n : 3 * n ≤ OMA.S_oeis_a229110.sigmaFun n := by
        rw [hc, mul_comm n c]
        exact Nat.mul_le_mul_right n hc3
      omega
    · exact h2 n c ho hc3 (by omega) (by rw [hc]; ring)

end OMA.R_oeis_a229110_R2
