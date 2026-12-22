import OMAReductions.R_AgohGiuga_agoh_giuga_variants_giuga_R1

/-!
Reduction `AgohGiuga.agoh_giuga.variants.giuga.R1.H3.R2` of the Carmichael-Giuga core step
(`R1.H3`).

Unconditionally proves:
1. `Odd n`: since `n` is squarefree and composite, `n` has an odd prime factor `q`; the
   Carmichael condition `(q - 1) ∣ (n - 1)` gives `2 ∣ (n - 1)`, forcing `Odd n`.
2. At least three distinct prime factors `3 ≤ n.primeFactors.card` (hence `105 ≤ n`):
   - `|primeFactors| ≠ 0, 1` since `n` is squarefree composite;
   - `|primeFactors| ≠ 2` since if `n = p * q` with `p < q`, the weak Giuga condition
     `q ∣ (n / q - 1) = p - 1` is impossible for `0 < p - 1 < q`.

Splits the remaining odd, squarefree, `3 ≤ ω(n)` (`105 ≤ n`) frontier by divisibility by 3:
- `H1`: `3 ∣ n` (`105 ≤ n`, `Odd n`, `Squarefree n`, `3 ≤ n.primeFactors.card`).
- `H2`: `¬ (3 ∣ n)` (`105 ≤ n`, `Odd n`, `Squarefree n`, `3 ≤ n.primeFactors.card`).
-/

-- Reduction AgohGiuga.agoh_giuga.variants.giuga.R1.H3.R2 of step AgohGiuga.agoh_giuga.variants.giuga.R1.H3
-- Credit: @danwahl

namespace OMA.R_AgohGiuga_agoh_giuga_variants_giuga_R1_H3_R2

private lemma prod_primeFactors_eq_of_squarefree {n : ℕ} (hsq : Squarefree n) :
    ∏ p ∈ n.primeFactors, p = n := by
  exact Nat.prod_primeFactors_of_squarefree hsq

private lemma exists_odd_prime_factor {n : ℕ} (hcomp : n.Composite) (hsq : Squarefree n) :
    ∃ q ∈ n.primeFactors, 3 ≤ q := by
  by_contra hall
  push Not at hall
  have hn0 : n ≠ 0 := by have := hcomp.1; omega
  have hsub : n.primeFactors ⊆ {2} := by
    intro q hq
    have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
    have hq2 := hqp.two_le
    have hqlt := hall q hq
    simp only [Finset.mem_singleton]
    omega
  have hprod : ∏ p ∈ n.primeFactors, p = n := prod_primeFactors_eq_of_squarefree hsq
  have hle : n ≤ 2 := by
    rw [← hprod]
    calc ∏ p ∈ n.primeFactors, p
        ≤ ∏ p ∈ ({2} : Finset ℕ), p := by
          apply Finset.prod_le_prod_of_subset_of_one_le' hsub
          intro p hp _
          simp only [Finset.mem_singleton] at hp
          omega
      _ = 2 := by simp
  have hgt1 := hcomp.1
  have hn2 : n = 2 := by omega
  subst hn2
  exact hcomp.2 (by norm_num)

private lemma odd_of_carmichael {n : ℕ} (hcomp : n.Composite) (hsq : Squarefree n)
    (hcarm : ∀ p ∈ n.primeFactors, (p - 1) ∣ (n - 1)) : Odd n := by
  obtain ⟨q, hq, hq3⟩ := exists_odd_prime_factor hcomp hsq
  have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
  have hq_odd : q % 2 = 1 := by
    rcases hqp.eq_two_or_odd with rfl | hodd <;> omega
  have h2q : 2 ∣ (q - 1) := by omega
  have h2n : 2 ∣ (n - 1) := dvd_trans h2q (hcarm q hq)
  rcases h2n with ⟨k, hk⟩
  have hgt1 := hcomp.1
  exact ⟨k, by omega⟩

private lemma three_le_card_primeFactors {n : ℕ} (hcomp : n.Composite) (hsq : Squarefree n)
    (hgiuga : ∀ p ∈ n.primeFactors, p ∣ (n / p - 1)) :
    3 ≤ n.primeFactors.card := by
  have hn0 : n ≠ 0 := by have := hcomp.1; omega
  have hprod : ∏ p ∈ n.primeFactors, p = n := prod_primeFactors_eq_of_squarefree hsq
  by_contra hlt
  have hcases : n.primeFactors.card = 0 ∨ n.primeFactors.card = 1 ∨ n.primeFactors.card = 2 := by
    omega
  rcases hcases with h0 | h1 | h2
  · rw [Finset.card_eq_zero] at h0
    rw [h0, Finset.prod_empty] at hprod
    have := hcomp.1
    omega
  · obtain ⟨p, hp⟩ := Finset.card_eq_one.mp h1
    have hpmem : p ∈ n.primeFactors := by rw [hp]; simp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hpmem
    rw [hp, Finset.prod_singleton] at hprod
    rw [← hprod] at hcomp
    exact hcomp.2 hpp
  · obtain ⟨p, q, hpq, hpair⟩ := Finset.card_eq_two.mp h2
    have hpmem : p ∈ n.primeFactors := by rw [hpair]; simp
    have hqmem : q ∈ n.primeFactors := by rw [hpair]; simp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hpmem
    have hqp : q.Prime := Nat.prime_of_mem_primeFactors hqmem
    rw [hpair, Finset.prod_pair hpq] at hprod
    rcases lt_or_gt_of_ne hpq with hlt' | hgt'
    · have hdvd := hgiuga q hqmem
      have hdiv : n / q = p := by
        rw [← hprod, Nat.mul_div_cancel p hqp.pos]
      rw [hdiv] at hdvd
      have hpos : 0 < p - 1 := by have := hpp.two_le; omega
      have hle := Nat.le_of_dvd hpos hdvd
      omega
    · have hdvd := hgiuga p hpmem
      have hdiv : n / p = q := by
        rw [← hprod, Nat.mul_div_cancel_left q hpp.pos]
      rw [hdiv] at hdvd
      have hpos : 0 < q - 1 := by have := hqp.two_le; omega
      have hle := Nat.le_of_dvd hpos hdvd
      omega

private lemma ge_105_of_odd_three_primes {n : ℕ} (hcomp : n.Composite) (hsq : Squarefree n)
    (hodd : Odd n) (hcard : 3 ≤ n.primeFactors.card) : 105 ≤ n := by
  have hn0 : n ≠ 0 := by have := hcomp.1; omega
  have hprod : ∏ p ∈ n.primeFactors, p = n := prod_primeFactors_eq_of_squarefree hsq
  obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hcard
  obtain ⟨a, b, c, hab, hac, hbc, hSeq⟩ := Finset.card_eq_three.mp hScard
  have ha_mem : a ∈ n.primeFactors := hSsub (by rw [hSeq]; simp)
  have hb_mem : b ∈ n.primeFactors := hSsub (by rw [hSeq]; simp)
  have hc_mem : c ∈ n.primeFactors := hSsub (by rw [hSeq]; simp)
  have ha_p : a.Prime := Nat.prime_of_mem_primeFactors ha_mem
  have hb_p : b.Prime := Nat.prime_of_mem_primeFactors hb_mem
  have hc_p : c.Prime := Nat.prime_of_mem_primeFactors hc_mem
  have hge3 : ∀ p ∈ n.primeFactors, 3 ≤ p := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpd := Nat.dvd_of_mem_primeFactors hp
    have hpo : Odd p := hodd.of_dvd_nat hpd
    rcases hpo with ⟨t, ht⟩
    have := hpp.two_le
    omega
  have ha3 : 3 ≤ a := hge3 a ha_mem
  have hb3 : 3 ≤ b := hge3 b hb_mem
  have hc3 : 3 ≤ c := hge3 c hc_mem
  have hne4 : ∀ p : ℕ, p.Prime → p ≠ 4 := fun p hp h4 => by rw [h4] at hp; exact absurd hp (by decide)
  have hne6 : ∀ p : ℕ, p.Prime → p ≠ 6 := fun p hp h6 => by rw [h6] at hp; exact absurd hp (by decide)
  have h105 : 105 ≤ a * b * c := by
    have ha4 := hne4 a ha_p; have ha6 := hne6 a ha_p
    have hb4 := hne4 b hb_p; have hb6 := hne6 b hb_p
    have hc4 := hne4 c hc_p; have hc6 := hne6 c hc_p
    have hmax : ∀ x y z : ℕ, 3 ≤ x → x < y → y < z →
        x ≠ 4 → x ≠ 6 → y ≠ 4 → y ≠ 6 → z ≠ 4 → z ≠ 6 → 105 ≤ x * y * z := by
      intro x y z hx hxy hyz _ _ hy4 hy6 hz4 hz6
      have hy5 : 5 ≤ y := by omega
      have hz7 : 7 ≤ z := by omega
      have hxy_mul : 15 ≤ x * y := by nlinarith
      nlinarith
    rcases lt_or_gt_of_ne hab with h1 | h1 <;>
      rcases lt_or_gt_of_ne hac with h2 | h2 <;>
      rcases lt_or_gt_of_ne hbc with h3 | h3
    · exact hmax a b c ha3 h1 h3 ha4 ha6 hb4 hb6 hc4 hc6
    · have := hmax a c b ha3 h2 h3 ha4 ha6 hc4 hc6 hb4 hb6; linarith
    · omega
    · have := hmax c a b hc3 h2 h1 hc4 hc6 ha4 ha6 hb4 hb6; linarith
    · have := hmax b a c hb3 h1 h2 hb4 hb6 ha4 ha6 hc4 hc6; linarith
    · omega
    · have := hmax b c a hb3 h3 h2 hb4 hb6 hc4 hc6 ha4 ha6; linarith
    · have := hmax c b a hc3 h3 h1 hc4 hc6 hb4 hb6 ha4 ha6; linarith
  have hSprod : ∏ p ∈ S, p = a * b * c := by
    rw [hSeq, Finset.prod_insert (by simp [hab, hac]), Finset.prod_pair hbc]
    ring
  have hle : ∏ p ∈ S, p ≤ ∏ p ∈ n.primeFactors, p :=
    Finset.prod_le_prod_of_subset_of_one_le' hSsub fun p hp _ =>
      (Nat.prime_of_mem_primeFactors hp).one_le
  omega

/-- Odd squarefree Carmichael-Giuga numbers divisible by 3 (`105 ≤ n`, `3 ≤ ω(n)`). -/
def H1 : Prop :=
  ∀ n : ℕ, 105 ≤ n → Odd n → 3 ∣ n → Squarefree n → 3 ≤ n.primeFactors.card →
    (∀ p ∈ n.primeFactors, (p - 1) ∣ (n - 1)) →
    (∀ p ∈ n.primeFactors, p ∣ (n / p - 1)) → False

/-- Odd squarefree Carmichael-Giuga numbers coprime to 3 (`105 ≤ n`, `3 ≤ ω(n)`). -/
def H2 : Prop :=
  ∀ n : ℕ, 105 ≤ n → Odd n → ¬ (3 ∣ n) → Squarefree n → 3 ≤ n.primeFactors.card →
    (∀ p ∈ n.primeFactors, (p - 1) ∣ (n - 1)) →
    (∀ p ∈ n.primeFactors, p ∣ (n / p - 1)) → False

theorem main : H1 → H2 → OMA.R_AgohGiuga_agoh_giuga_variants_giuga_R1.H3 := by
  intro h1 h2 n hcomp hsq hcarm hgiuga
  have hodd : Odd n := odd_of_carmichael hcomp hsq hcarm
  have hcard : 3 ≤ n.primeFactors.card := three_le_card_primeFactors hcomp hsq hgiuga
  have h105 : 105 ≤ n := ge_105_of_odd_three_primes hcomp hsq hodd hcard
  by_cases h3 : 3 ∣ n
  · exact h1 n h105 hodd h3 hsq hcard hcarm hgiuga
  · exact h2 n h105 hodd h3 hsq hcard hcarm hgiuga

end OMA.R_AgohGiuga_agoh_giuga_variants_giuga_R1_H3_R2
