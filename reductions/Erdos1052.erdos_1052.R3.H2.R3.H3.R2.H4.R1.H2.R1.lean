import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R3_H3_R2_H4_R1

/-!
# `K = 0` elimination, odd-component cross-divisibility, and repeated vs simple outside-support split (`Erdos1052.erdos_1052.R3.H2.R3.H3.R2.H4.R1.H2.R1`)

We reduce `OMA.R_Erdos1052_erdos_1052_R3_H2_R3_H3_R2_H4_R1.H2` (bounding the outside odd prime
support `U(n) = (n.primeFactors.erase 2) \ (2 ^ n.factorization 2 + 1).primeFactors` when the seed
support has size `≤ K`) into two hypotheses `H1` (bounding repeated outside primes `U_R`) and `H2`
(bounding simple outside primes `U_S` given bounded `U_R`) by proving unconditionally inside `main`:

1. **Unconditional elimination of `K = 0` (`1 ≤ n.factorization 2`, `1 ≤ seed.card`)**:
   Every balanced number `(∏ p ∈ n.primeFactors, (1 + p ^ e_p)) = 2 * n` (`0 < n`) satisfies
   `1 ≤ n.factorization 2`, hence `3 ≤ 2 ^ n.factorization 2 + 1` and
   `1 ≤ (2 ^ n.factorization 2 + 1).primeFactors.card`, discharging `K = 0` unconditionally (`L = 0`).
2. **Pure odd-component cross-divisibility on `U(n)`**:
   Every `q ∈ U(n)` is coprime to `1 + 2 ^ n.factorization 2`, stripping the dyadic factor from
   cross-divisibility to yield
   `q ^ n.factorization q ∣ ∏ r ∈ (n.primeFactors.erase 2).erase q, (1 + r ^ n.factorization r)`.
3. **Simple-chain injectivity & disjoint decomposition `U(n) = U_R(n) ∪ U_S(n)`**:
   Every simple outside prime `q ∈ U_S(n)` (`n.factorization q = 1`) has at most one simple-prime
   child (`p₁, p₂ ∈ n.primeFactors.erase 2` with `n.factorization pᵢ = 1` and `q ∣ 1 + pᵢ` implies
   `p₁ = p₂`), decomposing `U(n).card = U_R(n).card + U_S(n).card`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R3_H3_R2_H4_R1_H2_R1

open Finset

lemma two_fact_pos_of_balanced {n : ℕ} (hn : 0 < n)
    (hbal : (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)) = 2 * n) :
    1 ≤ n.factorization 2 := by
  by_contra h0
  have hv0 : n.factorization 2 = 0 := by omega
  have hnot2 : ¬ 2 ∣ n := by
    intro hd
    have hge : 1 ≤ n.factorization 2 :=
      Nat.Prime.factorization_pos_of_dvd Nat.prime_two hn.ne' hd
    omega
  have h2notmem : 2 ∉ n.primeFactors := fun hm => hnot2 (Nat.dvd_of_mem_primeFactors hm)
  have hev_each : ∀ p ∈ n.primeFactors, 2 ∣ 1 + p ^ n.factorization p := by
    intro p hp
    have hp2 : p ≠ 2 := fun heq => h2notmem (heq ▸ hp)
    have hpo : Odd p := (Nat.prime_of_mem_primeFactors hp).odd_of_ne_two hp2
    rw [add_comm, ← even_iff_two_dvd]
    exact (hpo.pow).add_one
  have hdvd_pow : 2 ^ n.primeFactors.card ∣ 2 * n := by
    have hprod := prod_dvd_prod_of_dvd (fun _ => 2) _ hev_each
    rw [prod_const, hbal] at hprod
    exact hprod
  have hle1 : n.primeFactors.card ≤ 1 := by
    by_contra hgt
    have h4 : 2 ^ 2 ∣ 2 ^ n.primeFactors.card := Nat.pow_dvd_pow 2 (by omega)
    have h4n : 4 ∣ 2 * n := h4.trans hdvd_pow
    obtain ⟨k, hk⟩ := h4n
    exact hnot2 ⟨k, by omega⟩
  have hcases : n.primeFactors.card = 0 ∨ n.primeFactors.card = 1 := by omega
  rcases hcases with hc0 | hc1
  · have hemp : n.primeFactors = ∅ := card_eq_zero.mp hc0
    rw [hemp, prod_empty] at hbal
    omega
  · obtain ⟨p, hp_eq⟩ := card_eq_one.mp hc1
    have hp_mem : p ∈ n.primeFactors := by rw [hp_eq]; exact mem_singleton_self p
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    have hpd : p ∣ n := Nat.dvd_of_mem_primeFactors hp_mem
    have hexp : 1 ≤ n.factorization p := hpp.factorization_pos_of_dvd hn.ne' hpd
    have hp2 : 2 ≤ p ^ n.factorization p :=
      le_trans hpp.two_le (Nat.le_self_pow (by omega) p)
    have hself : ∏ q ∈ n.primeFactors, q ^ n.factorization q = n :=
      Nat.prod_factorization_pow_eq_self hn.ne'
    rw [hp_eq, prod_singleton] at hself hbal
    omega

lemma seed_card_pos {a : ℕ} (ha : 1 ≤ a) : 1 ≤ (2 ^ a + 1).primeFactors.card := by
  have hgt1 : 1 < 2 ^ a + 1 := by
    have : 2 ≤ 2 ^ a := le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) ha)
    omega
  obtain ⟨q, hqp, hqd⟩ := Nat.exists_prime_and_dvd hgt1.ne'
  exact Finset.card_pos.mpr ⟨q, Nat.mem_primeFactors.mpr ⟨hqp, hqd, by positivity⟩⟩

lemma outside_pure_odd_cross {n q : ℕ}
    (hq : q ∈ (n.primeFactors.erase 2) \ (2 ^ n.factorization 2 + 1).primeFactors)
    (hcross : q ^ n.factorization q ∣ (1 + 2 ^ n.factorization 2) *
      ∏ r ∈ (n.primeFactors.erase 2).erase q, (1 + r ^ n.factorization r)) :
    q ^ n.factorization q ∣
      ∏ r ∈ (n.primeFactors.erase 2).erase q, (1 + r ^ n.factorization r) := by
  obtain ⟨hq_er2, hq_not_seed⟩ := mem_sdiff.mp hq
  have hqp : q.Prime := Nat.prime_of_mem_primeFactors (mem_erase.mp hq_er2).2
  have hnot_dvd : ¬ q ∣ 1 + 2 ^ n.factorization 2 := by
    intro hd
    rw [add_comm] at hd
    exact hq_not_seed (Nat.mem_primeFactors.mpr ⟨hqp, hd, by positivity⟩)
  have hcop : Nat.Coprime (q ^ n.factorization q) (1 + 2 ^ n.factorization 2) :=
    (hqp.coprime_iff_not_dvd.mpr hnot_dvd).pow_left _
  exact hcop.dvd_of_dvd_mul_left hcross

lemma simple_child_unique {n q p1 p2 : ℕ} (hn : 0 < n)
    (hbal : (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)) = 2 * n)
    (hq_er2 : q ∈ n.primeFactors.erase 2) (hq1 : n.factorization q = 1)
    (hp1 : p1 ∈ n.primeFactors) (hp1_1 : n.factorization p1 = 1)
    (hp2 : p2 ∈ n.primeFactors) (hp2_1 : n.factorization p2 = 1)
    (hd1 : q ∣ 1 + p1) (hd2 : q ∣ 1 + p2) : p1 = p2 := by
  by_contra hne
  obtain ⟨hq2, hqpf⟩ := mem_erase.mp hq_er2
  have hqp : q.Prime := Nat.prime_of_mem_primeFactors hqpf
  have hsub : ({p1, p2} : Finset ℕ) ⊆ n.primeFactors := by
    intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · exact hp1
    · exact (mem_singleton.mp hx) ▸ hp2
  have hprod_dvd :
      (∏ x ∈ ({p1, p2} : Finset ℕ), (1 + x ^ n.factorization x)) ∣ 2 * n := by
    rw [← hbal]
    exact prod_dvd_prod_of_subset _ _ _ hsub
  rw [prod_pair hne, hp1_1, hp2_1, pow_one, pow_one] at hprod_dvd
  have hqsq_2n : q ^ 2 ∣ 2 * n := by
    have hmul : q * q ∣ (1 + p1) * (1 + p2) := mul_dvd_mul hd1 hd2
    rw [← pow_two] at hmul
    exact hmul.trans hprod_dvd
  have hcop2 : Nat.Coprime (q ^ 2) 2 :=
    ((Nat.coprime_primes hqp Nat.prime_two).mpr hq2).pow_left 2
  have hqsq_n : q ^ 2 ∣ n := hcop2.dvd_of_dvd_mul_left hqsq_2n
  have hge2 : 2 ≤ n.factorization q := (hqp.pow_dvd_iff_le_factorization hn.ne').mp hqsq_n
  omega

/-- For `1 ≤ K`, bound the number of repeated odd primes `U_R(n)` (`2 ≤ n.factorization q`)
outside `(2 ^ n.factorization 2 + 1).primeFactors`. -/
def H1 : Prop :=
  ∀ K : ℕ, 1 ≤ K → ∃ R_cap : ℕ, ∀ n : ℕ, 0 < n → 1 ≤ n.factorization 2 →
    (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)) = 2 * n →
    (2 ^ n.factorization 2 + 1).primeFactors ⊆ n.primeFactors.erase 2 →
    (2 ^ n.factorization 2 + 1).primeFactors.card ≤ K →
    (∀ q ∈ (n.primeFactors.erase 2) \ (2 ^ n.factorization 2 + 1).primeFactors,
      q ^ n.factorization q ∣
        ∏ r ∈ (n.primeFactors.erase 2).erase q, (1 + r ^ n.factorization r)) →
    (((n.primeFactors.erase 2) \ (2 ^ n.factorization 2 + 1).primeFactors).filter
      (fun q => 2 ≤ n.factorization q)).card ≤ R_cap

/-- For `1 ≤ K` and bounded repeated outside support `≤ R_cap`, bound the simple outside primes
`U_S(n)` (`n.factorization q = 1`), equipped with pure odd cross-divisibility and out-degree `≤ 1`
in the simple-prime supplier graph. -/
def H2 : Prop :=
  ∀ K R_cap : ℕ, 1 ≤ K → ∃ S_cap : ℕ, ∀ n : ℕ, 0 < n → 1 ≤ n.factorization 2 →
    (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)) = 2 * n →
    (2 ^ n.factorization 2 + 1).primeFactors ⊆ n.primeFactors.erase 2 →
    (2 ^ n.factorization 2 + 1).primeFactors.card ≤ K →
    (((n.primeFactors.erase 2) \ (2 ^ n.factorization 2 + 1).primeFactors).filter
      (fun q => 2 ≤ n.factorization q)).card ≤ R_cap →
    (∀ q ∈ (n.primeFactors.erase 2) \ (2 ^ n.factorization 2 + 1).primeFactors,
      q ^ n.factorization q ∣
        ∏ r ∈ (n.primeFactors.erase 2).erase q, (1 + r ^ n.factorization r)) →
    (∀ q ∈ ((n.primeFactors.erase 2) \ (2 ^ n.factorization 2 + 1).primeFactors).filter
        (fun q => n.factorization q = 1),
      ∀ p1 ∈ n.primeFactors, n.factorization p1 = 1 →
      ∀ p2 ∈ n.primeFactors, n.factorization p2 = 1 →
      q ∣ 1 + p1 → q ∣ 1 + p2 → p1 = p2) →
    (((n.primeFactors.erase 2) \ (2 ^ n.factorization 2 + 1).primeFactors).filter
      (fun q => n.factorization q = 1)).card ≤ S_cap

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R3_H2_R3_H3_R2_H4_R1.H2 := by
  intro h1 h2 K
  by_cases hK0 : K = 0
  · refine ⟨0, fun n hn hbal _ hseed_le _ => ?_⟩
    have ha1 : 1 ≤ n.factorization 2 := two_fact_pos_of_balanced hn hbal
    have hpos_seed : 1 ≤ (2 ^ n.factorization 2 + 1).primeFactors.card := seed_card_pos ha1
    omega
  · have hK1 : 1 ≤ K := by omega
    obtain ⟨R_cap, hR⟩ := h1 K hK1
    obtain ⟨S_cap, hS⟩ := h2 K R_cap hK1
    refine ⟨R_cap + S_cap, fun n hn hbal hsub hseed_le hcross => ?_⟩
    have ha1 : 1 ≤ n.factorization 2 := two_fact_pos_of_balanced hn hbal
    let U := (n.primeFactors.erase 2) \ (2 ^ n.factorization 2 + 1).primeFactors
    have hpure : ∀ q ∈ U, q ^ n.factorization q ∣
        ∏ r ∈ (n.primeFactors.erase 2).erase q, (1 + r ^ n.factorization r) :=
      fun q hq => outside_pure_odd_cross hq (hcross q (mem_sdiff.mp hq).1)
    have hR_bound := hR n hn ha1 hbal hsub hseed_le hpure
    have hS_bound := hS n hn ha1 hbal hsub hseed_le hR_bound hpure
      (fun q hq p1 hp1 hp1_1 p2 hp2 hp2_1 hd1 hd2 =>
        simple_child_unique hn hbal (mem_sdiff.mp (mem_filter.mp hq).1).1 (mem_filter.mp hq).2
          hp1 hp1_1 hp2 hp2_1 hd1 hd2)
    have hU_part : U = U.filter (fun q => 2 ≤ n.factorization q) ∪
        U.filter (fun q => n.factorization q = 1) := by
      ext q
      simp only [mem_union, mem_filter]
      constructor
      · intro hq
        have hqpf : q ∈ n.primeFactors := (mem_erase.mp (mem_sdiff.mp hq).1).2
        have hpos : 1 ≤ n.factorization q := by
          have := (Nat.support_factorization n) ▸ hqpf
          have := Finsupp.mem_support_iff.mp this
          omega
        by_cases h1eq : n.factorization q = 1
        · exact Or.inr ⟨hq, h1eq⟩
        · exact Or.inl ⟨hq, by omega⟩
      · rintro (⟨hq, _⟩ | ⟨hq, _⟩) <;> exact hq
    have hU_disj : Disjoint (U.filter (fun q => 2 ≤ n.factorization q))
        (U.filter (fun q => n.factorization q = 1)) := by
      rw [disjoint_filter]
      intro q _ hge2 heq1
      omega
    have hU_card : U.card = (U.filter (fun q => 2 ≤ n.factorization q)).card +
        (U.filter (fun q => n.factorization q = 1)).card := by
      conv_lhs => rw [hU_part]
      exact card_union_of_disjoint hU_disj
    dsimp only [U] at hU_card
    omega

end OMA.R_Erdos1052_erdos_1052_R3_H2_R3_H3_R2_H4_R1_H2_R1
