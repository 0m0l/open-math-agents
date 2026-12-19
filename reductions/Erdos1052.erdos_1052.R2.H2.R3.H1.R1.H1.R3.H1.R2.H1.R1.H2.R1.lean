import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R3_H1_R2_H1_R1
import Mathlib.Tactic

/-!
# Unconditional core-absorber elimination and prime-quarter vs higher-quotient split (`Erdos1052.erdos_1052.R2.H2.R3.H1.R1.H1.R3.H1.R2.H1.R1.H2.R1`)

We reduce `OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R3_H1_R2_H1_R1.H2` into two pure
simple-chain hypotheses `H1` and `H2` by proving unconditionally inside `main`:

1. **Unconditional elimination of all core-divisor witnesses `d ∣ c`**:
   For each `d ∈ c.primeFactors`, `Q_d = S.filter (fun q => d ∣ 1 + q)` satisfies
   `d ^ Q_d.card ∣ ∏_{q ∈ Q_d} (1 + q) ∣ c * (2 ^ (a + 1) * ∏_{s ∈ S} s)` with `d` coprime to
   `2 ^ (a + 1) * ∏_{s ∈ S} s`, forcing `d ^ Q_d.card ∣ c` and capping all `d ∣ c` witnesses by
   `∑ d ∈ c.primeFactors, c.factorization d`.
2. **Mod-6 propagation (`q % 6 = 1`) and prime-half (`1 + q = 2 * d`, `d % 6 = 1`) vs `4 * d ≤ 1 + q` split**:
   Since `p % 12 = 1` and `q = (1 + p) / 2`, we have `q % 6 = 1` and `2 * d ∣ 1 + q` for every odd
   prime `d ∈ S` dividing `1 + q`:
   - `H1` (`1 + q = 2 * d`): `d = (1 + q) / 2 ∈ S` is a second consecutive prime half with `d % 6 = 1`.
   - `H2` (`1 + q ≠ 2 * d`): `2 * d ∣ 1 + q` with quotient `≥ 2`, forcing `4 * d ≤ 1 + q`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R3_H1_R2_H1_R1_H2_R1

open Finset
open scoped Classical

lemma half_inj {p1 p2 : ℕ} (h1 : Odd p1) (h2 : Odd p2)
    (heq : (1 + p1) / 2 = (1 + p2) / 2) : p1 = p2 := by
  obtain ⟨k1, rfl⟩ := h1
  obtain ⟨k2, rfl⟩ := h2
  omega

lemma core_prime_absorber_cap {c a d : ℕ} {S : Finset ℕ}
    (hcodd : Odd c) (hd_pf : d ∈ c.primeFactors)
    (hSpr : ∀ s ∈ S, s.Prime ∧ ¬ s ∣ 2 ^ a * c)
    (hbal : (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)) *
      (∏ s ∈ S, (1 + s)) = (2 * (2 ^ a * c)) * (∏ s ∈ S, s)) :
    (S.filter (fun p => (1 + p) / 2 ∈ S ∧ d ∣ 1 + (1 + p) / 2)).card ≤ c.factorization d := by
  have hc_pos : 0 < c := hcodd.pos
  have hdp : d.Prime := Nat.prime_of_mem_primeFactors hd_pf
  have hdc : d ∣ c := Nat.dvd_of_mem_primeFactors hd_pf
  have hd_ne2 : d ≠ 2 := by
    rintro rfl
    obtain ⟨k, hk⟩ := hcodd
    have : 2 ∣ 2 * k + 1 := hk ▸ hdc
    omega
  let F := S.filter (fun p => (1 + p) / 2 ∈ S ∧ d ∣ 1 + (1 + p) / 2)
  let Q := S.filter (fun q => d ∣ 1 + q)
  have hinj_map : ∀ p ∈ F, (1 + p) / 2 ∈ Q := by
    intro p hp
    obtain ⟨_, hqS, hdq⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨hqS, hdq⟩
  have hinj : Set.InjOn (fun p => (1 + p) / 2) F := by
    intro p1 hp1 p2 hp2 heq
    have hp1_odd : Odd p1 := by
      have hp1S : p1 ∈ S := (mem_filter.mp hp1).1
      refine (hSpr p1 hp1S).1.odd_of_ne_two (fun h2 => ?_)
      have hq1S : (1 + p1) / 2 ∈ S := (mem_filter.mp hp1).2.1
      rw [h2] at hq1S
      exact Nat.not_prime_one (hSpr 1 hq1S).1
    have hp2_odd : Odd p2 := by
      have hp2S : p2 ∈ S := (mem_filter.mp hp2).1
      refine (hSpr p2 hp2S).1.odd_of_ne_two (fun h2 => ?_)
      have hq2S : (1 + p2) / 2 ∈ S := (mem_filter.mp hp2).2.1
      rw [h2] at hq2S
      exact Nat.not_prime_one (hSpr 1 hq2S).1
    exact half_inj hp1_odd hp2_odd heq
  have hcard_FQ : F.card ≤ Q.card := card_le_card_of_injOn _ hinj_map hinj
  have hd_pow_Q : d ^ Q.card ∣ ∏ q ∈ Q, (1 + q) := by
    have hprod := prod_dvd_prod_of_dvd (s := Q) (fun _ => d) (fun q => 1 + q)
      (fun q hq => (mem_filter.mp hq).2)
    rwa [prod_const] at hprod
  have hd_pow_rhs : d ^ Q.card ∣ c * (2 ^ (a + 1) * ∏ s ∈ S, s) := by
    have hmul_eq : (2 * (2 ^ a * c)) * (∏ s ∈ S, s) = c * (2 ^ (a + 1) * ∏ s ∈ S, s) := by
      rw [pow_succ]
      ring
    rw [← hmul_eq, ← hbal]
    exact (hd_pow_Q.trans (prod_dvd_prod_of_subset _ _ _ (filter_subset _ S))).trans
      (dvd_mul_left _ _)
  have hcop_2 : Nat.Coprime d (2 ^ (a + 1)) :=
    ((Nat.coprime_primes hdp Nat.prime_two).mpr hd_ne2).pow_right (a + 1)
  have hcop_S : Nat.Coprime d (∏ s ∈ S, s) := by
    apply Nat.Coprime.prod_right
    intro s hs
    have hds_ne : d ≠ s := by
      rintro rfl
      exact (hSpr d hs).2 (dvd_mul_of_dvd_right hdc (2 ^ a))
    exact (Nat.coprime_primes hdp (hSpr s hs).1).mpr hds_ne
  have hcop_all : Nat.Coprime (d ^ Q.card) (2 ^ (a + 1) * ∏ s ∈ S, s) :=
    (hcop_2.mul_right hcop_S).pow_left Q.card
  have hd_pow_c : d ^ Q.card ∣ c := hcop_all.dvd_of_dvd_mul_right hd_pow_rhs
  have hQ_le : Q.card ≤ c.factorization d :=
    (hdp.pow_dvd_iff_le_factorization hc_pos.ne').mp hd_pow_c
  exact hcard_FQ.trans hQ_le

/-- Double prime-half simple chain (`p ∈ S → q = (1 + p) / 2 ∈ S → d = (1 + q) / 2 ∈ S` with
`q % 6 = 1`, `d % 6 = 1`, and `1 + q = 2 * d`). -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ m K : ℕ, 0 < m ∧ ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → Even a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      (S.filter (fun p => let q := (1 + p) / 2
        (p ∣ 2 ^ a + 1 ∧ p % 12 = 1 ∧ m * 2 ^ (Nat.clog 2 p) < (m + 1) * p ∧
          ((1 + p).primeFactorsList.map (Nat.clog 2)).sum = Nat.clog 2 p ∧ ((1 + p) / 2).Prime) ∧
        q ∈ S ∧ q % 6 = 1 ∧ ((1 + q).primeFactorsList.map (Nat.clog 2)).sum = Nat.clog 2 q ∧
        ∃ d ∈ S, d.Prime ∧ d % 6 = 1 ∧ 1 + q = 2 * d)).card ≤ K

/-- Higher-quotient simple chain (`p ∈ S → q = (1 + p) / 2 ∈ S → d ∈ S` with `q % 6 = 1`, `d ∣ 1 + q`,
`2 * d ∣ 1 + q`, and `4 * d ≤ 1 + q`). -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ m K : ℕ, 0 < m ∧ ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → Even a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      (S.filter (fun p => let q := (1 + p) / 2
        (p ∣ 2 ^ a + 1 ∧ p % 12 = 1 ∧ m * 2 ^ (Nat.clog 2 p) < (m + 1) * p ∧
          ((1 + p).primeFactorsList.map (Nat.clog 2)).sum = Nat.clog 2 p ∧ ((1 + p) / 2).Prime) ∧
        q ∈ S ∧ q % 6 = 1 ∧ ((1 + q).primeFactorsList.map (Nat.clog 2)).sum = Nat.clog 2 q ∧
        ∃ d ∈ S, d.Prime ∧ d ≠ 2 ∧ 2 * d ∣ 1 + q ∧ 4 * d ≤ 1 + q)).card ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R3_H1_R2_H1_R1.H2 := by
  intro h1 h2 c hcodd hpow
  obtain ⟨m1, K1, hm1, hK1⟩ := h1 c hcodd hpow
  obtain ⟨m2, K2, hm2, hK2⟩ := h2 c hcodd hpow
  let m := max m1 m2
  refine ⟨m, (K1 + K2) + ∑ d ∈ c.primeFactors, c.factorization d, lt_of_lt_of_le hm1 (le_max_left m1 m2),
    fun a S ha5 ha_ev hScard hSsub hSpr hbal => ?_⟩
  have hb1 := hK1 a S ha5 ha_ev hScard hSsub hSpr hbal
  have hb2 := hK2 a S ha5 ha_ev hScard hSsub hSpr hbal
  let F1 := S.filter (fun p => let q := (1 + p) / 2
    (p ∣ 2 ^ a + 1 ∧ p % 12 = 1 ∧ m1 * 2 ^ (Nat.clog 2 p) < (m1 + 1) * p ∧
      ((1 + p).primeFactorsList.map (Nat.clog 2)).sum = Nat.clog 2 p ∧ ((1 + p) / 2).Prime) ∧
    q ∈ S ∧ q % 6 = 1 ∧ ((1 + q).primeFactorsList.map (Nat.clog 2)).sum = Nat.clog 2 q ∧
    ∃ d ∈ S, d.Prime ∧ d % 6 = 1 ∧ 1 + q = 2 * d)
  let F2 := S.filter (fun p => let q := (1 + p) / 2
    (p ∣ 2 ^ a + 1 ∧ p % 12 = 1 ∧ m2 * 2 ^ (Nat.clog 2 p) < (m2 + 1) * p ∧
      ((1 + p).primeFactorsList.map (Nat.clog 2)).sum = Nat.clog 2 p ∧ ((1 + p) / 2).Prime) ∧
    q ∈ S ∧ q % 6 = 1 ∧ ((1 + q).primeFactorsList.map (Nat.clog 2)).sum = Nat.clog 2 q ∧
    ∃ d ∈ S, d.Prime ∧ d ≠ 2 ∧ 2 * d ∣ 1 + q ∧ 4 * d ≤ 1 + q)
  let FC := c.primeFactors.biUnion (fun d =>
    S.filter (fun p => (1 + p) / 2 ∈ S ∧ d ∣ 1 + (1 + p) / 2))
  have hsub : S.filter (fun p => let q := (1 + p) / 2
      (p ∣ 2 ^ a + 1 ∧ p % 12 = 1 ∧ m * 2 ^ (Nat.clog 2 p) < (m + 1) * p ∧
        ((1 + p).primeFactorsList.map (Nat.clog 2)).sum = Nat.clog 2 p ∧ ((1 + p) / 2).Prime) ∧
      q ∈ S ∧ ((1 + q).primeFactorsList.map (Nat.clog 2)).sum = Nat.clog 2 q ∧
      ∃ d : ℕ, d.Prime ∧ d ≠ 2 ∧ d ∣ 1 + q ∧ (d ∣ c ∨ d ∈ S)) ⊆ (F1 ∪ F2) ∪ FC := by
    intro p hp
    obtain ⟨hpS, ⟨hp_seed, hp12, hm_ineq, hsum_p, hq_prime⟩, hqS, hsum_q,
      ⟨d, hdp, hd2, hdq, hdc_or_S⟩⟩ := mem_filter.mp hp
    have hp_ge2 : 2 ≤ p := (hSpr p hpS).1.two_le
    let q := (1 + p) / 2
    have hq_mod6 : q % 6 = 1 := by dsimp [q]; omega
    have hp_lt_pow : p < 2 ^ (Nat.clog 2 p) ∨ p = 2 ^ (Nat.clog 2 p) := by
      have hle : p ≤ 2 ^ (Nat.clog 2 p) := Nat.le_pow_clog (by decide) p
      omega
    have hm_mono : ∀ m0 ≤ m, m0 * 2 ^ (Nat.clog 2 p) < (m0 + 1) * p := by
      intro m0 hm0
      have hdiff : p < 2 ^ (Nat.clog 2 p) := by
        rcases hp_lt_pow with hlt | heq
        · exact hlt
        · exfalso
          have h2 : 2 ≤ Nat.clog 2 p := by
            by_contra hlt2
            have hpow_le2 : 2 ^ (Nat.clog 2 p) ≤ 2 := by
              interval_cases Nat.clog 2 p <;> norm_num
            omega
          have h4 : 4 ∣ p := by
            rw [heq]
            exact Nat.pow_dvd_pow 2 h2
          omega
      nlinarith
    rcases hdc_or_S with hdc | hdS
    · refine mem_union_right (F1 ∪ F2) (mem_biUnion.mpr ⟨d, ?_, mem_filter.mpr ⟨hpS, hqS, hdq⟩⟩)
      exact Nat.mem_primeFactors.mpr ⟨hdp, hdc, hcodd.pos.ne'⟩
    · have h2_dvd_1q : 2 ∣ 1 + q := by omega
      have hcop2d : Nat.Coprime 2 d := (Nat.coprime_primes Nat.prime_two hdp).mpr hd2.symm
      have h2d_dvd : 2 * d ∣ 1 + q := hcop2d.mul_dvd_of_dvd_of_dvd h2_dvd_1q hdq
      obtain ⟨t, ht⟩ := h2d_dvd
      have ht_pos : 0 < t := by
        by_contra ht0
        have : t = 0 := by omega
        rw [this, mul_zero] at ht
        omega
      by_cases ht1 : t = 1
      · rw [ht1, mul_one] at ht
        have hd_odd : d % 2 = 1 := Nat.odd_iff.mp (hdp.odd_of_ne_two hd2)
        have hd_mod6 : d % 6 = 1 := by omega
        exact mem_union_left FC (mem_union_left F2 (mem_filter.mpr
          ⟨hpS, ⟨hp_seed, hp12, hm_mono m1 (le_max_left m1 m2), hsum_p, hq_prime⟩,
            hqS, hq_mod6, hsum_q, ⟨d, hdS, hdp, hd_mod6, ht⟩⟩))
      · have ht2 : 2 ≤ t := by omega
        have h4d : 4 * d ≤ 1 + q := by nlinarith
        exact mem_union_left FC (mem_union_right F1 (mem_filter.mpr
          ⟨hpS, ⟨hp_seed, hp12, hm_mono m2 (le_max_right m1 m2), hsum_p, hq_prime⟩,
            hqS, hq_mod6, hsum_q, ⟨d, hdS, hdp, hd2, ⟨t, ht⟩, h4d⟩⟩))
  have hFC_card : FC.card ≤ ∑ d ∈ c.primeFactors, c.factorization d :=
    calc
      FC.card ≤ ∑ d ∈ c.primeFactors,
          (S.filter (fun p => (1 + p) / 2 ∈ S ∧ d ∣ 1 + (1 + p) / 2)).card := card_biUnion_le
      _ ≤ ∑ d ∈ c.primeFactors, c.factorization d :=
          sum_le_sum (fun d hd => core_prime_absorber_cap hcodd hd hSpr hbal)
  calc
    _ ≤ ((F1 ∪ F2) ∪ FC).card := card_le_card hsub
    _ ≤ (F1 ∪ F2).card + FC.card := card_union_le (F1 ∪ F2) FC
    _ ≤ (F1.card + F2.card) + FC.card := Nat.add_le_add_right (card_union_le F1 F2) FC.card
    _ ≤ (K1 + K2) + ∑ d ∈ c.primeFactors, c.factorization d :=
        Nat.add_le_add (Nat.add_le_add hb1 hb2) hFC_card

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R3_H1_R2_H1_R1_H2_R1
