import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R5_H2_R3_H1_R2
import Mathlib.NumberTheory.Multiplicity

/-! Split each incoming valuation into a Fermat-power term and an exponent term by lifting the exponent. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R5_H2_R3_H1_R2_H3_R1

def H1 : Prop :=
  ∀ q : ℕ, ∃ D : ℕ, ∀ n p c : ℕ, Erdos1052.IsUnitaryPerfect n →
    ¬ Squarefree (n / 2 ^ padicValNat 2 n) → p ∈ n.primeFactors → p ≠ 2 →
    (∀ q ∈ n.primeFactors, q ≠ 2 → p ≤ q) → n.factorization p = 1 → p + 1 = 2 ^ c →
    q ∈ n.primeFactors → q ≠ 2 → 2 ≤ n.factorization q →
      ∀ r ∈ n.primeFactors, q ∣ 1 + r ^ n.factorization r →
      (r ^ (q - 1) - 1).factorization q ≤ D

def H2 : Prop :=
  ∀ q : ℕ, ∃ D : ℕ, ∀ n p c : ℕ, Erdos1052.IsUnitaryPerfect n →
    ¬ Squarefree (n / 2 ^ padicValNat 2 n) → p ∈ n.primeFactors → p ≠ 2 →
    (∀ q ∈ n.primeFactors, q ≠ 2 → p ≤ q) → n.factorization p = 1 → p + 1 = 2 ^ c →
    q ∈ n.primeFactors → q ≠ 2 → 2 ≤ n.factorization q →
      ∀ r ∈ n.primeFactors, q ∣ 1 + r ^ n.factorization r →
      (n.factorization r).factorization q ≤ D

lemma valuation_bound {q r e : ℕ} (hq : q.Prime) (hodd : q ≠ 2)
    (hr : 1 < r) (he : e ≠ 0) (hd : q ∣ 1 + r ^ e) :
    (1 + r ^ e).factorization q ≤
      (r ^ (q - 1) - 1).factorization q + e.factorization q := by
  have : Fact q.Prime := ⟨hq⟩
  have hc : ¬ q ∣ r := by
    intro h
    have hp := dvd_trans h (dvd_pow_self r he)
    have := (Nat.dvd_add_iff_left hp).mpr hd
    exact hq.not_dvd_one this
  have hbase : 1 < r ^ (q - 1) :=
    Nat.one_lt_pow (by have := hq.two_le; omega) hr
  have hf : q ∣ r ^ (q - 1) - 1 := Nat.dvd_of_mod_eq_zero
    (Nat.pow_card_sub_one_sub_one_mod_card hq (hq.coprime_iff_not_dvd.mpr hc).symm)
  have lift := padicValNat.pow_sub_pow (p := q) (hq.odd_of_ne_two hodd)
    hbase hf (fun h => hc (hq.dvd_of_dvd_pow h)) he
  simp only [one_pow] at lift
  have hdiv : 1 + r ^ e ∣ (r ^ (q - 1)) ^ e - 1 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul]
    apply dvd_trans (b := (r ^ e) ^ 2 - 1)
    · refine ⟨r ^ e - 1, ?_⟩
      have hpos : 0 < r ^ e := pow_pos (by omega) _
      cases h : r ^ e with
      | zero => omega
      | succ a => simp only [Nat.succ_sub_one]; ring_nf <;> omega
    · exact Nat.pow_sub_one_dvd_pow_sub_one _ (hq.even_sub_one hodd).two_dvd
  have hv := (Nat.factorization_le_iff_dvd (by omega : 1 + r ^ e ≠ 0)
    (Nat.sub_ne_zero_of_lt (Nat.one_lt_pow he hbase))).mpr hdiv q
  simpa only [Nat.factorization_def _ hq, lift] using hv

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R5_H2_R3_H1_R2.H3 := by
  intro hbase hexp q
  obtain ⟨A, hA⟩ := hbase q
  obtain ⟨B, hB⟩ := hexp q
  refine ⟨A + B, ?_⟩
  intro n p c hn hs hp hp2 hm he hc hq hq2 hqv r hr
  by_cases hd : q ∣ 1 + r ^ n.factorization r
  · have prime := Nat.prime_of_mem_primeFactors hr
    exact (valuation_bound (Nat.prime_of_mem_primeFactors hq) hq2 prime.one_lt
      (prime.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hr)).ne' hd).trans
      (Nat.add_le_add (hA n p c hn hs hp hp2 hm he hc hq hq2 hqv r hr hd)
        (hB n p c hn hs hp hp2 hm he hc hq hq2 hqv r hr hd))
  · simp [Nat.factorization_eq_zero_of_not_dvd hd]

end OMA.R_Erdos1052_erdos_1052_R1_H2_R5_H2_R3_H1_R2_H3_R1
