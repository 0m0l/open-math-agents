import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R2_H2_R1_H2_R1

-- Reduction Erdos1052.erdos_1052.R2.H2.R3.H1.R1.H1.R1.H1.R2.H2.R1.H2.R1.H2.R1 of step Erdos1052.erdos_1052.R2.H2.R3.H1.R1.H1.R1.H1.R2.H2.R1.H2.R1.H2
-- Credit: @ordinarybob

/-!
For a prime divisor p with p³ bounded by the first composite half, consider the odd
part of p + 1. The original balance equation forces this odd part to be squarefree
and puts all of its prime factors in S, away from the Fermat seed. If it is composite,
its least prime factor r satisfies r⁶ ≤ h and has a distinct sibling in S.

The balance, support and descent lemmas used here were proved in the earlier
reductions of Erdős problem 1052.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R2_H2_R1_H2_R1_H2_R1

open Finset
open scoped Classical
open OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1 (odd_balance_eq)
open OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R2 (half_support)
open OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R2_H2_R1 (chain_reach two_children)

private theorem count_cover {S : Finset ℕ} {P Q R : ℕ → Prop}
    [DecidablePred P] [DecidablePred Q] [DecidablePred R] {u v : ℕ}
    (hQ : (S.filter Q).card ≤ u) (hR : (S.filter R).card ≤ v)
    (split : ∀ q ∈ S, P q → Q q ∨ R q) : (S.filter P).card ≤ u + v := by
  apply (card_le_card (t := S.filter Q ∪ S.filter R) ?_).trans
    ((card_union_le ..).trans (Nat.add_le_add hQ hR))
  intro q h
  obtain ⟨hq, hP⟩ := mem_filter.mp h
  rcases split q hq hP with h | h
  · exact mem_union_left _ (mem_filter.mpr ⟨hq, h⟩)
  · exact mem_union_right _ (mem_filter.mpr ⟨hq, h⟩)

/-- Bound the roots for which the small divisor has exactly one odd prime successor. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ M K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 1 ≤ a.factorization 2 → 4 ≤ S.card → S ⊆ Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      let reach := Relation.ReflTransGen (fun p q : ℕ => q ∈ S ∧ q < p ∧ q ∣ 1 + p)
      (S.filter fun q => q ∣ 2 ^ (2 ^ a.factorization 2) + 1 ∧
        ∃ m : ℕ, q = 2 ^ 29 * m + 1 ∧ max 29 (max c M) < m ∧ ∃ k < 28,
          let h := 2 ^ (k + 1) * m + 1
          (∀ j : ℕ, k < j → j ≤ 28 → 2 ^ (j + 1) * m + 1 ∈ S) ∧
          ¬ h.Prime ∧ Squarefree h ∧
          (∀ p ∈ h.primeFactors, max c M < p ∧ p ∈ S ∧ ¬ p ∣ 2 ^ a + 1) ∧
          3 ≤ h.primeFactors.card ∧
          (∀ v ∈ S, reach q v → ∀ r ∈ (ordCompl[2] (1 + v)).primeFactors, max 29 c < r) ∧
          h.primeFactors.card ≤ (S.filter fun l => reach q l ∧ ordCompl[2] (1 + l) = 1).card ∧
          (∀ v ∈ S, reach q v → ((1 + v).primeFactorsList.map (Nat.clog 2)).sum = Nat.clog 2 v) ∧
          (h.primeFactorsList.map (Nat.clog 2)).sum = k + 1 + Nat.clog 2 (m + 1) ∧
          (∀ g : ℕ, g ∣ h → 2 * 2 ^ (g.primeFactorsList.map (Nat.clog 2)).sum < 3 * g) ∧
          ∃ p ∈ h.primeFactors, p ^ 3 ≤ h ∧
            let t := ordCompl[2] (1 + p)
            t.Prime ∧ max 29 c < t ∧ t ∈ S ∧ ¬ t ∣ 2 ^ a + 1).card ≤ K

/-- Bound the roots with two distinct prime successors, one of sixth power at most h. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ M K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 1 ≤ a.factorization 2 → 4 ≤ S.card → S ⊆ Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      let reach := Relation.ReflTransGen (fun p q : ℕ => q ∈ S ∧ q < p ∧ q ∣ 1 + p)
      (S.filter fun q => q ∣ 2 ^ (2 ^ a.factorization 2) + 1 ∧
        ∃ m : ℕ, q = 2 ^ 29 * m + 1 ∧ max 29 (max c M) < m ∧ ∃ k < 28,
          let h := 2 ^ (k + 1) * m + 1
          (∀ j : ℕ, k < j → j ≤ 28 → 2 ^ (j + 1) * m + 1 ∈ S) ∧
          ¬ h.Prime ∧ Squarefree h ∧
          (∀ p ∈ h.primeFactors, max c M < p ∧ p ∈ S ∧ ¬ p ∣ 2 ^ a + 1) ∧
          3 ≤ h.primeFactors.card ∧
          (∀ v ∈ S, reach q v → ∀ r ∈ (ordCompl[2] (1 + v)).primeFactors, max 29 c < r) ∧
          h.primeFactors.card ≤ (S.filter fun l => reach q l ∧ ordCompl[2] (1 + l) = 1).card ∧
          (∀ v ∈ S, reach q v → ((1 + v).primeFactorsList.map (Nat.clog 2)).sum = Nat.clog 2 v) ∧
          (h.primeFactorsList.map (Nat.clog 2)).sum = k + 1 + Nat.clog 2 (m + 1) ∧
          (∀ g : ℕ, g ∣ h → 2 * 2 ^ (g.primeFactorsList.map (Nat.clog 2)).sum < 3 * g) ∧
          ∃ p ∈ h.primeFactors, p ^ 3 ≤ h ∧
            let t := ordCompl[2] (1 + p)
            Squarefree t ∧ ∃ r ∈ t.primeFactors, ∃ s ∈ t.primeFactors,
              r < s ∧ r ^ 6 ≤ h ∧ max 29 c < r ∧ r ∈ S ∧ s ∈ S ∧
              ¬ r ∣ 2 ^ a + 1 ∧ ¬ s ∣ 2 ^ a + 1).card ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R2_H2_R1_H2_R1.H2 := by
  classical
  intro one two c hc hpower
  obtain ⟨M₁, K₁, bound₁⟩ := one c hc hpower
  obtain ⟨M₂, K₂, bound₂⟩ := two c hc hpower
  refine ⟨max M₁ M₂, K₁ + K₂, ?_⟩
  intro a S
  dsimp only
  intro ha ha₂ hsize hbox hpr balance
  apply count_cover (bound₁ a S ha ha₂ hsize hbox hpr balance)
    (bound₂ a S ha ha₂ hsize hbox hpr balance)
  intro q hq qualifying
  obtain ⟨seed, m, hqeq, hm, k, hk, chain, comp, sf, parts, three, clean, leaves,
    weights, weightHalf, divisors, p, ph, cube, nonterminal⟩ := qualifying
  let h := 2 ^ (k + 1) * m + 1
  let v := 2 ^ (k + 2) * m + 1
  let t := ordCompl[2] (1 + p)
  have hmpos : 0 < m := by omega
  have hpS : p ∈ S := (parts p ph).2.1
  have pd : p ∣ h := Nat.dvd_of_mem_primeFactors ph
  have hpLe : p ≤ h := Nat.le_of_dvd (by dsimp [h]; positivity) pd
  have hgt : 1 < h := by dsimp [h]; have := Nat.mul_pos (pow_pos (by decide : 0 < 2) (k+1)) hmpos; omega
  have hv : 1 + v = h * 2 := by dsimp [v, h]; rw [pow_succ (2 : ℕ) (k + 1)]; ring
  let reach := Relation.ReflTransGen (fun x y : ℕ => y ∈ S ∧ y < x ∧ y ∣ 1 + x)
  have parentPath : reach q v := hqeq ▸ chain_reach hmpos hk chain
  have childPath : reach q p := parentPath.tail ⟨hpS, by omega, hv ▸ dvd_mul_of_dvd_left pd 2⟩
  have props (x : ℕ) (hx : x ∈ S) : x.Prime ∧ x ≠ 2 := by
    refine ⟨(hpr x hx).1, ?_⟩
    rintro rfl
    exact (hpr _ hx).2 (dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega : a ≠ 0)) c)
  have ledger := odd_balance_eq (by omega : 0 < a) hc props balance
  have sep : (2 ^ a + 1) * t ∣ c * ∏ x ∈ S, x := by
    rw [← ledger, mul_assoc]
    exact Nat.mul_dvd_mul_left _ ((dvd_prod_of_mem (fun x => ordCompl[2] (1+x)) hpS).trans
      (dvd_mul_left _ _))
  have htpos : 0 < t := Nat.ordCompl_pos 2 (by omega : 1 + p ≠ 0)
  have support := half_support hc.pos.ne' (Nat.succ_ne_zero _) htpos.ne'
    (fun x hx => (hpr x hx).1) sep
    (fun r hr => ⟨le_max_right 29 c, clean p hpS childPath r hr⟩)
  have lowered (N : ℕ) (hN : N ≤ max M₁ M₂) :
      max 29 (max c N) < m ∧
        ∀ s ∈ h.primeFactors, max c N < s ∧ s ∈ S ∧ ¬ s ∣ 2 ^ a + 1 :=
    ⟨(max_le_max_left 29 (max_le_max_left c hN)).trans_lt hm,
     fun s hs => ⟨(max_le_max_left c hN).trans_lt (parts s hs).1, (parts s hs).2⟩⟩
  by_cases ht : t.Prime
  · left
    obtain ⟨hm₁, parts₁⟩ := lowered M₁ (le_max_left ..)
    have selfMem : t ∈ t.primeFactors := Nat.mem_primeFactors.mpr ⟨ht, dvd_refl _, ht.ne_zero⟩
    exact ⟨seed, m, hqeq, hm₁, k, hk, chain, comp, sf, parts₁, three, clean, leaves,
      weights, weightHalf, divisors, p, ph, cube, ht, support.2 t selfMem⟩
  · right
    obtain ⟨hm₂, parts₂⟩ := lowered M₂ (le_max_right ..)
    have ht1 : 1 < t := by change t ≠ 1 at nonterminal; omega
    let r := t.minFac
    have hr : r ∈ t.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime ht1.ne', Nat.minFac_dvd _, htpos.ne'⟩
    obtain ⟨s, hs, hsr⟩ := exists_mem_ne (by have := two_children ht1 support.1 ht; omega :
      1 < t.primeFactors.card) r
    have hrs : r < s := lt_of_le_of_ne
      (Nat.minFac_le_of_dvd (Nat.prime_of_mem_primeFactors hs).two_le (Nat.dvd_of_mem_primeFactors hs))
      (Ne.symm hsr)
    have htLe : t ≤ p := by
      have hd := Nat.ordCompl_dvd (1 + p) 2
      have hle := Nat.le_of_dvd (by omega : 0 < 1 + p) hd
      have hnd := Nat.not_dvd_ordCompl Nat.prime_two (by omega : 1 + p ≠ 0)
      obtain ⟨z, hz⟩ := (props p hpS).1.odd_of_ne_two (props p hpS).2
      change ordCompl[2] (1 + p) ≤ p
      by_contra! large
      have eq : ordCompl[2] (1 + p) = 1 + p := by omega
      exact hnd (eq ▸ ⟨z + 1, by omega⟩)
    have h6 : r ^ 6 ≤ h := calc
      r ^ 6 = (r ^ 2) ^ 3 := by ring
      _ ≤ p ^ 3 := Nat.pow_le_pow_left ((Nat.minFac_sq_le_self htpos ht).trans htLe) 3
      _ ≤ h := cube
    exact ⟨seed, m, hqeq, hm₂, k, hk, chain, comp, sf, parts₂, three, clean, leaves,
      weights, weightHalf, divisors, p, ph, cube, support.1, r, hr, s, hs, hrs, h6,
      (support.2 r hr).1, (support.2 r hr).2.1, (support.2 s hs).2.1,
      (support.2 r hr).2.2, (support.2 s hs).2.2⟩

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R2_H2_R1_H2_R1_H2_R1
