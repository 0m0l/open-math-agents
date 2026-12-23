import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H1_R1_H1_R1_H1_R1
import Mathlib

/-!
The valuation identities below adapt the arithmetic in the merged reduction
Erdos1052.erdos_1052.R2.H2.R1.H3.R3.H2.R2.H2.R1 from @proxical (#68008)
to the odd primitive-root branch.
-/

namespace FixedCoreOddLedger

open Finset

theorem seed_valuation (a : ℕ) (ha : Odd a) :
    (2 ^ a + 1).factorization 3 = 1 + a.factorization 3 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have h := padicValNat.pow_add_pow (p := 3) (x := 2) (y := 1)
    (by decide : Odd (3 : ℕ)) (by decide : 3 ∣ 2 + 1) (by decide : ¬ 3 ∣ 2) ha
  simpa only [one_pow, ← Nat.factorization_def _ Nat.prime_three,
    show 2 + 1 = (3 : ℕ) by decide, Nat.Prime.factorization_self Nat.prime_three] using h

theorem odd_balance {c a σ : ℕ} {S : Finset ℕ} (ha : Odd a) (hc : c ≠ 0)
    (hσ : σ ≠ 0) (hprime : ∀ q ∈ S, q.Prime)
    (heq : ((2 ^ a + 1) * σ) * (∏ q ∈ S, (1 + q)) =
      2 * (2 ^ a * c) * ∏ q ∈ S, q) :
    1 + a.factorization 3 + σ.factorization 3 +
      (∑ q ∈ S, (1 + q).factorization 3) = c.factorization 3 + if 3 ∈ S then 1 else 0 := by
  have htwo : (2 : ℕ) ≠ 0 := by decide
  have hpow : (2 : ℕ) ^ a ≠ 0 := pow_ne_zero _ htwo
  have hseed : (2 : ℕ) ^ a + 1 ≠ 0 := Nat.succ_ne_zero _
  have hprod : (∏ q ∈ S, (1 + q)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun q _ => by omega)
  have hprod' : (∏ q ∈ S, q) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun q hq => (hprime q hq).ne_zero)
  have hf2 : (2 : ℕ).factorization 3 = 0 := Nat.factorization_eq_zero_of_not_dvd (by decide)
  have hfa : ((2 : ℕ) ^ a).factorization 3 = 0 := by simp [Nat.factorization_pow, hf2]
  have hp : (∏ q ∈ S, q).factorization 3 = if 3 ∈ S then 1 else 0 := by
    rw [Nat.factorization_prod_apply (fun q hq => (hprime q hq).ne_zero)]
    have hh : ∀ q ∈ S, q.factorization 3 = if q = 3 then 1 else 0 := by
      intro q hq
      by_cases same : q = 3
      · simp [same, Nat.Prime.factorization_self Nat.prime_three]
      · simp [same, (hprime q hq).factorization]
    rw [Finset.sum_congr rfl hh]
    simp
  have h := congrArg (fun n : ℕ => n.factorization 3) heq
  simpa only [Nat.factorization_mul (mul_ne_zero hseed hσ) hprod,
    Nat.factorization_mul hseed hσ,
    Nat.factorization_mul (mul_ne_zero htwo (mul_ne_zero hpow hc)) hprod',
    Nat.factorization_mul htwo (mul_ne_zero hpow hc),
    Nat.factorization_mul hpow hc, Finsupp.add_apply, hf2, hfa, zero_add, hp,
    Nat.factorization_prod_apply (fun q (_ : q ∈ S) => by omega : ∀ q ∈ S, 1 + q ≠ 0),
    seed_valuation a ha] using h

theorem bad_residue_count_le (S : Finset ℕ) :
    (S.filter (fun p => p % 3 = 2)).card ≤ ∑ q ∈ S, (1 + q).factorization 3 := by
  rw [Finset.card_filter]
  apply Finset.sum_le_sum
  intro q hq
  split_ifs with h
  · exact (Nat.prime_three.dvd_iff_one_le_factorization (by omega)).mp (by omega)
  · exact Nat.zero_le _

theorem odd_budget {a c σ : ℕ} {S : Finset ℕ} (ha : Odd a) (hc : c ≠ 0)
    (hσ : σ ≠ 0) (hS : ∀ q ∈ S, q.Prime ∧ ¬ q ∣ 2 ^ a * c)
    (heq : ((2 ^ a + 1) * σ) * (∏ q ∈ S, (1 + q)) =
      2 * (2 ^ a * c) * ∏ q ∈ S, q) :
    1 + a.factorization 3 + σ.factorization 3 +
      (S.filter (fun p => p % 3 = 2)).card ≤ max 1 (c.factorization 3) := by
  have ledger := odd_balance ha hc hσ (fun q hq => (hS q hq).1) heq
  have count := bad_residue_count_le S
  by_cases present : 3 ∈ S
  · have outside : ¬ 3 ∣ c := fun hd => (hS 3 present).2 (hd.mul_left _)
    rw [Nat.factorization_eq_zero_of_not_dvd outside, if_pos present] at ledger
    exact (show _ ≤ 1 by omega).trans (le_max_left _ _)
  · rw [if_neg present, add_zero] at ledger
    exact (show _ ≤ c.factorization 3 by omega).trans (le_max_right _ _)

end FixedCoreOddLedger


/-!
The forcing of 17 from the five component is from note #424958,
extending the five-power calculation of @adammcarter. Here the odd
binary exponent spends one factor of three in addition to the two
spent by the forced simple prime 17.
-/

namespace FixedCoreOddShift

open Finset

theorem forced_simple_of_balance_dvd {a c σ p : ℕ} {S : Finset ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (hpc : ¬ p ∣ c)
    (hS : ∀ q ∈ S, q.Prime)
    (left : p ∣ ((2 ^ a + 1) * σ) * (∏ q ∈ S, (1 + q)))
    (heq : ((2 ^ a + 1) * σ) * (∏ q ∈ S, (1 + q)) =
      2 * (2 ^ a * c) * ∏ q ∈ S, q) :
    p ∈ S := by
  rw [heq] at left
  have notTwo : ¬ p ∣ 2 := fun hd =>
    hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd)
  have notPow : ¬ p ∣ 2 ^ a := fun hd => notTwo (hp.dvd_of_dvd_pow hd)
  have divides := (hp.dvd_mul.mp left).resolve_left (fun hd =>
    (hp.dvd_mul.mp hd).elim notTwo (fun hd' => (hp.dvd_mul.mp hd').elim notPow hpc))
  obtain ⟨q, hq, hd⟩ := (hp.prime.dvd_finsetProd_iff _).mp divides
  exact ((Nat.prime_dvd_prime_iff_eq hp (hS q hq)).mp hd).symm ▸ hq

theorem forced_simple_of_sigma_dvd {a c σ p : ℕ} {S : Finset ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (hpc : ¬ p ∣ c)
    (hσ : p ∣ σ) (hS : ∀ q ∈ S, q.Prime)
    (heq : ((2 ^ a + 1) * σ) * (∏ q ∈ S, (1 + q)) =
      2 * (2 ^ a * c) * ∏ q ∈ S, q) :
    p ∈ S :=
  forced_simple_of_balance_dvd hp hp2 hpc hS ((hσ.mul_left _).mul_right _) heq

theorem five_seed_divides_sigma {c d : ℕ} (hc : c ≠ 0)
    (hexp : c.factorization 5 % 16 = 8) (hd : d ∣ 5^8 + 1) :
    d ∣ ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q) := by
  have hm : 5 ∈ c.primeFactors := by
    refine Nat.mem_primeFactors.mpr ⟨by decide, ?_, hc⟩
    by_contra hnot
    have hz := Nat.factorization_eq_zero_of_not_dvd hnot
    omega
  apply hd.trans
  apply dvd_trans _ (Finset.dvd_prod_of_mem (fun q : ℕ => 1 + q^c.factorization q) hm)
  let i := c.factorization 5 / 16
  have expEq : c.factorization 5 = 8 * (2*i+1) := by dsimp [i]; omega
  have ho : Odd (2*i+1) := ⟨i,rfl⟩
  rw [expEq, pow_mul]
  simpa only [one_pow, add_comm] using ho.nat_add_dvd_pow_add_pow (5^8) 1

private theorem three_core_of_positive_shift_cost {a c σ cost : ℕ} {S : Finset ℕ}
    (ha : Odd a) (hc : c ≠ 0) (hσ : σ ≠ 0) (costPos : 0 < cost)
    (hS : ∀ q ∈ S, q.Prime ∧ ¬ q ∣ 2 ^ a * c)
    (heq : ((2 ^ a + 1) * σ) * (∏ q ∈ S, (1 + q)) =
      2 * (2 ^ a * c) * ∏ q ∈ S, q)
    (used : cost ≤ ∑ q ∈ S, (1 + q).factorization 3) :
    1 + cost ≤ c.factorization 3 := by
  have ledger := FixedCoreOddLedger.odd_balance ha hc hσ (fun q hq => (hS q hq).1) heq
  by_cases h3S : 3 ∈ S
  · have h3c : ¬ 3 ∣ c := fun hd => (hS 3 h3S).2 (hd.mul_left _)
    rw [Nat.factorization_eq_zero_of_not_dvd h3c, if_pos h3S] at ledger
    omega
  · rw [if_neg h3S] at ledger
    omega

theorem three_core_of_five_exponent {a c : ℕ} {S : Finset ℕ}
    (ha : Odd a) (hc : c ≠ 0) (outside : ¬ 17 ∣ c)
    (hexp : c.factorization 5 % 16 = 8)
    (hS : ∀ q ∈ S, q.Prime ∧ ¬ q ∣ 2 ^ a * c)
    (heq : ((2 ^ a + 1) * (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q))) *
      (∏ q ∈ S, (1 + q)) = 2 * (2 ^ a * c) * ∏ q ∈ S, q) :
    3 ≤ c.factorization 3 := by
  let σ := ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)
  change ((2 ^ a + 1) * σ) * (∏ q ∈ S, (1 + q)) = 2 * (2 ^ a * c) * ∏ q ∈ S, q at heq
  have hs : σ ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun q _ => by omega)
  have hprime : ∀ q ∈ S, q.Prime := fun q hq => (hS q hq).1
  have h17S : 17 ∈ S := forced_simple_of_sigma_dvd (by decide) (by decide) outside
    (five_seed_divides_sigma hc hexp (by decide)) hprime heq
  have h17v : 2 ≤ (1 + (17 : ℕ)).factorization 3 :=
    (Nat.prime_three.pow_dvd_iff_le_factorization (by decide)).mp (by decide)
  have hsum := Finset.single_le_sum
    (f := fun q : ℕ => (1 + q).factorization 3) (fun q _ => Nat.zero_le _) h17S
  exact three_core_of_positive_shift_cost ha hc hs (by decide) hS heq (h17v.trans hsum)

/-- The companion factor 11489 forces 383, so the three distinct shifts
`18`, `11490`, and `384` spend at least four factors of three. -/
theorem five_core_of_five_chain {a c : ℕ} {S : Finset ℕ}
    (ha : Odd a) (hc : c ≠ 0) (outside17 : ¬ 17 ∣ c)
    (outside11489 : ¬ 11489 ∣ c) (outside383 : ¬ 383 ∣ c)
    (hexp : c.factorization 5 % 16 = 8)
    (hS : ∀ q ∈ S, q.Prime ∧ ¬ q ∣ 2 ^ a * c)
    (heq : ((2 ^ a + 1) * (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q))) *
      (∏ q ∈ S, (1 + q)) = 2 * (2 ^ a * c) * ∏ q ∈ S, q) :
    5 ≤ c.factorization 3 := by
  let σ := ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)
  change ((2 ^ a + 1) * σ) * (∏ q ∈ S, (1 + q)) = 2 * (2 ^ a * c) * ∏ q ∈ S, q at heq
  have hs : σ ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun q _ => by omega)
  have hprime : ∀ q ∈ S, q.Prime := fun q hq => (hS q hq).1
  have h17 : 17 ∈ S := forced_simple_of_sigma_dvd (by decide) (by decide) outside17
    (five_seed_divides_sigma hc hexp (by decide)) hprime heq
  have h11489 : 11489 ∈ S := forced_simple_of_sigma_dvd (by norm_num1) (by decide)
    outside11489 (five_seed_divides_sigma hc hexp (by decide)) hprime heq
  have hd : 383 ∣ ∏ q ∈ S, (1 + q) :=
    (show 383 ∣ 1 + 11489 by decide).trans (Finset.dvd_prod_of_mem (fun q : ℕ => 1 + q) h11489)
  have h383 : 383 ∈ S := forced_simple_of_balance_dvd (by norm_num1) (by decide)
    outside383 hprime (hd.mul_left _) heq
  have subset : ({17, 11489, 383} : Finset ℕ) ⊆ S := by
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
    exact ⟨h17, h11489, h383⟩
  have hsum := Finset.sum_le_sum_of_subset_of_nonneg
    (f := fun q : ℕ => (1 + q).factorization 3) subset (fun q _ _ => Nat.zero_le _)
  have h17v : 2 ≤ (1 + (17 : ℕ)).factorization 3 :=
    (Nat.prime_three.pow_dvd_iff_le_factorization (by decide)).mp (by decide)
  have h11489v : 1 ≤ (1 + (11489 : ℕ)).factorization 3 :=
    (Nat.prime_three.dvd_iff_one_le_factorization (by decide)).mp (by decide)
  have h383v : 1 ≤ (1 + (383 : ℕ)).factorization 3 :=
    (Nat.prime_three.dvd_iff_one_le_factorization (by decide)).mp (by decide)
  simp only [Finset.sum_insert (show 17 ∉ ({11489, 383} : Finset ℕ) by decide),
    Finset.sum_insert (show 11489 ∉ ({383} : Finset ℕ) by decide), Finset.sum_singleton] at hsum
  exact three_core_of_positive_shift_cost ha hc hs (by decide) hS heq (show 4 ≤ _ by omega)

end FixedCoreOddShift

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H1_R1_H1_R1_H1_R1_H3_R1

/-- Without 3 in the core, the binary factor exhausts its whole valuation budget.
Only odd exponents free of 3 and simple primes congruent to 1 modulo 3, apart from 3 itself, remain. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    2 ≤ c.primeFactors.card → 225 ≤ c → ¬ 3 ∣ c →
    ∃ M : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let σ := ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)
      let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
      let T := S.filter (fun p => p ∣ 2 ^ a + 1 ∧ orderOf (2 : ZMod p) = 2 * a ∧
        2 * a ∣ p - 1 ∧ 2 * a + 1 ≤ p)
      5 ≤ a → Odd a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p →
      S.card + ∑ q ∈ c.primeFactors, (1 + q ^ c.factorization q).factorization 2 ≤ a + 1 →
      3 ∈ S → a.factorization 3 = 0 → σ.factorization 3 = 0 →
      (¬ 17 ∣ c → c.factorization 5 % 16 ≠ 8) →
      (∀ p ∈ S, p ≠ 3 → p % 3 = 1) →
      (∏ p ∈ T, p) ∣ 2 ^ a + 1 →
      3 ∉ T → 3 * (2 * a + 1) ^ T.card ≤ 2 ^ a + 1 →
      T.card ≤ M

/-- With 3 in the core, the 3-adic budget controls the exceptional residue class.
The remaining uniform bound concerns only the primitive primes congruent to 1 modulo 3. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    2 ≤ c.primeFactors.card → 225 ≤ c → 3 ∣ c →
    ∃ M : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let σ := ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)
      let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
      let T := S.filter (fun p => p ∣ 2 ^ a + 1 ∧ orderOf (2 : ZMod p) = 2 * a ∧
        2 * a ∣ p - 1 ∧ 2 * a + 1 ≤ p)
      5 ≤ a → Odd a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p →
      S.card + ∑ q ∈ c.primeFactors, (1 + q ^ c.factorization q).factorization 2 ≤ a + 1 →
      1 + a.factorization 3 + σ.factorization 3 ≤ c.factorization 3 →
      (¬ 17 ∣ c → c.factorization 5 % 16 = 8 → 3 ≤ c.factorization 3) →
      (¬ 17 ∣ c → ¬ 11489 ∣ c → ¬ 383 ∣ c → c.factorization 5 % 16 = 8 → 5 ≤ c.factorization 3) →
      (∏ p ∈ T, p) ∣ 2 ^ a + 1 →
      3 ∉ T → 3 * (2 * a + 1) ^ T.card ≤ 2 ^ a + 1 →
      (T.filter (fun p => p % 3 = 1)).card ≤ M

private theorem prime_residue_three {p : ℕ} (hp : p.Prime) (hne : p ≠ 3) :
    p % 3 = 1 ∨ p % 3 = 2 := by
  have hzero : p % 3 ≠ 0 := by
    intro hm
    exact hne ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp
      (Nat.dvd_of_mod_eq_zero hm)).symm
  omega

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H1_R1_H1_R1_H1_R1.H3 := by
  intro hfree hcore c hc hpower hcard hlarge
  classical
  by_cases h3c : 3 ∣ c
  · obtain ⟨M, hM⟩ := hcore c hc hpower hcard hlarge h3c
    refine ⟨M + c.factorization 3, ?_⟩
    intro a S
    dsimp only
    intro ha haodd hS4 hSsub hS heq htwo _ hprod hnot3 hpow
    let σ := ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)
    have hσ : σ ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun q _ => by omega)
    have hu := OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H1_R1.u_eq_mul_sigmaStar hc ha
    dsimp only at hu
    have balance : ((2 ^ a + 1) * σ) * (∏ p ∈ S, (1 + p)) =
        2 * (2 ^ a * c) * ∏ p ∈ S, p := by
      rw [hu] at heq
      simpa only [σ, Nat.add_comm (2 ^ a) 1] using heq
    have budget := FixedCoreOddLedger.odd_budget haodd hc.pos.ne' hσ hS balance
    have hpositive : 1 ≤ c.factorization 3 :=
      Nat.succ_le_of_lt (Nat.prime_three.factorization_pos_of_dvd hc.pos.ne' h3c)
    rw [max_eq_right hpositive] at budget
    dsimp [σ] at budget
    have fiveRule : ¬ 17 ∣ c → c.factorization 5 % 16 = 8 → 3 ≤ c.factorization 3 :=
      fun h17 h5 => FixedCoreOddShift.three_core_of_five_exponent haodd hc.pos.ne' h17 h5 hS balance
    have chainRule : ¬ 17 ∣ c → ¬ 11489 ∣ c → ¬ 383 ∣ c →
        c.factorization 5 % 16 = 8 → 5 ≤ c.factorization 3 :=
      fun h17 h11489 h383 h5 =>
        FixedCoreOddShift.five_core_of_five_chain haodd hc.pos.ne' h17 h11489 h383 h5 hS balance
    have hres := hM a S ha haodd hS4 hSsub hS heq htwo (by omega) fiveRule chainRule hprod hnot3 hpow
    let T := S.filter (fun p => p ∣ 2 ^ a + 1 ∧ orderOf (2 : ZMod p) = 2 * a ∧
      2 * a ∣ p - 1 ∧ 2 * a + 1 ≤ p)
    let G := T.filter (fun p => p % 3 = 1)
    let B := S.filter (fun p => p % 3 = 2)
    have cover : T ⊆ G ∪ B := by
      intro p hp
      have hs : p ∈ S := Finset.filter_subset _ _ hp
      obtain good | bad := prime_residue_three (hS p hs).1 (fun h => hnot3 (h ▸ hp))
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, good⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hs, bad⟩)
    have total : T.card ≤ G.card + B.card :=
      (Finset.card_le_card cover).trans (Finset.card_union_le _ _)
    have goodBound : G.card ≤ M := hres
    have badBound : B.card ≤ c.factorization 3 := by
      dsimp [B]
      omega
    exact total.trans (Nat.add_le_add goodBound badBound)
  · obtain ⟨M, hM⟩ := hfree c hc hpower hcard hlarge h3c
    refine ⟨M, ?_⟩
    intro a S
    dsimp only
    intro ha haodd hS4 hSsub hS heq htwo h3or hprod hnot3 hpow
    let σ := ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)
    have hσ : σ ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun q _ => by omega)
    have hu := OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H1_R1.u_eq_mul_sigmaStar hc ha
    dsimp only at hu
    have balance : ((2 ^ a + 1) * σ) * (∏ p ∈ S, (1 + p)) =
        2 * (2 ^ a * c) * ∏ p ∈ S, p := by
      rw [hu] at heq
      simpa only [σ, Nat.add_comm (2 ^ a) 1] using heq
    have budget := FixedCoreOddLedger.odd_budget haodd hc.pos.ne' hσ hS balance
    rw [Nat.factorization_eq_zero_of_not_dvd h3c, max_eq_left (Nat.zero_le 1)] at budget
    dsimp [σ] at budget
    have none : (S.filter (fun p => p % 3 = 2)).card = 0 := by omega
    have residues : ∀ p ∈ S, p ≠ 3 → p % 3 = 1 := by
      intro p hp hne
      rcases prime_residue_three (hS p hp).1 hne with good | bad
      · exact good
      have hp' : p ∈ S.filter (fun q => q % 3 = 2) := Finset.mem_filter.mpr ⟨hp, bad⟩
      rw [Finset.card_eq_zero.mp none] at hp'
      exact (Finset.notMem_empty p hp').elim
    have fiveRule : ¬ 17 ∣ c → c.factorization 5 % 16 ≠ 8 := by
      intro h17 h5
      have enough := FixedCoreOddShift.three_core_of_five_exponent haodd hc.pos.ne' h17 h5 hS balance
      rw [Nat.factorization_eq_zero_of_not_dvd h3c] at enough
      omega
    exact hM a S ha haodd hS4 hSsub hS heq htwo (h3or.resolve_left h3c)
      (by omega) (by omega) fiveRule residues hprod hnot3 hpow

end OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H1_R1_H1_R1_H1_R1_H3_R1
