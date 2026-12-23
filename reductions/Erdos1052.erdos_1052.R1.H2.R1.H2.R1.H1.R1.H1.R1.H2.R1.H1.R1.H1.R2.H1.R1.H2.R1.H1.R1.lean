import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H1_R1_H2_R1
import Mathlib.Algebra.BigOperators.Associated

/-!
# The unique source of 607 in the odd 126943 case

A modular sieve excludes twenty-seven prime divisors of the odd exponent of 126943.
The factor 607 occurs in its shifted power exactly when 101 divides the exponent.
In this case the shift also contributes 162611. That prime must be repeated, since
its simple shift would contribute 3², and it has even exponent because it is 2 modulo 3.
The joint admissibility bound gives `S.card ≤ 132`.

In the other case the unique source of the simple prime 607 is a different odd
component. Its prime is repeated or is at least 68378 and is -1 modulo 607.
-/

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R2.H1.R1.H2.R1.H1.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R2.H1.R1.H2.R1.H1
-- Credit: @neebs12

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H1_R1_H2_R1_H1_R1

open scoped BigOperators

private theorem mod_pow_period {b p m e : ℕ} (hp : 1 < p) (hperiod : b ^ m % p = 1) :
    b ^ e % p = b ^ (e % m) % p := by
  conv_lhs => rw [← Nat.div_add_mod e m, pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod, hperiod]
  simp [Nat.mod_eq_of_lt hp]

set_option maxRecDepth 16000 in
private theorem period_607_126943 : 126943 ^ 202 % 607 = 1 := by decide

set_option maxRecDepth 16000 in
private theorem mod_pow_607_126943 {r : ℕ} (hr : r < 202) :
    (126943 ^ r % 607 = 606 ↔ r = 101) := by
  have checked : ∀ k : Fin 202, 126943 ^ k.val % 607 = 606 ↔ k.val = 101 := by
    decide
  exact checked ⟨r, hr⟩

private theorem residue_eq_of_shift {b e : ℕ} :
    607 ∣ 1 + b ^ e ↔ b ^ e % 607 = 606 := by
  rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod]
  have h := Nat.mod_lt (b ^ e) (by decide : 0 < 607)
  change (1 + b ^ e % 607) % 607 = 0 ↔ _
  omega

theorem dvd_607_shift_126943 {e : ℕ} (he : Odd e) :
    607 ∣ 1 + 126943 ^ e ↔ 101 ∣ e := by
  rw [residue_eq_of_shift, mod_pow_period (by decide) period_607_126943,
    mod_pow_607_126943 (Nat.mod_lt e (by decide)), Nat.dvd_iff_mod_eq_zero]
  obtain ⟨u, hu⟩ := he
  omega

theorem not_dvd_607_binary_shift (e : ℕ) : ¬ 607 ∣ 1 + 2 ^ e := by
  intro hd
  have h606 := residue_eq_of_shift.mp hd
  have hexp : (303 : ℕ) = 3 * 101 := by decide
  have hpow2 : (2 : ℕ) ^ 303 % 607 = 1 := by rw [hexp, pow_mul]; decide
  have hpow606 : (606 : ℕ) ^ 303 % 607 = 606 := by rw [hexp, pow_mul]; decide
  have hpow : ((2 ^ e) ^ 303) % 607 = 1 := by
    rw [← pow_mul, Nat.mul_comm e 303, pow_mul, Nat.pow_mod, hpow2, one_pow]
    decide
  rw [Nat.pow_mod, h606, hpow606] at hpow
  contradiction

theorem odd_shift_dvd {b e r q : ℕ} (he : Odd e) (hr : r ∣ e)
    (hq : q ∣ 1 + b ^ r) :
    q ∣ 1 + b ^ e := by
  obtain ⟨k, rfl⟩ := hr
  simpa [pow_mul] using hq.trans ((Nat.odd_mul.mp he).2.nat_add_dvd_pow_add_pow
    (x := 1) (y := b ^ r))

theorem excluded_odd_divisors {e : ℕ} (he : Odd e)
    (hforbid : ∀ q : ℕ, q.Prime → q < 25000 →
      q ∉ ({2, 3, 5, 7, 19, 31, 223, 607, 3967, 8191, 16381} : Finset ℕ) →
      ¬ q ∣ 1 + 126943 ^ e) :
    ∀ r ∈ ({3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 43, 61, 67, 73, 83, 89, 113, 131, 137, 173, 191, 197, 199, 211, 233, 239} :
      Finset ℕ), ¬ r ∣ e := by
  intro r hr hd
  simp only [Finset.mem_insert, Finset.mem_singleton] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hforbid 43 (by norm_num) (by decide) (by decide)
      (odd_shift_dvd he hd (by decide))
  · exact hforbid 71 (by norm_num) (by decide) (by decide)
      (odd_shift_dvd he hd (by decide))
  · exact hforbid 15919 (by norm_num) (by decide) (by decide)
      (odd_shift_dvd he hd (by decide))
  · exact hforbid 67 (by norm_num) (by decide) (by decide)
      (odd_shift_dvd he hd (by decide))
  · exact hforbid 79 (by norm_num) (by decide) (by decide)
      (odd_shift_dvd he hd (by decide))
  · exact hforbid 137 (by norm_num) (by decide) (by decide)
      (odd_shift_dvd he hd (by decide))
  · exact hforbid 571 (by norm_num) (by decide) (by decide)
      (odd_shift_dvd he hd (by decide))
  · exact hforbid 47 (by norm_num) (by decide) (by decide)
      (odd_shift_dvd he hd (by decide))
  · exact hforbid 59 (by norm_num) (by decide) (by decide)
      (odd_shift_dvd he hd (by decide))
  · exact hforbid 3163 (by norm_num) (by decide) (by decide)
      (odd_shift_dvd he hd (by decide))
  · exact hforbid 149 (by norm_num) (by decide) (by decide)
      (odd_shift_dvd he hd (by decide))
  · exact hforbid 947 (by norm_num) (by decide) (by decide)
      (odd_shift_dvd he hd (by decide))
  · exact hforbid 977 (by norm_num) (by decide) (by decide)
      (odd_shift_dvd he hd (by decide))
  · exact hforbid 269 (by norm_num) (by decide) (by decide)
      (odd_shift_dvd he hd (by decide))
  · exact hforbid 1753 (by norm_num) (by decide) (by decide)
      (odd_shift_dvd he hd (by decide))
  · exact hforbid 167 (by norm_num) (by decide) (by decide)
      (odd_shift_dvd he hd (by decide))
  · exact hforbid 179 (by norm_num) (by decide) (by decide)
      (odd_shift_dvd he hd (by decide))
  · exact hforbid 227 (by norm_num) (by decide) (by decide)
      (odd_shift_dvd he hd (by decide))
  · exact hforbid 263 (by norm_num) (by decide) (by decide)
      (odd_shift_dvd he hd (by decide))
  · exact hforbid 1097 (by norm_num) (by decide) (by decide)
      (odd_shift_dvd he hd (by decide))
  · exact hforbid 347 (by norm_num) (by decide) (by decide)
      (odd_shift_dvd he hd (by decide))
  · exact hforbid 383 (by norm_num) (by decide) (by decide)
      (odd_shift_dvd he hd (by decide))
  · exact hforbid 9851 (by norm_num) (by decide) (by decide)
      (odd_shift_dvd he hd (by decide))
  · exact hforbid 2389 (by norm_num) (by decide) (by decide)
      (odd_shift_dvd he hd (by decide))
  · exact hforbid 2111 (by norm_num) (by decide) (by decide)
      (odd_shift_dvd he hd (by decide))
  · exact hforbid 467 (by norm_num) (by decide) (by decide)
      (odd_shift_dvd he hd (by decide))
  · exact hforbid 1913 (by norm_num) (by decide) (by decide)
      (odd_shift_dvd he hd (by decide))

private theorem one_le_adm_factor {k z : ℕ} (hgap : k + 3 ≤ z) :
    (1 : ℚ) ≤ ((z : ℚ) + 1) / ((z : ℚ) - 2 - (k : ℚ)) := by
  have hq : (k : ℚ) + 3 ≤ (z : ℚ) := by exact_mod_cast hgap
  have hpos : 0 < (z : ℚ) - 2 - (k : ℚ) := by linarith
  apply (le_div_iff₀ hpos).mpr
  have hk : (0 : ℚ) ≤ (k : ℚ) := Nat.cast_nonneg _
  linarith

private theorem adm_subset_bound {S T : Finset ℕ} (hsub : T ⊆ S)
    (hgap : ∀ z ∈ S, S.card + 3 ≤ z)
    (hupper : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) :
    ∏ z ∈ T, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 := by
  refine le_trans (Finset.prod_le_prod_of_subset_of_one_le hsub ?_ ?_) hupper
  · intro z hz
    exact zero_le_one.trans (one_le_adm_factor (hgap z (hsub hz)))
  · intro z hz _
    exact one_le_adm_factor (hgap z hz)

theorem adm_card_bound_of_mem {S : Finset ℕ} {p : ℕ} (hp : p ∈ S)
    (hgap : ∀ z ∈ S, S.card + 3 ≤ z)
    (hupper : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) :
    2101 * S.card + 6299 ≤ 4 * p := by
  have h := adm_subset_bound (T := {p}) (Finset.singleton_subset_iff.mpr hp) hgap hupper
  rw [Finset.prod_singleton] at h
  have hq : (S.card : ℚ) + 3 ≤ (p : ℚ) := by exact_mod_cast hgap p hp
  have hpos : 0 < (p : ℚ) - 2 - (S.card : ℚ) := by linarith
  have hclear := (div_le_iff₀ hpos).mp h
  have hlinear : 2101 * (S.card : ℚ) + 6299 ≤ 4 * (p : ℚ) := by linarith
  exact_mod_cast hlinear

theorem card_le_238_of_mem_126943 {S : Finset ℕ} (hp : 126943 ∈ S)
    (hgap : ∀ z ∈ S, S.card + 3 ≤ z)
    (hupper : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) :
    S.card ≤ 238 := by
  have := adm_card_bound_of_mem hp hgap hupper
  omega

private theorem odd_of_two_factorization_eq_zero {e : ℕ} (he0 : e ≠ 0)
    (hv : e.factorization 2 = 0) : Odd e := by
  apply Nat.not_even_iff_odd.mp
  intro he
  have hd := (Nat.Prime.dvd_iff_one_le_factorization Nat.prime_two he0).mp he.two_dvd
  rw [hv] at hd
  exact Nat.not_succ_le_zero 0 hd

private theorem fac_one_of_dvd_not_sq {n p : ℕ} (hn0 : n ≠ 0) (hp : p.Prime)
    (hpd : p ∣ n) (hpnsq : ¬ p ^ 2 ∣ n) : n.factorization p = 1 := by
  have hge := (Nat.Prime.dvd_iff_one_le_factorization hp hn0).mp hpd
  have hlt : ¬ 2 ≤ n.factorization p := fun h =>
    hpnsq ((Nat.Prime.pow_dvd_iff_le_factorization hp hn0).mpr h)
  omega

private theorem repeated_small_impossible {n p : ℕ} {S : Finset ℕ} (hp : p.Prime)
    (hp2 : p ≠ 2) (hpl : p < 25000)
    (hS : ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n)
    (hfloor : ∀ q ∈ S, 25000 ≤ q) : ¬ p ^ 2 ∣ n := by
  intro hsq
  exact (not_le_of_gt hpl) (hfloor p ((hS p).mpr ⟨hp, hp2, hsq⟩))

private theorem less_than_cutoff_not_supplier {n p : ℕ}
    (hfac : n.factorization p = 1)
    (hp : p ∈ ({2, 3, 5, 7, 19, 31, 223, 607, 3967, 8191, 16381} : Finset ℕ)) :
    ¬ 607 ∣ 1 + p ^ n.factorization p := by
  rw [hfac, pow_one]
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem supplier_607_unique {n p q : ℕ}
    (hp : p ∈ n.primeFactors) (hq : q ∈ n.primeFactors)
    (hdp : 607 ∣ 1 + p ^ n.factorization p) (hdq : 607 ∣ 1 + q ^ n.factorization q)
    (hsimple : ¬ 607 ^ 2 ∣ n)
    (hprod : ∏ r ∈ n.primeFactors, (1 + r ^ n.factorization r) = 2 * n) :
    p = q := by
  by_contra hne
  have hsub : ({p, q} : Finset ℕ) ⊆ n.primeFactors := by
    intro r hr
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl
    · exact hp
    · exact hq
  have hd := Finset.prod_dvd_prod_of_subset _ _ (fun r => 1 + r ^ n.factorization r) hsub
  rw [Finset.prod_pair hne, hprod] at hd
  have hpair : 607 ^ 2 ∣ (1 + p ^ n.factorization p) * (1 + q ^ n.factorization q) := by
    simpa only [pow_two] using mul_dvd_mul hdp hdq
  have hd2 := hpair.trans hd
  have hcop : Nat.Coprime (607 ^ 2) 2 := by decide
  exact hsimple (hcop.dvd_of_dvd_mul_left hd2)

private theorem repeat_162611 {n : ℕ} (hn0 : n ≠ 0)
    (h162611 : 162611 ∣ n) (h3simple : ¬ 3 ^ 2 ∣ n)
    (hprod : ∏ r ∈ n.primeFactors, (1 + r ^ n.factorization r) = 2 * n) :
    162611 ^ 2 ∣ n := by
  by_contra hsimple
  have hp : Nat.Prime 162611 := by norm_num
  have hmem := Nat.mem_primeFactors.mpr ⟨hp, h162611, hn0⟩
  have hfac := fac_one_of_dvd_not_sq hn0 hp h162611 hsimple
  have hshift : 1 + 162611 ^ n.factorization 162611 ∣ 2 * n := by
    rw [← hprod]
    exact Finset.dvd_prod_of_mem (fun r => 1 + r ^ n.factorization r) hmem
  rw [hfac, pow_one] at hshift
  have hcop : Nat.Coprime (3 ^ 2) 2 := by decide
  exact h3simple (hcop.dvd_of_dvd_mul_left ((by decide : 3 ^ 2 ∣ 1 + 162611).trans hshift))

private theorem card_le_132_of_mem_both {S : Finset ℕ} (hp : 126943 ∈ S) (hq : 162611 ∈ S)
    (hgap : ∀ z ∈ S, S.card + 3 ≤ z)
    (hupper : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) :
    S.card ≤ 132 := by
  classical
  have hsub : ({126943, 162611} : Finset ℕ) ⊆ S := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact hp
    · exact hq
  have hpair := adm_subset_bound hsub hgap hupper
  rw [Finset.prod_pair (by decide : (126943 : ℕ) ≠ 162611)] at hpair
  by_contra! hcard
  have hcardq : (133 : ℚ) ≤ (S.card : ℚ) := by exact_mod_cast hcard
  have hpbound : (S.card : ℚ) + 3 ≤ 126943 := by exact_mod_cast hgap 126943 hp
  have hqbound : (S.card : ℚ) + 3 ≤ 162611 := by exact_mod_cast hgap 162611 hq
  have hpcomp : (126944 : ℚ) / 126808 ≤ (126943 + 1) / (126943 - 2 - (S.card : ℚ)) := by
    rw [show (126943 : ℚ) + 1 = 126944 by norm_num]
    apply div_le_div_of_nonneg_left (by norm_num) <;> linarith
  have hqcomp : (162612 : ℚ) / 162476 ≤ (162611 + 1) / (162611 - 2 - (S.card : ℚ)) := by
    rw [show (162611 : ℚ) + 1 = 162612 by norm_num]
    apply div_le_div_of_nonneg_left (by norm_num) <;> linarith
  have hmul := mul_le_mul hpcomp hqcomp (by norm_num : (0 : ℚ) ≤ 162612 / 162476)
    (le_trans (by norm_num : (0 : ℚ) ≤ 126944 / 126808) hpcomp)
  norm_num at hpair hmul
  have hcontr := hmul.trans hpair
  norm_num at hcontr

/-- The exponent is divisible by 101 and forces the repeated prime 162611. -/
def H1 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n → 223 ∣ n → 607 ∣ n → 3967 ∣ n → 64 ≤ padicValNat 2 n →
    1000001 / 1000000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 → (∀ z ∈ S, 25000 ≤ z) →
    8191 ∣ n → ¬ 7933 ∣ n → 16381 ∣ n → ¬ 19423 ∣ n → 126943 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → ¬ q ^ 2 ∣ n → q < 68378 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨
        q = 8191 ∨ q = 16381) →
    126943 ^ 2 ∣ n →
    126943 ∈ S →
        (n.factorization 126943).factorization 2 = 0 →
    (∀ r ∈ ({3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 43, 61, 67, 73, 83, 89, 113, 131,
      137, 173, 191, 197, 199, 211, 233, 239} : Finset ℕ), ¬ r ∣ n.factorization 126943) →
    101 ∣ n.factorization 126943 →
    162611 ∈ S → Even (n.factorization 162611) → S.card ≤ 132 →
    (∀ q ∈ n.primeFactors, 607 ∣ 1 + q ^ n.factorization q → q = 126943) →
    padicValNat 2 n ≤ A

/-- Another odd prime power supplies 607. -/
def H2 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n → 223 ∣ n → 607 ∣ n → 3967 ∣ n → 64 ≤ padicValNat 2 n →
    1000001 / 1000000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 → (∀ z ∈ S, 25000 ≤ z) →
    8191 ∣ n → ¬ 7933 ∣ n → 16381 ∣ n → ¬ 19423 ∣ n → 126943 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → ¬ q ^ 2 ∣ n → q < 68378 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨
        q = 8191 ∨ q = 16381) →
    126943 ^ 2 ∣ n →
    126943 ∈ S →
        (n.factorization 126943).factorization 2 = 0 →
    (∀ r ∈ ({3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 43, 61, 67, 73, 83, 89, 113, 131,
      137, 173, 191, 197, 199, 211, 233, 239} : Finset ℕ), ¬ r ∣ n.factorization 126943) →
    ¬ 101 ∣ n.factorization 126943 → S.card ≤ 238 →
    (∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ 126943 ∧ 607 ∣ 1 + p ^ n.factorization p ∧
      (p ∈ S ∨ 68378 ≤ p ∧ n.factorization p = 1 ∧ p % 607 = 606) ∧
      ∀ q ∈ n.primeFactors, 607 ∣ 1 + q ^ n.factorization q → q = p) →
    padicValNat 2 n ≤ A

set_option maxHeartbeats 1200000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H1_R1_H2_R1.H1 := by
  rintro ⟨A1, h1⟩ ⟨A2, h2⟩
  refine ⟨max A1 A2, ?_⟩
  intro n hn hN S hS hFloor hProd hFour h3 h5 h7 h19 hEnlarge hSixteen hSixtyFour h31 h223 h607
    h3967 h64 hMassLo hMassHi h25000 h8191 hN7933 h16381 hN19423 h126943 hSmall hSq hMem hv
  have hn0 : n ≠ 0 := hn.2.ne'
  have hprod := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.prod_eq_two_mul hn
  have hp126943 : Nat.Prime 126943 := by norm_num
  have hmem126943 := Nat.mem_primeFactors.mpr ⟨hp126943, h126943, hn0⟩
  have hfac126943 := (Nat.Prime.dvd_iff_one_le_factorization hp126943 hn0).mp h126943
  have hodd := odd_of_two_factorization_eq_zero (Nat.ne_of_gt hfac126943) hv
  have hshift126943 : 1 + 126943 ^ n.factorization 126943 ∣ 2 * n := by
    rw [← hprod]
    exact Finset.dvd_prod_of_mem (fun r => 1 + r ^ n.factorization r) hmem126943
  have hforbid (q : ℕ) (hq : q.Prime) (hql : q < 25000)
      (hqn : q ∉ ({2, 3, 5, 7, 19, 31, 223, 607, 3967, 8191, 16381} : Finset ℕ)) :
      ¬ q ∣ 1 + 126943 ^ n.factorization 126943 := by
    intro hqd
    have hq2 : q ≠ 2 := fun he => hqn (by simp [he])
    have hcop := (Nat.coprime_primes hq Nat.prime_two).mpr hq2
    have hqdn := hcop.dvd_of_dvd_mul_left (hqd.trans hshift126943)
    have hsq := repeated_small_impossible hq hq2 hql hS h25000
    apply hqn
    simpa only [Finset.mem_insert, Finset.mem_singleton] using
      hSmall q hq hqdn hsq (hql.trans (by decide : 25000 < 68378))
  have hex := excluded_odd_divisors hodd hforbid
  have hgap (z : ℕ) (hz : z ∈ S) := (hFloor z hz).2
  have hcard238 : S.card ≤ 238 := card_le_238_of_mem_126943 hMem hgap hProd
  have hp607 : Nat.Prime 607 := by norm_num
  have h607simple := repeated_small_impossible hp607 (by decide) (by decide) hS h25000
  by_cases h101 : 101 ∣ n.factorization 126943
  · have hsup126943 := (dvd_607_shift_126943 hodd).mpr h101
    have hp162611 : Nat.Prime 162611 := by norm_num
    have hcop162611 : Nat.Coprime 162611 2 := by decide
    have hdiv162611 : 162611 ∣ 1 + 126943 ^ 101 := by decide
    have h162611n := hcop162611.dvd_of_dvd_mul_left
      ((odd_shift_dvd hodd h101 hdiv162611).trans hshift126943)
    have h3simple := repeated_small_impossible Nat.prime_three (by decide) (by decide) hS h25000
    have h162611S : 162611 ∈ S :=
      (hS _).mpr ⟨hp162611, by decide, repeat_162611 hn0 h162611n h3simple hprod⟩
    have h162611even :=
      (hEnlarge S (fun _ h => h)
        (fun z hz => ⟨(hS z).mp hz |>.1, (hFloor z hz).1, hgap z hz⟩) hProd).2
        162611 h162611S (by decide)
    have hunique (q : ℕ) (hq : q ∈ n.primeFactors)
        (hdq : 607 ∣ 1 + q ^ n.factorization q) : q = 126943 :=
      supplier_607_unique hq hmem126943 hdq hsup126943 h607simple hprod
    have hcard132 := card_le_132_of_mem_both hMem h162611S hgap hProd
    exact (h1 n hn hN S hS hFloor hProd hFour h3 h5 h7 h19 hEnlarge hSixteen hSixtyFour
      h31 h223 h607 h3967 h64 hMassLo hMassHi h25000 h8191 hN7933 h16381 hN19423
      h126943 hSmall hSq hMem hv hex h101 h162611S h162611even hcard132 hunique).trans (le_max_left _ _)
  · have h607prod : 607 ∣ ∏ r ∈ n.primeFactors, (1 + r ^ n.factorization r) := by
      rw [hprod]
      exact dvd_mul_of_dvd_right h607 2
    obtain ⟨p, hpmem, hd⟩ :=
      ((Nat.prime_iff.mp hp607).dvd_finsetProd_iff (fun r => 1 + r ^ n.factorization r)).mp h607prod
    have hp126 : p ≠ 126943 := by
      rintro rfl
      exact h101 ((dvd_607_shift_126943 hodd).mp hd)
    have hp2 : p ≠ 2 := by
      rintro rfl
      exact not_dvd_607_binary_shift _ hd
    obtain ⟨hp, hpn, _⟩ := Nat.mem_primeFactors.mp hpmem
    have hcases : p ∈ S ∨ (68378 ≤ p ∧ n.factorization p = 1 ∧ p % 607 = 606) := by
      by_cases hsq : p ^ 2 ∣ n
      · exact Or.inl ((hS p).mpr ⟨hp, hp2, hsq⟩)
      · have hfac := fac_one_of_dvd_not_sq hn0 hp hpn hsq
        have hcut : 68378 ≤ p := by
          by_contra! hlt
          have hlisted := hSmall p hp hpn hsq hlt
          have hlisted' : p ∈ ({2, 3, 5, 7, 19, 31, 223, 607, 3967, 8191, 16381} :
              Finset ℕ) := by
            simpa only [Finset.mem_insert, Finset.mem_singleton] using hlisted
          exact less_than_cutoff_not_supplier hfac hlisted' hd
        have hrem := residue_eq_of_shift.mp hd
        exact Or.inr ⟨hcut, hfac, by simpa only [hfac, pow_one] using hrem⟩
    have hunique (q : ℕ) (hq : q ∈ n.primeFactors)
        (hdq : 607 ∣ 1 + q ^ n.factorization q) : q = p :=
      supplier_607_unique hq hpmem hdq hd h607simple hprod
    exact (h2 n hn hN S hS hFloor hProd hFour h3 h5 h7 h19 hEnlarge hSixteen hSixtyFour
      h31 h223 h607 h3967 h64 hMassLo hMassHi h25000 h8191 hN7933 h16381 hN19423
      h126943 hSmall hSq hMem hv hex h101 hcard238
      ⟨p, hpmem, hp2, hp126, hd, hcases, hunique⟩).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H1_R1_H2_R1_H1_R1
