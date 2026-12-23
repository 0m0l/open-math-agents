import OMAReductions.R_Erdos936_erdos_936_variants_two_pow_add_one_R2_H1_R1
import Mathlib
import Mathlib.NumberTheory.Multiplicity

-- Reduction Erdos936.erdos_936.variants.two_pow_add_one.R2.H1.R1.H2.R1 of step Erdos936.erdos_936.variants.two_pow_add_one.R2.H1.R1.H2
-- Credit: @AaronChapman

/-!
# Soft/hard split for the triple-exponent seed

`2^(3p)+1 = (2^p+1)(2^(2p)-2^p+1)`.

* Soft (`¬q^2 ∣ 2^p+1`): `q` already has valuation one on `2^(3p)+1` (proved here).
* Hard: complementary factor `2^(2p)-2^p+1` supplies a first-power prime `t > 3` (`H1`),
  and every such prime exceeds `p` (`H2`).
-/

namespace OMA.R_Erdos936_erdos_936_variants_two_pow_add_one_R2_H1_R1_H2_R1

open Nat

private lemma two_pow_le (p : ℕ) : 2 ^ p ≤ 2 ^ (2 * p) :=
  Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_mul_of_pos_left _ (by decide : 0 < 2))

private lemma two_le_two_pow {p : ℕ} (hp : 1 ≤ p) : 2 ≤ 2 ^ p :=
  Nat.pow_le_pow_right (by decide : 0 < 2) hp

/-- `(x+1)(x^2 - x + 1) = x^3 + 1` for `x ≥ 1`. -/
private lemma poly_factor (x : ℕ) (hx : 1 ≤ x) :
    (x + 1) * (x ^ 2 - x + 1) = x ^ 3 + 1 := by
  have hx2 : x ≤ x ^ 2 := by
    simpa [pow_two] using Nat.mul_le_mul_left x hx
  zify [hx2]
  ring

/-- `(x+1)(x-2) + 3 = x^2 - x + 1` for `x ≥ 2`. -/
private lemma poly_phi (x : ℕ) (hx : 2 ≤ x) :
    x ^ 2 - x + 1 = (x + 1) * (x - 2) + 3 := by
  have hx2 : x ≤ x ^ 2 := by
    simpa [pow_two] using Nat.mul_le_mul_left x (le_trans (by decide : 1 ≤ 2) hx)
  zify [hx2, hx]
  ring

private lemma factor_three_mul (p : ℕ) (hp : 1 ≤ p) :
    2 ^ (3 * p) + 1 = (2 ^ p + 1) * (2 ^ (2 * p) - 2 ^ p + 1) := by
  have h2 := two_le_two_pow hp
  have h1 : 1 ≤ 2 ^ p := le_trans (by decide : 1 ≤ 2) h2
  have key := poly_factor (2 ^ p) h1
  have hx2 : (2 ^ p) ^ 2 = 2 ^ (2 * p) := by rw [← pow_mul, mul_comm]
  have hx3 : (2 ^ p) ^ 3 = 2 ^ (3 * p) := by rw [← pow_mul, mul_comm]
  rw [hx2, hx3] at key
  exact key.symm

private lemma phi_eq_mul_add_three (p : ℕ) (hp : 1 ≤ p) :
    2 ^ (2 * p) - 2 ^ p + 1 = (2 ^ p + 1) * (2 ^ p - 2) + 3 := by
  have h2 := two_le_two_pow hp
  have key := poly_phi (2 ^ p) h2
  have hx2 : (2 ^ p) ^ 2 = 2 ^ (2 * p) := by rw [← pow_mul, mul_comm]
  rw [← hx2]; exact key

private lemma gcd_dvd_three (p : ℕ) (hp : 1 ≤ p) :
    Nat.gcd (2 ^ p + 1) (2 ^ (2 * p) - 2 ^ p + 1) ∣ 3 := by
  have hform := phi_eq_mul_add_three p hp
  rw [hform]
  -- gcd(a, a*k + 3) = gcd(a, 3)
  rw [Nat.gcd_mul_left_add_right]
  exact Nat.gcd_dvd_right _ _

private lemma not_dvd_phi_of_ne_three {p q : ℕ} (hp : 1 ≤ p) (hq : q.Prime) (hq3 : q ≠ 3)
    (hqd : q ∣ 2 ^ p + 1) :
    ¬ q ∣ 2 ^ (2 * p) - 2 ^ p + 1 := by
  intro h
  have hdiv := dvd_trans (Nat.dvd_gcd hqd h) (gcd_dvd_three p hp)
  rcases (Nat.dvd_prime Nat.prime_three).1 hdiv with h1 | h3
  · exact hq.ne_one h1
  · exact hq3 h3

/-- Soft transfer: valuation one stays valuation one after multiplying by `Phi`. -/
private lemma soft_transfer {p q : ℕ} (hp : 1 ≤ p) (hq : q.Prime) (hq3 : q ≠ 3)
    (hqd : q ∣ 2 ^ p + 1) (hsq : ¬ q ^ 2 ∣ 2 ^ p + 1) :
    q ∣ 2 ^ (3 * p) + 1 ∧ ¬ q ^ 2 ∣ 2 ^ (3 * p) + 1 := by
  let _ : Fact q.Prime := ⟨hq⟩
  have hfac := factor_three_mul p hp
  have hΦ := not_dvd_phi_of_ne_three hp hq hq3 hqd
  have hle := two_pow_le p
  have hΦpos : 0 < 2 ^ (2 * p) - 2 ^ p + 1 := by
    have h2 := two_le_two_pow hp
    omega
  refine ⟨by rw [hfac]; exact dvd_mul_of_dvd_left hqd _, ?_⟩
  intro hN
  have hv : padicValNat q (2 ^ (3 * p) + 1) =
      padicValNat q (2 ^ p + 1) + padicValNat q (2 ^ (2 * p) - 2 ^ p + 1) := by
    rw [hfac]
    exact padicValNat.mul (Nat.succ_ne_zero _) hΦpos.ne'
  have hΦ0 : padicValNat q (2 ^ (2 * p) - 2 ^ p + 1) = 0 :=
    padicValNat.eq_zero_of_not_dvd hΦ
  have hge1 : 1 ≤ padicValNat q (2 ^ p + 1) :=
    one_le_padicValNat_of_dvd (Nat.succ_ne_zero _) hqd
  have hlt2 : ¬ 2 ≤ padicValNat q (2 ^ p + 1) := by
    intro h2
    exact hsq ((padicValNat_dvd_iff_le (Nat.succ_ne_zero _)).2 h2)
  have hval1 : padicValNat q (2 ^ p + 1) = 1 := by omega
  have : padicValNat q (2 ^ (3 * p) + 1) = 1 := by omega
  have : 2 ≤ padicValNat q (2 ^ (3 * p) + 1) :=
    (padicValNat_dvd_iff_le (Nat.succ_ne_zero _)).1 hN
  omega

/-- Complementary factor carries a first-power prime `> 3`. -/
def H1 : Prop :=
  ∀ (p : ℕ), p.Prime → 5 ≤ p →
    ∃ t : ℕ, t.Prime ∧ 3 < t ∧
      t ∣ 2 ^ (2 * p) - 2 ^ p + 1 ∧ ¬ t ^ 2 ∣ 2 ^ (2 * p) - 2 ^ p + 1

/-- Any prime factor `> 3` of the complementary factor exceeds `p`. -/
def H2 : Prop :=
  ∀ (p t : ℕ), p.Prime → 5 ≤ p → t.Prime → 3 < t →
    t ∣ 2 ^ (2 * p) - 2 ^ p + 1 → p < t

theorem main :
    H1 → H2 → OMA.R_Erdos936_erdos_936_variants_two_pow_add_one_R2_H1_R1.H2 := by
  intro hComp hOrd p q hp hp5 hq hq8 hpq hpd hqd hodd hcube
  have hp1 : 1 ≤ p := le_trans (by decide : 1 ≤ 5) hp5
  have hq3 : q ≠ 3 := by intro h; subst q; omega
  have hle := two_pow_le p
  have hΦpos : 0 < 2 ^ (2 * p) - 2 ^ p + 1 := by
    have h2 := two_le_two_pow hp1
    omega
  by_cases hsq : q ^ 2 ∣ 2 ^ p + 1
  · obtain ⟨t, ht, ht3, htd, hts⟩ := hComp p hp hp5
    refine ⟨t, ht, hOrd p t hp hp5 ht ht3 htd, ?_, ?_⟩
    · rw [factor_three_mul p hp1]; exact dvd_mul_of_dvd_right htd _
    · intro htN
      let _ : Fact t.Prime := ⟨ht⟩
      have hnot : ¬ t ∣ 2 ^ p + 1 := by
        intro ht2
        rcases (Nat.dvd_prime Nat.prime_three).1
            (dvd_trans (Nat.dvd_gcd ht2 htd) (gcd_dvd_three p hp1)) with h1 | h3
        · exact ht.ne_one h1
        · exact absurd h3 (ne_of_gt ht3)
      have hv : padicValNat t (2 ^ (3 * p) + 1) =
          padicValNat t (2 ^ p + 1) + padicValNat t (2 ^ (2 * p) - 2 ^ p + 1) := by
        rw [factor_three_mul p hp1]
        exact padicValNat.mul (Nat.succ_ne_zero _) hΦpos.ne'
      have h0 : padicValNat t (2 ^ p + 1) = 0 := padicValNat.eq_zero_of_not_dvd hnot
      have hge1 : 1 ≤ padicValNat t (2 ^ (2 * p) - 2 ^ p + 1) :=
        one_le_padicValNat_of_dvd hΦpos.ne' htd
      have hlt2 : ¬ 2 ≤ padicValNat t (2 ^ (2 * p) - 2 ^ p + 1) := by
        intro h2
        exact hts ((padicValNat_dvd_iff_le hΦpos.ne').2 h2)
      have : padicValNat t (2 ^ (3 * p) + 1) = 1 := by omega
      have : 2 ≤ padicValNat t (2 ^ (3 * p) + 1) :=
        (padicValNat_dvd_iff_le (Nat.succ_ne_zero _)).1 htN
      omega
  · obtain ⟨hd, hs⟩ := soft_transfer hp1 hq hq3 hqd hsq
    exact ⟨q, hq, hpq, hd, hs⟩

end OMA.R_Erdos936_erdos_936_variants_two_pow_add_one_R2_H1_R1_H2_R1
