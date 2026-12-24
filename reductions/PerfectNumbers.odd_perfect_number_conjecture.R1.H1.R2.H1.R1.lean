import OMAReductions.R_PerfectNumbers_odd_perfect_number_conjecture_R1_H1_R2
import Mathlib

/-! Separate the entire power of 13. At exponents one and two the
divisor sum forces a further factor of 7 and 61 respectively. At larger
exponents the complementary divisor sum must absorb the power of 13. -/

namespace OMA.R_PerfectNumbers_odd_perfect_number_conjecture_R1_H1_R2_H1_R1

open ArithmeticFunction

def H1 : Prop :=
  ∀ t : ℕ, Odd t → ¬ 3 ∣ t → ¬ 13 ∣ t → sigma 1 (7 * t) ≠ 9 * t

def H2 : Prop :=
  ∀ t : ℕ, Odd t → ¬ 3 ∣ t → ¬ 13 ∣ t → sigma 1 (61 * t) ≠ 78 * t

def H3 : Prop :=
  ∀ e m u : ℕ, 2 ≤ e → Odd m → ¬ 3 ∣ m → ¬ 13 ∣ m →
    sigma 1 m = 13 ^ e * u → sigma 1 (13 ^ (e + 1)) * u ≠ 18 * m

private theorem split_sum (e : ℕ) :
    sigma 1 (13 ^ (e + 1)) = 13 * sigma 1 (13 ^ e) + 1 := by
  have hp : Nat.Prime 13 := by decide
  rw [sigma_one_apply_prime_pow hp, sigma_one_apply_prime_pow hp,
    Finset.sum_range_succ', Finset.mul_sum]
  simp [pow_succ']

theorem main : H1 → H2 → H3 → OMA.R_PerfectNumbers_odd_perfect_number_conjecture_R1_H1_R2.H1 := by
  intro h1 h2 h3 k hk hk3 eq
  have hp : Nat.Prime 13 := by decide
  have hk0 : k ≠ 0 := by obtain ⟨a, ha⟩ := hk; omega
  let e := k.factorization 13
  let m := k / 13 ^ e
  have hkm : 13 ^ e * m = k := Nat.ordProj_mul_ordCompl_eq_self k 13
  have hd : m ∣ k := Nat.ordCompl_dvd k 13
  have hm := hk.of_dvd_nat hd
  have hm3 : ¬ 3 ∣ m := fun h => hk3 (h.trans hd)
  have hm13 : ¬ 13 ∣ m := Nat.not_dvd_ordCompl hp hk0
  have hc : (13 ^ (e + 1)).Coprime m := (Nat.coprime_ordCompl hp hk0).pow_left _
  have heq : sigma 1 (13 ^ (e + 1)) * sigma 1 m = 18 * (13 ^ e * m) := by
    rw [← isMultiplicative_sigma.map_mul_of_coprime hc, pow_succ', mul_assoc, hkm, eq]
  rcases show e = 0 ∨ e = 1 ∨ 2 ≤ e by omega with h | h | h
  · rw [h, split_sum] at heq
    norm_num at heq
    obtain ⟨t, ht⟩ : 7 ∣ m := by omega
    have dt : t ∣ m := ht ▸ dvd_mul_left t 7
    apply h1 t (hm.of_dvd_nat dt) (fun d => hm3 (d.trans dt)) (fun d => hm13 (d.trans dt))
    rw [← ht]
    omega
  · rw [h, split_sum, show sigma 1 (13 ^ 1) = 14 by
      simpa using split_sum 0] at heq
    norm_num at heq
    obtain ⟨t, ht⟩ : 61 ∣ m := by omega
    have dt : t ∣ m := ht ▸ dvd_mul_left t 61
    apply h2 t (hm.of_dvd_nat dt) (fun d => hm3 (d.trans dt)) (fun d => hm13 (d.trans dt))
    rw [← ht]
    omega
  · have cop : Nat.Coprime 13 (sigma 1 (13 ^ (e + 1))) := by
      rw [hp.coprime_iff_not_dvd, split_sum]
      omega
    have dv : 13 ^ e ∣ sigma 1 (13 ^ (e + 1)) * sigma 1 m := by
      rw [heq]
      exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
    obtain ⟨u, hu⟩ := (cop.pow_left e).dvd_of_dvd_mul_left dv
    apply h3 e m u h hm hm3 hm13 hu
    rw [hu] at heq
    apply Nat.mul_left_cancel (show 0 < 13 ^ e by positivity)
    calc
      _ = sigma 1 (13 ^ (e + 1)) * (13 ^ e * u) := by ac_rfl
      _ = _ := heq.trans (by ac_rfl)

end OMA.R_PerfectNumbers_odd_perfect_number_conjecture_R1_H1_R2_H1_R1
