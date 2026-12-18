import OMAReductions.R_oeis_a066881_R1
import Mathlib

namespace OMA.A066881aux

open ArithmeticFunction

theorem sm {a b : ℕ} (h : Nat.Coprime a b) : sigma 1 (a * b) = sigma 1 a * sigma 1 b :=
  isMultiplicative_sigma.map_mul_of_coprime h

theorem spp {p : ℕ} (i : ℕ) (hp : p.Prime) :
    sigma 1 (p ^ i) = ∑ k ∈ Finset.range (i + 1), p ^ k :=
  sigma_one_apply_prime_pow hp

theorem p271 : Nat.Prime 271 := by norm_num
theorem p449 : Nat.Prime 449 := by norm_num
theorem p191 : Nat.Prime 191 := by norm_num
theorem p1301 : Nat.Prime 1301 := by norm_num
theorem p4159 : Nat.Prime 4159 := by norm_num
theorem p5 : Nat.Prime 5 := by norm_num
theorem p7 : Nat.Prime 7 := by norm_num
theorem p11 : Nat.Prime 11 := by norm_num
theorem p13 : Nat.Prime 13 := by norm_num
theorem p19 : Nat.Prime 19 := by norm_num

/-! ### m = 4, k = 121679 = 271 * 449 -/

theorem t4 : Nat.totient 121679 = 120960 := by
  rw [show (121679 : ℕ) = 271 * 449 by norm_num, Nat.totient_mul,
    Nat.totient_prime p271, Nat.totient_prime p449]
  decide +kernel

theorem s4a : sigma 1 120960 = 489600 := by
  rw [show (120960 : ℕ) = 2 ^ 7 * (3 ^ 3 * (5 ^ 1 * 7 ^ 1)) by norm_num, sm, sm, sm,
    spp 7 Nat.prime_two, spp 3 Nat.prime_three, spp 1 p5, spp 1 p7]
  · decide +kernel
  all_goals decide +kernel

theorem s4b : sigma 1 121679 = 122400 := by
  rw [show (121679 : ℕ) = 271 ^ 1 * 449 ^ 1 by norm_num, sm, spp 1 p271, spp 1 p449]
  · decide +kernel
  all_goals decide +kernel

/-! ### m = 5, k = 1033474069 = 191 * 1301 * 4159 -/

theorem t5 : Nat.totient 1033474069 = 1027026000 := by
  rw [show (1033474069 : ℕ) = 191 * (1301 * 4159) by norm_num, Nat.totient_mul,
    Nat.totient_mul, Nat.totient_prime p191, Nat.totient_prime p1301, Nat.totient_prime p4159]
  all_goals decide +kernel

theorem s5a : sigma 1 1027026000 = 5199667200 := by
  rw [show (1027026000 : ℕ)
      = 2 ^ 4 * (3 ^ 3 * (5 ^ 3 * (7 ^ 1 * (11 ^ 1 * (13 ^ 1 * 19 ^ 1))))) by norm_num,
    sm, sm, sm, sm, sm, sm,
    spp 4 Nat.prime_two, spp 3 Nat.prime_three, spp 3 p5, spp 1 p7, spp 1 p11, spp 1 p13,
    spp 1 p19]
  · decide +kernel
  all_goals decide +kernel

theorem s5b : sigma 1 1033474069 = 1039933440 := by
  rw [show (1033474069 : ℕ) = 191 ^ 1 * (1301 ^ 1 * 4159 ^ 1) by norm_num, sm, sm,
    spp 1 p191, spp 1 p1301, spp 1 p4159]
  · decide +kernel
  all_goals decide +kernel

end OMA.A066881aux

open ArithmeticFunction OMA.A066881aux in
theorem OMA.solution : OMA.R_oeis_a066881_R1.H1 := by
  intro m hm h1
  interval_cases m
  · exact ⟨1, le_refl 1, by decide +kernel⟩
  · exact ⟨13, by norm_num, by decide +kernel⟩
  · exact ⟨181, by norm_num, by decide +kernel⟩
  · exact ⟨121679, by norm_num, by rw [t4, s4a, s4b]⟩
  · exact ⟨1033474069, by norm_num, by rw [t5, s5a, s5b]⟩
