import OMAReductions.R_oeis_a064807_R1_H2_R2
import Mathlib

/-
  For every odd t ≤ 300 with t ≡ 8 (mod 9), sigma(7t) is never 12 * j * t.
  The leftover is the same claim for t > 300.
-/

namespace OMA.R_oeis_a064807_R1_H2_R2_H2_R1

open ArithmeticFunction

private theorem not_twelve_17 (j : ℕ) :
    ArithmeticFunction.sigma 1 (7 * 17) ≠ 12 * j * 17 := by
  intro h
  have hs : ArithmeticFunction.sigma 1 (7 * 17) = 144 := by
    rw [show 7 * 17 = (7 ^ 1) * ((17 ^ 1)) by norm_num]
    rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (7 ^ 1) ((17 ^ 1)))]
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 7)]
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 17)]
    norm_num
  have : 12 * 17 ∣ 144 := by
    rw [hs] at h
    exact ⟨j, by rw [h]; ring⟩
  exact (by decide : ¬ 12 * 17 ∣ 144) this
private theorem not_twelve_35 (j : ℕ) :
    ArithmeticFunction.sigma 1 (7 * 35) ≠ 12 * j * 35 := by
  intro h
  have hs : ArithmeticFunction.sigma 1 (7 * 35) = 342 := by
    rw [show 7 * 35 = (5 ^ 1) * ((7 ^ 2)) by norm_num]
    rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (5 ^ 1) ((7 ^ 2)))]
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 5)]
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 7)]
    norm_num
  have : 12 * 35 ∣ 342 := by
    rw [hs] at h
    exact ⟨j, by rw [h]; ring⟩
  exact (by decide : ¬ 12 * 35 ∣ 342) this
private theorem not_twelve_53 (j : ℕ) :
    ArithmeticFunction.sigma 1 (7 * 53) ≠ 12 * j * 53 := by
  intro h
  have hs : ArithmeticFunction.sigma 1 (7 * 53) = 432 := by
    rw [show 7 * 53 = (7 ^ 1) * ((53 ^ 1)) by norm_num]
    rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (7 ^ 1) ((53 ^ 1)))]
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 7)]
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 53)]
    norm_num
  have : 12 * 53 ∣ 432 := by
    rw [hs] at h
    exact ⟨j, by rw [h]; ring⟩
  exact (by decide : ¬ 12 * 53 ∣ 432) this
private theorem not_twelve_71 (j : ℕ) :
    ArithmeticFunction.sigma 1 (7 * 71) ≠ 12 * j * 71 := by
  intro h
  have hs : ArithmeticFunction.sigma 1 (7 * 71) = 576 := by
    rw [show 7 * 71 = (7 ^ 1) * ((71 ^ 1)) by norm_num]
    rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (7 ^ 1) ((71 ^ 1)))]
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 7)]
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 71)]
    norm_num
  have : 12 * 71 ∣ 576 := by
    rw [hs] at h
    exact ⟨j, by rw [h]; ring⟩
  exact (by decide : ¬ 12 * 71 ∣ 576) this
private theorem not_twelve_89 (j : ℕ) :
    ArithmeticFunction.sigma 1 (7 * 89) ≠ 12 * j * 89 := by
  intro h
  have hs : ArithmeticFunction.sigma 1 (7 * 89) = 720 := by
    rw [show 7 * 89 = (7 ^ 1) * ((89 ^ 1)) by norm_num]
    rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (7 ^ 1) ((89 ^ 1)))]
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 7)]
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 89)]
    norm_num
  have : 12 * 89 ∣ 720 := by
    rw [hs] at h
    exact ⟨j, by rw [h]; ring⟩
  exact (by decide : ¬ 12 * 89 ∣ 720) this
private theorem not_twelve_107 (j : ℕ) :
    ArithmeticFunction.sigma 1 (7 * 107) ≠ 12 * j * 107 := by
  intro h
  have hs : ArithmeticFunction.sigma 1 (7 * 107) = 864 := by
    rw [show 7 * 107 = (7 ^ 1) * ((107 ^ 1)) by norm_num]
    rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (7 ^ 1) ((107 ^ 1)))]
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 7)]
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 107)]
    norm_num
  have : 12 * 107 ∣ 864 := by
    rw [hs] at h
    exact ⟨j, by rw [h]; ring⟩
  exact (by decide : ¬ 12 * 107 ∣ 864) this
private theorem not_twelve_125 (j : ℕ) :
    ArithmeticFunction.sigma 1 (7 * 125) ≠ 12 * j * 125 := by
  intro h
  have hs : ArithmeticFunction.sigma 1 (7 * 125) = 1248 := by
    rw [show 7 * 125 = (5 ^ 3) * ((7 ^ 1)) by norm_num]
    rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (5 ^ 3) ((7 ^ 1)))]
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 5)]
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 7)]
    norm_num
  have : 12 * 125 ∣ 1248 := by
    rw [hs] at h
    exact ⟨j, by rw [h]; ring⟩
  exact (by decide : ¬ 12 * 125 ∣ 1248) this
private theorem not_twelve_143 (j : ℕ) :
    ArithmeticFunction.sigma 1 (7 * 143) ≠ 12 * j * 143 := by
  intro h
  have hs : ArithmeticFunction.sigma 1 (7 * 143) = 1344 := by
    rw [show 7 * 143 = (7 ^ 1) * ((11 ^ 1) * ((13 ^ 1))) by norm_num]
    rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (7 ^ 1) ((11 ^ 1) * ((13 ^ 1))))]
    rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (11 ^ 1) ((13 ^ 1)))]
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 7)]
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 11)]
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 13)]
    norm_num
  have : 12 * 143 ∣ 1344 := by
    rw [hs] at h
    exact ⟨j, by rw [h]; ring⟩
  exact (by decide : ¬ 12 * 143 ∣ 1344) this
private theorem not_twelve_161 (j : ℕ) :
    ArithmeticFunction.sigma 1 (7 * 161) ≠ 12 * j * 161 := by
  intro h
  have hs : ArithmeticFunction.sigma 1 (7 * 161) = 1368 := by
    rw [show 7 * 161 = (7 ^ 2) * ((23 ^ 1)) by norm_num]
    rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (7 ^ 2) ((23 ^ 1)))]
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 7)]
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 23)]
    norm_num
  have : 12 * 161 ∣ 1368 := by
    rw [hs] at h
    exact ⟨j, by rw [h]; ring⟩
  exact (by decide : ¬ 12 * 161 ∣ 1368) this
private theorem not_twelve_179 (j : ℕ) :
    ArithmeticFunction.sigma 1 (7 * 179) ≠ 12 * j * 179 := by
  intro h
  have hs : ArithmeticFunction.sigma 1 (7 * 179) = 1440 := by
    rw [show 7 * 179 = (7 ^ 1) * ((179 ^ 1)) by norm_num]
    rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (7 ^ 1) ((179 ^ 1)))]
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 7)]
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 179)]
    norm_num
  have : 12 * 179 ∣ 1440 := by
    rw [hs] at h
    exact ⟨j, by rw [h]; ring⟩
  exact (by decide : ¬ 12 * 179 ∣ 1440) this
private theorem not_twelve_197 (j : ℕ) :
    ArithmeticFunction.sigma 1 (7 * 197) ≠ 12 * j * 197 := by
  intro h
  have hs : ArithmeticFunction.sigma 1 (7 * 197) = 1584 := by
    rw [show 7 * 197 = (7 ^ 1) * ((197 ^ 1)) by norm_num]
    rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (7 ^ 1) ((197 ^ 1)))]
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 7)]
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 197)]
    norm_num
  have : 12 * 197 ∣ 1584 := by
    rw [hs] at h
    exact ⟨j, by rw [h]; ring⟩
  exact (by decide : ¬ 12 * 197 ∣ 1584) this
private theorem not_twelve_215 (j : ℕ) :
    ArithmeticFunction.sigma 1 (7 * 215) ≠ 12 * j * 215 := by
  intro h
  have hs : ArithmeticFunction.sigma 1 (7 * 215) = 2112 := by
    rw [show 7 * 215 = (5 ^ 1) * ((7 ^ 1) * ((43 ^ 1))) by norm_num]
    rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (5 ^ 1) ((7 ^ 1) * ((43 ^ 1))))]
    rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (7 ^ 1) ((43 ^ 1)))]
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 5)]
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 7)]
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 43)]
    norm_num
  have : 12 * 215 ∣ 2112 := by
    rw [hs] at h
    exact ⟨j, by rw [h]; ring⟩
  exact (by decide : ¬ 12 * 215 ∣ 2112) this
private theorem not_twelve_233 (j : ℕ) :
    ArithmeticFunction.sigma 1 (7 * 233) ≠ 12 * j * 233 := by
  intro h
  have hs : ArithmeticFunction.sigma 1 (7 * 233) = 1872 := by
    rw [show 7 * 233 = (7 ^ 1) * ((233 ^ 1)) by norm_num]
    rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (7 ^ 1) ((233 ^ 1)))]
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 7)]
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 233)]
    norm_num
  have : 12 * 233 ∣ 1872 := by
    rw [hs] at h
    exact ⟨j, by rw [h]; ring⟩
  exact (by decide : ¬ 12 * 233 ∣ 1872) this
private theorem not_twelve_251 (j : ℕ) :
    ArithmeticFunction.sigma 1 (7 * 251) ≠ 12 * j * 251 := by
  intro h
  have hs : ArithmeticFunction.sigma 1 (7 * 251) = 2016 := by
    rw [show 7 * 251 = (7 ^ 1) * ((251 ^ 1)) by norm_num]
    rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (7 ^ 1) ((251 ^ 1)))]
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 7)]
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 251)]
    norm_num
  have : 12 * 251 ∣ 2016 := by
    rw [hs] at h
    exact ⟨j, by rw [h]; ring⟩
  exact (by decide : ¬ 12 * 251 ∣ 2016) this
private theorem not_twelve_269 (j : ℕ) :
    ArithmeticFunction.sigma 1 (7 * 269) ≠ 12 * j * 269 := by
  intro h
  have hs : ArithmeticFunction.sigma 1 (7 * 269) = 2160 := by
    rw [show 7 * 269 = (7 ^ 1) * ((269 ^ 1)) by norm_num]
    rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (7 ^ 1) ((269 ^ 1)))]
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 7)]
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 269)]
    norm_num
  have : 12 * 269 ∣ 2160 := by
    rw [hs] at h
    exact ⟨j, by rw [h]; ring⟩
  exact (by decide : ¬ 12 * 269 ∣ 2160) this
private theorem not_twelve_287 (j : ℕ) :
    ArithmeticFunction.sigma 1 (7 * 287) ≠ 12 * j * 287 := by
  intro h
  have hs : ArithmeticFunction.sigma 1 (7 * 287) = 2394 := by
    rw [show 7 * 287 = (7 ^ 2) * ((41 ^ 1)) by norm_num]
    rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (7 ^ 2) ((41 ^ 1)))]
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 7)]
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 41)]
    norm_num
  have : 12 * 287 ∣ 2394 := by
    rw [hs] at h
    exact ⟨j, by rw [h]; ring⟩
  exact (by decide : ¬ 12 * 287 ∣ 2394) this

private theorem t_mod_18 {t : ℕ} (ho : Odd t) (hr : t % 9 = 8) : t % 18 = 17 := by
  have h2 : t % 2 = 1 := Nat.odd_iff.mp ho
  omega

private theorem mem_small {t : ℕ} (ho : Odd t) (hr : t % 9 = 8) (hN : t ≤ 300) :
    t ∈ ({17, 35, 53, 71, 89, 107, 125, 143, 161, 179, 197, 215, 233, 251, 269, 287} : Finset ℕ) := by
  have hmod := t_mod_18 ho hr
  have eq : t = 18 * (t / 18) + 17 := by
    have := Nat.div_add_mod t 18
    omega
  generalize hkq : t / 18 = k
  have eqk : t = 18 * k + 17 := by omega
  have kle : k ≤ 15 := by
    have : 18 * k + 17 ≤ 300 := by omega
    omega
  subst t
  interval_cases k <;> decide

private theorem small_of_mem {t j : ℕ} (h : t ∈ ({17, 35, 53, 71, 89, 107, 125, 143, 161, 179, 197, 215, 233, 251, 269, 287} : Finset ℕ)) :
    sigma 1 (7 * t) ≠ 12 * j * t := by
  fin_cases h
  · exact not_twelve_17 j
  · exact not_twelve_35 j
  · exact not_twelve_53 j
  · exact not_twelve_71 j
  · exact not_twelve_89 j
  · exact not_twelve_107 j
  · exact not_twelve_125 j
  · exact not_twelve_143 j
  · exact not_twelve_161 j
  · exact not_twelve_179 j
  · exact not_twelve_197 j
  · exact not_twelve_215 j
  · exact not_twelve_233 j
  · exact not_twelve_251 j
  · exact not_twelve_269 j
  · exact not_twelve_287 j

/-- Odd t ≤ 300 congruent to 8 (mod 9) satisfy sigma(7t) ≠ 12jt. -/
def H1 : Prop :=
  ∀ t j : ℕ, Odd t → t % 9 = 8 → t ≤ 300 → sigma 1 (7 * t) ≠ 12 * j * t

/-- Odd t > 300 congruent to 8 (mod 9) satisfy sigma(7t) ≠ 12jt. -/
def H2 : Prop :=
  ∀ t j : ℕ, Odd t → t % 9 = 8 → 300 < t → sigma 1 (7 * t) ≠ 12 * j * t

theorem H1_holds : H1 := by
  intro t j ho hr hN
  exact small_of_mem (mem_small ho hr hN)

theorem main : H1 → H2 → OMA.R_oeis_a064807_R1_H2_R2.H2 := by
  intro h1 h2 t j ho hr
  rcases le_or_gt t 300 with hN | hN
  · exact h1 t j ho hr hN
  · exact h2 t j ho hr hN

end OMA.R_oeis_a064807_R1_H2_R2_H2_R1
