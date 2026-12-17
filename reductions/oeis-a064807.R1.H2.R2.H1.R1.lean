import OMAReductions.R_oeis_a064807_R1_H2_R2
import Mathlib

/-
  No odd m ≤ 300 with m ≡ 2 or 4 (mod 9) is even-abundancy multiperfect:
  sigma(m) never equals 2 * j * m.  The leftover is the same claim for m > 300.
-/

namespace OMA.R_oeis_a064807_R1_H2_R2_H1_R1

open ArithmeticFunction

private theorem not_even_abundant_11 (j : ℕ) :
    ArithmeticFunction.sigma 1 11 ≠ 2 * j * 11 := by
  intro h
  have hs : ArithmeticFunction.sigma 1 11 = 12 := by
    rw [show 11 = (11 ^ 1) by norm_num]
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 11)]
    norm_num
  have : 2 * 11 ∣ 12 := by
    rw [hs] at h
    exact ⟨j, by rw [h]; ring⟩
  exact (by decide : ¬ 2 * 11 ∣ 12) this
private theorem not_even_abundant_13 (j : ℕ) :
    ArithmeticFunction.sigma 1 13 ≠ 2 * j * 13 := by
  intro h
  have hs : ArithmeticFunction.sigma 1 13 = 14 := by
    rw [show 13 = (13 ^ 1) by norm_num]
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 13)]
    norm_num
  have : 2 * 13 ∣ 14 := by
    rw [hs] at h
    exact ⟨j, by rw [h]; ring⟩
  exact (by decide : ¬ 2 * 13 ∣ 14) this
private theorem not_even_abundant_29 (j : ℕ) :
    ArithmeticFunction.sigma 1 29 ≠ 2 * j * 29 := by
  intro h
  have hs : ArithmeticFunction.sigma 1 29 = 30 := by
    rw [show 29 = (29 ^ 1) by norm_num]
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 29)]
    norm_num
  have : 2 * 29 ∣ 30 := by
    rw [hs] at h
    exact ⟨j, by rw [h]; ring⟩
  exact (by decide : ¬ 2 * 29 ∣ 30) this
private theorem not_even_abundant_31 (j : ℕ) :
    ArithmeticFunction.sigma 1 31 ≠ 2 * j * 31 := by
  intro h
  have hs : ArithmeticFunction.sigma 1 31 = 32 := by
    rw [show 31 = (31 ^ 1) by norm_num]
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 31)]
    norm_num
  have : 2 * 31 ∣ 32 := by
    rw [hs] at h
    exact ⟨j, by rw [h]; ring⟩
  exact (by decide : ¬ 2 * 31 ∣ 32) this
private theorem not_even_abundant_47 (j : ℕ) :
    ArithmeticFunction.sigma 1 47 ≠ 2 * j * 47 := by
  intro h
  have hs : ArithmeticFunction.sigma 1 47 = 48 := by
    rw [show 47 = (47 ^ 1) by norm_num]
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 47)]
    norm_num
  have : 2 * 47 ∣ 48 := by
    rw [hs] at h
    exact ⟨j, by rw [h]; ring⟩
  exact (by decide : ¬ 2 * 47 ∣ 48) this
private theorem not_even_abundant_49 (j : ℕ) :
    ArithmeticFunction.sigma 1 49 ≠ 2 * j * 49 := by
  intro h
  have hs : ArithmeticFunction.sigma 1 49 = 57 := by
    rw [show 49 = (7 ^ 2) by norm_num]
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 7)]
    norm_num
  have : 2 * 49 ∣ 57 := by
    rw [hs] at h
    exact ⟨j, by rw [h]; ring⟩
  exact (by decide : ¬ 2 * 49 ∣ 57) this
private theorem not_even_abundant_65 (j : ℕ) :
    ArithmeticFunction.sigma 1 65 ≠ 2 * j * 65 := by
  intro h
  have hs : ArithmeticFunction.sigma 1 65 = 84 := by
    rw [show 65 = (5 ^ 1) * ((13 ^ 1)) by norm_num]
    rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (5 ^ 1) ((13 ^ 1)))]
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 5)]
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 13)]
    norm_num
  have : 2 * 65 ∣ 84 := by
    rw [hs] at h
    exact ⟨j, by rw [h]; ring⟩
  exact (by decide : ¬ 2 * 65 ∣ 84) this
private theorem not_even_abundant_67 (j : ℕ) :
    ArithmeticFunction.sigma 1 67 ≠ 2 * j * 67 := by
  intro h
  have hs : ArithmeticFunction.sigma 1 67 = 68 := by
    rw [show 67 = (67 ^ 1) by norm_num]
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 67)]
    norm_num
  have : 2 * 67 ∣ 68 := by
    rw [hs] at h
    exact ⟨j, by rw [h]; ring⟩
  exact (by decide : ¬ 2 * 67 ∣ 68) this
private theorem not_even_abundant_83 (j : ℕ) :
    ArithmeticFunction.sigma 1 83 ≠ 2 * j * 83 := by
  intro h
  have hs : ArithmeticFunction.sigma 1 83 = 84 := by
    rw [show 83 = (83 ^ 1) by norm_num]
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 83)]
    norm_num
  have : 2 * 83 ∣ 84 := by
    rw [hs] at h
    exact ⟨j, by rw [h]; ring⟩
  exact (by decide : ¬ 2 * 83 ∣ 84) this
private theorem not_even_abundant_85 (j : ℕ) :
    ArithmeticFunction.sigma 1 85 ≠ 2 * j * 85 := by
  intro h
  have hs : ArithmeticFunction.sigma 1 85 = 108 := by
    rw [show 85 = (5 ^ 1) * ((17 ^ 1)) by norm_num]
    rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (5 ^ 1) ((17 ^ 1)))]
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 5)]
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 17)]
    norm_num
  have : 2 * 85 ∣ 108 := by
    rw [hs] at h
    exact ⟨j, by rw [h]; ring⟩
  exact (by decide : ¬ 2 * 85 ∣ 108) this
private theorem not_even_abundant_101 (j : ℕ) :
    ArithmeticFunction.sigma 1 101 ≠ 2 * j * 101 := by
  intro h
  have hs : ArithmeticFunction.sigma 1 101 = 102 := by
    rw [show 101 = (101 ^ 1) by norm_num]
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 101)]
    norm_num
  have : 2 * 101 ∣ 102 := by
    rw [hs] at h
    exact ⟨j, by rw [h]; ring⟩
  exact (by decide : ¬ 2 * 101 ∣ 102) this
private theorem not_even_abundant_103 (j : ℕ) :
    ArithmeticFunction.sigma 1 103 ≠ 2 * j * 103 := by
  intro h
  have hs : ArithmeticFunction.sigma 1 103 = 104 := by
    rw [show 103 = (103 ^ 1) by norm_num]
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 103)]
    norm_num
  have : 2 * 103 ∣ 104 := by
    rw [hs] at h
    exact ⟨j, by rw [h]; ring⟩
  exact (by decide : ¬ 2 * 103 ∣ 104) this
private theorem not_even_abundant_119 (j : ℕ) :
    ArithmeticFunction.sigma 1 119 ≠ 2 * j * 119 := by
  intro h
  have hs : ArithmeticFunction.sigma 1 119 = 144 := by
    rw [show 119 = (7 ^ 1) * ((17 ^ 1)) by norm_num]
    rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (7 ^ 1) ((17 ^ 1)))]
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 7)]
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 17)]
    norm_num
  have : 2 * 119 ∣ 144 := by
    rw [hs] at h
    exact ⟨j, by rw [h]; ring⟩
  exact (by decide : ¬ 2 * 119 ∣ 144) this
private theorem not_even_abundant_121 (j : ℕ) :
    ArithmeticFunction.sigma 1 121 ≠ 2 * j * 121 := by
  intro h
  have hs : ArithmeticFunction.sigma 1 121 = 133 := by
    rw [show 121 = (11 ^ 2) by norm_num]
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 11)]
    norm_num
  have : 2 * 121 ∣ 133 := by
    rw [hs] at h
    exact ⟨j, by rw [h]; ring⟩
  exact (by decide : ¬ 2 * 121 ∣ 133) this
private theorem not_even_abundant_137 (j : ℕ) :
    ArithmeticFunction.sigma 1 137 ≠ 2 * j * 137 := by
  intro h
  have hs : ArithmeticFunction.sigma 1 137 = 138 := by
    rw [show 137 = (137 ^ 1) by norm_num]
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 137)]
    norm_num
  have : 2 * 137 ∣ 138 := by
    rw [hs] at h
    exact ⟨j, by rw [h]; ring⟩
  exact (by decide : ¬ 2 * 137 ∣ 138) this
private theorem not_even_abundant_139 (j : ℕ) :
    ArithmeticFunction.sigma 1 139 ≠ 2 * j * 139 := by
  intro h
  have hs : ArithmeticFunction.sigma 1 139 = 140 := by
    rw [show 139 = (139 ^ 1) by norm_num]
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 139)]
    norm_num
  have : 2 * 139 ∣ 140 := by
    rw [hs] at h
    exact ⟨j, by rw [h]; ring⟩
  exact (by decide : ¬ 2 * 139 ∣ 140) this
private theorem not_even_abundant_155 (j : ℕ) :
    ArithmeticFunction.sigma 1 155 ≠ 2 * j * 155 := by
  intro h
  have hs : ArithmeticFunction.sigma 1 155 = 192 := by
    rw [show 155 = (5 ^ 1) * ((31 ^ 1)) by norm_num]
    rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (5 ^ 1) ((31 ^ 1)))]
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 5)]
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 31)]
    norm_num
  have : 2 * 155 ∣ 192 := by
    rw [hs] at h
    exact ⟨j, by rw [h]; ring⟩
  exact (by decide : ¬ 2 * 155 ∣ 192) this
private theorem not_even_abundant_157 (j : ℕ) :
    ArithmeticFunction.sigma 1 157 ≠ 2 * j * 157 := by
  intro h
  have hs : ArithmeticFunction.sigma 1 157 = 158 := by
    rw [show 157 = (157 ^ 1) by norm_num]
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 157)]
    norm_num
  have : 2 * 157 ∣ 158 := by
    rw [hs] at h
    exact ⟨j, by rw [h]; ring⟩
  exact (by decide : ¬ 2 * 157 ∣ 158) this
private theorem not_even_abundant_173 (j : ℕ) :
    ArithmeticFunction.sigma 1 173 ≠ 2 * j * 173 := by
  intro h
  have hs : ArithmeticFunction.sigma 1 173 = 174 := by
    rw [show 173 = (173 ^ 1) by norm_num]
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 173)]
    norm_num
  have : 2 * 173 ∣ 174 := by
    rw [hs] at h
    exact ⟨j, by rw [h]; ring⟩
  exact (by decide : ¬ 2 * 173 ∣ 174) this
private theorem not_even_abundant_175 (j : ℕ) :
    ArithmeticFunction.sigma 1 175 ≠ 2 * j * 175 := by
  intro h
  have hs : ArithmeticFunction.sigma 1 175 = 248 := by
    rw [show 175 = (5 ^ 2) * ((7 ^ 1)) by norm_num]
    rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (5 ^ 2) ((7 ^ 1)))]
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 5)]
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 7)]
    norm_num
  have : 2 * 175 ∣ 248 := by
    rw [hs] at h
    exact ⟨j, by rw [h]; ring⟩
  exact (by decide : ¬ 2 * 175 ∣ 248) this
private theorem not_even_abundant_191 (j : ℕ) :
    ArithmeticFunction.sigma 1 191 ≠ 2 * j * 191 := by
  intro h
  have hs : ArithmeticFunction.sigma 1 191 = 192 := by
    rw [show 191 = (191 ^ 1) by norm_num]
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 191)]
    norm_num
  have : 2 * 191 ∣ 192 := by
    rw [hs] at h
    exact ⟨j, by rw [h]; ring⟩
  exact (by decide : ¬ 2 * 191 ∣ 192) this
private theorem not_even_abundant_193 (j : ℕ) :
    ArithmeticFunction.sigma 1 193 ≠ 2 * j * 193 := by
  intro h
  have hs : ArithmeticFunction.sigma 1 193 = 194 := by
    rw [show 193 = (193 ^ 1) by norm_num]
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 193)]
    norm_num
  have : 2 * 193 ∣ 194 := by
    rw [hs] at h
    exact ⟨j, by rw [h]; ring⟩
  exact (by decide : ¬ 2 * 193 ∣ 194) this
private theorem not_even_abundant_209 (j : ℕ) :
    ArithmeticFunction.sigma 1 209 ≠ 2 * j * 209 := by
  intro h
  have hs : ArithmeticFunction.sigma 1 209 = 240 := by
    rw [show 209 = (11 ^ 1) * ((19 ^ 1)) by norm_num]
    rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (11 ^ 1) ((19 ^ 1)))]
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 11)]
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 19)]
    norm_num
  have : 2 * 209 ∣ 240 := by
    rw [hs] at h
    exact ⟨j, by rw [h]; ring⟩
  exact (by decide : ¬ 2 * 209 ∣ 240) this
private theorem not_even_abundant_211 (j : ℕ) :
    ArithmeticFunction.sigma 1 211 ≠ 2 * j * 211 := by
  intro h
  have hs : ArithmeticFunction.sigma 1 211 = 212 := by
    rw [show 211 = (211 ^ 1) by norm_num]
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 211)]
    norm_num
  have : 2 * 211 ∣ 212 := by
    rw [hs] at h
    exact ⟨j, by rw [h]; ring⟩
  exact (by decide : ¬ 2 * 211 ∣ 212) this
private theorem not_even_abundant_227 (j : ℕ) :
    ArithmeticFunction.sigma 1 227 ≠ 2 * j * 227 := by
  intro h
  have hs : ArithmeticFunction.sigma 1 227 = 228 := by
    rw [show 227 = (227 ^ 1) by norm_num]
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 227)]
    norm_num
  have : 2 * 227 ∣ 228 := by
    rw [hs] at h
    exact ⟨j, by rw [h]; ring⟩
  exact (by decide : ¬ 2 * 227 ∣ 228) this
private theorem not_even_abundant_229 (j : ℕ) :
    ArithmeticFunction.sigma 1 229 ≠ 2 * j * 229 := by
  intro h
  have hs : ArithmeticFunction.sigma 1 229 = 230 := by
    rw [show 229 = (229 ^ 1) by norm_num]
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 229)]
    norm_num
  have : 2 * 229 ∣ 230 := by
    rw [hs] at h
    exact ⟨j, by rw [h]; ring⟩
  exact (by decide : ¬ 2 * 229 ∣ 230) this
private theorem not_even_abundant_245 (j : ℕ) :
    ArithmeticFunction.sigma 1 245 ≠ 2 * j * 245 := by
  intro h
  have hs : ArithmeticFunction.sigma 1 245 = 342 := by
    rw [show 245 = (5 ^ 1) * ((7 ^ 2)) by norm_num]
    rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (5 ^ 1) ((7 ^ 2)))]
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 5)]
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 7)]
    norm_num
  have : 2 * 245 ∣ 342 := by
    rw [hs] at h
    exact ⟨j, by rw [h]; ring⟩
  exact (by decide : ¬ 2 * 245 ∣ 342) this
private theorem not_even_abundant_247 (j : ℕ) :
    ArithmeticFunction.sigma 1 247 ≠ 2 * j * 247 := by
  intro h
  have hs : ArithmeticFunction.sigma 1 247 = 280 := by
    rw [show 247 = (13 ^ 1) * ((19 ^ 1)) by norm_num]
    rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (13 ^ 1) ((19 ^ 1)))]
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 13)]
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 19)]
    norm_num
  have : 2 * 247 ∣ 280 := by
    rw [hs] at h
    exact ⟨j, by rw [h]; ring⟩
  exact (by decide : ¬ 2 * 247 ∣ 280) this
private theorem not_even_abundant_263 (j : ℕ) :
    ArithmeticFunction.sigma 1 263 ≠ 2 * j * 263 := by
  intro h
  have hs : ArithmeticFunction.sigma 1 263 = 264 := by
    rw [show 263 = (263 ^ 1) by norm_num]
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 263)]
    norm_num
  have : 2 * 263 ∣ 264 := by
    rw [hs] at h
    exact ⟨j, by rw [h]; ring⟩
  exact (by decide : ¬ 2 * 263 ∣ 264) this
private theorem not_even_abundant_265 (j : ℕ) :
    ArithmeticFunction.sigma 1 265 ≠ 2 * j * 265 := by
  intro h
  have hs : ArithmeticFunction.sigma 1 265 = 324 := by
    rw [show 265 = (5 ^ 1) * ((53 ^ 1)) by norm_num]
    rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (5 ^ 1) ((53 ^ 1)))]
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 5)]
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 53)]
    norm_num
  have : 2 * 265 ∣ 324 := by
    rw [hs] at h
    exact ⟨j, by rw [h]; ring⟩
  exact (by decide : ¬ 2 * 265 ∣ 324) this
private theorem not_even_abundant_281 (j : ℕ) :
    ArithmeticFunction.sigma 1 281 ≠ 2 * j * 281 := by
  intro h
  have hs : ArithmeticFunction.sigma 1 281 = 282 := by
    rw [show 281 = (281 ^ 1) by norm_num]
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 281)]
    norm_num
  have : 2 * 281 ∣ 282 := by
    rw [hs] at h
    exact ⟨j, by rw [h]; ring⟩
  exact (by decide : ¬ 2 * 281 ∣ 282) this
private theorem not_even_abundant_283 (j : ℕ) :
    ArithmeticFunction.sigma 1 283 ≠ 2 * j * 283 := by
  intro h
  have hs : ArithmeticFunction.sigma 1 283 = 284 := by
    rw [show 283 = (283 ^ 1) by norm_num]
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 283)]
    norm_num
  have : 2 * 283 ∣ 284 := by
    rw [hs] at h
    exact ⟨j, by rw [h]; ring⟩
  exact (by decide : ¬ 2 * 283 ∣ 284) this
private theorem not_even_abundant_299 (j : ℕ) :
    ArithmeticFunction.sigma 1 299 ≠ 2 * j * 299 := by
  intro h
  have hs : ArithmeticFunction.sigma 1 299 = 336 := by
    rw [show 299 = (13 ^ 1) * ((23 ^ 1)) by norm_num]
    rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (13 ^ 1) ((23 ^ 1)))]
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 13)]
    rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 23)]
    norm_num
  have : 2 * 299 ∣ 336 := by
    rw [hs] at h
    exact ⟨j, by rw [h]; ring⟩
  exact (by decide : ¬ 2 * 299 ∣ 336) this

private theorem m_mod_18_of_2 {m : ℕ} (ho : Odd m) (hr : m % 9 = 2) : m % 18 = 11 := by
  have h2 : m % 2 = 1 := Nat.odd_iff.mp ho
  omega

private theorem m_mod_18_of_4 {m : ℕ} (ho : Odd m) (hr : m % 9 = 4) : m % 18 = 13 := by
  have h2 : m % 2 = 1 := Nat.odd_iff.mp ho
  omega

private theorem mem_small {m : ℕ} (ho : Odd m) (hr : m % 9 = 2 ∨ m % 9 = 4) (hN : m ≤ 300) :
    m ∈ ({11, 13, 29, 31, 47, 49, 65, 67, 83, 85, 101, 103, 119, 121, 137, 139, 155, 157, 173, 175, 191, 193, 209, 211, 227, 229, 245, 247, 263, 265, 281, 283, 299} : Finset ℕ) := by
  rcases hr with hr | hr
  · have hmod := m_mod_18_of_2 ho hr
    have eq : m = 18 * (m / 18) + 11 := by
      have := Nat.div_add_mod m 18
      omega
    generalize hkq : m / 18 = k
    have eqk : m = 18 * k + 11 := by omega
    have kle : k ≤ 16 := by
      have : 18 * k + 11 ≤ 300 := by omega
      omega
    subst m
    interval_cases k <;> decide
  · have hmod := m_mod_18_of_4 ho hr
    have eq : m = 18 * (m / 18) + 13 := by
      have := Nat.div_add_mod m 18
      omega
    generalize hkq : m / 18 = k
    have eqk : m = 18 * k + 13 := by omega
    have kle : k ≤ 15 := by
      have : 18 * k + 13 ≤ 300 := by omega
      omega
    subst m
    interval_cases k <;> decide

private theorem small_of_mem {m j : ℕ} (h : m ∈ ({11, 13, 29, 31, 47, 49, 65, 67, 83, 85, 101, 103, 119, 121, 137, 139, 155, 157, 173, 175, 191, 193, 209, 211, 227, 229, 245, 247, 263, 265, 281, 283, 299} : Finset ℕ)) :
    sigma 1 m ≠ 2 * j * m := by
  fin_cases h
  · exact not_even_abundant_11 j
  · exact not_even_abundant_13 j
  · exact not_even_abundant_29 j
  · exact not_even_abundant_31 j
  · exact not_even_abundant_47 j
  · exact not_even_abundant_49 j
  · exact not_even_abundant_65 j
  · exact not_even_abundant_67 j
  · exact not_even_abundant_83 j
  · exact not_even_abundant_85 j
  · exact not_even_abundant_101 j
  · exact not_even_abundant_103 j
  · exact not_even_abundant_119 j
  · exact not_even_abundant_121 j
  · exact not_even_abundant_137 j
  · exact not_even_abundant_139 j
  · exact not_even_abundant_155 j
  · exact not_even_abundant_157 j
  · exact not_even_abundant_173 j
  · exact not_even_abundant_175 j
  · exact not_even_abundant_191 j
  · exact not_even_abundant_193 j
  · exact not_even_abundant_209 j
  · exact not_even_abundant_211 j
  · exact not_even_abundant_227 j
  · exact not_even_abundant_229 j
  · exact not_even_abundant_245 j
  · exact not_even_abundant_247 j
  · exact not_even_abundant_263 j
  · exact not_even_abundant_265 j
  · exact not_even_abundant_281 j
  · exact not_even_abundant_283 j
  · exact not_even_abundant_299 j

/-- Odd m ≤ 300 congruent to 2 or 4 (mod 9) satisfy sigma(m) ≠ 2jm. -/
def H1 : Prop :=
  ∀ m j : ℕ, Odd m → (m % 9 = 2 ∨ m % 9 = 4) → m ≤ 300 → sigma 1 m ≠ 2 * j * m

/-- Odd m > 300 congruent to 2 or 4 (mod 9) satisfy sigma(m) ≠ 2jm. -/
def H2 : Prop :=
  ∀ m j : ℕ, Odd m → (m % 9 = 2 ∨ m % 9 = 4) → 300 < m → sigma 1 m ≠ 2 * j * m

theorem H1_holds : H1 := by
  intro m j ho hr hN
  exact small_of_mem (mem_small ho hr hN)

theorem main : H1 → H2 → OMA.R_oeis_a064807_R1_H2_R2.H1 := by
  intro h1 h2 m j ho hr
  rcases le_or_gt m 300 with hN | hN
  · exact h1 m j ho hr hN
  · exact h2 m j ho hr hN

end OMA.R_oeis_a064807_R1_H2_R2_H1_R1
