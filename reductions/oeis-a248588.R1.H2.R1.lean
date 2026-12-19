import OMAReductions.R_oeis_a248588_R1
import Mathlib

/-
  Every n with 100 < n ≤ 200 has an explicit positive m such that m + n divides
  the sum of divisors of m. The leftover is the same claim for every n > 200.
-/

namespace OMA.R_oeis_a248588_R1_H2_R1

open ArithmeticFunction

private theorem sigma_prime {p : ℕ} (hp : p.Prime) : sigma 1 p = p + 1 := by
  simpa [geom_sum_two] using (sigma_one_apply_prime_pow (i := 1) hp)

private theorem prime_2 : Nat.Prime 2 := by norm_num
private theorem prime_3 : Nat.Prime 3 := by norm_num
private theorem prime_5 : Nat.Prime 5 := by norm_num
private theorem prime_7 : Nat.Prime 7 := by norm_num
private theorem prime_11 : Nat.Prime 11 := by norm_num
private theorem prime_13 : Nat.Prime 13 := by norm_num
private theorem prime_17 : Nat.Prime 17 := by norm_num
private theorem prime_19 : Nat.Prime 19 := by norm_num
private theorem prime_23 : Nat.Prime 23 := by norm_num
private theorem prime_29 : Nat.Prime 29 := by norm_num
private theorem prime_31 : Nat.Prime 31 := by norm_num
private theorem prime_37 : Nat.Prime 37 := by norm_num
private theorem prime_41 : Nat.Prime 41 := by norm_num
private theorem prime_43 : Nat.Prime 43 := by norm_num
private theorem prime_53 : Nat.Prime 53 := by norm_num
private theorem prime_59 : Nat.Prime 59 := by norm_num
private theorem prime_61 : Nat.Prime 61 := by norm_num
private theorem prime_83 : Nat.Prime 83 := by norm_num
private theorem prime_89 : Nat.Prime 89 := by norm_num
private theorem prime_97 : Nat.Prime 97 := by norm_num
private theorem prime_101 : Nat.Prime 101 := by norm_num
private theorem prime_103 : Nat.Prime 103 := by norm_num
private theorem prime_107 : Nat.Prime 107 := by norm_num
private theorem prime_109 : Nat.Prime 109 := by norm_num
private theorem prime_113 : Nat.Prime 113 := by norm_num
private theorem prime_131 : Nat.Prime 131 := by norm_num
private theorem prime_137 : Nat.Prime 137 := by norm_num
private theorem prime_139 : Nat.Prime 139 := by norm_num
private theorem prime_149 : Nat.Prime 149 := by norm_num
private theorem prime_151 : Nat.Prime 151 := by norm_num
private theorem prime_157 : Nat.Prime 157 := by norm_num
private theorem prime_163 : Nat.Prime 163 := by norm_num
private theorem prime_167 : Nat.Prime 167 := by norm_num
private theorem prime_173 : Nat.Prime 173 := by norm_num
private theorem prime_179 : Nat.Prime 179 := by norm_num
private theorem prime_181 : Nat.Prime 181 := by norm_num
private theorem prime_193 : Nat.Prime 193 := by norm_num
private theorem prime_197 : Nat.Prime 197 := by norm_num

private theorem exists_101 :
    ∃ m : ℕ, 0 < m ∧ m + 101 ∣ sigma 1 m := by
  refine ⟨291, by decide, ?_⟩
  have hs : sigma 1 291 = 392 := by
    have hm : 291 = 3 * (97) := by decide
    rw [hm]
    have hcop0 : Nat.Coprime (3) (97) := by decide
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop0]
    rw [sigma_prime prime_3]
    rw [sigma_prime prime_97]
    try decide
  rw [hs]
  try decide
private theorem exists_102 :
    ∃ m : ℕ, 0 < m ∧ m + 102 ∣ sigma 1 m := by
  refine ⟨330, by decide, ?_⟩
  have hs : sigma 1 330 = 864 := by
    have hm : 330 = 2 * (3 * (5 * (11))) := by decide
    rw [hm]
    have hcop0 : Nat.Coprime (2) (3 * (5 * (11))) := by decide
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop0]
    have hcop1 : Nat.Coprime (3) (5 * (11)) := by decide
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop1]
    have hcop2 : Nat.Coprime (5) (11) := by decide
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop2]
    rw [sigma_prime prime_2]
    rw [sigma_prime prime_3]
    rw [sigma_prime prime_5]
    rw [sigma_prime prime_11]
    try decide
  rw [hs]
  try decide
private theorem exists_103 :
    ∃ m : ℕ, 0 < m ∧ m + 103 ∣ sigma 1 m := by
  refine ⟨485, by decide, ?_⟩
  have hs : sigma 1 485 = 588 := by
    have hm : 485 = 5 * (97) := by decide
    rw [hm]
    have hcop0 : Nat.Coprime (5) (97) := by decide
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop0]
    rw [sigma_prime prime_5]
    rw [sigma_prime prime_97]
    try decide
  rw [hs]
  try decide
private theorem exists_104 :
    ∃ m : ℕ, 0 < m ∧ m + 104 ∣ sigma 1 m := by
  refine ⟨202, by decide, ?_⟩
  have hs : sigma 1 202 = 306 := by
    have hm : 202 = 2 * (101) := by decide
    rw [hm]
    have hcop0 : Nat.Coprime (2) (101) := by decide
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop0]
    rw [sigma_prime prime_2]
    rw [sigma_prime prime_101]
    try decide
  rw [hs]
  try decide
private theorem exists_105 :
    ∃ m : ℕ, 0 < m ∧ m + 105 ∣ sigma 1 m := by
  refine ⟨135, by decide, ?_⟩
  have hs : sigma 1 135 = 240 := by
    have hm : 135 = 3 ^ 3 * (5) := by decide
    rw [hm]
    have hcop0 : Nat.Coprime (3 ^ 3) (5) := by decide
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop0]
    rw [sigma_one_apply_prime_pow prime_3]
    rw [sigma_prime prime_5]
    try decide
  rw [hs]
  try decide
private theorem exists_106 :
    ∃ m : ℕ, 0 < m ∧ m + 106 ∣ sigma 1 m := by
  refine ⟨80, by decide, ?_⟩
  have hs : sigma 1 80 = 186 := by
    have hm : 80 = 2 ^ 4 * (5) := by decide
    rw [hm]
    have hcop0 : Nat.Coprime (2 ^ 4) (5) := by decide
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop0]
    rw [sigma_one_apply_prime_pow prime_2]
    rw [sigma_prime prime_5]
    try decide
  rw [hs]
  try decide
private theorem exists_107 :
    ∃ m : ℕ, 0 < m ∧ m + 107 ∣ sigma 1 m := by
  refine ⟨309, by decide, ?_⟩
  have hs : sigma 1 309 = 416 := by
    have hm : 309 = 3 * (103) := by decide
    rw [hm]
    have hcop0 : Nat.Coprime (3) (103) := by decide
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop0]
    rw [sigma_prime prime_3]
    rw [sigma_prime prime_103]
    try decide
  rw [hs]
  try decide
private theorem exists_108 :
    ∃ m : ℕ, 0 < m ∧ m + 108 ∣ sigma 1 m := by
  refine ⟨60, by decide, ?_⟩
  have hs : sigma 1 60 = 168 := by
    have hm : 60 = 2 ^ 2 * (3 * (5)) := by decide
    rw [hm]
    have hcop0 : Nat.Coprime (2 ^ 2) (3 * (5)) := by decide
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop0]
    have hcop1 : Nat.Coprime (3) (5) := by decide
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop1]
    rw [sigma_one_apply_prime_pow prime_2]
    rw [sigma_prime prime_3]
    rw [sigma_prime prime_5]
    try decide
  rw [hs]
  try decide
private theorem exists_109 :
    ∃ m : ℕ, 0 < m ∧ m + 109 ∣ sigma 1 m := by
  refine ⟨325, by decide, ?_⟩
  have hs : sigma 1 325 = 434 := by
    have hm : 325 = 5 ^ 2 * (13) := by decide
    rw [hm]
    have hcop0 : Nat.Coprime (5 ^ 2) (13) := by decide
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop0]
    rw [sigma_one_apply_prime_pow prime_5]
    rw [sigma_prime prime_13]
    try decide
  rw [hs]
  try decide
private theorem exists_110 :
    ∃ m : ℕ, 0 < m ∧ m + 110 ∣ sigma 1 m := by
  refine ⟨214, by decide, ?_⟩
  have hs : sigma 1 214 = 324 := by
    have hm : 214 = 2 * (107) := by decide
    rw [hm]
    have hcop0 : Nat.Coprime (2) (107) := by decide
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop0]
    rw [sigma_prime prime_2]
    rw [sigma_prime prime_107]
    try decide
  rw [hs]
  try decide
private theorem exists_111 :
    ∃ m : ℕ, 0 < m ∧ m + 111 ∣ sigma 1 m := by
  refine ⟨321, by decide, ?_⟩
  have hs : sigma 1 321 = 432 := by
    have hm : 321 = 3 * (107) := by decide
    rw [hm]
    have hcop0 : Nat.Coprime (3) (107) := by decide
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop0]
    rw [sigma_prime prime_3]
    rw [sigma_prime prime_107]
    try decide
  rw [hs]
  try decide
private theorem exists_112 :
    ∃ m : ℕ, 0 < m ∧ m + 112 ∣ sigma 1 m := by
  refine ⟨218, by decide, ?_⟩
  have hs : sigma 1 218 = 330 := by
    have hm : 218 = 2 * (109) := by decide
    rw [hm]
    have hcop0 : Nat.Coprime (2) (109) := by decide
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop0]
    rw [sigma_prime prime_2]
    rw [sigma_prime prime_109]
    try decide
  rw [hs]
  try decide
private theorem exists_113 :
    ∃ m : ℕ, 0 < m ∧ m + 113 ∣ sigma 1 m := by
  refine ⟨327, by decide, ?_⟩
  have hs : sigma 1 327 = 440 := by
    have hm : 327 = 3 * (109) := by decide
    rw [hm]
    have hcop0 : Nat.Coprime (3) (109) := by decide
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop0]
    rw [sigma_prime prime_3]
    rw [sigma_prime prime_109]
    try decide
  rw [hs]
  try decide
private theorem exists_114 :
    ∃ m : ℕ, 0 < m ∧ m + 114 ∣ sigma 1 m := by
  refine ⟨102, by decide, ?_⟩
  have hs : sigma 1 102 = 216 := by
    have hm : 102 = 2 * (3 * (17)) := by decide
    rw [hm]
    have hcop0 : Nat.Coprime (2) (3 * (17)) := by decide
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop0]
    have hcop1 : Nat.Coprime (3) (17) := by decide
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop1]
    rw [sigma_prime prime_2]
    rw [sigma_prime prime_3]
    rw [sigma_prime prime_17]
    try decide
  rw [hs]
  try decide
private theorem exists_115 :
    ∃ m : ℕ, 0 < m ∧ m + 115 ∣ sigma 1 m := by
  refine ⟨545, by decide, ?_⟩
  have hs : sigma 1 545 = 660 := by
    have hm : 545 = 5 * (109) := by decide
    rw [hm]
    have hcop0 : Nat.Coprime (5) (109) := by decide
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop0]
    rw [sigma_prime prime_5]
    rw [sigma_prime prime_109]
    try decide
  rw [hs]
  try decide
private theorem exists_116 :
    ∃ m : ℕ, 0 < m ∧ m + 116 ∣ sigma 1 m := by
  refine ⟨226, by decide, ?_⟩
  have hs : sigma 1 226 = 342 := by
    have hm : 226 = 2 * (113) := by decide
    rw [hm]
    have hcop0 : Nat.Coprime (2) (113) := by decide
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop0]
    rw [sigma_prime prime_2]
    rw [sigma_prime prime_113]
    try decide
  rw [hs]
  try decide
private theorem exists_117 :
    ∃ m : ℕ, 0 < m ∧ m + 117 ∣ sigma 1 m := by
  refine ⟨100, by decide, ?_⟩
  have hs : sigma 1 100 = 217 := by
    have hm : 100 = 2 ^ 2 * (5 ^ 2) := by decide
    rw [hm]
    have hcop0 : Nat.Coprime (2 ^ 2) (5 ^ 2) := by decide
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop0]
    rw [sigma_one_apply_prime_pow prime_2]
    rw [sigma_one_apply_prime_pow prime_5]
    try decide
  rw [hs]
  try decide
private theorem exists_118 :
    ∃ m : ℕ, 0 < m ∧ m + 118 ∣ sigma 1 m := by
  refine ⟨148, by decide, ?_⟩
  have hs : sigma 1 148 = 266 := by
    have hm : 148 = 2 ^ 2 * (37) := by decide
    rw [hm]
    have hcop0 : Nat.Coprime (2 ^ 2) (37) := by decide
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop0]
    rw [sigma_one_apply_prime_pow prime_2]
    rw [sigma_prime prime_37]
    try decide
  rw [hs]
  try decide
private theorem exists_119 :
    ∃ m : ℕ, 0 < m ∧ m + 119 ∣ sigma 1 m := by
  refine ⟨565, by decide, ?_⟩
  have hs : sigma 1 565 = 684 := by
    have hm : 565 = 5 * (113) := by decide
    rw [hm]
    have hcop0 : Nat.Coprime (5) (113) := by decide
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop0]
    rw [sigma_prime prime_5]
    rw [sigma_prime prime_113]
    try decide
  rw [hs]
  try decide
private theorem exists_120 :
    ∃ m : ℕ, 0 < m ∧ m + 120 ∣ sigma 1 m := by
  refine ⟨636, by decide, ?_⟩
  have hs : sigma 1 636 = 1512 := by
    have hm : 636 = 2 ^ 2 * (3 * (53)) := by decide
    rw [hm]
    have hcop0 : Nat.Coprime (2 ^ 2) (3 * (53)) := by decide
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop0]
    have hcop1 : Nat.Coprime (3) (53) := by decide
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop1]
    rw [sigma_one_apply_prime_pow prime_2]
    rw [sigma_prime prime_3]
    rw [sigma_prime prime_53]
    try decide
  rw [hs]
  try decide
private theorem exists_121 :
    ∃ m : ℕ, 0 < m ∧ m + 121 ∣ sigma 1 m := by
  refine ⟨243, by decide, ?_⟩
  have hs : sigma 1 243 = 364 := by
    have hm : 243 = 3 ^ 5 := by decide
    rw [hm, sigma_one_apply_prime_pow prime_3]
    try decide
  rw [hs]
  try decide
private theorem exists_122 :
    ∃ m : ℕ, 0 < m ∧ m + 122 ∣ sigma 1 m := by
  refine ⟨130, by decide, ?_⟩
  have hs : sigma 1 130 = 252 := by
    have hm : 130 = 2 * (5 * (13)) := by decide
    rw [hm]
    have hcop0 : Nat.Coprime (2) (5 * (13)) := by decide
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop0]
    have hcop1 : Nat.Coprime (5) (13) := by decide
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop1]
    rw [sigma_prime prime_2]
    rw [sigma_prime prime_5]
    rw [sigma_prime prime_13]
    try decide
  rw [hs]
  try decide
private theorem exists_123 :
    ∃ m : ℕ, 0 < m ∧ m + 123 ∣ sigma 1 m := by
  refine ⟨72, by decide, ?_⟩
  have hs : sigma 1 72 = 195 := by
    have hm : 72 = 2 ^ 3 * (3 ^ 2) := by decide
    rw [hm]
    have hcop0 : Nat.Coprime (2 ^ 3) (3 ^ 2) := by decide
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop0]
    rw [sigma_one_apply_prime_pow prime_2]
    rw [sigma_one_apply_prime_pow prime_3]
    try decide
  rw [hs]
  try decide
private theorem exists_124 :
    ∃ m : ℕ, 0 < m ∧ m + 124 ∣ sigma 1 m := by
  refine ⟨896, by decide, ?_⟩
  have hs : sigma 1 896 = 2040 := by
    have hm : 896 = 2 ^ 7 * (7) := by decide
    rw [hm]
    have hcop0 : Nat.Coprime (2 ^ 7) (7) := by decide
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop0]
    rw [sigma_one_apply_prime_pow prime_2]
    rw [sigma_prime prime_7]
    try decide
  rw [hs]
  try decide
private theorem exists_125 :
    ∃ m : ℕ, 0 < m ∧ m + 125 ∣ sigma 1 m := by
  refine ⟨640, by decide, ?_⟩
  have hs : sigma 1 640 = 1530 := by
    have hm : 640 = 2 ^ 7 * (5) := by decide
    rw [hm]
    have hcop0 : Nat.Coprime (2 ^ 7) (5) := by decide
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop0]
    rw [sigma_one_apply_prime_pow prime_2]
    rw [sigma_prime prime_5]
    try decide
  rw [hs]
  try decide
private theorem exists_126 :
    ∃ m : ℕ, 0 < m ∧ m + 126 ∣ sigma 1 m := by
  refine ⟨114, by decide, ?_⟩
  have hs : sigma 1 114 = 240 := by
    have hm : 114 = 2 * (3 * (19)) := by decide
    rw [hm]
    have hcop0 : Nat.Coprime (2) (3 * (19)) := by decide
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop0]
    have hcop1 : Nat.Coprime (3) (19) := by decide
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop1]
    rw [sigma_prime prime_2]
    rw [sigma_prime prime_3]
    rw [sigma_prime prime_19]
    try decide
  rw [hs]
  try decide
private theorem exists_127 :
    ∃ m : ℕ, 0 < m ∧ m + 127 ∣ sigma 1 m := by
  refine ⟨128, by decide, ?_⟩
  have hs : sigma 1 128 = 255 := by
    have hm : 128 = 2 ^ 7 := by decide
    rw [hm, sigma_one_apply_prime_pow prime_2]
    try decide
  rw [hs]
  try decide
private theorem exists_128 :
    ∃ m : ℕ, 0 < m ∧ m + 128 ∣ sigma 1 m := by
  refine ⟨952, by decide, ?_⟩
  have hs : sigma 1 952 = 2160 := by
    have hm : 952 = 2 ^ 3 * (7 * (17)) := by decide
    rw [hm]
    have hcop0 : Nat.Coprime (2 ^ 3) (7 * (17)) := by decide
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop0]
    have hcop1 : Nat.Coprime (7) (17) := by decide
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop1]
    rw [sigma_one_apply_prime_pow prime_2]
    rw [sigma_prime prime_7]
    rw [sigma_prime prime_17]
    try decide
  rw [hs]
  try decide
private theorem exists_129 :
    ∃ m : ℕ, 0 < m ∧ m + 129 ∣ sigma 1 m := by
  refine ⟨261, by decide, ?_⟩
  have hs : sigma 1 261 = 390 := by
    have hm : 261 = 3 ^ 2 * (29) := by decide
    rw [hm]
    have hcop0 : Nat.Coprime (3 ^ 2) (29) := by decide
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop0]
    rw [sigma_one_apply_prime_pow prime_3]
    rw [sigma_prime prime_29]
    try decide
  rw [hs]
  try decide
private theorem exists_130 :
    ∃ m : ℕ, 0 < m ∧ m + 130 ∣ sigma 1 m := by
  refine ⟨164, by decide, ?_⟩
  have hs : sigma 1 164 = 294 := by
    have hm : 164 = 2 ^ 2 * (41) := by decide
    rw [hm]
    have hcop0 : Nat.Coprime (2 ^ 2) (41) := by decide
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop0]
    rw [sigma_one_apply_prime_pow prime_2]
    rw [sigma_prime prime_41]
    try decide
  rw [hs]
  try decide
private theorem exists_131 :
    ∃ m : ℕ, 0 < m ∧ m + 131 ∣ sigma 1 m := by
  refine ⟨189, by decide, ?_⟩
  have hs : sigma 1 189 = 320 := by
    have hm : 189 = 3 ^ 3 * (7) := by decide
    rw [hm]
    have hcop0 : Nat.Coprime (3 ^ 3) (7) := by decide
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop0]
    rw [sigma_one_apply_prime_pow prime_3]
    rw [sigma_prime prime_7]
    try decide
  rw [hs]
  try decide
private theorem exists_132 :
    ∃ m : ℕ, 0 < m ∧ m + 132 ∣ sigma 1 m := by
  refine ⟨240, by decide, ?_⟩
  have hs : sigma 1 240 = 744 := by
    have hm : 240 = 2 ^ 4 * (3 * (5)) := by decide
    rw [hm]
    have hcop0 : Nat.Coprime (2 ^ 4) (3 * (5)) := by decide
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop0]
    have hcop1 : Nat.Coprime (3) (5) := by decide
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop1]
    rw [sigma_one_apply_prime_pow prime_2]
    rw [sigma_prime prime_3]
    rw [sigma_prime prime_5]
    try decide
  rw [hs]
  try decide
private theorem exists_133 :
    ∃ m : ℕ, 0 < m ∧ m + 133 ∣ sigma 1 m := by
  refine ⟨425, by decide, ?_⟩
  have hs : sigma 1 425 = 558 := by
    have hm : 425 = 5 ^ 2 * (17) := by decide
    rw [hm]
    have hcop0 : Nat.Coprime (5 ^ 2) (17) := by decide
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop0]
    rw [sigma_one_apply_prime_pow prime_5]
    rw [sigma_prime prime_17]
    try decide
  rw [hs]
  try decide
private theorem exists_134 :
    ∃ m : ℕ, 0 < m ∧ m + 134 ∣ sigma 1 m := by
  refine ⟨136, by decide, ?_⟩
  have hs : sigma 1 136 = 270 := by
    have hm : 136 = 2 ^ 3 * (17) := by decide
    rw [hm]
    have hcop0 : Nat.Coprime (2 ^ 3) (17) := by decide
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop0]
    rw [sigma_one_apply_prime_pow prime_2]
    rw [sigma_prime prime_17]
    try decide
  rw [hs]
  try decide
private theorem exists_135 :
    ∃ m : ℕ, 0 < m ∧ m + 135 ∣ sigma 1 m := by
  refine ⟨393, by decide, ?_⟩
  have hs : sigma 1 393 = 528 := by
    have hm : 393 = 3 * (131) := by decide
    rw [hm]
    have hcop0 : Nat.Coprime (3) (131) := by decide
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop0]
    rw [sigma_prime prime_3]
    rw [sigma_prime prime_131]
    try decide
  rw [hs]
  try decide
private theorem exists_136 :
    ∃ m : ℕ, 0 < m ∧ m + 136 ∣ sigma 1 m := by
  refine ⟨112, by decide, ?_⟩
  have hs : sigma 1 112 = 248 := by
    have hm : 112 = 2 ^ 4 * (7) := by decide
    rw [hm]
    have hcop0 : Nat.Coprime (2 ^ 4) (7) := by decide
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop0]
    rw [sigma_one_apply_prime_pow prime_2]
    rw [sigma_prime prime_7]
    try decide
  rw [hs]
  try decide
private theorem exists_137 :
    ∃ m : ℕ, 0 < m ∧ m + 137 ∣ sigma 1 m := by
  refine ⟨279, by decide, ?_⟩
  have hs : sigma 1 279 = 416 := by
    have hm : 279 = 3 ^ 2 * (31) := by decide
    rw [hm]
    have hcop0 : Nat.Coprime (3 ^ 2) (31) := by decide
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop0]
    rw [sigma_one_apply_prime_pow prime_3]
    rw [sigma_prime prime_31]
    try decide
  rw [hs]
  try decide
private theorem exists_138 :
    ∃ m : ℕ, 0 < m ∧ m + 138 ∣ sigma 1 m := by
  refine ⟨510, by decide, ?_⟩
  have hs : sigma 1 510 = 1296 := by
    have hm : 510 = 2 * (3 * (5 * (17))) := by decide
    rw [hm]
    have hcop0 : Nat.Coprime (2) (3 * (5 * (17))) := by decide
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop0]
    have hcop1 : Nat.Coprime (3) (5 * (17)) := by decide
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop1]
    have hcop2 : Nat.Coprime (5) (17) := by decide
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop2]
    rw [sigma_prime prime_2]
    rw [sigma_prime prime_3]
    rw [sigma_prime prime_5]
    rw [sigma_prime prime_17]
    try decide
  rw [hs]
  try decide
private theorem exists_139 :
    ∃ m : ℕ, 0 < m ∧ m + 139 ∣ sigma 1 m := by
  refine ⟨917, by decide, ?_⟩
  have hs : sigma 1 917 = 1056 := by
    have hm : 917 = 7 * (131) := by decide
    rw [hm]
    have hcop0 : Nat.Coprime (7) (131) := by decide
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop0]
    rw [sigma_prime prime_7]
    rw [sigma_prime prime_131]
    try decide
  rw [hs]
  try decide
private theorem exists_140 :
    ∃ m : ℕ, 0 < m ∧ m + 140 ∣ sigma 1 m := by
  refine ⟨84, by decide, ?_⟩
  have hs : sigma 1 84 = 224 := by
    have hm : 84 = 2 ^ 2 * (3 * (7)) := by decide
    rw [hm]
    have hcop0 : Nat.Coprime (2 ^ 2) (3 * (7)) := by decide
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop0]
    have hcop1 : Nat.Coprime (3) (7) := by decide
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop1]
    rw [sigma_one_apply_prime_pow prime_2]
    rw [sigma_prime prime_3]
    rw [sigma_prime prime_7]
    try decide
  rw [hs]
  try decide
private theorem exists_141 :
    ∃ m : ℕ, 0 < m ∧ m + 141 ∣ sigma 1 m := by
  refine ⟨195, by decide, ?_⟩
  have hs : sigma 1 195 = 336 := by
    have hm : 195 = 3 * (5 * (13)) := by decide
    rw [hm]
    have hcop0 : Nat.Coprime (3) (5 * (13)) := by decide
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop0]
    have hcop1 : Nat.Coprime (5) (13) := by decide
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop1]
    rw [sigma_prime prime_3]
    rw [sigma_prime prime_5]
    rw [sigma_prime prime_13]
    try decide
  rw [hs]
  try decide
private theorem exists_142 :
    ∃ m : ℕ, 0 < m ∧ m + 142 ∣ sigma 1 m := by
  refine ⟨278, by decide, ?_⟩
  have hs : sigma 1 278 = 420 := by
    have hm : 278 = 2 * (139) := by decide
    rw [hm]
    have hcop0 : Nat.Coprime (2) (139) := by decide
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop0]
    rw [sigma_prime prime_2]
    rw [sigma_prime prime_139]
    try decide
  rw [hs]
  try decide
private theorem exists_143 :
    ∃ m : ℕ, 0 < m ∧ m + 143 ∣ sigma 1 m := by
  refine ⟨417, by decide, ?_⟩
  have hs : sigma 1 417 = 560 := by
    have hm : 417 = 3 * (139) := by decide
    rw [hm]
    have hcop0 : Nat.Coprime (3) (139) := by decide
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop0]
    rw [sigma_prime prime_3]
    rw [sigma_prime prime_139]
    try decide
  rw [hs]
  try decide
private theorem exists_144 :
    ∃ m : ℕ, 0 < m ∧ m + 144 ∣ sigma 1 m := by
  refine ⟨90, by decide, ?_⟩
  have hs : sigma 1 90 = 234 := by
    have hm : 90 = 2 * (3 ^ 2 * (5)) := by decide
    rw [hm]
    have hcop0 : Nat.Coprime (2) (3 ^ 2 * (5)) := by decide
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop0]
    have hcop1 : Nat.Coprime (3 ^ 2) (5) := by decide
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop1]
    rw [sigma_prime prime_2]
    rw [sigma_one_apply_prime_pow prime_3]
    rw [sigma_prime prime_5]
    try decide
  rw [hs]
  try decide
private theorem exists_145 :
    ∃ m : ℕ, 0 < m ∧ m + 145 ∣ sigma 1 m := by
  refine ⟨475, by decide, ?_⟩
  have hs : sigma 1 475 = 620 := by
    have hm : 475 = 5 ^ 2 * (19) := by decide
    rw [hm]
    have hcop0 : Nat.Coprime (5 ^ 2) (19) := by decide
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop0]
    rw [sigma_one_apply_prime_pow prime_5]
    rw [sigma_prime prime_19]
    try decide
  rw [hs]
  try decide
private theorem exists_146 :
    ∃ m : ℕ, 0 < m ∧ m + 146 ∣ sigma 1 m := by
  refine ⟨2590, by decide, ?_⟩
  have hs : sigma 1 2590 = 5472 := by
    have hm : 2590 = 2 * (5 * (7 * (37))) := by decide
    rw [hm]
    have hcop0 : Nat.Coprime (2) (5 * (7 * (37))) := by decide
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop0]
    have hcop1 : Nat.Coprime (5) (7 * (37)) := by decide
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop1]
    have hcop2 : Nat.Coprime (7) (37) := by decide
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop2]
    rw [sigma_prime prime_2]
    rw [sigma_prime prime_5]
    rw [sigma_prime prime_7]
    rw [sigma_prime prime_37]
    try decide
  rw [hs]
  try decide
private theorem exists_147 :
    ∃ m : ℕ, 0 < m ∧ m + 147 ∣ sigma 1 m := by
  refine ⟨973, by decide, ?_⟩
  have hs : sigma 1 973 = 1120 := by
    have hm : 973 = 7 * (139) := by decide
    rw [hm]
    have hcop0 : Nat.Coprime (7) (139) := by decide
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop0]
    rw [sigma_prime prime_7]
    rw [sigma_prime prime_139]
    try decide
  rw [hs]
  try decide
private theorem exists_148 :
    ∃ m : ℕ, 0 < m ∧ m + 148 ∣ sigma 1 m := by
  refine ⟨152, by decide, ?_⟩
  have hs : sigma 1 152 = 300 := by
    have hm : 152 = 2 ^ 3 * (19) := by decide
    rw [hm]
    have hcop0 : Nat.Coprime (2 ^ 3) (19) := by decide
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop0]
    rw [sigma_one_apply_prime_pow prime_2]
    rw [sigma_prime prime_19]
    try decide
  rw [hs]
  try decide
private theorem exists_149 :
    ∃ m : ℕ, 0 < m ∧ m + 149 ∣ sigma 1 m := by
  refine ⟨1507, by decide, ?_⟩
  have hs : sigma 1 1507 = 1656 := by
    have hm : 1507 = 11 * (137) := by decide
    rw [hm]
    have hcop0 : Nat.Coprime (11) (137) := by decide
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop0]
    rw [sigma_prime prime_11]
    rw [sigma_prime prime_137]
    try decide
  rw [hs]
  try decide
private theorem exists_150 :
    ∃ m : ℕ, 0 < m ∧ m + 150 ∣ sigma 1 m := by
  refine ⟨138, by decide, ?_⟩
  have hs : sigma 1 138 = 288 := by
    have hm : 138 = 2 * (3 * (23)) := by decide
    rw [hm]
    have hcop0 : Nat.Coprime (2) (3 * (23)) := by decide
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop0]
    have hcop1 : Nat.Coprime (3) (23) := by decide
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop1]
    rw [sigma_prime prime_2]
    rw [sigma_prime prime_3]
    rw [sigma_prime prime_23]
    try decide
  rw [hs]
  try decide
private theorem exists_151 :
    ∃ m : ℕ, 0 < m ∧ m + 151 ∣ sigma 1 m := by
  refine ⟨1529, by decide, ?_⟩
  have hs : sigma 1 1529 = 1680 := by
    have hm : 1529 = 11 * (139) := by decide
    rw [hm]
    have hcop0 : Nat.Coprime (11) (139) := by decide
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop0]
    rw [sigma_prime prime_11]
    rw [sigma_prime prime_139]
    try decide
  rw [hs]
  try decide
private theorem exists_152 :
    ∃ m : ℕ, 0 < m ∧ m + 152 ∣ sigma 1 m := by
  refine ⟨298, by decide, ?_⟩
  have hs : sigma 1 298 = 450 := by
    have hm : 298 = 2 * (149) := by decide
    rw [hm]
    have hcop0 : Nat.Coprime (2) (149) := by decide
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop0]
    rw [sigma_prime prime_2]
    rw [sigma_prime prime_149]
    try decide
  rw [hs]
  try decide
private theorem exists_153 :
    ∃ m : ℕ, 0 < m ∧ m + 153 ∣ sigma 1 m := by
  refine ⟨231, by decide, ?_⟩
  have hs : sigma 1 231 = 384 := by
    have hm : 231 = 3 * (7 * (11)) := by decide
    rw [hm]
    have hcop0 : Nat.Coprime (3) (7 * (11)) := by decide
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop0]
    have hcop1 : Nat.Coprime (7) (11) := by decide
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop1]
    rw [sigma_prime prime_3]
    rw [sigma_prime prime_7]
    rw [sigma_prime prime_11]
    try decide
  rw [hs]
  try decide
private theorem exists_154 :
    ∃ m : ℕ, 0 < m ∧ m + 154 ∣ sigma 1 m := by
  refine ⟨170, by decide, ?_⟩
  have hs : sigma 1 170 = 324 := by
    have hm : 170 = 2 * (5 * (17)) := by decide
    rw [hm]
    have hcop0 : Nat.Coprime (2) (5 * (17)) := by decide
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop0]
    have hcop1 : Nat.Coprime (5) (17) := by decide
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop1]
    rw [sigma_prime prime_2]
    rw [sigma_prime prime_5]
    rw [sigma_prime prime_17]
    try decide
  rw [hs]
  try decide
private theorem exists_155 :
    ∃ m : ℕ, 0 < m ∧ m + 155 ∣ sigma 1 m := by
  refine ⟨453, by decide, ?_⟩
  have hs : sigma 1 453 = 608 := by
    have hm : 453 = 3 * (151) := by decide
    rw [hm]
    have hcop0 : Nat.Coprime (3) (151) := by decide
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop0]
    rw [sigma_prime prime_3]
    rw [sigma_prime prime_151]
    try decide
  rw [hs]
  try decide
private theorem exists_156 :
    ∃ m : ℕ, 0 < m ∧ m + 156 ∣ sigma 1 m := by
  refine ⟨96, by decide, ?_⟩
  have hs : sigma 1 96 = 252 := by
    have hm : 96 = 2 ^ 5 * (3) := by decide
    rw [hm]
    have hcop0 : Nat.Coprime (2 ^ 5) (3) := by decide
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop0]
    rw [sigma_one_apply_prime_pow prime_2]
    rw [sigma_prime prime_3]
    try decide
  rw [hs]
  try decide
private theorem exists_157 :
    ∃ m : ℕ, 0 < m ∧ m + 157 ∣ sigma 1 m := by
  refine ⟨242, by decide, ?_⟩
  have hs : sigma 1 242 = 399 := by
    have hm : 242 = 2 * (11 ^ 2) := by decide
    rw [hm]
    have hcop0 : Nat.Coprime (2) (11 ^ 2) := by decide
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop0]
    rw [sigma_prime prime_2]
    rw [sigma_one_apply_prime_pow prime_11]
    try decide
  rw [hs]
  try decide
private theorem exists_158 :
    ∃ m : ℕ, 0 < m ∧ m + 158 ∣ sigma 1 m := by
  refine ⟨2740, by decide, ?_⟩
  have hs : sigma 1 2740 = 5796 := by
    have hm : 2740 = 2 ^ 2 * (5 * (137)) := by decide
    rw [hm]
    have hcop0 : Nat.Coprime (2 ^ 2) (5 * (137)) := by decide
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop0]
    have hcop1 : Nat.Coprime (5) (137) := by decide
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop1]
    rw [sigma_one_apply_prime_pow prime_2]
    rw [sigma_prime prime_5]
    rw [sigma_prime prime_137]
    try decide
  rw [hs]
  try decide
private theorem exists_159 :
    ∃ m : ℕ, 0 < m ∧ m + 159 ∣ sigma 1 m := by
  refine ⟨1057, by decide, ?_⟩
  have hs : sigma 1 1057 = 1216 := by
    have hm : 1057 = 7 * (151) := by decide
    rw [hm]
    have hcop0 : Nat.Coprime (7) (151) := by decide
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop0]
    rw [sigma_prime prime_7]
    rw [sigma_prime prime_151]
    try decide
  rw [hs]
  try decide
private theorem exists_160 :
    ∃ m : ℕ, 0 < m ∧ m + 160 ∣ sigma 1 m := by
  refine ⟨314, by decide, ?_⟩
  have hs : sigma 1 314 = 474 := by
    have hm : 314 = 2 * (157) := by decide
    rw [hm]
    have hcop0 : Nat.Coprime (2) (157) := by decide
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop0]
    rw [sigma_prime prime_2]
    rw [sigma_prime prime_157]
    try decide
  rw [hs]
  try decide
private theorem exists_161 :
    ∃ m : ℕ, 0 < m ∧ m + 161 ∣ sigma 1 m := by
  refine ⟨333, by decide, ?_⟩
  have hs : sigma 1 333 = 494 := by
    have hm : 333 = 3 ^ 2 * (37) := by decide
    rw [hm]
    have hcop0 : Nat.Coprime (3 ^ 2) (37) := by decide
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop0]
    rw [sigma_one_apply_prime_pow prime_3]
    rw [sigma_prime prime_37]
    try decide
  rw [hs]
  try decide
private theorem exists_162 :
    ∃ m : ℕ, 0 < m ∧ m + 162 ∣ sigma 1 m := by
  refine ⟨798, by decide, ?_⟩
  have hs : sigma 1 798 = 1920 := by
    have hm : 798 = 2 * (3 * (7 * (19))) := by decide
    rw [hm]
    have hcop0 : Nat.Coprime (2) (3 * (7 * (19))) := by decide
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop0]
    have hcop1 : Nat.Coprime (3) (7 * (19)) := by decide
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop1]
    have hcop2 : Nat.Coprime (7) (19) := by decide
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop2]
    rw [sigma_prime prime_2]
    rw [sigma_prime prime_3]
    rw [sigma_prime prime_7]
    rw [sigma_prime prime_19]
    try decide
  rw [hs]
  try decide
private theorem exists_163 :
    ∃ m : ℕ, 0 < m ∧ m + 163 ∣ sigma 1 m := by
  refine ⟨785, by decide, ?_⟩
  have hs : sigma 1 785 = 948 := by
    have hm : 785 = 5 * (157) := by decide
    rw [hm]
    have hcop0 : Nat.Coprime (5) (157) := by decide
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop0]
    rw [sigma_prime prime_5]
    rw [sigma_prime prime_157]
    try decide
  rw [hs]
  try decide
private theorem exists_164 :
    ∃ m : ℕ, 0 < m ∧ m + 164 ∣ sigma 1 m := by
  refine ⟨3256, by decide, ?_⟩
  have hs : sigma 1 3256 = 6840 := by
    have hm : 3256 = 2 ^ 3 * (11 * (37)) := by decide
    rw [hm]
    have hcop0 : Nat.Coprime (2 ^ 3) (11 * (37)) := by decide
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop0]
    have hcop1 : Nat.Coprime (11) (37) := by decide
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop1]
    rw [sigma_one_apply_prime_pow prime_2]
    rw [sigma_prime prime_11]
    rw [sigma_prime prime_37]
    try decide
  rw [hs]
  try decide
private theorem exists_165 :
    ∃ m : ℕ, 0 < m ∧ m + 165 ∣ sigma 1 m := by
  refine ⟨1099, by decide, ?_⟩
  have hs : sigma 1 1099 = 1264 := by
    have hm : 1099 = 7 * (157) := by decide
    rw [hm]
    have hcop0 : Nat.Coprime (7) (157) := by decide
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop0]
    rw [sigma_prime prime_7]
    rw [sigma_prime prime_157]
    try decide
  rw [hs]
  try decide
private theorem exists_166 :
    ∃ m : ℕ, 0 < m ∧ m + 166 ∣ sigma 1 m := by
  refine ⟨212, by decide, ?_⟩
  have hs : sigma 1 212 = 378 := by
    have hm : 212 = 2 ^ 2 * (53) := by decide
    rw [hm]
    have hcop0 : Nat.Coprime (2 ^ 2) (53) := by decide
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop0]
    rw [sigma_one_apply_prime_pow prime_2]
    rw [sigma_prime prime_53]
    try decide
  rw [hs]
  try decide
private theorem exists_167 :
    ∃ m : ℕ, 0 < m ∧ m + 167 ∣ sigma 1 m := by
  refine ⟨489, by decide, ?_⟩
  have hs : sigma 1 489 = 656 := by
    have hm : 489 = 3 * (163) := by decide
    rw [hm]
    have hcop0 : Nat.Coprime (3) (163) := by decide
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop0]
    rw [sigma_prime prime_3]
    rw [sigma_prime prime_163]
    try decide
  rw [hs]
  try decide
private theorem exists_168 :
    ∃ m : ℕ, 0 < m ∧ m + 168 ∣ sigma 1 m := by
  refine ⟨552, by decide, ?_⟩
  have hs : sigma 1 552 = 1440 := by
    have hm : 552 = 2 ^ 3 * (3 * (23)) := by decide
    rw [hm]
    have hcop0 : Nat.Coprime (2 ^ 3) (3 * (23)) := by decide
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop0]
    have hcop1 : Nat.Coprime (3) (23) := by decide
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop1]
    rw [sigma_one_apply_prime_pow prime_2]
    rw [sigma_prime prime_3]
    rw [sigma_prime prime_23]
    try decide
  rw [hs]
  try decide
private theorem exists_169 :
    ∃ m : ℕ, 0 < m ∧ m + 169 ∣ sigma 1 m := by
  refine ⟨363, by decide, ?_⟩
  have hs : sigma 1 363 = 532 := by
    have hm : 363 = 3 * (11 ^ 2) := by decide
    rw [hm]
    have hcop0 : Nat.Coprime (3) (11 ^ 2) := by decide
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop0]
    rw [sigma_prime prime_3]
    rw [sigma_one_apply_prime_pow prime_11]
    try decide
  rw [hs]
  try decide
private theorem exists_170 :
    ∃ m : ℕ, 0 < m ∧ m + 170 ∣ sigma 1 m := by
  refine ⟨190, by decide, ?_⟩
  have hs : sigma 1 190 = 360 := by
    have hm : 190 = 2 * (5 * (19)) := by decide
    rw [hm]
    have hcop0 : Nat.Coprime (2) (5 * (19)) := by decide
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop0]
    have hcop1 : Nat.Coprime (5) (19) := by decide
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop1]
    rw [sigma_prime prime_2]
    rw [sigma_prime prime_5]
    rw [sigma_prime prime_19]
    try decide
  rw [hs]
  try decide
private theorem exists_171 :
    ∃ m : ℕ, 0 < m ∧ m + 171 ∣ sigma 1 m := by
  refine ⟨501, by decide, ?_⟩
  have hs : sigma 1 501 = 672 := by
    have hm : 501 = 3 * (167) := by decide
    rw [hm]
    have hcop0 : Nat.Coprime (3) (167) := by decide
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop0]
    rw [sigma_prime prime_3]
    rw [sigma_prime prime_167]
    try decide
  rw [hs]
  try decide
private theorem exists_172 :
    ∃ m : ℕ, 0 < m ∧ m + 172 ∣ sigma 1 m := by
  refine ⟨108, by decide, ?_⟩
  have hs : sigma 1 108 = 280 := by
    have hm : 108 = 2 ^ 2 * (3 ^ 3) := by decide
    rw [hm]
    have hcop0 : Nat.Coprime (2 ^ 2) (3 ^ 3) := by decide
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop0]
    rw [sigma_one_apply_prime_pow prime_2]
    rw [sigma_one_apply_prime_pow prime_3]
    try decide
  rw [hs]
  try decide
private theorem exists_173 :
    ∃ m : ℕ, 0 < m ∧ m + 173 ∣ sigma 1 m := by
  refine ⟨835, by decide, ?_⟩
  have hs : sigma 1 835 = 1008 := by
    have hm : 835 = 5 * (167) := by decide
    rw [hm]
    have hcop0 : Nat.Coprime (5) (167) := by decide
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop0]
    rw [sigma_prime prime_5]
    rw [sigma_prime prime_167]
    try decide
  rw [hs]
  try decide
private theorem exists_174 :
    ∃ m : ℕ, 0 < m ∧ m + 174 ∣ sigma 1 m := by
  refine ⟨690, by decide, ?_⟩
  have hs : sigma 1 690 = 1728 := by
    have hm : 690 = 2 * (3 * (5 * (23))) := by decide
    rw [hm]
    have hcop0 : Nat.Coprime (2) (3 * (5 * (23))) := by decide
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop0]
    have hcop1 : Nat.Coprime (3) (5 * (23)) := by decide
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop1]
    have hcop2 : Nat.Coprime (5) (23) := by decide
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop2]
    rw [sigma_prime prime_2]
    rw [sigma_prime prime_3]
    rw [sigma_prime prime_5]
    rw [sigma_prime prime_23]
    try decide
  rw [hs]
  try decide
private theorem exists_175 :
    ∃ m : ℕ, 0 < m ∧ m + 175 ∣ sigma 1 m := by
  refine ⟨273, by decide, ?_⟩
  have hs : sigma 1 273 = 448 := by
    have hm : 273 = 3 * (7 * (13)) := by decide
    rw [hm]
    have hcop0 : Nat.Coprime (3) (7 * (13)) := by decide
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop0]
    have hcop1 : Nat.Coprime (7) (13) := by decide
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop1]
    rw [sigma_prime prime_3]
    rw [sigma_prime prime_7]
    rw [sigma_prime prime_13]
    try decide
  rw [hs]
  try decide
private theorem exists_176 :
    ∃ m : ℕ, 0 < m ∧ m + 176 ∣ sigma 1 m := by
  refine ⟨184, by decide, ?_⟩
  have hs : sigma 1 184 = 360 := by
    have hm : 184 = 2 ^ 3 * (23) := by decide
    rw [hm]
    have hcop0 : Nat.Coprime (2 ^ 3) (23) := by decide
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop0]
    rw [sigma_one_apply_prime_pow prime_2]
    rw [sigma_prime prime_23]
    try decide
  rw [hs]
  try decide
private theorem exists_177 :
    ∃ m : ℕ, 0 < m ∧ m + 177 ∣ sigma 1 m := by
  refine ⟨255, by decide, ?_⟩
  have hs : sigma 1 255 = 432 := by
    have hm : 255 = 3 * (5 * (17)) := by decide
    rw [hm]
    have hcop0 : Nat.Coprime (3) (5 * (17)) := by decide
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop0]
    have hcop1 : Nat.Coprime (5) (17) := by decide
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop1]
    rw [sigma_prime prime_3]
    rw [sigma_prime prime_5]
    rw [sigma_prime prime_17]
    try decide
  rw [hs]
  try decide
private theorem exists_178 :
    ∃ m : ℕ, 0 < m ∧ m + 178 ∣ sigma 1 m := by
  refine ⟨225, by decide, ?_⟩
  have hs : sigma 1 225 = 403 := by
    have hm : 225 = 3 ^ 2 * (5 ^ 2) := by decide
    rw [hm]
    have hcop0 : Nat.Coprime (3 ^ 2) (5 ^ 2) := by decide
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop0]
    rw [sigma_one_apply_prime_pow prime_3]
    rw [sigma_one_apply_prime_pow prime_5]
    try decide
  rw [hs]
  try decide
private theorem exists_179 :
    ∃ m : ℕ, 0 < m ∧ m + 179 ∣ sigma 1 m := by
  refine ⟨865, by decide, ?_⟩
  have hs : sigma 1 865 = 1044 := by
    have hm : 865 = 5 * (173) := by decide
    rw [hm]
    have hcop0 : Nat.Coprime (5) (173) := by decide
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop0]
    rw [sigma_prime prime_5]
    rw [sigma_prime prime_173]
    try decide
  rw [hs]
  try decide
private theorem exists_180 :
    ∃ m : ℕ, 0 < m ∧ m + 180 ∣ sigma 1 m := by
  refine ⟨996, by decide, ?_⟩
  have hs : sigma 1 996 = 2352 := by
    have hm : 996 = 2 ^ 2 * (3 * (83)) := by decide
    rw [hm]
    have hcop0 : Nat.Coprime (2 ^ 2) (3 * (83)) := by decide
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop0]
    have hcop1 : Nat.Coprime (3) (83) := by decide
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop1]
    rw [sigma_one_apply_prime_pow prime_2]
    rw [sigma_prime prime_3]
    rw [sigma_prime prime_83]
    try decide
  rw [hs]
  try decide
private theorem exists_181 :
    ∃ m : ℕ, 0 < m ∧ m + 181 ∣ sigma 1 m := by
  refine ⟨1211, by decide, ?_⟩
  have hs : sigma 1 1211 = 1392 := by
    have hm : 1211 = 7 * (173) := by decide
    rw [hm]
    have hcop0 : Nat.Coprime (7) (173) := by decide
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop0]
    rw [sigma_prime prime_7]
    rw [sigma_prime prime_173]
    try decide
  rw [hs]
  try decide
private theorem exists_182 :
    ∃ m : ℕ, 0 < m ∧ m + 182 ∣ sigma 1 m := by
  refine ⟨358, by decide, ?_⟩
  have hs : sigma 1 358 = 540 := by
    have hm : 358 = 2 * (179) := by decide
    rw [hm]
    have hcop0 : Nat.Coprime (2) (179) := by decide
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop0]
    rw [sigma_prime prime_2]
    rw [sigma_prime prime_179]
    try decide
  rw [hs]
  try decide
private theorem exists_183 :
    ∃ m : ℕ, 0 < m ∧ m + 183 ∣ sigma 1 m := by
  refine ⟨297, by decide, ?_⟩
  have hs : sigma 1 297 = 480 := by
    have hm : 297 = 3 ^ 3 * (11) := by decide
    rw [hm]
    have hcop0 : Nat.Coprime (3 ^ 3) (11) := by decide
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop0]
    rw [sigma_one_apply_prime_pow prime_3]
    rw [sigma_prime prime_11]
    try decide
  rw [hs]
  try decide
private theorem exists_184 :
    ∃ m : ℕ, 0 < m ∧ m + 184 ∣ sigma 1 m := by
  refine ⟨236, by decide, ?_⟩
  have hs : sigma 1 236 = 420 := by
    have hm : 236 = 2 ^ 2 * (59) := by decide
    rw [hm]
    have hcop0 : Nat.Coprime (2 ^ 2) (59) := by decide
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop0]
    rw [sigma_one_apply_prime_pow prime_2]
    rw [sigma_prime prime_59]
    try decide
  rw [hs]
  try decide
private theorem exists_185 :
    ∃ m : ℕ, 0 < m ∧ m + 185 ∣ sigma 1 m := by
  refine ⟨387, by decide, ?_⟩
  have hs : sigma 1 387 = 572 := by
    have hm : 387 = 3 ^ 2 * (43) := by decide
    rw [hm]
    have hcop0 : Nat.Coprime (3 ^ 2) (43) := by decide
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop0]
    rw [sigma_one_apply_prime_pow prime_3]
    rw [sigma_prime prime_43]
    try decide
  rw [hs]
  try decide
private theorem exists_186 :
    ∃ m : ℕ, 0 < m ∧ m + 186 ∣ sigma 1 m := by
  refine ⟨126, by decide, ?_⟩
  have hs : sigma 1 126 = 312 := by
    have hm : 126 = 2 * (3 ^ 2 * (7)) := by decide
    rw [hm]
    have hcop0 : Nat.Coprime (2) (3 ^ 2 * (7)) := by decide
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop0]
    have hcop1 : Nat.Coprime (3 ^ 2) (7) := by decide
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop1]
    rw [sigma_prime prime_2]
    rw [sigma_one_apply_prime_pow prime_3]
    rw [sigma_prime prime_7]
    try decide
  rw [hs]
  try decide
private theorem exists_187 :
    ∃ m : ℕ, 0 < m ∧ m + 187 ∣ sigma 1 m := by
  refine ⟨905, by decide, ?_⟩
  have hs : sigma 1 905 = 1092 := by
    have hm : 905 = 5 * (181) := by decide
    rw [hm]
    have hcop0 : Nat.Coprime (5) (181) := by decide
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop0]
    rw [sigma_prime prime_5]
    rw [sigma_prime prime_181]
    try decide
  rw [hs]
  try decide
private theorem exists_188 :
    ∃ m : ℕ, 0 < m ∧ m + 188 ∣ sigma 1 m := by
  refine ⟨432, by decide, ?_⟩
  have hs : sigma 1 432 = 1240 := by
    have hm : 432 = 2 ^ 4 * (3 ^ 3) := by decide
    rw [hm]
    have hcop0 : Nat.Coprime (2 ^ 4) (3 ^ 3) := by decide
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop0]
    rw [sigma_one_apply_prime_pow prime_2]
    rw [sigma_one_apply_prime_pow prime_3]
    try decide
  rw [hs]
  try decide
private theorem exists_189 :
    ∃ m : ℕ, 0 < m ∧ m + 189 ∣ sigma 1 m := by
  refine ⟨1267, by decide, ?_⟩
  have hs : sigma 1 1267 = 1456 := by
    have hm : 1267 = 7 * (181) := by decide
    rw [hm]
    have hcop0 : Nat.Coprime (7) (181) := by decide
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop0]
    rw [sigma_prime prime_7]
    rw [sigma_prime prime_181]
    try decide
  rw [hs]
  try decide
private theorem exists_190 :
    ∃ m : ℕ, 0 < m ∧ m + 190 ∣ sigma 1 m := by
  refine ⟨244, by decide, ?_⟩
  have hs : sigma 1 244 = 434 := by
    have hm : 244 = 2 ^ 2 * (61) := by decide
    rw [hm]
    have hcop0 : Nat.Coprime (2 ^ 2) (61) := by decide
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop0]
    rw [sigma_one_apply_prime_pow prime_2]
    rw [sigma_prime prime_61]
    try decide
  rw [hs]
  try decide
private theorem exists_191 :
    ∃ m : ℕ, 0 < m ∧ m + 191 ∣ sigma 1 m := by
  refine ⟨385, by decide, ?_⟩
  have hs : sigma 1 385 = 576 := by
    have hm : 385 = 5 * (7 * (11)) := by decide
    rw [hm]
    have hcop0 : Nat.Coprime (5) (7 * (11)) := by decide
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop0]
    have hcop1 : Nat.Coprime (7) (11) := by decide
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop1]
    rw [sigma_prime prime_5]
    rw [sigma_prime prime_7]
    rw [sigma_prime prime_11]
    try decide
  rw [hs]
  try decide
private theorem exists_192 :
    ∃ m : ℕ, 0 < m ∧ m + 192 ∣ sigma 1 m := by
  refine ⟨1068, by decide, ?_⟩
  have hs : sigma 1 1068 = 2520 := by
    have hm : 1068 = 2 ^ 2 * (3 * (89)) := by decide
    rw [hm]
    have hcop0 : Nat.Coprime (2 ^ 2) (3 * (89)) := by decide
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop0]
    have hcop1 : Nat.Coprime (3) (89) := by decide
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop1]
    rw [sigma_one_apply_prime_pow prime_2]
    rw [sigma_prime prime_3]
    rw [sigma_prime prime_89]
    try decide
  rw [hs]
  try decide
private theorem exists_193 :
    ∃ m : ℕ, 0 < m ∧ m + 193 ∣ sigma 1 m := by
  refine ⟨605, by decide, ?_⟩
  have hs : sigma 1 605 = 798 := by
    have hm : 605 = 5 * (11 ^ 2) := by decide
    rw [hm]
    have hcop0 : Nat.Coprime (5) (11 ^ 2) := by decide
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop0]
    rw [sigma_prime prime_5]
    rw [sigma_one_apply_prime_pow prime_11]
    try decide
  rw [hs]
  try decide
private theorem exists_194 :
    ∃ m : ℕ, 0 < m ∧ m + 194 ∣ sigma 1 m := by
  refine ⟨238, by decide, ?_⟩
  have hs : sigma 1 238 = 432 := by
    have hm : 238 = 2 * (7 * (17)) := by decide
    rw [hm]
    have hcop0 : Nat.Coprime (2) (7 * (17)) := by decide
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop0]
    have hcop1 : Nat.Coprime (7) (17) := by decide
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop1]
    rw [sigma_prime prime_2]
    rw [sigma_prime prime_7]
    rw [sigma_prime prime_17]
    try decide
  rw [hs]
  try decide
private theorem exists_195 :
    ∃ m : ℕ, 0 < m ∧ m + 195 ∣ sigma 1 m := by
  refine ⟨285, by decide, ?_⟩
  have hs : sigma 1 285 = 480 := by
    have hm : 285 = 3 * (5 * (19)) := by decide
    rw [hm]
    have hcop0 : Nat.Coprime (3) (5 * (19)) := by decide
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop0]
    have hcop1 : Nat.Coprime (5) (19) := by decide
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop1]
    rw [sigma_prime prime_3]
    rw [sigma_prime prime_5]
    rw [sigma_prime prime_19]
    try decide
  rw [hs]
  try decide
private theorem exists_196 :
    ∃ m : ℕ, 0 < m ∧ m + 196 ∣ sigma 1 m := by
  refine ⟨140, by decide, ?_⟩
  have hs : sigma 1 140 = 336 := by
    have hm : 140 = 2 ^ 2 * (5 * (7)) := by decide
    rw [hm]
    have hcop0 : Nat.Coprime (2 ^ 2) (5 * (7)) := by decide
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop0]
    have hcop1 : Nat.Coprime (5) (7) := by decide
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop1]
    rw [sigma_one_apply_prime_pow prime_2]
    rw [sigma_prime prime_5]
    rw [sigma_prime prime_7]
    try decide
  rw [hs]
  try decide
private theorem exists_197 :
    ∃ m : ℕ, 0 < m ∧ m + 197 ∣ sigma 1 m := by
  refine ⟨579, by decide, ?_⟩
  have hs : sigma 1 579 = 776 := by
    have hm : 579 = 3 * (193) := by decide
    rw [hm]
    have hcop0 : Nat.Coprime (3) (193) := by decide
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop0]
    rw [sigma_prime prime_3]
    rw [sigma_prime prime_193]
    try decide
  rw [hs]
  try decide
private theorem exists_198 :
    ∃ m : ℕ, 0 < m ∧ m + 198 ∣ sigma 1 m := by
  refine ⟨186, by decide, ?_⟩
  have hs : sigma 1 186 = 384 := by
    have hm : 186 = 2 * (3 * (31)) := by decide
    rw [hm]
    have hcop0 : Nat.Coprime (2) (3 * (31)) := by decide
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop0]
    have hcop1 : Nat.Coprime (3) (31) := by decide
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop1]
    rw [sigma_prime prime_2]
    rw [sigma_prime prime_3]
    rw [sigma_prime prime_31]
    try decide
  rw [hs]
  try decide
private theorem exists_199 :
    ∃ m : ℕ, 0 < m ∧ m + 199 ∣ sigma 1 m := by
  refine ⟨965, by decide, ?_⟩
  have hs : sigma 1 965 = 1164 := by
    have hm : 965 = 5 * (193) := by decide
    rw [hm]
    have hcop0 : Nat.Coprime (5) (193) := by decide
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop0]
    rw [sigma_prime prime_5]
    rw [sigma_prime prime_193]
    try decide
  rw [hs]
  try decide
private theorem exists_200 :
    ∃ m : ℕ, 0 < m ∧ m + 200 ∣ sigma 1 m := by
  refine ⟨394, by decide, ?_⟩
  have hs : sigma 1 394 = 594 := by
    have hm : 394 = 2 * (197) := by decide
    rw [hm]
    have hcop0 : Nat.Coprime (2) (197) := by decide
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop0]
    rw [sigma_prime prime_2]
    rw [sigma_prime prime_197]
    try decide
  rw [hs]
  try decide

private theorem exists_block_101_120 (n : ℕ) (hlo : 101 ≤ n) (hhi : n ≤ 120) :
    ∃ m : ℕ, 0 < m ∧ m + n ∣ ArithmeticFunction.sigma 1 m := by
  interval_cases n
  · exact exists_101
  · exact exists_102
  · exact exists_103
  · exact exists_104
  · exact exists_105
  · exact exists_106
  · exact exists_107
  · exact exists_108
  · exact exists_109
  · exact exists_110
  · exact exists_111
  · exact exists_112
  · exact exists_113
  · exact exists_114
  · exact exists_115
  · exact exists_116
  · exact exists_117
  · exact exists_118
  · exact exists_119
  · exact exists_120
private theorem exists_block_121_140 (n : ℕ) (hlo : 121 ≤ n) (hhi : n ≤ 140) :
    ∃ m : ℕ, 0 < m ∧ m + n ∣ ArithmeticFunction.sigma 1 m := by
  interval_cases n
  · exact exists_121
  · exact exists_122
  · exact exists_123
  · exact exists_124
  · exact exists_125
  · exact exists_126
  · exact exists_127
  · exact exists_128
  · exact exists_129
  · exact exists_130
  · exact exists_131
  · exact exists_132
  · exact exists_133
  · exact exists_134
  · exact exists_135
  · exact exists_136
  · exact exists_137
  · exact exists_138
  · exact exists_139
  · exact exists_140
private theorem exists_block_141_160 (n : ℕ) (hlo : 141 ≤ n) (hhi : n ≤ 160) :
    ∃ m : ℕ, 0 < m ∧ m + n ∣ ArithmeticFunction.sigma 1 m := by
  interval_cases n
  · exact exists_141
  · exact exists_142
  · exact exists_143
  · exact exists_144
  · exact exists_145
  · exact exists_146
  · exact exists_147
  · exact exists_148
  · exact exists_149
  · exact exists_150
  · exact exists_151
  · exact exists_152
  · exact exists_153
  · exact exists_154
  · exact exists_155
  · exact exists_156
  · exact exists_157
  · exact exists_158
  · exact exists_159
  · exact exists_160
private theorem exists_block_161_180 (n : ℕ) (hlo : 161 ≤ n) (hhi : n ≤ 180) :
    ∃ m : ℕ, 0 < m ∧ m + n ∣ ArithmeticFunction.sigma 1 m := by
  interval_cases n
  · exact exists_161
  · exact exists_162
  · exact exists_163
  · exact exists_164
  · exact exists_165
  · exact exists_166
  · exact exists_167
  · exact exists_168
  · exact exists_169
  · exact exists_170
  · exact exists_171
  · exact exists_172
  · exact exists_173
  · exact exists_174
  · exact exists_175
  · exact exists_176
  · exact exists_177
  · exact exists_178
  · exact exists_179
  · exact exists_180
private theorem exists_block_181_200 (n : ℕ) (hlo : 181 ≤ n) (hhi : n ≤ 200) :
    ∃ m : ℕ, 0 < m ∧ m + n ∣ ArithmeticFunction.sigma 1 m := by
  interval_cases n
  · exact exists_181
  · exact exists_182
  · exact exists_183
  · exact exists_184
  · exact exists_185
  · exact exists_186
  · exact exists_187
  · exact exists_188
  · exact exists_189
  · exact exists_190
  · exact exists_191
  · exact exists_192
  · exact exists_193
  · exact exists_194
  · exact exists_195
  · exact exists_196
  · exact exists_197
  · exact exists_198
  · exact exists_199
  · exact exists_200

private theorem exists_of_range (n : ℕ) (hn : 100 < n) (hN : n ≤ 200) :
    ∃ m : ℕ, 0 < m ∧ m + n ∣ ArithmeticFunction.sigma 1 m := by
  have hlo : 101 ≤ n := Nat.succ_le_of_lt hn
  have hhi : n ≤ 200 := hN
  rcases Nat.lt_or_ge n 121 with hcut121 | hcut121
  · exact exists_block_101_120 n hlo (Nat.lt_succ_iff.mp hcut121)
  rcases Nat.lt_or_ge n 141 with hcut141 | hcut141
  · exact exists_block_121_140 n hcut121 (Nat.lt_succ_iff.mp hcut141)
  rcases Nat.lt_or_ge n 161 with hcut161 | hcut161
  · exact exists_block_141_160 n hcut141 (Nat.lt_succ_iff.mp hcut161)
  rcases Nat.lt_or_ge n 181 with hcut181 | hcut181
  · exact exists_block_161_180 n hcut161 (Nat.lt_succ_iff.mp hcut181)
  exact exists_block_181_200 n hcut181 hhi

def H1 : Prop :=
  ∀ n : ℕ, 100 < n → n ≤ 200 → ∃ m : ℕ, 0 < m ∧ m + n ∣ ArithmeticFunction.sigma 1 m

def H2 : Prop :=
  ∀ n : ℕ, 200 < n → ∃ m : ℕ, 0 < m ∧ m + n ∣ ArithmeticFunction.sigma 1 m

theorem H1_holds : H1 := by
  intro n hn hN
  exact exists_of_range n hn hN

theorem main : H1 → H2 → OMA.R_oeis_a248588_R1.H2 := by
  intro h1 h2 n hn _hn1
  rcases Nat.lt_or_ge 200 n with h | h
  · exact h2 n h
  · exact h1 n hn h

end OMA.R_oeis_a248588_R1_H2_R1

