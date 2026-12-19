import OMAReductions.R_CollatzConjecture_collatz_conjecture_R1_H1_R1_H2_R2
import Mathlib

/-! The inequality: with `m = 3 n`, Bernoulli's inequality in the form
`(m + 1) ^ o * (m - o) ≤ m ^ (o + 1)` (induction on `o`) and `2 ^ e n ^ o ≤ (3 n + 1) ^ o` give
`2 ^ e (m - o) ≤ 3 ^ o m`, which rearranges to `m (2 ^ e - 3 ^ o) ≤ o 2 ^ e`.
The residue part: for `n = 256 q + r` the parities of the first thirteen steps are fixed by `r`, and
after them the iterate is `243 q + b` with `b < r`. -/

namespace OMA.P_CollatzConjecture_collatz_conjecture_R1_H1_R1_H2_R2_H1

open CollatzConjecture

lemma se (m : ℕ) (h : m % 2 = 0) : collatzStep m = m / 2 := by
  have he : Even m := ⟨m / 2, by omega⟩
  simp [collatzStep, he]

lemma so (m : ℕ) (h : m % 2 = 1) : collatzStep m = 3 * m + 1 := by
  have hne : ¬ Even m := by
    rintro ⟨r, hr⟩
    omega
  simp [collatzStep, hne]

theorem bern (m : ℕ) : ∀ o : ℕ, (m + 1) ^ o * (m - o) ≤ m ^ (o + 1) := by
  intro o
  induction o with
  | zero => simp
  | succ o ih =>
    rcases Nat.lt_or_ge m (o + 1) with h | h
    · have h0 : m - (o + 1) = 0 := by omega
      rw [h0, mul_zero]
      exact Nat.zero_le _
    · have hx : m - o = (m - (o + 1)) + 1 := by omega
      have hx2 : m - (o + 1) ≤ m := Nat.sub_le _ _
      have h2 : (m + 1) * (m - (o + 1)) ≤ m * (m - o) := by
        rw [hx, add_one_mul, mul_add_one]
        exact Nat.add_le_add_left hx2 _
      calc (m + 1) ^ (o + 1) * (m - (o + 1)) = (m + 1) ^ o * ((m + 1) * (m - (o + 1))) := by ring
        _ ≤ (m + 1) ^ o * (m * (m - o)) := Nat.mul_le_mul_left _ h2
        _ = m * ((m + 1) ^ o * (m - o)) := by ring
        _ ≤ m * m ^ (o + 1) := Nat.mul_le_mul_left _ ih
        _ = m ^ (o + 1 + 1) := by ring

theorem ineq : ∀ n e o : ℕ, 0 < n → 3 ^ o < 2 ^ e → 2 ^ e * n ^ o ≤ (3 * n + 1) ^ o →
    3 * n * (2 ^ e - 3 ^ o) ≤ o * 2 ^ e := by
  intro n e o hn _h3 h
  have hb := bern (3 * n) o
  have h1 : 2 ^ e * (3 * n) ^ o ≤ 3 ^ o * (3 * n + 1) ^ o := by
    rw [mul_pow]
    calc 2 ^ e * (3 ^ o * n ^ o) = 3 ^ o * (2 ^ e * n ^ o) := by ring
      _ ≤ 3 ^ o * (3 * n + 1) ^ o := Nat.mul_le_mul_left _ h
  have h2 : (3 * n) ^ o * (2 ^ e * (3 * n - o)) ≤ (3 * n) ^ o * (3 ^ o * (3 * n)) := by
    calc (3 * n) ^ o * (2 ^ e * (3 * n - o)) = (2 ^ e * (3 * n) ^ o) * (3 * n - o) := by ring
      _ ≤ (3 ^ o * (3 * n + 1) ^ o) * (3 * n - o) := Nat.mul_le_mul_right _ h1
      _ = 3 ^ o * ((3 * n + 1) ^ o * (3 * n - o)) := by ring
      _ ≤ 3 ^ o * (3 * n) ^ (o + 1) := Nat.mul_le_mul_left _ hb
      _ = (3 * n) ^ o * (3 ^ o * (3 * n)) := by ring
  have h4 := Nat.le_of_mul_le_mul_left h2 (pow_pos (by omega : 0 < 3 * n) o)
  rw [mul_tsub] at h4 ⊢
  rw [show 3 * n * 2 ^ e = 2 ^ e * (3 * n) by ring, show 3 * n * 3 ^ o = 3 ^ o * (3 * n) by ring,
    show o * 2 ^ e = 2 ^ e * o by ring]
  generalize 2 ^ e * (3 * n) = A at h4 ⊢
  generalize 3 ^ o * (3 * n) = B at h4 ⊢
  generalize 2 ^ e * o = C at h4 ⊢
  omega

theorem descent : ∀ n : ℕ, n % 256 ∈ ([39, 79, 95, 123, 175, 199, 219] : List ℕ) →
    ∃ s : ℕ, s ≤ 13 ∧ collatzStep^[s] n < n := by
  intro n hn
  have hc : n % 256 = 39 ∨ n % 256 = 79 ∨ n % 256 = 95 ∨ n % 256 = 123 ∨ n % 256 = 175 ∨ n % 256 = 199 ∨ n % 256 = 219 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
    omega
  rcases hc with h | h | h | h | h | h | h
  · obtain ⟨q, rfl⟩ : ∃ q, n = 256 * q + 39 := ⟨n / 256, by omega⟩
    have p0 : collatzStep (256 * q + 39) = 768 * q + 118 := by rw [so _ (by omega)]; omega
    have p1 : collatzStep (768 * q + 118) = 384 * q + 59 := by rw [se _ (by omega)]; omega
    have p2 : collatzStep (384 * q + 59) = 1152 * q + 178 := by rw [so _ (by omega)]; omega
    have p3 : collatzStep (1152 * q + 178) = 576 * q + 89 := by rw [se _ (by omega)]; omega
    have p4 : collatzStep (576 * q + 89) = 1728 * q + 268 := by rw [so _ (by omega)]; omega
    have p5 : collatzStep (1728 * q + 268) = 864 * q + 134 := by rw [se _ (by omega)]; omega
    have p6 : collatzStep (864 * q + 134) = 432 * q + 67 := by rw [se _ (by omega)]; omega
    have p7 : collatzStep (432 * q + 67) = 1296 * q + 202 := by rw [so _ (by omega)]; omega
    have p8 : collatzStep (1296 * q + 202) = 648 * q + 101 := by rw [se _ (by omega)]; omega
    have p9 : collatzStep (648 * q + 101) = 1944 * q + 304 := by rw [so _ (by omega)]; omega
    have p10 : collatzStep (1944 * q + 304) = 972 * q + 152 := by rw [se _ (by omega)]; omega
    have p11 : collatzStep (972 * q + 152) = 486 * q + 76 := by rw [se _ (by omega)]; omega
    have p12 : collatzStep (486 * q + 76) = 243 * q + 38 := by rw [se _ (by omega)]; omega
    refine ⟨13, le_refl _, ?_⟩
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12]
    omega
  · obtain ⟨q, rfl⟩ : ∃ q, n = 256 * q + 79 := ⟨n / 256, by omega⟩
    have p0 : collatzStep (256 * q + 79) = 768 * q + 238 := by rw [so _ (by omega)]; omega
    have p1 : collatzStep (768 * q + 238) = 384 * q + 119 := by rw [se _ (by omega)]; omega
    have p2 : collatzStep (384 * q + 119) = 1152 * q + 358 := by rw [so _ (by omega)]; omega
    have p3 : collatzStep (1152 * q + 358) = 576 * q + 179 := by rw [se _ (by omega)]; omega
    have p4 : collatzStep (576 * q + 179) = 1728 * q + 538 := by rw [so _ (by omega)]; omega
    have p5 : collatzStep (1728 * q + 538) = 864 * q + 269 := by rw [se _ (by omega)]; omega
    have p6 : collatzStep (864 * q + 269) = 2592 * q + 808 := by rw [so _ (by omega)]; omega
    have p7 : collatzStep (2592 * q + 808) = 1296 * q + 404 := by rw [se _ (by omega)]; omega
    have p8 : collatzStep (1296 * q + 404) = 648 * q + 202 := by rw [se _ (by omega)]; omega
    have p9 : collatzStep (648 * q + 202) = 324 * q + 101 := by rw [se _ (by omega)]; omega
    have p10 : collatzStep (324 * q + 101) = 972 * q + 304 := by rw [so _ (by omega)]; omega
    have p11 : collatzStep (972 * q + 304) = 486 * q + 152 := by rw [se _ (by omega)]; omega
    have p12 : collatzStep (486 * q + 152) = 243 * q + 76 := by rw [se _ (by omega)]; omega
    refine ⟨13, le_refl _, ?_⟩
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12]
    omega
  · obtain ⟨q, rfl⟩ : ∃ q, n = 256 * q + 95 := ⟨n / 256, by omega⟩
    have p0 : collatzStep (256 * q + 95) = 768 * q + 286 := by rw [so _ (by omega)]; omega
    have p1 : collatzStep (768 * q + 286) = 384 * q + 143 := by rw [se _ (by omega)]; omega
    have p2 : collatzStep (384 * q + 143) = 1152 * q + 430 := by rw [so _ (by omega)]; omega
    have p3 : collatzStep (1152 * q + 430) = 576 * q + 215 := by rw [se _ (by omega)]; omega
    have p4 : collatzStep (576 * q + 215) = 1728 * q + 646 := by rw [so _ (by omega)]; omega
    have p5 : collatzStep (1728 * q + 646) = 864 * q + 323 := by rw [se _ (by omega)]; omega
    have p6 : collatzStep (864 * q + 323) = 2592 * q + 970 := by rw [so _ (by omega)]; omega
    have p7 : collatzStep (2592 * q + 970) = 1296 * q + 485 := by rw [se _ (by omega)]; omega
    have p8 : collatzStep (1296 * q + 485) = 3888 * q + 1456 := by rw [so _ (by omega)]; omega
    have p9 : collatzStep (3888 * q + 1456) = 1944 * q + 728 := by rw [se _ (by omega)]; omega
    have p10 : collatzStep (1944 * q + 728) = 972 * q + 364 := by rw [se _ (by omega)]; omega
    have p11 : collatzStep (972 * q + 364) = 486 * q + 182 := by rw [se _ (by omega)]; omega
    have p12 : collatzStep (486 * q + 182) = 243 * q + 91 := by rw [se _ (by omega)]; omega
    refine ⟨13, le_refl _, ?_⟩
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12]
    omega
  · obtain ⟨q, rfl⟩ : ∃ q, n = 256 * q + 123 := ⟨n / 256, by omega⟩
    have p0 : collatzStep (256 * q + 123) = 768 * q + 370 := by rw [so _ (by omega)]; omega
    have p1 : collatzStep (768 * q + 370) = 384 * q + 185 := by rw [se _ (by omega)]; omega
    have p2 : collatzStep (384 * q + 185) = 1152 * q + 556 := by rw [so _ (by omega)]; omega
    have p3 : collatzStep (1152 * q + 556) = 576 * q + 278 := by rw [se _ (by omega)]; omega
    have p4 : collatzStep (576 * q + 278) = 288 * q + 139 := by rw [se _ (by omega)]; omega
    have p5 : collatzStep (288 * q + 139) = 864 * q + 418 := by rw [so _ (by omega)]; omega
    have p6 : collatzStep (864 * q + 418) = 432 * q + 209 := by rw [se _ (by omega)]; omega
    have p7 : collatzStep (432 * q + 209) = 1296 * q + 628 := by rw [so _ (by omega)]; omega
    have p8 : collatzStep (1296 * q + 628) = 648 * q + 314 := by rw [se _ (by omega)]; omega
    have p9 : collatzStep (648 * q + 314) = 324 * q + 157 := by rw [se _ (by omega)]; omega
    have p10 : collatzStep (324 * q + 157) = 972 * q + 472 := by rw [so _ (by omega)]; omega
    have p11 : collatzStep (972 * q + 472) = 486 * q + 236 := by rw [se _ (by omega)]; omega
    have p12 : collatzStep (486 * q + 236) = 243 * q + 118 := by rw [se _ (by omega)]; omega
    refine ⟨13, le_refl _, ?_⟩
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12]
    omega
  · obtain ⟨q, rfl⟩ : ∃ q, n = 256 * q + 175 := ⟨n / 256, by omega⟩
    have p0 : collatzStep (256 * q + 175) = 768 * q + 526 := by rw [so _ (by omega)]; omega
    have p1 : collatzStep (768 * q + 526) = 384 * q + 263 := by rw [se _ (by omega)]; omega
    have p2 : collatzStep (384 * q + 263) = 1152 * q + 790 := by rw [so _ (by omega)]; omega
    have p3 : collatzStep (1152 * q + 790) = 576 * q + 395 := by rw [se _ (by omega)]; omega
    have p4 : collatzStep (576 * q + 395) = 1728 * q + 1186 := by rw [so _ (by omega)]; omega
    have p5 : collatzStep (1728 * q + 1186) = 864 * q + 593 := by rw [se _ (by omega)]; omega
    have p6 : collatzStep (864 * q + 593) = 2592 * q + 1780 := by rw [so _ (by omega)]; omega
    have p7 : collatzStep (2592 * q + 1780) = 1296 * q + 890 := by rw [se _ (by omega)]; omega
    have p8 : collatzStep (1296 * q + 890) = 648 * q + 445 := by rw [se _ (by omega)]; omega
    have p9 : collatzStep (648 * q + 445) = 1944 * q + 1336 := by rw [so _ (by omega)]; omega
    have p10 : collatzStep (1944 * q + 1336) = 972 * q + 668 := by rw [se _ (by omega)]; omega
    have p11 : collatzStep (972 * q + 668) = 486 * q + 334 := by rw [se _ (by omega)]; omega
    have p12 : collatzStep (486 * q + 334) = 243 * q + 167 := by rw [se _ (by omega)]; omega
    refine ⟨13, le_refl _, ?_⟩
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12]
    omega
  · obtain ⟨q, rfl⟩ : ∃ q, n = 256 * q + 199 := ⟨n / 256, by omega⟩
    have p0 : collatzStep (256 * q + 199) = 768 * q + 598 := by rw [so _ (by omega)]; omega
    have p1 : collatzStep (768 * q + 598) = 384 * q + 299 := by rw [se _ (by omega)]; omega
    have p2 : collatzStep (384 * q + 299) = 1152 * q + 898 := by rw [so _ (by omega)]; omega
    have p3 : collatzStep (1152 * q + 898) = 576 * q + 449 := by rw [se _ (by omega)]; omega
    have p4 : collatzStep (576 * q + 449) = 1728 * q + 1348 := by rw [so _ (by omega)]; omega
    have p5 : collatzStep (1728 * q + 1348) = 864 * q + 674 := by rw [se _ (by omega)]; omega
    have p6 : collatzStep (864 * q + 674) = 432 * q + 337 := by rw [se _ (by omega)]; omega
    have p7 : collatzStep (432 * q + 337) = 1296 * q + 1012 := by rw [so _ (by omega)]; omega
    have p8 : collatzStep (1296 * q + 1012) = 648 * q + 506 := by rw [se _ (by omega)]; omega
    have p9 : collatzStep (648 * q + 506) = 324 * q + 253 := by rw [se _ (by omega)]; omega
    have p10 : collatzStep (324 * q + 253) = 972 * q + 760 := by rw [so _ (by omega)]; omega
    have p11 : collatzStep (972 * q + 760) = 486 * q + 380 := by rw [se _ (by omega)]; omega
    have p12 : collatzStep (486 * q + 380) = 243 * q + 190 := by rw [se _ (by omega)]; omega
    refine ⟨13, le_refl _, ?_⟩
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12]
    omega
  · obtain ⟨q, rfl⟩ : ∃ q, n = 256 * q + 219 := ⟨n / 256, by omega⟩
    have p0 : collatzStep (256 * q + 219) = 768 * q + 658 := by rw [so _ (by omega)]; omega
    have p1 : collatzStep (768 * q + 658) = 384 * q + 329 := by rw [se _ (by omega)]; omega
    have p2 : collatzStep (384 * q + 329) = 1152 * q + 988 := by rw [so _ (by omega)]; omega
    have p3 : collatzStep (1152 * q + 988) = 576 * q + 494 := by rw [se _ (by omega)]; omega
    have p4 : collatzStep (576 * q + 494) = 288 * q + 247 := by rw [se _ (by omega)]; omega
    have p5 : collatzStep (288 * q + 247) = 864 * q + 742 := by rw [so _ (by omega)]; omega
    have p6 : collatzStep (864 * q + 742) = 432 * q + 371 := by rw [se _ (by omega)]; omega
    have p7 : collatzStep (432 * q + 371) = 1296 * q + 1114 := by rw [so _ (by omega)]; omega
    have p8 : collatzStep (1296 * q + 1114) = 648 * q + 557 := by rw [se _ (by omega)]; omega
    have p9 : collatzStep (648 * q + 557) = 1944 * q + 1672 := by rw [so _ (by omega)]; omega
    have p10 : collatzStep (1944 * q + 1672) = 972 * q + 836 := by rw [se _ (by omega)]; omega
    have p11 : collatzStep (972 * q + 836) = 486 * q + 418 := by rw [se _ (by omega)]; omega
    have p12 : collatzStep (486 * q + 418) = 243 * q + 209 := by rw [se _ (by omega)]; omega
    refine ⟨13, le_refl _, ?_⟩
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12]
    omega

end OMA.P_CollatzConjecture_collatz_conjecture_R1_H1_R1_H2_R2_H1

open OMA.P_CollatzConjecture_collatz_conjecture_R1_H1_R1_H2_R2_H1 in
theorem OMA.solution : OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R1_H2_R2.H1 := ⟨ineq, descent⟩
