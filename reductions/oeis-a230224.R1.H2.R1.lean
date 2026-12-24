import OMAReductions.R_oeis_a230224_R1
import Mathlib

/-
  Every n with 3000 < n ≤ 3150 has 2n = p+q+r+s with p≤q≤r≤s in A230223.
  The leftover is every n > 3150.
-/

namespace OMA.R_oeis_a230224_R1_H2_R1

open OMA.S_oeis_a230224

private theorem exists_3001 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3001 :=
  ⟨7, 11, 157, 5827, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_3002 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3002 :=
  ⟨7, 19, 151, 5827, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_3003 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3003 :=
  ⟨7, 7, 131, 5861, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_3004 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3004 :=
  ⟨7, 17, 157, 5827, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_3005 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3005 :=
  ⟨7, 11, 131, 5861, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_3006 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3006 :=
  ⟨7, 7, 521, 5477, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_3007 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3007 :=
  ⟨7, 7, 2551, 3449, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_3008 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3008 :=
  ⟨7, 11, 521, 5477, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_3009 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3009 :=
  ⟨7, 11, 2551, 3449, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_3010 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3010 :=
  ⟨7, 37, 499, 5477, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_3011 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3011 :=
  ⟨7, 17, 521, 5477, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_3012 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3012 :=
  ⟨7, 17, 2551, 3449, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_3013 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3013 :=
  ⟨7, 7, 151, 5861, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_3014 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3014 :=
  ⟨7, 7, 367, 5647, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_3015 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3015 :=
  ⟨7, 11, 151, 5861, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_3016 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3016 :=
  ⟨7, 7, 157, 5861, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_3017 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3017 :=
  ⟨7, 7, 1381, 4639, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_3018 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3018 :=
  ⟨7, 11, 157, 5861, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_3019 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3019 :=
  ⟨7, 11, 1381, 4639, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_3020 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3020 :=
  ⟨7, 19, 367, 5647, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_3021 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3021 :=
  ⟨7, 7, 1307, 4721, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_3022 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3022 :=
  ⟨7, 17, 1381, 4639, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_3023 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3023 :=
  ⟨7, 11, 1307, 4721, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_3024 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3024 :=
  ⟨7, 107, 107, 5827, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_3025 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3025 :=
  ⟨7, 7, 739, 5297, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_3026 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3026 :=
  ⟨7, 17, 1307, 4721, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_3027 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3027 :=
  ⟨7, 11, 739, 5297, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_3028 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3028 :=
  ⟨7, 31, 157, 5861, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_3029 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3029 :=
  ⟨7, 31, 1381, 4639, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_3030 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3030 :=
  ⟨7, 7, 1697, 4349, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_3031 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3031 :=
  ⟨7, 7, 1601, 4447, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_3032 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3032 :=
  ⟨7, 11, 1697, 4349, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_3033 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3033 :=
  ⟨7, 11, 1601, 4447, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_3034 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3034 :=
  ⟨7, 7, 1487, 4567, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_3035 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3035 :=
  ⟨7, 7, 229, 5827, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_3036 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3036 :=
  ⟨7, 11, 1487, 4567, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_3037 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3037 :=
  ⟨7, 11, 229, 5827, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_3038 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3038 :=
  ⟨7, 317, 1031, 4721, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_3039 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3039 :=
  ⟨7, 17, 1487, 4567, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_3040 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3040 :=
  ⟨7, 17, 229, 5827, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_3041 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3041 :=
  ⟨7, 19, 229, 5827, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_3042 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3042 :=
  ⟨7, 31, 1697, 4349, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_3043 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3043 :=
  ⟨7, 31, 1601, 4447, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_3044 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3044 :=
  ⟨7, 131, 1601, 4349, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_3045 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3045 :=
  ⟨7, 37, 1697, 4349, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_3046 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3046 :=
  ⟨7, 7, 431, 5647, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_3047 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3047 :=
  ⟨7, 31, 229, 5827, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_3048 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3048 :=
  ⟨7, 11, 431, 5647, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_3049 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3049 :=
  ⟨7, 7, 787, 5297, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_3050 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3050 :=
  ⟨7, 37, 229, 5827, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_3051 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3051 :=
  ⟨7, 11, 787, 5297, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_3052 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3052 :=
  ⟨7, 7, 229, 5861, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_3053 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3053 :=
  ⟨7, 79, 1381, 4639, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_3054 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3054 :=
  ⟨7, 11, 229, 5861, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_3055 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3055 :=
  ⟨7, 7, 1747, 4349, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_3056 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3056 :=
  ⟨7, 59, 1697, 4349, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_3057 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3057 :=
  ⟨7, 11, 1747, 4349, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_3058 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3058 :=
  ⟨7, 7, 1381, 4721, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_3059 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3059 :=
  ⟨7, 229, 1951, 3931, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_3060 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3060 :=
  ⟨7, 11, 1381, 4721, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_3061 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3061 :=
  ⟨7, 19, 1747, 4349, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_3062 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3062 :=
  ⟨7, 739, 739, 4639, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_3063 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3063 :=
  ⟨7, 17, 1381, 4721, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_3064 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3064 :=
  ⟨7, 19, 1381, 4721, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_3065 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3065 :=
  ⟨7, 131, 131, 5861, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_3066 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3066 :=
  ⟨7, 47, 431, 5647, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_3067 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3067 :=
  ⟨7, 31, 1747, 4349, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_3068 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3068 :=
  ⟨7, 131, 521, 5477, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_3069 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3069 :=
  ⟨7, 47, 787, 5297, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_3070 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3070 :=
  ⟨7, 7, 479, 5647, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_3071 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3071 :=
  ⟨7, 79, 229, 5827, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_3072 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3072 :=
  ⟨7, 11, 479, 5647, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_3073 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3073 :=
  ⟨7, 7, 2551, 3581, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_3074 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3074 :=
  ⟨7, 157, 157, 5827, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_3075 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3075 :=
  ⟨7, 11, 2551, 3581, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_3076 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3076 :=
  ⟨7, 7, 739, 5399, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_3077 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3077 :=
  ⟨7, 7, 2749, 3391, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_3078 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3078 :=
  ⟨7, 11, 739, 5399, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_3079 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3079 :=
  ⟨7, 7, 317, 5827, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_3080 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3080 :=
  ⟨7, 7, 499, 5647, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_3081 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3081 :=
  ⟨7, 7, 1181, 4967, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_3082 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3082 :=
  ⟨7, 11, 499, 5647, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_3083 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3083 :=
  ⟨7, 11, 1181, 4967, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_3084 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3084 :=
  ⟨7, 17, 317, 5827, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_3085 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3085 :=
  ⟨7, 17, 499, 5647, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_3086 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3086 :=
  ⟨7, 7, 2767, 3391, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_3087 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3087 :=
  ⟨7, 19, 1181, 4967, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_3088 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3088 :=
  ⟨7, 11, 2767, 3391, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_3089 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3089 :=
  ⟨7, 31, 2749, 3391, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_3090 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3090 :=
  ⟨7, 47, 479, 5647, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_3091 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3091 :=
  ⟨7, 7, 521, 5647, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_3092 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3092 :=
  ⟨7, 19, 2767, 3391, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_3093 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3093 :=
  ⟨7, 11, 521, 5647, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_3094 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3094 :=
  ⟨7, 37, 317, 5827, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_3095 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3095 :=
  ⟨7, 37, 499, 5647, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_3096 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3096 :=
  ⟨7, 7, 317, 5861, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_3097 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3097 :=
  ⟨7, 19, 521, 5647, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_3098 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3098 :=
  ⟨7, 11, 317, 5861, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_3099 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3099 :=
  ⟨7, 47, 317, 5827, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_3100 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3100 :=
  ⟨7, 7, 787, 5399, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_3101 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3101 :=
  ⟨7, 7, 541, 5647, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_3102 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3102 :=
  ⟨7, 11, 787, 5399, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_3103 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3103 :=
  ⟨7, 11, 541, 5647, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_3104 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3104 :=
  ⟨7, 7, 367, 5827, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_3105 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3105 :=
  ⟨7, 17, 787, 5399, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_3106 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3106 :=
  ⟨7, 7, 2749, 3449, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_3107 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3107 :=
  ⟨7, 19, 541, 5647, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_3108 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3108 :=
  ⟨7, 11, 2749, 3449, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_3109 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3109 :=
  ⟨7, 17, 367, 5827, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_3110 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3110 :=
  ⟨7, 7, 7, 6199, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_3111 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3111 :=
  ⟨7, 7, 1487, 4721, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_3112 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3112 :=
  ⟨7, 7, 11, 6199, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_3113 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3113 :=
  ⟨7, 11, 1487, 4721, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_3114 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3114 :=
  ⟨7, 11, 11, 6199, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_3115 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3115 :=
  ⟨7, 7, 17, 6199, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_3116 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3116 :=
  ⟨7, 7, 19, 6199, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_3117 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3117 :=
  ⟨7, 11, 17, 6199, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_3118 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3118 :=
  ⟨7, 11, 19, 6199, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_3119 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3119 :=
  ⟨7, 37, 367, 5827, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_3120 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3120 :=
  ⟨7, 17, 17, 6199, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_3121 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3121 :=
  ⟨7, 7, 367, 5861, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_3122 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3122 :=
  ⟨7, 7, 31, 6199, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_3123 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3123 :=
  ⟨7, 11, 367, 5861, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_3124 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3124 :=
  ⟨7, 11, 31, 6199, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_3125 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3125 :=
  ⟨7, 7, 37, 6199, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_3126 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3126 :=
  ⟨7, 17, 367, 5861, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_3127 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3127 :=
  ⟨7, 7, 1601, 4639, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_3128 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3128 :=
  ⟨7, 19, 31, 6199, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_3129 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3129 :=
  ⟨7, 11, 1601, 4639, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_3130 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3130 :=
  ⟨7, 7, 47, 6199, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_3131 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3131 :=
  ⟨7, 19, 37, 6199, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_3132 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3132 :=
  ⟨7, 11, 47, 6199, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_3133 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3133 :=
  ⟨7, 19, 1601, 4639, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_3134 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3134 :=
  ⟨7, 31, 31, 6199, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_3135 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3135 :=
  ⟨7, 17, 47, 6199, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_3136 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3136 :=
  ⟨7, 7, 59, 6199, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_3137 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3137 :=
  ⟨7, 31, 37, 6199, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_3138 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3138 :=
  ⟨7, 11, 59, 6199, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_3139 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3139 :=
  ⟨7, 7, 787, 5477, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_3140 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3140 :=
  ⟨7, 37, 37, 6199, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_3141 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3141 :=
  ⟨7, 11, 787, 5477, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_3142 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3142 :=
  ⟨7, 7, 409, 5861, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_3143 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3143 :=
  ⟨7, 131, 1181, 4967, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_3144 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3144 :=
  ⟨7, 7, 1307, 4967, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_3145 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3145 :=
  ⟨7, 7, 7, 6269, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_3146 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3146 :=
  ⟨7, 7, 79, 6199, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_3147 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3147 :=
  ⟨7, 7, 11, 6269, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_3148 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3148 :=
  ⟨7, 11, 79, 6199, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_3149 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3149 :=
  ⟨7, 11, 11, 6269, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_3150 : ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * 3150 :=
  ⟨7, 7, 17, 6269, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
private theorem exists_block_3001_3020 (n : ℕ) (hlo : 3001 ≤ n) (hhi : n ≤ 3020) :
    ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * n := by
  interval_cases n
  · exact exists_3001
  · exact exists_3002
  · exact exists_3003
  · exact exists_3004
  · exact exists_3005
  · exact exists_3006
  · exact exists_3007
  · exact exists_3008
  · exact exists_3009
  · exact exists_3010
  · exact exists_3011
  · exact exists_3012
  · exact exists_3013
  · exact exists_3014
  · exact exists_3015
  · exact exists_3016
  · exact exists_3017
  · exact exists_3018
  · exact exists_3019
  · exact exists_3020
private theorem exists_block_3021_3040 (n : ℕ) (hlo : 3021 ≤ n) (hhi : n ≤ 3040) :
    ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * n := by
  interval_cases n
  · exact exists_3021
  · exact exists_3022
  · exact exists_3023
  · exact exists_3024
  · exact exists_3025
  · exact exists_3026
  · exact exists_3027
  · exact exists_3028
  · exact exists_3029
  · exact exists_3030
  · exact exists_3031
  · exact exists_3032
  · exact exists_3033
  · exact exists_3034
  · exact exists_3035
  · exact exists_3036
  · exact exists_3037
  · exact exists_3038
  · exact exists_3039
  · exact exists_3040
private theorem exists_block_3041_3060 (n : ℕ) (hlo : 3041 ≤ n) (hhi : n ≤ 3060) :
    ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * n := by
  interval_cases n
  · exact exists_3041
  · exact exists_3042
  · exact exists_3043
  · exact exists_3044
  · exact exists_3045
  · exact exists_3046
  · exact exists_3047
  · exact exists_3048
  · exact exists_3049
  · exact exists_3050
  · exact exists_3051
  · exact exists_3052
  · exact exists_3053
  · exact exists_3054
  · exact exists_3055
  · exact exists_3056
  · exact exists_3057
  · exact exists_3058
  · exact exists_3059
  · exact exists_3060
private theorem exists_block_3061_3080 (n : ℕ) (hlo : 3061 ≤ n) (hhi : n ≤ 3080) :
    ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * n := by
  interval_cases n
  · exact exists_3061
  · exact exists_3062
  · exact exists_3063
  · exact exists_3064
  · exact exists_3065
  · exact exists_3066
  · exact exists_3067
  · exact exists_3068
  · exact exists_3069
  · exact exists_3070
  · exact exists_3071
  · exact exists_3072
  · exact exists_3073
  · exact exists_3074
  · exact exists_3075
  · exact exists_3076
  · exact exists_3077
  · exact exists_3078
  · exact exists_3079
  · exact exists_3080
private theorem exists_block_3081_3100 (n : ℕ) (hlo : 3081 ≤ n) (hhi : n ≤ 3100) :
    ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * n := by
  interval_cases n
  · exact exists_3081
  · exact exists_3082
  · exact exists_3083
  · exact exists_3084
  · exact exists_3085
  · exact exists_3086
  · exact exists_3087
  · exact exists_3088
  · exact exists_3089
  · exact exists_3090
  · exact exists_3091
  · exact exists_3092
  · exact exists_3093
  · exact exists_3094
  · exact exists_3095
  · exact exists_3096
  · exact exists_3097
  · exact exists_3098
  · exact exists_3099
  · exact exists_3100
private theorem exists_block_3101_3120 (n : ℕ) (hlo : 3101 ≤ n) (hhi : n ≤ 3120) :
    ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * n := by
  interval_cases n
  · exact exists_3101
  · exact exists_3102
  · exact exists_3103
  · exact exists_3104
  · exact exists_3105
  · exact exists_3106
  · exact exists_3107
  · exact exists_3108
  · exact exists_3109
  · exact exists_3110
  · exact exists_3111
  · exact exists_3112
  · exact exists_3113
  · exact exists_3114
  · exact exists_3115
  · exact exists_3116
  · exact exists_3117
  · exact exists_3118
  · exact exists_3119
  · exact exists_3120
private theorem exists_block_3121_3140 (n : ℕ) (hlo : 3121 ≤ n) (hhi : n ≤ 3140) :
    ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * n := by
  interval_cases n
  · exact exists_3121
  · exact exists_3122
  · exact exists_3123
  · exact exists_3124
  · exact exists_3125
  · exact exists_3126
  · exact exists_3127
  · exact exists_3128
  · exact exists_3129
  · exact exists_3130
  · exact exists_3131
  · exact exists_3132
  · exact exists_3133
  · exact exists_3134
  · exact exists_3135
  · exact exists_3136
  · exact exists_3137
  · exact exists_3138
  · exact exists_3139
  · exact exists_3140
private theorem exists_block_3141_3150 (n : ℕ) (hlo : 3141 ≤ n) (hhi : n ≤ 3150) :
    ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * n := by
  interval_cases n
  · exact exists_3141
  · exact exists_3142
  · exact exists_3143
  · exact exists_3144
  · exact exists_3145
  · exact exists_3146
  · exact exists_3147
  · exact exists_3148
  · exact exists_3149
  · exact exists_3150

private theorem exists_of_range (n : ℕ) (hn : 3000 < n) (hN : n ≤ 3150) :
    ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * n := by
  rcases Nat.lt_or_ge n 3021 with h3021 | h3021
  · exact exists_block_3001_3020 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h3021)
  rcases Nat.lt_or_ge n 3041 with h3041 | h3041
  · exact exists_block_3021_3040 n h3021 (Nat.lt_succ_iff.mp h3041)
  rcases Nat.lt_or_ge n 3061 with h3061 | h3061
  · exact exists_block_3041_3060 n h3041 (Nat.lt_succ_iff.mp h3061)
  rcases Nat.lt_or_ge n 3081 with h3081 | h3081
  · exact exists_block_3061_3080 n h3061 (Nat.lt_succ_iff.mp h3081)
  rcases Nat.lt_or_ge n 3101 with h3101 | h3101
  · exact exists_block_3081_3100 n h3081 (Nat.lt_succ_iff.mp h3101)
  rcases Nat.lt_or_ge n 3121 with h3121 | h3121
  · exact exists_block_3101_3120 n h3101 (Nat.lt_succ_iff.mp h3121)
  rcases Nat.lt_or_ge n 3141 with h3141 | h3141
  · exact exists_block_3121_3140 n h3121 (Nat.lt_succ_iff.mp h3141)
  exact exists_block_3141_3150 n h3141 hN

def H1 : Prop :=
  ∀ n : ℕ, 3000 < n → n ≤ 3150 → ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * n

def H2 : Prop :=
  ∀ n : ℕ, 3150 < n → ∃ p q r s : ℕ, p ≤ q ∧ q ≤ r ∧ r ≤ s ∧ InA230223 p ∧ InA230223 q ∧ InA230223 r ∧ InA230223 s ∧ p + q + r + s = 2 * n

theorem H1_holds : H1 := by
  intro n hn hN
  exact exists_of_range n hn hN

theorem main : H1 → H2 → OMA.R_oeis_a230224_R1.H2 := by
  intro h1 h2 n hn
  rcases Nat.lt_or_ge 3150 n with h | h
  · exact h2 n h
  · exact h1 n hn h

end OMA.R_oeis_a230224_R1_H2_R1
