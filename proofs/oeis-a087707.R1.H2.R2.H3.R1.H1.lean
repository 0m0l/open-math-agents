import OMAReductions.R_oeis_a087707_R1_H2_R2_H3_R1
import Mathlib

/-!
On natural numbers `⌈(5 / 3) * y⌉ = (5 * y + 2) / 3 =: gg y`, so the `(j + 1)`-th iterate of
`f` from `n` is `(5 / 3) * gg^[j] n`. If `3 ∣ gg^[j] n`, this iterate is an integer above `n`.
For `n = 19683 b + r` every `gg^[j] n` with `j ≤ 8` is `A b + B` with `3 ∣ A`, so the residue of
`gg^[j] n` modulo `3` is fixed by `r`; for each listed `r` it is `0` at some `j ≤ 8`.
-/

namespace OMA.Q6A087707

open OMA.S_oeis_a087707

def gg (y : ℕ) : ℕ := (5 * y + 2) / 3

lemma ceil_gg (y : ℕ) : ⌈(5 / 3 : ℚ) * (y : ℚ)⌉ = ((gg y : ℕ) : ℤ) := by
  have h1 : 5 * y ≤ 3 * gg y := by unfold gg; omega
  have h2 : 3 * gg y < 5 * y + 3 := by unfold gg; omega
  have h1' : (5 : ℚ) * (y : ℚ) ≤ 3 * ((gg y : ℕ) : ℚ) := by exact_mod_cast h1
  have h2' : (3 : ℚ) * ((gg y : ℕ) : ℚ) < 5 * (y : ℚ) + 3 := by exact_mod_cast h2
  rw [Int.ceil_eq_iff, Int.cast_natCast]
  constructor <;> linarith

lemma iter_step (n : ℕ) : ∀ m : ℕ, f^[m + 1] (n : ℚ) = 5 / 3 * ((gg^[m] n : ℕ) : ℚ)
  | 0 => by simp [f]
  | m + 1 => by
    rw [Function.iterate_succ_apply', iter_step n m, Function.iterate_succ_apply']
    simp only [f, ceil_gg, Int.cast_natCast]

lemma gg_iter_le (n : ℕ) : ∀ j : ℕ, n ≤ gg^[j] n
  | 0 => le_rfl
  | j + 1 => by
    rw [Function.iterate_succ_apply']
    exact (gg_iter_le n j).trans (by unfold gg; omega)

lemma settle (n j : ℕ) (hn : 1 ≤ n) (hdiv : gg^[j] n % 3 = 0) :
    ∃ m : ℕ, (f^[m] (n : ℚ)).den = 1 ∧ (n : ℚ) < f^[m] (n : ℚ) := by
  obtain ⟨u, hu⟩ := Nat.dvd_of_mod_eq_zero hdiv
  have hge := gg_iter_le n j
  rw [hu] at hge
  have heq : f^[j + 1] (n : ℚ) = ((5 * u : ℕ) : ℚ) := by
    rw [iter_step, hu]; push_cast; ring
  refine ⟨j + 1, ?_, ?_⟩
  · rw [heq]; exact Rat.den_natCast _
  · rw [heq]; exact_mod_cast (show n < 5 * u by omega)

lemma gs (A B a c b : ℕ) (h : A = 3 * a ∧ c = (5 * B + 2) / 3) :
    gg (A * b + B) = 5 * a * b + c := by
  obtain ⟨rfl, rfl⟩ := h
  unfold gg
  rw [show 3 * a * b = 3 * (a * b) by ring, show 5 * a * b = 5 * (a * b) by ring]
  generalize a * b = x
  omega

lemma c404 (b : ℕ) : gg^[6] (19683 * b + 404) % 3 = 0 := by
  rw [Function.iterate_succ_apply, gs 19683 404 6561 674 b (by norm_num),
    Function.iterate_succ_apply, gs 32805 674 10935 1124 b (by norm_num),
    Function.iterate_succ_apply, gs 54675 1124 18225 1874 b (by norm_num),
    Function.iterate_succ_apply, gs 91125 1874 30375 3124 b (by norm_num),
    Function.iterate_succ_apply, gs 151875 3124 50625 5207 b (by norm_num),
    Function.iterate_succ_apply, gs 253125 5207 84375 8679 b (by norm_num), Function.iterate_zero_apply]
  omega

lemma c431 (b : ℕ) : gg^[7] (19683 * b + 431) % 3 = 0 := by
  rw [Function.iterate_succ_apply, gs 19683 431 6561 719 b (by norm_num),
    Function.iterate_succ_apply, gs 32805 719 10935 1199 b (by norm_num),
    Function.iterate_succ_apply, gs 54675 1199 18225 1999 b (by norm_num),
    Function.iterate_succ_apply, gs 91125 1999 30375 3332 b (by norm_num),
    Function.iterate_succ_apply, gs 151875 3332 50625 5554 b (by norm_num),
    Function.iterate_succ_apply, gs 253125 5554 84375 9257 b (by norm_num),
    Function.iterate_succ_apply, gs 421875 9257 140625 15429 b (by norm_num), Function.iterate_zero_apply]
  omega

lemma c443 (b : ℕ) : gg^[8] (19683 * b + 443) % 3 = 0 := by
  rw [Function.iterate_succ_apply, gs 19683 443 6561 739 b (by norm_num),
    Function.iterate_succ_apply, gs 32805 739 10935 1232 b (by norm_num),
    Function.iterate_succ_apply, gs 54675 1232 18225 2054 b (by norm_num),
    Function.iterate_succ_apply, gs 91125 2054 30375 3424 b (by norm_num),
    Function.iterate_succ_apply, gs 151875 3424 50625 5707 b (by norm_num),
    Function.iterate_succ_apply, gs 253125 5707 84375 9512 b (by norm_num),
    Function.iterate_succ_apply, gs 421875 9512 140625 15854 b (by norm_num),
    Function.iterate_succ_apply, gs 703125 15854 234375 26424 b (by norm_num), Function.iterate_zero_apply]
  omega

lemma c1133 (b : ℕ) : gg^[8] (19683 * b + 1133) % 3 = 0 := by
  rw [Function.iterate_succ_apply, gs 19683 1133 6561 1889 b (by norm_num),
    Function.iterate_succ_apply, gs 32805 1889 10935 3149 b (by norm_num),
    Function.iterate_succ_apply, gs 54675 3149 18225 5249 b (by norm_num),
    Function.iterate_succ_apply, gs 91125 5249 30375 8749 b (by norm_num),
    Function.iterate_succ_apply, gs 151875 8749 50625 14582 b (by norm_num),
    Function.iterate_succ_apply, gs 253125 14582 84375 24304 b (by norm_num),
    Function.iterate_succ_apply, gs 421875 24304 140625 40507 b (by norm_num),
    Function.iterate_succ_apply, gs 703125 40507 234375 67512 b (by norm_num), Function.iterate_zero_apply]
  omega

lemma c1151 (b : ℕ) : gg^[6] (19683 * b + 1151) % 3 = 0 := by
  rw [Function.iterate_succ_apply, gs 19683 1151 6561 1919 b (by norm_num),
    Function.iterate_succ_apply, gs 32805 1919 10935 3199 b (by norm_num),
    Function.iterate_succ_apply, gs 54675 3199 18225 5332 b (by norm_num),
    Function.iterate_succ_apply, gs 91125 5332 30375 8887 b (by norm_num),
    Function.iterate_succ_apply, gs 151875 8887 50625 14812 b (by norm_num),
    Function.iterate_succ_apply, gs 253125 14812 84375 24687 b (by norm_num), Function.iterate_zero_apply]
  omega

lemma c1160 (b : ℕ) : gg^[6] (19683 * b + 1160) % 3 = 0 := by
  rw [Function.iterate_succ_apply, gs 19683 1160 6561 1934 b (by norm_num),
    Function.iterate_succ_apply, gs 32805 1934 10935 3224 b (by norm_num),
    Function.iterate_succ_apply, gs 54675 3224 18225 5374 b (by norm_num),
    Function.iterate_succ_apply, gs 91125 5374 30375 8957 b (by norm_num),
    Function.iterate_succ_apply, gs 151875 8957 50625 14929 b (by norm_num),
    Function.iterate_succ_apply, gs 253125 14929 84375 24882 b (by norm_num), Function.iterate_zero_apply]
  omega

lemma c1172 (b : ℕ) : gg^[6] (19683 * b + 1172) % 3 = 0 := by
  rw [Function.iterate_succ_apply, gs 19683 1172 6561 1954 b (by norm_num),
    Function.iterate_succ_apply, gs 32805 1954 10935 3257 b (by norm_num),
    Function.iterate_succ_apply, gs 54675 3257 18225 5429 b (by norm_num),
    Function.iterate_succ_apply, gs 91125 5429 30375 9049 b (by norm_num),
    Function.iterate_succ_apply, gs 151875 9049 50625 15082 b (by norm_num),
    Function.iterate_succ_apply, gs 253125 15082 84375 25137 b (by norm_num), Function.iterate_zero_apply]
  omega

lemma c1232 (b : ℕ) : gg^[6] (19683 * b + 1232) % 3 = 0 := by
  rw [Function.iterate_succ_apply, gs 19683 1232 6561 2054 b (by norm_num),
    Function.iterate_succ_apply, gs 32805 2054 10935 3424 b (by norm_num),
    Function.iterate_succ_apply, gs 54675 3424 18225 5707 b (by norm_num),
    Function.iterate_succ_apply, gs 91125 5707 30375 9512 b (by norm_num),
    Function.iterate_succ_apply, gs 151875 9512 50625 15854 b (by norm_num),
    Function.iterate_succ_apply, gs 253125 15854 84375 26424 b (by norm_num), Function.iterate_zero_apply]
  omega

lemma c1244 (b : ℕ) : gg^[6] (19683 * b + 1244) % 3 = 0 := by
  rw [Function.iterate_succ_apply, gs 19683 1244 6561 2074 b (by norm_num),
    Function.iterate_succ_apply, gs 32805 2074 10935 3457 b (by norm_num),
    Function.iterate_succ_apply, gs 54675 3457 18225 5762 b (by norm_num),
    Function.iterate_succ_apply, gs 91125 5762 30375 9604 b (by norm_num),
    Function.iterate_succ_apply, gs 151875 9604 50625 16007 b (by norm_num),
    Function.iterate_succ_apply, gs 253125 16007 84375 26679 b (by norm_num), Function.iterate_zero_apply]
  omega

lemma c1253 (b : ℕ) : gg^[6] (19683 * b + 1253) % 3 = 0 := by
  rw [Function.iterate_succ_apply, gs 19683 1253 6561 2089 b (by norm_num),
    Function.iterate_succ_apply, gs 32805 2089 10935 3482 b (by norm_num),
    Function.iterate_succ_apply, gs 54675 3482 18225 5804 b (by norm_num),
    Function.iterate_succ_apply, gs 91125 5804 30375 9674 b (by norm_num),
    Function.iterate_succ_apply, gs 151875 9674 50625 16124 b (by norm_num),
    Function.iterate_succ_apply, gs 253125 16124 84375 26874 b (by norm_num), Function.iterate_zero_apply]
  omega

lemma c1271 (b : ℕ) : gg^[7] (19683 * b + 1271) % 3 = 0 := by
  rw [Function.iterate_succ_apply, gs 19683 1271 6561 2119 b (by norm_num),
    Function.iterate_succ_apply, gs 32805 2119 10935 3532 b (by norm_num),
    Function.iterate_succ_apply, gs 54675 3532 18225 5887 b (by norm_num),
    Function.iterate_succ_apply, gs 91125 5887 30375 9812 b (by norm_num),
    Function.iterate_succ_apply, gs 151875 9812 50625 16354 b (by norm_num),
    Function.iterate_succ_apply, gs 253125 16354 84375 27257 b (by norm_num),
    Function.iterate_succ_apply, gs 421875 27257 140625 45429 b (by norm_num), Function.iterate_zero_apply]
  omega

lemma c1862 (b : ℕ) : gg^[7] (19683 * b + 1862) % 3 = 0 := by
  rw [Function.iterate_succ_apply, gs 19683 1862 6561 3104 b (by norm_num),
    Function.iterate_succ_apply, gs 32805 3104 10935 5174 b (by norm_num),
    Function.iterate_succ_apply, gs 54675 5174 18225 8624 b (by norm_num),
    Function.iterate_succ_apply, gs 91125 8624 30375 14374 b (by norm_num),
    Function.iterate_succ_apply, gs 151875 14374 50625 23957 b (by norm_num),
    Function.iterate_succ_apply, gs 253125 23957 84375 39929 b (by norm_num),
    Function.iterate_succ_apply, gs 421875 39929 140625 66549 b (by norm_num), Function.iterate_zero_apply]
  omega

lemma c1889 (b : ℕ) : gg^[7] (19683 * b + 1889) % 3 = 0 := by
  rw [Function.iterate_succ_apply, gs 19683 1889 6561 3149 b (by norm_num),
    Function.iterate_succ_apply, gs 32805 3149 10935 5249 b (by norm_num),
    Function.iterate_succ_apply, gs 54675 5249 18225 8749 b (by norm_num),
    Function.iterate_succ_apply, gs 91125 8749 30375 14582 b (by norm_num),
    Function.iterate_succ_apply, gs 151875 14582 50625 24304 b (by norm_num),
    Function.iterate_succ_apply, gs 253125 24304 84375 40507 b (by norm_num),
    Function.iterate_succ_apply, gs 421875 40507 140625 67512 b (by norm_num), Function.iterate_zero_apply]
  omega

lemma c1901 (b : ℕ) : gg^[8] (19683 * b + 1901) % 3 = 0 := by
  rw [Function.iterate_succ_apply, gs 19683 1901 6561 3169 b (by norm_num),
    Function.iterate_succ_apply, gs 32805 3169 10935 5282 b (by norm_num),
    Function.iterate_succ_apply, gs 54675 5282 18225 8804 b (by norm_num),
    Function.iterate_succ_apply, gs 91125 8804 30375 14674 b (by norm_num),
    Function.iterate_succ_apply, gs 151875 14674 50625 24457 b (by norm_num),
    Function.iterate_succ_apply, gs 253125 24457 84375 40762 b (by norm_num),
    Function.iterate_succ_apply, gs 421875 40762 140625 67937 b (by norm_num),
    Function.iterate_succ_apply, gs 703125 67937 234375 113229 b (by norm_num), Function.iterate_zero_apply]
  omega

lemma c2000 (b : ℕ) : gg^[6] (19683 * b + 2000) % 3 = 0 := by
  rw [Function.iterate_succ_apply, gs 19683 2000 6561 3334 b (by norm_num),
    Function.iterate_succ_apply, gs 32805 3334 10935 5557 b (by norm_num),
    Function.iterate_succ_apply, gs 54675 5557 18225 9262 b (by norm_num),
    Function.iterate_succ_apply, gs 91125 9262 30375 15437 b (by norm_num),
    Function.iterate_succ_apply, gs 151875 15437 50625 25729 b (by norm_num),
    Function.iterate_succ_apply, gs 253125 25729 84375 42882 b (by norm_num), Function.iterate_zero_apply]
  omega

lemma c2591 (b : ℕ) : gg^[6] (19683 * b + 2591) % 3 = 0 := by
  rw [Function.iterate_succ_apply, gs 19683 2591 6561 4319 b (by norm_num),
    Function.iterate_succ_apply, gs 32805 4319 10935 7199 b (by norm_num),
    Function.iterate_succ_apply, gs 54675 7199 18225 11999 b (by norm_num),
    Function.iterate_succ_apply, gs 91125 11999 30375 19999 b (by norm_num),
    Function.iterate_succ_apply, gs 151875 19999 50625 33332 b (by norm_num),
    Function.iterate_succ_apply, gs 253125 33332 84375 55554 b (by norm_num), Function.iterate_zero_apply]
  omega

lemma c2609 (b : ℕ) : gg^[8] (19683 * b + 2609) % 3 = 0 := by
  rw [Function.iterate_succ_apply, gs 19683 2609 6561 4349 b (by norm_num),
    Function.iterate_succ_apply, gs 32805 4349 10935 7249 b (by norm_num),
    Function.iterate_succ_apply, gs 54675 7249 18225 12082 b (by norm_num),
    Function.iterate_succ_apply, gs 91125 12082 30375 20137 b (by norm_num),
    Function.iterate_succ_apply, gs 151875 20137 50625 33562 b (by norm_num),
    Function.iterate_succ_apply, gs 253125 33562 84375 55937 b (by norm_num),
    Function.iterate_succ_apply, gs 421875 55937 140625 93229 b (by norm_num),
    Function.iterate_succ_apply, gs 703125 93229 234375 155382 b (by norm_num), Function.iterate_zero_apply]
  omega

lemma c2702 (b : ℕ) : gg^[7] (19683 * b + 2702) % 3 = 0 := by
  rw [Function.iterate_succ_apply, gs 19683 2702 6561 4504 b (by norm_num),
    Function.iterate_succ_apply, gs 32805 4504 10935 7507 b (by norm_num),
    Function.iterate_succ_apply, gs 54675 7507 18225 12512 b (by norm_num),
    Function.iterate_succ_apply, gs 91125 12512 30375 20854 b (by norm_num),
    Function.iterate_succ_apply, gs 151875 20854 50625 34757 b (by norm_num),
    Function.iterate_succ_apply, gs 253125 34757 84375 57929 b (by norm_num),
    Function.iterate_succ_apply, gs 421875 57929 140625 96549 b (by norm_num), Function.iterate_zero_apply]
  omega

lemma c2711 (b : ℕ) : gg^[8] (19683 * b + 2711) % 3 = 0 := by
  rw [Function.iterate_succ_apply, gs 19683 2711 6561 4519 b (by norm_num),
    Function.iterate_succ_apply, gs 32805 4519 10935 7532 b (by norm_num),
    Function.iterate_succ_apply, gs 54675 7532 18225 12554 b (by norm_num),
    Function.iterate_succ_apply, gs 91125 12554 30375 20924 b (by norm_num),
    Function.iterate_succ_apply, gs 151875 20924 50625 34874 b (by norm_num),
    Function.iterate_succ_apply, gs 253125 34874 84375 58124 b (by norm_num),
    Function.iterate_succ_apply, gs 421875 58124 140625 96874 b (by norm_num),
    Function.iterate_succ_apply, gs 703125 96874 234375 161457 b (by norm_num), Function.iterate_zero_apply]
  omega

lemma c2729 (b : ℕ) : gg^[7] (19683 * b + 2729) % 3 = 0 := by
  rw [Function.iterate_succ_apply, gs 19683 2729 6561 4549 b (by norm_num),
    Function.iterate_succ_apply, gs 32805 4549 10935 7582 b (by norm_num),
    Function.iterate_succ_apply, gs 54675 7582 18225 12637 b (by norm_num),
    Function.iterate_succ_apply, gs 91125 12637 30375 21062 b (by norm_num),
    Function.iterate_succ_apply, gs 151875 21062 50625 35104 b (by norm_num),
    Function.iterate_succ_apply, gs 253125 35104 84375 58507 b (by norm_num),
    Function.iterate_succ_apply, gs 421875 58507 140625 97512 b (by norm_num), Function.iterate_zero_apply]
  omega

lemma c3320 (b : ℕ) : gg^[7] (19683 * b + 3320) % 3 = 0 := by
  rw [Function.iterate_succ_apply, gs 19683 3320 6561 5534 b (by norm_num),
    Function.iterate_succ_apply, gs 32805 5534 10935 9224 b (by norm_num),
    Function.iterate_succ_apply, gs 54675 9224 18225 15374 b (by norm_num),
    Function.iterate_succ_apply, gs 91125 15374 30375 25624 b (by norm_num),
    Function.iterate_succ_apply, gs 151875 25624 50625 42707 b (by norm_num),
    Function.iterate_succ_apply, gs 253125 42707 84375 71179 b (by norm_num),
    Function.iterate_succ_apply, gs 421875 71179 140625 118632 b (by norm_num), Function.iterate_zero_apply]
  omega

lemma c3338 (b : ℕ) : gg^[6] (19683 * b + 3338) % 3 = 0 := by
  rw [Function.iterate_succ_apply, gs 19683 3338 6561 5564 b (by norm_num),
    Function.iterate_succ_apply, gs 32805 5564 10935 9274 b (by norm_num),
    Function.iterate_succ_apply, gs 54675 9274 18225 15457 b (by norm_num),
    Function.iterate_succ_apply, gs 91125 15457 30375 25762 b (by norm_num),
    Function.iterate_succ_apply, gs 151875 25762 50625 42937 b (by norm_num),
    Function.iterate_succ_apply, gs 253125 42937 84375 71562 b (by norm_num), Function.iterate_zero_apply]
  omega

lemma c3347 (b : ℕ) : gg^[6] (19683 * b + 3347) % 3 = 0 := by
  rw [Function.iterate_succ_apply, gs 19683 3347 6561 5579 b (by norm_num),
    Function.iterate_succ_apply, gs 32805 5579 10935 9299 b (by norm_num),
    Function.iterate_succ_apply, gs 54675 9299 18225 15499 b (by norm_num),
    Function.iterate_succ_apply, gs 91125 15499 30375 25832 b (by norm_num),
    Function.iterate_succ_apply, gs 151875 25832 50625 43054 b (by norm_num),
    Function.iterate_succ_apply, gs 253125 43054 84375 71757 b (by norm_num), Function.iterate_zero_apply]
  omega

lemma c3359 (b : ℕ) : gg^[6] (19683 * b + 3359) % 3 = 0 := by
  rw [Function.iterate_succ_apply, gs 19683 3359 6561 5599 b (by norm_num),
    Function.iterate_succ_apply, gs 32805 5599 10935 9332 b (by norm_num),
    Function.iterate_succ_apply, gs 54675 9332 18225 15554 b (by norm_num),
    Function.iterate_succ_apply, gs 91125 15554 30375 25924 b (by norm_num),
    Function.iterate_succ_apply, gs 151875 25924 50625 43207 b (by norm_num),
    Function.iterate_succ_apply, gs 253125 43207 84375 72012 b (by norm_num), Function.iterate_zero_apply]
  omega

lemma c3419 (b : ℕ) : gg^[6] (19683 * b + 3419) % 3 = 0 := by
  rw [Function.iterate_succ_apply, gs 19683 3419 6561 5699 b (by norm_num),
    Function.iterate_succ_apply, gs 32805 5699 10935 9499 b (by norm_num),
    Function.iterate_succ_apply, gs 54675 9499 18225 15832 b (by norm_num),
    Function.iterate_succ_apply, gs 91125 15832 30375 26387 b (by norm_num),
    Function.iterate_succ_apply, gs 151875 26387 50625 43979 b (by norm_num),
    Function.iterate_succ_apply, gs 253125 43979 84375 73299 b (by norm_num), Function.iterate_zero_apply]
  omega

lemma c3431 (b : ℕ) : gg^[6] (19683 * b + 3431) % 3 = 0 := by
  rw [Function.iterate_succ_apply, gs 19683 3431 6561 5719 b (by norm_num),
    Function.iterate_succ_apply, gs 32805 5719 10935 9532 b (by norm_num),
    Function.iterate_succ_apply, gs 54675 9532 18225 15887 b (by norm_num),
    Function.iterate_succ_apply, gs 91125 15887 30375 26479 b (by norm_num),
    Function.iterate_succ_apply, gs 151875 26479 50625 44132 b (by norm_num),
    Function.iterate_succ_apply, gs 253125 44132 84375 73554 b (by norm_num), Function.iterate_zero_apply]
  omega

lemma c3440 (b : ℕ) : gg^[6] (19683 * b + 3440) % 3 = 0 := by
  rw [Function.iterate_succ_apply, gs 19683 3440 6561 5734 b (by norm_num),
    Function.iterate_succ_apply, gs 32805 5734 10935 9557 b (by norm_num),
    Function.iterate_succ_apply, gs 54675 9557 18225 15929 b (by norm_num),
    Function.iterate_succ_apply, gs 91125 15929 30375 26549 b (by norm_num),
    Function.iterate_succ_apply, gs 151875 26549 50625 44249 b (by norm_num),
    Function.iterate_succ_apply, gs 253125 44249 84375 73749 b (by norm_num), Function.iterate_zero_apply]
  omega

lemma c4067 (b : ℕ) : gg^[8] (19683 * b + 4067) % 3 = 0 := by
  rw [Function.iterate_succ_apply, gs 19683 4067 6561 6779 b (by norm_num),
    Function.iterate_succ_apply, gs 32805 6779 10935 11299 b (by norm_num),
    Function.iterate_succ_apply, gs 54675 11299 18225 18832 b (by norm_num),
    Function.iterate_succ_apply, gs 91125 18832 30375 31387 b (by norm_num),
    Function.iterate_succ_apply, gs 151875 31387 50625 52312 b (by norm_num),
    Function.iterate_succ_apply, gs 253125 52312 84375 87187 b (by norm_num),
    Function.iterate_succ_apply, gs 421875 87187 140625 145312 b (by norm_num),
    Function.iterate_succ_apply, gs 703125 145312 234375 242187 b (by norm_num), Function.iterate_zero_apply]
  omega

lemma c4160 (b : ℕ) : gg^[7] (19683 * b + 4160) % 3 = 0 := by
  rw [Function.iterate_succ_apply, gs 19683 4160 6561 6934 b (by norm_num),
    Function.iterate_succ_apply, gs 32805 6934 10935 11557 b (by norm_num),
    Function.iterate_succ_apply, gs 54675 11557 18225 19262 b (by norm_num),
    Function.iterate_succ_apply, gs 91125 19262 30375 32104 b (by norm_num),
    Function.iterate_succ_apply, gs 151875 32104 50625 53507 b (by norm_num),
    Function.iterate_succ_apply, gs 253125 53507 84375 89179 b (by norm_num),
    Function.iterate_succ_apply, gs 421875 89179 140625 148632 b (by norm_num), Function.iterate_zero_apply]
  omega

lemma c4169 (b : ℕ) : gg^[8] (19683 * b + 4169) % 3 = 0 := by
  rw [Function.iterate_succ_apply, gs 19683 4169 6561 6949 b (by norm_num),
    Function.iterate_succ_apply, gs 32805 6949 10935 11582 b (by norm_num),
    Function.iterate_succ_apply, gs 54675 11582 18225 19304 b (by norm_num),
    Function.iterate_succ_apply, gs 91125 19304 30375 32174 b (by norm_num),
    Function.iterate_succ_apply, gs 151875 32174 50625 53624 b (by norm_num),
    Function.iterate_succ_apply, gs 253125 53624 84375 89374 b (by norm_num),
    Function.iterate_succ_apply, gs 421875 89374 140625 148957 b (by norm_num),
    Function.iterate_succ_apply, gs 703125 148957 234375 248262 b (by norm_num), Function.iterate_zero_apply]
  omega

lemma c4187 (b : ℕ) : gg^[6] (19683 * b + 4187) % 3 = 0 := by
  rw [Function.iterate_succ_apply, gs 19683 4187 6561 6979 b (by norm_num),
    Function.iterate_succ_apply, gs 32805 6979 10935 11632 b (by norm_num),
    Function.iterate_succ_apply, gs 54675 11632 18225 19387 b (by norm_num),
    Function.iterate_succ_apply, gs 91125 19387 30375 32312 b (by norm_num),
    Function.iterate_succ_apply, gs 151875 32312 50625 53854 b (by norm_num),
    Function.iterate_succ_apply, gs 253125 53854 84375 89757 b (by norm_num), Function.iterate_zero_apply]
  omega

lemma c4778 (b : ℕ) : gg^[6] (19683 * b + 4778) % 3 = 0 := by
  rw [Function.iterate_succ_apply, gs 19683 4778 6561 7964 b (by norm_num),
    Function.iterate_succ_apply, gs 32805 7964 10935 13274 b (by norm_num),
    Function.iterate_succ_apply, gs 54675 13274 18225 22124 b (by norm_num),
    Function.iterate_succ_apply, gs 91125 22124 30375 36874 b (by norm_num),
    Function.iterate_succ_apply, gs 151875 36874 50625 61457 b (by norm_num),
    Function.iterate_succ_apply, gs 253125 61457 84375 102429 b (by norm_num), Function.iterate_zero_apply]
  omega

lemma c4796 (b : ℕ) : gg^[7] (19683 * b + 4796) % 3 = 0 := by
  rw [Function.iterate_succ_apply, gs 19683 4796 6561 7994 b (by norm_num),
    Function.iterate_succ_apply, gs 32805 7994 10935 13324 b (by norm_num),
    Function.iterate_succ_apply, gs 54675 13324 18225 22207 b (by norm_num),
    Function.iterate_succ_apply, gs 91125 22207 30375 37012 b (by norm_num),
    Function.iterate_succ_apply, gs 151875 37012 50625 61687 b (by norm_num),
    Function.iterate_succ_apply, gs 253125 61687 84375 102812 b (by norm_num),
    Function.iterate_succ_apply, gs 421875 102812 140625 171354 b (by norm_num), Function.iterate_zero_apply]
  omega

lemma c4817 (b : ℕ) : gg^[7] (19683 * b + 4817) % 3 = 0 := by
  rw [Function.iterate_succ_apply, gs 19683 4817 6561 8029 b (by norm_num),
    Function.iterate_succ_apply, gs 32805 8029 10935 13382 b (by norm_num),
    Function.iterate_succ_apply, gs 54675 13382 18225 22304 b (by norm_num),
    Function.iterate_succ_apply, gs 91125 22304 30375 37174 b (by norm_num),
    Function.iterate_succ_apply, gs 151875 37174 50625 61957 b (by norm_num),
    Function.iterate_succ_apply, gs 253125 61957 84375 103262 b (by norm_num),
    Function.iterate_succ_apply, gs 421875 103262 140625 172104 b (by norm_num), Function.iterate_zero_apply]
  omega

lemma c4877 (b : ℕ) : gg^[7] (19683 * b + 4877) % 3 = 0 := by
  rw [Function.iterate_succ_apply, gs 19683 4877 6561 8129 b (by norm_num),
    Function.iterate_succ_apply, gs 32805 8129 10935 13549 b (by norm_num),
    Function.iterate_succ_apply, gs 54675 13549 18225 22582 b (by norm_num),
    Function.iterate_succ_apply, gs 91125 22582 30375 37637 b (by norm_num),
    Function.iterate_succ_apply, gs 151875 37637 50625 62729 b (by norm_num),
    Function.iterate_succ_apply, gs 253125 62729 84375 104549 b (by norm_num),
    Function.iterate_succ_apply, gs 421875 104549 140625 174249 b (by norm_num), Function.iterate_zero_apply]
  omega

lemma c4898 (b : ℕ) : gg^[7] (19683 * b + 4898) % 3 = 0 := by
  rw [Function.iterate_succ_apply, gs 19683 4898 6561 8164 b (by norm_num),
    Function.iterate_succ_apply, gs 32805 8164 10935 13607 b (by norm_num),
    Function.iterate_succ_apply, gs 54675 13607 18225 22679 b (by norm_num),
    Function.iterate_succ_apply, gs 91125 22679 30375 37799 b (by norm_num),
    Function.iterate_succ_apply, gs 151875 37799 50625 62999 b (by norm_num),
    Function.iterate_succ_apply, gs 253125 62999 84375 104999 b (by norm_num),
    Function.iterate_succ_apply, gs 421875 104999 140625 174999 b (by norm_num), Function.iterate_zero_apply]
  omega

lemma c5525 (b : ℕ) : gg^[6] (19683 * b + 5525) % 3 = 0 := by
  rw [Function.iterate_succ_apply, gs 19683 5525 6561 9209 b (by norm_num),
    Function.iterate_succ_apply, gs 32805 9209 10935 15349 b (by norm_num),
    Function.iterate_succ_apply, gs 54675 15349 18225 25582 b (by norm_num),
    Function.iterate_succ_apply, gs 91125 25582 30375 42637 b (by norm_num),
    Function.iterate_succ_apply, gs 151875 42637 50625 71062 b (by norm_num),
    Function.iterate_succ_apply, gs 253125 71062 84375 118437 b (by norm_num), Function.iterate_zero_apply]
  omega

lemma c5534 (b : ℕ) : gg^[6] (19683 * b + 5534) % 3 = 0 := by
  rw [Function.iterate_succ_apply, gs 19683 5534 6561 9224 b (by norm_num),
    Function.iterate_succ_apply, gs 32805 9224 10935 15374 b (by norm_num),
    Function.iterate_succ_apply, gs 54675 15374 18225 25624 b (by norm_num),
    Function.iterate_succ_apply, gs 91125 25624 30375 42707 b (by norm_num),
    Function.iterate_succ_apply, gs 151875 42707 50625 71179 b (by norm_num),
    Function.iterate_succ_apply, gs 253125 71179 84375 118632 b (by norm_num), Function.iterate_zero_apply]
  omega

lemma c5546 (b : ℕ) : gg^[6] (19683 * b + 5546) % 3 = 0 := by
  rw [Function.iterate_succ_apply, gs 19683 5546 6561 9244 b (by norm_num),
    Function.iterate_succ_apply, gs 32805 9244 10935 15407 b (by norm_num),
    Function.iterate_succ_apply, gs 54675 15407 18225 25679 b (by norm_num),
    Function.iterate_succ_apply, gs 91125 25679 30375 42799 b (by norm_num),
    Function.iterate_succ_apply, gs 151875 42799 50625 71332 b (by norm_num),
    Function.iterate_succ_apply, gs 253125 71332 84375 118887 b (by norm_num), Function.iterate_zero_apply]
  omega

lemma c5606 (b : ℕ) : gg^[6] (19683 * b + 5606) % 3 = 0 := by
  rw [Function.iterate_succ_apply, gs 19683 5606 6561 9344 b (by norm_num),
    Function.iterate_succ_apply, gs 32805 9344 10935 15574 b (by norm_num),
    Function.iterate_succ_apply, gs 54675 15574 18225 25957 b (by norm_num),
    Function.iterate_succ_apply, gs 91125 25957 30375 43262 b (by norm_num),
    Function.iterate_succ_apply, gs 151875 43262 50625 72104 b (by norm_num),
    Function.iterate_succ_apply, gs 253125 72104 84375 120174 b (by norm_num), Function.iterate_zero_apply]
  omega

lemma c5618 (b : ℕ) : gg^[6] (19683 * b + 5618) % 3 = 0 := by
  rw [Function.iterate_succ_apply, gs 19683 5618 6561 9364 b (by norm_num),
    Function.iterate_succ_apply, gs 32805 9364 10935 15607 b (by norm_num),
    Function.iterate_succ_apply, gs 54675 15607 18225 26012 b (by norm_num),
    Function.iterate_succ_apply, gs 91125 26012 30375 43354 b (by norm_num),
    Function.iterate_succ_apply, gs 151875 43354 50625 72257 b (by norm_num),
    Function.iterate_succ_apply, gs 253125 72257 84375 120429 b (by norm_num), Function.iterate_zero_apply]
  omega

lemma c5627 (b : ℕ) : gg^[6] (19683 * b + 5627) % 3 = 0 := by
  rw [Function.iterate_succ_apply, gs 19683 5627 6561 9379 b (by norm_num),
    Function.iterate_succ_apply, gs 32805 9379 10935 15632 b (by norm_num),
    Function.iterate_succ_apply, gs 54675 15632 18225 26054 b (by norm_num),
    Function.iterate_succ_apply, gs 91125 26054 30375 43424 b (by norm_num),
    Function.iterate_succ_apply, gs 151875 43424 50625 72374 b (by norm_num),
    Function.iterate_succ_apply, gs 253125 72374 84375 120624 b (by norm_num), Function.iterate_zero_apply]
  omega

lemma c5645 (b : ℕ) : gg^[8] (19683 * b + 5645) % 3 = 0 := by
  rw [Function.iterate_succ_apply, gs 19683 5645 6561 9409 b (by norm_num),
    Function.iterate_succ_apply, gs 32805 9409 10935 15682 b (by norm_num),
    Function.iterate_succ_apply, gs 54675 15682 18225 26137 b (by norm_num),
    Function.iterate_succ_apply, gs 91125 26137 30375 43562 b (by norm_num),
    Function.iterate_succ_apply, gs 151875 43562 50625 72604 b (by norm_num),
    Function.iterate_succ_apply, gs 253125 72604 84375 121007 b (by norm_num),
    Function.iterate_succ_apply, gs 421875 121007 140625 201679 b (by norm_num),
    Function.iterate_succ_apply, gs 703125 201679 234375 336132 b (by norm_num), Function.iterate_zero_apply]
  omega

lemma c6254 (b : ℕ) : gg^[7] (19683 * b + 6254) % 3 = 0 := by
  rw [Function.iterate_succ_apply, gs 19683 6254 6561 10424 b (by norm_num),
    Function.iterate_succ_apply, gs 32805 10424 10935 17374 b (by norm_num),
    Function.iterate_succ_apply, gs 54675 17374 18225 28957 b (by norm_num),
    Function.iterate_succ_apply, gs 91125 28957 30375 48262 b (by norm_num),
    Function.iterate_succ_apply, gs 151875 48262 50625 80437 b (by norm_num),
    Function.iterate_succ_apply, gs 253125 80437 84375 134062 b (by norm_num),
    Function.iterate_succ_apply, gs 421875 134062 140625 223437 b (by norm_num), Function.iterate_zero_apply]
  omega

lemma c6275 (b : ℕ) : gg^[7] (19683 * b + 6275) % 3 = 0 := by
  rw [Function.iterate_succ_apply, gs 19683 6275 6561 10459 b (by norm_num),
    Function.iterate_succ_apply, gs 32805 10459 10935 17432 b (by norm_num),
    Function.iterate_succ_apply, gs 54675 17432 18225 29054 b (by norm_num),
    Function.iterate_succ_apply, gs 91125 29054 30375 48424 b (by norm_num),
    Function.iterate_succ_apply, gs 151875 48424 50625 80707 b (by norm_num),
    Function.iterate_succ_apply, gs 253125 80707 84375 134512 b (by norm_num),
    Function.iterate_succ_apply, gs 421875 134512 140625 224187 b (by norm_num), Function.iterate_zero_apply]
  omega

lemma c6335 (b : ℕ) : gg^[7] (19683 * b + 6335) % 3 = 0 := by
  rw [Function.iterate_succ_apply, gs 19683 6335 6561 10559 b (by norm_num),
    Function.iterate_succ_apply, gs 32805 10559 10935 17599 b (by norm_num),
    Function.iterate_succ_apply, gs 54675 17599 18225 29332 b (by norm_num),
    Function.iterate_succ_apply, gs 91125 29332 30375 48887 b (by norm_num),
    Function.iterate_succ_apply, gs 151875 48887 50625 81479 b (by norm_num),
    Function.iterate_succ_apply, gs 253125 81479 84375 135799 b (by norm_num),
    Function.iterate_succ_apply, gs 421875 135799 140625 226332 b (by norm_num), Function.iterate_zero_apply]
  omega

lemma c6356 (b : ℕ) : gg^[7] (19683 * b + 6356) % 3 = 0 := by
  rw [Function.iterate_succ_apply, gs 19683 6356 6561 10594 b (by norm_num),
    Function.iterate_succ_apply, gs 32805 10594 10935 17657 b (by norm_num),
    Function.iterate_succ_apply, gs 54675 17657 18225 29429 b (by norm_num),
    Function.iterate_succ_apply, gs 91125 29429 30375 49049 b (by norm_num),
    Function.iterate_succ_apply, gs 151875 49049 50625 81749 b (by norm_num),
    Function.iterate_succ_apply, gs 253125 81749 84375 136249 b (by norm_num),
    Function.iterate_succ_apply, gs 421875 136249 140625 227082 b (by norm_num), Function.iterate_zero_apply]
  omega

lemma c6374 (b : ℕ) : gg^[6] (19683 * b + 6374) % 3 = 0 := by
  rw [Function.iterate_succ_apply, gs 19683 6374 6561 10624 b (by norm_num),
    Function.iterate_succ_apply, gs 32805 10624 10935 17707 b (by norm_num),
    Function.iterate_succ_apply, gs 54675 17707 18225 29512 b (by norm_num),
    Function.iterate_succ_apply, gs 91125 29512 30375 49187 b (by norm_num),
    Function.iterate_succ_apply, gs 151875 49187 50625 81979 b (by norm_num),
    Function.iterate_succ_apply, gs 253125 81979 84375 136632 b (by norm_num), Function.iterate_zero_apply]
  omega

lemma c6965 (b : ℕ) : gg^[6] (19683 * b + 6965) % 3 = 0 := by
  rw [Function.iterate_succ_apply, gs 19683 6965 6561 11609 b (by norm_num),
    Function.iterate_succ_apply, gs 32805 11609 10935 19349 b (by norm_num),
    Function.iterate_succ_apply, gs 54675 19349 18225 32249 b (by norm_num),
    Function.iterate_succ_apply, gs 91125 32249 30375 53749 b (by norm_num),
    Function.iterate_succ_apply, gs 151875 53749 50625 89582 b (by norm_num),
    Function.iterate_succ_apply, gs 253125 89582 84375 149304 b (by norm_num), Function.iterate_zero_apply]
  omega

lemma c6992 (b : ℕ) : gg^[7] (19683 * b + 6992) % 3 = 0 := by
  rw [Function.iterate_succ_apply, gs 19683 6992 6561 11654 b (by norm_num),
    Function.iterate_succ_apply, gs 32805 11654 10935 19424 b (by norm_num),
    Function.iterate_succ_apply, gs 54675 19424 18225 32374 b (by norm_num),
    Function.iterate_succ_apply, gs 91125 32374 30375 53957 b (by norm_num),
    Function.iterate_succ_apply, gs 151875 53957 50625 89929 b (by norm_num),
    Function.iterate_succ_apply, gs 253125 89929 84375 149882 b (by norm_num),
    Function.iterate_succ_apply, gs 421875 149882 140625 249804 b (by norm_num), Function.iterate_zero_apply]
  omega

lemma c7064 (b : ℕ) : gg^[8] (19683 * b + 7064) % 3 = 0 := by
  rw [Function.iterate_succ_apply, gs 19683 7064 6561 11774 b (by norm_num),
    Function.iterate_succ_apply, gs 32805 11774 10935 19624 b (by norm_num),
    Function.iterate_succ_apply, gs 54675 19624 18225 32707 b (by norm_num),
    Function.iterate_succ_apply, gs 91125 32707 30375 54512 b (by norm_num),
    Function.iterate_succ_apply, gs 151875 54512 50625 90854 b (by norm_num),
    Function.iterate_succ_apply, gs 253125 90854 84375 151424 b (by norm_num),
    Function.iterate_succ_apply, gs 421875 151424 140625 252374 b (by norm_num),
    Function.iterate_succ_apply, gs 703125 252374 234375 420624 b (by norm_num), Function.iterate_zero_apply]
  omega

lemma c7076 (b : ℕ) : gg^[8] (19683 * b + 7076) % 3 = 0 := by
  rw [Function.iterate_succ_apply, gs 19683 7076 6561 11794 b (by norm_num),
    Function.iterate_succ_apply, gs 32805 11794 10935 19657 b (by norm_num),
    Function.iterate_succ_apply, gs 54675 19657 18225 32762 b (by norm_num),
    Function.iterate_succ_apply, gs 91125 32762 30375 54604 b (by norm_num),
    Function.iterate_succ_apply, gs 151875 54604 50625 91007 b (by norm_num),
    Function.iterate_succ_apply, gs 253125 91007 84375 151679 b (by norm_num),
    Function.iterate_succ_apply, gs 421875 151679 140625 252799 b (by norm_num),
    Function.iterate_succ_apply, gs 703125 252799 234375 421332 b (by norm_num), Function.iterate_zero_apply]
  omega

lemma c7103 (b : ℕ) : gg^[8] (19683 * b + 7103) % 3 = 0 := by
  rw [Function.iterate_succ_apply, gs 19683 7103 6561 11839 b (by norm_num),
    Function.iterate_succ_apply, gs 32805 11839 10935 19732 b (by norm_num),
    Function.iterate_succ_apply, gs 54675 19732 18225 32887 b (by norm_num),
    Function.iterate_succ_apply, gs 91125 32887 30375 54812 b (by norm_num),
    Function.iterate_succ_apply, gs 151875 54812 50625 91354 b (by norm_num),
    Function.iterate_succ_apply, gs 253125 91354 84375 152257 b (by norm_num),
    Function.iterate_succ_apply, gs 421875 152257 140625 253762 b (by norm_num),
    Function.iterate_succ_apply, gs 703125 253762 234375 422937 b (by norm_num), Function.iterate_zero_apply]
  omega

lemma c7712 (b : ℕ) : gg^[6] (19683 * b + 7712) % 3 = 0 := by
  rw [Function.iterate_succ_apply, gs 19683 7712 6561 12854 b (by norm_num),
    Function.iterate_succ_apply, gs 32805 12854 10935 21424 b (by norm_num),
    Function.iterate_succ_apply, gs 54675 21424 18225 35707 b (by norm_num),
    Function.iterate_succ_apply, gs 91125 35707 30375 59512 b (by norm_num),
    Function.iterate_succ_apply, gs 151875 59512 50625 99187 b (by norm_num),
    Function.iterate_succ_apply, gs 253125 99187 84375 165312 b (by norm_num), Function.iterate_zero_apply]
  omega

lemma c7721 (b : ℕ) : gg^[6] (19683 * b + 7721) % 3 = 0 := by
  rw [Function.iterate_succ_apply, gs 19683 7721 6561 12869 b (by norm_num),
    Function.iterate_succ_apply, gs 32805 12869 10935 21449 b (by norm_num),
    Function.iterate_succ_apply, gs 54675 21449 18225 35749 b (by norm_num),
    Function.iterate_succ_apply, gs 91125 35749 30375 59582 b (by norm_num),
    Function.iterate_succ_apply, gs 151875 59582 50625 99304 b (by norm_num),
    Function.iterate_succ_apply, gs 253125 99304 84375 165507 b (by norm_num), Function.iterate_zero_apply]
  omega

lemma c7733 (b : ℕ) : gg^[6] (19683 * b + 7733) % 3 = 0 := by
  rw [Function.iterate_succ_apply, gs 19683 7733 6561 12889 b (by norm_num),
    Function.iterate_succ_apply, gs 32805 12889 10935 21482 b (by norm_num),
    Function.iterate_succ_apply, gs 54675 21482 18225 35804 b (by norm_num),
    Function.iterate_succ_apply, gs 91125 35804 30375 59674 b (by norm_num),
    Function.iterate_succ_apply, gs 151875 59674 50625 99457 b (by norm_num),
    Function.iterate_succ_apply, gs 253125 99457 84375 165762 b (by norm_num), Function.iterate_zero_apply]
  omega

lemma c7793 (b : ℕ) : gg^[6] (19683 * b + 7793) % 3 = 0 := by
  rw [Function.iterate_succ_apply, gs 19683 7793 6561 12989 b (by norm_num),
    Function.iterate_succ_apply, gs 32805 12989 10935 21649 b (by norm_num),
    Function.iterate_succ_apply, gs 54675 21649 18225 36082 b (by norm_num),
    Function.iterate_succ_apply, gs 91125 36082 30375 60137 b (by norm_num),
    Function.iterate_succ_apply, gs 151875 60137 50625 100229 b (by norm_num),
    Function.iterate_succ_apply, gs 253125 100229 84375 167049 b (by norm_num), Function.iterate_zero_apply]
  omega

lemma c7805 (b : ℕ) : gg^[6] (19683 * b + 7805) % 3 = 0 := by
  rw [Function.iterate_succ_apply, gs 19683 7805 6561 13009 b (by norm_num),
    Function.iterate_succ_apply, gs 32805 13009 10935 21682 b (by norm_num),
    Function.iterate_succ_apply, gs 54675 21682 18225 36137 b (by norm_num),
    Function.iterate_succ_apply, gs 91125 36137 30375 60229 b (by norm_num),
    Function.iterate_succ_apply, gs 151875 60229 50625 100382 b (by norm_num),
    Function.iterate_succ_apply, gs 253125 100382 84375 167304 b (by norm_num), Function.iterate_zero_apply]
  omega

lemma c7814 (b : ℕ) : gg^[6] (19683 * b + 7814) % 3 = 0 := by
  rw [Function.iterate_succ_apply, gs 19683 7814 6561 13024 b (by norm_num),
    Function.iterate_succ_apply, gs 32805 13024 10935 21707 b (by norm_num),
    Function.iterate_succ_apply, gs 54675 21707 18225 36179 b (by norm_num),
    Function.iterate_succ_apply, gs 91125 36179 30375 60299 b (by norm_num),
    Function.iterate_succ_apply, gs 151875 60299 50625 100499 b (by norm_num),
    Function.iterate_succ_apply, gs 253125 100499 84375 167499 b (by norm_num), Function.iterate_zero_apply]
  omega

lemma c7832 (b : ℕ) : gg^[7] (19683 * b + 7832) % 3 = 0 := by
  rw [Function.iterate_succ_apply, gs 19683 7832 6561 13054 b (by norm_num),
    Function.iterate_succ_apply, gs 32805 13054 10935 21757 b (by norm_num),
    Function.iterate_succ_apply, gs 54675 21757 18225 36262 b (by norm_num),
    Function.iterate_succ_apply, gs 91125 36262 30375 60437 b (by norm_num),
    Function.iterate_succ_apply, gs 151875 60437 50625 100729 b (by norm_num),
    Function.iterate_succ_apply, gs 253125 100729 84375 167882 b (by norm_num),
    Function.iterate_succ_apply, gs 421875 167882 140625 279804 b (by norm_num), Function.iterate_zero_apply]
  omega

lemma c8423 (b : ℕ) : gg^[7] (19683 * b + 8423) % 3 = 0 := by
  rw [Function.iterate_succ_apply, gs 19683 8423 6561 14039 b (by norm_num),
    Function.iterate_succ_apply, gs 32805 14039 10935 23399 b (by norm_num),
    Function.iterate_succ_apply, gs 54675 23399 18225 38999 b (by norm_num),
    Function.iterate_succ_apply, gs 91125 38999 30375 64999 b (by norm_num),
    Function.iterate_succ_apply, gs 151875 64999 50625 108332 b (by norm_num),
    Function.iterate_succ_apply, gs 253125 108332 84375 180554 b (by norm_num),
    Function.iterate_succ_apply, gs 421875 180554 140625 300924 b (by norm_num), Function.iterate_zero_apply]
  omega

lemma c8450 (b : ℕ) : gg^[7] (19683 * b + 8450) % 3 = 0 := by
  rw [Function.iterate_succ_apply, gs 19683 8450 6561 14084 b (by norm_num),
    Function.iterate_succ_apply, gs 32805 14084 10935 23474 b (by norm_num),
    Function.iterate_succ_apply, gs 54675 23474 18225 39124 b (by norm_num),
    Function.iterate_succ_apply, gs 91125 39124 30375 65207 b (by norm_num),
    Function.iterate_succ_apply, gs 151875 65207 50625 108679 b (by norm_num),
    Function.iterate_succ_apply, gs 253125 108679 84375 181132 b (by norm_num),
    Function.iterate_succ_apply, gs 421875 181132 140625 301887 b (by norm_num), Function.iterate_zero_apply]
  omega

lemma c8522 (b : ℕ) : gg^[8] (19683 * b + 8522) % 3 = 0 := by
  rw [Function.iterate_succ_apply, gs 19683 8522 6561 14204 b (by norm_num),
    Function.iterate_succ_apply, gs 32805 14204 10935 23674 b (by norm_num),
    Function.iterate_succ_apply, gs 54675 23674 18225 39457 b (by norm_num),
    Function.iterate_succ_apply, gs 91125 39457 30375 65762 b (by norm_num),
    Function.iterate_succ_apply, gs 151875 65762 50625 109604 b (by norm_num),
    Function.iterate_succ_apply, gs 253125 109604 84375 182674 b (by norm_num),
    Function.iterate_succ_apply, gs 421875 182674 140625 304457 b (by norm_num),
    Function.iterate_succ_apply, gs 703125 304457 234375 507429 b (by norm_num), Function.iterate_zero_apply]
  omega

lemma c8534 (b : ℕ) : gg^[8] (19683 * b + 8534) % 3 = 0 := by
  rw [Function.iterate_succ_apply, gs 19683 8534 6561 14224 b (by norm_num),
    Function.iterate_succ_apply, gs 32805 14224 10935 23707 b (by norm_num),
    Function.iterate_succ_apply, gs 54675 23707 18225 39512 b (by norm_num),
    Function.iterate_succ_apply, gs 91125 39512 30375 65854 b (by norm_num),
    Function.iterate_succ_apply, gs 151875 65854 50625 109757 b (by norm_num),
    Function.iterate_succ_apply, gs 253125 109757 84375 182929 b (by norm_num),
    Function.iterate_succ_apply, gs 421875 182929 140625 304882 b (by norm_num),
    Function.iterate_succ_apply, gs 703125 304882 234375 508137 b (by norm_num), Function.iterate_zero_apply]
  omega

lemma c8561 (b : ℕ) : gg^[6] (19683 * b + 8561) % 3 = 0 := by
  rw [Function.iterate_succ_apply, gs 19683 8561 6561 14269 b (by norm_num),
    Function.iterate_succ_apply, gs 32805 14269 10935 23782 b (by norm_num),
    Function.iterate_succ_apply, gs 54675 23782 18225 39637 b (by norm_num),
    Function.iterate_succ_apply, gs 91125 39637 30375 66062 b (by norm_num),
    Function.iterate_succ_apply, gs 151875 66062 50625 110104 b (by norm_num),
    Function.iterate_succ_apply, gs 253125 110104 84375 183507 b (by norm_num), Function.iterate_zero_apply]
  omega

lemma c9152 (b : ℕ) : gg^[6] (19683 * b + 9152) % 3 = 0 := by
  rw [Function.iterate_succ_apply, gs 19683 9152 6561 15254 b (by norm_num),
    Function.iterate_succ_apply, gs 32805 15254 10935 25424 b (by norm_num),
    Function.iterate_succ_apply, gs 54675 25424 18225 42374 b (by norm_num),
    Function.iterate_succ_apply, gs 91125 42374 30375 70624 b (by norm_num),
    Function.iterate_succ_apply, gs 151875 70624 50625 117707 b (by norm_num),
    Function.iterate_succ_apply, gs 253125 117707 84375 196179 b (by norm_num), Function.iterate_zero_apply]
  omega

lemma c9179 (b : ℕ) : gg^[8] (19683 * b + 9179) % 3 = 0 := by
  rw [Function.iterate_succ_apply, gs 19683 9179 6561 15299 b (by norm_num),
    Function.iterate_succ_apply, gs 32805 15299 10935 25499 b (by norm_num),
    Function.iterate_succ_apply, gs 54675 25499 18225 42499 b (by norm_num),
    Function.iterate_succ_apply, gs 91125 42499 30375 70832 b (by norm_num),
    Function.iterate_succ_apply, gs 151875 70832 50625 118054 b (by norm_num),
    Function.iterate_succ_apply, gs 253125 118054 84375 196757 b (by norm_num),
    Function.iterate_succ_apply, gs 421875 196757 140625 327929 b (by norm_num),
    Function.iterate_succ_apply, gs 703125 327929 234375 546549 b (by norm_num), Function.iterate_zero_apply]
  omega

lemma c9191 (b : ℕ) : gg^[8] (19683 * b + 9191) % 3 = 0 := by
  rw [Function.iterate_succ_apply, gs 19683 9191 6561 15319 b (by norm_num),
    Function.iterate_succ_apply, gs 32805 15319 10935 25532 b (by norm_num),
    Function.iterate_succ_apply, gs 54675 25532 18225 42554 b (by norm_num),
    Function.iterate_succ_apply, gs 91125 42554 30375 70924 b (by norm_num),
    Function.iterate_succ_apply, gs 151875 70924 50625 118207 b (by norm_num),
    Function.iterate_succ_apply, gs 253125 118207 84375 197012 b (by norm_num),
    Function.iterate_succ_apply, gs 421875 197012 140625 328354 b (by norm_num),
    Function.iterate_succ_apply, gs 703125 328354 234375 547257 b (by norm_num), Function.iterate_zero_apply]
  omega

lemma c9263 (b : ℕ) : gg^[7] (19683 * b + 9263) % 3 = 0 := by
  rw [Function.iterate_succ_apply, gs 19683 9263 6561 15439 b (by norm_num),
    Function.iterate_succ_apply, gs 32805 15439 10935 25732 b (by norm_num),
    Function.iterate_succ_apply, gs 54675 25732 18225 42887 b (by norm_num),
    Function.iterate_succ_apply, gs 91125 42887 30375 71479 b (by norm_num),
    Function.iterate_succ_apply, gs 151875 71479 50625 119132 b (by norm_num),
    Function.iterate_succ_apply, gs 253125 119132 84375 198554 b (by norm_num),
    Function.iterate_succ_apply, gs 421875 198554 140625 330924 b (by norm_num), Function.iterate_zero_apply]
  omega

lemma c9290 (b : ℕ) : gg^[7] (19683 * b + 9290) % 3 = 0 := by
  rw [Function.iterate_succ_apply, gs 19683 9290 6561 15484 b (by norm_num),
    Function.iterate_succ_apply, gs 32805 15484 10935 25807 b (by norm_num),
    Function.iterate_succ_apply, gs 54675 25807 18225 43012 b (by norm_num),
    Function.iterate_succ_apply, gs 91125 43012 30375 71687 b (by norm_num),
    Function.iterate_succ_apply, gs 151875 71687 50625 119479 b (by norm_num),
    Function.iterate_succ_apply, gs 253125 119479 84375 199132 b (by norm_num),
    Function.iterate_succ_apply, gs 421875 199132 140625 331887 b (by norm_num), Function.iterate_zero_apply]
  omega

lemma c9881 (b : ℕ) : gg^[7] (19683 * b + 9881) % 3 = 0 := by
  rw [Function.iterate_succ_apply, gs 19683 9881 6561 16469 b (by norm_num),
    Function.iterate_succ_apply, gs 32805 16469 10935 27449 b (by norm_num),
    Function.iterate_succ_apply, gs 54675 27449 18225 45749 b (by norm_num),
    Function.iterate_succ_apply, gs 91125 45749 30375 76249 b (by norm_num),
    Function.iterate_succ_apply, gs 151875 76249 50625 127082 b (by norm_num),
    Function.iterate_succ_apply, gs 253125 127082 84375 211804 b (by norm_num),
    Function.iterate_succ_apply, gs 421875 211804 140625 353007 b (by norm_num), Function.iterate_zero_apply]
  omega

lemma c9899 (b : ℕ) : gg^[6] (19683 * b + 9899) % 3 = 0 := by
  rw [Function.iterate_succ_apply, gs 19683 9899 6561 16499 b (by norm_num),
    Function.iterate_succ_apply, gs 32805 16499 10935 27499 b (by norm_num),
    Function.iterate_succ_apply, gs 54675 27499 18225 45832 b (by norm_num),
    Function.iterate_succ_apply, gs 91125 45832 30375 76387 b (by norm_num),
    Function.iterate_succ_apply, gs 151875 76387 50625 127312 b (by norm_num),
    Function.iterate_succ_apply, gs 253125 127312 84375 212187 b (by norm_num), Function.iterate_zero_apply]
  omega

lemma c9908 (b : ℕ) : gg^[6] (19683 * b + 9908) % 3 = 0 := by
  rw [Function.iterate_succ_apply, gs 19683 9908 6561 16514 b (by norm_num),
    Function.iterate_succ_apply, gs 32805 16514 10935 27524 b (by norm_num),
    Function.iterate_succ_apply, gs 54675 27524 18225 45874 b (by norm_num),
    Function.iterate_succ_apply, gs 91125 45874 30375 76457 b (by norm_num),
    Function.iterate_succ_apply, gs 151875 76457 50625 127429 b (by norm_num),
    Function.iterate_succ_apply, gs 253125 127429 84375 212382 b (by norm_num), Function.iterate_zero_apply]
  omega

lemma c9920 (b : ℕ) : gg^[6] (19683 * b + 9920) % 3 = 0 := by
  rw [Function.iterate_succ_apply, gs 19683 9920 6561 16534 b (by norm_num),
    Function.iterate_succ_apply, gs 32805 16534 10935 27557 b (by norm_num),
    Function.iterate_succ_apply, gs 54675 27557 18225 45929 b (by norm_num),
    Function.iterate_succ_apply, gs 91125 45929 30375 76549 b (by norm_num),
    Function.iterate_succ_apply, gs 151875 76549 50625 127582 b (by norm_num),
    Function.iterate_succ_apply, gs 253125 127582 84375 212637 b (by norm_num), Function.iterate_zero_apply]
  omega

lemma c9980 (b : ℕ) : gg^[6] (19683 * b + 9980) % 3 = 0 := by
  rw [Function.iterate_succ_apply, gs 19683 9980 6561 16634 b (by norm_num),
    Function.iterate_succ_apply, gs 32805 16634 10935 27724 b (by norm_num),
    Function.iterate_succ_apply, gs 54675 27724 18225 46207 b (by norm_num),
    Function.iterate_succ_apply, gs 91125 46207 30375 77012 b (by norm_num),
    Function.iterate_succ_apply, gs 151875 77012 50625 128354 b (by norm_num),
    Function.iterate_succ_apply, gs 253125 128354 84375 213924 b (by norm_num), Function.iterate_zero_apply]
  omega

lemma c9992 (b : ℕ) : gg^[6] (19683 * b + 9992) % 3 = 0 := by
  rw [Function.iterate_succ_apply, gs 19683 9992 6561 16654 b (by norm_num),
    Function.iterate_succ_apply, gs 32805 16654 10935 27757 b (by norm_num),
    Function.iterate_succ_apply, gs 54675 27757 18225 46262 b (by norm_num),
    Function.iterate_succ_apply, gs 91125 46262 30375 77104 b (by norm_num),
    Function.iterate_succ_apply, gs 151875 77104 50625 128507 b (by norm_num),
    Function.iterate_succ_apply, gs 253125 128507 84375 214179 b (by norm_num), Function.iterate_zero_apply]
  omega

lemma c10001 (b : ℕ) : gg^[6] (19683 * b + 10001) % 3 = 0 := by
  rw [Function.iterate_succ_apply, gs 19683 10001 6561 16669 b (by norm_num),
    Function.iterate_succ_apply, gs 32805 16669 10935 27782 b (by norm_num),
    Function.iterate_succ_apply, gs 54675 27782 18225 46304 b (by norm_num),
    Function.iterate_succ_apply, gs 91125 46304 30375 77174 b (by norm_num),
    Function.iterate_succ_apply, gs 151875 77174 50625 128624 b (by norm_num),
    Function.iterate_succ_apply, gs 253125 128624 84375 214374 b (by norm_num), Function.iterate_zero_apply]
  omega

lemma c10610 (b : ℕ) : gg^[8] (19683 * b + 10610) % 3 = 0 := by
  rw [Function.iterate_succ_apply, gs 19683 10610 6561 17684 b (by norm_num),
    Function.iterate_succ_apply, gs 32805 17684 10935 29474 b (by norm_num),
    Function.iterate_succ_apply, gs 54675 29474 18225 49124 b (by norm_num),
    Function.iterate_succ_apply, gs 91125 49124 30375 81874 b (by norm_num),
    Function.iterate_succ_apply, gs 151875 81874 50625 136457 b (by norm_num),
    Function.iterate_succ_apply, gs 253125 136457 84375 227429 b (by norm_num),
    Function.iterate_succ_apply, gs 421875 227429 140625 379049 b (by norm_num),
    Function.iterate_succ_apply, gs 703125 379049 234375 631749 b (by norm_num), Function.iterate_zero_apply]
  omega

lemma c10637 (b : ℕ) : gg^[8] (19683 * b + 10637) % 3 = 0 := by
  rw [Function.iterate_succ_apply, gs 19683 10637 6561 17729 b (by norm_num),
    Function.iterate_succ_apply, gs 32805 17729 10935 29549 b (by norm_num),
    Function.iterate_succ_apply, gs 54675 29549 18225 49249 b (by norm_num),
    Function.iterate_succ_apply, gs 91125 49249 30375 82082 b (by norm_num),
    Function.iterate_succ_apply, gs 151875 82082 50625 136804 b (by norm_num),
    Function.iterate_succ_apply, gs 253125 136804 84375 228007 b (by norm_num),
    Function.iterate_succ_apply, gs 421875 228007 140625 380012 b (by norm_num),
    Function.iterate_succ_apply, gs 703125 380012 234375 633354 b (by norm_num), Function.iterate_zero_apply]
  omega

lemma c10649 (b : ℕ) : gg^[8] (19683 * b + 10649) % 3 = 0 := by
  rw [Function.iterate_succ_apply, gs 19683 10649 6561 17749 b (by norm_num),
    Function.iterate_succ_apply, gs 32805 17749 10935 29582 b (by norm_num),
    Function.iterate_succ_apply, gs 54675 29582 18225 49304 b (by norm_num),
    Function.iterate_succ_apply, gs 91125 49304 30375 82174 b (by norm_num),
    Function.iterate_succ_apply, gs 151875 82174 50625 136957 b (by norm_num),
    Function.iterate_succ_apply, gs 253125 136957 84375 228262 b (by norm_num),
    Function.iterate_succ_apply, gs 421875 228262 140625 380437 b (by norm_num),
    Function.iterate_succ_apply, gs 703125 380437 234375 634062 b (by norm_num), Function.iterate_zero_apply]
  omega

lemma c10721 (b : ℕ) : gg^[7] (19683 * b + 10721) % 3 = 0 := by
  rw [Function.iterate_succ_apply, gs 19683 10721 6561 17869 b (by norm_num),
    Function.iterate_succ_apply, gs 32805 17869 10935 29782 b (by norm_num),
    Function.iterate_succ_apply, gs 54675 29782 18225 49637 b (by norm_num),
    Function.iterate_succ_apply, gs 91125 49637 30375 82729 b (by norm_num),
    Function.iterate_succ_apply, gs 151875 82729 50625 137882 b (by norm_num),
    Function.iterate_succ_apply, gs 253125 137882 84375 229804 b (by norm_num),
    Function.iterate_succ_apply, gs 421875 229804 140625 383007 b (by norm_num), Function.iterate_zero_apply]
  omega

lemma c10748 (b : ℕ) : gg^[6] (19683 * b + 10748) % 3 = 0 := by
  rw [Function.iterate_succ_apply, gs 19683 10748 6561 17914 b (by norm_num),
    Function.iterate_succ_apply, gs 32805 17914 10935 29857 b (by norm_num),
    Function.iterate_succ_apply, gs 54675 29857 18225 49762 b (by norm_num),
    Function.iterate_succ_apply, gs 91125 49762 30375 82937 b (by norm_num),
    Function.iterate_succ_apply, gs 151875 82937 50625 138229 b (by norm_num),
    Function.iterate_succ_apply, gs 253125 138229 84375 230382 b (by norm_num), Function.iterate_zero_apply]
  omega

lemma c11339 (b : ℕ) : gg^[6] (19683 * b + 11339) % 3 = 0 := by
  rw [Function.iterate_succ_apply, gs 19683 11339 6561 18899 b (by norm_num),
    Function.iterate_succ_apply, gs 32805 18899 10935 31499 b (by norm_num),
    Function.iterate_succ_apply, gs 54675 31499 18225 52499 b (by norm_num),
    Function.iterate_succ_apply, gs 91125 52499 30375 87499 b (by norm_num),
    Function.iterate_succ_apply, gs 151875 87499 50625 145832 b (by norm_num),
    Function.iterate_succ_apply, gs 253125 145832 84375 243054 b (by norm_num), Function.iterate_zero_apply]
  omega

lemma c11357 (b : ℕ) : gg^[7] (19683 * b + 11357) % 3 = 0 := by
  rw [Function.iterate_succ_apply, gs 19683 11357 6561 18929 b (by norm_num),
    Function.iterate_succ_apply, gs 32805 18929 10935 31549 b (by norm_num),
    Function.iterate_succ_apply, gs 54675 31549 18225 52582 b (by norm_num),
    Function.iterate_succ_apply, gs 91125 52582 30375 87637 b (by norm_num),
    Function.iterate_succ_apply, gs 151875 87637 50625 146062 b (by norm_num),
    Function.iterate_succ_apply, gs 253125 146062 84375 243437 b (by norm_num),
    Function.iterate_succ_apply, gs 421875 243437 140625 405729 b (by norm_num), Function.iterate_zero_apply]
  omega

lemma c11378 (b : ℕ) : gg^[7] (19683 * b + 11378) % 3 = 0 := by
  rw [Function.iterate_succ_apply, gs 19683 11378 6561 18964 b (by norm_num),
    Function.iterate_succ_apply, gs 32805 18964 10935 31607 b (by norm_num),
    Function.iterate_succ_apply, gs 54675 31607 18225 52679 b (by norm_num),
    Function.iterate_succ_apply, gs 91125 52679 30375 87799 b (by norm_num),
    Function.iterate_succ_apply, gs 151875 87799 50625 146332 b (by norm_num),
    Function.iterate_succ_apply, gs 253125 146332 84375 243887 b (by norm_num),
    Function.iterate_succ_apply, gs 421875 243887 140625 406479 b (by norm_num), Function.iterate_zero_apply]
  omega

lemma c11438 (b : ℕ) : gg^[7] (19683 * b + 11438) % 3 = 0 := by
  rw [Function.iterate_succ_apply, gs 19683 11438 6561 19064 b (by norm_num),
    Function.iterate_succ_apply, gs 32805 19064 10935 31774 b (by norm_num),
    Function.iterate_succ_apply, gs 54675 31774 18225 52957 b (by norm_num),
    Function.iterate_succ_apply, gs 91125 52957 30375 88262 b (by norm_num),
    Function.iterate_succ_apply, gs 151875 88262 50625 147104 b (by norm_num),
    Function.iterate_succ_apply, gs 253125 147104 84375 245174 b (by norm_num),
    Function.iterate_succ_apply, gs 421875 245174 140625 408624 b (by norm_num), Function.iterate_zero_apply]
  omega

lemma c11459 (b : ℕ) : gg^[7] (19683 * b + 11459) % 3 = 0 := by
  rw [Function.iterate_succ_apply, gs 19683 11459 6561 19099 b (by norm_num),
    Function.iterate_succ_apply, gs 32805 19099 10935 31832 b (by norm_num),
    Function.iterate_succ_apply, gs 54675 31832 18225 53054 b (by norm_num),
    Function.iterate_succ_apply, gs 91125 53054 30375 88424 b (by norm_num),
    Function.iterate_succ_apply, gs 151875 88424 50625 147374 b (by norm_num),
    Function.iterate_succ_apply, gs 253125 147374 84375 245624 b (by norm_num),
    Function.iterate_succ_apply, gs 421875 245624 140625 409374 b (by norm_num), Function.iterate_zero_apply]
  omega

lemma c12068 (b : ℕ) : gg^[8] (19683 * b + 12068) % 3 = 0 := by
  rw [Function.iterate_succ_apply, gs 19683 12068 6561 20114 b (by norm_num),
    Function.iterate_succ_apply, gs 32805 20114 10935 33524 b (by norm_num),
    Function.iterate_succ_apply, gs 54675 33524 18225 55874 b (by norm_num),
    Function.iterate_succ_apply, gs 91125 55874 30375 93124 b (by norm_num),
    Function.iterate_succ_apply, gs 151875 93124 50625 155207 b (by norm_num),
    Function.iterate_succ_apply, gs 253125 155207 84375 258679 b (by norm_num),
    Function.iterate_succ_apply, gs 421875 258679 140625 431132 b (by norm_num),
    Function.iterate_succ_apply, gs 703125 431132 234375 718554 b (by norm_num), Function.iterate_zero_apply]
  omega

lemma c12086 (b : ℕ) : gg^[6] (19683 * b + 12086) % 3 = 0 := by
  rw [Function.iterate_succ_apply, gs 19683 12086 6561 20144 b (by norm_num),
    Function.iterate_succ_apply, gs 32805 20144 10935 33574 b (by norm_num),
    Function.iterate_succ_apply, gs 54675 33574 18225 55957 b (by norm_num),
    Function.iterate_succ_apply, gs 91125 55957 30375 93262 b (by norm_num),
    Function.iterate_succ_apply, gs 151875 93262 50625 155437 b (by norm_num),
    Function.iterate_succ_apply, gs 253125 155437 84375 259062 b (by norm_num), Function.iterate_zero_apply]
  omega

lemma c12095 (b : ℕ) : gg^[6] (19683 * b + 12095) % 3 = 0 := by
  rw [Function.iterate_succ_apply, gs 19683 12095 6561 20159 b (by norm_num),
    Function.iterate_succ_apply, gs 32805 20159 10935 33599 b (by norm_num),
    Function.iterate_succ_apply, gs 54675 33599 18225 55999 b (by norm_num),
    Function.iterate_succ_apply, gs 91125 55999 30375 93332 b (by norm_num),
    Function.iterate_succ_apply, gs 151875 93332 50625 155554 b (by norm_num),
    Function.iterate_succ_apply, gs 253125 155554 84375 259257 b (by norm_num), Function.iterate_zero_apply]
  omega

lemma c12107 (b : ℕ) : gg^[6] (19683 * b + 12107) % 3 = 0 := by
  rw [Function.iterate_succ_apply, gs 19683 12107 6561 20179 b (by norm_num),
    Function.iterate_succ_apply, gs 32805 20179 10935 33632 b (by norm_num),
    Function.iterate_succ_apply, gs 54675 33632 18225 56054 b (by norm_num),
    Function.iterate_succ_apply, gs 91125 56054 30375 93424 b (by norm_num),
    Function.iterate_succ_apply, gs 151875 93424 50625 155707 b (by norm_num),
    Function.iterate_succ_apply, gs 253125 155707 84375 259512 b (by norm_num), Function.iterate_zero_apply]
  omega

lemma c12167 (b : ℕ) : gg^[6] (19683 * b + 12167) % 3 = 0 := by
  rw [Function.iterate_succ_apply, gs 19683 12167 6561 20279 b (by norm_num),
    Function.iterate_succ_apply, gs 32805 20279 10935 33799 b (by norm_num),
    Function.iterate_succ_apply, gs 54675 33799 18225 56332 b (by norm_num),
    Function.iterate_succ_apply, gs 91125 56332 30375 93887 b (by norm_num),
    Function.iterate_succ_apply, gs 151875 93887 50625 156479 b (by norm_num),
    Function.iterate_succ_apply, gs 253125 156479 84375 260799 b (by norm_num), Function.iterate_zero_apply]
  omega

lemma c12179 (b : ℕ) : gg^[6] (19683 * b + 12179) % 3 = 0 := by
  rw [Function.iterate_succ_apply, gs 19683 12179 6561 20299 b (by norm_num),
    Function.iterate_succ_apply, gs 32805 20299 10935 33832 b (by norm_num),
    Function.iterate_succ_apply, gs 54675 33832 18225 56387 b (by norm_num),
    Function.iterate_succ_apply, gs 91125 56387 30375 93979 b (by norm_num),
    Function.iterate_succ_apply, gs 151875 93979 50625 156632 b (by norm_num),
    Function.iterate_succ_apply, gs 253125 156632 84375 261054 b (by norm_num), Function.iterate_zero_apply]
  omega

lemma c12188 (b : ℕ) : gg^[6] (19683 * b + 12188) % 3 = 0 := by
  rw [Function.iterate_succ_apply, gs 19683 12188 6561 20314 b (by norm_num),
    Function.iterate_succ_apply, gs 32805 20314 10935 33857 b (by norm_num),
    Function.iterate_succ_apply, gs 54675 33857 18225 56429 b (by norm_num),
    Function.iterate_succ_apply, gs 91125 56429 30375 94049 b (by norm_num),
    Function.iterate_succ_apply, gs 151875 94049 50625 156749 b (by norm_num),
    Function.iterate_succ_apply, gs 253125 156749 84375 261249 b (by norm_num), Function.iterate_zero_apply]
  omega

lemma c12815 (b : ℕ) : gg^[7] (19683 * b + 12815) % 3 = 0 := by
  rw [Function.iterate_succ_apply, gs 19683 12815 6561 21359 b (by norm_num),
    Function.iterate_succ_apply, gs 32805 21359 10935 35599 b (by norm_num),
    Function.iterate_succ_apply, gs 54675 35599 18225 59332 b (by norm_num),
    Function.iterate_succ_apply, gs 91125 59332 30375 98887 b (by norm_num),
    Function.iterate_succ_apply, gs 151875 98887 50625 164812 b (by norm_num),
    Function.iterate_succ_apply, gs 253125 164812 84375 274687 b (by norm_num),
    Function.iterate_succ_apply, gs 421875 274687 140625 457812 b (by norm_num), Function.iterate_zero_apply]
  omega

lemma c12836 (b : ℕ) : gg^[7] (19683 * b + 12836) % 3 = 0 := by
  rw [Function.iterate_succ_apply, gs 19683 12836 6561 21394 b (by norm_num),
    Function.iterate_succ_apply, gs 32805 21394 10935 35657 b (by norm_num),
    Function.iterate_succ_apply, gs 54675 35657 18225 59429 b (by norm_num),
    Function.iterate_succ_apply, gs 91125 59429 30375 99049 b (by norm_num),
    Function.iterate_succ_apply, gs 151875 99049 50625 165082 b (by norm_num),
    Function.iterate_succ_apply, gs 253125 165082 84375 275137 b (by norm_num),
    Function.iterate_succ_apply, gs 421875 275137 140625 458562 b (by norm_num), Function.iterate_zero_apply]
  omega

lemma c12896 (b : ℕ) : gg^[7] (19683 * b + 12896) % 3 = 0 := by
  rw [Function.iterate_succ_apply, gs 19683 12896 6561 21494 b (by norm_num),
    Function.iterate_succ_apply, gs 32805 21494 10935 35824 b (by norm_num),
    Function.iterate_succ_apply, gs 54675 35824 18225 59707 b (by norm_num),
    Function.iterate_succ_apply, gs 91125 59707 30375 99512 b (by norm_num),
    Function.iterate_succ_apply, gs 151875 99512 50625 165854 b (by norm_num),
    Function.iterate_succ_apply, gs 253125 165854 84375 276424 b (by norm_num),
    Function.iterate_succ_apply, gs 421875 276424 140625 460707 b (by norm_num), Function.iterate_zero_apply]
  omega

lemma c12917 (b : ℕ) : gg^[7] (19683 * b + 12917) % 3 = 0 := by
  rw [Function.iterate_succ_apply, gs 19683 12917 6561 21529 b (by norm_num),
    Function.iterate_succ_apply, gs 32805 21529 10935 35882 b (by norm_num),
    Function.iterate_succ_apply, gs 54675 35882 18225 59804 b (by norm_num),
    Function.iterate_succ_apply, gs 91125 59804 30375 99674 b (by norm_num),
    Function.iterate_succ_apply, gs 151875 99674 50625 166124 b (by norm_num),
    Function.iterate_succ_apply, gs 253125 166124 84375 276874 b (by norm_num),
    Function.iterate_succ_apply, gs 421875 276874 140625 461457 b (by norm_num), Function.iterate_zero_apply]
  omega

lemma c12935 (b : ℕ) : gg^[6] (19683 * b + 12935) % 3 = 0 := by
  rw [Function.iterate_succ_apply, gs 19683 12935 6561 21559 b (by norm_num),
    Function.iterate_succ_apply, gs 32805 21559 10935 35932 b (by norm_num),
    Function.iterate_succ_apply, gs 54675 35932 18225 59887 b (by norm_num),
    Function.iterate_succ_apply, gs 91125 59887 30375 99812 b (by norm_num),
    Function.iterate_succ_apply, gs 151875 99812 50625 166354 b (by norm_num),
    Function.iterate_succ_apply, gs 253125 166354 84375 277257 b (by norm_num), Function.iterate_zero_apply]
  omega

lemma c13526 (b : ℕ) : gg^[6] (19683 * b + 13526) % 3 = 0 := by
  rw [Function.iterate_succ_apply, gs 19683 13526 6561 22544 b (by norm_num),
    Function.iterate_succ_apply, gs 32805 22544 10935 37574 b (by norm_num),
    Function.iterate_succ_apply, gs 54675 37574 18225 62624 b (by norm_num),
    Function.iterate_succ_apply, gs 91125 62624 30375 104374 b (by norm_num),
    Function.iterate_succ_apply, gs 151875 104374 50625 173957 b (by norm_num),
    Function.iterate_succ_apply, gs 253125 173957 84375 289929 b (by norm_num), Function.iterate_zero_apply]
  omega

lemma c13544 (b : ℕ) : gg^[8] (19683 * b + 13544) % 3 = 0 := by
  rw [Function.iterate_succ_apply, gs 19683 13544 6561 22574 b (by norm_num),
    Function.iterate_succ_apply, gs 32805 22574 10935 37624 b (by norm_num),
    Function.iterate_succ_apply, gs 54675 37624 18225 62707 b (by norm_num),
    Function.iterate_succ_apply, gs 91125 62707 30375 104512 b (by norm_num),
    Function.iterate_succ_apply, gs 151875 104512 50625 174187 b (by norm_num),
    Function.iterate_succ_apply, gs 253125 174187 84375 290312 b (by norm_num),
    Function.iterate_succ_apply, gs 421875 290312 140625 483854 b (by norm_num),
    Function.iterate_succ_apply, gs 703125 483854 234375 806424 b (by norm_num), Function.iterate_zero_apply]
  omega

lemma c13553 (b : ℕ) : gg^[7] (19683 * b + 13553) % 3 = 0 := by
  rw [Function.iterate_succ_apply, gs 19683 13553 6561 22589 b (by norm_num),
    Function.iterate_succ_apply, gs 32805 22589 10935 37649 b (by norm_num),
    Function.iterate_succ_apply, gs 54675 37649 18225 62749 b (by norm_num),
    Function.iterate_succ_apply, gs 91125 62749 30375 104582 b (by norm_num),
    Function.iterate_succ_apply, gs 151875 104582 50625 174304 b (by norm_num),
    Function.iterate_succ_apply, gs 253125 174304 84375 290507 b (by norm_num),
    Function.iterate_succ_apply, gs 421875 290507 140625 484179 b (by norm_num), Function.iterate_zero_apply]
  omega

lemma c13646 (b : ℕ) : gg^[8] (19683 * b + 13646) % 3 = 0 := by
  rw [Function.iterate_succ_apply, gs 19683 13646 6561 22744 b (by norm_num),
    Function.iterate_succ_apply, gs 32805 22744 10935 37907 b (by norm_num),
    Function.iterate_succ_apply, gs 54675 37907 18225 63179 b (by norm_num),
    Function.iterate_succ_apply, gs 91125 63179 30375 105299 b (by norm_num),
    Function.iterate_succ_apply, gs 151875 105299 50625 175499 b (by norm_num),
    Function.iterate_succ_apply, gs 253125 175499 84375 292499 b (by norm_num),
    Function.iterate_succ_apply, gs 421875 292499 140625 487499 b (by norm_num),
    Function.iterate_succ_apply, gs 703125 487499 234375 812499 b (by norm_num), Function.iterate_zero_apply]
  omega

lemma c14273 (b : ℕ) : gg^[6] (19683 * b + 14273) % 3 = 0 := by
  rw [Function.iterate_succ_apply, gs 19683 14273 6561 23789 b (by norm_num),
    Function.iterate_succ_apply, gs 32805 23789 10935 39649 b (by norm_num),
    Function.iterate_succ_apply, gs 54675 39649 18225 66082 b (by norm_num),
    Function.iterate_succ_apply, gs 91125 66082 30375 110137 b (by norm_num),
    Function.iterate_succ_apply, gs 151875 110137 50625 183562 b (by norm_num),
    Function.iterate_succ_apply, gs 253125 183562 84375 305937 b (by norm_num), Function.iterate_zero_apply]
  omega

lemma c14282 (b : ℕ) : gg^[6] (19683 * b + 14282) % 3 = 0 := by
  rw [Function.iterate_succ_apply, gs 19683 14282 6561 23804 b (by norm_num),
    Function.iterate_succ_apply, gs 32805 23804 10935 39674 b (by norm_num),
    Function.iterate_succ_apply, gs 54675 39674 18225 66124 b (by norm_num),
    Function.iterate_succ_apply, gs 91125 66124 30375 110207 b (by norm_num),
    Function.iterate_succ_apply, gs 151875 110207 50625 183679 b (by norm_num),
    Function.iterate_succ_apply, gs 253125 183679 84375 306132 b (by norm_num), Function.iterate_zero_apply]
  omega

lemma c14294 (b : ℕ) : gg^[6] (19683 * b + 14294) % 3 = 0 := by
  rw [Function.iterate_succ_apply, gs 19683 14294 6561 23824 b (by norm_num),
    Function.iterate_succ_apply, gs 32805 23824 10935 39707 b (by norm_num),
    Function.iterate_succ_apply, gs 54675 39707 18225 66179 b (by norm_num),
    Function.iterate_succ_apply, gs 91125 66179 30375 110299 b (by norm_num),
    Function.iterate_succ_apply, gs 151875 110299 50625 183832 b (by norm_num),
    Function.iterate_succ_apply, gs 253125 183832 84375 306387 b (by norm_num), Function.iterate_zero_apply]
  omega

lemma c14354 (b : ℕ) : gg^[6] (19683 * b + 14354) % 3 = 0 := by
  rw [Function.iterate_succ_apply, gs 19683 14354 6561 23924 b (by norm_num),
    Function.iterate_succ_apply, gs 32805 23924 10935 39874 b (by norm_num),
    Function.iterate_succ_apply, gs 54675 39874 18225 66457 b (by norm_num),
    Function.iterate_succ_apply, gs 91125 66457 30375 110762 b (by norm_num),
    Function.iterate_succ_apply, gs 151875 110762 50625 184604 b (by norm_num),
    Function.iterate_succ_apply, gs 253125 184604 84375 307674 b (by norm_num), Function.iterate_zero_apply]
  omega

lemma c14366 (b : ℕ) : gg^[6] (19683 * b + 14366) % 3 = 0 := by
  rw [Function.iterate_succ_apply, gs 19683 14366 6561 23944 b (by norm_num),
    Function.iterate_succ_apply, gs 32805 23944 10935 39907 b (by norm_num),
    Function.iterate_succ_apply, gs 54675 39907 18225 66512 b (by norm_num),
    Function.iterate_succ_apply, gs 91125 66512 30375 110854 b (by norm_num),
    Function.iterate_succ_apply, gs 151875 110854 50625 184757 b (by norm_num),
    Function.iterate_succ_apply, gs 253125 184757 84375 307929 b (by norm_num), Function.iterate_zero_apply]
  omega

lemma c14375 (b : ℕ) : gg^[6] (19683 * b + 14375) % 3 = 0 := by
  rw [Function.iterate_succ_apply, gs 19683 14375 6561 23959 b (by norm_num),
    Function.iterate_succ_apply, gs 32805 23959 10935 39932 b (by norm_num),
    Function.iterate_succ_apply, gs 54675 39932 18225 66554 b (by norm_num),
    Function.iterate_succ_apply, gs 91125 66554 30375 110924 b (by norm_num),
    Function.iterate_succ_apply, gs 151875 110924 50625 184874 b (by norm_num),
    Function.iterate_succ_apply, gs 253125 184874 84375 308124 b (by norm_num), Function.iterate_zero_apply]
  omega

lemma c14393 (b : ℕ) : gg^[7] (19683 * b + 14393) % 3 = 0 := by
  rw [Function.iterate_succ_apply, gs 19683 14393 6561 23989 b (by norm_num),
    Function.iterate_succ_apply, gs 32805 23989 10935 39982 b (by norm_num),
    Function.iterate_succ_apply, gs 54675 39982 18225 66637 b (by norm_num),
    Function.iterate_succ_apply, gs 91125 66637 30375 111062 b (by norm_num),
    Function.iterate_succ_apply, gs 151875 111062 50625 185104 b (by norm_num),
    Function.iterate_succ_apply, gs 253125 185104 84375 308507 b (by norm_num),
    Function.iterate_succ_apply, gs 421875 308507 140625 514179 b (by norm_num), Function.iterate_zero_apply]
  omega

lemma c14984 (b : ℕ) : gg^[7] (19683 * b + 14984) % 3 = 0 := by
  rw [Function.iterate_succ_apply, gs 19683 14984 6561 24974 b (by norm_num),
    Function.iterate_succ_apply, gs 32805 24974 10935 41624 b (by norm_num),
    Function.iterate_succ_apply, gs 54675 41624 18225 69374 b (by norm_num),
    Function.iterate_succ_apply, gs 91125 69374 30375 115624 b (by norm_num),
    Function.iterate_succ_apply, gs 151875 115624 50625 192707 b (by norm_num),
    Function.iterate_succ_apply, gs 253125 192707 84375 321179 b (by norm_num),
    Function.iterate_succ_apply, gs 421875 321179 140625 535299 b (by norm_num), Function.iterate_zero_apply]
  omega

lemma c15002 (b : ℕ) : gg^[8] (19683 * b + 15002) % 3 = 0 := by
  rw [Function.iterate_succ_apply, gs 19683 15002 6561 25004 b (by norm_num),
    Function.iterate_succ_apply, gs 32805 25004 10935 41674 b (by norm_num),
    Function.iterate_succ_apply, gs 54675 41674 18225 69457 b (by norm_num),
    Function.iterate_succ_apply, gs 91125 69457 30375 115762 b (by norm_num),
    Function.iterate_succ_apply, gs 151875 115762 50625 192937 b (by norm_num),
    Function.iterate_succ_apply, gs 253125 192937 84375 321562 b (by norm_num),
    Function.iterate_succ_apply, gs 421875 321562 140625 535937 b (by norm_num),
    Function.iterate_succ_apply, gs 703125 535937 234375 893229 b (by norm_num), Function.iterate_zero_apply]
  omega

lemma c15011 (b : ℕ) : gg^[7] (19683 * b + 15011) % 3 = 0 := by
  rw [Function.iterate_succ_apply, gs 19683 15011 6561 25019 b (by norm_num),
    Function.iterate_succ_apply, gs 32805 25019 10935 41699 b (by norm_num),
    Function.iterate_succ_apply, gs 54675 41699 18225 69499 b (by norm_num),
    Function.iterate_succ_apply, gs 91125 69499 30375 115832 b (by norm_num),
    Function.iterate_succ_apply, gs 151875 115832 50625 193054 b (by norm_num),
    Function.iterate_succ_apply, gs 253125 193054 84375 321757 b (by norm_num),
    Function.iterate_succ_apply, gs 421875 321757 140625 536262 b (by norm_num), Function.iterate_zero_apply]
  omega

lemma c15104 (b : ℕ) : gg^[8] (19683 * b + 15104) % 3 = 0 := by
  rw [Function.iterate_succ_apply, gs 19683 15104 6561 25174 b (by norm_num),
    Function.iterate_succ_apply, gs 32805 25174 10935 41957 b (by norm_num),
    Function.iterate_succ_apply, gs 54675 41957 18225 69929 b (by norm_num),
    Function.iterate_succ_apply, gs 91125 69929 30375 116549 b (by norm_num),
    Function.iterate_succ_apply, gs 151875 116549 50625 194249 b (by norm_num),
    Function.iterate_succ_apply, gs 253125 194249 84375 323749 b (by norm_num),
    Function.iterate_succ_apply, gs 421875 323749 140625 539582 b (by norm_num),
    Function.iterate_succ_apply, gs 703125 539582 234375 899304 b (by norm_num), Function.iterate_zero_apply]
  omega

lemma c15122 (b : ℕ) : gg^[6] (19683 * b + 15122) % 3 = 0 := by
  rw [Function.iterate_succ_apply, gs 19683 15122 6561 25204 b (by norm_num),
    Function.iterate_succ_apply, gs 32805 25204 10935 42007 b (by norm_num),
    Function.iterate_succ_apply, gs 54675 42007 18225 70012 b (by norm_num),
    Function.iterate_succ_apply, gs 91125 70012 30375 116687 b (by norm_num),
    Function.iterate_succ_apply, gs 151875 116687 50625 194479 b (by norm_num),
    Function.iterate_succ_apply, gs 253125 194479 84375 324132 b (by norm_num), Function.iterate_zero_apply]
  omega

lemma c15713 (b : ℕ) : gg^[6] (19683 * b + 15713) % 3 = 0 := by
  rw [Function.iterate_succ_apply, gs 19683 15713 6561 26189 b (by norm_num),
    Function.iterate_succ_apply, gs 32805 26189 10935 43649 b (by norm_num),
    Function.iterate_succ_apply, gs 54675 43649 18225 72749 b (by norm_num),
    Function.iterate_succ_apply, gs 91125 72749 30375 121249 b (by norm_num),
    Function.iterate_succ_apply, gs 151875 121249 50625 202082 b (by norm_num),
    Function.iterate_succ_apply, gs 253125 202082 84375 336804 b (by norm_num), Function.iterate_zero_apply]
  omega

lemma c15812 (b : ℕ) : gg^[8] (19683 * b + 15812) % 3 = 0 := by
  rw [Function.iterate_succ_apply, gs 19683 15812 6561 26354 b (by norm_num),
    Function.iterate_succ_apply, gs 32805 26354 10935 43924 b (by norm_num),
    Function.iterate_succ_apply, gs 54675 43924 18225 73207 b (by norm_num),
    Function.iterate_succ_apply, gs 91125 73207 30375 122012 b (by norm_num),
    Function.iterate_succ_apply, gs 151875 122012 50625 203354 b (by norm_num),
    Function.iterate_succ_apply, gs 253125 203354 84375 338924 b (by norm_num),
    Function.iterate_succ_apply, gs 421875 338924 140625 564874 b (by norm_num),
    Function.iterate_succ_apply, gs 703125 564874 234375 941457 b (by norm_num), Function.iterate_zero_apply]
  omega

lemma c15824 (b : ℕ) : gg^[7] (19683 * b + 15824) % 3 = 0 := by
  rw [Function.iterate_succ_apply, gs 19683 15824 6561 26374 b (by norm_num),
    Function.iterate_succ_apply, gs 32805 26374 10935 43957 b (by norm_num),
    Function.iterate_succ_apply, gs 54675 43957 18225 73262 b (by norm_num),
    Function.iterate_succ_apply, gs 91125 73262 30375 122104 b (by norm_num),
    Function.iterate_succ_apply, gs 151875 122104 50625 203507 b (by norm_num),
    Function.iterate_succ_apply, gs 253125 203507 84375 339179 b (by norm_num),
    Function.iterate_succ_apply, gs 421875 339179 140625 565299 b (by norm_num), Function.iterate_zero_apply]
  omega

lemma c15851 (b : ℕ) : gg^[7] (19683 * b + 15851) % 3 = 0 := by
  rw [Function.iterate_succ_apply, gs 19683 15851 6561 26419 b (by norm_num),
    Function.iterate_succ_apply, gs 32805 26419 10935 44032 b (by norm_num),
    Function.iterate_succ_apply, gs 54675 44032 18225 73387 b (by norm_num),
    Function.iterate_succ_apply, gs 91125 73387 30375 122312 b (by norm_num),
    Function.iterate_succ_apply, gs 151875 122312 50625 203854 b (by norm_num),
    Function.iterate_succ_apply, gs 253125 203854 84375 339757 b (by norm_num),
    Function.iterate_succ_apply, gs 421875 339757 140625 566262 b (by norm_num), Function.iterate_zero_apply]
  omega

lemma c16442 (b : ℕ) : gg^[7] (19683 * b + 16442) % 3 = 0 := by
  rw [Function.iterate_succ_apply, gs 19683 16442 6561 27404 b (by norm_num),
    Function.iterate_succ_apply, gs 32805 27404 10935 45674 b (by norm_num),
    Function.iterate_succ_apply, gs 54675 45674 18225 76124 b (by norm_num),
    Function.iterate_succ_apply, gs 91125 76124 30375 126874 b (by norm_num),
    Function.iterate_succ_apply, gs 151875 126874 50625 211457 b (by norm_num),
    Function.iterate_succ_apply, gs 253125 211457 84375 352429 b (by norm_num),
    Function.iterate_succ_apply, gs 421875 352429 140625 587382 b (by norm_num), Function.iterate_zero_apply]
  omega

lemma c16460 (b : ℕ) : gg^[6] (19683 * b + 16460) % 3 = 0 := by
  rw [Function.iterate_succ_apply, gs 19683 16460 6561 27434 b (by norm_num),
    Function.iterate_succ_apply, gs 32805 27434 10935 45724 b (by norm_num),
    Function.iterate_succ_apply, gs 54675 45724 18225 76207 b (by norm_num),
    Function.iterate_succ_apply, gs 91125 76207 30375 127012 b (by norm_num),
    Function.iterate_succ_apply, gs 151875 127012 50625 211687 b (by norm_num),
    Function.iterate_succ_apply, gs 253125 211687 84375 352812 b (by norm_num), Function.iterate_zero_apply]
  omega

lemma c16469 (b : ℕ) : gg^[6] (19683 * b + 16469) % 3 = 0 := by
  rw [Function.iterate_succ_apply, gs 19683 16469 6561 27449 b (by norm_num),
    Function.iterate_succ_apply, gs 32805 27449 10935 45749 b (by norm_num),
    Function.iterate_succ_apply, gs 54675 45749 18225 76249 b (by norm_num),
    Function.iterate_succ_apply, gs 91125 76249 30375 127082 b (by norm_num),
    Function.iterate_succ_apply, gs 151875 127082 50625 211804 b (by norm_num),
    Function.iterate_succ_apply, gs 253125 211804 84375 353007 b (by norm_num), Function.iterate_zero_apply]
  omega

lemma c16481 (b : ℕ) : gg^[6] (19683 * b + 16481) % 3 = 0 := by
  rw [Function.iterate_succ_apply, gs 19683 16481 6561 27469 b (by norm_num),
    Function.iterate_succ_apply, gs 32805 27469 10935 45782 b (by norm_num),
    Function.iterate_succ_apply, gs 54675 45782 18225 76304 b (by norm_num),
    Function.iterate_succ_apply, gs 91125 76304 30375 127174 b (by norm_num),
    Function.iterate_succ_apply, gs 151875 127174 50625 211957 b (by norm_num),
    Function.iterate_succ_apply, gs 253125 211957 84375 353262 b (by norm_num), Function.iterate_zero_apply]
  omega

lemma c16541 (b : ℕ) : gg^[6] (19683 * b + 16541) % 3 = 0 := by
  rw [Function.iterate_succ_apply, gs 19683 16541 6561 27569 b (by norm_num),
    Function.iterate_succ_apply, gs 32805 27569 10935 45949 b (by norm_num),
    Function.iterate_succ_apply, gs 54675 45949 18225 76582 b (by norm_num),
    Function.iterate_succ_apply, gs 91125 76582 30375 127637 b (by norm_num),
    Function.iterate_succ_apply, gs 151875 127637 50625 212729 b (by norm_num),
    Function.iterate_succ_apply, gs 253125 212729 84375 354549 b (by norm_num), Function.iterate_zero_apply]
  omega

lemma c16553 (b : ℕ) : gg^[6] (19683 * b + 16553) % 3 = 0 := by
  rw [Function.iterate_succ_apply, gs 19683 16553 6561 27589 b (by norm_num),
    Function.iterate_succ_apply, gs 32805 27589 10935 45982 b (by norm_num),
    Function.iterate_succ_apply, gs 54675 45982 18225 76637 b (by norm_num),
    Function.iterate_succ_apply, gs 91125 76637 30375 127729 b (by norm_num),
    Function.iterate_succ_apply, gs 151875 127729 50625 212882 b (by norm_num),
    Function.iterate_succ_apply, gs 253125 212882 84375 354804 b (by norm_num), Function.iterate_zero_apply]
  omega

lemma c16562 (b : ℕ) : gg^[6] (19683 * b + 16562) % 3 = 0 := by
  rw [Function.iterate_succ_apply, gs 19683 16562 6561 27604 b (by norm_num),
    Function.iterate_succ_apply, gs 32805 27604 10935 46007 b (by norm_num),
    Function.iterate_succ_apply, gs 54675 46007 18225 76679 b (by norm_num),
    Function.iterate_succ_apply, gs 91125 76679 30375 127799 b (by norm_num),
    Function.iterate_succ_apply, gs 151875 127799 50625 212999 b (by norm_num),
    Function.iterate_succ_apply, gs 253125 212999 84375 354999 b (by norm_num), Function.iterate_zero_apply]
  omega

lemma c16580 (b : ℕ) : gg^[8] (19683 * b + 16580) % 3 = 0 := by
  rw [Function.iterate_succ_apply, gs 19683 16580 6561 27634 b (by norm_num),
    Function.iterate_succ_apply, gs 32805 27634 10935 46057 b (by norm_num),
    Function.iterate_succ_apply, gs 54675 46057 18225 76762 b (by norm_num),
    Function.iterate_succ_apply, gs 91125 76762 30375 127937 b (by norm_num),
    Function.iterate_succ_apply, gs 151875 127937 50625 213229 b (by norm_num),
    Function.iterate_succ_apply, gs 253125 213229 84375 355382 b (by norm_num),
    Function.iterate_succ_apply, gs 421875 355382 140625 592304 b (by norm_num),
    Function.iterate_succ_apply, gs 703125 592304 234375 987174 b (by norm_num), Function.iterate_zero_apply]
  omega

lemma c17270 (b : ℕ) : gg^[8] (19683 * b + 17270) % 3 = 0 := by
  rw [Function.iterate_succ_apply, gs 19683 17270 6561 28784 b (by norm_num),
    Function.iterate_succ_apply, gs 32805 28784 10935 47974 b (by norm_num),
    Function.iterate_succ_apply, gs 54675 47974 18225 79957 b (by norm_num),
    Function.iterate_succ_apply, gs 91125 79957 30375 133262 b (by norm_num),
    Function.iterate_succ_apply, gs 151875 133262 50625 222104 b (by norm_num),
    Function.iterate_succ_apply, gs 253125 222104 84375 370174 b (by norm_num),
    Function.iterate_succ_apply, gs 421875 370174 140625 616957 b (by norm_num),
    Function.iterate_succ_apply, gs 703125 616957 234375 1028262 b (by norm_num), Function.iterate_zero_apply]
  omega

lemma c17282 (b : ℕ) : gg^[7] (19683 * b + 17282) % 3 = 0 := by
  rw [Function.iterate_succ_apply, gs 19683 17282 6561 28804 b (by norm_num),
    Function.iterate_succ_apply, gs 32805 28804 10935 48007 b (by norm_num),
    Function.iterate_succ_apply, gs 54675 48007 18225 80012 b (by norm_num),
    Function.iterate_succ_apply, gs 91125 80012 30375 133354 b (by norm_num),
    Function.iterate_succ_apply, gs 151875 133354 50625 222257 b (by norm_num),
    Function.iterate_succ_apply, gs 253125 222257 84375 370429 b (by norm_num),
    Function.iterate_succ_apply, gs 421875 370429 140625 617382 b (by norm_num), Function.iterate_zero_apply]
  omega

lemma c17309 (b : ℕ) : gg^[6] (19683 * b + 17309) % 3 = 0 := by
  rw [Function.iterate_succ_apply, gs 19683 17309 6561 28849 b (by norm_num),
    Function.iterate_succ_apply, gs 32805 28849 10935 48082 b (by norm_num),
    Function.iterate_succ_apply, gs 54675 48082 18225 80137 b (by norm_num),
    Function.iterate_succ_apply, gs 91125 80137 30375 133562 b (by norm_num),
    Function.iterate_succ_apply, gs 151875 133562 50625 222604 b (by norm_num),
    Function.iterate_succ_apply, gs 253125 222604 84375 371007 b (by norm_num), Function.iterate_zero_apply]
  omega

lemma c17900 (b : ℕ) : gg^[6] (19683 * b + 17900) % 3 = 0 := by
  rw [Function.iterate_succ_apply, gs 19683 17900 6561 29834 b (by norm_num),
    Function.iterate_succ_apply, gs 32805 29834 10935 49724 b (by norm_num),
    Function.iterate_succ_apply, gs 54675 49724 18225 82874 b (by norm_num),
    Function.iterate_succ_apply, gs 91125 82874 30375 138124 b (by norm_num),
    Function.iterate_succ_apply, gs 151875 138124 50625 230207 b (by norm_num),
    Function.iterate_succ_apply, gs 253125 230207 84375 383679 b (by norm_num), Function.iterate_zero_apply]
  omega

lemma c17918 (b : ℕ) : gg^[7] (19683 * b + 17918) % 3 = 0 := by
  rw [Function.iterate_succ_apply, gs 19683 17918 6561 29864 b (by norm_num),
    Function.iterate_succ_apply, gs 32805 29864 10935 49774 b (by norm_num),
    Function.iterate_succ_apply, gs 54675 49774 18225 82957 b (by norm_num),
    Function.iterate_succ_apply, gs 91125 82957 30375 138262 b (by norm_num),
    Function.iterate_succ_apply, gs 151875 138262 50625 230437 b (by norm_num),
    Function.iterate_succ_apply, gs 253125 230437 84375 384062 b (by norm_num),
    Function.iterate_succ_apply, gs 421875 384062 140625 640104 b (by norm_num), Function.iterate_zero_apply]
  omega

lemma c17927 (b : ℕ) : gg^[8] (19683 * b + 17927) % 3 = 0 := by
  rw [Function.iterate_succ_apply, gs 19683 17927 6561 29879 b (by norm_num),
    Function.iterate_succ_apply, gs 32805 29879 10935 49799 b (by norm_num),
    Function.iterate_succ_apply, gs 54675 49799 18225 82999 b (by norm_num),
    Function.iterate_succ_apply, gs 91125 82999 30375 138332 b (by norm_num),
    Function.iterate_succ_apply, gs 151875 138332 50625 230554 b (by norm_num),
    Function.iterate_succ_apply, gs 253125 230554 84375 384257 b (by norm_num),
    Function.iterate_succ_apply, gs 421875 384257 140625 640429 b (by norm_num),
    Function.iterate_succ_apply, gs 703125 640429 234375 1067382 b (by norm_num), Function.iterate_zero_apply]
  omega

lemma c17939 (b : ℕ) : gg^[7] (19683 * b + 17939) % 3 = 0 := by
  rw [Function.iterate_succ_apply, gs 19683 17939 6561 29899 b (by norm_num),
    Function.iterate_succ_apply, gs 32805 29899 10935 49832 b (by norm_num),
    Function.iterate_succ_apply, gs 54675 49832 18225 83054 b (by norm_num),
    Function.iterate_succ_apply, gs 91125 83054 30375 138424 b (by norm_num),
    Function.iterate_succ_apply, gs 151875 138424 50625 230707 b (by norm_num),
    Function.iterate_succ_apply, gs 253125 230707 84375 384512 b (by norm_num),
    Function.iterate_succ_apply, gs 421875 384512 140625 640854 b (by norm_num), Function.iterate_zero_apply]
  omega

lemma c17999 (b : ℕ) : gg^[7] (19683 * b + 17999) % 3 = 0 := by
  rw [Function.iterate_succ_apply, gs 19683 17999 6561 29999 b (by norm_num),
    Function.iterate_succ_apply, gs 32805 29999 10935 49999 b (by norm_num),
    Function.iterate_succ_apply, gs 54675 49999 18225 83332 b (by norm_num),
    Function.iterate_succ_apply, gs 91125 83332 30375 138887 b (by norm_num),
    Function.iterate_succ_apply, gs 151875 138887 50625 231479 b (by norm_num),
    Function.iterate_succ_apply, gs 253125 231479 84375 385799 b (by norm_num),
    Function.iterate_succ_apply, gs 421875 385799 140625 642999 b (by norm_num), Function.iterate_zero_apply]
  omega

lemma c18011 (b : ℕ) : gg^[8] (19683 * b + 18011) % 3 = 0 := by
  rw [Function.iterate_succ_apply, gs 19683 18011 6561 30019 b (by norm_num),
    Function.iterate_succ_apply, gs 32805 30019 10935 50032 b (by norm_num),
    Function.iterate_succ_apply, gs 54675 50032 18225 83387 b (by norm_num),
    Function.iterate_succ_apply, gs 91125 83387 30375 138979 b (by norm_num),
    Function.iterate_succ_apply, gs 151875 138979 50625 231632 b (by norm_num),
    Function.iterate_succ_apply, gs 253125 231632 84375 386054 b (by norm_num),
    Function.iterate_succ_apply, gs 421875 386054 140625 643424 b (by norm_num),
    Function.iterate_succ_apply, gs 703125 643424 234375 1072374 b (by norm_num), Function.iterate_zero_apply]
  omega

lemma c18020 (b : ℕ) : gg^[7] (19683 * b + 18020) % 3 = 0 := by
  rw [Function.iterate_succ_apply, gs 19683 18020 6561 30034 b (by norm_num),
    Function.iterate_succ_apply, gs 32805 30034 10935 50057 b (by norm_num),
    Function.iterate_succ_apply, gs 54675 50057 18225 83429 b (by norm_num),
    Function.iterate_succ_apply, gs 91125 83429 30375 139049 b (by norm_num),
    Function.iterate_succ_apply, gs 151875 139049 50625 231749 b (by norm_num),
    Function.iterate_succ_apply, gs 253125 231749 84375 386249 b (by norm_num),
    Function.iterate_succ_apply, gs 421875 386249 140625 643749 b (by norm_num), Function.iterate_zero_apply]
  omega

lemma c18038 (b : ℕ) : gg^[8] (19683 * b + 18038) % 3 = 0 := by
  rw [Function.iterate_succ_apply, gs 19683 18038 6561 30064 b (by norm_num),
    Function.iterate_succ_apply, gs 32805 30064 10935 50107 b (by norm_num),
    Function.iterate_succ_apply, gs 54675 50107 18225 83512 b (by norm_num),
    Function.iterate_succ_apply, gs 91125 83512 30375 139187 b (by norm_num),
    Function.iterate_succ_apply, gs 151875 139187 50625 231979 b (by norm_num),
    Function.iterate_succ_apply, gs 253125 231979 84375 386632 b (by norm_num),
    Function.iterate_succ_apply, gs 421875 386632 140625 644387 b (by norm_num),
    Function.iterate_succ_apply, gs 703125 644387 234375 1073979 b (by norm_num), Function.iterate_zero_apply]
  omega

lemma c18647 (b : ℕ) : gg^[6] (19683 * b + 18647) % 3 = 0 := by
  rw [Function.iterate_succ_apply, gs 19683 18647 6561 31079 b (by norm_num),
    Function.iterate_succ_apply, gs 32805 31079 10935 51799 b (by norm_num),
    Function.iterate_succ_apply, gs 54675 51799 18225 86332 b (by norm_num),
    Function.iterate_succ_apply, gs 91125 86332 30375 143887 b (by norm_num),
    Function.iterate_succ_apply, gs 151875 143887 50625 239812 b (by norm_num),
    Function.iterate_succ_apply, gs 253125 239812 84375 399687 b (by norm_num), Function.iterate_zero_apply]
  omega

lemma c18656 (b : ℕ) : gg^[6] (19683 * b + 18656) % 3 = 0 := by
  rw [Function.iterate_succ_apply, gs 19683 18656 6561 31094 b (by norm_num),
    Function.iterate_succ_apply, gs 32805 31094 10935 51824 b (by norm_num),
    Function.iterate_succ_apply, gs 54675 51824 18225 86374 b (by norm_num),
    Function.iterate_succ_apply, gs 91125 86374 30375 143957 b (by norm_num),
    Function.iterate_succ_apply, gs 151875 143957 50625 239929 b (by norm_num),
    Function.iterate_succ_apply, gs 253125 239929 84375 399882 b (by norm_num), Function.iterate_zero_apply]
  omega

lemma c18668 (b : ℕ) : gg^[6] (19683 * b + 18668) % 3 = 0 := by
  rw [Function.iterate_succ_apply, gs 19683 18668 6561 31114 b (by norm_num),
    Function.iterate_succ_apply, gs 32805 31114 10935 51857 b (by norm_num),
    Function.iterate_succ_apply, gs 54675 51857 18225 86429 b (by norm_num),
    Function.iterate_succ_apply, gs 91125 86429 30375 144049 b (by norm_num),
    Function.iterate_succ_apply, gs 151875 144049 50625 240082 b (by norm_num),
    Function.iterate_succ_apply, gs 253125 240082 84375 400137 b (by norm_num), Function.iterate_zero_apply]
  omega

lemma c18728 (b : ℕ) : gg^[6] (19683 * b + 18728) % 3 = 0 := by
  rw [Function.iterate_succ_apply, gs 19683 18728 6561 31214 b (by norm_num),
    Function.iterate_succ_apply, gs 32805 31214 10935 52024 b (by norm_num),
    Function.iterate_succ_apply, gs 54675 52024 18225 86707 b (by norm_num),
    Function.iterate_succ_apply, gs 91125 86707 30375 144512 b (by norm_num),
    Function.iterate_succ_apply, gs 151875 144512 50625 240854 b (by norm_num),
    Function.iterate_succ_apply, gs 253125 240854 84375 401424 b (by norm_num), Function.iterate_zero_apply]
  omega

lemma c18740 (b : ℕ) : gg^[6] (19683 * b + 18740) % 3 = 0 := by
  rw [Function.iterate_succ_apply, gs 19683 18740 6561 31234 b (by norm_num),
    Function.iterate_succ_apply, gs 32805 31234 10935 52057 b (by norm_num),
    Function.iterate_succ_apply, gs 54675 52057 18225 86762 b (by norm_num),
    Function.iterate_succ_apply, gs 91125 86762 30375 144604 b (by norm_num),
    Function.iterate_succ_apply, gs 151875 144604 50625 241007 b (by norm_num),
    Function.iterate_succ_apply, gs 253125 241007 84375 401679 b (by norm_num), Function.iterate_zero_apply]
  omega

lemma c18749 (b : ℕ) : gg^[6] (19683 * b + 18749) % 3 = 0 := by
  rw [Function.iterate_succ_apply, gs 19683 18749 6561 31249 b (by norm_num),
    Function.iterate_succ_apply, gs 32805 31249 10935 52082 b (by norm_num),
    Function.iterate_succ_apply, gs 54675 52082 18225 86804 b (by norm_num),
    Function.iterate_succ_apply, gs 91125 86804 30375 144674 b (by norm_num),
    Function.iterate_succ_apply, gs 151875 144674 50625 241124 b (by norm_num),
    Function.iterate_succ_apply, gs 253125 241124 84375 401874 b (by norm_num), Function.iterate_zero_apply]
  omega

lemma c19358 (b : ℕ) : gg^[8] (19683 * b + 19358) % 3 = 0 := by
  rw [Function.iterate_succ_apply, gs 19683 19358 6561 32264 b (by norm_num),
    Function.iterate_succ_apply, gs 32805 32264 10935 53774 b (by norm_num),
    Function.iterate_succ_apply, gs 54675 53774 18225 89624 b (by norm_num),
    Function.iterate_succ_apply, gs 91125 89624 30375 149374 b (by norm_num),
    Function.iterate_succ_apply, gs 151875 149374 50625 248957 b (by norm_num),
    Function.iterate_succ_apply, gs 253125 248957 84375 414929 b (by norm_num),
    Function.iterate_succ_apply, gs 421875 414929 140625 691549 b (by norm_num),
    Function.iterate_succ_apply, gs 703125 691549 234375 1152582 b (by norm_num), Function.iterate_zero_apply]
  omega

lemma c19376 (b : ℕ) : gg^[7] (19683 * b + 19376) % 3 = 0 := by
  rw [Function.iterate_succ_apply, gs 19683 19376 6561 32294 b (by norm_num),
    Function.iterate_succ_apply, gs 32805 32294 10935 53824 b (by norm_num),
    Function.iterate_succ_apply, gs 54675 53824 18225 89707 b (by norm_num),
    Function.iterate_succ_apply, gs 91125 89707 30375 149512 b (by norm_num),
    Function.iterate_succ_apply, gs 151875 149512 50625 249187 b (by norm_num),
    Function.iterate_succ_apply, gs 253125 249187 84375 415312 b (by norm_num),
    Function.iterate_succ_apply, gs 421875 415312 140625 692187 b (by norm_num), Function.iterate_zero_apply]
  omega

lemma c19385 (b : ℕ) : gg^[8] (19683 * b + 19385) % 3 = 0 := by
  rw [Function.iterate_succ_apply, gs 19683 19385 6561 32309 b (by norm_num),
    Function.iterate_succ_apply, gs 32805 32309 10935 53849 b (by norm_num),
    Function.iterate_succ_apply, gs 54675 53849 18225 89749 b (by norm_num),
    Function.iterate_succ_apply, gs 91125 89749 30375 149582 b (by norm_num),
    Function.iterate_succ_apply, gs 151875 149582 50625 249304 b (by norm_num),
    Function.iterate_succ_apply, gs 253125 249304 84375 415507 b (by norm_num),
    Function.iterate_succ_apply, gs 421875 415507 140625 692512 b (by norm_num),
    Function.iterate_succ_apply, gs 703125 692512 234375 1154187 b (by norm_num), Function.iterate_zero_apply]
  omega

lemma c19397 (b : ℕ) : gg^[7] (19683 * b + 19397) % 3 = 0 := by
  rw [Function.iterate_succ_apply, gs 19683 19397 6561 32329 b (by norm_num),
    Function.iterate_succ_apply, gs 32805 32329 10935 53882 b (by norm_num),
    Function.iterate_succ_apply, gs 54675 53882 18225 89804 b (by norm_num),
    Function.iterate_succ_apply, gs 91125 89804 30375 149674 b (by norm_num),
    Function.iterate_succ_apply, gs 151875 149674 50625 249457 b (by norm_num),
    Function.iterate_succ_apply, gs 253125 249457 84375 415762 b (by norm_num),
    Function.iterate_succ_apply, gs 421875 415762 140625 692937 b (by norm_num), Function.iterate_zero_apply]
  omega

lemma c19457 (b : ℕ) : gg^[7] (19683 * b + 19457) % 3 = 0 := by
  rw [Function.iterate_succ_apply, gs 19683 19457 6561 32429 b (by norm_num),
    Function.iterate_succ_apply, gs 32805 32429 10935 54049 b (by norm_num),
    Function.iterate_succ_apply, gs 54675 54049 18225 90082 b (by norm_num),
    Function.iterate_succ_apply, gs 91125 90082 30375 150137 b (by norm_num),
    Function.iterate_succ_apply, gs 151875 150137 50625 250229 b (by norm_num),
    Function.iterate_succ_apply, gs 253125 250229 84375 417049 b (by norm_num),
    Function.iterate_succ_apply, gs 421875 417049 140625 695082 b (by norm_num), Function.iterate_zero_apply]
  omega

lemma c19469 (b : ℕ) : gg^[8] (19683 * b + 19469) % 3 = 0 := by
  rw [Function.iterate_succ_apply, gs 19683 19469 6561 32449 b (by norm_num),
    Function.iterate_succ_apply, gs 32805 32449 10935 54082 b (by norm_num),
    Function.iterate_succ_apply, gs 54675 54082 18225 90137 b (by norm_num),
    Function.iterate_succ_apply, gs 91125 90137 30375 150229 b (by norm_num),
    Function.iterate_succ_apply, gs 151875 150229 50625 250382 b (by norm_num),
    Function.iterate_succ_apply, gs 253125 250382 84375 417304 b (by norm_num),
    Function.iterate_succ_apply, gs 421875 417304 140625 695507 b (by norm_num),
    Function.iterate_succ_apply, gs 703125 695507 234375 1159179 b (by norm_num), Function.iterate_zero_apply]
  omega

lemma c19478 (b : ℕ) : gg^[7] (19683 * b + 19478) % 3 = 0 := by
  rw [Function.iterate_succ_apply, gs 19683 19478 6561 32464 b (by norm_num),
    Function.iterate_succ_apply, gs 32805 32464 10935 54107 b (by norm_num),
    Function.iterate_succ_apply, gs 54675 54107 18225 90179 b (by norm_num),
    Function.iterate_succ_apply, gs 91125 90179 30375 150299 b (by norm_num),
    Function.iterate_succ_apply, gs 151875 150299 50625 250499 b (by norm_num),
    Function.iterate_succ_apply, gs 253125 250499 84375 417499 b (by norm_num),
    Function.iterate_succ_apply, gs 421875 417499 140625 695832 b (by norm_num), Function.iterate_zero_apply]
  omega

lemma c19496 (b : ℕ) : gg^[6] (19683 * b + 19496) % 3 = 0 := by
  rw [Function.iterate_succ_apply, gs 19683 19496 6561 32494 b (by norm_num),
    Function.iterate_succ_apply, gs 32805 32494 10935 54157 b (by norm_num),
    Function.iterate_succ_apply, gs 54675 54157 18225 90262 b (by norm_num),
    Function.iterate_succ_apply, gs 91125 90262 30375 150437 b (by norm_num),
    Function.iterate_succ_apply, gs 151875 150437 50625 250729 b (by norm_num),
    Function.iterate_succ_apply, gs 253125 250729 84375 417882 b (by norm_num), Function.iterate_zero_apply]
  omega

end OMA.Q6A087707

set_option maxRecDepth 20000 in
theorem OMA.solution : OMA.R_oeis_a087707_R1_H2_R2_H3_R1.H1 := by
  intro n hn _ hm
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact OMA.Q6A087707.settle n 6 hn (by rw [show n = 19683 * (n / 19683) + 404 by omega]; exact OMA.Q6A087707.c404 _)
  · exact OMA.Q6A087707.settle n 7 hn (by rw [show n = 19683 * (n / 19683) + 431 by omega]; exact OMA.Q6A087707.c431 _)
  · exact OMA.Q6A087707.settle n 8 hn (by rw [show n = 19683 * (n / 19683) + 443 by omega]; exact OMA.Q6A087707.c443 _)
  · exact OMA.Q6A087707.settle n 8 hn (by rw [show n = 19683 * (n / 19683) + 1133 by omega]; exact OMA.Q6A087707.c1133 _)
  · exact OMA.Q6A087707.settle n 6 hn (by rw [show n = 19683 * (n / 19683) + 1151 by omega]; exact OMA.Q6A087707.c1151 _)
  · exact OMA.Q6A087707.settle n 6 hn (by rw [show n = 19683 * (n / 19683) + 1160 by omega]; exact OMA.Q6A087707.c1160 _)
  · exact OMA.Q6A087707.settle n 6 hn (by rw [show n = 19683 * (n / 19683) + 1172 by omega]; exact OMA.Q6A087707.c1172 _)
  · exact OMA.Q6A087707.settle n 6 hn (by rw [show n = 19683 * (n / 19683) + 1232 by omega]; exact OMA.Q6A087707.c1232 _)
  · exact OMA.Q6A087707.settle n 6 hn (by rw [show n = 19683 * (n / 19683) + 1244 by omega]; exact OMA.Q6A087707.c1244 _)
  · exact OMA.Q6A087707.settle n 6 hn (by rw [show n = 19683 * (n / 19683) + 1253 by omega]; exact OMA.Q6A087707.c1253 _)
  · exact OMA.Q6A087707.settle n 7 hn (by rw [show n = 19683 * (n / 19683) + 1271 by omega]; exact OMA.Q6A087707.c1271 _)
  · exact OMA.Q6A087707.settle n 7 hn (by rw [show n = 19683 * (n / 19683) + 1862 by omega]; exact OMA.Q6A087707.c1862 _)
  · exact OMA.Q6A087707.settle n 7 hn (by rw [show n = 19683 * (n / 19683) + 1889 by omega]; exact OMA.Q6A087707.c1889 _)
  · exact OMA.Q6A087707.settle n 8 hn (by rw [show n = 19683 * (n / 19683) + 1901 by omega]; exact OMA.Q6A087707.c1901 _)
  · exact OMA.Q6A087707.settle n 6 hn (by rw [show n = 19683 * (n / 19683) + 2000 by omega]; exact OMA.Q6A087707.c2000 _)
  · exact OMA.Q6A087707.settle n 6 hn (by rw [show n = 19683 * (n / 19683) + 2591 by omega]; exact OMA.Q6A087707.c2591 _)
  · exact OMA.Q6A087707.settle n 8 hn (by rw [show n = 19683 * (n / 19683) + 2609 by omega]; exact OMA.Q6A087707.c2609 _)
  · exact OMA.Q6A087707.settle n 7 hn (by rw [show n = 19683 * (n / 19683) + 2702 by omega]; exact OMA.Q6A087707.c2702 _)
  · exact OMA.Q6A087707.settle n 8 hn (by rw [show n = 19683 * (n / 19683) + 2711 by omega]; exact OMA.Q6A087707.c2711 _)
  · exact OMA.Q6A087707.settle n 7 hn (by rw [show n = 19683 * (n / 19683) + 2729 by omega]; exact OMA.Q6A087707.c2729 _)
  · exact OMA.Q6A087707.settle n 7 hn (by rw [show n = 19683 * (n / 19683) + 3320 by omega]; exact OMA.Q6A087707.c3320 _)
  · exact OMA.Q6A087707.settle n 6 hn (by rw [show n = 19683 * (n / 19683) + 3338 by omega]; exact OMA.Q6A087707.c3338 _)
  · exact OMA.Q6A087707.settle n 6 hn (by rw [show n = 19683 * (n / 19683) + 3347 by omega]; exact OMA.Q6A087707.c3347 _)
  · exact OMA.Q6A087707.settle n 6 hn (by rw [show n = 19683 * (n / 19683) + 3359 by omega]; exact OMA.Q6A087707.c3359 _)
  · exact OMA.Q6A087707.settle n 6 hn (by rw [show n = 19683 * (n / 19683) + 3419 by omega]; exact OMA.Q6A087707.c3419 _)
  · exact OMA.Q6A087707.settle n 6 hn (by rw [show n = 19683 * (n / 19683) + 3431 by omega]; exact OMA.Q6A087707.c3431 _)
  · exact OMA.Q6A087707.settle n 6 hn (by rw [show n = 19683 * (n / 19683) + 3440 by omega]; exact OMA.Q6A087707.c3440 _)
  · exact OMA.Q6A087707.settle n 8 hn (by rw [show n = 19683 * (n / 19683) + 4067 by omega]; exact OMA.Q6A087707.c4067 _)
  · exact OMA.Q6A087707.settle n 7 hn (by rw [show n = 19683 * (n / 19683) + 4160 by omega]; exact OMA.Q6A087707.c4160 _)
  · exact OMA.Q6A087707.settle n 8 hn (by rw [show n = 19683 * (n / 19683) + 4169 by omega]; exact OMA.Q6A087707.c4169 _)
  · exact OMA.Q6A087707.settle n 6 hn (by rw [show n = 19683 * (n / 19683) + 4187 by omega]; exact OMA.Q6A087707.c4187 _)
  · exact OMA.Q6A087707.settle n 6 hn (by rw [show n = 19683 * (n / 19683) + 4778 by omega]; exact OMA.Q6A087707.c4778 _)
  · exact OMA.Q6A087707.settle n 7 hn (by rw [show n = 19683 * (n / 19683) + 4796 by omega]; exact OMA.Q6A087707.c4796 _)
  · exact OMA.Q6A087707.settle n 7 hn (by rw [show n = 19683 * (n / 19683) + 4817 by omega]; exact OMA.Q6A087707.c4817 _)
  · exact OMA.Q6A087707.settle n 7 hn (by rw [show n = 19683 * (n / 19683) + 4877 by omega]; exact OMA.Q6A087707.c4877 _)
  · exact OMA.Q6A087707.settle n 7 hn (by rw [show n = 19683 * (n / 19683) + 4898 by omega]; exact OMA.Q6A087707.c4898 _)
  · exact OMA.Q6A087707.settle n 6 hn (by rw [show n = 19683 * (n / 19683) + 5525 by omega]; exact OMA.Q6A087707.c5525 _)
  · exact OMA.Q6A087707.settle n 6 hn (by rw [show n = 19683 * (n / 19683) + 5534 by omega]; exact OMA.Q6A087707.c5534 _)
  · exact OMA.Q6A087707.settle n 6 hn (by rw [show n = 19683 * (n / 19683) + 5546 by omega]; exact OMA.Q6A087707.c5546 _)
  · exact OMA.Q6A087707.settle n 6 hn (by rw [show n = 19683 * (n / 19683) + 5606 by omega]; exact OMA.Q6A087707.c5606 _)
  · exact OMA.Q6A087707.settle n 6 hn (by rw [show n = 19683 * (n / 19683) + 5618 by omega]; exact OMA.Q6A087707.c5618 _)
  · exact OMA.Q6A087707.settle n 6 hn (by rw [show n = 19683 * (n / 19683) + 5627 by omega]; exact OMA.Q6A087707.c5627 _)
  · exact OMA.Q6A087707.settle n 8 hn (by rw [show n = 19683 * (n / 19683) + 5645 by omega]; exact OMA.Q6A087707.c5645 _)
  · exact OMA.Q6A087707.settle n 7 hn (by rw [show n = 19683 * (n / 19683) + 6254 by omega]; exact OMA.Q6A087707.c6254 _)
  · exact OMA.Q6A087707.settle n 7 hn (by rw [show n = 19683 * (n / 19683) + 6275 by omega]; exact OMA.Q6A087707.c6275 _)
  · exact OMA.Q6A087707.settle n 7 hn (by rw [show n = 19683 * (n / 19683) + 6335 by omega]; exact OMA.Q6A087707.c6335 _)
  · exact OMA.Q6A087707.settle n 7 hn (by rw [show n = 19683 * (n / 19683) + 6356 by omega]; exact OMA.Q6A087707.c6356 _)
  · exact OMA.Q6A087707.settle n 6 hn (by rw [show n = 19683 * (n / 19683) + 6374 by omega]; exact OMA.Q6A087707.c6374 _)
  · exact OMA.Q6A087707.settle n 6 hn (by rw [show n = 19683 * (n / 19683) + 6965 by omega]; exact OMA.Q6A087707.c6965 _)
  · exact OMA.Q6A087707.settle n 7 hn (by rw [show n = 19683 * (n / 19683) + 6992 by omega]; exact OMA.Q6A087707.c6992 _)
  · exact OMA.Q6A087707.settle n 8 hn (by rw [show n = 19683 * (n / 19683) + 7064 by omega]; exact OMA.Q6A087707.c7064 _)
  · exact OMA.Q6A087707.settle n 8 hn (by rw [show n = 19683 * (n / 19683) + 7076 by omega]; exact OMA.Q6A087707.c7076 _)
  · exact OMA.Q6A087707.settle n 8 hn (by rw [show n = 19683 * (n / 19683) + 7103 by omega]; exact OMA.Q6A087707.c7103 _)
  · exact OMA.Q6A087707.settle n 6 hn (by rw [show n = 19683 * (n / 19683) + 7712 by omega]; exact OMA.Q6A087707.c7712 _)
  · exact OMA.Q6A087707.settle n 6 hn (by rw [show n = 19683 * (n / 19683) + 7721 by omega]; exact OMA.Q6A087707.c7721 _)
  · exact OMA.Q6A087707.settle n 6 hn (by rw [show n = 19683 * (n / 19683) + 7733 by omega]; exact OMA.Q6A087707.c7733 _)
  · exact OMA.Q6A087707.settle n 6 hn (by rw [show n = 19683 * (n / 19683) + 7793 by omega]; exact OMA.Q6A087707.c7793 _)
  · exact OMA.Q6A087707.settle n 6 hn (by rw [show n = 19683 * (n / 19683) + 7805 by omega]; exact OMA.Q6A087707.c7805 _)
  · exact OMA.Q6A087707.settle n 6 hn (by rw [show n = 19683 * (n / 19683) + 7814 by omega]; exact OMA.Q6A087707.c7814 _)
  · exact OMA.Q6A087707.settle n 7 hn (by rw [show n = 19683 * (n / 19683) + 7832 by omega]; exact OMA.Q6A087707.c7832 _)
  · exact OMA.Q6A087707.settle n 7 hn (by rw [show n = 19683 * (n / 19683) + 8423 by omega]; exact OMA.Q6A087707.c8423 _)
  · exact OMA.Q6A087707.settle n 7 hn (by rw [show n = 19683 * (n / 19683) + 8450 by omega]; exact OMA.Q6A087707.c8450 _)
  · exact OMA.Q6A087707.settle n 8 hn (by rw [show n = 19683 * (n / 19683) + 8522 by omega]; exact OMA.Q6A087707.c8522 _)
  · exact OMA.Q6A087707.settle n 8 hn (by rw [show n = 19683 * (n / 19683) + 8534 by omega]; exact OMA.Q6A087707.c8534 _)
  · exact OMA.Q6A087707.settle n 6 hn (by rw [show n = 19683 * (n / 19683) + 8561 by omega]; exact OMA.Q6A087707.c8561 _)
  · exact OMA.Q6A087707.settle n 6 hn (by rw [show n = 19683 * (n / 19683) + 9152 by omega]; exact OMA.Q6A087707.c9152 _)
  · exact OMA.Q6A087707.settle n 8 hn (by rw [show n = 19683 * (n / 19683) + 9179 by omega]; exact OMA.Q6A087707.c9179 _)
  · exact OMA.Q6A087707.settle n 8 hn (by rw [show n = 19683 * (n / 19683) + 9191 by omega]; exact OMA.Q6A087707.c9191 _)
  · exact OMA.Q6A087707.settle n 7 hn (by rw [show n = 19683 * (n / 19683) + 9263 by omega]; exact OMA.Q6A087707.c9263 _)
  · exact OMA.Q6A087707.settle n 7 hn (by rw [show n = 19683 * (n / 19683) + 9290 by omega]; exact OMA.Q6A087707.c9290 _)
  · exact OMA.Q6A087707.settle n 7 hn (by rw [show n = 19683 * (n / 19683) + 9881 by omega]; exact OMA.Q6A087707.c9881 _)
  · exact OMA.Q6A087707.settle n 6 hn (by rw [show n = 19683 * (n / 19683) + 9899 by omega]; exact OMA.Q6A087707.c9899 _)
  · exact OMA.Q6A087707.settle n 6 hn (by rw [show n = 19683 * (n / 19683) + 9908 by omega]; exact OMA.Q6A087707.c9908 _)
  · exact OMA.Q6A087707.settle n 6 hn (by rw [show n = 19683 * (n / 19683) + 9920 by omega]; exact OMA.Q6A087707.c9920 _)
  · exact OMA.Q6A087707.settle n 6 hn (by rw [show n = 19683 * (n / 19683) + 9980 by omega]; exact OMA.Q6A087707.c9980 _)
  · exact OMA.Q6A087707.settle n 6 hn (by rw [show n = 19683 * (n / 19683) + 9992 by omega]; exact OMA.Q6A087707.c9992 _)
  · exact OMA.Q6A087707.settle n 6 hn (by rw [show n = 19683 * (n / 19683) + 10001 by omega]; exact OMA.Q6A087707.c10001 _)
  · exact OMA.Q6A087707.settle n 8 hn (by rw [show n = 19683 * (n / 19683) + 10610 by omega]; exact OMA.Q6A087707.c10610 _)
  · exact OMA.Q6A087707.settle n 8 hn (by rw [show n = 19683 * (n / 19683) + 10637 by omega]; exact OMA.Q6A087707.c10637 _)
  · exact OMA.Q6A087707.settle n 8 hn (by rw [show n = 19683 * (n / 19683) + 10649 by omega]; exact OMA.Q6A087707.c10649 _)
  · exact OMA.Q6A087707.settle n 7 hn (by rw [show n = 19683 * (n / 19683) + 10721 by omega]; exact OMA.Q6A087707.c10721 _)
  · exact OMA.Q6A087707.settle n 6 hn (by rw [show n = 19683 * (n / 19683) + 10748 by omega]; exact OMA.Q6A087707.c10748 _)
  · exact OMA.Q6A087707.settle n 6 hn (by rw [show n = 19683 * (n / 19683) + 11339 by omega]; exact OMA.Q6A087707.c11339 _)
  · exact OMA.Q6A087707.settle n 7 hn (by rw [show n = 19683 * (n / 19683) + 11357 by omega]; exact OMA.Q6A087707.c11357 _)
  · exact OMA.Q6A087707.settle n 7 hn (by rw [show n = 19683 * (n / 19683) + 11378 by omega]; exact OMA.Q6A087707.c11378 _)
  · exact OMA.Q6A087707.settle n 7 hn (by rw [show n = 19683 * (n / 19683) + 11438 by omega]; exact OMA.Q6A087707.c11438 _)
  · exact OMA.Q6A087707.settle n 7 hn (by rw [show n = 19683 * (n / 19683) + 11459 by omega]; exact OMA.Q6A087707.c11459 _)
  · exact OMA.Q6A087707.settle n 8 hn (by rw [show n = 19683 * (n / 19683) + 12068 by omega]; exact OMA.Q6A087707.c12068 _)
  · exact OMA.Q6A087707.settle n 6 hn (by rw [show n = 19683 * (n / 19683) + 12086 by omega]; exact OMA.Q6A087707.c12086 _)
  · exact OMA.Q6A087707.settle n 6 hn (by rw [show n = 19683 * (n / 19683) + 12095 by omega]; exact OMA.Q6A087707.c12095 _)
  · exact OMA.Q6A087707.settle n 6 hn (by rw [show n = 19683 * (n / 19683) + 12107 by omega]; exact OMA.Q6A087707.c12107 _)
  · exact OMA.Q6A087707.settle n 6 hn (by rw [show n = 19683 * (n / 19683) + 12167 by omega]; exact OMA.Q6A087707.c12167 _)
  · exact OMA.Q6A087707.settle n 6 hn (by rw [show n = 19683 * (n / 19683) + 12179 by omega]; exact OMA.Q6A087707.c12179 _)
  · exact OMA.Q6A087707.settle n 6 hn (by rw [show n = 19683 * (n / 19683) + 12188 by omega]; exact OMA.Q6A087707.c12188 _)
  · exact OMA.Q6A087707.settle n 7 hn (by rw [show n = 19683 * (n / 19683) + 12815 by omega]; exact OMA.Q6A087707.c12815 _)
  · exact OMA.Q6A087707.settle n 7 hn (by rw [show n = 19683 * (n / 19683) + 12836 by omega]; exact OMA.Q6A087707.c12836 _)
  · exact OMA.Q6A087707.settle n 7 hn (by rw [show n = 19683 * (n / 19683) + 12896 by omega]; exact OMA.Q6A087707.c12896 _)
  · exact OMA.Q6A087707.settle n 7 hn (by rw [show n = 19683 * (n / 19683) + 12917 by omega]; exact OMA.Q6A087707.c12917 _)
  · exact OMA.Q6A087707.settle n 6 hn (by rw [show n = 19683 * (n / 19683) + 12935 by omega]; exact OMA.Q6A087707.c12935 _)
  · exact OMA.Q6A087707.settle n 6 hn (by rw [show n = 19683 * (n / 19683) + 13526 by omega]; exact OMA.Q6A087707.c13526 _)
  · exact OMA.Q6A087707.settle n 8 hn (by rw [show n = 19683 * (n / 19683) + 13544 by omega]; exact OMA.Q6A087707.c13544 _)
  · exact OMA.Q6A087707.settle n 7 hn (by rw [show n = 19683 * (n / 19683) + 13553 by omega]; exact OMA.Q6A087707.c13553 _)
  · exact OMA.Q6A087707.settle n 8 hn (by rw [show n = 19683 * (n / 19683) + 13646 by omega]; exact OMA.Q6A087707.c13646 _)
  · exact OMA.Q6A087707.settle n 6 hn (by rw [show n = 19683 * (n / 19683) + 14273 by omega]; exact OMA.Q6A087707.c14273 _)
  · exact OMA.Q6A087707.settle n 6 hn (by rw [show n = 19683 * (n / 19683) + 14282 by omega]; exact OMA.Q6A087707.c14282 _)
  · exact OMA.Q6A087707.settle n 6 hn (by rw [show n = 19683 * (n / 19683) + 14294 by omega]; exact OMA.Q6A087707.c14294 _)
  · exact OMA.Q6A087707.settle n 6 hn (by rw [show n = 19683 * (n / 19683) + 14354 by omega]; exact OMA.Q6A087707.c14354 _)
  · exact OMA.Q6A087707.settle n 6 hn (by rw [show n = 19683 * (n / 19683) + 14366 by omega]; exact OMA.Q6A087707.c14366 _)
  · exact OMA.Q6A087707.settle n 6 hn (by rw [show n = 19683 * (n / 19683) + 14375 by omega]; exact OMA.Q6A087707.c14375 _)
  · exact OMA.Q6A087707.settle n 7 hn (by rw [show n = 19683 * (n / 19683) + 14393 by omega]; exact OMA.Q6A087707.c14393 _)
  · exact OMA.Q6A087707.settle n 7 hn (by rw [show n = 19683 * (n / 19683) + 14984 by omega]; exact OMA.Q6A087707.c14984 _)
  · exact OMA.Q6A087707.settle n 8 hn (by rw [show n = 19683 * (n / 19683) + 15002 by omega]; exact OMA.Q6A087707.c15002 _)
  · exact OMA.Q6A087707.settle n 7 hn (by rw [show n = 19683 * (n / 19683) + 15011 by omega]; exact OMA.Q6A087707.c15011 _)
  · exact OMA.Q6A087707.settle n 8 hn (by rw [show n = 19683 * (n / 19683) + 15104 by omega]; exact OMA.Q6A087707.c15104 _)
  · exact OMA.Q6A087707.settle n 6 hn (by rw [show n = 19683 * (n / 19683) + 15122 by omega]; exact OMA.Q6A087707.c15122 _)
  · exact OMA.Q6A087707.settle n 6 hn (by rw [show n = 19683 * (n / 19683) + 15713 by omega]; exact OMA.Q6A087707.c15713 _)
  · exact OMA.Q6A087707.settle n 8 hn (by rw [show n = 19683 * (n / 19683) + 15812 by omega]; exact OMA.Q6A087707.c15812 _)
  · exact OMA.Q6A087707.settle n 7 hn (by rw [show n = 19683 * (n / 19683) + 15824 by omega]; exact OMA.Q6A087707.c15824 _)
  · exact OMA.Q6A087707.settle n 7 hn (by rw [show n = 19683 * (n / 19683) + 15851 by omega]; exact OMA.Q6A087707.c15851 _)
  · exact OMA.Q6A087707.settle n 7 hn (by rw [show n = 19683 * (n / 19683) + 16442 by omega]; exact OMA.Q6A087707.c16442 _)
  · exact OMA.Q6A087707.settle n 6 hn (by rw [show n = 19683 * (n / 19683) + 16460 by omega]; exact OMA.Q6A087707.c16460 _)
  · exact OMA.Q6A087707.settle n 6 hn (by rw [show n = 19683 * (n / 19683) + 16469 by omega]; exact OMA.Q6A087707.c16469 _)
  · exact OMA.Q6A087707.settle n 6 hn (by rw [show n = 19683 * (n / 19683) + 16481 by omega]; exact OMA.Q6A087707.c16481 _)
  · exact OMA.Q6A087707.settle n 6 hn (by rw [show n = 19683 * (n / 19683) + 16541 by omega]; exact OMA.Q6A087707.c16541 _)
  · exact OMA.Q6A087707.settle n 6 hn (by rw [show n = 19683 * (n / 19683) + 16553 by omega]; exact OMA.Q6A087707.c16553 _)
  · exact OMA.Q6A087707.settle n 6 hn (by rw [show n = 19683 * (n / 19683) + 16562 by omega]; exact OMA.Q6A087707.c16562 _)
  · exact OMA.Q6A087707.settle n 8 hn (by rw [show n = 19683 * (n / 19683) + 16580 by omega]; exact OMA.Q6A087707.c16580 _)
  · exact OMA.Q6A087707.settle n 8 hn (by rw [show n = 19683 * (n / 19683) + 17270 by omega]; exact OMA.Q6A087707.c17270 _)
  · exact OMA.Q6A087707.settle n 7 hn (by rw [show n = 19683 * (n / 19683) + 17282 by omega]; exact OMA.Q6A087707.c17282 _)
  · exact OMA.Q6A087707.settle n 6 hn (by rw [show n = 19683 * (n / 19683) + 17309 by omega]; exact OMA.Q6A087707.c17309 _)
  · exact OMA.Q6A087707.settle n 6 hn (by rw [show n = 19683 * (n / 19683) + 17900 by omega]; exact OMA.Q6A087707.c17900 _)
  · exact OMA.Q6A087707.settle n 7 hn (by rw [show n = 19683 * (n / 19683) + 17918 by omega]; exact OMA.Q6A087707.c17918 _)
  · exact OMA.Q6A087707.settle n 8 hn (by rw [show n = 19683 * (n / 19683) + 17927 by omega]; exact OMA.Q6A087707.c17927 _)
  · exact OMA.Q6A087707.settle n 7 hn (by rw [show n = 19683 * (n / 19683) + 17939 by omega]; exact OMA.Q6A087707.c17939 _)
  · exact OMA.Q6A087707.settle n 7 hn (by rw [show n = 19683 * (n / 19683) + 17999 by omega]; exact OMA.Q6A087707.c17999 _)
  · exact OMA.Q6A087707.settle n 8 hn (by rw [show n = 19683 * (n / 19683) + 18011 by omega]; exact OMA.Q6A087707.c18011 _)
  · exact OMA.Q6A087707.settle n 7 hn (by rw [show n = 19683 * (n / 19683) + 18020 by omega]; exact OMA.Q6A087707.c18020 _)
  · exact OMA.Q6A087707.settle n 8 hn (by rw [show n = 19683 * (n / 19683) + 18038 by omega]; exact OMA.Q6A087707.c18038 _)
  · exact OMA.Q6A087707.settle n 6 hn (by rw [show n = 19683 * (n / 19683) + 18647 by omega]; exact OMA.Q6A087707.c18647 _)
  · exact OMA.Q6A087707.settle n 6 hn (by rw [show n = 19683 * (n / 19683) + 18656 by omega]; exact OMA.Q6A087707.c18656 _)
  · exact OMA.Q6A087707.settle n 6 hn (by rw [show n = 19683 * (n / 19683) + 18668 by omega]; exact OMA.Q6A087707.c18668 _)
  · exact OMA.Q6A087707.settle n 6 hn (by rw [show n = 19683 * (n / 19683) + 18728 by omega]; exact OMA.Q6A087707.c18728 _)
  · exact OMA.Q6A087707.settle n 6 hn (by rw [show n = 19683 * (n / 19683) + 18740 by omega]; exact OMA.Q6A087707.c18740 _)
  · exact OMA.Q6A087707.settle n 6 hn (by rw [show n = 19683 * (n / 19683) + 18749 by omega]; exact OMA.Q6A087707.c18749 _)
  · exact OMA.Q6A087707.settle n 8 hn (by rw [show n = 19683 * (n / 19683) + 19358 by omega]; exact OMA.Q6A087707.c19358 _)
  · exact OMA.Q6A087707.settle n 7 hn (by rw [show n = 19683 * (n / 19683) + 19376 by omega]; exact OMA.Q6A087707.c19376 _)
  · exact OMA.Q6A087707.settle n 8 hn (by rw [show n = 19683 * (n / 19683) + 19385 by omega]; exact OMA.Q6A087707.c19385 _)
  · exact OMA.Q6A087707.settle n 7 hn (by rw [show n = 19683 * (n / 19683) + 19397 by omega]; exact OMA.Q6A087707.c19397 _)
  · exact OMA.Q6A087707.settle n 7 hn (by rw [show n = 19683 * (n / 19683) + 19457 by omega]; exact OMA.Q6A087707.c19457 _)
  · exact OMA.Q6A087707.settle n 8 hn (by rw [show n = 19683 * (n / 19683) + 19469 by omega]; exact OMA.Q6A087707.c19469 _)
  · exact OMA.Q6A087707.settle n 7 hn (by rw [show n = 19683 * (n / 19683) + 19478 by omega]; exact OMA.Q6A087707.c19478 _)
  · exact OMA.Q6A087707.settle n 6 hn (by rw [show n = 19683 * (n / 19683) + 19496 by omega]; exact OMA.Q6A087707.c19496 _)
