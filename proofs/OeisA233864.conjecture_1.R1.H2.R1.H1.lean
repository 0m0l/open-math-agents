import OMAReductions.R_OeisA233864_conjecture_1_R1_H2_R1
import Mathlib

/-! For every n with 151 <= n <= 1300 a table gives a prime k < 2n with m := k + 1 = σ(k),
m < 2n - 1, and 2n - 1 - m, 2n - 1 + m both prime; so the filtered set defining `a n` is
nonempty. Primality is checked by trial division by 2, 3 and the numbers 6k +- 1 up to the
square root; the table is walked once by a kernel computation. -/

namespace A233864Step

/-- Trial division by `d` and `d + 2` for `d = 5, 11, 17, ...`, stopping once `d * d > p`. -/
def tr (p : ℕ) : ℕ → ℕ → Bool
  | _, 0 => false
  | d, f + 1 => if p < d * d then true else (p % d != 0 && p % (d + 2) != 0 && tr p (d + 6) f)

theorem tr_spec (p : ℕ) (hp2 : ¬ 2 ∣ p) (hp3 : ¬ 3 ∣ p) : ∀ f d, tr p d f = true → d % 6 = 5 →
    (∀ m, 2 ≤ m → m < d → ¬ m ∣ p) → ∀ m, 2 ≤ m → m * m ≤ p → ¬ m ∣ p
  | 0, d, h, _, _ => by simp [tr] at h
  | f + 1, d, h, hd, hlow => by
    intro m hm hmm
    unfold tr at h
    split_ifs at h with hlt
    · exact hlow m hm (by nlinarith)
    · simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at h
      obtain ⟨⟨h1, h2⟩, h3⟩ := h
      refine tr_spec p hp2 hp3 f (d + 6) h3 (by omega) ?_ m hm hmm
      intro k hk hkd hdvd
      by_cases hkd' : k < d
      · exact hlow k hk hkd' hdvd
      · have h2k : ¬ 2 ∣ k := fun h => hp2 (dvd_trans h hdvd)
        have h3k : ¬ 3 ∣ k := fun h => hp3 (dvd_trans h hdvd)
        have hk1 : k ≠ d := fun e => h1 (Nat.mod_eq_zero_of_dvd (e ▸ hdvd))
        have hk2 : k ≠ d + 2 := fun e => h2 (Nat.mod_eq_zero_of_dvd (e ▸ hdvd))
        omega

def isPrimeB (p : ℕ) : Bool :=
  p == 2 || p == 3 || (decide (5 ≤ p) && p % 2 != 0 && p % 3 != 0 && tr p 5 p)

theorem isPrimeB_spec (p : ℕ) (h : isPrimeB p = true) : p.Prime := by
  unfold isPrimeB at h
  simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne,
    ne_eq] at h
  rcases h with (rfl | rfl) | ⟨⟨⟨h5, h2⟩, h3⟩, ht⟩
  · exact Nat.prime_two
  · exact Nat.prime_three
  · have hp2 : ¬ 2 ∣ p := fun h => h2 (Nat.mod_eq_zero_of_dvd h)
    have hp3 : ¬ 3 ∣ p := fun h => h3 (Nat.mod_eq_zero_of_dvd h)
    have key := tr_spec p hp2 hp3 p 5 ht rfl (by
      intro m hm hm5 hdvd
      interval_cases m
      · exact hp2 hdvd
      · exact hp3 hdvd
      · exact hp2 (dvd_trans (by norm_num) hdvd))
    rw [Nat.prime_def_le_sqrt]
    refine ⟨by omega, fun m hm hms => key m hm ?_⟩
    exact Nat.le_sqrt.1 hms

def good (n k : ℕ) : Bool :=
  decide (k < 2 * n) && decide (k + 1 < 2 * n - 1) && isPrimeB k &&
    isPrimeB (2 * n - 1 - (k + 1)) && isPrimeB (2 * n - 1 + (k + 1))

def checkFrom : ℕ → List ℕ → Bool
  | _, [] => true
  | n, y :: ys => good n y && checkFrom (n + 1) ys

theorem checkFrom_spec : ∀ (l : List ℕ) (n : ℕ), checkFrom n l = true →
    ∀ m, n ≤ m → m < n + l.length → ∃ y, good m y = true
  | [], n, _, m, h1, h2 => by simp at h2; omega
  | y :: ys, n, h, m, h1, h2 => by
    simp only [checkFrom, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
    · exact ⟨y, h.1⟩
    · exact checkFrom_spec ys (n + 1) h.2 m (by omega) (by simp at h2; omega)

/-- For `n = 151, ..., 1300`, the least prime witness `k`. -/
def table : List ℕ := [29, 79, 11, 23, 37, 41, 83, 31, 83, 11, 37, 29, 11, 19, 17, 17, 19, 17, 29, 7, 47, 5, 7, 53, 17, 37, 5, 17, 43, 41, 11, 3, 17, 29, 19, 11, 5, 7, 23, 29, 7, 233, 11, 13, 29, 17, 3, 5, 23, 19, 17, 5, 3, 23, 11, 31, 29, 5, 43, 29, 11, 43, 5, 5, 19, 11, 23, 3, 5, 17, 7, 23, 11, 13, 17, 11, 3, 5, 83, 19, 17, 23, 43, 23, 29, 7, 5, 11, 13, 11, 17, 3, 5, 53, 31, 11, 5, 3, 5, 41, 61, 53, 17, 109, 47, 11, 73, 5, 29, 79, 41, 23, 37, 59, 41, 31, 23, 11, 79, 17, 101, 19, 23, 23, 7, 41, 53, 7, 89, 11, 37, 5, 41, 3, 47, 29, 3, 11, 29, 7, 11, 59, 7, 29, 11, 67, 5, 17, 3, 41, 29, 3, 11, 5, 7, 41, 5, 37, 23, 11, 19, 23, 5, 13, 11, 11, 13, 17, 5, 7, 41, 29, 13, 5, 41, 7, 5, 53, 3, 17, 29, 19, 11, 5, 7, 11, 53, 43, 23, 47, 19, 89, 23, 3, 11, 17, 79, 47, 53, 97, 17, 29, 3, 53, 17, 97, 29, 23, 43, 41, 11, 3, 47, 83, 67, 11, 5, 7, 59, 11, 31, 83, 5, 3, 47, 17, 19, 53, 29, 67, 59, 5, 3, 5, 17, 37, 53, 47, 19, 17, 29, 13, 11, 179, 19, 17, 59, 43, 23, 11, 61, 5, 17, 19, 11, 41, 43, 5, 5, 7, 59, 53, 3, 29, 89, 7, 5, 23, 103, 17, 11, 13, 17, 59, 37, 11, 23, 31, 29, 47, 109, 23, 11, 13, 11, 11, 13, 11, 89, 67, 59, 23, 61, 23, 29, 37, 53, 11, 13, 11, 17, 43, 23, 29, 31, 29, 5, 3, 29, 89, 61, 59, 41, 19, 17, 101, 3, 5, 29, 31, 11, 23, 7, 5, 41, 31, 23, 131, 19, 11, 101, 139, 11, 29, 61, 41, 89, 7, 5, 11, 127, 29, 47, 3, 41, 71, 109, 17, 89, 31, 17, 5, 7, 23, 11, 19, 83, 5, 3, 41, 11, 139, 5, 5, 19, 17, 179, 3, 23, 29, 7, 59, 5, 13, 101, 11, 43, 5, 5, 37, 29, 23, 3, 83, 17, 19, 23, 11, 13, 17, 11, 13, 23, 149, 19, 59, 23, 7, 5, 29, 7, 5, 11, 43, 167, 17, 3, 101, 53, 31, 29, 5, 37, 23, 41, 61, 29, 17, 13, 41, 11, 19, 41, 23, 31, 41, 59, 31, 5, 41, 31, 53, 47, 3, 17, 41, 19, 11, 23, 7, 227, 29, 31, 5, 59, 37, 29, 41, 3, 17, 29, 73, 11, 5, 7, 17, 83, 13, 233, 17, 7, 5, 11, 3, 47, 17, 3, 41, 83, 37, 17, 5, 13, 29, 47, 37, 23, 23, 19, 29, 29, 13, 41, 29, 19, 11, 23, 43, 83, 41, 79, 5, 5, 3, 11, 11, 3, 5, 5, 7, 17, 23, 13, 293, 11, 7, 5, 11, 163, 41, 107, 3, 41, 239, 31, 29, 263, 31, 29, 41, 19, 23, 53, 19, 59, 29, 73, 53, 239, 67, 71, 59, 43, 5, 89, 67, 53, 47, 3, 59, 89, 103, 23, 59, 61, 17, 89, 13, 29, 71, 79, 29, 23, 79, 41, 11, 13, 107, 113, 19, 11, 23, 97, 53, 29, 7, 5, 11, 13, 11, 11, 3, 5, 23, 151, 41, 5, 3, 23, 11, 31, 23, 5, 13, 17, 11, 13, 23, 5, 7, 29, 59, 3, 5, 41, 7, 5, 47, 13, 11, 29, 19, 5, 23, 61, 11, 29, 43, 5, 29, 31, 29, 41, 3, 29, 47, 73, 23, 5, 67, 17, 53, 13, 23, 17, 7, 29, 11, 13, 47, 17, 3, 5, 263, 37, 11, 5, 3, 5, 29, 31, 23, 41, 19, 17, 101, 13, 11, 29, 19, 17, 5, 3, 5, 11, 211, 5, 5, 3, 17, 41, 3, 11, 29, 7, 179, 23, 151, 29, 17, 181, 23, 17, 19, 47, 41, 43, 41, 89, 37, 47, 5, 43, 29, 71, 61, 59, 17, 19, 41, 11, 13, 47, 59, 19, 131, 29, 37, 89, 41, 7, 5, 41, 13, 11, 11, 19, 5, 23, 151, 11, 23, 61, 5, 29, 181, 113, 11, 3, 71, 17, 43, 131, 5, 127, 137, 5, 31, 89, 17, 61, 149, 11, 19, 101, 11, 13, 137, 23, 31, 167, 5, 37, 89, 11, 31, 83, 5, 13, 11, 59, 19, 17, 23, 61, 89, 53, 31, 5, 41, 67, 89, 41, 3, 17, 29, 43, 11, 113, 7, 29, 89, 43, 23, 17, 19, 233, 23, 73, 11, 71, 109, 41, 5, 7, 59, 5, 3, 29, 131, 7, 5, 101, 13, 11, 59, 13, 5, 113, 31, 11, 29, 43, 5, 41, 37, 89, 83, 163, 11, 89, 139, 23, 59, 67, 17, 53, 61, 59, 59, 7, 29, 71, 79, 47, 191, 19, 23, 173, 79, 11, 29, 13, 59, 17, 97, 23, 23, 103, 47, 29, 3, 11, 233, 37, 11, 5, 7, 83, 11, 67, 23, 5, 3, 29, 17, 13, 11, 233, 7, 17, 5, 13, 53, 149, 31, 5, 17, 43, 41, 11, 43, 17, 113, 19, 11, 59, 43, 29, 29, 7, 23, 47, 13, 29, 17, 79, 5, 59, 61, 17, 29, 3, 23, 71, 7, 5, 41, 13, 11, 11, 103, 5, 23, 19, 29, 23, 97, 89, 101, 7, 83, 11, 13, 179, 47, 3, 5, 5, 127, 11, 59, 7, 5, 11, 61, 53, 23, 3, 47, 17, 73, 101, 53, 37, 41, 29, 31, 89, 41, 127, 29, 53, 193, 47, 11, 13, 41, 53, 37, 71, 89, 61, 233, 29, 31, 59, 53, 3, 89, 17, 19, 11, 23, 7, 101, 53, 31, 29, 101, 97, 29, 5, 3, 107, 29, 13, 11, 53, 7, 47, 23, 43, 29, 17, 67, 59, 5, 3, 71, 11, 13, 11, 5, 7, 17, 53, 13, 53, 11, 7, 5, 83, 103, 41, 29, 19, 17, 23, 31, 11, 53, 13, 29, 17, 19, 23, 41, 3, 41, 29, 3, 5, 359, 7, 41, 83, 43, 23, 11, 19, 29, 17, 73, 11, 101, 103, 17, 5, 31, 29, 5, 3, 5, 47, 7, 53, 107, 13, 17, 149, 13, 5, 29, 31, 11, 23, 31, 5, 47, 37, 23, 41, 283, 11, 41, 43, 11, 233, 151, 17, 59, 97, 29, 71, 79, 5, 17, 19, 17, 89, 3, 83, 83, 79, 59, 83, 103, 53, 41, 97, 59, 17, 103, 41, 101, 199, 47, 23, 31, 41, 113, 37, 83, 41, 37, 173, 41, 13, 59, 17, 19, 83, 23, 61, 89, 59, 3, 5, 17, 37, 149, 5, 3, 71, 167, 3, 23, 89, 19, 17, 269, 13, 23, 47, 19, 113, 17, 109, 29, 107, 79, 5, 29, 31, 41, 53, 37, 179, 47]

theorem table_ok : checkFrom 151 table = true := by decide +kernel

theorem table_len : table.length = 1150 := by decide +kernel

open ArithmeticFunction ArithmeticFunction.sigma in
theorem sigma_prime (k : ℕ) (hk : k.Prime) : σ 1 k = k + 1 := by
  rw [sigma_one_apply, hk.divisors, Finset.sum_pair hk.one_lt.ne]
  ring

end A233864Step

theorem OMA.solution : OMA.R_OeisA233864_conjecture_1_R1_H2_R1.H1 := by
  intro n h150 h1300
  obtain ⟨k, hg⟩ := A233864Step.checkFrom_spec _ 151 A233864Step.table_ok n (by omega)
    (by rw [A233864Step.table_len]; omega)
  simp only [A233864Step.good, Bool.and_eq_true, decide_eq_true_eq] at hg
  obtain ⟨⟨⟨⟨h1, h2⟩, q1⟩, q2⟩, q3⟩ := hg
  have hk := A233864Step.isPrimeB_spec _ q1
  unfold OeisA233864.a
  rw [if_neg (by omega)]
  dsimp only
  apply Finset.card_pos.2
  refine ⟨k + 1, Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨k, Finset.mem_Ico.2 ⟨hk.one_lt.le, h1⟩,
    A233864Step.sigma_prime k hk⟩, h2, A233864Step.isPrimeB_spec _ q2,
    A233864Step.isPrimeB_spec _ q3⟩⟩
