import OMAReductions.R_oeis_a240708_R1
import Mathlib

/-! For every n with 3 <= n <= 300 a table gives p (the least one) such that p and 2n - p both
lie in A240699 (a prime with a prime at distance 2, 4 or 6). Membership is decided by trial
division by 2, 3 and the numbers 6k +- 1 up to the square root; the table is walked once by a
kernel computation. -/

namespace A240708Step

open OMA.S_oeis_a240708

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

def isAB (p : ℕ) : Bool :=
  isPrimeB p && (isPrimeB (p + 2) || isPrimeB (p + 4) || isPrimeB (p + 6) ||
    (decide (2 < p) && isPrimeB (p - 2)) || (decide (4 < p) && isPrimeB (p - 4)) ||
    (decide (6 < p) && isPrimeB (p - 6)))

theorem isAB_spec (p : ℕ) (h : isAB p = true) : IsA240699 p := by
  unfold isAB at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨hp, h⟩ := h
  refine ⟨isPrimeB_spec _ hp, ?_⟩
  rcases h with ((((h | h) | h) | ⟨hl, h⟩) | ⟨hl, h⟩) | ⟨hl, h⟩
  · exact ⟨2, by simp, Or.inl (isPrimeB_spec _ h)⟩
  · exact ⟨4, by simp, Or.inl (isPrimeB_spec _ h)⟩
  · exact ⟨6, by simp, Or.inl (isPrimeB_spec _ h)⟩
  · exact ⟨2, by simp, Or.inr ⟨hl, isPrimeB_spec _ h⟩⟩
  · exact ⟨4, by simp, Or.inr ⟨hl, isPrimeB_spec _ h⟩⟩
  · exact ⟨6, by simp, Or.inr ⟨hl, isPrimeB_spec _ h⟩⟩

def good (n p : ℕ) : Bool := decide (p ≤ 2 * n) && isAB p && isAB (2 * n - p)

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

/-- For `n = 3, ..., 300`, the least witness `p`. -/
def table : List ℕ := [3, 3, 3, 5, 3, 3, 5, 3, 3, 5, 3, 5, 7, 3, 3, 5, 7, 3, 5, 3, 3, 5, 3, 5, 7, 3, 5, 7, 3, 3, 5, 7, 3, 5, 3, 3, 5, 7, 3, 5, 3, 5, 7, 3, 5, 7, 19, 3, 5, 3, 3, 5, 3, 3, 5, 3, 5, 7, 13, 11, 13, 19, 3, 5, 3, 5, 7, 3, 3, 5, 7, 11, 11, 3, 3, 5, 7, 3, 5, 7, 3, 5, 3, 5, 7, 3, 5, 7, 3, 3, 5, 7, 11, 11, 3, 3, 5, 3, 3, 5, 7, 11, 11, 13, 17, 17, 19, 23, 23, 31, 3, 5, 3, 3, 5, 3, 5, 7, 3, 3, 5, 7, 11, 11, 3, 5, 7, 3, 5, 7, 3, 5, 7, 3, 3, 5, 7, 3, 5, 3, 3, 5, 7, 11, 11, 13, 17, 17, 19, 23, 23, 31, 3, 5, 3, 3, 5, 3, 5, 7, 13, 11, 13, 19, 3, 5, 7, 3, 5, 7, 29, 11, 3, 3, 5, 3, 5, 7, 3, 5, 7, 19, 3, 5, 7, 3, 5, 7, 3, 5, 3, 5, 7, 3, 5, 7, 19, 3, 5, 3, 5, 7, 13, 11, 13, 19, 17, 19, 3, 3, 5, 7, 11, 11, 3, 3, 5, 7, 3, 5, 3, 5, 7, 3, 5, 7, 19, 3, 5, 3, 3, 5, 3, 5, 7, 13, 11, 13, 19, 17, 19, 31, 3, 5, 3, 5, 7, 13, 3, 5, 3, 5, 7, 3, 5, 7, 19, 11, 13, 3, 3, 5, 7, 11, 11, 13, 17, 17, 19, 3, 5, 7, 3, 5, 7, 47, 11, 3, 5, 7, 3, 5, 7, 3, 3, 5, 7, 3, 5, 7, 17, 11, 3, 5, 7, 3, 5, 7]

theorem table_ok : checkFrom 3 table = true := by decide +kernel

theorem table_len : table.length = 298 := by decide +kernel

end A240708Step

theorem OMA.solution : OMA.R_oeis_a240708_R1.H1 := by
  intro n h300 h3
  obtain ⟨p, hg⟩ := A240708Step.checkFrom_spec _ 3 A240708Step.table_ok n h3
    (by rw [A240708Step.table_len]; omega)
  simp only [A240708Step.good, Bool.and_eq_true, decide_eq_true_eq] at hg
  obtain ⟨⟨hle, h1⟩, h2⟩ := hg
  exact ⟨p, 2 * n - p, A240708Step.isAB_spec _ h1, A240708Step.isAB_spec _ h2, by omega⟩
