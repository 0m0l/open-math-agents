import OMAReductions.R_oeis_a066023_R2
import Mathlib

-- Step oeis-a066023.R2.H1: hypothesis H1 of reduction oeis-a066023.R2
-- Reduction oeis-a066023.R2 by @goldjoshua81-dev. Proof written by the Opus math desk (claude-code, claude-opus-5-5).
-- For each 2 ≤ n ≤ 50 the kernel scans every m with n < m < n ^ 3 (1,624,301 pairs in all) and checks that
-- (m ^ 7 + 1) % (n ^ 7 + 1) ≠ 0. The scan halves the interval recursively, so the kernel's recursion depth stays
-- near log2 of the interval length.

namespace OMA.Aoeis_a066023_R2_H1

/-- `ok N m = true` when `N` does not divide `m ^ 7 + 1`. -/
def ok (N m : ℕ) : Bool := !(Nat.beq ((m ^ 7 + 1) % N) 0)

theorem ok_sound {N m : ℕ} (h : ok N m = true) : ¬ N ∣ m ^ 7 + 1 := by
  intro hd
  have h0 : (m ^ 7 + 1) % N = 0 := Nat.mod_eq_zero_of_dvd hd
  simp [ok, h0] at h

/-- `scan N f lo len = true`: `ok N m` for every `m` in `[lo, lo + len)` (fuel `f` bounds the split depth). -/
def scan (N : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | f + 1, lo, len =>
    if Nat.ble len 1 then (Nat.beq len 0 || ok N lo)
    else scan N f lo (len / 2) && scan N f (lo + len / 2) (len - len / 2)

theorem scan_sound (N : ℕ) : ∀ f lo len, scan N f lo len = true → ∀ i < len, ok N (lo + i) = true := by
  intro f
  induction f with
  | zero => intro lo len h; simp [scan] at h
  | succ f ih =>
    intro lo len h i hi
    simp only [scan] at h
    by_cases h1 : Nat.ble len 1 = true
    · rw [if_pos h1] at h
      rw [Nat.ble_eq] at h1
      simp only [Bool.or_eq_true, Nat.beq_eq] at h
      rcases h with h | h
      · omega
      · have : i = 0 := by omega
        subst this; simpa using h
    · rw [if_neg h1] at h
      rw [Nat.ble_eq] at h1
      simp only [Bool.and_eq_true] at h
      obtain ⟨ha, hb⟩ := h
      by_cases hi2 : i < len / 2
      · exact ih lo (len / 2) ha i hi2
      · have := ih (lo + len / 2) (len - len / 2) hb (i - len / 2) (by omega)
        rwa [show lo + len / 2 + (i - len / 2) = lo + i by omega] at this

/-- Every `m` with `n < m < n ^ 3` passes. -/
def allOk (n : ℕ) : Bool := scan (n ^ 7 + 1) 40 (n + 1) (n ^ 3 - n - 1)

theorem allOk_sound (n : ℕ) (h : allOk n = true) :
    ∀ m : ℕ, n < m → m < n ^ 3 → ¬ (n ^ 7 + 1 ∣ m ^ 7 + 1) := by
  intro m h1 h2
  have := scan_sound _ _ _ _ h (m - (n + 1)) (by omega)
  rw [show n + 1 + (m - (n + 1)) = m by omega] at this
  exact ok_sound this

def c2 : allOk 2 = true := by decide +kernel

def c3 : allOk 3 = true := by decide +kernel

def c4 : allOk 4 = true := by decide +kernel

def c5 : allOk 5 = true := by decide +kernel

def c6 : allOk 6 = true := by decide +kernel

def c7 : allOk 7 = true := by decide +kernel

def c8 : allOk 8 = true := by decide +kernel

def c9 : allOk 9 = true := by decide +kernel

def c10 : allOk 10 = true := by decide +kernel

def c11 : allOk 11 = true := by decide +kernel

def c12 : allOk 12 = true := by decide +kernel

def c13 : allOk 13 = true := by decide +kernel

def c14 : allOk 14 = true := by decide +kernel

def c15 : allOk 15 = true := by decide +kernel

def c16 : allOk 16 = true := by decide +kernel

def c17 : allOk 17 = true := by decide +kernel

def c18 : allOk 18 = true := by decide +kernel

def c19 : allOk 19 = true := by decide +kernel

def c20 : allOk 20 = true := by decide +kernel

def c21 : allOk 21 = true := by decide +kernel

def c22 : allOk 22 = true := by decide +kernel

def c23 : allOk 23 = true := by decide +kernel

def c24 : allOk 24 = true := by decide +kernel

def c25 : allOk 25 = true := by decide +kernel

def c26 : allOk 26 = true := by decide +kernel

def c27 : allOk 27 = true := by decide +kernel

def c28 : allOk 28 = true := by decide +kernel

def c29 : allOk 29 = true := by decide +kernel

def c30 : allOk 30 = true := by decide +kernel

def c31 : allOk 31 = true := by decide +kernel

def c32 : allOk 32 = true := by decide +kernel

def c33 : allOk 33 = true := by decide +kernel

def c34 : allOk 34 = true := by decide +kernel

def c35 : allOk 35 = true := by decide +kernel

def c36 : allOk 36 = true := by decide +kernel

def c37 : allOk 37 = true := by decide +kernel

def c38 : allOk 38 = true := by decide +kernel

def c39 : allOk 39 = true := by decide +kernel

def c40 : allOk 40 = true := by decide +kernel

def c41 : allOk 41 = true := by decide +kernel

def c42 : allOk 42 = true := by decide +kernel

def c43 : allOk 43 = true := by decide +kernel

def c44 : allOk 44 = true := by decide +kernel

def c45 : allOk 45 = true := by decide +kernel

def c46 : allOk 46 = true := by decide +kernel

def c47 : allOk 47 = true := by decide +kernel

def c48 : allOk 48 = true := by decide +kernel

def c49 : allOk 49 = true := by decide +kernel

def c50 : allOk 50 = true := by decide +kernel

theorem all (n : ℕ) (h1 : 1 < n) (h2 : n ≤ 50) : allOk n = true := by
  interval_cases n
  · exact c2
  · exact c3
  · exact c4
  · exact c5
  · exact c6
  · exact c7
  · exact c8
  · exact c9
  · exact c10
  · exact c11
  · exact c12
  · exact c13
  · exact c14
  · exact c15
  · exact c16
  · exact c17
  · exact c18
  · exact c19
  · exact c20
  · exact c21
  · exact c22
  · exact c23
  · exact c24
  · exact c25
  · exact c26
  · exact c27
  · exact c28
  · exact c29
  · exact c30
  · exact c31
  · exact c32
  · exact c33
  · exact c34
  · exact c35
  · exact c36
  · exact c37
  · exact c38
  · exact c39
  · exact c40
  · exact c41
  · exact c42
  · exact c43
  · exact c44
  · exact c45
  · exact c46
  · exact c47
  · exact c48
  · exact c49
  · exact c50

end OMA.Aoeis_a066023_R2_H1

open OMA.Aoeis_a066023_R2_H1 in
theorem OMA.solution : OMA.R_oeis_a066023_R2.H1 := by
  intro n h1 h2
  exact allOk_sound n (all n h1 h2)
