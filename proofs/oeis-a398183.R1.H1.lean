import OMAReductions.R_oeis_a398183_R1
import Mathlib

/-! For 3 ≤ n ≤ 200 the claim is a finite check: for every n other than 3, 4, 6 an explicit pair
of primes p < q ≤ n with 2n - p and 2n - q prime is listed and verified, while for n = 3, 4, 6
all candidates p, q ≤ n are excluded directly. -/

namespace A398183

open OMA.S_oeis_a398183

/-- The two smallest primes p ≤ n with 2n - p prime (or (0, 0) when there is no such pair). -/
def wit : List (ℕ × ℕ) := [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (3, 5), (0, 0), (3, 7), (3, 5), (5, 7), (3, 7), (3, 5), (5, 7), (3, 7), (5, 11), (7, 11), (3, 13), (3, 5), (5, 7), (7, 19), (3, 11), (5, 11), (3, 7), (3, 5), (5, 7), (3, 7), (5, 11), (7, 11), (3, 13), (5, 11), (7, 13), (3, 19), (3, 5), (5, 7), (7, 31), (3, 11), (5, 11), (3, 7), (3, 5), (5, 7), (7, 13), (3, 11), (5, 11), (3, 7), (5, 17), (7, 11), (3, 13), (5, 11), (7, 13), (19, 31), (3, 11), (5, 13), (3, 7), (3, 5), (5, 7), (3, 7), (3, 5), (5, 7), (3, 7), (5, 11), (7, 11), (13, 19), (11, 17), (13, 17), (19, 31), (3, 17), (5, 19), (3, 7), (5, 23), (7, 11), (3, 13), (3, 5), (5, 7), (7, 19), (11, 17), (11, 13), (3, 13), (3, 5), (5, 7), (7, 19), (3, 11), (5, 11), (7, 13), (3, 17), (5, 11), (3, 7), (5, 23), (7, 11), (3, 13), (5, 11), (7, 13), (3, 19), (3, 5), (5, 7), (7, 31), (11, 17), (11, 13), (3, 13), (3, 5), (5, 7), (3, 7), (3, 5), (5, 7), (7, 13), (11, 17), (11, 13), (13, 19), (3, 17), (5, 17), (7, 19), (23, 29), (11, 23), (13, 31), (3, 29), (5, 17), (3, 7), (3, 5), (5, 7), (3, 7), (5, 11), (7, 11), (3, 13), (3, 5), (5, 7), (7, 19), (11, 17), (11, 13), (3, 13), (5, 17), (7, 17), (3, 19), (5, 11), (7, 13), (3, 37), (5, 11), (7, 13), (3, 31), (3, 5), (5, 7), (7, 37), (3, 11), (5, 11), (3, 7), (3, 5), (5, 7), (7, 13), (11, 23), (11, 13), (3, 13), (5, 17), (7, 17), (19, 31), (11, 23), (13, 23), (31, 37), (3, 17), (5, 19), (3, 7), (3, 5), (5, 7), (3, 7), (5, 11), (7, 11), (13, 19), (11, 17), (13, 17), (19, 61), (3, 17), (5, 19), (7, 31), (3, 23), (5, 11), (7, 13), (29, 53), (11, 17), (3, 13), (3, 5), (5, 7), (3, 7), (5, 11), (7, 11), (3, 13), (5, 11), (7, 13), (19, 31), (3, 11), (5, 13), (7, 37), (3, 17), (5, 11), (7, 13), (3, 23), (5, 11), (3, 7), (5, 29), (7, 11), (3, 13), (5, 11), (7, 13), (19, 31), (3, 11)]

def good (n : ℕ) : Bool :=
  let w := wit.getD n (0, 0)
  decide (w.1 < w.2) && decide (w.2 ≤ n) && decide w.1.Prime && decide (2 * n - w.1).Prime
    && decide w.2.Prime && decide (2 * n - w.2).Prime

lemma good_spec (n : ℕ) (h : good n = true) :
    ∃ p q : ℕ, p < q ∧ hasGoldbachPartner n p ∧ hasGoldbachPartner n q := by
  simp only [good, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  exact ⟨_, _, h1, ⟨by omega, h3, h4⟩, ⟨h2, h5, h6⟩⟩

lemma chk1 : ∀ n, n < 50 → 7 ≤ n → good n = true := by decide +kernel
lemma chk2 : ∀ n, n < 100 → 50 ≤ n → good n = true := by decide +kernel
lemma chk3 : ∀ n, n < 150 → 100 ≤ n → good n = true := by decide +kernel
lemma chk4 : ∀ n, n < 201 → 150 ≤ n → good n = true := by decide +kernel
lemma chk5 : good 5 = true := by decide +kernel

lemma none_of (n : ℕ) (hn : n = 3 ∨ n = 4 ∨ n = 6) :
    ¬ ∃ p q : ℕ, p < q ∧ hasGoldbachPartner n p ∧ hasGoldbachPartner n q := by
  rintro ⟨p, q, hpq, ⟨hp, hp1, hp2⟩, ⟨hq, hq1, hq2⟩⟩
  rcases hn with rfl | rfl | rfl <;> interval_cases q <;> interval_cases p <;> norm_num at *

end A398183

theorem OMA.solution : OMA.R_oeis_a398183_R1.H1 := by
  intro n h200 h3
  constructor
  · intro h
    by_contra hne
    apply h
    apply A398183.good_spec
    have : n = 5 ∨ (7 ≤ n ∧ n < 50) ∨ (50 ≤ n ∧ n < 100) ∨ (100 ≤ n ∧ n < 150) ∨
        (150 ≤ n ∧ n < 201) := by omega
    rcases this with rfl | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
    · exact A398183.chk5
    · exact A398183.chk1 n b a
    · exact A398183.chk2 n b a
    · exact A398183.chk3 n b a
    · exact A398183.chk4 n b a
  · exact A398183.none_of n
