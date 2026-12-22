import OMAReductions.R_oeis_a057368_R1_H3_R1_H1_R1
import Mathlib

/-!
Finite check. For every `n ≤ 5000` with `n % 8 = 1`, either `n` has a divisor in `[2, 71]` below
itself (so it is not prime), or some `1 ≤ b ≤ n` makes `n² + b²` prime, certified by trial division
(`n² + b² < 7100²`). The range is checked in 21 blocks of 250.
-/

namespace Q25A057368

/-- Trial division by `d, d + 1, …` (fuel `f`). -/
def nd (m : ℕ) : ℕ → ℕ → Bool
  | 0, d => decide (m < d * d)
  | f + 1, d => if m < d * d then true else (m % d != 0) && nd m f (d + 1)

theorem nd_sound (m : ℕ) : ∀ f d, nd m f d = true → ∀ e, d ≤ e → e * e ≤ m → ¬ e ∣ m
  | 0, d, h => by
    intro e hde hem _
    simp only [nd, decide_eq_true_eq] at h
    have : d * d ≤ e * e := Nat.mul_le_mul hde hde
    omega
  | f + 1, d, h => by
    intro e hde hem hdvd
    simp only [nd] at h
    split_ifs at h with hlt
    · have : d * d ≤ e * e := Nat.mul_le_mul hde hde
      omega
    · simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at h
      rcases Nat.eq_or_lt_of_le hde with rfl | hlt'
      · exact h.1 (Nat.mod_eq_zero_of_dvd hdvd)
      · exact nd_sound m f (d + 1) h.2 e hlt' hem hdvd

/-- Trial-division primality test (exact below `7100 ^ 2`). -/
def isP (m : ℕ) : Bool := decide (2 ≤ m) && nd m 7100 2

theorem isP_sound (m : ℕ) (h : isP m = true) : m.Prime := by
  simp only [isP, Bool.and_eq_true, decide_eq_true_eq] at h
  by_contra hc
  have hs := Nat.minFac_sq_le_self (by omega) hc
  have hp := Nat.minFac_prime (show m ≠ 1 by omega)
  exact nd_sound m 7100 2 h.2 m.minFac hp.two_le (by nlinarith) (Nat.minFac_dvd m)

def smallDiv (n : ℕ) : Bool := (List.range' 2 70).any fun d => d < n && n % d == 0

theorem smallDiv_sound (n : ℕ) (hn : n.Prime) : smallDiv n = false := by
  unfold smallDiv
  rw [List.any_eq_false]
  intro d hd
  simp only [List.mem_range'_1] at hd
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, not_and]
  intro hlt hmod
  have := (Nat.prime_def_lt.mp hn).2 d hlt (Nat.dvd_of_mod_eq_zero hmod)
  omega

def good (n : ℕ) : Bool := (List.range' 1 n).any fun b => isP (n ^ 2 + b ^ 2)

theorem good_sound (n : ℕ) (h : good n = true) :
    ∃ b : ℕ, 1 ≤ b ∧ b ≤ n ∧ (n ^ 2 + b ^ 2).Prime := by
  unfold good at h
  obtain ⟨b, hb, hp⟩ := List.any_eq_true.mp h
  simp only [List.mem_range'_1] at hb
  exact ⟨b, by omega, by omega, isP_sound _ hp⟩

def chk (r lo : ℕ) : Bool :=
  (List.range' lo 250).all fun n => n % 8 != r || smallDiv n || good n

theorem main_of (r : ℕ) (hc : ∀ k < 21, chk r (250 * k) = true) : ∀ n : ℕ, n.Prime → n % 8 = r →
    n ≤ 5000 → ∃ b : ℕ, 1 ≤ b ∧ b ≤ n ∧ (n ^ 2 + b ^ 2).Prime := by
  intro n hn hr hle
  have := List.all_eq_true.mp (hc (n / 250) (by omega)) n
    (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, smallDiv_sound n hn] at this
  rcases this with (h | h) | h
  · exact absurd hr h
  · exact absurd h (by simp)
  · exact good_sound n h

set_option maxHeartbeats 0 in
theorem all_blocks : ∀ k < 21, chk 1 (250 * k) = true := by
  have c0 : chk 1 0 = true := by decide +kernel
  have c1 : chk 1 250 = true := by decide +kernel
  have c2 : chk 1 500 = true := by decide +kernel
  have c3 : chk 1 750 = true := by decide +kernel
  have c4 : chk 1 1000 = true := by decide +kernel
  have c5 : chk 1 1250 = true := by decide +kernel
  have c6 : chk 1 1500 = true := by decide +kernel
  have c7 : chk 1 1750 = true := by decide +kernel
  have c8 : chk 1 2000 = true := by decide +kernel
  have c9 : chk 1 2250 = true := by decide +kernel
  have c10 : chk 1 2500 = true := by decide +kernel
  have c11 : chk 1 2750 = true := by decide +kernel
  have c12 : chk 1 3000 = true := by decide +kernel
  have c13 : chk 1 3250 = true := by decide +kernel
  have c14 : chk 1 3500 = true := by decide +kernel
  have c15 : chk 1 3750 = true := by decide +kernel
  have c16 : chk 1 4000 = true := by decide +kernel
  have c17 : chk 1 4250 = true := by decide +kernel
  have c18 : chk 1 4500 = true := by decide +kernel
  have c19 : chk 1 4750 = true := by decide +kernel
  have c20 : chk 1 5000 = true := by decide +kernel
  intro k hk
  interval_cases k
  · exact c0
  · exact c1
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

end Q25A057368

theorem OMA.solution : OMA.R_oeis_a057368_R1_H3_R1_H1_R1.H1 :=
  Q25A057368.main_of 1 Q25A057368.all_blocks
