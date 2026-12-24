import OMAReductions.R_oeis_a262669_R2_H1_R1

-- A262669, thin strip estimate for oeis-a262669.R2.H1.R1.H2.
-- The arithmetic witnesses in this file are checked by the Lean kernel.

/-! Separate the large- and middle-order chart estimates from the two ranges that need direct odd-row counts. The parent supplies control of the summatory totient. -/

namespace OMA.R_oeis_a262669_R2_H1_R1_H2_R1
open Finset

def H1 : Prop :=
  ∀ n s : ℕ, 8000000 < n → n < 20000000 →
    3037*n^2 ≤ 10000*s → 10000*s ≤ 3041*n^2 →
    99 * n.totient ≤ 500 * #{p ∈ Icc 1 (n-1) ×ˢ Icc 1 (n-1) |
      p.1.Coprime p.2 ∧ p.1 < p.2 ∧ s ≤ p.1*p.2 ∧ p.1*p.2 < s+n.totient}

def H2 : Prop :=
  ∀ n s : ℕ, 160000 < n → n ≤ 8000000 →
    3037*n^2 ≤ 10000*s → 10000*s ≤ 3041*n^2 →
    (if n ≤ 750000 then 24500 else if n ≤ 1500000 then 25500 else if n ≤ 2800000 then 27500 else if n ≤ 4100000 then 30000 else if n ≤ 5200000 then 32000 else 0) * n^2 ≤ n.totient^3 →
    99 * n.totient ≤ 500 * #{p ∈ Icc 1 (n-1) ×ˢ Icc 1 (n-1) |
      p.1.Coprime p.2 ∧ p.1 < p.2 ∧ s ≤ p.1*p.2 ∧ p.1*p.2 < s+n.totient}

def H3 : Prop :=
  ∀ n : ℕ, 160000 < n → n ≤ 750000 → n.totient^3 < 24500 * n^2 →
    let s := ∑ i ∈ Icc 1 (n-1), i.totient
    99 * n.totient ≤ 500 * #{p ∈ Icc 1 (n-1) ×ˢ Icc 1 (n-1) |
      p.1.Coprime p.2 ∧ p.1 < p.2 ∧ s ≤ p.1*p.2 ∧ p.1*p.2 < s+n.totient}

def H4 : Prop :=
  ∀ n : ℕ, 750000 < n → n ≤ 5200000 → n.totient^3 < (if n ≤ 1500000 then 25500 else if n ≤ 2800000 then 27500 else if n ≤ 4100000 then 30000 else 32000) * n^2 →
    let s := ∑ i ∈ Icc 1 (n-1), i.totient
    99 * n.totient ≤ 500 * #{p ∈ Icc 1 (n-1) ×ˢ Icc 1 (n-1) |
      p.1.Coprime p.2 ∧ p.1 < p.2 ∧ s ≤ p.1*p.2 ∧ p.1*p.2 < s+n.totient}

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a262669_R2_H1_R1.H2 := by
  intro high mid low upper n hn hu _
  have h := OMA.R_oeis_a262669_R2_H1_R1.control (by omega : 160000 ≤ n-1)
  rw [show n-1+1 = n by omega] at h
  by_cases hm : n ≤ 8000000
  · by_cases hc : (if n ≤ 750000 then 24500 else if n ≤ 1500000 then 25500 else if n ≤ 2800000 then 27500 else if n ≤ 4100000 then 30000 else if n ≤ 5200000 then 32000 else 0) * n^2 ≤ n.totient^3
    · exact mid n _ hn hm h.1 h.2 hc
    have ht := lt_of_not_ge hc
    by_cases h75 : n ≤ 750000
    · rw [if_pos h75] at ht
      exact low n hn h75 ht
    rw [if_neg h75] at ht
    have h52 : n ≤ 5200000 := by
      by_contra! hgt
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega),
          if_neg (by omega), zero_mul] at ht
      exact Nat.not_lt_zero _ ht
    rw [if_pos h52] at ht
    exact upper n (by omega) h52 ht
  · exact high n _ (by omega) hu h.1 h.2

end OMA.R_oeis_a262669_R2_H1_R1_H2_R1
