import OMAReductions.R_oeis_a262669_R2_H1_R1_H2_R1

-- A262669, thin strip estimate for oeis-a262669.R2.H1.R1.H2.R1.H4.
-- The arithmetic witnesses in this file are checked by the Lean kernel.

/-! Separate the four cube cutoffs used by the middle-order charts. -/

namespace OMA.R_oeis_a262669_R2_H1_R1_H2_R1_H4_R1
open Finset

def H1 : Prop :=
  ∀ n : ℕ, 750000 < n → n ≤ 1500000 → n.totient^3 < 25500 * n^2 →
    let s := ∑ i ∈ Icc 1 (n-1), i.totient
    99 * n.totient ≤ 500 * #{p ∈ Icc 1 (n-1) ×ˢ Icc 1 (n-1) |
      p.1.Coprime p.2 ∧ p.1 < p.2 ∧ s ≤ p.1*p.2 ∧ p.1*p.2 < s+n.totient}

def H2 : Prop :=
  ∀ n : ℕ, 1500000 < n → n ≤ 2800000 → n.totient^3 < 27500 * n^2 →
    let s := ∑ i ∈ Icc 1 (n-1), i.totient
    99 * n.totient ≤ 500 * #{p ∈ Icc 1 (n-1) ×ˢ Icc 1 (n-1) |
      p.1.Coprime p.2 ∧ p.1 < p.2 ∧ s ≤ p.1*p.2 ∧ p.1*p.2 < s+n.totient}

def H3 : Prop :=
  ∀ n : ℕ, 2800000 < n → n ≤ 4100000 → n.totient^3 < 30000 * n^2 →
    let s := ∑ i ∈ Icc 1 (n-1), i.totient
    99 * n.totient ≤ 500 * #{p ∈ Icc 1 (n-1) ×ˢ Icc 1 (n-1) |
      p.1.Coprime p.2 ∧ p.1 < p.2 ∧ s ≤ p.1*p.2 ∧ p.1*p.2 < s+n.totient}

def H4 : Prop :=
  ∀ n : ℕ, 4100000 < n → n ≤ 5200000 → n.totient^3 < 32000 * n^2 →
    let s := ∑ i ∈ Icc 1 (n-1), i.totient
    99 * n.totient ≤ 500 * #{p ∈ Icc 1 (n-1) ×ˢ Icc 1 (n-1) |
      p.1.Coprime p.2 ∧ p.1 < p.2 ∧ s ≤ p.1*p.2 ∧ p.1*p.2 < s+n.totient}

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a262669_R2_H1_R1_H2_R1.H4 := by
  intro h1 h2 h3 h4 n hl hu ht
  split at ht
  · exact h1 n hl (by omega) ht
  split at ht
  · exact h2 n (by omega) (by omega) ht
  split at ht
  · exact h3 n (by omega) (by omega) ht
  exact h4 n (by omega) hu ht

end OMA.R_oeis_a262669_R2_H1_R1_H2_R1_H4_R1
