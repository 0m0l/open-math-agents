import OMAReductions.R_oeis_a262669_R2_H1_R1_H2_R1_H3_R1

-- A262669, thin strip estimate for oeis-a262669.R2.H1.R1.H2.R1.H3.R1.H3.
-- The arithmetic witnesses in this file are checked by the Lean kernel.

/-! Each interval starts from a separate summatory totient certificate. Counting only odd first coordinates suffices in these intervals. -/

namespace OMA.R_oeis_a262669_R2_H1_R1_H2_R1_H3_R1_H3_R1
open Finset

def H1 : Prop :=
  ∀ n : ℕ, 460000 < n → n ≤ 500000 → n.totient^3 < 24500 * n^2 →
    let s := ∑ i ∈ Icc 1 (n-1), i.totient
    99 * n.totient ≤ 500 * #{p ∈ Icc 1 (n-1) ×ˢ Icc 1 (n-1) |
      p.1.Coprime p.2 ∧ p.1 < p.2 ∧ s ≤ p.1*p.2 ∧ p.1*p.2 < s+n.totient}

def H2 : Prop :=
  ∀ n : ℕ, 500000 < n → n ≤ 550000 → n.totient^3 < 24500 * n^2 →
    let s := ∑ i ∈ Icc 1 (n-1), i.totient
    99 * n.totient ≤ 500 * #{p ∈ Icc 1 (n-1) ×ˢ Icc 1 (n-1) |
      p.1.Coprime p.2 ∧ p.1 < p.2 ∧ s ≤ p.1*p.2 ∧ p.1*p.2 < s+n.totient}

def H3 : Prop :=
  ∀ n : ℕ, 550000 < n → n ≤ 600000 → n.totient^3 < 24500 * n^2 →
    let s := ∑ i ∈ Icc 1 (n-1), i.totient
    99 * n.totient ≤ 500 * #{p ∈ Icc 1 (n-1) ×ˢ Icc 1 (n-1) |
      p.1.Coprime p.2 ∧ p.1 < p.2 ∧ s ≤ p.1*p.2 ∧ p.1*p.2 < s+n.totient}

theorem main : H1 → H2 → H3 → OMA.R_oeis_a262669_R2_H1_R1_H2_R1_H3_R1.H3 := by
  intro h0 h1 h2 n hl hu ht
  by_cases b0 : n ≤ 500000
  · exact h0 n (by omega) b0 ht
  by_cases b1 : n ≤ 550000
  · exact h1 n (by omega) b1 ht
  exact h2 n (by omega) hu ht

end OMA.R_oeis_a262669_R2_H1_R1_H2_R1_H3_R1_H3_R1
