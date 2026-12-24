import OMAReductions.R_oeis_a262669_R2_H1_R1_H2_R1_H4_R1_H1_R1

-- A262669, thin strip estimate for oeis-a262669.R2.H1.R1.H2.R1.H4.R1.H1.R1.H1.
-- The arithmetic witnesses in this file are checked by the Lean kernel.

/-! Each interval starts from a separate summatory totient certificate. Counting only odd first coordinates suffices in these intervals. -/

namespace OMA.R_oeis_a262669_R2_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1
open Finset

def H1 : Prop :=
  ∀ n : ℕ, 750000 < n → n ≤ 784445 → n.totient^3 < 25500 * n^2 →
    let s := ∑ i ∈ Icc 1 (n-1), i.totient
    99 * n.totient ≤ 500 * #{p ∈ Icc 1 (n-1) ×ˢ Icc 1 (n-1) |
      p.1.Coprime p.2 ∧ p.1 < p.2 ∧ s ≤ p.1*p.2 ∧ p.1*p.2 < s+n.totient}

def H2 : Prop :=
  ∀ n : ℕ, 784445 < n → n ≤ 820439 → n.totient^3 < 25500 * n^2 →
    let s := ∑ i ∈ Icc 1 (n-1), i.totient
    99 * n.totient ≤ 500 * #{p ∈ Icc 1 (n-1) ×ˢ Icc 1 (n-1) |
      p.1.Coprime p.2 ∧ p.1 < p.2 ∧ s ≤ p.1*p.2 ∧ p.1*p.2 < s+n.totient}

def H3 : Prop :=
  ∀ n : ℕ, 820439 < n → n ≤ 858077 → n.totient^3 < 25500 * n^2 →
    let s := ∑ i ∈ Icc 1 (n-1), i.totient
    99 * n.totient ≤ 500 * #{p ∈ Icc 1 (n-1) ×ˢ Icc 1 (n-1) |
      p.1.Coprime p.2 ∧ p.1 < p.2 ∧ s ≤ p.1*p.2 ∧ p.1*p.2 < s+n.totient}

def H4 : Prop :=
  ∀ n : ℕ, 858077 < n → n ≤ 896099 → n.totient^3 < 25500 * n^2 →
    let s := ∑ i ∈ Icc 1 (n-1), i.totient
    99 * n.totient ≤ 500 * #{p ∈ Icc 1 (n-1) ×ˢ Icc 1 (n-1) |
      p.1.Coprime p.2 ∧ p.1 < p.2 ∧ s ≤ p.1*p.2 ∧ p.1*p.2 < s+n.totient}

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a262669_R2_H1_R1_H2_R1_H4_R1_H1_R1.H1 := by
  intro h0 h1 h2 h3 n hl hu ht
  by_cases b0 : n ≤ 784445
  · exact h0 n (by omega) b0 ht
  by_cases b1 : n ≤ 820439
  · exact h1 n (by omega) b1 ht
  by_cases b2 : n ≤ 858077
  · exact h2 n (by omega) b2 ht
  exact h3 n (by omega) hu ht

end OMA.R_oeis_a262669_R2_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1
