import OMAReductions.R_oeis_a262922_R2_H2_R2_H1_R1
import Mathlib

/-!
Reduction oeis-a262922.R2.H2.R2.H1.R1.H3.R1 of step oeis-a262922.R2.H2.R2.H1.R1.H3
Credit: @bigfish170

The flat-run step H3 is split on the same at-most-two dividing-residues
predicate used in `oeis-a262922.R2.H2.R2.H1.R1` (the triple-residue `gcd = 1`
hypothesis of that file's H1).  With the cut:

* H1: the few branch — H3's data plus at most two dividing residues;
* H2: the complementary branch — H3's data plus at least three dividing residues.

The few branch is the arithmetic part already closed by the adjacent-reset /
`four_hit` analysis; the complementary branch is the open multi-division core.
The proof of `main` is only the classical case split; no mathematics of H3 is
hidden here.
-/

namespace OMA.R_oeis_a262922_R2_H2_R2_H1_R1_H3_R1

open OMA.S_oeis_a262922

/-- Flat run with at most two dividing residue classes. -/
def H1 : Prop :=
  ∀ (R u T N : ℕ), 4 ≤ R → 0 < u → 0 < T → R + 3 ≤ T → 2 ^ R ≤ 24576 * T →
    (∀ n ≥ N, sequence R u (n + 2 * T) + sequence R u n = 2 * sequence R u (n + T)) →
    (∃ n ≥ N, sequence R u (n + T) = sequence R u n) →
    (∀ n m : ℕ, N ≤ n → N ≤ m →
      sequence R u n < sequence R u (n + T) ∧
        T * sequence R u n = (sequence R u (n + T) - sequence R u n) * (n + 2) →
      sequence R u m < sequence R u (m + T) ∧
        T * sequence R u m = (sequence R u (m + T) - sequence R u m) * (m + 2) →
      n % T = m % T) →
    (∃ n : ℕ, N + 1 ≤ n ∧ sequence R u (n + T) = sequence R u n ∧
      sequence R u (n - 1 + T) = sequence R u (n - 1)) →
    (∀ n m l : ℕ, N ≤ n → N ≤ m → N ≤ l →
      n % T ≠ m % T → n % T ≠ l % T → m % T ≠ l % T →
      (sequence R u n).gcd (n + 2) = 1 ∨ (sequence R u m).gcd (m + 2) = 1 ∨
        (sequence R u l).gcd (l + 2) = 1) →
    False

/-- Flat run with at least three dividing residue classes. -/
def H2 : Prop :=
  ∀ (R u T N : ℕ), 4 ≤ R → 0 < u → 0 < T → R + 3 ≤ T → 2 ^ R ≤ 24576 * T →
    (∀ n ≥ N, sequence R u (n + 2 * T) + sequence R u n = 2 * sequence R u (n + T)) →
    (∃ n ≥ N, sequence R u (n + T) = sequence R u n) →
    (∀ n m : ℕ, N ≤ n → N ≤ m →
      sequence R u n < sequence R u (n + T) ∧
        T * sequence R u n = (sequence R u (n + T) - sequence R u n) * (n + 2) →
      sequence R u m < sequence R u (m + T) ∧
        T * sequence R u m = (sequence R u (m + T) - sequence R u m) * (m + 2) →
      n % T = m % T) →
    (∃ n : ℕ, N + 1 ≤ n ∧ sequence R u (n + T) = sequence R u n ∧
      sequence R u (n - 1 + T) = sequence R u (n - 1)) →
    (∃ n m l : ℕ, N ≤ n ∧ N ≤ m ∧ N ≤ l ∧
      n % T ≠ m % T ∧ n % T ≠ l % T ∧ m % T ≠ l % T ∧
      (sequence R u n).gcd (n + 2) ≠ 1 ∧ (sequence R u m).gcd (m + 2) ≠ 1 ∧
        (sequence R u l).gcd (l + 2) ≠ 1) →
    False

theorem main : H1 → H2 → OMA.R_oeis_a262922_R2_H2_R2_H1_R1.H3 := by
  intro h1 h2 R u T N hR hu hT hspace hexp htail hflat hsame hcase
  by_cases hthree : ∃ n m l : ℕ, N ≤ n ∧ N ≤ m ∧ N ≤ l ∧
      n % T ≠ m % T ∧ n % T ≠ l % T ∧ m % T ≠ l % T ∧
      (sequence R u n).gcd (n + 2) ≠ 1 ∧ (sequence R u m).gcd (m + 2) ≠ 1 ∧
        (sequence R u l).gcd (l + 2) ≠ 1
  · exact h2 R u T N hR hu hT hspace hexp htail hflat hsame hcase hthree
  · exact h1 R u T N hR hu hT hspace hexp htail hflat hsame hcase
      (fun n m l hn hm hl hnm hnl hml => by
        by_contra hc
        push Not at hc
        exact hthree ⟨n, m, l, hn, hm, hl, hnm, hnl, hml, hc.1, hc.2.1, hc.2.2⟩)

end OMA.R_oeis_a262922_R2_H2_R2_H1_R1_H3_R1
