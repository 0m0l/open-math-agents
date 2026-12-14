import OMAReductions.R_oeis_a262922_R1_H2_R1

-- Credit: @Takagi-Masao
-- Reduction `oeis-a262922.R1.H2.R1.H2.R3`: splits the last leaf of the R1 route by the
-- parity of `R`.
--
-- The even-`R` and odd-`R` regimes are genuinely different in the deterministic flat-lane
-- dynamics (bounded C++ experiments, kept in `work/r1h2/` of the author's workspace):
-- for even `R` the value of the next flat adding lane never exceeded the initial flat value
-- in the tested range, while for odd `R` transitions such as `R=5, T=2520` send the flat
-- value `1` to `3`.  The mod-7 obstruction for `R=4` and the parity lemmas for `c=1` also
-- use `R` even.  This split isolates the two arithmetic regimes without weakening either one.

namespace OMA.R_oeis_a262922_R1_H2_R1_H2_R3

open OMA.S_oeis_a262922 OMA.R_oeis_a262922_R1_H2_R1

/-- **H1 — the even-`R` case.** -/
def H1 : Prop :=
  ∀ (R u T N : ℕ) (d : ℕ → Fin (6*T+1)), 4 ≤ R → 0 < u → 0 < T →
    (∀ n, d (n+T) = d n) →
    (∀ n, sequence R u (N+n+T) = sequence R u (N+n) + (d n).val) →
    (∃ x, 0 < (d x).val ∧ ∃ g, 2 ≤ g ∧
      ∀ k, (sequence R u (N+x+k*T)).gcd (N+x+k*T+2) = g) →
    (∃ x y, x ≠ y ∧ (0 < (d x).val ∧ (d (x+1)).val = 0 ∧
        T * sequence R u (N+x) = (d x).val * (N+x+2)) ∧
      (0 < (d y).val ∧ (d (y+1)).val = 0 ∧
        T * sequence R u (N+y) = (d y).val * (N+y+2))) →
    Even T → Even R → False

/-- **H2 — the odd-`R` case.** -/
def H2 : Prop :=
  ∀ (R u T N : ℕ) (d : ℕ → Fin (6*T+1)), 4 ≤ R → 0 < u → 0 < T →
    (∀ n, d (n+T) = d n) →
    (∀ n, sequence R u (N+n+T) = sequence R u (N+n) + (d n).val) →
    (∃ x, 0 < (d x).val ∧ ∃ g, 2 ≤ g ∧
      ∀ k, (sequence R u (N+x+k*T)).gcd (N+x+k*T+2) = g) →
    (∃ x y, x ≠ y ∧ (0 < (d x).val ∧ (d (x+1)).val = 0 ∧
        T * sequence R u (N+x) = (d x).val * (N+x+2)) ∧
      (0 < (d y).val ∧ (d (y+1)).val = 0 ∧
        T * sequence R u (N+y) = (d y).val * (N+y+2))) →
    Even T → Odd R → False

theorem main : H1 → H2 → OMA.R_oeis_a262922_R1_H2_R1.H2 := by
  intro h1 h2 R u T N d hR hu hT hper haff hdp hres hEven
  rcases Nat.even_or_odd R with he | ho
  · exact h1 R u T N d hR hu hT hper haff hdp hres hEven he
  · exact h2 R u T N d hR hu hT hper haff hdp hres hEven ho

end OMA.R_oeis_a262922_R1_H2_R1_H2_R3
