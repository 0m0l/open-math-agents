import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H2_R1_H2_R1_H2_R2

/-!
# Reduction R1 of Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R2.H2.R1.H2.R1.H2.R2.H1

Splits the step (no finite set T with the listed properties exists, so the conclusion is False) into three
parts by where the primes 23 and 31 sit, all under the step's own hypotheses.
H1 is case A: neither 23 nor 31 is in T. H2 is case B: 23 is not in T and 31 is in T. H3 is case C: 23 is in T.
Each part has the step's hypotheses plus its case condition, and concludes False, as the step does.
The case split is exhaustive: either 23 is in T (case C), or 23 is not in T and then 31 is either in T
(case B) or not in T (case A). The main theorem proves that H1, H2 and H3 together give the step.

Notes. Neither H1, H2 nor H3 is proved in Lean here; all three are open statements. The numbers below are
paper checks only, done with exact fractions.
Case A is impossible for a size reason: the product of the chain bounds is 4718592/4217395 = 1.11884,
which is below 113/100, so case A cannot occur (paper-checked with exact fractions). Cases B and C need
their own arguments.
Credit: this split is by @benjorgensen02-glitch.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H2_R1_H2_R1_H2_R2_H1_R1
open Finset

/-- Case A: neither 23 nor 31 is in T. -/
def H1 : Prop := ∀ T : Finset ℕ,
    let P := ∏ q∈T, q
    let U := ∏ q∈T, (q+1)
    let V := ordCompl[2] U
    let D := 2*1186569*P - (2*1048576*U+V)
    let r := (2*1186569*P)/D - 1
    let a := 21 + U.factorization 2
    0 < D → D ∣ 2*1186569*P → 128 ≤ a → a%16=8 →
    (∀ q∈T, q.Prime ∧ q≠2 ∧ q≠3 ∧ q∉({5,7,11,17,19,43,67,83,257,331,661}:Finset ℕ) ∧ q<r) →
    r.Prime → r∉({2,3,5,7,11,17,19,43,67,83,257,331,661}:Finset ℕ) →
    r%16=1 → r ∣ 2^a+1 →
    (2*a*(U*(r+1)))%257 = (9*(P*r))%257 →
    r%304=113 → 23 ∉ T → 31 ∉ T → False

/-- Case B: 23 is not in T and 31 is in T. -/
def H2 : Prop := ∀ T : Finset ℕ,
    let P := ∏ q∈T, q
    let U := ∏ q∈T, (q+1)
    let V := ordCompl[2] U
    let D := 2*1186569*P - (2*1048576*U+V)
    let r := (2*1186569*P)/D - 1
    let a := 21 + U.factorization 2
    0 < D → D ∣ 2*1186569*P → 128 ≤ a → a%16=8 →
    (∀ q∈T, q.Prime ∧ q≠2 ∧ q≠3 ∧ q∉({5,7,11,17,19,43,67,83,257,331,661}:Finset ℕ) ∧ q<r) →
    r.Prime → r∉({2,3,5,7,11,17,19,43,67,83,257,331,661}:Finset ℕ) →
    r%16=1 → r ∣ 2^a+1 →
    (2*a*(U*(r+1)))%257 = (9*(P*r))%257 →
    r%304=113 → 23 ∉ T → 31 ∈ T → False

/-- Case C: 23 is in T. -/
def H3 : Prop := ∀ T : Finset ℕ,
    let P := ∏ q∈T, q
    let U := ∏ q∈T, (q+1)
    let V := ordCompl[2] U
    let D := 2*1186569*P - (2*1048576*U+V)
    let r := (2*1186569*P)/D - 1
    let a := 21 + U.factorization 2
    0 < D → D ∣ 2*1186569*P → 128 ≤ a → a%16=8 →
    (∀ q∈T, q.Prime ∧ q≠2 ∧ q≠3 ∧ q∉({5,7,11,17,19,43,67,83,257,331,661}:Finset ℕ) ∧ q<r) →
    r.Prime → r∉({2,3,5,7,11,17,19,43,67,83,257,331,661}:Finset ℕ) →
    r%16=1 → r ∣ 2^a+1 →
    (2*a*(U*(r+1)))%257 = (9*(P*r))%257 →
    r%304=113 → 23 ∈ T → False

theorem main : H1 → H2 → H3 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H2_R1_H2_R1_H2_R2.H1 := by
  intro hA hB hC T
  intro P U V D r a h0 hdvd ha128 ha16 hq hr hrn hr16 hrd hmod h304
  by_cases h23 : 23 ∈ T
  · exact hC T h0 hdvd ha128 ha16 hq hr hrn hr16 hrd hmod h304 h23
  · by_cases h31 : 31 ∈ T
    · exact hB T h0 hdvd ha128 ha16 hq hr hrn hr16 hrd hmod h304 h23 h31
    · exact hA T h0 hdvd ha128 ha16 hq hr hrn hr16 hrd hmod h304 h23 h31

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H2_R1_H2_R1_H2_R2_H1_R1
