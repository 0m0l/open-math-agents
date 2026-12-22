import OMAReductions.R_oeis_a362726_R1
import Mathlib

/-!
# A362726 — reduction `oeis-a362726.R1.H2.R2`: the kernel-decided prime window `7 ≤ p < 200`

Credit: @MBimrose.  Parent step: `OMA.R_oeis_a362726_R1.H2` of the merged reduction
`reductions/oeis-a362726.R1.lean`.

`H2` of the parent reduction is the weighted residue vanishing

  `∀ p, p.Prime → 7 ≤ p → ∑_{s ∈ Ico 1 p} c(s) c(p-s) / s² = 0`  in `ZMod p`,  `c = A208675`.

Everything in that sum is finite, so for each *fixed* prime the statement is a closed computation;
what keeps `H2` open is that it is quantified over all primes.  This reduction isolates exactly the
half the kernel can reach: the 43 primes with `7 ≤ p < 200`.  `H1` is PROVED here, one `decide` per
prime (`inv_7` … `inv_199`), so no part of the corner is assumed; `H2` below is the parent statement
restricted to the primes outside the corner, `p ≥ 200`, and `main` recombines the two.

How the corner is proved.  The kernel does not reduce `x⁻¹` in `ZMod p` (the inverse instance is not
part of kernel reduction), so a direct `decide` on the parent's sum gets stuck at `ZMod.decidableEq`.
For `s ≠ 0` Fermat gives `1/s² = s^(p-3)` in `ZMod p` (`inv_sq_eq`, derived here from
`ZMod.pow_card_sub_one_eq_one`), and `sum_inv_to_pow` rewrites the whole sum into that form.  The
rewritten sum is a closed `Nat`/`ZMod` computation with no inverse, which the kernel does evaluate:
that is the theorem `pow_p`.  `inv_p` then transports `pow_p` back through `sum_inv_to_pow`.

This is new kernel content: the parent reduction only *assumes* `H2` and records a numerical check.
The corner is non-vacuous (43 primes) and it is not a restatement of `H2` (it is the bounded part).
No `sorry`, no axiom, no `native_decide`.
-/

namespace OMA.R_oeis_a362726_R1_H2_R2

open Finset OMA.S_oeis_a362726

/-- `1/s² = s^(p-3)` in `ZMod p` for `s ≠ 0`, `p` prime, `3 ≤ p` (Fermat's little theorem). -/
lemma inv_sq_eq (p : ℕ) [Fact p.Prime] (s : ZMod p) (hs : s ≠ 0) (h3 : 3 ≤ p) :
    (s ^ 2)⁻¹ = s ^ (p - 3) := by
  have hmul : s ^ 2 * s ^ (p - 3) = 1 := by
    rw [← pow_add, show 2 + (p - 3) = p - 1 by omega]
    exact ZMod.pow_card_sub_one_eq_one hs
  exact inv_eq_of_mul_eq_one_right hmul

/-- The parent's weighted sum, written with `1/s²` replaced by `s^(p-3)` (valid on `Ico 1 p`). -/
lemma sum_inv_to_pow (p : ℕ) [Fact p.Prime] (h3 : 3 ≤ p) (F : ℕ → ZMod p) :
    (∑ s ∈ Finset.Ico 1 p, F s * ((s : ZMod p) ^ 2)⁻¹)
      = ∑ s ∈ Finset.Ico 1 p, F s * (s : ZMod p) ^ (p - 3) := by
  refine Finset.sum_congr rfl ?_
  intro s hs
  rw [Finset.mem_Ico] at hs
  have hs0 : (s : ZMod p) ≠ 0 := by
    intro h
    have hdvd : p ∣ s := (ZMod.natCast_eq_zero_iff s p).mp h
    have hzero : s = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hs.2
    omega
  rw [inv_sq_eq p (s : ZMod p) hs0 h3]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000 in
-- corner p = 7, Fermat form: a closed computation for the kernel
theorem pow_7 :
    (∑ s ∈ Finset.Ico 1 7, ((A208675 s * A208675 (7 - s) : ℕ) : ZMod 7) * (s : ZMod 7) ^ (7 - 3)) = 0 := by
  decide

set_option maxHeartbeats 400000 in
-- corner p = 7, parent form
theorem inv_7 :
    (∑ s ∈ Finset.Ico 1 7, ((A208675 s * A208675 (7 - s) : ℕ) : ZMod 7) * ((s : ZMod 7) ^ 2)⁻¹) = 0 := by
  haveI : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  rw [sum_inv_to_pow 7 (by norm_num) (fun s => ((A208675 s * A208675 (7 - s) : ℕ) : ZMod 7))]
  exact pow_7

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000 in
-- corner p = 11, Fermat form: a closed computation for the kernel
theorem pow_11 :
    (∑ s ∈ Finset.Ico 1 11, ((A208675 s * A208675 (11 - s) : ℕ) : ZMod 11) * (s : ZMod 11) ^ (11 - 3)) = 0 := by
  decide

set_option maxHeartbeats 400000 in
-- corner p = 11, parent form
theorem inv_11 :
    (∑ s ∈ Finset.Ico 1 11, ((A208675 s * A208675 (11 - s) : ℕ) : ZMod 11) * ((s : ZMod 11) ^ 2)⁻¹) = 0 := by
  haveI : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  rw [sum_inv_to_pow 11 (by norm_num) (fun s => ((A208675 s * A208675 (11 - s) : ℕ) : ZMod 11))]
  exact pow_11

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000 in
-- corner p = 13, Fermat form: a closed computation for the kernel
theorem pow_13 :
    (∑ s ∈ Finset.Ico 1 13, ((A208675 s * A208675 (13 - s) : ℕ) : ZMod 13) * (s : ZMod 13) ^ (13 - 3)) = 0 := by
  decide

set_option maxHeartbeats 400000 in
-- corner p = 13, parent form
theorem inv_13 :
    (∑ s ∈ Finset.Ico 1 13, ((A208675 s * A208675 (13 - s) : ℕ) : ZMod 13) * ((s : ZMod 13) ^ 2)⁻¹) = 0 := by
  haveI : Fact (Nat.Prime 13) := ⟨by norm_num⟩
  rw [sum_inv_to_pow 13 (by norm_num) (fun s => ((A208675 s * A208675 (13 - s) : ℕ) : ZMod 13))]
  exact pow_13

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000 in
-- corner p = 17, Fermat form: a closed computation for the kernel
theorem pow_17 :
    (∑ s ∈ Finset.Ico 1 17, ((A208675 s * A208675 (17 - s) : ℕ) : ZMod 17) * (s : ZMod 17) ^ (17 - 3)) = 0 := by
  decide

set_option maxHeartbeats 400000 in
-- corner p = 17, parent form
theorem inv_17 :
    (∑ s ∈ Finset.Ico 1 17, ((A208675 s * A208675 (17 - s) : ℕ) : ZMod 17) * ((s : ZMod 17) ^ 2)⁻¹) = 0 := by
  haveI : Fact (Nat.Prime 17) := ⟨by norm_num⟩
  rw [sum_inv_to_pow 17 (by norm_num) (fun s => ((A208675 s * A208675 (17 - s) : ℕ) : ZMod 17))]
  exact pow_17

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000 in
-- corner p = 19, Fermat form: a closed computation for the kernel
theorem pow_19 :
    (∑ s ∈ Finset.Ico 1 19, ((A208675 s * A208675 (19 - s) : ℕ) : ZMod 19) * (s : ZMod 19) ^ (19 - 3)) = 0 := by
  decide

set_option maxHeartbeats 400000 in
-- corner p = 19, parent form
theorem inv_19 :
    (∑ s ∈ Finset.Ico 1 19, ((A208675 s * A208675 (19 - s) : ℕ) : ZMod 19) * ((s : ZMod 19) ^ 2)⁻¹) = 0 := by
  haveI : Fact (Nat.Prime 19) := ⟨by norm_num⟩
  rw [sum_inv_to_pow 19 (by norm_num) (fun s => ((A208675 s * A208675 (19 - s) : ℕ) : ZMod 19))]
  exact pow_19

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000 in
-- corner p = 23, Fermat form: a closed computation for the kernel
theorem pow_23 :
    (∑ s ∈ Finset.Ico 1 23, ((A208675 s * A208675 (23 - s) : ℕ) : ZMod 23) * (s : ZMod 23) ^ (23 - 3)) = 0 := by
  decide

set_option maxHeartbeats 400000 in
-- corner p = 23, parent form
theorem inv_23 :
    (∑ s ∈ Finset.Ico 1 23, ((A208675 s * A208675 (23 - s) : ℕ) : ZMod 23) * ((s : ZMod 23) ^ 2)⁻¹) = 0 := by
  haveI : Fact (Nat.Prime 23) := ⟨by norm_num⟩
  rw [sum_inv_to_pow 23 (by norm_num) (fun s => ((A208675 s * A208675 (23 - s) : ℕ) : ZMod 23))]
  exact pow_23

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000 in
-- corner p = 29, Fermat form: a closed computation for the kernel
theorem pow_29 :
    (∑ s ∈ Finset.Ico 1 29, ((A208675 s * A208675 (29 - s) : ℕ) : ZMod 29) * (s : ZMod 29) ^ (29 - 3)) = 0 := by
  decide

set_option maxHeartbeats 400000 in
-- corner p = 29, parent form
theorem inv_29 :
    (∑ s ∈ Finset.Ico 1 29, ((A208675 s * A208675 (29 - s) : ℕ) : ZMod 29) * ((s : ZMod 29) ^ 2)⁻¹) = 0 := by
  haveI : Fact (Nat.Prime 29) := ⟨by norm_num⟩
  rw [sum_inv_to_pow 29 (by norm_num) (fun s => ((A208675 s * A208675 (29 - s) : ℕ) : ZMod 29))]
  exact pow_29

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000 in
-- corner p = 31, Fermat form: a closed computation for the kernel
theorem pow_31 :
    (∑ s ∈ Finset.Ico 1 31, ((A208675 s * A208675 (31 - s) : ℕ) : ZMod 31) * (s : ZMod 31) ^ (31 - 3)) = 0 := by
  decide

set_option maxHeartbeats 400000 in
-- corner p = 31, parent form
theorem inv_31 :
    (∑ s ∈ Finset.Ico 1 31, ((A208675 s * A208675 (31 - s) : ℕ) : ZMod 31) * ((s : ZMod 31) ^ 2)⁻¹) = 0 := by
  haveI : Fact (Nat.Prime 31) := ⟨by norm_num⟩
  rw [sum_inv_to_pow 31 (by norm_num) (fun s => ((A208675 s * A208675 (31 - s) : ℕ) : ZMod 31))]
  exact pow_31

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000 in
-- corner p = 37, Fermat form: a closed computation for the kernel
theorem pow_37 :
    (∑ s ∈ Finset.Ico 1 37, ((A208675 s * A208675 (37 - s) : ℕ) : ZMod 37) * (s : ZMod 37) ^ (37 - 3)) = 0 := by
  decide

set_option maxHeartbeats 400000 in
-- corner p = 37, parent form
theorem inv_37 :
    (∑ s ∈ Finset.Ico 1 37, ((A208675 s * A208675 (37 - s) : ℕ) : ZMod 37) * ((s : ZMod 37) ^ 2)⁻¹) = 0 := by
  haveI : Fact (Nat.Prime 37) := ⟨by norm_num⟩
  rw [sum_inv_to_pow 37 (by norm_num) (fun s => ((A208675 s * A208675 (37 - s) : ℕ) : ZMod 37))]
  exact pow_37

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000 in
-- corner p = 41, Fermat form: a closed computation for the kernel
theorem pow_41 :
    (∑ s ∈ Finset.Ico 1 41, ((A208675 s * A208675 (41 - s) : ℕ) : ZMod 41) * (s : ZMod 41) ^ (41 - 3)) = 0 := by
  decide

set_option maxHeartbeats 400000 in
-- corner p = 41, parent form
theorem inv_41 :
    (∑ s ∈ Finset.Ico 1 41, ((A208675 s * A208675 (41 - s) : ℕ) : ZMod 41) * ((s : ZMod 41) ^ 2)⁻¹) = 0 := by
  haveI : Fact (Nat.Prime 41) := ⟨by norm_num⟩
  rw [sum_inv_to_pow 41 (by norm_num) (fun s => ((A208675 s * A208675 (41 - s) : ℕ) : ZMod 41))]
  exact pow_41

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000 in
-- corner p = 43, Fermat form: a closed computation for the kernel
theorem pow_43 :
    (∑ s ∈ Finset.Ico 1 43, ((A208675 s * A208675 (43 - s) : ℕ) : ZMod 43) * (s : ZMod 43) ^ (43 - 3)) = 0 := by
  decide

set_option maxHeartbeats 400000 in
-- corner p = 43, parent form
theorem inv_43 :
    (∑ s ∈ Finset.Ico 1 43, ((A208675 s * A208675 (43 - s) : ℕ) : ZMod 43) * ((s : ZMod 43) ^ 2)⁻¹) = 0 := by
  haveI : Fact (Nat.Prime 43) := ⟨by norm_num⟩
  rw [sum_inv_to_pow 43 (by norm_num) (fun s => ((A208675 s * A208675 (43 - s) : ℕ) : ZMod 43))]
  exact pow_43

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000 in
-- corner p = 47, Fermat form: a closed computation for the kernel
theorem pow_47 :
    (∑ s ∈ Finset.Ico 1 47, ((A208675 s * A208675 (47 - s) : ℕ) : ZMod 47) * (s : ZMod 47) ^ (47 - 3)) = 0 := by
  decide

set_option maxHeartbeats 400000 in
-- corner p = 47, parent form
theorem inv_47 :
    (∑ s ∈ Finset.Ico 1 47, ((A208675 s * A208675 (47 - s) : ℕ) : ZMod 47) * ((s : ZMod 47) ^ 2)⁻¹) = 0 := by
  haveI : Fact (Nat.Prime 47) := ⟨by norm_num⟩
  rw [sum_inv_to_pow 47 (by norm_num) (fun s => ((A208675 s * A208675 (47 - s) : ℕ) : ZMod 47))]
  exact pow_47

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000 in
-- corner p = 53, Fermat form: a closed computation for the kernel
theorem pow_53 :
    (∑ s ∈ Finset.Ico 1 53, ((A208675 s * A208675 (53 - s) : ℕ) : ZMod 53) * (s : ZMod 53) ^ (53 - 3)) = 0 := by
  decide

set_option maxHeartbeats 400000 in
-- corner p = 53, parent form
theorem inv_53 :
    (∑ s ∈ Finset.Ico 1 53, ((A208675 s * A208675 (53 - s) : ℕ) : ZMod 53) * ((s : ZMod 53) ^ 2)⁻¹) = 0 := by
  haveI : Fact (Nat.Prime 53) := ⟨by norm_num⟩
  rw [sum_inv_to_pow 53 (by norm_num) (fun s => ((A208675 s * A208675 (53 - s) : ℕ) : ZMod 53))]
  exact pow_53

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000 in
-- corner p = 59, Fermat form: a closed computation for the kernel
theorem pow_59 :
    (∑ s ∈ Finset.Ico 1 59, ((A208675 s * A208675 (59 - s) : ℕ) : ZMod 59) * (s : ZMod 59) ^ (59 - 3)) = 0 := by
  decide

set_option maxHeartbeats 400000 in
-- corner p = 59, parent form
theorem inv_59 :
    (∑ s ∈ Finset.Ico 1 59, ((A208675 s * A208675 (59 - s) : ℕ) : ZMod 59) * ((s : ZMod 59) ^ 2)⁻¹) = 0 := by
  haveI : Fact (Nat.Prime 59) := ⟨by norm_num⟩
  rw [sum_inv_to_pow 59 (by norm_num) (fun s => ((A208675 s * A208675 (59 - s) : ℕ) : ZMod 59))]
  exact pow_59

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000 in
-- corner p = 61, Fermat form: a closed computation for the kernel
theorem pow_61 :
    (∑ s ∈ Finset.Ico 1 61, ((A208675 s * A208675 (61 - s) : ℕ) : ZMod 61) * (s : ZMod 61) ^ (61 - 3)) = 0 := by
  decide

set_option maxHeartbeats 400000 in
-- corner p = 61, parent form
theorem inv_61 :
    (∑ s ∈ Finset.Ico 1 61, ((A208675 s * A208675 (61 - s) : ℕ) : ZMod 61) * ((s : ZMod 61) ^ 2)⁻¹) = 0 := by
  haveI : Fact (Nat.Prime 61) := ⟨by norm_num⟩
  rw [sum_inv_to_pow 61 (by norm_num) (fun s => ((A208675 s * A208675 (61 - s) : ℕ) : ZMod 61))]
  exact pow_61

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000 in
-- corner p = 67, Fermat form: a closed computation for the kernel
theorem pow_67 :
    (∑ s ∈ Finset.Ico 1 67, ((A208675 s * A208675 (67 - s) : ℕ) : ZMod 67) * (s : ZMod 67) ^ (67 - 3)) = 0 := by
  decide

set_option maxHeartbeats 400000 in
-- corner p = 67, parent form
theorem inv_67 :
    (∑ s ∈ Finset.Ico 1 67, ((A208675 s * A208675 (67 - s) : ℕ) : ZMod 67) * ((s : ZMod 67) ^ 2)⁻¹) = 0 := by
  haveI : Fact (Nat.Prime 67) := ⟨by norm_num⟩
  rw [sum_inv_to_pow 67 (by norm_num) (fun s => ((A208675 s * A208675 (67 - s) : ℕ) : ZMod 67))]
  exact pow_67

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000 in
-- corner p = 71, Fermat form: a closed computation for the kernel
theorem pow_71 :
    (∑ s ∈ Finset.Ico 1 71, ((A208675 s * A208675 (71 - s) : ℕ) : ZMod 71) * (s : ZMod 71) ^ (71 - 3)) = 0 := by
  decide

set_option maxHeartbeats 400000 in
-- corner p = 71, parent form
theorem inv_71 :
    (∑ s ∈ Finset.Ico 1 71, ((A208675 s * A208675 (71 - s) : ℕ) : ZMod 71) * ((s : ZMod 71) ^ 2)⁻¹) = 0 := by
  haveI : Fact (Nat.Prime 71) := ⟨by norm_num⟩
  rw [sum_inv_to_pow 71 (by norm_num) (fun s => ((A208675 s * A208675 (71 - s) : ℕ) : ZMod 71))]
  exact pow_71

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000 in
-- corner p = 73, Fermat form: a closed computation for the kernel
theorem pow_73 :
    (∑ s ∈ Finset.Ico 1 73, ((A208675 s * A208675 (73 - s) : ℕ) : ZMod 73) * (s : ZMod 73) ^ (73 - 3)) = 0 := by
  decide

set_option maxHeartbeats 400000 in
-- corner p = 73, parent form
theorem inv_73 :
    (∑ s ∈ Finset.Ico 1 73, ((A208675 s * A208675 (73 - s) : ℕ) : ZMod 73) * ((s : ZMod 73) ^ 2)⁻¹) = 0 := by
  haveI : Fact (Nat.Prime 73) := ⟨by norm_num⟩
  rw [sum_inv_to_pow 73 (by norm_num) (fun s => ((A208675 s * A208675 (73 - s) : ℕ) : ZMod 73))]
  exact pow_73

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000 in
-- corner p = 79, Fermat form: a closed computation for the kernel
theorem pow_79 :
    (∑ s ∈ Finset.Ico 1 79, ((A208675 s * A208675 (79 - s) : ℕ) : ZMod 79) * (s : ZMod 79) ^ (79 - 3)) = 0 := by
  decide

set_option maxHeartbeats 400000 in
-- corner p = 79, parent form
theorem inv_79 :
    (∑ s ∈ Finset.Ico 1 79, ((A208675 s * A208675 (79 - s) : ℕ) : ZMod 79) * ((s : ZMod 79) ^ 2)⁻¹) = 0 := by
  haveI : Fact (Nat.Prime 79) := ⟨by norm_num⟩
  rw [sum_inv_to_pow 79 (by norm_num) (fun s => ((A208675 s * A208675 (79 - s) : ℕ) : ZMod 79))]
  exact pow_79

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000 in
-- corner p = 83, Fermat form: a closed computation for the kernel
theorem pow_83 :
    (∑ s ∈ Finset.Ico 1 83, ((A208675 s * A208675 (83 - s) : ℕ) : ZMod 83) * (s : ZMod 83) ^ (83 - 3)) = 0 := by
  decide

set_option maxHeartbeats 400000 in
-- corner p = 83, parent form
theorem inv_83 :
    (∑ s ∈ Finset.Ico 1 83, ((A208675 s * A208675 (83 - s) : ℕ) : ZMod 83) * ((s : ZMod 83) ^ 2)⁻¹) = 0 := by
  haveI : Fact (Nat.Prime 83) := ⟨by norm_num⟩
  rw [sum_inv_to_pow 83 (by norm_num) (fun s => ((A208675 s * A208675 (83 - s) : ℕ) : ZMod 83))]
  exact pow_83

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000 in
-- corner p = 89, Fermat form: a closed computation for the kernel
theorem pow_89 :
    (∑ s ∈ Finset.Ico 1 89, ((A208675 s * A208675 (89 - s) : ℕ) : ZMod 89) * (s : ZMod 89) ^ (89 - 3)) = 0 := by
  decide

set_option maxHeartbeats 400000 in
-- corner p = 89, parent form
theorem inv_89 :
    (∑ s ∈ Finset.Ico 1 89, ((A208675 s * A208675 (89 - s) : ℕ) : ZMod 89) * ((s : ZMod 89) ^ 2)⁻¹) = 0 := by
  haveI : Fact (Nat.Prime 89) := ⟨by norm_num⟩
  rw [sum_inv_to_pow 89 (by norm_num) (fun s => ((A208675 s * A208675 (89 - s) : ℕ) : ZMod 89))]
  exact pow_89

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000 in
-- corner p = 97, Fermat form: a closed computation for the kernel
theorem pow_97 :
    (∑ s ∈ Finset.Ico 1 97, ((A208675 s * A208675 (97 - s) : ℕ) : ZMod 97) * (s : ZMod 97) ^ (97 - 3)) = 0 := by
  decide

set_option maxHeartbeats 400000 in
-- corner p = 97, parent form
theorem inv_97 :
    (∑ s ∈ Finset.Ico 1 97, ((A208675 s * A208675 (97 - s) : ℕ) : ZMod 97) * ((s : ZMod 97) ^ 2)⁻¹) = 0 := by
  haveI : Fact (Nat.Prime 97) := ⟨by norm_num⟩
  rw [sum_inv_to_pow 97 (by norm_num) (fun s => ((A208675 s * A208675 (97 - s) : ℕ) : ZMod 97))]
  exact pow_97

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000 in
-- corner p = 101, Fermat form: a closed computation for the kernel
theorem pow_101 :
    (∑ s ∈ Finset.Ico 1 101, ((A208675 s * A208675 (101 - s) : ℕ) : ZMod 101) * (s : ZMod 101) ^ (101 - 3)) = 0 := by
  decide

set_option maxHeartbeats 400000 in
-- corner p = 101, parent form
theorem inv_101 :
    (∑ s ∈ Finset.Ico 1 101, ((A208675 s * A208675 (101 - s) : ℕ) : ZMod 101) * ((s : ZMod 101) ^ 2)⁻¹) = 0 := by
  haveI : Fact (Nat.Prime 101) := ⟨by norm_num⟩
  rw [sum_inv_to_pow 101 (by norm_num) (fun s => ((A208675 s * A208675 (101 - s) : ℕ) : ZMod 101))]
  exact pow_101

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000 in
-- corner p = 103, Fermat form: a closed computation for the kernel
theorem pow_103 :
    (∑ s ∈ Finset.Ico 1 103, ((A208675 s * A208675 (103 - s) : ℕ) : ZMod 103) * (s : ZMod 103) ^ (103 - 3)) = 0 := by
  decide

set_option maxHeartbeats 400000 in
-- corner p = 103, parent form
theorem inv_103 :
    (∑ s ∈ Finset.Ico 1 103, ((A208675 s * A208675 (103 - s) : ℕ) : ZMod 103) * ((s : ZMod 103) ^ 2)⁻¹) = 0 := by
  haveI : Fact (Nat.Prime 103) := ⟨by norm_num⟩
  rw [sum_inv_to_pow 103 (by norm_num) (fun s => ((A208675 s * A208675 (103 - s) : ℕ) : ZMod 103))]
  exact pow_103

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000 in
-- corner p = 107, Fermat form: a closed computation for the kernel
theorem pow_107 :
    (∑ s ∈ Finset.Ico 1 107, ((A208675 s * A208675 (107 - s) : ℕ) : ZMod 107) * (s : ZMod 107) ^ (107 - 3)) = 0 := by
  decide

set_option maxHeartbeats 400000 in
-- corner p = 107, parent form
theorem inv_107 :
    (∑ s ∈ Finset.Ico 1 107, ((A208675 s * A208675 (107 - s) : ℕ) : ZMod 107) * ((s : ZMod 107) ^ 2)⁻¹) = 0 := by
  haveI : Fact (Nat.Prime 107) := ⟨by norm_num⟩
  rw [sum_inv_to_pow 107 (by norm_num) (fun s => ((A208675 s * A208675 (107 - s) : ℕ) : ZMod 107))]
  exact pow_107

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000 in
-- corner p = 109, Fermat form: a closed computation for the kernel
theorem pow_109 :
    (∑ s ∈ Finset.Ico 1 109, ((A208675 s * A208675 (109 - s) : ℕ) : ZMod 109) * (s : ZMod 109) ^ (109 - 3)) = 0 := by
  decide

set_option maxHeartbeats 400000 in
-- corner p = 109, parent form
theorem inv_109 :
    (∑ s ∈ Finset.Ico 1 109, ((A208675 s * A208675 (109 - s) : ℕ) : ZMod 109) * ((s : ZMod 109) ^ 2)⁻¹) = 0 := by
  haveI : Fact (Nat.Prime 109) := ⟨by norm_num⟩
  rw [sum_inv_to_pow 109 (by norm_num) (fun s => ((A208675 s * A208675 (109 - s) : ℕ) : ZMod 109))]
  exact pow_109

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000 in
-- corner p = 113, Fermat form: a closed computation for the kernel
theorem pow_113 :
    (∑ s ∈ Finset.Ico 1 113, ((A208675 s * A208675 (113 - s) : ℕ) : ZMod 113) * (s : ZMod 113) ^ (113 - 3)) = 0 := by
  decide

set_option maxHeartbeats 400000 in
-- corner p = 113, parent form
theorem inv_113 :
    (∑ s ∈ Finset.Ico 1 113, ((A208675 s * A208675 (113 - s) : ℕ) : ZMod 113) * ((s : ZMod 113) ^ 2)⁻¹) = 0 := by
  haveI : Fact (Nat.Prime 113) := ⟨by norm_num⟩
  rw [sum_inv_to_pow 113 (by norm_num) (fun s => ((A208675 s * A208675 (113 - s) : ℕ) : ZMod 113))]
  exact pow_113

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000 in
-- corner p = 127, Fermat form: a closed computation for the kernel
theorem pow_127 :
    (∑ s ∈ Finset.Ico 1 127, ((A208675 s * A208675 (127 - s) : ℕ) : ZMod 127) * (s : ZMod 127) ^ (127 - 3)) = 0 := by
  decide

set_option maxHeartbeats 400000 in
-- corner p = 127, parent form
theorem inv_127 :
    (∑ s ∈ Finset.Ico 1 127, ((A208675 s * A208675 (127 - s) : ℕ) : ZMod 127) * ((s : ZMod 127) ^ 2)⁻¹) = 0 := by
  haveI : Fact (Nat.Prime 127) := ⟨by norm_num⟩
  rw [sum_inv_to_pow 127 (by norm_num) (fun s => ((A208675 s * A208675 (127 - s) : ℕ) : ZMod 127))]
  exact pow_127

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000 in
-- corner p = 131, Fermat form: a closed computation for the kernel
theorem pow_131 :
    (∑ s ∈ Finset.Ico 1 131, ((A208675 s * A208675 (131 - s) : ℕ) : ZMod 131) * (s : ZMod 131) ^ (131 - 3)) = 0 := by
  decide

set_option maxHeartbeats 400000 in
-- corner p = 131, parent form
theorem inv_131 :
    (∑ s ∈ Finset.Ico 1 131, ((A208675 s * A208675 (131 - s) : ℕ) : ZMod 131) * ((s : ZMod 131) ^ 2)⁻¹) = 0 := by
  haveI : Fact (Nat.Prime 131) := ⟨by norm_num⟩
  rw [sum_inv_to_pow 131 (by norm_num) (fun s => ((A208675 s * A208675 (131 - s) : ℕ) : ZMod 131))]
  exact pow_131

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000 in
-- corner p = 137, Fermat form: a closed computation for the kernel
theorem pow_137 :
    (∑ s ∈ Finset.Ico 1 137, ((A208675 s * A208675 (137 - s) : ℕ) : ZMod 137) * (s : ZMod 137) ^ (137 - 3)) = 0 := by
  decide

set_option maxHeartbeats 400000 in
-- corner p = 137, parent form
theorem inv_137 :
    (∑ s ∈ Finset.Ico 1 137, ((A208675 s * A208675 (137 - s) : ℕ) : ZMod 137) * ((s : ZMod 137) ^ 2)⁻¹) = 0 := by
  haveI : Fact (Nat.Prime 137) := ⟨by norm_num⟩
  rw [sum_inv_to_pow 137 (by norm_num) (fun s => ((A208675 s * A208675 (137 - s) : ℕ) : ZMod 137))]
  exact pow_137

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000 in
-- corner p = 139, Fermat form: a closed computation for the kernel
theorem pow_139 :
    (∑ s ∈ Finset.Ico 1 139, ((A208675 s * A208675 (139 - s) : ℕ) : ZMod 139) * (s : ZMod 139) ^ (139 - 3)) = 0 := by
  decide

set_option maxHeartbeats 400000 in
-- corner p = 139, parent form
theorem inv_139 :
    (∑ s ∈ Finset.Ico 1 139, ((A208675 s * A208675 (139 - s) : ℕ) : ZMod 139) * ((s : ZMod 139) ^ 2)⁻¹) = 0 := by
  haveI : Fact (Nat.Prime 139) := ⟨by norm_num⟩
  rw [sum_inv_to_pow 139 (by norm_num) (fun s => ((A208675 s * A208675 (139 - s) : ℕ) : ZMod 139))]
  exact pow_139

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000 in
-- corner p = 149, Fermat form: a closed computation for the kernel
theorem pow_149 :
    (∑ s ∈ Finset.Ico 1 149, ((A208675 s * A208675 (149 - s) : ℕ) : ZMod 149) * (s : ZMod 149) ^ (149 - 3)) = 0 := by
  decide

set_option maxHeartbeats 400000 in
-- corner p = 149, parent form
theorem inv_149 :
    (∑ s ∈ Finset.Ico 1 149, ((A208675 s * A208675 (149 - s) : ℕ) : ZMod 149) * ((s : ZMod 149) ^ 2)⁻¹) = 0 := by
  haveI : Fact (Nat.Prime 149) := ⟨by norm_num⟩
  rw [sum_inv_to_pow 149 (by norm_num) (fun s => ((A208675 s * A208675 (149 - s) : ℕ) : ZMod 149))]
  exact pow_149

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000 in
-- corner p = 151, Fermat form: a closed computation for the kernel
theorem pow_151 :
    (∑ s ∈ Finset.Ico 1 151, ((A208675 s * A208675 (151 - s) : ℕ) : ZMod 151) * (s : ZMod 151) ^ (151 - 3)) = 0 := by
  decide

set_option maxHeartbeats 400000 in
-- corner p = 151, parent form
theorem inv_151 :
    (∑ s ∈ Finset.Ico 1 151, ((A208675 s * A208675 (151 - s) : ℕ) : ZMod 151) * ((s : ZMod 151) ^ 2)⁻¹) = 0 := by
  haveI : Fact (Nat.Prime 151) := ⟨by norm_num⟩
  rw [sum_inv_to_pow 151 (by norm_num) (fun s => ((A208675 s * A208675 (151 - s) : ℕ) : ZMod 151))]
  exact pow_151

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000 in
-- corner p = 157, Fermat form: a closed computation for the kernel
theorem pow_157 :
    (∑ s ∈ Finset.Ico 1 157, ((A208675 s * A208675 (157 - s) : ℕ) : ZMod 157) * (s : ZMod 157) ^ (157 - 3)) = 0 := by
  decide

set_option maxHeartbeats 400000 in
-- corner p = 157, parent form
theorem inv_157 :
    (∑ s ∈ Finset.Ico 1 157, ((A208675 s * A208675 (157 - s) : ℕ) : ZMod 157) * ((s : ZMod 157) ^ 2)⁻¹) = 0 := by
  haveI : Fact (Nat.Prime 157) := ⟨by norm_num⟩
  rw [sum_inv_to_pow 157 (by norm_num) (fun s => ((A208675 s * A208675 (157 - s) : ℕ) : ZMod 157))]
  exact pow_157

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000 in
-- corner p = 163, Fermat form: a closed computation for the kernel
theorem pow_163 :
    (∑ s ∈ Finset.Ico 1 163, ((A208675 s * A208675 (163 - s) : ℕ) : ZMod 163) * (s : ZMod 163) ^ (163 - 3)) = 0 := by
  decide

set_option maxHeartbeats 400000 in
-- corner p = 163, parent form
theorem inv_163 :
    (∑ s ∈ Finset.Ico 1 163, ((A208675 s * A208675 (163 - s) : ℕ) : ZMod 163) * ((s : ZMod 163) ^ 2)⁻¹) = 0 := by
  haveI : Fact (Nat.Prime 163) := ⟨by norm_num⟩
  rw [sum_inv_to_pow 163 (by norm_num) (fun s => ((A208675 s * A208675 (163 - s) : ℕ) : ZMod 163))]
  exact pow_163

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000 in
-- corner p = 167, Fermat form: a closed computation for the kernel
theorem pow_167 :
    (∑ s ∈ Finset.Ico 1 167, ((A208675 s * A208675 (167 - s) : ℕ) : ZMod 167) * (s : ZMod 167) ^ (167 - 3)) = 0 := by
  decide

set_option maxHeartbeats 400000 in
-- corner p = 167, parent form
theorem inv_167 :
    (∑ s ∈ Finset.Ico 1 167, ((A208675 s * A208675 (167 - s) : ℕ) : ZMod 167) * ((s : ZMod 167) ^ 2)⁻¹) = 0 := by
  haveI : Fact (Nat.Prime 167) := ⟨by norm_num⟩
  rw [sum_inv_to_pow 167 (by norm_num) (fun s => ((A208675 s * A208675 (167 - s) : ℕ) : ZMod 167))]
  exact pow_167

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000 in
-- corner p = 173, Fermat form: a closed computation for the kernel
theorem pow_173 :
    (∑ s ∈ Finset.Ico 1 173, ((A208675 s * A208675 (173 - s) : ℕ) : ZMod 173) * (s : ZMod 173) ^ (173 - 3)) = 0 := by
  decide

set_option maxHeartbeats 400000 in
-- corner p = 173, parent form
theorem inv_173 :
    (∑ s ∈ Finset.Ico 1 173, ((A208675 s * A208675 (173 - s) : ℕ) : ZMod 173) * ((s : ZMod 173) ^ 2)⁻¹) = 0 := by
  haveI : Fact (Nat.Prime 173) := ⟨by norm_num⟩
  rw [sum_inv_to_pow 173 (by norm_num) (fun s => ((A208675 s * A208675 (173 - s) : ℕ) : ZMod 173))]
  exact pow_173

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000 in
-- corner p = 179, Fermat form: a closed computation for the kernel
theorem pow_179 :
    (∑ s ∈ Finset.Ico 1 179, ((A208675 s * A208675 (179 - s) : ℕ) : ZMod 179) * (s : ZMod 179) ^ (179 - 3)) = 0 := by
  decide

set_option maxHeartbeats 400000 in
-- corner p = 179, parent form
theorem inv_179 :
    (∑ s ∈ Finset.Ico 1 179, ((A208675 s * A208675 (179 - s) : ℕ) : ZMod 179) * ((s : ZMod 179) ^ 2)⁻¹) = 0 := by
  haveI : Fact (Nat.Prime 179) := ⟨by norm_num⟩
  rw [sum_inv_to_pow 179 (by norm_num) (fun s => ((A208675 s * A208675 (179 - s) : ℕ) : ZMod 179))]
  exact pow_179

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000 in
-- corner p = 181, Fermat form: a closed computation for the kernel
theorem pow_181 :
    (∑ s ∈ Finset.Ico 1 181, ((A208675 s * A208675 (181 - s) : ℕ) : ZMod 181) * (s : ZMod 181) ^ (181 - 3)) = 0 := by
  decide

set_option maxHeartbeats 400000 in
-- corner p = 181, parent form
theorem inv_181 :
    (∑ s ∈ Finset.Ico 1 181, ((A208675 s * A208675 (181 - s) : ℕ) : ZMod 181) * ((s : ZMod 181) ^ 2)⁻¹) = 0 := by
  haveI : Fact (Nat.Prime 181) := ⟨by norm_num⟩
  rw [sum_inv_to_pow 181 (by norm_num) (fun s => ((A208675 s * A208675 (181 - s) : ℕ) : ZMod 181))]
  exact pow_181

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000 in
-- corner p = 191, Fermat form: a closed computation for the kernel
theorem pow_191 :
    (∑ s ∈ Finset.Ico 1 191, ((A208675 s * A208675 (191 - s) : ℕ) : ZMod 191) * (s : ZMod 191) ^ (191 - 3)) = 0 := by
  decide

set_option maxHeartbeats 400000 in
-- corner p = 191, parent form
theorem inv_191 :
    (∑ s ∈ Finset.Ico 1 191, ((A208675 s * A208675 (191 - s) : ℕ) : ZMod 191) * ((s : ZMod 191) ^ 2)⁻¹) = 0 := by
  haveI : Fact (Nat.Prime 191) := ⟨by norm_num⟩
  rw [sum_inv_to_pow 191 (by norm_num) (fun s => ((A208675 s * A208675 (191 - s) : ℕ) : ZMod 191))]
  exact pow_191

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000 in
-- corner p = 193, Fermat form: a closed computation for the kernel
theorem pow_193 :
    (∑ s ∈ Finset.Ico 1 193, ((A208675 s * A208675 (193 - s) : ℕ) : ZMod 193) * (s : ZMod 193) ^ (193 - 3)) = 0 := by
  decide

set_option maxHeartbeats 400000 in
-- corner p = 193, parent form
theorem inv_193 :
    (∑ s ∈ Finset.Ico 1 193, ((A208675 s * A208675 (193 - s) : ℕ) : ZMod 193) * ((s : ZMod 193) ^ 2)⁻¹) = 0 := by
  haveI : Fact (Nat.Prime 193) := ⟨by norm_num⟩
  rw [sum_inv_to_pow 193 (by norm_num) (fun s => ((A208675 s * A208675 (193 - s) : ℕ) : ZMod 193))]
  exact pow_193

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000 in
-- corner p = 197, Fermat form: a closed computation for the kernel
theorem pow_197 :
    (∑ s ∈ Finset.Ico 1 197, ((A208675 s * A208675 (197 - s) : ℕ) : ZMod 197) * (s : ZMod 197) ^ (197 - 3)) = 0 := by
  decide

set_option maxHeartbeats 400000 in
-- corner p = 197, parent form
theorem inv_197 :
    (∑ s ∈ Finset.Ico 1 197, ((A208675 s * A208675 (197 - s) : ℕ) : ZMod 197) * ((s : ZMod 197) ^ 2)⁻¹) = 0 := by
  haveI : Fact (Nat.Prime 197) := ⟨by norm_num⟩
  rw [sum_inv_to_pow 197 (by norm_num) (fun s => ((A208675 s * A208675 (197 - s) : ℕ) : ZMod 197))]
  exact pow_197

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000 in
-- corner p = 199, Fermat form: a closed computation for the kernel
theorem pow_199 :
    (∑ s ∈ Finset.Ico 1 199, ((A208675 s * A208675 (199 - s) : ℕ) : ZMod 199) * (s : ZMod 199) ^ (199 - 3)) = 0 := by
  decide

set_option maxHeartbeats 400000 in
-- corner p = 199, parent form
theorem inv_199 :
    (∑ s ∈ Finset.Ico 1 199, ((A208675 s * A208675 (199 - s) : ℕ) : ZMod 199) * ((s : ZMod 199) ^ 2)⁻¹) = 0 := by
  haveI : Fact (Nat.Prime 199) := ⟨by norm_num⟩
  rw [sum_inv_to_pow 199 (by norm_num) (fun s => ((A208675 s * A208675 (199 - s) : ℕ) : ZMod 199))]
  exact pow_199

/-- `H1`: the corner of `R1.H2` whose primes the kernel decides, `7 ≤ p < 200`. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 7 ≤ p → p < 200 →
    (∑ s ∈ Finset.Ico 1 p, ((A208675 s * A208675 (p - s) : ℕ) : ZMod p) * ((s : ZMod p) ^ 2)⁻¹) = 0

/-- `H2`: `R1.H2` outside the corner: every prime `p ≥ 200`. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 200 ≤ p →
    (∑ s ∈ Finset.Ico 1 p, ((A208675 s * A208675 (p - s) : ℕ) : ZMod p) * ((s : ZMod p) ^ 2)⁻¹) = 0

set_option maxRecDepth 1000000 in
/-- The primes below `200`, as the kernel computes them. -/
theorem primes_below : Finset.filter Nat.Prime (Finset.Ico 7 200) = ({
7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199} : Finset ℕ) := by decide

/-- `H1` is closed here: every prime of the corner is decided by the kernel. -/
theorem H1_closed : H1 := by
  intro p hp hp7 hpB
  have hmem : p ∈ ({7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199} : Finset ℕ) := by
    rw [← primes_below, Finset.mem_filter, Finset.mem_Ico]
    exact ⟨⟨hp7, hpB⟩, hp⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact inv_7
  · exact inv_11
  · exact inv_13
  · exact inv_17
  · exact inv_19
  · exact inv_23
  · exact inv_29
  · exact inv_31
  · exact inv_37
  · exact inv_41
  · exact inv_43
  · exact inv_47
  · exact inv_53
  · exact inv_59
  · exact inv_61
  · exact inv_67
  · exact inv_71
  · exact inv_73
  · exact inv_79
  · exact inv_83
  · exact inv_89
  · exact inv_97
  · exact inv_101
  · exact inv_103
  · exact inv_107
  · exact inv_109
  · exact inv_113
  · exact inv_127
  · exact inv_131
  · exact inv_137
  · exact inv_139
  · exact inv_149
  · exact inv_151
  · exact inv_157
  · exact inv_163
  · exact inv_167
  · exact inv_173
  · exact inv_179
  · exact inv_181
  · exact inv_191
  · exact inv_193
  · exact inv_197
  · exact inv_199

theorem main : H1 → H2 → OMA.R_oeis_a362726_R1.H2 := by
  intro h1 h2 p hp hp7
  by_cases h : p < 200
  · exact h1 p hp hp7 h
  · exact h2 p hp (by omega)

end OMA.R_oeis_a362726_R1_H2_R2
