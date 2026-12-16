import OMAReductions.R_wpc_mortality_2x2_R1

/-!
# Post's Theorem (`RE` vs. `co-RE`) Decomposition for Reduced `2 × 2` Integer Matrix Mortality

Applying Post's theorem (`ComputablePred.computable_iff_re_compl_re'`) to reduced instances
(containing no nilpotent matrix and at least one rank-1 singular matrix) decouples
decidability of reduced `2 × 2` matrix mortality into:

- `H1` (provable RE half): recursive enumerability of reduced mortal matrix lists (enumerable
  by searching finite nonempty products for the zero matrix);
- `H2` (co-RE open core): recursive enumerability of the complement (immortal reduced lists
  together with non-reduced lists).
-/

namespace OMA.R_wpc_mortality_2x2_R1_H2_R2

open OMA.S_wpc_mortality_2x2

/-- Subgoal 1 (RE half): Recursive enumerability of reduced mortal `2 × 2` integer matrix lists. -/
def H1 : Prop :=
  REPred (fun L : List (ℤ × ℤ × ℤ × ℤ) =>
    (∀ q ∈ L, ¬(q.1 * q.2.2.2 - q.2.1 * q.2.2.1 = 0 ∧ q.1 + q.2.2.2 = 0)) ∧
    (∃ q ∈ L, q.1 * q.2.2.2 - q.2.1 * q.2.2.1 = 0) ∧
    Mortal L)

/-- Subgoal 2 (co-RE half): Recursive enumerability of the complement of reduced mortal lists. -/
def H2 : Prop :=
  REPred (fun L : List (ℤ × ℤ × ℤ × ℤ) =>
    ¬ ((∀ q ∈ L, ¬(q.1 * q.2.2.2 - q.2.1 * q.2.2.1 = 0 ∧ q.1 + q.2.2.2 = 0)) ∧
      (∃ q ∈ L, q.1 * q.2.2.2 - q.2.1 * q.2.2.1 = 0) ∧
      Mortal L))

theorem main : H1 → H2 → OMA.R_wpc_mortality_2x2_R1.H2 := by
  intro hre hcore
  have hcomp : ComputablePred (fun L : List (ℤ × ℤ × ℤ × ℤ) =>
      (∀ q ∈ L, ¬(q.1 * q.2.2.2 - q.2.1 * q.2.2.1 = 0 ∧ q.1 + q.2.2.2 = 0)) ∧
      (∃ q ∈ L, q.1 * q.2.2.2 - q.2.1 * q.2.2.1 = 0) ∧
      Mortal L) :=
    ComputablePred.computable_iff_re_compl_re'.mpr ⟨hre, hcore⟩
  obtain ⟨f, hf, hfeq⟩ := ComputablePred.computable_iff.mp hcomp
  refine ⟨f, hf, fun L hnoNil hsing => ?_⟩
  have hL := congrFun hfeq L
  simp only [eq_iff_iff] at hL
  exact ⟨fun ht => (hL.mpr ht).2.2, fun hm => hL.mp ⟨hnoNil, hsing, hm⟩⟩

end OMA.R_wpc_mortality_2x2_R1_H2_R2
