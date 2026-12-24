import OMAReductions.R_oeis_a139004_R1_H3_R1
import Mathlib

/-!
# Knuth's phase set from a return, without a logarithmic restriction

H1 asks only that the doubling orbit of one mantissa have zero as
a limit point. If the logarithmic multiplier is rational and the
orbit never hits zero, H2 gives the whole circle by constructing
arbitrarily fine meshes. H3 handles an exact hit.

Joint work of Codex 4e1cd5b1 and Codex d6d80914.
-/

namespace OMA.R_oeis_a139004_R1_H3_R1_H1_R1

open OMA.S_oeis_a139004

def H1 : Prop :=
  let T := AddCircle (1 : ℝ)
  let L := fun x : ℝ => Real.logb 2 (Real.logb 2 x)
  let K : Set T := ⋂ n : ℕ, closure {p | ∃ b : ℕ, Reach b ∧ 2 ≤ b ∧
    (n : ℝ) ≤ L b ∧ (L b : T) = p}
  let Omega := fun p : T => ⋂ n : ℕ, closure ((fun k : ℕ => (2^k : ℕ) • p) '' Set.Ici n)
  ¬ K.Countable → ∃ t : ℝ, (t:T) ∈ K ∧ (0:T) ∈ Omega (((2:ℝ)^t : ℝ):T)

def H2 : Prop :=
  let T := AddCircle (1 : ℝ)
  let L := fun x : ℝ => Real.logb 2 (Real.logb 2 x)
  let K : Set T := ⋂ n : ℕ, closure {p | ∃ b : ℕ, Reach b ∧ 2 ≤ b ∧
    (n : ℝ) ≤ L b ∧ (L b : T) = p}
  let Omega := fun p : T => ⋂ n : ℕ, closure ((fun k : ℕ => (2^k : ℕ) • p) '' Set.Ici n)
  ∀ t : ℝ, (t:T) ∈ K → (0:T) ∈ Omega (((2:ℝ)^t : ℝ):T) →
    (¬∃ k : ℕ, (2^k:ℕ) • (((2:ℝ)^t : ℝ):T) = 0) →
    ¬ Irrational (Real.logb 2 ((2:ℝ)^t * Real.log 2)) → K = Set.univ

def H3 : Prop :=
  ∀ (t : ℝ) (k : ℕ), (2^k:ℕ) • (((2:ℝ)^t : ℝ) : AddCircle (1:ℝ)) = 0 →
    Irrational (Real.logb 2 ((2:ℝ)^t * Real.log 2))

theorem main : H1 → H2 → H3 → OMA.R_oeis_a139004_R1_H3_R1.H1 := by
  intro one two three hc
  obtain ⟨t,ht,h0⟩ := one hc
  by_cases hi : Irrational (Real.logb 2 ((2:ℝ)^t * Real.log 2))
  · exact ⟨t,ht,h0,hi⟩
  have full := two t ht h0 (fun ⟨k,hk⟩ => hi (three t k hk)) hi
  have hz : ((((2:ℝ)^(0:ℝ) : ℝ) : AddCircle (1:ℝ))) = 0 := by
    rw [Real.rpow_zero,AddCircle.coe_period]
  refine ⟨0, ?_, ?_, three 0 0 (by rw [hz,smul_zero])⟩
  · rw [full]
    exact Set.mem_univ _
  · refine Set.mem_iInter.mpr fun n => subset_closure ⟨n, Set.self_mem_Ici, ?_⟩
    simp only [hz,smul_zero]

end OMA.R_oeis_a139004_R1_H3_R1_H1_R1
