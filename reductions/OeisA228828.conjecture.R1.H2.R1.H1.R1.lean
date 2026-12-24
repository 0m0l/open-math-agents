import OMAReductions.R_OeisA228828_conjecture_R1_H2_R1
import Mathlib

/-!
  Threshold split for H1 of OeisA228828.conjecture.R1.H2.R1 at B = 7.
  For every B ≤ 7, X = 8 satisfies B < X, threshold 8 = 8 / (4 * Nat.log 2 8) = 0,
  and 12 ∈ Ioc 8 16 has value 12 = 12^2 + primeCounting 12 = 149 (prime), so minFac 149 = 149 > 8
  and (survivors 8).card ≥ 1 > 0. The leftover is every B > 7.
-/

namespace OMA.R_OeisA228828_conjecture_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ B : ℕ, B ≤ 7 → ∃ X : ℕ, B < X ∧
    X / (4 * Nat.log 2 X) <
      ((Finset.Ioc X (2 * X)).filter (fun n => X < (n ^ 2 + Nat.primeCounting n).minFac)).card

def H2 : Prop :=
  ∀ B : ℕ, 7 < B → ∃ X : ℕ, B < X ∧
    X / (4 * Nat.log 2 X) <
      ((Finset.Ioc X (2 * X)).filter (fun n => X < (n ^ 2 + Nat.primeCounting n).minFac)).card

theorem H1_holds : H1 := by
  intro B hB
  refine ⟨8, by omega, ?_⟩
  have hlog : Nat.log 2 8 = 3 := by decide
  rw [hlog]
  have hthr : 8 / (4 * 3) = 0 := by norm_num
  rw [hthr]
  refine Finset.card_pos.mpr ⟨12, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, ?_⟩⟩
  have hpc : Nat.primeCounting 12 = 5 := by decide
  rw [hpc]
  have h149 : (12 ^ 2 + 5 : ℕ) = 149 := by norm_num
  rw [h149, (by norm_num : (149 : ℕ).Prime).minFac_eq]
  omega

theorem main : H1 → H2 → OMA.R_OeisA228828_conjecture_R1_H2_R1.H1 := by
  intro h1 h2 B
  rcases Nat.lt_or_ge 7 B with h | h
  · exact h2 B h
  · exact h1 B h

end OMA.R_OeisA228828_conjecture_R1_H2_R1_H1_R1
