import OMAReductions.R_oeis_a109863_R1
import Mathlib

/-!
  Threshold split for H1 of oeis-a109863.R1 at B = 5.
  For every B ≤ 5, X = 5 satisfies B ≤ 5, Nat.sqrt (Nat.sqrt 5) = 1, and both
  5 and 7 belong to S ⊆ Ico 5 10 (tensComplement 5 = 5 and tensComplement 7 = 3 are prime,
  both are single-digit palindromes, and p < p ^ 3). Thus 1 < 2 ≤ S.card.
  The leftover is every B > 5.
-/

namespace OMA.R_oeis_a109863_R1_H1_R1

open OMA.S_oeis_a109863

def H1 : Prop :=
  ∀ B : ℕ, B ≤ 5 → ∃ X ≥ B,
    let S := (Finset.Ico X (2 * X)).filter fun p =>
      (Nat.digits 10 p).reverse = Nat.digits 10 p ∧ (tensComplement p).Prime ∧ p < p.minFac ^ 3
    X.sqrt.sqrt < S.card

def H2 : Prop :=
  ∀ B : ℕ, 5 < B → ∃ X ≥ B,
    let S := (Finset.Ico X (2 * X)).filter fun p =>
      (Nat.digits 10 p).reverse = Nat.digits 10 p ∧ (tensComplement p).Prime ∧ p < p.minFac ^ 3
    X.sqrt.sqrt < S.card

theorem H1_holds : H1 := by
  intro B hB
  refine ⟨5, hB, ?_⟩
  dsimp only
  have hsq5 : Nat.sqrt 5 = 2 := by
    have h1 : 2 ≤ Nat.sqrt 5 := Nat.le_sqrt.mpr (by norm_num)
    have h2 : Nat.sqrt 5 < 3 := Nat.sqrt_lt'.mpr (by norm_num)
    omega
  have hsq2 : Nat.sqrt 2 = 1 := by
    have h1 : 1 ≤ Nat.sqrt 2 := Nat.le_sqrt.mpr (by norm_num)
    have h2 : Nat.sqrt 2 < 2 := Nat.sqrt_lt'.mpr (by norm_num)
    omega
  rw [hsq5, hsq2]
  let T : Finset ℕ := {5, 7}
  have hcard : T.card = 2 := by decide
  have hsub : T ⊆ (Finset.Ico 5 (2 * 5)).filter (fun p =>
      (Nat.digits 10 p).reverse = Nat.digits 10 p ∧ (tensComplement p).Prime ∧ p < p.minFac ^ 3) := by
    intro p hp
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · rw [Finset.mem_filter, Finset.mem_Ico]
      refine ⟨⟨by norm_num, by norm_num⟩, by decide, ?_, ?_⟩
      · have htc : tensComplement 5 = 5 := by decide
        rw [htc]; norm_num
      · rw [(by norm_num : Nat.Prime 5).minFac_eq]; norm_num
    · rw [Finset.mem_filter, Finset.mem_Ico]
      refine ⟨⟨by norm_num, by norm_num⟩, by decide, ?_, ?_⟩
      · have htc : tensComplement 7 = 3 := by decide
        rw [htc]; norm_num
      · rw [(by norm_num : Nat.Prime 7).minFac_eq]; norm_num
  have hle : 2 ≤ ((Finset.Ico 5 (2 * 5)).filter (fun p =>
      (Nat.digits 10 p).reverse = Nat.digits 10 p ∧ (tensComplement p).Prime ∧ p < p.minFac ^ 3)).card :=
    hcard ▸ Finset.card_le_card hsub
  omega

theorem main : H1 → H2 → OMA.R_oeis_a109863_R1.H1 := by
  intro h1 h2 B
  rcases Nat.lt_or_ge 5 B with h | h
  · exact h2 B h
  · exact h1 B h

end OMA.R_oeis_a109863_R1_H1_R1
