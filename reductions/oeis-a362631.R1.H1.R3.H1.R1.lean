import OMAReductions.R_oeis_a362631_R1_H1_R3
import Mathlib

/-!
  Threshold split for H1 of oeis-a362631.R1.H1.R3 at B = 3.
  One greedy step from terms 0 = [3, 2, 1] gives a 4 = next [3, 2, 1] = 4 = 2^2,
  which witnesses every B ≤ 3 with i = 4 and e = 2. The leftover is every B > 3.
-/

namespace OMA.R_oeis_a362631_R1_H1_R3_H1_R1

open OMA.S_oeis_a362631

private lemma a_4 : a 4 = 4 := by
  have h4 : a 4 = next [3, 2, 1] := OMA.R_oeis_a362631_R1_H1_R3.head_step 0
  rw [h4]
  unfold next
  dsimp only
  have hpf : ((2 : ℕ).primeFactors.filter fun p => ¬ p ∣ 3) = {2} := by
    rw [(by norm_num : (2 : ℕ).Prime).primeFactors]
    ext p
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · exact fun h => h.1
    · rintro rfl; exact ⟨rfl, by norm_num⟩
  have hne : ((2 : ℕ).primeFactors.filter fun p => ¬ p ∣ 3).Nonempty := by
    rw [hpf]; exact Finset.singleton_nonempty 2
  rw [dif_pos hne]
  have hmax : ((2 : ℕ).primeFactors.filter fun p => ¬ p ∣ 3).max' hne = 2 := by
    simp only [hpf, Finset.max'_singleton]
  rw [hmax]
  apply le_antisymm
  · exact Nat.sInf_le ⟨by omega, by decide, by decide⟩
  · refine le_csInf ⟨4, by omega, by decide, by decide⟩ ?_
    rintro m ⟨hpos, hnot, hdvd⟩
    by_contra hlt
    interval_cases m
    all_goals first | (simp at hnot) | (norm_num at hpos) | (norm_num at hdvd)

def H1 : Prop :=
  ∀ B : ℕ, B ≤ 3 → ∃ i e : ℕ, 0 < i ∧ B < 2 ^ e ∧ a i = 2 ^ e

def H2 : Prop :=
  ∀ B : ℕ, 3 < B → ∃ i e : ℕ, 0 < i ∧ B < 2 ^ e ∧ a i = 2 ^ e

theorem H1_holds : H1 := by
  intro B hB
  refine ⟨4, 2, by omega, by omega, ?_⟩
  rw [a_4]
  norm_num

theorem main : H1 → H2 → OMA.R_oeis_a362631_R1_H1_R3.H1 := by
  intro h1 h2 B
  rcases Nat.lt_or_ge 3 B with h | h
  · exact h2 B h
  · exact h1 B h

end OMA.R_oeis_a362631_R1_H1_R3_H1_R1
