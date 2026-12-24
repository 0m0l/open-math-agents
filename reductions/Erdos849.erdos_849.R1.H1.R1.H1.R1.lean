import OMAReductions.R_Erdos849_erdos_849_R1_H1_R1
import Mathlib

/-!
  Threshold split for H1 of Erdos849.erdos_849.R1.H1.R1 at B = 3.
  For every B ≤ 3, s = {14, 15, 78, 3003} has cardinality 4 > B, and every element contains
  3003 = C(14,6) = C(15,5) = C(78,2) = C(3003,1) in its rowCoefficients, so s is pairwise
  coefficient-sharing. The leftover is every B > 3.
-/

namespace OMA.R_Erdos849_erdos_849_R1_H1_R1_H1_R1

private def rowC (n : ℕ) : Finset ℕ :=
  (Finset.Icc 1 (n / 2)).image n.choose

private def sharesC (m n : ℕ) : Prop :=
  (rowC m ∩ rowC n).Nonempty

private lemma mem_rowC_3003 (n : ℕ) (hn : n ∈ ({14, 15, 78, 3003} : Finset ℕ)) :
    3003 ∈ rowC n := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hn
  rcases hn with rfl | rfl | rfl | rfl
  · exact Finset.mem_image.mpr ⟨6, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by decide⟩
  · exact Finset.mem_image.mpr ⟨5, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by decide⟩
  · exact Finset.mem_image.mpr ⟨2, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by decide⟩
  · exact Finset.mem_image.mpr ⟨1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by simp⟩

def H1 : Prop :=
  ∀ B : ℕ, B ≤ 3 → ∃ s : Finset ℕ, B < s.card ∧ (s : Set ℕ).Pairwise sharesC

def H2 : Prop :=
  ∀ B : ℕ, 3 < B → ∃ s : Finset ℕ, B < s.card ∧ (s : Set ℕ).Pairwise sharesC

theorem H1_holds : H1 := by
  intro B hB
  refine ⟨{14, 15, 78, 3003}, ?_, ?_⟩
  · have hc : ({14, 15, 78, 3003} : Finset ℕ).card = 4 := by decide
    omega
  · intro m hm n hn _
    exact ⟨3003, Finset.mem_inter.mpr ⟨mem_rowC_3003 m hm, mem_rowC_3003 n hn⟩⟩

theorem main : H1 → H2 → OMA.R_Erdos849_erdos_849_R1_H1_R1.H1 := by
  intro h1 h2 B
  rcases Nat.lt_or_ge 3 B with h | h
  · exact h2 B h
  · exact h1 B h

end OMA.R_Erdos849_erdos_849_R1_H1_R1_H1_R1
