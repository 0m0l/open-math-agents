/-
Erdős Problem #677 — Four-Regime Partition on `Erdos677.erdos_677.R1.H4.R1.H2`
Author: Ethan Cheung (@Ethan-prog-netizen)
-/
import OMAReductions.R_Erdos677_erdos_677_R1_H4_R1
import Mathlib

namespace OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R1

def H1 : Prop :=
  ∀ k m n : ℕ, 5 ≤ k → k ≤ 28 → n + k ≤ m → Finset.lcmInterval m k ≠ Finset.lcmInterval n k

def H2 : Prop :=
  ∀ k m n : ℕ, 29 ≤ k → k < 131072 → n + k ≤ m → m < 324 * k →
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k

def H3 : Prop :=
  ∀ k m n : ℕ, 131072 ≤ k → n + k ≤ m → m < 324 * k →
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k

def H4 : Prop :=
  ∀ k m n : ℕ, 29 ≤ k → n + k ≤ m → 324 * k ≤ m →
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos677_erdos_677_R1_H4_R1.H2 := by
  intro h1 h2 h3 h4 m n k hk hmn _hp
  by_cases hk28 : k ≤ 28
  · exact h1 k m n hk hk28 hmn
  · have hk29 : 29 ≤ k := by omega
    by_cases hm : m < 324 * k
    · by_cases hk17 : k < 131072
      · exact h2 k m n hk29 hk17 hmn hm
      · exact h3 k m n (by omega) hmn hm
    · exact h4 k m n hk29 hmn (by omega)

end OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R1
