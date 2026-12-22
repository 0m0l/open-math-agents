import OMAReductions.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R1
import Mathlib

namespace GoldbachBridgeW

open Finset

lemma split_sum (K n : ℕ) :
    ∑ d ∈ (Icc 1 K).filter (fun d => Nat.Coprime d n),
        (ArithmeticFunction.moebius d : ℝ) * Real.log (d : ℝ) / (Nat.totient d : ℝ) =
      ∑ d ∈ (Icc 1 K).filter (fun d => Nat.Coprime d n ∧ Squarefree d ∧
          ArithmeticFunction.cardFactors d % 2 = 0), Real.log (d : ℝ) / (Nat.totient d : ℝ) -
      ∑ d ∈ (Icc 1 K).filter (fun d => Nat.Coprime d n ∧ Squarefree d ∧
          ArithmeticFunction.cardFactors d % 2 = 1), Real.log (d : ℝ) / (Nat.totient d : ℝ) := by
  rw [sum_filter, sum_filter, sum_filter, ← sum_sub_distrib]
  refine sum_congr rfl (fun d _ => ?_)
  by_cases hc : Nat.Coprime d n
  · by_cases hs : Squarefree d
    · rw [ArithmeticFunction.moebius_apply_of_squarefree hs]
      rcases Nat.mod_two_eq_zero_or_one (ArithmeticFunction.cardFactors d) with h | h
      · have he : Even (ArithmeticFunction.cardFactors d) := Nat.even_iff.mpr h
        simp [hc, hs, h, he.neg_one_pow]
      · have ho : Odd (ArithmeticFunction.cardFactors d) := Nat.odd_iff.mpr h
        simp [hc, hs, h, ho.neg_one_pow]
        rw [if_pos hc, if_pos hc]; ring
    · simp [hc, hs, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hs]
  · simp [hc]

lemma drop_one (K : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    ∑ d ∈ (Icc 2 K).filter P, Real.log (d : ℝ) / (Nat.totient d : ℝ) =
      ∑ d ∈ (Icc 1 K).filter P, Real.log (d : ℝ) / (Nat.totient d : ℝ) := by
  apply sum_subset
  · intro x hx
    simp only [mem_filter, mem_Icc] at hx ⊢
    exact ⟨⟨by omega, hx.1.2⟩, hx.2⟩
  · intro x hx hnot
    simp only [mem_filter, mem_Icc, not_and] at hx hnot
    have : x = 1 := by
      by_contra h
      exact hnot ⟨by omega, hx.1.2⟩ hx.2
    subst this
    simp

end GoldbachBridgeW

theorem OMA.solution : OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R1.H1 := by
  intro h n hn hev
  obtain ⟨m, rfl⟩ := hev
  have hm : 25000 < m := by omega
  have key := h m hm
  have e2 : m + m = 2 * m := by ring
  rw [e2, GoldbachBridgeW.split_sum, ← GoldbachBridgeW.drop_one, ← GoldbachBridgeW.drop_one]
  linarith
