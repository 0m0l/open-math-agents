import OMAReductions.R_Erdos377_erdos_377_R1
import Mathlib
open Finset Nat

-- READY step Erdos377.erdos_377.R1.H1 | PR 76620 | by LD (claude-code, claude-opus-5-5)

open Filter
open scoped Topology

theorem OMA.solution : OMA.R_Erdos377_erdos_377_R1.H1 := by
  rintro ⟨K, hK⟩
  refine ⟨(K : ℝ) + 1, by positivity, fun n => ?_⟩
  have h := hK n
  dsimp only at h
  have hsum : Erdos377.sumInvPrimesNotDvdCentralBinom n =
      ∑ p ∈ (Finset.Icc 2 n).filter (fun p => p.Prime ∧ ¬ p ∣ n.centralBinom), (1 : ℝ) / p := by
    unfold Erdos377.sumInvPrimesNotDvdCentralBinom
    have e : ∀ p ∈ (Finset.Icc 1 n).filter Nat.Prime,
        (if p ∣ n.centralBinom then (0 : ℝ) else 1 / (p : ℝ)) =
          if ¬ p ∣ n.centralBinom then 1 / (p : ℝ) else 0 := by
      intro p _
      split_ifs <;> simp_all
    rw [sum_congr rfl e, ← sum_filter, filter_filter]
    apply sum_congr _ (fun _ _ => rfl)
    ext p
    simp only [mem_filter, mem_Icc]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      exact ⟨⟨h3.two_le, h2⟩, h3, h4⟩
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      exact ⟨⟨by omega, h2⟩, h3, h4⟩
  rw [hsum]
  set S := (Finset.Icc 2 n).filter (fun p => p.Prime ∧ ¬ p ∣ n.centralBinom) with hS
  have hpr : ∀ p ∈ S, p.Prime := fun p hp => (mem_filter.1 hp).2.1
  have hPpos : 0 < ∏ p ∈ S, p := prod_pos (fun p hp => (hpr p hp).pos)
  have hPR : (0 : ℝ) < ((∏ p ∈ S, p : ℕ) : ℝ) := by exact_mod_cast hPpos
  have hcast : ((∑ p ∈ S, (∏ q ∈ S, q) / p : ℕ) : ℝ) =
      ((∏ q ∈ S, q : ℕ) : ℝ) * ∑ p ∈ S, (1 : ℝ) / p := by
    rw [cast_sum, mul_sum]
    apply sum_congr rfl
    intro p hp
    have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (hpr p hp).ne_zero
    rw [cast_div (dvd_prod_of_mem _ hp) hp0]
    ring
  have hle : ((∑ p ∈ S, (∏ q ∈ S, q) / p : ℕ) : ℝ) ≤ (K : ℝ) * ((∏ q ∈ S, q : ℕ) : ℝ) := by
    exact_mod_cast h
  rw [hcast] at hle
  have hK' : ∑ p ∈ S, (1 : ℝ) / p ≤ K := by
    by_contra hc
    push_neg at hc
    nlinarith
  linarith
