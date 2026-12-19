-- Adapted from merged Apache-2.0 proofs/Erdos101.erdos_101.R10.H2.R1.H3.R1.H1.lean
import OMAReductions.R_Erdos101_erdos_101_R10_H2_R1_H3_R1_H1_R1
import Mathlib

namespace OMAProofR10H1R1H2

open Finset
open scoped Classical BigOperators

theorem main : OMA.R_Erdos101_erdos_101_R10_H2_R1_H3_R1_H1_R1.H2 := by
  intro a ha
  refine ⟨a ^ 3 / 2, by positivity, max 2 (Nat.ceil (2 / a) + 1), ?_⟩
  intro α β _ _ U D W hN hD hW
  set n : ℕ := U.card
  have hn2 : 2 ≤ n := (le_max_left _ _).trans hN
  have hn_big : 2 / a < (n : ℝ) := by
    have h1 : Nat.ceil (2 / a) + 1 ≤ n := (le_max_right _ _).trans hN
    have h2 : (Nat.ceil (2 / a) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast h1
    linarith [Nat.le_ceil (2 / a)]
  have han : 2 < a * (n : ℝ) := by
    have := (div_lt_iff₀ ha).mp hn_big
    linarith
  have hdouble :
      ∑ pq ∈ U.offDiag, (D.filter (fun m => pq.1 ∈ W m ∧ pq.2 ∈ W m)).card =
        ∑ m ∈ D, (W m).offDiag.card := by
    have hL :
        ∑ pq ∈ U.offDiag, (D.filter (fun m => pq.1 ∈ W m ∧ pq.2 ∈ W m)).card =
          ∑ pq ∈ U.offDiag, ∑ m ∈ D, if pq.1 ∈ W m ∧ pq.2 ∈ W m then 1 else 0 := by
      refine Finset.sum_congr rfl fun pq _ => ?_
      exact Finset.card_filter _ _
    have hR :
        ∑ m ∈ D, (W m).offDiag.card =
          ∑ m ∈ D, ∑ pq ∈ U.offDiag, if pq.1 ∈ W m ∧ pq.2 ∈ W m then 1 else 0 := by
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [← Finset.card_filter]
      congr 1
      ext ⟨p, q⟩
      simp only [Finset.mem_offDiag, Finset.mem_filter]
      constructor
      · rintro ⟨hp, hq, hne⟩
        exact ⟨⟨(hW m hm).1 hp, (hW m hm).1 hq, hne⟩, hp, hq⟩
      · rintro ⟨⟨_, _, hne⟩, hp, hq⟩
        exact ⟨hp, hq, hne⟩
    rw [hL, hR, Finset.sum_comm]
  have hsum_lb : a ^ 3 / 2 * (n : ℝ) ^ 4 ≤
      ∑ pq ∈ U.offDiag, ((D.filter (fun m => pq.1 ∈ W m ∧ pq.2 ∈ W m)).card : ℝ) := by
    have hcast :
        ∑ pq ∈ U.offDiag, ((D.filter (fun m => pq.1 ∈ W m ∧ pq.2 ∈ W m)).card : ℝ) =
          ∑ m ∈ D, (((W m).offDiag.card : ℕ) : ℝ) := by
      exact_mod_cast hdouble
    rw [hcast]
    have hterm : ∀ m ∈ D, a ^ 2 / 2 * (n : ℝ) ^ 2 ≤ ((W m).offDiag.card : ℝ) := by
      intro m hm
      rw [Finset.offDiag_card]
      have hle : (W m).card ≤ (W m).card * (W m).card := Nat.le_mul_self _
      rw [Nat.cast_sub hle, Nat.cast_mul]
      have hWm : a * (n : ℝ) ≤ ((W m).card : ℝ) := (hW m hm).2
      have hWm_sub : a / 2 * (n : ℝ) ≤ ((W m).card : ℝ) - 1 := by linarith
      have h1 : (a * (n : ℝ)) * (a / 2 * (n : ℝ)) ≤
          ((W m).card : ℝ) * (((W m).card : ℝ) - 1) :=
        mul_le_mul hWm hWm_sub (by positivity) (by linarith)
      nlinarith
    have hsum1 : ∑ _m ∈ D, (a ^ 2 / 2 * (n : ℝ) ^ 2) ≤
        ∑ m ∈ D, (((W m).offDiag.card : ℕ) : ℝ) :=
      Finset.sum_le_sum hterm
    rw [Finset.sum_const, nsmul_eq_mul] at hsum1
    have hsum2 : (a * (n : ℝ) ^ 2) * (a ^ 2 / 2 * (n : ℝ) ^ 2) ≤
        (D.card : ℝ) * (a ^ 2 / 2 * (n : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_right hD (by positivity)
    nlinarith
  have hoff_ne : U.offDiag.Nonempty := by
    obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp (by omega : 1 < U.card)
    exact ⟨(p, q), Finset.mem_offDiag.mpr ⟨hp, hq, hpq⟩⟩
  have hoff_card : (U.offDiag.card : ℝ) ≤ (n : ℝ) ^ 2 := by
    have h1 : U.offDiag.card ≤ n * n := by
      rw [Finset.offDiag_card]
      exact Nat.sub_le _ _
    have h2 : (U.offDiag.card : ℝ) ≤ (n : ℝ) * (n : ℝ) := by exact_mod_cast h1
    nlinarith
  have hex : ∃ pq ∈ U.offDiag,
      a ^ 3 / 2 * (n : ℝ) ^ 2 ≤ ((D.filter (fun m => pq.1 ∈ W m ∧ pq.2 ∈ W m)).card : ℝ) := by
    by_contra hall
    push Not at hall
    have hlt :
        ∑ pq ∈ U.offDiag, ((D.filter (fun m => pq.1 ∈ W m ∧ pq.2 ∈ W m)).card : ℝ) <
          ∑ _pq ∈ U.offDiag, (a ^ 3 / 2 * (n : ℝ) ^ 2) :=
      Finset.sum_lt_sum_of_nonempty hoff_ne hall
    have hub : ∑ _pq ∈ U.offDiag, (a ^ 3 / 2 * (n : ℝ) ^ 2) ≤
        (n : ℝ) ^ 2 * (a ^ 3 / 2 * (n : ℝ) ^ 2) := by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hoff_card (by positivity)
    nlinarith
  obtain ⟨⟨p, q⟩, hpq_mem, hpq_big⟩ := hex
  obtain ⟨hpU, hqU, hpq⟩ := Finset.mem_offDiag.mp hpq_mem
  exact ⟨p, hpU, q, hqU, hpq, hpq_big⟩

end OMAProofR10H1R1H2

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R10_H2_R1_H3_R1_H1_R1.H2 := OMAProofR10H1R1H2.main
