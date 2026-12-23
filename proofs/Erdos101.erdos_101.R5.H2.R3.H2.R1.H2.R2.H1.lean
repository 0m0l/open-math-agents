import OMAReductions.R_Erdos101_erdos_101_R5_H2_R3_H2_R1_H2_R2
import Mathlib

-- Step Erdos101.erdos_101.R5.H2.R3.H2.R1.H2.R2.H1
-- Credit: @faddat

/-! Peeling: a bipartite edge set with more than `d (|A| + |B|)` edges contains a nonempty
sub-bipartite pair in which every vertex has degree at least `d`. Remove a vertex of degree
below `d` and induct on `|A| + |B|`. -/

namespace OMA.E101R5Step

open Finset

theorem peel {α : Type*} [DecidableEq α] (E : Finset (α × α)) (d : ℝ) (hd : 0 < d) :
    ∀ n : ℕ, ∀ A B : Finset α, A.card + B.card = n →
      d * ((A.card : ℝ) + B.card) < ∑ x ∈ A, ∑ y ∈ B, (if (x, y) ∈ E then (1 : ℝ) else 0) →
      ∃ A B : Finset α, A.Nonempty ∧ B.Nonempty ∧
        (∀ x ∈ A, d ≤ ((B.filter (fun y => (x, y) ∈ E)).card : ℝ)) ∧
        (∀ y ∈ B, d ≤ ((A.filter (fun x => (x, y) ∈ E)).card : ℝ)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro A B hn hlt
  have degB : ∀ (B : Finset α) x, ((B.filter (fun y => (x, y) ∈ E)).card : ℝ) =
      ∑ y ∈ B, (if (x, y) ∈ E then (1 : ℝ) else 0) := by
    intro B x; rw [Finset.card_filter]; push_cast; rfl
  have degA : ∀ (A : Finset α) y, ((A.filter (fun x => (x, y) ∈ E)).card : ℝ) =
      ∑ x ∈ A, (if (x, y) ∈ E then (1 : ℝ) else 0) := by
    intro A y; rw [Finset.card_filter]; push_cast; rfl
  by_cases hA : ∃ x ∈ A, ((B.filter (fun y => (x, y) ∈ E)).card : ℝ) < d
  · obtain ⟨x, hx, hlow⟩ := hA
    have hc := Finset.card_erase_add_one hx
    have hcR : (A.card : ℝ) = (A.erase x).card + 1 := by exact_mod_cast hc.symm
    refine ih ((A.erase x).card + B.card) (by omega) (A.erase x) B rfl ?_
    rw [← Finset.add_sum_erase A _ hx, hcR] at hlt
    rw [degB] at hlow
    nlinarith
  by_cases hB : ∃ y ∈ B, ((A.filter (fun x => (x, y) ∈ E)).card : ℝ) < d
  · obtain ⟨y, hy, hlow⟩ := hB
    have hc := Finset.card_erase_add_one hy
    have hcR : (B.card : ℝ) = (B.erase y).card + 1 := by exact_mod_cast hc.symm
    refine ih (A.card + (B.erase y).card) (by omega) A (B.erase y) rfl ?_
    have hsplit : ∑ x ∈ A, ∑ y' ∈ B, (if (x, y') ∈ E then (1 : ℝ) else 0) =
        ∑ x ∈ A, (if (x, y) ∈ E then (1 : ℝ) else 0) +
          ∑ x ∈ A, ∑ y' ∈ B.erase y, (if (x, y') ∈ E then (1 : ℝ) else 0) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro x _
      exact (Finset.add_sum_erase B (fun y' => if (x, y') ∈ E then (1 : ℝ) else 0) hy).symm
    rw [hsplit, hcR] at hlt
    rw [degA] at hlow
    nlinarith
  push Not at hA hB
  have hpos : 0 ≤ d * ((A.card : ℝ) + B.card) := by positivity
  refine ⟨A, B, ?_, ?_, hA, hB⟩
  · rw [Finset.nonempty_iff_ne_empty]
    rintro rfl
    simp at hlt
    exact absurd hlt (not_lt.mpr (by positivity))
  · rw [Finset.nonempty_iff_ne_empty]
    rintro rfl
    simp at hlt
    exact absurd hlt (not_lt.mpr (by positivity))

end OMA.E101R5Step

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R5_H2_R3_H2_R1_H2_R2.H1 := by
  unfold OMA.R_Erdos101_erdos_101_R5_H2_R3_H2_R1_H2_R2.H1
  intro V E d hE hd hcard
  classical
  have hsum : ∑ x ∈ V, ∑ y ∈ V, (if (x, y) ∈ E then (1 : ℝ) else 0) = E.card := by
    rw [← Finset.sum_product (f := fun p => if p ∈ E then (1 : ℝ) else 0), Finset.sum_boole,
      Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hE]
  have h := OMA.E101R5Step.peel E d hd _ V V rfl (by rw [hsum]; linarith)
  obtain ⟨A, B, hA, hB, h1, h2⟩ := h
  refine ⟨A, B, hA, hB, ?_, ?_⟩
  · intro x hx
    convert h1 x hx using 4
  · intro y hy
    convert h2 y hy using 4
