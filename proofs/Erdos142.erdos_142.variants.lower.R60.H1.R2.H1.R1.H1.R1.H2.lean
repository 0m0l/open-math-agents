import OMAReductions.R_Erdos142_erdos_142_variants_lower_R60_H1_R2_H1_R1_H1_R1
import Mathlib

namespace E142Avg

open Finset

theorem avg (N : ℕ) (hN : 0 < N) (A : Finset (ZMod (4 * N + 1))) :
    ∃ x : ZMod (4 * N + 1), ∃ B : Finset ℕ, B ⊆ Finset.range N ∧
      A.card ≤ 5 * B.card ∧ ∀ b ∈ B, x + (b : ZMod (4 * N + 1)) ∈ A := by
  classical
  haveI : NeZero (4 * N + 1) := ⟨by omega⟩
  by_contra! h
  have key : ∀ x : ZMod (4 * N + 1),
      5 * ((range N).filter (fun b : ℕ => x + (b : ZMod (4 * N + 1)) ∈ A)).card < A.card := by
    intro x
    by_contra hx
    push_neg at hx
    obtain ⟨b, hb, hb'⟩ := h x _ (filter_subset _ _) hx
    exact hb' (mem_filter.mp hb).2
  have sum_eq : ∑ x : ZMod (4 * N + 1),
      ((range N).filter (fun b : ℕ => x + (b : ZMod (4 * N + 1)) ∈ A)).card = N * A.card := by
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    have hb : ∀ b ∈ range N, ∑ x : ZMod (4 * N + 1),
        (if x + (b : ZMod (4 * N + 1)) ∈ A then 1 else 0) = A.card := by
      intro b _
      rw [← Finset.card_filter]
      apply Finset.card_bij (fun x _ => x + (b : ZMod (4 * N + 1)))
      · intro x hx
        exact (mem_filter.mp hx).2
      · intro x _ y _ hxy
        exact add_right_cancel hxy
      · intro y hy
        exact ⟨y - b, by simp [hy], by simp⟩
    rw [Finset.sum_congr rfl hb, Finset.sum_const, card_range, smul_eq_mul]
  have lt : ∑ x : ZMod (4 * N + 1),
      5 * ((range N).filter (fun b : ℕ => x + (b : ZMod (4 * N + 1)) ∈ A)).card
        < ∑ _x : ZMod (4 * N + 1), A.card :=
    Finset.sum_lt_sum_of_nonempty univ_nonempty (fun x _ => key x)
  rw [← Finset.mul_sum, sum_eq, Finset.sum_const, card_univ, ZMod.card, smul_eq_mul] at lt
  nlinarith [Nat.mul_le_mul_right A.card hN]

end E142Avg

open E142Avg in
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R60_H1_R2_H1_R1_H1_R1.H2 := by
  exact fun N hN A => avg N hN A
