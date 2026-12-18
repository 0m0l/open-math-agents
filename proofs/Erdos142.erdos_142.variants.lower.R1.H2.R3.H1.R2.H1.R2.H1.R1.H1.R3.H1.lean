import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R2_H1_R1_H1_R3
import Mathlib

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R2_H1_R1_H1_R3.H1 := by
  intro p q hp g hg hno
  classical
  have hq : 2 ≤ q := by
    by_contra hlt
    push_neg at hlt
    apply hno
    refine ⟨0, 1, one_ne_zero, fun i _ => ?_⟩
    have h0 : ∀ x, g x = 0 := fun x => by have := hg x; omega
    rw [h0, h0]
  refine ⟨hq, ?_⟩
  have hcard : (Finset.univ : Finset (ZMod p)).card = p := by
    rw [Finset.card_univ, ZMod.card]
  by_contra hcon
  push_neg at hcon
  have hf := Finset.card_eq_sum_card_fiberwise (f := g) (s := (Finset.univ : Finset (ZMod p)))
    (t := Finset.range q) (fun x _ => by simpa using hg x)
  have hlt : ∑ s ∈ Finset.range q, q * (Finset.univ.filter (fun x : ZMod p => g x = s)).card <
      ∑ s ∈ Finset.range q, p := by
    apply Finset.sum_lt_sum_of_nonempty
    · exact ⟨0, by simp; omega⟩
    · intro s hs
      exact hcon s (by simpa using hs)
  rw [← Finset.mul_sum, ← hf, hcard, Finset.sum_const, Finset.card_range, smul_eq_mul] at hlt
  exact lt_irrefl _ hlt
