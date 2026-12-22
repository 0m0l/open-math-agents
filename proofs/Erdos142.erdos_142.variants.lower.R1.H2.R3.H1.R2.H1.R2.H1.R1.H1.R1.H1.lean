import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R2_H1_R1_H1_R1
open Finset

/-!
# Pigeonhole for a colouring of ZMod p

Step H1 of reduction R1.H2.R3.H1.R2.H1.R2.H1.R1.H1.R1 of Erdős 142 (reduction by @drdedge): for a
prime p and g : ZMod p → ℕ with all values below q, some r < q has p ≤ q · |{u : g u = r}|.
Elementary.

Proof. the fibres of g over r < q partition ZMod p, so their sizes add up to p; if q times each
fibre were below p, summing over the q values of r would give q p < q p.
-/

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R2_H1_R1_H1_R1.H1 := by
  intro p q _ g hg
  by_contra hcon
  push_neg at hcon
  have hcard : (univ : Finset (ZMod p)).card
      = ∑ r ∈ range q, (univ.filter (fun u : ZMod p => g u = r)).card :=
    card_eq_sum_card_fiberwise (fun x _ => mem_range.mpr (hg x))
  have hp : (univ : Finset (ZMod p)).card = p := by simp
  have hq : 0 < q := lt_of_le_of_lt (Nat.zero_le _) (hg 0)
  have hlt : ∑ r ∈ range q, q * (univ.filter (fun u : ZMod p => g u = r)).card
      < ∑ r ∈ range q, p :=
    sum_lt_sum_of_nonempty (nonempty_range_iff.mpr hq.ne')
      (fun r hr => hcon r (mem_range.mp hr))
  rw [← mul_sum, ← hcard, hp, sum_const, card_range, smul_eq_mul] at hlt
  omega
