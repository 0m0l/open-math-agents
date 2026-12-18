import OMAReductions.R_Erdos101_erdos_101_R2_H1_R1_H1_R3_H2_R3

-- Credit: @Battino1227

open scoped BigOperators
open Finset

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R3_H2_R3.H2 := by
  intro δ hδ S T hinj hdense
  constructor
  · intro x
    rw [← Fintype.card_coe S]
    apply card_le_card_of_injOn (t := univ) (fun e : S × S × S => e.2.1)
    · exact fun e _ => mem_univ _
    · intro a ha b hb hab
      have ha' := mem_filter.1 ha
      have hb' := mem_filter.1 hb
      apply hinj ha'.1 hb'.1
      change a.2.1 = b.2.1 at hab
      dsimp only
      rw [ha'.2, hb'.2, hab]
  · let d (x : S) : ℝ := (T.filter (fun e => e.1 = x)).card
    change δ ^ 2 * (S.card : ℝ) ^ 3 ≤ ∑ x : S, d x ^ 2
    have hsum : (∑ x : S, d x) = (T.card : ℝ) := by
      have hcard : T.card = ∑ x : S, (T.filter (fun e => e.1 = x)).card :=
        card_eq_sum_card_fiberwise (f := fun e : S × S × S => e.1) (t := univ)
          (fun _ _ => mem_univ _)
      simp only [d, ← Nat.cast_sum, ← hcard]
    have hcs := sq_sum_le_card_mul_sum_sq (s := (univ : Finset S)) (f := d)
    rw [hsum, card_univ, Fintype.card_coe] at hcs
    rcases Nat.eq_zero_or_pos S.card with h0 | hpos
    · simpa [h0] using sum_nonneg fun x _ => sq_nonneg (d x)
    · refine (mul_le_mul_iff_right₀ (Nat.cast_pos.2 hpos)).1 ?_
      nlinarith [pow_le_pow_left₀ (by positivity) hdense 2]
