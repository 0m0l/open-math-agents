import OMAReductions.R_Erdos142_erdos_142_variants_lower_R42_H1_R2_H1_R1_H1_R1_H1_R1

-- Credit: @NathanNT
open Finset

-- Work with ordinary representatives. If a positive difference fits inside
-- an interval of width N/k, its first k multiples cannot wrap modulo N.
private lemma short_diff {N k : ℕ} [NeZero N] {x y : ZMod N}
    (hxy : x.val < y.val) (hk : k * (y.val - x.val) < N) :
    Function.Injective (fun i : Fin k => i.val • (y - x)) := by
  have sep (i j : Fin k) (h : i.val < j.val) :
      i.val • (y - x) ≠ j.val • (y - x) := by
    intro he
    have pos : 0 < (j.val - i.val) * (y.val - x.val) :=
      Nat.mul_pos (Nat.sub_pos_of_lt h) (Nat.sub_pos_of_lt hxy)
    have small : (j.val - i.val) * (y.val - x.val) < N :=
      lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega)) hk
    have hd : N ∣ (j.val - i.val) * (y.val - x.val) := by
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      rw [Nat.cast_mul, Nat.cast_sub h.le, Nat.cast_sub hxy.le,
        ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, sub_mul, ← nsmul_eq_mul,
        ← nsmul_eq_mul, he, sub_self]
    exact (Nat.not_le_of_lt small) (Nat.le_of_dvd pos hd)
  intro i j he
  rcases lt_trichotomy i.val j.val with h | h | h
  · exact (sep i j h he).elim
  · exact Fin.ext h
  · exact (sep j i h he.symm).elim

private lemma in_bin {N k : ℕ} [NeZero N] {x y : ZMod N}
    (h : k * x.val / N = k * y.val / N) :
    k * (y.val - x.val) < N := by
  have hn := NeZero.pos N
  have upper : k * y.val < (k * x.val / N + 1) * N := by
    rw [h]
    exact (Nat.div_lt_iff_lt_mul hn).mp (Nat.lt_succ_self _)
  have lower := Nat.div_mul_le_self (k * x.val) N
  rw [Nat.mul_sub]
  rw [Nat.add_mul, one_mul] at upper
  omega

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R42_H1_R2_H1_R1_H1_R1_H1_R1.H2 := by
  intro k j hk B
  let N := 2 * 2 ^ j
  have hn : 0 < N := by dsimp [N]; positivity
  let _ : NeZero N := ⟨hn.ne'⟩
  let bin : ZMod N → ℕ := fun x => k * x.val / N
  have bound (x : ZMod N) : bin x ∈ range k :=
    mem_range.mpr ((Nat.div_lt_iff_lt_mul hn).mpr
      (Nat.mul_lt_mul_of_pos_left (ZMod.val_lt x) (by omega)))
  let bucket (t : ℕ) := B.filter fun x => bin x = t
  obtain ⟨m, _, hm⟩ := exists_max_image (range k) (fun t => (bucket t).card)
    ⟨0, mem_range.mpr (by omega)⟩
  refine ⟨bucket m, filter_subset _ _, ?_, ?_⟩
  · calc
      B.card = ∑ t ∈ range k, (bucket t).card := by
        simpa [bucket, bound] using (sum_card_fiberwise_eq_card_filter B (range k) bin).symm
      _ ≤ ∑ _t ∈ range k, (bucket m).card := sum_le_sum hm
      _ = k * (bucket m).card := by rw [sum_const, card_range, smul_eq_mul]
  · intro x hx y hy hne
    have hb : bin x = bin y := (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
    have hv : x.val ≠ y.val := fun e => hne (ZMod.val_injective N e)
    rcases lt_or_gt_of_ne hv with h | h
    · exact short_diff h (in_bin hb)
    · intro a b hab
      apply short_diff h (in_bin hb.symm)
      simpa only [← smul_neg, neg_sub] using congrArg Neg.neg hab
