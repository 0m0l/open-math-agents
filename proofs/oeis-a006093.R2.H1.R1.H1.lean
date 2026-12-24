import OMAReductions.R_oeis_a006093_R2_H1_R1

-- Zhi-Wei Sun's shifted-prime conjecture (A006093, statement #9196).
-- Reductions #12665 and #154433 separate cases. The latter supplies the dominance criterion.
open Finset OMA.S_oeis_a006093

theorem OMA.solution : OMA.R_oeis_a006093_R2_H1_R1.H1 := by
  intro m i j s t hm _ _ hjs _ a
  rintro ⟨r, k, hr, hk, hmax⟩ heq
  let : Fact r.Prime := ⟨hr⟩
  let f (l : ℕ) := (1 : ℚ) / (a l : ℚ) ^ m
  have hp (l : ℕ) : 2 ≤ Nat.nth Nat.Prime (l - 1) := (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime (l - 1)).two_le
  have hnorm (l : ℕ) : padicNorm r (f l) = (r : ℚ) ^ (m * padicValNat r (a l)) := by
    have ha : 0 < a l := by dsimp [a]; have := hp l; omega
    have hf : f l ≠ 0 := by dsimp [f]; positivity
    rw [padicNorm.eq_zpow_of_nonzero hf]
    simp only [f, one_div, padicValRat.inv, padicValRat.pow, padicValRat.of_nat, neg_neg,
      ← Nat.cast_mul, zpow_natCast]
  let g (l : ℕ) := if l ∈ Icc i j then f l else -f l
  have hsign (l : ℕ) : padicNorm r (g l) = padicNorm r (f l) := by
    dsimp [g]
    split <;> simp
  have hdom := IsNonarchimedean.apply_sum_eq_of_lt
    (f := padicNorm r) (l := g) (fun _ _ => padicNorm.nonarchimedean)
    (fun x => (padicNorm.neg x).symm) hk (by
      intro l hl hlk
      rw [hsign, hsign, hnorm, hnorm]
      exact pow_lt_pow_right₀ (by exact_mod_cast hr.one_lt)
        (Nat.mul_lt_mul_of_pos_left (hmax l hl hlk) hm))
  have hd : Disjoint (Icc i j) (Icc s t) := disjoint_left.mpr fun _ hx hy =>
    (not_le_of_gt hjs) ((mem_Icc.mp hy).1.trans (mem_Icc.mp hx).2)
  have hsum (u v : ℕ) : intervalSum (-1) m u v = ∑ l ∈ Icc u v, f l := by
    unfold intervalSum
    apply sum_congr rfl
    intro l _
    simp [f, a, Nat.cast_sub (show 1 ≤ Nat.nth Nat.Prime (l - 1) by have := hp l; omega),
      sub_eq_add_neg]
  have hzero : ∑ l ∈ Icc i j ∪ Icc s t, g l = 0 := by
    rw [sum_union hd, sum_congr rfl (fun l hl => if_pos hl : ∀ l ∈ Icc i j, g l = f l),
      sum_congr rfl (fun l hl => if_neg (fun h => disjoint_left.mp hd h hl) :
        ∀ l ∈ Icc s t, g l = -f l), sum_neg_distrib, ← hsum, ← hsum, heq, add_neg_cancel]
  rw [hzero, padicNorm.zero, hsign, hnorm] at hdom
  exact (ne_of_gt (pow_pos (by exact_mod_cast hr.pos : (0 : ℚ) < r) _)) hdom.symm
