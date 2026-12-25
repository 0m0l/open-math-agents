import OMAReductions.R_oeis_a254748_R2_H2_R1
import Mathlib

-- Credit: @pankajarm. Upper bounds leave exactly three candidate prime triples.

-- A denominator-free estimate for each prime-power divisor sum.
-- For p ≥ u+1, its ratio to p^a is bounded by (u+1)/u.
private lemma geom_scaled {u p : ℕ} (hp : u+1 ≤ p) (a : ℕ) :
    u * (∑ i ∈ Finset.range (a+1), p^i) ≤ (u+1) * p^a := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Finset.sum_range_succ, mul_add, Nat.succ_mul u, add_comm (u * p^(a+1))]
    apply Nat.add_le_add_right
    exact ih.trans (by rw [pow_succ']; exact Nat.mul_le_mul_right _ hp)

theorem OMA.solution : OMA.R_oeis_a254748_R2_H2_R1.H2 := by
  intro p q r a b c hp hq hr hp3 hpq hqr h
  have bound (u v w : ℕ) (hu : u+1 ≤ p) (hv : v+1 ≤ q) (hw : w+1 ≤ r) :
      u*v*w*2 ≤ (u+1)*(v+1)*(w+1) := by
    have hmul := Nat.mul_le_mul
      (Nat.mul_le_mul (geom_scaled hu a) (geom_scaled hv b)) (geom_scaled hw c)
    rw [mul_mul_mul_comm u, mul_mul_mul_comm (u*v),
        mul_mul_mul_comm (u+1), mul_mul_mul_comm ((u+1)*(v+1)), h, ← mul_assoc] at hmul
    have hpos : 0 < p^a * q^b * r^c := by
      have := hp.pos
      have := hq.pos
      have := hr.pos
      positivity
    exact Nat.le_of_mul_le_mul_right hmul hpos
  have small (s : ℕ) (hs : s.Prime) :
      s ≠ 4 ∧ s ≠ 6 ∧ s ≠ 8 ∧ s ≠ 9 ∧ s ≠ 10 ∧
      s ≠ 12 ∧ s ≠ 14 ∧ s ≠ 15 ∧ s ≠ 16 := by
    repeat' constructor
    all_goals intro eq; subst s; revert hs; decide
  have hsp := small _ hp
  have hsq := small _ hq
  have hsr := small _ hr
  have ep : p = 3 := by
    by_contra bad
    exact (by decide : ¬ 4*6*10*2 ≤ (4+1)*(6+1)*(10+1))
      (bound 4 6 10 (by omega) (by omega) (by omega))
  have eq : q = 5 := by
    by_contra bad
    exact (by decide : ¬ 2*6*10*2 ≤ (2+1)*(6+1)*(10+1))
      (bound 2 6 10 (by omega) (by omega) (by omega))
  refine ⟨ep,eq,?_⟩
  by_contra bad
  exact (by decide : ¬ 2*4*16*2 ≤ (2+1)*(4+1)*(16+1))
    (bound 2 4 16 (by omega) (by omega) (by omega))
