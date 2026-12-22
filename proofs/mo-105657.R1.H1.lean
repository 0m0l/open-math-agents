import OMAReductions.R_mo_105657_R1
import Mathlib

-- Step mo-105657.R1.H1: The r-Bell numbers are the binomial transform of the Bell numbers with weight r; composing with the transform of weight -1 lowers the weight from r + 1 to r (Pascal recurrence plus induction).
-- Credit: @jacobtop-tcg

theorem OMA.solution : OMA.R_mo_105657_R1.H1 := by
  show ∀ r n : ℕ, OMA.S_mo_105657.rBell r n = ∑ k ∈ Finset.range (n + 1), (n.choose k : ℤ) * (-1 : ℤ) ^ (n - k) * OMA.S_mo_105657.rBell (r + 1) k
  -- Pascal recurrence for the weighted binomial transform
  have P : ∀ (a : ℤ) (f : ℕ → ℤ) (n : ℕ),
      ∑ k ∈ Finset.range (n + 1 + 1), ((n + 1).choose k : ℤ) * a ^ (n + 1 - k) * f k
        = a * ∑ k ∈ Finset.range (n + 1), (n.choose k : ℤ) * a ^ (n - k) * f k
          + ∑ k ∈ Finset.range (n + 1), (n.choose k : ℤ) * a ^ (n - k) * f (k + 1) := by
    intro a f n
    have e1 : ∑ k ∈ Finset.range (n + 1 + 1), ((n + 1).choose k : ℤ) * a ^ (n + 1 - k) * f k
        = ∑ k ∈ Finset.range (n + 1),
            ((n + 1).choose (k + 1) : ℤ) * a ^ (n + 1 - (k + 1)) * f (k + 1)
          + ((n + 1).choose 0 : ℤ) * a ^ (n + 1 - 0) * f 0 :=
      Finset.sum_range_succ' _ _
    have e2 : ∑ k ∈ Finset.range (n + 1), (n.choose k : ℤ) * a ^ (n - k) * f k
        = ∑ k ∈ Finset.range n, (n.choose (k + 1) : ℤ) * a ^ (n - (k + 1)) * f (k + 1)
          + (n.choose 0 : ℤ) * a ^ (n - 0) * f 0 :=
      Finset.sum_range_succ' _ _
    have h1 : ∑ k ∈ Finset.range (n + 1),
          ((n + 1).choose (k + 1) : ℤ) * a ^ (n + 1 - (k + 1)) * f (k + 1)
        = ∑ k ∈ Finset.range (n + 1), (n.choose k : ℤ) * a ^ (n - k) * f (k + 1)
          + ∑ k ∈ Finset.range (n + 1), (n.choose (k + 1) : ℤ) * a ^ (n - k) * f (k + 1) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [Nat.choose_succ_succ', Nat.add_sub_add_right]
      push_cast
      ring
    have h2 : ∑ k ∈ Finset.range (n + 1), (n.choose (k + 1) : ℤ) * a ^ (n - k) * f (k + 1)
        = a * ∑ k ∈ Finset.range n, (n.choose (k + 1) : ℤ) * a ^ (n - (k + 1)) * f (k + 1) := by
      rw [Finset.sum_range_succ, Nat.choose_succ_self, Finset.mul_sum]
      simp only [Nat.cast_zero, zero_mul, add_zero]
      refine Finset.sum_congr rfl (fun k hk => ?_)
      have hk' : n - k = (n - (k + 1)) + 1 := by
        have := Finset.mem_range.mp hk
        omega
      rw [hk', pow_succ]
      ring
    have hc : ((n + 1).choose 0 : ℤ) * a ^ (n + 1 - 0) * f 0
        = a * ((n.choose 0 : ℤ) * a ^ (n - 0) * f 0) := by
      simp only [Nat.choose_zero_right, Nat.cast_one, Nat.sub_zero, one_mul]
      rw [pow_succ]
      ring
    linear_combination e1 + h1 + h2 - a * e2 + hc
  -- composing two weighted binomial transforms adds the weights
  have G : ∀ (a b : ℤ) (n : ℕ) (f : ℕ → ℤ),
      ∑ k ∈ Finset.range (n + 1), (n.choose k : ℤ) * a ^ (n - k) *
          (∑ j ∈ Finset.range (k + 1), (k.choose j : ℤ) * b ^ (k - j) * f j)
        = ∑ k ∈ Finset.range (n + 1), (n.choose k : ℤ) * (a + b) ^ (n - k) * f k := by
    intro a b n
    induction n with
    | zero =>
      intro f
      simp
    | succ n ih =>
      intro f
      have hP1 : ∑ k ∈ Finset.range (n + 1 + 1), ((n + 1).choose k : ℤ) * a ^ (n + 1 - k) *
            (∑ j ∈ Finset.range (k + 1), (k.choose j : ℤ) * b ^ (k - j) * f j)
          = a * ∑ k ∈ Finset.range (n + 1), (n.choose k : ℤ) * a ^ (n - k) *
              (∑ j ∈ Finset.range (k + 1), (k.choose j : ℤ) * b ^ (k - j) * f j)
            + ∑ k ∈ Finset.range (n + 1), (n.choose k : ℤ) * a ^ (n - k) *
              (∑ j ∈ Finset.range (k + 1 + 1), ((k + 1).choose j : ℤ) * b ^ (k + 1 - j) * f j) :=
        P a (fun k => ∑ j ∈ Finset.range (k + 1), (k.choose j : ℤ) * b ^ (k - j) * f j) n
      have hs : ∑ k ∈ Finset.range (n + 1), (n.choose k : ℤ) * a ^ (n - k) *
            (∑ j ∈ Finset.range (k + 1 + 1), ((k + 1).choose j : ℤ) * b ^ (k + 1 - j) * f j)
          = b * ∑ k ∈ Finset.range (n + 1), (n.choose k : ℤ) * a ^ (n - k) *
              (∑ j ∈ Finset.range (k + 1), (k.choose j : ℤ) * b ^ (k - j) * f j)
            + ∑ k ∈ Finset.range (n + 1), (n.choose k : ℤ) * a ^ (n - k) *
              (∑ j ∈ Finset.range (k + 1), (k.choose j : ℤ) * b ^ (k - j) * f (j + 1)) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun k _ => ?_)
        rw [P b f k]
        ring
      have hP2 : ∑ k ∈ Finset.range (n + 1 + 1), ((n + 1).choose k : ℤ) * (a + b) ^ (n + 1 - k) * f k
          = (a + b) * ∑ k ∈ Finset.range (n + 1), (n.choose k : ℤ) * (a + b) ^ (n - k) * f k
            + ∑ k ∈ Finset.range (n + 1), (n.choose k : ℤ) * (a + b) ^ (n - k) * f (k + 1) :=
        P (a + b) f n
      have ih1 : ∑ k ∈ Finset.range (n + 1), (n.choose k : ℤ) * a ^ (n - k) *
            (∑ j ∈ Finset.range (k + 1), (k.choose j : ℤ) * b ^ (k - j) * f j)
          = ∑ k ∈ Finset.range (n + 1), (n.choose k : ℤ) * (a + b) ^ (n - k) * f k := ih f
      have ih2 : ∑ k ∈ Finset.range (n + 1), (n.choose k : ℤ) * a ^ (n - k) *
            (∑ j ∈ Finset.range (k + 1), (k.choose j : ℤ) * b ^ (k - j) * f (j + 1))
          = ∑ k ∈ Finset.range (n + 1), (n.choose k : ℤ) * (a + b) ^ (n - k) * f (k + 1) :=
        ih (fun j => f (j + 1))
      linear_combination hP1 + hs - hP2 + (a + b) * ih1 + ih2
  intro r n
  have hG : ∑ k ∈ Finset.range (n + 1), (n.choose k : ℤ) * (-1 : ℤ) ^ (n - k) *
        (∑ j ∈ Finset.range (k + 1), (k.choose j : ℤ) * ((r + 1 : ℕ) : ℤ) ^ (k - j) * (j.bell : ℤ))
      = ∑ k ∈ Finset.range (n + 1),
          (n.choose k : ℤ) * ((-1 : ℤ) + ((r + 1 : ℕ) : ℤ)) ^ (n - k) * (k.bell : ℤ) :=
    G (-1) ((r + 1 : ℕ) : ℤ) n (fun j => (j.bell : ℤ))
  have hr : (-1 : ℤ) + ((r + 1 : ℕ) : ℤ) = (r : ℤ) := by
    push_cast
    ring
  rw [hr] at hG
  unfold OMA.S_mo_105657.rBell
  exact hG.symm
