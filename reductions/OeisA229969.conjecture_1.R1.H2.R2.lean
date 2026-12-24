import OMAReductions.R_OeisA229969_conjecture_1_R1

/-!
# Dyadic averages of the six-prime counts
Credit: @Falcury

Use the progression n - 105j, keeping the total fixed modulo 3, 5 and 7.
All sampled arguments exceed n/2 since 210 * 2^k ≤ n. The first input is
a lower bound on a sum involving only smaller arguments. The second input
controls how much of a block can fall in the odd child at each scale.
It allows an additive error of floor(sqrt n)/2 even at the last split.

Writing E and O for the child masses and T for floor(sqrt n), the affine
normalization 4A+T gives 4(E+O)+T ≤ 3(4E+T). Iteration would force the
mass away from the endpoint to be at most (3^k-1)T/4 if a(n) vanished.
Both estimates are open. This is a sufficient criterion for positivity.

At 3001 ≤ n ≤ 20000 a separate enumeration of the six prime tests found
the smallest ratio of the first mass to T*3^k above 0.43 and the maximum
ratio O/(E+1) below 1.15. The proof does not rely on these computations.
-/

namespace OMA.R_OeisA229969_conjecture_1_R1_H2_R2

open Finset OeisA229969

private theorem split_sum (f : ℕ → ℕ) (u : ℕ) :
    (∑ j ∈ range (2*u), f j) =
      (∑ j ∈ range u, f (2*j)) + ∑ j ∈ range u, f (2*j+1) := by
  induction u with
  | zero => simp
  | succ u ih =>
    rw [Nat.mul_succ, sum_range_succ, sum_range_succ, ih, sum_range_succ, sum_range_succ]
    omega

/-- Iterate a one-sided imbalance bound, with an absolute error at every scale. -/
theorem descent (T k : ℕ) (f : ℕ → ℕ)
    (h : ∀ i : ℕ, i < k →
      let u := 2^(k-1-i)
      2 * (∑ j ∈ range u, f (2^i*(2*j+1))) ≤
        4 * (∑ j ∈ range u, f (2^i*(2*j))) + T) :
    4 * (∑ j ∈ range (2^k), f j) + T ≤ 3^k * (4*f 0 + T) := by
  induction k generalizing f with
  | zero => simp
  | succ k ih =>
    let g := fun j : ℕ => f (2*j)
    have step := h 0 (Nat.succ_pos k)
    simp only [Nat.succ_sub_one, Nat.sub_zero, pow_zero, one_mul] at step
    have hg : ∀ i : ℕ, i < k →
        let u := 2^(k-1-i)
        2 * (∑ j ∈ range u, g (2^i*(2*j+1))) ≤
          4 * (∑ j ∈ range u, g (2^i*(2*j))) + T := by
      intro i hi
      have e : k+1-1-(i+1) = k-1-i := by omega
      simpa only [e, pow_succ' 2 i, mul_assoc, g] using h (i+1) (by omega)
    have tail := ih g hg
    dsimp only [g, Nat.mul_zero] at tail
    rw [pow_succ' 2 k, split_sum, pow_succ' 3 k, mul_assoc]
    omega

/-- A lower estimate for a progression average strictly below n. -/
def H1 : Prop := ∀ n : ℕ, 3000 < n →
    let k := Nat.log 2 (n / 210)
    3^k * n.sqrt < 4 * ∑ j ∈ range (2^k-1), a (n - 105*(j+1))

/-- The imbalance between the two lifts of a residue class at each scale. -/
def H2 : Prop := ∀ n : ℕ, 3000 < n →
    let k := Nat.log 2 (n / 210)
    ∀ i : ℕ, i < k →
      let u := 2^(k-1-i)
      2 * (∑ j ∈ range u, a (n - 105*(2^i*(2*j+1)))) ≤
        4 * (∑ j ∈ range u, a (n - 105*(2^i*(2*j)))) + n.sqrt

theorem main : H1 → H2 → OMA.R_OeisA229969_conjecture_1_R1.H2 := by
  intro lower balance n hn
  let k := Nat.log 2 (n / 210)
  let f := fun j : ℕ => a (n-105*j)
  have hl : 3^k * n.sqrt < 4 * ∑ j ∈ range (2^k-1), f (j+1) := lower n hn
  have ht := descent n.sqrt k f (balance n hn)
  have first : f 0 = a n := by simp [f]
  have split : (∑ j ∈ range (2^k), f j) =
      (∑ j ∈ range (2^k-1), f (j+1)) + f 0 := by
    have pos : 1 ≤ 2^k := Nat.one_le_pow _ _ (by decide)
    simpa only [Nat.sub_add_cancel pos] using sum_range_succ' f (2^k-1)
  by_contra! h
  have hz : f 0 = 0 := by omega
  rw [split,hz,mul_zero,zero_add] at ht
  omega

end OMA.R_OeisA229969_conjecture_1_R1_H2_R2
