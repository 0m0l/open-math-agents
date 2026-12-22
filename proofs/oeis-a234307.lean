import OMAStatements.S_oeis_a234307

open Finset OMA.S_oeis_a234307

theorem I (m : ℕ) (f : ℕ → ℚ) : ∑ j ∈ Icc 1 m, f j = ∑ j ∈ range m, f (j+1) := by
  rw [show Icc 1 m = Ico 1 (m+1) by ext; simp, sum_Ico_eq_sum_range]
  simp [add_comm]

theorem P (m : ℕ) (f : ℕ → ℚ) :
    ∑ j ∈ range (2*m), f j =
      (∑ j ∈ range m, f (2*j)) + ∑ j ∈ range m, f (2*j+1) := by
  induction m <;> simp [Nat.mul_succ, sum_range_succ, *]
  ring

theorem OMA.solution : type_of% @OMA.S_oeis_a234307.main := by
  intro n _
  let g (s j : ℕ) : ℚ := Nat.gcd (j+1) (2^s*n)
  have ev (s j : ℕ) : g (s+1) (2*j+1) = 2*g s j := by
    simp [g, pow_succ', mul_assoc, show 2*j+1+1=2*(j+1) by omega, Nat.gcd_mul_left]
  have od (s j : ℕ) : g s (2*j) = g 0 (2*j) := by
    simp [g, ((Nat.coprime_two_left.2 (odd_two_mul_add_one j)).pow_left s).gcd_mul_left_cancel_right n]
  rw [I, show 4*n=2*(2*n) by omega]
  change _ = 1/4 * ∑ j ∈ range (2*(2*n)), (-1 : ℚ) ^ (j+1) * g 3 j
  rw [P]
  simp [pow_add,pow_mul,od 3,ev 2,← mul_sum]
  rw [P n (g 2), two_mul n, sum_range_add]
  simp [od 2,ev 1,← mul_sum]
  simp [g, show ∀ j, 2*(n+j)+1=2*j+1+2*n by omega]
  ring_nf
  rw [a,Nat.cast_sum,I]
  refine sum_congr rfl fun j hj => ?_
  rw [Nat.gcd_sub_self_left (by have := mem_range.mp hj; omega), Nat.gcd_comm]
  ring_nf
