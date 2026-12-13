import OMAReductions.R_Erdos420_erdos_420_parts_ii_R2

namespace OMA.R_Erdos420_erdos_420_parts_ii_R2_H2_R1

open scoped ArithmeticFunction.sigma

/-- Uniform divisor estimate. The listed primes contribute the displayed
products exactly. Each remaining prime has initial factorial valuation at
least of order log³ n, and there are O(log² n) added factors with multiplicity. -/
def H1 : Prop :=
  ∀ b d m : ℕ, 0 < b → 0 < d → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → (∀ j : ℕ, 0 < j → j ≤ ⌊Real.log (n : ℝ)⌋₊ ^ 3 →
    (∃! p : ℕ, p.Prime ∧ n < j * p ∧ j * p ≤ n + ⌊Real.log (n : ℝ)⌋₊) ∧
      b ≤ j ∧ j < b + d ∨
    (¬ (b ≤ j ∧ j < b + d)) ∧
      ¬ ∃ p : ℕ, p.Prime ∧ n < j * p ∧ j * p ≤ n + ⌊Real.log (n : ℝ)⌋₊) →
    ((m : ℤ) + 1) *
      |(σ 0 (n + ⌊Real.log (n : ℝ)⌋₊).factorial : ℤ) * (∏ i ∈ Finset.range d, (((b : ℕ) : ℤ) + i)) -
        (∏ i ∈ Finset.range d, ((((b + 1) : ℕ) : ℤ) + i)) * (σ 0 n.factorial : ℤ)| <
      (∏ i ∈ Finset.range d, (((b : ℕ) : ℤ) + i)) * (σ 0 n.factorial : ℤ)

/-- Short interval prime pattern problem, independent of divisor counts. -/
def H2 : Prop :=
  ∀ b d N : ℕ, 0 < b → 0 < d → ∃ n : ℕ, N ≤ n ∧ (∀ j : ℕ, 0 < j → j ≤ ⌊Real.log (n : ℝ)⌋₊ ^ 3 →
    (∃! p : ℕ, p.Prime ∧ n < j * p ∧ j * p ≤ n + ⌊Real.log (n : ℝ)⌋₊) ∧
      b ≤ j ∧ j < b + d ∨
    (¬ (b ≤ j ∧ j < b + d)) ∧
      ¬ ∃ p : ℕ, p.Prime ∧ n < j * p ∧ j * p ≤ n + ⌊Real.log (n : ℝ)⌋₊)

lemma telescope (b d : ℕ) :
    (b : ℤ) * (∏ i ∈ Finset.range d, ((((b + 1) : ℕ) : ℤ) + i)) = ((b : ℤ) + d) * (∏ i ∈ Finset.range d, (((b : ℕ) : ℤ) + i)) := by
  induction d with
  | zero => simp
  | succ d ih =>
    simp only [Finset.prod_range_succ, Nat.cast_succ] at *
    rw [← mul_assoc, ih]
    ring

lemma block_pos (b d : ℕ) (hb : 0 < b) : 0 < (∏ i ∈ Finset.range d, (((b : ℕ) : ℤ) + i)) := by
  exact Finset.prod_pos fun i _ => by positivity

theorem main : H1 → H2 → OMA.R_Erdos420_erdos_420_parts_ii_R2.H2 := by
  intro hest hex a b k hb hba
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hba.le
  have hd : 0 < d := by omega
  obtain ⟨N, hN⟩ := hest b d k hb hd
  obtain ⟨n, hn, hp⟩ := hex b d N hb hd
  refine ⟨n, ?_⟩
  have h := mul_lt_mul_of_pos_left (hN n hn hp) (show (0 : ℤ) < b by omega)
  apply lt_of_mul_lt_mul_left _ (block_pos b d hb).le
  change (∏ i ∈ Finset.range d, (((b : ℕ) : ℤ) + i)) * (((k : ℤ) + 1) *
    |(σ 0 (n + ⌊Real.log (n : ℝ)⌋₊).factorial : ℤ) * b - (((b+d : ℕ) : ℤ)) * (σ 0 n.factorial : ℤ)|) < _
  have scale (x : ℤ) (y : ℤ) (hy : 0 < y) : y * |x| = |y * x| := by
    rw [abs_mul, abs_of_pos hy]
  rw [Nat.cast_add, mul_left_comm, scale _ _ (block_pos b d hb)]
  rw [mul_left_comm, scale _ _ (by omega : (0 : ℤ) < b)] at h
  rw [mul_sub, ← mul_assoc (b : ℤ) ((∏ i ∈ Finset.range d, ((((b + 1) : ℕ) : ℤ) + i))), telescope] at h
  rw [mul_sub]
  refine lt_of_eq_of_lt ?_ (lt_of_lt_of_eq h ?_)
  · congr 2 <;> ring
  · ring

end OMA.R_Erdos420_erdos_420_parts_ii_R2_H2_R1
