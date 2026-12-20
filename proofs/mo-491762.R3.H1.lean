import OMAReductions.R_mo_491762_R3

/-!
Proof of `OMA.R_mo_491762_R3.H1` (reduction by @bigdegenenergy): the coefficients of degree at most 3 of
`a n * a (n + 2) - a (n + 1) ^ 2` are nonnegative. They are 0, 4, 22 n^2 + 38 n + 26 and
(110 n^4 + 264 n^3 + 310 n^2 + 144 n + 48) / 3.
-/

namespace OMA.ProverW44.Mo491762

open OMA.S_mo_491762 Finset

/-- The `m`-th coefficient of `a n`. -/
theorem coeff_a (n m : ℕ) :
    (a n).coeff m = ∑ i ∈ range (m + 1),
      ((n.choose i ^ 2 * n.choose (m - i) ^ 2 * m.choose i : ℕ) : ℤ) := by
  unfold a
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
  set g : ℕ → ℤ := fun i => if i ≤ m then ((n.choose i ^ 2 * n.choose (m - i) ^ 2 * m.choose i : ℕ) : ℤ)
    else 0 with hg
  have inner : ∀ i ∈ range (n + 1), (∑ j ∈ range (n + 1),
      if m = i + j then ((n.choose i ^ 2 * n.choose j ^ 2 * (i + j).choose i : ℕ) : ℤ) else 0) = g i := by
    intro i _
    by_cases hi : i ≤ m
    · have hc : ∀ j, (m = i + j) ↔ (j = m - i) := fun j => by omega
      simp only [hc]
      rw [Finset.sum_ite_eq']
      simp only [hg, if_pos hi]
      split_ifs with hm
      · rw [show i + (m - i) = m by omega]
      · have : n < m - i := by simp at hm; omega
        rw [Nat.choose_eq_zero_of_lt this]; simp
    · simp only [hg, if_neg hi]
      apply Finset.sum_eq_zero
      intro j _
      rw [if_neg (by omega)]
  rw [Finset.sum_congr rfl inner]
  have h1 : ∑ i ∈ range (n + 1), g i = ∑ i ∈ range (n + m + 1), g i := by
    apply Finset.sum_subset
    · intro x hx; simp at hx ⊢; omega
    · intro x _ hx
      simp at hx
      simp only [hg]
      split_ifs
      · rw [Nat.choose_eq_zero_of_lt (by omega : n < x)]; simp
      · rfl
  have h2 : ∑ i ∈ range (m + 1), ((n.choose i ^ 2 * n.choose (m - i) ^ 2 * m.choose i : ℕ) : ℤ)
      = ∑ i ∈ range (n + m + 1), g i := by
    rw [← Finset.sum_subset (s₁ := range (m + 1)) (s₂ := range (n + m + 1))]
    · apply Finset.sum_congr rfl
      intro x hx; simp at hx; simp only [hg, if_pos (by omega : x ≤ m)]
    · intro x hx; simp at hx ⊢; omega
    · intro x _ hx; simp at hx; simp only [hg, if_neg (by omega : ¬ x ≤ m)]
  rw [h1, h2]

theorem cast_choose_two (k : ℕ) : (k.choose 2 : ℚ) = k * (k - 1) / 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.choose_succ_succ', Nat.cast_add, ih, Nat.choose_one_right]; push_cast; ring

theorem cast_choose_three (k : ℕ) : (k.choose 3 : ℚ) = k * (k - 1) * (k - 2) / 6 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.choose_succ_succ', Nat.cast_add, ih, cast_choose_two]; push_cast; ring

theorem low (n m : ℕ) (hm : m ≤ 3) : 0 ≤ (a n * a (n + 2) - a (n + 1) ^ 2).coeff m := by
  rw [Polynomial.coeff_sub, pow_two, Polynomial.coeff_mul, Polynomial.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => (a n).coeff i * (a (n + 2)).coeff j),
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => (a (n + 1)).coeff i * (a (n + 1)).coeff j)]
  simp only [coeff_a]
  have key : ∀ x : ℤ, (0 : ℚ) ≤ x → 0 ≤ x := fun x hx => by exact_mod_cast hx
  apply key
  interval_cases m <;>
    simp [Finset.sum_range_succ, Nat.choose_zero_right, Nat.choose_one_right, cast_choose_two,
      cast_choose_three] <;> (rw [← sub_nonneg]; ring_nf; positivity)

theorem main_H1 : OMA.R_mo_491762_R3.H1 := fun n m hm => low n m hm

end OMA.ProverW44.Mo491762

theorem OMA.solution : OMA.R_mo_491762_R3.H1 := OMA.ProverW44.Mo491762.main_H1
