import OMAReductions.R_Erdos257_erdos_257_R1

namespace OMA.R_Erdos257_erdos_257_R1_H1_R1

/-- Expand each geometric series and group by the exponent. After shifting
by n digits the prefix is integral and the next L digits give the block. -/
def H1 : Prop :=
  ∀ (A : Set ℕ) (n L : ℕ), ∃ b : ℕ,
    (2 : ℝ) ^ (n + L) * (∑' a : A, (1 : ℝ) / (2 ^ a.val - 1)) =
      2 ^ L * (b : ℝ) + (∑ i ∈ Finset.range L, (A ∩ ↑(Nat.divisors (n + i + 1))).ncard * 2 ^ (L - (i + 1)) : ℕ) + (∑' i : ℕ, ((A ∩ ↑(Nat.divisors (n + L + i + 1))).ncard : ℝ) / 2 ^ (i + 1))

/-- First moment estimate. For each i, dominate the sum over n by the
divisor summatory function up to 2X+i, then sum with geometric weights. -/
def H2 : Prop :=
  ∀ (A : Set ℕ) (X L : ℕ), 0 < X → L ≤ X →
    ∑ n ∈ Finset.range X, (∑' i : ℕ, ((A ∩ ↑(Nat.divisors (n + L + i + 1))).ncard : ℝ) / 2 ^ (i + 1)) ≤
      8 * (X : ℝ) * (Nat.log 2 X + (1 : ℝ))

/-- Finite residue problem. The gap to the next multiple of 2^L (zero
for an exact multiple) should on average beat the divisor first moment.
Only divisors up to X+L are inspected in each test. -/
def H3 : Prop :=
  ∀ (A : Set ℕ), A.Infinite → ¬ Summable (fun a : A => 1 / (a : ℝ)) →
    ∀ q : ℕ, 0 < q → ∃ X L : ℕ, 0 < X ∧ L ≤ X ∧
      8 * q * X * (Nat.log 2 X + 1) <
        ∑ n ∈ Finset.range X, (2 ^ L - (q * (∑ i ∈ Finset.range L, (A ∩ ↑(Nat.divisors (n + i + 1))).ncard * 2 ^ (L - (i + 1)) : ℕ)) % 2 ^ L) % 2 ^ L

lemma gap_le (a m : ℕ) (hm : 0 < m) (z : ℤ) (t : ℝ) (ht : 0 ≤ t)
    (he : (a : ℝ) + t = m * (z : ℝ)) :
    (((m - a % m) % m : ℕ) : ℝ) ≤ t := by
  by_cases h : a % m = 0
  · simpa [h] using ht
  have hd := Nat.mod_add_div a m
  have hp : 0 < (a % m : ℕ) := Nat.pos_of_ne_zero h
  have hz : (↑(a / m) : ℤ) < z := by
    by_contra! hn
    have hn' : (z : ℝ) ≤ ↑(a / m) := by simpa only [Int.cast_natCast] using (Int.cast_le (R := ℝ)).mpr hn
    have hx := mul_le_mul_of_nonneg_left hn' (Nat.cast_nonneg (α := ℝ) m)
    have hy : m * (a / m) < a := by omega
    have hy' : (m : ℝ) * ↑(a / m) < a := by exact_mod_cast hy
    linarith
  have hz' : (↑(a / m) : ℝ) + 1 ≤ z := by simpa only [Int.cast_add, Int.cast_natCast, Int.cast_one] using (Int.cast_le (R := ℝ)).mpr (show (↑(a / m) : ℤ) + 1 ≤ z by omega)
  have hx := mul_le_mul_of_nonneg_left hz' (Nat.cast_nonneg (α := ℝ) m)
  have hd' : (↑(a % m) : ℝ) + m * ↑(a / m) = a := by exact_mod_cast hd
  rw [Nat.mod_eq_of_lt (show m - a % m < m by omega), Nat.cast_sub (Nat.mod_lt a hm).le]
  linarith

theorem main : H1 → H2 → H3 → OMA.R_Erdos257_erdos_257_R1.H1 := by
  intro h1 h2 h3 A hi hs
  rintro ⟨r, hr⟩
  obtain ⟨X,L,hX,hL,hbig⟩ := h3 A hi hs r.den r.den_pos
  have hden : (r.den : ℝ) * (r : ℝ) = r.num := by
    have hd : (r.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_nz
    rw [Rat.cast_def]
    field_simp
  apply hbig.not_ge
  suffices h : (↑(∑ n ∈ Finset.range X,
      (2 ^ L - (r.den * (∑ i ∈ Finset.range L, (A ∩ ↑(Nat.divisors (n + i + 1))).ncard * 2 ^ (L - (i + 1)) : ℕ)) % 2 ^ L) % 2 ^ L : ℕ) : ℝ) ≤
      8 * (r.den : ℝ) * X * (↑(Nat.log 2 X) + 1) by exact_mod_cast h
  rw [Nat.cast_sum]
  calc
    _ ≤ ∑ n ∈ Finset.range X, (r.den : ℝ) * (∑' i : ℕ, ((A ∩ ↑(Nat.divisors (n + L + i + 1))).ncard : ℝ) / 2 ^ (i + 1)) := by
      apply Finset.sum_le_sum
      intro n _
      obtain ⟨b,hb⟩ := h1 A n L
      apply gap_le _ _ (by positivity) ((2 : ℤ) ^ n * r.num - r.den * b)
      · exact mul_nonneg (Nat.cast_nonneg _) (tsum_nonneg fun i => by positivity)
      · rw [pow_add, ← hr] at hb
        simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, Int.cast_natCast]
        rw [← hden]
        linear_combination -(r.den : ℝ) * hb
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      have h := mul_le_mul_of_nonneg_left (h2 A X L hX hL) (Nat.cast_nonneg (α := ℝ) r.den)
      linarith

end OMA.R_Erdos257_erdos_257_R1_H1_R1
