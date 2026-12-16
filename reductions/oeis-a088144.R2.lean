import OMAStatements.S_oeis_a088144

-- Credit: @MBimrose
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a088144.R2: Sum of primitive roots of n-th prime.

Unlike R1 (which only renamed the two conjuncts of `main`), this split follows the
actual proof strategy of Moree (2003) / Hildebrand (1989) / Mirsky (1949):

* H1 is **Mirsky's theorem** (1949, published, unconditional): the primes `p` with
  `p - 1` squarefree have density Artin's constant `A`. This is known mathematics.
* H2 is the **fixed-shift Möbius cancellation** `∑_{p ≤ x} μ(p-1) = o(π(x))`, the
  folklore conjecture of Hildebrand (1989). It is the only open input; the recent
  literature (Lichtman, Q. J. Math. 2022) proves it on average over shifts.

The bridge proved below is real arithmetic on the two class counts: with
`n₊ = #{p ≤ x : μ(p-1) = 1}`, `n₋ = #{p ≤ x : μ(p-1) = -1}` and
`S = ∑_{p ≤ x} μ(p-1) = n₊ - n₋`, one has `2 n₊ = (n₊ + n₋) + S` and
`2 n₋ = (n₊ + n₋) - S`, so `n₊/(x/log x)` and `n₋/(x/log x)` are `(H1 ± H2)/2`.
-/

namespace OMA.R_oeis_a088144_R2

open Filter Topology

open OMA.S_oeis_a088144

/-- Step H1 (Mirsky 1949, known and unconditional): the classes `μ(p-1) = ±1` together
have density the Artin constant. -/
def H1 : Prop :=
  Tendsto (fun x : ℝ =>
      ((primeMoebiusCount 1 x + primeMoebiusCount (-1) x : ℕ) : ℝ) / (x / Real.log x))
    atTop (𝓝 artinConstant)

/-- Step H2 (Hildebrand 1989, folklore, open in the fixed shift): the signed Möbius sum
over shifted primes is negligible against `x / log x`. -/
def H2 : Prop :=
  Tendsto (fun x : ℝ =>
      (((∑ p ∈ (Finset.range (Nat.floor x + 1)).filter Nat.Prime,
          ArithmeticFunction.moebius (p - 1)) : ℤ) : ℝ) / (x / Real.log x))
    atTop (𝓝 0)

/-- The count of a class as a sum of indicators over the primes `p ≤ ⌊x⌋`. -/
lemma primeMoebiusCount_eq_sum (c : ℤ) (x : ℝ) :
    primeMoebiusCount c x
      = ∑ p ∈ (Finset.range (Nat.floor x + 1)).filter Nat.Prime,
          if ArithmeticFunction.moebius (p - 1) = c then 1 else 0 := by
  rw [primeMoebiusCount, ← Finset.filter_filter, Finset.card_filter]

/-- The signed sum is the difference of the two class counts. -/
lemma moebiusShiftSum_eq (x : ℝ) :
    (∑ p ∈ (Finset.range (Nat.floor x + 1)).filter Nat.Prime,
        ArithmeticFunction.moebius (p - 1))
      = ((primeMoebiusCount 1 x : ℕ) : ℤ) - ((primeMoebiusCount (-1) x : ℕ) : ℤ) := by
  rw [primeMoebiusCount_eq_sum (1 : ℤ) x, primeMoebiusCount_eq_sum (-1 : ℤ) x]
  push_cast
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl ?_
  intro p _
  rcases ArithmeticFunction.moebius_eq_or (p - 1) with h | h | h <;> simp [h]

/-- `2 n₊ = (n₊ + n₋) + S`. -/
lemma two_mul_pos_count (x : ℝ) :
    (2 : ℝ) * (primeMoebiusCount 1 x : ℝ)
      = ((primeMoebiusCount 1 x + primeMoebiusCount (-1) x : ℕ) : ℝ)
        + (((∑ p ∈ (Finset.range (Nat.floor x + 1)).filter Nat.Prime,
            ArithmeticFunction.moebius (p - 1)) : ℤ) : ℝ) := by
  have hT : ((primeMoebiusCount 1 x + primeMoebiusCount (-1) x : ℕ) : ℝ)
      = (primeMoebiusCount 1 x : ℝ) + (primeMoebiusCount (-1) x : ℝ) := by
    push_cast
    ring
  have hS : (((∑ p ∈ (Finset.range (Nat.floor x + 1)).filter Nat.Prime,
        ArithmeticFunction.moebius (p - 1)) : ℤ) : ℝ)
      = (primeMoebiusCount 1 x : ℝ) - (primeMoebiusCount (-1) x : ℝ) := by
    rw [moebiusShiftSum_eq]
    push_cast
    ring
  rw [hT, hS]
  ring

/-- `2 n₋ = (n₊ + n₋) - S`. -/
lemma two_mul_neg_count (x : ℝ) :
    (2 : ℝ) * (primeMoebiusCount (-1) x : ℝ)
      = ((primeMoebiusCount 1 x + primeMoebiusCount (-1) x : ℕ) : ℝ)
        - (((∑ p ∈ (Finset.range (Nat.floor x + 1)).filter Nat.Prime,
            ArithmeticFunction.moebius (p - 1)) : ℤ) : ℝ) := by
  have hT : ((primeMoebiusCount 1 x + primeMoebiusCount (-1) x : ℕ) : ℝ)
      = (primeMoebiusCount 1 x : ℝ) + (primeMoebiusCount (-1) x : ℝ) := by
    push_cast
    ring
  have hS : (((∑ p ∈ (Finset.range (Nat.floor x + 1)).filter Nat.Prime,
        ArithmeticFunction.moebius (p - 1)) : ℤ) : ℝ)
      = (primeMoebiusCount 1 x : ℝ) - (primeMoebiusCount (-1) x : ℝ) := by
    rw [moebiusShiftSum_eq]
    push_cast
    ring
  rw [hT, hS]
  ring

/-- Halving a limit: if `2 f = T + S`, `T → A` and `S → 0`, then `f → A / 2`. -/
lemma tendsto_half {A : ℝ} {f T S : ℝ → ℝ}
    (hT : Tendsto T atTop (𝓝 A)) (hS : Tendsto S atTop (𝓝 0))
    (h : ∀ᶠ x in atTop, 2 * f x = T x + S x) :
    Tendsto f atTop (𝓝 (A / 2)) := by
  have hsum : Tendsto (fun x => (T x + S x) / 2) atTop (𝓝 ((A + 0) / 2)) :=
    (hT.add hS).div_const 2
  have hc : (fun x => (T x + S x) / 2) =ᶠ[atTop] f := by
    filter_upwards [h] with x hx
    rw [← hx]
    ring
  have := hsum.congr' hc
  simpa using this

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a088144.main := by
  intro h1 h2
  have hx : ∀ᶠ x : ℝ in atTop, x / Real.log x ≠ 0 := by
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
    have hx0 : x ≠ 0 := by linarith
    have hl : Real.log x ≠ 0 := ne_of_gt (Real.log_pos (by linarith))
    exact div_ne_zero hx0 hl
  constructor
  · refine tendsto_half (A := artinConstant)
      (T := fun x => ((primeMoebiusCount 1 x + primeMoebiusCount (-1) x : ℕ) : ℝ)
        / (x / Real.log x))
      (S := fun x => (((∑ p ∈ (Finset.range (Nat.floor x + 1)).filter Nat.Prime,
        ArithmeticFunction.moebius (p - 1)) : ℤ) : ℝ) / (x / Real.log x)) h1 h2 ?_
    filter_upwards [hx] with x hd
    calc 2 * ((primeMoebiusCount 1 x : ℝ) / (x / Real.log x))
        = (2 * (primeMoebiusCount 1 x : ℝ)) / (x / Real.log x) := by rw [mul_div_assoc]
      _ = (((primeMoebiusCount 1 x + primeMoebiusCount (-1) x : ℕ) : ℝ)
            + (((∑ p ∈ (Finset.range (Nat.floor x + 1)).filter Nat.Prime,
              ArithmeticFunction.moebius (p - 1)) : ℤ) : ℝ)) / (x / Real.log x) := by
            rw [two_mul_pos_count x]
      _ = ((primeMoebiusCount 1 x + primeMoebiusCount (-1) x : ℕ) : ℝ) / (x / Real.log x)
            + (((∑ p ∈ (Finset.range (Nat.floor x + 1)).filter Nat.Prime,
              ArithmeticFunction.moebius (p - 1)) : ℤ) : ℝ) / (x / Real.log x) := by
            rw [add_div]
  · refine tendsto_half (A := artinConstant)
      (T := fun x => ((primeMoebiusCount 1 x + primeMoebiusCount (-1) x : ℕ) : ℝ)
        / (x / Real.log x))
      (S := fun x => -((((∑ p ∈ (Finset.range (Nat.floor x + 1)).filter Nat.Prime,
        ArithmeticFunction.moebius (p - 1)) : ℤ) : ℝ) / (x / Real.log x))) h1 ?_ ?_
    · simpa using h2.neg
    · filter_upwards [hx] with x hd
      calc 2 * ((primeMoebiusCount (-1) x : ℝ) / (x / Real.log x))
          = (2 * (primeMoebiusCount (-1) x : ℝ)) / (x / Real.log x) := by rw [mul_div_assoc]
        _ = (((primeMoebiusCount 1 x + primeMoebiusCount (-1) x : ℕ) : ℝ)
              - (((∑ p ∈ (Finset.range (Nat.floor x + 1)).filter Nat.Prime,
                ArithmeticFunction.moebius (p - 1)) : ℤ) : ℝ)) / (x / Real.log x) := by
              rw [two_mul_neg_count x]
        _ = ((primeMoebiusCount 1 x + primeMoebiusCount (-1) x : ℕ) : ℝ) / (x / Real.log x)
              + (-(((∑ p ∈ (Finset.range (Nat.floor x + 1)).filter Nat.Prime,
                ArithmeticFunction.moebius (p - 1)) : ℤ) : ℝ)) / (x / Real.log x) := by
              rw [sub_eq_add_neg, add_div]
        _ = ((primeMoebiusCount 1 x + primeMoebiusCount (-1) x : ℕ) : ℝ) / (x / Real.log x)
              + -((((∑ p ∈ (Finset.range (Nat.floor x + 1)).filter Nat.Prime,
                ArithmeticFunction.moebius (p - 1)) : ℤ) : ℝ) / (x / Real.log x)) := by
              rw [neg_div]

end OMA.R_oeis_a088144_R2
