import OMAReductions.R_oeis_a093811_R2_H2_R1_H2_R1

/-!
# Reduction of the finite `R2.H2` record step into rate classes

Target: `OMA.R_oeis_a093811_R2_H2_R1_H2_R1.H1`, i.e.
`∀ K, 5 ≤ K → K ≤ 15 → recordAt (10^K - 4)`.

The four hypotheses are:

* `H1`: rate-20 head bound;
* `H2`: rate-26 head bound;
* `H3`: rate-81 head bound;
* `H4`: fewer-digit bound (K = 5..15) together with the large-cofactor tail
  bound (K = 8..15).

The proof combines the three rate classes and the finite `recordAt` argument.
-/

-- Credit: @Versalkul

namespace OMA.R_oeis_a093811_R2_H2_R1_H2_R1_H1_R1

open Finset OMA.S_oeis_a093811

/-- Rate-20 (`n % 20 = 18`) small-cofactor head bound. -/
def H1 : Prop :=
  let headSum : ℕ → ℕ → ℕ := fun n Q =>
    ∑ q ∈ n.divisors with q < Q, (Nat.digits 10 (n / q)).prod
  let rate : ℕ → ℕ := fun n =>
    if n % 20 = 18 then 20
    else if n % 40 = 28 ∨ n % 40 = 36 then 26
    else 81
  ∀ K n : ℕ, 5 ≤ K → K ≤ 15 → 10 ^ (K - 1) ≤ n → n < 10 ^ K - 4 →
    rate n = 20 →
    81000 * headSum n (10 ^ 7) + 81 * 20 * 9 ^ K ≤ 94000 * 9 ^ K

/-- Rate-26 (`n % 40 = 28` or `36`) small-cofactor head bound. -/
def H2 : Prop :=
  let headSum : ℕ → ℕ → ℕ := fun n Q =>
    ∑ q ∈ n.divisors with q < Q, (Nat.digits 10 (n / q)).prod
  let rate : ℕ → ℕ := fun n =>
    if n % 20 = 18 then 20
    else if n % 40 = 28 ∨ n % 40 = 36 then 26
    else 81
  ∀ K n : ℕ, 5 ≤ K → K ≤ 15 → 10 ^ (K - 1) ≤ n → n < 10 ^ K - 4 →
    rate n = 26 →
    81000 * headSum n (10 ^ 7) + 81 * 26 * 9 ^ K ≤ 94000 * 9 ^ K

/-- Rate-81 small-cofactor head bound. -/
def H3 : Prop :=
  let headSum : ℕ → ℕ → ℕ := fun n Q =>
    ∑ q ∈ n.divisors with q < Q, (Nat.digits 10 (n / q)).prod
  let rate : ℕ → ℕ := fun n =>
    if n % 20 = 18 then 20
    else if n % 40 = 28 ∨ n % 40 = 36 then 26
    else 81
  ∀ K n : ℕ, 5 ≤ K → K ≤ 15 → 10 ^ (K - 1) ≤ n → n < 10 ^ K - 4 →
    rate n = 81 →
    81000 * headSum n (10 ^ 7) + 81 * 81 * 9 ^ K ≤ 94000 * 9 ^ K

/-- Fewer-digit bound for K = 5..15 and large-cofactor tail bound for K = 8..15. -/
def H4 : Prop :=
  let recordTail : ℕ → ℕ → ℕ := fun n j =>
    ∑ q ∈ n.divisors with 10 ^ j ≤ q, (Nat.digits 10 (n / q)).prod
  let rate : ℕ → ℕ := fun n =>
    if n % 20 = 18 then 20
    else if n % 40 = 28 ∨ n % 40 = 36 then 26
    else 81
  (∀ K : ℕ, 5 ≤ K → K ≤ 15 → ∀ n : ℕ, n < 10 ^ (K - 1) →
      81 * digitProductSum n < 94 * 9 ^ K) ∧
  (∀ K n : ℕ, 8 ≤ K → K ≤ 15 → 10 ^ (K - 1) ≤ n → n < 10 ^ K - 4 →
      1000 * recordTail n 7 < rate n * 9 ^ K)

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a093811_R2_H2_R1_H2_R1.H1 := by
  intro h1 h2 h3 h4
  let headSum : ℕ → ℕ → ℕ := fun n Q =>
    ∑ q ∈ n.divisors with q < Q, (Nat.digits 10 (n / q)).prod
  let recordTail : ℕ → ℕ → ℕ := fun n j =>
    ∑ q ∈ n.divisors with 10 ^ j ≤ q, (Nat.digits 10 (n / q)).prod
  let rate : ℕ → ℕ := fun n =>
    if n % 20 = 18 then 20
    else if n % 40 = 28 ∨ n % 40 = 36 then 26
    else 81
  dsimp only [H1] at h1
  dsimp only [H2] at h2
  dsimp only [H3] at h3
  dsimp only [H4] at h4
  obtain ⟨hfew, htail⟩ := h4
  have rate_three_cases : ∀ n : ℕ, rate n = 20 ∨ rate n = 26 ∨ rate n = 81 := by
    intro n
    dsimp [rate]
    split_ifs <;> simp
  have rate_pos : ∀ n : ℕ, 0 < rate n := by
    intro n
    rcases rate_three_cases n with h | h | h <;> omega
  have hhead :
      ∀ K n : ℕ, 5 ≤ K → K ≤ 15 → 10 ^ (K - 1) ≤ n → n < 10 ^ K - 4 →
        81000 * headSum n (10 ^ 7) + 81 * rate n * 9 ^ K ≤ 94000 * 9 ^ K := by
    intro K n hK hK15 hge hlt
    rcases rate_three_cases n with hr | hr | hr
    · rw [hr]
      exact h1 K n hK hK15 hge hlt hr
    · rw [hr]
      exact h2 K n hK hK15 hge hlt hr
    · rw [hr]
      exact h3 K n hK hK15 hge hlt hr
  have digitProductSum_split (n : ℕ) :
      digitProductSum n = headSum n (10 ^ 7) + recordTail n 7 := by
    let f : ℕ → ℕ := fun q => (Nat.digits 10 (n / q)).prod
    have total : digitProductSum n = ∑ q ∈ n.divisors, f q := by
      unfold digitProductSum
      exact (Nat.sum_divisorsAntidiagonal (fun d _ => (Nat.digits 10 d).prod)).symm.trans
        (Nat.sum_divisorsAntidiagonal' (fun d _ => (Nat.digits 10 d).prod))
    rw [total]
    dsimp [headSum, recordTail]
    have parts := Finset.sum_filter_add_sum_filter_not n.divisors
      (fun q => q < 10 ^ 7) f
    simp only [not_lt] at parts
    exact parts.symm
  have recordTail_zero_of_lt {n j : ℕ} (h : n < 10 ^ j) : recordTail n j = 0 := by
    dsimp [recordTail]
    have hempty : n.divisors.filter (fun q => 10 ^ j ≤ q) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro q hq
      simp only [Finset.mem_filter, Nat.mem_divisors] at hq
      have hqle : q ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hq.1.2) hq.1.1
      omega
    rw [hempty]
    simp
  have finite :
      ∀ K : ℕ, 5 ≤ K → K ≤ 15 → recordAt (10 ^ K - 4) := by
    intro K hK hK15
    unfold OMA.S_oeis_a093811.recordAt
    have hpow : 4 < 10 ^ K :=
      (by norm_num : (4 : ℕ) < 10 ^ 5).trans_le
        (Nat.pow_le_pow_right (by decide : 0 < 10) hK)
    refine ⟨by omega, ?_⟩
    intro m _ hmlt
    have target_lower : 94 * 9 ^ K ≤ 81 * digitProductSum (10 ^ K - 4) := by
      obtain ⟨t, rfl⟩ : ∃ t, K = t + 2 := ⟨K - 2, by omega⟩
      have fs := Digit93811.four_split t
      dsimp only at fs
      have hle : 94 * 9 ^ t ≤ digitProductSum (10 ^ (t + 2) - 4) := by omega
      calc
        94 * 9 ^ (t + 2) = 81 * (94 * 9 ^ t) := by rw [pow_add]; ring
        _ ≤ 81 * digitProductSum (10 ^ (t + 2) - 4) := Nat.mul_le_mul_left 81 hle
    have mbound : 81 * digitProductSum m < 94 * 9 ^ K := by
      by_cases hlt : m < 10 ^ (K - 1)
      · exact hfew K hK hK15 m hlt
      · have hge : 10 ^ (K - 1) ≤ m := Nat.le_of_not_gt hlt
        have hh := hhead K m hK hK15 hge hmlt
        have ht : 1000 * recordTail m 7 < rate m * 9 ^ K := by
          by_cases h8 : 8 ≤ K
          · exact htail K m h8 hK15 hge hmlt
          · have hK7 : K ≤ 7 := by omega
            have hpow7 : 10 ^ K ≤ 10 ^ 7 := Nat.pow_le_pow_right (by decide) hK7
            have hm7 : m < 10 ^ 7 := by
              have hpos4 : 4 < 10 ^ K := hpow
              omega
            rw [recordTail_zero_of_lt hm7]
            have hr : 0 < rate m := rate_pos m
            have hp : 0 < 9 ^ K := by positivity
            have : 0 < rate m * 9 ^ K := Nat.mul_pos hr hp
            omega
        have hmul : 81 * (1000 * recordTail m 7) < 81 * (rate m * 9 ^ K) :=
          Nat.mul_lt_mul_of_pos_left ht (by decide : 0 < 81)
        have hlt1 :
            81000 * headSum m (10 ^ 7) + 81000 * recordTail m 7 <
              81000 * headSum m (10 ^ 7) + 81 * rate m * 9 ^ K := by
          apply Nat.add_lt_add_left
          calc
            81000 * recordTail m 7 = 81 * (1000 * recordTail m 7) := by ring
            _ < 81 * (rate m * 9 ^ K) := hmul
            _ = 81 * rate m * 9 ^ K := by ring
        have h3' :
            81000 * headSum m (10 ^ 7) + 81000 * recordTail m 7 <
              94000 * 9 ^ K := lt_of_lt_of_le hlt1 hh
        have h4' :
            81 * (headSum m (10 ^ 7) + recordTail m 7) < 94 * 9 ^ K := by
          apply Nat.lt_of_mul_lt_mul_left (a := 1000)
          calc
            1000 * (81 * (headSum m (10 ^ 7) + recordTail m 7)) =
                81000 * (headSum m (10 ^ 7) + recordTail m 7) := by ring
            _ = 81000 * headSum m (10 ^ 7) + 81000 * recordTail m 7 := by ring
            _ < 94000 * 9 ^ K := h3'
            _ = 1000 * (94 * 9 ^ K) := by ring
        rw [digitProductSum_split]
        exact h4'
    have hmul : 81 * digitProductSum m < 81 * digitProductSum (10 ^ K - 4) :=
      lt_of_lt_of_le mbound target_lower
    exact Nat.lt_of_mul_lt_mul_left hmul
  intro K hK hK15
  exact finite K hK hK15

end OMA.R_oeis_a093811_R2_H2_R1_H2_R1_H1_R1
