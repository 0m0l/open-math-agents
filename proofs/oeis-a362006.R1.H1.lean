import OMAReductions.R_oeis_a362006_R1
import Mathlib

/-!
# A362006, finite range `1 ≤ n ≤ 100` (step `oeis-a362006.R1.H1`)

Take `m = 3n`. With `P n 0 = 1`, `P n (k+1) = (k+1) * P n k + n^(k+1)` we have
`∑_{k ≤ K} n^k / k! = P n K / K!`, so the partial sum is an explicit rational.
Its floor `F = P n (3n) / (3n)!` is also the floor of `e^n`:
`F ≤ S ≤ e^n` (`Real.sum_le_exp_of_nonneg`) and, for `n ∉ {1, 8}`,
`e^n ≤ S + (e/3)^(3n)/2 < S + (2.7182818286/3)^(3n)/2 < F + 1`
(the tail bound `exp_sub_taylor_3n_le` of the reduction, `Real.exp_one_lt_d9`, and a
`decide +kernel` check in natural numbers). For `n = 1` and `n = 8` the bounds
`2.7182818283 < e < 2.7182818286` alone pin down `⌊e^n⌋`.
-/

namespace OMA.P_oeis_a362006_R1_H1

/-- `P n K = K! * ∑_{k ≤ K} n^k / k!`. -/
def P (n : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => (k + 1) * P n k + n ^ (k + 1)

/-- The natural-number form of `S + (2.7182818286/3)^(3n)/2 < F + 1`. -/
def chk (n : ℕ) : Bool :=
  let D := Nat.factorial (3 * n)
  let Q := P n (3 * n)
  let B := (3 * 10 ^ 10) ^ (3 * n)
  let A := 27182818286 ^ (3 * n)
  decide (Q * 2 * B + D * A < (Q / D + 1) * D * 2 * B)

theorem chk_all : ∀ n < 101, 2 ≤ n → n ≠ 8 → chk n = true := by
  decide +kernel

lemma sum_eq (n K : ℕ) :
    ∑ k ∈ Finset.range (K + 1), (n : ℝ) ^ k / (Nat.factorial k : ℝ) =
      (P n K : ℝ) / (Nat.factorial K : ℝ) := by
  induction K with
  | zero => simp [P]
  | succ K ih =>
    rw [Finset.sum_range_succ, ih, P, Nat.factorial_succ]
    have hK : (0 : ℝ) < (Nat.factorial K : ℝ) := by positivity
    push_cast
    field_simp

lemma floor_of_bounds (x : ℝ) (Q D : ℕ) (hD : 0 < D)
    (hle : (Q : ℝ) / D ≤ x) (hlt : x < ((Q / D : ℕ) : ℝ) + 1) :
    ⌊x⌋ = ⌊(Q : ℝ) / D⌋ := by
  have hDr : (0 : ℝ) < D := by exact_mod_cast hD
  have hlo : ((Q / D : ℕ) : ℝ) ≤ (Q : ℝ) / D := by
    rw [le_div_iff₀ hDr]
    exact_mod_cast Nat.div_mul_le_self Q D
  have hhi : (Q : ℝ) / D < ((Q / D : ℕ) : ℝ) + 1 := by
    rw [div_lt_iff₀ hDr]
    have := Nat.lt_div_mul_add (a := Q) hD
    have h2 : (Q : ℝ) < ((Q / D : ℕ) : ℝ) * D + D := by exact_mod_cast this
    linarith
  have e1 : ⌊x⌋ = ((Q / D : ℕ) : ℤ) := by
    rw [Int.floor_eq_iff, Int.cast_natCast]
    constructor <;> linarith
  have e2 : ⌊(Q : ℝ) / D⌋ = ((Q / D : ℕ) : ℤ) := by
    rw [Int.floor_eq_iff, Int.cast_natCast]
    constructor <;> linarith
  rw [e1, e2]

/-- Turn the natural-number check into the real inequality. -/
lemma real_of_chk (n : ℕ) (h : chk n = true) :
    (P n (3 * n) : ℝ) / (Nat.factorial (3 * n) : ℝ) +
        (1 / 2 : ℝ) * ((2.7182818286 : ℝ) / 3) ^ (3 * n) <
      ((P n (3 * n) / Nat.factorial (3 * n) : ℕ) : ℝ) + 1 := by
  simp only [chk, decide_eq_true_eq] at h
  set D := Nat.factorial (3 * n)
  set Q := P n (3 * n)
  set F := Q / D
  have hD : (0 : ℝ) < D := by exact_mod_cast Nat.factorial_pos _
  have hB : (0 : ℝ) < ((3 * 10 ^ 10) ^ (3 * n) : ℕ) := by positivity
  have hU : ((2.7182818286 : ℝ) / 3) ^ (3 * n) =
      ((27182818286 ^ (3 * n) : ℕ) : ℝ) / ((3 * 10 ^ 10) ^ (3 * n) : ℕ) := by
    push_cast
    rw [← div_pow]
    norm_num
  rw [hU]
  have hr : (Q : ℝ) * 2 * ((3 * 10 ^ 10) ^ (3 * n) : ℕ) + D * ((27182818286 ^ (3 * n) : ℕ) : ℝ) <
      ((F : ℝ) + 1) * D * 2 * ((3 * 10 ^ 10) ^ (3 * n) : ℕ) := by
    exact_mod_cast h
  rw [div_add' _ _ _ hD.ne', div_lt_iff₀ hD]
  rw [show (1 / 2 : ℝ) * (((27182818286 ^ (3 * n) : ℕ) : ℝ) / ((3 * 10 ^ 10) ^ (3 * n) : ℕ)) * D
      = (D * ((27182818286 ^ (3 * n) : ℕ) : ℝ)) / (2 * ((3 * 10 ^ 10) ^ (3 * n) : ℕ)) by ring]
  have h2B : (0 : ℝ) < 2 * ((3 * 10 ^ 10) ^ (3 * n) : ℕ) := by positivity
  have key : (Q : ℝ) + D * ((27182818286 ^ (3 * n) : ℕ) : ℝ) / (2 * ((3 * 10 ^ 10) ^ (3 * n) : ℕ))
      < ((F : ℝ) + 1) * D := by
    rw [← sub_pos]
    have : ((F : ℝ) + 1) * D - ((Q : ℝ) + D * ((27182818286 ^ (3 * n) : ℕ) : ℝ) /
        (2 * ((3 * 10 ^ 10) ^ (3 * n) : ℕ))) =
        (((F : ℝ) + 1) * D * 2 * ((3 * 10 ^ 10) ^ (3 * n) : ℕ) -
          ((Q : ℝ) * 2 * ((3 * 10 ^ 10) ^ (3 * n) : ℕ) + D * ((27182818286 ^ (3 * n) : ℕ) : ℝ))) /
        (2 * ((3 * 10 ^ 10) ^ (3 * n) : ℕ)) := by
      field_simp
    rw [this]
    exact div_pos (by linarith) h2B
  linarith

end OMA.P_oeis_a362006_R1_H1

open OMA.P_oeis_a362006_R1_H1 in
theorem OMA.solution : OMA.R_oeis_a362006_R1.H1 := by
  intro n hn1 hn100
  refine ⟨3 * n, le_rfl, ?_⟩
  rw [sum_eq]
  have hle : (P n (3 * n) : ℝ) / (Nat.factorial (3 * n) : ℝ) ≤ Real.exp n := by
    rw [← sum_eq]
    exact Real.sum_le_exp_of_nonneg (by positivity) _
  apply floor_of_bounds _ _ _ (Nat.factorial_pos _) hle
  by_cases h18 : n = 1 ∨ n = 8
  · have hU : Real.exp n < (2.7182818286 : ℝ) ^ n := by
      rw [← Real.exp_one_pow]
      exact pow_lt_pow_left₀ Real.exp_one_lt_d9 (Real.exp_pos 1).le (by omega)
    rcases h18 with rfl | rfl
    · have hc : (2.7182818286 : ℝ) ^ (1 : ℕ) <
          ((P 1 (3 * 1) / Nat.factorial (3 * 1) : ℕ) : ℝ) + 1 := by
        norm_num [P, Nat.factorial]
      exact hU.trans hc
    · have hc : (2.7182818286 : ℝ) ^ (8 : ℕ) <
          ((P 8 (3 * 8) / Nat.factorial (3 * 8) : ℕ) : ℝ) + 1 := by
        norm_num [P, Nat.factorial]
      exact hU.trans hc
  · have h18' := not_or.mp h18
    have hc := real_of_chk n (chk_all n (by omega) (by omega) h18'.2)
    have htail := OMA.R_oeis_a362006_R1.exp_sub_taylor_3n_le n hn1
    rw [sum_eq] at htail
    have hpow : (Real.exp 1 / 3) ^ (3 * n) ≤ ((2.7182818286 : ℝ) / 3) ^ (3 * n) := by
      apply pow_le_pow_left₀ (by positivity)
      have := Real.exp_one_lt_d9
      linarith
    linarith
