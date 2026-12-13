import OMAStatements.S_oeis_a331944

/-!
A331944 (Hugo Pfoertner, conjectures by Colin Barker).
The previous proofs (#31706, #113169) compared coefficients of the full
series, computing through distance 13. We keep the adjacent-window
subtraction but separate off the expected cost of the final 1–6 squares. The scaled
excess then has numerator X^7. Its residue also rules out exact equality
with the linear approximation.

For the related first-passage asymptotic, see Matthew M. Conroy,
A Collection of Dice Problems, problem 31. At distance d > 6 it takes
on average E(d) - 6 rolls to reach or exceed d - 6. Here the error bound
comes from an invariant of the six-term average and holds at every d ≥ 1.
-/

namespace ExactDie
open OMA.S_oeis_a331944

lemma near (n : ℕ) (h : n < 6) : E (n + 1) = 6 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [E]
    have small (i : ℕ) (hi : 0 < i) (hi' : i ≤ n) : E i = 6 := by
      simpa [Nat.sub_add_cancel hi] using ih (i - 1) (by omega) (by omega)
    have zero : E 0 = 0 := by rw [E]
    interval_cases n <;> norm_num [Finset.sum_range_succ, zero, small]

lemma step (n : ℕ) : 6 * E (n + 6) =
    6 + E n + E (n + 1) + E (n + 2) + E (n + 3) + E (n + 4) + E (n + 5) := by
  rw [show n + 6 = (n + 5) + 1 by omega, E]
  simp (disch := omega) [Finset.sum_range_succ]
  ring

-- Subtract the affine trend. The six-term moving average preserves a weighted sum.
noncomputable def err (n : ℕ) : ℚ := E (n + 1) - (6 * (n + 1) + 100) / 21

lemma mean (n : ℕ) : 6 * err (n + 6) =
    err n + err (n + 1) + err (n + 2) + err (n + 3) + err (n + 4) + err (n + 5) := by
  have h := step (n + 1)
  unfold err
  push_cast
  simp only [Nat.add_assoc, Nat.reduceAdd] at *
  linarith

lemma balance (n : ℕ) : err n + 2 * err (n + 1) + 3 * err (n + 2) +
    4 * err (n + 3) + 5 * err (n + 4) + 6 * err (n + 5) = 0 := by
  induction n with
  | zero => norm_num [err, near]
  | succ n ih =>
    simp only [Nat.add_assoc, Nat.reduceAdd]
    linarith [mean n]

-- Eliminate the newest term using balance. The geometric bound obeys
-- exactly the resulting positive recurrence with weights 5,4,3,2,1 over 36.
theorem estimate (n : ℕ) : |err n| ≤ 6 / 5 * (5 / 6) ^ n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases h : n < 6
    · interval_cases n <;> norm_num [err, near]
    obtain ⟨j, rfl⟩ : ∃ j, n = j + 6 := ⟨n - 6, by omega⟩
    have bound (i : ℕ) (hi : i < 6) := abs_le.mp (ih (j + i) (by omega))
    have b0 := bound 0 (by decide)
    have b1 := bound 1 (by decide)
    have b2 := bound 2 (by decide)
    have b3 := bound 3 (by decide)
    have b4 := bound 4 (by decide)
    norm_num [pow_add] at b0 b1 b2 b3 b4 ⊢
    rw [abs_le]
    constructor <;> linarith [mean j, balance j]

-- Separate the six-roll plateau from the excess. The latter starts at
-- distance 7, so its scaling can be geometric all the way back to 1.
noncomputable def extra (n : ℕ) : ℚ := if n = 0 then 0 else (E n - 6) * 6 ^ n / 6 ^ 7
def plateau (n : ℕ) : ℚ := if n = 0 then 0 else 6 * 6 ^ (n - 7)

lemma start (n : ℕ) (h : n ≤ 6) : extra n = 0 := by
  cases n with
  | zero => simp [extra]
  | succ k => simp [extra, near k (by omega)]

lemma impulse : extra 7 = 1 := by
  have h := step 1
  norm_num [near] at h
  norm_num [extra]
  linarith

lemma excess (n : ℕ) (hn : 0 < n) : extra (n + 7) = 7 * extra (n + 6) - 46656 * extra n := by
  have h := step (n + 1)
  simp only [Nat.add_assoc, Nat.reduceAdd] at h
  have lag : E (n + 7) = (7 * E (n + 6) - E n) / 6 := by linarith [step n]
  simp [extra, hn.ne', lag, pow_add]
  ring

lemma decompose (n : ℕ) : (if n = 0 then 0 else a n) = plateau n + extra n := by
  by_cases h : n < 7
  · rw [start n (by omega)]
    interval_cases n <;> norm_num [a, near, plateau]
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 7 := ⟨n - 7, by omega⟩
  have ceiling : ⌈(6 : ℚ) ^ (((k + 7 : ℕ) : ℤ) - 7)⌉ = 6 ^ k := by
    rw [show ((k + 7 : ℕ) : ℤ) - 7 = k by omega, zpow_natCast,
      show (6 : ℚ) ^ k = ((6 ^ k : ℤ) : ℚ) by norm_num, Int.ceil_intCast]
  unfold a
  rw [ceiling]
  simp [plateau, extra, pow_add]
  ring

-- The excess has an integer numerator congruent to 1 modulo 6
-- from distance 7 onward. In particular the affine trend is never exact.
lemma residue (n : ℕ) : ∃ t : ℤ, extra n = t ∧ (7 ≤ n → t % 6 = 1) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases h : n ≤ 6
    · exact ⟨0, by simpa using start n h, by omega⟩
    by_cases h7 : n = 7
    · subst n
      exact ⟨1, by simpa using impulse, by omega⟩
    obtain ⟨j, rfl⟩ : ∃ j, n = j + 7 := ⟨n - 7, by omega⟩
    obtain ⟨a, ha, ra⟩ := ih (j + 6) (by omega)
    obtain ⟨b, hb, _⟩ := ih j (by omega)
    refine ⟨7 * a - 46656 * b, ?_, by omega⟩
    rw [excess j (by omega), ha, hb]
    push_cast
    rfl

theorem neverExact (n : ℕ) : err n ≠ 0 := by
  by_cases h : n < 6
  · interval_cases n <;> norm_num [err, near]
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 6 := ⟨n - 6, by omega⟩
  obtain ⟨t, ht, rt⟩ := residue (k + 7)
  intro he
  simp only [err, Nat.add_assoc, Nat.reduceAdd, sub_eq_zero] at he
  have eq : (21 : ℚ) * t = 2 * ((3 * (k : ℚ) + 8) * 6 ^ k) := by
    rw [← ht]
    simp [extra, he, pow_add]
    ring
  have parity : 21 * t = 2 * ((3 * (k : ℤ) + 8) * 6 ^ k) := by exact_mod_cast eq
  omega

/-- A uniform, strictly nonzero error for the unscaled expected roll count. -/
theorem exactLanding (d : ℕ) (hd : 1 ≤ d) :
    let δ := E d - (6 * (d : ℚ) + 100) / 21
    0 < |δ| ∧ |δ| ≤ 6 / 5 * (5 / 6) ^ (d - 1) := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  simpa [err] using And.intro (abs_pos.mpr (neverExact n)) (estimate n)

open PowerSeries

-- The excess has a one-term numerator: the single extra roll at 7.
lemma excessGF : mk extra * (1 - 7 * X + 46656 * X ^ 7) = X ^ 7 := by
  have h : mk extra - C 7 * (mk extra * X ^ 1) + C 46656 * (mk extra * X ^ 7) = X ^ 7 := by
    ext n
    simp only [map_add, map_sub, coeff_C_mul, coeff_mul_X_pow', coeff_mk, coeff_X_pow]
    by_cases hn : n ≤ 7
    · interval_cases n <;> norm_num [start, impulse]
    obtain ⟨j, rfl⟩ : ∃ j, n = j + 7 := ⟨n - 7, by omega⟩
    simp (disch := omega) [show j ≠ 0 by omega, excess j (by omega)]
  simp only [map_ofNat] at h
  linear_combination h

lemma plateauGF : mk plateau * (1 - 6 * X) =
    6 * X - 30 * (X ^ 2 + X ^ 3 + X ^ 4 + X ^ 5 + X ^ 6 + X ^ 7) := by
  have h : mk plateau - C 6 * (mk plateau * X ^ 1) =
      C 6 * X ^ 1 - C 30 * (X ^ 2 + X ^ 3 + X ^ 4 + X ^ 5 + X ^ 6 + X ^ 7) := by
    ext n
    simp only [map_add, map_sub, coeff_C_mul, coeff_mul_X_pow', coeff_mk, coeff_X_pow]
    by_cases hn : n ≤ 7
    · interval_cases n <;> norm_num [plateau]
    obtain ⟨j, rfl⟩ : ∃ j, n = j + 8 := ⟨n - 8, by omega⟩
    simp (disch := omega) [plateau, pow_succ]
    ring
  simp only [map_ofNat] at h
  linear_combination h

end ExactDie

open PowerSeries OMA.S_oeis_a331944 ExactDie

theorem OMA.solution : type_of% @OMA.S_oeis_a331944.main := by
  constructor
  · have split : mk (fun n => if n = 0 then (0 : ℚ) else a n) = mk plateau + mk extra := by
      ext n
      simpa using decompose n
    rw [split]
    linear_combination excessGF +
      (1 - X - 6 * X ^ 2 - 36 * X ^ 3 - 216 * X ^ 4 - 1296 * X ^ 5 - 7776 * X ^ 6) * plateauGF
  · intro n hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 14 := ⟨n - 14, by omega⟩
    have eval (j : ℕ) : a (j + 7) = 6 * 6 ^ j + extra (j + 7) := by
      simpa [plateau] using decompose (j + 7)
    rw [show k + 14 - 1 = (k + 6) + 7 by omega, show k + 14 - 7 = k + 7 by omega,
      show k + 14 = (k + 7) + 7 by omega, eval, eval, eval, excess (k + 7) (by omega)]
    simp only [pow_add, Nat.add_assoc, Nat.reduceAdd]
    ring
