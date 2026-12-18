import OMAStatements.S_oeis_a068912

/-!
# Bounded walks on [-3, 3] (OEIS A068912)

Peter Luschny proposed the floor formula and Herbert Kociemba proved it.
Source: https://oeis.org/A068912
Left to Solve (https://lefttosolve.com), Apache-2.0.
Copyright 2026 Guillaume Baud and the Left to Solve contributors.
Statement by @mbilenko03 (#18020), first proof by @eliayousf (#24452),
shortened by @1-13rm0d (#222992) in lefttosolve2/open-math-agents.
Modified by @science-prince. Sum indicators and propagate the floor error directly.
-/

open OMA.S_oeis_a068912
open scoped Classical

private def fits (x : ℤ) {n : ℕ} (w : Fin n → Bool) : Prop :=
  ∀ k : Fin (n + 1), -3 ≤ x + partialSum w k.val ∧ x + partialSum w k.val ≤ 3

private noncomputable def W (n : ℕ) (x : ℤ) : ℝ :=
  ∑ w : Fin n → Bool, if fits x w then 1 else 0

private lemma nextW (n : ℕ) (x : ℤ) (hx : -3 ≤ x ∧ x ≤ 3) :
    W (n + 1) x = W n (x + 1) + W n (x - 1) := by
  have h (b : Bool) (w : Fin n → Bool) : fits x (Fin.cons b w) ↔ fits (x + step b) w := by
    have e (k : ℕ) : partialSum (Fin.cons b w) (k + 1) = step b + partialSum w k := by
      simp [partialSum, Fin.sum_univ_succ]
    rw [fits, Fin.forall_fin_succ]
    simp only [Fin.val_succ, e]
    simp [fits, partialSum, hx, add_assoc]
  rw [W, ← Equiv.sum_comp (Fin.consEquiv fun _ : Fin (n + 1) => Bool),
    Fintype.sum_prod_type, Fintype.sum_bool]
  change (∑ w : Fin n → Bool, if fits x (Fin.cons true w) then (1 : ℝ) else 0) +
    (∑ w : Fin n → Bool, if fits x (Fin.cons false w) then (1 : ℝ) else 0) = _
  simp [h, W, step, sub_eq_add_neg]

private lemma outside (n : ℕ) (x : ℤ) (hx : ¬ (-3 ≤ x ∧ x ≤ 3)) : W n x = 0 := by
  simp [W, fits, Fin.forall_fin_succ, partialSum, hx]

private lemma grow (n : ℕ) : luschny (n + 2) = (2 + √2) * luschny n := by
  have e : ((n + 2 : ℕ) : ℝ) / 2 = n / (2 : ℝ) + 1 := by push_cast; ring
  rw [luschny, e, Real.rpow_add (by unfold r; positivity), Real.rpow_one, pow_add, luschny]
  unfold r
  ring

private lemma first : luschny 1 = 1 + √2 := by
  have h : 0 ≤ 1 + r := by unfold r; positivity
  rw [luschny, Nat.cast_one, ← Real.sqrt_eq_rpow, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2),
    pow_one]
  calc
    _ = √2 * (1 + r) / 2 := by linear_combination (√2 / 2) * Real.sq_sqrt h
    _ = _ := by unfold r; nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

-- The side count determines the next centre count. Its relation to the
-- main term makes the rounding error contract every two steps.
private lemma model (n : ℕ) :
    W n 2 + W n (-2) = √2 * (2 * luschny n - W n 0) ∧
    luschny n - W n 0 ∈ Set.Ico (0 : ℝ) 1 := by
  have sq : √2 ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  have hp := Real.sqrt_nonneg (2 : ℝ)
  have init (x : ℤ) (hx : -3 ≤ x ∧ x ≤ 3) : W 0 x = 1 := by
    simp [W, fits, partialSum, hx]
  induction n using Nat.twoStepInduction with
  | zero =>
    simp (disch := decide) [init, luschny, r, Set.mem_Ico]
    exact ⟨by nlinarith, by nlinarith, by nlinarith⟩
  | one =>
    simp (disch := decide) [first, nextW, init, Set.mem_Ico]
    repeat' apply And.intro
    all_goals nlinarith
  | more n ih _ =>
    have step2 : W (n + 2) 0 = 2 * W n 0 + (W n 2 + W n (-2)) ∧
        W (n + 2) 2 + W (n + 2) (-2) = 2 * W n 0 + 2 * (W n 2 + W n (-2)) := by
      simp (disch := decide) only [nextW, Int.reduceAdd, Int.reduceSub, outside]
      constructor <;> ring
    rw [step2.1, step2.2, grow, ih.1]
    constructor
    · linear_combination -W n 0 * sq
    · rw [show (2 + √2) * luschny n - (2 * W n 0 + √2 * (2 * luschny n - W n 0)) =
          (2 - √2) * (luschny n - W n 0) by ring]
      exact ⟨mul_nonneg (by nlinarith) ih.2.1,
        (mul_le_of_le_one_left ih.2.1 (by nlinarith)).trans_lt ih.2.2⟩

theorem OMA.solution : type_of% @OMA.S_oeis_a068912.main := by
  intro n
  have h : W n 0 = a n := by simp [W, a, fits, stays]
  obtain ⟨lo, hi⟩ := (model n).2
  symm
  apply Int.floor_eq_iff.mpr
  push_cast
  rw [← h]
  constructor <;> linarith
