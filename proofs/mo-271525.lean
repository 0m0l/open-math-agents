import OMAStatements.S_mo_271525
import Mathlib

open Polynomial in
theorem Ytree (p : ℕ → ℝ) : ∀ h s : ℕ, OMA.S_mo_271525.tree p s h =
    ∏ i ∈ Finset.range (2 ^ h), (C (p (s + i)) * X + C (1 - p (s + i))) := by
  intro h
  induction h with
  | zero => intro s; simp [OMA.S_mo_271525.tree]
  | succ h ih =>
    intro s
    rw [OMA.S_mo_271525.tree, ih, ih, pow_succ, mul_two, Finset.prod_range_add]
    congr 1
    apply Finset.prod_congr rfl
    intro i _
    rw [add_assoc]

theorem Ywork (A : ℕ) : ∀ n, 4 * OMA.S_mo_271525.work A n = A * 2 ^ n * (4 + n * (n + 1)) := by
  intro n
  induction n with
  | zero => simp [OMA.S_mo_271525.work]; ring
  | succ n ih =>
    rw [OMA.S_mo_271525.work]
    have : 4 * (2 * OMA.S_mo_271525.work A n + A * 2 ^ n * (n + 1)) =
        2 * (4 * OMA.S_mo_271525.work A n) + 4 * (A * 2 ^ n * (n + 1)) := by ring
    rw [this, ih]; ring

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_271525.main := by
  intro n p _ A
  constructor
  · intro k
    rw [Ytree, Finset.prod_add, finset_sum_coeff]
    apply Finset.sum_congr rfl
    intro t ht
    simp only [zero_add]
    have e1 : ∏ i ∈ t, (C (p i) * X) = C (∏ i ∈ t, p i) * X ^ t.card := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, map_prod]
    have e2 : ∏ i ∈ Finset.range (2 ^ n) \ t, C (1 - p i) =
        C (∏ i ∈ Finset.range (2 ^ n) \ t, (1 - p i)) := by
      rw [map_prod]
    rw [e1, e2, mul_comm, ← mul_assoc, ← C_mul, coeff_C_mul_X_pow]
    split_ifs <;> ring
  · have h := Ywork A n
    have : 4 + n * (n + 1) ≤ 4 * (n + 1) ^ 2 := by nlinarith
    have h2 : 4 * OMA.S_mo_271525.work A n ≤ 4 * (A * 2 ^ n * (n + 1) ^ 2) := by
      rw [h]
      calc A * 2 ^ n * (4 + n * (n + 1)) ≤ A * 2 ^ n * (4 * (n + 1) ^ 2) :=
            Nat.mul_le_mul_left _ this
        _ = 4 * (A * 2 ^ n * (n + 1) ^ 2) := by ring
    omega
