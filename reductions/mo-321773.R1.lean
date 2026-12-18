import OMAStatements.S_mo_321773

/-!
Credit: @bigdegenenergy.

Reduction at the first-row period threshold 4. For sizes divisible by 8,
reduction modulo 8 (with residue zero representing the top row) shows that
every first-row hit of the top has index divisible by 4. The open remainder
splits into exponents below 3 and the higher exponents, where we can count
periods in units of 4.
-/

namespace OMA.R_mo_321773_R1

open OMA.S_mo_321773 (op period1 rows)

/-- Positive multiples of 8 have positive first-row periods divisible by 4. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → 8 ∣ n → 0 < period1 n ∧ 4 ∣ period1 n

/-- The open high-bound cases with exponents 0, 1, and 2. -/
def H2 : Prop :=
  ∀ N B : ℕ, N < 3 → 4 ≤ B → ∃ k : ℕ, B < period1 (2 ^ N * (2 * k + 1))

/-- For exponents at least 3, the open cases ask for arbitrarily large
positive multiples of four as periods, measured in units of four. -/
def H3 : Prop :=
  ∀ N q : ℕ, 3 ≤ N → 1 ≤ q →
    ∃ k j : ℕ, q < j ∧ period1 (2 ^ N * (2 * k + 1)) = 4 * j

section

private theorem rows_top {n : ℕ} (hn : 0 < n) (k y : ℕ) : rows n k n y = y := by
  induction k with
  | zero => simp [rows]
  | succ k ih =>
    have h : n - (k + 1) < n := by omega
    simpa only [rows, if_pos h] using ih

private theorem rows_stable {n k l x y : ℕ} (hkl : k ≤ l) (hx : n - k ≤ x)
    (hx0 : 0 < x) : rows n l x y = rows n k x y := by
  induction l with
  | zero =>
    obtain rfl : k = 0 := by omega
    rfl
  | succ l ih =>
    by_cases h : k ≤ l
    · have hlt : n - (l + 1) < x := by omega
      simpa only [rows, if_pos hlt] using ih h
    · obtain rfl : k = l + 1 := by omega
      rfl

private theorem rows_first_new {n k x : ℕ} (hx : x = n - (k + 1)) :
    rows n (k + 1) x 1 = x + 1 := by
  have hlt : ¬ n - (k + 1) < x := by omega
  simp only [rows, if_neg hlt, if_pos (And.intro hx (Nat.le_refl 1))]
  rfl

private theorem rows_next_new {n k x : ℕ} (hx : x = n - (k + 1)) (j : ℕ) :
    rows n (k + 1) x (j + 2) = rows n k (rows n (k + 1) x (j + 1)) (x + 1) := by
  have hlt : ¬ n - (k + 1) < x := by omega
  have h₁ : 1 ≤ j + 1 := by omega
  have h₂ : 1 ≤ j + 2 := by omega
  simp only [rows, if_neg hlt, if_pos (And.intro hx h₁), if_pos (And.intro hx h₂)]
  rfl

private theorem rows_bounds {n : ℕ} (hn : 0 < n) (k x j : ℕ) (hx : n - k ≤ x)
    (hxn : x < n) : x < rows n k x (j + 1) ∧ rows n k x (j + 1) ≤ n := by
  induction k generalizing x j with
  | zero => omega
  | succ k ih =>
    by_cases hlt : n - (k + 1) < x
    · simpa only [rows, if_pos hlt] using ih x j (by omega) hxn
    · have heq : x = n - (k + 1) := by omega
      induction j with
      | zero => rw [rows_first_new heq]; omega
      | succ j hj =>
        rw [rows_next_new heq]
        by_cases ht : rows n (k + 1) x (j + 1) = n
        · rw [ht, rows_top hn]
          omega
        · have ha := ih (rows n (k + 1) x (j + 1)) x (by omega) (by omega)
          omega

private theorem op_first {n x : ℕ} (hx : 0 < x) (hxn : x < n) :
    op n x 1 = x + 1 := by
  let k := n - (x + 1)
  have heq : x = n - (k + 1) := by dsimp [k]; omega
  unfold op
  rw [rows_stable (k := k + 1) (by omega) (by omega) hx]
  exact rows_first_new heq

private theorem op_next {n x : ℕ} (hx : 0 < x) (hxn : x < n) (j : ℕ) :
    op n x (j + 2) = op n (op n x (j + 1)) (x + 1) := by
  let k := n - (x + 1)
  have heq : x = n - (k + 1) := by dsimp [k]; omega
  have hk : k + 1 ≤ n := by dsimp [k]; omega
  have hkx : n - k = x + 1 := by dsimp [k]; omega
  have hacc := rows_bounds (n := n) (by omega) (k + 1) x j (by omega) hxn
  unfold op
  rw [rows_stable (y := j + 2) hk (by omega) hx,
      rows_stable (y := j + 1) hk (by omega) hx, rows_next_new heq]
  exact (rows_stable (k := k) (by omega) (by omega) (by omega)).symm

private theorem period_spec {n : ℕ} (hn : 1 < n) :
    1 ≤ period1 n ∧ op n 1 (period1 n) = n := by
  apply Nat.sInf_mem (s := {p : ℕ | 1 ≤ p ∧ op n 1 p = n})
  suffices ∃ j : ℕ, op n 1 (j + 1) = n from by
    obtain ⟨j, hj⟩ := this
    exact ⟨j + 1, by omega, hj⟩
  by_contra! h
  have bounds (j : ℕ) : 1 < op n 1 (j + 1) ∧ op n 1 (j + 1) < n := by
    have hj := rows_bounds (n := n) (by omega) n 1 j (by omega) hn
    change 1 < op n 1 (j + 1) ∧ op n 1 (j + 1) ≤ n at hj
    have hne := h j
    omega
  have grow (j : ℕ) : j + 2 ≤ op n 1 (j + 1) := by
    induction j with
    | zero => rw [op_first (by omega) hn]
    | succ j ih =>
      have hj := bounds j
      have hstep := rows_bounds (n := n) (by omega) n (op n 1 (j + 1)) 1
        (by omega) hj.2
      change op n 1 (j + 1) < op n (op n 1 (j + 1)) (1 + 1) ∧ _ at hstep
      rw [op_next (by omega) hn]
      omega
  have h₁ := bounds n
  have h₂ := grow n
  omega

private theorem eight_model : ∃ f : ℕ → ℕ → ℕ,
    (∀ b < 8, f 0 b = b) ∧
    (∀ a < 8, f a 1 = (a + 1) % 8) ∧
    (∀ a b, a < 8 → b < 8 → f a ((b + 1) % 8) = f (f a b) ((a + 1) % 8)) ∧
    (∀ b < 8, f 1 b = (2 * b) % 8) := by
  refine ⟨fun a b => match a with
    | 0 => b
    | 1 => (2 * b) % 8
    | 2 => if b % 2 = 0 then (2 * b) % 8 else (2 * b + 1) % 8
    | 3 => 4 * (b % 2)
    | 4 => if b % 4 = 0 then 0 else b % 4 + 4
    | 5 => 6 * (b % 2)
    | 6 => 7 * (b % 2)
    | _ => 0, ?_, ?_, ?_, ?_⟩
  · intros; rfl
  · intro a ha
    interval_cases a <;> decide
  · intro a b ha hb
    interval_cases a <;> interval_cases b <;> decide
  · intros; rfl

private theorem positive_multiple_of_four : H1 := by
  intro n hn h8
  have hmod : n % 8 = 0 := Nat.mod_eq_zero_of_dvd h8
  have hn' : 1 < n := by omega
  obtain ⟨f, htop, hfirst, hnext, hone⟩ := eight_model
  have project (d : ℕ) : ∀ x, n - x = d → 0 < x → x ≤ n →
      ∀ j, op n x (j + 1) % 8 = f (x % 8) ((j + 1) % 8) := by
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro x hd hx hxn j
      by_cases ht : x = n
      · subst x
        rw [op, rows_top hn, hmod, htop _ (by omega)]
      · have hlt : x < n := by omega
        induction j with
        | zero =>
          rw [op_first hx hlt]
          change (x + 1) % 8 = f (x % 8) 1
          rw [hfirst (x % 8) (by omega)]
          exact Nat.add_mod x 1 8
        | succ j hj =>
          have ha := rows_bounds (n := n) hn n x j (by omega) hlt
          change x < op n x (j + 1) ∧ op n x (j + 1) ≤ n at ha
          have hstep := hnext (x % 8) ((j + 1) % 8) (by omega) (by omega)
          rw [op_next hx hlt, ih (n - op n x (j + 1)) (by omega) _ rfl
            (by omega) ha.2 x, hj]
          calc
            _ = f (f (x % 8) ((j + 1) % 8)) ((x % 8 + 1) % 8) :=
              congrArg _ (Nat.add_mod x 1 8)
            _ = f (x % 8) (((j + 1) % 8 + 1) % 8) := hstep.symm
            _ = _ := congrArg _ (Nat.add_mod (j + 1) 1 8).symm
  obtain ⟨hp, he⟩ := period_spec hn'
  refine ⟨by omega, Nat.dvd_of_mod_eq_zero ?_⟩
  have hj : period1 n - 1 + 1 = period1 n := by omega
  have hh := project (n - 1) 1 rfl (by omega) (by omega) (period1 n - 1)
  rw [hj, he, hmod] at hh
  change 0 = f 1 (period1 n % 8) at hh
  rw [hone _ (by omega)] at hh
  omega

private theorem small_period_bound {n : ℕ} (hn : 1 < n)
    (h₁ : op n 1 1 ≠ n) (h₂ : op n 1 2 ≠ n) (h₃ : op n 1 3 ≠ n) :
    3 < period1 n := by
  obtain ⟨hp, he⟩ := period_spec hn
  by_contra! h
  interval_cases hval : period1 n <;> simp_all

private theorem op_top {n y : ℕ} (hn : 0 < n) : op n n y = y := rows_top hn n y

private theorem op_num_step {n x y : ℕ} (hx : 0 < x) (hxn : x < n) (hy : 2 ≤ y) :
    op n x y = op n (op n x (y - 1)) (x + 1) := by
  obtain ⟨j, rfl⟩ : ∃ j : ℕ, y = j + 2 := ⟨y - 2, by omega⟩
  have h : j + 2 - 1 = j + 1 := by omega
  rw [h]
  exact op_next hx hxn j

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem three_small_exponents (N : ℕ) (hN : N < 3) :
    ∃ k : ℕ, 3 < period1 (2 ^ N * (2 * k + 1)) := by
  interval_cases N
  · refine ⟨4, ?_⟩
    change 3 < period1 9
    apply small_period_bound <;> decide
  · refine ⟨2, ?_⟩
    change 3 < period1 10
    apply small_period_bound <;> decide
  · refine ⟨2, ?_⟩
    change 3 < period1 20
    apply small_period_bound
    · decide
    all_goals
      simp (disch := decide) only [op_top, op_first, op_num_step, Nat.reduceAdd, Nat.reduceSub]
      <;> decide

end

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_321773.main := by
  intro h₁ h₂ h₃ N B
  by_cases hN : N < 3
  · by_cases hB : B < 4
    · obtain ⟨k, hk⟩ := three_small_exponents N hN
      exact ⟨k, by omega⟩
    · exact h₂ N B hN (by omega)
  · by_cases hB : B < 4
    · have h8 : 8 ∣ (2 : ℕ) ^ N := by
        have h : N = 3 + (N - 3) := by omega
        rw [h, pow_add]
        exact dvd_mul_right 8 _
      obtain ⟨hp, j, hj⟩ := h₁ (2 ^ N * (2 * 0 + 1)) (by positivity)
        (dvd_mul_of_dvd_left h8 _)
      exact ⟨0, by omega⟩
    · obtain ⟨k, j, hq, hj⟩ := h₃ N (B / 4) (by omega) (by omega)
      exact ⟨k, by omega⟩

end OMA.R_mo_321773_R1
