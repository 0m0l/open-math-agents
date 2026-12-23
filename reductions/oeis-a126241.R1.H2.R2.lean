import OMAReductions.R_oeis_a126241_R1

/-!
A three-valued correction to the affine bound for Terras's conjecture.
Write B = 2^d and A = 3^u with u odd inputs. The correction depends
only on B/A. It absorbs the expensive odd steps near B/A = 1.
At a first crossing the old cost 10u (in units of A/30) becomes 8u+2.
A strict overshoot also consumes at least 30B beyond the return bound.

Credit: @TheBeems. The parity identities and least-crossing argument
are adapted from @ordinarybob's oeis-a126241.R1.H2.R1 (PR #130951).
-/

namespace OMA.R_oeis_a126241_R1_H2_R2

open OMA.S_oeis_a126241

/-- Exclude a return to the initial value in the narrowed window. -/
def H1 : Prop := ∀ n d : ℕ, 2 ≤ n → IsCoefTime n d →
    let u := oddSteps n d
    30 * (2 ^ d * n) ≤ (30 * n + 8 * u + 2) * 3 ^ u →
    T^[d] n ≠ n

/-- Exclude a strict rise in the smaller window for a one-unit gain. -/
def H2 : Prop := ∀ n d : ℕ, 2 ≤ n → IsCoefTime n d →
    let u := oddSteps n d
    30 * (2 ^ d * (n + 1)) ≤ (30 * n + 8 * u + 2) * 3 ^ u →
    T^[d] n ≤ n

theorem count_succ (start depth : ℕ) :
    oddSteps start (depth + 1) = oddSteps start depth +
      (if T^[depth] start % 2 = 1 then 1 else 0) := by
  by_cases parity : T^[depth] start % 2 = 1 <;>
    simp [oddSteps, Finset.range_add_one, Finset.filter_insert, parity]

set_option maxHeartbeats 1000000 in
theorem weighted_bound (n d : ℕ)
    (prior : ∀ e < d, 2 ^ e ≤ 3 ^ oddSteps n e) :
    30 * (2 ^ d * T^[d] n) ≤ (30 * n + 8 * oddSteps n d + 2) * 3 ^ oddSteps n d := by
  let p (a b : ℕ) :=
    if a < b ∨ (a < 2*b ∧ 3*b ≤ 2*a) then 2*a
    else if (3*a < 8*b ∧ 9*b ≤ 4*a) ∨ (3*a < 4*b ∧ 9*b ≤ 8*a) then a
    else 0
  have even_cost (a b : ℕ) : p a b ≤ p a (b * 2) := by
    dsimp only [p]
    split_ifs <;> omega
  have odd_cost (a b : ℕ) (h : b ≤ a) :
      3 * p a b + 30 * b ≤ 24 * a + p (a * 3) (b * 2) := by
    dsimp only [p]
    split_ifs <;> omega
  have cap (a b : ℕ) : p a b ≤ 2 * a := by
    dsimp only [p]
    split_ifs <;> omega
  have aux : ∀ t : ℕ, (∀ e < t, 2 ^ e ≤ 3 ^ oddSteps n e) →
      30 * (2 ^ t * T^[t] n) ≤
        (30 * n + 8 * oddSteps n t) * 3 ^ oddSteps n t + p (3 ^ oddSteps n t) (2 ^ t) := by
    intro t
    induction t with
    | zero =>
      intro _
      simp [oddSteps, p]
    | succ t ih =>
      intro h
      have prev := ih (fun e he => h e (by omega))
      have step : 2 ^ (t + 1) * T^[t + 1] n =
          2 ^ t * (2 * T (T^[t] n)) := by
        rw [pow_succ, Function.iterate_succ_apply']; ring
      by_cases even : T^[t] n % 2 = 0
      · have parity : T^[t] n % 2 ≠ 1 := by omega
        have twice : 2 * T (T^[t] n) = T^[t] n := by
          simp only [T, if_pos even]; omega
        rw [step, twice, count_succ, if_neg parity, Nat.add_zero, pow_succ 2]
        exact prev.trans (Nat.add_le_add (Nat.le_refl _) (even_cost _ _))
      · have parity : T^[t] n % 2 = 1 := by omega
        have twice : 2 * T (T^[t] n) = 3 * T^[t] n + 1 := by
          simp only [T, if_neg even]; omega
        have cost := odd_cost _ _ (h t (by omega))
        rw [step, twice, count_succ, if_pos parity, pow_succ 3, pow_succ 2]
        calc
          _ = 3 * (30 * (2 ^ t * T^[t] n)) + 30 * 2 ^ t := by ring
          _ ≤ 3 * ((30 * n + 8 * oddSteps n t) * 3 ^ oddSteps n t) +
              (24 * 3 ^ oddSteps n t + p (3 ^ oddSteps n t * 3) (2 ^ t * 2)) := by omega
          _ = _ := by ring
  refine (aux d prior).trans ?_
  rw [Nat.add_mul (30 * n + 8 * oddSteps n d) 2]
  exact Nat.add_le_add (Nat.le_refl _) (cap _ _)

theorem main : H1 → H2 → OMA.R_oeis_a126241_R1.H2 := by
  intro noReturn noRise
  have drops (start depth : ℕ) (positive : 2 ≤ start) (first : IsCoefTime start depth) :
      T^[depth] start < start := by
    have bound := weighted_bound start depth first.2
    by_contra! ge
    have ne := noReturn start depth positive first
      ((Nat.mul_le_mul_left 30 (Nat.mul_le_mul_left (2 ^ depth) ge)).trans bound)
    have gt : start + 1 ≤ T^[depth] start := by omega
    have le := noRise start depth positive first
      ((Nat.mul_le_mul_left 30 (Nat.mul_le_mul_left (2 ^ depth) gt)).trans bound)
    exact ne (Nat.le_antisymm le ge)
  intro start positive depth
  refine ⟨?_, drops start depth positive⟩
  intro first earlier less
  by_contra! early
  classical
  have exists_time : ∃ time : ℕ, 3 ^ oddSteps start time < 2 ^ time := ⟨earlier, early⟩
  let time := Nat.find exists_time
  have coefficient : IsCoefTime start time := ⟨Nat.find_spec exists_time, fun index below =>
    Nat.le_of_not_gt (Nat.find_min exists_time below)⟩
  have after_zero : 1 ≤ time := by
    by_contra! zero
    have same : time = 0 := by omega
    have impossible := coefficient.1
    simp [same, oddSteps] at impossible
  have before : time < depth := (Nat.find_min' exists_time early).trans_lt less
  exact (Nat.not_lt.mpr (first.2.2 time after_zero before)) (drops start time positive coefficient)

end OMA.R_oeis_a126241_R1_H2_R2
