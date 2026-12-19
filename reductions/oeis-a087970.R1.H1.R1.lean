import OMAReductions.R_oeis_a087970_R1

/-! Reduce the height bound for the trajectory of `3^k + 1` to its odd peaks.
The two tails start after the first one or two halvings, according to the
parity of the exponent. At an odd input the accelerated map skips the peak
`3*x+1`; at an even input the ordinary step only decreases the value.
For every exponent from 6 through 550, the finite checker follows the orbit
to the cycle `1,4,2` and compares every visited value with the stated bound.
The original height conjecture is due to Chai Wah Wu, OEIS A087970. -/

namespace OMA.R_oeis_a087970_R1_H1_R1

open OMA.S_oeis_a087970

/-- Odd peaks after the unique initial halving for an even exponent. -/
def H1 : Prop :=
  let halfStep := fun x : ℕ => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2
  ∀ r : ℕ, 275 < r → ∀ i : ℕ,
    let x := halfStep^[i] ((9 ^ r + 1) / 2)
    x % 2 = 1 → 3 * x + 1 ≤ 3 * 4 ^ (2 * r) + 4

/-- Odd peaks after the two initial halvings for an odd exponent. -/
def H2 : Prop :=
  let halfStep := fun x : ℕ => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2
  ∀ r : ℕ, 275 ≤ r → ∀ i : ℕ,
    let x := halfStep^[i] ((3 * 9 ^ r + 1) / 4)
    x % 2 = 1 → 3 * x + 1 ≤ 3 * 4 ^ (2 * r + 1) + 4

section Proofs

private theorem prepend {x B : ℕ} (hx : x ≤ B)
    (h : ∀ i : ℕ, collatzStep^[i] (collatzStep x) ≤ B) :
    ∀ i : ℕ, collatzStep^[i] x ≤ B := by
  intro i
  cases i with
  | zero => exact hx
  | succ i => simpa only [Function.iterate_succ_apply] using h i

theorem bound_of_peaks (halfStep : ℕ → ℕ)
    (hstep : ∀ x, halfStep x = if x % 2 = 0 then x / 2 else (3 * x + 1) / 2)
    {B : ℕ} (j : ℕ) : ∀ x : ℕ, x ≤ B →
    (∀ i : ℕ, (halfStep^[i] x) % 2 = 1 → 3 * (halfStep^[i] x) + 1 ≤ B) →
    collatzStep^[j] x ≤ B := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro x hx peaks
    have tail : ∀ i : ℕ, (halfStep^[i] (halfStep x)) % 2 = 1 →
        3 * (halfStep^[i] (halfStep x)) + 1 ≤ B := by
      intro i
      simpa only [Function.iterate_succ_apply] using peaks (i + 1)
    cases j with
    | zero => exact hx
    | succ j =>
      by_cases even : x % 2 = 0
      · have step : collatzStep x = halfStep x := by simp [collatzStep, hstep, even]
        rw [Function.iterate_succ_apply, step]
        exact ih j (by omega) _ (by simpa [hstep, even] using (Nat.div_le_self x 2).trans hx) tail
      · have odd : x % 2 = 1 := by omega
        have peak : 3 * x + 1 ≤ B := peaks 0 odd
        have next : collatzStep x = 3 * x + 1 := by simp [collatzStep, even]
        cases j with
        | zero => simpa [next] using peak
        | succ j =>
          have two : collatzStep (3 * x + 1) = halfStep x := by
            have parity : (3*x+1) % 2 = 0 := by omega
            simp [collatzStep, hstep, even, parity]
          rw [Function.iterate_succ_apply, Function.iterate_succ_apply, next, two]
          exact ih j (by omega) _ (by simpa [hstep, even] using (Nat.div_le_self (3*x+1) 2).trans peak) tail

private theorem cycle {B : ℕ} (hB : 4 ≤ B) : ∀ i : ℕ, collatzStep^[i] 1 ≤ B := by
  apply OMA.R_oeis_a087970_R1.bounded 1 0 B rfl
  intro i hi
  interval_cases i <;> norm_num [Function.iterate_succ_apply, collatzStep] <;> omega

theorem clears_sound {B : ℕ} (hB : 4 ≤ B) (clears : ℕ → ℕ → Bool)
    (zero : ∀ x : ℕ, clears 0 x = (x == 1))
    (succ : ∀ f x : ℕ, clears (f + 1) x =
      if x = 1 then true else decide (x ≤ B) && clears f (collatzStep x)) (f : ℕ) :
    ∀ x : ℕ, clears f x = true → ∀ i : ℕ, collatzStep^[i] x ≤ B := by
  induction f with
  | zero =>
    intro x h
    have eq : x = 1 := by simpa [zero] using h
    subst x
    exact cycle hB
  | succ f ih =>
    intro x h
    by_cases eq : x = 1
    · subst x; exact cycle hB
    · have parts : x ≤ B ∧ clears f (collatzStep x) = true := by simpa [succ, eq] using h
      exact prepend parts.1 (ih _ parts.2)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem finite_prefix {k : ℕ} (lo : 6 ≤ k) (hi : k ≤ 550) :
    ∀ i : ℕ, collatzStep^[i] (3^k+1) ≤ 3*4^k+4 := by
  let run := fun (B f : ℕ) => Nat.rec (motive := fun _ => ℕ → Bool) (fun x => x == 1)
    (fun _ prev x => if x = 1 then true else decide (x ≤ B) && prev (collatzStep x)) f
  let passes := fun k : ℕ => if k < 6 ∨ 550 < k then true else run (3 * 4^k + 4) (20*k+900) (3^k+1)
  have trials (q : ℕ) (hq : q < 35) : ((List.range 16).all (fun j => passes (16*q+j))) = true := by
    interval_cases q <;> dsimp only [passes, run] <;> decide +kernel
  have ok := List.all_eq_true.mp (trials (k / 16) (by omega)) (k % 16)
    (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  rw [Nat.div_add_mod] at ok
  apply clears_sound (by omega) (run (3*4^k+4)) (fun _ => rfl) (fun _ _ => rfl) (20*k+900) (3^k+1)
  simpa [passes, Nat.not_lt.mpr lo, Nat.not_lt.mpr hi] using ok

theorem main : H1 → H2 → OMA.R_oeis_a087970_R1.H1 := by
  intro even odd k hk
  let halfStep := fun x : ℕ => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2
  by_cases small : k ≤ 550
  · exact finite_prefix hk small
  have base : 3^k+1 ≤ 3*4^k+4 := by
    have h := Nat.pow_le_pow_left (by decide : 3 ≤ 4) k
    omega
  have residue (r : ℕ) : 9^r % 8 = 1 := by
    induction r with
    | zero => decide
    | succ r ih => rw [pow_succ, Nat.mul_mod, ih]
  rcases Nat.mod_two_eq_zero_or_one k with h | h
  · let r := k / 2
    have split : k = 2*r := by dsimp [r]; omega
    have pw : 3^k = 9^r := by rw [split, pow_mul]; rfl
    have parity : (9^r+1)%2=0 := by have := residue r; omega
    apply prepend base
    rw [pw, collatzStep, if_pos parity]
    intro j
    apply bound_of_peaks halfStep (fun _ => rfl) j _ (by rw [pw] at base; omega)
    rw [split]
    exact even r (by omega)
  · let r := k / 2
    have split : k = 2*r+1 := by dsimp [r]; omega
    have pw : 3^k = 3*9^r := by rw [split, pow_succ, pow_mul]; exact Nat.mul_comm _ _
    have parities : (3*9^r+1)%2=0 ∧ ((3*9^r+1)/2)%2=0 := by have := residue r; omega
    apply prepend base
    rw [pw, collatzStep, if_pos parities.1]
    apply prepend (by rw [pw] at base; omega)
    rw [collatzStep, if_pos parities.2, Nat.div_div_eq_div_mul]
    intro j
    apply bound_of_peaks halfStep (fun _ => rfl) j _ (by rw [pw] at base; omega)
    rw [split]
    exact odd r (by omega)

end Proofs

end OMA.R_oeis_a087970_R1_H1_R1
