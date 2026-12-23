import OMAReductions.R_mse_2749067_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
For `20 <= m <= 2000` we check by kernel computation that `(m + 1)^2` divides `m! + 1` only for
`m = 562`. For `m = 562` we use `562! = 260 (mod 569)`, and `100 y^2 + 20 y` is never `260`
mod `569`.
-/

namespace OMA.P_mse_2749067_R1_H1_R1_H1

/-- `k! % n`, computed with a direct recursor. -/
def fm (n k : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) (1 % n) (fun j acc => acc * (j + 1) % n) k

theorem fm_eq (n k : ℕ) : fm n k = k.factorial % n := by
  induction k with
  | zero => rfl
  | succ k ih =>
    show fm n k * (k + 1) % n = (k + 1).factorial % n
    rw [ih, Nat.mod_mul_mod, Nat.factorial_succ, Nat.mul_comm]

/-- One test: `j < 20`, or `j = 562`, or `(j + 1)^2` does not divide `j! + 1`. -/
def step (j : ℕ) : Bool :=
  decide (j < 20) || decide (j = 562) || decide ((fm ((j + 1) ^ 2) j + 1) % ((j + 1) ^ 2) ≠ 0)

/-- All tests for `1 <= j <= B`. -/
def allok (B : ℕ) : Bool :=
  Nat.rec (motive := fun _ => Bool) true (fun j acc => acc && step (j + 1)) B

theorem allok_sound (B : ℕ) (h : allok B = true) (m : ℕ) (hm : m ≤ B) (h1 : 1 ≤ m) :
    step m = true := by
  induction B with
  | zero => omega
  | succ B ih =>
    have h' : (allok B && step (B + 1)) = true := h
    rw [Bool.and_eq_true] at h'
    rcases Nat.lt_or_ge m (B + 1) with hlt | hge
    · exact ih h'.1 (by omega)
    · have : m = B + 1 := by omega
      subst this
      exact h'.2

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem allok_2000 : allok 2000 = true := by decide +kernel

theorem fm_562 : fm 569 562 = 260 := by decide +kernel

theorem no_root : ∀ y, y < 569 → (100 * y ^ 2 + 20 * y) % 569 ≠ 260 := by decide +kernel

theorem case_562 (x : ℕ) : Nat.factorial 562 ≠ 100 * x ^ 2 + 20 * x := by
  intro h
  have hx : x % 569 ≡ x [MOD 569] := Nat.mod_modEq x 569
  have hE : 100 * (x % 569) ^ 2 + 20 * (x % 569) ≡ 100 * x ^ 2 + 20 * x [MOD 569] :=
    ((hx.pow 2).mul_left 100).add (hx.mul_left 20)
  have h562 : Nat.factorial 562 % 569 = 260 := by rw [← fm_eq]; exact fm_562
  apply no_root (x % 569) (Nat.mod_lt x (by norm_num))
  rw [hE, ← h, h562]

end OMA.P_mse_2749067_R1_H1_R1_H1

open OMA.P_mse_2749067_R1_H1_R1_H1 in
theorem OMA.solution : OMA.R_mse_2749067_R1_H1_R1.H1 := by
  intro m x hm hB hd
  by_cases h562 : m = 562
  · subst h562
    exact case_562 x
  · exfalso
    have hs := allok_sound 2000 allok_2000 m hB (by omega)
    simp only [step, Bool.or_eq_true, decide_eq_true_eq] at hs
    rcases hs with (hs | hs) | hs
    · omega
    · exact h562 hs
    · apply hs
      rw [fm_eq, Nat.mod_add_mod]
      exact Nat.mod_eq_zero_of_dvd hd
