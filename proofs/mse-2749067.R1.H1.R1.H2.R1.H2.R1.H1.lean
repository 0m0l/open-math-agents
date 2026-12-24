import OMAReductions.R_mse_2749067_R1_H1_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
For `10000 < m <= 100000` we check by kernel computation that `(m + 1)^2` does not divide
`m! + 1`. The factorial `(1000 t)!` is built from products of blocks of `1000` small factors,
and each shard of `1000` values then multiplies one factor at a time. Each shard is a separate
`decide +kernel` definition, so kernel memory stays small.
-/

namespace OMA.P_mse_2749067_R1_H1_R1_H2_R1_H2_R1_H1

/-- `acc * (s + 1) * ... * (s + i)`, computed with a direct recursor. -/
def g (s acc i : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) acc (fun j r => r * (s + j + 1)) i

/-- `(1000 t)!` as a product of blocks. -/
def bf (t : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 1 (fun b r => r * g (1000 * b) 1 1000) t

/-- One test, for `m = 1000 t + i + 1`. -/
def st (t i : ℕ) : Bool :=
  decide ((g (1000 * t) (bf t) (i + 1) + 1) % ((1000 * t + i + 2) ^ 2) ≠ 0)

/-- All tests `st t i` for `i < n`. -/
def chk (t n : ℕ) : Bool :=
  Nat.rec (motive := fun _ => Bool) true (fun i acc => acc && st t i) n

theorem g_one_mul (s acc i : ℕ) : g s acc i = acc * g s 1 i := by
  induction i with
  | zero => show acc = acc * 1; rw [Nat.mul_one]
  | succ i ih =>
    show g s acc i * (s + i + 1) = acc * (g s 1 i * (s + i + 1))
    rw [ih, Nat.mul_assoc]

theorem g_fact (s i : ℕ) : g s s.factorial i = (s + i).factorial := by
  induction i with
  | zero => rfl
  | succ i ih =>
    show g s s.factorial i * (s + i + 1) = (s + (i + 1)).factorial
    rw [ih, show s + (i + 1) = (s + i) + 1 by omega, Nat.factorial_succ, Nat.mul_comm]

theorem bf_eq (t : ℕ) : bf t = (1000 * t).factorial := by
  induction t with
  | zero => rfl
  | succ t ih =>
    show bf t * g (1000 * t) 1 1000 = (1000 * (t + 1)).factorial
    rw [ih, ← g_one_mul, g_fact, show 1000 * t + 1000 = 1000 * (t + 1) by ring]

theorem chk_sound (t n : ℕ) (h : chk t n = true) (i : ℕ) (hi : i < n) : st t i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    have h' : (chk t n && st t n) = true := h
    rw [Bool.and_eq_true] at h'
    rcases Nat.lt_or_ge i n with hlt | hge
    · exact ih h'.1 hlt
    · have : i = n := by omega
      subst this
      exact h'.2

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def c10 : {_u : Unit // chk 10 1000 = true} := ⟨(), by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def c11 : {_u : Unit // chk 11 1000 = true} := ⟨(), by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def c12 : {_u : Unit // chk 12 1000 = true} := ⟨(), by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def c13 : {_u : Unit // chk 13 1000 = true} := ⟨(), by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def c14 : {_u : Unit // chk 14 1000 = true} := ⟨(), by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def c15 : {_u : Unit // chk 15 1000 = true} := ⟨(), by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def c16 : {_u : Unit // chk 16 1000 = true} := ⟨(), by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def c17 : {_u : Unit // chk 17 1000 = true} := ⟨(), by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def c18 : {_u : Unit // chk 18 1000 = true} := ⟨(), by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def c19 : {_u : Unit // chk 19 1000 = true} := ⟨(), by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def c20 : {_u : Unit // chk 20 1000 = true} := ⟨(), by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def c21 : {_u : Unit // chk 21 1000 = true} := ⟨(), by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def c22 : {_u : Unit // chk 22 1000 = true} := ⟨(), by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def c23 : {_u : Unit // chk 23 1000 = true} := ⟨(), by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def c24 : {_u : Unit // chk 24 1000 = true} := ⟨(), by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def c25 : {_u : Unit // chk 25 1000 = true} := ⟨(), by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def c26 : {_u : Unit // chk 26 1000 = true} := ⟨(), by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def c27 : {_u : Unit // chk 27 1000 = true} := ⟨(), by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def c28 : {_u : Unit // chk 28 1000 = true} := ⟨(), by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def c29 : {_u : Unit // chk 29 1000 = true} := ⟨(), by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def c30 : {_u : Unit // chk 30 1000 = true} := ⟨(), by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def c31 : {_u : Unit // chk 31 1000 = true} := ⟨(), by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def c32 : {_u : Unit // chk 32 1000 = true} := ⟨(), by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def c33 : {_u : Unit // chk 33 1000 = true} := ⟨(), by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def c34 : {_u : Unit // chk 34 1000 = true} := ⟨(), by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def c35 : {_u : Unit // chk 35 1000 = true} := ⟨(), by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def c36 : {_u : Unit // chk 36 1000 = true} := ⟨(), by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def c37 : {_u : Unit // chk 37 1000 = true} := ⟨(), by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def c38 : {_u : Unit // chk 38 1000 = true} := ⟨(), by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def c39 : {_u : Unit // chk 39 1000 = true} := ⟨(), by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def c40 : {_u : Unit // chk 40 1000 = true} := ⟨(), by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def c41 : {_u : Unit // chk 41 1000 = true} := ⟨(), by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def c42 : {_u : Unit // chk 42 1000 = true} := ⟨(), by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def c43 : {_u : Unit // chk 43 1000 = true} := ⟨(), by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def c44 : {_u : Unit // chk 44 1000 = true} := ⟨(), by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def c45 : {_u : Unit // chk 45 1000 = true} := ⟨(), by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def c46 : {_u : Unit // chk 46 1000 = true} := ⟨(), by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def c47 : {_u : Unit // chk 47 1000 = true} := ⟨(), by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def c48 : {_u : Unit // chk 48 1000 = true} := ⟨(), by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def c49 : {_u : Unit // chk 49 1000 = true} := ⟨(), by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def c50 : {_u : Unit // chk 50 1000 = true} := ⟨(), by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def c51 : {_u : Unit // chk 51 1000 = true} := ⟨(), by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def c52 : {_u : Unit // chk 52 1000 = true} := ⟨(), by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def c53 : {_u : Unit // chk 53 1000 = true} := ⟨(), by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def c54 : {_u : Unit // chk 54 1000 = true} := ⟨(), by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def c55 : {_u : Unit // chk 55 1000 = true} := ⟨(), by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def c56 : {_u : Unit // chk 56 1000 = true} := ⟨(), by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def c57 : {_u : Unit // chk 57 1000 = true} := ⟨(), by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def c58 : {_u : Unit // chk 58 1000 = true} := ⟨(), by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def c59 : {_u : Unit // chk 59 1000 = true} := ⟨(), by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def c60 : {_u : Unit // chk 60 1000 = true} := ⟨(), by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def c61 : {_u : Unit // chk 61 1000 = true} := ⟨(), by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def c62 : {_u : Unit // chk 62 1000 = true} := ⟨(), by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def c63 : {_u : Unit // chk 63 1000 = true} := ⟨(), by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def c64 : {_u : Unit // chk 64 1000 = true} := ⟨(), by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def c65 : {_u : Unit // chk 65 1000 = true} := ⟨(), by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def c66 : {_u : Unit // chk 66 1000 = true} := ⟨(), by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def c67 : {_u : Unit // chk 67 1000 = true} := ⟨(), by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def c68 : {_u : Unit // chk 68 1000 = true} := ⟨(), by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def c69 : {_u : Unit // chk 69 1000 = true} := ⟨(), by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def c70 : {_u : Unit // chk 70 1000 = true} := ⟨(), by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def c71 : {_u : Unit // chk 71 1000 = true} := ⟨(), by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def c72 : {_u : Unit // chk 72 1000 = true} := ⟨(), by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def c73 : {_u : Unit // chk 73 1000 = true} := ⟨(), by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def c74 : {_u : Unit // chk 74 1000 = true} := ⟨(), by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def c75 : {_u : Unit // chk 75 1000 = true} := ⟨(), by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def c76 : {_u : Unit // chk 76 1000 = true} := ⟨(), by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def c77 : {_u : Unit // chk 77 1000 = true} := ⟨(), by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def c78 : {_u : Unit // chk 78 1000 = true} := ⟨(), by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def c79 : {_u : Unit // chk 79 1000 = true} := ⟨(), by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def c80 : {_u : Unit // chk 80 1000 = true} := ⟨(), by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def c81 : {_u : Unit // chk 81 1000 = true} := ⟨(), by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def c82 : {_u : Unit // chk 82 1000 = true} := ⟨(), by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def c83 : {_u : Unit // chk 83 1000 = true} := ⟨(), by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def c84 : {_u : Unit // chk 84 1000 = true} := ⟨(), by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def c85 : {_u : Unit // chk 85 1000 = true} := ⟨(), by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def c86 : {_u : Unit // chk 86 1000 = true} := ⟨(), by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def c87 : {_u : Unit // chk 87 1000 = true} := ⟨(), by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def c88 : {_u : Unit // chk 88 1000 = true} := ⟨(), by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def c89 : {_u : Unit // chk 89 1000 = true} := ⟨(), by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def c90 : {_u : Unit // chk 90 1000 = true} := ⟨(), by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def c91 : {_u : Unit // chk 91 1000 = true} := ⟨(), by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def c92 : {_u : Unit // chk 92 1000 = true} := ⟨(), by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def c93 : {_u : Unit // chk 93 1000 = true} := ⟨(), by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def c94 : {_u : Unit // chk 94 1000 = true} := ⟨(), by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def c95 : {_u : Unit // chk 95 1000 = true} := ⟨(), by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def c96 : {_u : Unit // chk 96 1000 = true} := ⟨(), by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def c97 : {_u : Unit // chk 97 1000 = true} := ⟨(), by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def c98 : {_u : Unit // chk 98 1000 = true} := ⟨(), by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def c99 : {_u : Unit // chk 99 1000 = true} := ⟨(), by decide +kernel⟩

theorem all_chk (t : ℕ) (h1 : 10 ≤ t) (h2 : t ≤ 99) : chk t 1000 = true := by
  interval_cases t
  · exact c10.2
  · exact c11.2
  · exact c12.2
  · exact c13.2
  · exact c14.2
  · exact c15.2
  · exact c16.2
  · exact c17.2
  · exact c18.2
  · exact c19.2
  · exact c20.2
  · exact c21.2
  · exact c22.2
  · exact c23.2
  · exact c24.2
  · exact c25.2
  · exact c26.2
  · exact c27.2
  · exact c28.2
  · exact c29.2
  · exact c30.2
  · exact c31.2
  · exact c32.2
  · exact c33.2
  · exact c34.2
  · exact c35.2
  · exact c36.2
  · exact c37.2
  · exact c38.2
  · exact c39.2
  · exact c40.2
  · exact c41.2
  · exact c42.2
  · exact c43.2
  · exact c44.2
  · exact c45.2
  · exact c46.2
  · exact c47.2
  · exact c48.2
  · exact c49.2
  · exact c50.2
  · exact c51.2
  · exact c52.2
  · exact c53.2
  · exact c54.2
  · exact c55.2
  · exact c56.2
  · exact c57.2
  · exact c58.2
  · exact c59.2
  · exact c60.2
  · exact c61.2
  · exact c62.2
  · exact c63.2
  · exact c64.2
  · exact c65.2
  · exact c66.2
  · exact c67.2
  · exact c68.2
  · exact c69.2
  · exact c70.2
  · exact c71.2
  · exact c72.2
  · exact c73.2
  · exact c74.2
  · exact c75.2
  · exact c76.2
  · exact c77.2
  · exact c78.2
  · exact c79.2
  · exact c80.2
  · exact c81.2
  · exact c82.2
  · exact c83.2
  · exact c84.2
  · exact c85.2
  · exact c86.2
  · exact c87.2
  · exact c88.2
  · exact c89.2
  · exact c90.2
  · exact c91.2
  · exact c92.2
  · exact c93.2
  · exact c94.2
  · exact c95.2
  · exact c96.2
  · exact c97.2
  · exact c98.2
  · exact c99.2

end OMA.P_mse_2749067_R1_H1_R1_H2_R1_H2_R1_H1

open OMA.P_mse_2749067_R1_H1_R1_H2_R1_H2_R1_H1 in
theorem OMA.solution : OMA.R_mse_2749067_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro m hm hB hd
  have hm' : m = 1000 * ((m - 1) / 1000) + (m - 1) % 1000 + 1 := by omega
  have hs := chk_sound ((m - 1) / 1000) 1000
    (all_chk ((m - 1) / 1000) (by omega) (by omega)) ((m - 1) % 1000) (Nat.mod_lt _ (by norm_num))
  simp only [st, decide_eq_true_eq] at hs
  apply hs
  rw [g_one_mul, bf_eq, ← g_one_mul, g_fact, ← Nat.add_assoc, ← hm',
    show 1000 * ((m - 1) / 1000) + (m - 1) % 1000 + 2 = m + 1 by omega]
  exact Nat.mod_eq_zero_of_dvd hd
