import OMAReductions.R_mo_80550_R1_H2_R1_H2_R1_H1_R1
import Mathlib

/-!
Step `mo-80550.R1.H2.R1.H2.R1.H1.R1.H1`: the case `s ≤ t`.

Write `P h z = (z + 1) (z + 2) ⋯ (z + h)` and `w = 2 v`. Since
`P h (z + 1) (z + 1) = P h z (z + h + 1)`, the ratio `P v (z + r) ^ 2 / P w z` is nonincreasing
in `z` as soon as `v < 2 r` (which follows from `i < r`, `i + r = v`): this is the inequality
`(z + r + v + 1) ^ 2 (z + 1) ≤ (z + 2 v + 1) (z + r + 1) ^ 2`. It is proved below in
cross-multiplied form by induction. With `P v (t + i) < P v (t + r)` (strict monotonicity),
`P v (t + i) ^ 2 P w s < P v (t + r) ^ 2 P w s ≤ P v (s + r) ^ 2 P w t`, so the two sides of the
claimed collision differ.
-/

namespace P80550H1

/-- `P h z = ∏_{k < h} (z + k + 1)`. -/
def P (h z : ℕ) : ℕ := ∏ k ∈ Finset.range h, (z + k + 1)

theorem P_pos (h z : ℕ) : 0 < P h z :=
  Finset.prod_pos (fun k _ => by omega)

theorem P_shift (h z : ℕ) :
    ∏ k ∈ Finset.range (h + 1), (z + k + 1) =
      (∏ k ∈ Finset.range h, (z + 1 + k + 1)) * (z + 1) := by
  rw [Finset.prod_range_succ']
  have hk : ∀ k : ℕ, z + (k + 1) + 1 = z + 1 + k + 1 := fun k => by ring
  simp only [hk, add_zero]

theorem P_succ (h z : ℕ) : P h (z + 1) * (z + 1) = P h z * (z + h + 1) := by
  unfold P
  rw [← P_shift, Finset.prod_range_succ]

theorem P_lt (h z : ℕ) (hh : 1 ≤ h) : P h z < P h (z + 1) := by
  have e := P_succ h z
  have hp := P_pos h z
  by_contra hc
  push_neg at hc
  have h1 : P h (z + 1) * (z + 1) ≤ P h z * (z + 1) := Nat.mul_le_mul_right _ hc
  have h2 : 0 < P h z * h := Nat.mul_pos hp (by omega)
  nlinarith

theorem alg (A A' B B' C Q a b c e : ℕ) (ha : 0 < a) (hb : 0 < b) (hA : A' * a = A * c)
    (hB : B' * b = B * e) (key : c ^ 2 * b ≤ e * a ^ 2) (ih : A ^ 2 * Q ≤ C * B) :
    A' ^ 2 * Q ≤ C * B' := by
  have h1 : A' ^ 2 * Q * (b * a ^ 2) = (A ^ 2 * Q) * (c ^ 2 * b) := by
    calc A' ^ 2 * Q * (b * a ^ 2) = (A' * a) ^ 2 * Q * b := by ring
      _ = (A * c) ^ 2 * Q * b := by rw [hA]
      _ = (A ^ 2 * Q) * (c ^ 2 * b) := by ring
  have h2 : C * B' * (b * a ^ 2) = (C * B) * (e * a ^ 2) := by
    calc C * B' * (b * a ^ 2) = C * (B' * b) * a ^ 2 := by ring
      _ = C * (B * e) * a ^ 2 := by rw [hB]
      _ = (C * B) * (e * a ^ 2) := by ring
  have h3 : (A ^ 2 * Q) * (c ^ 2 * b) ≤ (C * B) * (e * a ^ 2) := Nat.mul_le_mul ih key
  have h4 : A' ^ 2 * Q * (b * a ^ 2) ≤ C * B' * (b * a ^ 2) := by
    rw [h1, h2]
    exact h3
  have hpos : 0 < b * a ^ 2 := by positivity
  first
    | exact Nat.le_of_mul_le_mul_right h4 hpos
    | exact le_of_mul_le_mul_right h4 hpos

theorem key (v r z : ℕ) (hr : v < 2 * r) :
    (z + r + v + 1) ^ 2 * (z + 1) ≤ (z + 2 * v + 1) * (z + r + 1) ^ 2 := by
  have h0 : v * (z + 1) ≤ 2 * r * (z + 1) := Nat.mul_le_mul_right _ (by omega)
  have h1 : v * (v * (z + 1)) ≤ v * (2 * r * (z + 1)) := Nat.mul_le_mul_left v h0
  have h2 : 0 ≤ r * r * v := Nat.zero_le _
  nlinarith

/-- Cross-multiplied monotonicity of `P v (z + r) ^ 2 / P (2 v) z`. -/
theorem mono (v r s : ℕ) (hr : v < 2 * r) :
    ∀ d : ℕ, P v (s + d + r) ^ 2 * P (2 * v) s ≤ P v (s + r) ^ 2 * P (2 * v) (s + d)
  | 0 => by simp
  | d + 1 => by
    have ih := mono v r s hr d
    have e1 : s + (d + 1) + r = s + d + r + 1 := by omega
    have e2 : s + (d + 1) = s + d + 1 := by omega
    rw [e1, e2]
    exact alg (P v (s + d + r)) (P v (s + d + r + 1)) (P (2 * v) (s + d))
      (P (2 * v) (s + d + 1)) (P v (s + r) ^ 2) (P (2 * v) s) (s + d + r + 1) (s + d + 1)
      (s + d + r + v + 1) (s + d + 2 * v + 1) (by omega) (by omega) (P_succ v (s + d + r))
      (P_succ (2 * v) (s + d)) (key v r (s + d) hr) ih

theorem core (v r i s t : ℕ) (hv : 1 ≤ v) (hir : i < r) (hsum : i + r = v) (hst : s ≤ t) :
    P (2 * v) t * P v (s + r) ^ 2 ≠ P (2 * v) s * P v (t + i) ^ 2 := by
  intro heq
  have hm := mono v r s (by omega) (t - s)
  have e : s + (t - s) = t := by omega
  rw [e] at hm
  have hsm : StrictMono (P v) := strictMono_nat_of_lt_succ (fun z => P_lt v z hv)
  have hlt : P v (t + i) < P v (t + r) := hsm (by omega)
  have hQ := P_pos (2 * v) s
  have hsq : P v (t + i) ^ 2 < P v (t + r) ^ 2 := by
    first
      | exact Nat.pow_lt_pow_left hlt (by norm_num)
      | nlinarith
  have h2 : P v (t + i) ^ 2 * P (2 * v) s < P v (t + r) ^ 2 * P (2 * v) s := by
    first
      | exact Nat.mul_lt_mul_of_pos_right hsq hQ
      | nlinarith
  have h3 : P v (s + r) ^ 2 * P (2 * v) t = P v (t + i) ^ 2 * P (2 * v) s := by
    calc P v (s + r) ^ 2 * P (2 * v) t = P (2 * v) t * P v (s + r) ^ 2 := Nat.mul_comm _ _
      _ = P (2 * v) s * P v (t + i) ^ 2 := heq
      _ = P v (t + i) ^ 2 * P (2 * v) s := Nat.mul_comm _ _
  exact lt_irrefl _ (lt_of_lt_of_le h2 (le_of_le_of_eq hm h3))

end P80550H1

theorem OMA.solution : OMA.R_mo_80550_R1_H2_R1_H2_R1_H1_R1.H1 := by
  unfold OMA.R_mo_80550_R1_H2_R1_H2_R1_H1_R1.H1
  intro i v r t s _ hv hir hsum
  dsimp only
  intro _ _ _ _ hst _
  have h := P80550H1.core v r i s t (by omega) hir hsum hst
  first
    | exact h
    | simpa [P80550H1.P] using h
