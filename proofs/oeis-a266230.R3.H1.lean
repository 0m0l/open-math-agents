-- Credit: @MBimrose
import OMAReductions.R_oeis_a266230_R3
import Mathlib

/-!
# A266230: step `oeis-a266230.R3.H1` --- the class hypothesis of R3 is unconditional

Target: `OMA.R_oeis_a266230_R3.H1`, i.e.

  `∀ m : ℤ, (m = 0 ∨ <thirteen residue classes>) → ∃ x y z : ℤ, 0 < x ∧ 0 < y ∧ 0 < z ∧ m + x^2 = y^3 + z^3`

so this file proves the explicit class hypothesis of `reductions/oeis-a266230.R3.lean`
outright: R3 reduces A266230 to the primitive hypothesis `H2` alone.

The thirteen classes are new mathematics, not a re-encoding: each is an exact polynomial identity
`x(t)^2 = y(t)^3 + z(t)^3 - (A t + B)` with integer coordinates, covering the whole residue class on a
half-line, and seven of the thirteen classes are new beyond the merged R1 and the open R2. `H2` of
R3 is the residual primitive case left over after this proved block, strictly smaller than R1's `H2`.
Source-path/PR attribution: classes 1–2 from reductions/oeis-a266230.R1.lean; classes 3–6 from reductions/oeis-a266230.R2.lean / PR #170867; class 8 from Math StackExchange question 4958101, comment 10609492.

Thirteen classes, all kernel-checked here with no `sorry`, no `axiom`, no `native_decide`:

  1.  `m % 42 = 5`    ∧ `m ≤ 5`           (`m = 5 - 42t`, `t ≥ 0`)      [class of R1]
  2.  `m % 54 = 27`   ∧ `81 ≤ m`          (`m = 54t + 81`, `t ≥ 0`)      [class of R1]
  3.  `m % 72 = 0`                              (`m = 72t - 72`)               [class of R2]
  4.  `m % 336 = 272`                           (`m = 336t - 64`)              [class of R2]
  5.  `m % 336 = 320`                           (`m = 336t - 352`)             [class of R2]
  6.  `m % 192 = 112`                           (`m = 192t - 1040`)            [class of R2]
  7.  `m % 4032 = 3440`                         (`m = 4032t + 3440`)
  8.  `m % 6144 = 1024`                         (`m = 6144t - 29696`)
  9.  `m % 192 = 176`  ∧ `-16 ≤ m`          (`m = 192t + 176`, `t ≥ -1`)
  10. `m % 342 = 299`  ∧ `2693 ≤ m`         (`m = 342t - 1753`, `t ≥ 13`)
  11. `m % 630 = 47`   ∧ `677 ≤ m`          (`m = 630t - 6883`, `t ≥ 12`)
  12. `m % 756 = 243`  ∧ `m ≤ -1269`        (`m = 4023 - 756t`, `t ≥ 7`)
  13. `m % 780 = 23`   ∧ `803 ≤ m`          (`m = 780t - 6997`, `t ≥ 10`)

For each family: the polynomial identity by `ring`; positivity of the cube bases by
`positivity`/`nlinarith [sq_nonneg …]` from the range hypothesis; `x ≠ 0` by a sign bound
and `rw [sq_abs]`; the finitely many exceptional parameters by an explicit witness
discharged with `norm_num`.  `coverR3` converts each `%`-condition into its `t` using
`Int.emod_add_mul_ediv m k` (`m % k + k * (m / k) = m`).

The standalone copy of this class block, with `#print axioms` for every declaration, is
`omega_r3_classes.lean` (outside `reductions/` and `proofs/`, so no linter restriction on
extra declarations); there each of the fourteen declarations is reported to depend on
`[propext, Classical.choice, Quot.sound]` only.
-/

namespace OMA.R3Classes


/-! ## Class 1: `m ≡ 5 (mod 42)`, `m ≤ 5`   (`m = 5 - 42t`, `t ≥ 0`) -/

lemma id42 (t : ℤ) :
    (t ^ 3 + 3 * t ^ 2 + 9 * t + 11)^2 = (2 * t + 1)^3 + (t ^ 2 + 2 * t + 5)^3 - (5 - 42 * t) := by
  ring

theorem fam42 : ∀ t : ℤ, 0 ≤ t →
    ∃ x y z : ℤ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (5 - 42 * t) + x^2 = y^3 + z^3 := by
  intro t ht
  refine ⟨t ^ 3 + 3 * t ^ 2 + 9 * t + 11, 2 * t + 1, t ^ 2 + 2 * t + 5, ?_, ?_, ?_, ?_⟩ <;>
    first | positivity | ring

/-! ## Class 2: `m ≡ 27 (mod 54)`, `81 ≤ m`   (`m = 54t + 81`, `t ≥ 0`) -/

lemma id54 (t : ℤ) :
    (t ^ 3 + 9 * t ^ 2 + 21 * t + 13)^2 = (2 * t + 5)^3 + (t ^ 2 + 6 * t + 5)^3 - (54 * t + 81) := by
  ring

theorem fam54 : ∀ t : ℤ, 0 ≤ t →
    ∃ x y z : ℤ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (54 * t + 81) + x^2 = y^3 + z^3 := by
  intro t ht
  refine ⟨t ^ 3 + 9 * t ^ 2 + 21 * t + 13, 2 * t + 5, t ^ 2 + 6 * t + 5, ?_, ?_, ?_, ?_⟩ <;>
    first | positivity | ring


/-! ## Class 3: `m ≡ 0 (mod 72)`   (`m = 72t - 72`) -/

lemma id72 (t : ℤ) :
    (3*t^3 - 6*t^2 + 12*t - 12)^2 = (t^2-4*t+4)^3 + (2*t^2-2*t+2)^3 - (72*t-72) := by
  ring

theorem fam72 : ∀ t : ℤ, ∃ x y z : ℤ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (72*t - 72) + x^2 = y^3 + z^3 := by
  intro t
  by_cases ht : t = 2
  · subst ht; exact ⟨21, 1, 8, by norm_num⟩
  · have h2 : t - 2 ≠ 0 := by intro h; exact ht (by linarith)
    have hy : 0 < t^2-4*t+4 := by
      rw [show t^2-4*t+4 = (t-2)*(t-2) by ring]
      exact mul_self_pos.mpr h2
    have hz : 0 < 2*t^2-2*t+2 := by nlinarith [sq_nonneg (2*t-1)]
    have hxne : 3*t^3-6*t^2+12*t-12 ≠ 0 := by
      intro h0
      by_cases h1 : t ≤ 1
      · have hneg : 3*t^3-6*t^2+12*t-12 < 0 := by nlinarith [sq_nonneg t]
        linarith
      · have hge : (2:ℤ) ≤ t := by omega
        have hpos : 0 < 3*t^3-6*t^2+12*t-12 := by nlinarith [sq_nonneg t]
        linarith
    refine ⟨|3*t^3-6*t^2+12*t-12|, t^2-4*t+4, 2*t^2-2*t+2, ?_, hy, hz, ?_⟩
    · exact abs_pos.mpr hxne
    · rw [sq_abs]; linarith [id72 t]


/-! ## Classes 4-5: `m ≡ 272` and `m ≡ 320 (mod 336)`   (`m = 336t - 64`, `m = 336t - 352`) -/

lemma idA (t : ℤ) :
    (98*t^3 + 84*t^2 - 6)^2 = (7*t^2+13*t-1)^3 + (21*t^2+11*t-3)^3 - (336*t - 64) := by
  ring

lemma idB (t : ℤ) :
    (98*t^3 - 168*t^2 + 72*t - 6)^2 = (7*t^2+t-7)^3 + (21*t^2-25*t+3)^3 - (336*t - 352) := by
  ring

theorem famA : ∀ t : ℤ, ∃ x y z : ℤ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (336*t - 64) + x^2 = y^3 + z^3 := by
  intro t
  by_cases h0 : t = 0
  · subst h0; exact ⟨48, 8, 12, by norm_num⟩
  by_cases hm1 : t = -1
  · subst hm1; exact ⟨34, 3, 9, by norm_num⟩
  have main : t ≤ -2 ∨ 1 ≤ t := by omega
  have hy : 0 < 7*t^2+13*t-1 := by
    rcases main with h | h
    · nlinarith [sq_nonneg t]
    · nlinarith [sq_nonneg t]
  have hz : 0 < 21*t^2+11*t-3 := by
    rcases main with h | h
    · nlinarith [sq_nonneg t]
    · nlinarith [sq_nonneg t]
  have hxne : 98*t^3 + 84*t^2 - 6 ≠ 0 := by
    intro hx
    rcases main with h | h
    · have : 98*t^3 + 84*t^2 - 6 < 0 := by nlinarith [sq_nonneg t]
      linarith
    · have : 0 < 98*t^3 + 84*t^2 - 6 := by nlinarith [sq_nonneg t]
      linarith
  refine ⟨|98*t^3 + 84*t^2 - 6|, 7*t^2+13*t-1, 21*t^2+11*t-3, ?_, hy, hz, ?_⟩
  · exact abs_pos.mpr hxne
  · rw [sq_abs]; linarith [idA t]

theorem famB : ∀ t : ℤ, ∃ x y z : ℤ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (336*t - 352) + x^2 = y^3 + z^3 := by
  intro t
  by_cases h0 : t = 0
  · subst h0; exact ⟨19, 1, 2, by norm_num⟩
  by_cases hm1 : t = -1
  · subst hm1; exact ⟨34, 5, 7, by norm_num⟩
  by_cases h1 : t = 1
  · subst h1; exact ⟨5, 1, 2, by norm_num⟩
  have main : t ≤ -2 ∨ 2 ≤ t := by omega
  have hy : 0 < 7*t^2+t-7 := by
    rcases main with h | h
    · nlinarith [sq_nonneg t]
    · nlinarith [sq_nonneg t]
  have hz : 0 < 21*t^2-25*t+3 := by
    rcases main with h | h
    · nlinarith [sq_nonneg t]
    · nlinarith [sq_nonneg t]
  have hxne : 98*t^3 - 168*t^2 + 72*t - 6 ≠ 0 := by
    intro hx
    rcases main with h | h
    · have : 98*t^3 - 168*t^2 + 72*t - 6 < 0 := by nlinarith [sq_nonneg t]
      linarith
    · have : 0 < 98*t^3 - 168*t^2 + 72*t - 6 := by nlinarith [sq_nonneg t]
      linarith
  refine ⟨|98*t^3 - 168*t^2 + 72*t - 6|, 7*t^2+t-7, 21*t^2-25*t+3, ?_, hy, hz, ?_⟩
  · exact abs_pos.mpr hxne
  · rw [sq_abs]; linarith [idB t]


/-! ## Class 6: `m ≡ 112 (mod 192)`   (`m = 192t - 1040`) -/

lemma idC (t : ℤ) :
    (4*t^3-60*t^2+312*t-572)^2 = (2*t^2-22*t+64)^3 + (2*t^2-18*t+40)^3 - (192*t-1040) := by
  ring

theorem famC : ∀ t : ℤ, ∃ x y z : ℤ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (192*t - 1040) + x^2 = y^3 + z^3 := by
  intro t
  by_cases h4 : t = 4
  · subst h4; exact ⟨20, 4, 4, by norm_num⟩
  by_cases h5 : t = 5
  · subst h5; exact ⟨36, 6, 10, by norm_num⟩
  have main : t ≤ 3 ∨ 6 ≤ t := by omega
  have hy : 0 < 2*t^2-22*t+64 := by nlinarith [sq_nonneg (2*t-11)]
  have hz : 0 < 2*t^2-18*t+40 := by
    rcases main with h | h
    · nlinarith [sq_nonneg t]
    · nlinarith [sq_nonneg t]
  have hxne : 4*t^3-60*t^2+312*t-572 ≠ 0 := by
    intro hx
    rcases main with h | h
    · have : 4*t^3-60*t^2+312*t-572 < 0 := by nlinarith [sq_nonneg t]
      linarith
    · have : 0 < 4*t^3-60*t^2+312*t-572 := by nlinarith [sq_nonneg t]
      linarith
  refine ⟨|4*t^3-60*t^2+312*t-572|, 2*t^2-22*t+64, 2*t^2-18*t+40, ?_, hy, hz, ?_⟩
  · exact abs_pos.mpr hxne
  · rw [sq_abs]; linarith [idC t]


/-! ## Class 7: `m ≡ 3440 (mod 4032)`   (`m = 4032t + 3440`) -/

lemma idD (t : ℤ) :
    (98*t^3+378*t^2+504*t+212)^2 = (7*t^2+27*t+12)^3 + (21*t^2+53*t+36)^3 - (4032*t+3440) := by
  ring

theorem famD : ∀ t : ℤ, ∃ x y z : ℤ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4032*t + 3440) + x^2 = y^3 + z^3 := by
  intro t
  by_cases h3 : t = -3
  · subst h3; exact ⟨159, 10, 25, by norm_num⟩
  by_cases h2 : t = -2
  · subst h2; exact ⟨75, 1, 10, by norm_num⟩
  by_cases h1 : t = -1
  · subst h1; exact ⟨32, 6, 6, by norm_num⟩
  have main : t ≤ -4 ∨ 0 ≤ t := by omega
  have hy : 0 < 7*t^2+27*t+12 := by
    rcases main with h | h
    · nlinarith [sq_nonneg t]
    · nlinarith [sq_nonneg t]
  have hz : 0 < 21*t^2+53*t+36 := by nlinarith [sq_nonneg (42*t+53)]
  have hxne : 98*t^3+378*t^2+504*t+212 ≠ 0 := by
    intro hx
    rcases main with h | h
    · have : 98*t^3+378*t^2+504*t+212 < 0 := by nlinarith [sq_nonneg t]
      linarith
    · have : 0 < 98*t^3+378*t^2+504*t+212 := by nlinarith [sq_nonneg t]
      linarith
  refine ⟨|98*t^3+378*t^2+504*t+212|, 7*t^2+27*t+12, 21*t^2+53*t+36, ?_, hy, hz, ?_⟩
  · exact abs_pos.mpr hxne
  · rw [sq_abs]; linarith [idD t]


/-! ## Class 8: `m ≡ 1024 (mod 6144)`   (`m = 6144t - 29696`) -/

lemma idE (t : ℤ) :
    (4*t^3-48*t^2+240*t-544)^2 = (2*t^2-20*t+64)^3 + (2*t^2-12*t+16)^3 - (6144*t-29696) := by
  ring

theorem famE : ∀ t : ℤ, ∃ x y z : ℤ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (6144*t - 29696) + x^2 = y^3 + z^3 := by
  intro t
  by_cases h2 : t = 2
  · subst h2; exact ⟨132, 2, 2, by norm_num⟩
  by_cases h3 : t = 3
  · subst h3; exact ⟨160, 8, 24, by norm_num⟩
  by_cases h4 : t = 4
  · subst h4; exact ⟨288, 24, 40, by norm_num⟩
  by_cases h5 : t = 5
  · subst h5; exact ⟨44, 6, 14, by norm_num⟩
  have main : t ≤ 1 ∨ 6 ≤ t := by omega
  have hy : 0 < 2*t^2-20*t+64 := by nlinarith [sq_nonneg (2*t-10)]
  have hz : 0 < 2*t^2-12*t+16 := by
    rcases main with h | h
    · nlinarith [sq_nonneg t]
    · nlinarith [sq_nonneg t]
  have hxne : 4*t^3-48*t^2+240*t-544 ≠ 0 := by
    intro hx
    rcases main with h | h
    · have : 4*t^3-48*t^2+240*t-544 < 0 := by nlinarith [sq_nonneg t]
      linarith
    · have : 0 < 4*t^3-48*t^2+240*t-544 := by nlinarith [sq_nonneg t]
      linarith
  refine ⟨|4*t^3-48*t^2+240*t-544|, 2*t^2-20*t+64, 2*t^2-12*t+16, ?_, hy, hz, ?_⟩
  · exact abs_pos.mpr hxne
  · rw [sq_abs]; linarith [idE t]


/-! ## Class 9: `m ≡ 176 (mod 192)`, `-16 ≤ m`   (`m = 192t + 176`, `t ≥ -1`) -/

/-- Class `m ≡ 176 (mod 192)` (one-sided: `t ≥ -1`, i.e. every `m ≡ 176 (mod 192)` with `m ≥ -16`). -/
lemma idF (t : ℤ) :
    (t^3+12*t^2+36*t+20)^2 = (2*t+4)^3 + (t^2+8*t+8)^3 - (192*t+176) := by
  ring

theorem famF : ∀ t : ℤ, -1 ≤ t → ∃ x y z : ℤ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (192*t + 176) + x^2 = y^3 + z^3 := by
  intro t ht
  by_cases h0 : t = -1
  · subst h0; exact ⟨5, 2, 1, by norm_num⟩
  have main : (0:ℤ) ≤ t := by omega
  have hy : 0 < 2*t+4 := by nlinarith
  have hz : 0 < t^2+8*t+8 := by nlinarith [sq_nonneg (t+4)]
  have hxne : t^3+12*t^2+36*t+20 ≠ 0 := by
    intro hx
    have hpos : 0 < t^3+12*t^2+36*t+20 := by nlinarith [sq_nonneg t]
    linarith
  refine ⟨|t^3+12*t^2+36*t+20|, 2*t+4, t^2+8*t+8, ?_, hy, hz, ?_⟩
  · exact abs_pos.mpr hxne
  · rw [sq_abs]; linarith [idF t]


/-! ## Class 10: `m ≡ 299 (mod 342)`, `2693 ≤ m`   (`m = 342t - 1753`, `t ≥ 13`) -/

/-- Class `m ≡ 299 (mod 342)`, one-sided (`t ≥ 13`, i.e. `m ≥ 2693`). New class: stated in no
    merged or open file per the literature/referee reports. -/
lemma idG (t : ℤ) :
    (t^3-24*t^2+210*t-652)^2 = (2*t-25)^3 + (t^2-16*t+76)^3 - (342*t-1753) := by
  ring

theorem famG : ∀ t : ℤ, 13 ≤ t → ∃ x y z : ℤ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (342*t - 1753) + x^2 = y^3 + z^3 := by
  intro t ht
  have hy : 0 < 2*t-25 := by linarith
  have hz : 0 < t^2-16*t+76 := by nlinarith [sq_nonneg (t-8)]
  have hxne : t^3-24*t^2+210*t-652 ≠ 0 := by
    intro hx
    have hpos : 0 < t^3-24*t^2+210*t-652 := by nlinarith [sq_nonneg (t-8)]
    linarith
  refine ⟨|t^3-24*t^2+210*t-652|, 2*t-25, t^2-16*t+76, ?_, hy, hz, ?_⟩
  · exact abs_pos.mpr hxne
  · rw [sq_abs]; linarith [idG t]


/-! ## Class 11: `m ≡ 47 (mod 630)`, `677 ≤ m`   (`m = 630t - 6883`, `t ≥ 12`) -/

/-- Class `m ≡ 47 (mod 630)`, one-sided (`t ≥ 12`, i.e. `m ≥ 677`). New class. -/
lemma idH (t : ℤ) :
    (t^3-21*t^2+129*t-213)^2 = (2*t-23)^3 + (t^2-14*t+37)^3 - (630*t-6883) := by
  ring

theorem famH : ∀ t : ℤ, 12 ≤ t → ∃ x y z : ℤ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (630*t - 6883) + x^2 = y^3 + z^3 := by
  intro t ht
  have hy : 0 < 2*t-23 := by linarith
  have hz : 0 < t^2-14*t+37 := by nlinarith [sq_nonneg (t-7)]
  have hxne : t^3-21*t^2+129*t-213 ≠ 0 := by
    intro hx
    have hpos : 0 < t^3-21*t^2+129*t-213 := by nlinarith [sq_nonneg (t-7), sq_nonneg (t-12)]
    linarith
  refine ⟨|t^3-21*t^2+129*t-213|, 2*t-23, t^2-14*t+37, ?_, hy, hz, ?_⟩
  · exact abs_pos.mpr hxne
  · rw [sq_abs]; linarith [idH t]


/-! ## Classes 12-13: `m ≡ 243 (mod 756)`, `m ≤ -1269` and `m ≡ 23 (mod 780)`, `803 ≤ m` -/

/-- Class `m ≡ 243 (mod 756)`, one-sided in the negative direction (`t ≥ 7`, i.e. `m ≤ −1269`). New class. -/
lemma idI (t : ℤ) :
    (t^3-18*t^2+120*t-256)^2 = (4*t-25)^3 + (t^2-12*t+44)^3 - (-756*t+4023) := by
  ring

theorem famI : ∀ t : ℤ, 7 ≤ t → ∃ x y z : ℤ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (-756*t + 4023) + x^2 = y^3 + z^3 := by
  intro t ht
  have hy : 0 < 4*t-25 := by linarith
  have hz : 0 < t^2-12*t+44 := by nlinarith [sq_nonneg (t-6)]
  have hxne : t^3-18*t^2+120*t-256 ≠ 0 := by
    intro hx
    have hpos : 0 < t^3-18*t^2+120*t-256 := by nlinarith [sq_nonneg (t-6), sq_nonneg (t-7)]
    linarith
  refine ⟨|t^3-18*t^2+120*t-256|, 4*t-25, t^2-12*t+44, ?_, hy, hz, ?_⟩
  · exact abs_pos.mpr hxne
  · rw [sq_abs]; linarith [idI t]

/-- Class `m ≡ 23 (mod 780)`, one-sided (`t ≥ 10`, i.e. `m ≥ 803`). New class. -/
lemma idJ (t : ℤ) :
    (t^3-21*t^2+135*t-227)^2 = (4*t-29)^3 + (t^2-14*t+41)^3 - (780*t-6997) := by
  ring

theorem famJ : ∀ t : ℤ, 10 ≤ t → ∃ x y z : ℤ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (780*t - 6997) + x^2 = y^3 + z^3 := by
  intro t ht
  have hy : 0 < 4*t-29 := by linarith
  have hz : 0 < t^2-14*t+41 := by nlinarith [sq_nonneg (t-7), sq_nonneg (t-10)]
  have hxne : t^3-21*t^2+135*t-227 ≠ 0 := by
    intro hx
    have hpos : 0 < t^3-21*t^2+135*t-227 := by nlinarith [sq_nonneg (t-9), sq_nonneg (t-10)]
    linarith
  refine ⟨|t^3-21*t^2+135*t-227|, 4*t-29, t^2-14*t+41, ?_, hy, hz, ?_⟩
  · exact abs_pos.mpr hxne
  · rw [sq_abs]; linarith [idJ t]


/-! ## Assembly: the thirteen classes as one disjunction -/

/-- Every `m` in one of the thirteen residue classes above is a solution.  Each disjunct is
converted to the parameter `t` of its family using `Int.emod_add_mul_ediv m k`
(`m % k + k * (m / k) = m`). -/
theorem coverR3 (m : ℤ)
    (h : m % 42 = 5 ∧ m ≤ 5 ∨ m % 54 = 27 ∧ 81 ≤ m ∨ m % 72 = 0 ∨ m % 336 = 272 ∨
         m % 336 = 320 ∨ m % 192 = 112 ∨ m % 4032 = 3440 ∨ m % 6144 = 1024 ∨
         (m % 192 = 176 ∧ -16 ≤ m) ∨ (m % 342 = 299 ∧ 2693 ≤ m) ∨ (m % 630 = 47 ∧ 677 ≤ m) ∨
         (m % 756 = 243 ∧ m ≤ -1269) ∨ (m % 780 = 23 ∧ 803 ≤ m)) :
    ∃ x y z : ℤ, 0 < x ∧ 0 < y ∧ 0 < z ∧ m + x^2 = y^3 + z^3 := by
  have e42 := Int.emod_add_mul_ediv m 42
  have e54 := Int.emod_add_mul_ediv m 54
  have e72 := Int.emod_add_mul_ediv m 72
  have e336 := Int.emod_add_mul_ediv m 336
  have e192 := Int.emod_add_mul_ediv m 192
  have e4032 := Int.emod_add_mul_ediv m 4032
  have e6144 := Int.emod_add_mul_ediv m 6144
  have e342 := Int.emod_add_mul_ediv m 342
  have e630 := Int.emod_add_mul_ediv m 630
  have e756 := Int.emod_add_mul_ediv m 756
  have e780 := Int.emod_add_mul_ediv m 780
  rcases h with ⟨h, hm⟩ | ⟨h, hm⟩ | h | h | h | h | h | h | ⟨h, hm⟩ | ⟨h, hm⟩ |
    ⟨h, hm⟩ | ⟨h, hm⟩ | ⟨h, hm⟩
  · -- m ≡ 5 (mod 42), m ≤ 5 :  m = 5 - 42 * (-(m / 42))
    have ht : (0 : ℤ) ≤ -(m / 42) := by omega
    obtain ⟨x, y, z, hx, hy, hz, he⟩ := fam42 (-(m / 42)) ht
    exact ⟨x, y, z, hx, hy, hz, by linarith⟩
  · -- m ≡ 27 (mod 54), 81 ≤ m :  m = 54 * (m / 54 - 1) + 81
    have ht : (0 : ℤ) ≤ m / 54 - 1 := by omega
    obtain ⟨x, y, z, hx, hy, hz, he⟩ := fam54 (m / 54 - 1) ht
    exact ⟨x, y, z, hx, hy, hz, by linarith⟩
  · -- m ≡ 0 (mod 72) :  m = 72 * (m / 72 + 1) - 72
    obtain ⟨x, y, z, hx, hy, hz, he⟩ := fam72 (m / 72 + 1)
    exact ⟨x, y, z, hx, hy, hz, by linarith⟩
  · -- m ≡ 272 (mod 336) :  m = 336 * (m / 336 + 1) - 64
    obtain ⟨x, y, z, hx, hy, hz, he⟩ := famA (m / 336 + 1)
    exact ⟨x, y, z, hx, hy, hz, by linarith⟩
  · -- m ≡ 320 (mod 336) :  m = 336 * (m / 336 + 2) - 352
    obtain ⟨x, y, z, hx, hy, hz, he⟩ := famB (m / 336 + 2)
    exact ⟨x, y, z, hx, hy, hz, by linarith⟩
  · -- m ≡ 112 (mod 192) :  m = 192 * (m / 192 + 6) - 1040
    obtain ⟨x, y, z, hx, hy, hz, he⟩ := famC (m / 192 + 6)
    exact ⟨x, y, z, hx, hy, hz, by linarith⟩
  · -- m ≡ 3440 (mod 4032) :  m = 4032 * (m / 4032) + 3440
    obtain ⟨x, y, z, hx, hy, hz, he⟩ := famD (m / 4032)
    exact ⟨x, y, z, hx, hy, hz, by linarith⟩
  · -- m ≡ 1024 (mod 6144) :  m = 6144 * (m / 6144 + 5) - 29696
    obtain ⟨x, y, z, hx, hy, hz, he⟩ := famE (m / 6144 + 5)
    exact ⟨x, y, z, hx, hy, hz, by linarith⟩
  · -- m ≡ 176 (mod 192), -16 ≤ m :  m = 192 * (m / 192) + 176
    have ht : (-1 : ℤ) ≤ m / 192 := by omega
    obtain ⟨x, y, z, hx, hy, hz, he⟩ := famF (m / 192) ht
    exact ⟨x, y, z, hx, hy, hz, by linarith⟩
  · -- m ≡ 299 (mod 342), 2693 ≤ m :  m = 342 * (m / 342 + 6) - 1753
    have ht : (13 : ℤ) ≤ m / 342 + 6 := by omega
    obtain ⟨x, y, z, hx, hy, hz, he⟩ := famG (m / 342 + 6) ht
    exact ⟨x, y, z, hx, hy, hz, by linarith⟩
  · -- m ≡ 47 (mod 630), 677 ≤ m :  m = 630 * (m / 630 + 11) - 6883
    have ht : (12 : ℤ) ≤ m / 630 + 11 := by omega
    obtain ⟨x, y, z, hx, hy, hz, he⟩ := famH (m / 630 + 11) ht
    exact ⟨x, y, z, hx, hy, hz, by linarith⟩
  · -- m ≡ 243 (mod 756), m ≤ -1269 :  m = -756 * (-(m / 756) + 5) + 4023
    have ht : (7 : ℤ) ≤ -(m / 756) + 5 := by omega
    obtain ⟨x, y, z, hx, hy, hz, he⟩ := famI (-(m / 756) + 5) ht
    exact ⟨x, y, z, hx, hy, hz, by linarith⟩
  · -- m ≡ 23 (mod 780), 803 ≤ m :  m = 780 * (m / 780 + 9) - 6997
    have ht : (10 : ℤ) ≤ m / 780 + 9 := by omega
    obtain ⟨x, y, z, hx, hy, hz, he⟩ := famJ (m / 780 + 9) ht
    exact ⟨x, y, z, hx, hy, hz, by linarith⟩

end OMA.R3Classes

/-- `H1` of reduction R3: the thirteen classes are unconditional, and `m = 0` is the witness
`(x, y, z) = (3, 1, 2)`. -/
theorem OMA.solution : OMA.R_oeis_a266230_R3.H1 := by
  rintro m (rfl | h)
  · exact ⟨3, 1, 2, by norm_num⟩
  · exact OMA.R3Classes.coverR3 m h
