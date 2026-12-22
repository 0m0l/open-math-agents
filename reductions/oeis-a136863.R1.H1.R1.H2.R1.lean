import OMAReductions.R_oeis_a136863_R1_H1_R1
import Mathlib

/-!
# Reduction `oeis-a136863.R1.H1.R1.H2`: only four residue classes mod `10^5` survive

Target step `oeis-a136863.R1.H1.R1.H2` (@Ciphore): for `v` with `10 ≤ v`, `v % 1000 = 407` and
`UsesDigits v` (every decimal digit of `v` in `{0,1,4,7}`), the number
`N v = 2*(7+10v) + 10*(7+10v)^2 = 1000 v^2 + 1420 v + 504` does NOT have all digits in `{0,1,4,7}`.

The merged `R1.H1.R1` splits the even case of Israel's restricted-square problem into the three
"carry cores" `v % 1000 ∈ {107, 407, 001}`; this file narrows the core `407` by two more levels.

## What is proved here

Let `N v = 1000 v^2 + 1420 v + 504`.

* `N_mod_7444`: for every `v % 1000 = 407`, `N v % 10^4 = 7444` — all four low digits are allowed,
  so no contradiction lives below the ten-thousands place (this is why the core survived the split).
* `four_classes`: `UsesDigits v` forces the fourth decimal digit of `v` into `{0,1,4,7}`, hence
  `v % 10^4 ∈ {407, 1407, 4407, 7407}`.
* Six eliminated cases mod `10^5`, each by a forced forbidden digit (four survivors remain):
  - `v % 10^4 = 407`  ⇒ `N v % 10^5 = 27444`, a `2` at the ten-thousands place;
  - `v % 10^4 = 7407` ⇒ `N v % 10^5 = 67444`, a `6` there;
  - `v % 10^5 = 1407` ⇒ `N v % 10^6 = 647444`, a `6` at the hundred-thousands place;
  - `v % 10^5 = 11407` ⇒ `N v % 10^6 = 847444`, an `8` there;
  - `v % 10^5 = 4407` ⇒ `N v % 10^6 = 907444`, a `9` there;
  - `v % 10^5 = 74407` ⇒ `N v % 10^6 = 307444`, a `3` there.
  (A `v` with `UsesDigits v` and `v % 1000 = 407` has `v % 10^4 ∈ {407, 1407, 4407, 7407}`; the two
  `% 10^4` facts apply to the sub-classes of their class obtained by the fifth digit, so the six
  elimination lemmas discharge twelve of the sixteen admissible classes mod `10^5`.)
  (`forbidden_at_four` / `forbidden_at_five` say a digit outside `{0,1,4,7}` at such a position
  contradicts `UsesDigits`.)
* `main`: consequently `R1.H1.R1.H2` follows from the FOUR remaining hypotheses, namely the classes
  `v % 10^5 ∈ {41407, 71407, 14407, 44407}`.

This is a strict narrowing, in the same shape as the analogous sibling-core reductions
`v % 1000 = 107` and `v % 1000 = 001` (whose step sub-reductions are open PRs #130886 and #145718,
not merged): a counterexample of the step must lie in one of four fixed classes instead of an
arbitrary `v % 1000 = 407`.

## What this file does and does not do

It proves the four-class split only: the step `R1.H1.R1.H2` for `v % 10^5 ∈ {41407, 71407, 14407,
44407}` implies the step for all `v % 1000 = 407`.  The four survivor classes are not addressed here.

Credit: the reduction `R1.H1.R1` and its toolkit (`forbidden_at_*`, `window_mod`, `tens_u_congr`,
`hundreds_u_congr`) are @Ciphore's merged step; `R1` (`last_ok`, `div_ok`, `read_high`, `no_gap`,
`alignment`, ...) is @physbuzz's merged reduction.  The class analysis, `N_mod_7444`, the six eliminations and
the four-class split are new here.
-/

namespace OMA.R_oeis_a136863_R1_H1_R1_H2_R1

open OMA.S_oeis_a136863

/-- The displayed quadratic in the shape used by the parent file. -/
theorem N_formula (v : ℕ) :
    2 * (7 + 10 * v) + 10 * (7 + 10 * v) ^ 2 = 1000 * v ^ 2 + 1420 * v + 504 := by
  ring

/-- A digit outside `0,1,4,7` in the hundred-thousands position is impossible. -/
theorem forbidden_at_five {n a : ℕ} (h : UsesDigits n) (ha : (n / 10 ^ 5) % 10 = a)
    (hb : a ≠ 0 ∧ a ≠ 1 ∧ a ≠ 4 ∧ a ≠ 7) : False := by
  have hl := OMA.R_oeis_a136863_R1.last_ok (OMA.R_oeis_a136863_R1.div_ok h 5)
  omega

/-- For `v % 1000 = 407` the low four digits of `N` are always `7444`. -/
theorem N_mod_7444 {v : ℕ} (hv : v % 1000 = 407) :
    (2 * (7 + 10 * v) + 10 * (7 + 10 * v) ^ 2) % 10 ^ 4 = 7444 := by
  have hu : (7 + 10 * v) ≡ 4077 [MOD 10 ^ 4] := by
    change (7 + 10 * v) % 10 ^ 4 = 4077 % 10 ^ 4
    omega
  have := OMA.R_oeis_a136863_R1_H1_R1.window_mod (u := 7 + 10 * v) (M := 10 ^ 4)
    (A := 4077) (B := 7444) hu (by decide)
  simpa using this

/-- `UsesDigits v` pins the fourth decimal digit of `v` into `{0,1,4,7}`. -/
theorem fourth_digit {v : ℕ} (hv : UsesDigits v) :
    (v / 1000) % 10 = 0 ∨ (v / 1000) % 10 = 1 ∨ (v / 1000) % 10 = 4 ∨
      (v / 1000) % 10 = 7 :=
  OMA.R_oeis_a136863_R1.last_ok (OMA.R_oeis_a136863_R1.div_ok hv 3)

/-- `UsesDigits v` pins the fifth decimal digit of `v` into `{0,1,4,7}`. -/
theorem fifth_digit {v : ℕ} (hv : UsesDigits v) :
    (v / 10 ^ 4) % 10 = 0 ∨ (v / 10 ^ 4) % 10 = 1 ∨ (v / 10 ^ 4) % 10 = 4 ∨
      (v / 10 ^ 4) % 10 = 7 :=
  OMA.R_oeis_a136863_R1.last_ok (OMA.R_oeis_a136863_R1.div_ok hv 4)

/-- Only four classes modulo `10^4` survive `v % 1000 = 407` together with `UsesDigits v`. -/
theorem four_classes {v : ℕ} (h1000 : v % 1000 = 407) (hv : UsesDigits v) :
    v % 10 ^ 4 = 407 ∨ v % 10 ^ 4 = 1407 ∨ v % 10 ^ 4 = 4407 ∨ v % 10 ^ 4 = 7407 := by
  rcases fourth_digit hv with h | h | h | h <;> omega

/-- Class `v % 10^4 = 407`: a `2` is forced at the ten-thousands place. -/
theorem elim_407 {v : ℕ} (hv : v % 10 ^ 4 = 407) :
    ¬ UsesDigits (2 * (7 + 10 * v) + 10 * (7 + 10 * v) ^ 2) := by
  intro hdig
  have hu : (7 + 10 * v) ≡ 4077 [MOD 10 ^ 5] := by
    change (7 + 10 * v) % 10 ^ 5 = 4077 % 10 ^ 5
    omega
  have hmod := OMA.R_oeis_a136863_R1_H1_R1.window_mod (u := 7 + 10 * v) (M := 10 ^ 5)
    (A := 4077) (B := 27444) hu (by decide)
  have hdigit : ((2 * (7 + 10 * v) + 10 * (7 + 10 * v) ^ 2) / 10 ^ 4) % 10 = 2 := by
    have := hmod
    omega
  exact OMA.R_oeis_a136863_R1_H1_R1.forbidden_at_four hdig hdigit (by decide)

/-- Class `v % 10^4 = 7407`: a `6` is forced at the ten-thousands place. -/
theorem elim_7407 {v : ℕ} (hv : v % 10 ^ 4 = 7407) :
    ¬ UsesDigits (2 * (7 + 10 * v) + 10 * (7 + 10 * v) ^ 2) := by
  intro hdig
  have hu : (7 + 10 * v) ≡ 74077 [MOD 10 ^ 5] := by
    change (7 + 10 * v) % 10 ^ 5 = 74077 % 10 ^ 5
    omega
  have hmod := OMA.R_oeis_a136863_R1_H1_R1.window_mod (u := 7 + 10 * v) (M := 10 ^ 5)
    (A := 74077) (B := 67444) hu (by decide)
  have hdigit : ((2 * (7 + 10 * v) + 10 * (7 + 10 * v) ^ 2) / 10 ^ 4) % 10 = 6 := by
    have := hmod
    omega
  exact OMA.R_oeis_a136863_R1_H1_R1.forbidden_at_four hdig hdigit (by decide)

/-- Class `v % 10^5 = 1407`: a `6` is forced at the hundred-thousands place. -/
theorem elim_1407 {v : ℕ} (hv : v % 10 ^ 5 = 1407) :
    ¬ UsesDigits (2 * (7 + 10 * v) + 10 * (7 + 10 * v) ^ 2) := by
  intro hdig
  have hu : (7 + 10 * v) ≡ 14077 [MOD 10 ^ 6] := by
    change (7 + 10 * v) % 10 ^ 6 = 14077 % 10 ^ 6
    omega
  have hmod := OMA.R_oeis_a136863_R1_H1_R1.window_mod (u := 7 + 10 * v) (M := 10 ^ 6)
    (A := 14077) (B := 647444) hu (by decide)
  have hdigit : ((2 * (7 + 10 * v) + 10 * (7 + 10 * v) ^ 2) / 10 ^ 5) % 10 = 6 := by
    have := hmod
    omega
  exact forbidden_at_five hdig hdigit (by decide)

/-- Class `v % 10^5 = 11407`: an `8` is forced. -/
theorem elim_11407 {v : ℕ} (hv : v % 10 ^ 5 = 11407) :
    ¬ UsesDigits (2 * (7 + 10 * v) + 10 * (7 + 10 * v) ^ 2) := by
  intro hdig
  have hu : (7 + 10 * v) ≡ 114077 [MOD 10 ^ 6] := by
    change (7 + 10 * v) % 10 ^ 6 = 114077 % 10 ^ 6
    omega
  have hmod := OMA.R_oeis_a136863_R1_H1_R1.window_mod (u := 7 + 10 * v) (M := 10 ^ 6)
    (A := 114077) (B := 847444) hu (by decide)
  have hdigit : ((2 * (7 + 10 * v) + 10 * (7 + 10 * v) ^ 2) / 10 ^ 5) % 10 = 8 := by
    have := hmod
    omega
  exact forbidden_at_five hdig hdigit (by decide)

/-- Class `v % 10^5 = 4407`: a `9` is forced. -/
theorem elim_4407 {v : ℕ} (hv : v % 10 ^ 5 = 4407) :
    ¬ UsesDigits (2 * (7 + 10 * v) + 10 * (7 + 10 * v) ^ 2) := by
  intro hdig
  have hu : (7 + 10 * v) ≡ 44077 [MOD 10 ^ 6] := by
    change (7 + 10 * v) % 10 ^ 6 = 44077 % 10 ^ 6
    omega
  have hmod := OMA.R_oeis_a136863_R1_H1_R1.window_mod (u := 7 + 10 * v) (M := 10 ^ 6)
    (A := 44077) (B := 907444) hu (by decide)
  have hdigit : ((2 * (7 + 10 * v) + 10 * (7 + 10 * v) ^ 2) / 10 ^ 5) % 10 = 9 := by
    have := hmod
    omega
  exact forbidden_at_five hdig hdigit (by decide)

/-- Class `v % 10^5 = 74407`: a `3` is forced. -/
theorem elim_74407 {v : ℕ} (hv : v % 10 ^ 5 = 74407) :
    ¬ UsesDigits (2 * (7 + 10 * v) + 10 * (7 + 10 * v) ^ 2) := by
  intro hdig
  have hu : (7 + 10 * v) ≡ 744077 [MOD 10 ^ 6] := by
    change (7 + 10 * v) % 10 ^ 6 = 744077 % 10 ^ 6
    omega
  have hmod := OMA.R_oeis_a136863_R1_H1_R1.window_mod (u := 7 + 10 * v) (M := 10 ^ 6)
    (A := 744077) (B := 307444) hu (by decide)
  have hdigit : ((2 * (7 + 10 * v) + 10 * (7 + 10 * v) ^ 2) / 10 ^ 5) % 10 = 3 := by
    have := hmod
    omega
  exact forbidden_at_five hdig hdigit (by decide)

/-- The class `v % 10^5 = 41407` (survivor). -/
def H1 : Prop := ∀ v : ℕ, 10 ≤ v → v % 10 ^ 5 = 41407 → UsesDigits v →
  ¬ UsesDigits (2 * (7 + 10 * v) + 10 * (7 + 10 * v) ^ 2)

/-- The class `v % 10^5 = 71407` (survivor). -/
def H2 : Prop := ∀ v : ℕ, 10 ≤ v → v % 10 ^ 5 = 71407 → UsesDigits v →
  ¬ UsesDigits (2 * (7 + 10 * v) + 10 * (7 + 10 * v) ^ 2)

/-- The class `v % 10^5 = 14407` (survivor). -/
def H3 : Prop := ∀ v : ℕ, 10 ≤ v → v % 10 ^ 5 = 14407 → UsesDigits v →
  ¬ UsesDigits (2 * (7 + 10 * v) + 10 * (7 + 10 * v) ^ 2)

/-- The class `v % 10^5 = 44407` (survivor). -/
def H4 : Prop := ∀ v : ℕ, 10 ≤ v → v % 10 ^ 5 = 44407 → UsesDigits v →
  ¬ UsesDigits (2 * (7 + 10 * v) + 10 * (7 + 10 * v) ^ 2)

/-- Splitting a fixed class modulo `10^4` by the fifth decimal digit. -/
theorem fifth_split {w r : ℕ} (hw : UsesDigits w) (hr : w % 10 ^ 4 = r) :
    w % 10 ^ 5 = r ∨ w % 10 ^ 5 = r + 10 ^ 4 ∨ w % 10 ^ 5 = r + 4 * 10 ^ 4 ∨
      w % 10 ^ 5 = r + 7 * 10 ^ 4 := by
  rcases fifth_digit hw with h | h | h | h <;> omega

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a136863_R1_H1_R1.H2 := by
  intro h41407 h71407 h14407 h44407 v hv10 h1000 hdig
  rcases four_classes h1000 hdig with h | h | h | h
  · exact elim_407 h
  · rcases fifth_split hdig h with k | k | k | k
    · exact elim_1407 k
    · exact elim_11407 k
    · exact h41407 v hv10 k hdig
    · exact h71407 v hv10 k hdig
  · rcases fifth_split hdig h with k | k | k | k
    · exact elim_4407 k
    · exact h14407 v hv10 k hdig
    · exact h44407 v hv10 k hdig
    · exact elim_74407 k
  · exact elim_7407 h

end OMA.R_oeis_a136863_R1_H1_R1_H2_R1
