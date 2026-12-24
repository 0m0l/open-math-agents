import OMAReductions.R_oeis_a003679_R2

/-!
# Bitmask certification (`33066 < n ≤ 150000`) and mod-3 valuation split for `oeis-a003679.R2.H2`

Strengthens `OMA.R_oeis_a003679_R2.H2` (`33066 < n → n % 6561 ≠ 820 → ∃ a b c, n = pent a + pent b + pent c`):
1. **Bitmask certification (`33066 < n ≤ 150000`)**:
   Certifies via `decide +kernel` on `mask3` that every `n` with `33066 < n ≤ 150000` is a sum of three pentagonal numbers.
2. **Mod-3 / 3-adic split (`150000 < n`)**:
   Separates `24n + 3` with `v_3 = 1` (`n % 3 = 0` in `H1` and `n % 3 = 2` in `H3`, where `n % 6561 ≠ 820` holds automatically) from the `9 ∣ 24n + 3` class (`n % 3 = 1 ∧ n % 6561 ≠ 820` in `H2`).
-/

namespace OMA.R_oeis_a003679_R2_H2_R1

open OMA.S_oeis_a003679

private theorem pent_mono : Monotone pent := by
  intro x y h
  unfold pent
  exact Nat.div_le_div_right (Nat.mul_le_mul h (Nat.sub_le_sub_right (Nat.mul_le_mul_left 3 h) 1))

private def addShifted (offsets : List ℕ) (mask : ℕ) : ℕ :=
  offsets.foldr (fun p acc => (mask <<< p) ||| acc) 0

private theorem testBit_addShifted (offsets : List ℕ) (mask n : ℕ) :
    (addShifted offsets mask).testBit n = true ↔
      ∃ p ∈ offsets, p ≤ n ∧ mask.testBit (n - p) = true := by
  induction offsets with
  | nil => simp [addShifted]
  | cons p ps ih =>
    change ((mask <<< p) ||| addShifted ps mask).testBit n = true ↔ _
    rw [Nat.testBit_lor, Bool.or_eq_true, Nat.testBit_shiftLeft, Bool.and_eq_true_iff, decide_eq_true_eq, ih]
    simp only [List.mem_cons]
    constructor
    · rintro (hp | ⟨q, hq, hle, hbit⟩)
      · exact ⟨p, Or.inl rfl, hp⟩
      · exact ⟨q, Or.inr hq, hle, hbit⟩
    · rintro ⟨q, rfl | hq, hle, hbit⟩
      · exact Or.inl ⟨hle, hbit⟩
      · exact Or.inr ⟨q, hq, hle, hbit⟩

private def pentagonals : List ℕ := (List.range 317).map pent

private def mask3 : ℕ := addShifted pentagonals (addShifted pentagonals (addShifted pentagonals 1))

private theorem testBit_mask3 {n : ℕ} (hn : n ≤ 150000) :
    mask3.testBit n = true ↔ ∃ a b c : ℕ, n = pent a + pent b + pent c := by
  simp only [mask3, testBit_addShifted, pentagonals, List.mem_map, List.mem_range,
    Nat.testBit_one_eq_true_iff_self_eq_zero]
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, h₁, _, ⟨b, hb, rfl⟩, h₂, _, ⟨c, hc, rfl⟩, h₃, h₄⟩
    exact ⟨a, b, c, by omega⟩
  · rintro ⟨a, b, c, habc⟩
    have boundary : pent 317 = 150575 := by decide
    have indexBound {t : ℕ} (ht : pent t ≤ n) : t < 317 := by
      by_contra! hb
      have := pent_mono hb
      omega
    exact ⟨pent a, ⟨a, indexBound (by omega), rfl⟩, by omega,
      pent b, ⟨b, indexBound (by omega), rfl⟩, by omega,
      pent c, ⟨c, indexBound (by omega), rfl⟩, by omega, by omega⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
private theorem mask_tail :
    (mask3 >>> 33067) % 2 ^ 116934 = 2 ^ 116934 - 1 := by
  decide +kernel

private lemma range_covered {n : ℕ} (hlo : 33066 < n) (hhi : n ≤ 150000) :
    ∃ a b c : ℕ, n = pent a + pent b + pent c := by
  set k := n - 33067
  have hlt : k < 116934 := by omega
  have hk_add : 33067 + k = n := by omega
  have hb := congrArg (fun m => m.testBit k) mask_tail
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one,
    hlt, decide_true, Bool.true_and, hk_add] at hb
  exact (testBit_mask3 hhi).mp hb

/-- Above `150000` with `n % 3 = 0` (`3 ∥ 24n + 3`). -/
def H1 : Prop :=
  ∀ n : ℕ, 150000 < n → n % 3 = 0 → ∃ a b c : ℕ, n = pent a + pent b + pent c

/-- Above `150000` with `n % 3 = 1` and `n % 6561 ≠ 820` (`9 ∣ 24n + 3`). -/
def H2 : Prop :=
  ∀ n : ℕ, 150000 < n → n % 3 = 1 → n % 6561 ≠ 820 → ∃ a b c : ℕ, n = pent a + pent b + pent c

/-- Above `150000` with `n % 3 = 2` (`3 ∥ 24n + 3`). -/
def H3 : Prop :=
  ∀ n : ℕ, 150000 < n → n % 3 = 2 → ∃ a b c : ℕ, n = pent a + pent b + pent c

theorem main : H1 → H2 → H3 → OMA.R_oeis_a003679_R2.H2 := by
  intro h1 h2 h3 n hn hmod
  rcases le_or_gt n 150000 with hle | hgt
  · exact range_covered hn hle
  · have hm3 : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
    rcases hm3 with h0 | h1m | h2m
    · exact h1 n hgt h0
    · exact h2 n hgt h1m hmod
    · exact h3 n hgt h2m

end OMA.R_oeis_a003679_R2_H2_R1
