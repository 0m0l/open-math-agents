import OMAReductions.R_oeis_a175402_R1

/-!
# Reduction R1 of step oeis-a175402.R1.H1

Step H1 asks: for every base `b` with `2 ≤ b ≤ 5` and every exponent `e ≥ 87`, the decimal
expansion of `b ^ e` has a digit `0` after its leading digit.

Proved here, by kernel computation and one identity (no hypothesis needed):
* the whole range `87 ≤ e < 300` for `b = 2, 3, 4, 5` (`decide +kernel` on the digit lists);
* the base `4` for `e ≥ 300`, because `4 ^ e = 2 ^ (2 * e)`.

What is left is the genuinely open tail of the three independent bases `2`, `3`, `5`, each
for `e ≥ 300`. They share no known structure, so they become separate steps:
* H1: `2 ^ e`, H2: `3 ^ e`, H3: `5 ^ e` all contain a zero digit after the leading one.
Each hypothesis is strictly weaker than the step (a smaller exponent range, one base only).
Credit: @ytako6706-max
-/

namespace OMA.R_oeis_a175402_R1_H1_R1

/-- Powers of two with exponent at least `300` contain a zero after the leading digit. -/
def H1 : Prop := ∀ e : ℕ, 300 ≤ e → 0 ∈ (Nat.digits 10 (2 ^ e)).reverse.tail

/-- Powers of three with exponent at least `300` contain a zero after the leading digit. -/
def H2 : Prop := ∀ e : ℕ, 300 ≤ e → 0 ∈ (Nat.digits 10 (3 ^ e)).reverse.tail

/-- Powers of five with exponent at least `300` contain a zero after the leading digit. -/
def H3 : Prop := ∀ e : ℕ, 300 ≤ e → 0 ∈ (Nat.digits 10 (5 ^ e)).reverse.tail

theorem chk2 : (List.range 213).all (fun i => (Nat.digits 10 (2 ^ (87 + i))).reverse.tail.contains 0) = true := by
  decide +kernel
theorem chk3 : (List.range 213).all (fun i => (Nat.digits 10 (3 ^ (87 + i))).reverse.tail.contains 0) = true := by
  decide +kernel
theorem chk4 : (List.range 213).all (fun i => (Nat.digits 10 (4 ^ (87 + i))).reverse.tail.contains 0) = true := by
  decide +kernel
theorem chk5 : (List.range 213).all (fun i => (Nat.digits 10 (5 ^ (87 + i))).reverse.tail.contains 0) = true := by
  decide +kernel

theorem chk_mem {b e : ℕ}
    (h : (List.range 213).all (fun i => (Nat.digits 10 (b ^ (87 + i))).reverse.tail.contains 0) = true)
    (h1 : 87 ≤ e) (h2 : e < 300) :
    0 ∈ (Nat.digits 10 (b ^ e)).reverse.tail := by
  rw [List.all_eq_true] at h
  have := h (e - 87) (List.mem_range.mpr (by omega))
  have he : 87 + (e - 87) = e := by omega
  rw [he] at this
  simpa using this

theorem main : H1 → H2 → H3 → OMA.R_oeis_a175402_R1.H1 := by
  intro k2 k3 k5 b e hb2 hb5 he
  by_cases hs : e < 300
  · have : b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 := by omega
    rcases this with rfl | rfl | rfl | rfl
    · exact chk_mem chk2 he hs
    · exact chk_mem chk3 he hs
    · exact chk_mem chk4 he hs
    · exact chk_mem chk5 he hs
  · have hl : 300 ≤ e := by omega
    have : b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 := by omega
    rcases this with rfl | rfl | rfl | rfl
    · exact k2 e hl
    · exact k3 e hl
    · have h4 : (4 : ℕ) ^ e = 2 ^ (2 * e) := by
        rw [pow_mul]; norm_num
      rw [h4]
      exact k2 (2 * e) (by omega)
    · exact k5 e hl

end OMA.R_oeis_a175402_R1_H1_R1
