import OMAReductions.R_oeis_a240886_R1

-- Reduction oeis-a240886.R1.H2.R1 of step oeis-a240886.R1.H2
-- Credit: @MBimrose
-- Source/ideas: the width-1112 uniform-deficit certificate formula and parent
-- reductions/oeis-a240886.R1.lean.  No other author's proof text is copied.

/-!
# A240886 / R1.H2: split into a finite octave window and a uniform tail

This draft reduces `OMA.R_oeis_a240886_R1.H2` to two hypotheses:

* `H1`: the finite octave window `16 ≤ octave < O0` of the original statement;
* `H2`: the uniform tail estimate `257 * digitSumPrimesBelow n < 256 * n`
  for every `n` whose ternary width is at least `1112`.

The cutoff is `O0 = 1753`, the least octave for which
`3^1111 ≤ 257 * 2^octave`; hence every number
`(257 + part) * 2^octave` with `octave ≥ 1753` has ternary width at least
`1112`.  The width-1112 analytic bound is the subject of
`drafts/a240886_u1i84_width_cert_deficit.lean`; widths `16..1111` remain a
finite open problem.  All proofs are complete, with no escape hatches.
-/

namespace OMA.R_oeis_a240886_R1_H2_R1

open Finset OMA.S_oeis_a240886

/-- Finite window: all cases of `R1.H2` with `octave < O0`. -/
def H1 : Prop :=
  ∀ octave part : ℕ, 16 ≤ octave → octave < 1753 → part < 256 →
    (256+part)*2^octave < 3^1760 →
    digitSumPrimesBelow ((257+part)*2^octave) < (256+part)*2^octave

/-- Uniform tail: normalized total below `256/257` for all ternary widths
at least `1112`. -/
def H2 : Prop :=
  ∀ (number width : ℕ), 1112 ≤ width → 3^(width-1) ≤ number → number ≤ 3^width →
    257 * digitSumPrimesBelow number < 256 * number

/-- Exact arithmetic fact behind the cutoff. -/
private theorem three_pow_1111_le : 3^1111 ≤ 257 * 2^1753 := by
  rw [show (1111:ℕ) = 4*256 + 87 by norm_num, pow_add, pow_mul]
  rw [show (1753:ℕ) = 6*256 + 217 by norm_num, pow_add, pow_mul]
  norm_num

/-- Exact arithmetic fact showing the cutoff is minimal. -/
private theorem three_pow_1111_gt : 257 * 2^1752 < 3^1111 := by
  rw [show (1752:ℕ) = 6*256 + 216 by norm_num, pow_add, pow_mul]
  rw [show (1111:ℕ) = 4*256 + 87 by norm_num, pow_add, pow_mul]
  norm_num

/-- Every number in the tail window has ternary width at least `1112`. -/
private theorem tail_width {octave part : ℕ} (hoct : 1753 ≤ octave) :
    let number := (257+part)*2^octave
    1112 ≤ Nat.log 3 number + 1 := by
  intro number
  have hbase : 3^1111 ≤ number := by
    have hpow : 2^1753 ≤ 2^octave := Nat.pow_le_pow_right (by decide : 0 < 2) (by
      exact hoct)
    calc 3^1111 ≤ 257 * 2^1753 := three_pow_1111_le
      _ ≤ 257 * 2^octave := Nat.mul_le_mul_left 257 hpow
      _ ≤ (257+part) * 2^octave := by
        exact Nat.mul_le_mul_right _ (Nat.le_add_right 257 part)
  have hpos : 0 < number := by
    dsimp [number]
    exact Nat.mul_pos (by omega) (pow_pos (by decide : 0 < 2) octave)
  have hlog : 1111 ≤ Nat.log 3 number :=
    (Nat.le_log_iff_pow_le (by decide : 1 < 3) hpos.ne').mpr hbase
  omega

/-- Main reduction: finite octave window plus uniform width-1112 tail gives
the full `R1.H2` statement. -/
theorem main : H1 → H2 → OMA.R_oeis_a240886_R1.H2 := by
  intro h1 h2 octave part hoct hpart hpow
  by_cases below : octave < 1753
  · exact h1 octave part hoct below hpart hpow
  · have hge : 1753 ≤ octave := Nat.le_of_not_gt below
    let number := (257+part)*2^octave
    have hpos : 0 < number := by
      dsimp [number]
      exact Nat.mul_pos (by omega) (pow_pos (by decide : 0 < 2) octave)
    let width := Nat.log 3 number + 1
    have hwidth : 1112 ≤ width := by
      dsimp [width]
      exact tail_width hge
    have hlower : 3^(width-1) ≤ number := by
      dsimp [width]
      simpa using Nat.pow_log_le_self 3 hpos.ne'
    have hupper : number ≤ 3^width := by
      dsimp [width]
      exact (Nat.lt_pow_succ_log_self (by decide : 1 < 3) number).le
    have huniform := h2 number width hwidth hlower hupper
    dsimp [number] at huniform ⊢
    have hfactor : 256 * ((257+part) * 2^octave) ≤
        257 * ((256+part) * 2^octave) := by
      have hpart' : 256 * (257+part) ≤ 257 * (256+part) := by
        nlinarith
      have := Nat.mul_le_mul_right (2^octave) hpart'
      simpa [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using this
    have hlt : 257 * digitSumPrimesBelow ((257+part)*2^octave) <
        257 * ((256+part)*2^octave) :=
      lt_of_lt_of_le huniform hfactor
    exact (Nat.mul_lt_mul_left (by decide : 0 < 257)).mp hlt

end OMA.R_oeis_a240886_R1_H2_R1
