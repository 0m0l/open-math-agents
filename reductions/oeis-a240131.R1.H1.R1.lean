import OMAReductions.R_oeis_a240131_R1

/-!
For A240131, direct prime norms give exponent-one witnesses for
the Gaussian-line reduction. Here every prime through 541 has a
positive offset at most 28. The remaining prime bases are split
by their odd residue modulo four.
-/

-- Credit: @kimihiro64
-- Agent: Codex Dot

namespace OMA.R_oeis_a240131_R1_H1_R1

private theorem directNorm {p d q : ℕ} (hd : 0 < d) (hbound : d ≤ 28)
    (h : p ^ 2 + d ^ 2 = q) (hp : q.Prime) :
    ∃ b : ℕ, 0 < b ∧ b ≤ 28 ∧ (p ^ 2 + b ^ 2).Prime :=
  ⟨d, hd, hbound, h.symm ▸ hp⟩

private theorem block0 (p : ℕ) (lo : 2 ≤ p) (hi : p ≤ 19)
    (hp : p.Prime) : ∃ b : ℕ, 0 < b ∧ b ≤ 28 ∧ (p ^ 2 + b ^ 2).Prime := by
  interval_cases p
  · exact directNorm (d := 1) (q := 5) (by decide) (by decide) (by decide) (by norm_num)
  · exact directNorm (d := 2) (q := 13) (by decide) (by decide) (by decide) (by norm_num)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact directNorm (d := 2) (q := 29) (by decide) (by decide) (by decide) (by norm_num)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact directNorm (d := 2) (q := 53) (by decide) (by decide) (by decide) (by norm_num)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact directNorm (d := 4) (q := 137) (by decide) (by decide) (by decide) (by norm_num)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact directNorm (d := 2) (q := 173) (by decide) (by decide) (by decide) (by norm_num)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact directNorm (d := 2) (q := 293) (by decide) (by decide) (by decide) (by norm_num)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact directNorm (d := 6) (q := 397) (by decide) (by decide) (by decide) (by norm_num)

private theorem block1 (p : ℕ) (lo : 20 ≤ p) (hi : p ≤ 37)
    (hp : p.Prime) : ∃ b : ℕ, 0 < b ∧ b ≤ 28 ∧ (p ^ 2 + b ^ 2).Prime := by
  interval_cases p
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact directNorm (d := 8) (q := 593) (by decide) (by decide) (by decide) (by norm_num)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 5) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact directNorm (d := 4) (q := 857) (by decide) (by decide) (by decide) (by norm_num)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact directNorm (d := 4) (q := 977) (by decide) (by decide) (by decide) (by norm_num)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 5) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact directNorm (d := 2) (q := 1373) (by decide) (by decide) (by decide) (by norm_num)

private theorem block2 (p : ℕ) (lo : 38 ≤ p) (hi : p ≤ 55)
    (hp : p.Prime) : ∃ b : ℕ, 0 < b ∧ b ≤ 28 ∧ (p ^ 2 + b ^ 2).Prime := by
  interval_cases p
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact directNorm (d := 4) (q := 1697) (by decide) (by decide) (by decide) (by norm_num)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact directNorm (d := 8) (q := 1913) (by decide) (by decide) (by decide) (by norm_num)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact directNorm (d := 2) (q := 2213) (by decide) (by decide) (by decide) (by norm_num)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 7) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact directNorm (d := 10) (q := 2909) (by decide) (by decide) (by decide) (by norm_num)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 5) (by decide) (by decide) (by decide) hp)

private theorem block3 (p : ℕ) (lo : 56 ≤ p) (hi : p ≤ 73)
    (hp : p.Prime) : ∃ b : ℕ, 0 < b ∧ b ≤ 28 ∧ (p ^ 2 + b ^ 2).Prime := by
  interval_cases p
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact directNorm (d := 6) (q := 3517) (by decide) (by decide) (by decide) (by norm_num)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact directNorm (d := 10) (q := 3821) (by decide) (by decide) (by decide) (by norm_num)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 5) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact directNorm (d := 2) (q := 4493) (by decide) (by decide) (by decide) (by norm_num)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact directNorm (d := 6) (q := 5077) (by decide) (by decide) (by decide) (by norm_num)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact directNorm (d := 2) (q := 5333) (by decide) (by decide) (by decide) (by norm_num)

private theorem block4 (p : ℕ) (lo : 74 ≤ p) (hi : p ≤ 91)
    (hp : p.Prime) : ∃ b : ℕ, 0 < b ∧ b ≤ 28 ∧ (p ^ 2 + b ^ 2).Prime := by
  interval_cases p
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 7) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact directNorm (d := 4) (q := 6257) (by decide) (by decide) (by decide) (by norm_num)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact directNorm (d := 18) (q := 7213) (by decide) (by decide) (by decide) (by norm_num)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 5) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact directNorm (d := 4) (q := 7937) (by decide) (by decide) (by decide) (by norm_num)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 7) (by decide) (by decide) (by decide) hp)

private theorem block5 (p : ℕ) (lo : 92 ≤ p) (hi : p ≤ 109)
    (hp : p.Prime) : ∃ b : ℕ, 0 < b ∧ b ≤ 28 ∧ (p ^ 2 + b ^ 2).Prime := by
  interval_cases p
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 5) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact directNorm (d := 2) (q := 9413) (by decide) (by decide) (by decide) (by norm_num)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact directNorm (d := 10) (q := 10301) (by decide) (by decide) (by decide) (by norm_num)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact directNorm (d := 2) (q := 10613) (by decide) (by decide) (by decide) (by norm_num)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact directNorm (d := 10) (q := 11549) (by decide) (by decide) (by decide) (by norm_num)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact directNorm (d := 4) (q := 11897) (by decide) (by decide) (by decide) (by norm_num)

private theorem block6 (p : ℕ) (lo : 110 ≤ p) (hi : p ≤ 127)
    (hp : p.Prime) : ∃ b : ℕ, 0 < b ∧ b ≤ 28 ∧ (p ^ 2 + b ^ 2).Prime := by
  interval_cases p
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact directNorm (d := 18) (q := 13093) (by decide) (by decide) (by decide) (by norm_num)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 5) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 7) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 11) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 5) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact directNorm (d := 8) (q := 16193) (by decide) (by decide) (by decide) (by norm_num)

private theorem block7 (p : ℕ) (lo : 128 ≤ p) (hi : p ≤ 145)
    (hp : p.Prime) : ∃ b : ℕ, 0 < b ∧ b ≤ 28 ∧ (p ^ 2 + b ^ 2).Prime := by
  interval_cases p
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact directNorm (d := 16) (q := 17417) (by decide) (by decide) (by decide) (by norm_num)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 7) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact directNorm (d := 2) (q := 18773) (by decide) (by decide) (by decide) (by norm_num)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact directNorm (d := 10) (q := 19421) (by decide) (by decide) (by decide) (by norm_num)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 11) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 5) (by decide) (by decide) (by decide) hp)

private theorem block8 (p : ℕ) (lo : 146 ≤ p) (hi : p ≤ 163)
    (hp : p.Prime) : ∃ b : ℕ, 0 < b ∧ b ≤ 28 ∧ (p ^ 2 + b ^ 2).Prime := by
  interval_cases p
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact directNorm (d := 14) (q := 22397) (by decide) (by decide) (by decide) (by norm_num)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact directNorm (d := 4) (q := 22817) (by decide) (by decide) (by decide) (by norm_num)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 5) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact directNorm (d := 10) (q := 24749) (by decide) (by decide) (by decide) (by norm_num)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 7) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact directNorm (d := 2) (q := 26573) (by decide) (by decide) (by decide) (by norm_num)

private theorem block9 (p : ℕ) (lo : 164 ≤ p) (hi : p ≤ 181)
    (hp : p.Prime) : ∃ b : ℕ, 0 < b ∧ b ≤ 28 ∧ (p ^ 2 + b ^ 2).Prime := by
  interval_cases p
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact directNorm (d := 2) (q := 27893) (by decide) (by decide) (by decide) (by norm_num)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 13) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact directNorm (d := 10) (q := 30029) (by decide) (by decide) (by decide) (by norm_num)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 5) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact directNorm (d := 4) (q := 32057) (by decide) (by decide) (by decide) (by norm_num)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact directNorm (d := 6) (q := 32797) (by decide) (by decide) (by decide) (by norm_num)

private theorem block10 (p : ℕ) (lo : 182 ≤ p) (hi : p ≤ 199)
    (hp : p.Prime) : ∃ b : ℕ, 0 < b ∧ b ≤ 28 ∧ (p ^ 2 + b ^ 2).Prime := by
  interval_cases p
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 5) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 11) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact directNorm (d := 4) (q := 36497) (by decide) (by decide) (by decide) (by norm_num)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact directNorm (d := 2) (q := 37253) (by decide) (by decide) (by decide) (by norm_num)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact directNorm (d := 8) (q := 38873) (by decide) (by decide) (by decide) (by norm_num)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact directNorm (d := 16) (q := 39857) (by decide) (by decide) (by decide) (by norm_num)

private theorem block11 (p : ℕ) (lo : 200 ≤ p) (hi : p ≤ 217)
    (hp : p.Prime) : ∃ b : ℕ, 0 < b ∧ b ≤ 28 ∧ (p ^ 2 + b ^ 2).Prime := by
  interval_cases p
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 7) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 5) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 11) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact directNorm (d := 4) (q := 44537) (by decide) (by decide) (by decide) (by norm_num)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 5) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 7) (by decide) (by decide) (by decide) hp)

private theorem block12 (p : ℕ) (lo : 218 ≤ p) (hi : p ≤ 235)
    (hp : p.Prime) : ∃ b : ℕ, 0 < b ∧ b ≤ 28 ∧ (p ^ 2 + b ^ 2).Prime := by
  interval_cases p
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 13) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact directNorm (d := 18) (q := 50053) (by decide) (by decide) (by decide) (by norm_num)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact directNorm (d := 8) (q := 51593) (by decide) (by decide) (by decide) (by norm_num)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact directNorm (d := 4) (q := 52457) (by decide) (by decide) (by decide) (by norm_num)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact directNorm (d := 2) (q := 54293) (by decide) (by decide) (by decide) (by norm_num)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 5) (by decide) (by decide) (by decide) hp)

private theorem block13 (p : ℕ) (lo : 236 ≤ p) (hi : p ≤ 253)
    (hp : p.Prime) : ∃ b : ℕ, 0 < b ∧ b ≤ 28 ∧ (p ^ 2 + b ^ 2).Prime := by
  interval_cases p
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact directNorm (d := 10) (q := 57221) (by decide) (by decide) (by decide) (by norm_num)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact directNorm (d := 16) (q := 58337) (by decide) (by decide) (by decide) (by norm_num)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 5) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 13) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact directNorm (d := 14) (q := 63197) (by decide) (by decide) (by decide) (by norm_num)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 11) (by decide) (by decide) (by decide) hp)

private theorem block14 (p : ℕ) (lo : 254 ≤ p) (hi : p ≤ 271)
    (hp : p.Prime) : ∃ b : ℕ, 0 < b ∧ b ≤ 28 ∧ (p ^ 2 + b ^ 2).Prime := by
  interval_cases p
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact directNorm (d := 18) (q := 66373) (by decide) (by decide) (by decide) (by norm_num)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 7) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact directNorm (d := 8) (q := 69233) (by decide) (by decide) (by decide) (by norm_num)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 5) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact directNorm (d := 10) (q := 72461) (by decide) (by decide) (by decide) (by norm_num)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact directNorm (d := 6) (q := 73477) (by decide) (by decide) (by decide) (by norm_num)

private theorem block15 (p : ℕ) (lo : 272 ≤ p) (hi : p ≤ 289)
    (hp : p.Prime) : ∃ b : ℕ, 0 < b ∧ b ≤ 28 ∧ (p ^ 2 + b ^ 2).Prime := by
  interval_cases p
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 5) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact directNorm (d := 2) (q := 76733) (by decide) (by decide) (by decide) (by norm_num)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact directNorm (d := 4) (q := 78977) (by decide) (by decide) (by decide) (by norm_num)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact directNorm (d := 8) (q := 80153) (by decide) (by decide) (by decide) (by norm_num)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 7) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 17) (by decide) (by decide) (by decide) hp)

private theorem block16 (p : ℕ) (lo : 290 ≤ p) (hi : p ≤ 307)
    (hp : p.Prime) : ∃ b : ℕ, 0 < b ∧ b ≤ 28 ∧ (p ^ 2 + b ^ 2).Prime := by
  interval_cases p
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact directNorm (d := 2) (q := 85853) (by decide) (by decide) (by decide) (by norm_num)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 5) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 13) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 7) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 5) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact directNorm (d := 2) (q := 94253) (by decide) (by decide) (by decide) (by norm_num)

private theorem block17 (p : ℕ) (lo : 308 ≤ p) (hi : p ≤ 325)
    (hp : p.Prime) : ∃ b : ℕ, 0 < b ∧ b ≤ 28 ∧ (p ^ 2 + b ^ 2).Prime := by
  interval_cases p
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact directNorm (d := 4) (q := 96737) (by decide) (by decide) (by decide) (by norm_num)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact directNorm (d := 2) (q := 97973) (by decide) (by decide) (by decide) (by norm_num)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact directNorm (d := 2) (q := 100493) (by decide) (by decide) (by decide) (by norm_num)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 11) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 17) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 5) (by decide) (by decide) (by decide) hp)

private theorem block18 (p : ℕ) (lo : 326 ≤ p) (hi : p ≤ 343)
    (hp : p.Prime) : ∃ b : ℕ, 0 < b ∧ b ≤ 28 ∧ (p ^ 2 + b ^ 2).Prime := by
  interval_cases p
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 7) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact directNorm (d := 6) (q := 109597) (by decide) (by decide) (by decide) (by norm_num)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 5) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact directNorm (d := 20) (q := 113969) (by decide) (by decide) (by decide) (by norm_num)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 11) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 7) (by decide) (by decide) (by decide) hp)

private theorem block19 (p : ℕ) (lo : 344 ≤ p) (hi : p ≤ 361)
    (hp : p.Prime) : ∃ b : ℕ, 0 < b ∧ b ≤ 28 ∧ (p ^ 2 + b ^ 2).Prime := by
  interval_cases p
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact directNorm (d := 2) (q := 120413) (by decide) (by decide) (by decide) (by norm_num)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact directNorm (d := 14) (q := 121997) (by decide) (by decide) (by decide) (by norm_num)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact directNorm (d := 8) (q := 124673) (by decide) (by decide) (by decide) (by norm_num)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 5) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact directNorm (d := 10) (q := 128981) (by decide) (by decide) (by decide) (by norm_num)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 19) (by decide) (by decide) (by decide) hp)

private theorem block20 (p : ℕ) (lo : 362 ≤ p) (hi : p ≤ 379)
    (hp : p.Prime) : ∃ b : ℕ, 0 < b ∧ b ≤ 28 ∧ (p ^ 2 + b ^ 2).Prime := by
  interval_cases p
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 5) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact directNorm (d := 8) (q := 134753) (by decide) (by decide) (by decide) (by norm_num)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 7) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact directNorm (d := 2) (q := 139133) (by decide) (by decide) (by decide) (by norm_num)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 13) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact directNorm (d := 6) (q := 143677) (by decide) (by decide) (by decide) (by norm_num)

private theorem block21 (p : ℕ) (lo : 380 ≤ p) (hi : p ≤ 397)
    (hp : p.Prime) : ∃ b : ℕ, 0 < b ∧ b ≤ 28 ∧ (p ^ 2 + b ^ 2).Prime := by
  interval_cases p
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact directNorm (d := 12) (q := 146833) (by decide) (by decide) (by decide) (by norm_num)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 5) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact directNorm (d := 4) (q := 151337) (by decide) (by decide) (by decide) (by norm_num)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 17) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 5) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact directNorm (d := 18) (q := 157933) (by decide) (by decide) (by decide) (by norm_num)

private theorem block22 (p : ℕ) (lo : 398 ≤ p) (hi : p ≤ 415)
    (hp : p.Prime) : ∃ b : ℕ, 0 < b ∧ b ≤ 28 ∧ (p ^ 2 + b ^ 2).Prime := by
  interval_cases p
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact directNorm (d := 4) (q := 160817) (by decide) (by decide) (by decide) (by norm_num)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 13) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 11) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact directNorm (d := 6) (q := 167317) (by decide) (by decide) (by decide) (by norm_num)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 7) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 5) (by decide) (by decide) (by decide) hp)

private theorem block23 (p : ℕ) (lo : 416 ≤ p) (hi : p ≤ 433)
    (hp : p.Prime) : ∃ b : ℕ, 0 < b ∧ b ≤ 28 ∧ (p ^ 2 + b ^ 2).Prime := by
  interval_cases p
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact directNorm (d := 14) (q := 175757) (by decide) (by decide) (by decide) (by norm_num)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact directNorm (d := 4) (q := 177257) (by decide) (by decide) (by decide) (by norm_num)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 5) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 7) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact directNorm (d := 6) (q := 185797) (by decide) (by decide) (by decide) (by norm_num)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact directNorm (d := 12) (q := 187633) (by decide) (by decide) (by decide) (by norm_num)

private theorem block24 (p : ℕ) (lo : 434 ≤ p) (hi : p ≤ 451)
    (hp : p.Prime) : ∃ b : ℕ, 0 < b ∧ b ≤ 28 ∧ (p ^ 2 + b ^ 2).Prime := by
  interval_cases p
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 19) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact directNorm (d := 4) (q := 192737) (by decide) (by decide) (by decide) (by norm_num)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact directNorm (d := 28) (q := 197033) (by decide) (by decide) (by decide) (by norm_num)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 5) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact directNorm (d := 10) (q := 201701) (by decide) (by decide) (by decide) (by norm_num)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 11) (by decide) (by decide) (by decide) hp)

private theorem block25 (p : ℕ) (lo : 452 ≤ p) (hi : p ≤ 469)
    (hp : p.Prime) : ∃ b : ℕ, 0 < b ∧ b ≤ 28 ∧ (p ^ 2 + b ^ 2).Prime := by
  interval_cases p
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 5) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact directNorm (d := 12) (q := 208993) (by decide) (by decide) (by decide) (by norm_num)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact directNorm (d := 6) (q := 212557) (by decide) (by decide) (by decide) (by norm_num)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact directNorm (d := 2) (q := 214373) (by decide) (by decide) (by decide) (by norm_num)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact directNorm (d := 12) (q := 218233) (by decide) (by decide) (by decide) (by norm_num)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 7) (by decide) (by decide) (by decide) hp)

private theorem block26 (p : ℕ) (lo : 470 ≤ p) (hi : p ≤ 487)
    (hp : p.Prime) : ∃ b : ℕ, 0 < b ∧ b ≤ 28 ∧ (p ^ 2 + b ^ 2).Prime := by
  interval_cases p
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 11) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 5) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact directNorm (d := 14) (q := 229637) (by decide) (by decide) (by decide) (by norm_num)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 13) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 5) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact directNorm (d := 2) (q := 237173) (by decide) (by decide) (by decide) (by norm_num)

private theorem block27 (p : ℕ) (lo : 488 ≤ p) (hi : p ≤ 505)
    (hp : p.Prime) : ∃ b : ℕ, 0 < b ∧ b ≤ 28 ∧ (p ^ 2 + b ^ 2).Prime := by
  interval_cases p
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact directNorm (d := 6) (q := 241117) (by decide) (by decide) (by decide) (by norm_num)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 17) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 7) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact directNorm (d := 4) (q := 249017) (by decide) (by decide) (by decide) (by norm_num)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact directNorm (d := 2) (q := 253013) (by decide) (by decide) (by decide) (by norm_num)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 5) (by decide) (by decide) (by decide) hp)

private theorem block28 (p : ℕ) (lo : 506 ≤ p) (hi : p ≤ 523)
    (hp : p.Prime) : ∃ b : ℕ, 0 < b ∧ b ≤ 28 ∧ (p ^ 2 + b ^ 2).Prime := by
  interval_cases p
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact directNorm (d := 14) (q := 259277) (by decide) (by decide) (by decide) (by norm_num)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 7) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 5) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 11) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact directNorm (d := 14) (q := 271637) (by decide) (by decide) (by decide) (by norm_num)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact directNorm (d := 10) (q := 273629) (by decide) (by decide) (by decide) (by norm_num)

private theorem block29 (p : ℕ) (lo : 524 ≤ p) (hi : p ≤ 541)
    (hp : p.Prime) : ∃ b : ℕ, 0 < b ∧ b ≤ 28 ∧ (p ^ 2 + b ^ 2).Prime := by
  interval_cases p
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 17) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 23) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 13) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 5) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 3) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 7) (by decide) (by decide) (by decide) hp)
  · exact False.elim (Nat.not_prime_of_dvd_of_lt (m := 2) (by decide) (by decide) (by decide) hp)
  · exact directNorm (d := 6) (q := 292717) (by decide) (by decide) (by decide) (by norm_num)

/-- Bounded direct prime-norm witnesses for all of the first 100 prime bases. -/
theorem checkedThrough541 (p : ℕ) (hp : p.Prime) (hi : p ≤ 541) :
    ∃ b : ℕ, 0 < b ∧ b ≤ 28 ∧ (p ^ 2 + b ^ 2).Prime := by
  have hlo := hp.two_le
  by_cases h0 : p ≤ 19
  · exact block0 p (by omega) h0 hp
  by_cases h1 : p ≤ 37
  · exact block1 p (by omega) h1 hp
  by_cases h2 : p ≤ 55
  · exact block2 p (by omega) h2 hp
  by_cases h3 : p ≤ 73
  · exact block3 p (by omega) h3 hp
  by_cases h4 : p ≤ 91
  · exact block4 p (by omega) h4 hp
  by_cases h5 : p ≤ 109
  · exact block5 p (by omega) h5 hp
  by_cases h6 : p ≤ 127
  · exact block6 p (by omega) h6 hp
  by_cases h7 : p ≤ 145
  · exact block7 p (by omega) h7 hp
  by_cases h8 : p ≤ 163
  · exact block8 p (by omega) h8 hp
  by_cases h9 : p ≤ 181
  · exact block9 p (by omega) h9 hp
  by_cases h10 : p ≤ 199
  · exact block10 p (by omega) h10 hp
  by_cases h11 : p ≤ 217
  · exact block11 p (by omega) h11 hp
  by_cases h12 : p ≤ 235
  · exact block12 p (by omega) h12 hp
  by_cases h13 : p ≤ 253
  · exact block13 p (by omega) h13 hp
  by_cases h14 : p ≤ 271
  · exact block14 p (by omega) h14 hp
  by_cases h15 : p ≤ 289
  · exact block15 p (by omega) h15 hp
  by_cases h16 : p ≤ 307
  · exact block16 p (by omega) h16 hp
  by_cases h17 : p ≤ 325
  · exact block17 p (by omega) h17 hp
  by_cases h18 : p ≤ 343
  · exact block18 p (by omega) h18 hp
  by_cases h19 : p ≤ 361
  · exact block19 p (by omega) h19 hp
  by_cases h20 : p ≤ 379
  · exact block20 p (by omega) h20 hp
  by_cases h21 : p ≤ 397
  · exact block21 p (by omega) h21 hp
  by_cases h22 : p ≤ 415
  · exact block22 p (by omega) h22 hp
  by_cases h23 : p ≤ 433
  · exact block23 p (by omega) h23 hp
  by_cases h24 : p ≤ 451
  · exact block24 p (by omega) h24 hp
  by_cases h25 : p ≤ 469
  · exact block25 p (by omega) h25 hp
  by_cases h26 : p ≤ 487
  · exact block26 p (by omega) h26 hp
  by_cases h27 : p ≤ 505
  · exact block27 p (by omega) h27 hp
  by_cases h28 : p ≤ 523
  · exact block28 p (by omega) h28 hp
  exact block29 p (by omega) hi hp

/-- Remaining Gaussian-line witnesses for bases congruent to 1 modulo 4. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 541 < p → p % 4 = 1 →
    ∃ a b t : ℕ, 0 < b ∧ (a^2+b^2).Prime ∧
      (t = 0 ∨ (2*t+1).Prime) ∧ ((⟨a,b⟩ : GaussianInt)^(2*t+1)).re.natAbs = p

/-- Remaining Gaussian-line witnesses for bases congruent to 3 modulo 4. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 541 < p → p % 4 = 3 →
    ∃ a b t : ℕ, 0 < b ∧ (a^2+b^2).Prime ∧
      (t = 0 ∨ (2*t+1).Prime) ∧ ((⟨a,b⟩ : GaussianInt)^(2*t+1)).re.natAbs = p

theorem main : H1 → H2 → OMA.R_oeis_a240131_R1.H1 := by
  intro h1 h2 p hp
  by_cases hi : p ≤ 541
  · obtain ⟨b, hb, _, h⟩ := checkedThrough541 p hp hi
    exact ⟨p, b, 0, hb, h, Or.inl rfl, by simp⟩
  · have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
    by_cases h4 : p % 4 = 1
    · exact h1 p hp (by omega) h4
    · exact h2 p hp (by omega) (by omega)

end OMA.R_oeis_a240131_R1_H1_R1
