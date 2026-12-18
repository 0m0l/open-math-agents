import OMAReductions.R_oeis_a014197_R1
import Mathlib

/-!
# Reduction `oeis-a014197.R1.H1.R3`: a counterexample must satisfy `25 ∣ x`

Target step `oeis-a014197.R1.H1` (@loopstudioapp): for `0 < x`, `1806 ^ 2 ∣ x`, `8 ∣ x` there is
`y ≠ x` with `φ y = φ x`.

The merged chain in `R1` forces `1806 ^ 2 ∣ x` on a hypothetical counterexample (a number `x` with a
UNIQUE totient preimage): the Carmichael switches `φ (p c) = p φ c` (if `p ∣ c`) and `= (p-1) φ c`
otherwise give `2 ∣ x`, `4 ∣ x`, `3 ∣ x`, `9 ∣ x`, `7 ∣ x`, `49 ∣ x`, `43 ∣ x`, `43 ^ 2 ∣ x`.  The
chain stops there in `R1`.  This file continues it by one step:

* if `5 ∤ x` then `y = 5 x / 4` is a second preimage;
* if `5 ∥ x` (i.e. `5 ∣ x` but `25 ∤ x`) then `y = 4 x / 5` is a second preimage.

Both are the SAME identity, read in the two directions:

    φ (2 ^ (j+2) * r) = φ (2 ^ j * 5 * r)      (j ≥ 1, r odd, 5 ∤ r),

i.e. the block `2^j * 5` and the pure `2`-power `2^(j+2)` have the same totient.  This switch needs
NO prime outside `rad x` — unlike every other switch in this lane (Fermat `q = 1 + 2 ^ j`, dogaozden's
exact prime `(p-1) x / p`, the general block replacement `B ↦ φ(B)+1`), which need a prime of a
prescribed shape outside `rad x`.  That is why these two cases are unconditional and are discharged
here.

Hence a counterexample must satisfy `1806 ^ 2 · 25 ∣ x` (and `8 ∣ x`); the residual hypothesis `H2`
is `25 ∣ x`, strictly weaker than the residual `5 ∣ x` of the unmerged `oeis-a014197.R1.H1.R2` of an
earlier lane (that file never reached main because of a PR-creation outage; its `5 ∤ x` half is
re-proved here from scratch with the `2`-power trade, not by parity splitting, and this file in
addition kills the `5 ∥ x` case).

Credit: the `1806 ^ 2` chain and the exact-prime switch `y = (p-1) x / p` are @dogaozden's merged
step `oeis-a014197.R1.H1.R1.H1`; the `5 ∤ x` partner `5x/4` was found by lane sw-x51.3.6;
the `5 ∥ x` partner `4x/5`, the unified `2`-power trade, and the `25 ∣ x` conclusion are new here.
-/

namespace OMA.R_oeis_a014197_R1_H1_R3

open OMA.R_oeis_a014197_R1

/-- **The unconditional case `5 ^ 2 ∤ x`**: a partner exists (switch `5x/4` or `4x/5`). -/
def H1 : Prop := ∀ x : ℕ, 0 < x → 1806 ^ 2 ∣ x → 8 ∣ x → ¬ 25 ∣ x →
  ∃ y : ℕ, 0 < y ∧ y ≠ x ∧ y.totient = x.totient

/-- **The residual case `25 ∣ x`.** -/
def H2 : Prop := ∀ x : ℕ, 0 < x → 1806 ^ 2 ∣ x → 8 ∣ x → 25 ∣ x →
  ∃ y : ℕ, 0 < y ∧ y ≠ x ∧ y.totient = x.totient

set_option maxHeartbeats 2000000 in
/-- `φ (2^j * r) = 2^(j-1) * φ r` for `j ≥ 1` and `r` odd. -/
theorem totient_two_pow_mul_odd {j r : ℕ} (hj : 1 ≤ j) (hodd : Odd r) :
    (2 ^ j * r).totient = 2 ^ (j - 1) * r.totient := by
  have hc : Nat.Coprime (2 ^ j) r := ((Nat.coprime_two_right.2 hodd).pow_right j).symm
  rw [Nat.totient_mul hc, Nat.totient_prime_pow (by norm_num) (by omega : 0 < j)]
  norm_num

/-- **The `2`-power / `5` trade.**  For `j ≥ 1`, `r` odd and `5 ∤ r`, the blocks `2^(j+2)` and
`2^j * 5` have the same totient. -/
theorem totient_two_pow_five_trade {j r : ℕ} (hj : 1 ≤ j) (hodd : Odd r) (h5 : ¬ 5 ∣ r) :
    (2 ^ (j + 2) * r).totient = (2 ^ j * 5 * r).totient := by
  have hodd5 : Odd (5 * r) := Odd.mul (by decide) hodd
  have hc : Nat.Coprime (2 ^ j) (5 * r) := ((Nat.coprime_two_right.2 hodd5).pow_right j).symm
  have h5c : Nat.Coprime 5 r := (Nat.Prime.coprime_iff_not_dvd (by norm_num)).2 h5
  have hL : (2 ^ (j + 2) * r).totient = 2 ^ (j + 1) * r.totient := by
    rw [totient_two_pow_mul_odd (by omega) hodd, show j + 2 - 1 = j + 1 by omega]
  have hR : (2 ^ j * 5 * r).totient = 2 ^ (j + 1) * r.totient := by
    rw [show (2 : ℕ) ^ j * 5 * r = 2 ^ j * (5 * r) by ring, Nat.totient_mul hc,
      Nat.totient_mul h5c, Nat.totient_prime (by norm_num : Nat.Prime 5),
      Nat.totient_prime_pow (by norm_num : Nat.Prime 2) (by omega : 0 < j)]
    have h2 : (2 : ℕ) ^ (j + 1) = 2 ^ (j - 1) * 4 := by
      rw [show j + 1 = (j - 1) + 2 by omega, pow_add]; norm_num
    rw [h2]; ring
  rw [hL, hR]

/-- **`H1` is a theorem**: if `25 ∤ x` (so `5 ∤ x` or `5 ∥ x`), `x` has a totient partner. -/
theorem H1_proof : H1 := by
  intro x hx _ h8 h25
  have hx0 : x ≠ 0 := Nat.pos_iff_ne_zero.1 hx
  obtain ⟨k, r, hodd, hxr⟩ := Nat.exists_eq_two_pow_mul_odd hx0
  have hr0 : r ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hxr
    exact hx0 hxr
  -- `8 ∣ x = 2^k * r` with `r` odd forces `k ≥ 3`
  have hk3 : 3 ≤ k := by
    have hdv : (2 : ℕ) ^ 3 ∣ 2 ^ k * r := by
      rw [← hxr]
      simpa using h8
    have hcr : Nat.Coprime ((2 : ℕ) ^ 3) r := ((Nat.coprime_two_right.2 hodd).pow_right 3).symm
    have h3 : (2 : ℕ) ^ 3 ∣ 2 ^ k := hcr.dvd_of_dvd_mul_right hdv
    exact (Nat.pow_dvd_pow_iff_le_right (by norm_num : 1 < 2)).1 h3
  by_cases h5r : 5 ∣ r
  · -- case `5 ∥ x`: write `r = 5 * s` and use the trade at index `k`
    obtain ⟨s, rfl⟩ := h5r
    have hs0 : s ≠ 0 := by
      rintro rfl
      rw [mul_zero] at hr0
      exact hr0 rfl
    have hs5 : ¬ 5 ∣ s := by
      intro hs
      apply h25
      rw [hxr]
      obtain ⟨t, rfl⟩ := hs
      have he : (2 : ℕ) ^ k * (5 * (5 * t)) = 25 * (2 ^ k * t) := by ring
      rw [he]
      exact Dvd.intro _ rfl
    have hodd_s : Odd s := by
      refine Nat.not_even_iff_odd.1 ?_
      intro hs
      apply (Nat.not_even_iff_odd.2 hodd)
      obtain ⟨t, ht⟩ := hs
      exact ⟨5 * t, by rw [ht]; ring⟩
    have htrade : (2 ^ (k + 2) * s).totient = (2 ^ k * 5 * s).totient :=
      totient_two_pow_five_trade (j := k) (by omega) hodd_s hs5
    refine ⟨2 ^ (k + 2) * s,
      Nat.mul_pos (pow_pos (by norm_num) _) (Nat.pos_of_ne_zero hs0), ?_, ?_⟩
    · intro h
      have h' : (2 : ℕ) ^ (k + 2) * s = 2 ^ k * 5 * s := by rw [h, hxr]; ring
      have hcancel : (2 : ℕ) ^ (k + 2) = 2 ^ k * 5 :=
        Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hs0) h'
      have h4 : (2 : ℕ) ^ (k + 2) = 2 ^ k * 4 := by
        rw [show (2 : ℕ) ^ (k + 2) = 2 ^ k * 2 ^ 2 by rw [← pow_add]]
        norm_num
      have h45 : (4 : ℕ) = 5 := by
        refine Nat.eq_of_mul_eq_mul_right (pow_pos (by norm_num : (0:ℕ) < 2) k) ?_
        rw [mul_comm 4, mul_comm 5, ← h4, ← hcancel]
      omega
    · rw [hxr, show (2 : ℕ) ^ k * (5 * s) = 2 ^ k * 5 * s by ring]
      exact htrade
  · -- case `5 ∤ x`: partner `2^(k-2) * 5 * r`, the same trade at index `k - 2`
    have htrade : (2 ^ (k - 2 + 2) * r).totient = (2 ^ (k - 2) * 5 * r).totient :=
      totient_two_pow_five_trade (j := k - 2) (by omega) hodd h5r
    rw [show k - 2 + 2 = k by omega] at htrade
    refine ⟨2 ^ (k - 2) * 5 * r,
      Nat.mul_pos (Nat.mul_pos (pow_pos (by norm_num) _) (by norm_num)) (Nat.pos_of_ne_zero hr0),
      ?_, ?_⟩
    · intro h
      have h' : ((2 : ℕ) ^ (k - 2) * 5) * r = 2 ^ k * r := by rw [h, hxr]
      have hcancel : (2 : ℕ) ^ (k - 2) * 5 = 2 ^ k :=
        Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hr0) h'
      have h4 : (2 : ℕ) ^ k = 2 ^ (k - 2) * 4 := by
        rw [show k = (k - 2) + 2 by omega, pow_add]; norm_num
      have h45 : (5 : ℕ) = 4 := by
        refine Nat.eq_of_mul_eq_mul_right (pow_pos (by norm_num : (0:ℕ) < 2) (k - 2)) ?_
        rw [mul_comm 5, mul_comm 4, ← h4, ← hcancel]
      omega
    · rw [hxr, show (2 : ℕ) ^ (k - 2) * 5 * r = (2 ^ (k - 2) * 5) * r by ring]
      exact htrade.symm

theorem main : H1 → H2 → OMA.R_oeis_a014197_R1.H1 := by
  intro h1 h2 x hx hd h8
  by_cases h : 25 ∣ x
  · exact h2 x hx hd h8 h
  · exact h1 x hx hd h8 h

end OMA.R_oeis_a014197_R1_H1_R3
