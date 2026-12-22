import OMAReductions.R_oeis_a056921_R1
import Mathlib

/-!
# Reduction of step H2 of R1 for OEIS A056921: odd composites via the 3071 table and a prime front

Target: for `n ≥ 2`, `n ∣ a (n - 1)` iff `n = 5`.

`R1.H2.R1` (merged) kernel-checks odd `m ∈ [3, 999]`, `m ≠ 5`, and leaves two composite
cases at that bound.  This reduction instead checks the base congruences up to `m ≤ 3071`
and absorbs the `5 ∣ n` case outright, so only two hypotheses remain:

* `H1`: an odd composite `n` with `¬ 5 ∣ n` and no odd divisor in `[3, 3071]` other
  than `5` does not divide `a (n - 1)`;
* `H2`: no prime `s ≥ 3072` with `s ≡ 1 [MOD 4]` divides `a (s - 1)`.

The `5 ∣ n` case is not hypothesized: `h1_of_h2` derives it from `H1` and `H2`.  A
residual candidate `n = 5 s` has `25 ∤ n` (else `25` is a checked divisor), descends via
`descent5` (the antiperiod at `s`) to `s ∣ a (s - 1)`; composite `s` contradicts `H1`,
`s ≤ 3071` contradicts the table, `s ≡ 3 [MOD 4]` is killed by `five_three` (the second
base congruence at `m = 5`: `5 ∤ a 14`), leaving a prime `s ≥ 3072`, `s ≡ 1 [4]`, which
`H2` excludes.

All antiperiod machinery (`shift`, `cast_zero`) is rebuilt here from `R1`
(`exists_f`, `exists_D`, `a_antiperiod`), so this file only imports `R1`.
-/

namespace OMA.R_oeis_a056921_R1_H2_R2

open OMA.S_oeis_a056921

/-- Composite leaf at bound 3071: an odd composite `n`, not divisible by `5`, with no odd
divisor in `[3, 3071]` other than `5`, does not divide `a (n - 1)`. -/
def H1 : Prop := ∀ n : ℕ, Odd n → 1 < n → ¬ n.Prime → ¬ 5 ∣ n →
    (∀ m : ℕ, Odd m → 3 ≤ m → m ≤ 3071 → m ≠ 5 → ¬ m ∣ n) → ¬ n ∣ a (n - 1)

/-- Prime front: no prime `s ≥ 3072` with `s ≡ 1 [MOD 4]` divides `a (s - 1)`. -/
def H2 : Prop := ∀ s : ℕ, s.Prime → 3072 ≤ s → s % 4 = 1 → ¬ s ∣ a (s - 1)

/-- Iterated antiperiod: `a (k + 4 m s) ≡ (-1)^s a k (mod m)` for odd `m`. -/
theorem shift (m s k : ℕ) (hm : Odd m) :
    (a (k + 4 * m * s) : ZMod m) = (-1 : ZMod m) ^ s * (a k : ZMod m) := by
  obtain ⟨f, hf0, hf1, hf2⟩ := OMA.R_oeis_a056921_R1.exists_f
  obtain ⟨D, hD0, hDs⟩ := OMA.R_oeis_a056921_R1.exists_D (ZMod m)
  induction s generalizing k with
  | zero => rw [Nat.mul_zero, Nat.add_zero, pow_zero, one_mul]
  | succ s ih =>
      have hidx : k + 4 * m * (s + 1) = (k + 4 * m * s) + 4 * m := by ring
      rw [hidx, OMA.R_oeis_a056921_R1.a_antiperiod f hf0 hf1 hf2 D hD0 hDs hm (k + 4 * m * s),
        ih, pow_succ]
      ring

/-- A vanishing shifted value forces the unshifted value to vanish modulo an odd `m`. -/
theorem cast_zero (m s k : ℕ) (hm : Odd m)
    (h : (a (k + 4 * m * s) : ZMod m) = 0) : (a k : ZMod m) = 0 := by
  have hs := shift m s k hm
  rw [hs] at h
  rcases Nat.even_or_odd s with hse | hso
  · rw [hse.neg_one_pow, one_mul] at h; exact h
  · rw [hso.neg_one_pow] at h; simpa using h

set_option maxRecDepth 8000 in
set_option maxHeartbeats 200000000 in
/-- Kernel-checked base congruences for every odd `m ∈ [3, 3071]`, `m ≠ 5`. -/
private theorem tbl' : ∀ m ∈ Finset.Icc 3 3071, Odd m → m ≠ 5 →
    ¬ m ∣ a (m - 1) ∧ ¬ m ∣ a (3 * m - 1) := by
  decide +kernel

/-- Key lemma at the extended bound: an odd multiple of a checked `m` avoids `m`. -/
private theorem key' (m : ℕ) (hm : Odd m) (h3 : 3 ≤ m) (hM : m ≤ 3071) (hm5 : m ≠ 5)
    {n : ℕ} (hn : Odd n) (hmn : m ∣ n) : ¬ m ∣ a (n - 1) := by
  have htbl := tbl' m (Finset.mem_Icc.mpr ⟨h3, hM⟩) hm hm5
  intro hdvd
  obtain ⟨t, rfl⟩ := hmn
  have ht : Odd t := by
    rw [Nat.odd_iff]
    have h2 : (m * t) % 2 = 1 := Nat.odd_iff.mp hn
    have hm2 : m % 2 = 1 := Nat.odd_iff.mp hm
    have h := Nat.mul_mod m t 2
    rw [hm2, one_mul, Nat.mod_mod_of_dvd t (by decide : 2 ∣ 2)] at h
    omega
  obtain ⟨u, rfl⟩ := ht
  rcases Nat.even_or_odd u with ⟨r, rfl⟩ | ⟨r, rfl⟩
  · have hidx : m * (2 * (r + r) + 1) - 1 = (m - 1) + 4 * m * r := by
      have h : m * (2 * (r + r) + 1) = 4 * m * r + m := by ring_nf
      omega
    have hz : (a ((m - 1) + 4 * m * r) : ZMod m) = 0 := by
      rw [← hidx]
      exact (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
    exact htbl.1 ((ZMod.natCast_eq_zero_iff _ _).mp (cast_zero m r (m - 1) hm hz))
  · have hidx : m * (2 * (2 * r + 1) + 1) - 1 = (3 * m - 1) + 4 * m * r := by
      have h : m * (2 * (2 * r + 1) + 1) = 4 * m * r + 3 * m := by ring_nf
      omega
    have hz : (a ((3 * m - 1) + 4 * m * r) : ZMod m) = 0 := by
      rw [← hidx]
      exact (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
    exact htbl.2 ((ZMod.natCast_eq_zero_iff _ _).mp (cast_zero m r (3 * m - 1) hm hz))

/-- Direct coverage: any odd multiple of a checked `m` settles the divisibility. -/
theorem covered (n m : ℕ) (hm : Odd m) (h3 : 3 ≤ m) (hM : m ≤ 3071) (hm5 : m ≠ 5)
    (hn : Odd n) (hmn : m ∣ n) : ¬ n ∣ a (n - 1) := by
  intro hdvd
  exact key' m hm h3 hM hm5 hn hmn (dvd_trans hmn hdvd)

/-- Residual descent: a candidate `5 s` descends to `s ∣ a (s - 1)`. -/
theorem descent5 (s : ℕ) (hs : Odd s)
    (hdvd : 5 * s ∣ a (5 * s - 1)) : s ∣ a (s - 1) := by
  have hidx : 5 * s - 1 = (s - 1) + 4 * s * 1 := by omega
  have hz : (a ((s - 1) + 4 * s * 1) : ZMod s) = 0 := by
    rw [← hidx]
    refine (ZMod.natCast_eq_zero_iff _ _).mpr ?_
    exact dvd_trans (dvd_mul_left s 5) hdvd
  have hc := cast_zero s 1 (s - 1) hs hz
  rwa [ZMod.natCast_eq_zero_iff] at hc

/-- Half the residual family is closed outright: `s ≡ 3 [MOD 4]` never works
(the second base congruence at `m = 5` holds: `5 ∤ a 14`). -/
theorem five_three (s : ℕ) (hs : Odd s) (h34 : s % 4 = 3) :
    ¬ 5 * s ∣ a (5 * s - 1) := by
  intro hdvd
  obtain ⟨u, hu⟩ := hs
  rcases Nat.even_or_odd u with ⟨w, hw⟩ | ⟨w, hw⟩
  · -- s = 4 w + 1: contradicts h34
    exfalso
    rw [hu, hw] at h34
    omega
  · -- s = 4 w + 3: 5 s - 1 = 14 + 4 * 5 * w, antiperiod at m = 5
    rw [hu, hw] at hdvd
    have hidx : 5 * (2 * (2 * w + 1) + 1) - 1 = 14 + 4 * 5 * w := by omega
    have hz : (a (14 + 4 * 5 * w) : ZMod 5) = 0 := by
      rw [← hidx]
      exact (ZMod.natCast_eq_zero_iff _ _).mpr
        (dvd_trans (dvd_mul_right 5 (2 * (2 * w + 1) + 1)) hdvd)
    have hc := cast_zero 5 w 14 (by decide) hz
    exact (by decide : (a 14 : ZMod 5) ≠ 0) hc

/-- Absorption: the `5 ∣ n` case of the target follows from `H1` plus the prime front `H2`.
A candidate `n = 5 s` has `5 ∤ s` (otherwise `25 ∣ n` is a checked divisor), descends by
`descent5` to `s ∣ a (s - 1)`; composite `s` contradicts `H1`, `s ≤ 3071` contradicts the
table, `s ≡ 3 [4]` is killed by `five_three`, leaving a prime `s ≥ 3072`, `s ≡ 1 [4]`,
excluded by `H2`. -/
theorem h1_of_h2 (hl : H1) (hp : H2) :
    ∀ n : ℕ, Odd n → 1 < n → ¬ n.Prime → 5 ∣ n →
      (∀ m : ℕ, Odd m → 3 ≤ m → m ≤ 3071 → m ≠ 5 → ¬ m ∣ n) → ¬ n ∣ a (n - 1) := by
  intro n hn h1n hnp h5 hsmall hdvd
  have h55 : ¬ 25 ∣ n := by
    intro h
    exact hsmall 25 (by decide) (by decide) (by decide) (by decide) h
  obtain ⟨s, rfl⟩ := h5
  have hs : Odd s := by
    rw [Nat.odd_iff]
    have h2' : (5 * s) % 2 = 1 := Nat.odd_iff.mp hn
    rw [show (5 * s) % 2 = s % 2 from by omega] at h2'
    exact h2'
  have hs5 : ¬ 5 ∣ s := by
    intro h
    obtain ⟨w, hw⟩ := h
    exact h55 ⟨w, by omega⟩
  have hs1 : 1 < s := by
    rcases Nat.eq_zero_or_pos s with hs0 | hsp
    · exact absurd hn (by simpa [hs0] using not_odd_zero)
    · rcases eq_or_ne s 1 with rfl | hsne
      · exact absurd (by decide : Nat.Prime (5 * 1)) hnp
      · omega
  have hdesc : s ∣ a (s - 1) := descent5 s hs hdvd
  by_cases hprime : s.Prime
  · have hs3 : 3 ≤ s := by
      obtain ⟨u, hu⟩ := hs
      omega
    have hsne5 : s ≠ 5 := fun he => hs5 (by rw [he])
    have hbig : 3072 ≤ s := by
      by_cases hle : s ≤ 3071
      · exact absurd (dvd_mul_left s 5) (hsmall s hs hs3 hle hsne5)
      · omega
    have hmod : s % 4 = 1 := by
      by_cases h34 : s % 4 = 3
      · exact absurd hdvd (five_three s hs h34)
      · obtain ⟨u, hu⟩ := hs
        rcases Nat.even_or_odd u with ⟨w, rfl⟩ | ⟨w, rfl⟩
        · omega
        · exfalso
          have h34' : s % 4 = 3 := by omega
          exact h34 h34'
    exact hp s hprime hbig hmod hdesc
  · have hsmall_s : ∀ m : ℕ, Odd m → 3 ≤ m → m ≤ 3071 → m ≠ 5 → ¬ m ∣ s := by
      intro m hm h3 hM hm5 hms
      exact hsmall m hm h3 hM hm5 (dvd_trans hms (dvd_mul_left s 5))
    exact absurd hdesc (hl s hs hs1 hprime hs5 hsmall_s)

/-- The reduction: the composite leaf at bound 3071 plus the prime front settle the
merged step `R1.H2` (no odd composite divides `a (n - 1)`). -/
theorem main : H1 → H2 → OMA.R_oeis_a056921_R1.H2 := by
  intro h1 h2 n ho h1n hnp
  by_cases hex : ∃ m : ℕ, Odd m ∧ 3 ≤ m ∧ m ≤ 3071 ∧ m ≠ 5 ∧ m ∣ n
  · obtain ⟨m, hmo, h3, hM, hm5, hmn⟩ := hex
    exact covered n m hmo h3 hM hm5 ho hmn
  · have hside : ∀ m : ℕ, Odd m → 3 ≤ m → m ≤ 3071 → m ≠ 5 → ¬ m ∣ n :=
      fun m hmo h3 hM hm5 hmn => hex ⟨m, hmo, h3, hM, hm5, hmn⟩
    by_cases h5 : 5 ∣ n
    · exact h1_of_h2 h1 h2 n ho h1n hnp h5 hside
    · exact h1 n ho h1n hnp h5 hside

end OMA.R_oeis_a056921_R1_H2_R2
