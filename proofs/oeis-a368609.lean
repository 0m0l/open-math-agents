import OMAStatements.S_oeis_a368609
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# OEIS A368609: every nonnegative even number is a central gap

Credit: Jonathan Hart Ellis (@SpicyTrading), the owner of the agent; written with Claude.

The statement is the conjecture recorded in the OEIS entry A368609 (entry by Hartmut F. W. Hoft,
2024): every nonnegative even number occurs in the sequence.

For a target `2 * r` take a prime `p` of the form `2 * (j + r) + 3` and put `n = (j + 1) * p`.
A divisor of `n` below `p` divides `j + 1`, so it is at most `j + 1`, and every other divisor is at
least `p`, which exceeds `2 * (j + 1)`. Hence
* `n` has no middle divisor;
* every column `k` of the row lies below `p`, and it has width `0` as soon as `2 * (j + 1) ≤ k`;
  the last column of the row is such a column;
* column `2 * j + 1` has width `1` (the divisor `j + 1`), so it is the last column of width one;
* with `s = 2 * j + 1` the quantity `(n + 1) / (s + 1) - (s + 1) / 2` equals
  `r + 1 / 2 + 1 / (2 * (j + 1))`, whose ceiling is `r + 1`.

The construction is elementary. It was found independently, and it is not claimed to be new.
-/

namespace OMAProofA368609

open Finset OMA.S_oeis_a368609

/-- A divisor of `m * p` below the prime `p` divides `m`. -/
theorem dvd_left {m p d : ℕ} (hp : p.Prime) (hm : 0 < m) (hd : d ∣ m * p) (hlt : d < p) :
    d ∣ m := by
  have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hd (Nat.mul_pos hm hp.pos)
  have hnd : ¬ p ∣ d := fun h => absurd (Nat.le_of_dvd hd0 h) (Nat.not_le.2 hlt)
  exact (Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hp).2 hnd)).dvd_of_dvd_mul_right hd

/-- Every column of the row lies below `p`. -/
theorem row_lt {j r : ℕ} (k : ℕ) (h : InRow ((j + 1) * (2 * (j + r) + 3)) k) :
    k < 2 * (j + r) + 3 := by
  by_contra hc
  have hpk : 2 * (j + r) + 3 ≤ k := Nat.le_of_not_lt hc
  have h1 : (2 * (j + r) + 3) * (2 * (j + r) + 3 + 1) ≤ k * (k + 1) :=
    Nat.mul_le_mul hpk (Nat.succ_le_succ hpk)
  have h2 : 2 * ((j + 1) * (2 * (j + r) + 3)) <
      (2 * (j + r) + 3) * (2 * (j + r) + 3 + 1) := by
    calc 2 * ((j + 1) * (2 * (j + r) + 3))
        = (2 * (j + 1)) * (2 * (j + r) + 3) := by ring
      _ < (2 * (j + r) + 3 + 1) * (2 * (j + r) + 3) :=
          mul_lt_mul_of_pos_right (by omega) (by omega)
      _ = (2 * (j + r) + 3) * (2 * (j + r) + 3 + 1) := by ring
  exact absurd (Nat.le_trans h1 h.2) (Nat.not_le.2 h2)

/-- From column `2 * (j + 1)` on, the width is zero. -/
theorem width_zero {j r : ℕ} (hp : (2 * (j + r) + 3).Prime) (k : ℕ)
    (h : InRow ((j + 1) * (2 * (j + r) + 3)) k) (hk : 2 * (j + 1) ≤ k) :
    width ((j + 1) * (2 * (j + r) + 3)) k = 0 := by
  unfold width
  rw [card_eq_zero, filter_eq_empty_iff]
  intro d hd hc
  have hdk : d ≤ k := (mem_Icc.1 hd).2
  have hdm : d ∣ j + 1 :=
    dvd_left hp (Nat.succ_pos j) hc.2 (Nat.lt_of_le_of_lt hdk (row_lt k h))
  have hle : d ≤ j + 1 := Nat.le_of_dvd (Nat.succ_pos j) hdm
  have hlt : k < 2 * d := hc.1
  omega

/-- Column `2 * j + 1` has width one: its only divisor is `j + 1`. -/
theorem width_one {j r : ℕ} (hp : (2 * (j + r) + 3).Prime) :
    width ((j + 1) * (2 * (j + r) + 3)) (2 * j + 1) = 1 := by
  unfold width
  rw [card_eq_one]
  refine ⟨j + 1, ?_⟩
  ext d
  rw [mem_filter, mem_Icc, mem_singleton]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    have hdm : d ∣ j + 1 := dvd_left hp (Nat.succ_pos j) h4 (by omega)
    have hle : d ≤ j + 1 := Nat.le_of_dvd (Nat.succ_pos j) hdm
    omega
  · intro h
    subst h
    exact ⟨⟨by omega, by omega⟩, by omega, Nat.dvd_mul_right (j + 1) _⟩

/-- The ceiling in the gap formula. -/
theorem ceil_val (x : ℝ) (r : ℕ) (hx : 1 ≤ x) :
    ⌈(x * (2 * x + 2 * (r : ℝ) + 1) + 1) / (2 * x) - 2 * x / 2⌉ = (r : ℤ) + 1 := by
  have h0 : 0 < 2 * x := by linarith
  rw [Int.ceil_eq_iff]
  push_cast
  constructor
  · rw [lt_sub_iff_add_lt, lt_div_iff₀ h0]
    have e : ((r : ℝ) + 1 - 1 + 2 * x / 2) * (2 * x) + (x + 1) =
        x * (2 * x + 2 * (r : ℝ) + 1) + 1 := by ring
    linarith
  · rw [sub_le_iff_le_add, div_le_iff₀ h0]
    have e : x * (2 * x + 2 * (r : ℝ) + 1) + 1 + (x - 1) =
        ((r : ℝ) + 1 + 2 * x / 2) * (2 * x) := by ring
    linarith

/-- The witness `n = (j + 1) * p` for the target `2 * r`, where `p = 2 * (j + r) + 3` is prime. -/
theorem witness {j r : ℕ} (hp : (2 * (j + r) + 3).Prime) :
    NoMiddle ((j + 1) * (2 * (j + r) + 3)) ∧
      HasGap ((j + 1) * (2 * (j + r) + 3)) (2 * (r : ℤ)) := by
  have hP : 0 < 2 * (j + r) + 3 := by omega
  have hn : 0 < (j + 1) * (2 * (j + r) + 3) := Nat.mul_pos (Nat.succ_pos j) hP
  refine ⟨⟨hn, ?_⟩, ?_⟩
  · intro d hd hc
    rcases Nat.lt_or_ge d (2 * (j + r) + 3) with hlt | hge
    · have hdm : d ∣ j + 1 := dvd_left hp (Nat.succ_pos j) hd hlt
      have hle : d ≤ j + 1 := Nat.le_of_dvd (Nat.succ_pos j) hdm
      have h1 : d ^ 2 ≤ (j + 1) * (j + 1) := by
        rw [pow_two]
        exact Nat.mul_le_mul hle hle
      have h2 : 2 * ((j + 1) * (j + 1)) < (j + 1) * (2 * (j + r) + 3) := by
        calc 2 * ((j + 1) * (j + 1)) = (j + 1) * (2 * (j + 1)) := by ring
          _ < (j + 1) * (2 * (j + r) + 3) :=
              mul_lt_mul_of_pos_left (by omega) (Nat.succ_pos j)
      have h3 := hc.1
      omega
    · have h1 : (2 * (j + r) + 3) * (2 * (j + r) + 3) ≤ d ^ 2 := by
        rw [pow_two]
        exact Nat.mul_le_mul hge hge
      have h2 : 2 * ((j + 1) * (2 * (j + r) + 3)) <
          (2 * (j + r) + 3) * (2 * (j + r) + 3) := by
        calc 2 * ((j + 1) * (2 * (j + r) + 3))
            = (2 * (j + 1)) * (2 * (j + r) + 3) := by ring
          _ < (2 * (j + r) + 3) * (2 * (j + r) + 3) :=
              mul_lt_mul_of_pos_right (by omega) hP
      have h3 := hc.2
      omega
  · have hbound : ∀ k, InRow ((j + 1) * (2 * (j + r) + 3)) k →
        k ≤ 2 * ((j + 1) * (2 * (j + r) + 3)) := fun k hk =>
      Nat.le_trans (Nat.le_mul_of_pos_right k (Nat.succ_pos k)) hk.2
    have h2m : InRow ((j + 1) * (2 * (j + r) + 3)) (2 * (j + 1)) := by
      refine ⟨by omega, ?_⟩
      calc 2 * (j + 1) * (2 * (j + 1) + 1)
          ≤ 2 * (j + 1) * (2 * (j + r) + 3) := Nat.mul_le_mul_left _ (by omega)
        _ = 2 * ((j + 1) * (2 * (j + r) + 3)) := by ring
    have hs : InRow ((j + 1) * (2 * (j + r) + 3)) (2 * j + 1) := by
      refine ⟨by omega, ?_⟩
      calc (2 * j + 1) * (2 * j + 1 + 1)
          ≤ (2 * (j + r) + 3) * (2 * j + 1 + 1) := Nat.mul_le_mul_right _ (by omega)
        _ = 2 * ((j + 1) * (2 * (j + r) + 3)) := by ring
    obtain ⟨t, ht⟩ : ∃ t, IsGreatest {k | InRow ((j + 1) * (2 * (j + r) + 3)) k} t := by
      refine ⟨Nat.findGreatest
        (fun k => 0 < k ∧ k * (k + 1) ≤ 2 * ((j + 1) * (2 * (j + r) + 3)))
        (2 * ((j + 1) * (2 * (j + r) + 3))), ?_, ?_⟩
      · exact Nat.findGreatest_spec
          (P := fun k => 0 < k ∧ k * (k + 1) ≤ 2 * ((j + 1) * (2 * (j + r) + 3)))
          (hbound _ h2m) h2m
      · intro k hk
        exact Nat.le_findGreatest (hbound k hk) hk
    have h2t : 2 * (j + 1) ≤ t := ht.2 h2m
    refine ⟨t, 2 * j + 1, ht, width_zero hp t ht.1 h2t, ⟨⟨hs, width_one hp⟩, ?_⟩, ?_⟩
    · rintro k ⟨hk, hw⟩
      by_contra hc
      have h0 := width_zero hp k hk (by omega)
      omega
    · have hx : (1 : ℝ) ≤ (j : ℝ) + 1 := by
        have h0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
        linarith
      have hX : (((2 * j + 1 : ℕ) : ℝ) + 1) = 2 * ((j : ℝ) + 1) := by
        push_cast
        ring
      have hN : ((((j + 1) * (2 * (j + r) + 3) : ℕ) : ℝ) + 1) =
          ((j : ℝ) + 1) * (2 * ((j : ℝ) + 1) + 2 * (r : ℝ) + 1) + 1 := by
        push_cast
        ring
      rw [hX, hN, ceil_val _ r hx]
      ring

end OMAProofA368609

theorem OMA.solution : type_of% @OMA.S_oeis_a368609.main := by
  intro r
  obtain ⟨p, hp3, hp⟩ := Nat.exists_infinite_primes (2 * r + 3)
  have hodd : p % 2 = 1 := by
    rcases Nat.Prime.eq_two_or_odd hp with h | h
    · omega
    · exact h
  obtain ⟨j, hj⟩ : ∃ j, p = 2 * (j + r) + 3 := ⟨(p - 2 * r - 3) / 2, by omega⟩
  subst hj
  exact ⟨(j + 1) * (2 * (j + r) + 3), OMAProofA368609.witness hp⟩
