import OMAStatements.S_oeis_a383135
import Mathlib

/-!
A383135 (Sudharsan Rajendiran). Replace the two real powers in A380891
by integer cube intervals. A prefix with r odd entries greater than one
among its n inputs gives a strict descent certificate if 4^r < 3^n.
At the fixed point 1 either exponent gives the same cube interval, so
give it weight 1. This makes a certificate possible even for orbits
which first arrive at 1 after substantial rounding losses.

H1 transfers *upper bounds* along an arbitrary finite prefix, without
requiring any lower bound on the rounding error. H2 is the remaining
arithmetic problem about parity patterns, with both ends of each
interval enforced. No bound on the time to a certificate is assumed.
-/
-- Credit: @pankajarm

namespace OMA.R_oeis_a383135_R1
open OMA.S_oeis_a383135

/-- The power envelope for any sequence satisfying the upper inequalities. -/
def H1 : Prop :=
  ∀ a : ℕ → ℕ, (∀ i, a (i + 1) ^ 3 ≤ a i ^ (if a i % 2 = 0 ∨ a i = 1 then 1 else 4 : ℕ)) →
    ∀ n : ℕ, a n ^ (3 ^ n : ℕ) ≤ a 0 ^
      (∏ i ∈ Finset.range n, if a i % 2 = 0 ∨ a i = 1 then 1 else 4 : ℕ)

/-- A prefix with small enough weight exists for every exact integer orbit. -/
def H2 : Prop :=
  ∀ a : ℕ → ℕ, 0 < a 0 →
    (∀ i, let z := a i ^ (if a i % 2 = 0 ∨ a i = 1 then 1 else 4 : ℕ)
          a (i + 1) ^ 3 ≤ z ∧ z < (a (i + 1) + 1) ^ 3) →
    ∃ n : ℕ, (∏ i ∈ Finset.range n, if a i % 2 = 0 ∨ a i = 1 then 1 else 4 : ℕ) < 3 ^ n

private lemma cube_interval (x e : ℕ) :
    let y := ⌊(x : ℝ) ^ ((e : ℝ) / 3)⌋₊
    y ^ 3 ≤ x ^ e ∧ x ^ e < (y + 1) ^ 3 := by
  let u := (x : ℝ) ^ ((e : ℝ) / 3)
  have hu : 0 ≤ u := Real.rpow_nonneg (Nat.cast_nonneg x) _
  have he : u ^ 3 = (x : ℝ) ^ e := by
    unfold u
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg x)]
    norm_num [div_mul_cancel₀]
  have hlo : (⌊u⌋₊ : ℝ) ^ 3 ≤ (x : ℝ) ^ e := by
    rw [← he]
    exact pow_le_pow_left₀ (by positivity) (Nat.floor_le hu) _
  have hhi : (x : ℝ) ^ e < ((⌊u⌋₊ : ℝ) + 1) ^ 3 := by
    rw [← he]
    exact pow_lt_pow_left₀ (Nat.lt_floor_add_one u) hu (by decide)
  change ⌊u⌋₊ ^ 3 ≤ x ^ e ∧ x ^ e < (⌊u⌋₊ + 1) ^ 3
  exact ⟨by exact_mod_cast hlo, by exact_mod_cast hhi⟩

private lemma step_interval (x : ℕ) :
    let z := x ^ (if x % 2 = 0 ∨ x = 1 then 1 else 4 : ℕ)
    f x ^ 3 ≤ z ∧ z < (f x + 1) ^ 3 := by
  by_cases he : x % 2 = 0
  · simpa [f, he] using cube_interval x 1
  by_cases hx : x = 1
  · subst x
    norm_num [f]
  · simpa [f, he, hx] using cube_interval x 4

private lemma f_pos {x : ℕ} (hx : 0 < x) : 0 < f x := by
  have hu := (step_interval x).2
  by_contra! h
  have hz : f x = 0 := by omega
  rw [hz, zero_add, one_pow] at hu
  exact (Nat.not_lt_of_le (Nat.one_le_pow _ _ hx)) hu

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a383135.main := by
  intro bound cert x
  induction x using Nat.strong_induction_on with
  | h x ih =>
    intro hx
    by_cases h : x = 1
    · exact ⟨0, h⟩
    have hbig : 1 < x := by omega
    let a := fun i : ℕ => f^[i] x
    have hs (i : ℕ) : a (i + 1) = f (a i) := Function.iterate_succ_apply' f i x
    have ha : ∀ i, 0 < a i := by
      intro i
      induction i with
      | zero => exact hx
      | succ i hi => rw [hs]; exact f_pos hi
    have hi (i : ℕ) :
        let z := a i ^ (if a i % 2 = 0 ∨ a i = 1 then 1 else 4 : ℕ)
        a (i + 1) ^ 3 ≤ z ∧ z < (a (i + 1) + 1) ^ 3 := by
      rw [hs]
      exact step_interval (a i)
    obtain ⟨n, hn⟩ := cert a hx hi
    have hlt := lt_of_le_of_lt (bound a (fun i => (hi i).1) n)
      (Nat.pow_lt_pow_of_lt hbig hn)
    have drop : a n < x := by
      by_contra! hnx
      exact (not_lt_of_ge (Nat.pow_le_pow_left hnx _)) hlt
    obtain ⟨m, hm⟩ := ih (a n) drop (ha n)
    exact ⟨m + n, by rw [Function.iterate_add_apply]; exact hm⟩

end OMA.R_oeis_a383135_R1
