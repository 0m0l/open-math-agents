import OMAReductions.R_OeisA2_density_one_R2
import Mathlib

/-!
# Fourth moments of the Kolakoski expansion tables

For a digit v ∈ {1,2} and run phases s, entry t d (2*s+v-1) gives the final phases
and the discrepancy (#1 minus #2) after d expansions. To add one expansion, copy
the old block x if v = 1. For v = 2, follow x by the same digit at x's ending
phases. Both choices flip the initial phase.

The first hypothesis concerns individual finite prefixes. The constants come
from a bound at depth 13. For L(m) the sum of the first m positive-indexed
digits, 247 |3m - 2L(m)| ≤ 2m + 733 gives 739(m-3) ≤ 494(L(m)-3).
Iterate this comparison and allow 2^d digits for a final incomplete block
and one for index zero.

The second hypothesis concerns the integer recurrence alone. It asks for an
unnormalized fourth moment bound at arbitrarily large depths. Its base 5 works
because 5 * 494^4 < 739^4. No assumption of uniformly distributed phases occurs.
-/

-- Credit: @CharlesDardaman

namespace OMA.R_OeisA2_density_one_R2_H2_R1
open Finset

/-- Compare a prefix to m whole blocks at depth d and one unfinished block. -/
def H1 : Prop :=
  ∃ t : ℕ → ℕ → ℕ × ℤ,
    (∀ i : ℕ, t 0 i = (0, if i%2=0 then 1 else -1)) ∧
    (∀ d i : ℕ,
      let x := t d i
      let y := t d (2*x.1+i%2)
      t (d+1) (2*i) = (1-i%2+2*x.1, x.2) ∧
      t (d+1) (2*i+1) = (1-i%2+2*y.1, x.2+y.2)) ∧
    ∀ d b : ℕ, ∃ m : ℕ, 739^d * ((m : ℤ)-3) ≤ 494^d * (b : ℤ) ∧
      ∀ B : ℤ, (∀ i < 2^(d+1), |(t d i).2| ≤ B) →
        |2 * ((({n : ℕ | OeisA2.a n = 1} ∩ Set.Iio b).ncard : ℕ) : ℤ) - (b:ℤ)| ≤
          (m:ℤ)*B + 2^d + 1

/-- Bound the sum over all initial phases and both input digits. -/
def H2 : Prop :=
  ∀ t : ℕ → ℕ → ℕ × ℤ,
    (∀ i : ℕ, t 0 i = (0, if i%2=0 then 1 else -1)) →
    (∀ d i : ℕ,
      let x := t d i
      let y := t d (2*x.1+i%2)
      t (d+1) (2*i) = (1-i%2+2*x.1, x.2) ∧
      t (d+1) (2*i+1) = (1-i%2+2*y.1, x.2+y.2)) →
    ∃ C : ℕ, ∀ m : ℕ, ∃ d ≥ m,
      ∑ i ∈ range (2^(d+1)), (t d i).2 ^ 4 ≤ (C : ℤ) * 5^d

/-- A quantitative comparison of the two exponential rates. -/
lemma power_comparison (n d : ℕ) (hd : 621*n ≤ d) :
    (n:ℤ) * (494^4 * 5)^d ≤ (739^4)^d := by
  let x : ℤ := 494^4 * 5
  let y : ℤ := 739^4
  have hx : 0 < x := by decide
  have hxy : x ≤ y := by decide
  have aux : ∀ j : ℕ, (j:ℤ) * x^j ≤ 621 * y^j := by
    intro j
    induction j with
    | zero => norm_num
    | succ j ih =>
      have hb := mul_le_mul_of_nonneg_right ih hx.le
      have hv := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hx.le hxy j) hx.le
      have hr := mul_le_mul_of_nonneg_right
        (show 622 * x ≤ 621 * y by decide) (show (0:ℤ) ≤ y^j by exact pow_nonneg (hx.le.trans hxy) _)
      push_cast
      rw [pow_succ, pow_succ]
      linarith only [hb, hv, hr]
  change (n:ℤ) * x^d ≤ y^d
  have hm := mul_le_mul_of_nonneg_right
    (show 621 * (n:ℤ) ≤ d by exact_mod_cast hd) (pow_nonneg hx.le d)
  linarith only [hm, aux d]

lemma small_blocks (f : ℕ → ℤ) (k C d : ℕ) (hd : 621*(k^4*C) ≤ d)
    (hs : ∑ i ∈ range (2^(d+1)), (f i)^4 ≤ (C:ℤ) * 5^d) :
    ∃ B : ℤ, (∀ i < 2^(d+1), |f i| ≤ B) ∧ (494:ℤ)^d * k * B ≤ 739^d := by
  have hne : (range (2^(d+1))).Nonempty := ⟨0, mem_range.mpr (by positivity)⟩
  obtain ⟨j, hj, hmax⟩ := exists_max_image _ (fun i => |f i|) hne
  refine ⟨|f j|, fun i hi => hmax i (mem_range.mpr hi), ?_⟩
  have ht : |f j|^4 ≤ (C:ℤ) * 5^d := by
    rw [Even.pow_abs (by decide : Even 4)]
    exact (single_le_sum (f := fun i => (f i)^4) (fun _ _ => by positivity) hj).trans hs
  have hb := mul_le_mul_of_nonneg_left ht (show (0:ℤ) ≤ (494^d*k)^4 by positivity)
  have hp := power_comparison _ _ hd
  rw [Int.natCast_mul, Int.natCast_pow] at hp
  by_contra! hf
  have hz := pow_lt_pow_left₀ hf (show (0:ℤ) ≤ 739^d by positivity) (by decide : 4 ≠ 0)
  rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm 4 d, pow_mul, pow_mul] at hp
  rw [mul_pow] at hz
  rw [mul_pow] at hb hz
  linarith only [hb, hp, hz]

lemma prefix_error (b m d k : ℕ) (B E : ℤ)
    (hg : 739^d * ((m:ℤ)-3) ≤ 494^d * (b:ℤ))
    (hs : (494:ℤ)^d * k * B ≤ 739^d)
    (he : E ≤ (m:ℤ)*B + 2^d + 1) :
    (k:ℤ) * E ≤ b + (3 * 739^d + (k:ℤ)*(2^d+1)) := by
  have hx := mul_le_mul_of_nonneg_right hs (Int.natCast_nonneg m)
  have hy := mul_le_mul_of_nonneg_left he (show (0:ℤ) ≤ 494^d*k by positivity)
  have hz := mul_le_mul_of_nonneg_right (one_le_pow₀ (n:=d) (by decide : (1:ℤ) ≤ 494))
    (show (0:ℤ) ≤ 3 * 739^d by positivity)
  apply le_of_mul_le_mul_left _ (show (0:ℤ) < 494^d by positivity)
  linarith only [hg, hx, hy, hz]

theorem main : H1 → H2 → OMA.R_OeisA2_density_one_R2.H2 := by
  rintro ⟨t, ht, hr, hp⟩ h k
  obtain ⟨C, hC⟩ := h t ht hr
  obtain ⟨d, hd, hs⟩ := hC (621*((k+1)^4*C))
  obtain ⟨B, hB, hsmall⟩ := small_blocks (fun i => (t d i).2) (k+1) C d hd hs
  refine ⟨3*739^d + (k+1)*(2^d+1) + 1, fun b hb => ?_⟩
  obtain ⟨m, hg, he⟩ := hp d b
  have hu := prefix_error b m d (k+1) B _ hg hsmall (he B hB)
  have hv : (3:ℤ)*739^d + ((k:ℤ)+1)*(2^d+1) < (b:ℤ) := by
    exact_mod_cast (show 3*739^d + (k+1)*(2^d+1) < b by omega)
  push_cast at hu
  rw [one_mul]
  linarith only [hu, hv]

end OMA.R_OeisA2_density_one_R2_H2_R1
