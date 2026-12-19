import OMAStatements.S_oeis_a116184
import Mathlib

/- Alexander Adamchuk’s harmonic-number conjecture, statement PR #16467.
   The first Lean proof is PR #31855. The intermediate proof in batch #175047
   clears the denominators with 36 factorial, as we do below. For each base x
   the third power of x^36-1 vanishes modulo 37³. Summing finite differences
   then reduces every exponent in the progression to three initial moments. -/

namespace Harmonic36

private abbrev M := 37^3
private def base (j : ℕ) : ZMod M := ((Nat.factorial 36 / j : ℕ) : ZMod M)
private def moment (k d : ℕ) : ZMod M :=
  ∑ j ∈ Finset.Icc (1 : ℕ) 36, base j ^ (3+36*k) * (base j ^ 36 - 1)^d

set_option maxRecDepth 8192 in
private lemma moments (k : ℕ) : ∀ d, moment k d = 0 := by
  induction k with
  | zero =>
    intro d
    by_cases h : d < 3
    · interval_cases d <;> decide
    obtain ⟨e, he⟩ : ∃ e, d = 3 + e := ⟨d-3, by omega⟩
    have nilpotent : ∀ j ∈ Finset.Icc (1 : ℕ) 36, (base j ^ 36 - 1)^3 = 0 := by decide
    apply Finset.sum_eq_zero
    intro j hj
    rw [he, pow_add (base j ^ 36 - 1), nilpotent j hj, zero_mul, mul_zero]
  | succ k ih =>
    intro d
    have step : moment (k+1) d = moment k d + moment k (d+1) := by
      unfold moment
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [show 3+36*(k+1) = 3+36*k+36 by omega, pow_add, pow_succ (base j^36-1)]
      ring
    rw [step, ih, ih, add_zero]

end Harmonic36

open Harmonic36 OMA.S_oeis_a116184 in
theorem OMA.solution : type_of% @OMA.S_oeis_a116184.main := by
  intro k
  let n := 3+36*k
  let S : ℕ := ∑ j ∈ Finset.Icc (1 : ℕ) 36, (Nat.factorial 36 / j)^n
  let D := (Nat.factorial 36)^n
  have hS_dvd : M ∣ S := (ZMod.natCast_eq_zero_iff S M).mp (by
    simpa only [S, Nat.cast_sum, Nat.cast_pow, moment, base, pow_zero, mul_one, n] using moments k 0)
  have hq : H36 n = (S : ℚ) / D := by
    unfold H36; dsimp only [S, D]; push_cast; rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjd := Nat.dvd_factorial (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2
    have hj0 : (j : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp hj).1; omega)
    have hf0 : ((Nat.factorial 36 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero 36)
    have hdiv : ((Nat.factorial 36 / j : ℕ) : ℚ) = ((Nat.factorial 36 : ℕ) : ℚ) / j :=
      (eq_div_iff hj0).mpr (by exact_mod_cast Nat.div_mul_cancel hjd)
    rw [hdiv, div_pow, div_div, mul_comm ((j : ℚ) ^ n), ← div_div, div_self (pow_ne_zero n hf0), one_div]
  have hnum : ((H36 n).num : ℚ) / (H36 n).den = (S : ℚ) / D := by rw [Rat.num_div_den, hq]
  have hD0 : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero n (Nat.factorial_ne_zero 36))
  have hden0 : ((H36 n).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (H36 n).den_nz
  have hcross : (H36 n).num * (D : ℤ) = (S : ℤ) * (H36 n).den := by
    exact_mod_cast (by field_simp at hnum; linarith : ((H36 n).num : ℚ) * D = S * (H36 n).den)
  have hcop : Nat.Coprime M (Nat.factorial 36) := by decide
  exact (hcop.pow_right n).isCoprime.dvd_of_dvd_mul_right (by rw [hcross]; exact dvd_mul_of_dvd_left (Int.ofNat_dvd.mpr hS_dvd) _)
