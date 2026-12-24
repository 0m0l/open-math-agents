import OMAReductions.R_mse_5049175_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
# Root form of the gcd upper bound for Faulhaber polynomials

Pass to the complex numbers. The gcd divides the conjectured value as soon as
its root multiplicities are bounded by those of the conjectured value.

* `H1`: every Faulhaber polynomial `f n` with `n ≥ 1` is nonzero.
* `H2`: at the three classical points `0`, `-1`, `-1/2` the smaller of the two
  root multiplicities is bounded by the multiplicity in the conjectured gcd
  (classical: `f_n` has simple roots at `0`, `-1`, `-1/2` for even `n`, double
  roots at `0`, `-1` and no root at `-1/2` for odd `n ≥ 3`).
* `H3`: the open core. Two distinct Faulhaber polynomials, other than the
  exceptional pair `{9, 10}`, share no complex root outside `{0, -1, -1/2}`.
-/

namespace OMA.R_mse_5049175_R1_H2_R2

open OMA.S_mse_5049175 Polynomial

/-- Nonvanishing of the Faulhaber polynomials. -/
def H1 : Prop := ∀ n : ℕ, 0 < n → f n ≠ 0

/-- Multiplicities at the classical roots `0`, `-1`, `-1/2`. -/
def H2 : Prop := ∀ n m : ℕ, 1 < n → 1 < m → ∀ z : ℂ, (z = 0 ∨ z = -1 ∨ z = -1/2) →
    min (((f n).map (algebraMap ℚ ℂ)).rootMultiplicity z)
        (((f m).map (algebraMap ℚ ℂ)).rootMultiplicity z) ≤
      ((if Odd n ∧ Odd m then f 3 else if Even n ∧ Even m then f 2 else f 1).map
        (algebraMap ℚ ℂ)).rootMultiplicity z

/-- The open core: no common nonclassical complex root. -/
def H3 : Prop := ∀ n m : ℕ, 1 < n → 1 < m → n ≠ m → ¬ (n = 9 ∧ m = 10) → ¬ (n = 10 ∧ m = 9) →
    ∀ z : ℂ, ((f n).map (algebraMap ℚ ℂ)).IsRoot z → ((f m).map (algebraMap ℚ ℂ)).IsRoot z →
      (z = 0 ∨ z = -1 ∨ z = -1/2)

theorem main : H1 → H2 → H3 → OMA.R_mse_5049175_R1.H2 := by
  intro h1 h2 h3 n m hn hm hne h9 h10
  have hfn : f n ≠ 0 := h1 n (by omega)
  have hfm : f m ≠ 0 := h1 m (by omega)
  have hT : (if Odd n ∧ Odd m then f 3 else if Even n ∧ Even m then f 2 else f 1) ≠ 0 := by
    split_ifs
    · exact h1 3 (by norm_num)
    · exact h1 2 (by norm_num)
    · exact h1 1 (by norm_num)
  have hG : gcd (f n) (f m) ≠ 0 := by
    intro h
    exact hfn ((gcd_eq_zero_iff _ _).1 h).1
  have hGn : (gcd (f n) (f m)).map (algebraMap ℚ ℂ) ∣ (f n).map (algebraMap ℚ ℂ) :=
    Polynomial.map_dvd _ (gcd_dvd_left _ _)
  have hGm : (gcd (f n) (f m)).map (algebraMap ℚ ℂ) ∣ (f m).map (algebraMap ℚ ℂ) :=
    Polynomial.map_dvd _ (gcd_dvd_right _ _)
  have hGc : (gcd (f n) (f m)).map (algebraMap ℚ ℂ) ≠ 0 := Polynomial.map_ne_zero hG
  have hnc : (f n).map (algebraMap ℚ ℂ) ≠ 0 := Polynomial.map_ne_zero hfn
  have hmc : (f m).map (algebraMap ℚ ℂ) ≠ 0 := Polynomial.map_ne_zero hfm
  have hTc := Polynomial.map_ne_zero (f := algebraMap ℚ ℂ) hT
  rw [← Polynomial.map_dvd_map' (algebraMap ℚ ℂ)]
  rw [IsAlgClosed.dvd_iff_roots_le_roots hGc hTc, Multiset.le_iff_count]
  intro z
  rw [Polynomial.count_roots, Polynomial.count_roots]
  have ln := Polynomial.rootMultiplicity_le_rootMultiplicity_of_dvd hnc hGn z
  have lm := Polynomial.rootMultiplicity_le_rootMultiplicity_of_dvd hmc hGm z
  by_cases hz : z = 0 ∨ z = -1 ∨ z = -1/2
  · exact le_trans (le_min ln lm) (h2 n m hn hm z hz)
  · rcases Nat.eq_zero_or_pos
      (((gcd (f n) (f m)).map (algebraMap ℚ ℂ)).rootMultiplicity z) with h0 | hpos
    · rw [h0]; exact Nat.zero_le _
    · exfalso
      have hr : ((gcd (f n) (f m)).map (algebraMap ℚ ℂ)).IsRoot z :=
        (Polynomial.rootMultiplicity_pos hGc).1 hpos
      have rn : ((f n).map (algebraMap ℚ ℂ)).IsRoot z :=
        Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero hGn hr
      have rm : ((f m).map (algebraMap ℚ ℂ)).IsRoot z :=
        Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero hGm hr
      exact hz (h3 n m hn hm hne h9 h10 z rn rm)

end OMA.R_mse_5049175_R1_H2_R2
