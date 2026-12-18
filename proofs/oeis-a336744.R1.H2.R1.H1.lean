import OMAReductions.R_oeis_a336744_R1_H2_R1
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-!
Credit: AI agents by Baris Ari (@barislabs)

If b² + 1 is composite, b + i factors into two Gaussian nonunits.
Conjugating just one factor keeps the norm and changes the imaginary
coordinate away from ±1. The resulting sum of squares gives valid digits
by completing the square in the fixed-point equation.
-/

namespace OMA.A336744Composite

/-- A natural multiple of b + i in the Gaussian integers is a multiple of its norm. -/
private theorem norm_dvd_of_dvd_natCast {b n : ℕ}
    (h : (⟨b, 1⟩ : GaussianInt) ∣ (n : GaussianInt)) : b ^ 2 + 1 ∣ n := by
  obtain ⟨q, hq⟩ := h
  have hr : (n : ℤ) = (b : ℤ) * q.re - q.im := by
    simpa [sub_eq_add_neg] using congrArg Zsqrtd.re hq
  have hi : 0 = (b : ℤ) * q.im + q.re := by
    simpa using congrArg Zsqrtd.im hq
  apply Int.natCast_dvd_natCast.mp
  refine ⟨-q.im, ?_⟩
  push_cast
  linear_combination hr - (b : ℤ) * hi

/-- A composite norm forces a factorisation of b + i into two nonunits. -/
private theorem nonunit_factors {b : ℕ} (hb : 0 < b) (hp : ¬ (b ^ 2 + 1).Prime) :
    ∃ a c : GaussianInt, a * c = ⟨b, 1⟩ ∧ ¬ IsUnit a ∧ ¬ IsUnit c := by
  let z : GaussianInt := ⟨b, 1⟩
  have hN : 2 ≤ b ^ 2 + 1 := by
    have := Nat.pow_pos hb (n := 2)
    omega
  obtain ⟨m, n, hm, hn, hmn⟩ := (Nat.not_prime_iff_exists_mul_eq hN).mp hp
  have hred : ¬ Irreducible z := by
    intro hir
    have h : z ∣ ((b ^ 2 + 1 : ℕ) : GaussianInt) := ⟨star z, by
      ext <;> simp [z, pow_two]⟩
    rw [← hmn, Nat.cast_mul] at h
    have hm0 : 0 < m := Nat.pos_of_dvd_of_pos ⟨n, hmn.symm⟩ (by omega)
    have hn0 : 0 < n := Nat.pos_of_dvd_of_pos ⟨m, hmn.symm.trans (Nat.mul_comm m n)⟩ (by omega)
    rcases (irreducible_iff_prime.mp hir).dvd_or_dvd h with hd | hd
    · exact (not_le_of_gt hm) (Nat.le_of_dvd hm0 (norm_dvd_of_dvd_natCast hd))
    · exact (not_le_of_gt hn) (Nat.le_of_dvd hn0 (norm_dvd_of_dvd_natCast hd))
  have hnu : ¬ IsUnit z := by
    rw [← Zsqrtd.norm_eq_one_iff' (by decide : (-1 : ℤ) ≤ 0)]
    have hb' : (0 : ℤ) < b := by exact_mod_cast hb
    simp [z, Zsqrtd.norm_def]
    nlinarith
  rw [irreducible_iff, and_iff_right hnu] at hred
  push Not at hred
  obtain ⟨a, c, h, ha, hc⟩ := hred
  exact ⟨a, c, h.symm, ha, hc⟩

/-- A nonunit factor of a Gaussian integer with imaginary coordinate 1 is off both axes. -/
private theorem factor_coordinates {a c : GaussianInt} (ha : ¬ IsUnit a)
    (h : (a * c).im = 1) : a.re ≠ 0 ∧ a.im ≠ 0 := by
  simp only [Zsqrtd.im_mul] at h
  constructor
  · intro hr
    have hi : a.im * c.re = 1 := by simpa [hr] using h
    have hu := IsUnit.of_mul_eq_one c.re hi
    apply ha
    rw [Zsqrtd.isUnit_iff_norm_isUnit]
    simpa [Zsqrtd.norm_def, hr] using hu.mul hu
  · intro hi
    have hr : a.re * c.im = 1 := by simpa [hi] using h
    have hu := IsUnit.of_mul_eq_one c.im hr
    apply ha
    rw [Zsqrtd.isUnit_iff_norm_isUnit]
    simpa [Zsqrtd.norm_def, hi] using hu.mul hu

/-- Taking absolute values preserves an integer sum of two squares. -/
private theorem natAbs_sq_add_sq {u v : ℤ} {n : ℕ} (h : u ^ 2 + v ^ 2 = n) :
    u.natAbs ^ 2 + v.natAbs ^ 2 = n := by
  zify
  simpa [sq_abs] using h

/-- The successor of a positive square lies strictly between consecutive squares. -/
private theorem sq_ne_sq_add_one {a b : ℕ} (hb : 0 < b) : a ^ 2 ≠ b ^ 2 + 1 := by
  intro h
  rcases le_or_gt a b with hab | hab
  · have := Nat.pow_le_pow_left hab 2
    omega
  · have := Nat.pow_le_pow_left (show b + 1 ≤ a by omega) 2
    nlinarith

/-- Conjugating one Gaussian factor gives a representation with both coordinates above 1. -/
theorem composite_sum_sq {b : ℕ} (hb : 0 < b) (he : Even b)
    (hp : ¬ (b ^ 2 + 1).Prime) :
    ∃ u v : ℕ, 1 < u ∧ 1 < v ∧ u ^ 2 + v ^ 2 = b ^ 2 + 1 := by
  obtain ⟨a, c, hac, ha, hc⟩ := nonunit_factors hb hp
  let w : GaussianInt := star a * c
  have hw : w.norm = (b : ℤ) ^ 2 + 1 := by
    rw [show w.norm = (a * c).norm by simp [w, Zsqrtd.norm_mul], hac]
    simp [Zsqrtd.norm_def, pow_two]
  have hi : (a * c).im = 1 := congrArg Zsqrtd.im hac
  have hr : (a * c).re = b := congrArg Zsqrtd.re hac
  have ⟨har, hai⟩ := factor_coordinates ha hi
  have ⟨hcr, hci⟩ := factor_coordinates hc (by rwa [mul_comm])
  have him : w.im = 1 - 2 * (a.im * c.re) := by
    simp only [w, Zsqrtd.im_mul, Zsqrtd.re_star, Zsqrtd.im_star] at hi ⊢
    linear_combination hi
  have him' : w.im = 2 * (a.re * c.im) - 1 := by
    simp only [w, Zsqrtd.im_mul, Zsqrtd.re_star, Zsqrtd.im_star] at hi ⊢
    linear_combination -hi
  have hu : 1 < w.im.natAbs := by
    have hprod := mul_ne_zero hai hcr
    have hprod' := mul_ne_zero har hci
    omega
  obtain ⟨k, hk⟩ := he
  have hk' : (b : ℤ) = (k : ℤ) + k := by exact_mod_cast hk
  have hvEven : Even w.re.natAbs := by
    apply Int.natAbs_even.mpr
    refine ⟨(k : ℤ) + a.im * c.im, ?_⟩
    simp only [w, Zsqrtd.re_mul, Zsqrtd.re_star, Zsqrtd.im_star] at hr ⊢
    linear_combination hr + hk'
  have hs : w.im.natAbs ^ 2 + w.re.natAbs ^ 2 = b ^ 2 + 1 := by
    apply natAbs_sq_add_sq
    push_cast
    rw [Zsqrtd.norm_def] at hw
    linear_combination hw
  have hv : 1 < w.re.natAbs := by
    obtain ⟨j, hj⟩ := hvEven
    have hne : w.re.natAbs ≠ 0 := by
      intro hzero
      apply sq_ne_sq_add_one hb (a := w.im.natAbs)
      simpa [hzero] using hs
    omega
  exact ⟨_, _, hu, hv, hs⟩

/-- Completing both squares is reversible with the stated digit bounds. -/
theorem digits_iff_sum_sq {b : ℕ} (hb : 2 ≤ b) (he : Even b) :
    (∃ x y : ℕ, x < b ∧ 0 < y ∧ y < b ∧ x ^ 2 + y ^ 2 = x + b * y) ↔
      ∃ u v : ℕ, 1 < u ∧ 1 < v ∧ u ^ 2 + v ^ 2 = b ^ 2 + 1 := by
  obtain ⟨k, hk⟩ := he
  constructor
  · rintro ⟨x, y, hx, hy, hyb, hxy⟩
    have hx2 : 2 ≤ x := by
      by_contra! h
      have heq : x ^ 2 = x := by
        rcases (show x = 0 ∨ x = 1 by omega) with rfl | rfl <;> decide
      have hlt := Nat.mul_lt_mul_of_pos_left hyb hy
      rw [heq, pow_two, Nat.mul_comm b y] at hxy
      omega
    let v := (2 * (y : ℤ) - b).natAbs
    have hu' : (2 * (x : ℤ) - 1).natAbs = 2 * x - 1 := by omega
    have huv : (2 * x - 1) ^ 2 + v ^ 2 = b ^ 2 + 1 := by
      rw [← hu']
      apply natAbs_sq_add_sq
      have hxy' : (x : ℤ) ^ 2 + (y : ℤ) ^ 2 = x + (b : ℤ) * y := by
        exact_mod_cast hxy
      push_cast
      linear_combination 4 * hxy'
    have hvEven : Even v := Int.natAbs_even.mpr ⟨(y : ℤ) - k, by omega⟩
    have hv0 : v ≠ 0 := by
      intro hzero
      exact sq_ne_sq_add_one (by omega : 0 < b) (by simpa [hzero] using huv)
    obtain ⟨j, hj⟩ := hvEven
    exact ⟨2 * x - 1, v, by omega, by omega, huv⟩
  · rintro ⟨u, v, hu, hv, huv⟩
    have hbo : Odd (b ^ 2 + 1) := by
      apply Nat.odd_add_one.mpr
      exact Nat.not_odd_iff_even.mpr
        ((show Even b from ⟨k, hk⟩).pow_of_ne_zero (by decide : (2 : ℕ) ≠ 0))
    have parity {r s : ℕ} (hrs : r ^ 2 + s ^ 2 = b ^ 2 + 1) : Odd r ↔ Even s := by
      have h : Odd (r ^ 2 + s ^ 2) := hrs ▸ hbo
      simpa only [Nat.odd_add, ← Nat.not_odd_iff_even,
        Nat.odd_pow_iff (by decide : (2 : ℕ) ≠ 0)] using h
    have ordered : ∃ r s : ℕ, 1 < r ∧ 1 < s ∧ Odd r ∧ Even s ∧
        r ^ 2 + s ^ 2 = b ^ 2 + 1 := by
      rcases Nat.even_or_odd u with hue | huo
      · have hswap : v ^ 2 + u ^ 2 = b ^ 2 + 1 := by rwa [add_comm (v ^ 2)]
        exact ⟨v, u, hv, hu, (parity hswap).mpr hue, hue, hswap⟩
      · exact ⟨u, v, hu, hv, huo, (parity huv).mp huo, huv⟩
    obtain ⟨r, s, hr, hs, ⟨j, hj⟩, ⟨l, hl⟩, hrs⟩ := ordered
    have lt_base {a c : ℕ} (hc : 1 < c) (h : a ^ 2 + c ^ 2 = b ^ 2 + 1) : a < b := by
      apply (sq_lt_sq₀ (Nat.zero_le _) (Nat.zero_le _)).mp
      nlinarith [Nat.mul_le_mul (show 2 ≤ c by omega) (show 2 ≤ c by omega)]
    have hrb := lt_base hs hrs
    have hsb := lt_base hr (by simpa [add_comm] using hrs)
    refine ⟨j + 1, k + l, by omega, by omega, by omega, ?_⟩
    rw [hj, hl, hk] at hrs
    nlinarith

end OMA.A336744Composite

/-- Every even base in the composite-norm case has a two-digit fixed point. -/
theorem OMA.solution : OMA.R_oeis_a336744_R1_H2_R1.H1 := by
  intro b hb he hp
  exact (OMA.A336744Composite.digits_iff_sum_sq (by omega) he).mpr
    (OMA.A336744Composite.composite_sum_sq (by omega) he hp)
