import OMAReductions.R_mo_510780_R1

/-!
Proof of `OMA.R_mo_510780_R1.H1` (reduction by @bigdegenenergy, whose comment names the idea: the
half-modulus shift). For `4 ∣ c` put `h = c/2` and `U = 1 + h`, a unit with `U * U = 1`. Units are odd,
so `y * h = h`; `n` is even, so `n * h = 0`. Replacing `(x, y, z)` by `(x U, y U, z)` adds `h` to the
argument, which multiplies the character by `-1`. So the sum equals its negative.
-/

namespace OMA.ProverW44.Mo510780

open OMA.S_mo_510780

theorem addChar_add (c : ℕ) [NeZero c] (a b : ZMod c) :
    additiveCharacter c (a + b) = additiveCharacter c a * additiveCharacter c b := by
  unfold additiveCharacter
  rw [← Complex.exp_add, Complex.exp_eq_exp_iff_exists_int]
  have hc : (c : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne c
  have h := Nat.mod_add_div (a.val + b.val) c
  rw [← ZMod.val_add] at h
  generalize (a.val + b.val) / c = q at h
  have hv : (((a + b).val : ℕ) : ℂ) = (a.val : ℂ) + (b.val : ℂ) - (c : ℂ) * (q : ℂ) := by
    rw [eq_sub_iff_add_eq]; exact_mod_cast h
  refine ⟨-(q : ℤ), ?_⟩
  rw [hv]
  push_cast
  field_simp
  ring

theorem addChar_half (c : ℕ) [NeZero c] (h2 : 2 ∣ c) :
    additiveCharacter c ((c / 2 : ℕ) : ZMod c) = -1 := by
  unfold additiveCharacter
  have hc : (c : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne c
  have hlt : c / 2 < c := Nat.div_lt_self (Nat.pos_of_ne_zero (NeZero.ne c)) (by norm_num)
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
  have e : ((c / 2 : ℕ) : ℂ) = (c : ℂ) / 2 := by
    rw [Nat.cast_div h2 (by norm_num)]; norm_num
  rw [e, show 2 * (Real.pi : ℂ) * Complex.I * ((c : ℂ) / 2) / (c : ℂ) = Real.pi * Complex.I by
    field_simp]
  exact Complex.exp_pi_mul_I

theorem main_H1 : OMA.R_mo_510780_R1.H1 := by
  intro n c _ hn hc4
  have h2c : 2 ∣ c := Nat.dvd_trans (by norm_num) hc4
  set h : ZMod c := ((c / 2 : ℕ) : ZMod c) with hh
  have two_h : 2 * h = 0 := by
    rw [hh, show (2 : ZMod c) = ((2 : ℕ) : ZMod c) by norm_num, ← Nat.cast_mul,
      Nat.mul_div_cancel' h2c, ZMod.natCast_self]
  have hh_sq : h * h = 0 := by
    obtain ⟨t, ht⟩ := hc4
    have e : c / 2 * (c / 2) = c * t := by
      rw [ht, show 4 * t / 2 = 2 * t by omega]; ring
    rw [hh, ← Nat.cast_mul, e, Nat.cast_mul, ZMod.natCast_self, zero_mul]
  have unit_h : ∀ y : (ZMod c)ˣ, (y : ZMod c) * h = h := by
    intro y
    have hcop := ZMod.val_coe_unit_coprime y
    obtain ⟨s, hs⟩ : Odd (y : ZMod c).val := by
      rcases Nat.even_or_odd (y : ZMod c).val with he | ho
      · exfalso
        have h2 : 2 ∣ Nat.gcd (y : ZMod c).val c := Nat.dvd_gcd (even_iff_two_dvd.mp he) h2c
        rw [Nat.Coprime.gcd_eq_one hcop] at h2
        norm_num at h2
      · exact ho
    have hy : (y : ZMod c) = 2 * (s : ZMod c) + 1 := by
      rw [← ZMod.natCast_zmod_val (y : ZMod c), hs]; push_cast; ring
    linear_combination (s : ZMod c) * two_h + h * hy
  have n_h : (n : ZMod c) * h = 0 := by
    obtain ⟨r, hr⟩ := hn
    rw [hr]; push_cast
    linear_combination (r : ZMod c) * two_h
  have hu : (1 + h) * (1 + h) = 1 := by linear_combination two_h + hh_sq
  let U : (ZMod c)ˣ := ⟨1 + h, 1 + h, hu, hu⟩
  have hUU : U * U = 1 := Units.ext (by rw [Units.val_mul]; exact hu)
  have key : ∀ x y z : (ZMod c)ˣ,
      additiveCharacter c ((n : ZMod c) * ↑(x * U) + ↑(y * U) + ↑z + ↑((x * U * (y * U) * z)⁻¹))
        = - additiveCharacter c ((n : ZMod c) * ↑x + ↑y + ↑z + ↑((x * y * z)⁻¹)) := by
    intro x y z
    have e1 : x * U * (y * U) * z = x * y * z * (U * U) := by
      rw [mul_mul_mul_comm, mul_right_comm]
    rw [e1, hUU, mul_one, Units.val_mul, Units.val_mul]
    have e2 : (n : ZMod c) * (↑x * ↑U) + ↑y * ↑U + ↑z + ↑((x * y * z)⁻¹)
        = ((n : ZMod c) * ↑x + ↑y + ↑z + ↑((x * y * z)⁻¹)) + h := by
      show (n : ZMod c) * (↑x * (1 + h)) + ↑y * (1 + h) + ↑z + _ = _
      linear_combination (↑x : ZMod c) * n_h + unit_h y
    rw [e2, addChar_add, hh, addChar_half c h2c]; ring
  have reindex : ∀ (F : (ZMod c)ˣ → (ZMod c)ˣ → (ZMod c)ˣ → ℂ),
      ∑ x, ∑ y, ∑ z, F x y z = ∑ x, ∑ y, ∑ z, F (x * U) (y * U) z := by
    intro F
    rw [← Equiv.sum_comp (Equiv.mulRight U)]
    apply Finset.sum_congr rfl
    intro x _
    rw [← Equiv.sum_comp (Equiv.mulRight U)]
    rfl
  have hS : sumFour n c = - sumFour n c := by
    unfold sumFour
    refine (reindex (fun x y z => additiveCharacter c
      ((n : ZMod c) * x.val + y.val + z.val + ((x * y * z)⁻¹).val))).trans ?_
    simp only [key, Finset.sum_neg_distrib]
  linear_combination hS / 2

end OMA.ProverW44.Mo510780

theorem OMA.solution : OMA.R_mo_510780_R1.H1 := OMA.ProverW44.Mo510780.main_H1
