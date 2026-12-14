import OMAReductions.R_OeisA11545_conjecture1_R1_H2_R1
import Mathlib

/-!
A square prefix followed by six nines yields a convergent with denominator
dividing a power of ten. The two parities involve different square roots.
-/

namespace OMA.R_OeisA11545_conjecture1_R1_H2_R1_H1_R1

open Real

private noncomputable def decimalPrefix (s : ℕ) : ℕ := ⌊π * (10 : ℝ) ^ s⌋₊

private noncomputable def root (r : ℕ) : ℝ := √(π * (10 : ℝ) ^ r)

private def fraction (m y : ℕ) : ℚ := Rat.divInt (y : ℤ) ((10 ^ m : ℕ) : ℤ)

private def liftedNumerator (m : ℕ) (a : ℚ) : ℕ := a.num.natAbs * (10 ^ m / a.den)

private def Gap (s y : ℕ) : Prop :=
  (y : ℝ) ^ 2 + 1 - 1 / 1000000 ≤ π * (10 : ℝ) ^ s ∧
    π * (10 : ℝ) ^ s < (y : ℝ) ^ 2 + 1

private theorem prefix_and_six_nines_iff (s y : ℕ) :
    (decimalPrefix s = y ^ 2 ∧ decimalPrefix (s + 6) + 1 = 1000000 * (y ^ 2 + 1)) ↔ Gap s y := by
  have hpos : 1 ≤ 1000000 * (y ^ 2 + 1) := by omega
  have hcast : ((1000000 * (y ^ 2 + 1) - 1 : ℕ) : ℝ) =
      1000000 * ((y : ℝ) ^ 2 + 1) - 1 := by
    rw [Nat.cast_sub hpos]
    push_cast
    ring
  have hscale : π * (10 : ℝ) ^ (s + 6) = 1000000 * (π * (10 : ℝ) ^ s) := by
    rw [pow_add]
    norm_num
    ring
  have h6 : decimalPrefix (s + 6) = 1000000 * (y ^ 2 + 1) - 1 ↔ Gap s y := by
    unfold decimalPrefix Gap
    rw [hscale, Nat.floor_eq_iff (by positivity), hcast]
    constructor
    · intro h
      constructor <;> linarith only [h.1, h.2]
    · intro h
      constructor <;> linarith only [h.1, h.2]
  constructor
  · intro h
    exact h6.mp (by have := h.2; omega)
  · intro h
    refine ⟨?_, by have := h6.mpr h; omega⟩
    unfold decimalPrefix
    apply (Nat.floor_eq_iff (by positivity)).mpr
    push_cast
    exact ⟨by linarith only [h.1], h.2⟩

private theorem scale (m r : ℕ) :
    (root r) ^ 2 * ((10 : ℝ) ^ m) ^ 2 = π * (10 : ℝ) ^ (2 * m + r) := by
  rw [root, Real.sq_sqrt (by positivity), ← pow_mul, Nat.mul_comm m 2, pow_add]
  ring

private theorem root_square_gt_two (r : ℕ) : 2 < (root r) ^ 2 := by
  rw [root, Real.sq_sqrt (by positivity)]
  have hpow : (1 : ℝ) ≤ (10 : ℝ) ^ r := one_le_pow₀ (by norm_num)
  calc
    2 < π := by linarith only [Real.pi_gt_three]
    _ = π * 1 := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hpow Real.pi_pos.le

private theorem fraction_den_dvd (m y : ℕ) : (fraction m y).den ∣ 10 ^ m :=
  Int.natCast_dvd_natCast.mp (Rat.den_dvd (y : ℤ) ((10 ^ m : ℕ) : ℤ))

private theorem fraction_lifts (m y : ℕ) : liftedNumerator m (fraction m y) = y := by
  let a := fraction m y
  obtain ⟨c, hn, hd⟩ := Rat.num_den_mk (q := a)
    (Int.natCast_ne_zero.mpr (pow_ne_zero m (by decide : (10 : ℕ) ≠ 0))) rfl
  have hn' := congrArg Int.natAbs hn
  have hd' := congrArg Int.natAbs hd
  simp only [Int.natAbs_natCast, Int.natAbs_mul] at hn' hd'
  change a.num.natAbs * (10 ^ m / a.den) = y
  rw [hd', Nat.mul_div_cancel _ a.pos, hn', mul_comm]

private theorem gap_from_fraction (m r y : ℕ) :
    π * (10 : ℝ) ^ (2 * m + r) - (y : ℝ) ^ 2 =
      ((10 : ℝ) ^ m) ^ 2 * (π * (10 : ℝ) ^ r - (fraction m y : ℝ) ^ 2) := by
  have hc : (fraction m y : ℝ) = (y : ℝ) / (10 : ℝ) ^ m := by
    simp [fraction, Rat.cast_divInt]
  rw [hc, ← scale, root, Real.sq_sqrt (by positivity)]
  field_simp

private theorem fraction_error {m r y : ℕ} (hg : Gap (2 * m + r) y) :
    0 < root r - (fraction m y : ℝ) ∧
      root r - (fraction m y : ℝ) < 1 / (2 * ((10 : ℝ) ^ m) ^ 2) := by
  let B := (10 : ℝ) ^ m
  let x := (fraction m y : ℝ)
  let a := root r
  have hB : 0 < B := by positivity
  have hb2 : 1 ≤ B ^ 2 := one_le_pow₀ (one_le_pow₀ (by norm_num))
  have hx : 0 ≤ x := by
    dsimp [x]
    simp [fraction, Rat.cast_divInt]
    positivity
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have ha2 : 2 < a ^ 2 := root_square_gt_two r
  have ha1 : 1 < a := by
    by_contra! h
    have hsmall := (sq_le_sq₀ ha (by norm_num : (0 : ℝ) ≤ 1)).2 h
    nlinarith only [ha2, hsmall]
  have hgap : π * (10 : ℝ) ^ (2 * m + r) - (y : ℝ) ^ 2 = B ^ 2 * (a ^ 2 - x ^ 2) := by
    rw [gap_from_fraction]
    simp only [a, x, B, root, Real.sq_sqrt (by positivity : 0 ≤ π * (10 : ℝ) ^ r)]
  have hcpos : 0 < B ^ 2 * (a ^ 2 - x ^ 2) := by rw [← hgap]; linarith only [hg.1]
  have hcupper : B ^ 2 * (a ^ 2 - x ^ 2) < 1 := by rw [← hgap]; linarith only [hg.2]
  have hdiff : 0 < a ^ 2 - x ^ 2 := (mul_pos_iff_of_pos_left (sq_pos_of_pos hB)).mp hcpos
  have hax : x < a := (sq_lt_sq₀ hx ha).mp (by linarith only [hdiff])
  have hdUpper : a ^ 2 - x ^ 2 < 1 := by
    by_contra! h
    have hbound := mul_le_mul_of_nonneg_left h (sq_nonneg B)
    rw [mul_one] at hbound
    exact hcupper.not_ge (hb2.trans hbound)
  have hx1 : 1 ≤ x := by
    by_contra! h
    have hsmall := (sq_lt_sq₀ hx (by norm_num : (0 : ℝ) ≤ 1)).2 h
    nlinarith only [ha2, hdUpper, hsmall]
  refine ⟨sub_pos.mpr hax, (lt_div_iff₀ (by positivity)).mpr ?_⟩
  have hmul := mul_lt_mul_of_pos_left (show 2 < a + x by linarith only [ha1, hx1])
    (mul_pos (sq_pos_of_pos hB) (sub_pos.mpr hax))
  have hleft : B ^ 2 * (a - x) * 2 = (a - x) * (2 * B ^ 2) := by ring
  have hright : B ^ 2 * (a - x) * (a + x) = B ^ 2 * (a ^ 2 - x ^ 2) := by ring
  rw [hleft, hright] at hmul
  exact hmul.trans hcupper

/-- The root of a square followed by six nines is obtained from
a convergent of one of the two square roots of pi. -/
private theorem convergent_candidate {m r y : ℕ} (hg : Gap (2 * m + r) y) :
    ∃ k, let a := (root r).convergent k;
      fraction m y = a ∧ a.den ∣ 10 ^ m ∧ liftedNumerator m a = y := by
  obtain ⟨hpos, herror⟩ := fraction_error hg
  have hd := fraction_den_dvd m y
  have hden : ((fraction m y).den : ℝ) ≤ (10 : ℝ) ^ m := by
    exact_mod_cast Nat.le_of_dvd (show 0 < (10 : ℕ) ^ m by positivity) hd
  have hbound : 2 * ((fraction m y).den : ℝ) ^ 2 ≤ 2 * ((10 : ℝ) ^ m) ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hden 2) (by norm_num)
  have happrox : |root r - (fraction m y : ℝ)| < 1 / (2 * ((fraction m y).den : ℝ) ^ 2) := by
    rw [abs_of_pos hpos]
    exact herror.trans_le (one_div_le_one_div_of_le (by positivity) hbound)
  obtain ⟨k, hk⟩ := Real.exists_rat_eq_convergent happrox
  exact ⟨k, hk, hk ▸ hd, hk ▸ fraction_lifts m y⟩

/-- Even depths only require convergents of the square root of pi whose
reduced denominators divide a power of ten. -/
def H1 : Prop :=
  ∀ m k : ℕ, 20024 ≤ 2 * m →
    let a := (√π).convergent k;
    let y := a.num.natAbs * (10 ^ m / a.den);
    a.den ∣ 10 ^ m → y ^ 2 % 10 ≠ 9 →
    ¬ ((y : ℝ) ^ 2 + 1 - 1 / 1000000 ≤ π * (10 : ℝ) ^ (2 * m) ∧
      π * (10 : ℝ) ^ (2 * m) < (y : ℝ) ^ 2 + 1)

/-- Odd depths give the separate convergent problem for the square root of ten times pi. -/
def H2 : Prop :=
  ∀ m k : ℕ, 20024 ≤ 2 * m + 1 →
    let a := (√(π * 10)).convergent k;
    let y := a.num.natAbs * (10 ^ m / a.den);
    a.den ∣ 10 ^ m → y ^ 2 % 10 ≠ 9 →
    ¬ ((y : ℝ) ^ 2 + 1 - 1 / 1000000 ≤ π * (10 : ℝ) ^ (2 * m + 1) ∧
      π * (10 : ℝ) ^ (2 * m + 1) < (y : ℝ) ^ 2 + 1)

theorem main : H1 → H2 → OMA.R_OeisA11545_conjecture1_R1_H2_R1.H1 := by
  intro he ho s hs
  dsimp only
  intro hlast htail hSquare
  obtain ⟨y, hy⟩ := hSquare
  have hy' : decimalPrefix s = y ^ 2 := by simpa only [decimalPrefix, pow_two] using hy
  change decimalPrefix s % 10 ≠ 9 at hlast
  change decimalPrefix (s + 6) + 1 = 1000000 * (decimalPrefix s + 1) at htail
  rw [hy'] at hlast htail
  have hg := (prefix_and_six_nines_iff s y).mp ⟨hy', htail⟩
  let m := s / 2
  have hr : s % 2 = 0 ∨ s % 2 = 1 := by omega
  rcases hr with hr | hr
  · have hdepth : s = 2 * m := by dsimp [m]; omega
    have hg0 : Gap (2 * m + 0) y := by rwa [Nat.add_zero, ← hdepth]
    obtain ⟨k, _, hd, hl⟩ := convergent_candidate hg0
    simp only [root, pow_zero, mul_one, liftedNumerator] at hd hl
    exact he m k (hdepth ▸ hs) hd (by rwa [hl])
      (by simpa only [hl, Gap, Nat.add_zero] using hg0)
  · have hdepth : s = 2 * m + 1 := by dsimp [m]; omega
    have hg1 : Gap (2 * m + 1) y := by rwa [← hdepth]
    obtain ⟨k, _, hd, hl⟩ := convergent_candidate hg1
    simp only [root, pow_one, liftedNumerator] at hd hl
    exact ho m k (hdepth ▸ hs) hd (by rwa [hl])
      (by simpa only [hl, Gap] using hg1)

end OMA.R_OeisA11545_conjecture1_R1_H2_R1_H1_R1
