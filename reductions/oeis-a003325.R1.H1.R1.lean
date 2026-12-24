import OMAReductions.R_oeis_a003325_R1
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
A discrete circle-method reduction for the cube sum three.

At scale j take a symmetric box of radius B = 2^(16j) and a Fourier grid
of size M = 8 B³ + 1. Character orthogonality counts the integer solutions
in the box exactly. Frequencies within 2^j grid points of zero already
contribute at least Mj/4096 for j ≥ 1. The estimate follows by comparing a
cubic cosine sum with its integral and summing a reciprocal lower bound.

The major arcs consist of those frequencies k for which qk modulo M is
within 2^j of zero for some 1 ≤ q ≤ j+1. H1 asks that their combined
contribution retain a positive fraction of the central contribution.
H2 is a signed lower bound along a subsequence for the remaining frequencies.
The weights below are unnormalized, so the full sum is M times the count.
-/

namespace OMA.R_oeis_a003325_R1_H1_R1

section

open Set MeasureTheory intervalIntegral Real

theorem cubic_cosine_integral_lower (R : ℝ) (hR : 1 ≤ R) :
    11 / 42 ≤ ∫ t in 0..R, cos (t ^ 3) := by
  have hcos : Continuous (fun t : ℝ => cos (t ^ 3)) := by fun_prop
  have hpoly : Continuous (fun t : ℝ => 1 - t ^ 6 / 2) := by fun_prop
  have hfirst : 13 / 14 ≤ ∫ t in 0..1, cos (t ^ 3) := by
    calc
      13 / 14 = ∫ t in (0 : ℝ)..1, (1 - t ^ 6 / 2) := by
        rw [intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop) (by apply Continuous.intervalIntegrable; fun_prop), intervalIntegral.integral_div, integral_pow]
        norm_num
      _ ≤ _ := by
        apply integral_mono_on (by norm_num) (hpoly.intervalIntegrable _ _) (hcos.intervalIntegrable _ _)
        intro t _
        convert! one_sub_sq_div_two_le_cos (x := t ^ 3) using 1
        ring
  let F (t : ℝ) := (sin (t ^ 3) + 1) / (3 * t ^ 2)
  let G (t : ℝ) := cos (t ^ 3) - 2 * (sin (t ^ 3) + 1) / (3 * t ^ 3)
  have hpos (t : ℝ) (ht : t ∈ uIcc 1 R) : 0 < t :=
    zero_lt_one.trans_le ((uIcc_of_le hR ▸ ht).1)
  have hder (t : ℝ) (ht : t ∈ uIcc 1 R) : HasDerivAt F (G t) t := by
    have h0 : t ≠ 0 := (hpos t ht).ne'
    have hnum := ((hasDerivAt_pow 3 t).sin).add_const 1
    have hden := (hasDerivAt_pow 2 t).const_mul 3
    convert! hnum.div hden (by dsimp; positivity) using 1
    dsimp [F, G]
    field_simp
  have hG : ContinuousOn G (uIcc 1 R) := by
    dsimp [G]
    fun_prop (disch := intro t ht; have := hpos t ht; positivity)
  have hGi := hG.intervalIntegrable (μ := volume)
  have htail : F R - F 1 ≤ ∫ t in 1..R, cos (t ^ 3) := by
    rw [← integral_eq_sub_of_hasDerivAt hder hGi]
    apply integral_mono_on hR hGi (hcos.intervalIntegrable _ _)
    intro t ht
    dsimp [G]
    have hsin := neg_one_le_sin (t ^ 3)
    have ht' : 0 < t := zero_lt_one.trans_le ht.1
    have hnum : 0 ≤ sin (t ^ 3) + 1 := by linarith
    exact sub_le_self _ (by positivity)
  have hlast : 0 ≤ F R := by
    have hsin := neg_one_le_sin (R ^ 3)
    have hnum : 0 ≤ sin (R ^ 3) + 1 := by linarith
    dsimp [F]
    positivity
  have hstart : F 1 ≤ 2 / 3 := by
    dsimp [F]
    norm_num
    linarith [sin_le_one 1]
  rw [← integral_add_adjacent_intervals (hcos.intervalIntegrable 0 1) (hcos.intervalIntegrable 1 R)]
  linarith


theorem cubic_riemann_upper (a : ℝ) (ha : 0 ≤ a) (B : ℕ) :
    (∫ t in (0 : ℝ)..B, cos (a * t ^ 3)) ≤
      (∑ n ∈ Finset.range B, cos (a * ((n : ℝ) + 1) ^ 3)) + a * B ^ 3 := by
  have hcos : Continuous (fun t : ℝ => cos (a * t ^ 3)) := by fun_prop
  induction B with
  | zero => simp
  | succ n ih =>
    let K := cos (a * ((n : ℝ) + 1) ^ 3) + a * (((n : ℝ) + 1) ^ 3 - (n : ℝ) ^ 3)
    have hcell : (∫ t in (n : ℝ)..(n + 1 : ℝ), cos (a * t ^ 3)) ≤ K := by
      calc
        _ ≤ ∫ _ in (n : ℝ)..(n + 1 : ℝ), K := by
          apply integral_mono_on (by linarith) (hcos.intervalIntegrable _ _) intervalIntegrable_const
          intro t ht
          have hlo : (n : ℝ) ^ 3 ≤ t ^ 3 := (show Odd (3 : ℕ) by decide).pow_le_pow.mpr ht.1
          have hhi : t ^ 3 ≤ ((n : ℝ) + 1) ^ 3 := (show Odd (3 : ℕ) by decide).pow_le_pow.mpr ht.2
          have h := le_trans (le_abs_self _) (abs_cos_sub_cos_le (a * t ^ 3) (a * ((n : ℝ) + 1) ^ 3))
          rw [abs_of_nonpos (sub_nonpos.mpr (mul_le_mul_of_nonneg_left hhi ha))] at h
          dsimp [K]
          nlinarith [mul_nonneg ha (sub_nonneg.mpr hlo)]
        _ = K := by simp
    rw [Finset.sum_range_succ, Nat.cast_succ,
      ← integral_add_adjacent_intervals (hcos.intervalIntegrable 0 n) (hcos.intervalIntegrable n (n + 1))]
    dsimp [K] at hcell
    linarith

/-- A lower bound for the real half of a cubic Weyl sum with small positive frequency.
Here `s` is the real cube root of the angular frequency. -/
theorem cubic_sum_lower (s : ℝ) (hs : 0 < s) (B : ℕ) (hR : 1 ≤ s * B) :
    11 / (42 * s) - s ^ 3 * B ^ 3 ≤
      ∑ n ∈ Finset.range B, cos (s ^ 3 * ((n : ℝ) + 1) ^ 3) := by
  have hl := cubic_cosine_integral_lower (s * B) hR
  have hscale := intervalIntegral.mul_integral_comp_mul_left
    (f := fun t : ℝ => cos (t ^ 3)) (a := 0) (b := (B : ℝ)) s
  simp only [mul_zero, mul_pow] at hscale
  rw [← hscale] at hl
  have hi := cubic_riemann_upper (s ^ 3) (by positivity) B
  have hb : (11 / 42) / s ≤ ∫ t in (0 : ℝ)..B, cos (s ^ 3 * t ^ 3) :=
    (div_le_iff₀ hs).mpr (by linarith)
  rw [div_div] at hb
  linarith


theorem central_mode_size (j k : ℕ) (hj : 1 ≤ j) (hk : k ≤ 2 ^ j) :
    16 * k ^ 2 ≤ 2 ^ (16 * j) := by
  calc
    _ ≤ 16 * (2 ^ j) ^ 2 := by gcongr
    _ = 2 ^ (4 + j * 2) := by rw [pow_add, pow_mul]; norm_num
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

theorem real_central_mode_lower (B k : ℕ) (hk : 2 ≤ k) (hsize : 16 * k ^ 2 ≤ B) :
    let M : ℝ := 8 * (B : ℝ) ^ 3 + 1
    M / (1024 * k) ≤
      (1 + 2 * ∑ n ∈ Finset.range B, cos ((2 * π * k / M) * ((n : ℝ) + 1) ^ 3)) ^ 3 *
        cos (6 * π * k / M) := by
  let b : ℝ := B
  let K : ℝ := k
  let M := 8 * b ^ 3 + 1
  let a := 2 * π * K / M
  let s := a ^ ((3 : ℝ)⁻¹)
  let W := 1 + 2 * ∑ n ∈ Finset.range B, cos (s ^ 3 * ((n : ℝ) + 1) ^ 3)
  have hk2 : 2 ≤ K := by dsimp [K]; exact_mod_cast hk
  have hbK : 16 * K ^ 2 ≤ b := by dsimp [K, b]; exact_mod_cast hsize
  have hK : 0 < K := by linarith
  have hb1 : 1 ≤ b := by nlinarith [sq_nonneg (K - 2)]
  have hb : 0 < b := by linarith
  have hb3 : (1 : ℝ) ≤ b ^ 3 := one_le_pow₀ hb1
  have hble : b ≤ b ^ 3 := le_self_pow₀ hb1 (by decide)
  have hKle : K ≤ K ^ 3 := le_self_pow₀ (by linarith) (by decide)
  have hM : 0 < M := by dsimp [M]; positivity
  have ha : 0 < a := by dsimp [a]; positivity
  have hs : 0 < s := Real.rpow_pos_of_pos ha _
  have hs3 : s ^ 3 = a := Real.rpow_inv_natCast_pow (n := 3) ha.le (by decide)
  have hpiK : 12 ≤ 2 * π * K := by
    nlinarith [mul_le_mul_of_nonneg_right pi_gt_three.le hK.le]
  have hpiU : 2 * π * K ≤ 8 * K := by
    nlinarith [mul_le_mul_of_nonneg_right pi_lt_four.le hK.le]
  have hR3 : (s * b) ^ 3 = 2 * π * K * b ^ 3 / M := by rw [mul_pow, hs3]; dsimp [a]; ring
  have hOdd : Odd (3 : ℕ) := by decide
  have hR : 1 ≤ s * b := by
    apply hOdd.pow_le_pow.mp
    rw [hR3, one_pow, le_div_iff₀ hM]
    dsimp [M]
    nlinarith only [mul_le_mul_of_nonneg_right hpiK (show 0 ≤ b ^ 3 by positivity), hb3]
  have hRK : (s * b) ^ 3 ≤ K := by
    rw [hR3, div_le_iff₀ hM]
    dsimp [M]
    nlinarith only [mul_le_mul_of_nonneg_right hpiU (show 0 ≤ b ^ 3 by positivity), hK]
  have hsbK : s * b ≤ K := hOdd.pow_le_pow.mp (hRK.trans hKle)
  have herr : s ^ 3 * b ^ 3 * s ≤ 1/16 := by
    apply (mul_le_mul_iff_left₀ hb).mp
    nlinarith only [mul_le_mul hRK hsbK (show 0 ≤ s * b by positivity) hK.le, hbK]
  have hWL : 1 / (4 * s) ≤ W := by
    apply (div_le_iff₀ (by positivity : 0 < 4 * s)).mpr
    have hi := mul_le_mul_of_nonneg_right (cubic_sum_lower s hs B hR) hs.le
    change (11 / (42 * s) - s ^ 3 * b ^ 3) * s ≤ _ at hi
    have heq : 11 / (42 * s) * s = 11 / 42 := by field_simp
    dsimp [W]
    nlinarith only [hi, heq, herr, hs]
  have hangle : 6 * π * K / M ≤ 1 := by
    rw [div_le_one hM]
    dsimp [M]
    nlinarith only [hpiU, hbK, hble, sq_nonneg (K - 1), hk2]
  have hangle0 : 0 ≤ 6 * π * K / M := by positivity
  have hC : 1 / 2 ≤ cos (6 * π * K / M) := by
    nlinarith only [one_sub_sq_div_two_le_cos (x := 6 * π * K / M),
      mul_le_mul hangle hangle hangle0 zero_le_one]
  change M / (1024 * K) ≤ _
  calc
    _ ≤ M / (256 * π * K) := by
      gcongr
      linarith only [pi_lt_four]
    _ = (1 / (4 * s)) ^ 3 * (1 / 2) := by
      rw [div_pow, mul_pow, hs3]
      dsimp [a]
      field_simp
      ring
    _ ≤ W ^ 3 * cos (6 * π * K / M) :=
      mul_le_mul (hOdd.pow_le_pow.mpr hWL) hC (by norm_num) (pow_nonneg ((by positivity : 0 ≤ 1 / (4 * s)).trans hWL) 3)
    _ = _ := by simp only [W, hs3]; rfl


theorem real_central_small_nonneg (B k : ℕ) (hk : k ≤ 1) (hB : 2 ≤ B) :
    let M : ℝ := 8 * (B : ℝ) ^ 3 + 1
    0 ≤ (1 + 2 * ∑ n ∈ Finset.range B, cos ((2 * π * k / M) * ((n : ℝ) + 1) ^ 3)) ^ 3 *
      cos (6 * π * k / M) := by
  dsimp only
  let M : ℝ := 8 * (B : ℝ) ^ 3 + 1
  have hM : 0 < M := by dsimp [M]; positivity
  have hk' : (k : ℝ) ≤ 1 := by exact_mod_cast hk
  have hB' : (2 : ℝ) ≤ B := by exact_mod_cast hB
  have hB3 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hB' 3
  have hpiK : 2 * π * k ≤ 8 := by
    nlinarith only [mul_le_mul_of_nonneg_left hk' pi_pos.le, pi_lt_four]
  have hcos (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) : 0 ≤ cos t := by
    nlinarith only [one_sub_sq_div_two_le_cos (x := t), mul_le_mul ht' ht' ht zero_le_one]
  have hlast : 0 ≤ cos (6 * π * k / M) := by
    apply hcos _ (by positivity)
    rw [div_le_one hM]
    dsimp [M]
    nlinarith only [hpiK, hB3]
  apply mul_nonneg _ hlast
  apply pow_nonneg
  apply add_nonneg zero_le_one
  apply mul_nonneg (by norm_num)
  apply Finset.sum_nonneg
  intro n hn
  have hn' : (n : ℝ) + 1 ≤ B := by exact_mod_cast Finset.mem_range.mp hn
  have hpow := pow_le_pow_left₀ (by positivity : 0 ≤ (n : ℝ) + 1) hn' 3
  apply hcos _ (by positivity)
  rw [div_mul_eq_mul_div, div_le_one hM]
  dsimp [M]
  nlinarith only [mul_le_mul_of_nonneg_right hpiK (show 0 ≤ ((n : ℝ) + 1) ^ 3 by positivity), hpow]

end

section

open Finset Real

private theorem symm_box_sum (B : ℕ) (f : ℤ → ℂ) :
    ∑ x ∈ Icc (-(B : ℤ)) (B : ℤ), f x =
      f 0 + ∑ n ∈ range B, (f (-((n : ℤ) + 1)) + f ((n : ℤ) + 1)) := by
  induction B with
  | zero => simp
  | succ n ih =>
    have hbox : Icc (-(↑(n+1) : ℤ)) (↑(n+1) : ℤ) =
        insert (-((n : ℤ)+1)) (insert ((n : ℤ)+1) (Icc (-(n : ℤ)) (n : ℤ))) := by
      ext x
      simp only [mem_Icc, mem_insert, Nat.cast_add, Nat.cast_one]
      omega
    rw [hbox, sum_insert (by simp; omega), sum_insert (by simp), ih, sum_range_succ]
    ring

private theorem char_mul_int (M : ℕ) [NeZero M] (k x : ℤ) :
    ZMod.stdAddChar ((k : ZMod M) * (x : ZMod M)) =
      (cos (2 * π * k / M * x) : ℂ) + (sin (2 * π * k / M * x) : ℂ) * Complex.I := by
  rw [← Int.cast_mul, ZMod.stdAddChar_coe]
  rw [show 2 * (π : ℂ) * Complex.I * (↑(k*x) : ℂ) / M =
      ((2 * π * k / M * x : ℝ) : ℂ) * Complex.I by push_cast; ring]
  rw [Complex.exp_mul_I]
  norm_cast

theorem symmetric_weyl_sum (M B : ℕ) [NeZero M] (k : ℤ) :
    (∑ x ∈ Icc (-(B : ℤ)) (B : ℤ), ZMod.stdAddChar ((k : ZMod M) * (x : ZMod M)^3)) =
      ((1 + 2 * ∑ n ∈ range B, cos ((2 * π * k / M) * ((n : ℝ)+1)^3)) : ℝ) := by
  rw [symm_box_sum]
  simp only [Int.cast_zero, zero_pow (by decide : 3 ≠ 0), mul_zero, AddChar.map_zero_eq_one,
    Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_sum]
  rw [Finset.mul_sum]
  congr 1
  apply sum_congr rfl
  intro n _
  simp only [← Int.cast_pow, char_mul_int]
  have hn (x : ℝ) : (-x)^3 = -(x^3) := by ring
  simp only [Int.cast_pow, Int.cast_neg, Int.cast_add, Int.cast_one, Int.cast_natCast, hn, mul_neg, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]
  ring

theorem weyl_weight_cos_int (M B : ℕ) [NeZero M] (k : ℤ) :
    (((∑ x ∈ Icc (-(B : ℤ)) (B : ℤ), ZMod.stdAddChar ((k : ZMod M) * (x : ZMod M)^3))^3 *
      ZMod.stdAddChar ((k : ZMod M) * (-3))).re) =
      (1+2*∑ n ∈ range B, cos ((2*π*k/M)*((n : ℝ)+1)^3))^3 * cos (6*π*k/M) := by
  rw [symmetric_weyl_sum]
  have harg : (2*π*(k:ℝ)/M*(-3)) = -(6*π*k/M) := by ring
  have hneg : (-3 : ZMod M) = ((-3 : ℤ) : ZMod M) := by norm_num
  rw [hneg, char_mul_int]
  simp only [Int.cast_neg, Int.cast_ofNat]
  rw [harg, Real.cos_neg]
  rw [← Complex.ofReal_pow, Complex.re_ofReal_mul]
  simp only [Complex.add_re, Complex.mul_I_re, Complex.ofReal_re, Complex.ofReal_im, neg_zero, add_zero]

theorem weyl_weight_cos (M B : ℕ) [NeZero M] (k : ZMod M) :
    (((∑ x ∈ Icc (-(B : ℤ)) (B : ℤ), ZMod.stdAddChar (k * (x : ZMod M)^3))^3 *
      ZMod.stdAddChar (k * (-3))).re) =
      (1+2*∑ n ∈ range B, cos ((2*π*(k.val:ℝ)/M)*((n : ℝ)+1)^3))^3 * cos (6*π*k.val/M) := by
  simpa using weyl_weight_cos_int M B (k.val : ℤ)

theorem weyl_weight_neg (M B : ℕ) [NeZero M] (k : ZMod M) :
    (((∑ x ∈ Icc (-(B : ℤ)) (B : ℤ), ZMod.stdAddChar ((-k) * (x : ZMod M)^3))^3 *
      ZMod.stdAddChar ((-k) * (-3))).re) =
    (((∑ x ∈ Icc (-(B : ℤ)) (B : ℤ), ZMod.stdAddChar (k * (x : ZMod M)^3))^3 *
      ZMod.stdAddChar (k * (-3))).re) := by
  have h := weyl_weight_cos_int M B (-(k.val : ℤ))
  simp only [Int.cast_neg, Int.cast_natCast, ZMod.natCast_zmod_val, mul_neg, neg_div,
    neg_mul, Real.cos_neg] at h
  simpa only [mul_neg, neg_mul] using h.trans (weyl_weight_cos M B k).symm

end

section

open Finset

private theorem inv_sum_Ioc_two_pow (j : ℕ) :
    (j : ℝ) / 2 ≤ ∑ k ∈ Ioc 1 (2 ^ j : ℕ), (k : ℝ)⁻¹ := by
  induction j with
  | zero => simp
  | succ j ih =>
    have ha : 1 ≤ (2 : ℕ) ^ j := Nat.one_le_pow _ _ (by decide)
    have hb : (2 : ℕ) ^ j ≤ 2 ^ (j + 1) := by rw [pow_succ]; omega
    have hblock : (1 / 2 : ℝ) ≤ ∑ k ∈ Ioc (2 ^ j) (2 ^ (j + 1) : ℕ), (k : ℝ)⁻¹ := by
      calc
        (1 / 2 : ℝ) = ∑ _k ∈ Ioc (2 ^ j) (2 ^ (j + 1) : ℕ), ((2 ^ (j + 1) : ℕ) : ℝ)⁻¹ := by
          rw [sum_const, Nat.card_Ioc, pow_succ, show (2 : ℕ)^j * 2 - 2^j = 2^j by omega]
          rw [nsmul_eq_mul]
          push_cast
          field_simp
        _ ≤ _ := sum_le_sum (fun k hk => by
          have h := mem_Ioc.mp hk
          apply inv_anti₀ (by exact_mod_cast Nat.zero_lt_of_lt h.1)
          exact_mod_cast h.2)
    rw [← sum_Ioc_consecutive _ ha hb]
    push_cast
    linarith

theorem central_sum_lower (j M : ℕ) [NeZero M] (hLM : 2 ^ j < M)
    (D : ℝ) (hD : 0 < D) (f : ZMod M → ℝ)
    (hsymm : ∀ k, f (-k) = f k)
    (hsmall : ∀ k : ZMod M, k.val ≤ 1 → 0 ≤ f k)
    (hpos : ∀ k : ZMod M, 2 ≤ k.val → k.val ≤ 2 ^ j → (M : ℝ) / (D * k.val) ≤ f k) :
    (M : ℝ) * ((1 / (4 * D)) * j) ≤
      ∑ k ∈ univ.filter (fun k : ZMod M => min k.val (M - k.val) ≤ 2 ^ j), f k := by
  classical
  let central := univ.filter (fun k : ZMod M => min k.val (M - k.val) ≤ 2 ^ j)
  let K := Ioc 1 (2^j : ℕ)
  let P := K.image (fun n : ℕ => (n : ZMod M))
  have val_eq (n : ℕ) (hn : n ∈ K) : (n : ZMod M).val = n :=
    ZMod.val_natCast_of_lt ((mem_Ioc.mp hn).2.trans_lt hLM)
  have hp_sub : P ⊆ central := by
    intro k hk
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hk
    exact mem_filter.mpr ⟨mem_univ _, (min_le_left _ _).trans (by rw [val_eq n hn]; exact (mem_Ioc.mp hn).2)⟩
  have hnonneg (k : ZMod M) (hk : k.val ≤ 2^j) : 0 ≤ f k := by
    by_cases h1 : k.val ≤ 1
    · exact hsmall k h1
    · exact (by positivity : (0 : ℝ) ≤ M / (D * k.val)).trans (hpos k (by omega) hk)
  have hnonnegCentral (k : ZMod M) (hk : k ∈ central) : 0 ≤ f k := by
    rcases min_le_iff.mp ((mem_filter.mp hk).2) with hk | hk
    · exact hnonneg k hk
    · by_cases hk0 : k = 0
      · exact hsmall k (by simp [hk0])
      · have : NeZero k := ⟨hk0⟩
        rw [← hsymm k]
        exact hnonneg (-k) (by rwa [ZMod.val_neg_of_ne_zero])
  have hinj : Set.InjOn (fun n : ℕ => (n : ZMod M)) K := by
    intro m hm n hn heq
    simpa only [val_eq _ hm, val_eq _ hn] using congrArg ZMod.val heq
  calc
    (M : ℝ) * ((1 / (4 * D)) * j) ≤ (M / D : ℝ) * ((j : ℝ) / 2) := by
      have hMD : (0 : ℝ) ≤ (M : ℝ) / D := by positivity
      have hj : (0 : ℝ) ≤ j := by positivity
      rw [show (M : ℝ) * ((1 / (4 * D)) * j) = ((M : ℝ)/D) * ((j : ℝ)/4) by ring]
      exact mul_le_mul_of_nonneg_left (by linarith) hMD
    _ ≤ (M / D : ℝ) * ∑ k ∈ K, (k : ℝ)⁻¹ :=
      mul_le_mul_of_nonneg_left (inv_sum_Ioc_two_pow j) (by positivity)
    _ ≤ ∑ k ∈ P, f k := by
      dsimp only [P]
      rw [sum_image hinj, mul_sum]
      apply sum_le_sum
      intro k hk
      have h := hpos (k : ZMod M) (by rw [val_eq k hk]; exact (mem_Ioc.mp hk).1) (by rw [val_eq k hk]; exact (mem_Ioc.mp hk).2)
      rw [val_eq k hk] at h
      simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using h
    _ ≤ ∑ k ∈ central, f k := sum_le_sum_of_subset_of_nonneg hp_sub (fun k hk _ => hnonnegCentral k hk)

end

open Finset

theorem central_lower_at (j : ℕ) (hj : 1 ≤ j) :
    let B : ℕ := 2 ^ (16 * j)
    let M : ℕ := 8 * B ^ 3 + 1
    let T := Finset.Icc (-(B : ℤ)) (B : ℤ)
    let central := Finset.univ.filter (fun k : ZMod M => min k.val (M - k.val) ≤ 2 ^ j)
    let weight := fun k : ZMod M =>
      ((∑ x ∈ T, ZMod.stdAddChar (k * (x : ZMod M) ^ 3)) ^ 3 * ZMod.stdAddChar (k * (-3))).re
    (M : ℝ) * ((1 / 4096 : ℝ) * j) ≤ ∑ k ∈ central, weight k := by
  intro B M T central weight
  have hexp : j ≤ 16 * j := by omega
  have hLM : 2 ^ j < M := by
    have h1 : 2 ^ j ≤ B := Nat.pow_le_pow_right (by decide) hexp
    have h2 : B ≤ B ^ 3 := Nat.le_self_pow (by decide) B
    dsimp [M]
    omega
  have hb : 2 ≤ B := by
    change 2 ≤ 2 ^ (16 * j)
    simpa only [pow_one] using (Nat.pow_le_pow_right (by decide : 0 < 2)
      (show 1 ≤ 16 * j by omega))
  have hM : (M : ℝ) = 8 * (B : ℝ) ^ 3 + 1 := by dsimp [M]; push_cast; rfl
  have hsmall (k : ZMod M) (hk : k.val ≤ 1) : 0 ≤ weight k := by
    dsimp only [weight, T]
    rw [weyl_weight_cos, hM]
    exact real_central_small_nonneg B k.val hk hb
  have hpos (k : ZMod M) (hk : 2 ≤ k.val) (hkj : k.val ≤ 2 ^ j) :
      (M : ℝ) / (1024 * k.val) ≤ weight k := by
    dsimp only [weight, T]
    rw [weyl_weight_cos, hM]
    exact real_central_mode_lower B k.val hk (central_mode_size j k.val hj hkj)
  convert central_sum_lower j M hLM 1024 (by norm_num) weight (weyl_weight_neg M B) hsmall hpos using 1
  norm_num


private theorem fourier_count (M : ℕ) [NeZero M] (T : Finset ℤ) :
    (∑ k : ZMod M, (∑ x ∈ T, ZMod.stdAddChar (k * (x : ZMod M) ^ 3)) ^ 3 *
      ZMod.stdAddChar (k * (-3))) =
    (M : ℂ) * (((T ×ˢ (T ×ˢ T)).filter (fun p =>
      (p.1 : ZMod M) ^ 3 + (p.2.1 : ZMod M) ^ 3 + (p.2.2 : ZMod M) ^ 3 = 3)).card : ℂ) := by
  let P := T ×ˢ (T ×ˢ T)
  let f (p : ℤ × ℤ × ℤ) : ZMod M :=
    (p.1 : ZMod M) ^ 3 + (p.2.1 : ZMod M) ^ 3 + (p.2.2 : ZMod M) ^ 3
  have expand (k : ZMod M) :
      (∑ x ∈ T, ZMod.stdAddChar (k * (x : ZMod M) ^ 3)) ^ 3 * ZMod.stdAddChar (k * (-3)) =
      ∑ p ∈ P, ZMod.stdAddChar (k * (f p - 3)) := by
    rw [pow_three]
    simp only [P, f, sum_product, sum_mul, mul_sum, ← AddChar.map_add_eq_mul]
    apply sum_congr rfl
    intro x hx
    apply sum_congr rfl
    intro y hy
    apply sum_congr rfl
    intro z hz
    congr 1
    ring
  calc
    _ = ∑ k : ZMod M, ∑ p ∈ P, ZMod.stdAddChar (k * (f p - 3)) :=
      sum_congr rfl (fun k _ => expand k)
    _ = ∑ p ∈ P, ∑ k : ZMod M, ZMod.stdAddChar (k * (f p - 3)) := sum_comm
    _ = ∑ p ∈ P, if f p = 3 then (M : ℂ) else 0 := by
      simp only [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar M), ZMod.card, sub_eq_zero, Nat.cast_ite, Nat.cast_zero]
    _ = _ := by
      rw [← sum_filter]
      simp [P, f, mul_comm]

private theorem bounded_congruence_counts
    (h : {p : ℤ × ℤ × ℤ | p.1 ^ 3 + p.2.1 ^ 3 + p.2.2 ^ 3 = 3}.Finite) :
    ∃ C : ℕ, ∀ B M : ℕ, 3 * B ^ 3 + 3 < M →
      let T := Finset.Icc (-(B : ℤ)) (B : ℤ)
      ((T ×ˢ (T ×ˢ T)).filter (fun p =>
        (p.1 : ZMod M) ^ 3 + (p.2.1 : ZMod M) ^ 3 + (p.2.2 : ZMod M) ^ 3 = 3)).card ≤ C := by
  classical
  refine ⟨h.toFinset.card, ?_⟩
  intro B M hM
  apply Finset.card_le_card
  intro ⟨x, y, z⟩ hxyz
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hxyz
  obtain ⟨⟨hx, hy, hz⟩, hmod⟩ := hxyz
  have hbound (t : ℤ) (ht : -(B : ℤ) ≤ t ∧ t ≤ (B : ℤ)) :
      -(B : ℤ) ^ 3 ≤ t ^ 3 ∧ t ^ 3 ≤ (B : ℤ) ^ 3 := by
    have hodd : Odd (3 : ℕ) := by decide
    exact ⟨by simpa only [hodd.neg_pow] using hodd.pow_le_pow.mpr ht.1, hodd.pow_le_pow.mpr ht.2⟩
  have h₁ := hbound x hx
  have h₂ := hbound y hy
  have h₃ := hbound z hz
  have hM' : 3 * (B : ℤ) ^ 3 + 3 < (M : ℤ) := by exact_mod_cast hM
  have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub 3 (x ^ 3 + y ^ 3 + z ^ 3) M).mp
    (by push_cast; exact hmod.symm)
  have hsmall : (x ^ 3 + y ^ 3 + z ^ 3 - 3).natAbs < (M : ℤ).natAbs := by
    rw [← Nat.cast_lt (α := ℤ), Int.natCast_natAbs, Int.natCast_natAbs, abs_of_nonneg (by positivity : (0 : ℤ) ≤ M), abs_lt]
    omega
  have heq := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd hsmall
  apply h.mem_toFinset.mpr
  change x ^ 3 + y ^ 3 + z ^ 3 = 3
  omega

/-- The major arcs retain a fixed positive fraction of the mass at frequency zero
and its neighboring grid points. -/
def H1 : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∃ J : ℕ, ∀ j ≥ J,
    let B : ℕ := 2 ^ (16 * j)
    let M : ℕ := 8 * B ^ 3 + 1
    let T := Finset.Icc (-(B : ℤ)) (B : ℤ)
    let central := Finset.univ.filter (fun k : ZMod M => min k.val (M - k.val) ≤ 2 ^ j)
    let arcs := Finset.univ.filter (fun k : ZMod M =>
      ((Finset.Icc 1 (j + 1)).filter (fun q : ℕ =>
        let a := (q : ZMod M) * k
        min a.val (M - a.val) ≤ 2 ^ j)).Nonempty)
    let weight := fun k : ZMod M =>
      ((∑ x ∈ T, ZMod.stdAddChar (k * (x : ZMod M) ^ 3)) ^ 3 * ZMod.stdAddChar (k * (-3))).re
    δ * (∑ k ∈ central, weight k) ≤ ∑ k ∈ arcs, weight k

/-- For any positive tolerance there are arbitrarily large scales where the
minor arcs contribute at least minus that tolerance times Mj. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ J : ℕ, ∃ j ≥ J,
    let B : ℕ := 2 ^ (16 * j)
    let M : ℕ := 8 * B ^ 3 + 1
    let T := Finset.Icc (-(B : ℤ)) (B : ℤ)
    let arcs := Finset.univ.filter (fun k : ZMod M =>
      ((Finset.Icc 1 (j + 1)).filter (fun q : ℕ =>
        let a := (q : ZMod M) * k
        min a.val (M - a.val) ≤ 2 ^ j)).Nonempty)
    let weight := fun k : ZMod M =>
      ((∑ x ∈ T, ZMod.stdAddChar (k * (x : ZMod M) ^ 3)) ^ 3 * ZMod.stdAddChar (k * (-3))).re
    (M : ℝ) * (-(ε * j)) ≤ ∑ k ∈ arcsᶜ, weight k

theorem main : H1 → H2 → OMA.R_oeis_a003325_R1.H1 := by
  classical
  intro h1 h2 finite
  obtain ⟨C, hC⟩ := bounded_congruence_counts finite
  obtain ⟨δ, hδ, J, major_estimate⟩ := h1
  let c : ℝ := δ / 4096
  have hc : 0 < c := by dsimp [c]; positivity
  have hc2 : 0 < c / 2 := by linarith
  obtain ⟨K, hK⟩ := exists_nat_gt ((C : ℝ) / (c / 2))
  obtain ⟨j, hj, minor⟩ := h2 (c / 2) hc2 (max (max 1 J) K)
  have hJ : J ≤ j := ((le_max_right 1 J).trans (le_max_left _ _)).trans hj
  have hj1 : 1 ≤ j := ((le_max_left 1 J).trans (le_max_left _ _)).trans hj
  have hk : (K : ℝ) ≤ j := by exact_mod_cast (le_max_right (max 1 J) K).trans hj
  have hlarge : (C : ℝ) < c / 2 * j := by
    have h := (div_lt_iff₀ hc2).mp (hK.trans_le hk)
    linarith
  let B : ℕ := 2 ^ (16 * j)
  let M : ℕ := 8 * B ^ 3 + 1
  let T := Finset.Icc (-(B : ℤ)) (B : ℤ)
  let central := Finset.univ.filter (fun k : ZMod M => min k.val (M - k.val) ≤ 2 ^ j)
  let arcs := Finset.univ.filter (fun k : ZMod M =>
    ((Finset.Icc 1 (j + 1)).filter (fun q : ℕ =>
      let a := (q : ZMod M) * k
      min a.val (M - a.val) ≤ 2 ^ j)).Nonempty)
  let weight := fun k : ZMod M =>
    ((∑ x ∈ T, ZMod.stdAddChar (k * (x : ZMod M) ^ 3)) ^ 3 * ZMod.stdAddChar (k * (-3))).re
  have hcenter : (M : ℝ) * ((1/4096 : ℝ) * j) ≤ ∑ k ∈ central, weight k :=
    central_lower_at j hj1
  have hmajor : (M : ℝ) * (c * j) ≤ ∑ k ∈ arcs, weight k := by
    calc
      _ = δ * ((M : ℝ) * ((1/4096 : ℝ) * j)) := by dsimp [c]; ring
      _ ≤ δ * (∑ k ∈ central, weight k) := mul_le_mul_of_nonneg_left hcenter hδ.le
      _ ≤ _ := major_estimate j hJ
  have hminor : (M : ℝ) * (-(c / 2 * j)) ≤ ∑ k ∈ arcsᶜ, weight k := minor
  have htotal := add_le_add hmajor hminor
  rw [Finset.sum_add_sum_compl] at htotal
  let N := ((T ×ˢ (T ×ˢ T)).filter (fun p =>
    (p.1 : ZMod M) ^ 3 + (p.2.1 : ZMod M) ^ 3 + (p.2.2 : ZMod M) ^ 3 = 3)).card
  have hcount : (∑ k, weight k) = (M : ℝ) * (N : ℝ) := by
    simpa [weight, N, Complex.re_sum] using congrArg Complex.re (fourier_count M T)
  rw [hcount] at htotal
  have hB : 0 < B ^ 3 := by dsimp [B]; positivity
  have hMC : 3 * B ^ 3 + 3 < M := by dsimp [M]; omega
  have hNCnat : N ≤ C := hC B M hMC
  have hNC : (N : ℝ) ≤ C := by exact_mod_cast hNCnat
  have hM : 0 < (M : ℝ) := by dsimp [M]; positivity
  have hweight : (M : ℝ) * (c / 2 * j) ≤ (M : ℝ) * N := by linarith only [htotal]
  exact (not_lt_of_ge ((le_of_mul_le_mul_left hweight hM).trans hNC)) hlarge

end OMA.R_oeis_a003325_R1_H1_R1
