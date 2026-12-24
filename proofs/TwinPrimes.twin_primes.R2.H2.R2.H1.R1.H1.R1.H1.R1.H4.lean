import OMAReductions.R_TwinPrimes_twin_primes_R2_H2_R2_H1_R1_H1_R1_H1_R1
import Mathlib

/-! Signed Fourier estimates for the prime boxes. -/
-- Credit: @ZJU-LAPUTA
-- The port incorporates Apache-2.0 Lean material from Bombieri-Vinogradov in Lean 0.1.4,
-- PrimeNumberTheoremAnd, and subfish-zhou/goldbach-lean at 9d4c3a4010d42aedd9e7231bf94386019cfffccc.
-- Lean module boundaries and application lemmas have been adapted for this submission.
namespace BombieriVinogradov.PrimeCountingConversion
end BombieriVinogradov.PrimeCountingConversion
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
namespace TwinH2.BFISection8
end TwinH2.BFISection8
namespace TwinH2.CommonModulusLS
end TwinH2.CommonModulusLS
namespace TwinH2.Dispersion
end TwinH2.Dispersion
namespace TwinH2.MaynardW4
end TwinH2.MaynardW4
namespace TwinH2.PrimeConditions
end TwinH2.PrimeConditions
namespace TwinH2.ReciprocalWeil
end TwinH2.ReciprocalWeil
section
noncomputable section
open Finset
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
variable {q : ℕ} [NeZero q]
def reciprocalPhase (q : ℕ) [NeZero q] (d : ℤ) (u : ZMod q) : ℂ :=
  if IsUnit u then ZMod.stdAddChar ((d : ZMod q) * u⁻¹) else 0
def completeKloosterman (q : ℕ) [NeZero q] (m : ZMod q) (d : ℤ) : ℂ :=
  ∑ u : ZMod q, ZMod.stdAddChar (m * u) * reciprocalPhase q d u
def incompleteReciprocal (q : ℕ) [NeZero q] (d A : ℤ) (L : ℕ) : ℂ :=
  ∑ j ∈ range L, reciprocalPhase q d ((A : ZMod q) + (j : ZMod q))
def intervalFourier (q : ℕ) [NeZero q] (A : ℤ) (L : ℕ) (m : ZMod q) : ℂ :=
  ∑ j ∈ range L, ZMod.stdAddChar (m * ((A : ZMod q) + (j : ZMod q)))
theorem completeKloosterman_eq (m : ZMod q) (d : ℤ) :
    completeKloosterman q m d =
      ∑ u : ZMod q, if IsUnit u then
        ZMod.stdAddChar (m * u + (d : ZMod q) * u⁻¹) else 0 := by
  classical
  simp only [completeKloosterman, reciprocalPhase, AddChar.map_add_eq_mul]
  apply sum_congr rfl
  intro u _
  split_ifs <;> simp
theorem dft_reciprocalPhase (d : ℤ) (m : ZMod q) :
    ZMod.dft (reciprocalPhase q d) m = completeKloosterman q (-m) d := by
  simp only [ZMod.dft_apply, completeKloosterman, smul_eq_mul, neg_mul]
  congr 1 with u
  rw [mul_comm u m]
theorem reciprocalPhase_fourier (d : ℤ) (u : ZMod q) :
    reciprocalPhase q d u = (q : ℂ)⁻¹ *
      ∑ m : ZMod q, ZMod.stdAddChar (m * u) * completeKloosterman q (-m) d := by
  have h := congrFun (ZMod.dft.symm_apply_apply (reciprocalPhase q d)) u
  simpa only [ZMod.invDFT_apply, smul_eq_mul, dft_reciprocalPhase] using h.symm
theorem incompleteReciprocal_completion (d A : ℤ) (L : ℕ) :
    incompleteReciprocal q d A L = (q : ℂ)⁻¹ *
      ∑ m : ZMod q, intervalFourier q A L m * completeKloosterman q (-m) d := by
  unfold incompleteReciprocal
  simp_rw [reciprocalPhase_fourier]
  rw [← mul_sum, sum_comm]
  simp_rw [← sum_mul]
  rfl
theorem stdAddChar_norm (u : ZMod q) : ‖ZMod.stdAddChar u‖ = 1 := by
  exact Circle.norm_coe (ZMod.toCircle u)
theorem intervalFourier_norm_le_length (A : ℤ) (L : ℕ) (m : ZMod q) :
    ‖intervalFourier q A L m‖ ≤ L := by
  unfold intervalFourier
  simpa only [stdAddChar_norm, sum_const, card_range, nsmul_eq_mul, mul_one] using
    norm_sum_le (range L) (fun j ↦ ZMod.stdAddChar
      (m * ((A : ZMod q) + (j : ZMod q))))
theorem intervalFourier_eq_geom (A : ℤ) (L : ℕ) (m : ZMod q) :
    intervalFourier q A L m =
      ZMod.stdAddChar (m * (A : ZMod q)) *
        ∑ j ∈ range L, (ZMod.stdAddChar m) ^ j := by
  simp only [intervalFourier, mul_add, AddChar.map_add_eq_mul, mul_sum]
  apply sum_congr rfl
  intro j _
  rw [mul_comm m (j : ZMod q), ← nsmul_eq_mul, AddChar.map_nsmul_eq_pow]
theorem intervalFourier_norm_mul (A : ℤ) (L : ℕ) (m : ZMod q) :
    ‖intervalFourier q A L m‖ * ‖ZMod.stdAddChar m - 1‖ ≤ 2 := by
  rw [intervalFourier_eq_geom, norm_mul, stdAddChar_norm, one_mul, ← norm_mul,
    geom_sum_mul]
  calc
    ‖ZMod.stdAddChar m ^ L - 1‖ ≤ ‖ZMod.stdAddChar m ^ L‖ + ‖(1 : ℂ)‖ :=
      norm_sub_le _ _
    _ = 2 := by rw [norm_pow, stdAddChar_norm]; norm_num
theorem incompleteReciprocal_norm_le_completion (d A : ℤ) (L : ℕ) (B : ℝ)
    (hB : ∀ m : ZMod q, ‖completeKloosterman q m d‖ ≤ B) :
    ‖incompleteReciprocal q d A L‖ ≤
      (q : ℝ)⁻¹ * (∑ m : ZMod q, ‖intervalFourier q A L m‖) * B := by
  rw [incompleteReciprocal_completion, norm_mul, norm_inv, Complex.norm_natCast]
  calc
    (q : ℝ)⁻¹ * ‖∑ m : ZMod q,
        intervalFourier q A L m * completeKloosterman q (-m) d‖
      ≤ (q : ℝ)⁻¹ * ∑ m : ZMod q,
        ‖intervalFourier q A L m‖ * B := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          refine (norm_sum_le _ _).trans (sum_le_sum fun m _ ↦ ?_)
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (hB (-m)) (norm_nonneg _)
    _ = _ := by rw [← sum_mul]; ring
theorem completeKloosterman_modulus_one (m : ZMod 1) (d : ℤ) :
    completeKloosterman 1 m d = 1 := by
  have hu (u : ZMod 1) : IsUnit u := by
    rw [Subsingleton.elim u 1]; exact isUnit_one
  have he (u : ZMod 1) : ZMod.stdAddChar u = 1 := by
    rw [Subsingleton.elim u 0]; simp
  rw [completeKloosterman_eq]
  simp only [hu, if_true, he, sum_const, card_univ, ZMod.card, nsmul_eq_mul,
    Nat.cast_one, one_mul]
private theorem sin_pi_mul_lower {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    2 * min t (1 - t) ≤ Real.sin (Real.pi * t) := by
  have half (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1 / 2) :
      2 * s ≤ Real.sin (Real.pi * s) := by
    have h := Real.mul_le_sin (mul_nonneg Real.pi_pos.le hs0)
      (show Real.pi * s ≤ Real.pi / 2 by nlinarith [Real.pi_pos])
    convert h using 1
    field_simp
  by_cases ht : t ≤ 1 / 2
  · rw [min_eq_left (by linarith)]
    exact half t h0 ht
  · rw [min_eq_right (by linarith)]
    have h := half (1 - t) (by linarith) (by linarith)
    simpa only [mul_sub, mul_one, Real.sin_pi_sub] using h
theorem stdAddChar_sub_one_lower (k : ℕ) (hk : k ≤ q) :
    4 * min (k : ℝ) ((q : ℝ) - k) ≤
      (q : ℝ) * ‖ZMod.stdAddChar (k : ZMod q) - 1‖ := by
  have hq : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  have hkR : (k : ℝ) ≤ q := by exact_mod_cast hk
  have ht0 : 0 ≤ (k : ℝ) / q := by positivity
  have ht1 : (k : ℝ) / q ≤ 1 := (div_le_one hq).2 hkR
  have hs := sin_pi_mul_lower ht0 ht1
  have hs0 : 0 ≤ Real.sin (Real.pi * ((k : ℝ) / q)) :=
    (mul_nonneg (by norm_num) (le_min ht0 (by linarith))).trans hs
  have he : ZMod.stdAddChar (k : ZMod q) =
      Complex.exp (Complex.I * ((2 * Real.pi * ((k : ℝ) / q) : ℝ) : ℂ)) := by
    rw [← Int.cast_natCast k, ZMod.stdAddChar_coe]
    congr 1
    push_cast
    ring
  rw [he, Complex.norm_exp_I_mul_ofReal_sub_one]
  rw [show 2 * Real.pi * ((k : ℝ) / q) / 2 =
    Real.pi * ((k : ℝ) / q) by ring]
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by norm_num) hs0)]
  have hmin : min ((k : ℝ) / q) (1 - (k : ℝ) / q) =
      min (k : ℝ) ((q : ℝ) - k) / q := by
    rw [← min_div_div_right hq.le, sub_div, div_self hq.ne']
  rw [hmin] at hs
  have hh := mul_le_mul_of_nonneg_left hs hq.le
  field_simp at hh
  rw [show Real.pi * ((k : ℝ) / q) = (k : ℝ) * Real.pi / q by ring]
  nlinarith
theorem intervalFourier_norm_le_reciprocals (A : ℤ) (L k : ℕ)
    (hk0 : 0 < k) (hkq : k < q) :
    ‖intervalFourier q A L (k : ZMod q)‖ ≤
      (q : ℝ) * ((k : ℝ)⁻¹ + ((q - k : ℕ) : ℝ)⁻¹) := by
  have hq : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  have hk : (0 : ℝ) < k := by exact_mod_cast hk0
  have hqk : (0 : ℝ) < (q : ℝ) - k := sub_pos.mpr (by exact_mod_cast hkq)
  have hlow := stdAddChar_sub_one_lower k hkq.le
  have hu := intervalFourier_norm_mul A L (k : ZMod q)
  have hm := mul_le_mul_of_nonneg_left hlow
    (norm_nonneg (intervalFourier q A L (k : ZMod q)))
  have huq := mul_le_mul_of_nonneg_left hu hq.le
  rw [Nat.cast_sub hkq.le]
  by_cases hhalf : (k : ℝ) ≤ (q : ℝ) - k
  · rw [min_eq_left hhalf] at hm
    have hb : ‖intervalFourier q A L (k : ZMod q)‖ ≤ (q : ℝ) / k := by
      apply (le_div_iff₀ hk).2
      nlinarith
    exact hb.trans (by
      rw [div_eq_mul_inv, mul_add]
      exact le_add_of_nonneg_right (by positivity))
  · rw [min_eq_right (le_of_not_ge hhalf)] at hm
    have hb : ‖intervalFourier q A L (k : ZMod q)‖ ≤ (q : ℝ) / ((q : ℝ) - k) := by
      apply (le_div_iff₀ hqk).2
      nlinarith
    exact hb.trans (by
      rw [div_eq_mul_inv, mul_add]
      exact le_add_of_nonneg_left (by positivity))
private theorem sum_zmod_eq_range (f : ZMod q → ℝ) :
    ∑ u : ZMod q, f u = ∑ k ∈ range q, f (k : ZMod q) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne q)
  rw [← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl (fun i _ => congrArg f (ZMod.natCast_zmod_val i).symm)
theorem intervalFourier_lone (A : ℤ) (L : ℕ) (hL : L ≤ q) :
    ∑ m : ZMod q, ‖intervalFourier q A L m‖ ≤
      (q : ℝ) * (3 + 2 * Real.log q) := by
  have hq : 0 < q := NeZero.pos q
  rw [sum_zmod_eq_range, sum_range_eq_add_Ico _ hq]
  have hs : ∑ k ∈ Ico 1 q, ‖intervalFourier q A L (k : ZMod q)‖ ≤
      (q : ℝ) * (2 * (harmonic q : ℝ)) := by
    calc
      _ ≤ ∑ k ∈ Ico 1 q,
          (q : ℝ) * ((k : ℝ)⁻¹ + ((q - k : ℕ) : ℝ)⁻¹) :=
        sum_le_sum fun k hk ↦ intervalFourier_norm_le_reciprocals A L k
          (mem_Ico.mp hk).1 (mem_Ico.mp hk).2
      _ = (q : ℝ) * (2 * ∑ k ∈ Ico 1 q, (k : ℝ)⁻¹) := by
        rw [← mul_sum, sum_add_distrib,
          sum_Ico_reflect (fun n : ℕ ↦ (n : ℝ)⁻¹) 1 (m := q) (n := q) (by omega)]
        simp only [Nat.add_sub_cancel_left, Nat.add_sub_cancel_right]
        ring
      _ ≤ _ := by
        gcongr
        rw [harmonic_eq_sum_Icc, Rat.cast_sum]
        simp only [Rat.cast_inv, Rat.cast_natCast]
        exact sum_le_sum_of_subset_of_nonneg
          (fun k hk ↦ mem_Icc.mpr ⟨(mem_Ico.mp hk).1, (mem_Ico.mp hk).2.le⟩)
          (fun _ _ _ ↦ by positivity)
  have hzero : ‖intervalFourier q A L (0 : ZMod q)‖ ≤ (q : ℝ) :=
    (intervalFourier_norm_le_length A L 0).trans (by exact_mod_cast hL)
  have hh := harmonic_le_one_add_log q
  have hp := mul_le_mul_of_nonneg_left hh (show (0 : ℝ) ≤ q by positivity)
  simp only [Nat.cast_zero]
  nlinarith
theorem incompleteReciprocal_norm_le_log (d A : ℤ) (L : ℕ) (hL : L ≤ q)
    (B : ℝ) (hB : ∀ m : ZMod q, ‖completeKloosterman q m d‖ ≤ B) :
    ‖incompleteReciprocal q d A L‖ ≤ (3 + 2 * Real.log q) * B := by
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have hq : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  refine (incompleteReciprocal_norm_le_completion d A L B hB).trans ?_
  calc
    _ ≤ (q : ℝ)⁻¹ * ((q : ℝ) * (3 + 2 * Real.log q)) * B := by
      gcongr
      exact intervalFourier_lone A L hL
    _ = _ := by field_simp
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
end
section
noncomputable section
open Finset
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
theorem stdAddChar_mul_modulus (q r : ℕ) [NeZero q] [NeZero r] (z : ℤ) :
    ZMod.stdAddChar ((r : ZMod (q * r)) * (z : ZMod (q * r))) =
      ZMod.stdAddChar (z : ZMod q) := by
  rw [← Int.cast_natCast r, ← Int.cast_mul, ZMod.stdAddChar_coe,
    ZMod.stdAddChar_coe]
  congr 1
  push_cast
  have hr : (r : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne r
  field_simp
theorem zmod_map_inv_of_isUnit {q r : ℕ} (f : ZMod q →+* ZMod r)
    {u : ZMod q} (hu : IsUnit u) : f u⁻¹ = (f u)⁻¹ := by
  obtain ⟨v, rfl⟩ := hu
  rw [ZMod.inv_coe_unit]
  exact (Units.coe_map_inv f.toMonoidHom v).symm.trans
    (ZMod.inv_coe_unit (Units.map f.toMonoidHom v)).symm
theorem stdAddChar_crt (m n : ℕ) [NeZero m] [NeZero n] (h : m.Coprime n)
    (z : ZMod (m * n)) :
    ZMod.stdAddChar z =
      ZMod.stdAddChar ((m.gcdB n : ZMod m) * (ZMod.chineseRemainder h z).1) *
      ZMod.stdAddChar ((m.gcdA n : ZMod n) * (ZMod.chineseRemainder h z).2) := by
  obtain ⟨a, rfl⟩ := ZMod.intCast_surjective z
  have hab : (n : ℤ) * m.gcdB n + (m : ℤ) * m.gcdA n = 1 := by
    have hh := Nat.gcd_eq_gcd_ab m n
    rw [h.gcd_eq_one] at hh
    simpa only [Nat.cast_one, add_comm] using hh.symm
  have he : (a : ZMod (m * n)) =
      (n : ZMod (m * n)) * ((m.gcdB n * a : ℤ) : ZMod (m * n)) +
      (m : ZMod (m * n)) * ((m.gcdA n * a : ℤ) : ZMod (m * n)) := by
    have hh := congrArg (fun t : ℤ ↦ (t : ZMod (m * n))) (congrArg (· * a) hab)
    push_cast at hh
    push_cast
    linear_combination -hh
  have hn : ZMod.stdAddChar
      ((m : ZMod (m * n)) * ((m.gcdA n * a : ℤ) : ZMod (m * n))) =
      ZMod.stdAddChar ((m.gcdA n * a : ℤ) : ZMod n) := by
    rw [← Int.cast_natCast m, ← Int.cast_mul, ZMod.stdAddChar_coe,
      ZMod.stdAddChar_coe]
    congr 1
    push_cast
    have hm : (m : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne m
    field_simp
  calc
    _ = ZMod.stdAddChar
        ((n : ZMod (m * n)) * ((m.gcdB n * a : ℤ) : ZMod (m * n))) *
        ZMod.stdAddChar
        ((m : ZMod (m * n)) * ((m.gcdA n * a : ℤ) : ZMod (m * n))) := by
      rw [← AddChar.map_add_eq_mul, ← he]
    _ = _ := by
      rw [stdAddChar_mul_modulus, hn]
      simp only [map_intCast, Int.cast_mul, Prod.fst_intCast, Prod.snd_intCast]
theorem completeKloosterman_crt (m n : ℕ) [NeZero m] [NeZero n]
    (h : m.Coprime n) (a d : ℤ) :
    completeKloosterman (m * n) (a : ZMod (m * n)) d =
      completeKloosterman m ((a * m.gcdB n : ℤ) : ZMod m) (d * m.gcdB n) *
      completeKloosterman n ((a * m.gcdA n : ℤ) : ZMod n) (d * m.gcdA n) := by
  classical
  let e := ZMod.chineseRemainder h
  let f : ZMod (m * n) →+* ZMod m := (RingHom.fst _ _).comp e.toRingHom
  let g : ZMod (m * n) →+* ZMod n := (RingHom.snd _ _).comp e.toRingHom
  have hu (u : ZMod (m * n)) : IsUnit u ↔ IsUnit (f u) ∧ IsUnit (g u) := by
    constructor
    · intro hh
      exact ⟨hh.map f, hh.map g⟩
    · intro hh
      have he : IsUnit (e u) := Prod.isUnit_iff.mpr hh
      simpa using he.map e.symm.toRingHom
  simp_rw [completeKloosterman_eq]
  rw [sum_mul]
  simp_rw [mul_sum]
  let F := fun p : ZMod m × ZMod n ↦
      (if IsUnit p.1 then ZMod.stdAddChar
        (((a * m.gcdB n : ℤ) : ZMod m) * p.1 +
          ((d * m.gcdB n : ℤ) : ZMod m) * p.1⁻¹) else 0) *
      (if IsUnit p.2 then ZMod.stdAddChar
        (((a * m.gcdA n : ℤ) : ZMod n) * p.2 +
          ((d * m.gcdA n : ℤ) : ZMod n) * p.2⁻¹) else 0)
  change _ = ∑ x : ZMod m, ∑ y : ZMod n, F (x, y)
  rw [← Fintype.sum_prod_type F]
  apply Fintype.sum_equiv e.toEquiv
  intro u
  change (if IsUnit u then _ else _) =
    (if IsUnit (f u) then _ else _) * (if IsUnit (g u) then _ else _)
  by_cases hunit : IsUnit u
  · have hfg := (hu u).mp hunit
    simp only [hunit, hfg.1, hfg.2, if_true]
    rw [stdAddChar_crt m n h]
    change ZMod.stdAddChar ((m.gcdB n : ZMod m) *
        f ((a : ZMod (m * n)) * u + (d : ZMod (m * n)) * u⁻¹)) *
      ZMod.stdAddChar ((m.gcdA n : ZMod n) *
        g ((a : ZMod (m * n)) * u + (d : ZMod (m * n)) * u⁻¹)) = _
    simp only [map_add, map_mul, map_intCast, zmod_map_inv_of_isUnit _ hunit,
      Int.cast_mul]
    rw [show f u = (e.toEquiv u).1 from rfl, show g u = (e.toEquiv u).2 from rfl]
    congr 2 <;> ring
  · have hfg := not_and_or.mp (mt (hu u).mpr hunit)
    rcases hfg with hf | hg
    · simp [hunit, hf]
    · simp [hunit, hg]
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
end
section
noncomputable section
open Finset
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
theorem completeKloosterman_eq_sum_units (q : ℕ) [NeZero q] (a : ZMod q) (d : ℤ) :
    completeKloosterman q a d =
      ∑ u : (ZMod q)ˣ, ZMod.stdAddChar (a * (u : ZMod q) +
        (d : ZMod q) * (↑u⁻¹ : ZMod q)) := by
  classical
  rw [completeKloosterman_eq]
  symm
  apply Fintype.sum_of_injective Units.val Units.val_injective
  · intro u hu
    have hn : ¬ IsUnit u := by
      rintro ⟨v, rfl⟩
      exact hu ⟨v, rfl⟩
    simp [hn]
  · intro u
    simp [u.isUnit, ZMod.inv_coe_unit]
private theorem sum_comp_surjective_mul_card {G H : Type*} [Group G] [Group H]
    [Fintype G] [Fintype H] (f : G →* H) (hf : Function.Surjective f) (F : H → ℂ) :
    (Fintype.card H : ℂ) * (∑ x : G, F (f x)) =
      (Fintype.card G : ℂ) * ∑ y : H, F y := by
  have shift (y : H) : ∑ x : G, F (y * f x) = ∑ x : G, F (f x) := by
    obtain ⟨v, rfl⟩ := hf y
    have ht := Equiv.sum_comp (Equiv.mulLeft v) (fun x : G ↦ F (f x))
    change ∑ x : G, F (f (v * x)) = _ at ht
    simpa only [map_mul] using ht
  have shiftR (x : H) : ∑ y : H, F (y * x) = ∑ y : H, F y :=
    Equiv.sum_comp (Equiv.mulRight x) F
  calc
    _ = ∑ y : H, ∑ x : G, F (y * f x) := by simp only [shift, sum_const,
      card_univ, nsmul_eq_mul]
    _ = ∑ x : G, ∑ y : H, F (y * f x) := sum_comm
    _ = _ := by
      simp_rw [shiftR]
      simp
theorem stdAddChar_mul_modulus_cast (q r : ℕ) [NeZero q] [NeZero r]
    (z : ZMod (q * r)) :
    ZMod.stdAddChar ((r : ZMod (q * r)) * z) =
      ZMod.stdAddChar (ZMod.castHom (Nat.dvd_mul_right q r) (ZMod q) z) := by
  obtain ⟨z, rfl⟩ := ZMod.intCast_surjective z
  simpa only [map_intCast] using stdAddChar_mul_modulus q r z
theorem completeKloosterman_common_factor_mul (q r : ℕ) [NeZero q] [NeZero r]
    (a d : ℤ) :
    (q.totient : ℂ) *
        completeKloosterman (q * r) ((r * a : ℤ) : ZMod (q * r)) (r * d) =
      ((q * r).totient : ℂ) * completeKloosterman q (a : ZMod q) d := by
  let h : q ∣ q * r := Nat.dvd_mul_right q r
  let f := ZMod.unitsMap h
  let F : (ZMod q)ˣ → ℂ := fun u ↦
    ZMod.stdAddChar ((a : ZMod q) * (↑u : ZMod q) + (d : ZMod q) * (↑u⁻¹ : ZMod q))
  have phase (u : (ZMod (q * r))ˣ) :
      ZMod.stdAddChar (((r * a : ℤ) : ZMod (q * r)) * (↑u : ZMod (q * r)) +
        ((r * d : ℤ) : ZMod (q * r)) * (↑u⁻¹ : ZMod (q * r))) = F (f u) := by
    rw [show ((r * a : ℤ) : ZMod (q * r)) * (↑u : ZMod (q * r)) +
        ((r * d : ℤ) : ZMod (q * r)) * (↑u⁻¹ : ZMod (q * r)) =
        (r : ZMod (q * r)) * ((a : ZMod (q * r)) * (↑u : ZMod (q * r)) +
          (d : ZMod (q * r)) * (↑u⁻¹ : ZMod (q * r))) by push_cast; ring]
    rw [stdAddChar_mul_modulus_cast]
    simp only [map_add, map_mul, map_intCast]
    rfl
  simp_rw [completeKloosterman_eq_sum_units, phase]
  simpa only [ZMod.card_units_eq_totient] using
    sum_comp_surjective_mul_card f (ZMod.unitsMap_surjective h) F
theorem completeKloosterman_common_factor (q r : ℕ) [NeZero q] [NeZero r]
    (a d : ℤ) :
    completeKloosterman (q * r) ((r * a : ℤ) : ZMod (q * r)) (r * d) =
      (((q * r).totient : ℂ) / (q.totient : ℂ)) *
        completeKloosterman q (a : ZMod q) d := by
  have hq : (q.totient : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos q)).ne'
  apply (mul_left_cancel₀ hq)
  rw [completeKloosterman_common_factor_mul]
  field_simp
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
end
section
noncomputable section
open Finset
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
theorem completeKloosterman_symm (q : ℕ) [NeZero q] (a d : ℤ) :
    completeKloosterman q (a : ZMod q) d =
      completeKloosterman q (d : ZMod q) a := by
  simp_rw [completeKloosterman_eq_sum_units]
  apply Fintype.sum_equiv (Equiv.inv (ZMod q)ˣ)
  intro u
  change ZMod.stdAddChar ((a : ZMod q) * (↑u : ZMod q) +
      (d : ZMod q) * (↑u⁻¹ : ZMod q)) =
    ZMod.stdAddChar ((d : ZMod q) * (↑u⁻¹ : ZMod q) +
      (a : ZMod q) * (↑(u⁻¹)⁻¹ : ZMod q))
  rw [inv_inv, add_comm]
private theorem shifted_inverse_product {q : ℕ} (u t : ZMod q) (hu : IsUnit u)
    (ht : t ^ 2 = 0) :
    (u + t) * (u⁻¹ - t * (u⁻¹) ^ 2) = 1 := by
  have hi := ZMod.mul_inv_of_unit u hu
  linear_combination (1 - t * u⁻¹) * hi - (u⁻¹) ^ 2 * ht
theorem zmod_isUnit_add_square_zero {q : ℕ} (u t : ZMod q) (ht : t ^ 2 = 0) :
    IsUnit (u + t) ↔ IsUnit u := by
  have step (v s : ZMod q) (hv : IsUnit v) (hs : s ^ 2 = 0) : IsUnit (v + s) :=
    isUnit_iff_exists_inv.mpr ⟨_, shifted_inverse_product v s hv hs⟩
  constructor
  · intro hu
    simpa only [add_neg_cancel_right] using step (u + t) (-t) hu (by simpa using ht)
  · intro hu
    exact step u t hu ht
theorem zmod_inv_add_square_zero {q : ℕ} (u t : ZMod q)
    (hu : IsUnit u) (ht : t ^ 2 = 0) :
    (u + t)⁻¹ = u⁻¹ - t * (u⁻¹) ^ 2 := by
  have hs := shifted_inverse_product u t hu ht
  have hi := ZMod.inv_mul_of_unit (u + t) ((zmod_isUnit_add_square_zero u t ht).mpr hu)
  calc
    _ = (u + t)⁻¹ * ((u + t) * (u⁻¹ - t * (u⁻¹) ^ 2)) := by rw [hs, mul_one]
    _ = _ := by rw [← mul_assoc, hi, one_mul]
theorem completeKloosterman_vanish_of_square_zero_shift (q : ℕ) [NeZero q]
    (a t : ZMod q) (d : ℤ) (ht : t ^ 2 = 0) (hdt : (d : ZMod q) * t = 0)
    (hat : ZMod.stdAddChar (a * t) ≠ 1) :
    completeKloosterman q a d = 0 := by
  classical
  let F : ZMod q → ℂ := fun u ↦
    if IsUnit u then ZMod.stdAddChar (a * u + (d : ZMod q) * u⁻¹) else 0
  have shift (u : ZMod q) : F (u + t) = ZMod.stdAddChar (a * t) * F u := by
    dsimp only [F]
    simp only [zmod_isUnit_add_square_zero u t ht]
    by_cases hu : IsUnit u
    · simp only [hu, if_true]
      rw [zmod_inv_add_square_zero u t hu ht]
      have he : a * (u + t) + (d : ZMod q) * (u⁻¹ - t * (u⁻¹) ^ 2) =
          a * t + (a * u + (d : ZMod q) * u⁻¹) := by
        linear_combination -(u⁻¹) ^ 2 * hdt
      rw [he, AddChar.map_add_eq_mul]
    · simp [hu]
  have hs : ∑ u : ZMod q, F (u + t) = ∑ u : ZMod q, F u :=
    Equiv.sum_comp (Equiv.addRight t) F
  simp_rw [shift, ← mul_sum] at hs
  have hz : (ZMod.stdAddChar (a * t) - 1) * (∑ u : ZMod q, F u) = 0 := by
    linear_combination hs
  rw [completeKloosterman_eq]
  exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hat)
theorem completeKloosterman_prime_power_vanish (p k : ℕ) [Fact p.Prime]
    (a d : ℤ) (ha : ¬ (p : ℤ) ∣ a) (hd : (p : ℤ) ∣ d) :
    completeKloosterman (p * p ^ (k + 1)) (a : ZMod (p * p ^ (k + 1))) d = 0 := by
  let t : ZMod (p * p ^ (k + 1)) := (p ^ (k + 1) : ℕ)
  have ht : t ^ 2 = 0 := by
    change ((p ^ (k + 1) : ℕ) : ZMod (p * p ^ (k + 1))) ^ 2 = 0
    rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff]
    refine ⟨p ^ k, ?_⟩
    rw [pow_succ]
    ring
  have hdt : (d : ZMod (p * p ^ (k + 1))) * t = 0 := by
    obtain ⟨b, rfl⟩ := hd
    change ((p * b : ℤ) : ZMod (p * p ^ (k + 1))) * (p ^ (k + 1) : ℕ) = 0
    push_cast
    have hq : (p : ZMod (p * p ^ (k + 1))) * (p : ZMod (p * p ^ (k + 1))) ^ (k + 1) = 0 := by
      rw [← Nat.cast_pow, ← Nat.cast_mul, ZMod.natCast_self]
    linear_combination (b : ZMod (p * p ^ (k + 1))) * hq
  apply completeKloosterman_vanish_of_square_zero_shift _ _ t d ht hdt
  change ZMod.stdAddChar ((a : ZMod (p * p ^ (k + 1))) *
    ((p ^ (k + 1) : ℕ) : ZMod (p * p ^ (k + 1)))) ≠ 1
  rw [mul_comm (a : ZMod (p * p ^ (k + 1))), stdAddChar_mul_modulus]
  intro hh
  have hz : (a : ZMod p) = 0 :=
    ZMod.injective_stdAddChar (hh.trans (AddChar.map_zero_eq_one ZMod.stdAddChar).symm)
  exact ha ((ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp hz)
theorem completeKloosterman_prime_power_vanish_left (p k : ℕ) [Fact p.Prime]
    (a d : ℤ) (ha : (p : ℤ) ∣ a) (hd : ¬ (p : ℤ) ∣ d) :
    completeKloosterman (p * p ^ (k + 1)) (a : ZMod (p * p ^ (k + 1))) d = 0 := by
  rw [completeKloosterman_symm]
  exact completeKloosterman_prime_power_vanish p k d a hd ha
theorem completeKloosterman_prime_zero_frequency (p : ℕ) [Fact p.Prime]
    (a : ZMod p) (ha : a ≠ 0) :
    completeKloosterman p a 0 = -1 := by
  classical
  have hs : ∑ u : ZMod p, ZMod.stdAddChar (a * u) = 0 :=
    AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar p ha)
  rw [completeKloosterman_eq]
  simp only [Int.cast_zero, zero_mul, add_zero]
  calc
    _ = ∑ u : ZMod p, (ZMod.stdAddChar (a * u) - if u = 0 then 1 else 0) := by
      apply sum_congr rfl
      intro u _
      by_cases hu : u = 0 <;> simp [hu, isUnit_iff_ne_zero]
    _ = -1 := by rw [sum_sub_distrib, hs]; simp
theorem completeKloosterman_prime_zero_left (p : ℕ) [Fact p.Prime]
    (d : ℤ) (hd : ¬ (p : ℤ) ∣ d) :
    completeKloosterman p 0 d = -1 := by
  have he := completeKloosterman_symm p 0 d
  simp only [Int.cast_zero] at he
  rw [he]
  exact completeKloosterman_prime_zero_frequency p _ (fun hz ↦
    hd ((ZMod.intCast_zmod_eq_zero_iff_dvd d p).mp hz))
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
end
section
noncomputable section
open Finset
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
private theorem sum_localize_eigenvalue {ι : Type*} [Fintype ι]
    (e : ι ≃ ι) (F c : ι → ℂ) (hc : ∀ x, c (e x) = c x)
    (hF : ∀ x, F (e x) = c x * F x) :
    ∑ x, F x = ∑ x, if c x = 1 then F x else 0 := by
  classical
  let G : ι → ℂ := fun x ↦ if c x = 1 then 0 else F x / (c x - 1)
  have hg (x : ι) : G (e x) - G x = if c x = 1 then 0 else F x := by
    simp only [G, hc, hF]
    by_cases hx : c x = 1
    · simp [hx]
    · simp only [hx, if_false]
      field_simp
  have hz : (∑ x, if c x = 1 then 0 else F x) = 0 := by
    simp_rw [← hg]
    rw [sum_sub_distrib, Equiv.sum_comp, sub_self]
  calc
    _ = (∑ x, if c x = 1 then F x else 0) +
        (∑ x, if c x = 1 then 0 else F x) := by
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro x _
      split_ifs <;> simp
    _ = _ := by rw [hz, add_zero]
theorem completeKloosterman_square_zero_localization (q : ℕ) [NeZero q]
    (a t : ZMod q) (d : ℤ) (ht : t ^ 2 = 0) :
    completeKloosterman q a d =
      ∑ u : ZMod q, if IsUnit u ∧ t * (a * u ^ 2 - (d : ZMod q)) = 0 then
        ZMod.stdAddChar (a * u + (d : ZMod q) * u⁻¹) else 0 := by
  classical
  let F : ZMod q → ℂ := fun u ↦
    if IsUnit u then ZMod.stdAddChar (a * u + (d : ZMod q) * u⁻¹) else 0
  let c : ZMod q → ℂ := fun u ↦
    if IsUnit u then ZMod.stdAddChar (t * (a - (d : ZMod q) * (u⁻¹) ^ 2)) else 1
  have hc (u : ZMod q) : c (u + t) = c u := by
    simp only [c, zmod_isUnit_add_square_zero u t ht]
    by_cases hu : IsUnit u
    · simp only [hu, if_true]
      rw [zmod_inv_add_square_zero u t hu ht]
      congr 1
      linear_combination (d : ZMod q) * (2 * (u⁻¹) ^ 3 - t * (u⁻¹) ^ 4) * ht
    · simp [hu]
  have hF (u : ZMod q) : F (u + t) = c u * F u := by
    simp only [F, c, zmod_isUnit_add_square_zero u t ht]
    by_cases hu : IsUnit u
    · simp only [hu, if_true]
      rw [zmod_inv_add_square_zero u t hu ht, ← AddChar.map_add_eq_mul]
      congr 1
      ring
    · simp [hu]
  have hchar (u : ZMod q) (hu : IsUnit u) :
      c u = 1 ↔ t * (a * u ^ 2 - (d : ZMod q)) = 0 := by
    simp only [c, hu, if_true]
    have hi := ZMod.mul_inv_of_unit u hu
    have hzero : ZMod.stdAddChar (t * (a - (d : ZMod q) * (u⁻¹) ^ 2)) = 1 ↔
        t * (a - (d : ZMod q) * (u⁻¹) ^ 2) = 0 := by
      rw [← AddChar.map_zero_eq_one (ZMod.stdAddChar (N := q)),
        ZMod.injective_stdAddChar.eq_iff]
    rw [hzero]
    constructor
    · intro hh
      calc
        _ = (t * (a - (d : ZMod q) * (u⁻¹) ^ 2)) * u ^ 2 := by
          calc
            _ = t * (a * u ^ 2 - (d : ZMod q) * (u * u⁻¹) ^ 2) := by rw [hi]; ring
            _ = _ := by ring
        _ = 0 := by rw [hh, zero_mul]
    · intro hh
      calc
        _ = (t * (a * u ^ 2 - (d : ZMod q))) * (u⁻¹) ^ 2 := by
          calc
            _ = t * (a * (u * u⁻¹) ^ 2 - (d : ZMod q) * (u⁻¹) ^ 2) := by rw [hi]; ring
            _ = _ := by ring
        _ = 0 := by rw [hh, zero_mul]
  rw [completeKloosterman_eq]
  change (∑ u, F u) = _
  rw [sum_localize_eigenvalue (Equiv.addRight t) F c hc hF]
  apply sum_congr rfl
  intro u _
  by_cases hu : IsUnit u
  · simp only [hchar u hu, F, hu, if_true, true_and]
  · simp [F, hu]
theorem zmod_mul_modulus_eq_zero_iff (q r : ℕ) [NeZero q] [NeZero r]
    (z : ZMod (q * r)) :
    (r : ZMod (q * r)) * z = 0 ↔
      ZMod.castHom (Nat.dvd_mul_right q r) (ZMod q) z = 0 := by
  have hq (x : ZMod q) : ZMod.stdAddChar x = 1 ↔ x = 0 := by
    rw [← AddChar.map_zero_eq_one (ZMod.stdAddChar (N := q)),
      ZMod.injective_stdAddChar.eq_iff]
  have hqr (x : ZMod (q * r)) : ZMod.stdAddChar x = 1 ↔ x = 0 := by
    rw [← AddChar.map_zero_eq_one (ZMod.stdAddChar (N := q * r)),
      ZMod.injective_stdAddChar.eq_iff]
  rw [← hqr, stdAddChar_mul_modulus_cast, hq]
theorem completeKloosterman_square_modulus_localization (m : ℕ) [NeZero m]
    (a d : ℤ) :
    completeKloosterman (m * m) (a : ZMod (m * m)) d =
      ∑ u : ZMod (m * m),
        if IsUnit u ∧ (a : ZMod m) *
            (ZMod.castHom (Nat.dvd_mul_right m m) (ZMod m) u) ^ 2 = (d : ZMod m)
        then ZMod.stdAddChar ((a : ZMod (m * m)) * u + (d : ZMod (m * m)) * u⁻¹)
        else 0 := by
  have ht : (m : ZMod (m * m)) ^ 2 = 0 := by
    rw [pow_two, ← Nat.cast_mul, ZMod.natCast_self]
  rw [completeKloosterman_square_zero_localization _ _ (m : ZMod (m * m)) _ ht]
  simp only [zmod_mul_modulus_eq_zero_iff, map_sub, map_mul, map_pow, map_intCast,
    sub_eq_zero]
theorem completeKloosterman_square_modulus_norm_le (m : ℕ) [NeZero m] (a d : ℤ) :
    ‖completeKloosterman (m * m) (a : ZMod (m * m)) d‖ ≤
      ((univ.filter fun u : ZMod (m * m) ↦ IsUnit u ∧
        (a : ZMod m) * (ZMod.castHom (Nat.dvd_mul_right m m) (ZMod m) u) ^ 2 =
          (d : ZMod m)).card : ℝ) := by
  classical
  rw [completeKloosterman_square_modulus_localization]
  convert norm_sum_le univ (fun u : ZMod (m * m) ↦
    if IsUnit u ∧ (a : ZMod m) *
        (ZMod.castHom (Nat.dvd_mul_right m m) (ZMod m) u) ^ 2 = (d : ZMod m)
    then ZMod.stdAddChar ((a : ZMod (m * m)) * u + (d : ZMod (m * m)) * u⁻¹)
    else 0) using 1
  simp only [apply_ite norm, stdAddChar_norm, norm_zero, sum_boole]
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
end
section
noncomputable section
open Finset
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
theorem zmod_reduction_fiber_card (q r : ℕ) [NeZero q] [NeZero r] (v : ZMod q) :
    (univ.filter fun u : ZMod (q * r) ↦
      ZMod.castHom (Nat.dvd_mul_right q r) (ZMod q) u = v).card = r := by
  classical
  let f := ZMod.castHom (Nat.dvd_mul_right q r) (ZMod q)
  have hf := ZMod.castHom_surjective (Nat.dvd_mul_right q r)
  have hc (w : ZMod q) :
      (univ.filter fun u : ZMod (q * r) ↦ f u = w).card =
        (univ.filter fun u : ZMod (q * r) ↦ f u = v).card :=
    AddMonoidHom.card_fiber_eq_of_mem_range f.toAddMonoidHom (hf w) (hf v)
  have hsum := sum_card_fiberwise_eq_card_filter
    (univ : Finset (ZMod (q * r))) (univ : Finset (ZMod q)) f
  simp only [hc, sum_const, card_univ, ZMod.card, nsmul_eq_mul, mem_univ,
    filter_true] at hsum
  exact Nat.eq_of_mul_eq_mul_left (NeZero.pos q) hsum
theorem zmod_reduction_preimage_card (q r : ℕ) [NeZero q] [NeZero r]
    (s : Finset (ZMod q)) :
    (univ.filter fun u : ZMod (q * r) ↦
      ZMod.castHom (Nat.dvd_mul_right q r) (ZMod q) u ∈ s).card = s.card * r := by
  classical
  rw [← sum_card_fiberwise_eq_card_filter, sum_congr rfl (fun v _ ↦
    zmod_reduction_fiber_card q r v), sum_const, nsmul_eq_mul]
  rfl
theorem completeKloosterman_square_modulus_norm_le_roots (m : ℕ) [NeZero m]
    (a d : ℤ) :
    ‖completeKloosterman (m * m) (a : ZMod (m * m)) d‖ ≤
      (m : ℝ) * ((univ.filter fun v : ZMod m ↦ (a : ZMod m) * v ^ 2 =
        (d : ZMod m)).card : ℝ) := by
  classical
  refine (completeKloosterman_square_modulus_norm_le m a d).trans ?_
  let s := univ.filter fun v : ZMod m ↦ (a : ZMod m) * v ^ 2 = (d : ZMod m)
  have hle : (univ.filter fun u : ZMod (m * m) ↦ IsUnit u ∧
      (a : ZMod m) * (ZMod.castHom (Nat.dvd_mul_right m m) (ZMod m) u) ^ 2 =
        (d : ZMod m)).card ≤
      (univ.filter fun u : ZMod (m * m) ↦
        ZMod.castHom (Nat.dvd_mul_right m m) (ZMod m) u ∈ s).card := by
    apply card_le_card
    intro u hu
    simp only [mem_filter, mem_univ, true_and, s] at hu ⊢
    exact hu.2
  rw [zmod_reduction_preimage_card] at hle
  exact_mod_cast (hle.trans_eq (Nat.mul_comm s.card m))
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
end
section
noncomputable section
open Finset
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
theorem oddPrimePower_isUnit_of_reduction_ne_zero (p k : ℕ) [Fact p.Prime]
    (hk : 1 ≤ k) (x : ZMod (p ^ k))
    (hx : ZMod.castHom (dvd_pow_self p (by omega : k ≠ 0)) (ZMod p) x ≠ 0) :
    IsUnit x := by
  rw [← ZMod.natCast_zmod_val x, ZMod.isUnit_iff_coprime]
  apply Nat.Coprime.pow_right
  apply Nat.Coprime.symm
  apply (Nat.Prime.coprime_iff_not_dvd (Fact.out : p.Prime)).mpr
  intro hd
  apply hx
  rw [← ZMod.natCast_zmod_val x, map_natCast, ZMod.natCast_eq_zero_iff]
  exact hd
theorem oddPrimePower_intCast_isUnit (p k : ℕ) [Fact p.Prime] (a : ℤ)
    (ha : ¬ (p : ℤ) ∣ a) : IsUnit (a : ZMod (p ^ k)) := by
  rcases k with _ | k
  · change IsUnit (a : ZMod 1)
    rw [Subsingleton.elim (a : ZMod 1) 1]
    exact isUnit_one
  apply oddPrimePower_isUnit_of_reduction_ne_zero p (k + 1) (by omega)
  intro hz
  exact ha ((ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp (by
    simpa only [map_intCast] using hz))
theorem oddPrimePower_sq_eq_sq (p k : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    (hk : 1 ≤ k) (u v : ZMod (p ^ k)) (hu : IsUnit u)
    (he : u ^ 2 = v ^ 2) : u = v ∨ u = -v := by
  let f := ZMod.castHom (dvd_pow_self p (by omega : k ≠ 0)) (ZMod p)
  have hu0 : f u ≠ 0 := (hu.map f).ne_zero
  have hp0 : (2 : ZMod p) ≠ 0 := by
    intro h
    have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h
    exact ((Nat.dvd_prime Nat.prime_two).mp hd).elim (Fact.out : p.Prime).ne_one hp2
  have hprod : (u - v) * (u + v) = 0 := by linear_combination he
  by_cases hs : f (u + v) = 0
  · have ht : f (u - v) ≠ 0 := by
      intro ht
      have hh : (2 : ZMod p) * f u = 0 := by
        simp only [map_add] at hs
        simp only [map_sub] at ht
        linear_combination hs + ht
      exact (mul_ne_zero hp0 hu0) hh
    have hv := oddPrimePower_isUnit_of_reduction_ne_zero p k hk (u - v) ht
    right
    exact eq_neg_of_add_eq_zero_left ((hv.mul_right_eq_zero).mp hprod)
  · have hv := oddPrimePower_isUnit_of_reduction_ne_zero p k hk (u + v) hs
    left
    exact sub_eq_zero.mp ((hv.mul_left_eq_zero).mp hprod)
theorem oddPrimePower_quadratic_root_card_le_two (p k : ℕ) [Fact p.Prime]
    (hp2 : p ≠ 2) (hk : 1 ≤ k) (a d : ZMod (p ^ k))
    (ha : IsUnit a) (hd : IsUnit d) :
    (univ.filter fun u : ZMod (p ^ k) ↦ a * u ^ 2 = d).card ≤ 2 := by
  classical
  let s := univ.filter fun u : ZMod (p ^ k) ↦ a * u ^ 2 = d
  by_cases hs : s.Nonempty
  · obtain ⟨v, hv⟩ := hs
    have hv' : a * v ^ 2 = d := (mem_filter.mp hv).2
    have hsub : s ⊆ {v, -v} := by
      intro u hu
      have hu' := (mem_filter.mp hu).2
      have huunit : IsUnit u := by
        have : IsUnit (a * u ^ 2) := hu'.symm ▸ hd
        exact (isUnit_pow_iff (by omega : 2 ≠ 0)).mp (isUnit_of_mul_isUnit_right this)
      have he : u ^ 2 = v ^ 2 := ha.mul_left_cancel (hu'.trans hv'.symm)
      simpa only [mem_insert, mem_singleton] using
        oddPrimePower_sq_eq_sq p k hp2 hk u v huunit he
    exact (card_le_card hsub).trans (card_insert_le _ _ |>.trans (by simp))
  · change s.card ≤ 2
    rw [not_nonempty_iff_eq_empty.mp hs]
    simp
theorem completeKloosterman_odd_even_power_norm_le (p r : ℕ) [Fact p.Prime]
    (hp2 : p ≠ 2) (hr : 1 ≤ r) (a d : ℤ)
    (ha : ¬ (p : ℤ) ∣ a) (hd : ¬ (p : ℤ) ∣ d) :
    ‖completeKloosterman (p ^ r * p ^ r) (a : ZMod (p ^ r * p ^ r)) d‖ ≤
      2 * (p : ℝ) ^ r := by
  have hroot := oddPrimePower_quadratic_root_card_le_two p r hp2 hr
    (a : ZMod (p ^ r)) (d : ZMod (p ^ r))
    (oddPrimePower_intCast_isUnit p r a ha) (oddPrimePower_intCast_isUnit p r d hd)
  have hR : ((univ.filter fun u : ZMod (p ^ r) ↦ (a : ZMod (p ^ r)) * u ^ 2 =
      (d : ZMod (p ^ r))).card : ℝ) ≤ 2 := by exact_mod_cast hroot
  refine (completeKloosterman_square_modulus_norm_le_roots (p ^ r) a d).trans ?_
  simpa only [Nat.cast_pow, mul_comm] using
    mul_le_mul_of_nonneg_left hR (Nat.cast_nonneg (p ^ r) : (0 : ℝ) ≤ (p ^ r : ℕ))
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
end
section
noncomputable section
open Finset
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
theorem oddPrimePower_quadratic_gauss_norm (p : ℕ) [Fact p.Prime]
    (hp2 : p ≠ 2) (A B : ZMod p) (hA : A ≠ 0) :
    ‖∑ x : ZMod p, ZMod.stdAddChar (A * x ^ 2 + B * x)‖ = Real.sqrt (p : ℝ) := by
  classical
  let ψ : AddChar (ZMod p) ℂ := ZMod.stdAddChar
  let S := ∑ x : ZMod p, ψ (A * x ^ 2 + B * x)
  have htwo : (2 : ZMod p) ≠ 0 := by
    intro h
    have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h
    exact ((Nat.dvd_prime Nat.prime_two).mp hd).elim (Fact.out : p.Prime).ne_one hp2
  have hs : S * starRingEnd ℂ S = (p : ℂ) := by
    calc
      _ = ∑ x : ZMod p, ∑ y : ZMod p,
          ψ (A * x ^ 2 + B * x - (A * y ^ 2 + B * y)) := by
        simp only [S, map_sum, sum_mul, mul_sum, sub_eq_add_neg,
          AddChar.map_add_eq_mul, AddChar.map_neg_eq_conj]
        exact sum_comm
      _ = ∑ y : ZMod p, ∑ x : ZMod p,
          ψ (A * (x + y) ^ 2 + B * (x + y) - (A * y ^ 2 + B * y)) := by
        rw [sum_comm]
        apply sum_congr rfl
        intro y _
        exact (Equiv.sum_comp (Equiv.addRight y)
          (fun x ↦ ψ (A * x ^ 2 + B * x - (A * y ^ 2 + B * y)))).symm
      _ = ∑ x : ZMod p, ψ (A * x ^ 2 + B * x) *
          ∑ y : ZMod p, ψ ((2 * A * x) * y) := by
        rw [sum_comm]
        apply sum_congr rfl
        intro x _
        rw [mul_sum]
        apply sum_congr rfl
        intro y _
        rw [← AddChar.map_add_eq_mul]
        congr 1
        ring
      _ = (p : ℂ) := by
        rw [sum_eq_single 0]
        · simp only [mul_zero, zero_mul, zero_pow (by decide : 2 ≠ 0), add_zero,
            AddChar.map_zero_eq_one, sum_const, card_univ, ZMod.card, nsmul_eq_mul,
            mul_one, one_mul]
        · intro x _ hx
          have hzero : ∑ y : ZMod p, ψ ((2 * A * x) * y) = 0 :=
            AddChar.sum_eq_zero_of_ne_one
              (ZMod.isPrimitive_stdAddChar p (mul_ne_zero (mul_ne_zero htwo hA) hx))
          rw [hzero, mul_zero]
        · simp
  have hsq : ‖S‖ ^ 2 = (p : ℝ) := by
    have he := (Complex.mul_conj S).symm.trans hs
    rw [Complex.normSq_eq_norm_sq] at he
    exact_mod_cast he
  apply (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
  rw [Real.sq_sqrt (Nat.cast_nonneg p)]
  exact hsq
theorem oddPrimePower_sum_reduction (q r : ℕ) [NeZero q] [NeZero r]
    (F : ZMod q → ℂ) :
    (∑ x : ZMod (q * r), F (ZMod.castHom (Nat.dvd_mul_right q r) (ZMod q) x)) =
      (r : ℂ) * ∑ y : ZMod q, F y := by
  classical
  let f := ZMod.castHom (Nat.dvd_mul_right q r) (ZMod q)
  calc
    _ = ∑ y : ZMod q, ∑ x ∈ univ.filter (fun x ↦ f x = y), F (f x) :=
      (sum_fiberwise univ f (fun x ↦ F (f x))).symm
    _ = ∑ y : ZMod q, (r : ℂ) * F y := by
      apply sum_congr rfl
      intro y _
      rw [sum_congr rfl (fun x hx ↦ congrArg F (mem_filter.mp hx).2)]
      simp only [sum_const, nsmul_eq_mul, f, zmod_reduction_fiber_card]
    _ = _ := (mul_sum _ _ _).symm
private theorem oddPrimePower_shifted_inverse_product {q : ℕ} (u t : ZMod q)
    (hu : IsUnit u) (ht : t ^ 3 = 0) :
    (u + t) * (u⁻¹ - t * (u⁻¹) ^ 2 + t ^ 2 * (u⁻¹) ^ 3) = 1 := by
  have hi := ZMod.mul_inv_of_unit u hu
  linear_combination (1 - t * u⁻¹ + t ^ 2 * (u⁻¹) ^ 2) * hi + (u⁻¹) ^ 3 * ht
theorem oddPrimePower_isUnit_add_cube_zero {q : ℕ} (u t : ZMod q)
    (ht : t ^ 3 = 0) : IsUnit (u + t) ↔ IsUnit u := by
  have step (v s : ZMod q) (hv : IsUnit v) (hs : s ^ 3 = 0) : IsUnit (v + s) :=
    isUnit_iff_exists_inv.mpr ⟨_, oddPrimePower_shifted_inverse_product v s hv hs⟩
  constructor
  · intro hu
    simpa only [add_neg_cancel_right] using step (u + t) (-t) hu (by
      rw [neg_pow, ht, mul_zero])
  · exact fun hu ↦ step u t hu ht
theorem oddPrimePower_inv_add_cube_zero {q : ℕ} (u t : ZMod q)
    (hu : IsUnit u) (ht : t ^ 3 = 0) :
    (u + t)⁻¹ = u⁻¹ - t * (u⁻¹) ^ 2 + t ^ 2 * (u⁻¹) ^ 3 := by
  have hs := oddPrimePower_shifted_inverse_product u t hu ht
  have hi := ZMod.inv_mul_of_unit (u + t)
    ((oddPrimePower_isUnit_add_cube_zero u t ht).mpr hu)
  calc
    _ = (u + t)⁻¹ * ((u + t) * (u⁻¹ - t * (u⁻¹) ^ 2 + t ^ 2 * (u⁻¹) ^ 3)) := by
      rw [hs, mul_one]
    _ = _ := by rw [← mul_assoc, hi, one_mul]
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
end
section
noncomputable section
open Finset
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
private theorem oddPrimePower_annihilator (q m n : ℕ) [NeZero q] [NeZero m]
    [NeZero n] (hq : q = m * n) (h : m ∣ q) (z : ZMod q) :
    (n : ZMod q) * z = 0 ↔ ZMod.castHom h (ZMod m) z = 0 := by
  subst q
  exact zmod_mul_modulus_eq_zero_iff m n z
theorem oddPrimePower_localization (p m : ℕ) [NeZero p] [NeZero m] (a d : ℤ) :
    completeKloosterman (p * (m * m)) (a : ZMod (p * (m * m))) d =
      ∑ u : ZMod (p * (m * m)),
        if IsUnit u ∧ (a : ZMod m) *
          (ZMod.castHom (show m ∣ p * (m * m) from ⟨p * m, by ring⟩) (ZMod m) u) ^ 2 =
            (d : ZMod m)
        then ZMod.stdAddChar ((a : ZMod (p * (m * m))) * u +
          (d : ZMod (p * (m * m))) * u⁻¹) else 0 := by
  have ht : ((p * m : ℕ) : ZMod (p * (m * m))) ^ 2 = 0 := by
    rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff]
    exact ⟨p, by ring⟩
  rw [completeKloosterman_square_zero_localization _ _ (p * m : ℕ) _ ht]
  simp only [oddPrimePower_annihilator _ m (p * m) (by ring)
    (show m ∣ p * (m * m) from ⟨p * m, by ring⟩),
    map_sub, map_mul, map_pow, map_intCast, sub_eq_zero]
theorem oddPrimePower_layer_cube_zero (p m : ℕ) [NeZero p] [NeZero m]
    (hpm : p ∣ m) : (m : ZMod (p * (m * m))) ^ 3 = 0 := by
  rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff]
  obtain ⟨n, hn⟩ := hpm
  exact ⟨n, by rw [hn]; ring⟩
theorem oddPrimePower_stationary_shift (p m : ℕ) [NeZero p] [NeZero m]
    (hpm : p ∣ m) (a d : ℤ) (u t : ZMod (p * (m * m))) :
    (IsUnit (u + (m : ZMod (p * (m * m))) * t) ∧
      (a : ZMod m) *
        (ZMod.castHom (show m ∣ p * (m * m) from ⟨p * m, by ring⟩) (ZMod m)
          (u + (m : ZMod (p * (m * m))) * t)) ^ 2 = (d : ZMod m)) ↔
    (IsUnit u ∧ (a : ZMod m) *
      (ZMod.castHom (show m ∣ p * (m * m) from ⟨p * m, by ring⟩) (ZMod m) u) ^ 2 =
        (d : ZMod m)) := by
  have ht : ((m : ZMod (p * (m * m))) * t) ^ 3 = 0 := by
    rw [mul_pow, oddPrimePower_layer_cube_zero p m hpm, zero_mul]
  rw [oddPrimePower_isUnit_add_cube_zero _ _ ht]
  simp only [map_add, map_mul, map_natCast, ZMod.natCast_self, zero_mul, add_zero]
theorem oddPrimePower_stationary_linear_coefficient (p m : ℕ) [NeZero p] [NeZero m]
    (a d : ℤ) (u : ZMod (p * (m * m))) (hu : IsUnit u)
    (hs : (a : ZMod m) *
      (ZMod.castHom (show m ∣ p * (m * m) from ⟨p * m, by ring⟩) (ZMod m) u) ^ 2 =
        (d : ZMod m)) :
    ∃ c : ℕ, (a : ZMod (p * (m * m))) - (d : ZMod (p * (m * m))) * (u⁻¹) ^ 2 =
      (m : ZMod (p * (m * m))) * (c : ZMod (p * (m * m))) := by
  let f := ZMod.castHom (show m ∣ p * (m * m) from ⟨p * m, by ring⟩) (ZMod m)
  let L : ZMod (p * (m * m)) := (a : ZMod (p * (m * m))) -
    (d : ZMod (p * (m * m))) * (u⁻¹) ^ 2
  have hi : f u * f u⁻¹ = 1 := by
    rw [← map_mul, ZMod.mul_inv_of_unit u hu, map_one]
  have hL : f L = 0 := by
    simp only [L, map_sub, map_mul, map_pow, map_intCast]
    change (a : ZMod m) * f u ^ 2 = (d : ZMod m) at hs
    linear_combination (f u⁻¹) ^ 2 * hs - (a : ZMod m) * (f u * f u⁻¹ + 1) * hi
  have hval : m ∣ L.val := by
    apply (ZMod.natCast_eq_zero_iff L.val m).mp
    rw [← map_natCast f, ZMod.natCast_zmod_val]
    exact hL
  obtain ⟨c, hc⟩ := hval
  refine ⟨c, ?_⟩
  change L = _
  rw [← ZMod.natCast_zmod_val L, hc, Nat.cast_mul]
theorem oddPrimePower_stationary_phase (p m : ℕ) [NeZero p] [NeZero m]
    (hpm : p ∣ m) (a d : ℤ) (u t : ZMod (p * (m * m))) (hu : IsUnit u)
    (c : ℕ) (hc : (a : ZMod (p * (m * m))) -
      (d : ZMod (p * (m * m))) * (u⁻¹) ^ 2 =
        (m : ZMod (p * (m * m))) * (c : ZMod (p * (m * m)))) :
    ZMod.stdAddChar ((a : ZMod (p * (m * m))) * (u + (m : ZMod (p * (m * m))) * t) +
      (d : ZMod (p * (m * m))) * (u + (m : ZMod (p * (m * m))) * t)⁻¹) =
    ZMod.stdAddChar ((a : ZMod (p * (m * m))) * u +
      (d : ZMod (p * (m * m))) * u⁻¹) *
    ZMod.stdAddChar
      (ZMod.castHom (Nat.dvd_mul_right p (m * m)) (ZMod p)
          ((d : ZMod (p * (m * m))) * (u⁻¹) ^ 3) *
        (ZMod.castHom (Nat.dvd_mul_right p (m * m)) (ZMod p) t) ^ 2 +
      (c : ZMod p) * ZMod.castHom (Nat.dvd_mul_right p (m * m)) (ZMod p) t) := by
  have ht : ((m : ZMod (p * (m * m))) * t) ^ 3 = 0 := by
    rw [mul_pow, oddPrimePower_layer_cube_zero p m hpm, zero_mul]
  rw [oddPrimePower_inv_add_cube_zero u _ hu ht]
  have he :
      (a : ZMod (p * (m * m))) * (u + (m : ZMod (p * (m * m))) * t) +
        (d : ZMod (p * (m * m))) *
          (u⁻¹ - ((m : ZMod (p * (m * m))) * t) * (u⁻¹) ^ 2 +
            ((m : ZMod (p * (m * m))) * t) ^ 2 * (u⁻¹) ^ 3) =
      ((a : ZMod (p * (m * m))) * u + (d : ZMod (p * (m * m))) * u⁻¹) +
        ((m * m : ℕ) : ZMod (p * (m * m))) *
          ((d : ZMod (p * (m * m))) * (u⁻¹) ^ 3 * t ^ 2 +
            (c : ZMod (p * (m * m))) * t) := by
    push_cast
    linear_combination (m : ZMod (p * (m * m))) * t * hc
  rw [he, AddChar.map_add_eq_mul, stdAddChar_mul_modulus_cast]
  simp only [map_add, map_mul, map_pow, map_natCast]
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
end
section
noncomputable section
open Finset
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
theorem oddPrimePower_stationary_orbit_norm (p m : ℕ) [Fact p.Prime] [NeZero m]
    (hp2 : p ≠ 2) (hpm : p ∣ m) (a d : ℤ) (hd : ¬ (p : ℤ) ∣ d)
    (u : ZMod (p * (m * m))) (hu : IsUnit u)
    (hs : (a : ZMod m) *
      (ZMod.castHom (show m ∣ p * (m * m) from ⟨p * m, by ring⟩) (ZMod m) u) ^ 2 =
        (d : ZMod m)) :
    ‖∑ t : ZMod (p * (m * m)),
      ZMod.stdAddChar ((a : ZMod (p * (m * m))) *
        (u + (m : ZMod (p * (m * m))) * t) +
        (d : ZMod (p * (m * m))) * (u + (m : ZMod (p * (m * m))) * t)⁻¹)‖ =
      ((m * m : ℕ) : ℝ) * Real.sqrt (p : ℝ) := by
  obtain ⟨c, hc⟩ := oddPrimePower_stationary_linear_coefficient p m a d u hu hs
  let f := ZMod.castHom (Nat.dvd_mul_right p (m * m)) (ZMod p)
  let A : ZMod p := f ((d : ZMod (p * (m * m))) * (u⁻¹) ^ 3)
  have hui : IsUnit u⁻¹ := by
    obtain ⟨v, rfl⟩ := hu
    simpa only [ZMod.inv_coe_unit] using (v⁻¹).isUnit
  have hA : A ≠ 0 := by
    simp only [A, map_mul, map_pow, map_intCast]
    exact mul_ne_zero
      (fun h ↦ hd ((ZMod.intCast_zmod_eq_zero_iff_dvd d p).mp h))
      (pow_ne_zero _ ((hui.map f).ne_zero))
  simp_rw [oddPrimePower_stationary_phase p m hpm a d u _ hu c hc]
  change ‖∑ t : ZMod (p * (m * m)),
    ZMod.stdAddChar ((a : ZMod (p * (m * m))) * u +
      (d : ZMod (p * (m * m))) * u⁻¹) *
    ZMod.stdAddChar (A * f t ^ 2 + (c : ZMod p) * f t)‖ = _
  rw [← mul_sum, oddPrimePower_sum_reduction p (m * m)
    (fun t ↦ ZMod.stdAddChar (A * t ^ 2 + (c : ZMod p) * t))]
  rw [norm_mul, stdAddChar_norm, one_mul, norm_mul, Complex.norm_natCast,
    oddPrimePower_quadratic_gauss_norm p hp2 A (c : ZMod p) hA]
private theorem oddPrimePower_preimage_card (q m n : ℕ) [NeZero q] [NeZero m]
    [NeZero n] (hq : q = m * n) (h : m ∣ q) (s : Finset (ZMod m)) :
    (univ.filter fun u : ZMod q ↦ ZMod.castHom h (ZMod m) u ∈ s).card = s.card * n := by
  subst q
  exact zmod_reduction_preimage_card m n s
theorem completeKloosterman_odd_square_layer_norm_le_roots (p m : ℕ)
    [Fact p.Prime] [NeZero m] (hp2 : p ≠ 2) (hpm : p ∣ m)
    (a d : ℤ) (hd : ¬ (p : ℤ) ∣ d) :
    ‖completeKloosterman (p * (m * m)) (a : ZMod (p * (m * m))) d‖ ≤
      (m : ℝ) * Real.sqrt (p : ℝ) *
        ((univ.filter fun v : ZMod m ↦ (a : ZMod m) * v ^ 2 = (d : ZMod m)).card : ℝ) := by
  classical
  let q := p * (m * m)
  let f := ZMod.castHom (show m ∣ q from ⟨p * m, by dsimp [q]; ring⟩) (ZMod m)
  let S : ZMod q → Prop := fun u ↦ IsUnit u ∧ (a : ZMod m) * f u ^ 2 = (d : ZMod m)
  let F : ZMod q → ℂ := fun u ↦ if S u then
    ZMod.stdAddChar ((a : ZMod q) * u + (d : ZMod q) * u⁻¹) else 0
  let R := univ.filter fun v : ZMod m ↦ (a : ZMod m) * v ^ 2 = (d : ZMod m)
  have hloc : completeKloosterman q (a : ZMod q) d = ∑ u, F u :=
    oddPrimePower_localization p m a d
  have hS (u t : ZMod q) : S (u + (m : ZMod q) * t) ↔ S u :=
    oddPrimePower_stationary_shift p m hpm a d u t
  have horbit (u : ZMod q) :
      ‖∑ t : ZMod q, F (u + (m : ZMod q) * t)‖ =
        if S u then ((m * m : ℕ) : ℝ) * Real.sqrt (p : ℝ) else 0 := by
    simp only [F, hS]
    by_cases hu : S u
    · simp only [hu, if_true]
      exact oddPrimePower_stationary_orbit_norm p m hp2 hpm a d hd u hu.1 hu.2
    · simp only [hu, if_false, sum_const_zero, norm_zero]
  have havg : (q : ℂ) * completeKloosterman q (a : ZMod q) d =
      ∑ u : ZMod q, ∑ t : ZMod q, F (u + (m : ZMod q) * t) := by
    have ht (t : ZMod q) :
        ∑ u : ZMod q, F (u + (m : ZMod q) * t) =
          completeKloosterman q (a : ZMod q) d :=
      (Equiv.sum_comp (Equiv.addRight ((m : ZMod q) * t)) F).trans hloc.symm
    rw [sum_comm]
    simp only [ht, sum_const, card_univ, ZMod.card, nsmul_eq_mul]
  have hN : (q : ℝ) * ‖completeKloosterman q (a : ZMod q) d‖ ≤
      ((univ.filter S).card : ℝ) * (((m * m : ℕ) : ℝ) * Real.sqrt (p : ℝ)) := by
    have hn := norm_sum_le univ (fun u : ZMod q ↦ ∑ t : ZMod q,
      F (u + (m : ZMod q) * t))
    rw [← havg, norm_mul, Complex.norm_natCast] at hn
    simp_rw [horbit] at hn
    have he : (∑ u : ZMod q,
        if S u then ((m * m : ℕ) : ℝ) * Real.sqrt (p : ℝ) else 0) =
        ((univ.filter S).card : ℝ) * (((m * m : ℕ) : ℝ) * Real.sqrt (p : ℝ)) := by
      calc
        _ = (∑ u : ZMod q, if S u then (1 : ℝ) else 0) *
            (((m * m : ℕ) : ℝ) * Real.sqrt (p : ℝ)) := by
          rw [sum_mul]
          apply sum_congr rfl
          intro u _
          split_ifs <;> simp
        _ = _ := by rw [sum_boole]
    exact hn.trans_eq he
  have hcard : (univ.filter S).card ≤ R.card * (p * m) := by
    calc
      _ ≤ (univ.filter fun u : ZMod q ↦ f u ∈ R).card := by
        apply card_le_card
        intro u hu
        simp only [mem_filter, mem_univ, true_and, S, R] at hu ⊢
        exact hu.2
      _ = _ := oddPrimePower_preimage_card q m (p * m) (by dsimp [q]; ring) _ R
  have hbound : (q : ℝ) * ‖completeKloosterman q (a : ZMod q) d‖ ≤
      (q : ℝ) * ((m : ℝ) * Real.sqrt (p : ℝ) * (R.card : ℝ)) := by
    calc
      _ ≤ ((univ.filter S).card : ℝ) *
          (((m * m : ℕ) : ℝ) * Real.sqrt (p : ℝ)) := hN
      _ ≤ ((R.card * (p * m) : ℕ) : ℝ) *
          (((m * m : ℕ) : ℝ) * Real.sqrt (p : ℝ)) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
      _ = _ := by dsimp [q]; push_cast; ring
  exact le_of_mul_le_mul_left hbound (show (0 : ℝ) < q by exact_mod_cast (NeZero.pos q))
theorem completeKloosterman_odd_odd_power_norm_le (p r : ℕ) [Fact p.Prime]
    (hp2 : p ≠ 2) (hr : 1 ≤ r) (a d : ℤ)
    (ha : ¬ (p : ℤ) ∣ a) (hd : ¬ (p : ℤ) ∣ d) :
    ‖completeKloosterman (p * (p ^ r * p ^ r)) (a : ZMod (p * (p ^ r * p ^ r))) d‖ ≤
      2 * (p : ℝ) ^ r * Real.sqrt (p : ℝ) := by
  have hroot := oddPrimePower_quadratic_root_card_le_two p r hp2 hr
    (a : ZMod (p ^ r)) (d : ZMod (p ^ r))
    (oddPrimePower_intCast_isUnit p r a ha) (oddPrimePower_intCast_isUnit p r d hd)
  have hR : ((univ.filter fun u : ZMod (p ^ r) ↦ (a : ZMod (p ^ r)) * u ^ 2 =
      (d : ZMod (p ^ r))).card : ℝ) ≤ 2 := by exact_mod_cast hroot
  refine (completeKloosterman_odd_square_layer_norm_le_roots p (p ^ r) hp2
    (dvd_pow_self p (by omega)) a d hd).trans ?_
  calc
    _ ≤ ((p ^ r : ℕ) : ℝ) * Real.sqrt (p : ℝ) * 2 :=
      mul_le_mul_of_nonneg_left hR (by positivity)
    _ = _ := by push_cast; ring
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
end
section
noncomputable section
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open Polynomial
theorem stepanov_pow_dvd_hasseDeriv_mul_pow
    {R : Type*} [CommRing R] (f g : R[X]) (n k : ℕ) :
    f ^ (n - k) ∣ hasseDeriv k (g * f ^ n) := by
  induction n generalizing k with
  | zero => simp
  | succ n ih =>
      by_cases hkn : n + 1 ≤ k
      · simp [Nat.sub_eq_zero_of_le hkn]
      have hkn' : k ≤ n := by omega
      rw [pow_succ, ← mul_assoc, hasseDeriv_mul]
      apply Finset.dvd_sum
      intro ij hij
      have hij' : ij.1 + ij.2 = k := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
      by_cases hj : ij.2 = 0
      · have hi : ij.1 = k := by omega
        simp only [hj, hi, hasseDeriv_zero, LinearMap.id_apply]
        have he : n + 1 - k = (n - k) + 1 := by omega
        rw [he, pow_succ]
        exact mul_dvd_mul_right (ih k) f
      · have he : n + 1 - k ≤ n - ij.1 := by omega
        exact dvd_mul_of_dvd_left ((pow_dvd_pow f he).trans (ih ij.1)) _
variable {F : Type*} [Field F]
private theorem stepanov_hasse_div_mul (f : F[X]) (hf : f ≠ 0)
    (n k : ℕ) (g : F[X]) :
    (hasseDeriv k (g * f ^ n) / f ^ (n - k)) * f ^ (n - k) =
      hasseDeriv k (g * f ^ n) := by
  rw [mul_comm]
  exact EuclideanDomain.mul_div_cancel' (pow_ne_zero _ hf)
    (stepanov_pow_dvd_hasseDeriv_mul_pow f g n k)
def stepanovHasseOperator (f : F[X]) (hf : f ≠ 0) (n k : ℕ) :
    F[X] →ₗ[F] F[X] where
  toFun g := hasseDeriv k (g * f ^ n) / f ^ (n - k)
  map_add' g h := by
    apply mul_right_cancel₀ (pow_ne_zero (n - k) hf)
    rw [stepanov_hasse_div_mul f hf]
    simp only [add_mul, stepanov_hasse_div_mul f hf, map_add]
  map_smul' c g := by
    apply mul_right_cancel₀ (pow_ne_zero (n - k) hf)
    rw [stepanov_hasse_div_mul f hf]
    simp only [RingHom.id_apply, smul_mul_assoc, stepanov_hasse_div_mul f hf, map_smul]
theorem stepanovHasseOperator_spec (f : F[X]) (hf : f ≠ 0)
    (n k : ℕ) (g : F[X]) :
    hasseDeriv k (g * f ^ n) =
      stepanovHasseOperator f hf n k g * f ^ (n - k) :=
  (stepanov_hasse_div_mul f hf n k g).symm
theorem stepanovHasseOperator_natDegree_le (f : F[X]) (hf : f ≠ 0)
    (n k : ℕ) (hkn : k ≤ n) (hm : 1 ≤ f.natDegree) (g : F[X]) :
    (stepanovHasseOperator f hf n k g).natDegree ≤
      g.natDegree + k * (f.natDegree - 1) := by
  by_cases hq : stepanovHasseOperator f hf n k g = 0
  · simp only [hq, natDegree_zero, zero_le]
  have hg : g ≠ 0 := by
    intro hg
    apply hq
    rw [hg, map_zero]
  have hd := natDegree_hasseDeriv_le (g * f ^ n) k
  rw [stepanovHasseOperator_spec f hf n k g,
    natDegree_mul hq (pow_ne_zero _ hf),
    natDegree_mul hg (pow_ne_zero _ hf), natDegree_pow, natDegree_pow] at hd
  have hkm : k ≤ g.natDegree + n * f.natDegree := by nlinarith
  have hnm : (n - k) * f.natDegree + k * f.natDegree = n * f.natDegree := by
    rw [← add_mul, Nat.sub_add_cancel hkn]
  have hkm' : k * (f.natDegree - 1) + k = k * f.natDegree := by
    calc
      k * (f.natDegree - 1) + k = k * ((f.natDegree - 1) + 1) := by ring
      _ = k * f.natDegree := by rw [Nat.sub_add_cancel hm]
  have hsub := Nat.sub_add_cancel hkm
  omega
theorem stepanovHasseOperator_degree_lt (f : F[X]) (hf : f ≠ 0)
    (n k B : ℕ) (hkn : k ≤ n) (hm : 1 ≤ f.natDegree)
    (g : F[X]) (hg : g.degree < (B : WithBot ℕ)) :
    (stepanovHasseOperator f hf n k g).degree <
      ((B + k * (f.natDegree - 1) : ℕ) : WithBot ℕ) := by
  by_cases hq : stepanovHasseOperator f hf n k g = 0
  · rw [hq, degree_zero]
    exact WithBot.bot_lt_coe _
  have hg0 : g ≠ 0 := by
    intro hg0
    apply hq
    rw [hg0, map_zero]
  rw [degree_eq_natDegree hg0] at hg
  rw [degree_eq_natDegree hq]
  exact_mod_cast lt_of_le_of_lt
    (stepanovHasseOperator_natDegree_le f hf n k hkn hm g)
    (Nat.add_lt_add_right (WithBot.coe_lt_coe.mp hg) _)
theorem stepanov_hasse_vanishing_iff_pow_dvd
    {R : Type*} [CommRing R] (h : R[X]) (x : R) (ell : ℕ) :
    (∀ k < ell, (hasseDeriv k h).eval x = 0) ↔
      (X - C x) ^ ell ∣ h := by
  rw [X_sub_C_pow_dvd_iff, X_pow_dvd_iff]
  simp only [← taylor_apply, taylor_coeff]
theorem stepanov_sum_rootMultiplicity_le (h : F[X]) (s : Finset F) :
    ∑ x ∈ s, h.rootMultiplicity x ≤ h.natDegree := by
  classical
  calc
    ∑ x ∈ s, h.rootMultiplicity x = ∑ x ∈ s, h.roots.count x := by
      simp only [count_roots]
    _ ≤ ∑ x ∈ s ∪ h.roots.toFinset, h.roots.count x :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
        (by intros; exact Nat.zero_le _)
    _ = ∑ x ∈ h.roots.toFinset, h.roots.count x := by
      symm
      apply Finset.sum_subset Finset.subset_union_right
      intro x _ hx
      exact Multiset.count_eq_zero.mpr (by simpa only [Multiset.mem_toFinset] using hx)
    _ = h.roots.card := Multiset.toFinset_sum_count_eq _
    _ ≤ h.natDegree := card_roots' h
theorem stepanov_sum_hasse_orders_le (h : F[X]) (hh : h ≠ 0)
    (s : Finset F) (orders : F → ℕ)
    (hv : ∀ x ∈ s, ∀ k < orders x, (hasseDeriv k h).eval x = 0) :
    ∑ x ∈ s, orders x ≤ h.natDegree := by
  calc
    ∑ x ∈ s, orders x ≤ ∑ x ∈ s, h.rootMultiplicity x := by
      apply Finset.sum_le_sum
      intro x hx
      exact (le_rootMultiplicity_iff hh).mpr
        ((stepanov_hasse_vanishing_iff_pow_dvd h x (orders x)).mp (hv x hx))
    _ ≤ h.natDegree := stepanov_sum_rootMultiplicity_le h s
theorem stepanov_card_mul_hasse_order_le (h : F[X]) (hh : h ≠ 0)
    (s : Finset F) (ell : ℕ)
    (hv : ∀ x ∈ s, ∀ k < ell, (hasseDeriv k h).eval x = 0) :
    s.card * ell ≤ h.natDegree := by
  simpa using
    stepanov_sum_hasse_orders_le h hh s (fun _ ↦ ell) hv
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
end
section
noncomputable section
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open Polynomial Finset Module
variable {F : Type*} [Field F]
def stepanovConstraint (f : F[X]) (hf : f ≠ 0) (ell e : ℕ) (a : F)
    (k : ℕ) {J : ℕ} (r s : Fin J → F[X]) : F[X] :=
  ∑ j, (stepanovHasseOperator f hf ell k (r j) +
    a • stepanovHasseOperator f hf (ell + e) k (s j)) * X ^ j.val
theorem stepanovConstraint_degree_lt (f : F[X]) (hf : f ≠ 0)
    (ell e B J k : ℕ) (a : F) (hk : k ≤ ell) (hm : 1 ≤ f.natDegree)
    (hJ : 0 < J) (r s : Fin J → F[X])
    (hr : ∀ j, (r j).degree < (B : WithBot ℕ))
    (hs : ∀ j, (s j).degree < (B : WithBot ℕ)) :
    (stepanovConstraint f hf ell e a k r s).degree <
      ((B + k * (f.natDegree - 1) + (J - 1) : ℕ) : WithBot ℕ) := by
  apply mem_degreeLT.mp
  apply Submodule.sum_mem
  intro j _
  apply mem_degreeLT.mpr
  rw [degree_mul_X_pow]
  have hr' := stepanovHasseOperator_degree_lt f hf ell k B hk hm (r j) (hr j)
  have hs' := stepanovHasseOperator_degree_lt f hf (ell + e) k B
    (by omega) hm (s j) (hs j)
  have hd := (degree_add_le _ _).trans_lt
    (max_lt hr' ((degree_smul_le a _).trans_lt hs'))
  calc
    _ < ((B + k * (f.natDegree - 1) : ℕ) : WithBot ℕ) + (j.val : WithBot ℕ) :=
      WithBot.add_lt_add_right (by simp) hd
    _ ≤ _ := by
      rw [← Nat.cast_add]
      exact_mod_cast Nat.add_le_add_left (show j.val ≤ J - 1 by omega) _
abbrev StepanovCoefficients (F : Type*) [Field F] (J B : ℕ) :=
  Fin J → degreeLT F B × degreeLT F B
def stepanovConstraintMap (f : F[X]) (hf : f ≠ 0)
    (ell e B J : ℕ) (a : F) (hm : 1 ≤ f.natDegree) (hJ : 0 < J) :
    StepanovCoefficients F J B →ₗ[F]
      (k : Fin ell) → degreeLT F (B + k.val * (f.natDegree - 1) + (J - 1)) where
  toFun v k := ⟨stepanovConstraint f hf ell e a k.val
      (fun j => (v j).1) (fun j => (v j).2),
    mem_degreeLT.mpr (stepanovConstraint_degree_lt f hf ell e B J k.val a
      (Nat.le_of_lt k.is_lt) hm hJ _ _
      (fun j => mem_degreeLT.mp (v j).1.property)
      (fun j => mem_degreeLT.mp (v j).2.property))⟩
  map_add' v w := by
    funext k
    apply Subtype.ext
    simp only [stepanovConstraint, Pi.add_apply, Prod.fst_add, Prod.snd_add,
      Submodule.coe_add, map_add, smul_add, add_mul, ← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    ring
  map_smul' c v := by
    funext k
    apply Subtype.ext
    simp only [stepanovConstraint, Pi.smul_apply, Prod.smul_fst, Prod.smul_snd,
      Submodule.coe_smul, map_smul, RingHom.id_apply,
      Finset.smul_sum, smul_comm a c]
    apply sum_congr rfl
    intro j _
    rw [← smul_mul_assoc, smul_add]
theorem stepanovCoefficients_finrank (J B : ℕ) :
    finrank F (StepanovCoefficients F J B) = 2 * J * B := by
  have hB : finrank F (degreeLT F B) = B := by
    simpa using (finrank_eq_card_basis (degreeLT.basis F B))
  simp only [StepanovCoefficients, finrank_pi_fintype, finrank_prod, hB, sum_const,
    card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_cast
  ring
theorem stepanovConstraints_finrank (ell B J m : ℕ) :
    finrank F ((k : Fin ell) → degreeLT F (B + k.val * (m - 1) + (J - 1))) =
      ∑ k : Fin ell, (B + k.val * (m - 1) + (J - 1)) := by
  rw [finrank_pi_fintype]
  apply sum_congr rfl
  intro k _
  simpa using (finrank_eq_card_basis
    (degreeLT.basis F (B + k.val * (m - 1) + (J - 1))))
theorem stepanov_exists_coefficients (f : F[X]) (hf : f ≠ 0)
    (ell e B J : ℕ) (a : F) (hm : 1 ≤ f.natDegree) (hJ : 0 < J)
    (hcount : (∑ k : Fin ell, (B + k.val * (f.natDegree - 1) + (J - 1))) <
      2 * J * B) :
    ∃ r s : Fin J → F[X],
      (∀ j, (r j).degree < (B : WithBot ℕ)) ∧
      (∀ j, (s j).degree < (B : WithBot ℕ)) ∧
      (∃ j, r j ≠ 0 ∨ s j ≠ 0) ∧
      ∀ k < ell, stepanovConstraint f hf ell e a k r s = 0 := by
  classical
  let L := stepanovConstraintMap f hf ell e B J a hm hJ
  have hn : ¬ Function.Injective L := by
    intro hi
    have hd := LinearMap.finrank_le_finrank_of_injective hi
    rw [stepanovCoefficients_finrank, stepanovConstraints_finrank] at hd
    exact (not_lt_of_ge hd) hcount
  have hex : ∃ v, L v = 0 ∧ v ≠ 0 := by
    by_contra h
    apply hn
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    by_contra hv'
    exact h ⟨v, hv, hv'⟩
  obtain ⟨v, hv, hv0⟩ := hex
  refine ⟨(fun j => (v j).1), (fun j => (v j).2),
    (fun j => mem_degreeLT.mp (v j).1.property),
    (fun j => mem_degreeLT.mp (v j).2.property), ?_, ?_⟩
  · by_contra hn
    apply hv0
    funext j
    apply Prod.ext <;> apply Subtype.ext
    · by_contra h
      exact hn ⟨j, Or.inl h⟩
    · by_contra h
      exact hn ⟨j, Or.inr h⟩
  · intro k hk
    have he := congrArg (fun w => ((w ⟨k, hk⟩ :
      degreeLT F (B + k * (f.natDegree - 1) + (J - 1))) : F[X])) hv
    exact he
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
end
section
noncomputable section
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open Polynomial
variable {F : Type*} [Field F]
private theorem stepanov_isSquare_of_sq_mul_eq_sq
    {K : Type*} [Field K] (f r t : K[X]) (hr : r ≠ 0)
    (h : r ^ 2 * f = t ^ 2) : IsSquare f := by
  have hdiv : r ^ 2 ∣ t ^ 2 := ⟨f, h.symm⟩
  obtain ⟨u, hu⟩ :=
    (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide : 2 ≠ 0)).mp hdiv
  refine ⟨u, ?_⟩
  apply mul_left_cancel₀ (pow_ne_zero 2 hr)
  rw [h, hu]
  ring
theorem stepanov_sq_mul_eq_const_mul_sq
    (f r s : F[X]) (c : F) (hc : c ≠ 0)
    (hf : ¬ IsSquare (f.map (algebraMap F (AlgebraicClosure F))))
    (h : r ^ 2 * f = s ^ 2 * C c) : r = 0 ∧ s = 0 := by
  have hr : r = 0 := by
    by_contra hr
    obtain ⟨a, ha⟩ :=
      IsAlgClosed.exists_pow_nat_eq (algebraMap F (AlgebraicClosure F) c)
        (by decide : 0 < 2)
    apply hf
    apply stepanov_isSquare_of_sq_mul_eq_sq
      (f.map (algebraMap F (AlgebraicClosure F)))
      (r.map (algebraMap F (AlgebraicClosure F)))
      (s.map (algebraMap F (AlgebraicClosure F)) * C a)
      (by simpa using hr)
    have hm := congrArg (Polynomial.map (algebraMap F (AlgebraicClosure F))) h
    simpa only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C,
      mul_pow, ← C_pow, ha] using hm
  refine ⟨hr, ?_⟩
  rw [hr, zero_pow (by decide : 2 ≠ 0), zero_mul] at h
  have hs : s ^ 2 = 0 := (mul_eq_zero.mp h.symm).resolve_right (by simpa using hc)
  by_contra hs0
  exact pow_ne_zero 2 hs0 hs
variable [Fintype F]
theorem stepanov_X_card_dvd_pow_sub_const (f : F[X]) :
    X ^ Fintype.card F ∣ f ^ Fintype.card F - C (f.eval 0) := by
  obtain ⟨p, hp, n, hprime, hcard⟩ := FiniteField.card' F
  let : CharP F p := hp
  let : Fact p.Prime := ⟨hprime⟩
  have hd : (X : F[X]) ∣ f - C (f.eval 0) := by
    rw [X_dvd_iff]
    simp [coeff_zero_eq_eval_zero]
  have hpow := pow_dvd_pow_of_dvd hd (Fintype.card F)
  have he : (f - C (f.eval 0)) ^ Fintype.card F =
      f ^ Fintype.card F - C (f.eval 0) := by
    rw [hcard, sub_pow_char_pow, ← C_pow, ← hcard, FiniteField.pow_card]
  rwa [he] at hpow
omit [Fintype F] in
private theorem stepanov_natDegree_le_pred {r : F[X]} {B : ℕ}
    (hr : r.degree < (B : WithBot ℕ)) : r.natDegree ≤ B - 1 := by
  by_cases hzero : r = 0
  · simp [hzero]
  rw [degree_eq_natDegree hzero] at hr
  have hr' : r.natDegree < B := by exact_mod_cast hr
  omega
theorem stepanov_block_eq_zero_of_X_card_dvd
    (f r s : F[X]) (B : ℕ)
    (hq : Odd (Fintype.card F)) (hf0 : f.eval 0 ≠ 0)
    (hf : ¬ IsSquare (f.map (algebraMap F (AlgebraicClosure F))))
    (hr : r.degree < (B : WithBot ℕ)) (hs : s.degree < (B : WithBot ℕ))
    (hB : 2 * (B - 1) + f.natDegree < Fintype.card F)
    (hdiv : X ^ Fintype.card F ∣ r + s * f ^ ((Fintype.card F - 1) / 2)) :
    r = 0 ∧ s = 0 := by
  have he : 2 * ((Fintype.card F - 1) / 2) + 1 = Fintype.card F := by
    obtain ⟨k, hk⟩ := hq
    omega
  have hp : (f ^ ((Fintype.card F - 1) / 2)) ^ 2 * f =
      f ^ Fintype.card F := by
    rw [← pow_mul, ← pow_succ]
    congr 1
    omega
  have hd₁ : X ^ Fintype.card F ∣ r ^ 2 * f - s ^ 2 * f ^ Fintype.card F := by
    have hd := dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left hdiv (r - s * f ^ ((Fintype.card F - 1) / 2))) f
    convert hd using 1
    rw [← hp]
    ring
  have hd₂ := dvd_mul_of_dvd_right (stepanov_X_card_dvd_pow_sub_const f) (s ^ 2)
  have hd : X ^ Fintype.card F ∣ r ^ 2 * f - s ^ 2 * C (f.eval 0) := by
    convert dvd_add hd₁ hd₂ using 1
    ring
  have hrB := stepanov_natDegree_le_pred hr
  have hsB := stepanov_natDegree_le_pred hs
  have hdr : (r ^ 2 * f).natDegree ≤ 2 * (B - 1) + f.natDegree := by
    calc
      _ ≤ (r ^ 2).natDegree + f.natDegree := natDegree_mul_le
      _ ≤ _ := by rw [natDegree_pow]; omega
  have hds : (s ^ 2 * C (f.eval 0)).natDegree ≤ 2 * (B - 1) + f.natDegree := by
    calc
      _ ≤ (s ^ 2).natDegree + (C (f.eval 0)).natDegree := natDegree_mul_le
      _ ≤ _ := by rw [natDegree_pow, natDegree_C]; omega
  have hz : r ^ 2 * f - s ^ 2 * C (f.eval 0) = 0 := by
    apply eq_zero_of_dvd_of_natDegree_lt hd
    rw [natDegree_X_pow]
    exact lt_of_le_of_lt
      ((natDegree_sub_le _ _).trans (max_le hdr hds)) hB
  exact stepanov_sq_mul_eq_const_mul_sq f r s (f.eval 0) hf0 hf (sub_eq_zero.mp hz)
def stepanovAnsatz (f : F[X]) {J : ℕ} (r s : Fin J → F[X]) : F[X] :=
  ∑ j : Fin J,
    (r j + s j * f ^ ((Fintype.card F - 1) / 2)) * X ^ (j.val * Fintype.card F)
private theorem stepanovAnsatz_succ (f : F[X]) {J : ℕ}
    (r s : Fin (J + 1) → F[X]) :
    stepanovAnsatz f r s =
      r 0 + s 0 * f ^ ((Fintype.card F - 1) / 2) +
        stepanovAnsatz f (fun j : Fin J => r j.succ) (fun j : Fin J => s j.succ) *
          X ^ Fintype.card F := by
  simp [stepanovAnsatz, Fin.sum_univ_succ, Nat.add_mul, pow_add, Finset.sum_mul,
    mul_assoc]
theorem stepanovAnsatz_coefficients_eq_zero
    (f : F[X]) {J B : ℕ} (r s : Fin J → F[X])
    (hq : Odd (Fintype.card F)) (hf0 : f.eval 0 ≠ 0)
    (hf : ¬ IsSquare (f.map (algebraMap F (AlgebraicClosure F))))
    (hr : ∀ j, (r j).degree < (B : WithBot ℕ))
    (hs : ∀ j, (s j).degree < (B : WithBot ℕ))
    (hB : 2 * (B - 1) + f.natDegree < Fintype.card F)
    (hz : stepanovAnsatz f r s = 0) : ∀ j, r j = 0 ∧ s j = 0 := by
  induction J with
  | zero => intro j; exact Fin.elim0 j
  | succ J ih =>
      rw [stepanovAnsatz_succ] at hz
      have hdiv : X ^ Fintype.card F ∣
          r 0 + s 0 * f ^ ((Fintype.card F - 1) / 2) := by
        rw [eq_neg_of_add_eq_zero_left hz]
        exact dvd_neg.mpr (dvd_mul_left _ _)
      have hzero := stepanov_block_eq_zero_of_X_card_dvd
        f (r 0) (s 0) B hq hf0 hf (hr 0) (hs 0) hB hdiv
      have htail :
          stepanovAnsatz f (fun j : Fin J => r j.succ) (fun j : Fin J => s j.succ) = 0 := by
        have ht :
            stepanovAnsatz f (fun j : Fin J => r j.succ) (fun j : Fin J => s j.succ) *
              X ^ Fintype.card F = 0 := by
          simpa only [hzero.1, hzero.2, zero_mul, zero_add] using hz
        exact (mul_eq_zero.mp ht).resolve_right (pow_ne_zero _ X_ne_zero)
      have ht := ih (fun j : Fin J => r j.succ) (fun j : Fin J => s j.succ)
        (fun j => hr j.succ) (fun j => hs j.succ) htail
      intro j
      exact Fin.cases hzero (fun i => ht i) j
theorem stepanovAnsatz_ne_zero
    (f : F[X]) {J B : ℕ} (r s : Fin J → F[X])
    (hq : Odd (Fintype.card F)) (hf0 : f.eval 0 ≠ 0)
    (hf : ¬ IsSquare (f.map (algebraMap F (AlgebraicClosure F))))
    (hr : ∀ j, (r j).degree < (B : WithBot ℕ))
    (hs : ∀ j, (s j).degree < (B : WithBot ℕ))
    (hB : 2 * (B - 1) + f.natDegree < Fintype.card F)
    (hne : ∃ j, r j ≠ 0 ∨ s j ≠ 0) : stepanovAnsatz f r s ≠ 0 := by
  intro hz
  have hall := stepanovAnsatz_coefficients_eq_zero f r s hq hf0 hf hr hs hB hz
  obtain ⟨j, hj⟩ := hne
  exact hj.elim (fun h => h (hall j).1) (fun h => h (hall j).2)
theorem stepanov_pow_mul_ansatz_ne_zero
    (f : F[X]) (ell : ℕ) {J B : ℕ} (r s : Fin J → F[X])
    (hq : Odd (Fintype.card F)) (hf0 : f.eval 0 ≠ 0)
    (hf : ¬ IsSquare (f.map (algebraMap F (AlgebraicClosure F))))
    (hr : ∀ j, (r j).degree < (B : WithBot ℕ))
    (hs : ∀ j, (s j).degree < (B : WithBot ℕ))
    (hB : 2 * (B - 1) + f.natDegree < Fintype.card F)
    (hne : ∃ j, r j ≠ 0 ∨ s j ≠ 0) :
    f ^ ell * stepanovAnsatz f r s ≠ 0 := by
  have hfne : f ≠ 0 := by
    intro hz
    apply hf0
    simp [hz]
  exact mul_ne_zero (pow_ne_zero ell hfne)
    (stepanovAnsatz_ne_zero f r s hq hf0 hf hr hs hB hne)
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
end
section
noncomputable section
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open Polynomial
variable {F : Type*} [Field F] [Fintype F]
theorem stepanov_hasseDeriv_X_card_mul (j k : ℕ)
    (hk : 0 < k) (hkq : k < Fintype.card F) :
    hasseDeriv k ((X : F[X]) ^ (j * Fintype.card F)) = 0 := by
  have hd := stepanov_X_card_dvd_pow_sub_const (((X : F[X]) + C 1) ^ j)
  have hc := (X_pow_dvd_iff.mp hd) k hkq
  have ht : (taylor (1 : F) (X ^ (j * Fintype.card F))).coeff k = 0 := by
    simpa [taylor_X_pow, pow_mul, coeff_sub, coeff_C, coeff_one, Nat.ne_of_gt hk]
      using hc
  have hchoose : ((j * Fintype.card F).choose k : F) = 0 := by
    rw [taylor_coeff, X_pow_eq_monomial, hasseDeriv_monomial] at ht
    simpa using ht
  rw [X_pow_eq_monomial, hasseDeriv_monomial, hchoose, zero_mul, monomial_zero_right]
theorem stepanov_hasseDeriv_mul_X_card_mul (g : F[X]) (j k : ℕ)
    (hkq : k < Fintype.card F) :
    hasseDeriv k (g * X ^ (j * Fintype.card F)) =
      hasseDeriv k g * X ^ (j * Fintype.card F) := by
  classical
  rw [hasseDeriv_mul, Finset.sum_eq_single (k, 0)]
  · simp
  · intro ij hij hne
    have hij' := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
    have hj : 0 < ij.2 := by
      by_contra hn
      have hz : ij.2 = 0 := by omega
      apply hne
      apply Prod.ext <;> simp_all
    rw [stepanov_hasseDeriv_X_card_mul j ij.2 hj (by omega), mul_zero]
  · simp
theorem stepanov_hasseDeriv_pow_mul_ansatz
    (f : F[X]) (hf : f ≠ 0) (ell k : ℕ) {J : ℕ}
    (r s : Fin J → F[X]) (hk : k ≤ ell) (hkq : k < Fintype.card F) :
    hasseDeriv k (f ^ ell * stepanovAnsatz f r s) =
      f ^ (ell - k) *
        ∑ j : Fin J,
          (stepanovHasseOperator f hf ell k (r j) +
            stepanovHasseOperator f hf (ell + (Fintype.card F - 1) / 2) k (s j) *
              f ^ ((Fintype.card F - 1) / 2)) * X ^ (j.val * Fintype.card F) := by
  classical
  have he : ell + (Fintype.card F - 1) / 2 - k =
      ell - k + (Fintype.card F - 1) / 2 := by omega
  simp only [stepanovAnsatz, Finset.mul_sum, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  have hblock :
      f ^ ell * ((r j + s j * f ^ ((Fintype.card F - 1) / 2)) *
        X ^ (j.val * Fintype.card F)) =
      (r j * f ^ ell + s j * f ^ (ell + (Fintype.card F - 1) / 2)) *
        X ^ (j.val * Fintype.card F) := by
    rw [pow_add]
    ring
  rw [hblock, stepanov_hasseDeriv_mul_X_card_mul _ _ _ hkq, map_add,
    stepanovHasseOperator_spec f hf ell k,
    stepanovHasseOperator_spec f hf (ell + (Fintype.card F - 1) / 2) k,
    he, pow_add]
  ring
theorem stepanov_hasseDeriv_pow_mul_ansatz_eval
    (f : F[X]) (hf : f ≠ 0) (ell k : ℕ) {J : ℕ}
    (r s : Fin J → F[X]) (a x : F)
    (hk : k < ell) (hell : ell ≤ Fintype.card F)
    (hx : f.eval x ^ ((Fintype.card F - 1) / 2) = a) :
    (hasseDeriv k (f ^ ell * stepanovAnsatz f r s)).eval x =
      f.eval x ^ (ell - k) *
        (stepanovConstraint f hf ell ((Fintype.card F - 1) / 2) a k r s).eval x := by
  rw [stepanov_hasseDeriv_pow_mul_ansatz f hf ell k r s (Nat.le_of_lt hk)
    (lt_of_lt_of_le hk hell)]
  simp only [stepanovConstraint, eval_mul, eval_pow, eval_finsetSum, eval_add,
    eval_X, eval_smul, smul_eq_mul, hx]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [Nat.mul_comm j.val, pow_mul, FiniteField.pow_card]
  ring
omit [Fintype F] in
theorem stepanov_hasseDeriv_pow_mul_eval_zero
    (f g : F[X]) (ell k : ℕ) (x : F) (hk : k < ell) (hx : f.eval x = 0) :
    (hasseDeriv k (f ^ ell * g)).eval x = 0 := by
  obtain ⟨u, hu⟩ := stepanov_pow_dvd_hasseDeriv_mul_pow f g ell k
  rw [mul_comm (f ^ ell) g, hu, eval_mul, eval_pow, hx,
    zero_pow (by omega : ell - k ≠ 0), zero_mul]
theorem stepanov_constraints_imply_hasse_vanishing
    (f : F[X]) (hf : f ≠ 0) (ell : ℕ) {J : ℕ}
    (r s : Fin J → F[X]) (a : F) (hell : ell ≤ Fintype.card F)
    (hc : ∀ k < ell,
      stepanovConstraint f hf ell ((Fintype.card F - 1) / 2) a k r s = 0) :
    ∀ x : F, f.eval x = 0 ∨ f.eval x ^ ((Fintype.card F - 1) / 2) = a →
      ∀ k < ell, (hasseDeriv k (f ^ ell * stepanovAnsatz f r s)).eval x = 0 := by
  intro x hx k hk
  rcases hx with hx | hx
  · exact stepanov_hasseDeriv_pow_mul_eval_zero f (stepanovAnsatz f r s) ell k x hk hx
  · rw [stepanov_hasseDeriv_pow_mul_ansatz_eval f hf ell k r s a x hk hell hx,
      hc k hk, eval_zero, mul_zero]
omit [Fintype F] in
private theorem stepanov_degree_mul_lt_add_natDegree
    (p g : F[X]) (B : ℕ) (hp : p.degree < (B : WithBot ℕ)) :
    (p * g).degree < ((B + g.natDegree : ℕ) : WithBot ℕ) := by
  calc
    (p * g).degree ≤ p.degree + g.degree := degree_mul_le p g
    _ ≤ p.degree + (g.natDegree : WithBot ℕ) :=
      add_le_add le_rfl degree_le_natDegree
    _ < (B : WithBot ℕ) + (g.natDegree : WithBot ℕ) :=
      WithBot.add_lt_add_right (by simp) hp
    _ = _ := by rw [Nat.cast_add]
theorem stepanovAnsatz_degree_lt
    (f : F[X]) {J B : ℕ} (r s : Fin J → F[X])
    (hr : ∀ j, (r j).degree < (B : WithBot ℕ))
    (hs : ∀ j, (s j).degree < (B : WithBot ℕ)) :
    (stepanovAnsatz f r s).degree <
      ((B + (Fintype.card F - 1) / 2 * f.natDegree +
        (J - 1) * Fintype.card F : ℕ) : WithBot ℕ) := by
  apply mem_degreeLT.mp
  apply Submodule.sum_mem
  intro j _
  apply mem_degreeLT.mpr
  have hr' : (r j).degree <
      ((B + (Fintype.card F - 1) / 2 * f.natDegree : ℕ) : WithBot ℕ) := by
    apply (hr j).trans_le
    exact_mod_cast Nat.le_add_right B ((Fintype.card F - 1) / 2 * f.natDegree)
  have hs' : (s j * f ^ ((Fintype.card F - 1) / 2)).degree <
      ((B + (Fintype.card F - 1) / 2 * f.natDegree : ℕ) : WithBot ℕ) := by
    simpa only [natDegree_pow] using
      stepanov_degree_mul_lt_add_natDegree (s j)
        (f ^ ((Fintype.card F - 1) / 2)) B (hs j)
  have hd := (degree_add_le _ _).trans_lt (max_lt hr' hs')
  rw [degree_mul_X_pow]
  calc
    _ < ((B + (Fintype.card F - 1) / 2 * f.natDegree : ℕ) : WithBot ℕ) +
        ((j.val * Fintype.card F : ℕ) : WithBot ℕ) :=
      WithBot.add_lt_add_right WithBot.coe_ne_bot hd
    _ ≤ _ := by
      rw [← Nat.cast_add]
      exact_mod_cast Nat.add_le_add_left
        (Nat.mul_le_mul_right (Fintype.card F) (show j.val ≤ J - 1 by omega)) _
theorem stepanov_pow_mul_ansatz_degree_lt
    (f : F[X]) (ell : ℕ) {J B : ℕ} (r s : Fin J → F[X])
    (hr : ∀ j, (r j).degree < (B : WithBot ℕ))
    (hs : ∀ j, (s j).degree < (B : WithBot ℕ)) :
    (f ^ ell * stepanovAnsatz f r s).degree <
      ((B + (Fintype.card F - 1) / 2 * f.natDegree +
        (J - 1) * Fintype.card F + ell * f.natDegree : ℕ) : WithBot ℕ) := by
  rw [mul_comm]
  simpa only [natDegree_pow] using
    stepanov_degree_mul_lt_add_natDegree (stepanovAnsatz f r s) (f ^ ell)
      (B + (Fintype.card F - 1) / 2 * f.natDegree + (J - 1) * Fintype.card F)
      (stepanovAnsatz_degree_lt f r s hr hs)
theorem stepanov_exists_auxiliary_polynomial
    (f : F[X]) (ell B J : ℕ) (a : F)
    (hq : Odd (Fintype.card F)) (hf0 : f.eval 0 ≠ 0)
    (hf : ¬ IsSquare (f.map (algebraMap F (AlgebraicClosure F))))
    (hm : 1 ≤ f.natDegree) (hJ : 0 < J) (hell : ell ≤ Fintype.card F)
    (hB : 2 * (B - 1) + f.natDegree < Fintype.card F)
    (hcount : (∑ k : Fin ell, (B + k.val * (f.natDegree - 1) + (J - 1))) <
      2 * J * B) :
    ∃ h : F[X], h ≠ 0 ∧
      h.degree < ((B + (Fintype.card F - 1) / 2 * f.natDegree +
        (J - 1) * Fintype.card F + ell * f.natDegree : ℕ) : WithBot ℕ) ∧
      ∀ x : F, f.eval x = 0 ∨ f.eval x ^ ((Fintype.card F - 1) / 2) = a →
        ∀ k < ell, (hasseDeriv k h).eval x = 0 := by
  have hfne : f ≠ 0 := by
    intro hz
    apply hf0
    simp [hz]
  obtain ⟨r, s, hr, hs, hne, hc⟩ :=
    stepanov_exists_coefficients f hfne ell ((Fintype.card F - 1) / 2) B J a hm hJ hcount
  exact ⟨f ^ ell * stepanovAnsatz f r s,
    stepanov_pow_mul_ansatz_ne_zero f ell r s hq hf0 hf hr hs hB hne,
    stepanov_pow_mul_ansatz_degree_lt f ell r s hr hs,
    stepanov_constraints_imply_hasse_vanishing f hfne ell r s a hell hc⟩
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
end
section
noncomputable section
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open Polynomial
def stepanovEll (q : ℕ) : ℕ := ⌈Real.sqrt (q : ℝ)⌉₊
def stepanovB (q m : ℕ) : ℕ := ⌈((q : ℝ) - m) / 2⌉₊
def stepanovJ (q m ell : ℕ) : ℕ :=
  ⌈(ell : ℝ) / 2 + (ell : ℝ) ^ 2 * m / q⌉₊
theorem stepanov_equation_count_real (ell B J m : ℕ)
    (hell : 0 < ell) (hJ : 0 < J) (hm : 1 ≤ m) :
    ((∑ k : Fin ell, (B + k.val * (m - 1) + (J - 1)) : ℕ) : ℝ) =
      (ell : ℝ) * (B + J - 1) +
        (ell : ℝ) * (ell - 1) / 2 * (m - 1) := by
  have hsum : (∑ k : Fin ell, (k.val : ℝ)) * 2 =
      (ell : ℝ) * (ell - 1) := by
    have h := Finset.sum_range_id_mul_two ell
    rw [← Fin.sum_univ_eq_sum_range] at h
    have h' := congrArg (fun n : ℕ => (n : ℝ)) h
    simpa only [Nat.cast_mul, Nat.cast_sum, Nat.cast_ofNat,
      Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt hell)), Nat.cast_one] using h'
  push_cast [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt hJ)),
    Nat.cast_sub hm]
  simp only [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  nlinarith
theorem stepanovEll_bounds {q : ℕ} (hq : 18 < q) :
    0 < stepanovEll q ∧ 3 * stepanovEll q ≤ q ∧ q ≤ stepanovEll q ^ 2 := by
  have hqR : (19 : ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hs0 := Real.sqrt_nonneg (q : ℝ)
  have hs2 := Real.sq_sqrt hq0
  have helo := Nat.le_ceil (Real.sqrt (q : ℝ))
  have hehi := Nat.ceil_lt_add_one hs0
  have hsbound : Real.sqrt (q : ℝ) + 1 ≤ (q : ℝ) / 3 := by
    have hsq : (q : ℝ) ≤ ((q : ℝ) / 3 - 1) ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hqR) hq0]
    nlinarith
  have helpos : 0 < stepanovEll q := by
    apply Nat.ceil_pos.mpr
    positivity
  refine ⟨helpos, ?_, ?_⟩
  · have : (3 : ℝ) * stepanovEll q ≤ q := by
      dsimp [stepanovEll]
      linarith
    exact_mod_cast this
  · have : (q : ℝ) ≤ (stepanovEll q : ℝ) ^ 2 := by
      dsimp [stepanovEll]
      nlinarith
    exact_mod_cast this
theorem stepanovB_bounds {q m : ℕ} (hmq : m < q) :
    0 < stepanovB q m ∧
      ((q : ℝ) - m) / 2 ≤ stepanovB q m ∧
      (stepanovB q m : ℝ) < ((q : ℝ) - m) / 2 + 1 ∧
      2 * (stepanovB q m - 1) + m < q := by
  have hmqR : (m : ℝ) < q := by exact_mod_cast hmq
  have ht : 0 < ((q : ℝ) - m) / 2 := by linarith
  have hpos : 0 < stepanovB q m := Nat.ceil_pos.mpr ht
  have hlo := Nat.le_ceil (((q : ℝ) - m) / 2)
  have hhi := Nat.ceil_lt_add_one (le_of_lt ht)
  refine ⟨hpos, hlo, hhi, ?_⟩
  have hcast : ((stepanovB q m - 1 : ℕ) : ℝ) = stepanovB q m - 1 := by
    rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt hpos)), Nat.cast_one]
  have : (2 : ℝ) * ((stepanovB q m - 1 : ℕ) : ℝ) + m < q := by
    rw [hcast]
    dsimp [stepanovB]
    linarith
  exact_mod_cast this
theorem stepanov_parameters_count {q m ell : ℕ}
    (hm : 3 ≤ m) (hmq : 6 * m < q)
    (hell : 0 < ell) (hellq : 3 * ell ≤ q) :
    0 < stepanovJ q m ell ∧
      (∑ k : Fin ell,
        (stepanovB q m + k.val * (m - 1) + (stepanovJ q m ell - 1))) <
        2 * stepanovJ q m ell * stepanovB q m := by
  let B := stepanovB q m
  let J := stepanovJ q m ell
  have hq : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hmR : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hmqR : (6 : ℝ) * m < q := by exact_mod_cast hmq
  have hellR : (0 : ℝ) < ell := by exact_mod_cast hell
  have hellqR : (3 : ℝ) * ell ≤ q := by exact_mod_cast hellq
  have hu : 0 < (ell : ℝ) / 2 + (ell : ℝ) ^ 2 * m / q := by positivity
  have hJ : 0 < J := Nat.ceil_pos.mpr hu
  have hJlo : (ell : ℝ) / 2 + (ell : ℝ) ^ 2 * m / q ≤ J :=
    Nat.le_ceil _
  obtain ⟨_, hBlo, hBhi, _⟩ := stepanovB_bounds (show m < q by omega)
  change ((q : ℝ) - m) / 2 ≤ (B : ℝ) at hBlo
  change (B : ℝ) < ((q : ℝ) - m) / 2 + 1 at hBhi
  have hJshift : 0 ≤ (J : ℝ) - (ell : ℝ) / 2 := by
    have : 0 ≤ (ell : ℝ) ^ 2 * m / q := by positivity
    linarith
  have hhalf : (q : ℝ) / 2 ≤ q - m - ell := by linarith
  have hshiftq : (ell : ℝ) ^ 2 * m ≤ ((J : ℝ) - (ell : ℝ) / 2) * q :=
    (div_le_iff₀ hq).mp (by linarith)
  have hshift := mul_le_mul_of_nonneg_left hhalf hJshift
  have hdimension :
      (ell : ℝ) * (((q : ℝ) - m) / 2 + J) +
        (ell : ℝ) ^ 2 / 2 * (m - 1) ≤ (J : ℝ) * (q - m) := by
    nlinarith only [hshiftq, hshift]
  have hcountReal := stepanov_equation_count_real ell B J m hell hJ (by omega)
  have hupper :
      ((∑ k : Fin ell, (B + k.val * (m - 1) + (J - 1)) : ℕ) : ℝ) <
        (ell : ℝ) * (((q : ℝ) - m) / 2 + J) +
          (ell : ℝ) ^ 2 / 2 * (m - 1) := by
    have hmul := mul_lt_mul_of_pos_left hBhi hellR
    have hpay : 0 ≤ (ell : ℝ) * (m - 1) :=
      mul_nonneg (le_of_lt hellR) (by linarith)
    nlinarith only [hcountReal, hmul, hpay]
  have hlower : (J : ℝ) * (q - m) ≤ 2 * J * B := by
    have hmul := mul_le_mul_of_nonneg_left hBlo (show 0 ≤ (2 : ℝ) * J by positivity)
    nlinarith only [hmul]
  refine ⟨hJ, ?_⟩
  have := hupper.trans_le (hdimension.trans hlower)
  exact_mod_cast this
theorem stepanov_parameters_degree {q m ell : ℕ}
    (hm : 3 ≤ m) (hmq : 6 * m < q)
    (hell : 0 < ell) (hellq : 3 * ell ≤ q) (hqsq : q ≤ ell ^ 2) :
    ((stepanovB q m + (q - 1) / 2 * m + (stepanovJ q m ell - 1) * q +
      ell * m : ℕ) : ℝ) <
      (ell : ℝ) * ((q : ℝ) / 2 + 2 * m * ell) := by
  let B := stepanovB q m
  let J := stepanovJ q m ell
  have hq : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hmR : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hellR : (0 : ℝ) < ell := by exact_mod_cast hell
  have hellqR : (3 : ℝ) * ell ≤ q := by exact_mod_cast hellq
  have hqsqR : (q : ℝ) ≤ (ell : ℝ) ^ 2 := by exact_mod_cast hqsq
  have hu : 0 < (ell : ℝ) / 2 + (ell : ℝ) ^ 2 * m / q := by positivity
  have hJ : 0 < J := Nat.ceil_pos.mpr hu
  have hJhi : (J : ℝ) < (ell : ℝ) / 2 + (ell : ℝ) ^ 2 * m / q + 1 :=
    Nat.ceil_lt_add_one (le_of_lt hu)
  have hBhi : (B : ℝ) < ((q : ℝ) - m) / 2 + 1 :=
    (stepanovB_bounds (show m < q by omega)).2.2.1
  have hJmul : ((J : ℝ) - 1) * q <
      (ell : ℝ) / 2 * q + (ell : ℝ) ^ 2 * m := by
    have h := (lt_div_iff₀ hq).mp
      (show (J : ℝ) - 1 - (ell : ℝ) / 2 < (ell : ℝ) ^ 2 * m / q by linarith)
    nlinarith only [h]
  have hhalf : (2 : ℝ) * (((q - 1) / 2 : ℕ) : ℝ) ≤ q := by
    exact_mod_cast (show 2 * ((q - 1) / 2) ≤ q by omega)
  have hhalfM := mul_le_mul_of_nonneg_right hhalf (show (0 : ℝ) ≤ m by positivity)
  have hellM := mul_le_mul_of_nonneg_right hellqR (show (0 : ℝ) ≤ m by positivity)
  have hmqnonneg : 0 ≤ (q : ℝ) * (m - 3) := by positivity
  have hD :
      ((B + (q - 1) / 2 * m + (J - 1) * q + ell * m : ℕ) : ℝ) =
        (B : ℝ) + (((q - 1) / 2 : ℕ) : ℝ) * m +
          ((J : ℝ) - 1) * q + (ell : ℝ) * m := by
    push_cast [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt hJ))]
    rfl
  have hbudget :
      ((B + (q - 1) / 2 * m + (J - 1) * q + ell * m : ℕ) : ℝ) <
        (m : ℝ) * q + (ell : ℝ) * q / 2 + (ell : ℝ) ^ 2 * m := by
    nlinarith only [hD, hBhi, hJmul, hhalfM, hellM, hmqnonneg, hmR]
  have hsqM := mul_le_mul_of_nonneg_right hqsqR (show (0 : ℝ) ≤ m by positivity)
  change ((B + (q - 1) / 2 * m + (J - 1) * q + ell * m : ℕ) : ℝ) < _
  nlinarith only [hbudget, hsqM]
structure StepanovParameterBounds (q m ell B J : ℕ) : Prop where
  ell_pos : 0 < ell
  ell_le_card : ell ≤ q
  three_mul_ell_le : 3 * ell ≤ q
  card_le_ell_sq : q ≤ ell ^ 2
  B_pos : 0 < B
  J_pos : 0 < J
  coefficient_bound : 2 * (B - 1) + m < q
  equation_count_lt :
    (∑ k : Fin ell, (B + k.val * (m - 1) + (J - 1))) < 2 * J * B
  degree_budget :
    ((B + (q - 1) / 2 * m + (J - 1) * q + ell * m : ℕ) : ℝ) <
      (ell : ℝ) * ((q : ℝ) / 2 + 2 * m * ell)
theorem stepanov_integer_parameters (q m : ℕ) (hm : 3 ≤ m) (hmq : 6 * m < q) :
    StepanovParameterBounds q m (stepanovEll q) (stepanovB q m)
      (stepanovJ q m (stepanovEll q)) := by
  obtain ⟨hell, hellq, hqsq⟩ := stepanovEll_bounds (show 18 < q by omega)
  obtain ⟨hB, _, _, hBq⟩ := stepanovB_bounds (show m < q by omega)
  obtain ⟨hJ, hcount⟩ := stepanov_parameters_count hm hmq hell hellq
  exact ⟨hell, by omega, hellq, hqsq, hB, hJ, hBq, hcount,
    stepanov_parameters_degree hm hmq hell hellq hqsq⟩
theorem stepanov_exists_auxiliary_polynomial_of_large_card
    {F : Type*} [Field F] [Fintype F] (f : F[X]) (a : F)
    (hq : Odd (Fintype.card F)) (hf0 : f.eval 0 ≠ 0)
    (hf : ¬ IsSquare (f.map (algebraMap F (AlgebraicClosure F))))
    (hm : 3 ≤ f.natDegree) (hmq : 6 * f.natDegree < Fintype.card F) :
    let q := Fintype.card F
    let ell := stepanovEll q
    let B := stepanovB q f.natDegree
    let J := stepanovJ q f.natDegree ell
    ∃ h : F[X], h ≠ 0 ∧
      h.degree < ((B + (q - 1) / 2 * f.natDegree +
        (J - 1) * q + ell * f.natDegree : ℕ) : WithBot ℕ) ∧
      (h.natDegree : ℝ) < (ell : ℝ) * ((q : ℝ) / 2 + 2 * f.natDegree * ell) ∧
      ∀ x : F, f.eval x = 0 ∨ f.eval x ^ ((q - 1) / 2) = a →
        ∀ k < ell, (hasseDeriv k h).eval x = 0 := by
  dsimp only
  have hp := stepanov_integer_parameters (Fintype.card F) f.natDegree hm hmq
  obtain ⟨h, hnz, hdeg, hvan⟩ := stepanov_exists_auxiliary_polynomial f
    (stepanovEll (Fintype.card F)) (stepanovB (Fintype.card F) f.natDegree)
    (stepanovJ (Fintype.card F) f.natDegree (stepanovEll (Fintype.card F)))
    a hq hf0 hf (by omega) hp.J_pos hp.ell_le_card hp.coefficient_bound
    hp.equation_count_lt
  refine ⟨h, hnz, hdeg, ?_, hvan⟩
  have hnat := (natDegree_lt_iff_degree_lt hnz).mpr hdeg
  have hreal :
      (h.natDegree : ℝ) <
        ((stepanovB (Fintype.card F) f.natDegree +
          (Fintype.card F - 1) / 2 * f.natDegree +
          (stepanovJ (Fintype.card F) f.natDegree (stepanovEll (Fintype.card F)) - 1) *
            Fintype.card F + stepanovEll (Fintype.card F) * f.natDegree : ℕ) : ℝ) := by
    exact_mod_cast hnat
  exact hreal.trans hp.degree_budget
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
end
section
noncomputable section
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open Polynomial Finset
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
def stepanovLocus (f : F[X]) (a : F) : Finset F :=
  Finset.univ.filter fun x => f.eval x = 0 ∨
    f.eval x ^ ((Fintype.card F - 1) / 2) = a
theorem stepanov_locus_card_lt (f : F[X]) (a : F)
    (hq : Odd (Fintype.card F)) (hf0 : f.eval 0 ≠ 0)
    (hf : ¬ IsSquare (f.map (algebraMap F (AlgebraicClosure F))))
    (hm : 3 ≤ f.natDegree) (hmq : 6 * f.natDegree < Fintype.card F) :
    ((stepanovLocus f a).card : ℝ) < (Fintype.card F : ℝ) / 2 +
      2 * f.natDegree * stepanovEll (Fintype.card F) := by
  classical
  obtain ⟨h, hnz, _, hdeg, hvan⟩ :=
    stepanov_exists_auxiliary_polynomial_of_large_card f a hq hf0 hf hm hmq
  have hroot := stepanov_card_mul_hasse_order_le h hnz (stepanovLocus f a)
    (stepanovEll (Fintype.card F)) (fun x hx => hvan x
      (by simpa only [stepanovLocus, mem_filter, mem_univ, true_and] using hx))
  have hell := (stepanov_integer_parameters (Fintype.card F) f.natDegree hm hmq).ell_pos
  have hrootR : ((stepanovLocus f a).card : ℝ) *
      (stepanovEll (Fintype.card F) : ℝ) ≤ h.natDegree := by exact_mod_cast hroot
  have hellR : (0 : ℝ) < stepanovEll (Fintype.card F) := by exact_mod_cast hell
  nlinarith
omit [DecidableEq F] in
private theorem stepanov_char_ne_two (hq : Odd (Fintype.card F)) : ringChar F ≠ 2 := by
  intro h
  have hc := FiniteField.even_card_of_char_two h
  obtain ⟨k, hk⟩ := hq
  omega
private theorem stepanov_quadraticChar_locus_bounds (f : F[X])
    (hq : Odd (Fintype.card F)) (x : F) :
    (quadraticChar F (f.eval x) : ℝ) ≤
        2 * (if x ∈ stepanovLocus f 1 then 1 else 0 : ℝ) - 1 ∧
      1 - 2 * (if x ∈ stepanovLocus f (-1) then 1 else 0 : ℝ) ≤
        (quadraticChar F (f.eval x) : ℝ) := by
  classical
  have he : Fintype.card F / 2 = (Fintype.card F - 1) / 2 := by
    obtain ⟨k, hk⟩ := hq
    omega
  have hp := quadraticChar_eq_pow_of_char_ne_two' (stepanov_char_ne_two hq) (f.eval x)
  rw [he] at hp
  by_cases hz : f.eval x = 0
  · simp [stepanovLocus, hz]
  rcases quadraticChar_dichotomy hz with h | h
  · have hx : x ∈ stepanovLocus f 1 := by
      simp only [stepanovLocus, mem_filter, mem_univ, true_and]
      right
      simpa [h] using hp.symm
    rw [h, if_pos hx]
    norm_num
    split_ifs <;> norm_num
  · have hx : x ∈ stepanovLocus f (-1) := by
      simp only [stepanovLocus, mem_filter, mem_univ, true_and]
      right
      simpa [h] using hp.symm
    rw [h, if_pos hx]
    norm_num
    split_ifs <;> norm_num
theorem stepanov_quadraticChar_sum_bound_of_eval_zero_ne (f : F[X])
    (hq : Odd (Fintype.card F)) (hf0 : f.eval 0 ≠ 0)
    (hf : ¬ IsSquare (f.map (algebraMap F (AlgebraicClosure F))))
    (hm : 3 ≤ f.natDegree) (hmq : 6 * f.natDegree < Fintype.card F) :
    |∑ x : F, (quadraticChar F (f.eval x) : ℝ)| <
      4 * f.natDegree * stepanovEll (Fintype.card F) := by
  classical
  have hp := stepanov_locus_card_lt f 1 hq hf0 hf hm hmq
  have hn := stepanov_locus_card_lt f (-1) hq hf0 hf hm hmq
  have hu := sum_le_sum (s := (univ : Finset F))
    (fun x _ => (stepanov_quadraticChar_locus_bounds f hq x).1)
  have hl := sum_le_sum (s := (univ : Finset F))
    (fun x _ => (stepanov_quadraticChar_locus_bounds f hq x).2)
  have hi (a : F) :
      (∑ x : F, (if x ∈ stepanovLocus f a then 1 else 0 : ℝ)) =
        (stepanovLocus f a).card := by simp
  simp only [sum_sub_distrib, ← mul_sum, hi, sum_const, card_univ, nsmul_eq_mul,
    mul_one] at hu hl
  rw [abs_lt]
  constructor <;> linarith
def stepanovPointCount (f : F[X]) : ℕ :=
  (Finset.univ.filter fun xy : F × F => xy.2 ^ 2 = f.eval xy.1).card
theorem stepanovPointCount_eq (f : F[X]) (hq : Odd (Fintype.card F)) :
    (stepanovPointCount f : ℝ) =
      Fintype.card F + ∑ x : F, (quadraticChar F (f.eval x) : ℝ) := by
  classical
  have hfiber (x : F) :
      ((univ.filter fun y : F => y ^ 2 = f.eval x).card : ℝ) =
        (quadraticChar F (f.eval x) : ℝ) + 1 := by
    have h := quadraticChar_card_sqrts (stepanov_char_ne_two hq) (f.eval x)
    simp only [Set.toFinset_ofPred] at h
    exact_mod_cast h
  have hsum : stepanovPointCount f =
      ∑ x : F, (univ.filter fun y : F => y ^ 2 = f.eval x).card := by
    simp only [stepanovPointCount, card_eq_sum_ones, sum_filter, Fintype.sum_prod_type]
  rw [hsum, Nat.cast_sum]
  simp only [hfiber, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one]
  ring
theorem stepanov_pointCount_bound_of_eval_zero_ne (f : F[X])
    (hq : Odd (Fintype.card F)) (hf0 : f.eval 0 ≠ 0)
    (hf : ¬ IsSquare (f.map (algebraMap F (AlgebraicClosure F))))
    (hm : 3 ≤ f.natDegree) (hmq : 6 * f.natDegree < Fintype.card F) :
    |(stepanovPointCount f : ℝ) - Fintype.card F| <
      4 * f.natDegree * ⌈Real.sqrt (Fintype.card F : ℝ)⌉₊ := by
  rw [stepanovPointCount_eq f hq, add_sub_cancel_left]
  exact stepanov_quadraticChar_sum_bound_of_eval_zero_ne f hq hf0 hf hm hmq
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
end
section
noncomputable section
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open Polynomial Finset
section Algebra
variable {K : Type*} [Field K]
def harcosCurvePolynomial (p : ℕ) (a b : K) : K[X] :=
  (X ^ p - X) ^ 2 - C (4 * a * b)
theorem harcosCurvePolynomial_eval (p : ℕ) (a b x : K) :
    (harcosCurvePolynomial p a b).eval x = (x ^ p - x) ^ 2 - 4 * a * b := by
  simp [harcosCurvePolynomial]
theorem harcosCurvePolynomial_eval_zero (p : ℕ) (hp : 0 < p) (a b : K) :
    (harcosCurvePolynomial p a b).eval 0 = -(4 * a * b) := by
  simp [harcosCurvePolynomial_eval, hp.ne']
theorem harcosCurvePolynomial_natDegree (p : ℕ) (hp : 1 < p) (a b : K) :
    (harcosCurvePolynomial p a b).natDegree = 2 * p := by
  have hdeg : ((X : K[X]) ^ p - X).natDegree = p := by
    rw [natDegree_sub_eq_left_of_natDegree_lt]
    · simp
    · simpa using hp
  simp only [harcosCurvePolynomial, natDegree_sub_C, natDegree_pow, hdeg]
theorem harcosCurvePolynomial_eval_zero_ne (p : ℕ) (hp : 0 < p)
    (htwo : (2 : K) ≠ 0) (a b : K) (ha : a ≠ 0) (hb : b ≠ 0) :
    (harcosCurvePolynomial p a b).eval 0 ≠ 0 := by
  rw [harcosCurvePolynomial_eval_zero p hp]
  have hfour : (4 : K) ≠ 0 := by
    have := mul_ne_zero htwo htwo
    norm_num at this ⊢
    exact this
  exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero hfour ha) hb)
theorem harcosCurvePolynomial_not_isSquare (p : ℕ) (hp : 1 < p)
    (htwo : (2 : K) ≠ 0) (a b : K) (ha : a ≠ 0) (hb : b ≠ 0) :
    ¬ IsSquare (harcosCurvePolynomial p a b) := by
  rintro ⟨g, hg⟩
  have hc : (4 * a * b : K) ≠ 0 := by
    have hfour : (4 : K) ≠ 0 := by
      have := mul_ne_zero htwo htwo
      norm_num at this ⊢
      exact this
    exact mul_ne_zero (mul_ne_zero hfour ha) hb
  have hprod : (X ^ p - X - g) * (X ^ p - X + g) = C (4 * a * b) := by
    have he : (X ^ p - X : K[X]) ^ 2 - C (4 * a * b) = g * g := hg
    linear_combination he
  have hnz : (X ^ p - X - g) * (X ^ p - X + g) ≠ 0 := by
    rw [hprod]
    exact C_ne_zero.mpr hc
  have hd := congrArg natDegree hprod
  rw [natDegree_mul (mul_ne_zero_iff.mp hnz).1 (mul_ne_zero_iff.mp hnz).2,
    natDegree_C] at hd
  have hm := coeff_eq_zero_of_natDegree_lt
    (p := X ^ p - X - g) (n := p) (by omega)
  have hp' := coeff_eq_zero_of_natDegree_lt
    (p := X ^ p - X + g) (n := p) (by omega)
  have hp1 : 1 ≠ p := by omega
  simp [coeff_sub, coeff_add, coeff_X_pow, coeff_X, hp1] at hm hp'
  apply htwo
  linear_combination hm + hp'
theorem harcosCurvePolynomial_geometrically_not_isSquare
    (p : ℕ) (hp : 1 < p) (htwo : (2 : K) ≠ 0)
    (a b : K) (ha : a ≠ 0) (hb : b ≠ 0) :
    ¬ IsSquare ((harcosCurvePolynomial p a b).map
      (algebraMap K (AlgebraicClosure K))) := by
  have hi := (algebraMap K (AlgebraicClosure K)).injective
  have ht : (2 : AlgebraicClosure K) ≠ 0 := by
    simpa only [map_ofNat] using (map_ne_zero_iff _ hi).mpr htwo
  simpa [harcosCurvePolynomial, map_ofNat] using
    harcosCurvePolynomial_not_isSquare p hp ht
      (algebraMap K (AlgebraicClosure K) a) (algebraMap K (AlgebraicClosure K) b)
      ((map_ne_zero_iff _ hi).mpr ha) ((map_ne_zero_iff _ hi).mpr hb)
end Algebra
section FiniteField
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
def harcosCurvePointCount (p : ℕ) (a b : F) : ℕ :=
  (univ.filter fun xy : F × F =>
    xy.2 ^ 2 = (xy.1 ^ p - xy.1) ^ 2 - 4 * a * b).card
theorem harcosCurvePointCount_eq_stepanovPointCount (p : ℕ) (a b : F) :
    harcosCurvePointCount p a b = stepanovPointCount (harcosCurvePolynomial p a b) := by
  simp only [harcosCurvePointCount, stepanovPointCount, harcosCurvePolynomial_eval]
theorem harcos_curve_pointCount_bound (p : ℕ) [CharP F p]
    (hp : p.Prime) (hp2 : p ≠ 2) (a b : F) (ha : a ≠ 0) (hb : b ≠ 0)
    (hq : 12 * p < Fintype.card F) :
    |(harcosCurvePointCount p a b : ℝ) - Fintype.card F| <
      8 * p * ⌈Real.sqrt (Fintype.card F : ℝ)⌉₊ := by
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have ht : (2 : F) ≠ 0 := by
    exact_mod_cast CharP.cast_ne_zero_of_ne_of_prime F Nat.prime_two hp2
  have hodd : Odd (Fintype.card F) := by
    apply Nat.odd_iff.mpr
    apply FiniteField.odd_card_of_char_ne_two
    simpa only [ringChar.eq F p] using hp2
  have hdeg := harcosCurvePolynomial_natDegree p (by omega) a b
  have h := stepanov_pointCount_bound_of_eval_zero_ne (harcosCurvePolynomial p a b)
    hodd (harcosCurvePolynomial_eval_zero_ne p (by omega) ht a b ha hb)
    (harcosCurvePolynomial_geometrically_not_isSquare p (by omega) ht a b ha hb)
    (by omega) (by omega)
  rw [← harcosCurvePointCount_eq_stepanovPointCount, hdeg] at h
  convert h using 1
  push_cast
  ring
theorem harcos_twelve_mul_lt_pow (p n : ℕ) (hp : 3 ≤ p) (hn : 4 ≤ n) :
    12 * p < p ^ n := by
  have h2 : 9 ≤ p ^ 2 := by nlinarith
  have h3 : 27 ≤ p ^ 3 := by nlinarith
  have h4 : 12 * p < p ^ 4 := by nlinarith
  exact h4.trans_le (pow_le_pow_right₀ (by omega) hn)
theorem harcos_curve_pointCount_bound_of_card_eq_pow (p n : ℕ) [CharP F p]
    (hp : p.Prime) (hp2 : p ≠ 2) (a b : F) (ha : a ≠ 0) (hb : b ≠ 0)
    (hcard : Fintype.card F = p ^ n) (hn : 4 ≤ n) :
    |(harcosCurvePointCount p a b : ℝ) - (p : ℝ) ^ n| <
      8 * p * ⌈Real.sqrt ((p : ℝ) ^ n)⌉₊ := by
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hq : 12 * p < Fintype.card F := by
    rw [hcard]
    exact harcos_twelve_mul_lt_pow p n hp3 hn
  simpa only [hcard, Nat.cast_pow] using
    harcos_curve_pointCount_bound p hp hp2 a b ha hb hq
end FiniteField
section Translation
variable {K : Type*} [Field K]
end Translation
section FiniteField
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
end FiniteField
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
end
section
noncomputable section
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open Polynomial Finset
section Trace
variable (K L : Type*) [Field K] [Fintype K] [Field L] [Fintype L] [Algebra K L]
def harcosArtinSchreier : L →ₗ[K] L :=
  (FiniteField.frobeniusAlgHom K L).toLinearMap - LinearMap.id
omit [Fintype L] in
@[simp]
theorem harcosArtinSchreier_apply (x : L) :
    harcosArtinSchreier K L x = x ^ Fintype.card K - x := rfl
theorem harcos_trace_pow_card (x : L) :
    Algebra.trace K L (x ^ Fintype.card K) = Algebra.trace K L x :=
  Algebra.trace_eq_of_algEquiv (FiniteField.frobeniusAlgEquivOfAlgebraic K L) x
theorem harcos_trace_artinSchreier (x : L) :
    Algebra.trace K L (harcosArtinSchreier K L x) = 0 := by
  rw [harcosArtinSchreier_apply, map_sub, harcos_trace_pow_card, sub_self]
omit [Fintype L] in
theorem harcos_pow_card_eq_self_iff (x : L) :
    x ^ Fintype.card K = x ↔ ∃ c : K, algebraMap K L c = x := by
  classical
  have hr := Polynomial.roots_map_of_injective_of_card_eq_natDegree
    (p := (X ^ Fintype.card K - X : K[X])) (algebraMap K L).injective
    (by rw [FiniteField.roots_X_pow_card_sub_X,
      FiniteField.X_pow_card_sub_X_natDegree_eq K Fintype.one_lt_card]; rfl)
  have hn := FiniteField.X_pow_card_sub_X_ne_zero L (Fintype.one_lt_card (α := K))
  have hm : (X ^ Fintype.card K - X : L[X]).roots =
      (univ.val : Multiset K).map (algebraMap K L) := by
    simpa only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
      FiniteField.roots_X_pow_card_sub_X] using hr.symm
  rw [← sub_eq_zero, ← show
    (X ^ Fintype.card K - X : L[X]).IsRoot x ↔
      x ^ Fintype.card K - x = 0 by simp [Polynomial.IsRoot],
    ← Polynomial.mem_roots hn, hm]
  simp
omit [Fintype L] in
theorem harcos_artinSchreier_ker :
    (harcosArtinSchreier K L).ker = (Algebra.linearMap K L).range := by
  ext x
  simp only [LinearMap.mem_ker, harcosArtinSchreier_apply, sub_eq_zero,
    LinearMap.mem_range, Algebra.linearMap_apply, harcos_pow_card_eq_self_iff]
omit [Fintype L] in
theorem harcos_artinSchreier_ker_finrank :
    Module.finrank K (harcosArtinSchreier K L).ker = 1 := by
  rw [harcos_artinSchreier_ker,
    LinearMap.finrank_range_of_inj (algebraMap K L).injective]
  exact Module.finrank_self K
theorem harcos_artinSchreier_range :
    (harcosArtinSchreier K L).range = (Algebra.trace K L).ker := by
  have hle : (harcosArtinSchreier K L).range ≤ (Algebra.trace K L).ker := by
    rintro _ ⟨x, rfl⟩
    exact harcos_trace_artinSchreier K L x
  apply Submodule.eq_of_le_of_finrank_eq hle
  have ha := LinearMap.finrank_range_add_finrank_ker (harcosArtinSchreier K L)
  have ht := LinearMap.finrank_range_add_finrank_ker (Algebra.trace K L)
  rw [harcos_artinSchreier_ker_finrank] at ha
  rw [LinearMap.range_eq_top.mpr (Algebra.trace_surjective K L)] at ht
  simp only [finrank_top, Module.finrank_self] at ht
  omega
theorem harcos_artinSchreier_exists_iff (c : L) :
    (∃ x : L, x ^ Fintype.card K - x = c) ↔ Algebra.trace K L c = 0 := by
  change c ∈ (harcosArtinSchreier K L).range ↔ c ∈ (Algebra.trace K L).ker
  rw [harcos_artinSchreier_range]
theorem harcos_artinSchreier_fiber_card [DecidableEq L] [DecidableEq K] (c : L) :
    (univ.filter fun x : L => x ^ Fintype.card K - x = c).card =
      if Algebra.trace K L c = 0 then Fintype.card K else 0 := by
  classical
  change (univ.filter fun x : L => harcosArtinSchreier K L x = c).card = _
  by_cases hc : Algebra.trace K L c = 0
  · rw [if_pos hc]
    obtain ⟨r, hr⟩ := (harcos_artinSchreier_exists_iff K L c).mpr hc
    change harcosArtinSchreier K L r = c at hr
    have hcard : (univ.filter fun x : L => harcosArtinSchreier K L x = 0).card =
        Fintype.card K := by
      simpa only [harcos_artinSchreier_ker_finrank, pow_one,
        Fintype.card_subtype, LinearMap.mem_ker] using
        (Module.card_eq_pow_finrank (K := K) (V := (harcosArtinSchreier K L).ker))
    calc
      _ = (univ.filter fun x : L => harcosArtinSchreier K L x = 0).card := by
        refine card_nbij' (fun x : L => x - r) (fun x : L => x + r) ?_ ?_ ?_ ?_
        · intro x hx
          simp only [mem_coe, mem_filter, mem_univ, true_and] at hx ⊢
          rw [map_sub, hx, hr, sub_self]
        · intro x hx
          simp only [mem_coe, mem_filter, mem_univ, true_and] at hx ⊢
          rw [map_add, hx, hr, zero_add]
        · intro x _
          exact sub_add_cancel x r
        · intro x _
          exact add_sub_cancel_right x r
      _ = Fintype.card K := hcard
  · rw [if_neg hc]
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    simp only [mem_filter, mem_univ, true_and] at hx
    exact hc ((harcos_artinSchreier_exists_iff K L c).mp ⟨x, hx⟩)
end Trace
section ChangeOfVariables
variable {F : Type*} [Field F]
theorem harcos_artinSchreier_eq_iff_quadratic (s a b t : F) (ht : t ≠ 0) :
    s = a * t + b / t ↔ a * t ^ 2 - s * t + b = 0 := by
  constructor
  · intro h
    have h' := (eq_div_iff ht).mp (show s - a * t = b / t by rw [h]; ring)
    linear_combination -h'
  · intro h
    have h' : (s - a * t) * t = b := by linear_combination -h
    have := (eq_div_iff ht).mpr h'
    linear_combination this
theorem harcos_square_iff_quadratic (htwo : (2 : F) ≠ 0)
    (s a b t : F) (ha : a ≠ 0) :
    (2 * a * t - s) ^ 2 = s ^ 2 - 4 * a * b ↔
      a * t ^ 2 - s * t + b = 0 := by
  have hfour : (4 : F) ≠ 0 := by
    have h := mul_ne_zero htwo htwo
    norm_num at h ⊢
    exact h
  constructor
  · intro h
    have h' : (4 * a) * (a * t ^ 2 - s * t + b) = 0 := by
      linear_combination h
    exact (mul_eq_zero.mp h').resolve_left (mul_ne_zero hfour ha)
  · intro h
    linear_combination 4 * a * h
theorem harcos_quadratic_parameter_nonzero (s a b t : F) (hb : b ≠ 0)
    (h : a * t ^ 2 - s * t + b = 0) : t ≠ 0 := by
  intro ht
  apply hb
  simpa only [ht, zero_pow (by decide : 2 ≠ 0), mul_zero, sub_zero, zero_add] using h
theorem harcos_curve_parameter_inverse (htwo : (2 : F) ≠ 0)
    (s a y : F) (ha : a ≠ 0) :
    2 * a * ((y + s) / (2 * a)) - s = y := by
  field_simp [htwo, ha]
  ring
def harcosCurveArtinSchreierEquiv (p : ℕ) (htwo : (2 : F) ≠ 0)
    (a b : F) (ha : a ≠ 0) (hb : b ≠ 0) :
    {xt : F × Fˣ // xt.1 ^ p - xt.1 = a * (xt.2 : F) + b / (xt.2 : F)} ≃
      {xy : F × F // xy.2 ^ 2 = (xy.1 ^ p - xy.1) ^ 2 - 4 * a * b} :=
  Equiv.ofBijective
    (fun xt => ⟨(xt.1.1, 2 * a * (xt.1.2 : F) - (xt.1.1 ^ p - xt.1.1)),
      (harcos_square_iff_quadratic htwo _ a b _ ha).mpr
        ((harcos_artinSchreier_eq_iff_quadratic _ a b _ (Units.ne_zero _)).mp xt.2)⟩)
    (by
      constructor
      · intro xt xu h
        apply Subtype.ext
        have hx := congrArg (fun z => z.1.1) h
        have hy := congrArg (fun z => z.1.2) h
        dsimp only at hx hy
        apply Prod.ext hx
        apply Units.val_injective
        rw [hx] at hy
        have hmul : (2 * a) * (xt.1.2 : F) = (2 * a) * (xu.1.2 : F) := by
          linear_combination hy
        exact mul_left_cancel₀ (mul_ne_zero htwo ha) hmul
      · intro xy
        let s := xy.1.1 ^ p - xy.1.1
        let t := (xy.1.2 + s) / (2 * a)
        have hinv : 2 * a * t - s = xy.1.2 :=
          harcos_curve_parameter_inverse htwo s a xy.1.2 ha
        have hquad : a * t ^ 2 - s * t + b = 0 := by
          apply (harcos_square_iff_quadratic htwo s a b t ha).mp
          rw [hinv]
          exact xy.2
        have ht := harcos_quadratic_parameter_nonzero s a b t hb hquad
        refine ⟨⟨(xy.1.1, Units.mk0 t ht), ?_⟩, ?_⟩
        · exact (harcos_artinSchreier_eq_iff_quadratic s a b t ht).mpr hquad
        · apply Subtype.ext
          exact Prod.ext rfl hinv)
end ChangeOfVariables
section Counts
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
theorem harcosCurvePointCount_eq_artinSchreier_pairCount
    (p : ℕ) (htwo : (2 : F) ≠ 0) (a b : F) (ha : a ≠ 0) (hb : b ≠ 0) :
    harcosCurvePointCount p a b =
      (univ.filter fun xt : F × Fˣ =>
        xt.1 ^ p - xt.1 = a * (xt.2 : F) + b / (xt.2 : F)).card := by
  classical
  simpa only [Fintype.card_subtype, harcosCurvePointCount] using
    (Fintype.card_congr (harcosCurveArtinSchreierEquiv p htwo a b ha hb)).symm
theorem harcosCurvePointCount_eq_card_mul_traceZero
    (K : Type*) [Field K] [Fintype K] [DecidableEq K] [Algebra K F]
    (htwo : (2 : F) ≠ 0) (a b : F) (ha : a ≠ 0) (hb : b ≠ 0) :
    harcosCurvePointCount (Fintype.card K) a b =
      Fintype.card K *
        (univ.filter fun t : Fˣ =>
          Algebra.trace K F (a * (t : F) + b / (t : F)) = 0).card := by
  classical
  rw [harcosCurvePointCount_eq_artinSchreier_pairCount _ htwo a b ha hb]
  calc
    _ = ∑ t : Fˣ, (univ.filter fun x : F =>
        x ^ Fintype.card K - x = a * (t : F) + b / (t : F)).card := by
      simp only [card_filter, Fintype.sum_prod_type]
      exact sum_comm
    _ = ∑ t : Fˣ, if Algebra.trace K F (a * (t : F) + b / (t : F)) = 0
        then Fintype.card K else 0 := by
      apply sum_congr rfl
      intro t _
      exact harcos_artinSchreier_fiber_card K F _
    _ = _ := by
      rw [card_filter, mul_sum]
      apply sum_congr rfl
      intro t _
      split_ifs <;> simp
theorem harcosCurvePointCount_eq_prime_mul_traceZero (p : ℕ) [Fact p.Prime]
    [CharP F p] [Algebra (ZMod p) F] (hp2 : p ≠ 2)
    (a b : F) (ha : a ≠ 0) (hb : b ≠ 0) :
    harcosCurvePointCount p a b =
      p * (univ.filter fun t : Fˣ =>
        Algebra.trace (ZMod p) F (a * (t : F) + b * (t : F)⁻¹) = 0).card := by
  have htwo : (2 : F) ≠ 0 := by
    exact_mod_cast CharP.cast_ne_zero_of_ne_of_prime F Nat.prime_two hp2
  simpa only [ZMod.card, div_eq_mul_inv] using
    harcosCurvePointCount_eq_card_mul_traceZero (ZMod p) htwo a b ha hb
end Counts
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
end
section
noncomputable section
open Finset
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
variable (p : ℕ) [Fact p.Prime]
variable (F : Type*) [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod p) F]
def harcosTraceKloosterman (a b m : ZMod p) : ℂ :=
  ∑ t : Fˣ, ZMod.stdAddChar (m * Algebra.trace (ZMod p) F
    (algebraMap (ZMod p) F a * (t : F) +
      algebraMap (ZMod p) F b * (t : F)⁻¹))
theorem harcosTraceKloosterman_zero (a b : ZMod p) :
    harcosTraceKloosterman p F a b 0 = Fintype.card Fˣ := by
  simp [harcosTraceKloosterman]
theorem harcosTraceKloosterman_frequency_sum (a b : ZMod p) :
    ∑ m : ZMod p, harcosTraceKloosterman p F a b m =
      (p : ℂ) * ((univ.filter fun t : Fˣ =>
        Algebra.trace (ZMod p) F
          (algebraMap (ZMod p) F a * (t : F) +
            algebraMap (ZMod p) F b * (t : F)⁻¹) = 0).card : ℂ) := by
  unfold harcosTraceKloosterman
  rw [sum_comm]
  simp_rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar p), ZMod.card]
  rw [card_filter, Nat.cast_sum, mul_sum]
  apply sum_congr rfl
  intro t _
  split_ifs <;> simp
theorem harcosTraceKloosterman_sum_eq_curve [CharP F p]
    (hp2 : p ≠ 2) (a b : ZMod p) (ha : a ≠ 0) (hb : b ≠ 0) :
    ∑ m : ZMod p, harcosTraceKloosterman p F a b m =
      (harcosCurvePointCount p (algebraMap (ZMod p) F a)
        (algebraMap (ZMod p) F b) : ℂ) := by
  rw [harcosTraceKloosterman_frequency_sum,
    harcosCurvePointCount_eq_prime_mul_traceZero p hp2 _ _
      (fun h => ha ((algebraMap (ZMod p) F).injective (h.trans (map_zero _).symm)))
      (fun h => hb ((algebraMap (ZMod p) F).injective (h.trans (map_zero _).symm))),
    Nat.cast_mul]
theorem harcosTraceKloosterman_nonzero_sum_eq_curve [CharP F p]
    (hp2 : p ≠ 2) (a b : ZMod p) (ha : a ≠ 0) (hb : b ≠ 0) :
    ∑ m ∈ (univ : Finset (ZMod p)).erase 0, harcosTraceKloosterman p F a b m =
      (harcosCurvePointCount p (algebraMap (ZMod p) F a)
        (algebraMap (ZMod p) F b) : ℂ) - (Fintype.card F : ℂ) + 1 := by
  have h := sum_erase_add (univ : Finset (ZMod p))
    (fun m => harcosTraceKloosterman p F a b m) (mem_univ 0)
  rw [harcosTraceKloosterman_sum_eq_curve p F hp2 a b ha hb,
    harcosTraceKloosterman_zero, Fintype.card_units,
    Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr (NeZero.ne (Fintype.card F))),
    Nat.cast_one] at h
  linear_combination h
theorem harcosTraceKloosterman_nonzero_sum_bound [CharP F p]
    (hp2 : p ≠ 2) (a b : ZMod p) (ha : a ≠ 0) (hb : b ≠ 0)
    (n : ℕ) (hcard : Fintype.card F = p ^ n) (hn : 4 ≤ n) :
    ‖∑ m ∈ (univ : Finset (ZMod p)).erase 0,
      harcosTraceKloosterman p F a b m‖ ≤
        8 * (p : ℝ) * ⌈Real.sqrt ((p : ℝ) ^ n)⌉₊ + 1 := by
  have ha' : algebraMap (ZMod p) F a ≠ 0 :=
    fun h => ha ((algebraMap (ZMod p) F).injective (h.trans (map_zero _).symm))
  have hb' : algebraMap (ZMod p) F b ≠ 0 :=
    fun h => hb ((algebraMap (ZMod p) F).injective (h.trans (map_zero _).symm))
  have h := harcos_curve_pointCount_bound_of_card_eq_pow p n
    (Fact.out : p.Prime) hp2 _ _ ha' hb' hcard hn
  rw [harcosTraceKloosterman_nonzero_sum_eq_curve p F hp2 a b ha hb, hcard,
    Nat.cast_pow]
  calc
    _ ≤ ‖(harcosCurvePointCount p (algebraMap (ZMod p) F a)
      (algebraMap (ZMod p) F b) : ℂ) - (p : ℂ) ^ n‖ + ‖(1 : ℂ)‖ :=
        norm_add_le _ _
    _ = |(harcosCurvePointCount p (algebraMap (ZMod p) F a)
      (algebraMap (ZMod p) F b) : ℝ) - (p : ℝ) ^ n| + 1 := by
        rw [← Complex.ofReal_natCast, ← Complex.ofReal_natCast p,
          ← Complex.ofReal_pow, ← Complex.ofReal_sub, Complex.norm_real,
          Real.norm_eq_abs, norm_one]
    _ ≤ _ := by linarith
def harcosExtensionKloosterman (a b m : ZMod p) (n : ℕ) : ℂ := by
  letI := Fintype.ofFinite (GaloisField p n)
  letI := Classical.decEq (GaloisField p n)
  exact harcosTraceKloosterman p (GaloisField p n) a b m
theorem harcosExtensionKloosterman_nonzero_sum_bound
    (hp2 : p ≠ 2) (a b : ZMod p) (ha : a ≠ 0) (hb : b ≠ 0)
    (n : ℕ) (hn : 4 ≤ n) :
    ‖∑ m ∈ (univ : Finset (ZMod p)).erase 0,
      harcosExtensionKloosterman p a b m n‖ ≤
        8 * (p : ℝ) * ⌈Real.sqrt ((p : ℝ) ^ n)⌉₊ + 1 := by
  let := Fintype.ofFinite (GaloisField p n)
  let := Classical.decEq (GaloisField p n)
  apply harcosTraceKloosterman_nonzero_sum_bound p (GaloisField p n) hp2 a b ha hb n
  · simpa only [Nat.card_eq_fintype_card] using GaloisField.card p n (by omega)
  · exact hn
theorem harcosExtensionKloosterman_total_growth
    (hp2 : p ≠ 2) (a b : ZMod p) (ha : a ≠ 0) (hb : b ≠ 0)
    (n : ℕ) (hn : 4 ≤ n) :
    ‖∑ m ∈ (univ : Finset (ZMod p)).erase 0,
      harcosExtensionKloosterman p a b m n‖ ≤
        (16 * (p : ℝ) + 1) * Real.sqrt (p : ℝ) ^ n := by
  have hp : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have hroot : 1 ≤ Real.sqrt (p : ℝ) ^ n :=
    one_le_pow₀ (Real.one_le_sqrt.mpr hp)
  have hsqrt : Real.sqrt ((p : ℝ) ^ n) = Real.sqrt (p : ℝ) ^ n := by
    apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    rw [Real.sq_sqrt (by positivity), ← pow_mul, mul_comm n 2, pow_mul,
      Real.sq_sqrt (by positivity)]
  have hceil := Nat.ceil_lt_add_one (Real.sqrt_nonneg ((p : ℝ) ^ n))
  rw [hsqrt] at hceil
  have h := harcosExtensionKloosterman_nonzero_sum_bound p hp2 a b ha hb n hn
  rw [hsqrt] at h
  have hpay : (⌈Real.sqrt (p : ℝ) ^ n⌉₊ : ℝ) ≤ 2 * Real.sqrt (p : ℝ) ^ n := by
    linarith
  nlinarith [mul_le_mul_of_nonneg_left hpay (show 0 ≤ 8 * (p : ℝ) by positivity)]
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
end
section
noncomputable section
open Finset Polynomial
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
variable {p : ℕ} [Fact p.Prime]
def harcosEta (a b : ZMod p) (f : (ZMod p)[X]) : ℂ :=
  if f.coeff 0 = 0 then 0 else
    ZMod.stdAddChar (-a * (f.nextCoeff / f.leadingCoeff) -
      b * (f.coeff 1 / f.coeff 0))
theorem harcosEta_zero (a b : ZMod p) : harcosEta a b 0 = 0 := by
  simp [harcosEta]
theorem harcosEta_C (a b c : ZMod p) :
    harcosEta a b (C c) = if c = 0 then 0 else 1 := by
  simp [harcosEta, nextCoeff_C_eq_zero]
theorem harcosEta_one (a b : ZMod p) : harcosEta a b 1 = 1 := by
  simpa using harcosEta_C a b 1
private theorem nextCoeff_div_leadingCoeff_mul (f g : (ZMod p)[X])
    (hf : f ≠ 0) (hg : g ≠ 0) :
    (f * g).nextCoeff / (f * g).leadingCoeff =
      f.nextCoeff / f.leadingCoeff + g.nextCoeff / g.leadingCoeff := by
  have h := (monic_mul_leadingCoeff_inv hf).nextCoeff_mul
    (monic_mul_leadingCoeff_inv hg)
  rw [show (f * C f.leadingCoeff⁻¹) * (g * C g.leadingCoeff⁻¹) =
      (f * g) * C (f.leadingCoeff⁻¹ * g.leadingCoeff⁻¹) by
        rw [map_mul]; ring] at h
  simpa only [nextCoeff_mul_C, leadingCoeff_mul, mul_inv_rev, div_eq_mul_inv,
    mul_comm g.leadingCoeff⁻¹ f.leadingCoeff⁻¹] using h
theorem harcosEta_mul (a b : ZMod p) (f g : (ZMod p)[X]) :
    harcosEta a b (f * g) = harcosEta a b f * harcosEta a b g := by
  by_cases hf : f.coeff 0 = 0
  · simp [harcosEta, mul_coeff_zero, hf]
  by_cases hg : g.coeff 0 = 0
  · simp [harcosEta, mul_coeff_zero, hg]
  have hf' : f ≠ 0 := by intro h; apply hf; simp [h]
  have hg' : g ≠ 0 := by intro h; apply hg; simp [h]
  have hc : (f * g).coeff 1 / (f * g).coeff 0 =
      f.coeff 1 / f.coeff 0 + g.coeff 1 / g.coeff 0 := by
    rw [mul_coeff_one, mul_coeff_zero]
    field_simp
    ring
  rw [mul_coeff_zero] at hc
  simp only [harcosEta, mul_coeff_zero, mul_ne_zero hf hg, hf, hg, if_false]
  rw [nextCoeff_div_leadingCoeff_mul f g hf' hg', hc,
    ← AddChar.map_add_eq_mul]
  congr 1
  ring
def harcosEtaHom (a b : ZMod p) : (ZMod p)[X] →*₀ ℂ where
  toFun := harcosEta a b
  map_zero' := harcosEta_zero a b
  map_one' := harcosEta_one a b
  map_mul' := harcosEta_mul a b
theorem harcosEta_X_add_C (a b c : ZMod p) :
    harcosEta a b (X + C c) =
      if c = 0 then 0 else ZMod.stdAddChar (-a * c - b * c⁻¹) := by
  simp [harcosEta, nextCoeff_X_add_C]
theorem harcosEta_X_sub_C (a b t : ZMod p) :
    harcosEta a b (X - C t) =
      if t = 0 then 0 else ZMod.stdAddChar (a * t + b * t⁻¹) := by
  simpa [sub_eq_add_neg] using harcosEta_X_add_C a b (-t)
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
end
section
noncomputable section
open Finset Polynomial
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
variable {p : ℕ} [Fact p.Prime]
def harcosMonic (n : ℕ) (v : Fin n → ZMod p) : (ZMod p)[X] :=
  X ^ n + Polynomial.ofFn n v
theorem harcosMonic_monic (n : ℕ) (v : Fin n → ZMod p) :
    (harcosMonic n v).Monic := by
  apply (monic_X_pow n).add_of_left
  simpa using Polynomial.ofFn_degree_lt v
theorem harcosMonic_natDegree (n : ℕ) (v : Fin n → ZMod p) :
    (harcosMonic n v).natDegree = n := by
  unfold harcosMonic
  rw [natDegree_add_eq_left_of_degree_lt, natDegree_X_pow]
  simpa using Polynomial.ofFn_degree_lt v
theorem harcosMonic_coeff_lt (n : ℕ) (v : Fin n → ZMod p) (i : ℕ)
    (hi : i < n) : (harcosMonic n v).coeff i = v ⟨i, hi⟩ := by
  simp [harcosMonic, Polynomial.ofFn_coeff_eq_val_of_lt v hi, ne_of_lt hi]
theorem harcosMonic_unique (n : ℕ) (f : (ZMod p)[X])
    (hm : f.Monic) (hd : f.natDegree = n) :
    ∃! v : Fin n → ZMod p, harcosMonic n v = f := by
  refine ⟨fun i ↦ f.coeff i, ?_, ?_⟩
  · ext i
    rcases lt_trichotomy i n with hi | hi | hi
    · exact harcosMonic_coeff_lt n _ i hi
    · subst i
      have he : (harcosMonic n (fun i ↦ f.coeff i)).coeff n = 1 := by
        simpa only [Polynomial.leadingCoeff, harcosMonic_natDegree] using
          (harcosMonic_monic n (fun i ↦ f.coeff i)).leadingCoeff
      rw [he, ← hd, coeff_natDegree, hm.leadingCoeff]
    · rw [coeff_eq_zero_of_natDegree_lt (by rwa [harcosMonic_natDegree]),
        coeff_eq_zero_of_natDegree_lt (by rwa [hd])]
  · intro v hv
    funext i
    have h := congrArg (fun g : (ZMod p)[X] ↦ g.coeff i) hv
    simpa only [harcosMonic_coeff_lt n v i i.isLt] using h
theorem harcosMonic_injective (n : ℕ) :
    Function.Injective (harcosMonic (p := p) n) := by
  intro v w h
  funext i
  have hc := congrArg (fun f : (ZMod p)[X] ↦ f.coeff i) h
  simpa only [harcosMonic_coeff_lt n v i i.isLt,
    harcosMonic_coeff_lt n w i i.isLt] using hc
def harcosMonicPolynomials (p n : ℕ) [Fact p.Prime] : Finset (ZMod p)[X] :=
  Finset.univ.image (harcosMonic n)
theorem mem_harcosMonicPolynomials (n : ℕ) (f : (ZMod p)[X]) :
    f ∈ harcosMonicPolynomials p n ↔ f.Monic ∧ f.natDegree = n := by
  classical
  constructor
  · intro hf
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hf
    exact ⟨harcosMonic_monic n v, harcosMonic_natDegree n v⟩
  · rintro ⟨hm, hd⟩
    obtain ⟨v, hv, _⟩ := harcosMonic_unique n f hm hd
    exact Finset.mem_image.mpr ⟨v, Finset.mem_univ _, hv⟩
theorem harcosMonic_zero (v : Fin 0 → ZMod p) : harcosMonic 0 v = 1 := by
  simp [harcosMonic]
theorem harcosMonic_one (v : Fin 1 → ZMod p) :
    harcosMonic 1 v = X + C (v 0) := by
  unfold harcosMonic
  rw [pow_one]
  congr 1
  ext i
  cases i with
  | zero => simp [Polynomial.ofFn_coeff_eq_val_of_lt]
  | succ i =>
    simp [Polynomial.ofFn_coeff_eq_zero_of_ge v (by omega : 1 ≤ i + 1)]
def harcosCoefficient (a b : ZMod p) (n : ℕ) : ℂ :=
  ∑ v : Fin n → ZMod p, harcosEta a b (harcosMonic n v)
theorem harcosCoefficient_eq_sum_monic (a b : ZMod p) (n : ℕ) :
    harcosCoefficient a b n =
      ∑ f ∈ harcosMonicPolynomials p n, harcosEta a b f := by
  classical
  rw [harcosMonicPolynomials, Finset.sum_image]
  · rfl
  · intro v _ w _ h
    exact harcosMonic_injective n h
theorem harcosCoefficient_zero (a b : ZMod p) : harcosCoefficient a b 0 = 1 := by
  simp [harcosCoefficient, harcosMonic_zero, harcosEta_one]
theorem harcosCoefficient_one (a : ZMod p) (b : ℤ) :
    harcosCoefficient a (b : ZMod p) 1 = completeKloosterman p a b := by
  classical
  rw [harcosCoefficient, completeKloosterman_eq]
  calc
    ∑ v : Fin 1 → ZMod p, harcosEta a (b : ZMod p) (harcosMonic 1 v) =
        ∑ t : ZMod p, harcosEta a (b : ZMod p) (X - C t) := by
      apply Fintype.sum_bijective (fun v : Fin 1 → ZMod p ↦ -v 0)
      · constructor
        · intro v w h
          funext i
          have hi : i = 0 := Subsingleton.elim _ _
          simpa only [hi] using neg_injective h
        · intro t
          exact ⟨fun _ ↦ -t, neg_neg t⟩
      · intro v
        simp [harcosMonic_one, sub_eq_add_neg]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro t _
      rw [harcosEta_X_sub_C]
      by_cases ht : t = 0 <;> simp [ht, isUnit_iff_ne_zero]
theorem harcosEta_monic_coefficients (a b : ZMod p) (n : ℕ)
    (hn : 2 ≤ n) (v : Fin n → ZMod p) :
    harcosEta a b (harcosMonic n v) =
      if v ⟨0, by omega⟩ = 0 then 0 else
        ZMod.stdAddChar (-a * v ⟨n - 1, by omega⟩ -
          b * (v ⟨1, by omega⟩ / v ⟨0, by omega⟩)) := by
  have hn' : 0 < (harcosMonic n v).natDegree := by
    rw [harcosMonic_natDegree]; omega
  simp only [harcosEta, nextCoeff_of_natDegree_pos hn', harcosMonic_natDegree,
    (harcosMonic_monic n v).leadingCoeff, div_one,
    harcosMonic_coeff_lt n v 0 (by omega),
    harcosMonic_coeff_lt n v 1 (by omega),
    harcosMonic_coeff_lt n v (n - 1) (by omega)]
private theorem sum_snoc (n : ℕ) (f : (Fin (n + 1) → ZMod p) → ℂ) :
    ∑ v, f v = ∑ t : ZMod p, ∑ w : Fin n → ZMod p, f (Fin.snoc w t) := by
  calc
    _ = ∑ z : ZMod p × (Fin n → ZMod p), f (Fin.snoc z.2 z.1) :=
      Fintype.sum_equiv (Fin.snocEquiv (fun _ : Fin (n + 1) ↦ ZMod p)).symm
        _ _ (fun _ ↦ by simp [Fin.snocEquiv])
    _ = _ := Fintype.sum_prod_type _
private theorem sum_char_mul (c : ZMod p) :
    ∑ t : ZMod p, ZMod.stdAddChar (c * t) = if c = 0 then (p : ℂ) else 0 := by
  by_cases hc : c = 0
  · simp [hc]
  · rw [if_neg hc]
    exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar p hc)
theorem harcosCoefficient_ge_three (a b : ZMod p) (ha : a ≠ 0)
    (n : ℕ) (hn : 3 ≤ n) : harcosCoefficient a b n = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [show 3 + m = (m + 2) + 1 by omega, harcosCoefficient, sum_snoc, sum_comm]
  apply Finset.sum_eq_zero
  intro w _
  have he (t : ZMod p) :
      harcosEta a b (harcosMonic (m + 2 + 1) (Fin.snoc w t)) =
        if w ⟨0, by omega⟩ = 0 then 0 else
          ZMod.stdAddChar (-a * t) *
            ZMod.stdAddChar (-b * (w ⟨1, by omega⟩ / w ⟨0, by omega⟩)) := by
    rw [harcosEta_monic_coefficients a b _ (by omega)]
    simp [Fin.snoc, Fin.castLT, sub_eq_add_neg, AddChar.map_add_eq_mul]
  simp_rw [he]
  by_cases hw : w ⟨0, by omega⟩ = 0
  · simp only [hw, if_true, sum_const_zero]
  · simp only [hw, if_false, ← Finset.sum_mul, sum_char_mul, neg_ne_zero.mpr ha,
      if_false, zero_mul]
private theorem sum_fin_one (f : ZMod p → ℂ) :
    ∑ v : Fin 1 → ZMod p, f (v 0) = ∑ c : ZMod p, f c := by
  refine Fintype.sum_bijective (fun v : Fin 1 → ZMod p ↦ v 0) ?_ _ _ (fun _ ↦ rfl)
  constructor
  · intro v w h
    funext i
    simpa only [show i = 0 from Subsingleton.elim _ _] using h
  · intro c
    exact ⟨fun _ ↦ c, rfl⟩
theorem harcosCoefficient_two_sum (a b : ZMod p) :
    harcosCoefficient a b 2 =
      ∑ c : ZMod p, if c = 0 then 0 else
        ∑ t : ZMod p, ZMod.stdAddChar ((-a - b / c) * t) := by
  rw [harcosCoefficient, show 2 = 1 + 1 from rfl, sum_snoc]
  have he (t : ZMod p) (w : Fin 1 → ZMod p) :
      harcosEta a b (harcosMonic 2 (Fin.snoc w t)) =
        if w 0 = 0 then 0 else ZMod.stdAddChar ((-a - b / w 0) * t) := by
    rw [harcosEta_monic_coefficients a b 2 (by omega)]
    simp only [Fin.snoc, Fin.castLT, Fin.val_mk]
    simp
    congr 2
    ring
  simp_rw [he]
  conv_lhs =>
    arg 2
    ext t
    rw [sum_fin_one (fun c ↦ if c = 0 then 0 else
      ZMod.stdAddChar ((-a - b / c) * t))]
  rw [sum_comm]
  apply sum_congr rfl
  intro c _
  by_cases hc : c = 0 <;> simp [hc]
theorem harcosCoefficient_two (a b : ZMod p) (ha : a ≠ 0) (hb : b ≠ 0) :
    harcosCoefficient a b 2 = (p : ℂ) := by
  classical
  rw [harcosCoefficient_two_sum]
  simp_rw [sum_char_mul]
  have hroot : -b / a ≠ 0 := div_ne_zero (neg_ne_zero.mpr hb) ha
  have hz (c : ZMod p) (hc : c ≠ 0) : -a - b / c = 0 ↔ c = -b / a := by
    field_simp
    constructor <;> intro h <;> linear_combination -h
  rw [Finset.sum_eq_single (-b / a)]
  · rw [if_neg hroot, if_pos ((hz _ hroot).2 rfl)]
  · intro c _ hc
    by_cases hc0 : c = 0
    · simp [hc0]
    · rw [if_neg hc0, if_neg (fun h ↦ hc ((hz c hc0).1 h))]
  · simp
def harcosLSeries (a b : ZMod p) : PowerSeries ℂ :=
  PowerSeries.mk (harcosCoefficient a b)
def harcosLPolynomial (a b : ZMod p) : ℂ[X] :=
  ∑ n ∈ Finset.range 3, Polynomial.monomial n (harcosCoefficient a b n)
theorem harcosLPolynomial_coeff (a b : ZMod p) (ha : a ≠ 0) (n : ℕ) :
    (harcosLPolynomial a b).coeff n = harcosCoefficient a b n := by
  classical
  simp only [harcosLPolynomial, finsetSum_coeff, coeff_monomial]
  by_cases hn : n < 3
  · simp [hn]
  · rw [harcosCoefficient_ge_three a b ha n (by omega)]
    apply Finset.sum_eq_zero
    intro i hi
    rw [if_neg (by have := Finset.mem_range.mp hi; omega)]
theorem harcosLSeries_eq_polynomial (a b : ZMod p) (ha : a ≠ 0) :
    harcosLSeries a b = (harcosLPolynomial a b : PowerSeries ℂ) := by
  ext n
  simp [harcosLSeries, harcosLPolynomial_coeff a b ha]
theorem harcosLPolynomial_eq_coefficients (a b : ZMod p) :
    harcosLPolynomial a b =
      1 + C (harcosCoefficient a b 1) * X + C (harcosCoefficient a b 2) * X ^ 2 := by
  simp [harcosLPolynomial, Finset.sum_range_succ, harcosCoefficient_zero,
    ← C_mul_X_pow_eq_monomial]
def harcosReciprocalRootPlus (a b : ZMod p) : ℂ :=
  (-harcosCoefficient a b 1 +
    Complex.sqrt ((harcosCoefficient a b 1) ^ 2 - 4 * harcosCoefficient a b 2)) / 2
def harcosReciprocalRootMinus (a b : ZMod p) : ℂ :=
  (-harcosCoefficient a b 1 -
    Complex.sqrt ((harcosCoefficient a b 1) ^ 2 - 4 * harcosCoefficient a b 2)) / 2
theorem harcosReciprocalRoots_add (a b : ZMod p) :
    harcosReciprocalRootPlus a b + harcosReciprocalRootMinus a b =
      -harcosCoefficient a b 1 := by
  unfold harcosReciprocalRootPlus harcosReciprocalRootMinus
  ring
theorem harcosReciprocalRoots_mul (a b : ZMod p) :
    harcosReciprocalRootPlus a b * harcosReciprocalRootMinus a b =
      harcosCoefficient a b 2 := by
  have hs : Complex.sqrt ((harcosCoefficient a b 1) ^ 2 -
      4 * harcosCoefficient a b 2) ^ 2 =
        (harcosCoefficient a b 1) ^ 2 - 4 * harcosCoefficient a b 2 := by
    exact Complex.cpow_nat_inv_pow _ (by norm_num : (2 : ℕ) ≠ 0)
  unfold harcosReciprocalRootPlus harcosReciprocalRootMinus
  linear_combination -hs / 4
theorem harcosLPolynomial_factorization (a b : ZMod p) :
    harcosLPolynomial a b =
      (1 - C (harcosReciprocalRootPlus a b) * X) *
        (1 - C (harcosReciprocalRootMinus a b) * X) := by
  rw [harcosLPolynomial_eq_coefficients, ← harcosReciprocalRoots_mul,
    show harcosCoefficient a b 1 =
      -(harcosReciprocalRootPlus a b + harcosReciprocalRootMinus a b) by
        rw [harcosReciprocalRoots_add, neg_neg],
    map_neg, map_add, map_mul]
  ring
theorem harcosLSeries_factorization (a b : ZMod p) (ha : a ≠ 0) :
    harcosLSeries a b =
      (1 - PowerSeries.C (harcosReciprocalRootPlus a b) * PowerSeries.X) *
        (1 - PowerSeries.C (harcosReciprocalRootMinus a b) * PowerSeries.X) := by
  rw [harcosLSeries_eq_polynomial a b ha, harcosLPolynomial_factorization]
  simp
theorem harcosReciprocalRoots_mul_prime (a b : ZMod p) (ha : a ≠ 0) (hb : b ≠ 0) :
    harcosReciprocalRootPlus a b * harcosReciprocalRootMinus a b = (p : ℂ) := by
  rw [harcosReciprocalRoots_mul, harcosCoefficient_two a b ha hb]
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
end
section
noncomputable section
open Finset Polynomial UniqueFactorizationMonoid
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
variable {p : ℕ} [Fact p.Prime]
def harcosEulerCoefficient (η : (ZMod p)[X] →* ℂ) (n : ℕ) : ℂ :=
  ∑ f ∈ harcosMonicPolynomials p n, η f
def harcosEulerMarked (η : (ZMod p)[X] →* ℂ) (k : (ZMod p)[X]) (n : ℕ) : ℂ :=
  ∑ f ∈ harcosMonicPolynomials p n, ((normalizedFactors f).count k : ℂ) * η f
def harcosEulerPrimes (p n : ℕ) [Fact p.Prime] : Finset (ZMod p)[X] := by
  classical
  exact (range (n + 1)).biUnion fun d ↦
    (harcosMonicPolynomials p d).filter Irreducible
theorem mem_harcosEulerPrimes (n : ℕ) (k : (ZMod p)[X]) :
    k ∈ harcosEulerPrimes p n ↔ k.Monic ∧ Irreducible k ∧ k.natDegree ≤ n := by
  classical
  simp only [harcosEulerPrimes, mem_biUnion, mem_range, mem_filter,
    mem_harcosMonicPolynomials]
  constructor
  · rintro ⟨d, hd, ⟨hm, he⟩, hi⟩
    exact ⟨hm, hi, by omega⟩
  · rintro ⟨hm, hi, hd⟩
    exact ⟨k.natDegree, by omega, ⟨hm, rfl⟩, hi⟩
private theorem euler_count_eq_zero_of_not_dvd (k f : (ZMod p)[X]) (h : ¬ k ∣ f) :
    (normalizedFactors f).count k = 0 := by
  classical
  apply Multiset.count_eq_zero.mpr
  intro hm
  exact h (dvd_of_mem_normalizedFactors hm)
private theorem euler_count_mul (k f : (ZMod p)[X]) (hk : k.Monic)
    (hi : Irreducible k) (hf : f.Monic) :
    (normalizedFactors (k * f)).count k = 1 + (normalizedFactors f).count k := by
  classical
  rw [normalizedFactors_mul hk.ne_zero hf.ne_zero,
    normalizedFactors_irreducible hi, hk.normalize_eq_self, Multiset.count_add]
  simp
theorem harcosEulerMarked_eq_zero (η : (ZMod p)[X] →* ℂ)
    (k : (ZMod p)[X]) (n : ℕ) (hn : n < k.natDegree) :
    harcosEulerMarked η k n = 0 := by
  classical
  apply sum_eq_zero
  intro f hf
  obtain ⟨hm, hd⟩ := (mem_harcosMonicPolynomials n f).mp hf
  have hnd : ¬ k ∣ f := by
    intro h
    have := natDegree_le_of_dvd h hm.ne_zero
    omega
  simp [euler_count_eq_zero_of_not_dvd k f hnd]
theorem harcosEulerMarked_add_degree (η : (ZMod p)[X] →* ℂ)
    (k : (ZMod p)[X]) (hk : k.Monic) (hi : Irreducible k) (n : ℕ) :
    harcosEulerMarked η k (k.natDegree + n) =
      η k * (harcosEulerCoefficient η n + harcosEulerMarked η k n) := by
  classical
  unfold harcosEulerMarked harcosEulerCoefficient
  rw [← sum_add_distrib, mul_sum]
  have hfilter :
      (∑ f ∈ harcosMonicPolynomials p (k.natDegree + n),
          ((normalizedFactors f).count k : ℂ) * η f) =
        ∑ f ∈ (harcosMonicPolynomials p (k.natDegree + n)).filter (k ∣ ·),
          ((normalizedFactors f).count k : ℂ) * η f := by
    symm
    apply sum_subset (filter_subset _ _)
    intro f hf hnf
    have hnd : ¬ k ∣ f := by simpa [hf] using hnf
    simp [euler_count_eq_zero_of_not_dvd k f hnd]
  rw [hfilter]
  symm
  apply sum_bij (fun f _ ↦ k * f)
  · intro f hf
    obtain ⟨hm, hd⟩ := (mem_harcosMonicPolynomials n f).mp hf
    exact mem_filter.mpr ⟨(mem_harcosMonicPolynomials _ _).mpr
      ⟨hk.mul hm, by rw [hk.natDegree_mul hm, hd]⟩, dvd_mul_right k f⟩
  · intro f _ g _ he
    exact mul_left_cancel₀ hk.ne_zero he
  · intro f hf
    obtain ⟨hfm, hd⟩ := (mem_harcosMonicPolynomials _ _).mp (mem_filter.mp hf).1
    obtain ⟨g, rfl⟩ := (mem_filter.mp hf).2
    have hg := hk.of_mul_monic_left hfm
    refine ⟨g, (mem_harcosMonicPolynomials _ _).mpr ⟨hg, ?_⟩, rfl⟩
    rw [hk.natDegree_mul hg] at hd
    omega
  · intro f hf
    have hm := ((mem_harcosMonicPolynomials n f).mp hf).1
    rw [euler_count_mul k f hk hi hm, map_mul, Nat.cast_add, Nat.cast_one]
    ring
private theorem euler_degree_sum (f : (ZMod p)[X]) (hf : f.Monic) :
    ((normalizedFactors f).map natDegree).sum = f.natDegree := by
  have hprod : (normalizedFactors f).prod = f := by
    simpa [hf.leadingCoeff] using leadingCoeff_mul_prod_normalizedFactors f
  rw [← natDegree_multiset_prod _ (zero_notMem_normalizedFactors f), hprod]
theorem harcosEuler_degree_marked (η : (ZMod p)[X] →* ℂ) (n : ℕ) :
    (n : ℂ) * harcosEulerCoefficient η n =
      ∑ k ∈ harcosEulerPrimes p n, (k.natDegree : ℂ) * harcosEulerMarked η k n := by
  classical
  unfold harcosEulerCoefficient harcosEulerMarked
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro f hf
  obtain ⟨hm, hd⟩ := (mem_harcosMonicPolynomials n f).mp hf
  have hsub : (normalizedFactors f).toFinset ⊆ harcosEulerPrimes p n := by
    intro k hk
    obtain ⟨hi, hkm, hkd⟩ :=
      (Polynomial.mem_normalizedFactors_iff hm.ne_zero).mp (Multiset.mem_toFinset.mp hk)
    exact (mem_harcosEulerPrimes n k).mpr
      ⟨hkm, hi, hd ▸ natDegree_le_of_dvd hkd hm.ne_zero⟩
  have hs : ∑ k ∈ harcosEulerPrimes p n,
      k.natDegree * (normalizedFactors f).count k = n := by
    have hdeg := euler_degree_sum f hm
    rw [sum_multiset_map_count, hd] at hdeg
    calc
      _ = ∑ k ∈ (normalizedFactors f).toFinset,
          (normalizedFactors f).count k • k.natDegree := by
        simp only [nsmul_eq_mul, mul_comm]
        symm
        apply sum_subset hsub
        intro k _ hk
        have hnot : k ∉ normalizedFactors f := fun h => hk (Multiset.mem_toFinset.mpr h)
        simp [Multiset.count_eq_zero.mpr hnot]
      _ = n := hdeg
  have hsc := congrArg (fun x : ℕ ↦ (x : ℂ)) hs
  push_cast at hsc
  rw [← hsc, sum_mul]
  apply sum_congr rfl
  intro k _
  ring
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
end
section
noncomputable section
open Finset
open scoped Polynomial
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
def harcosEulerGeometric (d : ℕ) (c : ℂ) : PowerSeries ℂ :=
  PowerSeries.mk fun n ↦ if d ∣ n then c ^ (n / d) else 0
theorem harcosEulerGeometric_step (d : ℕ) (hd : 0 < d) (c : ℂ) :
    harcosEulerGeometric d c =
      1 + PowerSeries.C c * PowerSeries.X ^ d * harcosEulerGeometric d c := by
  apply PowerSeries.ext
  intro n
  rw [map_add, mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
  by_cases hn : d ≤ n
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
    have hne : d + m ≠ 0 := by omega
    simp only [harcosEulerGeometric, PowerSeries.coeff_mk, PowerSeries.coeff_one,
      if_neg hne, zero_add, Nat.le_add_right, if_true, Nat.add_sub_cancel_left,
      Nat.dvd_add_self_left, Nat.add_div_left _ hd]
    split_ifs <;> simp [pow_succ, mul_comm]
  · have hlt : n < d := by omega
    simp only [if_neg hn, mul_zero, add_zero, harcosEulerGeometric,
      PowerSeries.coeff_mk, PowerSeries.coeff_one]
    by_cases hz : n = 0
    · simp [hz]
    · rw [if_neg hz, if_neg]
      exact fun h ↦ (Nat.le_of_dvd (Nat.pos_of_ne_zero hz) h).not_gt hlt
theorem harcosEulerGeometric_mul (d : ℕ) (hd : 0 < d) (c : ℂ) :
    (1 - PowerSeries.C c * PowerSeries.X ^ d) * harcosEulerGeometric d c = 1 := by
  have h := harcosEulerGeometric_step d hd c
  linear_combination h
variable {p : ℕ} [Fact p.Prime]
def harcosEulerSeries (η : (ZMod p)[X] →* ℂ) : PowerSeries ℂ :=
  PowerSeries.mk (harcosEulerCoefficient η)
private def eulerMarkedSeries (η : (ZMod p)[X] →* ℂ) (k : (ZMod p)[X]) :
    PowerSeries ℂ :=
  PowerSeries.mk (harcosEulerMarked η k)
private theorem eulerMarkedSeries_step (η : (ZMod p)[X] →* ℂ)
    (k : (ZMod p)[X]) (hk : k.Monic) (hi : Irreducible k) :
    eulerMarkedSeries η k = PowerSeries.C (η k) * PowerSeries.X ^ k.natDegree *
      (harcosEulerSeries η + eulerMarkedSeries η k) := by
  apply PowerSeries.ext
  intro n
  rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
  by_cases hn : k.natDegree ≤ n
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
    simp only [Nat.le_add_right, if_true, Nat.add_sub_cancel_left,
      map_add, eulerMarkedSeries, harcosEulerSeries, PowerSeries.coeff_mk]
    exact harcosEulerMarked_add_degree η k hk hi m
  · simp only [if_neg hn, mul_zero, eulerMarkedSeries, PowerSeries.coeff_mk]
    exact harcosEulerMarked_eq_zero η k n (by omega)
theorem harcosEulerMarked_series (η : (ZMod p)[X] →* ℂ)
    (k : (ZMod p)[X]) (hk : k.Monic) (hi : Irreducible k) :
    PowerSeries.mk (harcosEulerMarked η k) =
      (harcosEulerGeometric k.natDegree (η k) - 1) * harcosEulerSeries η := by
  have hd : 0 < k.natDegree := hi.natDegree_pos
  have hs := eulerMarkedSeries_step η k hk hi
  have hg := harcosEulerGeometric_mul k.natDegree hd (η k)
  change eulerMarkedSeries η k = _
  calc
    eulerMarkedSeries η k =
        ((1 - PowerSeries.C (η k) * PowerSeries.X ^ k.natDegree) *
          harcosEulerGeometric k.natDegree (η k)) * eulerMarkedSeries η k := by rw [hg, one_mul]
    _ = (harcosEulerGeometric k.natDegree (η k) - 1) * harcosEulerSeries η := by
      linear_combination harcosEulerGeometric k.natDegree (η k) * hs -
        harcosEulerSeries η * hg
def harcosEulerLog (η : (ZMod p)[X] →* ℂ) (N : ℕ) : PowerSeries ℂ :=
  ∑ k ∈ harcosEulerPrimes p N, PowerSeries.C (k.natDegree : ℂ) *
    (harcosEulerGeometric k.natDegree (η k) - 1)
theorem harcosEulerLog_mul_coeff (η : (ZMod p)[X] →* ℂ) (N n : ℕ) (hn : n ≤ N) :
    PowerSeries.coeff n (harcosEulerLog η N * harcosEulerSeries η) =
      (n : ℂ) * harcosEulerCoefficient η n := by
  classical
  rw [harcosEulerLog, sum_mul, map_sum]
  calc
    _ = ∑ k ∈ harcosEulerPrimes p N,
        (k.natDegree : ℂ) * harcosEulerMarked η k n := by
      apply sum_congr rfl
      intro k hk
      obtain ⟨hkm, hki, _⟩ := (mem_harcosEulerPrimes N k).mp hk
      rw [mul_assoc, ← harcosEulerMarked_series η k hkm hki,
        PowerSeries.coeff_C_mul, PowerSeries.coeff_mk]
    _ = _ := by
      rw [harcosEuler_degree_marked η n]
      symm
      apply sum_subset
      · intro k hk
        obtain ⟨hkm, hki, hkd⟩ := (mem_harcosEulerPrimes n k).mp hk
        exact (mem_harcosEulerPrimes N k).mpr ⟨hkm, hki, hkd.trans hn⟩
      · intro k hk hkn
        obtain ⟨hkm, hki, _⟩ := (mem_harcosEulerPrimes N k).mp hk
        have hd : n < k.natDegree := by
          by_contra! h
          exact hkn ((mem_harcosEulerPrimes n k).mpr ⟨hkm, hki, h⟩)
        rw [harcosEulerMarked_eq_zero η k n hd, mul_zero]
def harcosEulerLogCoefficient (η : (ZMod p)[X] →* ℂ) (n : ℕ) : ℂ := by
  classical
  exact ∑ d ∈ n.divisors, (d : ℂ) *
    ∑ k ∈ (harcosMonicPolynomials p d).filter Irreducible, η k ^ (n / d)
theorem harcosEulerLog_coeff (η : (ZMod p)[X] →* ℂ) (N n : ℕ) (hn : n ≤ N) :
    PowerSeries.coeff n (harcosEulerLog η N) = harcosEulerLogCoefficient η n := by
  classical
  by_cases hz : n = 0
  · subst n
    simp [harcosEulerLog, harcosEulerGeometric, harcosEulerLogCoefficient]
  rw [harcosEulerLog, map_sum]
  simp_rw [PowerSeries.coeff_C_mul, map_sub, harcosEulerGeometric,
    PowerSeries.coeff_mk, PowerSeries.coeff_one, if_neg hz, sub_zero]
  rw [harcosEulerPrimes, sum_biUnion]
  · have hfilter : (range (N + 1)).filter (· ∣ n) = n.divisors := by
      ext d
      simp only [mem_filter, mem_range, Nat.mem_divisors]
      constructor
      · exact fun h ↦ ⟨h.2, hz⟩
      · intro h
        exact ⟨by have := Nat.le_of_dvd (Nat.pos_of_ne_zero hz) h.1; omega, h.1⟩
    calc
      _ = ∑ d ∈ range (N + 1), if d ∣ n then (d : ℂ) *
          ∑ k ∈ (harcosMonicPolynomials p d).filter Irreducible,
            η k ^ (n / d) else 0 := by
        apply sum_congr rfl
        intro d _
        by_cases hd : d ∣ n
        · rw [if_pos hd, mul_sum]
          apply sum_congr rfl
          intro k hk
          have hkdeg := ((mem_harcosMonicPolynomials d k).mp (mem_filter.mp hk).1).2
          rw [hkdeg, if_pos hd]
        · rw [if_neg hd]
          apply sum_eq_zero
          intro k hk
          have hkdeg := ((mem_harcosMonicPolynomials d k).mp (mem_filter.mp hk).1).2
          rw [hkdeg, if_neg hd, mul_zero]
      _ = _ := by rw [← sum_filter, hfilter]; rfl
  · intro d _ e _ hde
    apply disjoint_left.mpr
    intro k hk hk'
    have hd := ((mem_harcosMonicPolynomials d k).mp (mem_filter.mp hk).1).2
    have he := ((mem_harcosMonicPolynomials e k).mp (mem_filter.mp hk').1).2
    exact hde (hd.symm.trans he)
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
end
section
noncomputable section
open Finset
open scoped Polynomial
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
private theorem euler_coeff_cancel (A F G : PowerSeries ℂ)
    (hA : PowerSeries.constantCoeff A = 1) (N : ℕ)
    (h : ∀ n ≤ N, PowerSeries.coeff n (F * A) = PowerSeries.coeff n (G * A)) :
    PowerSeries.coeff N F = PowerSeries.coeff N G := by
  obtain ⟨u, hu⟩ := PowerSeries.isUnit_iff_constantCoeff.mpr
    (show IsUnit (PowerSeries.constantCoeff A) by rw [hA]; exact isUnit_one)
  have he : PowerSeries.coeff N ((F * A) * (↑u⁻¹ : PowerSeries ℂ)) =
      PowerSeries.coeff N ((G * A) * (↑u⁻¹ : PowerSeries ℂ)) := by
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    apply sum_congr rfl
    intro ij hij
    rw [h ij.1 (by have := mem_antidiagonal.mp hij; omega)]
  simpa [mul_assoc, ← hu] using he
private def eulerRootLog (α β : ℂ) : PowerSeries ℂ :=
  -((harcosEulerGeometric 1 α - 1) + (harcosEulerGeometric 1 β - 1))
private theorem eulerRootLog_mul (α β : ℂ) :
    eulerRootLog α β *
        ((1 - PowerSeries.C α * PowerSeries.X) * (1 - PowerSeries.C β * PowerSeries.X)) =
      PowerSeries.X * (PowerSeries.derivative ℂ)
        ((1 - PowerSeries.C α * PowerSeries.X) * (1 - PowerSeries.C β * PowerSeries.X)) := by
  have ha := harcosEulerGeometric_mul 1 (by omega) α
  have hb := harcosEulerGeometric_mul 1 (by omega) β
  simp only [pow_one] at ha hb
  simp only [eulerRootLog, Derivation.leibniz, map_sub, PowerSeries.derivative_one,
    PowerSeries.derivative_C, PowerSeries.derivative_X, smul_eq_mul,
    mul_zero, mul_one, zero_sub]
  linear_combination
    -(1 - PowerSeries.C β * PowerSeries.X) * ha -
    (1 - PowerSeries.C α * PowerSeries.X) * hb
private theorem eulerRootLog_coeff (α β : ℂ) (n : ℕ) (hn : n ≠ 0) :
    PowerSeries.coeff n (eulerRootLog α β) = -(α ^ n + β ^ n) := by
  simp [eulerRootLog, harcosEulerGeometric, PowerSeries.coeff_one, hn]
variable {p : ℕ} [Fact p.Prime]
theorem harcosEulerCoefficient_zero (η : (ZMod p)[X] →* ℂ) :
    harcosEulerCoefficient η 0 = 1 := by
  classical
  simp [harcosEulerCoefficient, harcosMonicPolynomials, harcosMonic_zero]
theorem harcosEulerLogCoefficient_eq_powerSum (η : (ZMod p)[X] →* ℂ) (α β : ℂ)
    (hA : harcosEulerSeries η =
      (1 - PowerSeries.C α * PowerSeries.X) * (1 - PowerSeries.C β * PowerSeries.X))
    (n : ℕ) (hn : n ≠ 0) :
    harcosEulerLogCoefficient η n = -(α ^ n + β ^ n) := by
  have h0 : PowerSeries.constantCoeff (harcosEulerSeries η) = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, harcosEulerSeries,
      PowerSeries.coeff_mk, harcosEulerCoefficient_zero]
  have he := euler_coeff_cancel (harcosEulerSeries η)
    (harcosEulerLog η n) (eulerRootLog α β) h0 n (by
      intro j hj
      rw [harcosEulerLog_mul_coeff η n j hj, hA, eulerRootLog_mul, ← hA]
      cases j with
      | zero => simp
      | succ j =>
          rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative,
            harcosEulerSeries, PowerSeries.coeff_mk]
          push_cast
          ring)
  rw [harcosEulerLog_coeff η n n le_rfl, eulerRootLog_coeff α β n hn] at he
  exact he
theorem harcosEulerSeries_character (a b : ZMod p) :
    harcosEulerSeries (harcosEtaHom a b).toMonoidHom = harcosLSeries a b := by
  apply PowerSeries.ext
  intro n
  rw [harcosEulerSeries, harcosLSeries, PowerSeries.coeff_mk, PowerSeries.coeff_mk,
    harcosCoefficient_eq_sum_monic]
  rfl
theorem harcosEuler_character_reciprocalRoots (a b : ZMod p) (ha : a ≠ 0)
    (n : ℕ) (hn : n ≠ 0) :
    harcosEulerLogCoefficient (harcosEtaHom a b).toMonoidHom n =
      -(harcosReciprocalRootPlus a b ^ n + harcosReciprocalRootMinus a b ^ n) := by
  apply harcosEulerLogCoefficient_eq_powerSum _ _ _ _ n hn
  rw [harcosEulerSeries_character]
  exact harcosLSeries_factorization a b ha
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
end
section
noncomputable section
open Finset
open scoped Polynomial
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
variable {p : ℕ} [Fact p.Prime]
def harcosEulerNonzeroPrimes (p n : ℕ) [Fact p.Prime] : Finset (ZMod p)[X] := by
  classical
  exact (harcosEulerPrimes p n).filter fun k ↦ k.coeff 0 ≠ 0 ∧ k.natDegree ∣ n
theorem mem_harcosEulerNonzeroPrimes (n : ℕ) (hn : n ≠ 0) (k : (ZMod p)[X]) :
    k ∈ harcosEulerNonzeroPrimes p n ↔
      k.Monic ∧ Irreducible k ∧ k.coeff 0 ≠ 0 ∧ k.natDegree ∣ n := by
  classical
  simp only [harcosEulerNonzeroPrimes, mem_filter, mem_harcosEulerPrimes]
  constructor
  · exact fun ⟨⟨hm, hi, _⟩, hc, hd⟩ ↦ ⟨hm, hi, hc, hd⟩
  · rintro ⟨hm, hi, hc, hd⟩
    exact ⟨⟨hm, hi, Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd⟩, hc, hd⟩
theorem harcosEulerLogCoefficient_eq_flat (η : (ZMod p)[X] →* ℂ) (n : ℕ) (hn : n ≠ 0) :
    harcosEulerLogCoefficient η n =
      ∑ k ∈ (harcosEulerPrimes p n).filter (fun k ↦ k.natDegree ∣ n),
        (k.natDegree : ℂ) * η k ^ (n / k.natDegree) := by
  classical
  rw [← harcosEulerLog_coeff η n n le_rfl, harcosEulerLog, map_sum, sum_filter]
  apply sum_congr rfl
  intro k _
  simp only [PowerSeries.coeff_C_mul, map_sub, harcosEulerGeometric,
    PowerSeries.coeff_mk, PowerSeries.coeff_one, if_neg hn, sub_zero]
  split_ifs <;> simp
theorem harcosEuler_character_eq_nonzeroPrime_sum (a b : ZMod p)
    (n : ℕ) (hn : n ≠ 0) :
    harcosEulerLogCoefficient (harcosEtaHom a b).toMonoidHom n =
      ∑ k ∈ harcosEulerNonzeroPrimes p n,
        (k.natDegree : ℂ) * harcosEta a b k ^ (n / k.natDegree) := by
  classical
  rw [harcosEulerLogCoefficient_eq_flat _ n hn]
  change (∑ k ∈ (harcosEulerPrimes p n).filter (fun k ↦ k.natDegree ∣ n),
    (k.natDegree : ℂ) * harcosEta a b k ^ (n / k.natDegree)) = _
  symm
  apply sum_subset
  · intro k hk
    obtain ⟨hkm, hki, hc, hd⟩ := (mem_harcosEulerNonzeroPrimes n hn k).mp hk
    exact mem_filter.mpr ⟨(mem_harcosEulerPrimes n k).mpr
      ⟨hkm, hki, Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd⟩, hd⟩
  · intro k hk hkn
    obtain ⟨hkp, hd⟩ := mem_filter.mp hk
    obtain ⟨hkm, hki, hle⟩ := (mem_harcosEulerPrimes n k).mp hkp
    have hc : k.coeff 0 = 0 := by
      by_contra h
      exact hkn ((mem_harcosEulerNonzeroPrimes n hn k).mpr ⟨hkm, hki, h, hd⟩)
    have he : n / k.natDegree ≠ 0 := by
      have := Nat.div_pos hle hki.natDegree_pos
      omega
    simp [harcosEta, hc, he]
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
end
section
noncomputable section
open Polynomial IntermediateField Finset
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
section General
variable (K : Type*) {L : Type*} [Field K] [Field L] [Algebra K L]
  [FiniteDimensional K L]
omit [FiniteDimensional K L] in
private theorem adjoin_inv_eq (t : L) : K⟮t⁻¹⟯ = K⟮t⟯ := by
  apply le_antisymm
  · exact adjoin_simple_le_iff.mpr ((K⟮t⟯).inv_mem (mem_adjoin_simple_self K t))
  · apply adjoin_simple_le_iff.mpr
    simpa only [inv_inv] using
      (K⟮t⁻¹⟯).inv_mem (mem_adjoin_simple_self K t⁻¹)
theorem harcos_minpoly_inv_natDegree (t : L) :
    (minpoly K t⁻¹).natDegree = (minpoly K t).natDegree := by
  rw [← adjoin.finrank (IsIntegral.of_finite K t⁻¹),
    ← adjoin.finrank (IsIntegral.of_finite K t), adjoin_inv_eq]
theorem harcos_minpoly_inv (t : L) (ht : t ≠ 0) :
    minpoly K t⁻¹ = (minpoly K t).reverse * C ((minpoly K t).coeff 0)⁻¹ := by
  have hc := minpoly.coeff_zero_ne_zero (IsIntegral.of_finite K t) ht
  have hl : (minpoly K t).reverse.leadingCoeff = (minpoly K t).coeff 0 := by
    rw [reverse_leadingCoeff, trailingCoeff_eq_coeff_zero hc]
  apply Eq.symm
  apply eq_of_monic_of_dvd_of_natDegree_le
    (minpoly.monic (IsIntegral.of_finite K t⁻¹))
  · rw [← hl]
    exact monic_mul_leadingCoeff_inv
      (reverse_eq_zero.not.mpr (minpoly.ne_zero (IsIntegral.of_finite K t)))
  · apply minpoly.dvd
    rw [map_mul]
    have hr : aeval t⁻¹ (minpoly K t).reverse = 0 := by
      let : Invertible t := invertibleOfNonzero ht
      simpa only [invOf_eq_inv, ← aeval_def] using
        (eval₂_reverse_eq_zero_iff (algebraMap K L) t (minpoly K t)).mpr
          (minpoly.aeval K t)
    rw [hr, zero_mul]
  · rw [natDegree_mul_C (inv_ne_zero hc), harcos_minpoly_inv_natDegree]
    exact reverse_natDegree_le _
theorem harcos_minpoly_inv_nextCoeff (t : L) (ht : t ≠ 0) :
    (minpoly K t⁻¹).nextCoeff = (minpoly K t).coeff 1 / (minpoly K t).coeff 0 := by
  have hc := minpoly.coeff_zero_ne_zero (IsIntegral.of_finite K t) ht
  have hd : (minpoly K t).reverse.natDegree = (minpoly K t).natDegree := by
    rw [reverse_natDegree, natTrailingDegree_eq_zero.mpr (Or.inr hc), Nat.sub_zero]
  have hp := minpoly.natDegree_pos (IsIntegral.of_finite K t)
  rw [harcos_minpoly_inv K t ht, nextCoeff_mul_C,
    nextCoeff_of_natDegree_pos (hd.symm ▸ hp), hd, coeff_reverse,
    revAt_le (Nat.sub_le _ _)]
  have hi : (minpoly K t).natDegree - ((minpoly K t).natDegree - 1) = 1 := by omega
  rw [hi, div_eq_mul_inv]
theorem harcos_minpoly_extension_index (t : L) :
    Module.finrank K⟮t⟯ L = Module.finrank K L / (minpoly K t).natDegree := by
  rw [← Module.finrank_mul_finrank K K⟮t⟯ L,
    adjoin.finrank (IsIntegral.of_finite K t),
    Nat.mul_div_right _ (minpoly.natDegree_pos (IsIntegral.of_finite K t))]
theorem harcos_trace_inv_minpoly (t : L) (ht : t ≠ 0) :
    Algebra.trace K L t⁻¹ =
      ((Module.finrank K L / (minpoly K t).natDegree : ℕ) : K) *
        (-(minpoly K t).coeff 1 / (minpoly K t).coeff 0) := by
  rw [trace_eq_finrank_mul_minpoly_nextCoeff,
    harcos_minpoly_extension_index, harcos_minpoly_inv_natDegree,
    harcos_minpoly_inv_nextCoeff K t ht, neg_div]
theorem harcos_trace_minpoly_phase (a b : K) (t : L) (ht : t ≠ 0) :
    Algebra.trace K L (algebraMap K L a * t + algebraMap K L b / t) =
      ((Module.finrank K L / (minpoly K t).natDegree : ℕ) : K) *
        (-a * (minpoly K t).nextCoeff -
          b * (minpoly K t).coeff 1 / (minpoly K t).coeff 0) := by
  rw [div_eq_mul_inv, ← Algebra.smul_def, ← Algebra.smul_def, map_add,
    map_smul, map_smul, trace_eq_finrank_mul_minpoly_nextCoeff,
    harcos_minpoly_extension_index, harcos_trace_inv_minpoly K t ht,
    smul_eq_mul, smul_eq_mul]
  ring
end General
section PrimeField
variable (p : ℕ) [Fact p.Prime]
variable (F : Type*) [Field F] [Fintype F] [Algebra (ZMod p) F]
theorem harcos_minpoly_eta_power (a b : ZMod p) (m : ℕ) (t : F) (ht : t ≠ 0) :
    ZMod.stdAddChar ((m : ZMod p) * Algebra.trace (ZMod p) F
      (algebraMap (ZMod p) F a * t + algebraMap (ZMod p) F b / t)) =
      harcosEta a b (minpoly (ZMod p) t) ^
        (m * (Module.finrank (ZMod p) F / (minpoly (ZMod p) t).natDegree)) := by
  have hc := minpoly.coeff_zero_ne_zero (IsIntegral.of_finite (ZMod p) t) ht
  rw [harcos_trace_minpoly_phase (ZMod p) a b t ht]
  simp only [harcosEta, hc, if_false,
    (minpoly.monic (IsIntegral.of_finite (ZMod p) t)).leadingCoeff, div_one]
  rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, Nat.cast_mul]
  congr 1
  ring
def harcosMinpolyOrbits : Finset (ZMod p)[X] := by
  classical
  exact univ.image fun t : Fˣ => minpoly (ZMod p) (t : F)
def harcosMinpolyFiber (k : (ZMod p)[X]) : Finset Fˣ := by
  classical
  exact univ.filter fun t : Fˣ => minpoly (ZMod p) (t : F) = k
theorem harcos_mem_minpolyOrbits (k : (ZMod p)[X]) :
    k ∈ harcosMinpolyOrbits p F ↔ ∃ t : Fˣ, minpoly (ZMod p) (t : F) = k := by
  classical
  simp [harcosMinpolyOrbits]
theorem harcos_mem_minpolyFiber (k : (ZMod p)[X]) (t : Fˣ) :
    t ∈ harcosMinpolyFiber p F k ↔ minpoly (ZMod p) (t : F) = k := by
  classical
  simp [harcosMinpolyFiber]
private theorem irreducible_splits_of_degree_dvd (k : (ZMod p)[X])
    (hi : Irreducible k) (hd : k.natDegree ∣ Module.finrank (ZMod p) F) :
    (k.map (algebraMap (ZMod p) F)).Splits := by
  have hdiv := hi.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.mp hd
  have hc : Nat.card (ZMod p) ^ Module.finrank (ZMod p) F = Fintype.card F := by
    simpa only [Nat.card_eq_fintype_card] using
      (Module.card_eq_pow_finrank (K := ZMod p) (V := F)).symm
  rw [hc] at hdiv
  apply (FiniteField.splits_X_pow_card_sub_X p (K := F)).of_dvd
  · simpa only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X] using
      FiniteField.X_pow_card_sub_X_ne_zero F (Fintype.one_lt_card (α := F))
  · exact Polynomial.map_dvd (algebraMap (ZMod p) F) hdiv
omit [Fintype F] in
private theorem root_ne_zero (k : (ZMod p)[X]) (hc : k.coeff 0 ≠ 0)
    (x : F) (hx : aeval x k = 0) : x ≠ 0 := by
  intro he
  subst x
  apply hc
  apply (algebraMap (ZMod p) F).injective
  simpa only [aeval_def, eval₂_at_zero, map_zero] using hx
theorem harcos_mem_minpolyOrbits_iff (k : (ZMod p)[X]) :
    k ∈ harcosMinpolyOrbits p F ↔ k.Monic ∧ Irreducible k ∧ k.coeff 0 ≠ 0 ∧
      k.natDegree ∣ Module.finrank (ZMod p) F := by
  rw [harcos_mem_minpolyOrbits]
  constructor
  · rintro ⟨t, rfl⟩
    have hi := IsIntegral.of_finite (ZMod p) (t : F)
    exact ⟨minpoly.monic hi, minpoly.irreducible hi,
      minpoly.coeff_zero_ne_zero hi t.ne_zero, minpoly.degree_dvd hi⟩
  · rintro ⟨hm, hi, hc, hd⟩
    have hs := irreducible_splits_of_degree_dvd p F k hi hd
    have hdeg : (k.map (algebraMap (ZMod p) F)).degree ≠ 0 := by
      rw [degree_map]
      exact hi.degree_pos.ne'
    obtain ⟨x, hx⟩ := hs.exists_eval_eq_zero hdeg
    rw [eval_map_algebraMap] at hx
    refine ⟨Units.mk0 x (root_ne_zero p F k hc x hx), ?_⟩
    exact (minpoly.eq_of_irreducible_of_monic hi hx hm).symm
theorem harcos_minpolyFiber_card (k : (ZMod p)[X])
    (hk : k ∈ harcosMinpolyOrbits p F) :
    (harcosMinpolyFiber p F k).card = k.natDegree := by
  classical
  obtain ⟨hm, hi, hc, hd⟩ := (harcos_mem_minpolyOrbits_iff p F k).mp hk
  let e : ↥(harcosMinpolyFiber p F k) ≃ k.rootSet F :=
    { toFun := fun t =>
        ⟨(t.1 : F), (mem_rootSet_of_ne hi.ne_zero).mpr (by
          have ht := (harcos_mem_minpolyFiber p F k t.1).mp t.2
          exact (congrArg (aeval (t.1 : F)) ht).symm.trans
            (minpoly.aeval (ZMod p) (t.1 : F)))⟩
      invFun := fun x =>
        ⟨Units.mk0 x.1 (root_ne_zero p F k hc x.1
          ((mem_rootSet_of_ne hi.ne_zero).mp x.2)),
          (harcos_mem_minpolyFiber p F k _).mpr
            (minpoly.eq_of_irreducible_of_monic hi
              ((mem_rootSet_of_ne hi.ne_zero).mp x.2) hm).symm⟩
      left_inv := fun t => by apply Subtype.ext; apply Units.ext; rfl
      right_inv := fun x => by apply Subtype.ext; rfl }
  calc
    (harcosMinpolyFiber p F k).card = Fintype.card ↥(harcosMinpolyFiber p F k) :=
      (Fintype.card_coe _).symm
    _ = Fintype.card (k.rootSet F) := Fintype.card_congr e
    _ = k.natDegree := card_rootSet_eq_natDegree (PerfectField.separable_of_irreducible hi)
      (irreducible_splits_of_degree_dvd p F k hi hd)
theorem harcos_minpolyFiber_character_sum (a b : ZMod p) (m : ℕ)
    (k : (ZMod p)[X]) (hk : k ∈ harcosMinpolyOrbits p F) :
    ∑ t ∈ harcosMinpolyFiber p F k,
      ZMod.stdAddChar ((m : ZMod p) * Algebra.trace (ZMod p) F
        (algebraMap (ZMod p) F a * (t : F) + algebraMap (ZMod p) F b / (t : F))) =
      (k.natDegree : ℂ) *
        harcosEta a b k ^ (m * (Module.finrank (ZMod p) F / k.natDegree)) := by
  classical
  calc
    _ = ∑ _t ∈ harcosMinpolyFiber p F k,
        harcosEta a b k ^ (m * (Module.finrank (ZMod p) F / k.natDegree)) := by
      apply sum_congr rfl
      intro t ht
      rw [harcos_minpoly_eta_power p F a b m (t : F) t.ne_zero,
        (harcos_mem_minpolyFiber p F k t).mp ht]
    _ = _ := by rw [sum_const, harcos_minpolyFiber_card p F k hk, nsmul_eq_mul]
theorem harcos_trace_character_minpoly_sum [DecidableEq F] (a b : ZMod p) (m : ℕ) :
    ∑ t : Fˣ, ZMod.stdAddChar ((m : ZMod p) * Algebra.trace (ZMod p) F
      (algebraMap (ZMod p) F a * (t : F) + algebraMap (ZMod p) F b / (t : F))) =
      ∑ k ∈ harcosMinpolyOrbits p F, (k.natDegree : ℂ) *
        harcosEta a b k ^ (m * (Module.finrank (ZMod p) F / k.natDegree)) := by
  classical
  calc
    _ = ∑ k ∈ harcosMinpolyOrbits p F, ∑ t ∈ harcosMinpolyFiber p F k,
        ZMod.stdAddChar ((m : ZMod p) * Algebra.trace (ZMod p) F
          (algebraMap (ZMod p) F a * (t : F) +
            algebraMap (ZMod p) F b / (t : F))) := by
      have h := (sum_fiberwise_of_maps_to
        (s := univ) (t := harcosMinpolyOrbits p F)
        (g := fun t : Fˣ => minpoly (ZMod p) (t : F))
        (fun t _ => (harcos_mem_minpolyOrbits p F _).mpr ⟨t, rfl⟩)
        (fun t => ZMod.stdAddChar ((m : ZMod p) * Algebra.trace (ZMod p) F
          (algebraMap (ZMod p) F a * (t : F) +
            algebraMap (ZMod p) F b / (t : F))))).symm
      refine h.trans (sum_congr rfl fun k _ => sum_congr ?_ fun _ _ => rfl)
      ext t
      simp [harcos_mem_minpolyFiber]
    _ = _ := sum_congr rfl fun k hk => harcos_minpolyFiber_character_sum p F a b m k hk
theorem harcosTraceKloosterman_minpoly_sum [DecidableEq F] (a b m : ZMod p) :
    harcosTraceKloosterman p F a b m =
      ∑ k ∈ harcosMinpolyOrbits p F, (k.natDegree : ℂ) *
        harcosEta a b k ^ (m.val * (Module.finrank (ZMod p) F / k.natDegree)) := by
  simpa only [harcosTraceKloosterman, ZMod.natCast_zmod_val, div_eq_mul_inv] using
    harcos_trace_character_minpoly_sum p F a b m.val
end PrimeField
section ExtensionSequence
variable (p : ℕ) [Fact p.Prime]
theorem harcosEta_frequency_of_coeff_zero_ne (a b m : ZMod p)
    (k : (ZMod p)[X]) (hk : k.coeff 0 ≠ 0) :
    harcosEta (m * a) (m * b) k = harcosEta a b k ^ m.val := by
  simp only [harcosEta, hk, if_false]
  rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, ZMod.natCast_zmod_val]
  congr 1
  ring
def harcosExtensionMinpolyOrbits (n : ℕ) : Finset (ZMod p)[X] := by
  letI := Fintype.ofFinite (GaloisField p n)
  exact harcosMinpolyOrbits p (GaloisField p n)
theorem harcos_mem_extensionMinpolyOrbits_iff (n : ℕ) (hn : 0 < n)
    (k : (ZMod p)[X]) :
    k ∈ harcosExtensionMinpolyOrbits p n ↔
      k.Monic ∧ Irreducible k ∧ k.coeff 0 ≠ 0 ∧ k.natDegree ∣ n := by
  let := Fintype.ofFinite (GaloisField p n)
  simpa only [harcosExtensionMinpolyOrbits, GaloisField.finrank p hn.ne'] using
    harcos_mem_minpolyOrbits_iff p (GaloisField p n) k
theorem harcosExtensionKloosterman_minpoly_sum (a b m : ZMod p)
    (n : ℕ) (hn : 0 < n) :
    harcosExtensionKloosterman p a b m n =
      ∑ k ∈ harcosExtensionMinpolyOrbits p n, (k.natDegree : ℂ) *
        harcosEta a b k ^ (m.val * (n / k.natDegree)) := by
  let := Fintype.ofFinite (GaloisField p n)
  let := Classical.decEq (GaloisField p n)
  simpa only [harcosExtensionKloosterman, harcosExtensionMinpolyOrbits,
    GaloisField.finrank p hn.ne'] using
    harcosTraceKloosterman_minpoly_sum p (GaloisField p n) a b m
theorem harcosExtensionKloosterman_minpoly_sum_scaled (a b m : ZMod p)
    (n : ℕ) (hn : 0 < n) :
    harcosExtensionKloosterman p a b m n =
      ∑ k ∈ harcosExtensionMinpolyOrbits p n, (k.natDegree : ℂ) *
        harcosEta (m * a) (m * b) k ^ (n / k.natDegree) := by
  rw [harcosExtensionKloosterman_minpoly_sum p a b m n hn]
  apply sum_congr rfl
  intro k hk
  have hc := ((harcos_mem_extensionMinpolyOrbits_iff p n hn k).mp hk).2.2.1
  rw [harcosEta_frequency_of_coeff_zero_ne p a b m k hc, pow_mul]
theorem harcosExtensionMinpolyOrbits_eq_euler (n : ℕ) (hn : 0 < n) :
    harcosExtensionMinpolyOrbits p n = harcosEulerNonzeroPrimes p n := by
  ext k
  rw [harcos_mem_extensionMinpolyOrbits_iff p n hn k,
    mem_harcosEulerNonzeroPrimes n hn.ne' k]
theorem harcosExtensionKloosterman_eq_eulerLogCoefficient (a b m : ZMod p)
    (n : ℕ) (hn : 0 < n) :
    harcosExtensionKloosterman p a b m n =
      harcosEulerLogCoefficient (harcosEtaHom (m * a) (m * b)).toMonoidHom n := by
  rw [harcosExtensionKloosterman_minpoly_sum_scaled p a b m n hn,
    harcosExtensionMinpolyOrbits_eq_euler p n hn,
    harcosEuler_character_eq_nonzeroPrime_sum (m * a) (m * b) n hn.ne']
theorem harcosExtensionKloosterman_eq_reciprocalRoots (a b m : ZMod p)
    (ha : a ≠ 0) (hm : m ≠ 0) (n : ℕ) (hn : 0 < n) :
    harcosExtensionKloosterman p a b m n =
      -(harcosReciprocalRootPlus (m * a) (m * b) ^ n +
        harcosReciprocalRootMinus (m * a) (m * b) ^ n) := by
  rw [harcosExtensionKloosterman_eq_eulerLogCoefficient p a b m n hn]
  exact harcosEuler_character_reciprocalRoots (m * a) (m * b) (mul_ne_zero hm ha) n hn.ne'
end ExtensionSequence
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
end
section
noncomputable section
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open Filter Finset
open scoped Topology
theorem harcos_cesaro_powers_tendsto_zero {z : ℂ} (hz : ‖z‖ ≤ 1) (hz1 : z ≠ 1) :
    Tendsto (fun n : ℕ ↦ ((n : ℝ)⁻¹) • ∑ k ∈ range n, z ^ k)
      atTop (𝓝 0) := by
  have hbound (n : ℕ) :
      ‖((n : ℝ)⁻¹) • ∑ k ∈ range n, z ^ k‖ ≤
        (n : ℝ)⁻¹ * (2 / ‖z - 1‖) := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), geom_sum_eq hz1, norm_div]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply div_le_div_of_nonneg_right _ (norm_nonneg _)
    calc
      ‖z ^ n - 1‖ ≤ ‖z ^ n‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ ≤ 2 := by
        rw [norm_pow, norm_one]
        have := pow_le_one₀ (n := n) (norm_nonneg z) hz
        linarith
  apply squeeze_zero_norm hbound
  simpa using
    ((tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul_const
      (2 / ‖z - 1‖))
theorem harcos_cesaro_powers_tendsto {z : ℂ} (hz : ‖z‖ ≤ 1) :
    Tendsto (fun n : ℕ ↦ ((n : ℝ)⁻¹) • ∑ k ∈ range n, z ^ k)
      atTop (𝓝 (if z = 1 then 1 else 0)) := by
  classical
  by_cases hz1 : z = 1
  · subst z
    simpa using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (1 : ℂ)) atTop (𝓝 1)).cesaro_smul
  · simpa only [if_neg hz1] using harcos_cesaro_powers_tendsto_zero hz hz1
theorem harcos_norm_le_of_finset_power_sum_bound {ι : Type*} (s : Finset ι)
    (z : ι → ℂ) {R C : ℝ} (hR : 0 < R)
    (hbound : ∀ᶠ n : ℕ in atTop, ‖∑ i ∈ s, z i ^ n‖ ≤ C * R ^ n) :
    ∀ i ∈ s, ‖z i‖ ≤ R := by
  classical
  intro i hi
  by_contra hbad
  have hiR : R < ‖z i‖ := lt_of_not_ge hbad
  obtain ⟨j, hj, hmax⟩ := s.exists_max_image (fun k ↦ ‖z k‖) ⟨i, hi⟩
  have hjR : R < ‖z j‖ := hiR.trans_le (hmax i hi)
  have hjpos : 0 < ‖z j‖ := hR.trans hjR
  have hj0 : z j ≠ 0 := norm_pos_iff.mp hjpos
  have hratio : 0 ≤ R / ‖z j‖ := div_nonneg hR.le (norm_nonneg _)
  have hratio1 : R / ‖z j‖ < 1 := (div_lt_one hjpos).mpr hjR
  have hdecay : Tendsto (fun n : ℕ ↦ C * (R / ‖z j‖) ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hratio hratio1).const_mul C
  have hzero : Tendsto (fun n : ℕ ↦ ∑ k ∈ s, (z k / z j) ^ n)
      atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ hdecay
    filter_upwards [hbound] with n hn
    calc
      ‖∑ k ∈ s, (z k / z j) ^ n‖ = ‖∑ k ∈ s, z k ^ n‖ / ‖z j‖ ^ n := by
        simp_rw [div_pow, div_eq_mul_inv]
        rw [← Finset.sum_mul, norm_mul, norm_inv, norm_pow]
      _ ≤ C * R ^ n / ‖z j‖ ^ n :=
        div_le_div_of_nonneg_right hn (by positivity)
      _ = C * (R / ‖z j‖) ^ n := by rw [div_pow]; ring
  have hterm (k : ι) (hk : k ∈ s) :
      Tendsto (fun n : ℕ ↦ ((n : ℝ)⁻¹) • ∑ m ∈ range n, (z k / z j) ^ m)
        atTop (𝓝 (if z k / z j = 1 then 1 else 0)) := by
    apply harcos_cesaro_powers_tendsto
    rw [norm_div]
    exact (div_le_one hjpos).mpr (hmax k hk)
  have hlimit := tendsto_finsetSum s hterm
  have hmeans :
      (fun n : ℕ ↦ ((n : ℝ)⁻¹) • ∑ m ∈ range n, ∑ k ∈ s, (z k / z j) ^ m) =
      (fun n : ℕ ↦ ∑ k ∈ s, ((n : ℝ)⁻¹) • ∑ m ∈ range n, (z k / z j) ^ m) := by
    funext n
    rw [Finset.sum_comm, Finset.smul_sum]
  have heq := tendsto_nhds_unique (hmeans ▸ hzero.cesaro_smul) hlimit
  rw [Finset.sum_boole] at heq
  have hcard : 0 < (s.filter (fun k ↦ z k / z j = 1)).card :=
    Finset.card_pos.mpr ⟨j, by simp [hj, hj0]⟩
  exact (Nat.ne_of_gt hcard) (by exact_mod_cast heq.symm)
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
end
section
noncomputable section
open Finset Filter
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
variable (p : ℕ) [Fact p.Prime]
theorem harcosReciprocalRoots_norm_le (hp2 : p ≠ 2) (a b : ZMod p)
    (ha : a ≠ 0) (hb : b ≠ 0) (m : ZMod p) (hm : m ≠ 0) :
    ‖harcosReciprocalRootPlus (m * a) (m * b)‖ ≤ Real.sqrt (p : ℝ) ∧
      ‖harcosReciprocalRootMinus (m * a) (m * b)‖ ≤ Real.sqrt (p : ℝ) := by
  let s := (univ : Finset (ZMod p)).erase 0 ×ˢ (univ : Finset Bool)
  let z : ZMod p × Bool → ℂ := fun i =>
    if i.2 then harcosReciprocalRootPlus (i.1 * a) (i.1 * b)
      else harcosReciprocalRootMinus (i.1 * a) (i.1 * b)
  have hsum (n : ℕ) (hn : 4 ≤ n) :
      (∑ i ∈ s, z i ^ n) =
        -(∑ k ∈ (univ : Finset (ZMod p)).erase 0,
          harcosExtensionKloosterman p a b k n) := by
    simp only [s, z, sum_product, Fintype.sum_bool, Bool.false_eq_true,
      if_false, if_true]
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro k hk
    rw [harcosExtensionKloosterman_eq_reciprocalRoots p a b k ha
      (mem_erase.mp hk).1 n (by omega), neg_neg]
  have hg : ∀ᶠ n : ℕ in atTop,
      ‖∑ i ∈ s, z i ^ n‖ ≤ (16 * (p : ℝ) + 1) * Real.sqrt (p : ℝ) ^ n := by
    filter_upwards [eventually_ge_atTop 4] with n hn
    rw [hsum n hn, norm_neg]
    exact harcosExtensionKloosterman_total_growth p hp2 a b ha hb n hn
  have hz := harcos_norm_le_of_finset_power_sum_bound s z
    (Real.sqrt_pos.mpr (show (0 : ℝ) < p by
      exact_mod_cast (Fact.out : p.Prime).pos)) hg
  exact ⟨hz (m, true) (by simp [s, hm]), hz (m, false) (by simp [s, hm])⟩
theorem harcosReciprocalRoots_norm_eq (hp2 : p ≠ 2) (a b : ZMod p)
    (ha : a ≠ 0) (hb : b ≠ 0) :
    ‖harcosReciprocalRootPlus a b‖ = Real.sqrt (p : ℝ) ∧
      ‖harcosReciprocalRootMinus a b‖ = Real.sqrt (p : ℝ) := by
  have hle := harcosReciprocalRoots_norm_le p hp2 a b ha hb 1 one_ne_zero
  simp only [one_mul] at hle
  have hprod := congrArg norm (harcosReciprocalRoots_mul_prime a b ha hb)
  rw [norm_mul, Complex.norm_natCast] at hprod
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ p by positivity)
  have hpos : 0 < Real.sqrt (p : ℝ) :=
    Real.sqrt_pos.mpr (by exact_mod_cast (Fact.out : p.Prime).pos)
  have hl := mul_le_mul_of_nonneg_left hle.2
    (norm_nonneg (harcosReciprocalRootPlus a b))
  have hr := mul_le_mul_of_nonneg_right hle.1
    (norm_nonneg (harcosReciprocalRootMinus a b))
  constructor <;> nlinarith [hle.1, hle.2]
theorem completeKloosterman_odd_prime_weil (hp2 : p ≠ 2)
    (a : ZMod p) (d : ℤ) (ha : a ≠ 0) (hd : (d : ZMod p) ≠ 0) :
    ‖completeKloosterman p a d‖ ≤ 2 * Real.sqrt (p : ℝ) := by
  have hs : harcosReciprocalRootPlus a (d : ZMod p) +
      harcosReciprocalRootMinus a (d : ZMod p) = -completeKloosterman p a d := by
    rw [harcosReciprocalRoots_add, harcosCoefficient_one]
  have hn := harcosReciprocalRoots_norm_eq p hp2 a (d : ZMod p) ha hd
  calc
    ‖completeKloosterman p a d‖ =
        ‖harcosReciprocalRootPlus a (d : ZMod p) +
          harcosReciprocalRootMinus a (d : ZMod p)‖ := by rw [hs, norm_neg]
    _ ≤ ‖harcosReciprocalRootPlus a (d : ZMod p)‖ +
        ‖harcosReciprocalRootMinus a (d : ZMod p)‖ := norm_add_le _ _
    _ = _ := by rw [hn.1, hn.2]; ring
theorem completeKloosterman_prime_primitive_weil (a d : ℤ)
    (hprimitive : ¬ (p : ℤ) ∣ a ∨ ¬ (p : ℤ) ∣ d) :
    ‖completeKloosterman p (a : ZMod p) d‖ ≤ 2 * Real.sqrt (p : ℝ) := by
  have hone : 1 ≤ Real.sqrt (p : ℝ) := Real.one_le_sqrt.mpr (by
    exact_mod_cast (Fact.out : p.Prime).one_lt.le)
  by_cases hp2 : p = 2
  · subst p
    rw [completeKloosterman_eq_sum_units]
    calc
      _ ≤ ∑ u : (ZMod 2)ˣ, ‖ZMod.stdAddChar
        ((a : ZMod 2) * (u : ZMod 2) + (d : ZMod 2) * (↑u⁻¹ : ZMod 2))‖ :=
          norm_sum_le _ _
      _ = 1 := by simp only [stdAddChar_norm, sum_const, card_univ,
        ZMod.card_units, nsmul_eq_mul]; norm_num
      _ ≤ _ := by linarith
  by_cases ha : (a : ZMod p) = 0
  · have hd : ¬ (p : ℤ) ∣ d :=
      hprimitive.resolve_left (not_not.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp ha))
    rw [ha, completeKloosterman_prime_zero_left p d hd, norm_neg, norm_one]
    linarith
  by_cases hd : (d : ZMod p) = 0
  · have he : completeKloosterman p (a : ZMod p) d =
        completeKloosterman p (a : ZMod p) 0 := by
      simp only [completeKloosterman_eq, hd, Int.cast_zero]
    rw [he, completeKloosterman_prime_zero_frequency p _ ha, norm_neg, norm_one]
    linarith
  exact completeKloosterman_odd_prime_weil p hp2 (a : ZMod p) d ha hd
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
end
section
noncomputable section
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
theorem oddPrimePower_modulus_congr (q r : ℕ) [NeZero q] [NeZero r]
    (h : q = r) (a d : ℤ) :
    completeKloosterman q (a : ZMod q) d = completeKloosterman r (a : ZMod r) d := by
  subst r
  rfl
private theorem oddPrimePower_unit_frequencies_sqrt (p k : ℕ) [Fact p.Prime]
    (hp2 : p ≠ 2) (hk : 2 ≤ k) (a d : ℤ)
    (ha : ¬ (p : ℤ) ∣ a) (hd : ¬ (p : ℤ) ∣ d) :
    ‖completeKloosterman (p ^ k) (a : ZMod (p ^ k)) d‖ ≤
      2 * Real.sqrt ((p ^ k : ℕ) : ℝ) := by
  rcases Nat.even_or_odd k with ⟨r, hr⟩ | ⟨r, hr⟩
  · have hrpos : 1 ≤ r := by omega
    subst k
    rw [oddPrimePower_modulus_congr _ _ (pow_add p r r) a d]
    have hs : Real.sqrt (((p ^ r * p ^ r : ℕ) : ℝ)) = (p : ℝ) ^ r := by
      rw [Nat.cast_mul, Nat.cast_pow, Real.sqrt_mul_self (by positivity)]
    rw [pow_add, hs]
    exact completeKloosterman_odd_even_power_norm_le p r hp2 hrpos a d ha hd
  · have hrpos : 1 ≤ r := by omega
    subst k
    have hq : p ^ (2 * r + 1) = p * (p ^ r * p ^ r) := by
      rw [pow_succ, mul_comm 2 r, pow_mul, pow_two]
      ring
    rw [oddPrimePower_modulus_congr _ _ hq a d]
    have hs : Real.sqrt (((p * (p ^ r * p ^ r) : ℕ) : ℝ)) =
        (p : ℝ) ^ r * Real.sqrt (p : ℝ) := by
      rw [Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg p),
        Nat.cast_mul, Nat.cast_pow, Real.sqrt_mul_self (by positivity)]
      ring
    rw [hq, hs]
    simpa only [mul_assoc] using
      completeKloosterman_odd_odd_power_norm_le p r hp2 hrpos a d ha hd
theorem completeKloosterman_odd_prime_power_primitive_sqrt (p k : ℕ) [Fact p.Prime]
    (hp2 : p ≠ 2) (hk : 1 ≤ k) (a d : ℤ)
    (hprimitive : ¬ (p : ℤ) ∣ a ∨ ¬ (p : ℤ) ∣ d) :
    ‖completeKloosterman (p ^ k) (a : ZMod (p ^ k)) d‖ ≤
      2 * Real.sqrt ((p ^ k : ℕ) : ℝ) := by
  by_cases hk1 : k = 1
  · subst k
    rw [oddPrimePower_modulus_congr _ _ (pow_one p) a d]
    simpa only [pow_one] using completeKloosterman_prime_primitive_weil p a d hprimitive
  have hk2 : 2 ≤ k := by omega
  have hq : p ^ k = p * p ^ ((k - 2) + 1) := by
    rw [← pow_succ']
    congr 1
    omega
  by_cases ha : (p : ℤ) ∣ a
  · have hd := hprimitive.resolve_left (not_not.mpr ha)
    rw [oddPrimePower_modulus_congr _ _ hq a d,
      completeKloosterman_prime_power_vanish_left p (k - 2) a d ha hd, norm_zero]
    positivity
  by_cases hd : (p : ℤ) ∣ d
  · rw [oddPrimePower_modulus_congr _ _ hq a d,
      completeKloosterman_prime_power_vanish p (k - 2) a d ha hd, norm_zero]
    positivity
  exact oddPrimePower_unit_frequencies_sqrt p k hp2 hk2 a d ha hd
theorem completeKloosterman_odd_prime_power_primitive_weil (p k : ℕ) [Fact p.Prime]
    (hp2 : p ≠ 2) (a d : ℤ)
    (hprimitive : ¬ (p : ℤ) ∣ a ∨ ¬ (p : ℤ) ∣ d) :
    ‖completeKloosterman (p ^ k) (a : ZMod (p ^ k)) d‖ ≤
      ((k + 1 : ℕ) : ℝ) * Real.sqrt ((p ^ k : ℕ) : ℝ) := by
  rcases k with _ | k
  · rw [oddPrimePower_modulus_congr _ _ (pow_zero p) a d,
      completeKloosterman_modulus_one, norm_one]
    norm_num
  · refine (completeKloosterman_odd_prime_power_primitive_sqrt p (k + 1) hp2
      (by omega) a d hprimitive).trans ?_
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show 2 ≤ k + 1 + 1 by omega))
      (Real.sqrt_nonneg _)
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
end
section
noncomputable section
open Finset
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
private theorem two_power_dvd_factor (n : ℕ) (x y : ℤ)
    (hx : ¬ 4 ∣ x) (hxy : (2 : ℤ) ^ (n + 1) ∣ x * y) :
    (2 : ℤ) ^ n ∣ y := by
  by_cases hx2 : (2 : ℤ) ∣ x
  · obtain ⟨z, rfl⟩ := hx2
    have hz : ¬ (2 : ℤ) ∣ z := by
      rintro ⟨w, rfl⟩
      apply hx
      exact ⟨w, by ring⟩
    have hh : (2 : ℤ) ^ n ∣ z * y := by
      apply (mul_dvd_mul_iff_left (show (2 : ℤ) ≠ 0 by norm_num)).mp
      simpa only [pow_succ', mul_assoc] using hxy
    exact Int.prime_two.pow_dvd_of_dvd_mul_left n hz hh
  · exact (pow_dvd_pow 2 (Nat.le_succ n)).trans
      (Int.prime_two.pow_dvd_of_dvd_mul_left (n + 1) hx2 hxy)
private theorem two_power_square_congruence (n : ℕ) (x y : ℤ)
    (hy : ¬ (2 : ℤ) ∣ y) (hxy : (2 : ℤ) ^ (n + 1) ∣ x ^ 2 - y ^ 2) :
    (2 : ℤ) ^ n ∣ x - y ∨ (2 : ℤ) ^ n ∣ x + y := by
  have hp : (2 : ℤ) ^ (n + 1) ∣ (x - y) * (x + y) := by
    convert hxy using 1
    ring
  by_cases hm : (4 : ℤ) ∣ x - y
  · have hn : ¬ (4 : ℤ) ∣ x + y := by
      intro hn
      obtain ⟨u, hu⟩ := hm
      obtain ⟨v, hv⟩ := hn
      exact hy ⟨v - u, by omega⟩
    exact Or.inl (two_power_dvd_factor n (x + y) (x - y) hn
      (by simpa only [mul_comm] using hp))
  · exact Or.inr (two_power_dvd_factor n (x - y) (x + y) hm hp)
theorem two_power_unit_quadratic_root_card_le_four (n : ℕ) (a d : ℤ)
    (ha : ¬ (2 : ℤ) ∣ a) :
    (univ.filter fun v : ZMod (2 ^ n * 2) ↦
      IsUnit v ∧ (a : ZMod (2 ^ n * 2)) * v ^ 2 = (d : ZMod (2 ^ n * 2))).card ≤
      4 := by
  classical
  let s := univ.filter fun v : ZMod (2 ^ n * 2) ↦
    IsUnit v ∧ (a : ZMod (2 ^ n * 2)) * v ^ 2 = (d : ZMod (2 ^ n * 2))
  let f := ZMod.castHom (Nat.dvd_mul_right (2 ^ n) 2) (ZMod (2 ^ n))
  by_cases hs : s.Nonempty
  · obtain ⟨v, hv⟩ := hs
    obtain ⟨y, rfl⟩ := ZMod.intCast_surjective v
    have hv' := (mem_filter.mp hv).2
    have hy : ¬ (2 : ℤ) ∣ y := by
      intro hy
      have hunit := hv'.1.map
        (ZMod.castHom (show 2 ∣ 2 ^ n * 2 from dvd_mul_left 2 _) (ZMod 2))
      have hz : (y : ZMod 2) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd y 2).mpr hy
      exact hunit.ne_zero (by simpa only [map_intCast] using hz)
    have hsub : s ⊆ univ.filter fun u ↦ f u ∈ ({f (y : ZMod (2 ^ n * 2)),
        -f (y : ZMod (2 ^ n * 2))} : Finset (ZMod (2 ^ n))) := by
      intro u hu
      obtain ⟨x, rfl⟩ := ZMod.intCast_surjective u
      have hu' := (mem_filter.mp hu).2
      have hz : ((a * (x ^ 2 - y ^ 2) : ℤ) : ZMod (2 ^ n * 2)) = 0 := by
        push_cast
        linear_combination hu'.2 - hv'.2
      have hdvd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz
      have hsq : (2 : ℤ) ^ (n + 1) ∣ x ^ 2 - y ^ 2 := by
        apply Int.prime_two.pow_dvd_of_dvd_mul_left (n + 1) ha
        simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, pow_succ] using hdvd
      have he := two_power_square_congruence n x y hy hsq
      simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton,
        f, map_intCast]
      rcases he with hm | hp
      · left
        apply sub_eq_zero.mp
        have := (ZMod.intCast_zmod_eq_zero_iff_dvd (x - y) (2 ^ n)).mpr
          (by simpa only [Nat.cast_pow, Nat.cast_ofNat] using hm)
        simpa only [Int.cast_sub] using this
      · right
        apply eq_neg_iff_add_eq_zero.mpr
        have := (ZMod.intCast_zmod_eq_zero_iff_dvd (x + y) (2 ^ n)).mpr
          (by simpa only [Nat.cast_pow, Nat.cast_ofNat] using hp)
        simpa only [Int.cast_add] using this
    have hc := card_le_card hsub
    rw [zmod_reduction_preimage_card] at hc
    have hcard : ({f (y : ZMod (2 ^ n * 2)),
        -f (y : ZMod (2 ^ n * 2))} : Finset (ZMod (2 ^ n))).card ≤ 2 :=
      (card_insert_le _ _).trans (by simp)
    exact hc.trans (Nat.mul_le_mul_right 2 hcard)
  · change s.card ≤ 4
    rw [not_nonempty_iff_eq_empty.mp hs]
    simp
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
end
section
noncomputable section
open Finset
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
private theorem two_power_modulus_congr (q r : ℕ) [NeZero q] [NeZero r]
    (h : q = r) (a d : ℤ) :
    completeKloosterman q (a : ZMod q) d =
      completeKloosterman r (a : ZMod r) d := by
  subst r
  rfl
private theorem two_power_layer_norm_le (q r : ℕ) [NeZero q] [NeZero r]
    (hqr : q ∣ r) (a d : ℤ) :
    ‖completeKloosterman (q * r) (a : ZMod (q * r)) d‖ ≤
      (r : ℝ) * ((univ.filter fun v : ZMod q ↦
        IsUnit v ∧ (a : ZMod q) * v ^ 2 = (d : ZMod q)).card : ℝ) := by
  classical
  let f := ZMod.castHom (Nat.dvd_mul_right q r) (ZMod q)
  let s := univ.filter fun v : ZMod q ↦
    IsUnit v ∧ (a : ZMod q) * v ^ 2 = (d : ZMod q)
  have ht : (r : ZMod (q * r)) ^ 2 = 0 := by
    rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff]
    obtain ⟨c, hc⟩ := hqr
    exact ⟨c, by rw [hc]; ring⟩
  have hloc := completeKloosterman_square_zero_localization (q * r)
    (a : ZMod (q * r)) (r : ZMod (q * r)) d ht
  simp only [zmod_mul_modulus_eq_zero_iff, map_sub, map_mul, map_pow, map_intCast,
    sub_eq_zero] at hloc
  have hnorm :
      ‖completeKloosterman (q * r) (a : ZMod (q * r)) d‖ ≤
        ((univ.filter fun u : ZMod (q * r) ↦
          IsUnit u ∧ (a : ZMod q) * (f u) ^ 2 = (d : ZMod q)).card : ℝ) := by
    rw [hloc]
    convert norm_sum_le univ (fun u : ZMod (q * r) ↦
      if IsUnit u ∧ (a : ZMod q) * (f u) ^ 2 = (d : ZMod q)
      then ZMod.stdAddChar ((a : ZMod (q * r)) * u + (d : ZMod (q * r)) * u⁻¹)
      else 0) using 1
    simp only [apply_ite norm, stdAddChar_norm, norm_zero, sum_boole]
  have hcard :
      (univ.filter fun u : ZMod (q * r) ↦
        IsUnit u ∧ (a : ZMod q) * (f u) ^ 2 = (d : ZMod q)).card ≤ s.card * r := by
    rw [← zmod_reduction_preimage_card]
    apply card_le_card
    intro u hu
    simp only [mem_filter, mem_univ, true_and, s] at hu ⊢
    exact ⟨hu.1.map f, hu.2⟩
  exact hnorm.trans (by exact_mod_cast hcard.trans_eq (Nat.mul_comm s.card r))
private theorem two_power_stationary_bound (n m : ℕ) (hn : 0 < n) (hnm : n ≤ m)
    (a d : ℤ) (ha : ¬ (2 : ℤ) ∣ a) :
    ‖completeKloosterman (2 ^ (n + m)) (a : ZMod (2 ^ (n + m))) d‖ ≤
      4 * (2 : ℝ) ^ m := by
  have hroot :
      (univ.filter fun v : ZMod (2 ^ n) ↦
        IsUnit v ∧ (a : ZMod (2 ^ n)) * v ^ 2 = (d : ZMod (2 ^ n))).card ≤ 4 := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
    convert! two_power_unit_quadratic_root_card_le_four j a d ha using 1
  have hl := two_power_layer_norm_le (2 ^ n) (2 ^ m) (pow_dvd_pow 2 hnm) a d
  suffices h : ‖completeKloosterman (2 ^ n * 2 ^ m)
      (a : ZMod (2 ^ n * 2 ^ m)) d‖ ≤ 4 * (2 : ℝ) ^ m by
    convert! h using 1
    exact congrArg norm (two_power_modulus_congr _ _ (pow_add 2 n m) a d)
  refine hl.trans ?_
  have hr : ((univ.filter fun v : ZMod (2 ^ n) ↦
      IsUnit v ∧ (a : ZMod (2 ^ n)) * v ^ 2 = (d : ZMod (2 ^ n))).card : ℝ) ≤ 4 :=
    by exact_mod_cast hroot
  simpa only [Nat.cast_pow, Nat.cast_ofNat, mul_comm] using
    mul_le_mul_of_nonneg_left hr (show (0 : ℝ) ≤ (2 ^ m : ℕ) by positivity)
private theorem two_power_trivial_norm_le (q : ℕ) [NeZero q] (a d : ℤ) :
    ‖completeKloosterman q (a : ZMod q) d‖ ≤ (q : ℝ) := by
  classical
  rw [completeKloosterman_eq]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _u : ZMod q, (1 : ℝ) := by
      apply sum_le_sum
      intro u _
      split_ifs <;> simp
    _ = (q : ℝ) := by simp
private theorem two_power_sqrt_even (n : ℕ) :
    Real.sqrt ((2 : ℝ) ^ (2 * n)) = (2 : ℝ) ^ n := by
  rw [mul_comm 2 n, pow_mul, Real.sqrt_sq (by positivity)]
private theorem two_power_sqrt_odd (n : ℕ) :
    Real.sqrt ((2 : ℝ) ^ (2 * n + 1)) = (2 : ℝ) ^ n * Real.sqrt 2 := by
  rw [pow_succ, Real.sqrt_mul (by positivity), two_power_sqrt_even]
private theorem two_power_odd_coefficient_bound :
    (8 : ℝ) ≤ 6 * Real.sqrt 2 := by
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have hp := Real.sqrt_nonneg (2 : ℝ)
  nlinarith
private theorem two_power_primitive_odd_left (k : ℕ) (a d : ℤ)
    (ha : ¬ (2 : ℤ) ∣ a) :
    ‖completeKloosterman (2 ^ k) (a : ZMod (2 ^ k)) d‖ ≤
      ((k + 1 : ℕ) : ℝ) * Real.sqrt ((2 : ℝ) ^ k) := by
  by_cases hk : k < 4
  · have ht := two_power_trivial_norm_le (2 ^ k) a d
    have hs : (2 : ℝ) ^ k ≤ ((k + 1 : ℕ) : ℝ) * Real.sqrt ((2 : ℝ) ^ k) := by
      have hk' : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
      rcases hk' with rfl | rfl | rfl | rfl
      · norm_num
      · norm_num only [pow_one, Nat.cast_add, Nat.cast_one]
        have h := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
        have hp := Real.sqrt_nonneg (2 : ℝ)
        nlinarith
      · norm_num [show Real.sqrt (4 : ℝ) = 2 from by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      · norm_num only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, pow_succ,
          pow_zero, one_mul]
        have h := Real.sq_sqrt (show (0 : ℝ) ≤ 8 by norm_num)
        have hp := Real.sqrt_nonneg (8 : ℝ)
        nlinarith
    exact ht.trans (by simpa only [Nat.cast_pow, Nat.cast_ofNat] using hs)
  · have hk4 : 4 ≤ k := by omega
    obtain ⟨n, he | ho⟩ := Nat.even_or_odd' k
    · subst k
      have hn : 2 ≤ n := by omega
      have ht := two_power_stationary_bound n n (by omega) le_rfl a d ha
      rw [show n + n = 2 * n by omega] at ht
      rw [two_power_sqrt_even]
      refine ht.trans ?_
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact_mod_cast (show 4 ≤ 2 * n + 1 by omega)
    · subst k
      have hn : 2 ≤ n := by omega
      have ht := two_power_stationary_bound n (n + 1) (by omega) (by omega) a d ha
      rw [show n + (n + 1) = 2 * n + 1 by omega] at ht
      rw [two_power_sqrt_odd]
      refine ht.trans ?_
      have hc : (6 : ℝ) ≤ ((2 * n + 1 + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 6 ≤ 2 * n + 1 + 1)
      have hcoef := two_power_odd_coefficient_bound.trans
        (mul_le_mul_of_nonneg_right hc (Real.sqrt_nonneg 2))
      calc
        4 * (2 : ℝ) ^ (n + 1) = (2 : ℝ) ^ n * 8 := by rw [pow_succ]; ring
        _ ≤ (2 : ℝ) ^ n * (((2 * n + 1 + 1 : ℕ) : ℝ) * Real.sqrt 2) :=
          mul_le_mul_of_nonneg_left hcoef (by positivity)
        _ = _ := by ring
theorem completeKloosterman_two_power_primitive_weil (k : ℕ) (a d : ℤ)
    (hprimitive : ¬ (2 : ℤ) ∣ a ∨ ¬ (2 : ℤ) ∣ d) :
    ‖completeKloosterman (2 ^ k) (a : ZMod (2 ^ k)) d‖ ≤
      ((k + 1 : ℕ) : ℝ) * Real.sqrt ((2 : ℝ) ^ k) := by
  rcases hprimitive with ha | hd
  · exact two_power_primitive_odd_left k a d ha
  · rw [completeKloosterman_symm]
    exact two_power_primitive_odd_left k d a hd
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
end
section
noncomputable section
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
theorem localGlobal_completeKloosterman_congr_modulus (q r : ℕ) [NeZero q] [NeZero r]
    (h : q = r) (a d : ℤ) :
    completeKloosterman q (a : ZMod q) d = completeKloosterman r (a : ZMod r) d := by
  subst r
  rfl
theorem localGlobal_completeKloosterman_one (a d : ℤ) :
    completeKloosterman 1 (a : ZMod 1) d = 1 := by
  rw [completeKloosterman_eq_sum_units]
  have hz (z : ZMod 1) : z = 0 := Subsingleton.elim _ _
  simp [hz]
theorem localGlobal_prime_power_descent_norm (p k : ℕ) [Fact p.Prime] (a d : ℤ) :
    ‖completeKloosterman (p ^ (k + 1)) ((p * a : ℤ) : ZMod (p ^ (k + 1)))
        (p * d)‖ ≤
      (p : ℝ) * ‖completeKloosterman (p ^ k) (a : ZMod (p ^ k)) d‖ := by
  have hp : p.Prime := Fact.out
  have hφ : (p ^ (k + 1)).totient ≤ p * (p ^ k).totient := by
    cases k with
    | zero => simpa using Nat.totient_le p
    | succ k =>
      rw [Nat.totient_prime_pow_succ hp, Nat.totient_prime_pow_succ hp, pow_succ]
      exact le_of_eq (by ring)
  have hpos : (0 : ℝ) < (p ^ k).totient := by
    exact_mod_cast Nat.totient_pos.mpr (pow_pos hp.pos k)
  have hs : completeKloosterman (p ^ (k + 1)) ((p * a : ℤ) : ZMod (p ^ (k + 1)))
      (p * d) = ((p ^ (k + 1)).totient : ℂ) / ((p ^ k).totient : ℂ) *
        completeKloosterman (p ^ k) (a : ZMod (p ^ k)) d := by
    rw [localGlobal_completeKloosterman_congr_modulus _ _ (pow_succ p k),
      completeKloosterman_common_factor]
    rw [pow_succ]
  rw [hs, norm_mul, norm_div, Complex.norm_natCast, Complex.norm_natCast]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply (div_le_iff₀ hpos).mpr
  exact_mod_cast hφ
theorem localGlobal_gcd_scale (p n : ℕ) (a d : ℤ) :
    (p * n).gcd ((p * a : ℤ).natAbs.gcd (p * d : ℤ).natAbs) =
      p * n.gcd (a.natAbs.gcd d.natAbs) := by
  simp only [Int.natAbs_mul, Int.natAbs_natCast, Nat.gcd_mul_left]
theorem localGlobal_sqrt_scale (p n g : ℕ) :
    Real.sqrt (p * g : ℕ) * Real.sqrt (p * n : ℕ) =
      (p : ℝ) * Real.sqrt g * Real.sqrt n := by
  simp only [Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg p)]
  calc
    _ = (Real.sqrt p * Real.sqrt p) * (Real.sqrt g * Real.sqrt n) := by ring
    _ = _ := by rw [Real.mul_self_sqrt (Nat.cast_nonneg p)]; ring
theorem completeKloosterman_prime_power_weil_of_primitive
    (p : ℕ) [Fact p.Prime]
    (hlocal : ∀ (k : ℕ) (a d : ℤ), (¬ (p : ℤ) ∣ a ∨ ¬ (p : ℤ) ∣ d) →
      ‖completeKloosterman (p ^ k) (a : ZMod (p ^ k)) d‖ ≤
        ((k + 1 : ℕ) : ℝ) * Real.sqrt (p ^ k : ℕ))
    (k : ℕ) (a d : ℤ) :
    ‖completeKloosterman (p ^ k) (a : ZMod (p ^ k)) d‖ ≤
      ((k + 1 : ℕ) : ℝ) * Real.sqrt ((p ^ k).gcd (a.natAbs.gcd d.natAbs)) *
        Real.sqrt (p ^ k : ℕ) := by
  induction k generalizing a d with
  | zero =>
    rw [localGlobal_completeKloosterman_congr_modulus _ _ (pow_zero p),
      localGlobal_completeKloosterman_one]
    simp
  | succ k ih =>
    by_cases hprimitive : ¬ (p : ℤ) ∣ a ∨ ¬ (p : ℤ) ∣ d
    · apply (hlocal (k + 1) a d hprimitive).trans
      have hg : (1 : ℝ) ≤ Real.sqrt ((p ^ (k + 1)).gcd (a.natAbs.gcd d.natAbs)) :=
        Real.one_le_sqrt.mpr (by
          exact_mod_cast Nat.gcd_pos_of_pos_left (a.natAbs.gcd d.natAbs)
            (pow_pos (Fact.out : p.Prime).pos (k + 1)))
      have hs := mul_le_mul_of_nonneg_left hg
        (show (0 : ℝ) ≤ ((k + 1 + 1 : ℕ) : ℝ) by positivity)
      simpa only [mul_one] using
        mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg (p ^ (k + 1) : ℕ))
    · obtain ⟨a', rfl⟩ := (not_or.mp hprimitive).1 |> not_not.mp
      obtain ⟨d', rfl⟩ := (not_or.mp hprimitive).2 |> not_not.mp
      calc
        _ ≤ (p : ℝ) * ‖completeKloosterman (p ^ k) (a' : ZMod (p ^ k)) d'‖ :=
          localGlobal_prime_power_descent_norm p k a' d'
        _ ≤ (p : ℝ) * (((k + 1 : ℕ) : ℝ) *
            Real.sqrt ((p ^ k).gcd (a'.natAbs.gcd d'.natAbs)) *
            Real.sqrt (p ^ k : ℕ)) :=
          mul_le_mul_of_nonneg_left (ih a' d') (Nat.cast_nonneg p)
        _ = ((k + 1 : ℕ) : ℝ) *
            (Real.sqrt ((p ^ (k + 1)).gcd
              ((p * a' : ℤ).natAbs.gcd (p * d' : ℤ).natAbs)) *
              Real.sqrt (p ^ (k + 1) : ℕ)) := by
          rw [pow_succ', localGlobal_gcd_scale, localGlobal_sqrt_scale]
          ring
        _ ≤ _ := by
          rw [mul_assoc]
          gcongr
          exact_mod_cast Nat.le_succ k
theorem localGlobal_card_divisors_prime_power (p k : ℕ) [Fact p.Prime] :
    (p ^ k).divisors.card = k + 1 := by
  simp [Nat.divisors_prime_pow (Fact.out : p.Prime)]
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
end
section
noncomputable section
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
theorem localGlobal_bezout_coprime (m n : ℕ) (h : m.Coprime n) :
    m.Coprime (m.gcdB n).natAbs ∧ n.Coprime (m.gcdA n).natAbs := by
  have he : (m : ℤ) * m.gcdA n + (n : ℤ) * m.gcdB n = 1 := by
    simpa only [h.gcd_eq_one, Nat.cast_one] using (Nat.gcd_eq_gcd_ab m n).symm
  have hb : IsCoprime (m : ℤ) (m.gcdB n) :=
    ⟨m.gcdA n, (n : ℤ), by simpa only [mul_comm] using he⟩
  have ha : IsCoprime (n : ℤ) (m.gcdA n) :=
    ⟨m.gcdB n, (m : ℤ), by simpa only [mul_comm, add_comm] using he⟩
  constructor
  · simpa only [Nat.coprime_iff_gcd_eq_one, Int.gcd_def, Int.natAbs_natCast] using
      Int.isCoprime_iff_gcd_eq_one.mp hb
  · simpa only [Nat.coprime_iff_gcd_eq_one, Int.gcd_def, Int.natAbs_natCast] using
      Int.isCoprime_iff_gcd_eq_one.mp ha
theorem localGlobal_gcd_twist (q : ℕ) (b a d : ℤ) (hb : q.Coprime b.natAbs) :
    q.gcd ((a * b).natAbs.gcd (d * b).natAbs) = q.gcd (a.natAbs.gcd d.natAbs) := by
  rw [Int.natAbs_mul, Int.natAbs_mul, Nat.gcd_mul_right]
  exact hb.symm.gcd_mul_right_cancel_right _
theorem localGlobal_gcd_coprime_mul (m n g : ℕ) (h : m.Coprime n) :
    (m * n).gcd g = m.gcd g * n.gcd g := by
  simpa only [Nat.gcd_comm] using h.gcd_mul g
theorem localGlobal_weil_envelope_mul (m n g : ℕ) (h : m.Coprime n) :
    ((m * n).divisors.card : ℝ) * Real.sqrt ((m * n).gcd g) * Real.sqrt (m * n : ℕ) =
      ((m.divisors.card : ℝ) * Real.sqrt (m.gcd g) * Real.sqrt m) *
        ((n.divisors.card : ℝ) * Real.sqrt (n.gcd g) * Real.sqrt n) := by
  rw [h.card_divisors_mul, localGlobal_gcd_coprime_mul m n g h]
  simp only [Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg (m.gcd g)),
    Real.sqrt_mul (Nat.cast_nonneg m)]
  ring
theorem completeKloosterman_weil_of_primitive_prime_power
    (hlocal : ∀ (p k : ℕ) (_ : Fact p.Prime) (a d : ℤ),
      (¬ (p : ℤ) ∣ a ∨ ¬ (p : ℤ) ∣ d) →
      ‖completeKloosterman (p ^ k) (a : ZMod (p ^ k)) d‖ ≤
        ((k + 1 : ℕ) : ℝ) * Real.sqrt (p ^ k : ℕ))
    (q : ℕ) [NeZero q] (a d : ℤ) :
    ‖completeKloosterman q (a : ZMod q) d‖ ≤
      (q.divisors.card : ℝ) * Real.sqrt (q.gcd (a.natAbs.gcd d.natAbs)) * Real.sqrt q := by
  have hall : ∀ (q : ℕ) (_ : NeZero q) (a d : ℤ),
      ‖completeKloosterman q (a : ZMod q) d‖ ≤
        (q.divisors.card : ℝ) * Real.sqrt (q.gcd (a.natAbs.gcd d.natAbs)) *
          Real.sqrt q := by
    refine Nat.recOnPrimeCoprime ?_ ?_ ?_
    · intro hq
      exact False.elim (hq.out rfl)
    · intro p k hp hq a d
      let : Fact p.Prime := ⟨hp⟩
      rw [localGlobal_card_divisors_prime_power]
      exact completeKloosterman_prime_power_weil_of_primitive p
        (fun k a d ↦ hlocal p k inferInstance a d) k a d
    · intro m n hm hn hmn hmBound hnBound hq a d
      let : NeZero m := ⟨by omega⟩
      let : NeZero n := ⟨by omega⟩
      have htwist := localGlobal_bezout_coprime m n hmn
      rw [completeKloosterman_crt m n hmn, norm_mul]
      have hleft := hmBound inferInstance (a * m.gcdB n) (d * m.gcdB n)
      have hright := hnBound inferInstance (a * m.gcdA n) (d * m.gcdA n)
      rw [localGlobal_gcd_twist m _ a d htwist.1] at hleft
      rw [localGlobal_gcd_twist n _ a d htwist.2] at hright
      rw [localGlobal_weil_envelope_mul m n _ hmn]
      exact mul_le_mul hleft hright (norm_nonneg _) (by positivity)
  exact hall q inferInstance a d
theorem completeKloosterman_weil_zmod_of_primitive_prime_power
    (hlocal : ∀ (p k : ℕ) (_ : Fact p.Prime) (a d : ℤ),
      (¬ (p : ℤ) ∣ a ∨ ¬ (p : ℤ) ∣ d) →
      ‖completeKloosterman (p ^ k) (a : ZMod (p ^ k)) d‖ ≤
        ((k + 1 : ℕ) : ℝ) * Real.sqrt (p ^ k : ℕ))
    (q : ℕ) [NeZero q] (m : ZMod q) (d : ℤ) :
    ‖completeKloosterman q m d‖ ≤
      (q.divisors.card : ℝ) * Real.sqrt (q.gcd (m.val.gcd d.natAbs)) * Real.sqrt q := by
  simpa only [Int.natAbs_natCast, Int.cast_natCast, ZMod.natCast_zmod_val] using
    completeKloosterman_weil_of_primitive_prime_power hlocal q (m.val : ℤ) d
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
end
section
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open Finset
def fouvryTau (k : ℕ) : ArithmeticFunction ℕ := ArithmeticFunction.zeta ^ k
theorem fouvryTau_multiplicative (k : ℕ) : (fouvryTau k).IsMultiplicative :=
  ArithmeticFunction.isMultiplicative_zeta.pow
@[simp]
theorem fouvryTau_one (k : ℕ) : fouvryTau k 1 = 1 :=
  (fouvryTau_multiplicative k).map_one
theorem fouvryTau_order_one {n : ℕ} (hn : n ≠ 0) : fouvryTau 1 n = 1 := by
  simp [fouvryTau, ArithmeticFunction.zeta_apply, hn]
theorem fouvryTau_succ (k n : ℕ) :
    fouvryTau (k + 1) n = ∑ d ∈ n.divisors, fouvryTau k d := by
  exact ArithmeticFunction.coe_mul_zeta_apply (f := fouvryTau k)
theorem fouvryTau_two (n : ℕ) : fouvryTau 2 n = n.divisors.card := by
  rw [show 2 = 1 + 1 from rfl, fouvryTau_succ]
  trans ∑ _d ∈ n.divisors, 1
  · exact sum_congr rfl (fun d hd => fouvryTau_order_one (Nat.pos_of_mem_divisors hd).ne')
  · simp
theorem fouvryTau_prime_pow {p : ℕ} (hp : p.Prime) (k a : ℕ) :
    fouvryTau k (p ^ a) = k.multichoose a := by
  induction k generalizing a with
  | zero =>
    cases a with
    | zero => simp
    | succ a =>
      simp [fouvryTau, hp.ne_one]
  | succ k ih =>
    rw [fouvryTau_succ, Nat.sum_divisors_prime_pow hp]
    simp_rw [ih]
    rw [Nat.sum_range_multichoose, Nat.multichoose_eq]
    rw [show k + 1 + a - 1 = a + k by omega]
    exact Nat.choose_symm_of_eq_add (by omega)
private theorem multichoose_step (k a : ℕ) :
    k.multichoose (a + 1) * (a + 1) = k.multichoose a * (k + a) := by
  cases k with
  | zero => cases a <;> simp
  | succ k =>
    simp only [Nat.multichoose_eq]
    rw [show k + 1 + (a + 1) - 1 = k + a + 1 by omega,
      show k + 1 + a - 1 = k + a by omega,
      show k + 1 + a = k + a + 1 by omega]
    exact (Nat.add_one_mul_choose_eq (k + a) a).symm.trans (Nat.mul_comm _ _)
private theorem multichoose_mul_le (k l a : ℕ) :
    k.multichoose a * l.multichoose a ≤ (k * l).multichoose a := by
  cases k with
  | zero => cases a <;> simp
  | succ k =>
    cases l with
    | zero => cases a <;> simp
    | succ l =>
    induction a with
    | zero => simp
    | succ a ih =>
      have hstep := multichoose_step (k + 1) a
      have hstep' := multichoose_step (l + 1) a
      have hstep'' := multichoose_step ((k + 1) * (l + 1)) a
      have hratio : (k + 1 + a) * (l + 1 + a) ≤
          ((k + 1) * (l + 1) + a) * (a + 1) := by
        nlinarith [Nat.zero_le (a * k * l)]
      apply le_of_mul_le_mul_right (a := (a + 1) ^ 2) _ (by positivity)
      calc
        (k + 1).multichoose (a + 1) * (l + 1).multichoose (a + 1) * (a + 1) ^ 2 =
            ((k + 1).multichoose a * (l + 1).multichoose a) *
              ((k + 1 + a) * (l + 1 + a)) := by
              calc
                _ = ((k + 1).multichoose (a + 1) * (a + 1)) *
                    ((l + 1).multichoose (a + 1) * (a + 1)) := by ring
                _ = _ := by rw [hstep, hstep']; ring
        _ ≤ ((k + 1) * (l + 1)).multichoose a *
            (((k + 1) * (l + 1) + a) * (a + 1)) := Nat.mul_le_mul ih hratio
        _ = ((k + 1) * (l + 1)).multichoose (a + 1) * (a + 1) ^ 2 := by
              rw [← mul_assoc, ← hstep'']
              ring
        _ ≤ _ := le_rfl
theorem fouvryTau_mul_le (k l n : ℕ) :
    fouvryTau k n * fouvryTau l n ≤ fouvryTau (k * l) n := by
  obtain rfl | hn := eq_or_ne n 0
  · simp
  rw [(fouvryTau_multiplicative k).multiplicative_factorization _ hn,
    (fouvryTau_multiplicative l).multiplicative_factorization _ hn,
    (fouvryTau_multiplicative (k * l)).multiplicative_factorization _ hn]
  simp only [Finsupp.prod, Nat.support_factorization]
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_le_prod'
  intro p hp
  simp only [fouvryTau_prime_pow (Nat.prime_of_mem_primeFactors hp)]
  exact multichoose_mul_le _ _ _
theorem fouvryTau_pow_le (k r : ℕ) {n : ℕ} (hn : n ≠ 0) :
    fouvryTau k n ^ r ≤ fouvryTau (k ^ r) n := by
  induction r with
  | zero => simp [fouvryTau_order_one hn]
  | succ r ih =>
    calc
      _ = fouvryTau k n ^ r * fouvryTau k n := pow_succ _ _
      _ ≤ fouvryTau (k ^ r) n * fouvryTau k n := Nat.mul_le_mul_right _ ih
      _ ≤ fouvryTau (k ^ r * k) n := fouvryTau_mul_le _ _ _
      _ = _ := by rw [pow_succ]
private noncomputable def reciprocalSum (N : ℕ) : ℝ :=
  ∑ d ∈ Ioc 0 N, (d : ℝ)⁻¹
private theorem reciprocalSum_nonneg (N : ℕ) : 0 ≤ reciprocalSum N :=
  Finset.sum_nonneg (fun _ _ => by positivity)
private theorem reciprocalSum_mono {M N : ℕ} (h : M ≤ N) :
    reciprocalSum M ≤ reciprocalSum N :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ioc_subset_Ioc_right h)
    (fun _ _ _ => by positivity)
private theorem reciprocalSum_le_log (N : ℕ) :
    reciprocalSum N ≤ 1 + Real.log N := by
  convert harmonic_le_one_add_log N using 1
  have heq : Ioc 0 N = Icc 1 N := by ext; simp only [mem_Ioc, mem_Icc]; omega
  simp [reciprocalSum, harmonic_eq_sum_Icc, heq]
private theorem sum_fouvryTau_le_harmonic (k N : ℕ) :
    (∑ n ∈ Ioc 0 N, (fouvryTau (k + 1) n : ℝ)) ≤
      N * reciprocalSum N ^ k := by
  induction k generalizing N with
  | zero =>
    simp only [zero_add, pow_zero, mul_one]
    have : ∑ n ∈ Ioc 0 N, fouvryTau 1 n = N := by
      simpa [fouvryTau] using ArithmeticFunction.sum_Ioc_zeta N
    exact_mod_cast this.le
  | succ k ih =>
    have hrec : ∑ n ∈ Ioc 0 N, fouvryTau (k + 1 + 1) n =
        ∑ d ∈ Ioc 0 N, ∑ n ∈ Ioc 0 (N / d), fouvryTau (k + 1) n := by
      change (∑ n ∈ Ioc 0 N,
        (ArithmeticFunction.zeta ^ (k + 1 + 1)) n) = _
      rw [pow_succ', ArithmeticFunction.sum_Ioc_mul_eq_sum_sum]
      apply sum_congr rfl
      intro d hd
      rw [ArithmeticFunction.zeta_apply_ne (mem_Ioc.mp hd).1.ne', one_mul]
      rfl
    rw [show (∑ n ∈ Ioc 0 N, (fouvryTau (k + 1 + 1) n : ℝ)) =
        ∑ d ∈ Ioc 0 N, ∑ n ∈ Ioc 0 (N / d), (fouvryTau (k + 1) n : ℝ) by
          exact_mod_cast hrec]
    calc
      _ ≤ ∑ d ∈ Ioc 0 N, (N / d : ℕ) * reciprocalSum (N / d) ^ k :=
        sum_le_sum (fun d _ => ih (N / d))
      _ ≤ ∑ d ∈ Ioc 0 N, ((N : ℝ) / d) * reciprocalSum N ^ k := by
        apply sum_le_sum
        intro d hd
        apply mul_le_mul
        · exact Nat.cast_div_le
        · exact pow_le_pow_left₀ (reciprocalSum_nonneg _) (reciprocalSum_mono (Nat.div_le_self _ _)) _
        · exact pow_nonneg (reciprocalSum_nonneg _) _
        · positivity
      _ = N * reciprocalSum N ^ (k + 1) := by
        simp only [div_eq_mul_inv, ← sum_mul, ← mul_sum, reciprocalSum, pow_succ]
        ring
theorem sum_fouvryTau_le (k N : ℕ) :
    (∑ n ∈ Ioc 0 N, (fouvryTau (k + 1) n : ℝ)) ≤
      N * (1 + Real.log N) ^ k := by
  refine (sum_fouvryTau_le_harmonic k N).trans ?_
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (reciprocalSum_nonneg _) (reciprocalSum_le_log _) _) (by positivity)
theorem sum_fouvryTau_le_real {k : ℕ} (hk : 1 ≤ k) {x : ℝ} (hx : 1 ≤ x) :
    (∑ n ∈ Ioc 0 ⌊x⌋₊, (fouvryTau k n : ℝ)) ≤
      x * (1 + Real.log x) ^ (k - 1) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have hfloor : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by simpa using hx)
  have hlog : 1 + Real.log (⌊x⌋₊ : ℝ) ≤ 1 + Real.log x := by
    have := Real.log_le_log (by exact_mod_cast (show 0 < ⌊x⌋₊ by omega))
      (Nat.floor_le (by linarith : 0 ≤ x))
    linarith
  have hnonneg : 0 ≤ 1 + Real.log (⌊x⌋₊ : ℝ) := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ ⌊x⌋₊ by exact_mod_cast hfloor)
    linarith
  simpa only [Nat.succ_sub_one] using
    (sum_fouvryTau_le j ⌊x⌋₊).trans
      (mul_le_mul (Nat.floor_le (by linarith)) (pow_le_pow_left₀ hnonneg hlog j)
        (pow_nonneg hnonneg j) (by linarith : 0 ≤ x))
theorem sum_fouvryTau_pow_le_real {k : ℕ} (hk : 1 ≤ k) (r : ℕ)
    {x : ℝ} (hx : 1 ≤ x) :
    (∑ n ∈ Ioc 0 ⌊x⌋₊, (fouvryTau k n : ℝ) ^ r) ≤
      x * (1 + Real.log x) ^ (k ^ r - 1) := by
  calc
    _ ≤ ∑ n ∈ Ioc 0 ⌊x⌋₊, (fouvryTau (k ^ r) n : ℝ) := by
      apply sum_le_sum
      intro n hn
      exact_mod_cast fouvryTau_pow_le k r (mem_Ioc.mp hn).1.ne'
    _ ≤ _ := sum_fouvryTau_le_real (Nat.one_le_pow r k hk) hx
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
section
noncomputable section
open Finset Filter
open scoped Topology
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
variable {q : ℕ} [NeZero q]
def reciprocalInterval (q : ℕ) [NeZero q] (d : ℤ) (X Y : ℝ) : ℂ :=
  ∑ c ∈ Ioc ⌊X⌋ ⌊Y⌋, reciprocalPhase q d (c : ZMod q)
theorem reciprocalInterval_eq_incomplete (d : ℤ) {X Y : ℝ} (hXY : X ≤ Y) :
    reciprocalInterval q d X Y =
      incompleteReciprocal q d (⌊X⌋ + 1) (⌊Y⌋ - ⌊X⌋).toNat := by
  have hfloor : ⌊X⌋ ≤ ⌊Y⌋ := Int.floor_mono hXY
  unfold reciprocalInterval incompleteReciprocal
  symm
  refine sum_bij (fun j _ ↦ ⌊X⌋ + 1 + (j : ℤ)) ?_ ?_ ?_ ?_
  · intro j hj
    simp only [mem_range] at hj
    simp only [mem_Ioc]
    omega
  · intro a _ b _ hab
    omega
  · intro c hc
    simp only [mem_Ioc] at hc
    refine ⟨(c - (⌊X⌋ + 1)).toNat, ?_, ?_⟩
    · simp only [mem_range]
      omega
    · omega
  · intro j _
    congr 1
    push_cast
    rfl
omit [NeZero q] in
theorem reciprocalInterval_length_le {X Y : ℝ} (h : Y - X ≤ q) :
    (⌊Y⌋ - ⌊X⌋).toNat ≤ q := by
  have hf := Int.floor_mono (show Y ≤ X + (q : ℝ) by linarith)
  rw [Int.floor_add_natCast] at hf
  omega
theorem fouvryTau_pow_pointwise (k r : ℕ) (hk : 1 ≤ k) {n : ℕ} (hn : 0 < n) :
    (fouvryTau k n : ℝ) ^ r ≤
      (n : ℝ) * (1 + Real.log n) ^ (k ^ r - 1) := by
  calc
    _ ≤ ∑ m ∈ Ioc 0 n, (fouvryTau k m : ℝ) ^ r :=
      single_le_sum (fun _ _ ↦ by positivity) (mem_Ioc.mpr ⟨hn, le_rfl⟩)
    _ ≤ _ := by
      simpa only [Nat.floor_natCast] using
        sum_fouvryTau_pow_le_real (r := r) hk (show (1 : ℝ) ≤ n by exact_mod_cast hn)
theorem eventually_divisors_completion_loss {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      (n.divisors.card : ℝ) * (3 + 2 * Real.log n) ≤ (n : ℝ) ^ ε := by
  obtain ⟨r, hr⟩ := exists_nat_gt (1 / ε)
  have hr0 : r ≠ 0 := by
    intro h
    subst r
    simp only [Nat.cast_zero] at hr
    have := one_div_pos.mpr hε
    linarith
  have hgap : 0 < ε * r - 1 := by
    have := (div_lt_iff₀ hε).mp hr
    nlinarith
  let K := 2 ^ r - 1
  have hs : (fun x : ℝ ↦ Real.log x ^ (K + r)) =o[atTop]
      (fun x ↦ x ^ (ε * r - 1)) := by
    simpa only [Real.rpow_natCast] using
      isLittleO_log_rpow_rpow_atTop (K + r : ℕ) hgap
  have hb := (hs.const_mul_left ((2 : ℝ) ^ K * 5 ^ r)).bound
    (by norm_num : (0 : ℝ) < 1)
  have hevent : ∀ᶠ x : ℝ in atTop,
      1 ≤ Real.log x ∧ 1 ≤ x ∧
      2 ^ K * 5 ^ r * Real.log x ^ (K + r) ≤ x ^ (ε * r - 1) := by
    filter_upwards [hb, Real.tendsto_log_atTop.eventually_ge_atTop 1,
      eventually_ge_atTop (1 : ℝ)] with x hx hl hx1
    refine ⟨hl, hx1, ?_⟩
    simpa only [Real.norm_eq_abs, abs_of_nonneg (by positivity :
      0 ≤ (2 : ℝ) ^ K * 5 ^ r * Real.log x ^ (K + r)),
      abs_of_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ x) _), one_mul] using hx
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hevent,
    eventually_ge_atTop (1 : ℕ)] with n hn hn1
  rcases hn with ⟨hlog, hnR, hpay⟩
  have hn0 : (0 : ℝ) < n := by positivity
  have hm := fouvryTau_pow_pointwise 2 r (by norm_num) (by omega : 0 < n)
  rw [fouvryTau_two] at hm
  apply le_of_pow_le_pow_left₀ hr0 (Real.rpow_nonneg hn0.le ε)
  calc
    ((n.divisors.card : ℝ) * (3 + 2 * Real.log n)) ^ r
      ≤ ((n : ℝ) * (1 + Real.log n) ^ K) * (3 + 2 * Real.log n) ^ r := by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_right hm (by positivity)
    _ ≤ ((n : ℝ) * (2 * Real.log n) ^ K) * (5 * Real.log n) ^ r := by
      gcongr <;> linarith
    _ = (n : ℝ) * (2 ^ K * 5 ^ r * Real.log n ^ (K + r)) := by
      rw [pow_add, mul_pow, mul_pow]
      ring
    _ ≤ (n : ℝ) * (n : ℝ) ^ (ε * r - 1) :=
      mul_le_mul_of_nonneg_left hpay hn0.le
    _ = ((n : ℝ) ^ ε) ^ r := by
      rw [← Real.rpow_mul_natCast hn0.le, mul_comm (n : ℝ),
        ← Real.rpow_add_one hn0.ne', sub_add_cancel]
theorem divisors_completion_loss {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n →
      (n.divisors.card : ℝ) * (3 + 2 * Real.log n) ≤ C * (n : ℝ) ^ ε := by
  obtain ⟨N, hN⟩ := (eventually_atTop.mp (eventually_divisors_completion_loss hε))
  let C : ℝ := 1 + (N : ℝ) * (3 + 2 * N)
  have hC : 1 ≤ C := by
    dsimp [C]
    exact le_add_of_nonneg_right (by positivity)
  refine ⟨C, lt_of_lt_of_le zero_lt_one hC, ?_⟩
  intro n hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hp : 1 ≤ (n : ℝ) ^ ε := Real.one_le_rpow hn1 hε.le
  by_cases hlarge : N ≤ n
  · exact (hN n hlarge).trans (le_mul_of_one_le_left (by positivity) hC)
  · have hnN : (n : ℝ) ≤ N := by exact_mod_cast (le_of_lt (lt_of_not_ge hlarge))
    have hdiv : (n.divisors.card : ℝ) ≤ N :=
      (by exact_mod_cast Nat.card_divisors_le_self n : (n.divisors.card : ℝ) ≤ n).trans hnN
    have hlog : Real.log n ≤ N := by
      have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < n)
      linarith
    calc
      _ ≤ (N : ℝ) * (3 + 2 * N) := by
        gcongr
      _ ≤ C := by dsimp [C]; linarith
      _ ≤ _ := le_mul_of_one_le_right (by positivity) hp
theorem completeKloosterman_gcd_envelope (d : ℤ)
    (hWeil : ∀ m : ZMod q, ‖completeKloosterman q m d‖ ≤
      (q.divisors.card : ℝ) *
        Real.sqrt (q.gcd (m.val.gcd d.natAbs)) * Real.sqrt q) :
    ∀ m : ZMod q, ‖completeKloosterman q m d‖ ≤
      (q.divisors.card : ℝ) * Real.sqrt (q.gcd d.natAbs) * Real.sqrt q := by
  intro m
  apply (hWeil m).trans
  gcongr
  exact Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (NeZero.pos q))
    (Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
      ((Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_right _ _)))
theorem reciprocalInterval_weil_to_fouvry
    (hWeil : ∀ (q : ℕ) (_ : NeZero q) (m : ZMod q) (d : ℤ),
      ‖completeKloosterman q m d‖ ≤ (q.divisors.card : ℝ) *
        Real.sqrt (q.gcd (m.val.gcd d.natAbs)) * Real.sqrt q)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) (_ : NeZero q) (d : ℤ) (X Y : ℝ),
      X ≤ Y → Y - X ≤ q →
      ‖reciprocalInterval q d X Y‖ ≤
        C * Real.sqrt (q.gcd d.natAbs) * (q : ℝ) ^ (1 / 2 + ε : ℝ) := by
  obtain ⟨C, hC, hpay⟩ := divisors_completion_loss hε
  refine ⟨C, hC, ?_⟩
  intro q hq d X Y hXY hlen
  have hqR : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  rw [reciprocalInterval_eq_incomplete d hXY]
  calc
    _ ≤ (3 + 2 * Real.log q) *
        ((q.divisors.card : ℝ) * Real.sqrt (q.gcd d.natAbs) * Real.sqrt q) :=
      incompleteReciprocal_norm_le_log d (⌊X⌋ + 1) _ (reciprocalInterval_length_le hlen) _
        (completeKloosterman_gcd_envelope d (hWeil q hq · d))
    _ = ((q.divisors.card : ℝ) * (3 + 2 * Real.log q)) *
        Real.sqrt (q.gcd d.natAbs) * Real.sqrt q := by ring
    _ ≤ (C * (q : ℝ) ^ ε) * Real.sqrt (q.gcd d.natAbs) * Real.sqrt q :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hpay q (NeZero.pos q)) (Real.sqrt_nonneg _))
        (Real.sqrt_nonneg _)
    _ = _ := by
      simp only [Real.sqrt_eq_rpow]
      rw [Real.rpow_add hqR]
      ring
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
end
section
noncomputable section
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
theorem completeKloosterman_prime_power_primitive_weil (p k : ℕ) [Fact p.Prime]
    (a d : ℤ) (hprimitive : ¬ (p : ℤ) ∣ a ∨ ¬ (p : ℤ) ∣ d) :
    ‖completeKloosterman (p ^ k) (a : ZMod (p ^ k)) d‖ ≤
      ((k + 1 : ℕ) : ℝ) * Real.sqrt (p ^ k : ℕ) := by
  by_cases hp : p = 2
  · subst p
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using
      completeKloosterman_two_power_primitive_weil k a d hprimitive
  · exact completeKloosterman_odd_prime_power_primitive_weil p k hp a d hprimitive
theorem completeKloosterman_weil_zmod (q : ℕ) [NeZero q] (m : ZMod q) (d : ℤ) :
    ‖completeKloosterman q m d‖ ≤
      (q.divisors.card : ℝ) * Real.sqrt (q.gcd (m.val.gcd d.natAbs)) *
        Real.sqrt q := by
  exact completeKloosterman_weil_zmod_of_primitive_prime_power
    (fun p k _ a d ↦ completeKloosterman_prime_power_primitive_weil p k a d) q m d
theorem reciprocalInterval_fouvry {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) (_ : NeZero q) (d : ℤ) (X Y : ℝ),
      X ≤ Y → Y - X ≤ q →
      ‖reciprocalInterval q d X Y‖ ≤
        C * Real.sqrt (q.gcd d.natAbs) * (q : ℝ) ^ (1 / 2 + ε : ℝ) := by
  exact reciprocalInterval_weil_to_fouvry
    (fun q _ m d ↦ completeKloosterman_weil_zmod q m d) hε
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
end
section
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open Finset
theorem gcd_le_divisor_sum {a : ℕ} (ha : a ≠ 0) (n : ℕ) :
    a.gcd n ≤ ∑ d ∈ a.divisors, if d ∣ n then d else 0 := by
  have hg : a.gcd n ∈ a.divisors :=
    Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left a n, ha⟩
  calc
    a.gcd n = (if a.gcd n ∣ n then a.gcd n else 0) := by
      rw [if_pos (Nat.gcd_dvd_right a n)]
    _ ≤ ∑ d ∈ a.divisors, if d ∣ n then d else 0 :=
      Finset.single_le_sum (f := fun d => if d ∣ n then d else 0)
        (fun _ _ => Nat.zero_le _) hg
theorem sum_divisor_majorant (a N : ℕ) :
    (∑ n ∈ Ioc 0 N, ∑ d ∈ a.divisors, if d ∣ n then d else 0) =
      ∑ d ∈ a.divisors, d * (N / d) := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d _
  rw [← Finset.sum_filter]
  simp [Nat.Ioc_filter_dvd_card_eq_div, Nat.mul_comm]
theorem sum_gcd_le_divisor_floor {a : ℕ} (ha : a ≠ 0) (N : ℕ) :
    (∑ n ∈ Ioc 0 N, a.gcd n) ≤ ∑ d ∈ a.divisors, d * (N / d) := by
  calc
    _ ≤ ∑ n ∈ Ioc 0 N, ∑ d ∈ a.divisors, if d ∣ n then d else 0 :=
      Finset.sum_le_sum (fun n _ => gcd_le_divisor_sum ha n)
    _ = _ := sum_divisor_majorant a N
theorem sum_gcd_le {a : ℕ} (ha : a ≠ 0) (N : ℕ) :
    (∑ n ∈ Ioc 0 N, a.gcd n) ≤ N * a.divisors.card := by
  calc
    _ ≤ ∑ d ∈ a.divisors, d * (N / d) := sum_gcd_le_divisor_floor ha N
    _ ≤ ∑ _d ∈ a.divisors, N :=
      Finset.sum_le_sum (fun d _ => Nat.mul_div_le N d)
    _ = _ := by simp [Nat.mul_comm]
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
section
open Finset Real
open scoped BigOperators Classical
namespace TwinH2.ReciprocalWeil
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
theorem sqrt_nat_le_self (n : ℕ) : Real.sqrt (n:ℝ) ≤ (n:ℝ) := by
  apply Real.sqrt_le_self_iff.mpr
  by_cases hn : n = 0
  · exact Or.inl (by simp [hn])
  · right
    have hn1 : 1 ≤ n := by omega
    exact_mod_cast hn1
theorem gcd_mean_Ioc {v : ℕ} (hv : v ≠ 0) (N : ℕ) :
    (∑ c ∈ Ioc 0 N, (Nat.gcd c v:ℝ)) ≤ (N:ℝ)*(v.divisors.card:ℝ) := by
  have h : (∑ c ∈ Ioc 0 N, Nat.gcd c v) ≤ N*v.divisors.card := by
    simpa only [Nat.gcd_comm] using sum_gcd_le hv N
  exact_mod_cast h
end TwinH2.ReciprocalWeil
end
section
noncomputable section
open Finset Real
open scoped BigOperators Classical
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
namespace TwinH2.ReciprocalWeil
theorem bezout_residue_inverse (c z : ℕ) (h : c.Coprime z) :
    (z : ZMod c)*(c.gcdB z : ZMod c) = 1 := by
  have he : (c : ℤ)*c.gcdA z + (z : ℤ)*c.gcdB z = 1 := by
    simpa only [h.gcd_eq_one, Nat.cast_one] using (Nat.gcd_eq_gcd_ab c z).symm
  have hm := congrArg (fun n : ℤ => (n : ZMod c)) he
  simpa using hm
def shiftedReciprocalRow (c z : ℕ) (y : ℤ) (l u : ℝ) : ℂ :=
  if hc : c = 0 then 0 else
    letI : NeZero c := ⟨hc⟩
    if c.Coprime z then reciprocalInterval c (y*c.gcdB z) l u else 0
private theorem shiftedReciprocalRow_norm_short {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ (c z : ℕ) (y : ℤ) (l u : ℝ), 0 < c → l ≤ u → u-l ≤ c →
      ‖shiftedReciprocalRow c z y l u‖ ≤ K*sqrt (c.gcd y.natAbs : ℝ)*(c : ℝ)^(1/2+ε : ℝ) := by
  obtain ⟨K,hK,hb⟩ := reciprocalInterval_fouvry hε
  refine ⟨K,hK,?_⟩
  intro c z y l u hc hlu hlen
  have : NeZero c := ⟨hc.ne'⟩
  by_cases hz : c.Coprime z
  · have hcop := (localGlobal_bezout_coprime c z hz).1
    have hg : c.gcd (y*c.gcdB z).natAbs = c.gcd y.natAbs := by
      rw [Int.natAbs_mul]
      exact hcop.symm.gcd_mul_right_cancel_right _
    simpa only [shiftedReciprocalRow, dif_neg hc.ne', if_pos hz, hg] using
      hb c inferInstance (y*c.gcdB z) l u hlu hlen
  · simp only [shiftedReciprocalRow,dif_neg hc.ne',if_neg hz,norm_zero]
    positivity
private theorem shiftedReciprocalRow_split (c z : ℕ) (y : ℤ) {l m u : ℝ}
    (hm : l ≤ m) (hu : m ≤ u) :
    shiftedReciprocalRow c z y l u = shiftedReciprocalRow c z y l m + shiftedReciprocalRow c z y m u := by
  by_cases hc : c=0
  · simp [shiftedReciprocalRow,hc]
  have : NeZero c := ⟨hc⟩
  by_cases hz : c.Coprime z
  · simp only [shiftedReciprocalRow, dif_neg hc, if_pos hz, reciprocalInterval]
    have hm' := Int.floor_mono hm
    have hu' := Int.floor_mono hu
    have he : Ioc ⌊l⌋ ⌊u⌋ = Ioc ⌊l⌋ ⌊m⌋ ∪ Ioc ⌊m⌋ ⌊u⌋ := by
      ext i
      simp only [mem_Ioc,mem_union]
      omega
    have hd : Disjoint (Ioc ⌊l⌋ ⌊m⌋) (Ioc ⌊m⌋ ⌊u⌋) := by
      apply disjoint_left.mpr
      intro i hi hi'
      exact (not_lt_of_ge (mem_Ioc.mp hi).2) (mem_Ioc.mp hi').1
    rw [he,sum_union hd]
  · simp [shiftedReciprocalRow,hc,hz]
theorem shiftedReciprocalRow_norm {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ (c z : ℕ) (y : ℤ) (l u : ℝ), 0 < c → l ≤ u → u-l ≤ 4*c →
      ‖shiftedReciprocalRow c z y l u‖ ≤ K*sqrt (c.gcd y.natAbs : ℝ)*(c : ℝ)^(1/2+ε : ℝ) := by
  obtain ⟨K,hK,hb⟩ := shiftedReciprocalRow_norm_short hε
  refine ⟨4*K,by positivity,?_⟩
  intro c z y l u hc hlu hlen
  let B := K*sqrt (c.gcd y.natAbs : ℝ)*(c : ℝ)^(1/2+ε : ℝ)
  have two (i j : ℝ) (hij : i ≤ j) (hj : j-i ≤ 2*c) : ‖shiftedReciprocalRow c z y i j‖ ≤ 2*B := by
    rw [shiftedReciprocalRow_split c z y (m := (i+j)/2) (by linarith) (by linarith)]
    exact (norm_add_le _ _).trans ((add_le_add (hb c z y _ _ hc (by linarith) (by linarith))
      (hb c z y _ _ hc (by linarith) (by linarith))).trans_eq (by dsimp [B]; ring))
  rw [shiftedReciprocalRow_split c z y (m := (l+u)/2) (by linarith) (by linarith)]
  exact (norm_add_le _ _).trans ((add_le_add (two _ _ (by linarith) (by linarith))
    (two _ _ (by linarith) (by linarith))).trans_eq (by dsimp [B]; ring))
end TwinH2.ReciprocalWeil
end
end
section
noncomputable section
open Finset Real
open scoped BigOperators Classical
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open TwinH2.ReciprocalWeil
namespace TwinH2.MaynardW4
def phase (c z : ℕ) (y b : ℤ) : ℂ :=
  if hc : c = 0 then 0 else
    letI : NeZero c := ⟨hc⟩
    if c.Coprime z then reciprocalPhase c (y*c.gcdB z) (b : ZMod c) else 0
theorem row_eq_sum (c z : ℕ) (y : ℤ) (l u : ℝ) :
    shiftedReciprocalRow c z y l u = ∑ b ∈ Ioc ⌊l⌋ ⌊u⌋, phase c z y b := by
  by_cases hc : c=0
  · simp [shiftedReciprocalRow,phase,hc]
  have : NeZero c := ⟨hc⟩
  by_cases hz : c.Coprime z <;>
    simp [shiftedReciprocalRow,phase,reciprocalInterval,hc,hz]
theorem row_add (c z : ℕ) (y : ℤ) {l m u : ℝ} (hl : l ≤ m) (hu : m ≤ u) :
    shiftedReciprocalRow c z y l u =
      shiftedReciprocalRow c z y l m + shiftedReciprocalRow c z y m u := by
  simp only [row_eq_sum]
  have hl' := Int.floor_mono hl
  have hu' := Int.floor_mono hu
  have he : Ioc ⌊l⌋ ⌊u⌋ = Ioc ⌊l⌋ ⌊m⌋ ∪ Ioc ⌊m⌋ ⌊u⌋ := by
    ext i
    simp only [mem_Ioc,mem_union]
    omega
  rw [he,sum_union]
  exact disjoint_left.mpr (fun i hi hi' => (not_lt_of_ge (mem_Ioc.mp hi).2) (mem_Ioc.mp hi').1)
theorem long_row_norm {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ (c z : ℕ) (y : ℤ) (l u : ℝ), 0 < c → l ≤ u →
      ‖shiftedReciprocalRow c z y l u‖ ≤
        (1+(u-l)/(c : ℝ))*(K*sqrt (c.gcd y.natAbs : ℝ)*(c : ℝ)^(1/2+ε : ℝ)) := by
  obtain ⟨K,hK,hr⟩ := shiftedReciprocalRow_norm hε
  refine ⟨K,hK,fun c z y l u hc hlu => ?_⟩
  let W := K*sqrt (c.gcd y.natAbs : ℝ)*(c : ℝ)^(1/2+ε : ℝ)
  have hc' : 0 < (c : ℝ) := by exact_mod_cast hc
  have hW : 0 ≤ W := by dsimp [W]; positivity
  have blocks (k : ℕ) (l u : ℝ) (hu : l ≤ u) (hlen : u-l ≤ (k : ℝ)*c) :
      ‖shiftedReciprocalRow c z y l u‖ ≤ (k : ℝ)*W := by
    induction k generalizing l with
    | zero =>
      have he : l = u := by push_cast at hlen; linarith
      simp [he,row_eq_sum]
    | succ k ih =>
      let m := min u (l+(c : ℝ))
      have hm : l ≤ m := le_min hu (by linarith)
      have hmu : m ≤ u := min_le_left _ _
      have hml : m ≤ l+(c : ℝ) := min_le_right _ _
      have hrest : u-m ≤ (k : ℝ)*c := by
        dsimp [m]
        rcases le_total u (l+(c : ℝ)) with H | H
        · rw [min_eq_left H,sub_self]
          positivity
        · rw [min_eq_right H]
          push_cast at hlen
          linarith
      rw [row_add c z y hm hmu]
      calc
        _ ≤ ‖shiftedReciprocalRow c z y l m‖ + ‖shiftedReciprocalRow c z y m u‖ :=
          norm_add_le _ _
        _ ≤ W+(k : ℝ)*W := add_le_add (hr c z y l m hc hm (by linarith)) (ih m hmu hrest)
        _ = _ := by push_cast; ring
  let k := ⌈(u-l)/(c : ℝ)⌉₊
  have hlen : u-l ≤ (k : ℝ)*c := (div_le_iff₀ hc').mp (Nat.le_ceil _)
  apply (blocks k l u hlu hlen).trans
  apply mul_le_mul_of_nonneg_right _ hW
  have hk := Nat.ceil_lt_add_one (div_nonneg (sub_nonneg.mpr hlu) hc'.le)
  dsimp [k]
  linarith
theorem row_eq_nat_prefix (c z : ℕ) (y : ℤ) (J : ℕ) :
    shiftedReciprocalRow c z y 0 (J : ℝ) =
      ∑ i ∈ range J, phase c z y ((i : ℤ)+1) := by
  rw [row_eq_sum,Int.floor_zero,Int.floor_natCast]
  symm
  refine sum_bij (fun i _ => (i : ℤ)+1) ?_ ?_ ?_ ?_
  · intro i hi
    simp only [mem_range] at hi
    simp only [mem_Ioc]
    omega
  · intro i hi j hj h
    omega
  · intro v hv
    simp only [mem_Ioc] at hv
    refine ⟨(v-1).toNat,mem_range.mpr (by omega),by omega⟩
  · intro i hi
    rfl
end TwinH2.MaynardW4
end
end
section
noncomputable section
open Finset
open scoped BigOperators Classical ComplexConjugate
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open TwinH2.ReciprocalWeil
namespace TwinH2.MaynardW4
theorem phase_norm_le (c z : ℕ) (y b : ℤ) : ‖phase c z y b‖ ≤ 1 := by
  by_cases hc : c=0
  · simp [phase,hc]
  have : NeZero c := ⟨hc⟩
  by_cases hz : c.Coprime z
  · by_cases hb : IsUnit (b : ZMod c)
    · simp only [phase,dif_neg hc,if_pos hz,reciprocalPhase,if_pos hb,stdAddChar_norm,le_refl]
    · simp only [phase,dif_neg hc,if_pos hz,reciprocalPhase,if_neg hb,norm_zero,zero_le_one]
  · simp only [phase,dif_neg hc,if_neg hz,norm_zero,zero_le_one]
theorem phase_eq_inverse (c z : ℕ) [NeZero c] (y b : ℤ)
    (hz : c.Coprime z) (hb : IsUnit (b : ZMod c)) :
    phase c z y b = ZMod.stdAddChar ((y : ZMod c)*((b : ZMod c)*z)⁻¹) := by
  have hi : ((b : ZMod c)*z)⁻¹=(c.gcdB z : ZMod c)*(b : ZMod c)⁻¹ := by
    apply ZMod.inv_eq_of_mul_eq_one
    calc
      _ = ((z : ZMod c)*(c.gcdB z : ZMod c))*((b : ZMod c)*(b : ZMod c)⁻¹) := by ring
      _ = _ := by rw [bezout_residue_inverse c z hz,ZMod.mul_inv_of_unit _ hb,one_mul]
  simp only [phase,dif_neg (NeZero.ne c),if_pos hz,reciprocalPhase,if_pos hb,hi,Int.cast_mul,mul_assoc]
private theorem char_mul_conj {c : ℕ} [NeZero c] (x y : ZMod c) :
    ZMod.stdAddChar x*conj (ZMod.stdAddChar y)=ZMod.stdAddChar (x-y) := by
  have h : ZMod.stdAddChar y*conj (ZMod.stdAddChar y)=1 := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,stdAddChar_norm]
    norm_num
  calc
    _ = (ZMod.stdAddChar (x-y)*ZMod.stdAddChar y)*conj (ZMod.stdAddChar y) := by
      rw [← AddChar.map_add_eq_mul,sub_add_cancel]
    _ = _ := by rw [mul_assoc,h,mul_one]
theorem phase_mul_conj (c s t : ℕ) (b d h k : ℤ) :
    phase c s (d*h) b*conj (phase c t (d*k) b) =
      phase c (s*t) (d*(h*t-k*s)) b := by
  by_cases hc : c=0
  · simp [phase,hc]
  have : NeZero c := ⟨hc⟩
  by_cases hs : c.Coprime s
  · by_cases ht : c.Coprime t
    · have hst := hs.mul_right ht
      by_cases hb : IsUnit (b : ZMod c)
      · have hprod := bezout_residue_inverse c (s*t) hst
        push_cast at hprod
        have factor (x v r w : ZMod c) (hx : x*v=1) (hr : x*r*w=1) : v=r*w := by
          calc
            v = v*((x*r)*w) := by rw [hr,mul_one]
            _ = (x*v)*(r*w) := by ring
            _ = _ := by rw [hx,one_mul]
        have hsi := factor _ _ _ _ (bezout_residue_inverse c s hs) hprod
        have hti := factor _ _ _ _ (bezout_residue_inverse c t ht) (by simpa only [mul_comm (s : ZMod c) t] using hprod)
        simp only [phase,dif_neg hc,if_pos hs,if_pos ht,if_pos hst,reciprocalPhase,if_pos hb,
          char_mul_conj,Int.cast_mul,Int.cast_sub,Int.cast_natCast,hsi,hti]
        congr 1
        ring
      · simp [phase,reciprocalPhase,hc,hb]
    · have hx : ¬ c.Coprime (s*t) := fun hh => ht (Nat.coprime_mul_iff_right.mp hh).2
      simp [phase,hc,ht,hx]
  · have hx : ¬ c.Coprime (s*t) := fun hh => hs (Nat.coprime_mul_iff_right.mp hh).1
    simp [phase,hc,hs,hx]
end TwinH2.MaynardW4
end
end
section
noncomputable section
open Finset Real
open scoped BigOperators Classical ComplexConjugate
namespace TwinH2.BFISection8
abbrev Short := ℕ × ℕ
abbrev Index := ℕ × (Short × Short)
def carrier (K H J : ℕ) : Finset Index :=
  Icc 1 K ×ˢ ((Icc 1 H ×ˢ Icc 1 J) ×ˢ (Icc 1 H ×ˢ Icc 1 J))
def indexZ (i : Index) : ℕ := i.2.1.2*i.2.2.2
def indexY (a : ℤ) (i : Index) : ℤ :=
  a*(i.1 : ℤ)*((i.2.1.1 : ℤ)*i.2.2.2-(i.2.2.1 : ℤ)*i.2.1.2)
def coefficient (α : ℕ → ℕ → ℂ) (i : Index) : ℂ :=
  α i.2.1.1 i.2.1.2 * conj (α i.2.2.1 i.2.2.2)
def atom (a : ℤ) (c d k : ℕ) (x : Short) : ℂ :=
  TwinH2.MaynardW4.phase c x.2 (a*(k : ℤ)*x.1) d
def energy (a : ℤ) (C D K H J : ℕ) (α : ℕ → ℕ → ℂ) : ℝ :=
  ∑ c ∈ Icc 1 C, ∑ d ∈ Icc 1 D, ∑ k ∈ Icc 1 K,
    ‖∑ x ∈ Icc 1 H ×ˢ Icc 1 J, α x.1 x.2 * atom a c d k x‖^2
def rect (C D z : ℕ) (y : ℤ) : ℂ :=
  ∑ c ∈ Icc 1 C, ∑ d ∈ Icc 1 D, TwinH2.MaynardW4.phase c z y d
theorem carrier_spec {K H J : ℕ} {i : Index} (hi : i ∈ carrier K H J) :
    1 ≤ i.1 ∧ i.1 ≤ K ∧ (1 ≤ i.2.1.1 ∧ i.2.1.1 ≤ H) ∧
    (1 ≤ i.2.1.2 ∧ i.2.1.2 ≤ J) ∧ (1 ≤ i.2.2.1 ∧ i.2.2.1 ≤ H) ∧
    (1 ≤ i.2.2.2 ∧ i.2.2.2 ≤ J) := by
  simp only [carrier,mem_product,mem_Icc] at hi
  exact ⟨hi.1.1,hi.1.2,hi.2.1.1,hi.2.1.2,hi.2.2.1,hi.2.2.2⟩
theorem index_bounds {K H J : ℕ} (a : ℤ) {i : Index} (hi : i ∈ carrier K H J) :
    0 < indexZ i ∧ indexZ i ≤ J^2 ∧ (indexY a i).natAbs ≤ a.natAbs*K*(2*H*J) := by
  obtain ⟨hk,hk',hh,hj,hh',hj'⟩ := carrier_spec hi
  constructor
  · exact Nat.mul_pos hj.1 hj'.1
  refine ⟨(Nat.mul_le_mul hj.2 hj'.2).trans_eq (sq J).symm,?_⟩
  simp only [indexY,Int.natAbs_mul,Int.natAbs_natCast]
  apply Nat.mul_le_mul (Nat.mul_le_mul_left _ hk')
  calc
    _ ≤ i.2.1.1*i.2.2.2+i.2.2.1*i.2.1.2 := by
      simpa only [sub_eq_add_neg,Int.natAbs_neg,Int.natAbs_mul,Int.natAbs_natCast] using
        Int.natAbs_add_le ((i.2.1.1 : ℤ)*i.2.2.2) (-((i.2.2.1 : ℤ)*i.2.1.2))
    _ ≤ H*J+H*J := Nat.add_le_add (Nat.mul_le_mul hh.2 hj'.2) (Nat.mul_le_mul hh'.2 hj.2)
    _ = _ := by ring
end TwinH2.BFISection8
end
end
section
noncomputable section
open Finset Real
open scoped BigOperators Classical
namespace TwinH2.BFISection8
theorem harmonic_prefix (D : ℕ) :
    ∑ d ∈ Icc 1 D, (d : ℝ)⁻¹ ≤ 1+Real.log D := by
  have h := harmonic_le_one_add_log D
  rw [harmonic_eq_sum_Icc,Rat.cast_sum] at h
  simpa only [Rat.cast_inv,Rat.cast_natCast] using h
theorem d_axis_means (D t : ℕ) (hD : 0 < D) (ht : t ≠ 0) :
    (∑ d ∈ Icc 1 D, √(d.gcd t : ℝ)*√(d : ℝ)) ≤ D*√(D : ℝ)*t.divisors.card ∧
    (∑ d ∈ Icc 1 D, √(d.gcd t : ℝ)/√(d : ℝ)) ≤
      √(D : ℝ)*t.divisors.card*(1+Real.log D) := by
  let τ : ℝ := t.divisors.card
  let L := 1+Real.log D
  have hτ : 1 ≤ τ := by
    dsimp [τ]
    exact_mod_cast card_pos.mpr ⟨1,Nat.mem_divisors.mpr ⟨one_dvd _,ht⟩⟩
  have hL : 1 ≤ L := by
    dsimp [L]; linarith [Real.log_nonneg (show (1 : ℝ) ≤ D by exact_mod_cast hD)]
  have hmean : (∑ d ∈ Icc 1 D, (d.gcd t : ℝ)) ≤ D*τ := by
    simpa only [show Icc 1 D = Ioc 0 D by ext u; simp only [mem_Icc,mem_Ioc]; omega]
      using TwinH2.ReciprocalWeil.gcd_mean_Ioc ht D
  constructor
  · calc
      _ ≤ ∑ d ∈ Icc 1 D, (d.gcd t : ℝ)*√(D : ℝ) := by
        apply sum_le_sum
        intro d hd
        exact mul_le_mul (TwinH2.ReciprocalWeil.sqrt_nat_le_self _)
          (Real.sqrt_le_sqrt (by exact_mod_cast (mem_Icc.mp hd).2))
          (Real.sqrt_nonneg _) (Nat.cast_nonneg _)
      _ = (∑ d ∈ Icc 1 D, (d.gcd t : ℝ))*√(D : ℝ) := (sum_mul _ _ _).symm
      _ ≤ _ := (mul_le_mul_of_nonneg_right hmean (Real.sqrt_nonneg _)).trans_eq (by dsimp [τ]; ring)
  · have hcs := sum_mul_sq_le_sq_mul_sq (Icc 1 D) (fun d => √(d.gcd t : ℝ))
        (fun d => (√(d : ℝ))⁻¹)
    simp only [Real.sq_sqrt (Nat.cast_nonneg _),inv_pow,← div_eq_mul_inv] at hcs
    apply le_of_sq_le_sq _ (by positivity)
    apply hcs.trans
    apply (mul_le_mul hmean (harmonic_prefix D) (sum_nonneg (fun _ _ => by positivity))
      (show 0 ≤ (D : ℝ)*τ by dsimp [τ]; positivity)).trans
    have hp := one_le_mul_of_one_le_of_one_le hτ hL
    have hmul := mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by positivity : 0 ≤ τ*L) hp)
      (Nat.cast_nonneg D : 0 ≤ (D : ℝ))
    calc
      _ = (D : ℝ)*(τ*L) := by dsimp [L]; ring
      _ ≤ (D : ℝ)*((τ*L)*(τ*L)) := hmul
      _ = _ := by rw [mul_pow,mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)]; dsimp [τ,L]; ring
end TwinH2.BFISection8
end
end
section
noncomputable section
open Finset Real
open scoped BigOperators Classical
open TwinH2.MaynardW4 TwinH2.ReciprocalWeil
namespace TwinH2.BFISection8
theorem prefix_phase (m C : ℕ) (y : ℤ) :
    (∑ c ∈ Icc 1 C, phase m 1 y c) = shiftedReciprocalRow m 1 y 0 C := by
  rw [row_eq_nat_prefix]
  symm
  refine sum_bij (fun i _ => i+1) ?_ ?_ ?_ ?_
  · intro i hi
    exact mem_Icc.mpr ⟨Nat.succ_pos _,mem_range.mp hi⟩
  · intro i hi j hj h
    omega
  · intro c hc
    have h := mem_Icc.mp hc
    exact ⟨c-1,mem_range.mpr (by omega),by omega⟩
  · intro i hi
    simp only [Nat.cast_add,Nat.cast_one]
private theorem split_length (C d z : ℝ) (hd : 0 < d) (hz : 0 < z) :
    (1+C/(d*z))*√(d*z)=√d*√z+(C/√z)/√d := by
  rw [Real.sqrt_mul hd.le,add_mul,one_mul]
  congr 1
  have hd' := (Real.sqrt_pos.mpr hd).ne'
  have hz' := (Real.sqrt_pos.mpr hz).ne'
  conv_lhs => arg 1; rw [← Real.sq_sqrt hd.le,← Real.sq_sqrt hz.le]
  field_simp
theorem completed_rows {ε : ℝ} (hε : 0 < ε) :
    ∃ A : ℝ, 0 < A ∧ ∀ (C D z : ℕ) (y : ℤ), 0 < D → 0 < z → y ≠ 0 →
      ‖∑ d ∈ Icc 1 D, ∑ c ∈ Icc 1 C, phase (d*z) 1 (-y) c‖ ≤
        A*((D : ℝ)*z)^ε*√(z.gcd y.natAbs : ℝ)*y.natAbs.divisors.card*(1+Real.log D)*
        (((D : ℝ)*√(D : ℝ))*√(z : ℝ) + ((C : ℝ)*√(D : ℝ))/√(z : ℝ)) := by
  obtain ⟨A,hA,hrow⟩ := long_row_norm hε
  refine ⟨A,hA,fun C D z y hD hz hy => ?_⟩
  let t := y.natAbs
  let G := A*((D : ℝ)*z)^ε * √(z.gcd t : ℝ)
  let L := 1+Real.log D
  let τ : ℝ := t.divisors.card
  have ht : t ≠ 0 := Int.natAbs_ne_zero.mpr hy
  have hG : 0 ≤ G := by dsimp [G]; positivity
  have hL : 1 ≤ L := by dsimp [L]; linarith [Real.log_nonneg (show (1 : ℝ) ≤ D by exact_mod_cast hD)]
  have hzR : 0 < (z : ℝ) := by exact_mod_cast hz
  have he (d : ℕ) (hd : d ∈ Icc 1 D) :
      ‖∑ c ∈ Icc 1 C, phase (d*z) 1 (-y) c‖ ≤
        G*(√(z : ℝ)*(√(d.gcd t : ℝ)*√(d : ℝ)) +
          ((C : ℝ)/√(z : ℝ))*(√(d.gcd t : ℝ)/√(d : ℝ))) := by
    have hd0 := (mem_Icc.mp hd).1
    have hdR : 0 < (d : ℝ) := by exact_mod_cast hd0
    have hm : 0 < d*z := Nat.mul_pos hd0 hz
    have hbig : 0 < (d : ℝ)*z := mul_pos hdR hzR
    have hdz : 0 < (d.gcd t)*(z.gcd t) := Nat.mul_pos (Nat.gcd_pos_of_pos_left t hd0)
      (Nat.gcd_pos_of_pos_left t hz)
    have hg : √((d*z).gcd t : ℝ) ≤ √(d.gcd t : ℝ)*√(z.gcd t : ℝ) := by
      rw [← Real.sqrt_mul (Nat.cast_nonneg _)]
      apply Real.sqrt_le_sqrt
      exact_mod_cast Nat.le_of_dvd hdz (Nat.gcd_mul_left_dvd_mul_gcd t d z)
    have hp : ((d : ℝ)*z)^ε ≤ ((D : ℝ)*z)^ε :=
      Real.rpow_le_rpow hbig.le (mul_le_mul_of_nonneg_right (by exact_mod_cast (mem_Icc.mp hd).2)
        (Nat.cast_nonneg _)) hε.le
    rw [prefix_phase]
    apply (hrow (d*z) 1 (-y) 0 C hm (Nat.cast_nonneg _)).trans
    simp only [sub_zero,Int.natAbs_neg,Nat.cast_mul]
    rw [Real.rpow_add hbig,← Real.sqrt_eq_rpow]
    calc
      _ ≤ (1+(C : ℝ)/((d : ℝ)*z))*(A*(√(d.gcd t : ℝ)*√(z.gcd t : ℝ))*
          (√((d : ℝ)*z)*(((D : ℝ)*z)^ε))) := by gcongr
      _ = (A*(((D : ℝ)*z)^ε)*√(z.gcd t : ℝ))*√(d.gcd t : ℝ)*
          ((1+(C : ℝ)/((d : ℝ)*z))*√((d : ℝ)*z)) := by ring
      _ = _ := by rw [split_length _ _ _ hdR hzR]; dsimp [G]; ring
  obtain ⟨hpos,hneg⟩ := d_axis_means D t hD ht
  have hscale : (D : ℝ)*√(D : ℝ)*τ ≤ D*√(D : ℝ)*τ*L :=
    le_mul_of_one_le_right (by dsimp [τ]; positivity) hL
  apply (norm_sum_le _ _).trans ((sum_le_sum he).trans _)
  simp only [← mul_sum,sum_add_distrib]
  apply (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left (hpos.trans hscale) (Real.sqrt_nonneg _))
    (mul_le_mul_of_nonneg_left hneg (by positivity))) hG).trans_eq
  dsimp [G,τ,L,t]
  ring
end TwinH2.BFISection8
end
end
section
open Filter Finset
open scoped BigOperators
open BombieriVinogradov.PrimeCountingConversion
namespace TwinH2.PrimeConditions
noncomputable def endpointPrimes (x : ℝ) : Finset ℕ :=
  (Icc 1 ⌊x⌋₊).filter Nat.Prime
noncomputable def shortPrimeInterval (u v : ℝ) : Finset ℕ :=
  endpointPrimes v \ endpointPrimes u
theorem mem_endpointPrimes {x : ℝ} (hx : 0 ≤ x) (p : ℕ) :
    p ∈ endpointPrimes x ↔ p.Prime ∧ (p : ℝ) ≤ x := by
  constructor
  · intro hp
    obtain ⟨hI, hP⟩ := mem_filter.mp hp
    exact ⟨hP, (Nat.cast_le.mpr (mem_Icc.mp hI).2).trans (Nat.floor_le hx)⟩
  · rintro ⟨hP, hpx⟩
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hP.one_le, Nat.le_floor hpx⟩, hP⟩
theorem mem_shortPrimeInterval {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (p : ℕ) :
    p ∈ shortPrimeInterval u v ↔ p.Prime ∧ u < (p : ℝ) ∧ (p : ℝ) ≤ v := by
  constructor
  · intro hp
    obtain ⟨hpv, hpu⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨hP, hv⟩ := (mem_endpointPrimes (hu.trans huv) p).mp hpv
    refine ⟨hP, ?_, hv⟩
    exact lt_of_not_ge (fun h => hpu ((mem_endpointPrimes hu p).mpr ⟨hP, h⟩))
  · rintro ⟨hP, hpu, hpv⟩
    apply Finset.mem_sdiff.mpr
    refine ⟨(mem_endpointPrimes (hu.trans huv) p).mpr ⟨hP, hpv⟩, ?_⟩
    intro h
    exact (not_le_of_gt hpu) ((mem_endpointPrimes hu p).mp h).2
end TwinH2.PrimeConditions
end
section
namespace BombieriVinogradov.RealAnalysis
theorem sum_one_div_Icc_le_one_add_log (Q : Nat) :
    Finset.sum (Finset.Icc 1 Q) (fun n : Nat => 1 / (n : Real)) <=
      1 + Real.log (Q : Real) := by
  calc
    Finset.sum (Finset.Icc 1 Q) (fun n : Nat => 1 / (n : Real)) = (harmonic Q : Real) := by
      rw [harmonic_eq_sum_Icc, Rat.cast_sum]
      simp only [Rat.cast_inv, Rat.cast_natCast, one_div]
    _ <= 1 + Real.log (Q : Real) := harmonic_le_one_add_log Q
end BombieriVinogradov.RealAnalysis
end
section
open Filter Finset Real
open scoped BigOperators
namespace TwinH2
noncomputable def boxPrimes (u : ℝ) : Finset ℕ :=
  (Icc 1 ⌊2*u⌋₊).filter (fun p => u < (p:ℝ) ∧ p.Prime)
noncomputable def boxModuli (Q : ℝ) : Finset ℕ :=
  (Icc 1 ⌊Q⌋₊).filter (fun d => d.Coprime 2)
end TwinH2
end
section
open Filter Finset
open scoped BigOperators
namespace TwinH2.PrimeConditions
theorem boxPrimes_eq_shortPrimeInterval {T : ℝ} (hT : 0 ≤ T) :
    TwinH2.boxPrimes T = shortPrimeInterval T (2*T) := by
  classical
  ext p
  rw [mem_shortPrimeInterval hT (by linarith)]
  simp only [TwinH2.boxPrimes, mem_filter, mem_Icc, Nat.le_floor_iff (by positivity : 0 ≤ 2*T)]
  constructor
  · rintro ⟨⟨_,hp2⟩,hp1,hp⟩
    exact ⟨hp,hp1,hp2⟩
  · rintro ⟨hp,hp1,hp2⟩
    exact ⟨⟨hp.one_le,hp2⟩,hp1,hp⟩
end TwinH2.PrimeConditions
end
section
open Filter Finset
open scoped BigOperators
namespace TwinH2.PrimeConditions
theorem mem_boxPrimes_data {T : ℝ} (hT : 0 ≤ T) {p : ℕ}
    (hp : p ∈ TwinH2.boxPrimes T) :
    p.Prime ∧ T < (p:ℝ) ∧ (p:ℝ) ≤ 2*T := by
  rw [boxPrimes_eq_shortPrimeInterval hT] at hp
  exact (mem_shortPrimeInterval hT (by linarith) p).mp hp
end TwinH2.PrimeConditions
end
section
open Finset Filter Real
open scoped BigOperators
namespace TwinH2.Dispersion
noncomputable section
def h2BoxAngles (a b c : ℝ) : Prop :=
  9/100 ≤ a ∧ a ≤ 21/100 ∧ 39/100 ≤ b ∧ 39/100 ≤ c ∧ a+b+c = 1
end
end TwinH2.Dispersion
end
section
open TwinH2.PrimeConditions
namespace TwinH2.Dispersion
theorem coprime_of_product_congruent_two {q m n : ℕ}
    (hq : q.Coprime 2) (h : Nat.ModEq q (m*n) 2) :
    m.Coprime q ∧ n.Coprime q := by
  have hp : (m*n).Coprime q := by
    change Nat.gcd (m*n) q = 1
    rw [h.gcd_eq]
    exact hq.symm
  exact Nat.coprime_mul_iff_left.mp hp
theorem common_small_modulus_congruence {q r1 r2 m n1 n2 : ℕ}
    (hq : q.Coprime 2)
    (h1 : Nat.ModEq (q*r1) (m*n1) 2)
    (h2 : Nat.ModEq (q*r2) (m*n2) 2) :
    m.Coprime q ∧ Nat.ModEq q n1 n2 := by
  have h1q : Nat.ModEq q (m*n1) 2 :=
    Nat.ModEq.of_dvd (dvd_mul_right q r1) h1
  have h2q : Nat.ModEq q (m*n2) 2 :=
    Nat.ModEq.of_dvd (dvd_mul_right q r2) h2
  have hm := (coprime_of_product_congruent_two hq h1q).1
  exact ⟨hm,Nat.ModEq.cancel_left_of_coprime hm.symm (h1q.trans h2q.symm)⟩
end TwinH2.Dispersion
end
section
noncomputable section
open Finset
open scoped BigOperators Classical
open TwinH2.PrimeConditions TwinH2.Dispersion
namespace TwinH2.Linnik
theorem product_modEq_iff_of_coprime {q n : ℕ} (hn : n.Coprime q)
    {a b m : ℤ} (hb : Int.ModEq q (b * n) a) :
    Int.ModEq q (m * n) a ↔ Int.ModEq q m b := by
  obtain ⟨v, hv⟩ := Int.mod_coprime hn
  constructor
  · intro h
    have hm' : Int.ModEq q (m * n * v) m := by
      simpa only [mul_assoc, mul_one] using hv.mul_left m
    have hb' : Int.ModEq q (b * n * v) b := by
      simpa only [mul_assoc, mul_one] using hv.mul_left b
    exact hm'.symm.trans (((h.trans hb.symm).mul_right v).trans hb')
  · intro h
    exact (h.mul_right n).trans hb
theorem exists_product_crt_residue {q r n₁ n₂ : ℕ}
    (h₁ : n₁.Coprime q) (h₂ : n₂.Coprime r)
    (hc : Nat.ModEq (q.gcd r) n₁ n₂) (a : ℤ) :
    ∃ b : ℤ, Int.ModEq q (b * n₁) a ∧ Int.ModEq r (b * n₂) a ∧
      ∀ m : ℤ, (Int.ModEq q (m * n₁) a ∧ Int.ModEq r (m * n₂) a) ↔
        Int.ModEq (q.lcm r) m b := by
  let t := Nat.chineseRemainder' hc
  have htq : t.val.Coprime q := by
    change t.val.gcd q = 1
    rw [t.property.1.gcd_eq, h₁.gcd_eq_one]
  have htr : t.val.Coprime r := by
    change t.val.gcd r = 1
    rw [t.property.2.gcd_eq, h₂.gcd_eq_one]
  obtain ⟨v, hv⟩ := Int.mod_coprime
    ((htq.mul_right htr).of_dvd_right (Nat.lcm_dvd_mul q r))
  let b : ℤ := a * v
  have hb : Int.ModEq (q.lcm r) (b * t.val) a := by
    simpa only [b, mul_assoc, mul_comm, mul_left_comm, mul_one, one_mul]
      using hv.mul_left a
  have hbq : Int.ModEq q (b * n₁) a :=
    ((Int.natCast_modEq_iff.mpr t.property.1).symm.mul_left b).trans
      (hb.of_dvd (by exact_mod_cast Nat.dvd_lcm_left q r))
  have hbr : Int.ModEq r (b * n₂) a :=
    ((Int.natCast_modEq_iff.mpr t.property.2).symm.mul_left b).trans
      (hb.of_dvd (by exact_mod_cast Nat.dvd_lcm_right q r))
  refine ⟨b, hbq, hbr, fun m ↦ ?_⟩
  rw [product_modEq_iff_of_coprime h₁ hbq, product_modEq_iff_of_coprime h₂ hbr]
  simpa only [Int.lcm, Int.natAbs_natCast] using
    (Int.modEq_and_modEq_iff_modEq_lcm (a := m) (b := b) (m := q) (n := r))
def crtCompatible (d1 d2 n1 n2 : ℕ) : Prop :=
  n1.Coprime d1 ∧ n2.Coprime d2 ∧ Nat.ModEq (d1.gcd d2) n1 n2
def productCRTResidue (d1 d2 n1 n2 : ℕ) : ℤ :=
  if h : crtCompatible d1 d2 n1 n2 then
    Classical.choose (exists_product_crt_residue h.1 h.2.1 h.2.2 (2 : ℤ))
  else 0
theorem productCRTResidue_spec {d1 d2 n1 n2 : ℕ}
    (hc : crtCompatible d1 d2 n1 n2) :
    ∀ m : ℤ, (Int.ModEq d1 (m*n1) 2 ∧ Int.ModEq d2 (m*n2) 2) ↔
      Int.ModEq (d1.lcm d2) m (productCRTResidue d1 d2 n1 n2) := by
  simpa only [productCRTResidue, dif_pos hc] using
    (Classical.choose_spec
      (exists_product_crt_residue hc.1 hc.2.1 hc.2.2 (2 : ℤ))).2.2
theorem nat_product_modEq_iff (d m n : ℕ) :
    Nat.ModEq d (m*n) 2 ↔ Int.ModEq d ((m:ℤ)*n) 2 := by
  constructor
  · intro h
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using Int.natCast_modEq_iff.mpr h
  · intro h
    apply Int.natCast_modEq_iff.mp
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using h
theorem product_residues_compatible {d1 d2 m n1 n2 : ℕ}
    (hd1 : d1.Coprime 2) (hd2 : d2.Coprime 2)
    (h1 : Nat.ModEq d1 (m*n1) 2) (h2 : Nat.ModEq d2 (m*n2) 2) :
    crtCompatible d1 d2 n1 n2 := by
  obtain ⟨hm1,hn1⟩ := coprime_of_product_congruent_two hd1 h1
  obtain ⟨_,hn2⟩ := coprime_of_product_congruent_two hd2 h2
  have hm := hm1.of_dvd_right (Nat.gcd_dvd_left d1 d2)
  have hg1 := h1.of_dvd (Nat.gcd_dvd_left d1 d2)
  have hg2 := h2.of_dvd (Nat.gcd_dvd_right d1 d2)
  exact ⟨hn1,hn2,Nat.ModEq.cancel_left_of_coprime hm.symm (hg1.trans hg2.symm)⟩
end TwinH2.Linnik
end
end
section
open Real Filter Finset
open scoped Topology BigOperators
namespace TwinH2
theorem boxPrimes_card_le_twice {u : ℝ} (hu : 0 ≤ u) :
    ((boxPrimes u).card : ℝ) ≤ 2*u := by
  calc
    _ ≤ ((Finset.Icc 1 ⌊2*u⌋₊).card : ℝ) := by
      exact_mod_cast (Finset.card_filter_le (Finset.Icc 1 ⌊2*u⌋₊) _)
    _ = (⌊2*u⌋₊ : ℝ) := by simp [Nat.card_Icc]
    _ ≤ _ := Nat.floor_le (by positivity)
end TwinH2
end
section
noncomputable section
open Set
open scoped ContDiff SchwartzMap FourierTransform
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
def dyadicBump : ContDiffBump (3 / 2 : ℝ) where
  rIn := 1 / 2
  rOut := 1
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num
def dyadicCutoff (x : ℝ) : ℝ := dyadicBump x
theorem dyadicCutoff_contDiff : ContDiff ℝ ∞ dyadicCutoff :=
  dyadicBump.contDiff
theorem dyadicCutoff_nonneg (x : ℝ) : 0 ≤ dyadicCutoff x :=
  dyadicBump.nonneg
theorem dyadicCutoff_le_one (x : ℝ) : dyadicCutoff x ≤ 1 :=
  dyadicBump.le_one
theorem dyadicCutoff_tsupport_subset :
    tsupport dyadicCutoff ⊆ Icc (1 / 2 : ℝ) 3 := by
  change tsupport (dyadicBump : ℝ → ℝ) ⊆ _
  rw [dyadicBump.tsupport_eq]
  intro x hx
  change |x - 3 / 2| ≤ 1 at hx
  obtain ⟨h₁, h₂⟩ := abs_le.mp hx
  constructor <;> linarith
theorem dyadicCutoff_hasCompactSupport : HasCompactSupport dyadicCutoff :=
  dyadicBump.hasCompactSupport
def scaledDyadicCutoff (M x : ℝ) : ℝ := dyadicCutoff (x / M)
theorem scaledDyadicCutoff_contDiff (M : ℝ) :
    ContDiff ℝ ∞ (scaledDyadicCutoff M) :=
  dyadicCutoff_contDiff.comp (contDiff_id.div_const M)
theorem scaledDyadicCutoff_nonneg (M x : ℝ) : 0 ≤ scaledDyadicCutoff M x :=
  dyadicCutoff_nonneg _
theorem scaledDyadicCutoff_le_one (M x : ℝ) : scaledDyadicCutoff M x ≤ 1 :=
  dyadicCutoff_le_one _
theorem scaledDyadicCutoff_tsupport_subset {M : ℝ} (hM : 0 < M) :
    tsupport (scaledDyadicCutoff M) ⊆ Icc (M / 2) (3 * M) := by
  apply closure_minimal _ isClosed_Icc
  intro x hx
  have hx' : x / M ∈ tsupport dyadicCutoff :=
    subset_closure (show x / M ∈ Function.support dyadicCutoff from hx)
  obtain ⟨h₁, h₂⟩ := dyadicCutoff_tsupport_subset hx'
  constructor
  · have := (le_div_iff₀ hM).mp h₁
    linarith
  · exact (div_le_iff₀ hM).mp h₂
theorem scaledDyadicCutoff_hasCompactSupport {M : ℝ} (hM : 0 < M) :
    HasCompactSupport (scaledDyadicCutoff M) :=
  isCompact_Icc.of_isClosed_subset isClosed_closure
    (scaledDyadicCutoff_tsupport_subset hM)
def dyadicCutoffSchwartz : 𝓢(ℝ, ℂ) :=
  (dyadicCutoff_hasCompactSupport.comp_left
    (g := Complex.ofRealCLM) (map_zero _)).toSchwartzMap
      (by exact Complex.ofRealCLM.contDiff.comp dyadicCutoff_contDiff)
def scaledDyadicCutoffSchwartz (M : ℝ) (hM : 0 < M) : 𝓢(ℝ, ℂ) :=
  ((scaledDyadicCutoff_hasCompactSupport hM).comp_left
    (g := Complex.ofRealCLM) (map_zero _)).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp (scaledDyadicCutoff_contDiff M))
private theorem dyadicCutoffSchwartz_apply (x : ℝ) :
    dyadicCutoffSchwartz x = (dyadicCutoff x : ℂ) := rfl
private theorem scaledDyadicCutoffSchwartz_apply (M : ℝ) (hM : 0 < M) (x : ℝ) :
    scaledDyadicCutoffSchwartz M hM x = (scaledDyadicCutoff M x : ℂ) := rfl
theorem scaledDyadicCutoff_fourier {M : ℝ} (hM : 0 < M) (w : ℝ) :
    𝓕 (fun x ↦ (scaledDyadicCutoff M x : ℂ)) w =
      M • (𝓕 dyadicCutoffSchwartz) (M * w) := by
  rw [SchwartzMap.fourier_coe, Real.fourier_real_eq, Real.fourier_real_eq]
  have hphase (x : ℝ) : x / M * (M * w) = x * w := by
    field_simp
  calc
    _ = ∫ x : ℝ, Real.fourierChar (-(x / M * (M * w))) •
        dyadicCutoffSchwartz (x / M) := by
      simp only [hphase, dyadicCutoffSchwartz_apply, scaledDyadicCutoff]
    _ = |M| • ∫ x : ℝ, Real.fourierChar (-(x * (M * w))) •
        dyadicCutoffSchwartz x :=
      MeasureTheory.Measure.integral_comp_div
        (fun x : ℝ ↦ Real.fourierChar (-(x * (M * w))) • dyadicCutoffSchwartz x) M
    _ = _ := by rw [abs_of_pos hM]
theorem schwartz_norm_le_rapidDecay (f : 𝓢(ℝ, ℂ)) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, ‖f x‖ ≤ C / (1 + |x|) ^ k := by
  let B : ℝ := 2 ^ k *
    (Finset.Iic (k, 0)).sup (fun m ↦ SchwartzMap.seminorm ℝ m.1 m.2) f
  have hB : 0 ≤ B := by dsimp [B]; positivity
  refine ⟨B + 1, by linarith, fun x ↦ ?_⟩
  apply (le_div_iff₀ (by positivity)).mpr
  have h := SchwartzMap.one_add_le_sup_seminorm_apply
    (𝕜 := ℝ) (m := (k, 0)) le_rfl le_rfl f x
  simp only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h
  change (1 + |x|) ^ k * ‖f x‖ ≤ B at h
  nlinarith
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
end
section
noncomputable section
open scoped SchwartzMap FourierTransform
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
theorem scaledDyadicCutoff_poisson_rescaled {M D : ℝ} (hM : 0 < M) (hD : 0 < D)
    (b : ℝ) :
    (∑' z : ℤ, (scaledDyadicCutoff M (b + D * z) : ℂ)) =
      ∑' h : ℤ, (M / D) • (𝓕 dyadicCutoffSchwartz) ((M / D) * h) *
        fourier h (b / D : UnitAddCircle) := by
  have hMD : 0 < M / D := div_pos hM hD
  have hscale (z : ℤ) :
      (b / D + (z : ℝ)) / (M / D) = (b + D * z) / M := by
    field_simp
  convert (scaledDyadicCutoffSchwartz (M / D) hMD).tsum_eq_tsum_fourier (b / D)
      using 1
  · apply tsum_congr
    intro z
    simp only [scaledDyadicCutoffSchwartz_apply, scaledDyadicCutoff, hscale]
  · apply tsum_congr
    intro h
    rw [SchwartzMap.fourier_coe]
    exact congrArg (fun v : ℂ ↦ v * fourier h (b / D : UnitAddCircle))
      (scaledDyadicCutoff_fourier hMD h).symm
theorem poisson_decay_step {t : ℝ} (ht : 0 < t) (n : ℕ) :
    t / (1 + t * (n + 1)) ^ 2 ≤
      1 / (1 + t * n) - 1 / (1 + t * (n + 1)) := by
  have hA : 0 < 1 + t * (n : ℝ) := by positivity
  have hB : 0 < 1 + t * ((n : ℝ) + 1) := by positivity
  calc
    _ ≤ t / ((1 + t * n) * (1 + t * (n + 1))) := by
      apply div_le_div_of_nonneg_left ht.le (mul_pos hA hB)
      nlinarith
    _ = _ := by field_simp; ring
theorem poisson_decay_sum_range_le {t : ℝ} (ht : 0 < t) (N : ℕ) :
    (∑ n ∈ Finset.range N, t / (1 + t * ((n : ℝ) + 1)) ^ 2) ≤ 1 := by
  calc
    _ ≤ ∑ n ∈ Finset.range N,
        (1 / (1 + t * (n : ℝ)) - 1 / (1 + t * ((n : ℝ) + 1))) :=
      Finset.sum_le_sum (fun n _ ↦ poisson_decay_step ht n)
    _ = 1 - 1 / (1 + t * (N : ℝ)) := by
      simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, mul_zero, add_zero, div_one]
        using Finset.sum_range_sub' (fun n : ℕ ↦ 1 / (1 + t * (n : ℝ))) N
    _ ≤ 1 := sub_le_self _ (by positivity)
theorem poisson_decay_summable_nat {t : ℝ} (ht : 0 < t) :
    Summable (fun n : ℕ ↦ t / (1 + t * ((n : ℝ) + 1)) ^ 2) :=
  summable_of_sum_range_le (fun _ ↦ by positivity) (poisson_decay_sum_range_le ht)
theorem poisson_decay_tsum_nat_le {t : ℝ} (ht : 0 < t) :
    (∑' n : ℕ, t / (1 + t * ((n : ℝ) + 1)) ^ 2) ≤ 1 :=
  Real.tsum_le_of_sum_range_le (fun _ ↦ by positivity) (poisson_decay_sum_range_le ht)
def poissonNonzeroDecay (t : ℝ) (h : ℤ) : ℝ :=
  if h = 0 then 0 else t / (1 + |t * h|) ^ 2
theorem poissonNonzeroDecay_summable_tsum_le {t : ℝ} (ht : 0 < t) :
    Summable (poissonNonzeroDecay t) ∧ (∑' h : ℤ, poissonNonzeroDecay t h) ≤ 2 := by
  let a : ℕ → ℝ := fun n ↦ t / (1 + t * ((n : ℝ) + 1)) ^ 2
  have ha : Summable a := poisson_decay_summable_nat ht
  have hbound : (∑' n : ℕ, a n) ≤ 1 := poisson_decay_tsum_nat_le ht
  have hnat (n : ℕ) : poissonNonzeroDecay t ((n : ℤ) + 1) = a n := by
    have hn : (n : ℤ) + 1 ≠ 0 := by omega
    simp [poissonNonzeroDecay, hn, abs_mul, abs_of_pos ht,
      abs_of_nonneg (by positivity : 0 ≤ (n : ℝ) + 1), a]
  have hneg (n : ℕ) : poissonNonzeroDecay t (-((n : ℤ) + 1)) = a n := by
    simpa only [poissonNonzeroDecay, neg_eq_zero, Int.cast_neg, mul_neg, abs_neg]
      using hnat n
  have hpos : Summable (fun n : ℕ ↦ poissonNonzeroDecay t (n : ℤ)) := by
    apply (summable_nat_add_iff 1).mp
    simpa only [Nat.cast_add, Nat.cast_one, hnat] using ha
  have hminus : Summable (fun n : ℕ ↦ poissonNonzeroDecay t (-((n : ℤ) + 1))) := by
    simpa only [hneg] using ha
  refine ⟨hpos.of_nat_of_neg_add_one hminus, ?_⟩
  rw [tsum_of_nat_of_neg_add_one hpos hminus, tsum_eq_zero_add']
  · simp only [Nat.cast_zero, show poissonNonzeroDecay t 0 = 0 from rfl,
      zero_add, Nat.cast_add, Nat.cast_one, hnat, hneg]
    linarith
  · simpa only [Nat.cast_add, Nat.cast_one, hnat] using ha
def dyadicCutoffPoissonRemainder (t x : ℝ) (h : ℤ) : ℂ :=
  if h = 0 then 0 else
    t • (𝓕 dyadicCutoffSchwartz) (t * h) * fourier h (x : UnitAddCircle)
theorem dyadicCutoffPoissonRemainder_uniform :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 < t → ∀ x : ℝ,
      Summable (fun h : ℤ ↦ ‖dyadicCutoffPoissonRemainder t x h‖) ∧
        ‖∑' h : ℤ, dyadicCutoffPoissonRemainder t x h‖ ≤ C := by
  obtain ⟨C, hC, hdecay⟩ :=
    schwartz_norm_le_rapidDecay (𝓕 dyadicCutoffSchwartz) 2
  refine ⟨2 * C, by positivity, fun t ht x ↦ ?_⟩
  obtain ⟨hmajor, hsum⟩ := poissonNonzeroDecay_summable_tsum_le ht
  have hpoint (h : ℤ) :
      ‖dyadicCutoffPoissonRemainder t x h‖ ≤ C * poissonNonzeroDecay t h := by
    by_cases hh : h = 0
    · simp [dyadicCutoffPoissonRemainder, poissonNonzeroDecay, hh]
    · simp only [dyadicCutoffPoissonRemainder, poissonNonzeroDecay, if_neg hh,
        norm_mul, norm_smul, Real.norm_eq_abs, abs_of_pos ht,
        fourier_apply, Circle.norm_coe, mul_one]
      calc
        _ ≤ t * (C / (1 + |t * h|) ^ 2) :=
          mul_le_mul_of_nonneg_left (hdecay (t * h)) ht.le
        _ = _ := by ring
  have hnorm : Summable (fun h : ℤ ↦ ‖dyadicCutoffPoissonRemainder t x h‖) :=
    (hmajor.mul_left C).of_nonneg_of_le (fun _ ↦ norm_nonneg _) hpoint
  refine ⟨hnorm, (norm_tsum_le_tsum_norm hnorm).trans ?_⟩
  calc
    _ ≤ ∑' h : ℤ, C * poissonNonzeroDecay t h :=
      hnorm.tsum_le_tsum hpoint (hmajor.mul_left C)
    _ = C * ∑' h : ℤ, poissonNonzeroDecay t h := tsum_mul_left
    _ ≤ C * 2 := mul_le_mul_of_nonneg_left hsum hC.le
    _ = 2 * C := by ring
theorem scaledDyadicCutoff_poisson_mainTerm {M D : ℝ} (hM : 0 < M) (hD : 0 < D)
    (b : ℝ) :
    (∑' z : ℤ, (scaledDyadicCutoff M (b + D * z) : ℂ)) -
        (M / D) • (𝓕 dyadicCutoffSchwartz) 0 =
      ∑' h : ℤ, dyadicCutoffPoissonRemainder (M / D) (b / D) h := by
  obtain ⟨C, _, hbound⟩ := dyadicCutoffPoissonRemainder_uniform
  have hr := (hbound (M / D) (div_pos hM hD) (b / D)).1.of_norm
  let f : ℤ → ℂ := fun h ↦
    (M / D) • (𝓕 dyadicCutoffSchwartz) ((M / D) * h) *
      fourier h (b / D : UnitAddCircle)
  have hs : Summable (Function.update f 0 0) := by
    apply hr.congr
    intro h
    by_cases hh : h = 0 <;>
      simp [f, dyadicCutoffPoissonRemainder, hh]
  have heq := Summable.tsum_eq_add_tsum_ite' (f := f) 0 hs
  rw [scaledDyadicCutoff_poisson_rescaled hM hD]
  change (∑' h : ℤ, f h) - _ = _
  rw [heq]
  simp only [f, Int.cast_zero, mul_zero, fourier_zero, mul_one,
    add_sub_cancel_left, dyadicCutoffPoissonRemainder]
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
end
section
noncomputable section
open scoped SchwartzMap FourierTransform
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
def dyadicCutoffNatSupport (M : ℝ) : Finset ℕ :=
  Finset.Icc 0 (Nat.ceil (3 * M))
theorem scaledDyadicCutoff_mem_Icc_of_ne_zero {M x : ℝ} (hM : 0 < M)
    (hx : scaledDyadicCutoff M x ≠ 0) : x ∈ Set.Icc (M / 2) (3 * M) :=
  scaledDyadicCutoff_tsupport_subset hM (subset_closure hx)
theorem scaledDyadicCutoff_mem_natSupport {M : ℝ} (hM : 0 < M) (m : ℕ)
    (hm : scaledDyadicCutoff M m ≠ 0) : m ∈ dyadicCutoffNatSupport M := by
  apply Finset.mem_Icc.mpr
  refine ⟨Nat.zero_le _, ?_⟩
  have h := (scaledDyadicCutoff_mem_Icc_of_ne_zero hM hm).2
  exact_mod_cast h.trans (Nat.le_ceil (3 * M))
theorem scaledDyadicCutoff_finset_progression_eq_tsum
    {M : ℝ} (hM : 0 < M) (S : Finset ℕ)
    (hS : ∀ m : ℕ, scaledDyadicCutoff M m ≠ 0 → m ∈ S)
    {q : ℕ} (hq : 0 < q) (a : ℤ) :
    (∑ m ∈ S, if Int.ModEq q (m : ℤ) a
      then (scaledDyadicCutoff M m : ℂ) else 0) =
        ∑' z : ℤ, (scaledDyadicCutoff M ((a : ℝ) + q * z) : ℂ) := by
  classical
  let f : ℕ → ℂ := fun m ↦
    if Int.ModEq q (m : ℤ) a then (scaledDyadicCutoff M m : ℂ) else 0
  let g : ℤ → ℂ := fun z ↦ (scaledDyadicCutoff M ((a : ℝ) + q * z) : ℂ)
  have hnonneg (z : Function.support g) : 0 ≤ a + (q : ℤ) * z.val := by
    have hz : scaledDyadicCutoff M ((a : ℝ) + q * z.val) ≠ 0 := by
      simpa only [g, Function.mem_support, ne_eq, Complex.ofReal_eq_zero] using z.property
    have hp := (scaledDyadicCutoff_mem_Icc_of_ne_zero hM hz).1
    have hp' : (0 : ℝ) ≤ a + (q : ℝ) * z.val := by linarith
    exact_mod_cast hp'
  let i : Function.support g → ℕ := fun z ↦ (a + (q : ℤ) * z.val).toNat
  have hcast (z : Function.support g) : (i z : ℤ) = a + (q : ℤ) * z.val :=
    Int.toNat_of_nonneg (hnonneg z)
  have hi : Function.Injective i := by
    intro z z' h
    have he := congrArg (fun n : ℕ ↦ (n : ℤ)) h
    rw [hcast, hcast] at he
    apply Subtype.ext
    exact mul_left_cancel₀ (by exact_mod_cast hq.ne') (add_left_cancel he)
  have hf : Function.support f ⊆ Set.range i := by
    intro m hm
    have hm' : Int.ModEq q (m : ℤ) a ∧ scaledDyadicCutoff M m ≠ 0 := by
      simpa only [f, Function.mem_support, ne_eq, ite_eq_right_iff,
        Complex.ofReal_eq_zero, Classical.not_imp] using hm
    obtain ⟨z, hz⟩ := Int.modEq_iff_dvd.mp hm'.1.symm
    have he : a + (q : ℤ) * z = m := by linarith
    have heR : (a : ℝ) + (q : ℝ) * z = m := by exact_mod_cast he
    have hg : z ∈ Function.support g := by
      simpa only [Function.mem_support, g, heR, ne_eq, Complex.ofReal_eq_zero] using hm'.2
    refine ⟨⟨z, hg⟩, ?_⟩
    simp only [i, he, Int.toNat_natCast]
  have hfg (z : Function.support g) : f (i z) = g z := by
    have hc : Int.ModEq q (i z : ℤ) a := by
      rw [hcast]
      apply Int.modEq_iff_dvd.mpr
      exact ⟨-z.val, by ring⟩
    have hr : (i z : ℝ) = (a : ℝ) + (q : ℝ) * z.val := by
      exact_mod_cast hcast z
    simp only [f, hc, if_pos, hr, g]
  calc
    _ = ∑' m : ℕ, f m := by
      symm
      apply tsum_eq_sum
      intro m hm
      have hw : scaledDyadicCutoff M m = 0 := by
        by_contra hw
        exact hm (hS m hw)
      simp [f, hw]
    _ = _ := tsum_eq_tsum_of_ne_zero_bij i hi hf hfg
theorem scaledDyadicCutoff_progression_eq_tsum
    {M : ℝ} (hM : 0 < M) {q : ℕ} (hq : 0 < q) (a : ℤ) :
    (∑ m ∈ dyadicCutoffNatSupport M, if Int.ModEq q (m : ℤ) a
      then (scaledDyadicCutoff M m : ℂ) else 0) =
        ∑' z : ℤ, (scaledDyadicCutoff M ((a : ℝ) + q * z) : ℂ) :=
  scaledDyadicCutoff_finset_progression_eq_tsum hM _
    (scaledDyadicCutoff_mem_natSupport hM) hq a
def dyadicCutoffMass : ℝ := ((𝓕 dyadicCutoffSchwartz) 0).re
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
end
section
noncomputable section
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open Finset
theorem scaledDyadicCutoff_progression_eq_main_add_fourier
    {M : ℝ} (hM : 0 < M) {q : ℕ} (hq : 0 < q) (b : ℤ) :
    (∑ m ∈ dyadicCutoffNatSupport M,
      if Int.ModEq q (m : ℤ) b then scaledDyadicCutoff M m else 0) =
        (M / q) * dyadicCutoffMass +
          (∑' h : ℤ, dyadicCutoffPoissonRemainder (M / q) ((b : ℝ) / q) h).re := by
  have he := congrArg Complex.re
    (scaledDyadicCutoff_poisson_mainTerm (D := (q : ℝ)) hM
      (by exact_mod_cast hq) (b : ℝ))
  rw [← scaledDyadicCutoff_progression_eq_tsum hM hq b] at he
  simp only [Complex.sub_re, Complex.re_sum, apply_ite, Complex.ofReal_re,
    Complex.zero_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_im,
    zero_mul, sub_zero] at he
  exact (sub_eq_iff_eq_add.mp he).trans (add_comm _ _)
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
end
section
noncomputable section
open Finset
open scoped BigOperators Classical ComplexConjugate
open TwinH2.PrimeConditions TwinH2.Dispersion
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
namespace TwinH2.Linnik
def weightedPairCount (T : Finset ℕ) (w : ℕ → ℝ)
    (P Q : ℕ → Prop) [DecidablePred P] [DecidablePred Q] : ℝ :=
  ∑ m ∈ T, if P m ∧ Q m then w m else 0
def crtZeroFrequency (M : ℝ) (d1 d2 n1 n2 : ℕ) : ℝ :=
  if crtCompatible d1 d2 n1 n2 then (M/(d1.lcm d2))*dyadicCutoffMass else 0
def crtNonzeroFrequency (M : ℝ) (d1 d2 n1 n2 : ℕ) (h : ℤ) : ℂ :=
  if crtCompatible d1 d2 n1 n2 then
    dyadicCutoffPoissonRemainder (M/(d1.lcm d2))
      ((TwinH2.Linnik.productCRTResidue d1 d2 n1 n2:ℝ)/(d1.lcm d2)) h
  else 0
@[simp]
theorem crtNonzeroFrequency_zero (M : ℝ) (d1 d2 n1 n2 : ℕ) :
    crtNonzeroFrequency M d1 d2 n1 n2 0 = 0 := by
  simp [crtNonzeroFrequency,dyadicCutoffPoissonRemainder]
theorem weighted_residue_pair_eq_poisson {M : ℝ} (hM : 0 < M)
    {d1 d2 n1 n2 : ℕ} (hd1 : 0 < d1) (hd2 : 0 < d2)
    (ho1 : d1.Coprime 2) (ho2 : d2.Coprime 2) :
    weightedPairCount (dyadicCutoffNatSupport M) (fun m => scaledDyadicCutoff M m)
      (fun m => Nat.ModEq d1 (m*n1) 2) (fun m => Nat.ModEq d2 (m*n2) 2) =
      crtZeroFrequency M d1 d2 n1 n2 +
        (∑' h : ℤ, crtNonzeroFrequency M d1 d2 n1 n2 h).re := by
  by_cases hc : crtCompatible d1 d2 n1 n2
  · simp only [crtZeroFrequency,crtNonzeroFrequency,if_pos hc]
    have he : weightedPairCount (dyadicCutoffNatSupport M)
        (fun m => scaledDyadicCutoff M m)
        (fun m => Nat.ModEq d1 (m*n1) 2) (fun m => Nat.ModEq d2 (m*n2) 2) =
        ∑ m ∈ dyadicCutoffNatSupport M,
          if Int.ModEq (d1.lcm d2) (m:ℤ) (TwinH2.Linnik.productCRTResidue d1 d2 n1 n2)
            then scaledDyadicCutoff M m else 0 := by
      apply sum_congr rfl
      intro m hm
      have hi := (and_congr (nat_product_modEq_iff d1 m n1)
        (nat_product_modEq_iff d2 m n2)).trans (TwinH2.Linnik.productCRTResidue_spec hc (m:ℤ))
      simp only [hi]
    rw [he]
    exact scaledDyadicCutoff_progression_eq_main_add_fourier hM
      (Nat.pos_of_ne_zero (Nat.lcm_ne_zero hd1.ne' hd2.ne')) _
  · simp only [crtZeroFrequency,crtNonzeroFrequency,if_neg hc,tsum_zero,Complex.zero_re,add_zero]
    apply sum_eq_zero
    intro m hm
    exact if_neg (fun hh => hc (product_residues_compatible ho1 ho2 hh.1 hh.2))
end TwinH2.Linnik
end
end
section
noncomputable section
open Finset Real
open scoped BigOperators Classical
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
namespace TwinH2.Linnik
def commonWeightedPairSum (P D : Finset ℕ) (R S : ℕ) (g : ℕ → ℂ)
    (keep : ℕ → ℕ → ℕ → Prop) (F : ℕ → ℕ → ℕ → ℕ → ℝ) : ℂ :=
  ∑ q ∈ Icc 1 R, ∑ r1 ∈ Icc 1 S, ∑ r2 ∈ Icc 1 S,
    if q*r1 ∈ D ∧ q*r2 ∈ D ∧ keep q r1 r2 then
      (q : ℂ)*(g r1*star (g r2))*
        ((∑ n1 ∈ P, ∑ n2 ∈ P, F (q*r1) (q*r2) n1 n2) : ℂ)
    else 0
def nonzeroPairContribution (M : ℝ) (d1 d2 n1 n2 : ℕ) : ℝ :=
  (∑' h : ℤ, crtNonzeroFrequency M d1 d2 n1 n2 h).re
theorem commonWeightedPairSum_add (P D : Finset ℕ) (R S : ℕ)
    (g : ℕ → ℂ) (keep : ℕ → ℕ → ℕ → Prop)
    (F G : ℕ → ℕ → ℕ → ℕ → ℝ) :
    commonWeightedPairSum P D R S g keep (fun d1 d2 n1 n2 =>
      F d1 d2 n1 n2 + G d1 d2 n1 n2) =
    commonWeightedPairSum P D R S g keep F + commonWeightedPairSum P D R S g keep G := by
  unfold commonWeightedPairSum
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro q hq
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro r1 hr1
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro r2 hr2
  by_cases hc : q*r1 ∈ D ∧ q*r2 ∈ D ∧ keep q r1 r2
  · simp only [if_pos hc,sum_add_distrib,Complex.ofReal_add,mul_add]
  · simp only [if_neg hc,add_zero]
end TwinH2.Linnik
end
end
section
noncomputable section
open Finset Real
open scoped BigOperators Classical FourierTransform
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
namespace TwinH2.Linnik
theorem dyadic_nonzero_short_period (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 < t → ∀ x : ℝ,
      ‖∑' h : ℤ, dyadicCutoffPoissonRemainder t x h‖ ≤ C / (1+t)^k := by
  obtain ⟨C,hC,hdecay⟩ := schwartz_norm_le_rapidDecay (𝓕 dyadicCutoffSchwartz) (k+2)
  refine ⟨2*C,by positivity,fun t ht x => ?_⟩
  obtain ⟨hs,hMass⟩ := poissonNonzeroDecay_summable_tsum_le ht
  have hpoint (h : ℤ) : ‖dyadicCutoffPoissonRemainder t x h‖ ≤
      (C / (1+t)^k) * poissonNonzeroDecay t h := by
    by_cases hh : h = 0
    · simp [dyadicCutoffPoissonRemainder,poissonNonzeroDecay,hh]
    · have hi : (1:ℤ) ≤ |h| := by
        rcases lt_or_gt_of_ne hh with hneg | hpos
        · rw [abs_of_neg hneg]; omega
        · rw [abs_of_pos hpos]; omega
      have h1 : (1:ℝ) ≤ |(h:ℝ)| := by exact_mod_cast hi
      have hbase : 1+t ≤ 1+|t*(h:ℝ)| := by
        rw [abs_mul,abs_of_pos ht]
        simpa only [mul_one] using add_le_add (le_refl 1) (mul_le_mul_of_nonneg_left h1 ht.le)
      simp only [dyadicCutoffPoissonRemainder,poissonNonzeroDecay,if_neg hh,
        norm_mul,norm_smul,Real.norm_eq_abs,abs_of_pos ht,fourier_apply,Circle.norm_coe,mul_one]
      calc
        _ ≤ t*(C/(1+|t*(h:ℝ)|)^(k+2)) :=
          mul_le_mul_of_nonneg_left (hdecay _) ht.le
        _ = (C*t/(1+|t*(h:ℝ)|)^2)/(1+|t*(h:ℝ)|)^k := by
          simp only [pow_add,div_eq_mul_inv,mul_inv_rev]
          ring
        _ ≤ (C*t/(1+|t*(h:ℝ)|)^2)/(1+t)^k :=
          div_le_div_of_nonneg_left (by positivity) (by positivity)
            (pow_le_pow_left₀ (by positivity) hbase k)
        _ = _ := by ring
  have hn := (hs.mul_left (C/(1+t)^k)).of_nonneg_of_le
    (fun h : ℤ => norm_nonneg (dyadicCutoffPoissonRemainder t x h)) hpoint
  calc
    _ ≤ ∑' h : ℤ, ‖dyadicCutoffPoissonRemainder t x h‖ := norm_tsum_le_tsum_norm hn
    _ ≤ ∑' h : ℤ, (C/(1+t)^k)*poissonNonzeroDecay t h :=
      hn.tsum_le_tsum hpoint (hs.mul_left _)
    _ = (C/(1+t)^k)*∑' h : ℤ, poissonNonzeroDecay t h := tsum_mul_left
    _ ≤ (C/(1+t)^k)*2 := mul_le_mul_of_nonneg_left hMass (by positivity)
    _ = _ := by ring
end TwinH2.Linnik
end
end
section
noncomputable section
open Finset Real
open scoped BigOperators Classical FourierTransform
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
namespace TwinH2.Linnik
theorem fourier_linear_phase_sub_one (h : ℤ) (y : ℝ) :
    ‖fourier h (y : UnitAddCircle)-1‖ ≤ 2*π*|(h : ℝ)| * |y| := by
  rw [fourier_coe_apply]
  change ‖Complex.exp (2*(π : ℂ)*Complex.I*(h : ℂ)*(y : ℂ)/1)-1‖ ≤ _
  rw [show 2*(π : ℂ)*Complex.I*(h : ℂ)*(y : ℂ)/1 =
      Complex.I*((2*π*(h : ℝ)*y : ℝ) : ℂ) by push_cast; ring]
  simpa [Real.norm_eq_abs,abs_mul,abs_of_pos Real.pi_pos] using
    (show ‖Complex.exp (Complex.I*((2*π*(h : ℝ)*y : ℝ) : ℂ))-1‖ ≤
      ‖2*π*(h : ℝ)*y‖ from Real.norm_exp_I_mul_ofReal_sub_one_le)
end TwinH2.Linnik
end
end
section
noncomputable section
open Finset Real
open scoped BigOperators Classical FourierTransform
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open TwinH2.MaynardW4
namespace TwinH2.BFISection8
private theorem char_ratio (c : ℕ) [NeZero c] (y b : ℤ) :
    ZMod.stdAddChar ((y : ZMod c)*(b : ZMod c)) =
      fourier y (((b : ℝ)/c : ℝ) : UnitAddCircle) := by
  rw [← Int.cast_mul,ZMod.stdAddChar_coe,fourier_coe_apply]
  congr 1
  push_cast
  ring
private theorem phase_invalid (c z d : ℕ) (y : ℤ) (hc : 0 < c) (hn : ¬c.Coprime (d*z)) :
    phase c z y d = 0 := by
  have : NeZero c := ⟨hc.ne'⟩
  by_cases hz : c.Coprime z
  · have hd : ¬IsUnit (d : ZMod c) :=
      fun h => hn (((ZMod.isUnit_iff_coprime d c).mp h).symm.mul_right hz)
    simp only [phase,dif_neg hc.ne',if_pos hz,reciprocalPhase,Int.cast_natCast,if_neg hd]
  · simp only [phase,dif_neg hc.ne',if_neg hz]
def archPhase (c m : ℕ) (y : ℤ) : ℂ :=
  fourier y ((1/((c : ℝ)*m) : ℝ) : UnitAddCircle)
theorem phase_flip (c d z : ℕ) (y : ℤ) (hc : 0 < c) (hd : 0 < d) (hz : 0 < z) :
    phase c z y d = archPhase c (d*z) y * phase (d*z) 1 (-y) c := by
  let m := d*z
  have hm : 0 < m := Nat.mul_pos hd hz
  have : NeZero c := ⟨hc.ne'⟩
  have : NeZero m := ⟨hm.ne'⟩
  change phase c z y d = archPhase c m y * phase m 1 (-y) c
  by_cases hu : c.Coprime m
  · have hu' : c.Coprime d ∧ c.Coprime z := Nat.coprime_mul_iff_right.mp hu
    have hdU : IsUnit ((d : ℤ) : ZMod c) := by
      simpa only [Int.cast_natCast] using (ZMod.isUnit_iff_coprime d c).mpr hu'.1.symm
    have hcU : IsUnit ((c : ℤ) : ZMod m) := by
      simpa only [Int.cast_natCast] using (ZMod.isUnit_iff_coprime c m).mpr hu
    have bez : (c : ℤ)*c.gcdA m+(m : ℤ)*c.gcdB m = 1 := by
      simpa only [hu.gcd_eq_one,Nat.cast_one] using (Nat.gcd_eq_gcd_ab c m).symm
    have ib : ((d : ZMod c)*z)⁻¹ = (c.gcdB m : ZMod c) := by
      apply ZMod.inv_eq_of_mul_eq_one
      simpa only [m,Nat.cast_mul] using TwinH2.ReciprocalWeil.bezout_residue_inverse c m hu
    have ia : (c : ZMod m)⁻¹ = (c.gcdA m : ZMod m) := by
      apply ZMod.inv_eq_of_mul_eq_one
      have h := congrArg (fun t : ℤ => (t : ZMod m)) bez
      simpa only [Int.cast_add,Int.cast_mul,Int.cast_natCast,ZMod.natCast_self,
        zero_mul,add_zero,Int.cast_one] using h
    rw [phase_eq_inverse c z y d hu'.2 hdU,phase_eq_inverse m 1 (-y) c (Nat.coprime_one_right m) hcU]
    simp only [Int.cast_natCast,Nat.cast_one,mul_one,ib,ia,char_ratio,archPhase,fourier_coe_apply]
    rw [← Complex.exp_add]
    congr 1
    have beC : (c : ℂ)*(c.gcdA m : ℂ)+(m : ℂ)*(c.gcdB m : ℂ)=1 := by exact_mod_cast bez
    push_cast
    have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
    have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
    field_simp [hc',hm']
    linear_combination (y : ℂ)*beC
  · have hr : ¬m.Coprime (c*1) := by simpa only [mul_one,Nat.coprime_comm] using hu
    rw [phase_invalid c z d y hc hu,phase_invalid m 1 c (-y) hm hr,mul_zero]
theorem phase_flip_error (c d z : ℕ) (y : ℤ) (hc : 0 < c) (hd : 0 < d) (hz : 0 < z) :
    ‖phase c z y d - phase (d*z) 1 (-y) c‖ ≤
      2*π*(y.natAbs : ℝ)/((c : ℝ)*d*z) := by
  rw [phase_flip c d z y hc hd hz,← sub_one_mul,norm_mul]
  have hh := TwinH2.Linnik.fourier_linear_phase_sub_one y (1/((c : ℝ)*(d*z : ℕ)))
  have hA : ‖archPhase c (d*z) y-1‖ ≤ 2*π*(y.natAbs : ℝ)/((c : ℝ)*d*z) := by
    change ‖fourier y _-1‖ ≤ _
    rw [← Int.cast_abs,← Int.natCast_natAbs] at hh
    rw [abs_of_nonneg (show 0 ≤ 1/((c : ℝ)*(d*z : ℕ)) by positivity)] at hh
    apply hh.trans_eq
    simp only [Int.cast_natCast,Nat.cast_mul]
    ring
  simpa only [mul_one] using mul_le_mul hA (phase_norm_le ..) (norm_nonneg _) (by positivity)
end TwinH2.BFISection8
end
end
section
noncomputable section
open Finset Real
open scoped BigOperators Classical
open TwinH2.MaynardW4
namespace TwinH2.BFISection8
def flippedRect (C D z : ℕ) (y : ℤ) : ℂ :=
  ∑ d ∈ Icc 1 D, ∑ c ∈ Icc 1 C, phase (d*z) 1 (-y) c
theorem rect_flip_error (C D z : ℕ) (y : ℤ) (hz : 0 < z) :
    ‖rect C D z y - flippedRect C D z y‖ ≤
      2*π*(y.natAbs : ℝ)/z*(1+Real.log C)*(1+Real.log D) := by
  let E := 2*π*(y.natAbs : ℝ)/z
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hC : 0 ≤ (1+Real.log C) := (sum_nonneg (fun _ _ => inv_nonneg.mpr (Nat.cast_nonneg _))).trans
    (harmonic_prefix C)
  have hr : rect C D z y - flippedRect C D z y =
      ∑ c ∈ Icc 1 C, ∑ d ∈ Icc 1 D, (phase c z y d-phase (d*z) 1 (-y) c) := by
    rw [rect,flippedRect,sum_comm (s:=Icc 1 D),← sum_sub_distrib]
    simp only [sum_sub_distrib]
  rw [hr]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ c ∈ Icc 1 C, ∑ d ∈ Icc 1 D, E*(c : ℝ)⁻¹*(d : ℝ)⁻¹ := by
      apply sum_le_sum
      intro c hc
      apply (norm_sum_le _ _).trans
      apply sum_le_sum
      intro d hd
      apply (phase_flip_error c d z y (mem_Icc.mp hc).1 (mem_Icc.mp hd).1 hz).trans_eq
      dsimp [E]; ring
    _ = E*(∑ c ∈ Icc 1 C, (c : ℝ)⁻¹)*(∑ d ∈ Icc 1 D, (d : ℝ)⁻¹) := by
      simp_rw [← mul_sum]
      rw [← sum_mul,← mul_sum]
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left (harmonic_prefix C) hE)
      (harmonic_prefix D) (sum_nonneg (fun _ _ => by positivity)) (mul_nonneg hE hC)
end TwinH2.BFISection8
end
end
section
noncomputable section
open Finset Real
open scoped BigOperators Classical ComplexConjugate
namespace TwinH2.BFISection8
theorem joint_square (a : ℤ) (T : Finset Short) (α : ℕ → ℕ → ℂ) (c d k : ℕ) :
    ((‖∑ x ∈ T, α x.1 x.2*atom a c d k x‖^2 : ℝ) : ℂ) =
    ∑ x ∈ T, ∑ w ∈ T, coefficient α (k,x,w)*
      TwinH2.MaynardW4.phase c (indexZ (k,x,w)) (indexY a (k,x,w)) d := by
  rw [← Complex.normSq_eq_norm_sq,← Complex.mul_conj,map_sum,sum_mul]
  apply sum_congr rfl
  intro u hu
  rw [mul_sum]
  apply sum_congr rfl
  intro w hw
  rw [map_mul]
  simp only [coefficient,atom,indexZ,indexY]
  rw [← TwinH2.MaynardW4.phase_mul_conj]
  ring
theorem energy_eq_expanded (a : ℤ) (C D K H J : ℕ) (α : ℕ → ℕ → ℂ) :
    (energy a C D K H J α : ℂ) =
      ∑ i ∈ carrier K H J, coefficient α i*rect C D (indexZ i) (indexY a i) := by
  let G : ℕ → ℕ → Index → ℂ := fun c d i => coefficient α i *
    TwinH2.MaynardW4.phase c (indexZ i) (indexY a i) d
  have he (c d : ℕ) :
      ∑ k ∈ Icc 1 K, ((‖∑ x ∈ Icc 1 H ×ˢ Icc 1 J, α x.1 x.2 * atom a c d k x‖^2 : ℝ) : ℂ) =
      ∑ i ∈ carrier K H J, G c d i := by
    simp_rw [joint_square a (Icc 1 H ×ˢ Icc 1 J) α c d]
    simp only [carrier,sum_product,G]
  simp only [energy,Complex.ofReal_sum,he]
  calc
    _ = ∑ c ∈ Icc 1 C, ∑ i ∈ carrier K H J, ∑ d ∈ Icc 1 D, G c d i :=
      sum_congr rfl fun _ _ => sum_comm
    _ = ∑ i ∈ carrier K H J, ∑ c ∈ Icc 1 C, ∑ d ∈ Icc 1 D, G c d i := sum_comm
    _ = _ := by simp only [G,rect,mul_sum]
theorem rect_trivial (C D z : ℕ) (y : ℤ) : ‖rect C D z y‖ ≤ (C : ℝ)*D := by
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _c ∈ Icc 1 C, ∑ _d ∈ Icc 1 D, (1 : ℝ) := by
      apply sum_le_sum
      intro c hc
      exact (norm_sum_le _ _).trans (sum_le_sum (fun d hd => TwinH2.MaynardW4.phase_norm_le ..))
    _ = _ := by simp
theorem joint_coefficient_norm (α : ℕ → ℕ → ℂ) (ha : ∀ h j, ‖α h j‖ ≤ 1) (i : Index) :
    ‖coefficient α i‖ ≤ 1 := by
  simp only [coefficient,norm_mul,Complex.norm_conj]
  simpa only [one_mul] using mul_le_mul (ha _ _) (ha _ _) (norm_nonneg _) zero_le_one
end TwinH2.BFISection8
end
end
section
noncomputable section
open Finset Real
open scoped BigOperators Classical
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
namespace TwinH2.MaynardW4
theorem divisor_pointwise {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ, 0 < n → (n.divisors.card : ℝ) ≤ K*(n : ℝ)^ε := by
  obtain ⟨K,hK,hbound⟩ := divisors_completion_loss hε
  refine ⟨K,hK,fun n hn => ?_⟩
  apply le_trans _ (hbound n hn)
  have hl : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  exact le_mul_of_one_le_right (Nat.cast_nonneg _) (by linarith)
end TwinH2.MaynardW4
end
end
section
noncomputable section
open Finset Real
open scoped BigOperators Classical
namespace TwinH2.MaynardW4
abbrev Pair := ℕ × ℕ
def pairProd (u : Pair) : ℕ := u.1*u.2
theorem pair_product_fiber (U : Finset Pair) (b : ℕ) (hb : 0 < b) :
    (U.filter (fun u => pairProd u=b)).card ≤ b.divisors.card := by
  let D := U.filter (fun u => pairProd u=b)
  have inj : Set.InjOn Prod.fst (↑D : Set Pair) := by
    intro u hu v hv he
    have eu := (mem_filter.mp hu).2
    have ev := (mem_filter.mp hv).2
    change u.1=v.1 at he
    have hp : 0 < u.1 := by
      by_contra! hn
      have hz : u.1=0 := Nat.eq_zero_of_le_zero hn
      simp [pairProd,hz] at eu
      omega
    apply Prod.ext he
    apply Nat.eq_of_mul_eq_mul_left hp
    simpa only [pairProd,he] using eu.trans ev.symm
  have sub : D.image Prod.fst ⊆ b.divisors := by
    intro n hn
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hn
    exact Nat.mem_divisors.mpr ⟨(mem_filter.mp hu).2 ▸ dvd_mul_right u.1 u.2,hb.ne'⟩
  exact (card_image_of_injOn inj).symm.le.trans (card_le_card sub)
end TwinH2.MaynardW4
end
end
section
noncomputable section
open Finset Real
open scoped BigOperators Classical
namespace TwinH2.BFISection8
def diagonal (a : ℤ) (K H J : ℕ) := (carrier K H J).filter (fun i => indexY a i = 0)
def offDiagonal (a : ℤ) (K H J : ℕ) := (carrier K H J).filter (fun i => indexY a i ≠ 0)
private def swapJ (i : Index) : Index :=
  (i.1,((i.2.1.1,i.2.2.2),(i.2.2.1,i.2.1.2)))
private theorem card_filter_real {β : Type} (S : Finset β) (P : β → Prop) [DecidablePred P] :
    ((S.filter P).card : ℝ) = ∑ v ∈ S, (if P v then 1 else 0 : ℝ) := by
  rw [← sum_filter]; simp
theorem diagonal_mass {ε : ℝ} (hε : 0 < ε) :
    ∃ A : ℝ, 0 < A ∧ ∀ (a : ℤ) (K H J : ℕ), a ≠ 0 →
      ((diagonal a K H J).card : ℝ) ≤ A*((H : ℝ)*J)^ε*K*H*J := by
  obtain ⟨A,hA,hdiv⟩ := TwinH2.MaynardW4.divisor_pointwise hε
  refine ⟨A,hA,fun a K H J ha => ?_⟩
  let T := Icc 1 H ×ˢ Icc 1 J
  let E := (carrier K H J).filter (fun i => TwinH2.MaynardW4.pairProd i.2.2 =
    TwinH2.MaynardW4.pairProd i.2.1)
  have hs : (diagonal a K H J).image swapJ ⊆ E := by
    intro v hv
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
    have hz := (mem_filter.mp hi).2
    have h := (mem_filter.mp hi).1
    have hk := (carrier_spec h).1
    have hk' : (i.1 : ℤ) ≠ 0 := by exact_mod_cast (show 0 < i.1 from hk).ne'
    simp only [indexY,mul_eq_zero,ha,hk',false_or,sub_eq_zero] at hz
    apply mem_filter.mpr
    constructor
    · simp only [carrier,mem_product,swapJ] at h ⊢
      exact ⟨h.1,⟨h.2.1.1,h.2.2.2⟩,⟨h.2.2.1,h.2.1.2⟩⟩
    · change i.2.2.1*i.2.1.2=i.2.1.1*i.2.2.2
      exact_mod_cast hz.symm
  have hinj : Set.InjOn swapJ (↑(diagonal a K H J) : Set Index) := by
    intro i hi w hw he
    exact congrArg swapJ he
  have hcard : ((diagonal a K H J).card : ℝ) ≤ (E.card : ℝ) := by
    exact_mod_cast (card_image_of_injOn hinj).symm.le.trans (card_le_card hs)
  have hbound (u : Short) (hu : u ∈ T) :
      ((T.filter (fun v => TwinH2.MaynardW4.pairProd v = TwinH2.MaynardW4.pairProd u)).card : ℝ)
        ≤ A*((H : ℝ)*J)^ε := by
    have h1 := mem_Icc.mp (mem_product.mp hu).1
    have h2 := mem_Icc.mp (mem_product.mp hu).2
    have hp : 0 < TwinH2.MaynardW4.pairProd u := Nat.mul_pos h1.1 h2.1
    apply (by exact_mod_cast TwinH2.MaynardW4.pair_product_fiber T _ hp :
       _ ≤ ((TwinH2.MaynardW4.pairProd u).divisors.card : ℝ)).trans
    apply (hdiv _ hp).trans
    apply mul_le_mul_of_nonneg_left _ hA.le
    exact Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast Nat.mul_le_mul h1.2 h2.2) hε.le
  apply hcard.trans
  calc
    _ = (K : ℝ)*∑ u ∈ T, ((T.filter (fun v =>
        TwinH2.MaynardW4.pairProd v = TwinH2.MaynardW4.pairProd u)).card : ℝ) := by
      simp only [E,card_filter_real,carrier,T,sum_product]
      simp
    _ ≤ (K : ℝ)*∑ _u ∈ T, A*((H : ℝ)*J)^ε :=
      mul_le_mul_of_nonneg_left (sum_le_sum hbound) (Nat.cast_nonneg _)
    _ = _ := by simp [T,card_product]; ring
theorem diagonal_sum {ε : ℝ} (hε : 0 < ε) :
    ∃ A : ℝ, 0 < A ∧ ∀ (a : ℤ) (C D K H J : ℕ) (α : ℕ → ℕ → ℂ),
      a ≠ 0 → (∀ h j, ‖α h j‖ ≤ 1) →
      ‖∑ i ∈ diagonal a K H J, coefficient α i*rect C D (indexZ i) (indexY a i)‖ ≤
        A*((H : ℝ)*J)^ε*C*D*K*H*J := by
  obtain ⟨A,hA,hd⟩ := diagonal_mass hε
  refine ⟨A,hA,fun a C D K H J α ha hw => ?_⟩
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _i ∈ diagonal a K H J, (C : ℝ)*D := by
      apply sum_le_sum
      intro i hi
      rw [norm_mul]
      simpa only [one_mul] using mul_le_mul (joint_coefficient_norm α hw i)
        (rect_trivial C D _ _) (norm_nonneg _) zero_le_one
    _ ≤ _ := by
      simp only [sum_const,nsmul_eq_mul]
      apply (mul_le_mul_of_nonneg_right (hd a K H J ha) (by positivity)).trans_eq
      ring
end TwinH2.BFISection8
end
end
section
noncomputable section
open Finset Real
open scoped BigOperators Classical
namespace TwinH2.BFISection8
theorem numerator_over_product (a : ℤ) {K H J : ℕ} {i : Index} (hi : i ∈ carrier K H J) :
    ((indexY a i).natAbs : ℝ)/(indexZ i : ℝ) ≤
      ((a.natAbs : ℝ)*K*H)*((i.2.1.2 : ℝ)⁻¹+(i.2.2.2 : ℝ)⁻¹) := by
  obtain ⟨hk,hk',hh,hj,hh',hj'⟩ := carrier_spec hi
  have h1 : (i.2.1.2 : ℝ) ≠ 0 := by exact_mod_cast (show 0 < i.2.1.2 from hj.1).ne'
  have h2 : (i.2.2.2 : ℝ) ≠ 0 := by exact_mod_cast (show 0 < i.2.2.2 from hj'.1).ne'
  have hZ : 0 < (indexZ i : ℝ) := by exact_mod_cast (index_bounds a hi).1
  apply (div_le_iff₀ hZ).2
  have hn : (indexY a i).natAbs ≤ a.natAbs*K*(H*i.2.2.2+H*i.2.1.2) := by
    simp only [indexY,Int.natAbs_mul,Int.natAbs_natCast]
    apply Nat.mul_le_mul (Nat.mul_le_mul_left _ hk')
    apply (Int.natAbs_add_le ((i.2.1.1 : ℤ)*i.2.2.2) (-((i.2.2.1 : ℤ)*i.2.1.2))).trans
    simp only [Int.natAbs_neg,Int.natAbs_mul,Int.natAbs_natCast]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ hh.2) (Nat.mul_le_mul_right _ hh'.2)
  apply (by exact_mod_cast hn : ((indexY a i).natAbs : ℝ) ≤
    a.natAbs*K*((H : ℝ)*i.2.2.2+H*i.2.1.2)).trans_eq
  rw [indexZ,Nat.cast_mul]
  field_simp
theorem arch_mass (a : ℤ) (K H J : ℕ) :
    (∑ i ∈ carrier K H J, ((indexY a i).natAbs : ℝ)/(indexZ i : ℝ)) ≤
      2*a.natAbs*(K : ℝ)^2*(H : ℝ)^3*J*(1+Real.log J) := by
  let T := Icc 1 H ×ˢ Icc 1 J
  let w : Short → ℝ := fun u => (u.2 : ℝ)⁻¹
  let B := (a.natAbs : ℝ)*K*H
  let S := ∑ u ∈ T, w u
  have hs : S ≤ (H : ℝ)*(1+Real.log J) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (harmonic_prefix J) (Nat.cast_nonneg H))
    simp [S,T,w,sum_product]
  have ht : (T.card : ℝ) = H*(J : ℝ) := by simp [T]
  have h2 : (∑ u ∈ T, ∑ v ∈ T, (w u+w v)) = (T.card : ℝ)*S+(T.card : ℝ)*S := by
    simp only [sum_add_distrib,sum_const,nsmul_eq_mul,S]
    rw [← mul_sum]
  apply (sum_le_sum (fun i hi => numerator_over_product a hi)).trans
  calc
    _ = B*((K : ℝ)*((T.card : ℝ)*S+(T.card : ℝ)*S)) := by
      rw [← mul_sum]
      congr 1
      change (∑ i ∈ Icc 1 K ×ˢ (T ×ˢ T), (w i.2.1+w i.2.2)) = _
      simp only [sum_product,h2,sum_const,nsmul_eq_mul,Nat.card_Icc]
      simp
    _ ≤ B*((K : ℝ)*((T.card : ℝ)*((H : ℝ)*(1+Real.log J))+
        (T.card : ℝ)*((H : ℝ)*(1+Real.log J)))) := by dsimp only [B]; gcongr
    _ = _ := by rw [ht]; dsimp [B]; ring
end TwinH2.BFISection8
end
end
section
noncomputable section
open Finset Real
open scoped BigOperators Classical
namespace TwinH2.BFISection8
def plusMoment (a : ℤ) (K H J : ℕ) : ℝ :=
  ∑ i ∈ carrier K H J, √((indexZ i).gcd (indexY a i).natAbs : ℝ)*√(indexZ i : ℝ)
def minusMoment (a : ℤ) (K H J : ℕ) : ℝ :=
  ∑ i ∈ carrier K H J, √((indexZ i).gcd (indexY a i).natAbs : ℝ)/√(indexZ i : ℝ)
theorem off_diagonal_finite {ε : ℝ} (hε : 0 < ε) :
    ∃ A : ℝ, 0 < A ∧ ∀ (a : ℤ) (C D K H J : ℕ) (α : ℕ → ℕ → ℂ),
      0 < C → 0 < D → (∀ h j, ‖α h j‖ ≤ 1) →
      ‖∑ i ∈ offDiagonal a K H J, coefficient α i*rect C D (indexZ i) (indexY a i)‖ ≤
        A*((D : ℝ)*(J : ℝ)^2)^ε*((a.natAbs : ℝ)*K*(2*H*J))^ε*(1+Real.log D)*
        (((D : ℝ)*√(D : ℝ))*plusMoment a K H J + ((C : ℝ)*√(D : ℝ))*minusMoment a K H J) +
        (2*π*(1+Real.log C)*(1+Real.log D))*
          (2*a.natAbs*(K : ℝ)^2*(H : ℝ)^3*J*(1+Real.log J)) := by
  obtain ⟨A,hA,hr⟩ := completed_rows hε
  obtain ⟨B,hB,hdiv⟩ := TwinH2.MaynardW4.divisor_pointwise hε
  refine ⟨A*B,mul_pos hA hB,fun a C D K H J α hC hD hw => ?_⟩
  let W := (A*B)*((D : ℝ)*(J : ℝ)^2)^ε*((a.natAbs : ℝ)*K*(2*H*J))^ε*(1+Real.log D)
  let L := 2*π*(1+Real.log C)*(1+Real.log D)
  let p (i : Index) := √((indexZ i).gcd (indexY a i).natAbs : ℝ)*√(indexZ i : ℝ)
  let m (i : Index) := √((indexZ i).gcd (indexY a i).natAbs : ℝ)/√(indexZ i : ℝ)
  let e (i : Index) := ((indexY a i).natAbs : ℝ)/(indexZ i : ℝ)
  let Dp := (D : ℝ)*√(D : ℝ)
  let Cp := (C : ℝ)*√(D : ℝ)
  have hlD := Real.log_nonneg (show (1 : ℝ) ≤ D by exact_mod_cast hD)
  have hlC := Real.log_nonneg (show (1 : ℝ) ≤ C by exact_mod_cast hC)
  have hW : 0 ≤ W := by dsimp [W]; positivity
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hi (i : Index) (hi : i ∈ offDiagonal a K H J) :
      ‖coefficient α i * rect C D (indexZ i) (indexY a i)‖ ≤ W*(Dp*p i + Cp*m i) + L*e i := by
    have hmem := (mem_filter.mp hi).1
    have hy := (mem_filter.mp hi).2
    obtain ⟨hz,hzm,hym⟩ := index_bounds a hmem
    have hp1 : ((D : ℝ)*(indexZ i : ℝ))^ε ≤ ((D : ℝ)*J^2)^ε :=
      Real.rpow_le_rpow (by positivity) (mul_le_mul_of_nonneg_left (by exact_mod_cast hzm) (Nat.cast_nonneg _)) hε.le
    have hp2 : ((indexY a i).natAbs.divisors.card : ℝ) ≤ B*((a.natAbs : ℝ)*K*(2*H*J))^ε := by
      apply (hdiv _ (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hy))).trans
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hym) hε.le) hB.le
    rw [norm_mul]
    apply (mul_le_mul_of_nonneg_right (joint_coefficient_norm α hw i) (norm_nonneg _)).trans
    rw [one_mul]
    have htri : ‖rect C D (indexZ i) (indexY a i)‖ ≤
        ‖flippedRect C D (indexZ i) (indexY a i)‖+
        ‖rect C D (indexZ i) (indexY a i)-flippedRect C D (indexZ i) (indexY a i)‖ := by
      simpa only [add_sub_cancel] using norm_add_le (flippedRect C D (indexZ i) (indexY a i))
        (rect C D (indexZ i) (indexY a i)-flippedRect C D (indexZ i) (indexY a i))
    apply htri.trans (add_le_add _ _)
    · apply (hr C D (indexZ i) (indexY a i) hD hz hy).trans
      calc
        _ ≤ A*((D : ℝ)*J^2)^ε*√((indexZ i).gcd (indexY a i).natAbs : ℝ)*
          (B*((a.natAbs : ℝ)*K*(2*H*J))^ε)*(1+Real.log D)*
          (Dp*√(indexZ i : ℝ)+Cp/√(indexZ i : ℝ)) := by dsimp [Dp,Cp]; gcongr
        _ = _ := by dsimp [W,p,m]; ring
    · apply (rect_flip_error C D (indexZ i) (indexY a i) hz).trans_eq
      dsimp [L,e]; ring
  apply (norm_sum_le _ _).trans ((sum_le_sum hi).trans _)
  calc
    _ ≤ ∑ i ∈ carrier K H J, (W*(Dp*p i+Cp*m i)+L*e i) := by
      apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      intro i _ _
      dsimp [Dp,Cp,p,m,e]
      positivity
    _ = W*(Dp*plusMoment a K H J + Cp*minusMoment a K H J)+
        L*(∑ i ∈ carrier K H J, e i) := by
      simp only [sum_add_distrib,← mul_sum,plusMoment,minusMoment,p,m]
    _ ≤ _ := add_le_add (le_refl _) (mul_le_mul_of_nonneg_left (arch_mass a K H J) hL)
end TwinH2.BFISection8
end
end
section
noncomputable section
open Finset Real
open scoped BigOperators Classical
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
namespace TwinH2.BFISection8
theorem common_loss (a : ℤ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ E : ℝ, 0 < E ∧ ∀ (U : ℝ), 2 ≤ U →
      ∀ (C D K H J : ℕ), 0 < C → 0 < D → 0 < J →
      (C : ℝ) ≤ U → (D : ℝ) ≤ U → (K : ℝ) ≤ U → (H : ℝ) ≤ U → (J : ℝ) ≤ U →
      ((H : ℝ)*J)^δ ≤ E*U^ε ∧
      ((D : ℝ)*(J : ℝ)^2)^δ*((a.natAbs : ℝ)*K*(2*H*J))^δ*(2+(K : ℝ)*H*J)^δ*
        (1+log D) ≤ E*U^ε ∧
      (1+log C)*(1+log D)*(1+log J) ≤ E*U^ε := by
  let δ := ε/10
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨L,hL,hl⟩ := divisors_completion_loss hδ
  let B := (2*(a.natAbs : ℝ))^δ*(3 : ℝ)^δ*L
  let E := 1+B+L^3
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hE : 0 < E := by dsimp [E]; positivity
  refine ⟨δ,hδ,E,hE,fun U hU C D K H J hC hD hJ cU dU kU hU' jU => ?_⟩
  have u1 : 1 ≤ U := by linarith
  have u0 := zero_le_one.trans u1
  let t := U^δ
  have t1 : 1 ≤ t := Real.one_le_rpow u1 hδ.le
  have t0 := zero_le_one.trans t1
  have tp (p : ℕ) : (U^p)^δ=t^p := by
    dsimp [t]
    rw [← Real.rpow_natCast_mul u0,← Real.rpow_mul_natCast u0]
    congr 1
    ring
  have t10 : t^10 = U^ε := by
    dsimp [t]
    rw [← Real.rpow_mul_natCast u0]
    congr 1
    dsimp [δ]
    ring
  have logBd (n : ℕ) (hn : 0 < n) (hnU : (n : ℝ) ≤ U) : 1+log n ≤ L*t := by
    have hlog := log_nonneg (show 1 ≤ (n : ℝ) by exact_mod_cast hn)
    have hcard : (1 : ℝ) ≤ n.divisors.card := by
      exact_mod_cast card_pos.mpr ⟨1,Nat.mem_divisors.mpr ⟨one_dvd _,hn.ne'⟩⟩
    apply (show 1+log n ≤ 3+2*log n by linarith).trans
    apply (le_mul_of_one_le_left (by linarith) hcard).trans ((hl n hn).trans _)
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) hnU hδ.le) hL.le
  have coef1 : ((H : ℝ)*J)^δ ≤ t^2 := by
    rw [← tp,sq]
    exact Real.rpow_le_rpow (by positivity) (mul_le_mul hU' jU (Nat.cast_nonneg _) u0) hδ.le
  have coef2 : ((D : ℝ)*(J : ℝ)^2)^δ ≤ t^3 := by
    rw [← tp]
    apply Real.rpow_le_rpow (by positivity) _ hδ.le
    calc _ ≤ U*U^2 := by gcongr
         _ = _ := by ring
  have coef3 : ((a.natAbs : ℝ)*K*(2*H*J))^δ ≤ (2*(a.natAbs : ℝ))^δ*t^3 := by
    rw [← tp,← Real.mul_rpow (by positivity) (by positivity)]
    apply Real.rpow_le_rpow (by positivity) _ hδ.le
    calc _ ≤ (a.natAbs : ℝ)*U*(2*U*U) := by gcongr
         _ = _ := by ring
  have coef4 : (2+(K : ℝ)*H*J)^δ ≤ (3 : ℝ)^δ*t^3 := by
    rw [← tp,← Real.mul_rpow (by norm_num) (by positivity)]
    apply Real.rpow_le_rpow (by positivity) _ hδ.le
    have hp : 1 ≤ U^3 := one_le_pow₀ u1
    calc _ ≤ 2+U*U*U := by gcongr
         _ ≤ _ := by nlinarith
  rw [← t10]
  constructor
  · apply coef1.trans
    apply (pow_le_pow_right₀ t1 (by decide : 2 ≤ 10)).trans
    exact le_mul_of_one_le_left (by positivity) (by dsimp [E]; linarith [pow_nonneg hL.le 3])
  constructor
  · calc
      _ ≤ t^3*((2*(a.natAbs : ℝ))^δ*t^3)*((3 : ℝ)^δ*t^3)*(L*t) := by
        have hlg := log_nonneg (show 1 ≤ (D : ℝ) by exact_mod_cast hD)
        gcongr
        exact logBd D hD dU
      _ = B*t^10 := by dsimp [B]; ring
      _ ≤ _ := by apply mul_le_mul_of_nonneg_right _ (by positivity); dsimp [E]; linarith [pow_nonneg hL.le 3]
  · calc
      _ ≤ (L*t)*(L*t)*(L*t) := by
        have h1 := log_nonneg (show 1 ≤ (C : ℝ) by exact_mod_cast hC)
        have h2 := log_nonneg (show 1 ≤ (D : ℝ) by exact_mod_cast hD)
        have h3 := log_nonneg (show 1 ≤ (J : ℝ) by exact_mod_cast hJ)
        gcongr <;> apply logBd <;> assumption
      _ = L^3*t^3 := by ring
      _ ≤ _ := mul_le_mul (by dsimp [E]; linarith) (pow_le_pow_right₀ t1 (by decide : 3 ≤ 10))
        (by positivity) hE.le
end TwinH2.BFISection8
end
end
section
noncomputable section
open Finset Real
open scoped BigOperators Classical
namespace TwinH2.BFISection8
private theorem reduced_determinant_dvd {u v : ℕ} (huv : u.Coprime v) (h l : ℕ) :
    u.gcd (((h : ℤ)*v-l*u).natAbs) ∣ h.gcd u := by
  let d := u.gcd (((h : ℤ)*v-l*u).natAbs)
  have hdu : d ∣ u := Nat.gcd_dvd_left _ _
  have hdu' : (d : ℤ) ∣ u := Int.natCast_dvd_natCast.mpr hdu
  have hdt : (d : ℤ) ∣ (h : ℤ)*v-l*u :=
    Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _))
  have hdph : (d : ℤ) ∣ (h : ℤ)*v := by
    simpa only [sub_add_cancel] using dvd_add hdt (dvd_mul_of_dvd_right hdu' (l : ℤ))
  have hdph' : d ∣ h*v := Int.natCast_dvd_natCast.mp (by exact_mod_cast hdph)
  exact Nat.dvd_gcd ((huv.of_dvd_left hdu).dvd_of_dvd_mul_right hdph') hdu
theorem determinant_sqrt_gcd (a : ℤ) (ha : a ≠ 0) (k h l j b : ℕ)
    (hj : 0 < j) (hb : 0 < b) :
    sqrt ((j*b).gcd ((a*(k : ℤ)*((h : ℤ)*b-l*j)).natAbs) : ℝ) ≤
      (a.natAbs : ℝ)*(j.gcd b : ℝ)*(k.gcd (j*b) : ℝ)*(h.gcd j : ℝ)*(l.gcd b : ℝ) := by
  let g := j.gcd b
  let u := j/g
  let v := b/g
  let t : ℤ := (h : ℤ)*v-l*u
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hj
  have hgu : g*u = j := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have hgv : g*v = b := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have huv : u.Coprime v := Nat.coprime_div_gcd_div_gcd hg
  have hu : u ∣ j := hgu ▸ dvd_mul_left u g
  have hv : v ∣ b := hgv ▸ dvd_mul_left v g
  have h₁ : u.gcd t.natAbs ∣ h.gcd j :=
    (reduced_determinant_dvd huv h l).trans (Nat.gcd_dvd_gcd_of_dvd_right h hu)
  have h₂ : v.gcd t.natAbs ∣ l.gcd b := by
    have ht : (l : ℤ)*u-h*v = -t := by dsimp only [t]; ring
    simpa only [ht,Int.natAbs_neg] using
      (reduced_determinant_dvd huv.symm l h).trans (Nat.gcd_dvd_gcd_of_dvd_right l hv)
  have hprod : (u*v).gcd t.natAbs ∣ h.gcd j * l.gcd b :=
    (Nat.gcd_mul_left_dvd_mul_gcd _ _ _).trans (Nat.mul_dvd_mul h₁ h₂)
  have hk : (u*v).gcd k ∣ k.gcd (j*b) := by
    rw [Nat.gcd_comm]
    exact Nat.gcd_dvd_gcd_of_dvd_right _ (Nat.mul_dvd_mul hu hv)
  let m := a.natAbs * k.gcd (j*b) * (h.gcd j * l.gcd b)
  have hm : (u*v).gcd (a.natAbs*k*t.natAbs) ∣ m := by
    apply (Nat.gcd_mul_right_dvd_mul_gcd _ _ _).trans
    apply Nat.mul_dvd_mul _ hprod
    exact (Nat.gcd_mul_right_dvd_mul_gcd _ _ _).trans
      (Nat.mul_dvd_mul (Nat.gcd_dvd_right _ _) hk)
  have hd : (g*(u*v)).gcd (a.natAbs*k*t.natAbs) ∣ g*m :=
    (Nat.gcd_mul_left_dvd_mul_gcd _ _ _).trans (Nat.mul_dvd_mul (Nat.gcd_dvd_left _ _) hm)
  have hjb : j*b = g*(g*(u*v)) := by rw [← hgu,← hgv]; ring
  have hy : a*(k : ℤ)*((h : ℤ)*b-l*j) = (g : ℤ)*(a*k*t) := by
    rw [← hgu,← hgv]
    push_cast
    dsimp only [t]
    ring
  have hD : (j*b).gcd ((a*(k : ℤ)*((h : ℤ)*b-l*j)).natAbs) ∣ (g*m)^2 := by
    rw [hjb,hy,Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_mul,Int.natAbs_mul,
      Int.natAbs_natCast,Nat.gcd_mul_left]
    exact (Nat.mul_dvd_mul_left g hd).trans ⟨m,by ring⟩
  have hmpos : 0 < m := by
    exact Nat.mul_pos (Nat.mul_pos (Int.natAbs_pos.mpr ha)
      (Nat.gcd_pos_of_pos_right _ (Nat.mul_pos hj hb))) (Nat.mul_pos
      (Nat.gcd_pos_of_pos_right _ hj) (Nat.gcd_pos_of_pos_right _ hb))
  have hbound := Nat.le_of_dvd (pow_pos (Nat.mul_pos hg hmpos) 2) hD
  have hr : sqrt ((j*b).gcd ((a*(k : ℤ)*((h : ℤ)*b-l*j)).natAbs) : ℝ) ≤
      ((g*m : ℕ) : ℝ) := by
    apply (Real.sqrt_le_iff).mpr
    exact ⟨Nat.cast_nonneg _,by exact_mod_cast hbound⟩
  simpa only [m,g,Nat.cast_mul,mul_assoc,mul_comm,mul_left_comm] using hr
theorem gcd_row_Icc (N v : ℕ) (hv : 0 < v) :
    (∑ c ∈ Icc 1 N, (c.gcd v : ℝ)) ≤ (N : ℝ)*(v.divisors.card : ℝ) := by
  have h : Icc 1 N = Ioc 0 N := by ext c; simp only [mem_Icc,mem_Ioc]; omega
  rw [h]
  exact TwinH2.ReciprocalWeil.gcd_mean_Ioc hv.ne' N
end TwinH2.BFISection8
end
end
section
noncomputable section
open Finset Real
open scoped BigOperators Classical
namespace TwinH2.BFISection8
theorem determinant_fiber (a : ℤ) (ha : a ≠ 0) (K H j b : ℕ)
    (hj : 0 < j) (hb : 0 < b) :
    (∑ k ∈ Icc 1 K, ∑ h ∈ Icc 1 H, ∑ l ∈ Icc 1 H,
      sqrt ((j*b).gcd ((a*(k : ℤ)*((h : ℤ)*b-l*j)).natAbs) : ℝ)) ≤
      (a.natAbs : ℝ)*(j.gcd b : ℝ)*((K : ℝ)*((j*b).divisors.card : ℝ))*
        ((H : ℝ)*(j.divisors.card : ℝ))*((H : ℝ)*(b.divisors.card : ℝ)) := by
  calc
    _ ≤ ∑ k ∈ Icc 1 K, ∑ h ∈ Icc 1 H, ∑ l ∈ Icc 1 H,
        (a.natAbs : ℝ)*(j.gcd b : ℝ)*(k.gcd (j*b) : ℝ)*(h.gcd j : ℝ)*(l.gcd b : ℝ) := by
      gcongr with k _ h _ l _
      exact determinant_sqrt_gcd a ha k h l j b hj hb
    _ = (a.natAbs : ℝ)*(j.gcd b : ℝ)*(∑ k ∈ Icc 1 K, (k.gcd (j*b) : ℝ))*
        (∑ h ∈ Icc 1 H, (h.gcd j : ℝ))*(∑ l ∈ Icc 1 H, (l.gcd b : ℝ)) := by
      simp only [← Finset.mul_sum,← Finset.sum_mul]
    _ ≤ _ := by
      gcongr
      · exact gcd_row_Icc K _ (Nat.mul_pos hj hb)
      · exact gcd_row_Icc H _ hj
      · exact gcd_row_Icc H _ hb
private theorem inv_sqrt_product {j b : ℕ} (hj : 0 < j) (hb : 0 < b) :
    1/sqrt ((j*b : ℕ) : ℝ) ≤ 1/(j : ℝ)+1/(b : ℝ) := by
  have hj' : 0 < (j : ℝ) := Nat.cast_pos.mpr hj
  have hb' : 0 < (b : ℝ) := Nat.cast_pos.mpr hb
  have hmin {u v : ℕ} (hu : 0 < (u : ℝ)) (huv : u ≤ v) :
      1/sqrt ((u*v : ℕ) : ℝ) ≤ 1/(u : ℝ) := by
    apply one_div_le_one_div_of_le hu
    rw [Nat.cast_mul]
    calc (u : ℝ) = sqrt ((u : ℝ)*(u : ℝ)) := (Real.sqrt_mul_self hu.le).symm
         _ ≤ _ := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr huv) hu.le)
  rcases le_total j b with h | h
  · exact (hmin hj' h).trans (le_add_of_nonneg_right (by positivity))
  · rw [Nat.mul_comm]
    exact (hmin hb' h).trans (le_add_of_nonneg_left (by positivity))
theorem denominator_weight_bounds (J : ℕ) (T : ℝ) (hJ : 0 < J) (hT : 1 ≤ T)
    (hdiv : ∀ j ∈ Icc 1 J, (j.divisors.card : ℝ) ≤ T) (hlog : 1+log J ≤ T) :
    (∑ j ∈ Icc 1 J, ∑ b ∈ Icc 1 J, (j.gcd b : ℝ)*sqrt ((j*b : ℕ) : ℝ)) ≤
        2*T^2*(J : ℝ)^3 ∧
    (∑ j ∈ Icc 1 J, ∑ b ∈ Icc 1 J, (j.gcd b : ℝ)/sqrt ((j*b : ℕ) : ℝ)) ≤
        2*T^2*(J : ℝ) := by
  have hT₀ : 0 ≤ T := by linarith
  have hrow (j : ℕ) (hj : j ∈ Icc 1 J) : (∑ b ∈ Icc 1 J, (j.gcd b : ℝ)) ≤ J*T := by
    have r := (gcd_row_Icc J j (mem_Icc.mp hj).1).trans
      (mul_le_mul_of_nonneg_left (hdiv j hj) (Nat.cast_nonneg _))
    simpa only [Nat.gcd_comm] using r
  have hj' : 0 ≤ (J : ℝ) := Nat.cast_nonneg _
  have hone : T ≤ 2*T^2 := by nlinarith only [mul_nonneg hT₀ (sub_nonneg.mpr hT), hT₀]
  constructor
  · calc
      _ ≤ ∑ j ∈ Icc 1 J, (∑ b ∈ Icc 1 J, (j.gcd b : ℝ))*(J : ℝ) := by
        apply sum_le_sum
        intro j hj
        rw [sum_mul]
        apply sum_le_sum
        intro b hb
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        apply Real.sqrt_le_iff.mpr
        refine ⟨hj',?_⟩
        rw [Nat.cast_mul,sq]
        exact mul_le_mul (Nat.cast_le.mpr (mem_Icc.mp hj).2)
          (Nat.cast_le.mpr (mem_Icc.mp hb).2) (Nat.cast_nonneg _) hj'
      _ ≤ ∑ _j ∈ Icc 1 J, (J*T)*(J : ℝ) := by
        exact sum_le_sum (fun j hj => mul_le_mul_of_nonneg_right (hrow j hj) hj')
      _ = T*(J : ℝ)^3 := by simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hone (by positivity)
  · have hs : (∑ j ∈ Icc 1 J, ∑ b ∈ Icc 1 J, (1/(j : ℝ))*(j.gcd b : ℝ)) ≤
        J*T*T := by
      calc
        _ ≤ ∑ j ∈ Icc 1 J, (1/(j : ℝ))*(J*T) := by
          apply sum_le_sum
          intro j hj
          rw [← mul_sum]
          exact mul_le_mul_of_nonneg_left (hrow j hj) (by positivity)
        _ = (∑ j ∈ Icc 1 J, 1/(j : ℝ))*(J*T) := (sum_mul ..).symm
        _ ≤ T*(J*T) := by
          apply mul_le_mul_of_nonneg_right _ (mul_nonneg hj' hT₀)
          apply le_trans _ hlog
          simpa [harmonic_eq_sum_Icc,one_div] using harmonic_le_one_add_log J
        _ = _ := by ring
    have hs' : (∑ j ∈ Icc 1 J, ∑ b ∈ Icc 1 J, (1/(b : ℝ))*(j.gcd b : ℝ)) ≤
        J*T*T := by
      rw [sum_comm]
      simpa only [Nat.gcd_comm] using hs
    calc
      _ ≤ ∑ j ∈ Icc 1 J, ∑ b ∈ Icc 1 J,
          ((1/(j : ℝ))*(j.gcd b : ℝ)+(1/(b : ℝ))*(j.gcd b : ℝ)) := by
        apply sum_le_sum
        intro j hj
        apply sum_le_sum
        intro b hb
        calc _ = (1/sqrt ((j*b : ℕ) : ℝ))*(j.gcd b : ℝ) := by ring
             _ ≤ _ := by
               rw [← add_mul]
               exact mul_le_mul_of_nonneg_right
                 (inv_sqrt_product (mem_Icc.mp hj).1 (mem_Icc.mp hb).1) (Nat.cast_nonneg _)
      _ ≤ J*T*T+J*T*T := by simpa only [sum_add_distrib] using add_le_add hs hs'
      _ = _ := by ring
end TwinH2.BFISection8
end
end
section
noncomputable section
open Finset Real
open scoped BigOperators Classical
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
namespace TwinH2.BFISection8
theorem carrier_sum_fibers (K H J : ℕ) (f : Index → ℝ) :
    (∑ i ∈ carrier K H J, f i) =
      ∑ j ∈ Icc 1 J, ∑ b ∈ Icc 1 J, ∑ k ∈ Icc 1 K, ∑ h ∈ Icc 1 H, ∑ l ∈ Icc 1 H,
        f (k,(h,j),(l,b)) := by
  simp only [carrier,Finset.sum_product]
  simp_rw [sum_comm (s:=Icc 1 H) (t:=Icc 1 J)]
  simp_rw [sum_comm (s:=Icc 1 K) (t:=Icc 1 J)]
theorem denominator_divisor_envelope {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ J : ℕ, 0 < J → ∃ T : ℝ, 1 ≤ T ∧
      (∀ n : ℕ, 0 < n → n ≤ J^2 → (n.divisors.card : ℝ) ≤ T) ∧
      1+log J ≤ T ∧ T^5 = C^5*(J : ℝ)^ε := by
  obtain ⟨C,hC,hcompletion⟩ := divisors_completion_loss (ε:=ε/10) (by linarith)
  refine ⟨C,hC,?_⟩
  intro J hJ
  let T := C*(J : ℝ)^(ε/5)
  have hJ' : 1 ≤ (J : ℝ) := by exact_mod_cast hJ
  have hJ₀ : 0 ≤ (J : ℝ) := Nat.cast_nonneg _
  have hJs : J ≤ J^2 := by rw [sq]; exact Nat.le_mul_of_pos_right _ hJ
  have hbase {n : ℕ} (hn : 0 < n) (hnJ : n ≤ J^2) :
      (n.divisors.card : ℝ)*(3+2*log n) ≤ T := by
    refine (hcompletion n hn).trans (mul_le_mul_of_nonneg_left ?_ hC.le)
    calc
      (n : ℝ)^(ε/10) ≤ ((J : ℝ)^2)^(ε/10) :=
        Real.rpow_le_rpow (Nat.cast_nonneg n) (by exact_mod_cast hnJ) (by linarith)
      _ = (J : ℝ)^(ε/5) := by
        rw [← Real.rpow_natCast_mul hJ₀]
        congr 1
        push_cast
        ring
  have ht (n : ℕ) (hn : 0 < n) (hnJ : n ≤ J^2) : (n.divisors.card : ℝ) ≤ T := by
    have hnlog : 0 ≤ log n := log_nonneg (by exact_mod_cast hn)
    exact (le_mul_of_one_le_right (Nat.cast_nonneg _) (by linarith : 1 ≤ 3+2*log n)).trans
      (hbase hn hnJ)
  have hcard : (1 : ℝ) ≤ J.divisors.card := by
    exact_mod_cast Finset.card_pos.mpr ⟨1,Nat.mem_divisors.mpr ⟨one_dvd J,hJ.ne'⟩⟩
  have hlog : 1+log J ≤ T := by
    have hl := log_nonneg hJ'
    apply le_trans _ (hbase hJ hJs)
    exact (show 1+log J ≤ 3+2*log J by linarith).trans
      (le_mul_of_one_le_left (by linarith) hcard)
  have hT : 1 ≤ T := hcard.trans (ht _ hJ hJs)
  have hTK : T^5 = C^5*(J : ℝ)^ε := by
    dsimp only [T]
    rw [mul_pow,← Real.rpow_mul_natCast hJ₀]
    congr 2
    push_cast
    ring
  exact ⟨T,hT,ht,hlog,hTK⟩
end TwinH2.BFISection8
end
end
section
noncomputable section
open Finset Real
open scoped BigOperators Classical
namespace TwinH2.BFISection8
theorem determinant_carrier_weight (a : ℤ) (ha : a ≠ 0) (K H J : ℕ) {T : ℝ}
    (hT : 0 ≤ T) (hJ : 0 < J)
    (ht : ∀ n : ℕ, 0 < n → n ≤ J^2 → (n.divisors.card : ℝ) ≤ T)
    (w : ℕ → ℕ → ℝ) (hw : ∀ j b, 0 ≤ w j b) :
    (∑ i ∈ carrier K H J, sqrt ((indexZ i).gcd (indexY a i).natAbs : ℝ)*
        w i.2.1.2 i.2.2.2) ≤ (a.natAbs : ℝ)*K*(H : ℝ)^2*T^3*
      (∑ j ∈ Icc 1 J, ∑ b ∈ Icc 1 J, (j.gcd b : ℝ)*w j b) := by
  have hJs : J ≤ J^2 := by rw [sq]; exact Nat.le_mul_of_pos_right _ hJ
  rw [carrier_sum_fibers]
  calc
    _ = ∑ j ∈ Icc 1 J, ∑ b ∈ Icc 1 J, (∑ k ∈ Icc 1 K, ∑ h ∈ Icc 1 H, ∑ l ∈ Icc 1 H,
        sqrt ((j*b).gcd ((a*(k : ℤ)*((h : ℤ)*b-l*j)).natAbs) : ℝ))*w j b := by
      simp only [indexY,indexZ,sum_mul]
    _ ≤ ∑ j ∈ Icc 1 J, ∑ b ∈ Icc 1 J,
        ((a.natAbs : ℝ)*K*(H : ℝ)^2*T^3)*((j.gcd b : ℝ)*w j b) := by
      apply sum_le_sum
      intro j hj
      apply sum_le_sum
      intro b hb
      obtain ⟨hj₀,hj₁⟩ := mem_Icc.mp hj
      obtain ⟨hb₀,hb₁⟩ := mem_Icc.mp hb
      have hJB : j*b ≤ J^2 := (Nat.mul_le_mul hj₁ hb₁).trans_eq (sq J).symm
      have hk := ht _ (Nat.mul_pos hj₀ hb₀) hJB
      have hh := ht j hj₀ (hj₁.trans hJs)
      have hl := ht b hb₀ (hb₁.trans hJs)
      have hw' := hw j b
      calc
        _ ≤ (a.natAbs : ℝ)*(j.gcd b : ℝ)*((K : ℝ)*((j*b).divisors.card : ℝ))*
            ((H : ℝ)*(j.divisors.card : ℝ))*((H : ℝ)*(b.divisors.card : ℝ))*w j b :=
          mul_le_mul_of_nonneg_right (determinant_fiber a ha K H j b hj₀ hb₀) hw'
        _ ≤ (a.natAbs : ℝ)*(j.gcd b : ℝ)*(K*T)*(H*T)*(H*T)*w j b := by gcongr
        _ = _ := by ring
    _ = _ := by simp only [mul_sum]
theorem gcd_weighted_means (a : ℤ) (ha : a ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ A : ℝ, 0 < A ∧ ∀ K H J : ℕ, 0 < K → 0 < H → 0 < J →
      (∑ i ∈ carrier K H J, sqrt ((indexZ i).gcd (indexY a i).natAbs : ℝ)*
        sqrt (indexZ i : ℝ)) ≤ A*(2+(K : ℝ)*H*J)^ε*K*(H : ℝ)^2*(J : ℝ)^3 ∧
      (∑ i ∈ carrier K H J, sqrt ((indexZ i).gcd (indexY a i).natAbs : ℝ)/
        sqrt (indexZ i : ℝ)) ≤ A*(2+(K : ℝ)*H*J)^ε*K*(H : ℝ)^2*(J : ℝ) := by
  obtain ⟨C,hC,hscale⟩ := denominator_divisor_envelope hε
  have ha' : 0 < (a.natAbs : ℝ) := Nat.cast_pos.mpr (Int.natAbs_pos.mpr ha)
  refine ⟨2*(a.natAbs : ℝ)*C^5,by positivity,?_⟩
  intro K H J hK hH hJ
  obtain ⟨T,hT,ht,hlog,hTK⟩ := hscale J hJ
  have hT₀ : 0 ≤ T := zero_le_one.trans hT
  have hJ₀ : 0 ≤ (J : ℝ) := Nat.cast_nonneg _
  have hJs : J ≤ J^2 := by rw [sq]; exact Nat.le_mul_of_pos_right _ hJ
  have hcoef : 0 ≤ (a.natAbs : ℝ)*K*(H : ℝ)^2*T^3 := by positivity
  obtain ⟨hp,hm⟩ := denominator_weight_bounds J T hJ hT
    (fun n hn => ht n (mem_Icc.mp hn).1 ((mem_Icc.mp hn).2.trans hJs)) hlog
  have hK' : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hH' : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have hKH : (1 : ℝ) ≤ K*(H : ℝ) := hH'.trans (le_mul_of_one_le_left (Nat.cast_nonneg H) hK')
  have hwide : (J : ℝ)^ε ≤ (2+(K : ℝ)*H*J)^ε := by
    apply rpow_le_rpow hJ₀ _ hε.le
    have hm' := le_mul_of_one_le_left hJ₀ hKH
    linarith
  have hfinish (p : ℕ) :
      (a.natAbs : ℝ)*K*(H : ℝ)^2*T^3*(2*T^2*(J : ℝ)^p) ≤
      (2*(a.natAbs : ℝ)*C^5)*(2+(K : ℝ)*H*J)^ε*K*(H : ℝ)^2*(J : ℝ)^p := by
    calc
      _ = 2*(a.natAbs : ℝ)*T^5*K*(H : ℝ)^2*(J : ℝ)^p := by ring
      _ = (2*(a.natAbs : ℝ)*C^5)*(J : ℝ)^ε*K*(H : ℝ)^2*(J : ℝ)^p := by rw [hTK]; ring
      _ ≤ _ := by gcongr
  constructor
  · exact (determinant_carrier_weight a ha K H J hT₀ hJ ht
      (fun j b => sqrt ((j*b : ℕ) : ℝ)) (fun _ _ => sqrt_nonneg _)).trans
      ((mul_le_mul_of_nonneg_left hp hcoef).trans (hfinish 3))
  · have h := (determinant_carrier_weight a ha K H J hT₀ hJ ht
      (fun j b => 1/sqrt ((j*b : ℕ) : ℝ)) (fun _ _ => by positivity))
    simpa only [indexZ,one_div,div_eq_mul_inv,one_mul,pow_one] using
      h.trans ((mul_le_mul_of_nonneg_left (by simpa only [one_div,div_eq_mul_inv,one_mul] using hm)
        hcoef).trans (by simpa only [pow_one] using hfinish 1))
end TwinH2.BFISection8
end
end
section
noncomputable section
open Finset Real
open scoped BigOperators Classical
namespace TwinH2.BFISection8
def fourTerms (C D K H J : ℝ) : ℝ :=
  C*D*K*H*J+K*H^2*(D*√D)*J^3+K*H^2*(C*√D)*J+K^2*H^3*J
theorem energy_four_term_bound (a : ℤ) (ha : a ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ A : ℝ, 0 < A ∧ ∀ (U : ℝ), 2 ≤ U → ∀ (C D K H J : ℕ) (α : ℕ → ℕ → ℂ),
      0 < C → 0 < D → 0 < K → 0 < H → 0 < J → (C : ℝ) ≤ U → (D : ℝ) ≤ U →
      (K : ℝ) ≤ U → (H : ℝ) ≤ U → (J : ℝ) ≤ U → (∀ h j, ‖α h j‖ ≤ 1) →
      energy a C D K H J α ≤ A*U^ε*fourTerms C D K H J := by
  obtain ⟨δ,hδ,E,hE,hloss⟩ := common_loss a hε
  obtain ⟨A,hA,hdiag⟩ := diagonal_sum hδ
  obtain ⟨B,hB,hoff⟩ := off_diagonal_finite hδ
  obtain ⟨F,hF,hmean⟩ := gcd_weighted_means a ha hδ
  let V := A+B*F+4*π*a.natAbs
  have hV : 0 < V := by dsimp [V]; positivity
  refine ⟨V*E,mul_pos hV hE,fun U hU C D K H J α hC hD hK hH hJ cU dU kU hU' jU hw => ?_⟩
  obtain ⟨l1,l2,l3⟩ := hloss U hU C D K H J hC hD hJ cU dU kU hU' jU
  obtain ⟨hp,hm⟩ := hmean K H J hK hH hJ
  let X1 := (C : ℝ)*D*K*H*J
  let X2 := (K : ℝ)*(H : ℝ)^2*(D*√(D : ℝ))*(J : ℝ)^3+
    (K : ℝ)*(H : ℝ)^2*(C*√(D : ℝ))*J
  let X3 := (K : ℝ)^2*(H : ℝ)^3*J
  let W := E*U^ε
  have hW : 0 ≤ W := by dsimp [W]; positivity
  have x1 : 0 ≤ X1 := by dsimp [X1]; positivity
  have x2 : 0 ≤ X2 := by dsimp [X2]; positivity
  have x3 : 0 ≤ X3 := by dsimp [X3]; positivity
  have hlD := log_nonneg (show 1 ≤ (D : ℝ) by exact_mod_cast hD)
  have hmon : (D*√(D : ℝ))*plusMoment a K H J+(C*√(D : ℝ))*minusMoment a K H J ≤
      F*(2+(K : ℝ)*H*J)^δ*X2 := by
    apply (add_le_add (mul_le_mul_of_nonneg_left hp (by positivity))
      (mul_le_mul_of_nonneg_left hm (by positivity))).trans_eq
    dsimp [X2]; ring
  have hd' : ‖∑ i ∈ diagonal a K H J, coefficient α i*rect C D (indexZ i) (indexY a i)‖ ≤ A*W*X1 := by
    apply (hdiag a C D K H J α ha hw).trans
    calc
      _ = A*((H : ℝ)*J)^δ*X1 := by dsimp [X1]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left l1 hA.le) x1
  have ho' : ‖∑ i ∈ offDiagonal a K H J, coefficient α i*rect C D (indexZ i) (indexY a i)‖ ≤
      B*F*W*X2 + (4*π*a.natAbs)*W*X3 := by
    apply (hoff a C D K H J α hC hD hw).trans
    apply add_le_add
    · apply (mul_le_mul_of_nonneg_left hmon (by positivity)).trans
      calc
        _ = (B*F)*(((D : ℝ)*(J : ℝ)^2)^δ*((a.natAbs : ℝ)*K*(2*H*J))^δ*
            (2+(K : ℝ)*H*J)^δ*(1+log D))*X2 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left l2 (mul_nonneg hB.le hF.le)) x2
    · calc
        _ = (4*π*a.natAbs)*((1+log C)*(1+log D)*(1+log J))*X3 := by dsimp [X3]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left l3 (by positivity)) x3
  have he0 : 0 ≤ energy a C D K H J α :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have he : (energy a C D K H J α : ℂ) =
      (∑ i ∈ diagonal a K H J, coefficient α i*rect C D (indexZ i) (indexY a i))+
      (∑ i ∈ offDiagonal a K H J, coefficient α i*rect C D (indexZ i) (indexY a i)) := by
    rw [energy_eq_expanded]
    exact (sum_filter_add_sum_filter_not _ _ _).symm
  have eb := (norm_add_le _ _).trans (add_le_add hd' ho')
  rw [← he,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg he0] at eb
  apply eb.trans
  have hv1 : A ≤ V := by dsimp [V]; linarith [mul_nonneg hB.le hF.le,
    show 0 ≤ 4*π*(a.natAbs : ℝ) by positivity]
  have hv2 : B*F ≤ V := by dsimp [V]; linarith [show 0 ≤ 4*π*(a.natAbs : ℝ) by positivity]
  have hv3 : 4*π*(a.natAbs : ℝ) ≤ V := by dsimp [V]; linarith [mul_nonneg hB.le hF.le]
  apply (add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hv1 hW) x1)
    (add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hv2 hW) x2)
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hv3 hW) x3))).trans_eq
  dsimp [X1,X2,X3,W,fourTerms]; ring
end TwinH2.BFISection8
end
end
section
noncomputable section
open Real Finset
open scoped BigOperators Classical
namespace TwinH2.BFISection8
theorem energy_empty (a : ℤ) (C D K H J : ℕ) (α : ℕ → ℕ → ℂ)
    (he : C=0 ∨ D=0 ∨ K=0 ∨ H=0 ∨ J=0) : energy a C D K H J α = 0 := by
  rcases he with rfl | rfl | rfl | rfl | rfl <;> simp [energy]
def physicalEnergy (a : ℤ) (v q r X : ℝ) (α : ℕ → ℕ → ℂ) : ℝ :=
  energy a ⌊4*X^(v+q)⌋₊ ⌊2*X^v⌋₊ ⌊X^(v-r)⌋₊
    ⌊X^(v+2*q+r-1+1/100000)⌋₊ ⌊2*X^q⌋₊ α
end TwinH2.BFISection8
end
end
section
open Finset Real
open scoped BigOperators Classical
namespace TwinH2.CommonModulusLS
noncomputable def commonDyadicCell (R k : ℕ) : Finset ℕ :=
  (Icc 1 R).filter (fun v => Nat.log2 v = k)
theorem common_dyadic_bounds {R k v : ℕ} (hv : v ∈ commonDyadicCell R k) :
    2^k ≤ v ∧ v ≤ 2*(2^k) ∧ 2^k ≤ R := by
  obtain ⟨hv,hk⟩ := mem_filter.mp hv
  have hv0 : 0 < v := (mem_Icc.mp hv).1
  have hlo : 2^k ≤ v := by rw [← hk]; exact Nat.log2_self_le hv0.ne'
  have hhi : v < 2^(k+1) := by rw [← hk]; exact Nat.lt_log2_self
  have he : 2^(k+1) = 2*(2^k) := by ring
  rw [he] at hhi
  exact ⟨hlo,hhi.le,hlo.trans (mem_Icc.mp hv).2⟩
end TwinH2.CommonModulusLS
end
section
noncomputable section
open Filter Finset Real
open scoped BigOperators Classical
open TwinH2.PrimeConditions TwinH2.CommonModulusLS
namespace TwinH2.Dispersion
theorem fg_dyadic_support (T j : ℕ) :
    commonDyadicCell T j ⊆ Ico (2^j) (2*(2^j)) := by
  intro n hn
  have hk := (mem_filter.mp hn).2
  have hh := Nat.lt_log2_self (n:=n)
  rw [hk] at hh
  exact mem_Ico.mpr ⟨(common_dyadic_bounds hn).1,by simpa only [pow_succ, mul_comm] using hh⟩
end TwinH2.Dispersion
end
end
section
noncomputable section
open Real Set Finset Filter
open scoped BigOperators Topology Classical
open TwinH2.PrimeConditions
namespace TwinH2.Dispersion
theorem fg_min_long_data {a b c : ℝ} (hang : h2BoxAngles a b c) :
    39/100 ≤ min b c ∧ min b c ≤ 455/1000 ∧ 0 ≤ a+max b c ∧
      (a+max b c)+min b c=1 := by
  obtain ⟨ha,hA,hb,hc,he⟩ := hang
  rcases le_total b c with h|h
  · rw [min_eq_left h,max_eq_right h]
    exact ⟨hb,by linarith,by linarith,by linarith⟩
  · rw [min_eq_right h,max_eq_left h]
    exact ⟨hc,by linarith,by linarith,by linarith⟩
theorem fg_rotated_actual_logs :
    ∀ᶠ Y : ℝ in atTop, ∀ a b c : ℝ, h2BoxAngles a b c →
      let u := min b c
      ∀ X N R S : ℝ, Y ≤ X → X ≤ 16*Y → Y^u ≤ N → N ≤ 2*Y^u →
        0 < R → R ≤ 2*Y^(542/1000-u) → 0 < S → S ≤ 2*Y^(u-1/1000) →
        |log N/log X-u| ≤ 1/10000 ∧ log R/log X ≤ 542/1000-u+1/10000 ∧
        log S/log X ≤ u-1/1000+1/10000 := by
  filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop (10000*log 16),
    eventually_ge_atTop (16:ℝ)] with Y hlarge hY
  intro a b c hang
  dsimp only
  intro X N R S hXY hX' hN hN' hR hR' hS hS'
  obtain ⟨hu,hU,_,_⟩ := fg_min_long_data hang
  let u := min b c
  change 39/100 ≤ u at hu
  change u ≤ 455/1000 at hU
  have hY0 : 0 < Y := by linarith
  have hX0 := hY0.trans_le hXY
  have hLX : 0 < log X := log_pos (by linarith)
  have hlog := log_le_log hY0 hXY
  have hadd := log_le_log hX0 hX'
  rw [log_mul (by norm_num) hY0.ne'] at hadd
  have hl2 : log (2:ℝ) ≤ log 16 := log_le_log (by norm_num) (by norm_num)
  have ht {T e : ℝ} (hp : 0<T) (he : 0≤e) (hc : T≤2*Y^e) :
      log T/log X ≤ e+1/10000 := by
    have ht' := log_le_log hp hc
    rw [log_mul (by norm_num) (Real.rpow_pos_of_pos hY0 e).ne',log_rpow hY0] at ht'
    apply (div_le_iff₀ hLX).mpr
    linarith only [ht',hl2,hlarge,hlog,mul_le_mul_of_nonneg_left hlog he]
  have hr := ht hR (show 0≤542/1000-u by linarith) hR'
  have hs := ht hS (show 0≤u-1/1000 by linarith) hS'
  have ha : 0 ≤ u := by linarith
  have hvu := ht ((Real.rpow_pos_of_pos hY0 u).trans_le hN) ha hN'
  have hvl : u-1/10000 ≤ log N/log X := by
    apply (le_div_iff₀ hLX).mpr
    have hn := log_le_log (Real.rpow_pos_of_pos hY0 u) hN
    rw [log_rpow hY0] at hn
    linarith only [hn,hadd,hlarge,hlog,mul_le_mul_of_nonneg_left hadd ha,
      mul_le_mul_of_nonneg_right (show u≤1 by linarith) (log_nonneg (by norm_num : (1:ℝ)≤16))]
  exact ⟨abs_le.mpr ⟨by linarith,by linarith⟩,hr,hs⟩
theorem fg_bfi_physical_power_margins :
    ∀ᶠ Y : ℝ in atTop, ∀ a b c : ℝ, h2BoxAngles a b c →
      let u := min b c
      ∀ X N R S : ℝ, Y ≤ X → X ≤ 16*Y → Y^u ≤ N → N ≤ 2*Y^u →
        0 < R → R ≤ 2*Y^(542/1000-u) → 0 < S → S ≤ 2*Y^(u-1/1000) →
        let v := log N/log X
        let q := log R/log X
        let r := log S/log X
        27/10000 ≤ 1-2*v-q ∧ 2725/100000 ≤ 2-5*v/2-4*q-r ∧
        14685/100000 ≤ 2-5*v/2-3*q-r ∧ 8322/10000 ≤ 3-3*v-4*q-r := by
  filter_upwards [fg_rotated_actual_logs] with Y hy
  intro a b c hang
  dsimp only
  intro X N R S hXY hX hN hN' hR hR' hS hS'
  obtain ⟨hv,hr,hs⟩ := hy a b c hang X N R S hXY hX hN hN' hR hR' hS hS'
  obtain ⟨hl,hu,_,_⟩ := fg_min_long_data hang
  obtain ⟨_,hvu⟩ := abs_le.mp hv
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩
end TwinH2.Dispersion
end
end
section
noncomputable section
open Real Finset Filter
open scoped BigOperators Classical
namespace TwinH2.BFISection8
private theorem energy_of_four_margins (a : ℤ) (ha : a ≠ 0) :
    ∃ A : ℝ, 0 < A ∧ ∀ (v q r X : ℝ), 1 ≤ X →
      (v+q ≤ 1 ∧ v ≤ 1 ∧ v-r ≤ 1 ∧ v+2*q+r-1+1/100000 ≤ 1 ∧ q ≤ 1) →
      (27/10000 ≤ 1-2*v-q ∧ 27/10000 ≤ 2-5*v/2-4*q-r ∧
       27/10000 ≤ 2-5*v/2-3*q-r ∧ 27/10000 ≤ 3-3*v-4*q-r) →
      ∀ (C D K H J : ℕ) (α : ℕ → ℕ → ℂ),
      (C : ℝ) ≤ 4*X^(v+q) → (D : ℝ) ≤ 2*X^v → (K : ℝ) ≤ 2*X^(v-r) →
      (H : ℝ) ≤ X^(v+2*q+r-1+1/100000) → (J : ℝ) ≤ 2*X^q →
      (∀ h j, ‖α h j‖ ≤ 1) →
      energy a C D K H J α ≤ A*X^(2*v+3*q-266/100000) := by
  let ε := (1/100000 : ℝ)
  have hε : 0 < ε := by norm_num [ε]
  obtain ⟨A,hA,he⟩ := energy_four_term_bound a ha hε
  refine ⟨A*(4 : ℝ)^ε*(4*65536),by positivity,?_⟩
  intro v q r X hX hsizes hgap C D K H J α cB dB kB hB jB hw
  obtain ⟨hcSize,hvSize,hkSize,hhSize,hqSize⟩ := hsizes
  by_cases hem : C=0 ∨ D=0 ∨ K=0 ∨ H=0 ∨ J=0
  · rw [energy_empty _ _ _ _ _ _ _ hem]
    positivity
  push Not at hem
  obtain ⟨c0,d0,k0,h0,j0⟩ := hem
  let c := v+q
  let k := v-r
  let h := v+2*q+r-1+ε
  let t := 2*v+3*q-267/100000
  have hx := zero_lt_one.trans_le hX
  have pc : ∀ e : ℝ, X^e ≥ 0 := Real.rpow_nonneg hx.le
  have un (e : ℝ) (h' : e ≤ 1) : X^e ≤ X := (Real.rpow_le_rpow_of_exponent_le hX h').trans_eq
    (Real.rpow_one _)
  have c' : (C : ℝ) ≤ 4*X^c := cB
  have d' : (D : ℝ) ≤ 4*X^v := by linarith [pc v]
  have k' : (K : ℝ) ≤ 4*X^k := by dsimp [k]; linarith [pc (v-r)]
  have h' : (H : ℝ) ≤ 4*X^h := by dsimp [h,ε]; linarith [pc (v+2*q+r-1+1/100000)]
  have j' : (J : ℝ) ≤ 4*X^q := by linarith [pc q]
  have h2 : √(D : ℝ) ≤ 2*X^(v/2) := by
    apply Real.sqrt_le_iff.mpr ⟨by positivity,d'.trans_eq ?_⟩
    rw [mul_pow,sq (X^(v/2)),← Real.rpow_add hx,show v/2+v/2=v by ring]
    ring
  have hb (f b : ℝ) (hf : f ≤ t) (hb : b ≤ 65536) :
      b*X^f ≤ 65536*X^t :=
    mul_le_mul hb (Real.rpow_le_rpow_of_exponent_le hX hf) (pc _) (by norm_num)
  obtain ⟨m1,m2,m3,m4⟩ := hgap
  have p1 : (C : ℝ)*D*K*H*J ≤ 65536*X^t := by
    calc
      _ ≤ (4*X^c)*(4*X^v)*(4*X^k)*(4*X^h)*(4*X^q) := by gcongr
      _ = 1024*X^(c+v+k+h+q) := by simp only [Real.rpow_add hx]; ring
      _ ≤ _ := hb _ _ (by dsimp [c,k,h,t,ε]; linarith) (by norm_num)
  have p2 : (K : ℝ)*(H : ℝ)^2*(D*√(D : ℝ))*(J : ℝ)^3 ≤ 65536*X^t := by
    calc
      _ ≤ (4*X^k)*(4*X^h)^2*((4*X^v)*(2*X^(v/2)))*(4*X^q)^3 := by gcongr
      _ = 32768*X^(k+h+h+v+v/2+q+q+q) := by simp only [Real.rpow_add hx]; ring
      _ ≤ _ := hb _ _ (by dsimp [k,h,t,ε]; linarith) (by norm_num)
  have p3 : (K : ℝ)*(H : ℝ)^2*(C*√(D : ℝ))*(J : ℝ) ≤ 65536*X^t := by
    calc
      _ ≤ (4*X^k)*(4*X^h)^2*((4*X^c)*(2*X^(v/2)))*(4*X^q) := by gcongr
      _ = 2048*X^(k+h+h+c+v/2+q) := by simp only [Real.rpow_add hx]; ring
      _ ≤ _ := hb _ _ (by dsimp [k,h,c,t,ε]; linarith) (by norm_num)
  have p4 : (K : ℝ)^2*(H : ℝ)^3*J ≤ 65536*X^t := by
    calc
      _ ≤ (4*X^k)^2*(4*X^h)^3*(4*X^q) := by gcongr
      _ = 4096*X^(k+k+h+h+h+q) := by simp only [Real.rpow_add hx]; ring
      _ ≤ _ := hb _ _ (by dsimp [k,h,t,ε]; linarith) (by norm_num)
  have pf : fourTerms C D K H J ≤ 4*65536*X^t := by
    apply (add_le_add (add_le_add (add_le_add p1 p2) p3) p4).trans_eq
    ring
  have sz {Y e : ℝ} (hy : Y ≤ 4*X^e) (ee : e ≤ 1) : Y ≤ 4*X :=
    hy.trans (mul_le_mul_of_nonneg_left (un _ ee) (by norm_num))
  apply (he (4*X) (by linarith) C D K H J α (Nat.pos_of_ne_zero c0) (Nat.pos_of_ne_zero d0)
    (Nat.pos_of_ne_zero k0) (Nat.pos_of_ne_zero h0) (Nat.pos_of_ne_zero j0)
    (sz c' (by dsimp [c]; linarith)) (sz d' (by linarith)) (sz k' (by dsimp [k]; linarith))
    (sz h' (by dsimp [h,ε]; linarith)) (sz j' (by linarith)) hw).trans
  apply (mul_le_mul_of_nonneg_left pf (by positivity)).trans_eq
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) hx.le]
  calc
    _ = (A*(4 : ℝ)^ε*(4*65536))*(X^ε*X^t) := by ring
    _ = _ := by
      rw [← Real.rpow_add hx]
      congr 2
      dsimp [ε,t]; ring
theorem energy_rounded_after_gcd (A₀ : ℤ) (hA₀ : A₀ ≠ 0) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ Y : ℝ in atTop, ∀ a b c : ℝ, TwinH2.Dispersion.h2BoxAngles a b c →
      let u := min b c
      ∀ X N Q R : ℝ, Y ≤ X → X ≤ 16*Y → Y^u ≤ N → N ≤ 2*Y^u →
        1 ≤ Q → Q ≤ 2*Y^(542/1000-u) → 1 ≤ R → R ≤ 2*Y^(u-1/1000) →
        let v := log N/log X
        let q := log Q/log X
        let r := log R/log X
        ∀ τ : ℝ, 0 ≤ τ → τ ≤ q →
        ∀ α : ℕ → ℕ → ℂ, (∀ h j, ‖α h j‖ ≤ 1) →
          physicalEnergy A₀ v (q-τ) (r+τ) X α ≤ A*X^(2*v+3*(q-τ)-266/100000) := by
  obtain ⟨A,hA,hE⟩ := energy_of_four_margins A₀ hA₀
  refine ⟨A,hA,?_⟩
  filter_upwards [TwinH2.Dispersion.fg_rotated_actual_logs,
    TwinH2.Dispersion.fg_bfi_physical_power_margins,eventually_ge_atTop (2:ℝ)]
    with Y hl hm hY
  intro a b c hang
  dsimp only
  intro X N Q R hYX hX hN hN' hQ hQ' hR hR'
  let v := log N/log X
  let q := log Q/log X
  let r := log R/log X
  intro τ hτ hτq α hw
  have hX1 : 1 ≤ X := by linarith
  have hX0 := zero_lt_one.trans_le hX1
  have hr : 0 ≤ r := div_nonneg (log_nonneg hR) (log_nonneg hX1)
  have hq0 := zero_lt_one.trans_le hQ
  have hr0 := zero_lt_one.trans_le hR
  obtain ⟨hu,_,_,_⟩ := TwinH2.Dispersion.fg_min_long_data hang
  obtain ⟨hvl,hqU,hrU⟩ := hl a b c hang X N Q R hYX hX hN hN' hq0 hQ' hr0 hR'
  obtain ⟨m1,m2,m3,m4⟩ := hm a b c hang X N Q R hYX hX hN hN' hq0 hQ' hr0 hR'
  obtain ⟨hvl',hvu'⟩ := abs_le.mp hvl
  have hvU := (TwinH2.Dispersion.fg_min_long_data hang).2.1
  change q ≤ _ at hqU
  change r ≤ _ at hrU
  change v-_ ≤ _ at hvu'
  change τ ≤ q at hτq
  change _ ≤ 1-2*v-q at m1
  change _ ≤ 2-5*v/2-4*q-r at m2
  change _ ≤ 2-5*v/2-3*q-r at m3
  change _ ≤ 3-3*v-4*q-r at m4
  change physicalEnergy A₀ v (q-τ) (r+τ) X α ≤ _
  apply hE v (q-τ) (r+τ) X hX1
  · exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
  · exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · exact Nat.floor_le (by positivity)
  · exact Nat.floor_le (by positivity)
  · exact (Nat.floor_le (Real.rpow_nonneg hX0.le _)).trans
      (by linarith [Real.rpow_nonneg hX0.le (v-(r+τ))])
  · exact Nat.floor_le (by positivity)
  · exact Nat.floor_le (by positivity)
  · exact hw
end TwinH2.BFISection8
end
end
section
noncomputable section
open Real Finset Filter
open scoped BigOperators Classical
namespace TwinH2.BFISection8
theorem rotated_cell_energy (A₀ : ℤ) (hA₀ : A₀ ≠ 0) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ Y : ℝ in atTop, ∀ a b c : ℝ, Dispersion.h2BoxAngles a b c →
      let u := min b c
      let N := Y^u
      let M := Y^(1-u)
      ∀ Q R : ℝ, 1 ≤ Q → Q ≤ 2*Y^(542/1000-u) → 1 ≤ R → R ≤ 2*Y^(u-1/1000) →
      ∀ t : ℕ, 0<t → (t:ℝ)≤Q → ∀ α : ℕ → ℕ → ℂ, (∀ h j, ‖α h j‖ ≤ 1) →
        energy A₀ ⌊4*N*(Q/t)⌋₊ ⌊2*N⌋₊ ⌊N/(R*t)⌋₊
          ⌊Y^(1/100000:ℝ)*Q^2*R/(M*t)⌋₊ ⌊2*(Q/t)⌋₊ α ≤
          A*(N^2*(Q/t)^3)/Y^(266/100000:ℝ) := by
  obtain ⟨A,hA,hE⟩ := energy_rounded_after_gcd A₀ hA₀
  refine ⟨A,hA,?_⟩
  filter_upwards [hE,eventually_ge_atTop (2:ℝ)] with Y he hY
  intro a b c hang
  let u := min b c
  let N := Y^u
  let M := Y^(1-u)
  dsimp only
  intro Q R hQ hQ' hR hR' t ht htQ α hα
  have hY1 : 1<Y := by linarith
  have hy := zero_lt_one.trans hY1
  have hL := log_pos hY1
  have ht' : 0<(t:ℝ) := by exact_mod_cast ht
  have hQ0 := zero_lt_one.trans_le hQ
  have hR0 := zero_lt_one.trans_le hR
  have hN : 0<N := rpow_pos_of_pos hy u
  let q := log Q/log Y
  let r := log R/log Y
  let τ := log (t:ℝ)/log Y
  let q' := q-τ
  let r' := r+τ
  have hτ : 0≤τ := div_nonneg (log_nonneg (by exact_mod_cast ht)) hL.le
  have hτq : τ≤q := div_le_div_of_nonneg_right (log_le_log ht' htQ) hL.le
  have vId : log N/log Y=u := by
    dsimp [N]
    rw [log_rpow hy]
    field_simp
  have hp (x : ℝ) (hx : 0<x) : Y^(log x/log Y)=x := by
    rw [rpow_def_of_pos hy,show log Y*(log x/log Y)=log x by field_simp,exp_log hx]
  have hq : Y^q'=Q/t := by
    dsimp only [q',q,τ]
    rw [rpow_sub hy,hp _ hQ0,hp _ ht']
  have hr : Y^r'=R*t := by
    dsimp only [r',r,τ]
    rw [rpow_add hy,hp _ hR0,hp _ ht']
  have hb := he a b c hang Y N Q R le_rfl (by linarith) le_rfl (by linarith only [hN])
    hQ hQ' hR hR' τ hτ hτq α hα
  change physicalEnergy A₀ (log N/log Y) q' r' Y α ≤ A*Y^(2*(log N/log Y)+3*q'-266/100000) at hb
  rw [vId] at hb
  have cId : 4*Y^(u+q')=4*N*(Q/t) := by rw [rpow_add hy,hq]; ring
  have kId : Y^(u-r')=N/(R*t) := by rw [rpow_sub hy,hr]
  have hId : Y^(u+2*q'+r'-1+1/100000)=Y^(1/100000:ℝ)*Q^2*R/(M*t) := by
    rw [show u+2*q'+r'-1+1/100000=1/100000+q'+q'+r'-(1-u) by ring,
      rpow_sub hy,rpow_add hy,rpow_add hy,rpow_add hy,hq,hr]
    dsimp only [M]
    field_simp
  have boundId : Y^(2*u+3*q'-266/100000)=N^2*(Q/t)^3/Y^(266/100000:ℝ) := by
    rw [show 2*u+3*q'-266/100000=u+u+q'+q'+q'-266/100000 by ring,
      rpow_sub hy,rpow_add hy,rpow_add hy,rpow_add hy,rpow_add hy,hq]
    dsimp only [N]
    ring
  unfold physicalEnergy at hb
  rw [cId,kId,hId,hq,boundId] at hb
  exact hb.trans_eq (by ring)
end TwinH2.BFISection8
end
end
section
noncomputable section
open Finset Real Filter
open scoped BigOperators Classical
open TwinH2.PrimeConditions
namespace TwinH2.Dispersion
theorem fg_rotated_moduli_below_prime :
    ∀ᶠ Y : ℝ in atTop, ∀ a b c : ℝ, h2BoxAngles a b c →
      let u := min b c
      ∀ n ∈ boxPrimes (Y^u), ∀ k : ℕ, 0 < k →
        ((k:ℝ) ≤ 2*Y^(542/1000-u) ∨ (k:ℝ) ≤ 2*Y^(u-1/1000)) →
        k < n ∧ n.Coprime k := by
  filter_upwards [(tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/1000)).eventually_ge_atTop 2,
    eventually_ge_atTop (1:ℝ)] with Y hgap hY
  intro a b c hang
  let u := min b c
  have hu : 39/100 ≤ u := (fg_min_long_data hang).1
  have hY0 := zero_lt_one.trans_le hY
  have hsmall : Y^(542/1000-u) ≤ Y^(u-1/1000) :=
    Real.rpow_le_rpow_of_exponent_le hY (by linarith)
  have hsep : 2*Y^(u-1/1000) ≤ Y^u := by
    calc
      _ ≤ Y^(1/1000:ℝ)*Y^(u-1/1000) :=
        mul_le_mul_of_nonneg_right hgap (Real.rpow_nonneg hY0.le _)
      _ = _ := by rw [← Real.rpow_add hY0]; congr 1; ring
  dsimp only
  intro n hn k hk hsize
  obtain ⟨hnp,hnlo,_⟩ := mem_boxPrimes_data (Real.rpow_nonneg hY0.le _) hn
  have hkn : k < n := by
    have hkr : (k:ℝ) ≤ 2*Y^(u-1/1000) := hsize.elim
      (fun hs => hs.trans (mul_le_mul_of_nonneg_left hsmall (by norm_num))) id
    exact_mod_cast lt_of_le_of_lt (hkr.trans hsep) hnlo
  exact ⟨hkn,hnp.coprime_iff_not_dvd.mpr (fun h => hkn.not_ge (Nat.le_of_dvd hk h))⟩
theorem fg_rotated_prime_modulus_injective :
    ∀ᶠ Y : ℝ in atTop, ∀ a b c : ℝ, h2BoxAngles a b c →
      let u := min b c
      ∀ U : Finset ℕ, (∀ q ∈ U, 0 < q ∧ (q:ℝ) ≤ 2*Y^(542/1000-u)) →
        Set.InjOn (fun x : ℕ×ℕ => x.1*x.2) ((boxPrimes (Y^u)).product U) := by
  filter_upwards [fg_rotated_moduli_below_prime,eventually_ge_atTop (1:ℝ)] with Y hsep hY
  intro a b c hang
  dsimp only
  intro U hU x hx y hy he
  change x.1*x.2=y.1*y.2 at he
  obtain ⟨hxn,hxq⟩ := mem_product.mp hx
  obtain ⟨hyn,hyq⟩ := mem_product.mp hy
  have hp := (mem_boxPrimes_data (Real.rpow_nonneg (zero_le_one.trans hY) _) hxn).1
  have hp' := (mem_boxPrimes_data (Real.rpow_nonneg (zero_le_one.trans hY) _) hyn).1
  have hd : x.1 ∣ y.1*y.2 := by rw [← he]; exact dvd_mul_right _ _
  have hxy : x.1=y.1 := by
    rcases hp.dvd_mul.mp hd with h | h
    · exact (Nat.prime_dvd_prime_iff_eq hp hp').mp h
    · have hc := (hsep a b c hang x.1 hxn y.2 (hU _ hyq).1 (Or.inl (hU _ hyq).2)).2
      exact (hp.coprime_iff_not_dvd.mp hc h).elim
  apply Prod.ext hxy
  rw [← hxy] at he
  exact Nat.eq_of_mul_eq_mul_left hp.pos he
end TwinH2.Dispersion
end
end
section
noncomputable section
open Finset Filter
open scoped BigOperators Classical
namespace TwinH2.BFISection8
structure ShiftRow where
  p : ℕ
  s : ℕ
  d : ℕ
  r : ℕ
  k : ℕ
deriving DecidableEq
theorem ShiftRow.ext {x y : ShiftRow}
    (hp : x.p = y.p) (hs : x.s = y.s) (hd : x.d = y.d) (hr : x.r = y.r) (hk : x.k = y.k) :
    x = y := by
  cases x
  cases y
  simp_all
def shiftAt (forward : Bool) (t : ℕ) (x : ShiftRow) : Prop :=
  if forward then x.d = x.p+x.r*(t*x.k) else x.p = x.d+x.r*(t*x.k)
private def address (x : ShiftRow) : ℕ × ℕ × ℕ := (x.p*x.s,x.d,x.k)
def bfiRowValue (A : ℤ) (H J : ℕ) (α : ℕ → ℕ → ℂ) (c d k : ℕ) : ℂ :=
  ∑ y ∈ Icc 1 H ×ˢ Icc 1 J, α y.1 y.2 * atom A c d k y
private theorem address_inj {P U : Finset ℕ} (O : Finset ShiftRow) (t : ℕ) (ht : 0<t)
    (forward : Bool) (hi : Set.InjOn (fun x : ℕ×ℕ => x.1*x.2) (P.product U))
    (hO : ∀ x ∈ O, x.p ∈ P ∧ x.s ∈ U ∧ 0<x.k ∧ shiftAt forward t x) :
    Set.InjOn address O := by
  intro x hx y hy he
  obtain ⟨hp,hs,hk,hxshift⟩ := hO x hx
  obtain ⟨hp',hs',_,hyshift⟩ := hO y hy
  have hc : x.p*x.s=y.p*y.s := congrArg Prod.fst he
  have hdk : (x.d,x.k)=(y.d,y.k) := congrArg Prod.snd he
  have hd := congrArg Prod.fst hdk
  have hke := congrArg Prod.snd hdk
  have hps : (x.p,x.s)=(y.p,y.s) := hi (mem_product.mpr ⟨hp,hs⟩) (mem_product.mpr ⟨hp',hs'⟩) hc
  obtain ⟨hpe,hse⟩ := Prod.mk.inj hps
  change x.d=y.d at hd
  change x.k=y.k at hke
  have hrr : x.r*(t*x.k)=y.r*(t*x.k) := by
    unfold shiftAt at hxshift hyshift
    rw [← hd,← hpe,← hke] at hyshift
    cases forward <;> simp only [Bool.false_eq_true,if_false,if_true] at hxshift hyshift <;> omega
  exact ShiftRow.ext hpe hse hd (Nat.eq_of_mul_eq_mul_right (Nat.mul_pos ht hk) hrr) hke
theorem outer_cauchy_to_energy (A : ℤ) (C D K H J : ℕ) (O : Finset ShiftRow)
    (P U : Finset ℕ) (t : ℕ) (ht : 0<t) (forward : Bool)
    (hi : Set.InjOn (fun x : ℕ×ℕ => x.1*x.2) (P.product U))
    (hO : ∀ x ∈ O, x.p ∈ P ∧ x.s ∈ U ∧ shiftAt forward t x ∧
      x.p*x.s ∈ Icc 1 C ∧ x.d ∈ Icc 1 D ∧ x.k ∈ Icc 1 K)
    (W : ShiftRow → ℂ) (α : ℕ → ℕ → ℂ) :
    ‖∑ x ∈ O, W x*bfiRowValue A H J α (x.p*x.s) x.d x.k‖^2 ≤
      (∑ x ∈ O, ‖W x‖^2)*energy A C D K H J α := by
  let F := fun z : ℕ×ℕ×ℕ => bfiRowValue A H J α z.1 z.2.1 z.2.2
  let T := Icc 1 C ×ˢ (Icc 1 D ×ˢ Icc 1 K)
  have hinj := address_inj O t ht forward hi (fun x hx => by
    obtain ⟨hp,hs,hm,_,_,hk⟩ := hO x hx
    exact ⟨hp,hs,(mem_Icc.mp hk).1,hm⟩)
  have hsub : O.image address ⊆ T := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    obtain ⟨_,_,_,hc,hd,hk⟩ := hO x hx
    exact mem_product.mpr ⟨hc,mem_product.mpr ⟨hd,hk⟩⟩
  have hrow : (∑ x ∈ O, ‖F (address x)‖^2) ≤ energy A C D K H J α := by
    calc
      _ = ∑ z ∈ O.image address, ‖F z‖^2 := (sum_image hinj).symm
      _ ≤ ∑ z ∈ T, ‖F z‖^2 := sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)
      _ = _ := by
        calc
          _ = ∑ c ∈ Icc 1 C, ∑ z ∈ Icc 1 D ×ˢ Icc 1 K, ‖F (c,z)‖^2 :=
            sum_product' (Icc 1 C) (Icc 1 D ×ˢ Icc 1 K) (fun c z => ‖F (c,z)‖^2)
          _ = _ := sum_congr rfl (fun c _ =>
            sum_product' (Icc 1 D) (Icc 1 K) (fun d k => ‖F (c,d,k)‖^2))
  have hnorm := norm_sum_le O (fun x => W x * F (address x))
  simp only [norm_mul] at hnorm
  exact ((pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans
    (sum_mul_sq_le_sq_mul_sq O (fun x => ‖W x‖) (fun x => ‖F (address x)‖))).trans
      (mul_le_mul_of_nonneg_left hrow (sum_nonneg (fun _ _ => sq_nonneg _)))
theorem shift_rows_card (O : Finset ShiftRow) (t : ℕ) (forward : Bool)
    (P U V B : Finset ℕ) (hO : ∀ x ∈ O, x.p ∈ P ∧ x.s ∈ U ∧ x.r ∈ V ∧ x.k ∈ B ∧
      shiftAt forward t x) :
    O.card ≤ P.card*U.card*(V.card*B.card) := by
  let F := fun x : ShiftRow => ((x.p,x.s),(x.r,x.k))
  have hinj : Set.InjOn F O := by
    intro x hx y hy he
    obtain ⟨hp,hs⟩ := Prod.mk.inj (congrArg Prod.fst he)
    obtain ⟨hr,hk⟩ := Prod.mk.inj (congrArg Prod.snd he)
    change x.p=y.p at hp
    change x.s=y.s at hs
    change x.r=y.r at hr
    change x.k=y.k at hk
    obtain ⟨_,_,_,_,hx'⟩ := hO x hx
    obtain ⟨_,_,_,_,hy'⟩ := hO y hy
    unfold shiftAt at hx' hy'
    rw [← hp,← hr,← hk] at hy'
    have hd : x.d=y.d := by
      cases forward <;> simp only [Bool.false_eq_true,if_false,if_true] at hx' hy' <;> omega
    exact ShiftRow.ext hp hs hd hr hk
  have hsub : O.image F ⊆ (P ×ˢ U) ×ˢ (V ×ˢ B) := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    obtain ⟨hp,hs,hr,hk,_⟩ := hO x hx
    exact mem_product.mpr ⟨mem_product.mpr ⟨hp,hs⟩,mem_product.mpr ⟨hr,hk⟩⟩
  calc
    _ = (O.image F).card := (card_image_of_injOn hinj).symm
    _ ≤ _ := (card_le_card hsub).trans_eq (by simp only [card_product])
end TwinH2.BFISection8
end
end
section
noncomputable section
open Finset Real
open scoped BigOperators Classical
open TwinH2.PrimeConditions
namespace TwinH2.BFISection8
private theorem positive_card_le {U : Finset ℕ} {B : ℝ} (hB : 0≤B)
    (hU : ∀ j ∈ U, 0<j ∧ (j:ℝ)≤B) : (U.card:ℝ)≤B := by
  have hsub : U ⊆ Icc 1 ⌊B⌋₊ := fun j hj => mem_Icc.mpr
    ⟨(hU _ hj).1,Nat.le_floor (hU _ hj).2⟩
  have hcard : U.card ≤ ⌊B⌋₊ := by simpa using card_le_card hsub
  exact (Nat.cast_le.mpr hcard).trans (Nat.floor_le hB)
theorem shift_support (N Q R : ℝ) (hN : 0<N) (hQ : 0<Q) (hR : 0<R)
    (t : ℕ) (ht : 0<t) (U V : Finset ℕ)
    (hU : ∀ j ∈ U, 0<j ∧ (j:ℝ)≤Q/t)
    (hV : ∀ r ∈ V, R≤(r:ℝ) ∧ (r:ℝ)≤2*R)
    (O : Finset ShiftRow) (forward : Bool)
    (hO : ∀ x ∈ O, x.p ∈ boxPrimes N ∧ x.d ∈ boxPrimes N ∧ x.s ∈ U ∧ x.r ∈ V ∧
      0<x.k ∧ shiftAt forward t x) :
    (∀ x ∈ O, x.p*x.s ∈ Icc 1 ⌊4*N*(Q/t)⌋₊ ∧ x.d ∈ Icc 1 ⌊2*N⌋₊ ∧
      x.k ∈ Icc 1 ⌊N/(R*t)⌋₊) ∧ (O.card:ℝ) ≤ 4*N^2*Q/(t:ℝ)^2 := by
  have ht' : 0<(t:ℝ) := by exact_mod_cast ht
  have hQt := div_pos hQ ht'
  have hRt := mul_pos hR ht'
  have bounds (x : ShiftRow) (hx : x ∈ O) :
      x.p*x.s ∈ Icc 1 ⌊4*N*(Q/t)⌋₊ ∧ x.d ∈ Icc 1 ⌊2*N⌋₊ ∧ x.k ∈ Icc 1 ⌊N/(R*t)⌋₊ := by
    obtain ⟨hp,hd,hs,hr,hk,hshift⟩ := hO x hx
    obtain ⟨hpp,hpL,hpU⟩ := mem_boxPrimes_data hN.le hp
    obtain ⟨hdp,hdL,hdU⟩ := mem_boxPrimes_data hN.le hd
    obtain ⟨hs0,hsU⟩ := hU x.s hs
    have hstep : (x.r:ℝ)*(t*x.k) ≤ N := by
      cases forward
      · simp only [shiftAt,Bool.false_eq_true,if_false] at hshift
        have hz := congrArg (fun n : ℕ => (n:ℝ)) hshift
        push_cast at hz
        linarith only [hz,hdL,hpU]
      · simp only [shiftAt,if_true] at hshift
        have hz := congrArg (fun n : ℕ => (n:ℝ)) hshift
        push_cast at hz
        linarith only [hz,hpL,hdU]
    have hkU : (x.k:ℝ) ≤ N/(R*t) := by
      apply (le_div_iff₀ hRt).mpr
      calc
        _ = R*(t*x.k) := by ring
        _ ≤ (x.r:ℝ)*(t*x.k) :=
          mul_le_mul_of_nonneg_right (hV _ hr).1 (by positivity)
        _ ≤ N := hstep
    refine ⟨mem_Icc.mpr ⟨Nat.mul_pos hpp.pos hs0,Nat.le_floor ?_⟩,
      mem_Icc.mpr ⟨hdp.pos,Nat.le_floor hdU⟩,mem_Icc.mpr ⟨hk,Nat.le_floor hkU⟩⟩
    rw [Nat.cast_mul]
    exact mul_le_mul (hpU.trans (by linarith)) hsU (Nat.cast_nonneg _) (by positivity)
  refine ⟨bounds,?_⟩
  let B := Icc 1 ⌊N/(R*t)⌋₊
  have hcard := shift_rows_card O t forward (boxPrimes N) U V B (fun x hx => by
    obtain ⟨hp,_,hs,hr,_,hf⟩ := hO x hx
    exact ⟨hp,hs,hr,(bounds x hx).2.2,hf⟩)
  have hP := TwinH2.boxPrimes_card_le_twice hN.le
  have hS := positive_card_le hQt.le hU
  have hV' : (V.card:ℝ)≤2*R := positive_card_le (by positivity) (fun r hr =>
    ⟨Nat.cast_pos.mp (hR.trans_le (hV _ hr).1),(hV _ hr).2⟩)
  have hB : (B.card:ℝ) ≤ N/(R*t) := by
    simpa [B] using Nat.floor_le (div_nonneg hN.le hRt.le)
  have hc := (Nat.cast_le (α:=ℝ)).mpr hcard
  push_cast at hc
  apply hc.trans
  calc
    _ ≤ (2*N)*(Q/t)*((2*R)*(N/(R*t))) := by gcongr
    _ = _ := by field_simp; ring
end TwinH2.BFISection8
end
end
section
noncomputable section
open Finset Real MeasureTheory Filter
open scoped BigOperators Classical
namespace TwinH2.BFISection8
private theorem price_from_square {Z A N Q R t S : ℝ} (hA : 0≤A) (hN : 0<N)
    (hQ : 0<Q) (hR : 0<R) (ht : 1≤t) (hS : 0<S) (hZ : 0≤Z)
    (h : Z^2 ≤ (4*N^2*Q/t^2)*(2*R)^2*(A*(N^2*(Q/t)^3)/S^2)) :
    Z ≤ 4*(A+1)*R*N^2*Q^2/(t^2*S) := by
  have ht0 := zero_lt_one.trans_le ht
  have htp : t^2 ≤ t^3 := pow_le_pow_right₀ ht (by decide : 2≤3)
  have hq' : (Q/t)^3 ≤ Q^3/t^2 := by
    rw [div_pow]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) htp
  have hA' : A ≤ (A+1)^2 := by nlinarith only [hA,sq_nonneg A]
  have hsq : Z^2 ≤ (4*(A+1)*R*N^2*Q^2/(t^2*S))^2 := by
    apply h.trans
    calc
      _ ≤ (4*N^2*Q/t^2)*(2*R)^2*((A+1)^2*(N^2*(Q^3/t^2))/S^2) := by gcongr
      _ = _ := by ring
  have hs := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq hZ,Real.sqrt_sq (by positivity)] at hs
theorem rotated_cell_integral (A₀ : ℤ) (hA₀ : A₀ ≠ 0) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ Y : ℝ in atTop, ∀ a b c : ℝ, Dispersion.h2BoxAngles a b c →
      let u := min b c
      let N := Y^u
      let M := Y^(1-u)
      ∀ Q R : ℝ, 1 ≤ Q → Q ≤ 2*Y^(542/1000-u) → 1 ≤ R → R ≤ 2*Y^(u-1/1000) →
      ∀ t : ℕ, 0<t → (t:ℝ)≤Q → ∀ U V : Finset ℕ,
      (∀ j ∈ U, 0 < j ∧ (j:ℝ)≤Q/t) → (∀ r ∈ V, R≤(r:ℝ) ∧ (r:ℝ)≤2*R) →
      ∀ (O : Finset ShiftRow) (forward : Bool),
      (∀ x ∈ O, x.p ∈ boxPrimes N ∧ x.d ∈ boxPrimes N ∧ x.s ∈ U ∧ x.r ∈ V ∧
        0<x.k ∧ shiftAt forward t x) →
      ∀ (W : ℝ → ShiftRow → ℂ) (α : ℝ → ℕ → ℕ → ℂ),
      (∀ ξ x, x ∈ O → ‖W ξ x‖≤2*R) → (∀ ξ h j, ‖α ξ h j‖≤1) →
      ‖(2*(t:ℝ)/Q) • ∫ ξ in Set.Icc 0 (10*M/(R*Q)), ∑ x ∈ O,
          W ξ x*bfiRowValue A₀ ⌊Y^(1/100000:ℝ)*Q^2*R/(M*t)⌋₊ ⌊2*(Q/t)⌋₊
            (α ξ) (x.p*x.s) x.d x.k‖ ≤
        B*Y^(1+u)/((t:ℝ)*Y^(133/100000:ℝ)) := by
  obtain ⟨A,hA,hE⟩ := rotated_cell_energy A₀ hA₀
  refine ⟨80*(A+1),by positivity,?_⟩
  filter_upwards [hE,Dispersion.fg_rotated_prime_modulus_injective,
    eventually_ge_atTop (1:ℝ)] with Y he hi hY
  intro a b c hang
  dsimp only
  intro Q R hQ hQ' hR hR' t ht htQ U V hU hV O forward hO W α hW hα
  let u := min b c
  let N := Y^u
  let M := Y^(1-u)
  let S := Y^(133/100000:ℝ)
  let P := boxPrimes N
  let H := ⌊Y^(1/100000:ℝ)*Q^2*R/(M*t)⌋₊
  let J := ⌊2*(Q/t)⌋₊
  let F := fun ξ : ℝ => ∑ x ∈ O, W ξ x*bfiRowValue A₀ H J (α ξ) (x.p*x.s) x.d x.k
  have hy := zero_lt_one.trans_le hY
  have hN : 0<N := rpow_pos_of_pos hy _
  have hM : 0<M := rpow_pos_of_pos hy _
  have hS : 0<S := rpow_pos_of_pos hy _
  have hQ0 := zero_lt_one.trans_le hQ
  have hR0 := zero_lt_one.trans_le hR
  have ht1 : 1≤(t:ℝ) := by exact_mod_cast ht
  have ht0 := zero_lt_one.trans_le ht1
  have hYS : Y^(266/100000:ℝ)=S^2 := by
    dsimp only [S]
    rw [sq,← rpow_add hy]
    congr 1
    ring
  have hMN : M*N^2=Y^(1+u) := by
    dsimp only [M,N]
    rw [sq,← rpow_add hy,← rpow_add hy]
    congr 1
    ring
  have hinj := hi a b c hang U (fun i hi' =>
    ⟨(hU i hi').1,((hU i hi').2.trans (div_le_self hQ0.le ht1)).trans hQ'⟩)
  obtain ⟨hb,hcard⟩ := shift_support N Q R hN hQ0 hR0 t ht U V hU hV O forward hO
  have hpoint (ξ : ℝ) : ‖F ξ‖ ≤ 4*(A+1)*R*N^2*Q^2/((t:ℝ)^2*S) := by
    let E := energy A₀ ⌊4*N*(Q/t)⌋₊ ⌊2*N⌋₊ ⌊N/(R*t)⌋₊ H J (α ξ)
    have hE0 : 0≤E :=
      sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
    have hEb := he a b c hang Q R hQ hQ' hR hR' t ht htQ (α ξ) (hα ξ)
    change E ≤ A*(N^2*(Q/t)^3)/Y^(266/100000:ℝ) at hEb
    rw [hYS] at hEb
    have hsum := outer_cauchy_to_energy A₀ ⌊4*N*(Q/t)⌋₊ ⌊2*N⌋₊ ⌊N/(R*t)⌋₊ H J
      O P U t ht forward hinj (fun x hx => by
        obtain ⟨hxp,_,hxs,_,_,hxf⟩ := hO x hx
        exact ⟨hxp,hxs,hxf,hb x hx⟩) (W ξ) (α ξ)
    have hw : (∑ x ∈ O, ‖W ξ x‖^2) ≤ (4*N^2*Q/(t:ℝ)^2)*(2*R)^2 := by
      calc
        _ ≤ ∑ _x ∈ O, (2*R)^2 := sum_le_sum (fun x hx =>
          pow_le_pow_left₀ (norm_nonneg _) (hW ξ x hx) 2)
        _ = (O.card:ℝ)*(2*R)^2 := by simp
        _ ≤ _ := mul_le_mul_of_nonneg_right hcard (sq_nonneg _)
    exact price_from_square hA.le hN hQ0 hR0 ht1 hS (norm_nonneg _)
      (hsum.trans (mul_le_mul hw hEb hE0 (by positivity)))
  let L := 10*M/(R*Q)
  have hL : 0≤L := by dsimp only [L]; positivity
  have hbI := norm_setIntegral_le_of_norm_le_const (μ:=volume) (f:=F)
    (s:=Set.Icc 0 L) (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)
    (fun ξ _ => hpoint ξ)
  rw [Real.volume_real_Icc_of_le hL,sub_zero] at hbI
  change ‖(2*(t:ℝ)/Q) • ∫ ξ in Set.Icc 0 L, F ξ‖ ≤ _
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (show 0≤2*(t:ℝ)/Q by positivity)]
  apply (mul_le_mul_of_nonneg_left hbI (by positivity)).trans_eq
  change _ = 80*(A+1)*Y^(1+u)/((t:ℝ)*S)
  rw [← hMN]
  dsimp only [L]
  field_simp
  <;> ring
end TwinH2.BFISection8
end
end
section
noncomputable section
open scoped FourierTransform
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
def dyadicPoissonTail (t x : ℝ) (H : ℕ) (h : ℤ) : ℂ :=
  if h.natAbs ≤ H then 0 else dyadicCutoffPoissonRemainder t x h
theorem dyadicPoissonTail_uniform (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 < t → ∀ x : ℝ, ∀ H : ℕ,
      Summable (fun h : ℤ ↦ ‖dyadicPoissonTail t x H h‖) ∧
        ‖∑' h : ℤ, dyadicPoissonTail t x H h‖ ≤ C / (1 + t * H) ^ k := by
  obtain ⟨C, hC, hdecay⟩ :=
    schwartz_norm_le_rapidDecay (𝓕 dyadicCutoffSchwartz) (k + 2)
  refine ⟨2 * C, by positivity, fun t ht x H ↦ ?_⟩
  obtain ⟨hs, hb⟩ := poissonNonzeroDecay_summable_tsum_le ht
  have hp (h : ℤ) :
      ‖dyadicPoissonTail t x H h‖ ≤
        (C / (1 + t * H) ^ k) * poissonNonzeroDecay t h := by
    by_cases hh : h.natAbs ≤ H
    · simp only [dyadicPoissonTail, if_pos hh, norm_zero]
      unfold poissonNonzeroDecay
      split_ifs <;> positivity
    · have hne : h ≠ 0 := by intro hz; subst h; simp at hh
      have hH : (H : ℝ) ≤ |(h : ℝ)| := by
        have hi : (H : ℤ) ≤ |h| := by
          rw [← Int.natCast_natAbs]
          exact_mod_cast (Nat.le_of_lt (Nat.lt_of_not_ge hh))
        exact_mod_cast hi
      have hbase : 1 + t * (H : ℝ) ≤ 1 + |t * (h : ℝ)| := by
        rw [abs_mul, abs_of_pos ht]
        exact add_le_add_right (mul_le_mul_of_nonneg_left hH ht.le) 1
      have hpow : (1 + t * (H : ℝ)) ^ k ≤ (1 + |t * (h : ℝ)|) ^ k :=
        pow_le_pow_left₀ (by positivity) hbase k
      simp only [dyadicPoissonTail, if_neg hh, dyadicCutoffPoissonRemainder,
        if_neg hne, norm_mul, norm_smul, Real.norm_eq_abs, abs_of_pos ht,
        fourier_apply, Circle.norm_coe, mul_one, poissonNonzeroDecay]
      calc
        _ ≤ t * (C / (1 + |t * (h : ℝ)|) ^ (k + 2)) :=
          mul_le_mul_of_nonneg_left (hdecay (t * h)) ht.le
        _ = (C * t / (1 + |t * (h : ℝ)|) ^ 2) /
            (1 + |t * (h : ℝ)|) ^ k := by
          simp only [pow_add, div_eq_mul_inv, mul_inv_rev]
          ring
        _ ≤ (C * t / (1 + |t * (h : ℝ)|) ^ 2) / (1 + t * H) ^ k :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hpow
        _ = _ := by ring
  have hn : Summable (fun h : ℤ ↦ ‖dyadicPoissonTail t x H h‖) :=
    (hs.mul_left (C / (1 + t * H) ^ k)).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) hp
  refine ⟨hn, (norm_tsum_le_tsum_norm hn).trans ?_⟩
  calc
    _ ≤ ∑' h : ℤ, (C / (1 + t * H) ^ k) * poissonNonzeroDecay t h :=
      hn.tsum_le_tsum hp (hs.mul_left _)
    _ = (C / (1 + t * H) ^ k) * ∑' h : ℤ, poissonNonzeroDecay t h :=
      tsum_mul_left
    _ ≤ (C / (1 + t * H) ^ k) * 2 :=
      mul_le_mul_of_nonneg_left hb (by positivity)
    _ = _ := by ring
theorem dyadicPoissonRemainder_eq_truncation {t : ℝ} (ht : 0 < t)
    (x : ℝ) (H : ℕ) :
    (∑' h : ℤ, dyadicCutoffPoissonRemainder t x h) =
      (∑ h ∈ Finset.Icc (-(H : ℤ)) H, dyadicCutoffPoissonRemainder t x h) +
        ∑' h : ℤ, dyadicPoissonTail t x H h := by
  classical
  let g : ℤ → ℂ := fun h ↦
    if h ∈ Finset.Icc (-(H : ℤ)) H then dyadicCutoffPoissonRemainder t x h else 0
  have hmem (h : ℤ) : h ∈ Finset.Icc (-(H : ℤ)) H ↔ h.natAbs ≤ H := by
    rw [Finset.mem_Icc, ← abs_le, ← Int.natCast_natAbs]
    exact_mod_cast (Iff.rfl : h.natAbs ≤ H ↔ h.natAbs ≤ H)
  have hg : Summable g := summable_of_ne_finset_zero
    (s := Finset.Icc (-(H : ℤ)) H) (fun h hh ↦ by simp only [g, if_neg hh])
  obtain ⟨C, _, htail⟩ := dyadicPoissonTail_uniform 0
  have hr := (htail t ht x H).1.of_norm
  have he : dyadicCutoffPoissonRemainder t x =
      fun h ↦ g h + dyadicPoissonTail t x H h := by
    funext h
    by_cases hh : h.natAbs ≤ H <;> simp [g, hmem, dyadicPoissonTail, hh]
  calc
    _ = ∑' h : ℤ, (g h + dyadicPoissonTail t x H h) := congrArg tsum he
    _ = (∑' h : ℤ, g h) + ∑' h : ℤ, dyadicPoissonTail t x H h := hg.tsum_add hr
    _ = _ := by
      congr 1
      rw [tsum_eq_sum (s := Finset.Icc (-(H : ℤ)) H)
        (fun h hh ↦ by simp only [g, if_neg hh])]
      apply Finset.sum_congr rfl
      intro h hh
      simp only [g, if_pos hh]
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
end
section
noncomputable section
open Finset
open scoped BigOperators Classical ComplexConjugate
open TwinH2.PrimeConditions TwinH2.Dispersion
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
namespace TwinH2.Linnik
def crtNonzeroTruncation (M : ℝ) (d1 d2 n1 n2 H : ℕ) : ℂ :=
  ∑ h ∈ Icc (-(H:ℤ)) H, crtNonzeroFrequency M d1 d2 n1 n2 h
theorem crtNonzero_truncation_uniform (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℝ, 0 < M → ∀ d1 d2 : ℕ, 0 < d1 → 0 < d2 →
      ∀ n1 n2 H : ℕ,
      ‖(∑' h : ℤ, crtNonzeroFrequency M d1 d2 n1 n2 h) -
          crtNonzeroTruncation M d1 d2 n1 n2 H‖ ≤
        C/(1+(M/(d1.lcm d2:ℝ))*H)^k := by
  obtain ⟨C,hC,hbound⟩ := dyadicPoissonTail_uniform k
  refine ⟨C,hC,fun M hM d1 d2 hd1 hd2 n1 n2 H => ?_⟩
  have ht : 0 < M/(d1.lcm d2:ℝ) :=
    div_pos hM (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Nat.lcm_ne_zero hd1.ne' hd2.ne')))
  by_cases hc : crtCompatible d1 d2 n1 n2
  · simp only [crtNonzeroTruncation,crtNonzeroFrequency,if_pos hc]
    rw [dyadicPoissonRemainder_eq_truncation ht,add_sub_cancel_left]
    exact (hbound _ ht _ H).2
  · simp only [crtNonzeroTruncation,crtNonzeroFrequency,if_neg hc,tsum_zero,
      sum_const_zero,sub_zero,norm_zero]
    positivity
end TwinH2.Linnik
end
end
section
noncomputable section
open Finset Real
open scoped BigOperators Classical FourierTransform
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
namespace TwinH2.Linnik
def bfiFrequencyHeight (U M Q R : ℝ) (t : ℕ) : ℕ :=
  ⌊U*Q^2*R/(M*t)⌋₊
private theorem crt_short_complex (k : ℕ) :
    ∃ A : ℝ, 0<A ∧ ∀ μ : ℝ, 0<μ → ∀ d e p n : ℕ, 0<d → 0<e →
      ‖∑' h : ℤ, crtNonzeroFrequency μ d e p n h‖ ≤ A/(1+μ/(d.lcm e:ℝ))^k := by
  obtain ⟨A,hA,he⟩ := dyadic_nonzero_short_period k
  refine ⟨A,hA,fun μ hμ d e p n hd he' => ?_⟩
  have hp : 0<μ/(d.lcm e:ℝ) := div_pos hμ
    (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Nat.lcm_ne_zero hd.ne' he'.ne')))
  by_cases hc : crtCompatible d e p n
  · simpa only [crtNonzeroFrequency,if_pos hc] using
      he _ hp ((productCRTResidue d e p n : ℝ)/(d.lcm e : ℝ))
  · simp only [crtNonzeroFrequency,if_neg hc,tsum_zero,norm_zero]
    positivity
private theorem truncation_zero (μ : ℝ) (d e p n : ℕ) :
    crtNonzeroTruncation μ d e p n 0=0 := by
  simp [crtNonzeroTruncation,crtNonzeroFrequency,dyadicCutoffPoissonRemainder]
theorem bfi_cell_period {r i j : ℕ} {R Q : ℝ} (hR : 0 ≤ R)
    (hr : (r:ℝ) ≤ 2*R) (hi : (i:ℝ) ≤ Q) (hj : (j:ℝ) ≤ Q) :
    (((r*i).lcm (r*j):ℕ):ℝ)*(i.gcd j:ℝ) ≤ 2*Q^2*R := by
  have h : ((r*i).lcm (r*j))*(i.gcd j) = r*(i*j) := by
    rw [Nat.lcm_mul_left,mul_assoc,mul_comm (i.lcm j),Nat.gcd_mul_lcm]
  have h' := congrArg (fun n : ℕ => (n:ℝ)) h
  push_cast at h'
  rw [h']
  have hQ := (Nat.cast_nonneg i).trans hi
  have hij : (i:ℝ)*j ≤ Q^2 := (mul_le_mul hi hj (Nat.cast_nonneg _) hQ).trans_eq (sq Q).symm
  apply (mul_le_mul hr hij (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    (by positivity)).trans_eq
  ring
theorem bfi_frequency_error (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {U M μ Q R : ℝ}, 0 < U → 0 < M → M ≤ μ → 0 < R →
      ∀ {r i j : ℕ}, 0 < r → 0 < i → 0 < j → (r:ℝ) ≤ 2*R → (i:ℝ) ≤ Q → (j:ℝ) ≤ Q →
      ∀ p n : ℕ,
      ‖(∑' h : ℤ, crtNonzeroFrequency μ (r*i) (r*j) p n h) -
        crtNonzeroTruncation μ (r*i) (r*j) p n (bfiFrequencyHeight U M Q R (i.gcd j))‖
          ≤ C/(1+U/4)^k := by
  obtain ⟨A,hA,hs⟩ := crt_short_complex k
  obtain ⟨B,hB,hl⟩ := crtNonzero_truncation_uniform k
  refine ⟨A+B,add_pos hA hB,?_⟩
  intro U M μ Q R hU hM hμ hR r i j hr hi hj hr' hi' hj' p n
  let t := i.gcd j
  let L : ℝ := (r*i).lcm (r*j)
  let z := U*Q^2*R/(M*t)
  let H := bfiFrequencyHeight U M Q R t
  have hd := Nat.mul_pos hr hi
  have he := Nat.mul_pos hr hj
  have ht : 0<(t:ℝ) := Nat.cast_pos.mpr (Nat.gcd_pos_of_pos_left _ hi)
  have hL : 0<L := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Nat.lcm_ne_zero hd.ne' he.ne'))
  have hμ' := hM.trans_le hμ
  have hperiod : L*t ≤ 2*Q^2*R := bfi_cell_period hR.le hr' hi' hj'
  have hz : 0 ≤ z := div_nonneg (by positivity) (mul_pos hM ht).le
  have hbase : U*L ≤ 2*M*z := by
    calc
      _ = U*(L*t)/t := by field_simp
      _ ≤ U*(2*Q^2*R)/t := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hperiod hU.le) ht.le
      _ = _ := by dsimp only [z]; field_simp
  have hf : z < (H:ℝ)+1 := Nat.lt_floor_add_one z
  have hmajor {K v : ℝ} (hK : 0 ≤ K) (hK' : K ≤ A+B) (hv : U/4 ≤ v) :
      K/(1+v)^k ≤ (A+B)/(1+U/4)^k := by
    exact (div_le_div_of_nonneg_left hK (by positivity)
      (pow_le_pow_left₀ (by positivity) (by linarith) k)).trans
      (div_le_div_of_nonneg_right hK' (by positivity))
  change ‖_ - crtNonzeroTruncation μ (r*i) (r*j) p n H‖ ≤ _
  by_cases h0 : H=0
  · rw [h0,truncation_zero,sub_zero]
    have hz1 : z ≤ 1 := by simpa only [h0,Nat.cast_zero,zero_add] using hf.le
    have hh : U/4 ≤ μ/L := by
      apply (le_div_iff₀ hL).mpr
      have hp := mul_le_mul_of_nonneg_left hz1 (show 0 ≤ 2*M by positivity)
      linarith only [hbase,hp,hμ,hM]
    exact (hs μ hμ' _ _ p n hd he).trans (hmajor hA.le (by linarith) hh)
  · have hH : 1 ≤ (H:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h0
    have hzH : z ≤ 2*H := by linarith only [hf,hH]
    have hh : U/4 ≤ (μ/L)*(H:ℝ) := by
      rw [div_mul_eq_mul_div]
      apply (le_div_iff₀ hL).mpr
      have hp := mul_le_mul_of_nonneg_left hzH (show 0 ≤ 2*M by positivity)
      have hm := mul_le_mul_of_nonneg_right hμ (Nat.cast_nonneg H)
      linarith only [hbase,hp,hm]
    exact (hl μ hμ' _ _ hd he p n H).trans (hmajor hB.le (by linarith) hh)
end TwinH2.Linnik
end
end
section
noncomputable section
open scoped FourierTransform
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
def wPhaseInverse (n m : ℕ) : ℤ := n.gcdA m
theorem wPhaseInverse_spec {n m : ℕ} (h : n.Coprime m) :
    Int.ModEq m ((n : ℤ) * wPhaseInverse n m) 1 := by
  apply Int.modEq_iff_dvd.mpr
  refine ⟨n.gcdB m, ?_⟩
  have hb := Nat.gcd_eq_gcd_ab n m
  rw [h.gcd_eq_one, Nat.cast_one] at hb
  dsimp [wPhaseInverse]
  linarith
theorem wPhase_circle_eq_of_modEq {m : ℕ} (hm : 0 < m) {x y : ℤ}
    (h : Int.ModEq m x y) :
    (((x : ℝ) / m : ℝ) : UnitAddCircle) = ((y : ℝ) / m : ℝ) := by
  obtain ⟨z, hz⟩ := h.dvd
  apply sub_eq_zero.mp
  rw [← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
  refine ⟨-z, ?_⟩
  have hm' : (m : ℝ) ≠ 0 := by positivity
  have hz' : (y : ℝ) - x = m * (z : ℝ) := by exact_mod_cast hz
  simp only [zsmul_eq_mul, Int.cast_neg, mul_one]
  field_simp
  nlinarith
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
end
section
noncomputable section
open scoped FourierTransform
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
namespace TwinH2.Linnik
theorem split_reciprocal_phase {Q u v n₁ n₂ : ℕ}
    (hQ : 0 < Q) (hu : 0 < u) (hv : 0 < v) (hn₁ : 0 < n₁)
    (hunit : (n₂*u).Coprime (n₁*v)) (b ell : ℤ)
    (h₁ : Int.ModEq (Q*u : ℕ) (b*n₁) 2)
    (h₂ : Int.ModEq (Q*v : ℕ) (b*n₂) 2)
    (hshift : (n₂ : ℤ)-n₁=(Q : ℤ)*ell) :
    (((b : ℝ)/((Q : ℝ)*u*v) : ℝ) : UnitAddCircle) =
      (((2 : ℝ)/((n₁ : ℝ)*Q*u*v) : ℝ) : UnitAddCircle) +
      (((-2 : ℝ)*(ell : ℝ)*(wPhaseInverse (n₂*u) (n₁*v) : ℝ)/
        ((n₁ : ℝ)*v) : ℝ) : UnitAddCircle) := by
  let C := wPhaseInverse (n₂*u) (n₁*v)
  have hC : Int.ModEq (n₁*v : ℕ) ((n₂ : ℤ)*u*C) 1 := by
    simpa only [Nat.cast_mul] using wPhaseInverse_spec hunit
  obtain ⟨j₁,hj₁⟩ := h₁.dvd
  obtain ⟨j₂,hj₂⟩ := h₂.dvd
  obtain ⟨k,hk⟩ := hC.dvd
  push_cast at hj₁ hj₂ hk
  have hscaled : (Q : ℤ)*((u : ℤ)*j₁-b*ell) = (Q : ℤ)*((v : ℤ)*j₂) := by
    linear_combination -hj₁ + hj₂ + b*hshift
  have hunscaled : (u : ℤ)*j₁-b*ell=(v : ℤ)*j₂ :=
    mul_left_cancel₀ (by exact_mod_cast hQ.ne' : (Q : ℤ) ≠ 0) hscaled
  have hlinear : (n₂ : ℤ)*u*j₁-2*ell=(n₁ : ℤ)*v*j₂ := by
    linear_combination (n₁ : ℤ)*hunscaled + ell * (-hj₁) + (u : ℤ)*j₁*hshift
  have hdiv : Int.ModEq ((Q*u)*(n₁*v) : ℕ) (b*n₁) (2-2*Q*ell*u*C) := by
    apply Int.modEq_iff_dvd.mpr
    refine ⟨j₁*k+C*j₂,?_⟩
    push_cast
    linear_combination hj₁ + (Q : ℤ)*u*j₁*hk + (Q : ℤ)*u*C*hlinear
  have hcirc := wPhase_circle_eq_of_modEq
    (Nat.mul_pos (Nat.mul_pos hQ hu) (Nat.mul_pos hn₁ hv)) hdiv
  have hQr : (Q : ℝ) ≠ 0 := by positivity
  have hur : (u : ℝ) ≠ 0 := by positivity
  have hvr : (v : ℝ) ≠ 0 := by positivity
  have hnr : (n₁ : ℝ) ≠ 0 := by positivity
  have hl : ((b*(n₁ : ℤ) : ℤ) : ℝ) / (((Q*u)*(n₁*v) : ℕ) : ℝ) =
      (b : ℝ)/((Q : ℝ)*u*v) := by
    push_cast
    field_simp
  have hr : ((2-2*Q*ell*u*C : ℤ) : ℝ) / (((Q*u)*(n₁*v) : ℕ) : ℝ) =
      (2 : ℝ)/((n₁ : ℝ)*Q*u*v)+
      (-2 : ℝ)*(ell : ℝ)*(C : ℝ)/((n₁ : ℝ)*v) := by
    push_cast
    field_simp
    ring
  rwa [hl,hr,AddCircle.coe_add] at hcirc
theorem crtNonzeroFrequency_full_gcd {q s₁ s₂ n₁ n₂ : ℕ}
    (hq : 0 < q) (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) (hn₁ : 0 < n₁)
    (hn : n₁.Coprime n₂) (hc : crtCompatible (q*s₁) (q*s₂) n₁ n₂) :
    let t := s₁.gcd s₂
    let Q := q*t
    let u := s₁/t
    let v := s₂/t
    ∃ ell : ℤ, (n₂ : ℤ)-n₁=(Q : ℤ)*ell ∧
      ∀ (M : ℝ) (h : ℤ), crtNonzeroFrequency M (q*s₁) (q*s₂) n₁ n₂ h =
        if h = 0 then 0 else
          (M/((Q : ℝ)*u*v)) • (𝓕 dyadicCutoffSchwartz) ((M/((Q : ℝ)*u*v))*h) *
          fourier h (((2 : ℝ)/((n₁ : ℝ)*Q*u*v) : ℝ) : UnitAddCircle) *
          fourier h (((-2 : ℝ)*(ell : ℝ)*(wPhaseInverse (n₂*u) (n₁*v) : ℝ)/
            ((n₁ : ℝ)*v) : ℝ) : UnitAddCircle) := by
  let t := s₁.gcd s₂
  let u := s₁/t
  let v := s₂/t
  let Q := q*t
  change ∃ ell : ℤ, (n₂ : ℤ)-n₁=(Q : ℤ)*ell ∧ _
  have ht : 0 < t := Nat.gcd_pos_of_pos_left _ hs₁
  have hd₁ : t ∣ s₁ := Nat.gcd_dvd_left _ _
  have hd₂ : t ∣ s₂ := Nat.gcd_dvd_right _ _
  have htu : t*u=s₁ := Nat.mul_div_cancel' hd₁
  have htv : t*v=s₂ := Nat.mul_div_cancel' hd₂
  have hu : 0 < u := Nat.div_pos (Nat.le_of_dvd hs₁ hd₁) ht
  have hv : 0 < v := Nat.div_pos (Nat.le_of_dvd hs₂ hd₂) ht
  have hQ : 0 < Q := Nat.mul_pos hq ht
  have hQu : Q*u=q*s₁ := by dsimp only [Q]; rw [Nat.mul_assoc, htu]
  have hQv : Q*v=q*s₂ := by dsimp only [Q]; rw [Nat.mul_assoc, htv]
  have huv : u.Coprime v := Nat.coprime_div_gcd_div_gcd ht
  have hunit : (n₂*u).Coprime (n₁*v) := by
    have ha : n₁.Coprime u := hc.1.of_dvd_right (hQu ▸ dvd_mul_left u Q)
    have hb : n₂.Coprime v := hc.2.1.of_dvd_right (hQv ▸ dvd_mul_left v Q)
    exact (hn.symm.mul_right hb).mul_left (ha.symm.mul_right huv)
  have hgcd : (q*s₁).gcd (q*s₂) = Q := Nat.gcd_mul_left _ _ _
  obtain ⟨ell,hell⟩ := (Int.natCast_modEq_iff.mpr hc.2.2).dvd
  rw [hgcd] at hell
  refine ⟨ell,hell,?_⟩
  intro M h
  let b := TwinH2.Linnik.productCRTResidue (q*s₁) (q*s₂) n₁ n₂
  have hb := (TwinH2.Linnik.productCRTResidue_spec hc b).mpr (Int.ModEq.refl _)
  have hlcm : (q*s₁).lcm (q*s₂)=Q*u*v := by
    rw [← hQu,← hQv,Nat.lcm_mul_left,huv.lcm_eq_mul]
    exact (Nat.mul_assoc Q u v).symm
  have hphase := split_reciprocal_phase hQ hu hv hn₁ hunit b ell
    (hQu ▸ hb.1) (hQv ▸ hb.2) hell
  unfold crtNonzeroFrequency
  rw [if_pos hc,hlcm]
  unfold dyadicCutoffPoissonRemainder
  push_cast
  by_cases hh : h=0
  · simp only [if_pos hh]
  · simp only [if_neg hh]
    change _ • _ * fourier h (((b : ℝ)/((Q : ℝ)*u*v) : ℝ) : UnitAddCircle) = _
    rw [hphase]
    simp only [fourier_apply,zsmul_add,AddCircle.toCircle_add,Circle.coe_mul,
      Q,u,v,t,Nat.cast_mul,mul_assoc]
end TwinH2.Linnik
end
end
section
noncomputable section
open MeasureTheory Real
open scoped BigOperators Classical FourierTransform
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
namespace TwinH2.Linnik
private theorem integral_affine_div (g : ℝ → ℂ) {D M : ℝ} (hD : 0<D) (hM : 0<M)
    (T : ℝ) :
    (∫ ξ : ℝ, g ((D*ξ+T)/M)) = (M/D) • ∫ x : ℝ, g x := by
  have harg (ξ : ℝ) : (D*ξ+T)/M = (ξ+T/D)/(M/D) := by
    field_simp
  calc
    _ = ∫ ξ : ℝ, g ((ξ+T/D)/(M/D)) := by simp only [harg]
    _ = ∫ ξ : ℝ, g (ξ/(M/D)) := integral_add_right_eq_self (fun x : ℝ => g (x/(M/D))) _
    _ = _ := by simpa only [abs_of_pos (div_pos hM hD)] using
                  Measure.integral_comp_div g (M/D)
theorem dyadicFourier_smallPhase_separated {D j M : ℝ} (hD : 0<D) (hj : 0<j)
    (hM : 0<M) (T : ℝ) (h : ℤ) :
    (M/(D*j)) • (𝓕 dyadicCutoffSchwartz) ((M/(D*j))*(h : ℝ)) *
      fourier h ((T/(D*j) : ℝ) : UnitAddCircle) =
    (1/j : ℝ) • ∫ ξ : ℝ, dyadicCutoffSchwartz ((D*ξ+T)/M) *
      fourier h ((-ξ/j : ℝ) : UnitAddCircle) := by
  let E (x : ℝ) := Real.fourierChar (-(x*((M/(D*j))*(h : ℝ)))) • dyadicCutoffSchwartz x
  let A := fourier h ((T/(D*j) : ℝ) : UnitAddCircle)
  have hphase (ξ : ℝ) :
      (Real.fourierChar (-(((D*ξ+T)/M)*((M/(D*j))*(h : ℝ)))) : ℂ) * A =
        fourier h ((-ξ/j : ℝ) : UnitAddCircle) := by
    dsimp only [A]
    rw [Real.fourierChar_apply,fourier_coe_apply,fourier_coe_apply,← Complex.exp_add]
    congr 1
    push_cast
    have h₁ : (D : ℂ) ≠ 0 := by exact_mod_cast hD.ne'
    have h₂ : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
    have h₃ : (j : ℂ) ≠ 0 := by exact_mod_cast hj.ne'
    field_simp [h₁,h₂,h₃]
    ring
  have hchange : (∫ ξ : ℝ, dyadicCutoffSchwartz ((D*ξ+T)/M) *
      fourier h ((-ξ/j : ℝ) : UnitAddCircle)) = (M/D) • ((∫ x : ℝ, E x)*A) := by
    calc
      _ = ∫ ξ : ℝ, (fun x : ℝ => E x*A) ((D*ξ+T)/M) := by
        apply integral_congr_ae
        filter_upwards with ξ
        rw [← hphase]
        simp only [E,Circle.smul_def,smul_eq_mul]
        ring
      _ = (M/D) • ∫ x : ℝ, E x*A := integral_affine_div (fun x => E x*A) hD hM T
      _ = _ := by rw [integral_mul_const]
  rw [hchange,SchwartzMap.fourier_coe,Real.fourier_real_eq]
  change ((M/(D*j)) • (∫ x : ℝ, E x))*A = (1/j : ℝ) • ((M/D) • ((∫ x : ℝ, E x)*A))
  rw [smul_smul,show (1/j)*(M/D)=M/(D*j) by ring,smul_mul_assoc]
end TwinH2.Linnik
end
end
section
noncomputable section
open Set MeasureTheory Real
open scoped FourierTransform Classical
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
namespace TwinH2.Linnik
def separatedCutoff (D M T ξ : ℝ) : ℂ :=
  dyadicCutoffSchwartz ((D*ξ+T)/M)
theorem separatedCutoff_continuous (D M T : ℝ) : Continuous (separatedCutoff D M T) :=
  dyadicCutoffSchwartz.continuous.comp
    (((continuous_const.mul continuous_id).add continuous_const).div_const _)
theorem norm_separatedCutoff_le (D M T ξ : ℝ) : ‖separatedCutoff D M T ξ‖ ≤ 1 := by
  simpa [separatedCutoff,dyadicCutoffSchwartz_apply,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (dyadicCutoff_nonneg _)] using dyadicCutoff_le_one ((D*ξ+T)/M)
theorem separatedCutoff_tsupport_subset {D M : ℝ} (hD : 0<D) (hM : 0<M) (T : ℝ) :
    tsupport (separatedCutoff D M T) ⊆ Icc ((M/2-T)/D) ((5*M/2-T)/D) := by
  apply closure_minimal _ isClosed_Icc
  intro ξ hξ
  change separatedCutoff D M T ξ ≠ 0 at hξ
  have hz : (D*ξ+T)/M ∈ tsupport (dyadicBump : ℝ → ℝ) := by
    apply subset_closure
    change dyadicCutoff ((D*ξ+T)/M) ≠ 0
    intro h
    apply hξ
    simp [separatedCutoff,dyadicCutoffSchwartz_apply,h]
  rw [dyadicBump.tsupport_eq] at hz
  change |(D*ξ+T)/M-3/2| ≤ 1 at hz
  obtain ⟨hl,hu⟩ := abs_le.mp hz
  have hlow := (le_div_iff₀ hM).mp (show 1/2 ≤ (D*ξ+T)/M by linarith)
  have hupp := (div_le_iff₀ hM).mp (show (D*ξ+T)/M ≤ 5/2 by linarith)
  exact ⟨(div_le_iff₀ hD).mpr (by linarith), (le_div_iff₀ hD).mpr (by linarith)⟩
theorem separatedCutoff_mul_integrable {D M : ℝ} (hD : 0<D) (hM : 0<M) (T : ℝ)
    {g : ℝ → ℂ} (hg : Continuous g) :
    Integrable (fun ξ => separatedCutoff D M T ξ*g ξ) := by
  apply ((separatedCutoff_continuous D M T).mul hg).integrable_of_hasCompactSupport
  have hcompact : IsCompact (Icc ((M/2-T)/D) ((5*M/2-T)/D)) := isCompact_Icc
  apply hcompact.of_isClosed_subset isClosed_closure
  apply closure_minimal _ isClosed_Icc
  intro ξ hξ
  apply separatedCutoff_tsupport_subset hD hM T
  apply subset_closure
  change separatedCutoff D M T ξ ≠ 0
  intro hz
  exact hξ (by simp [hz])
end TwinH2.Linnik
end
end
section
noncomputable section
open MeasureTheory Real
open scoped BigOperators Classical FourierTransform
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
namespace TwinH2.Linnik
def separatedD (r t s : ℕ) : ℝ := ((r*t : ℕ) : ℝ)*((s/t : ℕ) : ℝ)
def separatedInversePhase (n₁ n₂ j v : ℕ) (ell h : ℤ) : ℂ :=
  if h=0 then 0 else
    fourier h (((-2 : ℝ)*(ell : ℝ)*(wPhaseInverse (n₂*j) (n₁*v) : ℝ)/
      ((n₁ : ℝ)*v) : ℝ) : UnitAddCircle)
theorem crtNonzeroFrequency_separated_row {r t j s n₁ n₂ : ℕ} (hr : 0<r) (ht : 0<t)
    (hj : 0<j) (hs : 0<s) (hn₁ : 0<n₁) (hn : n₁.Coprime n₂) (hg : (t*j).gcd s=t)
    (hc : crtCompatible (r*(t*j)) (r*s) n₁ n₂) {M : ℝ} (hM : 0<M) (h : ℤ) :
    crtNonzeroFrequency M (r*(t*j)) (r*s) n₁ n₂ h =
    ((1/(j : ℝ)) • ∫ ξ : ℝ, separatedCutoff (separatedD r t s) M (2/(n₁ : ℝ)) ξ *
      fourier h ((-ξ/(j : ℝ) : ℝ) : UnitAddCircle)) *
    separatedInversePhase n₁ n₂ j (s/t) (((n₂ : ℤ)-n₁)/((r*t : ℕ) : ℤ)) h := by
  obtain ⟨ell,hell,hcrt⟩ := crtNonzeroFrequency_full_gcd hr (Nat.mul_pos ht hj) hs hn₁ hn hc
  rw [hg] at hell hcrt
  rw [Nat.mul_div_cancel_left j ht] at hcrt
  have hrti : ((r*t : ℕ) : ℤ) ≠ 0 := by exact_mod_cast (Nat.mul_pos hr ht).ne'
  have hell' : ((n₂ : ℤ)-n₁)/((r*t : ℕ) : ℤ)=ell := by
    rw [hell,Int.mul_ediv_cancel_left _ hrti]
  rw [hell',hcrt M h]
  by_cases hh : h=0
  · simp [hh,separatedInversePhase]
  simp only [if_neg hh,separatedInversePhase]
  have hdiv : t ∣ s := hg ▸ Nat.gcd_dvd_right (t*j) s
  have hv : 0<s/t := Nat.div_pos (Nat.le_of_dvd hs hdiv) ht
  have hD : 0<separatedD r t s := mul_pos (by exact_mod_cast Nat.mul_pos hr ht)
    (by exact_mod_cast hv)
  have hscale : ((r*t : ℕ) : ℝ)*(j : ℝ)*(s/t : ℕ)=separatedD r t s*j := by
    unfold separatedD
    ring
  have hshift : 2/((n₁ : ℝ)*((r*t : ℕ) : ℝ)*(j : ℝ)*(s/t : ℕ)) =
      (2/(n₁ : ℝ))/(separatedD r t s*j) := by
    rw [div_div]
    unfold separatedD
    congr 1
    ring
  rw [hscale,hshift]
  exact congrArg (fun z : ℂ => z * _)
    (dyadicFourier_smallPhase_separated hD (by exact_mod_cast hj) hM (2/(n₁ : ℝ)) h)
end TwinH2.Linnik
end
end
section
noncomputable section
open Finset Real
open scoped BigOperators Classical
namespace TwinH2.Linnik
theorem rotated_full_product_mem {Y u : ℝ} (hY : 0 < Y) {q n : ℕ}
    (hq : q ∈ Icc 1 ⌊Y^(u-1/1000)⌋₊) (hn : n ∈ Icc 1 ⌊Y^(542/1000-u)⌋₊) :
    q*n ∈ boxModuli (Y^(541/1000 : ℝ)) ↔ q.Coprime 2 ∧ n.Coprime 2 := by
  obtain ⟨hq₀,hq₁⟩ := mem_Icc.mp hq
  obtain ⟨hn₀,hn₁⟩ := mem_Icc.mp hn
  have hprod : (q : ℝ)*n ≤ Y^(541/1000 : ℝ) := by
    calc
      _ ≤ Y^(u-1/1000)*Y^(542/1000-u) := mul_le_mul
        ((Nat.cast_le.mpr hq₁).trans (Nat.floor_le (Real.rpow_nonneg hY.le _)))
        ((Nat.cast_le.mpr hn₁).trans (Nat.floor_le (Real.rpow_nonneg hY.le _)))
        (Nat.cast_nonneg _) (Real.rpow_nonneg hY.le _)
      _ = _ := by rw [← Real.rpow_add hY]; congr 1; ring
  have hbound : q*n ≤ ⌊Y^(541/1000 : ℝ)⌋₊ := Nat.le_floor (by exact_mod_cast hprod)
  simp only [boxModuli,mem_filter,mem_Icc,Nat.coprime_mul_iff_left]
  exact ⟨fun h => h.2,fun h => ⟨⟨Nat.mul_pos hq₀ hn₀,hbound⟩,h⟩⟩
theorem rotated_full_pairSum_parity {Y u : ℝ} (hY : 0 < Y) (P : Finset ℕ) (g : ℕ → ℂ)
    (keep : ℕ → ℕ → ℕ → Prop) (F : ℕ → ℕ → ℕ → ℕ → ℝ) :
    let R := ⌊Y^(u-1/1000)⌋₊
    let S := ⌊Y^(542/1000-u)⌋₊
    commonWeightedPairSum P (boxModuli (Y^(541/1000 : ℝ))) R S g keep F =
      ∑ q ∈ Icc 1 R, ∑ j ∈ Icc 1 S, ∑ b ∈ Icc 1 S,
        if q.Coprime 2 ∧ j.Coprime 2 ∧ b.Coprime 2 ∧ keep q j b then
          (q : ℂ)*(g j*star (g b))*((∑ n ∈ P, ∑ l ∈ P, F (q*j) (q*b) n l) : ℂ)
        else 0 := by
  dsimp only [commonWeightedPairSum]
  apply sum_congr rfl
  intro q hq
  apply sum_congr rfl
  intro j hj
  apply sum_congr rfl
  intro b hb
  have he : q*j ∈ boxModuli (Y^(541/1000 : ℝ)) ∧ q*b ∈ boxModuli (Y^(541/1000 : ℝ)) ∧ keep q j b ↔
      q.Coprime 2 ∧ j.Coprime 2 ∧ b.Coprime 2 ∧ keep q j b := by
    rw [rotated_full_product_mem hY hq hj,rotated_full_product_mem hY hq hb]
    tauto
  by_cases h : q*j ∈ boxModuli (Y^(541/1000 : ℝ)) ∧ q*b ∈ boxModuli (Y^(541/1000 : ℝ)) ∧ keep q j b
  · simp only [if_pos h,if_pos (he.mp h)]
  · simp only [if_neg h,if_neg (fun hv => h (he.mpr hv))]
end TwinH2.Linnik
end
end
section
noncomputable section
open Finset Filter Real
open scoped BigOperators Classical FourierTransform
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open TwinH2.PrimeConditions TwinH2.Dispersion TwinH2.BFISection8
namespace TwinH2.Linnik
def rowSign (forward : Bool) : ℤ := if forward then 1 else -1
def signedAtomParameter (forward positiveFrequency : Bool) : ℤ :=
  -2*rowSign forward*rowSign positiveFrequency
theorem signedAtomParameter_values (forward positiveFrequency : Bool) :
    signedAtomParameter forward positiveFrequency = -2 ∨
      signedAtomParameter forward positiveFrequency = 2 := by
  cases forward <;> cases positiveFrequency <;> decide
theorem row_shift_difference {r t p d s k : ℕ} (forward : Bool)
    (hm : shiftAt forward t ⟨p,s,d,r,k⟩) :
    (d:ℤ)-p = ((r*t:ℕ):ℤ)*(rowSign forward*(k:ℤ)) := by
  cases forward
  · change p=d+r*(t*k) at hm
    rw [hm]
    simp only [rowSign,Bool.false_eq_true,if_false,Nat.cast_add,Nat.cast_mul]
    ring
  · change d=p+r*(t*k) at hm
    rw [hm]
    simp only [rowSign,if_true,Nat.cast_add,Nat.cast_mul]
    ring
theorem reduced_gcd_eq_iff {t j s : ℕ} (ht : 0<t) :
    (t*j).gcd (t*s)=t ↔ j.Coprime s := by
  rw [Nat.gcd_mul_left]
  change t*(j.gcd s)=t ↔ j.gcd s=1
  exact ⟨fun h => Nat.eq_of_mul_eq_mul_left ht (h.trans (Nat.mul_one t).symm),
    fun h => by rw [h,Nat.mul_one]⟩
private theorem inverse_phase_character {c d j : ℕ} (hc : 0<c) (hu : c.Coprime (d*j))
    (ell h : ℤ) :
    fourier h (((-2:ℝ)*(ell:ℝ)*(wPhaseInverse (d*j) c:ℝ)/(c:ℝ) : ℝ) : UnitAddCircle) =
      TwinH2.MaynardW4.phase c j ((-2:ℤ)*ell*h) d := by
  have : NeZero c := ⟨hc.ne'⟩
  obtain ⟨hd,hj⟩ := Nat.coprime_mul_iff_right.mp hu
  have hd' : IsUnit ((d:ℤ):ZMod c) := by
    simpa only [Int.cast_natCast] using (ZMod.isUnit_iff_coprime d c).mpr hd.symm
  have hz : ((d:ZMod c)*j)⁻¹ = (wPhaseInverse (d*j) c : ZMod c) := by
    apply ZMod.inv_eq_of_mul_eq_one
    have h := congrArg (fun v : ℤ => (v:ZMod c))
      (show ((d*j:ℕ):ℤ)*wPhaseInverse (d*j) c+(c:ℤ)*(d*j).gcdB c=1 by
        simpa only [wPhaseInverse,hu.symm.gcd_eq_one,Nat.cast_one] using (Nat.gcd_eq_gcd_ab (d*j) c).symm)
    simpa only [Int.cast_add,Int.cast_mul,Int.cast_natCast,Nat.cast_mul,ZMod.natCast_self,
      zero_mul,add_zero,Int.cast_one] using h
  rw [TwinH2.MaynardW4.phase_eq_inverse c j _ d hj hd',Int.cast_natCast,hz,
    ← Int.cast_mul,ZMod.stdAddChar_coe,fourier_coe_apply]
  congr 1
  push_cast
  ring
private theorem atom_invalid {c d j : ℕ} (hc : 0<c) (h : ¬ c.Coprime j)
    (A : ℤ) (k h₀ : ℕ) : atom A c d k (h₀,j) = 0 := by
  simp only [atom,TwinH2.MaynardW4.phase,dif_neg hc.ne',if_neg h]
theorem separated_grid_mask_eq_atom {r t s p d j k h₀ : ℕ}
    (hr : 0<r) (ht : 0<t) (hs : 0<s) (hp : 0<p) (hh₀ : 0<h₀)
    (forward positiveFrequency : Bool) (hm : shiftAt forward t ⟨p,s,d,r,k⟩)
    (hpd : p.Coprime d) (hp₁ : p.Coprime (r*(t*j))) (hd₂ : d.Coprime (r*(t*s))) :
    (if (t*j).gcd (t*s)=t ∧ crtCompatible (r*(t*j)) (r*(t*s)) p d then
      separatedInversePhase p d j ((t*s)/t) (((d:ℤ)-p)/((r*t:ℕ):ℤ))
        (rowSign positiveFrequency*(h₀:ℤ)) else 0) =
      atom (signedAtomParameter forward positiveFrequency) (p*s) d k (h₀,j) := by
  have hdif := row_shift_difference forward hm
  have hmod : Nat.ModEq (r*t) p d :=
    Int.natCast_modEq_iff.mp (Int.modEq_iff_dvd.mpr ⟨_,hdif⟩)
  have hq : ((d:ℤ)-p)/((r*t:ℕ):ℤ)=rowSign forward*(k:ℤ) := by
    rw [hdif,Int.mul_ediv_cancel_left _ (by exact_mod_cast (Nat.mul_pos hr ht).ne')]
  have hpj := (Nat.coprime_mul_iff_right.mp (Nat.coprime_mul_iff_right.mp hp₁).2).2
  have hds := (Nat.coprime_mul_iff_right.mp (Nat.coprime_mul_iff_right.mp hd₂).2).2
  have hcd : (p*s).Coprime d := hpd.mul_left hds.symm
  have hcs := Nat.mul_pos hp hs
  have hh : rowSign positiveFrequency*(h₀:ℤ) ≠ 0 := by
    cases positiveFrequency <;> simp [rowSign,hh₀.ne']
  by_cases hjs : j.Coprime s
  · have hg := (reduced_gcd_eq_iff ht).mpr hjs
    have hcrt : crtCompatible (r*(t*j)) (r*(t*s)) p d := by
      refine ⟨hp₁,hd₂,?_⟩
      rwa [Nat.gcd_mul_left,hg]
    have hcj : (p*s).Coprime j := hpj.mul_left hjs.symm
    rw [if_pos ⟨hg,hcrt⟩,Nat.mul_div_cancel_left s ht,hq,separatedInversePhase,if_neg hh]
    change fourier _ _ = TwinH2.MaynardW4.phase (p*s) j _ d
    rw [← Nat.cast_mul,inverse_phase_character hcs (hcd.mul_right hcj)]
    congr 1
    unfold signedAtomParameter
    ring
  · have hbad : ¬ (p*s).Coprime j := fun hh' => hjs (Nat.coprime_mul_iff_left.mp hh').2.symm
    rw [if_neg (fun h => hjs ((reduced_gcd_eq_iff ht).mp h.1)),atom_invalid hcs hbad]
private theorem split_parity_conditions (a b c d e : Prop) [Decidable a] [Decidable b]
    [Decidable c] [Decidable d] [Decidable e] {v z : ℂ} (h : (if e then v else 0)=z) :
    (if (a∧b∧c) ∧ (a∧b∧d) ∧ e then v else 0) =
      if a∧b∧d then (if c then z else 0) else 0 := by
  by_cases ha : a <;> by_cases hb : b <;> by_cases hc : c <;> by_cases hd : d <;> simp_all
theorem rotated_full_grid_mask_atom :
    ∀ᶠ Y : ℝ in atTop, ∀ a b c : ℝ, h2BoxAngles a b c →
    let u := min b c
    let D := boxModuli (Y^(541/1000:ℝ))
    let P := boxPrimes (Y^u)
    ∀ r t s p d j k h₀ : ℕ, r∈Icc 1 ⌊Y^(u-1/1000)⌋₊ →
      t*j∈Icc 1 ⌊Y^(542/1000-u)⌋₊ → t*s∈Icc 1 ⌊Y^(542/1000-u)⌋₊ →
      p∈P → d∈P → p≠d → 0<h₀ → ∀ forward positiveFrequency : Bool,
      shiftAt forward t ⟨p,s,d,r,k⟩ →
      (if r*(t*j)∈D ∧ r*(t*s)∈D ∧ (t*j).gcd (t*s)=t ∧ crtCompatible (r*(t*j)) (r*(t*s)) p d
        then separatedInversePhase p d j ((t*s)/t) (((d:ℤ)-p)/((r*t:ℕ):ℤ))
          (rowSign positiveFrequency*(h₀:ℤ)) else 0) =
      (if r.Coprime 2 ∧ t.Coprime 2 ∧ s.Coprime 2 then
        (if j.Coprime 2 then atom (signedAtomParameter forward positiveFrequency) (p*s) d k (h₀,j) else 0)
        else 0) := by
  filter_upwards [fg_rotated_moduli_below_prime,eventually_ge_atTop (1:ℝ)] with Y hsep hY
  intro a b c hang
  dsimp only
  intro r t s p d j k h₀ hr h₁ h₂ hp hd hne hh forward positiveFrequency hshift
  have hY₀ := zero_lt_one.trans_le hY
  have lower (n : ℕ) {v : ℝ} (hn : n∈Icc 1 ⌊Y^v⌋₊) : 0<n ∧ (n:ℝ)≤2*Y^v := by
    obtain ⟨hn₀,hn₁⟩ := mem_Icc.mp hn
    refine ⟨hn₀,((Nat.cast_le.mpr hn₁).trans (Nat.floor_le (Real.rpow_nonneg hY₀.le _))).trans ?_⟩
    linarith [Real.rpow_nonneg hY₀.le v]
  have hR := lower _ hr
  have hU := lower _ h₁
  have hV := lower _ h₂
  have ht : 0<t := Nat.pos_of_mul_pos_right hV.1
  have hs : 0<s := Nat.pos_of_mul_pos_left hV.1
  have pp := (mem_boxPrimes_data (Real.rpow_nonneg hY₀.le _) hp).1
  have dp := (mem_boxPrimes_data (Real.rpow_nonneg hY₀.le _) hd).1
  have hpd := pp.coprime_iff_not_dvd.mpr (fun h => hne ((Nat.prime_dvd_prime_iff_eq pp dp).mp h))
  have sp := hsep a b c hang
  have hp₁ := ((sp p hp r hR.1 (Or.inr hR.2)).2).mul_right (sp p hp (t*j) hU.1 (Or.inl hU.2)).2
  have hd₂ := ((sp d hd r hR.1 (Or.inr hR.2)).2).mul_right (sp d hd (t*s) hV.1 (Or.inl hV.2)).2
  have he := separated_grid_mask_eq_atom hR.1 ht hs pp.pos hh forward positiveFrequency hshift hpd hp₁ hd₂
  have hA := rotated_full_product_mem hY₀ hr h₁
  have hB := rotated_full_product_mem hY₀ hr h₂
  simp only [hA,hB,Nat.coprime_mul_iff_left]
  exact split_parity_conditions (r.Coprime 2) (t.Coprime 2) (j.Coprime 2) (s.Coprime 2) _ he
end TwinH2.Linnik
end
end
section
noncomputable section
open Finset
open scoped BigOperators Classical
open TwinH2.BFISection8
namespace TwinH2.Linnik
def bfiSignedPhysicalRow (D U : Finset ℕ) (t H : ℕ) (μ : ℝ) (f : ℕ → ℂ)
    (positiveFrequency : Bool) (x : ShiftRow) : ℂ :=
  ∑ j ∈ U, if x.r*(t*j) ∈ D ∧ x.r*(t*x.s) ∈ D ∧ (t*j).gcd (t*x.s)=t then
    ∑ h ∈ Icc 1 H, f (t*j)*crtNonzeroFrequency μ (x.r*(t*j)) (x.r*(t*x.s)) x.p x.d
      (rowSign positiveFrequency*(h : ℤ))
  else 0
end TwinH2.Linnik
end
end
section
noncomputable section
open MeasureTheory Real Finset
open scoped BigOperators Classical FourierTransform
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
namespace TwinH2.Linnik
def separatedAlpha (f : ℕ → ℂ) (t : ℕ) (Q ξ : ℝ) (h : ℤ) (j : ℕ) : ℂ :=
  f (t*j)*((Q/(j : ℝ) : ℝ) : ℂ)*fourier h ((-ξ/(j : ℝ) : ℝ) : UnitAddCircle)
theorem separatedAlpha_norm (f : ℕ → ℂ) (t : ℕ) {Q : ℝ} (hQ : 0≤Q)
    (ξ : ℝ) (h : ℤ) (j : ℕ) :
    ‖separatedAlpha f t Q ξ h j‖=‖f (t*j)‖*(Q/(j : ℝ)) := by
  simp only [separatedAlpha,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg hQ (Nat.cast_nonneg _)),fourier_apply,Circle.norm_coe,mul_one]
theorem separatedAlpha_norm_le_one (f : ℕ → ℂ) (t : ℕ) {Q : ℝ} (hQ : 0<Q)
    (ξ : ℝ) (h : ℤ) (j : ℕ) (hj : Q≤j) (hf : ‖f (t*j)‖≤1) :
    ‖separatedAlpha f t Q ξ h j‖≤1 := by
  rw [separatedAlpha_norm f t hQ.le]
  calc
    _ ≤ 1*(Q/(j : ℝ)) := mul_le_mul_of_nonneg_right hf (by positivity)
    _ ≤ 1 := by simpa using (div_le_one (lt_of_lt_of_le hQ hj)).mpr hj
private theorem separatedAlpha_continuous (f : ℕ → ℂ) (t : ℕ) (Q : ℝ) (h : ℤ) (j : ℕ) :
    Continuous (fun ξ : ℝ => separatedAlpha f t Q ξ h j) := by
  unfold separatedAlpha
  simp_rw [fourier_coe_apply]
  fun_prop
theorem separated_weighted_grid (f : ℕ → ℂ) (t : ℕ) {D M Q : ℝ}
    (hD : 0<D) (hM : 0<M) (hQ : 0<Q) (T : ℝ) (J : Finset ℕ) (H : ℕ → Finset ℤ)
    (hj : ∀ j ∈ J, 0<j) (ρ : ℕ → ℤ → ℂ) :
    (∑ j ∈ J, ∑ h ∈ H j, f (t*j)*
      ((1/(j : ℝ)) • ∫ ξ : ℝ, separatedCutoff D M T ξ *
        fourier h ((-ξ/(j : ℝ) : ℝ) : UnitAddCircle)) * ρ j h) =
    ((1/Q : ℝ) : ℂ) * ∫ ξ : ℝ, separatedCutoff D M T ξ *
      (∑ j ∈ J, ∑ h ∈ H j, separatedAlpha f t Q ξ h j * ρ j h) := by
  let G (j : ℕ) (h : ℤ) (ξ : ℝ) := separatedCutoff D M T ξ *
    (separatedAlpha f t Q ξ h j * ρ j h)
  have hG (j : ℕ) (h : ℤ) : Integrable (G j h) :=
    separatedCutoff_mul_integrable hD hM T
      ((separatedAlpha_continuous f t Q h j).mul continuous_const)
  have hsum : (∫ ξ : ℝ, ∑ j ∈ J, ∑ h ∈ H j, G j h ξ) =
      ∑ j ∈ J, ∑ h ∈ H j, ∫ ξ : ℝ, G j h ξ := by
    rw [integral_finsetSum J (fun j _ => integrable_finsetSum (H j) (fun h _ => hG j h))]
    exact sum_congr rfl (fun j _ => integral_finsetSum (H j) (fun h _ => hG j h))
  calc
    _ = ∑ j ∈ J, ∑ h ∈ H j, ((1/Q : ℝ) : ℂ) * (∫ ξ : ℝ, G j h ξ) := by
      apply sum_congr rfl
      intro j hJ
      apply sum_congr rfl
      intro h _
      have he : (∫ ξ : ℝ, G j h ξ) =
          (∫ ξ : ℝ, separatedCutoff D M T ξ * fourier h ((-ξ/(j : ℝ) : ℝ) : UnitAddCircle)) *
            (f (t*j)*((Q/(j : ℝ) : ℝ) : ℂ)*ρ j h) := by
        rw [← integral_mul_const]
        apply integral_congr_ae
        filter_upwards with ξ
        dsimp only [G,separatedAlpha]
        ring
      rw [he,Complex.real_smul]
      push_cast
      have hQc : (Q : ℂ) ≠ 0 := by exact_mod_cast hQ.ne'
      have hjc : (j : ℂ) ≠ 0 := by exact_mod_cast (hj j hJ).ne'
      field_simp [hQc,hjc]
    _ = ((1/Q : ℝ) : ℂ) * (∑ j ∈ J, ∑ h ∈ H j, ∫ ξ : ℝ, G j h ξ) := by
      simp only [mul_sum]
    _ = _ := by
      rw [← hsum]
      congr 1
      apply integral_congr_ae
      filter_upwards with ξ
      simp only [G,mul_sum]
end TwinH2.Linnik
end
end
section
noncomputable section
open Finset MeasureTheory Real
open scoped BigOperators Classical FourierTransform
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
namespace TwinH2.Linnik
theorem separatedD_eq_mul {r t s : ℕ} (hts : t ∣ s) :
    separatedD r t s = (r : ℝ)*s := by
  unfold separatedD
  rw [← Nat.cast_mul,Nat.mul_assoc,Nat.mul_div_cancel' hts,Nat.cast_mul]
theorem separatedCutoff_CRT_common_support {r t s n : ℕ} (hts : t ∣ s) (hn : 0<n)
    {D₀ M : ℝ} (hD₀ : 0<D₀) (hDs : D₀≤(r : ℝ)*s) (hM : 4≤M) :
    tsupport (separatedCutoff (separatedD r t s) M (2/(n : ℝ))) ⊆
      Set.Icc 0 ((5*M/2)/D₀) := by
  rw [← separatedD_eq_mul (r := r) hts] at hDs
  have hD := hD₀.trans_le hDs
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hT : 2/(n : ℝ) ≤ M/2 := (div_le_self (by norm_num) hn').trans (by linarith)
  intro ξ hξ
  obtain ⟨hl,hu⟩ := separatedCutoff_tsupport_subset hD (by linarith) _ hξ
  refine ⟨(div_nonneg (sub_nonneg.mpr hT) hD.le).trans hl,hu.trans ?_⟩
  exact (div_le_div_of_nonneg_right (sub_le_self _ (by positivity)) hD.le).trans
    (div_le_div_of_nonneg_left (by positivity) hD₀ hDs)
theorem separatedCutoff_integral_Icc {D M : ℝ} (hD : 0<D) (hM : 0<M)
    (T : ℝ) (G : ℝ → ℂ) :
    (∫ ξ : ℝ, separatedCutoff D M T ξ * G ξ) =
    ∫ ξ in Set.Icc ((M/2-T)/D) ((5*M/2-T)/D), separatedCutoff D M T ξ * G ξ := by
  rw [← integral_indicator measurableSet_Icc]
  apply integral_congr_ae
  filter_upwards with ξ
  by_cases hx : ξ ∈ Set.Icc ((M/2-T)/D) ((5*M/2-T)/D)
  · simp [hx]
  have hz : separatedCutoff D M T ξ=0 := by
    by_contra hn
    exact hx (separatedCutoff_tsupport_subset hD hM T (subset_closure hn))
  simp [hx,hz]
theorem crtNonzeroFrequency_separated_sum {r t s n₁ n₂ : ℕ} (hr : 0<r) (ht : 0<t)
    (hs : 0<s) (hn₁ : 0<n₁) (hn : n₁.Coprime n₂) {M Q : ℝ} (hM : 0<M) (hQ : 0<Q)
    (f : ℕ → ℂ) (J : Finset ℕ) (H : ℕ → Finset ℤ) (hj : ∀ j ∈ J, 0<j)
    (hg : ∀ j ∈ J, (t*j).gcd s=t)
    (hc : ∀ j ∈ J, crtCompatible (r*(t*j)) (r*s) n₁ n₂) :
    let D := separatedD r t s
    let T := 2/(n₁ : ℝ)
    let ell := ((n₂ : ℤ)-n₁)/((r*t : ℕ) : ℤ)
    (∑ j ∈ J, ∑ h ∈ H j, f (t*j)*crtNonzeroFrequency M (r*(t*j)) (r*s) n₁ n₂ h) =
    ((1/Q : ℝ) : ℂ) * ∫ ξ in Set.Icc ((M/2-T)/D) ((5*M/2-T)/D),
      separatedCutoff D M T ξ * (∑ j ∈ J, ∑ h ∈ H j,
        separatedAlpha f t Q ξ h j * separatedInversePhase n₁ n₂ j (s/t) ell h) := by
  dsimp only
  by_cases hJ : J.Nonempty
  · obtain ⟨j₀,hj₀⟩ := hJ
    have hdiv : t ∣ s := hg j₀ hj₀ ▸ Nat.gcd_dvd_right (t*j₀) s
    have hv : 0<s/t := Nat.div_pos (Nat.le_of_dvd hs hdiv) ht
    have hD : 0<separatedD r t s := mul_pos (by exact_mod_cast Nat.mul_pos hr ht)
      (by exact_mod_cast hv)
    let T := 2/(n₁ : ℝ)
    let ρ (j : ℕ) := separatedInversePhase n₁ n₂ j (s/t) (((n₂ : ℤ)-n₁)/((r*t : ℕ) : ℤ))
    rw [← separatedCutoff_integral_Icc hD hM,← separated_weighted_grid f t hD hM hQ T J H hj ρ]
    apply sum_congr rfl
    intro j hj'
    apply sum_congr rfl
    intro h _
    rw [crtNonzeroFrequency_separated_row hr ht (hj j hj') hs hn₁ hn (hg j hj') (hc j hj') hM]
    dsimp only [ρ,T]
    ring
  · rw [Finset.not_nonempty_iff_eq_empty.mp hJ]
    simp
theorem crtNonzeroFrequency_separated_full_grid {r t s n₁ n₂ : ℕ}
    (hr : 0<r) (ht : 0<t) (hs : 0<s) (hn₁ : 0<n₁) (hn : n₁.Coprime n₂)
    {M Q : ℝ} (hM : 0<M) (hQ : 0<Q) (f : ℕ → ℂ)
    (J : Finset ℕ) (H : ℕ → Finset ℤ) (hj : ∀ j ∈ J, 0<j) :
    let D := separatedD r t s
    let T := 2/(n₁ : ℝ)
    let ell := ((n₂ : ℤ)-n₁)/((r*t : ℕ) : ℤ)
    (∑ j ∈ J, if (t*j).gcd s=t then
      ∑ h ∈ H j, f (t*j)*crtNonzeroFrequency M (r*(t*j)) (r*s) n₁ n₂ h else 0) =
    ((1/Q : ℝ) : ℂ) * ∫ ξ in Set.Icc ((M/2-T)/D) ((5*M/2-T)/D),
      separatedCutoff D M T ξ * (∑ j ∈ J, ∑ h ∈ H j, separatedAlpha f t Q ξ h j *
        (if (t*j).gcd s=t ∧ crtCompatible (r*(t*j)) (r*s) n₁ n₂
          then separatedInversePhase n₁ n₂ j (s/t) ell h else 0)) := by
  classical
  let P (j : ℕ) := (t*j).gcd s=t ∧ crtCompatible (r*(t*j)) (r*s) n₁ n₂
  let J' := J.filter P
  let ρ (j : ℕ) := separatedInversePhase n₁ n₂ j (s/t) (((n₂ : ℤ)-n₁)/((r*t : ℕ) : ℤ))
  have he := crtNonzeroFrequency_separated_sum hr ht hs hn₁ hn hM hQ f J' H
    (fun j h => hj j (mem_filter.mp h).1)
    (fun _ h => (mem_filter.mp h).2.1) (fun _ h => (mem_filter.mp h).2.2)
  calc
    _ = ∑ j ∈ J', ∑ h ∈ H j, f (t*j)*crtNonzeroFrequency M (r*(t*j)) (r*s) n₁ n₂ h := by
      rw [show J'=J.filter P from rfl,sum_filter]
      apply sum_congr rfl
      intro j _
      by_cases hg : (t*j).gcd s=t
      · by_cases hc : crtCompatible (r*(t*j)) (r*s) n₁ n₂
        · simp [hg,hc]
        · simp [hg,hc,crtNonzeroFrequency]
      · simp [hg]
    _ = _ := by
      rw [he]
      congr 1
      apply setIntegral_congr_fun measurableSet_Icc
      intro ξ _
      apply congrArg (fun z : ℂ => separatedCutoff (separatedD r t s) M (2/(n₁ : ℝ)) ξ*z)
      change (∑ j ∈ J.filter P, ∑ h ∈ H j, separatedAlpha f t Q ξ h j*ρ j h) =
        ∑ j ∈ J, ∑ h ∈ H j, separatedAlpha f t Q ξ h j*(if P j then ρ j h else 0)
      rw [sum_filter]
      apply sum_congr rfl
      intro j _
      change (if P j then ∑ h ∈ H j, separatedAlpha f t Q ξ h j*ρ j h else 0) =
        ∑ h ∈ H j, separatedAlpha f t Q ξ h j*(if P j then ρ j h else 0)
      by_cases hp : P j
      · rw [if_pos hp]
        exact sum_congr rfl (fun h _ => by rw [if_pos hp])
      · rw [if_neg hp]
        exact (sum_eq_zero (fun h _ => by rw [if_neg hp,mul_zero])).symm
end TwinH2.Linnik
end
end
section
noncomputable section
open Finset MeasureTheory Real
open scoped BigOperators Classical FourierTransform
namespace TwinH2.Linnik
theorem masked_natural_gcd_grid {r t s p d : ℕ} (hr : 0<r) (ht : 0<t) (hs : 0<s)
    (hp : 0<p) (hpd : p.Coprime d) {μ Q' : ℝ} (hμ : 0<μ) (hQ' : 0<Q')
    (D U : Finset ℕ) (H : ℕ) (f : ℕ → ℂ) (hU : ∀ j ∈ U, 0<j)
    (κ : ℕ → ℤ) (hκ : Function.Injective κ) :
    (∑ j ∈ U, if r*(t*j) ∈ D ∧ r*(t*s) ∈ D ∧ (t*j).gcd (t*s)=t then
        ∑ h ∈ Icc 1 H, f (t*j)*crtNonzeroFrequency μ (r*(t*j)) (r*(t*s)) p d (κ h)
      else 0) =
    ((1/Q' : ℝ) : ℂ) * ∫ ξ : ℝ, separatedCutoff (separatedD r t (t*s)) μ (2/(p : ℝ)) ξ *
      (∑ j ∈ U, ∑ h ∈ Icc 1 H, separatedAlpha f t Q' ξ (κ h) j *
        (if r*(t*j) ∈ D ∧ r*(t*s) ∈ D ∧ (t*j).gcd (t*s)=t ∧
            crtCompatible (r*(t*j)) (r*(t*s)) p d then
          separatedInversePhase p d j ((t*s)/t) (((d : ℤ)-p)/((r*t : ℕ) : ℤ)) (κ h) else 0)) := by
  let fm (q : ℕ) := if r*q ∈ D ∧ r*(t*s) ∈ D then f q else 0
  have hD : 0<separatedD r t (t*s) := by
    rw [separatedD_eq_mul (Nat.dvd_mul_right t s)]
    positivity
  have he := crtNonzeroFrequency_separated_full_grid hr ht (Nat.mul_pos ht hs) hp hpd hμ hQ'
    fm U (fun _ => (Icc 1 H).image κ) hU
  calc
    _ = ∑ j ∈ U, if (t*j).gcd (t*s)=t then
        ∑ z ∈ (Icc 1 H).image κ, fm (t*j)*crtNonzeroFrequency μ (r*(t*j)) (r*(t*s)) p d z else 0 := by
      apply sum_congr rfl
      intro j _
      simp only [sum_image hκ.injOn]
      by_cases ha : r*(t*j) ∈ D
      · by_cases hb : r*(t*s) ∈ D
        · simp [fm,ha,hb]
        · simp [fm,hb]
      · simp [fm,ha]
    _ = _ := by
      rw [he,← separatedCutoff_integral_Icc hD hμ]
      apply congrArg (fun z : ℂ => ((1/Q' : ℝ) : ℂ)*z)
      apply integral_congr_ae
      filter_upwards with ξ
      apply congrArg (fun z : ℂ => separatedCutoff (separatedD r t (t*s)) μ (2/(p : ℝ)) ξ*z)
      apply sum_congr rfl
      intro j _
      rw [sum_image hκ.injOn]
      apply sum_congr rfl
      intro h _
      by_cases ha : r*(t*j) ∈ D
      · by_cases hb : r*(t*s) ∈ D
        · simp [fm,ha,hb,separatedAlpha]
        · simp [fm,hb,separatedAlpha]
      · simp [fm,ha,separatedAlpha]
end TwinH2.Linnik
end
end
section
noncomputable section
open Finset MeasureTheory Real
open scoped BigOperators Classical FourierTransform
open TwinH2.BFISection8
namespace TwinH2.Linnik
def bfiColumnAlpha (f : ℕ → ℂ) (t : ℕ) (Q : ℝ) (U : Finset ℕ) (sign : ℤ)
    (ξ : ℝ) (h j : ℕ) : ℂ :=
  if j ∈ U ∧ j.Coprime 2 then
    separatedAlpha f t (Q/(2*(t : ℝ))) ξ (sign*(h : ℤ)) j else 0
def bfiOuterParity (t : ℕ) (x : ShiftRow) : Prop :=
  x.r.Coprime 2 ∧ t.Coprime 2 ∧ x.s.Coprime 2
def bfiOuterWeight (f : ℕ → ℂ) (t : ℕ) (μ ξ : ℝ) (x : ShiftRow) : ℂ :=
  if bfiOuterParity t x then
    (x.r : ℂ)*star (f (t*x.s))*separatedCutoff (separatedD x.r t (t*x.s)) μ (2/(x.p : ℝ)) ξ
  else 0
theorem bfiColumnAlpha_norm_le_one (f : ℕ → ℂ) {t : ℕ} (ht : 0<t) {Q : ℝ} (hQ : 0<Q)
    (U : Finset ℕ) (hU : ∀ j ∈ U, Q/(2*(t : ℝ))≤j ∧ ‖f (t*j)‖≤1)
    (sign : ℤ) (ξ : ℝ) (h j : ℕ) : ‖bfiColumnAlpha f t Q U sign ξ h j‖≤1 := by
  by_cases hu : j ∈ U ∧ j.Coprime 2
  · rw [bfiColumnAlpha,if_pos hu]
    exact separatedAlpha_norm_le_one f t (by positivity) ξ _ j (hU j hu.1).1 (hU j hu.1).2
  · simp only [bfiColumnAlpha,if_neg hu,norm_zero,zero_le_one]
theorem bfiOuterWeight_norm_le (f : ℕ → ℂ) (t : ℕ) (μ ξ : ℝ) (x : ShiftRow)
    (hf : ‖f (t*x.s)‖≤1) : ‖bfiOuterWeight f t μ ξ x‖≤(x.r : ℝ) := by
  by_cases hp : bfiOuterParity t x
  · rw [bfiOuterWeight,if_pos hp,norm_mul,norm_mul,norm_star,Complex.norm_natCast]
    calc
      _ ≤ ((x.r : ℝ)*1)*1 := mul_le_mul
        (mul_le_mul_of_nonneg_left hf (Nat.cast_nonneg _)) (norm_separatedCutoff_le _ _ _ _)
        (norm_nonneg _) (by positivity)
      _ = _ := by ring
  · simp [bfiOuterWeight,hp]
theorem bfiColumnAlpha_continuous (f : ℕ → ℂ) (t : ℕ) (Q : ℝ) (U : Finset ℕ)
    (sign : ℤ) (h j : ℕ) : Continuous (fun ξ : ℝ => bfiColumnAlpha f t Q U sign ξ h j) := by
  by_cases hu : j ∈ U ∧ j.Coprime 2
  · simp only [bfiColumnAlpha,if_pos hu,separatedAlpha,fourier_coe_apply]
    fun_prop
  · simp only [bfiColumnAlpha,if_neg hu]
    exact continuous_const
theorem bfiOuterWeight_continuous (f : ℕ → ℂ) (t : ℕ) (μ : ℝ) (x : ShiftRow) :
    Continuous (fun ξ : ℝ => bfiOuterWeight f t μ ξ x) := by
  by_cases hp : bfiOuterParity t x
  · simp only [bfiOuterWeight,if_pos hp]
    exact continuous_const.mul (separatedCutoff_continuous _ _ _)
  · simp only [bfiOuterWeight,if_neg hp]
    exact continuous_const
theorem bfi_signed_row_continuous (A : ℤ) (H J : ℕ) (f : ℕ → ℂ) (t : ℕ) (Q : ℝ)
    (U : Finset ℕ) (sign : ℤ) (x : ShiftRow) :
    Continuous (fun ξ : ℝ => bfiRowValue A H J (bfiColumnAlpha f t Q U sign ξ) (x.p*x.s) x.d x.k) := by
  unfold bfiRowValue
  exact continuous_finsetSum _ (fun y _ =>
    (bfiColumnAlpha_continuous f t Q U sign y.1 y.2).mul continuous_const)
theorem bfiOuterCutoff_common_support {M μ R Q : ℝ} (hM : 4≤M) (hμ : M≤μ) (hμ' : μ≤2*M)
    (hR : 0<R) (hQ : 0<Q) (t : ℕ) (x : ShiftRow) (hp : 0<x.p)
    (hr : R≤(x.r : ℝ)) (hs : Q/2≤((t*x.s : ℕ) : ℝ)) :
    tsupport (separatedCutoff (separatedD x.r t (t*x.s)) μ (2/(x.p : ℝ))) ⊆
      Set.Icc 0 (10*M/(R*Q)) := by
  have hRQ : 0<R*Q := mul_pos hR hQ
  have hprod : R*Q/2≤(x.r : ℝ)*((t*x.s : ℕ) : ℝ) := by
    calc
      _ = R*(Q/2) := by ring
      _ ≤ _ := mul_le_mul hr hs (by positivity) (Nat.cast_nonneg _)
  have hz := separatedCutoff_CRT_common_support (r := x.r) (Nat.dvd_mul_right t x.s)
    hp (show 0<R*Q/2 by positivity) hprod (hM.trans hμ)
  intro ξ hξ
  obtain ⟨hl,hu⟩ := hz hξ
  refine ⟨hl,hu.trans ?_⟩
  rw [show (5*μ/2)/(R*Q/2)=(5*μ)/(R*Q) by field_simp]
  exact div_le_div_of_nonneg_right (by linarith) hRQ.le
end TwinH2.Linnik
end
end
section
noncomputable section
open Finset
open scoped BigOperators Classical
open TwinH2.BFISection8
namespace TwinH2.Linnik
theorem bfi_extend_odd_columns (f : ℕ → ℂ) (t : ℕ) (Q ξ : ℝ)
    (U : Finset ℕ) (sign A : ℤ) (H J : ℕ) (hU : U ⊆ Icc 1 J) (x : ShiftRow) :
    (∑ j ∈ U, ∑ h ∈ Icc 1 H, separatedAlpha f t (Q/(2*(t : ℝ))) ξ (sign*(h : ℤ)) j *
      (if bfiOuterParity t x then
        if j.Coprime 2 then atom A (x.p*x.s) x.d x.k (h,j) else 0 else 0)) =
    if bfiOuterParity t x then
      bfiRowValue A H J (bfiColumnAlpha f t Q U sign ξ) (x.p*x.s) x.d x.k else 0 := by
  by_cases hp : bfiOuterParity t x
  · simp only [if_pos hp,bfiRowValue,sum_product]
    rw [Finset.sum_comm (s := Icc 1 H) (t := Icc 1 J)]
    calc
      _ = ∑ j ∈ U, ∑ h ∈ Icc 1 H,
            bfiColumnAlpha f t Q U sign ξ h j * atom A (x.p*x.s) x.d x.k (h,j) := by
        apply sum_congr rfl
        intro j hj
        apply sum_congr rfl
        intro h _
        by_cases hodd : j.Coprime 2
        · simp only [bfiColumnAlpha,if_pos (show j ∈ U ∧ j.Coprime 2 from ⟨hj,hodd⟩),if_pos hodd]
        · simp only [bfiColumnAlpha,if_neg (fun z : j ∈ U ∧ j.Coprime 2 => hodd z.2),
            if_neg hodd,zero_mul,mul_zero]
      _ = _ := sum_subset hU (fun j _ hj => sum_eq_zero (fun h _ => by
        simp only [bfiColumnAlpha,if_neg (fun z : j ∈ U ∧ j.Coprime 2 => hj z.1),zero_mul]))
  · simp only [if_neg hp,mul_zero,sum_const_zero]
end TwinH2.Linnik
end
end
section
noncomputable section
open Finset MeasureTheory
open scoped BigOperators Classical FourierTransform
open TwinH2.BFISection8
namespace TwinH2.Linnik
theorem bfiSignedPhysicalRow_integral_of_atom (D U : Finset ℕ) {t H J : ℕ} (ht : 0<t)
    {μ Q : ℝ} (hμ : 0<μ) (hQ : 0<Q) (hU : U ⊆ Icc 1 J) (f : ℕ → ℂ)
    (forward positiveFrequency : Bool) (x : ShiftRow) (hr : 0<x.r) (hs : 0<x.s)
    (hp : 0<x.p) (hpd : x.p.Coprime x.d)
    (hmask : ∀ j ∈ U, ∀ h ∈ Icc 1 H,
      (if x.r*(t*j) ∈ D ∧ x.r*(t*x.s) ∈ D ∧ (t*j).gcd (t*x.s)=t ∧
          crtCompatible (x.r*(t*j)) (x.r*(t*x.s)) x.p x.d then
        separatedInversePhase x.p x.d j ((t*x.s)/t) (((x.d : ℤ)-x.p)/((x.r*t : ℕ) : ℤ))
          (rowSign positiveFrequency*(h : ℤ)) else 0) =
      (if bfiOuterParity t x then if j.Coprime 2 then
        atom (signedAtomParameter forward positiveFrequency) (x.p*x.s) x.d x.k (h,j) else 0 else 0)) :
    bfiSignedPhysicalRow D U t H μ f positiveFrequency x =
      ((1/(Q/(2*(t : ℝ))) : ℝ) : ℂ) * ∫ ξ : ℝ,
        separatedCutoff (separatedD x.r t (t*x.s)) μ (2/(x.p : ℝ)) ξ *
        (if bfiOuterParity t x then bfiRowValue (signedAtomParameter forward positiveFrequency) H J
          (bfiColumnAlpha f t Q U (rowSign positiveFrequency) ξ) (x.p*x.s) x.d x.k else 0) := by
  have hi : Function.Injective (fun h : ℕ => rowSign positiveFrequency*(h : ℤ)) := by
    intro a b he
    have hz : rowSign positiveFrequency ≠ 0 := by cases positiveFrequency <;> decide
    exact_mod_cast mul_left_cancel₀ hz he
  unfold bfiSignedPhysicalRow
  rw [masked_natural_gcd_grid hr ht hs hp hpd hμ (show 0<Q/(2*(t : ℝ)) by positivity)
    D U H f (fun j hj => (mem_Icc.mp (hU hj)).1) _ hi]
  apply congrArg (fun z : ℂ => ((1/(Q/(2*(t : ℝ))) : ℝ) : ℂ)*z)
  apply integral_congr_ae
  filter_upwards with ξ
  apply congrArg (fun z : ℂ => separatedCutoff (separatedD x.r t (t*x.s)) μ (2/(x.p : ℝ)) ξ*z)
  rw [← bfi_extend_odd_columns f t Q ξ U (rowSign positiveFrequency)
    (signedAtomParameter forward positiveFrequency) H J hU x]
  apply sum_congr rfl
  intro j hj
  apply sum_congr rfl
  intro h hh
  rw [hmask j hj h hh]
end TwinH2.Linnik
end
end
section
noncomputable section
open Finset MeasureTheory Real
open scoped BigOperators Classical FourierTransform
open TwinH2.BFISection8
namespace TwinH2.Linnik
private theorem cutoff_integral_common {D μ T b : ℝ} (F : ℝ → ℂ)
    (hs : tsupport (separatedCutoff D μ T) ⊆ Set.Icc 0 b) :
    (∫ ξ : ℝ, separatedCutoff D μ T ξ*F ξ) =
    ∫ ξ in Set.Icc 0 b, separatedCutoff D μ T ξ*F ξ := by
  rw [← integral_indicator measurableSet_Icc]
  apply integral_congr_ae
  filter_upwards with ξ
  by_cases hx : ξ ∈ Set.Icc 0 b
  · simp [hx]
  have hz : separatedCutoff D μ T ξ=0 := by
    by_contra hn
    exact hx (hs (subset_closure hn))
  simp [hx,hz]
theorem bfi_merge_row_integrals {M μ R Q : ℝ} (hM : 4≤M) (hμ : M≤μ) (hμ' : μ≤2*M)
    (hR : 0<R) (hQ : 0<Q) (t : ℕ) (A sign : ℤ) (H J : ℕ) (U : Finset ℕ)
    (f : ℕ → ℂ) (O : Finset ShiftRow)
    (hO : ∀ x ∈ O, 0<x.p ∧ R≤(x.r : ℝ) ∧ Q/2≤((t*x.s : ℕ) : ℝ))
    (row : ShiftRow → ℂ)
    (hrow : ∀ x ∈ O, row x = ((1/(Q/(2*(t : ℝ))) : ℝ) : ℂ) * ∫ ξ : ℝ,
      separatedCutoff (separatedD x.r t (t*x.s)) μ (2/(x.p : ℝ)) ξ *
        (if bfiOuterParity t x then
          bfiRowValue A H J (bfiColumnAlpha f t Q U sign ξ) (x.p*x.s) x.d x.k else 0)) :
    (∑ x ∈ O, (x.r : ℂ)*star (f (t*x.s))*row x) =
    ((2*(t : ℝ)/Q : ℝ) : ℂ) * ∫ ξ in Set.Icc 0 (10*M/(R*Q)),
      ∑ x ∈ O, bfiOuterWeight f t μ ξ x *
        bfiRowValue A H J (bfiColumnAlpha f t Q U sign ξ) (x.p*x.s) x.d x.k := by
  let B (x : ShiftRow) (ξ : ℝ) := bfiRowValue A H J (bfiColumnAlpha f t Q U sign ξ) (x.p*x.s) x.d x.k
  let W (x : ShiftRow) (ξ : ℝ) := bfiOuterWeight f t μ ξ x
  let I := Set.Icc 0 (10*M/(R*Q))
  have hscale : (1/(Q/(2*(t : ℝ))) : ℝ)=2*(t : ℝ)/Q := by rw [one_div,inv_div]
  have hi (x : ShiftRow) : IntegrableOn (fun ξ => W x ξ*B x ξ) I :=
    ((bfiOuterWeight_continuous f t μ x).mul
      (bfi_signed_row_continuous A H J f t Q U sign x)).continuousOn.integrableOn_Icc
  calc
    _ = ∑ x ∈ O, ((2*(t : ℝ)/Q : ℝ) : ℂ) * (∫ ξ in I, W x ξ*B x ξ) := by
      apply sum_congr rfl
      intro x hx
      obtain ⟨hp,hr,hs⟩ := hO x hx
      have hcut := bfiOuterCutoff_common_support hM hμ hμ' hR hQ t x hp hr hs
      let F (ξ : ℝ) := if bfiOuterParity t x then B x ξ else 0
      have he : (x.r : ℂ)*star (f (t*x.s)) * (∫ ξ in I,
          separatedCutoff (separatedD x.r t (t*x.s)) μ (2/(x.p : ℝ)) ξ*F ξ) =
          ∫ ξ in I, W x ξ*B x ξ := by
        rw [← integral_const_mul]
        apply setIntegral_congr_fun measurableSet_Icc
        intro ξ _
        by_cases ho : bfiOuterParity t x <;> simp [W,F,bfiOuterWeight,ho,mul_assoc]
      rw [hrow x hx,hscale,cutoff_integral_common F hcut]
      change _ = _ * (∫ ξ in I, W x ξ*B x ξ)
      rw [← he]
      ring
    _ = _ := by
      rw [integral_finsetSum O (fun x _ => hi x),mul_sum]
end TwinH2.Linnik
end
end
section
noncomputable section
open Finset Filter MeasureTheory Real
open scoped BigOperators Classical FourierTransform
open TwinH2.PrimeConditions TwinH2.Dispersion TwinH2.BFISection8
namespace TwinH2.Linnik
theorem bfiColumnAlpha_norm_le_of_dyadic (f : ℕ → ℂ) {t : ℕ} (ht : 0<t)
    {Q : ℝ} (hQ : 0<Q) (U : Finset ℕ)
    (hU : ∀ j ∈ U, Q/2≤((t*j : ℕ) : ℝ) ∧ ‖f (t*j)‖≤1)
    (sign : ℤ) (ξ : ℝ) (h j : ℕ) : ‖bfiColumnAlpha f t Q U sign ξ h j‖≤1 := by
  apply bfiColumnAlpha_norm_le_one f ht hQ U _ sign ξ h j
  intro j hj
  obtain ⟨hscale,hf⟩ := hU j hj
  rw [Nat.cast_mul] at hscale
  refine ⟨(div_le_iff₀ (show 0<2*(t : ℝ) by positivity)).mpr ?_,hf⟩
  calc
    _ ≤ 2*((t : ℝ)*j) := by linarith
    _ = _ := by ring
theorem rotated_signed_rows_common_integral :
    ∀ᶠ Y : ℝ in atTop, ∀ a b c : ℝ, h2BoxAngles a b c →
    let u := min b c
    let D := boxModuli (Y^(541/1000 : ℝ))
    let P := boxPrimes (Y^u)
    ∀ {M μ R Q : ℝ}, 4≤M → M≤μ → μ≤2*M → 0<R → 0<Q →
    ∀ (t H J : ℕ), 0<t → ∀ (U : Finset ℕ), U ⊆ Icc 1 J →
    (∀ j ∈ U, t*j ∈ Icc 1 ⌊Y^(542/1000-u)⌋₊) →
    ∀ (O : Finset ShiftRow) (forward positiveFrequency : Bool),
    (∀ x ∈ O, x.r ∈ Icc 1 ⌊Y^(u-1/1000)⌋₊ ∧ t*x.s ∈ Icc 1 ⌊Y^(542/1000-u)⌋₊ ∧
      x.p ∈ P ∧ x.d ∈ P ∧ x.p≠x.d ∧ shiftAt forward t x ∧
      R≤(x.r : ℝ) ∧ Q/2≤((t*x.s : ℕ) : ℝ)) →
    ∀ f : ℕ → ℂ,
    (∑ x ∈ O, (x.r : ℂ)*star (f (t*x.s))*bfiSignedPhysicalRow D U t H μ f positiveFrequency x) =
    ((2*(t : ℝ)/Q : ℝ) : ℂ) * ∫ ξ in Set.Icc 0 (10*M/(R*Q)),
      ∑ x ∈ O, bfiOuterWeight f t μ ξ x *
        bfiRowValue (signedAtomParameter forward positiveFrequency) H J
          (bfiColumnAlpha f t Q U (rowSign positiveFrequency) ξ) (x.p*x.s) x.d x.k := by
  filter_upwards [rotated_full_grid_mask_atom,eventually_ge_atTop (1 : ℝ)] with Y hmask hY
  intro a b c hang
  dsimp only
  intro M μ R Q hM hμ hμ' hR hQ t H J ht U hUJ hU O forward positiveFrequency hO f
  have hY' : 0≤Y := (by norm_num : (0 : ℝ)≤1).trans hY
  have hpPrime (p : ℕ) (hp : p ∈ boxPrimes (Y^(min b c))) : p.Prime :=
    (mem_boxPrimes_data (Real.rpow_nonneg hY' _) hp).1
  apply bfi_merge_row_integrals hM hμ hμ' hR hQ t (signedAtomParameter forward positiveFrequency)
    (rowSign positiveFrequency) H J U f O
  · intro x hx
    obtain ⟨_,_,hp,_,_,_,hr,hs⟩ := hO x hx
    exact ⟨(hpPrime x.p hp).pos,hr,hs⟩
  · intro x hx
    obtain ⟨hr,hs,hp,hd,hne,hshift,_,_⟩ := hO x hx
    have pp := hpPrime x.p hp
    have dp := hpPrime x.d hd
    have hpd := pp.coprime_iff_not_dvd.mpr (fun h => hne ((Nat.prime_dvd_prime_iff_eq pp dp).mp h))
    apply bfiSignedPhysicalRow_integral_of_atom _ U ht (by linarith) hQ hUJ f
      forward positiveFrequency x (mem_Icc.mp hr).1
      (Nat.pos_of_mul_pos_left (mem_Icc.mp hs).1) pp.pos hpd
    intro j hj h hh
    have he := hmask a b c hang x.r t x.s x.p x.d j x.k h hr (hU j hj) hs hp hd hne
      (mem_Icc.mp hh).1 forward positiveFrequency hshift
    have sameTest (P : Prop) (a b : ℂ) (d e : Decidable P) :
        @ite ℂ P d a b = @ite ℂ P e a b := by rw [Subsingleton.elim d e]
    exact he.trans (sameTest _ _ _ _ _)
end TwinH2.Linnik
end
end
section
noncomputable section
open Finset Real Filter
open scoped BigOperators Classical
open TwinH2.Dispersion TwinH2.BFISection8
namespace TwinH2.Linnik
private theorem distinct_shift_primes {x : ShiftRow} {t : ℕ} {forward : Bool}
    (ht : 0<t) (hr : 0<x.r) (hk : 0<x.k) (h : shiftAt forward t x) : x.p≠x.d := by
  have hstep := Nat.mul_pos hr (Nat.mul_pos ht hk)
  cases forward
  · change x.p=x.d+x.r*(t*x.k) at h
    omega
  · change x.d=x.p+x.r*(t*x.k) at h
    omega
theorem physical_signed_rows_price (forward positiveFrequency : Bool) :
    ∃ B : ℝ, 0<B ∧ ∀ᶠ Y : ℝ in atTop, ∀ a b c : ℝ, h2BoxAngles a b c →
    let u := min b c
    let M := Y^(1-u)
    let P := boxPrimes (Y^u)
    ∀ Q R μ : ℝ, 1≤Q → Q≤2*Y^(542/1000-u) → 1≤R → R≤2*Y^(u-1/1000) →
    4≤M → M≤μ → μ≤2*M → ∀ t : ℕ, 0<t → (t:ℝ)≤Q →
    ∀ U V : Finset ℕ,
    (∀ j∈U, t*j∈Icc 1 ⌊Y^(542/1000-u)⌋₊ ∧ Q/2≤((t*j:ℕ):ℝ) ∧ ((t*j:ℕ):ℝ)≤Q) →
    (∀ r∈V, r∈Icc 1 ⌊Y^(u-1/1000)⌋₊ ∧ R≤(r:ℝ) ∧ (r:ℝ)≤2*R) →
    ∀ O : Finset ShiftRow,
    (∀ x∈O, x.r∈V ∧ x.s∈U ∧ x.p∈P ∧ x.d∈P ∧ 0<x.k ∧ shiftAt forward t x) →
    ∀ f : ℕ→ℂ, (∀ j∈U, ‖f (t*j)‖≤1) →
    ‖∑ x ∈ O, (x.r:ℂ)*star (f (t*x.s))*
       bfiSignedPhysicalRow (boxModuli (Y^(541/1000:ℝ))) U t
         (bfiFrequencyHeight (Y^(1/100000:ℝ)) M Q R t) μ f positiveFrequency x‖
      ≤ B*Y^(1+u)/((t:ℝ)*Y^(133/100000:ℝ)) := by
  have hA : signedAtomParameter forward positiveFrequency ≠ 0 := by
    rcases signedAtomParameter_values forward positiveFrequency with h | h <;> rw [h] <;> norm_num
  obtain ⟨B,hB,hprice⟩ := rotated_cell_integral _ hA
  refine ⟨B,hB,?_⟩
  filter_upwards [hprice,rotated_signed_rows_common_integral] with Y he hid
  intro a b c hang
  dsimp only
  intro Q R μ hQ hQa hR hRa hM hμ hμ' t ht htQ U V hU hV O hO f hf
  let u := min b c
  let M := Y^(1-u)
  let H := bfiFrequencyHeight (Y^(1/100000:ℝ)) M Q R t
  let J := ⌊2*(Q/(t:ℝ))⌋₊
  have ht0 : 0<(t:ℝ) := by exact_mod_cast ht
  have hQ0 := zero_lt_one.trans_le hQ
  have hR0 := zero_lt_one.trans_le hR
  have hsmall (j : ℕ) (hj : j∈U) : 0<j ∧ (j:ℝ)≤Q/t := by
    obtain ⟨hm,_,hu⟩ := hU j hj
    rw [Nat.cast_mul] at hu
    exact ⟨Nat.pos_of_mul_pos_left (mem_Icc.mp hm).1,
      (le_div_iff₀ ht0).mpr ((mul_comm (j:ℝ) (t:ℝ)).le.trans hu)⟩
  have hUJ : U ⊆ Icc 1 J := by
    intro j hj
    obtain ⟨h0,hu⟩ := hsmall j hj
    exact mem_Icc.mpr ⟨h0,Nat.le_floor (show (j:ℝ)≤2*(Q/t) by linarith [div_pos hQ0 ht0])⟩
  have hIntegral := hid a b c hang hM hμ hμ' hR0 hQ0 t H J ht U hUJ
    (fun j hj => (hU j hj).1) O forward positiveFrequency (fun x hx => by
      obtain ⟨hr,hs,hp,hd,hk,hshift⟩ := hO x hx
      exact ⟨(hV _ hr).1,(hU _ hs).1,hp,hd,
        distinct_shift_primes ht (mem_Icc.mp (hV _ hr).1).1 hk hshift,hshift,
        (hV _ hr).2.1,(hU _ hs).2.1⟩) f
  have hbound := he a b c hang Q R hQ hQa hR hRa t ht htQ U V hsmall
    (fun r hr => (hV r hr).2) O forward (fun x hx => by
      obtain ⟨hr,hs,hp,hd,hk,hshift⟩ := hO x hx
      exact ⟨hp,hd,hs,hr,hk,hshift⟩)
    (bfiOuterWeight f t μ) (bfiColumnAlpha f t Q U (rowSign positiveFrequency))
    (fun ξ x hx => (bfiOuterWeight_norm_le f t μ ξ x (hf x.s (hO x hx).2.1)).trans
      (hV x.r (hO x hx).1).2.2)
    (fun ξ h j => bfiColumnAlpha_norm_le_of_dyadic f ht hQ0 U
      (fun k hk => ⟨(hU k hk).2.1,hf k hk⟩) _ ξ h j)
  rw [hIntegral]
  simpa only [Complex.real_smul,H,J,M,u,bfiFrequencyHeight] using hbound
end TwinH2.Linnik
end
end
section
noncomputable section
open Finset
open scoped BigOperators Classical
namespace TwinH2.BFISection8
abbrev PhysicalRowIndex := (ℕ × ℕ) × (ℕ × ℕ)
def physicalShiftGuard (forward : Bool) (t r p d : ℕ) : Prop :=
  (if forward then p<d else d<p) ∧ Nat.ModEq (r*t) p d
def physicalShiftRow (forward : Bool) (t : ℕ) (z : PhysicalRowIndex) : ShiftRow :=
  let r := z.1.1
  let s := z.1.2
  let p := z.2.1
  let d := z.2.2
  ⟨p,s,d,r,(if forward then d-p else p-d)/(r*t)⟩
def physicalShiftRows (forward : Bool) (t : ℕ) (V U P : Finset ℕ) : Finset ShiftRow :=
  (((V ×ˢ U) ×ˢ (P ×ˢ P)).filter
    (fun z => physicalShiftGuard forward t z.1.1 z.2.1 z.2.2)).image (physicalShiftRow forward t)
private theorem physicalShiftRow_injective (forward : Bool) (t : ℕ) :
    Function.Injective (physicalShiftRow forward t) := by
  intro x y he
  exact Prod.ext (Prod.ext (congrArg ShiftRow.r he) (congrArg ShiftRow.s he))
    (Prod.ext (congrArg ShiftRow.p he) (congrArg ShiftRow.d he))
theorem physical_shift_sum_reindex (forward : Bool) (t : ℕ) (V U P : Finset ℕ)
    (F : ShiftRow → ℂ) :
    (∑ r ∈ V, ∑ s ∈ U, ∑ p ∈ P, ∑ d ∈ P,
      if physicalShiftGuard forward t r p d then F (physicalShiftRow forward t ((r,s),(p,d))) else 0) =
    ∑ x ∈ physicalShiftRows forward t V U P, F x := by
  unfold physicalShiftRows
  rw [sum_image (physicalShiftRow_injective forward t).injOn,sum_filter]
  simp only [sum_product]
private theorem modEq_positive_shift {m p d : ℕ} (hm : 0 < m)
    (hd : p<d) (hmod : Nat.ModEq m p d) :
    0<(d-p)/m ∧ d=p+m*((d-p)/m) := by
  have hdiv := (Nat.modEq_iff_dvd' hd.le).mp hmod
  have he := Nat.mul_div_cancel' hdiv
  exact ⟨Nat.div_pos (Nat.le_of_dvd (Nat.sub_pos_of_lt hd) hdiv) hm,by omega⟩
theorem physical_shift_rows_spec (forward : Bool) (t : ℕ) (ht : 0<t)
    (V U P : Finset ℕ) (hV : ∀ r∈V, 0<r) {x : ShiftRow}
    (hx : x∈physicalShiftRows forward t V U P) :
    x.r∈V ∧ x.s∈U ∧ x.p∈P ∧ x.d∈P ∧ 0<x.k ∧ shiftAt forward t x := by
  obtain ⟨⟨⟨r,s⟩,p,d⟩,hz,rfl⟩ := mem_image.mp hx
  obtain ⟨hprod,hguard⟩ := mem_filter.mp hz
  obtain ⟨h₁,h₂⟩ := mem_product.mp hprod
  obtain ⟨hr,hs⟩ := mem_product.mp h₁
  obtain ⟨hp,hd⟩ := mem_product.mp h₂
  refine ⟨hr,hs,hp,hd,?_⟩
  have hrt := Nat.mul_pos (hV r hr) ht
  obtain ⟨hdir,hm⟩ := hguard
  cases forward
  · change d<p at hdir
    change 0<(p-d)/(r*t) ∧ p=d+r*(t*((p-d)/(r*t)))
    simpa only [Nat.mul_assoc] using modEq_positive_shift hrt hdir hm.symm
  · change p<d at hdir
    change 0<(d-p)/(r*t) ∧ d=p+r*(t*((d-p)/(r*t)))
    simpa only [Nat.mul_assoc] using modEq_positive_shift hrt hdir hm
end TwinH2.BFISection8
end
end
section
noncomputable section
open Finset Real
open scoped BigOperators Classical
namespace TwinH2.Linnik
abbrev BoxKernel := ℕ → ℕ → ℕ → ℕ → ℕ → ℂ
def bfiCellSum (P U V : Finset ℕ) (F : BoxKernel) : ℂ :=
  ∑ r ∈ V, ∑ i ∈ U, ∑ j ∈ U, ∑ p ∈ P, ∑ n ∈ P, F r i j p n
theorem bfiCellSum_sub (P U V : Finset ℕ) (F G : BoxKernel) :
    bfiCellSum P U V F - bfiCellSum P U V G =
      bfiCellSum P U V (fun r i j p n => F r i j p n-G r i j p n) := by
  simp only [bfiCellSum,sum_sub_distrib]
theorem bfiCell_real_projection (P U V : Finset ℕ) (W F : BoxKernel) :
    2*(bfiCellSum P U V (fun r i j p n => W r i j p n*((F r i j p n).re:ℂ))).re =
    (bfiCellSum P U V (fun r i j p n => W r i j p n*F r i j p n)).re +
    (bfiCellSum P U V (fun r i j p n => star (W r i j p n)*F r i j p n)).re := by
  have h (w z : ℂ) : 2*(w*(z.re:ℂ)).re=(w*z).re+(star w*z).re := by
    simp [Complex.mul_re]
    ring
  simp only [bfiCellSum,Complex.re_sum,mul_sum,h,sum_add_distrib]
private theorem sum_norm_le_card {ι : Type*} (S : Finset ι) (F : ι → ℂ) (B : ℝ)
    (h : ∀ i ∈ S, ‖F i‖ ≤ B) : ‖∑ i ∈ S, F i‖ ≤ S.card*B := by
  apply (norm_sum_le _ _).trans
  simpa only [sum_const,nsmul_eq_mul] using sum_le_sum h
theorem bfiCellSum_norm (P U V : Finset ℕ) (F : BoxKernel) {B : ℝ}
    (h : ∀ r ∈ V, ∀ i ∈ U, ∀ j ∈ U, ∀ p ∈ P, ∀ n ∈ P, ‖F r i j p n‖ ≤ B) :
    ‖bfiCellSum P U V F‖ ≤ (V.card:ℝ)*U.card^2*P.card^2*B := by
  unfold bfiCellSum
  apply (sum_norm_le_card _ _ _ (fun r hr =>
    sum_norm_le_card _ _ _ (fun i hi =>
      sum_norm_le_card _ _ _ (fun j hj =>
        sum_norm_le_card _ _ _ (fun p hp =>
          sum_norm_le_card _ _ B (h r hr i hi j hj p hp)))))).trans_eq
  ring
end TwinH2.Linnik
end
end
section
noncomputable section
open Finset
open scoped BigOperators Classical
open TwinH2.BFISection8
namespace TwinH2.Linnik
def reducedGcdAxis (t : ℕ) (U : Finset ℕ) : Finset ℕ :=
  (U.filter (t ∣ ·)).image (·/t)
theorem mem_reducedGcdAxis {t j : ℕ} (ht : 0<t) (U : Finset ℕ) :
    j∈reducedGcdAxis t U ↔ t*j∈U := by
  constructor
  · intro h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    obtain ⟨hm,hd⟩ := mem_filter.mp hi
    rwa [Nat.mul_div_cancel' hd]
  · intro h
    exact mem_image.mpr ⟨t*j,mem_filter.mpr ⟨h,dvd_mul_right ..⟩,Nat.mul_div_cancel_left j ht⟩
private theorem sum_divisible_to_axis (t : ℕ) (_ht : 0<t) (U : Finset ℕ) (f : ℕ → ℂ) :
    (∑ i ∈ U, if t∣i then f i else 0) = ∑ j ∈ reducedGcdAxis t U, f (t*j) := by
  let T := U.filter (t∣·)
  have hinj : Set.InjOn (fun i : ℕ => i/t) T := by
    intro i hi b hb he
    exact (Nat.mul_div_cancel' (mem_filter.mp hi).2).symm.trans
      ((congrArg (t*·) he).trans (Nat.mul_div_cancel' (mem_filter.mp hb).2))
  unfold reducedGcdAxis
  rw [sum_image hinj,← sum_filter]
  apply sum_congr rfl
  intro i hi
  rw [Nat.mul_div_cancel' (mem_filter.mp hi).2]
theorem sum_gcd_fiber_to_axes (t : ℕ) (ht : 0<t) (U : Finset ℕ) (F : ℕ → ℕ → ℂ) :
    (∑ i ∈ U, ∑ b ∈ U, if i.gcd b=t then F i b else 0) =
    ∑ j ∈ reducedGcdAxis t U, ∑ s ∈ reducedGcdAxis t U,
      if j.Coprime s then F (t*j) (t*s) else 0 := by
  calc
    _ = ∑ i ∈ U, if t∣i then
        ∑ b ∈ U, if t∣b then (if i.gcd b=t then F i b else 0) else 0 else 0 := by
      apply sum_congr rfl
      intro i _
      by_cases hi : t∣i
      · rw [if_pos hi]
        apply sum_congr rfl
        intro b _
        by_cases hb : t∣b
        · rw [if_pos hb]
        · have hne : i.gcd b ≠ t := fun he => hb (he ▸ Nat.gcd_dvd_right i b)
          rw [if_neg hb,if_neg hne]
      · rw [if_neg hi]
        apply sum_eq_zero
        intro b _
        have hne : i.gcd b ≠ t := fun he => hi (he ▸ Nat.gcd_dvd_left i b)
        rw [if_neg hne]
    _ = _ := by
      simp_rw [sum_divisible_to_axis t ht U,reduced_gcd_eq_iff ht]
private theorem move_column (U P : Finset ℕ) (F : ℕ → ℕ → ℕ → ℕ → ℂ) :
    (∑ j ∈ U, ∑ s ∈ U, ∑ p ∈ P, ∑ d ∈ P, F j s p d) =
    ∑ s ∈ U, ∑ p ∈ P, ∑ d ∈ P, ∑ j ∈ U, F j s p d := by
  calc
    _ = ∑ s ∈ U, ∑ j ∈ U, ∑ p ∈ P, ∑ d ∈ P, F j s p d := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro s _
      calc
        _ = ∑ p ∈ P, ∑ j ∈ U, ∑ d ∈ P, F j s p d := sum_comm
        _ = _ := sum_congr rfl (fun _ _ => sum_comm)
theorem bfiCellSum_gcd_shift_reindex (P U V : Finset ℕ) (t : ℕ) (ht : 0<t)
    (forward : Bool) (F : BoxKernel) :
    bfiCellSum P U V (fun r i b p d =>
      if i.gcd b=t ∧ physicalShiftGuard forward t r p d then F r i b p d else 0) =
    ∑ x ∈ physicalShiftRows forward t V (reducedGcdAxis t U) P,
      ∑ j ∈ reducedGcdAxis t U, if j.Coprime x.s then F x.r (t*j) (t*x.s) x.p x.d else 0 := by
  let T := reducedGcdAxis t U
  let G := physicalShiftGuard forward t
  unfold bfiCellSum
  calc
    _ = ∑ r ∈ V, ∑ i ∈ U, ∑ b ∈ U, if i.gcd b=t then
          ∑ p ∈ P, ∑ d ∈ P, if G r p d then F r i b p d else 0 else 0 := by
      apply sum_congr rfl; intro r _
      apply sum_congr rfl; intro i _
      apply sum_congr rfl; intro b _
      by_cases he : i.gcd b=t <;> simp [he,G]
    _ = ∑ r ∈ V, ∑ j ∈ T, ∑ s ∈ T, if j.Coprime s then
          ∑ p ∈ P, ∑ d ∈ P, if G r p d then F r (t*j) (t*s) p d else 0 else 0 :=
      sum_congr rfl (fun r _ => sum_gcd_fiber_to_axes t ht U (fun i b =>
        ∑ p ∈ P, ∑ d ∈ P, if G r p d then F r i b p d else 0))
    _ = ∑ r ∈ V, ∑ j ∈ T, ∑ s ∈ T, ∑ p ∈ P, ∑ d ∈ P, if G r p d then
          (if j.Coprime s then F r (t*j) (t*s) p d else 0) else 0 := by
      apply sum_congr rfl; intro r _
      apply sum_congr rfl; intro j _
      apply sum_congr rfl; intro s _
      by_cases he : j.Coprime s
      · simp only [if_pos he]
      · simp only [if_neg he,ite_self,sum_const_zero]
    _ = ∑ r ∈ V, ∑ s ∈ T, ∑ p ∈ P, ∑ d ∈ P, ∑ j ∈ T, if G r p d then
          (if j.Coprime s then F r (t*j) (t*s) p d else 0) else 0 :=
      sum_congr rfl (fun r _ => move_column T P (fun j s p d =>
        if G r p d then (if j.Coprime s then F r (t*j) (t*s) p d else 0) else 0))
    _ = ∑ r ∈ V, ∑ s ∈ T, ∑ p ∈ P, ∑ d ∈ P, if G r p d then
          ∑ j ∈ T, if j.Coprime s then F r (t*j) (t*s) p d else 0 else 0 := by
      apply sum_congr rfl; intro r _
      apply sum_congr rfl; intro s _
      apply sum_congr rfl; intro p _
      apply sum_congr rfl; intro d _
      by_cases h : G r p d <;> simp [h]
    _ = _ := physical_shift_sum_reindex forward t V T P (fun x =>
      ∑ j ∈ T, if j.Coprime x.s then F x.r (t*j) (t*x.s) x.p x.d else 0)
theorem bfiCellSum_signed_crt_shift_rows (P U V : Finset ℕ) (t H : ℕ)
    (ht : 0<t) (forward positiveFrequency : Bool) (M : ℝ) (W : BoxKernel) :
    bfiCellSum P U V (fun r i b p d =>
      if i.gcd b=t ∧ (if forward then p<d else d<p) then
        W r i b p d * ∑ h ∈ Icc 1 H, crtNonzeroFrequency M (r*i) (r*b) p d
          (rowSign positiveFrequency*(h:ℤ)) else 0) =
    ∑ x ∈ physicalShiftRows forward t V (reducedGcdAxis t U) P, ∑ j ∈ reducedGcdAxis t U,
      if (t*j).gcd (t*x.s)=t then W x.r (t*j) (t*x.s) x.p x.d *
        ∑ h ∈ Icc 1 H, crtNonzeroFrequency M (x.r*(t*j)) (x.r*(t*x.s)) x.p x.d
          (rowSign positiveFrequency*(h:ℤ)) else 0 := by
  let F : BoxKernel := fun r i b p d => W r i b p d * ∑ h ∈ Icc 1 H,
    crtNonzeroFrequency M (r*i) (r*b) p d (rowSign positiveFrequency*(h:ℤ))
  calc
    _ = bfiCellSum P U V (fun r i b p d =>
        if i.gcd b=t ∧ physicalShiftGuard forward t r p d then F r i b p d else 0) := by
      apply congrArg (bfiCellSum P U V)
      funext r i b p d
      by_cases hg : i.gcd b=t
      · by_cases hm : Nat.ModEq (r*t) p d
        · simp [F,hg,physicalShiftGuard,hm]
        · have hz : ¬ crtCompatible (r*i) (r*b) p d := fun h => hm (by
            simpa only [Nat.gcd_mul_left,hg] using h.2.2)
          simp [F,hg,physicalShiftGuard,hm,crtNonzeroFrequency,hz]
      · simp [hg]
    _ = _ := by
      rw [bfiCellSum_gcd_shift_reindex P U V t ht forward F]
      simp only [F,reduced_gcd_eq_iff ht]
end TwinH2.Linnik
end
end
section
noncomputable section
open Finset
open scoped BigOperators Classical
open TwinH2.BFISection8
namespace TwinH2.Linnik
private theorem signed_interval_sum (F : ℤ → ℂ) (h₀ : F 0=0) (H : ℕ) :
    (∑ h ∈ Icc (-(H:ℤ)) H, F h) =
      (∑ h ∈ Icc 1 H, F (h:ℤ)) + ∑ h ∈ Icc 1 H, F (-(h:ℤ)) := by
  have hi (n : ℕ) : Icc (-(↑(n+1):ℤ)) ↑(n+1) =
      insert (-(↑(n+1):ℤ)) (insert (↑(n+1):ℤ) (Icc (-(n:ℤ)) n)) := by
    ext x
    simp only [mem_Icc,mem_insert,Nat.cast_add,Nat.cast_one]
    omega
  have hn (n : ℕ) : Icc 1 (n+1) = insert (n+1) (Icc 1 n) := by
    ext x
    simp only [mem_Icc,mem_insert]
    omega
  induction H with
  | zero => simp [h₀]
  | succ H ih =>
    have hp : (↑(H+1):ℤ)∉Icc (-(H:ℤ)) H := by simp
    have hm : (-(↑(H+1):ℤ))∉insert (↑(H+1):ℤ) (Icc (-(H:ℤ)) H) := by
      simp only [mem_insert,mem_Icc,Nat.cast_add,Nat.cast_one]
      omega
    have hk : H+1∉Icc 1 H := by simp
    rw [hi H,hn H]
    simp only [sum_insert hm,sum_insert hp,sum_insert hk,ih]
    ring
theorem crtNonzeroTruncation_eq_signed (M : ℝ) (d₁ d₂ p d H : ℕ) :
    crtNonzeroTruncation M d₁ d₂ p d H =
      (∑ h ∈ Icc 1 H, crtNonzeroFrequency M d₁ d₂ p d (rowSign true*(h:ℤ))) +
       ∑ h ∈ Icc 1 H, crtNonzeroFrequency M d₁ d₂ p d (rowSign false*(h:ℤ)) := by
  simpa only [crtNonzeroTruncation,rowSign,if_true,Bool.false_eq_true,if_false,one_mul,neg_one_mul]
    using signed_interval_sum (crtNonzeroFrequency M d₁ d₂ p d) (crtNonzeroFrequency_zero M d₁ d₂ p d) H
theorem bfiCellSum_fixed_gcd_to_physical_row (P U V D : Finset ℕ) (t H : ℕ) (ht : 0<t)
    (forward positiveFrequency : Bool) (M : ℝ) (f : ℕ → ℂ) :
    bfiCellSum P U V (fun r i b p d =>
      if i.gcd b=t ∧ (if forward then p<d else d<p) then
        (if r*i∈D ∧ r*b∈D then (r:ℂ)*(f i*star (f b)) else 0) *
        ∑ h ∈ Icc 1 H, crtNonzeroFrequency M (r*i) (r*b) p d (rowSign positiveFrequency*(h:ℤ))
      else 0) =
    ∑ x ∈ physicalShiftRows forward t V (reducedGcdAxis t U) P,
      ((x.r:ℂ)*star (f (t*x.s))) * bfiSignedPhysicalRow D (reducedGcdAxis t U) t H M f positiveFrequency x := by
  let W : BoxKernel := fun r i b _ _ => if r*i∈D ∧ r*b∈D then (r:ℂ)*(f i*star (f b)) else 0
  rw [bfiCellSum_signed_crt_shift_rows P U V t H ht forward positiveFrequency M W]
  apply sum_congr rfl
  intro x _
  unfold bfiSignedPhysicalRow
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  dsimp only [W]
  by_cases hg : (t*j).gcd (t*x.s)=t
  · rw [if_pos hg]
    by_cases hd : x.r*(t*j)∈D ∧ x.r*(t*x.s)∈D
    · rw [if_pos hd,if_pos ⟨hd.1,hd.2,hg⟩,← mul_sum]
      ring
    · rw [if_neg hd,if_neg (fun h => hd ⟨h.1,h.2.1⟩),zero_mul,mul_zero]
  · rw [if_neg hg,if_neg (fun h => hg h.2.2),mul_zero]
theorem bfiCellSum_truncation_to_physical_rows (P U V D : Finset ℕ)
    (t H : ℕ) (ht : 0<t) (M : ℝ) (f : ℕ → ℂ) :
    bfiCellSum P U V (fun r i b p d =>
      if i.gcd b=t ∧ p≠d then (if r*i∈D ∧ r*b∈D then (r:ℂ)*(f i*star (f b)) else 0) *
        crtNonzeroTruncation M (r*i) (r*b) p d H else 0) =
    ∑ forward : Bool, ∑ positiveFrequency : Bool,
      ∑ x ∈ physicalShiftRows forward t V (reducedGcdAxis t U) P,
        ((x.r:ℂ)*star (f (t*x.s))) *
          bfiSignedPhysicalRow D (reducedGcdAxis t U) t H M f positiveFrequency x := by
  let F (forward v : Bool) : BoxKernel := fun r i b p d =>
    if i.gcd b=t ∧ (if forward then p<d else d<p) then
      (if r*i∈D ∧ r*b∈D then (r:ℂ)*(f i*star (f b)) else 0) *
        ∑ h ∈ Icc 1 H, crtNonzeroFrequency M (r*i) (r*b) p d (rowSign v*(h:ℤ))
    else 0
  calc
    _ = bfiCellSum P U V (fun r i b p d => ∑ e : Bool, ∑ v : Bool, F e v r i b p d) := by
      apply congrArg (bfiCellSum P U V)
      funext r i b p d
      simp only [Fintype.sum_bool,F,Bool.false_eq_true,if_false,if_true]
      by_cases hg : i.gcd b=t
      · rcases lt_trichotomy p d with h | h | h
        · simp [hg,h,h.ne,h.not_gt,crtNonzeroTruncation_eq_signed,mul_add]
        · subst d
          simp
        · simp [hg,h,h.ne',h.not_gt,crtNonzeroTruncation_eq_signed,mul_add]
      · simp [hg]
    _ = ∑ e : Bool, ∑ v : Bool, bfiCellSum P U V (F e v) := by
      simp only [Fintype.sum_bool,bfiCellSum,sum_add_distrib]
    _ = _ := sum_congr rfl (fun e _ => sum_congr rfl (fun v _ =>
      bfiCellSum_fixed_gcd_to_physical_row P U V D t H ht e v M f))
private theorem bfiCellSum_sum_index (P U V A : Finset ℕ) (G : ℕ → BoxKernel) :
    bfiCellSum P U V (fun r i b p d => ∑ t ∈ A, G t r i b p d) =
      ∑ t ∈ A, bfiCellSum P U V (G t) := by
  induction A using Finset.induction_on with
  | empty => simp [bfiCellSum]
  | insert t A ht ih =>
    simp only [sum_insert ht]
    rw [← ih]
    simp only [bfiCellSum,sum_add_distrib]
theorem bfiCellSum_truncation_all_gcd_physical_rows (P U V D : Finset ℕ)
    (T : ℕ) (hU : U⊆Icc 1 T) (hD : ∀ r∈V, ∀ i∈U, r*i∈D)
    (H : ℕ → ℕ) (M : ℝ) (f : ℕ → ℂ) :
    bfiCellSum P U V (fun r i b p d =>
      (if p≠d then (r:ℂ)*(f i*star (f b)) else 0) *
        crtNonzeroTruncation M (r*i) (r*b) p d (H (i.gcd b))) =
    ∑ t ∈ Icc 1 T, ∑ forward : Bool, ∑ positiveFrequency : Bool,
      ∑ x ∈ physicalShiftRows forward t V (reducedGcdAxis t U) P,
        ((x.r:ℂ)*star (f (t*x.s))) *
          bfiSignedPhysicalRow D (reducedGcdAxis t U) t (H t) M f positiveFrequency x := by
  let G (t : ℕ) : BoxKernel := fun r i b p d => if i.gcd b=t ∧ p≠d then
    (if r*i∈D ∧ r*b∈D then (r:ℂ)*(f i*star (f b)) else 0) *
      crtNonzeroTruncation M (r*i) (r*b) p d (H t) else 0
  calc
    _ = bfiCellSum P U V (fun r i b p d => ∑ t ∈ Icc 1 T, G t r i b p d) := by
      unfold bfiCellSum
      apply sum_congr rfl; intro r hr
      apply sum_congr rfl; intro i hi
      apply sum_congr rfl; intro b hb
      apply sum_congr rfl; intro p _
      apply sum_congr rfl; intro d _
      have hu := mem_Icc.mp (hU hi)
      have hmem : i.gcd b∈Icc 1 T := mem_Icc.mpr ⟨Nat.gcd_pos_of_pos_left b hu.1,
        (Nat.le_of_dvd hu.1 (Nat.gcd_dvd_left i b)).trans hu.2⟩
      have hpair := And.intro (hD r hr i hi) (hD r hr b hb)
      have hsum (F : ℕ → ℂ) : (∑ t ∈ Icc 1 T, if i.gcd b=t then F t else 0)=F (i.gcd b) := by
        rw [sum_eq_single (i.gcd b)]
        · exact if_pos rfl
        · intro t _ hne; exact if_neg hne.symm
        · exact fun h => (h hmem).elim
      by_cases hn : p≠d
      · have guard (t : ℕ) : (i.gcd b=t ∧ p≠d) ↔ i.gcd b=t :=
          ⟨And.left,fun h => ⟨h,hn⟩⟩
        simp only [G,if_pos hn,guard,if_pos hpair]
        exact (hsum (fun t => (r:ℂ)*(f i*star (f b)) *
          crtNonzeroTruncation M (r*i) (r*b) p d (H t))).symm
      · simp [G,hn]
    _ = ∑ t ∈ Icc 1 T, bfiCellSum P U V (G t) := bfiCellSum_sum_index P U V _ G
    _ = _ := sum_congr rfl (fun t ht =>
      bfiCellSum_truncation_to_physical_rows P U V D t (H t) (mem_Icc.mp ht).1 M f)
end TwinH2.Linnik
end
end
section
noncomputable section
open Finset Real
open scoped BigOperators Classical
namespace TwinH2.Linnik
def commonHarmonic (S : ℕ) : ℝ := ∑ r ∈ Icc 1 S, 1/(r : ℝ)
theorem commonHarmonic_nonneg (S : ℕ) : 0 ≤ commonHarmonic S := by
  exact sum_nonneg (fun _ _ => by positivity)
theorem sum_one_div_multiples_eq (S h : ℕ) (hh : 0 < h) :
    (∑ r ∈ Icc 1 S, if h ∣ r then 1/(r : ℝ) else 0) =
      commonHarmonic (S/h)/(h : ℝ) := by
  rw [← sum_filter]
  symm
  rw [commonHarmonic, sum_div]
  refine sum_bij (fun k _ => h*k) ?_ ?_ ?_ ?_
  · intro k hk
    rw [mem_filter, mem_Icc]
    have hk' := mem_Icc.mp hk
    exact ⟨⟨Nat.mul_pos hh hk'.1,
      (Nat.mul_le_mul_left h hk'.2).trans (Nat.mul_div_le S h)⟩,
      dvd_mul_right h k⟩
  · intro k1 hk1 k2 hk2 he
    exact Nat.eq_of_mul_eq_mul_left hh he
  · intro r hr
    rw [mem_filter, mem_Icc] at hr
    refine ⟨r/h, ?_, Nat.mul_div_cancel' hr.2⟩
    exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hr.1.1 hr.2) hh,
      Nat.div_le_div_right hr.1.2⟩
  · intro k hk
    push_cast
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
theorem sum_one_div_multiples_le (S h : ℕ) (hh : 0 < h) :
    (∑ r ∈ Icc 1 S, if h ∣ r then 1/(r : ℝ) else 0) ≤
      commonHarmonic S/(h : ℝ) := by
  rw [sum_one_div_multiples_eq S h hh]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  unfold commonHarmonic
  apply sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right (Nat.div_le_self S h))
  intro r hr hnot
  positivity
theorem common_lcm_weight {q r1 r2 : ℕ}
    (hq : 0 < q) (hr1 : 0 < r1) (hr2 : 0 < r2) :
    (q : ℝ)/((q*r1).lcm (q*r2) : ℝ) =
      (r1.gcd r2 : ℝ)/((r1 : ℝ)*r2) := by
  have hq0 : (q : ℝ) ≠ 0 := by positivity
  have hr10 : (r1 : ℝ) ≠ 0 := by positivity
  have hr20 : (r2 : ℝ) ≠ 0 := by positivity
  have hl0 : (r1.lcm r2 : ℝ) ≠ 0 := by
    exact_mod_cast Nat.lcm_ne_zero hr1.ne' hr2.ne'
  have hm : (r1.gcd r2 : ℝ)*(r1.lcm r2 : ℝ) = (r1 : ℝ)*r2 := by
    exact_mod_cast Nat.gcd_mul_lcm r1 r2
  rw [Nat.lcm_mul_left]
  push_cast
  field_simp
  nlinarith [hm]
theorem common_gcd_pair_weight_le (q S : ℕ) (hq : 0 < q)
    (E : ℕ → ℝ) (hE : ∀ n, 0 ≤ E n) :
    (∑ r1 ∈ Icc 1 S, ∑ r2 ∈ Icc 1 S,
      ((q : ℝ)/((q*r1).lcm (q*r2) : ℝ))*E ((q*r1).gcd (q*r2))) ≤
      (commonHarmonic S)^2 * ∑ h ∈ Icc 1 S, E (q*h)/(h : ℝ) := by
  have hpoint (r1 r2 : ℕ) (hr1 : r1 ∈ Icc 1 S) (hr2 : r2 ∈ Icc 1 S) :
      ((q : ℝ)/((q*r1).lcm (q*r2) : ℝ))*E ((q*r1).gcd (q*r2)) ≤
      ∑ h ∈ Icc 1 S, if h ∣ r1 ∧ h ∣ r2 then
        (h : ℝ)*E (q*h)/((r1 : ℝ)*r2) else 0 := by
    have hp1 : 0 < r1 := (mem_Icc.mp hr1).1
    have hp2 : 0 < r2 := (mem_Icc.mp hr2).1
    have hg : r1.gcd r2 ∈ Icc 1 S := mem_Icc.mpr
      ⟨Nat.gcd_pos_of_pos_left r2 hp1,
        (Nat.gcd_le_left r2 hp1).trans (mem_Icc.mp hr1).2⟩
    have hs := single_le_sum (s := Icc 1 S)
      (f := fun h => if h ∣ r1 ∧ h ∣ r2 then
        (h : ℝ)*E (q*h)/((r1 : ℝ)*r2) else 0)
      (fun h hh => by have he := hE (q*h); split_ifs <;> positivity) hg
    rw [if_pos ⟨Nat.gcd_dvd_left r1 r2, Nat.gcd_dvd_right r1 r2⟩] at hs
    rw [common_lcm_weight hq hp1 hp2, Nat.gcd_mul_left]
    calc
      _ = (r1.gcd r2 : ℝ)*E (q*(r1.gcd r2))/((r1 : ℝ)*r2) := by ring
      _ ≤ _ := hs
  calc
    _ ≤ ∑ r1 ∈ Icc 1 S, ∑ r2 ∈ Icc 1 S, ∑ h ∈ Icc 1 S,
        if h ∣ r1 ∧ h ∣ r2 then (h : ℝ)*E (q*h)/((r1 : ℝ)*r2) else 0 := by
      exact sum_le_sum (fun r1 hr1 => sum_le_sum (fun r2 hr2 => hpoint r1 r2 hr1 hr2))
    _ = ∑ h ∈ Icc 1 S, ∑ r1 ∈ Icc 1 S, ∑ r2 ∈ Icc 1 S,
        if h ∣ r1 ∧ h ∣ r2 then (h : ℝ)*E (q*h)/((r1 : ℝ)*r2) else 0 := by
      calc
        _ = ∑ r1 ∈ Icc 1 S, ∑ h ∈ Icc 1 S, ∑ r2 ∈ Icc 1 S,
            if h ∣ r1 ∧ h ∣ r2 then (h : ℝ)*E (q*h)/((r1 : ℝ)*r2) else 0 := by
          apply sum_congr rfl
          intro r1 hr1
          exact sum_comm
        _ = _ := sum_comm
    _ = ∑ h ∈ Icc 1 S, (h : ℝ)*E (q*h)*
        (∑ r ∈ Icc 1 S, if h ∣ r then 1/(r : ℝ) else 0)^2 := by
      apply sum_congr rfl
      intro h hh
      rw [pow_two, sum_mul_sum]
      simp only [mul_sum]
      apply sum_congr rfl
      intro r1 hr1
      apply sum_congr rfl
      intro r2 hr2
      by_cases h1 : h ∣ r1 <;> by_cases h2 : h ∣ r2 <;>
        simp only [h1, h2, true_and, false_and, and_false, if_true, if_false,
          mul_zero, zero_mul, div_eq_mul_inv, mul_inv_rev] <;> ring
    _ ≤ ∑ h ∈ Icc 1 S, (h : ℝ)*E (q*h)*(commonHarmonic S/(h : ℝ))^2 := by
      apply sum_le_sum
      intro h hh
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg (Nat.cast_nonneg _) (hE _))
      have hnon : 0 ≤ ∑ r ∈ Icc 1 S, if h ∣ r then 1/(r : ℝ) else 0 := by
        exact sum_nonneg (fun _ _ => by split_ifs <;> positivity)
      simpa only [pow_two] using mul_self_le_mul_self hnon
        (sum_one_div_multiples_le S h (mem_Icc.mp hh).1)
    _ = _ := by
      rw [mul_sum]
      apply sum_congr rfl
      intro h hh
      have hh0 : (h : ℝ) ≠ 0 := by
        have hp : 0 < h := (mem_Icc.mp hh).1
        exact_mod_cast hp.ne'
      field_simp <;> ring
theorem common_gcd_lcm_sum_le (R S : ℕ) (E : ℕ → ℝ) (hE : ∀ n, 0 ≤ E n) :
    (∑ q ∈ Icc 1 R, ∑ r1 ∈ Icc 1 S, ∑ r2 ∈ Icc 1 S,
      ((q : ℝ)/((q*r1).lcm (q*r2) : ℝ))*E ((q*r1).gcd (q*r2))) ≤
      (1+Real.log (S : ℝ))^2 *
        ∑ h ∈ Icc 1 S, (1/(h : ℝ))*∑ q ∈ Icc 1 R, E (q*h) := by
  have hH := BombieriVinogradov.RealAnalysis.sum_one_div_Icc_le_one_add_log S
  have hH2 : (commonHarmonic S)^2 ≤ (1+Real.log (S : ℝ))^2 := by
    simpa only [commonHarmonic, pow_two] using
      mul_self_le_mul_self (commonHarmonic_nonneg S) hH
  calc
    _ ≤ ∑ q ∈ Icc 1 R, (commonHarmonic S)^2 *
        ∑ h ∈ Icc 1 S, E (q*h)/(h : ℝ) :=
      sum_le_sum (fun q hq => common_gcd_pair_weight_le q S (mem_Icc.mp hq).1 E hE)
    _ = (commonHarmonic S)^2 *
        ∑ h ∈ Icc 1 S, (1/(h : ℝ))*∑ q ∈ Icc 1 R, E (q*h) := by
      rw [← mul_sum, sum_comm]
      congr 1
      apply sum_congr rfl
      intro h hh
      rw [mul_sum]
      apply sum_congr rfl
      intro q hq
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hH2 (by
      exact sum_nonneg (fun h hh => mul_nonneg (by positivity)
        (sum_nonneg (fun q hq => hE _))))
end TwinH2.Linnik
end
end
section
open Filter Real
open scoped Topology
namespace TwinH2.Linnik
theorem power_gap_polynomial_log_saving {ε K : ℝ}
    (hε : 0 < ε) (hK : 0  ≤  K) (j k : ℕ) :
    ∀ᶠ Y : ℝ in atTop, ∀ a : ℝ,
      K*Y^(1+a-ε)*(log Y)^j  ≤  Y^(1+a)/(log Y)^k := by
  have hK1 : 0 < K+1 := by linarith
  have h := (isLittleO_log_rpow_rpow_atTop ((k+j:ℕ):ℝ) hε).bound
    (by positivity : (0:ℝ)<1/(K+1))
  filter_upwards [h,eventually_ge_atTop (Real.exp 1)] with Y hh hY
  have hY1 : 1 < Y :=
    (Real.one_lt_exp_iff.mpr (by norm_num : (0:ℝ)<1)).trans_le hY
  have hY0 : 0 < Y := by linarith
  have hL0 : 0 < log Y := log_pos hY1
  have hh' : (log Y)^(k+j)  ≤  (1/(K+1))*Y^ε := by
    simpa only [Real.rpow_natCast,Real.norm_eq_abs,
      abs_of_nonneg (pow_nonneg hL0.le _),
      abs_of_nonneg (Real.rpow_nonneg hY0.le ε)] using hh
  have hfrac : K*(1/(K+1))  ≤  1 := by
    rw [mul_one_div]
    exact (div_le_one hK1).mpr (by linarith)
  have hp : K*(log Y)^(k+j)  ≤  Y^ε := by
    calc
      _  ≤  K*((1/(K+1))*Y^ε) := mul_le_mul_of_nonneg_left hh' hK
      _ = (K*(1/(K+1)))*Y^ε := by ring
      _  ≤  1*Y^ε := mul_le_mul_of_nonneg_right hfrac (Real.rpow_nonneg hY0.le _)
      _ = _ := one_mul _
  intro a
  apply (le_div_iff₀ (pow_pos hL0 k)).mpr
  calc
    _ = Y^(1+a-ε)*(K*(log Y)^(k+j)) := by rw [pow_add]; ring
    _  ≤  Y^(1+a-ε)*Y^ε := mul_le_mul_of_nonneg_left hp (Real.rpow_nonneg hY0.le _)
    _ = Y^(1+a) := by rw [← Real.rpow_add hY0]; congr 1; ring
end TwinH2.Linnik
end
section
noncomputable section
open Finset Real
open scoped BigOperators Classical
open TwinH2.Dispersion TwinH2.CommonModulusLS
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
namespace TwinH2.Linnik
def rotatedCellKeep (R i j q x y : ℕ) : Prop :=
  q ∈ commonDyadicCell R i ∧ Nat.log2 x=j ∧ Nat.log2 y=j
end TwinH2.Linnik
end
end
section
noncomputable section
open Finset Real
open scoped BigOperators Classical
open TwinH2.Dispersion TwinH2.CommonModulusLS
namespace TwinH2.Linnik
def bfiOddCell (B i : ℕ) : Finset ℕ :=
  (Icc 1 B).filter (fun r => r.Coprime 2 ∧ Nat.log2 r=i)
theorem bfiOddCell_spec {B i r : ℕ} (hr : r ∈ bfiOddCell B i) :
    0<r ∧ r≤B ∧ 2^i ≤ r ∧ r<2*2^i ∧ r.Coprime 2 := by
  obtain ⟨h,hcop,hlog⟩ := mem_filter.mp hr
  have hx : r ∈ commonDyadicCell B i := mem_filter.mpr ⟨h,hlog⟩
  obtain ⟨hl,hu⟩ := mem_Ico.mp (fg_dyadic_support B i hx)
  exact ⟨(mem_Icc.mp h).1,(mem_Icc.mp h).2,hl,hu,hcop⟩
private theorem filter_bfiCells (P U V : Finset ℕ) (p q : ℕ → Prop)
    [DecidablePred p] [DecidablePred q] (F : BoxKernel) :
    bfiCellSum P (U.filter p) (V.filter q) F =
      bfiCellSum P U V (fun r i j n k => if q r ∧ p i ∧ p j then F r i j n k else 0) := by
  unfold bfiCellSum
  rw [sum_filter]
  apply sum_congr rfl
  intro r _
  by_cases hr : q r
  · rw [if_pos hr,sum_filter]
    apply sum_congr rfl
    intro i _
    by_cases hi : p i
    · rw [if_pos hi,sum_filter]
      apply sum_congr rfl
      intro j _
      by_cases hj : p j
      · simp only [if_pos hj,if_pos (show q r ∧ p i ∧ p j from ⟨hr,hi,hj⟩)]
      · simp only [if_neg hj,if_neg (show ¬(q r ∧ p i ∧ p j) from fun h => hj h.2.2),
          sum_const_zero]
    · rw [if_neg hi]
      symm
      apply sum_eq_zero
      intro j _
      simp only [if_neg (show ¬(q r ∧ p i ∧ p j) from fun h => hi h.2.1),sum_const_zero]
  · simp only [if_neg hr]
    symm
    apply sum_eq_zero
    intro i _
    apply sum_eq_zero
    intro j _
    simp only [if_neg (show ¬(q r ∧ p i ∧ p j) from fun h => hr h.1),sum_const_zero]
theorem rotated_cell_eq_odd_box {Y u : ℝ} (hY : 0<Y) (P : Finset ℕ) (g : ℕ → ℂ)
    (i j : ℕ) (F : ℕ → ℕ → ℕ → ℕ → ℝ) :
    let R := ⌊Y^(u-1/1000)⌋₊
    let S := ⌊Y^(542/1000-u)⌋₊
    commonWeightedPairSum P (boxModuli (Y^(541/1000 : ℝ))) R S g (rotatedCellKeep R i j) F =
      bfiCellSum P (bfiOddCell S j) (bfiOddCell R i) (fun r x y n k =>
        (r:ℂ)*(g x*star (g y))*(F (r*x) (r*y) n k:ℂ)) := by
  let R := ⌊Y^(u-1/1000)⌋₊
  let S := ⌊Y^(542/1000-u)⌋₊
  dsimp only
  rw [rotated_full_pairSum_parity hY P g (rotatedCellKeep R i j) F]
  unfold bfiOddCell
  refine Eq.trans ?_ (filter_bfiCells P (Icc 1 S) (Icc 1 R)
    (fun x => x.Coprime 2 ∧ Nat.log2 x=j) (fun r => r.Coprime 2 ∧ Nat.log2 r=i)
    (fun r x y n k => (r:ℂ)*(g x*star (g y))*(F (r*x) (r*y) n k:ℂ))).symm
  unfold bfiCellSum
  apply sum_congr rfl
  intro r hr
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  have hm : r ∈ commonDyadicCell R i ↔ Nat.log2 r=i := by
    simp only [commonDyadicCell,mem_filter]
    exact ⟨fun h => h.2,fun h => ⟨hr,h⟩⟩
  have he : (r.Coprime 2 ∧ x.Coprime 2 ∧ y.Coprime 2 ∧ rotatedCellKeep R i j r x y) ↔
      ((r.Coprime 2 ∧ Nat.log2 r=i) ∧ (x.Coprime 2 ∧ Nat.log2 x=j) ∧
        (y.Coprime 2 ∧ Nat.log2 y=j)) := by
    unfold rotatedCellKeep
    rw [hm]
    tauto
  by_cases hl : r.Coprime 2 ∧ x.Coprime 2 ∧ y.Coprime 2 ∧ rotatedCellKeep R i j r x y
  · simp only [if_pos hl,if_pos (he.mp hl),Complex.ofReal_sum,mul_sum]
  · simp only [if_neg hl,if_neg (fun h => hl (he.mpr h)),sum_const_zero]
end TwinH2.Linnik
end
end
section
noncomputable section
open Finset Real
open scoped BigOperators Classical
namespace TwinH2.Linnik
theorem bfiCell_truncation_power {δ : ℝ} (hδ : 0 < δ) (A : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ Y : ℝ, 1 ≤ Y → ∀ M μ Q R : ℝ, 0 < M → M ≤ μ → 0 < R →
    ∀ P U V : Finset ℕ, (P.card:ℝ) ≤ 2*Y → (U.card:ℝ) ≤ 2*Y → (V.card:ℝ) ≤ 2*Y →
    (∀ i ∈ U, 0 < i ∧ (i:ℝ)≤Q) → (∀ r ∈ V, 0 < r ∧ (r:ℝ)≤2*R) →
    ∀ W : BoxKernel, (∀ r ∈ V, ∀ i ∈ U, ∀ j ∈ U, ∀ p ∈ P, ∀ n ∈ P, ‖W r i j p n‖ ≤ 2*Y) →
    ‖bfiCellSum P U V (fun r i j p n => W r i j p n*
        ∑' h : ℤ, crtNonzeroFrequency μ (r*i) (r*j) p n h) -
      bfiCellSum P U V (fun r i j p n => W r i j p n*
        crtNonzeroTruncation μ (r*i) (r*j) p n (bfiFrequencyHeight (Y^δ) M Q R (i.gcd j)))‖
      ≤ K/Y^A := by
  obtain ⟨k,hk⟩ := exists_nat_gt ((6+A)/δ)
  have horder : 6+A ≤ δ*(k:ℝ) := by linarith only [(div_lt_iff₀ hδ).mp hk]
  obtain ⟨C,hC,he⟩ := bfi_frequency_error k
  refine ⟨64*C*4^k,by positivity,?_⟩
  intro Y hY M μ Q R hM hμ hR P U V hP hU hV hI hR' W hW
  have hY0 := zero_lt_one.trans_le hY
  let E := (1+Y^δ/4)^k
  have hE : 0<E := by dsimp only [E]; positivity
  have hpow : Y^6*Y^A ≤ 4^k*E := by
    calc
      _ = Y^(6+A) := by rw [rpow_add hY0]; norm_num
      _ ≤ Y^(δ*(k:ℝ)) := rpow_le_rpow_of_exponent_le hY horder
      _ = (Y^δ)^k := by rw [rpow_mul hY0.le,rpow_natCast]
      _ ≤ (4*(1+Y^δ/4))^k := pow_le_pow_left₀ (rpow_nonneg hY0.le _) (by linarith) k
      _ = _ := mul_pow _ _ _
  rw [bfiCellSum_sub]
  apply (bfiCellSum_norm P U V _ (B:=2*Y*(C/E)) ?_).trans
  · calc
      _ ≤ (2*Y)*(2*Y)^2*(2*Y)^2*(2*Y*(C/E)) := by gcongr
      _ = 64*C*Y^6/E := by ring
      _ ≤ (64*C*4^k)/Y^A := by
        apply (le_div_iff₀ (rpow_pos_of_pos hY0 _)).mpr
        rw [div_mul_eq_mul_div]
        apply (div_le_iff₀ hE).mpr
        calc
          _ = (64*C)*(Y^6*Y^A) := by ring
          _ ≤ (64*C)*(4^k*E) := mul_le_mul_of_nonneg_left hpow (by positivity)
          _ = _ := by ring
  · intro r hr i hi j hj p hp n hn
    rw [← mul_sub,norm_mul]
    obtain ⟨hr0,hrr⟩ := hR' r hr
    obtain ⟨hi0,hiQ⟩ := hI i hi
    obtain ⟨hj0,hjQ⟩ := hI j hj
    exact mul_le_mul (hW r hr i hi j hj p hp n hn)
      (he (rpow_pos_of_pos hY0 _) hM hμ hR hr0 hi0 hj0 hrr hiQ hjQ p n)
      (norm_nonneg _) (by positivity)
end TwinH2.Linnik
end
end
section
noncomputable section
open Finset
open scoped BigOperators Classical
namespace TwinH2.Linnik
private theorem filtered_sum_le {α : Type*} (A : Finset α) (p : α → Prop) [DecidablePred p]
    (F : α → ℕ) (K : ℕ) (hle : ∀ x ∈ A, F x ≤ K)
    (hz : ∀ x ∈ A, ¬ p x → F x = 0) :
    ∑ x ∈ A, F x ≤ (A.filter p).card*K := by
  calc
    _ ≤ ∑ x ∈ A, if p x then K else 0 := by
      apply sum_le_sum; intro x hx
      split_ifs with h
      · exact hle x hx
      · exact (hz x hx h).le
    _ = _ := by rw [← sum_filter]; simp
private theorem divisor_supported_sum (A : Finset ℕ) (y K : ℕ) (hy : y ≠ 0)
    (F : ℕ → ℕ) (hle : ∀ d ∈ A, F d ≤ K) (hz : ∀ d ∈ A, ¬ d ∣ y → F d = 0) :
    ∑ d ∈ A, F d ≤ y.divisors.card*K := by
  apply (filtered_sum_le A (fun d => d ∣ y) F K hle hz).trans
  apply Nat.mul_le_mul_right
  apply card_le_card
  intro d hd
  exact Nat.mem_divisors.mpr ⟨(mem_filter.mp hd).2,hy⟩
theorem strictBandResidues_card (P : Finset ℕ) (n B d : ℕ) (hd : 0 < d) :
    (P.filter (fun k => n < k ∧ k ≤ n+B ∧ Nat.ModEq d n k)).card ≤ B/d := by
  let J := P.filter (fun k => n < k ∧ k ≤ n+B ∧ Nat.ModEq d n k)
  have member (k : ℕ) (hk : k ∈ J) : n < k ∧ k ≤ n+B ∧ d ∣ k-n :=
    let hh := (mem_filter.mp hk).2
    ⟨hh.1,hh.2.1,hh.2.2.dvd'⟩
  have inj : Set.InjOn (fun k : ℕ => (k-n)/d) J := by
    intro i hi j hj he
    have h₁ := member i hi
    have h₂ := member j hj
    have he' : (i-n)/d=(j-n)/d := he
    have hsame := congrArg (fun x : ℕ => d*x) he'
    simp only [Nat.mul_div_cancel' h₁.2.2,Nat.mul_div_cancel' h₂.2.2] at hsame
    omega
  have sub : J.image (fun k => (k-n)/d) ⊆ Icc 1 (B/d) := by
    intro z hz
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hz
    have hm := member k hk
    exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hm.2.2) hd,
      Nat.div_le_div_right (by omega)⟩
  calc
    _ = (J.image (fun k => (k-n)/d)).card := (card_image_of_injOn inj).symm
    _ ≤ _ := (card_le_card sub).trans_eq (by simp)
def strictBandResidueAtom (m n B G q r s k : ℕ) : ℕ :=
  if (q*r).Coprime 2 ∧ G ≤ r.gcd s ∧ n < k ∧ k ≤ n+B ∧
      Nat.ModEq (q*r) (m*n) 2 ∧ Nat.ModEq (q*s) (m*k) 2 then q else 0
private def factorBandAtom (m n B G q r t k s : ℕ) : ℕ :=
  if (q*r).Coprime 2 ∧ G ≤ t ∧ t ∣ r ∧ t ∣ s ∧ n < k ∧ k ≤ n+B ∧
      Nat.ModEq (q*r) (m*n) 2 ∧ Nat.ModEq (q*s) (m*k) 2 then q else 0
private theorem factorBand_rows (P U : Finset ℕ) (m n B G T q r t : ℕ)
    (hq : 0 < q) (hG : 0 < G)
    (hP : ∀ k ∈ P, 2 < m*k ∧ (m*k-2).divisors.card ≤ T) :
    (∑ k ∈ P, ∑ s ∈ U, factorBandAtom m n B G q r t k s) ≤ (B/G)*T := by
  let F := fun k => ∑ s ∈ U, factorBandAtom m n B G q r t k s
  by_cases hGt : G ≤ t
  · have ht : 0 < t := lt_of_lt_of_le hG hGt
    have hpoint (k : ℕ) (hk : k ∈ P) : F k ≤ T*q := by
      have hkP := hP k hk
      apply (divisor_supported_sum U (m*k-2) q (by omega) _ ?_ ?_).trans
      · exact Nat.mul_le_mul_right q hkP.2
      · intro s _; unfold factorBandAtom; split_ifs <;> omega
      · intro s _ hnd
        unfold factorBandAtom
        apply if_neg
        rintro ⟨_,_,_,_,_,_,_,h₂⟩
        exact hnd ((dvd_mul_left s q).trans h₂.symm.dvd')
    have hzero (k : ℕ) (_hk : k ∈ P)
        (hj : ¬ (n < k ∧ k ≤ n+B ∧ Nat.ModEq (q*t) n k)) : F k = 0 := by
      apply sum_eq_zero; intro s _
      unfold factorBandAtom
      apply if_neg
      rintro ⟨ho,_,hr,hs,hl,hu,h₁,h₂⟩
      have hdr := Nat.mul_dvd_mul_left q hr
      have hds := Nat.mul_dvd_mul_left q hs
      have ha : Nat.ModEq ((q*t)*1) (m*n) 2 := by simpa using h₁.of_dvd hdr
      have hb : Nat.ModEq ((q*t)*1) (m*k) 2 := by simpa using h₂.of_dvd hds
      exact hj ⟨hl,hu,(TwinH2.Dispersion.common_small_modulus_congruence
        (ho.of_dvd_left hdr) ha hb).2⟩
    have hsum := filtered_sum_le P (fun k => n < k ∧ k ≤ n+B ∧ Nat.ModEq (q*t) n k)
      F (T*q) hpoint hzero
    have hcard := strictBandResidues_card P n B (q*t) (Nat.mul_pos hq ht)
    have hpay : q*(B/(q*t)) ≤ B/G := by
      apply le_trans _ (Nat.div_le_div_left hGt hG)
      rw [Nat.mul_comm q t,← Nat.div_div_eq_div_mul]
      apply Nat.mul_div_le
    calc
      _ ≤ _ := hsum
      _ ≤ (B/(q*t))*(T*q) := Nat.mul_le_mul_right _ hcard
      _ = (q*(B/(q*t)))*T := by ring
      _ ≤ _ := Nat.mul_le_mul_right T hpay
  · have hz : ∀ k s, factorBandAtom m n B G q r t k s = 0 := by
      intro k s
      unfold factorBandAtom
      exact if_neg fun h => hGt h.2.1
    simp [hz]
theorem strictBandResidue_sum_le (P U : Finset ℕ) (R m n B G T : ℕ)
    (hG : 0 < G) (hn : 2 < m*n)
    (hP : ∀ k ∈ P, 2 < m*k ∧ (m*k-2).divisors.card ≤ T) :
    (∑ q ∈ Icc 1 R, ∑ r ∈ U, ∑ k ∈ P, ∑ s ∈ U, strictBandResidueAtom m n B G q r s k)
      ≤ (m*n-2).divisors.card^3 * ((B/G)*T) := by
  let y := m*n-2
  have hy : y ≠ 0 := by dsimp [y]; omega
  let K := (B/G)*T
  let A := fun q r t k s => factorBandAtom m n B G q r t k s
  have hbig (q r k s : ℕ) : strictBandResidueAtom m n B G q r s k ≤
      ∑ t ∈ y.divisors, A q r t k s := by
    unfold strictBandResidueAtom
    split_ifs with hc
    · obtain ⟨ho,hG',hl,hu,h₁,h₂⟩ := hc
      have hr : r ∣ y := (dvd_mul_left r q).trans h₁.symm.dvd'
      have ht := Nat.mem_divisors.mpr ⟨(Nat.gcd_dvd_left r s).trans hr,hy⟩
      have hA : A q r (r.gcd s) k s = q := if_pos
        ⟨ho,hG',Nat.gcd_dvd_left _ _,Nat.gcd_dvd_right _ _,hl,hu,h₁,h₂⟩
      calc
        q = A q r (r.gcd s) k s := hA.symm
        _ ≤ _ := single_le_sum (s := y.divisors) (f := fun t => A q r t k s)
          (fun _ _ => Nat.zero_le _) ht
    · exact Nat.zero_le _
  have hrow (q r : ℕ) (hq : 0 < q) :
      (∑ k ∈ P, ∑ s ∈ U, strictBandResidueAtom m n B G q r s k) ≤ y.divisors.card*K := by
    calc
      _ ≤ ∑ k ∈ P, ∑ s ∈ U, ∑ t ∈ y.divisors, A q r t k s :=
        sum_le_sum fun k _ => sum_le_sum fun s _ => hbig q r k s
      _ = ∑ t ∈ y.divisors, ∑ k ∈ P, ∑ s ∈ U, A q r t k s := by
        calc
          _ = ∑ k ∈ P, ∑ t ∈ y.divisors, ∑ s ∈ U, A q r t k s :=
            sum_congr rfl fun _ _ => sum_comm
          _ = _ := sum_comm
      _ ≤ ∑ _t ∈ y.divisors, K := sum_le_sum fun t _ => factorBand_rows P U m n B G T q r t hq hG hP
      _ = _ := by simp
  have hz (q r : ℕ) (hd : ¬ q*r ∣ y) :
      (∑ k ∈ P, ∑ s ∈ U, strictBandResidueAtom m n B G q r s k) = 0 := by
    apply sum_eq_zero; intro k _
    apply sum_eq_zero; intro s _
    unfold strictBandResidueAtom
    exact if_neg fun hc => hd hc.2.2.2.2.1.symm.dvd'
  have hfirst (q : ℕ) (hq : q ∈ Icc 1 R) :
      (∑ r ∈ U, ∑ k ∈ P, ∑ s ∈ U, strictBandResidueAtom m n B G q r s k)
        ≤ y.divisors.card*(y.divisors.card*K) :=
    divisor_supported_sum U y _ hy _ (fun r _ => hrow q r (mem_Icc.mp hq).1)
      (fun r _ hr => hz q r (fun hd => hr ((dvd_mul_left r q).trans hd)))
  calc
    _ ≤ y.divisors.card*(y.divisors.card*(y.divisors.card*K)) := by
      apply divisor_supported_sum _ y _ hy _ hfirst
      intro q _ hq
      exact sum_eq_zero fun r _ => hz q r (fun hd => hq ((dvd_mul_right q r).trans hd))
    _ = _ := by dsimp [y,K]; ring
end TwinH2.Linnik
end
end
section
noncomputable section
open Finset Real
open scoped BigOperators Classical
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
namespace TwinH2.Linnik
def strictUpperSigned (P D : Finset ℕ) (R S B G : ℕ) (g : ℕ → ℂ)
    (keep : ℕ → ℕ → ℕ → Prop) (M : ℝ) : ℂ :=
  commonWeightedPairSum P D R S g (fun q r s => keep q r s ∧ G ≤ r.gcd s)
    (fun d₁ d₂ n k => if n < k ∧ k ≤ n+B then nonzeroPairContribution M d₁ d₂ n k else 0)
private def positivePhysical (m n B G q r s k : ℕ) : ℝ :=
  if m=0 then 0 else (strictBandResidueAtom m n B G q r s k : ℝ)
private def positiveZero (n B G q r s k : ℕ) : ℝ :=
  if G ≤ r.gcd s ∧ n < k ∧ k ≤ n+B ∧ Nat.ModEq (q*r.gcd s) n k then
    (q : ℝ)/((q*r).lcm (q*s) : ℝ) else 0
private theorem physical_nonneg (m n B G q r s k : ℕ) :
    0 ≤ positivePhysical m n B G q r s k := by
  unfold positivePhysical
  split_ifs <;> positivity
private theorem zero_nonneg (n B G q r s k : ℕ) : 0 ≤ positiveZero n B G q r s k := by
  unfold positiveZero
  split_ifs <;> positivity
private theorem strict_point {M : ℝ} (hM : 0 < M) (n k B G q r s : ℕ)
    (h₁ : 0 < q*r ∧ (q*r).Coprime 2) (h₂ : 0 < q*s ∧ (q*s).Coprime 2) (hG : G ≤ r.gcd s) :
    (q : ℝ)*|if n < k ∧ k ≤ n+B then nonzeroPairContribution M (q*r) (q*s) n k else 0| ≤
      (∑ m ∈ dyadicCutoffNatSupport M, positivePhysical m n B G q r s k) +
      (M*|dyadicCutoffMass|)*positiveZero n B G q r s k := by
  have hpos : 0 ≤ ∑ m ∈ dyadicCutoffNatSupport M, positivePhysical m n B G q r s k :=
    sum_nonneg fun m _ => physical_nonneg ..
  by_cases hb : n < k ∧ k ≤ n+B
  · rw [if_pos hb]
    let W := weightedPairCount (dyadicCutoffNatSupport M) (fun m => scaledDyadicCutoff M m)
      (fun m => Nat.ModEq (q*r) (m*n) 2) (fun m => Nat.ModEq (q*s) (m*k) 2)
    have hW : 0 ≤ W := by
      apply sum_nonneg; intro m _
      split_ifs <;> first | exact scaledDyadicCutoff_nonneg _ _ | exact le_rfl
    have hsum : (q : ℝ)*W ≤ ∑ m ∈ dyadicCutoffNatSupport M, positivePhysical m n B G q r s k := by
      dsimp only [W,weightedPairCount]
      rw [mul_sum]
      apply sum_le_sum; intro m _
      by_cases hco : Nat.ModEq (q*r) (m*n) 2 ∧ Nat.ModEq (q*s) (m*k) 2
      · rw [if_pos hco]
        by_cases hm : m = 0
        · have he : scaledDyadicCutoff M m = 0 := by
            by_contra hne
            have hh := (scaledDyadicCutoff_mem_Icc_of_ne_zero hM hne).1
            rw [hm,Nat.cast_zero] at hh
            linarith
          rw [he,mul_zero]
          exact physical_nonneg ..
        · simp only [positivePhysical,if_neg hm,strictBandResidueAtom]
          rw [if_pos ⟨h₁.2,hG,hb.1,hb.2,hco.1,hco.2⟩]
          simpa only [mul_one] using mul_le_mul_of_nonneg_left (scaledDyadicCutoff_le_one M m)
            (Nat.cast_nonneg q)
      · rw [if_neg hco,mul_zero]
        exact physical_nonneg ..
    have hz : (q : ℝ)*|crtZeroFrequency M (q*r) (q*s) n k| ≤
        (M*|dyadicCutoffMass|)*positiveZero n B G q r s k := by
      unfold crtZeroFrequency
      split_ifs with hcomp
      · have hc := hcomp.2.2
        rw [Nat.gcd_mul_left] at hc
        unfold positiveZero
        rw [if_pos ⟨hG,hb.1,hb.2,hc⟩,abs_mul,
          abs_of_nonneg (by positivity : 0 ≤ M/((q*r).lcm (q*s) : ℝ))]
        exact le_of_eq (by ring)
      · rw [abs_zero,mul_zero]
        exact mul_nonneg (by positivity) (zero_nonneg ..)
    have hw := weighted_residue_pair_eq_poisson (n1 := n) (n2 := k) hM h₁.1 h₂.1 h₁.2 h₂.2
    change W = crtZeroFrequency M (q*r) (q*s) n k + nonzeroPairContribution M (q*r) (q*s) n k at hw
    have herr : |nonzeroPairContribution M (q*r) (q*s) n k| ≤ W+|crtZeroFrequency M (q*r) (q*s) n k| := by
      calc
        _ = |W-crtZeroFrequency M (q*r) (q*s) n k| := by rw [hw]; congr 1; ring
        _ ≤ _ := by simpa only [abs_of_nonneg hW] using abs_sub W (crtZeroFrequency M (q*r) (q*s) n k)
    apply (mul_le_mul_of_nonneg_left herr (Nat.cast_nonneg q)).trans
    rw [mul_add]
    exact add_le_add hsum hz
  · rw [if_neg hb,abs_zero,mul_zero]
    exact add_nonneg hpos (mul_nonneg (by positivity) (zero_nonneg ..))
private theorem rotate4 {α β γ δ V : Type*} [AddCommMonoid V]
    (A : Finset α) (B : Finset β) (C : Finset γ) (D : Finset δ) (F : α → β → γ → δ → V) :
    (∑ a ∈ A, ∑ b ∈ B, ∑ c ∈ C, ∑ d ∈ D, F a b c d) =
      ∑ d ∈ D, ∑ a ∈ A, ∑ b ∈ B, ∑ c ∈ C, F a b c d := by
  calc
    _ = ∑ a ∈ A, ∑ b ∈ B, ∑ d ∈ D, ∑ c ∈ C, F a b c d :=
      sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_comm
    _ = ∑ a ∈ A, ∑ d ∈ D, ∑ b ∈ B, ∑ c ∈ C, F a b c d :=
      sum_congr rfl fun _ _ => sum_comm
    _ = _ := sum_comm
private theorem physical_sum (P : Finset ℕ) (R S B G T : ℕ) (hG : 0 < G) (M : ℝ)
    (hP : ∀ n ∈ P, 3 ≤ n)
    (hT : ∀ m ∈ dyadicCutoffNatSupport M, m ≠ 0 → ∀ n ∈ P, (m*n-2).divisors.card ≤ T) :
    (∑ q ∈ Icc 1 R, ∑ r ∈ Icc 1 S, ∑ s ∈ Icc 1 S, ∑ n ∈ P, ∑ k ∈ P,
      ∑ m ∈ dyadicCutoffNatSupport M, positivePhysical m n B G q r s k) ≤
      (P.card : ℝ)*(B/G : ℕ)*(dyadicCutoffNatSupport M).card*(T : ℝ)^4 := by
  let J := dyadicCutoffNatSupport M
  let A := fun q r s n k m => positivePhysical m n B G q r s k
  have hmrow (m n : ℕ) (hm : m ∈ J) (hn : n ∈ P) :
      (∑ q ∈ Icc 1 R, ∑ r ∈ Icc 1 S, ∑ k ∈ P, ∑ s ∈ Icc 1 S, A q r s n k m)
      ≤ (B/G : ℕ)*(T : ℝ)^4 := by
    by_cases hz : m=0
    · simp [A,positivePhysical,hz]; positivity
    · have hprod (i : ℕ) (hi : i ∈ P) : 2 < m*i :=
        lt_of_lt_of_le (hP i hi) (Nat.le_mul_of_pos_left i (Nat.pos_of_ne_zero hz))
      have hh := strictBandResidue_sum_le P (Icc 1 S) R m n B G T hG (hprod n hn)
        (fun i hi => ⟨hprod i hi,hT m hm hz i hi⟩)
      have hh' : (∑ q ∈ Icc 1 R, ∑ r ∈ Icc 1 S, ∑ k ∈ P, ∑ s ∈ Icc 1 S,
          strictBandResidueAtom m n B G q r s k) ≤ (B/G)*T^4 := by
        apply hh.trans
        calc
          _ ≤ T^3*((B/G)*T) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (hT m hm hz n hn) 3)
          _ = _ := by ring
      dsimp only [A,positivePhysical]
      simp only [if_neg hz]
      exact_mod_cast hh'
  calc
    _ = ∑ q ∈ Icc 1 R, ∑ r ∈ Icc 1 S, ∑ m ∈ J, ∑ s ∈ Icc 1 S, ∑ n ∈ P, ∑ k ∈ P,
        A q r s n k m := sum_congr rfl fun q _ => sum_congr rfl fun r _ => rotate4 _ _ _ _ _
    _ = ∑ q ∈ Icc 1 R, ∑ m ∈ J, ∑ r ∈ Icc 1 S, ∑ s ∈ Icc 1 S, ∑ n ∈ P, ∑ k ∈ P,
        A q r s n k m := sum_congr rfl fun _ _ => sum_comm
    _ = ∑ m ∈ J, ∑ q ∈ Icc 1 R, ∑ r ∈ Icc 1 S, ∑ s ∈ Icc 1 S, ∑ n ∈ P, ∑ k ∈ P,
        A q r s n k m := sum_comm
    _ ≤ ∑ _m ∈ J, ∑ _n ∈ P, (B/G : ℕ)*(T : ℝ)^4 := by
      apply sum_le_sum; intro m hm
      rw [rotate4]
      apply sum_le_sum; intro n hn
      refine le_trans (le_of_eq ?_) (hmrow m n hm hn)
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_comm
    _ = _ := by simp only [sum_const,nsmul_eq_mul,J]; ring
private theorem zero_row (P : Finset ℕ) (n B G q r s : ℕ) (hG : 0 < G) (hq : 0 < q) :
    (∑ k ∈ P, positiveZero n B G q r s k) ≤ (B/G : ℕ)/((q*r).lcm (q*s) : ℝ) := by
  by_cases hGt : G ≤ r.gcd s
  · have ht : 0 < r.gcd s := lt_of_lt_of_le hG hGt
    let J := P.filter (fun k => n < k ∧ k ≤ n+B ∧ Nat.ModEq (q*r.gcd s) n k)
    have he : (∑ k ∈ P, positiveZero n B G q r s k) =
        (J.card : ℝ)*((q : ℝ)/((q*r).lcm (q*s) : ℝ)) := by
      simp only [positiveZero,hGt,true_and,← sum_filter,sum_const,nsmul_eq_mul,J]
    have hcount := strictBandResidues_card P n B (q*r.gcd s) (Nat.mul_pos hq ht)
    have hpay : q*(B/(q*r.gcd s)) ≤ B/G := by
      apply le_trans _ (Nat.div_le_div_left hGt hG)
      rw [Nat.mul_comm q (r.gcd s),← Nat.div_div_eq_div_mul]
      apply Nat.mul_div_le
    have hcount' : J.card*q ≤ B/G := by
      rw [Nat.mul_comm J.card q]
      exact (Nat.mul_le_mul_left q hcount).trans hpay
    rw [he,← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hcount') (Nat.cast_nonneg _)
  · simp only [positiveZero,hGt,false_and,if_false,sum_const_zero]; positivity
private theorem reciprocal_sum (R S : ℕ) :
    (∑ q ∈ Icc 1 R, ∑ r ∈ Icc 1 S, ∑ s ∈ Icc 1 S, 1/((q*r).lcm (q*s) : ℝ)) ≤
      (1+log (R:ℝ))*(1+log (S:ℝ))^3 := by
  have hS := BombieriVinogradov.RealAnalysis.sum_one_div_Icc_le_one_add_log S
  have hR := BombieriVinogradov.RealAnalysis.sum_one_div_Icc_le_one_add_log R
  have hH : commonHarmonic S ≤ 1+log (S:ℝ) := hS
  have hnon := commonHarmonic_nonneg S
  have hpair : (∑ r ∈ Icc 1 S, ∑ s ∈ Icc 1 S, 1/(r.lcm s : ℝ)) ≤ (1+log (S:ℝ))^3 := by
    have hc := common_gcd_pair_weight_le 1 S (by norm_num) (fun _ => 1) (fun _ => by norm_num)
    simp only [Nat.cast_one,one_mul,mul_one] at hc
    apply hc.trans
    calc
      _ = (commonHarmonic S)^3 := by unfold commonHarmonic; ring
      _ ≤ _ := pow_le_pow_left₀ hnon hH _
  calc
    _ = ∑ q ∈ Icc 1 R, (1/(q:ℝ))*(∑ r ∈ Icc 1 S, ∑ s ∈ Icc 1 S, 1/(r.lcm s : ℝ)) := by
      simp only [Nat.lcm_mul_left,Nat.cast_mul,mul_sum,one_div,mul_inv]
    _ ≤ ∑ q ∈ Icc 1 R, (1/(q:ℝ))*(1+log (S:ℝ))^3 := by
      exact sum_le_sum fun q _ => mul_le_mul_of_nonneg_left hpair (by positivity)
    _ ≤ _ := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right hR (pow_nonneg (hnon.trans hH) _)
private theorem zero_sum (P : Finset ℕ) (R S B G : ℕ) (hG : 0 < G) :
    (∑ q ∈ Icc 1 R, ∑ r ∈ Icc 1 S, ∑ s ∈ Icc 1 S, ∑ n ∈ P, ∑ k ∈ P,
      positiveZero n B G q r s k) ≤ (P.card : ℝ)*(B/G : ℕ)*(1+log (R:ℝ))*(1+log (S:ℝ))^3 := by
  calc
    _ ≤ ∑ q ∈ Icc 1 R, ∑ r ∈ Icc 1 S, ∑ s ∈ Icc 1 S, ∑ _n ∈ P,
        (B/G : ℕ)/((q*r).lcm (q*s) : ℝ) := by
      apply sum_le_sum; intro q hq
      apply sum_le_sum; intro r _
      apply sum_le_sum; intro s _
      apply sum_le_sum; intro n _
      exact zero_row P n B G q r s hG (mem_Icc.mp hq).1
    _ = ((P.card : ℝ)*(B/G : ℕ))*
        ∑ q ∈ Icc 1 R, ∑ r ∈ Icc 1 S, ∑ s ∈ Icc 1 S, 1/((q*r).lcm (q*s) : ℝ) := by
      simp only [sum_const,nsmul_eq_mul,mul_sum,div_eq_mul_inv,mul_assoc,one_mul]
    _ ≤ _ := (mul_le_mul_of_nonneg_left (reciprocal_sum R S) (by positivity)).trans_eq (by ring)
theorem strictUpperSigned_le (P D : Finset ℕ) (R S B G T : ℕ) (hG : 0 < G)
    (g : ℕ → ℂ) (keep : ℕ → ℕ → ℕ → Prop) (M : ℝ) (hM : 0 < M)
    (hP : ∀ n ∈ P, 3 ≤ n) (hD : ∀ d ∈ D, 0 < d ∧ d.Coprime 2)
    (hg : ∀ s ∈ Icc 1 S, ‖g s‖ ≤ 1)
    (hT : ∀ m ∈ dyadicCutoffNatSupport M, m ≠ 0 → ∀ n ∈ P, (m*n-2).divisors.card ≤ T) :
    ‖strictUpperSigned P D R S B G g keep M‖ ≤
      (P.card : ℝ)*(B/G : ℕ)*(((dyadicCutoffNatSupport M).card : ℝ)*(T : ℝ)^4+
        (M*|dyadicCutoffMass|)*(1+log (R:ℝ))*(1+log (S:ℝ))^3) := by
  let F := fun q r s n k => (∑ m ∈ dyadicCutoffNatSupport M, positivePhysical m n B G q r s k)+
    (M*|dyadicCutoffMass|)*positiveZero n B G q r s k
  have hpos : ∀ q r s n k, 0 ≤ F q r s n k := fun q r s n k =>
    add_nonneg (sum_nonneg fun _ _ => physical_nonneg ..) (mul_nonneg (by positivity) (zero_nonneg ..))
  have hnorm : ‖strictUpperSigned P D R S B G g keep M‖ ≤
      ∑ q ∈ Icc 1 R, ∑ r ∈ Icc 1 S, ∑ s ∈ Icc 1 S, ∑ n ∈ P, ∑ k ∈ P, F q r s n k := by
    unfold strictUpperSigned commonWeightedPairSum
    apply (norm_sum_le _ _).trans
    apply sum_le_sum; intro q _
    apply (norm_sum_le _ _).trans
    apply sum_le_sum; intro r hr
    apply (norm_sum_le _ _).trans
    apply sum_le_sum; intro s hs
    by_cases hd : q*r ∈ D ∧ q*s ∈ D ∧ keep q r s ∧ G ≤ r.gcd s
    · rw [if_pos hd]
      let E := fun n k => if n < k ∧ k ≤ n+B then nonzeroPairContribution M (q*r) (q*s) n k else 0
      have he : ‖g r*star (g s)‖ ≤ 1 := by
        rw [norm_mul,norm_star]
        simpa using mul_le_mul (hg r hr) (hg s hs) (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 1)
      have hcoe : ‖(q : ℂ)*(g r*star (g s))‖ ≤ (q : ℝ) := by
        rw [norm_mul,Complex.norm_natCast]
        simpa only [mul_one] using mul_le_mul_of_nonneg_left he (Nat.cast_nonneg q)
      change ‖(q : ℂ)*(g r*star (g s))*(∑ n ∈ P, ∑ k ∈ P, (E n k : ℂ))‖ ≤ _
      simp only [← Complex.ofReal_sum,norm_mul,Complex.norm_real,Real.norm_eq_abs] at hcoe ⊢
      have hinner : |∑ n ∈ P, ∑ k ∈ P, E n k| ≤ ∑ n ∈ P, ∑ k ∈ P, |E n k| :=
        (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun n _ => abs_sum_le_sum_abs _ _)
      apply (mul_le_mul hcoe hinner (abs_nonneg _) (Nat.cast_nonneg _)).trans
      simp only [mul_sum]
      exact sum_le_sum fun n _ => sum_le_sum fun k _ =>
        strict_point hM n k B G q r s (hD _ hd.1) (hD _ hd.2.1) hd.2.2.2
    · rw [if_neg hd,norm_zero]
      exact sum_nonneg fun n _ => sum_nonneg fun k _ => hpos q r s n k
  apply hnorm.trans
  simp only [F,sum_add_distrib,← mul_sum]
  exact (add_le_add (physical_sum P R S B G T hG M hP hT)
    (mul_le_mul_of_nonneg_left (zero_sum P R S B G hG) (by positivity))).trans_eq (by ring)
private theorem nonzero_comm {M : ℝ} (hM : 0 < M) {d e : ℕ}
    (hd : 0 < d ∧ d.Coprime 2) (he : 0 < e ∧ e.Coprime 2) (n k : ℕ) :
    nonzeroPairContribution M d e n k = nonzeroPairContribution M e d k n := by
  have identity (b c i j : ℕ) (hb : 0 < b ∧ b.Coprime 2) (hc : 0 < c ∧ c.Coprime 2) :
      nonzeroPairContribution M b c i j =
        weightedPairCount (dyadicCutoffNatSupport M) (fun m => scaledDyadicCutoff M m)
          (fun m => Nat.ModEq b (m*i) 2) (fun m => Nat.ModEq c (m*j) 2) -
          crtZeroFrequency M b c i j := by
    have hh := weighted_residue_pair_eq_poisson (n1 := i) (n2 := j) hM hb.1 hc.1 hb.2 hc.2
    change _ = _ + nonzeroPairContribution M b c i j at hh
    linarith only [hh]
  have flip (b c i j : ℕ) (h : crtCompatible b c i j) : crtCompatible c b j i := by
    exact ⟨h.2.1,h.1,by simpa only [Nat.gcd_comm c b] using h.2.2.symm⟩
  have hiff : crtCompatible d e n k ↔ crtCompatible e d k n := ⟨flip d e n k,flip e d k n⟩
  rw [identity d e n k hd he,identity e d k n he hd]
  unfold crtZeroFrequency weightedPairCount
  rw [propext hiff,Nat.lcm_comm d e]
  simp only [and_comm]
def strictLowerSigned (P D : Finset ℕ) (R S B G : ℕ) (g : ℕ → ℂ)
    (keep : ℕ → ℕ → ℕ → Prop) (M : ℝ) : ℂ :=
  commonWeightedPairSum P D R S g (fun q r s => keep q r s ∧ G ≤ r.gcd s)
    (fun d e n k => if k < n ∧ n ≤ k+B then nonzeroPairContribution M d e n k else 0)
theorem strictLowerSigned_eq_star (P D : Finset ℕ) (R S B G : ℕ) (g : ℕ → ℂ)
    (keep : ℕ → ℕ → ℕ → Prop) (M : ℝ) (hM : 0 < M)
    (hD : ∀ d ∈ D, 0 < d ∧ d.Coprime 2) :
    strictLowerSigned P D R S B G g keep M =
      star (strictUpperSigned P D R S B G g (fun q r s => keep q s r) M) := by
  unfold strictLowerSigned strictUpperSigned commonWeightedPairSum
  simp only [star_sum]
  apply sum_congr rfl; intro q _
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl; intro r _
  apply sum_congr rfl; intro s _
  have hf : (q*s ∈ D ∧ q*r ∈ D ∧ keep q r s ∧ G ≤ s.gcd r) ↔
      (q*r ∈ D ∧ q*s ∈ D ∧ keep q r s ∧ G ≤ r.gcd s) := by
    rw [Nat.gcd_comm s r]
    tauto
  by_cases h : q*r ∈ D ∧ q*s ∈ D ∧ keep q r s ∧ G ≤ r.gcd s
  · rw [if_pos h,if_pos (hf.mpr h)]
    have hi : (∑ n ∈ P, ∑ k ∈ P, if k < n ∧ n ≤ k+B then nonzeroPairContribution M (q*r) (q*s) n k else 0) =
        ∑ n ∈ P, ∑ k ∈ P, if n < k ∧ k ≤ n+B then nonzeroPairContribution M (q*s) (q*r) n k else 0 := by
      conv_lhs => rw [sum_comm]
      apply sum_congr rfl; intro n _
      apply sum_congr rfl; intro k _
      rw [nonzero_comm hM (hD _ h.1) (hD _ h.2.1)]
    simp only [← Complex.ofReal_sum]
    rw [hi]
    simp [mul_left_comm,mul_assoc]
  · simp only [if_neg h,if_neg (hf.not.mpr h),star_zero]
def strictBandSigned (P D : Finset ℕ) (R S B G : ℕ) (g : ℕ → ℂ)
    (keep : ℕ → ℕ → ℕ → Prop) (M : ℝ) : ℂ :=
  commonWeightedPairSum P D R S g (fun q r s => keep q r s ∧ G ≤ r.gcd s)
    (fun d e n k => if (n < k ∧ k ≤ n+B) ∨ (k < n ∧ n ≤ k+B)
      then nonzeroPairContribution M d e n k else 0)
theorem strictBandSigned_le (P D : Finset ℕ) (R S B G T : ℕ) (hG : 0 < G)
    (g : ℕ → ℂ) (keep : ℕ → ℕ → ℕ → Prop) (M : ℝ) (hM : 0 < M)
    (hP : ∀ n ∈ P, 3 ≤ n) (hD : ∀ d ∈ D, 0 < d ∧ d.Coprime 2)
    (hg : ∀ s ∈ Icc 1 S, ‖g s‖ ≤ 1)
    (hT : ∀ m ∈ dyadicCutoffNatSupport M, m ≠ 0 → ∀ n ∈ P, (m*n-2).divisors.card ≤ T) :
    ‖strictBandSigned P D R S B G g keep M‖ ≤
      2*((P.card : ℝ)*(B/G : ℕ)*(((dyadicCutoffNatSupport M).card : ℝ)*(T : ℝ)^4+
        (M*|dyadicCutoffMass|)*(1+log (R:ℝ))*(1+log (S:ℝ))^3)) := by
  have hs : strictBandSigned P D R S B G g keep M = strictUpperSigned P D R S B G g keep M+
      strictLowerSigned P D R S B G g keep M := by
    unfold strictBandSigned strictUpperSigned strictLowerSigned
    rw [← commonWeightedPairSum_add]
    congr 1
    funext d e n k
    by_cases h : n < k ∧ k ≤ n+B
    · have h' : ¬ (k < n ∧ n ≤ k+B) := by omega
      simp [h,h']
    · simp [h]
  rw [hs,strictLowerSigned_eq_star P D R S B G g keep M hM hD]
  apply (norm_add_le _ _).trans
  rw [norm_star,two_mul]
  exact add_le_add (strictUpperSigned_le P D R S B G T hG g keep M hM hP hD hg hT)
    (strictUpperSigned_le P D R S B G T hG g (fun q r s => keep q s r) M hM hP hD hg hT)
end TwinH2.Linnik
end
end
section
noncomputable section
open Finset Real
open scoped BigOperators Classical
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
namespace TwinH2.Linnik
private theorem rotate_sum {α β γ δ V : Type*} [AddCommMonoid V]
    (A : Finset α) (B : Finset β) (C : Finset γ) (D : Finset δ)
    (F : α → β → γ → δ → V) :
    (∑ a ∈ A, ∑ b ∈ B, ∑ c ∈ C, ∑ d ∈ D, F a b c d) =
    ∑ d ∈ D, ∑ a ∈ A, ∑ b ∈ B, ∑ c ∈ C, F a b c d := by
  calc
    _ = ∑ a ∈ A, ∑ b ∈ B, ∑ d ∈ D, ∑ c ∈ C, F a b c d :=
      sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_comm
    _ = ∑ a ∈ A, ∑ d ∈ D, ∑ b ∈ B, ∑ c ∈ C, F a b c d :=
      sum_congr rfl fun _ _ => sum_comm
    _ = _ := sum_comm
private theorem sum_divisor_indicator (A : Finset ℕ) {y : ℕ} (hy : y ≠ 0) :
    (∑ d ∈ A, if d ∣ y then (1 : ℝ) else 0) ≤ (y.divisors.card : ℝ) := by
  rw [← sum_filter]
  simp only [sum_const,nsmul_eq_mul,mul_one,Nat.cast_le]
  apply card_le_card
  intro d hd
  exact Nat.mem_divisors.mpr ⟨(mem_filter.mp hd).2,hy⟩
theorem diagonal_residue_divisor_bound (R S m n : ℕ) (hmn : 2 < m*n) :
    (∑ q ∈ Icc 1 R, ∑ s₁ ∈ Icc 1 S, ∑ s₂ ∈ Icc 1 S,
      if Nat.ModEq (q*s₁) (m*n) 2 ∧ Nat.ModEq (q*s₂) (m*n) 2
      then (q : ℝ) else 0) ≤ (R : ℝ)*((m*n-2).divisors.card : ℝ)^3 := by
  let y := m*n-2
  have hy : y ≠ 0 := by dsimp [y]; omega
  let I := fun d : ℕ => if d ∣ y then (1 : ℝ) else 0
  have hI : ∀ d, 0 ≤ I d := fun d => by dsimp [I]; split_ifs <;> norm_num
  have hq := sum_divisor_indicator (Icc 1 R) hy
  have hs := sum_divisor_indicator (Icc 1 S) hy
  calc
    _ ≤ ∑ q ∈ Icc 1 R, ∑ s₁ ∈ Icc 1 S, ∑ s₂ ∈ Icc 1 S,
        (R : ℝ)*I q*I s₁*I s₂ := by
      apply sum_le_sum
      intro q hq'
      apply sum_le_sum
      intro s₁ _
      apply sum_le_sum
      intro s₂ _
      split_ifs with h
      · have h₁ : q*s₁ ∣ y := h.1.symm.dvd'
        have h₂ : q*s₂ ∣ y := h.2.symm.dvd'
        simp only [I,if_pos ((dvd_mul_right q s₁).trans h₁),
          if_pos ((dvd_mul_left s₁ q).trans h₁),if_pos ((dvd_mul_left s₂ q).trans h₂),mul_one]
        exact_mod_cast (mem_Icc.mp hq').2
      · exact mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hI _)) (hI _)) (hI _)
    _ = (R : ℝ)*(∑ q ∈ Icc 1 R, I q)*(∑ s ∈ Icc 1 S, I s)*(∑ s ∈ Icc 1 S, I s) := by
      simp only [← mul_sum,← sum_mul]
    _ ≤ (R : ℝ)*(y.divisors.card : ℝ)*(y.divisors.card : ℝ)*(y.divisors.card : ℝ) := by
      have h₁ : (∑ q ∈ Icc 1 R, I q) ≤ (y.divisors.card : ℝ) := hq
      have h₂ : (∑ s ∈ Icc 1 S, I s) ≤ (y.divisors.card : ℝ) := hs
      gcongr
    _ = _ := by ring
private theorem divisor_cube_uniform {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 0 < k → ∀ X : ℝ, (k : ℝ) ≤ X →
      (k.divisors.card : ℝ)^3 ≤ C*X^ε := by
  obtain ⟨C,hC,hk⟩ := divisors_completion_loss (show 0 < ε/3 by linarith)
  refine ⟨C^3,by positivity,?_⟩
  intro k hkpos X hX
  have hR : (1 : ℝ) ≤ k := by exact_mod_cast hkpos
  have hlog := Real.log_nonneg hR
  have hdiv : (k.divisors.card : ℝ) ≤ C*(k : ℝ)^(ε/3) :=
    (le_mul_of_one_le_right (Nat.cast_nonneg _) (by linarith : 1 ≤ 3+2*Real.log k)).trans
      (hk k hkpos)
  calc
    _ ≤ (C*(k : ℝ)^(ε/3))^3 := by gcongr
    _ = C^3*(k : ℝ)^ε := by
      rw [mul_pow,← Real.rpow_mul_natCast (Nat.cast_nonneg k)]
      congr 2
      norm_num
    _ ≤ C^3*X^ε := by gcongr
private def diagonalW (M : ℝ) (d₁ d₂ n : ℕ) : ℝ :=
  weightedPairCount (dyadicCutoffNatSupport M) (fun m => scaledDyadicCutoff M m)
    (fun m => Nat.ModEq d₁ (m*n) 2) (fun m => Nat.ModEq d₂ (m*n) 2)
private theorem diagonalW_nonneg (M : ℝ) (d₁ d₂ n : ℕ) : 0 ≤ diagonalW M d₁ d₂ n := by
  unfold diagonalW weightedPairCount
  apply sum_nonneg
  intro m _
  split_ifs <;> first | exact scaledDyadicCutoff_nonneg _ _ | exact le_rfl
private theorem diagonal_nonzero_abs {M : ℝ} (hM : 0 < M) {d₁ d₂ : ℕ}
    (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (ho₁ : d₁.Coprime 2) (ho₂ : d₂.Coprime 2) (n : ℕ) :
    |nonzeroPairContribution M d₁ d₂ n n| ≤
      diagonalW M d₁ d₂ n + (M*|dyadicCutoffMass|)/(d₁.lcm d₂ : ℝ) := by
  have hw := weighted_residue_pair_eq_poisson (n1 := n) (n2 := n) hM hd₁ hd₂ ho₁ ho₂
  change diagonalW M d₁ d₂ n = crtZeroFrequency M d₁ d₂ n n + nonzeroPairContribution M d₁ d₂ n n at hw
  have hz : |crtZeroFrequency M d₁ d₂ n n| ≤ (M*|dyadicCutoffMass|)/(d₁.lcm d₂ : ℝ) := by
    unfold crtZeroFrequency
    split_ifs
    · rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ M/(d₁.lcm d₂ : ℝ))]
      exact le_of_eq (by ring)
    · rw [abs_zero]; positivity
  calc
    _ = |diagonalW M d₁ d₂ n-crtZeroFrequency M d₁ d₂ n n| := by rw [hw]; congr 1; ring
    _ ≤ |diagonalW M d₁ d₂ n|+|crtZeroFrequency M d₁ d₂ n n| := abs_sub _ _
    _ ≤ _ := by rw [abs_of_nonneg (diagonalW_nonneg ..)]; gcongr
private theorem diagonalW_sum {M X K : ℝ} (hM : 0 < M) (hK : 0 ≤ K)
    (R S n : ℕ) (hn : 3 ≤ n)
    (hprod : ∀ m ∈ dyadicCutoffNatSupport M, ((m*n : ℕ) : ℝ) ≤ X)
    (hτ : ∀ k : ℕ, 0 < k → (k : ℝ) ≤ X → (k.divisors.card : ℝ)^3 ≤ K) :
    (∑ q ∈ Icc 1 R, ∑ r ∈ Icc 1 S, ∑ s ∈ Icc 1 S,
      (q : ℝ)*diagonalW M (q*r) (q*s) n) ≤
      ((dyadicCutoffNatSupport M).card : ℝ)*R*K := by
  simp only [diagonalW,weightedPairCount,mul_sum]
  rw [rotate_sum]
  calc
    _ ≤ ∑ _m ∈ dyadicCutoffNatSupport M, (R : ℝ)*K := by
      apply sum_le_sum
      intro m hm
      by_cases hz : scaledDyadicCutoff M m=0
      · simp only [hz,ite_self,mul_zero,sum_const_zero]; positivity
      have hmpos : 0 < m := by
        have hlow := (scaledDyadicCutoff_mem_Icc_of_ne_zero hM hz).1
        by_contra! h
        have he : m = 0 := by omega
        rw [he,Nat.cast_zero] at hlow
        linarith
      have hmn : 2 < m*n := by
        have he := Nat.le_mul_of_pos_left n hmpos
        omega
      have hy := hτ (m*n-2) (by omega) ((by exact_mod_cast Nat.sub_le (m*n) 2 :
          ((m*n-2 : ℕ) : ℝ) ≤ ((m*n : ℕ) : ℝ)).trans (hprod m hm))
      calc
        _ ≤ ∑ q ∈ Icc 1 R, ∑ r ∈ Icc 1 S, ∑ s ∈ Icc 1 S,
            if Nat.ModEq (q*r) (m*n) 2 ∧ Nat.ModEq (q*s) (m*n) 2 then (q : ℝ) else 0 := by
          apply sum_le_sum; intro q _
          apply sum_le_sum; intro r _
          apply sum_le_sum; intro s _
          split_ifs
          · simpa only [mul_one] using mul_le_mul_of_nonneg_left
              (scaledDyadicCutoff_le_one M m) (Nat.cast_nonneg q)
          · simp only [mul_zero,le_refl]
        _ ≤ _ := (diagonal_residue_divisor_bound R S m n hmn).trans
          (mul_le_mul_of_nonneg_left hy (Nat.cast_nonneg _))
    _ = _ := by simp only [sum_const,nsmul_eq_mul]; ring
private theorem diagonal_lcm_sum (R S : ℕ) :
    (∑ q ∈ Icc 1 R, ∑ r ∈ Icc 1 S, ∑ s ∈ Icc 1 S,
      (q : ℝ)/((q*r).lcm (q*s) : ℝ)) ≤ (R : ℝ)*(1+Real.log (S : ℝ))^3 := by
  have hh := common_gcd_lcm_sum_le R S (fun _ => 1) (fun _ => by norm_num)
  simp only [mul_one,sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel] at hh
  calc
    _ ≤ _ := hh
    _ = (1+Real.log (S : ℝ))^2*((∑ h ∈ Icc 1 S, 1/(h : ℝ))*(R : ℝ)) := by
      simp only [sum_mul]
    _ ≤ (1+Real.log (S : ℝ))^2*((1+Real.log (S : ℝ))*(R : ℝ)) := by
      gcongr
      exact BombieriVinogradov.RealAnalysis.sum_one_div_Icc_le_one_add_log S
    _ = _ := by ring
def diagonalSignedNonzero (P D : Finset ℕ) (R S : ℕ) (g : ℕ → ℂ)
    (keep : ℕ → ℕ → ℕ → Prop) (M : ℝ) : ℂ :=
  commonWeightedPairSum P D R S g keep (fun d₁ d₂ n₁ n₂ =>
    if n₁=n₂ then nonzeroPairContribution M d₁ d₂ n₁ n₂ else 0)
theorem diagonalSignedNonzero_le {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (P D : Finset ℕ) (R S : ℕ) (g : ℕ → ℂ)
      (keep : ℕ → ℕ → ℕ → Prop) (M X : ℝ), 0 < M → 0 ≤ X →
      (∀ n ∈ P, 3 ≤ n) →
      (∀ n ∈ P, ∀ m ∈ dyadicCutoffNatSupport M, ((m*n : ℕ) : ℝ) ≤ X) →
      (∀ d ∈ D, 0 < d ∧ d.Coprime 2) → (∀ s ∈ Icc 1 S, ‖g s‖ ≤ 1) →
      ‖diagonalSignedNonzero P D R S g keep M‖ ≤
        (P.card : ℝ)*R*(((dyadicCutoffNatSupport M).card : ℝ)*C*X^ε +
          M*|dyadicCutoffMass| * (1+Real.log (S : ℝ))^3) := by
  obtain ⟨C,hC,hτ⟩ := divisor_cube_uniform hε
  refine ⟨C,hC,?_⟩
  intro P D R S g keep M X hM hX hP hprod hD hg
  let K := C*X^ε
  have hK : 0 ≤ K := by dsimp [K]; positivity
  let F := fun (q r s n : ℕ) => (q : ℝ)*diagonalW M (q*r) (q*s) n +
    (M*|dyadicCutoffMass|)*((q : ℝ)/((q*r).lcm (q*s) : ℝ))
  have hpos : ∀ q r s n, 0 ≤ F q r s n := by
    intro q r s n
    exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) (diagonalW_nonneg ..)) (by positivity)
  have hnorm : ‖diagonalSignedNonzero P D R S g keep M‖ ≤
      ∑ q ∈ Icc 1 R, ∑ r ∈ Icc 1 S, ∑ s ∈ Icc 1 S, ∑ n ∈ P, F q r s n := by
    unfold diagonalSignedNonzero commonWeightedPairSum
    apply (norm_sum_le _ _).trans
    apply sum_le_sum; intro q hq
    apply (norm_sum_le _ _).trans
    apply sum_le_sum; intro r hr
    apply (norm_sum_le _ _).trans
    apply sum_le_sum; intro s hs
    by_cases hd : q*r ∈ D ∧ q*s ∈ D ∧ keep q r s
    · rw [if_pos hd]
      have hdiag (n : ℕ) (hn : n ∈ P) :
          (∑ k ∈ P, if n=k then nonzeroPairContribution M (q*r) (q*s) n k else 0) =
            nonzeroPairContribution M (q*r) (q*s) n n := by
        rw [sum_eq_single_of_mem n hn]
        · simp only [if_true]
        · intro k _ hne
          exact if_neg (Ne.symm hne)
      simp only [← Complex.ofReal_sum]
      rw [sum_congr rfl hdiag]
      have hgs : ‖g r*star (g s)‖ ≤ 1 := by
        rw [norm_mul,norm_star]
        simpa using mul_le_mul (hg r hr) (hg s hs) (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
      rw [norm_mul,norm_mul,Complex.norm_natCast,Complex.norm_real,Real.norm_eq_abs]
      calc
        _ ≤ (q : ℝ)*(∑ n ∈ P, |nonzeroPairContribution M (q*r) (q*s) n n|) :=
          mul_le_mul (by simpa using mul_le_mul_of_nonneg_left hgs (Nat.cast_nonneg q))
            (abs_sum_le_sum_abs _ _) (abs_nonneg _) (Nat.cast_nonneg _)
        _ = _ := mul_sum ..
        _ ≤ _ := by
          apply sum_le_sum; intro n hn
          exact (mul_le_mul_of_nonneg_left (diagonal_nonzero_abs hM
              (hD _ hd.1).1 (hD _ hd.2.1).1 (hD _ hd.1).2 (hD _ hd.2.1).2 n)
            (Nat.cast_nonneg q)).trans_eq (by dsimp [F]; ring)
    · rw [if_neg hd,norm_zero]
      exact sum_nonneg fun n _ => hpos _ _ _ n
  rw [rotate_sum] at hnorm
  apply hnorm.trans
  calc
    _ ≤ ∑ _n ∈ P, (((dyadicCutoffNatSupport M).card : ℝ)*R*K+
        (M*|dyadicCutoffMass|)*((R : ℝ)*(1+Real.log (S : ℝ))^3)) := by
      apply sum_le_sum; intro n hn
      simp only [F,sum_add_distrib,←mul_sum]
      apply add_le_add
      · simpa only [← mul_sum] using
          (diagonalW_sum hM hK R S n (hP n hn) (hprod n hn) (fun k hk h => hτ k hk X h))
      · exact mul_le_mul_of_nonneg_left (diagonal_lcm_sum R S) (by positivity)
    _ = _ := by simp only [sum_const,nsmul_eq_mul,K]; ring
end TwinH2.Linnik
end
end
section
noncomputable section
open Finset Real Filter
open scoped BigOperators Classical
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open TwinH2.PrimeConditions TwinH2.Dispersion
namespace TwinH2.Linnik
private theorem rotated_tau {e : ℝ} (he : 0<e) :
    ∃ C : ℝ, 0<C ∧ ∀ j : ℕ, 0<j → (j.divisors.card:ℝ) ≤ C*(j:ℝ)^e := by
  obtain ⟨C,hC,h⟩ := divisors_completion_loss he
  refine ⟨C,hC,fun j hj => ?_⟩
  have hl := log_nonneg (show (1:ℝ)≤j by exact_mod_cast hj)
  exact (le_mul_of_one_le_right (Nat.cast_nonneg _) (by linarith : 1≤3+2*log j)).trans (h j hj)
private theorem rotated_logs : ∀ᶠ Y : ℝ in atTop, ∀ R S : ℕ, 1≤R → 1≤S →
    (R:ℝ)≤Y → (S:ℝ)≤Y →
    (1+log (R:ℝ))*(1+log (S:ℝ))^3 ≤ 16*Y^(1/4000:ℝ) := by
  have h := (isLittleO_log_rpow_rpow_atTop (4:ℝ) (by norm_num : (0:ℝ)<1/4000)).bound zero_lt_one
  filter_upwards [h,eventually_ge_atTop (exp 1)] with Y hy hY
  have hY0 := (exp_pos 1).trans_le hY
  have hL : 1 ≤ log Y := by simpa only [log_exp] using log_le_log (exp_pos 1) hY
  have h4 : (log Y)^4 ≤ Y^(1/4000:ℝ) := by
    norm_cast at hy
    simpa only [Real.norm_eq_abs,abs_of_nonneg (by positivity : 0≤(log Y)^4),
      abs_of_nonneg (rpow_nonneg hY0.le _),one_mul] using hy
  intro R S hR hS hRY hSY
  have hr : (1:ℝ)≤R := by exact_mod_cast hR
  have hs : (1:ℝ)≤S := by exact_mod_cast hS
  have hr' := log_le_log (by linarith : (0:ℝ)<R) hRY
  have hs' := log_le_log (by linarith : (0:ℝ)<S) hSY
  have hl := log_nonneg hs
  calc
    _ ≤ (2*log Y)*(2*log Y)^3 := mul_le_mul (by linarith)
      (pow_le_pow_left₀ (by linarith) (by linarith) _) (by positivity) (by linarith)
    _ = 16*(log Y)^4 := by ring
    _ ≤ _ := by gcongr
private theorem rotated_support {Y u M : ℝ} (hY : 1≤Y) (hu : u≤1) (hN : 2≤Y^u)
    (hM : 0<M) (hM' : M≤8*Y^(1-u)) :
    (∀ n ∈ boxPrimes (Y^u), 3≤n) ∧
    (∀ n ∈ boxPrimes (Y^u), ∀ m ∈ dyadicCutoffNatSupport M, ((m*n:ℕ):ℝ)≤64*Y) ∧
    ((dyadicCutoffNatSupport M).card:ℝ)≤26*Y^(1-u) := by
  have hY0 := zero_lt_one.trans_le hY
  have hV : 1≤Y^(1-u) := one_le_rpow hY (by linarith)
  have hc := (Nat.ceil_lt_add_one (show 0≤3*M by positivity)).le
  have hmul : Y^(1-u)*Y^u=Y := by rw [← rpow_add hY0,sub_add_cancel,rpow_one]
  refine ⟨?_,?_,?_⟩
  · intro n hn
    exact_mod_cast (hN.trans_lt (mem_filter.mp hn).2.1 : (2:ℝ)<n)
  · intro n hn m hm
    have hh : (n:ℝ)≤⌊2*Y^u⌋₊ := by exact_mod_cast (mem_Icc.mp (mem_filter.mp hn).1).2
    have hn' := hh.trans (Nat.floor_le (by positivity : (0:ℝ)≤2*Y^u))
    have hm' : (m:ℝ)≤⌈3*M⌉₊ := by exact_mod_cast (mem_Icc.mp hm).2
    have hm'' : (m:ℝ)≤32*Y^(1-u) := by linarith
    push_cast
    calc
      _ ≤ (32*Y^(1-u))*(2*Y^u) := mul_le_mul hm'' hn' (Nat.cast_nonneg _) (by positivity)
      _ = _ := by rw [show (32*Y^(1-u))*(2*Y^u)=64*(Y^(1-u)*Y^u) by ring,hmul]
  · simp only [dyadicCutoffNatSupport,Nat.card_Icc,Nat.sub_zero,Nat.cast_add,Nat.cast_one]
    linarith
theorem rotated_large_gcd_powers :
    ∃ K : ℝ, 0≤K ∧ ∀ᶠ Y : ℝ in atTop, ∀ u M : ℝ, 39/100≤u → u≤455/1000 →
      0<M → M≤8*Y^(1-u) → ∀ R S : ℕ, 1≤R → 1≤S →
      (R:ℝ)≤2*Y^(u-1/1000) → (S:ℝ)≤Y → ∀ D : Finset ℕ,
      (∀ d∈D, 0<d ∧ d.Coprime 2) → ∀ g : ℕ → ℂ, (∀ s∈Icc 1 S, ‖g s‖≤1) →
      ∀ keep : ℕ → ℕ → ℕ → Prop,
      let P := boxPrimes (Y^u)
      let G := ⌈Y^(1/2000:ℝ)⌉₊
      ‖diagonalSignedNonzero P D R S g keep M‖ ≤
        K*Y^(1+u-3/4000) ∧
      ‖strictBandSigned P D R S ⌊2*Y^u⌋₊ G g keep M‖ ≤ K*Y^(1+u-1/4000) := by
  let e : ℝ := 1/16000
  let E : ℝ := 1/4000
  have he : 0<e := by norm_num [e]
  have hE : 0<E := by norm_num [E]
  obtain ⟨C,hC,hτ⟩ := rotated_tau he
  obtain ⟨A,hA,hdiag⟩ := diagonalSignedNonzero_le hE
  let Kd := 4*(26*A*64^E+128*|dyadicCutoffMass|)
  let Ko := 8*(26*(C*64^e)^4+128*|dyadicCutoffMass|)
  refine ⟨max Kd Ko,le_trans (by dsimp [Kd]; positivity) (le_max_left _ _),?_⟩
  filter_upwards [rotated_logs,(tendsto_rpow_atTop (by norm_num : (0:ℝ)<39/100)).eventually_ge_atTop 2,
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/2)).eventually_ge_atTop 2,eventually_ge_atTop (1:ℝ)]
    with Y hlogs hNlo hhalf hY
  intro u M hu hU hM hM' R S hR hS hR' hS' D hD g hg keep
  dsimp only
  have hY0 := zero_lt_one.trans_le hY
  let P := boxPrimes (Y^u)
  let G := ⌈Y^(1/2000:ℝ)⌉₊
  let L := ⌊2*Y^u⌋₊
  let T := ⌊C*(64*Y)^e⌋₊
  have hRY : (R:ℝ)≤Y := hR'.trans <| calc
    _ ≤ Y^(1/2:ℝ)*Y^(u-1/1000) := mul_le_mul_of_nonneg_right hhalf (by positivity)
    _ = Y^(1/2+(u-1/1000)) := (rpow_add hY0 _ _).symm
    _ ≤ Y := by simpa only [rpow_one] using rpow_le_rpow_of_exponent_le hY (show 1/2+(u-1/1000)≤1 by linarith)
  have hs := rotated_support hY (by linarith : u≤1) (hNlo.trans (rpow_le_rpow_of_exponent_le hY hu)) hM hM'
  have hP := TwinH2.boxPrimes_card_le_twice (rpow_nonneg hY0.le u)
  have hlog := hlogs R S hR hS hRY hS'
  have hrlog := log_nonneg (show (1:ℝ)≤R by exact_mod_cast hR)
  have hslog := log_nonneg (show (1:ℝ)≤S by exact_mod_cast hS)
  have hcube : (1+log (S:ℝ))^3 ≤ 16*Y^E :=
    (le_mul_of_one_le_left (by positivity) (by linarith : 1≤1+log (R:ℝ))).trans hlog
  have hG' : Y^(1/2000:ℝ)≤(G:ℝ) := Nat.le_ceil _
  have hG : 0<G := by
    exact_mod_cast ((rpow_pos_of_pos hY0 (1/2000:ℝ)).trans_le hG' : (0:ℝ)<G)
  have hLG : (↑(L/G):ℝ)≤2*Y^(u-1/2000) := by
    calc
      _ ≤ (L:ℝ)/(G:ℝ) := Nat.cast_div_le
      _ ≤ (2*Y^u)/Y^(1/2000:ℝ) := div_le_div₀ (by positivity) (Nat.floor_le (by positivity)) (by positivity) hG'
      _ = _ := by rw [rpow_sub hY0]; ring
  have hT (m : ℕ) (hm : m∈dyadicCutoffNatSupport M) (hm0 : m≠0) (n : ℕ) (hn : n∈P) :
      (m*n-2).divisors.card ≤ T := by
    have hn' := hs.1 n hn
    have hm' := Nat.le_mul_of_pos_left n (Nat.pos_of_ne_zero hm0)
    apply Nat.le_floor
    apply (hτ _ (by omega : 0 < m*n-2)).trans
    exact mul_le_mul_of_nonneg_left (rpow_le_rpow (Nat.cast_nonneg _)
      ((by exact_mod_cast Nat.sub_le (m*n) 2 : ((m*n-2:ℕ):ℝ)≤((m*n:ℕ):ℝ)).trans (hs.2.1 n hn m hm)) he.le) hC.le
  have hTp : (T:ℝ)^4≤(C*64^e)^4*Y^E := by
    calc
      _ ≤ (C*(64*Y)^e)^4 := pow_le_pow_left₀ (Nat.cast_nonneg T) (Nat.floor_le (by positivity)) 4
      _ = _ := by
        rw [mul_rpow (by norm_num : (0:ℝ)≤64) hY0.le,
          show C*(64^e*Y^e)=(C*64^e)*Y^e by ring,mul_pow,← rpow_mul_natCast hY0.le]
        norm_num [e,E]
  have h64 : (64*Y)^E=64^E*Y^E := mul_rpow (by norm_num) hY0.le
  constructor
  · have hb := hdiag P D R S g keep M (64*Y)
      hM (by positivity) hs.1 hs.2.1 hD hg
    have hpow : Y^u*Y^(u-1/1000)*Y^(1-u)*Y^E=Y^(1+u-3/4000) := by
      rw [← rpow_add hY0,← rpow_add hY0,← rpow_add hY0]; congr 1; dsimp [E]; ring
    calc
      _ ≤ ((2*Y^u)*(2*Y^(u-1/1000)))*
          ((26*Y^(1-u))*A*(64^E*Y^E)+(8*Y^(1-u)) * |dyadicCutoffMass| * (16*Y^E)) := by
        apply hb.trans
        rw [h64]
        gcongr
        all_goals first | exact hP | exact hR' | exact hs.2.2
      _ = Kd*Y^(1+u-3/4000) := by rw [←hpow]; dsimp [Kd]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · have hb := strictBandSigned_le P D R S L G T hG g keep M hM hs.1 hD hg hT
    have hzero : (M*|dyadicCutoffMass|)*(1+log (R:ℝ))*(1+log (S:ℝ))^3 ≤
        ((8*Y^(1-u))*|dyadicCutoffMass|)*(16*Y^E) := by
      rw [mul_assoc]
      exact mul_le_mul (mul_le_mul_of_nonneg_right hM' (abs_nonneg _)) hlog (by positivity) (by positivity)
    have hphys := mul_le_mul hs.2.2 hTp (by positivity) (by positivity)
    have hpow : Y^u*Y^(u-1/2000)*Y^(1-u)*Y^E=Y^(1+u-1/4000) := by
      rw [← rpow_add hY0,← rpow_add hY0,← rpow_add hY0]; congr 1; dsimp [E]; ring
    calc
      _ ≤ 2*((2*Y^u)*(2*Y^(u-1/2000))*
          ((26*Y^(1-u))*((C*64^e)^4*Y^E)+((8*Y^(1-u))*|dyadicCutoffMass|)*(16*Y^E))) := by
        apply hb.trans
        exact mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul hP hLG (Nat.cast_nonneg _) (by positivity))
          (add_le_add hphys hzero) (by positivity) (by positivity)) (by norm_num)
      _ = Ko*Y^(1+u-1/4000) := by rw [←hpow]; dsimp [Ko]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
end TwinH2.Linnik
end
end
section
noncomputable section
open Finset Real Filter
open scoped BigOperators Classical
open TwinH2.Dispersion TwinH2.CommonModulusLS
namespace TwinH2.Linnik
def rotatedOffWeight (g : ℕ → ℂ) : BoxKernel := fun r x y p n =>
  if p ≠ n then (r : ℂ)*(g x*star (g y)) else 0
def rotatedFiniteOffCell (Y u M μ : ℝ) (i j : ℕ) (g : ℕ → ℂ) : ℂ :=
  let P := boxPrimes (Y^u)
  let U := bfiOddCell ⌊Y^(542/1000-u)⌋₊ j
  let V := bfiOddCell ⌊Y^(u-1/1000)⌋₊ i
  let Q := 2*(2:ℝ)^j
  let R := (2:ℝ)^i
  bfiCellSum P U V (fun r x y p n => rotatedOffWeight g r x y p n *
    crtNonzeroTruncation μ (r*x) (r*y) p n
      (bfiFrequencyHeight (Y^(1/100000:ℝ)) M Q R (x.gcd y)))
def RotatedFiniteOffDiagonal : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ Y : ℝ in atTop, ∀ a b c : ℝ, h2BoxAngles a b c →
    let u := min b c
    let R := ⌊Y^(u-1/1000)⌋₊
    let S := ⌊Y^(542/1000-u)⌋₊
    let M := Y^(a+max b c)
    ∀ i ∈ range (Nat.log2 R+1), ∀ j ∈ range (Nat.log2 S+1),
    ∀ g : ℕ → ℂ, (∀ x ∈ bfiOddCell S j, ‖g x‖ ≤ 1) →
    ∀ μ ∈ ({M,2*M} : Finset ℝ),
      ‖rotatedFiniteOffCell Y u M μ i j g‖ ≤ C*Y^(1+u)/(log Y)^70
def rotatedOffSeries (P U V : Finset ℕ) (μ : ℝ) (f : ℕ → ℂ) : ℂ :=
  bfiCellSum P U V (fun r x y p n => rotatedOffWeight f r x y p n *
    ∑' h : ℤ, crtNonzeroFrequency μ (r*x) (r*y) p n h)
theorem rotated_cell_real_identity {Y u : ℝ} (hY : 0<Y) (P : Finset ℕ)
    (g : ℕ → ℂ) (i j : ℕ) (μ : ℝ) :
    let R := ⌊Y^(u-1/1000)⌋₊
    let S := ⌊Y^(542/1000-u)⌋₊
    let D := boxModuli (Y^(541/1000:ℝ))
    let U := bfiOddCell S j
    let V := bfiOddCell R i
    2*(commonWeightedPairSum P D R S g (rotatedCellKeep R i j) (nonzeroPairContribution μ)).re =
      2*(diagonalSignedNonzero P D R S g (rotatedCellKeep R i j) μ).re +
      (rotatedOffSeries P U V μ g).re + (rotatedOffSeries P U V μ (fun n => star (g n))).re := by
  dsimp only
  let R := ⌊Y^(u-1/1000)⌋₊
  let S := ⌊Y^(542/1000-u)⌋₊
  let D := boxModuli (Y^(541/1000:ℝ))
  let U := bfiOddCell S j
  let V := bfiOddCell R i
  let Z : BoxKernel := fun r x y p n => ∑' h : ℤ, crtNonzeroFrequency μ (r*x) (r*y) p n h
  let F := fun d e p n => if p ≠ n then nonzeroPairContribution μ d e p n else 0
  let E := fun d e p n => if p = n then nonzeroPairContribution μ d e p n else 0
  have hsplit : commonWeightedPairSum P D R S g (rotatedCellKeep R i j) (nonzeroPairContribution μ) =
      diagonalSignedNonzero P D R S g (rotatedCellKeep R i j) μ +
        commonWeightedPairSum P D R S g (rotatedCellKeep R i j) F := by
    change _ = commonWeightedPairSum P D R S g _ E + _
    rw [← commonWeightedPairSum_add]
    apply congrArg (commonWeightedPairSum P D R S g _)
    funext d e p n
    by_cases h : p=n <;> simp [E,F,h]
  have hbox : commonWeightedPairSum P D R S g (rotatedCellKeep R i j) F =
      bfiCellSum P U V (fun r x y p n => rotatedOffWeight g r x y p n*((Z r x y p n).re:ℂ)) := by
    rw [rotated_cell_eq_odd_box hY P g i j F]
    apply congrArg (bfiCellSum P U V)
    funext r x y p n
    by_cases h : p=n <;> simp [rotatedOffWeight,Z,F,nonzeroPairContribution,h]
  have hstar (r x y p n : ℕ) : star (rotatedOffWeight g r x y p n) =
      rotatedOffWeight (fun m => star (g m)) r x y p n := by
    by_cases h : p=n <;> simp [rotatedOffWeight,h,mul_comm,mul_left_comm,mul_assoc]
  have hproj := bfiCell_real_projection P U V (rotatedOffWeight g) Z
  simp only [hstar] at hproj
  change 2*(commonWeightedPairSum P D R S g _ _).re = _
  rw [hsplit,Complex.add_re,hbox,mul_add,hproj]
  exact (add_assoc _ _ _).symm
private theorem odd_card (B j : ℕ) : (bfiOddCell B j).card ≤ B := by
  have h := card_le_card (filter_subset (fun n : ℕ => n.Coprime 2 ∧ Nat.log2 n=j) (Icc 1 B))
  simpa [bfiOddCell,Nat.card_Icc] using h
theorem rotated_off_truncation_log :
    ∀ᶠ Y : ℝ in atTop, ∀ u : ℝ, 39/100≤u → u≤455/1000 →
    ∀ M μ : ℝ, 0<M → M≤μ → ∀ i j : ℕ, ∀ f : ℕ → ℂ,
    let S := ⌊Y^(542/1000-u)⌋₊
    let R := ⌊Y^(u-1/1000)⌋₊
    let U := bfiOddCell S j
    let V := bfiOddCell R i
    (∀ x∈U, ‖f x‖≤1) →
      ‖rotatedOffSeries (boxPrimes (Y^u)) U V μ f - rotatedFiniteOffCell Y u M μ i j f‖ ≤
        Y^(1+u)/(log Y)^70 := by
  obtain ⟨K,hK,hcut⟩ := bfiCell_truncation_power (δ:=1/100000) (by norm_num) 0
  have hpay := power_gap_polynomial_log_saving (ε:=1) (by norm_num) hK 0 70
  filter_upwards [hpay,eventually_ge_atTop (1:ℝ)] with Y hy hY
  intro u hu hU M μ hM hμ i j f
  dsimp only
  intro hf
  let S := ⌊Y^(542/1000-u)⌋₊
  let R := ⌊Y^(u-1/1000)⌋₊
  let U := bfiOddCell S j
  let V := bfiOddCell R i
  let P := boxPrimes (Y^u)
  have hY0 := zero_lt_one.trans_le hY
  have upper (e : ℝ) (he : e≤1) : Y^e≤Y :=
    (rpow_le_rpow_of_exponent_le hY he).trans_eq (rpow_one _)
  have floor_upper (e : ℝ) (he : e≤1) : (⌊Y^e⌋₊:ℝ)≤Y :=
    (Nat.floor_le (rpow_nonneg hY0.le _)).trans (upper _ he)
  have hS : (S:ℝ)≤Y := floor_upper _ (by linarith)
  have hR : (R:ℝ)≤Y := floor_upper _ (by linarith)
  have hUcard : (U.card:ℝ)≤2*Y := by
    have h : (U.card:ℝ)≤S := by exact_mod_cast odd_card S j
    linarith
  have hVcard : (V.card:ℝ)≤2*Y := by
    have h : (V.card:ℝ)≤R := by exact_mod_cast odd_card R i
    linarith
  have hPcard : (P.card:ℝ)≤2*Y :=
    (boxPrimes_card_le_twice (rpow_nonneg hY0.le u)).trans (by linarith [upper u (by linarith)])
  have hbounded (r : ℕ) (hr : r∈V) (x : ℕ) (hx : x∈U) (y : ℕ) (hy : y∈U)
      (p n : ℕ) : ‖rotatedOffWeight f r x y p n‖≤2*Y := by
    have hr' : (r:ℝ)≤R := by exact_mod_cast (bfiOddCell_spec hr).2.1
    by_cases h : p=n
    · simp only [rotatedOffWeight,h,ne_self_iff_false,if_false,norm_zero]
      positivity
    · simp only [rotatedOffWeight,if_pos h,norm_mul,norm_star,Complex.norm_natCast]
      calc
        _ ≤ (r:ℝ)*(1*1) := by gcongr <;> apply hf <;> assumption
        _ ≤ _ := by linarith
  have hc := hcut Y hY M μ (2*(2:ℝ)^j) ((2:ℝ)^i) hM hμ (by positivity)
    P U V hPcard hUcard hVcard (fun x hx => ⟨(bfiOddCell_spec hx).1,by
      exact_mod_cast (bfiOddCell_spec hx).2.2.2.1.le⟩) (fun r hr => ⟨(bfiOddCell_spec hr).1,by
      exact_mod_cast (bfiOddCell_spec hr).2.2.2.1.le⟩) (rotatedOffWeight f)
    (fun r hr x hx y hy p _ n _ => hbounded r hr x hx y hy p n)
  have hKy : K≤K*Y^u := le_mul_of_one_le_right hK (one_le_rpow hY (by linarith))
  have hb := hy u
  rw [show 1+u-1=u by ring,pow_zero,mul_one] at hb
  exact hc.trans (by simpa using hKy.trans hb)
end TwinH2.Linnik
end
end
section
noncomputable section
open Finset Real Filter
open scoped BigOperators Classical
namespace TwinH2.BFISection8
theorem gcd_prices_log_saving {B : ℝ} (hB : 0 ≤ B) (j : ℕ) :
    ∀ᶠ Y : ℝ in atTop, ∀ u : ℝ, ∀ T : ℕ, (T:ℝ) ≤ 2*Y → ∀ Z : ℕ → ℂ,
      (∀ t ∈ Icc 1 T, ‖Z t‖ ≤ B*Y^(1+u)/((t:ℝ)*Y^(133/100000:ℝ))) →
      ‖∑ t ∈ Icc 1 T, Z t‖ ≤ Y^(1+u)/(log Y)^j := by
  let η := (133/100000:ℝ)
  obtain hp := TwinH2.Linnik.power_gap_polynomial_log_saving (ε:=η) (K:=3*B)
    (by norm_num [η]) (by positivity) 1 j
  filter_upwards [hp,eventually_ge_atTop (exp 1),eventually_ge_atTop (2:ℝ)]
    with Y hpay hY hY2
  have hpos : 0<Y := by linarith
  have hL : 1≤log Y := by simpa only [log_exp] using log_le_log (exp_pos 1) hY
  intro u T hT Z hZ
  by_cases h0 : T=0
  · simp [h0]
    positivity
  have ht : 0<(T:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
  have hl := log_le_log ht hT
  rw [log_mul (by norm_num) hpos.ne'] at hl
  have hl2 := log_le_log (by norm_num : (0:ℝ)<2) hY2
  have hr : (∑ t ∈ Icc 1 T,1/(t:ℝ)) ≤ 3*log Y := by
    have h : (∑ t ∈ Icc 1 T,1/(t:ℝ)) ≤ 1+log T := by
      simpa only [one_div] using harmonic_prefix T
    linarith only [h,hl,hl2,hL]
  apply (norm_sum_le _ _).trans
  apply (sum_le_sum hZ).trans
  calc
    _ = (B*Y^(1+u)/Y^η)*(∑ t ∈ Icc 1 T,1/(t:ℝ)) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro t _
      dsimp only [η]
      ring
    _ ≤ (B*Y^(1+u)/Y^η)*(3*log Y) := mul_le_mul_of_nonneg_left hr (by positivity)
    _ = (3*B)*Y^(1+u-η)*(log Y)^1 := by rw [rpow_sub hpos]; ring
    _ ≤ _ := hpay u
end TwinH2.BFISection8
end
end
section
noncomputable section
open Finset Real Filter
open scoped BigOperators Classical
open TwinH2.Dispersion TwinH2.BFISection8
namespace TwinH2.Linnik
private theorem sum_four_signs (T : ℕ) (Z : Bool → Bool → ℕ → ℂ) (L : ℝ)
    (h : ∀ e v, ‖∑ t ∈ Icc 1 T, Z e v t‖≤L) :
    ‖∑ t ∈ Icc 1 T, ∑ e : Bool, ∑ v : Bool, Z e v t‖ ≤ 4*L := by
  let A (e v : Bool) := ∑ t ∈ Icc 1 T, Z e v t
  simp only [Fintype.sum_bool,sum_add_distrib]
  change ‖(A true true+A false true)+(A true false+A false false)‖ ≤ _
  calc
    _ ≤ (‖A true true‖+‖A false true‖)+(‖A true false‖+‖A false false‖) :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) (norm_add_le _ _))
    _ ≤ (L+L)+(L+L) := add_le_add (add_le_add (h true true) (h false true))
      (add_le_add (h true false) (h false false))
    _ = _ := by ring
theorem rotated_finite_off_diagonal : RotatedFiniteOffDiagonal := by
  choose B hB hprice using physical_signed_rows_price
  have hprices := Filter.eventually_all.mpr (fun e : Bool => Filter.eventually_all.mpr (hprice e))
  have hpays := Filter.eventually_all.mpr (fun e : Bool => Filter.eventually_all.mpr
    (fun v : Bool => gcd_prices_log_saving (hB e v).le 70))
  refine ⟨4,by norm_num,?_⟩
  filter_upwards [hprices,hpays,eventually_ge_atTop (2:ℝ),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/2)).eventually_ge_atTop 4] with Y hp hpay hY hlarge
  intro a b c hang
  dsimp only
  intro i _ j _ f hf μ hμ
  let u := min b c
  let M := Y^(1-u)
  let S := ⌊Y^(542/1000-u)⌋₊
  let Rmax := ⌊Y^(u-1/1000)⌋₊
  let U := bfiOddCell S j
  let V := bfiOddCell Rmax i
  let P := boxPrimes (Y^u)
  let D := boxModuli (Y^(541/1000:ℝ))
  let Q := 2*(2:ℝ)^j
  let R := (2:ℝ)^i
  let T := 2*(2:ℕ)^j
  let H := bfiFrequencyHeight (Y^(1/100000:ℝ)) M Q R
  have hY₁ : 1≤Y := by linarith
  have hY₀ := zero_lt_one.trans_le hY₁
  obtain ⟨hu,hU',_,hsum⟩ := fg_min_long_data hang
  change 39/100≤u at hu
  change u≤455/1000 at hU'
  have hscale : a+max b c=1-u := by dsimp only [u]; linarith
  rw [hscale] at hμ ⊢
  have hM : 4≤M := hlarge.trans (rpow_le_rpow_of_exponent_le hY₁ (by linarith))
  have hμ' : M≤μ ∧ μ≤2*M := by
    change μ∈({M,2*M}:Finset ℝ) at hμ
    simp only [mem_insert,mem_singleton] at hμ
    rcases hμ with rfl|rfl <;> constructor <;> linarith
  have hTQ : (T:ℝ)=Q := by simp [T,Q]
  have hQ₁ : 1≤Q := by
    have h := one_le_pow₀ (show (1:ℝ)≤2 by norm_num) (n:=j)
    dsimp only [Q]; linarith
  have hR₁ : 1≤R := one_le_pow₀ (by norm_num) (n:=i)
  have small (x : ℕ) (hx : x∈U) :
      x∈Icc 1 S ∧ Q/2≤(x:ℝ) ∧ (x:ℝ)≤Q := by
    obtain ⟨hpos,hle,hl,hh,_⟩ := bfiOddCell_spec hx
    refine ⟨mem_Icc.mpr ⟨hpos,hle⟩,?_,?_⟩
    · have hv : (2:ℝ)^j≤x := by exact_mod_cast hl
      dsimp only [Q]; linarith
    · dsimp only [Q]
      exact_mod_cast hh.le
  have large (r : ℕ) (hr : r∈V) :
      r∈Icc 1 Rmax ∧ R≤(r:ℝ) ∧ (r:ℝ)≤2*R := by
    obtain ⟨hpos,hle,hl,hh,_⟩ := bfiOddCell_spec hr
    dsimp only [R]
    exact ⟨mem_Icc.mpr ⟨hpos,hle⟩,by exact_mod_cast hl,by exact_mod_cast hh.le⟩
  have target_nonneg : 0≤4*Y^(1+u)/(log Y)^70 := by positivity
  change ‖bfiCellSum P U V (fun r x y p d => rotatedOffWeight f r x y p d *
    crtNonzeroTruncation μ (r*x) (r*y) p d (H (x.gcd y)))‖≤_
  obtain hu0 | ⟨x,hx⟩ := U.eq_empty_or_nonempty
  · simpa only [hu0,bfiCellSum,sum_empty,sum_const_zero,norm_zero] using target_nonneg
  obtain hv0 | ⟨z,hz⟩ := V.eq_empty_or_nonempty
  · simpa only [hv0,bfiCellSum,sum_empty,norm_zero] using target_nonneg
  have hxS : (x:ℝ)≤Y^(542/1000-u) :=
    (by exact_mod_cast (mem_Icc.mp (small x hx).1).2 : (x:ℝ)≤S).trans (Nat.floor_le (by positivity))
  have hzR : (z:ℝ)≤Y^(u-1/1000) :=
    (by exact_mod_cast (mem_Icc.mp (large z hz).1).2 : (z:ℝ)≤Rmax).trans (Nat.floor_le (by positivity))
  have hQ : Q≤2*Y^(542/1000-u) := by linarith only [(small x hx).2.1,hxS]
  have hR : R≤2*Y^(u-1/1000) := by linarith only [(large z hz).2.1,hzR,rpow_pos_of_pos hY₀ (u-1/1000)]
  have hT : (T:ℝ)≤2*Y := by
    rw [hTQ]
    apply hQ.trans
    have h := (rpow_le_rpow_of_exponent_le hY₁ (show 542/1000-u≤1 by linarith)).trans_eq (rpow_one Y)
    linarith
  have carrier : U⊆Icc 1 T := by
    intro v hv
    exact mem_Icc.mpr ⟨(bfiOddCell_spec hv).1,((bfiOddCell_spec hv).2.2.2.1).le⟩
  have hD (r : ℕ) (hr : r∈V) (s : ℕ) (hs : s∈U) : r*s∈D :=
    (rotated_full_product_mem hY₀ (large r hr).1 (small s hs).1).mpr
      ⟨(bfiOddCell_spec hr).2.2.2.2,(bfiOddCell_spec hs).2.2.2.2⟩
  let Z (e v : Bool) (t : ℕ) := ∑ row ∈ physicalShiftRows e t V (reducedGcdAxis t U) P,
    ((row.r:ℂ)*star (f (t*row.s))) *
      bfiSignedPhysicalRow D (reducedGcdAxis t U) t (H t) μ f v row
  have hbound (e v : Bool) : ‖∑ t ∈ Icc 1 T, Z e v t‖≤Y^(1+u)/(log Y)^70 := by
    apply hpay e v u T hT
    intro t ht
    obtain ⟨ht₀,ht'⟩ := mem_Icc.mp ht
    have htQ : (t:ℝ)≤Q := (by exact_mod_cast ht' : (t:ℝ)≤T).trans_eq hTQ
    exact hp e v a b c hang Q R μ hQ₁ hQ hR₁ hR hM hμ'.1 hμ'.2 t ht₀ htQ
      (reducedGcdAxis t U) V (fun k hk => small _ ((mem_reducedGcdAxis ht₀ U).mp hk)) large
      (physicalShiftRows e t V (reducedGcdAxis t U) P)
      (fun y hy => physical_shift_rows_spec e t ht₀ V _ P (fun r hr => (bfiOddCell_spec hr).1) hy)
      f (fun k hk => hf _ ((mem_reducedGcdAxis ht₀ U).mp hk))
  have hid := bfiCellSum_truncation_all_gcd_physical_rows P U V D T carrier hD H μ f
  change bfiCellSum P U V _ = ∑ t ∈ Icc 1 T, ∑ e : Bool, ∑ v : Bool, Z e v t at hid
  calc
    _ = ‖∑ t ∈ Icc 1 T, ∑ e : Bool, ∑ v : Bool, Z e v t‖ := congrArg norm hid
    _ ≤ 4*(Y^(1+u)/(log Y)^70) := sum_four_signs T Z _ hbound
    _ = _ := by dsimp only [u]; ring
end TwinH2.Linnik
end
end

noncomputable section
open Finset Filter Real
open scoped BigOperators Classical Topology
open TwinH2.CommonModulusLS TwinH2.Dispersion
namespace TwinH2
def OrderOneAt (Q : ℝ) (weight : ArithmeticFunction ℂ) : Prop :=
  (∀ n : ℕ, Q < n → weight n = 0) ∧ (∀ n : ℕ, ‖weight n‖ ≤ 1)
end TwinH2
end

noncomputable section
open Finset Filter Real
open scoped BigOperators Classical Topology
open TwinH2.CommonModulusLS TwinH2.Dispersion
namespace TwinH2.Linnik
def dyadicCellPairNonzero (P D : Finset ℕ) (R S i j : ℕ) (g : ℕ → ℂ) (M : ℝ) : ℝ :=
  (commonWeightedPairSum P D R S g (rotatedCellKeep R i j) (nonzeroPairContribution M)).re+
  (commonWeightedPairSum P D R S g (rotatedCellKeep R i j) (nonzeroPairContribution (2*M))).re
end TwinH2.Linnik
end

noncomputable section
open Finset Filter Real
open scoped BigOperators Classical Topology
open TwinH2.CommonModulusLS TwinH2.Dispersion
namespace TwinH2.Linnik
def RotatedCellSigned70 : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ Y : ℝ in atTop, ∀ a b c : ℝ, h2BoxAngles a b c →
    let u := min b c
    let R := ⌊Y^(u-1/1000)⌋₊
    let S := ⌊Y^(542/1000-u)⌋₊
    ∀ g : ArithmeticFunction ℂ, OrderOneAt (Y^(542/1000-u)) g →
    ∀ i ∈ range (Nat.log2 R+1), ∀ j ∈ range (Nat.log2 S+1),
      dyadicCellPairNonzero (boxPrimes (Y^u)) (boxModuli (Y^(541/1000 : ℝ))) R S i j g
        (Y^(a+max b c)) ≤ C*Y^(1+u)/(log Y)^70
end TwinH2.Linnik
end

noncomputable section
open Finset Real Filter MeasureTheory
open scoped BigOperators Classical FourierTransform Topology
open TwinH2.Dispersion TwinH2.CommonModulusLS
namespace TwinH2.Linnik
private theorem signed_cells_of_finite (h : RotatedFiniteOffDiagonal) :
    RotatedCellSigned70 := by
  obtain ⟨C,hC,hfin⟩ := h
  obtain ⟨K,hK,hdiag⟩ := rotated_large_gcd_powers
  have hpay := power_gap_polynomial_log_saving (ε:=3/4000) (by norm_num) hK 0 70
  refine ⟨2*(C+2),by positivity,?_⟩
  filter_upwards [hfin,hdiag,hpay,rotated_off_truncation_log,eventually_ge_atTop (2:ℝ)] with
    Y hfinite hdY hpY htY hY
  intro a b c hang
  dsimp only
  intro g hg i hi j hj
  let u := min b c
  let R := ⌊Y^(u-1/1000)⌋₊
  let S := ⌊Y^(542/1000-u)⌋₊
  let P := boxPrimes (Y^u)
  let D := boxModuli (Y^(541/1000:ℝ))
  let U := bfiOddCell S j
  let V := bfiOddCell R i
  let M := Y^(a+max b c)
  let budget := Y^(1+u)/(log Y)^70
  have hY1 : 1≤Y := by linarith
  have hY0 := zero_lt_one.trans_le hY1
  obtain ⟨hu,hU,_,hsum⟩ := fg_min_long_data hang
  change 39/100≤u at hu
  change u≤455/1000 at hU
  have hscale : a+max b c=1-u := by dsimp only [u]; linarith
  have hM : 0<M := rpow_pos_of_pos hY0 _
  have hR : 1≤R := by
    apply Nat.le_floor
    rw [Nat.cast_one]
    exact one_le_rpow hY1 (by linarith)
  have hS : 1≤S := by
    apply Nat.le_floor
    rw [Nat.cast_one]
    exact one_le_rpow hY1 (by linarith)
  have hR' : (R:ℝ)≤2*Y^(u-1/1000) :=
    (Nat.floor_le (rpow_nonneg hY0.le _)).trans (by linarith [rpow_pos_of_pos hY0 (u-1/1000)])
  have hS' : (S:ℝ)≤Y := (Nat.floor_le (rpow_nonneg hY0.le _)).trans
    ((rpow_le_rpow_of_exponent_le hY1 (show 542/1000-u≤1 by linarith)).trans_eq (rpow_one Y))
  have hD (d : ℕ) (hd : d∈D) : 0<d ∧ d.Coprime 2 :=
    ⟨(mem_Icc.mp (mem_filter.mp hd).1).1,(mem_filter.mp hd).2⟩
  have single (μ : ℝ) (hμ : μ∈({M,2*M}:Finset ℝ)) :
      (commonWeightedPairSum P D R S g (rotatedCellKeep R i j) (nonzeroPairContribution μ)).re ≤
        (C+2)*budget := by
    have hμ' : M≤μ ∧ μ≤2*M := by
      simp only [mem_insert,mem_singleton] at hμ
      rcases hμ with rfl|rfl <;> constructor <;> linarith
    have hμmax : μ≤8*Y^(1-u) := by
      have hMscale : M=Y^(1-u) := by unfold M; rw [hscale]
      rw [← hMscale]; linarith only [hμ'.2,hM]
    have hd := (hdY u μ hu hU (hM.trans_le hμ'.1) hμmax R S hR hS hR' hS' D hD g
      (fun n _ => hg.2 n) (rotatedCellKeep R i j)).1
    have hdiagRe : (diagonalSignedNonzero P D R S g (rotatedCellKeep R i j) μ).re ≤ budget :=
      (Complex.re_le_norm _).trans (hd.trans (by simpa only [pow_zero,mul_one] using hpY u))
    have full (f : ℕ → ℂ) (hf : ∀ x∈U, ‖f x‖≤1) :
        (rotatedOffSeries P U V μ f).re ≤ (C+1)*budget := by
      let E := rotatedOffSeries P U V μ f
      let F := rotatedFiniteOffCell Y u M μ i j f
      have htail : ‖E-F‖≤budget := htY u hu hU M μ hM hμ'.1 i j f hf
      have hlocal := hfinite a b c hang i hi j hj f hf μ hμ
      have hF : ‖F‖≤C*budget := hlocal.trans_eq (by dsimp [budget,u]; ring)
      have htriangle : ‖E‖≤‖E-F‖+‖F‖ := by
        calc
          _ = ‖(E-F)+F‖ := by rw [sub_add_cancel]
          _ ≤ _ := norm_add_le _ _
      exact (Complex.re_le_norm _).trans ((htriangle.trans (add_le_add htail hF)).trans_eq (by ring))
    have hone := full g (fun n _ => hg.2 n)
    have hconj := full (fun n => star (g n)) (fun n _ => by simpa only [norm_star] using hg.2 n)
    have hid := rotated_cell_real_identity (u:=u) hY0 P g i j μ
    change 2*(commonWeightedPairSum P D R S g (rotatedCellKeep R i j) (nonzeroPairContribution μ)).re =
      2*(diagonalSignedNonzero P D R S g (rotatedCellKeep R i j) μ).re +
      (rotatedOffSeries P U V μ g).re + (rotatedOffSeries P U V μ (fun n => star (g n))).re at hid
    linarith only [hid,hdiagRe,hone,hconj]
  change dyadicCellPairNonzero P D R S i j g M ≤ _
  unfold dyadicCellPairNonzero
  exact (add_le_add (single M (by simp)) (single (2*M) (by simp))).trans_eq
    (by dsimp only [budget,u]; ring)





open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

private noncomputable def filedNonzero (M : ℝ) (q r p n : ℕ) : ℝ :=
  let B : ContDiffBump (3/2:ℝ) := ⟨1/2,1,by norm_num,by norm_num⟩
  let U (q r p n : ℕ) (b : ℤ) := Int.ModEq q (b*p) 2 ∧ Int.ModEq r (b*n) 2
  let T (M : ℝ) (q r p n : ℕ) :=
    if p.Coprime q ∧ n.Coprime r ∧ Nat.ModEq (q.gcd r) p n then
      if h : ∃ b, U q r p n b ∧ ∀ m, U q r p n m ↔ Int.ModEq (q.lcm r) m b then
        let d : ℝ := q.lcm r
        let x : ℝ := (Classical.choose h : ℤ)
        (∑' k : ℤ, if k=0 then 0 else (M/d) • (𝓕 (fun t : ℝ => (B t:ℂ))) (M/d*k) *
          fourier k ((x/d : ℝ) : UnitAddCircle)).re
      else 0
    else 0
  T M q r p n

private theorem filedNonzero_eq (M : ℝ) (q r p n : ℕ) :
    filedNonzero M q r p n = nonzeroPairContribution M q r p n := by
  unfold filedNonzero nonzeroPairContribution
  dsimp only
  by_cases hc : p.Coprime q ∧ n.Coprime r ∧ Nat.ModEq (q.gcd r) p n
  · have hcrt : crtCompatible q r p n := hc
    rw [if_pos hc]
    have hex := exists_product_crt_residue hc.1 hc.2.1 hc.2.2 (2:ℤ)
    split
    · rename_i hLeft
      have sameChoice {P Q : ℤ → Prop} (hP : ∃ b, P b) (hQ : ∃ b, Q b)
          (hPQ : ∀ b, P b ↔ Q b) : Classical.choose hP = Classical.choose hQ := by
        have hEqual : P = Q := funext (fun b => propext (hPQ b))
        subst Q
        rfl
      have hChoice := sameChoice hLeft hex (fun _ => and_assoc)
      have hCutoff : (dyadicCutoffSchwartz : ℝ → ℂ) = (fun t => (dyadicCutoff t : ℂ)) :=
        funext dyadicCutoffSchwartz_apply
      simp only [crtNonzeroFrequency, if_pos hcrt, dyadicCutoffPoissonRemainder,
        SchwartzMap.fourier_coe, productCRTResidue, dif_pos hcrt, hChoice, hCutoff] <;> rfl
    · rename_i hNone
      obtain ⟨b,hq,hr,hb⟩ := hex
      exact (hNone ⟨b,⟨hq,hr⟩,hb⟩).elim
  · have hcrt : ¬crtCompatible q r p n := hc
    rw [if_neg hc]
    simp only [hcrt, if_false, crtNonzeroFrequency, tsum_zero, Complex.zero_re]

private noncomputable def filedPair (Y u M : ℝ) (g : ArithmeticFunction ℂ) (keep : ℕ → ℕ → ℕ → Prop) : ℝ :=
  let P (x : ℝ) := (Icc 1 ⌊2*x⌋₊).filter (fun p : ℕ => x<(p:ℝ) ∧ p.Prime)
  let R (Y u : ℝ) := Icc 1 ⌊Y^(u-1/1000)⌋₊
  let S (Y u : ℝ) := Icc 1 ⌊Y^(542/1000-u)⌋₊
  let D (Y : ℝ) := (Icc 1 ⌊Y^(541/1000:ℝ)⌋₊).filter (fun d : ℕ => d.Coprime 2)
  (∑ q ∈ R Y u, ∑ r ∈ S Y u, ∑ s ∈ S Y u,
    if q*r∈D Y ∧ q*s∈D Y ∧ keep q r s then (q:ℂ)*(g r*star (g s))*
      ((∑ p ∈ P (Y^u), ∑ n ∈ P (Y^u), filedNonzero M (q*r) (q*s) p n):ℂ)
    else 0).re

private theorem filedPair_eq (Y u M : ℝ) (g : ArithmeticFunction ℂ) (keep : ℕ → ℕ → ℕ → Prop) :
    filedPair Y u M g keep =
      (commonWeightedPairSum (boxPrimes (Y^u)) (boxModuli (Y^(541/1000:ℝ)))
        ⌊Y^(u-1/1000)⌋₊ ⌊Y^(542/1000-u)⌋₊ g
        keep (nonzeroPairContribution M)).re := by
  unfold filedPair commonWeightedPairSum boxPrimes boxModuli
  simp only [filedNonzero_eq]

theorem boxEstimate : OMA.R_TwinPrimes_twin_primes_R2_H2_R2_H1_R1_H1_R1_H1_R1.H4 := by
  obtain ⟨C,hC,h⟩ := signed_cells_of_finite rotated_finite_off_diagonal
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with Y hY
  intro u hu hU
  dsimp only
  intro g hs hn i hi j hj
  have hlong : u≤91/100-u := by linarith
  have hang : h2BoxAngles (9/100) u (91/100-u) :=
    ⟨le_rfl,by norm_num,hu,by linarith,by ring⟩
  have hw : OrderOneAt (Y^(542/1000-min u (91/100-u))) g := by
    rw [min_eq_left hlong]
    exact ⟨hs,hn⟩
  have hc := hY (9/100) u (91/100-u) hang g hw
  simp only [min_eq_left hlong,max_eq_right hlong,
    show (9/100:ℝ)+(91/100-u)=1-u by ring] at hc
  let keep := rotatedCellKeep ⌊Y^(u-1/1000)⌋₊ i j
  change filedPair Y u (Y^(1-u)) g keep + filedPair Y u (2*Y^(1-u)) g keep - _ ≤ 0
  rw [filedPair_eq,filedPair_eq]
  exact sub_nonpos.mpr (hc i hi j hj)

end TwinH2.Linnik
end

theorem OMA.solution : OMA.R_TwinPrimes_twin_primes_R2_H2_R2_H1_R1_H1_R1_H1_R1.H4 := TwinH2.Linnik.boxEstimate

/-
                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "[]"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright [yyyy] [name of copyright owner]

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.

-/
