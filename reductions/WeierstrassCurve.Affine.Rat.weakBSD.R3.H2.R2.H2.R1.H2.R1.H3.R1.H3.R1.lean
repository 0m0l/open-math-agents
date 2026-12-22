import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2_H2_R1_H2_R1_H3_R1
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
Reduction `...H3.R1.H3.R1` of the odd elliptic-unit obstruction.

The obstruction is split into three substantive statements:
* `H1`: the Gaussian-lattice trace `U` vanishes for `n = 5 (mod 8)`;
* `H2`: the Gaussian-lattice trace `U` vanishes for `n = 7 (mod 8)`;
* `H3`: an infinite-order rational point forces `U = 0` for `n = 1, 3 (mod 8)`
  (the odd Coates--Wiles obstruction).

The nonvanishing of `a^2 - a` and of the real period is proved inside this file,
so the `U = 0` case of the target is discharged unconditionally.
-/

-- Credit: @MBimrose

open Finset Filter Topology Set MeasureTheory WeierstrassCurve WeierstrassCurve.Affine
open scoped ComplexConjugate Classical

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2_H2_R1_H2_R1_H3_R1_H3_R1

private lemma rad_pos (n : ℕ) (hn : 0 < n) {x : ℝ} (hx : (n : ℝ) < x) :
    0 < x ^ 3 - (n : ℝ) ^ 2 * x := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hx0 : 0 < x := lt_trans hn0 hx
  have hxn : 0 < x - (n : ℝ) := sub_pos.mpr hx
  have hxpn : 0 < x + (n : ℝ) := by linarith
  have hfac : x ^ 3 - (n : ℝ) ^ 2 * x = x * (x - (n : ℝ)) * (x + (n : ℝ)) := by
    ring
  rw [hfac]
  exact mul_pos (mul_pos hx0 hxn) hxpn

private lemma continuousOn_inv_sqrt (n : ℕ) (hn : 0 < n) :
    ContinuousOn (fun x : ℝ => (Real.sqrt (x ^ 3 - (n : ℝ) ^ 2 * x))⁻¹)
      (Ioi (n : ℝ)) := by
  have hpoly : Continuous fun x : ℝ => x ^ 3 - (n : ℝ) ^ 2 * x := by fun_prop
  have hsqrt : Continuous fun x : ℝ => Real.sqrt (x ^ 3 - (n : ℝ) ^ 2 * x) :=
    Real.continuous_sqrt.comp hpoly
  have hcont : ContinuousOn (fun x : ℝ => Real.sqrt (x ^ 3 - (n : ℝ) ^ 2 * x))
      (Ioi (n : ℝ)) := hsqrt.continuousOn
  exact hcont.inv₀ (fun x hx => (Real.sqrt_pos.mpr (rad_pos n hn hx)).ne')

private lemma integrable_near (n : ℕ) (hn : 0 < n) :
    IntegrableOn (fun x : ℝ => (Real.sqrt (x ^ 3 - (n : ℝ) ^ 2 * x))⁻¹)
      (Ioc (n : ℝ) (2 * (n : ℝ))) volume := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hbase : IntervalIntegrable (fun t : ℝ => t ^ (-(1 / 2 : ℝ))) volume 0 (n : ℝ) :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have hshift :
      IntervalIntegrable (fun x : ℝ => (x - (n : ℝ)) ^ (-(1 / 2 : ℝ))) volume
        (0 + (n : ℝ)) ((n : ℝ) + (n : ℝ)) :=
    hbase.comp_sub_right (n : ℝ)
  have hIoc :
      IntegrableOn (fun x : ℝ => (x - (n : ℝ)) ^ (-(1 / 2 : ℝ)))
        (Ioc (n : ℝ) (2 * (n : ℝ))) volume := by
    have hshift' :
        IntervalIntegrable (fun x : ℝ => (x - (n : ℝ)) ^ (-(1 / 2 : ℝ))) volume
          (n : ℝ) (2 * (n : ℝ)) := by
      simpa [zero_add, two_mul] using hshift
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mp hshift'
  have hbound_int :
      IntegrableOn (fun x : ℝ => (n : ℝ)⁻¹ * (x - (n : ℝ)) ^ (-(1 / 2 : ℝ)))
        (Ioc (n : ℝ) (2 * (n : ℝ))) volume :=
    hIoc.const_mul (n : ℝ)⁻¹
  refine hbound_int.mono' ?_ ?_
  · have hsubset : Ioc (n : ℝ) (2 * (n : ℝ)) ⊆ Ioi (n : ℝ) := fun x hx => hx.1
    exact ((continuousOn_inv_sqrt n hn).mono hsubset).aestronglyMeasurable measurableSet_Ioc
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    have hx_gt : (n : ℝ) < x := hx.1
    have hx0 : 0 < x := lt_trans hn0 hx_gt
    have hxn_pos : 0 < x - (n : ℝ) := sub_pos.mpr hx_gt
    have hrad_pos : 0 < x ^ 3 - (n : ℝ) ^ 2 * x := rad_pos n hn hx_gt
    have hx_ge_n : (n : ℝ) ≤ x := le_of_lt hx_gt
    have hR_ge : (n : ℝ) ^ 2 * (x - (n : ℝ)) ≤ x ^ 3 - (n : ℝ) ^ 2 * x := by
      have hfac : x ^ 3 - (n : ℝ) ^ 2 * x = x * (x + (n : ℝ)) * (x - (n : ℝ)) := by
        ring
      rw [hfac]
      have h1 : (n : ℝ) * (n : ℝ) ≤ x * (x + (n : ℝ)) := by
        have hn_xplus : (n : ℝ) ≤ x + (n : ℝ) := by linarith
        calc (n : ℝ) * (n : ℝ) ≤ x * (n : ℝ) :=
              mul_le_mul_of_nonneg_right hx_ge_n (le_of_lt hn0)
          _ ≤ x * (x + (n : ℝ)) :=
              mul_le_mul_of_nonneg_left hn_xplus (le_of_lt hx0)
      have h2 : ((n : ℝ) * (n : ℝ)) * (x - (n : ℝ)) ≤
          (x * (x + (n : ℝ))) * (x - (n : ℝ)) :=
        mul_le_mul_of_nonneg_right h1 (le_of_lt hxn_pos)
      simpa [pow_two] using h2
    have hsqrt_ge : (n : ℝ) * Real.sqrt (x - (n : ℝ)) ≤
        Real.sqrt (x ^ 3 - (n : ℝ) ^ 2 * x) := by
      have h := Real.sqrt_le_sqrt hR_ge
      rw [Real.sqrt_mul (sq_nonneg (n : ℝ)), Real.sqrt_sq (le_of_lt hn0)] at h
      exact h
    have hprod_pos : 0 < (n : ℝ) * Real.sqrt (x - (n : ℝ)) :=
      mul_pos hn0 (Real.sqrt_pos.mpr hxn_pos)
    have hsqrt_pos : 0 < Real.sqrt (x ^ 3 - (n : ℝ) ^ 2 * x) :=
      Real.sqrt_pos.mpr hrad_pos
    have hpow : (Real.sqrt (x - (n : ℝ)))⁻¹ = (x - (n : ℝ)) ^ (-(1 / 2 : ℝ)) := by
      rw [Real.sqrt_eq_rpow]
      exact (Real.rpow_neg (le_of_lt hxn_pos) (1 / 2)).symm
    have hinv_le :
        (Real.sqrt (x ^ 3 - (n : ℝ) ^ 2 * x))⁻¹ ≤
          (n : ℝ)⁻¹ * (x - (n : ℝ)) ^ (-(1 / 2 : ℝ)) := by
      have h1 : (Real.sqrt (x ^ 3 - (n : ℝ) ^ 2 * x))⁻¹ ≤
          ((n : ℝ) * Real.sqrt (x - (n : ℝ)))⁻¹ :=
        (inv_le_inv₀ hsqrt_pos hprod_pos).mpr hsqrt_ge
      calc (Real.sqrt (x ^ 3 - (n : ℝ) ^ 2 * x))⁻¹
          ≤ ((n : ℝ) * Real.sqrt (x - (n : ℝ)))⁻¹ := h1
        _ = (n : ℝ)⁻¹ * (Real.sqrt (x - (n : ℝ)))⁻¹ := by rw [mul_inv]
        _ = (n : ℝ)⁻¹ * (x - (n : ℝ)) ^ (-(1 / 2 : ℝ)) := by rw [hpow]
    have hf_pos : 0 < (Real.sqrt (x ^ 3 - (n : ℝ) ^ 2 * x))⁻¹ :=
      inv_pos.mpr hsqrt_pos
    rw [Real.norm_eq_abs, abs_of_pos hf_pos]
    exact hinv_le

private lemma integrable_tail (n : ℕ) (hn : 0 < n) :
    IntegrableOn (fun x : ℝ => (Real.sqrt (x ^ 3 - (n : ℝ) ^ 2 * x))⁻¹)
      (Ioi (2 * (n : ℝ))) volume := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hbase :
      IntegrableOn (fun x : ℝ => x ^ (-(3 / 2 : ℝ))) (Ioi (2 * (n : ℝ))) volume :=
    integrableOn_Ioi_rpow_of_lt (a := -(3 / 2 : ℝ)) (c := 2 * (n : ℝ))
      (by norm_num) (by positivity)
  have hbound_int :
      IntegrableOn (fun x : ℝ => Real.sqrt 2 * x ^ (-(3 / 2 : ℝ)))
        (Ioi (2 * (n : ℝ))) volume :=
    hbase.const_mul (Real.sqrt 2)
  refine hbound_int.mono' ?_ ?_
  · have hsubset : Ioi (2 * (n : ℝ)) ⊆ Ioi (n : ℝ) := by
      intro x hx
      exact lt_trans (by linarith [hn0] : (n : ℝ) < 2 * (n : ℝ)) hx
    exact ((continuousOn_inv_sqrt n hn).mono hsubset).aestronglyMeasurable measurableSet_Ioi
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx_gt : 2 * (n : ℝ) < x := hx
    have hx0 : 0 < x := by linarith
    have hrad_pos : 0 < x ^ 3 - (n : ℝ) ^ 2 * x := rad_pos n hn (by linarith)
    have hsub : x ^ 2 / 2 ≤ x ^ 2 - (n : ℝ) ^ 2 := by
      have hNlt : (n : ℝ) < x / 2 := by linarith
      have hsq : (n : ℝ) ^ 2 ≤ (x / 2) ^ 2 :=
        pow_le_pow_left₀ (le_of_lt hn0) (le_of_lt hNlt) 2
      nlinarith [hsq, sq_nonneg x]
    have hR_ge : x ^ 3 / 2 ≤ x ^ 3 - (n : ℝ) ^ 2 * x := by
      have hmul := mul_le_mul_of_nonneg_left hsub (le_of_lt hx0)
      calc x ^ 3 / 2 = x * (x ^ 2 / 2) := by ring
        _ ≤ x * (x ^ 2 - (n : ℝ) ^ 2) := hmul
        _ = x ^ 3 - (n : ℝ) ^ 2 * x := by ring
    have hsqrt_eq : Real.sqrt (x ^ 3 / 2) = x ^ (3 / 2 : ℝ) / Real.sqrt 2 := by
      have hx3 : 0 ≤ x ^ 3 := pow_nonneg (le_of_lt hx0) 3
      calc Real.sqrt (x ^ 3 / 2) = Real.sqrt (x ^ 3 * (1 / 2)) := by
            rw [show x ^ 3 / 2 = x ^ 3 * (1 / 2) by ring]
        _ = Real.sqrt (x ^ 3) * Real.sqrt (1 / 2) := Real.sqrt_mul hx3 (1 / 2)
        _ = x ^ (3 / 2 : ℝ) * Real.sqrt (1 / 2) := by
            congr 1
            rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast x 3,
              ← Real.rpow_mul (le_of_lt hx0)]
            norm_num
        _ = x ^ (3 / 2 : ℝ) / Real.sqrt 2 := by
            rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.sqrt_inv]
            ring
    have hsqrt_ge : x ^ (3 / 2 : ℝ) / Real.sqrt 2 ≤
        Real.sqrt (x ^ 3 - (n : ℝ) ^ 2 * x) := by
      rw [← hsqrt_eq]
      exact Real.sqrt_le_sqrt hR_ge
    have hsqrt_pos : 0 < Real.sqrt (x ^ 3 - (n : ℝ) ^ 2 * x) :=
      Real.sqrt_pos.mpr hrad_pos
    have hx32_pos : 0 < x ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hx0 _
    have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hrhs_pos : 0 < x ^ (3 / 2 : ℝ) / Real.sqrt 2 :=
      div_pos hx32_pos hsqrt2_pos
    have hinv_le :
        (Real.sqrt (x ^ 3 - (n : ℝ) ^ 2 * x))⁻¹ ≤
          Real.sqrt 2 * x ^ (-(3 / 2 : ℝ)) := by
      have h1 : (Real.sqrt (x ^ 3 - (n : ℝ) ^ 2 * x))⁻¹ ≤
          (x ^ (3 / 2 : ℝ) / Real.sqrt 2)⁻¹ :=
        (inv_le_inv₀ hsqrt_pos hrhs_pos).mpr hsqrt_ge
      have h2 : (x ^ (3 / 2 : ℝ) / Real.sqrt 2)⁻¹ =
          Real.sqrt 2 * x ^ (-(3 / 2 : ℝ)) := by
        rw [inv_div, div_eq_mul_inv, ← Real.rpow_neg (le_of_lt hx0) (3 / 2)]
      calc (Real.sqrt (x ^ 3 - (n : ℝ) ^ 2 * x))⁻¹
          ≤ (x ^ (3 / 2 : ℝ) / Real.sqrt 2)⁻¹ := h1
        _ = Real.sqrt 2 * x ^ (-(3 / 2 : ℝ)) := h2
    have hf_pos : 0 < (Real.sqrt (x ^ 3 - (n : ℝ) ^ 2 * x))⁻¹ :=
      inv_pos.mpr hsqrt_pos
    rw [Real.norm_eq_abs, abs_of_pos hf_pos]
    exact hinv_le

private lemma integrable_inv_sqrt (n : ℕ) (hn : 0 < n) :
    IntegrableOn (fun x : ℝ => (Real.sqrt (x ^ 3 - (n : ℝ) ^ 2 * x))⁻¹)
      (Ioi (n : ℝ)) volume := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hnear := integrable_near n hn
  have htail := integrable_tail n hn
  have hunion : Ioc (n : ℝ) (2 * (n : ℝ)) ∪ Ioi (2 * (n : ℝ)) = Ioi (n : ℝ) := by
    ext x
    constructor
    · rintro (hx | hx)
      · exact hx.1
      · exact lt_trans (by linarith [hn0] : (n : ℝ) < 2 * (n : ℝ)) hx
    · intro hx
      have hx' : (n : ℝ) < x := hx
      rcases le_or_gt x (2 * (n : ℝ)) with hle | hgt
      · exact Or.inl ⟨hx', hle⟩
      · exact Or.inr hgt
  have h : IntegrableOn (fun x : ℝ => (Real.sqrt (x ^ 3 - (n : ℝ) ^ 2 * x))⁻¹)
      (Ioc (n : ℝ) (2 * (n : ℝ)) ∪ Ioi (2 * (n : ℝ))) volume :=
    hnear.union htail
  rwa [hunion] at h

private lemma integral_inv_sqrt_pos (n : ℕ) (hn : 0 < n) :
    0 < ∫ x in Ioi (n : ℝ), (Real.sqrt (x ^ 3 - (n : ℝ) ^ 2 * x))⁻¹ := by
  have hf_int := integrable_inv_sqrt n hn
  have hnonneg : 0 ≤ᵐ[volume.restrict (Ioi (n : ℝ))]
      fun x : ℝ => (Real.sqrt (x ^ 3 - (n : ℝ) ^ 2 * x))⁻¹ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact le_of_lt (inv_pos.mpr (Real.sqrt_pos.mpr (rad_pos n hn hx)))
  have hsupp : Ioi (n : ℝ) ⊆
      Function.support (fun x : ℝ => (Real.sqrt (x ^ 3 - (n : ℝ) ^ 2 * x))⁻¹) := by
    intro x hx
    exact (inv_pos.mpr (Real.sqrt_pos.mpr (rad_pos n hn hx))).ne'
  have hposm : 0 < volume
      (Function.support (fun x : ℝ => (Real.sqrt (x ^ 3 - (n : ℝ) ^ 2 * x))⁻¹) ∩
        Ioi (n : ℝ)) := by
    rw [Set.inter_eq_right.mpr hsupp, Real.volume_Ioi]
    exact ENNReal.zero_lt_top
  exact (setIntegral_pos_iff_support_of_nonneg_ae hnonneg hf_int).2 hposm

/-- The Gaussian-lattice trace vanishes for `n = 5 (mod 8)`. -/
def H1 : Prop :=
  ∀ (n : ℕ) (hn : 0<n),
    letI : NeZero (4*n) := ⟨Nat.ne_of_gt (Nat.mul_pos (by decide) hn)⟩
    let f : ℂ := (4*n:ℕ)
    let a : ℂ := (1+3*(4*n):ℕ)
    let Λ : Submodule ℤ ℂ := Submodule.span ℤ {f,f*Complex.I}
    let ζ (z : ℂ) := ∑' w : Λ, ((z-(w:ℂ))⁻¹+(w:ℂ)⁻¹+z/(w:ℂ)^2)
    let U := ∑ v : ZMod (4*n) × ZMod (4*n),
      let b : GaussianInt := ⟨v.1.val,v.2.val⟩
      let m := b.norm.natAbs
      let χ : ℤ := if (⟨2,2⟩:GaussianInt) ∣ b-1 then
        (if Odd m then jacobiSym n m else 0) else 0
      (χ:ℂ)*(-conj (a*ζ (a*(b:ℂ))-a^2*ζ (b:ℂ)))
    (Odd n ∧ Squarefree n ∧ 1<n) → 2<n → n%8=5 → U = 0

/-- The Gaussian-lattice trace vanishes for `n = 7 (mod 8)`. -/
def H2 : Prop :=
  ∀ (n : ℕ) (hn : 0<n),
    letI : NeZero (4*n) := ⟨Nat.ne_of_gt (Nat.mul_pos (by decide) hn)⟩
    let f : ℂ := (4*n:ℕ)
    let a : ℂ := (1+3*(4*n):ℕ)
    let Λ : Submodule ℤ ℂ := Submodule.span ℤ {f,f*Complex.I}
    let ζ (z : ℂ) := ∑' w : Λ, ((z-(w:ℂ))⁻¹+(w:ℂ)⁻¹+z/(w:ℂ)^2)
    let U := ∑ v : ZMod (4*n) × ZMod (4*n),
      let b : GaussianInt := ⟨v.1.val,v.2.val⟩
      let m := b.norm.natAbs
      let χ : ℤ := if (⟨2,2⟩:GaussianInt) ∣ b-1 then
        (if Odd m then jacobiSym n m else 0) else 0
      (χ:ℂ)*(-conj (a*ζ (a*(b:ℂ))-a^2*ζ (b:ℂ)))
    (Odd n ∧ Squarefree n ∧ 1<n) → 2<n → n%8=7 → U = 0

/-- For `n = 1, 3 (mod 8)`, an infinite-order rational point forces `U = 0`. -/
def H3 : Prop :=
  ∀ (n : ℕ) (hn : 0<n),
    letI : NeZero (4*n) := ⟨Nat.ne_of_gt (Nat.mul_pos (by decide) hn)⟩
    let f : ℂ := (4*n:ℕ)
    let a : ℂ := (1+3*(4*n):ℕ)
    let Λ : Submodule ℤ ℂ := Submodule.span ℤ {f,f*Complex.I}
    let ζ (z : ℂ) := ∑' w : Λ, ((z-(w:ℂ))⁻¹+(w:ℂ)⁻¹+z/(w:ℂ)^2)
    let U := ∑ v : ZMod (4*n) × ZMod (4*n),
      let b : GaussianInt := ⟨v.1.val,v.2.val⟩
      let m := b.norm.natAbs
      let χ : ℤ := if (⟨2,2⟩:GaussianInt) ∣ b-1 then
        (if Odd m then jacobiSym n m else 0) else 0
      (χ:ℂ)*(-conj (a*ζ (a*(b:ℂ))-a^2*ζ (b:ℂ)))
    (Odd n ∧ Squarefree n ∧ 1<n) → 2<n → (n%8=1 ∨ n%8=3) →
      (∃ P : (⟨0,0,0,-(n:ℚ)^2,0⟩ : WeierstrassCurve ℚ).toAffine.Point, ¬IsOfFinAddOrder P) → U = 0

/-- Nonvanishing of the algebraic factor and of the real period. -/
private lemma nonvanishing : ∀ (n : ℕ) (hn : 0<n),
    let f : ℂ := (4*n:ℕ)
    let a : ℂ := (1+3*(4*n):ℕ)
    (Odd n ∧ Squarefree n ∧ 1<n) → 2<n →
      a^2-a ≠ 0 ∧
        (((∫ x in Ioi (n:ℝ), (Real.sqrt (x^3-(n:ℝ)^2*x))⁻¹):ℝ):ℂ) ≠ 0 := by

  intro n hn
  dsimp only
  intro hcond hlarge
  have hnpos : 0 < n := by omega
  constructor
  · have h1 : ((1 + 3 * (4 * n) : ℕ) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (by omega)
    have h2 : ((1 + 3 * (4 * n) : ℕ) : ℂ) - 1 ≠ 0 := by
      have hne : ((1 + 3 * (4 * n) : ℕ) : ℂ) ≠ 1 :=
        Nat.cast_ne_one.mpr (by omega)
      exact sub_ne_zero.mpr hne
    have hfac : ((1 + 3 * (4 * n) : ℕ) : ℂ) ^ 2 -
          ((1 + 3 * (4 * n) : ℕ) : ℂ) =
        ((1 + 3 * (4 * n) : ℕ) : ℂ) *
          (((1 + 3 * (4 * n) : ℕ) : ℂ) - 1) := by ring
    rw [hfac]
    exact mul_ne_zero h1 h2
  · exact Complex.ofReal_ne_zero.mpr
      (ne_of_gt (integral_inv_sqrt_pos n hnpos))

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2_H2_R1_H2_R1_H3_R1.H3 := by
  intro h1 h2 h3 n hn f a Λ ζ U hcond hlarge P hP r heq
  by_cases hU : U = 0
  · obtain ⟨ha, hΩ⟩ := nonvanishing n hn hcond hlarge
    have hprod : (a^2-a) * ((r:ℂ) * (((∫ x in Ioi (n:ℝ), (Real.sqrt (x^3-(n:ℝ)^2*x))⁻¹):ℝ):ℂ)) = 0 := by
      rw [heq, hU]
    have hrz : (r:ℂ) = 0 := by
      rcases mul_eq_zero.mp hprod with h | h
      · exact absurd h ha
      · rcases mul_eq_zero.mp h with hr | hOm
        · exact hr
        · exact absurd hOm hΩ
    exact_mod_cast hrz
  · have hmod : n%8=1 ∨ n%8=3 ∨ n%8=5 ∨ n%8=7 := by
      have h2 := Nat.odd_iff.mp hcond.1
      omega
    rcases hmod with h | h | h | h
    · exact absurd (h3 n hn hcond hlarge (Or.inl h) ⟨P, hP⟩) hU
    · exact absurd (h3 n hn hcond hlarge (Or.inr h) ⟨P, hP⟩) hU
    · exact absurd (h1 n hn hcond hlarge h) hU
    · exact absurd (h2 n hn hcond hlarge h) hU

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2_H2_R1_H2_R1_H3_R1_H3_R1
