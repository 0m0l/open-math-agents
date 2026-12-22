import OMAStatements.S_mo_425917
import Mathlib

/-!
# Reduction of MathOverflow 425917 via odd/even Hadamard zero splitting

This reduction proves:
1. The corner case `α = β = 1`: `betaMeasure 1 1` is explicitly decomposed as the convolution
   of `(1 / 2) • dirac 0 + (1 / 2) • dirac (1 / 2)` and `Uniform(0, 1 / 2)`.
2. Parameter symmetry `α ↔ β`: reflecting via `x ↦ 1 - x` reduces `1 ≤ α, 1 ≤ β` to
   `1 ≤ α ≤ β` with `1 < β`.
3. The Hadamard-product splitting bridge: given the Hadamard factorization (`H1`) of the
   Beta Laplace transform `z ↦ ∫ x, exp (z * x) ∂betaMeasure α β` over its ordered
   upper-half-plane zeros `w : ℕ → ℂ`, together with probability laws realizing the even-indexed
   (`H2`) and odd-indexed (`H3`) conjugate-pair subproducts, we deduce that both laws are
   non-Dirac (since their Laplace transforms vanish at `w 0` and `w 1`, whereas `exp (z * c) ≠ 0`)
   and that their convolution equals `betaMeasure α β` (via `Measure.ext_of_charFun`,
   `charFun_conv`, and splitting the infinite product into even and odd indices).
-/

namespace OMA.R_mo_425917_R1

open MeasureTheory ProbabilityTheory Complex Set
open scoped ENNReal BigOperators

/-- Hadamard factorization of the Laplace transform of `Beta(α, β)` for `1 ≤ α ≤ β`, `1 < β`:
its upper-half-plane zeros are strictly ordered by imaginary part as `w : ℕ → ℂ`, both the
even-indexed and odd-indexed conjugate-pair products converge unconditionally for every `z : ℂ`,
and the full product with `exp (z / 2)` equals `∫ x, exp (z * x) ∂betaMeasure α β`. -/
def H1 : Prop :=
  ∀ α β : ℝ, 1 ≤ α → α ≤ β → 1 < β →
    ∃ w : ℕ → ℂ,
      (∀ k : ℕ, 0 < (w k).im) ∧
      StrictMono (fun k : ℕ => (w k).im) ∧
      (∀ z : ℂ, 0 < z.im →
        ((∫ x : ℝ, Complex.exp (z * (x : ℂ)) ∂betaMeasure α β) = 0 ↔ ∃ k : ℕ, w k = z)) ∧
      (∀ z : ℂ, Multipliable (fun m : ℕ =>
        (1 - z / w (2 * m)) * (1 - z / starRingEnd ℂ (w (2 * m))))) ∧
      (∀ z : ℂ, Multipliable (fun m : ℕ =>
        (1 - z / w (2 * m + 1)) * (1 - z / starRingEnd ℂ (w (2 * m + 1))))) ∧
      (∀ z : ℂ,
        ∫ x : ℝ, Complex.exp (z * (x : ℂ)) ∂betaMeasure α β =
          Complex.exp (z / 2) *
            ∏' k : ℕ, (1 - z / w k) * (1 - z / starRingEnd ℂ (w k)))

/-- Even-indexed Hadamard factor (`k = 2m`) of `Beta(α, β)` (`1 ≤ α ≤ β`, `1 < β`) is the
Laplace transform of a probability measure on `ℝ`. -/
def H2 : Prop :=
  ∀ α β : ℝ, 1 ≤ α → α ≤ β → 1 < β →
    ∀ w : ℕ → ℂ,
      (∀ k : ℕ, 0 < (w k).im) →
      StrictMono (fun k : ℕ => (w k).im) →
      (∀ z : ℂ, 0 < z.im →
        ((∫ x : ℝ, Complex.exp (z * (x : ℂ)) ∂betaMeasure α β) = 0 ↔ ∃ k : ℕ, w k = z)) →
      ∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧
        ∀ z : ℂ,
          ∫ x : ℝ, Complex.exp (z * (x : ℂ)) ∂ν =
            Complex.exp (z / 4) *
              ∏' m : ℕ, (1 - z / w (2 * m)) * (1 - z / starRingEnd ℂ (w (2 * m)))

/-- Odd-indexed Hadamard factor (`k = 2m + 1`) of `Beta(α, β)` (`1 ≤ α ≤ β`, `1 < β`) is the
Laplace transform of a probability measure on `ℝ`. -/
def H3 : Prop :=
  ∀ α β : ℝ, 1 ≤ α → α ≤ β → 1 < β →
    ∀ w : ℕ → ℂ,
      (∀ k : ℕ, 0 < (w k).im) →
      StrictMono (fun k : ℕ => (w k).im) →
      (∀ z : ℂ, 0 < z.im →
        ((∫ x : ℝ, Complex.exp (z * (x : ℂ)) ∂betaMeasure α β) = 0 ↔ ∃ k : ℕ, w k = z)) →
      ∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧
        ∀ z : ℂ,
          ∫ x : ℝ, Complex.exp (z * (x : ℂ)) ∂ν =
            Complex.exp (z / 4) *
              ∏' m : ℕ, (1 - z / w (2 * m + 1)) * (1 - z / starRingEnd ℂ (w (2 * m + 1)))

lemma tprod_eq_zero_of_zero_at {f : ℕ → ℂ} {k₀ : ℕ} (hk : f k₀ = 0) :
    ∏' k : ℕ, f k = 0 := by
  have hprod : HasProd f 0 := by
    rw [HasProd]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.mem_atTop ({k₀} : Finset ℕ)] with s hs
    have hmem : k₀ ∈ s := Finset.singleton_subset_iff.mp hs
    exact (Finset.prod_eq_zero hmem hk).symm
  exact hprod.tprod_eq

lemma tprod_even_mul_odd (f : ℕ → ℂ)
    (heven : Multipliable (fun m : ℕ => f (2 * m)))
    (hodd : Multipliable (fun m : ℕ => f (2 * m + 1))) :
    (∏' m : ℕ, f (2 * m)) * (∏' m : ℕ, f (2 * m + 1)) = ∏' k : ℕ, f k := by
  let s : Set ℕ := Set.range (fun m : ℕ => 2 * m)
  let t : Set ℕ := Set.range (fun m : ℕ => 2 * m + 1)
  have hcompl : IsCompl s t := by
    rw [isCompl_iff]
    constructor
    · rw [Set.disjoint_iff]
      rintro n ⟨⟨m₁, hm₁⟩, ⟨m₂, hm₂⟩⟩
      dsimp only at hm₁ hm₂
      omega
    · rw [codisjoint_iff]
      change s ∪ t = Set.univ
      rw [Set.eq_univ_iff_forall]
      intro n
      rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · left; exact ⟨m, by dsimp only; omega⟩
      · right; exact ⟨m, rfl⟩
  have hinj_e : Function.Injective (fun m : ℕ => 2 * m) := fun _ _ h => by
    dsimp only at h
    omega
  have hinj_o : Function.Injective (fun m : ℕ => 2 * m + 1) := fun _ _ h => by
    dsimp only at h
    omega
  let ee : ℕ ≃ s := Equiv.ofInjective (fun m : ℕ => 2 * m) hinj_e
  let eo : ℕ ≃ t := Equiv.ofInjective (fun m : ℕ => 2 * m + 1) hinj_o
  have hse : HasProd (f ∘ (↑) : s → ℂ) (∏' m : ℕ, f (2 * m)) := by
    have h1 : HasProd (fun m : ℕ => (f ∘ (↑) : s → ℂ) (ee m)) (∏' m : ℕ, f (2 * m)) :=
      heven.hasProd
    exact (ee.hasProd_iff).mp h1
  have hso : HasProd (f ∘ (↑) : t → ℂ) (∏' m : ℕ, f (2 * m + 1)) := by
    have h1 : HasProd (fun m : ℕ => (f ∘ (↑) : t → ℂ) (eo m)) (∏' m : ℕ, f (2 * m + 1)) :=
      hodd.hasProd
    exact (eo.hasProd_iff).mp h1
  exact (HasProd.mul_isCompl hcompl hse hso).tprod_eq.symm

lemma nonDirac_of_laplace_zero {ν : Measure ℝ} {z : ℂ}
    (hz : (∫ x : ℝ, Complex.exp (z * (x : ℂ)) ∂ν) = 0) :
    ∀ c : ℝ, ν ≠ Measure.dirac c := by
  intro c hc
  rw [hc, integral_dirac] at hz
  exact Complex.exp_ne_zero (z * (c : ℂ)) hz

lemma beta_comm (α β : ℝ) : beta α β = beta β α := by
  simp only [beta, mul_comm, add_comm]

lemma betaPDFReal_symm (α β x : ℝ) :
    betaPDFReal α β (1 - x) = betaPDFReal β α x := by
  simp only [betaPDFReal, beta_comm α β]
  by_cases hx : 0 < x ∧ x < 1
  · have hx' : 0 < 1 - x ∧ 1 - x < 1 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
    rw [if_pos hx', if_pos hx]
    have hsub : 1 - (1 - x) = x := by ring
    rw [hsub]
    ring
  · have hx' : ¬ (0 < 1 - x ∧ 1 - x < 1) := by
      intro h
      exact hx ⟨by linarith [h.2], by linarith [h.1]⟩
    rw [if_neg hx', if_neg hx]

lemma charFun_betaMeasure (α β t : ℝ) (hα : 0 < α) (hβ : 0 < β) :
    charFun (betaMeasure α β) t =
      ∫ x in (0 : ℝ)..1, (betaPDFReal α β x : ℂ) * Complex.exp ((t * x : ℝ) * I) := by
  rw [charFun_apply_real, betaMeasure, integral_withDensity_eq_integral_toReal_smul]
  · have h_eq :
        (fun x : ℝ => (betaPDF α β x).toReal • Complex.exp (↑t * ↑x * I)) =
          Set.indicator (Ioo 0 1)
            (fun x : ℝ => (betaPDFReal α β x : ℂ) * Complex.exp ((t * x : ℝ) * I)) := by
      ext x
      by_cases hx : x ∈ Ioo (0 : ℝ) 1
      · have hmem : 0 < x ∧ x < 1 := ⟨hx.1, hx.2⟩
        have hpos : 0 ≤ (1 / beta α β) * x ^ (α - 1) * (1 - x) ^ (β - 1) := by
          have hp := betaPDFReal_pos hx.1 hx.2 hα hβ
          rw [betaPDFReal, if_pos hmem] at hp
          exact hp.le
        rw [Set.indicator_of_mem hx, betaPDF_of_pos_lt_one hx.1 hx.2,
          ENNReal.toReal_ofReal hpos, betaPDFReal, if_pos hmem, Complex.real_smul]
        push_cast
        rfl
      · rw [Set.indicator_of_notMem hx]
        have hzero : betaPDF α β x = 0 := by
          rcases le_or_gt x 0 with hle | hgt
          · exact betaPDF_eq_zero_of_nonpos hle
          · have hge : 1 ≤ x := not_lt.mp (fun hlt => hx ⟨hgt, hlt⟩)
            exact betaPDF_eq_zero_of_one_le hge
        simp [hzero]
    rw [h_eq, integral_indicator measurableSet_Ioo,
      intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
      integral_Ioc_eq_integral_Ioo]
  · exact (measurable_betaPDFReal α β).ennreal_ofReal
  · exact ae_of_all _ (fun x => ENNReal.ofReal_lt_top)

lemma betaMeasure_map_one_sub (α β : ℝ) (hα : 0 < α) (hβ : 0 < β) :
    (betaMeasure α β).map (fun x : ℝ => 1 - x) = betaMeasure β α := by
  have : IsProbabilityMeasure (betaMeasure α β) := isProbabilityMeasureBeta hα hβ
  have : IsProbabilityMeasure (betaMeasure β α) := isProbabilityMeasureBeta hβ hα
  have : IsProbabilityMeasure ((betaMeasure α β).map (fun x : ℝ => 1 - x)) :=
    Measure.isProbabilityMeasure_map (by fun_prop)
  apply Measure.ext_of_charFun
  ext t
  rw [charFun_apply_real, integral_map (by fun_prop) (by fun_prop)]
  have hrew :
      (∫ x, Complex.exp (↑t * ↑(1 - x) * I) ∂betaMeasure α β) =
        Complex.exp (↑t * I) * charFun (betaMeasure α β) (-t) := by
    rw [charFun_apply_real, ← integral_const_mul]
    congr 1 with x
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hrew, charFun_betaMeasure α β (-t) hα hβ, charFun_betaMeasure β α t hβ hα,
    ← intervalIntegral.integral_const_mul]
  have hcomp :=
    intervalIntegral.integral_comp_sub_left
      (fun u : ℝ => (betaPDFReal α β u : ℂ) * Complex.exp ((t * (1 - u) : ℝ) * I))
      (1 : ℝ) (a := (0 : ℝ)) (b := (1 : ℝ))
  have h0 : (1 : ℝ) - 1 = 0 := by norm_num
  have h1 : (1 : ℝ) - 0 = 1 := by norm_num
  rw [h0, h1] at hcomp
  have hlhs :
      (∫ x in (0 : ℝ)..1,
        Complex.exp (↑t * I) * ((betaPDFReal α β x : ℂ) * Complex.exp ((-t * x : ℝ) * I))) =
      ∫ x in (0 : ℝ)..1,
        (betaPDFReal α β x : ℂ) * Complex.exp ((t * (1 - x) : ℝ) * I) := by
    apply intervalIntegral.integral_congr
    intro x _
    dsimp only
    rw [mul_left_comm, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [hlhs, ← hcomp]
  apply intervalIntegral.integral_congr
  intro x _
  dsimp only
  rw [betaPDFReal_symm α β x]
  have hsub : 1 - (1 - x) = x := by ring
  rw [hsub]

lemma decomposable_symm {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (h : ∃ ν₁ ν₂ : Measure ℝ, IsProbabilityMeasure ν₁ ∧ IsProbabilityMeasure ν₂ ∧
      (∀ c : ℝ, ν₁ ≠ Measure.dirac c) ∧ (∀ c : ℝ, ν₂ ≠ Measure.dirac c) ∧
      ν₁.conv ν₂ = betaMeasure α β) :
    ∃ ν₁ ν₂ : Measure ℝ, IsProbabilityMeasure ν₁ ∧ IsProbabilityMeasure ν₂ ∧
      (∀ c : ℝ, ν₁ ≠ Measure.dirac c) ∧ (∀ c : ℝ, ν₂ ≠ Measure.dirac c) ∧
      ν₁.conv ν₂ = betaMeasure β α := by
  rcases h with ⟨ν₁, ν₂, hP₁, hP₂, hnd₁, hnd₂, hconv⟩
  refine ⟨ν₁.map (fun x : ℝ => -x), ν₂.map (fun x : ℝ => 1 - x),
    Measure.isProbabilityMeasure_map (by fun_prop),
    Measure.isProbabilityMeasure_map (by fun_prop), ?_, ?_, ?_⟩
  · intro c hc
    apply hnd₁ (-c)
    have hmap := congrArg (fun μ : Measure ℝ => μ.map (fun x : ℝ => -x)) hc
    rw [Measure.map_map (by fun_prop) (by fun_prop), Measure.map_dirac c] at hmap
    have hid : ((fun x : ℝ => -x) ∘ (fun x : ℝ => -x)) = id := by
      ext x; simp
    rw [hid, Measure.map_id] at hmap
    exact hmap
  · intro c hc
    apply hnd₂ (1 - c)
    have hmap := congrArg (fun μ : Measure ℝ => μ.map (fun x : ℝ => 1 - x)) hc
    rw [Measure.map_map (by fun_prop) (by fun_prop), Measure.map_dirac c] at hmap
    have hid : ((fun x : ℝ => 1 - x) ∘ (fun x : ℝ => 1 - x)) = id := by
      ext x; simp only [Function.comp_apply, id_eq]; ring
    rw [hid, Measure.map_id] at hmap
    exact hmap
  · have : IsProbabilityMeasure (ν₁.map (fun x : ℝ => -x)) :=
      Measure.isProbabilityMeasure_map (by fun_prop)
    have : IsProbabilityMeasure (ν₂.map (fun x : ℝ => 1 - x)) :=
      Measure.isProbabilityMeasure_map (by fun_prop)
    have : IsProbabilityMeasure (betaMeasure β α) := isProbabilityMeasureBeta hβ hα
    apply Measure.ext_of_charFun
    ext t
    rw [charFun_conv, ← betaMeasure_map_one_sub α β hα hβ, ← hconv]
    have h1 : charFun (ν₁.map (fun x : ℝ => -x)) t = charFun ν₁ (-t) := by
      rw [charFun_apply_real, integral_map (by fun_prop) (by fun_prop), charFun_apply_real]
      congr 1 with x
      congr 1
      push_cast
      ring
    have h2 : charFun (ν₂.map (fun x : ℝ => 1 - x)) t =
        Complex.exp (↑t * I) * charFun ν₂ (-t) := by
      rw [charFun_apply_real, integral_map (by fun_prop) (by fun_prop),
        charFun_apply_real, ← integral_const_mul]
      congr 1 with x
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    have h3 : charFun ((ν₁.conv ν₂).map (fun x : ℝ => 1 - x)) t =
        Complex.exp (↑t * I) * charFun (ν₁.conv ν₂) (-t) := by
      rw [charFun_apply_real, integral_map (by fun_prop) (by fun_prop),
        charFun_apply_real, ← integral_const_mul]
      congr 1 with x
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [h1, h2, h3, charFun_conv]
    ring

lemma betaMeasure_one_one_decomposable :
    ∃ ν₁ ν₂ : Measure ℝ, IsProbabilityMeasure ν₁ ∧ IsProbabilityMeasure ν₂ ∧
      (∀ c : ℝ, ν₁ ≠ Measure.dirac c) ∧ (∀ c : ℝ, ν₂ ≠ Measure.dirac c) ∧
      ν₁.conv ν₂ = betaMeasure 1 1 := by
  let ν₁ : Measure ℝ :=
    ENNReal.ofReal (1 / 2) • Measure.dirac (0 : ℝ) +
      ENNReal.ofReal (1 / 2) • Measure.dirac (1 / 2 : ℝ)
  let ν₂ : Measure ℝ :=
    ENNReal.ofReal 2 • volume.restrict (Ioo (0 : ℝ) (1 / 2))
  have hP₁ : IsProbabilityMeasure ν₁ := by
    refine ⟨?_⟩
    simp only [ν₁, Measure.add_apply, Measure.smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  have hP₂ : IsProbabilityMeasure ν₂ := by
    refine ⟨?_⟩
    simp only [ν₂, Measure.smul_apply, smul_eq_mul,
      Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Ioo]
    rw [← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  have hnd₁ : ∀ c : ℝ, ν₁ ≠ Measure.dirac c := by
    intro c hc
    have h0 := congrArg (fun μ : Measure ℝ => μ {0}) hc
    simp only [ν₁, Measure.add_apply, Measure.smul_apply, smul_eq_mul] at h0
    rw [Measure.dirac_apply' (0 : ℝ) (measurableSet_singleton 0),
      Measure.dirac_apply' (1 / 2 : ℝ) (measurableSet_singleton 0),
      Measure.dirac_apply' c (measurableSet_singleton 0)] at h0
    simp only [Set.indicator_apply, Set.mem_singleton_iff, Pi.one_apply] at h0
    have hne : ¬ ((1 / 2 : ℝ) = 0) := by norm_num
    simp only [ite_true, if_neg hne, mul_one, mul_zero, add_zero] at h0
    by_cases hc0 : c = 0
    · rw [if_pos hc0] at h0
      have hreal := congrArg ENNReal.toReal h0
      norm_num at hreal
    · rw [if_neg hc0] at h0
      have hreal := congrArg ENNReal.toReal h0
      norm_num at hreal
  have hnd₂ : ∀ c : ℝ, ν₂ ≠ Measure.dirac c := by
    intro c hc
    have h0 := congrArg (fun μ : Measure ℝ => μ {c}) hc
    simp only [ν₂, Measure.smul_apply, smul_eq_mul,
      Measure.restrict_apply (measurableSet_singleton c),
      Measure.dirac_apply' _ (measurableSet_singleton c), Set.indicator_of_mem (Set.mem_singleton c),
      Pi.one_apply] at h0
    have hvol : volume (({c} : Set ℝ) ∩ Ioo (0 : ℝ) (1 / 2)) = 0 :=
      measure_mono_null Set.inter_subset_left (measure_singleton c)
    rw [hvol, mul_zero] at h0
    exact zero_ne_one h0
  refine ⟨ν₁, ν₂, hP₁, hP₂, hnd₁, hnd₂, ?_⟩
  have : IsProbabilityMeasure (betaMeasure 1 1) :=
    isProbabilityMeasureBeta (by norm_num) (by norm_num)
  apply Measure.ext_of_charFun
  ext t
  rw [charFun_conv, charFun_betaMeasure 1 1 t (by norm_num) (by norm_num)]
  have hbeta11 : ∀ x ∈ Ioo (0 : ℝ) 1, betaPDFReal 1 1 x = 1 := by
    intro x hx
    have hmem : 0 < x ∧ x < 1 := ⟨hx.1, hx.2⟩
    rw [betaPDFReal, if_pos hmem]
    simp only [beta, sub_self, Real.rpow_zero, mul_one,
      Real.Gamma_one, show (1 : ℝ) + 1 = 2 by norm_num, Real.Gamma_two]
    norm_num
  have hβ_int :
      (∫ x in (0 : ℝ)..1, (betaPDFReal 1 1 x : ℂ) * Complex.exp ((t * x : ℝ) * I)) =
        ∫ x in (0 : ℝ)..1, Complex.exp ((t * x : ℝ) * I) := by
    rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
      intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo (fun x hx => ?_)
    rw [hbeta11 x hx]
    simp
  rw [hβ_int]
  have hsplit :
      (∫ x in (0 : ℝ)..1, Complex.exp ((t * x : ℝ) * I)) =
        (∫ x in (0 : ℝ)..(1 / 2 : ℝ), Complex.exp ((t * x : ℝ) * I)) +
          ∫ x in (1 / 2 : ℝ)..1, Complex.exp ((t * x : ℝ) * I) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)).symm
  have hshift :
      (∫ x in (1 / 2 : ℝ)..1, Complex.exp ((t * x : ℝ) * I)) =
        Complex.exp ((t * (1 / 2 : ℝ) : ℝ) * I) *
          ∫ x in (0 : ℝ)..(1 / 2 : ℝ), Complex.exp ((t * x : ℝ) * I) := by
    have hcomp :=
      intervalIntegral.integral_comp_add_right
        (fun x : ℝ => Complex.exp ((t * x : ℝ) * I)) (1 / 2 : ℝ) (a := (0 : ℝ)) (b := (1 / 2 : ℝ))
    have ha : (0 : ℝ) + 1 / 2 = 1 / 2 := by norm_num
    have hb : (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num
    rw [ha, hb] at hcomp
    rw [← hcomp, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro x _
    dsimp only
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hcf₁ :
      charFun ν₁ t = ((1 / 2 : ℝ) : ℂ) * (1 + Complex.exp ((t * (1 / 2 : ℝ) : ℝ) * I)) := by
    rw [charFun_apply_real]
    have h1 : Integrable (fun x : ℝ => Complex.exp (↑t * ↑x * I))
        (ENNReal.ofReal (1 / 2) • Measure.dirac (0 : ℝ)) :=
      Integrable.smul_measure (integrable_dirac (by simp)) ENNReal.ofReal_ne_top
    have h2 : Integrable (fun x : ℝ => Complex.exp (↑t * ↑x * I))
        (ENNReal.ofReal (1 / 2) • Measure.dirac (1 / 2 : ℝ)) :=
      Integrable.smul_measure (integrable_dirac (by simp)) ENNReal.ofReal_ne_top
    simp only [ν₁]
    rw [integral_add_measure h1 h2, integral_smul_measure, integral_smul_measure,
      integral_dirac, integral_dirac, ENNReal.toReal_ofReal (by norm_num),
      Complex.real_smul, Complex.real_smul]
    push_cast
    simp only [mul_zero, zero_mul, Complex.exp_zero]
    ring
  have hcf₂ :
      charFun ν₂ t = (2 : ℂ) * ∫ x in (0 : ℝ)..(1 / 2 : ℝ), Complex.exp ((t * x : ℝ) * I) := by
    rw [charFun_apply_real]
    simp only [ν₂]
    rw [integral_smul_measure, ENNReal.toReal_ofReal (by norm_num), Complex.real_smul,
      intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2),
      integral_Ioc_eq_integral_Ioo]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioo (fun x _ => ?_)
    push_cast
    rfl
  rw [hcf₁, hcf₂, hsplit, hshift]
  push_cast
  ring

lemma decomposable_of_hadamard {α β : ℝ} (hα : 1 ≤ α) (hαβ : α ≤ β) (h1β : 1 < β)
    (h1 : H1) (h2 : H2) (h3 : H3) :
    ∃ ν₁ ν₂ : Measure ℝ, IsProbabilityMeasure ν₁ ∧ IsProbabilityMeasure ν₂ ∧
      (∀ c : ℝ, ν₁ ≠ Measure.dirac c) ∧ (∀ c : ℝ, ν₂ ≠ Measure.dirac c) ∧
      ν₁.conv ν₂ = betaMeasure α β := by
  rcases h1 α β hα hαβ h1β with ⟨w, hw_im, hw_mono, hw_zeros, hw_me, hw_mo, hw_prod⟩
  rcases h2 α β hα hαβ h1β w hw_im hw_mono hw_zeros with ⟨ν₁, hP₁, hν₁⟩
  rcases h3 α β hα hαβ h1β w hw_im hw_mono hw_zeros with ⟨ν₂, hP₂, hν₂⟩
  have : IsProbabilityMeasure ν₁ := hP₁
  have : IsProbabilityMeasure ν₂ := hP₂
  have : IsProbabilityMeasure (betaMeasure α β) :=
    isProbabilityMeasureBeta (by linarith) (by linarith)
  have hw0_ne : w 0 ≠ 0 := by
    intro h0
    have him := hw_im 0
    rw [h0, Complex.zero_im] at him
    exact lt_irrefl 0 him
  have hw1_ne : w 1 ≠ 0 := by
    intro h0
    have him := hw_im 1
    rw [h0, Complex.zero_im] at him
    exact lt_irrefl 0 him
  have hzero₁ : (∫ x : ℝ, Complex.exp (w 0 * (x : ℂ)) ∂ν₁) = 0 := by
    rw [hν₁ (w 0)]
    have hterm : (1 - w 0 / w (2 * 0)) * (1 - w 0 / starRingEnd ℂ (w (2 * 0))) = 0 := by
      simp [div_self hw0_ne]
    rw [tprod_eq_zero_of_zero_at (k₀ := 0) hterm, mul_zero]
  have hzero₂ : (∫ x : ℝ, Complex.exp (w 1 * (x : ℂ)) ∂ν₂) = 0 := by
    rw [hν₂ (w 1)]
    have hterm : (1 - w 1 / w (2 * 0 + 1)) * (1 - w 1 / starRingEnd ℂ (w (2 * 0 + 1))) = 0 := by
      simp [div_self hw1_ne]
    rw [tprod_eq_zero_of_zero_at (k₀ := 0) hterm, mul_zero]
  refine ⟨ν₁, ν₂, hP₁, hP₂,
    nonDirac_of_laplace_zero hzero₁, nonDirac_of_laplace_zero hzero₂, ?_⟩
  apply Measure.ext_of_charFun
  ext t
  rw [charFun_conv]
  have hcf_eq : ∀ μ : Measure ℝ,
      charFun μ t = ∫ x : ℝ, Complex.exp (((t : ℂ) * I) * (x : ℂ)) ∂μ := by
    intro μ
    rw [charFun_apply_real]
    congr 1 with x
    congr 1
    ring
  rw [hcf_eq ν₁, hcf_eq ν₂, hcf_eq (betaMeasure α β),
    hν₁ ((t : ℂ) * I), hν₂ ((t : ℂ) * I), hw_prod ((t : ℂ) * I)]
  let f : ℕ → ℂ := fun k => (1 - (t : ℂ) * I / w k) * (1 - (t : ℂ) * I / starRingEnd ℂ (w k))
  have hexp :
      Complex.exp (((t : ℂ) * I) / 4) * Complex.exp (((t : ℂ) * I) / 4) =
        Complex.exp (((t : ℂ) * I) / 2) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  have hsplit : (∏' m : ℕ, f (2 * m)) * (∏' m : ℕ, f (2 * m + 1)) = ∏' k : ℕ, f k :=
    tprod_even_mul_odd f (hw_me ((t : ℂ) * I)) (hw_mo ((t : ℂ) * I))
  change Complex.exp (((t : ℂ) * I) / 4) * (∏' m : ℕ, f (2 * m)) *
      (Complex.exp (((t : ℂ) * I) / 4) * (∏' m : ℕ, f (2 * m + 1))) =
    Complex.exp (((t : ℂ) * I) / 2) * ∏' k : ℕ, f k
  rw [mul_mul_mul_comm, hexp, hsplit]

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_425917.main := by
  intro h1 h2 h3 α β hα hβ
  rcases le_total α β with hαβ | hβα
  · rcases eq_or_lt_of_le hβ with rfl | h1β
    · have hα1 : α = 1 := le_antisymm hαβ hα
      subst hα1
      exact betaMeasure_one_one_decomposable
    · exact decomposable_of_hadamard hα hαβ h1β h1 h2 h3
  · rcases eq_or_lt_of_le hα with rfl | h1α
    · have hβ1 : β = 1 := le_antisymm hβα hβ
      subst hβ1
      exact betaMeasure_one_one_decomposable
    · exact decomposable_symm (by linarith) (by linarith)
        (decomposable_of_hadamard hβ hβα h1α h1 h2 h3)

end OMA.R_mo_425917_R1
