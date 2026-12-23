import FormalConjectures.ErdosProblems.«704»
import Mathlib

-- Agent: codex
-- Model: gpt-6.2-astra

-- Composed from the merged reduction and its child proofs.



-- Credit: @dogaozden

namespace OMA.R_Erdos704_erdos_704_variants_davies_lower_R2

open Filter Asymptotics

/-- Bridge: the integer bounds `(2m+1)ⁿ ≤ k (m+1)ⁿ` give `cⁿ ≤ k` for every `c ∈ (0,2)`. -/
def H1 : Prop :=
  (∀ m : ℕ, ∀ᶠ n : ℕ in Filter.atTop,
      ∀ k : ℕ, (Erdos704.unitDistanceGraph n).Colorable k → (2 * m + 1) ^ n ≤ k * (m + 1) ^ n) →
    ∀ c ∈ Set.Ioo (0 : ℝ) 2, ∀ᶠ n : ℕ in Filter.atTop,
      ∀ k : ℕ, (Erdos704.unitDistanceGraph n).Colorable k → c ^ n ≤ (k : ℝ)

/-- Integer core: for each `m`, eventually every `k`-colouring has `(2m+1)ⁿ ≤ k (m+1)ⁿ`. -/
def H2 : Prop :=
  ∀ m : ℕ, ∀ᶠ n : ℕ in Filter.atTop,
      ∀ k : ℕ, (Erdos704.unitDistanceGraph n).Colorable k → (2 * m + 1) ^ n ≤ k * (m + 1) ^ n

theorem main : H1 → H2 → type_of% @Erdos704.erdos_704.variants.davies_lower := fun h1 h2 => h1 h2

end OMA.R_Erdos704_erdos_704_variants_davies_lower_R2


namespace Child0

open Filter Asymptotics

theorem result : OMA.R_Erdos704_erdos_704_variants_davies_lower_R2.H1 := by
  unfold OMA.R_Erdos704_erdos_704_variants_davies_lower_R2.H1
  intro h c hc
  obtain ⟨hc0, hc2⟩ := hc
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.mpr hc2)
  filter_upwards [h m] with n hn k hk
  have hk' : (2 * (m : ℝ) + 1) ^ n ≤ (k : ℝ) * ((m : ℝ) + 1) ^ n := by exact_mod_cast hn k hk
  have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hcle : c ≤ (2 * (m : ℝ) + 1) / ((m : ℝ) + 1) := by
    rw [le_div_iff₀ hm1]
    rw [div_lt_iff₀ hm1] at hm
    nlinarith
  calc c ^ n ≤ ((2 * (m : ℝ) + 1) / ((m : ℝ) + 1)) ^ n := pow_le_pow_left₀ hc0.le hcle n
    _ = (2 * (m : ℝ) + 1) ^ n / ((m : ℝ) + 1) ^ n := div_pow _ _ _
    _ ≤ (k : ℝ) := by
      rw [div_le_iff₀ (by positivity)]
      exact hk'

end Child0

namespace Child1



-- DaviesEvenBesselStirling
section

section

open MeasureTheory ProbabilityTheory Filter Set Finset
open scoped ENNReal Topology

namespace DaviesEmpirical

theorem exists_samples {a b : ℝ} (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hM : 0 < μ.real (Icc a b)) {ι : Type*} (s : Finset ι) (g : ι → ℝ → ℝ)
    (hg : ∀ i ∈ s, Continuous (g i)) :
    ∃ u : ℕ → ℝ, (∀ j, u j ∈ Icc a b) ∧ ∀ i ∈ s,
      Tendsto (fun k : ℕ => μ.real (Icc a b) * ((∑ j ∈ Finset.range k, g i (u j)) / (k : ℝ)))
        atTop (𝓝 (∫ x in Icc a b, g i x ∂μ)) := by
  let K := Icc a b
  let ν : Measure ℝ := (μ K)⁻¹ • μ.restrict K
  have hK : μ K ≠ 0 := by
    intro hz
    change 0 < (μ K).toReal at hM
    simp [hz] at hM
  let : IsProbabilityMeasure ν := by
    constructor
    change ((μ K)⁻¹ • μ.restrict K) univ = 1
    rw [Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul,
      ENNReal.inv_mul_cancel hK (measure_ne_top μ K)]
  let η : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ => ν)
  let : IsProbabilityMeasure η := inferInstanceAs (IsProbabilityMeasure
    (Measure.infinitePi (fun _ : ℕ => ν)))
  have hcoord (j : ℕ) : MeasurePreserving (Function.eval j) η ν :=
    measurePreserving_eval_infinitePi (fun _ : ℕ => ν) j
  have hνsupp : ∀ᵐ x ∂ν, x ∈ K :=
    Measure.ae_smul_measure (ae_restrict_mem measurableSet_Icc) ((μ K)⁻¹)
  have hsupp : ∀ᵐ u ∂η, ∀ j, u j ∈ K := ae_all_iff.2
    (fun j => (hcoord j).quasiMeasurePreserving.ae hνsupp)
  have hlimits (i : ι) (hi : i ∈ s) : ∀ᵐ u ∂η,
      Tendsto (fun k : ℕ => μ.real K * ((∑ j ∈ Finset.range k, g i (u j)) / (k : ℝ)))
        atTop (𝓝 (∫ x in K, g i x ∂μ)) := by
    let X (j : ℕ) (u : ℕ → ℝ) := g i (u j)
    have gm := (hg i hi).measurable
    have gint : Integrable (g i) (μ.restrict K) :=
      (hg i hi).continuousOn.integrableOn_compact isCompact_Icc
    have hνint : Integrable (g i) ν := gint.smul_measure (ENNReal.inv_ne_top.mpr hK)
    have hind : iIndepFun X η :=
      iIndepFun_infinitePi (P := fun _ : ℕ => ν) (X := fun _ => g i) (fun _ => gm)
    have hlaw (j : ℕ) : IdentDistrib (X j) (g i) η ν := by
      refine ⟨(gm.comp (hcoord j).measurable).aemeasurable, gm.aemeasurable, ?_⟩
      change η.map (g i ∘ Function.eval j) = ν.map (g i)
      rw [← Measure.map_map gm (hcoord j).measurable, (hcoord j).map_eq]
    have hExp : (∫ u, X 0 u ∂η) = (μ.real K)⁻¹ * ∫ x in K, g i x ∂μ := by
      rw [(hlaw 0).integral_eq]
      change (∫ x, g i x ∂((μ K)⁻¹ • μ.restrict K)) = _
      rw [integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul, Measure.real_def]
    have hlim := strong_law_ae_real X ((hlaw 0).integrable_iff.2 hνint)
      (fun _ _ hj => hind.indepFun hj) (fun j => (hlaw j).trans (hlaw 0).symm)
    filter_upwards [hlim] with u hu
    have hu' := hu.const_mul (μ.real K)
    rwa [hExp, ← mul_assoc, mul_inv_cancel₀ hM.ne', one_mul] at hu'
  have hsimul : ∀ᵐ u ∂η, (∀ j, u j ∈ K) ∧ ∀ i ∈ s,
      Tendsto (fun k : ℕ => μ.real K * ((∑ j ∈ Finset.range k, g i (u j)) / (k : ℝ)))
        atTop (𝓝 (∫ x in K, g i x ∂μ)) :=
    hsupp.and ((Filter.eventually_all_finset s).2 hlimits)
  exact hsimul.exists

end DaviesEmpirical

end

open MeasureTheory

namespace DaviesEvenPolynomial

noncomputable def omega (d : ℕ) (t : ℝ) : ℝ :=
  (∫ u in (-1 : ℝ)..1, Real.cos (2 * Real.pi * t * u) * (1 - u ^ 2) ^ (((d : ℝ) - 3) / 2)) /
    (∫ u in (-1 : ℝ)..1, (1 - u ^ 2) ^ (((d : ℝ) - 3) / 2))

def Certificate (d : ℕ) (c : ℝ) : Prop :=
  ∃ (P : Polynomial ℝ) (B : ℝ),
    P.eval 0 = 1 ∧ 0 < B ∧ c ^ d ≤ 1 + 1 / B ∧
    ∀ s : ℝ, 0 ≤ s → -B ≤ P.eval (s ^ 2) * omega d (s / (2 * Real.pi))

end DaviesEvenPolynomial

-- Source: Erdos704.erdos_704.variants.davies_lower.R1.H1.R1
section


-- Credit: @tkaiman

open Filter Finset MeasureTheory Polynomial
open scoped Topology Classical BigOperators

namespace OMA.R_Erdos704_erdos_704_variants_davies_lower_R1_H1_R1


private lemma factorial_le_exp_mul
    (m : ℕ) (hm : 1 ≤ m) :
    (m.factorial : ℝ) ≤ Real.exp 1 * (m : ℝ) * ((m : ℝ) / Real.exp 1) ^ m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  let n : ℝ := (k + 1 : ℕ)
  have hn : 1 ≤ n := by
    dsimp [n]
    exact_mod_cast Nat.succ_pos k
  have h : Stirling.stirlingSeq (k + 1) ≤ Stirling.stirlingSeq 1 :=
    Stirling.stirlingSeq'_antitone (Nat.zero_le k)
  rw [Stirling.stirlingSeq_one, Stirling.stirlingSeq, div_le_iff₀ (by positivity)] at h
  have hroot : Real.sqrt (2 * n) ≤ Real.sqrt 2 * n := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
    rw [Real.sqrt_le_iff]
    have hn0 : 0 ≤ n := zero_le_one.trans hn
    exact ⟨hn0, by nlinarith only [mul_nonneg (sub_nonneg.mpr hn) hn0]⟩
  change _ ≤ Real.exp 1 * n * (n / Real.exp 1) ^ (k + 1)
  calc
    _ ≤ (Real.exp 1 / Real.sqrt 2) * (Real.sqrt (2 * n) * (n / Real.exp 1) ^ (k + 1)) := h
    _ ≤ (Real.exp 1 / Real.sqrt 2) * ((Real.sqrt 2 * n) * (n / Real.exp 1) ^ (k + 1)) := by
      gcongr
    _ = _ := by field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)]

private lemma gamma_prefactor_le (d : ℕ) (hd : 6 ≤ d) (heven : Even d) :
    let ν : ℝ := (d : ℝ) / 2 - 1
    Real.Gamma (ν + 1) * (2 / ν) ^ ν ≤
      2 * Real.exp 2 * (ν + 1) ^ 2 * Real.exp ((Real.log 2 - 1) * ν) := by
  intro ν
  have hν_ge2 : (2 : ℝ) ≤ ν := by
    have : (6 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    dsimp [ν]; linarith
  have hν_pos : 0 < ν := by linarith
  have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have hbase_eq : (ν / Real.exp 1) ^ ν * (2 / ν) ^ ν = Real.exp ((Real.log 2 - 1) * ν) := by
    rw [← Real.mul_rpow (by positivity) (by positivity)]
    have hmul : ν / Real.exp 1 * (2 / ν) = 2 / Real.exp 1 := by field_simp [hν_pos.ne', he_pos.ne']
    rw [hmul, Real.rpow_def_of_pos (by positivity), Real.log_div (by norm_num) he_pos.ne',
      Real.log_exp]
  rcases heven with ⟨m, rfl⟩
  have hm3 : 3 ≤ m := by omega
  have hν_nat : ν = ((m - 1 : ℕ) : ℝ) := by
    dsimp [ν]
    have : (m : ℝ) - 1 = ((m - 1 : ℕ) : ℝ) := by rw [Nat.cast_sub (by omega)]; simp
    push_cast; linarith
  have hG_eq : Real.Gamma (ν + 1) = ((m - 1).factorial : ℝ) := by
    rw [hν_nat, Real.Gamma_nat_eq_factorial]
  have hfac := factorial_le_exp_mul (m - 1) (by omega)
  rw [← hν_nat, ← hG_eq] at hfac
  have hpow_eq : (ν / Real.exp 1) ^ (m - 1) = (ν / Real.exp 1) ^ ν := by
    rw [hν_nat, Real.rpow_natCast]
  rw [hpow_eq] at hfac
  have hstep1 : Real.Gamma (ν + 1) * (2 / ν) ^ ν ≤
      Real.exp 1 * ν * Real.exp ((Real.log 2 - 1) * ν) := by
    calc Real.Gamma (ν + 1) * (2 / ν) ^ ν
        ≤ (Real.exp 1 * ν * (ν / Real.exp 1) ^ ν) * (2 / ν) ^ ν :=
          mul_le_mul_of_nonneg_right hfac (by positivity)
      _ = Real.exp 1 * ν * ((ν / Real.exp 1) ^ ν * (2 / ν) ^ ν) := by ring
      _ = Real.exp 1 * ν * Real.exp ((Real.log 2 - 1) * ν) := by rw [hbase_eq]
  have hcoeff : Real.exp 1 * ν ≤ 2 * Real.exp 2 * (ν + 1) ^ 2 := by
    have he12 : Real.exp 1 ≤ Real.exp 2 := Real.exp_le_exp.mpr (by norm_num)
    have h1 : ν ≤ (ν + 1) ^ 2 := by nlinarith
    nlinarith [Real.exp_pos 1, Real.exp_pos 2]
  exact hstep1.trans (mul_le_mul_of_nonneg_right hcoeff (Real.exp_pos _).le)

private lemma exp_domination_eventually {c ε : ℝ} (hc_pos : 0 < c)
    (hgap : 0 < Real.log 2 - Real.log c - 2 * ε) :
    ∀ᶠ d : ℕ in atTop,
      let ν : ℝ := (d : ℝ) / 2 - 1
      2 * Real.exp 2 * (ν + 1) ^ 2 * Real.exp ((-2 * Real.log 2 + 4 * ε) * ν) ≤ (c ^ d)⁻¹ := by
  let a : ℝ := Real.log 2 - Real.log c - 2 * ε
  have ha_pos : 0 < a := hgap
  have hpoly_zero : Tendsto (fun d : ℕ =>
      2 * Real.exp 2 * ((d : ℝ) / 2) ^ 2 * Real.exp (2 * Real.log 2 - 4 * ε) *
        Real.exp (-(a * (d : ℝ)))) atTop (𝓝 0) := by
    have hbase : Tendsto (fun x : ℝ => x ^ 2 * Real.exp (-(a * x))) atTop (𝓝 0) := by
      have hdom : Tendsto (fun x : ℝ => (27 / a ^ 3) / x) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_id
      refine squeeze_zero' (eventually_atTop.mpr ⟨1, fun x _ => by positivity⟩) ?_ hdom
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
      have hx_pos : 0 < x := by linarith
      have hexp_lb : (a * x / 3) ^ 3 ≤ Real.exp (a * x) := by
        have h1 : a * x / 3 ≤ Real.exp (a * x / 3) := by linarith [Real.add_one_le_exp (a * x / 3)]
        calc (a * x / 3) ^ 3 ≤ (Real.exp (a * x / 3)) ^ 3 :=
              pow_le_pow_left₀ (by positivity) h1 3
          _ = Real.exp ((3 : ℕ) * (a * x / 3)) := (Real.exp_nat_mul _ 3).symm
          _ = Real.exp (a * x) := by congr 1; push_cast; ring
      rw [Real.exp_neg, ← div_eq_mul_inv]
      rw [div_le_div_iff₀ (Real.exp_pos _) hx_pos]
      have hmul : (27 / a ^ 3) * (a * x / 3) ^ 3 = x ^ 3 := by field_simp [ha_pos.ne']; ring
      have hle : x ^ 3 ≤ (27 / a ^ 3) * Real.exp (a * x) := by
        rw [← hmul]
        exact mul_le_mul_of_nonneg_left hexp_lb (by positivity)
      nlinarith
    have hcomp := hbase.comp tendsto_natCast_atTop_atTop
    have hmul := hcomp.const_mul (2 * Real.exp 2 * (1 / 4) * Real.exp (2 * Real.log 2 - 4 * ε))
    rw [mul_zero] at hmul
    refine hmul.congr fun d => ?_
    simp only [Function.comp_apply]
    ring_nf
  filter_upwards [hpoly_zero.eventually (Iio_mem_nhds zero_lt_one)] with d hd
  have hc_pow : (c ^ d)⁻¹ = Real.exp (-(Real.log c * (d : ℝ))) := by
    rw [Real.exp_neg, Real.exp_mul, Real.exp_log hc_pos, Real.rpow_natCast]
  rw [hc_pow]
  have hprod_eq : 2 * Real.exp 2 * ((d : ℝ) / 2 - 1 + 1) ^ 2 *
      Real.exp ((-2 * Real.log 2 + 4 * ε) * ((d : ℝ) / 2 - 1)) * Real.exp (Real.log c * (d : ℝ)) =
      2 * Real.exp 2 * ((d : ℝ) / 2) ^ 2 * Real.exp (2 * Real.log 2 - 4 * ε) *
        Real.exp (-(a * (d : ℝ))) := by
    have h1 : (d : ℝ) / 2 - 1 + 1 = (d : ℝ) / 2 := by ring
    rw [h1]
    have h2 : Real.exp ((-2 * Real.log 2 + 4 * ε) * ((d : ℝ) / 2 - 1)) * Real.exp (Real.log c * (d : ℝ)) =
        Real.exp (2 * Real.log 2 - 4 * ε) * Real.exp (-(a * (d : ℝ))) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; dsimp [a]; ring
    calc 2 * Real.exp 2 * ((d : ℝ) / 2) ^ 2 *
            Real.exp ((-2 * Real.log 2 + 4 * ε) * ((d : ℝ) / 2 - 1)) * Real.exp (Real.log c * (d : ℝ))
        = 2 * Real.exp 2 * ((d : ℝ) / 2) ^ 2 *
            (Real.exp ((-2 * Real.log 2 + 4 * ε) * ((d : ℝ) / 2 - 1)) * Real.exp (Real.log c * (d : ℝ))) := by ring
      _ = _ := by rw [h2]; ring
  rw [Real.exp_neg, ← one_div, le_div_iff₀ (Real.exp_pos _)]
  linarith [hprod_eq, hd]

private lemma polynomial_certificate_step {d Ld kd : ℕ} {c ε : ℝ}
    (hd6 : 6 ≤ d) (heven : Even d) (hc_pos : 0 < c)
    (hm_eq : Ld + kd = Nat.floor (((d : ℝ) / 2 - 1) / 2))
    (hexp : 2 * Real.exp 2 * (((d : ℝ) / 2 - 1) + 1) ^ 2 *
      Real.exp ((-2 * Real.log 2 + 4 * ε) * ((d : ℝ) / 2 - 1)) ≤ (c ^ d)⁻¹)
    (jd : Fin Ld → ℝ) (td : Fin kd → ℝ)
    (hj_range : ∀ ℓ : Fin Ld, (d : ℝ) / 2 - 1 < jd ℓ ∧ jd ℓ ≤ 2 * ((d : ℝ) / 2 - 1))
    (ht_mem : ∀ i : Fin kd, td i ∈ Set.Icc (0 : ℝ) (1 / 4))
    (hj_sign : ∀ s ∈ Set.Icc (0 : ℝ) (2 * ((d : ℝ) / 2 - 1)),
      0 ≤ (∏ ℓ : Fin Ld, (1 - s ^ 2 / (jd ℓ) ^ 2)) *
        ((∫ u in (-1 : ℝ)..1, Real.cos (2 * Real.pi * (s / (2 * Real.pi)) * u) *
            (1 - u ^ 2) ^ (((d : ℝ) - 3) / 2)) /
          (∫ u in (-1 : ℝ)..1, (1 - u ^ 2) ^ (((d : ℝ) - 3) / 2))))
    (hΩ_bd : ∀ s : ℝ, 0 < s →
      |(∫ u in (-1 : ℝ)..1, Real.cos (2 * Real.pi * (s / (2 * Real.pi)) * u) *
          (1 - u ^ 2) ^ (((d : ℝ) - 3) / 2)) /
        (∫ u in (-1 : ℝ)..1, (1 - u ^ 2) ^ (((d : ℝ) - 3) / 2))| ≤
        Real.Gamma (((d : ℝ) / 2 - 1) + 1) * (2 / s) ^ ((d : ℝ) / 2 - 1))
    (hR_bd : ∀ y ∈ Set.Icc (0 : ℝ) (1 / 4),
      |(∏ ℓ : Fin Ld, (y - ((d : ℝ) / 2 - 1) ^ 2 / (jd ℓ) ^ 2)) * (∏ i : Fin kd, (y - td i))| ≤
      Real.exp ((1 - 3 * Real.log 2 + 4 * ε) * ((d : ℝ) / 2 - 1))) :
    ∃ (P : Polynomial ℝ) (B : ℝ),
      P.eval 0 = 1 ∧ 0 < B ∧ c ^ d ≤ 1 + 1 / B ∧
      ∀ s : ℝ, 0 ≤ s →
        -B ≤ P.eval (s ^ 2) *
          ((∫ u in (-1 : ℝ)..1, Real.cos (2 * Real.pi * (s / (2 * Real.pi)) * u) *
              (1 - u ^ 2) ^ (((d : ℝ) - 3) / 2)) /
            (∫ u in (-1 : ℝ)..1, (1 - u ^ 2) ^ (((d : ℝ) - 3) / 2))) := by
  let ν : ℝ := (d : ℝ) / 2 - 1
  have hν_ge2 : (2 : ℝ) ≤ ν := by
    have h6 : (6 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd6
    dsimp [ν]; linarith
  have hν_pos : 0 < ν := by linarith
  let m : ℕ := Nat.floor (ν / 2)
  have hm_le : (m : ℝ) ≤ ν / 2 := Nat.floor_le (by linarith)
  let P : Polynomial ℝ :=
    (∏ ℓ : Fin Ld, (1 - Polynomial.C (((jd ℓ) ^ 2)⁻¹) * Polynomial.X)) *
    (∏ i : Fin kd, (1 - Polynomial.C (td i / ν ^ 2) * Polynomial.X))
  let B : ℝ := 2 * Real.exp 2 * (ν + 1) ^ 2 * Real.exp ((-2 * Real.log 2 + 4 * ε) * ν)
  have hB_pos : 0 < B := by dsimp [B]; positivity
  refine ⟨P, B, ?_, hB_pos, ?_, ?_⟩
  · simp [P, Polynomial.eval_prod]
  · have hexp' : B * c ^ d ≤ 1 := by
      have h1 : B ≤ 1 / c ^ d := by simpa [one_div, B, ν] using hexp
      exact (le_div_iff₀ (pow_pos hc_pos d)).mp h1
    have hinv : c ^ d ≤ 1 / B := (le_div_iff₀ hB_pos).mpr (by linarith)
    linarith
  · intro s hs
    have hPeval : P.eval (s ^ 2) =
        (∏ ℓ : Fin Ld, (1 - s ^ 2 / (jd ℓ) ^ 2)) *
        (∏ i : Fin kd, (1 - td i * s ^ 2 / ν ^ 2)) := by
      simp only [P, Polynomial.eval_mul, Polynomial.eval_prod, Polynomial.eval_sub,
        Polynomial.eval_one, Polynomial.eval_C, Polynomial.eval_X]
      congr 1
      · refine Finset.prod_congr rfl fun ℓ _ => by ring
      · refine Finset.prod_congr rfl fun i _ => by ring
    rw [hPeval]
    by_cases hs2 : s ≤ 2 * ν
    · have hfree_nn : 0 ≤ ∏ i : Fin kd, (1 - td i * s ^ 2 / ν ^ 2) := by
        refine Finset.prod_nonneg fun i _ => ?_
        have hti_le : td i ≤ 1 / 4 := (ht_mem i).2
        have hs_sq : s ^ 2 ≤ 4 * ν ^ 2 := by nlinarith
        have hmul : td i * s ^ 2 ≤ ν ^ 2 := by nlinarith [(ht_mem i).1]
        have hdiv : td i * s ^ 2 / ν ^ 2 ≤ 1 := (div_le_one (by positivity)).mpr hmul
        linarith
      have hsign := hj_sign s ⟨hs, hs2⟩
      have hprod_nn : 0 ≤ (∏ ℓ : Fin Ld, (1 - s ^ 2 / (jd ℓ) ^ 2)) *
          (∏ i : Fin kd, (1 - td i * s ^ 2 / ν ^ 2)) *
          ((∫ u in (-1 : ℝ)..1, Real.cos (2 * Real.pi * (s / (2 * Real.pi)) * u) *
              (1 - u ^ 2) ^ (((d : ℝ) - 3) / 2)) /
            (∫ u in (-1 : ℝ)..1, (1 - u ^ 2) ^ (((d : ℝ) - 3) / 2))) := by
        have hrew : (∏ ℓ : Fin Ld, (1 - s ^ 2 / (jd ℓ) ^ 2)) *
            (∏ i : Fin kd, (1 - td i * s ^ 2 / ν ^ 2)) *
            ((∫ u in (-1 : ℝ)..1, Real.cos (2 * Real.pi * (s / (2 * Real.pi)) * u) *
                (1 - u ^ 2) ^ (((d : ℝ) - 3) / 2)) /
              (∫ u in (-1 : ℝ)..1, (1 - u ^ 2) ^ (((d : ℝ) - 3) / 2))) =
            (∏ i : Fin kd, (1 - td i * s ^ 2 / ν ^ 2)) *
            ((∏ ℓ : Fin Ld, (1 - s ^ 2 / (jd ℓ) ^ 2)) *
              ((∫ u in (-1 : ℝ)..1, Real.cos (2 * Real.pi * (s / (2 * Real.pi)) * u) *
                  (1 - u ^ 2) ^ (((d : ℝ) - 3) / 2)) /
                (∫ u in (-1 : ℝ)..1, (1 - u ^ 2) ^ (((d : ℝ) - 3) / 2)))) := by ring
        rw [hrew]
        exact mul_nonneg hfree_nn hsign
      linarith
    · push Not at hs2
      have hs_pos : 0 < s := by linarith
      let y : ℝ := ν ^ 2 / s ^ 2
      have hy_pos : 0 < y := by dsimp [y]; positivity
      have hy_le : y ≤ 1 / 4 := by
        dsimp [y]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
      have hP_y : (∏ ℓ : Fin Ld, (1 - s ^ 2 / (jd ℓ) ^ 2)) *
          (∏ i : Fin kd, (1 - td i * s ^ 2 / ν ^ 2)) =
          y⁻¹ ^ m * ((∏ ℓ : Fin Ld, (y - ν ^ 2 / (jd ℓ) ^ 2)) *
            (∏ i : Fin kd, (y - td i))) := by
        have h1 : ∏ ℓ : Fin Ld, (1 - s ^ 2 / (jd ℓ) ^ 2) =
            y⁻¹ ^ Ld * ∏ ℓ : Fin Ld, (y - ν ^ 2 / (jd ℓ) ^ 2) := by
          calc ∏ ℓ : Fin Ld, (1 - s ^ 2 / (jd ℓ) ^ 2)
              = ∏ ℓ : Fin Ld, (y⁻¹ * (y - ν ^ 2 / (jd ℓ) ^ 2)) := by
                refine Finset.prod_congr rfl fun ℓ _ => ?_
                dsimp [y]
                have hjne : jd ℓ ≠ 0 := by dsimp [ν] at hν_pos; linarith [(hj_range ℓ).1]
                field_simp [hν_pos.ne', hs_pos.ne', hjne]
            _ = (∏ _ℓ : Fin Ld, y⁻¹) * ∏ ℓ : Fin Ld, (y - ν ^ 2 / (jd ℓ) ^ 2) := Finset.prod_mul_distrib
            _ = y⁻¹ ^ Ld * ∏ ℓ : Fin Ld, (y - ν ^ 2 / (jd ℓ) ^ 2) := by simp
        have h2 : ∏ i : Fin kd, (1 - td i * s ^ 2 / ν ^ 2) =
            y⁻¹ ^ kd * ∏ i : Fin kd, (y - td i) := by
          calc ∏ i : Fin kd, (1 - td i * s ^ 2 / ν ^ 2)
              = ∏ i : Fin kd, (y⁻¹ * (y - td i)) := by
                refine Finset.prod_congr rfl fun i _ => ?_
                dsimp [y]; field_simp [hν_pos.ne', hs_pos.ne']
            _ = (∏ _i : Fin kd, y⁻¹) * ∏ i : Fin kd, (y - td i) := Finset.prod_mul_distrib
            _ = y⁻¹ ^ kd * ∏ i : Fin kd, (y - td i) := by simp
        change Ld + kd = m at hm_eq
        rw [h1, h2, ← hm_eq, pow_add]; ring
      have h2s_eq : (2 / s) ^ ν = (2 / ν) ^ ν * y ^ (ν / 2) := by
        have hy_rpow : y ^ (ν / 2) = (ν / s) ^ ν := by
          dsimp [y]
          rw [← div_pow, ← Real.rpow_natCast (ν / s) 2, ← Real.rpow_mul (by positivity)]
          congr 1; push_cast; ring
        rw [hy_rpow, ← Real.mul_rpow (by positivity) (by positivity)]
        congr 1; field_simp [hν_pos.ne', hs_pos.ne']
      have hy_pow_le : y⁻¹ ^ m * y ^ (ν / 2) ≤ 1 := by
        rw [← Real.rpow_natCast y⁻¹ m, Real.inv_rpow hy_pos.le, ← Real.rpow_neg hy_pos.le,
          ← Real.rpow_add hy_pos]
        have hexp_nn : 0 ≤ -(m : ℝ) + ν / 2 := by linarith
        exact Real.rpow_le_one hy_pos.le (by linarith) hexp_nn
      have hpre := gamma_prefactor_le d hd6 heven
      have hR := hR_bd y ⟨hy_pos.le, hy_le⟩
      have habs_le : |(∏ ℓ : Fin Ld, (1 - s ^ 2 / (jd ℓ) ^ 2)) *
          (∏ i : Fin kd, (1 - td i * s ^ 2 / ν ^ 2)) *
          ((∫ u in (-1 : ℝ)..1, Real.cos (2 * Real.pi * (s / (2 * Real.pi)) * u) *
              (1 - u ^ 2) ^ (((d : ℝ) - 3) / 2)) /
            (∫ u in (-1 : ℝ)..1, (1 - u ^ 2) ^ (((d : ℝ) - 3) / 2)))| ≤ B := by
        rw [abs_mul, hP_y, abs_mul, abs_of_pos (pow_pos (inv_pos.mpr hy_pos) m)]
        calc y⁻¹ ^ m * |(∏ ℓ : Fin Ld, (y - ν ^ 2 / (jd ℓ) ^ 2)) * (∏ i : Fin kd, (y - td i))| *
              |(∫ u in (-1 : ℝ)..1, Real.cos (2 * Real.pi * (s / (2 * Real.pi)) * u) *
                  (1 - u ^ 2) ^ (((d : ℝ) - 3) / 2)) /
                (∫ u in (-1 : ℝ)..1, (1 - u ^ 2) ^ (((d : ℝ) - 3) / 2))|
            ≤ y⁻¹ ^ m * |(∏ ℓ : Fin Ld, (y - ν ^ 2 / (jd ℓ) ^ 2)) * (∏ i : Fin kd, (y - td i))| *
                (Real.Gamma (ν + 1) * (2 / s) ^ ν) :=
              mul_le_mul_of_nonneg_left (hΩ_bd s hs_pos) (by positivity)
          _ = (Real.Gamma (ν + 1) * (2 / ν) ^ ν) * (y⁻¹ ^ m * y ^ (ν / 2)) *
                |(∏ ℓ : Fin Ld, (y - ν ^ 2 / (jd ℓ) ^ 2)) * (∏ i : Fin kd, (y - td i))| := by
              rw [h2s_eq]; ring
          _ ≤ (2 * Real.exp 2 * (ν + 1) ^ 2 * Real.exp ((Real.log 2 - 1) * ν)) * 1 *
                Real.exp ((1 - 3 * Real.log 2 + 4 * ε) * ν) := by
              gcongr
          _ = B := by
              dsimp [B]
              rw [mul_one, mul_assoc, ← Real.exp_add]
              congr 2; ring
      linarith [neg_abs_le ((∏ ℓ : Fin Ld, (1 - s ^ 2 / (jd ℓ) ^ 2)) *
        (∏ i : Fin kd, (1 - td i * s ^ 2 / ν ^ 2)) *
        ((∫ u in (-1 : ℝ)..1, Real.cos (2 * Real.pi * (s / (2 * Real.pi)) * u) *
            (1 - u ^ 2) ^ (((d : ℝ) - 3) / 2)) /
          (∫ u in (-1 : ℝ)..1, (1 - u ^ 2) ^ (((d : ℝ) - 3) / 2))))]


def H1 : Prop :=
  ∃ (d₀ : ℕ) (L : ℕ → ℕ) (j : ∀ d : ℕ, Fin (L d) → ℝ),
    (∀ d : ℕ, d₀ ≤ d → Even d →
      let ν : ℝ := (d : ℝ) / 2 - 1
      let Ω : ℝ → ℝ := fun t =>
        (∫ u in (-1 : ℝ)..1, Real.cos (2 * Real.pi * t * u) * (1 - u ^ 2) ^ (((d : ℝ) - 3) / 2)) /
        (∫ u in (-1 : ℝ)..1, (1 - u ^ 2) ^ (((d : ℝ) - 3) / 2))
      (∀ ℓ : Fin (L d), ν < j d ℓ ∧ j d ℓ ≤ 2 * ν) ∧
      (∀ s ∈ Set.Icc (0 : ℝ) (2 * ν),
        0 ≤ (∏ ℓ : Fin (L d), (1 - s ^ 2 / (j d ℓ) ^ 2)) * Ω (s / (2 * Real.pi))) ∧
      (∀ s : ℝ, 0 < s → |Ω (s / (2 * Real.pi))| ≤ Real.Gamma (ν + 1) * (2 / s) ^ ν)) ∧
    ∀ f : ℝ → ℝ, Continuous f →
      Tendsto (fun d : ℕ => (((d : ℝ) / 2 - 1)⁻¹) * ∑ ℓ : Fin (L d),
          f (((d : ℝ) / 2 - 1) ^ 2 / (j d ℓ) ^ 2))
        atTop (𝓝 (∫ t in (1 / 4 : ℝ)..1, f t * (Real.sqrt (1 - t) / (2 * Real.pi * t ^ ((3 : ℝ) / 2)))))

def H2 : Prop :=
  ∃ (μ : Measure ℝ), IsFiniteMeasure μ ∧
    μ (Set.Icc (0 : ℝ) 1) = ENNReal.ofReal (1 / 2) ∧
    μ (Set.Icc (0 : ℝ) 1)ᶜ = 0 ∧
    (∀ f : ℝ → ℝ, Continuous f →
      ∫ t in Set.Icc (1 / 4 : ℝ) 1, f t ∂μ =
        ∫ t in (1 / 4 : ℝ)..1, f t * (Real.sqrt (1 - t) / (2 * Real.pi * t ^ ((3 : ℝ) / 2)))) ∧
    μ ({(1 / 4 : ℝ)}) = 0 ∧
    0 < (μ (Set.Icc (0 : ℝ) (1 / 4))).toReal ∧
    (∀ y ∈ Set.Icc (0 : ℝ) (1 / 4), ∀ ε : ℝ, 0 < ε →
      ∃ M : ℝ, 0 < M ∧
        ∫ t in Set.Icc (0 : ℝ) 1, Real.log (max |y - t| (Real.exp (-M))) ∂μ ≤ 1 - 3 * Real.log 2 + ε)


theorem main : H1 → H2 → ∀ c ∈ Set.Ioo (0 : ℝ) 2, ∀ᶠ d : ℕ in atTop,
    Even d → DaviesEvenPolynomial.Certificate d c := by
  intro hBessel hArcsine
  intro c hc
  obtain ⟨d₀, L, j, hBes_d, hBes_lim⟩ := hBessel
  obtain ⟨μ, hμ_fin, hμ_mass, _, hμ_right, hμ_quarter, hF_pos, hμ_pot⟩ :=
    hArcsine
  have : IsFiniteMeasure μ := hμ_fin
  have hc_pos : 0 < c := hc.1
  have hc_lt2 : c < 2 := hc.2
  have hlogc_lt : Real.log c < Real.log 2 := Real.log_lt_log hc_pos hc_lt2
  set ε : ℝ := (Real.log 2 - Real.log c) / 12
  have hε_pos : 0 < ε := by dsimp [ε]; linarith
  have hint_split : ∀ g : ℝ → ℝ, Continuous g →
      ∫ t in Set.Icc (0 : ℝ) 1, g t ∂μ =
        (∫ t in Set.Icc (0 : ℝ) (1 / 4), g t ∂μ) + (∫ t in Set.Icc (1 / 4 : ℝ) 1, g t ∂μ) := by
    intro g hg
    have hunion : Set.Icc (0 : ℝ) 1 = Set.Icc (0 : ℝ) (1 / 4) ∪ Set.Ioc (1 / 4 : ℝ) 1 :=
      (Set.Icc_union_Ioc_eq_Icc (by norm_num) (by norm_num)).symm
    have hdisj : Disjoint (Set.Icc (0 : ℝ) (1 / 4)) (Set.Ioc (1 / 4 : ℝ) 1) :=
      Set.disjoint_left.mpr fun x h1 h2 => not_lt_of_ge h1.2 h2.1
    have hae_eq : (Set.Ioc (1 / 4 : ℝ) 1 : Set ℝ) =ᵐ[μ] Set.Icc (1 / 4 : ℝ) 1 := by
      rw [ae_eq_set]
      refine ⟨measure_mono_null (fun x hx => ?_) measure_empty, measure_mono_null (fun x hx => ?_) hμ_quarter⟩
      · simp only [Set.mem_sdiff, Set.mem_Ioc, Set.mem_Icc, Set.mem_empty_iff_false] at hx ⊢
        exact hx.2 ⟨hx.1.1.le, hx.1.2⟩
      · simp only [Set.mem_sdiff, Set.mem_Icc, Set.mem_Ioc, Set.mem_singleton_iff] at hx ⊢
        by_contra hne; exact hx.2 ⟨lt_of_le_of_ne hx.1.1 (Ne.symm hne), hx.1.2⟩
    rw [hunion, setIntegral_union hdisj measurableSet_Ioc
      (hg.continuousOn.integrableOn_compact isCompact_Icc)
      ((hg.continuousOn.integrableOn_compact isCompact_Icc).mono_set Set.Ioc_subset_Icc_self),
      setIntegral_congr_set hae_eq]
  let M₀ : ℝ := (μ (Set.Icc (0 : ℝ) (1 / 4))).toReal
  let L_lim : ℝ := ∫ t in (1 / 4 : ℝ)..1, (1 : ℝ) * (Real.sqrt (1 - t) / (2 * Real.pi * t ^ ((3 : ℝ) / 2)))
  have hmass_sum : M₀ + L_lim = 1 / 2 := by
    have h1 := hint_split (fun _ => (1 : ℝ)) continuous_const
    rw [setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul, mul_one, mul_one,
      Measure.real_def, Measure.real_def, hμ_mass, ENNReal.toReal_ofReal (by norm_num),
      hμ_right (fun _ => (1 : ℝ)) continuous_const] at h1
    linarith
  have hcover_pt : ∀ y ∈ Set.Icc (0 : ℝ) (1 / 4),
      ∃ (M δ : ℝ), 0 < M ∧ 0 < δ ∧
        (∫ t in Set.Icc (0 : ℝ) 1, Real.log (max |y - t| (Real.exp (-M))) ∂μ ≤ 1 - 3 * Real.log 2 + ε) ∧
        ∀ y' ∈ Set.Icc (0 : ℝ) (1 / 4), |y' - y| < δ → ∀ t ∈ Set.Icc (0 : ℝ) 1,
          Real.log (max |y' - t| (Real.exp (-M))) ≤ Real.log (max |y - t| (Real.exp (-M))) + ε := by
    intro y hy
    obtain ⟨M, hM_pos, hM_pot⟩ := hμ_pot y hy ε hε_pos
    let Φ : ℝ × ℝ → ℝ := fun p => Real.log (max |p.1 - p.2| (Real.exp (-M)))
    have hΦ_cont : Continuous Φ :=
      Continuous.log (((continuous_fst.sub continuous_snd).abs).max continuous_const) fun p =>
        ne_of_gt (lt_of_lt_of_le (Real.exp_pos (-M)) (le_max_right _ _))
    have huc := ((isCompact_Icc (a := (0 : ℝ)) (b := 1 / 4)).prod
      (isCompact_Icc (a := (0 : ℝ)) (b := 1))).uniformContinuousOn_of_continuous hΦ_cont.continuousOn
    rw [Metric.uniformContinuousOn_iff] at huc
    obtain ⟨δ, hδ_pos, hδ⟩ := huc ε hε_pos
    refine ⟨M, δ, hM_pos, hδ_pos, hM_pot, fun y' hy' hdist t ht => ?_⟩
    have hpair_dist : dist (y', t) (y, t) < δ := by
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq]
      exact hdist
    have hclose := hδ (y', t) ⟨hy', ht⟩ (y, t) ⟨hy, ht⟩ hpair_dist
    rw [Real.dist_eq] at hclose
    dsimp [Φ] at hclose
    linarith [le_abs_self (Real.log (max |y' - t| (Real.exp (-M))) - Real.log (max |y - t| (Real.exp (-M))))]
  choose M_fn δ_fn hM_pos_fn hδ_pos_fn hM_pot_fn hδ_osc_fn using hcover_pt
  have hcov_open : Set.Icc (0 : ℝ) (1 / 4) ⊆
      ⋃ (y : Set.Icc (0 : ℝ) (1 / 4)), Metric.ball y.1 (δ_fn y.1 y.2) := by
    intro y hy
    exact Set.mem_iUnion.mpr ⟨⟨y, hy⟩, Metric.mem_ball_self (hδ_pos_fn y hy)⟩
  obtain ⟨S_net, hS_cov⟩ := isCompact_Icc.elim_finite_subcover
    (fun y : Set.Icc (0 : ℝ) (1 / 4) => Metric.ball y.1 (δ_fn y.1 y.2))
    (fun _ => Metric.isOpen_ball) hcov_open
  let g_net : Set.Icc (0 : ℝ) (1 / 4) → ℝ → ℝ := fun p t =>
    Real.log (max |p.1 - t| (Real.exp (-(M_fn p.1 p.2))))
  have hg_net_cont : ∀ p : Set.Icc (0 : ℝ) (1 / 4), Continuous (g_net p) := fun p =>
    Continuous.log (((continuous_const.sub continuous_id).abs).max continuous_const) fun t =>
      ne_of_gt (lt_of_lt_of_le (Real.exp_pos _) (le_max_right _ _))
  have hν_top : Tendsto (fun d : ℕ => (d : ℝ) / 2 - 1) atTop atTop := by
    have h1 : Tendsto (fun d : ℕ => (d : ℝ) / 2) atTop atTop :=
      Tendsto.atTop_div_const (by norm_num : (0 : ℝ) < 2) tendsto_natCast_atTop_atTop
    exact h1.atTop_add tendsto_const_nhds
  have hL_lim : Tendsto (fun d : ℕ => (L d : ℝ) / ((d : ℝ) / 2 - 1)) atTop (𝓝 L_lim) := by
    have h1 := hBes_lim (fun _ => (1 : ℝ)) continuous_const
    refine h1.congr fun d => ?_
    simp [div_eq_inv_mul]
  have hfloor_lim : Tendsto (fun d : ℕ => ((Nat.floor (((d : ℝ) / 2 - 1) / 2) : ℕ) : ℝ) / ((d : ℝ) / 2 - 1))
      atTop (𝓝 (1 / 2 : ℝ)) := by
    have hinv0 : Tendsto (fun d : ℕ => ((d : ℝ) / 2 - 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hν_top
    have hlo : Tendsto (fun d : ℕ => (1 / 2 : ℝ) - ((d : ℝ) / 2 - 1)⁻¹) atTop (𝓝 (1 / 2 : ℝ)) := by
      simpa using tendsto_const_nhds.sub hinv0
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_ge_atTop 6] with d hd
      have hν_pos : (0 : ℝ) < (d : ℝ) / 2 - 1 := by
        have h6 : (6 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
        linarith
      have hlt := Nat.lt_floor_add_one (((d : ℝ) / 2 - 1) / 2)
      rw [le_div_iff₀ hν_pos]
      have hrew : (1 / 2 - ((d : ℝ) / 2 - 1)⁻¹) * ((d : ℝ) / 2 - 1) = ((d : ℝ) / 2 - 1) / 2 - 1 := by
        rw [sub_mul, inv_mul_cancel₀ hν_pos.ne']; ring
      linarith
    · filter_upwards [eventually_ge_atTop 6] with d hd
      have hν_pos : (0 : ℝ) < (d : ℝ) / 2 - 1 := by
        have h6 : (6 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
        linarith
      have hle := Nat.floor_le (by linarith : (0 : ℝ) ≤ ((d : ℝ) / 2 - 1) / 2)
      rw [div_le_iff₀ hν_pos]; linarith
  let k_fn : ℕ → ℕ := fun d => Nat.floor (((d : ℝ) / 2 - 1) / 2) - L d
  have hk_pos_ev : ∀ᶠ d : ℕ in atTop, L d < Nat.floor (((d : ℝ) / 2 - 1) / 2) := by
    have hdiff : Tendsto (fun d : ℕ => ((Nat.floor (((d : ℝ) / 2 - 1) / 2) : ℕ) : ℝ) / ((d : ℝ) / 2 - 1) -
        (L d : ℝ) / ((d : ℝ) / 2 - 1)) atTop (𝓝 M₀) := by
      have : (1 / 2 : ℝ) - L_lim = M₀ := by linarith [hmass_sum]
      rw [← this]; exact hfloor_lim.sub hL_lim
    filter_upwards [hdiff.eventually (Ioi_mem_nhds hF_pos), eventually_ge_atTop 6] with d hd_pos hd6
    have hν_pos : (0 : ℝ) < (d : ℝ) / 2 - 1 := by
      have h6 : (6 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd6
      linarith
    have hltR : (L d : ℝ) < ((Nat.floor (((d : ℝ) / 2 - 1) / 2) : ℕ) : ℝ) := by
      rw [← sub_pos] at hd_pos ⊢
      have := mul_pos hd_pos hν_pos
      have hrew : (((Nat.floor (((d : ℝ) / 2 - 1) / 2) : ℕ) : ℝ) / ((d : ℝ) / 2 - 1) -
          (L d : ℝ) / ((d : ℝ) / 2 - 1)) * ((d : ℝ) / 2 - 1) =
          ((Nat.floor (((d : ℝ) / 2 - 1) / 2) : ℕ) : ℝ) - (L d : ℝ) := by
        rw [sub_mul, div_mul_cancel₀ _ hν_pos.ne', div_mul_cancel₀ _ hν_pos.ne']
      linarith
    exact_mod_cast hltR
  have hk_ratio : Tendsto (fun d : ℕ => (k_fn d : ℝ) / ((d : ℝ) / 2 - 1)) atTop (𝓝 M₀) := by
    have h := hfloor_lim.sub hL_lim
    rw [show (1 / 2 : ℝ) - L_lim = M₀ by linarith [hmass_sum]] at h
    refine h.congr' ?_
    filter_upwards [hk_pos_ev] with d hd
    dsimp only [k_fn]
    rw [Nat.cast_sub hd.le]
    exact (sub_div _ _ _).symm
  have hν_ne (d : ℕ) (hd : 6 ≤ d) : (d : ℝ) / 2 - 1 ≠ 0 := by
    have hd' : (6 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hk_top : Tendsto k_fn atTop atTop := by
    have hmul := Tendsto.pos_mul_atTop hF_pos hk_ratio hν_top
    have hcast : Tendsto (fun d => (k_fn d : ℝ)) atTop atTop := by
      refine hmul.congr' ?_
      filter_upwards [eventually_ge_atTop 6] with d hd
      exact div_mul_cancel₀ _ (hν_ne d hd)
    refine tendsto_atTop.2 fun N => ?_
    filter_upwards [hcast.eventually_ge_atTop (N : ℝ)] with d hd
    exact_mod_cast hd
  obtain ⟨u, hu, hsample⟩ := DaviesEmpirical.exists_samples μ hF_pos S_net g_net
    (fun p _ => hg_net_cont p)
  have hnet_ev : ∀ p ∈ S_net, ∀ᶠ d : ℕ in atTop,
      let ν : ℝ := (d : ℝ) / 2 - 1
      (ν⁻¹ * ∑ ℓ : Fin (L d), g_net p (ν ^ 2 / (j d ℓ) ^ 2) ≤
        (∫ t in Set.Icc (1 / 4 : ℝ) 1, g_net p t ∂μ) + ε) ∧
      (ν⁻¹ * ∑ i : Fin (k_fn d), g_net p (u i.val) ≤
        (∫ t in Set.Icc (0 : ℝ) (1 / 4), g_net p t ∂μ) + ε) := by
    intro p hp
    have hB := hBes_lim (g_net p) (hg_net_cont p)
    rw [← hμ_right (g_net p) (hg_net_cont p)] at hB
    have hS := ((hk_ratio.div_const M₀).mul ((hsample p hp).comp hk_top))
    rw [div_self hF_pos.ne', one_mul] at hS
    have hQ : Tendsto (fun d : ℕ => ((d : ℝ) / 2 - 1)⁻¹ * ∑ i : Fin (k_fn d),
        g_net p (u i.val)) atTop (𝓝 (∫ t in Set.Icc (0 : ℝ) (1 / 4), g_net p t ∂μ)) := by
      refine hS.congr' ?_
      filter_upwards [hk_pos_ev, eventually_ge_atTop 6] with d hkd hd
      have hk : (k_fn d : ℝ) ≠ 0 := by
        exact_mod_cast (Nat.sub_pos_of_lt hkd).ne'
      have hsum : (∑ i : Fin (k_fn d), g_net p (u i.val)) =
          ∑ i ∈ Finset.range (k_fn d), g_net p (u i) :=
        Fin.sum_univ_eq_sum_range (fun i => g_net p (u i)) (k_fn d)
      let v : ℝ := (d : ℝ) / 2 - 1
      let T : ℝ := ∑ i ∈ Finset.range (k_fn d), g_net p (u i)
      rw [hsum]
      change (((k_fn d : ℝ) / v) / M₀) * (M₀ * (T / (k_fn d : ℝ))) = v⁻¹ * T
      exact by field_simp [hk, show M₀ ≠ 0 from hF_pos.ne', show v ≠ 0 from hν_ne d hd] <;> ring
    filter_upwards [hB.eventually (Iio_mem_nhds (lt_add_of_pos_right _ hε_pos)),
      hQ.eventually (Iio_mem_nhds (lt_add_of_pos_right _ hε_pos))] with d hr hl
    exact ⟨hr.le, hl.le⟩
  have hall_net_ev := (Filter.eventually_all_finset S_net).2 hnet_ev
  have hexp_ev := exp_domination_eventually (c := c) (ε := ε) hc_pos (by dsimp [ε]; linarith)
  filter_upwards [eventually_ge_atTop (max d₀ 6), hk_pos_ev, hall_net_ev, hexp_ev] with
    d hd hLk hnet hexp
  intro heven
  have hd₀ : d₀ ≤ d := le_trans (le_max_left _ _) hd
  have hd6 : 6 ≤ d := le_trans (le_max_right _ _) hd
  let ν : ℝ := (d : ℝ) / 2 - 1
  have hν_ge2 : (2 : ℝ) ≤ ν := by
    have h6 : (6 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd6
    dsimp [ν]; linarith
  have hν_pos : 0 < ν := by linarith
  obtain ⟨hj_range, hj_sign, hΩ_bd⟩ := hBes_d d hd₀ heven
  let t : Fin (k_fn d) → ℝ := fun i => u i.val
  have ht_mem (i : Fin (k_fn d)) : t i ∈ Set.Icc (0 : ℝ) (1 / 4) := hu i.val
  let m : ℕ := Nat.floor (ν / 2)
  have hm_eq : L d + k_fn d = m := Nat.add_sub_of_le hLk.le
  have hm_le : (m : ℝ) ≤ ν / 2 := Nat.floor_le (by linarith)
  have hR_bd : ∀ y ∈ Set.Icc (0 : ℝ) (1 / 4),
      |(∏ ℓ : Fin (L d), (y - ν ^ 2 / (j d ℓ) ^ 2)) * (∏ i : Fin (k_fn d), (y - t i))| ≤
      Real.exp ((1 - 3 * Real.log 2 + 4 * ε) * ν) := by
    intro y hy
    by_cases h0 : (∏ ℓ : Fin (L d), (y - ν ^ 2 / (j d ℓ) ^ 2)) * (∏ i : Fin (k_fn d), (y - t i)) = 0
    · rw [h0, abs_zero]; exact (Real.exp_pos _).le
    have h1_ne : ∏ ℓ : Fin (L d), (y - ν ^ 2 / (j d ℓ) ^ 2) ≠ 0 := (mul_ne_zero_iff.mp h0).1
    have h2_ne : ∏ i : Fin (k_fn d), (y - t i) ≠ 0 := (mul_ne_zero_iff.mp h0).2
    have hℓ_ne : ∀ ℓ : Fin (L d), |y - ν ^ 2 / (j d ℓ) ^ 2| ≠ 0 := fun ℓ h =>
      h1_ne (Finset.prod_eq_zero (Finset.mem_univ ℓ) (abs_eq_zero.mp h))
    have hi_ne : ∀ i : Fin (k_fn d), |y - t i| ≠ 0 := fun i h =>
      h2_ne (Finset.prod_eq_zero (Finset.mem_univ i) (abs_eq_zero.mp h))
    have hcov_y := hS_cov hy
    simp only [Set.mem_iUnion, exists_prop] at hcov_y
    obtain ⟨p, hp_mem, hy_ball⟩ := hcov_y
    have hy_dist : |y - p.1| < δ_fn p.1 p.2 := by simpa [Metric.mem_ball, Real.dist_eq] using hy_ball
    obtain ⟨hB_p, hQ_t⟩ := hnet p hp_mem
    have hlog_eq : Real.log |(∏ ℓ : Fin (L d), (y - ν ^ 2 / (j d ℓ) ^ 2)) * (∏ i : Fin (k_fn d), (y - t i))| =
        (∑ ℓ : Fin (L d), Real.log |y - ν ^ 2 / (j d ℓ) ^ 2|) +
        (∑ i : Fin (k_fn d), Real.log |y - t i|) := by
      rw [abs_mul, Real.log_mul (abs_ne_zero.mpr h1_ne) (abs_ne_zero.mpr h2_ne),
        Finset.abs_prod, Finset.abs_prod,
        Real.log_prod (fun ℓ _ => hℓ_ne ℓ), Real.log_prod (fun i _ => hi_ne i)]
    have hlog_le : ν⁻¹ * Real.log |(∏ ℓ : Fin (L d), (y - ν ^ 2 / (j d ℓ) ^ 2)) *
        (∏ i : Fin (k_fn d), (y - t i))| ≤ 1 - 3 * Real.log 2 + 4 * ε := by
      rw [hlog_eq, mul_add]
      have hterm1 : ∀ ℓ : Fin (L d), Real.log |y - ν ^ 2 / (j d ℓ) ^ 2| ≤
          g_net p (ν ^ 2 / (j d ℓ) ^ 2) + ε := by
        intro ℓ
        have hj1 := (hj_range ℓ).1
        have hj_pos : 0 < j d ℓ := by dsimp [ν] at hν_pos; linarith
        have hIcc : ν ^ 2 / (j d ℓ) ^ 2 ∈ Set.Icc (0 : ℝ) 1 := by
          refine ⟨by positivity, ?_⟩
          rw [div_le_one (by positivity)]
          exact pow_le_pow_left₀ hν_pos.le (by dsimp [ν]; linarith) 2
        have hpos_abs : 0 < |y - ν ^ 2 / (j d ℓ) ^ 2| :=
          lt_of_le_of_ne (abs_nonneg _) (Ne.symm (hℓ_ne ℓ))
        exact (Real.log_le_log hpos_abs (le_max_left _ _)).trans
          (hδ_osc_fn p.1 p.2 y hy hy_dist _ hIcc)
      have hterm2 : ∀ i : Fin (k_fn d), Real.log |y - t i| ≤ g_net p (t i) + ε := by
        intro i
        have hIcc : t i ∈ Set.Icc (0 : ℝ) 1 := ⟨(ht_mem i).1, by linarith [(ht_mem i).2]⟩
        have hpos_abs : 0 < |y - t i| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm (hi_ne i))
        exact (Real.log_le_log hpos_abs (le_max_left _ _)).trans
          (hδ_osc_fn p.1 p.2 y hy hy_dist _ hIcc)
      have hsum_le : (∑ ℓ : Fin (L d), Real.log |y - ν ^ 2 / (j d ℓ) ^ 2|) +
            (∑ i : Fin (k_fn d), Real.log |y - t i|) ≤
          (∑ ℓ : Fin (L d), g_net p (ν ^ 2 / (j d ℓ) ^ 2)) +
          (∑ i : Fin (k_fn d), g_net p (t i)) + (m : ℝ) * ε := by
        have hs1 := Finset.sum_le_sum (s := Finset.univ) fun ℓ _ => hterm1 ℓ
        have hs2 := Finset.sum_le_sum (s := Finset.univ) fun i _ => hterm2 i
        simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul] at hs1 hs2
        have hcast : (L d : ℝ) + (k_fn d : ℝ) = (m : ℝ) := by exact_mod_cast hm_eq
        linarith [show (L d : ℝ) * ε + (k_fn d : ℝ) * ε = (m : ℝ) * ε by rw [← add_mul, hcast]]
      have hm_div : ν⁻¹ * ((m : ℝ) * ε) ≤ ε := by
        have h1 : ν⁻¹ * (m : ℝ) ≤ 1 / 2 := by
          rw [inv_mul_le_iff₀ hν_pos]; linarith
        nlinarith
      have hcomb_int : (∫ t in Set.Icc (1 / 4 : ℝ) 1, g_net p t ∂μ) +
          (∫ t in Set.Icc (0 : ℝ) (1 / 4), g_net p t ∂μ) ≤ 1 - 3 * Real.log 2 + ε := by
        linarith [hint_split (g_net p) (hg_net_cont p), hM_pot_fn p.1 p.2]
      calc ν⁻¹ * (∑ ℓ : Fin (L d), Real.log |y - ν ^ 2 / (j d ℓ) ^ 2|) +
              ν⁻¹ * (∑ i : Fin (k_fn d), Real.log |y - t i|)
          = ν⁻¹ * ((∑ ℓ : Fin (L d), Real.log |y - ν ^ 2 / (j d ℓ) ^ 2|) +
              (∑ i : Fin (k_fn d), Real.log |y - t i|)) := (mul_add _ _ _).symm
        _ ≤ ν⁻¹ * ((∑ ℓ : Fin (L d), g_net p (ν ^ 2 / (j d ℓ) ^ 2)) +
              (∑ i : Fin (k_fn d), g_net p (t i)) + (m : ℝ) * ε) :=
            mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hν_pos.le)
        _ = (ν⁻¹ * ∑ ℓ : Fin (L d), g_net p (ν ^ 2 / (j d ℓ) ^ 2)) +
            (ν⁻¹ * ∑ i : Fin (k_fn d), g_net p (t i)) + ν⁻¹ * ((m : ℝ) * ε) := by ring
        _ ≤ ((∫ t in Set.Icc (1 / 4 : ℝ) 1, g_net p t ∂μ) + ε) +
            ((∫ t in Set.Icc (0 : ℝ) (1 / 4), g_net p t ∂μ) + ε) + ε := by linarith
        _ ≤ 1 - 3 * Real.log 2 + 4 * ε := by linarith
    have hlog_mul : Real.log |(∏ ℓ : Fin (L d), (y - ν ^ 2 / (j d ℓ) ^ 2)) *
        (∏ i : Fin (k_fn d), (y - t i))| ≤ (1 - 3 * Real.log 2 + 4 * ε) * ν := by
      have := mul_le_mul_of_nonneg_right hlog_le hν_pos.le
      rwa [inv_mul_eq_div, div_mul_cancel₀ _ hν_pos.ne'] at this
    rw [← Real.exp_log (abs_pos.mpr h0)]
    exact Real.exp_le_exp.mpr hlog_mul
  exact polynomial_certificate_step hd6 heven hc_pos hm_eq hexp (j d) t hj_range ht_mem hj_sign hΩ_bd hR_bd

end OMA.R_Erdos704_erdos_704_variants_davies_lower_R1_H1_R1

end

-- Source: PR 113334 at e90b06d3d584
section

-- Credit: @masmt555


namespace DaviesBesselCertificate

open MeasureTheory Set Filter Finset
namespace DaviesSpherical

set_option maxHeartbeats 1500000 in
theorem spherical_integral_data :
    let B := fun (ν x : ℝ) => ∑' n : ℕ, (-(x^2)/4)^n / ((n.factorial:ℝ)*(ascPochhammer ℝ n).eval (ν+1))
    (∀ a x : ℝ, 0 ≤ a →
      (∫ u in (-1:ℝ)..1, Real.cos (x*u)*(1-u^2)^a)/(∫ u in (-1:ℝ)..1, (1-u^2)^a) = B (a+1/2) x) ∧
    (∀ a x : ℝ, 0 ≤ a → x^2 < 2*(2*a+3) → 0 < B (a+1/2) x) ∧
    (∀ a x : ℝ, 0 ≤ a → x^2 < 2*a+3 → 1/2 < B (a+1/2) x ∧ B (a+1/2) x ≤ 1) := by


  let moment (a : ℝ) (n : ℕ) : ℝ :=
    ∫ u in (-1:ℝ)..1, u^(2*n) * (1-u^2)^a

  have moment_recurrence (a : ℝ) (ha : 0 ≤ a) (n : ℕ) :
      (2*n+2*a+3) * moment a (n+1) = (2*n+1) * moment a n := by
    let w (u : ℝ) := (1-u^2)^a
    have wc : Continuous w :=
      (Real.continuous_rpow_const ha).comp (by fun_prop : Continuous (fun u : ℝ => 1-u^2))
    let f (u : ℝ) := u^(2*n+1)*(1-u^2)^(a+1)
    let df (u : ℝ) := (2*(n:ℝ)+1)*(u^(2*n)*w u) -
      (2*(n:ℝ)+2*a+3)*(u^(2*(n+1))*w u)
    have fc : Continuous f := by
      exact (continuous_id.pow _).mul ((Real.continuous_rpow_const (by linarith : 0 ≤ a+1)).comp
        (by fun_prop : Continuous (fun u : ℝ => 1-u^2)))
    have deriv (u : ℝ) (hu : u ∈ Ioo (-1:ℝ) 1) : HasDerivAt f (df u) u := by
      have hu' : 0 < 1-u^2 := by nlinarith [hu.1,hu.2,mul_pos (sub_pos.mpr hu.2) (show 0 < u+1 by linarith [hu.1])]
      have hbase := (hasDerivAt_const u (1:ℝ)).sub (hasDerivAt_pow 2 u)
      have hpow := (Real.hasDerivAt_rpow_const (Or.inl hu'.ne') (p:=a+1)).comp u hbase
      convert (hasDerivAt_pow (2*n+1) u).mul hpow using 1
      all_goals try rfl
      simp only [df,w,Function.comp_apply,Pi.sub_apply]
      rw [show a+1-1=a by ring, Real.rpow_add_one hu'.ne']
      simp only [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat,
        pow_add,pow_one,Nat.reduceSub, zero_sub,Nat.mul_add,Nat.mul_one]
      ring
    have dc : Continuous df := by dsimp [df]; fun_prop
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num : (-1:ℝ) ≤ 1)
      fc.continuousOn deriv (dc.intervalIntegrable _ _)
    have zero : f 1 - f (-1) = 0 := by
      have hp : a+1 ≠ 0 := by linarith
      simp [f,Real.zero_rpow hp]
    rw [zero] at h
    dsimp only [df] at h
    rw [intervalIntegral.integral_sub,intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul] at h
    · exact (sub_eq_zero.mp h).symm
    all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _



  have moment_closed (a : ℝ) (ha : 0 ≤ a) (n : ℕ) :
      ((4:ℝ)^n * n.factorial * (ascPochhammer ℝ n).eval (a+3/2)) * moment a n =
        ((2*n).factorial:ℝ) * moment a 0 := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hidx : 2*(n+1) = (2*n+1)+1 := by omega
      rw [pow_succ,Nat.factorial_succ,ascPochhammer_succ_eval,hidx,Nat.factorial_succ (2*n+1),
        Nat.factorial_succ (2*n)]
      push_cast
      calc
        _ = (2*(n:ℝ)+2)*(4^n*(n.factorial:ℝ)*(ascPochhammer ℝ n).eval (a+3/2))*
          ((2*n+2*a+3)*moment a (n+1)) := by ring
        _ = (2*(n:ℝ)+2)*(2*n+1)*((4^n*(n.factorial:ℝ)*(ascPochhammer ℝ n).eval (a+3/2))*moment a n) := by
          rw [moment_recurrence a ha]; ring
        _ = _ := by rw [ih]; ring

  have mass_positive (a : ℝ) (ha : 0 ≤ a) : 0 < moment a 0 := by
    simp only [moment,mul_zero,pow_zero,one_mul]
    apply intervalIntegral.intervalIntegral_pos_of_pos_on
    · exact ((Real.continuous_rpow_const ha).comp
        (by fun_prop : Continuous (fun u : ℝ => 1-u^2))).intervalIntegrable _ _
    · intro u hu
      apply Real.rpow_pos_of_pos
      nlinarith [mul_pos (sub_pos.mpr hu.2) (show 0 < u+1 by linarith [hu.1])]
    · norm_num



  have cosine_moments (a x : ℝ) (ha : 0 ≤ a) :
      HasSum (fun n : ℕ => ((-1:ℝ)^n*x^(2*n)/(2*n).factorial)*moment a n)
        (∫ u in (-1:ℝ)..1, Real.cos (x*u)*(1-u^2)^a) := by
    let w (u : ℝ) := (1-u^2)^a
    have wc : Continuous w := (Real.continuous_rpow_const ha).comp
      (by fun_prop : Continuous (fun u : ℝ => 1-u^2))
    let F (n : ℕ) (u : ℝ) := ((-1:ℝ)^n*(x*u)^(2*n)/(2*n).factorial)*w u
    let b (n : ℕ) (u : ℝ) := (|x|^(2*n)/(2*n).factorial)*w u
    have hb (u : ℝ) : HasSum (fun n => b n u) (Real.cosh |x| * w u) :=
      (Real.hasSum_cosh |x|).mul_right _
    have hsum : HasSum (fun n => ∫ u in (-1:ℝ)..1, F n u)
        (∫ u in (-1:ℝ)..1, Real.cos (x*u)*w u) := by
      apply intervalIntegral.hasSum_integral_of_dominated_convergence b
      · intro n
        exact (by dsimp [F]; fun_prop : Continuous (F n)).aestronglyMeasurable
      · intro n
        filter_upwards [] with u hu
        rw [Set.uIoc_of_le (by norm_num : (-1:ℝ) ≤ 1)] at hu
        have hu' : |u| ≤ 1 := abs_le.mpr ⟨hu.1.le,hu.2⟩
        have hbase : 0 ≤ 1-u^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hu.2) (show 0 ≤ u+1 by linarith [hu.1])]
        have hw : 0 ≤ w u := Real.rpow_nonneg hbase _
        simp only [F,b,Real.norm_eq_abs,abs_mul,abs_div,abs_pow,abs_neg,abs_one,one_pow,one_mul,
          abs_of_nonneg hw,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) (2*n).factorial)]
        gcongr
        exact mul_le_of_le_one_right (abs_nonneg _) hu'
      · exact Filter.Eventually.of_forall (fun u _ => (hb u).summable)
      · convert (wc.intervalIntegrable (μ:=volume) (-1:ℝ) 1).const_mul (Real.cosh |x|) using 1
        exact funext (fun u => (hb u).tsum_eq)
      · exact Filter.Eventually.of_forall (fun u _ => (Real.hasSum_cos (x*u)).mul_right (w u))
    convert hsum using 1
    funext n
    dsimp only [F,moment]
    rw [← intervalIntegral.integral_const_mul]
    congr 1
    funext u
    dsimp [w]
    rw [mul_pow]
    ring

  have normalized_cosine (a x : ℝ) (ha : 0 ≤ a) :
      (∫ u in (-1:ℝ)..1, Real.cos (x*u)*(1-u^2)^a)/(∫ u in (-1:ℝ)..1, (1-u^2)^a) =
        ∑' n : ℕ, (-(x^2)/4)^n / ((n.factorial:ℝ)*(ascPochhammer ℝ n).eval (a+3/2)) := by
    have hu := (cosine_moments a x ha).div_const (moment a 0)
    have hmass := (mass_positive a ha).ne'
    have denom : (∫ u in (-1:ℝ)..1, (1-u^2)^a) = moment a 0 := by simp [moment]
    rw [denom, ← hu.tsum_eq]
    apply tsum_congr
    intro n
    have hp := (ascPochhammer_pos n (a+3/2) (by linarith : 0 < a+3/2)).ne'
    have hf : (n.factorial:ℝ) ≠ 0 := by positivity
    have h2f : ((2*n).factorial:ℝ) ≠ 0 := by positivity
    have hc := moment_closed a ha n
    let p := (ascPochhammer ℝ n).eval (a+3/2)
    change 4^n * (n.factorial:ℝ) * p * moment a n = _ at hc
    change p ≠ 0 at hp
    have hpower : (-(x^2)/4)^n = ((-1:ℝ)^n*x^(2*n))/4^n := by
      rw [div_pow,show -(x^2) = (-1:ℝ)*x^2 by ring,mul_pow,pow_mul]
    rw [hpower]
    change ((-1:ℝ)^n*x^(2*n)/(2*n).factorial*moment a n)/moment a 0 =
      ((-1:ℝ)^n*x^(2*n)/4^n)/((n.factorial:ℝ)*p)
    generalize ((-1:ℝ)^n*x^(2*n)) = y
    field_simp [hmass,hp,hf,h2f]
    linear_combination y * hc




  have integral_positive_at_large_order (a x : ℝ) (ha : 0 ≤ a) (hx : x^2 < 2*(2*a+3)) :
      0 < ∫ u in (-1:ℝ)..1, Real.cos (x*u)*(1-u^2)^a := by
    let w (u : ℝ) := (1-u^2)^a
    have wc : Continuous w := (Real.continuous_rpow_const ha).comp
      (by fun_prop : Continuous (fun u : ℝ => 1-u^2))
    have r := moment_recurrence a ha 0
    norm_num at r
    have hmass := mass_positive a ha
    have hM1 : 0 < moment a 1 := by
      by_contra! h
      nlinarith [mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ 2*a+3) h]
    have hi : 0 < moment a 0 - x^2/2*moment a 1 := by nlinarith [mul_pos (sub_pos.mpr hx) hM1]
    apply hi.trans_le
    change (∫ u in (-1:ℝ)..1, u^(2*0)*w u) -
        x^2/2*(∫ u in (-1:ℝ)..1, u^(2*1)*w u) ≤ _
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub]
    · apply intervalIntegral.integral_mono_on (by norm_num)
        (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by change Continuous (fun u => Real.cos (x*u)*w u); fun_prop) _ _)
      intro u hu
      have hbase : 0 ≤ 1-u^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hu.2) (show 0 ≤ u+1 by linarith [hu.1])]
      have hw : 0 ≤ w u := Real.rpow_nonneg hbase _
      have bound := mul_le_mul_of_nonneg_right (Real.one_sub_sq_div_two_le_cos (x:=x*u)) hw
      change _ ≤ Real.cos (x*u)*w u
      nlinarith only [bound]
    all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _



  have spherical_cone_start (a x : ℝ) (ha : 0 ≤ a) (hx : x^2 < 2*a+3) :
      let F := (∫ u in (-1:ℝ)..1, Real.cos (x*u)*(1-u^2)^a)/(∫ u in (-1:ℝ)..1,(1-u^2)^a)
      1/2 < F ∧ F ≤ 1 := by
    let w (u : ℝ) := (1-u^2)^a
    have wc : Continuous w := (Real.continuous_rpow_const ha).comp
      (by fun_prop : Continuous (fun u : ℝ => 1-u^2))
    have cc : Continuous (fun u : ℝ => Real.cos (x*u)*w u) := by fun_prop
    have Wpos (u : ℝ) (hu : u ∈ Icc (-1:ℝ) 1) : 0 ≤ w u := by
      apply Real.rpow_nonneg
      nlinarith [mul_nonneg (sub_nonneg.mpr hu.2) (show 0 ≤ u+1 by linarith [hu.1])]
    let m := ∫ u in (-1:ℝ)..1,w u
    have hmass : 0 < m := by
      apply intervalIntegral.intervalIntegral_pos_of_pos_on (wc.intervalIntegrable _ _)
      · intro u hu
        apply Real.rpow_pos_of_pos
        nlinarith [mul_pos (sub_pos.mpr hu.2) (show 0 < u+1 by linarith [hu.1])]
      · norm_num
    let m2 := ∫ u in (-1:ℝ)..1,u^2*w u
    have hm : (2*a+3)*m2 = m := by
      simpa only [moment,w,Nat.cast_zero,zero_add,mul_zero,pow_zero,one_mul,Nat.reduceAdd,
        Nat.mul_one] using moment_recurrence a ha 0
    have h2pos : 0 < m2 := by
      by_contra! h
      linarith [mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ 2*a+3) h]
    change 1/2 < (∫ u in (-1:ℝ)..1, Real.cos (x*u)*w u)/m ∧ _ ≤ 1
    constructor
    · apply (lt_div_iff₀ hmass).mpr
      calc
        (1/2:ℝ)*m < m - x^2/2*m2 := by nlinarith [mul_pos (sub_pos.mpr hx) h2pos]
        _ ≤ _ := by
          dsimp only [m,m2]
          rw [← intervalIntegral.integral_const_mul,← intervalIntegral.integral_sub]
          · apply intervalIntegral.integral_mono_on (by norm_num) (Continuous.intervalIntegrable (by fun_prop) _ _) (cc.intervalIntegrable _ _)
            intro u hu
            nlinarith only [mul_le_mul_of_nonneg_right (Real.one_sub_sq_div_two_le_cos (x:=x*u)) (Wpos u hu)]
          all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _
    · change (∫ u in (-1:ℝ)..1, Real.cos (x*u)*w u)/m ≤ 1
      apply (div_le_one hmass).mpr
      apply intervalIntegral.integral_mono_on (by norm_num) (cc.intervalIntegrable _ _) (wc.intervalIntegrable _ _)
      intro u hu
      exact mul_le_of_le_one_left (Wpos u hu) (Real.cos_le_one _)
  let B := fun (ν x : ℝ) => ∑' n : ℕ, (-(x^2)/4)^n / ((n.factorial:ℝ)*(ascPochhammer ℝ n).eval (ν+1))
  have eq (a x : ℝ) (ha : 0 ≤ a) :
      (∫ u in (-1:ℝ)..1, Real.cos (x*u)*(1-u^2)^a)/(∫ u in (-1:ℝ)..1, (1-u^2)^a) = B (a+1/2) x := by
    simpa only [B,show a+1/2+1=a+3/2 by ring] using normalized_cosine a x ha
  refine ⟨eq,?_,?_⟩
  rotate_left
  · intro a x ha hx
    change 1/2 < B (a+1/2) x ∧ B (a+1/2) x ≤ 1
    rw [← eq a x ha]
    exact spherical_cone_start a x ha hx
  intro a x ha hx
  change 0 < B (a+1/2) x
  rw [← eq a x ha]
  apply div_pos (integral_positive_at_large_order a x ha hx)
  simpa only [moment,mul_zero,pow_zero,one_mul] using mass_positive a ha

end DaviesSpherical

open MeasureTheory Set Filter Finset
open scoped Topology BigOperators
namespace DaviesSpherical

set_option maxHeartbeats 2800000 in
theorem normalized_series_calculus :
    let B := fun (ν x : ℝ) => ∑' n : ℕ, (-(x^2)/4)^n / ((n.factorial:ℝ)*(ascPochhammer ℝ n).eval (ν+1))
    (∀ ν, B ν 0 = 1) ∧
    (∀ ν, -1 < ν → ∀ x, HasDerivAt (B ν) (-x/(2*(ν+1))*B (ν+1) x) x) ∧
    (∀ ν, -1 < ν → ∀ x, B ν x = B (ν+1) x - x^2/(4*(ν+1)*(ν+2))*B (ν+2) x) := by
  let nbessel := fun (ν x : ℝ) => ∑' n : ℕ, (-(x^2)/4)^n / ((n.factorial:ℝ)*(ascPochhammer ℝ n).eval (ν+1))
  have pochhammer_shift (c : ℝ) (n : ℕ) :
      c * (ascPochhammer ℝ n).eval (c + 1) =
        (c + n) * (ascPochhammer ℝ n).eval c := by
    calc
      _ = (ascPochhammer ℝ (n + 1)).eval c := by
        simp [ascPochhammer_succ_left, Polynomial.eval_comp]
      _ = _ := by rw [ascPochhammer_succ_eval]; ring
  let coeff (b : ℝ) (n : ℕ) : ℝ :=
    1 / ((n.factorial : ℝ) * (ascPochhammer ℝ n).eval b)

  have coeff_zero_m4 (b : ℝ) : coeff b 0 = 1 := by simp [coeff]

  have coeff_succ {b : ℝ} (hb : 0 < b) (n : ℕ) :
      coeff b (n + 1) = (1 / (b + n) / (n + 1)) * coeff b n := by
    have hp := (ascPochhammer_pos n b hb).ne'
    have hbn : b + (n : ℝ) ≠ 0 := by positivity
    have hn : (n : ℝ) + 1 ≠ 0 := by positivity
    have hf : (n.factorial : ℝ) ≠ 0 := by positivity
    simp only [coeff, ascPochhammer_succ_eval, Nat.factorial_succ, Nat.cast_mul,
      Nat.cast_add, Nat.cast_one]
    field_simp

  have summable_norm_series {b : ℝ} (hb : 0 < b) (t : ℝ) :
      Summable (fun n => ‖coeff b n * t ^ n‖) := by
    have hi : Tendsto (fun n : ℕ => 1 / (b + (n : ℝ))) atTop (𝓝 0) := by
      simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp
        (tendsto_atTop_add_const_left atTop b tendsto_natCast_atTop_atTop)
    have hq : Tendsto (fun n : ℕ => (1 / (b + n) / (n + 1)) * t) atTop (𝓝 0) := by
      simpa only [div_eq_mul_inv, one_div, one_mul, zero_mul] using
        (hi.mul (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))).mul_const t
    apply summable_of_ratio_norm_eventually_le (r := 1 / 2) (by norm_num)
    have hqn : Tendsto (fun n : ℕ => ‖(1 / (b + n) / (n + 1)) * t‖) atTop (𝓝 0) := by
      simpa using hq.norm
    filter_upwards [hqn.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 2)] with n hn
    simp only [norm_norm]
    rw [coeff_succ hb, pow_succ]
    have he : ((1 / (b + (n : ℝ)) / (n + 1)) * coeff b n) * (t ^ n * t) =
        ((1 / (b + n) / (n + 1)) * t) * (coeff b n * t ^ n) := by ring
    rw [he, norm_mul]
    exact mul_le_mul_of_nonneg_right hn.le (norm_nonneg _)

  have nbessel_zero (ν : ℝ) : nbessel ν 0 = 1 := by
    dsimp only [nbessel]
    rw [tsum_eq_single 0]
    · simp
    · intro n hn
      simp [zero_pow hn]

  let entire (b t : ℝ) : ℝ := ∑' n : ℕ, coeff b n * t ^ n

  have coeff_deriv_m4 {b : ℝ} (hb : 0 < b) (n : ℕ) :
      ((n : ℝ) + 1) * coeff b (n + 1) = 1 / b * coeff (b + 1) n := by
    have hp := (ascPochhammer_pos n (b + 1) (by linarith)).ne'
    have hn : (n : ℝ) + 1 ≠ 0 := by positivity
    have hf : (n.factorial : ℝ) ≠ 0 := by positivity
    have hb0 := hb.ne'
    simp only [coeff, ascPochhammer_succ_left, Polynomial.eval_mul,
      Polynomial.eval_comp, Polynomial.eval_X, Polynomial.eval_add, Polynomial.eval_one,
      Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    field_simp

  have entire_tail {b : ℝ} (hb : 0 < b) (t : ℝ) :
      entire b t = 1 + ∑' n : ℕ, coeff b (n + 1) * t ^ (n + 1) := by
    simpa [entire, coeff_zero_m4] using (summable_norm_series hb t).of_norm.tsum_eq_zero_add

  have hasDerivAt_entire {b : ℝ} (hb : 0 < b) (t : ℝ) :
      HasDerivAt (entire b) (1 / b * entire (b + 1) t) t := by
    let R : ℝ := |t| + 1
    have hR : 0 < R := by dsimp [R]; positivity
    let g : ℕ → ℝ → ℝ := fun n y => coeff b (n + 1) * y ^ (n + 1)
    let g' : ℕ → ℝ → ℝ := fun n y => 1 / b * coeff (b + 1) n * y ^ n
    let u : ℕ → ℝ := fun n => ‖1 / b‖ * ‖coeff (b + 1) n * R ^ n‖
    have hu : Summable u := (summable_norm_series (by linarith : 0 < b + 1) R).mul_left _
    have hd : ∀ n y, y ∈ Set.Ioo (-R) R → HasDerivAt (g n) (g' n y) y := by
      intro n y hy
      have ht : HasDerivAt (fun z : ℝ => coeff b (n + 1) * z ^ (n + 1))
          (coeff b (n + 1) * (((n + 1 : ℕ) : ℝ) * y ^ n)) y := by
        simpa only [Pi.pow_apply, id_eq, Nat.add_sub_cancel, mul_one] using
          ((hasDerivAt_id y).pow (n + 1)).const_mul (coeff b (n + 1))
      convert ht using 1
      dsimp [g']
      simp only [Nat.cast_add, Nat.cast_one]
      rw [← mul_assoc, mul_comm (coeff b (n + 1)), coeff_deriv_m4 hb]
    have hbnd : ∀ n y, y ∈ Set.Ioo (-R) R → ‖g' n y‖ ≤ u n := by
      intro n y hy
      have hyR : ‖y‖ ≤ R := by
        rw [Real.norm_eq_abs]
        exact abs_le.mpr ⟨by linarith [hy.1], hy.2.le⟩
      dsimp [g', u]
      simp only [abs_mul, abs_pow, abs_of_pos hR]
      rw [← mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      exact pow_le_pow_left₀ (abs_nonneg _) hyR n
    have h0 : (0 : ℝ) ∈ Set.Ioo (-R) R := ⟨by linarith, hR⟩
    have ht : t ∈ Set.Ioo (-R) R := by
      dsimp [R]
      constructor <;> linarith [le_abs_self t, neg_abs_le t]
    have hg0 : Summable (fun n => g n 0) := by simp [g]
    have hd := hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo (convex_Ioo (-R) R).isPreconnected
      hd hbnd h0 hg0 ht
    have he : (fun y => 1 + ∑' n, g n y) = entire b := by
      ext y
      exact (entire_tail hb y).symm
    have h := hd.const_add 1
    rw [he] at h
    convert h using 1 <;> (try rfl)
    dsimp [g', entire]
    simp_rw [mul_assoc]
    rw [tsum_mul_left]

  have nbessel_eq_entire (ν x : ℝ) :
      nbessel ν x = entire (ν + 1) (-(x ^ 2) / 4) := by
    apply tsum_congr
    intro n
    simp only [coeff, div_eq_mul_inv, mul_comm, one_mul]

  have hasDerivAt_nbessel {ν : ℝ} (hν : -1 < ν) (x : ℝ) :
      HasDerivAt (nbessel ν) (-x / (2 * (ν + 1)) * nbessel (ν + 1) x) x := by
    have hg : HasDerivAt (fun y : ℝ => -(y ^ 2) / 4) (-x / 2) x := by
      convert (((hasDerivAt_id x).pow 2).neg.div_const 4) using 1 <;> first | rfl | (simp; ring)
    have hh := (hasDerivAt_entire (by linarith : 0 < ν + 1) (-(x ^ 2) / 4)).comp x hg
    simp only [Function.comp_def] at hh
    simp_rw [← nbessel_eq_entire] at hh
    convert hh using 1 <;> (try rfl)
    rw [nbessel_eq_entire (ν + 1)]
    have hν0 : ν + 1 ≠ 0 := by linarith
    field_simp

  have coeff_lower_shift_m4 {b : ℝ} (hb : 0 < b) (n : ℕ) :
      coeff b (n + 1) = coeff (b + 1) (n + 1) +
        1 / (b * (b + 1)) * coeff (b + 2) n := by
    have hb0 := hb.ne'
    have hb1 : b + 1 ≠ 0 := by positivity
    have hp := (ascPochhammer_pos n b hb).ne'
    have hp1 := (ascPochhammer_pos n (b + 1) (by linarith)).ne'
    have hp2 := (ascPochhammer_pos n (b + 2) (by linarith)).ne'
    have hf : (n.factorial : ℝ) ≠ 0 := by positivity
    have hn : (n : ℝ) + 1 ≠ 0 := by positivity
    have hbn : b + (n : ℝ) ≠ 0 := by positivity
    have hbn1 : b + 1 + (n : ℝ) ≠ 0 := by positivity
    have hrel := pochhammer_shift (b + 1) n
    have hrepl : (ascPochhammer ℝ n).eval (b + 2) =
        ((b + 1 + n) * (ascPochhammer ℝ n).eval (b + 1)) / (b + 1) := by
      apply (eq_div_iff hb1).mpr
      simpa only [show b + 1 + 1 = b + 2 by ring, mul_comm] using hrel
    simp only [coeff, ascPochhammer_succ_left, Polynomial.eval_mul,
      Polynomial.eval_comp, Polynomial.eval_X, Polynomial.eval_add, Polynomial.eval_one,
      Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    rw [show b + 1 + 1 = b + 2 by ring, hrepl]
    field_simp
    ring

  have entire_contiguous {b : ℝ} (hb : 0 < b) (t : ℝ) :
      entire b t = entire (b + 1) t + t / (b * (b + 1)) * entire (b + 2) t := by
    rw [entire_tail hb, entire_tail (by linarith : 0 < b + 1)]
    have he : (fun n : ℕ => coeff b (n + 1) * t ^ (n + 1)) =
        (fun n => coeff (b + 1) (n + 1) * t ^ (n + 1) +
          t / (b * (b + 1)) * (coeff (b + 2) n * t ^ n)) := by
      ext n
      rw [coeff_lower_shift_m4 hb, pow_succ]
      ring
    have hs1 := (summable_nat_add_iff 1).mpr (summable_norm_series (by linarith : 0 < b + 1) t).of_norm
    have hs2 := (summable_norm_series (by linarith : 0 < b + 2) t).of_norm.mul_left
      (t / (b * (b + 1)))
    rw [he, hs1.tsum_add hs2, tsum_mul_left]
    dsimp only [entire]
    ring

  have nbessel_contiguous {ν : ℝ} (hν : -1 < ν) (x : ℝ) :
      nbessel ν x = nbessel (ν + 1) x -
        x ^ 2 / (4 * (ν + 1) * (ν + 2)) * nbessel (ν + 2) x := by
    simp_rw [nbessel_eq_entire]
    have he := entire_contiguous (by linarith : 0 < ν + 1) (-(x ^ 2) / 4)
    rw [show ν + 1 + 1 = ν + 2 by ring, show ν + 1 + 2 = ν + 2 + 1 by ring] at he
    convert he using 1
    field_simp
    ring

  exact ⟨nbessel_zero, fun _ h => hasDerivAt_nbessel h, fun _ h => nbessel_contiguous h⟩

end DaviesSpherical

namespace DaviesSpherical

theorem zeros_simple_of_order_shift (B : ℝ → ℝ → ℝ)
    (hd : ∀ ν, -1 < ν → ∀ x, HasDerivAt (B ν) (-x/(2*(ν+1))*B (ν+1) x) x)
    (hr : ∀ ν, -1 < ν → ∀ x, B ν x = B (ν+1) x - x^2/(4*(ν+1)*(ν+2))*B (ν+2) x)
    (hpos : ∀ a x : ℝ, 0 ≤ a → x^2 < 2*(2*a+3) → 0 < B (a+1/2) x)
    (ν x : ℝ) (hν : 1/2 ≤ ν) (hx : 0 < x) (hroot : B ν x = 0) :
    ∃ v ≠ 0, HasDerivAt (B ν) v x := by
  refine ⟨_,?_,hd ν (by linarith) x⟩
  intro hz
  have h1 : B (ν+1) x = 0 := (mul_eq_zero.mp hz).resolve_left
    (div_ne_zero (neg_ne_zero.mpr hx.ne') (by nlinarith))
  have vanishes (n : ℕ) : B (ν+n) x = 0 ∧ B (ν+n+1) x = 0 := by
    induction n with
    | zero => simpa using And.intro hroot h1
    | succ n ih =>
      have h := hr (ν+n) (by linarith [Nat.cast_nonneg (α:=ℝ) n]) x
      rw [ih.1,ih.2,zero_sub,zero_eq_neg] at h
      have hn : 0 < ν+(n:ℝ) := by linarith [Nat.cast_nonneg (α:=ℝ) n]
      have h2 := (mul_eq_zero.mp h).resolve_left
        (div_ne_zero (pow_ne_zero 2 hx.ne') (by positivity))
      push_cast
      constructor
      · simpa only [add_assoc] using ih.2
      · convert h2 using 2
        ring
  obtain ⟨n,hn⟩ := exists_nat_gt (x^2)
  have hp := hpos (ν+n-1/2) x (by linarith [Nat.cast_nonneg (α:=ℝ) n])
    (by nlinarith [Nat.cast_nonneg (α:=ℝ) n])
  rw [sub_add_cancel] at hp
  exact hp.ne' (vanishes n).1

end DaviesSpherical

namespace DaviesSpherical

theorem positive_before_order (B : ℝ → ℝ → ℝ)
    (hr : ∀ ν, -1 < ν → ∀ x, B ν x = B (ν+1) x - x^2/(4*(ν+1)*(ν+2))*B (ν+2) x)
    (hstart : ∀ a x : ℝ, 0 ≤ a → x^2 < 2*a+3 → 1/2 < B (a+1/2) x ∧ B (a+1/2) x ≤ 1)
    (ν x : ℝ) (hν : 1/2 ≤ ν) (hbound : x^2 ≤ (ν+1)*(ν+2)) :
    0 < B ν x := by
  let good (n : ℕ) := 0 < B (ν+n) x ∧ B (ν+n+1) x ≤ 2*B (ν+n) x
  have down (n : ℕ) (hg : good (n+1)) : good n := by
    let t := ν+n
    have hn : 0 ≤ (n:ℝ) := Nat.cast_nonneg _
    have ht : 0 < t := by dsimp [t]; linarith
    have hfactor : (ν+1)*(ν+2) ≤ (t+1)*(t+2) :=
      mul_le_mul (by dsimp [t]; linarith) (by dsimp [t]; linarith)
        (by linarith) (by linarith)
    have hq : 0 ≤ x^2/(4*(t+1)*(t+2)) := by positivity
    have hq' : x^2/(4*(t+1)*(t+2)) ≤ 1/4 := by
      apply (div_le_iff₀ (by positivity)).mpr
      linarith only [hbound.trans hfactor,show 1/4*(4*(t+1)*(t+2))=(t+1)*(t+2) by ring]
    have hg' : 0 < B (t+1) x ∧ B (t+2) x ≤ 2*B (t+1) x := by
      dsimp [good] at hg
      have eq1 : ν+((n+1:ℕ):ℝ) = t+1 := by dsimp [t]; push_cast; ring
      rw [eq1,show t+1+1=t+2 by ring] at hg
      exact hg
    have lo := mul_le_mul_of_nonneg_left hg'.2 hq
    have hi := mul_le_mul_of_nonneg_right hq' (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hg'.1.le)
    change 0 < B t x ∧ B (t+1) x ≤ 2*B t x
    rw [hr t (by linarith) x]
    constructor <;> linarith only [hg'.1,lo,hi]
  obtain ⟨N,hN⟩ := exists_nat_gt (x^2)
  have hn : 0 ≤ (N:ℝ) := Nat.cast_nonneg _
  have h0 := hstart (ν+N-1/2) x (by linarith) (by linarith)
  have h1 := hstart (ν+N+1-1/2) x (by linarith) (by linarith)
  rw [sub_add_cancel] at h0 h1
  have hgN : good N := ⟨by linarith [h0.1],by linarith [h0.1,h1.2]⟩
  have propagate (k : ℕ) : good k → good 0 := by
    induction k with
    | zero => exact id
    | succ k ih => exact fun h => ih (down k h)
  simpa only [Nat.cast_zero,add_zero] using (propagate N hgN).1

end DaviesSpherical

open Set Filter Finset
open scoped Topology
namespace DaviesSpherical

theorem enumerate_roots {f : ℝ → ℝ} {ν : ℝ} (hν : 0 ≤ ν)
    (hc : Continuous f) (hpos : ∀ x ∈ Icc 0 ν, 0 < f x)
    (hsimple : ∀ x ∈ Ioc ν (2*ν), f x = 0 → ∃ v ≠ 0, HasDerivAt f v x) :
    ∃ (n : ℕ) (j : Fin n → ℝ), Function.Injective j ∧
      (∀ i, j i ∈ Ioc ν (2*ν)) ∧
      (∀ x ∈ Icc 0 (2*ν), f x = 0 ↔ ∃ i, j i = x) ∧
      ∀ g : ℝ → ℝ, (∑ i, g (j i)) = ∑ᶠ z : {x : ℝ // x ∈ Ioc ν (2*ν) ∧ f x = 0}, g z := by
  classical
  let Z := {x : ℝ | x ∈ Ioc ν (2*ν) ∧ f x = 0}
  have eq : Z = Icc 0 (2*ν) ∩ f ⁻¹' {0} := by
    ext x
    change (_ ∧ f x = 0) ↔ _ ∧ f x = 0
    constructor
    · rintro ⟨⟨hx,hu⟩,hz⟩
      exact ⟨⟨hν.trans hx.le,hu⟩,hz⟩
    · rintro ⟨⟨hx,hu⟩,hz⟩
      refine ⟨⟨?_,hu⟩,hz⟩
      by_contra! h
      exact (hpos x ⟨hx,h⟩).ne' hz
  have compact : IsCompact Z := eq ▸ isCompact_Icc.inter_right (isClosed_singleton.preimage hc)
  have discrete : IsDiscrete Z := by
    rw [isDiscrete_iff_nhdsNE]
    intro x hx
    obtain ⟨v,hv,hd⟩ := hsimple x hx.1 hx.2
    rw [← disjoint_iff]
    apply Filter.disjoint_principal_right.mpr
    filter_upwards [hd.eventually_ne (c:=0) hv] with y hy
    exact fun hh => hy hh.2
  let _ : Fintype Z := (compact.finite discrete).fintype
  let e := (Fintype.equivFin Z).symm
  let j (i : Fin (Fintype.card Z)) : ℝ := (e i).val
  refine ⟨_,j,Subtype.val_injective.comp e.injective,fun i => (e i).property.1,?_,?_⟩
  · intro x hx
    constructor
    · intro h
      have hZ : x ∈ Z := eq ▸ ⟨hx,h⟩
      exact ⟨e.symm ⟨x,hZ⟩,congrArg Subtype.val (e.apply_symm_apply ⟨x,hZ⟩)⟩
    · rintro ⟨i,rfl⟩
      exact (e i).property.2
  · intro g
    change (∑ i, (fun z : Z => g z) (e i)) = ∑ᶠ z : Z, g z
    rw [finsum_eq_sum_of_fintype]
    exact e.sum_comp (fun z : Z => g z)
end DaviesSpherical

open Set Filter Finset
namespace DaviesSpherical

theorem sign_after_roots (U : ℝ) (S : Finset ℝ) (f : ℝ → ℝ)
    (hf : ContinuousOn f (Icc 0 U)) (h0 : 0 < f 0)
    (hS : ∀ r ∈ S, r ∈ Ioc 0 U)
    (hZ : ∀ x ∈ Icc 0 U, f x = 0 ↔ x ∈ S)
    (hsimple : ∀ r ∈ S, ∃ c ≠ 0, HasDerivAt f c r) :
    ∀ x ∈ Icc 0 U, 0 ≤ (∏ r ∈ S, (r-x)) * f x := by
  classical
  induction S using Finset.induction_on generalizing f with
  | empty =>
    intro x hx
    suffices hh : 0 ≤ f x by simpa using hh
    by_contra! hn
    obtain ⟨y,hy,he⟩ := intermediate_value_Icc' hx.1
      (hf.mono (Icc_subset_Icc_right hx.2)) (show 0 ∈ Icc (f x) (f 0) from ⟨hn.le,h0.le⟩)
    exact Finset.notMem_empty y ((hZ y ⟨hy.1,hy.2.trans hx.2⟩).mp he)
  | @insert r S hr ih =>
    have hrI := hS r (mem_insert_self _ _)
    have hrzero := (hZ r ⟨hrI.1.le,hrI.2⟩).mpr (mem_insert_self _ _)
    obtain ⟨cr,hcr,hdr⟩ := hsimple r (mem_insert_self _ _)
    let g (x : ℝ) : ℝ := -(dslope f r x)
    have decomp (x : ℝ) : f x = (r-x)*g x := by
      have e := sub_smul_dslope f r x
      simp only [smul_eq_mul,hrzero,sub_zero] at e
      dsimp only [g]
      linarith only [e,show (r-x) * -(dslope f r x) = (x-r)*dslope f r x by ring]
    have hg0 : 0 < g 0 := by
      rw [decomp 0,sub_zero] at h0
      exact pos_of_mul_pos_right h0 hrI.1.le
    have hgc : ContinuousOn g (Icc 0 U) := by
      intro y hy
      apply ContinuousWithinAt.neg
      by_cases h : y = r
      · subst y
        exact (continuousAt_dslope_same.mpr hdr.differentiableAt).continuousWithinAt
      · exact (continuousWithinAt_dslope_of_ne h).mpr (hf y hy)
    have hgz (y : ℝ) (hy : y ∈ Icc 0 U) : g y = 0 ↔ y ∈ S := by
      by_cases h : y = r
      · subst y
        simp only [g,dslope_same,hdr.deriv,neg_eq_zero,hcr,hr]
      · have hfy : f y = 0 ↔ y ∈ S := by simpa [h] using hZ y hy
        rw [decomp y,mul_eq_zero] at hfy
        simpa [sub_ne_zero.mpr (Ne.symm h)] using hfy
    have hgder (y : ℝ) (hy : y ∈ S) : ∃ c ≠ 0, HasDerivAt g c y := by
      have hyne : y ≠ r := by rintro rfl; exact hr hy
      have hyI := hS y (mem_insert_of_mem hy)
      have gy := (hgz y ⟨hyI.1.le,hyI.2⟩).mpr hy
      obtain ⟨c,hc,dy⟩ := hsimple y (mem_insert_of_mem hy)
      have dg : DifferentiableAt ℝ g y :=
        ((differentiableAt_dslope_of_ne hyne).mpr dy.differentiableAt).neg
      refine ⟨_,?_,dg.hasDerivAt⟩
      intro h
      have eq := ((hasDerivAt_const y r).sub (hasDerivAt_id y)).mul dg.hasDerivAt
      have df := eq.congr_of_eventuallyEq (Eventually.of_forall decomp)
      exact hc (by simpa [gy,h] using dy.unique df)
    have inner := ih g hgc hg0 (fun y hy => hS y (mem_insert_of_mem hy)) hgz hgder
    intro x hx
    rw [prod_insert hr,decomp x]
    have hh := mul_nonneg (sq_nonneg (r-x)) (inner x hx)
    nlinarith only [hh]

end DaviesSpherical


open Set Filter Finset
open scoped Topology

def H1 : Prop :=
  let B := fun (ν x : ℝ) => ∑' n : ℕ, (-(x^2)/4)^n / ((n.factorial:ℝ)*(ascPochhammer ℝ n).eval (ν+1))
  ∃ d₁ : ℕ, ∀ d : ℕ, d₁ ≤ d → Even d → ∀ x : ℝ, 0 < x →
    let ν := (d:ℝ)/2-1
    |B ν x| ≤ Real.Gamma (ν+1)*(2/x)^ν

def H2 : Prop :=
  let B := fun (ν x : ℝ) => ∑' n : ℕ, (-(x^2)/4)^n / ((n.factorial:ℝ)*(ascPochhammer ℝ n).eval (ν+1))
  ∀ f : ℝ → ℝ, Continuous f →
    Tendsto (fun d : ℕ =>
      let ν := (d:ℝ)/2-1
      ν⁻¹ * ∑ᶠ z : {x : ℝ // x ∈ Ioc ν (2*ν) ∧ B ν x = 0}, f (ν^2/(z:ℝ)^2))
      atTop (𝓝 (∫ t in (1/4:ℝ)..1, f t*(Real.sqrt (1-t)/(2*Real.pi*t^((3:ℝ)/2)))))


theorem main : H1 → H2 → OMA.R_Erdos704_erdos_704_variants_davies_lower_R1_H1_R1.H1 := by
  classical
  intro amp count
  let B := fun (ν x : ℝ) => ∑' n : ℕ, (-(x^2)/4)^n / ((n.factorial:ℝ)*(ascPochhammer ℝ n).eval (ν+1))
  obtain ⟨d₁,hamp⟩ := amp
  obtain ⟨hB,hpos,hstart⟩ := DaviesSpherical.spherical_integral_data
  obtain ⟨hzero,hder,hrec⟩ := DaviesSpherical.normalized_series_calculus
  have enumer (d : ℕ) : ∃ (l : ℕ) (j : Fin l → ℝ), 5 ≤ d →
      let ν := (d:ℝ)/2-1
      Function.Injective j ∧ (∀ i, j i ∈ Ioc ν (2*ν)) ∧
      (∀ x ∈ Icc 0 (2*ν), B ν x = 0 ↔ ∃ i, j i=x) ∧
      ∀ g : ℝ → ℝ, (∑ i, g (j i)) = ∑ᶠ z : {x : ℝ // x ∈ Ioc ν (2*ν) ∧ B ν x=0}, g z := by
    by_cases hd : 5 ≤ d
    · let ν : ℝ := (d:ℝ)/2-1
      have dR : 5 ≤ (d:ℝ) := by exact_mod_cast hd
      have hv : 1/2 ≤ ν := by dsimp [ν]; linarith
      have hc : Continuous (B ν) := continuous_iff_continuousAt.mpr
        (fun x => (hder ν (by linarith) x).continuousAt)
      have positive (x : ℝ) (hx : x ∈ Icc 0 ν) : 0 < B ν x := by
        apply DaviesSpherical.positive_before_order B hrec hstart ν x hv
        nlinarith [mul_nonneg (sub_nonneg.mpr hx.2) (add_nonneg hx.1 (by linarith : 0 ≤ ν))]
      have simple (x : ℝ) (hx : x ∈ Ioc ν (2*ν)) (hz : B ν x=0) :
          ∃ v ≠ 0, HasDerivAt (B ν) v x :=
        DaviesSpherical.zeros_simple_of_order_shift B hder hrec hpos ν x hv (by linarith [hx.1]) hz
      obtain ⟨l,j,h⟩ := DaviesSpherical.enumerate_roots (by linarith : 0 ≤ ν) hc positive simple
      exact ⟨l,j,fun _ => h⟩
    · exact ⟨0,Fin.elim0,fun h => (hd h).elim⟩
  choose L j hj using enumer
  refine ⟨max 5 d₁,L,j,?_,?_⟩
  swap
  · intro f hf
    apply (count f hf).congr'
    filter_upwards [eventually_ge_atTop 5] with d hd
    let ν : ℝ := (d:ℝ)/2-1
    exact congrArg (fun y : ℝ => ν⁻¹*y)
      (((hj d hd).2.2.2 (fun x : ℝ => f (ν^2/x^2))).symm)
  intro d hd heven
  have hd5 : 5 ≤ d := by omega
  have hd1 : d₁ ≤ d := by omega
  let ν : ℝ := (d:ℝ)/2-1
  let a : ℝ := ((d:ℝ)-3)/2
  have dR : 5 ≤ (d:ℝ) := by exact_mod_cast hd5
  have hν : 1/2 ≤ ν := by dsimp [ν]; linarith
  have ha : 0 ≤ a := by dsimp [a]; linarith
  have horder : a+1/2 = ν := by dsimp [a,ν]; ring
  have hrepr (x : ℝ) :
      (∫ u in (-1:ℝ)..1, Real.cos (2*Real.pi*(x/(2*Real.pi))*u)*(1-u^2)^a) /
      (∫ u in (-1:ℝ)..1, (1-u^2)^a) = B ν x := by
    rw [show 2*Real.pi*(x/(2*Real.pi))=x by field_simp]
    simpa only [horder] using hB a x ha
  obtain ⟨hinj,hrange,hroots,_⟩ := hj d hd5
  change (∀ i, ν < j d i ∧ j d i ≤ 2*ν) ∧ _ ∧ _
  refine ⟨hrange,?_,?_⟩
  · intro x hx
    change 0 ≤ (∏ i : Fin (L d), (1-x^2/(j d i)^2)) *
      ((∫ u in (-1:ℝ)..1, Real.cos (2*Real.pi*(x/(2*Real.pi))*u)*(1-u^2)^a) /
      (∫ u in (-1:ℝ)..1,(1-u^2)^a))
    rw [hrepr]
    let S := Finset.univ.image (j d)
    have hmem (r : ℝ) : r ∈ S ↔ ∃ i, j d i = r := by simp [S]
    have hSI (r : ℝ) (hr : r ∈ S) : r ∈ Ioc 0 (2*ν) := by
      obtain ⟨i,rfl⟩ := (hmem r).mp hr
      exact ⟨lt_trans (by linarith : 0 < ν) (hrange i).1,(hrange i).2⟩
    have hz (r : ℝ) (hr : r ∈ Icc 0 (2*ν)) : B ν r = 0 ↔ r ∈ S :=
      (hroots r hr).trans (hmem r).symm
    have hsimp (r : ℝ) (hr : r ∈ S) : ∃ c ≠ 0, HasDerivAt (B ν) c r := by
      have hy := hSI r hr
      exact DaviesSpherical.zeros_simple_of_order_shift B hder hrec hpos ν r hν hy.1
        ((hz r ⟨hy.1.le,hy.2⟩).mpr hr)
    have hc : Continuous (B ν) := continuous_iff_continuousAt.mpr
      (fun r => (hder ν (by linarith) r).continuousAt)
    have hinit : 0 < B ν 0 := by rw [show B ν 0 = 1 from hzero ν]; norm_num
    have nonneg := DaviesSpherical.sign_after_roots (2*ν) S (B ν) hc.continuousOn hinit hSI hz hsimp x hx
    dsimp only [S] at nonneg
    rw [Finset.prod_image hinj.injOn] at nonneg
    have fact (i : Fin (L d)) : 1-x^2/(j d i)^2=(j d i-x)*((j d i+x)/(j d i)^2) := by
      have hp : 0 < j d i := lt_trans (by linarith : 0 < ν) (hrange i).1
      field_simp
      ring
    have hp : 0 ≤ ∏ i : Fin (L d), (j d i+x)/(j d i)^2 := by
      apply Finset.prod_nonneg
      intro i _
      exact div_nonneg (add_nonneg (le_trans (by linarith : 0 ≤ ν) (hrange i).1.le) hx.1) (sq_nonneg _)
    simp_rw [fact]
    rw [Finset.prod_mul_distrib]
    linarith only [mul_nonneg nonneg hp,show (∏ i : Fin (L d), (j d i-x))*(∏ i : Fin (L d), (j d i+x)/(j d i)^2)*B ν x =
      ((∏ i : Fin (L d), (j d i-x))*B ν x)*(∏ i : Fin (L d), (j d i+x)/(j d i)^2) by ring]
  · intro x hx
    change |(∫ u in (-1:ℝ)..1, Real.cos (2*Real.pi*(x/(2*Real.pi))*u)*(1-u^2)^a) /
      (∫ u in (-1:ℝ)..1,(1-u^2)^a)| ≤ _
    rw [hrepr]
    exact hamp d hd1 heven x hx


open Set Finset
namespace DaviesSturm

theorem mesh_upper (S : Finset ℝ) (a b h : ℝ) (hh : 0 < h)
    (hS : ∀ x ∈ S, x ∈ Ioc a b) (hgap : ∀ x ∈ S, ∀ y ∈ S, x < y → h ≤ y-x) :
    S.card ≤ ⌊(b-a)/h⌋₊+1 := by
  classical
  let idx (x : ℝ) := ⌊(x-a)/h⌋₊
  have hmem (x : ℝ) (hx : x ∈ S) : idx x ∈ range (⌊(b-a)/h⌋₊+1) := by
    apply Finset.mem_range.mpr
    exact Nat.lt_succ_of_le (Nat.floor_mono (div_le_div_of_nonneg_right
      (sub_le_sub_right (hS x hx).2 _) hh.le))
  have inc (x y : ℝ) (hx : x ∈ S) (hy : y ∈ S) (hl : x < y) : idx x < idx y := by
    have hx0 : 0 ≤ (x-a)/h := div_nonneg (sub_nonneg.mpr (hS x hx).1.le) hh.le
    have hx1 := Nat.floor_le hx0
    have hg := hgap x hx y hy hl
    have h12 : (x-a)/h + 1 ≤ (y-a)/h := by
      apply (le_div_iff₀ hh).mpr
      rw [add_mul,div_mul_cancel₀ _ hh.ne',one_mul]
      linarith
    apply Nat.succ_le_iff.mp
    apply (Nat.le_floor_iff (div_nonneg (sub_nonneg.mpr (hS y hy).1.le) hh.le)).mpr
    push_cast
    dsimp [idx]
    linarith only [hx1,h12]
  have inj : (S:Set ℝ).InjOn idx := by
    intro x hx y hy he
    rcases lt_trichotomy x y with h|h|h
    · exact ((inc x y hx hy h).ne he).elim
    · exact h
    · exact ((inc y x hy hx h).ne he.symm).elim
  simpa only [card_range] using card_le_card_of_injOn idx hmem inj

theorem mesh_lower (S : Finset ℝ) (a b h : ℝ) (hab : a ≤ b) (hh : 0 < h)
    (hit : ∀ t : ℝ, a ≤ t → t+h ≤ b → ∃ z ∈ S, z ∈ Ioc t (t+h)) :
    ⌊(b-a)/h⌋₊ ≤ S.card := by
  classical
  let m := ⌊(b-a)/h⌋₊
  have ml : (m:ℝ)*h ≤ b-a :=
    (le_div_iff₀ hh).mp (Nat.floor_le (div_nonneg (sub_nonneg.mpr hab) hh.le))
  have point (i : Fin m) : ∃ z ∈ S, z ∈ Ioc (a+i.val*h) (a+i.val*h+h) := by
    apply hit
    · nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) i.val) hh.le]
    · have hn : (i.val:ℝ)+1 ≤ (m:ℝ) := by exact_mod_cast i.isLt
      nlinarith [mul_le_mul_of_nonneg_right hn hh.le]
  choose z hS hz using point
  have strict (i j : Fin m) (hij : i < j) : z i < z j := by
    have hn : (i.val:ℝ)+1 ≤ (j.val:ℝ) := by exact_mod_cast hij
    nlinarith [(hz i).2,(hz j).1,mul_le_mul_of_nonneg_right hn hh.le]
  have inj : Function.Injective z := StrictMono.injective (fun i j hij => strict i j hij)
  let f (i : Fin m) : S := ⟨z i,hS i⟩
  have hinj : Function.Injective f := fun i j he => inj (congrArg Subtype.val he)
  simpa only [Fintype.card_fin,Fintype.card_coe] using Fintype.card_le_of_injective f hinj

end DaviesSturm
open Set Filter Real
namespace DaviesSturm

private theorem hit_when_positive (y z q : ℝ → ℝ) (a b k : ℝ) (hk : 0 < k) (hab : a < b)
    (hspan : k*(b-a)=Real.pi) (hy : ∀ t ∈ Icc a b, HasDerivAt y (z t) t)
    (hz : ∀ t ∈ Icc a b, HasDerivAt z (-q t*y t) t) (hq : ∀ t ∈ Ioo a b, k^2 ≤ q t)
    (hend : 0 < y b) : ∃ t ∈ Ioc a b, y t=0 := by
  by_contra hn
  have yc : ContinuousOn y (Icc a b) := fun t ht => (hy t ht).continuousAt.continuousWithinAt
  have zc : ContinuousOn z (Icc a b) := fun t ht => (hz t ht).continuousAt.continuousWithinAt
  have ypos (x : ℝ) (hx : x ∈ Icc a b) : 0 ≤ y x := by
    by_contra! hneg
    obtain ⟨t,ht,he⟩ := intermediate_value_Icc hx.2
      (yc.mono (Icc_subset_Icc_left hx.1)) (show 0 ∈ Icc (y x) (y b) from ⟨hneg.le,hend.le⟩)
    have hxt : x < t := lt_of_le_of_ne ht.1 (fun h => hneg.ne (h ▸ he))
    exact hn ⟨t,⟨lt_of_le_of_lt hx.1 hxt,ht.2⟩,he⟩
  let s (t : ℝ) := Real.sin (k*(t-a))
  let c (t : ℝ) := Real.cos (k*(t-a))
  let W (t : ℝ) := z t*s t - y t*(k*c t)
  have Wc : ContinuousOn W (Icc a b) := by dsimp [W,s,c]; fun_prop
  have dW (t : ℝ) (ht : t ∈ Icc a b) :
      HasDerivAt W ((k^2-q t)*y t*s t) t := by
    have dt : HasDerivAt (fun u : ℝ => k*(u-a)) k t := by
      simpa using ((hasDerivAt_id t).sub_const a).const_mul k
    convert ((hz t ht).mul dt.sin).sub ((hy t ht).mul (dt.cos.const_mul k)) using 1
    all_goals first | rfl | (dsimp [s]; ring)
  have mon : AntitoneOn W (Icc a b) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b) Wc
      (fun t ht => (dW t (interior_subset ht)).hasDerivWithinAt)
    intro t ht
    rw [interior_Icc] at ht
    have harg0 : 0 ≤ k*(t-a) := mul_nonneg hk.le (sub_nonneg.mpr ht.1.le)
    have hargπ : k*(t-a) ≤ Real.pi := hspan ▸ mul_le_mul_of_nonneg_left (sub_le_sub_right ht.2.le _) hk.le
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (hq t ht)) (ypos t ⟨ht.1.le,ht.2.le⟩)) (Real.sin_nonneg_of_nonneg_of_le_pi harg0 hargπ)
  have hh := mon (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le) hab.le
  dsimp [W,s,c] at hh
  rw [sub_self,mul_zero,Real.sin_zero,Real.cos_zero,hspan,Real.sin_pi,Real.cos_pi] at hh
  nlinarith [mul_pos hend hk,mul_nonneg (ypos a ⟨le_rfl,hab.le⟩) hk.le]

theorem zero_in_window (y z q : ℝ → ℝ) (a b k : ℝ) (hk : 0 < k) (hab : a < b)
    (hspan : k*(b-a)=Real.pi) (hy : ∀ t ∈ Icc a b, HasDerivAt y (z t) t)
    (hz : ∀ t ∈ Icc a b, HasDerivAt z (-q t*y t) t) (hq : ∀ t ∈ Ioo a b, k^2 ≤ q t) :
    ∃ t ∈ Ioc a b, y t=0 := by
  rcases lt_trichotomy 0 (y b) with hp|he|hn
  · exact hit_when_positive y z q a b k hk hab hspan hy hz hq hp
  · exact ⟨b,⟨hab,le_rfl⟩,he.symm⟩
  · obtain ⟨t,ht,he⟩ := hit_when_positive (fun t => -y t) (fun t => -z t) q a b k hk hab hspan
      (fun t ht => (hy t ht).neg)
      (fun t ht => by convert (hz t ht).neg using 1 <;> first | rfl | ring)
      hq (neg_pos.mpr hn)
    exact ⟨t,ht,neg_eq_zero.mp he⟩

end DaviesSturm
open Set Filter Real
namespace DaviesSturm

theorem gap_between_zeros (y z q : ℝ → ℝ) (a b k : ℝ) (hk : 0 < k) (hab : a < b)
    (hy : ∀ t ∈ Icc a b, HasDerivAt y (z t) t)
    (hz : ∀ t ∈ Icc a b, HasDerivAt z (-q t*y t) t)
    (hq : ∀ t ∈ Ioo a b, q t ≤ k^2) (ha : y a=0) (hb : y b=0) (hn : z a ≠ 0) :
    Real.pi ≤ k*(b-a) := by
  by_contra! small
  let θ (t : ℝ) := k*(t-(a+b)/2)
  let h (t : ℝ) := k*Real.tan (θ t)
  let E (t : ℝ) := y t*z t+h t*(y t)^2
  let D (t : ℝ) := (z t+h t*y t)^2+(k^2-q t)*(y t)^2
  have dE (t : ℝ) (ht : t ∈ Icc a b) : HasDerivAt E (D t) t := by
    have mid : θ t ∈ Ioo (-(Real.pi/2)) (Real.pi/2) := by
      dsimp [θ]
      constructor <;> nlinarith [mul_nonneg hk.le (sub_nonneg.mpr ht.1),mul_nonneg hk.le (sub_nonneg.mpr ht.2)]
    have hc := (Real.cos_pos_of_mem_Ioo mid).ne'
    have dθ : HasDerivAt θ k t := by simpa [θ] using ((hasDerivAt_id t).sub_const ((a+b)/2)).const_mul k
    have dh : HasDerivAt h (k^2+(h t)^2) t := by
      convert (((Real.hasDerivAt_tan hc).comp t dθ).const_mul k) using 1
      all_goals first | rfl | skip
      have hh : 1/(Real.cos (θ t))^2 = 1+(Real.tan (θ t))^2 :=
        (div_eq_iff (pow_ne_zero 2 hc)).mpr (Real.one_add_tan_sq_mul_cos_sq_eq_one hc).symm
      rw [hh]
      dsimp [h]
      ring
    convert ((hy t ht).mul (hz t ht)).add (dh.mul ((hy t ht).pow 2)) using 1
    all_goals first | rfl | (dsimp [D]; norm_num; ring)
  have mon : MonotoneOn E (Icc a b) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b)
      (fun t ht => (dE t ht).continuousAt.continuousWithinAt)
      (fun t ht => (dE t (interior_subset ht)).hasDerivWithinAt)
    intro t ht
    rw [interior_Icc] at ht
    exact add_nonneg (sq_nonneg _) (mul_nonneg (sub_nonneg.mpr (hq t ht)) (sq_nonneg _))
  have al : a ∈ Icc a b := left_mem_Icc.mpr hab.le
  have bl : b ∈ Icc a b := right_mem_Icc.mpr hab.le
  have Ea : E a=0 := by simp [E,ha]
  have Eb : E b=0 := by simp [E,hb]
  have constant (t : ℝ) (ht : t ∈ Icc a b) : E t=0 := by
    have lo := mon al ht ht.1
    have hi := mon ht bl ht.2
    rw [Ea] at lo
    rw [Eb] at hi
    exact le_antisymm hi lo
  have dz : HasDerivWithinAt E 0 (Icc a b) a :=
    (hasDerivWithinAt_const a (Icc a b) (0:ℝ)).congr_of_mem constant al
  have uq := uniqueDiffOn_Icc hab _ al
  have zero := ((dE a al).hasDerivWithinAt.derivWithin uq).symm.trans (dz.derivWithin uq)
  simp [D,ha,hn] at zero

end DaviesSturm

open Set Finset
namespace DaviesSturm

theorem ode_count_bounds (S : Finset ℝ) (y z q : ℝ → ℝ) (a b k K : ℝ)
    (hk : 0 < k) (hK : 0 < K) (hab : a ≤ b)
    (hy : ∀ t ∈ Icc a b, HasDerivAt y (z t) t)
    (hz : ∀ t ∈ Icc a b, HasDerivAt z (-q t*y t) t)
    (hq : ∀ t ∈ Ioo a b, k^2 ≤ q t ∧ q t ≤ K^2)
    (hS : ∀ t, t ∈ S ↔ t ∈ Ioc a b ∧ y t=0)
    (hs : ∀ t ∈ S, z t ≠ 0) :
    ⌊(b-a)/(Real.pi/k)⌋₊ ≤ S.card ∧ S.card ≤ ⌊(b-a)/(Real.pi/K)⌋₊+1 := by
  have hl : 0 < Real.pi/k := div_pos Real.pi_pos hk
  have hU : 0 < Real.pi/K := div_pos Real.pi_pos hK
  constructor
  · apply mesh_lower S a b (Real.pi/k) hab hl
    intro t ht hb
    let c := t+Real.pi/k
    have htc : t < c := by dsimp [c]; linarith
    have hbc : c ≤ b := hb
    have sub : Icc t c ⊆ Icc a b := Icc_subset_Icc ht hb
    have qsub (u : ℝ) (hu : u ∈ Ioo t c) : k^2 ≤ q u :=
      (hq u ⟨lt_of_le_of_lt ht hu.1,lt_of_lt_of_le hu.2 hbc⟩).1
    obtain ⟨x,hx,he⟩ := zero_in_window y z q t c k hk htc
      (by dsimp [c]; field_simp; ring) (fun u hu => hy u (sub hu)) (fun u hu => hz u (sub hu)) qsub
    exact ⟨x,(hS x).mpr ⟨⟨lt_of_le_of_lt ht hx.1,hx.2.trans hbc⟩,he⟩,hx⟩
  · apply mesh_upper S a b (Real.pi/K) hU (fun x hx => ((hS x).mp hx).1)
    intro x hx v hv hxv
    obtain ⟨hxa,hxz⟩ := (hS x).mp hx
    obtain ⟨hvb,hvz⟩ := (hS v).mp hv
    have sub : Icc x v ⊆ Icc a b := Icc_subset_Icc hxa.1.le hvb.2
    apply (div_le_iff₀ hK).mpr
    rw [mul_comm]
    exact gap_between_zeros y z q x v K hK hxv (fun u hu => hy u (sub hu)) (fun u hu => hz u (sub hu))
      (fun u hu => (hq u ⟨hxa.1.trans hu.1,lt_of_lt_of_le hu.2 hvb.2⟩).2) hxz hvz (hs x hx)

end DaviesSturm

open Set Finset Real
namespace DaviesSturm

theorem local_density (ν a b : ℝ) (hν : 1 ≤ ν) (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ 2)
    (S : Finset ℝ) (y z : ℝ → ℝ)
    (hy : ∀ t ∈ Icc (ν*a) (ν*b), HasDerivAt y (z t) t)
    (hz : ∀ t ∈ Icc (ν*a) (ν*b), HasDerivAt z (-(1-(ν^2-1/4)/t^2)*y t) t)
    (hS : ∀ t, t ∈ S ↔ t ∈ Ioc (ν*a) (ν*b) ∧ y t=0)
    (hs : ∀ t ∈ S, z t ≠ 0) :
    (b-a)*(Real.sqrt (1-1/a^2)/Real.pi)-1/ν ≤ (S.card:ℝ)/ν ∧
    (S.card:ℝ)/ν ≤ (b-a)*(Real.sqrt (1-1/b^2)/Real.pi)+2/ν := by
  let c := ν^2-1/4
  let q (t : ℝ) := 1-c/t^2
  have vpos : 0 < ν := by linarith
  have apos : 0 < a := by linarith
  have bpos : 0 < b := apos.trans_le hab
  have cp : 0 ≤ c := by dsimp [c]; nlinarith [mul_nonneg (by linarith : 0 ≤ ν-1) (by linarith : 0 ≤ ν+1)]
  have qpos (t : ℝ) (ht : ν ≤ t) : 0 < q t := by
    have htpos := vpos.trans_le ht
    have hsq : ν^2 ≤ t^2 := by gcongr
    dsimp [q]
    apply sub_pos.mpr
    apply (div_lt_one (sq_pos_of_pos htpos)).mpr
    dsimp [c]
    linarith
  have qm {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) : q s ≤ q t := by
    apply sub_le_sub_left
    exact div_le_div_of_nonneg_left cp (sq_pos_of_pos hs) (by gcongr)
  have va : ν ≤ ν*a := by nlinarith [mul_nonneg vpos.le (by linarith : 0 ≤ a-1)]
  have ab : ν*a ≤ ν*b := mul_le_mul_of_nonneg_left hab vpos.le
  let k := Real.sqrt (q (ν*a))
  let K := Real.sqrt (q (ν*b))
  have kp : 0 < k := Real.sqrt_pos.mpr (qpos _ va)
  have Kp : 0 < K := Real.sqrt_pos.mpr (qpos _ (va.trans ab))
  have kk : k^2=q (ν*a) := Real.sq_sqrt (qpos _ va).le
  have KK : K^2=q (ν*b) := Real.sq_sqrt (qpos _ (va.trans ab)).le
  have bounds := ode_count_bounds S y z q (ν*a) (ν*b) k K kp Kp ab hy hz
    (fun t ht => ⟨kk ▸ qm (vpos.trans_le va) ht.1.le,KK ▸ qm (lt_trans (vpos.trans_le va) ht.1) ht.2.le⟩) hS hs
  have qid (r : ℝ) (hr : 0 < r) : q (ν*r) = 1-1/r^2+1/(4*ν^2*r^2) := by
    dsimp [q,c]; field_simp; ring
  have nonneg (r : ℝ) (hr : 1 ≤ r) : 0 ≤ 1-1/r^2 := by
    apply sub_nonneg.mpr
    apply (div_le_one (sq_pos_of_pos (by linarith : 0 < r))).mpr
    nlinarith [mul_nonneg (by linarith : 0 ≤ r-1) (by linarith : 0 ≤ r+1)]
  have hb1 : 1 ≤ b := ha.trans hab
  have L : Real.sqrt (1-1/a^2) ≤ k := by
    apply Real.sqrt_le_sqrt
    rw [qid a apos]; exact le_add_of_nonneg_right (by positivity)
  have R : K ≤ Real.sqrt (1-1/b^2)+1/(2*ν) := by
    have e := Real.sq_sqrt (nonneg b hb1)
    have hh : 1/(4*ν^2*b^2) ≤ 1/(4*ν^2) := by
      apply one_div_le_one_div_of_le (by positivity)
      nlinarith [mul_nonneg (by positivity : 0 ≤ 4*ν^2) (show 0 ≤ b^2-1 by nlinarith [mul_self_le_mul_self (by norm_num : (0:ℝ)≤1) hb1])]
    rw [qid b bpos] at KK
    have t : (1/(2*ν))^2 = 1/(4*ν^2) := by ring
    apply (sq_le_sq₀ Kp.le (by positivity)).mp
    rw [add_sq,KK,e,t]
    linarith only [hh,mul_nonneg (Real.sqrt_nonneg (1-1/b^2)) (by positivity : 0 ≤ 1/(2*ν)),
      show 2*Real.sqrt (1-1/b^2)*(1/(2*ν))=2*(Real.sqrt (1-1/b^2)*(1/(2*ν))) by ring]
  have fL := Nat.lt_floor_add_one ((ν*b-ν*a)/(Real.pi/k))
  have fU := Nat.floor_le (div_nonneg (sub_nonneg.mpr ab) (div_pos Real.pi_pos Kp).le)
  have bL : ((⌊(ν*b-ν*a)/(Real.pi/k)⌋₊:ℕ):ℝ) ≤ S.card := by exact_mod_cast bounds.1
  have bU : (S.card:ℝ) ≤ (⌊(ν*b-ν*a)/(Real.pi/K)⌋₊:ℕ)+1 := by exact_mod_cast bounds.2
  have alg (t : ℝ) : (ν*b-ν*a)/(Real.pi/t) = ν*(b-a)*t/Real.pi := by rw [div_div_eq_mul_div]; ring
  rw [alg] at fL fU bL bU
  constructor
  · apply (le_div_iff₀ vpos).mpr
    have comp := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left L (mul_nonneg vpos.le (sub_nonneg.mpr hab))) Real.pi_pos.le
    calc
      _ = ν*(b-a)*Real.sqrt (1-1/a^2)/Real.pi-1  := by field_simp
      _ ≤ _ := by linarith
  · apply (div_le_iff₀ vpos).mpr
    have comp := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left R (mul_nonneg vpos.le (sub_nonneg.mpr hab))) Real.pi_pos.le
    have tiny : (b-a)/(2*Real.pi) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith [Real.pi_gt_three])
    calc
      _ ≤ ν*(b-a)*(Real.sqrt (1-1/b^2)+1/(2*ν))/Real.pi+1 := by linarith
      _ = ν*(b-a)*Real.sqrt (1-1/b^2)/Real.pi+(b-a)/(2*Real.pi)+1  := by field_simp
      _ ≤ ((b-a)*(Real.sqrt (1-1/b^2)/Real.pi)+2/ν)*ν := by
        rw [add_mul,div_mul_cancel₀ _ vpos.ne']
        linarith only [tiny,show (b-a)*(Real.sqrt (1-1/b^2)/Real.pi)*ν=ν*(b-a)*Real.sqrt (1-1/b^2)/Real.pi by ring]

end DaviesSturm

namespace DaviesSturm

theorem bessel_wave (B : ℝ → ℝ → ℝ)
    (hd : ∀ ν, -1 < ν → ∀ x, HasDerivAt (B ν) (-x/(2*(ν+1))*B (ν+1) x) x)
    (hr : ∀ ν, -1 < ν → ∀ x, B ν x = B (ν+1) x - x^2/(4*(ν+1)*(ν+2))*B (ν+2) x)
    (ν : ℝ) (hν : 1/2 ≤ ν) :
    let y (x : ℝ) := x^(ν+1/2)*B ν x
    ∃ z : ℝ → ℝ, (∀ x : ℝ, 0 < x → HasDerivAt y (z x) x) ∧
      (∀ x : ℝ, 0 < x → HasDerivAt z (-(1-(ν^2-1/4)/x^2)*y x) x) := by
  let m := ν+1/2
  let u := B ν
  let v (x : ℝ) := -x/(2*(ν+1))*B (ν+1) x
  have hu (x : ℝ) : HasDerivAt u (v x) x := hd ν (by linarith) x
  have hv (x : ℝ) (hx : 0 < x) : HasDerivAt v (-(2*ν+1)/x * v x - u x) x := by
    have ht := (((hasDerivAt_id x).neg.div_const (2*(ν+1))).mul (hd (ν+1) (by linarith) x))
    have hν1 : ν+1 ≠ 0 := by linarith
    have hν2 : ν+2 ≠ 0 := by linarith
    convert ht using 1
    all_goals first | rfl | skip
    dsimp only [v,u,Pi.neg_apply,id_eq]
    rw [hr ν (by linarith) x,show ν+1+1=ν+2 by ring]
    field_simp [hx.ne',hν1,hν2]
    ring
  let w (x : ℝ) := x^m
  have hw (x : ℝ) (hx : 0 < x) : HasDerivAt w (w x*(m/x)) x := by
    convert Real.hasDerivAt_rpow_const (p:=m) (Or.inl hx.ne') using 1
    dsimp [w]
    rw [Real.rpow_sub hx,Real.rpow_one]
    ring
  let z (x : ℝ) := w x*(m/x*u x+v x)
  refine ⟨z,?_,?_⟩
  · intro x hx
    convert (hw x hx).mul (hu x) using 1
    all_goals first | rfl | (dsimp only [z]; ring)
  · intro x hx
    have dm : HasDerivAt (fun t : ℝ => m/t) (-m/x^2) x := by
      convert (hasDerivAt_const x m).div (hasDerivAt_id x) hx.ne' using 1
      all_goals first | rfl | simp
    convert (hw x hx).mul (((dm.mul (hu x)).add (hv x hx))) using 1
    all_goals first | rfl | skip
    change -(1-(ν^2-1/4)/x^2)*(w x*u x) =
      w x*(m/x)*(m/x*u x+v x)+w x*((-m/x^2*u x+m/x*v x)+(-(2*ν+1)/x*v x-u x))
    dsimp only [m]
    field_simp [hx.ne']
    ring

end DaviesSturm

open Set Finset Real
namespace DaviesSturm

theorem bessel_local_density (B : ℝ → ℝ → ℝ)
    (hd : ∀ ν, -1 < ν → ∀ x, HasDerivAt (B ν) (-x/(2*(ν+1))*B (ν+1) x) x)
    (hr : ∀ ν, -1 < ν → ∀ x, B ν x = B (ν+1) x - x^2/(4*(ν+1)*(ν+2))*B (ν+2) x)
    (ν a b : ℝ) (hν : 1 ≤ ν) (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ 2)
    (S : Finset ℝ) (hS : ∀ t, t ∈ S ↔ t ∈ Ioc (ν*a) (ν*b) ∧ B ν t=0)
    (hs : ∀ t ∈ S, ∃ c ≠ 0, HasDerivAt (B ν) c t) :
    (b-a)*(Real.sqrt (1-1/a^2)/Real.pi)-1/ν ≤ (S.card:ℝ)/ν ∧
    (S.card:ℝ)/ν ≤ (b-a)*(Real.sqrt (1-1/b^2)/Real.pi)+2/ν := by
  let m := ν+1/2
  let y (x : ℝ) := x^m*B ν x
  obtain ⟨z,hy,hz⟩ := bessel_wave B hd hr ν (by linarith)
  have hA : 0 < ν*a := mul_pos (by linarith) (by linarith)
  have vanish (t : ℝ) (ht : 0 < t) : y t=0 ↔ B ν t=0 := by
    simp [y,(Real.rpow_pos_of_pos ht m).ne']
  apply local_density ν a b hν ha hab hb S y z (fun t ht => hy t (hA.trans_le ht.1))
    (fun t ht => hz t (hA.trans_le ht.1))
  · intro t
    rw [hS]
    exact and_congr_right (fun h => (vanish t (hA.trans h.1)).symm)
  · intro t hmem
    obtain ⟨c,hn,hc⟩ := hs t hmem
    obtain ⟨ht,he⟩ := (hS t).mp hmem
    have hp := hA.trans ht.1
    have d := (Real.hasDerivAt_rpow_const (p:=m) (Or.inl hp.ne')).mul hc
    have eq := (hy t hp).unique d
    rw [eq]
    simpa [he] using mul_ne_zero (Real.rpow_pos_of_pos hp m).ne' hn

end DaviesSturm

open Set Finset MeasureTheory
namespace DaviesSturm

theorem cell_bound (W : Finset ℝ) (a b v M e : ℝ) (g r : ℝ → ℝ)
    (hab : a ≤ b) (hv : 0 < v) (hM : 1 ≤ M) (he : 0 ≤ e) (he1 : e ≤ 1)
    (hg : ContinuousOn g (Icc a b)) (hr : ContinuousOn r (Icc a b))
    (hgM : |g a| ≤ M) (hrM : ∀ x ∈ Icc a b, |r x| ≤ M)
    (hgvar : ∀ x ∈ Icc a b, |g x-g a| ≤ e)
    (hrvar : ∀ x ∈ Icc a b, |r x-r a| ≤ e)
    (hW : ∀ x ∈ W, x ∈ Icc a b)
    (low : (b-a)*r a-1/v ≤ W.card/v)
    (up : (W.card:ℝ)/v ≤ (b-a)*r b+2/v) :
    |(∑ x ∈ W,g x)/v - ∫ x in a..b, g x*r x| ≤ 4*M*e*(b-a)+4*M/v := by
  let l := b-a
  let mass : ℝ := W.card/v
  have hl : 0 ≤ l := sub_nonneg.mpr hab
  have hM0 : 0 ≤ M := by linarith
  have hb := Set.right_mem_Icc.mpr hab
  have upper : mass ≤ l*M+2/v := up.trans (by
    gcongr; exact (le_abs_self _).trans (hrM b hb))
  have md : |mass-l*r a| ≤ l*e+2/v := by
    apply abs_le.mpr
    have heps := mul_nonneg hl he
    have hro := (abs_le.mp (hrvar b hb)).2
    have hm := mul_le_mul_of_nonneg_left hro hl
    change l*r a-1/v ≤ mass at low
    change mass ≤ l*r b+2/v at up
    have hd : 1/v ≤ 2/v := div_le_div_of_nonneg_right (by norm_num) hv.le
    constructor <;> nlinarith only [low,up,hm,heps,hd]
  have sample : |(∑ x ∈ W,g x)/v - g a*mass| ≤ e*mass := by
    have hi := (Finset.abs_sum_le_sum_abs (s:=W) (f:=fun x => g x-g a)).trans
      (Finset.sum_le_sum (s:=W) (fun x hx => hgvar x (hW x hx)))
    simp only [sum_sub_distrib,sum_const,nsmul_eq_mul] at hi
    dsimp [mass]
    rw [show (∑ x ∈ W,g x)/v - g a*(W.card/v) = ((∑ x ∈ W,g x) - W.card*g a)/v by ring,
      abs_div,abs_of_pos hv]
    exact (div_le_div_of_nonneg_right hi hv.le).trans_eq (by ring)
  have middle := (abs_mul (g a) (mass-l*r a)).le.trans (mul_le_mul hgM md (abs_nonneg _) hM0)
  have hpoint (x : ℝ) (hx : x ∈ Icc a b) : |g x*r x-g a*r a| ≤ 2*M*e := by
    have a1 := mul_le_mul (hgvar x hx) (hrM x hx) (abs_nonneg _) he
    have a2 := mul_le_mul hgM (hrvar x hx) (abs_nonneg _) hM0
    calc
      _ = |(g x-g a)*r x+g a*(r x-r a)| := by congr 1; ring
      _ ≤ _ := abs_add_le _ _
      _ ≤ _ := by rw [abs_mul,abs_mul]; linarith
  have integ : |(∫ x in a..b,g x*r x)-l*(g a*r a)| ≤ l*(2*M*e) := by
    have hi : IntervalIntegrable (fun x => g x*r x) volume a b := (hg.mul hr).intervalIntegrable_of_Icc hab
    rw [show l*(g a*r a) = ∫ _x in a..b, g a*r a by simp [l]; ring,← intervalIntegral.integral_sub hi intervalIntegrable_const]
    have hneg : ∀ x ∈ Icc a b, -(2*M*e) ≤ g x*r x - g a*r a := fun x hx => (abs_le.mp (hpoint x hx)).1
    have hpos : ∀ x ∈ Icc a b, g x*r x - g a*r a ≤ 2*M*e := fun x hx => (abs_le.mp (hpoint x hx)).2
    have hj := hi.sub (intervalIntegrable_const (c:=g a*r a))
    have h1 := intervalIntegral.integral_mono_on hab intervalIntegrable_const hj hneg
    have h2 := intervalIntegral.integral_mono_on hab hj intervalIntegrable_const hpos
    simp only [intervalIntegral.integral_const,smul_eq_mul,mul_neg] at h1 h2
    exact abs_le.mpr ⟨h1,h2⟩
  have hE := mul_le_mul_of_nonneg_left upper he
  have h2M : 2*e/v ≤ 2*M/v := by gcongr; linarith
  have tri : |(∑ x ∈ W,g x)/v - ∫ x in a..b, g x*r x| ≤
      |(∑ x ∈ W,g x)/v-g a*mass| + |g a*(mass-l*r a)| + |(∫ x in a..b,g x*r x)-l*(g a*r a)| := by
    have h := abs_sub_le ((∑ x ∈ W,g x)/v) (g a*mass) (∫ x in a..b,g x*r x)
    have h' := abs_sub_le (g a*mass) (l*(g a*r a)) (∫ x in a..b,g x*r x)
    rw [abs_sub_comm (l*(g a*r a))] at h'
    rw [show g a*mass-l*(g a*r a)=g a*(mass-l*r a) by ring] at h'
    linarith only [h,h']
  change _ ≤ 4*M*e*l+4*M/v
  calc
    _ ≤ _ := tri
    _ ≤ e*mass + M*(l*e+2/v) + l*(2*M*e) := by linarith only [sample,middle,integ]
    _ ≤ e*(l*M+2/v) + M*(l*e+2/v) + l*(2*M*e) := by linarith only [hE]
    _ = 4*M*e*l + 2*e/v + 2*M/v := by ring
    _ ≤ _ := by linarith only [h2M,show 4*M/v = 2*M/v+2*M/v by ring]

end DaviesSturm

open Set Finset MeasureTheory
namespace DaviesSturm

theorem mesh_bound (S : Finset ℝ) (v M e : ℝ) (g r : ℝ → ℝ)
    (hv : 0 < v) (hM : 1 ≤ M) (he : 0 ≤ e) (he1 : e ≤ 1)
    (hg : ContinuousOn g (Set.Icc 1 2)) (hr : ContinuousOn r (Set.Icc 1 2))
    (hgM : ∀ x ∈ Set.Icc 1 2, |g x| ≤ M) (hrM : ∀ x ∈ Set.Icc 1 2, |r x| ≤ M)
    (N : ℕ) (hN : 0 < N)
    (hvar : ∀ x ∈ Set.Icc 1 2, ∀ y ∈ Set.Icc 1 2, |x-y| ≤ 1/(N:ℝ) →
      |g x-g y| ≤ e ∧ |r x-r y| ≤ e)
    (hS : ∀ x ∈ S, x ∈ Set.Ioc 1 2)
    (counts : ∀ a b : ℝ, 1 ≤ a → a ≤ b → b ≤ 2 →
      let W := S.filter (fun x => a < x ∧ x ≤ b)
      (b-a)*r a-1/v ≤ (W.card:ℝ)/v ∧ (W.card:ℝ)/v ≤ (b-a)*r b+2/v) :
    |(∑ x ∈ S,g x)/v - ∫ x in (1:ℝ)..2, g x*r x| ≤ 4*M*e + 4*M*N/v := by
  classical
  let u (i : ℕ) : ℝ := 1 + i/(N:ℝ)
  let P (i : ℕ) := S.filter (fun x => x ≤ u i)
  have hNR : (0:ℝ) < N := by exact_mod_cast hN
  have u0 : u 0 = 1 := by simp [u]
  have uN : u N = 2 := by simp [u,hNR.ne']; norm_num
  have um (i j : ℕ) (hij : i ≤ j) : u i ≤ u j := by
    dsimp [u]; gcongr
  have ud (i : ℕ) : u (i+1)-u i = 1/(N:ℝ) := by simp [u]; ring
  have u1 (i : ℕ) : 1 ≤ u i := u0 ▸ um 0 i (Nat.zero_le _)
  have u2 (i : ℕ) (hi : i ≤ N) : u i ≤ 2 := uN ▸ um i N hi
  have accum (i : ℕ) (hi : i ≤ N) :
      |(∑ x ∈ P i,g x)/v - ∫ x in (1:ℝ)..u i,g x*r x| ≤
        4*M*e*(u i-1) + 4*M*i/v := by
    induction i with
    | zero =>
      have emp : P 0 = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro x hx
        obtain ⟨h,hh⟩ := Finset.mem_filter.mp hx
        exact (hS x h).1.not_ge (u0 ▸ hh)
      simp [emp,u0]
    | succ i ih =>
      have ai := u1 i
      have ab := um i (i+1) (by omega)
      have bt := u2 (i+1) hi
      have ai' : u i ∈ Set.Icc (1:ℝ) 2 := ⟨ai,ab.trans bt⟩
      have sub : Set.Icc (u i) (u (i+1)) ⊆ Set.Icc (1:ℝ) 2 :=
        fun _ hx => ⟨ai.trans hx.1,hx.2.trans bt⟩
      let W := S.filter (fun x => u i < x ∧ x ≤ u (i+1))
      have prop (x : ℝ) (hx : x ∈ Set.Icc (u i) (u (i+1))) :
          |g x-g (u i)| ≤ e ∧ |r x-r (u i)| ≤ e := by
        apply hvar x (sub hx) (u i) ai'
        rw [abs_of_nonneg (sub_nonneg.mpr hx.1), ← ud i]
        linarith [hx.2]
      have c := counts (u i) (u (i+1)) ai ab bt
      have hcell := cell_bound W (u i) (u (i+1)) v M e g r ab hv hM he he1
        (hg.mono sub) (hr.mono sub) (hgM _ ai') (fun x hx => hrM x (sub hx))
        (fun x hx => (prop x hx).1) (fun x hx => (prop x hx).2)
        (fun x hx => ⟨(Finset.mem_filter.mp hx).2.1.le,(Finset.mem_filter.mp hx).2.2⟩)
        c.1 c.2
      have split : P (i+1) = P i ∪ W := by
        ext x
        simp only [P,W,Finset.mem_filter,Finset.mem_union]
        constructor
        · rintro ⟨hs,hx⟩
          rcases le_or_gt x (u i) with h|h
          · exact Or.inl ⟨hs,h⟩
          · exact Or.inr ⟨hs,h,hx⟩
        · rintro (⟨hs,h⟩|⟨hs,_,h⟩)
          exact ⟨hs,h.trans ab⟩
          exact ⟨hs,h⟩
      have dis : Disjoint (P i) W := Finset.disjoint_left.mpr (fun _ h₁ h₂ =>
        (Finset.mem_filter.mp h₂).2.1.not_ge (Finset.mem_filter.mp h₁).2)
      have i₁ := (hg.mul hr).mono (Set.Icc_subset_Icc (le_refl _) ai'.2)
      have j := intervalIntegral.integral_add_adjacent_intervals (μ:=volume)
        (i₁.intervalIntegrable_of_Icc ai) (((hg.mul hr).mono sub).intervalIntegrable_of_Icc ab)
      simp only [Pi.mul_apply] at j
      have prv := ih (by omega)
      rw [split,Finset.sum_union dis,← j,add_div,add_sub_add_comm]
      refine (abs_add_le _ _).trans ?_
      push_cast
      nlinarith only [hcell,prv,show 4*M*((i:ℝ)+1)/v=4*M*i/v+4*M/v by ring]
  have endset : P N = S := by
    ext x
    simp only [P,Finset.mem_filter,uN,and_iff_left_iff_imp]
    exact fun h => (hS x h).2
  have h := accum N (le_refl _)
  rw [endset,uN] at h
  norm_num at h
  exact h

end DaviesSturm

open Filter Set Finset MeasureTheory
open scoped Topology
namespace DaviesSturm

theorem weak_of_counts (g r : ℝ → ℝ)
    (hg : ContinuousOn g (Set.Icc 1 2)) (hr : ContinuousOn r (Set.Icc 1 2))
    (F : ℕ → ℝ)
    (data : ∀ d : ℕ, 5 ≤ d →
      let v := (d:ℝ)/2-1
      ∃ S : Finset ℝ, F d = (∑ x ∈ S,g x)/v ∧
        (∀ x ∈ S,x ∈ Set.Ioc 1 2) ∧
        ∀ a b : ℝ, 1 ≤ a → a ≤ b → b ≤ 2 →
          let W := S.filter (fun x => a < x ∧ x ≤ b)
          (b-a)*r a-1/v ≤ (W.card:ℝ)/v ∧ (W.card:ℝ)/v ≤ (b-a)*r b+2/v) :
    Tendsto F atTop (𝓝 (∫ x in (1:ℝ)..2,g x*r x)) := by
  obtain ⟨G,hG⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  obtain ⟨R,hR⟩ := isCompact_Icc.exists_bound_of_continuousOn hr
  let M := max 1 (max G R)
  have hM : 1 ≤ M := le_max_left _ _
  have hMp : 0 < M := by linarith
  have hgM (x : ℝ) (hx : x ∈ Set.Icc (1:ℝ) 2) : |g x| ≤ M :=
    (hG x hx).trans ((le_max_left G R).trans (le_max_right _ _))
  have hrM (x : ℝ) (hx : x ∈ Set.Icc (1:ℝ) 2) : |r x| ≤ M :=
    (hR x hx).trans ((le_max_right G R).trans (le_max_right _ _))
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  let e := min 1 (ε/(16*M))
  have he : 0 < e := lt_min (by norm_num) (by positivity)
  have e1 : e ≤ 1 := min_le_left _ _
  have eε := (le_div_iff₀ (show 0 < 16*M by positivity)).mp (min_le_right 1 (ε/(16*M)))
  obtain ⟨δg,hδg,ug⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hg) e he
  obtain ⟨δr,hδr,ur⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hr) e he
  let δ := min δg δr
  have hδ : 0 < δ := lt_min hδg hδr
  obtain ⟨N,hN⟩ := exists_nat_gt (1/δ)
  have hNp : (0:ℝ) < N := (one_div_pos.mpr hδ).trans hN
  have step : 1/(N:ℝ) < δ := (div_lt_iff₀ hNp).mpr (by
    rw [mul_comm]; exact (div_lt_iff₀ hδ).mp hN)
  have vary (x : ℝ) (hx : x ∈ Set.Icc 1 2) (y : ℝ) (hy : y ∈ Set.Icc 1 2)
      (hd : |x-y| ≤ 1/(N:ℝ)) : |g x-g y| ≤ e ∧ |r x-r y| ≤ e := by
    have dxy : dist x y < δ := (show dist x y ≤ 1/(N:ℝ) from hd).trans_lt step
    exact ⟨(ug x hx y hy (dxy.trans_le (min_le_left _ _))).le,
      (ur x hx y hy (dxy.trans_le (min_le_right _ _))).le⟩
  obtain ⟨D,hD⟩ := exists_nat_gt (2*(8*M*N/ε+1))
  refine ⟨max D 5,?_⟩
  intro d hd
  have hd5 : 5 ≤ d := by omega
  have hdD : (D:ℝ) ≤ d := by exact_mod_cast (show D ≤ d by omega)
  let v := (d:ℝ)/2-1
  have hv : 8*M*N/ε < v := by dsimp [v]; linarith only [hD,hdD]
  have hv0 : 0 < v := lt_of_le_of_lt (by positivity) hv
  have small : 4*M*N/v < ε/2 := (div_lt_iff₀ hv0).mpr (by
    have h := (div_lt_iff₀ hε).mp hv
    linarith only [h,show v*ε=2*(ε/2*v) by ring])
  obtain ⟨S,eq,hS,count⟩ := data d hd5
  rw [Real.dist_eq,eq]
  have bound := mesh_bound S v M e g r hv0 hM he.le e1 hg hr hgM hrM N
    (by exact_mod_cast hNp) vary hS count
  have c : e*(16*M) ≤ ε := eε
  nlinarith only [bound,c,small,hε]

end DaviesSturm


open Set Filter Finset MeasureTheory
open scoped Topology
namespace DaviesSturm

theorem zero_distribution (B : ℝ → ℝ → ℝ)
    (hd : ∀ ν, -1 < ν → ∀ x, HasDerivAt (B ν) (-x/(2*(ν+1))*B (ν+1) x) x)
    (hr : ∀ ν, -1 < ν → ∀ x, B ν x = B (ν+1) x - x^2/(4*(ν+1)*(ν+2))*B (ν+2) x)
    (positive : ∀ ν : ℝ, 1 ≤ ν → ∀ x ∈ Set.Icc 0 ν, 0 < B ν x)
    (simple : ∀ ν : ℝ, 1 ≤ ν → ∀ x ∈ Set.Ioc ν (2*ν), B ν x = 0 →
      ∃ c ≠ 0, HasDerivAt (B ν) c x)
    (f : ℝ → ℝ) (hf : Continuous f) :
    Tendsto (fun d : ℕ =>
      let ν := (d:ℝ)/2-1
      ν⁻¹ * ∑ᶠ z : {x : ℝ // x ∈ Set.Ioc ν (2*ν) ∧ B ν x=0}, f (ν^2/(z:ℝ)^2))
      atTop (𝓝 (∫ x in (1:ℝ)..2, f (1/x^2)*(Real.sqrt (1-1/x^2)/Real.pi))) := by
  classical
  let g (x : ℝ) := f (1/x^2)
  let r (x : ℝ) := Real.sqrt (1-1/x^2)/Real.pi
  have cn : ContinuousOn (fun x : ℝ => 1/x^2) (Set.Icc (1:ℝ) 2) :=
    continuousOn_const.div (continuousOn_id.pow _) (fun x hx => pow_ne_zero _ (by linarith [hx.1]))
  have cg : ContinuousOn g (Set.Icc (1:ℝ) 2) := hf.comp_continuousOn cn
  have cr : ContinuousOn r (Set.Icc (1:ℝ) 2) :=
    (Real.continuous_sqrt.comp_continuousOn (continuousOn_const.sub cn)).div_const _
  apply weak_of_counts g r cg cr
  intro d hd5
  let ν : ℝ := (d:ℝ)/2-1
  have dR : 5 ≤ (d:ℝ) := by exact_mod_cast hd5
  have hν : 1 ≤ ν := by dsimp [ν]; linarith
  have vp : 0 < ν := by linarith
  have hc : Continuous (B ν) := continuous_iff_continuousAt.mpr
    (fun x => (hd ν (by linarith) x).continuousAt)
  obtain ⟨n,j,hinj,hj,zeros,fsum⟩ :=
    DaviesSpherical.enumerate_roots vp.le hc (positive ν hν) (simple ν hν)
  let k (i : Fin n) := j i / ν
  have kinj : Function.Injective k := fun i l he => hinj ((div_left_inj' vp.ne').mp he)
  let S := Finset.univ.image k
  have memS (x : ℝ) : x ∈ S ↔ ∃ i, k i = x := by simp [S]
  have kinterval (i : Fin n) : k i ∈ Set.Ioc (1:ℝ) 2 := by
    obtain ⟨lo,up⟩ := hj i
    exact ⟨(lt_div_iff₀ vp).mpr (by simpa using lo),(div_le_iff₀ vp).mpr up⟩
  refine ⟨S,?_,?_,?_⟩
  · change ν⁻¹ * (∑ᶠ z : {x : ℝ // x ∈ Set.Ioc ν (2*ν) ∧ B ν x=0}, f (ν^2/(z:ℝ)^2)) =
      (∑ x ∈ S,g x)/ν
    rw [← fsum (fun x : ℝ => f (ν^2/x^2))]
    dsimp only [S]
    rw [Finset.sum_image kinj.injOn]
    have term (i : Fin n) : f (ν^2/(j i)^2) = g (k i) := by
      dsimp [g,k]
      congr 1
      rw [div_pow, one_div_div]
    simp_rw [term]
    ring
  · intro x hx
    obtain ⟨i,rfl⟩ := (memS x).mp hx
    exact kinterval i
  · intro a b ha hab hb
    let W := S.filter (fun x => a < x ∧ x ≤ b)
    let T := W.image (fun x => ν*x)
    have ti : Function.Injective (fun x : ℝ => ν*x) := mul_right_injective₀ vp.ne'
    have htcard : T.card=W.card := Finset.card_image_of_injective _ ti
    have phys (t : ℝ) : t ∈ T ↔ t ∈ Set.Ioc (ν*a) (ν*b) ∧ B ν t=0 := by
      constructor
      · intro h
        obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp h
        obtain ⟨hs,lo,up⟩ := Finset.mem_filter.mp hx
        obtain ⟨i,rfl⟩ := (memS x).mp hs
        have eq : ν*k i = j i := by dsimp [k]; field_simp
        have xi := hj i
        have zz := (zeros (j i) ⟨vp.le.trans xi.1.le,xi.2⟩).mpr ⟨i,rfl⟩
        exact ⟨⟨mul_lt_mul_of_pos_left lo vp,mul_le_mul_of_nonneg_left up vp.le⟩,eq.symm ▸ zz⟩
      · rintro ⟨h,hz⟩
        have ax := mul_le_mul_of_nonneg_left ha vp.le
        have bx := mul_le_mul_of_nonneg_left hb vp.le
        have hI : t ∈ Set.Icc 0 (2*ν) := ⟨by linarith [h.1],by linarith [h.2]⟩
        obtain ⟨i,hi⟩ := (zeros t hI).mp hz
        have eq : ν*k i = t := by dsimp [k]; rw [hi]; field_simp
        refine Finset.mem_image.mpr ⟨k i,Finset.mem_filter.mpr ⟨(memS _).mpr ⟨i,rfl⟩,?_,?_⟩,eq⟩
        · exact (mul_lt_mul_iff_right₀ vp).mp (eq.symm ▸ h.1)
        · exact (mul_le_mul_iff_right₀ vp).mp (eq.symm ▸ h.2)
    have hsimp (x : ℝ) (hx : x ∈ T) : ∃ c ≠ 0, HasDerivAt (B ν) c x := by
      obtain ⟨⟨lo,up⟩,hz⟩ := (phys x).mp hx
      apply simple ν hν x _ hz
      have aa := mul_le_mul_of_nonneg_left ha vp.le
      have bb := mul_le_mul_of_nonneg_left hb vp.le
      exact ⟨by linarith,by linarith⟩
    have hh := bessel_local_density B hd hr ν a b hν ha hab hb T phys hsimp
    rw [htcard] at hh
    exact hh

end DaviesSturm


open MeasureTheory Set

namespace DaviesSpherical

theorem reciprocal_square_change (f : ℝ → ℝ) (_hf : Continuous f) :
    (∫ t in (1 : ℝ)..2, f (1 / t^2) * (Real.sqrt (1 - 1 / t^2) / Real.pi)) =
      ∫ u in (1 / 4 : ℝ)..1,
        f u * (Real.sqrt (1 - u) / (2 * Real.pi * u ^ (3 / 2 : ℝ))) := by
  let φ : ℝ → ℝ := fun t => 1 / t^2
  let dφ : ℝ → ℝ := fun t => -(2 / t^3)
  let g : ℝ → ℝ := fun u => f u * (Real.sqrt (1 - u) / (2 * Real.pi * u ^ (3 / 2 : ℝ)))
  have h12 : (1 : ℝ) ≤ 2 := by norm_num
  have pos_closed {t : ℝ} (ht : t ∈ uIcc (1 : ℝ) 2) : 0 < t := by
    rw [uIcc_of_le h12] at ht
    exact lt_of_lt_of_le zero_lt_one ht.1
  have pos_open {t : ℝ} (ht : t ∈ Ioo (min (1 : ℝ) 2) (max 1 2)) : 0 < t := by
    rw [min_eq_left h12, max_eq_right h12] at ht
    exact lt_trans zero_lt_one ht.1
  have hc : ContinuousOn φ (uIcc (1 : ℝ) 2) :=
    continuousOn_const.div (continuousOn_id.pow 2) (fun t ht => pow_ne_zero _ (pos_closed ht).ne')
  have hd : ∀ t ∈ Ioo (min (1 : ℝ) 2) (max 1 2), HasDerivAt φ (dφ t) t := by
    intro t ht
    have ht0 := (pos_open ht).ne'
    have hh := (hasDerivAt_const t (1 : ℝ)).div (hasDerivAt_pow 2 t) (pow_ne_zero _ ht0)
    apply hh.congr_deriv
    change (0 * t^2 - 1 * ((2 : ℝ) * t^(2-1))) / (t^2)^2 = -(2 / t^3)
    norm_num
    field_simp [ht0]
  have hn : ∀ t ∈ Ioo (min (1 : ℝ) 2) (max 1 2), dφ t ≤ 0 := by
    intro t ht
    have h := pos_open ht
    exact neg_nonpos.mpr (div_nonneg (by norm_num) (pow_nonneg h.le _))
  have sub := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonpos (g := g) hc hd hn
  have h1 : φ 1 = 1 := by norm_num [φ]
  have h2 : φ 2 = 1 / 4 := by norm_num [φ]
  calc
    _ = -(∫ t in (1 : ℝ)..2, (g ∘ φ) t * dφ t) := by
      rw [← intervalIntegral.integral_neg]
      apply intervalIntegral.integral_congr
      intro t ht
      have ht0 := pos_closed ht
      have hs : Real.sqrt (1 / t^2) = 1 / t := by
        rw [Real.sqrt_div (by norm_num), Real.sqrt_one, Real.sqrt_sq ht0.le]
      have hr : (1 / t^2) ^ (3 / 2 : ℝ) = 1 / t^3 := by
        rw [Real.rpow_div_two_eq_sqrt 3 (by positivity), hs]
        norm_num [one_div, inv_pow]
      dsimp [g, φ, dφ, Function.comp_def]
      rw [hr]
      field_simp [ht0.ne', Real.pi_ne_zero]
    _ = _ := by
      rw [sub, h1, h2, ← intervalIntegral.integral_symm]
end DaviesSpherical



theorem zero_counting_hypothesis : H2 := by
  let B := fun (ν x : ℝ) => ∑' n : ℕ, (-(x^2)/4)^n /
    ((n.factorial:ℝ)*(ascPochhammer ℝ n).eval (ν+1))
  obtain ⟨_,hpos,hstart⟩ := DaviesSpherical.spherical_integral_data
  obtain ⟨_,hder,hrec⟩ := DaviesSpherical.normalized_series_calculus
  intro f hf
  rw [← DaviesSpherical.reciprocal_square_change f hf]
  apply DaviesSturm.zero_distribution B hder hrec _ _ f hf
  · intro ν hv x hx
    apply DaviesSpherical.positive_before_order B hrec hstart ν x (by linarith)
    nlinarith [mul_nonneg (sub_nonneg.mpr hx.2) (add_nonneg hx.1 (by linarith : 0 ≤ ν))]
  · intro ν hv x hx hz
    exact DaviesSpherical.zeros_simple_of_order_shift B hder hrec hpos ν x
      (by linarith) (by linarith [hx.1]) hz
end DaviesBesselCertificate

open Finset Polynomial
namespace OMA.DaviesAmplitude
open Complex MeasureTheory
open scoped Real

private noncomputable def phase (k : ℤ) (t : ℝ) : ℂ :=
  exp (I * k * t)

private noncomputable def expCoeff (z : ℝ) (n : ℕ) : ℂ :=
  (z:ℂ)^n / (n.factorial:ℂ)

private theorem phase_mul (k l : ℤ) (t : ℝ) :
    phase k t * phase l t = phase (k+l) t := by
  simp only [phase, ← exp_add, Int.cast_add]
  congr 1
  ring

private theorem phase_pow (k : ℤ) (t : ℝ) (j : ℕ) :
    phase k t ^j = phase (j*k) t := by
  simp only [phase, ← exp_nat_mul, Int.cast_mul, Int.cast_natCast]
  congr 1
  ring

private theorem norm_phase (k : ℤ) (t : ℝ) : ‖phase k t‖ = 1 := by
  rw [phase, show I*k*t = (((k:ℝ)*t:ℝ):ℂ)*I by push_cast; ring]
  exact norm_exp_ofReal_mul_I _

private theorem phase_hasSum (c : ℝ) (k : ℤ) (t : ℝ) :
    HasSum (fun j : ℕ => expCoeff c j * phase (j*k) t) (exp ((c:ℂ)*phase k t)) := by
  rw [Complex.exp_eq_exp_ℂ]
  apply (NormedSpace.expSeries_div_hasSum_exp ((c:ℂ)*phase k t)).congr_fun
  intro j
  rw [← phase_pow, mul_pow]
  simp [expCoeff,div_eq_mul_inv]
  ring

private theorem integral_phase (k : ℤ) :
    ∫ t in (0:ℝ)..2 * Real.pi, phase k t = if k=0 then (2*Real.pi:ℂ) else 0 := by
  unfold phase
  split_ifs with hk
  · simp [hk]
  · have hc : I*(k:ℂ) ≠ 0 := mul_ne_zero I_ne_zero (Int.cast_ne_zero.mpr hk)
    rw [integral_exp_mul_complex hc]
    have h1 : exp (I*k*(2*Real.pi)) = 1 := by
      rw [← exp_int_mul_two_pi_mul_I k]
      ring_nf
    simp [h1]

set_option maxHeartbeats 900000 in
private theorem fourier_point (c : ℝ) (n : ℕ) (t : ℝ) :
    HasSum (fun ik : ℕ × ℕ => (expCoeff c ik.1 * expCoeff (-c) ik.2) *
      phase ((ik.1:ℤ) - ik.2 - n) t)
      ((exp ((c:ℂ)*phase 1 t) * exp ((-c:ℝ)*phase (-1) t)) * phase (-(n:ℤ)) t) := by
  let a : ℕ → ℂ := fun j => expCoeff c j * phase ((j:ℤ)*1) t
  let b : ℕ → ℂ := fun k => expCoeff (-c) k * phase ((k:ℤ)*(-1)) t
  have ha : HasSum a (exp ((c:ℂ)*phase 1 t)) := phase_hasSum c 1 t
  have hb : HasSum b (exp ((-c:ℝ)*phase (-1) t)) := phase_hasSum (-c) (-1) t
  have hab : Summable (fun ik : ℕ × ℕ => a ik.1 * b ik.2) :=
    summable_mul_of_summable_norm (f:=a) (g:=b) (summable_norm_iff.mpr ha.summable)
      (summable_norm_iff.mpr hb.summable)
  have h := (ha.mul hb hab).mul_right (phase (-(n:ℤ)) t)
  apply h.congr_fun
  rintro ⟨j,k⟩
  simp only [a,b,Int.mul_neg_one,mul_one]
  symm
  calc
    _ = (expCoeff c j * expCoeff (-c) k) *
       ((phase j t*phase (-(k:ℤ)) t)*phase (-(n:ℤ)) t) := by ring
    _ = _ := by rw [phase_mul,phase_mul]; simp only [sub_eq_add_neg]

private theorem norm_point (c : ℝ) (n : ℕ) (t : ℝ) :
    ‖(exp ((c:ℂ)*phase 1 t) * exp ((-c:ℝ)*phase (-1) t)) * phase (-(n:ℤ)) t‖ = 1 := by
  rw [norm_mul, norm_phase, mul_one, ← exp_add, norm_exp]
  suffices h : (((c:ℂ)*phase 1 t) + (-c:ℝ)*phase (-1) t).re = 0 by rw [h,Real.exp_zero]
  simp [phase, add_re, mul_re, exp_re]

private theorem integrated_diagonal (c : ℝ) (n : ℕ) :
    HasSum (fun k : ℕ => (expCoeff c (k+n) * expCoeff (-c) k) * (2*Real.pi:ℂ))
      (∫ t in (0:ℝ)..2*Real.pi,
        (exp ((c:ℂ)*phase 1 t) * exp ((-c:ℝ)*phase (-1) t)) * phase (-(n:ℤ)) t) := by
  let W : ℕ × ℕ → ℂ := fun ik => expCoeff c ik.1 * expCoeff (-c) ik.2
  let T : ℕ × ℕ → ℝ → ℂ := fun ik t => W ik * phase ((ik.1:ℤ)-ik.2-n) t
  let f : ℝ → ℂ := fun t =>
    (exp ((c:ℂ)*phase 1 t) * exp ((-c:ℝ)*phase (-1) t)) * phase (-(n:ℤ)) t
  have hc (x : ℝ) : Summable (fun k => ‖expCoeff x k‖) :=
    summable_norm_iff.mpr (NormedSpace.expSeries_div_summable (x:ℂ))
  have hw : Summable (fun ik => ‖W ik‖) := (hc c).mul_norm (hc (-c))
  have hI : HasSum (fun ik => ∫ t in (0:ℝ)..2*Real.pi, T ik t)
      (∫ t in (0:ℝ)..2*Real.pi, f t) := by
    apply intervalIntegral.hasSum_integral_of_dominated_convergence (fun ik _ => ‖W ik‖)
    · intro ik
      exact (show Continuous (T ik) by dsimp [T,phase]; fun_prop).aestronglyMeasurable
    · intro ik
      filter_upwards with t ht
      simp [T,norm_phase]
    · exact Filter.Eventually.of_forall fun _ _ => hw
    · exact intervalIntegrable_const
    · exact Filter.Eventually.of_forall fun t _ => fourier_point c n t
  have term (ik : ℕ × ℕ) :
      (∫ t in (0:ℝ)..2*Real.pi, T ik t) = if ik.1 = ik.2+n then W ik*(2*Real.pi:ℂ) else 0 := by
    dsimp only [T]
    rw [intervalIntegral.integral_const_mul,integral_phase]
    have hz : (ik.1:ℤ)-ik.2-n=0 ↔ ik.1=ik.2+n := by omega
    by_cases mask : ik.1=ik.2+n <;> simp [hz,mask]
  let e : ℕ → ℕ × ℕ := fun k => (k+n,k)
  have inj : Function.Injective e := fun _ _ h => congrArg Prod.snd h
  have ho (ik : ℕ × ℕ) (he : ik ∉ Set.range e) : (∫ t in (0:ℝ)..2*Real.pi, T ik t) = 0 := by
    rw [term, if_neg]
    intro hh
    exact he ⟨ik.2,Prod.ext hh.symm rfl⟩
  have he := (inj.hasSum_iff ho).mpr hI
  apply he.congr_fun
  intro k
  simp only [Function.comp_apply, term, e, if_true, W]

theorem integer_classical_bound (c : ℝ) (n : ℕ) :
    |∑' k : ℕ, (-1:ℝ)^k * c^(n+2*k) /
      ((k.factorial:ℝ)*(k+n).factorial)| ≤ 1 := by
  let s : ℝ := ∑' k : ℕ, (-1:ℝ)^k*c^(n+2*k)/((k.factorial:ℝ)*(k+n).factorial)
  let f : ℝ → ℂ := fun t =>
    (exp ((c:ℂ)*phase 1 t) * exp ((-c:ℝ)*phase (-1) t)) * phase (-(n:ℤ)) t
  have hs : (s:ℂ)*(2*Real.pi) = ∫ t in (0:ℝ)..2*Real.pi, f t := by
    rw [← (integrated_diagonal c n).tsum_eq, tsum_mul_right]
    congr 1
    dsimp [s]
    rw [Complex.ofReal_tsum]
    apply tsum_congr
    intro k
    push_cast
    simp only [expCoeff, ofReal_neg]
    rw [show (-(c:ℂ))=(-1)*c by ring, mul_pow, pow_add, pow_add,
      show 2*k=k+k by omega, pow_add]
    ring
  have bound := intervalIntegral.norm_integral_le_of_norm_le_const
    (a:=0) (b:=2*Real.pi) (C:=1) (f:=f) (fun t _ => le_of_eq (norm_point c n t))
  rw [← hs, norm_mul, ← Complex.ofReal_ofNat (n:=2), ← Complex.ofReal_mul,
    Complex.norm_real, Real.norm_eq_abs, Complex.norm_real, Real.norm_eq_abs, sub_zero,
    abs_of_pos Real.two_pi_pos, one_mul] at bound
  change |s| ≤ 1
  exact (mul_le_mul_iff_left₀ Real.two_pi_pos).mp (by simpa [mul_comm] using bound)

end OMA.DaviesAmplitude

open Polynomial

theorem OMA.DaviesAmplitude.integer_normalized_bound (n : ℕ) (x : ℝ) (hx : 0 < x) :
    |∑' k : ℕ, (-(x ^ 2) / 4) ^ k /
      ((k.factorial : ℝ) * (ascPochhammer ℝ k).eval ((n : ℝ) + 1))| ≤
        Real.Gamma ((n : ℝ) + 1) * (2 / x) ^ (n : ℝ) := by
  let F : ℝ := ∑' k : ℕ, (-(x ^ 2) / 4) ^ k /
    ((k.factorial : ℝ) * (ascPochhammer ℝ k).eval ((n : ℝ) + 1))
  let G : ℝ := ∑' k : ℕ, (-1 : ℝ) ^ k * (x / 2) ^ (n + 2 * k) /
    ((k.factorial : ℝ) * (k + n).factorial)
  have hpow : 0 < (x / 2) ^ n := by positivity
  have hfact : 0 < (n.factorial : ℝ) := by positivity
  have hscale : (x / 2) ^ n * F = (n.factorial : ℝ) * G := by
    dsimp only [F, G]
    simp only [← tsum_mul_left]
    apply tsum_congr
    intro k
    have hp := factorial_mul_ascPochhammer ℝ n k
    rw [Nat.add_comm k n, ← hp, pow_add (x / 2) n, pow_mul (x / 2) 2,
      show -(x ^ 2) / 4 = -((x / 2) ^ 2) by ring, neg_pow]
    field_simp [hfact.ne']
  have hscaled := congrArg abs hscale
  rw [abs_mul, abs_of_pos hpow, abs_mul, abs_of_pos hfact] at hscaled
  change |F| ≤ _
  rw [Real.Gamma_nat_eq_factorial, Real.rpow_natCast,
    show 2 / x = (x / 2)⁻¹ by ring, inv_pow, ← div_eq_mul_inv, le_div_iff₀ hpow,
    mul_comm |F|, hscaled]
  exact mul_le_of_le_one_right hfact.le (OMA.DaviesAmplitude.integer_classical_bound _ _)

theorem OMA.Davies704Assembly.bessel : OMA.R_Erdos704_erdos_704_variants_davies_lower_R1_H1_R1.H1 := by
  apply DaviesBesselCertificate.main _ DaviesBesselCertificate.zero_counting_hypothesis
  refine ⟨5, ?_⟩
  intro d hd heven x hx
  obtain ⟨m, rfl⟩ := heven
  have h : ((m - 1 : ℕ) : ℝ) = ((m + m : ℕ) : ℝ) / 2 - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_add, Nat.cast_one]
    ring
  simpa only [h] using OMA.DaviesAmplitude.integer_normalized_bound (m - 1) x hx

end

-- Source: Erdos704.erdos_704.variants.davies_lower.R1.H1.R1.H2
section


namespace Erdos704DaviesR1H1R1H2

open Filter MeasureTheory Real Set Topology
open scoped BigOperators Classical ENNReal

private noncomputable def w (a : ℝ) : ℝ :=
  1 / (4 * a ^ ((3 : ℝ) / 2))

private noncomputable def ρRight (t : ℝ) : ℝ :=
  Real.sqrt (1 - t) / (2 * Real.pi * t ^ ((3 : ℝ) / 2))

private noncomputable def μA : Measure ℝ :=
  (volume.restrict (Set.Icc (1 / 4 : ℝ) 1)).withDensity (fun a => ENNReal.ofReal (w a))

private noncomputable def μΘ : Measure ℝ :=
  (volume.restrict (Set.Icc (0 : ℝ) Real.pi)).withDensity (fun _ => ENNReal.ofReal (1 / Real.pi))

private noncomputable def Φ (p : ℝ × ℝ) : ℝ :=
  (p.1 / 2) * (1 - Real.cos p.2)

private noncomputable def μ : Measure ℝ :=
  (μA.prod μΘ).map Φ


private lemma w_nonneg {a : ℝ} (ha : 0 ≤ a) : 0 ≤ w a := by
  dsimp [w]; positivity

private lemma measurable_w : Measurable w := by
  unfold w
  exact measurable_const.div (measurable_const.mul (measurable_id.pow_const _))

private lemma continuousOn_w : ContinuousOn w (Set.Icc (1 / 4 : ℝ) 1) := by
  unfold w
  refine continuousOn_const.div (continuousOn_const.mul ?_) fun a ha => ?_
  · exact ContinuousOn.rpow_const continuousOn_id fun a ha => Or.inl (by linarith [ha.1])
  · have ha' : 0 < a := by linarith [ha.1]
    positivity

private lemma quarter_rpow_neg_half : (1 / 4 : ℝ) ^ (-(1 / 2 : ℝ)) = 2 := by
  rw [Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow]
  have hsq : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
    rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]
    norm_num
  rw [hsq]
  norm_num

private lemma integral_w : ∫ a in (1 / 4 : ℝ)..1, w a = 1 / 2 := by
  let F : ℝ → ℝ := fun a => -(1 / 2) * a ^ (-(1 / 2 : ℝ))
  have hderiv : ∀ a ∈ Set.uIcc (1 / 4 : ℝ) 1, HasDerivAt F (w a) a := by
    intro a ha
    rw [Set.uIcc_of_le (by norm_num : (1 / 4 : ℝ) ≤ 1)] at ha
    have ha_pos : 0 < a := by linarith [ha.1]
    have h1 : HasDerivAt (fun x : ℝ => x ^ (-(1 / 2 : ℝ)))
        ((-(1 / 2 : ℝ)) * a ^ (-(1 / 2 : ℝ) - 1)) a :=
      Real.hasDerivAt_rpow_const (Or.inl ha_pos.ne')
    have h2 : HasDerivAt F (-(1 / 2) * ((-(1 / 2 : ℝ)) * a ^ (-(1 / 2 : ℝ) - 1))) a :=
      h1.const_mul (-(1 / 2))
    convert h2 using 1
    dsimp [w]
    rw [show (-(1 / 2 : ℝ) - 1 : ℝ) = -((3 : ℝ) / 2) by norm_num, Real.rpow_neg ha_pos.le]
    ring
  have hint : IntervalIntegrable w volume (1 / 4 : ℝ) 1 :=
    continuousOn_w.intervalIntegrable_of_Icc (by norm_num)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp [F]
  rw [Real.one_rpow, quarter_rpow_neg_half]
  norm_num

private lemma integral_log_div_four_mul_w :
    ∫ a in (1 / 4 : ℝ)..1, Real.log (a / 4) * w a = 1 - 3 * Real.log 2 := by
  let F : ℝ → ℝ := fun a => -(1 / 2) * a ^ (-(1 / 2 : ℝ)) * (Real.log (a / 4) + 2)
  have hderiv : ∀ a ∈ Set.uIcc (1 / 4 : ℝ) 1,
      HasDerivAt F (Real.log (a / 4) * w a) a := by
    intro a ha
    rw [Set.uIcc_of_le (by norm_num : (1 / 4 : ℝ) ≤ 1)] at ha
    have ha_pos : 0 < a := by linarith [ha.1]
    have h1 : HasDerivAt (fun x : ℝ => -(1 / 2) * x ^ (-(1 / 2 : ℝ))) (w a) a := by
      have hr : HasDerivAt (fun x : ℝ => -(1 / 2) * x ^ (-(1 / 2 : ℝ)))
          (-(1 / 2) * ((-(1 / 2 : ℝ)) * a ^ (-(1 / 2 : ℝ) - 1))) a :=
        (Real.hasDerivAt_rpow_const (p := -(1 / 2 : ℝ)) (Or.inl ha_pos.ne')).const_mul (-(1 / 2))
      have heq : -(1 / 2) * ((-(1 / 2 : ℝ)) * a ^ (-(1 / 2 : ℝ) - 1)) = w a := by
        dsimp [w]
        rw [show (-(1 / 2 : ℝ) - 1 : ℝ) = -((3 : ℝ) / 2) by norm_num, Real.rpow_neg ha_pos.le]
        ring
      rwa [heq] at hr
    have h2 : HasDerivAt (fun x : ℝ => Real.log (x / 4) + 2) (a⁻¹) a := by
      have hdiv : HasDerivAt (fun x : ℝ => x / 4) (1 / 4) a := by
        simpa using (hasDerivAt_id a).div_const 4
      have hlog : HasDerivAt (fun x : ℝ => Real.log (x / 4) + 2) ((1 / 4) / (a / 4)) a :=
        (hdiv.log (by positivity)).add_const (2 : ℝ)
      have heq : (1 / 4 : ℝ) / (a / 4) = a⁻¹ := by field_simp [ha_pos.ne']
      rwa [heq] at hlog
    have hprod := h1.mul h2
    have hpow : a ^ (-(1 / 2 : ℝ)) * a⁻¹ = (a ^ ((3 : ℝ) / 2))⁻¹ := by
      rw [← Real.rpow_neg_one a, ← Real.rpow_add ha_pos, ← Real.rpow_neg ha_pos.le]
      congr 1; norm_num
    have heq : w a * (Real.log (a / 4) + 2) + -(1 / 2) * a ^ (-(1 / 2 : ℝ)) * a⁻¹ =
        Real.log (a / 4) * w a := by
      dsimp [w]
      rw [mul_assoc (-(1 / 2 : ℝ)), hpow]
      ring
    rwa [heq] at hprod
  have hcont : ContinuousOn (fun a => Real.log (a / 4) * w a) (Set.Icc (1 / 4 : ℝ) 1) := by
    refine ContinuousOn.mul ?_ continuousOn_w
    exact ContinuousOn.log (continuousOn_id.div_const 4) fun a ha => by linarith [ha.1]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable_of_Icc (by norm_num))]
  dsimp [F]
  rw [Real.one_rpow, quarter_rpow_neg_half]
  have hlog1 : Real.log ((1 : ℝ) / 4) = -(2 * Real.log 2) := by
    rw [Real.log_div (by norm_num) (by norm_num), Real.log_one, zero_sub,
      show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
    push_cast; ring
  have hlog2 : Real.log ((1 / 4 : ℝ) / 4) = -(4 * Real.log 2) := by
    rw [show ((1 / 4 : ℝ) / 4) = 1 / (2 : ℝ) ^ (4 : ℕ) by norm_num,
      Real.log_div (by norm_num) (by positivity), Real.log_one, zero_sub, Real.log_pow]
    push_cast; ring
  rw [hlog1, hlog2]
  ring

private lemma continuous_Φ : Continuous Φ := by
  unfold Φ
  exact (continuous_fst.div_const 2).mul (continuous_const.sub (Real.continuous_cos.comp continuous_snd))


private lemma μA_univ : μA Set.univ = ENNReal.ofReal (1 / 2) := by
  rw [μA, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hnonneg : 0 ≤ᵐ[volume.restrict (Set.Icc (1 / 4 : ℝ) 1)] w := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with a ha
    exact w_nonneg (by linarith [ha.1])
  have hint : IntegrableOn w (Set.Icc (1 / 4 : ℝ) 1) volume :=
    continuousOn_w.integrableOn_compact isCompact_Icc
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnonneg,
    MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num),
    integral_w]

private lemma μΘ_univ : μΘ Set.univ = 1 := by
  rw [μΘ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    setLIntegral_const, Real.volume_Icc, sub_zero, ← ENNReal.ofReal_mul (by positivity)]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  rw [show (1 / Real.pi) * Real.pi = 1 by field_simp [hpi], ENNReal.ofReal_one]

private instance instIsFiniteMeasure_μA : IsFiniteMeasure μA :=
  ⟨by rw [μA_univ]; exact ENNReal.ofReal_lt_top⟩

private instance instIsProbabilityMeasure_μΘ : IsProbabilityMeasure μΘ :=
  ⟨μΘ_univ⟩

private instance instIsFiniteMeasure_μ : IsFiniteMeasure μ := by
  refine ⟨?_⟩
  rw [μ, Measure.map_apply continuous_Φ.measurable MeasurableSet.univ, Set.preimage_univ,
    ← Set.univ_prod_univ, Measure.prod_prod, μA_univ, μΘ_univ, mul_one]
  exact ENNReal.ofReal_lt_top

private lemma μA_compl_Icc : μA (Set.Icc (1 / 4 : ℝ) 1)ᶜ = 0 := by
  rw [μA, withDensity_apply _ measurableSet_Icc.compl,
    Measure.restrict_restrict measurableSet_Icc.compl, Set.compl_inter_self,
    Measure.restrict_empty, lintegral_zero_measure]

private lemma μΘ_compl_Icc : μΘ (Set.Icc (0 : ℝ) Real.pi)ᶜ = 0 := by
  rw [μΘ, withDensity_apply _ measurableSet_Icc.compl,
    Measure.restrict_restrict measurableSet_Icc.compl, Set.compl_inter_self,
    Measure.restrict_empty, lintegral_zero_measure]

private lemma μ_compl_Icc : μ (Set.Icc (0 : ℝ) 1)ᶜ = 0 := by
  rw [μ, Measure.map_apply continuous_Φ.measurable measurableSet_Icc.compl]
  have hsub : Φ ⁻¹' (Set.Icc (0 : ℝ) 1)ᶜ ⊆
      ((Set.Icc (1 / 4 : ℝ) 1)ᶜ ×ˢ Set.univ) ∪ (Set.univ ×ˢ (Set.Icc (0 : ℝ) Real.pi)ᶜ) := by
    rintro ⟨a, θ⟩ hmem
    by_contra hnot
    simp only [Set.mem_union, Set.mem_prod, Set.mem_compl_iff, Set.mem_univ, and_true, true_and,
      not_or, not_not] at hnot
    rcases hnot with ⟨ha, _hθ⟩
    have hcos1 : -1 ≤ Real.cos θ := Real.neg_one_le_cos θ
    have hcos2 : Real.cos θ ≤ 1 := Real.cos_le_one θ
    have hΦ0 : 0 ≤ Φ (a, θ) := by dsimp [Φ]; nlinarith [ha.1]
    have hΦ1 : Φ (a, θ) ≤ 1 := by dsimp [Φ]; nlinarith [ha.1, ha.2]
    exact hmem ⟨hΦ0, hΦ1⟩
  have h1 : (μA.prod μΘ) ((Set.Icc (1 / 4 : ℝ) 1)ᶜ ×ˢ Set.univ) = 0 := by
    rw [Measure.prod_prod, μA_compl_Icc, zero_mul]
  have h2 : (μA.prod μΘ) (Set.univ ×ˢ (Set.Icc (0 : ℝ) Real.pi)ᶜ) = 0 := by
    rw [Measure.prod_prod, μΘ_compl_Icc, mul_zero]
  exact measure_mono_null hsub (measure_union_null h1 h2)

private lemma μ_Icc_zero_one : μ (Set.Icc (0 : ℝ) 1) = ENNReal.ofReal (1 / 2) := by
  have huniv : μ Set.univ = ENNReal.ofReal (1 / 2) := by
    rw [μ, Measure.map_apply continuous_Φ.measurable MeasurableSet.univ, Set.preimage_univ,
      ← Set.univ_prod_univ, Measure.prod_prod, μA_univ, μΘ_univ, mul_one]
  have hadd := measure_add_measure_compl (μ := μ) (s := Set.Icc (0 : ℝ) 1) measurableSet_Icc
  rw [μ_compl_Icc, add_zero, huniv] at hadd
  exact hadd

private lemma integral_μA_eq (g : ℝ → ℝ) :
    ∫ a, g a ∂μA = ∫ a in (1 / 4 : ℝ)..1, g a * w a := by
  rw [μA, integral_withDensity_eq_integral_toReal_smul
    (measurable_w.ennreal_ofReal) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
    MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num)]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards with a ha
  rw [Set.uIoc_of_le (by norm_num : (1 / 4 : ℝ) ≤ 1)] at ha
  rw [ENNReal.toReal_ofReal (w_nonneg (by linarith [ha.1])), smul_eq_mul, mul_comm]

private lemma integral_μΘ_eq (h : ℝ → ℝ) :
    ∫ θ, h θ ∂μΘ = (1 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi, h θ := by
  rw [μΘ, integral_withDensity_eq_integral_toReal_smul
    measurable_const (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
    MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le Real.pi_pos.le,
    ENNReal.toReal_ofReal (by positivity)]
  simp only [smul_eq_mul, intervalIntegral.integral_const_mul]

private lemma μΘ_Icc_eq {u v : ℝ} (h0 : 0 ≤ u) (hpi : v ≤ Real.pi) :
    μΘ (Set.Icc u v) = ENNReal.ofReal ((v - u) / Real.pi) := by
  rw [μΘ, withDensity_apply _ measurableSet_Icc,
    Measure.restrict_restrict measurableSet_Icc,
    Set.inter_eq_left.mpr (Set.Icc_subset_Icc h0 hpi),
    setLIntegral_const, Real.volume_Icc, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring


private lemma cos_le_iff_arccos_le {u θ : ℝ} (hu : u ∈ Set.Icc (-1 : ℝ) 1)
    (hθ : θ ∈ Set.Icc (0 : ℝ) Real.pi) :
    Real.cos θ ≤ u ↔ Real.arccos u ≤ θ := by
  constructor
  · intro h
    have h1 := Real.arccos_le_arccos h
    rwa [Real.arccos_cos hθ.1 hθ.2] at h1
  · intro h
    have h1 := Real.strictAntiOn_cos.antitoneOn
      ⟨Real.arccos_nonneg u, Real.arccos_le_pi u⟩ hθ h
    rwa [Real.cos_arccos hu.1 hu.2] at h1

private noncomputable def tailAngle (t : ℝ) := (Real.pi - Real.arccos (1 - 2 * t)) / 2

private theorem hasDerivAt_tailAngle {t : ℝ} (ht₀ : 0 < t) (ht₁ : t < 1) :
    HasDerivAt tailAngle (-(1 / (2 * Real.sqrt (t * (1 - t))))) t := by
  have hlin : HasDerivAt (fun z : ℝ => 1 - 2 * z) (-2) t := by
    simpa using ((hasDerivAt_id t).const_mul (2 : ℝ)).const_sub 1
  have h := (Real.hasDerivAt_arccos (show 1 - 2 * t ≠ -1 by linarith)
    (show 1 - 2 * t ≠ 1 by linarith)).comp t hlin
  have hroot : Real.sqrt (1 - (1 - 2 * t) ^ 2) = 2 * Real.sqrt (t * (1 - t)) := by
    rw [show 1 - (1 - 2 * t) ^ 2 = (2 : ℝ) ^ 2 * (t * (1 - t)) by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
  convert (h.const_sub Real.pi).div_const 2 using 1 <;> try rfl
  rw [hroot]
  ring

private noncomputable def invRoot (a : ℝ) := (Real.sqrt a)⁻¹

private theorem hasDerivAt_invRoot {a : ℝ} (ha : 0 < a) :
    HasDerivAt invRoot (-1 / (2 * a * Real.sqrt a)) a := by
  have h := ((hasDerivAt_id a).sqrt ha.ne').inv (Real.sqrt_pos.mpr ha).ne'
  convert h using 1 <;> try rfl
  simp only [id_eq, Real.sq_sqrt ha.le]
  field_simp

private theorem rpow_three_halves {a : ℝ} (ha : 0 < a) :
    a ^ ((3 : ℝ) / 2) = a * Real.sqrt a := by
  rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add ha, Real.rpow_one, Real.sqrt_eq_rpow]

private noncomputable def leftPrimitive (x a : ℝ) :=
  (Real.sqrt (x⁻¹ - a⁻¹) - tailAngle (x / a) * invRoot a) / Real.pi

private theorem hasDerivAt_leftPrimitive {x a : ℝ} (hx : 0 < x) (hxa : x < a) :
    HasDerivAt (leftPrimitive x)
      (((Real.pi - Real.arccos (1 - 2 * x / a)) / Real.pi) * (1 / (4 * a ^ ((3 : ℝ) / 2)))) a := by
  have ha := hx.trans hxa
  have ht := (div_lt_one ha).2 hxa
  have hs : 0 < x⁻¹ - a⁻¹ := sub_pos.mpr ((inv_lt_inv₀ ha hx).2 hxa)
  have hroot : Real.sqrt (x / a * (1 - x / a)) = x / Real.sqrt a * Real.sqrt (x⁻¹ - a⁻¹) := by
    apply (Real.sqrt_eq_iff_eq_sq (mul_nonneg (div_pos hx ha).le (sub_nonneg.mpr ht.le)) (by positivity)).2
    rw [mul_pow, div_pow, Real.sq_sqrt ha.le, Real.sq_sqrt hs.le]
    field_simp <;> ring
  have hf : HasDerivAt (fun y : ℝ => x / y) (-x / a ^ 2) a := by
    convert (hasDerivAt_inv ha.ne').const_mul x using 1 <;> first | rfl | ring
  have h₁ := ((hasDerivAt_inv ha.ne').const_sub x⁻¹).sqrt hs.ne'
  have h₂ := (hasDerivAt_tailAngle (div_pos hx ha) ht).comp a hf
  have hAngle : Real.pi - Real.arccos (1 - 2 * x / a) = 2 * tailAngle (x / a) := by
    unfold tailAngle
    rw [show 2 * x / a = 2 * (x / a) by ring]
    ring
  convert ((h₁.sub (h₂.mul (hasDerivAt_invRoot ha))).div_const Real.pi) using 1 <;> try rfl
  rw [hroot, rpow_three_halves ha, hAngle]
  simp only [invRoot, Function.comp_apply]
  field_simp [hx.ne', ha.ne', Real.pi_ne_zero, (Real.sqrt_pos.mpr ha).ne', (Real.sqrt_pos.mpr hs).ne']
  <;> ring

private noncomputable def rightPrimitive (t : ℝ) :=
  (tailAngle t - Real.sqrt (t⁻¹ - 1)) / Real.pi

private theorem hasDerivAt_rightPrimitive {t : ℝ} (ht₀ : 0 < t) (ht₁ : t < 1) :
    HasDerivAt rightPrimitive (Real.sqrt (1 - t) / (2 * Real.pi * t ^ ((3 : ℝ) / 2))) t := by
  have hsub : 0 < 1 - t := sub_pos.mpr ht₁
  have heq : t⁻¹ - 1 = (1 - t) / t := by field_simp
  have hd : 0 < t⁻¹ - 1 := heq ▸ div_pos hsub ht₀
  have h₁ := ((hasDerivAt_inv ht₀.ne').sub_const 1).sqrt hd.ne'
  convert ((hasDerivAt_tailAngle ht₀ ht₁).sub h₁).div_const Real.pi using 1 <;> try rfl
  rw [rpow_three_halves ht₀, Real.sqrt_mul ht₀.le, heq, Real.sqrt_div hsub.le]
  field_simp [ht₀.ne', (Real.sqrt_pos.mpr ht₀).ne',
    (Real.sqrt_pos.mpr hsub).ne', Real.pi_ne_zero]
  nlinarith [Real.sq_sqrt ht₀.le, Real.sq_sqrt hsub.le]

theorem davies_right_tail_exchange {x : ℝ} (hx : 0 < x) (hx₁ : x ≤ 1) :
    (∫ a in x..1, ((Real.pi - Real.arccos (1 - 2 * x / a)) / Real.pi) *
        (1 / (4 * a ^ ((3 : ℝ) / 2)))) =
      ∫ t in x..1, Real.sqrt (1 - t) / (2 * Real.pi * t ^ ((3 : ℝ) / 2)) := by
  have hden : ∀ t ∈ Icc x 1, 0 < t := fun _ ht => hx.trans_le ht.1
  have hrpow : ContinuousOn (fun t : ℝ => t ^ ((3 : ℝ) / 2)) (Icc x 1) :=
    continuousOn_id.rpow_const fun t ht => Or.inl (hden t ht).ne'
  have hleft : IntervalIntegrable (fun a : ℝ =>
    ((Real.pi - Real.arccos (1 - 2 * x / a)) / Real.pi) * (1 / (4 * a ^ ((3 : ℝ) / 2)))) volume x 1 := by
    refine ContinuousOn.intervalIntegrable_of_Icc hx₁ ?_
    have hdiv : ContinuousOn (fun a : ℝ => (2 * x) / a) (Icc x 1) :=
      continuousOn_const.div continuousOn_id fun t ht => (hden t ht).ne'
    apply ((continuousOn_const.sub (Real.continuous_arccos.comp_continuousOn
      (continuousOn_const.sub hdiv))).div_const _).mul
    exact continuousOn_const.div (continuousOn_const.mul hrpow) fun t ht => by
      have := hden t ht
      positivity
  have hright : IntervalIntegrable (fun t : ℝ =>
    Real.sqrt (1 - t) / (2 * Real.pi * t ^ ((3 : ℝ) / 2))) volume x 1 := by
    refine ((Real.continuous_sqrt.comp_continuousOn (continuousOn_const.sub continuousOn_id)).div
      (continuousOn_const.mul hrpow) ?_).intervalIntegrable_of_Icc hx₁
    intro t ht
    exact mul_ne_zero (by positivity) (Real.rpow_pos_of_pos (hden t ht) _).ne'
  have hL : ContinuousOn (leftPrimitive x) (Icc x 1) := by
    unfold leftPrimitive tailAngle invRoot
    have hd : ∀ t ∈ Icc x 1, t ≠ 0 := fun t ht => (hden t ht).ne'
    have her : ∀ t ∈ Icc x 1, Real.sqrt t ≠ 0 := fun t ht => (Real.sqrt_pos.mpr (hden t ht)).ne'
    fun_prop
  have hR : ContinuousOn rightPrimitive (Icc x 1) := by
    unfold rightPrimitive tailAngle
    have hd : ∀ t ∈ Icc x 1, t ≠ 0 := fun t ht => (hden t ht).ne'
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx₁ hL
    (fun a ha => hasDerivAt_leftPrimitive hx ha.1) hleft,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx₁ hR
    (fun t ht => hasDerivAt_rightPrimitive (hx.trans ht.1) ht.2) hright]
  have hAngle : tailAngle 1 = 0 := by
    unfold tailAngle
    rw [show 1 - 2 * (1 : ℝ) = -1 by norm_num, Real.arccos_neg_one, sub_self, zero_div]
  have hself : leftPrimitive x x = 0 := by simp [leftPrimitive, div_self hx.ne', hAngle]
  have hone : rightPrimitive 1 = 0 := by simp [rightPrimitive, hAngle]
  rw [hself, hone, sub_zero, zero_sub]
  simp [leftPrimitive, rightPrimitive, invRoot]
  ring

private noncomputable def νRight : Measure ℝ :=
  (volume.restrict (Set.Icc (1 / 4 : ℝ) 1)).withDensity (fun t => ENNReal.ofReal (ρRight t))

private lemma measurable_ρRight : Measurable ρRight := by
  unfold ρRight
  exact (Real.continuous_sqrt.measurable.comp (measurable_const.sub measurable_id)).div
    (measurable_const.mul (measurable_id.pow_const _))

private lemma continuousOn_ρRight : ContinuousOn ρRight (Set.Icc (1 / 4 : ℝ) 1) := by
  unfold ρRight
  refine ContinuousOn.div ?_ (continuousOn_const.mul ?_) fun t ht => ?_
  · exact Real.continuous_sqrt.comp_continuousOn (continuousOn_const.sub continuousOn_id)
  · exact ContinuousOn.rpow_const continuousOn_id fun t ht => Or.inl (by linarith [ht.1])
  · have ht_pos : 0 < t := by linarith [ht.1]
    positivity

private lemma μ_Icc_x_one {x : ℝ} (hx : x ∈ Set.Icc (1 / 4 : ℝ) 1) :
    μ (Set.Icc x 1) = νRight (Set.Icc x 1) := by
  have hx_pos : 0 < x := by linarith [hx.1]
  have hLHS : μ (Set.Icc x 1) =
      ∫⁻ a in Set.Ioo x 1,
        ENNReal.ofReal (((Real.pi - Real.arccos (1 - 2 * x / a)) / Real.pi) * w a) := by
    rw [μ, Measure.map_apply continuous_Φ.measurable measurableSet_Icc,
      Measure.prod_apply (measurableSet_Icc.preimage continuous_Φ.measurable)]
    have hslice : ∀ᵐ a ∂μA,
        μΘ (Prod.mk a ⁻¹' (Φ ⁻¹' Set.Icc x 1)) =
          (Set.Ioo x 1).indicator
            (fun a => ENNReal.ofReal ((Real.pi - Real.arccos (1 - 2 * x / a)) / Real.pi)) a := by
      have hae1 : ∀ᵐ a ∂μA, a ∈ Set.Icc (1 / 4 : ℝ) 1 := by rw [ae_iff]; exact μA_compl_Icc
      have hsing_x : μA {x} = 0 := by
        rw [μA, withDensity_apply _ (measurableSet_singleton x),
          Measure.restrict_restrict (measurableSet_singleton x)]
        exact setLIntegral_measure_zero _ _ (measure_mono_null Set.inter_subset_left Real.volume_singleton)
      have hsing_1 : μA {1} = 0 := by
        rw [μA, withDensity_apply _ (measurableSet_singleton 1),
          Measure.restrict_restrict (measurableSet_singleton 1)]
        exact setLIntegral_measure_zero _ _ (measure_mono_null Set.inter_subset_left Real.volume_singleton)
      have hae_ne : ∀ᵐ a ∂μA, a ≠ x ∧ a ≠ 1 := by
        rw [ae_iff]
        have hsub : {a : ℝ | ¬ (a ≠ x ∧ a ≠ 1)} ⊆ {x} ∪ {1} := by
          intro a ha; simp only [Set.mem_ofPred_eq, not_and_or, not_not] at ha; exact ha
        exact measure_mono_null hsub (measure_union_null hsing_x hsing_1)
      filter_upwards [hae1, hae_ne] with a ha ⟨hax, ha1⟩
      by_cases hxa : x < a
      · have ha_oo : a ∈ Set.Ioo x 1 := ⟨hxa, lt_of_le_of_ne ha.2 ha1⟩
        rw [Set.indicator_of_mem ha_oo]
        have ha_pos : 0 < a := lt_trans hx_pos hxa
        have hu : 1 - 2 * x / a ∈ Set.Icc (-1 : ℝ) 1 := by
          have h1 : 0 ≤ 2 * x / a := by positivity
          have h2 : 2 * x / a ≤ 2 := by rw [div_le_iff₀ ha_pos]; linarith
          exact ⟨by linarith, by linarith⟩
        have hae_set : (Prod.mk a ⁻¹' (Φ ⁻¹' Set.Icc x 1)) =ᵐ[μΘ]
            Set.Icc (Real.arccos (1 - 2 * x / a)) Real.pi := by
          have hθae : ∀ᵐ θ ∂μΘ, θ ∈ Set.Icc (0 : ℝ) Real.pi := by rw [ae_iff]; exact μΘ_compl_Icc
          filter_upwards [hθae] with θ hθ
          apply propext
          change (x ≤ (a / 2) * (1 - Real.cos θ) ∧ (a / 2) * (1 - Real.cos θ) ≤ 1) ↔
            (Real.arccos (1 - 2 * x / a) ≤ θ ∧ θ ≤ Real.pi)
          have hle1 : (a / 2) * (1 - Real.cos θ) ≤ 1 := by
            nlinarith [Real.neg_one_le_cos θ, Real.cos_le_one θ, ha.1, ha.2]
          have hge : x ≤ (a / 2) * (1 - Real.cos θ) ↔ Real.cos θ ≤ 1 - 2 * x / a := by
            have : x ≤ (a / 2) * (1 - Real.cos θ) ↔ 2 * x / a ≤ 1 - Real.cos θ := by
              rw [div_le_iff₀ ha_pos]; constructor <;> intro h <;> linarith
            rw [this]; constructor <;> intro h <;> linarith
          rw [hge, cos_le_iff_arccos_le hu hθ]
          exact ⟨fun h => ⟨h.1, hθ.2⟩, fun h => ⟨h.1, hle1⟩⟩
        rw [measure_congr hae_set, μΘ_Icc_eq (Real.arccos_nonneg _) le_rfl]
      · have hnot : a ∉ Set.Ioo x 1 := fun h => hxa h.1
        rw [Set.indicator_of_notMem hnot]
        have hlt : a < x := lt_of_le_of_ne (not_lt.mp hxa) hax
        have hempty : (Prod.mk a ⁻¹' (Φ ⁻¹' Set.Icc x 1)) = ∅ := by
          ext θ; simp only [Set.mem_preimage, Set.mem_Icc, Set.mem_empty_iff_false, iff_false]
          rintro ⟨h1, _⟩
          have hle : Φ (a, θ) ≤ a := by
            dsimp [Φ]; nlinarith [Real.neg_one_le_cos θ, Real.cos_le_one θ, ha.1]
          linarith
        rw [hempty, measure_empty]
    have hmeas_ind : Measurable ((Set.Ioo x 1).indicator
        (fun a => ENNReal.ofReal ((Real.pi - Real.arccos (1 - 2 * x / a)) / Real.pi))) :=
      (ENNReal.measurable_ofReal.comp
        ((measurable_const.sub (Real.continuous_arccos.measurable.comp
          (measurable_const.sub (measurable_const.div measurable_id)))).div_const _)).indicator
        measurableSet_Ioo
    rw [lintegral_congr_ae hslice, μA,
      lintegral_withDensity_eq_lintegral_mul _ measurable_w.ennreal_ofReal hmeas_ind]
    have hmul_ind :
        ((fun a => ENNReal.ofReal (w a)) *
          (Set.Ioo x 1).indicator (fun a => ENNReal.ofReal ((Real.pi - Real.arccos (1 - 2 * x / a)) / Real.pi))) =
        (Set.Ioo x 1).indicator (fun a =>
          ENNReal.ofReal (((Real.pi - Real.arccos (1 - 2 * x / a)) / Real.pi) * w a)) := by
      ext a
      by_cases ha : a ∈ Set.Ioo x 1
      · simp only [Pi.mul_apply, Set.indicator_of_mem ha]
        rw [← ENNReal.ofReal_mul (w_nonneg (lt_trans hx_pos ha.1).le), mul_comm]
      · simp only [Pi.mul_apply, Set.indicator_of_notMem ha, mul_zero]
    rw [hmul_ind, lintegral_indicator measurableSet_Ioo,
      Measure.restrict_restrict measurableSet_Ioo,
      Set.inter_eq_left.mpr (Set.Ioo_subset_Icc_self.trans (Set.Icc_subset_Icc hx.1 le_rfl))]
  have hRHS : νRight (Set.Icc x 1) =
      ∫⁻ t in Set.Ioo x 1, ENNReal.ofReal (ρRight t) := by
    rw [νRight, withDensity_apply _ measurableSet_Icc,
      Measure.restrict_restrict measurableSet_Icc,
      Set.inter_eq_left.mpr (Set.Icc_subset_Icc hx.1 le_rfl)]
    exact setLIntegral_congr Ioo_ae_eq_Icc.symm
  rw [hLHS, hRHS]
  have hcontA : ContinuousOn (fun a : ℝ =>
      ((Real.pi - Real.arccos (1 - 2 * x / a)) / Real.pi) * w a) (Set.Icc x 1) := by
    have hdiv : ContinuousOn (fun a : ℝ => 2 * x / a) (Set.Icc x 1) :=
      continuousOn_const.div continuousOn_id fun a ha => (hx_pos.trans_le ha.1).ne'
    exact ((continuousOn_const.sub (Real.continuous_arccos.comp_continuousOn
      (continuousOn_const.sub hdiv))).div_const _).mul
      (continuousOn_w.mono (Set.Icc_subset_Icc hx.1 le_rfl))
  have hcontB := continuousOn_ρRight.mono (Set.Icc_subset_Icc hx.1 le_rfl)
  have hAint := (hcontA.integrableOn_compact (μ := volume) isCompact_Icc).mono_set Set.Ioo_subset_Icc_self
  have hBint := (hcontB.integrableOn_compact (μ := volume) isCompact_Icc).mono_set Set.Ioo_subset_Icc_self
  have hAnn : 0 ≤ᵐ[volume.restrict (Set.Ioo x 1)] (fun a : ℝ =>
      ((Real.pi - Real.arccos (1 - 2 * x / a)) / Real.pi) * w a) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with a ha
    exact mul_nonneg (div_nonneg (sub_nonneg.mpr (Real.arccos_le_pi _)) Real.pi_pos.le)
      (w_nonneg (hx_pos.trans ha.1).le)
  have hBnn : 0 ≤ᵐ[volume.restrict (Set.Ioo x 1)] ρRight := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    unfold ρRight
    have ht₀ := hx_pos.trans ht.1
    positivity
  rw [← ofReal_integral_eq_lintegral_ofReal hAint hAnn,
    ← ofReal_integral_eq_lintegral_ofReal hBint hBnn]
  simp only [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hx.2]
  exact congrArg ENNReal.ofReal (davies_right_tail_exchange hx_pos hx.2)

private lemma μ_restrict_right_eq : μ.restrict (Set.Icc (1 / 4 : ℝ) 1) = νRight := by
  refine Measure.ext_of_Ici _ _ fun x => ?_
  let a := max x (1 / 4 : ℝ)
  have hset : Set.Ici x ∩ Set.Icc (1 / 4 : ℝ) 1 = Set.Icc a 1 := by
    ext t
    simp [a, and_assoc]
  have hs (S : Set ℝ) (hS : MeasurableSet S) : νRight S = νRight (S ∩ Set.Icc (1 / 4 : ℝ) 1) := by
    simp only [νRight, withDensity_apply _ hS, withDensity_apply _ (hS.inter measurableSet_Icc),
      Measure.restrict_restrict hS, Measure.restrict_restrict (hS.inter measurableSet_Icc),
      Set.inter_assoc, Set.inter_self]
  rw [Measure.restrict_apply measurableSet_Ici, hs _ measurableSet_Ici, hset]
  by_cases ha : a ≤ 1
  · exact μ_Icc_x_one ⟨le_max_right _ _, ha⟩
  · rw [Set.Icc_eq_empty_of_lt (lt_of_not_ge ha), measure_empty, measure_empty]

private lemma μ_quarter_null : μ ({(1 / 4 : ℝ)}) = 0 := by
  have hS : ({(1 / 4 : ℝ)} : Set ℝ) ⊆ Set.Icc (1 / 4 : ℝ) 1 :=
    Set.singleton_subset_iff.2 ⟨le_rfl, by norm_num⟩
  calc
    μ {(1 / 4 : ℝ)} = (μ.restrict (Set.Icc (1 / 4 : ℝ) 1)) {(1 / 4 : ℝ)} := by
      rw [Measure.restrict_apply (measurableSet_singleton _), Set.inter_eq_left.mpr hS]
    _ = 0 := by
      rw [μ_restrict_right_eq, νRight, withDensity_apply _ (measurableSet_singleton _),
        Measure.restrict_restrict (measurableSet_singleton _)]
      exact setLIntegral_measure_zero _ _ (measure_mono_null Set.inter_subset_left Real.volume_singleton)

private lemma μ_positive_left : 0 < (μ (Set.Icc (0 : ℝ) (1 / 4))).toReal := by
  have hA : μA (Set.Icc (1 / 4 : ℝ) 1) = ENNReal.ofReal (1 / 2) := by
    have h := measure_add_measure_compl (μ := μA) (s := Set.Icc (1 / 4 : ℝ) 1) measurableSet_Icc
    rw [μA_compl_Icc, add_zero, μA_univ] at h
    exact h
  have hΘ : Real.pi / 3 ≤ Real.pi := by linarith [Real.pi_pos]
  have hsub : Set.Icc (1 / 4 : ℝ) 1 ×ˢ Set.Icc 0 (Real.pi / 3) ⊆
      Φ ⁻¹' Set.Icc (0 : ℝ) (1 / 4) := by
    rintro ⟨a, θ⟩ ⟨ha, hθ⟩
    have hcos : (1 / 2 : ℝ) ≤ Real.cos θ := by
      rw [← Real.cos_pi_div_three]
      exact Real.strictAntiOn_cos.antitoneOn ⟨hθ.1, hθ.2.trans hΘ⟩ ⟨by positivity, hΘ⟩ hθ.2
    have hnn : 0 ≤ 1 - Real.cos θ := sub_nonneg.mpr (Real.cos_le_one θ)
    change 0 ≤ (a / 2) * (1 - Real.cos θ) ∧ (a / 2) * (1 - Real.cos θ) ≤ 1 / 4
    refine ⟨mul_nonneg (by linarith [ha.1]) hnn, ?_⟩
    exact (mul_le_mul (by linarith [ha.2] : a / 2 ≤ 1 / 2)
      (by linarith : 1 - Real.cos θ ≤ 1 / 2) hnn (by norm_num)).trans_eq (by norm_num)
  apply ENNReal.toReal_pos _ (measure_ne_top μ _)
  rw [μ, Measure.map_apply continuous_Φ.measurable measurableSet_Icc]
  apply ne_of_gt ((measure_mono hsub).trans_lt' ?_)
  rw [Measure.prod_prod, hA, μΘ_Icc_eq (by norm_num) hΘ]
  exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
    (ENNReal.ofReal_pos.mpr (by rw [sub_zero]; positivity)).ne'

private lemma integral_μ_right (f : ℝ → ℝ) (_hf : Continuous f) :
    ∫ t in Set.Icc (1 / 4 : ℝ) 1, f t ∂μ =
      ∫ t in (1 / 4 : ℝ)..1, f t * (Real.sqrt (1 - t) / (2 * Real.pi * t ^ ((3 : ℝ) / 2))) := by
  rw [μ_restrict_right_eq, νRight,
    integral_withDensity_eq_integral_toReal_smul measurable_ρRight.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
    MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num)]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards with t ht
  rw [Set.uIoc_of_le (by norm_num : (1 / 4 : ℝ) ≤ 1)] at ht
  have ht_pos : 0 < t := by linarith [ht.1]
  have hnn : 0 ≤ ρRight t := by dsimp [ρRight]; positivity
  rw [ENNReal.toReal_ofReal hnn, smul_eq_mul, mul_comm]
  rfl


private lemma integrable_log_abs_sin (a b : ℝ) :
    IntervalIntegrable (fun u => Real.log |Real.sin u|) volume a b := by
  simp_rw [Real.log_abs]
  change IntervalIntegrable (Real.log ∘ Real.sin) volume a b
  exact _root_.intervalIntegrable_log_sin

private lemma integral_log_abs_sin_pi :
    ∫ u in (0 : ℝ)..Real.pi, Real.log |Real.sin u| = -Real.pi * Real.log 2 := by
  simp_rw [Real.log_abs]
  rw [_root_.integral_log_sin_zero_pi]
  ring

private lemma integrable_log_abs_sin_shift_half (φ : ℝ) :
    IntervalIntegrable (fun θ => Real.log |Real.sin ((θ + φ) / 2)|) volume 0 Real.pi ∧
    IntervalIntegrable (fun θ => Real.log |Real.sin ((θ - φ) / 2)|) volume 0 Real.pi := by
  constructor
  · have h := IntervalIntegrable.comp_mul_left (integrable_log_abs_sin (φ / 2) ((Real.pi + φ) / 2))
      (c := (1 / 2 : ℝ))
    have h2 := IntervalIntegrable.comp_add_right h φ
    have heq : (fun θ => Real.log |Real.sin ((1 / 2 : ℝ) * (θ + φ))|) =
        (fun θ => Real.log |Real.sin ((θ + φ) / 2)|) := by ext θ; congr 2; ring
    have ha1 : (φ / 2) / (1 / 2 : ℝ) - φ = 0 := by ring
    have ha2 : ((Real.pi + φ) / 2) / (1 / 2 : ℝ) - φ = Real.pi := by ring
    rwa [heq, ha1, ha2] at h2
  · have h := IntervalIntegrable.comp_mul_left (integrable_log_abs_sin ((-φ) / 2) ((Real.pi - φ) / 2))
      (c := (1 / 2 : ℝ))
    have h2 := IntervalIntegrable.comp_sub_right h φ
    have heq : (fun θ => Real.log |Real.sin ((1 / 2 : ℝ) * (θ - φ))|) =
        (fun θ => Real.log |Real.sin ((θ - φ) / 2)|) := by ext θ; congr 2; ring
    have ha1 : ((-φ) / 2) / (1 / 2 : ℝ) + φ = 0 := by ring
    have ha2 : ((Real.pi - φ) / 2) / (1 / 2 : ℝ) + φ = Real.pi := by ring
    rwa [heq, ha1, ha2] at h2

private lemma ae_sin_shift_ne_zero (φ : ℝ) :
    ∀ᵐ θ ∂(volume : Measure ℝ), Real.sin ((θ + φ) / 2) ≠ 0 := by
  rw [ae_iff]
  refine ((Set.countable_range (fun n : ℤ => 2 * (n : ℝ) * Real.pi - φ)).mono ?_).measure_zero _
  intro θ hθ
  change ¬ Real.sin ((θ + φ) / 2) ≠ 0 at hθ
  obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.mp (not_not.mp hθ)
  exact ⟨n, by linarith⟩

private lemma ae_log_cos_diff (φ : ℝ) : ∀ᵐ θ ∂(volume : Measure ℝ),
    Real.cos φ - Real.cos θ ≠ 0 ∧ Real.log |Real.cos φ - Real.cos θ| =
      Real.log 2 + Real.log |Real.sin ((θ + φ) / 2)| + Real.log |Real.sin ((θ - φ) / 2)| := by
  have hminus : ∀ᵐ θ ∂(volume : Measure ℝ), Real.sin ((θ - φ) / 2) ≠ 0 := by
    simpa only [sub_eq_add_neg] using ae_sin_shift_ne_zero (-φ)
  filter_upwards [ae_sin_shift_ne_zero φ, hminus] with θ h₁ h₂
  have h : Real.cos φ - Real.cos θ = 2 * Real.sin ((θ + φ) / 2) * Real.sin ((θ - φ) / 2) := by
    rw [Real.cos_sub_cos,
      show (φ + θ) / 2 = (θ + φ) / 2 by ring,
      show (φ - θ) / 2 = -((θ - φ) / 2) by ring, Real.sin_neg]
    ring
  rw [h]
  refine ⟨mul_ne_zero (mul_ne_zero (by norm_num) h₁) h₂, ?_⟩
  rw [abs_mul, abs_mul, abs_of_pos (by norm_num : 0 < (2 : ℝ)),
    Real.log_mul (by positivity) (abs_ne_zero.mpr h₂), Real.log_mul (by norm_num) (abs_ne_zero.mpr h₁)]

private lemma log_cos_diff_data (φ : ℝ) :
    IntervalIntegrable (fun θ => Real.log |Real.cos φ - Real.cos θ|) volume 0 Real.pi ∧
      (∫ θ in (0 : ℝ)..Real.pi, Real.log |Real.cos φ - Real.cos θ|) = -Real.pi * Real.log 2 := by
  obtain ⟨h1, h2⟩ := integrable_log_abs_sin_shift_half φ
  have heq : (fun θ => Real.log |Real.cos φ - Real.cos θ|) =ᵐ[volume]
      (fun θ => Real.log 2 + Real.log |Real.sin ((θ + φ) / 2)| + Real.log |Real.sin ((θ - φ) / 2)|) :=
    (ae_log_cos_diff φ).mono (fun _ h => h.2)
  refine ⟨((intervalIntegrable_const.add h1).add h2).congr_ae (ae_restrict_of_ae heq.symm), ?_⟩
  have hae := heq.mono (fun θ h (_ : θ ∈ Set.uIoc (0 : ℝ) Real.pi) => h)
  rw [intervalIntegral.integral_congr_ae hae,
    intervalIntegral.integral_add (intervalIntegrable_const.add h1) h2,
    intervalIntegral.integral_add intervalIntegrable_const h1,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  have hint1 : ∫ θ in (0 : ℝ)..Real.pi, Real.log |Real.sin ((θ + φ) / 2)| =
      2 * ∫ u in (φ / 2)..((Real.pi + φ) / 2), Real.log |Real.sin u| := by
    have hcomp := intervalIntegral.integral_comp_mul_left (fun u => Real.log |Real.sin u|)
      (a := φ) (b := Real.pi + φ) (c := (1 / 2 : ℝ)) (by norm_num)
    have hshift := intervalIntegral.integral_comp_add_right
      (fun θ => Real.log |Real.sin ((1 / 2 : ℝ) * θ)|) φ (a := 0) (b := Real.pi)
    simp only [zero_add] at hshift
    have heq : (fun θ => Real.log |Real.sin ((θ + φ) / 2)|) =
        (fun θ => Real.log |Real.sin ((1 / 2 : ℝ) * (θ + φ))|) := by ext θ; congr 2; ring
    rw [heq, hshift, hcomp]
    simp only [one_div, inv_inv, smul_eq_mul, inv_mul_eq_div]
  have hint2 : ∫ θ in (0 : ℝ)..Real.pi, Real.log |Real.sin ((θ - φ) / 2)| =
      2 * ∫ u in ((φ - Real.pi) / 2)..(φ / 2), Real.log |Real.sin u| := by
    have hcomp := intervalIntegral.integral_comp_mul_left (fun u => Real.log |Real.sin u|)
      (a := -φ) (b := Real.pi - φ) (c := (1 / 2 : ℝ)) (by norm_num)
    have hshift := intervalIntegral.integral_comp_sub_right
      (fun θ => Real.log |Real.sin ((1 / 2 : ℝ) * θ)|) φ (a := 0) (b := Real.pi)
    simp only [zero_sub] at hshift
    have heq : (fun θ => Real.log |Real.sin ((θ - φ) / 2)|) =
        (fun θ => Real.log |Real.sin ((1 / 2 : ℝ) * (θ - φ))|) := by ext θ; congr 2; ring
    rw [heq, hshift, hcomp]
    simp only [one_div, inv_inv, smul_eq_mul, inv_mul_eq_div]
    congr 1
    have hneg := intervalIntegral.integral_comp_neg (fun u => Real.log |Real.sin u|)
      (a := (-φ) / 2) (b := (Real.pi - φ) / 2)
    have heven : (fun u => Real.log |Real.sin (-u)|) = (fun u => Real.log |Real.sin u|) := by
      ext u; simp [Real.sin_neg]
    rw [heven] at hneg
    rw [hneg]
    congr 1 <;> ring
  rw [hint1, hint2, add_assoc, ← mul_add, add_comm (∫ u in (φ / 2)..((Real.pi + φ) / 2), _),
    intervalIntegral.integral_add_adjacent_intervals
      (integrable_log_abs_sin _ _) (integrable_log_abs_sin _ _)]
  have hper : Function.Periodic (fun u => Real.log |Real.sin u|) Real.pi := by
    intro u; simp [Real.sin_add_pi]
  have hper_int := hper.intervalIntegral_add_eq ((φ - Real.pi) / 2) 0
  rw [zero_add, show (φ - Real.pi) / 2 + Real.pi = (Real.pi + φ) / 2 by ring] at hper_int
  rw [hper_int, integral_log_abs_sin_pi]
  ring

private lemma μΘ_log_data {y a : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) (1 / 4))
    (ha : a ∈ Set.Icc (1 / 4 : ℝ) 1) :
    Integrable (fun θ => Real.log |y - Φ (a, θ)|) μΘ ∧
      (∫ θ, Real.log |y - Φ (a, θ)| ∂μΘ) = Real.log (a / 4) ∧
      ∀ᵐ θ ∂μΘ, y - Φ (a, θ) ≠ 0 := by
  have ha_pos : 0 < a := by linarith [ha.1]
  have hu : 1 - 2 * y / a ∈ Set.Icc (-1 : ℝ) 1 := by
    have h1 : 0 ≤ 2 * y / a := div_nonneg (by linarith [hy.1]) ha_pos.le
    have h2 : 2 * y / a ≤ 2 := by rw [div_le_iff₀ ha_pos]; linarith [hy.2, ha.1]
    exact ⟨by linarith, by linarith⟩
  let φ := Real.arccos (1 - 2 * y / a)
  have hy_eq : y = (a / 2) * (1 - Real.cos φ) := by
    dsimp [φ]
    rw [Real.cos_arccos hu.1 hu.2]; field_simp [ha_pos.ne']; ring
  have hsub (θ : ℝ) : y - Φ (a, θ) = (a / 2) * (Real.cos θ - Real.cos φ) := by
    dsimp [Φ]
    rw [hy_eq]
    ring
  have hvol : ∀ᵐ θ ∂(volume : Measure ℝ), y - Φ (a, θ) ≠ 0 ∧
      Real.log |y - Φ (a, θ)| = Real.log (a / 2) + Real.log |Real.cos φ - Real.cos θ| := by
    filter_upwards [ae_log_cos_diff φ] with θ h
    have hne := h.1
    refine ⟨?_, ?_⟩
    · rw [hsub]
      exact mul_ne_zero (by positivity) (sub_ne_zero.mpr (sub_ne_zero.mp hne).symm)
    · rw [hsub, abs_mul, abs_of_pos (by positivity : 0 < a / 2), abs_sub_comm,
        Real.log_mul (by positivity) (abs_ne_zero.mpr hne)]
  have hlog : (fun θ => Real.log |y - Φ (a, θ)|) =ᵐ[volume]
      (fun θ => Real.log (a / 2) + Real.log |Real.cos φ - Real.cos θ|) :=
    hvol.mono (fun _ h => h.2)
  obtain ⟨hcint, hcos⟩ := log_cos_diff_data φ
  have hInt := (intervalIntegrable_const.add hcint).congr_ae (ae_restrict_of_ae hlog.symm)
  have hac : μΘ ≪ (volume.restrict (Set.Icc (0 : ℝ) Real.pi)) :=
    withDensity_absolutelyContinuous _ _
  refine ⟨?_, ?_, hac.ae_le (ae_restrict_of_ae (hvol.mono (fun _ h => h.1)))⟩
  · rw [μΘ, integrable_withDensity_iff_integrable_smul₀' measurable_const.aemeasurable
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le Real.pi_pos.le] at hInt
    simpa only [smul_eq_mul] using hInt.const_mul (ENNReal.ofReal (1 / Real.pi)).toReal
  · have hae := hlog.mono (fun θ h (_ : θ ∈ Set.uIoc (0 : ℝ) Real.pi) => h)
    rw [integral_μΘ_eq, intervalIntegral.integral_congr_ae hae,
      intervalIntegral.integral_add intervalIntegrable_const hcint, intervalIntegral.integral_const,
      sub_zero, smul_eq_mul, hcos,
      show Real.log (a / 4) = Real.log (a / 2) - Real.log 2 by
        rw [← Real.log_div (by positivity) (by norm_num)]; congr 1; ring]
    field_simp [Real.pi_ne_zero] <;> ring

private lemma abs_Φ_diff_le_one {y a : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) (1 / 4))
    (ha : a ∈ Set.Icc (1 / 4 : ℝ) 1) (θ : ℝ) : |y - Φ (a, θ)| ≤ 1 := by
  have h0 : 0 ≤ Φ (a, θ) := by dsimp [Φ]; nlinarith [Real.cos_le_one θ, ha.1]
  have h1 : Φ (a, θ) ≤ 1 := by dsimp [Φ]; nlinarith [Real.neg_one_le_cos θ, ha.1, ha.2]
  rw [abs_le]
  constructor <;> linarith [hy.1, hy.2]

private lemma log_potential_bound {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) (1 / 4))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℝ, 0 < M ∧
      ∫ t in Set.Icc (0 : ℝ) 1, Real.log (max |y - t| (Real.exp (-M))) ∂μ ≤
        1 - 3 * Real.log 2 + ε := by
  let g : ℕ → ℝ × ℝ → ℝ := fun n p => Real.log (max |y - Φ p| (Real.exp (-((n : ℝ) + 1))))
  let gLim : ℝ × ℝ → ℝ := fun p => Real.log |y - Φ p|
  have ha : ∀ᵐ a ∂μA, a ∈ Set.Icc (1 / 4 : ℝ) 1 := by rw [ae_iff]; exact μA_compl_Icc
  have hdata := ha.mono (fun _ ha => μΘ_log_data hy ha)
  have hdiff : Measurable (fun p : ℝ × ℝ => y - Φ p) := measurable_const.sub continuous_Φ.measurable
  have hbound_le1 : ∀ᵐ p ∂(μA.prod μΘ), |y - Φ p| ≤ 1 :=
    (Measure.ae_prod_iff_ae_ae (measurableSet_le hdiff.abs measurable_const)).2
      (ha.mono (fun a ha => ae_of_all μΘ (abs_Φ_diff_le_one hy ha)))
  have hne_ae : ∀ᵐ p ∂(μA.prod μΘ), y - Φ p ≠ 0 :=
    (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun hdiff measurable_const).compl).2
      (hdata.mono (fun _ h => h.2.2))
  have hgLim_int : Integrable gLim (μA.prod μΘ) := by
    have hnorm : (fun a => ∫ θ, ‖gLim (a, θ)‖ ∂μΘ) =ᵐ[μA] (fun a => -Real.log (a / 4)) := by
      filter_upwards [ha, hdata] with a ha h
      have hn (θ : ℝ) : ‖gLim (a, θ)‖ = -gLim (a, θ) := by
        rw [Real.norm_eq_abs, abs_of_nonpos (Real.log_nonpos (abs_nonneg _)
          (abs_Φ_diff_le_one hy ha θ))]
      change (∫ θ, ‖gLim (a, θ)‖ ∂μΘ) = _
      rw [integral_congr_ae (ae_of_all μΘ hn), integral_neg]
      exact congrArg (fun z : ℝ => -z) h.2.1
    have houter : Integrable (fun a => -Real.log (a / 4)) μA := by
      refine Integrable.of_bound ((Real.measurable_log.comp (measurable_id.div_const _)).neg.aestronglyMeasurable)
        (Real.log 16) ?_
      filter_upwards [ha] with a ha
      have hlow := Real.log_le_log (by norm_num : 0 < (1 / 16 : ℝ)) (show 1 / 16 ≤ a / 4 by linarith [ha.1])
      rw [Real.log_div (by norm_num) (by norm_num), Real.log_one, zero_sub] at hlow
      rw [Real.norm_eq_abs, abs_of_nonneg (neg_nonneg.mpr
        (Real.log_nonpos (by linarith [ha.1]) (by linarith [ha.2])))]
      linarith
    exact (integrable_prod_iff (Real.measurable_log.comp hdiff.abs).aestronglyMeasurable).2
      ⟨hdata.mono (fun _ h => h.1), houter.congr hnorm.symm⟩
  have hint_lim : ∫ p, gLim p ∂(μA.prod μΘ) = 1 - 3 * Real.log 2 := by
    rw [integral_prod gLim hgLim_int, integral_congr_ae (hdata.mono (fun _ h => h.2.1)),
      integral_μA_eq, integral_log_div_four_mul_w]
  have htendsto : Tendsto (fun n : ℕ => ∫ p, g n p ∂(μA.prod μΘ)) atTop (𝓝 (1 - 3 * Real.log 2)) := by
    rw [← hint_lim]
    refine tendsto_integral_of_dominated_convergence (bound := fun p => ‖gLim p‖) ?_ ?_ ?_ ?_
    · intro n
      refine (Real.measurable_log.comp ?_).aestronglyMeasurable
      exact (continuous_abs.measurable.comp (measurable_const.sub continuous_Φ.measurable)).max
        measurable_const
    · exact hgLim_int.norm
    · intro n
      filter_upwards [hbound_le1, hne_ae] with p hp1 hpne
      have habs_pos : 0 < |y - Φ p| := abs_pos.mpr hpne
      have hexp_le1 : Real.exp (-((n : ℝ) + 1)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
      have hmax_le1 : max |y - Φ p| (Real.exp (-((n : ℝ) + 1))) ≤ 1 := max_le hp1 hexp_le1
      have hmax_ge : |y - Φ p| ≤ max |y - Φ p| (Real.exp (-((n : ℝ) + 1))) := le_max_left _ _
      have hg_nonpos : g n p ≤ 0 := Real.log_nonpos (lt_of_lt_of_le habs_pos hmax_ge).le hmax_le1
      have hg_ge : gLim p ≤ g n p := Real.log_le_log habs_pos hmax_ge
      have hlim_nonpos : gLim p ≤ 0 := Real.log_nonpos habs_pos.le hp1
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonpos hg_nonpos, abs_of_nonpos hlim_nonpos]
      linarith
    · filter_upwards [hne_ae] with p hpne
      have habs_pos : 0 < |y - Φ p| := abs_pos.mpr hpne
      have hexp0 : Tendsto (fun n : ℕ => Real.exp (-((n : ℝ) + 1))) atTop (𝓝 0) := by
        have hneg : Tendsto (fun n : ℕ => -((n : ℝ) + 1)) atTop atBot :=
          tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        exact Real.tendsto_exp_atBot.comp hneg
      have hev : ∀ᶠ n : ℕ in atTop, Real.exp (-((n : ℝ) + 1)) ≤ |y - Φ p| :=
        hexp0.eventually (Iic_mem_nhds habs_pos)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hev] with n hn
      dsimp [g, gLim]
      rw [max_eq_left hn]
  have hev := htendsto.eventually (Iio_mem_nhds (show 1 - 3 * Real.log 2 < 1 - 3 * Real.log 2 + ε by linarith))
  obtain ⟨n, hn⟩ := hev.exists
  refine ⟨(n : ℝ) + 1, by positivity, ?_⟩
  have hmap_int : ∫ t in Set.Icc (0 : ℝ) 1, Real.log (max |y - t| (Real.exp (-((n : ℝ) + 1)))) ∂μ =
      ∫ p, g n p ∂(μA.prod μΘ) := by
    have hae_Icc : (Set.Icc (0 : ℝ) 1 : Set ℝ) =ᵐ[μ] Set.univ := by
      rw [ae_eq_set]
      exact ⟨measure_mono_null (fun _ h => h.2 trivial) measure_empty,
        measure_mono_null (fun _ h => h.2) μ_compl_Icc⟩
    rw [setIntegral_congr_set hae_Icc, Measure.restrict_univ, μ]
    have hcont_f : Continuous (fun t : ℝ => Real.log (max |y - t| (Real.exp (-((n : ℝ) + 1))))) := by
      refine Continuous.log ?_ fun t => (lt_of_lt_of_le (Real.exp_pos _) (le_max_right _ _)).ne'
      exact (continuous_abs.comp (continuous_const.sub continuous_id)).max continuous_const
    exact integral_map continuous_Φ.measurable.aemeasurable hcont_f.aestronglyMeasurable
  rw [hmap_int]
  exact hn.le

end Erdos704DaviesR1H1R1H2

open Filter MeasureTheory Real Set Topology Erdos704DaviesR1H1R1H2
open scoped BigOperators Classical ENNReal

theorem OMA.Davies704Assembly.polynomial : OMA.R_Erdos704_erdos_704_variants_davies_lower_R1_H1_R1.H2 :=
  ⟨μ, inferInstance, μ_Icc_zero_one, μ_compl_Icc, integral_μ_right, μ_quarter_null,
    μ_positive_left,
    fun _ hy _ hε => log_potential_bound hy hε⟩

end

open Filter

theorem DaviesEvenPolynomial.certificates_eight : ∀ c ∈ Set.Ioo (0 : ℝ) 2, ∀ᶠ j : ℕ in atTop,
    DaviesEvenPolynomial.Certificate (8 * j) c := by
  intro c hc
  have ht : Tendsto (fun j : ℕ => 8 * j) atTop atTop := by
    refine tendsto_atTop.2 fun N => ?_
    filter_upwards [eventually_ge_atTop N] with j hj
    omega
  have h := OMA.R_Erdos704_erdos_704_variants_davies_lower_R1_H1_R1.main
    OMA.Davies704Assembly.bessel OMA.Davies704Assembly.polynomial c hc
  filter_upwards [ht.eventually h] with j hj
  exact hj ⟨4 * j, by omega⟩

end

-- DaviesJitterSpectrum
section



namespace DaviesH2

open MeasureTheory UnitAddTorus Finset

noncomputable def cellRepresentative (u : UnitAddCircle) : ℝ :=
  (AddCircle.equivIco 1 0 u).val

theorem cellRepresentative_cast (x : ℝ) :
    cellRepresentative (x : UnitAddCircle) = Int.fract x := by
  simp [cellRepresentative]

theorem measurable_cellRepresentative : Measurable cellRepresentative :=
  measurable_subtype_coe.comp (AddCircle.measurableEquivIco 1 0).measurable

noncomputable def fractionalPhase {ι : Type*} [Fintype ι] (φ : ι → ℝ)
    (u : UnitAddTorus ι) : ℂ :=
  Complex.exp ((↑(-(2 * Real.pi) * ∑ j, φ j * cellRepresentative (u j)) : ℂ) * Complex.I)

theorem measurable_fractionalPhase {ι : Type*} [Fintype ι] (φ : ι → ℝ) :
    Measurable (fractionalPhase φ) := by
  unfold fractionalPhase
  have hj (j : ι) : Measurable fun u : UnitAddTorus ι => cellRepresentative (u j) :=
    measurable_cellRepresentative.comp (measurable_pi_apply j)
  fun_prop

theorem norm_fractionalPhase {ι : Type*} [Fintype ι] (φ : ι → ℝ) (u : UnitAddTorus ι) :
    ‖fractionalPhase φ u‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

theorem fractionalPhase_memLp {ι : Type*} [Fintype ι] (φ : ι → ℝ) :
    MemLp (fractionalPhase φ) 2
      (Measure.pi (fun _ : ι => (AddCircle.haarAddCircle : Measure UnitAddCircle))) :=
  MemLp.of_bound (measurable_fractionalPhase φ).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun u => (norm_fractionalPhase φ u).le)

theorem fractionalPhase_fourier_mass {ι : Type*} [Fintype ι] (φ : ι → ℝ) :
    HasSum (fun n => ‖mFourierCoeff (fractionalPhase φ) n‖ ^ 2) 1 := by
  let μ := Measure.pi (fun _ : ι => (AddCircle.haarAddCircle : Measure UnitAddCircle))
  let hp := fractionalPhase_memLp φ
  let f := hp.toLp (fractionalPhase φ)
  have hf : ∀ᵐ u ∂μ, f u = fractionalPhase φ u := hp.coeFn_toLp
  have hc (n : ι → ℤ) : mFourierCoeff f n = mFourierCoeff (fractionalPhase φ) n := by
    unfold mFourierCoeff
    apply integral_congr_ae
    filter_upwards [hf] with u hu
    rw [hu]
  have hi : (∫ u, ‖f u‖ ^ 2 ∂μ) = 1 := by
    calc
      _ = ∫ _ : UnitAddTorus ι, (1 : ℝ) ∂μ := by
        apply integral_congr_ae
        filter_upwards [hf] with u hu
        simp [hu, norm_fractionalPhase]
      _ = 1 := by simp [μ]
  have hs := hasSum_sq_mFourierCoeff f
  change HasSum (fun n => ‖mFourierCoeff f n‖ ^ 2) (∫ u, ‖f u‖ ^ 2 ∂μ) at hs
  simpa only [hc, hi] using hs

end DaviesH2

end

-- DaviesCentralIntegral
section

open MeasureTheory Set Metric
open scoped ENNReal FourierTransform InnerProductSpace Pointwise

noncomputable section

namespace DaviesH2

private abbrev CentralSpace (d : ℕ) := EuclideanSpace ℝ (Fin d)
private abbrev CentralSphere (d : ℕ) := sphere (0 : CentralSpace d) 1
private abbrev centralSphereVolume (d : ℕ) : Measure (CentralSphere d) :=
  (volume : Measure (CentralSpace d)).toSphere

private def centralPhase (x : ℝ) : ℂ :=
  Complex.exp ((↑(2 * Real.pi * x) : ℂ) * Complex.I)

private theorem centralPhase_continuous : Continuous centralPhase := by
  unfold centralPhase
  fun_prop

@[simp] private theorem centralPhase_norm (x : ℝ) : ‖centralPhase x‖ = 1 := by
  simp [centralPhase, Complex.norm_exp, Complex.mul_re]

private def centralAngular {d : ℕ} (ξ : CentralSpace d) (r : ℝ) : ℂ :=
  ∫ x : CentralSphere d, centralPhase (r * inner ℝ ξ x.1) ∂centralSphereVolume d

private theorem centralAngular_continuous {d : ℕ} (ξ : CentralSpace d) :
    Continuous (centralAngular ξ) := by
  apply continuous_of_dominated (bound := fun _ => (1 : ℝ))
  · intro r
    exact (centralPhase_continuous.comp (by fun_prop)).aestronglyMeasurable
  · intro r
    exact ae_of_all _ (fun _ => by simp)
  · exact integrable_const 1
  · exact ae_of_all _ (fun _ => centralPhase_continuous.comp (by fun_prop))

private theorem centralAngular_norm {d : ℕ} (ξ : CentralSpace d) (r : ℝ) :
    ‖centralAngular ξ r‖ ≤ (centralSphereVolume d).real univ := by
  unfold centralAngular
  exact (norm_integral_le_integral_norm _).trans_eq (by simp)

private theorem central_polar {d : ℕ} (hd : 0 < d) (f : CentralSpace d → ℂ)
    (hf : Integrable f) :
    (∫ x, f x) = ∫ r in Ioi (0 : ℝ), (r ^ (d - 1)) •
      ∫ x : CentralSphere d, f (r • x.1) ∂centralSphereVolume d := by
  let : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  let μ : Measure (CentralSpace d) := volume
  let e := homeomorphUnitSphereProd (CentralSpace d)
  let f' (p : CentralSphere d × Ioi (0 : ℝ)) : ℂ := f (p.2.1 • p.1.1)
  have hcomp : f' ∘ e = fun x : ({(0 : CentralSpace d)}ᶜ : Set (CentralSpace d)) => f x.1 := by
    funext x
    change f ((e x).2.1 • (e x).1.1) = f x.1
    rw [← homeomorphUnitSphereProd_symm_apply_coe, e.symm_apply_apply]
  have hμ := μ.measurePreserving_homeomorphUnitSphereProd
  rw [show Module.finrank ℝ (CentralSpace d) = d by simp [CentralSpace]] at hμ
  calc
    (∫ x, f x) = ∫ x : ({(0 : CentralSpace d)}ᶜ : Set (CentralSpace d)),
        f x.1 ∂(μ.comap Subtype.val) := by
      rw [integral_subtype_comap (measurableSet_singleton _).compl f, restrict_compl_singleton]
    _ = ∫ p, f' p ∂(centralSphereVolume d).prod (.volumeIoiPow (d - 1)) := by
      convert hμ.integral_comp e.measurableEmbedding f' using 1
      exact congrArg (fun g => ∫ x, g x ∂(μ.comap Subtype.val)) hcomp.symm
    _ = ∫ r : Ioi (0 : ℝ), (∫ x : CentralSphere d, f (r.1 • x.1) ∂centralSphereVolume d)
          ∂Measure.volumeIoiPow (d - 1) := by
      apply integral_prod_symm f'
      apply (hμ.integrable_comp_emb e.measurableEmbedding).mp
      rw [hcomp]
      exact (integrableOn_iff_comap_subtypeVal (measurableSet_singleton _).compl).mp hf.integrableOn
    _ = _ := by
      simp only [Measure.volumeIoiPow, ENNReal.ofReal]
      rw [integral_withDensity_eq_integral_smul]
      · rw [integral_subtype_comap measurableSet_Ioi
          (fun r : ℝ => Real.toNNReal (r ^ (d - 1)) •
            ∫ x : CentralSphere d, f (r • x.1) ∂centralSphereVolume d)]
        apply setIntegral_congr_fun measurableSet_Ioi
        intro r hr
        dsimp only
        rw [NNReal.smul_def, Real.coe_toNNReal _ (pow_nonneg hr.out.le _)]
      · exact (measurable_subtype_coe.pow_const _).real_toNNReal

private def centralDensity (k : ℕ) (ξ : CentralSpace (2 * (k + 1))) (s : ℝ) : ℂ :=
  (Ioi (0 : ℝ)).indicator
    (fun s => (Real.exp (-s) * s ^ k / 2) • centralAngular ξ (Real.sqrt s)) s

private theorem centralDensity_integrable (k : ℕ) (ξ : CentralSpace (2 * (k + 1))) :
    Integrable (centralDensity k ξ) := by
  unfold centralDensity
  rw [integrable_indicator_iff measurableSet_Ioi]
  have hpow : IntegrableOn (fun s : ℝ => s ^ k * Real.exp (-s)) (Ioi 0) := by
    simpa [Real.rpow_natCast, Real.rpow_one, neg_mul, one_mul] using
      (integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := (k : ℝ)) (b := 1)
        (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by norm_num) (by norm_num))
  have h := hpow.const_mul ((centralSphereVolume (2 * (k + 1))).real univ / 2)
  have hAngular := centralAngular_continuous ξ
  apply h.mono' ((by fun_prop : Continuous
    (fun s : ℝ => (Real.exp (-s) * s ^ k / 2) • centralAngular ξ (Real.sqrt s))).aestronglyMeasurable)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  have hs0 : 0 ≤ s := hs.out.le
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  calc
    _ ≤ (Real.exp (-s) * s ^ k / 2) * (centralSphereVolume (2 * (k + 1))).real univ :=
      mul_le_mul_of_nonneg_left (centralAngular_norm ξ _) (by positivity)
    _ = _ := by ring

private theorem centralDensity_continuousAt_one (k : ℕ) (ξ : CentralSpace (2 * (k + 1))) :
    ContinuousAt (centralDensity k ξ) 1 := by
  apply ContinuousAt.congr
    (f := fun s : ℝ => (Real.exp (-s) * s ^ k / 2) • centralAngular ξ (Real.sqrt s))
  · have hAngular := centralAngular_continuous ξ
    fun_prop
  · filter_upwards [Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with s hs
    simp [centralDensity, hs]

/-- The complex parameter left after rescaling the major arc by the shell radius squared. -/
def centralArcParameter (u : ℝ) : ℂ := (Real.pi : ℂ)⁻¹ - 2 * (u : ℂ) * Complex.I

@[simp] private theorem centralArcParameter_re (u : ℝ) :
    (centralArcParameter u).re = Real.pi⁻¹ := by
  simp [centralArcParameter, Complex.sub_re, Complex.mul_re, Complex.mul_im, ← Complex.ofReal_inv]

@[simp] private theorem centralArcParameter_im (u : ℝ) :
    (centralArcParameter u).im = -2 * u := by
  simp [centralArcParameter, Complex.sub_im, Complex.mul_im, Complex.mul_re, ← Complex.ofReal_inv,
    neg_mul]

private theorem centralArcParameter_ne_zero (u : ℝ) : centralArcParameter u ≠ 0 := by
  intro h
  exact (inv_pos.mpr Real.pi_pos).ne' (by simpa using congrArg Complex.re h)

private theorem centralArcParameter_continuous : Continuous centralArcParameter := by
  unfold centralArcParameter
  fun_prop

/-- The zero lattice term of the product after rescaling in dimension `2(k+1)`. -/
def centralArcKernel (k : ℕ) (ξ : CentralSpace (2 * (k + 1))) (u : ℝ) : ℂ :=
  (centralArcParameter u)⁻¹ ^ (k + 1) *
    Complex.exp (-(Real.pi : ℂ) * (‖ξ‖ : ℂ) ^ 2 / centralArcParameter u)

/-- The central major-arc integral over the entire rescaled line. -/
def centralArcIntegral (k : ℕ) (ξ : CentralSpace (2 * (k + 1))) : ℂ :=
  ∫ u : ℝ, centralPhase (-u) * centralArcKernel k ξ u

private def centralSpatialGaussian {d : ℕ} (u : ℝ) (ξ x : CentralSpace d) : ℂ :=
  Complex.exp (-(Real.pi * centralArcParameter u) * (‖x‖ : ℂ) ^ 2 +
    2 * Real.pi * Complex.I * (inner ℝ ξ x : ℂ))

private theorem centralGaussian_real_pos (u : ℝ) :
    0 < ((Real.pi : ℂ) * centralArcParameter u).re := by
  simp [Complex.mul_re, Real.pi_ne_zero]

private theorem centralSpatialGaussian_integrable {d : ℕ} (u : ℝ) (ξ : CentralSpace d) :
    Integrable (centralSpatialGaussian u ξ) :=
  GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (centralGaussian_real_pos u)
    (2 * Real.pi * Complex.I) ξ

private theorem centralSpatialGaussian_integral (k : ℕ)
    (ξ : CentralSpace (2 * (k + 1))) (u : ℝ) :
    (∫ x, centralSpatialGaussian u ξ x) = centralArcKernel k ξ u := by
  have h := fourier_gaussian_innerProductSpace' (centralGaussian_real_pos u) ξ 0
  rw [Real.fourier_eq'] at h
  have hexp : (Module.finrank ℝ (CentralSpace (2 * (k + 1))) : ℂ) / 2 = ((k + 1 : ℕ) : ℂ) := by
    push_cast
    simp [CentralSpace]
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hτ := centralArcParameter_ne_zero u
  simp only [inner_zero_right, mul_zero, Complex.ofReal_zero, sub_zero, hexp, Complex.cpow_natCast] at h
  have hdenom : (Real.pi : ℂ) / ((Real.pi : ℂ) * centralArcParameter u) = (centralArcParameter u)⁻¹ := by
    field_simp
  have hquadratic : -(Real.pi : ℂ) ^ 2 * (‖ξ‖ : ℂ) ^ 2 /
      ((Real.pi : ℂ) * centralArcParameter u) =
      -(Real.pi : ℂ) * (‖ξ‖ : ℂ) ^ 2 / centralArcParameter u := by
    field_simp
  rw [hdenom, hquadratic] at h
  simpa [centralSpatialGaussian, centralArcKernel] using h

private theorem centralDensity_fourierInv (k : ℕ)
    (ξ : CentralSpace (2 * (k + 1))) : 𝓕⁻ (centralDensity k ξ) = centralArcKernel k ξ := by
  funext u
  let f (s : ℝ) : ℂ := centralPhase (s * u) *
    ((Real.exp (-s) * s ^ k / 2) • centralAngular ξ (Real.sqrt s))
  have hFourier : 𝓕⁻ (centralDensity k ξ) u = ∫ s in Ioi (0 : ℝ), f s := by
    rw [Real.fourierInv_eq', ← integral_indicator measurableSet_Ioi]
    apply integral_congr_ae
    exact ae_of_all _ (fun s => by
      by_cases hs : s ∈ Ioi (0 : ℝ) <;>
        simp [centralDensity, hs, f, centralPhase, mul_comm u s, smul_eq_mul])
  rw [hFourier, ← centralSpatialGaussian_integral, central_polar (by omega) _
    (centralSpatialGaussian_integrable u ξ), ← integral_comp_rpow_Ioi_of_pos (g := f)
      (show (0 : ℝ) < 2 by norm_num)]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro r hr
  have hr0 : 0 ≤ r := hr.out.le
  have hpoint (x : CentralSphere (2 * (k + 1))) :
      centralSpatialGaussian u ξ (r • x.1) =
        Complex.exp (-(Real.pi : ℂ) * centralArcParameter u * (r : ℂ) ^ 2) *
          centralPhase (r * inner ℝ ξ x.1) := by
    have hx : ‖x.1‖ = 1 := mem_sphere_zero_iff_norm.mp x.2
    rw [centralSpatialGaussian, Complex.exp_add, norm_smul, Real.norm_eq_abs, abs_of_nonneg hr0,
      hx, mul_one, real_inner_smul_right, centralPhase]
    congr 2 <;> push_cast <;> ring
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hexp : Complex.exp (-(Real.pi : ℂ) * centralArcParameter u * (r : ℂ) ^ 2) =
      centralPhase (r ^ 2 * u) * (Real.exp (-(r ^ 2)) : ℂ) := by
    rw [centralPhase, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    push_cast
    unfold centralArcParameter
    field_simp
    ring
  simp only [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, Real.rpow_two]
  have hpow : r ^ (2 * (k + 1) - 1) = (r ^ 2) ^ k * r := by
    rw [show (2 * (k + 1) - 1 : ℕ) = 2 * k + 1 by omega, pow_succ, pow_mul]
  rw [hpow]
  simp_rw [hpoint]
  rw [integral_const_mul, hexp]
  simp only [f, Real.sqrt_sq hr0, Complex.real_smul, centralAngular]
  push_cast
  ring

private theorem centralArcKernel_exp_norm_le_one (u t : ℝ) :
    ‖Complex.exp (-(Real.pi : ℂ) * (t : ℂ) ^ 2 / centralArcParameter u)‖ ≤ 1 := by
  rw [Complex.norm_exp, ← Real.exp_zero, Real.exp_le_exp]
  rw [show -(Real.pi : ℂ) * (t : ℂ) ^ 2 / centralArcParameter u =
      ((-Real.pi * t ^ 2 : ℝ) : ℂ) * (centralArcParameter u)⁻¹ by push_cast; ring]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.inv_re, centralArcParameter_re]
  exact mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr Real.pi_pos.le) (sq_nonneg _))
    (div_nonneg (inv_nonneg.mpr Real.pi_pos.le) (Complex.normSq_nonneg _))

theorem centralArcKernel_norm_le (k : ℕ) (hk : 1 ≤ k)
    (ξ : CentralSpace (2 * (k + 1))) (u : ℝ) :
    ‖centralArcKernel k ξ u‖ ≤ Real.pi ^ (k + 1) * (1 + u ^ 2)⁻¹ := by
  have hπ : 0 < Real.pi := Real.pi_pos
  have hτ : 0 < ‖centralArcParameter u‖ := norm_pos_iff.mpr (centralArcParameter_ne_zero u)
  have hRe : Real.pi⁻¹ ≤ ‖centralArcParameter u‖ := by
    simpa using Complex.re_le_norm (centralArcParameter u)
  have hInv : ‖centralArcParameter u‖⁻¹ ≤ Real.pi := by
    simpa using (inv_le_inv₀ hτ (inv_pos.mpr hπ)).mpr hRe
  have hInv_le_one : Real.pi⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Real.pi_gt_three])
  have hInv_sq : (Real.pi⁻¹) ^ 2 ≤ 1 := by
    simpa using pow_le_pow_left₀ (inv_nonneg.mpr hπ.le) hInv_le_one 2
  have hτ_sq : (1 + u ^ 2) / Real.pi ^ 2 ≤ ‖centralArcParameter u‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, centralArcParameter_re,
      centralArcParameter_im, div_eq_mul_inv, ← inv_pow]
    nlinarith [mul_nonneg (sq_nonneg u) (show 0 ≤ 4 - (Real.pi⁻¹) ^ 2 by linarith)]
  have hBound_sq : ‖centralArcParameter u‖⁻¹ ^ 2 ≤ Real.pi ^ 2 * (1 + u ^ 2)⁻¹ := by
    rw [inv_pow, ← div_eq_mul_inv, ← inv_div]
    exact (inv_le_inv₀ (by positivity) (by positivity)).mpr hτ_sq
  have hcount : k + 1 = 2 + (k - 1) := by omega
  calc
    ‖centralArcKernel k ξ u‖ ≤ ‖centralArcParameter u‖⁻¹ ^ (k + 1) := by
      rw [centralArcKernel, norm_mul, norm_pow, norm_inv]
      exact mul_le_of_le_one_right (by positivity) (centralArcKernel_exp_norm_le_one u ‖ξ‖)
    _ = ‖centralArcParameter u‖⁻¹ ^ 2 * ‖centralArcParameter u‖⁻¹ ^ (k - 1) := by
      rw [hcount, pow_add]
    _ ≤ (Real.pi ^ 2 * (1 + u ^ 2)⁻¹) * Real.pi ^ (k - 1) := by
      exact mul_le_mul hBound_sq (pow_le_pow_left₀ (by positivity) hInv _) (by positivity)
        (by positivity)
    _ = Real.pi ^ (k + 1) * (1 + u ^ 2)⁻¹ := by rw [hcount, pow_add]; ring

theorem centralArcKernel_integrable (k : ℕ) (hk : 1 ≤ k)
    (ξ : CentralSpace (2 * (k + 1))) : Integrable (centralArcKernel k ξ) := by
  apply (integrable_inv_one_add_sq.const_mul (Real.pi ^ (k + 1))).mono'
  · apply Continuous.aestronglyMeasurable
    unfold centralArcKernel
    have hA := centralArcParameter_continuous
    fun_prop (disch := first | exact centralArcParameter_ne_zero | exact centralArcParameter_ne_zero _)
  · exact ae_of_all _ (centralArcKernel_norm_le k hk ξ)

private theorem centralArcIntegral_eq_angular (k : ℕ) (hk : 1 ≤ k)
    (ξ : CentralSpace (2 * (k + 1))) :
    centralArcIntegral k ξ = (Real.exp (-1) / 2) • centralAngular ξ 1 := by
  have hF : 𝓕 (centralDensity k ξ) = fun u : ℝ => centralArcKernel k ξ (-u) := by
    funext u
    simpa [Real.fourierInv_eq_fourier_neg] using congrFun (centralDensity_fourierInv k ξ) (-u)
  have hIntegrable : Integrable (𝓕 (centralDensity k ξ)) := by
    rw [hF]
    exact (Measure.measurePreserving_neg (volume : Measure ℝ)).integrable_comp_of_integrable
      (centralArcKernel_integrable k hk ξ)
  have h := (centralDensity_integrable k ξ).fourier_fourierInv_eq
    hIntegrable (centralDensity_continuousAt_one k ξ)
  rw [centralDensity_fourierInv, Real.fourier_eq'] at h
  simpa [centralArcIntegral, centralPhase, centralDensity, smul_eq_mul] using h

/-- Unit-sphere surface probability, pushed to the ambient Euclidean space. -/
def centralSphereProbability (d : ℕ) : Measure (CentralSpace d) :=
  (centralSphereVolume d univ)⁻¹ •
    (centralSphereVolume d).map (Subtype.val : CentralSphere d → CentralSpace d)

private theorem centralSphereVolume_ne_zero {d : ℕ} (hd : 0 < d) : centralSphereVolume d univ ≠ 0 := by
  let : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  exact fun h => (volume : Measure (CentralSpace d)).toSphere_ne_zero (Measure.measure_univ_eq_zero.mp h)

theorem centralSphereProbability_isProbabilityMeasure {d : ℕ} (hd : 0 < d) :
    IsProbabilityMeasure (centralSphereProbability d) := by
  constructor
  rw [centralSphereProbability, Measure.smul_apply, Measure.map_apply measurable_subtype_coe
    MeasurableSet.univ, preimage_univ, smul_eq_mul,
    ENNReal.inv_mul_cancel (centralSphereVolume_ne_zero hd) (measure_ne_top _ _)]

theorem centralSphereProbability_norm (d : ℕ) : ∀ᵐ x ∂centralSphereProbability d, ‖x‖ = 1 := by
  unfold centralSphereProbability
  apply Measure.ae_smul_measure
  apply (ae_map_iff measurable_subtype_coe.aemeasurable
    (measurableSet_eq_fun continuous_norm.measurable measurable_const)).mpr
  exact ae_of_all _ fun x => mem_sphere_zero_iff_norm.mp x.2

theorem centralSphereProbability_preserving {d : ℕ} (e : CentralSpace d ≃ₗᵢ[ℝ] CentralSpace d) :
    MeasurePreserving e (centralSphereProbability d) (centralSphereProbability d) := by
  refine ⟨e.continuous.measurable, ?_⟩
  rw [centralSphereProbability, Measure.map_smul]
  congr 1
  apply Measure.ext
  intro s hs
  let v : CentralSphere d → CentralSpace d := Subtype.val
  have hv : Measurable v := measurable_subtype_coe
  have he : Measurable e := e.continuous.measurable
  have hsector : Ioo (0 : ℝ) 1 • (v '' (v ⁻¹' (e ⁻¹' s))) =
      e ⁻¹' (Ioo (0 : ℝ) 1 • (v '' (v ⁻¹' s))) := by
    ext x
    constructor
    · rintro ⟨r, hr, _, ⟨y, hy, rfl⟩, rfl⟩
      have hy' : e y.1 ∈ CentralSphere d := by simp [mem_sphere_zero_iff_norm.mp y.2]
      exact ⟨r, hr, e y.1, ⟨⟨e y.1, hy'⟩, hy, rfl⟩, (e.map_smul r y.1).symm⟩
    · rintro ⟨r, hr, _, ⟨y, hy, rfl⟩, hxy⟩
      have hy' : e.symm y.1 ∈ CentralSphere d := by simp [mem_sphere_zero_iff_norm.mp y.2]
      refine ⟨r, hr, e.symm y.1, ⟨⟨e.symm y.1, hy'⟩, ?_, rfl⟩, ?_⟩
      · change e (e.symm y.1) ∈ s
        simpa using hy
      · simpa only [e.symm.map_smul, e.symm_apply_apply] using congrArg e.symm hxy
  change ((centralSphereVolume d).map v).map e s = (centralSphereVolume d).map v s
  rw [Measure.map_apply he hs, Measure.map_apply hv (he hs), Measure.map_apply hv hs,
    Measure.toSphere_apply' _ (hv (he hs)), Measure.toSphere_apply' _ (hv hs)]
  change _ * (volume : Measure (CentralSpace d)) (Ioo (0 : ℝ) 1 • (v '' (v ⁻¹' (e ⁻¹' s)))) =
    _ * (volume : Measure (CentralSpace d)) (Ioo (0 : ℝ) 1 • (v '' (v ⁻¹' s)))
  have hmap := e.toHomeomorph.measurableEmbedding.map_apply (volume : Measure (CentralSpace d))
    (Ioo (0 : ℝ) 1 • (v '' (v ⁻¹' s)))
  change (volume : Measure (CentralSpace d)).map e _ = volume (e ⁻¹' _) at hmap
  rw [e.measurePreserving.map_eq] at hmap
  rw [hsector, ← hmap]

private theorem centralSphereProbability_integral {d : ℕ} (f : CentralSpace d → ℂ) :
    ∫ x, f x ∂centralSphereProbability d =
      ((centralSphereVolume d).real univ)⁻¹ • ∫ x : CentralSphere d, f x.1 ∂centralSphereVolume d := by
  simp only [centralSphereProbability, integral_smul_measure, ENNReal.toReal_inv,
    (MeasurableEmbedding.subtype_coe (isClosed_sphere : IsClosed (CentralSphere d)).measurableSet).integral_map,
    measureReal_def]

/-- The full central integral factors into the zero-frequency integral and the spherical Fourier
coefficient. The frequency variable is expressed in Euclidean coordinates. -/
theorem centralArcIntegral_eq_spherical (k : ℕ) (hk : 1 ≤ k)
    (ξ : CentralSpace (2 * (k + 1))) :
    centralArcIntegral k ξ = centralArcIntegral k 0 *
      (((∫ x, Real.cos (2 * Real.pi * inner ℝ ξ x) ∂centralSphereProbability (2 * (k + 1))) : ℝ) : ℂ) := by
  have hsmul : (Real.exp (-1) / 2 : ℝ) ≠ 0 := by positivity
  have hNeg : centralAngular (-ξ) 1 = centralAngular ξ 1 := by
    apply smul_right_injective ℂ hsmul
    dsimp only
    rw [← centralArcIntegral_eq_angular k hk (-ξ), ← centralArcIntegral_eq_angular k hk ξ]
    simp [centralArcIntegral, centralArcKernel]
  have hcos : centralAngular ξ 1 = ∫ x : CentralSphere (2 * (k + 1)),
      (Real.cos (2 * Real.pi * inner ℝ ξ x.1) : ℂ) ∂centralSphereVolume (2 * (k + 1)) := by
    have hi (η : CentralSpace (2 * (k + 1))) : Integrable
        (fun x : CentralSphere (2 * (k + 1)) => centralPhase (1 * inner ℝ η x.1))
        (centralSphereVolume (2 * (k + 1))) := by
      apply (integrable_const (1 : ℝ)).mono' ((centralPhase_continuous.comp (by fun_prop)).aestronglyMeasurable)
      exact ae_of_all _ (fun _ => by simp)
    calc
      centralAngular ξ 1 = (centralAngular ξ 1 + centralAngular (-ξ) 1) / 2 := by rw [hNeg]; ring
      _ = _ := by
        unfold centralAngular
        rw [← integral_add (hi ξ) (hi (-ξ)), div_eq_mul_inv, ← integral_mul_const]
        apply integral_congr_ae
        exact ae_of_all _ (fun x => by
          simp only [one_mul, inner_neg_left, mul_neg, centralPhase, Complex.ofReal_neg, Complex.exp_mul_I,
            Complex.cos_neg, Complex.sin_neg, Complex.ofReal_cos]
          ring)
  have hzero : centralAngular (0 : CentralSpace (2 * (k + 1))) 1 =
      ((centralSphereVolume (2 * (k + 1))).real univ : ℂ) := by
    simp [centralAngular, centralPhase]
  have hmass : ((centralSphereVolume (2 * (k + 1))).real univ : ℂ) ≠ 0 := by
    exact_mod_cast (ENNReal.toReal_pos (centralSphereVolume_ne_zero (by omega)) (measure_ne_top _ _)).ne'
  rw [centralArcIntegral_eq_angular k hk ξ, centralArcIntegral_eq_angular k hk 0,
    hzero, hcos, ← integral_complex_ofReal, centralSphereProbability_integral]
  simp only [Complex.real_smul, Complex.ofReal_inv]
  field_simp


end DaviesH2

namespace DaviesH2

theorem centralArcIntegral_zero_re_pos (k : ℕ) (hk : 1 ≤ k) :
    0 < (centralArcIntegral k 0).re := by
  have hzero : centralAngular (0 : CentralSpace (2 * (k + 1))) 1 =
      ((centralSphereVolume (2 * (k + 1))).real univ : ℂ) := by
    simp [centralAngular, centralPhase]
  have harea : 0 < (centralSphereVolume (2 * (k + 1))).real univ :=
    ENNReal.toReal_pos (centralSphereVolume_ne_zero (by omega)) (measure_ne_top _ _)
  rw [centralArcIntegral_eq_angular k hk 0, hzero]
  simp only [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  exact mul_pos (div_pos (Real.exp_pos (-1)) (show (0 : ℝ) < 2 by norm_num)) harea


end DaviesH2
end

end

-- DaviesTruncatedCore
section

namespace DaviesH2

open MeasureTheory Set Filter
open scoped Topology InnerProductSpace

noncomputable def angularRatio {d : ℕ} (ξ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ x, Real.cos (2*Real.pi*inner ℝ ξ x) ∂centralSphereProbability d

theorem angularRatio_abs_le {d : ℕ} (hd : 0 < d) (ξ : EuclideanSpace ℝ (Fin d)) :
    |angularRatio ξ| ≤ 1 := by
  let μ := centralSphereProbability d
  let : IsProbabilityMeasure μ := centralSphereProbability_isProbabilityMeasure hd
  rw [← Real.norm_eq_abs]
  have h := norm_integral_le_of_norm_le_const (μ := μ) (C := 1)
    (f := fun x => Real.cos (2*Real.pi*inner ℝ ξ x)) (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs]
      exact Real.abs_cos_le_one _)
  simpa [angularRatio, μ] using h

noncomputable def shellPhase (x : ℝ) : ℂ :=
  Complex.exp ((↑(2*Real.pi*x) : ℂ) * Complex.I)

@[simp] theorem norm_shellPhase (x : ℝ) : ‖shellPhase x‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

theorem integrable_shellPhase_mul_kernel {k : ℕ} (hk : 1 ≤ k)
    (ξ : EuclideanSpace ℝ (Fin (2*(k+1)))) :
    Integrable (fun u => shellPhase (-u) * centralArcKernel k ξ u) := by
  exact (centralArcKernel_integrable k hk ξ).bdd_mul
    (by unfold shellPhase; fun_prop)
    (ae_of_all _ fun u => (norm_shellPhase (-u)).le)

theorem majorant_tail_small {A ε : ℝ} (hA : 0 ≤ A) (hε : 0 < ε) :
    ∃ U > (0 : ℝ), ∀ u ≥ U,
      (∫ x in (Icc (-u) u)ᶜ, A * (1 + x^2)⁻¹) < ε := by
  let g (x : ℝ) := A * (1+x^2)⁻¹
  have hg : Integrable g := integrable_inv_one_add_sq.const_mul A
  have hg0 (x : ℝ) : 0 ≤ g x := by dsimp [g]; positivity
  let F (u : ℝ) := (Icc (-u) u)ᶜ.indicator g
  have hF (u : ℝ) : Integrable (F u) := hg.indicator measurableSet_Icc.compl
  have hlim (x : ℝ) : Tendsto (fun u => F u x) atTop (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop |x|] with u hu
    have hi : x ∈ Icc (-u) u := ⟨by linarith [neg_le_abs x], (le_abs_self x).trans hu⟩
    simp [F, hi]
  have hh : Tendsto (fun u : ℝ => ∫ x, F u x) atTop (𝓝 0) := by
    simpa only [integral_zero] using tendsto_integral_filter_of_dominated_convergence
      (μ := volume) (F := F) (f := fun _ => (0 : ℝ)) g
      (Eventually.of_forall fun u => (hF u).aestronglyMeasurable)
      (Eventually.of_forall fun u => ae_of_all _ fun x => by
        by_cases hh : x ∈ Icc (-u) u <;> simp [F,hh,Real.norm_of_nonneg (hg0 x),hg0 x])
      hg (ae_of_all _ hlim)
  obtain ⟨U₀, hU₀⟩ := eventually_atTop.mp ((tendsto_order.1 hh).2 ε hε)
  refine ⟨max 1 U₀, zero_lt_one.trans_le (le_max_left _ _), fun u hu => ?_⟩
  have h := hU₀ u ((le_max_right _ _).trans hu)
  simpa [F, g, integral_indicator measurableSet_Icc.compl] using h

end DaviesH2

end

-- DaviesJitterAutocorr
section

-- Autocorrelation infrastructure reused from the publicly assembled Davies proofs.
open MeasureTheory AddCircle UnitAddTorus Finset
open scoped ComplexConjugate

namespace DaviesSpectral

theorem torus_volume {ι : Type*} [Fintype ι] : (volume : Measure (UnitAddTorus ι)) =
    Measure.pi (fun _ : ι => (AddCircle.haarAddCircle : Measure UnitAddCircle)) := by
  change Measure.pi _ = Measure.pi _
  congr 1
  funext i
  rw [AddCircle.volume_eq_smul_haarAddCircle]
  simp

private theorem mFourier_add_point {ι : Type*} [Fintype ι]
    (n : ι → ℤ) (x y : UnitAddTorus ι) : mFourier n (x+y) = mFourier n x*mFourier n y := by
  simp [mFourier,AddCircle.toCircle_add,Finset.prod_mul_distrib]

theorem torus_translate_coeff {ι : Type*} [Fintype ι] (g : UnitAddTorus ι → ℂ)
    (x : UnitAddTorus ι) (n : ι → ℤ) :
    mFourierCoeff (fun t => g (t+x)) n = mFourier n x * mFourierCoeff g n := by
  have inv : mFourier n x * mFourier (-n) x = 1 := by
    rw [← mFourier_add,add_neg_cancel,mFourier_zero,ContinuousMap.one_apply]
  have eq (t : UnitAddTorus ι) :
      mFourier (-n) t * g (t+x) = mFourier n x * (mFourier (-n) (t+x)*g (t+x)) := by
    rw [mFourier_add_point]
    calc
      _ = (mFourier n x * mFourier (-n) x) * (mFourier (-n) t*g (t+x)) := by rw [inv,one_mul]
      _ = _ := by ring
  simp only [mFourierCoeff,smul_eq_mul,eq,integral_const_mul]
  let μ := Measure.pi (fun _ : ι => (AddCircle.haarAddCircle : Measure UnitAddCircle))
  change (mFourier n) x * (∫ t, (mFourier (-n)) (t+x)*g (t+x) ∂μ) =
    (mFourier n) x * (∫ t, (mFourier (-n)) t*g t ∂μ)
  exact congrArg _ (integral_add_right_eq_self (μ:=μ) (fun t => mFourier (-n) t * g t) x)
theorem lp_complex_autocorrelation {ι : Type*} [Fintype ι] (g : UnitAddTorus ι → ℂ)
    (hg : MemLp g 2 volume) (x : UnitAddTorus ι) :
    HasSum (fun n => ((‖mFourierCoeff g n‖^2:ℝ):ℂ)*mFourier n x)
      (∫ t, conj (g t)*g (t+x)) := by
  rw [torus_volume] at hg ⊢
  let μ := Measure.pi (fun _ : ι => (AddCircle.haarAddCircle : Measure UnitAddCircle))
  let G (t : UnitAddTorus ι) := g (t+x)
  have hG : MemLp G 2 μ := hg.comp_measurePreserving (measurePreserving_add_right μ x)
  have h := hasSum_prod_mFourierCoeff (hg.toLp g) (hG.toLp G)
  have eq : (∫ t, conj ((hg.toLp g) t)*(hG.toLp G) t ∂μ) = ∫ t, conj (g t)*g (t+x) ∂μ := by
    apply integral_congr_ae
    filter_upwards [hg.coeFn_toLp,hG.coeFn_toLp] with t he hf
    rw [he,hf]
  change HasSum _ (∫ t, conj (g t)*g (t+x) ∂μ)
  rw [← eq]
  apply h.congr_fun
  intro n
  have cf (v : UnitAddTorus ι → ℂ) (hv : MemLp v 2 μ) : mFourierCoeff (hv.toLp v) n = mFourierCoeff v n := by
    apply integral_congr_ae
    filter_upwards [hv.coeFn_toLp] with t ht
    rw [ht]
  rw [cf,cf]
  symm
  change conj (mFourierCoeff g n)*mFourierCoeff (fun t => g (t+x)) n = _
  rw [torus_translate_coeff]
  rw [show conj (mFourierCoeff g n)*(mFourier n x*mFourierCoeff g n) =
    (conj (mFourierCoeff g n)*mFourierCoeff g n)*mFourier n x by ring]
  rw [Complex.conj_mul',Complex.ofReal_pow]

end DaviesSpectral

namespace DaviesH2

open MeasureTheory Finset UnitAddTorus
open scoped ComplexConjugate

noncomputable def cellShift {d : ℕ} (x : Fin d → ℝ) : UnitAddTorus (Fin d) := fun i => x i

noncomputable def cellMultiplier {d : ℕ} (φ x : Fin d → ℝ) : ℂ :=
  shellPhase (∑ i, φ i*x i) *
    ∫ u, conj (fractionalPhase φ u) * fractionalPhase φ (u + cellShift x)

private theorem shellPhase_add (a b : ℝ) : shellPhase (a+b) = shellPhase a*shellPhase b := by
  unfold shellPhase
  rw [← Complex.exp_add]
  apply congrArg Complex.exp
  push_cast
  ring

private theorem shellPhase_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    shellPhase (∑ i ∈ s, f i) = ∏ i ∈ s, shellPhase (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [shellPhase]
  | @insert i s hi ih => simp only [Finset.sum_insert hi, Finset.prod_insert hi, shellPhase_add, ih]

private theorem phase_torus_character {d : ℕ} (n : Fin d → ℤ) (x : Fin d → ℝ) :
    mFourier n (cellShift x) = shellPhase (∑ i, (n i : ℝ)*x i) := by
  rw [shellPhase_sum]
  change (∏ i, fourier (n i) (x i : UnitAddCircle)) = _
  apply Finset.prod_congr rfl
  intro j _
  rw [fourier_coe_apply]
  unfold shellPhase
  apply congrArg Complex.exp
  push_cast
  ring

/-- The interpolation correction shifts every Fourier mode by the
original real frequency, with the squared coefficients as weights. -/
theorem cellMultiplier_tsum {d : ℕ} (φ x : Fin d → ℝ) :
    cellMultiplier φ x = ∑' n : Fin d → ℤ,
      (‖mFourierCoeff (fractionalPhase φ) n‖^2 : ℝ) *
        shellPhase (∑ i, (φ i+(n i : ℝ))*x i) := by
  have hp : MemLp (fractionalPhase φ) 2 volume := by
    rw [DaviesSpectral.torus_volume]
    exact fractionalPhase_memLp φ
  have h := DaviesSpectral.lp_complex_autocorrelation (fractionalPhase φ) hp (cellShift x)
  unfold cellMultiplier
  rw [← h.tsum_eq, ← tsum_mul_left]
  apply tsum_congr
  intro n
  rw [phase_torus_character, show (∑ i, (φ i+(n i : ℝ))*x i) =
    (∑ i, φ i*x i) + ∑ i, (n i : ℝ)*x i by simp [add_mul,Finset.sum_add_distrib], shellPhase_add]
  ring

/-- Interpolation through a probability law preserves any uniform bound
on its shifted characteristic functions. -/
theorem integral_cellMultiplier_le {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {d : ℕ} (φ : Fin d → ℝ) (t : X → Fin d → ℝ)
    (ht : Measurable t) {ε : ℝ}
    (hε : ∀ n : Fin d → ℤ, ‖∫ x, shellPhase (∑ i, (φ i+(n i : ℝ))*t x i) ∂μ‖ ≤ ε) :
    ‖∫ x, cellMultiplier φ (t x) ∂μ‖ ≤ ε := by
  let w (n : Fin d → ℤ) := ‖mFourierCoeff (fractionalPhase φ) n‖^2
  let g (n : Fin d → ℤ) (x : X) := shellPhase (∑ i, (φ i+(n i : ℝ))*t x i)
  let F (n : Fin d → ℤ) (x : X) := (w n : ℂ)*g n x
  have hn (n : Fin d → ℤ) (x : X) : ‖g n x‖ = 1 := norm_shellPhase _
  have hF (n : Fin d → ℤ) : Integrable (F n) μ := by
    have hmeas (i : Fin d) : Measurable (fun x => t x i) := (measurable_pi_apply i).comp ht
    have hgm : Measurable (g n) := by dsimp [g,shellPhase]; fun_prop
    exact (Integrable.of_bound hgm.aestronglyMeasurable 1
      (ae_of_all _ fun x => (hn n x).le)).const_mul _
  have hw : HasSum w 1 := fractionalPhase_fourier_mass φ
  have hm (n : Fin d → ℤ) : ∫ x, ‖F n x‖ ∂μ = w n := by
    simp [F,hn,Real.norm_of_nonneg (show 0 ≤ w n by dsimp [w]; positivity)]
  have hs : Summable (fun n => ∫ x, ‖F n x‖ ∂μ) := by simpa only [hm] using hw.summable
  have he (x : X) : cellMultiplier φ (t x) = ∑' n, F n x := cellMultiplier_tsum φ (t x)
  simp_rw [he]
  rw [← integral_tsum_of_summable_integral_norm hF hs]
  have hmass := hw.mul_left ε
  rw [mul_one] at hmass
  apply tsum_of_norm_bounded hmass
  intro n
  simp only [F,integral_const_mul,norm_mul,Complex.norm_real,
    Real.norm_of_nonneg (show 0 ≤ w n by dsimp [w]; positivity),mul_comm ε]
  exact mul_le_mul_of_nonneg_left (hε n) (by dsimp [w]; positivity)

end DaviesH2

end

-- DaviesPeriodicCompactCore
section

-- Periodic and spherical compactness reused from @masmt555's Davies R1.H2 proof.
-- The cosine-decay lemma there is adapted from @AlfredMelson's PR #33849.

section

section

section

open Finset
namespace DaviesCert

noncomputable def omegaD (d : ℕ) (t : ℝ) : ℝ :=
  (∫ u in (-1:ℝ)..1, Real.cos (2*Real.pi*t*u)*(1-u^2)^(((d:ℝ)-3)/2)) /
  (∫ u in (-1:ℝ)..1, (1-u^2)^(((d:ℝ)-3)/2))

end DaviesCert

open MeasureTheory Finset Polynomial
open scoped InnerProductSpace

namespace DaviesSphereMoment

private theorem choose_second (k : ℕ) :
    ((2*(k+1)).choose 2 : ℝ) = (k+1:ℝ)*(2*k+1) := by
  have h : (2*(k+1)).choose 2 = (k+1)*(2*k+1) := by
    rw [Nat.choose_two_right, show 2*(k+1)-1=2*k+1 by omega]
    have h' : 2*(k+1)*(2*k+1) = (k+1)*(2*k+1)*2 := by ring
    rw [h',Nat.mul_div_cancel]
    decide
  exact_mod_cast h

private theorem mixed_moment {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (a b : Ω → ℝ) (k : ℕ)
    (hi : ∀ u v : ℕ, Integrable (fun x ↦ b x^u*a x^v) μ)
    (rad : ∀ t : ℝ, (∫ x, (a x+t*b x)^(2*(k+1)) ∂μ) =
      (1+t^2)^(k+1) * ∫ x, a x^(2*(k+1)) ∂μ) :
    (2*k+1:ℝ) * (∫ x, a x^(2*k)*b x^2 ∂μ) = ∫ x, a x^(2*(k+1)) ∂μ := by
  let m := 2*(k+1)
  let A := ∫ x, a x^m ∂μ
  let I (i : ℕ) := ∫ x, b x^i*a x^(m-i) ∂μ
  let P : ℝ[X] := ∑ i ∈ range (m+1), C ((m.choose i:ℝ)*I i)*X^i
  let Q : ℝ[X] := ∑ i ∈ range (k+2), C (((k+1).choose i:ℝ)*A)*X^(2*i)
  have heval (t : ℝ) : P.eval t = ∫ x, (a x+t*b x)^m ∂μ := by
    have hfun : (fun x ↦ (a x+t*b x)^m) = fun x ↦ ∑ i ∈ range (m+1),
          (((m.choose i:ℝ)*t^i)*(b x^i*a x^(m-i))) := by
      funext x
      rw [add_comm (a x), add_pow]
      apply sum_congr rfl
      intro i _
      rw [mul_pow]
      ring
    rw [hfun, integral_finsetSum _ (fun i _ ↦ (hi i _).const_mul _)]
    simp only [P, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, integral_const_mul]
    apply sum_congr rfl
    intro i _
    dsimp [I]
    ring
  have hq (t : ℝ) : Q.eval t = (1+t^2)^(k+1)*A := by
    rw [add_comm 1, add_pow, sum_mul]
    simp only [Q, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, one_pow, mul_one]
    apply sum_congr rfl
    intro i _
    rw [pow_mul]
    ring
  have he : P = Q := Polynomial.funext fun t ↦ (heval t).trans ((rad t).trans (hq t).symm)
  have hc := congrArg (fun p : ℝ[X] ↦ p.coeff 2) he
  simp only [P,Q,finsetSum_coeff,coeff_C_mul,coeff_X_pow, mul_ite, mul_one, mul_zero] at hc
  have hp2 : (∑ i ∈ range (m+1), if 2=i then (m.choose i:ℝ)*I i else 0) =
      (m.choose 2:ℝ)*I 2 := by simp [m]
  have hq2 : (∑ i ∈ range (k+2), if 2=2*i then ((k+1).choose i:ℝ)*A else 0) =
      (k+1:ℝ)*A := by
    simp only [show ∀ i : ℕ, (2=2*i) ↔ i=1 by intro i; omega]
    simp
  rw [hp2,hq2] at hc
  dsimp [m,I,A] at hc ⊢
  rw [choose_second, show 2*(k+1)-2 = 2*k by omega] at hc
  rw [show (fun x ↦ b x^2*a x^(2*k)) = fun x ↦ a x^(2*k)*b x^2 by funext x; ring] at hc
  nlinarith [show 0 < (k:ℝ)+1 by positivity]

theorem sphere_moment_recurrence {d : ℕ} (j : Fin d)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ]
    (hsphere : ∀ᵐ x ∂μ, ‖x‖ = 1)
    (hinv : ∀ e : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d),
      MeasurePreserving e μ μ) (k : ℕ) :
    ((d:ℝ)+2*k) * (∫ x, (x j)^(2*(k+1)) ∂μ) =
      (2*k+1:ℝ) * ∫ x, (x j)^(2*k) ∂μ := by
  let M := ∫ x, (x j)^(2*(k+1)) ∂μ
  let L (i : Fin d) := ∫ x, (x j)^(2*k)*(x i)^2 ∂μ
  have unit_coord {x : (EuclideanSpace ℝ (Fin d))} (hx : ‖x‖=1) (i : Fin d) : |x i| ≤ 1 := by
    simpa [Real.norm_eq_abs,hx] using PiLp.norm_apply_le x i
  have integrable_coords (i i' : Fin d) (u v : ℕ) :
      Integrable (fun x : (EuclideanSpace ℝ (Fin d)) ↦ (x i)^u*(x i')^v) μ := by
    apply (integrable_const (μ:=μ) (1:ℝ)).mono' (by fun_prop)
    filter_upwards [hsphere] with x hx
    rw [Real.norm_eq_abs,abs_mul,abs_pow,abs_pow]
    exact mul_le_one₀ (pow_le_one₀ (abs_nonneg _) (unit_coord hx _))
      (by positivity) (pow_le_one₀ (abs_nonneg _) (unit_coord hx _))
  have hL (i : Fin d) (hij : i ≠ j) : (2*k+1:ℝ)*L i = M := by
    apply mixed_moment μ (fun x : (EuclideanSpace ℝ (Fin d)) ↦ x j) (fun x : (EuclideanSpace ℝ (Fin d)) ↦ x i) k (integrable_coords i j)
    intro t
    let v : (EuclideanSpace ℝ (Fin d)) := EuclideanSpace.single j 1 + t • EuclideanSpace.single i 1
    let w : (EuclideanSpace ℝ (Fin d)) := ‖v‖ • EuclideanSpace.single j 1
    have he : ‖v‖ = ‖w‖ := by simp [w,norm_smul,EuclideanSpace.single, PiLp.norm_single]
    let g := (ℝ ∙ (v-w))ᗮ.reflection
    have hg : g v = w := Submodule.reflection_sub he
    have hv (x : (EuclideanSpace ℝ (Fin d))) : inner ℝ v x = x j+t*x i := by
      simp [v, inner_add_left,real_inner_smul_left,EuclideanSpace.inner_single_left]
    have hw (x : (EuclideanSpace ℝ (Fin d))) : inner ℝ w x = ‖v‖*x j := by
      simp [w,real_inner_smul_left,EuclideanSpace.inner_single_left]
    have hnorm : ‖v‖^2 = 1+t^2 := by
      rw [← real_inner_self_eq_norm_sq, hv]
      simp [v,EuclideanSpace.single,PiLp.add_apply, PiLp.smul_apply,hij,hij.symm]
      ring
    have hmap := (hinv g).integral_comp g.toHomeomorph.measurableEmbedding
      (fun x : (EuclideanSpace ℝ (Fin d)) ↦ (inner ℝ w x)^(2*(k+1)))
    simp only [← hg,g.inner_map_map] at hmap
    calc (∫ x, (x j+t*x i)^(2*(k+1)) ∂μ) =
          ∫ x, (inner ℝ v x)^(2*(k+1)) ∂μ := by simp_rw [hv]
         _ = ∫ x, (inner ℝ w x)^(2*(k+1)) ∂μ := by simpa only [hg] using hmap
         _ = (1+t^2)^(k+1) * ∫ x, (x j)^(2*(k+1)) ∂μ := by
           simp_rw [hw, mul_pow]
           rw [integral_const_mul, pow_mul ‖v‖, hnorm]
  have hself : L j = M := by
    dsimp [L,M]
    simp_rw [← pow_add, show 2*k+2=2*(k+1) by omega]
  have hsum : ∑ i, L i = ∫ x, (x j)^(2*k) ∂μ := by
    dsimp [L]
    rw [← integral_finsetSum _ (fun i _ ↦ integrable_coords j i (2*k) 2)]
    apply integral_congr_ae
    filter_upwards [hsphere] with x hx
    rw [← mul_sum, ← EuclideanSpace.real_norm_sq_eq, hx]
    ring
  have hsum' : (∑ i ∈ (univ.erase j), (2*k+1:ℝ)*L i) = (d-1:ℕ)*M := by
    calc _ = ∑ _i ∈ (univ.erase j), M := by
            apply sum_congr rfl
            exact fun i hi ↦ hL i (mem_erase.mp hi).1
         _ = _ := by simp
  have heq := sum_erase_add univ (fun i ↦ (2*k+1:ℝ)*L i) (mem_univ j)
  rw [hsum',hself,← mul_sum,hsum] at heq
  have hd : 1 ≤ d := by have := j.isLt; omega
  rw [Nat.cast_sub hd, Nat.cast_one] at heq
  change ((d:ℝ)+2*k)*M = _
  linarith

theorem sphere_moment_of_recurrence {d : ℕ} (j : Fin d)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    (hsphere : ∀ᵐ x ∂μ, ‖x‖ = 1)
    (hinv : ∀ e : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d),
      MeasurePreserving e μ μ) (W : ℕ → ℝ)
    (hW : ∀ k : ℕ, ((d:ℝ)+2*k) * W (k+1) = (2*k+1:ℝ)*W k) (k : ℕ) :
    (∫ x, (x j)^(2*k) ∂μ)*W 0 = W k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := sphere_moment_recurrence j μ hsphere hinv k
    have hdn : 0 < d := by have := j.isLt; omega
    have hd : (d:ℝ)+2*k ≠ 0 := by positivity
    apply mul_left_cancel₀ hd
    calc ((d:ℝ)+2*k) * ((∫ x, (x j)^(2*(k+1)) ∂μ)*W 0) =
          (2*k+1) * ((∫ x, (x j)^(2*k) ∂μ)*W 0) := by
            rw [← mul_assoc, h, mul_assoc]
         _ = ((d:ℝ)+2*k)*W (k+1) := by rw [ih,hW]

end DaviesSphereMoment

open MeasureTheory Set Finset Filter
open scoped InnerProductSpace
namespace DaviesSphereMoment

private theorem coordinate_cos_series {d : ℕ} (j : Fin d)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ]
    (hsphere : ∀ᵐ x ∂μ, ‖x‖=1) (t : ℝ) :
    HasSum (fun n : ℕ ↦ ((-1:ℝ)^n*t^(2*n)/(2*n).factorial) * ∫ x, (x j)^(2*n) ∂μ)
      (∫ x, Real.cos (t*x j) ∂μ) := by
  let F (n : ℕ) (x : EuclideanSpace ℝ (Fin d)) := (-1:ℝ)^n*(t*x j)^(2*n)/(2*n).factorial
  let B (n : ℕ) := |t|^(2*n)/(2*n).factorial
  have hB : HasSum B (Real.cosh |t|) := Real.hasSum_cosh |t|
  have hsum : HasSum (fun n ↦ ∫ x, F n x ∂μ) (∫ x, Real.cos (t*x j) ∂μ) := by
    apply MeasureTheory.hasSum_integral_of_dominated_convergence (fun n _ ↦ B n)
    · intro n
      dsimp [F]
      fun_prop
    · intro n
      filter_upwards [hsphere] with x hx
      have hcoord : |x j| ≤ 1 := by simpa [Real.norm_eq_abs,hx] using PiLp.norm_apply_le x j
      simp only [F,B,Real.norm_eq_abs,abs_div,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,
        abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) _)]
      gcongr
      exact mul_le_of_le_one_right (abs_nonneg _) hcoord
    · exact Eventually.of_forall (fun _ ↦ hB.summable)
    · simp only [hB.tsum_eq]
      exact integrable_const _
    · exact Eventually.of_forall (fun x ↦ Real.hasSum_cos (t*x j))
  convert hsum using 1
  funext n
  dsimp only [F]
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  rw [mul_pow]
  ring

set_option maxHeartbeats 1500000 in
theorem sphere_cosine_marginal {d : ℕ} (j : Fin d) (hd : 3 ≤ d)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    (hsphere : ∀ᵐ x ∂μ, ‖x‖=1)
    (hinv : ∀ e : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d),
      MeasurePreserving e μ μ) (t : ℝ) :
    (∫ x, Real.cos (t*x j) ∂μ) =
      (∫ u in (-1:ℝ)..1, Real.cos (t*u)*(1-u^2)^(((d:ℝ)-3)/2)) /
      (∫ u in (-1:ℝ)..1, (1-u^2)^(((d:ℝ)-3)/2)) := by
  let moment (a : ℝ) (n : ℕ) : ℝ :=
    ∫ u in (-1:ℝ)..1, u^(2*n) * (1-u^2)^a

  have moment_recurrence (a : ℝ) (ha : 0 ≤ a) (n : ℕ) :
      (2*n+2*a+3) * moment a (n+1) = (2*n+1) * moment a n := by
    let w (u : ℝ) := (1-u^2)^a
    have wc : Continuous w :=
      (Real.continuous_rpow_const ha).comp (by fun_prop : Continuous (fun u : ℝ => 1-u^2))
    let f (u : ℝ) := u^(2*n+1)*(1-u^2)^(a+1)
    let df (u : ℝ) := (2*(n:ℝ)+1)*(u^(2*n)*w u) -
      (2*(n:ℝ)+2*a+3)*(u^(2*(n+1))*w u)
    have fc : Continuous f := by
      exact (continuous_id.pow _).mul ((Real.continuous_rpow_const (by linarith : 0 ≤ a+1)).comp
        (by fun_prop : Continuous (fun u : ℝ => 1-u^2)))
    have deriv (u : ℝ) (hu : u ∈ Ioo (-1:ℝ) 1) : HasDerivAt f (df u) u := by
      have hu' : 0 < 1-u^2 := by nlinarith [hu.1,hu.2,mul_pos (sub_pos.mpr hu.2) (show 0 < u+1 by linarith [hu.1])]
      have hbase := (hasDerivAt_const u (1:ℝ)).sub (hasDerivAt_pow 2 u)
      have hpow := (Real.hasDerivAt_rpow_const (Or.inl hu'.ne') (p:=a+1)).comp u hbase
      convert (hasDerivAt_pow (2*n+1) u).mul hpow using 1
      all_goals try rfl
      simp only [df,w,Function.comp_apply,Pi.sub_apply]
      rw [show a+1-1=a by ring, Real.rpow_add_one hu'.ne']
      simp only [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat,
        pow_add,pow_one,Nat.reduceSub, zero_sub,Nat.mul_add,Nat.mul_one]
      ring
    have dc : Continuous df := by dsimp [df]; fun_prop
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num : (-1:ℝ) ≤ 1)
      fc.continuousOn deriv (dc.intervalIntegrable _ _)
    have zero : f 1 - f (-1) = 0 := by
      have hp : a+1 ≠ 0 := by linarith
      simp [f,Real.zero_rpow hp]
    rw [zero] at h
    dsimp only [df] at h
    rw [intervalIntegral.integral_sub,intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul] at h
    · exact (sub_eq_zero.mp h).symm
    all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _



  have mass_positive (a : ℝ) (ha : 0 ≤ a) : 0 < moment a 0 := by
    simp only [moment,mul_zero,pow_zero,one_mul]
    apply intervalIntegral.intervalIntegral_pos_of_pos_on
    · exact ((Real.continuous_rpow_const ha).comp
        (by fun_prop : Continuous (fun u : ℝ => 1-u^2))).intervalIntegrable _ _
    · intro u hu
      apply Real.rpow_pos_of_pos
      nlinarith [mul_pos (sub_pos.mpr hu.2) (show 0 < u+1 by linarith [hu.1])]
    · norm_num



  have cosine_moments (a x : ℝ) (ha : 0 ≤ a) :
      HasSum (fun n : ℕ => ((-1:ℝ)^n*x^(2*n)/(2*n).factorial)*moment a n)
        (∫ u in (-1:ℝ)..1, Real.cos (x*u)*(1-u^2)^a) := by
    let w (u : ℝ) := (1-u^2)^a
    have wc : Continuous w := (Real.continuous_rpow_const ha).comp
      (by fun_prop : Continuous (fun u : ℝ => 1-u^2))
    let F (n : ℕ) (u : ℝ) := ((-1:ℝ)^n*(x*u)^(2*n)/(2*n).factorial)*w u
    let b (n : ℕ) (u : ℝ) := (|x|^(2*n)/(2*n).factorial)*w u
    have hb (u : ℝ) : HasSum (fun n => b n u) (Real.cosh |x| * w u) :=
      (Real.hasSum_cosh |x|).mul_right _
    have hsum : HasSum (fun n => ∫ u in (-1:ℝ)..1, F n u)
        (∫ u in (-1:ℝ)..1, Real.cos (x*u)*w u) := by
      apply intervalIntegral.hasSum_integral_of_dominated_convergence b
      · intro n
        exact (by dsimp [F]; fun_prop : Continuous (F n)).aestronglyMeasurable
      · intro n
        filter_upwards [] with u hu
        rw [Set.uIoc_of_le (by norm_num : (-1:ℝ) ≤ 1)] at hu
        have hu' : |u| ≤ 1 := abs_le.mpr ⟨hu.1.le,hu.2⟩
        have hbase : 0 ≤ 1-u^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hu.2) (show 0 ≤ u+1 by linarith [hu.1])]
        have hw : 0 ≤ w u := Real.rpow_nonneg hbase _
        simp only [F,b,Real.norm_eq_abs,abs_mul,abs_div,abs_pow,abs_neg,abs_one,one_pow,one_mul,
          abs_of_nonneg hw,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) (2*n).factorial)]
        gcongr
        exact mul_le_of_le_one_right (abs_nonneg _) hu'
      · exact Filter.Eventually.of_forall (fun u _ => (hb u).summable)
      · convert (wc.intervalIntegrable (μ:=volume) (-1:ℝ) 1).const_mul (Real.cosh |x|) using 1
        exact funext (fun u => (hb u).tsum_eq)
      · exact Filter.Eventually.of_forall (fun u _ => (Real.hasSum_cos (x*u)).mul_right (w u))
    convert hsum using 1
    funext n
    dsimp only [F,moment]
    rw [← intervalIntegral.integral_const_mul]
    congr 1
    funext u
    dsimp [w]
    rw [mul_pow]
    ring


  let a := ((d:ℝ)-3)/2
  have hd' : 3 ≤ (d:ℝ) := by exact_mod_cast hd
  have ha : 0 ≤ a := by dsimp [a]; linarith
  have hw := (cosine_moments a t ha).div_const (moment a 0)
  have hc := coordinate_cos_series j μ hsphere t
  have hm (k : ℕ) : (∫ x, (x j)^(2*k) ∂μ) = moment a k / moment a 0 := by
    apply (eq_div_iff (mass_positive a ha).ne').mpr
    apply sphere_moment_of_recurrence j μ hsphere hinv
    intro n
    rw [show (d:ℝ)+2*(n:ℝ) = 2*n+2*a+3 by dsimp [a]; ring]
    exact moment_recurrence a ha n
  have hx : HasSum (fun n : ℕ ↦ ((-1:ℝ)^n*t^(2*n)/(2*n).factorial * moment a n) / moment a 0)
      (∫ x, Real.cos (t*x j) ∂μ) := by
    convert hc using 1
    funext n
    rw [hm, mul_div_assoc]
  simpa [moment,a] using hx.unique hw

theorem sphere_cosine_projection {d : ℕ} (j : Fin d) (hd : 3 ≤ d)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    (hsphere : ∀ᵐ x ∂μ, ‖x‖=1)
    (hinv : ∀ e : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d),
      MeasurePreserving e μ μ) (t : ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    (∫ x, Real.cos (t*inner ℝ v x) ∂μ) =
      (∫ u in (-1:ℝ)..1, Real.cos ((t*‖v‖)*u)*(1-u^2)^(((d:ℝ)-3)/2)) /
      (∫ u in (-1:ℝ)..1, (1-u^2)^(((d:ℝ)-3)/2)) := by
  let w : EuclideanSpace ℝ (Fin d) := ‖v‖ • EuclideanSpace.single j 1
  have he : ‖v‖ = ‖w‖ := by simp [w,norm_smul,EuclideanSpace.single,PiLp.norm_single]
  let g := (ℝ ∙ (v-w))ᗮ.reflection
  have hg : g v = w := Submodule.reflection_sub he
  have hmap := (hinv g).integral_comp g.toHomeomorph.measurableEmbedding
    (fun x ↦ Real.cos (t*inner ℝ w x))
  simp only [← hg,g.inner_map_map] at hmap
  calc (∫ x, Real.cos (t*inner ℝ v x) ∂μ) = ∫ x, Real.cos (t*inner ℝ w x) ∂μ := by
         simpa only [hg] using hmap
       _ = ∫ x, Real.cos ((t*‖v‖)*x j) ∂μ := by
         simp [w,real_inner_smul_left,EuclideanSpace.inner_single_left,mul_assoc]
       _ = _ := sphere_cosine_marginal j hd μ hsphere hinv _

end DaviesSphereMoment

open Matrix Set Filter Topology Submodule EuclideanSpace WithLp
open scoped InnerProductSpace

namespace DaviesRadial

open MeasureTheory

end DaviesRadial

open MeasureTheory Finset WithLp
open scoped InnerProductSpace
namespace DaviesCert

theorem unit_sphere_law {d : ℕ} (j : Fin d) :
    ∃ μ : Measure (EuclideanSpace ℝ (Fin d)), IsProbabilityMeasure μ ∧
      (∀ᵐ x ∂μ, ‖x‖=1) ∧ ∀ e : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d),
        MeasurePreserving e μ μ := by
  refine ⟨DaviesH2.centralSphereProbability d, ?_,
    DaviesH2.centralSphereProbability_norm d, DaviesH2.centralSphereProbability_preserving⟩
  exact DaviesH2.centralSphereProbability_isProbabilityMeasure (Nat.zero_lt_of_lt j.isLt)

theorem radial_series_vanishes {ι : Type*} [Countable ι] {d : ℕ} (hd : 3 ≤ d)
    (a : ι → ℝ) (v : ι → Fin d → ℝ) (ha : Summable (fun i => |a i|))
    (hzero : ∀ x : EuclideanSpace ℝ (Fin d), ‖x‖=1 →
      (∑' i,a i*Real.cos (∑ j,v i j*x j))=0) :
    Summable (fun i => a i*omegaD d (‖(toLp 2 (v i):EuclideanSpace ℝ (Fin d))‖/(2*Real.pi))) ∧
    (∑' i,a i*omegaD d (‖(toLp 2 (v i):EuclideanSpace ℝ (Fin d))‖/(2*Real.pi)))=0 := by
  let j : Fin d := ⟨0,by omega⟩
  obtain ⟨μ,hμ,hS,hI⟩ := unit_sphere_law j
  let : IsProbabilityMeasure μ := hμ
  let f (i : ι) (x : EuclideanSpace ℝ (Fin d)) := a i*Real.cos (∑ j,v i j*x j)
  have bound i x : ‖f i x‖ ≤ |a i| := by
    rw [Real.norm_eq_abs,abs_mul]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg (a i))
  have intf (i : ι) : Integrable (f i) μ :=
    (integrable_const (|a i|)).mono' (by unfold f; fun_prop) (ae_of_all _ (bound i))
  have intsum : Summable (fun i => ∫ x, ‖f i x‖ ∂μ) := by
    apply ha.of_nonneg_of_le (fun i => integral_nonneg (fun _ => norm_nonneg _))
    intro i
    simpa using
      integral_mono (intf i).norm (integrable_const (|a i|)) (bound i)
  have evaluation (i : ι) : (∫ x, f i x ∂μ) =
      a i * omegaD d (‖(toLp 2 (v i):EuclideanSpace ℝ (Fin d))‖/(2*Real.pi)) := by
    let y : EuclideanSpace ℝ (Fin d) := toLp 2 (v i)
    have h := DaviesSphereMoment.sphere_cosine_projection j hd μ hS hI 1 y
    have dot (x : EuclideanSpace ℝ (Fin d)) : inner ℝ y x = ∑ k,v i k*x k := by
      simp [y,PiLp.inner_apply, mul_comm]
    simp only [one_mul,dot] at h
    rw [show (∫ x, f i x ∂μ)= a i * ∫ x,Real.cos (∑ k,v i k*x k) ∂μ from integral_const_mul _ _,h]
    unfold omegaD
    rw [show 2*Real.pi*(‖y‖/(2*Real.pi))=‖y‖ by field_simp]
  have sum := hasSum_integral_of_summable_integral_norm intf intsum
  simp_rw [evaluation] at sum
  have zero : (∫ x, ∑' i,f i x ∂μ) = 0 := by
    apply integral_eq_zero_of_ae
    exact hS.mono (fun x hx => hzero x hx)
  exact ⟨sum.summable,sum.tsum_eq.trans zero⟩

end DaviesCert

open Finset MeasureTheory
namespace DaviesCert

theorem spectral_density_bound {ι : Type*} (o : ι) (w H : ι → ℝ) (δ B : ℝ)
    (hδ : 0 ≤ δ) (hB : 0 < B) (hw : ∀ i, 0 ≤ w i) (ho : w o=δ^2)
    (hwS : Summable w) (hs : ∑' i,w i ≤ δ) (hH : H o=1) (hl : ∀ i,-B ≤ H i)
    (hprod : Summable (fun i => w i*H i)) (hz : (∑' i, w i*H i) = 0) :
    δ ≤ B/(1+B) := by
  have S := hprod.add (hwS.mul_right B)
  have hn (i : ι) : 0 ≤ w i * H i + w i*B := by nlinarith [mul_nonneg (hw i) (show 0 ≤ H i+B by linarith [hl i])]
  have h := S.le_tsum o (fun i _ => hn i)
  rw [ho,hH,mul_one,hprod.tsum_add (hwS.mul_right B),hz,zero_add,tsum_mul_right] at h
  apply (le_div_iff₀ (by linarith : 0 < 1+B)).mpr
  rcases hδ.eq_or_lt with rfl|hδ
  · simp [hB.le]
  · have he := mul_le_mul_of_nonneg_right hs hB.le
    by_contra! hh
    nlinarith [mul_pos hδ (sub_pos.mpr hh)]

end DaviesCert

open Finset Filter
open scoped Topology

namespace DaviesSpectral

private theorem trig_summable {κ : Type*} (a f : κ → ℝ) (ha : Summable (fun k => |a k|))
    (hf : ∀ k, |f k| ≤ 1) : Summable (fun k => a k * f k) :=
  ha.of_norm_bounded (fun k => by
    rw [Real.norm_eq_abs,abs_mul]
    exact (mul_le_mul_of_nonneg_left (hf k) (abs_nonneg _)).trans_eq (mul_one _))

theorem second_frequency_moment {κ : Type*} (a b φ : κ → ℝ)
    (ha : Summable (fun k => |a k|)) (hb : Summable (fun k => |a k * b k|))
    (hc : Summable (fun k => |a k * (b k)^2|))
    (h : (fun t : ℝ => ∑' k, a k * Real.cos (φ k + t*b k)) =ᶠ[𝓝 0] 0) :
    (∑' k, a k * (b k)^2 * Real.cos (φ k)) = 0 := by
  let g (k : κ) (t : ℝ) := a k * Real.cos (φ k + t*b k)
  let f (k : κ) (t : ℝ) := -(a k*b k) * Real.sin (φ k + t*b k)
  let d (k : κ) (t : ℝ) := -(a k*(b k)^2) * Real.cos (φ k + t*b k)
  have angle (k : κ) (t : ℝ) : HasDerivAt (fun t => φ k + t*b k) (b k) t := by
    simpa using ((hasDerivAt_id t).mul_const (b k)).const_add (φ k)
  have hg (k : κ) (t : ℝ) : HasDerivAt (g k) (f k t) t := by
    convert ((angle k t).cos.const_mul (a k)) using 1 <;> first | rfl | ring
  have hf (k : κ) (t : ℝ) : HasDerivAt (f k) (d k t) t := by
    convert ((angle k t).sin.const_mul (-(a k*b k))) using 1 <;> first | rfl | ring
  have hfbound (k : κ) (t : ℝ) : ‖f k t‖ ≤ |a k*b k| := by
    simp only [f,Real.norm_eq_abs,abs_mul,abs_neg]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left
      (Real.abs_sin_le_one (φ k+t*b k)) (mul_nonneg (abs_nonneg (a k)) (abs_nonneg (b k)))
  have hdbound (k : κ) (t : ℝ) : ‖d k t‖ ≤ |a k*(b k)^2| := by
    simp only [d,Real.norm_eq_abs,abs_mul,abs_neg]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left
      (Real.abs_cos_le_one (φ k+t*b k)) (mul_nonneg (abs_nonneg (a k)) (abs_nonneg ((b k)^2)))
  have hs0 : Summable (fun k => g k 0) := trig_summable a _ ha (fun _ => Real.abs_cos_le_one _)
  have hs1 : Summable (fun k => f k 0) := hb.of_norm_bounded (fun k => hfbound k 0)
  have first (t : ℝ) := hasDerivAt_tsum hb hg hfbound hs0 t
  have second := hasDerivAt_tsum hc hf hdbound hs1 0
  change (fun t => ∑' k, g k t) =ᶠ[𝓝 0] 0 at h
  have hfirst : (fun t => ∑' k, f k t) =ᶠ[𝓝 0] 0 := by
    filter_upwards [h.deriv] with t ht
    simpa only [(first t).deriv,deriv_zero,Pi.zero_apply] using ht
  have hsecond := hfirst.deriv_eq
  rw [second.deriv,deriv_zero] at hsecond
  simpa [d,neg_mul,tsum_neg] using hsecond

theorem local_laplacian_step {ι κ : Type*} [Fintype ι]
    (a : κ → ℝ) (v : κ → ι → ℝ) (U : Set (ι → ℝ)) (hU : IsOpen U)
    (ha : Summable (fun k => |a k|))
    (hb : ∀ j, Summable (fun k => |a k * v k j|))
    (hc : ∀ j, Summable (fun k => |a k * (v k j)^2|))
    (h : ∀ x ∈ U, (∑' k, a k * Real.cos (∑ i, v k i*x i)) = 0) :
    ∀ x ∈ U, (∑' k, a k * (∑ i, (v k i)^2) * Real.cos (∑ i, v k i*x i)) = 0 := by
  classical
  intro x hx
  let φ (k : κ) := ∑ i, v k i * x i
  have coord (j : ι) : (∑' k, a k * (v k j)^2 * Real.cos (φ k)) = 0 := by
    let line (t : ℝ) (i : ι) := x i + if i=j then t else 0
    have hl : Continuous line := by
      apply continuous_pi
      intro i
      by_cases e : i=j <;> simp [line,e] <;> fun_prop
    have hzero : line 0 = x := by ext; simp [line]
    have hnear : ∀ᶠ t in 𝓝 (0:ℝ), line t ∈ U :=
      hl.continuousAt.eventually_mem (hU.mem_nhds (hzero ▸ hx))
    apply second_frequency_moment a (fun k => v k j) φ ha (hb j) (hc j)
    filter_upwards [hnear] with t ht
    have dot (k : κ) : (∑ i, v k i * line t i) = φ k+t*v k j := by
      simp [line,mul_add,Finset.sum_add_distrib,mul_ite,φ,mul_comm t]
    simpa only [dot,Pi.zero_apply] using h (line t) ht
  have hs (j : ι) : Summable (fun k => a k * (v k j)^2 * Real.cos (φ k)) :=
    trig_summable _ _ (hc j) (fun _ => Real.abs_cos_le_one _)
  calc
    _ = ∑' k, ∑ j, a k*(v k j)^2*Real.cos (φ k) := by
      apply tsum_congr
      intro k
      simp only [φ,Finset.mul_sum,Finset.sum_mul]
    _ = ∑ j, ∑' k, a k*(v k j)^2*Real.cos (φ k) := Summable.tsum_finsetSum (fun j _ => hs j)
    _ = 0 := by simp only [coord,sum_const_zero]

theorem polynomial_multiplier {ι κ : Type*} [Fintype ι]
    (a : κ → ℝ) (v : κ → ι → ℝ) (U : Set (ι → ℝ)) (hU : IsOpen U)
    (rapid : ∀ m : ℕ, Summable (fun k => |a k| * (1+∑ i, (v k i)^2)^m))
    (zero : ∀ x ∈ U, (∑' k, a k*Real.cos (∑ i, v k i*x i)) = 0)
    (P : Polynomial ℝ) (x : ι → ℝ) (hx : x ∈ U) :
    (∑' k, a k * P.eval (∑ i, (v k i)^2) * Real.cos (∑ i, v k i*x i)) = 0 := by
  classical
  let R (k : κ) := ∑ i, (v k i)^2
  have hr (k : κ) : 0 ≤ R k := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hpow (m : ℕ) (k : κ) : |a k*R k^m| ≤ |a k| *(1+R k)^m := by
    rw [abs_mul,abs_of_nonneg (pow_nonneg (hr k) _)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hr k) (by linarith) m) (abs_nonneg _)
  have sm (m : ℕ) : Summable (fun k => |a k*R k^m|) :=
    (rapid m).of_norm_bounded fun k => by simpa only [Real.norm_eq_abs,abs_abs] using hpow m k
  have hs (m : ℕ) (b : κ → ℝ) (hb : ∀ k, |b k| ≤ 1+R k) :
      Summable (fun k => |(a k*R k^m)*b k|) := by
    apply (rapid (m+1)).of_norm_bounded
    intro k
    simp only [Real.norm_eq_abs,abs_abs]
    rw [abs_mul,pow_succ,← mul_assoc]
    exact mul_le_mul (hpow m k) (hb k) (abs_nonneg _)
      (mul_nonneg (abs_nonneg _) (pow_nonneg (by linarith [hr k]) _))
  have one (j : ι) (k : κ) : (v k j)^2 ≤ R k :=
    Finset.single_le_sum (s:=univ) (fun i _ => sq_nonneg (v k i)) (mem_univ j)
  have mon (m : ℕ) : ∀ y ∈ U,
      (∑' k, (a k*R k^m)*Real.cos (∑ i, v k i*y i))=0 := by
    induction m with
    | zero => simpa only [pow_zero,mul_one] using zero
    | succ m ih =>
      have a1 (j : ι) : Summable (fun k => |a k*R k^m*v k j|) := by
        apply hs m
        intro k
        nlinarith [sq_nonneg (|v k j| - 1),sq_abs (v k j),one j k,hr k]
      have a2 (j : ι) : Summable (fun k => |a k*R k^m*(v k j)^2|) := by
        apply hs m
        intro k
        rw [abs_of_nonneg (sq_nonneg _)]
        linarith [one j k]
      simpa only [pow_succ,mul_assoc,R] using
        local_laplacian_step (fun k => a k*R k^m) v U hU (sm m) a1 a2 ih
  let c (k : κ) := Real.cos (∑ i, v k i*x i)
  have hc (m : ℕ) : Summable (fun k => (a k*R k^m)*c k) :=
    trig_summable _ c (sm m) fun _ => Real.abs_cos_le_one _
  calc
    _ = ∑' k, ∑ m ∈ range (P.natDegree+1), P.coeff m*((a k*R k^m)*c k) := by
      apply tsum_congr
      intro k
      change a k*P.eval (R k)*c k = _
      rw [Polynomial.eval_eq_sum_range,Finset.mul_sum,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro m _
      ring
    _ = ∑ m ∈ range (P.natDegree+1), ∑' k, P.coeff m*((a k*R k^m)*c k) :=
      Summable.tsum_finsetSum (fun m _ => (hc m).mul_left _)
    _ = 0 := by
      simp only [tsum_mul_left,c,mon _ x hx,mul_zero,Finset.sum_const_zero]

end DaviesSpectral

namespace DaviesSpectral
theorem polynomial_summable {κ : Type*} (a R : κ → ℝ) (hR : ∀ k, 0 ≤ R k)
    (h : ∀ m : ℕ, Summable (fun k => |a k| * (1+R k)^m)) (P : Polynomial ℝ) :
    Summable (fun k => |a k*P.eval (R k)|) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    apply (hp.add hq).of_norm_bounded
    intro k
    simp only [Polynomial.eval_add, mul_add, Real.norm_eq_abs, abs_abs]
    exact abs_add_le _ _
  | monomial m c =>
    apply ((h m).mul_left |c|).of_norm_bounded
    intro k
    simp only [Polynomial.eval_monomial,Real.norm_eq_abs,abs_abs,abs_mul,
      abs_of_nonneg (pow_nonneg (hR k) m)]
    have hp := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (hR k) (show R k ≤ 1+R k by linarith) m)
      (mul_nonneg (abs_nonneg c) (abs_nonneg (a k)))
    linarith only [hp]
end DaviesSpectral
open Finset WithLp MeasureTheory
namespace DaviesCert

theorem omega_zero {d : ℕ} (hd : 3 ≤ d) : omegaD d 0=1 := by
  let j : Fin d := ⟨0,by omega⟩
  obtain ⟨μ,hμ,hS,hI⟩ := unit_sphere_law j
  let : IsProbabilityMeasure μ := hμ
  have e := DaviesSphereMoment.sphere_cosine_projection j hd μ hS hI 0 0
  simpa [omegaD] using e.symm

theorem spectrum_bound {ι : Type*} [Countable ι] (o : ι) {d : ℕ} (hd : 3 ≤ d)
    (w : ι → ℝ) (v : ι → Fin d → ℝ) (δ B : ℝ) (P : Polynomial ℝ)
    (hδ : 0 ≤ δ) (hB : 0 < B) (hP : P.eval 0=1)
    (hc : ∀ s : ℝ, 0 ≤ s → -B ≤ P.eval (s^2)*omegaD d (s/(2*Real.pi)))
    (wp : ∀ k,0 ≤ w k) (wo : w o=δ^2) (vo : v o=0)
    (wm : ∑' k,w k ≤ δ)
    (rapid : ∀ m : ℕ, Summable (fun k => |w k| *(1+∑ i,(v k i)^2)^m))
    (U : Set (Fin d → ℝ)) (hU : IsOpen U) (sphere : ∀ x,(∑ i,(x i)^2)=1 → x ∈ U)
    (vanish : ∀ x ∈ U,(∑' k,w k*Real.cos (∑ i,v k i*x i))=0) :
    δ ≤ B/(1+B) := by
  let R (k : ι) := ∑ i,(v k i)^2
  let s (k : ι) := ‖(toLp 2 (v k):EuclideanSpace ℝ (Fin d))‖
  have ss (k : ι) : (s k)^2=R k := EuclideanSpace.real_norm_sq_eq _
  let H (k : ι) := P.eval (R k)*omegaD d (s k/(2*Real.pi))
  have sw : Summable w := by
    simpa [abs_of_nonneg,wp] using rapid 0
  have lr (k : ι) : 0 ≤ R k := sum_nonneg fun _ _ => sq_nonneg _
  have a := DaviesSpectral.polynomial_summable w R lr rapid P
  have az (x : EuclideanSpace ℝ (Fin d)) (hx : ‖x‖=1) :
      (∑' k,(w k * P.eval (R k))*Real.cos (∑ i,v k i*x i))=0 := by
    have hxx : (∑ i,(x i)^2)=1 := by rw [← EuclideanSpace.real_norm_sq_eq,hx]; norm_num
    exact DaviesSpectral.polynomial_multiplier w v U hU rapid vanish P x.ofLp (sphere x.ofLp hxx)
  obtain ⟨sum,zero⟩ := radial_series_vanishes hd _ v a az
  have lo (k : ι) : -B ≤ H k := by simpa only [H,ss k] using hc (s k) (norm_nonneg _)
  have ho : H o = 1 := by simp [H,R,s,vo,hP,omega_zero hd]
  apply spectral_density_bound o w H δ B hδ hB wp wo sw wm ho lo
  · simpa only [H,s,mul_assoc] using sum
  · simpa only [H,s,mul_assoc] using zero

end DaviesCert

open Set MeasureTheory Function
open scoped Topology ContDiff Manifold
namespace DaviesCert

theorem separated_neighborhoods {T E : Type*} [TopologicalSpace T] [TopologicalSpace E]
    [T2Space T] [AddGroup T] [IsTopologicalAddGroup T]
    (K : Set T) (D : Set E) (p : E → T) (pcont : Continuous p)
    (hK : IsCompact K) (hD : IsCompact D)
    (avoid : ∀ k ∈ K, ∀ l ∈ K, ∀ x ∈ D,k+p x≠l) :
    ∃ V : Set T, IsOpen V ∧ K ⊆ V ∧ ∃ U : Set E, IsOpen U ∧ D ⊆ U ∧
      ∀ k ∈ V, ∀ l ∈ V, ∀ x ∈ U,k+p x≠l := by
  let B : Set ((T×T)×E) := {z | z.1.1+p z.2 ≠ z.1.2}
  have hop : IsOpen B := (isClosed_eq
    ((continuous_fst.comp continuous_fst).add (pcont.comp continuous_snd))
    (continuous_snd.comp continuous_fst)).isOpen_compl
  obtain ⟨W,U,hW,hU,hKK,hDU,hWU⟩ := generalized_tube_lemma (hK.prod hK) hD hop
    (fun z hz => avoid z.1.1 hz.1.1 z.1.2 hz.1.2 z.2 hz.2)
  obtain ⟨V,V',hV,hV',hKV,hKV',hpair⟩ := generalized_tube_lemma hK hK hW hKK
  exact ⟨V ∩ V',hV.inter hV',subset_inter hKV hKV',U,hU,hDU,fun k hk l hl x hx =>
    hWU (show ((k,l),x) ∈ W ×ˢ U from ⟨hpair (show (k,l) ∈ V ×ˢ V' from ⟨hk.1,hl.2⟩),hx⟩)⟩

abbrev Torus (d : ℕ) := Fin d → UnitAddCircle
noncomputable def torusShift {d : ℕ} (L : ℝ) (x : Fin d → ℝ) : Torus d :=
  fun i => ((x i/L:ℝ):UnitAddCircle)

theorem smooth_majorant {d : ℕ} (K V : Set (Torus d)) (hK : IsCompact K)
    (hV : IsOpen V) (hKV : K ⊆ V) :
    ∃ g : Torus d → ℝ, Continuous g ∧
      ContDiff ℝ ∞ (fun x : Fin d → ℝ => g (fun i => (x i:UnitAddCircle))) ∧
      (∀ z, 0 ≤ g z ∧ g z ≤ 1) ∧ (∀ z ∈ K,g z=1) ∧ support g ⊆ V := by
  classical
  let emb (z : Torus d) : Fin d → ℂ := fun i => (AddCircle.toCircle (z i):ℂ)
  have ec : Continuous emb := continuous_pi fun i =>
    continuous_subtype_val.comp (AddCircle.continuous_toCircle.comp (continuous_apply i))
  have ei : Injective emb := by
    intro z w h
    funext i
    apply AddCircle.injective_toCircle one_ne_zero
    apply Subtype.ext
    exact congrFun h i
  let W := (emb '' Vᶜ)ᶜ
  have hW : IsOpen W := ((hV.isClosed_compl.isCompact.image ec).isClosed).isOpen_compl
  have hsub : emb '' K ⊆ W := by
    rintro _ ⟨z,hz,rfl⟩ ⟨y,hy,he⟩
    exact hy ((ei he).symm ▸ hKV hz)
  obtain ⟨F,hF,hFr,hFs,hFo⟩ := exists_contMDiff_support_eq_eq_one_iff
    (n:=(⊤ : ℕ∞)) (𝓘(ℝ,Fin d → ℂ)) hW (hK.image ec).isClosed hsub
  have sm : ContDiff ℝ ∞ F := hF.contDiff
  refine ⟨F ∘ emb,sm.continuous.comp ec,?_,fun z => hFr ⟨_,rfl⟩,
    fun z hz => (hFo _).mp ⟨_,hz,rfl⟩,?_⟩
  · apply sm.comp
    apply contDiff_pi.mpr
    intro i
    change ContDiff ℝ ∞ (fun x : Fin d → ℝ => (AddCircle.toCircle ((x i:ℝ):UnitAddCircle):ℂ))
    simp only [AddCircle.toCircle_apply_mk,Circle.coe_exp]
    apply (Complex.contDiff_exp (𝕜:=ℝ)).comp
    exact (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul (contDiff_apply ℝ ℝ i))).mul contDiff_const
  · intro z hz
    by_contra hz'
    have ht : emb z ∈ W := hFs ▸ (show emb z ∈ support F from hz)
    exact ht ⟨z,hz',rfl⟩

theorem smooth_avoiding {d : ℕ} (L : ℝ) (K : Set (Torus d)) (hK : IsCompact K)
    (avoid : ∀ k ∈ K, ∀ l ∈ K, ∀ x : Fin d → ℝ, (∑ i,(x i)^2)=1 → k+torusShift L x≠l) :
    ∃ (g : Torus d → ℝ) (U : Set (Fin d → ℝ)), Continuous g ∧
      ContDiff ℝ ∞ (fun x : Fin d → ℝ => g (fun i => (x i:UnitAddCircle))) ∧
      (∀ z, 0 ≤ g z ∧ g z ≤ 1) ∧ (∀ z ∈ K,g z=1) ∧ IsOpen U ∧
      (∀ x : Fin d → ℝ,(∑ i,(x i)^2)=1 → x ∈ U) ∧
      ∀ x ∈ U,∀ z,g z * g (z+torusShift L x)=0 := by
  let D : Set (Fin d → ℝ) := {x | (∑ i,(x i)^2)=1}
  let E := EuclideanSpace ℝ (Fin d)
  have hD : IsCompact D := by
    convert (isCompact_sphere (0:E) 1).image (PiLp.continuous_ofLp 2 _) using 1
    ext x
    simp only [D,mem_ofPred_eq,mem_image,Metric.mem_sphere,dist_zero_right]
    constructor
    · intro hx
      have h := EuclideanSpace.real_norm_sq_eq (WithLp.toLp 2 x)
      exact ⟨_,by nlinarith only [h,hx,norm_nonneg (WithLp.toLp 2 x)],rfl⟩
    · rintro ⟨y,hy,rfl⟩
      rw [← EuclideanSpace.real_norm_sq_eq,hy]
      norm_num
  have pc : Continuous (torusShift (d:=d) L) := continuous_pi (fun i =>
    (AddCircle.continuous_mk' (1:ℝ)).comp ((continuous_apply i : Continuous (fun x : Fin d → ℝ => x i)).div_const L))
  obtain ⟨V,hV,hKV,U,hU,hDU,h⟩ := separated_neighborhoods K D _ pc hK hD avoid
  obtain ⟨g,gc,gs,gr,gK,gV⟩ := smooth_majorant K V hK hV hKV
  refine ⟨g,U,gc,gs,gr,gK,hU,fun _ => @hDU _,fun x hx z => ?_⟩
  by_contra! hh
  have hz := (mul_ne_zero_iff.mp hh)
  exact h z (gV hz.1) _ (gV hz.2) x hx rfl

end DaviesCert

open MeasureTheory Finset Complex UnitAddTorus
open scoped ComplexConjugate Real

namespace DaviesSpectral

theorem torus_complex_autocorrelation {ι : Type*} [Fintype ι] (g : C(UnitAddTorus ι,ℂ))
    (x : UnitAddTorus ι) :
    HasSum (fun n => ((‖mFourierCoeff g n‖^2:ℝ):ℂ)*mFourier n x)
      (∫ t, conj (g t)*g (t+x)) := by
  exact lp_complex_autocorrelation g
    (g.continuous.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) x

theorem torus_character_lift {ι : Type*} [Fintype ι] (n : ι → ℤ) (x : ι → ℝ) :
    mFourier n (fun i => (x i : UnitAddCircle)) = Complex.exp ((↑(∑ i,2*π*(n i:ℝ)*x i):ℂ) * Complex.I) := by
  simp only [UnitAddTorus.mFourier,ContinuousMap.coe_mk,fourier_coe_apply,Complex.ofReal_one,div_one]
  rw [← Complex.exp_sum, Complex.ofReal_sum,Finset.sum_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  push_cast
  ring

theorem torus_real_autocorrelation {ι : Type*} [Fintype ι] (g : C(UnitAddTorus ι,ℝ))
    (L : ℝ) (x : ι → ℝ) :
    HasSum (fun n => ‖mFourierCoeff (fun t => (g t:ℂ)) n‖^2 *
      Real.cos (∑ i, (2*π*(n i:ℝ)/L)*x i))
      (∫ t, g t * g (t + fun i => ((x i / L:ℝ):UnitAddCircle))) := by
  let G : C(UnitAddTorus ι,ℂ) := ⟨fun t => (g t:ℂ),Complex.continuous_ofReal.comp g.continuous⟩
  let u : UnitAddTorus ι := fun i => ((x i/L:ℝ):UnitAddCircle)
  have h := RCLike.hasSum_re ℂ (torus_complex_autocorrelation G u)
  have hm : (∫ t, conj (G t)*G (t+u)) = (↑(∫ t, g t*g (t+u)) : ℂ) := by
    rw [← integral_complex_ofReal]
    apply integral_congr_ae
    exact ae_of_all _ (fun t => by simp [G])
  change HasSum (fun n => ((↑(‖mFourierCoeff G n‖^2:ℝ):ℂ)*mFourier n u).re)
      (∫ t, conj (G t)*G (t+u)).re at h
  rw [hm,Complex.ofReal_re] at h
  apply h.congr_fun
  intro n
  change ‖mFourierCoeff G n‖^2 * _ = _
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  rw [show mFourier n u = _ from torus_character_lift n (fun i => x i/L),Complex.exp_ofReal_mul_I_re]
  congr 2
  apply Finset.sum_congr rfl
  intro i _
  ring

end DaviesSpectral

open Filter
open scoped Topology ContDiff

namespace DaviesSpectral

theorem torus_smooth_direction {ι : Type*} [Fintype ι] (g : UnitAddTorus ι → ℂ)
    (smooth : ContDiff ℝ ∞ (fun y : ι → ℝ => g (fun i => (y i : UnitAddCircle)))) (w : ι → ℝ) :
    ∃ G : C(UnitAddTorus ι,ℂ),
      ContDiff ℝ ∞ (fun y : ι → ℝ => G (fun i => (y i : UnitAddCircle))) ∧
      ∀ (x : UnitAddTorus ι) (t : ℝ),
        HasDerivAt (fun s : ℝ => g (x + fun i => ((s*w i : ℝ) : UnitAddCircle)))
          (G (x + fun i => ((t*w i : ℝ) : UnitAddCircle))) t := by
  let projectTorus (y : ι → ℝ) : UnitAddTorus ι := fun i => (y i:UnitAddCircle)
  let f := g ∘ projectTorus
  let G (x : UnitAddTorus ι) := deriv (fun s : ℝ => g (x+projectTorus (s • w))) 0
  have hquot : IsOpenQuotientMap projectTorus :=
    IsOpenQuotientMap.piMap (fun _ : ι => QuotientAddGroup.isOpenQuotientMap_mk)
  have add (y z : ι → ℝ) : projectTorus (y+z)=projectTorus y+projectTorus z := by rfl
  have diff (y : ι → ℝ) (t : ℝ) : HasDerivAt (fun s : ℝ => g (projectTorus y + projectTorus (s • w)))
      (fderiv ℝ f (y+t • w) w) t := by
    have inner : HasDerivAt (fun s : ℝ => y+s • w) w t := by
      simpa only [one_smul] using ((hasDerivAt_id' t).smul_const w).const_add y
    exact ((smooth.differentiable (by simp)).differentiableAt.hasFDerivAt.comp_hasDerivAt t inner)
  have eval (y : ι → ℝ) : G (projectTorus y) = fderiv ℝ f y w := by
    simpa only [G,zero_smul,add_zero] using (diff y 0).deriv
  have hsm : ContDiff ℝ ∞ (G ∘ projectTorus) := by
    have hh : ContDiff ℝ ∞ (fun y => fderiv ℝ f y w) :=
      (smooth.fderiv_right (by simp)).clm_apply contDiff_const
    simpa only [Function.comp_def,eval] using hh
  have hcont : Continuous G := hquot.continuous_comp_iff.mp hsm.continuous
  refine ⟨⟨G,hcont⟩,hsm,?_⟩
  intro x t
  obtain ⟨y,rfl⟩ := hquot.surjective x
  change HasDerivAt (fun s : ℝ => g (projectTorus y + projectTorus (s • w))) (G (projectTorus y + projectTorus (t • w))) t
  rw [← add,eval]
  exact diff y t

end DaviesSpectral

open Finset MeasureTheory UnitAddTorus Complex
open scoped Topology ContDiff Real

namespace DaviesSpectral

theorem torus_direction_coeff {ι : Type*} [Fintype ι] (g G : C(UnitAddTorus ι,ℂ))
    (w : ι → ℝ) (hG : ∀ (x : UnitAddTorus ι) (t : ℝ),
      HasDerivAt (fun s : ℝ => g (x + fun i => ((s*w i:ℝ):UnitAddCircle)))
        (G (x + fun i => ((t*w i:ℝ):UnitAddCircle))) t) (n : ι → ℤ) :
    mFourierCoeff G n = (↑(∑ i, 2*π*(n i:ℝ)*w i):ℂ) * Complex.I * mFourierCoeff g n := by
  let μ := Measure.pi (fun _ : ι => (AddCircle.haarAddCircle : Measure UnitAddCircle))
  let u (s : ℝ) : UnitAddTorus ι := fun i => ((s*w i:ℝ):UnitAddCircle)
  let f (s : ℝ) (x : UnitAddTorus ι) := mFourier (-n) x * g (x+u s)
  let d (s : ℝ) (x : UnitAddTorus ι) := mFourier (-n) x * G (x+u s)
  have fcont (s : ℝ) : Continuous (f s) :=
    (mFourier (-n)).continuous.mul (g.continuous.comp (continuous_id.add continuous_const))
  have dcont (s : ℝ) : Continuous (d s) :=
    (mFourier (-n)).continuous.mul (G.continuous.comp (continuous_id.add continuous_const))
  have dbound (s : ℝ) (x : UnitAddTorus ι) : ‖d s x‖ ≤ ‖G‖ := by
    have unit : ‖mFourier (-n) x‖ = 1 := by simp [mFourier,Circle.norm_coe]
    simpa only [d,norm_mul,unit,one_mul] using G.norm_coe_le_norm (x+u s)
  have df := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ:=μ)
    (F:=f) (F':=d) (x₀:=(0:ℝ)) (s:=Set.univ) (bound:=fun _ => ‖G‖) Filter.univ_mem
    (Filter.Eventually.of_forall fun s => (fcont s).aestronglyMeasurable)
    ((fcont 0).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (dcont 0).aestronglyMeasurable (ae_of_all _ (fun x s _ => dbound s x))
    (integrable_const _) (ae_of_all _ (fun x s _ => (hG x s).const_mul _))).2
  let b : ℝ := ∑ i, 2*π*(n i:ℝ)*w i
  have shift (s : ℝ) : (∫ x, f s x ∂μ) =
      Complex.exp ((s:ℂ)*((b:ℂ)*Complex.I)) * mFourierCoeff g n := by
    change mFourierCoeff (fun x => g (x+u s)) n = _
    rw [torus_translate_coeff,torus_character_lift n (fun i => s*w i)]
    congr 2
    have e : (∑ i, 2*π*(n i:ℝ)*(s*w i))=s*b := by
      rw [show s*b = ∑ i,s*(2*π*(n i:ℝ)*w i) by simp only [b,Finset.mul_sum]]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [e,Complex.ofReal_mul,mul_assoc]
  have du : u 0 = 0 := by ext i; simp [u]
  have at0 : (∫ x, d 0 x ∂μ) = mFourierCoeff G n := by
    simp only [d,du,add_zero,mFourierCoeff,smul_eq_mul]
    rfl
  rw [at0] at df
  simp_rw [shift] at df
  have ex : HasDerivAt (fun s : ℝ => Complex.exp ((s:ℂ)*((b:ℂ)*Complex.I))*mFourierCoeff g n)
      ((b:ℂ)*Complex.I*mFourierCoeff g n) 0 := by
    have realD : HasDerivAt (fun s : ℝ => (s:ℂ)) 1 (0:ℝ) := by
      simpa only [Complex.ofRealCLM_apply,Complex.ofReal_one] using! (Complex.ofRealCLM.hasDerivAt (x:=(0:ℝ)))
    simpa using ((realD.mul_const ((b:ℂ)*Complex.I)).cexp.mul_const (mFourierCoeff g n))
  exact df.unique ex

end DaviesSpectral

open MeasureTheory Finset UnitAddTorus
open scoped ContDiff Real

namespace DaviesSpectral

theorem torus_parseval_summable {ι : Type*} [Fintype ι] (g : C(UnitAddTorus ι,ℂ)) :
    Summable (fun n => ‖mFourierCoeff g n‖^2) := by
  let μ := Measure.pi (fun _ : ι => (AddCircle.haarAddCircle : Measure UnitAddCircle))
  apply (hasSum_sq_mFourierCoeff (g.toLp 2 μ ℂ)).summable.congr
  intro n
  exact congrArg (fun z : ℂ => ‖z‖^2) (mFourierCoeff_toLp g n)

theorem torus_rapid_complex {ι : Type*} [Fintype ι] (L : ℝ) (g : C(UnitAddTorus ι,ℂ))
    (smooth : ContDiff ℝ ∞ (fun y : ι → ℝ => g (fun i => (y i : UnitAddCircle)))) (m : ℕ) :
    Summable (fun n => ‖mFourierCoeff g n‖^2 * (1+∑ i,(2*π*(n i:ℝ)/L)^2)^m) := by
  classical
  induction m generalizing g with
  | zero => simpa using torus_parseval_summable g
  | succ m ih =>
    choose G hs der using fun j : ι => torus_smooth_direction g smooth (Pi.single j (1/L))
    have weight (j : ι) (n : ι → ℤ) :
        ‖mFourierCoeff (G j) n‖^2 = ‖mFourierCoeff g n‖^2*(2*π*(n j:ℝ)/L)^2 := by
      have hh := torus_direction_coeff g (G j) (Pi.single j (1/L)) (der j) n
      have e : (∑ i, 2*π*(n i:ℝ)*((Pi.single j (1/L):ι → ℝ) i)) = 2*π*(n j:ℝ)/L := by
        rw [Finset.sum_eq_single j]
        · simp [div_eq_mul_inv]
        · intro i _ h
          simp [Pi.single_eq_of_ne h]
        · simp
      rw [e] at hh
      rw [hh]
      simp only [norm_mul,Complex.norm_real,Complex.norm_I,Real.norm_eq_abs,mul_one,mul_pow,sq_abs]
      ring
    let R (n : ι → ℤ) := ∑ i,(2*π*(n i:ℝ)/L)^2
    have sumD (S : Finset ι) : Summable (fun n => ∑ j ∈ S, ‖mFourierCoeff (G j) n‖^2 * (1+R n)^m) := by
      induction S using Finset.induction_on with
      | empty => simp
      | insert j S hj hi =>
        simpa only [Finset.sum_insert hj] using (ih (G j) (hs j)).add hi
    apply ((ih g smooth).add (sumD Finset.univ)).congr
    intro n
    simp only [weight]
    change _ + (∑ j, ‖mFourierCoeff g n‖^2 * (2*π*(n j:ℝ)/L)^2 * (1+R n)^m) =
      ‖mFourierCoeff g n‖^2 * (1+R n)^(m+1)
    rw [← Finset.sum_mul,← Finset.mul_sum]
    change ‖mFourierCoeff g n‖^2*(1+R n)^m+‖mFourierCoeff g n‖^2*R n*(1+R n)^m = _
    ring

theorem torus_rapid {ι : Type*} [Fintype ι] (L : ℝ) (g : C(UnitAddTorus ι,ℝ))
    (smooth : ContDiff ℝ ∞ (fun y : ι → ℝ => g (fun i => (y i : UnitAddCircle)))) (m : ℕ) :
    Summable (fun n => |‖mFourierCoeff (fun t => (g t:ℂ)) n‖^2| *
      (1+∑ i,(2*π*(n i:ℝ)/L)^2)^m) := by
  let G : C(UnitAddTorus ι,ℂ) := ⟨fun t => (g t:ℂ),Complex.continuous_ofReal.comp g.continuous⟩
  have h : ContDiff ℝ ∞ (fun y : ι → ℝ => G (fun i => (y i : UnitAddCircle))) :=
    Complex.ofRealCLM.contDiff.comp smooth
  apply (torus_rapid_complex L G h m).congr
  intro n
  rw [abs_of_nonneg (sq_nonneg (‖mFourierCoeff (fun t => (g t:ℂ)) n‖))]
  rfl

end DaviesSpectral

open MeasureTheory UnitAddTorus
open scoped Real ContDiff

namespace DaviesCert

theorem periodic_compact_bound {d : ℕ} (hd : 3 ≤ d) (L B : ℝ) (P : Polynomial ℝ)
    (hB : 0 < B) (hP : P.eval 0=1)
    (hc : ∀ s : ℝ, 0 ≤ s → -B ≤ P.eval (s^2)*omegaD d (s/(2*π)))
    (K : Set (Torus d)) (hK : IsCompact K)
    (avoid : ∀ k ∈ K, ∀ l ∈ K, ∀ x : Fin d → ℝ, (∑ i,(x i)^2)=1 → k+torusShift L x ≠ l) :
    volume.real K ≤ B/(1+B) := by
  classical
  obtain ⟨g,U,gc,gs,g01,gK,hU,sphere,off⟩ := smooth_avoiding L K hK avoid
  let G : C(UnitAddTorus (Fin d),ℝ) := ⟨g,gc⟩
  let w (n : Fin d → ℤ) := ‖mFourierCoeff (fun t => (g t:ℂ)) n‖^2
  let v (n : Fin d → ℤ) (i : Fin d) := 2*π*(n i:ℝ)/L
  let δ : ℝ := ∫ t, g t
  have gpos (t) := (g01 t).1
  have gI : Integrable g := gc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have mass : volume.real K ≤ δ := by
    rw [← integral_indicator_one hK.measurableSet]
    apply integral_mono ((integrable_const (1:ℝ)).indicator hK.measurableSet) gI
    intro t
    by_cases ht : t ∈ K
    · simp [ht,gK t ht]
    · simp [ht,gpos]
  apply mass.trans
  apply spectrum_bound (0:Fin d → ℤ) hd w v δ B P (integral_nonneg gpos) hB hP hc
    (fun n => sq_nonneg _) _ _ _ (DaviesSpectral.torus_rapid L G gs) U hU sphere
  · intro x hx
    have h := (DaviesSpectral.torus_real_autocorrelation G L x).tsum_eq
    have z : (∫ t, g t * g (t+torusShift L x)) = 0 := by simp_rw [off x hx]; simp
    exact h.trans z
  · have coeff : mFourierCoeff (fun t => (g t:ℂ)) (0 : Fin d → ℤ) = (δ:ℂ) := by
      simp only [mFourierCoeff,neg_zero,mFourier_zero,ContinuousMap.one_apply,one_smul]
      change (∫ t, (g t : ℂ) ∂Measure.pi (fun _ : Fin d => (AddCircle.haarAddCircle : Measure UnitAddCircle))) = _
      rw [← DaviesSpectral.torus_volume,integral_complex_ofReal]
    change ‖mFourierCoeff (fun t => (g t:ℂ)) (0 : Fin d → ℤ)‖^2=δ^2
    rw [coeff,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  · ext i
    simp [v]
  · have h := (DaviesSpectral.torus_real_autocorrelation G L 0).tsum_eq
    have z : (∑' n,w n) = ∫ t,g t*g t := by
      simpa [w,G,show (fun _ : Fin d => (0:UnitAddCircle)) = 0 from rfl] using h
    rw [z]
    apply integral_mono ((gc.mul gc).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) gI
    exact fun t => mul_le_of_le_one_right (g01 t).1 (g01 t).2

end DaviesCert

open MeasureTheory
namespace DaviesCert

end DaviesCert

end

section
open Filter Set MeasureTheory
open scoped Topology FourierTransform Real

namespace DaviesCert

private theorem cosine_weight_decay (g : ℝ → ℝ) (hg : Continuous g) :
    Tendsto (fun t : ℝ => ∫ u in (-1:ℝ)..1, Real.cos (2*Real.pi*t*u)*g u) atTop (𝓝 0) := by
  classical
  let S := Ioc (-1:ℝ) 1
  let f : ℝ → ℂ := S.indicator fun u => (g u : ℂ)
  have hm : MeasurableSet S := measurableSet_Ioc
  have h := (Real.tendsto_integral_exp_smul_cocompact f).mono_left atTop_le_cocompact
  have hr := (Complex.continuous_re.tendsto 0).comp h
  change Tendsto _ atTop (𝓝 (0:ℝ)) at hr
  convert hr using 1
  funext t
  change _ = (∫ u : ℝ, Real.fourierChar (-(u*t)) • f u).re
  have eq : (fun u : ℝ => Real.fourierChar (-(u*t)) • f u) =
      S.indicator (fun u => (Complex.exp ((2*Real.pi*(-(u*t)):ℝ)*Complex.I)) * (g u : ℂ)) := by
    funext u
    by_cases hu : u ∈ S <;> simp [f,hu,Circle.smul_def,Real.fourierChar_apply]
  rw [eq,integral_indicator hm, intervalIntegral.integral_of_le (by norm_num)]
  let b (u : ℝ) := Complex.exp ((2*Real.pi*(-(u*t)):ℝ)*Complex.I) * (g u : ℂ)
  have hb : Continuous b := by dsimp [b]; fun_prop
  have hi : IntegrableOn b S := hb.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  change _ = (∫ u in S, b u).re
  change _ = RCLike.re (∫ u in S, b u)
  rw [← integral_re hi]
  apply setIntegral_congr_fun hm
  intro u _
  change _ = (Complex.exp (↑(2*Real.pi*(-(u*t))) * Complex.I) * (g u : ℂ)).re
  rw [Complex.mul_re,Complex.exp_re]
  simp [mul_left_comm,mul_comm,mul_assoc]

theorem omega_analytic_data {d : ℕ} (hd : 3 ≤ d) :
    Continuous (omegaD d) ∧ (∀ t : ℝ, |omegaD d t| ≤ 1) ∧
      Tendsto (omegaD d) atTop (𝓝 0) := by
  let a : ℝ := ((d:ℝ)-3)/2
  have ha : 0 ≤ a := by
    dsimp [a]
    have h : (3:ℝ) ≤ (d:ℝ) := by exact_mod_cast hd
    linarith
  let g (u : ℝ) := (1-u^2)^a
  have cg : Continuous g :=
    (Real.continuous_rpow_const ha).comp (by fun_prop : Continuous (fun u : ℝ => 1-u^2))
  let D := ∫ u in (-1:ℝ)..1, g u
  have pd : 0 < D := by
    apply intervalIntegral.intervalIntegral_pos_of_pos_on (cg.intervalIntegrable _ _)
    · intro u hu
      apply Real.rpow_pos_of_pos
      nlinarith [mul_pos (sub_pos.mpr hu.2) (show 0<u+1 by linarith [hu.1])]
    · norm_num
  let F (t u : ℝ) := Real.cos (2*π*t*u)*g u
  have atF (t : ℝ) : omegaD d t = (∫ u in (-1:ℝ)..1, F t u)/D := rfl
  refine ⟨?_,?_,?_⟩
  · change Continuous (fun t => (∫ u in (-1:ℝ)..1, F t u)/D)
    apply Continuous.div_const
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    change Continuous (fun z : ℝ×ℝ => Real.cos (2*π*z.1*z.2)*g z.2)
    fun_prop
  · intro t
    rw [atF t,abs_div,abs_of_pos pd,div_le_one pd, ← Real.norm_eq_abs]
    apply intervalIntegral.norm_integral_le_of_norm_le (by norm_num)
      (ae_of_all _ fun u hu => ?_) (cg.intervalIntegrable _ _)
    have wg : 0 ≤ g u := Real.rpow_nonneg
      (by nlinarith [mul_nonneg (sub_nonneg.mpr hu.2) (show 0≤u+1 by linarith [hu.1])]) _
    simp only [F,Real.norm_eq_abs,abs_mul,abs_of_nonneg wg]
    exact mul_le_of_le_one_left wg (abs_le.mpr ⟨Real.neg_one_le_cos _,Real.cos_le_one _⟩)
  · change Tendsto (fun t : ℝ => (∫ u in (-1:ℝ)..1, Real.cos (2*π*t*u)*g u)/D) atTop (𝓝 0)
    simpa only [zero_div] using (cosine_weight_decay g cg).div_const D

end DaviesCert
end

end

section
section

open Set Metric MeasureTheory
open scoped Topology InnerProductSpace ENNReal
namespace DaviesPeriodic

abbrev L2R {X : Type*} [MeasurableSpace X] (μ : Measure X) := Lp ℝ 2 μ

noncomputable def positiveBall {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ] : Set (WeakDual ℝ (L2R μ)) :=
  (WeakDual.toStrongDual ⁻¹' closedBall (0 : StrongDual ℝ (L2R μ)) 1) ∩
    {u | ∀ (s : Set X) (hs : MeasurableSet s),
      u (indicatorConstLp 2 hs (measure_ne_top μ s) (1:ℝ)) ∈ Icc 0 (μ.real s)}

theorem positiveBall_compact {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ] :
    IsCompact (positiveBall μ) := by
  apply (WeakDual.isCompact_closedBall (0 : StrongDual ℝ (L2R μ)) 1).inter_right
  simp only [ofPred_forall]
  exact isClosed_iInter fun s => isClosed_iInter fun hs =>
    isClosed_Icc.preimage (WeakDual.eval_continuous (indicatorConstLp 2 hs (measure_ne_top μ s) 1))

noncomputable def ballFunction {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    (b : positiveBall μ) : L2R μ := (InnerProductSpace.toDual ℝ (L2R μ)).symm b.val.toStrongDual

theorem ballFunction_norm {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    (b : positiveBall μ) : ‖ballFunction b‖ ≤ 1 := by
  rw [ballFunction, LinearIsometryEquiv.norm_map]
  simpa only [mem_preimage,mem_closedBall,dist_zero_right] using b.property.1

theorem ballFunction_eval {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    (b : positiveBall μ) (g : L2R μ) : inner ℝ (ballFunction b) g = b.val g :=
  InnerProductSpace.toDual_symm_apply

theorem ballFunction_nonneg {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    (b : positiveBall μ) : ∀ᵐ x ∂μ, 0 ≤ ballFunction b x := by
  apply ae_nonneg_of_forall_setIntegral_nonneg ((Lp.memLp (ballFunction b)).integrable (by norm_num))
  intro s hs _
  rw [← L2.inner_indicatorConstLp_one hs (measure_ne_top μ s),real_inner_comm,ballFunction_eval]
  exact (b.property.2 s hs).1

theorem ballFunction_inner_continuous {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (g : L2R μ) : Continuous (fun b : positiveBall μ => inner ℝ (ballFunction b) g) := by
  simp_rw [ballFunction_eval]
  exact (WeakDual.eval_continuous g).comp (continuous_subtype_val : Continuous ((↑) : positiveBall μ → WeakDual ℝ (L2R μ)))

theorem ballFunction_mean_continuous {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ] :
    Continuous (fun b : positiveBall μ => ∫ x, ballFunction b x ∂μ) := by
  have h := ballFunction_inner_continuous μ (indicatorConstLp 2 MeasurableSet.univ (measure_ne_top μ univ) (1:ℝ))
  apply h.congr
  intro b
  rw [real_inner_comm,L2.inner_indicatorConstLp_one,setIntegral_univ]

end DaviesPeriodic
end

section

open Filter Set Metric MeasureTheory
open scoped Topology ENNReal
namespace DaviesPeriodic

noncomputable def densityCore {d : ℕ} (S : Set (Fin d → UnitAddCircle)) :=
  {x | Tendsto (fun r : ℝ => volume.real (S ∩ closedBall x r) / volume.real (closedBall x r))
    (𝓝[>] 0) (𝓝 1)}

theorem ae_densityCore {d : ℕ} (S : Set (Fin d → UnitAddCircle)) :
    ∀ᵐ x ∂volume.restrict S, x ∈ densityCore S := by
  filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_measure_inter_div volume S 1] with x hx
  have h := hx (fun _ : ℝ => x) id tendsto_id (by
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact mem_closedBall_self (by simpa using (show 0 ≤ r from le_of_lt hr)))
  have hr := (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp h
  simpa [densityCore,Measure.real,Function.comp_def,ENNReal.toReal_div] using hr

theorem no_core_neighbor {d : ℕ} (S : Set (Fin d → UnitAddCircle)) (hS : MeasurableSet S)
    (v : Fin d → UnitAddCircle) (hnull : volume (S ∩ (fun z => z+v) ⁻¹' S)=0)
    (x : Fin d → UnitAddCircle) (hx : x ∈ densityCore S) : x+v ∉ densityCore S := by
  intro hy
  let P := (fun z => z+v) ⁻¹' S
  have hP : MeasurableSet P := hS.preimage (measurable_id.add_const _)
  have hball (r : ℝ) : (fun z => z+v) ⁻¹' closedBall (x+v) r = closedBall x r := by
    ext z
    simp only [mem_preimage,mem_closedBall,dist_add_right]
  have htrans (r : ℝ) : volume.real (S ∩ closedBall (x+v) r) = volume.real (P ∩ closedBall x r) := by
    unfold Measure.real
    rw [← measure_preimage_add_right volume v (S ∩ closedBall (x+v) r),preimage_inter,hball]
  have hvol (r : ℝ) : volume.real (closedBall (x+v) r) = volume.real (closedBall x r) := by
    unfold Measure.real
    rw [← measure_preimage_add_right volume v (closedBall (x+v) r),hball]
  have hy' : Tendsto (fun r : ℝ => volume.real (P ∩ closedBall x r) / volume.real (closedBall x r))
      (𝓝[>] 0) (𝓝 1) := by
    change Tendsto (fun r : ℝ => volume.real (S ∩ closedBall (x+v) r) / volume.real (closedBall (x+v) r)) _ _ at hy
    simpa only [htrans,hvol] using hy
  change Tendsto (fun r : ℝ => volume.real (S ∩ closedBall x r) / volume.real (closedBall x r)) _ _ at hx
  have hh := hx.add hy'
  have hle : (1:ℝ)+1 ≤ 1 := by
    apply le_of_tendsto_of_tendsto' hh tendsto_const_nhds
    intro r
    change volume.real (S ∩ closedBall x r)/volume.real (closedBall x r)+
      volume.real (P ∩ closedBall x r)/volume.real (closedBall x r) ≤ 1
    rw [← add_div]
    apply div_le_one_of_le₀ _ measureReal_nonneg
    have hd : AEDisjoint volume (S ∩ closedBall x r) (P ∩ closedBall x r) :=
      by
        change volume ((S ∩ closedBall x r) ∩ (P ∩ closedBall x r))=0
        apply measure_mono_null (t:=S ∩ P) _ hnull
        exact fun z hz => ⟨hz.1.1,hz.2.1⟩
    rw [← measureReal_union₀ ((hP.inter isClosed_closedBall.measurableSet).nullMeasurableSet) hd]
    exact measureReal_mono (union_subset inter_subset_right inter_subset_right)
  linarith

theorem compact_independent_of_null_overlaps {d : ℕ} (S : Set (Fin d → UnitAddCircle))
    (hS : MeasurableSet S) (V : Set (Fin d → UnitAddCircle))
    (hnull : ∀ v ∈ V, volume (S ∩ (fun z => z+v) ⁻¹' S)=0)
    (r : ℝ≥0∞) (hr : r < volume S) :
    ∃ K ⊆ S, IsCompact K ∧ r < volume K ∧ ∀ x ∈ K, ∀ v ∈ V, x+v ∉ K := by
  have hbad : volume (S \ densityCore S)=0 := by
    have h := (ae_restrict_iff' hS).mp (ae_densityCore S)
    rw [ae_iff] at h
    convert h using 2
    ext x
    simp [Classical.not_imp]
  obtain ⟨B,hB,hBm,hB0⟩ := exists_measurable_superset_of_null hbad
  obtain ⟨K,hK,hKc,hKr⟩ := (hS.diff hBm).exists_lt_isCompact_of_ne_top
    (measure_ne_top _ _) (by rwa [measure_sdiff_null hB0] : r < volume (S\B))
  have hgood (x) (hx : x ∈ K) : x ∈ densityCore S := by
    by_contra h
    exact (hK hx).2 (hB ⟨(hK hx).1,h⟩)
  refine ⟨K,fun x hx => (hK hx).1,hKc,hKr,?_⟩
  exact fun x hx v hv h => no_core_neighbor S hS v (hnull v hv) x (hgood x hx) (hgood _ h)

end DaviesPeriodic
end

end

section
section
open MeasureTheory Finset UnitAddTorus Complex
open scoped Topology Real ComplexConjugate
namespace DaviesSpectral

theorem lp_real_autocorrelation {ι : Type*} [Fintype ι] (g : UnitAddTorus ι → ℝ) (hg : MemLp g 2 volume)
    (L : ℝ) (x : ι → ℝ) :
    HasSum (fun n => ‖mFourierCoeff (fun t => (g t:ℂ)) n‖^2 *
      Real.cos (∑ i, (2*π*(n i:ℝ)/L)*x i))
      (∫ t, g t * g (t + fun i => ((x i / L:ℝ):UnitAddCircle))) := by
  let G (t : UnitAddTorus ι) : ℂ := (g t:ℂ)
  have gI : MemLp G 2 volume := Complex.ofRealCLM.comp_memLp' hg
  let u : UnitAddTorus ι := fun i => ((x i/L:ℝ):UnitAddCircle)
  have h := RCLike.hasSum_re ℂ (lp_complex_autocorrelation G gI u)
  have hm : (∫ t, conj (G t)*G (t+u)) = (↑(∫ t, g t*g (t+u)) : ℂ) := by
    rw [← integral_complex_ofReal]
    apply integral_congr_ae
    exact ae_of_all _ (fun t => by simp [G])
  change HasSum (fun n => ((↑(‖mFourierCoeff G n‖^2:ℝ):ℂ)*mFourier n u).re)
      (∫ t, conj (G t)*G (t+u)).re at h
  rw [hm,Complex.ofReal_re] at h
  apply h.congr_fun
  intro n
  change ‖mFourierCoeff G n‖^2 * _ = _
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  rw [show mFourier n u = _ from torus_character_lift n (fun i => x i/L),Complex.exp_ofReal_mul_I_re]
  congr 2
  apply Finset.sum_congr rfl
  intro i _
  ring

end DaviesSpectral
end

section
open Filter Finset Set Metric
open scoped Topology
namespace DaviesMixture

theorem diagonal_continuous {X J : Type*} [TopologicalSpace X] (a : J → X → ℝ)
    (ac : ∀ j, Continuous (a j)) (ap : ∀ j x, 0≤a j x)
    (asum : ∀ x, Summable (fun j => a j x)) (unit : ∀ x, (∑' j, a j x) ≤ 1)
    (b : J → ℝ) (bb : ∀ j, |b j|≤1)
    (decay : ∀ ε : ℝ, 0 < ε → ∃ s : Finset J, ∀ j ∉ s, |b j| < ε) :
    Continuous (fun x => ∑' j, a j x*b j) := by
  classical
  have summ (x : X) : Summable (fun j => ‖a j x*b j‖) := by
    apply (asum x).of_nonneg_of_le (fun _ => norm_nonneg _)
    intro j
    simp only [Real.norm_eq_abs,abs_mul,abs_of_nonneg (ap j x)]
    exact mul_le_of_le_one_right (ap j x) (bb j)
  apply continuous_of_uniform_approx_of_continuous
  intro u hu
  obtain ⟨ε,hε,small⟩ := Metric.mem_uniformity_dist.mp hu
  obtain ⟨s,hs⟩ := decay (ε/2) (by positivity)
  refine ⟨fun x => ∑ j ∈ s,a j x*b j,continuous_finsetSum s (fun j _ => (ac j).mul_const _),fun x => small ?_⟩
  change dist (∑' j,a j x*b j) (∑ j ∈ s,a j x*b j)<ε
  rw [dist_eq_norm, ← (summ x).of_norm.sum_add_tsum_subtype_compl s, add_sub_cancel_left]
  have h1 := norm_tsum_le_tsum_norm ((summ x).subtype (↑s : Set J)ᶜ)
  have h2 : (∑' p : {j : J // j ∉ s}, ‖a p.val x*b p.val‖) ≤
      ∑' p : {j : J // j ∉ s},a p.val x*(ε/2) := by
    apply ((summ x).subtype _).tsum_le_tsum _ (((asum x).subtype _).mul_right _)
    intro j
    simp only [Real.norm_eq_abs,abs_mul,abs_of_nonneg (ap _ x)]
    exact mul_le_mul_of_nonneg_left (hs _ j.property).le (ap _ x)
  have h3 := (asum x).tsum_subtype_le (fun j => a j x) (↑s : Set J)ᶜ (fun j => ap j x)
  rw [tsum_mul_right] at h2
  have h4 := mul_le_mul_of_nonneg_right (h3.trans (unit x)) (show 0≤ε/2 by positivity)
  exact (h1.trans (h2.trans h4)).trans_lt (by linarith)

end DaviesMixture
end

section
open Filter Set Finset WithLp
open scoped Topology
namespace DaviesMixture

theorem radial_multiplier_decay {d : ℕ} (Ω : ℝ → ℝ) (lim : Tendsto Ω atTop (𝓝 0))
    (L : ℝ) (hL : 0<L) (ε : ℝ) (hε : 0<ε) :
    ∃ s : Finset (Fin d → ℤ), ∀ n ∉ s, |Ω (‖(toLp 2 (fun i => (n i:ℝ)) : EuclideanSpace ℝ (Fin d))‖/L)| < ε := by
  classical
  obtain ⟨R,hR⟩ := eventually_atTop.mp ((Metric.tendsto_nhds.mp lim) ε hε)
  obtain ⟨D,hD⟩ := exists_nat_gt (L*R)
  refine ⟨Fintype.piFinset (fun _ => Finset.Icc (-(D:ℤ)) D),?_⟩
  intro n hn
  have hi : ∃ i, n i < -(D:ℤ) ∨ (D:ℤ) < n i := by
    by_contra! h
    exact hn (Fintype.mem_piFinset.mpr (fun i => Finset.mem_Icc.mpr (h i)))
  obtain ⟨i,hi⟩ := hi
  let v : EuclideanSpace ℝ (Fin d) := toLp 2 (fun i => (n i:ℝ))
  have hl : |(n i:ℝ)| ≤ ‖v‖ := by simpa [v,Real.norm_eq_abs] using PiLp.norm_apply_le v i
  have hr : R ≤ ‖v‖/L := by
    apply (le_div_iff₀ hL).mpr
    rcases hi with hi|hi
    · have h : (n i:ℝ) < -(D:ℝ) := by exact_mod_cast hi
      linarith [neg_le_abs (n i:ℝ)]
    · have h : (D:ℝ) < (n i:ℝ) := by exact_mod_cast hi
      linarith [le_abs_self (n i:ℝ)]
  simpa [Real.dist_eq] using hR _ hr

end DaviesMixture
end

section
open MeasureTheory UnitAddTorus Finset
open scoped Topology Real InnerProductSpace
namespace DaviesMixture

theorem fourier_mass {ι : Type*} [Fintype ι] (f : Lp ℝ 2 (volume : Measure (UnitAddTorus ι))) :
    HasSum (fun n => ‖mFourierCoeff (fun t => (f t:ℂ)) n‖^2) (‖f‖^2) := by
  have h := DaviesSpectral.lp_real_autocorrelation f (Lp.memLp f) 1 0
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simpa [show (fun _ : ι => (0:UnitAddCircle)) = 0 from rfl,Real.inner_apply,pow_two] using h

theorem weak_fourier_coordinates {ι X : Type*} [Fintype ι] [TopologicalSpace X]
    (f : X → Lp ℝ 2 (volume : Measure (UnitAddTorus ι)))
    (weak : ∀ h, Continuous (fun x => inner ℝ (f x) h)) (n : ι → ℤ) :
    Continuous (fun x => ‖mFourierCoeff (fun t => (f x t:ℂ)) n‖^2) := by
  let c := mFourier (-n)
  let R : C(UnitAddTorus ι,ℝ) := ⟨fun t => (c t).re, Complex.continuous_re.comp c.continuous⟩
  let I : C(UnitAddTorus ι,ℝ) := ⟨fun t => (c t).im, Complex.continuous_im.comp c.continuous⟩
  let h := R.toLp 2 volume ℝ
  let k := I.toLp 2 volume ℝ
  have eq (x : X) : mFourierCoeff (fun t => (f x t:ℂ)) n =
      ⟨inner ℝ (f x) h,inner ℝ (f x) k⟩ := by
    have gI : Integrable (fun t => c t*(f x t:ℂ)) := by
      apply ((Complex.ofRealCLM.comp_memLp' (Lp.memLp (f x))).integrable (by norm_num)).bdd_mul
        c.continuous.aestronglyMeasurable (c:=1)
      exact ae_of_all _ (fun t => by simp [c,mFourier,Circle.norm_coe])
    change (∫ t, c t*(f x t:ℂ) ∂Measure.pi (fun _ : ι => (AddCircle.haarAddCircle : Measure UnitAddCircle))) = _
    rw [← DaviesSpectral.torus_volume]
    simp only [L2.inner_def,Real.inner_apply]
    apply Complex.ext
    · change RCLike.re (∫ t,c t * (f x t:ℂ)) = _
      rw [← integral_re gI]
      apply integral_congr_ae
      filter_upwards [R.coeFn_toLp (p:=2) (𝕜:=ℝ) volume] with t ht
      change (c t * (f x t:ℂ)).re = f x t * h t
      rw [show h t = (c t).re from ht]
      simp [mul_comm]
    · change RCLike.im (∫ t,c t * (f x t:ℂ)) = _
      rw [← integral_im gI]
      apply integral_congr_ae
      filter_upwards [I.coeFn_toLp (p:=2) (𝕜:=ℝ) volume] with t ht
      change (c t * (f x t:ℂ)).im = f x t * k t
      rw [show k t = (c t).im from ht]
      simp [mul_comm]
  simp_rw [eq]
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  exact ((weak h).mul (weak h)).add ((weak k).mul (weak k))

end DaviesMixture
end

section
open MeasureTheory Filter Set Submodule
open scoped Topology
namespace DaviesMixture

theorem zero_all_directions {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    (hs : ∀ᵐ x ∂μ, ‖x‖=1)
    (rot : ∀ e : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d), MeasurePreserving e μ μ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (hc : Continuous f) (hi : Integrable f μ)
    (nn : ∀ᵐ x ∂μ, 0≤f x) (h0 : (∫ x,f x ∂μ)=0) (y : EuclideanSpace ℝ (Fin d)) (hy : ‖y‖=1) :
    f y=0 := by
  obtain ⟨x,hx,hσ⟩ := (hs.and (show ∀ᵐ x ∂μ, x ∈ μ.support from Measure.support_mem_ae)).exists
  let e := (ℝ ∙ (x-y))ᗮ.reflection
  have he : e x=y := Submodule.reflection_sub (hx.trans hy.symm)
  have ae0 : ∀ᵐ t ∂μ,f t=0 := (integral_eq_zero_iff_of_nonneg_ae nn hi).mp h0
  have ae' : ∀ᵐ t ∂μ, f (e t)=0 := (rot e).quasiMeasurePreserving.tendsto_ae ae0
  have support : μ.support ⊆ {z | f (e z)=0} :=
    Measure.support_subset_of_isClosed (isClosed_eq (hc.comp e.continuous) continuous_const) ae'
  exact he ▸ support hσ

end DaviesMixture
end

section
open MeasureTheory Filter Finset UnitAddTorus WithLp
open scoped Topology Real InnerProductSpace
namespace DaviesMixture

theorem correlation_continuous {d : ℕ} (L : ℝ)
    (g : Lp ℝ 2 (volume : Measure (UnitAddTorus (Fin d)))) :
    Continuous (fun x : EuclideanSpace ℝ (Fin d) => ∫ t,g t*g (t+fun i => ((x i/L:ℝ):UnitAddCircle))) := by
  let a (n : Fin d → ℤ) := ‖mFourierCoeff (fun t => (g t:ℂ)) n‖^2
  let f (n : Fin d → ℤ) (x : EuclideanSpace ℝ (Fin d)) := a n*Real.cos (∑ i,(2*π*(n i:ℝ)/L)*x i)
  have eq (x : EuclideanSpace ℝ (Fin d)) := (DaviesSpectral.lp_real_autocorrelation g (Lp.memLp g) L x.ofLp).tsum_eq
  simp_rw [← eq]
  apply continuous_tsum (u:=a)
  · intro n; fun_prop
  · exact (fourier_mass g).summable
  · intro n x
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (sq_nonneg _)]
    exact mul_le_of_le_one_right (sq_nonneg _) (Real.abs_cos_le_one _)

theorem spherical_quadratic_spectrum {d : ℕ} (hd : 3≤d) (L : ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    (hS : ∀ᵐ x ∂μ, ‖x‖=1) (rot : ∀ e : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d),MeasurePreserving e μ μ)
    (g : Lp ℝ 2 (volume : Measure (UnitAddTorus (Fin d)))) :
    (∫ x, ∫ t,g t*g (t+fun i => ((x i/L:ℝ):UnitAddCircle)) ∂volume ∂μ) =
      ∑' n : Fin d → ℤ, ‖mFourierCoeff (fun t => (g t:ℂ)) n‖^2 *
        DaviesCert.omegaD d (‖(toLp 2 (fun i => (n i:ℝ)) : EuclideanSpace ℝ (Fin d))‖/L) := by
  let j : Fin d := ⟨0,by omega⟩
  let a (n : Fin d → ℤ) := ‖mFourierCoeff (fun t => (g t:ℂ)) n‖^2
  let f (n : Fin d → ℤ) (x : EuclideanSpace ℝ (Fin d)) := a n*Real.cos (∑ i,(2*π*(n i:ℝ)/L)*x i)
  have pos (n) : 0≤a n := sq_nonneg _
  have bound n x : ‖f n x‖ ≤ a n := by
    simp only [f,Real.norm_eq_abs,abs_mul,abs_of_nonneg (pos n)]
    exact mul_le_of_le_one_right (pos n) (Real.abs_cos_le_one _)
  have intf (n) : Integrable (f n) μ :=
    (integrable_const (a n)).mono' (by unfold f; fun_prop) (ae_of_all _ (bound n))
  have intsum : Summable (fun n => ∫ x, ‖f n x‖ ∂μ) := by
    apply (fourier_mass g).summable.of_nonneg_of_le (fun n => integral_nonneg (fun _ => norm_nonneg _))
    intro n
    simpa [a] using integral_mono (intf n).norm (integrable_const (a n)) (bound n)
  have eval (n) : (∫ x, f n x ∂μ) = a n * DaviesCert.omegaD d
      (‖(toLp 2 (fun i => (n i:ℝ)) : EuclideanSpace ℝ (Fin d))‖/L) := by
    let v : EuclideanSpace ℝ (Fin d) := toLp 2 fun i => (n i:ℝ)
    have e := DaviesSphereMoment.sphere_cosine_projection j hd μ hS rot (2*π/L) v
    have dot (x : EuclideanSpace ℝ (Fin d)) : (2*π/L)*inner ℝ v x = ∑ i,(2*π*(n i:ℝ)/L)*x i := by
      simp only [PiLp.inner_apply,v,Real.inner_apply,Finset.mul_sum]
      apply sum_congr rfl; intro i _; ring
    simp_rw [dot] at e
    rw [show (∫ x, f n x ∂μ) = a n * ∫ x,Real.cos (∑ i,(2*π*(n i:ℝ)/L)*x i) ∂μ from integral_const_mul _ _, e]
    unfold DaviesCert.omegaD
    rw [show 2*π/L*‖v‖ = 2*π*(‖v‖/L) by ring]
  have hh := (hasSum_integral_of_summable_integral_norm intf intsum).tsum_eq
  simp_rw [eval] at hh
  rw [hh]
  apply integral_congr_ae
  exact ae_of_all _ fun x => (DaviesSpectral.lp_real_autocorrelation g (Lp.memLp g) L x.ofLp).tsum_eq.symm

theorem spherical_quadratic_weak_continuous {d : ℕ} (hd : 3≤d) (L : ℝ) (hL : 0<L)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    (hS : ∀ᵐ x ∂μ, ‖x‖=1) (rot : ∀ e : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d),MeasurePreserving e μ μ)
    {X : Type*} [TopologicalSpace X] (g : X → Lp ℝ 2 (volume : Measure (UnitAddTorus (Fin d))))
    (weak : ∀ h, Continuous (fun x => inner ℝ (g x) h)) (un : ∀ x, ‖g x‖≤1) :
    Continuous (fun z => ∫ x, ∫ t,g z t*g z (t+fun i => ((x i/L:ℝ):UnitAddCircle)) ∂volume ∂μ) := by
  obtain ⟨_,hb,lim⟩ := DaviesCert.omega_analytic_data hd
  simp_rw [spherical_quadratic_spectrum hd L μ hS rot]
  apply diagonal_continuous (ac:=weak_fourier_coordinates g weak) (ap:=fun _ _ => sq_nonneg _)
    (asum:=fun z => (fourier_mass (g z)).summable)
  · intro z
    rw [(fourier_mass (g z)).tsum_eq]
    nlinarith only [sq_nonneg (1-‖g z‖),mul_nonneg (sub_nonneg.mpr (un z)) (by positivity : 0≤1+‖g z‖)]
  · exact fun n => hb _
  · exact radial_multiplier_decay _ lim L hL

end DaviesMixture
end

section
open MeasureTheory UnitAddTorus WithLp
open scoped Topology
namespace DaviesMixture

theorem spherical_quadratic_detect {d : ℕ} (L : ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    (hS : ∀ᵐ x ∂μ, ‖x‖=1) (rot : ∀ e : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d),MeasurePreserving e μ μ)
    (g : Lp ℝ 2 (volume : Measure (UnitAddTorus (Fin d)))) (nn : ∀ᵐ t,0≤g t) :
    let c := fun x : EuclideanSpace ℝ (Fin d) => ∫ t,g t*g (t+fun i => ((x i/L:ℝ):UnitAddCircle))
    0 ≤ (∫ x,c x ∂μ) ∧ ((∫ x,c x ∂μ)=0 → ∀ x,‖x‖=1 → c x=0) := by
  dsimp only
  let c (x : EuclideanSpace ℝ (Fin d)) := ∫ t,g t*g (t+fun i => ((x i/L:ℝ):UnitAddCircle))
  have pos (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ c x := by
    apply integral_nonneg_of_ae
    let v : UnitAddTorus (Fin d) := fun i => ((x i/L:ℝ):UnitAddCircle)
    have trans : ∀ᵐ t,0≤g (t+v) := (measurePreserving_add_right volume v).quasiMeasurePreserving.tendsto_ae nn
    filter_upwards [nn,trans] with t ht hx
    exact mul_nonneg ht hx
  have cont : Continuous c := correlation_continuous L g
  have supp : ∀ᵐ x ∂μ,x ∈ Metric.sphere (0:EuclideanSpace ℝ (Fin d)) 1 := by
    simpa only [Metric.mem_sphere,dist_zero_right] using hS
  have hi : IntegrableOn c (Metric.sphere 0 1) μ := cont.continuousOn.integrableOn_compact (isCompact_sphere ..)
  rw [IntegrableOn,Measure.restrict_eq_self_of_ae_mem supp] at hi
  exact ⟨integral_nonneg pos, zero_all_directions μ hS rot c cont hi (ae_of_all _ pos)⟩

end DaviesMixture
end
end

end

end

-- DaviesPeriodicCompact
section

open Set MeasureTheory WithLp
open scoped ENNReal InnerProductSpace

namespace DaviesH2
open DaviesCert DaviesPeriodic

noncomputable def torusIndicatorCorrelation {d : ℕ} (L : ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) (A : Set (Torus d)) : ℝ :=
  let f : Torus d → ℝ := A.indicator (fun _ => 1)
  ∫ v, ∫ t, f t * f (t + torusShift L v.ofLp) ∂volume ∂μ

private theorem indicator_correlation {d : ℕ} (L : ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) {A : Set (Torus d)} {f : Lp ℝ 2 volume}
    (hf : ∀ᵐ t ∂volume, f t = A.indicator (fun _ => 1) t) :
    (∫ v, ∫ t, f t * f (t + torusShift L v.ofLp) ∂volume ∂μ) =
      torusIndicatorCorrelation L μ A := by
  apply integral_congr_ae
  refine ae_of_all _ fun v => integral_congr_ae ?_
  let w := torusShift L v.ofLp
  have hw := (measurePreserving_add_right volume w).quasiMeasurePreserving.ae_eq_comp hf
  filter_upwards [hf, hw] with t ht hu
  exact congrArg₂ (· * ·) ht hu

private theorem compact_support_of_correlation {d : ℕ} (f : Lp ℝ 2 (volume : Measure (Torus d)))
    (hpos : ∀ᵐ x, 0 ≤ f x) (V : Set (Torus d))
    (hzero : ∀ v ∈ V, (∫ x, f x * f (x + v)) = 0) (r : ℝ) (hr : 0 ≤ r)
    (hmass : r < volume.real (Function.support f)) :
    ∃ K : Set (Torus d), IsCompact K ∧ r < volume.real K ∧
      ∀ x ∈ K, ∀ v ∈ V, x + v ∉ K := by
  let S := Function.support f
  have hS := (Lp.stronglyMeasurable f).measurableSet_support
  have hn (v) (hv : v ∈ V) : volume (S ∩ (fun z => z + v) ⁻¹' S) = 0 := by
    have hp := measurePreserving_add_right (volume : Measure (Torus d)) v
    have him := (Lp.memLp f).integrable_mul ((Lp.memLp f).comp_measurePreserving hp)
    have hnn : ∀ᵐ x, 0 ≤ f x * f (x + v) := by
      filter_upwards [hpos, hp.quasiMeasurePreserving.ae hpos] with x h1 h2 using mul_nonneg h1 h2
    have hz := (integral_eq_zero_iff_of_nonneg_ae hnn him).mp (hzero v hv)
    have hz' : ∀ᵐ x, x ∉ (S ∩ (fun z => z + v) ⁻¹' S) := by
      filter_upwards [hz] with x hx
      rintro ⟨ha, hb⟩
      exact (mul_ne_zero ha hb) hx
    simpa only [ae_iff, not_not, ofPred_mem_eq] using hz'
  obtain ⟨K, _, hK, hKr, havoid⟩ := compact_independent_of_null_overlaps S hS V hn _
    ((ENNReal.ofReal_lt_iff_lt_toReal hr (measure_ne_top _ _)).2 hmass)
  exact ⟨K, hK, (ENNReal.ofReal_lt_iff_lt_toReal hr (measure_ne_top _ _)).1 hKr, havoid⟩

theorem torus_indicator_density_bound {d : ℕ} (hd : 3 ≤ d) (L : ℝ) (hL : 0 < L)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    (hs : ∀ᵐ v ∂μ, ‖v‖ = 1)
    (rot : ∀ e : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d),
      MeasurePreserving e μ μ)
    (B : ℝ) (P : Polynomial ℝ) (hB : 0 < B) (hP : P.eval 0 = 1)
    (hpoly : ∀ s : ℝ, 0 ≤ s → -B ≤ P.eval (s ^ 2) * omegaD d (s / (2 * Real.pi)))
    (m : ℝ) (approx : ∀ η : ℝ, 0 < η → ∃ A : Set (Torus d),
      MeasurableSet A ∧ m - η ≤ volume.real A ∧ torusIndicatorCorrelation L μ A ≤ η) :
    m ≤ B / (1 + B) := by
  by_contra! hgt
  let ν := (volume : Measure (Torus d))
  let : IsProbabilityMeasure ν := by dsimp [ν]; rw [DaviesSpectral.torus_volume]; infer_instance
  let : CompactSpace (positiveBall ν) := isCompact_iff_compactSpace.mp (positiveBall_compact ν)
  let H (b : positiveBall ν) : ℝ := ∫ t, ballFunction b t ∂ν
  let J (b : positiveBall ν) : ℝ := ∫ v, ∫ t, ballFunction b t *
    ballFunction b (t + torusShift L v.ofLp) ∂ν ∂μ
  have hJ : Continuous J := DaviesMixture.spherical_quadratic_weak_continuous hd L hL μ hs rot
    ballFunction (ballFunction_inner_continuous ν) ballFunction_norm
  have hbound (η : ℝ) (hη : 0 < η) : ∃ b, m - η ≤ H b ∧ J b ≤ η := by
    obtain ⟨A, hA, hD, hC⟩ := approx η hη
    let f := indicatorConstLp 2 hA (measure_ne_top ν A) (1 : ℝ)
    have hfval := indicatorConstLp_coeFn (p := 2) (hs := hA) (hμs := measure_ne_top ν A)
      (c := (1 : ℝ))
    have hf : ‖f‖ ≤ 1 := by
      rw [norm_indicatorConstLp (by norm_num) (by norm_num), norm_one, one_mul]
      norm_num only [ENNReal.toReal_ofNat]
      rw [← Real.sqrt_eq_rpow, Real.sqrt_le_one]
      exact (measureReal_mono (μ := ν) (subset_univ A)).trans_eq
        (by rw [Measure.real, measure_univ, ENNReal.toReal_one])
    let u := InnerProductSpace.toDual ℝ (L2R ν) f
    let b : positiveBall ν := by
      refine ⟨u.toWeakDual, ?_, ?_⟩
      · change dist u 0 ≤ 1
        simpa only [u, dist_zero_right, LinearIsometryEquiv.norm_map] using hf
      · intro s hs
        change inner ℝ f (indicatorConstLp 2 hs (measure_ne_top ν s) (1 : ℝ)) ∈ Icc 0 (ν.real s)
        rw [L2.inner_indicatorConstLp_indicatorConstLp (𝕜 := ℝ)]
        simpa using (show ν.real (A ∩ s) ∈ Icc 0 (ν.real s) from
          ⟨measureReal_nonneg, measureReal_mono inter_subset_right⟩)
    have hb : ballFunction b = f := (InnerProductSpace.toDual ℝ (L2R ν)).symm_apply_apply f
    refine ⟨b, ?_, ?_⟩
    · simpa [H, hb, f, integral_indicatorConstLp] using hD
    · change (∫ v, ∫ t, ballFunction b t * ballFunction b (t + torusShift L v.ofLp)
          ∂volume ∂μ) ≤ η
      rwa [hb, indicator_correlation L μ hfval]
  let E (b : positiveBall ν) := max (m - H b) (J b)
  obtain ⟨b₁, _, _⟩ := hbound 1 zero_lt_one
  obtain ⟨b₀, _, hmin⟩ := isCompact_univ.exists_isMinOn (f := E) ⟨b₁, mem_univ _⟩
    ((continuous_const.sub (ballFunction_mean_continuous ν)).max hJ).continuousOn
  have hE : E b₀ ≤ 0 := by
    by_contra! he
    obtain ⟨b, hD, hC⟩ := hbound (E b₀ / 2) (half_pos he)
    have hle : E b ≤ E b₀ / 2 := max_le (by linarith) hC
    have hmin' : E b₀ ≤ E b := hmin (mem_univ _)
    linarith
  have hm : m ≤ H b₀ := by linarith [le_max_left (m - H b₀) (J b₀)]
  let f := ballFunction b₀
  have hf := ballFunction_nonneg b₀
  obtain ⟨hQ, hzero⟩ := DaviesMixture.spherical_quadratic_detect L μ hs rot f hf
  have hJ₀ : J b₀ = 0 := le_antisymm ((le_max_right _ _).trans hE) hQ
  have hS := (Lp.stronglyMeasurable f).measurableSet_support
  have hmass := (b₀.property.2 (Function.support f) hS).2
  change b₀.val _ ≤ _ at hmass
  rw [← ballFunction_eval, real_inner_comm, L2.inner_indicatorConstLp_one,
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => Function.notMem_support.mp hx)]
    at hmass
  let V : Set (Torus d) :=
    {w | ∃ v : EuclideanSpace ℝ (Fin d), ‖v‖ = 1 ∧ w = torusShift L v.ofLp}
  obtain ⟨K, hK, hKr, havoid⟩ := compact_support_of_correlation f hf V
    (fun _ ⟨v, hv, hw⟩ => hw.symm ▸ hzero hJ₀ v hv) _ (by positivity)
    (hgt.trans_le (hm.trans hmass))
  exact (periodic_compact_bound hd L B P hB hP hpoly K hK (by
    intro k hk l hl x hx he
    apply havoid k hk (torusShift L x) _ (he.symm ▸ hl)
    refine ⟨toLp 2 x, ?_, rfl⟩
    have h := EuclideanSpace.real_norm_sq_eq (toLp 2 x)
    nlinarith only [h, hx, norm_nonneg (toLp 2 x : EuclideanSpace ℝ (Fin d))])).not_gt hKr

end DaviesH2

end

-- DaviesEightBlockBridge
section



open Filter

namespace DaviesH2

theorem colorable_of_dim_le {d n k : ℕ} (hdn : d ≤ n)
    (hc : (Erdos704.unitDistanceGraph n).Colorable k) :
    (Erdos704.unitDistanceGraph d).Colorable k := by
  classical
  let f : Fin d ↪ Fin n := ⟨Fin.castLE hdn, Fin.castLE_injective hdn⟩
  let ext : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) :=
    fun x => WithLp.toLp 2 (fun i : Fin n => if hi : i.val < d then x ⟨i.val, hi⟩ else 0)
  have hmap (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) : ext x (f i) = x i := by
    change (if hi : i.val < d then x ⟨i.val, hi⟩ else 0) = x i
    rw [dif_pos i.isLt]
  have hzero (x : EuclideanSpace ℝ (Fin d)) (i : Fin n)
      (hi : i ∉ Finset.univ.map f) : ext x i = 0 := by
    have hn : ¬ i.val < d := by
      intro hd
      apply hi
      exact Finset.mem_map.mpr ⟨⟨i.val, hd⟩, Finset.mem_univ _, rfl⟩
    change (if hj : i.val < d then x ⟨i.val, hj⟩ else 0) = 0
    rw [dif_neg hn]
  have hdist (x y : EuclideanSpace ℝ (Fin d)) : dist (ext x) (ext y) = dist x y := by
    rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq]
    congr 1
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map f))
      (fun i _ hi => by rw [hzero _ i hi, hzero _ i hi]; simp)]
    rw [Finset.sum_map]
    simp only [hmap]
  exact hc.of_hom ⟨ext, fun h => (hdist _ _).trans h⟩

theorem discrete_bound_of_eight_blocks
    (h : ∀ c ∈ Set.Ioo (1 : ℝ) 2, ∀ᶠ j : ℕ in atTop,
      ∀ k : ℕ, (Erdos704.unitDistanceGraph (8*j)).Colorable k → c^(8*j) ≤ (k : ℝ)) :
    OMA.R_Erdos704_erdos_704_variants_davies_lower_R2.H2 := by
  intro m
  let a : ℝ := (2*(m : ℝ)+1)/((m : ℝ)+1)
  let b : ℝ := (a+2)/2
  have hden : 0 < (m : ℝ)+1 := by positivity
  have ha : 1 ≤ a := by
    dsimp [a]
    rw [le_div_iff₀ hden]
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have ha2 : a < 2 := by
    dsimp [a]
    rw [div_lt_iff₀ hden]
    linarith
  have hab : a < b := by dsimp [b]; linarith
  have hb : b ∈ Set.Ioo (1 : ℝ) 2 := ⟨ha.trans_lt hab, by dsimp [b]; linarith⟩
  have hq : 1 < b/a := (lt_div_iff₀ (zero_lt_one.trans_le ha)).2 (by simpa using hab)
  have hdiv : Tendsto (fun n : ℕ => n/8) atTop atTop := by
    refine tendsto_atTop.2 fun M => ?_
    filter_upwards [eventually_ge_atTop (8*M)] with n hn
    omega
  have hround : Tendsto (fun n : ℕ => 8*(n/8)) atTop atTop := by
    refine tendsto_atTop.2 fun M => ?_
    filter_upwards [eventually_ge_atTop (M+7)] with n hn
    omega
  have hratio : ∀ᶠ d : ℕ in atTop, a^7 ≤ (b/a)^d :=
    (tendsto_pow_atTop_atTop_of_one_lt hq).eventually_ge_atTop _
  filter_upwards [hdiv.eventually (h b hb), hround.eventually hratio] with n hbnd hr
  intro k hk
  let d := 8*(n/8)
  have hdn : d ≤ n := by dsimp [d]; omega
  have hnd : n ≤ d+7 := by dsimp [d]; omega
  have ha₀ : 0 ≤ a := zero_le_one.trans ha
  have hbnd' : b^d ≤ (k : ℝ) := hbnd k (colorable_of_dim_le hdn hk)
  have han : a^n ≤ (k : ℝ) := calc
    a^n ≤ a^(d+7) := pow_le_pow_right₀ ha hnd
    _ = a^d * a^7 := pow_add _ _ _
    _ ≤ a^d * (b/a)^d := mul_le_mul_of_nonneg_left hr (pow_nonneg ha₀ _)
    _ = b^d := by 
      have hcancel : a*(b/a) = b := by field_simp [(zero_lt_one.trans_le ha).ne'] <;> ring
      rw [← mul_pow, hcancel]
    _ ≤ (k : ℝ) := hbnd'
  dsimp [a] at han
  rw [div_pow] at han
  exact_mod_cast (div_le_iff₀ (pow_pos hden n)).mp han

end DaviesH2

end

-- DaviesFinalBridge
section



open Filter MeasureTheory
open scoped Topology

namespace DaviesH2

/-- A transfer from finite colorings to arbitrarily small spherical
correlations in each fixed period implies the exact discrete Davies bound. -/
theorem discrete_bound_of_indicator_transfer
    (transfer : ∀ d : ℕ, 8 ≤ d → 8 ∣ d → ∀ k : ℕ, 0 < k →
      (Erdos704.unitDistanceGraph d).Colorable k → ∀ L : ℝ, 2 < L →
      ∀ η : ℝ, 0 < η → ∃ A : Set (DaviesCert.Torus d), MeasurableSet A ∧
        (1 - 2 / L) ^ d / (k : ℝ) - η ≤ volume.real A ∧
        torusIndicatorCorrelation L (centralSphereProbability d) A ≤ η) :
    OMA.R_Erdos704_erdos_704_variants_davies_lower_R2.H2 := by
  apply discrete_bound_of_eight_blocks
  intro c hc
  have hc' : c ∈ Set.Ioo (0 : ℝ) 2 := ⟨zero_lt_one.trans hc.1, hc.2⟩
  filter_upwards [DaviesEvenPolynomial.certificates_eight c hc', eventually_ge_atTop 1]
    with j hj hj₁
  intro k hk
  let d := 8 * j
  have hd : 8 ≤ d := by dsimp [d]; omega
  have hk₀ : 0 < k := by
    obtain ⟨color⟩ := hk
    exact Nat.zero_lt_of_lt (color 0).isLt
  obtain ⟨P, B, hP, hB, hcB, hpoly⟩ := hj
  let μ := centralSphereProbability d
  let : IsProbabilityMeasure μ := centralSphereProbability_isProbabilityMeasure (by omega)
  have hLBound (L : ℝ) (hL : 2 < L) : (1 - 2 / L) ^ d / (k : ℝ) ≤ B / (1 + B) :=
    torus_indicator_density_bound (by omega) L (by linarith) μ
      (centralSphereProbability_norm d) centralSphereProbability_preserving B P hB hP hpoly
      _ (transfer d hd ⟨j, rfl⟩ k hk₀ hk L hL)
  have hinv : Tendsto (fun L : ℝ => 2 / L) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using
      (tendsto_inv_atTop_zero : Tendsto (fun L : ℝ => L⁻¹) atTop (𝓝 0)).const_mul (2 : ℝ)
  have hbase : Tendsto (fun L : ℝ => 1 - 2 / L) atTop (𝓝 1) := by
    simpa only [sub_zero] using hinv.const_sub (1 : ℝ)
  have hlim : Tendsto (fun L : ℝ => (1 - 2 / L) ^ d / (k : ℝ)) atTop (𝓝 (1 / (k : ℝ))) := by
    simpa only [one_pow] using (hbase.pow d).div_const (k : ℝ)
  have hrecip : 1 / (k : ℝ) ≤ B / (1 + B) :=
    le_of_tendsto hlim ((eventually_gt_atTop (2 : ℝ)).mono hLBound)
  have hkR : 0 < (k : ℝ) := by exact_mod_cast hk₀
  have hcross := (div_le_div_iff₀ hkR (by positivity : 0 < 1 + B)).1 hrecip
  have hb : 1 / B ≤ (k : ℝ) - 1 := (div_le_iff₀ hB).2 (by linarith only [hcross])
  exact hcB.trans (by linarith only [hb])

end DaviesH2

end

-- DaviesGaussPoisson
section



namespace OMA.DaviesGauss

open Finset

noncomputable def modComplete (q : ℕ) [NeZero q] (s b : ZMod q) : ℂ :=
  ∑ x : ZMod q, ZMod.stdAddChar (s*x^2 + b*x)

end OMA.DaviesGauss

section

open Finset ComplexConjugate

namespace OMA.DaviesGauss

variable {q : ℕ} [NeZero q]

private theorem orthog (k : ZMod q) : ∑ y : ZMod q, ZMod.stdAddChar (k*y) =
    if k=0 then (q:ℂ) else 0 := by
  split_ifs with h
  · simp [h]
  · exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar q h)

private theorem conj_char (t : ZMod q) : conj (ZMod.stdAddChar t) = ZMod.stdAddChar (-t) := by
  change conj (ZMod.toCircle t : ℂ) = ((ZMod.toCircle (-t) : Circle) : ℂ)
  rw [AddChar.map_neg_eq_inv, Circle.coe_inv_eq_conj]

private theorem doubling_kernel_card : (#(univ.filter fun x : ZMod q => 2*x=0)) ≤ 2 := by
  classical
  have subset : (univ.filter fun x : ZMod q => 2*x=0) ⊆ {0, ((q/2 : ℕ):ZMod q)} := by
    intro x hx
    have eq : -x = x := neg_eq_iff_add_eq_zero.mpr (by simpa [two_mul] using (mem_filter.mp hx).2)
    rcases (ZMod.neg_eq_self_iff x).mp eq with hz | hh
    · simp [hz]
    · have val : q/2 = x.val := by omega
      simp [val]
  exact (card_le_card subset).trans (by simpa using card_insert_le (0 : ZMod q) {((q/2:ℕ):ZMod q)})

theorem modComplete_sq_le (s : (ZMod q)ˣ) (b : ZMod q) : ‖modComplete q s b‖^2 ≤ 2*q := by
  classical
  let ψ := (ZMod.stdAddChar (N := q))
  let g (x : ZMod q) := ψ ((s : ZMod q)*x^2+b*x)
  have pair (y h : ZMod q) : g (h+y)*conj (g y) = g h * ψ ((2*(s:ZMod q)*h)*y) := by
    unfold g ψ
    rw [conj_char, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
    congr 1
    ring
  have eq : (‖modComplete q s b‖:ℂ)^2 = ∑ h : ZMod q,
      if 2*h=0 then g h * (q:ℂ) else 0 := by
    rw [← Complex.mul_conj']
    change (∑ x,g x)*conj (∑ y,g y) = _
    rw [map_sum, Finset.mul_sum]
    simp only [Finset.sum_mul]
    calc
      _ = ∑ y : ZMod q, ∑ h : ZMod q, g (h+y)*conj (g y) := by
        apply Finset.sum_congr rfl
        intro y _
        exact (Equiv.sum_comp (Equiv.addRight y) (fun h => g h * conj (g y))).symm
      _ = _ := by
        rw [Finset.sum_comm]
        simp only [pair, ← Finset.mul_sum, ψ, orthog]
        apply Finset.sum_congr rfl
        intro h _
        have hk : 2*(s:ZMod q)*h=0 ↔ 2*h=0 := by
          rw [show 2*(s:ZMod q)*h=(s:ZMod q)*(2*h) by ring]
          exact s.isUnit.mul_right_eq_zero
        simp [hk]
  have hn := congrArg norm eq
  simp only [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_norm] at hn
  rw [hn, ← Finset.sum_filter]
  calc
    _ ≤ ∑ h ∈ univ.filter (fun x : ZMod q => 2*x=0), ‖g h*(q:ℂ)‖ := norm_sum_le _ _
    _ = ((univ.filter fun x : ZMod q => 2*x=0).card:ℝ)*q := by
      simp [g,ψ,ZMod.stdAddChar_apply,Circle.norm_coe]
    _ ≤ _ := by gcongr; exact_mod_cast (doubling_kernel_card (q := q))

end OMA.DaviesGauss
end

section

namespace OMA.DaviesTheta

open Finset AddCircle MeasureTheory

noncomputable def linearWeight (θ : ℝ) (k : ℤ) : ℂ :=
  Complex.exp (((2*Real.pi*((k : ℝ)*θ) : ℝ) : ℂ)*Complex.I)

end OMA.DaviesTheta
end

section


namespace OMA.DaviesTheta

noncomputable def gaussianWeight (ρ : ℝ) (n : ℤ) : ℝ := Real.exp (-ρ*(n : ℝ)^2)

theorem gaussianWeight_nonneg (ρ : ℝ) (n : ℤ) : 0 ≤ gaussianWeight ρ n :=
  (Real.exp_pos _).le

theorem summable_gaussianWeight (ρ : ℝ) (hρ : 0 < ρ) : Summable (gaussianWeight ρ) := by
  have hs := summable_pow_mul_jacobiTheta₂_term_bound 0 (T := ρ/Real.pi) (div_pos hρ Real.pi_pos) 0
  apply hs.congr
  intro n
  simp only [pow_zero, one_mul, mul_zero, zero_mul, sub_zero, gaussianWeight]
  congr 1
  field_simp <;> ring

end OMA.DaviesTheta
end

section


namespace OMA.DaviesTheta

open Finset AddCircle MeasureTheory

noncomputable def gaussianAmplitude (ρ θ : ℝ) (k : ℤ) : ℂ :=
  (gaussianWeight ρ k : ℂ)*linearWeight θ k

noncomputable def gaussianTheta (ρ θ : ℝ) (α : UnitAddCircle) : ℂ :=
  ∑' k : ℤ, gaussianAmplitude ρ θ k * fourier (k^2) α

theorem gaussianAmplitude_norm (ρ θ : ℝ) (k : ℤ) :
    ‖gaussianAmplitude ρ θ k‖ = gaussianWeight ρ k := by
  simp [gaussianAmplitude,linearWeight,Complex.norm_exp,Complex.mul_re,gaussianWeight_nonneg]

theorem gaussianTheta_mode_norm (ρ θ : ℝ) (k : ℤ) (α : UnitAddCircle) :
    ‖gaussianAmplitude ρ θ k * fourier (k^2) α‖ = gaussianWeight ρ k := by
  rw [norm_mul,gaussianAmplitude_norm,fourier_apply,Circle.norm_coe,mul_one]

end OMA.DaviesTheta
end

section

namespace OMA.DaviesAssembly


open OMA.DaviesTheta AddCircle MeasureTheory Finset

theorem gaussianTheta_continuous (ρ θ : ℝ) (hρ : 0<ρ) :
    Continuous (gaussianTheta ρ θ) :=
  continuous_tsum (fun k => continuous_const.mul (map_continuous (fourier (k^2))))
    (summable_gaussianWeight ρ hρ) (fun k x => (gaussianTheta_mode_norm ρ θ k x).le)

end OMA.DaviesAssembly
end

section


namespace OMA.DaviesTheta

open Finset AddCircle

theorem tsum_residue_classes (q : ℕ) [NeZero q] (f : ℤ → ℂ) (hf : Summable f) :
    (∑' n : ℤ, f n) = ∑ r : Fin q, ∑' m : ℤ, f ((r.val : ℤ)+(q : ℤ)*m) := by
  let e : ℤ ≃ Fin q × ℤ := (Int.divModEquiv q).trans (Equiv.prodComm _ _)
  let g := fun p : Fin q × ℤ => f (e.symm p)
  have hg : Summable g := e.symm.summable_iff.mpr hf
  calc
    _ = ∑' p, g p := (e.symm.tsum_eq f).symm
    _ = _ := by
      rw [hg.tsum_prod,tsum_fintype]
      apply sum_congr rfl
      intro r _
      apply tsum_congr
      intro m
      change f (m*(q : ℤ)+(r.val : ℤ)) = _
      congr 1
      ring

noncomputable def complexWidth (ρ β : ℝ) : ℂ := (ρ : ℂ)/Real.pi - 2*(β : ℂ)*Complex.I

theorem complexWidth_re_pos {ρ : ℝ} (hρ : 0 < ρ) (β : ℝ) : 0 < (complexWidth ρ β).re := by
  simpa [complexWidth,←Complex.ofReal_div,Complex.mul_re] using div_pos hρ Real.pi_pos

noncomputable def archMode (t : ℂ) (θ : ℝ) (k : ℤ) : ℂ :=
  Complex.exp (-(Real.pi : ℂ)*t*(k : ℂ)^2 + 2*Real.pi*Complex.I*(θ : ℂ)*(k : ℂ))

theorem rational_mode (q : ℕ) [NeZero q] (a k : ℤ) (ρ θ β : ℝ) :
    gaussianAmplitude ρ θ k*fourier (k^2) ((((a : ℝ)/q+β : ℝ)) : UnitAddCircle) =
      ZMod.stdAddChar ((a*k^2 : ℤ) : ZMod q) * archMode (complexWidth ρ β) θ k := by
  rw [gaussianAmplitude,gaussianWeight,linearWeight,Complex.ofReal_exp,
    fourier_coe_apply,ZMod.stdAddChar_coe,archMode,←Complex.exp_add,←Complex.exp_add,←Complex.exp_add]
  congr 1
  push_cast
  have hq : (q : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne q)
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  unfold complexWidth
  field_simp
  ring

theorem gaussianTheta_residues (q : ℕ) [NeZero q] (a : ℤ) (ρ θ β : ℝ) (hρ : 0 < ρ) :
    gaussianTheta ρ θ ((((a : ℝ)/q+β : ℝ)) : UnitAddCircle) =
      ∑ r : Fin q, ZMod.stdAddChar ((a*(r.val : ℤ)^2 : ℤ) : ZMod q) *
        (∑' m : ℤ, archMode (complexWidth ρ β) θ ((r.val : ℤ)+(q : ℤ)*m)) := by
  let α : UnitAddCircle := (((a : ℝ)/q+β : ℝ) : UnitAddCircle)
  let f (k : ℤ) := gaussianAmplitude ρ θ k*fourier (k^2) α
  have hf : Summable f := Summable.of_norm (by simpa only [f,gaussianTheta_mode_norm] using summable_gaussianWeight ρ hρ)
  rw [gaussianTheta,tsum_residue_classes q f hf]
  apply sum_congr rfl
  intro r _
  rw [← tsum_mul_left]
  apply tsum_congr
  intro m
  dsimp only [f,α]
  rw [rational_mode]
  push_cast
  simp

end OMA.DaviesTheta

end

section


namespace OMA.DaviesTheta

open Complex

private theorem dual_exponent (P t q r θ k : ℂ) (hq : q ≠ 0) (ht : t ≠ 0) :
    (-P*t*r^2 + 2*P*I*θ*r) + (-P/(q^2*t)*(k+I*(I*q*θ-q*r*t))^2) =
      2*P*I*k*r/q + -P/t*(k/q-θ)^2 := by
  have shift : k+I*(I*q*θ-q*r*t) = k-q*θ-I*q*r*t := by
    rw [mul_sub]
    simp only [← mul_assoc, I_mul_I]
    ring
  rw [shift]
  field_simp
  ring_nf
  simp [I_sq] <;> ring

theorem residue_poisson (q : ℕ) (hq : 0 < q) (r : ℤ) (θ : ℝ) (t : ℂ) (ht : 0 < t.re) :
    (∑' m : ℤ, exp (-(Real.pi : ℂ)*t*((r : ℂ)+(q : ℂ)*(m : ℂ))^2
      + 2*(Real.pi : ℂ)*I*(θ : ℂ)*((r : ℂ)+(q : ℂ)*(m : ℂ)))) =
      1/((q : ℂ)^2*t)^(1/2 : ℂ) * ∑' k : ℤ,
        exp (2*(Real.pi : ℂ)*I*(k : ℂ)*(r : ℂ)/(q : ℂ)) *
        exp (-(Real.pi : ℂ)/t*((k : ℂ)/(q : ℂ)-(θ : ℂ))^2) := by
  let A := (q : ℂ)^2*t
  let B := I*(q : ℂ)*(θ : ℂ)-(q : ℂ)*(r : ℂ)*t
  let c := -(Real.pi : ℂ)*t*(r : ℂ)^2+2*(Real.pi : ℂ)*I*(θ : ℂ)*(r : ℂ)
  have hq' : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have ht' : t ≠ 0 := by rintro rfl; simpa using ht
  have hA : 0 < A.re := by
    have ar : A.re = (q : ℝ)^2*t.re := by simp [A, pow_two, mul_re, mul_im]
    rw [ar]
    positivity
  let F (m : ℤ) := exp (-(Real.pi : ℂ)*A*m^2+2*(Real.pi : ℂ)*B*m)
  let G (k : ℤ) := exp (-(Real.pi : ℂ)/A*(k+I*B)^2)
  have ps : (∑' m, F m) = 1/A^(1/2 : ℂ)*(∑' k, G k) := Complex.tsum_exp_neg_quadratic hA B
  calc
    _ = exp c*(∑' m, F m) := by
      rw [← tsum_mul_left]
      apply tsum_congr
      intro m
      dsimp only [F]
      rw [← Complex.exp_add]
      congr 1
      dsimp [c,A,B]
      ring
    _ = (1/A^(1/2 : ℂ))*(exp c*(∑' k, G k)) := by rw [ps]; ring
    _ = _ := by
      congr 1
      rw [← tsum_mul_left]
      apply tsum_congr
      intro k
      dsimp only [G]
      simp only [← Complex.exp_add]
      exact congrArg Complex.exp (dual_exponent _ _ _ _ _ _ hq' ht')

end OMA.DaviesTheta

end

section


namespace OMA.DaviesTheta

open Finset

noncomputable def dualWeight (q : ℕ) (t : ℂ) (θ : ℝ) (k : ℤ) : ℂ :=
  Complex.exp (-(Real.pi : ℂ)/t*((k : ℂ)/(q : ℂ)-(θ : ℂ))^2)

noncomputable def gaussianPrefactor (q : ℕ) (t : ℂ) : ℂ := 1/((q : ℂ)^2*t)^(1/2 : ℂ)

theorem gaussianTheta_poisson_residues (q : ℕ) [NeZero q] (a : ℤ) (ρ θ β : ℝ) (hρ : 0 < ρ) :
    gaussianTheta ρ θ ((((a : ℝ)/q+β : ℝ)) : UnitAddCircle) =
      gaussianPrefactor q (complexWidth ρ β) * ∑ r : Fin q, ∑' k : ℤ,
        ZMod.stdAddChar ((a*(r.val : ℤ)^2 + k*r.val : ℤ) : ZMod q) * dualWeight q (complexWidth ρ β) θ k := by
  let t := complexWidth ρ β
  have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have ht : 0 < t.re := complexWidth_re_pos hρ β
  rw [gaussianTheta_residues q a ρ θ β hρ, mul_sum]
  apply sum_congr rfl
  intro r _
  have single := residue_poisson q hq (r.val : ℤ) θ t ht
  have dual_char (k : ℤ) : ZMod.stdAddChar ((k*(r.val : ℤ) : ℤ) : ZMod q) =
      Complex.exp (2*(Real.pi : ℂ)*Complex.I*(k : ℂ)*(r.val : ℂ)/(q : ℂ)) := by
    rw [ZMod.stdAddChar_coe]
    push_cast
    ring_nf
  have scaled : (∑' m : ℤ, archMode t θ ((r.val : ℤ)+(q : ℤ)*m)) =
      gaussianPrefactor q t * ∑' k : ℤ, ZMod.stdAddChar ((k*(r.val : ℤ) : ℤ) : ZMod q) * dualWeight q t θ k := by
    simp_rw [dual_char]
    simpa only [archMode,gaussianPrefactor,dualWeight,
      Int.cast_add,Int.cast_mul,Int.cast_natCast,mul_assoc] using single
  change _*(∑' m : ℤ, archMode t θ _) = gaussianPrefactor q t*_
  rw [scaled, mul_left_comm]
  congr 1
  rw [← tsum_mul_left]
  apply tsum_congr
  intro k
  rw [Int.cast_add,AddChar.map_add_eq_mul,mul_assoc]

end OMA.DaviesTheta

end

section


namespace OMA.DaviesTheta

open Complex

theorem dualWeight_norm (q : ℕ) (t : ℂ) (θ : ℝ) (k : ℤ) :
    ‖dualWeight q t θ k‖ = Real.exp (-(Real.pi*t⁻¹.re)*((k : ℝ)/(q : ℝ)-θ)^2) := by
  rw [dualWeight, Complex.norm_exp]
  congr 1
  have eq : ((k : ℂ)/(q : ℂ)-(θ : ℂ))^2 = ((((k : ℝ)/(q : ℝ)-θ)^2 : ℝ) : ℂ) := by push_cast; rfl
  have re_real (w : ℂ) (x : ℝ) : (w*(x : ℂ)).re = w.re*x := by
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
  rw [eq,re_real,div_eq_mul_inv,Complex.mul_re]
  simp only [Complex.neg_re,Complex.neg_im,Complex.ofReal_re,Complex.ofReal_im,neg_zero,zero_mul,sub_zero]
  ring

theorem dualWeight_summable_norm (q : ℕ) [NeZero q] (t : ℂ) (ht : 0 < t.re) (θ : ℝ) :
    Summable (fun k : ℤ => ‖dualWeight q t θ k‖) := by
  let δ := Real.pi*t⁻¹.re
  have ht0 : t ≠ 0 := by intro h; simp [h] at ht
  have hδ : 0 < δ := mul_pos Real.pi_pos (by rw [Complex.inv_re]; exact div_pos ht (Complex.normSq_pos.mpr ht0))
  have hq : (0 : ℝ) < q := by exact_mod_cast (Nat.pos_of_ne_zero (NeZero.ne q))
  let rate := δ/(2*(q : ℝ)^2)
  have hRate : 0 < rate := by dsimp [rate]; positivity
  have major (k : ℤ) : ‖dualWeight q t θ k‖ ≤ Real.exp (δ*θ^2)*gaussianWeight rate k := by
    rw [dualWeight_norm,gaussianWeight,← Real.exp_add]
    apply Real.exp_le_exp.mpr
    change -δ*((k : ℝ)/q-θ)^2 ≤ δ*θ^2 + -rate*(k : ℝ)^2
    have norm : rate*(k : ℝ)^2 = (δ/2)*((k : ℝ)/q)^2 := by dsimp [rate]; field_simp
    rw [neg_mul rate, norm]
    nlinarith [mul_nonneg hδ.le (sq_nonneg ((k : ℝ)/q-2*θ))]
  exact ((summable_gaussianWeight rate hRate).mul_left (Real.exp (δ*θ^2))).of_nonneg_of_le
    (fun k => norm_nonneg _) major

end OMA.DaviesTheta

end

section


namespace OMA.DaviesTheta

open Finset OMA.DaviesGauss

private theorem finEquiv_cast {q : ℕ} [NeZero q] (r : Fin q) :
    ZMod.finEquiv q r = (r.val : ZMod q) := by
  cases q with
  | zero => exact Fin.elim0 r
  | succ n =>
    apply ZMod.val_injective
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt r.isLt]
    rfl

private theorem complete_fin (q : ℕ) [NeZero q] (a k : ℤ) :
    (∑ r : Fin q, ZMod.stdAddChar ((a*(r.val : ℤ)^2 + k*r.val : ℤ) : ZMod q)) =
      modComplete q a k := by
  calc
    _ = ∑ r : Fin q, ZMod.stdAddChar ((a : ZMod q)*(ZMod.finEquiv q r)^2+(k : ZMod q)*(ZMod.finEquiv q r)) := by
      apply sum_congr rfl
      intro r _
      simp [finEquiv_cast]
    _ = _ := Equiv.sum_comp (ZMod.finEquiv q).toEquiv
      (fun x : ZMod q => ZMod.stdAddChar ((a : ZMod q)*x^2+(k : ZMod q)*x))


theorem gaussianTheta_eq_gauss_poisson (q : ℕ) [NeZero q] (a : ℤ) (ρ θ β : ℝ) (hρ : 0 < ρ) :
    gaussianTheta ρ θ ((((a : ℝ)/q+β : ℝ)) : UnitAddCircle) =
      gaussianPrefactor q (complexWidth ρ β) * ∑' k : ℤ,
        modComplete q (a : ZMod q) (k : ZMod q) * dualWeight q (complexWidth ρ β) θ k := by
  let t := complexWidth ρ β
  let χ (r : Fin q) (k : ℤ) := ZMod.stdAddChar ((a*(r.val : ℤ)^2+k*r.val : ℤ) : ZMod q)
  have hdual := dualWeight_summable_norm q t (complexWidth_re_pos hρ β) θ
  have hrow (r : Fin q) : Summable (fun k : ℤ => χ r k * dualWeight q t θ k) := by
    apply Summable.of_norm
    simpa only [χ,norm_mul,ZMod.stdAddChar_apply,Circle.norm_coe,one_mul] using hdual
  rw [gaussianTheta_poisson_residues q a ρ θ β hρ]
  congr 1
  change (∑ r : Fin q, ∑' k : ℤ, χ r k*dualWeight q t θ k) = _
  rw [← Summable.tsum_finsetSum (s := univ) (fun r _ => hrow r)]
  apply tsum_congr
  intro k
  rw [← sum_mul]
  exact congrArg (· * dualWeight q t θ k) (complete_fin q a k)

end OMA.DaviesTheta

end

end

-- DaviesCentralKernel
section

namespace DaviesH2

open Finset OMA.DaviesTheta OMA.DaviesGauss

private theorem central_width_scale {r : ℝ} (hr : 0 < r) (β : ℝ) :
    complexWidth (1/r^2) β = centralArcParameter (r^2*β) / (r : ℂ)^2 := by
  have hr₀ : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hp : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  unfold complexWidth centralArcParameter
  push_cast
  field_simp

private theorem central_prefactor_sq (q : ℕ) (t : ℂ) :
    (gaussianPrefactor q t)^2 = (((q : ℂ)^2)*t)⁻¹ := by
  let z := (q : ℂ)^2*t
  have half : (z^(1/2 : ℂ))^2 = z := by
    rw [one_div]
    exact Complex.cpow_nat_inv_pow z (by decide : (2 : ℕ) ≠ 0)
  change (1 / z^(1/2 : ℂ))^2 = _
  rw [one_div, inv_pow, half]

/-- Keeping j=0 in each factor of Gauss–Poisson yields precisely the
central kernel after the substitutions u=r²β and θ=ξ/r. -/
theorem central_poisson_product (k q p : ℕ) [NeZero q] {r : ℝ} (hr : 0 < r)
    (β : ℝ) (ξ : EuclideanSpace ℝ (Fin (2*(k+1)))) :
    let t := complexWidth (1/r^2) β
    let g := modComplete q (p : ZMod q) 0
    (∏ j, gaussianPrefactor q t * (g * dualWeight q t (ξ j/r) 0)) =
      (((r : ℂ)^2 / (q : ℂ)^2)^(k+1) * g^(2*(k+1))) *
        centralArcKernel k ξ (r^2*β) := by
  dsimp only
  let t := complexWidth (1/r^2) β
  let A := centralArcParameter (r^2*β)
  let g := modComplete q (p : ZMod q) 0
  let P := gaussianPrefactor q t
  have hr₀ : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hq : (q : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne q
  have hRe (u : ℝ) : (centralArcParameter u).re = Real.pi⁻¹ := by
    simp [centralArcParameter, Complex.mul_re]
  have hA : A ≠ 0 := by
    intro hz
    have hz' : (centralArcParameter (r^2*β)).re = 0 := by change A.re = 0; rw [hz]; simp
    rw [hRe] at hz'
    exact inv_ne_zero Real.pi_ne_zero hz'
  have ht : t = A / (r : ℂ)^2 := central_width_scale hr β
  have hP : P^2 = ((r : ℂ)^2 / (q : ℂ)^2)*A⁻¹ := by
    dsimp only [P]
    rw [central_prefactor_sq, ht]
    field_simp
  have hw (j : Fin (2*(k+1))) :
      dualWeight q t (ξ j/r) 0 =
        Complex.exp (-(Real.pi : ℂ) * (ξ j : ℂ)^2 / A) := by
    unfold dualWeight
    push_cast
    simp only [zero_div, zero_sub, neg_sq]
    apply congrArg Complex.exp
    rw [ht]
    field_simp
  have hwprod : (∏ j, dualWeight q t (ξ j/r) 0) =
      Complex.exp (-(Real.pi : ℂ) * (‖ξ‖ : ℂ)^2 / A) := by
    simp_rw [hw, ← Complex.exp_sum]
    apply congrArg Complex.exp
    have hn : (‖ξ‖ : ℂ)^2 = ∑ j, (ξ j : ℂ)^2 := by
      exact_mod_cast EuclideanSpace.real_norm_sq_eq ξ
    rw [hn, Finset.mul_sum, Finset.sum_div]
  change (∏ j, P * (g * dualWeight q t (ξ j/r) 0)) = _
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, hwprod]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, centralArcKernel]
  rw [pow_mul P, hP, mul_pow]
  dsimp only [A,g]
  ring

end DaviesH2

end

-- DaviesArcWidth
section

namespace DaviesH2

open Real

/-- On a Dirichlet arc, the coefficient of the Gaussian on the numerator
grid has a uniform positive lower bound. Here u = Nβ and N = r². -/
theorem dirichlet_width {a q r u : ℝ}
    (ha : 0 < a) (hq : 0 < q) (hqr : q ≤ r) (hu : |u| ≤ r / q) :
    a + 4 * u^2 ≤ (a + 4) * (r / q)^2 ∧
      (a + 4)⁻¹ ≤ r^2 / (q^2 * (a + 4 * u^2)) := by
  have hr : 0 < r := hq.trans_le hqr
  have h1 : 1 ≤ r / q := (le_div_iff₀ hq).2 (by simpa)
  have hsq1 : 1 ≤ (r / q)^2 := by nlinarith
  have hsq : u^2 ≤ (r / q)^2 := by
    rw [← sq_abs u]
    exact pow_le_pow_left₀ (abs_nonneg u) hu _
  have hw : a + 4 * u^2 ≤ (a + 4) * (r / q)^2 := by
    nlinarith only [mul_le_mul_of_nonneg_left hsq1 ha.le, hsq]
  have hprod : q^2 * (a + 4 * u^2) ≤ (a + 4) * r^2 := by
    calc
      _ ≤ q^2 * ((a + 4) * (r / q)^2) := mul_le_mul_of_nonneg_left hw (sq_nonneg _)
      _ = _ := by field_simp
  refine ⟨hw, ?_⟩
  rw [inv_eq_one_div]
  exact (div_le_div_iff₀ (by positivity) (by positivity)).2 (by simpa [mul_comm (r^2) (a+4)] using hprod)

theorem exists_coordinate_away {d : ℕ} (hd : 0 < d) (θ : Fin d → ℝ)
    {q R : ℝ} (hfar : ∀ z : Fin d → ℤ, R ≤ ∑ j, ((z j : ℝ)/q - θ j)^2) :
    ∃ j : Fin d, ∀ z : ℤ, R / d ≤ ((z : ℝ)/q - θ j)^2 := by
  classical
  by_contra! h
  choose z hz using h
  have hlt := Finset.sum_lt_sum_of_nonempty (s := (Finset.univ : Finset (Fin d)))
    (by simpa [Finset.univ_nonempty_iff] using (Fin.pos_iff_nonempty.mp hd))
    (fun i _ => hz i)
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hsum : (∑ j : Fin d, R / (d : ℝ)) = R := by
    simp [Finset.sum_const, nsmul_eq_mul]
    field_simp
  rw [hsum] at hlt
  exact (not_lt_of_ge (hfar z)) hlt

/-- Put the localized one-dimensional estimate into one factor of the product.
This avoids having to choose a nearest point of each coordinate grid. -/
theorem product_le_localized {d : ℕ} {f : Fin d → ℝ} {B L : ℝ}
    (h0 : ∀ j, 0 ≤ f j) (hB : ∀ j, f j ≤ B)
    (i : Fin d) (hi : f i ≤ B * L) :
    (∏ j, f j) ≤ B^d * L := by
  classical
  let g (j : Fin d) := if j = i then B * L else B
  calc
    _ ≤ ∏ j, g j := Finset.prod_le_prod (fun j _ => h0 j) (fun j _ => by
      by_cases h : j = i
      · simpa [g, h] using hi
      · simpa [g, h] using hB j)
    _ = _ := by
      have hmem : i ∈ (Finset.univ : Finset (Fin d)) := Finset.mem_univ i
      rw [← Finset.mul_prod_erase _ _ hmem]
      have he : ∏ j ∈ (Finset.univ : Finset (Fin d)).erase i, g j =
          ∏ _j ∈ (Finset.univ : Finset (Fin d)).erase i, B := by
        apply Finset.prod_congr rfl
        intro j hj
        simp [g, (Finset.mem_erase.mp hj).1]
      rw [he, Finset.prod_const, Finset.card_erase_of_mem hmem]
      simp only [g, if_pos rfl, Finset.card_univ, Fintype.card_fin]
      have hd : 0 < d := Fin.pos i
      conv_rhs => rw [← Nat.sub_add_cancel (show 1 ≤ d from hd), pow_succ]
      ring

end DaviesH2

end

-- DaviesArcProduct
section

namespace DaviesH2

open Real

/-- For even dimension at least eight the product retains q⁻⁴ and one
integrable inverse-width factor. The remaining width factors are bounded
using the positive minimum width a. -/
theorem shell_arc_prefactor {h : ℕ} (hh : 4 ≤ h) {a q N w C B : ℝ}
    (ha : 0 < a) (hq : 1 ≤ q) (hN : 0 ≤ N) (haw : a ≤ w) (hC : 0 ≤ C)
    (hB : B^2 ≤ C * N / (q * sqrt w)) :
    B^(2*h) ≤ (C^h / (sqrt a)^(h-2)) * N^h / (q^4 * w) := by
  have hwp : 0 < w := ha.trans_le haw
  have hqp : 0 < q := zero_lt_one.trans_le hq
  have hsa : 0 < sqrt a := sqrt_pos.2 ha
  have hsw : 0 < sqrt w := sqrt_pos.2 hwp
  have hqpow : q^4 ≤ q^h := pow_le_pow_right₀ hq hh
  have hw' : w * (sqrt a)^(h-2) ≤ (sqrt w)^h := by
    calc
      _ ≤ w * (sqrt w)^(h-2) := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hsa.le (sqrt_le_sqrt haw) _) hwp.le
      _ = _ := by
        conv_lhs => arg 1; rw [← sq_sqrt hwp.le]
        rw [← pow_add, Nat.add_sub_of_le (show 2 ≤ h by omega)]
  have hd : q^4 * w * (sqrt a)^(h-2) ≤ (q * sqrt w)^h := by
    rw [mul_pow, mul_assoc]
    exact mul_le_mul hqpow hw' (by positivity) (by positivity)
  calc
    _ = (B^2)^h := pow_mul B 2 h
    _ ≤ (C*N / (q * sqrt w))^h := pow_le_pow_left₀ (sq_nonneg _) hB _
    _ = (C^h * N^h) / (q * sqrt w)^h := by rw [div_pow, mul_pow]
    _ ≤ (C^h * N^h) / (q^4 * w * (sqrt a)^(h-2)) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hd
    _ = _ := by
      field_simp

/-- The pointwise Gaussian error when the central Poisson term is removed.
A common summable majorant remains after factoring out the exponential
decay in the Gaussian coefficient. -/
theorem poisson_off_center {η₀ η x : ℝ} (hη₀ : 0 < η₀) (hη : η₀ ≤ η)
    (hx : |x| ≤ 1/2) {j : ℤ} (hj : j ≠ 0) :
    exp (-η * ((j : ℝ)-x)^2) ≤ exp (-η / 8) * exp (-(η₀ / 8) * (j : ℝ)^2) := by
  have hηp : 0 < η := hη₀.trans_le hη
  have hj1 : 1 ≤ |(j : ℝ)| := by
    rw [← Int.cast_abs]
    have hz : (1 : ℤ) ≤ |j| := by
      by_cases h : 0 ≤ j
      · rw [abs_of_nonneg h]; omega
      · rw [abs_of_neg (by omega)]; omega
    exact_mod_cast hz
  have hl : |(j : ℝ)| / 2 ≤ |(j : ℝ)-x| := by
    have ht := abs_add_le ((j : ℝ)-x) x
    rw [sub_add_cancel] at ht
    linarith
  have hsq : (j : ℝ)^2 / 4 ≤ ((j : ℝ)-x)^2 := by
    have h1 := pow_le_pow_left₀ (show 0 ≤ |(j : ℝ)| / 2 by positivity) hl 2
    rw [div_pow, sq_abs, sq_abs] at h1
    norm_num at h1
    exact h1
  have hj2 : 1 ≤ (j : ℝ)^2 := by
    have h1 := pow_le_pow_left₀ zero_le_one hj1 2
    simpa only [one_pow, sq_abs] using h1
  rw [← exp_add]
  exact exp_le_exp.mpr (by
    nlinarith only [mul_le_mul_of_nonneg_left hsq hηp.le,
      mul_le_mul_of_nonneg_right hη (sq_nonneg (j : ℝ)),
      mul_le_mul_of_nonneg_left hj2 hηp.le])

end DaviesH2

end

-- DaviesArcIntegral
section

namespace DaviesH2

open MeasureTheory Set
open scoped BigOperators

/-- An integral over a domain covered by finitely many arcs is bounded by
the sum of the integrals of globally nonnegative arc majorants. -/
theorem norm_integral_le_sum_of_cover {X E ι : Type*}
    [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D : Set X} {s : Finset ι} {f : X → E} {arc : ι → Set X} {g : ι → X → ℝ}
    (hD : MeasurableSet D) (hf : IntegrableOn f D μ)
    (cover : ∀ x ∈ D, ∃ i ∈ s, x ∈ arc i)
    (hg : ∀ i ∈ s, Integrable (g i) μ)
    (hg0 : ∀ i ∈ s, ∀ x, 0 ≤ g i x)
    (bound : ∀ i ∈ s, ∀ x ∈ D, x ∈ arc i → ‖f x‖ ≤ g i x) :
    ‖∫ x in D, f x ∂μ‖ ≤ ∑ i ∈ s, ∫ x, g i x ∂μ := by
  have hsum : Integrable (fun x => ∑ i ∈ s, g i x) μ := integrable_finsetSum s hg
  have hsum0 (x : X) : 0 ≤ ∑ i ∈ s, g i x := Finset.sum_nonneg fun i hi => hg0 i hi x
  calc
    _ ≤ ∫ x in D, ‖f x‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ x in D, (∑ i ∈ s, g i x) ∂μ := by
      refine integral_mono_ae hf.norm hsum.integrableOn ?_
      filter_upwards [ae_restrict_mem hD] with x hx
      obtain ⟨i, hi, hxi⟩ := cover x hx
      exact (bound i hi x hx hxi).trans
        (Finset.single_le_sum (fun j hj => hg0 j hj x) hi)
    _ ≤ ∫ x, (∑ i ∈ s, g i x) ∂μ :=
      setIntegral_le_integral hsum (ae_of_all _ hsum0)
    _ = _ := integral_finsetSum s hg

/-- The Gaussian width after the change of variables u = Nβ. -/
noncomputable def arcWidth (a u : ℝ) : ℝ := a + 4 * u^2

/-- Keep one Gaussian localization factor. Dropping it gives an integrable
majorant, uniformly in the scaled distance R. -/
noncomputable def arcEnvelope (a R u : ℝ) : ℝ :=
  (arcWidth a u)⁻¹ * Real.exp (-R^2 / (2 * arcWidth a u))

theorem arcEnvelope_nonneg (ha : 0 < a) (R u : ℝ) :
    0 ≤ arcEnvelope a R u := by
  have h : 0 < arcWidth a u := by unfold arcWidth; positivity
  unfold arcEnvelope
  positivity

theorem arcEnvelope_dominated (ha : 0 < a) (R u : ℝ) :
    arcEnvelope a R u ≤ (min a 4)⁻¹ * (1 + u^2)⁻¹ := by
  have hw : 0 < arcWidth a u := by unfold arcWidth; positivity
  have hm : 0 < min a 4 := lt_min ha (by norm_num)
  have hp : min a 4 * (1 + u^2) ≤ arcWidth a u := by
    unfold arcWidth
    nlinarith [min_le_left a 4, mul_le_mul_of_nonneg_right (min_le_right a 4) (sq_nonneg u)]
  calc
    _ ≤ (arcWidth a u)⁻¹ * 1 := mul_le_mul_of_nonneg_left
      (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))
      (by positivity)
    _ ≤ (min a 4)⁻¹ * (1 + u^2)⁻¹ := by
      rw [mul_one, ← mul_inv]
      exact inv_anti₀ (mul_pos hm (by positivity)) hp

theorem continuous_arcEnvelope (ha : 0 < a) (R : ℝ) :
    Continuous (arcEnvelope a R) := by
  have hw (u : ℝ) : 0 < a + 4 * u^2 := by positivity
  have hw' (u : ℝ) : 0 < 2 * (a + 4 * u^2) := by positivity
  unfold arcEnvelope arcWidth
  have h₁ (u : ℝ) : a + 4 * u^2 ≠ 0 := (hw u).ne'
  have h₂ (u : ℝ) : 2 * (a + 4 * u^2) ≠ 0 := (hw' u).ne'
  fun_prop (disch := assumption)

theorem arcEnvelope_integrable (ha : 0 < a) (R : ℝ) :
    Integrable (arcEnvelope a R) :=
  (integrable_inv_one_add_sq.const_mul ((min a 4)⁻¹)).mono'
    (continuous_arcEnvelope ha R).aestronglyMeasurable
    (ae_of_all _ fun u => by
      rw [Real.norm_of_nonneg (arcEnvelope_nonneg ha R u)]
      exact arcEnvelope_dominated ha R u)

open Filter in
open scoped Topology in
/-- The scaled grid localization drives the whole arc integral to zero. -/
theorem arcEnvelope_integral_tendsto (ha : 0 < a) :
    Tendsto (fun R : ℝ => ∫ u : ℝ, arcEnvelope a R u) atTop (𝓝 0) := by
  have hlim (u : ℝ) : Tendsto (fun R => arcEnvelope a R u) atTop (𝓝 0) := by
    have hw : 0 < arcWidth a u := by unfold arcWidth; positivity
    have hc : -(2 * arcWidth a u)⁻¹ < 0 := neg_neg_of_pos (by positivity)
    have h := Real.tendsto_exp_atBot.comp
      ((tendsto_pow_atTop (by decide : (2 : ℕ) ≠ 0)).const_mul_atTop_of_neg hc)
    have he (R : ℝ) : -(2 * arcWidth a u)⁻¹ * R^2 = -R^2 / (2 * arcWidth a u) := by ring
    simpa only [arcEnvelope, Function.comp_apply, he, mul_zero] using h.const_mul ((arcWidth a u)⁻¹)
  simpa only [integral_zero] using
    (tendsto_integral_filter_of_dominated_convergence (μ := volume)
      (F := fun R : ℝ => arcEnvelope a R) (f := fun _ : ℝ => (0 : ℝ))
      (fun u => (min a 4)⁻¹ * (1 + u^2)⁻¹)
      (Eventually.of_forall fun R => (continuous_arcEnvelope ha R).aestronglyMeasurable)
      (Eventually.of_forall fun R => ae_of_all _ fun u => by
        rw [Real.norm_of_nonneg (arcEnvelope_nonneg ha R u)]
        exact arcEnvelope_dominated ha R u)
      (integrable_inv_one_add_sq.const_mul _) (ae_of_all _ hlim))

end DaviesH2



namespace DaviesH2

open MeasureTheory Filter Set
open scoped Topology BigOperators

theorem arcEnvelope_antitone_abs (ha : 0 < a) {R S : ℝ} (hRS : |R| ≤ |S|) (u : ℝ) :
    arcEnvelope a S u ≤ arcEnvelope a R u := by
  have hp : 0 < arcWidth a u := by unfold arcWidth; positivity
  have hsq : R^2 ≤ S^2 := by
    rw [← sq_abs R, ← sq_abs S]
    exact pow_le_pow_left₀ (abs_nonneg R) hRS _
  unfold arcEnvelope
  exact mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr ((div_le_div_iff_of_pos_right (by positivity)).2 (neg_le_neg hsq)))
    (by positivity)

theorem arcEnvelope_integral_antitone_abs (ha : 0 < a) {R S : ℝ} (hRS : |R| ≤ |S|) :
    (∫ u, arcEnvelope a S u) ≤ ∫ u, arcEnvelope a R u :=
  integral_mono (arcEnvelope_integrable ha S) (arcEnvelope_integrable ha R)
    (arcEnvelope_antitone_abs ha hRS)

/-- A uniform finite sum bound. The weight of large denominators gives one
tail. The localized arc integrals at the remaining denominators give the other. -/
theorem weighted_arc_integral_small (ha : 0 < a) {w : ℕ → ℝ}
    (hw : Summable w) (hw0 : ∀ q, 0 ≤ w q) {ε : ℝ} (hε : 0 < ε) :
    ∃ Q : ℕ, ∃ R > (0 : ℝ), ∀ (s : Finset ℕ) (D : ℕ → ℝ),
      (∀ q ≤ Q, R ≤ |D q|) →
      ∑ q ∈ s, w q * (∫ u, arcEnvelope a (D q) u) < ε := by
  let A : ℝ := 1 + ∫ u, arcEnvelope a 0 u
  let W : ℝ := 1 + ∑' q, w q
  have hA : 0 < A := by
    have : (0 : ℝ) ≤ ∫ u : ℝ, arcEnvelope a 0 u :=
      integral_nonneg (f := arcEnvelope a 0) (fun u => arcEnvelope_nonneg ha 0 u)
    dsimp [A]
    linarith
  have hW : 0 < W := by
    dsimp [W]
    have hW₀ : (0 : ℝ) ≤ ∑' q, w q := tsum_nonneg hw0
    linarith
  obtain ⟨t, ht⟩ := summable_iff_vanishing_norm.mp hw (ε / (2*A)) (by positivity)
  let Q := t.sup id
  have hnear : ∀ᶠ R : ℝ in atTop, (∫ u, arcEnvelope a R u) < ε / (2*W) :=
    (tendsto_order.1 (arcEnvelope_integral_tendsto ha)).2 _ (by positivity)
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.1 hnear
  let R := max 1 R₀
  have hR : 0 < R := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨Q, R, hR, fun s D hD => ?_⟩
  let s₁ := s.filter (· ≤ Q)
  let s₂ := s.filter (fun q => ¬q ≤ Q)
  have hsum : ∑ q ∈ s₁, w q ≤ W := by
    exact
      (hw.sum_le_tsum s₁ (fun q _ => hw0 q)).trans (by dsimp [W]; linarith)
  have hdisj : Disjoint s₂ t := by
    refine Finset.disjoint_left.2 ?_
    intro q hq hqt
    exact (Finset.mem_filter.1 hq).2 (Finset.le_sup (f := id) hqt)
  have htail : (∑ q ∈ s₂, w q) < ε / (2*A) := by
    simpa only [Real.norm_of_nonneg (Finset.sum_nonneg fun q _ => hw0 q)] using ht s₂ hdisj
  have h₁ : ∑ q ∈ s₁, w q * (∫ u, arcEnvelope a (D q) u) ≤ ε / 2 := by
    calc
      _ ≤ ∑ q ∈ s₁, w q * (ε / (2*W)) := by
        refine Finset.sum_le_sum fun q hq => mul_le_mul_of_nonneg_left ?_ (hw0 q)
        exact (arcEnvelope_integral_antitone_abs ha
          (by simpa only [abs_of_pos hR] using hD q (Finset.mem_filter.1 hq).2)).trans
          (hR₀ R (le_max_right _ _)).le
      _ ≤ W * (ε / (2*W)) := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (by simpa using hsum) (by positivity)
      _ = ε / 2 := by field_simp
  have h₂ : ∑ q ∈ s₂, w q * (∫ u, arcEnvelope a (D q) u) < ε / 2 := by
    calc
      _ ≤ ∑ q ∈ s₂, w q * A := by
        refine Finset.sum_le_sum fun q _ => mul_le_mul_of_nonneg_left ?_ (hw0 q)
        have hb := arcEnvelope_integral_antitone_abs ha (show |(0 : ℝ)| ≤ |D q| by simp)
        dsimp [A]
        linarith
      _ < (ε / (2*A)) * A := by
        rw [← Finset.sum_mul]
        exact mul_lt_mul_of_pos_right htail hA
      _ = ε / 2 := by field_simp
  have he := s.sum_filter_add_sum_filter_not (p := (· ≤ Q))
    (fun q => w q * (∫ u, arcEnvelope a (D q) u))
  change _ + _ = _ at he
  linarith only [he, h₁, h₂]

end DaviesH2

end

-- DaviesGaussianGrid
section

namespace DaviesH2

open Real

theorem gaussian_integer_grid {η₀ : ℝ} (hη₀ : 0 < η₀)
    (hg : Summable fun j : ℤ => exp (-(η₀/4) * (j : ℝ)^2)) :
    ∃ C > 0, ∀ (η x D : ℝ), η₀ ≤ η → (∀ j : ℤ, D ≤ ((j : ℝ)-x)^2) →
      Summable (fun j : ℤ => exp (-η * ((j : ℝ)-x)^2)) ∧
      (∑' j : ℤ, exp (-η * ((j : ℝ)-x)^2)) ≤ C * exp (-(η/2)*D) := by
  let g (j : ℤ) := exp (-(η₀/4) * (j : ℝ)^2)
  let b := exp (η₀/2)
  refine ⟨b * ∑' j, g j, mul_pos (exp_pos _) (hg.tsum_pos (fun _ => (exp_pos _).le) 0 (exp_pos _)), ?_⟩
  intro η x D hη hD
  have hηpos := hη₀.trans_le hη
  let F (j : ℤ) := exp (-η * ((j : ℝ)-x)^2)
  let e := Equiv.subRight ⌊x⌋
  let a := exp (-(η/2)*D)
  have hnear : (x - (⌊x⌋ : ℤ))^2 ≤ 1 :=
    pow_le_one₀ (Int.fract_nonneg x) (Int.fract_lt_one x).le
  have hmajor (j : ℤ) : F j ≤ (a*b)*g (e j) := by
    have hshift : ((e j : ℤ) : ℝ)^2 / 2 ≤ ((j : ℝ)-x)^2 + 1 := by
      change (((j - ⌊x⌋ : ℤ) : ℝ)^2)/2 ≤ _
      rw [Int.cast_sub]
      nlinarith [sq_nonneg ((j : ℝ) - 2*x + (⌊x⌋ : ℤ))]
    have h₁ := mul_le_mul_of_nonneg_left (hD j) (show 0 ≤ η / 2 by positivity)
    have h₂ := mul_le_mul_of_nonneg_right hη (sq_nonneg ((j : ℝ)-x))
    have h₃ := mul_le_mul_of_nonneg_left hshift (show 0 ≤ η₀ / 2 by positivity)
    dsimp only [F,a,b,g]
    rw [← exp_add, ← exp_add]
    exact exp_le_exp.2 (by nlinarith only [h₁,h₂,h₃])
  have hG : Summable (fun j => (a*b) * g (e j)) := (hg.comp_injective e.injective).mul_left _
  have hF : Summable F := Summable.of_nonneg_of_le (fun _ => (exp_pos _).le) hmajor hG
  refine ⟨hF, (hF.tsum_le_tsum hmajor hG).trans_eq ?_⟩
  rw [tsum_mul_left, e.tsum_eq, mul_assoc, mul_comm a]


end DaviesH2

end

-- DaviesPoissonBound
section

namespace DaviesH2

open Real

/-- Bound a normalized one-coordinate Gauss–Poisson expansion while keeping
the Gaussian suppression from separation from the frequency grid. -/
theorem gaussian_poisson_sum_bound {η₀ : ℝ} (hη₀ : 0 < η₀)
    (hs : Summable fun j : ℤ => exp (-(η₀/4)*(j : ℝ)^2)) :
    ∃ C > 0, ∀ {η x D K : ℝ} (G W : ℤ → ℂ), η₀ ≤ η → 0 ≤ K →
      (∀ j : ℤ, D ≤ ((j : ℝ)-x)^2) →
      (∀ j, ‖G j‖ ≤ K) →
      (∀ j, ‖W j‖ = exp (-η*((j : ℝ)-x)^2)) →
      ‖∑' j, G j * W j‖ ≤ K * C * exp (-(η/2)*D) := by
  obtain ⟨C, hC, hgrid⟩ := gaussian_integer_grid hη₀ hs
  refine ⟨C, hC, fun {η x D K} G W hη hK hD hG hW => ?_⟩
  obtain ⟨hg, hsum⟩ := hgrid η x D hη hD
  have hmajor (j : ℤ) : ‖G j * W j‖ ≤ K * exp (-η * ((j : ℝ)-x)^2) := by
    rw [norm_mul, hW]
    exact mul_le_mul_of_nonneg_right (hG j) (exp_pos _).le
  have hkg := hg.mul_left K
  have hnorm := hkg.of_nonneg_of_le (fun j => norm_nonneg (G j * W j)) hmajor
  calc
    _ ≤ ∑' j, ‖G j * W j‖ := norm_tsum_le_tsum_norm hnorm
    _ ≤ ∑' j : ℤ, K * exp (-η * ((j : ℝ)-x)^2) := hnorm.tsum_le_tsum hmajor hkg
    _ ≤ _ := by
      rw [tsum_mul_left, mul_assoc]
      exact mul_le_mul_of_nonneg_left hsum hK

end DaviesH2

end

-- DaviesThetaArc
section

namespace DaviesH2

open Real AddCircle Finset OMA.DaviesTheta OMA.DaviesGauss

noncomputable def principalWidth : ℝ := (1 / Real.pi)^2

theorem principalWidth_pos : 0 < principalWidth := by
  unfold principalWidth
  positivity

private theorem theta_width_re (ρ β : ℝ) : (complexWidth ρ β).re = ρ / Real.pi := by
  simp [complexWidth, Complex.div_ofReal_re, Complex.mul_re]

private theorem theta_width_normSq (ρ β : ℝ) :
    Complex.normSq (complexWidth ρ β) = (ρ/Real.pi)^2 + 4*β^2 := by
  rw [Complex.normSq_apply]
  simp [complexWidth, Complex.div_ofReal_re, Complex.div_ofReal_im, Complex.mul_re, Complex.mul_im]
  ring

private theorem width_normSq_scaled {N : ℝ} (hN : 0 < N) (β : ℝ) :
    Complex.normSq (complexWidth (1/N) β) = arcWidth principalWidth (N*β) / N^2 := by
  unfold arcWidth principalWidth
  rw [theta_width_normSq]
  field_simp

theorem width_inverse_re {N : ℝ} (hN : 0 < N) (β : ℝ) :
    Real.pi * (complexWidth (1/N) β)⁻¹.re = N / arcWidth principalWidth (N*β) := by
  have hw : 0 < arcWidth principalWidth (N*β) := by
    unfold arcWidth
    positivity [principalWidth_pos]
  rw [Complex.inv_re, theta_width_re, width_normSq_scaled hN]
  field_simp

private theorem prefactor_norm_sq (q : ℕ) (t : ℂ) :
    ‖gaussianPrefactor q t‖^2 = ((q : ℝ)^2 * ‖t‖)⁻¹ := by
  let z := (q : ℂ)^2*t
  have half : (z^(1/2 : ℂ))^2=z := by
    rw [one_div]
    exact Complex.cpow_nat_inv_pow z (by decide : (2 : ℕ) ≠ 0)
  rw [← norm_pow]
  change ‖(1/z^(1/2 : ℂ))^2‖ = _
  rw [one_div, inv_pow, half]
  simp [z, norm_pow]

theorem theta_prefactor_scaled {N : ℝ} (hN : 0 < N) (q : ℕ) (β : ℝ) :
    ‖gaussianPrefactor q (complexWidth (1/N) β)‖^2 =
      N / ((q : ℝ)^2 * sqrt (arcWidth principalWidth (N*β))) := by
  rw [prefactor_norm_sq]
  have hw : 0 < arcWidth principalWidth (N*β) := by
    unfold arcWidth
    positivity [principalWidth_pos]
  have eq : ‖complexWidth (1/N) β‖ = sqrt (arcWidth principalWidth (N*β)) / N := by
    calc
      _ = sqrt (‖complexWidth (1/N) β‖^2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ = _ := by rw [Complex.sq_norm, width_normSq_scaled hN, Real.sqrt_div hw.le, Real.sqrt_sq hN.le]
  rw [eq, ← mul_div_assoc, inv_div]

/-- One coordinate of a Dirichlet arc. Both the prefactor and the
Gaussian localization are uniform in the numerator and real frequency. -/
theorem theta_arc_bound :
    ∃ C > (0 : ℝ), ∀ {q p : ℕ} {r β θ D : ℝ}, 0 < q → (q : ℝ) ≤ r →
      Nat.Coprime p q → |β| ≤ 1 / ((q : ℝ)*r) →
      (∀ j : ℤ, D^2 ≤ r^2 * ((j : ℝ)/(q : ℝ) - θ)^2) →
      ‖gaussianTheta (1/r^2) θ ((((p : ℝ)/q+β : ℝ)) : UnitAddCircle)‖ ≤
        (‖gaussianPrefactor q (complexWidth (1/r^2) β)‖ * sqrt (2*(q : ℝ))*C) *
          exp (-D^2 / (2*arcWidth principalWidth (r^2*β))) := by
  let a := principalWidth
  let η₀ := (a+4)⁻¹
  have hη₀ : 0 < η₀ := by
    dsimp [η₀,a]
    positivity [principalWidth_pos]
  have hs : Summable fun j : ℤ => exp (-(η₀/4)*(j : ℝ)^2) :=
    summable_gaussianWeight _ (by positivity)
  obtain ⟨C, hC, hsum⟩ := gaussian_poisson_sum_bound hη₀ hs
  refine ⟨C,hC,fun {q p r β θ D} hq hqr hcop hβ hD => ?_⟩
  have hqp : 0 < (q : ℝ) := Nat.cast_pos.mpr hq
  have hr : 0 < r := hqp.trans_le hqr
  let : NeZero q := ⟨hq.ne'⟩
  let N := r^2
  let W := arcWidth a (N*β)
  let η := N / ((q : ℝ)^2 * W)
  let t := complexWidth (1/N) β
  have hN : 0 < N := by dsimp [N]; positivity
  have hw : 0 < W := by
    dsimp [W, arcWidth, a]
    positivity [principalWidth_pos]
  have hu : |r^2*β| ≤ r / q := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg r)]
    calc
      _ ≤ r^2 * (1 / ((q : ℝ)*r)) := mul_le_mul_of_nonneg_left hβ (sq_nonneg _)
      _ = _ := by field_simp
  have hη : η₀ ≤ η := (dirichlet_width principalWidth_pos hqp hqr hu).2
  let G (j : ℤ) := modComplete q (p : ZMod q) (j : ZMod q)
  let F (j : ℤ) := dualWeight q t θ j
  have hG (j : ℤ) : ‖G j‖ ≤ sqrt (2*(q : ℝ)) := by
    have h := modComplete_sq_le (ZMod.unitOfCoprime p hcop) (j : ZMod q)
    change ‖G j‖^2 ≤ _ at h
    simpa [Real.sqrt_sq (norm_nonneg (G j))] using Real.sqrt_le_sqrt h
  have hF (j : ℤ) : ‖F j‖ = exp (-η*((j : ℝ)-(q : ℝ)*θ)^2) := by
    change ‖dualWeight q t θ j‖ = _
    rw [dualWeight_norm, show Real.pi*t⁻¹.re = N/W from width_inverse_re hN β]
    congr 1
    dsimp [η]
    field_simp
  have hD' (j : ℤ) : (q : ℝ)^2 * D^2 / N ≤ ((j : ℝ)-(q : ℝ)*θ)^2 := by
    rw [div_le_iff₀ hN]
    have he : ((j : ℝ)-(q : ℝ)*θ)^2 * N =
        (q : ℝ)^2 * (N * ((j : ℝ)/(q : ℝ)-θ)^2) := by
      field_simp
    rw [he]
    exact mul_le_mul_of_nonneg_left (hD j) (sq_nonneg _)
  have hh := hsum G F hη (Real.sqrt_nonneg (2*(q : ℝ))) hD' hG hF
  have hex : -(η/2)*((q : ℝ)^2*D^2/N) = -D^2/(2*W) := by
    dsimp [η]
    field_simp
  rw [hex] at hh
  rw [show (p : ℝ) = ((p : ℤ) : ℝ) by norm_cast, gaussianTheta_eq_gauss_poisson _ _ _ _ _ (one_div_pos.mpr hN),
    norm_mul, Int.cast_natCast]
  have hh' := mul_le_mul_of_nonneg_left hh (norm_nonneg (gaussianPrefactor q t))
  simpa only [G, F, t, W, a, N, mul_assoc] using hh'

end DaviesH2

end

-- DaviesCentralMode
section

namespace DaviesH2

open Real

/-- Remove the central term from a summable Poisson series with a Gaussian
majorant. This estimate is uniform for every shift |x| ≤ 1/2. -/
theorem poisson_central_term_error {η₀ : ℝ} (hη₀ : 0 < η₀)
    (hs : Summable fun j : ℤ => exp (-(η₀/8)*(j : ℝ)^2)) :
    ∃ C ≥ (0 : ℝ), ∀ {η x K : ℝ} (G : ℤ → ℂ), η₀ ≤ η → |x| ≤ 1/2 → 0 ≤ K →
      Summable (fun j => ‖G j‖) →
      (∀ j : ℤ, ‖G j‖ ≤ K * exp (-η*((j : ℝ)-x)^2)) →
      ‖(∑' j, G j) - G 0‖ ≤ K * C * exp (-η/8) := by
  let A (j : ℤ) := exp (-(η₀/8)*(j : ℝ)^2)
  let C := ∑' j, A j
  have hC : 0 ≤ C := tsum_nonneg fun j => (exp_pos _).le
  refine ⟨C, hC, fun {η x K} G hη hx hK hG hbound => ?_⟩
  let F (j : ℤ) := if j = 0 then 0 else G j
  let M (j : ℤ) := (K * exp (-η/8)) * A j
  have hsM : Summable M := hs.mul_left _
  have hM (j : ℤ) : ‖F j‖ ≤ M j := by
    by_cases hj : j=0
    · subst j
      simp only [F, if_true, norm_zero]
      dsimp [M,A]
      positivity
    · simp only [F, if_neg hj]
      calc
        _ ≤ K * exp (-η*((j : ℝ)-x)^2) := hbound j
        _ ≤ K * (exp (-η/8) * A j) :=
          mul_le_mul_of_nonneg_left (poisson_off_center hη₀ hη hx hj) hK
        _ = _ := by simp only [M, mul_assoc]
  have hsF := hsM.of_nonneg_of_le (fun j => norm_nonneg (F j)) hM
  have he : (∑' j, G j) - G 0 = ∑' j, F j := by
    rw [hG.of_norm.tsum_eq_add_tsum_ite 0]
    change G 0 + (∑' j, F j) - G 0 = _
    abel
  rw [he]
  calc
    _ ≤ ∑' j, ‖F j‖ := norm_tsum_le_tsum_norm hsF
    _ ≤ ∑' j, M j := hsF.tsum_le_tsum hM hsM
    _ = _ := by simp only [M, tsum_mul_left, C]; ring

end DaviesH2

end

-- DaviesThetaCore
section

namespace DaviesH2

open Real AddCircle Finset OMA.DaviesTheta OMA.DaviesGauss

/-- Uniform exponential error in the central term for bounded denominators
and bounded scaled arc coordinates. -/
theorem theta_central_approximation {Q U : ℝ} (hQ : 1 ≤ Q) (hU : 0 ≤ U) :
    ∃ C ≥ (0 : ℝ), ∃ c > (0 : ℝ), ∀ {q p : ℕ} [NeZero q] {r β θ : ℝ},
      0 < q → (q : ℝ) ≤ Q → 1 ≤ r → Nat.Coprime p q →
      |r^2*β| ≤ U → |(q : ℝ)*θ| ≤ 1/2 →
      let t := complexWidth (1/r^2) β
      ‖gaussianTheta (1/r^2) θ ((((p : ℝ)/q+β : ℝ)) : UnitAddCircle) -
        gaussianPrefactor q t * (modComplete q (p : ZMod q) 0 * dualWeight q t θ 0)‖ ≤
        ‖gaussianPrefactor q t‖ * (sqrt (2*(q : ℝ))*C) * exp (-c*r^2) := by
  let a := principalWidth
  let η₀ := (Q^2*(a+4*U^2))⁻¹
  have hη₀ : 0 < η₀ := by have := principalWidth_pos; dsimp [η₀,a]; positivity
  have hs : Summable fun j : ℤ => exp (-(η₀/8)*(j : ℝ)^2) :=
    summable_gaussianWeight _ (by positivity)
  obtain ⟨C,hC,hC'⟩ := poisson_central_term_error hη₀ hs
  refine ⟨C,hC,η₀/8,by positivity,fun {q p} _ {r β θ} hq hqQ hr hcop hb hθ => ?_⟩
  dsimp only
  have hqp : 0 < (q : ℝ) := Nat.cast_pos.mpr hq
  have hrp : 0 < r := zero_lt_one.trans_le hr
  let t := complexWidth (1/r^2) β
  let W := arcWidth a (r^2*β)
  let η := r^2/((q : ℝ)^2*W)
  have hW : 0 < W := by have := principalWidth_pos; dsimp [W,arcWidth,a]; positivity
  have hdom : (q : ℝ)^2*W ≤ Q^2*(a+4*U^2) := by
    have hsq : (r^2*β)^2 ≤ U^2 := by
      rw [← sq_abs (r^2*β)]
      exact pow_le_pow_left₀ (abs_nonneg _) hb _
    exact mul_le_mul (pow_le_pow_left₀ hqp.le hqQ _) (by dsimp [W,arcWidth]; linarith)
      hW.le (sq_nonneg _)
  have hlower : η₀*r^2 ≤ η := by
    dsimp only [η₀,η]
    rw [mul_comm _ (r^2), ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hdom
  have hη : η₀ ≤ η := by
    have hr₂ := pow_le_pow_left₀ (show (0 : ℝ) ≤ 1 by norm_num) hr 2
    exact (show η₀ ≤ η₀*r^2 by nlinarith [mul_le_mul_of_nonneg_left hr₂ hη₀.le]).trans hlower
  let G (j : ℤ) := modComplete q (p : ZMod q) (j : ZMod q)
  let F (j : ℤ) := G j * dualWeight q t θ j
  have hG (j : ℤ) : ‖G j‖ ≤ sqrt (2*(q : ℝ)) := by
    have h := modComplete_sq_le (ZMod.unitOfCoprime p hcop) (j : ZMod q)
    change ‖G j‖^2 ≤ _ at h
    simpa only [Real.sqrt_sq (norm_nonneg (G j))] using Real.sqrt_le_sqrt h
  have hnorm (j : ℤ) : ‖F j‖ ≤ sqrt (2*(q : ℝ))*exp (-η*((j : ℝ)-(q : ℝ)*θ)^2) := by
    simp only [F,norm_mul,dualWeight_norm]
    have hE : -(Real.pi*t⁻¹.re)*((j : ℝ)/(q : ℝ)-θ)^2 =
        -η*((j : ℝ)-(q : ℝ)*θ)^2 := by
      rw [show Real.pi*t⁻¹.re = r^2/W from width_inverse_re (sq_pos_of_pos hrp) β]
      dsimp only [η]
      field_simp
    rw [hE]
    exact mul_le_mul_of_nonneg_right (hG j) (by positivity)
  have hsF : Summable fun j => ‖F j‖ := by
    have hDual := dualWeight_summable_norm q t (complexWidth_re_pos (by positivity) β) θ
    exact (hDual.mul_left (sqrt (2*(q : ℝ)))).of_nonneg_of_le (fun j => norm_nonneg _) (fun j => by
      simp only [F,norm_mul]
      exact mul_le_mul_of_nonneg_right (hG j) (norm_nonneg _))
  have h := hC' F hη hθ (sqrt_nonneg _) hsF hnorm
  have he : exp (-η/8) ≤ exp (-(η₀/8)*r^2) := exp_le_exp.mpr (by linarith)
  rw [show (p : ℝ) = ((p : ℤ) : ℝ) by norm_cast,
    gaussianTheta_eq_gauss_poisson _ _ _ _ _ (by positivity), ← mul_sub, norm_mul]
  have hb := h.trans (mul_le_mul_of_nonneg_left he (show 0 ≤ sqrt (2*(q : ℝ))*C by positivity))
  simpa only [F,G,t,Int.cast_natCast,Int.cast_zero,mul_assoc] using
    (mul_le_mul_of_nonneg_left hb (norm_nonneg (gaussianPrefactor q t)))

end DaviesH2

end

-- DaviesCoreProductError
section

namespace DaviesH2

open Finset

/-- A uniform finite-product error bound. The lossy power B^n avoids a
special case at n=0 and suffices for the exponentially small arc error. -/
theorem norm_product_sub_le {ι : Type*} (s : Finset ι) {f g : ι → ℂ} {B E : ℝ}
    (hB : 1 ≤ B) (hE : 0 ≤ E)
    (hf : ∀ i ∈ s, ‖f i‖ ≤ B) (hg : ∀ i ∈ s, ‖g i‖ ≤ B)
    (he : ∀ i ∈ s, ‖f i - g i‖ ≤ E) :
    ‖(∏ i ∈ s, f i) - ∏ i ∈ s, g i‖ ≤ (s.card : ℝ)*B^s.card*E := by
  classical
  have hB₀ : 0 ≤ B := zero_le_one.trans hB
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
      have hmem : ∀ j ∈ s, j ∈ insert i s := fun j hj => Finset.mem_insert_of_mem hj
      have hfi := hf i (Finset.mem_insert_self _ _)
      have hei := he i (Finset.mem_insert_self _ _)
      have hgs : ‖∏ j ∈ s, g j‖ ≤ B^s.card := by
        rw [norm_prod, ← Finset.prod_const]
        exact Finset.prod_le_prod (fun j _ => norm_nonneg _) (fun j hj => hg j (hmem j hj))
      have hs := ih (fun j hj => hf j (hmem j hj)) (fun j hj => hg j (hmem j hj))
        (fun j hj => he j (hmem j hj))
      rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.card_insert_of_notMem hi]
      have hsplit : f i * (∏ j ∈ s, f j) - g i * (∏ j ∈ s, g j) =
          f i * ((∏ j ∈ s, f j) - ∏ j ∈ s, g j) + (f i - g i)*(∏ j ∈ s, g j) := by ring
      rw [hsplit]
      calc
        _ ≤ ‖f i * ((∏ j ∈ s, f j) - ∏ j ∈ s, g j)‖ +
            ‖(f i - g i)*(∏ j ∈ s, g j)‖ := norm_add_le _ _
        _ ≤ B*((s.card : ℝ)*B^s.card*E) + E*B^s.card := by
          rw [norm_mul, norm_mul]
          exact add_le_add (mul_le_mul hfi hs (norm_nonneg _) (by positivity))
            (mul_le_mul hei hgs (norm_nonneg _) hE)
        _ ≤ (↑(s.card+1) : ℝ)*B^(s.card+1)*E := by
          push_cast
          rw [pow_succ]
          nlinarith only [mul_le_mul_of_nonneg_right hB (show 0 ≤ E*B^s.card by positivity)]

end DaviesH2

end

-- DaviesUniformCore
section

namespace DaviesH2

open Real AddCircle Finset OMA.DaviesTheta OMA.DaviesGauss

private theorem normalized_prefactor_le {q : ℕ} (hq : 0 < q) {r : ℝ} (hr : 0 < r) (β : ℝ) :
    ‖gaussianPrefactor q (complexWidth (1/r^2) β)‖ / r ≤ sqrt ((sqrt principalWidth)⁻¹) := by
  let w := arcWidth principalWidth (r^2*β)
  have ha := principalWidth_pos
  have hw : principalWidth ≤ w := by dsimp [w, arcWidth]; nlinarith [sq_nonneg (r^2*β)]
  have hw₀ : 0 < w := ha.trans_le hw
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  apply (sq_le_sq₀ (by positivity) (sqrt_nonneg _)).1
  rw [div_pow, theta_prefactor_scaled (sq_pos_of_pos hr), Real.sq_sqrt (by positivity)]
  calc
    _ = ((q : ℝ)^2 * sqrt w)⁻¹ := by dsimp [w]; field_simp
    _ ≤ (sqrt principalWidth)⁻¹ := by
      apply inv_anti₀ (sqrt_pos.mpr ha)
      calc
        _ ≤ sqrt w := sqrt_le_sqrt hw
        _ ≤ _ := le_mul_of_one_le_left (sqrt_nonneg _) (one_le_pow₀ hq')

/-- Both products are scaled by one factor of r per coordinate. Their
difference on a core arc is bounded by a common exponential in r². -/
theorem normalized_theta_core_error {d : ℕ} {Q U : ℝ} (hQ : 1 ≤ Q) (hU : 0 ≤ U) :
    ∃ C ≥ (0 : ℝ), ∃ c > (0 : ℝ), ∀ {q p : ℕ} [NeZero q] {r β : ℝ} (θ : Fin d → ℝ),
      0 < q → (q : ℝ) ≤ Q → 1 ≤ r → (q : ℝ) ≤ r → Nat.Coprime p q →
      |β| ≤ 1/((q : ℝ)*r) → |r^2*β| ≤ U → (∀ i, |(q : ℝ)*θ i| ≤ 1/2) →
      let t := complexWidth (1/r^2) β
      ‖(∏ i, gaussianTheta (1/r^2) (θ i) ((((p : ℝ)/q+β : ℝ)) : UnitAddCircle) / (r : ℂ)) -
        (∏ i, (gaussianPrefactor q t *
          (modComplete q (p : ZMod q) 0 * dualWeight q t (θ i) 0)) / (r : ℂ))‖ ≤
        C * exp (-c*r^2) := by
  obtain ⟨K, hK, htheta⟩ := theta_arc_bound
  obtain ⟨C₀, hC₀, c, hc, hcentral⟩ := theta_central_approximation hQ hU
  let M := sqrt ((sqrt principalWidth)⁻¹)
  let S := sqrt (2*Q)
  let B := 1 + M*S*(1+K)
  let A := M*S*C₀
  have hM : 0 ≤ M := sqrt_nonneg _
  have hS : 0 ≤ S := sqrt_nonneg _
  have hB : 1 ≤ B := by dsimp [B]; nlinarith [mul_nonneg (mul_nonneg hM hS) (show 0 ≤ 1+K by linarith)]
  have hA : 0 ≤ A := by dsimp [A]; exact mul_nonneg (mul_nonneg hM hS) hC₀
  refine ⟨(d : ℝ)*B^d*A, by positivity, c, hc,
    fun {q p} _ {r β} θ hq hqQ hr hqr hcp hβ hu hθ => ?_⟩
  dsimp only
  have hr₀ : 0 < r := zero_lt_one.trans_le hr
  let t := complexWidth (1/r^2) β
  let P := gaussianPrefactor q t
  let G := modComplete q (p : ZMod q) 0
  let f (i : Fin d) := gaussianTheta (1/r^2) (θ i) ((((p : ℝ)/q+β : ℝ)) : UnitAddCircle)
  let g (i : Fin d) := P * (G * dualWeight q t (θ i) 0)
  have hP : ‖P‖/r ≤ M := normalized_prefactor_le hq hr₀ β
  have hq₂ : sqrt (2*(q : ℝ)) ≤ S := sqrt_le_sqrt (by linarith)
  have hq₀ : 0 ≤ sqrt (2*(q : ℝ)) := sqrt_nonneg _
  have hQG : ‖G‖ ≤ sqrt (2*(q : ℝ)) := by
    have hh := modComplete_sq_le (ZMod.unitOfCoprime p hcp) (0 : ZMod q)
    change ‖G‖^2 ≤ _ at hh
    simpa only [Real.sqrt_sq (norm_nonneg G)] using Real.sqrt_le_sqrt hh
  have hbound (x : ℂ) {K₀ : ℝ} (hK₀ : 0 ≤ K₀) (hx : ‖x‖ ≤ ‖P‖*sqrt (2*(q : ℝ))*K₀) :
      ‖x / (r : ℂ)‖ ≤ M*S*K₀ := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr₀.le]
    calc
      _ ≤ (‖P‖*sqrt (2*(q : ℝ))*K₀)/r := div_le_div_of_nonneg_right hx hr₀.le
      _ = (‖P‖/r)*sqrt (2*(q : ℝ))*K₀ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul hP hq₂ hq₀ hM) hK₀
  have hf (i : Fin d) : ‖f i / (r : ℂ)‖ ≤ B := by
    have hh : ‖f i‖ ≤ ‖P‖*sqrt (2*(q : ℝ))*K := by
      simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0),neg_zero,zero_div,Real.exp_zero,mul_one]
        using htheta (D := 0) (θ := θ i) hq hqr hcp hβ (fun j => by simpa using mul_nonneg (sq_nonneg r) (sq_nonneg ((j : ℝ)/(q : ℝ)-θ i)))
    exact (hbound _ hK.le hh).trans (by dsimp [B]; nlinarith [mul_nonneg hM hS])
  have hg (i : Fin d) : ‖g i / (r : ℂ)‖ ≤ B := by
    have hW : ‖dualWeight q t (θ i) 0‖ ≤ 1 := by
      rw [dualWeight_norm]
      exact exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by
        rw [show Real.pi*t⁻¹.re = r^2/arcWidth principalWidth (r^2*β) from
          width_inverse_re (sq_pos_of_pos hr₀) β]
        have h := principalWidth_pos
        unfold arcWidth
        exact neg_nonpos.mpr (div_nonneg (sq_nonneg _) (by positivity))) (sq_nonneg _))
    have hh : ‖g i‖ ≤ ‖P‖*sqrt (2*(q : ℝ))*1 := by
      simp only [g,norm_mul,mul_one]
      exact mul_le_mul_of_nonneg_left ((mul_le_of_le_one_right (norm_nonneg _) hW).trans hQG)
        (norm_nonneg _)
    exact (hbound _ zero_le_one hh).trans (by dsimp [B]; nlinarith [mul_nonneg (mul_nonneg hM hS) hK.le])
  have he (i : Fin d) : ‖f i/(r : ℂ) - g i/(r : ℂ)‖ ≤ A*exp (-c*r^2) := by
    rw [← sub_div]
    have hh := hcentral hq hqQ hr hcp hu (hθ i)
    have hb := hbound _ (mul_nonneg hC₀ (exp_pos _).le) (show
        ‖f i-g i‖ ≤ ‖P‖*sqrt (2*(q : ℝ))*(C₀*exp (-c*r^2)) by
      simpa only [f,g,P,t,G,mul_assoc] using hh)
    simpa only [A, mul_assoc] using hb
  have hh := norm_product_sub_le (Finset.univ : Finset (Fin d)) hB
    (mul_nonneg hA (exp_pos _).le) (fun i _ => hf i) (fun i _ => hg i) (fun i _ => he i)
  simpa only [f,g,P,t,G,Finset.card_univ,Fintype.card_fin,mul_assoc] using hh

end DaviesH2

end

-- DaviesFullThetaArc
section

namespace DaviesH2

open Real AddCircle Finset OMA.DaviesTheta

/-- Full-shell Gaussian theta product on a reduced Dirichlet arc. -/
theorem full_theta_arc_bound {h : ℕ} (hh : 4 ≤ h) :
    ∃ C > (0 : ℝ), ∀ {q p : ℕ} {r β D : ℝ} (θ : Fin (2*h) → ℝ),
      0 < q → (q : ℝ) ≤ r → Nat.Coprime p q → |β| ≤ 1 / ((q : ℝ)*r) →
      (∀ z : Fin (2*h) → ℤ, ((2*h : ℕ) : ℝ)*D^2 ≤
        ∑ j, r^2 * ((z j : ℝ)/(q : ℝ)-θ j)^2) →
      (∏ j, ‖gaussianTheta (1/r^2) (θ j) ((((p : ℝ)/q+β : ℝ)) : UnitAddCircle)‖) ≤
        (C*(r^2)^h/(q : ℝ)^4) * arcEnvelope principalWidth D (r^2*β) := by
  obtain ⟨K, hK, hθ⟩ := theta_arc_bound
  let L := 2*K^2
  let C := L^h / (sqrt principalWidth)^(h-2)
  have ha := principalWidth_pos
  have hC : 0 < C := by dsimp [C,L]; positivity
  refine ⟨C, hC, fun {q p r β D} θ hq hqr hcp hβ hD => ?_⟩
  have hq1 : 1 ≤ (q : ℝ) := by exact_mod_cast hq
  have hqp : 0 < (q : ℝ) := Nat.cast_pos.mpr hq
  have hr : 0 < r := hqp.trans_le hqr
  let N := r^2
  let w := arcWidth principalWidth (N*β)
  let B := ‖gaussianPrefactor q (complexWidth (1/N) β)‖ * sqrt (2*(q : ℝ))*K
  let f (i : Fin (2*h)) := ‖gaussianTheta (1/N) (θ i)
    ((((p : ℝ)/q+β : ℝ)) : UnitAddCircle)‖
  have hN : 0 < N := by dsimp [N]; positivity
  have hw : principalWidth ≤ w := by dsimp [w,arcWidth]; nlinarith [sq_nonneg (N*β)]
  have hwp : 0 < w := ha.trans_le hw
  have hd : 0 < 2*h := by omega
  have hd' : (0 : ℝ) < ((2*h : ℕ) : ℝ) := by exact_mod_cast hd
  have hB₀ (i : Fin (2*h)) : f i ≤ B := by
    simpa only [f, B, N, zero_pow (by decide : (2 : ℕ) ≠ 0), neg_zero, zero_div, Real.exp_zero, mul_one] using
      (hθ (D := 0) hq hqr hcp hβ (θ := θ i) (fun j => by simpa using mul_nonneg (sq_nonneg r) (sq_nonneg ((j : ℝ)/(q : ℝ)-θ i))))
  have hD' (z : Fin (2*h) → ℤ) : (((2*h : ℕ) : ℝ)*D^2/N) ≤
      ∑ j, ((z j : ℝ)/(q : ℝ)-θ j)^2 := by
    rw [div_le_iff₀ hN, mul_comm _ N, Finset.mul_sum]
    exact hD z
  obtain ⟨i, hi⟩ := exists_coordinate_away hd θ hD'
  have hi' (j : ℤ) : D^2 ≤ N * ((j : ℝ)/(q : ℝ)-θ i)^2 := by
    specialize hi j
    have he : ((((2*h : ℕ) : ℝ)*D^2)/N)/((2*h : ℕ) : ℝ) = D^2/N := by field_simp
    rw [he, div_le_iff₀ hN, mul_comm] at hi
    exact hi
  have hprod : (∏ j, f j) ≤ B^(2*h) * exp (-D^2/(2*w)) :=
    product_le_localized (fun _ => norm_nonneg _) hB₀ i
      (hθ (θ := θ i) hq hqr hcp hβ hi')
  have hb : B^2 ≤ L*N / ((q : ℝ)*sqrt w) := by
    dsimp only [B, L]
    rw [mul_pow, mul_pow, theta_prefactor_scaled hN, Real.sq_sqrt (by positivity)]
    change _ ≤ 2*K^2*N / ((q : ℝ)*sqrt (arcWidth principalWidth (N*β)))
    apply le_of_eq
    field_simp
  have hp := shell_arc_prefactor hh ha hq1 hN.le hw (by dsimp [L]; positivity) hb
  calc
    _ ≤ B^(2*h)*exp (-D^2/(2*w)) := hprod
    _ ≤ (C*N^h / ((q : ℝ)^4*w))*exp (-D^2/(2*w)) :=
      mul_le_mul_of_nonneg_right hp (by positivity)
    _ = _ := by
      unfold arcEnvelope
      dsimp only [w,N]
      ring

end DaviesH2

end

-- DaviesReducedArc
section

namespace DaviesH2

/-- For 0 ≤ x ≤ 1 and r > 1 the Dirichlet arcs need at most q + 1
numerators for each positive denominator q. The endpoints are included. -/
theorem reduced_arc_cover {x r : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hr : 1 < r) :
    ∃ q ∈ Finset.Icc 1 ⌊r⌋₊, ∃ p ∈ Finset.range (q + 1),
      Nat.Coprime p q ∧ |x - (p : ℝ) / (q : ℝ)| ≤ 1 / ((q : ℝ) * r) := by
  obtain ⟨z, hz, hden⟩ := Real.exists_rat_abs_sub_le_and_den_le x (Nat.floor_pos.mpr hr.le)
  have hq : 0 < (z.den : ℝ) := Nat.cast_pos.mpr z.pos
  have hr0 : 0 < r := zero_lt_one.trans hr
  have h := hz.trans (show 1 / ((↑⌊r⌋₊ + 1) * (z.den : ℝ)) ≤ 1 / ((z.den : ℝ) * r) from by
    rw [mul_comm _ r]
    apply div_le_div_of_nonneg_left zero_le_one (mul_pos hr0 hq)
    exact mul_le_mul_of_nonneg_right (Nat.lt_floor_add_one r).le hq.le)
  rw [Rat.cast_def] at h
  have hnum : |(z.den : ℝ) * x - (z.num : ℝ)| ≤ 1 / r := by
    have he : (z.den : ℝ) * (x - (z.num : ℝ) / (z.den : ℝ)) =
        (z.den : ℝ) * x - (z.num : ℝ) := by field_simp
    rw [← he, abs_mul, abs_of_pos hq]
    calc
      _ ≤ (z.den : ℝ) * (1 / ((z.den : ℝ) * r)) := mul_le_mul_of_nonneg_left h hq.le
      _ = _ := by field_simp
  have hlt : 1 / r < 1 := (div_lt_iff₀ hr0).2 (by simpa)
  have hnum0 : 0 ≤ z.num := by
    have hlt' : -1 < (z.num : ℝ) := by
      linarith [(abs_lt.mp (hnum.trans_lt hlt)).2, mul_nonneg hq.le hx0]
    have : (-1 : ℤ) < z.num := by exact_mod_cast hlt'
    omega
  have hnq : z.num ≤ (z.den : ℤ) := by
    have hlt' : (z.num : ℝ) < (z.den : ℝ) + 1 := by
      linarith [(abs_lt.mp (hnum.trans_lt hlt)).1, mul_le_mul_of_nonneg_left hx1 hq.le]
    have : z.num < (z.den : ℤ) + 1 := by exact_mod_cast hlt'
    omega
  let p := z.num.toNat
  have hp : (p : ℤ) = z.num := Int.toNat_of_nonneg hnum0
  have hpq : p ≤ z.den := by
    exact_mod_cast (hp.trans_le hnq)
  have habs : z.num.natAbs = p := by exact_mod_cast ((Int.natAbs_of_nonneg hnum0).trans hp.symm)
  refine ⟨z.den, Finset.mem_Icc.mpr ⟨z.pos, hden⟩, p, Finset.mem_range.mpr (by omega), ?_, ?_⟩
  · simpa only [habs] using z.reduced
  · have he : (p : ℝ) = (z.num : ℝ) := by exact_mod_cast hp
    simpa only [he] using h

end DaviesH2

end

-- DaviesMinorArc
section

namespace DaviesH2

open MeasureTheory Set

noncomputable def denominatorWeight (q : ℕ) : ℝ := ((q : ℝ) + 1) / (q : ℝ)^4

theorem denominatorWeight_nonneg (q : ℕ) : 0 ≤ denominatorWeight q := by
  unfold denominatorWeight
  positivity

theorem summable_denominatorWeight : Summable denominatorWeight := by
  have h : Summable fun q : ℕ => 2 * ((q : ℝ)^3)⁻¹ :=
    (Real.summable_nat_pow_inv.mpr (by decide : 1 < (3 : ℕ))).mul_left 2
  refine h.of_nonneg_of_le denominatorWeight_nonneg fun q => ?_
  cases q with
  | zero => simp [denominatorWeight]
  | succ q =>
    have hq : (1 : ℝ) ≤ (q+1 : ℕ) := by exact_mod_cast Nat.succ_pos q
    have hq0 : (0 : ℝ) < (q+1 : ℕ) := zero_lt_one.trans_le hq
    unfold denominatorWeight
    rw [← div_eq_mul_inv]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    push_cast at *
    nlinarith only [mul_nonneg (sub_nonneg.mpr hq) (show 0 ≤ ((q : ℝ)+1)^3 by positivity)]

private theorem integral_rescaled_arc {a N : ℝ} (ha : 0 < a) (hN : 0 < N)
    (D c K : ℝ) :
    Integrable (fun x : ℝ => (N*K) * arcEnvelope a D (N*(x-c))) ∧
    (∫ x : ℝ, (N*K) * arcEnvelope a D (N*(x-c))) = K * ∫ u, arcEnvelope a D u := by
  have h := (arcEnvelope_integrable ha D).comp_mul_left' hN.ne'
  refine ⟨?_, ?_⟩
  · have hc := (measurePreserving_add_right (volume : Measure ℝ) (-c)).integrable_comp_of_integrable h
    simpa only [Function.comp_apply, sub_eq_add_neg] using hc.const_mul (N*K)
  · rw [integral_const_mul]
    have he : (∫ x : ℝ, arcEnvelope a D (N*(x-c))) =
        ∫ x : ℝ, arcEnvelope a D (N*x) := by
      simpa only [sub_eq_add_neg] using
        (integral_add_right_eq_self (fun x : ℝ => arcEnvelope a D (N*x)) (-c))
    rw [he, Measure.integral_comp_mul_left, abs_of_pos (inv_pos.mpr hN), smul_eq_mul]
    field_simp

/-- Integrate the localized envelope over the Dirichlet cover. Values on
overlaps can be counted repeatedly since all majorants are nonnegative. -/
theorem minor_arc_integral_small {a C ε : ℝ} (ha : 0 < a) (hC : 0 < C) (hε : 0 < ε) :
    ∃ Q : ℕ, ∃ R > (0 : ℝ), ∀ (r N : ℝ) (f : ℝ → ℂ) (D : ℕ → ℝ),
      1 < r → 0 < N → IntegrableOn f (Icc 0 1) →
      (∀ q ≤ Q, R ≤ |D q|) →
      (∀ q ∈ Finset.Icc 1 ⌊r⌋₊, ∀ p ∈ Finset.range (q+1), Nat.Coprime p q →
        ∀ x ∈ Icc (0 : ℝ) 1, |x - (p : ℝ) / (q : ℝ)| ≤ 1 / ((q : ℝ)*r) →
          ‖f x‖ ≤ (N*(C/(q : ℝ)^4)) * arcEnvelope a (D q) (N*(x - (p : ℝ)/(q : ℝ)))) →
      ‖∫ x in Icc (0 : ℝ) 1, f x‖ < ε := by
  classical
  obtain ⟨Q, R, hR, hQR⟩ := weighted_arc_integral_small ha summable_denominatorWeight
    denominatorWeight_nonneg (div_pos hε hC)
  refine ⟨Q, R, hR, fun r N f D hr hN hf hD hbound => ?_⟩
  let s := Finset.Icc 1 ⌊r⌋₊
  let t := s.sigma (fun q => Finset.range (q+1))
  let c (j : Sigma fun _ : ℕ => ℕ) := (j.2 : ℝ) / (j.1 : ℝ)
  let arc (j : Sigma fun _ : ℕ => ℕ) : Set ℝ :=
    {x | Nat.Coprime j.2 j.1 ∧ |x - c j| ≤ 1 / ((j.1 : ℝ)*r)}
  let g (j : Sigma fun _ : ℕ => ℕ) (x : ℝ) :=
    (N*(C/(j.1 : ℝ)^4)) * arcEnvelope a (D j.1) (N*(x-c j))
  have hInt j := integral_rescaled_arc ha hN (D j.1) (c j) (C/(j.1 : ℝ)^4)
  have hle : ‖∫ x in Icc (0 : ℝ) 1, f x‖ ≤ ∑ j ∈ t, ∫ x, g j x := by
    refine norm_integral_le_sum_of_cover (arc := arc) (s := t) (g := g) measurableSet_Icc hf ?_ (fun j _ => (hInt j).1) ?_ ?_
    · intro x hx
      obtain ⟨q, hq, p, hp, hcp, hxp⟩ := reduced_arc_cover hx.1 hx.2 hr
      exact ⟨⟨q,p⟩, Finset.mem_sigma.mpr ⟨hq,hp⟩, ⟨hcp,hxp⟩⟩
    · intro j _ x
      exact mul_nonneg (by positivity) (arcEnvelope_nonneg ha _ _)
    · intro j hj x hx hxa
      obtain ⟨hq,hp⟩ := Finset.mem_sigma.mp hj
      exact hbound j.1 hq j.2 hp hxa.1 x hx hxa.2
  have he : (∑ j ∈ t, ∫ x, g j x) =
      C * ∑ q ∈ s, denominatorWeight q * (∫ u, arcEnvelope a (D q) u) := by
    simp only [t, Finset.sum_sigma, show ∀ j, (∫ x, g j x) =
      C/(j.1 : ℝ)^4 * (∫ u, arcEnvelope a (D j.1) u) from fun j => (hInt j).2,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro q _
    unfold denominatorWeight
    push_cast
    ring
  rw [he] at hle
  exact hle.trans_lt (by
    have h := mul_lt_mul_of_pos_left (hQR s D hD) hC
    rwa [mul_div_cancel₀ _ hC.ne'] at h)

end DaviesH2

end

-- DaviesShellCoefficient
section



namespace DaviesH2

theorem summable_norm_vector_product {I : Type*} {n : ℕ} (w : Fin n → I → ℂ)
    (hw : ∀ i, Summable fun k => ‖w i k‖) :
    Summable (fun v : Fin n → I => ‖∏ i, w i (v i)‖) := by
  induction n with
  | zero =>
    let : Unique (Fin 0 → I) := ⟨⟨Fin.elim0⟩, fun v => funext fun i => Fin.elim0 i⟩
    exact summable_of_hasFiniteSupport (Set.toFinite _)
  | succ n ih =>
    let tail : Fin n → I → ℂ := fun i => w i.succ
    have hs : Summable fun v : Fin n → I => ‖∏ i, tail i (v i)‖ :=
      ih tail (fun i => hw i.succ)
    let pair : (I × (Fin n → I)) ≃ (Fin (n + 1) → I) :=
      Fin.consEquiv (fun _ : Fin (n + 1) => I)
    have hm : Summable fun p : I × (Fin n → I) => ‖w 0 p.1 * ∏ i, tail i (p.2 i)‖ :=
      Summable.mul_norm (f := w 0) (g := fun v : Fin n → I => ∏ i, tail i (v i)) (hw 0) hs
    refine (hm.comp_injective pair.symm.injective).congr fun v => ?_
    rw [Fin.prod_univ_succ]
    rfl

theorem product_tsum_eq_vector_tsum {I : Type*} {n : ℕ} (w : Fin n → I → ℂ)
    (hw : ∀ i, Summable fun k => ‖w i k‖) :
    (∏ i, ∑' k, w i k) = ∑' v : Fin n → I, ∏ i, w i (v i) := by
  induction n with
  | zero =>
    let : Unique (Fin 0 → I) := ⟨⟨Fin.elim0⟩, fun v => funext fun i => Fin.elim0 i⟩
    simp
  | succ n ih =>
    let tail : Fin n → I → ℂ := fun i => w i.succ
    let pair : (I × (Fin n → I)) ≃ (Fin (n + 1) → I) :=
      Fin.consEquiv (fun _ : Fin (n + 1) => I)
    rw [Fin.prod_univ_succ]
    change (∑' k, w 0 k) * (∏ i, ∑' k, tail i k) = _
    rw [ih tail (fun i => hw i.succ),
      tsum_mul_tsum_of_summable_norm (hw 0) (summable_norm_vector_product tail (fun i => hw i.succ)),
      ← pair.tsum_eq (fun v => ∏ i, w i (v i))]
    apply tsum_congr
    intro p
    rw [Fin.prod_univ_succ]
    rfl

open AddCircle MeasureTheory Finset

-- The coefficient interchange is adapted from the Davies R1.H3.R1.H2 leaf.
private theorem coefficient_of_mode_series {I : Type*} [Countable I] (k : I → ℤ) (w : I → ℂ)
    (hw : Summable (fun x => ‖w x‖)) (N : ℤ) :
    fourierCoeff (fun α : UnitAddCircle => ∑' x : I, w x * fourier (k x) α) N =
      ∑' x : I, if k x = N then w x else 0 := by
  classical
  let F (x : I) (α : UnitAddCircle) := fourier (-N) α * (w x * fourier (k x) α)
  have integ (x : I) : Integrable (F x) haarAddCircle :=
    ((fourier (-N)).continuous.mul (continuous_const.mul (fourier (k x)).continuous)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have norms (x : I) : ∫ α : UnitAddCircle, ‖F x α‖ ∂haarAddCircle = ‖w x‖ := by
    simp [F, fourier_apply, Circle.norm_coe]
  have int_norm : Summable (fun x : I => ∫ α : UnitAddCircle, ‖F x α‖ ∂haarAddCircle) := by
    simpa only [norms] using hw
  have each (x : I) : (∫ α : UnitAddCircle, F x α ∂haarAddCircle) = if k x = N then w x else 0 := by
    change fourierCoeff (fun α : UnitAddCircle => w x * fourier (k x) α) N = _
    rw [fourierCoeff.const_mul, fourierCoeff_fourier]
    by_cases h : k x = N <;> simp [h]
  unfold fourierCoeff
  simp only [smul_eq_mul, ← tsum_mul_left]
  change (∫ α : UnitAddCircle, ∑' x : I, F x α ∂haarAddCircle) = _
  rw [← integral_tsum_of_summable_integral_norm integ int_norm]
  simp only [each]

private theorem product_modes {J : Type*} (s : Finset J) (k : J → ℤ) (α : UnitAddCircle) :
    (∏ j ∈ s, fourier (k j) α) = fourier (∑ j ∈ s, k j) α := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
      simp only [Finset.prod_insert hj, Finset.sum_insert hj, ih, fourier_add]

theorem coefficient_of_vector_modes {d : ℕ} (w : Fin d → ℤ → ℂ)
    (hw : ∀ i, Summable fun k => ‖w i k‖) (N : ℤ) :
    fourierCoeff (fun α : UnitAddCircle =>
      ∏ i, ∑' k : ℤ, w i k * fourier (k^2) α) N =
      ∑' x : Fin d → ℤ, if (∑ j, x j ^ 2) = N then ∏ i, w i (x i) else 0 := by
  let A (x : Fin d → ℤ) := ∏ i, w i (x i)
  have expand : (fun α : UnitAddCircle => ∏ i, ∑' k : ℤ, w i k * fourier (k^2) α) =
      fun α : UnitAddCircle => ∑' x : Fin d → ℤ, A x * fourier (∑ j, x j ^ 2) α := by
    funext α
    rw [product_tsum_eq_vector_tsum _ (fun i => by
      simpa only [norm_mul, fourier_apply, Circle.norm_coe, mul_one] using hw i)]
    apply tsum_congr
    intro x
    rw [Finset.prod_mul_distrib, product_modes]
  rw [expand, coefficient_of_mode_series _ _ (summable_norm_vector_product w hw)]

end DaviesH2

end

-- DaviesShellFar
section

namespace DaviesH2

open MeasureTheory Set AddCircle Finset OMA.DaviesTheta

/-- The whole integer sphere of squared radius N. -/
theorem shell_finite (d N : ℕ) :
    {z : Fin d → ℤ | ∑ j, z j ^ 2 = (N : ℤ)}.Finite := by
  apply (Set.Finite.pi' (fun _ : Fin d => Set.finite_Icc (-(N : ℤ)) (N : ℤ))).subset
  intro z hz j
  change (∑ j, z j^2) = (N : ℤ) at hz
  have hk : z j ^ 2 ≤ (N : ℤ) := by
    rw [← hz]
    exact Finset.single_le_sum (fun i _ => sq_nonneg (z i)) (Finset.mem_univ j)
  have habs : |z j| ≤ (N : ℤ) := by
    by_contra! hb
    have hb' : (N : ℤ)+1 ≤ |z j| := by omega
    have hsq := pow_le_pow_left₀ (show (0 : ℤ) ≤ (N : ℤ)+1 by omega) hb' 2
    rw [sq_abs] at hsq
    nlinarith only [hk, hsq, sq_nonneg (N : ℤ), show (0 : ℤ) ≤ N by omega]
  exact abs_le.mp habs


noncomputable def fullShell (d N : ℕ) : Finset (Fin d → ℤ) :=
  (shell_finite d N).toFinset

@[simp] theorem mem_fullShell {d N : ℕ} (z : Fin d → ℤ) :
    z ∈ fullShell d N ↔ ∑ j, z j^2 = (N : ℤ) :=
  Set.Finite.mem_toFinset _

noncomputable def fullShellSum {d : ℕ} (N : ℕ) (θ : Fin d → ℝ) : ℂ :=
  ∑ z ∈ fullShell d N, ∏ j, linearWeight (θ j) (z j)

noncomputable def fullShellIntegrand {d : ℕ} (N : ℕ) (θ : Fin d → ℝ) (x : ℝ) : ℂ :=
  fourier (-(N : ℤ)) (x : UnitAddCircle) *
    (∏ j, gaussianTheta (1/(N : ℝ)) (θ j) (x : UnitAddCircle))

theorem fullShellIntegrand_continuous {d N : ℕ} (hN : 0 < N) (θ : Fin d → ℝ) :
    Continuous (fullShellIntegrand N θ) := by
  have hc := AddCircle.continuous_mk' (1:ℝ)
  apply ((map_continuous (fourier (-(N : ℤ)))).comp hc).mul
  refine continuous_finsetProd _ fun j _ => ?_
  exact (OMA.DaviesAssembly.gaussianTheta_continuous _ _ (by positivity)).comp hc

theorem integral_fullShellIntegrand {d N : ℕ} (hN : 0 < N) (θ : Fin d → ℝ) :
    (∫ x in Icc (0 : ℝ) 1, fullShellIntegrand N θ x) =
      Complex.exp (-1) * fullShellSum N θ := by
  let ρ : ℝ := 1 / (N : ℝ)
  let G (z : Fin d → ℤ) := if (∑ j, z j^2) = (N : ℤ)
    then ∏ j, gaussianAmplitude ρ (θ j) (z j) else 0
  have h := coefficient_of_vector_modes (fun i => gaussianAmplitude ρ (θ i))
    (fun i => by simpa only [gaussianAmplitude_norm] using
      summable_gaussianWeight ρ (by positivity)) (N : ℤ)
  change fourierCoeff (fun α : UnitAddCircle => ∏ j, gaussianTheta ρ (θ j) α) (N : ℤ) =
    ∑' z, G z at h
  rw [fourierCoeff_eq_intervalIntegral _ _ 0] at h
  have hreal : (∫ x in Icc (0 : ℝ) 1, fullShellIntegrand N θ x) = ∑' z, G z := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    simpa only [fullShellIntegrand, ρ, zero_add, div_one, one_smul, smul_eq_mul] using h
  rw [hreal, tsum_eq_sum (s := fullShell d N) (fun z hz => by
    have hh : (∑ j, z j^2) ≠ (N : ℤ) := (not_congr (mem_fullShell z)).mp hz
    simp [G,hh])]
  unfold fullShellSum
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z hz
  have hz' := (mem_fullShell z).1 hz
  simp only [G, hz', if_true, gaussianAmplitude, Finset.prod_mul_distrib]
  congr 1
  simp only [gaussianWeight, Complex.ofReal_exp, ← Complex.exp_sum]
  apply congrArg Complex.exp
  push_cast
  rw [← Finset.mul_sum]
  have hh : (∑ i, (z i : ℂ)^2) = (N : ℂ) := by exact_mod_cast hz'
  rw [hh]
  have hn : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  dsimp [ρ]
  push_cast
  field_simp

/-- A uniform far-frequency estimate at every shell of positive size
relative to N^(h−1). The grid separation is required at bounded denominators. -/
theorem fullShell_normalized_far {h : ℕ} (hh : 4 ≤ h) {κ ε : ℝ}
    (hκ : 0 < κ) (hε : 0 < ε) :
    ∃ Q : ℕ, ∃ R > (0 : ℝ), ∀ N : ℕ, 2 ≤ N →
      κ * (N : ℝ)^(h-1) ≤ (fullShell (2*h) N).card →
      ∀ θ : Fin (2*h) → ℝ,
        (∀ q ≤ Q, 0 < q → ∀ z : Fin (2*h) → ℤ,
          ((2*h : ℕ) : ℝ)*R^2 ≤ ∑ j, (N : ℝ)*((z j : ℝ)/(q : ℝ)-θ j)^2) →
        ‖fullShellSum N θ‖ < ε * (fullShell (2*h) N).card := by
  obtain ⟨C, hC, hθ⟩ := full_theta_arc_bound hh
  obtain ⟨Q, R, hR, hArc⟩ := minor_arc_integral_small principalWidth_pos hC
    (show 0 < Real.exp (-1) * (ε * κ) by positivity)
  refine ⟨Q,R,hR,fun N hN hcard θ hfar => ?_⟩
  let ν : ℝ := (N : ℝ)
  let r := Real.sqrt ν
  let D (q : ℕ) := if q ≤ Q then R else 0
  let f (x : ℝ) := ((ν^(h-1) : ℝ) : ℂ)⁻¹ * fullShellIntegrand N θ x
  have hn : 0 < N := by omega
  have hn' : 0 < ν := Nat.cast_pos.mpr hn
  have hr : 1 < r := Real.lt_sqrt_of_sq_lt (by
    have : (2 : ℝ) ≤ ν := by change (2 : ℝ) ≤ (N : ℝ); exact_mod_cast hN
    linarith)
  have hrsq : r^2 = ν := Real.sq_sqrt hn'.le
  have hf : IntegrableOn f (Icc 0 1) :=
    (((fullShellIntegrand_continuous hn θ).const_mul _).continuousOn.integrableOn_compact isCompact_Icc)
  have hpoint : ∀ q ∈ Finset.Icc 1 ⌊r⌋₊, ∀ p ∈ Finset.range (q+1), Nat.Coprime p q →
      ∀ x ∈ Icc (0 : ℝ) 1, |x - (p : ℝ) / (q : ℝ)| ≤ 1 / ((q : ℝ)*r) →
        ‖f x‖ ≤ (ν*(C/(q : ℝ)^4)) * arcEnvelope principalWidth (D q) (ν*(x - (p : ℝ)/(q : ℝ))) := by
    intro q hq p hp hcp x _ hx
    have hqpos : 0 < q := (Finset.mem_Icc.mp hq).1
    have hqle : (q : ℝ) ≤ r := (Nat.le_floor_iff (show 0 ≤ r from zero_le_one.trans hr.le)).1
      (Finset.mem_Icc.mp hq).2
    let β := x - (p : ℝ)/(q : ℝ)
    have hFar (z : Fin (2*h) → ℤ) : ((2*h : ℕ) : ℝ)*(D q)^2 ≤
        ∑ j, r^2*((z j : ℝ)/(q : ℝ)-θ j)^2 := by
      rw [hrsq]
      by_cases hqQ : q ≤ Q
      · simpa only [D,if_pos hqQ] using hfar q hqQ hqpos z
      · simp only [D,if_neg hqQ,zero_pow (by decide : (2 : ℕ) ≠ 0),mul_zero]
        exact Finset.sum_nonneg fun j _ => by positivity
    have hArcBound := hθ θ hqpos hqle hcp (β := β) (D := D q) hx hFar
    have he : (p : ℝ)/(q : ℝ)+β = x := by dsimp [β]; ring
    rw [he, hrsq] at hArcBound
    dsimp only [f, fullShellIntegrand]
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      norm_mul, fourier_apply, Circle.norm_coe, one_mul, norm_prod]
    refine (mul_le_mul_of_nonneg_left hArcBound (by positivity)).trans_eq ?_
    have hNu : ν^h = ν^(h-1) * ν := by
      conv_lhs => rw [← Nat.sub_add_cancel (show 1 ≤ h by omega), pow_succ]
    calc
      _ = ((ν^(h-1))⁻¹*(C*ν^h/(q : ℝ)^4))*arcEnvelope principalWidth (D q) (ν*β) := by ring
      _ = _ := by
        congr 1
        rw [hNu]
        field_simp
  have hb := hArc r ν f D hr hn' hf (fun q hq => by simp [D,hq,abs_of_pos hR]) hpoint
  have he : (∫ x in Icc (0 : ℝ) 1, f x) =
      ((ν^(h-1) : ℝ) : ℂ)⁻¹ * (Complex.exp (-1) * fullShellSum N θ) := by
    simp only [f, integral_const_mul, integral_fullShellIntegrand hn]
  rw [he, norm_mul, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity),
    Complex.norm_exp] at hb
  simp only [Complex.neg_re, Complex.one_re] at hb
  have hp : 0 < ν^(h-1) := by positivity
  have hf' : ‖fullShellSum N θ‖ < (ε*κ) * ν^(h-1) := by
    apply (lt_of_mul_lt_mul_left ?_ (Real.exp_pos (-1)).le)
    have hc := mul_lt_mul_of_pos_right hb hp
    convert hc using 1 <;> field_simp
  exact hf'.trans_le (by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hcard hε.le)

end DaviesH2

end

-- DaviesShellCorePoint
section

namespace DaviesH2

open Finset AddCircle OMA.DaviesTheta OMA.DaviesGauss

noncomputable def arithmeticCoreFactor (k q p N : ℕ) [NeZero q] : ℂ :=
  shellPhase (-(N : ℝ)*((p : ℝ)/q)) *
    (modComplete q (p : ZMod q) 0 / (q : ℂ))^(2*(k+1))

theorem arithmeticCoreFactor_norm_le (k q p N : ℕ) [NeZero q] :
    ‖arithmeticCoreFactor k q p N‖ ≤ 1 := by
  have hG : ‖modComplete q (p : ZMod q) 0‖ ≤ (q : ℝ) := by
    unfold modComplete
    apply (norm_sum_le _ _).trans
    simp [ZMod.stdAddChar_apply, Circle.norm_coe, ZMod.card]
  have hq : 0 < (q : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
  simp only [arithmeticCoreFactor,norm_mul,norm_shellPhase,one_mul,norm_pow,norm_div,
    Complex.norm_natCast]
  exact pow_le_one₀ (by positivity) ((div_le_one hq).2 hG)

private theorem normalized_central_product (k q p : ℕ) [NeZero q] {r : ℝ} (hr : 0 < r)
    (β : ℝ) (ξ : EuclideanSpace ℝ (Fin (2*(k+1)))) :
    let t := complexWidth (1/r^2) β
    let G := modComplete q (p : ZMod q) 0
    (∏ i, (gaussianPrefactor q t*(G*dualWeight q t (ξ i/r) 0))/(r : ℂ)) =
      (G / (q : ℂ))^(2*(k+1)) * centralArcKernel k ξ (r^2*β) := by
  dsimp only
  have hr₀ : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hq₀ : (q : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne q
  rw [Finset.prod_div_distrib, central_poisson_product k q p hr β ξ]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [div_pow, div_pow, pow_mul (r : ℂ), pow_mul (q : ℂ)]
  field_simp

private theorem fourier_as_shellPhase (n : ℤ) (x : ℝ) :
    fourier n (x : UnitAddCircle) = shellPhase ((n : ℝ)*x) := by
  rw [fourier_coe_apply]
  unfold shellPhase
  apply congrArg Complex.exp
  push_cast
  ring

theorem fullShellIntegrand_periodic {d : ℕ} (N : ℕ) (θ : Fin d → ℝ) :
    Function.Periodic (fullShellIntegrand N θ) 1 := by
  intro x
  have h : ((x+1 : ℝ) : UnitAddCircle) = (x : UnitAddCircle) :=
    AddCircle.coe_add_period (1 : ℝ) x
  simp only [fullShellIntegrand,h]

/-- The core-arc expansion of the actual shell coefficient integrand,
normalized by N^(k+1). The same arithmetic factor is used at ξ and zero. -/
theorem fullShell_core_point {k : ℕ} {Q U : ℝ} (hQ : 1 ≤ Q) (hU : 0 ≤ U) :
    ∃ C ≥ (0 : ℝ), ∃ c > (0 : ℝ), ∀ {q p N : ℕ} [NeZero q]
      {r β : ℝ} (ξ : EuclideanSpace ℝ (Fin (2*(k+1)))),
      (r^2 = (N : ℝ)) → 0 < q → (q : ℝ) ≤ Q → 1 ≤ r → (q : ℝ) ≤ r →
      Nat.Coprime p q → |β| ≤ 1/((q : ℝ)*r) → |r^2*β| ≤ U →
      (∀ i, |(q : ℝ)*(ξ i/r)| ≤ 1/2) →
      ‖fullShellIntegrand N (fun i => ξ i/r) ((p : ℝ)/q+β) / (N : ℂ)^(k+1) -
        arithmeticCoreFactor k q p N * (shellPhase (-((N : ℝ)*β))*centralArcKernel k ξ ((N : ℝ)*β))‖
        ≤ C * Real.exp (-c*(N : ℝ)) := by
  obtain ⟨C,hC,c,hc,h⟩ := normalized_theta_core_error (d := 2*(k+1)) hQ hU
  refine ⟨C,hC,c,hc,fun {q p N} _ {r β} ξ hN hq hqQ hr hqr hcp hβ hu hξ => ?_⟩
  have hr₀ : 0 < r := zero_lt_one.trans_le hr
  have hh := h (fun i => ξ i/r) hq hqQ hr hqr hcp hβ hu hξ
  dsimp only at hh
  rw [normalized_central_product k q p hr₀ β ξ, Finset.prod_div_distrib] at hh
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hh
  have hrN : (r : ℂ)^(2*(k+1)) = (N : ℂ)^(k+1) := by
    rw [pow_mul, show (r : ℂ)^2 = (N : ℂ) by exact_mod_cast hN]
  rw [hrN,hN] at hh
  let x := (p : ℝ)/q+β
  have hphase : fourier (-(N : ℤ)) (x : UnitAddCircle) =
      shellPhase (-(N : ℝ)*((p : ℝ)/q))*shellPhase (-((N : ℝ)*β)) := by
    rw [fourier_as_shellPhase]
    have he : ((-(N : ℤ) : ℤ) : ℝ)*x = -(N : ℝ)*((p : ℝ)/q) + -((N : ℝ)*β) := by
      dsimp [x]; push_cast; ring
    rw [he]
    unfold shellPhase
    push_cast
    rw [← Complex.exp_add]
    ring_nf
  have hphaseNorm : ‖fourier (-(N : ℤ)) (x : UnitAddCircle)‖ = 1 := by
    rw [fourier_apply,Circle.norm_coe]
  have hh' := (show ‖fourier (-(N : ℤ)) (x : UnitAddCircle) *
      ((∏ i, gaussianTheta (1/(N : ℝ)) (ξ i/r) (x : UnitAddCircle)) / (N : ℂ)^(k+1) -
      (modComplete q (p : ZMod q) 0 / (q : ℂ))^(2*(k+1)) *
        centralArcKernel k ξ ((N : ℝ)*β))‖ ≤ C * Real.exp (-c*(N : ℝ)) from by
      rw [norm_mul,hphaseNorm,one_mul]
      exact hh)
  convert hh' using 1
  unfold fullShellIntegrand arithmeticCoreFactor
  change _ = _
  rw [mul_sub, mul_div_assoc]
  congr 2
  rw [hphase]
  ring

end DaviesH2

end

-- DaviesCoreArcs
section

open Set MeasureTheory
open scoped Function Pointwise

noncomputable section

namespace DaviesH2

def coreArcIndices (Q : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.Icc 1 Q) ×ˢ (Finset.range (Q + 1))).filter
    (fun i => i.2 ≤ i.1 ∧ i.2.Coprime i.1)

theorem mem_coreArcIndices {Q q p : ℕ} :
    (q, p) ∈ coreArcIndices Q ↔ 1 ≤ q ∧ q ≤ Q ∧ p ≤ q ∧ p.Coprime q := by
  simp only [coreArcIndices, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_range]
  omega

def coreArc (δ : ℝ) (i : ℕ × ℕ) : Set ℝ :=
  Icc 0 1 ∩ Icc ((i.2 : ℝ) / i.1 - δ) ((i.2 : ℝ) / i.1 + δ)

def coreArcUnion (Q : ℕ) (δ : ℝ) : Set ℝ := ⋃ i ∈ coreArcIndices Q, coreArc δ i

theorem coreArcUnion_measurable (Q : ℕ) (δ : ℝ) : MeasurableSet (coreArcUnion Q δ) :=
  Finset.measurableSet_biUnion _ fun _ _ => measurableSet_Icc.inter measurableSet_Icc

theorem coreArcUnion_subset (Q : ℕ) (δ : ℝ) : coreArcUnion Q δ ⊆ Icc (0 : ℝ) 1 :=
  iUnion₂_subset fun _ _ => inter_subset_left

theorem coreArcUnion_split (Q : ℕ) (δ : ℝ) {f : ℝ → ℂ} (hf : Continuous f) :
    (∫ x in Icc (0 : ℝ) 1, f x) = (∫ x in coreArcUnion Q δ, f x) +
      ∫ x in Icc (0 : ℝ) 1 \ coreArcUnion Q δ, f x := by
  rw [setIntegral_sdiff (coreArcUnion_measurable Q δ)
    (hf.continuousOn.integrableOn_compact isCompact_Icc) (coreArcUnion_subset Q δ)]
  abel

private theorem reduced_cross_ne {q p q' p' : ℕ} (hq : q ≠ 0) (hq' : q' ≠ 0)
    (hp : p.Coprime q) (hp' : p'.Coprime q') (hne : (q, p) ≠ (q', p')) :
    (p : ℤ) * q' ≠ (q : ℤ) * p' := by
  intro h
  let a : ℚ := ⟨p, q, hq, by simpa using hp⟩
  let b : ℚ := ⟨p', q', hq', by simpa using hp'⟩
  have h' : a = b := Rat.eq_iff_mul_eq_mul.mpr (by simpa [a, b, mul_comm] using h)
  exact hne (Prod.ext (congrArg Rat.den h') (Int.ofNat.inj (congrArg Rat.num h')))

theorem coreArc_pairwise_disjoint {Q : ℕ} {δ : ℝ} (hδ : 0 ≤ δ)
    (hwidth : 2 * δ * (Q : ℝ) ^ 2 < 1) :
    (↑(coreArcIndices Q) : Set (ℕ × ℕ)).Pairwise (Disjoint on coreArc δ) := by
  rintro ⟨q, p⟩ hi ⟨q', p'⟩ hj hne
  obtain ⟨hq, hqQ, _, hp⟩ := mem_coreArcIndices.mp hi
  obtain ⟨hq', hq'Q, _, hp'⟩ := mem_coreArcIndices.mp hj
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hq'0 : (0 : ℝ) < q' := by exact_mod_cast (show 0 < q' by omega)
  change Disjoint (coreArc δ (q, p)) (coreArc δ (q', p'))
  unfold coreArc
  refine Disjoint.mono inter_subset_right inter_subset_right ?_
  rw [← Real.closedBall_eq_Icc, ← Real.closedBall_eq_Icc]
  apply Metric.closedBall_disjoint_closedBall
  rw [Real.dist_eq, div_sub_div _ _ hq0.ne' hq'0.ne', abs_div, abs_of_pos (mul_pos hq0 hq'0),
    lt_div_iff₀ (mul_pos hq0 hq'0)]
  have hprod : (q : ℝ) * q' ≤ (Q : ℝ) ^ 2 := by
    rw [pow_two]
    exact mul_le_mul (Nat.cast_le.mpr hqQ) (Nat.cast_le.mpr hq'Q) hq'0.le (Nat.cast_nonneg _)
  have hgap : (1 : ℝ) ≤ |(p : ℝ) * q' - (q : ℝ) * p'| := by
    exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr
      (reduced_cross_ne (by omega) (by omega) hp hp' hne))
  calc
    _ ≤ (2 * δ) * (Q : ℝ) ^ 2 := by
      simpa only [two_mul] using mul_le_mul_of_nonneg_left hprod (by positivity : 0 ≤ 2 * δ)
    _ < 1 := hwidth
    _ ≤ _ := hgap

theorem coreArc_abs_le {x δ : ℝ} {q p : ℕ} :
    x ∈ coreArc δ (q, p) ↔ x ∈ Icc (0 : ℝ) 1 ∧ |x - (p : ℝ) / q| ≤ δ := by
  rw [coreArc, ← Real.closedBall_eq_Icc, mem_inter_iff, Metric.mem_closedBall, Real.dist_eq]

theorem outside_coreArcUnion {Q q p : ℕ} {δ x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (hOut : x ∉ coreArcUnion Q δ) (hq : 1 ≤ q) (hpq : p ≤ q) (hc : p.Coprime q) :
    Q < q ∨ δ < |x - (p : ℝ) / q| := by
  by_contra! h
  exact hOut (mem_iUnion₂.mpr ⟨(q, p), mem_coreArcIndices.mpr ⟨hq, h.1, hpq, hc⟩,
    coreArc_abs_le.mpr ⟨hx, h.2⟩⟩)

theorem coreArcUnion_integral {Q : ℕ} {δ : ℝ} (hδ : 0 ≤ δ)
    (hwidth : 2 * δ * (Q : ℝ) ^ 2 < 1) {f : ℝ → ℂ} (hf : Continuous f) :
    ∫ x in coreArcUnion Q δ, f x = ∑ i ∈ coreArcIndices Q, ∫ x in coreArc δ i, f x := by
  exact integral_biUnion_finset _ (fun _ _ => measurableSet_Icc.inter measurableSet_Icc)
    (coreArc_pairwise_disjoint hδ hwidth)
    (fun _ _ => (hf.continuousOn.integrableOn_compact isCompact_Icc).mono_set inter_subset_left)

theorem coreArc_interior {q p : ℕ} {δ : ℝ} (hp : 1 ≤ p) (hpq : p < q)
    (hwidth : δ * (q : ℝ) ≤ 1) :
    coreArc δ (q, p) = Icc ((p : ℝ) / q - δ) ((p : ℝ) / q + δ) := by
  have hq : 0 < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hp0 : 1 ≤ (p : ℝ) := by exact_mod_cast hp
  have hp1 : (p : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hpq
  have hlo : δ ≤ (p : ℝ) / q := (le_div_iff₀ hq).mpr (hwidth.trans hp0)
  have hhi : (p : ℝ) / q ≤ 1 - δ := (div_le_iff₀ hq).mpr (by nlinarith)
  exact inter_eq_right.mpr (Icc_subset_Icc (by linarith) (by linarith))

theorem coreArc_endpoint_den {q p Q : ℕ} (h : (q, p) ∈ coreArcIndices Q)
    (hp : p = 0 ∨ p = q) : q = 1 := by
  have hc := (mem_coreArcIndices.mp h).2.2.2
  rcases hp with rfl | rfl <;> simpa using hc

theorem coreArc_endpoint_integrals {δ : ℝ} (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
    {f : ℝ → ℂ} (hf : Continuous f) (hper : Function.Periodic f 1) :
    (∫ x in coreArc δ (1, 0), f x) + (∫ x in coreArc δ (1, 1), f x) =
      ∫ x in (-δ)..δ, f x := by
  have hleft : coreArc δ (1, 0) = Icc 0 δ := by
    simp [coreArc, Icc_inter_Icc, sup_eq_left.mpr (neg_nonpos.mpr hδ), inf_eq_right.mpr hδ1]
  have hright : coreArc δ (1, 1) = Icc (1 - δ) 1 := by
    simp [coreArc, Icc_inter_Icc, sup_eq_right.mpr (sub_nonneg.mpr hδ1),
      inf_eq_left.mpr (le_add_of_nonneg_right hδ : (1 : ℝ) ≤ 1 + δ)]
  have hshift : (∫ x in (-δ)..0, f x) = ∫ x in (1 - δ)..1, f x := by
    have ht (x : ℝ) := hper x
    simpa only [ht, neg_add_eq_sub, zero_add] using
      (intervalIntegral.integral_comp_add_right (a := -δ) (b := 0) f 1)
  rw [hleft, hright, integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hδ, ← intervalIntegral.integral_of_le (by linarith : 1 - δ ≤ 1),
    ← hshift, add_comm]
  exact intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)

theorem coreArc_width_of_large {Q : ℕ} {N U : ℝ} (hN : 0 < N)
    (hlarge : 2 * U * (Q : ℝ) ^ 2 < N) : 2 * (U / N) * (Q : ℝ) ^ 2 < 1 := by
  rw [show 2 * (U / N) * (Q : ℝ) ^ 2 = (2 * U * (Q : ℝ) ^ 2) / N by ring]
  exact (div_lt_iff₀ hN).mpr (by simpa using hlarge)

theorem coreArcUnion_integral_unfold {Q : ℕ} {δ : ℝ} (hQ : 1 ≤ Q) (hδ : 0 ≤ δ)
    (hwidth : 2 * δ * (Q : ℝ) ^ 2 < 1) {f : ℝ → ℂ} (hf : Continuous f)
    (hper : Function.Periodic f 1) :
    (∫ x in coreArcUnion Q δ, f x) = (∫ u in (-δ)..δ, f u) +
      ∑ i ∈ ((coreArcIndices Q).erase (1, 1)).erase (1, 0),
        ∫ u in (-δ)..δ, f (u + (i.2 : ℝ) / i.1) := by
  have hQ1 : 1 ≤ (Q : ℝ) := by exact_mod_cast hQ
  have hsmall {q : ℕ} (hq : q ≤ Q) : δ * (q : ℝ) ≤ 1 := by
    have hq' : (q : ℝ) ≤ Q := by exact_mod_cast hq
    nlinarith only [hwidth, mul_nonneg hδ (sub_nonneg.mpr hq'),
      mul_nonneg (mul_nonneg hδ (Nat.cast_nonneg Q)) (sub_nonneg.mpr hQ1)]
  have hδ1 : δ ≤ 1 := by simpa using hsmall hQ
  have h1 : (1, 1) ∈ coreArcIndices Q := mem_coreArcIndices.mpr ⟨le_rfl, hQ, le_rfl, by simp⟩
  have h0 : (1, 0) ∈ (coreArcIndices Q).erase (1, 1) := Finset.mem_erase.mpr
    ⟨by decide, mem_coreArcIndices.mpr ⟨le_rfl, hQ, by omega, by simp⟩⟩
  rw [coreArcUnion_integral hδ hwidth hf, ← Finset.sum_erase_add _ _ h1,
    ← Finset.sum_erase_add _ _ h0, add_assoc, coreArc_endpoint_integrals hδ hδ1 hf hper, add_comm]
  congr 1
  apply Finset.sum_congr rfl
  rintro ⟨q, p⟩ hi
  simp only [Finset.mem_erase] at hi
  obtain ⟨_, hqQ, hpq, _⟩ := mem_coreArcIndices.mp hi.2.2
  have hp0 : p ≠ 0 := fun h => hi.1 (Prod.ext (coreArc_endpoint_den hi.2.2 (Or.inl h)) h)
  have hpq' : p ≠ q := fun h => by
    have hq := coreArc_endpoint_den hi.2.2 (Or.inr h)
    exact hi.2.1 (Prod.ext hq (h.trans hq))
  rw [coreArc_interior (by omega) (by omega) (hsmall hqQ), integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : (p : ℝ) / q - δ ≤ (p : ℝ) / q + δ)]
  symm
  simpa only [neg_add_eq_sub, add_comm δ] using
    (intervalIntegral.integral_comp_add_right (a := -δ) (b := δ) f ((p : ℝ) / q))


end DaviesH2
end

end

-- DaviesCoreExpansion
section

namespace DaviesH2

open MeasureTheory Set Finset
open scoped Interval

noncomputable def coreCoefficientSum (Q : ℕ) (a : ℕ × ℕ → ℂ) : ℂ :=
  a (1,0) + ∑ i ∈ ((coreArcIndices Q).erase (1,1)).erase (1,0), a i

private theorem core_arc_sub_le {N U E : ℝ} (hN : 0 < N) (hU : 0 ≤ U)
    {a : ℂ} {f g : ℝ → ℂ} (hf : Continuous f) (hg : Continuous g)
    (herror : ∀ β, |β| ≤ U/N → ‖f β - (N : ℂ)*a*g (N*β)‖ ≤ N*E) :
    ‖(∫ β in (-(U/N))..(U/N), f β) - a*(∫ x in -U..U, g x)‖ ≤ 2*U*E := by
  let δ := U/N
  let P (β : ℝ) := (N : ℂ)*a*g (N*β)
  have hδ : 0 ≤ δ := div_nonneg hU hN.le
  have hcont : Continuous P := by dsimp [P]; fun_prop
  have hP : (∫ β in (-δ)..δ, P β) = a*(∫ x in -U..U, g x) := by
    have he := intervalIntegral.smul_integral_comp_mul_left g (a := -δ) (b := δ) N
    have h₀ : N*(-δ) = -U := by dsimp [δ]; field_simp
    have h₁ : N*δ = U := by dsimp [δ]; field_simp
    rw [h₀,h₁] at he
    rw [show P = fun β => a*((N : ℂ)*g (N*β)) by funext β; dsimp [P]; ring,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    exact congrArg (fun z : ℂ => a*z) (by simpa only [Complex.real_smul] using he)
  rw [← hP, ← intervalIntegral.integral_sub (hf.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun β => f β - P β) (a := -δ) (b := δ) (C := N*E) ?_
  · have he : (N*E)*|δ-(-δ)| = 2*U*E := by
      rw [abs_of_nonneg (by linarith)]
      dsimp [δ]
      field_simp
      ring
    rwa [he] at h
  · intro β hβ
    rw [uIoc_of_le (show -δ ≤ δ by linarith)] at hβ
    exact herror β (abs_le.mpr ⟨hβ.1.le, hβ.2⟩)

/-- Compare the full core integral with its single common kernel and the
sum of the finite arithmetic coefficients. -/
theorem norm_core_integral_sub_le {Q : ℕ} {N U E : ℝ}
    (hQ : 1 ≤ Q) (hN : 0 < N) (hU : 0 ≤ U) (hE : 0 ≤ E)
    (hwide : 2*U*(Q : ℝ)^2 < N)
    {f g : ℝ → ℂ} (hf : Continuous f) (hg : Continuous g) (hper : Function.Periodic f 1)
    (a : ℕ × ℕ → ℂ)
    (herror : ∀ i ∈ coreArcIndices Q, ∀ β, |β| ≤ U/N →
      ‖f (β + (i.2 : ℝ)/i.1) - (N : ℂ)*a i*g (N*β)‖ ≤ N*E) :
    ‖(∫ x in coreArcUnion Q (U/N), f x) - coreCoefficientSum Q a * (∫ x in -U..U, g x)‖ ≤
      (1 + (coreArcIndices Q).card : ℝ)*(2*U*E) := by
  let δ := U/N
  let s := ((coreArcIndices Q).erase (1,1)).erase (1,0)
  let G := ∫ x in -U..U, g x
  let K (i : ℕ × ℕ) := (∫ β in (-δ)..δ, f (β+(i.2 : ℝ)/i.1)) - a i*G
  have hδ := div_nonneg hU hN.le
  have hwidth := coreArc_width_of_large hN hwide
  have hb (i : ℕ × ℕ) (hi : i ∈ coreArcIndices Q) : ‖K i‖ ≤ 2*U*E :=
    core_arc_sub_le hN hU (hf.comp (by fun_prop)) hg (herror i hi)
  have h0 : (1,0) ∈ coreArcIndices Q := mem_coreArcIndices.mpr ⟨le_rfl,hQ,by omega,by simp⟩
  have hs (i : ℕ × ℕ) (hi : i ∈ s) : i ∈ coreArcIndices Q :=
    (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).2
  rw [coreArcUnion_integral_unfold hQ hδ hwidth hf hper]
  change ‖((∫ β in (-δ)..δ, f β) + ∑ i ∈ s, ∫ β in (-δ)..δ, f (β+(i.2 : ℝ)/i.1)) -
      (a (1,0)+∑ i ∈ s, a i)*G‖ ≤ _
  rw [add_mul, Finset.sum_mul]
  have hf0 : (∫ β in (-δ)..δ, f β) - a (1,0)*G = K (1,0) := by simp [K]
  rw [show ∀ x y z w : ℂ, (x+y)-(z+w) = (x-z)+(y-w) by intro x y z w; ring,
    hf0, ← Finset.sum_sub_distrib]
  change ‖K (1,0)+∑ i ∈ s, K i‖ ≤ _
  have hsum : ‖∑ i ∈ s, K i‖ ≤ (s.card : ℝ)*(2*U*E) := by
    refine (norm_sum_le _ _).trans ?_
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun i hi => hb i (hs i hi)
  calc
    _ ≤ (2*U*E) + (s.card : ℝ)*(2*U*E) := (norm_add_le _ _).trans (add_le_add (hb _ h0) hsum)
    _ = (1 + (s.card : ℝ))*(2*U*E) := by ring
    _ ≤ _ := by
      have hcard : (s.card : ℝ) ≤ (coreArcIndices Q).card := by exact_mod_cast Finset.card_le_card hs
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

end DaviesH2

end

-- DaviesCoreTail
section

namespace DaviesH2

open MeasureTheory Set Real

theorem envelope_zero_le_outside_center {a U u : ℝ} (ha : 0 < a) (hU : 0 ≤ U)
    (hu : U ≤ |u|) : arcEnvelope a 0 u ≤ Real.exp 1 * arcEnvelope a U u := by
  have hw : 0 < arcWidth a u := by unfold arcWidth; positivity
  have hs : U^2 ≤ u^2 := by simpa only [sq_abs] using pow_le_pow_left₀ hU hu 2
  have h : U^2/(2*arcWidth a u) ≤ 1 := (div_le_iff₀ (by positivity)).2 (by
    unfold arcWidth
    nlinarith only [ha, hs, sq_nonneg u])
  have he : exp 0 ≤ exp (1 + (-U^2/(2*arcWidth a u))) :=
    exp_le_exp.2 (by rw [neg_div]; linarith)
  simpa [arcEnvelope, exp_add, mul_left_comm] using
    mul_le_mul_of_nonneg_left he (inv_nonneg.mpr hw.le)

theorem central_complement_integral_small {a C ε : ℝ} (ha : 0 < a) (hC : 0 < C)
    (hε : 0 < ε) :
    ∃ Q : ℕ, ∃ U > (0 : ℝ), ∀ (r N : ℝ) (f : ℝ → ℂ) (E : Set ℝ),
      1 < r → 0 < N → MeasurableSet E → E ⊆ Icc 0 1 → IntegrableOn f (Icc 0 1) →
      (∀ q ≤ Q, 0 < q → ∀ p ≤ q, Nat.Coprime p q → ∀ x ∈ E,
        U ≤ |N*(x - (p : ℝ)/(q : ℝ))|) →
      (∀ q ∈ Finset.Icc 1 ⌊r⌋₊, ∀ p ∈ Finset.range (q+1), Nat.Coprime p q →
        ∀ x ∈ Icc (0 : ℝ) 1, |x - (p : ℝ)/(q : ℝ)| ≤ 1 / ((q : ℝ)*r) →
          ‖f x‖ ≤ (N*(C/(q : ℝ)^4)) * arcEnvelope a 0 (N*(x - (p : ℝ)/(q : ℝ)))) →
      ‖∫ x in E, f x‖ < ε := by
  obtain ⟨Q, U, hU, hArc⟩ := minor_arc_integral_small ha (mul_pos hC (Real.exp_pos 1)) hε
  refine ⟨Q,U,hU,fun r N f E hr hN hE hsub hf hskip hb => ?_⟩
  let D (q : ℕ) : ℝ := if q ≤ Q then U else 0
  have hI : (∫ x in Icc (0 : ℝ) 1, E.indicator f x) = ∫ x in E, f x := by
    rw [integral_indicator hE, Measure.restrict_restrict hE, inter_eq_left.2 hsub]
  rw [← hI]
  refine hArc r N (E.indicator f) D hr hN (hf.indicator hE)
    (fun q hq => by simp [D, hq, abs_of_pos hU]) ?_
  intro q hq p hp hcp x hx hax
  by_cases hxE : x ∈ E
  · rw [indicator_of_mem hxE]
    refine (hb q hq p hp hcp x hx hax).trans ?_
    have hD : D q ≤ |N*(x - (p : ℝ)/(q : ℝ))| := by
      by_cases hq' : q ≤ Q
      · simpa only [D, if_pos hq'] using
          hskip q hq' (Finset.mem_Icc.mp hq).1 p (Nat.le_of_lt_succ (Finset.mem_range.mp hp)) hcp x hxE
      · simpa only [D, if_neg hq'] using abs_nonneg (N*(x - (p : ℝ)/(q : ℝ)))
    have hD₀ : 0 ≤ D q := by dsimp [D]; split <;> positivity
    exact (mul_le_mul_of_nonneg_left (envelope_zero_le_outside_center ha hD₀ hD)
      (show 0 ≤ N*(C/(q : ℝ)^4) by positivity)).trans_eq (by ring)
  · rw [indicator_of_notMem hxE, norm_zero]
    exact mul_nonneg (by positivity) (arcEnvelope_nonneg ha _ _)


end DaviesH2

end

-- DaviesKernelTruncation
section

namespace DaviesH2

open MeasureTheory Set
open scoped Interval

theorem central_arc_parameter_ne_zero (u : ℝ) : centralArcParameter u ≠ 0 := by
  intro h
  have h' := congrArg Complex.re h
  have hp : Real.pi⁻¹ ≠ 0 := inv_ne_zero Real.pi_ne_zero
  simp [centralArcParameter,Complex.mul_re,hp] at h'

theorem central_kernel_continuous (k : ℕ) (ξ : EuclideanSpace ℝ (Fin (2*(k+1)))) :
    Continuous (fun u => shellPhase (-u)*centralArcKernel k ξ u) := by
  unfold shellPhase centralArcKernel
  have h (u : ℝ) : centralArcParameter u ≠ 0 := central_arc_parameter_ne_zero u
  have hP : Continuous centralArcParameter := by unfold centralArcParameter; fun_prop
  fun_prop (disch := assumption)

theorem central_kernel_truncation {k : ℕ} (hk : 1 ≤ k) {ε : ℝ} (hε : 0 < ε) :
    ∃ U > (0 : ℝ), ∀ u ≥ U, ∀ ξ : EuclideanSpace ℝ (Fin (2*(k+1))),
      ‖(∫ x in -u..u, shellPhase (-x)*centralArcKernel k ξ x) - centralArcIntegral k ξ‖ < ε := by
  obtain ⟨U,hU,hTail⟩ := majorant_tail_small (A := Real.pi^(k+1)) (by positivity) hε
  refine ⟨U,hU,fun u hu ξ => ?_⟩
  let f (x : ℝ) := shellPhase (-x)*centralArcKernel k ξ x
  let g (x : ℝ) := Real.pi^(k+1)*(1+x^2)⁻¹
  let T := Icc (-u) u
  have hu₀ := hU.le.trans hu
  have hf := integrable_shellPhase_mul_kernel hk ξ
  have hg : Integrable g := integrable_inv_one_add_sq.const_mul _
  have he : (∫ x in -u..u, f x) - centralArcIntegral k ξ = -(∫ x in Tᶜ, f x) := by
    change (∫ x in -u..u, f x) - (∫ x, f x) = _
    rw [intervalIntegral.integral_of_le (by linarith), ← integral_Icc_eq_integral_Ioc,
      ← integral_add_compl (s := T) measurableSet_Icc hf]
    change (∫ x in T, f x) - ((∫ x in T, f x) + ∫ x in Tᶜ, f x) = _
    ring
  change ‖(∫ x in -u..u, f x) - _‖ < ε
  rw [he,norm_neg]
  calc
    _ ≤ ∫ x in Tᶜ, ‖f x‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ x in Tᶜ, g x := by
      refine integral_mono hf.norm.integrableOn hg.integrableOn (fun x => ?_)
      simp only [f,norm_mul,norm_shellPhase,one_mul]
      exact centralArcKernel_norm_le k hk ξ x
    _ < ε := hTail u hu

end DaviesH2

end

-- DaviesShellAsymptotic
section

namespace DaviesH2

open MeasureTheory Set Filter Finset AddCircle OMA.DaviesTheta
open scoped Topology Interval

noncomputable def coreFactorAt (k N : ℕ) (i : ℕ × ℕ) : ℂ :=
  if hi : 0 < i.1 then
    let : NeZero i.1 := ⟨hi.ne'⟩
    arithmeticCoreFactor k i.1 i.2 N
  else 0

noncomputable def shellArithmetic (k Q N : ℕ) : ℂ := coreCoefficientSum Q (coreFactorAt k N)

private theorem norm_shellArithmetic {k Q N : ℕ} :
    ‖shellArithmetic k Q N‖ ≤ 1 + (coreArcIndices Q).card := by
  have h (i : ℕ × ℕ) : ‖coreFactorAt k N i‖ ≤ 1 := by
    by_cases hi : 0 < i.1
    · let : NeZero i.1 := ⟨hi.ne'⟩
      simpa [coreFactorAt,hi] using arithmeticCoreFactor_norm_le k i.1 i.2 N
    · simp [coreFactorAt,hi]
  let s := ((coreArcIndices Q).erase (1,1)).erase (1,0)
  have hsub : s ⊆ coreArcIndices Q := fun i hi =>
    (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).2
  change ‖coreFactorAt k N (1,0)+∑ i ∈ s, coreFactorAt k N i‖ ≤ _
  refine (norm_add_le _ _).trans (add_le_add (h _) ?_)
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun i _ => h i)).trans ?_)
  simpa using (show (s.card : ℝ) ≤ (coreArcIndices Q).card by exact_mod_cast Finset.card_le_card hsub)

private theorem coordinate_abs_le_norm {d : ℕ} (ξ : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    |ξ j| ≤ ‖ξ‖ := by
  apply (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).1
  rw [sq_abs, EuclideanSpace.real_norm_sq_eq]
  exact Finset.single_le_sum (fun i _ => sq_nonneg (ξ i)) (Finset.mem_univ j)

/-- Uniform truncated major-arc expansion of the whole lattice shell.
The coefficient is independent of ξ, which also permits a uniform shell
lower bound on an arithmetic progression of radii. -/
theorem fullShell_major_arc_expansion {k : ℕ} (hk : 3 ≤ k) {B ε : ℝ}
    (hB : 0 ≤ B) (hε : 0 < ε) :
    ∃ Q : ℕ, 1 ≤ Q ∧ ∀ᶠ N : ℕ in atTop,
      ∀ ξ : EuclideanSpace ℝ (Fin (2*(k+1))), ‖ξ‖ ≤ B →
        ‖((N : ℂ)^k)⁻¹ * (Complex.exp (-1)*fullShellSum N (fun i => ξ i/Real.sqrt N)) -
          shellArithmetic k Q N * centralArcIntegral k ξ‖ < ε := by
  let d := 2*(k+1)
  obtain ⟨C,hC,hArc⟩ := full_theta_arc_bound (h := k+1) (by omega)
  obtain ⟨Q₀,U₀,hU₀,hOutside⟩ := central_complement_integral_small principalWidth_pos hC
    (show 0 < ε/3 by positivity)
  let Q := max 1 Q₀
  have hQ : 1 ≤ Q := le_max_left _ _
  have hQ₀ : Q₀ ≤ Q := le_max_right _ _
  have hQr : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  let M : ℝ := 1 + (coreArcIndices Q).card
  have hM : 0 < M := by dsimp [M]; positivity
  obtain ⟨U₁,hU₁,hKernel⟩ := central_kernel_truncation (show 1 ≤ k by omega)
    (show 0 < ε/(3*M) by positivity)
  let U := max U₀ U₁
  have hU : 0 < U := hU₀.trans_le (le_max_left _ _)
  obtain ⟨J,hJ,c,hc,hCore⟩ := fullShell_core_point (k := k) hQr hU.le
  let H := max (Q : ℝ) (max (2*(Q : ℝ)*B) (U*(Q : ℝ)))
  have hH : 1 ≤ H := hQr.trans (le_max_left _ _)
  have hNlim : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hRlim : Tendsto (fun N : ℕ => Real.sqrt N) atTop atTop := Real.tendsto_sqrt_atTop.comp hNlim
  have hE : Tendsto (fun N : ℕ => J*Real.exp (-c*(N : ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_apply] using
      (Real.tendsto_exp_atBot.comp (hNlim.const_mul_atTop_of_neg (neg_neg_of_pos hc))).const_mul J
  refine ⟨Q,hQ,?_⟩
  filter_upwards [
      (tendsto_atTop.1 hNlim (max (2*U*(Q : ℝ)^2+1) 2)),
      (tendsto_atTop.1 hRlim H),
      (tendsto_order.1 hE).2 (ε/(6*M*U)) (by positivity)] with N hN hR hsmall
  let ν : ℝ := N
  let r := Real.sqrt ν
  have hr1 : 1 ≤ r := hH.trans hR
  have hr : 0 < r := zero_lt_one.trans_le hr1
  have hNr2 : (2 : ℝ) ≤ ν := (le_max_right _ _).trans hN
  have hNr : 0 < ν := by linarith
  have hNn : 0 < N := Nat.cast_pos.mp hNr
  have hrsq : r^2 = ν := Real.sq_sqrt hNr.le
  have hr2 : 1 < r := Real.lt_sqrt_of_sq_lt (by dsimp [ν] at *; linarith)
  have hw : 2*U*(Q : ℝ)^2 < ν := by
    have hh := (le_max_left (2*U*(Q : ℝ)^2+1) (2 : ℝ)).trans hN
    linarith
  have hQr2 : (Q : ℝ) ≤ r := (le_max_left _ _).trans hR
  have hUQ : U*(Q : ℝ) ≤ r := (le_max_right _ _).trans ((le_max_right _ _).trans hR)
  have hBQ : 2*(Q : ℝ)*B ≤ r := (le_max_left _ _).trans ((le_max_right _ _).trans hR)
  intro ξ hξ
  let θ (i : Fin d) := ξ i/r
  let f (x : ℝ) := (ν : ℂ)*(fullShellIntegrand N θ x/(ν : ℂ)^(k+1))
  let g (x : ℝ) := shellPhase (-x)*centralArcKernel k ξ x
  let P := coreArcUnion Q (U/ν)
  let E := (Set.Icc (0 : ℝ) 1) \ P
  have hf₀ := fullShellIntegrand_continuous hNn θ
  have hf : Continuous f := by dsimp only [f]; fun_prop
  have hper : Function.Periodic f 1 := fun x => by simp [f,fullShellIntegrand_periodic N θ x]
  have hg : Continuous g := central_kernel_continuous k ξ
  have hTail : ‖∫ x in E, f x‖ < ε/3 := by
    refine hOutside r ν f E hr2 hNr (measurableSet_Icc.diff (coreArcUnion_measurable _ _))
      sdiff_subset (hf.continuousOn.integrableOn_compact isCompact_Icc) ?_ ?_
    · intro q hq hqp p hp hcp x hx
      rcases outside_coreArcUnion hx.1 hx.2 hqp hp hcp with h | h
      · exact False.elim ((not_lt_of_ge (hq.trans hQ₀)) h)
      · rw [abs_mul,abs_of_pos hNr]
        have hh := (div_lt_iff₀ hNr).1 h
        exact (le_max_left _ _).trans (by linarith)
    · intro q hq p hp hcp x _ hx
      let β := x - (p : ℝ)/q
      have hqp : 0 < q := (Finset.mem_Icc.mp hq).1
      have hqr : (q : ℝ) ≤ r := (Nat.le_floor_iff hr.le).1 (Finset.mem_Icc.mp hq).2
      have hphase : (p : ℝ)/q + β = x := by dsimp [β]; ring
      have hh := hArc θ hqp hqr hcp (β := β) (D := 0) hx (fun _ => by
        simp only [zero_pow (by decide : (2 : ℕ) ≠ 0),mul_zero]
        exact Finset.sum_nonneg fun _ _ => by positivity)
      rw [hphase,hrsq] at hh
      dsimp only [f,fullShellIntegrand]
      rw [norm_mul,norm_div,norm_pow,Complex.norm_real,Real.norm_of_nonneg hNr.le,
        norm_mul,fourier_apply,Circle.norm_coe,one_mul,norm_prod]
      refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hh (by positivity)) hNr.le).trans_eq ?_
      change ν*(C*ν^(k+1)/(q : ℝ)^4*arcEnvelope principalWidth 0 (ν*β)/ν^(k+1)) = _
      calc
        _ = (ν*(C*ν^(k+1)/(q : ℝ)^4/ν^(k+1)))*arcEnvelope principalWidth 0 (ν*β) := by ring
        _ = _ := by congr 1; field_simp
  let L := J*Real.exp (-c*ν)
  have hLg : 0 ≤ L := by dsimp [L]; positivity
  have hMain : ‖(∫ x in P, f x) - shellArithmetic k Q N * (∫ u in -U..U, g u)‖ ≤ M*(2*U*L) := by
    refine norm_core_integral_sub_le hQ hNr hU.le hLg hw hf hg hper (coreFactorAt k N) ?_
    rintro ⟨q,p⟩ hi β hβ
    obtain ⟨hqp,hqQ,_,hcp⟩ := mem_coreArcIndices.mp hi
    have hqp' : 0 < q := hqp
    let : NeZero q := ⟨hqp'.ne'⟩
    have hqQr : (q : ℝ) ≤ Q := by exact_mod_cast hqQ
    have hqr := hqQr.trans hQr2
    have hq0 : 0 < (q : ℝ) := Nat.cast_pos.mpr hqp
    have hb' : |β| ≤ 1 / ((q : ℝ)*r) := hβ.trans (by
      apply (div_le_div_iff₀ hNr (mul_pos hq0 hr)).2
      rw [← hrsq]
      have hh := (mul_le_mul_of_nonneg_left hqQr hU.le).trans hUQ
      nlinarith only [mul_le_mul_of_nonneg_right hh hr.le])
    have hu : |r^2*β| ≤ U := by
      rw [hrsq,abs_mul,abs_of_pos hNr]
      nlinarith only [(le_div_iff₀ hNr).1 hβ]
    have hξq (j : Fin d) : |(q : ℝ)*(ξ j/r)| ≤ 1/2 := by
      rw [abs_mul,abs_of_pos hq0,abs_div,abs_of_pos hr,← mul_div_assoc]
      apply (div_le_iff₀ hr).2
      have hj := (coordinate_abs_le_norm ξ j).trans hξ
      have hh := mul_le_mul hqQr hj (abs_nonneg _) (zero_le_one.trans hQr)
      linarith
    have hh := hCore ξ hrsq hqp hqQr hr1 hqr hcp hb' hu hξq
    dsimp only [f,g,coreFactorAt]
    rw [dif_pos hqp',mul_assoc (ν : ℂ),← mul_sub,norm_mul,Complex.norm_real,Real.norm_of_nonneg hNr.le]
    exact mul_le_mul_of_nonneg_left (by simpa only [θ,L,ν,Complex.ofReal_natCast,add_comm] using hh) hNr.le
  have hMain' : ‖(∫ x in P, f x) - shellArithmetic k Q N * (∫ u in -U..U, g u)‖ ≤ ε/3 := by
    refine hMain.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsmall.le
      (show 0 ≤ 2*U by positivity)) hM.le |>.trans_eq ?_)
    field_simp
    ring
  have hT : ‖shellArithmetic k Q N * ((∫ u in -U..U, g u) - centralArcIntegral k ξ)‖ ≤ ε/3 := by
    rw [norm_mul]
    have hh := mul_le_mul (norm_shellArithmetic (k := k) (Q := Q) (N := N)) (hKernel U (le_max_right _ _) ξ).le
      (norm_nonneg _) hM.le
    exact hh.trans_eq (by change M*(ε/(3*M)) = ε/3; field_simp)
  have hI : (∫ x in Icc (0 : ℝ) 1, f x) =
      ((ν : ℂ)^k)⁻¹ * (Complex.exp (-1)*fullShellSum N θ) := by
    simp only [f,integral_const_mul,integral_div,integral_fullShellIntegrand hNn]
    rw [pow_succ]
    have hνC : (ν : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hNr.ne'
    field_simp
  change ‖((ν : ℂ)^k)⁻¹*(Complex.exp (-1)*fullShellSum N θ) - _‖ < ε
  rw [← hI,coreArcUnion_split Q (U/ν) hf]
  change ‖((∫ x in P, f x)+(∫ x in E, f x)) -
    shellArithmetic k Q N*centralArcIntegral k ξ‖ < ε
  let G := ∫ u in -U..U, g u
  rw [show ∀ A B C I : ℂ, (A+B)-C*I = ((A-C*G)+C*(G-I))+B by
    intro A B C I; ring]
  refine (norm_add_le _ _).trans_lt ?_
  have htotal : ε/3+ε/3+‖∫ x in E, f x‖ < ε := by
    calc
      _ < ε/3 + ε/3 + ε/3 := add_lt_add_of_le_of_lt le_rfl hTail
      _ = _ := by ring
  exact (add_le_add_left ((norm_add_le _ _).trans (add_le_add hMain' hT)) _).trans_lt htotal

end DaviesH2

end

-- DaviesShellUniform
section

namespace DaviesH2

open Finset OMA.DaviesTheta

noncomputable def normalizedFullShell {d : ℕ} (N : ℕ) (θ : Fin d → ℝ) : ℂ :=
  fullShellSum N θ / ((fullShell d N).card : ℂ)

theorem norm_normalizedFullShell_le_one {d N : ℕ} (θ : Fin d → ℝ) :
    ‖normalizedFullShell N θ‖ ≤ 1 := by
  have h : ‖fullShellSum N θ‖ ≤ (fullShell d N).card := by
    unfold fullShellSum
    refine (norm_sum_le _ _).trans ?_
    simp only [norm_prod, linearWeight, Complex.norm_exp_ofReal_mul_I,
      Finset.prod_const_one, Finset.sum_const, nsmul_eq_mul, mul_one, le_refl]
  unfold normalizedFullShell
  by_cases hs : (fullShell d N).card = 0
  · simp [hs]
  · rw [norm_div,Complex.norm_natCast,div_le_one (by exact_mod_cast Nat.pos_of_ne_zero hs)]
    exact h

theorem fullShellSum_zero (d N : ℕ) :
    fullShellSum N (0 : Fin d → ℝ) = ((fullShell d N).card : ℂ) := by
  simp [fullShellSum,linearWeight]

/-- A single denominator suffices for the uniform minor arc exclusion. -/
theorem normalizedFullShell_far_common_grid {k : ℕ} (hk : 4 ≤ k) {κ ε : ℝ}
    (hκ : 0 < κ) (hε : 0 < ε) :
    ∃ q₀ : ℕ, 0 < q₀ ∧ ∃ R > (0 : ℝ), ∀ N : ℕ, 2 ≤ N →
      κ*(N : ℝ)^(k-1) ≤ (fullShell (2*k) N).card →
      ∀ θ : Fin (2*k) → ℝ,
        (∀ z : Fin (2*k) → ℤ, ((2*k : ℕ) : ℝ)*R^2 ≤
          ∑ j, (N : ℝ)*((z j : ℝ)/(q₀ : ℝ)-θ j)^2) →
        ‖normalizedFullShell N θ‖ < ε := by
  obtain ⟨Q,R,hR,hfar⟩ := fullShell_normalized_far hk hκ hε
  let q₀ := Q.factorial
  have hq₀ : 0 < q₀ := Nat.factorial_pos _
  refine ⟨q₀,hq₀,R,hR,fun N hn hc θ ht => ?_⟩
  have H := hfar N hn hc θ ?_
  · have hcard : (0 : ℝ) < (fullShell (2*k) N).card :=
      (show 0 < κ*(N : ℝ)^(k-1) by positivity).trans_le hc
    simpa only [normalizedFullShell, norm_div, Complex.norm_natCast, div_lt_iff₀ hcard] using H
  · intro q hq hqpos z
    obtain ⟨a,ha⟩ := Nat.dvd_factorial hqpos hq
    have hapos : 0 < a := by
      have h : 0 < q*a := ha ▸ hq₀
      exact Nat.pos_of_mul_pos_left h
    let b (j : Fin (2*k)) : ℤ := a*z j
    have he (j : Fin (2*k)) : (b j : ℝ)/(q₀ : ℝ) = (z j : ℝ)/(q : ℝ) := by
      dsimp [b,q₀]
      rw [ha]
      push_cast
      field_simp
    simpa only [he] using ht b

end DaviesH2

end

-- DaviesShellBounds
section

namespace DaviesH2

open Filter
open scoped Topology

/-- A lower bound on the entire shell along one divisibility class.
The arithmetic input is used only at zero frequency. -/
theorem fullShell_lower_bound_multiples {k : ℕ} (hk : 3 ≤ k)
    (hpositive : 0 < (centralArcIntegral k 0).re)
    (harith : ∀ Q N : ℕ, 1 ≤ Q → Q.factorial ∣ N →
      (shellArithmetic k Q N).im = 0 ∧ 1 ≤ (shellArithmetic k Q N).re) :
    ∃ D : ℕ, 0 < D ∧ ∃ κ > (0 : ℝ), ∀ᶠ N : ℕ in atTop, D ∣ N →
      κ*(N : ℝ)^k ≤ (fullShell (2*(k+1)) N).card := by
  let A := (centralArcIntegral k 0).re
  let B := Real.exp (-1)
  have hA : 0 < A := hpositive
  have hB : 0 < B := Real.exp_pos _
  obtain ⟨Q,hQ,hbound⟩ := fullShell_major_arc_expansion hk (B := 0) (by norm_num)
    (show 0 < A/2 by positivity)
  refine ⟨Q.factorial,Nat.factorial_pos _,A/(2*B),by positivity,?_⟩
  filter_upwards [hbound,eventually_ge_atTop (1 : ℕ)] with N hN hN₀
  intro hD
  have h := hN 0 (by simp)
  have hzero : (fun i : Fin (2*(k+1)) => (0 : EuclideanSpace ℝ (Fin (2*(k+1)))) i/Real.sqrt N) = 0 := by
    funext i
    simp
  rw [hzero,fullShellSum_zero] at h
  obtain ⟨hi,hr⟩ := harith Q N hQ hD
  have hreal := (Complex.abs_re_le_norm _).trans_lt h
  rw [Complex.sub_re, Complex.mul_re (shellArithmetic k Q N), hi, zero_mul, sub_zero] at hreal
  have h₁ : 1*A ≤ (shellArithmetic k Q N).re*A := mul_le_mul_of_nonneg_right hr hA.le
  have h₂ : A/2 ≤ (((N : ℂ)^k)⁻¹ * (Complex.exp (-1)*((fullShell (2*(k+1)) N).card : ℂ))).re := by
    linarith only [(abs_lt.mp hreal).1,h₁]
  have hcast : (((N : ℂ)^k)⁻¹ * (Complex.exp (-1)*((fullShell (2*(k+1)) N).card : ℂ))).re =
      ((N : ℝ)^k)⁻¹*(B*(fullShell (2*(k+1)) N).card) := by
    have hexp : Complex.exp (-1) = (B : ℂ) := by
      dsimp [B]
      rw [Complex.ofReal_exp]
      norm_num
    rw [hexp]
    have heC : ((((N : ℝ)^k)⁻¹*(B*(fullShell (2*(k+1)) N).card) : ℝ) : ℂ) =
        ((N : ℂ)^k)⁻¹*((B : ℂ)*((fullShell (2*(k+1)) N).card : ℂ)) := by push_cast; rfl
    rw [← heC,Complex.ofReal_re]
  rw [hcast] at h₂
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN₀
  have hpow : 0 < (N : ℝ)^k := pow_pos hNpos _
  have hs := mul_le_mul_of_nonneg_right h₂ hpow.le
  have he : (((N : ℝ)^k)⁻¹*(B*(fullShell (2*(k+1)) N).card))*(N : ℝ)^k =
      B*(fullShell (2*(k+1)) N).card := by field_simp
  rw [he] at hs
  apply (mul_le_mul_iff_right₀ hB).1
  have h' : B*(A/(2*B)*(N : ℝ)^k) = A/2*(N : ℝ)^k := by field_simp
  rw [h']
  exact hs

/-- For shells with the quantitative lower count, the low-frequency
normalized transform approaches the normalized spherical transform. -/
theorem normalizedFullShell_near_origin {k : ℕ} (hk : 3 ≤ k) {B κ ε : ℝ}
    (hB : 0 ≤ B) (hκ : 0 < κ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, κ*(N : ℝ)^k ≤ (fullShell (2*(k+1)) N).card →
      ∀ ξ : EuclideanSpace ℝ (Fin (2*(k+1))), ‖ξ‖ ≤ B →
        ‖normalizedFullShell N (fun i => ξ i/Real.sqrt N) - (angularRatio ξ : ℂ)‖ < ε := by
  let e := Real.exp (-1)*(κ*ε)/2
  have he : 0 < e := by dsimp [e]; positivity
  obtain ⟨Q,_,h⟩ := fullShell_major_arc_expansion hk hB he
  filter_upwards [h,eventually_ge_atTop (1 : ℕ)] with N hN hN₀
  intro hcard ξ hξ
  let θ := fun i => ξ i/Real.sqrt N
  let v : ℂ := angularRatio ξ
  let b : ℂ := ((N : ℂ)^k)⁻¹*Complex.exp (-1)
  have h₁ := hN ξ hξ
  have h₀ := hN 0 (by simpa using hB)
  have hzero : (fun i : Fin (2*(k+1)) => (0 : EuclideanSpace ℝ (Fin (2*(k+1)))) i/Real.sqrt N) = 0 := by
    funext i
    simp
  rw [hzero] at h₀
  have hS := centralArcIntegral_eq_spherical k (by omega) ξ
  change centralArcIntegral k ξ = centralArcIntegral k 0*v at hS
  let a := shellArithmetic k Q N*centralArcIntegral k 0
  have h₁' : ‖b*fullShellSum N θ-a*v‖ < e := by
    rw [hS, ← mul_assoc] at h₁
    simpa [b, a, θ, mul_assoc] using h₁
  have h₀' : ‖b*fullShellSum N (0 : Fin (2*(k+1)) → ℝ)-a‖ < e := by
    simpa [b,a,mul_assoc] using h₀
  have hv : ‖v‖ ≤ 1 := by
    change ‖(angularRatio ξ : ℂ)‖ ≤ 1
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact angularRatio_abs_le (by omega) ξ
  have hnear : ‖b*(fullShellSum N θ - v*fullShellSum N (0 : Fin (2*(k+1)) → ℝ))‖ < 2*e := by
    have h₂ : ‖v*(b*fullShellSum N (0 : Fin (2*(k+1)) → ℝ)-a)‖ < e := by
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) hv).trans_lt h₀'
    have heq : b*(fullShellSum N θ-v*fullShellSum N (0 : Fin (2*(k+1)) → ℝ)) =
        (b*fullShellSum N θ-a*v) - v*(b*fullShellSum N (0 : Fin (2*(k+1)) → ℝ)-a) := by ring
    rw [heq]
    exact (norm_sub_le _ _).trans_lt (by linarith)
  rw [fullShellSum_zero] at hnear
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN₀
  have hpow : 0 < (N : ℝ)^k := pow_pos hNpos _
  have hcard₀ : 0 < ((fullShell (2*(k+1)) N).card : ℝ) :=
    (mul_pos hκ hpow).trans_le hcard
  have hcardC : ((fullShell (2*(k+1)) N).card : ℂ) ≠ 0 := by exact_mod_cast hcard₀.ne'
  have hb : ‖b‖ = ((N : ℝ)^k)⁻¹ * Real.exp (-1) := by
    dsimp [b]
    simp [norm_mul,norm_inv,norm_pow,Complex.norm_exp]
  unfold normalizedFullShell
  have heq : fullShellSum N θ / ((fullShell (2*(k+1)) N).card : ℂ) - v =
      (fullShellSum N θ - v*((fullShell (2*(k+1)) N).card : ℂ)) /
        ((fullShell (2*(k+1)) N).card : ℂ) := by field_simp
  change ‖fullShellSum N θ / ((fullShell (2*(k+1)) N).card : ℂ) - v‖ < ε
  rw [heq]
  rw [norm_div,Complex.norm_natCast,div_lt_iff₀ hcard₀]
  rw [norm_mul,hb] at hnear
  let error := ‖fullShellSum N θ-v*((fullShell (2*(k+1)) N).card : ℂ)‖
  change (((N : ℝ)^k)⁻¹*Real.exp (-1))*error < 2*e at hnear
  have hs := mul_lt_mul_of_pos_right hnear hpow
  have he₁ : (((N : ℝ)^k)⁻¹*Real.exp (-1))*error*(N : ℝ)^k =
      Real.exp (-1)*error := by field_simp
  have he₂ : 2*e*(N : ℝ)^k = Real.exp (-1)*(κ*ε*(N : ℝ)^k) := by dsimp [e]; ring
  rw [he₁,he₂] at hs
  have ht : Real.exp (-1)*‖fullShellSum N θ-v*((fullShell (2*(k+1)) N).card : ℂ)‖ <
      Real.exp (-1)*(κ*ε*(N : ℝ)^k) := hs
  exact (lt_of_mul_lt_mul_left ht (Real.exp_pos (-1)).le).trans_le (by
    have h := mul_le_mul_of_nonneg_left hcard hε.le
    convert h using 1 <;> ring)

end DaviesH2

end

-- DaviesPrimeBlock
section



namespace DaviesH2

open Matrix Finset
open scoped Matrix

def quaternionMatrix (a : Fin 4 → ℤ) : Matrix (Fin 4) (Fin 4) ℤ :=
  !![a 0, -a 1, -a 2, -a 3;
     a 1, a 0, -a 3, a 2;
     a 2, a 3, a 0, -a 1;
     a 3, -a 2, a 1, a 0]

theorem quaternion_transpose_mul (a : Fin 4 → ℤ) :
    (quaternionMatrix a)ᵀ * quaternionMatrix a =
      (∑ i, a i ^ 2) • (1 : Matrix (Fin 4) (Fin 4) ℤ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [quaternionMatrix, Matrix.mul_apply, Fin.sum_univ_succ] <;> ring

theorem quaternion_mul_transpose (a : Fin 4 → ℤ) :
    quaternionMatrix a * (quaternionMatrix a)ᵀ =
      (∑ i, a i ^ 2) • (1 : Matrix (Fin 4) (Fin 4) ℤ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [quaternionMatrix, Matrix.mul_apply, Fin.sum_univ_succ] <;> ring

end DaviesH2

end

-- DaviesGaussPositive
section

open Finset Matrix ComplexConjugate
open scoped Matrix BigOperators

namespace OMA.DaviesGauss

open DaviesH2

private theorem mod_neg_similarity (q : ℕ) [NeZero q] :
    ∃ A : Matrix (Fin 4) (Fin 4) (ZMod q),
      Aᵀ * A = -1 ∧ A * Aᵀ = -1 := by
  obtain ⟨a, b, c, d, hr⟩ := Nat.sum_four_squares (q - 1)
  let u : Fin 4 → ℤ := ![(a : ℤ), (b : ℤ), (c : ℤ), (d : ℤ)]
  have hu : (∑ i, u i ^ 2) = ((q - 1 : ℕ) : ℤ) := by
    simpa [u, Fin.sum_univ_succ, add_assoc] using congrArg (fun n : ℕ => (n : ℤ)) hr
  have hq : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hcast : (((q - 1 : ℕ) : ℤ) : ZMod q) = -1 := by
    simp [Nat.cast_sub hq]
  let φ : Matrix (Fin 4) (Fin 4) ℤ →+* Matrix (Fin 4) (Fin 4) (ZMod q) :=
    (Int.castRingHom (ZMod q)).mapMatrix
  have ht (M : Matrix (Fin 4) (Fin 4) ℤ) : φ Mᵀ = (φ M)ᵀ := rfl
  have hsmul : φ (((q - 1 : ℕ) : ℤ) • (1 : Matrix (Fin 4) (Fin 4) ℤ)) = -1 := by
    ext i j
    change ((((q - 1 : ℕ) : ℤ) * (1 : Matrix (Fin 4) (Fin 4) ℤ) i j : ℤ) : ZMod q) = _
    simp only [Int.cast_mul, hcast, neg_mul, one_mul, Matrix.neg_apply]
    by_cases h : i = j <;> simp [Matrix.one_apply, h]
  refine ⟨φ (quaternionMatrix u), ?_, ?_⟩
  · simpa only [map_mul, ht, hu, hsmul] using congrArg φ (quaternion_transpose_mul u)
  · simpa only [map_mul, ht, hu, hsmul] using congrArg φ (quaternion_mul_transpose u)

private theorem exists_neg_squares_equiv (q : ℕ) [NeZero q] :
    ∃ e : (Fin 4 → ZMod q) ≃ (Fin 4 → ZMod q),
      ∀ x, (∑ i, (e x i) ^ 2) = -∑ i, (x i) ^ 2 := by
  obtain ⟨A, hleft, hright⟩ := mod_neg_similarity q
  let e : (Fin 4 → ZMod q) ≃ (Fin 4 → ZMod q) :=
    { toFun := fun x => A *ᵥ x
      invFun := fun x => (-Aᵀ) *ᵥ x
      left_inv := fun x => by
        change (-Aᵀ) *ᵥ (A *ᵥ x) = x
        rw [mulVec_mulVec, neg_mul, hleft, neg_neg, one_mulVec]
      right_inv := fun x => by
        change A *ᵥ ((-Aᵀ) *ᵥ x) = x
        rw [mulVec_mulVec, mul_neg, hright, neg_neg, one_mulVec] }
  refine ⟨e, fun x => ?_⟩
  simp only [pow_two]
  change (A *ᵥ x) ⬝ᵥ (A *ᵥ x) = -(x ⬝ᵥ x)
  rw [← Matrix.dotProduct_transpose_mulVec, Matrix.mulVec_mulVec, hleft, Matrix.neg_mulVec,
    Matrix.one_mulVec, dotProduct_neg]

private theorem fourfold_modComplete (q : ℕ) [NeZero q] (a : ZMod q) :
    modComplete q a 0 ^ 4 = ∑ x : Fin 4 → ZMod q, ZMod.stdAddChar (a * ∑ i, x i ^ 2) := by
  classical
  calc
    _ = ∏ _ : Fin 4, ∑ y : ZMod q, ZMod.stdAddChar (a * y ^ 2) := by simp [modComplete]
    _ = ∑ x : Fin 4 → ZMod q, ∏ i, ZMod.stdAddChar (a * x i ^ 2) := Fintype.prod_sum _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.mul_sum]
      simp [Fin.sum_univ_succ, Fin.prod_univ_succ, AddChar.map_add_eq_mul]

private theorem conjugate_stdChar {q : ℕ} [NeZero q] (x : ZMod q) :
    conj (ZMod.stdAddChar x) = ZMod.stdAddChar (-x) := by
  change conj (ZMod.toCircle x : ℂ) = ((ZMod.toCircle (-x) : Circle) : ℂ)
  rw [AddChar.map_neg_eq_inv, Circle.coe_inv_eq_conj]

private theorem fourfold_modComplete_real (q : ℕ) [NeZero q] (a : ZMod q) :
    conj (modComplete q a 0 ^ 4) = modComplete q a 0 ^ 4 := by
  obtain ⟨e, he⟩ := exists_neg_squares_equiv q
  rw [fourfold_modComplete, map_sum]
  calc
    _ = ∑ x : Fin 4 → ZMod q, ZMod.stdAddChar (a * ∑ i, (e x i) ^ 2) := by
      apply Finset.sum_congr rfl
      intro x _
      rw [he, mul_neg, conjugate_stdChar]
    _ = _ := Equiv.sum_comp e (fun x : Fin 4 → ZMod q => ZMod.stdAddChar (a * ∑ i, x i ^ 2))

/-- The eighth power of a complete quadratic sum without a linear term is a nonnegative real. -/
theorem modComplete_eighth_nonneg (q : ℕ) [NeZero q] (a : ZMod q) :
    ∃ v : ℝ, 0 ≤ v ∧ modComplete q a 0 ^ 8 = (v : ℂ) := by
  let z := modComplete q a 0 ^ 4
  have him : z.im = 0 := by
    have h := congrArg Complex.im (fourfold_modComplete_real q a)
    change (conj z).im = z.im at h
    rw [Complex.conj_im] at h
    linarith
  have hz : z = (z.re : ℂ) := by
    apply Complex.ext <;> simp [him]
  refine ⟨z.re ^ 2, sq_nonneg _, ?_⟩
  rw [show (8 : ℕ) = 4 * 2 by decide, pow_mul]
  change z ^ 2 = ((z.re ^ 2 : ℝ) : ℂ)
  rw [Complex.ofReal_pow, ← hz]

theorem modComplete_multiple_eight_nonneg (q : ℕ) [NeZero q] (a : ZMod q) (b : ℕ) :
    ∃ v : ℝ, 0 ≤ v ∧ modComplete q a 0 ^ (8 * b) = (v : ℂ) := by
  obtain ⟨v, hv, hg⟩ := modComplete_eighth_nonneg q a
  refine ⟨v ^ b, pow_nonneg hv _, ?_⟩
  rw [pow_mul, hg, Complex.ofReal_pow]

theorem modComplete_modulus_one (a : ZMod 1) : modComplete 1 a 0 = 1 := by
  have ha : a = 0 := Subsingleton.elim _ _
  simp [modComplete, ha]


end OMA.DaviesGauss

end

-- DaviesScalarShellMass
section

namespace DaviesH2

open Finset OMA.DaviesGauss

theorem shellPhase_int (x : ℤ) : shellPhase (x : ℝ) = 1 := by
  unfold shellPhase
  have h := Complex.exp_int_mul_two_pi_mul_I x
  convert h using 2
  push_cast
  ring

private theorem arithmeticCoreFactor_nonnegative {k q p N : ℕ} [NeZero q]
    (h8 : 8 ∣ 2*(k+1)) (hdiv : q ∣ N) :
    ∃ v : ℝ, 0 ≤ v ∧ arithmeticCoreFactor k q p N = (v : ℂ) := by
  obtain ⟨a,ha⟩ := hdiv
  obtain ⟨b,hb⟩ := h8
  have hq : (0 : ℝ) < q := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
  have hphase : shellPhase (-(N : ℝ)*((p : ℝ)/q)) = 1 := by
    have he : -(N : ℝ)*((p : ℝ)/q) = ((-(a : ℤ)*(p : ℤ) : ℤ) : ℝ) := by
      rw [ha]
      push_cast
      field_simp
    rw [he]
    exact shellPhase_int _
  obtain ⟨v,hv,hg⟩ := modComplete_multiple_eight_nonneg q (p : ZMod q) b
  refine ⟨v/(q : ℝ)^(8*b),by positivity,?_⟩
  rw [arithmeticCoreFactor,hphase,one_mul,hb,div_pow,hg]
  push_cast
  rfl

private theorem coreFactorAt_one_zero (k N : ℕ) : coreFactorAt k N (1,0) = 1 := by
  simp [coreFactorAt,arithmeticCoreFactor,modComplete_modulus_one,shellPhase]

theorem shellArithmetic_nonnegative {k Q N : ℕ} (h8 : 8 ∣ 2*(k+1))
    (hDiv : Q.factorial ∣ N) :
    (shellArithmetic k Q N).im = 0 ∧ 1 ≤ (shellArithmetic k Q N).re := by
  let s := ((coreArcIndices Q).erase (1,1)).erase (1,0)
  have h (i : ℕ × ℕ) (hi : i ∈ s) :
      ∃ v : ℝ, 0 ≤ v ∧ coreFactorAt k N i = (v : ℂ) := by
    rcases i with ⟨q,p⟩
    have hc := (mem_coreArcIndices.mp ((Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).2))
    have hq : 0 < q := hc.1
    let : NeZero q := ⟨hq.ne'⟩
    have hdiv := (Nat.dvd_factorial hq hc.2.1).trans hDiv
    simpa [coreFactorAt,hq] using (arithmeticCoreFactor_nonnegative (p := p) h8 hdiv)
  change (coreFactorAt k N (1,0) + ∑ i ∈ s, coreFactorAt k N i).im = 0 ∧
    1 ≤ (coreFactorAt k N (1,0) + ∑ i ∈ s, coreFactorAt k N i).re
  rw [coreFactorAt_one_zero,Complex.add_im,Complex.add_re,Complex.one_im,zero_add,
    Complex.one_re,Complex.im_sum,Complex.re_sum,le_add_iff_nonneg_right]
  exact ⟨Finset.sum_eq_zero fun i hi => by
      obtain ⟨v,_,he⟩ := h i hi
      rw [he,Complex.ofReal_im],
    Finset.sum_nonneg fun i hi => by
      obtain ⟨v,hv,he⟩ := h i hi
      rw [he,Complex.ofReal_re]
      exact hv⟩

theorem fullShell_divisible_mass {k : ℕ} (hk : 3 ≤ k) (h8 : 8 ∣ 2*(k+1))
    (hI : 0 < (centralArcIntegral k 0).re) :
    ∃ D : ℕ, 0 < D ∧ ∃ κ > (0 : ℝ), ∀ᶠ N : ℕ in Filter.atTop, D ∣ N →
      κ*(N : ℝ)^k ≤ (fullShell (2*(k+1)) N).card :=
  fullShell_lower_bound_multiples hk hI (fun _ _ _ h => shellArithmetic_nonnegative h8 h)

/-- All scaled shell displacements have the same squared length; each
unscaled radius lies in the uniform shell-count divisibility class. -/
theorem exists_scalar_shell_radii {q D T : ℕ} (hq : 0 < q) (hD : 0 < D) (B : ℕ) :
    ∃ N : ℕ, max 1 B ≤ N ∧ ∃ r : Fin T → ℕ, ∀ t,
      max 1 B ≤ r t ∧ D ∣ r t ∧ (q^t.val)^2*r t = N ∧
        (q : ℝ)^t.val * Real.sqrt (r t : ℝ) = Real.sqrt (N : ℝ) := by
  let K := max 1 B
  let N := D*q^(2*T)*K
  let r (t : Fin T) := D*q^(2*(T-t.val))*K
  have hlarge (a : ℕ) : K ≤ D*q^a*K := by
    have h₁ : 1 ≤ D*q^a := Nat.succ_le_of_lt (by positivity : 0 < D*q^a)
    simpa only [one_mul] using Nat.mul_le_mul_right K h₁
  have hmul (t : Fin T) : (q^t.val)^2*r t = N := by
    have ht : t.val ≤ T := t.isLt.le
    have he : t.val*2 + 2*(T-t.val) = 2*T := by omega
    dsimp [N,r]
    rw [← pow_mul]
    calc
      _ = D*(q^(t.val*2)*q^(2*(T-t.val)))*K := by ring
      _ = _ := by rw [← pow_add,he]
  refine ⟨N,hlarge _,r,fun t => ⟨hlarge _,?_,hmul t,?_⟩⟩
  · exact ⟨q^(2*(T-t.val))*K, by dsimp [r]; ring⟩
  · have hs : ((q : ℝ)^t.val)^2*(r t : ℝ) = (N : ℝ) := by exact_mod_cast hmul t
    rw [← hs, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]

end DaviesH2

end

-- DaviesJitter
section



namespace DaviesH2

open Finset

noncomputable def cellStep (shift displacement : ℝ) : ℤ :=
  ⌊shift + displacement⌋ - ⌊shift⌋

theorem cellStep_sub (shift displacement : ℝ) :
    (cellStep shift displacement : ℝ) - displacement =
      Int.fract shift - Int.fract (shift + displacement) := by
  simp only [cellStep, Int.cast_sub, Int.fract]
  ring

theorem abs_cellStep_sub_le (shift displacement : ℝ) :
    |(cellStep shift displacement : ℝ) - displacement| ≤ 1 := by
  rw [cellStep_sub, abs_le]
  constructor <;> linarith [Int.fract_nonneg shift, Int.fract_lt_one shift,
    Int.fract_nonneg (shift + displacement), Int.fract_lt_one (shift + displacement)]

theorem rounded_phase_decompose {ι : Type*} [Fintype ι] (φ shift v : ι → ℝ) :
    (∑ i, φ i * (cellStep (shift i) (v i) : ℝ)) =
      (∑ i, φ i * v i) + (∑ i, φ i * Int.fract (shift i)) -
        (∑ i, φ i * Int.fract (shift i + v i)) := by
  rw [← sum_add_distrib, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  have h := cellStep_sub (shift i) (v i)
  linear_combination φ i * h

theorem rounded_cos_near_lattice {ι : Type*} [Fintype ι]
    (φ shift v : ι → ℝ) (a : ι → ℤ) :
    |Real.cos (2 * Real.pi * ∑ i, φ i * (cellStep (shift i) (v i) : ℝ)) -
      Real.cos (2 * Real.pi * ∑ i, (φ i - (a i : ℝ)) * v i)| ≤
        2 * Real.pi * ∑ i, |φ i - (a i : ℝ)| := by
  let z (i : ι) := cellStep (shift i) (v i)
  let η (i : ι) := φ i - (a i : ℝ)
  have hsplit : (∑ i, φ i * (z i : ℝ)) =
      (∑ i, η i * (z i : ℝ)) + ((∑ i, a i * z i : ℤ) : ℝ) := by
    push_cast
    rw [← sum_add_distrib]
    exact sum_congr rfl fun i _ => by dsimp [η]; ring
  change |Real.cos (2 * Real.pi * ∑ i, φ i * (z i : ℝ)) -
    Real.cos (2 * Real.pi * ∑ i, η i * v i)| ≤ 2 * Real.pi * ∑ i, |η i|
  rw [hsplit, mul_add, mul_comm (2 * Real.pi) (((∑ i, a i * z i : ℤ) : ℝ)),
    Real.cos_add_int_mul_two_pi]
  apply (Real.abs_cos_sub_cos_le _ _).trans
  rw [← mul_sub, ← sum_sub_distrib, abs_mul, abs_of_pos (by positivity)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    |∑ i, (η i * (z i : ℝ) - η i * v i)| ≤
        (∑ i, |η i * (z i : ℝ) - η i * v i|) := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, |η i| := by
      apply sum_le_sum
      intro i _
      rw [← mul_sub, abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (abs_cellStep_sub_le _ _)

end DaviesH2

end

-- DaviesScalarSpectral
section

open Finset

namespace DaviesH2

/-- At a good scalar sample, either the rescaled frequency is near an integer point,
or it stays far from every grid with denominator dividing the common denominator. -/
theorem scalar_spectral_branch {d q T : ℕ} (hq : 0 < q) (t : Fin T)
    {D R r common : ℝ} (hD : 0 ≤ D) (hr : 0 < r)
    (hscale : (q : ℝ) ^ t.val * r = common) (hDR : (d : ℝ) * R ^ 2 ≤ D ^ 2)
    (θ : Fin d → ℝ)
    (hgood : ∀ z : Fin d → ℤ, (∃ j, ¬ (q : ℤ) ∣ z j) →
      ∃ j, D / common < |θ j - (z j : ℝ) / (q : ℝ) ^ (t.val + 1)|) :
    let φ (j : Fin d) : ℝ := (q : ℝ) ^ t.val * θ j
    (∃ a : Fin d → ℤ, (∀ j, r * |φ j - (a j : ℝ)| ≤ D) ∧
      ‖(WithLp.toLp 2 (fun j => r * (φ j - (a j : ℝ))) : EuclideanSpace ℝ (Fin d))‖ ≤
        Real.sqrt (d : ℝ) * D ∧
      ∀ shift v : Fin d → ℝ,
        |Real.cos (2 * Real.pi * ∑ j, φ j * (cellStep (shift j) (r * v j) : ℝ)) -
          Real.cos (2 * Real.pi * ∑ j, (r * (φ j - (a j : ℝ))) * v j)| ≤
            2 * Real.pi * (d : ℝ) * D / r) ∨
    ((∀ p : ℕ, 0 < p → p ∣ q → ∀ z : Fin d → ℤ,
      (d : ℝ) * R ^ 2 ≤ ∑ j, r ^ 2 * ((z j : ℝ) / (p : ℝ) - φ j) ^ 2) ∧
      ∀ a : Fin d → ℤ,
        D < ‖(WithLp.toLp 2 (fun j => r * (φ j + (a j : ℝ))) : EuclideanSpace ℝ (Fin d))‖) := by
  classical
  let s : ℝ := (q : ℝ) ^ t.val
  let φ (j : Fin d) : ℝ := s * θ j
  have hqR : 0 < (q : ℝ) := Nat.cast_pos.mpr hq
  have hs : 0 < s := pow_pos hqR _
  have hc : 0 < common := by
    rw [← hscale]
    exact mul_pos hs hr
  by_cases hnear : ∃ a : Fin d → ℤ, ∀ j, r * |φ j - (a j : ℝ)| ≤ D
  · obtain ⟨a, ha⟩ := hnear
    refine Or.inl ⟨a, ha, ?_, ?_⟩
    · change ‖(WithLp.toLp 2 (fun j => r * (φ j - (a j : ℝ))) : EuclideanSpace ℝ (Fin d))‖ ≤
        Real.sqrt (d : ℝ) * D
      apply le_of_sq_le_sq _ (by positivity)
      rw [EuclideanSpace.real_norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
      change (∑ j : Fin d, (r * (φ j - (a j : ℝ))) ^ 2) ≤ (d : ℝ) * D ^ 2
      calc
        _ ≤ ∑ _ : Fin d, D ^ 2 := by
          apply Finset.sum_le_sum
          intro j _
          have hj := pow_le_pow_left₀ (mul_nonneg hr.le (abs_nonneg _)) (ha j) 2
          simpa only [mul_pow, sq_abs] using hj
        _ = _ := by simp [nsmul_eq_mul]
    · intro shift v
      have hc' := rounded_cos_near_lattice φ shift (fun j => r * v j) a
      have hphase : (∑ j : Fin d, (φ j - (a j : ℝ)) * (r * v j)) =
          ∑ j, (r * (φ j - (a j : ℝ))) * v j := by
        apply Finset.sum_congr rfl
        intro j _
        ring
      rw [hphase] at hc'
      have habs : (∑ j : Fin d, |φ j - (a j : ℝ)|) ≤ (d : ℝ) * (D / r) := by
        calc
          _ ≤ ∑ _ : Fin d, D / r := by
            refine Finset.sum_le_sum fun j _ => (le_div_iff₀ hr).mpr ?_
            simpa only [mul_comm (|φ j - (a j : ℝ)|)] using ha j
          _ = _ := by simp [nsmul_eq_mul]
      exact hc'.trans <|
        (mul_le_mul_of_nonneg_left habs (by positivity : 0 ≤ 2 * Real.pi)).trans_eq (by ring)
  · have hfar_int (a : Fin d → ℤ) : ∃ j, D < r * |φ j - (a j : ℝ)| := by
      by_contra! h
      exact hnear ⟨a, h⟩
    have hfar_grid (z : Fin d → ℤ) : ∃ j, D < r * |φ j - (z j : ℝ) / (q : ℝ)| := by
      by_cases hf : ∃ j, ¬ (q : ℤ) ∣ z j
      · obtain ⟨j, hj⟩ := hgood z hf
        have hmul := (div_lt_iff₀ hc).mp hj
        have hrescale : s * (θ j - (z j : ℝ) / (q : ℝ) ^ (t.val + 1)) =
            φ j - (z j : ℝ) / (q : ℝ) := by
          rw [pow_succ]
          change s * (θ j - (z j : ℝ) / (s * (q : ℝ))) = s * θ j - (z j : ℝ) / (q : ℝ)
          field_simp
        refine ⟨j, ?_⟩
        rw [← hrescale, abs_mul, abs_of_pos hs, ← mul_assoc, mul_comm r s]
        change D < ((q : ℝ) ^ t.val * r) * _
        rw [hscale]
        simpa only [mul_comm common] using hmul
      · push Not at hf
        choose a ha using hf
        obtain ⟨j, hj⟩ := hfar_int a
        refine ⟨j, ?_⟩
        have hqj : (z j : ℝ) / (q : ℝ) = (a j : ℝ) := by
          rw [ha j]
          push_cast
          field_simp
        simpa only [hqj] using hj
    refine Or.inr ⟨?_, ?_⟩
    · intro p hp hdvd z
      obtain ⟨n, hn⟩ := hdvd
      let w (j : Fin d) : ℤ := (n : ℤ) * z j
      obtain ⟨j, hj⟩ := hfar_grid w
      have hpR : 0 < (p : ℝ) := Nat.cast_pos.mpr hp
      have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr (by
        by_contra! h
        have hn0 : n = 0 := by omega
        rw [hn0, mul_zero] at hn
        omega)
      have hw : (w j : ℝ) / (q : ℝ) = (z j : ℝ) / (p : ℝ) := by
        dsimp [w]
        rw [hn]
        push_cast
        field_simp
      rw [hw, abs_sub_comm (φ j)] at hj
      have hjsq : D ^ 2 < r ^ 2 * ((z j : ℝ) / (p : ℝ) - φ j) ^ 2 := by
        simpa only [mul_pow, sq_abs] using pow_lt_pow_left₀ hj hD (by decide : (2 : ℕ) ≠ 0)
      exact hDR.trans (hjsq.le.trans (Finset.single_le_sum
        (fun k _ => mul_nonneg (sq_nonneg r) (sq_nonneg ((z k : ℝ) / (p : ℝ) - φ k)))
        (Finset.mem_univ j)))
    · intro a
      let x : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun j => r * (φ j + (a j : ℝ)))
      obtain ⟨j, hj⟩ := hfar_int (fun j => -a j)
      have hjsq : D ^ 2 < x j ^ 2 := by
        simpa only [x, Int.cast_neg, sub_neg_eq_add, mul_pow, sq_abs] using
          pow_lt_pow_left₀ hj hD (by decide : (2 : ℕ) ≠ 0)
      have hsum : x j ^ 2 ≤ ‖x‖ ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq]
        exact Finset.single_le_sum (fun k _ => sq_nonneg (x k)) (Finset.mem_univ j)
      change D < ‖x‖
      by_contra! hx
      exact (not_lt_of_ge (pow_le_pow_left₀ (norm_nonneg _) hx 2)) (hjsq.trans_le hsum)


end DaviesH2

end

-- DaviesScalarGrid
section

namespace DaviesH2

open Finset

/-- A point can be close to the new points of at most one of finitely many
nested denominator grids. All of the closeness tests are in the original
coordinates. -/
theorem scalar_grid_bad_count {d q T : ℕ} (hq : 0 < q) {η : ℝ} (hη : 0 ≤ η)
    (hsep : 2*η*(q : ℝ)^T < 1) (θ : Fin d → ℝ) :
    ∃ bad : Finset (Fin T), bad.card ≤ 1 ∧
      ∀ t ∉ bad, ∀ z : Fin d → ℤ, (∃ j, ¬ (q : ℤ) ∣ z j) →
        ∃ j, η < |θ j-(z j : ℝ)/(q : ℝ)^(t.val+1)| := by
  classical
  let P (t : Fin T) := ∃ z : Fin d → ℤ, (∃ j, ¬ (q : ℤ) ∣ z j) ∧
    ∀ j, |θ j-(z j : ℝ)/(q : ℝ)^(t.val+1)| ≤ η
  let bad := Finset.univ.filter P
  have hq0 : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hsep' (t : Fin T) : 2*η*(q : ℝ)^(t.val+1) < 1 :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hq1 (by omega)) (by positivity)).trans_lt hsep
  have hlt (s t : Fin T) (hst : s < t) (hs : P s) (ht : P t) : False := by
    obtain ⟨x,_,hx⟩ := hs
    obtain ⟨y,⟨j,hj⟩,hy⟩ := ht
    let e := t.val-s.val
    have he : 1 ≤ e := by dsimp [e]; omega
    have ht_eq : t.val+1 = (s.val+1)+e := by dsimp [e]; omega
    have hdiff : |(x j : ℝ)/(q : ℝ)^(s.val+1) - (y j : ℝ)/(q : ℝ)^(t.val+1)| ≤ 2*η := by
      have h := abs_sub_le ((x j : ℝ)/(q : ℝ)^(s.val+1)) (θ j)
        ((y j : ℝ)/(q : ℝ)^(t.val+1))
      rw [abs_sub_comm ((x j : ℝ)/(q : ℝ)^(s.val+1)) (θ j)] at h
      linarith only [h,hx j,hy j]
    have hmul : |(q : ℝ)^e*(x j : ℝ)-(y j : ℝ)| < 1 := by
      have hscale : (q : ℝ)^(t.val+1) *
        ((x j : ℝ)/(q : ℝ)^(s.val+1)-(y j : ℝ)/(q : ℝ)^(t.val+1)) =
          (q : ℝ)^e*(x j : ℝ)-(y j : ℝ) := by
        rw [ht_eq,pow_add]
        field_simp
      rw [← hscale,abs_mul,abs_of_pos (pow_pos hq0 _)]
      exact (mul_le_mul_of_nonneg_left hdiff (by positivity)).trans_lt (by
        simpa only [mul_comm ((q : ℝ)^(t.val+1))] using hsep' t)
    have hiz : |(q : ℤ)^e*x j-y j| < 1 := by exact_mod_cast hmul
    have hyj : y j = (q : ℤ)^e*x j := by
      obtain ⟨h₁,h₂⟩ := abs_lt.mp hiz
      omega
    exact hj (hyj ▸ dvd_mul_of_dvd_left (dvd_pow_self _ (show e ≠ 0 by omega)) _)
  have hcard : bad.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro s hs t ht
    rcases lt_trichotomy s t with h|h|h
    · exact (hlt s t h (Finset.mem_filter.mp hs).2 (Finset.mem_filter.mp ht).2).elim
    · exact h
    · exact (hlt t s h (Finset.mem_filter.mp ht).2 (Finset.mem_filter.mp hs).2).elim
  refine ⟨bad,hcard,fun t ht z hz => ?_⟩
  by_contra! h
  exact ht (Finset.mem_filter.mpr ⟨Finset.mem_univ _,z,hz,h⟩)

end DaviesH2

end

-- DaviesRoundedMultiplier
section

namespace DaviesH2

open MeasureTheory UnitAddTorus Finset
open scoped ComplexConjugate

private theorem cellShift_add {d : ℕ} (s x : Fin d → ℝ) :
    cellShift s + cellShift x = cellShift (s+x) := by
  ext j
  exact (AddCircle.coe_add (1 : ℝ) (s j) (x j)).symm

private theorem cellShift_representative {d : ℕ} (u : UnitAddTorus (Fin d)) :
    cellShift (fun j => cellRepresentative (u j)) = u := by
  ext j
  exact AddCircle.coe_equivIco

/-- The pointwise telescoping phase underlying the shared cell interpolation. -/
theorem rounded_multiplier_pointwise {d : ℕ} (φ x : Fin d → ℝ) (u : UnitAddTorus (Fin d)) :
    shellPhase (∑ j, φ j*x j) *
      (conj (fractionalPhase φ u)*fractionalPhase φ (u+cellShift x)) =
      shellPhase (∑ j, φ j*(cellStep (cellRepresentative (u j)) (x j) : ℝ)) := by
  let s (j : Fin d) := cellRepresentative (u j)
  have hu : cellShift s = u := cellShift_representative u
  have hx : u+cellShift x = cellShift (s+x) := by rw [← hu, cellShift_add]
  have hs (j : Fin d) : cellRepresentative (u j) = Int.fract (s j) := by
    have he : (s j : UnitAddCircle) = u j := congrFun hu j
    rw [← cellRepresentative_cast, he]
  have ht (j : Fin d) : cellRepresentative ((u+cellShift x) j) = Int.fract (s j+x j) := by
    rw [hx]
    exact cellRepresentative_cast _
  rw [rounded_phase_decompose φ s x]
  unfold fractionalPhase shellPhase
  simp_rw [hs, ht, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I,
    ← Complex.exp_add]
  apply congrArg Complex.exp
  push_cast
  ring

private theorem shellPhase_re (x : ℝ) : (shellPhase x).re = Real.cos (2*Real.pi*x) := by
  simp [shellPhase,Complex.exp_re,Complex.mul_re,Complex.mul_im]

/-- For a near-integer frequency the real multiplier approaches the
unrounded cosine uniformly in the displacement and the common cell shift. -/
theorem re_cellMultiplier_near_lattice {d : ℕ} (φ x : Fin d → ℝ) (a : Fin d → ℤ) :
    |(cellMultiplier φ x).re -
      Real.cos (2*Real.pi*∑ j, (φ j-(a j : ℝ))*x j)| ≤
      2*Real.pi*∑ j, |φ j-(a j : ℝ)| := by
  let c := Real.cos (2*Real.pi*∑ j, (φ j-(a j : ℝ))*x j)
  let b := 2*Real.pi*∑ j, |φ j-(a j : ℝ)|
  let g (u : UnitAddTorus (Fin d)) := shellPhase (∑ j, φ j*x j) *
    (conj (fractionalPhase φ u)*fractionalPhase φ (u+cellShift x))
  have hgM : Measurable g := by
    have h := measurable_fractionalPhase φ
    dsimp [g]
    fun_prop
  have hg : Integrable g := Integrable.of_bound hgM.aestronglyMeasurable 1
    (ae_of_all _ fun u => by simp [g,norm_fractionalPhase])
  have hb (u : UnitAddTorus (Fin d)) : |(g u).re-c| ≤ b := by
    dsimp only [g]
    rw [rounded_multiplier_pointwise, shellPhase_re]
    exact rounded_cos_near_lattice φ (fun j => cellRepresentative (u j)) x a
  have hreal : (cellMultiplier φ x).re = ∫ u, (g u).re := by
    have h := integral_re hg
    change (∫ u, (g u).re) = (∫ u, g u).re at h
    rw [h]
    simp [g,cellMultiplier,integral_const_mul]
  rw [hreal]
  change |(∫ u, (g u).re)-c| ≤ b
  have hf := norm_integral_le_of_norm_le_const (μ := volume) (f := fun u => (g u).re - c) (C := b)
    (ae_of_all _ fun u => by rw [Real.norm_eq_abs]; exact hb u)
  have hgR : Integrable (fun u => (g u).re) := hg.re
  have hμ : (volume : Measure (UnitAddTorus (Fin d))).real Set.univ = 1 := by
    rw [DaviesSpectral.torus_volume]
    simp [Measure.real]
  have hconst : (∫ _ : UnitAddTorus (Fin d), c) = c := by rw [integral_const, hμ, one_smul]
  rw [integral_sub hgR (integrable_const c), hconst, hμ, mul_one] at hf
  simpa only [Real.norm_eq_abs] using hf

end DaviesH2

end

-- DaviesSphericalMultiplier
section

namespace DaviesH2

open MeasureTheory Finset Filter UnitAddTorus
open scoped ComplexConjugate InnerProductSpace Topology

noncomputable def scaledFrequency {d : ℕ} (r : ℝ) (φ : Fin d → ℝ) :
    EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun i => r*φ i)

private theorem inner_scaledFrequency {d : ℕ} (r : ℝ) (φ : Fin d → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    inner ℝ (scaledFrequency r φ) x = ∑ i, φ i*(r*x i) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  unfold dotProduct scaledFrequency
  apply Finset.sum_congr rfl
  intro i _
  simp [mul_assoc,mul_left_comm,mul_comm]

theorem angularRatio_eq_omega {d : ℕ} (hd : 3 ≤ d) (ξ : EuclideanSpace ℝ (Fin d)) :
    angularRatio ξ = DaviesCert.omegaD d ‖ξ‖ := by
  let j : Fin d := ⟨0,by omega⟩
  let μ := centralSphereProbability d
  let : IsProbabilityMeasure μ := centralSphereProbability_isProbabilityMeasure (by omega)
  have h := DaviesSphereMoment.sphere_cosine_projection j hd μ
    (centralSphereProbability_norm d) (fun e => centralSphereProbability_preserving e)
    (2*Real.pi) ξ
  simpa [angularRatio,DaviesCert.omegaD,μ] using h

private theorem spherePhase_integral {d : ℕ} (hd : 0 < d)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    (∫ x, shellPhase (inner ℝ ξ x) ∂centralSphereProbability d) = (angularRatio ξ : ℂ) := by
  let μ := centralSphereProbability d
  let : IsProbabilityMeasure μ := centralSphereProbability_isProbabilityMeasure hd
  let f (x : EuclideanSpace ℝ (Fin d)) := shellPhase (inner ℝ ξ x)
  have hx : Continuous f := by unfold f shellPhase; fun_prop
  have hf : Integrable f μ := Integrable.of_bound hx.aestronglyMeasurable 1
    (ae_of_all _ fun x => (norm_shellPhase _).le)
  let n := LinearIsometryEquiv.neg ℝ (E := EuclideanSpace ℝ (Fin d))
  have hn (x : EuclideanSpace ℝ (Fin d)) : f (n x) = conj (f x) := by
    dsimp [f,n]
    rw [inner_neg_right]
    unfold shellPhase
    rw [← Complex.exp_conj]
    apply congrArg Complex.exp
    simp only [map_mul,Complex.conj_ofReal,Complex.conj_I]
    push_cast
    ring
  have h := (centralSphereProbability_preserving n).integral_comp n.toHomeomorph.measurableEmbedding f
  simp_rw [hn,integral_conj] at h
  have hi : (∫ x, f x ∂μ).im = 0 := by
    have hh := congrArg Complex.im h
    rw [Complex.conj_im] at hh
    linarith
  have hr := integral_re hf
  change (∫ x, (f x).re ∂μ) = (∫ x, f x ∂μ).re at hr
  have hφ : ∀ x, (f x).re = Real.cos (2*Real.pi*inner ℝ ξ x) := by
    intro x
    simp [f,shellPhase,Complex.exp_re,Complex.mul_re,Complex.mul_im]
  apply Complex.ext
  · rw [← hr]
    simp only [hφ,Complex.ofReal_re]
    rfl
  · exact hi

theorem measurable_integrable_cellMultiplier {d : ℕ} (φ : Fin d → ℝ) :
    Measurable (cellMultiplier φ) ∧ ∀ x, ‖cellMultiplier φ x‖ ≤ 1 := by
  constructor
  · rw [show cellMultiplier φ = fun x => ∑' n : Fin d → ℤ,
      (‖mFourierCoeff (fractionalPhase φ) n‖^2 : ℝ)*
        shellPhase (∑ i, (φ i+(n i : ℝ))*x i) from funext (cellMultiplier_tsum φ)]
    apply Measurable.tsum
    intro n
    unfold shellPhase
    fun_prop
  · intro x
    rw [cellMultiplier_tsum]
    apply tsum_of_norm_bounded (fractionalPhase_fourier_mass φ)
    intro n
    rw [norm_mul, norm_shellPhase,mul_one,Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _)]

noncomputable def sphericalCellMultiplier {d : ℕ} (r : ℝ) (φ : Fin d → ℝ) : ℝ :=
  (∫ x, cellMultiplier φ (fun i => r*x i) ∂centralSphereProbability d).re

theorem abs_sphericalCellMultiplier_le_one {d : ℕ} (hd : 0 < d) (r : ℝ) (φ : Fin d → ℝ) :
    |sphericalCellMultiplier r φ| ≤ 1 := by
  let μ := centralSphereProbability d
  let : IsProbabilityMeasure μ := centralSphereProbability_isProbabilityMeasure hd
  unfold sphericalCellMultiplier
  refine (Complex.abs_re_le_norm _).trans ?_
  simpa [μ] using norm_integral_le_of_norm_le_const (μ := μ) (C := 1)
    (f := fun x => cellMultiplier φ (fun i => r*x i))
    (ae_of_all _ fun _ => (measurable_integrable_cellMultiplier φ).2 _)

theorem sphericalCellMultiplier_far {d : ℕ} (hd : 3 ≤ d) {r : ℝ} {φ : Fin d → ℝ} {ε : ℝ}
    (h : ∀ n : Fin d → ℤ, |DaviesCert.omegaD d
      ‖scaledFrequency r (fun i => φ i+(n i : ℝ))‖| ≤ ε) :
    |sphericalCellMultiplier r φ| ≤ ε := by
  let μ := centralSphereProbability d
  let : IsProbabilityMeasure μ := centralSphereProbability_isProbabilityMeasure (by omega)
  have hmeas : Measurable (fun x : EuclideanSpace ℝ (Fin d) => fun i => r*x i) := by fun_prop
  unfold sphericalCellMultiplier
  refine (Complex.abs_re_le_norm _).trans (integral_cellMultiplier_le (μ := μ) φ _ hmeas ?_)
  intro n
  simp_rw [← inner_scaledFrequency r (fun i => φ i+(n i : ℝ))]
  rw [spherePhase_integral (by omega),Complex.norm_real,Real.norm_eq_abs,angularRatio_eq_omega hd]
  exact h n

theorem sphericalCellMultiplier_near {d : ℕ} (hd : 0 < d) (r : ℝ)
    (φ : Fin d → ℝ) (a : Fin d → ℤ) :
    |sphericalCellMultiplier r φ -
      angularRatio (scaledFrequency r (fun i => φ i-(a i : ℝ)))| ≤
      2*Real.pi*∑ i, |φ i-(a i : ℝ)| := by
  let μ := centralSphereProbability d
  let : IsProbabilityMeasure μ := centralSphereProbability_isProbabilityMeasure hd
  let F (x : EuclideanSpace ℝ (Fin d)) := cellMultiplier φ (fun i => r*x i)
  let c (x : EuclideanSpace ℝ (Fin d)) := Real.cos (2*Real.pi*inner ℝ
    (scaledFrequency r (fun i => φ i-(a i : ℝ))) x)
  let b := (2*Real.pi*∑ i, |φ i-(a i : ℝ)|)
  have hm := (measurable_integrable_cellMultiplier φ).1
  have hF : Integrable F μ := Integrable.of_bound
    (hm.comp (by fun_prop : Measurable (fun x : EuclideanSpace ℝ (Fin d) => fun i => r*x i))).aestronglyMeasurable
    1 (ae_of_all _ fun x => (measurable_integrable_cellMultiplier φ).2 _)
  have hC : Integrable c μ := Integrable.of_bound
    (by unfold c; fun_prop) 1 (ae_of_all _ fun x => by
      dsimp [c]; exact (Real.norm_eq_abs _).symm ▸ Real.abs_cos_le_one _)
  have hr := integral_re hF
  change (∫ x, (F x).re ∂μ) = (∫ x, F x ∂μ).re at hr
  change |(∫ x, F x ∂μ).re - (∫ x, c x ∂μ)| ≤ b
  have hFR : Integrable (fun x => (F x).re) μ := hF.re
  rw [← hr, ← integral_sub hFR hC]
  have h := norm_integral_le_of_norm_le_const (μ := μ) (C := b)
    (f := fun x => (F x).re-c x) (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs]
      dsimp only [F,c,b]
      rw [inner_scaledFrequency]
      exact re_cellMultiplier_near_lattice φ (fun i => r*x i) a)
  simpa [Real.norm_eq_abs,measureReal_def] using h

end DaviesH2

end

-- DaviesDiscreteSpectrum
section

-- Discrete DFT infrastructure reused from the public Davies R1 assembly.
namespace OMA.R_Erdos704_erdos_704_variants_davies_lower_R1

open Filter Finset Real Complex
open scoped BigOperators ComplexConjugate


private noncomputable def residueCharacter {d M : ℕ} [NeZero M] (w : Fin d → ZMod M) :
    AddChar (Fin d → ZMod M) ℂ where
  toFun x := ZMod.stdAddChar (∑ i, x i * w i)
  map_zero_eq_one' := by simp
  map_add_eq_mul' x y := by simp [Pi.add_apply, add_mul, Finset.sum_add_distrib,
    AddChar.map_add_eq_mul]

private theorem residueCharacter_exp {d M : ℕ} [NeZero M] (w x : Fin d → ZMod M) :
    residueCharacter w x = Complex.exp (2 * Real.pi * Complex.I *
      ∑ i, ((x i).val : ℝ) * ((w i).val : ℝ) / (M : ℝ)) := by
  rw [show residueCharacter w x = ZMod.stdAddChar (∑ i, x i * w i) from rfl]
  have hcast : ((↑(∑ i, ((x i).val : ℤ) * (w i).val)) : ZMod M) = ∑ i, x i * w i := by
    push_cast
    simp
  rw [← hcast, ZMod.stdAddChar_coe]
  push_cast
  congr 1
  rw [← Finset.sum_div]
  ring

private theorem residueCharacter_swap {d M : ℕ} [NeZero M] (w x : Fin d → ZMod M) :
    residueCharacter w x = residueCharacter x w := by
  simp [residueCharacter, mul_comm]

private theorem residueCharacter_sum {d M : ℕ} [NeZero M] (x : Fin d → ZMod M) :
    (∑ w : Fin d → ZMod M, residueCharacter w x) = if x = 0 then ((M : ℂ) ^ d) else 0 := by
  simp_rw [residueCharacter_swap _ x]
  split_ifs with hx
  · subst x
    simp [residueCharacter, ZMod.card]
  · apply AddChar.sum_eq_zero_of_ne_one
    intro h
    apply hx
    funext i
    let e : Fin d → ZMod M := Pi.single i 1
    have hi := DFunLike.congr_fun h e
    have hsum : (∑ j, e j * x j) = x i := by
      rw [Finset.sum_eq_single i]
      · simp [e]
      · intro j _ hj
        simp [e, Pi.single_eq_of_ne hj]
      · simp
    change ZMod.stdAddChar (∑ j, e j * x j) = 1 at hi

    rw [hsum, ← (ZMod.stdAddChar (N := M)).map_zero_eq_one, ZMod.injective_stdAddChar.eq_iff] at hi
    exact hi

private theorem residueCharacter_sub {d M : ℕ} [NeZero M] (w x y : Fin d → ZMod M) :
    residueCharacter w (y - x) = residueCharacter w y * starRingEnd ℂ (residueCharacter w x) := by
  rw [sub_eq_add_neg, AddChar.map_add_eq_mul, AddChar.map_neg_eq_inv, Complex.inv_eq_conj]
  exact (ZMod.toCircle (∑ i, x i * w i)).norm_coe



private theorem exp_zmod_product {M : ℕ} [NeZero M] (a b : ZMod M) :
    Complex.exp (2 * Real.pi * Complex.I * ((a.val : ℝ) * (b.val : ℝ) / (M : ℝ))) =
      ZMod.stdAddChar (a * b) := by
  have hcast : ((↑((a.val : ℤ) * b.val)) : ZMod M) = a * b := by
    simp
  rw [← hcast, ZMod.stdAddChar_coe]
  push_cast
  ring_nf

private theorem exp_two_pi_I_zmod_intCast {M : ℕ} [NeZero M] (z : ℤ) (c : ZMod M) :
    Complex.exp (2 * Real.pi * Complex.I * ((((z : ZMod M).val : ℝ) * (c.val : ℝ)) / (M : ℝ))) =
    Complex.exp (2 * Real.pi * Complex.I * ((z : ℝ) * ((c.val : ℝ) / (M : ℝ)))) := by
  have hcast : ((↑(z * (c.val : ℤ))) : ZMod M) = (z : ZMod M) * c := by
    simp
  rw [exp_zmod_product, ← hcast, ZMod.stdAddChar_coe]
  push_cast
  ring_nf


lemma pair_count_dft {d M : ℕ} [NeZero M] (A : Finset (Fin d → ZMod M)) (v : Fin d → ZMod M) :
    (((∑ x ∈ A, ∑ y ∈ A, if y - x = v then (1 : ℝ) else 0 : ℝ) : ℝ) : ℂ) =
    (1 / ((M : ℂ) ^ d)) *
      ∑ w : Fin d → ZMod M,
        (Complex.normSq (∑ x ∈ A, Complex.exp (2 * Real.pi * Complex.I *
          ∑ i : Fin d, ((x i).val : ℝ) * ((w i).val : ℝ) / (M : ℝ))) : ℂ) *
        starRingEnd ℂ (Complex.exp (2 * Real.pi * Complex.I *
          ∑ i : Fin d, ((v i).val : ℝ) * ((w i).val : ℝ) / (M : ℝ))) := by
  have hMd : ((M : ℂ) ^ d) ≠ 0 := pow_ne_zero d (Nat.cast_ne_zero.mpr (NeZero.ne M))
  let χ (w x : Fin d → ZMod M) : ℂ := residueCharacter w x
  have hind : ∀ x y : Fin d → ZMod M,
      ((if y - x = v then (1 : ℝ) else 0 : ℝ) : ℂ) =
      (1 / ((M : ℂ) ^ d)) * ∑ w : Fin d → ZMod M, χ w y * starRingEnd ℂ (χ w x) * starRingEnd ℂ (χ w v) := by
    intro x y
    have h1 : ∑ w : Fin d → ZMod M, χ w y * starRingEnd ℂ (χ w x) * starRingEnd ℂ (χ w v) =
        ∑ w : Fin d → ZMod M, χ w (y - x - v) := by
      refine Finset.sum_congr rfl fun w _ => ?_
      dsimp only [χ]
      rw [residueCharacter_sub, residueCharacter_sub w x y]
    rw [h1, residueCharacter_sum]
    by_cases h : y - x = v
    · have h0 : y - x - v = 0 := sub_eq_zero.mpr h
      simp [h, hMd]
    · have h0 : y - x - v ≠ 0 := sub_ne_zero.mpr h
      simp [h, h0]
  simp_rw [← residueCharacter_exp]
  conv_lhs => simp only [Complex.ofReal_sum]
  simp_rw [hind, ← Finset.mul_sum]
  congr 1
  trans ∑ x ∈ A, ∑ w : Fin d → ZMod M,
      ∑ y ∈ A, χ w y * starRingEnd ℂ (χ w x) * starRingEnd ℂ (χ w v)
  · refine Finset.sum_congr rfl fun x _ => Finset.sum_comm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => ?_
  have hnorm : ((Complex.normSq (∑ x ∈ A, χ w x) : ℝ) : ℂ) =
      (∑ y ∈ A, χ w y) * (∑ x ∈ A, starRingEnd ℂ (χ w x)) := by
    simpa only [map_sum] using (Complex.mul_conj (∑ x ∈ A, χ w x)).symm
  change ∑ x ∈ A, ∑ y ∈ A, χ w y * starRingEnd ℂ (χ w x) * starRingEnd ℂ (χ w v) =
      ((Complex.normSq (∑ x ∈ A, χ w x) : ℝ) : ℂ) * starRingEnd ℂ (χ w v)
  rw [hnorm]
  have hswap_xy : ∀ (a b : (Fin d → ZMod M) → ℂ) (c : ℂ),
      (∑ x ∈ A, ∑ y ∈ A, a y * b x * c) = ((∑ y ∈ A, a y) * (∑ x ∈ A, b x)) * c := by
    intro a b c
    rw [Finset.sum_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
  exact hswap_xy (fun y => χ w y) (fun x => starRingEnd ℂ (χ w x)) (starRingEnd ℂ (χ w v))


end OMA.R_Erdos704_erdos_704_variants_davies_lower_R1

namespace DaviesH2

open Finset
open OMA.R_Erdos704_erdos_704_variants_davies_lower_R1

noncomputable def latticeFrequency {d M : ℕ} (w : Fin d → ZMod M) (i : Fin d) : ℝ :=
  ((w i).val : ℝ)/(M : ℝ)

noncomputable def discreteWeight {d M : ℕ} (A : Finset (Fin d → ZMod M))
    (w : Fin d → ZMod M) : ℝ :=
  Complex.normSq (∑ x ∈ A, Complex.exp (2 * Real.pi * Complex.I *
    ∑ i : Fin d, ((x i).val : ℝ) * ((w i).val : ℝ) / (M : ℝ))) /
    ((M : ℝ)^d)^2

theorem discreteWeight_nonneg {d M : ℕ} (A : Finset (Fin d → ZMod M))
    (w : Fin d → ZMod M) : 0 ≤ discreteWeight A w := by
  unfold discreteWeight
  exact div_nonneg (Complex.normSq_nonneg _) (sq_nonneg _)

noncomputable def discreteCorr {d M : ℕ} [NeZero M] (A : Finset (Fin d → ZMod M)) (v : Fin d → ZMod M) : ℝ :=
  (∑ x, (if x ∈ A then (1 : ℝ) else 0) * (if x+v ∈ A then 1 else 0)) / (M : ℝ)^d

private theorem pair_count_eq_indicator {d M : ℕ} [NeZero M]
    (A : Finset (Fin d → ZMod M)) (v : Fin d → ZMod M) :
    (∑ x ∈ A, ∑ y ∈ A, if y-x=v then (1 : ℝ) else 0) =
      ∑ x, (if x∈A then (1 : ℝ) else 0)*(if x+v∈A then 1 else 0) := by
  classical
  have h (x : Fin d → ZMod M) : (∑ y ∈ A, if y-x=v then (1 : ℝ) else 0) =
      if x+v∈A then 1 else 0 := by
    simp only [sub_eq_iff_eq_add, add_comm v x]
    simp
  simp_rw [h]
  calc
    _ = ∑ x ∈ A, (if x∈A then (1 : ℝ) else 0)*(if x+v∈A then 1 else 0) := by
      exact Finset.sum_congr rfl fun x hx => by simp [hx]
    _ = _ := Finset.sum_subset (Finset.subset_univ A) (fun x _ hx => by simp [hx])

private theorem shellPhase_integerLift {d M : ℕ} [NeZero M]
    (w : Fin d → ZMod M) (u : Fin d → ℤ) :
    Complex.exp (2 * Real.pi * Complex.I *
      ∑ i : Fin d, ((((u i : ZMod M).val : ℝ) * ((w i).val : ℝ)) / (M : ℝ))) =
      shellPhase (∑ i, (u i : ℝ)*latticeFrequency w i) := by
  have h :
      Complex.exp (2 * Real.pi * Complex.I *
        ∑ i : Fin d, ((((u i : ZMod M).val : ℝ) * ((w i).val : ℝ)) / (M : ℝ))) =
      Complex.exp (2 * Real.pi * Complex.I *
        ∑ i : Fin d, (u i : ℝ)*(((w i).val : ℝ)/(M : ℝ))) := by
    simp only [Complex.ofReal_sum]
    rw [Finset.mul_sum,Finset.mul_sum,Complex.exp_sum,Complex.exp_sum]
    refine Finset.prod_congr rfl fun i _ => ?_
    have hi := exp_two_pi_I_zmod_intCast (u i) (w i)
    push_cast at hi ⊢
    exact hi
  rw [h]
  unfold shellPhase latticeFrequency
  apply congrArg Complex.exp
  push_cast
  ring

/-- Exact Fourier decomposition of the normalized real pair count. -/
theorem discreteCorr_spectrum {d M : ℕ} [NeZero M] (A : Finset (Fin d → ZMod M))
    (u : Fin d → ℤ) :
    discreteCorr A (fun i => (u i : ZMod M)) = ∑ w, discreteWeight A w *
      (shellPhase (∑ i, latticeFrequency w i*(u i : ℝ))).re := by
  let v : Fin d → ZMod M := fun i => u i
  let D := (M : ℝ)^d
  have hD : 0 < D := pow_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne M))) _
  have h := congrArg Complex.re (pair_count_dft A v)
  rw [pair_count_eq_indicator] at h
  have he (w : Fin d → ZMod M) :
      Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d,
        (((v i).val : ℝ) * ((w i).val : ℝ)) / (M : ℝ)) =
      shellPhase (∑ i, latticeFrequency w i*(u i : ℝ)) := by
    simpa only [v,mul_comm (latticeFrequency w _)] using shellPhase_integerLift w u
  simp_rw [he] at h
  have hDC : 1/((M : ℂ)^d) = ((1/D : ℝ) : ℂ) := by dsimp [D]; push_cast; rfl
  rw [hDC] at h
  simp only [Complex.ofReal_re,Complex.mul_re,Complex.ofReal_im,Complex.conj_re,
    zero_mul,sub_zero,Complex.re_sum] at h
  change ((∑ x, (if x∈A then (1 : ℝ) else 0)*(if x+v∈A then 1 else 0)) / D) = _
  rw [h, Finset.mul_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro w _
  dsimp only [discreteWeight,D]
  ring

theorem discreteWeight_mass {d M : ℕ} [NeZero M] (A : Finset (Fin d → ZMod M)) :
    ∑ w, discreteWeight A w = (A.card : ℝ)/(M : ℝ)^d := by
  have hz : discreteCorr A (0 : Fin d → ZMod M) = ∑ w, discreteWeight A w := by
    simpa [shellPhase,Pi.zero_def] using discreteCorr_spectrum A (0 : Fin d → ℤ)
  rw [← hz]
  unfold discreteCorr
  congr 1
  simp only [add_zero]
  calc
    _ = ∑ x ∈ A, (if x∈A then (1 : ℝ) else 0)*(if x∈A then 1 else 0) := by
      symm
      exact Finset.sum_subset (Finset.subset_univ A) (fun x _ hx => by simp [hx])
    _ = ∑ x ∈ A, (1 : ℝ) := Finset.sum_congr rfl fun x hx => by simp [hx]
    _ = _ := by simp [nsmul_eq_mul]

theorem discreteWeight_mass_le_one {d M : ℕ} [NeZero M] (A : Finset (Fin d → ZMod M)) :
    ∑ w, discreteWeight A w ≤ 1 := by
  rw [discreteWeight_mass,div_le_one (by
    have hM : (0 : ℝ) < M := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne M))
    positivity)]
  have h := A.card_le_univ
  simp only [Fintype.card_fun,Fintype.card_fin,ZMod.card] at h
  exact_mod_cast h

end DaviesH2

end

-- DaviesShellSpectrum
section

namespace DaviesH2

open Finset OMA.DaviesTheta

private theorem fullShellSum_phase {d : ℕ} (N : ℕ) (θ : Fin d → ℝ) :
    fullShellSum N θ = ∑ v ∈ fullShell d N, shellPhase (∑ i, θ i*(v i : ℝ)) := by
  unfold fullShellSum
  apply Finset.sum_congr rfl
  intro v _
  unfold linearWeight shellPhase
  rw [← Complex.exp_sum]
  apply congrArg Complex.exp
  push_cast
  rw [Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem normalizedFullShell_sub_integer {d : ℕ} (N : ℕ) (θ : Fin d → ℝ)
    (a : Fin d → ℤ) :
    normalizedFullShell N θ = normalizedFullShell N (fun i => θ i-(a i : ℝ)) := by
  unfold normalizedFullShell
  rw [fullShellSum_phase,fullShellSum_phase]
  congr 1
  apply Finset.sum_congr rfl
  intro v _
  let m : ℤ := ∑ i, a i*v i
  have he : (∑ i, θ i*(v i : ℝ)) =
      (∑ i, (θ i-(a i : ℝ))*(v i : ℝ))+(m : ℝ) := by
    dsimp [m]
    push_cast
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hAdd (x y : ℝ) : shellPhase (x+y) = shellPhase x*shellPhase y := by
    unfold shellPhase
    rw [← Complex.exp_add]
    apply congrArg Complex.exp
    push_cast
    ring
  have hm : shellPhase (m : ℝ) = 1 := by
    unfold shellPhase
    have he' : ((↑(2*Real.pi*(m : ℝ)) : ℂ)*Complex.I) =
        (m : ℂ)*(2*(Real.pi : ℂ)*Complex.I) := by push_cast; ring
    rw [he',Complex.exp_int_mul_two_pi_mul_I]
  rw [he,hAdd,hm,mul_one]

theorem normalizedFullShell_re {d : ℕ} (N : ℕ) (θ : Fin d → ℝ) :
    (normalizedFullShell N θ).re =
      (∑ v ∈ fullShell d N, (shellPhase (∑ i, θ i*(v i : ℝ))).re) /
        ((fullShell d N).card : ℝ) := by
  unfold normalizedFullShell
  rw [fullShellSum_phase]
  rw [show ((fullShell d N).card : ℂ) = (((fullShell d N).card : ℝ) : ℂ) by norm_cast]
  rw [Complex.div_ofReal_re, Complex.re_sum]

/-- A color class with no shell edge has zero discrete spectrum average
at that shell, even after an integral dilation. -/
theorem shell_discrete_spectrum_eq_zero {d M N : ℕ} [NeZero M]
    (A : Finset (Fin d → ZMod M)) (s : ℕ)
    (hzero : ∀ v ∈ fullShell d N,
      discreteCorr A (fun i => (((s : ℤ)*v i : ℤ) : ZMod M)) = 0) :
    ∑ w, discreteWeight A w *
      (normalizedFullShell N (fun i => (s : ℝ)*latticeFrequency w i)).re = 0 := by
  have h := Finset.sum_eq_zero fun v hv => hzero v hv
  have hv (v : Fin d → ℤ) := discreteCorr_spectrum A (fun i => (s : ℤ)*v i)
  simp_rw [hv] at h
  simp_rw [normalizedFullShell_re, ← mul_div_assoc]
  rw [← Finset.sum_div]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  have he (v : Fin d → ℤ) (w : Fin d → ZMod M) :
      (∑ i, (s : ℝ)*latticeFrequency w i*(v i : ℝ)) =
        ∑ i, latticeFrequency w i * (((s : ℤ)*v i : ℤ) : ℝ) := by
    push_cast
    apply Finset.sum_congr rfl
    intro i _
    ring
  simp_rw [he]
  rw [h,zero_div]

end DaviesH2

end

-- DaviesScalarFamily
section

namespace DaviesH2

open Finset Filter
open scoped Topology

/-- At one common squared length, finitely many scalar-dilated shells
approximate the jittered sphere at every frequency except on a small
frequency-dependent fraction of samples. -/
theorem exists_scalar_shell_comparison {k : ℕ} (hk : 3 ≤ k) (h8 : 8 ∣ 2*(k+1))
    (hI : 0 < (centralArcIntegral k 0).re) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ T : ℕ, 0 < T ∧ ∃ N : ℕ, 0 < N ∧
    ∃ s N₀ : Fin T → ℕ,
      (∀ t, 0 < N₀ t ∧ (s t)^2*N₀ t = N) ∧
      ∀ θ : Fin (2*(k+1)) → ℝ, ∃ bad : Finset (Fin T),
        (bad.card : ℝ) ≤ δ*T ∧ ∀ t ∉ bad,
          |sphericalCellMultiplier (Real.sqrt (N₀ t)) (fun i => (s t : ℝ)*θ i) -
            (normalizedFullShell (N₀ t) (fun i => (s t : ℝ)*θ i)).re| ≤ ε := by
  let d := 2*(k+1)
  have hd : 3 ≤ d := by dsimp [d]; omega
  have hd₀ : 0 < d := by omega
  obtain ⟨D₀,hD₀,κ,hκ,hMass⟩ := fullShell_divisible_mass hk h8 hI
  obtain ⟨q,hq,R,hR,hFar⟩ := normalizedFullShell_far_common_grid (k := k+1)
    (by omega) hκ (show 0 < ε/2 by positivity)
  have hω := (DaviesCert.omega_analytic_data hd).2.2
  have hsmall : ∀ᶠ x : ℝ in atTop, |DaviesCert.omegaD d x| < ε/2 := by
    simpa only [Real.norm_eq_abs] using
      (tendsto_order.1 (hω.norm : Tendsto (fun x => ‖DaviesCert.omegaD d x‖) atTop (𝓝 ‖(0:ℝ)‖))).2
        (ε/2) (by simpa using (show 0 < ε/2 by positivity))
  obtain ⟨B,hB⟩ := eventually_atTop.1 hsmall
  let D := max (Real.sqrt (d : ℝ)*R) (max 1 B)
  have hD : 0 < D := zero_lt_one.trans_le ((le_max_left _ _).trans (le_max_right _ _))
  have hDR : (d : ℝ)*R^2 ≤ D^2 := by
    calc
      _ = (Real.sqrt (d : ℝ)*R)^2 := by rw [mul_pow,Real.sq_sqrt (by positivity)]
      _ ≤ _ := pow_le_pow_left₀ (by positivity) (le_max_left _ _) _
  have hNear := normalizedFullShell_near_origin (k := k) hk
    (B := Real.sqrt (d : ℝ)*D) (by positivity) hκ (show 0 < ε/2 by positivity)
  obtain ⟨T,hT⟩ := exists_nat_gt (max 1 (1/δ))
  have hT₀ : 0 < T := Nat.cast_pos.mp (zero_lt_one.trans
    ((le_max_left _ _).trans_lt hT))
  have hδT : (1 : ℝ) ≤ δ*T := by
    have hlt := (le_max_right (1:ℝ) (1/δ)).trans_lt hT
    have hprod := (div_lt_iff₀ hδ).1 hlt
    linarith
  let H := max (2*D*(q : ℝ)^T+1) (4*Real.pi*(d : ℝ)*D/ε+1)
  have hRlim : Tendsto (fun N : ℕ => Real.sqrt N) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hevent : ∀ᶠ N : ℕ in atTop,
      H ≤ Real.sqrt N ∧ 2 ≤ N ∧
      (D₀ ∣ N → κ*(N : ℝ)^k ≤ (fullShell d N).card) ∧
      (κ*(N : ℝ)^k ≤ (fullShell d N).card →
        ∀ ξ : EuclideanSpace ℝ (Fin d), ‖ξ‖ ≤ Real.sqrt (d : ℝ)*D →
          ‖normalizedFullShell N (fun i => ξ i/Real.sqrt N)-(angularRatio ξ : ℂ)‖ < ε/2) := by
    filter_upwards [tendsto_atTop.1 hRlim H,eventually_ge_atTop (2 : ℕ),hMass,hNear] with N a b c e
    exact ⟨a,b,c,e⟩
  obtain ⟨B₀,hB₀⟩ := eventually_atTop.1 hevent
  obtain ⟨N,hN,N₀,hN₀⟩ := exists_scalar_shell_radii (T := T) hq hD₀ B₀
  let s (t : Fin T) := q^t.val
  have hN' : 0 < N := zero_lt_one.trans_le ((le_max_left _ _).trans hN)
  refine ⟨T,hT₀,N,hN',s,N₀,fun t => ⟨by have := (hN₀ t).1; omega,(hN₀ t).2.2.1⟩,?_⟩
  intro θ
  have hcommon : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.2 hN')
  have hsep : 2*(D/Real.sqrt (N : ℝ))*(q : ℝ)^T < 1 := by
    have hbig := (le_max_left _ _).trans (hB₀ N ((le_max_right _ _).trans hN)).1
    rw [show 2*(D/Real.sqrt (N : ℝ))*(q : ℝ)^T =
      (2*D*(q : ℝ)^T)/Real.sqrt (N : ℝ) by ring]
    exact (div_lt_one hcommon).2 (by linarith)
  obtain ⟨bad,hbad,hgood⟩ := scalar_grid_bad_count hq (div_nonneg hD.le hcommon.le) hsep θ
  have hbad' : (bad.card : ℝ) ≤ 1 := by exact_mod_cast hbad
  refine ⟨bad,hbad'.trans hδT,fun t ht => ?_⟩
  let r := Real.sqrt (N₀ t : ℝ)
  let φ (i : Fin d) := (s t : ℝ)*θ i
  let n := N₀ t
  have hn : 0 < n := zero_lt_one.trans_le ((le_max_left _ _).trans (hN₀ t).1)
  have hr : 0 < r := Real.sqrt_pos.2 (Nat.cast_pos.2 hn)
  have hrsq : r^2 = (n : ℝ) := Real.sq_sqrt (by positivity)
  have he := hB₀ n ((le_max_right _ _).trans (hN₀ t).1)
  have hc := he.2.2.1 (hN₀ t).2.1
  have hscale := (hN₀ t).2.2.2
  have hbranch := scalar_spectral_branch hq t hD.le hr hscale hDR θ (hgood t ht)
  dsimp only at hbranch
  change |sphericalCellMultiplier r φ - (normalizedFullShell n φ).re| ≤ ε
  rcases hbranch with ⟨a,ha,hξ,ha'⟩ | ⟨hF,hJ⟩
  · let ξ := scaledFrequency r (fun i => φ i-(a i : ℝ))
    have hφ (i : Fin d) : ξ i/r = φ i-(a i : ℝ) := by
      change (r*(φ i-(a i : ℝ)))/r = _
      field_simp
    have hξ' : ‖ξ‖ ≤ Real.sqrt (d : ℝ)*D := by
      simpa [ξ,scaledFrequency,φ,s] using hξ
    have hnClose := he.2.2.2 hc ξ hξ'
    change ‖normalizedFullShell n (fun i => ξ i/r)-(angularRatio ξ : ℂ)‖ < ε/2 at hnClose
    simp_rw [hφ] at hnClose
    have hClose : |(normalizedFullShell n φ).re-angularRatio ξ| ≤ ε/2 := by
      rw [normalizedFullShell_sub_integer n φ a]
      exact ((Complex.abs_re_le_norm
        (normalizedFullShell n (fun i => φ i-(a i : ℝ))-(angularRatio ξ : ℂ))).trans
          hnClose.le)
    have hWrap := sphericalCellMultiplier_near hd₀ r φ a
    have hx (i : Fin d) : |φ i-(a i : ℝ)| ≤ D/r := by
      refine (le_div_iff₀ hr).2 ?_
      simpa [φ,s,mul_comm] using ha i
    have hround : 2*Real.pi*∑ i, |φ i-(a i : ℝ)| ≤ ε/2 := by
      refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _ => hx i)) (by positivity)).trans ?_
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      have hh := (le_max_right _ _).trans he.1
      change 4*Real.pi*(d : ℝ)*D/ε+1 ≤ r at hh
      have hh' := (div_le_iff₀ hε).1 (by linarith only [hh] : 4*Real.pi*(d : ℝ)*D/ε ≤ r)
      have hc' : 2*Real.pi*((d : ℝ)*(D/r)) = (2*Real.pi*(d : ℝ)*D)/r := by ring
      rw [hc',div_le_iff₀ hr]
      linarith only [hh']
    have hs : |sphericalCellMultiplier r φ-angularRatio ξ| ≤ ε/2 := hWrap.trans hround
    have hb' : |angularRatio ξ-(normalizedFullShell n φ).re| ≤ ε/2 := by rwa [abs_sub_comm]
    linarith only [abs_sub_le (sphericalCellMultiplier r φ) (angularRatio ξ) (normalizedFullShell n φ).re,hs,hb']
  · have hJ' (a : Fin d → ℤ) : D < ‖scaledFrequency r (fun i => φ i+(a i : ℝ))‖ := by
      simpa [scaledFrequency,φ,s] using hJ a
    have hC : |sphericalCellMultiplier r φ| ≤ ε/2 :=
      sphericalCellMultiplier_far hd fun a =>
        (hB _ ((le_max_right 1 B).trans ((le_max_right _ _).trans (hJ' a).le))).le
    have hS : ‖normalizedFullShell n φ‖ < ε/2 := hFar n he.2.1 hc φ (fun z => by
      have h := hF q hq dvd_rfl z
      simpa [hrsq,φ,s,d] using h)
    have hS' := (Complex.abs_re_le_norm (normalizedFullShell n φ)).trans hS.le
    have htri : |sphericalCellMultiplier r φ-(normalizedFullShell n φ).re| ≤
        |sphericalCellMultiplier r φ|+|(normalizedFullShell n φ).re| := by
      simpa using abs_sub_le (sphericalCellMultiplier r φ) 0 (normalizedFullShell n φ).re
    linarith only [htri,hC,hS']

end DaviesH2

end

-- DaviesFilteredSpectrum
section

namespace DaviesH2

open Finset

/-- A small exceptional fraction at each Fourier frequency still gives a
small average error, with no requirement that the bad samples agree
between frequencies. -/
theorem filtered_spectral_error {X I : Type*} [Fintype X] [Fintype I] [Nonempty I]
    (w : X → ℝ) (A B : X → I → ℝ) {ε δ : ℝ}
    (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (hw : ∀ x, 0 ≤ w x) (hweight : ∑ x, w x ≤ 1)
    (hA : ∀ x i, |A x i| ≤ 1) (hB : ∀ x i, |B x i| ≤ 1)
    (hgood : ∀ x, ∃ bad : Finset I, (bad.card : ℝ) ≤ δ * (Fintype.card I : ℝ) ∧
      ∀ i ∉ bad, |B x i - A x i| ≤ ε) :
    |(∑ x, w x * ((∑ i, B x i) / (Fintype.card I : ℝ))) -
      (∑ x, w x * ((∑ i, A x i) / (Fintype.card I : ℝ)))| ≤ ε+2*δ := by
  classical
  let m : ℝ := Fintype.card I
  have hm : 0 < m := Nat.cast_pos.mpr Fintype.card_pos
  have havg (x : X) : |((∑ i, B x i)-(∑ i, A x i))/m| ≤ ε+2*δ := by
    obtain ⟨bad, hb, hg⟩ := hgood x
    rw [abs_div,abs_of_pos hm,← Finset.sum_sub_distrib,div_le_iff₀ hm]
    have hi (i : I) : |B x i-A x i| ≤ ε+(if i∈bad then (2 : ℝ) else 0) := by
      by_cases hi : i∈bad
      · rw [if_pos hi]
        have hh : |B x i-A x i| ≤ |B x i|+|A x i| := by simpa using abs_sub_le (B x i) 0 (A x i)
        linarith only [hh, hA x i, hB x i, hε]
      · simpa only [if_neg hi,add_zero] using hg i hi
    calc
      _ ≤ ∑ i, |B x i-A x i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, (ε+(if i∈bad then (2 : ℝ) else 0)) := Finset.sum_le_sum (fun i _ => hi i)
      _ = m*ε + (bad.card : ℝ)*2 := by
        rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
          ← Finset.sum_filter]
        simp [m,nsmul_eq_mul]
      _ ≤ _ := by
        have hh := mul_le_mul_of_nonneg_right hb (show (0 : ℝ) ≤ 2 by norm_num)
        dsimp [m] at *
        linarith only [hh]
  change |(∑ x, w x * ((∑ i, B x i)/m)) -
    (∑ x, w x * ((∑ i, A x i)/m))| ≤ _
  rw [← Finset.sum_sub_distrib]
  simp_rw [← mul_sub,← sub_div]
  calc
    _ ≤ ∑ x, |w x * (((∑ i, B x i)-(∑ i, A x i))/m)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ x, w x*(ε+2*δ) := Finset.sum_le_sum (fun x _ => by
      rw [abs_mul,abs_of_nonneg (hw x)]
      exact mul_le_mul_of_nonneg_left (havg x) (hw x))
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      exact (mul_le_mul_of_nonneg_right hweight (by positivity)).trans_eq (one_mul _)

end DaviesH2

end

-- DaviesTorusCrop
section



namespace DaviesH2

open Finset Matrix
open scoped BigOperators Matrix

def torusInterior (M R : ℕ) : Finset (ZMod M) :=
  (Finset.range (M - 2*R)).image fun j => ((R+j : ℕ) : ZMod M)

theorem torusInterior_card (M R : ℕ) :
    (torusInterior M R).card = M - 2*R := by
  rw [torusInterior, Finset.card_image_of_injOn]
  · exact Finset.card_range _
  · intro j hj k hk heq
    have hj' := Finset.mem_range.mp hj
    have hk' := Finset.mem_range.mp hk
    have h := congrArg ZMod.val heq
    rw [ZMod.val_natCast_of_lt (show R+j < M by omega),
      ZMod.val_natCast_of_lt (show R+k < M by omega)] at h
    omega

theorem torusInterior_val_bounds {M R : ℕ} {x : ZMod M} (hx : x ∈ torusInterior M R) :
    R ≤ x.val ∧ x.val < M - R := by
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
  have hj' := Finset.mem_range.mp hj
  rw [ZMod.val_natCast_of_lt (show R+j < M by omega)]
  omega

def torusInteriorBox (ι : Type*) [Fintype ι] [DecidableEq ι] (M R : ℕ) : Finset (ι → ZMod M) :=
  Fintype.piFinset fun _ => torusInterior M R

theorem torusInteriorBox_card (ι : Type*) [Fintype ι] [DecidableEq ι] (M R : ℕ) :
    (torusInteriorBox ι M R).card = (M - 2*R)^(Fintype.card ι) := by
  simp [torusInteriorBox, Fintype.card_piFinset, torusInterior_card]

def torusRep {ι : Type*} {M : ℕ} (x : ι → ZMod M) : ι → ℤ :=
  fun i => (x i).val

def torusReduce {ι : Type*} (M : ℕ) (v : ι → ℤ) : ι → ZMod M :=
  fun i => (v i : ZMod M)

theorem torusRep_add_of_interior {ι : Type*} [Fintype ι] [DecidableEq ι] {M R : ℕ} [NeZero M]
    {x : ι → ZMod M} (hx : x ∈ torusInteriorBox ι M R) {v : ι → ℤ}
    (hv : ∀ i, -(R : ℤ) ≤ v i ∧ v i ≤ R) :
    torusRep (x + torusReduce M v) = torusRep x + v := by
  funext i
  obtain ⟨hlo, hhi⟩ := torusInterior_val_bounds (Fintype.mem_piFinset.mp hx i)
  obtain ⟨hvlo, hvhi⟩ := hv i
  have hslo : 0 ≤ ((x i).val : ℤ) + v i := by omega
  have hshi : ((x i).val : ℤ) + v i < (M : ℤ) := by omega
  change ((x i + (v i : ZMod M)).val : ℤ) = ((x i).val : ℤ) + v i
  have hcast : x i + (v i : ZMod M) =
      ((((x i).val : ℤ) + v i : ℤ) : ZMod M) := by
    simp only [Int.cast_add, Int.cast_natCast, ZMod.natCast_zmod_val]
  rw [hcast, ZMod.val_intCast, Int.emod_eq_of_lt hslo hshi]

/-- A color class in the cropped box has at least a 1/card κ fraction of
that box, and it omits every specified displacement in the torus. -/
theorem exists_torusCrop {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [Nonempty κ]
    {M R : ℕ} [NeZero M] (color : (ι → ℤ) → κ) (offsets : Set (ι → ℤ))
    (hbound : ∀ v ∈ offsets, ∀ i, -(R : ℤ) ≤ v i ∧ v i ≤ R)
    (hproper : ∀ x v, v ∈ offsets → color (x+v) ≠ color x) :
    ∃ c : κ, ∃ A : Finset (ι → ZMod M),
      (M - 2*R)^(Fintype.card ι) ≤ Fintype.card κ * A.card ∧
      (∀ x ∈ A, color (torusRep x) = c) ∧
      ∀ x ∈ A, ∀ v ∈ offsets, x + torusReduce M v ∉ A := by
  classical
  let W := torusInteriorBox ι M R
  let C (x : ι → ZMod M) := color (torusRep x)
  let F (c : κ) := W.filter fun x => C x = c
  have hsum : W.card = ∑ c : κ, (F c).card :=
    Finset.card_eq_sum_card_fiberwise (s := W) (t := univ) (f := C) fun _ _ => mem_univ _
  obtain ⟨c, _, hc⟩ := Finset.exists_max_image (univ : Finset κ)
    (fun c => (F c).card) Finset.univ_nonempty
  refine ⟨c, F c, ?_, ?_, ?_⟩
  · calc
      (M - 2*R)^(Fintype.card ι) = W.card := (torusInteriorBox_card ι M R).symm
      _ = ∑ j : κ, (F j).card := hsum
      _ ≤ ∑ _ : κ, (F c).card := Finset.sum_le_sum fun j _ => hc j (mem_univ j)
      _ = Fintype.card κ * (F c).card := by simp
  · exact fun x hx => (Finset.mem_filter.mp hx).2
  · intro x hx v hv hsum
    have hxW : x ∈ W := (Finset.mem_filter.mp hx).1
    have hxc : color (torusRep x) = c := (Finset.mem_filter.mp hx).2
    have hsc : color (torusRep (x + torusReduce M v)) = c := (Finset.mem_filter.mp hsum).2
    rw [torusRep_add_of_interior hxW (hbound v hv)] at hsc
    exact hproper (torusRep x) v hv (hsc.trans hxc.symm)

noncomputable def torusCropIndicator {ι : Type*} {M : ℕ} (A : Finset (ι → ZMod M))
    (x : ι → ZMod M) : ℝ := by
  classical
  exact if x ∈ A then 1 else 0

theorem torusCropIndicator_sum {ι : Type*} [Fintype ι] [DecidableEq ι] {M : ℕ} [NeZero M]
    (A : Finset (ι → ZMod M)) :
    (∑ x, torusCropIndicator A x) = (A.card : ℝ) := by
  classical
  have hsum : (∑ x ∈ A, torusCropIndicator A x) = ∑ x, torusCropIndicator A x := by
    apply Finset.sum_subset (Finset.subset_univ A)
    intro x _ hx
    simp [torusCropIndicator, hx]
  rw [← hsum]
  calc
    _ = ∑ _x ∈ A, (1 : ℝ) := by
      refine Finset.sum_congr rfl fun x hx => ?_
      simp [torusCropIndicator, hx]
    _ = _ := by simp

theorem torusCropIndicator_bounds {ι : Type*} {M : ℕ}
    (A : Finset (ι → ZMod M)) (x : ι → ZMod M) :
    0 ≤ torusCropIndicator A x ∧ torusCropIndicator A x ≤ 1 := by
  classical
  by_cases hx : x ∈ A <;> simp [torusCropIndicator, hx]

theorem torusCropIndicator_autocorrelation_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : ℕ} [NeZero M] (A : Finset (ι → ZMod M)) (w : ι → ZMod M)
    (h : ∀ x ∈ A, x + w ∉ A) :
    (∑ x, torusCropIndicator A x * torusCropIndicator A (x+w)) = 0 := by
  classical
  apply Finset.sum_eq_zero
  intro x _
  by_cases hx : x ∈ A
  · simp [torusCropIndicator, h x hx]
  · simp [torusCropIndicator, hx]

theorem torus_card (ι : Type*) [Fintype ι] [DecidableEq ι] (M : ℕ) [NeZero M] :
    Fintype.card (ι → ZMod M) = M^(Fintype.card ι) := by
  rw [Fintype.card_fun, ZMod.card]

private theorem bernoulli_one_sub {u : ℝ} (hu : u ≤ 1) (d : ℕ) :
    1 - (d : ℝ) * u ≤ (1-u)^d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ, Nat.cast_succ]
    have hmul := mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr hu)
    have hnn := mul_nonneg (Nat.cast_nonneg (α := ℝ) d) (sq_nonneg u)
    nlinarith

theorem torusCrop_density_lower {d k M R a : ℕ} (hk : 0 < k) (hM : 0 < M) (hR : 2*R ≤ M)
    (hA : (M - 2*R)^d ≤ k*a) :
    (1 - (d : ℝ) * (2*(R : ℝ)/(M : ℝ))) / (k : ℝ) ≤ (a : ℝ) / (M : ℝ)^d := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hMR : (0 : ℝ) < M := by exact_mod_cast hM
  have hMpow : 0 < (M : ℝ)^d := pow_pos hMR _
  have hAc : ((M - 2*R : ℕ) : ℝ)^d ≤ (k : ℝ) * a := by exact_mod_cast hA
  rw [Nat.cast_sub hR, Nat.cast_mul, Nat.cast_ofNat] at hAc
  have hratio : ((1 : ℝ) - 2*(R : ℝ)/(M : ℝ))^d / (k : ℝ) ≤ (a : ℝ) / (M : ℝ)^d := by
    have hsplit : (1 : ℝ) - 2*(R : ℝ)/(M : ℝ) = ((M : ℝ)-2*(R : ℝ))/(M : ℝ) := by
      field_simp [hMR.ne']
    rw [hsplit, div_pow, div_div, div_le_div_iff₀ (mul_pos hMpow hkR) hMpow]
    simpa only [mul_assoc, mul_left_comm, mul_comm] using mul_le_mul_of_nonneg_right hAc hMpow.le
  have hu : 2*(R : ℝ)/(M : ℝ) ≤ 1 := by
    rw [div_le_one hMR]
    exact_mod_cast hR
  exact (div_le_div_of_nonneg_right (bernoulli_one_sub hu d) hkR.le).trans hratio

/-- For every positive error tolerance, all sufficiently large sides admit
a color class of density at least 1/card κ minus the tolerance. -/
theorem exists_torusCrop_dense {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [Nonempty κ]
    (R : ℕ) (color : (ι → ℤ) → κ) (offsets : Set (ι → ℤ))
    (hbound : ∀ v ∈ offsets, ∀ i, -(R : ℤ) ≤ v i ∧ v i ≤ R)
    (hproper : ∀ x v, v ∈ offsets → color (x+v) ≠ color x)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, M₀ ≤ M → ∃ c : κ, ∃ A : Finset (ι → ZMod M),
      1 / (Fintype.card κ : ℝ) - ε ≤ (A.card : ℝ)/(M : ℝ)^(Fintype.card ι) ∧
      (∀ x ∈ A, color (torusRep x) = c) ∧
      ∀ x ∈ A, ∀ v ∈ offsets, x + torusReduce M v ∉ A := by
  have hk : 0 < Fintype.card κ := Fintype.card_pos
  have hkR : (0 : ℝ) < Fintype.card κ := by exact_mod_cast hk
  let D : ℝ := (Fintype.card ι : ℝ) * (2*(R : ℝ))
  let C : ℝ := ε * (Fintype.card κ : ℝ)
  have hC : 0 < C := mul_pos hε hkR
  obtain ⟨K, hK⟩ := exists_nat_gt (D / C)
  refine ⟨max (2*R+1) K, lt_of_lt_of_le (Nat.succ_pos _) (le_max_left _ _), fun M hM => ?_⟩
  have hMle₁ := (le_max_left (2*R+1) K).trans hM
  have hMle₂ := (le_max_right (2*R+1) K).trans hM
  have hMp : 0 < M := by omega
  have hRm : 2*R ≤ M := by omega
  let : NeZero M := ⟨hMp.ne'⟩
  obtain ⟨c,A,hA,hc,havoid⟩ := exists_torusCrop (M := M) color offsets hbound hproper
  refine ⟨c, A, ?_, hc, havoid⟩
  have hMR : (0 : ℝ) < M := by exact_mod_cast hMp
  have hD : D ≤ C * (M : ℝ) := by
    have hMge : D / C ≤ (M : ℝ) := hK.le.trans (by exact_mod_cast hMle₂)
    simpa only [mul_comm] using (div_le_iff₀ hC).mp hMge
  have herr : (Fintype.card ι : ℝ) * (2*(R : ℝ)/(M : ℝ)) / (Fintype.card κ : ℝ) ≤ ε := by
    apply (div_le_iff₀ hkR).mpr
    simpa only [D, C, mul_div_assoc] using (div_le_iff₀ hMR).mpr hD
  calc
    _ ≤ 1 / (Fintype.card κ : ℝ) -
        (Fintype.card ι : ℝ) * (2*(R : ℝ)/(M : ℝ)) / (Fintype.card κ : ℝ) :=
      sub_le_sub_left herr _
    _ = (1 - (Fintype.card ι : ℝ) * (2*(R : ℝ)/(M : ℝ))) / (Fintype.card κ : ℝ) := by rw [sub_div]
    _ ≤ _ := torusCrop_density_lower hk hMp hRm hA

end DaviesH2

end

-- DaviesTorusSampling
section



namespace DaviesH2

open MeasureTheory Set Finset
open scoped BigOperators MeasureTheory

theorem cellRepresentative_coe (u : UnitAddCircle) :
    (cellRepresentative u : UnitAddCircle) = u :=
  AddCircle.coe_equivIco

def unitCircleCropSet (L : ℝ) : Set UnitAddCircle :=
  {u | 1 ≤ L * cellRepresentative u ∧ L * cellRepresentative u < L - 1}

def unitTorusCropSet {ι : Type*} (L : ℝ) : Set (UnitAddTorus ι) :=
  {x | ∀ i, x i ∈ unitCircleCropSet L}

theorem measurableSet_unitCircleCropSet (L : ℝ) : MeasurableSet (unitCircleCropSet L) := by
  have h : Measurable (fun u : UnitAddCircle => L * cellRepresentative u) :=
    measurable_const.mul measurable_cellRepresentative
  exact (measurableSet_le measurable_const h).inter (measurableSet_lt h measurable_const)

theorem measurableSet_unitTorusCropSet {ι : Type*} [Fintype ι] (L : ℝ) :
    MeasurableSet (unitTorusCropSet (ι := ι) L) := by
  have heq : unitTorusCropSet (ι := ι) L =
      ⋂ i : ι, (fun x : UnitAddTorus ι => x i) ⁻¹' unitCircleCropSet L := by
    ext x
    simp [unitTorusCropSet]
  rw [heq]
  exact MeasurableSet.iInter fun i => measurable_pi_apply i (measurableSet_unitCircleCropSet L)

noncomputable def unitTorusCropIndicator {ι : Type*} (L : ℝ) (x : UnitAddTorus ι) : ℝ := by
  classical
  exact if x ∈ unitTorusCropSet L then 1 else 0

theorem measurable_unitTorusCropIndicator {ι : Type*} [Fintype ι] (L : ℝ) :
    Measurable (unitTorusCropIndicator (ι := ι) L) := by
  unfold unitTorusCropIndicator
  exact Measurable.ite (measurableSet_unitTorusCropSet L) measurable_const measurable_const

theorem unitTorusCropIndicator_bounds {ι : Type*} (L : ℝ) (x : UnitAddTorus ι) :
    0 ≤ unitTorusCropIndicator L x ∧ unitTorusCropIndicator L x ≤ 1 := by
  classical
  by_cases hx : x ∈ unitTorusCropSet L <;> simp [unitTorusCropIndicator, hx]

noncomputable def physicalTorusShift {ι : Type*} (L : ℝ) (v : ι → ℝ) : UnitAddTorus ι :=
  fun i => ((v i / L : ℝ) : UnitAddCircle)

/-- The half-open crop excludes the upper wrap point. The shifted point
need not itself lie in the crop. -/
theorem cellRepresentative_add_of_crop {ι : Type*} {L : ℝ} (hL : 0 < L)
    {x : UnitAddTorus ι} (hx : x ∈ unitTorusCropSet L) {v : ι → ℝ} (hv : ∀ i, |v i| ≤ 1)
    (i : ι) :
    cellRepresentative ((x + physicalTorusShift L v) i) =
      cellRepresentative (x i) + v i / L := by
  obtain ⟨hlo, hhi⟩ := hx i
  obtain ⟨hvlo, hvhi⟩ := abs_le.mp (hv i)
  have hmul : (cellRepresentative (x i) + v i / L) * L =
      L * cellRepresentative (x i) + v i := by
    rw [add_mul, div_mul_cancel₀ _ hL.ne', mul_comm (cellRepresentative (x i)) L]
  have hmem : cellRepresentative (x i) + v i / L ∈ Ico (0 : ℝ) (0 + 1) := by
    have hlm : 0 ≤ (cellRepresentative (x i) + v i / L) * L := by rw [hmul]; linarith
    have hhm : (cellRepresentative (x i) + v i / L) * L < L := by rw [hmul]; linarith
    constructor
    · simpa only [zero_div] using (div_le_iff₀ hL).mpr hlm
    · simpa only [zero_add, div_self hL.ne'] using (lt_div_iff₀ hL).mpr hhm
  have hcast : (x + physicalTorusShift L v) i =
      ((cellRepresentative (x i) + v i / L : ℝ) : UnitAddCircle) := by
    change x i + ((v i / L : ℝ) : UnitAddCircle) = _
    rw [AddCircle.coe_add, cellRepresentative_coe]
  rw [hcast]
  exact AddCircle.equivIco_coe_of_mem hmem

noncomputable def torusSampleBase {ι : Type*} (L r : ℝ) (h x : UnitAddTorus ι) : ι → ℝ :=
  fun i => r * L * cellRepresentative (x i) + cellRepresentative (h i)

noncomputable def torusSampleFloors {ι : Type*} (L r : ℝ) (h x : UnitAddTorus ι) : ι → ℤ :=
  fun i => ⌊torusSampleBase L r h x i⌋

theorem torusSampleFloors_add_of_crop {ι : Type*} {L : ℝ} (hL : 0 < L) (r : ℝ)
    (h : UnitAddTorus ι) {x : UnitAddTorus ι} (hx : x ∈ unitTorusCropSet L)
    {v : ι → ℝ} (hv : ∀ i, |v i| ≤ 1) (i : ι) :
    torusSampleFloors L r h (x + physicalTorusShift L v) i =
      ⌊r * L * cellRepresentative (x i) + cellRepresentative (h i) + r * v i⌋ := by
  simp only [torusSampleFloors, torusSampleBase, cellRepresentative_add_of_crop hL hx hv]
  congr 1
  field_simp [hL.ne']
  ring

theorem torusSampleFloors_sub_of_crop {ι : Type*} {L : ℝ} (hL : 0 < L) (r : ℝ)
    (h : UnitAddTorus ι) {x : UnitAddTorus ι} (hx : x ∈ unitTorusCropSet L)
    {v : ι → ℝ} (hv : ∀ i, |v i| ≤ 1) :
    torusSampleFloors L r h (x + physicalTorusShift L v) - torusSampleFloors L r h x =
      fun i => cellStep (torusSampleBase L r h x i) (r * v i) := by
  funext i
  rw [Pi.sub_apply, torusSampleFloors_add_of_crop hL r h hx hv]
  rfl

theorem measurable_torusSampleFloors_joint {ι : Type*} [Fintype ι] (L r : ℝ) :
    Measurable (fun p : UnitAddTorus ι × UnitAddTorus ι => torusSampleFloors L r p.2 p.1) := by
  apply measurable_pi_lambda
  intro i
  have hc : Measurable (fun x : UnitAddTorus ι => cellRepresentative (x i)) :=
    measurable_cellRepresentative.comp (measurable_pi_apply i)
  exact ((measurable_const.mul (hc.comp measurable_fst)).add (hc.comp measurable_snd)).floor

noncomputable def croppedTorusSample {ι : Type*} {M : ℕ} (A : Finset (ι → ZMod M))
    (L r : ℝ) (s : ℤ) (z : ι → ZMod M) (h x : UnitAddTorus ι) : ℝ :=
  unitTorusCropIndicator L x *
    torusCropIndicator A (z + s • torusReduce M (torusSampleFloors L r h x))

theorem measurable_croppedTorusSample_joint {ι : Type*} [Fintype ι]
    {M : ℕ} (A : Finset (ι → ZMod M)) (L r : ℝ) (s : ℤ) (z : ι → ZMod M) :
    Measurable (fun p : UnitAddTorus ι × UnitAddTorus ι => croppedTorusSample A L r s z p.2 p.1) := by
  classical
  let U : Set (ι → ℤ) := {w | z + s • torusReduce M w ∈ A}
  have hU : MeasurableSet U := U.to_countable.measurableSet
  have hf : MeasurableSet
      {p : UnitAddTorus ι × UnitAddTorus ι | z + s • torusReduce M (torusSampleFloors L r p.2 p.1) ∈ A} :=
    (measurable_torusSampleFloors_joint L r) hU
  unfold croppedTorusSample torusCropIndicator
  exact ((measurable_unitTorusCropIndicator L).comp measurable_fst).mul
    (Measurable.ite hf measurable_const measurable_const)

theorem measurable_croppedTorusSample {ι : Type*} [Fintype ι]
    {M : ℕ} (A : Finset (ι → ZMod M)) (L r : ℝ) (s : ℤ) (z : ι → ZMod M) (h : UnitAddTorus ι) :
    Measurable (croppedTorusSample A L r s z h) :=
  (measurable_croppedTorusSample_joint A L r s z).comp (measurable_id.prodMk measurable_const)

theorem croppedTorusSample_bounds {ι : Type*} {M : ℕ} (A : Finset (ι → ZMod M))
    (L r : ℝ) (s : ℤ) (z : ι → ZMod M) (h x : UnitAddTorus ι) :
    0 ≤ croppedTorusSample A L r s z h x ∧ croppedTorusSample A L r s z h x ≤ 1 := by
  obtain ⟨hc₀,hc₁⟩ := unitTorusCropIndicator_bounds L x
  obtain ⟨ha₀,ha₁⟩ := torusCropIndicator_bounds A (z + s • torusReduce M (torusSampleFloors L r h x))
  exact ⟨mul_nonneg hc₀ ha₀,
    (mul_le_mul_of_nonneg_right hc₁ ha₀).trans (by simpa only [one_mul] using ha₁)⟩

theorem croppedTorusSample_integrable {ι : Type*} [Fintype ι]
    {M : ℕ} (A : Finset (ι → ZMod M)) (L r : ℝ) (s : ℤ) (z : ι → ZMod M) (h : UnitAddTorus ι)
    (μ : Measure (UnitAddTorus ι)) [IsFiniteMeasure μ] :
    Integrable (croppedTorusSample A L r s z h) μ := by
  apply memLp_one_iff_integrable.mp
  refine MemLp.of_bound (measurable_croppedTorusSample A L r s z h).aestronglyMeasurable 1 ?_
  exact Filter.Eventually.of_forall fun x => by
    obtain ⟨h₀, h₁⟩ := croppedTorusSample_bounds A L r s z h x
    simpa only [Real.norm_eq_abs, abs_of_nonneg h₀] using h₁

theorem croppedTorusSample_sum_translation {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : ℕ} [NeZero M] (A : Finset (ι → ZMod M))
    (L r : ℝ) (s : ℤ) (h x : UnitAddTorus ι) :
    (∑ z : ι → ZMod M, croppedTorusSample A L r s z h x) =
      unitTorusCropIndicator L x * (A.card : ℝ) := by
  let δ := s • torusReduce M (torusSampleFloors L r h x)
  unfold croppedTorusSample
  rw [← Finset.mul_sum]
  congr 1
  exact (Equiv.sum_comp (Equiv.addRight δ) (torusCropIndicator A)).trans (torusCropIndicator_sum A)

/-- Averaging a pair over lattice translations leaves only the finite
autocorrelation at the rounded displacement. -/
theorem croppedTorusSample_average_pair {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : ℕ} [NeZero M] (A : Finset (ι → ZMod M))
    {L : ℝ} (hL : 0 < L) (r : ℝ) (s : ℤ) (h : UnitAddTorus ι)
    {x : UnitAddTorus ι} (hx : x ∈ unitTorusCropSet L) {v : ι → ℝ} (hv : ∀ i, |v i| ≤ 1) :
    let y := x + physicalTorusShift L v
    let w := s • torusReduce M (fun i => cellStep (torusSampleBase L r h x i) (r * v i))
    (∑ z : ι → ZMod M, croppedTorusSample A L r s z h x * croppedTorusSample A L r s z h y) /
        (M : ℝ)^(Fintype.card ι) =
      unitTorusCropIndicator L x * unitTorusCropIndicator L y *
        ((∑ z : ι → ZMod M, torusCropIndicator A z * torusCropIndicator A (z + w)) /
          (M : ℝ)^(Fintype.card ι)) := by
  let y := x + physicalTorusShift L v
  let steps (i : ι) := cellStep (torusSampleBase L r h x i) (r * v i)
  let w := s • torusReduce M steps
  let δ₁ := s • torusReduce M (torusSampleFloors L r h x)
  let δ₂ := s • torusReduce M (torusSampleFloors L r h y)
  have hf : torusSampleFloors L r h y = torusSampleFloors L r h x + steps :=
    (sub_eq_iff_eq_add.mp (torusSampleFloors_sub_of_crop hL r h hx hv)).trans (add_comm _ _)
  have hδ : δ₁ + w = δ₂ := by
    have hred : torusReduce M (torusSampleFloors L r h y) =
        torusReduce M (torusSampleFloors L r h x) + torusReduce M steps := by
      rw [hf]
      funext j
      simp only [torusReduce, Pi.add_apply, Int.cast_add]
    simp only [δ₁, δ₂, w, hred, smul_add]
  let C := unitTorusCropIndicator L x * unitTorusCropIndicator L y
  let g (z : ι → ZMod M) := torusCropIndicator A z * torusCropIndicator A (z + w)
  change (∑ z : ι → ZMod M, croppedTorusSample A L r s z h x * croppedTorusSample A L r s z h y) /
      (M : ℝ)^(Fintype.card ι) = C * ((∑ z, g z) / (M : ℝ)^(Fintype.card ι))
  have hsum : (∑ z : ι → ZMod M,
      croppedTorusSample A L r s z h x * croppedTorusSample A L r s z h y) = C * ∑ z, g z := by
    calc
      _ = ∑ z : ι → ZMod M, C * g (z + δ₁) := by
        refine Finset.sum_congr rfl fun z _ => ?_
        have hz : (z + δ₁) + w = z + δ₂ := by rw [add_assoc, hδ]
        change (unitTorusCropIndicator L x * torusCropIndicator A (z + δ₁)) *
          (unitTorusCropIndicator L y * torusCropIndicator A (z + δ₂)) = _
        simp only [C, g, hz]
        ring
      _ = C * ∑ z : ι → ZMod M, g (z + δ₁) := by rw [Finset.mul_sum]
      _ = _ := congrArg (C * ·) (Equiv.sum_comp (Equiv.addRight δ₁) g)
  rw [hsum, mul_div_assoc]

/-- The mean mass over uniform lattice translations factors exactly into
the ambient crop mass and the density of the finite lattice set. -/
theorem croppedTorusSample_average_integral {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : ℕ} [NeZero M] (A : Finset (ι → ZMod M))
    (L r : ℝ) (s : ℤ) (h : UnitAddTorus ι)
    (μ : Measure (UnitAddTorus ι)) [IsFiniteMeasure μ] :
    (∑ z : ι → ZMod M, ∫ x, croppedTorusSample A L r s z h x ∂μ) /
        (M : ℝ)^(Fintype.card ι) =
      (∫ x, unitTorusCropIndicator L x ∂μ) * ((A.card : ℝ) / (M : ℝ)^(Fintype.card ι)) := by
  rw [← integral_finsetSum (univ : Finset (ι → ZMod M))
    (fun z _ => croppedTorusSample_integrable A L r s z h μ)]
  simp_rw [croppedTorusSample_sum_translation]
  rw [integral_mul_const, mul_div_assoc]

theorem unitCircleCrop_volume (L : ℝ) (hL : 0 < L) :
    volume (unitCircleCropSet L) = ENNReal.ofReal (1 - 2/L) := by
  have hC := measurableSet_unitCircleCropSet L
  have hm := UnitAddCircle.measurePreserving_mk (0 : ℝ)
  have hpre : (((↑) : ℝ → UnitAddCircle) ⁻¹' unitCircleCropSet L) ∩ Ioc (0 : ℝ) (0 + 1) =
      Ico (1/L) ((L - 1)/L) := by
    ext u
    simp only [Set.mem_inter_iff, Set.mem_preimage, unitCircleCropSet, Set.mem_ofPred_eq,
      Set.mem_Ioc, Set.mem_Ico, zero_add]
    constructor
    · rintro ⟨⟨hlo, hhi⟩, hpos, hle⟩
      have hlt : u < 1 := by
        by_contra! hge
        have he : u = 1 := hle.antisymm hge
        simp [he, cellRepresentative_cast, Int.fract] at hlo
        linarith
      have hrep : cellRepresentative (u : UnitAddCircle) = u :=
        AddCircle.equivIco_coe_of_mem (show u ∈ Ico (0 : ℝ) (0 + 1) by
          exact ⟨hpos.le, by simpa only [zero_add] using hlt⟩)
      rw [hrep] at hlo hhi
      exact ⟨(div_le_iff₀ hL).mpr (by simpa only [mul_comm] using hlo),
        (lt_div_iff₀ hL).mpr (by simpa only [mul_comm] using hhi)⟩
    · rintro ⟨hlo, hhi⟩
      have hpos : 0 < u := (div_pos zero_lt_one hL).trans_le hlo
      have hlt : u < 1 := hhi.trans ((div_lt_one hL).mpr (by linarith))
      have hrep : cellRepresentative (u : UnitAddCircle) = u :=
        AddCircle.equivIco_coe_of_mem (show u ∈ Ico (0 : ℝ) (0 + 1) by
          exact ⟨hpos.le, by simpa only [zero_add] using hlt⟩)
      refine ⟨⟨?_, ?_⟩, hpos, hlt.le⟩
      · rw [hrep]
        simpa only [mul_comm] using (div_le_iff₀ hL).mp hlo
      · rw [hrep]
        simpa only [mul_comm] using (lt_div_iff₀ hL).mp hhi
  rw [← hm.map_eq, Measure.map_apply hm.measurable hC, Measure.restrict_apply (hm.measurable hC),
    hpre, Real.volume_Ico]
  congr 1
  field_simp [hL.ne']
  ring

theorem unitTorusCrop_volume {ι : Type*} [Fintype ι] (L : ℝ) (hL : 0 < L) :
    volume (unitTorusCropSet (ι := ι) L) = (ENNReal.ofReal (1 - 2/L))^(Fintype.card ι) := by
  have heq : unitTorusCropSet (ι := ι) L = Set.pi Set.univ (fun _ => unitCircleCropSet L) := by
    ext x
    simp [unitTorusCropSet]
  rw [heq]
  change Measure.pi (fun _ : ι => (volume : Measure UnitAddCircle)) _ = _
  rw [Measure.pi_pi]
  simp [unitCircleCrop_volume L hL]

theorem unitTorusCropIndicator_integral {ι : Type*} [Fintype ι] (L : ℝ) (hL : 0 < L) :
    (∫ x : UnitAddTorus ι, unitTorusCropIndicator L x) = (max (1 - 2/L) 0)^(Fintype.card ι) := by
  classical
  have heq : unitTorusCropIndicator (ι := ι) L =
      (unitTorusCropSet L).indicator (fun _ => (1 : ℝ)) := by
    funext x
    by_cases hx : x ∈ unitTorusCropSet L <;> simp [unitTorusCropIndicator, hx]
  rw [heq, integral_indicator (measurableSet_unitTorusCropSet L), setIntegral_const, smul_eq_mul, mul_one]
  rw [Measure.real, unitTorusCrop_volume L hL, ENNReal.toReal_pow, ENNReal.toReal_ofReal']

end DaviesH2

end

-- DaviesSampleCorrelation
section



namespace DaviesH2

open MeasureTheory Finset Filter
open scoped BigOperators MeasureTheory

private theorem integral_rotate_three {X Y Z : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    {μ : Measure X} {ν : Measure Y} {ρ : Measure Z}
    [SFinite μ] [SFinite ν] [SFinite ρ] {f : X → Y → Z → ℝ}
    (hf : Integrable (fun p : X × (Y × Z) => f p.1 p.2.1 p.2.2) (μ.prod (ν.prod ρ))) :
    (∫ x, ∫ y, ∫ z, f x y z ∂ρ ∂ν ∂μ) =
      ∫ y, ∫ z, ∫ x, f x y z ∂μ ∂ρ ∂ν := by
  calc
    _ = ∫ x, ∫ p : Y × Z, f x p.1 p.2 ∂(ν.prod ρ) ∂μ := by
      apply integral_congr_ae
      filter_upwards [hf.prod_right_ae] with x hx
      exact (integral_prod _ hx).symm
    _ = ∫ p : Y × Z, ∫ x, f x p.1 p.2 ∂μ ∂(ν.prod ρ) :=
      integral_integral_swap (f := fun x (p : Y × Z) => f x p.1 p.2) hf
    _ = _ := integral_prod _ hf.integral_prod_right

section Correlation

private abbrev SampleTorus (d : ℕ) := UnitAddTorus (Fin d)
private abbrev SampleSpace (d : ℕ) := EuclideanSpace ℝ (Fin d)
private abbrev SampleLattice (d M : ℕ) := Fin d → ZMod M
private abbrev SampleTriple (d : ℕ) := SampleTorus d × (SampleSpace d × SampleTorus d)

variable {d M : ℕ}

variable (A : Finset (SampleLattice d M)) (L r : ℝ) (s : ℤ)

noncomputable def croppedSamplePair (z : (SampleLattice d M)) (h : (SampleTorus d)) (v : (SampleSpace d)) (x : (SampleTorus d)) : ℝ :=
  croppedTorusSample A L r s z h x *
    croppedTorusSample A L r s z h (x + physicalTorusShift L (fun i => v i))

noncomputable def croppedSampleCorrelation (ν : Measure (SampleTorus d)) (μ : Measure (SampleSpace d)) (z : (SampleLattice d M)) (h : (SampleTorus d)) : ℝ :=
  ∫ v, ∫ x, croppedSamplePair A L r s z h v x ∂ν ∂μ

private theorem measurable_physicalTorusShift (L : ℝ) :
    Measurable (fun v : (SampleSpace d) => physicalTorusShift L (fun i => v i)) := by
  apply measurable_pi_lambda
  intro i
  change Measurable (fun v : (SampleSpace d) => ((v i / L : ℝ) : UnitAddCircle))
  exact AddCircle.measurable_mk'.comp (by fun_prop)

theorem measurable_croppedSamplePair (z : (SampleLattice d M)) :
    Measurable (fun p : (SampleTriple d) => croppedSamplePair A L r s z p.1 p.2.1 p.2.2) := by
  have hh : Measurable (fun p : (SampleTriple d) => p.1) := measurable_fst
  have hx : Measurable (fun p : (SampleTriple d) => p.2.2) := measurable_snd.comp measurable_snd
  have hv : Measurable (fun p : (SampleTriple d) => p.2.1) := measurable_fst.comp measurable_snd
  have hshift := (measurable_physicalTorusShift (d := d) L).comp hv
  have hsample := measurable_croppedTorusSample_joint A L r s z
  exact (hsample.comp (hx.prodMk hh)).mul (hsample.comp ((hx.add hshift).prodMk hh))

theorem croppedSamplePair_bounds (z : (SampleLattice d M)) (h : (SampleTorus d)) (v : (SampleSpace d)) (x : (SampleTorus d)) :
    0 ≤ croppedSamplePair A L r s z h v x ∧ croppedSamplePair A L r s z h v x ≤ 1 := by
  obtain ⟨ha₀, ha₁⟩ := croppedTorusSample_bounds A L r s z h x
  obtain ⟨hb₀, hb₁⟩ := croppedTorusSample_bounds A L r s z h
    (x + physicalTorusShift L (fun i => v i))
  exact ⟨mul_nonneg ha₀ hb₀,
    (mul_le_mul_of_nonneg_right ha₁ hb₀).trans (by simpa only [one_mul] using hb₁)⟩

private theorem croppedSamplePair_integrable_comp {X : Type*} [MeasurableSpace X]
    (ρ : Measure X) [IsFiniteMeasure ρ] (z : (SampleLattice d M))
    (g : X → (SampleTriple d)) (hg : Measurable g) :
    Integrable (fun x => croppedSamplePair A L r s z (g x).1 (g x).2.1 (g x).2.2) ρ := by
  refine Integrable.of_bound ((measurable_croppedSamplePair A L r s z).comp hg).aestronglyMeasurable 1 ?_
  exact ae_of_all _ fun x => by
    obtain ⟨h₀,h₁⟩ := croppedSamplePair_bounds A L r s z (g x).1 (g x).2.1 (g x).2.2
    simpa only [Real.norm_eq_abs, abs_of_nonneg h₀] using h₁

theorem croppedSampleCorrelation_integrable (ν : Measure (SampleTorus d))
    (μ : Measure (SampleSpace d)) [IsFiniteMeasure ν] [IsFiniteMeasure μ]
    (z : (SampleLattice d M)) : Integrable (croppedSampleCorrelation A L r s ν μ z) ν := by
  have hf := croppedSamplePair_integrable_comp A L r s (ν.prod (μ.prod ν)) z
    (id : (SampleTriple d) → _)
    measurable_id
  apply hf.integral_prod_left.congr
  filter_upwards [hf.prod_right_ae] with h hh
  exact integral_prod _ hh

variable [NeZero M]

noncomputable def croppedSamplePairAverage (h : (SampleTorus d)) (v : (SampleSpace d)) (x : (SampleTorus d)) : ℝ :=
  (∑ z : (SampleLattice d M), croppedSamplePair A L r s z h v x) / (M : ℝ)^d

private theorem croppedSamplePairAverage_integrable_comp {X : Type*} [MeasurableSpace X]
    (ρ : Measure X) [IsFiniteMeasure ρ]
    (g : X → (SampleTriple d)) (hg : Measurable g) :
    Integrable (fun x => croppedSamplePairAverage A L r s (g x).1 (g x).2.1 (g x).2.2) ρ := by
  unfold croppedSamplePairAverage
  exact (integrable_finsetSum univ fun z _ =>
    croppedSamplePair_integrable_comp A L r s ρ z g hg).div_const _

theorem croppedSampleCorrelation_average_rotate (ν : Measure (SampleTorus d)) (μ : Measure (SampleSpace d))
    [IsFiniteMeasure ν] [IsFiniteMeasure μ] :
    (∑ z : (SampleLattice d M), ∫ h, croppedSampleCorrelation A L r s ν μ z h ∂ν) / (M : ℝ)^d =
      ∫ v, ∫ x, ∫ h, croppedSamplePairAverage A L r s h v x ∂ν ∂ν ∂μ := by
  rw [← integral_rotate_three
    (croppedSamplePairAverage_integrable_comp A L r s (ν.prod (μ.prod ν)) id measurable_id)]
  simp only [croppedSamplePairAverage, integral_div]
  rw [← integral_finsetSum univ (fun z _ => croppedSampleCorrelation_integrable A L r s ν μ z)]
  congr 1
  apply integral_congr_ae
  filter_upwards with h
  unfold croppedSampleCorrelation
  rw [← integral_finsetSum univ (fun z _ =>
    (croppedSamplePair_integrable_comp A L r s (μ.prod ν) z (fun p => (h, p)) (by fun_prop)).integral_prod_left)]
  apply integral_congr_ae
  filter_upwards with v
  exact (integral_finsetSum univ fun z _ => croppedSamplePair_integrable_comp A L r s ν z
    (fun x => (h, (v, x))) (by fun_prop)).symm



noncomputable def latticeIndicatorCorr (w : (SampleLattice d M)) : ℝ :=
  (∑ z : (SampleLattice d M), torusCropIndicator A z * torusCropIndicator A (z + w)) / (M : ℝ)^d

theorem latticeIndicatorCorr_nonneg (w : (SampleLattice d M)) : 0 ≤ latticeIndicatorCorr A w := by
  apply div_nonneg _ (pow_nonneg (Nat.cast_nonneg _) _)
  exact Finset.sum_nonneg fun z _ =>
    mul_nonneg (torusCropIndicator_bounds A z).1 (torusCropIndicator_bounds A (z + w)).1

noncomputable def latticeRoundedShift (r : ℝ) (s : ℤ) (y : Fin d → ℝ) (h : (SampleTorus d)) (v : (SampleSpace d)) : (SampleLattice d M) :=
  s • torusReduce M (fun i => cellStep (y i + cellRepresentative (h i)) (r * v i))

private theorem euclidean_coordinate_le_one {v : (SampleSpace d)} (hv : ‖v‖ = 1) (i : Fin d) :
    |v i| ≤ 1 := by
  have hsum : (∑ j, (v j)^2) = 1 := by
    rw [← EuclideanSpace.real_norm_sq_eq, hv, one_pow]
  have hi := Finset.single_le_sum (f := fun j => (v j)^2)
    (fun j _ => sq_nonneg _) (mem_univ i)
  rw [hsum] at hi
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

theorem integral_croppedSamplePairAverage_of_crop (ν : Measure (SampleTorus d))
    {x : (SampleTorus d)} (hx : x ∈ unitTorusCropSet L) (hL : 0 < L) (v : (SampleSpace d)) (hv : ∀ i, |v i| ≤ 1) :
    (∫ h, croppedSamplePairAverage A L r s h v x ∂ν) =
      unitTorusCropIndicator L x * unitTorusCropIndicator L (x + physicalTorusShift L (fun i => v i)) *
        ∫ h, latticeIndicatorCorr A
          (latticeRoundedShift (M := M) r s (fun i => r * L * cellRepresentative (x i)) h v) ∂ν := by
  have he (h : (SampleTorus d)) :
      croppedSamplePairAverage A L r s h v x =
        unitTorusCropIndicator L x * unitTorusCropIndicator L (x + physicalTorusShift L (fun i => v i)) *
          latticeIndicatorCorr A
            (latticeRoundedShift (M := M) r s (fun i => r * L * cellRepresentative (x i)) h v) :=
    by
      simpa only [croppedSamplePairAverage, croppedSamplePair, latticeIndicatorCorr,
        latticeRoundedShift, torusSampleBase, Fintype.card_fin] using
        (croppedTorusSample_average_pair (ι := Fin d) (M := M) A hL r s h hx hv)
  simp_rw [he, integral_const_mul]

/-- A starting-position-independent cell-shift average bounds the mean
correlation of the cropped samples after Fubini. -/
theorem croppedSampleCorrelation_average_le_kernel (ν : Measure (SampleTorus d)) (μ : Measure (SampleSpace d))
    [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
    (hL : 0 < L) (hsphere : ∀ᵐ v ∂μ, ‖v‖ = 1)
    (K : (SampleSpace d) → ℝ) (hK : Integrable K μ)
    (hshift : ∀ (y : Fin d → ℝ) (v : (SampleSpace d)),
      (∫ h, latticeIndicatorCorr A (latticeRoundedShift (M := M) r s y h v) ∂ν) = K v) :
    (∑ z : (SampleLattice d M), ∫ h, croppedSampleCorrelation A L r s ν μ z h ∂ν) / (M : ℝ)^d ≤
      ∫ v, K v ∂μ := by
  have hpos (v : (SampleSpace d)) : 0 ≤ K v := by
    rw [← hshift (fun _ => 0) v]
    exact integral_nonneg fun h => latticeIndicatorCorr_nonneg A _
  have hfull := croppedSamplePairAverage_integrable_comp A L r s (ν.prod (μ.prod ν))
    (id : (SampleTriple d) → (SampleTriple d)) measurable_id
  rw [croppedSampleCorrelation_average_rotate A L r s ν μ]
  apply integral_mono_ae hfull.integral_prod_right.integral_prod_left hK
  filter_upwards [hsphere] with v hv
  have hmid : Integrable (fun x => ∫ h, croppedSamplePairAverage A L r s h v x ∂ν) ν :=
    (croppedSamplePairAverage_integrable_comp A L r s (ν.prod ν)
      (fun p : (SampleTorus d) × (SampleTorus d) => (p.1, (v, p.2))) (by fun_prop)).integral_prod_right
  calc
    _ ≤ ∫ _x : (SampleTorus d), K v ∂ν := by
      apply integral_mono hmid (integrable_const _)
      intro x
      change (∫ h, croppedSamplePairAverage A L r s h v x ∂ν) ≤ K v
      by_cases hx : x ∈ unitTorusCropSet L
      · rw [integral_croppedSamplePairAverage_of_crop A L r s ν hx hL v (euclidean_coordinate_le_one hv),
          hshift]
        obtain ⟨hy₀,hy₁⟩ := unitTorusCropIndicator_bounds L (x + physicalTorusShift L (fun j => v j))
        have hc : unitTorusCropIndicator L x *
            unitTorusCropIndicator L (x + physicalTorusShift L (fun j => v j)) ≤ 1 :=
          (mul_le_mul_of_nonneg_right (unitTorusCropIndicator_bounds L x).2 hy₀).trans
            (by simpa only [one_mul] using hy₁)
        exact mul_le_of_le_one_left (hpos v) hc
      · have hz (h : (SampleTorus d)) : croppedSamplePairAverage A L r s h v x = 0 := by
          simp [croppedSamplePairAverage, croppedSamplePair, croppedTorusSample,
            unitTorusCropIndicator, hx]
        simp_rw [hz, integral_zero]
        exact hpos v
    _ = _ := by simp

/-- A finite spectral representation of the unmasked cell-shift average
can be integrated term by term after removing the crop. -/
theorem croppedSampleCorrelation_average_le_finiteSpectrum {W : Type*} [Fintype W]
    (ν : Measure (SampleTorus d)) (μ : Measure (SampleSpace d))
    [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
    (hL : 0 < L) (hsphere : ∀ᵐ v ∂μ, ‖v‖ = 1)
    (weight : W → ℝ) (kernel : W → (SampleSpace d) → ℝ)
    (hkernel : ∀ w, Integrable (kernel w) μ)
    (hshift : ∀ (y : Fin d → ℝ) (v : (SampleSpace d)),
      (∫ h, latticeIndicatorCorr A (latticeRoundedShift (M := M) r s y h v) ∂ν) =
        ∑ w, weight w * kernel w v) :
    (∑ z : (SampleLattice d M), ∫ h, croppedSampleCorrelation A L r s ν μ z h ∂ν) / (M : ℝ)^d ≤
      ∑ w, weight w * ∫ v, kernel w v ∂μ := by
  let K (v : (SampleSpace d)) := ∑ w, weight w * kernel w v
  have hK : Integrable K μ := integrable_finsetSum univ fun w _ => (hkernel w).const_mul _
  refine (croppedSampleCorrelation_average_le_kernel A L r s ν μ hL hsphere K hK hshift).trans_eq ?_
  dsimp only [K]
  rw [integral_finsetSum univ (fun w _ => (hkernel w).const_mul _)]
  simp only [integral_const_mul]

end Correlation

end DaviesH2

end

-- DaviesRoundedAverage
section

namespace DaviesH2

open MeasureTheory UnitAddTorus Finset
open scoped ComplexConjugate

private theorem cellStep_fract (s v : ℝ) : cellStep (Int.fract s) v = cellStep s v := by
  unfold cellStep
  rw [Int.floor_fract,sub_zero,Int.fract,show s-(⌊s⌋ : ℤ)+v = s+v-(⌊s⌋ : ℤ) by ring,
    Int.floor_sub_intCast]

private theorem shifted_representative (u : UnitAddCircle) (a : ℝ) :
    cellRepresentative (u+(a : UnitAddCircle)) = Int.fract (cellRepresentative u+a) := by
  have h : (cellRepresentative u : UnitAddCircle) = u := AddCircle.coe_equivIco
  rw [← cellRepresentative_cast,AddCircle.coe_add, h]

private theorem measurable_rounding_cos {d : ℕ} (φ v : Fin d → ℝ) :
    Measurable (fun u : UnitAddTorus (Fin d) =>
      (shellPhase (∑ i, φ i*(cellStep (cellRepresentative (u i)) (v i) : ℝ))).re) := by
  simp_rw [← rounded_multiplier_pointwise φ v]
  have hm := measurable_fractionalPhase φ
  fun_prop

theorem re_cellMultiplier_eq_rounding_integral {d : ℕ} (φ v : Fin d → ℝ) :
    (cellMultiplier φ v).re = ∫ h : UnitAddTorus (Fin d),
      (shellPhase (∑ i, φ i*(cellStep (cellRepresentative (h i)) (v i) : ℝ))).re := by
  let F (u : UnitAddTorus (Fin d)) := shellPhase (∑ i, φ i*v i) *
    (conj (fractionalPhase φ u)*fractionalPhase φ (u+cellShift v))
  have hF : Integrable F := by
    have hm : Measurable F := by
      have := measurable_fractionalPhase φ
      dsimp [F]
      fun_prop
    exact Integrable.of_bound hm.aestronglyMeasurable 1
      (ae_of_all _ fun u => by simp [F,norm_fractionalPhase])
  have h := integral_re hF
  change (∫ u, (F u).re) = (∫ u, F u).re at h
  simp_rw [← rounded_multiplier_pointwise φ v]
  change _ = ∫ u, (F u).re
  rw [h]
  simp [cellMultiplier,F,integral_const_mul]

/-- Arbitrary starting positions leave the shared-cell rounding
autocorrelation unchanged under uniform Haar cell shifts. -/
theorem rounding_integral_translate {d : ℕ} (φ y v : Fin d → ℝ) :
    (∫ h : UnitAddTorus (Fin d),
      (shellPhase (∑ i, φ i*(cellStep (y i+cellRepresentative (h i)) (v i) : ℝ))).re) =
        (cellMultiplier φ v).re := by
  let F (h : UnitAddTorus (Fin d)) :=
    (shellPhase (∑ i, φ i*(cellStep (cellRepresentative (h i)) (v i) : ℝ))).re
  have hs (h : UnitAddTorus (Fin d)) (i : Fin d) :
      cellStep (cellRepresentative ((h+cellShift y) i)) (v i) =
        cellStep (y i+cellRepresentative (h i)) (v i) := by
    change cellStep (cellRepresentative (h i+(y i : UnitAddCircle))) _ = _
    rw [shifted_representative,cellStep_fract,add_comm]
  have he (h : UnitAddTorus (Fin d)) :
      (shellPhase (∑ i, φ i*(cellStep (y i+cellRepresentative (h i)) (v i) : ℝ))).re =
        F (h+cellShift y) := by simp only [F,hs]
  rw [re_cellMultiplier_eq_rounding_integral]
  simp_rw [he]
  change (∫ h, F (h+cellShift y)) = ∫ h, F h
  rw [DaviesSpectral.torus_volume]
  exact integral_add_right_eq_self F (cellShift y)

/-- The integer-torus pair count after interpolation, averaged over the
common cell shift, has the interpolation spectral multiplier. -/
theorem shifted_discreteCorr_spectrum {d M : ℕ} [NeZero M] (A : Finset (Fin d → ZMod M))
    (s : ℕ) (y v : Fin d → ℝ) :
    (∫ u : UnitAddTorus (Fin d),
      discreteCorr A (fun i => (((s : ℤ)*cellStep
        (y i+cellRepresentative (u i)) (v i) : ℤ) : ZMod M))) =
      ∑ w, discreteWeight A w * (cellMultiplier (fun i => (s : ℝ)*latticeFrequency w i) v).re := by
  let F (w : Fin d → ZMod M) (u : UnitAddTorus (Fin d)) :=
    (shellPhase (∑ i, ((s : ℝ)*latticeFrequency w i)*
      (cellStep (y i+cellRepresentative (u i)) (v i) : ℝ))).re
  have he (u : UnitAddTorus (Fin d)) :
      discreteCorr A (fun i => (((s : ℤ)*cellStep
        (y i+cellRepresentative (u i)) (v i) : ℤ) : ZMod M)) =
      ∑ w, discreteWeight A w * F w u := by
    rw [discreteCorr_spectrum A (fun i => (s : ℤ)*cellStep (y i+cellRepresentative (u i)) (v i))]
    apply Finset.sum_congr rfl
    intro w _
    dsimp only [F]
    push_cast
    simp only [mul_assoc,(mul_comm (s : ℝ) (latticeFrequency w _))]
  have hF (w : Fin d → ZMod M) : Integrable (F w) := by
    let φ := fun i => (s : ℝ)*latticeFrequency w i
    have hs (u : UnitAddTorus (Fin d)) :
        F w u = (shellPhase (∑ i, φ i*(cellStep (cellRepresentative ((u+cellShift y) i))
          (v i) : ℝ))).re := by
      dsimp only [F,φ]
      congr 2
      apply Finset.sum_congr rfl
      intro i _
      have he' : cellStep (y i+cellRepresentative (u i)) (v i) =
          cellStep (cellRepresentative ((u+cellShift y) i)) (v i) := by
        change _ = cellStep (cellRepresentative (u i+(y i : UnitAddCircle))) (v i)
        rw [shifted_representative,cellStep_fract,add_comm]
      rw [he']
    apply Integrable.of_bound _ 1 (ae_of_all _ fun u => ?_)
    · rw [show F w = fun u => (shellPhase (∑ i, φ i*(cellStep (cellRepresentative ((u+cellShift y) i))
          (v i) : ℝ))).re from funext hs]
      exact ((measurable_rounding_cos φ v).comp (by fun_prop)).aestronglyMeasurable
    · rw [Real.norm_eq_abs]
      exact (Complex.abs_re_le_norm _).trans_eq (norm_shellPhase _)
  simp_rw [he]
  rw [integral_finsetSum _ (fun w _ => (hF w).const_mul _)]
  simp_rw [integral_const_mul]
  apply Finset.sum_congr rfl
  intro w _
  exact congrArg (fun x => discreteWeight A w * x) (rounding_integral_translate _ _ _)

end DaviesH2

end

-- DaviesSampleCorrelationSpectrum
section



namespace DaviesH2

open MeasureTheory Finset
open scoped BigOperators MeasureTheory

theorem latticeIndicatorCorr_eq_discreteCorr {d M : ℕ} [NeZero M]
    (A : Finset (Fin d → ZMod M)) (w : Fin d → ZMod M) :
    latticeIndicatorCorr A w = discreteCorr A w := by
  classical
  unfold latticeIndicatorCorr discreteCorr
  congr 1
  refine Finset.sum_congr rfl fun z _ => ?_
  by_cases hz : z ∈ A <;> by_cases hzw : z + w ∈ A <;> simp [torusCropIndicator, hz, hzw]

private theorem latticeRoundedShift_nat {d M : ℕ} (r : ℝ) (s : ℕ) (y : Fin d → ℝ)
    (h : UnitAddTorus (Fin d)) (v : EuclideanSpace ℝ (Fin d)) :
    latticeRoundedShift (M := M) r (s : ℤ) y h v =
      fun i => (((s : ℤ) * cellStep (y i + cellRepresentative (h i)) (r * v i) : ℤ) : ZMod M) := by
  funext i
  simp only [latticeRoundedShift, Pi.smul_apply, torusReduce, zsmul_eq_mul, Int.cast_mul]

theorem croppedSampleCorrelation_integrable_on_sphere {d M : ℕ}
    (hd : 0 < d) (A : Finset (Fin d → ZMod M)) (L r : ℝ) (s : ℤ)
    (z : Fin d → ZMod M) :
    Integrable (croppedSampleCorrelation A L r s volume (centralSphereProbability d) z) := by
  let : IsProbabilityMeasure (volume : Measure (UnitAddTorus (Fin d))) := by
    rw [DaviesSpectral.torus_volume]
    infer_instance
  let : IsProbabilityMeasure (centralSphereProbability d) :=
    centralSphereProbability_isProbabilityMeasure hd
  exact croppedSampleCorrelation_integrable A L r s volume (centralSphereProbability d) z

theorem croppedSampleCorrelation_average_le_spectrum {d M : ℕ} [NeZero M]
    (hd : 0 < d) (A : Finset (Fin d → ZMod M)) {L : ℝ} (hL : 0 < L) (r : ℝ) (s : ℕ) :
    (∑ z : Fin d → ZMod M,
      ∫ h, croppedSampleCorrelation A L r (s : ℤ) volume (centralSphereProbability d) z h) /
        (M : ℝ)^d ≤
      ∑ w : Fin d → ZMod M, discreteWeight A w *
        sphericalCellMultiplier r (fun i => (s : ℝ) * latticeFrequency w i) := by
  let ν : Measure (UnitAddTorus (Fin d)) := volume
  let μ := centralSphereProbability d
  let : IsProbabilityMeasure ν := by
    dsimp only [ν]
    rw [DaviesSpectral.torus_volume]
    infer_instance
  let : IsProbabilityMeasure μ := centralSphereProbability_isProbabilityMeasure hd
  let φ (w : Fin d → ZMod M) (i : Fin d) := (s : ℝ) * latticeFrequency w i
  let q (v : EuclideanSpace ℝ (Fin d)) (i : Fin d) : ℝ := r * v i
  let kernel (w : Fin d → ZMod M) (v : EuclideanSpace ℝ (Fin d)) :=
    (cellMultiplier (φ w) (q v)).re
  have hq : Measurable q := by dsimp [q]; fun_prop
  have hf (w : Fin d → ZMod M) : Integrable (fun v => cellMultiplier (φ w) (q v)) μ := by
    obtain ⟨hm,hb⟩ := measurable_integrable_cellMultiplier (φ w)
    exact Integrable.of_bound (hm.comp hq).aestronglyMeasurable 1 (ae_of_all _ fun v => hb (q v))
  have hshift (y : Fin d → ℝ) (v : EuclideanSpace ℝ (Fin d)) :
      (∫ h, latticeIndicatorCorr A (latticeRoundedShift (M := M) r (s : ℤ) y h v) ∂ν) =
        ∑ w, discreteWeight A w * kernel w v := by
    simp_rw [latticeRoundedShift_nat, latticeIndicatorCorr_eq_discreteCorr]
    exact shifted_discreteCorr_spectrum A s y (q v)
  refine (croppedSampleCorrelation_average_le_finiteSpectrum A L r (s : ℤ) ν μ hL
    (centralSphereProbability_norm d) (discreteWeight A) kernel (fun w => (hf w).re) hshift).trans_eq ?_
  refine Finset.sum_congr rfl fun w _ => ?_
  exact congrArg (fun c : ℝ => discreteWeight A w * c) (integral_re (hf w))

end DaviesH2

end

-- DaviesScalarSpectrumAverage
section

namespace DaviesH2

open Finset

/-- The averaged angular spectrum is small because each true-shell
correlation vanishes on the cropped color class. -/
theorem mean_spherical_samples_le {d M T : ℕ} [NeZero M] (hT : 0 < T)
    (A : Finset (Fin d → ZMod M)) (s N : Fin T → ℕ) {ε δ : ℝ}
    (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (hforbid : ∀ t : Fin T, ∀ v ∈ fullShell d (N t),
      ∀ x ∈ A, x+torusReduce M (fun i => (s t : ℤ)*v i) ∉ A)
    (hCompare : ∀ θ : Fin d → ℝ, ∃ bad : Finset (Fin T),
      (bad.card : ℝ) ≤ δ*T ∧ ∀ t ∉ bad,
        |sphericalCellMultiplier (Real.sqrt (N t)) (fun i => (s t : ℝ)*θ i) -
          (normalizedFullShell (N t) (fun i => (s t : ℝ)*θ i)).re| ≤ ε)
    (hd : 0 < d) :
    ((∑ t, ∑ w, discreteWeight A w * sphericalCellMultiplier (Real.sqrt (N t))
      (fun i => (s t : ℝ)*latticeFrequency w i)) / T) ≤ ε+2*δ := by
  let : Nonempty (Fin T) := ⟨⟨0,hT⟩⟩
  let X := Fin d → ZMod M
  let a (w : X) (t : Fin T) :=
    (normalizedFullShell (N t) (fun i => (s t : ℝ)*latticeFrequency w i)).re
  let b (w : X) (t : Fin T) :=
    sphericalCellMultiplier (Real.sqrt (N t)) (fun i => (s t : ℝ)*latticeFrequency w i)
  have hA (w : X) (t : Fin T) : |a w t| ≤ 1 :=
    (Complex.abs_re_le_norm _).trans (norm_normalizedFullShell_le_one _)
  have hB (w : X) (t : Fin T) : |b w t| ≤ 1 := abs_sphericalCellMultiplier_le_one hd _ _
  have h := filtered_spectral_error (discreteWeight A) a b hε hδ (discreteWeight_nonneg A)
    (discreteWeight_mass_le_one A) hA hB (fun w => by simpa only [Fintype.card_fin] using hCompare (latticeFrequency w))
  have hz (t : Fin T) : ∑ w, discreteWeight A w * a w t = 0 := by
    apply shell_discrete_spectrum_eq_zero
    intro v hv
    rw [← latticeIndicatorCorr_eq_discreteCorr]
    change latticeIndicatorCorr A (torusReduce M (fun i => (s t : ℤ)*v i)) = 0
    unfold latticeIndicatorCorr
    rw [torusCropIndicator_autocorrelation_eq_zero A _ (hforbid t v hv),zero_div]
  have he (g : X → Fin T → ℝ) :
      (∑ w, discreteWeight A w*((∑ t, g w t)/(Fintype.card (Fin T) : ℝ))) =
        (∑ t, ∑ w, discreteWeight A w*g w t) / (T : ℝ) := by
    simp_rw [Fintype.card_fin,← mul_div_assoc]
    rw [← Finset.sum_div]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
  rw [he,he] at h
  simp only [hz,Finset.sum_const_zero,zero_div,sub_zero] at h
  exact (le_abs_self _).trans h

end DaviesH2

end

-- DaviesColorLattice
section



namespace DaviesH2

open Finset

/-- A unit-distance coloring restricts to all integer displacement vectors
of a fixed positive square norm after a common rescaling. -/
theorem exists_integerShellColoring {d k N : ℕ} (hN : 0 < N)
    (hc : (Erdos704.unitDistanceGraph d).Colorable k) :
    ∃ color : (Fin d → ℤ) → Fin k,
      ∀ x v : Fin d → ℤ, (∑ i, v i^2) = (N : ℤ) → color (x+v) ≠ color x := by
  obtain ⟨c⟩ := hc
  let r := Real.sqrt N
  have hr : 0 < r := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN)
  let E (x : Fin d → ℤ) : EuclideanSpace ℝ (Fin d) :=
    WithLp.toLp 2 (fun i => (x i : ℝ)/r)
  refine ⟨fun x => c (E x), fun x v hv => ?_⟩
  have hadj : (Erdos704.unitDistanceGraph d).Adj (E (x+v)) (E x) := by
    change dist (E (x+v)) (E x) = 1
    rw [dist_eq_norm]
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1
    rw [EuclideanSpace.real_norm_sq_eq,one_pow]
    have he (i : Fin d) : (E (x+v)-E x) i = (v i : ℝ)/r := by
      change ((x i+v i : ℤ) : ℝ)/r-(x i : ℝ)/r = _
      push_cast
      ring
    simp_rw [he,div_pow]
    rw [← Finset.sum_div,show r^2 = (N : ℝ) from Real.sq_sqrt (by positivity)]
    have h : (∑ i, (v i : ℝ)^2) = (N : ℝ) := by exact_mod_cast hv
    rw [h,div_self (by positivity)]
  exact c.valid hadj

theorem exists_cropped_integerShellColor {d k N : ℕ} (hN : 0 < N) (hk : 0 < k)
    (hc : (Erdos704.unitDistanceGraph d).Colorable k) {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℕ, ∃ _hM : 0 < M, ∃ A : Finset (Fin d → ZMod M),
      1/(k : ℝ)-ε ≤ (A.card : ℝ)/(M : ℝ)^d ∧
      ∀ x ∈ A, ∀ v : Fin d → ℤ, (∑ i, v i^2) = (N : ℤ) →
        x + torusReduce M v ∉ A := by
  obtain ⟨color,hcolor⟩ := exists_integerShellColoring hN hc
  let S : Set (Fin d → ℤ) := {v | (∑ i, v i^2) = (N : ℤ)}
  let : Nonempty (Fin k) := ⟨⟨0,hk⟩⟩
  have hb (v : Fin d → ℤ) (hv : v ∈ S) (i : Fin d) :
      -(N : ℤ) ≤ v i ∧ v i ≤ N := by
    change (∑ j, v j^2) = (N : ℤ) at hv
    have hi : v i^2 ≤ (N : ℤ) := by
      rw [← hv]
      exact Finset.single_le_sum (fun j _ => sq_nonneg (v j)) (Finset.mem_univ i)
    apply abs_le.mp
    by_contra! h
    have h' : (N : ℤ)+1 ≤ |v i| := by omega
    have hs := pow_le_pow_left₀ (show (0 : ℤ) ≤ (N : ℤ)+1 by omega) h' 2
    rw [sq_abs] at hs
    nlinarith only [hs,hi,sq_nonneg (N : ℤ),show (0 : ℤ) ≤ N by omega]
  obtain ⟨M₀,hM₀,h⟩ := exists_torusCrop_dense N color S hb hcolor ε hε
  obtain ⟨_,A,hA,_,hA'⟩ := h M₀ le_rfl
  refine ⟨M₀,hM₀,A,?_,hA'⟩
  simpa only [Fintype.card_fin] using hA

end DaviesH2

end

-- DaviesSampleSelection
section

namespace DaviesH2

open MeasureTheory
open scoped ENNReal

/-- Use a single penalized mean to choose a sample with high density and
small correlation. This avoids a second conditioning argument. -/
theorem select_dense_low_correlation {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {D C : X → ℝ} (hD : Integrable D μ) (hC : Integrable C μ)
    (hD₁ : ∀ x, D x ≤ 1) (hC₀ : ∀ x, 0 ≤ C x) {L a : ℝ} (hL : 0 < L)
    (hmean : a < (∫ x, D x ∂μ) - L*(∫ x, C x ∂μ)) :
    ∃ x, a < D x ∧ C x < (1-a)/L := by
  have hsample : ∃ x, a < D x - L*C x := by
    by_contra! hb
    have hi := integral_mono (hD.sub (hC.const_mul L)) (integrable_const a) hb
    simp only [Pi.sub_apply] at hi
    rw [integral_sub hD (hC.const_mul L), integral_const_mul] at hi
    simp at hi
    linarith only [hi, hmean]
  obtain ⟨x,hx⟩ := hsample
  have hnon := mul_nonneg hL.le (hC₀ x)
  exact ⟨x, by linarith, (lt_div_iff₀ hL).2 (by linarith [hD₁ x])⟩

end DaviesH2

end

-- DaviesFiniteSampleSelection
section

open Finset MeasureTheory

namespace DaviesH2

/-- Average over two independent uniform finite indices and a measured sample. -/
noncomputable def finiteSampleMean {T Z H : Type*} [Fintype T] [Fintype Z]
    [MeasurableSpace H] (μ : Measure H) (f : T → Z → H → ℝ) : ℝ :=
  (∑ t, ∑ z, ∫ h, f t z h ∂μ) / ((Fintype.card T : ℝ) * (Fintype.card Z : ℝ))

private theorem exists_above_finite_average {T Z : Type*} [Fintype T] [Fintype Z]
    [Nonempty T] [Nonempty Z] (f : T → Z → ℝ) {a : ℝ}
    (hav : a < (∑ t, ∑ z, f t z) / ((Fintype.card T : ℝ) * (Fintype.card Z : ℝ))) :
    ∃ t z, a < f t z := by
  by_contra! h
  have hT : (0 : ℝ) < Fintype.card T := by exact_mod_cast (Fintype.card_pos (α := T))
  have hZ : (0 : ℝ) < Fintype.card Z := by exact_mod_cast (Fintype.card_pos (α := Z))
  have hsum : (∑ t, ∑ z, f t z) ≤ ((Fintype.card T : ℝ) * (Fintype.card Z : ℝ)) * a := by
    calc
      _ ≤ ∑ _ : T, ∑ _ : Z, a := Finset.sum_le_sum fun t _ => Finset.sum_le_sum fun z _ => h t z
      _ = _ := by simp [nsmul_eq_mul, mul_assoc]
  exact (not_lt_of_ge ((div_le_iff₀ (mul_pos hT hZ)).mpr (by simpa only [mul_comm a] using hsum))) hav

/-- A density gain and a correlation bound for one sample follow from their respective means. -/
theorem select_finite_dense_low_correlation {T Z H : Type*} [Fintype T] [Fintype Z]
    [Nonempty T] [Nonempty Z] [MeasurableSpace H] {μ : Measure H} [IsProbabilityMeasure μ]
    {D C : T → Z → H → ℝ} (hD : ∀ t z, Integrable (D t z) μ)
    (hC : ∀ t z, Integrable (C t z) μ) (hD₁ : ∀ t z h, D t z h ≤ 1)
    (hC₀ : ∀ t z h, 0 ≤ C t z h) {m η : ℝ} (hη : 0 < η)
    (hmeanD : m - η / 4 ≤ finiteSampleMean μ D)
    (hmeanC : finiteSampleMean μ C ≤ η / (4 * ((2 + |m - η|) / η))) :
    ∃ t z h, m - η ≤ D t z h ∧ C t z h ≤ η := by
  let P : ℝ := (2 + |m - η|) / η
  have hP : 0 < P := div_pos (by positivity) hη
  have hweighted : P * finiteSampleMean μ C ≤ η / 4 := by
    calc
      _ ≤ P * (η / (4 * P)) := mul_le_mul_of_nonneg_left hmeanC hP.le
      _ = _ := by field_simp [hP.ne']
  have hmean : m - η < finiteSampleMean μ D - P * finiteSampleMean μ C := by
    linarith only [hη, hmeanD, hweighted]
  let f (t : T) (z : Z) : ℝ := (∫ h, D t z h ∂μ) - P * (∫ h, C t z h ∂μ)
  have hsum : (∑ t, ∑ z, f t z) = (∑ t, ∑ z, ∫ h, D t z h ∂μ) -
      P * (∑ t, ∑ z, ∫ h, C t z h ∂μ) := by
    simp only [f, Finset.sum_sub_distrib, Finset.mul_sum]
  have hav : m - η < (∑ t, ∑ z, f t z) / ((Fintype.card T : ℝ) * (Fintype.card Z : ℝ)) := by
    calc
      _ < finiteSampleMean μ D - P * finiteSampleMean μ C := hmean
      _ = _ := by rw [hsum]; unfold finiteSampleMean; ring
  obtain ⟨t, z, htz⟩ := exists_above_finite_average f hav
  obtain ⟨h, hdense, hsmall⟩ := select_dense_low_correlation
    (hD t z) (hC t z) (hD₁ t z) (hC₀ t z) hP htz
  have hpenalty : P * η = 2 + |m - η| := div_mul_cancel₀ _ hη.ne'
  have hcut : (1 - (m - η)) / P ≤ η := by
    apply (div_le_iff₀ hP).mpr
    rw [mul_comm η P, hpenalty]
    linarith only [neg_le_abs (m - η)]
  exact ⟨t, z, h, hdense.le, hsmall.le.trans hcut⟩


end DaviesH2

end

-- DaviesIndicatorTransfer
section



namespace DaviesH2

open MeasureTheory UnitAddTorus Finset

noncomputable def scalarSampleCorr {d M : ℕ} (A : Finset (Fin d → ZMod M))
    (L r : ℝ) (s : ℕ) (z : Fin d → ZMod M) (h : UnitAddTorus (Fin d)) : ℝ :=
  ∫ v : EuclideanSpace ℝ (Fin d), ∫ x,
    croppedTorusSample A L r (s : ℤ) z h x *
      croppedTorusSample A L r (s : ℤ) z h (x+physicalTorusShift L v.ofLp)
    ∂volume ∂centralSphereProbability d

/-- The analytic sampling step needed by the final color-class transfer. -/
def ScalarSampleCorrelationEstimate : Prop :=
  ∀ {d M : ℕ} [NeZero M], 0 < d → ∀ (A : Finset (Fin d → ZMod M))
    (L : ℝ), 0 < L → ∀ (r : ℝ) (s : ℕ),
      (∀ z, Integrable (scalarSampleCorr A L r s z)) ∧
      (∑ z, ∫ h, scalarSampleCorr A L r s z h) / (M : ℝ)^d ≤
        ∑ w, discreteWeight A w * sphericalCellMultiplier r (fun i => (s : ℝ)*latticeFrequency w i)

private theorem sample_indicator {d M : ℕ} (A : Finset (Fin d → ZMod M))
    (L r : ℝ) (s : ℕ) (z : Fin d → ZMod M) (h : UnitAddTorus (Fin d)) :
    ∃ S : Set (DaviesCert.Torus d), MeasurableSet S ∧
      (∫ x, croppedTorusSample A L r (s : ℤ) z h x) = volume.real S ∧
      scalarSampleCorr A L r s z h = torusIndicatorCorrelation L (centralSphereProbability d) S := by
  let F := croppedTorusSample A L r (s : ℤ) z h
  let S : Set (DaviesCert.Torus d) := {x | F x=1}
  have hS : MeasurableSet S := by
    change MeasurableSet (F ⁻¹' ({1} : Set ℝ))
    exact (measurable_croppedTorusSample A L r (s : ℤ) z h) (measurableSet_singleton _)
  have hF : F = S.indicator (fun _ => (1 : ℝ)) := by
    funext x
    have h01 : F x = 0 ∨ F x = 1 := by
      unfold F croppedTorusSample unitTorusCropIndicator torusCropIndicator
      split_ifs <;> norm_num
    rcases h01 with hx|hx
    · have hn : x ∉ S := by simp [S,hx]
      rw [hx,Set.indicator_of_notMem hn]
    · have hm : x ∈ S := hx
      rw [hx,Set.indicator_of_mem hm]
  refine ⟨S,hS,?_,?_⟩
  · change (∫ x, F x) = _
    rw [hF,integral_indicator hS,setIntegral_const,smul_eq_mul,mul_one]
  · unfold scalarSampleCorr torusIndicatorCorrelation
    change (∫ v : EuclideanSpace ℝ (Fin d), ∫ x,
      F x*F (x+physicalTorusShift L v.ofLp) ∂volume ∂centralSphereProbability d) = _
    rw [hF]
    rfl

theorem scalar_indicator_transfer_shape {k : ℕ} (hk : 3 ≤ k) (h8 : 8 ∣ 2*(k+1))
    (hI : 0 < (centralArcIntegral k 0).re) (hCorrelation : ScalarSampleCorrelationEstimate)
    {c : ℕ} (hc₀ : 0 < c) (hc : (Erdos704.unitDistanceGraph (2*(k+1))).Colorable c)
    {L η : ℝ} (hL : 2 < L) (hη : 0 < η) :
    ∃ S : Set (DaviesCert.Torus (2*(k+1))), MeasurableSet S ∧
      (1-2/L)^(2*(k+1))/(c : ℝ)-η ≤ volume.real S ∧
      torusIndicatorCorrelation L (centralSphereProbability (2*(k+1))) S ≤ η := by
  let d := 2*(k+1)
  have hd : 0 < d := by dsimp [d]; omega
  have hL₀ : 0 < L := by linarith
  let crop := (1-2/L)^d
  let m := crop/(c : ℝ)
  let P := (2+|m-η|)/η
  have hP : 0 < P := by dsimp [P]; positivity
  let α := η/(12*P)
  have hα : 0 < α := by dsimp [α]; positivity
  obtain ⟨T,hT,N,hN,s,N₀,hscale,hcompare⟩ :=
    exists_scalar_shell_comparison hk h8 hI hα hα
  obtain ⟨M,hM,A,hA,hforbid⟩ := exists_cropped_integerShellColor hN hc₀ hc
    (ε := η/4) (by positivity)
  let : NeZero M := ⟨hM.ne'⟩
  let : Nonempty (Fin T) := ⟨⟨0,hT⟩⟩
  let r (t : Fin T) := Real.sqrt (N₀ t)
  let U := UnitAddTorus (Fin d)
  let : IsProbabilityMeasure (volume : Measure U) := by
    rw [show (volume : Measure U) = _ from DaviesSpectral.torus_volume]
    infer_instance
  let Z := Fin d → ZMod M
  let F (t : Fin T) (z : Z) (h x : U) := croppedTorusSample A L (r t) (s t : ℤ) z h x
  let D (t : Fin T) (z : Z) (h : U) := ∫ x, F t z h x
  let C (t : Fin T) (z : Z) (h : U) := scalarSampleCorr A L (r t) (s t) z h
  have hDi (t : Fin T) (z : Z) : Integrable (D t z) := by
    have him : Integrable (fun p : U × U => F t z p.2 p.1) (volume.prod volume) := by
      have hm := measurable_croppedTorusSample_joint A L (r t) (s t : ℤ) z
      apply Integrable.of_bound hm.aestronglyMeasurable 1
      exact ae_of_all _ fun p => by
        obtain ⟨h₀,h₁⟩ := croppedTorusSample_bounds A L (r t) (s t : ℤ) z p.2 p.1
        exact (Real.norm_of_nonneg h₀).symm ▸ h₁
    exact him.integral_prod_right
  have hCi (t : Fin T) (z : Z) : Integrable (C t z) :=
    (hCorrelation hd A L hL₀ (r t) (s t)).1 z
  have hD₁ (t : Fin T) (z : Z) (h : U) : D t z h ≤ 1 := by
    have hI := croppedTorusSample_integrable A L (r t) (s t : ℤ) z h volume
    have h := integral_mono hI (integrable_const (1:ℝ))
      (fun x => (croppedTorusSample_bounds A L (r t) (s t : ℤ) z _ x).2)
    simpa [D,F] using h
  have hC₀ (t : Fin T) (z : Z) (h : U) : 0 ≤ C t z h := by
    unfold C scalarSampleCorr
    exact integral_nonneg fun v => integral_nonneg fun x =>
      mul_nonneg (croppedTorusSample_bounds A L (r t) (s t : ℤ) z h x).1
        (croppedTorusSample_bounds A L (r t) (s t : ℤ) z h _).1
  have hcrop₀ : 0 ≤ 1-2/L := by
    exact sub_nonneg.mpr (div_le_one hL₀ |>.2 hL.le)
  have hcrop₁ : 1-2/L ≤ 1 := sub_le_self _ (div_nonneg (by norm_num) hL₀.le)
  have hcrop : 0 ≤ crop := pow_nonneg hcrop₀ _
  have hcrop' : crop ≤ 1 := pow_le_one₀ hcrop₀ hcrop₁
  have hZ : Fintype.card Z = M^d := by simp [Z]
  have hZR : (0 : ℝ) < (M : ℝ)^d := pow_pos (Nat.cast_pos.mpr hM) _
  have hT' : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hDen (t : Fin T) :
      ((∑ z : Z, ∫ h, D t z h) / (M : ℝ)^d) = crop*((A.card : ℝ)/(M : ℝ)^d) := by
    rw [← integral_finsetSum _ (fun z _ => hDi t z), ← integral_div]
    have he (h : U) : ((∑ z : Z, D t z h)/(M : ℝ)^d) =
        crop*((A.card : ℝ)/(M : ℝ)^d) := by
      have hh := croppedTorusSample_average_integral A L (r t) (s t : ℤ) h
        (volume : Measure U)
      rw [unitTorusCropIndicator_integral L hL₀,max_eq_left hcrop₀,Fintype.card_fin] at hh
      exact hh
    simp_rw [he]
    simp
  have hDm : m-η/4 ≤ finiteSampleMean volume D := by
    unfold finiteSampleMean
    rw [Fintype.card_fin,hZ,Nat.cast_pow,mul_comm (T : ℝ),← div_div,Finset.sum_div]
    simp_rw [hDen,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    have he : (T : ℝ)*(crop*((A.card : ℝ)/(M : ℝ)^d))/T =
        crop*((A.card : ℝ)/(M : ℝ)^d) := by field_simp
    rw [he]
    have hA' : 1/(c : ℝ)-η/4 ≤ (A.card : ℝ)/(M : ℝ)^d := hA
    have hpenalty : crop*(η/4) ≤ η/4 := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hcrop' (show 0 ≤ η/4 by positivity)
    calc
      m - η/4 ≤ crop/(c : ℝ) - crop*(η/4) := sub_le_sub_left hpenalty _
      _ = crop*(1/(c : ℝ)-η/4) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hA' hcrop
  have hForbidden (t : Fin T) (v : Fin d → ℤ) (hv : v ∈ fullShell d (N₀ t)) :
      ∀ x ∈ A, x+torusReduce M (fun i => (s t : ℤ)*v i) ∉ A := by
    refine fun x hx => hforbid x hx _ ?_
    simp only [mul_pow, ← Finset.mul_sum]
    rw [(mem_fullShell v).1 hv]
    exact_mod_cast (hscale t).2
  have hs := mean_spherical_samples_le hT A s N₀ hα.le hα.le hForbidden hcompare hd
  have hCm : finiteSampleMean volume C ≤ η/(4*P) := by
    unfold finiteSampleMean
    rw [Fintype.card_fin,hZ,Nat.cast_pow,mul_comm (T : ℝ),← div_div,Finset.sum_div]
    apply (div_le_div_of_nonneg_right (Finset.sum_le_sum
      (fun t _ => (hCorrelation hd A L hL₀ (r t) (s t)).2)) hT'.le).trans
    exact hs.trans_eq (by dsimp [α]; field_simp; ring)
  obtain ⟨t,z,h,hD,hC⟩ := select_finite_dense_low_correlation
    (μ := (volume : Measure U)) hDi hCi hD₁ hC₀ hη hDm hCm
  obtain ⟨S,hSm,hmass,hcorr⟩ := sample_indicator A L (r t) (s t) z h
  refine ⟨S,hSm,?_,?_⟩
  · exact hmass ▸ hD
  · exact hcorr ▸ hC

theorem scalar_indicator_transfer (hI : ∀ k : ℕ, 1 ≤ k → 0 < (centralArcIntegral k 0).re)
    (hCorrelation : ScalarSampleCorrelationEstimate) :
    ∀ d : ℕ, 8 ≤ d → 8 ∣ d → ∀ c : ℕ, 0 < c →
      (Erdos704.unitDistanceGraph d).Colorable c → ∀ L : ℝ, 2 < L →
      ∀ η : ℝ, 0 < η → ∃ S : Set (DaviesCert.Torus d), MeasurableSet S ∧
        (1-2/L)^d/(c : ℝ)-η ≤ volume.real S ∧
        torusIndicatorCorrelation L (centralSphereProbability d) S ≤ η := by
  intro d hd h8
  obtain ⟨l,hl⟩ := h8
  let k := 4*l-1
  have hpos : 1 ≤ l := by omega
  have hk : 3 ≤ k := by dsimp [k]; omega
  have he : d = 2*(k+1) := by dsimp [k]; omega
  rw [he]
  intro c hc₀ hc L hL η hη
  exact scalar_indicator_transfer_shape hk ⟨l,he ▸ hl⟩ (hI k (by omega))
    hCorrelation hc₀ hc hL hη

end DaviesH2

end

-- DaviesScalarComplete
section



open MeasureTheory

theorem result : OMA.R_Erdos704_erdos_704_variants_davies_lower_R2.H2 := by
  apply DaviesH2.discrete_bound_of_indicator_transfer
  apply DaviesH2.scalar_indicator_transfer DaviesH2.centralArcIntegral_zero_re_pos
  intro d M _ hd A L hL r s
  constructor
  · intro z
    change Integrable (DaviesH2.croppedSampleCorrelation A L r (s : ℤ) volume
      (DaviesH2.centralSphereProbability d) z) volume
    exact DaviesH2.croppedSampleCorrelation_integrable_on_sphere hd A L r (s : ℤ) z
  · exact DaviesH2.croppedSampleCorrelation_average_le_spectrum hd A hL r s

end

end Child1

theorem OMA.solution : type_of% @Erdos704.erdos_704.variants.davies_lower :=
  OMA.R_Erdos704_erdos_704_variants_davies_lower_R2.main Child0.result Child1.result
