import OMAReductions.R_Erdos67_erdos_67_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

/-!
# Reduction of `Erdos67.erdos_67.R2.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2` (MRT Proposition A.3)

Following Appendix A of Matomäki–Radziwiłł–Tao, *An averaged form of Chowla's conjecture*
(arXiv:1503.05121, v3, Proposition A.3), we split the mean-square bound for `F(1 + it)` into
three independent ingredients:
1. (`H1`) **Mean value theorem for Dirichlet polynomials**: handles the large-`T` range `T > X / 2`.
2. (`H2`) **Off-peak mean square (`T₁`)**: the Matomäki–Radziwiłł Proposition 1 bound on the set `T₁`
   away from the pretentiousness minimizer `t₁` (or all of `[-T, T]` when `M₀ ≥ (1/8) log log X`).
3. (`H3`) **Near-peak pointwise bound (`T₀`)**: when `M₀ < (1/8) log log X` and `|t - t₁| ≤ (log X)^(1/16)`,
   `|F(1 + it)| ≪ exp(-M₀ / 2) / (1 + |t - t₁|) + (log X)^(-1/16)`.
`main` proves existence of the minimizer `t₁ ∈ [-X, X]`, handles `T > X / 2` via `H1`, and
combines `H2` and the integral of the square of `H3` over `T₀` for `1 ≤ T ≤ X / 2`.
-/

open Finset MeasureTheory Set

namespace OMA.R_Erdos67_erdos_67_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1

/-- Mean value theorem for Dirichlet polynomials supported on `[X, 2X]` with `1`-bounded coefficients. -/
def H1 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ X T : ℝ, 1 ≤ X → 1 ≤ T →
    ∀ a : ℕ → ℂ, (∀ n : ℕ, ‖a n‖ ≤ 1) →
      ∫ t in (-T)..T, ‖∑ n ∈ Finset.Icc ⌈X⌉₊ ⌊2 * X⌋₊, a n * (n : ℂ) ^ (-(1 + Complex.I * t))‖ ^ 2 ≤
        C * (T / X + 1)

/-- Off-peak mean square (`T₁`) in MRT Proposition A.3 (`η = 1/12`, `1 ≤ T ≤ X / 2`). -/
def H2 : Prop :=
  ∃ C P₀ X₁ : ℝ, 0 < C ∧ ∀ X P₁ Q₁ T : ℝ, X₁ ≤ X → P₀ ≤ P₁ → Real.log Q₁ ^ (480 : ℕ) ≤ P₁ →
    P₁ ≤ Q₁ → Q₁ ≤ Real.exp (Real.sqrt (Real.log X)) → 1 ≤ T → T ≤ X / 2 →
    let S : Set ℕ := {n | X ≤ n ∧ (n : ℝ) ≤ 2 * X ∧ ∀ j : ℕ, 1 ≤ j →
      (if j = 1 then Q₁ else Real.exp ((j : ℝ) ^ (4 * j + 2) * Real.log Q₁ ^ j)) ≤
        Real.exp (Real.sqrt (Real.log X)) →
      ∃ p : ℕ, p.Prime ∧ p ∣ n ∧
        (if j = 1 then P₁ else Real.exp ((j : ℝ) ^ (4 * j) * Real.log Q₁ ^ (j - 1) * Real.log P₁)) ≤ p ∧
        (p : ℝ) ≤ (if j = 1 then Q₁ else Real.exp ((j : ℝ) ^ (4 * j + 2) * Real.log Q₁ ^ j))}
    ∀ f : ℕ → ℂ, f 1 = 1 → (∀ m n : ℕ, f (m * n) = f m * f n) → (∀ n : ℕ, ‖f n‖ ≤ 1) →
    ∀ t₁ : ℝ, |t₁| ≤ X →
    (∀ t : ℝ, |t| ≤ X →
      ∑ p ∈ (Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime,
        (1 - (f p * Complex.exp (-Complex.I * t₁ * Real.log (p : ℝ))).re) / (p : ℝ) ≤
      ∑ p ∈ (Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime,
        (1 - (f p * Complex.exp (-Complex.I * t * Real.log (p : ℝ))).re) / (p : ℝ)) →
    let M₀ : ℝ := ∑ p ∈ (Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime,
      (1 - (f p * Complex.exp (-Complex.I * t₁ * Real.log (p : ℝ))).re) / (p : ℝ)
    let T₁ : Set ℝ := if (1 / 8 : ℝ) * Real.log (Real.log X) ≤ M₀ then Set.Icc (-T) T
      else {t ∈ Set.Icc (-T) T | Real.log X ^ (1 / 16 : ℝ) < |t - t₁|}
    ∫ t in T₁, ‖∑ n ∈ Finset.Icc ⌈X⌉₊ ⌊2 * X⌋₊, S.indicator f n * (n : ℂ) ^ (-(1 + Complex.I * t))‖ ^ 2 ≤
      C * (T / (X / Q₁) + 1) * (Real.log Q₁ ^ (1 / 3 : ℝ) / P₁ ^ (1 / 12 : ℝ) +
        1 / Real.log X ^ (1 / 50 : ℝ))

/-- Near-peak pointwise bound (`T₀`) in MRT Proposition A.3 (`eq:T0claim`). -/
def H3 : Prop :=
  ∃ C P₀ X₁ : ℝ, 0 < C ∧ ∀ X P₁ Q₁ : ℝ, X₁ ≤ X → P₀ ≤ P₁ → Real.log Q₁ ^ (480 : ℕ) ≤ P₁ →
    P₁ ≤ Q₁ → Q₁ ≤ Real.exp (Real.sqrt (Real.log X)) →
    let S : Set ℕ := {n | X ≤ n ∧ (n : ℝ) ≤ 2 * X ∧ ∀ j : ℕ, 1 ≤ j →
      (if j = 1 then Q₁ else Real.exp ((j : ℝ) ^ (4 * j + 2) * Real.log Q₁ ^ j)) ≤
        Real.exp (Real.sqrt (Real.log X)) →
      ∃ p : ℕ, p.Prime ∧ p ∣ n ∧
        (if j = 1 then P₁ else Real.exp ((j : ℝ) ^ (4 * j) * Real.log Q₁ ^ (j - 1) * Real.log P₁)) ≤ p ∧
        (p : ℝ) ≤ (if j = 1 then Q₁ else Real.exp ((j : ℝ) ^ (4 * j + 2) * Real.log Q₁ ^ j))}
    ∀ f : ℕ → ℂ, f 1 = 1 → (∀ m n : ℕ, f (m * n) = f m * f n) → (∀ n : ℕ, ‖f n‖ ≤ 1) →
    ∀ t₁ : ℝ, |t₁| ≤ X →
    let M₀ : ℝ := ∑ p ∈ (Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime,
      (1 - (f p * Complex.exp (-Complex.I * t₁ * Real.log (p : ℝ))).re) / (p : ℝ)
    M₀ < (1 / 8 : ℝ) * Real.log (Real.log X) →
    (∀ t : ℝ, |t| ≤ X →
      M₀ ≤ ∑ p ∈ (Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime,
        (1 - (f p * Complex.exp (-Complex.I * t * Real.log (p : ℝ))).re) / (p : ℝ)) →
    ∀ t : ℝ, |t| ≤ X / 2 → |t - t₁| ≤ Real.log X ^ (1 / 16 : ℝ) →
      ‖∑ n ∈ Finset.Icc ⌈X⌉₊ ⌊2 * X⌋₊, S.indicator f n * (n : ℂ) ^ (-(1 + Complex.I * t))‖ ≤
        C * (Real.exp (-M₀ / 2) / (1 + |t - t₁|) + 1 / Real.log X ^ (1 / 16 : ℝ))

/-! ## Glue -/

lemma dirpoly_sq_cont (I : Finset ℕ) (c : ℕ → ℂ) (hI : ∀ m ∈ I, 0 < m) :
    Continuous (fun t : ℝ => ‖∑ m ∈ I, c m * (m : ℂ) ^ (-(1 + Complex.I * t))‖ ^ 2) := by
  apply Continuous.pow
  apply Continuous.norm
  apply continuous_finset_sum
  intro m hm
  apply Continuous.mul continuous_const
  have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast (hI m hm).ne'
  have : (fun t : ℝ => (m : ℂ) ^ (-(1 + Complex.I * t))) =
      fun t : ℝ => Complex.exp (Complex.log m * (-(1 + Complex.I * t))) := by
    funext t; rw [Complex.cpow_def_of_ne_zero hm0]
  rw [this]
  fun_prop

lemma dist_fun_cont (X : ℝ) (f : ℕ → ℂ) :
    Continuous (fun t : ℝ => ∑ p ∈ (Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime,
      (1 - (f p * Complex.exp (-Complex.I * t * Real.log (p : ℝ))).re) / (p : ℝ)) := by
  apply continuous_finset_sum
  intro p _
  apply Continuous.div_const
  apply Continuous.sub continuous_const
  apply Complex.continuous_re.comp
  apply Continuous.mul continuous_const
  fun_prop

lemma integral_inv_one_add_abs_sq (t₁ L : ℝ) (hL : 0 ≤ L) :
    ∫ t in Set.Icc (t₁ - L) (t₁ + L), 1 / (1 + |t - t₁|) ^ 2 ≤ 2 := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
  have hshift : ∫ t in (t₁ - L)..(t₁ + L), (1 : ℝ) / (1 + |t - t₁|) ^ 2 =
      ∫ u in (-L)..L, (1 : ℝ) / (1 + |u|) ^ 2 := by
    have h1 := intervalIntegral.integral_comp_sub_right
      (fun u : ℝ => (1 : ℝ) / (1 + |u|) ^ 2) t₁ (a := t₁ - L) (b := t₁ + L)
    simpa only [sub_sub_cancel_left, add_sub_cancel_left] using h1
  rw [hshift]
  have hcont : Continuous (fun u : ℝ => (1 : ℝ) / (1 + |u|) ^ 2) := by
    apply Continuous.div continuous_const
    · exact (continuous_const.add continuous_abs).pow 2
    · intro u; positivity
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (-L) 0) (hcont.intervalIntegrable 0 L)]
  have hneg : ∫ u in (-L)..(0 : ℝ), (1 : ℝ) / (1 + |u|) ^ 2 =
      ∫ u in (0 : ℝ)..L, (1 : ℝ) / (1 + |u|) ^ 2 := by
    have h1 := intervalIntegral.integral_comp_neg (f := fun u : ℝ => (1 : ℝ) / (1 + |u|) ^ 2)
      (a := -L) (b := 0)
    simpa only [abs_neg, neg_neg, neg_zero] using h1
  rw [hneg]
  have hpos_eq : ∫ u in (0 : ℝ)..L, (1 : ℝ) / (1 + |u|) ^ 2 =
      ∫ u in (0 : ℝ)..L, (1 : ℝ) / (1 + u) ^ 2 := by
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [Set.uIcc_of_le hL] at hu
    rw [abs_of_nonneg hu.1]
  rw [hpos_eq]
  have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) L,
      HasDerivAt (fun x : ℝ => -(1 : ℝ) / (1 + x)) ((1 : ℝ) / (1 + u) ^ 2) u := by
    intro u hu
    rw [Set.uIcc_of_le hL] at hu
    have hu1 : (1 : ℝ) + u ≠ 0 := by linarith [hu.1]
    have h1 : HasDerivAt (fun x : ℝ => (1 : ℝ) + x) 1 u := (hasDerivAt_id u).const_add 1
    have h2 : HasDerivAt (fun x : ℝ => ((1 : ℝ) + x)⁻¹) (-1 / (1 + u) ^ 2) u := h1.inv hu1
    have h3 : HasDerivAt (fun x : ℝ => -(((1 : ℝ) + x)⁻¹)) (-(-1 / (1 + u) ^ 2)) u := h2.neg
    have hfn : (fun x : ℝ => -(1 : ℝ) / (1 + x)) = fun x => -(((1 : ℝ) + x)⁻¹) := by
      funext x; ring
    have hval : -(-1 / (1 + u) ^ 2) = (1 : ℝ) / (1 + u) ^ 2 := by ring
    rwa [hfn, ← hval]
  have hcont2 : ContinuousOn (fun u : ℝ => (1 : ℝ) / (1 + u) ^ 2) (Set.uIcc 0 L) := by
    intro u hu
    rw [Set.uIcc_of_le hL] at hu
    have hu1 : (0 : ℝ) < 1 + u := by linarith [hu.1]
    exact ContinuousAt.continuousWithinAt (by
      apply ContinuousAt.div continuousAt_const
      · exact (continuousAt_const.add continuousAt_id).pow 2
      · positivity)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (hcont2.intervalIntegrable)
  rw [hftc]
  have h1L : 0 < 1 + L := by linarith
  have hle1 : (-(1 : ℝ) / (1 + L)) - (-(1 : ℝ) / (1 + 0)) ≤ 1 := by
    have : (0 : ℝ) < 1 / (1 + L) := by positivity
    linarith [show -(1 : ℝ) / (1 + L) - -(1 : ℝ) / (1 + 0) = 1 - 1 / (1 + L) by ring]
  linarith

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → H3 → OMA.R_Erdos67_erdos_67_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  rintro ⟨C₁, hC₁, hMVT⟩ ⟨C₂, P₀₂, X₁₂, hC₂, hT1⟩ ⟨C₃, P₀₃, X₁₃, hC₃, hT0⟩
  set C : ℝ := 3 * C₁ + C₂ + 4 * C₃ ^ 2 with hCdef
  refine ⟨C, max (max P₀₂ P₀₃) 3, max (max X₁₂ X₁₃) (Real.exp 16), by positivity,
    fun X P₁ Q₁ T hX hP₀ hlogQ hPQ hQX hT1_ge => ?_⟩
  intro S f hf1 hfm hfb M hM1 hMhyp
  have hX12 : X₁₂ ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hX
  have hX13 : X₁₃ ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hX
  have hXe16 : Real.exp 16 ≤ X := le_trans (le_max_right _ _) hX
  have hX0 : 0 < X := lt_of_lt_of_le (Real.exp_pos 16) hXe16
  have hX1 : 1 ≤ X := le_trans (by
    have := Real.add_one_le_exp (16 : ℝ); linarith) hXe16
  have hP02 : P₀₂ ≤ P₁ := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hP₀
  have hP03 : P₀₃ ≤ P₁ := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hP₀
  have hP3 : 3 ≤ P₁ := le_trans (le_max_right _ _) hP₀
  have hQ3 : 3 ≤ Q₁ := le_trans hP3 hPQ
  have hQ0 : 0 < Q₁ := by linarith
  have hlQ1 : 1 ≤ Real.log Q₁ := by
    have he3 : Real.exp 1 ≤ 3 := by have := Real.exp_one_lt_d9; linarith
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) (le_trans he3 hQ3)
  have hlX16 : 16 ≤ Real.log X := by
    rw [← Real.log_exp 16]
    exact Real.log_le_log (Real.exp_pos 16) hXe16
  have hlX1 : 1 ≤ Real.log X := by linarith
  have hfac_ge1 : 1 ≤ T / (X / Q₁) + 1 := by
    have : 0 ≤ T / (X / Q₁) := by positivity
    linarith
  have hterm1_nn : 0 ≤ Real.log Q₁ ^ (1 / 3 : ℝ) / P₁ ^ (1 / 12 : ℝ) := by positivity
  have hterm2_nn : 0 ≤ Real.exp (-M) * M := by positivity
  have hterm3_nn : 0 ≤ 1 / Real.log X ^ (1 / 50 : ℝ) := by positivity
  -- Case 1: T > X / 2 (handled by MVT H1)
  rcases lt_or_ge (X / 2) T with hTbig | hTle
  · have hbound := hMVT X T hX1 hT1_ge (S.indicator f) (fun n => by
      by_cases hn : n ∈ S <;> simp [Set.indicator, hn, hfb n])
    have hTX : T / X + 1 ≤ 3 * (T / X) := by
      have h12 : (1 : ℝ) / 2 ≤ T / X := by rw [div_le_div_iff₀ (by norm_num) hX0]; linarith
      linarith
    have hPQ_pow : (1 : ℝ) / Q₁ ≤ Real.log Q₁ ^ (1 / 3 : ℝ) / P₁ ^ (1 / 12 : ℝ) := by
      have h1 : P₁ ^ (1 / 12 : ℝ) ≤ Q₁ := by
        calc P₁ ^ (1 / 12 : ℝ) ≤ P₁ ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
          _ = P₁ := Real.rpow_one _
          _ ≤ Q₁ := hPQ
      have h2 : (1 : ℝ) ≤ Real.log Q₁ ^ (1 / 3 : ℝ) :=
        Real.one_le_rpow hlQ1 (by norm_num)
      calc (1 : ℝ) / Q₁ ≤ 1 / P₁ ^ (1 / 12 : ℝ) :=
            one_div_le_one_div_of_le (by positivity) h1
        _ ≤ Real.log Q₁ ^ (1 / 3 : ℝ) / P₁ ^ (1 / 12 : ℝ) := by
            gcongr
    have hTX_Q : T / X ≤ (T / (X / Q₁) + 1) * (Real.log Q₁ ^ (1 / 3 : ℝ) / P₁ ^ (1 / 12 : ℝ)) := by
      have heq : T / X = (T / (X / Q₁)) * (1 / Q₁) := by field_simp
      rw [heq]
      calc (T / (X / Q₁)) * (1 / Q₁)
          ≤ (T / (X / Q₁) + 1) * (1 / Q₁) := by gcongr; linarith
        _ ≤ (T / (X / Q₁) + 1) * (Real.log Q₁ ^ (1 / 3 : ℝ) / P₁ ^ (1 / 12 : ℝ)) := by gcongr
    calc ∫ t in (-T)..T, ‖∑ n ∈ Finset.Icc ⌈X⌉₊ ⌊2 * X⌋₊, S.indicator f n * (n : ℂ) ^ (-(1 + Complex.I * t))‖ ^ 2
        ≤ C₁ * (T / X + 1) := hbound
      _ ≤ 3 * C₁ * (T / X) := by nlinarith
      _ ≤ 3 * C₁ * ((T / (X / Q₁) + 1) * (Real.log Q₁ ^ (1 / 3 : ℝ) / P₁ ^ (1 / 12 : ℝ))) := by gcongr
      _ ≤ C * (T / (X / Q₁) + 1) * (Real.log Q₁ ^ (1 / 3 : ℝ) / P₁ ^ (1 / 12 : ℝ) +
            Real.exp (-M) * M + 1 / Real.log X ^ (1 / 50 : ℝ)) := by
          have hC1le : 3 * C₁ ≤ C := by rw [hCdef]; linarith [sq_nonneg C₃]
          calc 3 * C₁ * ((T / (X / Q₁) + 1) * (Real.log Q₁ ^ (1 / 3 : ℝ) / P₁ ^ (1 / 12 : ℝ)))
              = (3 * C₁ * (T / (X / Q₁) + 1)) * (Real.log Q₁ ^ (1 / 3 : ℝ) / P₁ ^ (1 / 12 : ℝ)) := by ring
            _ ≤ (C * (T / (X / Q₁) + 1)) * (Real.log Q₁ ^ (1 / 3 : ℝ) / P₁ ^ (1 / 12 : ℝ)) := by gcongr
            _ ≤ C * (T / (X / Q₁) + 1) * (Real.log Q₁ ^ (1 / 3 : ℝ) / P₁ ^ (1 / 12 : ℝ) +
                  Real.exp (-M) * M + 1 / Real.log X ^ (1 / 50 : ℝ)) := by
                gcongr; linarith
  -- Case 2: 1 ≤ T ≤ X / 2
  · set distF : ℝ → ℝ := fun t => ∑ p ∈ (Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime,
      (1 - (f p * Complex.exp (-Complex.I * t * Real.log (p : ℝ))).re) / (p : ℝ) with hdistF
    have hcomp : IsCompact (Set.Icc (-X) X) := isCompact_Icc
    have hne : (Set.Icc (-X) X).Nonempty := ⟨0, by constructor <;> linarith⟩
    obtain ⟨t₁, ht₁_mem, ht₁_min⟩ := hcomp.exists_isMinOn hne (dist_fun_cont X f).continuousOn
    have ht₁_abs : |t₁| ≤ X := abs_le.2 ht₁_mem
    have ht₁_le : ∀ t : ℝ, |t| ≤ X → distF t₁ ≤ distF t := fun t ht =>
      ht₁_min (abs_le.1 ht)
    set M₀ : ℝ := distF t₁ with hM₀def
    have hM_le_M₀ : M ≤ M₀ := hMhyp t₁ ht₁_abs
    set Fsq : ℝ → ℝ := fun t =>
      ‖∑ n ∈ Finset.Icc ⌈X⌉₊ ⌊2 * X⌋₊, S.indicator f n * (n : ℂ) ^ (-(1 + Complex.I * t))‖ ^ 2 with hFsq
    have hIpos : ∀ m ∈ Finset.Icc ⌈X⌉₊ ⌊2 * X⌋₊, 0 < m := fun m hm =>
      lt_of_lt_of_le (Nat.ceil_pos.2 hX0) (Finset.mem_Icc.1 hm).1
    have hFcont : Continuous Fsq := dirpoly_sq_cont _ _ hIpos
    have hFint_Icc : IntegrableOn Fsq (Set.Icc (-T) T) volume :=
      hFcont.continuousOn.integrableOn_Icc
    have hI_eq : ∫ t in (-T)..T, Fsq t = ∫ t in Set.Icc (-T) T, Fsq t := by
      rw [intervalIntegral.integral_of_le (by linarith), MeasureTheory.integral_Icc_eq_integral_Ioc]
    rw [hI_eq]
    have hT1_bound := hT1 X P₁ Q₁ T hX12 hP02 hlogQ hPQ hQX hT1_ge hTle f hf1 hfm hfb t₁ ht₁_abs ht₁_le
    dsimp only at hT1_bound
    by_cases hMbig : (1 / 8 : ℝ) * Real.log (Real.log X) ≤ M₀
    · rw [if_pos hMbig] at hT1_bound
      calc ∫ t in Set.Icc (-T) T, Fsq t
          ≤ C₂ * (T / (X / Q₁) + 1) * (Real.log Q₁ ^ (1 / 3 : ℝ) / P₁ ^ (1 / 12 : ℝ) +
              1 / Real.log X ^ (1 / 50 : ℝ)) := hT1_bound
        _ ≤ C * (T / (X / Q₁) + 1) * (Real.log Q₁ ^ (1 / 3 : ℝ) / P₁ ^ (1 / 12 : ℝ) +
              Real.exp (-M) * M + 1 / Real.log X ^ (1 / 50 : ℝ)) := by
            have hC2le : C₂ ≤ C := by rw [hCdef]; linarith [sq_nonneg C₃]
            have h1 : C₂ * (T / (X / Q₁) + 1) ≤ C * (T / (X / Q₁) + 1) := by gcongr
            calc C₂ * (T / (X / Q₁) + 1) * (Real.log Q₁ ^ (1 / 3 : ℝ) / P₁ ^ (1 / 12 : ℝ) +
                    1 / Real.log X ^ (1 / 50 : ℝ))
                ≤ C * (T / (X / Q₁) + 1) * (Real.log Q₁ ^ (1 / 3 : ℝ) / P₁ ^ (1 / 12 : ℝ) +
                    1 / Real.log X ^ (1 / 50 : ℝ)) := by gcongr
              _ ≤ C * (T / (X / Q₁) + 1) * (Real.log Q₁ ^ (1 / 3 : ℝ) / P₁ ^ (1 / 12 : ℝ) +
                    Real.exp (-M) * M + 1 / Real.log X ^ (1 / 50 : ℝ)) := by
                  gcongr; linarith
    · rw [if_neg hMbig] at hT1_bound
      push_neg at hMbig
      set L : ℝ := Real.log X ^ (1 / 16 : ℝ) with hLdef
      have hL0 : 0 < L := Real.rpow_pos_of_pos (by linarith) _
      set T₀ : Set ℝ := {t ∈ Set.Icc (-T) T | |t - t₁| ≤ L} with hT₀def
      set T₁ : Set ℝ := {t ∈ Set.Icc (-T) T | L < |t - t₁|} with hT₁def
      have hT₀_meas : MeasurableSet T₀ :=
        measurableSet_Icc.inter (measurableSet_le (continuous_abs.comp (continuous_id.sub continuous_const)).measurable measurable_const)
      have hT₁_meas : MeasurableSet T₁ :=
        measurableSet_Icc.inter (measurableSet_lt measurable_const (continuous_abs.comp (continuous_id.sub continuous_const)).measurable)
      have hdisj : Disjoint T₀ T₁ := Set.disjoint_left.2 fun t ht0 ht1 => not_lt.2 ht0.2 ht1.2
      have hunion : Set.Icc (-T) T = T₀ ∪ T₁ := by
        ext t; simp only [T₀, T₁, Set.mem_union, Set.mem_setOf_eq]
        constructor
        · intro ht
          rcases le_or_gt |t - t₁| L with h | h
          · exact Or.inl ⟨ht, h⟩
          · exact Or.inr ⟨ht, h⟩
        · rintro (⟨ht, _⟩ | ⟨ht, _⟩) <;> exact ht
      have hsplit : ∫ t in Set.Icc (-T) T, Fsq t =
          (∫ t in T₀, Fsq t) + ∫ t in T₁, Fsq t := by
        rw [hunion, MeasureTheory.setIntegral_union hdisj hT₁_meas
          (hFint_Icc.mono_set (fun t ht => ht.1)) (hFint_Icc.mono_set (fun t ht => ht.1))]
      rw [hsplit]
      -- Bound ∫_{T₀} Fsq t via H3
      have hT₀_pt : ∀ t ∈ T₀, Fsq t ≤
          2 * C₃ ^ 2 * (Real.exp (-M₀) / (1 + |t - t₁|) ^ 2 + 1 / L ^ 2) := by
        intro t ht
        have ht_abs : |t| ≤ X / 2 := by
          have := abs_le.2 ht.1; linarith
        have h3 := hT0 X P₁ Q₁ hX13 hP03 hlogQ hPQ hQX f hf1 hfm hfb t₁ ht₁_abs hMbig ht₁_le t ht_abs ht.2
        have hsq : Fsq t ≤ (C₃ * (Real.exp (-M₀ / 2) / (1 + |t - t₁|) + 1 / L)) ^ 2 := by
          exact pow_le_pow_left₀ (norm_nonneg _) h3 2
        have hab : ∀ a b : ℝ, (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := fun a b => by
          nlinarith [sq_nonneg (a - b)]
        have hexp : (Real.exp (-M₀ / 2)) ^ 2 = Real.exp (-M₀) := by
          rw [sq, ← Real.exp_add]; congr 1; ring
        calc Fsq t
            ≤ C₃ ^ 2 * (Real.exp (-M₀ / 2) / (1 + |t - t₁|) + 1 / L) ^ 2 := by
              simpa [mul_pow] using hsq
          _ ≤ C₃ ^ 2 * (2 * ((Real.exp (-M₀ / 2) / (1 + |t - t₁|)) ^ 2 + (1 / L) ^ 2)) := by
              gcongr; exact hab _ _
          _ = 2 * C₃ ^ 2 * (Real.exp (-M₀) / (1 + |t - t₁|) ^ 2 + 1 / L ^ 2) := by
              rw [div_pow, div_pow, hexp, one_pow]; ring
      have hsub : T₀ ⊆ Set.Icc (t₁ - L) (t₁ + L) := by
        intro t ht
        have := abs_le.1 ht.2
        exact ⟨by linarith, by linarith⟩
      set G : ℝ → ℝ := fun t => 2 * C₃ ^ 2 * (Real.exp (-M₀) / (1 + |t - t₁|) ^ 2 + 1 / L ^ 2) with hGdef
      have hGcont : Continuous G := by
        apply Continuous.mul continuous_const
        apply Continuous.add _ continuous_const
        apply Continuous.div continuous_const
        · exact (continuous_const.add (continuous_abs.comp (continuous_id.sub continuous_const))).pow 2
        · intro t; positivity
      have hGint : IntegrableOn G (Set.Icc (t₁ - L) (t₁ + L)) volume :=
        hGcont.continuousOn.integrableOn_Icc
      have hT₀_int : ∫ t in T₀, Fsq t ≤ ∫ t in Set.Icc (t₁ - L) (t₁ + L), G t := by
        calc ∫ t in T₀, Fsq t
            ≤ ∫ t in T₀, G t :=
              MeasureTheory.setIntegral_mono_on (hFint_Icc.mono_set (fun t ht => ht.1))
                (hGint.mono_set hsub) hT₀_meas hT₀_pt
          _ ≤ ∫ t in Set.Icc (t₁ - L) (t₁ + L), G t :=
              MeasureTheory.setIntegral_mono_set hGint
                (Filter.Eventually.of_forall fun t => by positivity)
                (Filter.Eventually.of_forall hsub)
      have hG_eval : ∫ t in Set.Icc (t₁ - L) (t₁ + L), G t ≤
          4 * C₃ ^ 2 * (Real.exp (-M₀) + 1 / L) := by
        have h1_int : IntegrableOn (fun t : ℝ => Real.exp (-M₀) / (1 + |t - t₁|) ^ 2)
            (Set.Icc (t₁ - L) (t₁ + L)) volume := by
          refine ContinuousOn.integrableOn_Icc (Continuous.continuousOn ?_)
          apply Continuous.div continuous_const
          · exact (continuous_const.add (continuous_abs.comp (continuous_id.sub continuous_const))).pow 2
          · intro t; positivity
        have h2_int : IntegrableOn (fun _ : ℝ => 1 / L ^ 2) (Set.Icc (t₁ - L) (t₁ + L)) volume :=
          continuous_const.continuousOn.integrableOn_Icc
        rw [show ∫ t in Set.Icc (t₁ - L) (t₁ + L), G t =
            2 * C₃ ^ 2 * ((∫ t in Set.Icc (t₁ - L) (t₁ + L), Real.exp (-M₀) * (1 / (1 + |t - t₁|) ^ 2)) +
              ∫ t in Set.Icc (t₁ - L) (t₁ + L), (1 / L ^ 2 : ℝ)) by
          rw [← MeasureTheory.integral_add (by
            have : (fun t : ℝ => Real.exp (-M₀) * (1 / (1 + |t - t₁|) ^ 2)) =
                fun t => Real.exp (-M₀) / (1 + |t - t₁|) ^ 2 := by funext t; ring
            rw [this]; exact h1_int) h2_int, ← MeasureTheory.integral_const_mul]
          refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun t _ => ?_
          simp only [hGdef]; ring]
        rw [MeasureTheory.integral_const_mul, MeasureTheory.setIntegral_const, smul_eq_mul]
        have hvol : (volume.real (Set.Icc (t₁ - L) (t₁ + L))) = 2 * L := by
          rw [Real.volume_real_Icc_of_le (by linarith)]; ring
        rw [hvol]
        have h2L : 2 * L * (1 / L ^ 2) = 2 * (1 / L) := by field_simp
        rw [h2L]
        have hinv := integral_inv_one_add_abs_sq t₁ L hL0.le
        have hmul : Real.exp (-M₀) * ∫ t in Set.Icc (t₁ - L) (t₁ + L), 1 / (1 + |t - t₁|) ^ 2 ≤
            Real.exp (-M₀) * 2 := by gcongr
        nlinarith [sq_nonneg C₃]
      have hexp_le : Real.exp (-M₀) ≤ Real.exp (-M) * M := by
        calc Real.exp (-M₀) ≤ Real.exp (-M) := Real.exp_le_exp.2 (by linarith)
          _ ≤ Real.exp (-M) * M := by
              have : 0 < Real.exp (-M) := Real.exp_pos _
              nlinarith
      have hL_le : 1 / L ≤ 1 / Real.log X ^ (1 / 50 : ℝ) := by
        refine one_div_le_one_div_of_le (by positivity) ?_
        exact Real.rpow_le_rpow_of_exponent_le hlX1 (by norm_num)
      have hT₀_final : ∫ t in T₀, Fsq t ≤
          4 * C₃ ^ 2 * (T / (X / Q₁) + 1) * (Real.exp (-M) * M + 1 / Real.log X ^ (1 / 50 : ℝ)) := by
        calc ∫ t in T₀, Fsq t
            ≤ 4 * C₃ ^ 2 * (Real.exp (-M₀) + 1 / L) := hT₀_int.trans hG_eval
          _ ≤ 4 * C₃ ^ 2 * (Real.exp (-M) * M + 1 / Real.log X ^ (1 / 50 : ℝ)) := by gcongr
          _ ≤ 4 * C₃ ^ 2 * (T / (X / Q₁) + 1) * (Real.exp (-M) * M + 1 / Real.log X ^ (1 / 50 : ℝ)) := by
              have hnn : 0 ≤ Real.exp (-M) * M + 1 / Real.log X ^ (1 / 50 : ℝ) := by positivity
              calc 4 * C₃ ^ 2 * (Real.exp (-M) * M + 1 / Real.log X ^ (1 / 50 : ℝ))
                  = 4 * C₃ ^ 2 * 1 * (Real.exp (-M) * M + 1 / Real.log X ^ (1 / 50 : ℝ)) := by ring
                _ ≤ 4 * C₃ ^ 2 * (T / (X / Q₁) + 1) * (Real.exp (-M) * M + 1 / Real.log X ^ (1 / 50 : ℝ)) := by
                    gcongr
      have hsum_le :
          4 * C₃ ^ 2 * (T / (X / Q₁) + 1) * (Real.exp (-M) * M + 1 / Real.log X ^ (1 / 50 : ℝ)) +
          C₂ * (T / (X / Q₁) + 1) * (Real.log Q₁ ^ (1 / 3 : ℝ) / P₁ ^ (1 / 12 : ℝ) +
            1 / Real.log X ^ (1 / 50 : ℝ)) ≤
          C * (T / (X / Q₁) + 1) * (Real.log Q₁ ^ (1 / 3 : ℝ) / P₁ ^ (1 / 12 : ℝ) +
            Real.exp (-M) * M + 1 / Real.log X ^ (1 / 50 : ℝ)) := by
        rw [hCdef]
        have hposF : 0 ≤ T / (X / Q₁) + 1 := by positivity
        nlinarith [mul_nonneg hposF hterm1_nn, mul_nonneg hposF hterm2_nn, mul_nonneg hposF hterm3_nn,
          sq_nonneg C₃]
      linarith

end OMA.R_Erdos67_erdos_67_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
