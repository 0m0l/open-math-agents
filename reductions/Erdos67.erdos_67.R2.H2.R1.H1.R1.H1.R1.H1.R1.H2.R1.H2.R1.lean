import OMAReductions.R_Erdos67_erdos_67_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
import Mathlib

/-!
# Reduction of `Erdos67.erdos_67.R2.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2` (Matomäki–Radziwiłł Proposition 1 for `f = 1`)

Splits `T ≥ (log X)^(1/15)` into two regimes:
1. (`H1`) **Mean value theorem for Dirichlet polynomials** on `[X, 2X]`: handles `T > X / 2`,
   where `T / X + 1 ≤ 3 (T / X) ≤ 3 (T / (X / Q₁)) * ((log Q₁)^(1/3) / P₁^(1/12))`.
2. (`H2`) **Matomäki–Radziwiłł Proposition 1 for `f = 1` on `T ≤ X / 2`**.
-/

open Finset MeasureTheory Set

namespace OMA.R_Erdos67_erdos_67_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1

/-- Mean value theorem for Dirichlet polynomials supported on `[X, 2X]` with `1`-bounded coefficients. -/
def H1 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ X T : ℝ, 1 ≤ X → 1 ≤ T →
    ∀ a : ℕ → ℂ, (∀ n : ℕ, ‖a n‖ ≤ 1) →
      ∫ t in (-T)..T, ‖∑ n ∈ Finset.Icc ⌈X⌉₊ ⌊2 * X⌋₊, a n * (n : ℂ) ^ (-(1 + Complex.I * t))‖ ^ 2 ≤
        C * (T / X + 1)

/-- Matomäki–Radziwiłł Proposition 1 for `f = 1`, `η = 1/12`, in the main range `T ≤ X / 2`. -/
def H2 : Prop :=
  ∃ C P₀ X₁ : ℝ, 0 < C ∧ ∀ X P₁ Q₁ T : ℝ, X₁ ≤ X → P₀ ≤ P₁ → Real.log Q₁ ^ (480 : ℕ) ≤ P₁ →
    P₁ ≤ Q₁ → Q₁ ≤ Real.exp (Real.sqrt (Real.log X)) → Real.log X ^ (1 / 15 : ℝ) ≤ T → T ≤ X / 2 →
    let S : Set ℕ := {n | X ≤ n ∧ (n : ℝ) ≤ 2 * X ∧ ∀ j : ℕ, 1 ≤ j →
      (if j = 1 then Q₁ else Real.exp ((j : ℝ) ^ (4 * j + 2) * Real.log Q₁ ^ j)) ≤
        Real.exp (Real.sqrt (Real.log X)) →
      ∃ p : ℕ, p.Prime ∧ p ∣ n ∧
        (if j = 1 then P₁ else Real.exp ((j : ℝ) ^ (4 * j) * Real.log Q₁ ^ (j - 1) * Real.log P₁)) ≤ p ∧
        (p : ℝ) ≤ (if j = 1 then Q₁ else Real.exp ((j : ℝ) ^ (4 * j + 2) * Real.log Q₁ ^ j))}
    ∫ t in (Real.log X ^ (1 / 15 : ℝ))..T,
        ‖∑ n ∈ Finset.Icc ⌈X⌉₊ ⌊2 * X⌋₊, S.indicator (fun _ => (1 : ℂ)) n *
          (n : ℂ) ^ (-(1 + Complex.I * t))‖ ^ 2 ≤
      C * (T / (X / Q₁) + 1) * (Real.log Q₁ ^ (1 / 3 : ℝ) / P₁ ^ (1 / 12 : ℝ) + 1 / Real.log X ^ (1 / 50 : ℝ))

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

theorem main : H1 → H2 → OMA.R_Erdos67_erdos_67_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
  rintro ⟨C₁, hC₁, hMVT⟩ ⟨C₂, P₀₂, X₁₂, hC₂, hMR⟩
  refine ⟨max (3 * C₁) C₂, max P₀₂ (Real.exp 1), max X₁₂ (Real.exp 100), by positivity, ?_⟩
  intro X P₁ Q₁ T hX hP₀ hlogQ hPQ hQX hT S
  have hX12 : X₁₂ ≤ X := le_trans (le_max_left _ _) hX
  have hXe : Real.exp 100 ≤ X := le_trans (le_max_right _ _) hX
  have hXpos : 0 < X := lt_of_lt_of_le (Real.exp_pos _) hXe
  have hX1 : 1 ≤ X := le_trans (by linarith [Real.add_one_le_exp (100 : ℝ)]) hXe
  have hP₀2 : P₀₂ ≤ P₁ := le_trans (le_max_left _ _) hP₀
  have hPe : Real.exp 1 ≤ P₁ := le_trans (le_max_right _ _) hP₀
  have hP1 : 1 ≤ P₁ := le_trans (by linarith [Real.add_one_le_exp (1 : ℝ)]) hPe
  have hPpos : 0 < P₁ := by linarith
  have hQpos : 0 < Q₁ := lt_of_lt_of_le hPpos hPQ
  have hL : 100 ≤ Real.log X := (Real.le_log_iff_exp_le hXpos).2 hXe
  have hLpos : 0 < Real.log X := by linarith
  have hT₀ : 1 ≤ Real.log X ^ (1 / 15 : ℝ) := Real.one_le_rpow (by linarith) (by positivity)
  have hT1 : 1 ≤ T := le_trans hT₀ hT
  by_cases hTX : T ≤ X / 2
  · have h := hMR X P₁ Q₁ T hX12 hP₀2 hlogQ hPQ hQX hT hTX
    have hnn : 0 ≤ (T / (X / Q₁) + 1) * (Real.log Q₁ ^ (1 / 3 : ℝ) / P₁ ^ (1 / 12 : ℝ) + 1 / Real.log X ^ (1 / 50 : ℝ)) := by
      have hlogQ1 : 1 ≤ Real.log Q₁ := (Real.le_log_iff_exp_le hQpos).2 (le_trans hPe hPQ)
      positivity
    calc ∫ t in (Real.log X ^ (1 / 15 : ℝ))..T,
            ‖∑ n ∈ Finset.Icc ⌈X⌉₊ ⌊2 * X⌋₊, S.indicator (fun _ => (1 : ℂ)) n * (n : ℂ) ^ (-(1 + Complex.I * t))‖ ^ 2
        ≤ C₂ * (T / (X / Q₁) + 1) * (Real.log Q₁ ^ (1 / 3 : ℝ) / P₁ ^ (1 / 12 : ℝ) + 1 / Real.log X ^ (1 / 50 : ℝ)) := h
      _ ≤ max (3 * C₁) C₂ * (T / (X / Q₁) + 1) *
            (Real.log Q₁ ^ (1 / 3 : ℝ) / P₁ ^ (1 / 12 : ℝ) + 1 / Real.log X ^ (1 / 50 : ℝ)) := by
          rw [mul_assoc, mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) hnn
  · push_neg at hTX
    have hIpos : ∀ m ∈ Finset.Icc ⌈X⌉₊ ⌊2 * X⌋₊, 0 < m := fun m hm => by
      have : X ≤ (m : ℝ) := le_trans (Nat.le_ceil X) (by exact_mod_cast (Finset.mem_Icc.1 hm).1)
      exact_mod_cast (by linarith : (0 : ℝ) < m)
    have hcont := dirpoly_sq_cont (Finset.Icc ⌈X⌉₊ ⌊2 * X⌋₊) (S.indicator (fun _ => (1 : ℂ))) hIpos
    have hsub : ∫ t in (Real.log X ^ (1 / 15 : ℝ))..T,
          ‖∑ n ∈ Finset.Icc ⌈X⌉₊ ⌊2 * X⌋₊, S.indicator (fun _ => (1 : ℂ)) n * (n : ℂ) ^ (-(1 + Complex.I * t))‖ ^ 2 ≤
        ∫ t in (-T)..T,
          ‖∑ n ∈ Finset.Icc ⌈X⌉₊ ⌊2 * X⌋₊, S.indicator (fun _ => (1 : ℂ)) n * (n : ℂ) ^ (-(1 + Complex.I * t))‖ ^ 2 :=
      intervalIntegral.integral_mono_interval (by linarith) hT le_rfl
        (Filter.Eventually.of_forall fun _ => sq_nonneg _) (hcont.intervalIntegrable (-T) T)
    have hind : ∀ n : ℕ, ‖S.indicator (fun _ => (1 : ℂ)) n‖ ≤ 1 := fun n => by
      by_cases hn : n ∈ S <;> simp [hn]
    have hmvt := hMVT X T hX1 hT1 (S.indicator (fun _ => (1 : ℂ))) hind
    have h1TX : 1 ≤ 2 * (T / X) := by
      rw [mul_div_assoc', one_le_div hXpos]; linarith
    have hTX3 : T / X + 1 ≤ 3 * (T / X) := by linarith
    have hlogQ1 : 1 ≤ Real.log Q₁ := (Real.le_log_iff_exp_le hQpos).2 (le_trans hPe hPQ)
    have hlogQ_rpow : 1 ≤ Real.log Q₁ ^ (1 / 3 : ℝ) := Real.one_le_rpow hlogQ1 (by positivity)
    have hP_rpow : P₁ ^ (1 / 12 : ℝ) ≤ P₁ := by
      calc P₁ ^ (1 / 12 : ℝ) ≤ P₁ ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hP1 (by norm_num)
        _ = P₁ := Real.rpow_one P₁
    have hQ_inv : 1 / Q₁ ≤ Real.log Q₁ ^ (1 / 3 : ℝ) / P₁ ^ (1 / 12 : ℝ) := by
      calc 1 / Q₁ ≤ 1 / P₁ := div_le_div_of_nonneg_left zero_le_one hPpos hPQ
        _ ≤ 1 / P₁ ^ (1 / 12 : ℝ) := div_le_div_of_nonneg_left zero_le_one (Real.rpow_pos_of_pos hPpos _) hP_rpow
        _ ≤ Real.log Q₁ ^ (1 / 3 : ℝ) / P₁ ^ (1 / 12 : ℝ) :=
            div_le_div_of_nonneg_right hlogQ_rpow (Real.rpow_pos_of_pos hPpos _).le
    have hTX_eq : T / X = (T / (X / Q₁)) * (1 / Q₁) := by field_simp
    have hfac : T / X ≤ (T / (X / Q₁) + 1) * (Real.log Q₁ ^ (1 / 3 : ℝ) / P₁ ^ (1 / 12 : ℝ) + 1 / Real.log X ^ (1 / 50 : ℝ)) := by
      rw [hTX_eq]
      have h1 : T / (X / Q₁) ≤ T / (X / Q₁) + 1 := by linarith
      have h2 : 1 / Q₁ ≤ Real.log Q₁ ^ (1 / 3 : ℝ) / P₁ ^ (1 / 12 : ℝ) + 1 / Real.log X ^ (1 / 50 : ℝ) := by
        linarith [show (0 : ℝ) ≤ 1 / Real.log X ^ (1 / 50 : ℝ) by positivity]
      exact mul_le_mul h1 h2 (by positivity) (by positivity)
    have hnn : 0 ≤ (T / (X / Q₁) + 1) * (Real.log Q₁ ^ (1 / 3 : ℝ) / P₁ ^ (1 / 12 : ℝ) + 1 / Real.log X ^ (1 / 50 : ℝ)) := by
      positivity
    calc ∫ t in (Real.log X ^ (1 / 15 : ℝ))..T,
            ‖∑ n ∈ Finset.Icc ⌈X⌉₊ ⌊2 * X⌋₊, S.indicator (fun _ => (1 : ℂ)) n * (n : ℂ) ^ (-(1 + Complex.I * t))‖ ^ 2
        ≤ C₁ * (T / X + 1) := hsub.trans hmvt
      _ ≤ C₁ * (3 * (T / X)) := mul_le_mul_of_nonneg_left hTX3 hC₁.le
      _ = (3 * C₁) * (T / X) := by ring
      _ ≤ (3 * C₁) * ((T / (X / Q₁) + 1) * (Real.log Q₁ ^ (1 / 3 : ℝ) / P₁ ^ (1 / 12 : ℝ) + 1 / Real.log X ^ (1 / 50 : ℝ))) :=
          mul_le_mul_of_nonneg_left hfac (by positivity)
      _ ≤ max (3 * C₁) C₂ * ((T / (X / Q₁) + 1) * (Real.log Q₁ ^ (1 / 3 : ℝ) / P₁ ^ (1 / 12 : ℝ) + 1 / Real.log X ^ (1 / 50 : ℝ))) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) hnn
      _ = _ := by ring

end OMA.R_Erdos67_erdos_67_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
