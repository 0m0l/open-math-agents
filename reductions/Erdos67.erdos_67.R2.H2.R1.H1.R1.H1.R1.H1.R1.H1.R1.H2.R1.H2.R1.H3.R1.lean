import OMAReductions.R_Erdos67_erdos_67_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
import Mathlib

/-!
# Reduction of `Erdos67.erdos_67.R2.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H3`
(Matomäki–Radziwiłł Section 8.3 + MRT Lemma A.5: mean square over `𝒰`)

With `δ = 201 / 10000`, `P = exp((log X)^(1 - δ))`, `Q = exp(log X / log(log X))`, `H = (log X)^δ`,
we reduce the mean square over `𝒰` to four modular ingredients:
1. (`H1`) **Ramaré decomposition on `[P, Q]`** (`lem:decomp` + fundamental sieve on `{n ∈ [X, 2X] : (n, ∏_{[P, Q]} p) = 1}`).
2. (`H2`) **Small-`Q_{v, H}` integral (`𝒰_S`)**: `∫_{𝒰_S} |Q_{v, H} R_{v, H}|^2 ≤ C / (log X)^199`.
3. (`H3`) **Large-`Q_{v, H}` prime mean square (`𝒰_L`)**: `∫_{𝒰_L} |Q_{v, H}|^2 ≤ C / (H * (log P)^2)`.
4. (`H4`) **MRT Lemma A.5 (`le:Halappl`)**: for `t ∈ T₁`, `‖R_{v, H}(1 + it)‖ ≤ C * log Q / ((log X)^(604 / 10000) * log P)`.
`main` splits each `v`-integral into `𝒰_S` and `𝒰_L` and verifies the exact exponent
`5 * 201/10000 - 1208/10000 = -203/10000 ≤ -1/50`.
-/

open Finset MeasureTheory Set
open scoped Classical

namespace OMA.R_Erdos67_erdos_67_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1

open OMA.R_Erdos67_erdos_67_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1

/-- MR `lem:decomp` on `[P_U, Q_U]` for any measurable `U ⊆ [-T, T]` and `[P_U, Q_U]`-invariant `Scond`. -/
def H1 : Prop :=
  ∃ C X₁ : ℝ, 0 < C ∧ ∀ X T : ℝ, X₁ ≤ X → 1 ≤ T → T ≤ X / 2 →
    let PU := Real.exp (Real.log X ^ (9799 / 10000 : ℝ))
    let QU := Real.exp (Real.log X / Real.log (Real.log X))
    let HU := Real.log X ^ (201 / 10000 : ℝ)
    let IU := Finset.Icc ⌊HU * Real.log PU⌋₊ ⌊HU * Real.log QU⌋₊
    let om := fun m => ((Finset.Icc ⌈PU⌉₊ ⌊QU⌋₊).filter (fun p => p.Prime ∧ p ∣ m)).card
    ∀ (Scond : Set ℕ), (∀ p m : ℕ, p.Prime → PU ≤ (p : ℝ) → (p : ℝ) ≤ QU → (p * m ∈ Scond ↔ m ∈ Scond)) →
    ∀ f : ℕ → ℂ, f 1 = 1 → (∀ m n, f (m * n) = f m * f n) → (∀ n, ‖f n‖ ≤ 1) →
    ∀ U : Set ℝ, MeasurableSet U → U ⊆ Set.Icc (-T) T →
    ∫ t in U, ‖∑ n ∈ Finset.Icc ⌈X⌉₊ ⌊2 * X⌋₊, Scond.indicator f n * (n : ℂ) ^ (-(1 + Complex.I * t))‖ ^ 2 ≤
      C * ((HU * Real.log X * ∑ v ∈ IU, ∫ t in U,
            ‖(∑ p ∈ (Finset.Icc ⌈max PU (Real.exp ((v : ℝ) / HU))⌉₊
                ⌊min QU (Real.exp (((v + 1 : ℕ) : ℝ) / HU))⌋₊).filter Nat.Prime,
              f p * (p : ℂ) ^ (-(1 + Complex.I * t))) *
             (∑ m ∈ Finset.Icc ⌈X * Real.exp (-(v : ℝ) / HU)⌉₊ ⌊2 * X * Real.exp (-(v : ℝ) / HU)⌋₊,
              (Scond.indicator f m / ((om m + 1 : ℕ) : ℂ)) * (m : ℂ) ^ (-(1 + Complex.I * t)))‖ ^ 2) +
          (T / X + 1) * (1 / Real.log X ^ (1 / 50 : ℝ)))

/-- Small-`Q_{v, H_U}` integral over `𝒰_S = {t ∈ 𝒰 : ‖Q_{v, H_U}(1+it)‖ < (log X)^(-100)}`. -/
def H2 : Prop :=
  ∃ C P₀ X₁ : ℝ, 0 < C ∧ ∀ X P₁ Q₁ T : ℝ, X₁ ≤ X → P₀ ≤ P₁ → Real.log Q₁ ^ (480 : ℕ) ≤ P₁ →
    P₁ ≤ Q₁ → Q₁ ≤ Real.exp (Real.sqrt (Real.log X)) → 1 ≤ T → T ≤ X / 2 →
    let Pj := fun j : ℕ => if j = 1 then P₁ else Real.exp ((j : ℝ) ^ (4 * j) * Real.log Q₁ ^ (j - 1) * Real.log P₁)
    let Qj := fun j : ℕ => if j = 1 then Q₁ else Real.exp ((j : ℝ) ^ (4 * j + 2) * Real.log Q₁ ^ j)
    let Jset := (Finset.Icc 1 ⌊Real.sqrt (Real.log X)⌋₊).filter (fun j => Qj j ≤ Real.exp (Real.sqrt (Real.log X)))
    let PU := Real.exp (Real.log X ^ (9799 / 10000 : ℝ))
    let QU := Real.exp (Real.log X / Real.log (Real.log X))
    let HU := Real.log X ^ (201 / 10000 : ℝ)
    ∀ f b : ℕ → ℂ, (∀ n, ‖f n‖ ≤ 1) → (∀ n, ‖b n‖ ≤ 1) →
    ∀ T₁ : Set ℝ, MeasurableSet T₁ → T₁ ⊆ Set.Icc (-T) T →
    let sm := fun (j : ℕ) (t : ℝ) =>
      let Hj := (j : ℝ) ^ 2 * P₁ ^ (1 / 12 : ℝ) / Real.log Q₁ ^ (1 / 3 : ℝ)
      ∀ v ∈ Finset.Icc ⌊Hj * Real.log (Pj j)⌋₊ ⌊Hj * Real.log (Qj j)⌋₊,
        ‖∑ p ∈ (Finset.Icc ⌈max (Pj j) (Real.exp ((v : ℝ) / Hj))⌉₊
            ⌊min (Qj j) (Real.exp (((v + 1 : ℕ) : ℝ) / Hj))⌋₊).filter Nat.Prime,
          f p * (p : ℂ) ^ (-(1 + Complex.I * t))‖ ≤
          Real.exp (-(1 / 4 - (1 / 12 : ℝ) * (1 + 1 / (2 * (j : ℝ)))) * (v : ℝ) / Hj)
    ∀ v ∈ Finset.Icc ⌊HU * Real.log PU⌋₊ ⌊HU * Real.log QU⌋₊,
    let Qp := fun t : ℝ => ∑ p ∈ (Finset.Icc ⌈max PU (Real.exp ((v : ℝ) / HU))⌉₊
        ⌊min QU (Real.exp (((v + 1 : ℕ) : ℝ) / HU))⌋₊).filter Nat.Prime, f p * (p : ℂ) ^ (-(1 + Complex.I * t))
    ∫ t in {t ∈ T₁ | (∀ j ∈ Jset, ¬ sm j t) ∧ ‖Qp t‖ < 1 / Real.log X ^ (100 : ℕ)},
        ‖Qp t * ∑ m ∈ Finset.Icc ⌈X * Real.exp (-(v : ℝ) / HU)⌉₊ ⌊2 * X * Real.exp (-(v : ℝ) / HU)⌋₊,
          b m * (m : ℂ) ^ (-(1 + Complex.I * t))‖ ^ 2 ≤ C / Real.log X ^ (199 : ℕ)

/-- Large-`Q_{v, H_U}` prime mean square over `𝒰_L = {t ∈ 𝒰 : ‖Q_{v, H_U}(1+it)‖ ≥ (log X)^(-100)}`. -/
def H3 : Prop :=
  ∃ C P₀ X₁ : ℝ, 0 < C ∧ ∀ X P₁ Q₁ T : ℝ, X₁ ≤ X → P₀ ≤ P₁ → Real.log Q₁ ^ (480 : ℕ) ≤ P₁ →
    P₁ ≤ Q₁ → Q₁ ≤ Real.exp (Real.sqrt (Real.log X)) → 1 ≤ T → T ≤ X / 2 →
    let Pj : ℕ → ℝ := fun j => if j = 1 then P₁ else Real.exp ((j : ℝ) ^ (4 * j) * Real.log Q₁ ^ (j - 1) * Real.log P₁)
    let Qj : ℕ → ℝ := fun j => if j = 1 then Q₁ else Real.exp ((j : ℝ) ^ (4 * j + 2) * Real.log Q₁ ^ j)
    let Jset : Finset ℕ := (Finset.Icc 1 ⌊Real.sqrt (Real.log X)⌋₊).filter
      (fun j => Qj j ≤ Real.exp (Real.sqrt (Real.log X)))
    let PU : ℝ := Real.exp (Real.log X ^ (9799 / 10000 : ℝ))
    let QU : ℝ := Real.exp (Real.log X / Real.log (Real.log X))
    let HU : ℝ := Real.log X ^ (201 / 10000 : ℝ)
    let IU : Finset ℕ := Finset.Icc ⌊HU * Real.log PU⌋₊ ⌊HU * Real.log QU⌋₊
    ∀ f : ℕ → ℂ, f 1 = 1 → (∀ m n : ℕ, f (m * n) = f m * f n) → (∀ n : ℕ, ‖f n‖ ≤ 1) →
    ∀ T₁ : Set ℝ, MeasurableSet T₁ → T₁ ⊆ Set.Icc (-T) T →
    let isSmall : ℕ → ℝ → Prop := fun j t =>
      let Hj : ℝ := (j : ℝ) ^ 2 * P₁ ^ (1 / 12 : ℝ) / Real.log Q₁ ^ (1 / 3 : ℝ)
      let αj : ℝ := 1 / 4 - (1 / 12 : ℝ) * (1 + 1 / (2 * (j : ℝ)))
      ∀ v ∈ Finset.Icc ⌊Hj * Real.log (Pj j)⌋₊ ⌊Hj * Real.log (Qj j)⌋₊,
        ‖∑ p ∈ ((Finset.Icc ⌈max (Pj j) (Real.exp ((v : ℝ) / Hj))⌉₊
            ⌊min (Qj j) (Real.exp (((v + 1 : ℕ) : ℝ) / Hj))⌋₊).filter Nat.Prime),
          f p * (p : ℂ) ^ (-(1 + Complex.I * t))‖ ≤ Real.exp (-αj * (v : ℝ) / Hj)
    let USet : Set ℝ := {t ∈ T₁ | ∀ j ∈ Jset, ¬ isSmall j t}
    let QUp : ℕ → ℝ → ℂ := fun v t =>
      ∑ p ∈ ((Finset.Icc ⌈max PU (Real.exp ((v : ℝ) / HU))⌉₊
          ⌊min QU (Real.exp (((v + 1 : ℕ) : ℝ) / HU))⌋₊).filter Nat.Prime),
        f p * (p : ℂ) ^ (-(1 + Complex.I * t))
    ∀ v ∈ IU,
    ∫ t in {t ∈ USet | 1 / Real.log X ^ (100 : ℕ) ≤ ‖QUp v t‖},
        ‖QUp v t‖ ^ 2 ≤ C / (HU * Real.log PU ^ 2)

/-- MRT Lemma A.5 (`le:Halappl`): pointwise Halász bound on `R_{v, H_U}(1 + it)` for `t ∈ T₁`. -/
def H4 : Prop :=
  ∃ C P₀ X₁ : ℝ, 0 < C ∧ ∀ X P₁ Q₁ T : ℝ, X₁ ≤ X → P₀ ≤ P₁ → Real.log Q₁ ^ (480 : ℕ) ≤ P₁ →
    P₁ ≤ Q₁ → Q₁ ≤ Real.exp (Real.sqrt (Real.log X)) → 1 ≤ T → T ≤ X / 2 →
    let Pj : ℕ → ℝ := fun j => if j = 1 then P₁ else Real.exp ((j : ℝ) ^ (4 * j) * Real.log Q₁ ^ (j - 1) * Real.log P₁)
    let Qj : ℕ → ℝ := fun j => if j = 1 then Q₁ else Real.exp ((j : ℝ) ^ (4 * j + 2) * Real.log Q₁ ^ j)
    let Scond : Set ℕ := {n | ∀ j : ℕ, 1 ≤ j → Qj j ≤ Real.exp (Real.sqrt (Real.log X)) →
      ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ Pj j ≤ (p : ℝ) ∧ (p : ℝ) ≤ Qj j}
    let PU : ℝ := Real.exp (Real.log X ^ (9799 / 10000 : ℝ))
    let QU : ℝ := Real.exp (Real.log X / Real.log (Real.log X))
    let HU : ℝ := Real.log X ^ (201 / 10000 : ℝ)
    let IU : Finset ℕ := Finset.Icc ⌊HU * Real.log PU⌋₊ ⌊HU * Real.log QU⌋₊
    let omegaU : ℕ → ℕ := fun m => ((Finset.Icc ⌈PU⌉₊ ⌊QU⌋₊).filter (fun p => p.Prime ∧ p ∣ m)).card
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
    let RUp : ℕ → ℝ → ℂ := fun v t =>
      ∑ m ∈ Finset.Icc ⌈X * Real.exp (-(v : ℝ) / HU)⌉₊ ⌊2 * X * Real.exp (-(v : ℝ) / HU)⌋₊,
        (Scond.indicator f m / ((omegaU m + 1 : ℕ) : ℂ)) * (m : ℂ) ^ (-(1 + Complex.I * t))
    ∀ v ∈ IU, ∀ t ∈ T₁,
      ‖RUp v t‖ ≤ C * (Real.log QU / (Real.log X ^ (604 / 10000 : ℝ) * Real.log PU))

lemma dirpoly_cont_gen (I : Finset ℕ) (c : ℕ → ℂ) (hI : ∀ m ∈ I, 0 < m) :
    Continuous (fun t : ℝ => ∑ m ∈ I, c m * (m : ℂ) ^ (-(1 + Complex.I * t))) := by
  apply continuous_finset_sum
  intro m hm; apply Continuous.mul continuous_const
  have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast (hI m hm).ne'
  have : (fun t : ℝ => (m : ℂ) ^ (-(1 + Complex.I * t))) =
      fun t : ℝ => Complex.exp (Complex.log m * (-(1 + Complex.I * t))) := by
    funext t; rw [Complex.cpow_def_of_ne_zero hm0]
  rw [this]; fun_prop

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos67_erdos_67_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H3 := by
  rintro ⟨C₁, X₁₁, hC₁, hDec⟩ ⟨C₂, P₀₂, X₁₂, hC₂, hSmall⟩ ⟨C₃, P₀₃, X₁₃, hC₃, hLarge⟩
    ⟨C₄, P₀₄, X₁₄, hC₄, hHal⟩
  set C : ℝ := C₁ * (2 * C₂ + 2 * C₃ * C₄ ^ 2 + 2) with hCdef
  refine ⟨C, max P₀₂ (max P₀₃ (max P₀₄ 3)),
    max (max X₁₁ X₁₂) (max X₁₃ (max X₁₄ (Real.exp (Real.exp 2)))), by positivity,
    fun X P₁ Q₁ T hX hP₀ hlogQ hPQ hQX hT1 hTle => ?_⟩
  intro Pj Qj Jset S f hf1 hfm hfb t₁ ht₁ dF ht₁_min T₁ isSmall
  have hX11 : X₁₁ ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hX
  have hX12 : X₁₂ ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hX
  have hX13 : X₁₃ ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hX
  have hX14 : X₁₄ ≤ X := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hX
  have hXee : Real.exp (Real.exp 2) ≤ X :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hX
  have hX0 : 0 < X := lt_of_lt_of_le (Real.exp_pos _) hXee
  have hlX_ge : Real.exp 2 ≤ Real.log X := by
    rw [← Real.log_exp (Real.exp 2)]; exact Real.log_le_log (Real.exp_pos _) hXee
  have hlX_gt1 : 1 ≤ Real.log X := le_trans (by have := Real.add_one_le_exp (2 : ℝ); linarith) hlX_ge
  have hlX0 : 0 < Real.log X := by linarith
  have hllX2 : 2 ≤ Real.log (Real.log X) := by
    rw [← Real.log_exp 2]; exact Real.log_le_log (Real.exp_pos 2) hlX_ge
  have hP02 : P₀₂ ≤ P₁ := le_trans (le_max_left _ _) hP₀
  have hP03 : P₀₃ ≤ P₁ := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hP₀)
  have hP04 : P₀₄ ≤ P₁ := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hP₀))
  have hP3 : 3 ≤ P₁ := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hP₀))
  have hQ3 : 3 ≤ Q₁ := le_trans hP3 hPQ
  have hT₁_meas : MeasurableSet T₁ := by
    dsimp only [T₁]; split_ifs
    · exact measurableSet_Icc
    · exact measurableSet_Icc.inter
        (measurableSet_lt measurable_const (continuous_abs.comp (continuous_id.sub continuous_const)).measurable)
  have hT₁_sub : T₁ ⊆ Set.Icc (-T) T := by
    dsimp only [T₁]; split_ifs
    · exact Set.Subset.rfl
    · exact fun t ht => ht.1
  let USet : Set ℝ := {t ∈ T₁ | ∀ j ∈ Jset, ¬ isSmall j t}
  have hisSmall_meas : ∀ j : ℕ, MeasurableSet {t : ℝ | isSmall j t} := by
    intro j
    let Hj : ℝ := (j : ℝ) ^ 2 * P₁ ^ (1 / 12 : ℝ) / Real.log Q₁ ^ (1 / 3 : ℝ)
    let αj : ℝ := 1 / 4 - (1 / 12 : ℝ) * (1 + 1 / (2 * (j : ℝ)))
    have heq : {t : ℝ | isSmall j t} =
        ⋂ v ∈ Finset.Icc ⌊Hj * Real.log (Pj j)⌋₊ ⌊Hj * Real.log (Qj j)⌋₊,
          {t : ℝ | ‖∑ p ∈ ((Finset.Icc ⌈max (Pj j) (Real.exp ((v : ℝ) / Hj))⌉₊
            ⌊min (Qj j) (Real.exp (((v + 1 : ℕ) : ℝ) / Hj))⌋₊).filter Nat.Prime),
            f p * (p : ℂ) ^ (-(1 + Complex.I * t))‖ ≤ Real.exp (-αj * (v : ℝ) / Hj)} := by
      ext t; simp [isSmall, Hj, αj]
    rw [heq]
    exact Finset.measurableSet_biInter _ fun v _ =>
      measurableSet_le (prime_dirpoly_cont f _ _).measurable measurable_const
  have hU_meas : MeasurableSet USet := by
    have heq : USet = T₁ ∩ ⋂ j ∈ Jset, ({t | isSmall j t})ᶜ := by ext t; simp [USet]
    rw [heq]
    exact hT₁_meas.inter (Finset.measurableSet_biInter _ fun j _ => (hisSmall_meas j).compl)
  have hU_sub : USet ⊆ Set.Icc (-T) T := fun t ht => hT₁_sub ht.1
  let Scond : Set ℕ := {n | ∀ j : ℕ, 1 ≤ j → Qj j ≤ Real.exp (Real.sqrt (Real.log X)) →
    ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ Pj j ≤ (p : ℝ) ∧ (p : ℝ) ≤ Qj j}
  let PU : ℝ := Real.exp (Real.log X ^ (9799 / 10000 : ℝ))
  let QU : ℝ := Real.exp (Real.log X / Real.log (Real.log X))
  let HU : ℝ := Real.log X ^ (201 / 10000 : ℝ)
  let IU : Finset ℕ := Finset.Icc ⌊HU * Real.log PU⌋₊ ⌊HU * Real.log QU⌋₊
  let omegaU : ℕ → ℕ := fun m => ((Finset.Icc ⌈PU⌉₊ ⌊QU⌋₊).filter (fun p => p.Prime ∧ p ∣ m)).card
  let QUp : ℕ → ℝ → ℂ := fun v t =>
    ∑ p ∈ ((Finset.Icc ⌈max PU (Real.exp ((v : ℝ) / HU))⌉₊
        ⌊min QU (Real.exp (((v + 1 : ℕ) : ℝ) / HU))⌋₊).filter Nat.Prime),
      f p * (p : ℂ) ^ (-(1 + Complex.I * t))
  let RUp : ℕ → ℝ → ℂ := fun v t =>
    ∑ m ∈ Finset.Icc ⌈X * Real.exp (-(v : ℝ) / HU)⌉₊ ⌊2 * X * Real.exp (-(v : ℝ) / HU)⌋₊,
      (Scond.indicator f m / ((omegaU m + 1 : ℕ) : ℂ)) * (m : ℂ) ^ (-(1 + Complex.I * t))
  have hScond_inv : ∀ p m : ℕ, p.Prime → PU ≤ (p : ℝ) → (p : ℝ) ≤ QU → (p * m ∈ Scond ↔ m ∈ Scond) := by
    intro p m hp hp1 _
    have hsqrt_lt : Real.exp (Real.sqrt (Real.log X)) < PU := by
      apply Real.exp_lt_exp.2
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_lt_rpow_of_exponent_lt (by linarith [Real.add_one_le_exp (2 : ℝ)]) (by norm_num)
    simp only [Scond, Set.mem_setOf_eq]
    constructor
    · intro h j hj1 hQ
      obtain ⟨q, hq, hqpm, hq1, hq2⟩ := h j hj1 hQ
      have hqne : q ≠ p := by intro heq; subst heq; linarith
      rcases hq.dvd_mul.1 hqpm with hqp | hqm
      · exact absurd ((Nat.prime_dvd_prime_iff_eq hq hp).1 hqp) hqne
      · exact ⟨q, hq, hqm, hq1, hq2⟩
    · intro h j hj1 hQ
      obtain ⟨q, hq, hqm, hq1, hq2⟩ := h j hj1 hQ
      exact ⟨q, hq, dvd_mul_of_dvd_right hqm p, hq1, hq2⟩
  have h1 := hDec X T hX11 hT1 hTle Scond hScond_inv f hf1 hfm hfb USet hU_meas hU_sub
  have hS_eq_Scond : ∀ t : ℝ,
      ∑ n ∈ Finset.Icc ⌈X⌉₊ ⌊2 * X⌋₊, S.indicator f n * (n : ℂ) ^ (-(1 + Complex.I * t)) =
      ∑ n ∈ Finset.Icc ⌈X⌉₊ ⌊2 * X⌋₊, Scond.indicator f n * (n : ℂ) ^ (-(1 + Complex.I * t)) := by
    intro t; refine Finset.sum_congr rfl fun n hn => ?_
    rw [Finset.mem_Icc] at hn
    have hmem : n ∈ S ↔ n ∈ Scond := by
      simp only [S, Scond, Set.mem_setOf_eq]
      exact ⟨fun h => h.2.2, fun h => ⟨Nat.ceil_le.1 hn.1, (Nat.le_floor_iff (by linarith)).1 hn.2, h⟩⟩
    by_cases h : n ∈ Scond
    · rw [Set.indicator_of_mem (hmem.2 h), Set.indicator_of_mem h]
    · rw [Set.indicator_of_notMem (fun hs => h (hmem.1 hs)), Set.indicator_of_notMem h]
  simp_rw [← hS_eq_Scond] at h1
  have hv_bd : ∀ v ∈ IU,
      ∫ t in USet, ‖QUp v t * RUp v t‖ ^ 2 ≤
        C₂ / Real.log X ^ (199 : ℕ) +
          C₃ * C₄ ^ 2 * (Real.log QU ^ 2 / (HU * Real.log X ^ (1208 / 10000 : ℝ) * Real.log PU ^ 4)) := by
    intro v hv
    set US := {t ∈ USet | ‖QUp v t‖ < 1 / Real.log X ^ (100 : ℕ)}
    set UL := {t ∈ USet | 1 / Real.log X ^ (100 : ℕ) ≤ ‖QUp v t‖}
    have hQcont : Continuous (QUp v) :=
      dirpoly_cont_gen _ _ fun p hp => (Finset.mem_filter.1 hp).2.pos
    have hRcont : Continuous (RUp v) :=
      dirpoly_cont_gen _ _ fun m hm => lt_of_lt_of_le (Nat.ceil_pos.2 (by positivity)) (Finset.mem_Icc.1 hm).1
    have hUL_meas : MeasurableSet UL :=
      hU_meas.inter (measurableSet_le measurable_const hQcont.norm.measurable)
    have hdisj : Disjoint US UL := Set.disjoint_left.2 fun t hS hL => not_le.2 hS.2 hL.2
    have hunion : USet = US ∪ UL := by
      ext t; simp only [US, UL, Set.mem_union, Set.mem_setOf_eq]
      constructor
      · intro ht; rcases lt_or_ge ‖QUp v t‖ (1 / Real.log X ^ (100 : ℕ)) with h | h
        exact Or.inl ⟨ht, h⟩; exact Or.inr ⟨ht, h⟩
      · rintro (⟨ht, _⟩ | ⟨ht, _⟩) <;> exact ht
    have hintU : IntegrableOn (fun t => ‖QUp v t * RUp v t‖ ^ 2) USet volume :=
      ((hQcont.mul hRcont).norm.pow 2).continuousOn.integrableOn_Icc.mono_set hU_sub
    have hsplit : ∫ t in USet, ‖QUp v t * RUp v t‖ ^ 2 =
        (∫ t in US, ‖QUp v t * RUp v t‖ ^ 2) + ∫ t in UL, ‖QUp v t * RUp v t‖ ^ 2 := by
      conv_lhs => rw [hunion]
      exact MeasureTheory.setIntegral_union hdisj hUL_meas
        (hintU.mono_set fun t ht => ht.1) (hintU.mono_set fun t ht => ht.1)
    rw [hsplit]
    have hs : ∫ t in US, ‖QUp v t * RUp v t‖ ^ 2 ≤ C₂ / Real.log X ^ (199 : ℕ) := by
      have hb1 : ∀ m, ‖Scond.indicator f m / ((omegaU m + 1 : ℕ) : ℂ)‖ ≤ 1 := fun m => by
        rw [norm_div, Complex.norm_natCast]
        have h1 : ‖Scond.indicator f m‖ ≤ 1 := by
          by_cases h : m ∈ Scond
          · rw [Set.indicator_of_mem h]; exact hfb m
          · rw [Set.indicator_of_notMem h, norm_zero]; norm_num
        have h2 : (1 : ℝ) ≤ ((omegaU m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos _
        exact div_le_one_of_le₀ (le_trans h1 h2) (Nat.cast_nonneg _)
      have h2' := hSmall X P₁ Q₁ T hX12 hP02 hlogQ hPQ hQX hT1 hTle f
        (fun m => Scond.indicator f m / ((omegaU m + 1 : ℕ) : ℂ)) hfb hb1 T₁ hT₁_meas hT₁_sub v hv
      have hset : US = {t ∈ T₁ | (∀ j ∈ Jset, ¬ isSmall j t) ∧ ‖QUp v t‖ < 1 / Real.log X ^ (100 : ℕ)} := by
        ext t; simp only [US, USet, Set.mem_setOf_eq, and_assoc]
      rw [hset]; exact h2'
    have hl := hLarge X P₁ Q₁ T hX13 hP03 hlogQ hPQ hQX hT1 hTle f hf1 hfm hfb T₁ hT₁_meas hT₁_sub v hv
    set B := C₄ * (Real.log QU / (Real.log X ^ (604 / 10000 : ℝ) * Real.log PU)) with hBdef
    have hQint : IntegrableOn (fun t => ‖QUp v t‖ ^ 2) UL volume :=
      (hQcont.norm.pow 2).continuousOn.integrableOn_Icc.mono_set (fun t ht => hU_sub ht.1)
    have hUL_bd : ∫ t in UL, ‖QUp v t * RUp v t‖ ^ 2 ≤ B ^ 2 * ∫ t in UL, ‖QUp v t‖ ^ 2 := by
      rw [← MeasureTheory.integral_const_mul]
      refine MeasureTheory.setIntegral_mono_on (hintU.mono_set fun t ht => ht.1)
        (hQint.const_mul (B ^ 2)) hUL_meas fun t ht => ?_
      rw [norm_mul, mul_pow, mul_comm (B ^ 2)]
      have hhal := hHal X P₁ Q₁ T hX14 hP04 hlogQ hPQ hQX hT1 hTle f hf1 hfm hfb t₁ ht₁ ht₁_min v hv t ht.1.1
      have hsq : ‖RUp v t‖ ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hhal 2
      gcongr
    have hB2 : B ^ 2 * (C₃ / (HU * Real.log PU ^ 2)) =
        C₃ * C₄ ^ 2 * (Real.log QU ^ 2 / (HU * Real.log X ^ (1208 / 10000 : ℝ) * Real.log PU ^ 4)) := by
      have hp : (Real.log X ^ (604 / 10000 : ℝ)) ^ 2 = Real.log X ^ (1208 / 10000 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hlX0.le]; norm_num
      rw [hBdef, mul_pow, div_pow, mul_pow, hp]; ring
    have hUL_fin : ∫ t in UL, ‖QUp v t * RUp v t‖ ^ 2 ≤
        C₃ * C₄ ^ 2 * (Real.log QU ^ 2 / (HU * Real.log X ^ (1208 / 10000 : ℝ) * Real.log PU ^ 4)) := by
      rw [← hB2]; exact hUL_bd.trans (mul_le_mul_of_nonneg_left hl (sq_nonneg B))
    linarith
  have hlPU : Real.log PU = Real.log X ^ (9799 / 10000 : ℝ) := Real.log_exp _
  have hlQU : Real.log QU = Real.log X / Real.log (Real.log X) := Real.log_exp _
  have hlQU_le : Real.log QU ≤ Real.log X := by rw [hlQU]; exact div_le_self hlX0.le (by linarith)
  have hHU_ge1 : 1 ≤ HU := Real.one_le_rpow hlX_gt1 (by norm_num)
  have hIU_card : (IU.card : ℝ) ≤ 2 * HU * Real.log QU := by
    simp only [IU, Nat.card_Icc]
    have h1 : (⌊HU * Real.log QU⌋₊ + 1 - ⌊HU * Real.log PU⌋₊ : ℕ) ≤ ⌊HU * Real.log QU⌋₊ + 1 := Nat.sub_le _ _
    have hlQU_ge1 : 1 ≤ Real.log QU := by
      rw [hlQU, one_le_div (by linarith)]; linarith [Real.log_le_sub_one_of_pos hlX0]
    have h2 : ((⌊HU * Real.log QU⌋₊ + 1 : ℕ) : ℝ) ≤ HU * Real.log QU + 1 := by
      push_cast; linarith [Nat.floor_le (by positivity : (0 : ℝ) ≤ HU * Real.log QU)]
    have h3 : (1 : ℝ) ≤ HU * Real.log QU := by nlinarith
    calc ((⌊HU * Real.log QU⌋₊ + 1 - ⌊HU * Real.log PU⌋₊ : ℕ) : ℝ)
        ≤ ((⌊HU * Real.log QU⌋₊ + 1 : ℕ) : ℝ) := by exact_mod_cast h1
      _ ≤ HU * Real.log QU + 1 := h2
      _ ≤ 2 * HU * Real.log QU := by linarith
  have hterm1 : HU * Real.log X * (2 * HU * Real.log QU) * (C₂ / Real.log X ^ (199 : ℕ)) ≤
      2 * C₂ * (1 / Real.log X ^ (1 / 50 : ℝ)) := by
    have hHU2 : HU ^ 2 ≤ Real.log X := by
      show (Real.log X ^ (201 / 10000 : ℝ)) ^ 2 ≤ Real.log X
      rw [← Real.rpow_natCast, ← Real.rpow_mul hlX0.le]
      calc Real.log X ^ ((201 / 10000 : ℝ) * (2 : ℕ))
          ≤ Real.log X ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hlX_gt1 (by norm_num)
        _ = Real.log X := Real.rpow_one _
    have hL3 : Real.log X ^ (3 : ℕ) / Real.log X ^ (199 : ℕ) ≤ 1 / Real.log X ^ (1 / 50 : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul,
        ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_add hlX0]
      exact Real.rpow_le_rpow_of_exponent_le hlX_gt1 (by norm_num)
    have hlQU_nn : 0 ≤ Real.log QU := by rw [hlQU]; positivity
    calc HU * Real.log X * (2 * HU * Real.log QU) * (C₂ / Real.log X ^ (199 : ℕ))
        = 2 * C₂ * (HU ^ 2 * Real.log X * Real.log QU / Real.log X ^ (199 : ℕ)) := by ring
      _ ≤ 2 * C₂ * (Real.log X * Real.log X * Real.log X / Real.log X ^ (199 : ℕ)) := by gcongr
      _ = 2 * C₂ * (Real.log X ^ (3 : ℕ) / Real.log X ^ (199 : ℕ)) := by ring
      _ ≤ 2 * C₂ * (1 / Real.log X ^ (1 / 50 : ℝ)) := by gcongr
  have hterm2 : HU * Real.log X * (2 * HU * Real.log QU) *
      (C₃ * C₄ ^ 2 * (Real.log QU ^ 2 / (HU * Real.log X ^ (1208 / 10000 : ℝ) * Real.log PU ^ 4))) ≤
      2 * C₃ * C₄ ^ 2 * (1 / Real.log X ^ (1 / 50 : ℝ)) := by
    have hHU0 : 0 < HU := by positivity
    have hsimp : HU * Real.log X * (2 * HU * Real.log QU) *
        (C₃ * C₄ ^ 2 * (Real.log QU ^ 2 / (HU * Real.log X ^ (1208 / 10000 : ℝ) * Real.log PU ^ 4))) =
        2 * C₃ * C₄ ^ 2 * (HU * Real.log X * Real.log QU ^ 3 /
          (Real.log X ^ (1208 / 10000 : ℝ) * Real.log PU ^ 4)) := by field_simp
    rw [hsimp]
    have hpow : HU * Real.log X * Real.log X ^ 3 /
        (Real.log X ^ (1208 / 10000 : ℝ) * Real.log PU ^ 4) ≤ 1 / Real.log X ^ (1 / 50 : ℝ) := by
      rw [hlPU]
      show Real.log X ^ (201 / 10000 : ℝ) * Real.log X * Real.log X ^ 3 /
          (Real.log X ^ (1208 / 10000 : ℝ) * (Real.log X ^ (9799 / 10000 : ℝ)) ^ 4) ≤
          1 / Real.log X ^ (1 / 50 : ℝ)
      rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
      have hL : Real.log X ^ (201 / 10000 : ℝ) * Real.log X * Real.log X ^ 3 * Real.log X ^ (1 / 50 : ℝ) =
          Real.log X ^ (40401 / 10000 : ℝ) := by
        have h1 : Real.log X * Real.log X ^ 3 = Real.log X ^ (4 : ℝ) := by
          rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
        calc Real.log X ^ (201 / 10000 : ℝ) * Real.log X * Real.log X ^ 3 * Real.log X ^ (1 / 50 : ℝ)
            = Real.log X ^ (201 / 10000 : ℝ) * (Real.log X * Real.log X ^ 3) * Real.log X ^ (1 / 50 : ℝ) := by ring
          _ = Real.log X ^ (201 / 10000 : ℝ) * Real.log X ^ (4 : ℝ) * Real.log X ^ (1 / 50 : ℝ) := by rw [h1]
          _ = Real.log X ^ (40401 / 10000 : ℝ) := by rw [← Real.rpow_add hlX0, ← Real.rpow_add hlX0]; congr 1; norm_num
      have hR : Real.log X ^ (1208 / 10000 : ℝ) * (Real.log X ^ (9799 / 10000 : ℝ)) ^ 4 =
          Real.log X ^ (40404 / 10000 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hlX0.le, ← Real.rpow_add hlX0]; congr 1; norm_num
      rw [hL, hR]
      exact Real.rpow_le_rpow_of_exponent_le hlX_gt1 (by norm_num)
    have hQU3 : Real.log QU ^ 3 ≤ Real.log X ^ 3 :=
      pow_le_pow_left₀ (by rw [hlQU]; positivity) hlQU_le 3
    calc 2 * C₃ * C₄ ^ 2 * (HU * Real.log X * Real.log QU ^ 3 /
          (Real.log X ^ (1208 / 10000 : ℝ) * Real.log PU ^ 4))
        ≤ 2 * C₃ * C₄ ^ 2 * (HU * Real.log X * Real.log X ^ 3 /
          (Real.log X ^ (1208 / 10000 : ℝ) * Real.log PU ^ 4)) := by gcongr
      _ ≤ 2 * C₃ * C₄ ^ 2 * (1 / Real.log X ^ (1 / 50 : ℝ)) := by gcongr
  have hsum_bd : HU * Real.log X * ∑ v ∈ IU, ∫ t in USet, ‖QUp v t * RUp v t‖ ^ 2 ≤
      (2 * C₂ + 2 * C₃ * C₄ ^ 2) * (1 / Real.log X ^ (1 / 50 : ℝ)) := by
    calc HU * Real.log X * ∑ v ∈ IU, ∫ t in USet, ‖QUp v t * RUp v t‖ ^ 2
        ≤ HU * Real.log X * ∑ _v ∈ IU,
            (C₂ / Real.log X ^ (199 : ℕ) +
              C₃ * C₄ ^ 2 * (Real.log QU ^ 2 / (HU * Real.log X ^ (1208 / 10000 : ℝ) * Real.log PU ^ 4))) := by
          exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum hv_bd) (by positivity)
      _ = HU * Real.log X * (IU.card : ℝ) *
            (C₂ / Real.log X ^ (199 : ℕ) +
              C₃ * C₄ ^ 2 * (Real.log QU ^ 2 / (HU * Real.log X ^ (1208 / 10000 : ℝ) * Real.log PU ^ 4))) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ HU * Real.log X * (2 * HU * Real.log QU) *
            (C₂ / Real.log X ^ (199 : ℕ) +
              C₃ * C₄ ^ 2 * (Real.log QU ^ 2 / (HU * Real.log X ^ (1208 / 10000 : ℝ) * Real.log PU ^ 4))) := by
          gcongr
      _ = HU * Real.log X * (2 * HU * Real.log QU) * (C₂ / Real.log X ^ (199 : ℕ)) +
          HU * Real.log X * (2 * HU * Real.log QU) *
            (C₃ * C₄ ^ 2 * (Real.log QU ^ 2 / (HU * Real.log X ^ (1208 / 10000 : ℝ) * Real.log PU ^ 4))) := by ring
      _ ≤ 2 * C₂ * (1 / Real.log X ^ (1 / 50 : ℝ)) + 2 * C₃ * C₄ ^ 2 * (1 / Real.log X ^ (1 / 50 : ℝ)) :=
          add_le_add hterm1 hterm2
      _ = (2 * C₂ + 2 * C₃ * C₄ ^ 2) * (1 / Real.log X ^ (1 / 50 : ℝ)) := by ring
  have hTX_le : T / X + 1 ≤ 2 * (T / (X / Q₁) + 1) := by
    have h1 : T / X ≤ T / (X / Q₁) := by
      rw [div_le_div_iff₀ hX0 (by positivity)]
      have : X / Q₁ ≤ X := div_le_self hX0.le (by linarith)
      nlinarith
    have h2 : 0 ≤ T / (X / Q₁) := by positivity
    linarith
  have hfac1 : 1 ≤ T / (X / Q₁) + 1 := by
    have : 0 ≤ T / (X / Q₁) := by positivity
    linarith
  have hL50 : 0 ≤ 1 / Real.log X ^ (1 / 50 : ℝ) := by positivity
  calc ∫ t in USet,
        ‖∑ n ∈ Finset.Icc ⌈X⌉₊ ⌊2 * X⌋₊, S.indicator f n * (n : ℂ) ^ (-(1 + Complex.I * t))‖ ^ 2
      ≤ C₁ * ((HU * Real.log X * ∑ v ∈ IU, ∫ t in USet, ‖QUp v t * RUp v t‖ ^ 2) +
          (T / X + 1) * (1 / Real.log X ^ (1 / 50 : ℝ))) := h1
    _ ≤ C₁ * ((2 * C₂ + 2 * C₃ * C₄ ^ 2) * (1 / Real.log X ^ (1 / 50 : ℝ)) +
          (T / X + 1) * (1 / Real.log X ^ (1 / 50 : ℝ))) :=
        mul_le_mul_of_nonneg_left (add_le_add hsum_bd le_rfl) hC₁.le
    _ ≤ C₁ * ((2 * C₂ + 2 * C₃ * C₄ ^ 2) * (T / (X / Q₁) + 1) * (1 / Real.log X ^ (1 / 50 : ℝ)) +
          2 * (T / (X / Q₁) + 1) * (1 / Real.log X ^ (1 / 50 : ℝ))) := by
        refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) hC₁.le
        · calc (2 * C₂ + 2 * C₃ * C₄ ^ 2) * (1 / Real.log X ^ (1 / 50 : ℝ))
              = (2 * C₂ + 2 * C₃ * C₄ ^ 2) * 1 * (1 / Real.log X ^ (1 / 50 : ℝ)) := by ring
            _ ≤ (2 * C₂ + 2 * C₃ * C₄ ^ 2) * (T / (X / Q₁) + 1) * (1 / Real.log X ^ (1 / 50 : ℝ)) := by gcongr
        · gcongr
    _ = C * (T / (X / Q₁) + 1) * (1 / Real.log X ^ (1 / 50 : ℝ)) := by rw [hCdef]; ring

end OMA.R_Erdos67_erdos_67_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1
