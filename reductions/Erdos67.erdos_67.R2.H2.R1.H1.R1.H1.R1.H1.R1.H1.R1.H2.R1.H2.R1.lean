import OMAReductions.R_Erdos67_erdos_67_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
import Mathlib

/-!
# Reduction of `Erdos67.erdos_67.R2.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2` (MRT / MR Proposition 1 on `T₁`)

Following Section 8 of Matomäki–Radziwiłł (arXiv:1501.04585, Proposition 1) and Appendix A of
Matomäki–Radziwiłł–Tao (arXiv:1503.05121, Proposition A.3), we partition the off-peak set `T₁`
into disjoint measurable subsets `𝒯_j` (`j ∈ Jset X Q₁`) and `𝒰` according to the smallest `j`
where all short prime Dirichlet polynomials `Q_{v, H_j}(1 + it)` satisfy `‖Q_{v, H_j}(1 + it)‖ ≤ exp(-α_j v / H_j)`,
with `η = 1/12`, `α_j = 1/4 - (1/12) * (1 + 1 / (2 * j))`, and `H_j = j^2 * P₁^(1/12) / (log Q₁)^(1/3)`:
1. (`H1`) **First scale `𝒯_1`**: bounded via Ramaré decomposition + Dirichlet polynomial MVT.
2. (`H2`) **Higher scales `𝒯_j` (`j ≥ 2`)**: bounded via Ramaré decomposition + `2ℓ`-th moment bound,
   with decay `1 / j^2`.
3. (`H3`) **Exceptional set `𝒰`**: bounded via large-value / Halász–Montgomery estimates + MRT Lemma A.5.
`main` proves measurability and pairwise disjointness of the partition and sums `∑_{j ≥ 2} 1 / j^2 ≤ 1`.
-/

open Finset MeasureTheory Set

namespace OMA.R_Erdos67_erdos_67_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1

/-- MR Proposition 1, Section 8.1: mean square over `𝒯_1`. -/
def H1 : Prop :=
  ∃ C P₀ X₁ : ℝ, 0 < C ∧ ∀ X P₁ Q₁ T : ℝ, X₁ ≤ X → P₀ ≤ P₁ → Real.log Q₁ ^ (480 : ℕ) ≤ P₁ →
    P₁ ≤ Q₁ → Q₁ ≤ Real.exp (Real.sqrt (Real.log X)) → 1 ≤ T → T ≤ X / 2 →
    let Pj : ℕ → ℝ := fun j => if j = 1 then P₁ else Real.exp ((j : ℝ) ^ (4 * j) * Real.log Q₁ ^ (j - 1) * Real.log P₁)
    let Qj : ℕ → ℝ := fun j => if j = 1 then Q₁ else Real.exp ((j : ℝ) ^ (4 * j + 2) * Real.log Q₁ ^ j)
    let S : Set ℕ := {n | X ≤ n ∧ (n : ℝ) ≤ 2 * X ∧ ∀ j : ℕ, 1 ≤ j →
      Qj j ≤ Real.exp (Real.sqrt (Real.log X)) →
      ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ Pj j ≤ p ∧ (p : ℝ) ≤ Qj j}
    ∀ f : ℕ → ℂ, f 1 = 1 → (∀ m n : ℕ, f (m * n) = f m * f n) → (∀ n : ℕ, ‖f n‖ ≤ 1) →
    ∀ T₁ : Set ℝ, MeasurableSet T₁ → T₁ ⊆ Set.Icc (-T) T →
    let H1s : ℝ := P₁ ^ (1 / 12 : ℝ) / Real.log Q₁ ^ (1 / 3 : ℝ)
    let I1 : Finset ℕ := Finset.Icc ⌊H1s * Real.log P₁⌋₊ ⌊H1s * Real.log Q₁⌋₊
    let T1Set : Set ℝ := {t ∈ T₁ | ∀ v ∈ I1,
      ‖∑ p ∈ ((Finset.Icc ⌈max P₁ (Real.exp ((v : ℝ) / H1s))⌉₊
          ⌊min Q₁ (Real.exp (((v + 1 : ℕ) : ℝ) / H1s))⌋₊).filter Nat.Prime),
        f p * (p : ℂ) ^ (-(1 + Complex.I * t))‖ ≤ Real.exp (-(1 / 8 : ℝ) * (v : ℝ) / H1s)}
    ∫ t in T1Set,
        ‖∑ n ∈ Finset.Icc ⌈X⌉₊ ⌊2 * X⌋₊, S.indicator f n * (n : ℂ) ^ (-(1 + Complex.I * t))‖ ^ 2 ≤
      C * (T / (X / Q₁) + 1) * (Real.log Q₁ ^ (1 / 3 : ℝ) / P₁ ^ (1 / 12 : ℝ))

/-- MR Proposition 1, Section 8.2: mean square over `𝒯_j` for each `j ∈ Jset` with `2 ≤ j`. -/
def H2 : Prop :=
  ∃ C P₀ X₁ : ℝ, 0 < C ∧ ∀ X P₁ Q₁ T : ℝ, X₁ ≤ X → P₀ ≤ P₁ → Real.log Q₁ ^ (480 : ℕ) ≤ P₁ →
    P₁ ≤ Q₁ → Q₁ ≤ Real.exp (Real.sqrt (Real.log X)) → 1 ≤ T → T ≤ X / 2 →
    let Pj : ℕ → ℝ := fun j => if j = 1 then P₁ else Real.exp ((j : ℝ) ^ (4 * j) * Real.log Q₁ ^ (j - 1) * Real.log P₁)
    let Qj : ℕ → ℝ := fun j => if j = 1 then Q₁ else Real.exp ((j : ℝ) ^ (4 * j + 2) * Real.log Q₁ ^ j)
    let Jset : Finset ℕ := (Finset.Icc 1 ⌊Real.sqrt (Real.log X)⌋₊).filter
      (fun j => Qj j ≤ Real.exp (Real.sqrt (Real.log X)))
    let S : Set ℕ := {n | X ≤ n ∧ (n : ℝ) ≤ 2 * X ∧ ∀ j : ℕ, 1 ≤ j →
      Qj j ≤ Real.exp (Real.sqrt (Real.log X)) →
      ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ Pj j ≤ p ∧ (p : ℝ) ≤ Qj j}
    ∀ f : ℕ → ℂ, f 1 = 1 → (∀ m n : ℕ, f (m * n) = f m * f n) → (∀ n : ℕ, ‖f n‖ ≤ 1) →
    ∀ T₁ : Set ℝ, MeasurableSet T₁ → T₁ ⊆ Set.Icc (-T) T →
    let isSmall : ℕ → ℝ → Prop := fun j t =>
      let Hj : ℝ := (j : ℝ) ^ 2 * P₁ ^ (1 / 12 : ℝ) / Real.log Q₁ ^ (1 / 3 : ℝ)
      let αj : ℝ := 1 / 4 - (1 / 12 : ℝ) * (1 + 1 / (2 * (j : ℝ)))
      ∀ v ∈ Finset.Icc ⌊Hj * Real.log (Pj j)⌋₊ ⌊Hj * Real.log (Qj j)⌋₊,
        ‖∑ p ∈ ((Finset.Icc ⌈max (Pj j) (Real.exp ((v : ℝ) / Hj))⌉₊
            ⌊min (Qj j) (Real.exp (((v + 1 : ℕ) : ℝ) / Hj))⌋₊).filter Nat.Prime),
          f p * (p : ℂ) ^ (-(1 + Complex.I * t))‖ ≤ Real.exp (-αj * (v : ℝ) / Hj)
    ∀ j ∈ Jset, 2 ≤ j →
    ∫ t in {t ∈ T₁ | isSmall j t ∧ ∀ i ∈ Jset, i < j → ¬ isSmall i t},
        ‖∑ n ∈ Finset.Icc ⌈X⌉₊ ⌊2 * X⌋₊, S.indicator f n * (n : ℂ) ^ (-(1 + Complex.I * t))‖ ^ 2 ≤
      C * (T / (X / Q₁) + 1) * (Real.log Q₁ ^ (1 / 3 : ℝ) / P₁ ^ (1 / 12 : ℝ)) * (1 / (j : ℝ) ^ 2)

/-- MR Proposition 1, Section 8.3 + MRT Lemma A.5: mean square over `𝒰`. -/
def H3 : Prop :=
  ∃ C P₀ X₁ : ℝ, 0 < C ∧ ∀ X P₁ Q₁ T : ℝ, X₁ ≤ X → P₀ ≤ P₁ → Real.log Q₁ ^ (480 : ℕ) ≤ P₁ →
    P₁ ≤ Q₁ → Q₁ ≤ Real.exp (Real.sqrt (Real.log X)) → 1 ≤ T → T ≤ X / 2 →
    let Pj : ℕ → ℝ := fun j => if j = 1 then P₁ else Real.exp ((j : ℝ) ^ (4 * j) * Real.log Q₁ ^ (j - 1) * Real.log P₁)
    let Qj : ℕ → ℝ := fun j => if j = 1 then Q₁ else Real.exp ((j : ℝ) ^ (4 * j + 2) * Real.log Q₁ ^ j)
    let Jset := (Finset.Icc 1 ⌊Real.sqrt (Real.log X)⌋₊).filter (fun j => Qj j ≤ Real.exp (Real.sqrt (Real.log X)))
    let S : Set ℕ := {n | X ≤ n ∧ (n : ℝ) ≤ 2 * X ∧ ∀ j ≥ 1, Qj j ≤ Real.exp (Real.sqrt (Real.log X)) →
      ∃ p, p.Prime ∧ p ∣ n ∧ Pj j ≤ p ∧ (p : ℝ) ≤ Qj j}
    ∀ f : ℕ → ℂ, f 1 = 1 → (∀ m n, f (m * n) = f m * f n) → (∀ n, ‖f n‖ ≤ 1) →
    ∀ t₁ : ℝ, |t₁| ≤ X →
    let dF : ℝ → ℝ := fun t => ∑ p ∈ (Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime,
      (1 - (f p * Complex.exp (-Complex.I * t * Real.log (p : ℝ))).re) / (p : ℝ)
    (∀ t, |t| ≤ X → dF t₁ ≤ dF t) →
    let T₁ : Set ℝ := if (1 / 8 : ℝ) * Real.log (Real.log X) ≤ dF t₁ then Set.Icc (-T) T
      else {t ∈ Set.Icc (-T) T | Real.log X ^ (1 / 16 : ℝ) < |t - t₁|}
    let sm : ℕ → ℝ → Prop := fun j t =>
      let Hj := (j : ℝ) ^ 2 * P₁ ^ (1 / 12 : ℝ) / Real.log Q₁ ^ (1 / 3 : ℝ)
      let αj := 1 / 4 - (1 / 12 : ℝ) * (1 + 1 / (2 * (j : ℝ)))
      ∀ v ∈ Finset.Icc ⌊Hj * Real.log (Pj j)⌋₊ ⌊Hj * Real.log (Qj j)⌋₊,
        ‖∑ p ∈ (Finset.Icc ⌈max (Pj j) (Real.exp ((v : ℝ) / Hj))⌉₊
            ⌊min (Qj j) (Real.exp (((v + 1 : ℕ) : ℝ) / Hj))⌋₊).filter Nat.Prime,
          f p * (p : ℂ) ^ (-(1 + Complex.I * t))‖ ≤ Real.exp (-αj * (v : ℝ) / Hj)
    ∫ t in {t ∈ T₁ | ∀ j ∈ Jset, ¬ sm j t},
        ‖∑ n ∈ Finset.Icc ⌈X⌉₊ ⌊2 * X⌋₊, S.indicator f n * (n : ℂ) ^ (-(1 + Complex.I * t))‖ ^ 2 ≤
      C * (T / (X / Q₁) + 1) * (1 / Real.log X ^ (1 / 50 : ℝ))

lemma prime_dirpoly_cont (f : ℕ → ℂ) (a b : ℕ) :
    Continuous (fun t : ℝ =>
      ‖∑ p ∈ (Finset.Icc a b).filter Nat.Prime, f p * (p : ℂ) ^ (-(1 + Complex.I * t))‖) := by
  apply Continuous.norm
  apply continuous_finset_sum
  intro p hp
  apply Continuous.mul continuous_const
  have hpC : (p : ℂ) ≠ 0 := by exact_mod_cast (Finset.mem_filter.1 hp).2.pos.ne'
  have : (fun t : ℝ => (p : ℂ) ^ (-(1 + Complex.I * t))) =
      fun t : ℝ => Complex.exp (Complex.log p * (-(1 + Complex.I * t))) := by
    funext t; rw [Complex.cpow_def_of_ne_zero hpC]
  rw [this]; fun_prop

lemma sum_inv_sq_ge_two (s : Finset ℕ) (hs : ∀ j ∈ s, 2 ≤ j) :
    ∑ j ∈ s, (1 : ℝ) / (j : ℝ) ^ 2 ≤ 1 := by
  by_cases hne : s.Nonempty
  · set M := s.max' hne
    have hsub : s ⊆ Finset.Icc 2 M := fun j hj =>
      Finset.mem_Icc.2 ⟨hs j hj, Finset.le_max' s j hj⟩
    calc ∑ j ∈ s, (1 : ℝ) / (j : ℝ) ^ 2
        ≤ ∑ j ∈ Finset.Icc 2 M, (1 : ℝ) / (j : ℝ) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ ≤ ∑ j ∈ Finset.Icc 2 M, (1 / ((j - 1 : ℕ) : ℝ) - 1 / (j : ℝ)) := by
          refine Finset.sum_le_sum fun j hj => ?_
          rw [Finset.mem_Icc] at hj
          have hj1 : (0 : ℝ) < (j - 1 : ℕ) := by exact_mod_cast (by omega : 0 < j - 1)
          have hj0 : (0 : ℝ) < j := by exact_mod_cast (by omega : 0 < j)
          have hsub_eq : (1 : ℝ) / ((j - 1 : ℕ) : ℝ) - 1 / (j : ℝ) =
              1 / (((j - 1 : ℕ) : ℝ) * (j : ℝ)) := by
            have h1 : ((j - 1 : ℕ) : ℝ) + 1 = (j : ℝ) := by exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ j)
            field_simp; linarith
          rw [hsub_eq]
          refine one_div_le_one_div_of_le (by positivity) ?_
          have hle : ((j - 1 : ℕ) : ℝ) ≤ (j : ℝ) := by exact_mod_cast Nat.sub_le j 1
          nlinarith
      _ ≤ 1 := by
          have hM2 : 2 ≤ M := hs M (Finset.max'_mem s hne)
          have htel : ∀ M' : ℕ, 2 ≤ M' →
              ∑ j ∈ Finset.Icc 2 M', (1 / ((j - 1 : ℕ) : ℝ) - 1 / (j : ℝ)) = 1 - 1 / (M' : ℝ) := by
            intro M' hM'
            induction M', hM' using Nat.le_induction with
            | base => norm_num
            | succ k hk ih =>
              have hIcc : Finset.Icc 2 (k + 1) = insert (k + 1) (Finset.Icc 2 k) := by
                ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
              rw [hIcc, Finset.sum_insert (by simp), ih, Nat.add_sub_cancel]; ring
          rw [htel M hM2]
          have : (0 : ℝ) ≤ 1 / (M : ℝ) := by positivity
          linarith
  · rw [Finset.not_nonempty_iff_eq_empty.1 hne]; norm_num

lemma dirpoly_sq_cont (I : Finset ℕ) (c : ℕ → ℂ) (hI : ∀ m ∈ I, 0 < m) :
    Continuous (fun t : ℝ => ‖∑ m ∈ I, c m * (m : ℂ) ^ (-(1 + Complex.I * t))‖ ^ 2) := by
  apply Continuous.pow _ 2; apply Continuous.norm; apply continuous_finset_sum
  intro m hm; apply Continuous.mul continuous_const
  have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast (hI m hm).ne'
  have : (fun t : ℝ => (m : ℂ) ^ (-(1 + Complex.I * t))) =
      fun t : ℝ => Complex.exp (Complex.log m * (-(1 + Complex.I * t))) := by
    funext t; rw [Complex.cpow_def_of_ne_zero hm0]
  rw [this]; fun_prop

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → H3 → OMA.R_Erdos67_erdos_67_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
  rintro ⟨C₁, P₀₁, X₁₁, hC₁, hB1⟩ ⟨C₂, P₀₂, X₁₂, hC₂, hB2⟩ ⟨C₃, P₀₃, X₁₃, hC₃, hB3⟩
  set C : ℝ := C₁ + C₂ + C₃ with hCdef
  refine ⟨C, max (max P₀₁ P₀₂) (max P₀₃ 3), max (max X₁₁ X₁₂) (max X₁₃ (Real.exp 16)), by positivity,
    fun X P₁ Q₁ T hX hP₀ hlogQ hPQ hQX hT1_ge hTle => ?_⟩
  intro S f hf1 hfm hfb t₁ ht₁ ht₁_min M₀ T₁
  have hX11 : X₁₁ ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hX
  have hX12 : X₁₂ ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hX
  have hX13 : X₁₃ ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hX
  have hXe16 : Real.exp 16 ≤ X := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hX)
  have hX0 : 0 < X := lt_of_lt_of_le (Real.exp_pos 16) hXe16
  have hP01 : P₀₁ ≤ P₁ := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hP₀
  have hP02 : P₀₂ ≤ P₁ := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hP₀
  have hP03 : P₀₃ ≤ P₁ := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hP₀
  have hT₁_meas : MeasurableSet T₁ := by
    dsimp only [T₁]; split_ifs
    · exact measurableSet_Icc
    · exact measurableSet_Icc.inter
        (measurableSet_lt measurable_const (continuous_abs.comp (continuous_id.sub continuous_const)).measurable)
  have hT₁_sub : T₁ ⊆ Set.Icc (-T) T := by
    dsimp only [T₁]; split_ifs
    · exact Set.Subset.rfl
    · exact fun t ht => ht.1
  let Pj : ℕ → ℝ := fun j => if j = 1 then P₁ else Real.exp ((j : ℝ) ^ (4 * j) * Real.log Q₁ ^ (j - 1) * Real.log P₁)
  let Qj : ℕ → ℝ := fun j => if j = 1 then Q₁ else Real.exp ((j : ℝ) ^ (4 * j + 2) * Real.log Q₁ ^ j)
  let Jset : Finset ℕ := (Finset.Icc 1 ⌊Real.sqrt (Real.log X)⌋₊).filter
    (fun j => Qj j ≤ Real.exp (Real.sqrt (Real.log X)))
  let isSmall : ℕ → ℝ → Prop := fun j t =>
    let Hj : ℝ := (j : ℝ) ^ 2 * P₁ ^ (1 / 12 : ℝ) / Real.log Q₁ ^ (1 / 3 : ℝ)
    let αj : ℝ := 1 / 4 - (1 / 12 : ℝ) * (1 + 1 / (2 * (j : ℝ)))
    ∀ v ∈ Finset.Icc ⌊Hj * Real.log (Pj j)⌋₊ ⌊Hj * Real.log (Qj j)⌋₊,
      ‖∑ p ∈ ((Finset.Icc ⌈max (Pj j) (Real.exp ((v : ℝ) / Hj))⌉₊
          ⌊min (Qj j) (Real.exp (((v + 1 : ℕ) : ℝ) / Hj))⌋₊).filter Nat.Prime),
        f p * (p : ℂ) ^ (-(1 + Complex.I * t))‖ ≤ Real.exp (-αj * (v : ℝ) / Hj)
  let TjSet : ℕ → Set ℝ := fun j => {t ∈ T₁ | isSmall j t ∧ ∀ i ∈ Jset, i < j → ¬ isSmall i t}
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
  have hTj_meas : ∀ j : ℕ, MeasurableSet (TjSet j) := by
    intro j
    have heq : TjSet j = T₁ ∩ {t | isSmall j t} ∩
        ⋂ i ∈ Jset.filter (· < j), ({t | isSmall i t})ᶜ := by
      ext t
      simp only [TjSet, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter,
        Set.mem_compl_iff, Finset.mem_filter]
      tauto
    rw [heq]
    exact (hT₁_meas.inter (hisSmall_meas j)).inter
      (Finset.measurableSet_biInter _ fun i _ => (hisSmall_meas i).compl)
  have hU_meas : MeasurableSet USet := by
    have heq : USet = T₁ ∩ ⋂ j ∈ Jset, ({t | isSmall j t})ᶜ := by ext t; simp [USet]
    rw [heq]
    exact hT₁_meas.inter (Finset.measurableSet_biInter _ fun j _ => (hisSmall_meas j).compl)
  set Fsq : ℝ → ℝ := fun t =>
    ‖∑ n ∈ Finset.Icc ⌈X⌉₊ ⌊2 * X⌋₊, S.indicator f n * (n : ℂ) ^ (-(1 + Complex.I * t))‖ ^ 2 with hFsq
  have hIpos : ∀ m ∈ Finset.Icc ⌈X⌉₊ ⌊2 * X⌋₊, 0 < m := fun m hm =>
    lt_of_lt_of_le (Nat.ceil_pos.2 hX0) (Finset.mem_Icc.1 hm).1
  have hFint : IntegrableOn Fsq T₁ volume :=
    (dirpoly_sq_cont _ _ hIpos).continuousOn.integrableOn_Icc.mono_set hT₁_sub
  have hdisj_T : (Jset : Set ℕ).PairwiseDisjoint TjSet := by
    intro i hi j hj hij
    rw [Function.onFun, Set.disjoint_left]
    intro t hti htj
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact htj.2.2 i hi hlt hti.2.1
    · exact hti.2.2 j hj hgt htj.2.1
  have hdisj_U : Disjoint (⋃ j ∈ Jset, TjSet j) USet := by
    rw [Set.disjoint_left]
    intro t htT htU
    simp only [Set.mem_iUnion] at htT
    rcases htT with ⟨j, hj, htj⟩
    exact htU.2 j hj htj.2.1
  have hunion : T₁ = (⋃ j ∈ Jset, TjSet j) ∪ USet := by
    ext t; simp only [Set.mem_union, Set.mem_iUnion]
    constructor
    · intro ht
      by_cases hex : ∃ j ∈ Jset, isSmall j t
      · left; classical
        set good := Jset.filter (fun j => isSmall j t)
        have hne : good.Nonempty := by rcases hex with ⟨j, hj, hsm⟩; exact ⟨j, Finset.mem_filter.2 ⟨hj, hsm⟩⟩
        set j0 := good.min' hne
        have hj0_mem : j0 ∈ good := Finset.min'_mem good hne
        refine ⟨j0, (Finset.mem_filter.1 hj0_mem).1, ht, (Finset.mem_filter.1 hj0_mem).2, ?_⟩
        intro i hi hlt hsm
        exact not_le.2 hlt (Finset.min'_le good i (Finset.mem_filter.2 ⟨hi, hsm⟩))
      · right; push_neg at hex; exact ⟨ht, hex⟩
    · rintro (⟨j, _, ht, _⟩ | ⟨ht, _⟩) <;> exact ht
  have hsplit : ∫ t in T₁, Fsq t = (∑ j ∈ Jset, ∫ t in TjSet j, Fsq t) + ∫ t in USet, Fsq t := by
    have hU_int : IntegrableOn Fsq USet volume := hFint.mono_set (fun t ht => ht.1)
    have hT_int : IntegrableOn Fsq (⋃ j ∈ Jset, TjSet j) volume :=
      hFint.mono_set (fun t ht => by simp only [Set.mem_iUnion] at ht; rcases ht with ⟨_, _, ht1, _⟩; exact ht1)
    conv_lhs => rw [hunion]
    rw [MeasureTheory.setIntegral_union hdisj_U hU_meas hT_int hU_int]
    congr 1
    exact MeasureTheory.integral_biUnion_finset Jset (fun j _ => hTj_meas j) hdisj_T
      (fun j _ => hFint.mono_set (fun t ht => ht.1))
  rw [hsplit]
  set J2 := Jset.filter (fun j => 2 ≤ j) with hJ2def
  have hJsum : ∑ j ∈ Jset, ∫ t in TjSet j, Fsq t ≤
      (∫ t in TjSet 1, Fsq t) + ∑ j ∈ J2, ∫ t in TjSet j, Fsq t := by
    by_cases h1 : 1 ∈ Jset
    · have hpart : Jset = insert 1 J2 := by
        ext j; simp only [hJ2def, Finset.mem_insert, Finset.mem_filter]
        constructor
        · intro hj
          have hj1 : 1 ≤ j := (Finset.mem_Icc.1 (Finset.mem_filter.1 hj).1).1
          by_cases hjeq : j = 1; exact Or.inl hjeq; exact Or.inr ⟨hj, by omega⟩
        · rintro (rfl | ⟨hj, _⟩); exact h1; exact hj
      rw [hpart, Finset.sum_insert (by simp [hJ2def])]
    · have hpart : Jset = J2 := by
        ext j; simp only [hJ2def, Finset.mem_filter]
        constructor
        · intro hj
          have hj1 : 1 ≤ j := (Finset.mem_Icc.1 (Finset.mem_filter.1 hj).1).1
          have hne1 : j ≠ 1 := fun h => h1 (h ▸ hj)
          exact ⟨hj, by omega⟩
        · exact fun h => h.1
      rw [hpart]
      have hnn : 0 ≤ ∫ t in TjSet 1, Fsq t :=
        MeasureTheory.setIntegral_nonneg (hTj_meas 1) fun t _ => sq_nonneg _
      linarith
  have hT1_eq : TjSet 1 = {t ∈ T₁ | ∀ v ∈ Finset.Icc ⌊(P₁ ^ (1 / 12 : ℝ) / Real.log Q₁ ^ (1 / 3 : ℝ)) * Real.log P₁⌋₊
      ⌊(P₁ ^ (1 / 12 : ℝ) / Real.log Q₁ ^ (1 / 3 : ℝ)) * Real.log Q₁⌋₊,
      ‖∑ p ∈ ((Finset.Icc ⌈max P₁ (Real.exp ((v : ℝ) / (P₁ ^ (1 / 12 : ℝ) / Real.log Q₁ ^ (1 / 3 : ℝ))))⌉₊
          ⌊min Q₁ (Real.exp (((v + 1 : ℕ) : ℝ) / (P₁ ^ (1 / 12 : ℝ) / Real.log Q₁ ^ (1 / 3 : ℝ))))⌋₊).filter Nat.Prime),
        f p * (p : ℂ) ^ (-(1 + Complex.I * t))‖ ≤
        Real.exp (-(1 / 8 : ℝ) * (v : ℝ) / (P₁ ^ (1 / 12 : ℝ) / Real.log Q₁ ^ (1 / 3 : ℝ)))} := by
    ext t
    simp only [TjSet, isSmall, Pj, Qj, Set.mem_setOf_eq, ite_true]
    have hH1 : ((1 : ℕ) : ℝ) ^ 2 * P₁ ^ (1 / 12 : ℝ) / Real.log Q₁ ^ (1 / 3 : ℝ) =
        P₁ ^ (1 / 12 : ℝ) / Real.log Q₁ ^ (1 / 3 : ℝ) := by norm_num
    have hα1 : -(1 / 4 - (1 / 12 : ℝ) * (1 + 1 / (2 * ((1 : ℕ) : ℝ)))) = -(1 / 8 : ℝ) := by norm_num
    simp only [hH1, hα1]
    constructor
    · rintro ⟨ht, hsm, _⟩; exact ⟨ht, hsm⟩
    · rintro ⟨ht, hsm⟩; refine ⟨ht, hsm, fun i hi hlt => ?_⟩
      have hi1 : 1 ≤ i := (Finset.mem_Icc.1 (Finset.mem_filter.1 hi).1).1
      omega
  have hb1 : ∫ t in TjSet 1, Fsq t ≤
      C₁ * (T / (X / Q₁) + 1) * (Real.log Q₁ ^ (1 / 3 : ℝ) / P₁ ^ (1 / 12 : ℝ)) := by
    rw [hT1_eq]
    exact hB1 X P₁ Q₁ T hX11 hP01 hlogQ hPQ hQX hT1_ge hTle f hf1 hfm hfb T₁ hT₁_meas hT₁_sub
  have hb2 : ∑ j ∈ J2, ∫ t in TjSet j, Fsq t ≤
      C₂ * (T / (X / Q₁) + 1) * (Real.log Q₁ ^ (1 / 3 : ℝ) / P₁ ^ (1 / 12 : ℝ)) := by
    have hterm : ∀ j ∈ J2, ∫ t in TjSet j, Fsq t ≤
        C₂ * (T / (X / Q₁) + 1) * (Real.log Q₁ ^ (1 / 3 : ℝ) / P₁ ^ (1 / 12 : ℝ)) * (1 / (j : ℝ) ^ 2) := by
      intro j hj
      have hj_mem := Finset.mem_filter.1 hj
      exact hB2 X P₁ Q₁ T hX12 hP02 hlogQ hPQ hQX hT1_ge hTle f hf1 hfm hfb T₁ hT₁_meas hT₁_sub j hj_mem.1 hj_mem.2
    calc ∑ j ∈ J2, ∫ t in TjSet j, Fsq t
        ≤ ∑ j ∈ J2, C₂ * (T / (X / Q₁) + 1) * (Real.log Q₁ ^ (1 / 3 : ℝ) / P₁ ^ (1 / 12 : ℝ)) * (1 / (j : ℝ) ^ 2) :=
          Finset.sum_le_sum hterm
      _ = C₂ * (T / (X / Q₁) + 1) * (Real.log Q₁ ^ (1 / 3 : ℝ) / P₁ ^ (1 / 12 : ℝ)) *
            ∑ j ∈ J2, (1 : ℝ) / (j : ℝ) ^ 2 := (Finset.mul_sum _ _ _).symm
      _ ≤ C₂ * (T / (X / Q₁) + 1) * (Real.log Q₁ ^ (1 / 3 : ℝ) / P₁ ^ (1 / 12 : ℝ)) * 1 := by
          have hP3 : 3 ≤ P₁ := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hP₀)
          have hP0 : 0 < P₁ := by linarith
          have hQ3 : 3 ≤ Q₁ := le_trans hP3 hPQ
          have hQ0 : 0 < Q₁ := by linarith
          have hlQ0 : 0 ≤ Real.log Q₁ := Real.log_nonneg (by linarith)
          exact mul_le_mul_of_nonneg_left (sum_inv_sq_ge_two J2 fun j hj => (Finset.mem_filter.1 hj).2) (by positivity)
      _ = C₂ * (T / (X / Q₁) + 1) * (Real.log Q₁ ^ (1 / 3 : ℝ) / P₁ ^ (1 / 12 : ℝ)) := mul_one _
  have hb3' : ∫ t in USet, Fsq t ≤
      C₃ * (T / (X / Q₁) + 1) * (1 / Real.log X ^ (1 / 50 : ℝ)) :=
    hB3 X P₁ Q₁ T hX13 hP03 hlogQ hPQ hQX hT1_ge hTle f hf1 hfm hfb t₁ ht₁ ht₁_min
  have hP3 : 3 ≤ P₁ := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hP₀)
  have hP0 : 0 < P₁ := by linarith
  have hQ3 : 3 ≤ Q₁ := le_trans hP3 hPQ
  have hQ0 : 0 < Q₁ := by linarith
  have hlQ0 : 0 ≤ Real.log Q₁ := Real.log_nonneg (by linarith)
  have hlX0 : 0 < Real.log X := by
    have := Real.log_le_log (Real.exp_pos 16) hXe16
    rw [Real.log_exp] at this; linarith
  have hfac0 : 0 ≤ T / (X / Q₁) + 1 := by positivity
  have ht1_nn : 0 ≤ Real.log Q₁ ^ (1 / 3 : ℝ) / P₁ ^ (1 / 12 : ℝ) := by positivity
  have ht2_nn : 0 ≤ 1 / Real.log X ^ (1 / 50 : ℝ) := by positivity
  have hfin :
      C₁ * (T / (X / Q₁) + 1) * (Real.log Q₁ ^ (1 / 3 : ℝ) / P₁ ^ (1 / 12 : ℝ)) +
      C₂ * (T / (X / Q₁) + 1) * (Real.log Q₁ ^ (1 / 3 : ℝ) / P₁ ^ (1 / 12 : ℝ)) +
      C₃ * (T / (X / Q₁) + 1) * (1 / Real.log X ^ (1 / 50 : ℝ)) ≤
      C * (T / (X / Q₁) + 1) * (Real.log Q₁ ^ (1 / 3 : ℝ) / P₁ ^ (1 / 12 : ℝ) +
        1 / Real.log X ^ (1 / 50 : ℝ)) := by
    rw [hCdef]
    nlinarith [mul_nonneg hfac0 ht1_nn, mul_nonneg hfac0 ht2_nn]
  linarith

end OMA.R_Erdos67_erdos_67_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
