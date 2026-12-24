import OMAReductions.R_Erdos67_erdos_67_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
# Reduction of `Erdos67.erdos_67.R2.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H3`
(Elementary smooth/rough + Bonferroni sieve + covering + Halász–Montgomery + Euler–Maclaurin / van der Corput)

For `f = 1` on `𝒰 ⊆ [(log X)^(1/15), T]`, we avoid Ramaré on `[P_U, Q_U]`, Halász's theorem,
and Vinogradov's mean value theorem completely by factoring `n = a * b` into its
`z = exp(sqrt(log X))`-smooth part `a` and `z`-rough part `b`:
1. (`H1`) **Unit-interval covering**: `|K_U| ≤ X^(9/25)`.
2. (`H2`) **Weighted Halász–Montgomery**: on `1`-spaced `τ ⊆ [-T, T]` with `|τ| ≤ X^(9/25)` and
   `M ∈ [X / exp(log X / log(log X)), X]`,
   `∑_{t ∈ τ} ‖∑_{m ∈ ⌈M⌉..⌊2M⌋} b m * m^{-(1+it)}‖^2 ≤ C * ((1/M) * ∑_{m ∈ ⌈M⌉..⌊2M⌋} ‖b m‖^2)`.
3. (`H3`) **Euler–Maclaurin + van der Corput 2nd derivative test** for `∑_{m ∈ ⌈M⌉..⌊2M⌋} m^{-(1+it)}`.
4. (`H4`) **Elementary arithmetic bounds** (Rankin's trick for `a > exp((log X)^(3/4))`,
   Bonferroni `L²` sieve bound for `L = 40 ⌊log(log X)⌋`, and Euler-product cancellation).
-/

open Finset MeasureTheory Set
open scoped Classical

namespace OMA.R_Erdos67_erdos_67_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1

open OMA.R_Erdos67_erdos_67_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1

/-- Unit-interval covering bound `|K_U| ≤ X^(9/25)` for `𝒰`. -/
def H1 : Prop :=
  ∃ P₀ X₁ : ℝ, ∀ X P₁ Q₁ T : ℝ, X₁ ≤ X → P₀ ≤ P₁ → Real.log Q₁ ^ (480 : ℕ) ≤ P₁ →
    P₁ ≤ Q₁ → Q₁ ≤ Real.exp (Real.sqrt (Real.log X)) → 1 ≤ T → T ≤ X / 2 →
    let Pj := fun j : ℕ => if j = 1 then P₁ else Real.exp ((j : ℝ) ^ (4 * j) * Real.log Q₁ ^ (j - 1) * Real.log P₁)
    let Qj := fun j : ℕ => if j = 1 then Q₁ else Real.exp ((j : ℝ) ^ (4 * j + 2) * Real.log Q₁ ^ j)
    let Js := (Finset.Icc 1 ⌊Real.sqrt (Real.log X)⌋₊).filter (fun j => Qj j ≤ Real.exp (Real.sqrt (Real.log X)))
    ∀ f : ℕ → ℂ, (∀ n, ‖f n‖ ≤ 1) →
    let sm := fun (j : ℕ) (t : ℝ) =>
      let Hj := (j : ℝ) ^ 2 * P₁ ^ (1 / 12 : ℝ) / Real.log Q₁ ^ (1 / 3 : ℝ)
      let αj := 1 / 4 - (1 / 12 : ℝ) * (1 + 1 / (2 * (j : ℝ)))
      ∀ v ∈ Finset.Icc ⌊Hj * Real.log (Pj j)⌋₊ ⌊Hj * Real.log (Qj j)⌋₊,
        ‖∑ p ∈ (Finset.Icc ⌈max (Pj j) (Real.exp ((v : ℝ) / Hj))⌉₊
            ⌊min (Qj j) (Real.exp (((v + 1 : ℕ) : ℝ) / Hj))⌋₊).filter Nat.Prime,
          f p * (p : ℂ) ^ (-(1 + Complex.I * t))‖ ≤ Real.exp (-αj * (v : ℝ) / Hj)
    ∀ S : Finset ℤ, (∀ k ∈ S, -(⌈T⌉₊ : ℤ) - 1 ≤ k ∧ k ≤ (⌈T⌉₊ : ℤ) + 1 ∧
      ∃ t : ℝ, (k : ℝ) ≤ t ∧ t ≤ (k : ℝ) + 1 ∧ |t| ≤ T ∧ ∀ j ∈ Js, ¬ sm j t) →
    (S.card : ℝ) ≤ X ^ (9 / 25 : ℝ)

/-- Weighted elementary Halász–Montgomery on `1`-spaced `τ ⊆ [-T, T]` with `|τ| ≤ X^(9/25)`. -/
def H2 : Prop :=
  ∃ C X₁ : ℝ, 0 < C ∧ ∀ X T M : ℝ, X₁ ≤ X → 1 ≤ T → T ≤ X / 2 →
    X / Real.exp (Real.log X / Real.log (Real.log X)) ≤ M → M ≤ X →
    ∀ b : ℕ → ℂ,
    ∀ (τ : Finset ℝ), (∀ t ∈ τ, |t| ≤ T) →
    (∀ t₁ ∈ τ, ∀ t₂ ∈ τ, t₁ ≠ t₂ → 1 ≤ |t₁ - t₂|) →
    (τ.card : ℝ) ≤ X ^ (9 / 25 : ℝ) →
    ∑ t ∈ τ, ‖∑ m ∈ Finset.Icc ⌈M⌉₊ ⌊2 * M⌋₊, b m * (m : ℂ) ^ (-(1 + Complex.I * t))‖ ^ 2 ≤
      C * ((1 / M) * ∑ m ∈ Finset.Icc ⌈M⌉₊ ⌊2 * M⌋₊, ‖b m‖ ^ 2)

/-- Euler–Maclaurin and van der Corput 2nd derivative test for `∑_{m ∈ ⌈M⌉..⌊2M⌋} m^{-(1+it)}`. -/
def H3 : Prop :=
  ∃ C : ℝ, 0 < C ∧
    (∀ M t : ℝ, 2 ≤ M → 1 ≤ t →
      ‖(∑ m ∈ Finset.Icc ⌈M⌉₊ ⌊2 * M⌋₊, (m : ℂ) ^ (-(1 + Complex.I * t))) -
        (((2 * M : ℂ) ^ (-(Complex.I * t)) - (M : ℂ) ^ (-(Complex.I * t))) / (-(Complex.I * t)))‖ ≤
        C * (1 + t) / M) ∧
    (∀ M t : ℝ, 2 ≤ M → 1 ≤ t → t ≤ M ^ 2 →
      ‖∑ m ∈ Finset.Icc ⌈M⌉₊ ⌊2 * M⌋₊, (m : ℂ) ^ (-(1 + Complex.I * t))‖ ≤
        C * (Real.sqrt t / M + 1 / Real.sqrt t))

/-- Elementary smooth/rough Rankin + Bonferroni `L²` sieve + Euler-product cancellation bounds. -/
def H4 : Prop :=
  ∃ C X₁ : ℝ, 0 < C ∧ ∀ X : ℝ, X₁ ≤ X →
    let z : ℝ := Real.exp (Real.sqrt (Real.log X))
    let A : ℝ := Real.exp (Real.log X ^ (3 / 4 : ℝ))
    let L : ℕ := 60 * ⌊Real.log (Real.log X)⌋₊
    let PrimesZ : Finset ℕ := (Finset.Icc 1 ⌊z⌋₊).filter Nat.Prime
    let smoothPart : ℕ → ℕ := fun n => ∏ p ∈ PrimesZ, p ^ (n.factorization p)
    let Asmooth : Finset ℕ := (Finset.Icc 1 ⌊A⌋₊).filter (fun a => ∀ p : ℕ, p.Prime → p ∣ a → p ∈ PrimesZ)
    let Dset : Finset ℕ := (Finset.Icc 0 L).biUnion (fun k => (PrimesZ.powersetCard k).image (fun s => ∏ p ∈ s, p))
    let EL : ℕ → ℂ := fun b =>
      (∑ d ∈ Dset.filter (fun d => d ∣ b), (ArithmeticFunction.moebius d : ℂ)) -
        (if ∀ p ∈ PrimesZ, ¬ p ∣ b then (1 : ℂ) else 0)
    -- (1) Rankin bound for smoothPart > A
    (((Finset.Icc ⌈X⌉₊ ⌊2 * X⌋₊).filter (fun n => A < (smoothPart n : ℝ))).card : ℝ) / X ≤
      C / Real.log X ^ (1 / 50 : ℝ) ∧
    -- (2) Bonferroni L² sieve bound for EL
    (∀ M : ℝ, X / A ≤ M → M ≤ X →
      (1 / M) * ∑ b ∈ Finset.Icc ⌈M⌉₊ ⌊2 * M⌋₊, ‖EL b‖ ^ 2 ≤ C / Real.log X ^ (10 : ℕ)) ∧
    -- (3) Euler-product cancellation: (∑_{a ∈ Asmooth} 1/a) * |∑_{d ∈ Dset} μ(d)/d| ≤ C
    (∑ a ∈ Asmooth, (1 : ℝ) / (a : ℝ)) * |∑ d ∈ Dset, (ArithmeticFunction.moebius d : ℝ) / (d : ℝ)| ≤ C ∧
    -- (4) Harmonic sums and size bounds
    (∑ a ∈ Asmooth, (1 : ℝ) / (a : ℝ)) ≤ C * Real.log X ∧
    (∑ d ∈ Dset, (1 : ℝ) / (d : ℝ)) ≤ C * Real.log X ∧
    (Asmooth.card : ℝ) * (Dset.card : ℝ) ≤ X ^ (1 / 100 : ℝ) ∧
    (∀ a ∈ Asmooth, ∀ d ∈ Dset, (a : ℝ) * (d : ℝ) ≤ X ^ (1 / 100 : ℝ))

lemma dirpoly_cont_local (I : Finset ℕ) (c : ℕ → ℂ) (hI : ∀ m ∈ I, 0 < m) :
    Continuous (fun t : ℝ => ∑ m ∈ I, c m * (m : ℂ) ^ (-(1 + Complex.I * t))) := by
  apply continuous_finsetSum
  intro m hm; apply Continuous.mul continuous_const
  have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast (hI m hm).ne'
  have : (fun t : ℝ => (m : ℂ) ^ (-(1 + Complex.I * t))) =
      fun t : ℝ => Complex.exp (Complex.log m * (-(1 + Complex.I * t))) := by
    funext t; rw [Complex.cpow_def_of_ne_zero hm0]
  rw [this]; fun_prop

lemma integral_le_of_covering_hm
    {T X M C₂ : ℝ} (hM0 : 0 < M)
    {U : Set ℝ} (hU_sub : U ⊆ Set.Icc (-T) T)
    {K_U : Finset ℤ} (hKU_card : (K_U.card : ℝ) ≤ X ^ (9 / 25 : ℝ))
    (hKU_ne : ∀ k ∈ K_U, ∃ t ∈ U, (k : ℝ) ≤ t ∧ t ≤ (k : ℝ) + 1)
    (hU_cov : ∀ t ∈ U, ∃ k ∈ K_U, (k : ℝ) ≤ t ∧ t ≤ (k : ℝ) + 1)
    (b : ℕ → ℂ)
    (hHM : ∀ (τ : Finset ℝ), (∀ t ∈ τ, |t| ≤ T) →
      (∀ t₁ ∈ τ, ∀ t₂ ∈ τ, t₁ ≠ t₂ → 1 ≤ |t₁ - t₂|) →
      (τ.card : ℝ) ≤ X ^ (9 / 25 : ℝ) →
      ∑ t ∈ τ, ‖∑ m ∈ Finset.Icc ⌈M⌉₊ ⌊2 * M⌋₊, b m * (m : ℂ) ^ (-(1 + Complex.I * t))‖ ^ 2 ≤
        C₂ * ((1 / M) * ∑ m ∈ Finset.Icc ⌈M⌉₊ ⌊2 * M⌋₊, ‖b m‖ ^ 2)) :
    ∫ t in U, ‖∑ m ∈ Finset.Icc ⌈M⌉₊ ⌊2 * M⌋₊, b m * (m : ℂ) ^ (-(1 + Complex.I * t))‖ ^ 2 ≤
      2 * C₂ * ((1 / M) * ∑ m ∈ Finset.Icc ⌈M⌉₊ ⌊2 * M⌋₊, ‖b m‖ ^ 2) := by
  set D : ℝ → ℂ := fun t => ∑ m ∈ Finset.Icc ⌈M⌉₊ ⌊2 * M⌋₊, b m * (m : ℂ) ^ (-(1 + Complex.I * t))
  set B : ℝ := C₂ * ((1 / M) * ∑ m ∈ Finset.Icc ⌈M⌉₊ ⌊2 * M⌋₊, ‖b m‖ ^ 2)
  have hDcont : Continuous D := dirpoly_cont_local _ _ fun m hm =>
    lt_of_lt_of_le (Nat.ceil_pos.2 hM0) (Finset.mem_Icc.1 hm).1
  have hmax_ex : ∀ k ∈ K_U, ∃ t₀ ∈ Set.Icc (max (-T) (k : ℝ)) (min T ((k : ℝ) + 1)),
      ∀ t ∈ Set.Icc (max (-T) (k : ℝ)) (min T ((k : ℝ) + 1)), ‖D t‖ ^ 2 ≤ ‖D t₀‖ ^ 2 := by
    intro k hk
    obtain ⟨t, htU, hlo, hhi⟩ := hKU_ne k hk
    have htT := hU_sub htU
    have hne : (Set.Icc (max (-T) (k : ℝ)) (min T ((k : ℝ) + 1))).Nonempty :=
      ⟨t, max_le htT.1 hlo, le_min htT.2 hhi⟩
    exact isCompact_Icc.exists_isMaxOn hne (hDcont.norm.pow 2).continuousOn
  choose tk htk_mem htk_max using hmax_ex
  have hU_sub_union : U ⊆ ⋃ k ∈ K_U, Set.Icc (max (-T) (k : ℝ)) (min T ((k : ℝ) + 1)) := by
    intro t ht
    obtain ⟨k, hk, hlo, hhi⟩ := hU_cov t ht
    have htT := hU_sub ht
    exact Set.mem_biUnion hk ⟨max_le htT.1 hlo, le_min htT.2 hhi⟩
  have hD_int_T : IntegrableOn (fun t => ‖D t‖ ^ 2) (Set.Icc (-T) T) volume :=
    (hDcont.norm.pow 2).continuousOn.integrableOn_Icc
  have hD_int : IntegrableOn (fun t => ‖D t‖ ^ 2)
      (⋃ k ∈ K_U, Set.Icc (max (-T) (k : ℝ)) (min T ((k : ℝ) + 1))) volume :=
    hD_int_T.mono_set (fun t ht => by
      simp only [Set.mem_iUnion] at ht
      obtain ⟨k, _, h1, h2⟩ := ht
      exact ⟨le_trans (le_max_left _ _) h1, le_trans h2 (min_le_left _ _)⟩)
  have h1 : ∫ t in U, ‖D t‖ ^ 2 ≤
      ∫ t in ⋃ k ∈ K_U, Set.Icc (max (-T) (k : ℝ)) (min T ((k : ℝ) + 1)), ‖D t‖ ^ 2 :=
    MeasureTheory.setIntegral_mono_set hD_int (Filter.Eventually.of_forall fun _ => sq_nonneg _)
      (Filter.Eventually.of_forall hU_sub_union)
  have h2 : ∀ (S : Finset ℤ), ∫ t in ⋃ k ∈ S, Set.Icc (max (-T) (k : ℝ)) (min T ((k : ℝ) + 1)), ‖D t‖ ^ 2 ≤
      ∑ k ∈ S, ∫ t in Set.Icc (max (-T) (k : ℝ)) (min T ((k : ℝ) + 1)), ‖D t‖ ^ 2 := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      set A := Set.Icc (max (-T) (a : ℝ)) (min T ((a : ℝ) + 1))
      set Bs := ⋃ k ∈ s, Set.Icc (max (-T) (k : ℝ)) (min T ((k : ℝ) + 1))
      have hun : (⋃ k ∈ insert a s, Set.Icc (max (-T) (k : ℝ)) (min T ((k : ℝ) + 1))) = A ∪ (Bs \ A) := by
        ext x
        simp only [Set.mem_iUnion, Finset.mem_insert, Set.mem_union, Set.mem_diff, A, Bs]
        constructor
        · rintro ⟨i, rfl | hi, hxi⟩
          · exact Or.inl hxi
          · by_cases hxa : x ∈ Set.Icc (max (-T) (a : ℝ)) (min T ((a : ℝ) + 1))
            · exact Or.inl hxa
            · exact Or.inr ⟨⟨i, hi, hxi⟩, hxa⟩
        · rintro (hxa | ⟨⟨i, hi, hxi⟩, _⟩)
          · exact ⟨a, Or.inl rfl, hxa⟩
          · exact ⟨i, Or.inr hi, hxi⟩
      have hA_int : IntegrableOn (fun t => ‖D t‖ ^ 2) A volume :=
        (hDcont.norm.pow 2).continuousOn.integrableOn_Icc
      have hB_int : IntegrableOn (fun t => ‖D t‖ ^ 2) Bs volume :=
        hD_int_T.mono_set (fun t ht => by
          simp only [Bs, Set.mem_iUnion] at ht
          obtain ⟨k, _, h1', h2'⟩ := ht
          exact ⟨le_trans (le_max_left _ _) h1', le_trans h2' (min_le_left _ _)⟩)
      have hB_meas : MeasurableSet Bs := Finset.measurableSet_biUnion s fun _ _ => measurableSet_Icc
      rw [hun, MeasureTheory.setIntegral_union disjoint_sdiff_self_right (hB_meas.diff measurableSet_Icc)
        hA_int (hB_int.mono_set Set.sdiff_subset)]
      have hdiff : ∫ t in Bs \ A, ‖D t‖ ^ 2 ≤ ∫ t in Bs, ‖D t‖ ^ 2 :=
        MeasureTheory.setIntegral_mono_set hB_int (Filter.Eventually.of_forall fun _ => sq_nonneg _)
          (Filter.Eventually.of_forall Set.sdiff_subset)
      linarith
  have hint_le_sum : ∫ t in U, ‖D t‖ ^ 2 ≤ ∑ k ∈ K_U, if hk : k ∈ K_U then ‖D (tk k hk)‖ ^ 2 else 0 := by
    refine (h1.trans (h2 K_U)).trans (Finset.sum_le_sum fun k hk => ?_)
    rw [dif_pos hk]
    set a := max (-T) (k : ℝ)
    set b' := min T ((k : ℝ) + 1)
    have hab : a ≤ b' := le_trans (htk_mem k hk).1 (htk_mem k hk).2
    have hba1 : b' - a ≤ 1 := by
      have ha : (k : ℝ) ≤ a := le_max_right _ _
      have hb : b' ≤ (k : ℝ) + 1 := min_le_right _ _
      linarith
    calc ∫ t in Set.Icc a b', ‖D t‖ ^ 2
        ≤ ∫ _t in Set.Icc a b', ‖D (tk k hk)‖ ^ 2 :=
          MeasureTheory.setIntegral_mono_on (hDcont.norm.pow 2).continuousOn.integrableOn_Icc
            (integrableOn_const (hs := measure_Icc_lt_top.ne)) measurableSet_Icc (htk_max k hk)
      _ = (b' - a) * ‖D (tk k hk)‖ ^ 2 := by
          rw [MeasureTheory.setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le hab]
      _ ≤ 1 * ‖D (tk k hk)‖ ^ 2 := mul_le_mul_of_nonneg_right hba1 (sq_nonneg _)
      _ = ‖D (tk k hk)‖ ^ 2 := one_mul _
  have hparity_bd : ∀ r : ℤ,
      (∑ k ∈ K_U.filter (fun k => k % 2 = r), if hk : k ∈ K_U then ‖D (tk k hk)‖ ^ 2 else 0) ≤ B := by
    intro r
    set Kr := K_U.filter (fun k => k % 2 = r)
    let g : ℤ → ℝ := fun k => if hk : k ∈ K_U then tk k hk else 0
    have hspaced : ∀ k₁ ∈ Kr, ∀ k₂ ∈ Kr, k₁ ≠ k₂ → 1 ≤ |g k₁ - g k₂| := by
      intro k₁ hk₁ k₂ hk₂ hne
      have hk1U : k₁ ∈ K_U := (Finset.mem_filter.1 hk₁).1
      have hk2U : k₂ ∈ K_U := (Finset.mem_filter.1 hk₂).1
      have hm1 : k₁ % 2 = r := (Finset.mem_filter.1 hk₁).2
      have hm2 : k₂ % 2 = r := (Finset.mem_filter.1 hk₂).2
      have h1lo : (k₁ : ℝ) ≤ g k₁ := by simp only [g, dif_pos hk1U]; exact le_trans (le_max_right _ _) (htk_mem k₁ hk1U).1
      have h1hi : g k₁ ≤ (k₁ : ℝ) + 1 := by simp only [g, dif_pos hk1U]; exact le_trans (htk_mem k₁ hk1U).2 (min_le_right _ _)
      have h2lo : (k₂ : ℝ) ≤ g k₂ := by simp only [g, dif_pos hk2U]; exact le_trans (le_max_right _ _) (htk_mem k₂ hk2U).1
      have h2hi : g k₂ ≤ (k₂ : ℝ) + 1 := by simp only [g, dif_pos hk2U]; exact le_trans (htk_mem k₂ hk2U).2 (min_le_right _ _)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hdiff : k₁ + 2 ≤ k₂ := by omega
        have : (k₁ : ℝ) + 2 ≤ (k₂ : ℝ) := by exact_mod_cast hdiff
        rw [abs_of_nonpos (by linarith)]; linarith
      · have hdiff : k₂ + 2 ≤ k₁ := by omega
        have : (k₂ : ℝ) + 2 ≤ (k₁ : ℝ) := by exact_mod_cast hdiff
        rw [abs_of_nonneg (by linarith)]; linarith
    have hinj : Set.InjOn g Kr := by
      intro k₁ hk₁ k₂ hk₂ heq
      by_contra hne
      have := hspaced k₁ hk₁ k₂ hk₂ hne
      rw [heq, sub_self, abs_zero] at this; linarith
    set τ := Kr.image g
    have hτ_bd : ∀ t ∈ τ, |t| ≤ T := by
      intro t ht; obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 ht
      have hkU : k ∈ K_U := (Finset.mem_filter.1 hk).1
      simp only [g, dif_pos hkU]
      exact abs_le.2 ⟨le_trans (le_max_left _ _) (htk_mem k hkU).1, le_trans (htk_mem k hkU).2 (min_le_left _ _)⟩
    have hτ_sp : ∀ t₁ ∈ τ, ∀ t₂ ∈ τ, t₁ ≠ t₂ → 1 ≤ |t₁ - t₂| := by
      intro t₁ ht₁ t₂ ht₂ hne
      obtain ⟨k₁, hk₁, rfl⟩ := Finset.mem_image.1 ht₁
      obtain ⟨k₂, hk₂, rfl⟩ := Finset.mem_image.1 ht₂
      exact hspaced k₁ hk₁ k₂ hk₂ (fun heq => hne (by rw [heq]))
    have hτ_card : (τ.card : ℝ) ≤ X ^ (9 / 25 : ℝ) := by
      have hc : τ.card ≤ K_U.card := (Finset.card_image_le).trans (Finset.card_filter_le _ _)
      exact le_trans (by exact_mod_cast hc) hKU_card
    have hsum_eq : (∑ k ∈ Kr, if hk : k ∈ K_U then ‖D (tk k hk)‖ ^ 2 else 0) =
        ∑ t ∈ τ, ‖D t‖ ^ 2 := by
      rw [Finset.sum_image hinj]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkU : k ∈ K_U := (Finset.mem_filter.1 hk).1
      simp [g, dif_pos hkU]
    rw [hsum_eq]
    exact hHM τ hτ_bd hτ_sp hτ_card
  have hsum_split : (∑ k ∈ K_U, if hk : k ∈ K_U then ‖D (tk k hk)‖ ^ 2 else 0) =
      (∑ k ∈ K_U.filter (fun k => k % 2 = 0), if hk : k ∈ K_U then ‖D (tk k hk)‖ ^ 2 else 0) +
      (∑ k ∈ K_U.filter (fun k => k % 2 = 1), if hk : k ∈ K_U then ‖D (tk k hk)‖ ^ 2 else 0) := by
    have hdisj : Disjoint (K_U.filter (fun k => k % 2 = 0)) (K_U.filter (fun k => k % 2 = 1)) := by
      rw [Finset.disjoint_filter]; intro k _ h0 h1; omega
    have hunion : K_U = K_U.filter (fun k => k % 2 = 0) ∪ K_U.filter (fun k => k % 2 = 1) := by
      ext k; simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hk; have : k % 2 = 0 ∨ k % 2 = 1 := by omega
        rcases this with h | h; exact Or.inl ⟨hk, h⟩; exact Or.inr ⟨hk, h⟩
      · rintro (⟨hk, _⟩ | ⟨hk, _⟩) <;> exact hk
    rw [← Finset.sum_union hdisj, ← hunion]
  have h0 := hparity_bd 0
  have h1' := hparity_bd 1
  linarith

lemma smoothPart_dvd_and_rough {z : ℝ} {n : ℕ} (hn : 0 < n) :
    let PrimesZ := (Finset.Icc 1 ⌊z⌋₊).filter Nat.Prime
    let a := ∏ p ∈ PrimesZ, p ^ (n.factorization p)
    0 < a ∧ a ∣ n ∧ (∀ q : ℕ, q.Prime → q ∣ a → q ∈ PrimesZ) ∧
      (∀ p ∈ PrimesZ, ¬ p ∣ (n / a)) := by
  intro PrimesZ a
  have ha_pos : 0 < a := Finset.prod_pos fun p hp => pow_pos (Finset.mem_filter.1 hp).2.pos _
  have ha_dvd : a ∣ n := by
    have haux : ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime) → (∏ p ∈ s, p ^ (n.factorization p)) ∣ n := by
      intro s
      induction s using Finset.cons_induction with
      | empty => intro _; simp
      | cons p s hps ih =>
        intro hs
        rw [Finset.prod_cons]
        have hpP : p.Prime := hs p (Finset.mem_cons_self p s)
        have hcop : Nat.Coprime (p ^ (n.factorization p)) (∏ q ∈ s, q ^ (n.factorization q)) :=
          Nat.Coprime.prod_right fun q hq =>
            ((Nat.coprime_primes hpP (hs q (Finset.mem_cons_of_mem hq))).2 (fun h => hps (h ▸ hq))).pow _ _
        exact hcop.mul_dvd_of_dvd_of_dvd (Nat.ordProj_dvd n p) (ih fun q hq => hs q (Finset.mem_cons_of_mem hq))
    exact haux PrimesZ (fun p hp => (Finset.mem_filter.1 hp).2)
  have ha_smooth : ∀ q : ℕ, q.Prime → q ∣ a → q ∈ PrimesZ := by
    intro q hq hqa
    obtain ⟨p, hp, hqp⟩ := (hq.prime.dvd_finsetProd_iff _).1 hqa
    have hq_eq : q = p := (Nat.prime_dvd_prime_iff_eq hq (Finset.mem_filter.1 hp).2).1 (hq.dvd_of_dvd_pow hqp)
    rwa [hq_eq]
  have hb_rough : ∀ p ∈ PrimesZ, ¬ p ∣ (n / a) := by
    intro p hp hpdvd
    have hpP : p.Prime := (Finset.mem_filter.1 hp).2
    have hne0 : n ≠ 0 := hn.ne'
    have hna : n = a * (n / a) := (Nat.mul_div_cancel' ha_dvd).symm
    have hfac_a : a.factorization p = n.factorization p := by
      rw [Nat.factorization_prod (fun q hq => (pow_pos (Finset.mem_filter.1 hq).2.pos _).ne')]
      simp only [Finsupp.finsetSum_apply, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single p]
      · rw [hpP.factorization_self, mul_one]
      · intro q hq hqp
        have hndvd : ¬ p ∣ q := fun h => hqp ((Nat.prime_dvd_prime_iff_eq hpP (Finset.mem_filter.1 hq).2).1 h).symm
        rw [Nat.factorization_eq_zero_of_not_dvd hndvd, mul_zero]
      · intro h; exact absurd hp h
    have hb_pos : 0 < n / a := Nat.div_pos (Nat.le_of_dvd hn ha_dvd) ha_pos
    have hfac_n : n.factorization p = a.factorization p + (n / a).factorization p := by
      conv_lhs => rw [hna]
      rw [Nat.factorization_mul ha_pos.ne' hb_pos.ne', Finsupp.add_apply]
    have hfac_b_pos : 0 < (n / a).factorization p :=
      hpP.factorization_pos_of_dvd hb_pos.ne' hpdvd
    omega
  exact ⟨ha_pos, ha_dvd, ha_smooth, hb_rough⟩

lemma smoothPart_unique {z : ℝ} {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (ha_sm : ∀ q : ℕ, q.Prime → q ∣ a → q ∈ (Finset.Icc 1 ⌊z⌋₊).filter Nat.Prime)
    (hb_rg : ∀ p ∈ (Finset.Icc 1 ⌊z⌋₊).filter Nat.Prime, ¬ p ∣ b) :
    ∏ p ∈ (Finset.Icc 1 ⌊z⌋₊).filter Nat.Prime, p ^ ((a * b).factorization p) = a := by
  set PrimesZ := (Finset.Icc 1 ⌊z⌋₊).filter Nat.Prime
  have h1 : ∀ p ∈ PrimesZ, (a * b).factorization p = a.factorization p := by
    intro p hp
    rw [Nat.factorization_mul ha.ne' hb.ne', Finsupp.add_apply]
    have hbp : b.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd (hb_rg p hp)
    omega
  calc ∏ p ∈ PrimesZ, p ^ ((a * b).factorization p)
      = ∏ p ∈ PrimesZ, p ^ (a.factorization p) := Finset.prod_congr rfl fun p hp => by rw [h1 p hp]
    _ = ∏ p ∈ a.primeFactors, p ^ (a.factorization p) := by
        refine (Finset.prod_subset ?_ ?_).symm
        · intro p hp
          exact ha_sm p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)
        · intro p hp hpnot
          have : a.factorization p = 0 := by
            by_contra hne
            exact hpnot (Nat.mem_primeFactors.2 ⟨(Finset.mem_filter.1 hp).2, Nat.dvd_of_factorization_pos hne, ha.ne'⟩)
          rw [this, pow_zero]
    _ = a := Nat.prod_factorization_pow_eq_self ha.ne'

set_option maxHeartbeats 1600000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos67_erdos_67_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H3 := by
  rintro ⟨P₀₁, X₁₁, hCover⟩ ⟨C₂, X₁₂, hC₂, hHM⟩ ⟨C₃, hC₃, hEM, hVdC⟩ ⟨C₄, X₁₄, hC₄, hArith⟩
  set C : ℝ := 3 * (64 * (C₄ ^ 2 + C₃ ^ 2) + 8 * C₃ ^ 2 * C₄ ^ 4 + 2 * C₂ * C₄ + 2 * C₂ * C₄ ^ 3) with hCdef
  -- Need X large enough for elementary inequalities:
  -- log X ≥ exp 100, X^(1/100) ≥ 4, (log X)^(3/4) ≤ log X / log(log X), X^(9/20) ≥ (log X)^(1/15),
  -- (log X)^4 * X^(-9/100) ≤ (log X)^(-1/50), X^(-63/100) ≤ (log X)^(-1/50), etc.
  refine ⟨C, max P₀₁ 3, max (max X₁₁ X₁₂) (max X₁₄ (Real.exp (Real.exp 20))), by positivity,
    fun X P₁ Q₁ T hX hP₀ hlogQ hPQ hQX hT_ge hTle => ?_⟩
  intro Pj Qj Jset S T₁ isSmall
  have hX11 : X₁₁ ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hX
  have hX12 : X₁₂ ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hX
  have hX14 : X₁₄ ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hX
  have hXee : Real.exp (Real.exp 20) ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hX
  have hP01 : P₀₁ ≤ P₁ := le_trans (le_max_left _ _) hP₀
  have hX0 : 0 < X := lt_of_lt_of_le (Real.exp_pos _) hXee
  have hlX_ge : Real.exp 20 ≤ Real.log X := by
    rw [← Real.log_exp (Real.exp 20)]; exact Real.log_le_log (Real.exp_pos _) hXee
  have hlX_gt100 : (100 : ℝ) ≤ Real.log X := by
    have h1 : (21 : ℝ) ≤ Real.exp 20 := by linarith [Real.add_one_le_exp (20 : ℝ)]
    have h2 : (100 : ℝ) ≤ Real.exp 20 := by
      have he2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have : (2 : ℝ) ^ 20 ≤ (Real.exp 1) ^ 20 := pow_le_pow_left₀ (by norm_num) he2 20
      rw [← Real.exp_nat_mul] at this; norm_num at this; linarith
    linarith
  have hlX0 : 0 < Real.log X := by linarith
  have hllX_ge : (20 : ℝ) ≤ Real.log (Real.log X) := by
    rw [← Real.log_exp 20]; exact Real.log_le_log (Real.exp_pos 20) hlX_ge
  have hllX0 : 0 < Real.log (Real.log X) := by linarith
  have hT₀_ge : 1 ≤ Real.log X ^ (1 / 15 : ℝ) := Real.one_le_rpow (by linarith) (by positivity)
  have hT1 : 1 ≤ T := le_trans hT₀_ge hT_ge
  have hT0 : 0 < T := by linarith
  -- Auxiliary elementary growth bounds from log X ≥ exp 20
  have hX_ge_100 : (100 : ℝ) ≤ X := le_trans (by linarith) (Real.log_le_self hX0.le)
  have hlX_le_rpow : ∀ α : ℝ, 0 < α → Real.log X ≤ (1 / α) * X ^ α := by
    intro α hα
    have h1 : Real.log X * α ≤ Real.exp (Real.log X * α) := by linarith [Real.add_one_le_exp (Real.log X * α)]
    rw [← Real.rpow_def_of_pos hX0] at h1
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hα]; exact h1
  -- Set up z, A, L, PrimesZ, smoothPart, Asmooth, Dset, EL
  set z : ℝ := Real.exp (Real.sqrt (Real.log X))
  set A : ℝ := Real.exp (Real.log X ^ (3 / 4 : ℝ))
  set L : ℕ := 60 * ⌊Real.log (Real.log X)⌋₊
  set PrimesZ : Finset ℕ := (Finset.Icc 1 ⌊z⌋₊).filter Nat.Prime
  set smoothPart : ℕ → ℕ := fun n => ∏ p ∈ PrimesZ, p ^ (n.factorization p)
  set Asmooth : Finset ℕ := (Finset.Icc 1 ⌊A⌋₊).filter (fun a => ∀ p : ℕ, p.Prime → p ∣ a → p ∈ PrimesZ)
  set Dset : Finset ℕ := (Finset.Icc 0 L).biUnion (fun k => (PrimesZ.powersetCard k).image (fun s => ∏ p ∈ s, p))
  set EL : ℕ → ℂ := fun b =>
    (∑ d ∈ Dset.filter (fun d => d ∣ b), (ArithmeticFunction.moebius d : ℂ)) -
      (if ∀ p ∈ PrimesZ, ¬ p ∣ b then (1 : ℂ) else 0)
  obtain ⟨hRankin, hBonf, hCancel, hHarmA, hHarmD, hCardAD, hProdAD⟩ := hArith X hX14
  -- Set up USet and covering K_U
  set USet : Set ℝ := {t ∈ T₁ | ∀ j ∈ Jset, ¬ isSmall j t}
  have hU_sub : USet ⊆ Set.Icc (-T) T := fun t ht => ⟨by linarith [ht.1.1], ht.1.2⟩
  set N : ℤ := (⌈T⌉₊ : ℤ) + 1
  set K_U : Finset ℤ := (Finset.Icc (-N) N).filter (fun k => ∃ t ∈ USet, (k : ℝ) ≤ t ∧ t ≤ (k : ℝ) + 1)
  have hKU_card : (K_U.card : ℝ) ≤ X ^ (9 / 25 : ℝ) := by
    refine hCover X P₁ Q₁ T hX11 hP01 hlogQ hPQ hQX hT1 hTle (fun _ => 1) (fun _ => by simp) K_U ?_
    intro k hk
    obtain ⟨hkI, t, htU, hlo, hhi⟩ := Finset.mem_filter.1 hk
    have hk_bounds := Finset.mem_Icc.1 hkI
    refine ⟨by omega, by omega, t, hlo, hhi, abs_le.2 (hU_sub htU), fun j hj => ?_⟩
    have hns := htU.2 j hj
    simpa [isSmall] using hns
  have hKU_ne : ∀ k ∈ K_U, ∃ t ∈ USet, (k : ℝ) ≤ t ∧ t ≤ (k : ℝ) + 1 :=
    fun k hk => (Finset.mem_filter.1 hk).2
  have hU_cov : ∀ t ∈ USet, ∃ k ∈ K_U, (k : ℝ) ≤ t ∧ t ≤ (k : ℝ) + 1 := by
    intro t ht
    set k : ℤ := ⌊t⌋
    have hk_le : (k : ℝ) ≤ t := Int.floor_le t
    have hk_lt : t < (k : ℝ) + 1 := Int.lt_floor_add_one t
    have htT := hU_sub ht
    have hk_in : k ∈ K_U := by
      refine Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨?_, ?_⟩, t, ht, hk_le, hk_lt.le⟩
      · have : (-N : ℝ) ≤ (k : ℝ) := by
          have : (T : ℝ) ≤ (⌈T⌉₊ : ℝ) := Nat.le_ceil T
          push_cast [N]; linarith [htT.1]
        exact_mod_cast this
      · have : (k : ℝ) ≤ (N : ℝ) := by
          have : (T : ℝ) ≤ (⌈T⌉₊ : ℝ) := Nat.le_ceil T
          push_cast [N]; linarith [htT.2]
        exact_mod_cast this
    exact ⟨k, hk_in, hk_le, hk_lt.le⟩
  -- Measurability of USet
  have hUS_meas : MeasurableSet USet := by
    have hsm_meas : ∀ j : ℕ, MeasurableSet {t : ℝ | isSmall j t} := by
      intro j
      let Hj := (j : ℝ) ^ 2 * P₁ ^ (1 / 12 : ℝ) / Real.log Q₁ ^ (1 / 3 : ℝ)
      let αj := 1 / 4 - (1 / 12 : ℝ) * (1 + 1 / (2 * (j : ℝ)))
      have heq : {t : ℝ | isSmall j t} =
          ⋂ v ∈ Finset.Icc ⌊Hj * Real.log (Pj j)⌋₊ ⌊Hj * Real.log (Qj j)⌋₊,
            {t : ℝ | ‖∑ p ∈ (Finset.Icc ⌈max (Pj j) (Real.exp ((v : ℝ) / Hj))⌉₊
              ⌊min (Qj j) (Real.exp (((v + 1 : ℕ) : ℝ) / Hj))⌋₊).filter Nat.Prime,
              (p : ℂ) ^ (-(1 + Complex.I * t))‖ ≤ Real.exp (-αj * (v : ℝ) / Hj)} := by
        ext t; simp [isSmall, Hj, αj]
      rw [heq]
      exact Finset.measurableSet_biInter _ fun v _ =>
        measurableSet_le (by
          have := dirpoly_cont_local
            ((Finset.Icc ⌈max (Pj j) (Real.exp ((v : ℝ) / Hj))⌉₊
              ⌊min (Qj j) (Real.exp (((v + 1 : ℕ) : ℝ) / Hj))⌋₊).filter Nat.Prime)
            (fun _ => 1) (fun p hp => (Finset.mem_filter.1 hp).2.pos)
          simpa using this.norm.measurable) measurable_const
    have heq : USet = T₁ ∩ (⋂ j ∈ Jset, ({t | isSmall j t})ᶜ) := by
      ext t; simp [USet]
    rw [heq]
    exact measurableSet_Icc.inter (Finset.measurableSet_biInter _ fun j _ => (hsm_meas j).compl)
  -- Define Scond and A_S = Asmooth ∩ Scond
  set Scond : Set ℕ := {n | ∀ j : ℕ, 1 ≤ j → Qj j ≤ z →
    ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ Pj j ≤ (p : ℝ) ∧ (p : ℝ) ≤ Qj j}
  set AS : Finset ℕ := Asmooth.filter (fun a => a ∈ Scond)
  have hS_iff_Scond : ∀ n ∈ Finset.Icc ⌈X⌉₊ ⌊2 * X⌋₊, n ∈ S ↔ n ∈ Scond := by
    intro n hn
    have hlo : X ≤ (n : ℝ) := Nat.ceil_le.1 (Finset.mem_Icc.1 hn).1
    have hhi : (n : ℝ) ≤ 2 * X := (Nat.le_floor_iff (by linarith)).1 (Finset.mem_Icc.1 hn).2
    simp only [S, Scond, Set.mem_setOf_eq, z]
    tauto
  have hScond_smooth : ∀ n : ℕ, 0 < n → (n ∈ Scond ↔ smoothPart n ∈ Scond) := by
    intro n hn
    obtain ⟨_, ha_dvd, _, hb_rough⟩ := smoothPart_dvd_and_rough (z := z) hn
    constructor
    · intro h j hj hQj
      obtain ⟨p, hpP, hpn, hp1, hp2⟩ := h j hj hQj
      have hp_mem : p ∈ PrimesZ := Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨hpP.one_lt.le,
        (Nat.le_floor_iff (Real.exp_pos _).le).2 (le_trans hp2 hQj)⟩, hpP⟩
      have hpa : p ∣ smoothPart n := by
        have hmul : smoothPart n * (n / smoothPart n) = n := Nat.mul_div_cancel' ha_dvd
        rw [← hmul] at hpn
        exact (hpP.dvd_mul.1 hpn).resolve_right (hb_rough p hp_mem)
      exact ⟨p, hpP, hpa, hp1, hp2⟩
    · intro h j hj hQj
      obtain ⟨p, hpP, hpa, hp1, hp2⟩ := h j hj hQj
      exact ⟨p, hpP, dvd_trans hpa ha_dvd, hp1, hp2⟩
  -- Define F, F_main, F_smooth, F_sieve
  set F : ℝ → ℂ := fun t => ∑ n ∈ Finset.Icc ⌈X⌉₊ ⌊2 * X⌋₊, S.indicator (fun _ => (1 : ℂ)) n * (n : ℂ) ^ (-(1 + Complex.I * t))
  set F_smooth : ℝ → ℂ := fun t =>
    ∑ n ∈ Finset.Icc ⌈X⌉₊ ⌊2 * X⌋₊,
      (if n ∈ S ∧ A < (smoothPart n : ℝ) then (1 : ℂ) else 0) * (n : ℂ) ^ (-(1 + Complex.I * t))
  set F_sieve : ℝ → ℂ := fun t =>
    ∑ a ∈ AS, (a : ℂ) ^ (-(1 + Complex.I * t)) *
      (∑ b ∈ Finset.Icc ⌈X / (a : ℝ)⌉₊ ⌊2 * X / (a : ℝ)⌋₊, EL b * (b : ℂ) ^ (-(1 + Complex.I * t)))
  set F_main : ℝ → ℂ := fun t =>
    ∑ a ∈ AS, (a : ℂ) ^ (-(1 + Complex.I * t)) *
      (∑ d ∈ Dset, (ArithmeticFunction.moebius d : ℂ) * (d : ℂ) ^ (-(1 + Complex.I * t)) *
        (∑ m ∈ Finset.Icc ⌈X / ((a : ℝ) * (d : ℝ))⌉₊ ⌊2 * X / ((a : ℝ) * (d : ℝ))⌋₊,
          (m : ℂ) ^ (-(1 + Complex.I * t))))
  -- Key algebraic identity: F t = F_main t + F_smooth t - F_sieve t
  have hD_pos : ∀ d ∈ Dset, 0 < d := by
    intro d hd
    simp only [Dset, Finset.mem_biUnion, Finset.mem_image, Finset.mem_powersetCard] at hd
    obtain ⟨_, _, s, ⟨hs, _⟩, rfl⟩ := hd
    exact Finset.prod_pos fun p hp => (Finset.mem_filter.1 (hs hp)).2.pos
  have hA_pos : ∀ a ∈ AS, 0 < a := fun a ha =>
    lt_of_lt_of_le Nat.zero_lt_one (Finset.mem_Icc.1 (Finset.mem_filter.1 (Finset.mem_filter.1 ha).1).1).1
  have hF_decomp : ∀ t : ℝ, F t = F_main t + F_smooth t - F_sieve t := by
    intro t
    have hsplit : F t - F_smooth t =
        ∑ n ∈ (Finset.Icc ⌈X⌉₊ ⌊2 * X⌋₊).filter (fun n => n ∈ S ∧ (smoothPart n : ℝ) ≤ A),
          (n : ℂ) ^ (-(1 + Complex.I * t)) := by
      simp only [F, F_smooth, ← Finset.sum_sub_distrib, Finset.sum_filter]
      refine Finset.sum_congr rfl fun n _ => ?_
      by_cases hnS : n ∈ S <;> by_cases hsm : A < (smoothPart n : ℝ) <;>
        simp [Set.indicator, hnS, hsm, not_lt.1, not_le.2]
    have hbij : (∑ n ∈ (Finset.Icc ⌈X⌉₊ ⌊2 * X⌋₊).filter (fun n => n ∈ S ∧ (smoothPart n : ℝ) ≤ A),
          (n : ℂ) ^ (-(1 + Complex.I * t))) =
        ∑ a ∈ AS, (a : ℂ) ^ (-(1 + Complex.I * t)) *
          (∑ b ∈ Finset.Icc ⌈X / (a : ℝ)⌉₊ ⌊2 * X / (a : ℝ)⌋₊,
            (if ∀ p ∈ PrimesZ, ¬ p ∣ b then (1 : ℂ) else 0) * (b : ℂ) ^ (-(1 + Complex.I * t))) := by
      have hmul_sum : ∀ a ∈ AS, (a : ℂ) ^ (-(1 + Complex.I * t)) *
          (∑ b ∈ Finset.Icc ⌈X / (a : ℝ)⌉₊ ⌊2 * X / (a : ℝ)⌋₊,
            (if ∀ p ∈ PrimesZ, ¬ p ∣ b then (1 : ℂ) else 0) * (b : ℂ) ^ (-(1 + Complex.I * t))) =
          ∑ b ∈ (Finset.Icc ⌈X / (a : ℝ)⌉₊ ⌊2 * X / (a : ℝ)⌋₊).filter (fun b => ∀ p ∈ PrimesZ, ¬ p ∣ b),
            ((a * b : ℕ) : ℂ) ^ (-(1 + Complex.I * t)) := by
        intro a ha
        rw [Finset.mul_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl fun b hb => ?_
        split_ifs with hrg
        · rw [one_mul, Nat.cast_mul,
            show (a : ℂ) * (b : ℂ) = ((a : ℝ) : ℂ) * ((b : ℝ) : ℂ) by push_cast; rfl,
            Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg a) (Nat.cast_nonneg b)]
          push_cast; rfl
        · simp
      trans (∑ a ∈ AS, ∑ b ∈ (Finset.Icc ⌈X / (a : ℝ)⌉₊ ⌊2 * X / (a : ℝ)⌋₊).filter (fun b => ∀ p ∈ PrimesZ, ¬ p ∣ b),
          ((a * b : ℕ) : ℂ) ^ (-(1 + Complex.I * t)))
      · have hsig : (∑ a ∈ AS, ∑ b ∈ (Finset.Icc ⌈X / (a : ℝ)⌉₊ ⌊2 * X / (a : ℝ)⌋₊).filter (fun b => ∀ p ∈ PrimesZ, ¬ p ∣ b),
            ((a * b : ℕ) : ℂ) ^ (-(1 + Complex.I * t))) =
            ∑ x ∈ AS.sigma (fun a => (Finset.Icc ⌈X / (a : ℝ)⌉₊ ⌊2 * X / (a : ℝ)⌋₊).filter (fun b => ∀ p ∈ PrimesZ, ¬ p ∣ b)),
              ((x.1 * x.2 : ℕ) : ℂ) ^ (-(1 + Complex.I * t)) :=
          (Finset.sum_sigma AS (fun a => (Finset.Icc ⌈X / (a : ℝ)⌉₊ ⌊2 * X / (a : ℝ)⌋₊).filter (fun b => ∀ p ∈ PrimesZ, ¬ p ∣ b))
            (fun x => ((x.1 * x.2 : ℕ) : ℂ) ^ (-(1 + Complex.I * t)))).symm
        rw [hsig]
        refine Finset.sum_bij (fun n _ => ⟨smoothPart n, n / smoothPart n⟩) ?_ ?_ ?_ ?_
        · intro n hn
          obtain ⟨hnI, hnS, hsm_le⟩ := Finset.mem_filter.1 hn
          have hn_pos : 0 < n := lt_of_lt_of_le (Nat.ceil_pos.2 hX0) (Finset.mem_Icc.1 hnI).1
          obtain ⟨ha_pos, ha_dvd, ha_sm, hb_rg⟩ := smoothPart_dvd_and_rough (z := z) hn_pos
          have ha_mem : smoothPart n ∈ AS := by
            refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨ha_pos,
              (Nat.le_floor_iff (Real.exp_pos _).le).2 hsm_le⟩, ha_sm⟩,
              (hScond_smooth n hn_pos).1 ((hS_iff_Scond n hnI).1 hnS)⟩
          have hb_mem : n / smoothPart n ∈ (Finset.Icc ⌈X / (smoothPart n : ℝ)⌉₊ ⌊2 * X / (smoothPart n : ℝ)⌋₊).filter
              (fun b => ∀ p ∈ PrimesZ, ¬ p ∣ b) := by
            refine Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨?_, ?_⟩, hb_rg⟩
            · have ha0 : (0 : ℝ) < smoothPart n := by exact_mod_cast ha_pos
              rw [Nat.ceil_le, div_le_iff₀ ha0, ← Nat.cast_mul, Nat.div_mul_cancel ha_dvd]
              exact Nat.ceil_le.1 (Finset.mem_Icc.1 hnI).1
            · have ha0 : (0 : ℝ) < smoothPart n := by exact_mod_cast ha_pos
              rw [Nat.le_floor_iff (by positivity), le_div_iff₀ ha0, ← Nat.cast_mul, Nat.div_mul_cancel ha_dvd]
              exact (Nat.le_floor_iff (by linarith)).1 (Finset.mem_Icc.1 hnI).2
          exact Finset.mem_sigma.2 ⟨ha_mem, hb_mem⟩
        · intro n₁ hn₁ n₂ hn₂ heq
          have hn1_pos : 0 < n₁ := lt_of_lt_of_le (Nat.ceil_pos.2 hX0) (Finset.mem_Icc.1 (Finset.mem_filter.1 hn₁).1).1
          have hn2_pos : 0 < n₂ := lt_of_lt_of_le (Nat.ceil_pos.2 hX0) (Finset.mem_Icc.1 (Finset.mem_filter.1 hn₂).1).1
          have hd1 : smoothPart n₁ ∣ n₁ := (smoothPart_dvd_and_rough (z := z) hn1_pos).2.1
          have hd2 : smoothPart n₂ ∣ n₂ := (smoothPart_dvd_and_rough (z := z) hn2_pos).2.1
          have h1 : smoothPart n₁ = smoothPart n₂ := (Sigma.mk.inj heq).1
          have h2 : n₁ / smoothPart n₁ = n₂ / smoothPart n₂ := eq_of_heq (Sigma.mk.inj heq).2
          rw [← Nat.mul_div_cancel' hd1, ← Nat.mul_div_cancel' hd2, h2, h1]
        · intro ⟨a, b⟩ hab
          obtain ⟨ha, hb⟩ := Finset.mem_sigma.1 hab
          have ha_pos : 0 < a := hA_pos a ha
          have ha0 : (0 : ℝ) < a := by exact_mod_cast ha_pos
          have hb_pos : 0 < b := lt_of_lt_of_le (Nat.ceil_pos.2 (div_pos hX0 ha0))
            (Finset.mem_Icc.1 (Finset.mem_filter.1 hb).1).1
          have ha_sm := (Finset.mem_filter.1 (Finset.mem_filter.1 ha).1).2
          have hb_rg := (Finset.mem_filter.1 hb).2
          have hsp : smoothPart (a * b) = a := smoothPart_unique ha_pos hb_pos ha_sm hb_rg
          have hdiv : (a * b) / smoothPart (a * b) = b := by rw [hsp, Nat.mul_div_cancel_left _ ha_pos]
          have hab_lo : X ≤ (a : ℝ) * (b : ℝ) := by
            rw [mul_comm]; exact (div_le_iff₀ ha0).1 (Nat.ceil_le.1 (Finset.mem_Icc.1 (Finset.mem_filter.1 hb).1).1)
          have hab_hi : (a : ℝ) * (b : ℝ) ≤ 2 * X := by
            rw [mul_comm]; exact (le_div_iff₀ ha0).1 ((Nat.le_floor_iff (by positivity)).1 (Finset.mem_Icc.1 (Finset.mem_filter.1 hb).1).2)
          refine ⟨a * b, Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨?_, ?_⟩, ?_, ?_⟩, Sigma.ext hsp (heq_of_eq hdiv)⟩
          · rw [Nat.ceil_le, Nat.cast_mul]; exact hab_lo
          · rw [Nat.le_floor_iff (by linarith), Nat.cast_mul]; exact hab_hi
          · have hab_in : a * b ∈ Finset.Icc ⌈X⌉₊ ⌊2 * X⌋₊ := Finset.mem_Icc.2
              ⟨by rw [Nat.ceil_le, Nat.cast_mul]; exact hab_lo,
               by rw [Nat.le_floor_iff (by linarith), Nat.cast_mul]; exact hab_hi⟩
            rw [hS_iff_Scond _ hab_in, hScond_smooth _ (Nat.mul_pos ha_pos hb_pos), hsp]
            exact (Finset.mem_filter.1 ha).2
          · rw [hsp]
            exact (Nat.le_floor_iff (Real.exp_pos _).le).1 (Finset.mem_Icc.1 (Finset.mem_filter.1 (Finset.mem_filter.1 ha).1).1).2
        · intro n hn
          have hn_pos : 0 < n := lt_of_lt_of_le (Nat.ceil_pos.2 hX0) (Finset.mem_Icc.1 (Finset.mem_filter.1 hn).1).1
          rw [Nat.mul_div_cancel' (smoothPart_dvd_and_rough (z := z) hn_pos).2.1]
      · exact (Finset.sum_congr rfl fun a ha => hmul_sum a ha).symm
    have hsieve_id : ∀ a ∈ AS,
        (∑ b ∈ Finset.Icc ⌈X / (a : ℝ)⌉₊ ⌊2 * X / (a : ℝ)⌋₊,
          (if ∀ p ∈ PrimesZ, ¬ p ∣ b then (1 : ℂ) else 0) * (b : ℂ) ^ (-(1 + Complex.I * t))) +
        (∑ b ∈ Finset.Icc ⌈X / (a : ℝ)⌉₊ ⌊2 * X / (a : ℝ)⌋₊, EL b * (b : ℂ) ^ (-(1 + Complex.I * t))) =
        ∑ d ∈ Dset, (ArithmeticFunction.moebius d : ℂ) * (d : ℂ) ^ (-(1 + Complex.I * t)) *
          (∑ m ∈ Finset.Icc ⌈X / ((a : ℝ) * (d : ℝ))⌉₊ ⌊2 * X / ((a : ℝ) * (d : ℝ))⌋₊,
            (m : ℂ) ^ (-(1 + Complex.I * t))) := by
      intro a ha
      rw [← Finset.sum_add_distrib]
      have hEL_cancel : ∀ b,
          (if ∀ p ∈ PrimesZ, ¬ p ∣ b then (1 : ℂ) else 0) * (b : ℂ) ^ (-(1 + Complex.I * t)) +
            EL b * (b : ℂ) ^ (-(1 + Complex.I * t)) =
          (∑ d ∈ Dset.filter (fun d => d ∣ b), (ArithmeticFunction.moebius d : ℂ)) * (b : ℂ) ^ (-(1 + Complex.I * t)) := by
        intro b; simp only [EL]; ring
      simp_rw [hEL_cancel, Finset.sum_mul, Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun d hd => ?_
      have hd_pos : 0 < d := hD_pos d hd
      have hd0 : (0 : ℝ) < d := by exact_mod_cast hd_pos
      have ha0 : (0 : ℝ) < a := by exact_mod_cast hA_pos a ha
      rw [Finset.mul_sum, ← Finset.sum_filter]
      refine Finset.sum_bij (fun b _ => b / d) ?_ ?_ ?_ ?_
      · intro b hb
        obtain ⟨hbI, hdb⟩ := Finset.mem_filter.1 hb
        refine Finset.mem_Icc.2 ⟨?_, ?_⟩
        · rw [Nat.ceil_le, div_mul_eq_div_div, div_le_iff₀ hd0, ← Nat.cast_mul, Nat.div_mul_cancel hdb]
          exact Nat.ceil_le.1 (Finset.mem_Icc.1 hbI).1
        · rw [Nat.le_floor_iff (by positivity), div_mul_eq_div_div, le_div_iff₀ hd0, ← Nat.cast_mul, Nat.div_mul_cancel hdb]
          exact (Nat.le_floor_iff (by positivity)).1 (Finset.mem_Icc.1 hbI).2
      · intro b₁ hb₁ b₂ hb₂ heq
        have hd1 := (Finset.mem_filter.1 hb₁).2
        have hd2 := (Finset.mem_filter.1 hb₂).2
        rw [← Nat.mul_div_cancel' hd1, ← Nat.mul_div_cancel' hd2, heq]
      · intro m hm
        refine ⟨d * m, Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨?_, ?_⟩, dvd_mul_right d m⟩, Nat.mul_div_cancel_left m hd_pos⟩
        · rw [Nat.ceil_le, Nat.cast_mul, mul_comm (d : ℝ)]
          have := Nat.ceil_le.1 (Finset.mem_Icc.1 hm).1
          rw [div_mul_eq_div_div, div_le_iff₀ hd0] at this; exact this
        · rw [Nat.le_floor_iff (by positivity), Nat.cast_mul, mul_comm (d : ℝ)]
          have := (Nat.le_floor_iff (by positivity)).1 (Finset.mem_Icc.1 hm).2
          rw [div_mul_eq_div_div, le_div_iff₀ hd0] at this; exact this
      · intro b hb
        have hdb := (Finset.mem_filter.1 hb).2
        conv_lhs => rw [← Nat.mul_div_cancel' hdb]
        rw [Nat.cast_mul,
          show (d : ℂ) * ((b / d : ℕ) : ℂ) = ((d : ℝ) : ℂ) * (((b / d : ℕ) : ℝ) : ℂ) by push_cast; rfl,
          Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg d) (Nat.cast_nonneg (b / d))]
        push_cast; ring
    have hcombine : F t - F_smooth t + F_sieve t = F_main t := by
      rw [hsplit, hbij]
      simp only [F_sieve, F_main, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [← mul_add, hsieve_id a ha]
    linear_combination hcombine
  -- Continuity and integrability on USet
  have hF_cont : Continuous F := dirpoly_cont_local _ _ fun n hn =>
    lt_of_lt_of_le (Nat.ceil_pos.2 hX0) (Finset.mem_Icc.1 hn).1
  have hFsmooth_cont : Continuous F_smooth := dirpoly_cont_local _ _ fun n hn =>
    lt_of_lt_of_le (Nat.ceil_pos.2 hX0) (Finset.mem_Icc.1 hn).1
  have hFsieve_cont : Continuous F_sieve := by
    apply continuous_finsetSum; intro a ha
    have ha0 : (0 : ℝ) < a := by exact_mod_cast hA_pos a ha
    have h1 : Continuous (fun t : ℝ => (a : ℂ) ^ (-(1 + Complex.I * t))) := by
      have := dirpoly_cont_local {a} (fun _ => 1) (by simp [hA_pos a ha]); simpa using this
    exact h1.mul (dirpoly_cont_local (Finset.Icc ⌈X / (a : ℝ)⌉₊ ⌊2 * X / (a : ℝ)⌋₊) EL fun b hb =>
      lt_of_lt_of_le (Nat.ceil_pos.2 (div_pos hX0 ha0)) (Finset.mem_Icc.1 hb).1)
  have hFmain_cont : Continuous F_main := by
    apply continuous_finsetSum; intro a ha
    have ha0 : (0 : ℝ) < a := by exact_mod_cast hA_pos a ha
    have h1 : Continuous (fun t : ℝ => (a : ℂ) ^ (-(1 + Complex.I * t))) := by
      have := dirpoly_cont_local {a} (fun _ => 1) (by simp [hA_pos a ha]); simpa using this
    refine h1.mul (continuous_finsetSum _ fun d hd => ?_)
    have hd0 : (0 : ℝ) < d := by exact_mod_cast hD_pos d hd
    have h2 : Continuous (fun t : ℝ => (ArithmeticFunction.moebius d : ℂ) * (d : ℂ) ^ (-(1 + Complex.I * t))) := by
      have := dirpoly_cont_local {d} (fun _ => (ArithmeticFunction.moebius d : ℂ)) (by simp [hD_pos d hd]); simpa using this
    have h3 : Continuous (fun t : ℝ => ∑ m ∈ Finset.Icc ⌈X / ((a : ℝ) * (d : ℝ))⌉₊ ⌊2 * X / ((a : ℝ) * (d : ℝ))⌋₊,
        (m : ℂ) ^ (-(1 + Complex.I * t))) := by
      have := dirpoly_cont_local (Finset.Icc ⌈X / ((a : ℝ) * (d : ℝ))⌉₊ ⌊2 * X / ((a : ℝ) * (d : ℝ))⌋₊) (fun _ => 1)
        fun m hm => lt_of_lt_of_le (Nat.ceil_pos.2 (div_pos hX0 (mul_pos ha0 hd0))) (Finset.mem_Icc.1 hm).1
      simpa using this
    exact h2.mul h3
  have hsplit3 : ∫ t in USet, ‖F t‖ ^ 2 ≤
      (3 * ∫ t in USet, ‖F_main t‖ ^ 2) + (3 * ∫ t in USet, ‖F_smooth t‖ ^ 2) + (3 * ∫ t in USet, ‖F_sieve t‖ ^ 2) := by
    have hI_F : IntegrableOn (fun t => ‖F t‖ ^ 2) USet volume :=
      (hF_cont.norm.pow 2).continuousOn.integrableOn_Icc.mono_set hU_sub
    have hI_M : IntegrableOn (fun t => ‖F_main t‖ ^ 2) USet volume :=
      (hFmain_cont.norm.pow 2).continuousOn.integrableOn_Icc.mono_set hU_sub
    have hI_Sm : IntegrableOn (fun t => ‖F_smooth t‖ ^ 2) USet volume :=
      (hFsmooth_cont.norm.pow 2).continuousOn.integrableOn_Icc.mono_set hU_sub
    have hI_Si : IntegrableOn (fun t => ‖F_sieve t‖ ^ 2) USet volume :=
      (hFsieve_cont.norm.pow 2).continuousOn.integrableOn_Icc.mono_set hU_sub
    have hpt : ∀ t, ‖F t‖ ^ 2 ≤ 3 * ‖F_main t‖ ^ 2 + 3 * ‖F_smooth t‖ ^ 2 + 3 * ‖F_sieve t‖ ^ 2 := by
      intro t
      have h1 : ‖F t‖ ≤ ‖F_main t‖ + ‖F_smooth t‖ + ‖F_sieve t‖ := by
        rw [hF_decomp t]
        exact (norm_sub_le _ _).trans (by linarith [norm_add_le (F_main t) (F_smooth t)])
      nlinarith [sq_nonneg (‖F_main t‖ - ‖F_smooth t‖), sq_nonneg (‖F_main t‖ - ‖F_sieve t‖),
        sq_nonneg (‖F_smooth t‖ - ‖F_sieve t‖), norm_nonneg (F t),
        norm_nonneg (F_main t), norm_nonneg (F_smooth t), norm_nonneg (F_sieve t)]
    have hI1 : IntegrableOn (fun t => 3 * ‖F_main t‖ ^ 2) USet volume := hI_M.const_mul 3
    have hI2 : IntegrableOn (fun t => 3 * ‖F_smooth t‖ ^ 2) USet volume := hI_Sm.const_mul 3
    have hI3 : IntegrableOn (fun t => 3 * ‖F_sieve t‖ ^ 2) USet volume := hI_Si.const_mul 3
    have hI12 : IntegrableOn (fun t => 3 * ‖F_main t‖ ^ 2 + 3 * ‖F_smooth t‖ ^ 2) USet volume := hI1.add hI2
    have hI123 : IntegrableOn (fun t => 3 * ‖F_main t‖ ^ 2 + 3 * ‖F_smooth t‖ ^ 2 + 3 * ‖F_sieve t‖ ^ 2) USet volume := hI12.add hI3
    calc ∫ t in USet, ‖F t‖ ^ 2
        ≤ ∫ t in USet, (3 * ‖F_main t‖ ^ 2 + 3 * ‖F_smooth t‖ ^ 2 + 3 * ‖F_sieve t‖ ^ 2) :=
          MeasureTheory.setIntegral_mono_on hI_F hI123 hUS_meas (fun t _ => hpt t)
      _ = (3 * ∫ t in USet, ‖F_main t‖ ^ 2) + (3 * ∫ t in USet, ‖F_smooth t‖ ^ 2) + (3 * ∫ t in USet, ‖F_sieve t‖ ^ 2) := by
          rw [MeasureTheory.integral_add hI12 hI3, MeasureTheory.integral_add hI1 hI2,
            MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
  -- Bound 1: ∫_{USet} ‖F_smooth t‖^2 ≤ 2 * C₂ * C₄ / (log X)^(1/50)
  have hX_div_QU_le_X : X / Real.exp (Real.log X / Real.log (Real.log X)) ≤ X :=
    div_le_self hX0.le (Real.one_le_exp (by positivity))
  have hSmooth_bd : ∫ t in USet, ‖F_smooth t‖ ^ 2 ≤ 2 * C₂ * C₄ / Real.log X ^ (1 / 50 : ℝ) := by
    have h1 := integral_le_of_covering_hm (T := T) (X := X) (M := X) (C₂ := C₂) hX0 hU_sub hKU_card hKU_ne hU_cov
      (fun n => if n ∈ S ∧ A < (smoothPart n : ℝ) then (1 : ℂ) else 0)
      (fun τ hτb hτs hτc => hHM X T X hX12 hT1 hTle hX_div_QU_le_X le_rfl _ τ hτb hτs hτc)
    have hsum_le : (1 / X) * ∑ n ∈ Finset.Icc ⌈X⌉₊ ⌊2 * X⌋₊,
        ‖if n ∈ S ∧ A < (smoothPart n : ℝ) then (1 : ℂ) else 0‖ ^ 2 ≤ C₄ / Real.log X ^ (1 / 50 : ℝ) := by
      have hcard : ∑ n ∈ Finset.Icc ⌈X⌉₊ ⌊2 * X⌋₊,
          ‖if n ∈ S ∧ A < (smoothPart n : ℝ) then (1 : ℂ) else 0‖ ^ 2 ≤
          (((Finset.Icc ⌈X⌉₊ ⌊2 * X⌋₊).filter (fun n => A < (smoothPart n : ℝ))).card : ℝ) := by
        rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
        refine Finset.sum_le_sum fun n _ => ?_
        by_cases hA : A < (smoothPart n : ℝ) <;> by_cases hS : n ∈ S <;> simp [hA, hS]
      calc (1 / X) * _ ≤ (1 / X) * (((Finset.Icc ⌈X⌉₊ ⌊2 * X⌋₊).filter (fun n => A < (smoothPart n : ℝ))).card : ℝ) :=
            mul_le_mul_of_nonneg_left hcard (by positivity)
        _ = (((Finset.Icc ⌈X⌉₊ ⌊2 * X⌋₊).filter (fun n => A < (smoothPart n : ℝ))).card : ℝ) / X := by ring
        _ ≤ C₄ / Real.log X ^ (1 / 50 : ℝ) := hRankin
    calc ∫ t in USet, ‖F_smooth t‖ ^ 2
        ≤ 2 * C₂ * ((1 / X) * ∑ n ∈ Finset.Icc ⌈X⌉₊ ⌊2 * X⌋₊,
            ‖if n ∈ S ∧ A < (smoothPart n : ℝ) then (1 : ℂ) else 0‖ ^ 2) := h1
      _ ≤ 2 * C₂ * (C₄ / Real.log X ^ (1 / 50 : ℝ)) := mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = 2 * C₂ * C₄ / Real.log X ^ (1 / 50 : ℝ) := by ring
  -- Bound 2: ∫_{USet} ‖F_sieve t‖^2 ≤ 2 * C₂ * C₄^3 / (log X)^(1/50)
  have hA_le_QU : A ≤ Real.exp (Real.log X / Real.log (Real.log X)) := by
    apply Real.exp_le_exp.2
    rw [le_div_iff₀ hllX0]
    have hll_le' : Real.log (Real.log X) ≤ Real.log X ^ (1 / 4 : ℝ) := by
      have h1 : (1 / 8 : ℝ) * Real.log (Real.log X) ≤ Real.exp ((1 / 8 : ℝ) * Real.log (Real.log X)) := by
        linarith [Real.add_one_le_exp ((1 / 8 : ℝ) * Real.log (Real.log X))]
      rw [mul_comm (1 / 8 : ℝ), ← Real.rpow_def_of_pos hlX0] at h1
      have h8 : (8 : ℝ) ≤ Real.log X ^ (1 / 8 : ℝ) := by
        have h256 : (8 : ℝ) ^ 8 ≤ Real.log X := by
          have he2 : (3 : ℝ) ^ 16 ≤ Real.exp 20 := by
            have he25 : (2.5 : ℝ) ≤ Real.exp 1 := by
              have := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 4
              norm_num [Finset.sum_range_succ, Nat.factorial] at this; linarith
            -- 2.5^20 > 9 * 10^7 > 8^8 = 16777216
            have hpow : (2.5 : ℝ) ^ 20 ≤ (Real.exp 1) ^ 20 := pow_le_pow_left₀ (by norm_num) he25 20
            rw [← Real.exp_nat_mul] at hpow; norm_num at hpow; linarith
          linarith
        calc (8 : ℝ) = ((8 : ℝ) ^ 8) ^ (1 / 8 : ℝ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
          _ ≤ Real.log X ^ (1 / 8 : ℝ) := Real.rpow_le_rpow (by norm_num) h256 (by norm_num)
      have hmul : Real.log X ^ (1 / 8 : ℝ) * Real.log X ^ (1 / 8 : ℝ) = Real.log X ^ (1 / 4 : ℝ) := by
        rw [← Real.rpow_add hlX0]; norm_num
      nlinarith [Real.rpow_nonneg hlX0.le (1 / 8 : ℝ)]
    calc Real.log X ^ (3 / 4 : ℝ) * Real.log (Real.log X)
        ≤ Real.log X ^ (3 / 4 : ℝ) * Real.log X ^ (1 / 4 : ℝ) :=
          mul_le_mul_of_nonneg_left hll_le' (Real.rpow_nonneg hlX0.le _)
      _ = Real.log X ^ (1 : ℝ) := by rw [← Real.rpow_add hlX0]; norm_num
      _ = Real.log X := Real.rpow_one _
  have hSieve_bd : ∫ t in USet, ‖F_sieve t‖ ^ 2 ≤ 2 * C₂ * C₄ ^ 3 / Real.log X ^ (1 / 50 : ℝ) := by
    set Ga : ℕ → ℝ → ℂ := fun a t =>
      ∑ b ∈ Finset.Icc ⌈X / (a : ℝ)⌉₊ ⌊2 * X / (a : ℝ)⌋₊, EL b * (b : ℂ) ^ (-(1 + Complex.I * t))
    have hpt_cs : ∀ t : ℝ, ‖F_sieve t‖ ^ 2 ≤
        (∑ a ∈ AS, (1 : ℝ) / (a : ℝ)) * (∑ a ∈ AS, (1 / (a : ℝ)) * ‖Ga a t‖ ^ 2) := by
      intro t
      have h1 : ‖F_sieve t‖ ≤ ∑ a ∈ AS, (1 / (a : ℝ)) * ‖Ga a t‖ := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a ha => ?_)
        rw [norm_mul]
        have ha0 : (0 : ℝ) < a := by exact_mod_cast hA_pos a ha
        have hna : ‖(a : ℂ) ^ (-(1 + Complex.I * t))‖ = 1 / (a : ℝ) := by
          rw [show (a : ℂ) = ((a : ℝ) : ℂ) from by push_cast; rfl, Complex.norm_cpow_eq_rpow_re_of_pos ha0]
          simp [Real.rpow_neg_one, one_div]
        rw [hna]
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq AS
        (fun a => Real.sqrt (1 / (a : ℝ))) (fun a => Real.sqrt (1 / (a : ℝ)) * ‖Ga a t‖)
      have hsq1 : ∑ a ∈ AS, Real.sqrt (1 / (a : ℝ)) ^ 2 = ∑ a ∈ AS, (1 : ℝ) / (a : ℝ) :=
        Finset.sum_congr rfl fun a ha => Real.sq_sqrt (by positivity)
      have hsq2 : ∑ a ∈ AS, (Real.sqrt (1 / (a : ℝ)) * ‖Ga a t‖) ^ 2 = ∑ a ∈ AS, (1 / (a : ℝ)) * ‖Ga a t‖ ^ 2 :=
        Finset.sum_congr rfl fun a ha => by rw [mul_pow, Real.sq_sqrt (by positivity)]
      have hlhs : ∑ a ∈ AS, Real.sqrt (1 / (a : ℝ)) * (Real.sqrt (1 / (a : ℝ)) * ‖Ga a t‖) =
          ∑ a ∈ AS, (1 / (a : ℝ)) * ‖Ga a t‖ :=
        Finset.sum_congr rfl fun a ha => by rw [← mul_assoc, Real.mul_self_sqrt (by positivity)]
      rw [hlhs, hsq1, hsq2] at hcs
      exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans hcs
    have hGa_int : ∀ a ∈ AS, IntegrableOn (fun t => (1 / (a : ℝ)) * ‖Ga a t‖ ^ 2) USet volume := by
      intro a ha
      have ha0 : (0 : ℝ) < a := by exact_mod_cast hA_pos a ha
      have hcont := dirpoly_cont_local (Finset.Icc ⌈X / (a : ℝ)⌉₊ ⌊2 * X / (a : ℝ)⌋₊) EL fun b hb =>
        lt_of_lt_of_le (Nat.ceil_pos.2 (div_pos hX0 ha0)) (Finset.mem_Icc.1 hb).1
      exact ((hcont.norm.pow 2).continuousOn.integrableOn_Icc.mono_set hU_sub).const_mul (1 / (a : ℝ))
    have hint_cs : ∫ t in USet, ‖F_sieve t‖ ^ 2 ≤
        (∑ a ∈ AS, (1 : ℝ) / (a : ℝ)) * (∑ a ∈ AS, (1 / (a : ℝ)) * ∫ t in USet, ‖Ga a t‖ ^ 2) := by
      have hI_Si : IntegrableOn (fun t => ‖F_sieve t‖ ^ 2) USet volume :=
        (hFsieve_cont.norm.pow 2).continuousOn.integrableOn_Icc.mono_set hU_sub
      have hI_R : IntegrableOn (fun t => (∑ a ∈ AS, (1 : ℝ) / (a : ℝ)) * ∑ a ∈ AS, (1 / (a : ℝ)) * ‖Ga a t‖ ^ 2) USet volume :=
        (MeasureTheory.integrable_finsetSum AS hGa_int).const_mul _
      calc ∫ t in USet, ‖F_sieve t‖ ^ 2
          ≤ ∫ t in USet, (∑ a ∈ AS, (1 : ℝ) / (a : ℝ)) * ∑ a ∈ AS, (1 / (a : ℝ)) * ‖Ga a t‖ ^ 2 :=
            MeasureTheory.setIntegral_mono_on hI_Si hI_R hUS_meas (fun t _ => hpt_cs t)
        _ = (∑ a ∈ AS, (1 : ℝ) / (a : ℝ)) * ∑ a ∈ AS, (1 / (a : ℝ)) * ∫ t in USet, ‖Ga a t‖ ^ 2 := by
            rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_finsetSum AS hGa_int]
            congr 1; refine Finset.sum_congr rfl fun a ha => ?_
            rw [MeasureTheory.integral_const_mul]
    have hGa_bd : ∀ a ∈ AS, ∫ t in USet, ‖Ga a t‖ ^ 2 ≤ 2 * C₂ * C₄ / Real.log X ^ (10 : ℕ) := by
      intro a ha
      have ha_pos : 0 < a := hA_pos a ha
      have ha0 : (0 : ℝ) < a := by exact_mod_cast ha_pos
      have ha_ge1 : (1 : ℝ) ≤ a := by exact_mod_cast ha_pos
      have ha_leA : (a : ℝ) ≤ A :=
        (Nat.le_floor_iff (Real.exp_pos _).le).1 (Finset.mem_Icc.1 (Finset.mem_filter.1 (Finset.mem_filter.1 ha).1).1).2
      have hM_lo1 : X / A ≤ X / (a : ℝ) := div_le_div_of_nonneg_left hX0.le ha0 ha_leA
      have hM_lo2 : X / Real.exp (Real.log X / Real.log (Real.log X)) ≤ X / (a : ℝ) :=
        le_trans (div_le_div_of_nonneg_left hX0.le (Real.exp_pos _) hA_le_QU) hM_lo1
      have hM_hi : X / (a : ℝ) ≤ X := div_le_self hX0.le ha_ge1
      have h1 := integral_le_of_covering_hm (T := T) (X := X) (M := X / (a : ℝ)) (C₂ := C₂) (by positivity)
        hU_sub hKU_card hKU_ne hU_cov EL
        (fun τ hτb hτs hτc => hHM X T (X / (a : ℝ)) hX12 hT1 hTle hM_lo2 hM_hi EL τ hτb hτs hτc)
      have h2 := hBonf (X / (a : ℝ)) hM_lo1 hM_hi
      have h2Xa : 2 * X / (a : ℝ) = 2 * (X / (a : ℝ)) := by ring
      calc ∫ t in USet, ‖Ga a t‖ ^ 2
          ≤ 2 * C₂ * ((1 / (X / (a : ℝ))) * ∑ b ∈ Finset.Icc ⌈X / (a : ℝ)⌉₊ ⌊2 * X / (a : ℝ)⌋₊, ‖EL b‖ ^ 2) := by
            simp only [Ga, h2Xa]; exact h1
        _ ≤ 2 * C₂ * (C₄ / Real.log X ^ (10 : ℕ)) := mul_le_mul_of_nonneg_left (by simp only [h2Xa]; exact h2) (by positivity)
        _ = 2 * C₂ * C₄ / Real.log X ^ (10 : ℕ) := by ring
    have hAS_le : ∑ a ∈ AS, (1 : ℝ) / (a : ℝ) ≤ C₄ * Real.log X :=
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity).trans hHarmA
    have hlog_pow : Real.log X ^ 2 / Real.log X ^ (10 : ℕ) ≤ 1 / Real.log X ^ (1 / 50 : ℝ) := by
      have h1 : Real.log X ^ (1 / 50 : ℝ) ≤ Real.log X ^ (8 : ℕ) := by
        rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
      calc Real.log X ^ 2 * Real.log X ^ (1 / 50 : ℝ)
          ≤ Real.log X ^ 2 * Real.log X ^ (8 : ℕ) := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = Real.log X ^ (10 : ℕ) := by ring
    calc ∫ t in USet, ‖F_sieve t‖ ^ 2
        ≤ (∑ a ∈ AS, (1 : ℝ) / (a : ℝ)) * (∑ a ∈ AS, (1 / (a : ℝ)) * (2 * C₂ * C₄ / Real.log X ^ (10 : ℕ))) :=
          hint_cs.trans (mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun a ha => mul_le_mul_of_nonneg_left (hGa_bd a ha) (by positivity))
            (Finset.sum_nonneg fun _ _ => by positivity))
      _ = (∑ a ∈ AS, (1 : ℝ) / (a : ℝ)) ^ 2 * (2 * C₂ * C₄ / Real.log X ^ (10 : ℕ)) := by
          rw [← Finset.sum_mul]; ring
      _ ≤ (C₄ * Real.log X) ^ 2 * (2 * C₂ * C₄ / Real.log X ^ (10 : ℕ)) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) hAS_le 2) (by positivity)
      _ = 2 * C₂ * C₄ ^ 3 * (Real.log X ^ 2 / Real.log X ^ (10 : ℕ)) := by ring
      _ ≤ 2 * C₂ * C₄ ^ 3 * (1 / Real.log X ^ (1 / 50 : ℝ)) := mul_le_mul_of_nonneg_left hlog_pow (by positivity)
      _ = 2 * C₂ * C₄ ^ 3 / Real.log X ^ (1 / 50 : ℝ) := by ring
  -- Bound 3: ∫_{USet} ‖F_main t‖^2 by splitting at T_mid = X^(9/20)
  set Tmid : ℝ := X ^ (9 / 20 : ℝ)
  set U_lo : Set ℝ := USet ∩ Set.Iic Tmid
  set U_hi : Set ℝ := USet ∩ Set.Ioi Tmid
  have hMain_split : ∫ t in USet, ‖F_main t‖ ^ 2 =
      (∫ t in U_lo, ‖F_main t‖ ^ 2) + (∫ t in U_hi, ‖F_main t‖ ^ 2) := by
    have hun : USet = U_lo ∪ U_hi := by
      ext t; simp only [U_lo, U_hi, Set.mem_union, Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioi]
      exact ⟨fun ht => (le_or_gt t Tmid).imp (fun h => ⟨ht, h⟩) (fun h => ⟨ht, h⟩), fun h => h.elim And.left And.left⟩
    have hdisj : Disjoint U_lo U_hi := Set.disjoint_left.2 fun _ h1 h2 =>
      not_lt_of_ge (Set.mem_Iic.1 h1.2) (Set.mem_Ioi.1 h2.2)
    have hI_M : IntegrableOn (fun t => ‖F_main t‖ ^ 2) USet volume :=
      (hFmain_cont.norm.pow 2).continuousOn.integrableOn_Icc.mono_set hU_sub
    conv_lhs => rw [hun]
    exact MeasureTheory.setIntegral_union hdisj (hUS_meas.inter measurableSet_Ioi)
      (hI_M.mono_set Set.inter_subset_left) (hI_M.mono_set Set.inter_subset_left)
  -- Helper: M_{a,d} ≥ X^(99/100) ≥ 2 for all a ∈ AS, d ∈ Dset
  have hMad_ge : ∀ a ∈ AS, ∀ d ∈ Dset, X ^ (99 / 100 : ℝ) ≤ X / ((a : ℝ) * (d : ℝ)) := by
    intro a ha d hd
    have ha0 : (0 : ℝ) < a := by exact_mod_cast hA_pos a ha
    have hd0 : (0 : ℝ) < d := by exact_mod_cast hD_pos d hd
    have hprod := hProdAD a (Finset.mem_filter.1 ha).1 d hd
    calc X ^ (99 / 100 : ℝ) = X / X ^ (1 / 100 : ℝ) := by
          rw [eq_div_iff (Real.rpow_pos_of_pos hX0 _).ne', ← Real.rpow_add hX0]; norm_num
      _ ≤ X / ((a : ℝ) * (d : ℝ)) := div_le_div_of_nonneg_left hX0.le (by positivity) hprod
  have hX99_ge2 : (2 : ℝ) ≤ X ^ (99 / 100 : ℝ) := by
    have : (2 : ℝ) ^ 2 ≤ X := by linarith
    calc (2 : ℝ) ≤ X ^ (1 / 2 : ℝ) := by
          have := Real.rpow_le_rpow (by norm_num) this (by norm_num : (0 : ℝ) ≤ 1 / 2)
          rwa [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), show ((2 : ℕ) : ℝ) * (1 / 2) = 1 by norm_num, Real.rpow_one] at this
      _ ≤ X ^ (99 / 100 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  -- Helper: pointwise bound on U_lo using Euler-Maclaurin (H3.1) + Euler-product cancellation (H4.3)
  have hMain_lo_pt : ∀ t ∈ U_lo, ‖F_main t‖ ≤ 2 * C₄ / t + 2 * C₃ * X ^ (-(54 / 100 : ℝ)) := by
    intro t ht
    have ht1 : 1 ≤ t := le_trans hT₀_ge ht.1.1.1
    have ht0 : 0 < t := by linarith
    have ht_hi : t ≤ Tmid := ht.2
    -- Split F_main t into oscillatory main term + EM error
    set Osc : ℂ := (((2 * X : ℂ) ^ (-(Complex.I * t)) - (X : ℂ) ^ (-(Complex.I * t))) / (-(Complex.I * t))) *
      ((∑ a ∈ AS, (1 : ℂ) / (a : ℂ)) * (∑ d ∈ Dset, (ArithmeticFunction.moebius d : ℂ) / (d : ℂ)))
    have hosc_eq : Osc = ∑ a ∈ AS, (a : ℂ) ^ (-(1 + Complex.I * t)) *
        (∑ d ∈ Dset, (ArithmeticFunction.moebius d : ℂ) * (d : ℂ) ^ (-(1 + Complex.I * t)) *
          (((2 * (X / ((a : ℝ) * (d : ℝ))) : ℂ) ^ (-(Complex.I * t)) -
            ((X / ((a : ℝ) * (d : ℝ)) : ℝ) : ℂ) ^ (-(Complex.I * t))) / (-(Complex.I * t)))) := by
      simp only [Osc]
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun d hd => ?_
      have ha0 : (0 : ℝ) < a := by exact_mod_cast hA_pos a ha
      have hd0 : (0 : ℝ) < d := by exact_mod_cast hD_pos d hd
      have had0 : (0 : ℝ) < (a : ℝ) * (d : ℝ) := mul_pos ha0 hd0
      have hcpow_cancel : ∀ Y : ℝ, 0 < Y →
          (a : ℂ) ^ (-(1 + Complex.I * t)) * ((d : ℂ) ^ (-(1 + Complex.I * t)) *
            ((Y / ((a : ℝ) * (d : ℝ)) : ℝ) : ℂ) ^ (-(Complex.I * t))) =
          (1 / (a : ℂ)) * (1 / (d : ℂ)) * (Y : ℂ) ^ (-(Complex.I * t)) := by
        intro Y hY
        have h1 : (a : ℂ) ^ (-(1 + Complex.I * t)) = (1 / (a : ℂ)) * (a : ℂ) ^ (-(Complex.I * t)) := by
          rw [neg_add, Complex.cpow_add _ _ (by exact_mod_cast ha0.ne'), Complex.cpow_neg_one, one_div]
        have h2 : (d : ℂ) ^ (-(1 + Complex.I * t)) = (1 / (d : ℂ)) * (d : ℂ) ^ (-(Complex.I * t)) := by
          rw [neg_add, Complex.cpow_add _ _ (by exact_mod_cast hd0.ne'), Complex.cpow_neg_one, one_div]
        have h3 : ((Y / ((a : ℝ) * (d : ℝ)) : ℝ) : ℂ) ^ (-(Complex.I * t)) =
            (Y : ℂ) ^ (-(Complex.I * t)) * ((a : ℂ) ^ (Complex.I * t) * (d : ℂ) ^ (Complex.I * t)) := by
          have hYad : 0 < Y / ((a : ℝ) * (d : ℝ)) := div_pos hY had0
          rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hYad.ne'),
            ← Complex.ofReal_log hYad.le, Real.log_div hY.ne' had0.ne',
            Real.log_mul ha0.ne' hd0.ne', Complex.ofReal_sub, Complex.ofReal_add,
            Complex.ofReal_log hY.le, Complex.ofReal_log ha0.le, Complex.ofReal_log hd0.le,
            Complex.ofReal_natCast, Complex.ofReal_natCast]
          have hlog : (Complex.log (Y : ℂ) - (Complex.log (a : ℂ) + Complex.log (d : ℂ))) * -(Complex.I * t) =
              Complex.log (Y : ℂ) * -(Complex.I * t) +
              (Complex.log (a : ℂ) * (Complex.I * t) + Complex.log (d : ℂ) * (Complex.I * t)) := by ring
          rw [hlog, Complex.exp_add, Complex.exp_add,
            ← Complex.cpow_def_of_ne_zero (by exact_mod_cast hY.ne'),
            ← Complex.cpow_def_of_ne_zero (by exact_mod_cast ha0.ne'),
            ← Complex.cpow_def_of_ne_zero (by exact_mod_cast hd0.ne')]
        have ha_inv : (a : ℂ) ^ (-(Complex.I * t)) * (a : ℂ) ^ (Complex.I * t) = 1 := by
          rw [← Complex.cpow_add _ _ (by exact_mod_cast ha0.ne'), neg_add_cancel, Complex.cpow_zero]
        have hd_inv : (d : ℂ) ^ (-(Complex.I * t)) * (d : ℂ) ^ (Complex.I * t) = 1 := by
          rw [← Complex.cpow_add _ _ (by exact_mod_cast hd0.ne'), neg_add_cancel, Complex.cpow_zero]
        rw [h1, h2, h3]
        calc (1 / (a : ℂ)) * (a : ℂ) ^ (-(Complex.I * t)) *
              ((1 / (d : ℂ)) * (d : ℂ) ^ (-(Complex.I * t)) *
                ((Y : ℂ) ^ (-(Complex.I * t)) * ((a : ℂ) ^ (Complex.I * t) * (d : ℂ) ^ (Complex.I * t))))
            = (1 / (a : ℂ)) * (1 / (d : ℂ)) * (Y : ℂ) ^ (-(Complex.I * t)) *
              ((a : ℂ) ^ (-(Complex.I * t)) * (a : ℂ) ^ (Complex.I * t)) *
              ((d : ℂ) ^ (-(Complex.I * t)) * (d : ℂ) ^ (Complex.I * t)) := by ring
          _ = (1 / (a : ℂ)) * (1 / (d : ℂ)) * (Y : ℂ) ^ (-(Complex.I * t)) := by rw [ha_inv, hd_inv]; ring
      have hc1 := hcpow_cancel (2 * X) (by linarith)
      have hc2 := hcpow_cancel X hX0
      have h2X : (2 * (X / ((a : ℝ) * (d : ℝ))) : ℂ) = (((2 * X) / ((a : ℝ) * (d : ℝ)) : ℝ) : ℂ) := by
        push_cast; ring
      rw [h2X, sub_div, sub_div, mul_sub, mul_sub, sub_mul]
      -- Simplify both terms using hc1 and hc2
      have t1 : (a : ℂ) ^ (-(1 + Complex.I * t)) * ((ArithmeticFunction.moebius d : ℂ) * (d : ℂ) ^ (-(1 + Complex.I * t)) *
          ((((2 * X) / ((a : ℝ) * (d : ℝ)) : ℝ) : ℂ) ^ (-(Complex.I * t)) / -(Complex.I * t))) =
          ((2 * X : ℂ) ^ (-(Complex.I * t)) / -(Complex.I * t)) * ((1 / (a : ℂ)) * ((ArithmeticFunction.moebius d : ℂ) / (d : ℂ))) := by
        calc _ = (ArithmeticFunction.moebius d : ℂ) / -(Complex.I * t) *
              ((a : ℂ) ^ (-(1 + Complex.I * t)) * ((d : ℂ) ^ (-(1 + Complex.I * t)) *
                ((((2 * X) / ((a : ℝ) * (d : ℝ)) : ℝ) : ℂ) ^ (-(Complex.I * t))))) := by ring
          _ = (ArithmeticFunction.moebius d : ℂ) / -(Complex.I * t) *
              ((1 / (a : ℂ)) * (1 / (d : ℂ)) * ((2 * X : ℝ) : ℂ) ^ (-(Complex.I * t))) := by rw [hc1]
          _ = _ := by push_cast; ring
      have t2 : (a : ℂ) ^ (-(1 + Complex.I * t)) * ((ArithmeticFunction.moebius d : ℂ) * (d : ℂ) ^ (-(1 + Complex.I * t)) *
          (((X / ((a : ℝ) * (d : ℝ)) : ℝ) : ℂ) ^ (-(Complex.I * t)) / -(Complex.I * t))) =
          ((X : ℂ) ^ (-(Complex.I * t)) / -(Complex.I * t)) * ((1 / (a : ℂ)) * ((ArithmeticFunction.moebius d : ℂ) / (d : ℂ))) := by
        calc _ = (ArithmeticFunction.moebius d : ℂ) / -(Complex.I * t) *
              ((a : ℂ) ^ (-(1 + Complex.I * t)) * ((d : ℂ) ^ (-(1 + Complex.I * t)) *
                (((X / ((a : ℝ) * (d : ℝ)) : ℝ) : ℂ) ^ (-(Complex.I * t))))) := by ring
          _ = (ArithmeticFunction.moebius d : ℂ) / -(Complex.I * t) *
              ((1 / (a : ℂ)) * (1 / (d : ℂ)) * (X : ℂ) ^ (-(Complex.I * t))) := by rw [hc2]
          _ = _ := by ring
      rw [t1, t2]
    have hOsc_norm : ‖Osc‖ ≤ 2 * C₄ / t := by
      simp only [Osc, norm_mul, norm_div]
      have hnum : ‖(2 * X : ℂ) ^ (-(Complex.I * t)) - (X : ℂ) ^ (-(Complex.I * t))‖ ≤ 2 := by
        have h1 : ‖(2 * X : ℂ) ^ (-(Complex.I * t))‖ = 1 := by
          rw [show (2 * X : ℂ) = ((2 * X : ℝ) : ℂ) by push_cast; rfl,
            Complex.norm_cpow_eq_rpow_re_of_pos (by linarith)]; simp
        have h2 : ‖(X : ℂ) ^ (-(Complex.I * t))‖ = 1 := by
          rw [Complex.norm_cpow_eq_rpow_re_of_pos hX0]; simp
        exact (norm_sub_le _ _).trans (by linarith)
      have hden : ‖-(Complex.I * (t : ℂ))‖ = t := by
        rw [norm_neg, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg ht0.le]
      have hAS_norm : ‖∑ a ∈ AS, (1 : ℂ) / (a : ℂ)‖ = ∑ a ∈ AS, (1 : ℝ) / (a : ℝ) := by
        have : (∑ a ∈ AS, (1 : ℂ) / (a : ℂ)) = ((∑ a ∈ AS, (1 : ℝ) / (a : ℝ) : ℝ) : ℂ) := by push_cast; rfl
        rw [this, Complex.norm_real, Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => by positivity)]
      have hD_norm : ‖∑ d ∈ Dset, (ArithmeticFunction.moebius d : ℂ) / (d : ℂ)‖ =
          |∑ d ∈ Dset, (ArithmeticFunction.moebius d : ℝ) / (d : ℝ)| := by
        have : (∑ d ∈ Dset, (ArithmeticFunction.moebius d : ℂ) / (d : ℂ)) =
            ((∑ d ∈ Dset, (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) : ℝ) : ℂ) := by push_cast; rfl
        rw [this, Complex.norm_real, Real.norm_eq_abs]
      have hprod_le : (∑ a ∈ AS, (1 : ℝ) / (a : ℝ)) * |∑ d ∈ Dset, (ArithmeticFunction.moebius d : ℝ) / (d : ℝ)| ≤ C₄ :=
        (mul_le_mul_of_nonneg_right
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity)
          (abs_nonneg _)).trans hCancel
      rw [hden, hAS_norm, hD_norm]
      calc (‖(2 * X : ℂ) ^ (-(Complex.I * t)) - (X : ℂ) ^ (-(Complex.I * t))‖ / t) *
            ((∑ a ∈ AS, (1 : ℝ) / (a : ℝ)) * |∑ d ∈ Dset, (ArithmeticFunction.moebius d : ℝ) / (d : ℝ)|)
          ≤ (2 / t) * C₄ := mul_le_mul (div_le_div_of_nonneg_right hnum ht0.le) hprod_le (by positivity) (by positivity)
        _ = 2 * C₄ / t := by ring
    have hDiff_norm : ‖F_main t - Osc‖ ≤ 2 * C₃ * X ^ (-(54 / 100 : ℝ)) := by
      rw [hosc_eq]
      simp only [F_main, ← Finset.sum_sub_distrib]
      calc ‖∑ a ∈ AS, _‖
          ≤ ∑ a ∈ AS, ∑ d ∈ Dset, (1 / (a : ℝ)) * ((1 / (d : ℝ)) * (C₃ * (1 + t) / (X / ((a : ℝ) * (d : ℝ))))) := by
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a ha => ?_)
            rw [← mul_sub, norm_mul, ← Finset.sum_sub_distrib]
            have ha0 : (0 : ℝ) < a := by exact_mod_cast hA_pos a ha
            have hna : ‖(a : ℂ) ^ (-(1 + Complex.I * t))‖ = 1 / (a : ℝ) := by
              rw [show (a : ℂ) = ((a : ℝ) : ℂ) from by push_cast; rfl, Complex.norm_cpow_eq_rpow_re_of_pos ha0]; simp [Real.rpow_neg_one, one_div]
            rw [hna, ← Finset.mul_sum]
            refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun d hd => ?_)) (by positivity)
            rw [← mul_sub, norm_mul, norm_mul]
            have hd0 : (0 : ℝ) < d := by exact_mod_cast hD_pos d hd
            have hnd : ‖(d : ℂ) ^ (-(1 + Complex.I * t))‖ = 1 / (d : ℝ) := by
              rw [show (d : ℂ) = ((d : ℝ) : ℂ) from by push_cast; rfl, Complex.norm_cpow_eq_rpow_re_of_pos hd0]; simp [Real.rpow_neg_one, one_div]
            have hmu : ‖(ArithmeticFunction.moebius d : ℂ)‖ ≤ 1 := by
              by_cases hsq : Squarefree d
              · rw [ArithmeticFunction.moebius_apply_of_squarefree hsq]; simp
              · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]; simp
            have hMad := hMad_ge a ha d hd
            have hem := hEM (X / ((a : ℝ) * (d : ℝ))) t (le_trans hX99_ge2 hMad) ht1
            rw [hnd]
            have hmul1 : ‖(ArithmeticFunction.moebius d : ℂ)‖ * (1 / (d : ℝ)) ≤ 1 / (d : ℝ) :=
              mul_le_of_le_one_left (by positivity) hmu
            rw [← mul_div_assoc] at hem
            have hem' : ‖(∑ m ∈ Finset.Icc ⌈X / ((a : ℝ) * (d : ℝ))⌉₊ ⌊2 * X / ((a : ℝ) * (d : ℝ))⌋₊, (m : ℂ) ^ (-(1 + Complex.I * t))) -
                (((2 * ((X : ℂ) / (((a : ℝ) : ℂ) * ((d : ℝ) : ℂ)))) ^ (-(Complex.I * t)) -
                  ((X / ((a : ℝ) * (d : ℝ)) : ℝ) : ℂ) ^ (-(Complex.I * t))) / -(Complex.I * t))‖ ≤
                C₃ * (1 + t) / (X / ((a : ℝ) * (d : ℝ))) := by
              simpa only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_natCast] using hem
            exact mul_le_mul hmul1 hem' (norm_nonneg _) (by positivity)
        _ = (AS.card : ℝ) * (Dset.card : ℝ) * (C₃ * (1 + t) / X) := by
            have hsimp : ∀ a ∈ AS, ∀ d ∈ Dset,
                (1 / (a : ℝ)) * ((1 / (d : ℝ)) * (C₃ * (1 + t) / (X / ((a : ℝ) * (d : ℝ))))) = C₃ * (1 + t) / X := by
              intro a ha d hd
              have ha0 : (a : ℝ) ≠ 0 := by exact_mod_cast (hA_pos a ha).ne'
              have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (hD_pos d hd).ne'
              field_simp
            rw [Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun d hd => hsimp a ha d hd]
            simp [Finset.sum_const]; ring
        _ ≤ X ^ (1 / 100 : ℝ) * (C₃ * (2 * Tmid) / X) := by
            have hcard_le : (AS.card : ℝ) * (Dset.card : ℝ) ≤ X ^ (1 / 100 : ℝ) :=
              le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_filter_le _ _) (Nat.cast_nonneg _)) hCardAD
            have ht2 : 1 + t ≤ 2 * Tmid := by linarith
            exact mul_le_mul hcard_le (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ht2 hC₃.le) hX0.le)
              (by positivity) (by positivity)
        _ = 2 * C₃ * X ^ (-(54 / 100 : ℝ)) := by
            simp only [Tmid]
            have hpow : X ^ (1 / 100 : ℝ) * X ^ (9 / 20 : ℝ) / X = X ^ (-(54 / 100 : ℝ)) := by
              rw [← Real.rpow_add hX0, div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hX0]; norm_num
            calc X ^ (1 / 100 : ℝ) * (C₃ * (2 * X ^ (9 / 20 : ℝ)) / X)
                = 2 * C₃ * (X ^ (1 / 100 : ℝ) * X ^ (9 / 20 : ℝ) / X) := by ring
              _ = 2 * C₃ * X ^ (-(54 / 100 : ℝ)) := by rw [hpow]
    calc ‖F_main t‖ = ‖Osc + (F_main t - Osc)‖ := by ring_nf
      _ ≤ ‖Osc‖ + ‖F_main t - Osc‖ := norm_add_le _ _
      _ ≤ 2 * C₄ / t + 2 * C₃ * X ^ (-(54 / 100 : ℝ)) := add_le_add hOsc_norm hDiff_norm
  -- Integrate over U_lo
  have hMain_lo_bd : ∫ t in U_lo, ‖F_main t‖ ^ 2 ≤ 64 * (C₄ ^ 2 + C₃ ^ 2) / Real.log X ^ (1 / 50 : ℝ) := by
    have hI_lo : IntegrableOn (fun t => ‖F_main t‖ ^ 2) U_lo volume :=
      (hFmain_cont.norm.pow 2).continuousOn.integrableOn_Icc.mono_set (Set.inter_subset_left.trans hU_sub)
    set a0 : ℝ := Real.log X ^ (1 / 15 : ℝ)
    have ha0_pos : 0 < a0 := by positivity
    have hUlo_sub : U_lo ⊆ Set.Icc a0 Tmid := fun t ht => ⟨ht.1.1.1, ht.2⟩
    have ha0_le_Tmid : a0 ≤ Tmid := by
      have h1 : Real.log X ^ (1 / 15 : ℝ) ≤ Real.log X :=
        Real.rpow_le_self_of_one_le (by linarith) (by norm_num)
      have h2 := hlX_le_rpow (9 / 20) (by norm_num)
      -- Wait: 20/9 * X^(9/20) vs X^(9/20): use (1/4) instead:
      have h3 := hlX_le_rpow (1 / 4) (by norm_num)
      have h4 : (4 : ℝ) ≤ X ^ (1 / 5 : ℝ) := by
        have h45 : (4 : ℝ) ^ 5 ≤ X := by
          have : (1024 : ℝ) ≤ Real.exp 20 := by
            have he2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
            have : (2 : ℝ) ^ 20 ≤ (Real.exp 1) ^ 20 := pow_le_pow_left₀ (by norm_num) he2 20
            rw [← Real.exp_nat_mul] at this; norm_num at this; linarith
          linarith [Real.log_le_self hX0.le]
        calc (4 : ℝ) = ((4 : ℝ) ^ 5) ^ (1 / 5 : ℝ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
          _ ≤ X ^ (1 / 5 : ℝ) := Real.rpow_le_rpow (by norm_num) h45 (by norm_num)
      calc a0 ≤ Real.log X := h1
        _ ≤ 4 * X ^ (1 / 4 : ℝ) := by norm_num at h3; exact h3
        _ ≤ X ^ (1 / 5 : ℝ) * X ^ (1 / 4 : ℝ) := mul_le_mul_of_nonneg_right h4 (by positivity)
        _ = X ^ (9 / 20 : ℝ) := by rw [← Real.rpow_add hX0]; norm_num
    have hinv_cont : ContinuousOn (fun t : ℝ => 8 * C₄ ^ 2 / t ^ 2 + 8 * C₃ ^ 2 * X ^ (-(108 / 100 : ℝ))) (Set.Icc a0 Tmid) := by
      refine ContinuousOn.add (ContinuousOn.div continuousOn_const (continuousOn_pow 2) fun t ht => ?_) continuousOn_const
      exact pow_ne_zero 2 (lt_of_lt_of_le ha0_pos ht.1).ne'
    have hpt_sq : ∀ t ∈ U_lo, ‖F_main t‖ ^ 2 ≤ 8 * C₄ ^ 2 / t ^ 2 + 8 * C₃ ^ 2 * X ^ (-(108 / 100 : ℝ)) := by
      intro t ht
      have h1 := hMain_lo_pt t ht
      have h2 : (2 * C₄ / t + 2 * C₃ * X ^ (-(54 / 100 : ℝ))) ^ 2 ≤
          2 * (2 * C₄ / t) ^ 2 + 2 * (2 * C₃ * X ^ (-(54 / 100 : ℝ))) ^ 2 := by
        nlinarith [sq_nonneg (2 * C₄ / t - 2 * C₃ * X ^ (-(54 / 100 : ℝ)))]
      have hpow : (X ^ (-(54 / 100 : ℝ))) ^ 2 = X ^ (-(108 / 100 : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hX0.le]; norm_num
      calc ‖F_main t‖ ^ 2 ≤ (2 * C₄ / t + 2 * C₃ * X ^ (-(54 / 100 : ℝ))) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) h1 2
        _ ≤ 2 * (2 * C₄ / t) ^ 2 + 2 * (2 * C₃ * X ^ (-(54 / 100 : ℝ))) ^ 2 := h2
        _ = 8 * C₄ ^ 2 / t ^ 2 + 8 * C₃ ^ 2 * X ^ (-(108 / 100 : ℝ)) := by simp only [div_pow, mul_pow, hpow]; ring
    have hint1 : ∫ t in U_lo, ‖F_main t‖ ^ 2 ≤
        ∫ t in Set.Icc a0 Tmid, (8 * C₄ ^ 2 / t ^ 2 + 8 * C₃ ^ 2 * X ^ (-(108 / 100 : ℝ))) := by
      calc ∫ t in U_lo, ‖F_main t‖ ^ 2
          ≤ ∫ t in U_lo, (8 * C₄ ^ 2 / t ^ 2 + 8 * C₃ ^ 2 * X ^ (-(108 / 100 : ℝ))) :=
            MeasureTheory.setIntegral_mono_on hI_lo (hinv_cont.integrableOn_Icc.mono_set hUlo_sub)
              (hUS_meas.inter measurableSet_Iic) hpt_sq
        _ ≤ ∫ t in Set.Icc a0 Tmid, (8 * C₄ ^ 2 / t ^ 2 + 8 * C₃ ^ 2 * X ^ (-(108 / 100 : ℝ))) :=
            MeasureTheory.setIntegral_mono_set hinv_cont.integrableOn_Icc
              (Filter.Eventually.of_forall fun _ => by positivity) (Filter.Eventually.of_forall hUlo_sub)
    have hint2 : ∫ t in Set.Icc a0 Tmid, (8 * C₄ ^ 2 / t ^ 2 + 8 * C₃ ^ 2 * X ^ (-(108 / 100 : ℝ))) ≤
        8 * C₄ ^ 2 / a0 + 8 * C₃ ^ 2 * X ^ (-(63 / 100 : ℝ)) := by
      rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ha0_le_Tmid]
      have h1 : IntervalIntegrable (fun t : ℝ => 8 * C₄ ^ 2 / t ^ 2) volume a0 Tmid :=
        (ContinuousOn.div continuousOn_const (continuousOn_pow 2) fun t ht =>
          pow_ne_zero 2 (lt_of_lt_of_le ha0_pos ht.1).ne').intervalIntegrable_of_Icc ha0_le_Tmid
      have h2 : IntervalIntegrable (fun _ : ℝ => 8 * C₃ ^ 2 * X ^ (-(108 / 100 : ℝ))) volume a0 Tmid :=
        intervalIntegrable_const
      rw [intervalIntegral.integral_add h1 h2, intervalIntegral.integral_const, smul_eq_mul]
      have hinv : ∫ t in a0..Tmid, 8 * C₄ ^ 2 / t ^ 2 ≤ 8 * C₄ ^ 2 / a0 := by
        have heq : (fun t : ℝ => 8 * C₄ ^ 2 / t ^ 2) = fun t => (8 * C₄ ^ 2) * (t ^ (-2 : ℤ)) := by
          ext t; simp only [zpow_neg, zpow_two, div_eq_mul_inv, sq]
        rw [heq, intervalIntegral.integral_const_mul,
          integral_zpow (Or.inr ⟨by norm_num, fun h => by
            rw [Set.uIcc_of_le ha0_le_Tmid] at h; linarith [h.1]⟩)]
        have : (Tmid ^ (-2 + 1 : ℤ) - a0 ^ (-2 + 1 : ℤ)) / ((-2 : ℤ) + 1 : ℝ) = 1 / a0 - 1 / Tmid := by
          norm_num [zpow_neg_one]; ring
        rw [this]
        have hTmid_pos : 0 < Tmid := by positivity
        rw [mul_sub, mul_one_div]
        linarith [mul_nonneg (show (0 : ℝ) ≤ 8 * C₄ ^ 2 by positivity) (div_nonneg (by norm_num : (0 : ℝ) ≤ 1) hTmid_pos.le)]
      have hterm2 : (Tmid - a0) * (8 * C₃ ^ 2 * X ^ (-(108 / 100 : ℝ))) ≤ 8 * C₃ ^ 2 * X ^ (-(63 / 100 : ℝ)) := by
        have h1' : Tmid - a0 ≤ Tmid := by linarith
        have hpow : Tmid * X ^ (-(108 / 100 : ℝ)) = X ^ (-(63 / 100 : ℝ)) := by
          simp only [Tmid]; rw [← Real.rpow_add hX0]; norm_num
        calc (Tmid - a0) * (8 * C₃ ^ 2 * X ^ (-(108 / 100 : ℝ)))
            ≤ Tmid * (8 * C₃ ^ 2 * X ^ (-(108 / 100 : ℝ))) := mul_le_mul_of_nonneg_right h1' (by positivity)
          _ = 8 * C₃ ^ 2 * (Tmid * X ^ (-(108 / 100 : ℝ))) := by ring
          _ = 8 * C₃ ^ 2 * X ^ (-(63 / 100 : ℝ)) := by rw [hpow]
      linarith
    have ha0_vs : 1 / a0 ≤ 1 / Real.log X ^ (1 / 50 : ℝ) :=
      one_div_le_one_div_of_le (by positivity) (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num))
    have hX63_vs : X ^ (-(63 / 100 : ℝ)) ≤ 1 / Real.log X ^ (1 / 50 : ℝ) := by
      rw [Real.rpow_neg hX0.le, ← one_div]
      refine one_div_le_one_div_of_le (by positivity) ?_
      calc Real.log X ^ (1 / 50 : ℝ) ≤ Real.log X := Real.rpow_le_self_of_one_le (by linarith) (by norm_num)
        _ ≤ Tmid := ha0_le_Tmid |> fun _ => by
            have h3 := hlX_le_rpow (1 / 4) (by norm_num)
            have h4 : (4 : ℝ) ≤ X ^ (1 / 5 : ℝ) := by
              have h45 : (4 : ℝ) ^ 5 ≤ X := by
                have : (1024 : ℝ) ≤ Real.exp 20 := by
                  have he2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
                  have : (2 : ℝ) ^ 20 ≤ (Real.exp 1) ^ 20 := pow_le_pow_left₀ (by norm_num) he2 20
                  rw [← Real.exp_nat_mul] at this; norm_num at this; linarith
                linarith [Real.log_le_self hX0.le]
              calc (4 : ℝ) = ((4 : ℝ) ^ 5) ^ (1 / 5 : ℝ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
                _ ≤ X ^ (1 / 5 : ℝ) := Real.rpow_le_rpow (by norm_num) h45 (by norm_num)
            calc Real.log X ≤ 4 * X ^ (1 / 4 : ℝ) := by norm_num at h3; exact h3
              _ ≤ X ^ (1 / 5 : ℝ) * X ^ (1 / 4 : ℝ) := mul_le_mul_of_nonneg_right h4 (by positivity)
              _ = Tmid := by simp only [Tmid]; rw [← Real.rpow_add hX0]; norm_num
        _ ≤ X ^ (63 / 100 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    have hfinal : 8 * C₄ ^ 2 / a0 + 8 * C₃ ^ 2 * X ^ (-(63 / 100 : ℝ)) ≤
        64 * (C₄ ^ 2 + C₃ ^ 2) / Real.log X ^ (1 / 50 : ℝ) := by
      have h1 : 8 * C₄ ^ 2 / a0 ≤ 8 * C₄ ^ 2 / Real.log X ^ (1 / 50 : ℝ) := by
        rw [div_eq_mul_inv, div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left (by simpa [one_div] using ha0_vs) (by positivity)
      have h2 : 8 * C₃ ^ 2 * X ^ (-(63 / 100 : ℝ)) ≤ 8 * C₃ ^ 2 / Real.log X ^ (1 / 50 : ℝ) := by
        have := mul_le_mul_of_nonneg_left hX63_vs (show (0 : ℝ) ≤ 8 * C₃ ^ 2 by positivity)
        rwa [mul_one_div] at this
      have h3 : 8 * C₄ ^ 2 / Real.log X ^ (1 / 50 : ℝ) + 8 * C₃ ^ 2 / Real.log X ^ (1 / 50 : ℝ) ≤
          64 * (C₄ ^ 2 + C₃ ^ 2) / Real.log X ^ (1 / 50 : ℝ) := by
        rw [← add_div]; exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)
      linarith
    exact (hint1.trans hint2).trans hfinal
  -- Integrate over U_hi using van der Corput 2nd derivative test (H3.2) + μ(U_hi) ≤ X^(9/25)
  have hMain_hi_bd : ∫ t in U_hi, ‖F_main t‖ ^ 2 ≤ 8 * C₃ ^ 2 * C₄ ^ 4 / Real.log X ^ (1 / 50 : ℝ) := by
    have hMain_hi_pt : ∀ t ∈ U_hi, ‖F_main t‖ ≤ 2 * C₃ * C₄ ^ 2 * Real.log X ^ 2 * X ^ (-(9 / 40 : ℝ)) := by
      intro t ht
      have ht_lo : Tmid < t := ht.2
      have ht_hi : t ≤ X / 2 := le_trans ht.1.1.2 hTle
      have ht1 : 1 ≤ t := le_trans hT₀_ge ht.1.1.1
      have hTmid_ge : 1 ≤ Tmid := Real.one_le_rpow (by linarith) (by positivity)
      calc ‖F_main t‖
          ≤ ∑ a ∈ AS, (1 / (a : ℝ)) * ∑ d ∈ Dset, (1 / (d : ℝ)) * (2 * C₃ * X ^ (-(9 / 40 : ℝ))) := by
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a ha => ?_)
            rw [norm_mul]
            have ha0 : (0 : ℝ) < a := by exact_mod_cast hA_pos a ha
            have hna : ‖(a : ℂ) ^ (-(1 + Complex.I * t))‖ = 1 / (a : ℝ) := by
              rw [show (a : ℂ) = ((a : ℝ) : ℂ) from by push_cast; rfl, Complex.norm_cpow_eq_rpow_re_of_pos ha0]; simp [Real.rpow_neg_one, one_div]
            rw [hna]
            refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun d hd => ?_)) (by positivity)
            rw [norm_mul, norm_mul]
            have hd0 : (0 : ℝ) < d := by exact_mod_cast hD_pos d hd
            have hnd : ‖(d : ℂ) ^ (-(1 + Complex.I * t))‖ = 1 / (d : ℝ) := by
              rw [show (d : ℂ) = ((d : ℝ) : ℂ) from by push_cast; rfl, Complex.norm_cpow_eq_rpow_re_of_pos hd0]; simp [Real.rpow_neg_one, one_div]
            have hmu : ‖(ArithmeticFunction.moebius d : ℂ)‖ ≤ 1 := by
              by_cases hsq : Squarefree d
              · rw [ArithmeticFunction.moebius_apply_of_squarefree hsq]; simp
              · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]; simp
            have hMad := hMad_ge a ha d hd
            have ht_le_Mad2 : t ≤ (X / ((a : ℝ) * (d : ℝ))) ^ 2 := by
              have hX_le : X ≤ (X ^ (99 / 100 : ℝ)) ^ 2 := by
                rw [← Real.rpow_natCast, ← Real.rpow_mul hX0.le]
                conv_lhs => rw [← Real.rpow_one X]
                exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
              have hsq : (X ^ (99 / 100 : ℝ)) ^ 2 ≤ (X / ((a : ℝ) * (d : ℝ))) ^ 2 :=
                pow_le_pow_left₀ (by positivity) hMad 2
              linarith
            have hvdc := hVdC (X / ((a : ℝ) * (d : ℝ))) t (le_trans hX99_ge2 hMad) ht1 ht_le_Mad2
            have hvdc2 : Real.sqrt t / (X / ((a : ℝ) * (d : ℝ))) + 1 / Real.sqrt t ≤ 2 * X ^ (-(9 / 40 : ℝ)) := by
              have h1 : Real.sqrt t / (X / ((a : ℝ) * (d : ℝ))) ≤ X ^ (-(9 / 40 : ℝ)) := by
                have hst : Real.sqrt t ≤ X ^ (1 / 2 : ℝ) := by
                  rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)
                calc Real.sqrt t / (X / ((a : ℝ) * (d : ℝ)))
                    ≤ X ^ (1 / 2 : ℝ) / X ^ (99 / 100 : ℝ) :=
                      div_le_div₀ (by positivity) hst (Real.rpow_pos_of_pos hX0 _) hMad
                  _ = X ^ (-(49 / 100 : ℝ)) := by rw [← Real.rpow_sub hX0]; norm_num
                  _ ≤ X ^ (-(9 / 40 : ℝ)) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
              have h2 : 1 / Real.sqrt t ≤ X ^ (-(9 / 40 : ℝ)) := by
                have hst : X ^ (9 / 40 : ℝ) ≤ Real.sqrt t := by
                  rw [Real.sqrt_eq_rpow]
                  calc X ^ (9 / 40 : ℝ) = Tmid ^ (1 / 2 : ℝ) := by simp only [Tmid]; rw [← Real.rpow_mul hX0.le]; norm_num
                    _ ≤ t ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (by positivity) ht_lo.le (by norm_num)
                rw [Real.rpow_neg hX0.le, ← one_div]
                exact one_div_le_one_div_of_le (by positivity) hst
              linarith
            rw [hnd]
            have hmul1 : ‖(ArithmeticFunction.moebius d : ℂ)‖ * (1 / (d : ℝ)) ≤ 1 / (d : ℝ) :=
              mul_le_of_le_one_left (by positivity) hmu
            rw [← mul_div_assoc] at hvdc
            calc _ ≤ (1 / (d : ℝ)) * (C₃ * (Real.sqrt t / (X / ((a : ℝ) * (d : ℝ))) + 1 / Real.sqrt t)) :=
                  mul_le_mul hmul1 hvdc (norm_nonneg _) (by positivity)
              _ ≤ (1 / (d : ℝ)) * (C₃ * (2 * X ^ (-(9 / 40 : ℝ)))) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hvdc2 hC₃.le) (by positivity)
              _ = (1 / (d : ℝ)) * (2 * C₃ * X ^ (-(9 / 40 : ℝ))) := by ring
        _ = (∑ a ∈ AS, (1 : ℝ) / (a : ℝ)) * (∑ d ∈ Dset, (1 : ℝ) / (d : ℝ)) * (2 * C₃ * X ^ (-(9 / 40 : ℝ))) := by
            have h1 : ∑ d ∈ Dset, (1 / (d : ℝ)) * (2 * C₃ * X ^ (-(9 / 40 : ℝ))) =
                (∑ d ∈ Dset, (1 : ℝ) / (d : ℝ)) * (2 * C₃ * X ^ (-(9 / 40 : ℝ))) := (Finset.sum_mul _ _ _).symm
            rw [h1, ← Finset.sum_mul]; ring
        _ ≤ (C₄ * Real.log X) * (C₄ * Real.log X) * (2 * C₃ * X ^ (-(9 / 40 : ℝ))) := by
            have hAS_le : ∑ a ∈ AS, (1 : ℝ) / (a : ℝ) ≤ C₄ * Real.log X :=
              (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity).trans hHarmA
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul hAS_le hHarmD (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)) (by positivity)
        _ = 2 * C₃ * C₄ ^ 2 * Real.log X ^ 2 * X ^ (-(9 / 40 : ℝ)) := by ring
    -- Measure of U_hi ≤ (K_U.card : ℝ) ≤ X^(9/25)
    have hvol_Uhi : volume.real U_hi ≤ X ^ (9 / 25 : ℝ) := by
      have hsub : U_hi ⊆ ⋃ k ∈ K_U, Set.Icc (k : ℝ) ((k : ℝ) + 1) := by
        intro t ht
        obtain ⟨k, hk, hlo, hhi⟩ := hU_cov t ht.1
        exact Set.mem_biUnion hk ⟨hlo, hhi⟩
      have h1 : volume U_hi ≤ ∑ k ∈ K_U, volume (Set.Icc (k : ℝ) ((k : ℝ) + 1)) :=
        (measure_mono hsub).trans (measure_biUnion_finset_le K_U _)
      have h2 : ∑ k ∈ K_U, volume (Set.Icc (k : ℝ) ((k : ℝ) + 1)) = (K_U.card : ENNReal) := by
        simp [Real.volume_Icc]
      rw [h2] at h1
      calc volume.real U_hi = (volume U_hi).toReal := rfl
        _ ≤ ((K_U.card : ENNReal)).toReal := ENNReal.toReal_mono (ENNReal.natCast_ne_top _) h1
        _ = (K_U.card : ℝ) := by simp
        _ ≤ X ^ (9 / 25 : ℝ) := hKU_card
    have hI_hi : IntegrableOn (fun t => ‖F_main t‖ ^ 2) U_hi volume :=
      (hFmain_cont.norm.pow 2).continuousOn.integrableOn_Icc.mono_set (Set.inter_subset_left.trans hU_sub)
    have hUhi_fin : volume U_hi ≠ ⊤ := ne_top_of_le_ne_top measure_Icc_lt_top.ne (measure_mono (Set.inter_subset_left.trans hU_sub))
    have hpow_comb : X ^ (9 / 25 : ℝ) * (Real.log X ^ 4 * X ^ (-(9 / 20 : ℝ))) ≤ 2 / Real.log X ^ (1 / 50 : ℝ) := by
      have h1 : X ^ (9 / 25 : ℝ) * X ^ (-(9 / 20 : ℝ)) = X ^ (-(9 / 100 : ℝ)) := by
        rw [← Real.rpow_add hX0]; norm_num
      have hlog5 : Real.log X ^ 4 * Real.log X ^ (1 / 50 : ℝ) ≤ X ^ (9 / 100 : ℝ) := by
        have hle5 : Real.log X ^ 4 * Real.log X ^ (1 / 50 : ℝ) ≤ Real.log X ^ 5 := by
          have : Real.log X ^ (1 / 50 : ℝ) ≤ Real.log X := Real.rpow_le_self_of_one_le (by linarith) (by norm_num)
          nlinarith [pow_nonneg hlX0.le 4]
        have hlr := hlX_le_rpow (1 / 100) (by norm_num)
        -- (100 * X^(1/100))^5 = 10^10 * X^(5/100) ≤ X^(9/100) since X^(4/100) ≥ 10^10 (log X ≥ exp 20 > 4*10^8)
        have hX04 : (100 : ℝ) ^ 5 ≤ X ^ (4 / 100 : ℝ) := by
          have h10 : (100 : ℝ) ^ 5 ≤ Real.exp 26 := by
            have h26 : (100 : ℝ) ^ 5 ≤ (2.5 : ℝ) ^ 26 := by norm_num
            have he25 : (2.5 : ℝ) ≤ Real.exp 1 := by
              have := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 4
              norm_num [Finset.sum_range_succ, Nat.factorial] at this; linarith
            have hp := pow_le_pow_left₀ (by norm_num) he25 26
            rw [← Real.exp_nat_mul] at hp; norm_num at hp; linarith
          have h26_le : (26 : ℝ) ≤ (4 / 100 : ℝ) * Real.log X := by
            have he2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
            have : (2 : ℝ) ^ 20 ≤ (Real.exp 1) ^ 20 := pow_le_pow_left₀ (by norm_num) he2 20
            rw [← Real.exp_nat_mul] at this; norm_num at this; linarith
          calc (100 : ℝ) ^ 5 ≤ Real.exp 26 := h10
            _ ≤ Real.exp ((4 / 100 : ℝ) * Real.log X) := Real.exp_le_exp.2 h26_le
            _ = X ^ (4 / 100 : ℝ) := by rw [Real.rpow_def_of_pos hX0, mul_comm]
        calc Real.log X ^ 4 * Real.log X ^ (1 / 50 : ℝ)
            ≤ Real.log X ^ 5 := hle5
          _ ≤ (100 * X ^ (1 / 100 : ℝ)) ^ 5 := pow_le_pow_left₀ hlX0.le (by norm_num at hlr; exact hlr) 5
          _ = (100 : ℝ) ^ 5 * X ^ (5 / 100 : ℝ) := by
              rw [mul_pow]; congr 1; rw [← Real.rpow_natCast, ← Real.rpow_mul hX0.le]; norm_num
          _ ≤ X ^ (4 / 100 : ℝ) * X ^ (5 / 100 : ℝ) := mul_le_mul_of_nonneg_right hX04 (by positivity)
          _ = X ^ (9 / 100 : ℝ) := by rw [← Real.rpow_add hX0]; norm_num
      calc X ^ (9 / 25 : ℝ) * (Real.log X ^ 4 * X ^ (-(9 / 20 : ℝ)))
          = Real.log X ^ 4 * (X ^ (9 / 25 : ℝ) * X ^ (-(9 / 20 : ℝ))) := by ring
        _ = Real.log X ^ 4 / X ^ (9 / 100 : ℝ) := by rw [h1, Real.rpow_neg hX0.le, ← div_eq_mul_inv]
        _ ≤ 1 / Real.log X ^ (1 / 50 : ℝ) := by
            rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]; exact hlog5
        _ ≤ 2 / Real.log X ^ (1 / 50 : ℝ) := div_le_div_of_nonneg_right (by norm_num) (by positivity)
    calc ∫ t in U_hi, ‖F_main t‖ ^ 2
        ≤ ∫ _t in U_hi, (2 * C₃ * C₄ ^ 2 * Real.log X ^ 2 * X ^ (-(9 / 40 : ℝ))) ^ 2 :=
          MeasureTheory.setIntegral_mono_on hI_hi (integrableOn_const (hs := hUhi_fin))
            (hUS_meas.inter measurableSet_Ioi) (fun t ht => pow_le_pow_left₀ (norm_nonneg _) (hMain_hi_pt t ht) 2)
      _ = volume.real U_hi * (2 * C₃ * C₄ ^ 2 * Real.log X ^ 2 * X ^ (-(9 / 40 : ℝ))) ^ 2 := by
          rw [MeasureTheory.setIntegral_const, smul_eq_mul]
      _ ≤ X ^ (9 / 25 : ℝ) * (4 * C₃ ^ 2 * C₄ ^ 4 * (Real.log X ^ 4 * X ^ (-(9 / 20 : ℝ)))) := by
          have hpow : (X ^ (-(9 / 40 : ℝ))) ^ 2 = X ^ (-(9 / 20 : ℝ)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hX0.le]; norm_num
          have heq : (2 * C₃ * C₄ ^ 2 * Real.log X ^ 2 * X ^ (-(9 / 40 : ℝ))) ^ 2 =
              4 * C₃ ^ 2 * C₄ ^ 4 * (Real.log X ^ 4 * X ^ (-(9 / 20 : ℝ))) := by
            rw [mul_pow, mul_pow, mul_pow, mul_pow, hpow]; ring
          rw [heq]; exact mul_le_mul_of_nonneg_right hvol_Uhi (by positivity)
      _ = 4 * C₃ ^ 2 * C₄ ^ 4 * (X ^ (9 / 25 : ℝ) * (Real.log X ^ 4 * X ^ (-(9 / 20 : ℝ)))) := by ring
      _ ≤ 4 * C₃ ^ 2 * C₄ ^ 4 * (2 / Real.log X ^ (1 / 50 : ℝ)) := mul_le_mul_of_nonneg_left hpow_comb (by positivity)
      _ = 8 * C₃ ^ 2 * C₄ ^ 4 / Real.log X ^ (1 / 50 : ℝ) := by ring
  -- Combine all 3 bounds!
  have hFinal_inv : ∫ t in USet, ‖F t‖ ^ 2 ≤ C / Real.log X ^ (1 / 50 : ℝ) := by
    have h1 : ∫ t in USet, ‖F t‖ ^ 2 ≤
        3 * (64 * (C₄ ^ 2 + C₃ ^ 2) / Real.log X ^ (1 / 50 : ℝ) +
          8 * C₃ ^ 2 * C₄ ^ 4 / Real.log X ^ (1 / 50 : ℝ)) +
        3 * (2 * C₂ * C₄ / Real.log X ^ (1 / 50 : ℝ)) +
        3 * (2 * C₂ * C₄ ^ 3 / Real.log X ^ (1 / 50 : ℝ)) := by
      linarith [hsplit3, hMain_split, hMain_lo_bd, hMain_hi_bd, hSmooth_bd, hSieve_bd]
    calc ∫ t in USet, ‖F t‖ ^ 2 ≤ _ := h1
      _ = C / Real.log X ^ (1 / 50 : ℝ) := by rw [hCdef]; ring
  calc ∫ t in USet, ‖F t‖ ^ 2 ≤ C / Real.log X ^ (1 / 50 : ℝ) := hFinal_inv
    _ = C * (0 + 1) * (1 / Real.log X ^ (1 / 50 : ℝ)) := by ring
    _ ≤ C * (T / (X / Q₁) + 1) * (1 / Real.log X ^ (1 / 50 : ℝ)) := by
        have hP3 : (3 : ℝ) ≤ P₁ := le_trans (le_max_right _ _) hP₀
        have hQ0 : 0 < Q₁ := by linarith
        have hTQ : 0 ≤ T / (X / Q₁) := by positivity
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) (by positivity)

end OMA.R_Erdos67_erdos_67_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1
