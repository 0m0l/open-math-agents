import OMAReductions.R_Erdos67_erdos_67_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1
import Mathlib

/-!
# Reduction of `Erdos67.erdos_67.R2.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H3.R1.H2`
(Small-`Q_{v, H_U}` integral over `𝒰_S`)

We discretize `𝒰_S ⊆ [-T, T]` into two 1-well-spaced finite subsets (even and odd unit intervals)
via `sSup`, reducing the `𝒰_S` integral to:
1. (`H1`) Large-values cardinality bound `|𝒯| ≤ C * X^(48/100)` for any 1-well-spaced `𝒯 ⊆ 𝒰`
   (elementary via `2k`-th moment of `Q_{w, H_J}`).
2. (`H2`) Halász–Montgomery inequality for 1-bounded Dirichlet polynomials on `[Z, 2Z]`.
-/

open Finset MeasureTheory Set
open scoped Classical

namespace OMA.R_Erdos67_erdos_67_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1

/-- Large-values cardinality bound for 1-well-spaced `𝒯 ⊆ 𝒰`. -/
def H1 : Prop :=
  ∃ C P₀ X₁ : ℝ, 0 < C ∧ ∀ X P₁ Q₁ T : ℝ, X₁ ≤ X → P₀ ≤ P₁ → Real.log Q₁ ^ (480 : ℕ) ≤ P₁ →
    P₁ ≤ Q₁ → Q₁ ≤ Real.exp (Real.sqrt (Real.log X)) → 1 ≤ T → T ≤ X / 2 →
    let Pj := fun j : ℕ => if j = 1 then P₁ else Real.exp ((j : ℝ) ^ (4 * j) * Real.log Q₁ ^ (j - 1) * Real.log P₁)
    let Qj := fun j : ℕ => if j = 1 then Q₁ else Real.exp ((j : ℝ) ^ (4 * j + 2) * Real.log Q₁ ^ j)
    let Jset := (Finset.Icc 1 ⌊Real.sqrt (Real.log X)⌋₊).filter (fun j => Qj j ≤ Real.exp (Real.sqrt (Real.log X)))
    ∀ f : ℕ → ℂ, (∀ n, ‖f n‖ ≤ 1) →
    let sm := fun (j : ℕ) (t : ℝ) =>
      let Hj := (j : ℝ) ^ 2 * P₁ ^ (1 / 12 : ℝ) / Real.log Q₁ ^ (1 / 3 : ℝ)
      ∀ v ∈ Finset.Icc ⌊Hj * Real.log (Pj j)⌋₊ ⌊Hj * Real.log (Qj j)⌋₊,
        ‖∑ p ∈ (Finset.Icc ⌈max (Pj j) (Real.exp ((v : ℝ) / Hj))⌉₊
            ⌊min (Qj j) (Real.exp (((v + 1 : ℕ) : ℝ) / Hj))⌋₊).filter Nat.Prime,
          f p * (p : ℂ) ^ (-(1 + Complex.I * t))‖ ≤
          Real.exp (-(1 / 4 - (1 / 12 : ℝ) * (1 + 1 / (2 * (j : ℝ)))) * (v : ℝ) / Hj)
    ∀ 𝒯 : Finset ℝ, (∀ t ∈ 𝒯, t ∈ Set.Icc (-T) T ∧ ∀ j ∈ Jset, ¬ sm j t) →
    (∀ t₁ ∈ 𝒯, ∀ t₂ ∈ 𝒯, t₁ ≠ t₂ → 1 ≤ |t₁ - t₂|) →
    (𝒯.card : ℝ) ≤ C * X ^ (48 / 100 : ℝ)

/-- Halász–Montgomery inequality for 1-bounded Dirichlet polynomials on `[Z, 2Z]`. -/
def H2 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ Z T : ℝ, 1 ≤ Z → 1 ≤ T →
    ∀ b : ℕ → ℂ, (∀ m, ‖b m‖ ≤ 1) →
    ∀ 𝒯 : Finset ℝ, (∀ t ∈ 𝒯, t ∈ Set.Icc (-T) T) →
    (∀ t₁ ∈ 𝒯, ∀ t₂ ∈ 𝒯, t₁ ≠ t₂ → 1 ≤ |t₁ - t₂|) →
    ∑ t ∈ 𝒯, ‖∑ m ∈ Finset.Icc ⌈Z⌉₊ ⌊2 * Z⌋₊, b m * (m : ℂ) ^ (-(1 + Complex.I * t))‖ ^ 2 ≤
      C * (1 + (𝒯.card : ℝ) * Real.sqrt T * Real.log (2 * T) / Z)

lemma dirpoly_cont (J : Finset ℕ) (a : ℕ → ℂ) (hpos : ∀ m ∈ J, 0 < m) :
    Continuous (fun t : ℝ => ∑ m ∈ J, a m * (m : ℂ) ^ (-(1 + Complex.I * t))) := by
  apply continuous_finset_sum
  intro m hm
  apply Continuous.mul continuous_const
  have hconv : (fun t : ℝ => (m : ℂ) ^ (-(1 + Complex.I * t))) =
      fun t => (m : ℂ)⁻¹ * Complex.exp (↑(-(t * Real.log m)) * Complex.I) := by
    funext t
    have hm0 : (0 : ℝ) < m := by exact_mod_cast hpos m hm
    have hmC : (m : ℂ) ≠ 0 := by exact_mod_cast (hpos m hm).ne'
    rw [Complex.cpow_def_of_ne_zero hmC, ← Complex.ofReal_natCast, ← Complex.ofReal_log hm0.le]
    have harg : (Real.log m : ℂ) * -(1 + Complex.I * t) =
        -(Real.log m : ℂ) + ↑(-(t * Real.log m)) * Complex.I := by push_cast; ring
    rw [harg, Complex.exp_add, Complex.exp_neg, ← Complex.ofReal_exp, Real.exp_log hm0,
      Complex.ofReal_natCast]
  rw [hconv]
  fun_prop

/-- Even/odd unit-interval discretization: for any measurable `E ⊆ [-T, T]` (`T ≥ 1`) and
continuous `g : ℝ → ℝ` with `g ≥ 0`, there exist two 1-well-spaced finite subsets `𝒯₀, 𝒯₁ ⊆ E`
such that `∫ t in E, g t ≤ (∑ t ∈ 𝒯₀, g t) + (∑ t ∈ 𝒯₁, g t) + 1`. -/
lemma discretize_integral {T : ℝ} (hT : 1 ≤ T) {E : Set ℝ} (hE_meas : MeasurableSet E)
    (hE_sub : E ⊆ Set.Icc (-T) T) {g : ℝ → ℝ} (hg_cont : Continuous g) (hg_nn : ∀ t, 0 ≤ g t) :
    ∃ 𝒯₀ 𝒯₁ : Finset ℝ,
      (∀ t ∈ 𝒯₀, t ∈ E) ∧ (∀ t₁ ∈ 𝒯₀, ∀ t₂ ∈ 𝒯₀, t₁ ≠ t₂ → 1 ≤ |t₁ - t₂|) ∧
      (∀ t ∈ 𝒯₁, t ∈ E) ∧ (∀ t₁ ∈ 𝒯₁, ∀ t₂ ∈ 𝒯₁, t₁ ≠ t₂ → 1 ≤ |t₁ - t₂|) ∧
      ∫ t in E, g t ≤ (∑ t ∈ 𝒯₀, g t) + (∑ t ∈ 𝒯₁, g t) + 1 := by
  set K : ℕ := ⌈T⌉₊
  set Iks : Finset ℤ := Finset.Icc (-(K : ℤ)) (K : ℤ)
  have hIks_card : 1 ≤ Iks.card := by
    refine Finset.card_pos.2 ⟨0, Finset.mem_Icc.2 ⟨by omega, by omega⟩⟩
  have hcov : E ⊆ ⋃ k ∈ Iks, (E ∩ Set.Ico (k : ℝ) ((k : ℝ) + 1)) := by
    intro t ht
    have htT := hE_sub ht
    simp only [Set.mem_iUnion]
    refine ⟨⌊t⌋, ?_, ht, Int.floor_le t, Int.lt_floor_add_one t⟩
    rw [Finset.mem_Icc]
    have hK : T ≤ (K : ℝ) := Nat.le_ceil T
    have h1 : (((-(K : ℤ)) : ℤ) : ℝ) ≤ t := by simp only [Int.cast_neg, Int.cast_natCast]; linarith [htT.1]
    have h2 : t ≤ (K : ℝ) := by linarith [htT.2]
    exact ⟨Int.le_floor.2 h1, by
      have : (⌊t⌋ : ℝ) ≤ (K : ℝ) := (Int.floor_le t).trans h2
      exact_mod_cast this⟩
  -- For each k ∈ Iks, if E ∩ [k, k+1) is nonempty, pick t_k ∈ E ∩ [k, k+1) with g t_k ≥ sSup - ε
  set ε : ℝ := 1 / (Iks.card : ℝ)
  have hε_pos : 0 < ε := by positivity
  -- Bound g on [-T, T] by M_g so sSup is well-defined (BddAbove)
  have hbdd : BddAbove (g '' Set.Icc (-T) T) := isCompact_Icc.bddAbove_image hg_cont.continuousOn
  have hpick : ∀ k ∈ Iks, (E ∩ Set.Ico (k : ℝ) ((k : ℝ) + 1)).Nonempty →
      ∃ t ∈ E ∩ Set.Ico (k : ℝ) ((k : ℝ) + 1),
        ∀ x ∈ E ∩ Set.Ico (k : ℝ) ((k : ℝ) + 1), g x ≤ g t + ε := by
    intro k _ hne
    set S := g '' (E ∩ Set.Ico (k : ℝ) ((k : ℝ) + 1))
    have hSne : S.Nonempty := hne.image g
    have hSbdd : BddAbove S := hbdd.mono (Set.image_mono fun x hx => hE_sub hx.1)
    have hlt : sSup S - ε < sSup S := by linarith
    obtain ⟨y, hyS, hylt⟩ := exists_lt_of_lt_csSup hSne hlt
    rcases hyS with ⟨t, ht, rfl⟩
    refine ⟨t, ht, fun x hx => ?_⟩
    have hxle : g x ≤ sSup S := le_csSup hSbdd ⟨x, hx, rfl⟩
    linarith
  let active : Finset ℤ := Iks.filter (fun k : ℤ => (E ∩ Set.Ico (k : ℝ) ((k : ℝ) + 1)).Nonempty)
  let pick : ℤ → ℝ := fun k =>
    if h : k ∈ Iks ∧ (E ∩ Set.Ico (k : ℝ) ((k : ℝ) + 1)).Nonempty
    then Classical.choose (hpick k h.1 h.2)
    else 0
  have hpick_spec : ∀ k ∈ active,
      pick k ∈ E ∩ Set.Ico (k : ℝ) ((k : ℝ) + 1) ∧
      ∀ x ∈ E ∩ Set.Ico (k : ℝ) ((k : ℝ) + 1), g x ≤ g (pick k) + ε := by
    intro k hk
    have h1 : k ∈ Iks ∧ (E ∩ Set.Ico (k : ℝ) ((k : ℝ) + 1)).Nonempty := Finset.mem_filter.1 hk
    simp only [pick, dif_pos h1]
    exact Classical.choose_spec (hpick k h1.1 h1.2)
  let act0 := active.filter (fun k => Even k)
  let act1 := active.filter (fun k => ¬ Even k)
  let 𝒯₀ := act0.image pick
  let 𝒯₁ := act1.image pick
  -- Well-spacedness on even / odd indices: distinct k₁, k₂ of same parity satisfy |k₁ - k₂| ≥ 2
  have hws : ∀ (A : Finset ℤ), A ⊆ active → (∀ k₁ ∈ A, ∀ k₂ ∈ A, k₁ ≠ k₂ → 2 ≤ |k₁ - k₂|) →
      (∀ t ∈ A.image pick, t ∈ E) ∧
      (∀ t₁ ∈ A.image pick, ∀ t₂ ∈ A.image pick, t₁ ≠ t₂ → 1 ≤ |t₁ - t₂|) ∧
      (∑ k ∈ A, g (pick k) = ∑ t ∈ A.image pick, g t) := by
    intro A hA hgap
    have hinj : ∀ k₁ ∈ A, ∀ k₂ ∈ A, pick k₁ = pick k₂ → k₁ = k₂ := by
      intro k₁ hk₁ k₂ hk₂ heq
      by_contra hne
      have h1 := (hpick_spec k₁ (hA hk₁)).1.2
      have h2 := (hpick_spec k₂ (hA hk₂)).1.2
      have hg2 : (2 : ℝ) ≤ |(k₁ : ℝ) - (k₂ : ℝ)| := by exact_mod_cast hgap k₁ hk₁ k₂ hk₂ hne
      rw [heq] at h1
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : (k₁ : ℝ) + 1 ≤ (k₂ : ℝ) := by exact_mod_cast Int.add_one_le_iff.2 hlt
        linarith [h1.2, h2.1]
      · have : (k₂ : ℝ) + 1 ≤ (k₁ : ℝ) := by exact_mod_cast Int.add_one_le_iff.2 hgt
        linarith [h2.2, h1.1]
    refine ⟨?_, ?_, (Finset.sum_image hinj).symm⟩
    · intro t ht
      rcases Finset.mem_image.1 ht with ⟨k, hk, rfl⟩
      exact (hpick_spec k (hA hk)).1.1
    · intro t₁ ht₁ t₂ ht₂ hne
      rcases Finset.mem_image.1 ht₁ with ⟨k₁, hk₁, rfl⟩
      rcases Finset.mem_image.1 ht₂ with ⟨k₂, hk₂, rfl⟩
      have hkne : k₁ ≠ k₂ := fun h => hne (by rw [h])
      have h1 := (hpick_spec k₁ (hA hk₁)).1.2
      have h2 := (hpick_spec k₂ (hA hk₂)).1.2
      have hg2 : 2 ≤ |k₁ - k₂| := hgap k₁ hk₁ k₂ hk₂ hkne
      rcases lt_or_gt_of_ne hkne with hlt | hgt
      · have hle : (k₁ : ℝ) + 2 ≤ (k₂ : ℝ) := by
          have : k₁ + 2 ≤ k₂ := by
            rw [abs_of_neg (sub_neg.2 hlt)] at hg2; omega
          exact_mod_cast this
        rw [abs_sub_comm, abs_of_nonneg (by linarith [h1.2, h2.1])]
        linarith [h1.2, h2.1]
      · have hle : (k₂ : ℝ) + 2 ≤ (k₁ : ℝ) := by
          have : k₂ + 2 ≤ k₁ := by
            rw [abs_of_pos (sub_pos.2 hgt)] at hg2; omega
          exact_mod_cast this
        rw [abs_of_nonneg (by linarith [h2.2, h1.1])]
        linarith [h2.2, h1.1]
  have hws0 := hws act0 (Finset.filter_subset _ _) fun k₁ hk₁ k₂ hk₂ hne => by
    rcases (Finset.mem_filter.1 hk₁).2 with ⟨a, rfl⟩
    rcases (Finset.mem_filter.1 hk₂).2 with ⟨b, rfl⟩
    have : a ≠ b := fun h => hne (by rw [h])
    have : (a + a) - (b + b) = 2 * (a - b) := by ring
    rw [this, abs_mul, abs_of_nonneg (by norm_num : (0 : ℤ) ≤ 2)]
    have : 1 ≤ |a - b| := by
      rcases lt_or_gt_of_ne ‹a ≠ b› with h | h
      · rw [abs_of_neg (by omega)]; omega
      · rw [abs_of_pos (by omega)]; omega
    omega
  have hws1 := hws act1 (Finset.filter_subset _ _) fun k₁ hk₁ k₂ hk₂ hne => by
    have h1 := Int.not_even_iff_odd.1 (Finset.mem_filter.1 hk₁).2
    have h2 := Int.not_even_iff_odd.1 (Finset.mem_filter.1 hk₂).2
    rcases h1 with ⟨a, rfl⟩
    rcases h2 with ⟨b, rfl⟩
    have : a ≠ b := fun h => hne (by rw [h])
    have : (2 * a + 1) - (2 * b + 1) = 2 * (a - b) := by ring
    rw [this, abs_mul, abs_of_nonneg (by norm_num : (0 : ℤ) ≤ 2)]
    have : 1 ≤ |a - b| := by
      rcases lt_or_gt_of_ne ‹a ≠ b› with h | h
      · rw [abs_of_neg (by omega)]; omega
      · rw [abs_of_pos (by omega)]; omega
    omega
  refine ⟨𝒯₀, 𝒯₁, hws0.1, hws0.2.1, hws1.1, hws1.2.1, ?_⟩
  -- Bound ∫_E g ≤ ∑_{k ∈ active} ∫_{E ∩ [k, k+1)} g ≤ ∑_{k ∈ active} (g (pick k) + ε)
  have hint_E : IntegrableOn g E volume := hg_cont.continuousOn.integrableOn_Icc.mono_set hE_sub
  have hsub_int : ∫ t in E, g t ≤ ∑ k ∈ active, ∫ t in (E ∩ Set.Ico (k : ℝ) ((k : ℝ) + 1)), g t := by
    have hunion : E = ⋃ k ∈ active, (E ∩ Set.Ico (k : ℝ) ((k : ℝ) + 1)) := by
      ext t; constructor
      · intro ht
        have := hcov ht
        simp only [Set.mem_iUnion] at this ⊢
        rcases this with ⟨k, hk, hmem⟩
        exact ⟨k, Finset.mem_filter.2 ⟨hk, ⟨t, hmem⟩⟩, hmem⟩
      · intro ht
        simp only [Set.mem_iUnion] at ht
        rcases ht with ⟨_, _, hmem⟩
        exact hmem.1
    have hdisj : (active : Set ℤ).PairwiseDisjoint (fun k => E ∩ Set.Ico (k : ℝ) ((k : ℝ) + 1)) := by
      intro k₁ _ k₂ _ hne
      rw [Function.onFun, Set.disjoint_left]
      intro t h1 h2
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : (k₁ : ℝ) + 1 ≤ (k₂ : ℝ) := by exact_mod_cast Int.add_one_le_iff.2 hlt
        linarith [h1.2.2, h2.2.1]
      · have : (k₂ : ℝ) + 1 ≤ (k₁ : ℝ) := by exact_mod_cast Int.add_one_le_iff.2 hgt
        linarith [h2.2.2, h1.2.1]
    conv_lhs => rw [hunion]
    rw [MeasureTheory.integral_biUnion_finset active
      (fun k _ => hE_meas.inter measurableSet_Ico) hdisj
      (fun k _ => hint_E.mono_set Set.inter_subset_left)]
  have hpiece : ∀ k ∈ active, ∫ t in (E ∩ Set.Ico (k : ℝ) ((k : ℝ) + 1)), g t ≤ g (pick k) + ε := by
    intro k hk
    have hmeas_le : volume (E ∩ Set.Ico (k : ℝ) ((k : ℝ) + 1)) ≤ 1 := by
      calc volume (E ∩ Set.Ico (k : ℝ) ((k : ℝ) + 1))
          ≤ volume (Set.Ico (k : ℝ) ((k : ℝ) + 1)) := measure_mono Set.inter_subset_right
        _ = ENNReal.ofReal (((k : ℝ) + 1) - (k : ℝ)) := Real.volume_Ico
        _ = 1 := by simp
    have hfin : volume (E ∩ Set.Ico (k : ℝ) ((k : ℝ) + 1)) ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top hmeas_le
    calc ∫ t in (E ∩ Set.Ico (k : ℝ) ((k : ℝ) + 1)), g t
        ≤ ∫ _t in (E ∩ Set.Ico (k : ℝ) ((k : ℝ) + 1)), (g (pick k) + ε) :=
          MeasureTheory.setIntegral_mono_on (hint_E.mono_set Set.inter_subset_left)
            (integrableOn_const hfin) (hE_meas.inter measurableSet_Ico) (hpick_spec k hk).2
      _ = (volume (E ∩ Set.Ico (k : ℝ) ((k : ℝ) + 1))).toReal * (g (pick k) + ε) := by
          rw [MeasureTheory.setIntegral_const, smul_eq_mul]; rfl
      _ ≤ 1 * (g (pick k) + ε) := by
          apply mul_le_mul_of_nonneg_right _ (by linarith [hg_nn (pick k)])
          exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hmeas_le)
      _ = g (pick k) + ε := one_mul _
  have hsum_split : ∑ k ∈ active, g (pick k) = (∑ t ∈ 𝒯₀, g t) + (∑ t ∈ 𝒯₁, g t) := by
    have hdisj : Disjoint act0 act1 := Finset.disjoint_filter.2 fun _ _ h1 h2 => h2 h1
    have hunion : act0 ∪ act1 = active := Finset.filter_union_filter_not_eq _ _
    rw [← hunion, Finset.sum_union hdisj, hws0.2.2, hws1.2.2]
  have hε_sum : ∑ _k ∈ active, ε ≤ 1 := by
    rw [Finset.sum_const, nsmul_eq_mul]
    have hle : (active.card : ℝ) ≤ (Iks.card : ℝ) := by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
    calc (active.card : ℝ) * ε ≤ (Iks.card : ℝ) * (1 / (Iks.card : ℝ)) := by gcongr
      _ = 1 := by field_simp
  calc ∫ t in E, g t
      ≤ ∑ k ∈ active, ∫ t in (E ∩ Set.Ico (k : ℝ) ((k : ℝ) + 1)), g t := hsub_int
    _ ≤ ∑ k ∈ active, (g (pick k) + ε) := Finset.sum_le_sum hpiece
    _ = (∑ k ∈ active, g (pick k)) + ∑ _k ∈ active, ε := Finset.sum_add_distrib
    _ ≤ (∑ t ∈ 𝒯₀, g t) + (∑ t ∈ 𝒯₁, g t) + 1 := by rw [hsum_split]; linarith

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 →
    OMA.R_Erdos67_erdos_67_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.H2 := by
  rintro ⟨C₁, P₀₁, X₁₁, hC₁, hCard⟩ ⟨C₂, hC₂, hHM⟩
  refine ⟨2 * C₂ * (1 + C₁) + 2, P₀₁, max X₁₁ (Real.exp (Real.exp 1000)), by positivity, ?_⟩
  intro X P₁ Q₁ T hX hP₀ hlogQ hPQ hQX hT1 hTX Pj Qj Jset PU QU HU f b hf hb T₁ hT₁_meas hT₁_sub sm v hv Qp
  have hX11 : X₁₁ ≤ X := le_trans (le_max_left _ _) hX
  have hXee : Real.exp (Real.exp 1000) ≤ X := le_trans (le_max_right _ _) hX
  have hlogX_ge : Real.exp 1000 ≤ Real.log X := by
    rw [← Real.log_exp (Real.exp 1000)]; exact Real.log_le_log (Real.exp_pos _) hXee
  have hllX_ge : (1000 : ℝ) ≤ Real.log (Real.log X) := by
    rw [← Real.log_exp 1000]; exact Real.log_le_log (Real.exp_pos _) hlogX_ge
  have hlogX_pos : 0 < Real.log X := lt_of_lt_of_le (Real.exp_pos _) hlogX_ge
  have hX_pos : 0 < X := lt_of_lt_of_le (Real.exp_pos _) hXee
  set E : Set ℝ := {t ∈ T₁ | (∀ j ∈ Jset, ¬ sm j t) ∧ ‖Qp t‖ < 1 / Real.log X ^ (100 : ℕ)}
  set Z : ℝ := X * Real.exp (-(v : ℝ) / HU)
  set Rp : ℝ → ℂ := fun t => ∑ m ∈ Finset.Icc ⌈Z⌉₊ ⌊2 * Z⌋₊, b m * (m : ℂ) ^ (-(1 + Complex.I * t))
  -- Lower bound Z ≥ X^(99/100) ≥ 1
  have hZ_ge : X ^ (99 / 100 : ℝ) ≤ Z := by
    have hv_le : (v : ℝ) / HU ≤ Real.log X / Real.log (Real.log X) := by
      have hHU_pos : 0 < HU := Real.rpow_pos_of_pos hlogX_pos _
      rw [div_le_iff₀ hHU_pos]
      have hv2 : (v : ℝ) ≤ (⌊HU * Real.log QU⌋₊ : ℝ) := by exact_mod_cast (Finset.mem_Icc.1 hv).2
      have hlogQU : Real.log QU = Real.log X / Real.log (Real.log X) := Real.log_exp _
      have hfl := Nat.floor_le (by rw [hlogQU]; positivity : 0 ≤ HU * Real.log QU)
      have htr : (v : ℝ) ≤ HU * Real.log QU := hv2.trans hfl
      rw [hlogQU] at htr
      linarith
    have hdiv_le : Real.log X / Real.log (Real.log X) ≤ (1 / 100 : ℝ) * Real.log X := by
      rw [div_le_iff₀ (by linarith)]; nlinarith
    calc X ^ (99 / 100 : ℝ) = X * Real.exp (-(1 / 100 : ℝ) * Real.log X) := by
          rw [Real.rpow_def_of_pos hX_pos, show X = Real.exp (Real.log X) from (Real.exp_log hX_pos).symm,
            ← Real.exp_add]; congr 1; rw [Real.log_exp]; ring
      _ ≤ X * Real.exp (-(v : ℝ) / HU) := by
          gcongr; rw [neg_div]; linarith
  have hZ_ge1 : 1 ≤ Z := by
    have hX1 : 1 ≤ X := by linarith [Real.add_one_le_exp (Real.exp 1000)]
    exact (Real.one_le_rpow hX1 (by norm_num)).trans hZ_ge
  -- Measurability of E
  have hQ_cont : Continuous Qp := dirpoly_cont _ _ fun p hp => (Finset.mem_filter.1 hp).2.pos
  have hR_cont : Continuous Rp := dirpoly_cont _ _ fun m hm =>
    lt_of_lt_of_le (Nat.ceil_pos.2 (by linarith)) (Finset.mem_Icc.1 hm).1
  have hsm_meas : ∀ j : ℕ, MeasurableSet {t : ℝ | sm j t} := by
    intro j
    let Hj := (j : ℝ) ^ 2 * P₁ ^ (1 / 12 : ℝ) / Real.log Q₁ ^ (1 / 3 : ℝ)
    have heq : {t : ℝ | sm j t} =
        ⋂ w ∈ Finset.Icc ⌊Hj * Real.log (Pj j)⌋₊ ⌊Hj * Real.log (Qj j)⌋₊,
          {t : ℝ | ‖∑ p ∈ (Finset.Icc ⌈max (Pj j) (Real.exp ((w : ℝ) / Hj))⌉₊
              ⌊min (Qj j) (Real.exp (((w + 1 : ℕ) : ℝ) / Hj))⌋₊).filter Nat.Prime,
              f p * (p : ℂ) ^ (-(1 + Complex.I * t))‖ ≤
              Real.exp (-(1 / 4 - (1 / 12 : ℝ) * (1 + 1 / (2 * (j : ℝ)))) * (w : ℝ) / Hj)} := by
      ext t; simp [sm, Hj]
    rw [heq]
    exact Finset.measurableSet_biInter _ fun w _ =>
      measurableSet_le (dirpoly_cont _ _ fun p hp => (Finset.mem_filter.1 hp).2.pos).norm.measurable measurable_const
  have hE_meas : MeasurableSet E := by
    have heq : E = T₁ ∩ (⋂ j ∈ Jset, ({t | sm j t})ᶜ) ∩ {t | ‖Qp t‖ < 1 / Real.log X ^ (100 : ℕ)} := by
      ext t; simp only [E, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter, Set.mem_compl_iff]; tauto
    rw [heq]
    exact (hT₁_meas.inter (Finset.measurableSet_biInter _ fun j _ => (hsm_meas j).compl)).inter
      (measurableSet_lt hQ_cont.norm.measurable measurable_const)
  have hE_sub : E ⊆ Set.Icc (-T) T := fun t ht => hT₁_sub ht.1
  -- Pull out ‖Qp t‖^2 ≤ 1 / (log X)^200 on E
  have hpull : ∫ t in E, ‖Qp t * Rp t‖ ^ 2 ≤ (1 / Real.log X ^ (200 : ℕ)) * ∫ t in E, ‖Rp t‖ ^ 2 := by
    rw [← MeasureTheory.integral_const_mul]
    refine MeasureTheory.setIntegral_mono_on
      (((hQ_cont.mul hR_cont).norm.pow 2).continuousOn.integrableOn_Icc.mono_set hE_sub)
      (((hR_cont.norm.pow 2).continuousOn.integrableOn_Icc.mono_set hE_sub).const_mul _) hE_meas
      fun t ht => ?_
    rw [norm_mul, mul_pow]
    have hq2 : ‖Qp t‖ ^ 2 ≤ 1 / Real.log X ^ (200 : ℕ) := by
      have h1 := pow_le_pow_left₀ (norm_nonneg _) ht.2.2.le 2
      rw [div_pow, one_pow, ← pow_mul] at h1; exact h1
    exact mul_le_mul_of_nonneg_right hq2 (sq_nonneg _)
  -- Discretize ∫_E ‖Rp t‖^2 into 𝒯₀, 𝒯₁
  obtain ⟨𝒯₀, 𝒯₁, h𝒯₀E, h𝒯₀ws, h𝒯₁E, h𝒯₁ws, hdisc⟩ :=
    discretize_integral hT1 hE_meas hE_sub (hR_cont.norm.pow 2) (fun _ => sq_nonneg _)
  -- Bound ∑_{t ∈ 𝒯} ‖Rp t‖^2 ≤ C₂ * (1 + C₁) for each 1-well-spaced 𝒯 ⊆ E
  have h𝒯_bd : ∀ 𝒯 : Finset ℝ, (∀ t ∈ 𝒯, t ∈ E) →
      (∀ t₁ ∈ 𝒯, ∀ t₂ ∈ 𝒯, t₁ ≠ t₂ → 1 ≤ |t₁ - t₂|) →
      ∑ t ∈ 𝒯, ‖Rp t‖ ^ 2 ≤ C₂ * (1 + C₁) := by
    intro 𝒯 h𝒯E h𝒯ws
    have hcard := hCard X P₁ Q₁ T hX11 hP₀ hlogQ hPQ hQX hT1 hTX f hf 𝒯
      (fun t ht => ⟨hE_sub (h𝒯E t ht), (h𝒯E t ht).2.1⟩) h𝒯ws
    have hhm := hHM Z T hZ_ge1 hT1 b hb 𝒯 (fun t ht => hE_sub (h𝒯E t ht)) h𝒯ws
    -- Show X^(48/100) * √T * log(2T) / Z ≤ 1
    have hrat : X ^ (48 / 100 : ℝ) * Real.sqrt T * Real.log (2 * T) / Z ≤ 1 := by
      rw [div_le_one (by linarith)]
      have hsqrt : Real.sqrt T ≤ X ^ (50 / 100 : ℝ) := by
        rw [Real.sqrt_eq_rpow]
        have hhalf : (1 / 2 : ℝ) = (50 / 100 : ℝ) := by norm_num
        rw [hhalf]
        exact Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)
      have hlogT : Real.log (2 * T) ≤ X ^ (1 / 100 : ℝ) := by
        have h1 : Real.log (2 * T) ≤ Real.log X := Real.log_le_log (by linarith) (by linarith)
        have h2 : Real.log (X ^ (1 / 100 : ℝ)) ≤ X ^ (1 / 100 : ℝ) := by
          have := Real.add_one_le_exp (Real.log (X ^ (1 / 100 : ℝ)))
          rw [Real.exp_log (Real.rpow_pos_of_pos hX_pos _)] at this; linarith
        rw [Real.log_rpow hX_pos] at h2
        -- Wait: we need Real.log X ≤ X^(1/100), not 100 * X^(1/100)!
        -- Since log X ≥ exp 1000, X^(1/200) ≥ exp((1/200) exp 1000) ≫ 200, so log X ≤ 200 * X^(1/200) ≤ X^(1/100)!
        set w := X ^ (1 / 200 : ℝ)
        have hw_pos : 0 < w := Real.rpow_pos_of_pos hX_pos _
        have hw_sq : w * w = X ^ (1 / 100 : ℝ) := by simp only [w, ← Real.rpow_add hX_pos]; norm_num
        have hlogw : Real.log w ≤ w := by
          have := Real.add_one_le_exp (Real.log w); rw [Real.exp_log hw_pos] at this; linarith
        have hlogw_eq : Real.log w = (1 / 200 : ℝ) * Real.log X := by simp only [w, Real.log_rpow hX_pos]
        have hw_ge200 : (200 : ℝ) ≤ w := by
          have h1 : (200 : ℝ) ≤ (1 / 200 : ℝ) * Real.log X := by
            have : (40000 : ℝ) ≤ Real.exp 1000 := by
              have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
              calc (40000 : ℝ) ≤ (2 : ℝ) ^ 20 := by norm_num
                _ ≤ (2 : ℝ) ^ 1000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
                _ ≤ (Real.exp 1) ^ 1000 := pow_le_pow_left₀ (by norm_num) h2e 1000
                _ = Real.exp 1000 := by rw [← Real.exp_nat_mul]; norm_num
            linarith
          have h2 : (1 / 200 : ℝ) * Real.log X ≤ Real.exp ((1 / 200 : ℝ) * Real.log X) := by
            linarith [Real.add_one_le_exp ((1 / 200 : ℝ) * Real.log X)]
          have h3 : Real.exp ((1 / 200 : ℝ) * Real.log X) = w := by
            simp only [w, Real.rpow_def_of_pos hX_pos]; congr 1; ring
          linarith
        have : Real.log X ≤ w * w := by nlinarith
        linarith
      have hlogT_nn : 0 ≤ Real.log (2 * T) := Real.log_nonneg (by linarith)
      calc X ^ (48 / 100 : ℝ) * Real.sqrt T * Real.log (2 * T)
          ≤ X ^ (48 / 100 : ℝ) * X ^ (50 / 100 : ℝ) * X ^ (1 / 100 : ℝ) := by gcongr
        _ = X ^ (99 / 100 : ℝ) := by rw [← Real.rpow_add hX_pos, ← Real.rpow_add hX_pos]; norm_num
        _ ≤ Z := hZ_ge
    calc ∑ t ∈ 𝒯, ‖Rp t‖ ^ 2
        ≤ C₂ * (1 + (𝒯.card : ℝ) * Real.sqrt T * Real.log (2 * T) / Z) := hhm
      _ ≤ C₂ * (1 + (C₁ * X ^ (48 / 100 : ℝ)) * Real.sqrt T * Real.log (2 * T) / Z) := by
          gcongr; exact Real.log_nonneg (by linarith)
      _ = C₂ * (1 + C₁ * (X ^ (48 / 100 : ℝ) * Real.sqrt T * Real.log (2 * T) / Z)) := by ring
      _ ≤ C₂ * (1 + C₁ * 1) := by gcongr
      _ = C₂ * (1 + C₁) := by ring
  have hlogX_ge1 : 1 ≤ Real.log X := by linarith [Real.add_one_le_exp (1000 : ℝ)]
  have hpow_le : 1 / Real.log X ^ (200 : ℕ) ≤ 1 / Real.log X ^ (199 : ℕ) :=
    one_div_le_one_div_of_le (pow_pos hlogX_pos 199) (pow_le_pow_right₀ hlogX_ge1 (by norm_num))
  have hRp_eq : ∀ t : ℝ, ∑ m ∈ Finset.Icc ⌈Z⌉₊ ⌊2 * X * Real.exp (-(v : ℝ) / HU)⌋₊,
      b m * (m : ℂ) ^ (-(1 + Complex.I * t)) = Rp t := by
    intro t
    have h2Z : 2 * X * Real.exp (-(v : ℝ) / HU) = 2 * Z := by simp only [Z]; ring
    simp only [Rp, h2Z]
  have hcongr_lhs : ∫ t in E, ‖Qp t * ∑ m ∈ Finset.Icc ⌈Z⌉₊ ⌊2 * X * Real.exp (-(v : ℝ) / HU)⌋₊,
      b m * (m : ℂ) ^ (-(1 + Complex.I * t))‖ ^ 2 = ∫ t in E, ‖Qp t * Rp t‖ ^ 2 :=
    MeasureTheory.setIntegral_congr_fun hE_meas fun t _ => by rw [hRp_eq t]
  rw [hcongr_lhs]
  calc ∫ t in E, ‖Qp t * Rp t‖ ^ 2
      ≤ (1 / Real.log X ^ (200 : ℕ)) * ∫ t in E, ‖Rp t‖ ^ 2 := hpull
    _ ≤ (1 / Real.log X ^ (200 : ℕ)) * ((∑ t ∈ 𝒯₀, ‖Rp t‖ ^ 2) + (∑ t ∈ 𝒯₁, ‖Rp t‖ ^ 2) + 1) :=
        mul_le_mul_of_nonneg_left hdisc (by positivity)
    _ ≤ (1 / Real.log X ^ (200 : ℕ)) * (C₂ * (1 + C₁) + C₂ * (1 + C₁) + 1) := by
        gcongr
        · exact h𝒯_bd 𝒯₀ h𝒯₀E h𝒯₀ws
        · exact h𝒯_bd 𝒯₁ h𝒯₁E h𝒯₁ws
    _ ≤ (1 / Real.log X ^ (199 : ℕ)) * (2 * C₂ * (1 + C₁) + 2) := by
        have h1 : C₂ * (1 + C₁) + C₂ * (1 + C₁) + 1 ≤ 2 * C₂ * (1 + C₁) + 2 := by linarith
        exact mul_le_mul hpow_le h1 (by positivity) (by positivity)
    _ = (2 * C₂ * (1 + C₁) + 2) / Real.log X ^ (199 : ℕ) := by ring

end OMA.R_Erdos67_erdos_67_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1
