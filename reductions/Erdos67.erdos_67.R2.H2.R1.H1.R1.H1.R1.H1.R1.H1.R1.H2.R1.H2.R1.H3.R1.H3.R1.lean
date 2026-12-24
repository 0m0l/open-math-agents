import OMAReductions.R_Erdos67_erdos_67_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1
import Mathlib

/-!
# Reduction of `Erdos67.erdos_67.R2.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H3.R1.H3`
(Large-`Q_{v, H_U}` prime mean square over `𝒰_L`)

We discretize `𝒰_L ⊆ [-T, T]` into two 1-well-spaced finite subsets (even and odd unit intervals)
with tolerance `δ = 1 / (HU * (log PU)^2)`, reducing `∫_{𝒰_L} ‖Q_{v, H_U}‖^2` to:
1. (`H1`) Large-values cardinality bound `|𝒯_L| ≤ exp((log X)^(1/40))` for 1-well-spaced `𝒯_L ⊆ 𝒰_L`
   (elementary via `2k`-th moment of `Q_{v, H_U}`).
2. (`H2`) Halász–Montgomery for primes in `[e^{v/H_U}, e^{(v+1)/H_U}]` over 1-well-spaced `𝒯_L`
   with `|𝒯_L| ≤ exp((log X)^(1/40))`.
-/

open Finset MeasureTheory Set
open scoped Classical

namespace OMA.R_Erdos67_erdos_67_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1

/-- Large-values cardinality bound for 1-well-spaced `𝒯_L ⊆ {t ∈ [-T, T] : ‖Q_{v, H_U}(t)‖ ≥ (log X)^(-100)}`. -/
def H1 : Prop :=
  ∃ X₁ : ℝ, ∀ X T : ℝ, X₁ ≤ X → 1 ≤ T → T ≤ X / 2 →
    let PU := Real.exp (Real.log X ^ (9799 / 10000 : ℝ))
    let QU := Real.exp (Real.log X / Real.log (Real.log X))
    let HU := Real.log X ^ (201 / 10000 : ℝ)
    ∀ f : ℕ → ℂ, (∀ n, ‖f n‖ ≤ 1) →
    ∀ v ∈ Finset.Icc ⌊HU * Real.log PU⌋₊ ⌊HU * Real.log QU⌋₊,
    ∀ 𝒯 : Finset ℝ, (∀ t ∈ 𝒯, t ∈ Set.Icc (-T) T ∧
      1 / Real.log X ^ (100 : ℕ) ≤
        ‖∑ p ∈ (Finset.Icc ⌈max PU (Real.exp ((v : ℝ) / HU))⌉₊
            ⌊min QU (Real.exp (((v + 1 : ℕ) : ℝ) / HU))⌋₊).filter Nat.Prime,
          f p * (p : ℂ) ^ (-(1 + Complex.I * t))‖) →
    (∀ t₁ ∈ 𝒯, ∀ t₂ ∈ 𝒯, t₁ ≠ t₂ → 1 ≤ |t₁ - t₂|) →
    (𝒯.card : ℝ) ≤ Real.exp (Real.log X ^ (1 / 40 : ℝ))

/-- Halász–Montgomery inequality for prime Dirichlet polynomials `Q_{v, H_U}` on small well-spaced sets. -/
def H2 : Prop :=
  ∃ C X₁ : ℝ, 0 < C ∧ ∀ X T : ℝ, X₁ ≤ X → 1 ≤ T → T ≤ X / 2 →
    let PU := Real.exp (Real.log X ^ (9799 / 10000 : ℝ))
    let QU := Real.exp (Real.log X / Real.log (Real.log X))
    let HU := Real.log X ^ (201 / 10000 : ℝ)
    ∀ f : ℕ → ℂ, (∀ n, ‖f n‖ ≤ 1) →
    ∀ v ∈ Finset.Icc ⌊HU * Real.log PU⌋₊ ⌊HU * Real.log QU⌋₊,
    ∀ 𝒯 : Finset ℝ, (∀ t ∈ 𝒯, t ∈ Set.Icc (-T) T) →
    (∀ t₁ ∈ 𝒯, ∀ t₂ ∈ 𝒯, t₁ ≠ t₂ → 1 ≤ |t₁ - t₂|) →
    (𝒯.card : ℝ) ≤ Real.exp (Real.log X ^ (1 / 40 : ℝ)) →
    ∑ t ∈ 𝒯, ‖∑ p ∈ (Finset.Icc ⌈max PU (Real.exp ((v : ℝ) / HU))⌉₊
        ⌊min QU (Real.exp (((v + 1 : ℕ) : ℝ) / HU))⌋₊).filter Nat.Prime,
      f p * (p : ℂ) ^ (-(1 + Complex.I * t))‖ ^ 2 ≤
      C / (HU * Real.log PU ^ 2)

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

/-- Even/odd unit-interval discretization with arbitrary tolerance `δ > 0`. -/
lemma discretize_integral_tol {T δ : ℝ} (hT : 1 ≤ T) (hδ : 0 < δ) {E : Set ℝ}
    (hE_meas : MeasurableSet E) (hE_sub : E ⊆ Set.Icc (-T) T)
    {g : ℝ → ℝ} (hg_cont : Continuous g) (hg_nn : ∀ t, 0 ≤ g t) :
    ∃ 𝒯₀ 𝒯₁ : Finset ℝ,
      (∀ t ∈ 𝒯₀, t ∈ E) ∧ (∀ t₁ ∈ 𝒯₀, ∀ t₂ ∈ 𝒯₀, t₁ ≠ t₂ → 1 ≤ |t₁ - t₂|) ∧
      (∀ t ∈ 𝒯₁, t ∈ E) ∧ (∀ t₁ ∈ 𝒯₁, ∀ t₂ ∈ 𝒯₁, t₁ ≠ t₂ → 1 ≤ |t₁ - t₂|) ∧
      ∫ t in E, g t ≤ (∑ t ∈ 𝒯₀, g t) + (∑ t ∈ 𝒯₁, g t) + δ := by
  set K : ℕ := ⌈T⌉₊
  set Iks : Finset ℤ := Finset.Icc (-(K : ℤ)) (K : ℤ)
  have hIks_card : 1 ≤ Iks.card := Finset.card_pos.2 ⟨0, Finset.mem_Icc.2 ⟨by omega, by omega⟩⟩
  have hcov : E ⊆ ⋃ k ∈ Iks, (E ∩ Set.Ico (k : ℝ) ((k : ℝ) + 1)) := by
    intro t ht
    have htT := hE_sub ht
    simp only [Set.mem_iUnion]
    refine ⟨⌊t⌋, ?_, ht, Int.floor_le t, Int.lt_floor_add_one t⟩
    rw [Finset.mem_Icc]
    have hK : T ≤ (K : ℝ) := Nat.le_ceil T
    have h1 : ((-(K : ℤ) : ℤ) : ℝ) ≤ t := by push_cast; linarith [htT.1]
    have h2 : t ≤ (K : ℝ) := by linarith [htT.2]
    exact ⟨Int.le_floor.2 h1, by exact_mod_cast (Int.floor_le t).trans h2⟩
  set ε : ℝ := δ / (Iks.card : ℝ)
  have hε_pos : 0 < ε := by positivity
  have hbdd : BddAbove (g '' Set.Icc (-T) T) := isCompact_Icc.bddAbove_image hg_cont.continuousOn
  have hpick : ∀ k ∈ Iks, (E ∩ Set.Ico (k : ℝ) ((k : ℝ) + 1)).Nonempty →
      ∃ t ∈ E ∩ Set.Ico (k : ℝ) ((k : ℝ) + 1),
        ∀ x ∈ E ∩ Set.Ico (k : ℝ) ((k : ℝ) + 1), g x ≤ g t + ε := by
    intro k _ hne
    set S := g '' (E ∩ Set.Ico (k : ℝ) ((k : ℝ) + 1))
    have hSne : S.Nonempty := hne.image g
    have hSbdd : BddAbove S := hbdd.mono (Set.image_mono fun x hx => hE_sub hx.1)
    obtain ⟨y, hyS, hylt⟩ := exists_lt_of_lt_csSup hSne (by linarith : sSup S - ε < sSup S)
    rcases hyS with ⟨t, ht, rfl⟩
    refine ⟨t, ht, fun x hx => ?_⟩
    linarith [le_csSup hSbdd ⟨x, hx, rfl⟩]
  let active : Finset ℤ := Iks.filter (fun k : ℤ => (E ∩ Set.Ico (k : ℝ) ((k : ℝ) + 1)).Nonempty)
  let pick : ℤ → ℝ := fun k =>
    if h : k ∈ Iks ∧ (E ∩ Set.Ico (k : ℝ) ((k : ℝ) + 1)).Nonempty
    then Classical.choose (hpick k h.1 h.2) else 0
  have hpick_spec : ∀ k ∈ active,
      pick k ∈ E ∩ Set.Ico (k : ℝ) ((k : ℝ) + 1) ∧
      ∀ x ∈ E ∩ Set.Ico (k : ℝ) ((k : ℝ) + 1), g x ≤ g (pick k) + ε := by
    intro k hk
    have h1 : k ∈ Iks ∧ (E ∩ Set.Ico (k : ℝ) ((k : ℝ) + 1)).Nonempty := Finset.mem_filter.1 hk
    simp only [pick, dif_pos h1]; exact Classical.choose_spec (hpick k h1.1 h1.2)
  let act0 := active.filter (fun k => Even k)
  let act1 := active.filter (fun k => ¬ Even k)
  let 𝒯₀ := act0.image pick
  let 𝒯₁ := act1.image pick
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
      rw [heq] at h1
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : (k₁ : ℝ) + 1 ≤ (k₂ : ℝ) := by exact_mod_cast Int.add_one_le_iff.2 hlt
        linarith [h1.2, h2.1]
      · have : (k₂ : ℝ) + 1 ≤ (k₁ : ℝ) := by exact_mod_cast Int.add_one_le_iff.2 hgt
        linarith [h2.2, h1.1]
    refine ⟨?_, ?_, (Finset.sum_image hinj).symm⟩
    · intro t ht; rcases Finset.mem_image.1 ht with ⟨k, hk, rfl⟩; exact (hpick_spec k (hA hk)).1.1
    · intro t₁ ht₁ t₂ ht₂ hne
      rcases Finset.mem_image.1 ht₁ with ⟨k₁, hk₁, rfl⟩
      rcases Finset.mem_image.1 ht₂ with ⟨k₂, hk₂, rfl⟩
      have hkne : k₁ ≠ k₂ := fun h => hne (by rw [h])
      have h1 := (hpick_spec k₁ (hA hk₁)).1.2
      have h2 := (hpick_spec k₂ (hA hk₂)).1.2
      have hg2 : 2 ≤ |k₁ - k₂| := hgap k₁ hk₁ k₂ hk₂ hkne
      rcases lt_or_gt_of_ne hkne with hlt | hgt
      · have hle : (k₁ : ℝ) + 2 ≤ (k₂ : ℝ) := by
          have : k₁ + 2 ≤ k₂ := by rw [abs_of_neg (sub_neg.2 hlt)] at hg2; omega
          exact_mod_cast this
        rw [abs_sub_comm, abs_of_nonneg (by linarith [h1.2, h2.1])]; linarith [h1.2, h2.1]
      · have hle : (k₂ : ℝ) + 2 ≤ (k₁ : ℝ) := by
          have : k₂ + 2 ≤ k₁ := by rw [abs_of_pos (sub_pos.2 hgt)] at hg2; omega
          exact_mod_cast this
        rw [abs_of_nonneg (by linarith [h2.2, h1.1])]; linarith [h2.2, h1.1]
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
    rcases Int.not_even_iff_odd.1 (Finset.mem_filter.1 hk₁).2 with ⟨a, rfl⟩
    rcases Int.not_even_iff_odd.1 (Finset.mem_filter.1 hk₂).2 with ⟨b, rfl⟩
    have : a ≠ b := fun h => hne (by rw [h])
    have : (2 * a + 1) - (2 * b + 1) = 2 * (a - b) := by ring
    rw [this, abs_mul, abs_of_nonneg (by norm_num : (0 : ℤ) ≤ 2)]
    have : 1 ≤ |a - b| := by
      rcases lt_or_gt_of_ne ‹a ≠ b› with h | h
      · rw [abs_of_neg (by omega)]; omega
      · rw [abs_of_pos (by omega)]; omega
    omega
  refine ⟨𝒯₀, 𝒯₁, hws0.1, hws0.2.1, hws1.1, hws1.2.1, ?_⟩
  have hint_E : IntegrableOn g E volume := hg_cont.continuousOn.integrableOn_Icc.mono_set hE_sub
  have hsub_int : ∫ t in E, g t ≤ ∑ k ∈ active, ∫ t in (E ∩ Set.Ico (k : ℝ) ((k : ℝ) + 1)), g t := by
    have hunion : E = ⋃ k ∈ active, (E ∩ Set.Ico (k : ℝ) ((k : ℝ) + 1)) := by
      ext t; constructor
      · intro ht
        have := hcov ht; simp only [Set.mem_iUnion] at this ⊢
        rcases this with ⟨k, hk, hmem⟩
        exact ⟨k, Finset.mem_filter.2 ⟨hk, ⟨t, hmem⟩⟩, hmem⟩
      · intro ht; simp only [Set.mem_iUnion] at ht; rcases ht with ⟨_, _, hmem⟩; exact hmem.1
    have hdisj : (active : Set ℤ).PairwiseDisjoint (fun k => E ∩ Set.Ico (k : ℝ) ((k : ℝ) + 1)) := by
      intro k₁ _ k₂ _ hne; rw [Function.onFun, Set.disjoint_left]; intro t h1 h2
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : (k₁ : ℝ) + 1 ≤ (k₂ : ℝ) := by exact_mod_cast Int.add_one_le_iff.2 hlt
        linarith [h1.2.2, h2.2.1]
      · have : (k₂ : ℝ) + 1 ≤ (k₁ : ℝ) := by exact_mod_cast Int.add_one_le_iff.2 hgt
        linarith [h2.2.2, h1.2.1]
    conv_lhs => rw [hunion]
    rw [MeasureTheory.integral_biUnion_finset active (fun k _ => hE_meas.inter measurableSet_Ico) hdisj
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
    rw [← Finset.filter_union_filter_not_eq (fun k => Even k) active, Finset.sum_union hdisj, hws0.2.2, hws1.2.2]
  have hε_sum : ∑ _k ∈ active, ε ≤ δ := by
    rw [Finset.sum_const, nsmul_eq_mul]
    have hle : (active.card : ℝ) ≤ (Iks.card : ℝ) := by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
    calc (active.card : ℝ) * ε ≤ (Iks.card : ℝ) * (δ / (Iks.card : ℝ)) := by gcongr
      _ = δ := by field_simp
  calc ∫ t in E, g t
      ≤ ∑ k ∈ active, ∫ t in (E ∩ Set.Ico (k : ℝ) ((k : ℝ) + 1)), g t := hsub_int
    _ ≤ ∑ k ∈ active, (g (pick k) + ε) := Finset.sum_le_sum hpiece
    _ = (∑ k ∈ active, g (pick k)) + ∑ _k ∈ active, ε := Finset.sum_add_distrib
    _ ≤ (∑ t ∈ 𝒯₀, g t) + (∑ t ∈ 𝒯₁, g t) + δ := by rw [hsum_split]; linarith

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 →
    OMA.R_Erdos67_erdos_67_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.H3 := by
  rintro ⟨X₁₁, hCard⟩ ⟨C₂, X₁₂, hC₂, hHM⟩
  refine ⟨2 * C₂ + 1, 3, max (max X₁₁ X₁₂) (Real.exp (Real.exp 2)), by positivity, ?_⟩
  intro X P₁ Q₁ T hX hP₀ hlogQ hPQ hQX hT1 hTX Pj Qj Jset PU QU HU IU f hf1 hfm hfb T₁ hT₁_meas hT₁_sub isSmall USet QUp v hv
  have hX11 : X₁₁ ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hX
  have hX12 : X₁₂ ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hX
  have hXee : Real.exp (Real.exp 2) ≤ X := le_trans (le_max_right _ _) hX
  have hlogX_pos : 0 < Real.log X := lt_of_lt_of_le (Real.exp_pos 2) (by
    rw [← Real.log_exp (Real.exp 2)]; exact Real.log_le_log (Real.exp_pos _) hXee)
  have hHU_pos : 0 < HU := Real.rpow_pos_of_pos hlogX_pos _
  have hlogPU_pos : 0 < Real.log PU := by simp only [PU, Real.log_exp]; positivity
  set E : Set ℝ := {t ∈ USet | 1 / Real.log X ^ (100 : ℕ) ≤ ‖QUp v t‖}
  have hQ_cont : Continuous (QUp v) := dirpoly_cont _ _ fun p hp => (Finset.mem_filter.1 hp).2.pos
  have hisSmall_meas : ∀ j : ℕ, MeasurableSet {t : ℝ | isSmall j t} := by
    intro j
    let Hj := (j : ℝ) ^ 2 * P₁ ^ (1 / 12 : ℝ) / Real.log Q₁ ^ (1 / 3 : ℝ)
    let αj := 1 / 4 - (1 / 12 : ℝ) * (1 + 1 / (2 * (j : ℝ)))
    have heq : {t : ℝ | isSmall j t} =
        ⋂ w ∈ Finset.Icc ⌊Hj * Real.log (Pj j)⌋₊ ⌊Hj * Real.log (Qj j)⌋₊,
          {t : ℝ | ‖∑ p ∈ ((Finset.Icc ⌈max (Pj j) (Real.exp ((w : ℝ) / Hj))⌉₊
              ⌊min (Qj j) (Real.exp (((w + 1 : ℕ) : ℝ) / Hj))⌋₊).filter Nat.Prime),
              f p * (p : ℂ) ^ (-(1 + Complex.I * t))‖ ≤ Real.exp (-αj * (w : ℝ) / Hj)} := by
      ext t; simp [isSmall, Hj, αj]
    rw [heq]
    exact Finset.measurableSet_biInter _ fun w _ =>
      measurableSet_le (dirpoly_cont _ _ fun p hp => (Finset.mem_filter.1 hp).2.pos).norm.measurable measurable_const
  have hE_meas : MeasurableSet E := by
    have heq : E = T₁ ∩ (⋂ j ∈ Jset, ({t | isSmall j t})ᶜ) ∩ {t | 1 / Real.log X ^ (100 : ℕ) ≤ ‖QUp v t‖} := by
      ext t; simp only [E, USet, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter, Set.mem_compl_iff]
    rw [heq]
    exact (hT₁_meas.inter (Finset.measurableSet_biInter _ fun j _ => (hisSmall_meas j).compl)).inter
      (measurableSet_le measurable_const hQ_cont.norm.measurable)
  have hE_sub : E ⊆ Set.Icc (-T) T := fun t ht => hT₁_sub ht.1.1
  set δ : ℝ := 1 / (HU * Real.log PU ^ 2)
  obtain ⟨𝒯₀, 𝒯₁, h𝒯₀E, h𝒯₀ws, h𝒯₁E, h𝒯₁ws, hdisc⟩ :=
    discretize_integral_tol hT1 (by positivity : 0 < δ) hE_meas hE_sub (hQ_cont.norm.pow 2) (fun _ => sq_nonneg _)
  have h𝒯_bd : ∀ 𝒯 : Finset ℝ, (∀ t ∈ 𝒯, t ∈ E) →
      (∀ t₁ ∈ 𝒯, ∀ t₂ ∈ 𝒯, t₁ ≠ t₂ → 1 ≤ |t₁ - t₂|) →
      ∑ t ∈ 𝒯, ‖QUp v t‖ ^ 2 ≤ C₂ / (HU * Real.log PU ^ 2) := by
    intro 𝒯 h𝒯E h𝒯ws
    have hcard := hCard X T hX11 hT1 hTX f hfb v hv 𝒯
      (fun t ht => ⟨hE_sub (h𝒯E t ht), (h𝒯E t ht).2⟩) h𝒯ws
    exact hHM X T hX12 hT1 hTX f hfb v hv 𝒯 (fun t ht => hE_sub (h𝒯E t ht)) h𝒯ws hcard
  calc ∫ t in E, ‖QUp v t‖ ^ 2
      ≤ (∑ t ∈ 𝒯₀, ‖QUp v t‖ ^ 2) + (∑ t ∈ 𝒯₁, ‖QUp v t‖ ^ 2) + δ := hdisc
    _ ≤ C₂ / (HU * Real.log PU ^ 2) + C₂ / (HU * Real.log PU ^ 2) + 1 / (HU * Real.log PU ^ 2) :=
        add_le_add (add_le_add (h𝒯_bd 𝒯₀ h𝒯₀E h𝒯₀ws) (h𝒯_bd 𝒯₁ h𝒯₁E h𝒯₁ws)) le_rfl
    _ = (2 * C₂ + 1) / (HU * Real.log PU ^ 2) := by ring

end OMA.R_Erdos67_erdos_67_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1
