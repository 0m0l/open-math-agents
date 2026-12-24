import OMAReductions.R_Erdos100_erdos_100_variants_strong_R1_H2_R1_H2_R1
import Mathlib

/-!
Sub-reduction of Erdos100.erdos_100.variants.strong.R1.H2.R1.H2.R1.H3:

* H1: Square-grid pigeonhole close-pair bound: any finite planar set A with at least 2 points
  contains distinct p, q with dist p q <= 3 * diam A / sqrt (A.card).
* H2: Kanold's two-circle separation inequality: for any distinct p, q in A,
  A.card - 2 <= 2 * k * (2 * dist p q + 1), where k is the number of distinct positive distances.
* H3: Narrow-band core with 0 < eps < 1/4, (1 - 2*eps)*n < diam A, and k > (1/20)*sqrt n.
  main combines H1, H2, and positive homothety scaling to eliminate C and pinch diam A into
  the narrow band ((1 - 2*eps)*n, (1 - eps)*n).
-/

-- Credit: @bigdegenenergy

namespace OMA.R_Erdos100_erdos_100_variants_strong_R1_H2_R1_H2_R1_H3_R1

open Erdos100
open scoped EuclideanGeometry

private lemma smul_inj {lam : ℝ} (hlam : lam ≠ 0) :
    Function.Injective (fun p : ℝ² => lam • p) := by
  intro p q hpq
  have h := congrArg (fun x : ℝ² => lam⁻¹ • x) hpq
  simpa [smul_smul, hlam] using h

private lemma dist_smul_pos {lam : ℝ} (hlam : 0 ≤ lam) (p q : ℝ²) :
    dist (lam • p) (lam • q) = lam * dist p q := by
  rw [dist_smul₀, Real.norm_of_nonneg hlam]

private lemma collinear_of_smul_image {lam : ℝ} (hlam : lam ≠ 0) (S : Set ℝ²)
    (hcol : Collinear ℝ ((fun p : ℝ² => lam • p) '' S)) :
    Collinear ℝ S := by
  rw [collinear_iff_exists_forall_eq_smul_vadd] at hcol ⊢
  obtain ⟨p₀, v, hp⟩ := hcol
  refine ⟨lam⁻¹ • p₀, v, fun x hx => ?_⟩
  obtain ⟨r, hr⟩ := hp (lam • x) ⟨x, hx, rfl⟩
  refine ⟨r / lam, ?_⟩
  have h1 := congrArg (fun z : ℝ² => lam⁻¹ • z) hr
  simp only [vadd_eq_add, smul_add, smul_smul, inv_mul_cancel₀ hlam, one_smul] at h1
  rw [vadd_eq_add, h1, div_eq_mul_inv, mul_comm]

private lemma diam_smul_eq {lam : ℝ} (hlam : 0 < lam) (A : Finset ℝ²) :
    Metric.diam ((A.image (fun p : ℝ² => lam • p) : Finset ℝ²) : Set ℝ²) =
      lam * Metric.diam (A : Set ℝ²) := by
  apply le_antisymm
  · apply Metric.diam_le_of_forall_dist_le (mul_nonneg hlam.le Metric.diam_nonneg)
    intro x hx y hy
    rw [Finset.mem_coe, Finset.mem_image] at hx hy
    obtain ⟨p, hp, rfl⟩ := hx
    obtain ⟨q, hq, rfl⟩ := hy
    rw [dist_smul_pos hlam.le]
    exact mul_le_mul_of_nonneg_left
      (Metric.dist_le_diam_of_mem A.finite_toSet.isBounded hp hq) hlam.le
  · have hdiam_le : Metric.diam (A : Set ℝ²) ≤
        lam⁻¹ * Metric.diam ((A.image (fun p : ℝ² => lam • p) : Finset ℝ²) : Set ℝ²) := by
      apply Metric.diam_le_of_forall_dist_le (mul_nonneg (inv_nonneg.mpr hlam.le) Metric.diam_nonneg)
      intro p hp q hq
      have h1 : lam * dist p q ≤
          Metric.diam ((A.image (fun p : ℝ² => lam • p) : Finset ℝ²) : Set ℝ²) := by
        rw [← dist_smul_pos hlam.le]
        exact Metric.dist_le_diam_of_mem (A.image (fun p : ℝ² => lam • p)).finite_toSet.isBounded
          (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hp))
          (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hq))
      calc dist p q = lam⁻¹ * (lam * dist p q) := by field_simp [hlam.ne']
        _ ≤ lam⁻¹ * Metric.diam ((A.image (fun p : ℝ² => lam • p) : Finset ℝ²) : Set ℝ²) :=
            mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hlam.le)
    calc lam * Metric.diam (A : Set ℝ²)
        ≤ lam * (lam⁻¹ *
            Metric.diam ((A.image (fun p : ℝ² => lam • p) : Finset ℝ²) : Set ℝ²)) :=
          mul_le_mul_of_nonneg_left hdiam_le hlam.le
      _ = Metric.diam ((A.image (fun p : ℝ² => lam • p) : Finset ℝ²) : Set ℝ²) := by
          field_simp [hlam.ne']

private lemma sqrt_ncard_of_diam_lt
    (hclose : ∀ A : Finset ℝ², 2 ≤ A.card →
      ∃ p ∈ A, ∃ q ∈ A, p ≠ q ∧
        dist p q ≤ 3 * Metric.diam (A : Set ℝ²) / Real.sqrt (A.card : ℝ))
    (hkanold : ∀ A : Finset ℝ², Erdos100.DistancesSeparated A →
      ∀ p ∈ A, ∀ q ∈ A, p ≠ q →
      (A.card : ℝ) - 2 ≤
        2 * ({ d : ℝ | ∃ u ∈ A, ∃ v ∈ A, u ≠ v ∧ d = dist u v }.ncard : ℝ) *
          (2 * dist p q + 1))
    {n : ℕ} (hn10 : 10 ≤ n) {A : Finset ℝ²} (hcard : A.card = n)
    (hsep : Erdos100.DistancesSeparated A) (hdiam : Metric.diam (A : Set ℝ²) < n) :
    (1 / 20 : ℝ) * Real.sqrt n <
      ({ d : ℝ | ∃ p ∈ A, ∃ q ∈ A, p ≠ q ∧ d = dist p q }.ncard : ℝ) := by
  have hn2 : 2 ≤ A.card := by omega
  obtain ⟨p, hp, q, hq, hpq, hdist⟩ := hclose A hn2
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hdist_le : dist p q ≤ 3 * Real.sqrt n := by
    rw [hcard] at hdist
    have hle1 : 3 * Metric.diam (A : Set ℝ²) / Real.sqrt n ≤ 3 * (n : ℝ) / Real.sqrt n :=
      div_le_div_of_nonneg_right (by linarith) hsq_pos.le
    have heq : 3 * (n : ℝ) / Real.sqrt n = 3 * Real.sqrt n := by
      rw [div_eq_iff hsq_pos.ne']
      nlinarith [Real.mul_self_sqrt hn_pos.le]
    linarith
  have hkan := hkanold A hsep p hp q hq hpq
  rw [hcard] at hkan
  set k : ℝ := ({ d : ℝ | ∃ u ∈ A, ∃ v ∈ A, u ≠ v ∧ d = dist u v }.ncard : ℝ)
  by_contra hle
  push Not at hle
  have hk_nonneg : 0 ≤ k := Nat.cast_nonneg _
  have h2d_pos : 0 ≤ 2 * dist p q + 1 := by linarith [dist_nonneg (x := p) (y := q)]
  have hmul1 : 2 * k * (2 * dist p q + 1) ≤
      2 * ((1 / 20 : ℝ) * Real.sqrt n) * (6 * Real.sqrt n + 1) := by
    apply mul_le_mul
    · linarith
    · linarith
    · exact h2d_pos
    · linarith
  have hsq_n : Real.sqrt n * Real.sqrt n = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
  have hsq_le : Real.sqrt n ≤ (n : ℝ) := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    calc Real.sqrt n ≤ Real.sqrt ((n : ℝ) * (n : ℝ)) :=
          Real.sqrt_le_sqrt (by nlinarith)
      _ = (n : ℝ) := Real.sqrt_mul_self hn_pos.le
  have hbound : 2 * ((1 / 20 : ℝ) * Real.sqrt n) * (6 * Real.sqrt n + 1) =
      (3 / 5 : ℝ) * (n : ℝ) + (1 / 10 : ℝ) * Real.sqrt n := by
    have := hsq_n
    linarith [show 2 * ((1 / 20 : ℝ) * Real.sqrt n) * (6 * Real.sqrt n + 1) =
      (3 / 5 : ℝ) * (Real.sqrt n * Real.sqrt n) + (1 / 10 : ℝ) * Real.sqrt n by ring]
  have hn_real : (10 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn10
  linarith

def H1 : Prop :=
  ∀ A : Finset ℝ², 2 ≤ A.card →
    ∃ p ∈ A, ∃ q ∈ A, p ≠ q ∧
      dist p q ≤ 3 * Metric.diam (A : Set ℝ²) / Real.sqrt (A.card : ℝ)

def H2 : Prop :=
  ∀ A : Finset ℝ², Erdos100.DistancesSeparated A →
    ∀ p ∈ A, ∀ q ∈ A, p ≠ q →
    (A.card : ℝ) - 2 ≤
      2 * ({ d : ℝ | ∃ u ∈ A, ∃ v ∈ A, u ≠ v ∧ d = dist u v }.ncard : ℝ) *
        (2 * dist p q + 1)

def H3 : Prop :=
  ∀ ε > (0 : ℝ), ε < 1 / 4 →
    ∀ᶠ n : ℕ in Filter.atTop, ∀ A : Finset ℝ²,
      A.card = n → Erdos100.DistancesSeparated A →
      ¬ Collinear ℝ (A : Set ℝ²) →
      (∀ p ∈ A, ∀ q ∈ A, dist p q ≠ 1) →
      { d : ℝ | ∃ p ∈ A, ∃ q ∈ A, p ≠ q ∧ d = dist p q }.ncard < n - 1 →
      ({ d : ℝ | ∃ p ∈ A, ∃ q ∈ A, p ≠ q ∧ d = dist p q }.ncard : ℝ) < (1 - ε) * n →
      (∀ L : Finset ℝ², L ⊆ A → L.Nonempty → Collinear ℝ (L : Set ℝ²) →
        (L.card : ℝ) < (1 - ε) * n + 1) →
      (1 - 2 * ε) * n < Metric.diam (A : Set ℝ²) →
      (1 / 20 : ℝ) * Real.sqrt n <
        ({ d : ℝ | ∃ p ∈ A, ∃ q ∈ A, p ≠ q ∧ d = dist p q }.ncard : ℝ) →
      (1 - ε) * n ≤ Metric.diam (A : Set ℝ²)

theorem main :
    H1 → H2 → H3 → OMA.R_Erdos100_erdos_100_variants_strong_R1_H2_R1_H2_R1.H3 := by
  intro h1 h2 h3 C hC _hC1 ε hε hε1
  set ε₀ : ℝ := min ε (1 / 4)
  have hε₀_pos : 0 < ε₀ := lt_min hε (by norm_num)
  have hε₀_le : ε₀ ≤ ε := min_le_left _ _
  have hε₀_le4 : ε₀ ≤ 1 / 4 := min_le_right _ _
  set ε₁ : ℝ := ε₀ / 2
  have hε₁_pos : 0 < ε₁ := by simp only [ε₁]; linarith
  have hε₁_lt : ε₁ < 1 / 4 := by simp only [ε₁]; linarith
  have hε₁_le : ε₁ ≤ ε := by simp only [ε₁]; linarith
  set ε₂ : ℝ := ε₀ / 4
  have hε₂_pos : 0 < ε₂ := by simp only [ε₂]; linarith
  have hε₂_lt : ε₂ < 1 / 4 := by simp only [ε₂]; linarith
  have hε₂_le : ε₂ ≤ ε := by simp only [ε₂]; linarith
  filter_upwards [h3 ε₁ hε₁_pos hε₁_lt, h3 ε₂ hε₂_pos hε₂_lt, Filter.eventually_ge_atTop 10]
    with n hn₁ hn₂ hn10 A hcard hsep hcol hunit hncard hncard_lt hL hdiam
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  by_cases hwin : (1 - ε₁) * (n : ℝ) ≤ Metric.diam (A : Set ℝ²)
  · have hmul : (1 - ε) * (n : ℝ) ≤ (1 - ε₁) * (n : ℝ) := by nlinarith
    linarith
  · push Not at hwin
    have hdiam_lt_n : Metric.diam (A : Set ℝ²) < (n : ℝ) := by nlinarith
    have hk_gt : (1 / 20 : ℝ) * Real.sqrt n <
        ({ d : ℝ | ∃ p ∈ A, ∃ q ∈ A, p ≠ q ∧ d = dist p q }.ncard : ℝ) :=
      sqrt_ncard_of_diam_lt h1 h2 hn10 hcard hsep hdiam_lt_n
    by_cases hband : (1 - 2 * ε₁) * (n : ℝ) < Metric.diam (A : Set ℝ²)
    · have hncard_lt1 :
          ({ d : ℝ | ∃ p ∈ A, ∃ q ∈ A, p ≠ q ∧ d = dist p q }.ncard : ℝ) < (1 - ε₁) * n := by
        have : (1 - ε) * (n : ℝ) ≤ (1 - ε₁) * (n : ℝ) := by nlinarith
        linarith
      have hL1 : ∀ L : Finset ℝ², L ⊆ A → L.Nonempty → Collinear ℝ (L : Set ℝ²) →
          (L.card : ℝ) < (1 - ε₁) * n + 1 := by
        intro L hLA hLne hLcol
        have h := hL L hLA hLne hLcol
        have : (1 - ε) * (n : ℝ) ≤ (1 - ε₁) * (n : ℝ) := by nlinarith
        linarith
      have hge := hn₁ A hcard hsep hcol hunit hncard hncard_lt1 hL1 hband hk_gt
      linarith
    · push Not at hband
      have hdiam_pos : 0 < Metric.diam (A : Set ℝ²) := by
        have hCn : 0 < C * (n : ℝ) := mul_pos hC hn_pos
        linarith
      set lam : ℝ := (1 - 3 / 8 * ε₀) * (n : ℝ) / Metric.diam (A : Set ℝ²)
      have h1_lt_lam : 1 < lam := by
        rw [one_lt_div hdiam_pos]
        have hdiff : (1 - 2 * ε₁) * (n : ℝ) < (1 - 3 / 8 * ε₀) * (n : ℝ) := by
          rw [show (1 - 2 * ε₁) * (n : ℝ) = (1 - ε₀) * (n : ℝ) by simp only [ε₁]; ring]
          have hprod : 0 < ε₀ * (n : ℝ) := mul_pos hε₀_pos hn_pos
          linarith [show (1 - 3 / 8 * ε₀) * (n : ℝ) - (1 - ε₀) * (n : ℝ) = 5 / 8 * (ε₀ * (n : ℝ)) by ring]
        linarith
      have hlam_pos : 0 < lam := by linarith
      set B : Finset ℝ² := A.image (fun p : ℝ² => lam • p)
      have hB_card : B.card = n := by
        rw [Finset.card_image_of_injective A (smul_inj hlam_pos.ne'), hcard]
      have hB_sep : Erdos100.DistancesSeparated B := by
        intro p₁ q₁ p₂ q₂ hp₁ hq₁ hp₂ hq₂ hne
        rw [Finset.mem_image] at hp₁ hq₁ hp₂ hq₂
        obtain ⟨u₁, hu₁, rfl⟩ := hp₁
        obtain ⟨v₁, hv₁, rfl⟩ := hq₁
        obtain ⟨u₂, hu₂, rfl⟩ := hp₂
        obtain ⟨v₂, hv₂, rfl⟩ := hq₂
        rw [dist_smul_pos hlam_pos.le, dist_smul_pos hlam_pos.le] at hne ⊢
        have hune : dist u₁ v₁ ≠ dist u₂ v₂ := fun heq => hne (by rw [heq])
        have hsep_u := hsep u₁ v₁ u₂ v₂ hu₁ hv₁ hu₂ hv₂ hune
        have hfac : |lam * dist u₁ v₁ - lam * dist u₂ v₂| =
            lam * |dist u₁ v₁ - dist u₂ v₂| := by
          rw [← mul_sub, abs_mul, abs_of_pos hlam_pos]
        rw [hfac]
        nlinarith
      have hB_col : ¬ Collinear ℝ (B : Set ℝ²) := by
        intro hBcol
        apply hcol
        apply collinear_of_smul_image hlam_pos.ne' (A : Set ℝ²)
        simpa [B] using hBcol
      have hB_unit : ∀ p ∈ B, ∀ q ∈ B, dist p q ≠ 1 := by
        intro p hp q hq heq1
        rw [Finset.mem_image] at hp hq
        obtain ⟨u, hu, rfl⟩ := hp
        obtain ⟨v, hv, rfl⟩ := hq
        rw [dist_smul_pos hlam_pos.le] at heq1
        by_cases huv : u = v
        · subst huv; simp at heq1
        · have hne0 : dist u v ≠ dist u u := by
            rw [dist_self]
            exact dist_ne_zero.mpr huv
          have h1_uv := hsep u v u u hu hv hu hu hne0
          rw [dist_self, sub_zero, abs_of_nonneg dist_nonneg] at h1_uv
          nlinarith
      have hB_dists :
          { d : ℝ | ∃ p ∈ B, ∃ q ∈ B, p ≠ q ∧ d = dist p q }.ncard =
            { d : ℝ | ∃ u ∈ A, ∃ v ∈ A, u ≠ v ∧ d = dist u v }.ncard := by
        have hset :
            { d : ℝ | ∃ p ∈ B, ∃ q ∈ B, p ≠ q ∧ d = dist p q } =
              (fun d : ℝ => lam * d) ''
                { d : ℝ | ∃ u ∈ A, ∃ v ∈ A, u ≠ v ∧ d = dist u v } := by
          ext d
          simp only [Set.mem_setOf_eq, Set.mem_image, B, Finset.mem_image]
          constructor
          · rintro ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, hne, rfl⟩
            have huv : u ≠ v := fun h => hne (by rw [h])
            exact ⟨dist u v, ⟨u, hu, v, hv, huv, rfl⟩, (dist_smul_pos hlam_pos.le u v).symm⟩
          · rintro ⟨d₀, ⟨u, hu, v, hv, huv, rfl⟩, rfl⟩
            exact ⟨lam • u, ⟨u, hu, rfl⟩, lam • v, ⟨v, hv, rfl⟩,
              fun h => huv (smul_inj hlam_pos.ne' h), (dist_smul_pos hlam_pos.le u v).symm⟩
        rw [hset]
        exact Set.ncard_image_of_injective _ (mul_right_injective₀ hlam_pos.ne')
      have hB_ncard : { d : ℝ | ∃ p ∈ B, ∃ q ∈ B, p ≠ q ∧ d = dist p q }.ncard < n - 1 := by
        rw [hB_dists]; exact hncard
      have hB_ncard_lt :
          ({ d : ℝ | ∃ p ∈ B, ∃ q ∈ B, p ≠ q ∧ d = dist p q }.ncard : ℝ) < (1 - ε₂) * n := by
        rw [hB_dists]
        have : (1 - ε) * (n : ℝ) ≤ (1 - ε₂) * (n : ℝ) := by
          have hε₂_le : ε₂ ≤ ε := by simp only [ε₂]; linarith
          nlinarith
        linarith
      have hB_L : ∀ L : Finset ℝ², L ⊆ B → L.Nonempty → Collinear ℝ (L : Set ℝ²) →
          (L.card : ℝ) < (1 - ε₂) * n + 1 := by
        intro L hLB hLne hLcol
        set L' : Finset ℝ² := A.filter (fun u => lam • u ∈ L)
        have hL'_sub : L' ⊆ A := Finset.filter_subset _ _
        have hL_eq : L'.image (fun u : ℝ² => lam • u) = L := by
          ext x
          simp only [Finset.mem_image, Finset.mem_filter, L']
          constructor
          · rintro ⟨u, ⟨_, huL⟩, rfl⟩; exact huL
          · intro hxL
            have hxB : x ∈ B := hLB hxL
            rw [Finset.mem_image] at hxB
            obtain ⟨u, huA, rfl⟩ := hxB
            exact ⟨u, ⟨huA, hxL⟩, rfl⟩
        have hL'_card : L'.card = L.card := by
          rw [← hL_eq, Finset.card_image_of_injective _ (smul_inj hlam_pos.ne')]
        have hL'_ne : L'.Nonempty := by
          obtain ⟨x, hxL⟩ := hLne
          have hxB : x ∈ B := hLB hxL
          rw [Finset.mem_image] at hxB
          obtain ⟨u, huA, rfl⟩ := hxB
          exact ⟨u, Finset.mem_filter.mpr ⟨huA, hxL⟩⟩
        have hL'_col : Collinear ℝ (L' : Set ℝ²) := by
          apply collinear_of_smul_image hlam_pos.ne' (L' : Set ℝ²)
          have himg : (fun u : ℝ² => lam • u) '' (L' : Set ℝ²) = (L : Set ℝ²) := by
            rw [← Finset.coe_image, hL_eq]
          rw [himg]
          exact hLcol
        have hLA := hL L' hL'_sub hL'_ne hL'_col
        rw [hL'_card] at hLA
        have : (1 - ε) * (n : ℝ) ≤ (1 - ε₂) * (n : ℝ) := by
          have hε₂_le : ε₂ ≤ ε := by simp only [ε₂]; linarith
          nlinarith
        linarith
      have hB_diam : Metric.diam (B : Set ℝ²) = (1 - 3 / 8 * ε₀) * (n : ℝ) := by
        rw [diam_smul_eq hlam_pos A]
        simp only [lam]
        field_simp [hdiam_pos.ne']
      have hB_band : (1 - 2 * ε₂) * (n : ℝ) < Metric.diam (B : Set ℝ²) := by
        rw [hB_diam, show (1 - 2 * ε₂) * (n : ℝ) = (1 - 1 / 2 * ε₀) * (n : ℝ) by
          simp only [ε₂]; ring]
        have hprod : 0 < ε₀ * (n : ℝ) := mul_pos hε₀_pos hn_pos
        linarith [show (1 - 3 / 8 * ε₀) * (n : ℝ) - (1 - 1 / 2 * ε₀) * (n : ℝ) =
          1 / 8 * (ε₀ * (n : ℝ)) by ring]
      have hB_k : (1 / 20 : ℝ) * Real.sqrt n <
          ({ d : ℝ | ∃ p ∈ B, ∃ q ∈ B, p ≠ q ∧ d = dist p q }.ncard : ℝ) := by
        rw [hB_dists]; exact hk_gt
      have hB_ge := hn₂ B hB_card hB_sep hB_col hB_unit hB_ncard hB_ncard_lt hB_L hB_band hB_k
      rw [hB_diam, show (1 - ε₂) * (n : ℝ) = (1 - 1 / 4 * ε₀) * (n : ℝ) by
        simp only [ε₂]; ring] at hB_ge
      have hprod : 0 < ε₀ * (n : ℝ) := mul_pos hε₀_pos hn_pos
      linarith [show (1 - 1 / 4 * ε₀) * (n : ℝ) - (1 - 3 / 8 * ε₀) * (n : ℝ) =
        1 / 8 * (ε₀ * (n : ℝ)) by ring]

end OMA.R_Erdos100_erdos_100_variants_strong_R1_H2_R1_H2_R1_H3_R1
