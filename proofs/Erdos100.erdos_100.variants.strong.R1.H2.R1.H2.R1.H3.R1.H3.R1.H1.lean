import OMAReductions.R_Erdos100_erdos_100_variants_strong_R1_H2_R1_H2_R1_H3_R1_H3_R1
import Mathlib

/-!
Thin-strip diameter bound for Erdos100.erdos_100.variants.strong.R1.H2.R1.H2.R1.H3.R1.H3.R1.H1.
-/

-- Credit: @bigdegenenergy

namespace OMA.P_Erdos100_erdos_100_variants_strong_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1

open Erdos100
open scoped EuclideanGeometry

lemma dist_sq_eq_coords (p q : ℝ²) :
    dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
    Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]

lemma gap_le_max'_sub_min' {S : Finset ℝ} (hne : S.Nonempty) {c : ℝ}
    (hsep : ∀ s ∈ S, ∀ t ∈ S, s ≠ t → c ≤ |s - t|) :
    ((S.card : ℝ) - 1) * c ≤ S.max' hne - S.min' hne := by
  induction hn : S.card generalizing S with
  | zero => exact absurd hn (Finset.card_ne_zero.mpr hne)
  | succ k ih =>
    cases k with
    | zero =>
      simp only [Nat.zero_add, Nat.cast_one, sub_self, zero_mul]
      linarith [Finset.min'_le S (S.max' hne) (Finset.max'_mem S hne)]
    | succ k' =>
      set m := S.min' hne
      have hmS : m ∈ S := Finset.min'_mem S hne
      set T := S.erase m
      have hTcard : T.card = k' + 1 := by
        rw [Finset.card_erase_of_mem hmS, hn]
        omega
      have hTne : T.Nonempty := Finset.card_pos.mp (by omega)
      have hTsep : ∀ s ∈ T, ∀ t ∈ T, s ≠ t → c ≤ |s - t| :=
        fun s hs t ht hst => hsep s (Finset.mem_of_mem_erase hs) t (Finset.mem_of_mem_erase ht) hst
      have hih := ih hTne hTsep hTcard
      set m' := T.min' hTne
      have hm'T : m' ∈ T := Finset.min'_mem T hTne
      have hm'S : m' ∈ S := Finset.mem_of_mem_erase hm'T
      have hm'ne : m' ≠ m := Finset.ne_of_mem_erase hm'T
      have hm_le : m ≤ m' := Finset.min'_le S m' hm'S
      have hgap : c ≤ m' - m := by
        have h := hsep m' hm'S m hmS hm'ne
        rwa [abs_of_nonneg (by linarith)] at h
      have hmax : T.max' hTne ≤ S.max' hne :=
        Finset.le_max' S (T.max' hTne) (Finset.mem_of_mem_erase (Finset.max'_mem T hTne))
      push_cast at hih ⊢
      linarith

end OMA.P_Erdos100_erdos_100_variants_strong_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1

open Erdos100
open scoped EuclideanGeometry
open OMA.P_Erdos100_erdos_100_variants_strong_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1

theorem OMA.solution : OMA.R_Erdos100_erdos_100_variants_strong_R1_H2_R1_H2_R1_H3_R1_H3_R1.H1 := by
  intro ε hε hε4
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn1 A hcard hsep hstrip
  obtain ⟨e, he, S, hSA, hScard, hslab⟩ := hstrip
  have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hc_pos : (0 : ℝ) < 1 - ε / 3 := by linarith
  have hS_pos_real : (1 : ℝ) ≤ (S.card : ℝ) := by
    have hprod : 0 ≤ (1 - ε / 3) * (n : ℝ) := mul_nonneg hc_pos.le hn_nonneg
    linarith
  have hSne : S.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hmt
    rw [hmt, Finset.card_empty] at hS_pos_real
    norm_num at hS_pos_real
  let px : ℝ² → ℝ := fun p => p 0 * (-e 1) + p 1 * e 0
  let py : ℝ² → ℝ := fun p => p 0 * e 0 + p 1 * e 1
  have hpythag : ∀ p q : ℝ², dist p q ^ 2 = (px p - px q) ^ 2 + (py p - py q) ^ 2 := by
    intro p q
    rw [dist_sq_eq_coords]
    have hpoly : (px p - px q) ^ 2 + (py p - py q) ^ 2 =
        (e 0 ^ 2 + e 1 ^ 2) * ((p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2) := by
      simp only [px, py]
      ring
    rw [hpoly, he, one_mul]
  have hpx_le_dist : ∀ p q : ℝ², |px p - px q| ≤ dist p q := by
    intro p q
    have hsq : |px p - px q| ^ 2 ≤ dist p q ^ 2 := by
      rw [sq_abs, hpythag]
      linarith [sq_nonneg (py p - py q)]
    nlinarith [abs_nonneg (px p - px q), dist_nonneg (x := p) (y := q)]
  have hpx_gap : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → 1 - ε / 3 ≤ |px p - px q| := by
    intro p hp q hq hpq
    have hne : dist p q ≠ dist p p := by
      rw [dist_self]
      exact dist_ne_zero.mpr hpq
    have h1 := hsep p q p p (hSA hp) (hSA hq) (hSA hp) (hSA hp) hne
    rw [dist_self, sub_zero, abs_of_nonneg dist_nonneg] at h1
    have h1sq : (1 : ℝ) ≤ dist p q ^ 2 := by nlinarith
    have hslab_pq : |py p - py q| ≤ Real.sqrt (ε / 3) := by
      have hrew : py p - py q = (p 0 - q 0) * e 0 + (p 1 - q 1) * e 1 := by
        simp only [py]
        ring
      rw [hrew]
      exact hslab p hp q hq
    have hysq : (py p - py q) ^ 2 ≤ ε / 3 := by
      have hsq_le : |py p - py q| ^ 2 ≤ Real.sqrt (ε / 3) ^ 2 := by
        nlinarith [abs_nonneg (py p - py q), Real.sqrt_nonneg (ε / 3)]
      rw [sq_abs, Real.sq_sqrt (by linarith)] at hsq_le
      exact hsq_le
    have hxsq : 1 - ε / 3 ≤ (px p - px q) ^ 2 := by
      linarith [hpythag p q]
    have hcsq : (1 - ε / 3) ^ 2 ≤ 1 - ε / 3 := by
      have hdiff : (1 - ε / 3) - (1 - ε / 3) ^ 2 = (ε / 3) * (1 - ε / 3) := by ring
      have hprod : 0 ≤ (ε / 3) * (1 - ε / 3) := mul_nonneg (by linarith) hc_pos.le
      linarith
    have hfin : (1 - ε / 3) ^ 2 ≤ |px p - px q| ^ 2 := by
      rw [sq_abs]
      linarith
    nlinarith [abs_nonneg (px p - px q)]
  have hpx_inj : Set.InjOn px (S : Set ℝ²) := by
    intro p hp q hq heq
    by_contra hpq
    have hg := hpx_gap p (Finset.mem_coe.mp hp) q (Finset.mem_coe.mp hq) hpq
    rw [heq, sub_self, abs_zero] at hg
    linarith
  set xs : Finset ℝ := S.image px
  have hxs_card : xs.card = S.card := Finset.card_image_of_injOn hpx_inj
  have hxs_ne : xs.Nonempty := Finset.image_nonempty.mpr hSne
  have hxs_sep : ∀ s ∈ xs, ∀ t ∈ xs, s ≠ t → 1 - ε / 3 ≤ |s - t| := by
    intro s hs t ht hst
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp ht
    have hpq : p ≠ q := fun h => hst (congrArg px h)
    exact hpx_gap p hp q hq hpq
  have hgap := gap_le_max'_sub_min' hxs_ne hxs_sep
  obtain ⟨pmax, hpmax, hmax_eq⟩ := Finset.mem_image.mp (Finset.max'_mem xs hxs_ne)
  obtain ⟨pmin, hpmin, hmin_eq⟩ := Finset.mem_image.mp (Finset.min'_mem xs hxs_ne)
  have hdiam_ge : xs.max' hxs_ne - xs.min' hxs_ne ≤ Metric.diam (A : Set ℝ²) := by
    rw [← hmax_eq, ← hmin_eq]
    have hle1 : px pmax - px pmin ≤ |px pmax - px pmin| := le_abs_self _
    have hle2 : |px pmax - px pmin| ≤ dist pmax pmin := hpx_le_dist pmax pmin
    have hle3 : dist pmax pmin ≤ Metric.diam (A : Set ℝ²) :=
      Metric.dist_le_diam_of_mem A.finite_toSet.isBounded (hSA hpmax) (hSA hpmin)
    linarith
  have h1 : (1 - ε / 3) * (n : ℝ) ≤ (S.card : ℝ) - 1 := by linarith
  have h2 : (1 - ε / 3) * ((1 - ε / 3) * (n : ℝ)) ≤ ((S.card : ℝ) - 1) * (1 - ε / 3) := by
    nlinarith
  have h3 : (1 - ε) * (n : ℝ) ≤ (1 - ε / 3) * ((1 - ε / 3) * (n : ℝ)) := by
    have hpoly : (1 - ε / 3) * ((1 - ε / 3) * (n : ℝ)) - (1 - ε) * (n : ℝ) =
        (ε / 3 + ε ^ 2 / 9) * (n : ℝ) := by ring
    have hpos : 0 ≤ (ε / 3 + ε ^ 2 / 9) * (n : ℝ) := by positivity
    linarith
  rw [hxs_card] at hgap
  linarith
