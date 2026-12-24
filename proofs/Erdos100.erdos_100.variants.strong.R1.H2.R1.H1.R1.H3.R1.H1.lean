import OMAReductions.R_Erdos100_erdos_100_variants_strong_R1_H2_R1_H1_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_Erdos100_erdos_100_variants_strong_R1_H2_R1_H1_R1_H3_R1_H1

open Erdos100
open scoped EuclideanGeometry

open private ncard_distances_le_diam line_diam dist_sq_eq_coords one_le_dist_of_sep gap_le_max'_sub_min' from OMAReductions.R_Erdos100_erdos_100_variants_strong_R1_H2_R1

private noncomputable def cx (p q z : ℝ²) : ℝ :=
  (z 0 - p 0) * (q 0 - p 0) + (z 1 - p 1) * (q 1 - p 1)

private noncomputable def cy (p q z : ℝ²) : ℝ :=
  (z 0 - p 0) * (-(q 1 - p 1)) + (z 1 - p 1) * (q 0 - p 0)

private lemma cx_sq_add_cy_sq (p q z : ℝ²) :
    cx p q z ^ 2 + cy p q z ^ 2 = dist p q ^ 2 * dist p z ^ 2 := by
  rw [dist_sq_eq_coords p q, dist_sq_eq_coords p z]
  simp only [cx, cy]
  ring

private lemma cx_sub_sq_add_cy_sq (p q z : ℝ²) :
    (cx p q z - dist p q ^ 2) ^ 2 + cy p q z ^ 2 = dist p q ^ 2 * dist q z ^ 2 := by
  rw [dist_sq_eq_coords p q, dist_sq_eq_coords q z]
  simp only [cx, cy]
  ring

private lemma cx_cy_diff_sq (p q z₁ z₂ : ℝ²) :
    (cx p q z₁ - cx p q z₂) ^ 2 + (cy p q z₁ - cy p q z₂) ^ 2 =
      dist p q ^ 2 * dist z₁ z₂ ^ 2 := by
  rw [dist_sq_eq_coords p q, dist_sq_eq_coords z₁ z₂]
  simp only [cx, cy]
  ring

private lemma two_circle_fiber_card_le_two {p q : ℝ²} (hpq : p ≠ q)
    (B : Finset ℝ²) (r s : ℝ) :
    (B.filter (fun z => (dist p z, dist q z) = (r, s))).card ≤ 2 := by
  classical
  set F := B.filter (fun z => (dist p z, dist q z) = (r, s))
  have hdpos : 0 < dist p q ^ 2 := pow_pos (dist_pos.mpr hpq) 2
  have hinj : Set.InjOn (fun z : ℝ² => if 0 ≤ cy p q z then true else false) (F : Set ℝ²) := by
    intro z₁ hz₁ z₂ hz₂ hdec
    obtain ⟨hr₁, hs₁⟩ := Prod.mk.inj (Finset.mem_filter.mp (Finset.mem_coe.mp hz₁)).2
    obtain ⟨hr₂, hs₂⟩ := Prod.mk.inj (Finset.mem_filter.mp (Finset.mem_coe.mp hz₂)).2
    have ha₁ := cx_sq_add_cy_sq p q z₁
    have hb₁ := cx_sub_sq_add_cy_sq p q z₁
    have ha₂ := cx_sq_add_cy_sq p q z₂
    have hb₂ := cx_sub_sq_add_cy_sq p q z₂
    rw [hr₁] at ha₁
    rw [hs₁] at hb₁
    rw [hr₂] at ha₂
    rw [hs₂] at hb₂
    have hcx_eq : cx p q z₁ = cx p q z₂ := by
      have hmul : dist p q ^ 2 * (cx p q z₁ - cx p q z₂) = 0 := by linarith
      rcases mul_eq_zero.mp hmul with h0 | h0
      · exfalso; linarith
      · linarith
    have hcy_sq : cy p q z₁ ^ 2 = cy p q z₂ ^ 2 := by
      rw [hcx_eq] at ha₁
      linarith
    have hcy_eq : cy p q z₁ = cy p q z₂ := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hcy_sq with hpos | hneg
      · exact hpos
      · by_cases h0 : 0 ≤ cy p q z₁
        · have h0' : 0 ≤ cy p q z₂ := by
            by_contra hlt
            simp [h0, hlt] at hdec
          linarith
        · have h0' : ¬ 0 ≤ cy p q z₂ := by
            intro hge
            simp [h0, hge] at hdec
          linarith
    have hdz := cx_cy_diff_sq p q z₁ z₂
    rw [hcx_eq, hcy_eq] at hdz
    have hdz0 : dist p q ^ 2 * dist z₁ z₂ ^ 2 = 0 := by linarith
    rcases mul_eq_zero.mp hdz0 with h0 | h0
    · exfalso; linarith
    · exact dist_eq_zero.mp (sq_eq_zero_iff.mp h0)
  have hcard : F.card ≤ (Finset.univ : Finset Bool).card := by
    rw [← Finset.card_image_of_injOn hinj]
    exact Finset.card_le_univ _
  simpa using hcard

private lemma kanold_two_circle (A : Finset ℝ²)
    (hsep : Erdos100.DistancesSeparated A) :
    ∀ p ∈ A, ∀ q ∈ A, p ≠ q →
    (A.card : ℝ) - 2 ≤
      2 * ({ d : ℝ | ∃ u ∈ A, ∃ v ∈ A, u ≠ v ∧ d = dist u v }.ncard : ℝ) *
        (2 * dist p q + 1) := by
  classical
  intro p hp q hq hpq
  set D : Set ℝ := { d : ℝ | ∃ u ∈ A, ∃ v ∈ A, u ≠ v ∧ d = dist u v }
  have hD_fin : D.Finite := by
    refine ((A.finite_toSet.prod A.finite_toSet).image (fun uv : ℝ² × ℝ² => dist uv.1 uv.2)).subset ?_
    rintro d ⟨u, hu, v, hv, _, rfl⟩
    exact ⟨(u, v), ⟨hu, hv⟩, rfl⟩
  set Df : Finset ℝ := hD_fin.toFinset
  have hD_card : D.ncard = Df.card := Set.ncard_eq_toFinset_card D hD_fin
  rw [hD_card]
  have hD_sep : ∀ x ∈ Df, ∀ y ∈ Df, x ≠ y → (1 : ℝ) ≤ |x - y| := by
    intro x hx y hy hxy
    rw [Set.Finite.mem_toFinset] at hx hy
    obtain ⟨u₁, hu₁, v₁, hv₁, _, rfl⟩ := hx
    obtain ⟨u₂, hu₂, v₂, hv₂, _, rfl⟩ := hy
    exact hsep u₁ v₁ u₂ v₂ hu₁ hv₁ hu₂ hv₂ hxy
  set B : Finset ℝ² := (A.erase p).erase q
  have hq_erase : q ∈ A.erase p := Finset.mem_erase.mpr ⟨hpq.symm, hq⟩
  have hB_card : B.card = A.card - 2 := by
    rw [Finset.card_erase_of_mem hq_erase, Finset.card_erase_of_mem hp]
    omega
  have hA_ge2 : 2 ≤ A.card := by
    have := Finset.one_lt_card.mpr ⟨p, hp, q, hq, hpq⟩
    omega
  have hB_cast : (B.card : ℝ) = (A.card : ℝ) - 2 := by
    rw [hB_card, Nat.cast_sub hA_ge2, Nat.cast_ofNat]
  rw [← hB_cast]
  set f : ℝ² → ℝ × ℝ := fun z => (dist p z, dist q z)
  set Pairs : Finset (ℝ × ℝ) := (Df ×ˢ Df).filter (fun rs => |rs.1 - rs.2| ≤ dist p q)
  have hf_mem : ∀ z ∈ B, f z ∈ Pairs := by
    intro z hz
    have hzq : z ≠ q := (Finset.mem_erase.mp hz).1
    have hzp : z ≠ p := (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).1
    have hzA : z ∈ A := (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).2
    have hrD : dist p z ∈ Df := (Set.Finite.mem_toFinset hD_fin).mpr ⟨p, hp, z, hzA, hzp.symm, rfl⟩
    have hsD : dist q z ∈ Df := (Set.Finite.mem_toFinset hD_fin).mpr ⟨q, hq, z, hzA, hzq.symm, rfl⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hrD, hsD⟩, ?_⟩
    rw [abs_le]
    constructor
    · linarith [dist_triangle q p z, dist_comm q p]
    · linarith [dist_triangle p q z]
  have hB_le_pairs : B.card ≤ 2 * Pairs.card := by
    calc B.card = ∑ rs ∈ Pairs, (B.filter (fun z => f z = rs)).card := by
          exact Finset.card_eq_sum_card_fiberwise (fun z hz => hf_mem z (Finset.mem_coe.mp hz))
      _ ≤ ∑ _rs ∈ Pairs, 2 := by
          apply Finset.sum_le_sum
          intro rs _
          exact two_circle_fiber_card_le_two hpq B rs.1 rs.2
      _ = 2 * Pairs.card := by simp [mul_comm]
  have hPairs_le : (Pairs.card : ℝ) ≤ (Df.card : ℝ) * (2 * dist p q + 1) := by
    have hPairs_sum : Pairs.card ≤ ∑ r ∈ Df, (Df.filter (fun s => |r - s| ≤ dist p q)).card := by
      rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := Df)
        (fun rs hrs => Finset.mem_coe.mpr
          (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hrs)).1).1)]
      apply Finset.sum_le_sum
      intro r _
      apply Finset.card_le_card_of_injOn Prod.snd
      · intro rs hrs
        have hrs' := Finset.mem_filter.mp (Finset.mem_coe.mp hrs)
        have hp1 := Finset.mem_filter.mp hrs'.1
        have hp2 := Finset.mem_product.mp hp1.1
        refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hp2.2, ?_⟩)
        rw [← hrs'.2]
        exact hp1.2
      · intro rs₁ hrs₁ rs₂ hrs₂ h2
        have h1_eq : rs₁.1 = r := (Finset.mem_filter.mp (Finset.mem_coe.mp hrs₁)).2
        have h2_eq : rs₂.1 = r := (Finset.mem_filter.mp (Finset.mem_coe.mp hrs₂)).2
        exact Prod.ext (h1_eq.trans h2_eq.symm) h2
    have hPairs_sum_R : (Pairs.card : ℝ) ≤
        ∑ r ∈ Df, ((Df.filter (fun s => |r - s| ≤ dist p q)).card : ℝ) := by
      exact_mod_cast hPairs_sum
    calc (Pairs.card : ℝ)
        ≤ ∑ r ∈ Df, ((Df.filter (fun s => |r - s| ≤ dist p q)).card : ℝ) := hPairs_sum_R
      _ ≤ ∑ _r ∈ Df, (2 * dist p q + 1) := by
          apply Finset.sum_le_sum
          intro r _
          set Sr := Df.filter (fun s => |r - s| ≤ dist p q)
          by_cases hSne : Sr.Nonempty
          · have hSsep : ∀ s ∈ Sr, ∀ t ∈ Sr, s ≠ t → (1 : ℝ) ≤ |s - t| := fun s hs t ht =>
              hD_sep s (Finset.mem_filter.mp hs).1 t (Finset.mem_filter.mp ht).1
            have hgap := gap_le_max'_sub_min' hSne hSsep
            have hmax := (abs_le.mp (Finset.mem_filter.mp (Finset.max'_mem Sr hSne)).2).1
            have hmin := (abs_le.mp (Finset.mem_filter.mp (Finset.min'_mem Sr hSne)).2).2
            linarith
          · rw [Finset.not_nonempty_iff_eq_empty.mp hSne]
            simp only [Finset.card_empty, Nat.cast_zero]
            linarith [dist_nonneg (x := p) (y := q)]
      _ = (Df.card : ℝ) * (2 * dist p q + 1) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hB_cast_le : (B.card : ℝ) ≤ 2 * (Pairs.card : ℝ) := by exact_mod_cast hB_le_pairs
  linarith

private lemma one_le_diam_of_card_ge_two (B : Finset ℝ²)
    (hB2 : 2 ≤ B.card) (hBsep : Erdos100.DistancesSeparated B) :
    1 ≤ Metric.diam (B : Set ℝ²) := by
  obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp (by omega : 1 < B.card)
  exact le_trans (one_le_dist_of_sep hBsep hp hq hpq)
    (Metric.dist_le_diam_of_mem B.finite_toSet.isBounded hp hq)

private lemma distancesSeparated_subset {B A : Finset ℝ²} (hBA : B ⊆ A)
    (hAsep : Erdos100.DistancesSeparated A) :
    Erdos100.DistancesSeparated B := by
  intro p₁ q₁ p₂ q₂ hp₁ hq₁ hp₂ hq₂
  exact hAsep p₁ q₁ p₂ q₂ (hBA hp₁) (hBA hq₁) (hBA hp₂) (hBA hq₂)

theorem solution : OMA.R_Erdos100_erdos_100_variants_strong_R1_H2_R1_H1_R1_H3_R1.H1 := by
  classical
  intro M hM A hA2 hAsep hAlt
  let S : Finset (Finset ℝ²) := A.powerset.filter (fun B' => 2 ≤ B'.card)
  have hAS : A ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.Subset.refl _), hA2⟩
  obtain ⟨B, hBS, hBmax⟩ :=
    S.exists_max_image (fun B' : Finset ℝ² => (B'.card : ℝ) / Metric.diam (B' : Set ℝ²)) ⟨A, hAS⟩
  have hBmem := Finset.mem_filter.mp hBS
  have hBA : B ⊆ A := Finset.mem_powerset.mp hBmem.1
  have hB2 : 2 ≤ B.card := hBmem.2
  have hBsep : Erdos100.DistancesSeparated B := distancesSeparated_subset hBA hAsep
  have hBdiam1 : 1 ≤ Metric.diam (B : Set ℝ²) := one_le_diam_of_card_ge_two B hB2 hBsep
  have hAdiam1 : 1 ≤ Metric.diam (A : Set ℝ²) := one_le_diam_of_card_ge_two A hA2 hAsep
  have hBdiam_pos : 0 < Metric.diam (B : Set ℝ²) := by linarith
  have hAdiam_pos : 0 < Metric.diam (A : Set ℝ²) := by linarith
  have hBlt : M * Metric.diam (B : Set ℝ²) < (B.card : ℝ) :=
    (lt_div_iff₀ hBdiam_pos).mp (((lt_div_iff₀ hAdiam_pos).mpr hAlt).trans_le (hBmax A hAS))
  have hBncol : ¬ Collinear ℝ (B : Set ℝ²) := by
    intro hcol
    have hline := line_diam B hBsep hcol (Finset.card_pos.mp (by omega))
    nlinarith [hM, hBdiam1, hBlt, hline]
  have hBmax_sub : ∀ B' ⊆ B, 2 ≤ B'.card →
      (B'.card : ℝ) * Metric.diam (B : Set ℝ²) ≤ (B.card : ℝ) * Metric.diam (B' : Set ℝ²) := by
    intro B' hB'B hB'2
    have hB'A : B' ⊆ A := hB'B.trans hBA
    have := one_le_diam_of_card_ge_two B' hB'2 (distancesSeparated_subset hB'A hAsep)
    exact (div_le_div_iff₀ (by linarith) hBdiam_pos).mp
      (hBmax B' (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hB'A, hB'2⟩))
  have hBmin_dist : ∀ p ∈ B, ∀ q ∈ B, p ≠ q → M < 8 * dist p q := by
    intro p hp q hq hpq
    have hk_le := ncard_distances_le_diam B hBsep
    have hkan := kanold_two_circle B hBsep p hp q hq hpq
    have h2d1_nonneg : 0 ≤ 2 * dist p q + 1 := by linarith [dist_nonneg (x := p) (y := q)]
    have hmul : 2 * ({ d : ℝ | ∃ u ∈ B, ∃ v ∈ B, u ≠ v ∧ d = dist u v }.ncard : ℝ) *
        (2 * dist p q + 1) ≤ 2 * Metric.diam (B : Set ℝ²) * (2 * dist p q + 1) := by
      apply mul_le_mul_of_nonneg_right _ h2d1_nonneg
      linarith
    have hkan' : (B.card : ℝ) - 2 ≤ 4 * Metric.diam (B : Set ℝ²) * dist p q + 2 * Metric.diam (B : Set ℝ²) := by
      linarith
    have hlt_mul : M * Metric.diam (B : Set ℝ²) < 8 * Metric.diam (B : Set ℝ²) * dist p q := by
      nlinarith [hM, hBdiam1, hBlt, hkan']
    exact lt_of_mul_lt_mul_right (by linarith : M * Metric.diam (B : Set ℝ²) < (8 * dist p q) * Metric.diam (B : Set ℝ²)) hBdiam_pos.le
  exact ⟨B, hBA, hB2, hBsep, hBlt, hBncol, hBmax_sub, hBmin_dist, hBdiam1⟩

end OMA.P_Erdos100_erdos_100_variants_strong_R1_H2_R1_H1_R1_H3_R1_H1

theorem OMA.solution : OMA.R_Erdos100_erdos_100_variants_strong_R1_H2_R1_H1_R1_H3_R1.H1 :=
  OMA.P_Erdos100_erdos_100_variants_strong_R1_H2_R1_H1_R1_H3_R1_H1.solution
