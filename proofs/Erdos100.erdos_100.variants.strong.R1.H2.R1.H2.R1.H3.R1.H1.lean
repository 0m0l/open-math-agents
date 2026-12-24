import OMAReductions.R_Erdos100_erdos_100_variants_strong_R1_H2_R1_H2_R1_H3_R1
import Mathlib

/-!
Square-grid pigeonhole close-pair lemma for Erdos100.erdos_100.variants.strong.R1.H2.R1.H2.R1.H3.R1.H1.
-/

-- Credit: @bigdegenenergy

namespace OMA.P_Erdos100_erdos_100_variants_strong_R1_H2_R1_H2_R1_H3_R1_H1

open scoped EuclideanGeometry

private lemma dist_sq_eq_coords (u v : ℝ²) :
    dist u v ^ 2 = (u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
    Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]

private lemma cell_interval_bounds {m : ℕ} (hm : 0 < m) {D x : ℝ} (hD : 0 < D)
    (hx0 : 0 ≤ x) (hxD : x ≤ D) :
    ((min (Nat.floor ((m : ℝ) * x / D)) (m - 1) : ℕ) : ℝ) ≤ (m : ℝ) * x / D ∧
    (m : ℝ) * x / D ≤ ((min (Nat.floor ((m : ℝ) * x / D)) (m - 1) : ℕ) : ℝ) + 1 := by
  set fl := Nat.floor ((m : ℝ) * x / D)
  set k := min fl (m - 1)
  have hnonneg : 0 ≤ (m : ℝ) * x / D := by positivity
  constructor
  · have hk_le : k ≤ fl := min_le_left _ _
    have hk_R : (k : ℝ) ≤ (fl : ℝ) := by exact_mod_cast hk_le
    exact le_trans hk_R (Nat.floor_le hnonneg)
  · by_cases hle : fl ≤ m - 1
    · have hk_eq : k = fl := min_eq_left hle
      rw [hk_eq]
      exact (Nat.lt_floor_add_one _).le
    · have hk_eq : k = m - 1 := min_eq_right (Nat.le_of_not_ge hle)
      rw [hk_eq]
      have hk_add : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by
        rw [Nat.cast_sub hm, Nat.cast_one]
        ring
      rw [hk_add]
      have hm_nonneg : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      calc (m : ℝ) * x / D ≤ (m : ℝ) * D / D :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hxD hm_nonneg) hD.le
        _ = (m : ℝ) := by field_simp [hD.ne']

private lemma cell_diff_le {m : ℕ} (hm : 0 < m) {D u v : ℝ} (hD : 0 < D)
    (hu0 : 0 ≤ u) (huD : u ≤ D) (hv0 : 0 ≤ v) (hvD : v ≤ D)
    (heq : min (Nat.floor ((m : ℝ) * u / D)) (m - 1) =
           min (Nat.floor ((m : ℝ) * v / D)) (m - 1)) :
    |u - v| ≤ D / (m : ℝ) := by
  obtain ⟨hu_lo, hu_hi⟩ := cell_interval_bounds hm hD hu0 huD
  obtain ⟨hv_lo, hv_hi⟩ := cell_interval_bounds hm hD hv0 hvD
  rw [← heq] at hv_lo hv_hi
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hdiff : |(m : ℝ) * u / D - (m : ℝ) * v / D| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith
  have hfac : |(m : ℝ) * u / D - (m : ℝ) * v / D| = ((m : ℝ) / D) * |u - v| := by
    have hrew : (m : ℝ) * u / D - (m : ℝ) * v / D = ((m : ℝ) / D) * (u - v) := by ring
    rw [hrew, abs_mul, abs_of_pos (div_pos hm_pos hD)]
  rw [hfac] at hdiff
  have hmul := mul_le_mul_of_nonneg_left hdiff (div_pos hD hm_pos).le
  have hclean : (D / (m : ℝ)) * (((m : ℝ) / D) * |u - v|) = |u - v| := by
    field_simp [hD.ne', hm_pos.ne']
  linarith

theorem solution : OMA.R_Erdos100_erdos_100_variants_strong_R1_H2_R1_H2_R1_H3_R1.H1 := by
  intro A hA2
  set n := A.card
  set m := Nat.sqrt (n - 1)
  have hm_pos : 0 < m := Nat.sqrt_pos.mpr (by omega)
  have hm_sq_lt : m * m < n := by
    have h : m * m ≤ n - 1 := Nat.sqrt_le (n - 1)
    omega
  have hn_le_4m2 : n ≤ 4 * (m * m) := by
    have hlt : n - 1 < (m + 1) * (m + 1) := Nat.lt_succ_sqrt (n - 1)
    have hm1 : m + 1 ≤ 2 * m := by omega
    have hsq : (m + 1) * (m + 1) ≤ (2 * m) * (2 * m) := Nat.mul_le_mul hm1 hm1
    have h4 : (2 * m) * (2 * m) = 4 * (m * m) := by ring
    omega
  have h2n_le_9m2 : 2 * n ≤ 9 * (m * m) := by omega
  have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨p₀, hp₀, q₀, hq₀, hp₀q₀⟩ := Finset.one_lt_card.mp (by omega : 1 < A.card)
  set D := Metric.diam (A : Set ℝ²)
  have hD_pos : 0 < D := by
    have hdist_pos : 0 < dist p₀ q₀ := dist_pos.mpr hp₀q₀
    have hle := Metric.dist_le_diam_of_mem A.finite_toSet.isBounded hp₀ hq₀
    linarith
  set xs := A.image (fun p : ℝ² => p 0)
  set ys := A.image (fun p : ℝ² => p 1)
  have hxs_ne : xs.Nonempty := Finset.image_nonempty.mpr hAne
  have hys_ne : ys.Nonempty := Finset.image_nonempty.mpr hAne
  set x₀ := xs.min' hxs_ne
  set y₀ := ys.min' hys_ne
  obtain ⟨px, hpxA, hpx_eq⟩ := Finset.mem_image.mp (Finset.min'_mem xs hxs_ne)
  obtain ⟨py, hpyA, hpy_eq⟩ := Finset.mem_image.mp (Finset.min'_mem ys hys_ne)
  have hx_bounds : ∀ p ∈ A, 0 ≤ p 0 - x₀ ∧ p 0 - x₀ ≤ D := by
    intro p hpA
    have hmem : p 0 ∈ xs := Finset.mem_image_of_mem _ hpA
    have hge : x₀ ≤ p 0 := Finset.min'_le xs (p 0) hmem
    have hsq := dist_sq_eq_coords p px
    have hdiam := Metric.dist_le_diam_of_mem A.finite_toSet.isBounded hpA hpxA
    have hsq_le : (p 0 - x₀) ^ 2 ≤ D ^ 2 := by
      dsimp only [x₀]
      rw [← hpx_eq]
      have h1 : (p 0 - px 0) ^ 2 ≤ dist p px ^ 2 := by
        linarith [sq_nonneg (p 1 - px 1)]
      have h2 : dist p px ^ 2 ≤ D ^ 2 := by
        nlinarith [dist_nonneg (x := p) (y := px)]
      linarith
    constructor
    · linarith
    · nlinarith
  have hy_bounds : ∀ p ∈ A, 0 ≤ p 1 - y₀ ∧ p 1 - y₀ ≤ D := by
    intro p hpA
    have hmem : p 1 ∈ ys := Finset.mem_image_of_mem _ hpA
    have hge : y₀ ≤ p 1 := Finset.min'_le ys (p 1) hmem
    have hsq := dist_sq_eq_coords p py
    have hdiam := Metric.dist_le_diam_of_mem A.finite_toSet.isBounded hpA hpyA
    have hsq_le : (p 1 - y₀) ^ 2 ≤ D ^ 2 := by
      dsimp only [y₀]
      rw [← hpy_eq]
      have h1 : (p 1 - py 1) ^ 2 ≤ dist p py ^ 2 := by
        linarith [sq_nonneg (p 0 - py 0)]
      have h2 : dist p py ^ 2 ≤ D ^ 2 := by
        nlinarith [dist_nonneg (x := p) (y := py)]
      linarith
    constructor
    · linarith
    · nlinarith
  let ix : ℝ² → ℕ := fun p => min (Nat.floor ((m : ℝ) * (p 0 - x₀) / D)) (m - 1)
  let iy : ℝ² → ℕ := fun p => min (Nat.floor ((m : ℝ) * (p 1 - y₀) / D)) (m - 1)
  let f : ℝ² → Fin m × Fin m := fun p =>
    (⟨ix p, Nat.lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt hm_pos Nat.one_pos)⟩,
     ⟨iy p, Nat.lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt hm_pos Nat.one_pos)⟩)
  have hcard_lt : (Finset.univ : Finset (Fin m × Fin m)).card < A.card := by
    simpa [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] using hm_sq_lt
  obtain ⟨p, hpA, q, hqA, hpq, hfeq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to (f := f) hcard_lt (fun _ _ => Finset.mem_univ _)
  have hix : ix p = ix q := congrArg (fun z : Fin m × Fin m => (z.1 : ℕ)) hfeq
  have hiy : iy p = iy q := congrArg (fun z : Fin m × Fin m => (z.2 : ℕ)) hfeq
  have hdx : |p 0 - q 0| ≤ D / (m : ℝ) := by
    have hrew : p 0 - q 0 = (p 0 - x₀) - (q 0 - x₀) := by ring
    rw [hrew]
    exact cell_diff_le hm_pos hD_pos (hx_bounds p hpA).1 (hx_bounds p hpA).2
      (hx_bounds q hqA).1 (hx_bounds q hqA).2 hix
  have hdy : |p 1 - q 1| ≤ D / (m : ℝ) := by
    have hrew : p 1 - q 1 = (p 1 - y₀) - (q 1 - y₀) := by ring
    rw [hrew]
    exact cell_diff_le hm_pos hD_pos (hy_bounds p hpA).1 (hy_bounds p hpA).2
      (hy_bounds q hqA).1 (hy_bounds q hqA).2 hiy
  refine ⟨p, hpA, q, hqA, hpq, ?_⟩
  have hdist_sq : dist p q ^ 2 ≤ 2 * (D / (m : ℝ)) ^ 2 := by
    rw [dist_sq_eq_coords]
    have h0 : (p 0 - q 0) ^ 2 ≤ (D / (m : ℝ)) ^ 2 := by
      rw [← sq_abs]
      exact sq_le_sq' (by linarith [abs_nonneg (p 0 - q 0), div_pos hD_pos (Nat.cast_pos.mpr hm_pos)]) hdx
    have h1 : (p 1 - q 1) ^ 2 ≤ (D / (m : ℝ)) ^ 2 := by
      rw [← sq_abs]
      exact sq_le_sq' (by linarith [abs_nonneg (p 1 - q 1), div_pos hD_pos (Nat.cast_pos.mpr hm_pos)]) hdy
    linarith
  have hm_Rpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  have hn_Rpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have h2n_R : 2 * (n : ℝ) ≤ 9 * (m : ℝ) ^ 2 := by
    have : (2 * n : ℝ) ≤ (9 * (m * m) : ℝ) := by exact_mod_cast h2n_le_9m2
    linarith
  have hbound_sq : 2 * (D / (m : ℝ)) ^ 2 ≤ (3 * D / Real.sqrt (n : ℝ)) ^ 2 := by
    have hsq_n : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt hn_Rpos.le
    have hrew1 : 2 * (D / (m : ℝ)) ^ 2 = D ^ 2 * (2 / (m : ℝ) ^ 2) := by ring
    have hrew2 : (3 * D / Real.sqrt (n : ℝ)) ^ 2 = D ^ 2 * (9 / (n : ℝ)) := by
      rw [div_pow, mul_pow, hsq_n]
      ring
    rw [hrew1, hrew2]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg D)
    rw [div_le_div_iff₀ (sq_pos_of_pos hm_Rpos) hn_Rpos]
    exact h2n_R
  have hle_sq : dist p q ^ 2 ≤ (3 * D / Real.sqrt (n : ℝ)) ^ 2 := le_trans hdist_sq hbound_sq
  have hrhs_nonneg : 0 ≤ 3 * D / Real.sqrt (n : ℝ) := by positivity
  nlinarith [dist_nonneg (x := p) (y := q)]

end OMA.P_Erdos100_erdos_100_variants_strong_R1_H2_R1_H2_R1_H3_R1_H1

theorem OMA.solution : OMA.R_Erdos100_erdos_100_variants_strong_R1_H2_R1_H2_R1_H3_R1.H1 :=
  OMA.P_Erdos100_erdos_100_variants_strong_R1_H2_R1_H2_R1_H3_R1_H1.solution
