import OMAReductions.R_Erdos101_erdos_101_R54
/- References:
Open Math Agents, lineMap_coord and point_ne_coords in Erdos101.erdos_101.R40.H1, 2026, https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos101.erdos_101.R40.H1.lean
-/

open EuclideanGeometry AffineSubspace

namespace Erdos101R54

lemma lineMap_coord (p q : ℝ²) (t : ℝ) (i : Fin 2) :
    (AffineMap.lineMap p q t) i = p i + t * (q i - p i) := by
  simp [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, PiLp.add_apply, PiLp.sub_apply,
    PiLp.smul_apply, add_comm]

lemma point_ne_coords {p q : ℝ²} (h : p ≠ q) :
    q 0 - p 0 ≠ 0 ∨ q 1 - p 1 ≠ 0 := by
  by_contra! hn
  apply h
  ext i
  fin_cases i
  · exact (sub_eq_zero.mp hn.1).symm
  · exact (sub_eq_zero.mp hn.2).symm

end Erdos101R54

open Erdos101R54

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R54.H1 := by
  intro S B hB L hL p₀ p₁ p₂ p₃ r₁ r₂ hp hr hp₀ hp₃ hp₁ hp₂ g
  have hg : g ∈ L := by
    have hspan : line[ℝ, p₀, p₃] ≤ L := affineSpan_pair_le_of_mem_of_mem hp₀ hp₃
    apply hspan
    exact mem_affineSpan_pair_iff_exists_lineMap_eq.mpr ⟨(1 + r₁ + r₂) / 4, rfl⟩
  have hcoord (i : Fin 2) : 4 * g i = p₀ i + p₁ i + p₂ i + p₃ i := by
    dsimp only [g]
    rw [hp₁, hp₂]
    simp only [lineMap_coord]
    ring
  let squaredDistance (p q : ℝ²) : ℝ := (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2
  let variance := squaredDistance p₀ g + squaredDistance p₁ g +
    squaredDistance p₂ g + squaredDistance p₃ g
  let coefficient := 2 + (r₁ + r₂ - 1) ^ 2 + 2 * (r₁ - r₂) ^ 2
  have hvariance : 4 * variance = coefficient * squaredDistance p₃ p₀ := by
    dsimp only [variance, coefficient, squaredDistance, g]
    rw [hp₁, hp₂]
    simp only [lineMap_coord]
    ring
  have hdistance : 0 < squaredDistance p₃ p₀ := by
    dsimp only [squaredDistance]
    rcases point_ne_coords hp with h | h
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h) (sq_nonneg _)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h)
  have hcoefficient : 2 < coefficient := by
    have hsq := sq_pos_of_ne_zero (sub_ne_zero.mpr hr.ne)
    dsimp only [coefficient]
    linarith only [hsq, sq_nonneg (r₁ + r₂ - 1)]
  have hfloor : squaredDistance p₃ p₀ < 2 * variance := by
    have h := mul_lt_mul_of_pos_right hcoefficient hdistance
    rw [← hvariance] at h
    linarith only [h]
  refine ⟨hg, hcoord 0, hcoord 1, hvariance, ?_⟩
  intro Q
  let total := squaredDistance Q p₀ + squaredDistance Q p₁ +
    squaredDistance Q p₂ + squaredDistance Q p₃
  have hpolar : total = 4 * squaredDistance Q g + variance := by
    dsimp only [total, squaredDistance, variance]
    linear_combination 2 * (Q 0 - g 0) * hcoord 0 + 2 * (Q 1 - g 1) * hcoord 1
  change total = 4 * squaredDistance Q g + variance ∧
    squaredDistance p₃ p₀ + 8 * squaredDistance Q g < 2 * total
  refine ⟨hpolar, ?_⟩
  rw [hpolar]
  linarith only [hfloor]
