import OMAStatements.S_arxiv_2407_04837
import Mathlib

open scoped NNReal

namespace P10K3_240704837

open OMA.S_arxiv_2407_04837

lemma hom_dist (r : ℝ≥0) (p x y : Plane) :
    dist (homothety r p x) (homothety r p y) = (r : ℝ) * dist x y := by
  simp only [homothety, dist_eq_norm]
  have e : (r : ℝ) • x + (1 - (r : ℝ)) • p - ((r : ℝ) • y + (1 - (r : ℝ)) • p) = (r : ℝ) • (x - y) := by
    rw [smul_sub]; abel
  rw [e, norm_smul, Real.norm_eq_abs, abs_of_nonneg (NNReal.coe_nonneg r)]

lemma hom_fix (r : ℝ≥0) (p : Plane) : homothety r p p = p := by
  simp only [homothety]
  rw [← add_smul]; simp

end P10K3_240704837

open P10K3_240704837 OMA.S_arxiv_2407_04837 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2407_04837.main := by
  intro n r p C hr hCc hCne hC
  have hmaps : ∀ i, ∀ y ∈ C, homothety (r i) (p i) y ∈ C := by
    intro i y hy
    rw [hC]
    exact Set.mem_iUnion.mpr ⟨i, Set.mem_image_of_mem _ hy⟩
  have hpre : ∀ x ∈ C, ∃ i, ∃ y ∈ C, homothety (r i) (p i) y = x := by
    intro x hx
    rw [hC] at hx
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    obtain ⟨y, hy, hyx⟩ := hi
    exact ⟨i, y, hy, hyx⟩
  -- every p i lies in C
  have hpC : ∀ i, p i ∈ C := by
    intro i
    obtain ⟨x0, hx0, hmin⟩ := hCc.exists_isMinOn hCne
      ((continuous_const.dist continuous_id).continuousOn (s := C) (f := fun x => dist (p i) x))
    have h1 := hmin (hmaps i x0 hx0)
    simp only [Set.mem_ofPred_eq] at h1
    have e : dist (p i) (homothety (r i) (p i) x0) = (r i : ℝ) * dist (p i) x0 := by
      have := hom_dist (r i) (p i) (p i) x0
      rwa [hom_fix] at this
    rw [e] at h1
    have hr1 : (r i : ℝ) < 1 := by exact_mod_cast (hr i).2
    have hd : dist (p i) x0 = 0 := by
      have := dist_nonneg (x := p i) (y := x0)
      nlinarith
    rw [dist_eq_zero.mp hd]
    exact hx0
  set D : Set Plane := convexHull ℝ (Set.range p) with hD
  have hDc : IsCompact D := Set.Finite.isCompact_convexHull (𝕜 := ℝ) (Set.finite_range p)
  have hDconv : Convex ℝ D := convex_convexHull ℝ _
  obtain ⟨x1, hx1⟩ := hCne
  obtain ⟨i1, -, -, -⟩ := hpre x1 hx1
  have hDne : D.Nonempty := ⟨p i1, subset_convexHull ℝ _ ⟨i1, rfl⟩⟩
  have hhomD : ∀ i, ∀ z ∈ D, homothety (r i) (p i) z ∈ D := by
    intro i z hz
    simp only [homothety]
    have h0 : (0 : ℝ) ≤ (r i : ℝ) := (r i).2
    have h1 : (0 : ℝ) ≤ 1 - (r i : ℝ) := by
      have : (r i : ℝ) < 1 := by exact_mod_cast (hr i).2
      linarith
    exact hDconv hz (subset_convexHull ℝ _ ⟨i, rfl⟩) h0 h1 (by ring)
  -- contraction of the distance to D
  have hcontr : ∀ i, ∀ y, Metric.infDist (homothety (r i) (p i) y) D ≤ (r i : ℝ) * Metric.infDist y D := by
    intro i y
    obtain ⟨z, hz, hzd⟩ := hDc.exists_infDist_eq_dist hDne y
    rw [hzd, ← hom_dist]
    exact Metric.infDist_le_dist_of_mem (hhomD i z hz)
  have hCD : C ⊆ D := by
    obtain ⟨x0, hx0, hmax⟩ := hCc.exists_isMaxOn ⟨x1, hx1⟩
      ((Metric.continuous_infDist_pt D).continuousOn (s := C))
    obtain ⟨i, y, hy, hyx⟩ := hpre x0 hx0
    have h1 := hmax hy
    simp only [Set.mem_ofPred_eq] at h1
    have h2 := hcontr i y
    rw [hyx] at h2
    have hr1 : (r i : ℝ) < 1 := by exact_mod_cast (hr i).2
    have hr0 : (0 : ℝ) ≤ (r i : ℝ) := (r i).2
    have hnn : 0 ≤ Metric.infDist y D := Metric.infDist_nonneg
    have hz : Metric.infDist x0 D = 0 := by
      have := Metric.infDist_nonneg (x := x0) (s := D)
      nlinarith
    intro x hx
    have h3 := hmax hx
    simp only [Set.mem_ofPred_eq] at h3
    have hx0' : Metric.infDist x D = 0 := le_antisymm (by linarith) Metric.infDist_nonneg
    have := (Metric.mem_closure_iff_infDist_zero hDne).mpr hx0'
    rwa [hDc.isClosed.closure_eq] at this
  apply Set.Subset.antisymm
  · exact convexHull_min hCD hDconv
  · apply convexHull_min _ (convex_convexHull ℝ C)
    rintro _ ⟨i, rfl⟩
    exact subset_convexHull ℝ C (hpC i)
