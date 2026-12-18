import OMAStatements.S_mo_358182
import Mathlib

open OMA.S_mo_358182 Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_358182.main := by
  constructor
  · intro M T _ _ π P
    rw [ContinuousMap.compactOpen, induced_generateFrom_eq]
    congr 1
    ext A
    exact ⟨fun ⟨_, ⟨K, hK, U, hU, h⟩, e⟩ => ⟨K, hK, U, hU, by subst h e; rfl⟩, fun ⟨K, hK, U, hU, e⟩ => ⟨_, ⟨K, hK, U, hU, rfl⟩, e⟩⟩
  intro q hq
  have : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ p ∈ q, ∀ x ∈ p.1, ∀ y, |y - 1| < r → (x, y) ∈ p.2 :=
    (q.finite_toSet.eventually_all).2 fun p hp => by
      obtain ⟨hk, hu, hw⟩ := hq p hp
      obtain ⟨d, hd, hdU⟩ := (hk.image (continuous_id.prodMk continuous_const)).exists_thickening_subset_open hu
        (by rintro _ ⟨x, hx, rfl⟩; exact hw x hx)
      filter_upwards [Ioo_mem_nhdsGT hd] with r hr x hx y hy
      exact hdU (Metric.mem_thickening_iff.2 ⟨_, ⟨x, hx, rfl⟩, by simpa [Prod.dist_eq, Real.dist_eq] using hy.trans hr.2⟩)
  obtain ⟨r, ht, hr⟩ := (this.and (Ioo_mem_nhdsGT one_pos)).exists
  have hb (x : ℝ) : |r / 2 * Real.sin (4 / r * x)| ≤ r / 2 := by
    rw [abs_mul, abs_of_pos (by linarith [hr.1] : 0 < r / 2)]
    exact mul_le_of_le_one_right (by linarith [hr.1]) (Real.abs_sin_le_one _)
  refine ⟨fun x => 1 + r / 2 * Real.sin (4 / r * x), by fun_prop, fun x => by linarith [(abs_le.1 (hb x)).1, hr.2],
    fun p hp x hx => ht p hp x hx _ (by simpa using (hb x).trans_lt (by linarith [hr.1])), ?_⟩
  rw [((((hasDerivAt_id' (0 : ℝ)).const_mul (4 / r)).sin.const_mul (r / 2)).const_add 1).deriv]
  field_simp [hr.1.ne']
  norm_num
