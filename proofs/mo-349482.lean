import OMAStatements.S_mo_349482
import Mathlib

open Filter Topology Set in
theorem OMA.solution : type_of% @OMA.S_mo_349482.main := by
  intro X _ F a q T hT hF0 hsg ⟨K, hK⟩ ha haq t ht
  obtain ⟨ht0, htT⟩ := ht
  have key : ∀ s ∈ Ioo (0 : ℝ) t,
      dist (a t) (F t q) ≤ (K : ℝ) * (dist (a s) q + dist q (F s q)) := by
    intro s hs
    obtain ⟨hs0, hst⟩ := hs
    have h1 : a t = F (t - s) (a s) := by
      have := ha s (t - s) hs0 (by linarith) (by linarith)
      rwa [show s + (t - s) = t by ring] at this
    have h2 : F t q = F (t - s) (F s q) := by
      have := hsg s (t - s) hs0 (by linarith) q
      rwa [show s + (t - s) = t by ring] at this
    rw [h1, h2]
    have hL := (hK (t - s) ⟨by linarith, by linarith⟩).dist_le_mul (a s) (F s q)
    calc dist (F (t - s) (a s)) (F (t - s) (F s q)) ≤ K * dist (a s) (F s q) := hL
      _ ≤ K * (dist (a s) q + dist q (F s q)) :=
        mul_le_mul_of_nonneg_left (dist_triangle _ _ _) K.2
  have hlim : Tendsto (fun s => (K : ℝ) * (dist (a s) q + dist q (F s q))) (𝓝[>] 0) (𝓝 0) := by
    have e1 := tendsto_iff_dist_tendsto_zero.1 haq
    have e2 := tendsto_iff_dist_tendsto_zero.1 (hF0 q)
    have e2' : Tendsto (fun s => dist q (F s q)) (𝓝[>] 0) (𝓝 0) := by
      simpa only [dist_comm] using e2
    simpa using (e1.add e2').const_mul (K : ℝ)
  have hle : dist (a t) (F t q) ≤ 0 := by
    apply ge_of_tendsto hlim
    filter_upwards [Ioo_mem_nhdsGT ht0] with s hs
    exact key s hs
  exact dist_le_zero.1 hle
